"""Study paired final Lean answers only. No corpus code is executed."""
from collections import Counter, defaultdict
from pathlib import Path
import argparse, csv, hashlib, json, re, statistics as stats, sys

REV = "847019cf6c9fa077fb42225fb71547b48bc4b92c"
URL = f"https://huggingface.co/datasets/WaltonFuture/Riemann-8K-SFT/resolve/{REV}/train.messages.jsonl"
MARK = "Task input (data):\n"
PATTERNS = {
    "simpa … using": r"\bsimpa\b[^\n;]*\busing\b",
    "single-use have": r"\bhave\s+(\w+)\b",
    "rw then exact": r"\brw\s*\[[^\]]+\]\s*(?:\n\s*|;\s*)exact\b",
    "have then exact": r"\bhave\b[^\n]*\n\s*exact\b",
    "apply then exact": r"\bapply\b[^\n]*\n\s*exact\b",
    "have then grind": r"\bhave\b[^\n]*\n\s*grind\b",
    "explicit grind hints": r"\bgrind\s*\[",
    "single line by": r"^by [^\n]+$",
}
TACTICS = "apply exact refine simpa simp rw rwa simp_all grind aesop omega linarith nlinarith ring ring_nf norm_num positivity field_simp gcongr convert congr unfold change obtain rcases cases induction intro intros constructor have let suffices calc show specialize by_cases ext funext trans fun".split()


def signatures(code):
    toks, errors = flttokens.lex(code)
    words = [code[t[1]:t[2]] for t in toks]
    flat = set(words)
    bits = flat.intersection(TACTICS)
    for name, regex in PATTERNS.items():
        if name == "single-use have":
            if any(k != "_" and words.count(k) == 2 for k in re.findall(regex,code)):
                bits.add(name)
        elif re.search(regex, code.strip()):
            bits.add(name)
    if single_use(code):bits.add("direct binding")
    return sum(t[3] for t in toks), words, bits, bool(errors)


def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()


def read(path):
    groups, ctxs = defaultdict(list), defaultdict(lambda:defaultdict(list))
    counts = Counter()
    for line in path.open():
        row = json.loads(line)
        _, user, assistant = [m["content"] for m in row["messages"]]
        answer = assistant.rsplit("</think>",1)[-1].strip()
        meta = {}
        if MARK in user:
            meta = json.loads(user.split(MARK,1)[1])
            kind, ctx = meta["task"], meta["context"]
        else:
            kind, ctx = "whole", user.removeprefix("\x60\x60\x60lean\n").split("?PROOF",1)[0].strip()
        key = (kind,digest(user))
        counts[kind]+=1
        if kind == "discover":
            groups[key].append(None)
            continue
        if kind != "whole":
            answer = json.loads(answer)["completion" if kind=="resume" else "proof"]
        n, words, bits, errors = signatures(answer)
        proof = dict(id=row["id"], n=n, words=words, features=bits, errors=errors,
                     text=answer, ctx=digest(ctx.strip()))
        groups[key].append(proof)
        ctxs[proof["ctx"]][kind].append(proof)
    return groups,ctxs,counts


def writecsv(file, rows):
    if not rows:return
    with file.open("w") as f:
        writer=csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def ends(rows):
    ordered=sorted(rows,key=lambda a:(a["n"],a["id"]))
    return ordered[0],ordered[-1]



def single_use(text):
    """Syntactic lead only: one simple binding, one later mention, no scope resolution."""
    matches = []
    toks,errors=flttokens.lex(text)
    if errors: return []
    freq=Counter(part for t in toks if t[0]=="word" for part in t[4][:1])
    for m in re.finditer(r"(?m)^[ \t]*(have|let) +([^\W\d]\w*'*) *:= *([^\n]+)$",text):
        name=m[2]
        if name=="_" or freq[name]!=2:continue
        use=re.search(r"(?<![\w'.])"+re.escape(name)+r"(?![\w'])",text[m.end():])
        if not use:continue
        rest=text[m.end():]
        site=rest.count("\n",0,use.start())
        follows=rest.split("\n")[site].strip().split(" ",1)[0]
        if not follows: continue
        matches.append((m[1],name,text.count("\n",0,m.start())+1,site,follows))
    return matches


def transfer(root,out):
    records=[]
    for f in sorted(root.rglob("*.lean")):
        if ".lake" in f.parts:continue
        src=f.read_text()
        for m in re.finditer(r"(?ms)^(?:lemma|theorem) _root_\.([^\s:]+).*?(?=^\S|\Z)",src):
            if ":= by" not in m[0]: continue
            body=m[0].partition(":= by")[-1]
            first=src.count("\n",0,m.start())+m[0].partition(":= by")[0].count("\n")
            for kind,name,line,gap,head in single_use(body):
                records.append(dict(path=str(f.relative_to(root)),theorem=m[1],line=first+line,
                                    pattern=kind,local=name,gap=gap,use_line_head=head))
            for calc in re.finditer(r"(?m)^[ \t]*calc\b",body):
                records.append(dict(path=str(f.relative_to(root)),theorem=m[1],
                                    line=first+1+body.count("\n",0,calc.start()),
                                    pattern="calc",local="",gap="",use_line_head=""))
    writecsv(out/"flt-leads.csv",records)
    leads=defaultdict(list)
    for r in records:
        if r['pattern']=='calc':
            leads[(r['path'],r['theorem'])].append(r['line'])
    writecsv(out/"calc-targets.csv",[dict(module=f,theorem=th,lines=" ".join(map(str,lines)),blocks=len(lines))
        for (f,th),lines in sorted(leads.items(),key=lambda x:(-len(x[1]),x[0]))])


def check_size(groups,out,kind_filter='whole'):
    # Orient each two-solution pair both ways. Test a length-only matching rule.
    examples=[]
    for (kind,key_id),rows in groups.items():
        if kind!=kind_filter or len(rows)!=2 or any(x['errors'] for x in rows): continue
        for a,b in (rows,rows[::-1]):
            examples.append((a['n'],a['features'],a['n']-b['n'],key_id))
    result=[]
    for key in ["calc","have","single-use have","direct binding","let","change","simpa … using","rw then exact","apply","exact"]:
        supported=[];ref=[]
        by_n=defaultdict(list)
        for n,features,d,eid in examples:
            if key not in features:by_n[n].append((d,eid))
        for n,features,d,eid in examples:
            if key not in features:continue
            radius=max(1,int(n*.05))
            others=[z for m in range(n-radius,n+radius+1) for z,k in by_n.get(m,()) if k!=eid]
            if len(others)<10:continue
            supported.append(d>=20)
            ref.append(stats.mean(z>=20 for z in others))
        if supported:
            result.append(dict(signal=key,eligible=len(supported),hits=sum(supported),at_least_20_pct=round(100*stats.mean(supported),1),
                               control_pct=round(100*stats.mean(ref),1)))
    writecsv(out/("length-matched.csv" if kind_filter=="whole" else f"{kind_filter}-matched.csv"),result)

def main(path, out):
    groups,ctxs,counts=read(path)
    out.mkdir(exist_ok=True,parents=True)
    stats_out={"revision":REV,"rows":counts,"groups":Counter(k for k,_ in groups),
               "multi": Counter(k for (k,_),v in groups.items() if len(v)>1)}
    samples=[]; pairs=[]; flips=Counter()
    for (kind,key),variants in groups.items():
        if kind!="whole" or len(variants)<2:continue
        lo,hi=ends(variants)
        cut=hi["n"]-lo["n"]
        samples.append(dict(prompt=key,short_id=lo["id"],long_id=hi["id"],answers=len(variants),
                            short=lo["n"],long=hi["n"],cut=cut,any_lex_errors=any(x["errors"] for x in variants),
                            short_only=" | ".join(sorted(lo["features"]-hi["features"])),
                            long_only=" | ".join(sorted(hi["features"]-lo["features"]))))
        if not samples[-1]["any_lex_errors"] and cut>0:
            pairs.append((lo,hi))
            for a in hi["features"]-lo["features"]:
                for b in lo["features"]-hi["features"]:
                    flips[a,b]+=1
    writecsv(out/"pairs.csv",samples)
    stats_out.update(lex_errors=sum(s["any_lex_errors"] for s in samples),unequal=len(pairs),
        median_abs_cut=stats.median(h["n"]-l["n"] for l,h in pairs),
        median_pct_cut=round(100*stats.median(1-l["n"]/h["n"] for l,h in pairs),2),
        ge20=sum(h["n"]-l["n"]>=20 for l,h in pairs),
        ge50=sum(h["n"]-l["n"]>=50 for l,h in pairs))
    features=[]
    for name in TACTICS+list(PATTERNS)+["direct binding"]:
        ss=[h["n"]-l["n"] for l,h in pairs if name in l["features"]-h["features"]]
        ll=[h["n"]-l["n"] for l,h in pairs if name in h["features"]-l["features"]]
        features.append(dict(feature=name,short_only=len(ss),long_only=len(ll),
                             both=sum(name in l["features"] & h["features"] for l,h in pairs),
                             short_only_median_gap=stats.median(ss) if ss else None))
    writecsv(out/"features.csv",features)
    writecsv(out/"contrasts.csv",[dict(long_only=a,short_only=b,forward=n,reverse=flips[b,a])
                                  for (a,b),n in flips.most_common()])
    plan=[]
    for ctx,x in ctxs.items():
        if not x.get("whole") or not x.get("plan"):continue
        a,b=x["whole"],x["plan"]
        if any(s["errors"] for s in a+b):continue
        plan.append(dict(context=ctx,whole_n=len(a),plan_n=len(b),plain=stats.median(s["n"] for s in a),
                         hinted=stats.median(s["n"] for s in b)))
    writecsv(out/"hints.csv",plan)
    stats_out["shared_hint_contexts"]=len(plan)
    stats_out["hint_shorter"]=sum(p["hinted"]<p["plain"] for p in plan)
    stats_out["hint_longer"]=sum(p["hinted"]>p["plain"] for p in plan)
    stats_out["hint_gap"]=stats.median([p["plain"]-p["hinted"] for p in plan] or [None])
    check_size(groups,out)
    check_size(groups,out,'plan')
    check_size(groups,out,'resume')
    if args.flt:transfer(args.flt,out)
    (out/"stats.json").write_text(json.dumps(stats_out,indent=2)+"\n")
    print(json.dumps(stats_out,indent=2))


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("rows",type=Path)
    p.add_argument("--judge",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--flt",type=Path)
    args=p.parse_args()
    sys.path.insert(0,str(args.judge.resolve()))
    import flttokens
    main(args.rows,args.out)
