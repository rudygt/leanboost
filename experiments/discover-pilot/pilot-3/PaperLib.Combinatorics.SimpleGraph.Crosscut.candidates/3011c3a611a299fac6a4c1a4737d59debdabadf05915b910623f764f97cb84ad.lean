module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linarith

/-!
# Graph Crosscut Numbers and Tree Decompositions

This file defines the crosscut number $\sigma(G)$ and the independent vertex cover number
$\tau_{\mathrm{ind}}(G)$ of a simple graph, together with crosscut pairs, critical edges,
and strongly edge-critical trees.

## Main definitions

* `SimpleGraph.crosscutNum`: the extended natural number crosscut number $\sigma(G)$.
* `SimpleGraph.crosscutNumber`: the natural number crosscut number on finite graphs.
* `SimpleGraph.indepVertexCoverNum`: the extended natural number independent vertex cover
  number $\tau_{\mathrm{ind}}(G)$.
* `SimpleGraph.indepCoveringNumber`: the natural number independent vertex cover number on
  finite graphs.
* `SimpleGraph.IsCrosscutPair`: a pair $(I, R)$ realizing $\sigma(T)$ with $I$ independent and
  $R$ the uncovered edges of $T$.
* `SimpleGraph.IsCrosscutCriticalEdge`: an edge whose deletion strictly decreases $\sigma(G)$.
* `SimpleGraph.IsStronglyEdgeCritical`: a finite tree satisfying $\tau(T) = \sigma(T) =
  \tau_{\mathrm{ind}}(T)$ and possessing at least one crosscut-critical edge.

## Main results

* `SimpleGraph.vertexCoverNum_le_crosscutNum`: $\tau(G) \le \sigma(G)$ for every simple graph.
* `SimpleGraph.crosscutNum_le_indepVertexCoverNum`: $\sigma(G) \le \tau_{\mathrm{ind}}(G)$ for
  every simple graph.
* `SimpleGraph.IsTree.exists_leaf_neighbor_or_pendant_of_isCrosscutPair` and
  `SimpleGraph.IsTree.exists_leaf_neighbor_of_max_isCrosscutPair`: every crosscut pair $(I, R)$
  of a nontrivial finite tree has either a vertex in $I$ with at most one non-leaf neighbor or a
  pendant edge in $R$, and when $|I|$ is maximized the first alternative always holds.
* `SimpleGraph.IsTree.exists_pendant_criticalEdge_leaf_mem` and
  `SimpleGraph.IsStronglyEdgeCritical.exists_pendant_leaf_mem_indepCover_critical`: in any finite
  tree $T$ with $\sigma(T) = \tau_{\mathrm{ind}}(T)$ and a crosscut-critical edge, every minimum
  independent vertex cover contains a leaf incident to a crosscut-critical edge.
* `SimpleGraph.crosscutNumber_cycleGraph`: $\sigma(C_k) = \lfloor (k + 1) / 2 \rfloor$ for
  $k \ge 3$.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

private instance instDecidableIsIndepSetFinset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Finset V) : Decidable (G.IsIndepSet (I : Set V)) :=
  decidable_of_iff (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y)
    (by simp [IsIndepSet, Set.Pairwise])

/-! ### Crosscut number and independent vertex cover number -/

section CrosscutNum

/-- The crosscut number $\sigma(G)$ of a simple graph `G`, defined as the infimum of
`|I| + |{e ∈ E(G) | ∀ v ∈ e, v ∉ I}|` over all independent sets `I` of `G`. -/
noncomputable def crosscutNum (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (I : Set V) (_ : G.IsIndepSet I),
    I.encard + {e ∈ G.edgeSet | ∀ v ∈ e, v ∉ I}.encard

theorem crosscutNum_def (G : SimpleGraph V) :
    G.crosscutNum = ⨅ (I : Set V) (_ : G.IsIndepSet I),
      I.encard + {e ∈ G.edgeSet | ∀ v ∈ e, v ∉ I}.encard :=
  rfl

theorem crosscutNum_le_iff {G : SimpleGraph V} {n : ℕ∞} :
    G.crosscutNum ≤ n ↔
      ∀ (m : ℕ∞),
        (∀ I, G.IsIndepSet I → m ≤ I.encard + {e ∈ G.edgeSet | ∀ v ∈ e, v ∉ I}.encard) →
          m ≤ n := by
  simp [crosscutNum, iInf_le_iff]

theorem IsIndepSet.crosscutNum_le {G : SimpleGraph V} {I : Set V} (hI : G.IsIndepSet I) :
    G.crosscutNum ≤ I.encard + {e ∈ G.edgeSet | ∀ v ∈ e, v ∉ I}.encard :=
  crosscutNum_le_iff.mpr fun _ hm ↦ hm I hI

theorem crosscutNum_exists (G : SimpleGraph V) :
    ∃ I : Set V,
      I.encard + {e ∈ G.edgeSet | ∀ v ∈ e, v ∉ I}.encard = G.crosscutNum ∧ G.IsIndepSet I := by
  have : Nonempty {I : Set V // G.IsIndepSet I} :=
    nonempty_subtype.mpr ⟨∅, Set.pairwise_empty _⟩
  obtain ⟨I, hI⟩ := @ENat.exists_eq_iInf _ this
    (fun I ↦ I.val.encard + {e ∈ G.edgeSet | ∀ v ∈ e, v ∉ I.val}.encard)
  exact ⟨I.val, hI ▸ iInf_subtype, I.property⟩

@[simp]
theorem crosscutNum_bot : (⊥ : SimpleGraph V).crosscutNum = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have h := IsIndepSet.crosscutNum_le (G := (⊥ : SimpleGraph V)) (Set.pairwise_empty _)
  simpa using h

@[simp]
theorem crosscutNum_eq_zero {G : SimpleGraph V} : G.crosscutNum = 0 ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, by simp_all⟩
  obtain ⟨I, hI₁, _⟩ := crosscutNum_exists G
  rw [h, add_eq_zero] at hI₁
  have hI0 : I = ∅ := Set.encard_eq_zero.mp hI₁.1
  have hE0 : {e ∈ G.edgeSet | ∀ v ∈ e, v ∉ I} = ∅ := Set.encard_eq_zero.mp hI₁.2
  rw [hI0] at hE0
  simpa [SimpleGraph.edgeSet_eq_empty] using hE0

/-- The natural-number crosscut number of a finite simple graph `G`. -/
def crosscutNumber [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V)).inf'
    ⟨∅, by simp [IsIndepSet]⟩
    fun I ↦ I.card + (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∉ I).card

theorem crosscutNumber_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.crosscutNumber =
      (Finset.univ.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V)).inf'
        ⟨∅, by simp [IsIndepSet]⟩
        fun I ↦ I.card + (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∉ I).card :=
  rfl

theorem crosscutNumber_le [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.crosscutNumber ≤ I.card + (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∉ I).card :=
  Finset.inf'_le _ (by simp [hI])

theorem le_crosscutNumber_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} :
    n ≤ G.crosscutNumber ↔
      ∀ I : Finset V, G.IsIndepSet (I : Set V) →
        n ≤ I.card + (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∉ I).card := by
  refine ⟨fun h I hI ↦ h.trans (crosscutNumber_le hI), fun h ↦ ?_⟩
  exact (Finset.le_inf'_iff _ _).mpr fun I hI ↦ h I (by simpa using hI)

theorem exists_isIndepSet_crosscutNumber_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ I : Finset V,
      G.IsIndepSet (I : Set V) ∧
        I.card + (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∉ I).card = G.crosscutNumber := by
  obtain ⟨I, hmem, hmin⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.univ.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V))
    ⟨∅, by simp [IsIndepSet]⟩
    fun I : Finset V ↦ I.card + (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∉ I).card
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact ⟨I, hmem, hmin.symm⟩

private lemma encard_uncovered_eq_card_filter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    {e ∈ G.edgeSet | ∀ v ∈ e, v ∉ (I : Set V)}.encard =
      ((G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∉ I).card : ℕ∞) := by
  have hset :
      ({e ∈ G.edgeSet | ∀ v ∈ e, v ∉ (I : Set V)} : Set (Sym2 V)) =
        ↑(G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∉ I) := by
    ext e; simp
  rw [hset, Set.encard_coe_eq_coe_finsetCard]

theorem coe_crosscutNumber [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.crosscutNumber : ℕ∞) = G.crosscutNum := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI₁, hI₂⟩ := crosscutNum_exists G
    rw [← hI₁]
    let If : Finset V := I.toFinset
    have hIf : (If : Set V) = I := Set.coe_toFinset I
    have hcard : (If.card : ℕ∞) = I.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hIf]
    have hecard :
        ((G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∉ If).card : ℕ∞) =
          {e ∈ G.edgeSet | ∀ v ∈ e, v ∉ I}.encard := by
      rw [← encard_uncovered_eq_card_filter G If, hIf]
    rw [← hcard, ← hecard, ← Nat.cast_add, Nat.cast_le]
    exact crosscutNumber_le (by simpa [hIf] using hI₂)
  · obtain ⟨I, hI, hcard⟩ := exists_isIndepSet_crosscutNumber_eq G
    rw [← hcard, Nat.cast_add, ← Set.encard_coe_eq_coe_finsetCard,
      ← encard_uncovered_eq_card_filter G I]
    exact hI.crosscutNum_le

@[simp]
theorem crosscutNum_toNat [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.crosscutNum.toNat = G.crosscutNumber := by
  rw [← coe_crosscutNumber, ENat.toNat_natCast]

end CrosscutNum

section IndepVertexCover

/-- The independent vertex cover number $\tau_{\mathrm{ind}}(G)$ of a simple graph `G`,
defined as the infimum of `|S|` over all sets `S` that are both vertex covers and independent
sets of `G` (equal to `⊤` when `G` is not bipartite). -/
noncomputable def indepVertexCoverNum (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (S : Set V) (_ : G.IsVertexCover S ∧ G.IsIndepSet S), S.encard

theorem indepVertexCoverNum_def (G : SimpleGraph V) :
    G.indepVertexCoverNum =
      ⨅ (S : Set V) (_ : G.IsVertexCover S ∧ G.IsIndepSet S), S.encard :=
  rfl

theorem indepVertexCoverNum_le_iff {G : SimpleGraph V} {n : ℕ∞} :
    G.indepVertexCoverNum ≤ n ↔
      ∀ (m : ℕ∞),
        (∀ S, G.IsVertexCover S → G.IsIndepSet S → m ≤ S.encard) → m ≤ n := by
  simp [indepVertexCoverNum, iInf_le_iff]

theorem IsVertexCover.indepVertexCoverNum_le {G : SimpleGraph V} {S : Set V}
    (hvc : G.IsVertexCover S) (hind : G.IsIndepSet S) :
    G.indepVertexCoverNum ≤ S.encard :=
  indepVertexCoverNum_le_iff.mpr fun _ hm ↦ hm S hvc hind

/-- A set `S` is both a vertex cover and an independent set of `G` if and only if every edge
of `G` meets `S` in a single vertex. -/
theorem isVertexCover_and_isIndepSet_iff_ncard_inter_eq_one (G : SimpleGraph V) (S : Set V) :
    G.IsVertexCover S ∧ G.IsIndepSet S ↔
      ∀ e ∈ G.edgeSet, ({v : V | v ∈ e} ∩ S).ncard = 1 := by
  constructor
  · rintro ⟨hvc, hind⟩ e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := by simpa using he
      have hne : u ≠ v := hadj.ne
      rcases hvc hadj with hu | hv
      · have hv : v ∉ S := fun hv ↦ hind hu hv hne hadj
        have hinter : ({w : V | w ∈ s(u, v)} ∩ S) = {u} := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Sym2.mem_iff, Set.mem_singleton_iff]
          grind
        rw [hinter, Set.ncard_singleton]
      · have hu : u ∉ S := fun hu ↦ hind hu hv hne hadj
        have hinter : ({w : V | w ∈ s(u, v)} ∩ S) = {v} := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Sym2.mem_iff, Set.mem_singleton_iff]
          grind
        rw [hinter, Set.ncard_singleton]
  · intro h
    refine ⟨fun u v hadj ↦ ?_, fun u hu v hv hne hadj ↦ ?_⟩
    · have h1 := h s(u, v) (by simpa using hadj)
      obtain ⟨w, hw₁, hw₂⟩ := Set.nonempty_of_ncard_ne_zero (h1 ▸ one_ne_zero)
      rw [Set.mem_ofPred_eq, Sym2.mem_iff] at hw₁
      rcases hw₁ with rfl | rfl
      · exact Or.inl hw₂
      · exact Or.inr hw₂
    · have h1 := h s(u, v) (by simpa using hadj)
      have hinter : ({w : V | w ∈ s(u, v)} ∩ S) = {u, v} := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Sym2.mem_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        grind
      rw [hinter, Set.ncard_pair hne] at h1
      omega

theorem isVertexCover_and_isIndepSet_iff_card_filter_eq_one
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.IsVertexCover (S : Set V) ∧ G.IsIndepSet (S : Set V) ↔
      ∀ e ∈ G.edgeFinset, (e.toFinset.filter (· ∈ S)).card = 1 := by
  rw [isVertexCover_and_isIndepSet_iff_ncard_inter_eq_one]
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
  · have h1 := h e (mem_edgeFinset.mp he)
    have hcoe : ((e.toFinset.filter (· ∈ S) : Finset V) : Set V) =
        {v : V | v ∈ e} ∩ (S : Set V) := by ext v; simp
    rw [← Set.ncard_coe_finset, hcoe]; exact h1
  · have h1 := h e (mem_edgeFinset.mpr he)
    have hcoe : ((e.toFinset.filter (· ∈ S) : Finset V) : Set V) =
        {v : V | v ∈ e} ∩ (S : Set V) := by ext v; simp
    rw [← Set.ncard_coe_finset, hcoe] at h1; exact h1

/-- The natural-number independent vertex cover number of a finite simple graph `G`. -/
noncomputable def indepCoveringNumber (G : SimpleGraph V) : ℕ :=
  G.indepVertexCoverNum.toNat

theorem indepCoveringNumber_def (G : SimpleGraph V) :
    G.indepCoveringNumber = G.indepVertexCoverNum.toNat :=
  rfl

private theorem IsBipartiteWith.isVertexCover_left {G : SimpleGraph V} {s t : Set V}
    (h : G.IsBipartiteWith s t) : G.IsVertexCover s := by
  intro u v hadj
  rcases h.2 hadj with ⟨hu, _⟩ | ⟨_, hv⟩
  · exact Or.inl hu
  · exact Or.inr hv

private theorem IsBipartiteWith.isIndepSet_left {G : SimpleGraph V} {s t : Set V}
    (h : G.IsBipartiteWith s t) : G.IsIndepSet s := by
  intro u hu v hv _ hadj
  rcases h.2 hadj with ⟨_, hv'⟩ | ⟨hu', _⟩
  · exact Set.disjoint_left.mp h.1 hv hv'
  · exact Set.disjoint_left.mp h.1 hu hu'

theorem IsBipartite.indepVertexCoverNum_ne_top [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) : G.indepVertexCoverNum ≠ ⊤ := by
  obtain ⟨s, t, hst⟩ := hG.exists_isBipartiteWith
  exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr (Set.toFinite s))
    (hst.isVertexCover_left.indepVertexCoverNum_le hst.isIndepSet_left)

theorem IsBipartite.exists_isVertexCover_isIndepSet_encard_eq {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    ∃ S : Set V, G.IsVertexCover S ∧ G.IsIndepSet S ∧ S.encard = G.indepVertexCoverNum := by
  obtain ⟨s, t, hst⟩ := hG.exists_isBipartiteWith
  have hne : Nonempty {S : Set V // G.IsVertexCover S ∧ G.IsIndepSet S} :=
    nonempty_subtype.mpr ⟨s, hst.isVertexCover_left, hst.isIndepSet_left⟩
  obtain ⟨S, hS⟩ := @ENat.exists_eq_iInf _ hne (·.val.encard)
  exact ⟨S.val, S.property.1, S.property.2, hS ▸ iInf_subtype⟩

theorem IsBipartite.coe_indepCoveringNumber [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    (G.indepCoveringNumber : ℕ∞) = G.indepVertexCoverNum :=
  ENat.natCast_toNat hG.indepVertexCoverNum_ne_top

theorem IsBipartite.exists_isVertexCover_isIndepSet_card_eq
    [Finite V] {G : SimpleGraph V} (hG : G.IsBipartite) :
    ∃ S : Finset V,
      G.IsVertexCover (S : Set V) ∧ G.IsIndepSet (S : Set V) ∧ S.card = G.indepCoveringNumber := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨S, hvc, hind, henc⟩ := hG.exists_isVertexCover_isIndepSet_encard_eq
  refine ⟨S.toFinset, by simpa using hvc, by simpa using hind, ?_⟩
  rw [indepCoveringNumber, ← henc, ← ENat.natCast_inj, ← Set.encard_coe_eq_coe_finsetCard,
    Set.coe_toFinset, ENat.natCast_toNat (Set.encard_ne_top_iff.mpr (Set.toFinite S))]

theorem IsBipartite.indepCoveringNumber_le
    [Finite V] {G : SimpleGraph V} (hG : G.IsBipartite)
    {S : Finset V} (hvc : G.IsVertexCover (S : Set V)) (hind : G.IsIndepSet (S : Set V)) :
    G.indepCoveringNumber ≤ S.card := by
  rw [← ENat.natCast_le_natCast, hG.coe_indepCoveringNumber, ← Set.encard_coe_eq_coe_finsetCard]
  exact hvc.indepVertexCoverNum_le hind

end IndepVertexCover

section Inequalities

/-- For every simple graph `G`, the vertex cover number is at most the crosscut number. -/
theorem vertexCoverNum_le_crosscutNum (G : SimpleGraph V) :
    G.vertexCoverNum ≤ G.crosscutNum := by
  refine le_iInf₂ fun I _ ↦ ?_
  let R : Set (Sym2 V) := {e ∈ G.edgeSet | ∀ v ∈ e, v ∉ I}
  let C : Set V := (fun e : Sym2 V ↦ e.out.1) '' R
  have hvc_union : G.IsVertexCover (I ∪ C) := by
    intro u v hadj
    by_cases hu : u ∈ I
    · exact Or.inl (Or.inl hu)
    by_cases hv : v ∈ I
    · exact Or.inr (Or.inl hv)
    have heR : s(u, v) ∈ R := by
      refine ⟨by simpa using hadj, fun w hw ↦ ?_⟩
      rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> assumption
    have hmem : s(u, v).out.1 ∈ s(u, v) := Sym2.out_fst_mem s(u, v)
    rw [Sym2.mem_iff] at hmem
    rcases hmem with h1 | h2
    · exact Or.inl (Or.inr ⟨s(u, v), heR, h1⟩)
    · exact Or.inr (Or.inr ⟨s(u, v), heR, h2⟩)
  calc G.vertexCoverNum
    _ ≤ (I ∪ C).encard := hvc_union.vertexCoverNum_le
    _ ≤ I.encard + C.encard := Set.encard_union_le I C
    _ ≤ I.encard + R.encard := add_le_add_right (Set.encard_image_le _ R) _

/-- For every simple graph `G`, the crosscut number is at most the independent vertex cover
number. -/
theorem crosscutNum_le_indepVertexCoverNum (G : SimpleGraph V) :
    G.crosscutNum ≤ G.indepVertexCoverNum := by
  refine le_iInf₂ fun S ⟨hvc, hind⟩ ↦ ?_
  have hemp : {e ∈ G.edgeSet | ∀ v ∈ e, v ∉ S} = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hadj
      rcases hvc hadj with hu | hv
      · simp [hu]
      · simp [hv]
  have h0 := hind.crosscutNum_le
  simpa [hemp] using h0

theorem vertexCoverNum_toNat_le_crosscutNumber [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.vertexCoverNum.toNat ≤ G.crosscutNumber := by
  rw [← crosscutNum_toNat]
  exact ENat.toNat_le_toNat (vertexCoverNum_le_crosscutNum G)
    (by rw [← coe_crosscutNumber]; exact ENat.natCast_ne_top _)

theorem IsBipartite.crosscutNumber_le_indepCoveringNumber [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) :
    G.crosscutNumber ≤ G.indepCoveringNumber := by
  rw [← ENat.natCast_le_natCast, coe_crosscutNumber, hG.coe_indepCoveringNumber]
  exact crosscutNum_le_indepVertexCoverNum G

end Inequalities

/-! ### Crosscut pairs, critical edges, and strongly edge-critical trees -/

section CrosscutPairs

/-- A pair `(I, R)` is a *crosscut pair* of a finite simple graph `T` if `I` is an independent
set of `T`, `R` is the set of edges of `T` having no endpoint in `I`, and
`I.card + R.card = T.crosscutNumber`. -/
def IsCrosscutPair [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (I : Finset V) (R : Finset (Sym2 V)) : Prop :=
  T.IsIndepSet (I : Set V) ∧
    R = T.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∉ I) ∧
    I.card + R.card = T.crosscutNumber

theorem isCrosscutPair_def [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (I : Finset V) (R : Finset (Sym2 V)) :
    T.IsCrosscutPair I R ↔
      T.IsIndepSet (I : Set V) ∧
        R = T.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∉ I) ∧
        I.card + R.card = T.crosscutNumber :=
  Iff.rfl

theorem exists_isCrosscutPair [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    ∃ I R, T.IsCrosscutPair I R := by
  obtain ⟨I, hI, hcard⟩ := exists_isIndepSet_crosscutNumber_eq T
  exact ⟨I, T.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∉ I), hI, rfl, hcard⟩

theorem exists_max_isCrosscutPair [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    ∃ I R, T.IsCrosscutPair I R ∧ ∀ I' R', T.IsCrosscutPair I' R' → I'.card ≤ I.card := by
  let S : Finset (Finset V) :=
    Finset.univ.filter fun I : Finset V ↦
      T.IsIndepSet (I : Set V) ∧
        I.card + (T.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∉ I).card = T.crosscutNumber
  have hne : S.Nonempty := by
    obtain ⟨I₀, R₀, hI₀, rfl, hcard₀⟩ := exists_isCrosscutPair T
    exact ⟨I₀, by simp [S, hI₀, hcard₀]⟩
  obtain ⟨I, hIS, hmax⟩ := Finset.exists_max_image S Finset.card hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hIS
  refine ⟨I, T.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∉ I), ⟨hIS.1, rfl, hIS.2⟩, ?_⟩
  intro I' R' ⟨hI', hR', hcard'⟩
  subst hR'
  exact hmax I' (by simp [S, hI', hcard'])

/-- An edge `e` of `G` is *crosscut-critical* if `e ∈ G.edgeFinset` and deleting `e` strictly
decreases the crosscut number: `(G.deleteEdges {e}).crosscutNumber ≤ G.crosscutNumber - 1`. -/
def IsCrosscutCriticalEdge [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) : Prop :=
  e ∈ G.edgeFinset ∧
    @crosscutNumber V _ _ (G.deleteEdges {e}) (Classical.decRel _) ≤ G.crosscutNumber - 1

theorem isCrosscutCriticalEdge_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) :
    G.IsCrosscutCriticalEdge e ↔
      e ∈ G.edgeFinset ∧
        @crosscutNumber V _ _ (G.deleteEdges {e}) (Classical.decRel _) ≤ G.crosscutNumber - 1 :=
  Iff.rfl

private theorem crosscutNumber_congr_decidable [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @crosscutNumber V _ _ G d₁ = @crosscutNumber V _ _ G d₂ := by
  rw [← ENat.natCast_inj, @coe_crosscutNumber V _ _ G d₁, @coe_crosscutNumber V _ _ G d₂]

/-- A finite tree `T` is *strongly edge-critical* if $\tau(T) = \sigma(T) = \tau_{\mathrm{ind}}(T)$
and `T` possesses at least one crosscut-critical edge. -/
def IsStronglyEdgeCritical [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  T.IsTree ∧
    T.vertexCoverNum.toNat = T.crosscutNumber ∧
    T.crosscutNumber = T.indepCoveringNumber ∧
    ∃ e, T.IsCrosscutCriticalEdge e

theorem isStronglyEdgeCritical_def [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    T.IsStronglyEdgeCritical ↔
      T.IsTree ∧
        T.vertexCoverNum.toNat = T.crosscutNumber ∧
        T.crosscutNumber = T.indepCoveringNumber ∧
        ∃ e, T.IsCrosscutCriticalEdge e :=
  Iff.rfl

end CrosscutPairs

/-! ### Tree-decomposition theorem for crosscut pairs -/

section TreeDecomposition

private lemma card_edgeFinset_le_of_isAcyclic [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [Nonempty V] (hH : H.IsAcyclic) :
    H.edgeFinset.card + 1 ≤ Fintype.card V := by
  have h := hH.ncard_edgeSet_add_one_le_card
  rwa [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h

private lemma IsTree.one_le_degree [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (x : V) :
    1 ≤ T.degree x := by
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨p⟩ := hT.connected x y
  cases p with
  | nil => exact absurd rfl hy
  | @cons _ z _ hadj _ =>
    exact Finset.one_le_card.mpr ⟨z, (mem_neighborFinset T x z).mpr hadj⟩

/-- For any finite nontrivial tree `T` and any crosscut pair `(I, R)` of `T`, either some vertex
`v ∈ I` has at most one non-leaf neighbor, or some edge `e ∈ R` is incident to a leaf of `T`. -/
theorem IsTree.exists_leaf_neighbor_or_pendant_of_isCrosscutPair
    [Fintype V] [DecidableEq V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {I : Finset V} {R : Finset (Sym2 V)} (hIR : T.IsCrosscutPair I R) :
    (∃ v ∈ I, ∃ u ∈ T.neighborFinset v, ∀ w ∈ T.neighborFinset v, w ≠ u → T.degree w = 1) ∨
      (∃ e ∈ R, ∃ u v, e = s(u, v) ∧ (T.degree u = 1 ∨ T.degree v = 1)) := by
  classical
  by_contra hcontra
  push Not at hcontra
  obtain ⟨h1, h2⟩ := hcontra
  obtain ⟨_, hR_eq, _⟩ := hIR
  have hpos_deg : ∀ x : V, 1 ≤ T.degree x := hT.one_le_degree
  have hnot_leaf_I : ∀ v ∈ I, 2 ≤ T.degree v := by
    intro v hv
    have hdeg1 := hpos_deg v
    by_contra hlt
    have hdeg_eq : T.degree v = 1 := by omega
    obtain ⟨u, hadj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_eq
    obtain ⟨w, hw_mem, hw_ne, _⟩ := h1 v hv u ((mem_neighborFinset T v u).mpr hadj)
    rw [SimpleGraph.degree, Finset.card_eq_one] at hdeg_eq
    obtain ⟨a, ha⟩ := hdeg_eq
    have hu_eq : u = a := by simpa [ha] using (mem_neighborFinset T v u).mpr hadj
    have hw_eq : w = a := by simpa [ha] using hw_mem
    exact hw_ne (hw_eq.trans hu_eq.symm)
  have hleaf_nbr_I : ∀ ℓ : V, T.degree ℓ = 1 → ∀ u : V, T.Adj ℓ u → u ∈ I := by
    intro ℓ hℓ u hadj
    have hℓ_not_I : ℓ ∉ I := fun hℓI ↦ by have := hnot_leaf_I ℓ hℓI; omega
    by_contra hu_not_I
    have heR : s(ℓ, u) ∈ R := by
      rw [hR_eq, Finset.mem_filter]
      refine ⟨mem_edgeFinset.mpr hadj, fun w hw ↦ ?_⟩
      rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    exact (h2 s(ℓ, u) heR ℓ u rfl).1 hℓ
  let V' : Finset V := Finset.univ.filter fun v : V ↦ 2 ≤ T.degree v
  have hV'_ne : V'.Nonempty := by
    obtain ⟨ℓ, hℓ⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, hadj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hℓ
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnot_leaf_I u (hleaf_nbr_I ℓ hℓ u hadj)⟩⟩
  have : Nonempty V' := hV'_ne.to_subtype
  let T' : SimpleGraph V' := T.induce (V' : Set V)
  have hedge_T' : T'.edgeFinset.card + 1 ≤ V'.card := by
    simpa [Fintype.card_coe] using card_edgeFinset_le_of_isAcyclic T' (hT.isAcyclic.induce _)
  have hsum_deg : ∑ x : V', T'.degree x < 2 * V'.card := by
    rw [T'.sum_degrees_eq_twice_card_edges]; omega
  obtain ⟨⟨v₀, hv₀⟩, hdeg_v₀⟩ : ∃ x : V', T'.degree x ≤ 1 := by
    by_contra hall; push Not at hall
    have hle : ∑ _x : V', 2 ≤ ∑ x : V', T'.degree x := Finset.sum_le_sum fun x _ ↦ hall x
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hle; omega
  have hv₀2 : 2 ≤ T.degree v₀ := (Finset.mem_filter.mp hv₀).2
  have hcard_inter : (T.neighborFinset v₀ ∩ V').card ≤ 1 := by
    have hbij : (T.neighborFinset v₀ ∩ V').card ≤ (T'.neighborFinset ⟨v₀, hv₀⟩).card :=
      Finset.card_le_card_of_injOn
        (fun w : V ↦ if hw : w ∈ V' then (⟨w, hw⟩ : V') else ⟨v₀, hv₀⟩)
        (fun w hw ↦ by
          have hw' : w ∈ V' := (Finset.mem_inter.mp hw).2
          simp only [hw', ↓reduceDIte]
          exact (mem_neighborFinset T' ⟨v₀, hv₀⟩ ⟨w, hw'⟩).mpr
            ((mem_neighborFinset T v₀ w).mp (Finset.mem_inter.mp hw).1))
        (fun w₁ hw₁ w₂ hw₂ h ↦ by
          have hw₁' : w₁ ∈ V' := (Finset.mem_inter.mp hw₁).2
          have hw₂' : w₂ ∈ V' := (Finset.mem_inter.mp hw₂).2
          simp only [hw₁', hw₂', ↓reduceDIte, Subtype.mk.injEq] at h
          exact h)
    simpa [SimpleGraph.degree] using hbij.trans hdeg_v₀
  have hdiff_sdiff : (T.neighborFinset v₀ \ V').card + (T.neighborFinset v₀ ∩ V').card =
      (T.neighborFinset v₀).card := Finset.card_sdiff_add_card_inter _ _
  obtain ⟨ℓ, hℓ⟩ : (T.neighborFinset v₀ \ V').Nonempty := by
    rw [← Finset.card_pos]; have : 2 ≤ (T.neighborFinset v₀).card := hv₀2; omega
  rw [Finset.mem_sdiff] at hℓ
  have hℓ_deg : T.degree ℓ = 1 := by
    have hℓ_not : ¬ 2 ≤ T.degree ℓ := by simpa [V'] using hℓ.2
    have hℓ_pos := hpos_deg ℓ; omega
  have hv₀I : v₀ ∈ I := hleaf_nbr_I ℓ hℓ_deg v₀ ((mem_neighborFinset T v₀ ℓ).mp hℓ.1).symm
  rcases Finset.card_le_one_iff_subset_singleton.mp hcard_inter with ⟨u, hu_sub⟩
  have hu_nbr : u ∈ T.neighborFinset v₀ := by
    by_contra hu_in
    have hemp_inter : T.neighborFinset v₀ ∩ V' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have hz_eq := Finset.mem_singleton.mp (hu_sub hz); subst hz_eq
      exact hu_in (Finset.mem_inter.mp hz).1
    obtain ⟨u₀, hu₀⟩ : (T.neighborFinset v₀).Nonempty := by
      rw [← Finset.card_pos]; exact lt_of_lt_of_le (by omega) hv₀2
    obtain ⟨w₀, hw₀_nbr, _, hw₀_deg⟩ := h1 v₀ hv₀I u₀ hu₀
    have hw₀_V' : w₀ ∈ T.neighborFinset v₀ ∩ V' :=
      Finset.mem_inter.mpr ⟨hw₀_nbr, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, by
        have := hpos_deg w₀; omega⟩⟩
    simp [hemp_inter] at hw₀_V'
  obtain ⟨w, hw_nbr, hw_ne, hw_deg⟩ := h1 v₀ hv₀I u hu_nbr
  have hw_V' : w ∈ T.neighborFinset v₀ ∩ V' :=
    Finset.mem_inter.mpr ⟨hw_nbr, Finset.mem_filter.mpr ⟨Finset.mem_univ w, by
      have := hpos_deg w; omega⟩⟩
  exact hw_ne (Finset.mem_singleton.mp (hu_sub hw_V'))

/-- If `(I, R)` is a crosscut pair maximizing `I.card` in a finite nontrivial tree `T`, then
there is a vertex `v ∈ I` having at most one non-leaf neighbor in `T`. -/
theorem IsTree.exists_leaf_neighbor_of_max_isCrosscutPair
    [Fintype V] [DecidableEq V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {I : Finset V} {R : Finset (Sym2 V)} (hIR : T.IsCrosscutPair I R)
    (hmax : ∀ I' R', T.IsCrosscutPair I' R' → I'.card ≤ I.card) :
    ∃ v ∈ I, ∃ u ∈ T.neighborFinset v, ∀ w ∈ T.neighborFinset v, w ≠ u → T.degree w = 1 := by
  rcases hT.exists_leaf_neighbor_or_pendant_of_isCrosscutPair hIR with h1 | h2
  · exact h1
  · exfalso
    obtain ⟨hI, hR_eq, hcard⟩ := hIR
    obtain ⟨e, heR, u, v, rfl, hdeg⟩ := h2
    have heE : s(u, v) ∈ T.edgeFinset := (Finset.mem_filter.mp (hR_eq ▸ heR)).1
    have hadj : T.Adj u v := mem_edgeFinset.mp heE
    have hnotI : ∀ w ∈ s(u, v), w ∉ I := (Finset.mem_filter.mp (hR_eq ▸ heR)).2
    suffices hstep : ∀ (a b : V), T.Adj a b → a ∉ I → b ∉ I → s(a, b) ∈ R → T.degree b = 1 →
        False by
      rcases hdeg with hu1 | hv1
      · exact hstep v u hadj.symm (hnotI v (Sym2.mem_mk_right u v))
          (hnotI u (Sym2.mem_mk_left u v)) (Sym2.eq_swap ▸ heR) hu1
      · exact hstep u v hadj (hnotI u (Sym2.mem_mk_left u v))
          (hnotI v (Sym2.mem_mk_right u v)) heR hv1
    intro a b hab haI hbI heR' hb1
    let I' : Finset V := insert b I
    have hI'_ind : T.IsIndepSet (I' : Set V) := by
      intro x hx y hy hne hadj_xy
      simp only [I', Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hne rfl
      · obtain ⟨_, _, hw_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hb1
        have hy_eq : y = a := (hw_uniq y hadj_xy).trans (hw_uniq a hab.symm).symm
        exact haI (hy_eq ▸ hy)
      · obtain ⟨_, _, hw_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hb1
        have hx_eq : x = a := (hw_uniq x hadj_xy.symm).trans (hw_uniq a hab.symm).symm
        exact haI (hx_eq ▸ hx)
      · exact hI hx hy hne hadj_xy
    let R' : Finset (Sym2 V) := T.edgeFinset.filter (fun e' ↦ ∀ w ∈ e', w ∉ I')
    have hR'_sub : R' ⊆ R.erase s(a, b) := by
      intro e' he'
      rw [Finset.mem_filter] at he'
      rw [Finset.mem_erase, hR_eq, Finset.mem_filter]
      refine ⟨?_, he'.1, fun w hw hwI ↦ he'.2 w hw (Finset.mem_insert_of_mem hwI)⟩
      rintro rfl
      exact he'.2 b (Sym2.mem_mk_right a b) (Finset.mem_insert_self b I)
    have hR'_card : R'.card ≤ R.card - 1 := by
      rw [← Finset.card_erase_of_mem heR']; exact Finset.card_le_card hR'_sub
    have hI'_card : I'.card = I.card + 1 := Finset.card_insert_of_notMem hbI
    have hR_pos : 1 ≤ R.card := Finset.one_le_card.mpr ⟨s(a, b), heR'⟩
    have hle_cross : T.crosscutNumber ≤ I'.card + R'.card := crosscutNumber_le hI'_ind
    have hsum_eq : I'.card + R'.card = T.crosscutNumber := by omega
    have hle_max := hmax I' R' ⟨hI'_ind, rfl, hsum_eq⟩
    omega

end TreeDecomposition

/-! ### Pendant critical-edge theorem for trees with $\sigma(T) = \tau_{\mathrm{ind}}(T)$ -/

section PendantCriticalEdge

private lemma isCrosscutCriticalEdge_of_leaf_mem_minIndepCover [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (heq : T.crosscutNumber = T.indepCoveringNumber)
    {I : Finset V} (hvc : T.IsVertexCover (I : Set V)) (hind : T.IsIndepSet (I : Set V))
    (hcard : I.card = T.indepCoveringNumber)
    {u v : V} (hvI : v ∈ I) (hadj : T.Adj u v) (hdeg : T.degree v = 1) :
    T.IsCrosscutCriticalEdge s(u, v) := by
  classical
  refine ⟨mem_edgeFinset.mpr hadj, ?_⟩
  let T' : SimpleGraph V := T.deleteEdges {s(u, v)}
  let I' : Finset V := I.erase v
  have hI'_ind : T'.IsIndepSet (I' : Set V) := fun x hx y hy hne hadj' ↦
    hind (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hne hadj'.1
  have hR'_empty : (T'.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∉ I') = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [Finset.mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj_xy : T'.Adj x y := by simpa using he.1
      have hne_edge : s(x, y) ≠ s(u, v) := by
        intro h
        have hnot := hadj_xy.2
        rw [fromEdgeSet_adj] at hnot
        exact hnot ⟨Set.mem_singleton_of_eq h, hadj_xy.1.ne⟩
      rcases hvc hadj_xy.1 with hxI | hyI
      · have hxv : x ≠ v := by
          rintro rfl
          obtain ⟨_, _, hw_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
          have hy_eq : y = u := (hw_uniq y hadj_xy.1).trans (hw_uniq u hadj.symm).symm
          exact hne_edge (hy_eq ▸ Sym2.eq_swap)
        exact he.2 x (Sym2.mem_mk_left x y) (Finset.mem_erase.mpr ⟨hxv, hxI⟩)
      · have hyv : y ≠ v := by
          rintro rfl
          obtain ⟨_, _, hw_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
          have hx_eq : x = u := (hw_uniq x hadj_xy.1.symm).trans (hw_uniq u hadj.symm).symm
          exact hne_edge (hx_eq ▸ rfl)
        exact he.2 y (Sym2.mem_mk_right x y) (Finset.mem_erase.mpr ⟨hyv, hyI⟩)
  have hle : T'.crosscutNumber ≤ I'.card := by
    have h0 := crosscutNumber_le (G := T') hI'_ind
    simpa [hR'_empty] using h0
  have hI'_card : I'.card = I.card - 1 := Finset.card_erase_of_mem hvI
  have hcongr := crosscutNumber_congr_decidable T' (Classical.decRel _) inferInstance
  dsimp only [T'] at hle hcongr
  omega

/-- **Pendant critical-edge theorem**: In any finite tree `T` with
$\sigma(T) = \tau_{\mathrm{ind}}(T)$ and at least one crosscut-critical edge, every minimum
independent vertex cover `I` contains a leaf of `T` incident to a crosscut-critical edge. -/
theorem IsTree.exists_pendant_criticalEdge_leaf_mem
    [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (heq : T.crosscutNumber = T.indepCoveringNumber)
    (hcrit : ∃ e, T.IsCrosscutCriticalEdge e)
    {I : Finset V} (hvc : T.IsVertexCover (I : Set V)) (hind : T.IsIndepSet (I : Set V))
    (hcard : I.card = T.indepCoveringNumber) :
    ∃ u v : V, v ∈ I ∧ T.Adj u v ∧ T.degree v = 1 ∧ T.IsCrosscutCriticalEdge s(u, v) := by
  classical
  by_contra hno
  obtain ⟨e₀, he₀_crit⟩ := hcrit
  have he₀E : e₀ ∈ T.edgeFinset := he₀_crit.1
  have hnt : Nontrivial V := by
    induction e₀ using Sym2.ind with
    | _ a b => exact ⟨⟨a, b, (mem_edgeFinset.mp he₀E).ne⟩⟩
  have hdeg_I : ∀ v ∈ I, 2 ≤ T.degree v := by
    intro v hvI
    have h1 := hT.one_le_degree v
    by_contra hlt
    have hdeg1 : T.degree v = 1 := by omega
    obtain ⟨u, hadj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg1
    exact hno ⟨u, v, hvI, hadj.symm, hdeg1,
      isCrosscutCriticalEdge_of_leaf_mem_minIndepCover heq hvc hind hcard hvI hadj.symm hdeg1⟩
  let t : {v // v ∈ I} → Finset V := fun v ↦ T.neighborFinset v.1
  have hhall : ∀ S : Finset {v // v ∈ I}, S.card ≤ (S.biUnion t).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    let S₀ : Finset V := S.image Subtype.val
    let N₀ : Finset V := S.biUnion t
    have hS₀_card : S₀.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hS₀_sub : S₀ ⊆ I := fun x hx ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact v.2
    have hdisj : Disjoint S₀ N₀ := by
      rw [Finset.disjoint_left]
      intro x hxS hxN
      obtain ⟨v, _, hx_mem⟩ := Finset.mem_biUnion.mp hxN
      exact hind (hS₀_sub hxS) v.2 ((mem_neighborFinset T v.1 x).mp hx_mem).ne'
        ((mem_neighborFinset T v.1 x).mp hx_mem).symm
    have : Nonempty ↥(S₀ ∪ N₀) :=
      (hSne.image Subtype.val |>.mono Finset.subset_union_left).to_subtype
    let H : SimpleGraph ↥(S₀ ∪ N₀) := T.induce ((S₀ ∪ N₀ : Finset V) : Set V)
    have hH_edges : H.edgeFinset.card + 1 ≤ (S₀ ∪ N₀).card := by
      have h1 := card_edgeFinset_le_of_isAcyclic H (hT.isAcyclic.induce _)
      rwa [Fintype.card_coe] at h1
    let pairs : Finset (V × V) := S₀.biUnion fun v ↦ (T.neighborFinset v).image (fun w ↦ (v, w))
    have hpairs_mem : ∀ p ∈ pairs, p.1 ∈ S₀ ∧ p.2 ∈ N₀ ∧ T.Adj p.1 p.2 := by
      intro p hp
      obtain ⟨v, hvS, hpv⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨w, hwN, rfl⟩ := Finset.mem_image.mp hpv
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hvS
      exact ⟨hvS, Finset.mem_biUnion.mpr ⟨u, huS, hwN⟩, (mem_neighborFinset T u.1 w).mp hwN⟩
    have hpairs_card : pairs.card = ∑ v ∈ S₀, T.degree v := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
          SimpleGraph.degree]
      · intro v₁ _ v₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨_, _, h_eq⟩ := Finset.mem_image.mp hp₂
        exact hne (Prod.mk.inj h_eq).1.symm
    have hsum_le : ∑ v ∈ S₀, T.degree v ≤ H.edgeFinset.card := by
      rw [← hpairs_card, ← Finset.card_attach]
      refine Finset.card_le_card_of_injOn
        (fun p ↦ s(⟨p.1.1, Finset.mem_union_left _ (hpairs_mem p.1 p.2).1⟩,
          ⟨p.1.2, Finset.mem_union_right _ (hpairs_mem p.1 p.2).2.1⟩))
        (fun p _ ↦ mem_edgeFinset.mpr (hpairs_mem p.1 p.2).2.2)
        (fun p₁ _ p₂ _ h_eq ↦ by
          rw [Sym2.eq_iff, Subtype.mk.injEq, Subtype.mk.injEq] at h_eq
          rcases h_eq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Subtype.ext (Prod.ext h1 h2)
          · exfalso
            have hp1 : p₁.1.1 ∈ S₀ := (hpairs_mem p₁.1 p₁.2).1
            have h1' : p₁.1.1 = p₂.1.2 := congrArg Subtype.val h1
            rw [h1'] at hp1
            exact Finset.disjoint_left.mp hdisj hp1 (hpairs_mem p₂.1 p₂.2).2.1)
    rw [Finset.card_union_of_disjoint hdisj] at hH_edges
    dsimp only [N₀] at hH_edges
    have h2S : 2 * S₀.card ≤ ∑ v ∈ S₀, T.degree v := by
      have hsum2 : ∑ _v ∈ S₀, 2 ≤ ∑ v ∈ S₀, T.degree v :=
        Finset.sum_le_sum fun v hv ↦ hdeg_I v (hS₀_sub hv)
      simpa [mul_comm] using hsum2
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  let T₀ : SimpleGraph V := T.deleteEdges {e₀}
  obtain ⟨I', hI'_ind, hI'_card⟩ := exists_isIndepSet_crosscutNumber_eq T₀
  let R' : Finset (Sym2 V) := T₀.edgeFinset.filter (fun e ↦ ∀ w ∈ e, w ∉ I')
  change I'.card + R'.card = T₀.crosscutNumber at hI'_card
  have hI_pos : 1 ≤ I.card := by
    induction e₀ using Sym2.ind with
    | _ a b =>
      rcases hvc (mem_edgeFinset.mp he₀E) with ha | hb
      · exact Finset.one_le_card.mpr ⟨a, ha⟩
      · exact Finset.one_le_card.mpr ⟨b, hb⟩
  have hcrit_le : I'.card + R'.card ≤ I.card - 1 := by
    have h2 := he₀_crit.2
    rw [crosscutNumber_congr_decidable T₀ (Classical.decRel _) inferInstance] at h2
    omega
  have hf_not_I : ∀ v : {v // v ∈ I}, f v ∉ I := fun v hvI ↦
    hind v.2 hvI ((mem_neighborFinset T v.1 (f v)).mp (hf_mem v)).ne
      ((mem_neighborFinset T v.1 (f v)).mp (hf_mem v))
  let D : Finset {v // v ∈ I} := I.attach.filter (fun v ↦ v.1 ∉ I')
  let U : Finset {v // v ∈ I} := D.filter (fun v ↦ f v ∈ I')
  let W : Finset {v // v ∈ I} := D.filter (fun v ↦ f v ∉ I')
  have hD_card : D.card + (I ∩ I').card = I.card := by
    have hbij : D.card = (I \ I').card :=
      Finset.card_bij (fun v _ ↦ v.1)
        (fun v hv ↦ Finset.mem_sdiff.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_sdiff.mp hx).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_sdiff.mp hx).2⟩, rfl⟩)
    rw [hbij]; exact Finset.card_sdiff_add_card_inter I I'
  have hUW_card : U.card + W.card = D.card := by
    have hdisj : Disjoint U W := by
      rw [Finset.disjoint_left]; intro v hvU hvW
      exact (Finset.mem_filter.mp hvW).2 (Finset.mem_filter.mp hvU).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext v; simp only [U, W, Finset.mem_union, Finset.mem_filter]; grind
  have hU_le : U.card ≤ (I' \ I).card := by
    rw [← Finset.card_image_of_injective U hf_inj]
    refine Finset.card_le_card fun y hy ↦ ?_
    obtain ⟨v, hvU, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hvU).2, hf_not_I v⟩
  have hI'_card_eq : (I' \ I).card + (I ∩ I').card = I'.card := by
    rw [Finset.inter_comm I I']; exact Finset.card_sdiff_add_card_inter I' I
  let m : {v // v ∈ I} → Sym2 V := fun v ↦ s(v.1, f v)
  have hm_inj : Function.Injective m := by
    intro v₁ v₂ h_eq
    rw [Sym2.eq_iff] at h_eq
    rcases h_eq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exact absurd (h1 ▸ v₁.2) (hf_not_I v₂)
  have hW_sub : W.image m ⊆ insert e₀ R' := by
    intro e he
    obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp he
    have hwD := (Finset.mem_filter.mp hwW).1
    have hwI' : w.1 ∉ I' := (Finset.mem_filter.mp hwD).2
    have hfwI' : f w ∉ I' := (Finset.mem_filter.mp hwW).2
    by_cases he_eq : m w = e₀
    · exact Finset.mem_insert.mpr (Or.inl he_eq)
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨?_, ?_⟩))
      · dsimp only [m]
        rw [mem_edgeFinset, mem_edgeSet, deleteEdges_adj]
        exact ⟨(mem_neighborFinset T w.1 (f w)).mp (hf_mem w),
          fun hadj_s ↦ he_eq (Set.mem_singleton_iff.mp hadj_s)⟩
      · intro z hz; rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
  have hW_le : W.card ≤ R'.card + 1 := by
    rw [← Finset.card_image_of_injective W hm_inj]
    exact (Finset.card_le_card hW_sub).trans (Finset.card_insert_le _ _)
  have he₀_in_W : e₀ ∈ W.image m := by
    by_contra he₀_not
    have hW_sub' : W.image m ⊆ R' := fun e he ↦ by
      rcases Finset.mem_insert.mp (hW_sub he) with rfl | heR'
      · exact absurd he he₀_not
      · exact heR'
    have hW_le' : W.card ≤ R'.card := by
      rw [← Finset.card_image_of_injective W hm_inj]; exact Finset.card_le_card hW_sub'
    omega
  obtain ⟨w₀, hw₀W, hw₀_eq⟩ := Finset.mem_image.mp he₀_in_W
  have hY_eq : U.image f = I' \ I := Finset.eq_of_subset_of_card_le
    (fun y hy ↦ by
      obtain ⟨v, hvU, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hvU).2, hf_not_I v⟩)
    (by rw [Finset.card_image_of_injective U hf_inj]; omega)
  have hR'_eq : W.image m = insert e₀ R' := by
    refine Finset.eq_of_subset_of_card_le hW_sub ?_
    rw [Finset.card_image_of_injective W hm_inj]
    have h_ins := Finset.card_insert_le e₀ R'
    omega
  let X : Finset V := (insert w₀ U).image Subtype.val
  let Y : Finset V := U.image f
  have hw₀_not_U : w₀ ∉ U := fun h ↦
    (Finset.mem_filter.mp hw₀W).2 (Finset.mem_filter.mp h).2
  have hX_card : X.card = U.card + 1 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_insert_of_notMem hw₀_not_U]
  have hY_card : Y.card = U.card := Finset.card_image_of_injective U hf_inj
  have hXY_disj : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro x hxX hxY
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxX
    have hxY' : v.1 ∈ I' \ I := by simp [Y, hY_eq] at hxY
    exact (Finset.mem_sdiff.mp hxY').2 v.2
  have : Nonempty ↥(X ∪ Y) :=
    ⟨w₀.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₀, Finset.mem_insert_self _ _, rfl⟩)⟩
  let HXY : SimpleGraph ↥(X ∪ Y) := T.induce ((X ∪ Y : Finset V) : Set V)
  have hHXY_edges : HXY.edgeFinset.card ≤ 2 * U.card := by
    have h1 := card_edgeFinset_le_of_isAcyclic HXY (hT.isAcyclic.induce _)
    rw [Fintype.card_coe, Finset.card_union_of_disjoint hXY_disj, hX_card, hY_card] at h1; omega
  have hnbr_in_Y : ∀ v ∈ insert w₀ U, ∀ b ∈ T.neighborFinset v.1, b ∉ Y →
      v = w₀ ∧ b = f w₀ := by
    intro v hv b hbN hbY
    have hvI' : v.1 ∉ I' := by
      rcases Finset.mem_insert.mp hv with rfl | hvU
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw₀W).1).2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hvU).1).2
    have hbI : b ∉ I := fun hbI ↦
      hind v.2 hbI ((mem_neighborFinset T v.1 b).mp hbN).ne ((mem_neighborFinset T v.1 b).mp hbN)
    have hbI' : b ∉ I' := fun hbI' ↦ by
      apply hbY
      have : b ∈ I' \ I := Finset.mem_sdiff.mpr ⟨hbI', hbI⟩
      simpa [Y, hY_eq] using this
    have he_mem : s(v.1, b) ∈ insert e₀ R' := by
      by_cases he_eq : s(v.1, b) = e₀
      · exact Finset.mem_insert.mpr (Or.inl he_eq)
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨?_, ?_⟩))
        · rw [mem_edgeFinset, mem_edgeSet, deleteEdges_adj]
          exact ⟨(mem_neighborFinset T v.1 b).mp hbN,
            fun hadj_s ↦ he_eq (Set.mem_singleton_iff.mp hadj_s)⟩
        · intro z hz; rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
    rw [← hR'_eq] at he_mem
    obtain ⟨w, hwW, hw_eq⟩ := Finset.mem_image.mp he_mem
    rw [Sym2.eq_iff] at hw_eq
    rcases hw_eq with ⟨hvw, hbfw⟩ | ⟨hvw, _⟩
    · have hv_eq_w : v = w := Subtype.ext hvw.symm
      subst hv_eq_w
      rcases Finset.mem_insert.mp hv with rfl | hvU
      · exact ⟨rfl, hbfw.symm⟩
      · exact absurd (Finset.mem_filter.mp hvU).2 (Finset.mem_filter.mp hwW).2
    · exact absurd (hvw ▸ w.2) hbI
  let pairsXY : Finset (V × V) :=
    (insert w₀ U).biUnion fun v ↦ (T.neighborFinset v.1 ∩ Y).image (fun b ↦ (v.1, b))
  have hpairsXY_card : pairsXY.card = ∑ v ∈ insert w₀ U, (T.neighborFinset v.1 ∩ Y).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun v _ ↦
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)
    · intro v₁ _ v₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, h_eq⟩ := Finset.mem_image.mp hp₂
      exact hne (Subtype.ext (Prod.mk.inj h_eq).1.symm)
  have h2U1 : 2 * U.card + 1 ≤ pairsXY.card := by
    rw [hpairsXY_card, Finset.sum_insert hw₀_not_U]
    have hsumU : 2 * U.card ≤ ∑ u ∈ U, (T.neighborFinset u.1 ∩ Y).card := by
      have hleU : ∑ _u ∈ U, 2 ≤ ∑ u ∈ U, (T.neighborFinset u.1 ∩ Y).card :=
        Finset.sum_le_sum fun u huU ↦ by
          have hsub_u : T.neighborFinset u.1 ⊆ Y := fun b hbN ↦ by
            by_contra hbY
            exact hw₀_not_U ((hnbr_in_Y u (Finset.mem_insert_of_mem huU) b hbN hbY).1 ▸ huU)
          rw [Finset.inter_eq_left.mpr hsub_u]; exact hdeg_I u.1 u.2
      simpa [mul_comm] using hleU
    have hw₀_ge1 : 1 ≤ (T.neighborFinset w₀.1 ∩ Y).card := by
      have hsub_w₀ : T.neighborFinset w₀.1 \ {f w₀} ⊆ T.neighborFinset w₀.1 ∩ Y := fun b hb ↦ by
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hb
        refine Finset.mem_inter.mpr ⟨hb.1, ?_⟩
        by_contra hbY
        exact hb.2 (hnbr_in_Y w₀ (Finset.mem_insert_self _ _) b hb.1 hbY).2
      have hdiff_sdiff := Finset.card_sdiff_add_card_inter (T.neighborFinset w₀.1) {f w₀}
      have hle1 : (T.neighborFinset w₀.1 ∩ {f w₀}).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
      have hdeg2 : 2 ≤ (T.neighborFinset w₀.1).card := hdeg_I w₀.1 w₀.2
      have := Finset.card_le_card hsub_w₀; omega
    omega
  have hpairsXY_mem : ∀ p ∈ pairsXY, p.1 ∈ X ∧ p.2 ∈ T.neighborFinset p.1 ∩ Y := by
    intro p hp
    obtain ⟨v, hv, hpx⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpx
    exact ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, hb⟩
  have hpairsXY_le : pairsXY.card ≤ HXY.edgeFinset.card := by
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn
      (fun p ↦ s(⟨p.1.1, Finset.mem_union_left _ (hpairsXY_mem p.1 p.2).1⟩,
        ⟨p.1.2, Finset.mem_union_right _ (Finset.mem_inter.mp (hpairsXY_mem p.1 p.2).2).2⟩))
      (fun p _ ↦ mem_edgeFinset.mpr
        ((mem_neighborFinset T p.1.1 p.1.2).mp (Finset.mem_inter.mp (hpairsXY_mem p.1 p.2).2).1))
      (fun p₁ _ p₂ _ h_eq ↦ by
        rw [Sym2.eq_iff, Subtype.mk.injEq, Subtype.mk.injEq] at h_eq
        rcases h_eq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Subtype.ext (Prod.ext h1 h2)
        · exfalso
          have hp1 : p₁.1.1 ∈ X := (hpairsXY_mem p₁.1 p₁.2).1
          have h1' : p₁.1.1 = p₂.1.2 := congrArg Subtype.val h1
          rw [h1'] at hp1
          exact Finset.disjoint_left.mp hXY_disj hp1
            (Finset.mem_inter.mp (hpairsXY_mem p₂.1 p₂.2).2).2)
  omega

/-- In any strongly edge-critical finite tree `T`, every minimum independent vertex cover `I`
contains a leaf `u` whose incident pendant edge `e = s(u, v)` is crosscut-critical. -/
theorem IsStronglyEdgeCritical.exists_pendant_leaf_mem_indepCover_critical
    [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsStronglyEdgeCritical)
    {I : Finset V} (hvc : T.IsVertexCover (I : Set V)) (hind : T.IsIndepSet (I : Set V))
    (hcard : I.card = T.indepCoveringNumber) :
    ∃ (e : Sym2 V) (u v : V),
      e ∈ T.edgeFinset ∧ e = s(u, v) ∧ u ∈ I ∧ T.degree u = 1 ∧ T.IsCrosscutCriticalEdge e := by
  obtain ⟨v, u, huI, hvu, hdeg, hcrit⟩ :=
    hT.1.exists_pendant_criticalEdge_leaf_mem hT.2.2.1 hT.2.2.2 hvc hind hcard
  exact ⟨s(u, v), u, v, mem_edgeFinset.mpr hvu.symm, rfl, huI, hdeg, Sym2.eq_swap ▸ hcrit⟩

end PendantCriticalEdge

/-! ### Cycle crosscut formula -/

section CycleGraph

/-- For every `k ≥ 3`, the crosscut number of the cycle graph $C_k$ is `(k + 1) / 2`. -/
theorem crosscutNumber_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).crosscutNumber = (k + 1) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  refine le_antisymm ?_ ?_
  · let I : Finset (Fin (m + 3)) :=
      Finset.univ.filter fun i : Fin (m + 3) ↦ i.val % 2 = 0 ∧ i.val + 1 < m + 3
    have hI_ind : (cycleGraph (m + 3)).IsIndepSet (I : Set (Fin (m + 3))) := by
      intro a ha b hb hne hadj
      simp only [I, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      rw [cycleGraph_adj] at hadj
      suffices hstep : ∀ x y : Fin (m + 3), y - x = 1 →
          x.val % 2 = 0 → x.val + 1 < m + 3 → y.val % 2 = 0 → False by
        rcases hadj with h1 | h2
        · exact hstep b a h1 hb.1 hb.2 ha.1
        · exact hstep a b h2 ha.1 ha.2 hb.1
      intro x y hyx hx_even hx_lt hy_even
      have hy_eq : y = x + 1 := by
        rw [sub_eq_iff_eq_add] at hyx
        exact hyx.trans (add_comm 1 x)
      subst hy_eq
      have hval : (x + 1).val = x.val + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3),
          Nat.mod_eq_of_lt (by omega)]
      omega
    have hI_eq_img : I = (Finset.range ((m + 3) / 2)).image
        (fun j ↦ (⟨(2 * j) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3))) := by
      ext i
      have hi := i.isLt
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range, Fin.ext_iff]
      constructor
      · rintro ⟨heven, hlt⟩
        have hlt2 : 2 * (i.val / 2) < m + 3 := by omega
        exact ⟨i.val / 2, by omega, by rw [Nat.mod_eq_of_lt hlt2]; omega⟩
      · rintro ⟨j, hj, hj_eq⟩
        have hlt2 : 2 * j < m + 3 := by omega
        rw [Nat.mod_eq_of_lt hlt2] at hj_eq
        omega
    have hI_card : I.card = (m + 3) / 2 := by
      rw [hI_eq_img, Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb h
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      have hv := congrArg Fin.val h
      dsimp only at hv
      rw [Nat.mod_eq_of_lt (by omega : 2 * a < m + 3),
        Nat.mod_eq_of_lt (by omega : 2 * b < m + 3)] at hv
      omega
    let R := (cycleGraph (m + 3)).edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∉ I)
    let e_last : Sym2 (Fin (m + 3)) := s(⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩)
    have hR_sub : R ⊆ if m % 2 = 0 then ({e_last} : Finset (Sym2 (Fin (m + 3)))) else ∅ := by
      intro e he
      rw [Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : (cycleGraph (m + 3)).Adj a b := by simpa using he.1
        have haI : a ∉ I := he.2 a (Sym2.mem_mk_left a b)
        have hbI : b ∉ I := he.2 b (Sym2.mem_mk_right a b)
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at haI hbI
        rw [cycleGraph_adj] at hadj
        have hstep : ∀ x y : Fin (m + 3), y - x = 1 →
            (x.val % 2 = 0 → ¬ x.val + 1 < m + 3) →
            (y.val % 2 = 0 → ¬ y.val + 1 < m + 3) →
            s(x, y) ∈ if m % 2 = 0 then ({e_last} : Finset (Sym2 (Fin (m + 3)))) else ∅ := by
          intro x y hyx hx hy
          have hy_eq : y = x + 1 := by
            rw [sub_eq_iff_eq_add] at hyx
            exact hyx.trans (add_comm 1 x)
          subst hy_eq
          have hx_isLt := x.isLt
          have hval : (x + 1).val = (x.val + 1) % (m + 3) := by
            rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
          have hx_lt : x.val < m + 2 := by
            by_contra hge
            have hx_eq : x.val = m + 2 := by omega
            have h0 : (x + 1).val = 0 := by rw [hval, hx_eq]; norm_num
            exact hy (by omega) (by omega)
          have hx_odd : x.val % 2 = 1 := by omega
          have hx1_val : (x + 1).val = x.val + 1 := by rw [hval, Nat.mod_eq_of_lt (by omega)]
          have hx_eq_m1 : x.val = m + 1 := by omega
          have hm_even : m % 2 = 0 := by omega
          simp only [hm_even, ↓reduceIte, Finset.mem_singleton, e_last, Sym2.eq_iff]
          exact Or.inl ⟨Fin.ext hx_eq_m1, Fin.ext (by dsimp only; omega)⟩
        rcases hadj with h1 | h2
        · rw [Sym2.eq_swap]; exact hstep b a h1 hbI haI
        · exact hstep a b h2 haI hbI
    have hR_card : R.card ≤ if m % 2 = 0 then 1 else 0 := by
      refine (Finset.card_le_card hR_sub).trans ?_; split_ifs <;> simp
    have hle := crosscutNumber_le (G := cycleGraph (m + 3)) hI_ind
    have hR_eq : ∀ (inst : DecidablePred fun e : Sym2 (Fin (m + 3)) ↦ ∀ v ∈ e, v ∉ I),
        @Finset.filter _ _ inst (cycleGraph (m + 3)).edgeFinset = R := fun _ ↦ by ext e; simp [R]
    rw [hR_eq] at hle
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte] at hR_card; omega
    · simp only [hm, ↓reduceIte] at hR_card; omega
  · refine le_crosscutNumber_iff.mpr fun I _ ↦ ?_
    let R := (cycleGraph (m + 3)).edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∉ I)
    let covered : Finset (Fin (m + 3)) := Finset.univ.filter fun i ↦ s(i, i + 1) ∉ R
    have he_inj : Function.Injective (fun i : Fin (m + 3) ↦ s(i, i + 1)) := by
      intro i j h
      have hi := i.isLt
      have hj_lt := j.isLt
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        have hv1 : i.val = (j.val + 1) % (m + 3) := by
          have := congrArg Fin.val h1
          rwa [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3)] at this
        have hv2 : (i.val + 1) % (m + 3) = j.val := by
          have := congrArg Fin.val h2
          rwa [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3)] at this
        by_cases hj : j.val + 1 < m + 3
        · rw [Nat.mod_eq_of_lt hj] at hv1
          rw [hv1] at hv2
          by_cases hj2 : j.val + 1 + 1 < m + 3
          · rw [Nat.mod_eq_of_lt hj2] at hv2; omega
          · have hj_eq : j.val = m + 1 := by omega
            rw [hj_eq] at hv2; simp at hv2
        · have hj_eq : j.val = m + 2 := by omega
          rw [hj_eq, Nat.mod_self] at hv1
          rw [hv1, Nat.mod_eq_of_lt (by omega : 1 < m + 3)] at hv2; omega
    have huncov_le : (Finset.univ \ covered).card ≤ R.card := by
      rw [← Finset.card_image_of_injective _ he_inj]
      refine Finset.card_le_card fun e he ↦ ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      simp only [covered, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
        not_not] at hi
      exact hi
    have hcov_sub : covered ⊆ I ∪ I.image (· - 1) := by
      intro i hi
      simp only [covered, R, Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeFinset,
        not_and, not_forall, not_not] at hi
      have hadj : (cycleGraph (m + 3)).Adj i (i + 1) := by
        rw [cycleGraph_adj]; exact Or.inr (add_sub_cancel_left i 1)
      obtain ⟨w, hw_mem, hwI⟩ := hi hadj
      rw [Sym2.mem_iff] at hw_mem
      rcases hw_mem with rfl | rfl
      · exact Finset.mem_union_left _ hwI
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i + 1, hwI, add_sub_cancel_right i 1⟩)
    have hcov_le : covered.card ≤ 2 * I.card := by
      calc covered.card
        _ ≤ (I ∪ I.image (· - 1)).card := Finset.card_le_card hcov_sub
        _ ≤ I.card + (I.image (· - 1)).card := Finset.card_union_le _ _
        _ ≤ I.card + I.card := add_le_add_right Finset.card_image_le _
        _ = 2 * I.card := by omega
    have htot : m + 3 ≤ covered.card + R.card := by
      have hcard_sdiff : (Finset.univ \ covered).card + covered.card =
          (Finset.univ : Finset (Fin (m + 3))).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ covered)
      rw [Finset.card_univ, Fintype.card_fin] at hcard_sdiff; omega
    have hR_eq : ∀ (inst : DecidablePred fun e : Sym2 (Fin (m + 3)) ↦ ∀ v ∈ e, v ∉ I),
        @Finset.filter _ _ inst (cycleGraph (m + 3)).edgeFinset = R := fun _ ↦ by ext e; simp [R]
    rw [hR_eq]
    omega

end CycleGraph

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma vertexCoverNum_toNat_ge_two_of_two_disjoint_edges
    [Finite V] [DecidableEq V] (G : SimpleGraph V)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hdisj : ({a, b} : Finset V) ∩ ({c, d} : Finset V) = ∅) :
    2 ≤ G.vertexCoverNum.toNat := by
  classical
  rw [← ENat.natCast_le_natCast, ENat.natCast_toNat vertexCoverNum_ne_top_of_finite]
  refine le_iInf₂ fun S hvc ↦ ?_
  by_contra hlt; push Not at hlt
  have hfin : S.Finite := Set.toFinite S
  have hcard_lt : hfin.toFinset.card < 2 := by
    have henc : (hfin.toFinset.card : ℕ∞) = S.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    rw [← henc] at hlt; exact Nat.cast_lt.mp hlt
  have h1 : a ∈ hfin.toFinset ∨ b ∈ hfin.toFinset := by simpa using hvc hab
  have h2 : c ∈ hfin.toFinset ∨ d ∈ hfin.toFinset := by simpa using hvc hcd
  obtain ⟨x, hx1, hx2⟩ : ∃ x ∈ ({a, b} : Finset V), x ∈ hfin.toFinset := by
    rcases h1 with h | h <;> [exact ⟨a, by simp, h⟩; exact ⟨b, by simp, h⟩]
  obtain ⟨y, hy1, hy2⟩ : ∃ y ∈ ({c, d} : Finset V), y ∈ hfin.toFinset := by
    rcases h2 with h | h <;> [exact ⟨c, by simp, h⟩; exact ⟨d, by simp, h⟩]
  have hxy : x ≠ y := by
    rintro rfl
    have hmem : x ∈ ({a, b} : Finset V) ∩ ({c, d} : Finset V) := Finset.mem_inter.mpr ⟨hx1, hy1⟩
    rw [hdisj] at hmem; simp at hmem
  have hge2 : 2 ≤ hfin.toFinset.card := Finset.one_lt_card.mpr ⟨x, hx2, y, hy2, hxy⟩
  omega

/-- `pathGraph 4` is strongly edge-critical with $\tau = \sigma = \tau_{\mathrm{ind}} = 2$. -/
theorem crosscutNumber_pathGraph_four : (pathGraph 4).crosscutNumber = 2 := by
  decide

theorem indepCoveringNumber_pathGraph_four : (pathGraph 4).indepCoveringNumber = 2 := by
  have hbip : (pathGraph 4).IsBipartite := (isTree_pathGraph_add_one 3).isBipartite
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin 4) := {0, 2}
    have hvc : (pathGraph 4).IsVertexCover (S : Set (Fin 4)) := by
      intro u v hadj; fin_cases u <;> fin_cases v <;> simp_all [S, pathGraph_adj]
    have hind : (pathGraph 4).IsIndepSet (S : Set (Fin 4)) := by
      intro u hu v hv hne hadj; fin_cases u <;> fin_cases v <;> simp_all [S, pathGraph_adj]
    exact (hbip.indepCoveringNumber_le hvc hind).trans (by decide)
  · calc 2
      _ = (pathGraph 4).crosscutNumber := crosscutNumber_pathGraph_four.symm
      _ ≤ (pathGraph 4).indepCoveringNumber := hbip.crosscutNumber_le_indepCoveringNumber

theorem vertexCoverNum_pathGraph_four : (pathGraph 4).vertexCoverNum.toNat = 2 :=
  le_antisymm
    ((vertexCoverNum_toNat_le_crosscutNumber (pathGraph 4)).trans
      (by rw [crosscutNumber_pathGraph_four]))
    (vertexCoverNum_toNat_ge_two_of_two_disjoint_edges (pathGraph 4)
      (a := 0) (b := 1) (c := 2) (d := 3) (by decide) (by decide) (by decide))

theorem isCrosscutCriticalEdge_pathGraph_four : (pathGraph 4).IsCrosscutCriticalEdge s(0, 1) := by
  classical
  refine ⟨by decide, ?_⟩
  rw [crosscutNumber_pathGraph_four,
    crosscutNumber_congr_decidable _ (Classical.decRel _) inferInstance]
  decide

theorem isStronglyEdgeCritical_pathGraph_four : (pathGraph 4).IsStronglyEdgeCritical :=
  ⟨isTree_pathGraph_add_one 3,
    vertexCoverNum_pathGraph_four.trans crosscutNumber_pathGraph_four.symm,
    crosscutNumber_pathGraph_four.trans indepCoveringNumber_pathGraph_four.symm,
    ⟨s(0, 1), isCrosscutCriticalEdge_pathGraph_four⟩⟩

/-- `starGraph (0 : Fin 4)` (4 vertices, 3 edges) has $\sigma = \tau_{\mathrm{ind}} = 1$, yet has
no crosscut-critical edge. -/
theorem crosscutNumber_starGraph_four : (starGraph (0 : Fin 4)).crosscutNumber = 1 := by
  decide

theorem indepCoveringNumber_starGraph_four : (starGraph (0 : Fin 4)).indepCoveringNumber = 1 := by
  have hbip : (starGraph (0 : Fin 4)).IsBipartite := (isTree_starGraph (0 : Fin 4)).isBipartite
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin 4) := {0}
    have hvc : (starGraph (0 : Fin 4)).IsVertexCover (S : Set (Fin 4)) := by
      intro u v hadj; fin_cases u <;> fin_cases v <;> simp_all [S]
    have hind : (starGraph (0 : Fin 4)).IsIndepSet (S : Set (Fin 4)) := by
      intro u hu v hv hne hadj; fin_cases u <;> fin_cases v <;> simp_all [S]
    exact (hbip.indepCoveringNumber_le hvc hind).trans (by decide)
  · calc 1
      _ = (starGraph (0 : Fin 4)).crosscutNumber := crosscutNumber_starGraph_four.symm
      _ ≤ (starGraph (0 : Fin 4)).indepCoveringNumber := hbip.crosscutNumber_le_indepCoveringNumber

theorem not_exists_isCrosscutCriticalEdge_starGraph_four :
    ¬ ∃ e, (starGraph (0 : Fin 4)).IsCrosscutCriticalEdge e := by
  classical
  rintro ⟨e, heE, hcrit⟩
  rw [crosscutNumber_starGraph_four,
    crosscutNumber_congr_decidable _ (Classical.decRel _) inferInstance] at hcrit
  induction e using Sym2.ind with
  | _ u v =>
    fin_cases u <;> fin_cases v <;> simp at heE <;> revert hcrit <;> decide

/-- The double star on `Fin 8` obtained by joining two `K_{1,3}` stars (centered at `0` with
leaves `1, 2, 3`, and centered at `4` with leaves `5, 6, 7`) by the central edge `s(0, 4)`. -/
def doubleStarThree : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun u v ↦
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (u = 4 ∧ (v = 5 ∨ v = 6 ∨ v = 7))

instance : DecidableRel doubleStarThree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ _))

@[simp]
theorem doubleStarThree_adj_iff {u v : Fin 8} :
    doubleStarThree.Adj u v ↔
      u ≠ v ∧
        (((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨ (u = 4 ∧ (v = 5 ∨ v = 6 ∨ v = 7))) ∨
         ((v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4)) ∨ (v = 4 ∧ (u = 5 ∨ u = 6 ∨ u = 7)))) :=
  Iff.rfl

theorem isTree_doubleStarThree : doubleStarThree.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have h0 : ∀ x : Fin 8, doubleStarThree.Reachable 0 x := by
      intro x
      fin_cases x
      · exact Reachable.refl 0
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (by decide : doubleStarThree.Adj 0 4)).trans
          (Adj.reachable (by decide))
      · exact (Adj.reachable (by decide : doubleStarThree.Adj 0 4)).trans
          (Adj.reachable (by decide))
      · exact (Adj.reachable (by decide : doubleStarThree.Adj 0 4)).trans
          (Adj.reachable (by decide))
    exact (h0 u).symm.trans (h0 v)
  · have hedge : Nat.card doubleStarThree.edgeSet = doubleStarThree.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
    rw [hedge, Nat.card_eq_fintype_card]
    decide

private lemma triple_leaf_bound {I : Finset (Fin 8)} {c a b d : Fin 8}
    (hc : c ∉ I)
    (ha : doubleStarThree.Adj c a) (hb : doubleStarThree.Adj c b) (hd : doubleStarThree.Adj c d)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) :
    3 ≤ (I ∩ {a, b, d}).card +
      ((doubleStarThree.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∉ I)) ∩
        {s(c, a), s(c, b), s(c, d)}).card := by
  let R := doubleStarThree.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∉ I)
  have hcov : ∀ x, doubleStarThree.Adj c x → x ∈ I ∨ s(c, x) ∈ R := fun x hcx ↦ by
    by_cases hx : x ∈ I
    · exact Or.inl hx
    · refine Or.inr (Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hcx, fun z hz ↦ ?_⟩)
      rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
  have hinj : Function.Injective (fun x : Fin 8 ↦ s(c, x)) := fun x y h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨rfl, _⟩ <;> simp_all
  have hdisj : Disjoint ((I ∩ {a, b, d}).image (fun x ↦ s(c, x)))
      (R ∩ {s(c, a), s(c, b), s(c, d)}) := by
    rw [Finset.disjoint_left]; intro e heI heR
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp heI
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp heR).1).2 x (Sym2.mem_mk_right c x)
      (Finset.mem_inter.mp hx).1
  have hunion : (I ∩ {a, b, d}).image (fun x ↦ s(c, x)) ∪
      (R ∩ {s(c, a), s(c, b), s(c, d)}) = {s(c, a), s(c, b), s(c, d)} := by
    ext e
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (⟨x, ⟨_, hx⟩, rfl⟩ | ⟨_, he⟩)
      · rcases hx with rfl | rfl | rfl <;> simp
      · exact he
    · rintro (rfl | rfl | rfl)
      · rcases hcov a ha with h | h
        · exact Or.inl ⟨a, ⟨h, by simp⟩, rfl⟩
        · exact Or.inr ⟨h, by simp⟩
      · rcases hcov b hb with h | h
        · exact Or.inl ⟨b, ⟨h, by simp⟩, rfl⟩
        · exact Or.inr ⟨h, by simp⟩
      · rcases hcov d hd with h | h
        · exact Or.inl ⟨d, ⟨h, by simp⟩, rfl⟩
        · exact Or.inr ⟨h, by simp⟩
  have hcard_u := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj] at hcard_u
  have hcard3 : ({s(c, a), s(c, b), s(c, d)} : Finset (Sym2 (Fin 8))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Sym2.eq_iff]; grind
    · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; grind
  dsimp only [R] at hcard_u; omega

theorem crosscutNumber_doubleStarThree : doubleStarThree.crosscutNumber = 4 := by
  refine le_antisymm ?_ ?_
  · exact (crosscutNumber_le (G := doubleStarThree) (I := ({1, 2, 3, 4} : Finset (Fin 8)))
      (by decide)).trans (by decide)
  · refine le_crosscutNumber_iff.mpr fun I hI ↦ ?_
    let R := doubleStarThree.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∉ I)
    have hR_eq : ∀ (inst : DecidablePred fun e : Sym2 (Fin 8) ↦ ∀ v ∈ e, v ∉ I),
        @Finset.filter _ _ inst doubleStarThree.edgeFinset = R := fun _ ↦ by ext e; simp [R]
    rw [hR_eq]
    by_cases h0 : (0 : Fin 8) ∈ I
    · have h4 : (4 : Fin 8) ∉ I := fun h ↦ hI h0 h (by decide) (by decide)
      have hb := triple_leaf_bound h4 (a := 5) (b := 6) (d := 7) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [hR_eq] at hb
      have hI_sub : insert (0 : Fin 8) (I ∩ {5, 6, 7}) ⊆ I := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h0
        · exact (Finset.mem_inter.mp hx').1
      have h0_not : (0 : Fin 8) ∉ I ∩ {5, 6, 7} := by simp
      have hI_le := Finset.card_le_card hI_sub
      have hR_le : (R ∩ {s(4, 5), s(4, 6), s(4, 7)}).card ≤ R.card :=
        Finset.card_le_card Finset.inter_subset_left
      rw [Finset.card_insert_of_notMem h0_not] at hI_le
      omega
    · have hb := triple_leaf_bound h0 (a := 1) (b := 2) (d := 3) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [hR_eq] at hb
      by_cases h4 : (4 : Fin 8) ∈ I
      · have hI_sub : insert (4 : Fin 8) (I ∩ {1, 2, 3}) ⊆ I := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h4
          · exact (Finset.mem_inter.mp hx').1
        have h4_not : (4 : Fin 8) ∉ I ∩ {1, 2, 3} := by simp
        have hI_le := Finset.card_le_card hI_sub
        have hR_le : (R ∩ {s(0, 1), s(0, 2), s(0, 3)}).card ≤ R.card :=
          Finset.card_le_card Finset.inter_subset_left
        rw [Finset.card_insert_of_notMem h4_not] at hI_le
        omega
      · have h04R : s(0, 4) ∈ R := Finset.mem_filter.mpr ⟨by decide, fun z hz ↦ by
          rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption⟩
        have hR_sub : insert s(0, 4) (R ∩ {s(0, 1), s(0, 2), s(0, 3)}) ⊆ R := fun e he ↦ by
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact h04R
          · exact (Finset.mem_inter.mp he').1
        have h04_not : (s(0, 4) : Sym2 (Fin 8)) ∉ R ∩ {s(0, 1), s(0, 2), s(0, 3)} := by
          intro hmem
          have hmem2 := (Finset.mem_inter.mp hmem).2
          revert hmem2
          decide
        have hI_le : (I ∩ {1, 2, 3}).card ≤ I.card := Finset.card_le_card Finset.inter_subset_left
        have hR_le := Finset.card_le_card hR_sub
        rw [Finset.card_insert_of_notMem h04_not] at hR_le
        omega

theorem indepCoveringNumber_doubleStarThree : doubleStarThree.indepCoveringNumber = 4 := by
  have hbip : doubleStarThree.IsBipartite := isTree_doubleStarThree.isBipartite
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin 8) := {1, 2, 3, 4}
    have hvc : doubleStarThree.IsVertexCover (S : Set (Fin 8)) := by
      intro u v hadj; fin_cases u <;> fin_cases v <;> simp_all [S]
    have hind : doubleStarThree.IsIndepSet (S : Set (Fin 8)) := by
      intro u hu v hv hne hadj; fin_cases u <;> fin_cases v <;> simp_all [S]
    exact (hbip.indepCoveringNumber_le hvc hind).trans (by decide)
  · calc 4
      _ = doubleStarThree.crosscutNumber := crosscutNumber_doubleStarThree.symm
      _ ≤ doubleStarThree.indepCoveringNumber := hbip.crosscutNumber_le_indepCoveringNumber

theorem vertexCoverNum_doubleStarThree : doubleStarThree.vertexCoverNum.toNat = 2 := by
  refine le_antisymm ?_
    (vertexCoverNum_toNat_ge_two_of_two_disjoint_edges doubleStarThree
      (a := 0) (b := 1) (c := 4) (d := 5) (by decide) (by decide) (by decide))
  have hvc : doubleStarThree.IsVertexCover (({0, 4} : Finset (Fin 8)) : Set (Fin 8)) := by
    intro u v hadj; fin_cases u <;> fin_cases v <;> simp_all
  have hle := hvc.vertexCoverNum_le
  rw [Set.encard_coe_eq_coe_finsetCard] at hle
  exact (ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)).trans (by decide)

theorem isCrosscutCriticalEdge_doubleStarThree : doubleStarThree.IsCrosscutCriticalEdge s(0,
    1) := by
  classical
  refine ⟨by decide, ?_⟩
  rw [crosscutNumber_doubleStarThree,
    crosscutNumber_congr_decidable _ (Classical.decRel _) inferInstance]
  let T' := doubleStarThree.deleteEdges {s(0, 1)}
  exact (crosscutNumber_le (G := T') (I := ({4} : Finset (Fin 8))) (by decide)).trans (by decide)

theorem not_isStronglyEdgeCritical_doubleStarThree : ¬ doubleStarThree.IsStronglyEdgeCritical := by
  intro ⟨_, hvc_eq, _, _⟩
  rw [vertexCoverNum_doubleStarThree, crosscutNumber_doubleStarThree] at hvc_eq
  omega

end Witnesses

end SimpleGraph
