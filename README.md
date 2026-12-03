# leanboost

A fast Lean 4 verification loop for AI agents.

Agents that write Lean spend most of their time and tokens waiting on builds, re-reading
long files and repeating mechanical mistakes. leanboost keeps Lean warm and answers in place:

- **Warm file sessions**: check, goals and tactic tries against an already-elaborated file
  prefix, instead of a cold `lake env lean` per attempt.
- **Lean's own fixes, applied**: unused simp arguments, deprecated names and "Try this"
  suggestions are fixed in place and kept only when a re-check adds no new diagnostics.
- **Names on hand**: an index of Mathlib and project declarations to suggest the name an
  unknown identifier most likely meant.

Status: pre-release, being extracted from a private research codebase.

## Publishing hygiene

Every commit passes `scripts/check-public.py`, which refuses home-directory paths, cloud
account ids, credentials, private keys and personal email addresses. CI runs it on each push.
