Mazya43 analytic compatibility check (private, local only)
========================================================
This is a new separate directory. The three Lean sources are unchanged from
the original source archive, commit 3bdc4455565417fdad84c1e3f4faa4cee0bf80b9.
Only the Lean toolchain and pinned dependency manifest have changed.
The original README describes the earlier 4.37.0-rc1 environment; the
compatibility check here targets Lean 4.33.1 and Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

Run from an extracted folder, using Windows CMD:
    python check_analytic.py

Requires Python, Git, elan, the Lean 4.33.1 toolchain and enough disk space
for the pinned Mathlib cache. It downloads targeted Mathlib dependencies,
builds all three modules, then audits all 46 results. The log is stored
as analytic_4331_verification.txt alongside these files. No Prove2Me
authentication or submission is involved.

The port has not yet been compiled under the older toolchain. If a check
fails, share the log so we can adapt proofs without changing their meaning.
This package is a partial formalization, not a complete PDE disproof.
