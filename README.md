# Seymour's Second Neighborhood Problem — Pure-Kernel Lean 4 Formalization

Companion result page, interactive Lean 4 Proof Blueprint, and preprint PDF:
<https://mathdiscoveries.org/results/seymour-second-neighborhood>

Author: **Tyler B. Hughes** (unrefereed preprint; AI-assisted research and formalization)

## Verification Summary

- **Lean / Mathlib:** `leanprover/lean4:v4.35.0` + Mathlib `v4.35.0`
- **Pure-kernel axioms only:** `0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only
- **Audited declarations:** `616` declarations in `SeymourSNC/VerifyDraft2.lean` (`SeymourSNC/axioms-draft2.out`)
- **Paper coverage:** **9/9 main results (100%)**, **10/10 abstract claims (100%)**, **37/38 total claims** completely in pure-kernel Lean 4, plus the universal existential portion of the 38th claim (`prop_census_universal`: strong Seymour and Sullivan on all oriented graphs $n \le 6$ and all tournaments $n \le 8$, plus two Seymour vertices on all sinkless oriented graphs $n \le 6$). Only the exhaustive Table census isomorphism-class, slack-distribution, and labeled counts of `prop:census` remain externally computed (`cert/census.py`).
- **Palomar Comparator exposure:** All **54** compared theorems in [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) / [`comparator.json`](comparator.json) (all 38 Lean-backed paper declarations plus the structural helper theorems used inside `Challenge.lean`).

## Build

```sh
lake build Challenge Solution SeymourSNC.VerifyDraft2
```

## Prior Work and Antecedents

- **H. Huang and F. Peng**, *"An improved bound on Seymour's second neighborhood conjecture"* (`https://arxiv.org/abs/2412.20234`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). 2-vertex distance-3 CSP (Lemmas 2.1–2.3, 3.1), exact quintic P_{HP} (gamma_{HP} = 0.715538861763dots), §4...
