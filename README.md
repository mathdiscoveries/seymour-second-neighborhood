# Seymour's Second Neighborhood Problem — Pure-Kernel Lean 4 Formalization

Companion result page, interactive Lean 4 Proof Blueprint, and preprint PDF:
<https://mathdiscoveries.org/results/seymour-second-neighborhood>

Author: **Tyler B. Hughes** (unrefereed preprint; AI-assisted research and formalization)

> **Metric transparency note:** Of the `54` entries in `comparator.json`, **38** are substantive compared mathematical theorems and **16** are structure/definition-field proof obligations required by `Challenge.lean` definitions (e.g., symmetry, looplessness, or equivalence inverse fields).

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

- **H. Huang, F. Peng**, *"An improved bound on Seymour's second neighborhood conjecture"* ([arXiv:2412.20234](https://arxiv.org/abs/2412.20234)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). 2-vertex distance-3 CSP (Lemmas 2.1–2.3, 3.1), exact quintic P_{HP} (gamma_{HP} = 0.715538861763dots), §4 optimality remark, and 3-vertex numerical bound 0.74530 (Sections 1, 2, Tables 1, 2).
- **K. Guo, R. J. Kang, G. Zwaneveld**, *"Seymour-tight orientations"* ([arXiv:2603.29626](https://arxiv.org/abs/2603.29626)) — Guo, Kang, and Zwaneveld (2026, arXiv:2603.29626v1) introduce Seymour-tight orientations and pose Section 8 Conjecture 8.2, advanced unconditionally in SeymourSNC/ConverseAndCirculants.lean.
- **Y. Bai, B. Li, B. Park**, *"Towards a strengthening of the second neighborhood conjecture"* ([arXiv:2607.18047](https://arxiv.org/abs/2607.18047)) — Bai, Li, and Park (2026, arXiv:2607.18047v2) study strong Seymour vertices and record Dzitsoev's 6-vertex tournament Q_15 (Remark 3.1, formalized in SeymourSNC/FarkasDzitsoev.lean).
- **T. Seacrest**, *"Seymour's second neighborhood conjecture for subsets of vertices"* ([arXiv:1808.06293](https://arxiv.org/abs/1808.06293)) — Seacrest (2019, arXiv:1808.06293v3, Theorem 3) introduces the Seacrest polynomials S_m(x) = x^m + x^(m-1) - 1 analyzed in SeymourSNC/HuangPengBarrier.lean.
- **J. Brukhman**, *"A dense-case theorem for Seymour's second neighborhood conjecture"* ([arXiv:2608.11530](https://arxiv.org/abs/2608.11530)) — Brukhman (2026, arXiv:2608.11530) settles Seymour's second neighborhood conjecture for dense oriented graphs of order n = 2*delta^+ + 2.
- **D. Mezher, M. Daamouch**, *"A note on the second neighborhood problem for k-anti-transitive and m-free digraphs"* ([arXiv:2405.17797](https://arxiv.org/abs/2405.17797)) — Mezher and Daamouch (2024, arXiv:2405.17797) prove the conjecture for k-anti-transitive (k-4)-free oriented graphs.
