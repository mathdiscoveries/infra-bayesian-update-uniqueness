# InfraBayesianUpdateUniqueness (Lean 4)

> Generated and machine-checked by AI systems. No human mathematician has yet refereed the proof.

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of exact dynamic-inconsistency phase transitions (over finite state spaces, finite nonempty generating families, finite nonempty action menus, deterministic policies, and `[0, 1]`-valued utilities) for crisp and scale-`L` finite basic infradistributions under constant `alpha`-counterfactual updating, simultaneous total collapse of Walley's Generalized Bayes Rule and Gilboa-Schmeidler's Maximum Likelihood Updating, universal row-level and functional commutativity and sequential `t`-step history equivalence (`SeqUpdate`) of fixed unit-range `g`-counterfactual updating on arbitrary real test gambles, crisp post-update scale conservation and dynamic-inconsistency laws, and uniqueness of the one-padded `g = 1` (`alpha = 1`) update under row-level and intrinsic unit-scale closure for all `n >= 2`.

Companion write-up and archive: <https://mathdiscoveries.org/results/infra-bayesian-update-uniqueness>.

## Verification Surface

- `Challenge.lean`: Frozen specification containing all 31 public definitions (including `SeqUpdate`) and 18 compared theorem statements (14 main results and 4 supporting lemmas).
- `Solution.lean`: Re-exports `InfraBayesianUpdateUniqueness` without introducing additional axioms or `sorry`.
- `comparator.json`: Lists all 18 compared theorems under permitted axioms `propext`, `Classical.choice`, and `Quot.sound` (`0 sorry` outside `Challenge.lean`, `0 native_decide`).
- `InfraBayesianUpdateUniqueness/Sanity.lean`: Affirmative and negative definition checks across all 31 definitions plus 16 hypothesis-satisfiability witnesses covering all 16 binder-bearing compared theorems (the remaining 2 compared theorems have zero outer binders).
- `InfraBayesianUpdateUniqueness/Verify.lean` and `InfraBayesianUpdateUniqueness/axioms.out`: `#print axioms` reports for the 113 declarations explicitly listed in the file (18 compared + 95 supporting, including `unitScale_crisp_sep_peak` and `post_update_strict_improvement_iff`).
- `InfraBayesianUpdateUniqueness/receipt.json` and `InfraBayesianUpdateUniqueness/fidelity.json`: Kernel verification receipt and automated statement-fidelity assessment (`18 of 18` claims exact, `0` blocking findings, `31 of 31` definitions audited).

## Compared Theorems (18 of 18 Exact: 14 Main + 4 Supporting)

The policy loss bounds under constant padding use `k >= 2` cells of positive update width and deterministic policies that are weakly conditionally optimal in every cell. Ties are allowed.

1. `crisp_dynamic_inconsistency_upper`: Crisp upper bound `V_ex - V_alpha <= max(1 - alpha, 1 - 1/k)` for `k >= 2`, `alpha in [0, 1]`, finite nonempty menus, positive update widths in all cells, and weakly conditionally optimal deterministic policies.
2. `crisp_dynamic_inconsistency_sharp`: Strict-preference crisp sharpness within `epsilon` for `V_blind - V_alpha` among listed acts.
3. `gbr_and_mlu_total_collapse`: Simultaneous total collapse (`V_blind - V_alpha >= 1 - epsilon`) for both Walley's GBR and Gilboa-Schmeidler's MLU on one crisp credal set giving every cell positive mass under every prior (deterministic policy strictly preferred among listed acts).
4. `unified_scaleL_upper`: For `k >= 2`, `alpha in [0, 1]` and `L >= 1`, suppose `h'` represents `h` with `upperScale h' <= L`. For positive cell widths and a weakly conditionally optimal deterministic policy, the loss is at most `min(1, max((k(1 - alpha) + alpha(k - 1)(L - 1)) / (k - (k - 1)alpha), ((k - 1)/k)L))`.
5. `unified_scaleL_sharp`: Unified scale-`L` strict-preference sharpness within `epsilon`.
6. `unitScale_basic_bound`: Unit-scale (`L = 1`) specialization, critical threshold `alpha*_basic = k/(2k - 1)`, and strict crisp-vs-unit-scale separation on `(0, k/(2k - 1))`.
7. `weak_pref_constant_one_abandonment`: Weak-preference abandonment of a constant-`1` act attaining exact loss `k(1 - alpha)/(k - (k - 1)alpha)` for `alpha in (0, k/(2k - 1)]`.
8. `alpha_zero_nonattainment`: For `k >= 2` and `alpha = 0`, assume a constant-`1` act is available and every cell has positive update width. Every weakly conditionally optimal deterministic policy satisfies `sum_j D_j <= k * V_alpha` and `V_ex - V_alpha < 1`.
9. `kosoy_scaleL_collapse_threshold`: Exact `alpha = 1` bound `min(1, ((k - 1)/k)L)`, collapse threshold `L* = k/(k - 1)`, and `L`-invariance of `alpha*_basic = k/(2k - 1)` for `1 <= L < k/(k - 1)`.
10. `update_preserves_basic_infra` (supporting): Nonnegativity, normalization, and counterfactual evaluation identity for `update h E g hD` on all real test gambles `f`.
11. `updateWidth_inter_le_min` (supporting): Monotonicity `0 <= D(h, E_1 cap E_2, g) <= min(D(h, E_1, g), D(h, E_2, g))` for unit-range `g`.
12. `updateWidth_compose` (supporting): Width factorization `D(h|_{E_1}^(g), E_2, g) = D(h, E_1 cap E_2, g) / D(h, E_1, g)`.
13. `update_commutes_rows_and_eval`: Universal row-level and functional commutativity of fixed unit-range `g`-counterfactual updating under positive intersection width on all real test gambles.
14. `seqUpdate_eq_interEvents` (supporting): Sequential `t`-step history equivalence (`t >= 0`): for fixed unit-range `g`, a valid step-by-step run `SeqUpdate g h F h_seq` with positive step widths exists iff `D(h, cap_s F_s, g) > 0`, and every such run equals `update h (interEvents F) g hD` identically at row and functional levels on all real test gambles.
15. `crisp_update_scale_evolution_and_intrinsic`: For `alpha in [0, 1]` with `D(h, F, alpha) > 0`, exact crisp width `D = (1 - alpha)P_under(F) + alpha P_bar(F)` and scale `L' = P_bar(F)/D >= 1`, and for `alpha > 0` the upper bound `L' <= 1/alpha`, constant-gamble linearity on `[0, alpha]`, and intrinsic-scale lower bound `L' <= upperScale h'`.
16. `alpha_zero_scale_drop_and_attainment`: Explicit `alpha = 0` scale drop (`9` to `1` on a singleton) and intrinsic scale attainment (`3` on a 2-state event).
17. `post_update_conservation_and_inconsistency`: For `k >= 2`, `t >= 1`, `alpha in (0, 1]`, every valid `t`-step run (`SeqUpdate`) from a crisp start with fixed `alpha` satisfies `alpha * m'(Omega) + b' = alpha * upperScale h' <= 1` in each resulting row. Over such runs and subsequent `k`-cell problems at the same `alpha` with positive cell widths and weakly conditionally optimal deterministic policies, the loss supremum is `min(1, (k - 1)/(k alpha))`.
18. `kosoy_one_padded_uniqueness`: Uniqueness of `g = 1` for both row-level and intrinsic unit-scale closure for all `n >= 2`, and uniqueness of `alpha = 1` among constant continuations for jointly closing `IsUnitScale`, eliminating crisp-vs-unit-scale separation, and preserving the time-uniform `1 - 1/k` bound across all `t >= 0` sequential updates (`SeqUpdate`) from any unit-scale start.

## Build and Comparator Replay

```sh
lake build InfraBayesianUpdateUniqueness Challenge Solution InfraBayesianUpdateUniqueness.Sanity
lake env lean InfraBayesianUpdateUniqueness/Verify.lean
```

To check `Challenge.lean` against `Solution.lean` via `comparator.json`, run the Lean `comparator` tool on `comparator.json` after building `Challenge` and `Solution`.

## Prior Work and Antecedents

The first literature search log records a search target on its Claim line. The scale-L loss supremum clips the displayed maximum at 1. For crisp inputs and positive width, the displayed scale is the pushed scale. Its equality with the intrinsic scale requires positive alpha in the general theorem. The intersection rule uses a fixed unit-range continuation and positive intersection width.

- **C1.** Diffractor wrote *Basic Inframeasure Theory* on 27 August 2020. The broader infra-Bayesian sequence is distinct from this post.
- **C2.** Gilboa and Schmeidler define maximum likelihood updating for multiple priors. Its identification with Dempster–Shafer updating holds for preferences admitting both maxmin and Choquet expected utility representations. See Cheng §2.3 and rows C4 and C8 of the later search log.
- **C14.** Grünwald and Halpern published *Updating Probabilities* in 2003, *When Ignorance Is Bliss* in 2004 and *Making Decisions Using Sets of Probabilities* in 2011.

Key background literature logged in the prior-work search:

- Diffractor, [Basic Inframeasure Theory](https://www.lesswrong.com/posts/YAa4qcMyoucRS2Ykr/basic-inframeasure-theory), LessWrong, 27 August 2020. Primary text checked at Definition 11, Proposition 15 and Corollaries 2–3. Composition with a fixed continuation yields the intersection rule for clopen events. Theorem 16 tracks widths and indexed rows in finite spaces.
- Diffractor, [Less Basic Inframeasure Theory](https://www.lesswrong.com/posts/idP5E5XhJGh9T5Yq9/less-basic-inframeasure-theory), LessWrong, 16 December 2020. Primary text checked at Definition 7 and the ensuing discussion. Diffractor identifies preservation of cohomogeneity for g = 1 on minimal points. Theorem 21 treats necessity and preservation for indexed rows and for equivalent representations on the utility cube. The quantitative loss bounds are separate. The entire sequence was not reviewed.
- A. Appel and V. Kosoy, *Regret Bounds for Robust Online Decision Making* (2025), `arXiv:2504.06820` (extends multivalued robust models to online decision-making regret bounds; arXiv API metadata re-checked; open-access `arXiv:2504.06820v2` PDF read directly for the abstract, §1 and §1.1, pp. 1-4; later sections unread).
- P. Walley, *Statistical Reasoning with Imprecise Probabilities*, Chapman & Hall (1991), `Zbl 0732.62004` (credal sets, coherent lower previsions, and the Generalized Bayes Rule; print book unread).
- I. Gilboa and D. Schmeidler, *Updating Ambiguous Beliefs*, J. Econ. Theory 59 (1993), 33-49, `doi:10.1006/jeth.1993.1003` (metadata read, published full text unread). Gilboa and Schmeidler define maximum likelihood updating for multiple priors. Its identification with Dempster–Shafer updating holds for preferences admitting both maxmin and Choquet expected utility representations.
- T. Seidenfeld and L. Wasserman, *Dilation for Sets of Probabilities*, Ann. Stat. 21(3) (1993), 1139-1154, `doi:10.1214/aos/1176349254` (dilation under full Bayesian conditioning; metadata read, full text unread).
- P. D. Grünwald and J. Y. Halpern, *Updating Probabilities*, JAIR 19 (2003), 243-278, `doi:10.1613/jair.1164` (metadata read, full text unread); *When Ignorance is Bliss*, UAI 2004 / `arXiv:cs/0510080` (open-access `arXiv:cs/0510080v1` PDF read directly for the abstract, §1, §2 including Proposition 2.1 and Example 2.2, and the opening of §3, pp. 1-3; §§4-6 unread); and *Making Decisions Using Sets of Probabilities: Updating, Time Consistency, and Calibration*, J. Artif. Intell. Res. (JAIR) 42 (2011), 393-426, `Zbl 1234.68386`, `arXiv:1401.3906` (full PDF text read directly; direct antecedent for the GBR negative-VOI baseline, from which `gbr_and_mlu_total_collapse` differs in policy class—using finite nonempty menus and deterministic policies, with the proof construction realizing total collapse on a `4k`-state, deterministic two-act witness—and in conclusion, simultaneous near-unit loss for both GBR and MLU).
- J. Y. Halpern and S. Leung, *Weighted Sets of Probabilities and Minimax Weighted Expected Regret: A New Approach for Representing Uncertainty and Making Decisions*, Theory and Decision 79(3) (2015), 415-450, `doi:10.1007/s11238-014-9471-y`, `arXiv:1302.5681` (full text of open-access preprint `arXiv:1302.5681` read directly, §2 Proposition 1; special-case antecedent for order independence and intersection reduction of likelihood updating on weighted probability sets matching the unit-scale `g = 1` case on `[0,1]^n`); and *Minimizing Regret in Dynamic Decision Problems*, Theory and Decision 81(1) (2016), 123-151, `doi:10.1007/s11238-015-9526-8`, `arXiv:1502.00152` (open-access `arXiv:1502.00152v2` read directly, §§2-4, pp. 3-12, including Definition 4.2, Theorem 4.3, Definition 4.4 and Theorem 4.5; appendices unread; Theorem 4.3 assumes the induced set `C(P+)` is closed and Theorem 4.5 assumes it is closed and convex, on separability and rectangularity of dynamic minimax weighted expected regret).
- D. A. Iancu, M. Petrik, and D. Subramanian, *Tight Approximations of Dynamic Risk Measures*, Math. Oper. Res. 40(3) (2015), 655-682, `doi:10.1287/moor.2014.0689`, `Zbl 1410.91269`, `arXiv:1106.6102` (open-access `arXiv:1106.6102v2` read directly: abstract, §1, §§2.3-2.4, §3 through Theorem 3.1, section numbering of the preprint; zbMATH summary checked; published journal full text unread; compares static versus compositional coherent risk evaluations via multiplicative approximation factors).
- S. Bradley and K. Steele, *Can Free Evidence Be Bad? Value of Information for the Imprecise Probabilist*, Philos. Sci. 83(1) (2016), 1-28, `doi:10.1086/684184` (metadata and abstract read, paywalled full text unread).
- C. P. Pires, *A Rule for Updating Ambiguous Beliefs*, Theory and Decision 53 (2002), 137-152, `doi:10.1023/A:1021255808323` (metadata read, paywalled full text unread).
- J. Eichberger, S. Grant, and D. Kelsey, *Updating Choquet Beliefs*, J. Math. Econ. 43 (2007), 888-899, `doi:10.1016/j.jmateco.2007.04.005` (metadata read, paywalled full text unread).
- X. Cheng, *Relative Maximum Likelihood Updating of Ambiguous Beliefs*, J. Math. Econ. 99 (2022), 102587, `doi:10.1016/j.jmateco.2021.102587`, `arXiv:1911.02678` (full text of open-access preprint `arXiv:1911.02678v6` read directly, §2.3 and Example 2.5).
- L. G. Epstein and M. Schneider, *Recursive Multiple-Priors*, J. Econ. Theory 113(1) (2003), 1-31, `doi:10.1016/S0022-0531(03)00097-8` (metadata read, paywalled full text unread).
- E. Hanany and P. Klibanoff, *Updating Preferences with Multiple Priors*, Theor. Econ. 2(3) (2007), 261-298, `doi:10.2139/ssrn.899006` (metadata read, full text unread); and *Updating Ambiguity Averse Preferences*, B.E. J. Theor. Econ. 9(1) (2009), `doi:10.2202/1935-1704.1547` (metadata read, paywalled full text unread).
- M. Siniscalchi, *Dynamic Choice under Ambiguity*, Theor. Econ. 6(3) (2011), 379-421, `doi:10.3982/TE571` (metadata read, full text unread).
- P. Ghirardato, *Revisiting Savage in a Conditional World*, Econ. Theory 20 (2002), 83-92, `doi:10.1007/s001990100188` (metadata read, paywalled full text unread).
- S. Galanis, *Dynamic Consistency, Valuable Information and Subjective Beliefs*, Econ. Theory 71 (2021), 1467-1497, `doi:10.1007/s00199-021-01351-y` (metadata read, paywalled full text unread).
- R. Iskandar, *Value of Information under Imprecise Probabilities: Decision-Rule-Specific Values and Fixed-Measure Envelopes on a Credal Set* (2026), `arXiv:2607.06570` (open-access `arXiv:2607.06570v1` PDF read directly for the abstract, §1, pp. 1-4, and §3.4, Theorem 2 and Remark 5; other sections unread).
- M. Aryal et al., *Infra-Bayesian Reinforcement Learning Agents Outperform Classical RL For Worst-Case Robustness* (2026), `arXiv:2605.23146` (full text of open-access `arXiv:2605.23146` PDF read directly, §§2.5 and 2.7, eqs. (1)-(3) and (5)-(6)).
- Ruobin Gong, Xiao-Li Meng, "Judicious Judgment Meets Unsettling Updating: Dilation, Sure Loss, and Simpson's Paradox" ([arXiv:1712.08946](https://arxiv.org/abs/1712.08946)). The abstract of the 2017 preprint compares the generalized Bayes, Dempster and geometric rules for Choquet capacities of order two.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
