# Interference-Assisted Secret Communication (`arXiv:0804.1382v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the discrete and symmetric Gaussian wiretap channel with a helping interferer (WT-HI) from `IASC_v10.tex` (`arXiv:0804.1382v1`). All results are proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with boundary and side-condition repairs documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Interference-Assisted Secret Communication*
- **Author(s)**: Xiaojun Tang, Ruoheng Liu, Predrag Spasojevic, H. Vincent Poor
- **Copyright**: Copyright © 2008 Xiaojun Tang, Ruoheng Liu, Predrag Spasojevic, H. Vincent Poor (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0804.1382 (`arXiv:0804.1382v1`); DOI: https://doi.org/10.1109/TIT.2011.2121450; arXiv cs.IT (2008)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Discrete WT-HI achievability (Theorem 1)**: `isAchievableSecrecyRate_of_lt_singleLetterSecrecyRate` establishes operational achievability of every secrecy rate $0 \le R_s < R_s^{\mathrm{SL}}(W)$ under strict rate backoff, while `isAchievableSecrecyRateApprox_singleLetterSecrecyRate` proves weak-approximation achievability ($M \ge 2^{n(R_s - \varepsilon)}$) at $R_s = R_s^{\mathrm{SL}}(W)$. Module `BSCDispersion` proves (`not_isAchievableSecrecyRate_bsc_quarter_capacity`) that strict capacity-boundary achievability ($M \ge 2^{n C}$, $P_e \to 0$) fails on a concrete `BSC(1/4)` WT-HI instance by second-order dispersion.
- **Statement repairs**: Two minor boundary/side-condition discrepancies in Theorem 1 (Eqs. (5), (7), (8); `IASC_v10.tex:267, 285, 293`) and boundary notes in Remark 2 (`IASC_v10.tex:553–556`), Section V-C (`IASC_v10.tex:628`), and Section VI (`IASC_v10.tex:652`) are analyzed and proved in [Formalization Notes](#formalization-notes).

## Module Structure

All declarations reside in `namespace Papers.arxiv_0804_1382` and are re-exported by [`../arxiv-0804.1382.lean`](Papers/arxiv_0804_1382/):

| Module | Contents | Paper sections |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_0804_1382/Defs.lean) | Discrete WT-HI model, stochastic encoders, error/equivocation, achievability, MAC & TIN rate regions | §§II–III |
| [`GeometricInterpretations.lean`](Papers/arxiv_0804_1382/GeometricInterpretations.lean) | Product-input MI chain rules; very strong, strong, and weak interference closed forms; Theorem 1 boundary counterexample | §§III–IV |
| [`Achievability.lean`](Papers/arxiv_0804_1382/Achievability.lean) | Weak achievability, zero-rate base case, Fano upper bound, Remark 1 rate-splitting, threshold Chebyshev & soft-covering bounds | §§II–III |
| [`DiscreteEnsemble.lean`](Papers/arxiv_0804_1382/DiscreteEnsemble.lean) | Ensemble error expansion and TIN, conditional (`M₂ = 1`), and joint 2-user MAC threshold decoding bounds | §III (Thm. 1) |
| [`DiscreteAchievability.lean`](Papers/arxiv_0804_1382/DiscreteAchievability.lean) | Random-binning existence, Theorem 1 achievability, weak-rate achievability at $R_s$, capacity lower bound | §III (Thm. 1) |
| [`BSCDispersion.lean`](Papers/arxiv_0804_1382/BSCDispersion.lean) | Concrete `BSC(1/4)` WT-HI capacity computation and dispersion obstruction at exact capacity | §§II–III |
| [`GaussianChannel.lean`](Papers/arxiv_0804_1382/GaussianChannel.lean) | Symmetric Gaussian WT-HI Markov kernels, 8 closed-form Gaussian MIs, Theorem 2 secrecy rate, Remarks 2–3 | §§V, V-A |
| [`GaussianCode.lean`](Papers/arxiv_0804_1382/GaussianCode.lean) | Operational continuous Gaussian WT-HI codes, block power constraints, zero-rate case, Gaussian Fano upper bound | §V |
| [`GaussianEnsemble.lean`](Papers/arxiv_0804_1382/GaussianEnsemble.lean) | Gaussian density ratios, ball-truncated ensembles, eavesdropper MI bound, TIN & MAC Gaussian error expectations | §V-A (Thm. 2) |
| [`GaussianAchievability.lean`](Papers/arxiv_0804_1382/GaussianAchievability.lean) | Gaussian soft-covering bound and operational Theorem 2 achievability & capacity lower bound | §V-A (Thm. 2) |
| [`PowerControl.lean`](Papers/arxiv_0804_1382/PowerControl.lean) | Optimal power control (Theorem 3), unconstrained limits (Theorem 4), doubling/relay remarks, Section VI examples | §§V-B, V-C, VI |

## Paper-to-Lean Correspondence

| Paper Reference (`IASC_v10.tex`) | Primary Lean Declarations |
| :--- | :--- |
| §II (Eqs. (1)–(3)) | `DiscreteWTHI`, `WiretapHelperCode`, `avgBlockErrorWTHI`, `equivocationRateWTHI`, `IsAchievableSecrecyRate`, `bddAbove_isAchievableSecrecyRate` |
| §III (Theorem 1, Eqs. (4)–(9)) | `singleLetterSecrecyRate`, `isAchievableSecrecyRate_of_lt_singleLetterSecrecyRate`, `singleLetterSecrecyRate_le_secrecyCapacity`, `exists_literalRegion_exceeds_capacity_disproof` |
| §III Remark 1 | `binningCode`, `binningJointPMF`, `rateSplit_add_cancel`, `rateSplit_secrecy_bound` |
| §IV-A (Very strong interference, Eq. (10)) | `IsVeryStrongInterference`, `productSecrecyRate_eq_zero_of_veryStrongInterference`, `singleLetterSecrecyRate_eq_zero_of_veryStrongInterference` |
| §IV-B (Strong interference, Eq. (11)) | `IsStrongInterference`, `strongInterferenceClosedForm`, `productSecrecyRate_eq_strongInterference` |
| §IV-C (Weak interference, Eqs. (12)–(14)) | `IsWeakInterference`, `weakInterferenceClosedForm`, `productSecrecyRate_eq_weakInterference` |
| §V (Eqs. (15)–(16), Fig. 5) | `gaussianReceiverKernel`, `gaussianEavesdropperKernel`, `symmetricGaussianWTHIKernel`, `GaussianWTHICode`, `SatisfiesPowerConstraint`, `IsAchievableGaussianSecrecyRate` |
| §V-A Theorem 2 (cases (i)–(iii)) | `gaussianSecrecyRate`, `gaussianChannelRegionSecrecyRate_eq_gaussianSecrecyRate`, `isAchievableGaussianSecrecyRate_of_lt_gaussianSecrecyRate`, `gaussianSecrecyRate_le_operationalGaussianCapacity` |
| §V-A Remarks 2–3 (Eq. (17)) | `gaussianWiretapCapacity`, `gaussianWiretapCapacity_le_gaussianSecrecyRate`, `gaussianSecrecyRate_pos_iff`, `gaussianSecrecyRate_at_one`, `veryStrongInterference_gaussian_iff`, `strongInterference_gaussian_iff`, `weakInterference_gaussian_iff` |
| §V-B Theorem 3 & Remark 4 (Eqs. (18)–(20)) | `optimalPowerControl`, `optimalSecrecyRate`, `optimalPowerControl_feasible`, `gaussianSecrecyRate_le_optimalPowerControl`, `optimalSecrecyRate_isGreatest`, `gaussianWiretapCapacity_lt_optimalSecrecyRate_weak`, `gaussianWiretapCapacity_lt_optimalSecrecyRate_strong` |
| §V-C Theorem 4 (Eqs. (21)–(22)) | `tendsto_gaussianWiretapCapacity_atTop`, `unconstrainedGaussianSecrecyRate`, `tendsto_optimalSecrecyRate_atTop`, `tendsto_optimalSecrecyRate_atTop_zero`, `unconstrainedGaussianSecrecyRate_weak_eq_two_mul`, `tendsto_interfererWiretapCapacity_atTop` |
| §VI (Numerical Examples, Figs. 6–7) | `optimalPowerControl_ex1`, `optimalPowerControl_ex2_of_le`, `optimalSecrecyRate_ex_two_two_eq_zero_of_three_le`, `strictAntiOn_optimalSecrecyRate_ex_two_two_Icc_zero_one`, `optimalSecrecyRate_ex_two_two_strong_eq`, `isMaxOn_optimalSecrecyRate_ex_two_two_sqrt_three` |

## Formalization Notes

Notes on statement discrepancies identified during formalization of `IASC_v10.tex` (`arXiv:0804.1382v1`), along with their machine-checked repairs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 1 boundary inequality and nonnegativity side condition (`IASC_v10.tex:267, 285, 293`)

- **Source statement**: In Theorem 1, the eavesdropper regions $\mathcal{R}_2^{[\mathrm{MAC}]}$ (Eq. (5), `IASC_v10.tex:267`) and $\mathcal{R}_2^{[\mathrm{S}]}$ (Eq. (7), `IASC_v10.tex:285`) both impose strict inequalities in $R_2$ ($R_2 < I(X_2; Y_2 \mid X_1)$ and $R_2 > I(X_2; Y_2 \mid X_1)$), leaving the vertical boundary line $R_2 = I(X_2; Y_2 \mid X_1)$ outside $\mathcal{R}_2^{[\mathrm{MAC}]} \cup \mathcal{R}_2^{[\mathrm{S}]}$. In addition, the rate-splitting maximization (Eq. (8), `IASC_v10.tex:290-298`, line 293) writes $R_{1,s} + R_{1,d} = R_1$ without explicitly imposing $R_{1,d} \ge 0$ (since $R_{1,d} < 0$ automatically avoids $\mathcal{R}_2^{[\mathrm{MAC}]} \cup \mathcal{R}_2^{[\mathrm{S}]}$ and makes $R_{1,s} = R_1 - R_{1,d}$ unbounded above).
- **Lean verification**: `Papers.arxiv_0804_1382.exists_literalRegion_exceeds_capacity_disproof` (`GeometricInterpretations.lean`) constructs a binary symmetric-output WT-HI channel with $Y_1 = Y_2 = X_1$ (very strong interference, true secrecy capacity $0$) where the literal strict-inequality region `literalOpenMacRegion` gives literal rate $1$ at $(R_1, R_2, R_{1,d}) = (1, 0, 0)$ (since $I(X_2; Y_2 \mid X_1) = 0$) and omitting $0 \le R_{1,d}$ renders the feasible secrecy-rate set unbounded above; `literalRegionSecrecyRate_eq_top_of_mem` and `literalSingleLetterSecrecyRate_eq_top` further verify that the literal suprema in `EReal` (`literalRegionSecrecyRate` and `literalSingleLetterSecrecyRate`) evaluate to $\top = +\infty$ on every channel on nonempty finite input alphabets.
- **Repair formalized**: `openMacRegion` closes the boundary $R_2 \le I(X_2; Y_2 \mid X_1)$ and `regionSecrecyRate` enforces $0 \le R_{1,d}$ (`Defs.lean`). Under these repairs, `singleLetterSecrecyRate_eq_zero_of_veryStrongInterference` yields $0$ on the counterexample channel, all Section IV geometric closed forms hold, and Theorem 1 (`isAchievableSecrecyRate_of_lt_singleLetterSecrecyRate`) is proved.

### 2. Remark 2 positivity characterization at $a = 1$ and $P_1 \ge P_2$ (`IASC_v10.tex:553–556`)

- **Source statement**: Remark 2 (`IASC_v10.tex:553-556`) writes that *"a positive secrecy rate can be achieved for the symmetric GWT-HI when $a < 1 + P_2$"* and *"if the interferer has sufficiently large power, a positive secrecy rate can be achieved for any $a > 0$"*.
- **Discrepancy**: At $a = 1$, the intended receiver and eavesdropper see identically distributed unit-variance Gaussian channels (`gaussianReceiverKernel_at_one`), so $R_s(P_1, P_2) = 0$ for all $P_1 \ge 0$ and all $P_2$ even when $1 < 1 + P_2$. Moreover, for fixed $(P_1, P_2)$ with $1 < a < 1 + P_2$, Theorem 2 gives $R_s(P_1, P_2) = 0$ whenever $P_1 \ge P_2$ (`gaussianSecrecyRate_eq_zero_of_le`).
- **Lean verification & repair**: `Papers.arxiv_0804_1382.gaussianSecrecyRate_at_one` (`GaussianChannel.lean`) proves `gaussianSecrecyRate P₁ P₂ 1 = 0` for all $P_1 \ge 0, P_2 \in \mathbb{R}$. The sharp positivity equivalence `gaussianSecrecyRate_pos_iff` characterizes $0 < R_s(P_1, P_2) \iff a < 1 \lor (1 < a \land a < 1 + P_2 \land P_1 < P_2)$ for $P_1 > 0, P_2 \ge 0, a \ge 0$, and `exists_pos_gaussianSecrecyRate_of_ne_one` establishes positive secrecy rate for all $a \ge 0$ with $a \ne 1$ and sufficiently large $P_2$.

### 3. Section V-C unconstrained limit at $a = 0$ (`IASC_v10.tex:628`)

- **Source statement**: Theorem 4 (Eq. (22), `IASC_v10.tex:623-630`) states $\lim_{\bar{P}_1, \bar{P}_2 \to \infty} R_s = \log_2(1/a)$ for $a < 1$ without explicitly requiring $0 < a$.
- **Discrepancy**: For $a = 0$, the eavesdropper receives pure noise independent of $X_1$, so $\log_2(1/a)$ is undefined and the optimal secrecy rate $\frac{1}{2}\log_2(1 + \bar{P}_1)$ diverges to $+\infty$ as $\bar{P}_1 \to \infty$.
- **Lean verification & repair**: `Papers.arxiv_0804_1382.tendsto_optimalSecrecyRate_atTop` (`PowerControl.lean`) establishes convergence to `unconstrainedGaussianSecrecyRate a` for all $0 < a$, while `Papers.arxiv_0804_1382.tendsto_optimalSecrecyRate_atTop_zero` proves divergence to `Filter.atTop` at $a = 0$.

### 4. Section VI numerical turning point approximation `1.73` vs. $\sqrt{3}$ (`IASC_v10.tex:652`)

- **Source statement**: Section VI (`IASC_v10.tex:652`, Fig. 7) states for $\bar{P}_1 = \bar{P}_2 = 2$ that *"when $1 < a \le 1.73$, $R_s$ increases with $a$ ...; when $a > 1.73$, $R_s$ decreases again with $a$"*.
- **Discrepancy**: The closed form on $[1, 3]$ is $\frac{1}{2}\log_2\bigl(3a / (a^2 - a + 3)\bigr)$ (`optimalSecrecyRate_ex_two_two_strong_eq`), whose derivative changes sign at $3 - a^2 = 0$, i.e. at the exact peak $a = \sqrt{3} \in (1.73, 1.74)$ rather than $1.73$.
- **Lean verification & repair**: `Papers.arxiv_0804_1382.sqrt_three_approx_bounds`, `strictMonoOn_optimalSecrecyRate_ex_two_two_Icc_one_sqrt_three`, `strictAntiOn_optimalSecrecyRate_ex_two_two_Icc_sqrt_three_three`, `isMaxOn_optimalSecrecyRate_ex_two_two_sqrt_three`, and `optimalSecrecyRate_ex_two_two_approx_lt_peak` (`PowerControl.lean`) prove exact monotonicity on $[1, \sqrt{3}]$, strict decrease on $[\sqrt{3}, 3]$, and a strict gap between $a = 1.73$ and the peak $a = \sqrt{3}$.
