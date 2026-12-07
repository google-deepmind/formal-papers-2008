# Quantum Gravity as the Way from Spacetime to Space Quantum States Thermodynamics

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of L. A. Glinka, *"Quantum gravity as the way from spacetime to space quantum states thermodynamics"* (`arXiv:0803.1533v6`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of L. A. Glinka, *"Quantum gravity as the way from spacetime to space quantum states thermodynamics"* (`arXiv:0803.1533v6`). Each entry cites the source location in `arXiv:0803.1533v6`, describes the discrepancy, and references both the formalized counterexample and the amended statement proved under standard Lean axioms.

---

### 1. ADM 3+1 Geometry & Determinant Reduction (`AdmGeometry.lean`)

1. **Sign of the 4-metric determinant (Section 2.2, eq. (12))**:
   - **Source statement**: Writes $g = N^2 h$ for the determinant of the $4$-dimensional ADM spacetime metric in Lorentzian signature $(-, +, +, +)$.
   - **Note**: With $g_{00} = -N^2 + N_i N^i$, $g_{0i} = N_i$, and $g_{ij} = h_{ij}$, column elimination yields $\det g = -N^2 \det h$.
   - **Formalization**:
     - Counterexample: `admMetric4_det_counterexample` ($N = 1$, $N^i = 0$, $h = I_3$, where $\det g = -1 \neq +1$).
     - Amended identity: `admMetric4_det`.

2. **Unit timelike normal vector and covector signs (Section 2.2, eq. (17))**:
   - **Source statement**: Writes $n^\mu = [-1/N, -N^i/N]$ and $n_\mu = [-N, 0]$ with $n^\mu n_\mu = 1$.
   - **Note**: For any nonzero shift $N^i \neq 0$, the vector $[-1/N, -N^i/N]$ is not orthogonal to constant-time hypersurfaces because $(g n)_i = -2 N_i / N \neq 0$. Setting $n^\mu = [-1/N, +N^i/N]$ gives $(g n)_i = 0$ and formal contraction $n^\mu n_\mu = 1$, while metric index lowering yields $g_{\mu\nu} n^\nu = [+N, 0] = -n_\mu$ (and $g_{\mu\nu}(-n^\nu) = [-N, 0] = n_\mu$) with Lorentzian norm $g_{\mu\nu} n^\mu n^\nu = -1$.
   - **Formalization**:
     - Counterexample: `admNormalVec_paper_not_dual_counterexample`.
     - Amended identities: `admNormalVec_dotProduct_admNormalCovec`, `admMetric4_mulVec_admNormalVec`, `admMetric4_mulVec_neg_admNormalVec`, `admMetric4_quadForm_admNormalVec`.

3. **DeWitt kinetic contraction sign (Section 2.2, eqs. (14) and (24))**:
   - **Source statement**: Writes $+\sqrt{h}\bigl((K^i_i)^2 - (K^2)^i_i\bigr)$ for the contraction $G_{ijkl}\pi^{ij}\pi^{kl}$ in the Hamiltonian constraint.
   - **Note**: Contracting $G_{ijkl} = \frac{1}{2} h^{-1/2}(h_{ik}h_{jl} + h_{il}h_{jk} - h_{ij}h_{kl})$ with $\pi^{ij} = \sqrt{h}(h^{ij} K^a_a - K^{ij})$ yields $\sqrt{h}\bigl(\mathrm{tr}(h^{-1} K h^{-1} K) - (\mathrm{tr}(h^{-1} K))^2\bigr)$, which has the opposite sign.
   - **Formalization**:
     - Counterexample: `dewittMetric_contract_momentum_counterexample` ($h = I_3$, $K = \mathrm{diag}(0, 1, 2)$, giving $-4 \neq +4$).
     - Amended identity: `dewittMetric_contract_momentum`.

4. **Matrix-inverse variation and reduced Wheeler–DeWitt first-derivative term (Section 3, eqs. (47)–(54))**:
   - **Source statement**: Treats $h^{ij}$ as the entrywise reciprocal $1/h_{ij}$ and reduces $-G_{ijkl}\frac{\partial^2 \psi(\det h)}{\partial h_{ij}\partial h_{kl}}$ to $\frac{3}{2} h^{3/2} \psi''(h)$.
   - **Note**: For a non-diagonal invertible $3 \times 3$ matrix, the matrix inverse differs from the entrywise reciprocal, and differentiating $\det H \cdot H^{-1}$ produces an additional first-derivative term $h(h^{ij}h^{kl} - h^{il}h^{jk})\psi'(h)$ in $\frac{\partial^2 \psi(\det h)}{\partial h_{ij}\partial h_{kl}}$. Contracting $-G_{ijkl}$ gives $\frac{3}{2} h^{3/2} \psi''(h) + 6 h^{1/2} \psi'(h)$, which maps via the Liouville substitution $\phi(h) = h^2 \psi(h)$ to the one-dimensional Klein–Gordon–Fock equation $(h^2 \psi)'' + \bigl(m^2[h] - \frac{2}{h^2}\bigr)(h^2 \psi) = 0$.
   - **Formalization**:
     - Counterexamples: `inv_entrywise_ne_matrix_inv_counterexample` ($H = \begin{pmatrix} 2 & 1 & 0 \\ 1 & 2 & 0 \\ 0 & 0 & 1 \end{pmatrix}$ with $H_{01} = 1 \neq 0$) and `wheelerDeWitt_det_reduction_counterexample` ($H = \mathrm{diag}(1, 2, 3)$, $\psi = \mathrm{id}$).
     - Amended theorems: `secondDeriv_comp_det`, `neg_dewittMetric_contract_hessian_comp_det`, `wheelerDeWitt_repaired_liouville`, `wheelerDeWitt_comp_det_iff`.

---

### 2. Canonical Reduction, Second Quantization & Fock Correlators (`QuantizationFock.lean`)

5. **Dirac-like first-order form sign and positivity/Hermiticity of the mass matrix (Section 4.1, eqs. (56), (58), and (59))**:
   - **Source statement**: Rewrites the first-order system $\Psi' = \Pi_\Psi$, $\Pi_\Psi' = -m^2 \Psi$ (eq. (56)) in Dirac-like form $(i\Gamma^\mu\partial_\nu - M^\mu_\nu)\Phi_\mu = 0$ (eq. (58)) with $\Gamma^0 = -i I_2$ and states that $M^\mu_\nu = \begin{pmatrix} 0 & -1 \\ -m^2 & 0 \end{pmatrix} \ge 0$ is positive semidefinite (eq. (59)).
   - **Note**: Expanding $(i\Gamma^0\partial_h - M^\mu_\nu)\Phi$ with $\Gamma^0 = -i I_2$ and $(0, 1)$ entry $-1$ in $M^\mu_\nu$ yields first component $d\psi + \pi$ rather than $d\psi - \pi$ (a sign flip relative to eq. (56), recorded in `diracForm_eq_firstOrder`). Moreover, `massMatrix2 mSq` is Hermitian if and only if $m^2 = 1$, and even at $m^2 = 1$ it has eigenvalues $\pm 1$ (with quadratic form $-2$ on $(1, 1)$), so it is never positive semidefinite for any $m^2 \in \mathbb{R}$.
   - **Formalization**:
     - Dirac-form sign identity: `diracForm_eq_firstOrder`.
     - Counterexamples / characterizations: `massMatrix2_isHermitian_iff`, `massMatrix2_not_hermitian`, `massMatrix2_not_posSemidef`.

6. **Swapped diagonal entries in quadratic Hamiltonian forms (Sections 4.1–4.2, eqs. (65), (74), and (76))**:
   - **Source statement**: Writes the quadratic form matrix for $\Phi = (\Psi, \Pi_\Psi)^T$ with $(0, 0)$ entry $1/2$ and $(1, 1)$ entry $m^2 / 2$.
   - **Note**: In $\frac{1}{2}(\Pi_\Psi^2 + m^2 \Psi^2)$, the coefficient of $\Psi^2$ is $m^2 / 2$ and the coefficient of $\Pi_\Psi^2$ is $1/2$.
   - **Formalization**:
     - Counterexamples: `classicalQuadForm_paper_ne`, `paperOffDiagHamiltonianMatrix_ne`.
     - Amended theorems: `classicalHamiltonian_eq_quadForm`, `algQuadForm_offDiagHamiltonian`.

7. **Bogoliubov ODE sign and superfluid ansatz compatibility (Section 4.2, eq. (88))**:
   - **Source statement**: Writes $(u', v')^T = A(h) (u, v)^T$ for the Bogoliubov coefficients.
   - **Note**: Differentiating $B'(h) = U(h) B(h) = 0$ yields $U'(h) = -U(h) A(h)$, and the superfluid ansatz $(u, v) = (e^{i\theta}\cosh\varphi, e^{i\theta}\sinh\varphi)$ satisfies $(u', v')^T = \begin{pmatrix} i\theta' & \varphi' \\ \varphi' & i\theta' \end{pmatrix} (u, v)^T$, which cannot equal $A(h)(u, v)^T$ when $m(h) \neq 0$ and $\varphi(h) \neq 0$.
   - **Formalization**:
     - Counterexample: `bogoliubovAnsatz_ne_dynamicalBasisMatrix`.
     - Amended identities: `hasDerivAt_secondQuantMatrixInv`, `hasDerivAt_bogoliubovVec`.

8. **Field operator normalization factor (Section 4.3, eq. (100))**:
   - **Source statement**: Writes the coefficient $(1 / (2\sqrt{2 m_I}))\sqrt{m_I^2 / m^2}\,e^{\mp i\theta}$ in the field expansion.
   - **Note**: Evaluating the matrix product $Q(m) G(m, m_I, \theta)$ gives $(1 / \sqrt{2 m_I})\sqrt{m_I^2 / m^2}\,e^{\mp i\theta}$, which is $2$ times the coefficient written in eq. (100).
   - **Formalization**:
     - Discrepancy & exact identity: `secondQuantMatrix_mul_monodromyMatrix`, `fieldOperator_factor_discrepancy`.

9. **Missing $n!$ factor in multi-quantum Fock vacuum correlators (Section 4.3, eqs. (108), (114), and (115))**:
   - **Source statement**: Omits the factorial factor $n!$ in $\langle 0 | G_I^n (G_I^\dagger)^n | 0 \rangle$ for $n \ge 2$ and places the vacuum norm factor $\langle 0 | 0 \rangle^{(n'+n)/2}$ on the left-hand side of the general correlator identity.
   - **Note**: Since $[G_I, G_I^\dagger] = 1$, induction on $n$ gives $\langle 0 | G_I^n (G_I^\dagger)^n | 0 \rangle = n!\,\langle 0 | 0 \rangle$.
   - **Formalization**:
     - Counterexamples: `fock_n2_correlator_counterexample`, `fieldOperator_sq_vacuum_discrepancy`.
     - Amended theorems: `fockVacuum_annihilator_pow_mul_creator_pow`, `spaceQuantumCorrelator_multi_diag`.

---

### 3. Perturbative Mass Series & Cosmological Constant (`PerturbativeCorrelators.lean`)

10. **Missing square in the graviton pole locus equation (Section 4.3, eqs. (138), (140), and (144))**:
    - **Source statement**: From the regularized one-point correlator (eq. (138)) with denominator $2\theta - (3\theta^2 + 4\theta - 1)(h - h_I)^2$, writes the real pole condition in eqs. (140) and (144) as $h - h_I = \frac{2\theta}{3\theta^2 + 4\theta - 1}$.
    - **Note**: Setting the denominator $2\theta - (3\theta^2 + 4\theta - 1)(h - h_I)^2$ to zero yields $(h - h_I)^2 = \frac{2\theta}{3\theta^2 + 4\theta - 1}$ rather than $h - h_I = \frac{2\theta}{3\theta^2 + 4\theta - 1}$.
    - **Formalization**:
      - Amended theorem: `gravitonPole_denominator_zero_iff` (with branch analysis in `gravitonPoleDeltaSq_pos_and_strictAntiOn`, `gravitonPoleDeltaSq_neg_on_Ioo`, and `noDetectionTheta_root_and_bounds`).

11. **Sign of $\Psi''[h]\Psi[h]$ in the Hamiltonian-eliminated ODE and integral formula (Section 5.1, eqs. (155) and (157), and Section 5.2)**:
    - **Source statement**: Writes $\Psi''[h]\Psi[h] = 2H[h] - (\Psi'[h])^2$ (eq. (155)) and infers $m^2[h] = 0$ for constant nonzero $H[h] = H_0$ in Section 5.2.
    - **Note**: Combining $\Psi''[h] = -m^2[h]\Psi[h]$ with $H[h] = \frac{1}{2}((\Psi'[h])^2 + m^2[h]\Psi^2[h])$ yields $\Psi''[h]\Psi[h] = (\Psi'[h])^2 - 2H[h]$. For $\Psi(h) = \sin h$ and $m(h) = 1$, the Klein–Gordon–Fock equation holds everywhere with constant Hamiltonian $H(h) = 1/2$, while eq. (155) fails at $h = \pi / 2$.
    - **Formalization**:
      - Counterexamples: `kleinGordon_vs_modifiedODE_counterexample`, `constHamiltonian_massSq_eq_zero`.
      - Amended identity: `modifiedODE_integral_rep`.

12. **Missing $1/4$ prefactor and extra $\alpha_2$ factor in perturbative mass sums (Section 4.3, eq. (130), and Sections 5.2–5.3, eqs. (167), (170), (181)–(182))**:
    - **Source statement**: Omits the factor $1/4$ in eq. (130), in the renormalized tachyon formula eq. (170) ($-1/(\Delta - i\eta)^2$, reducing at $\eta = 0$ to $-1/\Delta^2$ rather than $-1/(4\Delta^2)$), and in the corresponding geometric-series mass-squared formulas in Sections 5.2–5.3, while including an extra factor $\alpha_2$ multiplying $\alpha_1^2 + 2\alpha_1$ in the full perturbative mass-squared expansion.
    - **Note**: Summing $m_0^2[h] + \sum_{k=1}^\infty \delta^{(k)} m^2[h]$ from eqs. (167) (`tachyonMassSq`) and (181) (`pertOrderTerm`) yields `pertMassSqExact` (`hasSum_pertOrderTerm`, `tachyonMassSq_add_tsum_pertOrderTerm`), which differs from `pertMassSqFull` (`pertMassSqCorr = 4 * pertMassSqFull`). Substituting $(\alpha_0, \alpha_1, \alpha_2) = (\varepsilon, \Delta\varepsilon, \Delta^2\varepsilon/2)$ into eq. (181) gives $\delta^{(k)}m^2 = (-1)^{k-1}\frac{k+1}{4 \cdot 2^k}\Delta^{k-2}\varepsilon^k$ (`pertOrderTerm_constPert`) rather than eq. (192) (`constPertTerm`, separated at $(\Delta, \varepsilon, k) = (1, 1, 1)$ by `pertOrderTerm_constPert_ne_constPertTerm`). Meanwhile, the constant-perturbation power series (`constPertTerm`) and inverse-volume power series (`massSeriesCoeff`, with $G[n] = n - 1$ for $n \ge 1$ as in `ed.tex:866`) sum to $4 \cdot \mathrm{pertMassSqExact}$ (`tsum_massSeriesCoeff_eq_four_mul_pertMassSqExact`), and at $\eta = 0$ `renormTachyonMassSq Δ 0 = 4 * tachyonMassSq Δ`.
    - **Formalization**:
      - Counterexamples / exact comparisons: `renormTachyonMassSq_zero_eq`, `renormTachyonMassSq_zero_ne_tachyonMassSq`, `pertMassSqFull_ne_exact_witness` at $(\Delta, \alpha_0, \alpha_1, \alpha_2) = (1, 0, 1, 2)$, `pertMassSqCorr_eq_four_mul_pertMassSqFull`, `hasSum_pertOrderTerm`, `tachyonMassSq_add_tsum_pertOrderTerm`, `pertOrderTerm_constPert`, `pertOrderTerm_constPert_ne_constPertTerm`, `tsum_massSeriesCoeff_eq_four_mul_pertMassSqExact`.

13. **Factor of $2$ on $(\varrho + \rho_{\mathrm{DM}})$ in the cosmological constant formula (Section 5.3, eq. (205))**:
    - **Source statement**: Writes $\Lambda = \frac{R - 3(\varrho + \rho_{\mathrm{DM}})}{2}$.
    - **Note**: Substituting $m^2 = \frac{4}{h}\rho_{\mathrm{DM}}$ from the dark-matter density relation in Section 5.3 into $\frac{2}{3h}(R - 2\Lambda - 6\varrho) = m^2$ yields $\Lambda = \frac{R - 6(\varrho + \rho_{\mathrm{DM}})}{2}$.
    - **Formalization**:
      - Counterexample: `cosmologicalLambda_erratum_witness`.
      - Amended theorem: `cosmologicalLambda_eq_of_darkMatter`.

---

### 4. Density Matrix, Grand Canonical Ensemble & Thermodynamics (`DensityMatrixEnsemble.lean`, `StablePhaseThermodynamics.lean`)

14. **Matrix logarithm of the singular density matrix and entropy positivity (Section 6.2, eqs. (226)–(228))**:
    - **Source statement**: Writes an explicit $2 \times 2$ matrix for $\ln D[h]$ and derives $S(\xi) = \frac{8\xi(\xi + 1)}{(2\xi + 1)^2} - \ln(2\xi + 1)$.
    - **Note**: Because $\det D(u, v) = 0$ (`densityMatrix_det_eq_zero`), $D(u, v)$ is singular and admits no complex matrix logarithm (`¬ ∃ A, exp A = densityMatrix u v`), and the explicit matrix written for $(u, v) = (1, 0)$ does not exponentiate to `densityMatrix 1 0`. Moreover, the normalized density matrix $\rho = (|u|^2 + |v|^2)^{-1} D(u, v)$ is a rank-1 orthogonal projection ($\rho^2 = \rho$) with eigenvalues $1$ and $0$ (hence zero von Neumann entropy $\lim_{p \to 0^+} -(1 \ln 1 + p \ln p) = 0$), whereas `sqsEntropy ξ` becomes strictly negative for $\xi \ge 4$.
    - **Formalization**:
      - Counterexamples / non-existence theorems: `densityMatrix_no_matrixExp`, `paperLogDensityMatrix_exp_ne`, `normalizedDensityMatrix_eigenvalues`, `sqsEntropy_neg_at_four`.

15. **Mutual inconsistency of the two grand-canonical thermodynamic matching identifications (Section 6.2, eqs. (229)–(233))**:
    - **Source statement**: Simultaneously assumes $z^{-1} e^{U/T} - 1 = 2\xi + 1$ (first matching identification) and $\frac{8\xi(\xi + 1)}{(2\xi + 1)^2} = \left(\frac{U}{T} - \ln z\right) \frac{z^{-1} e^{U/T}}{z^{-1} e^{U/T} - 1}$ (second matching identification) to obtain $\frac{U - \mu N}{T} = \frac{4\xi}{2\xi + 1}$.
    - **Note**: From the first identification and $z = e^{\mu N / T}$ alone, $\frac{U - \mu N}{T} = \ln(2\xi + 2)$ (`sqs_grandCanonical_matching`). Because $\frac{4\xi}{2\xi + 1} < \ln(2\xi + 2)$ for all $\xi \ge 0$, no real parameters $(\xi, z, U, T)$ with $\xi \ge 0$, $T \neq 0$, $z > 0$ can satisfy both identifications simultaneously (`sqs_grandCanonical_identities_inconsistent`), so the paper's eq. (233) does not hold under the first identification (`sqs_grandCanonical_ki_counterexample`). Separating the substituted prefactor ratio $r$ ($r - 1 = 2\xi + 1$) in eq. (230) from $z^{-1} e^{U/T}$ recovers the algebraic derivation of eq. (233) non-vacuously for $\xi > 0$ (`sqs_grandCanonical_paper_ki_of_id2`, witnessed by `sqs_grandCanonical_paper_ki_of_id2_inhabited`).
    - **Formalization**:
      - Counterexample & impossibility theorem: `sqs_grandCanonical_ki_counterexample`, `sqs_grandCanonical_identities_inconsistent`.
      - Repaired conditional matching & non-vacuity witness: `sqs_grandCanonical_matching`, `sqs_grandCanonical_matching_inhabited`.
      - Decoupled prefactor-ratio algebraic derivation & non-vacuity witness: `sqs_grandCanonical_paper_ki_of_id2`, `sqs_grandCanonical_paper_ki_of_id2_inhabited`.

16. **Ensemble trace internal energy vs. Section 6.4 internal energy formula (Sections 6.3–6.4)**:
    - **Source statement**: Evaluates the internal energy from the ensemble trace ratio $\mathrm{tr}(D H) / \mathrm{tr}\,D = m\bigl(|v|^2 + \frac{1}{2} + \frac{|v|^2(1+|v|^2)}{|v|^2+1/2}\bigr)$ in Section 6.3 and then writes $U(\xi) = m_I \frac{3\xi^2 + 3\xi + 1}{2\xi + 1}(\sqrt{\xi} - \sqrt{\xi + 1})^2$ in Section 6.4.
    - **Note**: Substituting $m_- = m_I(\sqrt{\xi} - \sqrt{\xi + 1})^2$ and $|v|^2 = \xi$ into the Section 6.3 trace ratio gives $U_{\mathrm{exact}}(m_I, \xi) = m_I \frac{8\xi^2 + 8\xi + 1}{2(2\xi + 1)}(\sqrt{\xi} - \sqrt{\xi + 1})^2$, which takes value $m_I / 2$ at $\xi = 0$ and limit $\frac{1}{2} m_I$ as $\xi \to \infty$, whereas the Section 6.4 formula writes numerator $3\xi^2 + 3\xi + 1$, which takes value $m_I$ at $\xi = 0$ and limit $\frac{3}{8} m_I$ as $\xi \to \infty$.
    - **Formalization**:
      - Counterexample: `stableInternalEnergy_ne_exact`.
      - Exact trace identity: `stableInternalEnergyExact_eq_ensemble_trace`.

17. **Missing factor of $3$ in temperature and expanded thermodynamic potential discrepancies (Section 6.4)**:
    - **Source statement**: Writes $T(\xi) = m_I \left[4\xi^2 + 4\xi + 1 - \frac{3\xi^2 + 3\xi + 1}{\sqrt{\xi(\xi + 1)}}(2\xi + 1)\right] \frac{3(\sqrt{\xi} - \sqrt{\xi + 1})^2}{8\xi}$ and corresponding expanded expressions for $PV$, $TS$, $F$, $G$, and $H$ (`ed.tex:1207-1228`).
    - **Note**: Evaluating $T = \frac{2\xi + 1}{4\xi}(U - \mu N)$ from the paper's internal energy $U$, chemical potential $\mu$, and occupation number $N$ yields a factor of $3$ in the denominator of $\frac{3\xi^2 + 3\xi + 1}{3\sqrt{\xi(\xi + 1)}}$. With this factor of $3$, $T(\xi)$ matches the paper's energy–temperature ratio $U/T$, classical limit $\lim_{\xi \to \infty} T = \frac{3}{16} m_I$, equipartition value $\lim_{\xi \to \infty} U/T = 2 = 4/2$, and condensate temperature $T(1/2) > 0$; without the factor of $3$, $T(1/2) < 0$. Moreover, the expanded formulas for $PV$, $TS$, $F$, $G$, and $H$ (`ed.tex:1207-1228`) omit that same factor of $3$, and the expanded formulas for $F$ (`ed.tex:1216-1217`) and $G$ (`ed.tex:1221-1222`) additionally misplace $\frac{3\xi^2 + 3\xi + 1}{2\xi + 1}$ inside the second term rather than factoring it outside the braces (`helmholtz_expanded_mismatch_witness` shows that even after restoring the factor of $3$, the expanded formula for $F$ differs from $U - TS$ at $(m_I, \xi) = (1, 1/2)$ by $\frac{5}{8}(2 - \sqrt{3})$, whereas $U - TS$ matches the paper's condensate numerical value $0.19250\,m_I$). Accordingly, `stablePV`, `stableTS`, `stableHelmholtz`, `stableGibbs`, and `stableEnthalpy` formalize the defining thermodynamic relations (`ed.tex:1045, 1053, 1057, 1061`) using the repaired `stableTemperature`.
    - **Formalization**:
      - Counterexamples: `temperature_factor_three_counterexample`, `helmholtz_expanded_mismatch_witness`.
      - Amended theorems: `stableTemperature_eq_ki`, `stableEnergyTempRatio_eq`, `tendsto_stableTemperature_atTop`, `tendsto_stableEnergyTempRatio_atTop`, `condensate_exact_values`.

## Source & Attribution

- **Title**: *Quantum gravity as the way from spacetime to space quantum states thermodynamics*
- **Author**: Ł. A. Glinka (L. A. Glinka)
- **Source**: [https://arxiv.org/abs/0803.1533](https://arxiv.org/abs/0803.1533) (`arXiv:0803.1533v6`); New Advances in Physics, Vol. 2, No. 1, 1 - 62, 2008
- **Copyright**: Copyright © 2008 L. A. Glinka (retained under CC BY 3.0).
- **License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) — [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Disclaimer of Warranties**: This formalization is provided as-is without warranties of any kind, in accordance with the disclaimer of warranties in Section 5 of the CC BY 3.0 license.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_0803_1533/` and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint `arXiv:0803.1533v6`, with mathematical statements and proofs translated and formalized in Lean 4 (including explicit counterexamples and repaired forms for discrepancies noted in `## Formalization Notes`).
- **Non-Endorsement**: No endorsement by the original author(s) of this formalization or any derivative work is implied.

## Scope & Overview

This formalization covers the core mathematical definitions, equations, differential identities, asymptotic limits, and optimization results across **Sections 2 through 6** of `arXiv:0803.1533v6` (compiled from `ed.tex` and Figures 1–12), as summarized in the module architecture below:

- **Section 1** (*Einstein's Thermodynamic Legacy*, `ed.tex:50-71`) opens with an informal physical `Conjecture` (`ed.tex:64-66`: *"Gravitation determined by General Relativistic spacetime can be described as the effective quantum states thermodynamics"*), which has no formal mathematical hypotheses or label in the source and serves as the programmatic thesis realized by the constructions and theorems of Sections 2–6 (in particular `tendsto_stableEnergyTempRatio_atTop` with $f = 4$ spacetime degrees of freedom and `condensate_exact_values` in `StablePhaseThermodynamics.lean`).
- **Section 7** (*Summary*, `ed.tex:1312-1318`) is narrative concluding prose with no new equations or formal statements.
- **Omitted / unformalized source parts within Sections 2–6**:
  - Section 2.1 (`ed.tex:78-101`): Einstein–Hilbert action, Einstein field equations, and Riemann/Ricci/Christoffel tensor definitions;
  - Sections 2.2–2.3 (`ed.tex:118, 123-124, 132, 139-146, 160-194`): diffeomorphism constraints/commutators and the explicit expansion of $\varrho = n^\mu n^\nu T_{\mu\nu}$;
  - Section 4.3 (`ed.tex:506-604`): the general vacuum-norm identity in eq. (116) (only the diagonal multi-quantum case is formalized), the $\kappa_n$ Taylor expansion in eqs. (119)–(121), the self-interaction term in eq. (123), the numerical dark-matter estimate in eq. (126), the phase integral in eq. (128), and the Cardano cubic root formula in eq. (135);
  - Section 5.3 (`ed.tex:901-906, 913-944`): the alternate expanded forms of $\rho_{\mathrm{DM}}$ in eqs. (203)–(204) and the modified Einstein–Hilbert action and field equations in eqs. (206)–(213);
  - Section 6.4 (`ed.tex:1141, 1175`): monotonicity of $U(\xi)$ and $\mu(\xi)$ and the asymptotic limit $\lim_{\xi \to \infty} \mu(m_I, \xi) = 0$.
- Global ADM spacetime foliation and quantum ensemble trace constructions are formalized at the concrete finite-dimensional matrix, unital complex algebra (`[Ring A] [Algebra ℂ A]`), and real-analytic differential-equations level developed in Sections 2–6 of the paper.
- All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Module Architecture

| Module | Paper Sections | Main Topics Covered |
|:--- |:--- |:--- |
| [`Papers.arxiv_0803_1533.AdmGeometry`](Papers/arxiv_0803_1533/AdmGeometry.lean) | Sections 2–3 | $3+1$ ADM spacetime metric & inverse, $\det g = -N^2 \det h$, unit timelike normal, DeWitt superspace metric contractions, and exact second-order chain rule for $\psi \circ \det$ |
| [`Papers.arxiv_0803_1533.QuantizationFock`](Papers/arxiv_0803_1533/QuantizationFock.lean) | Section 4.1–4.3 | First-order Klein–Gordon–Fock system, Clifford algebra, second quantization, Bogoliubov–superfluid transformation, Fock vacuum states, and multi-quantum correlators |
| [`Papers.arxiv_0803_1533.PerturbativeCorrelators`](Papers/arxiv_0803_1533/PerturbativeCorrelators.lean) | Sections 4.3, 5 | Rational one-point correlator & graviton poles, classical field-theory integral representation, tachyon groundstate, perturbation series, and cosmological constant |
| [`Papers.arxiv_0803_1533.DensityMatrixEnsemble`](Papers/arxiv_0803_1533/DensityMatrixEnsemble.lean) | Sections 6.1–6.3 | Singular Bogoliubov density matrix, non-existence of matrix logarithm, grand canonical ensemble matching, Hamiltonian spectrum, and two-phase correlator asymptotics |
| [`Papers.arxiv_0803_1533.StablePhaseThermodynamics`](Papers/arxiv_0803_1533/StablePhaseThermodynamics.lean) | Sections 6.4–6.5 | Stable-phase thermodynamic functions, classical equipartition ($f = 4$), Cold Big Bang initial-data limits ($\xi \to 0^+$), and Bose condensation at maximum entropy ($S(1/2) = \frac{3}{2} - \ln 2$) |

## Key Formalized Results

1. **ADM Decomposition & Exact Determinant Reduction (`AdmGeometry.lean`)**:
   - Exact inverse verification (`admMetric4_mul_admInvMetric4`, `admInvMetric4_mul_admMetric4`), determinant formula `admMetric4_det` ($\det g = -N^2 \det h$), and Lorentzian unit normal identities (`admMetric4_mulVec_admNormalVec`, `admMetric4_quadForm_admNormalVec`).
   - DeWitt metric contractions `dewittMetric_contract_inv` ($G_{ijkl} h^{ij} h^{kl} = -\frac{3}{2} h^{-1/2}$) and `dewittMetric_contract_momentum` ($G_{ijkl}\pi^{ij}\pi^{kl} = \sqrt{h}(\mathrm{tr}(h^{-1}Kh^{-1}K) - (\mathrm{tr}(h^{-1}K))^2)$).
   - Second Fréchet derivative of $H \mapsto \psi(\det H)$ (`secondDeriv_comp_det`), contraction with $-G_{ijkl}$ yielding $\frac{3}{2} h^{3/2} \psi''(h) + 6 h^{1/2} \psi'(h)$ (`neg_dewittMetric_contract_hessian_comp_det`), and equivalence with the Liouville-transformed 1D Klein–Gordon–Fock equation for $\phi(h) = h^2 \psi(h)$ (`wheelerDeWitt_repaired_liouville`, `wheelerDeWitt_comp_det_iff`).

2. **Canonical Reduction, Second Quantization & Fock Correlators (`QuantizationFock.lean`)**:
   - Equivalence of the 1D Klein–Gordon–Fock ODE with the first-order matrix system (`kleinGordon_iff_firstOrderSystem`, `firstOrderSystem_iff_matrix_mulVec`), Clifford anticommutation relations (`cliffordGamma_anticomm`), and Hermitian/positivity analysis of `massMatrix2` (`massMatrix2_isHermitian_iff`, `massMatrix2_not_posSemidef`).
   - Canonical commutation preservation under Bogoliubov transformations (`bogoliubov_preserves_ccr`), superfluid parametrization (`bogoliubov_superfluid_mass_eq`), monodromy matrix identity `secondQuantMatrix_mul_monodromyMatrix`, and multi-quantum Fock vacuum correlators with the exact `n!` factor (`fockVacuum_annihilator_pow_mul_creator_pow`, `spaceQuantumCorrelator_multi_diag`).

3. **Perturbative Mass Series & Graviton Correlator Poles (`PerturbativeCorrelators.lean`)**:
   - Euler–Lagrange / Klein–Gordon equivalence (`eulerLagrange_iff_kleinGordon`), tachyon parameter surface (`tachyon_soe_iff_param`, `tachyon_soe_imp_surface`), renormalized tachyon comparison (`renormTachyonMassSq_zero_eq`, `renormTachyonMassSq_zero_ne_tachyonMassSq`), perturbation series sums (`hasSum_pertOrderTerm`, `tachyonMassSq_add_tsum_pertOrderTerm`, `hasSum_constPertTerm`, `hasSum_massSeriesCoeff`), and dark-matter / cosmological-constant relation (`cosmologicalLambda_eq_of_darkMatter`).
   - Monotonicity and pole branches of the regularized one-point correlator (`unitTachyonCorrelator_strictMonoOn_Ioo`, `gravitonPoleDeltaSq_pos_and_strictAntiOn`, `gravitonPoleDeltaSq_neg_on_Ioo`, `noDetectionTheta_root_and_bounds`).

4. **Density Matrix, Grand Canonical Ensemble & Two Phases (`DensityMatrixEnsemble.lean`)**:
   - Hermiticity, trace, singularity ($\det D = 0$), projection law $D^2 = (\mathrm{tr}\,D) D$, non-existence of any complex matrix logarithm (`densityMatrix_no_matrixExp`), and rank-1 projection idempotence and zero von Neumann entropy limit (`normalizedDensityMatrix_eigenvalues`).
   - Grand canonical Bose-Einstein entropy identities (`boseGasEntropyPaper_eq_boseGasEntropy`, `boseGasEntropy_eq_occupation_log`), conditional thermodynamic matching (`sqs_grandCanonical_matching`, `sqs_grandCanonical_matching_inhabited`), mutual inconsistency of the two matching identifications (`sqs_grandCanonical_identities_inconsistent`), Hamiltonian eigenvalues (`hamiltonianMatrix_charpoly_roots`), and monotonicity/asymptotics of the unstable and stable one-point correlators (`onePointCorrelatorPhase_unstable_strictAntiOn_and_tendsto`, `onePointCorrelatorPhase_stable_strictMonoOn_and_tendsto`).

5. **Stable-Phase Thermodynamics, Cold Big Bang & Bose Condensation (`StablePhaseThermodynamics.lean`)**:
   - Ensemble-derived internal energy trace identity `stableInternalEnergyExact_eq_ensemble_trace` vs. Section 6.4 internal energy `stableInternalEnergy_ne_exact`, exact chain-rule chemical potential $\mu = \frac{dU}{d\xi}\left(\frac{dN}{d\xi}\right)^{-1}$ (`stableChemPotential_eq_deriv`), temperature relation $T = \frac{2\xi + 1}{4\xi}(U - \mu N)$ (`stableTemperature_eq_ki`), expanded Helmholtz mismatch witness (`helmholtz_expanded_mismatch_witness`), and correlator inversion `vacuumCount_of_onePointCorrelator`.
   - Classical equilibrium limits ($\xi \to \infty$): $U \to \frac{3}{8} m_I$, $T \to \frac{3}{16} m_I$, equipartition ratio $\frac{U}{T} \to 2 = \frac{4}{2}$ (`tendsto_stableEnergyTempRatio_atTop`), $PV \to 0$, $TS \to -\infty$, $F \to +\infty$, $G \to +\infty$, and $H \to \frac{3}{8} m_I$.
   - Cold Big Bang limits ($\xi \to 0^+$): $N \to 1$, $U \to m_I$, $\frac{PV}{T} \to \ln 2$, $\mu \to +\infty$, $T \to -\infty$ (`tendsto_stableTemperature_nhdsGT`), $F \to +\infty$, $G \to -\infty$, and $H \to -\infty$.
   - Global entropy optimization & Bose condensation: $S'(\xi) = \frac{2(1 - 2\xi)(3 + 2\xi)}{(2\xi + 1)^3}$ (`hasDerivAt_sqsEntropy`), strict monotonicity on $[0, \frac{1}{2}]$, strict antitonicity on $[\frac{1}{2}, \infty)$, unique global maximum $S(\frac{1}{2}) = \frac{3}{2} - \ln 2$ (`sqsEntropy_le_condensate`, `sqsEntropy_lt_condensate`), unique positive zero crossing (`existsUnique_pos_sqsEntropy_eq_zero`), exact condensate values (`condensate_exact_values`), and 5-decimal-place bounds (`condensate_mass_ratio_bounds`, `stableInternalEnergy_half_bounds`–`stableEnthalpy_half_bounds`).
