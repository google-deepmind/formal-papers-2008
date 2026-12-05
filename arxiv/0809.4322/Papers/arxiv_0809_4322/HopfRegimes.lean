module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Berger, "Non-Standard Analysis,
   Multiplication of Schwartz Distributions and Delta-Like Solution of Hopf's Equation",
   arXiv:0809.4322, https://arxiv.org/abs/0809.4322. Original paper copyright (c) 2008 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_0809_4322.HopfConservation
public import Papers.arxiv_0809_4322.HopfDeltaSolution
public import Papers.arxiv_0809_4322.HopfMomentExistence
public import Papers.arxiv_0809_4322.HopfWeakSolution
public import Papers.arxiv_0809_4322.InternalSetsAndSaturation
public import Papers.arxiv_0809_4322.NonstandardNumbers
public import Papers.arxiv_0809_4322.NonstandardSmooth
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Soliton Parameter Regimes and Comparison with Perturbation Theory

Formalization of the concluding soliton parameter regimes and the remark comparing with Radyna's
perturbation-theory framework in Section 14 (`main.tex:2300-2351`,
`arXiv:0809.4322v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

## Main declarations

* `hopfAmplitude_mem_rhoModerateReal_of_mem_hopfCompact`,
  `hopfAmplitude_mem_infinitesimal_of_rho_mul_mem_infinitesimal`,
  `hopfAmplitude_mem_infinitesimal_of_finite_velocity`,
  `hopfAmplitude_mem_finite_not_infinitesimal_of_scaled_inv`: amplitude $\rho$-moderation bounds.
* `small_signal_regime_finite_velocity`, `exists_small_signal_finite_velocity_witness`,
  `small_signal_regime_infinite_velocity`, `exists_small_signal_infinite_velocity_witness`,
  `explosion_regime`, `exists_explosion_regime_witness`: concrete soliton regimes ($u_0 = 0$)
  for the weak Hopf PDE $\overset{\rho}{\simeq}$ and the repaired conservation law.
* `realWaveResidual`, `realWaveResidual_def`, `realWaveResidual_eq`,
  `radyna_perturbation_approximation`, `radyna_perturbation_approximation_zero_bg`,
  `nonstd_uniform_hopf_approximation`: classical $O(\varepsilon^n)$ perturbation approximation
  with $\Theta_n \in S_n$ and its uniform non-standard upgrade using a single
  $\Theta \in \bigcap_{m=0}^\infty \overline{S}_m^{\mathrm{cpt}}$.

## Formalization notes

Corresponds to Section 14 (`main.tex:2300-2351`, `arXiv:0809.4322v1`), including `Remark 14.1`
(`radyna_perturbation_approximation` uses $A(\varepsilon) = 2\varepsilon(v - u_0) / \int \theta^2$
from `main.tex:2302`).
-/

public section

namespace Papers.arxiv_0809_4322

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions SchwartzMap Topology

/-! ### 1. Private Non-Standard Arithmetic and Schwartz Helpers -/

private lemma mul_mem_nonstdRealFinite {x y : NonstdReal 1}
    (hx : x ∈ nonstdRealFinite 1) (hy : y ∈ nonstdRealFinite 1) :
    x * y ∈ nonstdRealFinite 1 :=
  let ⟨m, hm⟩ := hx; let ⟨n, hn⟩ := hy
  ⟨m * n, by rw [abs_mul, Nat.cast_mul]; exact mul_lt_mul'' hm hn (abs_nonneg _) (abs_nonneg _)⟩

private lemma mul_mem_nonstdRealInfinitesimal_of_nonstdRealFinite {x y : NonstdReal 1}
    (hx : x ∈ nonstdRealFinite 1) (hy : y ∈ nonstdRealInfinitesimal 1) :
    x * y ∈ nonstdRealInfinitesimal 1 := fun n hn ↦ by
  obtain ⟨m, hm⟩ := hx
  have hm1 : (0 : NonstdReal 1) < m + 1 := by positivity
  have hlt := mul_lt_mul'' hm (hy (n * (m + 1)) (by positivity)) (abs_nonneg _) (abs_nonneg _)
  rw [← abs_mul] at hlt
  calc |x * y| < (m : NonstdReal 1) * ((n * (m + 1) : ℕ) : NonstdReal 1)⁻¹ := hlt
    _ ≤ (m + 1 : NonstdReal 1) * ((m + 1 : NonstdReal 1)⁻¹ * (n : NonstdReal 1)⁻¹) := by
        push_cast; rw [mul_inv, mul_comm (n : NonstdReal 1)⁻¹]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (n : NonstdReal 1)⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hm1.ne', one_mul]

private lemma inv_mem_nonstdRealFinite_of_notMem {x : NonstdReal 1}
    (hx : x ∉ nonstdRealInfinitesimal 1) : x⁻¹ ∈ nonstdRealFinite 1 :=
  ofNonstdReal_mem_nonstdFinite_iff.mp <| by
    rw [map_inv₀]
    exact inv_mem_nonstdFinite_of_notMem_nonstdInfinitesimal
      fun h ↦ hx (ofNonstdReal_mem_nonstdInfinitesimal_iff.mp h)

private lemma nonstdRealFinite_subset_rhoModerateReal {ρ x : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) (hx : x ∈ nonstdRealFinite 1) :
    x ∈ rhoModerateReal ρ :=
  ofNonstdReal_mem_rhoModerateComplex_iff.mp (rhoFiniteComplex_subset_rhoModerateComplex hρ0
    (nonstdFinite_subset_rhoFiniteComplex hρ0 hρ (ofNonstdReal_mem_nonstdFinite_iff.mpr hx)))

private lemma mem_hopfInternal_iInter_of_mem_compact_iInter {ρ : NonstdReal 1}
    {Θ : NonstdSchwartz 1} (hΘ : Θ ∈ ⋂ m : ℕ, hopfCompactInternalMomentSet ρ m) :
    Θ ∈ ⋂ m : ℕ, hopfInternalMomentSet ρ m :=
  Set.mem_iInter.mpr fun m ↦ (mem_hopfCompactInternalMomentSet_iff.mp (Set.mem_iInter.mp hΘ m)).1

private lemma sqIntegral_bounds_of_mem_compact {ρ : NonstdReal 1} {m : ℕ}
    {Θ : NonstdSchwartz 1} (hΘ : Θ ∈ hopfCompactInternalMomentSet ρ m) :
    0 < nonstdSchwartzSqIntegral Θ ∧ nonstdSchwartzSqIntegral Θ ∈ nonstdRealFinite 1 ∧
      nonstdSchwartzSqIntegral Θ ∉ nonstdRealInfinitesimal 1 := by
  obtain ⟨_, hlo, hhi, _⟩ := mem_hopfCompactInternalMomentSet_iff.mp hΘ
  refine ⟨by linarith, ⟨3, by rw [Nat.cast_ofNat, abs_of_pos (by linarith)]; linarith⟩,
    fun hinf ↦ by have hlt := hinf 2 zero_lt_two; rw [abs_of_pos (by linarith)] at hlt; linarith⟩

private lemma mem_nonstdRealInfinitelyLarge_of_pos_inv {x : NonstdReal 1} (hx0 : 0 < x)
    (hx : x ∈ nonstdRealInfinitesimal 1) : x⁻¹ ∈ nonstdRealInfinitelyLarge 1 := fun n ↦ by
  have hlt : x < ((n + 1 : ℕ) : NonstdReal 1)⁻¹ := by
    simpa [abs_of_pos hx0] using hx (n + 1) (Nat.succ_pos n)
  have hinv := inv_strictAnti₀ hx0 hlt
  rw [inv_inv] at hinv; rw [abs_of_pos (inv_pos.mpr hx0)]
  exact (by exact_mod_cast Nat.lt_succ_self n : (n : NonstdReal 1) < ((n + 1 : ℕ) : _)).trans hinv

private lemma nonstdSqrt_pos {ρ : NonstdReal 1} (hρ0 : 0 < ρ) : 0 < nonstdSqrt ρ :=
  lt_of_le_of_ne (nonstdSqrt_nonneg ρ) fun h0 ↦
    hρ0.ne' (by rw [← sq_nonstdSqrt hρ0.le, ← h0, zero_pow two_ne_zero])

/-! ### 2. Amplitude & Moderation Regimes (`main.tex:2300-2319`) -/

/-- For $\rho$-moderate background velocity $u_0$, velocity $v$, and compactly supported profile
$\Theta \in \overline{S}_m^{\mathrm{cpt}}$, the soliton amplitude
$A = 2\rho(v - u_0) / \int \Theta^2$ is $\rho$-moderate (`main.tex:2301-2303`). -/
theorem hopfAmplitude_mem_rhoModerateReal_of_mem_hopfCompact {m : ℕ} {ρ u₀ v : NonstdReal 1}
    (hρ0 : 0 < ρ) (hρ : ρ ∈ nonstdRealInfinitesimal 1)
    (hu₀ : u₀ ∈ rhoModerateReal ρ) (hv : v ∈ rhoModerateReal ρ)
    {Θ : NonstdSchwartz 1} (hΘ : Θ ∈ hopfCompactInternalMomentSet ρ m) :
    hopfAmplitude ρ u₀ v Θ ∈ rhoModerateReal ρ := by
  rw [mem_rhoModerateReal_iff] at hu₀ hv ⊢
  obtain ⟨k₁, hk₁⟩ := hu₀; obtain ⟨k₂, hk₂⟩ := hv
  obtain ⟨_, hI₂_lo, _, _⟩ := mem_hopfCompactInternalMomentSet_iff.mp hΘ
  have hI₂_pos : 0 < nonstdSchwartzSqIntegral Θ := by linarith
  have hρ1 : ρ ≤ 1 := by simpa [abs_of_pos hρ0] using (hρ 1 zero_lt_one).le
  have h8ρ : 8 * ρ < 1 := by
    have hρ8 := hρ 8 (by norm_num); rw [abs_of_pos hρ0] at hρ8
    nlinarith [show (8 : NonstdReal 1) * (8 : NonstdReal 1)⁻¹ = 1 by norm_num]
  let k := max k₁ k₂
  have hle (x : NonstdReal 1) (j : ℕ) (hj : j ≤ k) (hx : |x| ≤ (ρ ^ j)⁻¹) : |x| ≤ (ρ ^ k)⁻¹ :=
    hx.trans <| inv_anti₀ (pow_pos hρ0 k) (pow_le_pow_of_le_one hρ0.le hρ1 hj)
  have hvu : |v - u₀| ≤ 2 * (ρ ^ k)⁻¹ := (abs_sub v u₀).trans <|
    (add_le_add (hle v k₂ (le_max_right _ _) hk₂) (hle u₀ k₁ (le_max_left _ _) hk₁)).trans_eq
      (by ring)
  refine ⟨k, ?_⟩
  rw [hopfAmplitude_def, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hρ0,
    abs_of_pos hI₂_pos, div_le_iff₀ hI₂_pos]
  calc 2 * ρ * |v - u₀| ≤ 2 * ρ * (2 * (ρ ^ k)⁻¹) := mul_le_mul_of_nonneg_left hvu (by positivity)
    _ = (8 * ρ) * ((1 / 2 : NonstdReal 1) * (ρ ^ k)⁻¹) := by ring
    _ ≤ 1 * ((1 / 2 : NonstdReal 1) * (ρ ^ k)⁻¹) :=
        mul_le_mul_of_nonneg_right h8ρ.le (by positivity)
    _ ≤ (ρ ^ k)⁻¹ * nonstdSchwartzSqIntegral Θ := by
        rw [one_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hI₂_lo (by positivity)

/-- General small-signal amplitude lemma (`main.tex:2309-2312`): when $u_0 = 0$,
$\int \Theta^2 > 0$ is non-infinitesimal, and $\rho v \in \mathcal{I}({}^*\mathbb{R})$, the
soliton amplitude $A$ is infinitesimal and $\rho$-moderate. -/
theorem hopfAmplitude_mem_infinitesimal_of_rho_mul_mem_infinitesimal
    {ρ v : NonstdReal 1} (hρ0 : 0 < ρ) (hρ : ρ ∈ nonstdRealInfinitesimal 1)
    {Θ : NonstdSchwartz 1} (hI₂_pos : 0 < nonstdSchwartzSqIntegral Θ)
    (hI₂_not_inf : nonstdSchwartzSqIntegral Θ ∉ nonstdRealInfinitesimal 1)
    (hρv : ρ * v ∈ nonstdRealInfinitesimal 1) :
    hopfAmplitude ρ 0 v Θ ∈ nonstdRealInfinitesimal 1 ∧
      hopfAmplitude ρ 0 v Θ ∈ rhoModerateReal ρ := by
  have hA_inf : hopfAmplitude ρ 0 v Θ ∈ nonstdRealInfinitesimal 1 := by
    rw [show hopfAmplitude ρ 0 v Θ = (2 * (nonstdSchwartzSqIntegral Θ)⁻¹) * (ρ * v) by
      rw [hopfAmplitude_def, sub_zero]; field_simp [hI₂_pos.ne']]
    exact mul_mem_nonstdRealInfinitesimal_of_nonstdRealFinite
      (mul_mem_nonstdRealFinite ⟨3, by norm_num⟩
        (inv_mem_nonstdRealFinite_of_notMem hI₂_not_inf)) hρv
  exact ⟨hA_inf, nonstdRealFinite_subset_rhoModerateReal hρ0 hρ
    (nonstdRealInfinitesimal_subset_nonstdRealFinite 1 hA_inf)⟩

/-- Small-signal amplitude lemma specialized to finite velocities
$v \in \mathcal{F}({}^*\mathbb{R})$ (`main.tex:2309-2312`). -/
theorem hopfAmplitude_mem_infinitesimal_of_finite_velocity
    {ρ v : NonstdReal 1} (hρ0 : 0 < ρ) (hρ : ρ ∈ nonstdRealInfinitesimal 1)
    {Θ : NonstdSchwartz 1} (hI₂_pos : 0 < nonstdSchwartzSqIntegral Θ)
    (hI₂_not_inf : nonstdSchwartzSqIntegral Θ ∉ nonstdRealInfinitesimal 1)
    (hv : v ∈ nonstdRealFinite 1) :
    hopfAmplitude ρ 0 v Θ ∈ nonstdRealInfinitesimal 1 ∧
      hopfAmplitude ρ 0 v Θ ∈ rhoModerateReal ρ :=
  hopfAmplitude_mem_infinitesimal_of_rho_mul_mem_infinitesimal hρ0 hρ hI₂_pos hI₂_not_inf
    (by rw [mul_comm]; exact mul_mem_nonstdRealInfinitesimal_of_nonstdRealFinite hv hρ)

/-- General explosion amplitude lemma (`main.tex:2314-2318`): when $u_0 = 0$, $\int \Theta^2$ is
finite and non-infinitesimal, and $\rho v$ is finite and non-infinitesimal, the amplitude $A$ is
finite, non-infinitesimal, and $\rho$-moderate. -/
theorem hopfAmplitude_mem_finite_not_infinitesimal_of_scaled_inv
    {ρ v : NonstdReal 1} (hρ0 : 0 < ρ) (hρ : ρ ∈ nonstdRealInfinitesimal 1)
    {Θ : NonstdSchwartz 1} (hI₂_pos : 0 < nonstdSchwartzSqIntegral Θ)
    (hI₂_fin : nonstdSchwartzSqIntegral Θ ∈ nonstdRealFinite 1)
    (hI₂_not_inf : nonstdSchwartzSqIntegral Θ ∉ nonstdRealInfinitesimal 1)
    (hρv_fin : ρ * v ∈ nonstdRealFinite 1)
    (hρv_not_inf : ρ * v ∉ nonstdRealInfinitesimal 1) :
    hopfAmplitude ρ 0 v Θ ∈ nonstdRealFinite 1 ∧
      hopfAmplitude ρ 0 v Θ ∉ nonstdRealInfinitesimal 1 ∧
      hopfAmplitude ρ 0 v Θ ∈ rhoModerateReal ρ := by
  have hA_eq : hopfAmplitude ρ 0 v Θ = 2 * (ρ * v) * (nonstdSchwartzSqIntegral Θ)⁻¹ := by
    rw [hopfAmplitude_def, sub_zero, div_eq_mul_inv]; ring
  have hA_fin : hopfAmplitude ρ 0 v Θ ∈ nonstdRealFinite 1 := by
    rw [hA_eq]
    exact mul_mem_nonstdRealFinite (mul_mem_nonstdRealFinite ⟨3, by norm_num⟩ hρv_fin)
      (inv_mem_nonstdRealFinite_of_notMem hI₂_not_inf)
  refine ⟨hA_fin, fun hA_inf ↦ ?_, nonstdRealFinite_subset_rhoModerateReal hρ0 hρ hA_fin⟩
  have hmul := mul_mem_nonstdRealInfinitesimal_of_nonstdRealFinite hI₂_fin hA_inf
  rw [show nonstdSchwartzSqIntegral Θ * hopfAmplitude ρ 0 v Θ = 2 * (ρ * v) by
    rw [hA_eq]; field_simp [hI₂_pos.ne']] at hmul
  have hhalf : (2 : NonstdReal 1)⁻¹ ∈ nonstdRealFinite 1 := ⟨1, by norm_num⟩
  exact hρv_not_inf (by simpa [← mul_assoc] using
    mul_mem_nonstdRealInfinitesimal_of_nonstdRealFinite hhalf hmul)

/-! ### 3. Realized Soliton Parameter Regimes (`main.tex:2308-2319`) -/

/-- Zero-background integral conservation equality ($\overset{\rho}{=}$ and $\approx$) for the
delta-like soliton wave on $[a, b]$ at time $t$. -/
def hopfWaveZeroBgConserved (ρ v : NonstdReal 1) (t : ℝ) (Θ : NonstdSchwartz 1) (a b : ℝ) :
    Prop :=
  nonstdRhoEqComplex ρ (nonstdHopfWaveIntegralDerivT ρ 0 v (ofReal (d := 1) t) Θ a b)
    (nonstdHopfWaveFluxDiff ρ 0 v (ofReal (d := 1) t) Θ a b) ∧
  nonstdWeakEqComplex (nonstdHopfWaveIntegralDerivT ρ 0 v (ofReal (d := 1) t) Θ a b)
    (nonstdHopfWaveFluxDiff ρ 0 v (ofReal (d := 1) t) Θ a b)

theorem hopfWaveZeroBgConserved_def (ρ v : NonstdReal 1) (t : ℝ) (Θ : NonstdSchwartz 1)
    (a b : ℝ) :
    hopfWaveZeroBgConserved ρ v t Θ a b =
      (nonstdRhoEqComplex ρ (nonstdHopfWaveIntegralDerivT ρ 0 v (ofReal (d := 1) t) Θ a b)
        (nonstdHopfWaveFluxDiff ρ 0 v (ofReal (d := 1) t) Θ a b) ∧
      nonstdWeakEqComplex (nonstdHopfWaveIntegralDerivT ρ 0 v (ofReal (d := 1) t) Θ a b)
        (nonstdHopfWaveFluxDiff ρ 0 v (ofReal (d := 1) t) Θ a b)) := by
  unfold hopfWaveZeroBgConserved; rfl

@[simp]
theorem hopfWaveZeroBgConserved_iff (ρ v : NonstdReal 1) (t : ℝ) (Θ : NonstdSchwartz 1)
    (a b : ℝ) :
    hopfWaveZeroBgConserved ρ v t Θ a b ↔
      nonstdRhoEqComplex ρ (nonstdHopfWaveIntegralDerivT ρ 0 v (ofReal (d := 1) t) Θ a b)
        (nonstdHopfWaveFluxDiff ρ 0 v (ofReal (d := 1) t) Θ a b) ∧
      nonstdWeakEqComplex (nonstdHopfWaveIntegralDerivT ρ 0 v (ofReal (d := 1) t) Θ a b)
        (nonstdHopfWaveFluxDiff ρ 0 v (ofReal (d := 1) t) Θ a b) := by
  rw [hopfWaveZeroBgConserved_def]

/-- **Small-Signal Regime with Finite Standard Velocity** (`main.tex:2309-2312`): for $u_0 = 0$,
standard $v = v_0 \in \mathbb{R}$, and
$\Theta \in \bigcap_{m=0}^\infty \overline{S}_m^{\mathrm{cpt}}$,
the amplitude is infinitesimal and $\rho$-moderate, and $u$ satisfies both the weak Hopf PDE
$\overset{\rho}{\simeq}$ and the conservation law. -/
theorem small_signal_regime_finite_velocity {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) {Θ : NonstdSchwartz 1}
    (hΘ : Θ ∈ ⋂ m : ℕ, hopfCompactInternalMomentSet ρ m) (v₀ : ℝ) :
    let v := ofReal (d := 1) v₀
    v ∈ nonstdRealFinite 1 ∧ v ∈ rhoModerateReal ρ ∧
      hopfAmplitude ρ 0 v Θ ∈ nonstdRealInfinitesimal 1 ∩ rhoModerateReal ρ ∧
      (∀ t : ℝ, nonstdDistRhoEqSmooth ρ (hopfResidual ρ 0 v (ofReal (d := 1) t) Θ) 0 ∧
        nonstdDistWeakEqSmooth (hopfResidual ρ 0 v (ofReal (d := 1) t) Θ) 0) ∧
      (∀ a b t : ℝ,
        let I := nonstdHopfWaveIntegralDerivT ρ 0 v (ofReal (d := 1) t) Θ a b
        let F := nonstdHopfWaveFluxDiff ρ 0 v (ofReal (d := 1) t) Θ a b
        nonstdRhoEqComplex ρ I F ∧ nonstdWeakEqComplex I F) := by
  intro v; have hΘ0 := Set.mem_iInter.mp hΘ 0
  obtain ⟨hI₂_pos, _, hI₂_not_inf⟩ := sqIntegral_bounds_of_mem_compact hΘ0
  have hv_fin : v ∈ nonstdRealFinite 1 := ofReal_mem_nonstdRealFinite v₀
  have hv_mod := nonstdRealFinite_subset_rhoModerateReal hρ0 hρ hv_fin
  have hA := hopfAmplitude_mem_infinitesimal_of_finite_velocity hρ0 hρ hI₂_pos hI₂_not_inf hv_fin
  refine ⟨hv_fin, hv_mod, hA, fun t ↦ hopfWave_satisfies_weak_hopf_eq hρ0 hρ
      (mem_rhoModerateReal_iff.mpr ⟨0, by simp⟩) hv_mod
      (mem_hopfInternal_iInter_of_mem_compact_iInter hΘ) hA.2 t, fun a b t ↦ ?_⟩
  exact (hopfWave_conservation_law_standard_velocity (u₀ := 0) hρ0 hρ hΘ0 v₀ a b t).2.2

/-- Non-vacuous existential witness for the finite-velocity small-signal regime (`v = 1`). -/
theorem exists_small_signal_finite_velocity_witness {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) :
    ∃ (Θ : NonstdSchwartz 1) (v : NonstdReal 1),
      Θ ∈ (⋂ m : ℕ, hopfCompactInternalMomentSet ρ m) ∧
      v ≠ 0 ∧ v ∈ nonstdRealFinite 1 ∧ v ∈ rhoModerateReal ρ ∧
      hopfAmplitude ρ 0 v Θ ≠ 0 ∧
      hopfAmplitude ρ 0 v Θ ∈ nonstdRealInfinitesimal 1 ∩ rhoModerateReal ρ ∧
      (∀ t : ℝ, nonstdDistRhoEqSmooth ρ (hopfResidual ρ 0 v (ofReal (d := 1) t) Θ) 0 ∧
        nonstdDistWeakEqSmooth (hopfResidual ρ 0 v (ofReal (d := 1) t) Θ) 0) ∧
      (∀ a b t : ℝ, hopfWaveZeroBgConserved ρ v t Θ a b) := by
  obtain ⟨Θ, hΘ⟩ := exists_hopfSolitonProfile hρ0 hρ
  obtain ⟨hI₂_pos, _, _⟩ := sqIntegral_bounds_of_mem_compact (Set.mem_iInter.mp hΘ 0)
  have hreg := small_signal_regime_finite_velocity hρ0 hρ hΘ 1
  exact ⟨Θ, ofReal (d := 1) 1, hΘ, by rw [map_one]; exact one_ne_zero, hreg.1, hreg.2.1,
    by rw [hopfAmplitude_def, map_one, sub_zero, mul_one]; positivity, hreg.2.2.1, hreg.2.2.2.1,
    fun a b t ↦ (hopfWaveZeroBgConserved_iff ..).mpr (hreg.2.2.2.2 a b t)⟩

/-- **Small-Signal Regime with Infinitely Large Velocity** (`main.tex:2309-2312`): with
$u_0 = 0$ and $v = \rho^{-1/2}$, the velocity is infinitely large and $\rho$-moderate, the
amplitude is infinitesimal and $\rho$-moderate, and $u$ satisfies both the weak Hopf PDE and the
conservation law for $t > 0$. -/
theorem small_signal_regime_infinite_velocity {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) {Θ : NonstdSchwartz 1}
    (hΘ : Θ ∈ ⋂ m : ℕ, hopfCompactInternalMomentSet ρ m) :
    let v := (nonstdSqrt ρ)⁻¹
    v ∈ nonstdRealInfinitelyLarge 1 ∧ v ∈ rhoModerateReal ρ ∧
      hopfAmplitude ρ 0 v Θ ∈ nonstdRealInfinitesimal 1 ∩ rhoModerateReal ρ ∧
      (∀ t : ℝ, nonstdDistRhoEqSmooth ρ (hopfResidual ρ 0 v (ofReal (d := 1) t) Θ) 0 ∧
        nonstdDistWeakEqSmooth (hopfResidual ρ 0 v (ofReal (d := 1) t) Θ) 0) ∧
      (∀ a b t : ℝ, 0 < t →
        let I := nonstdHopfWaveIntegralDerivT ρ 0 v (ofReal (d := 1) t) Θ a b
        let F := nonstdHopfWaveFluxDiff ρ 0 v (ofReal (d := 1) t) Θ a b
        nonstdRhoEqComplex ρ I F ∧ nonstdWeakEqComplex I F) := by
  intro v; have hΘ0 := Set.mem_iInter.mp hΘ 0
  obtain ⟨hI₂_pos, _, hI₂_not_inf⟩ := sqIntegral_bounds_of_mem_compact hΘ0
  have hsqrt_sq : nonstdSqrt ρ ^ 2 = ρ := sq_nonstdSqrt hρ0.le
  have hsqrt_pos := nonstdSqrt_pos hρ0
  have hsqrt_inf : nonstdSqrt ρ ∈ nonstdRealInfinitesimal 1 := fun n hn ↦ by
    have hρ_lt : ρ < ((n : NonstdReal 1)⁻¹) ^ 2 := by
      simpa [abs_of_pos hρ0, inv_pow] using hρ (n ^ 2) (Nat.pow_pos hn)
    rw [abs_of_nonneg hsqrt_pos.le]
    nlinarith [inv_nonneg.mpr (Nat.cast_nonneg n : (0 : NonstdReal 1) ≤ n), hsqrt_sq]
  have hv_large := mem_nonstdRealInfinitelyLarge_of_pos_inv hsqrt_pos hsqrt_inf
  have hv_mod : v ∈ rhoModerateReal ρ := mem_rhoModerateReal_iff.mpr ⟨1, by
    rw [pow_one, abs_of_pos (inv_pos.mpr hsqrt_pos)]
    exact inv_anti₀ hρ0 (by nlinarith [hsqrt_pos, hsqrt_sq,
      (show nonstdSqrt ρ < 1 from by
        simpa [abs_of_pos hsqrt_pos] using hsqrt_inf 1 zero_lt_one)])⟩
  have hρv_eq : ρ * v = nonstdSqrt ρ := by
    dsimp [v]; nth_rw 1 [← hsqrt_sq]; rw [sq, mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
  have hA := hopfAmplitude_mem_infinitesimal_of_rho_mul_mem_infinitesimal
    hρ0 hρ hI₂_pos hI₂_not_inf (by rwa [hρv_eq])
  refine ⟨hv_large, hv_mod, hA, fun t ↦ hopfWave_satisfies_weak_hopf_eq hρ0 hρ
      (mem_rhoModerateReal_iff.mpr ⟨0, by simp⟩) hv_mod
      (mem_hopfInternal_iInter_of_mem_compact_iInter hΘ) hA.2 t, fun a b t ht ↦ ?_⟩
  exact (hopfWave_conservation_law_infinitelyLarge_velocity
    (u₀ := 0) hρ0 hρ hv_large hΘ0 a b t ht).2.2

/-- Non-vacuous existential witness for the infinitely-large-velocity small-signal regime. -/
theorem exists_small_signal_infinite_velocity_witness {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) :
    ∃ (Θ : NonstdSchwartz 1) (v : NonstdReal 1),
      Θ ∈ (⋂ m : ℕ, hopfCompactInternalMomentSet ρ m) ∧
      0 < v ∧ v ∈ nonstdRealInfinitelyLarge 1 ∧ v ∈ rhoModerateReal ρ ∧
      hopfAmplitude ρ 0 v Θ ≠ 0 ∧
      hopfAmplitude ρ 0 v Θ ∈ nonstdRealInfinitesimal 1 ∩ rhoModerateReal ρ ∧
      (∀ t : ℝ, nonstdDistRhoEqSmooth ρ (hopfResidual ρ 0 v (ofReal (d := 1) t) Θ) 0 ∧
        nonstdDistWeakEqSmooth (hopfResidual ρ 0 v (ofReal (d := 1) t) Θ) 0) ∧
      (∀ a b t : ℝ, 0 < t → hopfWaveZeroBgConserved ρ v t Θ a b) := by
  obtain ⟨Θ, hΘ⟩ := exists_hopfSolitonProfile hρ0 hρ
  obtain ⟨hI₂_pos, _, _⟩ := sqIntegral_bounds_of_mem_compact (Set.mem_iInter.mp hΘ 0)
  have hv_pos : 0 < (nonstdSqrt ρ)⁻¹ := inv_pos.mpr (nonstdSqrt_pos hρ0)
  have hreg := small_signal_regime_infinite_velocity hρ0 hρ hΘ
  exact ⟨Θ, (nonstdSqrt ρ)⁻¹, hΘ, hv_pos, hreg.1, hreg.2.1,
    by rw [hopfAmplitude_def, sub_zero]; positivity, hreg.2.2.1, hreg.2.2.2.1,
    fun a b t ht ↦ (hopfWaveZeroBgConserved_iff ..).mpr (hreg.2.2.2.2 a b t ht)⟩

/-- **Explosion Regime** (`main.tex:2314-2318`): with $u_0 = 0$ and $v = \rho^{-1}$, the velocity
is infinitely large and $\rho$-moderate, the amplitude satisfies $1 \le A \le 4$ (hence finite,
non-infinitesimal, and $\rho$-moderate), and $u$ satisfies both the weak Hopf PDE and the
conservation law for $t > 0$. -/
theorem explosion_regime {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) {Θ : NonstdSchwartz 1}
    (hΘ : Θ ∈ ⋂ m : ℕ, hopfCompactInternalMomentSet ρ m) :
    let v := ρ⁻¹
    v ∈ nonstdRealInfinitelyLarge 1 ∧ v ∈ rhoModerateReal ρ ∧
      (1 : NonstdReal 1) ≤ hopfAmplitude ρ 0 v Θ ∧ hopfAmplitude ρ 0 v Θ ≤ 4 ∧
      hopfAmplitude ρ 0 v Θ ∈ nonstdRealFinite 1 ∧
      hopfAmplitude ρ 0 v Θ ∉ nonstdRealInfinitesimal 1 ∧
      hopfAmplitude ρ 0 v Θ ∈ rhoModerateReal ρ ∧
      (∀ t : ℝ, nonstdDistRhoEqSmooth ρ (hopfResidual ρ 0 v (ofReal (d := 1) t) Θ) 0 ∧
        nonstdDistWeakEqSmooth (hopfResidual ρ 0 v (ofReal (d := 1) t) Θ) 0) ∧
      (∀ a b t : ℝ, 0 < t →
        let I := nonstdHopfWaveIntegralDerivT ρ 0 v (ofReal (d := 1) t) Θ a b
        let F := nonstdHopfWaveFluxDiff ρ 0 v (ofReal (d := 1) t) Θ a b
        nonstdRhoEqComplex ρ I F ∧ nonstdWeakEqComplex I F) := by
  intro v; have hΘ0 := Set.mem_iInter.mp hΘ 0
  obtain ⟨_, hI₂_lo, hI₂_hi, _⟩ := mem_hopfCompactInternalMomentSet_iff.mp hΘ0
  obtain ⟨hI₂_pos, hI₂_fin, hI₂_not_inf⟩ := sqIntegral_bounds_of_mem_compact hΘ0
  have hv_large := mem_nonstdRealInfinitelyLarge_of_pos_inv hρ0 hρ
  have hv_mod : v ∈ rhoModerateReal ρ :=
    mem_rhoModerateReal_iff.mpr ⟨1, by rw [pow_one, abs_of_pos (inv_pos.mpr hρ0)]⟩
  have hA_eq : hopfAmplitude ρ 0 v Θ = 2 / nonstdSchwartzSqIntegral Θ := by
    dsimp [v]; rw [hopfAmplitude_def, sub_zero, mul_assoc, mul_inv_cancel₀ hρ0.ne', mul_one]
  have hρv_eq : ρ * v = 1 := mul_inv_cancel₀ hρ0.ne'
  obtain ⟨hA_fin, hA_not_inf, hA_mod⟩ :=
    hopfAmplitude_mem_finite_not_infinitesimal_of_scaled_inv (v := v) hρ0 hρ hI₂_pos hI₂_fin
      hI₂_not_inf (by rw [hρv_eq]; exact ⟨2, by norm_num⟩)
      (by rw [hρv_eq]; exact fun h ↦ by have hlt := h 1 zero_lt_one; norm_num at hlt)
  refine ⟨hv_large, hv_mod, by rw [hA_eq, le_div_iff₀ hI₂_pos]; linarith,
    by rw [hA_eq, div_le_iff₀ hI₂_pos]; linarith, hA_fin, hA_not_inf, hA_mod,
    fun t ↦ hopfWave_satisfies_weak_hopf_eq hρ0 hρ (mem_rhoModerateReal_iff.mpr ⟨0, by simp⟩)
      hv_mod (mem_hopfInternal_iInter_of_mem_compact_iInter hΘ) hA_mod t, fun a b t ht ↦ ?_⟩
  exact (hopfWave_conservation_law_infinitelyLarge_velocity
    (u₀ := 0) hρ0 hρ hv_large hΘ0 a b t ht).2.2

/-- Non-vacuous existential witness for the explosion regime. -/
theorem exists_explosion_regime_witness {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) :
    ∃ (Θ : NonstdSchwartz 1) (v : NonstdReal 1),
      Θ ∈ (⋂ m : ℕ, hopfCompactInternalMomentSet ρ m) ∧
      v ∈ nonstdRealInfinitelyLarge 1 ∧ v ∈ rhoModerateReal ρ ∧
      (1 : NonstdReal 1) ≤ hopfAmplitude ρ 0 v Θ ∧ hopfAmplitude ρ 0 v Θ ≤ 4 ∧
      hopfAmplitude ρ 0 v Θ ∈ nonstdRealFinite 1 ∧
      hopfAmplitude ρ 0 v Θ ∉ nonstdRealInfinitesimal 1 ∧
      hopfAmplitude ρ 0 v Θ ∈ rhoModerateReal ρ ∧
      (∀ t : ℝ, nonstdDistRhoEqSmooth ρ (hopfResidual ρ 0 v (ofReal (d := 1) t) Θ) 0 ∧
        nonstdDistWeakEqSmooth (hopfResidual ρ 0 v (ofReal (d := 1) t) Θ) 0) ∧
      (∀ a b t : ℝ, 0 < t → hopfWaveZeroBgConserved ρ v t Θ a b) := by
  obtain ⟨Θ, hΘ⟩ := exists_hopfSolitonProfile hρ0 hρ
  have hreg := explosion_regime hρ0 hρ hΘ
  exact ⟨Θ, ρ⁻¹, hΘ, hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2.1, hreg.2.2.2.2.1,
    hreg.2.2.2.2.2.1, hreg.2.2.2.2.2.2.1, hreg.2.2.2.2.2.2.2.1,
    fun a b t ht ↦ (hopfWaveZeroBgConserved_iff ..).mpr (hreg.2.2.2.2.2.2.2.2 a b t ht)⟩

/-! ### 4. Perturbation-Theory Comparison (`main.tex:2320-2351`) -/

/-- Classical Hopf PDE residual $u_t(x, t) + u(x, t) u_x(x, t)$ for the real wave profile
$u(x, t) = u_0 + \frac{a}{\varepsilon}\theta\bigl(\frac{x - vt}{\varepsilon}\bigr)$ with
Berger–Radyna amplitude $a = \frac{2\varepsilon(v - u_0)}{\int \theta^2}$
(`main.tex:2324-2330`). -/
noncomputable def realWaveResidual (ε u₀ v t : ℝ) (θ : 𝓢(ℝ, ℝ)) (x : ℝ) : ℝ :=
  let a := 2 * ε * (v - u₀) / ∫ y : ℝ, θ y ^ 2
  deriv (fun s : ℝ ↦ realWaveProfile ε u₀ v s a θ x) t +
    realWaveProfile ε u₀ v t a θ x * deriv (realWaveProfile ε u₀ v t a θ) x

theorem realWaveResidual_def (ε u₀ v t : ℝ) (θ : 𝓢(ℝ, ℝ)) (x : ℝ) :
    realWaveResidual ε u₀ v t θ x =
      let a := 2 * ε * (v - u₀) / ∫ y : ℝ, θ y ^ 2
      deriv (fun s : ℝ ↦ realWaveProfile ε u₀ v s a θ x) t +
        realWaveProfile ε u₀ v t a θ x * deriv (realWaveProfile ε u₀ v t a θ) x := by
  unfold realWaveResidual; rfl

/-- Exact pointwise formula for `realWaveResidual` in terms of $\theta'$. -/
theorem realWaveResidual_eq (ε u₀ v t : ℝ) (θ : 𝓢(ℝ, ℝ)) (x : ℝ) :
    let a := 2 * ε * (v - u₀) / ∫ y : ℝ, θ y ^ 2
    realWaveResidual ε u₀ v t θ x =
      (a / ε) * (deriv θ ((x - v * t) / ε) * (-v / ε)) +
        realWaveProfile ε u₀ v t a θ x * ((a / ε) * (deriv θ ((x - v * t) / ε) * ε⁻¹)) := by
  intro a; rw [realWaveResidual_def]
  have hθ : HasDerivAt θ (deriv θ ((x - v * t) / ε)) ((x - v * t) / ε) :=
    ((θ.smooth (⊤ : ℕ∞)).differentiable (by decide)).differentiableAt.hasDerivAt
  have haff_x : HasDerivAt (fun z : ℝ ↦ (z - v * t) / ε) ε⁻¹ x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const (v * t)).mul_const ε⁻¹
  have hx : HasDerivAt (fun z : ℝ ↦ realWaveProfile ε u₀ v t a θ z)
      ((a / ε) * (deriv θ ((x - v * t) / ε) * ε⁻¹)) x := by
    simp_rw [realWaveProfile_apply]
    exact ((hasDerivAt_const x u₀).add ((hθ.comp x haff_x).const_mul (a / ε))).congr_deriv
      (by ring)
  have haff_t : HasDerivAt (fun s : ℝ ↦ (x - v * s) / ε) (-v / ε) t := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul v)).congr_deriv
        (by ring : 0 - v * 1 = -v)).mul_const ε⁻¹
  have ht : HasDerivAt (fun s : ℝ ↦ realWaveProfile ε u₀ v s a θ x)
      ((a / ε) * (deriv θ ((x - v * t) / ε) * (-v / ε))) t := by
    simp_rw [realWaveProfile_apply]
    exact ((hasDerivAt_const t u₀).add ((hθ.comp t haff_t).const_mul (a / ε))).congr_deriv
      (by ring)
  dsimp only; rw [ht.deriv, hx.deriv]

private lemma integrable_real_schwartz_mul_pow (θ : 𝓢(ℝ, ℝ)) (k : ℕ) :
    Integrable (fun y : ℝ ↦ θ y * y ^ k) :=
  (θ.integrable_pow_mul_norm_iteratedFDeriv (μ := volume) k 0).mono'
    (θ.continuous.mul (continuous_pow k)).aestronglyMeasurable (.of_forall fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, norm_iteratedFDeriv_zero, mul_comm, le_rfl])

private lemma integrable_real_schwartz_sq_mul_pow (θ : 𝓢(ℝ, ℝ)) (k : ℕ) :
    Integrable (fun y : ℝ ↦ θ y ^ 2 * y ^ k) :=
  (θ.integrable_norm_pow_mul_norm_sq (μ := volume) k).mono'
    ((θ.continuous.pow 2).mul (continuous_pow k)).aestronglyMeasurable (.of_forall fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm, le_rfl])

private lemma integrable_real_hopfKernel_mul_pow (r u₀ v a : ℝ) (θ : 𝓢(ℝ, ℝ)) (k : ℕ) :
    Integrable (fun y : ℝ ↦ hopfKernel r u₀ v a θ y * y ^ k) := by
  rw [show (fun y : ℝ ↦ hopfKernel r u₀ v a θ y * y ^ k) =
      fun y ↦ ((v - u₀) * a) * (θ y * y ^ k) - (a ^ 2 / (2 * r)) * (θ y ^ 2 * y ^ k) from
    funext fun y ↦ by rw [hopfKernel_apply]; ring]
  exact ((integrable_real_schwartz_mul_pow θ k).const_mul _).sub
    ((integrable_real_schwartz_sq_mul_pow θ k).const_mul _)

private lemma real_integral_hopfKernel_abs_mul_pow (r u₀ v a : ℝ) (θ : 𝓢(ℝ, ℝ)) (k : ℕ) :
    Integrable (fun y : ℝ ↦ |hopfKernel r u₀ v a θ y * y ^ k|) ∧
      (∫ y : ℝ, |hopfKernel r u₀ v a θ y * y ^ k|) ≤
        |(v - u₀) * a| * (∫ y : ℝ, |θ y * y ^ k|) +
          |a ^ 2 / (2 * r)| * (∫ y : ℝ, |θ y ^ 2 * y ^ k|) := by
  have hi1 := ((integrable_real_schwartz_mul_pow θ k).abs).const_mul |(v - u₀) * a|
  have hi2 := ((integrable_real_schwartz_sq_mul_pow θ k).abs).const_mul |a ^ 2 / (2 * r)|
  have hpt : ∀ y : ℝ, |hopfKernel r u₀ v a θ y * y ^ k| ≤
      |(v - u₀) * a| * |θ y * y ^ k| + |a ^ 2 / (2 * r)| * |θ y ^ 2 * y ^ k| := fun y ↦ by
    rw [hopfKernel_apply, sub_mul]
    exact (abs_sub _ _).trans_eq (by simp only [abs_mul, mul_assoc])
  have hik : Integrable (fun y : ℝ ↦ |hopfKernel r u₀ v a θ y * y ^ k|) := (hi1.add hi2).mono'
    (integrable_real_hopfKernel_mul_pow r u₀ v a θ k).norm.aestronglyMeasurable
    (.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hpt y)
  refine ⟨hik, (integral_mono hik (hi1.add hi2) hpt).trans_eq <|
    (integral_add hi1 hi2).trans (by rw [integral_const_mul, integral_const_mul])⟩

private lemma real_hopf_ibp_and_subst {ε u₀ v t : ℝ} (hε : 0 < ε) (θ : 𝓢(ℝ, ℝ))
    {ψ : ℝ → ℂ} (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) :
    let a := 2 * ε * (v - u₀) / ∫ y : ℝ, θ y ^ 2
    (∫ x : ℝ, (realWaveResidual ε u₀ v t θ x : ℂ) * ψ x) =
      ∫ y : ℝ, (hopfKernel ε u₀ v a θ y : ℂ) * deriv ψ (v * t + ε * y) := by
  intro a
  let U : ℝ → ℂ := fun x ↦ (((v - u₀) * (a / ε) * θ ((x - v * t) / ε) -
    (a ^ 2 / (2 * ε ^ 2)) * θ ((x - v * t) / ε) ^ 2 : ℝ) : ℂ)
  let U' : ℝ → ℂ := fun x ↦ (((v - u₀) * (a / ε) * (deriv θ ((x - v * t) / ε) * ε⁻¹) -
    (a ^ 2 / (2 * ε ^ 2)) * (2 * θ ((x - v * t) / ε) *
      (deriv θ ((x - v * t) / ε) * ε⁻¹)) : ℝ) : ℂ)
  have hU_deriv : ∀ x : ℝ, HasDerivAt U (U' x) x := fun x ↦ by
    have haff : HasDerivAt (fun z : ℝ ↦ (z - v * t) / ε) ε⁻¹ x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const (v * t)).mul_const ε⁻¹
    have hθ : HasDerivAt θ (deriv θ ((x - v * t) / ε)) ((x - v * t) / ε) :=
      ((θ.smooth (⊤ : ℕ∞)).differentiable (by decide)).differentiableAt.hasDerivAt
    exact ((((hθ.comp x haff).const_mul ((v - u₀) * (a / ε))).sub
      (((hθ.comp x haff).pow 2).const_mul (a ^ 2 / (2 * ε ^ 2)))).ofReal_comp).congr_deriv
      (by dsimp [U']; push_cast; ring)
  have haff_c : Continuous (fun x : ℝ ↦ (x - v * t) / ε) :=
    (continuous_id.sub continuous_const).div_const ε
  have hdθc : Continuous (fun x : ℝ ↦ deriv θ ((x - v * t) / ε) * ε⁻¹) :=
    (((θ.smooth (⊤ : ℕ∞)).continuous_deriv (by simp)).comp haff_c).mul continuous_const
  have hU'_c : Continuous U' := Complex.continuous_ofReal.comp ((continuous_const.mul hdθc).sub
    (continuous_const.mul ((continuous_const.mul (θ.continuous.comp haff_c)).mul hdθc)))
  have hU_c : Continuous U := continuous_iff_continuousAt.mpr fun x ↦ (hU_deriv x).continuousAt
  have hψ'_c : Continuous (deriv ψ) := hψ_smooth.continuous_deriv (by simp)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := U) (u' := U') (v := ψ) (v' := deriv ψ) (fun x _ ↦ hU_deriv x)
    (fun x _ ↦ ((hψ_smooth.differentiable (by decide)).differentiableAt).hasDerivAt)
    ((hU_c.mul hψ'_c).integrable_of_hasCompactSupport hψ_supp.deriv.mul_left)
    ((hU'_c.mul hψ_smooth.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left)
    ((hU_c.mul hψ_smooth.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left)
  have hlhs : (∫ x : ℝ, (realWaveResidual ε u₀ v t θ x : ℂ) * ψ x) = -∫ x : ℝ, U' x * ψ x := by
    rw [← integral_neg]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [realWaveResidual_eq, realWaveProfile_apply]; dsimp only [U', a]
    generalize (2 * ε * (v - u₀) / ∫ y : ℝ, θ y ^ 2) = c; push_cast; field_simp [hε.ne']; ring
  rw [hlhs, ← hibp, show (∫ x : ℝ, U x * deriv ψ x) =
      ε • ∫ y : ℝ, U (v * t + ε * y) * deriv ψ (v * t + ε * y) by
    rw [← integral_add_right_eq_self (μ := volume) (fun x : ℝ ↦ U x * deriv ψ x) (v * t)]
    simp_rw [add_comm _ (v * t)]
    rw [Measure.integral_comp_mul_left (fun z ↦ U (v * t + z) * deriv ψ (v * t + z)) ε,
      abs_of_pos (inv_pos.mpr hε), smul_smul, mul_inv_cancel₀ hε.ne', one_smul],
    Complex.real_smul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp [U]; rw [hopfKernel_apply,
    show (v * t + ε * y - v * t) / ε = y by field_simp [hε.ne']; ring]
  push_cast; field_simp [hε.ne']

private lemma real_taylorWithinEval_univ_eq_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : ℝ → E) (m : ℕ) (z₀ z : ℝ) :
    taylorWithinEval h m Set.univ z₀ z = ∑ k ∈ Finset.range (m + 1),
      (((Nat.factorial k : ℝ))⁻¹ * (z - z₀) ^ k) • iteratedDeriv k h z₀ := by
  induction m with
  | zero => simp [taylor_within_zero_eval]
  | succ m ih =>
    rw [taylorWithinEval_succ, Finset.sum_range_succ, ih, iteratedDerivWithin_univ,
      Nat.factorial_succ, Nat.cast_mul, mul_comm ((m + 1 : ℕ) : ℝ), mul_inv, Nat.cast_add,
      Nat.cast_one, mul_inv, mul_comm ((m.factorial : ℝ))⁻¹]

private lemma real_taylorWithinEval_uIcc_eq_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : ℝ → E) (hh : ContDiff ℝ ∞ h) (m : ℕ) {z₀ z : ℝ} (hne : z₀ ≠ z) :
    taylorWithinEval h m (Set.uIcc z₀ z) z₀ z = taylorWithinEval h m Set.univ z₀ z := by
  induction m with
  | zero => simp [taylor_within_zero_eval]
  | succ m ih =>
    rw [taylorWithinEval_succ, taylorWithinEval_succ, ih, iteratedDerivWithin_univ,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
        (hh.contDiffAt.of_le (by simp)) Set.left_mem_uIcc]

private lemma real_taylor_rem_norm_le {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (m : ℕ) (B : ℝ)
    (hbound : ∀ x : ℝ, ‖iteratedDeriv (m + 1) (deriv ψ) x‖ ≤ B) (z₀ z : ℝ) :
    ‖deriv ψ z - taylorWithinEval (deriv ψ) m Set.univ z₀ z‖ ≤
      (B / (Nat.factorial m : ℝ)) * |z - z₀| ^ (m + 1) := by
  rcases eq_or_ne z₀ z with rfl | hne
  · simp [taylorWithinEval_self]
  have hd : ContDiff ℝ ∞ (deriv ψ) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp (ContDiff.fderiv_right hψ (by simp))
  rw [← real_taylorWithinEval_uIcc_eq_univ (deriv ψ) hd m hne, taylor_integral_remainder
    (f := deriv ψ) (x := z) (x₀ := z₀) (n := m) ((hd.of_le (by simp)).contDiffOn)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (B / (m.factorial : ℝ)) *
      |z - z₀| ^ m) fun s hs ↦ ?_).trans_eq (by rw [pow_succ]; ring)
  have habs_le : |z - s| ≤ |z - z₀| := by
    rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hs) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact abs_le.mpr ⟨by linarith [abs_nonneg (z - z₀), neg_le_abs (z - z₀)],
        by linarith [abs_nonneg (z - z₀), le_abs_self (z - z₀)]⟩
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      (hd.contDiffAt.of_le (by simp)) (Set.uIoc_subset_uIcc hs)]
  exact (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs_le m)
    (Nat.cast_nonneg _)) (hbound s) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma real_compact_deriv_iteratedDeriv_bound {ψ : ℝ → ℂ} (hψ_s : ContDiff ℝ ∞ ψ)
    (hψ_k : HasCompactSupport ψ) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖iteratedDeriv m (deriv ψ) x‖ ≤ B := by
  have hd_s : ContDiff ℝ ∞ (deriv ψ) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp (ContDiff.fderiv_right hψ_s (by simp))
  have hg_k : HasCompactSupport (iteratedDeriv m (deriv ψ)) :=
    HasCompactSupport.of_support_subset_isCompact hψ_k.deriv.isCompact fun x hx ↦
      by_contra fun hnot ↦ (Function.mem_support.mp hx) <| by
        rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (tsupport_iteratedFDeriv_subset m hm)),
          norm_zero]
  obtain ⟨B₀, hB₀⟩ := hg_k.isCompact.exists_bound_of_continuousOn
    (hd_s.continuous_iteratedDeriv m (by simp)).continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport (iteratedDeriv m (deriv ψ))
  · exact (hB₀ x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _

/-- **Radyna-Type Classical Perturbation Approximation** (`main.tex:2322-2333`): for every
$n \in \mathbb{N}$ there exists $\theta \in S_n$ ($\theta(0) = 0$) such that for any
$u_0, v \in \mathbb{R}$ and test function $\tau \in \mathcal{D}(\mathbb{R})$, there exists
$\varepsilon_0 > 0$ (uniform in $t \in \mathbb{R}$) with
$\left|\int_{\mathbb{R}} [u_t(x, t) + u(x, t) u_x(x, t)]\tau(x)\,dx\right| < \varepsilon^n$
for all $0 < \varepsilon < \varepsilon_0$ and all $t \in \mathbb{R}$, using Berger's amplitude
scaling $A(\varepsilon) = 2\varepsilon(v - u_0) / \int \theta^2$. -/
theorem radyna_perturbation_approximation (n : ℕ) :
    ∃ θ : 𝓢(ℝ, ℝ),
      θ ∈ hopfMomentSet n ∧
      θ 0 = 0 ∧
      ∀ (u₀ v : ℝ) (τ : TestSpace 1),
        ∃ ε₀ > 0, ∀ (t ε : ℝ), 0 < ε → ε < ε₀ →
          ‖∫ x : ℝ, (realWaveResidual ε u₀ v t θ x : ℂ) *
              τ (euclidOneEquivReal.symm x)‖ < ε ^ n := by
  obtain ⟨θ, hθ_mom, hθ0, _, _, _⟩ := exists_mem_hopfMomentSet_zero_at_origin n
  have hI₂_pos : 0 < ∫ y : ℝ, θ y ^ 2 := hopfMomentSet_integral_sq_pos hθ_mom
  refine ⟨θ, hθ_mom, hθ0, fun u₀ v τ ↦ ?_⟩
  let ψ : ℝ → ℂ := fun x ↦ τ (euclidOneEquivReal.symm x)
  have hψ_s : ContDiff ℝ ∞ ψ := τ.contDiff.comp euclidOneEquivReal.symm.contDiff
  have hψ_k : HasCompactSupport ψ :=
    τ.hasCompactSupport.comp_homeomorph euclidOneEquivReal.symm.toHomeomorph
  obtain ⟨B, hB, hbound⟩ := real_compact_deriv_iteratedDeriv_bound hψ_s hψ_k (n + 1)
  obtain ⟨D, hD, hD_all⟩ := real_compact_deriv_iteratedDeriv_bound hψ_s hψ_k 0
  simp only [iteratedDeriv_zero] at hD_all
  let I₂ := ∫ y : ℝ, θ y ^ 2; let C := B / (Nat.factorial n : ℝ)
  let M₁ := ∫ y : ℝ, |θ y * y ^ (n + 1)|; let M₂ := ∫ y : ℝ, |θ y ^ 2 * y ^ (n + 1)|
  let K₁ := 2 * (v - u₀) ^ 2 / I₂; let K₂ := 2 * (v - u₀) ^ 2 / I₂ ^ 2
  let C₀ := C * (K₁ * M₁ + K₂ * M₂)
  have ⟨hM₁, hM₂, hC, hK₁, hK₂, hC₀⟩ : 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ C ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ C₀ :=
    ⟨integral_nonneg fun _ ↦ abs_nonneg _, integral_nonneg fun _ ↦ abs_nonneg _,
      by positivity, by positivity, by positivity, by positivity⟩
  refine ⟨min (1 / 2) (1 / (C₀ + 1)), lt_min (by norm_num) (div_pos one_pos (by linarith)),
    fun t ε hε hε_lt ↦ ?_⟩
  set a : ℝ := 2 * ε * (v - u₀) / I₂
  let K : ℝ → ℝ := hopfKernel ε u₀ v a θ
  let P : ℝ → ℂ := fun y ↦ taylorWithinEval (deriv ψ) n Set.univ (v * t) (v * t + ε * y)
  let c : ℕ → ℂ := fun k ↦
    (((Nat.factorial k : ℝ))⁻¹ * ε ^ k : ℝ) • iteratedDeriv k (deriv ψ) (v * t)
  have hibp := real_hopf_ibp_and_subst hε θ hψ_s hψ_k (u₀ := u₀) (v := v) (t := t)
  have hvan : ∀ k ≤ n, (∫ y : ℝ, K y * y ^ k) = 0 := fun k hk ↦ by
    have ha_id : a ^ 2 / (2 * ε) = (v - u₀) * a / I₂ := by
      dsimp [a, I₂]; field_simp [hε.ne', hI₂_pos.ne']
    rw [show (fun y : ℝ ↦ K y * y ^ k) = fun y ↦ ((v - u₀) * a) * (θ y * y ^ k) -
        (a ^ 2 / (2 * ε)) * (θ y ^ 2 * y ^ k) from
          funext fun y ↦ by dsimp [K]; rw [hopfKernel_apply]; ring,
      integral_sub ((integrable_real_schwartz_mul_pow θ k).const_mul _)
        ((integrable_real_schwartz_sq_mul_pow θ k).const_mul _),
      integral_const_mul, integral_const_mul, hθ_mom.2 k hk, ha_id]; ring
  have hpoly_exp : (fun y : ℝ ↦ (K y : ℂ) * P y) =
      fun y ↦ ∑ k ∈ Finset.range (n + 1), c k * ((K y * y ^ k : ℝ) : ℂ) := funext fun y ↦ by
    dsimp [P, c]; rw [real_taylorWithinEval_univ_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [add_sub_cancel_left, mul_pow, Complex.real_smul]; push_cast; ring
  have hpoly_term : ∀ k ∈ Finset.range (n + 1),
      Integrable (fun y : ℝ ↦ c k * ((K y * y ^ k : ℝ) : ℂ)) :=
    fun k _ ↦ ((integrable_real_hopfKernel_mul_pow ε u₀ v a θ k).ofReal).const_mul _
  have hpoly_int := hpoly_exp ▸ integrable_finsetSum _ hpoly_term
  have hpoly_zero : (∫ y : ℝ, (K y : ℂ) * P y) = 0 := by
    rw [hpoly_exp, integral_finsetSum _ hpoly_term]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [integral_const_mul, integral_complex_ofReal,
        hvan k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Complex.ofReal_zero, mul_zero]
  have h1_int : Integrable (fun y : ℝ ↦ (K y : ℂ) * deriv ψ (v * t + ε * y)) := by
    have hk_cont : Continuous (fun y : ℝ ↦ (K y : ℂ)) := Complex.continuous_ofReal.comp <| by
      rw [show K = fun y ↦ (v - u₀) * a * θ y - a ^ 2 / (2 * ε) * θ y ^ 2 from
        funext fun y ↦ hopfKernel_apply ..]
      exact (continuous_const.mul θ.continuous).sub (continuous_const.mul (θ.continuous.pow 2))
    have hd_cont : Continuous (deriv ψ) := hψ_s.continuous_deriv (by simp)
    refine ((integrable_real_hopfKernel_mul_pow ε u₀ v a θ 0).norm.mul_const D).mono'
      ((hk_cont.mul (hd_cont.comp
        (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (hD_all _) (abs_nonneg _)
  have hsub_eq : (∫ x : ℝ, (realWaveResidual ε u₀ v t θ x : ℂ) * ψ x) =
      ∫ y : ℝ, (K y : ℂ) * (deriv ψ (v * t + ε * y) - P y) := by
    rw [hibp]
    exact ((integral_sub h1_int hpoly_int).trans (by rw [hpoly_zero, sub_zero])).symm.trans
      (integral_congr_ae (.of_forall fun y ↦ (mul_sub ..).symm))
  obtain ⟨hi_kern, hk_bound⟩ := real_integral_hopfKernel_abs_mul_pow ε u₀ v a θ (n + 1)
  have hpt_rem : ∀ y : ℝ, ‖(K y : ℂ) * (deriv ψ (v * t + ε * y) - P y)‖ ≤
      (ε ^ (n + 1) * C) * |K y * y ^ (n + 1)| := fun y ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have htay := real_taylor_rem_norm_le hψ_s n B hbound (v * t) (v * t + ε * y)
    rw [add_sub_cancel_left, abs_mul, mul_pow, abs_of_pos hε] at htay
    exact (mul_le_mul_of_nonneg_left htay (abs_nonneg _)).trans_eq
      (by rw [abs_mul, abs_pow]; ring)
  have hi_norm : Integrable (fun y : ℝ ↦ ‖(K y : ℂ) * (deriv ψ (v * t + ε * y) - P y)‖) := by
    simpa [mul_sub] using (h1_int.sub hpoly_int).norm
  have ha1 : |(v - u₀) * a| = ε * K₁ := by
    rw [show (v - u₀) * a = ε * K₁ by dsimp [a, K₁]; ring, abs_of_nonneg (by positivity)]
  have ha2 : |a ^ 2 / (2 * ε)| = ε * K₂ := by
    rw [show a ^ 2 / (2 * ε) = ε * K₂ by dsimp [a, K₂]; field_simp [hε.ne', hI₂_pos.ne'],
      abs_of_nonneg (by positivity)]
  have hε1 : ε < 1 := hε_lt.trans_le ((min_le_left _ _).trans (by norm_num))
  have hmul : ε * (C₀ + 1) < 1 :=
    (lt_div_iff₀ (by linarith)).mp (hε_lt.trans_le (min_le_right _ _))
  calc ‖∫ x : ℝ, (realWaveResidual ε u₀ v t θ x : ℂ) * τ (euclidOneEquivReal.symm x)‖
      = ‖∫ y : ℝ, (K y : ℂ) * (deriv ψ (v * t + ε * y) - P y)‖ := congrArg norm hsub_eq
    _ ≤ ∫ y : ℝ, ‖(K y : ℂ) * (deriv ψ (v * t + ε * y) - P y)‖ := norm_integral_le_integral_norm _
    _ ≤ (ε ^ (n + 1) * C) * ∫ y : ℝ, |K y * y ^ (n + 1)| :=
        (integral_mono hi_norm (hi_kern.const_mul _) hpt_rem).trans_eq (integral_const_mul _ _)
    _ ≤ (ε ^ (n + 1) * C) * (|(v - u₀) * a| * M₁ + |a ^ 2 / (2 * ε)| * M₂) :=
        mul_le_mul_of_nonneg_left hk_bound (mul_nonneg (pow_nonneg hε.le _) hC)
    _ = ε ^ n * (ε * (ε * C₀)) := by rw [ha1, ha2]; dsimp [C₀]; rw [pow_add, pow_one]; ring
    _ < ε ^ n := (mul_lt_mul_of_pos_left (by nlinarith) (pow_pos hε n)).trans_eq (mul_one _)

/-- Zero-background specialization ($u_0 = 0$) of `radyna_perturbation_approximation` matching
the exact form $u(x, t) = \frac{A}{\varepsilon}\Theta_n\bigl(\frac{x - vt}{\varepsilon}\bigr)$
stated in `main.tex:2323-2333`. -/
theorem radyna_perturbation_approximation_zero_bg (n : ℕ) :
    ∃ θ : 𝓢(ℝ, ℝ),
      θ ∈ hopfMomentSet n ∧
      θ 0 = 0 ∧
      ∀ (v : ℝ) (τ : TestSpace 1),
        ∃ ε₀ > 0, ∀ (t ε : ℝ), 0 < ε → ε < ε₀ →
          ‖∫ x : ℝ, (realWaveResidual ε 0 v t θ x : ℂ) *
              τ (euclidOneEquivReal.symm x)‖ < ε ^ n :=
  let ⟨θ, hθ_mom, hθ0, hrest⟩ := radyna_perturbation_approximation n
  ⟨θ, hθ_mom, hθ0, fun v τ ↦ hrest 0 v τ⟩

/-- **Uniform Non-Standard Hopf Approximation** (`Remark`, item `(b)`, `main.tex:2339-2350`):
there exists a single non-standard profile
$\Theta \in \bigcap_{m=0}^\infty \overline{S}_m^{\mathrm{cpt}}$ in ${}^*\mathcal{S}(\mathbb{R})$
independent of $u_0, v, \tau, t, n$ such that the wave residual pairing is bounded by $\rho^n$
for **all** $n \in \mathbb{N}$ simultaneously. -/
theorem nonstd_uniform_hopf_approximation {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) :
    ∃ Θ : NonstdSchwartz 1,
      Θ ∈ (⋂ m : ℕ, hopfCompactInternalMomentSet ρ m) ∧
      ∀ (u₀ v : NonstdReal 1), u₀ ∈ rhoModerateReal ρ → v ∈ rhoModerateReal ρ →
        ∀ (τ : TestSpace 1) (t : ℝ) (n : ℕ),
          nonstdAbs (nonstdIntegralTop
            (hopfResidual ρ u₀ v (ofReal (d := 1) t) Θ *
              ofSmoothMap (TestSpace.toSmoothMap τ))) < ρ ^ n ∧
          nonstdDistRhoEqSmooth ρ (hopfResidual ρ u₀ v (ofReal (d := 1) t) Θ) 0 := by
  obtain ⟨Θ, hΘ⟩ := exists_hopfSolitonProfile hρ0 hρ
  refine ⟨Θ, hΘ, fun u₀ v hu₀ hv τ t n ↦ ?_⟩
  have hA := hopfAmplitude_mem_rhoModerateReal_of_mem_hopfCompact hρ0 hρ hu₀ hv
    (Set.mem_iInter.mp hΘ 0)
  have hΘ_int := mem_hopfInternal_iInter_of_mem_compact_iInter hΘ
  exact ⟨hopfWave_residual_pairing_abs_lt_pow hρ0 hρ hu₀ hv hΘ_int hA τ t n,
    (hopfWave_satisfies_weak_hopf_eq hρ0 hρ hu₀ hv hΘ_int hA t).1⟩

end Papers.arxiv_0809_4322
