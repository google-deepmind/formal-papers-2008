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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_0809_4322.HopfDeltaSolution
public import Papers.arxiv_0809_4322.HopfMomentExistence
public import Papers.arxiv_0809_4322.InternalSetsAndSaturation
public import Papers.arxiv_0809_4322.NonstandardNumbers
public import Papers.arxiv_0809_4322.NonstandardSmooth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_0809_4322.HopfWeakSolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Integral Conservation Law and Non-Standard Velocity Analysis

Formalization of Section 14's integral conservation law (`main.tex:2248-2299`,
`arXiv:0809.4322v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

## Main declarations

* `realWaveProfile_intervalIntegral_eq`, `realWaveProfile_intervalIntegral_hasDerivAt`,
  `nonstdHopfWaveIntervalIntegral`, `nonstdHopfWaveIntegralDerivT`,
  `nonstdHopfWaveIntegralDerivT_eq`, `nonstdHopfWaveFluxDiff`, `nonstdHopfWaveFluxDiff_eq`:
  spatial interval integral, genuine time derivative $\frac{d}{dt}\int_a^b u(x,t)\,dx$, and
  boundary flux difference $\frac{1}{2}[u^2(a,t) - u^2(b,t)]$.
* `hopfCompactInternalMomentSet`, `isInternalSet_hopfCompactInternalMomentSet`,
  `hopfCompactInternalMomentSet_nonempty`, `exists_hopfSolitonProfile`: compactly supported
  internal moment sets $\overline{S}_m^{\mathrm{cpt}} \subseteq \overline{S}_m$ and saturation
  existence of $\Theta \in \bigcap_{m=0}^\infty \overline{S}_m^{\mathrm{cpt}}$.
* `hopfWave_conservation_law_of_separated`, `hopfWave_conservation_law_standard_velocity`,
  `hopfWave_conservation_law_infinitelyLarge_velocity`: sharp conservation laws under endpoint
  separation, standard velocities, and infinitely large velocities ($t > 0$).
* `exists_nonstandard_velocity_violating_hopfConservation` and
  `erratum_hopfConservation_nonstandard_velocity`: counterexamples with finite non-standard
  velocity $v = 1 - y_0 \rho$ violating $\overset{\rho}{=}$ conservation at $(1, 2, 1)$ while
  satisfying the weak Hopf PDE $\overset{\rho}{\simeq}$.

## Formalization notes

* `main.tex:2248-2299` (`arXiv:0809.4322v2`) states vanishing of both sides for all
  $a, b \in \mathbb{R}$, $t > 0$ assuming only $\Theta \in {}^*\mathcal{S}$ and $\Theta(0) = 0$.
  For finite non-standard $v = 1 - y_0\rho$ ($|y_0| \le |\ln \rho|$), $(a - vt)/\rho = y_0$ can
  lie inside $\mathrm{supp}(\Theta)$ so the two sides differ by $\ge 15/(512|\ln \rho|) > \rho$.
  Endpoint separation (covering standard $v \in \mathbb{R}$ and large $v$) restores conservation.
-/

public section

namespace Papers.arxiv_0809_4322

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff SchwartzMap Topology

/-! ### 1. Real-Variable Wave Integral and Time Derivative -/

/-- Exact spatial interval integral of `realWaveProfile r u₀ v s c θ` (`main.tex:2258-2265`). -/
theorem realWaveProfile_intervalIntegral_eq {r : ℝ} (hr : r ≠ 0) (u₀ v s c : ℝ)
    (θ : 𝓢(ℝ, ℝ)) (a b : ℝ) :
    ∫ x in a..b, realWaveProfile r u₀ v s c θ x =
      u₀ * (b - a) + c * ∫ y in ((a - v * s) / r)..((b - v * s) / r), θ y := by
  have hfun : (fun x : ℝ ↦ realWaveProfile r u₀ v s c θ x) =
      fun x ↦ u₀ + (c / r) * θ ((x - v * s) / r) := funext fun x ↦ realWaveProfile_apply ..
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (c / r) * θ ((x - v * s) / r)) volume a b :=
    (continuous_const.mul (θ.continuous.comp
      ((continuous_id.sub continuous_const).div_const r))).intervalIntegrable a b
  rw [hfun, intervalIntegral.integral_add intervalIntegrable_const hint2,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun z : ℝ ↦ θ (z / r)) (v * s),
    intervalIntegral.integral_comp_div θ hr, smul_eq_mul, mul_comm (b - a) u₀]
  congr 1; field_simp [hr]

/-- Exact time derivative of $\int_a^b [u_0 + \frac{c}{r}\theta(\frac{x - vs}{r})]\,dx$ at
$s = t$ (`main.tex:2266-2270`). -/
theorem realWaveProfile_intervalIntegral_hasDerivAt {r : ℝ} (hr : r ≠ 0) (u₀ v t c : ℝ)
    (θ : 𝓢(ℝ, ℝ)) (a b : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ x in a..b, realWaveProfile r u₀ v s c θ x)
      ((c * v / r) * (θ ((a - v * t) / r) - θ ((b - v * t) / r))) t := by
  have heq : (fun s : ℝ ↦ ∫ x in a..b, realWaveProfile r u₀ v s c θ x) =
      fun s : ℝ ↦ u₀ * (b - a) + c *
        ((∫ y in (0 : ℝ)..((b - v * s) / r), θ y) -
         (∫ y in (0 : ℝ)..((a - v * s) / r), θ y)) := by
    ext s
    have hsplit : (∫ y in (0 : ℝ)..((b - v * s) / r), θ y) -
        (∫ y in (0 : ℝ)..((a - v * s) / r), θ y) =
        ∫ y in ((a - v * s) / r)..((b - v * s) / r), θ y := by
      rw [sub_eq_add_neg, ← intervalIntegral.integral_symm, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        (θ.continuous.intervalIntegrable _ _) (θ.continuous.intervalIntegrable _ _)
    rw [realWaveProfile_intervalIntegral_eq hr, hsplit]
  rw [heq]
  have hprim (p : ℝ) : HasDerivAt (fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, θ y) (θ p) p :=
    intervalIntegral.integral_hasDerivAt_right (θ.continuous.intervalIntegrable 0 p)
      (θ.continuous.stronglyMeasurableAtFilter _ _) θ.continuous.continuousAt
  have haff (z : ℝ) : HasDerivAt (fun s : ℝ ↦ (z - v * s) / r) (-v / r) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ z - v * s) (-v) t :=
      ((hasDerivAt_const t z).sub ((hasDerivAt_id t).const_mul v)).congr_deriv
        (by ring : 0 - v * 1 = -v)
    simpa [div_eq_mul_inv] using h1.mul_const r⁻¹
  have hc1 := (hprim ((b - v * t) / r)).comp t (haff b)
  have hc2 := (hprim ((a - v * t) / r)).comp t (haff a)
  exact ((hasDerivAt_const t (u₀ * (b - a))).add ((hc1.sub hc2).const_mul c)).congr_deriv
    (by ring)

/-- Non-standard spatial integral $\int_a^b u(x, t)\,dx \in {}^*\mathbb{C}$ of `hopfWave`. -/
noncomputable def nonstdHopfWaveIntervalIntegral (ρ u₀ v t : NonstdReal 1)
    (Θ : NonstdSchwartz 1) (a b : ℝ) : NonstdComplex 1 :=
  Filter.Germ.map₂
    (fun (p : ℝ × ℝ × ℝ × ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) ↦
      let θ := schwartzEuclidComplexToReal g
      let c := 2 * p.1 * (p.2.2.1 - p.2.1) / ∫ y : ℝ, θ y ^ 2
      ((∫ x in a..b, realWaveProfile p.1 p.2.1 p.2.2.1 p.2.2.2 c θ x : ℝ) : ℂ))
    (germMap4 (fun r u w s ↦ (r, u, w, s)) ρ u₀ v t) Θ

theorem nonstdHopfWaveIntervalIntegral_def (ρ u₀ v t : NonstdReal 1)
    (Θ : NonstdSchwartz 1) (a b : ℝ) :
    nonstdHopfWaveIntervalIntegral ρ u₀ v t Θ a b =
      Filter.Germ.map₂
        (fun (p : ℝ × ℝ × ℝ × ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) ↦
          let θ := schwartzEuclidComplexToReal g
          let c := 2 * p.1 * (p.2.2.1 - p.2.1) / ∫ y : ℝ, θ y ^ 2
          ((∫ x in a..b, realWaveProfile p.1 p.2.1 p.2.2.1 p.2.2.2 c θ x : ℝ) : ℂ))
        (germMap4 (fun r u w s ↦ (r, u, w, s)) ρ u₀ v t) Θ := by
  unfold nonstdHopfWaveIntervalIntegral; rfl

@[simp]
theorem nonstdHopfWaveIntervalIntegral_coe (ρ_φ u₀_φ v_φ t_φ : TestSpace 1 → ℝ)
    (Θ_φ : TestSpace 1 → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (a b : ℝ) :
    nonstdHopfWaveIntervalIntegral (ρ_φ : NonstdReal 1) (u₀_φ : NonstdReal 1)
        (v_φ : NonstdReal 1) (t_φ : NonstdReal 1) (Θ_φ : NonstdSchwartz 1) a b =
      ((fun φ ↦
        let θ := schwartzEuclidComplexToReal (Θ_φ φ)
        let c := 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) / ∫ y : ℝ, θ y ^ 2
        ((∫ x in a..b, realWaveProfile (ρ_φ φ) (u₀_φ φ) (v_φ φ) (t_φ φ) c θ x : ℝ) : ℂ) :
        TestSpace 1 → ℂ) : NonstdComplex 1) := by
  unfold nonstdHopfWaveIntervalIntegral; rw [germMap4_coe]; rfl

/-- Lifted time derivative $\frac{d}{dt}\int_a^b u(x, t)\,dx \in {}^*\mathbb{C}$
(`main.tex:2253`). -/
noncomputable def nonstdHopfWaveIntegralDerivT (ρ u₀ v t : NonstdReal 1)
    (Θ : NonstdSchwartz 1) (a b : ℝ) : NonstdComplex 1 :=
  Filter.Germ.map₂
    (fun (p : ℝ × ℝ × ℝ × ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) ↦
      let θ := schwartzEuclidComplexToReal g
      let c := 2 * p.1 * (p.2.2.1 - p.2.1) / ∫ y : ℝ, θ y ^ 2
      ((deriv (fun s : ℝ ↦ ∫ x in a..b, realWaveProfile p.1 p.2.1 p.2.2.1 s c θ x)
        p.2.2.2 : ℝ) : ℂ))
    (germMap4 (fun r u w s ↦ (r, u, w, s)) ρ u₀ v t) Θ

theorem nonstdHopfWaveIntegralDerivT_def (ρ u₀ v t : NonstdReal 1)
    (Θ : NonstdSchwartz 1) (a b : ℝ) :
    nonstdHopfWaveIntegralDerivT ρ u₀ v t Θ a b =
      Filter.Germ.map₂
        (fun (p : ℝ × ℝ × ℝ × ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) ↦
          let θ := schwartzEuclidComplexToReal g
          let c := 2 * p.1 * (p.2.2.1 - p.2.1) / ∫ y : ℝ, θ y ^ 2
          ((deriv (fun s : ℝ ↦ ∫ x in a..b, realWaveProfile p.1 p.2.1 p.2.2.1 s c θ x)
            p.2.2.2 : ℝ) : ℂ))
        (germMap4 (fun r u w s ↦ (r, u, w, s)) ρ u₀ v t) Θ := by
  unfold nonstdHopfWaveIntegralDerivT; rfl

@[simp]
theorem nonstdHopfWaveIntegralDerivT_coe (ρ_φ u₀_φ v_φ t_φ : TestSpace 1 → ℝ)
    (Θ_φ : TestSpace 1 → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (a b : ℝ) :
    nonstdHopfWaveIntegralDerivT (ρ_φ : NonstdReal 1) (u₀_φ : NonstdReal 1)
        (v_φ : NonstdReal 1) (t_φ : NonstdReal 1) (Θ_φ : NonstdSchwartz 1) a b =
      ((fun φ ↦
        let θ := schwartzEuclidComplexToReal (Θ_φ φ)
        let c := 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) / ∫ y : ℝ, θ y ^ 2
        ((deriv (fun s : ℝ ↦ ∫ x in a..b, realWaveProfile (ρ_φ φ) (u₀_φ φ) (v_φ φ) s c θ x)
          (t_φ φ) : ℝ) : ℂ) : TestSpace 1 → ℂ) : NonstdComplex 1) := by
  unfold nonstdHopfWaveIntegralDerivT; rw [germMap4_coe]; rfl

/-- Exact evaluation of `nonstdHopfWaveIntegralDerivT` (`main.tex:2268-2269`). -/
theorem nonstdHopfWaveIntegralDerivT_eq {m : ℕ} {ρ u₀ v t : NonstdReal 1} (hρ0 : 0 < ρ)
    {Θ : NonstdSchwartz 1} (hΘ : Θ ∈ nonstdHopfMomentSet m) (a b : ℝ) :
    nonstdHopfWaveIntegralDerivT ρ u₀ v t Θ a b =
      ofNonstdReal (hopfAmplitude ρ u₀ v Θ * v / ρ) *
        (nonstdSchwartzEval Θ (nonstdPointOfReal ((ofReal (d := 1) a - v * t) / ρ)) -
         nonstdSchwartzEval Θ (nonstdPointOfReal ((ofReal (d := 1) b - v * t) / ρ))) := by
  rw [hopfAmplitude_def]
  induction ρ using Filter.Germ.inductionOn with | h ρ_φ =>
  induction u₀ using Filter.Germ.inductionOn with | h u₀_φ =>
  induction v using Filter.Germ.inductionOn with | h v_φ =>
  induction t using Filter.Germ.inductionOn with | h t_φ =>
  induction Θ using Filter.Germ.inductionOn with | h Θ_φ =>
  rw [Filter.Germ.coe_pos] at hρ0; rw [mem_nonstdHopfMomentSet_coe] at hΘ
  have h2 : (2 : NonstdReal 1) = ((fun _ : TestSpace 1 ↦ (2 : ℝ)) : NonstdReal 1) := rfl
  have ha : ofReal (d := 1) a = ((fun _ : TestSpace 1 ↦ a) : NonstdReal 1) := rfl
  have hb : ofReal (d := 1) b = ((fun _ : TestSpace 1 ↦ b) : NonstdReal 1) := rfl
  rw [nonstdHopfWaveIntegralDerivT_coe, nonstdSchwartzSqIntegral_coe, h2, ha, hb]
  simp only [← Filter.Germ.coe_sub, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_div,
    ofNonstdReal_coe, nonstdPointOfReal_coe, nonstdSchwartzEval_coe]
  rw [Filter.Germ.coe_eq]
  filter_upwards [hρ0, hΘ] with φ hr0 hmomE
  obtain ⟨him, _⟩ := mem_hopfMomentSetEuclid_iff.mp hmomE
  set θ := schwartzEuclidComplexToReal (Θ_φ φ)
  have hsq_eq : (∫ x : EuclideanSpace ℝ (Fin 1), (Θ_φ φ x).re ^ 2) = ∫ y : ℝ, θ y ^ 2 := by
    simpa [θ, schwartzEuclidComplexToReal_apply] using
      integral_euclidOne_eq (fun y : ℝ ↦ (Θ_φ φ (euclidOneEquivReal.symm y)).re ^ 2)
  set c := 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) / ∫ y : ℝ, θ y ^ 2
  have hd := (realWaveProfile_intervalIntegral_hasDerivAt hr0.ne' (u₀_φ φ) (v_φ φ)
    (t_φ φ) c θ a b).deriv
  have hre (z : ℝ) : ((θ ((z - v_φ φ * t_φ φ) / ρ_φ φ) : ℝ) : ℂ) =
      Θ_φ φ (euclidOneEquivReal.symm ((z - v_φ φ * t_φ φ) / ρ_φ φ)) :=
    Complex.ext (by simp [θ, schwartzEuclidComplexToReal_apply]) (by simp [him _])
  rw [hd]; simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
  rw [hsq_eq, ← hre a, ← hre b]; dsimp only [c]; push_cast; ring

/-- Boundary flux difference $\frac{1}{2}[u^2(a, t) - u^2(b, t)] \in {}^*\mathbb{C}$
(`main.tex:2254`). -/
noncomputable def nonstdHopfWaveFluxDiff (ρ u₀ v t : NonstdReal 1) (Θ : NonstdSchwartz 1)
    (a b : ℝ) : NonstdComplex 1 :=
  (1 / 2 : NonstdComplex 1) *
    ((nonstdSmoothEval (hopfWave ρ u₀ v t Θ)
        (nonstdPointTopEquiv.symm (nonstdPointOfReal (ofReal (d := 1) a)))) ^ 2 -
     (nonstdSmoothEval (hopfWave ρ u₀ v t Θ)
        (nonstdPointTopEquiv.symm (nonstdPointOfReal (ofReal (d := 1) b)))) ^ 2)

theorem nonstdHopfWaveFluxDiff_def (ρ u₀ v t : NonstdReal 1) (Θ : NonstdSchwartz 1)
    (a b : ℝ) :
    nonstdHopfWaveFluxDiff ρ u₀ v t Θ a b =
      (1 / 2 : NonstdComplex 1) *
        ((nonstdSmoothEval (hopfWave ρ u₀ v t Θ)
            (nonstdPointTopEquiv.symm (nonstdPointOfReal (ofReal (d := 1) a)))) ^ 2 -
         (nonstdSmoothEval (hopfWave ρ u₀ v t Θ)
            (nonstdPointTopEquiv.symm (nonstdPointOfReal (ofReal (d := 1) b)))) ^ 2) := by
  unfold nonstdHopfWaveFluxDiff; rfl

/-- Exact algebraic expansion of `nonstdHopfWaveFluxDiff` (`main.tex:2288-2292`). -/
theorem nonstdHopfWaveFluxDiff_eq {m : ℕ} (ρ u₀ v t : NonstdReal 1) {Θ : NonstdSchwartz 1}
    (hΘ : Θ ∈ nonstdHopfMomentSet m) (a b : ℝ) :
    nonstdHopfWaveFluxDiff ρ u₀ v t Θ a b =
      ofNonstdReal (u₀ * hopfAmplitude ρ u₀ v Θ / ρ) *
        (nonstdSchwartzEval Θ (nonstdPointOfReal ((ofReal (d := 1) a - v * t) / ρ)) -
         nonstdSchwartzEval Θ (nonstdPointOfReal ((ofReal (d := 1) b - v * t) / ρ))) +
      ofNonstdReal (hopfAmplitude ρ u₀ v Θ ^ 2 / (2 * ρ ^ 2)) *
        (nonstdSchwartzEval Θ (nonstdPointOfReal ((ofReal (d := 1) a - v * t) / ρ)) ^ 2 -
         nonstdSchwartzEval Θ (nonstdPointOfReal ((ofReal (d := 1) b - v * t) / ρ)) ^ 2) := by
  rw [nonstdHopfWaveFluxDiff_def,
    nonstdSmoothEval_hopfWave ρ u₀ v t (ofReal (d := 1) a) hΘ,
    nonstdSmoothEval_hopfWave ρ u₀ v t (ofReal (d := 1) b) hΘ]
  set A := hopfAmplitude ρ u₀ v Θ
  have hc1 : ofNonstdReal (u₀ * A / ρ) = ofNonstdReal u₀ * ofNonstdReal (A / ρ) := by
    rw [mul_div_assoc, map_mul]
  have hc2 : ofNonstdReal (A ^ 2 / (2 * ρ ^ 2)) =
      (1 / 2 : NonstdComplex 1) * (ofNonstdReal (A / ρ)) ^ 2 := by
    have hpow : (A / ρ) ^ 2 / 2 = A ^ 2 / (2 * ρ ^ 2) := by
      rw [div_pow, div_div, mul_comm (ρ ^ 2) 2]
    rw [← hpow, map_div₀, map_pow, map_ofNat]; ring
  rw [hc1, hc2]; ring

/-! ### 2. Compactly Supported Internal Moment Set and Countable Saturation -/

/-- Compactly supported internal moment set $\overline{S}_m^{\mathrm{cpt}} \subseteq
\overline{S}_m$ with $1/2 \le \int f^2 \le 2$ and support in $[-|\ln \rho|, |\ln \rho|]$. -/
noncomputable def hopfCompactInternalMomentSet (ρ : NonstdReal 1) (m : ℕ) :
    Set (NonstdSchwartz 1) :=
  {f : NonstdSchwartz 1 |
    f ∈ hopfInternalMomentSet ρ m ∧
    (1 / 2 : NonstdReal 1) ≤ nonstdSchwartzSqIntegral f ∧
    nonstdSchwartzSqIntegral f ≤ 2 ∧
    ∀ y : NonstdReal 1, |nonstdLog ρ| < |y| →
      nonstdSchwartzEval f (nonstdPointOfReal y) = 0}

theorem hopfCompactInternalMomentSet_def (ρ : NonstdReal 1) (m : ℕ) :
    hopfCompactInternalMomentSet ρ m =
      {f : NonstdSchwartz 1 |
        f ∈ hopfInternalMomentSet ρ m ∧
        (1 / 2 : NonstdReal 1) ≤ nonstdSchwartzSqIntegral f ∧
        nonstdSchwartzSqIntegral f ≤ 2 ∧
        ∀ y : NonstdReal 1, |nonstdLog ρ| < |y| →
          nonstdSchwartzEval f (nonstdPointOfReal y) = 0} := by
  unfold hopfCompactInternalMomentSet; rfl

@[simp]
theorem mem_hopfCompactInternalMomentSet_iff {ρ : NonstdReal 1} {m : ℕ}
    {f : NonstdSchwartz 1} :
    f ∈ hopfCompactInternalMomentSet ρ m ↔
      f ∈ hopfInternalMomentSet ρ m ∧
      (1 / 2 : NonstdReal 1) ≤ nonstdSchwartzSqIntegral f ∧
      nonstdSchwartzSqIntegral f ≤ 2 ∧
      ∀ y : NonstdReal 1, |nonstdLog ρ| < |y| →
        nonstdSchwartzEval f (nonstdPointOfReal y) = 0 := by
  unfold hopfCompactInternalMomentSet; exact Iff.rfl

/-- Descending chain $\overline{S}_0^{\mathrm{cpt}} \supseteq \overline{S}_1^{\mathrm{cpt}}
\supseteq \cdots$. -/
theorem hopfCompactInternalMomentSet_antitone (ρ : NonstdReal 1) :
    Antitone (hopfCompactInternalMomentSet ρ) := fun _ _ hm _ hf ↦ by
  rw [mem_hopfCompactInternalMomentSet_iff] at hf ⊢
  exact ⟨hopfInternalMomentSet_antitone ρ hm hf.1, hf.2⟩

private lemma eventually_outside_log_supp_iff (ρ_φ : TestSpace 1 → ℝ)
    (f_φ : TestSpace 1 → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    (∀ y : NonstdReal 1, |nonstdLog (ρ_φ : NonstdReal 1)| < |y| →
        nonstdSchwartzEval (f_φ : NonstdSchwartz 1) (nonstdPointOfReal y) = 0) ↔
      ∀ᶠ φ in (basicUltrafilter 1 : Filter (TestSpace 1)),
        ∀ y : ℝ, |Real.log (ρ_φ φ)| < |y| → f_φ φ (euclidOneEquivReal.symm y) = 0 := by
  constructor
  · intro hall
    by_contra hnot
    have hne : ∀ᶠ φ in (basicUltrafilter 1 : Filter (TestSpace 1)),
        ∃ y : ℝ, |Real.log (ρ_φ φ)| < |y| ∧ f_φ φ (euclidOneEquivReal.symm y) ≠ 0 :=
      ((basicUltrafilter 1).eventually_not.mpr hnot).mono fun φ hφ ↦ by
        push Not at hφ; exact hφ
    classical
    let y_φ : TestSpace 1 → ℝ := fun φ ↦
      if hφ : ∃ y : ℝ, |Real.log (ρ_φ φ)| < |y| ∧ f_φ φ (euclidOneEquivReal.symm y) ≠ 0
      then Classical.choose hφ else 0
    have hlt : |nonstdLog (ρ_φ : NonstdReal 1)| < |(y_φ : NonstdReal 1)| := by
      rw [nonstdLog_coe, Filter.Germ.abs_def, Filter.Germ.abs_def, Filter.Germ.map_coe,
        Filter.Germ.map_coe, Filter.Germ.coe_lt]
      exact hne.mono fun φ hφ ↦ by simpa [y_φ, hφ] using (Classical.choose_spec hφ).1
    have hval := hall (y_φ : NonstdReal 1) hlt
    rw [nonstdPointOfReal_coe, nonstdSchwartzEval_coe, ← Filter.Germ.coe_zero,
      Filter.Germ.coe_eq] at hval
    have hemp : ∀ᶠ _ : TestSpace 1 in (basicUltrafilter 1 : Filter (TestSpace 1)), False := by
      filter_upwards [hne, hval] with φ hφ h0
      have hy : y_φ φ = Classical.choose hφ := by simp [y_φ, hφ]
      exact (Classical.choose_spec hφ).2 (hy ▸ h0)
    exact hemp.exists.choose_spec
  · intro hev y hy
    induction y using Filter.Germ.inductionOn with | h y_φ =>
    rw [nonstdLog_coe, Filter.Germ.abs_def, Filter.Germ.abs_def, Filter.Germ.map_coe,
      Filter.Germ.map_coe, Filter.Germ.coe_lt] at hy
    rw [nonstdPointOfReal_coe, nonstdSchwartzEval_coe, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    filter_upwards [hev, hy] with φ hφ hlt
    exact hφ (y_φ φ) hlt

/-- Every $\overline{S}_m^{\mathrm{cpt}}$ is an internal subset of
${}^*\mathcal{S}(\mathbb{R})$. -/
theorem isInternalSet_hopfCompactInternalMomentSet (ρ : NonstdReal 1) (m : ℕ) :
    IsInternalSet (hopfCompactInternalMomentSet ρ m) := by
  induction ρ using Filter.Germ.inductionOn with | h ρ_φ =>
  obtain ⟨A, hA⟩ :=
    isInternalSet_iff.mp (isInternalSet_hopfInternalMomentSet (ρ_φ : NonstdReal 1) m)
  let B : Ultrafilter.InternalSet (basicUltrafilter 1) 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    internalSetOfFamily fun φ ↦
      {g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) |
        (1 / 2 : ℝ) ≤ (∫ x : EuclideanSpace ℝ (Fin 1), (g x).re ^ 2) ∧
        (∫ x : EuclideanSpace ℝ (Fin 1), (g x).re ^ 2) ≤ 2 ∧
        ∀ y : ℝ, |Real.log (ρ_φ φ)| < |y| → g (euclidOneEquivReal.symm y) = 0}
  refine isInternalSet_iff.mpr ⟨A ⊓ B, ?_⟩
  ext f
  induction f using Filter.Germ.inductionOn with | h f_φ =>
  rw [mem_hopfCompactInternalMomentSet_iff, mem_internalSetExt_iff,
    Ultrafilter.internalMem_inf_iff, ← mem_internalSetExt_iff, ← hA,
    ← mem_internalSetExt_iff, mem_internalSetExt_coe, and_congr_right_iff]
  intro _
  have h12 :
      ((1 / 2 : NonstdReal 1) ≤ nonstdSchwartzSqIntegral (f_φ : NonstdSchwartz 1)) ↔
        ∀ᶠ φ in (basicUltrafilter 1 : Filter (TestSpace 1)),
          (1 / 2 : ℝ) ≤ ∫ x : EuclideanSpace ℝ (Fin 1), (f_φ φ x).re ^ 2 := by
    rw [nonstdSchwartzSqIntegral_coe]; exact Filter.Germ.coe_le (f := fun _ ↦ (1 / 2 : ℝ))
  have h2 :
      (nonstdSchwartzSqIntegral (f_φ : NonstdSchwartz 1) ≤ 2) ↔
        ∀ᶠ φ in (basicUltrafilter 1 : Filter (TestSpace 1)),
          (∫ x : EuclideanSpace ℝ (Fin 1), (f_φ φ x).re ^ 2) ≤ 2 := by
    rw [nonstdSchwartzSqIntegral_coe]; exact Filter.Germ.coe_le (g := fun _ ↦ (2 : ℝ))
  rw [h12, h2, eventually_outside_log_supp_iff]
  refine ⟨fun ⟨a, b, c⟩ ↦ ?_, fun h ↦
    ⟨h.mono fun _ p ↦ p.1, h.mono fun _ p ↦ p.2.1, h.mono fun _ p ↦ p.2.2⟩⟩
  filter_upwards [a, b, c] with φ h1 h2 h3
  exact ⟨h1, h2, h3⟩

private lemma ofReal_lt_abs_nonstdLog {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) (M : ℝ) :
    ofReal (d := 1) M < |nonstdLog ρ| := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp |M|)
  have hN_pos : 0 < N := by exact_mod_cast (Real.exp_pos |M|).trans hN
  have hρ_lt : ρ < (N : NonstdReal 1)⁻¹ := by simpa [abs_of_pos hρ0] using hρ N hN_pos
  induction ρ using Filter.Germ.inductionOn with | h ρ_φ =>
  rw [ofReal_apply, nonstdLog_coe, Filter.Germ.abs_def, Filter.Germ.map_coe]
  rw [Filter.Germ.coe_pos] at hρ0
  have hN_coe : ((N : NonstdReal 1)⁻¹) = ((fun _ : TestSpace 1 ↦ (N : ℝ)⁻¹) : NonstdReal 1) := rfl
  rw [hN_coe, Filter.Germ.coe_lt] at hρ_lt
  change ((fun _ : TestSpace 1 ↦ M) : NonstdReal 1) <
    ((fun φ ↦ |Real.log (ρ_φ φ)| : TestSpace 1 → ℝ) : NonstdReal 1)
  rw [Filter.Germ.coe_lt]
  filter_upwards [hρ0, hρ_lt] with φ h0φ hltφ
  have hlt_exp : ρ_φ φ < Real.exp (-|M|) := by
    rw [Real.exp_neg]; exact hltφ.trans (inv_strictAnti₀ (Real.exp_pos |M|) hN)
  have hlog_lt := Real.log_lt_log h0φ hlt_exp
  rw [Real.log_exp] at hlog_lt
  exact (le_abs_self M).trans_lt ((by linarith : |M| < -Real.log (ρ_φ φ)).trans_le (neg_le_abs _))

/-- For every positive infinitesimal $\rho$ and every $m \in \mathbb{N}$,
$\overline{S}_m^{\mathrm{cpt}}$ is non-empty. -/
theorem hopfCompactInternalMomentSet_nonempty {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) (m : ℕ) :
    (hopfCompactInternalMomentSet ρ m).Nonempty := by
  obtain ⟨f₀, hfm, hf0, hsq_lo, hsq_hi, hcomp⟩ := exists_mem_hopfMomentSet_zero_at_origin m
  obtain ⟨R, hR⟩ := hcomp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hlog_pos : 0 < |nonstdLog ρ| := zero_lt_one.trans (ofReal_lt_abs_nonstdLog hρ0 hρ 1)
  have hmul_lt (C : ℝ) : (|nonstdLog ρ|)⁻¹ * ofReal (d := 1) C < 1 :=
    (mul_lt_mul_of_pos_left (ofReal_lt_abs_nonstdLog hρ0 hρ C) (inv_pos.mpr hlog_pos)).trans_eq
      (inv_mul_cancel₀ hlog_pos.ne')
  have hsq_eq : nonstdSchwartzSqIntegral (ofSchwartzReal f₀) =
      ofReal (d := 1) (∫ x : ℝ, f₀ x ^ 2) := by
    rw [ofSchwartzReal_apply]
    change nonstdSchwartzSqIntegral
        ((fun _ : TestSpace 1 ↦ schwartzRealToEuclidComplex f₀) : NonstdSchwartz 1) = _
    rw [nonstdSchwartzSqIntegral_coe, ofReal_apply]
    refine Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ ?_
    simpa [schwartzRealToEuclidComplex_apply] using
      integral_euclidOne_eq (fun r : ℝ ↦ ((schwartzRealToEuclidComplex f₀
        (euclidOneEquivReal.symm r)).re) ^ 2)
  have hm1 (n : ℕ) : nonstdAbsMoment n (ofSchwartzReal f₀) =
      ofReal (d := 1) (∫ x : EuclideanSpace ℝ (Fin 1),
        ‖schwartzRealToEuclidComplex f₀ x * ((x 0 : ℂ) ^ n)‖) := by
    rw [ofSchwartzReal_apply]
    change nonstdAbsMoment n
        ((fun _ : TestSpace 1 ↦ schwartzRealToEuclidComplex f₀) : NonstdSchwartz 1) = _
    rw [nonstdAbsMoment_coe, ofReal_apply]; rfl
  have hm2 (n : ℕ) : nonstdAbsSqMoment n (ofSchwartzReal f₀) =
      ofReal (d := 1) (∫ x : EuclideanSpace ℝ (Fin 1),
        ‖schwartzRealToEuclidComplex f₀ x ^ 2 * ((x 0 : ℂ) ^ n)‖) := by
    rw [ofSchwartzReal_apply]
    change nonstdAbsSqMoment n
        ((fun _ : TestSpace 1 ↦ schwartzRealToEuclidComplex f₀) : NonstdSchwartz 1) = _
    rw [nonstdAbsSqMoment_coe, ofReal_apply]; rfl
  refine ⟨ofSchwartzReal f₀, ?_⟩
  rw [mem_hopfCompactInternalMomentSet_iff, mem_hopfInternalMomentSet_iff]
  refine ⟨⟨ofSchwartzReal_mem_nonstdHopfMomentSet_iff.mpr hfm, ?_, fun n _ ↦ ⟨?_, ?_⟩⟩,
    ?_, ?_, fun y hy ↦ ?_⟩
  · rw [← nonstdPointOfReal_zero, nonstdSchwartzEval_ofSchwartzReal]
    exact Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ by simp [hf0]
  · rw [hm1 n]; exact hmul_lt _
  · rw [hm2 n]; exact hmul_lt _
  · rw [hsq_eq]; exact Filter.Germ.const_le hsq_lo
  · rw [hsq_eq]; exact Filter.Germ.const_le hsq_hi
  · have hR_lt : ofReal (d := 1) (max R 0) < |y| :=
      (ofReal_lt_abs_nonstdLog hρ0 hρ (max R 0)).trans hy
    induction y using Filter.Germ.inductionOn with | h y_φ =>
    rw [ofReal_apply, Filter.Germ.abs_def, Filter.Germ.map_coe] at hR_lt
    change ((fun _ : TestSpace 1 ↦ max R 0) : NonstdReal 1) <
      ((fun φ ↦ |y_φ φ| : TestSpace 1 → ℝ) : NonstdReal 1) at hR_lt
    rw [Filter.Germ.coe_lt] at hR_lt
    rw [nonstdSchwartzEval_ofSchwartzReal, Filter.Germ.map_coe, ofNonstdReal_coe]
    change ((fun φ ↦ (f₀ (y_φ φ) : ℂ) : TestSpace 1 → ℂ) : NonstdComplex 1) = 0
    rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    filter_upwards [hR_lt] with φ hlt
    have hnot : y_φ φ ∉ tsupport (f₀ : ℝ → ℝ) := fun hm ↦ by
      have hball := hR hm
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
      linarith [le_max_left R 0]
    simp [image_eq_zero_of_notMem_tsupport hnot]

/-- **Existence of Compactly Supported Soliton Profile** (`main.tex:2227-2231`, sharpened with
support in $[-|\ln \rho|, |\ln \rho|]$ and $L^2$ energy in $[1/2, 2]$). -/
theorem exists_hopfSolitonProfile {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) :
    ∃ Θ : NonstdSchwartz 1, Θ ∈ ⋂ m : ℕ, hopfCompactInternalMomentSet ρ m := by
  refine germ_countable_saturation (hopfCompactInternalMomentSet ρ)
    (isInternalSet_hopfCompactInternalMomentSet ρ) fun m ↦ ?_
  obtain ⟨Θₘ, hΘₘ⟩ := hopfCompactInternalMomentSet_nonempty hρ0 hρ m
  exact ⟨Θₘ, Set.mem_iInter.mpr fun _ ↦
    Set.mem_iInter.mpr fun hnm ↦ hopfCompactInternalMomentSet_antitone ρ hnm hΘₘ⟩

/-! ### 3. Sharp Repaired Conservation Laws -/

private lemma abs_realLog_lt_inv_sqrt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r * |Real.log r| < 2 * Real.sqrt r := by
  set s := Real.sqrt r
  have hs0 : 0 < s := Real.sqrt_pos.mpr hr0
  have hsq : s * s = r := Real.mul_self_sqrt hr0.le
  have hs1 : s < 1 := by nlinarith
  have hlog_inv := Real.log_lt_sub_one_of_pos (inv_pos.mpr hs0) ((one_lt_inv₀ hs0).mpr hs1).ne'
  rw [Real.log_inv] at hlog_inv
  have hlogr : Real.log r = 2 * Real.log s := by
    rw [← hsq, Real.log_mul hs0.ne' hs0.ne']; ring
  have habs_lt : |Real.log r| < 2 * s⁻¹ := by
    rw [abs_of_neg (Real.log_neg hr0 hr1), hlogr]; linarith
  have hmul := mul_lt_mul_of_pos_left habs_lt hr0
  have hsimp : r * (2 * s⁻¹) = 2 * s := by rw [← hsq]; field_simp [hs0.ne']
  linarith

private lemma rho_mul_abs_nonstdLog_lt {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) {c : ℝ} (hc : 0 < c) :
    ρ * |nonstdLog ρ| < ofReal (d := 1) c := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / c ^ 2)
  have hN_pos : 0 < N := by exact_mod_cast (show (0 : ℝ) < 4 / c ^ 2 by positivity).trans hN
  have hρ1 : ρ < 1 := by simpa [abs_of_pos hρ0] using hρ 1 zero_lt_one
  have hρN : ρ < (N : NonstdReal 1)⁻¹ := by simpa [abs_of_pos hρ0] using hρ N hN_pos
  induction ρ using Filter.Germ.inductionOn with | h ρ_φ =>
  rw [Filter.Germ.coe_pos] at hρ0
  have h1_coe : (1 : NonstdReal 1) = ((fun _ : TestSpace 1 ↦ (1 : ℝ)) : NonstdReal 1) := rfl
  have hN_coe : ((N : NonstdReal 1)⁻¹) = ((fun _ : TestSpace 1 ↦ (N : ℝ)⁻¹) : NonstdReal 1) := rfl
  rw [h1_coe, Filter.Germ.coe_lt] at hρ1; rw [hN_coe, Filter.Germ.coe_lt] at hρN
  rw [nonstdLog_coe, Filter.Germ.abs_def, Filter.Germ.map_coe, ofReal_apply]
  change ((fun φ ↦ ρ_φ φ * |Real.log (ρ_φ φ)| : TestSpace 1 → ℝ) : NonstdReal 1) <
    ((fun _ : TestSpace 1 ↦ c) : NonstdReal 1)
  rw [Filter.Germ.coe_lt]
  filter_upwards [hρ0, hρ1, hρN] with φ h0φ h1φ hNφ
  have h4N : 4 * (N : ℝ)⁻¹ < c ^ 2 := by
    have hmul : 4 < (N : ℝ) * c ^ 2 := (div_lt_iff₀ (by positivity)).mp hN
    rw [mul_comm] at hmul
    simpa [div_eq_mul_inv] using (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr hmul
  have hsq_lt : (2 * Real.sqrt (ρ_φ φ)) ^ 2 < c ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h0φ.le]; linarith
  exact (abs_realLog_lt_inv_sqrt h0φ h1φ).trans (by nlinarith [Real.sqrt_nonneg (ρ_φ φ)])

/-- **Repaired Integral Conservation Law for Separated Endpoints** (`main.tex:2248-2299`). -/
theorem hopfWave_conservation_law_of_separated {m : ℕ} {ρ u₀ v t : NonstdReal 1}
    (hρ0 : 0 < ρ) (hρ : ρ ∈ nonstdRealInfinitesimal 1)
    {Θ : NonstdSchwartz 1} (hΘ : Θ ∈ hopfCompactInternalMomentSet ρ m) {a b : ℝ}
    (ha : ofReal (d := 1) a = v * t ∨ |nonstdLog ρ| < |(ofReal (d := 1) a - v * t) / ρ|)
    (hb : ofReal (d := 1) b = v * t ∨ |nonstdLog ρ| < |(ofReal (d := 1) b - v * t) / ρ|) :
    nonstdHopfWaveIntegralDerivT ρ u₀ v t Θ a b = 0 ∧
      nonstdHopfWaveFluxDiff ρ u₀ v t Θ a b = 0 ∧
      nonstdRhoEqComplex ρ (nonstdHopfWaveIntegralDerivT ρ u₀ v t Θ a b)
        (nonstdHopfWaveFluxDiff ρ u₀ v t Θ a b) ∧
      nonstdWeakEqComplex (nonstdHopfWaveIntegralDerivT ρ u₀ v t Θ a b)
        (nonstdHopfWaveFluxDiff ρ u₀ v t Θ a b) := by
  obtain ⟨hΘint, _, _, hΘsupp⟩ := mem_hopfCompactInternalMomentSet_iff.mp hΘ
  obtain ⟨hΘmom, hΘ0, _⟩ := mem_hopfInternalMomentSet_iff.mp hΘint
  have hev0 (x : ℝ)
      (hx : ofReal (d := 1) x = v * t ∨ |nonstdLog ρ| < |(ofReal (d := 1) x - v * t) / ρ|) :
      nonstdSchwartzEval Θ (nonstdPointOfReal ((ofReal (d := 1) x - v * t) / ρ)) = 0 :=
    hx.elim (fun h ↦ by rw [h, sub_self, zero_div, nonstdPointOfReal_zero, hΘ0]) (hΘsupp _)
  have hΘa := hev0 a ha; have hΘb := hev0 b hb
  have hlhs : nonstdHopfWaveIntegralDerivT ρ u₀ v t Θ a b = 0 := by
    rw [nonstdHopfWaveIntegralDerivT_eq hρ0 hΘmom a b, hΘa, hΘb, sub_self, mul_zero]
  have hrhs : nonstdHopfWaveFluxDiff ρ u₀ v t Θ a b = 0 := by
    rw [nonstdHopfWaveFluxDiff_eq ρ u₀ v t hΘmom a b, hΘa, hΘb, sub_self, mul_zero, zero_add]
    simp
  have hrho : nonstdRhoEqComplex ρ (nonstdHopfWaveIntegralDerivT ρ u₀ v t Θ a b)
      (nonstdHopfWaveFluxDiff ρ u₀ v t Θ a b) := by
    rw [hlhs, hrhs]; exact (equivalence_nonstdRhoEqComplex hρ0 hρ).refl 0
  exact ⟨hlhs, hrhs, hrho, nonstdRhoEqComplex_imp_nonstdWeakEqComplex hρ0 hρ hrho⟩

/-- **Repaired Integral Conservation Law for Standard Velocities** (`main.tex:2248-2299`). -/
theorem hopfWave_conservation_law_standard_velocity {m : ℕ} {ρ u₀ : NonstdReal 1}
    (hρ0 : 0 < ρ) (hρ : ρ ∈ nonstdRealInfinitesimal 1)
    {Θ : NonstdSchwartz 1} (hΘ : Θ ∈ hopfCompactInternalMomentSet ρ m) (v₀ a b t : ℝ) :
    nonstdHopfWaveIntegralDerivT ρ u₀ (ofReal (d := 1) v₀) (ofReal (d := 1) t) Θ a b = 0 ∧
      nonstdHopfWaveFluxDiff ρ u₀ (ofReal (d := 1) v₀) (ofReal (d := 1) t) Θ a b = 0 ∧
      nonstdRhoEqComplex ρ
        (nonstdHopfWaveIntegralDerivT ρ u₀ (ofReal (d := 1) v₀) (ofReal (d := 1) t) Θ a b)
        (nonstdHopfWaveFluxDiff ρ u₀ (ofReal (d := 1) v₀) (ofReal (d := 1) t) Θ a b) ∧
      nonstdWeakEqComplex
        (nonstdHopfWaveIntegralDerivT ρ u₀ (ofReal (d := 1) v₀) (ofReal (d := 1) t) Θ a b)
        (nonstdHopfWaveFluxDiff ρ u₀ (ofReal (d := 1) v₀) (ofReal (d := 1) t) Θ a b) := by
  have hsep (x : ℝ) :
      ofReal (d := 1) x = ofReal (d := 1) v₀ * ofReal (d := 1) t ∨
        |nonstdLog ρ| < |(ofReal (d := 1) x - ofReal (d := 1) v₀ * ofReal (d := 1) t) / ρ| := by
    rcases eq_or_ne x (v₀ * t) with rfl | hne
    · left; rw [map_mul]
    · right
      have hdiv := (lt_div_iff₀' hρ0).mpr
        (rho_mul_abs_nonstdLog_lt hρ0 hρ (abs_pos.mpr (sub_ne_zero.mpr hne)))
      have heq : ofReal (d := 1) |x - v₀ * t| / ρ =
          |(ofReal (d := 1) x - ofReal (d := 1) v₀ * ofReal (d := 1) t) / ρ| := by
        rw [abs_div, abs_of_pos hρ0, ← map_mul, ← map_sub, map_abs]
      rwa [← heq]
  exact hopfWave_conservation_law_of_separated hρ0 hρ hΘ (hsep a) (hsep b)

/-- **Repaired Integral Conservation Law for Infinitely Large Velocities** ($t > 0$). -/
theorem hopfWave_conservation_law_infinitelyLarge_velocity {m : ℕ} {ρ u₀ v : NonstdReal 1}
    (hρ0 : 0 < ρ) (hρ : ρ ∈ nonstdRealInfinitesimal 1) (hv : v ∈ nonstdRealInfinitelyLarge 1)
    {Θ : NonstdSchwartz 1} (hΘ : Θ ∈ hopfCompactInternalMomentSet ρ m)
    (a b t : ℝ) (ht : 0 < t) :
    nonstdHopfWaveIntegralDerivT ρ u₀ v (ofReal (d := 1) t) Θ a b = 0 ∧
      nonstdHopfWaveFluxDiff ρ u₀ v (ofReal (d := 1) t) Θ a b = 0 ∧
      nonstdRhoEqComplex ρ
        (nonstdHopfWaveIntegralDerivT ρ u₀ v (ofReal (d := 1) t) Θ a b)
        (nonstdHopfWaveFluxDiff ρ u₀ v (ofReal (d := 1) t) Θ a b) ∧
      nonstdWeakEqComplex
        (nonstdHopfWaveIntegralDerivT ρ u₀ v (ofReal (d := 1) t) Θ a b)
        (nonstdHopfWaveFluxDiff ρ u₀ v (ofReal (d := 1) t) Θ a b) := by
  have hsep (x : ℝ) :
      ofReal (d := 1) x = v * ofReal (d := 1) t ∨
        |nonstdLog ρ| < |(ofReal (d := 1) x - v * ofReal (d := 1) t) / ρ| := by
    right
    obtain ⟨N, hN⟩ := exists_nat_gt ((|x| + 1) / t)
    have hlt_v : ofReal (d := 1) ((|x| + 1) / t) < |v| :=
      (ofReal_lt_ofReal.mpr hN).trans (by simpa using hv N)
    have ht_pos : (0 : NonstdReal 1) < ofReal (d := 1) t := by
      simpa only [map_zero] using ofReal_lt_ofReal.mpr ht
    have hmul : ofReal (d := 1) (|x| + 1) < |v * ofReal (d := 1) t| := by
      have h1 := mul_lt_mul_of_pos_right hlt_v ht_pos
      rwa [← map_mul, div_mul_cancel₀ _ ht.ne', ← abs_of_pos ht_pos, ← abs_mul] at h1
    have hsub : (1 : NonstdReal 1) < |ofReal (d := 1) x - v * ofReal (d := 1) t| := by
      have htri : |v * ofReal (d := 1) t| - |ofReal (d := 1) x| ≤
          |ofReal (d := 1) x - v * ofReal (d := 1) t| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      have hx_eq : ofReal (d := 1) (|x| + 1) = |ofReal (d := 1) x| + 1 := by
        rw [map_add, map_one, map_abs]
      linarith
    exact (abs_nonstdLog_lt_inv hρ0 hρ).trans (by
      rw [abs_div, abs_of_pos hρ0, ← one_div]; exact div_lt_div_of_pos_right hsub hρ0)
  exact hopfWave_conservation_law_of_separated hρ0 hρ hΘ (hsep a) (hsep b)

/-! ### 4. Counterexample for Finite Non-Standard Velocities -/

private lemma real_exp_four_lt : Real.exp 4 < 1000000 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
    rw [← Real.exp_neg, neg_neg] at hinv; simpa using hinv
  calc Real.exp 4 = Real.exp (1 / 2 : ℝ) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 2 ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 8
    _ < 1000000 := by norm_num

private lemma exists_witness_in_log_window {r : ℝ} (hr0 : 0 < r) (hr : r < (1000000 : ℝ)⁻¹)
    {θ : 𝓢(ℝ, ℝ)} (h0 : θ 0 = 0) (hint : ∫ y : ℝ, θ y = 1)
    (hsupp : ∀ y : ℝ, |Real.log r| < |y| → θ y = 0) :
    ∃ y₀ ∈ Set.Icc (-|Real.log r|) |Real.log r|, θ y₀ = 1 / (8 * |Real.log r|) := by
  set L := |Real.log r|
  have hexp4 : r < Real.exp (-4) := by
    rw [Real.exp_neg]; exact hr.trans (inv_strictAnti₀ (Real.exp_pos 4) real_exp_four_lt)
  have hL4 : 4 < L := by
    have hlog := Real.log_lt_log hr0 hexp4
    rw [Real.log_exp] at hlog
    exact (by linarith : 4 < -Real.log r).trans_le (neg_le_abs _)
  have hL_pos : 0 < L := by linarith
  have hwin : (∫ y in (-L)..L, θ y) = 1 := by
    rw [intervalIntegral.integral_of_le (by linarith : -L ≤ L),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero, hint]
    intro y hy
    simp only [Set.mem_Icc, not_and_or, not_le] at hy
    exact hsupp y (hy.elim (fun h ↦ (by linarith : L < -y).trans_le (neg_le_abs y))
      (fun h ↦ h.trans_le (le_abs_self y)))
  have hex_gt : ∃ y₁ ∈ Set.Icc (-L) L, 1 / (4 * L) < θ y₁ := by
    by_contra hnot; push Not at hnot
    have hmono := intervalIntegral.integral_mono_on (by linarith : -L ≤ L)
      (θ.continuous.intervalIntegrable (-L) L) (intervalIntegrable_const (μ := volume)) hnot
    rw [hwin, intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hhalf : (L - -L) * (1 / (4 * L)) = 1 / 2 := by field_simp [hL_pos.ne']; ring
    linarith
  obtain ⟨y₁, hy₁, hθy₁⟩ := hex_gt
  have hval_mem : 1 / (8 * L) ∈ Set.uIcc (θ 0) (θ y₁) :=
    Set.Icc_subset_uIcc ⟨by rw [h0]; positivity,
      (div_lt_div_of_pos_left zero_lt_one (by positivity)
        (by linarith : 4 * L < 8 * L)).le.trans hθy₁.le⟩
  obtain ⟨y₀, hy₀, hθy₀⟩ := intermediate_value_uIcc θ.continuous.continuousOn hval_mem
  exact ⟨y₀, Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ hy₁ hy₀, hθy₀⟩

private lemma exists_log_window_witness_nonstd {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) {Θ : NonstdSchwartz 1}
    (hΘ0_cpt : Θ ∈ hopfCompactInternalMomentSet ρ 0) :
    ∃ y₀ : NonstdReal 1, |y₀| ≤ |nonstdLog ρ| ∧
      nonstdSchwartzEval Θ (nonstdPointOfReal y₀) = ofNonstdReal (1 / (8 * |nonstdLog ρ|)) ∧
      y₀ ≠ 0 := by
  obtain ⟨hΘ0_int, _, _, hΘ_supp⟩ := mem_hopfCompactInternalMomentSet_iff.mp hΘ0_cpt
  obtain ⟨hΘ0_mom, hΘ_eval0, _⟩ := mem_hopfInternalMomentSet_iff.mp hΘ0_int
  have hρ_small : ρ < ((1000000 : ℕ) : NonstdReal 1)⁻¹ := by
    simpa [abs_of_pos hρ0] using hρ 1000000 (by norm_num)
  induction ρ using Filter.Germ.inductionOn with | h ρ_φ =>
  induction Θ using Filter.Germ.inductionOn with | h Θ_φ =>
  rw [Filter.Germ.coe_pos] at hρ0
  have hρ_small_coe : ((1000000 : ℕ) : NonstdReal 1)⁻¹ =
      ((fun _ : TestSpace 1 ↦ (1000000 : ℝ)⁻¹) : NonstdReal 1) := rfl
  rw [hρ_small_coe, Filter.Germ.coe_lt] at hρ_small
  rw [mem_nonstdHopfMomentSet_coe] at hΘ0_mom
  have hz0_eq : (0 : NonstdPointSpace 1) =
      ((fun _ : TestSpace 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) : NonstdPointSpace 1) := rfl
  have hc0_eq : (0 : NonstdComplex 1) = ((fun _ : TestSpace 1 ↦ (0 : ℂ)) : NonstdComplex 1) := rfl
  rw [hz0_eq, nonstdSchwartzEval_coe, hc0_eq, Filter.Germ.coe_eq] at hΘ_eval0
  have hsupp_ev := (eventually_outside_log_supp_iff ρ_φ Θ_φ).mp hΘ_supp
  classical
  let P : TestSpace 1 → Prop := fun φ ↦
    ∃ y ∈ Set.Icc (-|Real.log (ρ_φ φ)|) |Real.log (ρ_φ φ)|,
      schwartzEuclidComplexToReal (Θ_φ φ) y = 1 / (8 * |Real.log (ρ_φ φ)|)
  let y₀_φ : TestSpace 1 → ℝ := fun φ ↦ if hP : P φ then Classical.choose hP else 0
  have hP_ev : ∀ᶠ φ in (basicUltrafilter 1 : Filter (TestSpace 1)), P φ := by
    filter_upwards [hρ0, hρ_small, hΘ0_mom, hΘ_eval0, hsupp_ev] with
      φ hr0 hr_lt hmomE hz0 hsupp
    obtain ⟨_, hmom⟩ := mem_hopfMomentSetEuclid_iff.mp hmomE
    exact exists_witness_in_log_window hr0 hr_lt
      (by rw [schwartzEuclidComplexToReal_apply, euclidOneEquivReal_symm_zero, hz0,
        Complex.zero_re])
      (hopfMomentSet_integral_eq_one hmom)
      (fun y hy ↦ by rw [schwartzEuclidComplexToReal_apply, hsupp y hy, Complex.zero_re])
  refine ⟨(y₀_φ : NonstdReal 1), ?_, ?_, ?_⟩
  · rw [nonstdLog_coe, Filter.Germ.abs_def, Filter.Germ.abs_def, Filter.Germ.map_coe,
      Filter.Germ.map_coe, Filter.Germ.coe_le]
    exact hP_ev.mono fun φ hP ↦ by
      have hy : y₀_φ φ = Classical.choose hP := by simp [y₀_φ, hP]
      change |y₀_φ φ| ≤ |Real.log (ρ_φ φ)|; rw [hy]; exact abs_le.mpr (Classical.choose_spec hP).1
  · rw [nonstdPointOfReal_coe, nonstdSchwartzEval_coe, nonstdLog_coe, Filter.Germ.abs_def,
      Filter.Germ.map_coe]
    change _ = ofNonstdReal (((fun φ ↦ 1 / (8 * |Real.log (ρ_φ φ)|) :
      TestSpace 1 → ℝ) : NonstdReal 1))
    rw [ofNonstdReal_coe, Filter.Germ.coe_eq]
    filter_upwards [hP_ev, hΘ0_mom] with φ hP hmomE
    obtain ⟨him, _⟩ := mem_hopfMomentSetEuclid_iff.mp hmomE
    have hy : y₀_φ φ = Classical.choose hP := by simp [y₀_φ, hP]
    have hre : Θ_φ φ (euclidOneEquivReal.symm (y₀_φ φ)) =
        ((schwartzEuclidComplexToReal (Θ_φ φ) (y₀_φ φ) : ℝ) : ℂ) :=
      Complex.ext (by simp [schwartzEuclidComplexToReal_apply]) (by simp [him _])
    rw [hre, hy, (Classical.choose_spec hP).2]
  · intro h0
    rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq] at h0
    have hemp : ∀ᶠ _ : TestSpace 1 in (basicUltrafilter 1 : Filter (TestSpace 1)), False := by
      filter_upwards [h0, hρ0, hρ_small, hP_ev, hΘ_eval0] with φ hy0 hr0 hr_lt hP hz0
      have hy : y₀_φ φ = Classical.choose hP := by simp [y₀_φ, hP]
      have hval := (Classical.choose_spec hP).2
      rw [← hy, hy0, Pi.zero_apply, schwartzEuclidComplexToReal_apply,
        euclidOneEquivReal_symm_zero, hz0, Complex.zero_re] at hval
      have hexp4 : ρ_φ φ < Real.exp (-4) := by
        rw [Real.exp_neg]; exact hr_lt.trans (inv_strictAnti₀ (Real.exp_pos 4) real_exp_four_lt)
      have hlog := Real.log_lt_log hr0 hexp4
      rw [Real.log_exp] at hlog
      have hL_pos : 0 < |Real.log (ρ_φ φ)| :=
        (by linarith : (0 : ℝ) < 4).trans
          ((by linarith : 4 < -Real.log (ρ_φ φ)).trans_le (neg_le_abs _))
      linarith [one_div_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 8) hL_pos)]
    exact hemp.exists.choose_spec

/-- **Counterexample for Finite Non-Standard Velocities** (`main.tex:2248-2299`). -/
theorem exists_nonstandard_velocity_violating_hopfConservation {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) {Θ : NonstdSchwartz 1}
    (hΘ : Θ ∈ ⋂ m : ℕ, hopfCompactInternalMomentSet ρ m) :
    ∃ (u₀ v : NonstdReal 1) (a b t : ℝ),
      u₀ ∈ rhoModerateReal ρ ∧
      v ∈ nonstdRealFinite 1 ∧
      v ∈ rhoModerateReal ρ ∧
      hopfAmplitude ρ u₀ v Θ ∈ rhoModerateReal ρ ∧
      0 < t ∧
      ofReal (d := 1) a ≠ v * ofReal (d := 1) t ∧
      ofReal (d := 1) b ≠ v * ofReal (d := 1) t ∧
      ¬ nonstdRhoEqComplex ρ
        (nonstdHopfWaveIntegralDerivT ρ u₀ v (ofReal (d := 1) t) Θ a b)
        (nonstdHopfWaveFluxDiff ρ u₀ v (ofReal (d := 1) t) Θ a b) := by
  have hΘ0_cpt : Θ ∈ hopfCompactInternalMomentSet ρ 0 := Set.mem_iInter.mp hΘ 0
  obtain ⟨hΘ0_int, hI2_lo, hI2_hi, hΘ_supp⟩ := mem_hopfCompactInternalMomentSet_iff.mp hΘ0_cpt
  have hΘ0_mom : Θ ∈ nonstdHopfMomentSet 0 := (mem_hopfInternalMomentSet_iff.mp hΘ0_int).1
  have hL4 : (4 : NonstdReal 1) < |nonstdLog ρ| := by
    simpa only [map_ofNat] using ofReal_lt_abs_nonstdLog hρ0 hρ 4
  have hrL : ρ * |nonstdLog ρ| < (2 / 1000 : NonstdReal 1) := by
    simpa only [map_div₀, map_ofNat] using
      rho_mul_abs_nonstdLog_lt hρ0 hρ (by norm_num : (0 : ℝ) < 2 / 1000)
  obtain ⟨y₀, hy₀_abs, hy₀_eval, hy₀_ne⟩ := exists_log_window_witness_nonstd hρ0 hρ hΘ0_cpt
  let u₀ : NonstdReal 1 := 0
  let v : NonstdReal 1 := 1 - y₀ * ρ
  have hyρ_lt : |y₀ * ρ| < (2 / 1000 : NonstdReal 1) := by
    rw [abs_mul, abs_of_pos hρ0]
    exact (mul_le_mul_of_nonneg_right hy₀_abs hρ0.le).trans_lt (by simpa [mul_comm] using hrL)
  have hab : -(1 / 4 : NonstdReal 1) < y₀ * ρ ∧ y₀ * ρ < 1 / 4 :=
    abs_lt.mp (hyρ_lt.trans (by norm_num))
  have hv_pos : (3 / 4 : NonstdReal 1) < v := by dsimp [v]; linarith
  have hv_lt : v < (5 / 4 : NonstdReal 1) := by dsimp [v]; linarith
  have hv_fin : v ∈ nonstdRealFinite 1 :=
    ⟨2, by rw [Nat.cast_ofNat]; exact abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hv_mod : v ∈ rhoModerateReal ρ := (ofNonstdReal_mem_rhoModerateComplex_iff).mp
    (rhoFiniteComplex_subset_rhoModerateComplex hρ0
      (nonstdFinite_subset_rhoFiniteComplex hρ0 hρ
        (ofNonstdReal_mem_nonstdFinite_iff.mpr hv_fin)))
  have hu₀_mod : u₀ ∈ rhoModerateReal ρ := mem_rhoModerateReal_iff.mpr ⟨0, by simp [u₀]⟩
  have hA_mod : hopfAmplitude ρ u₀ v Θ ∈ rhoModerateReal ρ := by
    refine mem_rhoModerateReal_iff.mpr ⟨0, ?_⟩
    rw [hopfAmplitude_def, pow_zero, inv_one, sub_zero, abs_div, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : NonstdReal 1) < 2), abs_of_pos hρ0,
      abs_of_pos (by linarith : 0 < nonstdSchwartzSqIntegral Θ)]
    have hρ_8 : ρ < (8 : NonstdReal 1)⁻¹ := by simpa [abs_of_pos hρ0] using hρ 8 (by norm_num)
    have hv_abs : |v| ≤ 2 := (abs_lt.mpr ⟨by linarith, by linarith⟩).le
    have hnum : 2 * ρ * |v| ≤ 4 * ρ := by nlinarith
    have hdiv : 2 * ρ * |v| / nonstdSchwartzSqIntegral Θ ≤ 8 * ρ := by
      rw [div_le_iff₀ (by linarith : 0 < nonstdSchwartzSqIntegral Θ)]; nlinarith
    have h8ρ : 8 * ρ < 1 := by
      have := mul_lt_mul_of_pos_left hρ_8 (by norm_num : (0 : NonstdReal 1) < 8)
      rwa [mul_inv_cancel₀ (by norm_num)] at this
    linarith
  have h1_ofReal : ofReal (d := 1) 1 = 1 := map_one _
  have h2_ofReal : ofReal (d := 1) 2 = 2 := map_ofNat _ 2
  have ha_ne : ofReal (d := 1) 1 ≠ v * ofReal (d := 1) 1 := fun h ↦ by
    rw [h1_ofReal, mul_one] at h
    rcases mul_eq_zero.mp (by dsimp [v] at h; linarith : y₀ * ρ = 0) with h1 | h2
    · exact hy₀_ne h1
    · exact hρ0.ne' h2
  have hb_ne : ofReal (d := 1) 2 ≠ v * ofReal (d := 1) 1 := fun h ↦ by
    rw [h2_ofReal, h1_ofReal, mul_one] at h; linarith
  refine ⟨u₀, v, 1, 2, 1, hu₀_mod, hv_fin, hv_mod, hA_mod, zero_lt_one, ha_ne, hb_ne,
    fun hrho ↦ ?_⟩
  have h1_eq : (ofReal (d := 1) 1 - v * ofReal (d := 1) 1) / ρ = y₀ := by
    rw [h1_ofReal, mul_one, show (1 : NonstdReal 1) - v = y₀ * ρ by dsimp [v]; ring,
      mul_div_cancel_right₀ _ hρ0.ne']
  have h2_eq : (ofReal (d := 1) 2 - v * ofReal (d := 1) 1) / ρ = ρ⁻¹ + y₀ := by
    rw [h2_ofReal, h1_ofReal, mul_one,
      show (2 : NonstdReal 1) - v = 1 + y₀ * ρ by dsimp [v]; ring,
      add_div, one_div, mul_div_cancel_right₀ _ hρ0.ne']
  have h2_sep : |nonstdLog ρ| < |(ofReal (d := 1) 2 - v * ofReal (d := 1) 1) / ρ| := by
    rw [h2_eq]
    have h2L : 2 * |nonstdLog ρ| < ρ⁻¹ := by
      rw [← one_div, lt_div_iff₀ hρ0]
      exact (by ring : 2 * |nonstdLog ρ| * ρ = 2 * (ρ * |nonstdLog ρ|)) ▸
        (mul_lt_mul_of_pos_left hrL two_pos).trans (by norm_num)
    exact (by linarith [(abs_le.mp hy₀_abs).1] : |nonstdLog ρ| < ρ⁻¹ + y₀).trans_le
      (le_abs_self _)
  have hΘb : nonstdSchwartzEval Θ
      (nonstdPointOfReal ((ofReal (d := 1) 2 - v * ofReal (d := 1) 1) / ρ)) = 0 :=
    hΘ_supp _ h2_sep
  have hΘa : nonstdSchwartzEval Θ
      (nonstdPointOfReal ((ofReal (d := 1) 1 - v * ofReal (d := 1) 1) / ρ)) =
      ofNonstdReal (1 / (8 * |nonstdLog ρ|)) := by rw [h1_eq, hy₀_eval]
  set I₂ := nonstdSchwartzSqIntegral Θ; set L := |nonstdLog ρ|; set y_val := 1 / (8 * L)
  have hA_eq : hopfAmplitude ρ u₀ v Θ = 2 * ρ * v / I₂ := by rw [hopfAmplitude_def]; simp [u₀, I₂]
  have hlhs_eq : nonstdHopfWaveIntegralDerivT ρ u₀ v (ofReal (d := 1) 1) Θ 1 2 =
      ofNonstdReal ((2 * v ^ 2 / I₂) * y_val) := by
    rw [nonstdHopfWaveIntegralDerivT_eq hρ0 hΘ0_mom 1 2, hΘa, hΘb, sub_zero, ← map_mul, hA_eq]
    congr 1; field_simp [hρ0.ne']
  have h0sq : (0 : NonstdComplex 1) ^ 2 = 0 := zero_pow two_ne_zero
  have hrhs_eq : nonstdHopfWaveFluxDiff ρ u₀ v (ofReal (d := 1) 1) Θ 1 2 =
      ofNonstdReal ((2 * v ^ 2 / I₂ ^ 2) * y_val ^ 2) := by
    rw [nonstdHopfWaveFluxDiff_eq ρ u₀ v (ofReal (d := 1) 1) hΘ0_mom 1 2, hΘa, hΘb, h0sq,
      sub_zero, sub_zero, ← map_pow, ← map_mul, ← map_mul, hA_eq]
    simp only [u₀, zero_mul, zero_div, map_zero, zero_add]
    congr 1; field_simp [hρ0.ne']
  have hdiff_eq : nonstdHopfWaveIntegralDerivT ρ u₀ v (ofReal (d := 1) 1) Θ 1 2 -
      nonstdHopfWaveFluxDiff ρ u₀ v (ofReal (d := 1) 1) Θ 1 2 =
      ofNonstdReal ((2 * v ^ 2 / I₂) * y_val * (1 - y_val / I₂)) := by
    rw [hlhs_eq, hrhs_eq, ← map_sub]; congr 1; ring
  have hI2_pos : 0 < I₂ := by linarith
  have hcoeff1 : (1 / 4 : NonstdReal 1) ≤ 2 * v ^ 2 / I₂ := by
    have hv2 : (1 / 4 : NonstdReal 1) ≤ v ^ 2 := by nlinarith
    rw [le_div_iff₀ hI2_pos]; nlinarith
  have hy_lt : y_val < 1 / 32 := by
    dsimp [y_val]; rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : NonstdReal 1) < 32)]
    linarith
  have hyI : y_val / I₂ ≤ 1 / 16 := by rw [div_le_iff₀ hI2_pos]; linarith
  have hcoeff2 : (15 / 16 : NonstdReal 1) ≤ 1 - y_val / I₂ := by linarith
  have hy_pos : 0 < y_val := one_div_pos.mpr (by positivity)
  have hprod_ge : 15 / (512 * L) ≤ (2 * v ^ 2 / I₂) * y_val * (1 - y_val / I₂) := by
    have h123 := mul_le_mul (mul_le_mul_of_nonneg_right hcoeff1 hy_pos.le) hcoeff2
      (by norm_num) (by positivity)
    have heq : (1 / 4 : NonstdReal 1) * y_val * (15 / 16) = 15 / (512 * L) := by
      dsimp [y_val]; ring
    linarith
  have hL_gt_rho : ρ < 15 / (512 * L) := (lt_div_iff₀ (by positivity : 0 < 512 * L)).mpr (by
    have h512 : 512 * (ρ * L) < 512 * (2 / 1000 : NonstdReal 1) :=
      mul_lt_mul_of_pos_left hrL (by norm_num)
    linarith [show (512 : NonstdReal 1) * (2 / 1000 : NonstdReal 1) < 15 by norm_num])
  have hnull := (mem_rhoNullComplex_iff.mp (nonstdRhoEqComplex_iff.mp hrho)) 1
  rw [hdiff_eq, nonstdAbs_ofNonstdReal, pow_one,
    abs_of_pos ((div_pos (by norm_num) (by positivity)).trans_le hprod_ge)] at hnull
  linarith

/-- **Standalone Non-Standard Velocity Counterexample** (`main.tex:2248-2299`): instantiated with
$\rho = \langle R_\varphi \rangle$ (`canonicalInfinitesimal 1`) and $\Theta$ from
`exists_hopfSolitonProfile`, the wave satisfies $\overset{\rho}{\simeq}$ weak Hopf PDE while
failing $\overset{\rho}{=}$ conservation at $(1, 2, 1)$ for a finite non-standard velocity. -/
theorem erratum_hopfConservation_nonstandard_velocity :
    ∃ (ρ u₀ v : NonstdReal 1) (Θ : NonstdSchwartz 1) (a b t : ℝ),
      0 < ρ ∧
      ρ ∈ nonstdRealInfinitesimal 1 ∧
      (Θ ∈ ⋂ m : ℕ, hopfCompactInternalMomentSet ρ m) ∧
      u₀ ∈ rhoModerateReal ρ ∧
      v ∈ nonstdRealFinite 1 ∧
      v ∈ rhoModerateReal ρ ∧
      hopfAmplitude ρ u₀ v Θ ∈ rhoModerateReal ρ ∧
      0 < t ∧
      ofReal (d := 1) a ≠ v * ofReal (d := 1) t ∧
      ofReal (d := 1) b ≠ v * ofReal (d := 1) t ∧
      nonstdDistRhoEqSmooth ρ (hopfResidual ρ u₀ v (ofReal (d := 1) t) Θ) 0 ∧
      ¬ nonstdRhoEqComplex ρ
        (nonstdHopfWaveIntegralDerivT ρ u₀ v (ofReal (d := 1) t) Θ a b)
        (nonstdHopfWaveFluxDiff ρ u₀ v (ofReal (d := 1) t) Θ a b) := by
  let ρ := canonicalInfinitesimal 1
  have hρ0 : 0 < ρ := canonicalInfinitesimal_pos 1
  have hρ : ρ ∈ nonstdRealInfinitesimal 1 := canonicalInfinitesimal_mem_nonstdRealInfinitesimal 1
  obtain ⟨Θ, hΘ⟩ := exists_hopfSolitonProfile hρ0 hρ
  obtain ⟨u₀, v, a, b, t, hu₀, hv_fin, hv_mod, hA, ht, ha_ne, hb_ne, hfail⟩ :=
    exists_nonstandard_velocity_violating_hopfConservation hρ0 hρ hΘ
  have hΘ_int : Θ ∈ ⋂ m : ℕ, hopfInternalMomentSet ρ m :=
    Set.mem_iInter.mpr fun m ↦
      (mem_hopfCompactInternalMomentSet_iff.mp (Set.mem_iInter.mp hΘ m)).1
  exact ⟨ρ, u₀, v, Θ, a, b, t, hρ0, hρ, hΘ, hu₀, hv_fin, hv_mod, hA, ht, ha_ne, hb_ne,
    (hopfWave_satisfies_weak_hopf_eq hρ0 hρ hu₀ hv_mod hΘ_int hA t).1, hfail⟩

end Papers.arxiv_0809_4322
