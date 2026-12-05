module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Novitsky, "Electrodynamic spherical
   harmonic", arXiv:0803.4093 (v1), https://arxiv.org/abs/0803.4093. Original paper copyright
   (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0803_4093.PartialWaves

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Mode Extraction, Multipole Amplitudes, and Non-Vacuity Witness

Formalizes Section 5 of Andrey Novitsky, *"Electrodynamic spherical harmonic"*
(`arXiv:0803.4093v1`): partial-wave mode extraction for finite truncations `Lmax : ℕ` by
$L^2(\mathbb{S}^2)$ orthonormalization of $F_{lm}$, vanishing of single-mode branches
$\mathbf{c}_1 = 0$ and $\mathbf{c}_2 = 0$, the electric and magnetic multipole amplitudes
$a_E(l, m) = \mathbf{c}_1 \cdot \mathbf{e}_\theta$ and
$a_M(l, m) = \mathbf{c}_1 \cdot \mathbf{e}_\varphi$, and a concrete non-degenerate vacuum
electric dipole solution of `Electromagnetism.SatisfiesFreeSpaceMaxwell` and
`Electromagnetism.SatisfiesMaxwellEquations`.

## Main declarations

* `mode_extraction_superpositionH`, `mode_extraction_superpositionE`,
  `mode_extraction_radialPartialWave` — orthonormal mode extraction (`main.tex` Eq. (44)).
* `partialWave_c1_zero`, `partialWave_c2_zero` — single-basis mode reduction (`main.tex` lines
  552–555).
* `electricMultipoleAmp`, `magneticMultipoleAmp`, `electricMultipoleAmp_eq_dot_theta`,
  `magneticMultipoleAmp_eq_dot_phi`, `partialWave_multipole_decomposition` — multipole amplitudes
  $a_E, a_M$ (`main.tex` lines 555–560).
* `exists_nontrivial_multipole_freeSpaceMaxwell` — concrete non-degenerate vacuum electric dipole
  solution on $\mathbb{R}^3 \setminus \{0\}$.

## Source correspondence

* `main.tex` (`arXiv:0803.4093v1`, Section 5, lines 530–564):
  - Eq. (44) (lines 533–541): `mode_extraction_superpositionH`, `mode_extraction_superpositionE`,
    `mode_extraction_radialPartialWave`.
  - Lines 552–560: `partialWave_c1_zero`, `partialWave_c2_zero`, `electricMultipoleAmp`,
    `magneticMultipoleAmp`, `partialWave_multipole_decomposition`.

## Formalization Notes

* In `main.tex` Eq. (44) (lines 533–541), mode extraction is stated uniformly across $l \ge 0$
  using $F_{lm}^+$. For $l = 0$, `partialWaveH 0 m ...` and `partialWaveE 0 m ...` vanish
  identically (`partialWave_zero_eq_zero`), so mode extraction of `radialPartialWave l` holds for
  $l \ge 1$ (`1 ≤ l`) and fails at $l = 0$ (`mode_extraction_zero_ne_radialPartialWave`).
-/

public section

namespace Papers.arxiv_0803_4093

open Complex Electromagnetism Geometry.Sphere Matrix MeasureTheory SphericalHarmonic TauCeti
open scoped Matrix Real Topology

/-! ### Section 1: Mode Extraction by Orthonormalization -/

section ModeExtraction

private lemma intervalIntegral_smul_const_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E] (a b : ℝ) (f : ℝ → ℂ) (v : E) :
    ∫ x in a..b, f x • v = (∫ x in a..b, f x) • v := by
  simp only [intervalIntegral]
  rw [_root_.integral_smul_const, _root_.integral_smul_const, sub_smul]

private lemma intervalIntegral_finset_sum_local {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι)
    (f : ι → ℝ → E) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x ∧
      IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, IntervalIntegrable.zero⟩
  | @insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    obtain ⟨hsum_eq, hs_int⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact ⟨by rw [intervalIntegral.integral_add hi_int hs_int, hsum_eq], hi_int.add hs_int⟩

private lemma intervalIntegrable_electrodynamicHarmonicSpherical_mulVec (l l' : ℕ) (m m' : ℤ)
    (v : Vec3C) :
    (∀ θ ∈ Set.Ioo (0 : ℝ) π,
      IntervalIntegrable
        (fun φ ↦ (electrodynamicHarmonicSpherical l m θ φ)ᴴ *ᵥ
          (electrodynamicHarmonicSpherical l' m' θ φ *ᵥ v))
        volume 0 (2 * π)) ∧
      IntervalIntegrable
        (fun θ ↦ (Real.sin θ : ℂ) •
          ∫ φ in (0 : ℝ)..(2 * π),
            (electrodynamicHarmonicSpherical l m θ φ)ᴴ *ᵥ
              (electrodynamicHarmonicSpherical l' m' θ φ *ᵥ v))
        volume 0 π := by
  have hsp : Continuous (fun p : ℝ × ℝ ↦ sphericalPt 1 p.1 p.2) := by
    rw [continuous_pi_iff]; intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sphericalPt_def, colatUnitRadial_def,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;>
      fun_prop
  have hcY (k : ℕ) (n : ℤ) :
      Continuous (fun p : ℝ × ℝ ↦ scalarHarmonic3D k n (sphericalPt 1 p.1 p.2)) :=
    continuous_iff_continuousAt.mpr fun p ↦ ContinuousAt.comp
      (g := scalarHarmonic3D k n) (f := fun q : ℝ × ℝ ↦ sphericalPt 1 q.1 q.2)
      (contDiffAt_scalarHarmonic3D k n (sphericalPt_ne_zero zero_lt_one p.1 p.2) 1).continuousAt
      hsp.continuousAt
  have hcX (k : ℕ) (n : ℤ) :
      Continuous (fun p : ℝ × ℝ ↦ vecHarmonic3D k n (sphericalPt 1 p.1 p.2)) :=
    continuous_iff_continuousAt.mpr fun p ↦ ContinuousAt.comp
      (g := vecHarmonic3D k n) (f := fun q : ℝ × ℝ ↦ sphericalPt 1 q.1 q.2)
      (contDiffAt_vecHarmonic3D k n (sphericalPt_ne_zero zero_lt_one p.1 p.2) 1).continuousAt
      hsp.continuousAt
  let f₁ : ℝ → ℝ → ℂ := fun θ φ ↦
    star (scalarSphericalHarmonic l m θ φ) * scalarSphericalHarmonic l' m' θ φ
  let f₂ : ℝ → ℝ → ℂ := fun θ φ ↦
    hermitianDot (vecSphericalHarmonic l m θ φ) (vecSphericalHarmonic l' m' θ φ)
  let f₃ : ℝ → ℝ → ℂ := fun θ φ ↦
    realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ
      (star (vecSphericalHarmonic l m θ φ) ⨯₃ vecSphericalHarmonic l' m' θ φ)
  let f₁c : ℝ → ℝ → ℂ := fun θ φ ↦
    star (scalarHarmonic3D l m (sphericalPt 1 θ φ)) *
      scalarHarmonic3D l' m' (sphericalPt 1 θ φ)
  let f₂c : ℝ → ℝ → ℂ := fun θ φ ↦
    hermitianDot (vecHarmonic3D l m (sphericalPt 1 θ φ))
      (vecHarmonic3D l' m' (sphericalPt 1 θ φ))
  let f₃c : ℝ → ℝ → ℂ := fun θ φ ↦
    realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ
      (star (vecHarmonic3D l m (sphericalPt 1 θ φ)) ⨯₃
        vecHarmonic3D l' m' (sphericalPt 1 θ φ))
  let e₁ : Vec3C := Matrix.vecMulVec (realToComplexVec (stdBasisR 0))
    (realToComplexVec (stdBasisR 0)) *ᵥ v
  let e₂ : Vec3C := (Matrix.vecMulVec (realToComplexVec (stdBasisR 1))
      (realToComplexVec (stdBasisR 1)) +
    Matrix.vecMulVec (realToComplexVec (stdBasisR 2))
      (realToComplexVec (stdBasisR 2))) *ᵥ v
  let e₃ : Vec3C := (Matrix.vecMulVec (realToComplexVec (stdBasisR 2))
      (realToComplexVec (stdBasisR 1)) -
    Matrix.vecMulVec (realToComplexVec (stdBasisR 1))
      (realToComplexVec (stdBasisR 2))) *ᵥ v
  have hexp (θ φ : ℝ) :
      (electrodynamicHarmonicSpherical l m θ φ)ᴴ *ᵥ
          (electrodynamicHarmonicSpherical l' m' θ φ *ᵥ v) =
        f₁ θ φ • e₁ + f₂ θ φ • e₂ + f₃ θ φ • e₃ := by
    rw [Matrix.mulVec_mulVec, electrodynamicHarmonicSpherical_eq_generalized,
      electrodynamicHarmonicSpherical_eq_generalized,
      conjTranspose_generalizedElectrodynamicHarmonic_mul, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  have hc1 : Continuous f₁c.uncurry := (continuous_star.comp (hcY l m)).mul (hcY l' m')
  have hc2 : Continuous f₂c.uncurry := by
    change Continuous (fun p : ℝ × ℝ ↦ hermitianDot (vecHarmonic3D l m (sphericalPt 1 p.1 p.2))
      (vecHarmonic3D l' m' (sphericalPt 1 p.1 p.2)))
    simp only [hermitianDot_def, Fin.sum_univ_three]
    have h1 := hcX l m; have h2 := hcX l' m'
    fun_prop
  have hc3 : Continuous f₃c.uncurry := by
    have her : Continuous (fun p : ℝ × ℝ ↦ realToComplexVec (colatUnitRadial p.1 p.2)) := by
      rw [continuous_pi_iff]; intro i
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, realToComplexVec_apply,
          colatUnitRadial_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_mul] <;>
        fun_prop
    change Continuous (fun p : ℝ × ℝ ↦ realToComplexVec (colatUnitRadial p.1 p.2) ⬝ᵥ
      (star (vecHarmonic3D l m (sphericalPt 1 p.1 p.2)) ⨯₃
        vecHarmonic3D l' m' (sphericalPt 1 p.1 p.2)))
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.star_apply]
    have h1 := hcX l m; have h2 := hcX l' m'
    fun_prop
  have heq1 : ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ : ℝ, f₁c θ φ = f₁ θ φ := fun θ hθ φ ↦ by
    simp [f₁c, f₁, scalarHarmonic3D_sphericalPt _ _ zero_lt_one (Set.Ioo_subset_Icc_self hθ) φ]
  have heq2 : ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ : ℝ, f₂c θ φ = f₂ θ φ := fun θ hθ φ ↦ by
    simp [f₂c, f₂, vecHarmonic3D_sphericalPt _ _ zero_lt_one hθ φ]
  have heq3 : ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ : ℝ, f₃c θ φ = f₃ θ φ := fun θ hθ φ ↦ by
    simp [f₃c, f₃, vecHarmonic3D_sphericalPt _ _ zero_lt_one hθ φ]
  have hphi_int : ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      IntervalIntegrable (f₁ θ) volume 0 (2 * π) ∧
        IntervalIntegrable (f₂ θ) volume 0 (2 * π) ∧
        IntervalIntegrable (f₃ θ) volume 0 (2 * π) := fun θ hθ ↦
    ⟨by rw [← funext (heq1 θ hθ)]
        exact (hc1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _,
     by rw [← funext (heq2 θ hθ)]
        exact (hc2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _,
     by rw [← funext (heq3 θ hθ)]
        exact (hc3.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _⟩
  refine ⟨fun θ hθ ↦ ?_, ?_⟩
  · obtain ⟨hi1, hi2, hi3⟩ := hphi_int θ hθ
    simp_rw [hexp]
    exact ((hi1.smul_continuousOn continuousOn_const).add
      (hi2.smul_continuousOn continuousOn_const)).add (hi3.smul_continuousOn continuousOn_const)
  · have hsin_c : Continuous (fun θ : ℝ ↦ (Real.sin θ : ℂ)) :=
      Complex.continuous_ofReal.comp Real.continuous_sin
    have hint_θ {g gc : ℝ → ℂ} (hc : Continuous gc)
        (heq : ∀ θ ∈ Set.Ioo (0 : ℝ) π, gc θ = g θ) : IntervalIntegrable g volume 0 π := by
      refine (hc.intervalIntegrable 0 π).congr_ae ?_
      change ∀ᵐ θ ∂volume.restrict (Set.uIoc 0 π), gc θ = g θ
      rw [Set.uIoc_of_le Real.pi_pos.le, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton π)] with θ hθπ hθ
      exact heq θ ⟨hθ.1, lt_of_le_of_ne hθ.2 hθπ⟩
    have hg1 := hint_θ ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hc1 0 (2 * π)).mul hsin_c) fun θ hθ ↦
      congr_arg (· * _) (intervalIntegral.integral_congr fun φ _ ↦ heq1 θ hθ φ)
    have hg2 := hint_θ ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hc2 0 (2 * π)).mul hsin_c) fun θ hθ ↦
      congr_arg (· * _) (intervalIntegral.integral_congr fun φ _ ↦ heq2 θ hθ φ)
    have hg3 := hint_θ ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hc3 0 (2 * π)).mul hsin_c) fun θ hθ ↦
      congr_arg (· * _) (intervalIntegral.integral_congr fun φ _ ↦ heq3 θ hθ φ)
    refine (((hg1.smul_continuousOn (continuousOn_const (c := e₁))).add
      (hg2.smul_continuousOn (continuousOn_const (c := e₂)))).add
      (hg3.smul_continuousOn (continuousOn_const (c := e₃)))).congr_ae ?_
    change ∀ᵐ θ ∂volume.restrict (Set.uIoc 0 π), _ = _
    rw [Set.uIoc_of_le Real.pi_pos.le, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton π)] with θ hθπ hθu
    have hθ : θ ∈ Set.Ioo (0 : ℝ) π := ⟨hθu.1, lt_of_le_of_ne hθu.2 hθπ⟩
    obtain ⟨hi1, hi2, hi3⟩ := hphi_int θ hθ
    simp_rw [hexp]
    rw [intervalIntegral.integral_add
        ((hi1.smul_continuousOn continuousOn_const).add (hi2.smul_continuousOn continuousOn_const))
        (hi3.smul_continuousOn continuousOn_const),
      intervalIntegral.integral_add
        (hi1.smul_continuousOn continuousOn_const) (hi2.smul_continuousOn continuousOn_const),
      intervalIntegral_smul_const_local, intervalIntegral_smul_const_local,
      intervalIntegral_smul_const_local, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    simp only [mul_comm (Real.sin θ : ℂ)]

private lemma mode_extraction_superposition_aux {Lmax l : ℕ} {m : ℤ} {r : ℝ}
    (hl : 1 ≤ l) (hl_max : l ≤ Lmax) (hm : |m| ≤ (l : ℤ)) (hr : 0 < r)
    (Ar Aθ Aφ : ℕ → ℤ → ℝ → ℂ) (hAr0 : ∀ m' : ℤ, Ar 0 m' r = 0) :
    ∫ θ' in (0 : ℝ)..π,
        (Real.sin θ' : ℂ) •
          ∫ φ' in (0 : ℝ)..(2 * π),
            (electrodynamicHarmonicSpherical l m θ' φ')ᴴ *ᵥ
              (∑ l' ∈ Finset.range (Lmax + 1), ∑ m' ∈ Finset.Icc (-(l' : ℤ)) (l' : ℤ),
                separatedField3D l' m' (Ar l' m') (Aθ l' m') (Aφ l' m')
                  (sphericalPt r θ' φ')) =
      ![Ar l m r, Aθ l m r, Aφ l m r] := by
  have hrange : Finset.range (Lmax + 1) = insert 0 (Finset.Icc 1 Lmax) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_zero (x : Vec3R) (hArx : ∀ m' : ℤ, Ar 0 m' (euclidNormR x) = 0) :
      (∑ m' ∈ Finset.Icc (-(0 : ℤ)) (0 : ℤ),
        separatedField3D 0 m' (Ar 0 m') (Aθ 0 m') (Aφ 0 m') x) = 0 := by
    refine Finset.sum_eq_zero fun m' _ ↦ ?_
    have hX0 : vecHarmonic3D 0 m' x = 0 := by simp [vecHarmonic3D_def]
    simp [separatedField3D_def, hArx m', hX0]
  let v (l' : ℕ) (m' : ℤ) : Vec3C := ![Ar l' m' r, Aθ l' m' r, Aφ l' m' r]
  have hae : ∀ᵐ θ' ∂volume, θ' ∈ Set.uIoc 0 π →
      (Real.sin θ' : ℂ) •
          (∫ φ' in (0 : ℝ)..(2 * π),
            (electrodynamicHarmonicSpherical l m θ' φ')ᴴ *ᵥ
              (∑ l' ∈ Finset.range (Lmax + 1), ∑ m' ∈ Finset.Icc (-(l' : ℤ)) (l' : ℤ),
                separatedField3D l' m' (Ar l' m') (Aθ l' m') (Aφ l' m')
                  (sphericalPt r θ' φ'))) =
        ∑ l' ∈ Finset.Icc 1 Lmax, ∑ m' ∈ Finset.Icc (-(l' : ℤ)) (l' : ℤ),
          (Real.sin θ' : ℂ) •
            ∫ φ' in (0 : ℝ)..(2 * π),
              (electrodynamicHarmonicSpherical l m θ' φ')ᴴ *ᵥ
                (electrodynamicHarmonicSpherical l' m' θ' φ' *ᵥ v l' m') := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton π)] with θ' hθ'π hθ'u
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ'u
    have hθ' : θ' ∈ Set.Ioo (0 : ℝ) π := ⟨hθ'u.1, lt_of_le_of_ne hθ'u.2 hθ'π⟩
    have hsum_eq (φ' : ℝ) :
        (electrodynamicHarmonicSpherical l m θ' φ')ᴴ *ᵥ
            (∑ l' ∈ Finset.range (Lmax + 1), ∑ m' ∈ Finset.Icc (-(l' : ℤ)) (l' : ℤ),
              separatedField3D l' m' (Ar l' m') (Aθ l' m') (Aφ l' m')
                (sphericalPt r θ' φ')) =
          ∑ l' ∈ Finset.Icc 1 Lmax, ∑ m' ∈ Finset.Icc (-(l' : ℤ)) (l' : ℤ),
            (electrodynamicHarmonicSpherical l m θ' φ')ᴴ *ᵥ
              (electrodynamicHarmonicSpherical l' m' θ' φ' *ᵥ v l' m') := by
      rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero,
        h0_zero _ (by simpa [euclidNormR_sphericalPt hr.le θ' φ'] using hAr0), zero_add,
        Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [separatedField3D_sphericalPt_spherical _ _ _ _ _ hr hθ' φ']
    simp_rw [hsum_eq]
    have hinner_int (l' : ℕ) :=
      intervalIntegral_finset_sum_local (Finset.Icc (-(l' : ℤ)) (l' : ℤ))
        (fun m' φ' ↦ (electrodynamicHarmonicSpherical l m θ' φ')ᴴ *ᵥ
          (electrodynamicHarmonicSpherical l' m' θ' φ' *ᵥ v l' m'))
        (a := 0) (b := 2 * π) fun m' _ ↦
          (intervalIntegrable_electrodynamicHarmonicSpherical_mulVec l l' m m' (v l' m')).1 θ' hθ'
    rw [(intervalIntegral_finset_sum_local (Finset.Icc 1 Lmax) _ fun l' _ ↦
        (hinner_int l').2).1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [(hinner_int l').1, Finset.smul_sum]
  have houter_inner (l' : ℕ) :=
    intervalIntegral_finset_sum_local (Finset.Icc (-(l' : ℤ)) (l' : ℤ))
      (fun m' θ' ↦ (Real.sin θ' : ℂ) •
        ∫ φ' in (0 : ℝ)..(2 * π),
          (electrodynamicHarmonicSpherical l m θ' φ')ᴴ *ᵥ
            (electrodynamicHarmonicSpherical l' m' θ' φ' *ᵥ v l' m'))
      (a := 0) (b := π) fun m' _ ↦
        (intervalIntegrable_electrodynamicHarmonicSpherical_mulVec l l' m m' (v l' m')).2
  rw [intervalIntegral.integral_congr_ae hae,
    (intervalIntegral_finset_sum_local (Finset.Icc 1 Lmax) _ fun l' _ ↦ (houter_inner l').2).1]
  have hterm (l' : ℕ) (hl' : l' ∈ Finset.Icc 1 Lmax) :
      (∫ θ' in (0 : ℝ)..π,
        ∑ m' ∈ Finset.Icc (-(l' : ℤ)) (l' : ℤ),
          (Real.sin θ' : ℂ) •
            ∫ φ' in (0 : ℝ)..(2 * π),
              (electrodynamicHarmonicSpherical l m θ' φ')ᴴ *ᵥ
                (electrodynamicHarmonicSpherical l' m' θ' φ' *ᵥ v l' m')) =
        if l = l' then v l m else 0 := by
    rw [(houter_inner l').1]
    have hm'_eval (m' : ℤ) (hm' : m' ∈ Finset.Icc (-(l' : ℤ)) (l' : ℤ)) :
        (∫ θ' in (0 : ℝ)..π,
          (Real.sin θ' : ℂ) •
            ∫ φ' in (0 : ℝ)..(2 * π),
              (electrodynamicHarmonicSpherical l m θ' φ')ᴴ *ᵥ
                (electrodynamicHarmonicSpherical l' m' θ' φ' *ᵥ v l' m')) =
          if (l, m) = (l', m') then v l' m' else 0 := by
      have hm'_abs : |m'| ≤ (l' : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hm')
      exact orthog_electrodynamicHarmonicSpherical_mulVec (Finset.mem_Icc.mp hl').1 hl hm'_abs hm
        (v l' m')
    rw [Finset.sum_congr rfl hm'_eval]
    rcases eq_or_ne l l' with rfl | hne
    · have hm_mem : m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ) := Finset.mem_Icc.mpr (abs_le.mp hm)
      simp [hm_mem]
    · simp [hne]
  rw [Finset.sum_congr rfl hterm]
  have hl_mem : l ∈ Finset.Icc 1 Lmax := Finset.mem_Icc.mpr ⟨hl, hl_max⟩
  simp [hl_mem, v]

/-- Mode extraction for the magnetic field (`main.tex` lines 533–541): integrating
$(F_{lm}^{\mathrm{sph}})^{\mathsf{H}} \mathbf{H}(r, \theta', \varphi') \sin\theta'$ over
$[0, \pi] \times [0, 2\pi]$ recovers the $(l, m)$ spherical-component radial profile
`![Hr, Hθ, Hφ]` for $1 \le l \le L_{\max}$, $|m| \le l$, and $r > 0$. -/
theorem mode_extraction_superpositionH {Lmax l : ℕ} {m : ℤ} {r : ℝ}
    (hl : 1 ≤ l) (hl_max : l ≤ Lmax) (hm : |m| ≤ (l : ℤ)) (hr : 0 < r)
    (k μ : ℂ) (f₁ f₂ : ℕ → ℝ → ℂ) (c₁_sph c₂_sph : ℕ → ℤ → Vec3C) :
    ∫ θ' in (0 : ℝ)..π,
        (Real.sin θ' : ℂ) •
          ∫ φ' in (0 : ℝ)..(2 * π),
            (electrodynamicHarmonicSpherical l m θ' φ')ᴴ *ᵥ
              generalMaxwellSuperpositionH Lmax k μ f₁ f₂ c₁_sph c₂_sph (sphericalPt r θ' φ') =
      ![partialWaveHr l k μ (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) r,
        partialWaveHθ (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) r,
        partialWaveHφ k μ (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) r] := by
  simp_rw [generalMaxwellSuperpositionH_def, partialWaveH_def]
  exact mode_extraction_superposition_aux hl hl_max hm hr
    (fun l' m' ↦ partialWaveHr l' k μ (f₁ l') (f₂ l') (c₁_sph l' m') (c₂_sph l' m'))
    (fun l' m' ↦ partialWaveHθ (f₁ l') (f₂ l') (c₁_sph l' m') (c₂_sph l' m'))
    (fun l' m' ↦ partialWaveHφ k μ (f₁ l') (f₂ l') (c₁_sph l' m') (c₂_sph l' m'))
    fun _ ↦ by simp [partialWaveHr_def]

/-- Mode extraction for the electric field (`main.tex` lines 533–541): integrating
$(F_{lm}^{\mathrm{sph}})^{\mathsf{H}} \mathbf{E}(r, \theta', \varphi') \sin\theta'$ over
$[0, \pi] \times [0, 2\pi]$ recovers the $(l, m)$ spherical-component radial profile
`![Er, Eθ, Eφ]` for $1 \le l \le L_{\max}$, $|m| \le l$, and $r > 0$. -/
theorem mode_extraction_superpositionE {Lmax l : ℕ} {m : ℤ} {r : ℝ}
    (hl : 1 ≤ l) (hl_max : l ≤ Lmax) (hm : |m| ≤ (l : ℤ)) (hr : 0 < r)
    (k ε : ℂ) (f₁ f₂ : ℕ → ℝ → ℂ) (c₁_sph c₂_sph : ℕ → ℤ → Vec3C) :
    ∫ θ' in (0 : ℝ)..π,
        (Real.sin θ' : ℂ) •
          ∫ φ' in (0 : ℝ)..(2 * π),
            (electrodynamicHarmonicSpherical l m θ' φ')ᴴ *ᵥ
              generalMaxwellSuperpositionE Lmax k ε f₁ f₂ c₁_sph c₂_sph (sphericalPt r θ' φ') =
      ![partialWaveEr l k ε (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) r,
        partialWaveEθ (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) r,
        partialWaveEφ k ε (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) r] := by
  simp_rw [generalMaxwellSuperpositionE_def, partialWaveE_def]
  exact mode_extraction_superposition_aux hl hl_max hm hr
    (fun l' m' ↦ partialWaveEr l' k ε (f₁ l') (f₂ l') (c₁_sph l' m') (c₂_sph l' m'))
    (fun l' m' ↦ partialWaveEθ (f₁ l') (f₂ l') (c₁_sph l' m') (c₂_sph l' m'))
    (fun l' m' ↦ partialWaveEφ k ε (f₁ l') (f₂ l') (c₁_sph l' m') (c₂_sph l' m'))
    fun _ ↦ by simp [partialWaveEr_def]

/-- Vector-frame form of mode extraction (`main.tex` lines 533–541): applying
`sphericalFrameMat θ φ` to the extracted spherical components recovers `radialPartialWave`
($V^l(r) W^l(r)$). -/
theorem mode_extraction_radialPartialWave {Lmax l : ℕ} {m : ℤ} {r : ℝ}
    (hl : 1 ≤ l) (hl_max : l ≤ Lmax) (hm : |m| ≤ (l : ℤ)) (hr : 0 < r)
    (k ε μ : ℂ) (f₁ f₂ : ℕ → ℝ → ℂ) (c₁_sph c₂_sph : ℕ → ℤ → Vec3C) (θ φ : ℝ) :
    (sphericalFrameMat θ φ *ᵥ
        (∫ θ' in (0 : ℝ)..π,
          (Real.sin θ' : ℂ) •
            ∫ φ' in (0 : ℝ)..(2 * π),
              (electrodynamicHarmonicSpherical l m θ' φ')ᴴ *ᵥ
                generalMaxwellSuperpositionH Lmax k μ f₁ f₂ c₁_sph c₂_sph
                  (sphericalPt r θ' φ')),
      sphericalFrameMat θ φ *ᵥ
        (∫ θ' in (0 : ℝ)..π,
          (Real.sin θ' : ℂ) •
            ∫ φ' in (0 : ℝ)..(2 * π),
              (electrodynamicHarmonicSpherical l m θ' φ')ᴴ *ᵥ
                generalMaxwellSuperpositionE Lmax k ε f₁ f₂ c₁_sph c₂_sph
                  (sphericalPt r θ' φ'))) =
      radialPartialWave l k ε μ (f₁ l) (f₂ l)
        (sphericalFrameMat θ φ *ᵥ c₁_sph l m)
        (sphericalFrameMat θ φ *ᵥ c₂_sph l m) θ φ r := by
  rw [mode_extraction_superpositionH hl hl_max hm hr,
    mode_extraction_superpositionE hl hl_max hm hr,
    ← radialSphericalVec_eq_sphericalFrameMat_mulVec,
    ← radialSphericalVec_eq_sphericalFrameMat_mulVec, radialPartialWave_sphericalFrame_eq]

/-- Counterexample showing why `1 ≤ l` is required in `mode_extraction_radialPartialWave`:
for $(l, m) = (0, 0)$ with $\mathbf{c}_1^{\mathrm{sph}} = (0, 1, 0)$ and $f_1(r) = j_0(r)$, the
left-hand side mode-extraction integral vanishes because `partialWaveH 0 0 = 0`, whereas
`radialPartialWave 0` has nonzero $\mathbf{e}_\theta$-component $j_0(1) = \sin 1 \ne 0$. -/
theorem mode_extraction_zero_ne_radialPartialWave :
    let f₁ : ℕ → ℝ → ℂ := fun l r ↦ Complex.sphericalBesselJ l (r : ℂ)
    let c₁_sph : ℕ → ℤ → Vec3C := fun _ _ ↦ ![0, 1, 0]
    (sphericalFrameMat 0 0 *ᵥ
      (∫ θ' in (0 : ℝ)..π,
        (Real.sin θ' : ℂ) •
          ∫ φ' in (0 : ℝ)..(2 * π),
            (electrodynamicHarmonicSpherical 0 0 θ' φ')ᴴ *ᵥ
              generalMaxwellSuperpositionH 0 1 1 f₁ 0 c₁_sph 0 (sphericalPt 1 θ' φ'))) ≠
      (radialPartialWave 0 1 1 1 (f₁ 0) 0
        (sphericalFrameMat 0 0 *ᵥ c₁_sph 0 0) 0 0 0 1).1 := by
  intro f₁ c₁_sph heq
  have hzero : generalMaxwellSuperpositionH 0 1 1 f₁ 0 c₁_sph 0 = 0 := by
    ext x i
    simp [generalMaxwellSuperpositionH_def, (partialWave_zero_eq_zero 0 1 1 1 _ 0 _ 0 x).1]
  rw [hzero] at heq
  simp only [Pi.zero_apply, Matrix.mulVec_zero, intervalIntegral.integral_zero, smul_zero] at heq
  have hRHS := congr_arg (fun v : Vec3C ↦ realToComplexVec (colatUnitTheta 0 0) ⬝ᵥ v) heq.symm
  have hwave := radialPartialWave_sphericalFrame_eq 0 1 1 1 (f₁ 0) 0 (c₁_sph 0 0) 0 0 0 1
  rw [Matrix.mulVec_zero] at hwave
  rw [hwave, radialSphericalVec_def] at hRHS
  simp only [dotProduct_zero, dotProduct_add, dotProduct_smul, realToComplexVec_dotProduct,
    colatUnitTheta_dot_colatUnitRadial, colatUnitTheta_dot_self, colatUnitTheta_dot_colatUnitPhi,
    Complex.ofReal_zero, Complex.ofReal_one, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero,
    partialWaveHθ_def, c₁_sph, f₁, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply]
    at hRHS
  have hj0 : Complex.sphericalBesselJ 0 1 = Complex.sin 1 := by
    rw [Complex.sphericalBesselJ_zero_eq one_ne_zero, div_one]
  rw [hj0] at hRHS
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hsin_c : Complex.sin (1 : ℂ) = ((Real.sin 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin]
  rw [hsin_c] at hRHS
  exact hsin_pos.ne' (Complex.ofReal_eq_zero.mp hRHS)

end ModeExtraction

/-! ### Section 2: Multipole Amplitudes and Free-Space Dipole Witness -/

section MultipolesAndWitness

/-- Setting $\mathbf{c}_1 = 0$ eliminates all $f_1$ dependence, leaving a pure $f_2$ partial wave
(`main.tex` lines 552–554). -/
theorem partialWave_c1_zero (l : ℕ) (m : ℤ) (k ε μ : ℂ) (f₁ f₂ : ℝ → ℂ)
    (c₂_sph : Vec3C) (x : Vec3R) :
    partialWaveH l m k μ f₁ f₂ 0 c₂_sph x = partialWaveH l m k μ f₂ 0 c₂_sph 0 x ∧
      partialWaveE l m k ε f₁ f₂ 0 c₂_sph x = partialWaveE l m k ε f₂ 0 c₂_sph 0 x := by
  constructor <;>
    (ext i; simp [partialWaveH_def, partialWaveE_def, separatedField3D_def, partialWaveHr_def,
      partialWaveHθ_def, partialWaveHφ_def, partialWaveEr_def, partialWaveEθ_def,
      partialWaveEφ_def])

/-- Setting $\mathbf{c}_2 = 0$ eliminates all $f_2$ dependence, leaving a pure $f_1$ partial wave
(`main.tex` lines 552–555). -/
theorem partialWave_c2_zero (l : ℕ) (m : ℤ) (k ε μ : ℂ) (f₁ f₂ : ℝ → ℂ)
    (c₁_sph : Vec3C) (x : Vec3R) :
    partialWaveH l m k μ f₁ f₂ c₁_sph 0 x = partialWaveH l m k μ f₁ 0 c₁_sph 0 x ∧
      partialWaveE l m k ε f₁ f₂ c₁_sph 0 x = partialWaveE l m k ε f₁ 0 c₁_sph 0 x := by
  constructor <;>
    (ext i; simp [partialWaveH_def, partialWaveE_def, separatedField3D_def, partialWaveHr_def,
      partialWaveHθ_def, partialWaveHφ_def, partialWaveEr_def, partialWaveEθ_def,
      partialWaveEφ_def])

/-- Electric multipole amplitude $a_E(l, m) = \mathbf{c}_1 \cdot \mathbf{e}_\theta$
(`main.tex` lines 557–558). -/
def electricMultipoleAmp (c₁_sph : Vec3C) : ℂ := c₁_sph 1

/-- Unfolding equation for `electricMultipoleAmp`. -/
theorem electricMultipoleAmp_def (c₁_sph : Vec3C) :
    electricMultipoleAmp c₁_sph = c₁_sph 1 := by rfl

/-- `electricMultipoleAmp` equals $\mathbf{e}_\theta(\theta, \varphi) \cdot \mathbf{c}_1$ where
$\mathbf{c}_1 = U(\theta, \varphi) \mathbf{c}_1^{\mathrm{sph}}$. -/
theorem electricMultipoleAmp_eq_dot_theta (c₁_sph : Vec3C) (θ φ : ℝ) :
    electricMultipoleAmp c₁_sph =
      realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ (sphericalFrameMat θ φ *ᵥ c₁_sph) := by
  rw [electricMultipoleAmp_def, sphericalFrameMat_mulVec]
  simp [dotProduct_add, dotProduct_smul, realToComplexVec_dotProduct]

/-- Magnetic multipole amplitude $a_M(l, m) = \mathbf{c}_1 \cdot \mathbf{e}_\varphi$
(`main.tex` lines 558–559). -/
def magneticMultipoleAmp (c₁_sph : Vec3C) : ℂ := c₁_sph 2

/-- Unfolding equation for `magneticMultipoleAmp`. -/
theorem magneticMultipoleAmp_def (c₁_sph : Vec3C) :
    magneticMultipoleAmp c₁_sph = c₁_sph 2 := by rfl

/-- `magneticMultipoleAmp` equals $\mathbf{e}_\varphi(\varphi) \cdot \mathbf{c}_1$ where
$\mathbf{c}_1 = U(\theta, \varphi) \mathbf{c}_1^{\mathrm{sph}}$. -/
theorem magneticMultipoleAmp_eq_dot_phi (c₁_sph : Vec3C) (θ φ : ℝ) :
    magneticMultipoleAmp c₁_sph =
      realToComplexVec (colatUnitPhi φ) ⬝ᵥ (sphericalFrameMat θ φ *ᵥ c₁_sph) := by
  rw [magneticMultipoleAmp_def, sphericalFrameMat_mulVec]
  simp [dotProduct_add, dotProduct_smul, realToComplexVec_dotProduct]

/-- Multipole decomposition for $\mathbf{c}_2 = 0$ (`main.tex` lines 555–560): any partial wave
with $\mathbf{c}_2 = 0$ decomposes linearly into an electric multipole of amplitude
`electricMultipoleAmp c₁_sph` ($a_E$) and a magnetic multipole of amplitude
`magneticMultipoleAmp c₁_sph` ($a_M$), independent of the longitudinal component `c₁_sph 0`. -/
theorem partialWave_multipole_decomposition (l : ℕ) (m : ℤ) (k ε μ : ℂ) (f₁ f₂ : ℝ → ℂ)
    (c₁_sph : Vec3C) (x : Vec3R) :
    partialWaveH l m k μ f₁ f₂ c₁_sph 0 x =
        electricMultipoleAmp c₁_sph • partialWaveH l m k μ f₁ 0 ![0, 1, 0] 0 x +
          magneticMultipoleAmp c₁_sph • partialWaveH l m k μ f₁ 0 ![0, 0, 1] 0 x ∧
      partialWaveE l m k ε f₁ f₂ c₁_sph 0 x =
        electricMultipoleAmp c₁_sph • partialWaveE l m k ε f₁ 0 ![0, 1, 0] 0 x +
          magneticMultipoleAmp c₁_sph • partialWaveE l m k ε f₁ 0 ![0, 0, 1] 0 x := by
  constructor <;>
    (ext i
     simp only [partialWaveH_def, partialWaveE_def, separatedField3D_def, partialWaveHr_def,
       partialWaveHθ_def, partialWaveHφ_def, partialWaveEr_def, partialWaveEθ_def,
       partialWaveEφ_def, electricMultipoleAmp_def, magneticMultipoleAmp_def,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
       Matrix.tail_cons, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
     ring)

/-- Concrete non-vacuity witness: the vacuum electric dipole mode ($l = 1$, $m = 0$, $\omega = 1$,
$\varepsilon = \mu = 1$, $f_1(r) = j_1(r)$, $\mathbf{c}_1^{\mathrm{sph}} = (0, 1, 0)$,
$\mathbf{c}_2^{\mathrm{sph}} = 0$) defines non-zero electric and magnetic fields on the open
nonempty domain $\Omega = \mathbb{R}^3 \setminus \{0\}$ satisfying both
`Electromagnetism.SatisfiesFreeSpaceMaxwell` and `Electromagnetism.SatisfiesMaxwellEquations`. -/
theorem exists_nontrivial_multipole_freeSpaceMaxwell :
    ∃ (Ω : Set Vec3R) (E H : Vec3R → Vec3C),
      Ω.Nonempty ∧ IsOpen Ω ∧ E ≠ 0 ∧ H ≠ 0 ∧
        Electromagnetism.SatisfiesFreeSpaceMaxwell Ω 1 E H ∧
        Electromagnetism.SatisfiesMaxwellEquations Ω
          (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 0 1 E H := by
  let Ω : Set Vec3R := {x : Vec3R | x ≠ 0}
  let f₁ : ℝ → ℂ := fun r ↦ Complex.sphericalBesselJ 1 (1 * ((1 : ℝ) : ℂ) * (r : ℂ))
  let f₂ : ℝ → ℂ := fun r ↦ sphericalBesselNeg 1 (1 * ((1 : ℝ) : ℂ) * (r : ℂ))
  let E : Vec3R → Vec3C := partialWaveE 1 0 ((1 : ℝ) : ℂ) 1 f₁ f₂ ![0, 1, 0] 0
  let H : Vec3R → Vec3C := partialWaveH 1 0 ((1 : ℝ) : ℂ) 1 f₁ f₂ ![0, 1, 0] 0
  have hne : Ω.Nonempty := ⟨![1, 0, 0], fun h ↦ by have h0 := congr_fun h 0; norm_num at h0⟩
  have hop : IsOpen Ω := isOpen_ne
  have hmax_iso : SatisfiesIsotropicMonochromaticMaxwell Ω ((1 : ℝ) : ℂ)
      (fun _ ↦ 1) (fun _ ↦ 1) E H := by
    refine partialWave_satisfiesIsotropicMonochromaticMaxwell 1 0 ![0, 1, 0] 0
      (by norm_num) one_ne_zero one_ne_zero fun r hr ↦ ?_
    have hnk : (1 : ℂ) * ((1 : ℝ) : ℂ) ≠ 0 := by norm_num
    have hn : (1 : ℂ) ^ 2 = 1 * 1 := by norm_num
    obtain ⟨hf₁, hdg₁⟩ := differentiableAt_sphericalBesselJ_scaled 1 hnk hr.ne'
    obtain ⟨hf₂, hdg₂⟩ := differentiableAt_sphericalBesselNeg_scaled 1 hnk hr.ne'
    exact ⟨hf₁, hf₂, hdg₁, hdg₂, isRadialRiccatiSolution_sphericalBesselJ 1 hn hnk hr.ne',
      isRadialRiccatiSolution_sphericalBesselNeg 1 hn hnk hr.ne'⟩
  have hfree : Electromagnetism.SatisfiesFreeSpaceMaxwell Ω 1 E H :=
    satisfiesIsotropicMonochromaticMaxwell_freeSpace_iff.mp hmax_iso
  have hmax : Electromagnetism.SatisfiesMaxwellEquations Ω
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 0 1 E H :=
    satisfiesIsotropicMonochromaticMaxwell_maxwellEquations_freeSpace_iff.mp hmax_iso
  have hj1_ne : Complex.sphericalBesselJ 1 ((π / 2 : ℝ) : ℂ) ≠ 0 := by
    intro hj0
    have hsq := Complex.sq_mul_sphericalBesselJ_one_eq ((π / 2 : ℝ) : ℂ)
    rw [hj0, mul_zero, ← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi_div_two,
      Real.cos_pi_div_two] at hsq
    norm_num at hsq
  have hH_exists : ∃ x ∈ Ω, H x ≠ 0 := by
    by_contra! hH_zero
    let r₀ : ℝ := π / 2
    have hr₀ : 0 < r₀ := by positivity
    let v₀ : Vec3C := ![partialWaveHr 1 ((1 : ℝ) : ℂ) 1 f₁ f₂ ![0, 1, 0] 0 r₀,
      partialWaveHθ f₁ f₂ ![0, 1, 0] 0 r₀,
      partialWaveHφ ((1 : ℝ) : ℂ) 1 f₁ f₂ ![0, 1, 0] 0 r₀]
    have horth := orthog_electrodynamicHarmonicSpherical_mulVec
      (l := 1) (l' := 1) (m := 0) (m' := 0) le_rfl le_rfl (by norm_num) (by norm_num) v₀
    simp only [↓reduceIte] at horth
    have hint_zero : (∫ θ' in (0 : ℝ)..π,
        (Real.sin θ' : ℂ) •
          ∫ φ' in (0 : ℝ)..(2 * π),
            (electrodynamicHarmonicSpherical 1 0 θ' φ')ᴴ *ᵥ
              (electrodynamicHarmonicSpherical 1 0 θ' φ' *ᵥ v₀)) = 0 := by
      have hae : ∀ᵐ θ' ∂volume, θ' ∈ Set.uIoc 0 π →
          (Real.sin θ' : ℂ) •
              (∫ φ' in (0 : ℝ)..(2 * π),
                (electrodynamicHarmonicSpherical 1 0 θ' φ')ᴴ *ᵥ
                  (electrodynamicHarmonicSpherical 1 0 θ' φ' *ᵥ v₀)) = 0 := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton π)] with θ' hθ'π hθ'u
        rw [Set.uIoc_of_le Real.pi_pos.le] at hθ'u
        have hθ' : θ' ∈ Set.Ioo (0 : ℝ) π := ⟨hθ'u.1, lt_of_le_of_ne hθ'u.2 hθ'π⟩
        have hφ_zero : ∀ φ' : ℝ,
            (electrodynamicHarmonicSpherical 1 0 θ' φ')ᴴ *ᵥ
              (electrodynamicHarmonicSpherical 1 0 θ' φ' *ᵥ v₀) = 0 := fun φ' ↦ by
          have hpt := (partialWave_sphericalPt_spherical 1 0 ((1 : ℝ) : ℂ) 1 1 f₁ f₂
            ![0, 1, 0] 0 hr₀ hθ' φ').1
          change H (sphericalPt r₀ θ' φ') = _ at hpt
          rw [← hpt, hH_zero _ (sphericalPt_ne_zero hr₀ θ' φ'), Matrix.mulVec_zero]
        simp [hφ_zero]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    rw [horth] at hint_zero
    have hv1 := congr_fun hint_zero 1
    simp only [v₀, partialWaveHθ_def, f₁, r₀, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.zero_apply, mul_one, mul_zero, add_zero, Complex.ofReal_one, one_mul] at hv1
    exact hj1_ne hv1
  obtain ⟨x₀, hx₀, hHx₀⟩ := hH_exists
  have hH_ne : H ≠ 0 := fun h0 ↦ hHx₀ (by simp [h0])
  have hE_ne : E ≠ 0 := by
    intro h0
    have hcurl := ((satisfiesIsotropicMonochromaticMaxwell_iff _ _ _ _ _ _).mp hmax_iso x₀ hx₀).1
    rw [h0, Electromagnetism.curl3DC_zero] at hcurl
    simp only [Complex.ofReal_one, mul_one] at hcurl
    exact hHx₀ (smul_eq_zero.mp hcurl.symm |>.resolve_left Complex.I_ne_zero)
  exact ⟨Ω, E, H, hne, hop, hE_ne, hH_ne, hfree, hmax⟩

end MultipolesAndWitness

end Papers.arxiv_0803_4093
