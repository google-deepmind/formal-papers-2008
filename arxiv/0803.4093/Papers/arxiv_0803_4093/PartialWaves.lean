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

public import Papers.arxiv_0803_4093.MaxwellSeparation

/-!
# Partial Waves and Bessel/Hankel Superpositions for Maxwell's Equations

Formalizes the three-dimensional partial-wave solutions `(partialWaveH, partialWaveE)` and
finite multipole superpositions `(generalMaxwellSuperpositionH, generalMaxwellSuperpositionE)`
from Sections 4–5 of Andrey Novitsky, *"Electrodynamic spherical harmonic"* (`arXiv:0803.4093v1`),
proving that any finite superposition built from radial Riccati-Bessel solutions (and in
particular the spherical Bessel pair $(j_l, j_{-l-1})$ and spherical Hankel pair
$(h_l^{(1)}, h_l^{(2)})$) satisfies `Electromagnetism.SatisfiesComplexMaxwellEquations` on
$\mathbb{R}^3 \setminus \{0\}$.

## Main declarations

* `partialWaveHθ`, `partialWaveHφ`, `partialWaveEθ`, `partialWaveEφ`, `partialWaveHr`,
  `partialWaveEr`, `radialPartialWave_sphericalFrame_eq` — pure-radial spherical partial-wave
  components and agreement with `radialPartialWave`.
* `partialWaveH`, `partialWaveE`, `partialWave_sphericalPt`, `partialWave_sphericalPt_spherical`,
  `partialWave_zero_eq_zero`, `partialWave_satisfiesIsotropicMonochromaticMaxwell` — single
  partial-wave fields and Maxwell solution theorem.
* `generalMaxwellSuperpositionH`, `generalMaxwellSuperpositionE`,
  `generalMaxwellSuperposition_satisfiesIsotropicMonochromaticMaxwell`,
  `besselSuperposition_satisfiesComplexMaxwellEquations`,
  `hankelSuperposition_satisfiesComplexMaxwellEquations` — finite partial-wave superposition
  (Eq. (43)) in spherical Bessel and Hankel bases.

## Source correspondence

* `main.tex` (`arXiv:0803.4093v1`, Sections 4–5, lines 475–525):
  - Eq. (41), (42), (35):
    `partialWaveHθ`–`partialWaveEr`, `radialPartialWave_sphericalFrame_eq`.
  - Eq. (43): `partialWaveH`, `partialWaveE`, `generalMaxwellSuperpositionH`,
    `generalMaxwellSuperpositionE`, `besselSuperposition_satisfiesComplexMaxwellEquations`,
    `hankelSuperposition_satisfiesComplexMaxwellEquations`.

## Formalization Notes

* In `main.tex` eq. (43) (lines 518–525), the sum starts at $l = 0$ with amplitude
  vectors $\mathbf{c}_{1,2}^l$ indexed only by $l$. For $l = 0$ the 3D partial wave vanishes
  identically (`partialWave_zero_eq_zero`), and in general the spherical-frame amplitude vectors
  depend on both $(l, m)$.
-/

public section

namespace Papers.arxiv_0803_4093

open Complex Electromagnetism Geometry.Sphere Matrix TauCeti
open scoped Matrix Real Topology

/-! ### Section 1: Pure-Radial Partial-Wave Components and Single-Mode Maxwell Solutions -/

section PartialWaveComponents

private lemma vecMulVec_mulVec_local (a b v : Vec3C) :
    Matrix.vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_three]; ring

/-- Pure-radial colatitude magnetic component $H_\theta^l(r) = f_1(r) c_{1\theta} +
f_2(r) c_{2\theta}$ (`main.tex` lines 477–482 and Eq. (42)). -/
noncomputable def partialWaveHθ (f₁ f₂ : ℝ → ℂ) (c₁_sph c₂_sph : Vec3C) (r : ℝ) : ℂ :=
  f₁ r * c₁_sph 1 + f₂ r * c₂_sph 1

/-- Unfolding equation for `partialWaveHθ`. -/
theorem partialWaveHθ_def (f₁ f₂ : ℝ → ℂ) (c₁_sph c₂_sph : Vec3C) (r : ℝ) :
    partialWaveHθ f₁ f₂ c₁_sph c₂_sph r = f₁ r * c₁_sph 1 + f₂ r * c₂_sph 1 := by rfl

/-- Pure-radial azimuthal magnetic component
$H_\varphi^l(r) = -\frac{\mathrm{i}}{\mu k r} \left(\frac{\mathrm{d}(r f_1)}{\mathrm{d}r}
c_{1\varphi} + \frac{\mathrm{d}(r f_2)}{\mathrm{d}r} c_{2\varphi}\right)$ (Eq. (40)). -/
noncomputable def partialWaveHφ (k μ : ℂ) (f₁ f₂ : ℝ → ℂ) (c₁_sph c₂_sph : Vec3C) (r : ℝ) : ℂ :=
  -(Complex.I / (μ * k * (r : ℂ))) *
    (deriv (fun s : ℝ ↦ (s : ℂ) * f₁ s) r * c₁_sph 2 +
      deriv (fun s : ℝ ↦ (s : ℂ) * f₂ s) r * c₂_sph 2)

/-- Unfolding equation for `partialWaveHφ`. -/
theorem partialWaveHφ_def (k μ : ℂ) (f₁ f₂ : ℝ → ℂ) (c₁_sph c₂_sph : Vec3C) (r : ℝ) :
    partialWaveHφ k μ f₁ f₂ c₁_sph c₂_sph r =
      -(Complex.I / (μ * k * (r : ℂ))) *
        (deriv (fun s : ℝ ↦ (s : ℂ) * f₁ s) r * c₁_sph 2 +
          deriv (fun s : ℝ ↦ (s : ℂ) * f₂ s) r * c₂_sph 2) := by rfl

/-- Pure-radial colatitude electric component $E_\theta^l(r) = f_1(r) c_{1\varphi} +
f_2(r) c_{2\varphi}$ (`main.tex` lines 477–482 and Eq. (42)). -/
noncomputable def partialWaveEθ (f₁ f₂ : ℝ → ℂ) (c₁_sph c₂_sph : Vec3C) (r : ℝ) : ℂ :=
  f₁ r * c₁_sph 2 + f₂ r * c₂_sph 2

/-- Unfolding equation for `partialWaveEθ`. -/
theorem partialWaveEθ_def (f₁ f₂ : ℝ → ℂ) (c₁_sph c₂_sph : Vec3C) (r : ℝ) :
    partialWaveEθ f₁ f₂ c₁_sph c₂_sph r = f₁ r * c₁_sph 2 + f₂ r * c₂_sph 2 := by rfl

/-- Pure-radial azimuthal electric component
$E_\varphi^l(r) = \frac{\mathrm{i}}{\varepsilon k r} \left(\frac{\mathrm{d}(r f_1)}{\mathrm{d}r}
c_{1\theta} + \frac{\mathrm{d}(r f_2)}{\mathrm{d}r} c_{2\theta}\right)$ (Eq. (40)). -/
noncomputable def partialWaveEφ (k ε : ℂ) (f₁ f₂ : ℝ → ℂ) (c₁_sph c₂_sph : Vec3C) (r : ℝ) : ℂ :=
  (Complex.I / (ε * k * (r : ℂ))) *
    (deriv (fun s : ℝ ↦ (s : ℂ) * f₁ s) r * c₁_sph 1 +
      deriv (fun s : ℝ ↦ (s : ℂ) * f₂ s) r * c₂_sph 1)

/-- Unfolding equation for `partialWaveEφ`. -/
theorem partialWaveEφ_def (k ε : ℂ) (f₁ f₂ : ℝ → ℂ) (c₁_sph c₂_sph : Vec3C) (r : ℝ) :
    partialWaveEφ k ε f₁ f₂ c₁_sph c₂_sph r =
      (Complex.I / (ε * k * (r : ℂ))) *
        (deriv (fun s : ℝ ↦ (s : ℂ) * f₁ s) r * c₁_sph 1 +
          deriv (fun s : ℝ ↦ (s : ℂ) * f₂ s) r * c₂_sph 1) := by rfl

/-- Pure-radial longitudinal magnetic component
$H_r^l(r) = \frac{\sqrt{l(l+1)}}{\mu k r} E_\theta^l(r)$ (Eq. (35)). -/
noncomputable def partialWaveHr (l : ℕ) (k μ : ℂ) (f₁ f₂ : ℝ → ℂ)
    (c₁_sph c₂_sph : Vec3C) (r : ℝ) : ℂ :=
  (((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (μ * k * (r : ℂ))) *
    partialWaveEθ f₁ f₂ c₁_sph c₂_sph r

/-- Unfolding equation for `partialWaveHr`. -/
theorem partialWaveHr_def (l : ℕ) (k μ : ℂ) (f₁ f₂ : ℝ → ℂ) (c₁_sph c₂_sph : Vec3C) (r : ℝ) :
    partialWaveHr l k μ f₁ f₂ c₁_sph c₂_sph r =
      (((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (μ * k * (r : ℂ))) *
        partialWaveEθ f₁ f₂ c₁_sph c₂_sph r := by rfl

/-- Pure-radial longitudinal electric component
$E_r^l(r) = -\frac{\sqrt{l(l+1)}}{\varepsilon k r} H_\theta^l(r)$ (Eq. (35)). -/
noncomputable def partialWaveEr (l : ℕ) (k ε : ℂ) (f₁ f₂ : ℝ → ℂ)
    (c₁_sph c₂_sph : Vec3C) (r : ℝ) : ℂ :=
  -(((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (ε * k * (r : ℂ))) *
    partialWaveHθ f₁ f₂ c₁_sph c₂_sph r

/-- Unfolding equation for `partialWaveEr`. -/
theorem partialWaveEr_def (l : ℕ) (k ε : ℂ) (f₁ f₂ : ℝ → ℂ) (c₁_sph c₂_sph : Vec3C) (r : ℝ) :
    partialWaveEr l k ε f₁ f₂ c₁_sph c₂_sph r =
      -(((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (ε * k * (r : ℂ))) *
        partialWaveHθ f₁ f₂ c₁_sph c₂_sph r := by rfl

/-- When the amplitude vectors $\mathbf{c}_1, \mathbf{c}_2$ have constant spherical-frame
coordinates `c₁_sph`, `c₂_sph`, `radialPartialWave` has angle-independent radial component
profiles `(partialWaveHr, partialWaveHθ, partialWaveHφ)` and
`(partialWaveEr, partialWaveEθ, partialWaveEφ)`. -/
theorem radialPartialWave_sphericalFrame_eq (l : ℕ) (k ε μ : ℂ) (f₁ f₂ : ℝ → ℂ)
    (c₁_sph c₂_sph : Vec3C) (θ φ r : ℝ) :
    radialPartialWave l k ε μ f₁ f₂
        (sphericalFrameMat θ φ *ᵥ c₁_sph) (sphericalFrameMat θ φ *ᵥ c₂_sph) θ φ r =
      (radialSphericalVec (partialWaveHr l k μ f₁ f₂ c₁_sph c₂_sph)
          (partialWaveHθ f₁ f₂ c₁_sph c₂_sph)
          (partialWaveHφ k μ f₁ f₂ c₁_sph c₂_sph) θ φ r,
        radialSphericalVec (partialWaveEr l k ε f₁ f₂ c₁_sph c₂_sph)
          (partialWaveEθ f₁ f₂ c₁_sph c₂_sph)
          (partialWaveEφ k ε f₁ f₂ c₁_sph c₂_sph) θ φ r) := by
  have hθ_dot (c : Vec3C) :
      realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ (sphericalFrameMat θ φ *ᵥ c) = c 1 := by
    rw [sphericalFrameMat_mulVec]
    simp [dotProduct_add, dotProduct_smul, realToComplexVec_dotProduct]
  have hφ_dot (c : Vec3C) :
      realToComplexVec (colatUnitPhi φ) ⬝ᵥ (sphericalFrameMat θ φ *ᵥ c) = c 2 := by
    rw [sphericalFrameMat_mulVec]
    simp [dotProduct_add, dotProduct_smul, realToComplexVec_dotProduct]
  have hW : transverseWaveW k ε μ f₁ f₂
        (sphericalFrameMat θ φ *ᵥ c₁_sph) (sphericalFrameMat θ φ *ᵥ c₂_sph) θ φ r =
      (partialWaveHθ f₁ f₂ c₁_sph c₂_sph r • realToComplexVec (colatUnitTheta θ φ) +
          partialWaveHφ k μ f₁ f₂ c₁_sph c₂_sph r • realToComplexVec (colatUnitPhi φ),
        partialWaveEθ f₁ f₂ c₁_sph c₂_sph r • realToComplexVec (colatUnitTheta θ φ) +
          partialWaveEφ k ε f₁ f₂ c₁_sph c₂_sph r • realToComplexVec (colatUnitPhi φ)) := by
    rw [transverseWaveW_def, etaTensor_def, etaTensor_def, zetaTensor_def, zetaTensor_def]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_local,
      hθ_dot, hφ_dot, smul_smul, partialWaveHθ_def, partialWaveHφ_def, partialWaveEθ_def,
      partialWaveEφ_def]
    refine Prod.ext (by ext i; simp [Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring)
      (by ext i; simp [Pi.add_apply, smul_eq_mul]; ring)
  rw [radialPartialWave_def, hW, longitudinalLiftV_eq]
  simp only [dotProduct_add, dotProduct_smul, realToComplexVec_dotProduct, colatUnitTheta_dot_self,
    colatUnitTheta_dot_colatUnitPhi, Complex.ofReal_one, Complex.ofReal_zero, smul_eq_mul,
    mul_one, mul_zero, add_zero, radialSphericalVec_def, partialWaveHr_def, partialWaveEr_def]
  refine Prod.ext (by ext i; simp [Pi.add_apply, smul_eq_mul]; ring)
    (by ext i; simp [Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring)

/-- Single partial-wave 3D magnetic field $\mathbf{H}_{lm}(\mathbf{x})$ (Eq. (43)). -/
noncomputable def partialWaveH (l : ℕ) (m : ℤ) (k μ : ℂ) (f₁ f₂ : ℝ → ℂ)
    (c₁_sph c₂_sph : Vec3C) (x : Vec3R) : Vec3C :=
  separatedField3D l m
    (partialWaveHr l k μ f₁ f₂ c₁_sph c₂_sph)
    (partialWaveHθ f₁ f₂ c₁_sph c₂_sph)
    (partialWaveHφ k μ f₁ f₂ c₁_sph c₂_sph) x

/-- Unfolding equation for `partialWaveH`. -/
theorem partialWaveH_def (l : ℕ) (m : ℤ) (k μ : ℂ) (f₁ f₂ : ℝ → ℂ)
    (c₁_sph c₂_sph : Vec3C) (x : Vec3R) :
    partialWaveH l m k μ f₁ f₂ c₁_sph c₂_sph x =
      separatedField3D l m
        (partialWaveHr l k μ f₁ f₂ c₁_sph c₂_sph)
        (partialWaveHθ f₁ f₂ c₁_sph c₂_sph)
        (partialWaveHφ k μ f₁ f₂ c₁_sph c₂_sph) x := by rfl

/-- Single partial-wave 3D electric field $\mathbf{E}_{lm}(\mathbf{x})$ (Eq. (43)). -/
noncomputable def partialWaveE (l : ℕ) (m : ℤ) (k ε : ℂ) (f₁ f₂ : ℝ → ℂ)
    (c₁_sph c₂_sph : Vec3C) (x : Vec3R) : Vec3C :=
  separatedField3D l m
    (partialWaveEr l k ε f₁ f₂ c₁_sph c₂_sph)
    (partialWaveEθ f₁ f₂ c₁_sph c₂_sph)
    (partialWaveEφ k ε f₁ f₂ c₁_sph c₂_sph) x

/-- Unfolding equation for `partialWaveE`. -/
theorem partialWaveE_def (l : ℕ) (m : ℤ) (k ε : ℂ) (f₁ f₂ : ℝ → ℂ)
    (c₁_sph c₂_sph : Vec3C) (x : Vec3R) :
    partialWaveE l m k ε f₁ f₂ c₁_sph c₂_sph x =
      separatedField3D l m
        (partialWaveEr l k ε f₁ f₂ c₁_sph c₂_sph)
        (partialWaveEθ f₁ f₂ c₁_sph c₂_sph)
        (partialWaveEφ k ε f₁ f₂ c₁_sph c₂_sph) x := by rfl

/-- Evaluation of `(partialWaveH, partialWaveE)` at `sphericalPt r θ φ` ($r > 0$,
$\theta \in (0, \pi)$) matches the separated partial-wave summand
$F_{lm}(\theta, \varphi) V^l(r) W^l(r)$ of Eq. (43). -/
theorem partialWave_sphericalPt (l : ℕ) (m : ℤ) (k ε μ : ℂ) (f₁ f₂ : ℝ → ℂ)
    (c₁_sph c₂_sph : Vec3C) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    (partialWaveH l m k μ f₁ f₂ c₁_sph c₂_sph (sphericalPt r θ φ),
      partialWaveE l m k ε f₁ f₂ c₁_sph c₂_sph (sphericalPt r θ φ)) =
      (electrodynamicHarmonic l m θ φ *ᵥ
          (radialPartialWave l k ε μ f₁ f₂
            (sphericalFrameMat θ φ *ᵥ c₁_sph) (sphericalFrameMat θ φ *ᵥ c₂_sph) θ φ r).1,
        electrodynamicHarmonic l m θ φ *ᵥ
          (radialPartialWave l k ε μ f₁ f₂
            (sphericalFrameMat θ φ *ᵥ c₁_sph) (sphericalFrameMat θ φ *ᵥ c₂_sph) θ φ r).2) := by
  rw [partialWaveH_def, partialWaveE_def, separatedField3D_sphericalPt _ _ _ _ _ hr hθ,
    separatedField3D_sphericalPt _ _ _ _ _ hr hθ, radialPartialWave_sphericalFrame_eq]

/-- Spherical-component evaluation of `(partialWaveH, partialWaveE)` at `sphericalPt r θ φ`. -/
theorem partialWave_sphericalPt_spherical (l : ℕ) (m : ℤ) (k ε μ : ℂ) (f₁ f₂ : ℝ → ℂ)
    (c₁_sph c₂_sph : Vec3C) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    partialWaveH l m k μ f₁ f₂ c₁_sph c₂_sph (sphericalPt r θ φ) =
        electrodynamicHarmonicSpherical l m θ φ *ᵥ
          ![partialWaveHr l k μ f₁ f₂ c₁_sph c₂_sph r,
            partialWaveHθ f₁ f₂ c₁_sph c₂_sph r,
            partialWaveHφ k μ f₁ f₂ c₁_sph c₂_sph r] ∧
      partialWaveE l m k ε f₁ f₂ c₁_sph c₂_sph (sphericalPt r θ φ) =
        electrodynamicHarmonicSpherical l m θ φ *ᵥ
          ![partialWaveEr l k ε f₁ f₂ c₁_sph c₂_sph r,
            partialWaveEθ f₁ f₂ c₁_sph c₂_sph r,
            partialWaveEφ k ε f₁ f₂ c₁_sph c₂_sph r] :=
  ⟨separatedField3D_sphericalPt_spherical _ _ _ _ _ hr hθ φ,
    separatedField3D_sphericalPt_spherical _ _ _ _ _ hr hθ φ⟩

/-- Monopole ($l = 0$) partial waves vanish identically on $\mathbb{R}^3$ because both
`vecHarmonic3D 0 m` and the longitudinal lift factor $\sqrt{l(l+1)}$ vanish at $l = 0$. -/
theorem partialWave_zero_eq_zero (m : ℤ) (k ε μ : ℂ) (f₁ f₂ : ℝ → ℂ)
    (c₁_sph c₂_sph : Vec3C) (x : Vec3R) :
    partialWaveH 0 m k μ f₁ f₂ c₁_sph c₂_sph x = 0 ∧
      partialWaveE 0 m k ε f₁ f₂ c₁_sph c₂_sph x = 0 := by
  have hX0 : vecHarmonic3D 0 m x = 0 := by simp [vecHarmonic3D_def]
  simp [partialWaveH_def, partialWaveE_def, separatedField3D_def, partialWaveHr_def,
    partialWaveEr_def, hX0]

private lemma differentiableAt_of_radialSphericalVec {A₁ A₂ A₃ : ℝ → ℂ} {r : ℝ}
    (h : DifferentiableAt ℝ (radialSphericalVec A₁ A₂ A₃ 0 0) r) :
    DifferentiableAt ℝ A₁ r ∧ DifferentiableAt ℝ A₂ r ∧ DifferentiableAt ℝ A₃ r := by
  have hdot (u : Vec3C) :
      DifferentiableAt ℝ (fun s ↦ u ⬝ᵥ radialSphericalVec A₁ A₂ A₃ 0 0 s) r := by
    have hi := differentiableAt_pi.mp h
    rw [show (fun s ↦ u ⬝ᵥ radialSphericalVec A₁ A₂ A₃ 0 0 s) =
        fun s ↦ (u 0 * radialSphericalVec A₁ A₂ A₃ 0 0 s 0 +
          u 1 * radialSphericalVec A₁ A₂ A₃ 0 0 s 1) +
          u 2 * radialSphericalVec A₁ A₂ A₃ 0 0 s 2 by
      ext s; simp [dotProduct, Fin.sum_univ_three]]
    exact (((hi 0).const_mul _).fun_add ((hi 1).const_mul _)).fun_add ((hi 2).const_mul _)
  have h1 : (fun s ↦ realToComplexVec (colatUnitRadial 0 0) ⬝ᵥ
      radialSphericalVec A₁ A₂ A₃ 0 0 s) = A₁ := by
    ext s
    simp [radialSphericalVec_def, dotProduct_add, dotProduct_smul, realToComplexVec_dotProduct]
  have h2 : (fun s ↦ realToComplexVec (colatUnitTheta 0 0) ⬝ᵥ
      radialSphericalVec A₁ A₂ A₃ 0 0 s) = A₂ := by
    ext s
    simp [radialSphericalVec_def, dotProduct_add, dotProduct_smul, realToComplexVec_dotProduct]
  have h3 : (fun s ↦ realToComplexVec (colatUnitPhi 0) ⬝ᵥ
      radialSphericalVec A₁ A₂ A₃ 0 0 s) = A₃ := by
    ext s
    simp [radialSphericalVec_def, dotProduct_add, dotProduct_smul, realToComplexVec_dotProduct]
  exact ⟨h1 ▸ hdot _, h2 ▸ hdot _, h3 ▸ hdot _⟩

private lemma partialWave_diff_and_ode (l : ℕ) {k ε μ : ℂ} {f₁ f₂ : ℝ → ℂ}
    (c₁_sph c₂_sph : Vec3C) {r : ℝ} (hk : k ≠ 0) (hε : ε ≠ 0) (hμ : μ ≠ 0) (hr : 0 < r)
    (hf₁ : DifferentiableAt ℝ f₁ r) (hf₂ : DifferentiableAt ℝ f₂ r)
    (hdg₁ : DifferentiableAt ℝ (deriv fun s : ℝ ↦ (s : ℂ) * f₁ s) r)
    (hdg₂ : DifferentiableAt ℝ (deriv fun s : ℝ ↦ (s : ℂ) * f₂ s) r)
    (hsol₁ : IsRadialRiccatiSolution l k ε μ f₁ r)
    (hsol₂ : IsRadialRiccatiSolution l k ε μ f₂ r) :
    (DifferentiableAt ℝ (partialWaveEr l k ε f₁ f₂ c₁_sph c₂_sph) r ∧
      DifferentiableAt ℝ (partialWaveEθ f₁ f₂ c₁_sph c₂_sph) r ∧
      DifferentiableAt ℝ (partialWaveEφ k ε f₁ f₂ c₁_sph c₂_sph) r ∧
      DifferentiableAt ℝ (partialWaveHr l k μ f₁ f₂ c₁_sph c₂_sph) r ∧
      DifferentiableAt ℝ (partialWaveHθ f₁ f₂ c₁_sph c₂_sph) r ∧
      DifferentiableAt ℝ (partialWaveHφ k μ f₁ f₂ c₁_sph c₂_sph) r) ∧
      IsRadialMaxwellPair l k (fun _ ↦ ε) (fun _ ↦ μ) 0 0
        (radialSphericalVec (partialWaveEr l k ε f₁ f₂ c₁_sph c₂_sph)
          (partialWaveEθ f₁ f₂ c₁_sph c₂_sph) (partialWaveEφ k ε f₁ f₂ c₁_sph c₂_sph) 0 0)
        (radialSphericalVec (partialWaveHr l k μ f₁ f₂ c₁_sph c₂_sph)
          (partialWaveHθ f₁ f₂ c₁_sph c₂_sph) (partialWaveHφ k μ f₁ f₂ c₁_sph c₂_sph) 0 0) r := by
  have hrec := reconstruction_longitudinalLiftV_transverseWaveW l
    (sphericalFrameMat 0 0 *ᵥ c₁_sph) (sphericalFrameMat 0 0 *ᵥ c₂_sph) 0 0
    hk hε hμ hr.ne' hf₁ hf₂ hdg₁ hdg₂ hsol₁ hsol₂
  have hE_eq : (fun s ↦ (radialPartialWave l k ε μ f₁ f₂
      (sphericalFrameMat 0 0 *ᵥ c₁_sph) (sphericalFrameMat 0 0 *ᵥ c₂_sph) 0 0 s).2) =
      radialSphericalVec (partialWaveEr l k ε f₁ f₂ c₁_sph c₂_sph)
        (partialWaveEθ f₁ f₂ c₁_sph c₂_sph) (partialWaveEφ k ε f₁ f₂ c₁_sph c₂_sph) 0 0 := by
    ext s i; rw [radialPartialWave_sphericalFrame_eq]
  have hH_eq : (fun s ↦ (radialPartialWave l k ε μ f₁ f₂
      (sphericalFrameMat 0 0 *ᵥ c₁_sph) (sphericalFrameMat 0 0 *ᵥ c₂_sph) 0 0 s).1) =
      radialSphericalVec (partialWaveHr l k μ f₁ f₂ c₁_sph c₂_sph)
        (partialWaveHθ f₁ f₂ c₁_sph c₂_sph) (partialWaveHφ k μ f₁ f₂ c₁_sph c₂_sph) 0 0 := by
    ext s i; rw [radialPartialWave_sphericalFrame_eq]
  obtain ⟨hEr, hEθ, hEφ⟩ := differentiableAt_of_radialSphericalVec (hE_eq ▸ hrec.1.1)
  obtain ⟨hHr, hHθ, hHφ⟩ := differentiableAt_of_radialSphericalVec (hH_eq ▸ hrec.1.2)
  exact ⟨⟨hEr, hEθ, hEφ, hHr, hHθ, hHφ⟩, by simpa [hE_eq, hH_eq] using hrec.2.2⟩

/-- Every partial-wave pair `(partialWaveE, partialWaveH)` built from Riccati-Bessel solutions
$f_1, f_2$ satisfies the 3D monochromatic Maxwell equations on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem partialWave_satisfiesIsotropicMonochromaticMaxwell (l : ℕ) (m : ℤ) {k ε μ : ℂ}
    {f₁ f₂ : ℝ → ℂ} (c₁_sph c₂_sph : Vec3C) (hk : k ≠ 0) (hε : ε ≠ 0) (hμ : μ ≠ 0)
    (hf : ∀ r : ℝ, 0 < r →
      DifferentiableAt ℝ f₁ r ∧ DifferentiableAt ℝ f₂ r ∧
        DifferentiableAt ℝ (deriv fun s : ℝ ↦ (s : ℂ) * f₁ s) r ∧
        DifferentiableAt ℝ (deriv fun s : ℝ ↦ (s : ℂ) * f₂ s) r ∧
        IsRadialRiccatiSolution l k ε μ f₁ r ∧ IsRadialRiccatiSolution l k ε μ f₂ r) :
    SatisfiesIsotropicMonochromaticMaxwell {x : Vec3R | x ≠ 0} k (fun _ ↦ ε) (fun _ ↦ μ)
      (partialWaveE l m k ε f₁ f₂ c₁_sph c₂_sph)
      (partialWaveH l m k μ f₁ f₂ c₁_sph c₂_sph) := by
  refine separatedField3D_satisfiesIsotropicMonochromaticMaxwell l m 0 0
    (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · obtain ⟨hf₁, hf₂, hdg₁, hdg₂, hs₁, hs₂⟩ := hf r hr
    exact (partialWave_diff_and_ode l c₁_sph c₂_sph hk hε hμ hr hf₁ hf₂ hdg₁ hdg₂ hs₁ hs₂).1
  · obtain ⟨hf₁, hf₂, hdg₁, hdg₂, hs₁, hs₂⟩ := hf r hr
    exact (partialWave_diff_and_ode l c₁_sph c₂_sph hk hε hμ hr hf₁ hf₂ hdg₁ hdg₂ hs₁ hs₂).2

end PartialWaveComponents

/-! ### Section 2: General Partial-Wave Superposition in Bessel and Hankel Bases -/

section Superpositions

/-- Finite partial-wave superposition $\mathbf{H}(\mathbf{x}) = \sum_{l=0}^{L_{\max}}
\sum_{m=-l}^l \mathbf{H}_{lm}(\mathbf{x})$ (Eq. (43), `main.tex` lines 518–525). -/
noncomputable def generalMaxwellSuperpositionH (Lmax : ℕ) (k μ : ℂ) (f₁ f₂ : ℕ → ℝ → ℂ)
    (c₁_sph c₂_sph : ℕ → ℤ → Vec3C) (x : Vec3R) : Vec3C :=
  ∑ l ∈ Finset.range (Lmax + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
    partialWaveH l m k μ (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) x

/-- Unfolding equation for `generalMaxwellSuperpositionH`. -/
theorem generalMaxwellSuperpositionH_def (Lmax : ℕ) (k μ : ℂ) (f₁ f₂ : ℕ → ℝ → ℂ)
    (c₁_sph c₂_sph : ℕ → ℤ → Vec3C) (x : Vec3R) :
    generalMaxwellSuperpositionH Lmax k μ f₁ f₂ c₁_sph c₂_sph x =
      ∑ l ∈ Finset.range (Lmax + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        partialWaveH l m k μ (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) x := by rfl

/-- Finite partial-wave superposition $\mathbf{E}(\mathbf{x}) = \sum_{l=0}^{L_{\max}}
\sum_{m=-l}^l \mathbf{E}_{lm}(\mathbf{x})$ (Eq. (43), `main.tex` lines 518–525). -/
noncomputable def generalMaxwellSuperpositionE (Lmax : ℕ) (k ε : ℂ) (f₁ f₂ : ℕ → ℝ → ℂ)
    (c₁_sph c₂_sph : ℕ → ℤ → Vec3C) (x : Vec3R) : Vec3C :=
  ∑ l ∈ Finset.range (Lmax + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
    partialWaveE l m k ε (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) x

/-- Unfolding equation for `generalMaxwellSuperpositionE`. -/
theorem generalMaxwellSuperpositionE_def (Lmax : ℕ) (k ε : ℂ) (f₁ f₂ : ℕ → ℝ → ℂ)
    (c₁_sph c₂_sph : ℕ → ℤ → Vec3C) (x : Vec3R) :
    generalMaxwellSuperpositionE Lmax k ε f₁ f₂ c₁_sph c₂_sph x =
      ∑ l ∈ Finset.range (Lmax + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        partialWaveE l m k ε (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) x := by rfl

private lemma curl3DC_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → Vec3R → Vec3C) {x : Vec3R} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    curl3DC (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, curl3DC (F i) x ∧
      DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, F i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, differentiableAt_const (0 : Vec3C)⟩
  | @insert a s ha ih =>
    have ha_d := hF a (Finset.mem_insert_self a s)
    obtain ⟨hcurl_s, hd_s⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hsum : (fun y ↦ ∑ i ∈ insert a s, F i y) = fun y ↦ F a y + ∑ i ∈ s, F i y :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum]
    exact ⟨by rw [curl3DC_add ha_d hd_s, hcurl_s, Finset.sum_insert ha], ha_d.fun_add hd_s⟩

/-- Superposition theorem (Eq. (43)): any finite partial-wave superposition built from
degree-$l$ Riccati-Bessel solution pairs $(f_1(l), f_2(l))$ satisfies
`SatisfiesIsotropicMonochromaticMaxwell` on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem generalMaxwellSuperposition_satisfiesIsotropicMonochromaticMaxwell (Lmax : ℕ)
    {k ε μ : ℂ} {f₁ f₂ : ℕ → ℝ → ℂ} (c₁_sph c₂_sph : ℕ → ℤ → Vec3C)
    (hk : k ≠ 0) (hε : ε ≠ 0) (hμ : μ ≠ 0)
    (hf : ∀ l ∈ Finset.range (Lmax + 1), ∀ r : ℝ, 0 < r →
      DifferentiableAt ℝ (f₁ l) r ∧ DifferentiableAt ℝ (f₂ l) r ∧
        DifferentiableAt ℝ (deriv fun s : ℝ ↦ (s : ℂ) * f₁ l s) r ∧
        DifferentiableAt ℝ (deriv fun s : ℝ ↦ (s : ℂ) * f₂ l s) r ∧
        IsRadialRiccatiSolution l k ε μ (f₁ l) r ∧
        IsRadialRiccatiSolution l k ε μ (f₂ l) r) :
    SatisfiesIsotropicMonochromaticMaxwell {x : Vec3R | x ≠ 0} k (fun _ ↦ ε) (fun _ ↦ μ)
      (generalMaxwellSuperpositionE Lmax k ε f₁ f₂ c₁_sph c₂_sph)
      (generalMaxwellSuperpositionH Lmax k μ f₁ f₂ c₁_sph c₂_sph) := by
  rw [satisfiesIsotropicMonochromaticMaxwell_iff]
  intro x hx
  have hr : 0 < euclidNormR x := euclidNormR_pos hx
  have hmode (l : ℕ) (hl : l ∈ Finset.range (Lmax + 1)) (m : ℤ) :
      DifferentiableAt ℝ (partialWaveE l m k ε (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m)) x ∧
        DifferentiableAt ℝ (partialWaveH l m k μ (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m)) x ∧
        curl3DC (partialWaveE l m k ε (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m)) x =
          (Complex.I * k * μ) •
            partialWaveH l m k μ (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) x ∧
        curl3DC (partialWaveH l m k μ (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m)) x =
          (-Complex.I * k * ε) •
            partialWaveE l m k ε (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) x := by
    obtain ⟨hf₁, hf₂, hdg₁, hdg₂, hs₁, hs₂⟩ := hf l hl (euclidNormR x) hr
    obtain ⟨⟨hEr, hEθ, hEφ, hHr, hHθ, hHφ⟩, _⟩ :=
      partialWave_diff_and_ode l (c₁_sph l m) (c₂_sph l m) hk hε hμ hr hf₁ hf₂ hdg₁ hdg₂ hs₁ hs₂
    have hmax := (satisfiesIsotropicMonochromaticMaxwell_iff _ _ _ _ _ _).mp
      (partialWave_satisfiesIsotropicMonochromaticMaxwell l m
        (c₁_sph l m) (c₂_sph l m) hk hε hμ (hf l hl)) x hx
    exact ⟨differentiableAt_separatedField3D l m hx hEr hEθ hEφ,
      differentiableAt_separatedField3D l m hx hHr hHθ hHφ, hmax.1, hmax.2⟩
  have hinnerE (l : ℕ) (hl : l ∈ Finset.range (Lmax + 1)) :=
    curl3DC_finset_sum (Finset.Icc (-(l : ℤ)) (l : ℤ))
      (fun m ↦ partialWaveE l m k ε (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m))
      fun m _ ↦ (hmode l hl m).1
  have hinnerH (l : ℕ) (hl : l ∈ Finset.range (Lmax + 1)) :=
    curl3DC_finset_sum (Finset.Icc (-(l : ℤ)) (l : ℤ))
      (fun m ↦ partialWaveH l m k μ (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m))
      fun m _ ↦ (hmode l hl m).2.1
  have houterE := curl3DC_finset_sum (Finset.range (Lmax + 1))
    (fun l y ↦ ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
      partialWaveE l m k ε (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) y)
    fun l hl ↦ (hinnerE l hl).2
  have houterH := curl3DC_finset_sum (Finset.range (Lmax + 1))
    (fun l y ↦ ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
      partialWaveH l m k μ (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) y)
    fun l hl ↦ (hinnerH l hl).2
  constructor
  · rw [show generalMaxwellSuperpositionE Lmax k ε f₁ f₂ c₁_sph c₂_sph =
        fun y ↦ ∑ l ∈ Finset.range (Lmax + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
          partialWaveE l m k ε (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) y from rfl,
      houterE.1, generalMaxwellSuperpositionH_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [(hinnerE l hl).1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ (hmode l hl m).2.2.1
  · rw [show generalMaxwellSuperpositionH Lmax k μ f₁ f₂ c₁_sph c₂_sph =
        fun y ↦ ∑ l ∈ Finset.range (Lmax + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
          partialWaveH l m k μ (f₁ l) (f₂ l) (c₁_sph l m) (c₂_sph l m) y from rfl,
      houterH.1, generalMaxwellSuperpositionE_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [(hinnerH l hl).1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ (hmode l hl m).2.2.2

/-- Spherical Bessel superposition theorem (`main.tex` lines 484–485 & Eq. (43)):
the partial-wave superposition built from $(j_l(n \omega r), j_{-l-1}(n \omega r))$ with
$n^2 = \varepsilon \mu$ satisfies `Electromagnetism.SatisfiesComplexMaxwellEquations` on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem besselSuperposition_satisfiesComplexMaxwellEquations (Lmax : ℕ) {ω : ℝ} {n ε μ : ℂ}
    (c₁_sph c₂_sph : ℕ → ℤ → Vec3C) (hω : ω ≠ 0) (hn : n ^ 2 = ε * μ) (hε : ε ≠ 0)
    (hμ : μ ≠ 0) :
    Electromagnetism.SatisfiesComplexMaxwellEquations {x : Vec3R | x ≠ 0}
      (fun _ ↦ ε • (1 : Mat3C)) (fun _ ↦ μ • (1 : Mat3C)) 0 ω
      (generalMaxwellSuperpositionE Lmax (ω : ℂ) ε
        (fun l r ↦ Complex.sphericalBesselJ l (n * (ω : ℂ) * (r : ℂ)))
        (fun l r ↦ sphericalBesselNeg l (n * (ω : ℂ) * (r : ℂ))) c₁_sph c₂_sph)
      (generalMaxwellSuperpositionH Lmax (ω : ℂ) μ
        (fun l r ↦ Complex.sphericalBesselJ l (n * (ω : ℂ) * (r : ℂ)))
        (fun l r ↦ sphericalBesselNeg l (n * (ω : ℂ) * (r : ℂ))) c₁_sph c₂_sph) := by
  refine (satisfiesIsotropicMonochromaticMaxwell_iff_complexMaxwell
    (ε := fun _ ↦ ε) (μ := fun _ ↦ μ)).mp ?_
  have hk : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hn0 : n ≠ 0 := fun h0 ↦ mul_ne_zero hε hμ (by rw [← hn, h0]; norm_num)
  have hnk : n * (ω : ℂ) ≠ 0 := mul_ne_zero hn0 hk
  refine generalMaxwellSuperposition_satisfiesIsotropicMonochromaticMaxwell Lmax c₁_sph c₂_sph
    hk hε hμ fun l _ r hr ↦ ?_
  obtain ⟨hf₁, hdg₁⟩ := differentiableAt_sphericalBesselJ_scaled l hnk hr.ne'
  obtain ⟨hf₂, hdg₂⟩ := differentiableAt_sphericalBesselNeg_scaled l hnk hr.ne'
  exact ⟨hf₁, hf₂, hdg₁, hdg₂, isRadialRiccatiSolution_sphericalBesselJ l hn hnk hr.ne',
    isRadialRiccatiSolution_sphericalBesselNeg l hn hnk hr.ne'⟩

/-- Spherical Hankel superposition theorem (`main.tex` lines 485–487 & Eq. (43)):
the partial-wave superposition built from $(h_l^{(1)}(n \omega r), h_l^{(2)}(n \omega r))$ with
$n^2 = \varepsilon \mu$ satisfies `Electromagnetism.SatisfiesComplexMaxwellEquations` on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem hankelSuperposition_satisfiesComplexMaxwellEquations (Lmax : ℕ) {ω : ℝ} {n ε μ : ℂ}
    (c₁_sph c₂_sph : ℕ → ℤ → Vec3C) (hω : ω ≠ 0) (hn : n ^ 2 = ε * μ) (hε : ε ≠ 0)
    (hμ : μ ≠ 0) :
    Electromagnetism.SatisfiesComplexMaxwellEquations {x : Vec3R | x ≠ 0}
      (fun _ ↦ ε • (1 : Mat3C)) (fun _ ↦ μ • (1 : Mat3C)) 0 ω
      (generalMaxwellSuperpositionE Lmax (ω : ℂ) ε
        (fun l r ↦ Complex.sphericalHankel1 l (n * (ω : ℂ) * (r : ℂ)))
        (fun l r ↦ Complex.sphericalHankel2 l (n * (ω : ℂ) * (r : ℂ))) c₁_sph c₂_sph)
      (generalMaxwellSuperpositionH Lmax (ω : ℂ) μ
        (fun l r ↦ Complex.sphericalHankel1 l (n * (ω : ℂ) * (r : ℂ)))
        (fun l r ↦ Complex.sphericalHankel2 l (n * (ω : ℂ) * (r : ℂ))) c₁_sph c₂_sph) := by
  refine (satisfiesIsotropicMonochromaticMaxwell_iff_complexMaxwell
    (ε := fun _ ↦ ε) (μ := fun _ ↦ μ)).mp ?_
  have hk : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hn0 : n ≠ 0 := fun h0 ↦ mul_ne_zero hε hμ (by rw [← hn, h0]; norm_num)
  have hnk : n * (ω : ℂ) ≠ 0 := mul_ne_zero hn0 hk
  refine generalMaxwellSuperposition_satisfiesIsotropicMonochromaticMaxwell Lmax c₁_sph c₂_sph
    hk hε hμ fun l _ r hr ↦ ?_
  obtain ⟨hf₁, hdg₁⟩ := differentiableAt_sphericalHankel1_scaled l hnk hr.ne'
  obtain ⟨hf₂, hdg₂⟩ := differentiableAt_sphericalHankel2_scaled l hnk hr.ne'
  exact ⟨hf₁, hf₂, hdg₁, hdg₂, isRadialRiccatiSolution_sphericalHankel1 l hn hnk hr.ne',
    isRadialRiccatiSolution_sphericalHankel2 l hn hnk hr.ne'⟩

end Superpositions

end Papers.arxiv_0803_4093
