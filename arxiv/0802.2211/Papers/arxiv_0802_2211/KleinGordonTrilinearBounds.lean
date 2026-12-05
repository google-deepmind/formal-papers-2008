module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Bambusi, A. Carati, T. Penati, "Boundary
   effects on the dynamics of chains of coupled oscillators", arXiv:0802.2211,
   https://arxiv.org/abs/0802.2211, DOI: https://doi.org/10.1088/0951-7715/22/4/013. Original
   paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0802_2211.KleinGordonChi1Splitting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Trilinear Polarization and Mixed-Norm Quartic Rescaling Bounds

This module formalizes the constant-`9/2` symmetric trilinear polarization inequality in real normed
spaces, the trilinear Sobolev site-product bound `‖(p_j q_j r_j)‖_{s,σ} ≤ (9/2) G₂(s) ‖p‖ ‖q‖ ‖r‖`,
and the mixed-norm bound on `castSymmVecField (H₂^{res} - H₂)` from `PhaseSpace N s σ` to
`PhaseSpace N (s - s₁) σ`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».opNorm_symmTrilinear_le_of_diag`: Banach-type trilinear polarization
  with constant `9/2` for symmetric continuous trilinear maps.
* `Papers.«arxiv-0802.2211».norm_ofSiteSeq_mul3_le`: trilinear site-product bound in periodic
  Sobolev norms for `1/2 < s` and `σ ≥ 0`.
* `Papers.«arxiv-0802.2211».norm_castSymmVecField_hamH2_rescaled_sub_le`: `N`-independent mixed-norm
  bound for `H₂^{res} - H₂` of order `O(a μ^{s₁})` (`1/2 < s - s₁`, `0 ≤ s₁ ≤ 2`, `σ ≥ 0`).
-/

public section

namespace Papers.arxiv_0802_2211

section TrilinearAndQuarticRescaling

private lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma update_fin3_0 {E : Type*} (a b c d : E) :
    Function.update ![a, b, c] 0 d = ![d, b, c] := by ext i; fin_cases i <;> rfl
private lemma update_fin3_1 {E : Type*} (a b c d : E) :
    Function.update ![a, b, c] 1 d = ![a, d, c] := by ext i; fin_cases i <;> rfl
private lemma update_fin3_2 {E : Type*} (a b c d : E) :
    Function.update ![a, b, c] 2 d = ![a, b, d] := by ext i; fin_cases i <;> rfl

private lemma tri_diag_linear3 {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ E) F)
    (hM : M.IsSymmetric) (u₀ u₁ u₂ : E) (s₁ s₂ : ℝ) :
    M (fun _ ↦ u₀ + s₁ • u₁ + s₂ • u₂) =
      M ![u₀, u₀, u₀] + s₁ • (3 • M ![u₀, u₀, u₁]) + s₂ • (3 • M ![u₀, u₀, u₂]) +
        (s₁ ^ 2) • (3 • M ![u₀, u₁, u₁]) + (s₂ ^ 2) • (3 • M ![u₀, u₂, u₂]) +
        (s₁ * s₂) • (6 • M ![u₀, u₁, u₂]) + (s₁ ^ 3) • M ![u₁, u₁, u₁] +
        (s₁ ^ 2 * s₂) • (3 • M ![u₁, u₁, u₂]) + (s₁ * s₂ ^ 2) • (3 • M ![u₁, u₂, u₂]) +
        (s₂ ^ 3) • M ![u₂, u₂, u₂] := by
  have h011 : M ![u₁, u₀, u₀] = M ![u₀, u₀, u₁] := by
    have hp : (![u₀, u₀, u₁] : Fin 3 → E) ∘ Equiv.swap (0 : Fin 3) 2 = ![u₁, u₀, u₀] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp (Equiv.swap (0 : Fin 3) 2) _
  have h010 : M ![u₀, u₁, u₀] = M ![u₀, u₀, u₁] := by
    have hp : (![u₀, u₀, u₁] : Fin 3 → E) ∘ Equiv.swap (1 : Fin 3) 2 = ![u₀, u₁, u₀] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp (Equiv.swap (1 : Fin 3) 2) _
  have h020 : M ![u₀, u₂, u₀] = M ![u₀, u₀, u₂] := by
    have hp : (![u₀, u₀, u₂] : Fin 3 → E) ∘ Equiv.swap (1 : Fin 3) 2 = ![u₀, u₂, u₀] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp (Equiv.swap (1 : Fin 3) 2) _
  have h200 : M ![u₂, u₀, u₀] = M ![u₀, u₀, u₂] := by
    have hp : (![u₀, u₀, u₂] : Fin 3 → E) ∘ Equiv.swap (0 : Fin 3) 2 = ![u₂, u₀, u₀] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp (Equiv.swap (0 : Fin 3) 2) _
  have h101 : M ![u₁, u₀, u₁] = M ![u₀, u₁, u₁] := by
    have hp : (![u₀, u₁, u₁] : Fin 3 → E) ∘ Equiv.swap (0 : Fin 3) 1 = ![u₁, u₀, u₁] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp (Equiv.swap (0 : Fin 3) 1) _
  have h110 : M ![u₁, u₁, u₀] = M ![u₀, u₁, u₁] := by
    have hp : (![u₀, u₁, u₁] : Fin 3 → E) ∘ Equiv.swap (0 : Fin 3) 2 = ![u₁, u₁, u₀] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp (Equiv.swap (0 : Fin 3) 2) _
  have h202 : M ![u₂, u₀, u₂] = M ![u₀, u₂, u₂] := by
    have hp : (![u₀, u₂, u₂] : Fin 3 → E) ∘ Equiv.swap (0 : Fin 3) 1 = ![u₂, u₀, u₂] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp (Equiv.swap (0 : Fin 3) 1) _
  have h220 : M ![u₂, u₂, u₀] = M ![u₀, u₂, u₂] := by
    have hp : (![u₀, u₂, u₂] : Fin 3 → E) ∘ Equiv.swap (0 : Fin 3) 2 = ![u₂, u₂, u₀] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp (Equiv.swap (0 : Fin 3) 2) _
  have h121 : M ![u₁, u₂, u₁] = M ![u₁, u₁, u₂] := by
    have hp : (![u₁, u₁, u₂] : Fin 3 → E) ∘ Equiv.swap (1 : Fin 3) 2 = ![u₁, u₂, u₁] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp (Equiv.swap (1 : Fin 3) 2) _
  have h211 : M ![u₂, u₁, u₁] = M ![u₁, u₁, u₂] := by
    have hp : (![u₁, u₁, u₂] : Fin 3 → E) ∘ Equiv.swap (0 : Fin 3) 2 = ![u₂, u₁, u₁] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp (Equiv.swap (0 : Fin 3) 2) _
  have h212 : M ![u₂, u₁, u₂] = M ![u₁, u₂, u₂] := by
    have hp : (![u₁, u₂, u₂] : Fin 3 → E) ∘ Equiv.swap (0 : Fin 3) 1 = ![u₂, u₁, u₂] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp (Equiv.swap (0 : Fin 3) 1) _
  have h221 : M ![u₂, u₂, u₁] = M ![u₁, u₂, u₂] := by
    have hp : (![u₁, u₂, u₂] : Fin 3 → E) ∘ Equiv.swap (0 : Fin 3) 2 = ![u₂, u₂, u₁] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp (Equiv.swap (0 : Fin 3) 2) _
  have h021 : M ![u₀, u₂, u₁] = M ![u₀, u₁, u₂] := by
    have hp : (![u₀, u₁, u₂] : Fin 3 → E) ∘ Equiv.swap (1 : Fin 3) 2 = ![u₀, u₂, u₁] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp (Equiv.swap (1 : Fin 3) 2) _
  have h102 : M ![u₁, u₀, u₂] = M ![u₀, u₁, u₂] := by
    have hp : (![u₀, u₁, u₂] : Fin 3 → E) ∘ Equiv.swap (0 : Fin 3) 1 = ![u₁, u₀, u₂] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp (Equiv.swap (0 : Fin 3) 1) _
  have h120 : M ![u₁, u₂, u₀] = M ![u₀, u₁, u₂] := by
    have hp : (![u₀, u₁, u₂] : Fin 3 → E) ∘
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) = ![u₁, u₂, u₀] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp _ _
  have h201 : M ![u₂, u₀, u₁] = M ![u₀, u₁, u₂] := by
    have hp : (![u₀, u₁, u₂] : Fin 3 → E) ∘
        (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) = ![u₂, u₀, u₁] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp _ _
  have h210 : M ![u₂, u₁, u₀] = M ![u₀, u₁, u₂] := by
    have hp : (![u₀, u₁, u₂] : Fin 3 → E) ∘ Equiv.swap (0 : Fin 3) 2 = ![u₂, u₁, u₀] := by
      ext i; fin_cases i <;> rfl
    rw [← hp]; exact hM.apply_comp (Equiv.swap (0 : Fin 3) 2) _
  let x := u₀ + s₁ • u₁ + s₂ • u₂
  have hx : (fun _ : Fin 3 ↦ x) = ![x, x, x] := by ext i; fin_cases i <;> rfl
  have hexp : ∀ a b : E, M ![a, b, x] =
      M ![a, b, u₀] + s₁ • M ![a, b, u₁] + s₂ • M ![a, b, u₂] := fun a b ↦ by
    dsimp only [x]
    rw [← update_fin3_2 a b x (u₀ + s₁ • u₁ + s₂ • u₂), M.map_update_add,
      M.map_update_add, M.map_update_smul, M.map_update_smul, RingHom.id_apply, RingHom.id_apply,
      update_fin3_2, update_fin3_2, update_fin3_2]
  have hexp1 : ∀ a : E, M ![a, x, x] =
      M ![a, u₀, x] + s₁ • M ![a, u₁, x] + s₂ • M ![a, u₂, x] := fun a ↦ by
    dsimp only [x]
    rw [← update_fin3_1 a x x (u₀ + s₁ • u₁ + s₂ • u₂), M.map_update_add,
      M.map_update_add, M.map_update_smul, M.map_update_smul, RingHom.id_apply, RingHom.id_apply,
      update_fin3_1, update_fin3_1, update_fin3_1]
  rw [hx, ← update_fin3_0 x x x (u₀ + s₁ • u₁ + s₂ • u₂), M.map_update_add,
    M.map_update_add, M.map_update_smul, M.map_update_smul, RingHom.id_apply, RingHom.id_apply,
    update_fin3_0, update_fin3_0, update_fin3_0]
  simp only [hexp1, hexp, smul_add, smul_smul, h010, h011, h020, h200, h101, h110, h202, h220,
    h121, h211, h212, h221, h021, h102, h120, h201, h210]
  module

/-- Constant-`9/2` polarization inequality for symmetric trilinear maps in any real normed space:
if `∀ w, ‖M (fun _ ↦ w)‖ ≤ K * ‖w‖ ^ 3`, then `‖M v‖ ≤ (9 / 2) * K * ‖v 0‖ * ‖v 1‖ * ‖v 2‖`. -/
theorem opNorm_symmTrilinear_le_of_diag {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) F)
    (hM : M.toMultilinearMap.IsSymmetric) {K : ℝ}
    (hdiag : ∀ w : E, ‖M (fun _ ↦ w)‖ ≤ K * ‖w‖ ^ 3) (v : Fin 3 → E) :
    ‖M v‖ ≤ (9 / 2 : ℝ) * K * ‖v 0‖ * ‖v 1‖ * ‖v 2‖ := by
  by_cases h0 : v 0 = 0
  · have hMv : M v = 0 := M.map_coord_zero 0 h0
    simp [hMv, h0]
  by_cases h1 : v 1 = 0
  · have hMv : M v = 0 := M.map_coord_zero 1 h1
    simp [hMv, h1]
  by_cases h2 : v 2 = 0
  · have hMv : M v = 0 := M.map_coord_zero 2 h2
    simp [hMv, h2]
  let u₀ : E := ‖v 0‖⁻¹ • v 0
  let u₁ : E := ‖v 1‖⁻¹ • v 1
  let u₂ : E := ‖v 2‖⁻¹ • v 2
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h1)]
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h2)]
  have hK : 0 ≤ K := by
    have hd := hdiag u₀
    rw [hu₀, one_pow, mul_one] at hd
    exact (norm_nonneg _).trans hd
  have hpol : (24 : ℝ) • M ![u₀, u₁, u₂] =
      M (fun _ ↦ u₀ + (1 : ℝ) • u₁ + (1 : ℝ) • u₂) -
      M (fun _ ↦ u₀ + (1 : ℝ) • u₁ + (-1 : ℝ) • u₂) -
      M (fun _ ↦ u₀ + (-1 : ℝ) • u₁ + (1 : ℝ) • u₂) +
      M (fun _ ↦ u₀ + (-1 : ℝ) • u₁ + (-1 : ℝ) • u₂) := by
    change (24 : ℝ) • M.toMultilinearMap ![u₀, u₁, u₂] =
      M.toMultilinearMap (fun _ ↦ u₀ + (1 : ℝ) • u₁ + (1 : ℝ) • u₂) -
      M.toMultilinearMap (fun _ ↦ u₀ + (1 : ℝ) • u₁ + (-1 : ℝ) • u₂) -
      M.toMultilinearMap (fun _ ↦ u₀ + (-1 : ℝ) • u₁ + (1 : ℝ) • u₂) +
      M.toMultilinearMap (fun _ ↦ u₀ + (-1 : ℝ) • u₁ + (-1 : ℝ) • u₂)
    simp only [tri_diag_linear3 M.toMultilinearMap hM]
    module
  have hS : ∀ s₁ s₂ : ℝ, |s₁| = 1 → |s₂| = 1 →
      ‖M (fun _ ↦ u₀ + s₁ • u₁ + s₂ • u₂)‖ ≤ 27 * K := fun s₁ s₂ hs₁ hs₂ ↦ by
    have hn : ‖u₀ + s₁ • u₁ + s₂ • u₂‖ ≤ 3 := by
      calc ‖u₀ + s₁ • u₁ + s₂ • u₂‖ ≤ ‖u₀ + s₁ • u₁‖ + ‖s₂ • u₂‖ := norm_add_le _ _
        _ ≤ ‖u₀‖ + ‖s₁ • u₁‖ + ‖s₂ • u₂‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖u₀‖ + |s₁| * ‖u₁‖ + |s₂| * ‖u₂‖ := by
            rw [norm_smul (r := s₁), norm_smul (r := s₂), Real.norm_eq_abs, Real.norm_eq_abs]
        _ = 3 := by rw [hu₀, hu₁, hu₂, hs₁, hs₂]; ring
    exact (hdiag _).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 3)
      hK).trans_eq (by ring))
  have hunit : ‖M ![u₀, u₁, u₂]‖ ≤ (9 / 2 : ℝ) * K := by
    have h24 : 24 * ‖M ![u₀, u₁, u₂]‖ ≤ 108 * K := by
      calc 24 * ‖M ![u₀, u₁, u₂]‖ = ‖(24 : ℝ) • M ![u₀, u₁, u₂]‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ ‖M (fun _ ↦ u₀ + (1 : ℝ) • u₁ + (1 : ℝ) • u₂)‖ +
              ‖M (fun _ ↦ u₀ + (1 : ℝ) • u₁ + (-1 : ℝ) • u₂)‖ +
              ‖M (fun _ ↦ u₀ + (-1 : ℝ) • u₁ + (1 : ℝ) • u₂)‖ +
              ‖M (fun _ ↦ u₀ + (-1 : ℝ) • u₁ + (-1 : ℝ) • u₂)‖ := by
            rw [hpol]
            exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
              (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
        _ ≤ 27 * K + 27 * K + 27 * K + 27 * K :=
            add_le_add (add_le_add (add_le_add (hS 1 1 (by norm_num) (by norm_num))
              (hS 1 (-1) (by norm_num) (by norm_num))) (hS (-1) 1 (by norm_num) (by norm_num)))
              (hS (-1) (-1) (by norm_num) (by norm_num))
        _ = 108 * K := by ring
    linarith
  have hv_eq : v = fun i ↦ ![‖v 0‖, ‖v 1‖, ‖v 2‖] i • ![u₀, u₁, u₂] i := by
    ext i; fin_cases i
    · dsimp [u₀]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
    · dsimp [u₁]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h1), one_smul]
    · dsimp [u₂]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h2), one_smul]
  have hsm : M v = (‖v 0‖ * ‖v 1‖ * ‖v 2‖) • M ![u₀, u₁, u₂] := by
    conv_lhs => rw [hv_eq]
    change M.toMultilinearMap (fun i ↦ ![‖v 0‖, ‖v 1‖, ‖v 2‖] i • ![u₀, u₁, u₂] i) = _
    rw [M.toMultilinearMap.map_smul_univ]
    simp [Fin.prod_univ_three, mul_assoc]
  rw [hsm, norm_smul, Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))]
  calc ‖v 0‖ * ‖v 1‖ * ‖v 2‖ * ‖M ![u₀, u₁, u₂]‖
      ≤ ‖v 0‖ * ‖v 1‖ * ‖v 2‖ * ((9 / 2 : ℝ) * K) :=
        mul_le_mul_of_nonneg_left hunit
          (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    _ = (9 / 2 : ℝ) * K * ‖v 0‖ * ‖v 1‖ * ‖v 2‖ := by ring

/-- Trilinear site-product bound `‖(p_j q_j r_j)‖_{s,σ} ≤ (9/2) G₂(s) ‖p‖ ‖q‖ ‖r‖`
for `1 / 2 < s` and `σ ≥ 0`. -/
theorem norm_ofSiteSeq_mul3_le (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (p q r : WeightedSeq N s σ) :
    ‖ofSiteSeq N s σ (fun j ↦ toSiteSeq p j * toSiteSeq q j * toSiteSeq r j)‖ ≤
      (9 / 2 : ℝ) * quarticHamConst s * ‖p‖ * ‖q‖ * ‖r‖ := by
  let fn : WeightedSeq N s σ → WeightedSeq N s σ → WeightedSeq N s σ → WeightedSeq N s σ :=
    fun u v w ↦ ofSiteSeq N s σ (fun j ↦ toSiteSeq u j * toSiteSeq v j * toSiteSeq w j)
  let M₀ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ WeightedSeq N s σ) (WeightedSeq N s σ) :=
    { toFun := fun v ↦ fn (v 0) (v 1) (v 2)
      map_update_add' := fun v i x y ↦ by
        have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by decide)
        have h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide)
        have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide)
        ext k
        simp only [fn, ofSiteSeq_coeff, WeightedSeq.add_coeff, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases fin_three_cases i with rfl | rfl | rfl
        · simp only [Function.update_self, Function.update_of_ne h01.symm,
            Function.update_of_ne h02.symm, toSiteSeq_add]; ring
        · simp only [Function.update_self, Function.update_of_ne h01,
            Function.update_of_ne h12.symm, toSiteSeq_add]; ring
        · simp only [Function.update_self, Function.update_of_ne h02,
            Function.update_of_ne h12, toSiteSeq_add]; ring
      map_update_smul' := fun v i c x ↦ by
        have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by decide)
        have h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide)
        have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide)
        ext k
        simp only [fn, ofSiteSeq_coeff, WeightedSeq.smul_coeff, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases fin_three_cases i with rfl | rfl | rfl
        · simp only [Function.update_self, Function.update_of_ne h01.symm,
            Function.update_of_ne h02.symm, toSiteSeq_smul]; ring
        · simp only [Function.update_self, Function.update_of_ne h01,
            Function.update_of_ne h12.symm, toSiteSeq_smul]; ring
        · simp only [Function.update_self, Function.update_of_ne h02,
            Function.update_of_ne h12, toSiteSeq_smul]; ring }
  let L₁ (u v : WeightedSeq N s σ) : WeightedSeq N s σ →L[ℝ] WeightedSeq N s σ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ fn u v w
        map_add' := fun w₁ w₂ ↦ by
          ext k; simp only [fn, ofSiteSeq_coeff, toSiteSeq_add, WeightedSeq.add_coeff,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        map_smul' := fun (c : ℝ) (w : WeightedSeq N s σ) ↦ by
          ext k; simp only [fn, ofSiteSeq_coeff, toSiteSeq_smul, WeightedSeq.smul_coeff,
            RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let L₂ (u : WeightedSeq N s σ) :
      WeightedSeq N s σ →L[ℝ] WeightedSeq N s σ →L[ℝ] WeightedSeq N s σ :=
    LinearMap.toContinuousLinearMap
      { toFun := L₁ u
        map_add' := fun v₁ v₂ ↦ ContinuousLinearMap.ext fun w ↦ by
          ext k
          change (fn u (v₁ + v₂) w).coeff k = (fn u v₁ w).coeff k + (fn u v₂ w).coeff k
          simp only [fn, ofSiteSeq_coeff, toSiteSeq_add, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        map_smul' := fun (c : ℝ) (v : WeightedSeq N s σ) ↦ ContinuousLinearMap.ext fun w ↦ by
          ext k
          change (fn u (c • v) w).coeff k = c * (fn u v w).coeff k
          simp only [fn, ofSiteSeq_coeff, toSiteSeq_smul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let L₃ : WeightedSeq N s σ →L[ℝ] WeightedSeq N s σ →L[ℝ]
      WeightedSeq N s σ →L[ℝ] WeightedSeq N s σ :=
    LinearMap.toContinuousLinearMap
      { toFun := L₂
        map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
          ext k
          change (fn (u₁ + u₂) v w).coeff k = (fn u₁ v w).coeff k + (fn u₂ v w).coeff k
          simp only [fn, ofSiteSeq_coeff, toSiteSeq_add, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        map_smul' := fun (c : ℝ) (u : WeightedSeq N s σ) ↦ ContinuousLinearMap.ext fun v ↦
            ContinuousLinearMap.ext fun w ↦ by
          ext k
          change (fn (c • u) v w).coeff k = c * (fn u v w).coeff k
          simp only [fn, ofSiteSeq_coeff, toSiteSeq_smul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ WeightedSeq N s σ) (WeightedSeq N s σ) :=
    { M₀ with
      cont := by
        have hcont : Continuous (fun v : Fin 3 → WeightedSeq N s σ ↦ L₃ (v 0) (v 1) (v 2)) := by
          have hc0 : Continuous (fun v : Fin 3 → WeightedSeq N s σ ↦ v 0) := continuous_apply 0
          have hc1 : Continuous (fun v : Fin 3 → WeightedSeq N s σ ↦ v 1) := continuous_apply 1
          have hc2 : Continuous (fun v : Fin 3 → WeightedSeq N s σ ↦ v 2) := continuous_apply 2
          have hc12 : Continuous (fun v : Fin 3 → WeightedSeq N s σ ↦ L₃ (v 0) (v 1)) :=
            (L₃.continuous.comp hc0).clm_apply hc1
          exact hc12.clm_apply hc2
        simpa [M₀, L₃, L₂, L₁] using hcont }
  have hMsymm : M.toMultilinearMap.IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ v
    change fn (v (τ 0)) (v (τ 1)) (v (τ 2)) = fn (v 0) (v 1) (v 2)
    have hprod : ∀ j : LatticeIdx N,
        toSiteSeq (v (τ 0)) j * toSiteSeq (v (τ 1)) j * toSiteSeq (v (τ 2)) j =
        toSiteSeq (v 0) j * toSiteSeq (v 1) j * toSiteSeq (v 2) j := fun j ↦ by
      have hp : (∏ i : Fin 3, toSiteSeq (v (τ i)) j) = ∏ i : Fin 3, toSiteSeq (v i) j :=
        Fintype.prod_equiv τ _ _ fun _ ↦ rfl
      simpa only [Fin.prod_univ_three, ← mul_assoc] using hp
    dsimp only [fn]; congr 1; exact funext hprod
  have hdiag : ∀ w : WeightedSeq N s σ, ‖M (fun _ ↦ w)‖ ≤ quarticHamConst s * ‖w‖ ^ 3 :=
    fun w ↦ by
      have hm : M (fun _ ↦ w) = ofSiteSeq N s σ (fun j ↦ toSiteSeq w j ^ 3) := by
        change fn w w w = _; dsimp [fn]; congr 1; ext j; ring
      rw [hm]; exact norm_ofSiteSeq_cube_le N hs hσ w
  have hMp : M ![p, q, r] =
      ofSiteSeq N s σ (fun j ↦ toSiteSeq p j * toSiteSeq q j * toSiteSeq r j) := rfl
  rw [← hMp]
  exact (opNorm_symmTrilinear_le_of_diag M hMsymm hdiag ![p, q, r]).trans_eq (by simp)

/-- Mixed-norm bound for the rescaled quartic difference `H₂^{res} - H₂` from `P_{s,σ}` to
`P_{s - s₁, σ}` (`1/2 < s - s₁`, `σ ≥ 0`, `a ≥ 0`, `0 ≤ s₁ ≤ 2`). -/
theorem norm_castSymmVecField_hamH2_rescaled_sub_le (N : ℕ) {s σ a s₁ : ℝ}
    (hs' : 1 / 2 < s - s₁) (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hs0 : 0 ≤ s₁) (hs2 : s₁ ≤ 2) (β : ℝ) :
    ‖castSymmVecField N s σ (s - s₁) σ
        ⟨fun w ↦ hamH2 β (fromRescaledFourier N s σ a ha w) - hamH2 β w,
          ((isHomogHamClass_hamH2 N s σ β).comp_clm
            (fromRescaledFourier N s σ a ha).toLinearMap.toContinuousLinearMap).sub
            (isHomogHamClass_hamH2 N s σ β)⟩‖ ≤
      (9 / 2 : ℝ) * (quarticHamConst s + (27 / 2 : ℝ) * quarticHamConst (s - s₁)) *
        |β| * a * (latticeSpacing N) ^ s₁ := by
  have hs : 1 / 2 < s := by linarith
  let H₂res : PhaseSpace N s σ → ℝ := fun w ↦ hamH2 β (fromRescaledFourier N s σ a ha w)
  let Hdiff : HomogHamSpace N s σ 2 :=
    ⟨fun w ↦ H₂res w - hamH2 β w,
      ((isHomogHamClass_hamH2 N s σ β).comp_clm
        (fromRescaledFourier N s σ a ha).toLinearMap.toContinuousLinearMap).sub
        (isHomogHamClass_hamH2 N s σ β)⟩
  let B := castSymmVecField N s σ (s - s₁) σ Hdiff
  have hBsymm : B.toMultilinearMap.IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ v
    dsimp only [B]; simp only [ContinuousMultilinearMap.coe_coe, castSymmVecField_apply]
    exact congrArg (phaseCast N s σ (s - s₁) σ) (Hdiff.symmVecField_spec.1.apply_comp τ v)
  have hKnn : 0 ≤ (9 / 2 : ℝ) * (quarticHamConst s + (27 / 2 : ℝ) * quarticHamConst (s - s₁)) *
      |β| * a * (latticeSpacing N) ^ s₁ := by
    have h1 := (quarticHamConst_pos hs).le
    have h2 := (quarticHamConst_pos hs').le
    have h3 := (latticeSpacing_pos N).le
    positivity
  have hdiag : ∀ w : PhaseSpace N s σ,
      ‖B (fun _ ↦ w)‖ ≤
        (quarticHamConst s + (27 / 2 : ℝ) * quarticHamConst (s - s₁)) *
          |β| * a * (latticeSpacing N) ^ s₁ * ‖w‖ ^ 3 := fun w ↦ by
    rw [castSymmVecField_apply, ← Hdiff.symmVecField_spec.2 w]
    have hXsub : (phaseSymplecticForm N s σ).hamiltonianVectorField Hdiff w =
        (phaseSymplecticForm N s σ).hamiltonianVectorField H₂res w -
          (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH2 β) w :=
      (phaseSymplecticForm N s σ).hamiltonianVectorField_sub
        (((isHomogHamClass_hamH2 N s σ β).comp_clm
          (fromRescaledFourier N s σ a ha).toLinearMap.toContinuousLinearMap).differentiable w)
        ((isHomogHamClass_hamH2 N s σ β).differentiable w)
    let w_res := fromRescaledFourier N s σ a ha w
    let Y : PhaseSpace N s σ :=
      (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH2 β) w_res
    have hXres : (phaseSymplecticForm N s σ).hamiltonianVectorField H₂res w =
        toRescaledFourier N s σ a ha Y :=
      hamiltonianVectorField_comp_fromRescaledFourier ha ((contDiff_hamH2 β).differentiable
        (by simp)) w
    have hsplit : phaseCast N s σ (s - s₁) σ
          ((phaseSymplecticForm N s σ).hamiltonianVectorField Hdiff w) =
        phaseCast N s σ (s - s₁) σ (toRescaledFourier N s σ a ha Y - Y) +
          phaseCast N s σ (s - s₁) σ (Y -
            (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH2 β) w) := by
      rw [hXsub, hXres, ← map_add]; congr 1; abel
    have hw2 : ‖w.2‖ ≤ ‖w‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (by rw [PhaseSpace.norm_sq_eq]; exact le_add_of_nonneg_left (sq_nonneg _))
    have hwres2 : ‖w_res.2‖ ≤ ‖w‖ := (norm_fromRescaledFourier_snd_le N s σ ha w).trans hw2
    have ht1 : ‖phaseCast N s σ (s - s₁) σ (toRescaledFourier N s σ a ha Y - Y)‖ ≤
        quarticHamConst s * |β| * a * (latticeSpacing N) ^ s₁ * ‖w‖ ^ 3 := by
      have hsub := norm_cast_toRescaledFourier_sub_le N (s := s - s₁) (σ := σ) ha hs0 hs2
        (phaseCast N s σ ((s - s₁) + s₁) σ Y)
      have hcastY : phaseCast N ((s - s₁) + s₁) σ (s - s₁) σ
            (toRescaledFourier N ((s - s₁) + s₁) σ a ha (phaseCast N s σ ((s - s₁) + s₁) σ Y) -
              phaseCast N s σ ((s - s₁) + s₁) σ Y) =
          phaseCast N s σ (s - s₁) σ (toRescaledFourier N s σ a ha Y - Y) := by
        ext k <;> simp
      rw [hcastY, show (s - s₁) + s₁ = s by ring, phaseCast_self] at hsub
      have hYbd : ‖Y‖ ≤ quarticHamConst s * |β| * ‖w‖ ^ 3 := by
        have hy0 := norm_hamiltonianVectorField_hamH2_le N hs hσ β ⟨0, w_res.2⟩
        have hy_eq : (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH2 β) ⟨0, w_res.2⟩ =
            Y := by simp only [Y, hamiltonianVectorField_hamH2]
        have hq : ‖(⟨0, w_res.2⟩ : PhaseSpace N s σ)‖ ≤ ‖w‖ := by
          have h0 : ‖(⟨0, w_res.2⟩ : PhaseSpace N s σ)‖ = ‖w_res.2‖ :=
            (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
              (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
          exact h0 ▸ hwres2
        rw [hy_eq] at hy0
        exact hy0.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 3)
          (mul_nonneg (quarticHamConst_pos hs).le (abs_nonneg β)))
      calc ‖phaseCast N s σ (s - s₁) σ (toRescaledFourier N s σ a ha Y - Y)‖
          ≤ a * (latticeSpacing N) ^ s₁ * ‖Y‖ := hsub
        _ ≤ a * (latticeSpacing N) ^ s₁ * (quarticHamConst s * |β| * ‖w‖ ^ 3) :=
            mul_le_mul_of_nonneg_left hYbd
              (mul_nonneg ha (Real.rpow_nonneg (latticeSpacing_pos N).le _))
        _ = quarticHamConst s * |β| * a * (latticeSpacing N) ^ s₁ * ‖w‖ ^ 3 := by ring
    have ht2 : ‖phaseCast N s σ (s - s₁) σ (Y -
          (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH2 β) w)‖ ≤
        (27 / 2 : ℝ) * quarticHamConst (s - s₁) * |β| * a * (latticeSpacing N) ^ s₁ *
          ‖w‖ ^ 3 := by
      let dq : WeightedSeq N (s - s₁) σ := weightedCast N s σ (s - s₁) σ (w_res.2 - w.2)
      let q₁ : WeightedSeq N (s - s₁) σ := weightedCast N s σ (s - s₁) σ w_res.2
      let q₂ : WeightedSeq N (s - s₁) σ := weightedCast N s σ (s - s₁) σ w.2
      let tA := ofSiteSeq N (s - s₁) σ (fun j ↦ toSiteSeq dq j * toSiteSeq q₁ j * toSiteSeq q₁ j)
      let tB := ofSiteSeq N (s - s₁) σ (fun j ↦ toSiteSeq dq j * toSiteSeq q₁ j * toSiteSeq q₂ j)
      let tC := ofSiteSeq N (s - s₁) σ (fun j ↦ toSiteSeq dq j * toSiteSeq q₂ j * toSiteSeq q₂ j)
      have heq_vec : phaseCast N s σ (s - s₁) σ (Y -
            (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH2 β) w) =
          (-β) • ⟨tA + tB + tC, 0⟩ := by
        dsimp [Y]; rw [hamiltonianVectorField_hamH2, hamiltonianVectorField_hamH2]
        ext k
        · simp only [dq, q₁, q₂, tA, tB, tC, PhaseSpace.smul_fst, phaseCast_fst,
            weightedCast_coeff, PhaseSpace.sub_fst, WeightedSeq.sub_coeff, WeightedSeq.smul_coeff,
            WeightedSeq.add_coeff, ofSiteSeq_coeff, toSiteSeq_weightedCast, toSiteSeq_sub]
          rw [← Finset.sum_sub_distrib]
          simp only [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
        · simp
      have h0 : ‖(⟨tA + tB + tC, 0⟩ : PhaseSpace N (s - s₁) σ)‖ = ‖tA + tB + tC‖ :=
        (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
          (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
      have hdq : ‖dq‖ ≤ a * (latticeSpacing N) ^ s₁ * ‖w‖ := by
        have hwdiff : ‖dq‖ ≤ ‖phaseCast N s σ (s - s₁) σ (w_res - w)‖ :=
          (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
            (by rw [PhaseSpace.norm_sq_eq]; simp [dq])
        have hsub := norm_cast_fromRescaledFourier_sub_le N (s := s - s₁) (σ := σ) ha hs0 hs2
          (phaseCast N s σ ((s - s₁) + s₁) σ w)
        have hcw : phaseCast N ((s - s₁) + s₁) σ (s - s₁) σ
              (fromRescaledFourier N ((s - s₁) + s₁) σ a ha (phaseCast N s σ ((s - s₁) + s₁) σ w) -
                phaseCast N s σ ((s - s₁) + s₁) σ w) =
            phaseCast N s σ (s - s₁) σ (w_res - w) := by
          ext k <;> simp [w_res]
        rw [hcw, show (s - s₁) + s₁ = s by ring, phaseCast_self] at hsub
        exact hwdiff.trans hsub
      have hq₁ : ‖q₁‖ ≤ ‖w‖ := (norm_weightedCast_le (by linarith) le_rfl w_res.2).trans hwres2
      have hq₂ : ‖q₂‖ ≤ ‖w‖ := (norm_weightedCast_le (by linarith) le_rfl w.2).trans hw2
      have hG := (quarticHamConst_pos hs').le
      have hterm : ∀ u v : WeightedSeq N (s - s₁) σ, ‖u‖ ≤ ‖w‖ → ‖v‖ ≤ ‖w‖ →
          ‖ofSiteSeq N (s - s₁) σ (fun j ↦ toSiteSeq dq j * toSiteSeq u j * toSiteSeq v j)‖ ≤
            (9 / 2 : ℝ) * quarticHamConst (s - s₁) * a * (latticeSpacing N) ^ s₁ * ‖w‖ ^ 3 :=
        fun u v hu hv ↦ by
          have hb := norm_ofSiteSeq_mul3_le N hs' hσ dq u v
          have hnn1 : 0 ≤ (9 / 2 : ℝ) * quarticHamConst (s - s₁) := by positivity
          have hnn2 : 0 ≤ a * (latticeSpacing N) ^ s₁ * ‖w‖ :=
            mul_nonneg (mul_nonneg ha (Real.rpow_nonneg (latticeSpacing_pos N).le _))
              (norm_nonneg _)
          have h1 : (9 / 2 : ℝ) * quarticHamConst (s - s₁) * ‖dq‖ * ‖u‖ * ‖v‖ ≤
              (9 / 2 : ℝ) * quarticHamConst (s - s₁) *
                (a * (latticeSpacing N) ^ s₁ * ‖w‖) * ‖w‖ * ‖w‖ := by
            gcongr
          exact hb.trans (h1.trans_eq (by ring))
      have hsum : ‖tA + tB + tC‖ ≤
          (27 / 2 : ℝ) * quarticHamConst (s - s₁) * a * (latticeSpacing N) ^ s₁ * ‖w‖ ^ 3 := by
        calc ‖tA + tB + tC‖ ≤ ‖tA‖ + ‖tB‖ + ‖tC‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ _ := add_le_add (add_le_add (hterm q₁ q₁ hq₁ hq₁) (hterm q₁ q₂ hq₁ hq₂))
              (hterm q₂ q₂ hq₂ hq₂)
          _ = (27 / 2 : ℝ) * quarticHamConst (s - s₁) * a * (latticeSpacing N) ^ s₁ * ‖w‖ ^ 3 :=
              by ring
      rw [heq_vec, norm_smul, Real.norm_eq_abs, abs_neg, h0]
      exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg β)).trans_eq (by ring)
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  refine ContinuousMultilinearMap.opNorm_le_bound hKnn fun v ↦ ?_
  have hB_eq : castSymmVecField N s σ (s - s₁) σ Hdiff v = B v := rfl
  rw [hB_eq, Fin.prod_univ_three]
  exact (opNorm_symmTrilinear_le_of_diag B hBsymm hdiag v).trans_eq (by ring)

end TrilinearAndQuarticRescaling

end Papers.arxiv_0802_2211
