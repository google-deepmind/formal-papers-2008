module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Covert, Derrick Hart, Alex Iosevich,
   Ignacio Uriarte-Tuero, "An analog of the Furstenberg-Katznelson-Weiss theorem on triangles in
   sets of positive density in finite field geometries", arXiv:0804.4894 (v1),
   https://arxiv.org/abs/0804.4894. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Kloosterman.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.NumberTheory.Kloosterman.WeilBound.TwistedBound

/-!
# Weil's Bound for Multiplicatively Twisted Kloosterman Sums

This module formalizes Theorem 5.1 of `arXiv:0804.4894v1`, matching the
paper's exact sum `K(a) = ∑_{s ≠ 0} e (a * s + s⁻¹) * ψ s` over `Fˣ` and proving
`‖kloostermanSum e ψ a‖ ≤ 2 * Real.sqrt (Fintype.card F)` via
`AddChar.norm_mulCharKloostermanSum_le_two_mul_sqrt_card`.

## Main declarations

- `Papers.«arxiv-0804.4894».kloostermanSum`: the twisted Kloosterman sum
  `∑ s ∈ Finset.univ.erase 0, e (a * s + s⁻¹) * ψ s`.
- `Papers.«arxiv-0804.4894».kloostermanSum_eq_mulCharKloostermanSum`: identification with
  `AddChar.mulCharKloostermanSum e ψ a 1`.
- `Papers.«arxiv-0804.4894».norm_kloostermanSum_le`: Theorem 5.1 (`|K(a)| ≤ 2 √q` for `a ≠ 0`).

## Source correspondence

`main.tex` (`arXiv:0804.4894v1`):
- Theorem 5.1 (lines 404–407): `kloostermanSum`, `norm_kloostermanSum_le`.
-/

public section

namespace Papers.arxiv_0804_4894

section Kloosterman

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The multiplicatively twisted Kloosterman sum `K(a) = ∑_{s ≠ 0} e (a * s + s⁻¹) * ψ s`
over `Fˣ`, where `e` is an additive character on `F` and `ψ` is a multiplicative character on
`F`. -/
def kloostermanSum (e : AddChar F ℂ) (ψ : MulChar F ℂ) (a : F) : ℂ :=
  ∑ s ∈ Finset.univ.erase (0 : F), e (a * s + s⁻¹) * ψ s

theorem kloostermanSum_def (e : AddChar F ℂ) (ψ : MulChar F ℂ) (a : F) :
    kloostermanSum e ψ a = ∑ s ∈ Finset.univ.erase (0 : F), e (a * s + s⁻¹) * ψ s := by
  rw [kloostermanSum]

/-- Identification of `kloostermanSum e ψ a` with `AddChar.mulCharKloostermanSum e ψ a 1`. -/
theorem kloostermanSum_eq_mulCharKloostermanSum (e : AddChar F ℂ) (ψ : MulChar F ℂ) (a : F) :
    kloostermanSum e ψ a = AddChar.mulCharKloostermanSum e ψ a 1 := by
  let f : F → ℂ := fun s ↦ e (a * s + s⁻¹) * ψ s
  have h1 : f 0 + ∑ s ∈ Finset.univ.erase (0 : F), f s = ∑ s : F, f s :=
    Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : F))
  have h2 : ∑ s : F, f s = f 0 + ∑ u : Fˣ, f (u : F) :=
    Fintype.sum_eq_zero_add_sum_units f
  have h3 : ∑ s ∈ Finset.univ.erase (0 : F), f s = ∑ u : Fˣ, f (u : F) :=
    add_left_cancel (h1.trans h2)
  rw [kloostermanSum_def, AddChar.mulCharKloostermanSum_def]
  refine h3.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
  dsimp only [f]
  rw [one_mul, Units.val_inv_eq_inv_val, mul_comm]

/-- **Weil's twisted Kloosterman bound**: for any finite field `F`, nontrivial additive character
`e ≠ 1`, multiplicative character `ψ`, and nonzero `a ≠ 0`,
`‖kloostermanSum e ψ a‖ ≤ 2 * Real.sqrt (Fintype.card F)`. -/
theorem norm_kloostermanSum_le {e : AddChar F ℂ} (he : e ≠ 1) (ψ : MulChar F ℂ)
    {a : F} (ha : a ≠ 0) :
    ‖kloostermanSum e ψ a‖ ≤ 2 * Real.sqrt (Fintype.card F) := by
  rw [kloostermanSum_eq_mulCharKloostermanSum]
  exact AddChar.norm_mulCharKloostermanSum_le_two_mul_sqrt_card he ψ (Or.inl ha)

/-- Unconditional version of `norm_kloostermanSum_le` (since the second parameter `b = 1` is
nonzero, the Weil bound holds for every `a : F`). -/
theorem norm_kloostermanSum_le_all {e : AddChar F ℂ} (he : e ≠ 1) (ψ : MulChar F ℂ) (a : F) :
    ‖kloostermanSum e ψ a‖ ≤ 2 * Real.sqrt (Fintype.card F) := by
  rw [kloostermanSum_eq_mulCharKloostermanSum]
  exact AddChar.norm_mulCharKloostermanSum_le_two_mul_sqrt_card he ψ (Or.inr one_ne_zero)

end Kloosterman

end Papers.arxiv_0804_4894
