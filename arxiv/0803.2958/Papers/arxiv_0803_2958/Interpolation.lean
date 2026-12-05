module

public import PaperLib.Analysis.Convex.Majorization

import Mathlib.Analysis.Convex.Jensen

/-!
# Absolute-Value Interpolation of Convex Functions and Symmetric Karamata Inequalities

Formalization under standard Lean axioms of Sections 1–3 of Darij Grinberg,
*Generalizations of Popoviciu's inequality* (`arXiv:0803.2958v1`, `main.tex`, lines 85–572):

1. **Jensen's inequality in uniform and weighted forms** (`jensen_weighted`, `jensen_uniform`):
   weighted and arithmetic-mean Jensen inequalities on finite tuples `Fin n → ℝ` in a convex
   subset `I ⊆ ℝ`, deriving the uniform inequality by specializing all weights to `1`.
2. **Monotonicity of adjacent secant slopes and piecewise-linear absolute-value interpolation**
   (`slope_le_adjacent`, `exists_abs_interpolation`): monotonicity of secant slopes
   `(f y - f x) / (y - x) ≤ (f z - f y) / (z - y)` for `x < y < z` with `x, z ∈ I`, and exact
   interpolation of any convex function `f` on the finite range of `x : Fin n → ℝ` as
   `f t = v * t + u + ∑ i, a i * |t - x i|` with nonnegative weights `a i ≥ 0`.
3. **Weighted and unweighted Karamata inequalities in symmetric form** (`weighted_karamata_symm`,
   `karamata_symm`): for zero-sum real weights `w` satisfying `0 ≤ ∑ k, w k * |z k - t|` at all
   nodes `t ∈ Set.range z`, evaluating at the extremal nodes forces `∑ k, w k * z k = 0`, and
   absolute-value interpolation yields `0 ≤ ∑ k, w k * f (z k)`; specializing to `(x, y)` with
   weights `(+1, -1)` gives the symmetric Karamata inequality.
4. **Equivalence between absolute-value dominance and majorization, and classical Karamata**
   (`majorizedBy_iff_forall_sum_abs_le`, `majorizedBy_iff_sum_abs_le_on_range`,
   `karamata_of_majorizedBy`): characterization of `TauCeti.MajorizedBy y x` via
   `∑ i, |y i - t| ≤ ∑ i, |x i - t|` (both globally for all `t : ℝ` and restricted to
   `t ∈ Set.range x ∪ Set.range y`), and deduction of the classical Karamata inequality from the
   symmetric form.

## Main declarations

All declarations live in `namespace Papers.«arxiv-0803.2958»`:

* `jensen_weighted`, `jensen_uniform`
* `slope_le_adjacent`, `exists_abs_interpolation`
* `weighted_karamata_symm`, `karamata_symm`
* `majorizedBy_iff_forall_sum_abs_le`, `majorizedBy_iff_sum_abs_le_on_range`,
  `karamata_of_majorizedBy`

## Source correspondence

Read against `main.tex` (`arXiv:0803.2958v1`, Sections 1–3,
lines 85–572):

* Section 1, Theorem 1a (`main.tex`, lines 88–99): `jensen_uniform`.
* Section 1, Theorem 1b (`main.tex`, lines 106–119): `jensen_weighted`.
* Section 2, Theorem 6 (`main.tex`, lines 261–403): `exists_abs_interpolation`.
* Section 2, Lemma 7 (`main.tex`, lines 406–435): `slope_le_adjacent`.
* Section 3, Theorem 8a (`main.tex`, lines 445–460, 484–492): `karamata_symm`.
* Section 3, Theorem 8b (`main.tex`, lines 465–482, 528–571, equations (1), (2), (3)):
  `weighted_karamata_symm`.
* Section 3, majorization remark and Theorem 9 (`main.tex`, lines 494–521):
  `majorizedBy_iff_forall_sum_abs_le`, `majorizedBy_iff_sum_abs_le_on_range`,
  `karamata_of_majorizedBy`.
-/

public section

open Finset

namespace Papers.arxiv_0803_2958

/-! ### 1. Uniform and weighted Jensen inequalities -/

/-- **Weighted Jensen's inequality**: for a function `f : ℝ → ℝ` convex on `I ⊆ ℝ`, points
`x : Fin n → ℝ` in `I`, and nonnegative weights `w : Fin n → ℝ` not all zero, the value of `f` at
the `w`-weighted mean of `x` is at most the `w`-weighted mean of `f ∘ x`. -/
theorem jensen_weighted {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {x w : Fin n → ℝ}
    (hf : ConvexOn ℝ I f) (hx : ∀ i, x i ∈ I) (hw : ∀ i, 0 ≤ w i) (hw_ne : ∃ i, w i ≠ 0) :
    f ((∑ i, w i * x i) / ∑ i, w i) ≤ (∑ i, w i * f (x i)) / ∑ i, w i := by
  obtain ⟨i₀, hi₀⟩ := hw_ne
  have hw_pos : 0 < ∑ i, w i :=
    sum_pos' (fun i _ ↦ hw i) ⟨i₀, mem_univ i₀, lt_of_le_of_ne (hw i₀) hi₀.symm⟩
  have hcm := hf.map_centerMass_le (t := univ) (w := w) (p := x)
    (fun i _ ↦ hw i) hw_pos (fun i _ ↦ hx i)
  simpa only [centerMass, smul_eq_mul, Function.comp_apply, div_eq_inv_mul] using hcm

/-- **Uniform Jensen's inequality**: for `0 < n`, a function `f : ℝ → ℝ` convex on `I ⊆ ℝ`, and
points `x : Fin n → ℝ` in `I`, the value of `f` at the arithmetic mean `(∑ i, x i) / n` is at
most the arithmetic mean `(∑ i, f (x i)) / n`. -/
theorem jensen_uniform {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {x : Fin n → ℝ}
    (hn : 0 < n) (hf : ConvexOn ℝ I f) (hx : ∀ i, x i ∈ I) :
    f ((∑ i, x i) / n) ≤ (∑ i, f (x i)) / n := by
  have hw := jensen_weighted hf hx (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    ⟨⟨0, hn⟩, one_ne_zero⟩
  simpa only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hw

/-! ### 2. Monotonicity of slopes and piecewise-linear absolute-value interpolation -/

/-- **Monotonicity of adjacent secant slopes**: if `f : ℝ → ℝ` is convex on `I ⊆ ℝ` and
`x < y < z` with `x, z ∈ I`, then `(f y - f x) / (y - x) ≤ (f z - f y) / (z - y)`. -/
theorem slope_le_adjacent {I : Set ℝ} {f : ℝ → ℝ} {x y z : ℝ}
    (hf : ConvexOn ℝ I f) (hx : x ∈ I) (hz : z ∈ I) (hxy : x < y) (hyz : y < z) :
    (f y - f x) / (y - x) ≤ (f z - f y) / (z - y) := by
  have hxy_pos : 0 < y - x := sub_pos.mpr hxy
  have hyz_pos : 0 < z - y := sub_pos.mpr hyz
  have hinv_xy : 0 < (y - x)⁻¹ := inv_pos.mpr hxy_pos
  have hinv_yz : 0 < (z - y)⁻¹ := inv_pos.mpr hyz_pos
  set w : Fin 2 → ℝ := ![(y - x)⁻¹, (z - y)⁻¹]
  set p : Fin 2 → ℝ := ![x, z]
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ by
    fin_cases i
    · exact hinv_xy.le
    · exact hinv_yz.le
  have hp_mem : ∀ i, p i ∈ I := fun i ↦ by
    fin_cases i
    · exact hx
    · exact hz
  have hj := jensen_weighted hf hp_mem hw_nonneg ⟨0, hinv_xy.ne'⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, w, p] at hj
  have hsum_pos : 0 < (y - x)⁻¹ + (z - y)⁻¹ := add_pos hinv_xy hinv_yz
  have hy_eq : ((y - x)⁻¹ * x + (z - y)⁻¹ * z) / ((y - x)⁻¹ + (z - y)⁻¹) = y := by
    have h1 : y - x ≠ 0 := hxy_pos.ne'
    have h2 : z - y ≠ 0 := hyz_pos.ne'
    have h3 : (y - x)⁻¹ + (z - y)⁻¹ ≠ 0 := hsum_pos.ne'
    field_simp
    ring
  rw [hy_eq, le_div_iff₀ hsum_pos] at hj
  have hdiff : (y - x)⁻¹ * (f y - f x) ≤ (z - y)⁻¹ * (f z - f y) := by linarith
  simpa only [div_eq_inv_mul] using hdiff

/-- Algebraic identity `max 0 r = (r + |r|) / 2` for real numbers. -/
private lemma max_zero_eq_half_add_abs (r : ℝ) : max 0 r = (r + |r|) / 2 := by
  rcases le_total 0 r with hr | hr
  · rw [max_eq_right hr, abs_of_nonneg hr]
    ring
  · rw [max_eq_left hr, abs_of_nonpos hr]
    ring

/-- Telescoping piecewise-linear representation on a strictly increasing tuple `y : Fin k → ℝ` of
length `k ≥ 2`. -/
private lemma sorted_abs_interpolation_ge_two {k : ℕ} (hk : 2 ≤ k) {I : Set ℝ} {f : ℝ → ℝ}
    {y : Fin k → ℝ} (hf : ConvexOn ℝ I f) (hy_mem : ∀ j, y j ∈ I) (hy_mono : StrictMono y) :
    ∃ (u v : ℝ) (b : Fin k → ℝ),
      (∀ i, 0 ≤ b i) ∧ ∀ j : Fin k, f (y j) = v * y j + u + ∑ i, b i * |y j - y i| := by
  have hk0 : 0 < k := by omega
  let z : ℕ → ℝ := fun m ↦ if hm : m < k then y ⟨m, hm⟩ else 0
  have hz_eq : ∀ m (hm : m < k), z m = y ⟨m, hm⟩ := fun m hm ↦ dite_eq_left hm
  have hz_mem : ∀ m < k, z m ∈ I := fun m hm ↦ by
    rw [hz_eq m hm]
    exact hy_mem ⟨m, hm⟩
  have hz_lt : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → m₂ < k → z m₁ < z m₂ := by
    intro m₁ m₂ h12 h2k
    rw [hz_eq m₁ (h12.trans h2k), hz_eq m₂ h2k]
    exact hy_mono (Fin.mk_lt_mk.mpr h12)
  let s : ℕ → ℝ := fun m ↦ (f (z (m + 1)) - f (z m)) / (z (m + 1) - z m)
  let α : ℕ → ℝ := fun r ↦
    if r = 0 then 0 else if r + 1 < k then s r - s (r - 1) else 0
  have hα_nonneg : ∀ r < k, 0 ≤ α r := by
    intro r hr
    dsimp only [α]
    split_ifs with hr0 hr1
    · exact le_rfl
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hr_sub : r - 1 + 1 = r := Nat.sub_add_cancel hr_pos
      dsimp only [s]
      rw [hr_sub, sub_nonneg]
      exact slope_le_adjacent hf (hz_mem (r - 1) (by omega)) (hz_mem (r + 1) hr1)
        (hz_lt (by omega) hr) (hz_lt (Nat.lt_succ_self r) hr1)
    · exact le_rfl
  have hs_tel : ∀ m : ℕ, m + 1 < k → s m = s 0 + ∑ r ∈ Ico 1 (m + 1), α r := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_Ico_succ_top (by omega : 1 ≤ m + 1), ← add_assoc, ← ih (by omega)]
      have hαm : α (m + 1) = s (m + 1) - s m := by
        dsimp only [α]
        rw [ite_eq_right (Nat.succ_ne_zero m), ite_eq_left hm]
        simp
      rw [hαm]
      ring
  have hf_tel : ∀ j : ℕ, j < k →
      f (z j) = f (z 0) + s 0 * (z j - z 0) + ∑ r ∈ Ico 1 j, α r * (z j - z r) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < k := Nat.lt_of_succ_lt hj
      have hstep : f (z (j + 1)) - f (z j) = s j * (z (j + 1) - z j) := by
        have hpos : z (j + 1) - z j ≠ 0 := (sub_pos.mpr (hz_lt (Nat.lt_succ_self j) hj)).ne'
        dsimp only [s]
        exact (div_mul_cancel₀ _ hpos).symm
      have hf_succ : f (z (j + 1)) = f (z j) + s j * (z (j + 1) - z j) := by linarith
      rw [hf_succ, ih hj', hs_tel j hj]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp only [Ico_eq_empty_of_le (Nat.zero_le 1), Ico_eq_empty_of_le (le_refl 1), sum_empty,
          add_zero]
        ring
      · have hsplit :
            ∑ r ∈ Ico 1 (j + 1), α r * (z (j + 1) - z r) =
              ∑ r ∈ Ico 1 j, α r * (z j - z r) +
                (∑ r ∈ Ico 1 (j + 1), α r) * (z (j + 1) - z j) := by
          rw [sum_Ico_succ_top hjpos, sum_Ico_succ_top hjpos, add_mul]
          have hsum_add :
              ∑ r ∈ Ico 1 j, α r * (z (j + 1) - z r) =
                ∑ r ∈ Ico 1 j, α r * (z j - z r) +
                  (∑ r ∈ Ico 1 j, α r) * (z (j + 1) - z j) := by
            rw [sum_mul, ← sum_add_distrib]
            refine sum_congr rfl fun r _ ↦ ?_
            ring
          rw [hsum_add]
          ring
        linarith
  have hmax_sum : ∀ j : Fin k,
      ∑ r ∈ Ico 1 j.val, α r * (y j - z r) =
        ∑ i : Fin k, α i.val * max 0 (y j - y i) := by
    intro j
    have hfilter :
        ∑ i : Fin k, α i.val * max 0 (y j - y i) =
          ∑ i ∈ univ.filter (fun i : Fin k ↦ 1 ≤ i.val ∧ i.val < j.val),
            α i.val * (y j - y i) := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hcond : 1 ≤ i.val ∧ i.val < j.val
      · rw [ite_eq_left hcond,
          max_eq_right (sub_nonneg.mpr (hy_mono (Fin.mk_lt_mk.mpr hcond.2)).le)]
      · rw [ite_eq_right hcond]
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · have hα0 : α i.val = 0 := by simp [α, hi0]
          rw [hα0, zero_mul]
        · have hji : j ≤ i := Fin.le_def.mpr (by omega)
          rw [max_eq_left (sub_nonpos.mpr (hy_mono.monotone hji)), mul_zero]
    rw [hfilter]
    refine sum_bij (fun r hr ↦ ⟨r, (mem_Ico.mp hr).2.trans j.isLt⟩)
      (fun r hr ↦ by simp only [mem_filter, mem_univ, true_and]; exact mem_Ico.mp hr)
      (fun r₁ _ r₂ _ h ↦ congrArg Fin.val h)
      (fun i hi ↦ ⟨i.val, mem_Ico.mpr (mem_filter.mp hi).2, Fin.eta i i.isLt⟩)
      (fun r hr ↦ by rw [hz_eq r ((mem_Ico.mp hr).2.trans j.isLt)])
  let b : Fin k → ℝ := fun i ↦ α i.val / 2
  let v : ℝ := s 0 + ∑ i : Fin k, b i
  let u : ℝ := f (y ⟨0, hk0⟩) - s 0 * y ⟨0, hk0⟩ - ∑ i : Fin k, b i * y i
  refine ⟨u, v, b, fun i ↦ div_nonneg (hα_nonneg i.val i.isLt) zero_le_two, fun j ↦ ?_⟩
  have hfj := hf_tel j.val j.isLt
  rw [hz_eq j.val j.isLt, Fin.eta j j.isLt, hz_eq 0 hk0, hmax_sum j] at hfj
  have hmax_expand :
      ∑ i : Fin k, α i.val * max 0 (y j - y i) =
        (∑ i : Fin k, b i) * y j - ∑ i : Fin k, b i * y i +
          ∑ i : Fin k, b i * |y j - y i| := by
    have hterm : ∀ i : Fin k,
        α i.val * max 0 (y j - y i) =
          b i * y j - b i * y i + b i * |y j - y i| := fun i ↦ by
      rw [max_zero_eq_half_add_abs]
      dsimp only [b]
      ring
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  rw [hfj, hmax_expand]
  dsimp only [u, v]
  ring

/-- **Piecewise-linear absolute-value interpolation of convex functions**: for any function
`f : ℝ → ℝ` convex on `I ⊆ ℝ` and any finite tuple `x : Fin n → ℝ` of points in `I`, there exist
real constants `u, v : ℝ` and nonnegative coefficients `a : Fin n → ℝ` (`0 ≤ a i`) such that
`f t = v * t + u + ∑ i, a i * |t - x i|` for every `t ∈ Set.range x`. -/
theorem exists_abs_interpolation {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {x : Fin n → ℝ}
    (hf : ConvexOn ℝ I f) (hx : ∀ i, x i ∈ I) :
    ∃ (u v : ℝ) (a : Fin n → ℝ),
      (∀ i, 0 ≤ a i) ∧ ∀ t ∈ Set.range x, f t = v * t + u + ∑ i, a i * |t - x i| := by
  classical
  set S : Finset ℝ := univ.image x
  let k : ℕ := #S
  have hk_card : S.card = k := rfl
  let e : Fin k ≃o S := S.orderIsoOfFin hk_card
  let y : Fin k → ℝ := fun j ↦ (e j).1
  have hy_mono : StrictMono y := fun j₁ j₂ hj ↦ e.strictMono hj
  have hy_mem_S : ∀ j : Fin k, y j ∈ S := fun j ↦ (e j).2
  have hy_mem_I : ∀ j : Fin k, y j ∈ I := fun j ↦ by
    obtain ⟨i, _, hi⟩ := mem_image.mp (hy_mem_S j)
    exact hi ▸ hx i
  have hsorted : ∃ (u v : ℝ) (b : Fin k → ℝ),
      (∀ j, 0 ≤ b j) ∧ ∀ j : Fin k, f (y j) = v * y j + u + ∑ r, b r * |y j - y r| := by
    rcases k with _ | _ | k'
    · exact ⟨0, 0, fun _ ↦ 0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
    · refine ⟨f (y 0), 0, fun _ ↦ 0, fun _ ↦ le_rfl, fun j ↦ ?_⟩
      fin_cases j
      simp
    · exact sorted_abs_interpolation_ge_two (by omega) hf hy_mem_I hy_mono
  obtain ⟨u, v, b, hb_nonneg, hb_eq⟩ := hsorted
  have hrep : ∀ j : Fin k, ∃ i : Fin n, x i = y j := fun j ↦ by
    obtain ⟨i, _, hi⟩ := mem_image.mp (hy_mem_S j)
    exact ⟨i, hi⟩
  choose rep hrep_spec using hrep
  have hrep_inj : Function.Injective rep := fun j₁ j₂ h ↦
    hy_mono.injective (by rw [← hrep_spec j₁, ← hrep_spec j₂, h])
  set a : Fin n → ℝ := fun i ↦
    if h : ∃ j : Fin k, rep j = i then b (Classical.choose h) else 0
  have ha_rep : ∀ j : Fin k, a (rep j) = b j := fun j ↦ by
    have hex : ∃ j' : Fin k, rep j' = rep j := ⟨j, rfl⟩
    dsimp only [a]
    rw [dite_eq_left hex, hrep_inj (Classical.choose_spec hex)]
  have ha_nonneg : ∀ i : Fin n, 0 ≤ a i := fun i ↦ by
    dsimp only [a]
    split_ifs with h
    · exact hb_nonneg _
    · exact le_rfl
  refine ⟨u, v, a, ha_nonneg, ?_⟩
  rintro t ⟨i₀, rfl⟩
  have hx_mem_S : x i₀ ∈ S := mem_image_of_mem x (mem_univ i₀)
  let j₀ : Fin k := e.symm ⟨x i₀, hx_mem_S⟩
  have hyj₀ : y j₀ = x i₀ := by
    change (e (e.symm ⟨x i₀, hx_mem_S⟩)).1 = x i₀
    simp
  have hsum_eq : ∑ i : Fin n, a i * |x i₀ - x i| = ∑ r : Fin k, b r * |x i₀ - y r| := by
    have hmap : ∑ r : Fin k, b r * |x i₀ - y r| =
        ∑ i ∈ univ.image rep, a i * |x i₀ - x i| := by
      rw [sum_image (fun r₁ _ r₂ _ h ↦ hrep_inj h)]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [ha_rep r, hrep_spec r]
    rw [hmap]
    refine (sum_subset (subset_univ _) fun i _ hi_not ↦ ?_).symm
    have hno : ¬ ∃ r : Fin k, rep r = i := by
      intro ⟨r, hr⟩
      exact hi_not (mem_image.mpr ⟨r, mem_univ r, hr⟩)
    dsimp only [a]
    rw [dite_eq_right hno, zero_mul]
  rw [hsum_eq, ← hyj₀]
  exact hb_eq j₀

/-! ### 3. Weighted and unweighted symmetric Karamata inequalities -/

/-- **Weighted Karamata inequality in symmetric form**: if `0 < N`, `f : ℝ → ℝ` is convex on
`I ⊆ ℝ`, `z : Fin N → ℝ` takes values in `I`, and `w : Fin N → ℝ` satisfies `∑ k, w k = 0` and
`0 ≤ ∑ k, w k * |z k - t|` for every `t ∈ Set.range z`, then `0 ≤ ∑ k, w k * f (z k)`. -/
theorem weighted_karamata_symm {N : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {z w : Fin N → ℝ}
    (hN : 0 < N) (hf : ConvexOn ℝ I f) (hz : ∀ k, z k ∈ I)
    (hw_sum : ∑ k, w k = 0) (hw_abs : ∀ t ∈ Set.range z, 0 ≤ ∑ k, w k * |z k - t|) :
    0 ≤ ∑ k, w k * f (z k) := by
  classical
  have hne : (univ.image z).Nonempty := ⟨z ⟨0, hN⟩, mem_image_of_mem z (mem_univ _)⟩
  let tmax : ℝ := (univ.image z).max' hne
  let tmin : ℝ := (univ.image z).min' hne
  have htmax_range : tmax ∈ Set.range z := by
    obtain ⟨k, _, hk⟩ := mem_image.mp ((univ.image z).max'_mem hne)
    exact ⟨k, hk⟩
  have htmin_range : tmin ∈ Set.range z := by
    obtain ⟨k, _, hk⟩ := mem_image.mp ((univ.image z).min'_mem hne)
    exact ⟨k, hk⟩
  have hwz_nonpos : ∑ k, w k * z k ≤ 0 := by
    have h1 := hw_abs tmax htmax_range
    have habs_max : ∀ k : Fin N, w k * |z k - tmax| = w k * tmax - w k * z k := fun k ↦ by
      have hle : z k ≤ tmax := le_max' (univ.image z) (z k) (mem_image_of_mem z (mem_univ k))
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    simp_rw [habs_max, sum_sub_distrib, ← sum_mul, hw_sum, zero_mul, zero_sub] at h1
    linarith
  have hwz_nonneg : 0 ≤ ∑ k, w k * z k := by
    have h2 := hw_abs tmin htmin_range
    have habs_min : ∀ k : Fin N, w k * |z k - tmin| = w k * z k - w k * tmin := fun k ↦ by
      have hge : tmin ≤ z k := min'_le (univ.image z) (z k) (mem_image_of_mem z (mem_univ k))
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      ring
    simp_rw [habs_min, sum_sub_distrib, ← sum_mul, hw_sum, zero_mul, sub_zero] at h2
    exact h2
  have hwz_eq : ∑ k, w k * z k = 0 := le_antisymm hwz_nonpos hwz_nonneg
  obtain ⟨u, v, a, ha_nonneg, hf_interp⟩ := exists_abs_interpolation hf hz
  have hsum_expand :
      ∑ k : Fin N, w k * f (z k) =
        v * (∑ k, w k * z k) + u * (∑ k, w k) +
          ∑ i : Fin N, a i * ∑ k : Fin N, w k * |z k - z i| := by
    have hfk : ∀ k : Fin N,
        w k * f (z k) =
          v * (w k * z k) + u * w k + ∑ i : Fin N, a i * (w k * |z k - z i|) := fun k ↦ by
      rw [hf_interp (z k) ⟨k, rfl⟩]
      simp only [mul_add, mul_sum]
      congr 1
      · ring
      · refine sum_congr rfl fun i _ ↦ ?_
        ring
    simp_rw [hfk, sum_add_distrib, ← mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ (mul_sum univ _ (a i)).symm
  rw [hsum_expand, hwz_eq, hw_sum, mul_zero, mul_zero, add_zero, zero_add]
  exact sum_nonneg fun i _ ↦ mul_nonneg (ha_nonneg i) (hw_abs (z i) ⟨i, rfl⟩)

/-- **Karamata's inequality in symmetric form**: if `0 < n`, `f : ℝ → ℝ` is convex on `I ⊆ ℝ`,
`x, y : Fin n → ℝ` take values in `I`, and `∑ i, |y i - t| ≤ ∑ i, |x i - t|` holds for every
`t ∈ Set.range x ∪ Set.range y`, then `∑ i, f (y i) ≤ ∑ i, f (x i)`. -/
theorem karamata_symm {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {x y : Fin n → ℝ}
    (hn : 0 < n) (hf : ConvexOn ℝ I f) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (habs : ∀ t ∈ Set.range x ∪ Set.range y, ∑ i, |y i - t| ≤ ∑ i, |x i - t|) :
    ∑ i, f (y i) ≤ ∑ i, f (x i) := by
  let z : Fin (n + n) → ℝ := Fin.append x y
  let w : Fin (n + n) → ℝ := Fin.append (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ (-1 : ℝ))
  have hz_mem : ∀ k : Fin (n + n), z k ∈ I := fun k ↦ by
    induction k using Fin.addCases with
    | left i => simpa only [z, Fin.append_left] using hx i
    | right i => simpa only [z, Fin.append_right] using hy i
  have hw_sum : ∑ k : Fin (n + n), w k = 0 := by
    rw [Fin.sum_univ_add]
    simp only [w, Fin.append_left, Fin.append_right, sum_neg_distrib, add_neg_cancel]
  have hw_abs : ∀ t ∈ Set.range z, 0 ≤ ∑ k : Fin (n + n), w k * |z k - t| := by
    rintro t ⟨k, rfl⟩
    have ht_mem : z k ∈ Set.range x ∪ Set.range y := by
      induction k using Fin.addCases with
      | left i => exact Or.inl ⟨i, by simp only [z, Fin.append_left]⟩
      | right i => exact Or.inr ⟨i, by simp only [z, Fin.append_right]⟩
    have hle := habs (z k) ht_mem
    rw [Fin.sum_univ_add]
    simp only [z, w, Fin.append_left, Fin.append_right, one_mul, neg_one_mul, sum_neg_distrib]
    linarith
  have hmain := weighted_karamata_symm (Nat.add_pos_left hn n) hf hz_mem hw_sum hw_abs
  rw [Fin.sum_univ_add] at hmain
  simp only [z, w, Fin.append_left, Fin.append_right, one_mul, neg_one_mul, sum_neg_distrib]
    at hmain
  linarith

/-! ### 4. Equivalence with majorization and classical Karamata -/

section Majorization

open TauCeti

/-- Pointwise identity `2 * max 0 (s - t) = (s - t) + |s - t|` summed over `Fin n`. -/
private lemma two_mul_sum_max_sub_eq {n : ℕ} (v : Fin n → ℝ) (t : ℝ) :
    2 * ∑ i : Fin n, max (0 : ℝ) (v i - t) = ∑ i : Fin n, (v i - t) + ∑ i : Fin n, |v i - t| := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases le_total 0 (v i - t) with h | h
  · rw [max_eq_right h, abs_of_nonneg h]
    ring
  · rw [max_eq_left h, abs_of_nonpos h]
    ring

/-- Global absolute-value dominance `∀ t : ℝ, ∑ i, |y i - t| ≤ ∑ i, |x i - t|` forces equal total
sums `∑ i, y i = ∑ i, x i`. -/
private lemma sum_eq_of_forall_sum_abs_le {n : ℕ} {x y : Fin n → ℝ}
    (habs : ∀ t : ℝ, ∑ i, |y i - t| ≤ ∑ i, |x i - t|) :
    ∑ i, y i = ∑ i, x i := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let S : Finset ℝ := univ.image x ∪ univ.image y
  have hSne : S.Nonempty := ⟨x ⟨0, hn⟩, mem_union_left _ (mem_image_of_mem x (mem_univ _))⟩
  let tmax : ℝ := S.max' hSne
  let tmin : ℝ := S.min' hSne
  have hx_le : ∀ i, x i ≤ tmax := fun i ↦
    le_max' S (x i) (mem_union_left _ (mem_image_of_mem x (mem_univ i)))
  have hy_le : ∀ i, y i ≤ tmax := fun i ↦
    le_max' S (y i) (mem_union_right _ (mem_image_of_mem y (mem_univ i)))
  have hx_ge : ∀ i, tmin ≤ x i := fun i ↦
    min'_le S (x i) (mem_union_left _ (mem_image_of_mem x (mem_univ i)))
  have hy_ge : ∀ i, tmin ≤ y i := fun i ↦
    min'_le S (y i) (mem_union_right _ (mem_image_of_mem y (mem_univ i)))
  have h1 := habs tmax
  have h1y : ∑ i, |y i - tmax| = ∑ i : Fin n, tmax - ∑ i, y i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonpos (sub_nonpos.mpr (hy_le i)), neg_sub]
  have h1x : ∑ i, |x i - tmax| = ∑ i : Fin n, tmax - ∑ i, x i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonpos (sub_nonpos.mpr (hx_le i)), neg_sub]
  rw [h1y, h1x] at h1
  have h2 := habs tmin
  have h2y : ∑ i, |y i - tmin| = ∑ i, y i - ∑ i : Fin n, tmin := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ abs_of_nonneg (sub_nonneg.mpr (hy_ge i))
  have h2x : ∑ i, |x i - tmin| = ∑ i, x i - ∑ i : Fin n, tmin := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ abs_of_nonneg (sub_nonneg.mpr (hx_ge i))
  rw [h2y, h2x] at h2
  linarith

/-- The convex function `s ↦ |s - t|` is globally convex on `Set.univ`. -/
private lemma convexOn_univ_abs_sub (t : ℝ) : ConvexOn ℝ Set.univ (fun s : ℝ ↦ |s - t|) := by
  refine ⟨convex_univ, fun a _ b _ p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlin : p * a + q * b - t = p * (a - t) + q * (b - t) := by
    calc p * a + q * b - t = p * a + q * b - (p + q) * t := by rw [hpq, one_mul]
      _ = p * (a - t) + q * (b - t) := by ring
  rw [hlin]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq])

/-- **Global absolute-value characterization of majorization**: `MajorizedBy y x` holds if and only
if `∑ i, |y i - t| ≤ ∑ i, |x i - t|` holds for every `t : ℝ`. -/
theorem majorizedBy_iff_forall_sum_abs_le {n : ℕ} {x y : Fin n → ℝ} :
    MajorizedBy y x ↔ ∀ t : ℝ, ∑ i, |y i - t| ≤ ∑ i, |x i - t| := by
  refine ⟨fun hmaj t ↦
    hmaj.sum_comp_le_of_convexOn (convexOn_univ_abs_sub t) (fun _ ↦ Set.mem_univ _), fun habs ↦ ?_⟩
  have hsum : ∑ i, y i = ∑ i, x i := sum_eq_of_forall_sum_abs_le habs
  rw [majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, weaklySubmajorizedBy_iff]
  refine ⟨fun k ↦ ?_, hsum⟩
  rw [← prefixSum_min k (decSort y), ← prefixSum_min k (decSort x)]
  set m := min k n
  have hm_le : m ≤ n := min_le_right k n
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · simp [hm0]
  have hm_lt : m - 1 < n := by omega
  let t : ℝ := decSort x ⟨m - 1, hm_lt⟩
  have hcard : #(univ.filter fun i : Fin n ↦ i.val < m) = m := by
    have hbij : (univ.filter fun i : Fin n ↦ i.val < m) = univ.map (Fin.castLEEmb hm_le) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, card_map, card_fin]
  have hmax_le : ∑ i : Fin n, max (0 : ℝ) (y i - t) ≤ ∑ i : Fin n, max (0 : ℝ) (x i - t) := by
    have hly := two_mul_sum_max_sub_eq y t
    have hlx := two_mul_sum_max_sub_eq x t
    have hsub_eq : ∑ i : Fin n, (y i - t) = ∑ i : Fin n, (x i - t) := by
      rw [sum_sub_distrib, sum_sub_distrib, hsum]
    linarith [habs t]
  have hperm_y : ∑ i : Fin n, max (0 : ℝ) (decSort y i - t) =
      ∑ i : Fin n, max (0 : ℝ) (y i - t) := by
    obtain ⟨σ, hσ⟩ := exists_perm_decSort y
    rw [hσ]
    exact Equiv.sum_comp σ (fun i ↦ max (0 : ℝ) (y i - t))
  have hperm_x : ∑ i : Fin n, max (0 : ℝ) (decSort x i - t) =
      ∑ i : Fin n, max (0 : ℝ) (x i - t) := by
    obtain ⟨σ, hσ⟩ := exists_perm_decSort x
    rw [hσ]
    exact Equiv.sum_comp σ (fun i ↦ max (0 : ℝ) (x i - t))
  have hy_low : prefixSum m (decSort y) - (m : ℝ) * t ≤
      ∑ i : Fin n, max (0 : ℝ) (decSort y i - t) := by
    have hsub : prefixSum m (decSort y) - (m : ℝ) * t =
        ∑ i : Fin n with i.val < m, (decSort y i - t) := by
      rw [prefixSum_def, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul]
    rw [hsub]
    calc ∑ i : Fin n with i.val < m, (decSort y i - t)
        ≤ ∑ i : Fin n with i.val < m, max (0 : ℝ) (decSort y i - t) :=
          sum_le_sum fun i _ ↦ le_max_right 0 _
      _ ≤ ∑ i : Fin n, max (0 : ℝ) (decSort y i - t) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ univ) (fun _ _ _ ↦ le_max_left 0 _)
  have hx_exact : ∑ i : Fin n, max (0 : ℝ) (decSort x i - t) =
      prefixSum m (decSort x) - (m : ℝ) * t := by
    rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ i.val < m)]
    have htail : ∑ i : Fin n with ¬ i.val < m, max (0 : ℝ) (decSort x i - t) = 0 := by
      refine sum_eq_zero fun i hi ↦ max_eq_left (sub_nonpos.mpr ?_)
      have him : ¬ i.val < m := (mem_filter.mp hi).2
      exact decSort_antitone x (Fin.le_def.mpr (show m - 1 ≤ i.val by omega))
    rw [htail, add_zero]
    have hhead : ∑ i : Fin n with i.val < m, max (0 : ℝ) (decSort x i - t) =
        ∑ i : Fin n with i.val < m, (decSort x i - t) := by
      refine sum_congr rfl fun i hi ↦ max_eq_right (sub_nonneg.mpr ?_)
      have him : i.val < m := (mem_filter.mp hi).2
      exact decSort_antitone x (Fin.le_def.mpr (show i.val ≤ m - 1 by omega))
    rw [hhead, sum_sub_distrib, ← prefixSum_def, sum_const, hcard, nsmul_eq_mul]
  linarith

/-- **Finite-node absolute-value characterization of majorization**: `MajorizedBy y x` holds if and
only if `∑ i, |y i - t| ≤ ∑ i, |x i - t|` holds for every `t ∈ Set.range x ∪ Set.range y`. -/
theorem majorizedBy_iff_sum_abs_le_on_range {n : ℕ} {x y : Fin n → ℝ} :
    MajorizedBy y x ↔
      ∀ t ∈ Set.range x ∪ Set.range y, ∑ i, |y i - t| ≤ ∑ i, |x i - t| := by
  rw [majorizedBy_iff_forall_sum_abs_le]
  refine ⟨fun h t _ ↦ h t, fun h t ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  exact karamata_symm (f := fun s : ℝ ↦ |s - t|) hn (convexOn_univ_abs_sub t)
    (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _) h

end Majorization

/-- **Karamata's majorization inequality**: if `0 < n`, `f : ℝ → ℝ` is convex on `I ⊆ ℝ`,
`x, y : Fin n → ℝ` take values in `I`, and `TauCeti.MajorizedBy y x` (`x ≻ y`), then
`∑ i, f (y i) ≤ ∑ i, f (x i)`. -/
theorem karamata_of_majorizedBy {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {x y : Fin n → ℝ}
    (hn : 0 < n) (hf : ConvexOn ℝ I f) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (hmaj : TauCeti.MajorizedBy y x) :
    ∑ i, f (y i) ≤ ∑ i, f (x i) :=
  karamata_symm hn hf hx hy (majorizedBy_iff_sum_abs_le_on_range.mp hmaj)

end Papers.arxiv_0803_2958
