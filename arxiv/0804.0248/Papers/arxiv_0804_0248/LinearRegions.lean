module

public import Papers.arxiv_0804_0248.LinearSystems

/-!
# Eigenvector Configurations `(a)`–`(b)` and Basin Characterizations (`arXiv:0804.0248v1`, Sec. 4.3)

Formalization of the first half of Section 4.3 (`\label{section: EVCRegions}`, lines 1135–1261) of
Judy Day, Jonathan Rubin, and Carson C. Chow, *Competition between transients in the rate of
approach to a fixed point* (`arXiv:0804.0248v1`, DOI `10.1137/080718929`,
`Day_Article.tex`, `CC-PDDC`), proved under standard Lean axioms:

1. **Basis expansion and `basinPos` characterizations**:
   - `evcExpansion`: coordinates `(c₁, c₂)` with `p = c₁ • (1, v₂) + c₂ • (1, w₂)`.
   - Exact characterizations of `basinPos (linearF A) (linearG A)` for EVCs `(a)` (`w₂ < 0 < v₂`),
     `(b)` (`0 < v₂ < w₂`), `(c)` (`0 < w₂ < v₂`), and `(d)` (Case 2b(i), `v = (1, v₂)` with
     `v₂ ≥ 0`, `vBar = (0, vBar₂)` with `vBar₂ > 0`).
2. **Geometric regions of tolerance and boundary exclusions for EVCs `(a)` and `(b)`**:
   - **EVC `(a)`**: Region 1a (`y_r = 0`) subregions `evcARegion1aI`, `evcARegion1aII`,
     `evcARegion1aIII`, empty fourth wedge, and `NotExhibitsTolerance` ("None"); Regions 2a
     (`0 < y_r < v₂ * x_r`), 3a (`v₂ * x_r < y_r`), and `0 < y_r` (`evcATolRegion`), nonemptiness,
     and boundedness.
   - **EVC `(b)`**: Regions 1b (`y_r = 0`), 2b (`0 < y_r < v₂ * x_r`), and 3b
     (`v₂ * x_r < y_r < w₂ * x_r`) (`evcBTolRegion`), unboundedness, and boundary non-tolerance at
     `y_r = w₂ * x_r`.

## Main declarations

- `Papers.«arxiv-0804.0248».evcExpansion`
- `Papers.«arxiv-0804.0248».evcA_basinPos_eq`, `Papers.«arxiv-0804.0248».evcB_basinPos_eq`,
  `Papers.«arxiv-0804.0248».evcC_basinPos_eq`, `Papers.«arxiv-0804.0248».evcD_basinPos_eq`
- `Papers.«arxiv-0804.0248».evcARegion1aI`, `Papers.«arxiv-0804.0248».evcARegion1aII`,
  `Papers.«arxiv-0804.0248».evcARegion1aIII`, `Papers.«arxiv-0804.0248».evcATolRegion`,
  `Papers.«arxiv-0804.0248».evcBTolRegion`
- `Papers.«arxiv-0804.0248».evcA_region1a_notExhibitsTolerance`,
  `Papers.«arxiv-0804.0248».evcA_exhibitsTolerance_iff`,
  `Papers.«arxiv-0804.0248».evcB_exhibitsTolerance_iff`

## Source correspondence

- `Day_Article.tex`:
  - Section 4.3 (`\label{section: EVCRegions}`, lines 1135–1261): EVCs `(a)`–`(b)`, Regions `1a–3a`,
    `1b–3b`.

## Formalization notes

None for the declarations in this module.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_0804_0248

/-! ### 1. EVC Basis Expansion and Nonnegativity Helpers -/

section ExpansionAndHelpers

/-- Coordinates `(c₁, c₂)` of `p : ℝ × ℝ` in the basis `v = (1, v₂)`, `w = (1, w₂)` with
`v₂ ≠ w₂`, satisfying `p = c₁ • (1, v₂) + c₂ • (1, w₂)`. -/
noncomputable def evcExpansion (v₂ w₂ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((w₂ * p.1 - p.2) / (w₂ - v₂), (p.2 - v₂ * p.1) / (w₂ - v₂))

/-- Explicit defining formula for `evcExpansion`. -/
theorem evcExpansion_def (v₂ w₂ : ℝ) (p : ℝ × ℝ) :
    evcExpansion v₂ w₂ p = ((w₂ * p.1 - p.2) / (w₂ - v₂), (p.2 - v₂ * p.1) / (w₂ - v₂)) := by
  rfl

/-- Evaluation of `evcExpansion`. -/
@[simp, grind =]
theorem evcExpansion_apply (v₂ w₂ : ℝ) (p : ℝ × ℝ) :
    evcExpansion v₂ w₂ p = ((w₂ * p.1 - p.2) / (w₂ - v₂), (p.2 - v₂ * p.1) / (w₂ - v₂)) := by
  rfl

/-- Coordinate sum identity `(c₁ + c₂) = p.1` for `evcExpansion` when `v₂ ≠ w₂`. -/
theorem evcExpansion_fst_add_snd {v₂ w₂ : ℝ} (hne : v₂ ≠ w₂) (p : ℝ × ℝ) :
    (evcExpansion v₂ w₂ p).1 + (evcExpansion v₂ w₂ p).2 = p.1 := by
  have hdiff : w₂ - v₂ ≠ 0 := sub_ne_zero.mpr hne.symm
  simp only [evcExpansion_apply]
  field_simp [hdiff]
  ring

/-- Basis reconstruction `p = c₁ • (1, v₂) + c₂ • (1, w₂)` for `evcExpansion` when `v₂ ≠ w₂`. -/
theorem smul_add_smul_evcExpansion {v₂ w₂ : ℝ} (hne : v₂ ≠ w₂) (p : ℝ × ℝ) :
    p = (evcExpansion v₂ w₂ p).1 • (1, v₂) + (evcExpansion v₂ w₂ p).2 • (1, w₂) := by
  have hdiff : w₂ - v₂ ≠ 0 := sub_ne_zero.mpr hne.symm
  ext <;> simp only [evcExpansion_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, mul_one] <;> field_simp [hdiff] <;> ring

/-- Uniqueness characterization `p = c₁ • (1, v₂) + c₂ • (1, w₂) ↔ (c₁, c₂) = evcExpansion`
when `v₂ ≠ w₂`. -/
theorem eq_smul_add_smul_iff_evcExpansion {v₂ w₂ : ℝ} (hne : v₂ ≠ w₂) (p : ℝ × ℝ)
    (c₁ c₂ : ℝ) :
    p = c₁ • (1, v₂) + c₂ • (1, w₂) ↔ (c₁, c₂) = evcExpansion v₂ w₂ p := by
  constructor
  · intro hp
    have hdiff : w₂ - v₂ ≠ 0 := sub_ne_zero.mpr hne.symm
    have h1 : p.1 = c₁ + c₂ := by simpa [smul_eq_mul] using congrArg Prod.fst hp
    have h2 : p.2 = c₁ * v₂ + c₂ * w₂ := by simpa [smul_eq_mul] using congrArg Prod.snd hp
    refine Prod.ext ?_ ?_ <;> simp only [evcExpansion_apply] <;> rw [eq_div_iff hdiff, h1, h2] <;>
      ring
  · intro hc
    have hc1 : c₁ = (evcExpansion v₂ w₂ p).1 := congrArg Prod.fst hc
    have hc2 : c₂ = (evcExpansion v₂ w₂ p).2 := congrArg Prod.snd hc
    rw [hc1, hc2]
    exact smul_add_smul_evcExpansion hne p

/-- Coordinate difference `(evcExpansion v₂ w₂ p).1 - (evcExpansion v₂ w₂ q).1`. -/
theorem evcExpansion_fst_sub {v₂ w₂ : ℝ} (p q : ℝ × ℝ) :
    (evcExpansion v₂ w₂ p).1 - (evcExpansion v₂ w₂ q).1 =
      (w₂ * (p.1 - q.1) - (p.2 - q.2)) / (w₂ - v₂) := by
  simp only [evcExpansion_apply]
  ring

/-- Coordinate difference `(evcExpansion v₂ w₂ p).2 - (evcExpansion v₂ w₂ q).2`. -/
theorem evcExpansion_snd_sub {v₂ w₂ : ℝ} (p q : ℝ × ℝ) :
    (evcExpansion v₂ w₂ p).2 - (evcExpansion v₂ w₂ q).2 =
      ((p.2 - q.2) - v₂ * (p.1 - q.1)) / (w₂ - v₂) := by
  simp only [evcExpansion_apply]
  ring

/-- Sign equivalence for `(evcExpansion v₂ w₂ p).1 < (evcExpansion v₂ w₂ q).1` when `w₂ < v₂`. -/
theorem evcExpansion_fst_lt_iff_of_lt {v₂ w₂ : ℝ} (hwv : w₂ < v₂) (p q : ℝ × ℝ) :
    (evcExpansion v₂ w₂ p).1 < (evcExpansion v₂ w₂ q).1 ↔
      p.2 < q.2 + w₂ * (p.1 - q.1) := by
  have hneg : w₂ - v₂ < 0 := sub_neg.mpr hwv
  rw [← sub_neg, evcExpansion_fst_sub, div_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inl ⟨by linarith, hneg⟩

/-- Sign equivalence for `(evcExpansion v₂ w₂ q).2 < (evcExpansion v₂ w₂ p).2` when `w₂ < v₂`. -/
theorem evcExpansion_snd_gt_iff_of_lt {v₂ w₂ : ℝ} (hwv : w₂ < v₂) (p q : ℝ × ℝ) :
    (evcExpansion v₂ w₂ q).2 < (evcExpansion v₂ w₂ p).2 ↔
      p.2 < q.2 + v₂ * (p.1 - q.1) := by
  have hneg : w₂ - v₂ < 0 := sub_neg.mpr hwv
  rw [← sub_pos, evcExpansion_snd_sub, div_pos_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inr ⟨by linarith, hneg⟩

/-- Sign equivalence for `(evcExpansion v₂ w₂ p).1 < (evcExpansion v₂ w₂ q).1` when `v₂ < w₂`. -/
theorem evcExpansion_fst_lt_iff_of_gt {v₂ w₂ : ℝ} (hvw : v₂ < w₂) (p q : ℝ × ℝ) :
    (evcExpansion v₂ w₂ p).1 < (evcExpansion v₂ w₂ q).1 ↔
      q.2 + w₂ * (p.1 - q.1) < p.2 := by
  have hpos : 0 < w₂ - v₂ := sub_pos.mpr hvw
  rw [← sub_neg, evcExpansion_fst_sub, div_neg_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inr ⟨by linarith, hpos⟩

/-- Sign equivalence for `(evcExpansion v₂ w₂ q).2 < (evcExpansion v₂ w₂ p).2` when `v₂ < w₂`. -/
theorem evcExpansion_snd_gt_iff_of_gt {v₂ w₂ : ℝ} (hvw : v₂ < w₂) (p q : ℝ × ℝ) :
    (evcExpansion v₂ w₂ q).2 < (evcExpansion v₂ w₂ p).2 ↔
      q.2 + v₂ * (p.1 - q.1) < p.2 := by
  have hpos : 0 < w₂ - v₂ := sub_pos.mpr hvw
  rw [← sub_pos, evcExpansion_snd_sub, div_pos_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inl ⟨by linarith, hpos⟩

private lemma tendsto_exp_mul_zero_of_neg {lam : ℝ} (hlam : lam < 0) :
    Tendsto (fun t : ℝ ↦ Real.exp (lam * t)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (neg_pos.mpr hlam))
  simpa only [Function.comp_def, id_eq, neg_mul, neg_neg] using h

private lemma tendsto_mul_exp_zero_of_neg {lam : ℝ} (hlam : lam < 0) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (lam * t)) atTop (𝓝 0) := by
  let mu : ℝ := -lam / 2
  have hmu : 0 < mu := by dsimp [mu]; linarith
  have hbound : Tendsto (fun t : ℝ ↦ Real.exp (-mu * t) / mu) atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_exp_mul_zero_of_neg (neg_lt_zero.mpr hmu)).div_const mu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact mul_nonneg ht (Real.exp_pos _).le)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
        have h1 : mu * t + 1 ≤ Real.exp (mu * t) := Real.add_one_le_exp (mu * t)
        have h2 : t ≤ Real.exp (mu * t) / mu := (le_div_iff₀ hmu).mpr (by linarith)
        have h3 : t * Real.exp (lam * t) ≤ (Real.exp (mu * t) / mu) * Real.exp (lam * t) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        have h4 : (Real.exp (mu * t) / mu) * Real.exp (lam * t) = Real.exp (-mu * t) / mu := by
          rw [div_mul_eq_mul_div, ← Real.exp_add]
          congr 2
          dsimp [mu]
          ring
        exact h3.trans_eq h4)

private lemma tendsto_eigenComb_zero {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ < 0) (hlam₂ : lam₂ < 0)
    (v w : ℝ × ℝ) (c₁ c₂ : ℝ) :
    Tendsto (fun t : ℝ ↦ (c₁ * Real.exp (lam₁ * t)) • v + (c₂ * Real.exp (lam₂ * t)) • w)
      atTop (𝓝 (0, 0)) := by
  have h1 : Tendsto (fun t : ℝ ↦ (c₁ * Real.exp (lam₁ * t)) • v) atTop (𝓝 (0 : ℝ × ℝ)) := by
    simpa only [mul_zero, zero_smul] using
      ((tendsto_const_nhds.mul (tendsto_exp_mul_zero_of_neg hlam₁)).smul_const v)
  have h2 : Tendsto (fun t : ℝ ↦ (c₂ * Real.exp (lam₂ * t)) • w) atTop (𝓝 (0 : ℝ × ℝ)) := by
    simpa only [mul_zero, zero_smul] using
      ((tendsto_const_nhds.mul (tendsto_exp_mul_zero_of_neg hlam₂)).smul_const w)
  simpa only [Prod.mk_add_mk, add_zero, Prod.zero_eq_mk] using h1.add h2

private lemma forall_exp_comb_nonneg_iff {lam₁ lam₂ a b : ℝ} (hlam : lam₂ < lam₁) :
    (∀ t ≥ 0, 0 ≤ a * Real.exp (lam₁ * t) + b * Real.exp (lam₂ * t)) ↔
      0 ≤ a + b ∧ 0 ≤ a := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 le_rfl, ?_⟩
    have hlim : Tendsto (fun t : ℝ ↦ a + b * Real.exp ((lam₂ - lam₁) * t)) atTop (𝓝 a) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((lam₂ - lam₁) * t)) atTop (𝓝 0) :=
        tendsto_exp_mul_zero_of_neg (sub_neg.mpr hlam)
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hdiv := div_nonneg (h t ht) (Real.exp_pos (lam₁ * t)).le
    have heq : (a * Real.exp (lam₁ * t) + b * Real.exp (lam₂ * t)) / Real.exp (lam₁ * t) =
        a + b * Real.exp ((lam₂ - lam₁) * t) := by
      rw [sub_mul, Real.exp_sub]
      field_simp [(Real.exp_pos (lam₁ * t)).ne']
    exact heq ▸ hdiv
  · rintro ⟨hab, ha⟩ t ht
    let s : ℝ := Real.exp ((lam₂ - lam₁) * t)
    have hs_pos : 0 < s := Real.exp_pos _
    have hs_le : s ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlam.le) ht)
    have hcomb : 0 ≤ (1 - s) * a + s * (a + b) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hs_le) ha) (mul_nonneg hs_pos.le hab)
    have heq : a * Real.exp (lam₁ * t) + b * Real.exp (lam₂ * t) =
        Real.exp (lam₁ * t) * ((1 - s) * a + s * (a + b)) := by
      have hexp2 : Real.exp (lam₂ * t) = s * Real.exp (lam₁ * t) := by
        dsimp [s]
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp2]
      ring
    rw [heq]
    exact mul_nonneg (Real.exp_pos _).le hcomb

private lemma mem_basinPos_eigen_iff {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ v₂ w₂ : ℝ}
    (hlam₂ : lam₂ < lam₁) (hlam₁ : lam₁ < 0) (hne : v₂ ≠ w₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂)) (p₀ : ℝ × ℝ) :
    p₀ ∈ basinPos (linearF A) (linearG A) ↔
      p₀ ∈ nonnegQuad ∧ 0 ≤ (evcExpansion v₂ w₂ p₀).1 ∧
        0 ≤ (evcExpansion v₂ w₂ p₀).1 * v₂ := by
  let c₁ : ℝ := (evcExpansion v₂ w₂ p₀).1
  let c₂ : ℝ := (evcExpansion v₂ w₂ p₀).2
  have hp₀ : p₀ = c₁ • (1, v₂) + c₂ • (1, w₂) := smul_add_smul_evcExpansion hne p₀
  have hsum1 : c₁ + c₂ = p₀.1 := evcExpansion_fst_add_snd hne p₀
  have hsum2 : c₁ * v₂ + c₂ * w₂ = p₀.2 := by
    simpa [smul_eq_mul] using (congrArg Prod.snd hp₀).symm
  rw [mem_basinPos_iff]
  constructor
  · rintro ⟨φ, hφ0, hφ_sol, hφ_nn, _⟩
    have hφ_eq := linear_eqOn_Ici_eigenComb hv hw hφ_sol (hφ0.trans hp₀)
    have h1 : ∀ t ≥ 0, 0 ≤ c₁ * Real.exp (lam₁ * t) + c₂ * Real.exp (lam₂ * t) := by
      intro t ht
      have := (mem_nonnegQuad_iff.mp (hφ_nn t ht)).1
      simpa [hφ_eq t ht, smul_eq_mul] using this
    have h2 : ∀ t ≥ 0, 0 ≤ (c₁ * v₂) * Real.exp (lam₁ * t) + (c₂ * w₂) * Real.exp (lam₂ * t) := by
      intro t ht
      have := (mem_nonnegQuad_iff.mp (hφ_nn t ht)).2
      have hcoord :
          (φ t).2 = (c₁ * v₂) * Real.exp (lam₁ * t) + (c₂ * w₂) * Real.exp (lam₂ * t) := by
        rw [hφ_eq t ht]
        simp [smul_eq_mul]
        ring
      linarith
    have hc1 := (forall_exp_comb_nonneg_iff hlam₂).mp h1
    have hc2 := (forall_exp_comb_nonneg_iff hlam₂).mp h2
    exact ⟨mem_nonnegQuad_iff.mpr ⟨hsum1 ▸ hc1.1, hsum2 ▸ hc2.1⟩, hc1.2, hc2.2⟩
  · rintro ⟨hp_nn, hc₁, hc₁v⟩
    have hnn1 : 0 ≤ c₁ + c₂ := hsum1 ▸ (mem_nonnegQuad_iff.mp hp_nn).1
    have hnn2 : 0 ≤ c₁ * v₂ + c₂ * w₂ := hsum2 ▸ (mem_nonnegQuad_iff.mp hp_nn).2
    let φ : ℝ → ℝ × ℝ := fun t ↦
      (c₁ * Real.exp (lam₁ * t)) • (1, v₂) + (c₂ * Real.exp (lam₂ * t)) • (1, w₂)
    refine ⟨φ, ?_, linear_isForwardSol_eigenComb hv hw c₁ c₂, ?_, ?_⟩
    · simp [φ, hp₀]
    · intro t ht
      rw [mem_nonnegQuad_iff]
      refine ⟨?_, ?_⟩
      · simpa [φ, smul_eq_mul] using (forall_exp_comb_nonneg_iff hlam₂).mpr ⟨hnn1, hc₁⟩ t ht
      · have h2 := (forall_exp_comb_nonneg_iff hlam₂).mpr ⟨hnn2, hc₁v⟩ t ht
        have heq : (φ t).2 = (c₁ * v₂) * Real.exp (lam₁ * t) + (c₂ * w₂) * Real.exp (lam₂ * t) := by
          simp [φ, smul_eq_mul]
          ring
        linarith
    · exact tendsto_eigenComb_zero hlam₁ (hlam₂.trans hlam₁) (1, v₂) (1, w₂) c₁ c₂

private lemma linear_standingAssumptions_of_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : A.trace < 0) (hdet : 0 < A.det) (hdisc : 4 * A.det ≤ A.trace ^ 2)
    {φ ψ : ℝ → ℝ × ℝ}
    (hφ_sol : IsForwardSol (linearF A) (linearG A) φ)
    (hψ_sol : IsForwardSol (linearF A) (linearG A) ψ)
    (hφ_pos : 0 < (φ 0).1) (hψ_pos : 0 < (ψ 0).1)
    (hφ_nn : ∀ t ≥ 0, φ t ∈ nonnegQuad) (hψ_nn : ∀ t ≥ 0, ψ t ∈ nonnegQuad)
    (ha3 : (φ 0).1 ≤ (ψ 0).1) :
    StandingAssumptions (linearF A) (linearG A) φ ψ :=
  { locLip := linear_locallyLipschitzOn A
    a1 := linear_isStableRealNodeAtZero htr hdet hdisc
    phi_sol := hφ_sol
    psi_sol := hψ_sol
    phi_init_pos := hφ_pos
    psi_init_pos := hψ_pos
    phi_nonneg := hφ_nn
    psi_nonneg := hψ_nn
    phi_tendsto := linear_tendsto_zero htr hdet hφ_sol
    psi_tendsto := linear_tendsto_zero htr hdet hψ_sol
    a3 := ha3 }

end ExpansionAndHelpers

/-! ### 2. `basinPos` Characterizations for EVCs `(a)`–`(d)` -/

section BasinCharacterizations

/-- **EVC `(a)` nonnegative basin** (`w₂ < 0 < v₂`): `basinPos (linearF A) (linearG A)` equals
the entire nonnegative first quadrant `nonnegQuad`. -/
theorem evcA_basinPos_eq {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ v₂ w₂ : ℝ}
    (hlam₂ : lam₂ < lam₁) (hlam₁ : lam₁ < 0)
    (hw₂ : w₂ < 0) (hv₂ : 0 < v₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂)) :
    basinPos (linearF A) (linearG A) = nonnegQuad := by
  ext p
  rw [mem_basinPos_eigen_iff hlam₂ hlam₁ (ne_of_gt (hw₂.trans hv₂)) hv hw]
  refine ⟨fun hp ↦ hp.1, fun hp ↦ ?_⟩
  have hp12 := mem_nonnegQuad_iff.mp hp
  have hnum : p.2 - w₂ * p.1 ≥ 0 := by nlinarith
  have hden : 0 < v₂ - w₂ := sub_pos.mpr (hw₂.trans hv₂)
  have hc₁ : 0 ≤ (evcExpansion v₂ w₂ p).1 := by
    rw [evcExpansion_apply]
    have heq : (w₂ * p.1 - p.2) / (w₂ - v₂) = (p.2 - w₂ * p.1) / (v₂ - w₂) := by
      field_simp [hden.ne', (sub_ne_zero.mpr (ne_of_lt (hw₂.trans hv₂)))]
      ring
    rw [heq]
    exact div_nonneg hnum hden.le
  exact ⟨hp, hc₁, mul_nonneg hc₁ hv₂.le⟩

/-- **EVC `(b)` nonnegative basin** (`0 < v₂ < w₂`): `basinPos (linearF A) (linearG A)` is the
sector `{p ∈ nonnegQuad | p.2 ≤ w₂ * p.1}` below the strong eigenvector `w = (1, w₂)`. -/
theorem evcB_basinPos_eq {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ v₂ w₂ : ℝ}
    (hlam₂ : lam₂ < lam₁) (hlam₁ : lam₁ < 0)
    (hv₂ : 0 < v₂) (hvw : v₂ < w₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂)) :
    basinPos (linearF A) (linearG A) = {p ∈ nonnegQuad | p.2 ≤ w₂ * p.1} := by
  ext p
  rw [mem_basinPos_eigen_iff hlam₂ hlam₁ hvw.ne hv hw, mem_ofPred_eq]
  have hden : 0 < w₂ - v₂ := sub_pos.mpr hvw
  have hc1_nonneg : 0 ≤ (evcExpansion v₂ w₂ p).1 ↔ p.2 ≤ w₂ * p.1 := by
    rw [evcExpansion_apply, div_nonneg_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
    · intro hle
      exact Or.inl ⟨sub_nonneg.mpr hle, hden.le⟩
  exact ⟨fun ⟨hp, hc1, _⟩ ↦ ⟨hp, hc1_nonneg.mp hc1⟩,
    fun ⟨hp, hle⟩ ↦ ⟨hp, hc1_nonneg.mpr hle, mul_nonneg (hc1_nonneg.mpr hle) hv₂.le⟩⟩

/-- **EVC `(c)` nonnegative basin** (`0 < w₂ < v₂`): `basinPos (linearF A) (linearG A)` is the
sector `{p ∈ nonnegQuad | w₂ * p.1 ≤ p.2}` above the strong eigenvector `w = (1, w₂)`. -/
theorem evcC_basinPos_eq {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ v₂ w₂ : ℝ}
    (hlam₂ : lam₂ < lam₁) (hlam₁ : lam₁ < 0)
    (hw₂ : 0 < w₂) (hwv : w₂ < v₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂)) :
    basinPos (linearF A) (linearG A) = {p ∈ nonnegQuad | w₂ * p.1 ≤ p.2} := by
  ext p
  rw [mem_basinPos_eigen_iff hlam₂ hlam₁ hwv.ne' hv hw, mem_ofPred_eq]
  have hv₂ : 0 < v₂ := hw₂.trans hwv
  have hden : 0 < v₂ - w₂ := sub_pos.mpr hwv
  have hc1_nonneg : 0 ≤ (evcExpansion v₂ w₂ p).1 ↔ w₂ * p.1 ≤ p.2 := by
    have heq : (w₂ * p.1 - p.2) / (w₂ - v₂) = (p.2 - w₂ * p.1) / (v₂ - w₂) := by
      field_simp [hden.ne', (sub_ne_zero.mpr hwv.ne)]
      ring
    rw [evcExpansion_apply, heq, div_nonneg_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
    · intro hle
      exact Or.inl ⟨sub_nonneg.mpr hle, hden.le⟩
  exact ⟨fun ⟨hp, hc1, _⟩ ↦ ⟨hp, hc1_nonneg.mp hc1⟩,
    fun ⟨hp, hle⟩ ↦ ⟨hp, hc1_nonneg.mpr hle, mul_nonneg (hc1_nonneg.mpr hle) hv₂.le⟩⟩

private lemma forall_linear_exp_nonneg_iff {lam a b : ℝ} :
    (∀ t ≥ 0, 0 ≤ (a + b * t) * Real.exp (lam * t)) ↔ 0 ≤ a ∧ 0 ≤ b := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 le_rfl, ?_⟩
    by_contra hb
    push Not at hb
    let t₀ : ℝ := (|a| + 1) / (-b)
    have ht₀ : 0 ≤ t₀ := div_nonneg (by positivity) (neg_pos.mpr hb).le
    have hval := h t₀ ht₀
    have hneg : a + b * t₀ < 0 := by
      have hmul : b * t₀ = -(|a| + 1) := by
        dsimp [t₀]
        rw [div_neg, mul_neg, mul_div_assoc', mul_div_cancel_left₀ _ hb.ne]
      linarith [le_abs_self a]
    exact absurd hval (not_le.mpr (mul_neg_of_neg_of_pos hneg (Real.exp_pos _)))
  · rintro ⟨ha, hb⟩ t ht
    exact mul_nonneg (add_nonneg ha (mul_nonneg hb ht)) (Real.exp_pos _).le

/-- **EVC `(d)` nonnegative basin** (Case 2b(i), `v = (1, v₂)` with `v₂ ≥ 0`, `vBar = (0, vBar₂)`
with `vBar₂ > 0`): `basinPos (linearF A) (linearG A)` is the sector
`{p ∈ nonnegQuad | v₂ * p.1 ≤ p.2}` above the eigenvector `v`. -/
theorem evcD_basinPos_eq {A : Matrix (Fin 2) (Fin 2) ℝ} {lam v₂ vBar₂ : ℝ}
    (hlam : lam < 0) (hv₂ : 0 ≤ v₂) (hvbar₂ : 0 < vBar₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam • (1, v₂))
    (hvbar : ODE.prodMatrixCLM A (0, vBar₂) - lam • (0, vBar₂) = (1, v₂)) :
    basinPos (linearF A) (linearG A) = {p ∈ nonnegQuad | v₂ * p.1 ≤ p.2} := by
  ext p
  let c₁ : ℝ := p.1
  let c₂ : ℝ := (p.2 - v₂ * p.1) / vBar₂
  have hp : p = c₁ • (1, v₂) + c₂ • (0, vBar₂) := by
    ext <;> simp [c₁, c₂, smul_eq_mul]
    field_simp [hvbar₂.ne']
    ring
  rw [mem_basinPos_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨φ, hφ0, hφ_sol, hφ_nn, _⟩
    have hφ_eq := linear_eqOn_Ici_genEigenComb hv hvbar hφ_sol (hφ0.trans hp)
    have h1 : ∀ t ≥ 0, 0 ≤ (c₁ + c₂ * t) * Real.exp (lam * t) := by
      intro t ht
      have := (mem_nonnegQuad_iff.mp (hφ_nn t ht)).1
      have heq : (φ t).1 = (c₁ + c₂ * t) * Real.exp (lam * t) := by
        rw [hφ_eq t ht]
        simp [smul_eq_mul]
        ring
      linarith
    have hc := forall_linear_exp_nonneg_iff.mp h1
    have hle : v₂ * p.1 ≤ p.2 := by
      have hc2' : 0 ≤ (p.2 - v₂ * p.1) / vBar₂ := hc.2
      rw [div_nonneg_iff] at hc2'
      rcases hc2' with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
    exact ⟨hφ0 ▸ hφ_nn 0 le_rfl, hle⟩
  · rintro ⟨hp_nn, hle⟩
    have hc₁ : 0 ≤ c₁ := (mem_nonnegQuad_iff.mp hp_nn).1
    have hc₂ : 0 ≤ c₂ := div_nonneg (sub_nonneg.mpr hle) hvbar₂.le
    let φ : ℝ → ℝ × ℝ := fun t ↦
      (c₁ * Real.exp (lam * t)) • (1, v₂) +
        (c₂ * t * Real.exp (lam * t)) • (1, v₂) +
        (c₂ * Real.exp (lam * t)) • (0, vBar₂)
    refine ⟨φ, ?_, linear_isForwardSol_genEigenComb hv hvbar c₁ c₂, ?_, ?_⟩
    · simp [φ, hp]
    · intro t ht
      rw [mem_nonnegQuad_iff]
      refine ⟨?_, ?_⟩
      · have heq : (φ t).1 = (c₁ + c₂ * t) * Real.exp (lam * t) := by
          simp [φ, smul_eq_mul]
          ring
        rw [heq]
        exact forall_linear_exp_nonneg_iff.mpr ⟨hc₁, hc₂⟩ t ht
      · have heq : (φ t).2 = ((c₁ + c₂ * t) * v₂ + c₂ * vBar₂) * Real.exp (lam * t) := by
          simp [φ, smul_eq_mul]
          ring
        rw [heq]
        exact mul_nonneg (add_nonneg (mul_nonneg (add_nonneg hc₁ (mul_nonneg hc₂ ht)) hv₂)
          (mul_nonneg hc₂ hvbar₂.le)) (Real.exp_pos _).le
    · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (lam * t)) atTop (𝓝 0) :=
        tendsto_exp_mul_zero_of_neg hlam
      have htexp : Tendsto (fun t : ℝ ↦ t * Real.exp (lam * t)) atTop (𝓝 0) :=
        tendsto_mul_exp_zero_of_neg hlam
      have h1 : Tendsto (fun t : ℝ ↦ (c₁ * Real.exp (lam * t)) • ((1, v₂) : ℝ × ℝ)) atTop
          (𝓝 (0, 0)) := by
        simpa only [mul_zero, zero_smul, Prod.zero_eq_mk] using
          ((tendsto_const_nhds.mul hexp).smul_const ((1, v₂) : ℝ × ℝ))
      have h2 : Tendsto (fun t : ℝ ↦ (c₂ * t * Real.exp (lam * t)) • ((1, v₂) : ℝ × ℝ)) atTop
          (𝓝 (0, 0)) := by
        simpa only [mul_assoc, mul_zero, zero_smul, Prod.zero_eq_mk] using
          ((tendsto_const_nhds.mul htexp).smul_const ((1, v₂) : ℝ × ℝ))
      have h3 : Tendsto (fun t : ℝ ↦ (c₂ * Real.exp (lam * t)) • ((0, vBar₂) : ℝ × ℝ)) atTop
          (𝓝 (0, 0)) := by
        simpa only [mul_zero, zero_smul, Prod.zero_eq_mk] using
          ((tendsto_const_nhds.mul hexp).smul_const ((0, vBar₂) : ℝ × ℝ))
      simpa only [Prod.mk_add_mk, add_zero] using (h1.add h2).add h3

end BasinCharacterizations

/-! ### 3. EVC `(a)` Regions of Tolerance (`w₂ < 0 < v₂`) -/

section EVCA

/-- Subregion `I_{1a}` of `nonnegQuad` for EVC `(a)` with `(x_r, 0)` on the `x`-axis:
`v₂ * (p.1 - x_r) < p.2 < w₂ * (p.1 - x_r)` (where `d₁ < c₁` and `d₂ < c₂`). -/
def evcARegion1aI (w₂ v₂ x_r : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ nonnegQuad | v₂ * (p.1 - x_r) < p.2 ∧ p.2 < w₂ * (p.1 - x_r)}

/-- Explicit defining formula for `evcARegion1aI`. -/
theorem evcARegion1aI_def (w₂ v₂ x_r : ℝ) :
    evcARegion1aI w₂ v₂ x_r =
      {p ∈ nonnegQuad | v₂ * (p.1 - x_r) < p.2 ∧ p.2 < w₂ * (p.1 - x_r)} := by rfl

/-- Membership characterization for `evcARegion1aI`. -/
@[simp, grind =]
theorem mem_evcARegion1aI_iff {w₂ v₂ x_r : ℝ} {p : ℝ × ℝ} :
    p ∈ evcARegion1aI w₂ v₂ x_r ↔
      p ∈ nonnegQuad ∧ v₂ * (p.1 - x_r) < p.2 ∧ p.2 < w₂ * (p.1 - x_r) := by rfl

/-- Subregion `II_{1a}` of `nonnegQuad` for EVC `(a)` with `(x_r, 0)` on the `x`-axis:
above both the `c₁`-line and `c₂`-line (where `d₁ > c₁` and `d₂ < c₂`). -/
def evcARegion1aII (w₂ v₂ x_r : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ nonnegQuad | w₂ * (p.1 - x_r) < p.2 ∧ v₂ * (p.1 - x_r) < p.2}

/-- Explicit defining formula for `evcARegion1aII`. -/
theorem evcARegion1aII_def (w₂ v₂ x_r : ℝ) :
    evcARegion1aII w₂ v₂ x_r =
      {p ∈ nonnegQuad | w₂ * (p.1 - x_r) < p.2 ∧ v₂ * (p.1 - x_r) < p.2} := by rfl

/-- Membership characterization for `evcARegion1aII`. -/
@[simp, grind =]
theorem mem_evcARegion1aII_iff {w₂ v₂ x_r : ℝ} {p : ℝ × ℝ} :
    p ∈ evcARegion1aII w₂ v₂ x_r ↔
      p ∈ nonnegQuad ∧ w₂ * (p.1 - x_r) < p.2 ∧ v₂ * (p.1 - x_r) < p.2 := by rfl

/-- Subregion `III_{1a}` of `nonnegQuad` for EVC `(a)` with `(x_r, 0)` on the `x`-axis:
`w₂ * (p.1 - x_r) < p.2 < v₂ * (p.1 - x_r)` (where `d₁ > c₁` and `d₂ > c₂`). -/
def evcARegion1aIII (w₂ v₂ x_r : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ nonnegQuad | w₂ * (p.1 - x_r) < p.2 ∧ p.2 < v₂ * (p.1 - x_r)}

/-- Explicit defining formula for `evcARegion1aIII`. -/
theorem evcARegion1aIII_def (w₂ v₂ x_r : ℝ) :
    evcARegion1aIII w₂ v₂ x_r =
      {p ∈ nonnegQuad | w₂ * (p.1 - x_r) < p.2 ∧ p.2 < v₂ * (p.1 - x_r)} := by rfl

/-- Membership characterization for `evcARegion1aIII`. -/
@[simp, grind =]
theorem mem_evcARegion1aIII_iff {w₂ v₂ x_r : ℝ} {p : ℝ × ℝ} :
    p ∈ evcARegion1aIII w₂ v₂ x_r ↔
      p ∈ nonnegQuad ∧ w₂ * (p.1 - x_r) < p.2 ∧ p.2 < v₂ * (p.1 - x_r) := by rfl

/-- Expansion sign equivalences for `I_{1a}`, `II_{1a}`, `III_{1a}` and emptiness of the fourth
wedge (`d₁ < c₁ ∧ d₂ > c₂`) in `nonnegQuad` when `w₂ < 0 < v₂`. -/
theorem evcA_region1a_subregions_spec {w₂ v₂ x_r : ℝ} (hw₂ : w₂ < 0) (hv₂ : 0 < v₂)
    (p : ℝ × ℝ) :
    let c := evcExpansion v₂ w₂ (x_r, 0)
    let d := evcExpansion v₂ w₂ p
    (p ∈ evcARegion1aI w₂ v₂ x_r ↔ p ∈ nonnegQuad ∧ d.1 < c.1 ∧ d.2 < c.2) ∧
      (p ∈ evcARegion1aII w₂ v₂ x_r ↔ p ∈ nonnegQuad ∧ c.1 < d.1 ∧ d.2 < c.2) ∧
      (p ∈ evcARegion1aIII w₂ v₂ x_r ↔ p ∈ nonnegQuad ∧ c.1 < d.1 ∧ c.2 < d.2) ∧
      ¬ (p ∈ nonnegQuad ∧ d.1 < c.1 ∧ c.2 < d.2) := by
  have hwv : w₂ < v₂ := hw₂.trans hv₂
  have hneg : w₂ - v₂ < 0 := sub_neg.mpr hwv
  have hd1_lt : (evcExpansion v₂ w₂ p).1 < (evcExpansion v₂ w₂ (x_r, 0)).1 ↔
      p.2 < w₂ * (p.1 - x_r) := by
    simpa only [zero_add] using evcExpansion_fst_lt_iff_of_lt hwv p (x_r, 0)
  have hd1_gt : (evcExpansion v₂ w₂ (x_r, 0)).1 < (evcExpansion v₂ w₂ p).1 ↔
      w₂ * (p.1 - x_r) < p.2 := by
    rw [← sub_pos, evcExpansion_fst_sub, div_pos_iff]
    simp only [sub_zero]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
    · intro hlt
      exact Or.inr ⟨by linarith, hneg⟩
  have hd2_lt : (evcExpansion v₂ w₂ p).2 < (evcExpansion v₂ w₂ (x_r, 0)).2 ↔
      v₂ * (p.1 - x_r) < p.2 := by
    rw [← sub_neg, evcExpansion_snd_sub, div_neg_iff]
    simp only [sub_zero]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
    · intro hlt
      exact Or.inl ⟨by linarith, hneg⟩
  have hd2_gt : (evcExpansion v₂ w₂ (x_r, 0)).2 < (evcExpansion v₂ w₂ p).2 ↔
      p.2 < v₂ * (p.1 - x_r) := by
    simpa only [zero_add] using evcExpansion_snd_gt_iff_of_lt hwv p (x_r, 0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_evcARegion1aI_iff, hd1_lt, hd2_lt]; tauto
  · rw [mem_evcARegion1aII_iff, hd1_gt, hd2_lt]
  · rw [mem_evcARegion1aIII_iff, hd1_gt, hd2_gt]
  · rintro ⟨hp, hd1, hd2⟩
    rw [hd1_lt] at hd1
    rw [hd2_gt] at hd2
    have hp2 : 0 ≤ p.2 := (mem_nonnegQuad_iff.mp hp).2
    rcases le_or_gt p.1 x_r with hle | hgt
    · have : v₂ * (p.1 - x_r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv₂.le (sub_nonpos.mpr hle)
      linarith
    · have : w₂ * (p.1 - x_r) < 0 := mul_neg_of_neg_of_pos hw₂ (sub_pos.mpr hgt)
      linarith

/-- Partition and nonemptiness of `I_{1a}`, `II_{1a}`, `III_{1a}` in `nonnegQuad` for `x_r > 0`
and `w₂ < 0 < v₂`. -/
theorem evcA_region1a_partition {w₂ v₂ x_r : ℝ} (hw₂ : w₂ < 0) (hv₂ : 0 < v₂) (hx : 0 < x_r) :
    (∀ p ∈ nonnegQuad,
      p ∈ evcARegion1aI w₂ v₂ x_r ∨ p ∈ evcARegion1aII w₂ v₂ x_r ∨
        p ∈ evcARegion1aIII w₂ v₂ x_r ∨ p.2 = w₂ * (p.1 - x_r) ∨ p.2 = v₂ * (p.1 - x_r)) ∧
      (evcARegion1aI w₂ v₂ x_r).Nonempty ∧
      (evcARegion1aII w₂ v₂ x_r).Nonempty ∧
      (evcARegion1aIII w₂ v₂ x_r).Nonempty := by
  refine ⟨fun p hp ↦ ?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy p.2 (w₂ * (p.1 - x_r)) with h1 | h1 | h1
    · have hp2 : 0 ≤ p.2 := (mem_nonnegQuad_iff.mp hp).2
      have hlt_x : p.1 < x_r := by nlinarith
      have hv_neg : v₂ * (p.1 - x_r) < 0 := mul_neg_of_pos_of_neg hv₂ (sub_neg.mpr hlt_x)
      exact Or.inl ⟨hp, by linarith, h1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · rcases lt_trichotomy p.2 (v₂ * (p.1 - x_r)) with h2 | h2 | h2
      · exact Or.inr (Or.inr (Or.inl ⟨hp, h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))
      · exact Or.inr (Or.inl ⟨hp, h1, h2⟩)
  · refine ⟨(0, 0), mem_evcARegion1aI_iff.mpr
      ⟨mem_nonnegQuad_iff.mpr ⟨le_rfl, le_rfl⟩, ?_, ?_⟩⟩
    · nlinarith
    · nlinarith
  · refine ⟨(x_r, 1), mem_evcARegion1aII_iff.mpr
      ⟨mem_nonnegQuad_iff.mpr ⟨hx.le, zero_le_one⟩, ?_, ?_⟩⟩
    · simp
    · simp
  · refine ⟨(x_r + 1, 0), mem_evcARegion1aIII_iff.mpr
      ⟨mem_nonnegQuad_iff.mpr ⟨by linarith, le_rfl⟩, ?_, ?_⟩⟩
    · nlinarith
    · nlinarith

/-- **EVC `(a)` Region 1a (`y_r = 0`)**: if `w₂ < 0 < v₂` and `(φ 0).2 = 0`, then no `(x_p, y_p)`
in `nonnegQuad` produces tolerance (`NotExhibitsTolerance φ ψ`). -/
theorem evcA_region1a_notExhibitsTolerance {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ w₂ v₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁) (hw₂ : w₂ < 0) (hv₂ : 0 < v₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂))
    (hy : (φ 0).2 = 0) :
    NotExhibitsTolerance φ ψ := by
  have hwv : w₂ < v₂ := hw₂.trans hv₂
  rw [notExhibitsTolerance_iff_not h.a3]
  intro htol
  have hφ0 := smul_add_smul_evcExpansion hwv.ne' (φ 0)
  have hψ0 := smul_add_smul_evcExpansion hwv.ne' (ψ 0)
  have hc := (linear_case1c_exhibitsTolerance_iff h hlam hv hw rfl rfl hφ0 hψ0).mp htol
  have hd1 := (evcExpansion_fst_lt_iff_of_lt hwv (ψ 0) (φ 0)).mp hc.1
  have hy_p : 0 ≤ (ψ 0).2 := (mem_nonnegQuad_iff.mp (h.psi_nonneg 0 le_rfl)).2
  have hw_nonpos : w₂ * ((ψ 0).1 - (φ 0).1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hw₂.le (sub_nonneg.mpr h.a3)
  linarith

/-- Tolerance region `𝕀𝕍_{2a}` / `𝕀𝕍_{3a}` for EVC `(a)` (`w₂ < 0 < v₂`) with reference initial
point `p_r = (x_r, y_r)`: `{p ∈ nonnegQuad | x_r ≤ p.1 ∧ p.2 < y_r + w₂ * (p.1 - x_r)}`. -/
def evcATolRegion (w₂ : ℝ) (p_r : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p ∈ nonnegQuad | p_r.1 ≤ p.1 ∧ p.2 < p_r.2 + w₂ * (p.1 - p_r.1)}

/-- Explicit defining formula for `evcATolRegion`. -/
theorem evcATolRegion_def (w₂ : ℝ) (p_r : ℝ × ℝ) :
    evcATolRegion w₂ p_r = {p ∈ nonnegQuad | p_r.1 ≤ p.1 ∧ p.2 < p_r.2 + w₂ * (p.1 - p_r.1)} := by
  rfl

/-- Membership characterization for `evcATolRegion`. -/
@[simp, grind =]
theorem mem_evcATolRegion_iff {w₂ : ℝ} {p_r p : ℝ × ℝ} :
    p ∈ evcATolRegion w₂ p_r ↔ p ∈ nonnegQuad ∧ p_r.1 ≤ p.1 ∧ p.2 < p_r.2 + w₂ * (p.1 - p_r.1) :=
  by rfl

/-- Geometric truncation identity for EVC `(a)`: the fourth subregion `{d₁ < c₁ ∧ c₂ < d₂}`
truncated to `x_r ≤ p.1` equals `evcATolRegion w₂ p_r`. -/
theorem evcA_fourth_subregion_eq {w₂ v₂ : ℝ} (hwv : w₂ < v₂) (p_r : ℝ × ℝ) :
    {p ∈ nonnegQuad | p_r.1 ≤ p.1 ∧
      (evcExpansion v₂ w₂ p).1 < (evcExpansion v₂ w₂ p_r).1 ∧
      (evcExpansion v₂ w₂ p_r).2 < (evcExpansion v₂ w₂ p).2} = evcATolRegion w₂ p_r := by
  ext p
  rw [mem_ofPred_eq, mem_evcATolRegion_iff, evcExpansion_fst_lt_iff_of_lt hwv p p_r,
    evcExpansion_snd_gt_iff_of_lt hwv p p_r]
  refine ⟨fun ⟨hp, hx, hd1, _⟩ ↦ ⟨hp, hx, hd1⟩, fun ⟨hp, hx, hd1⟩ ↦ ⟨hp, hx, hd1, ?_⟩⟩
  nlinarith [sub_nonneg.mpr hx]

/-- **EVC `(a)` exact tolerance equivalence** (`w₂ < 0 < v₂`): under `(A1)–(A3)`,
`ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcATolRegion w₂ (φ 0)`. -/
theorem evcA_exhibitsTolerance_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ w₂ v₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁) (hwv : w₂ < v₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂)) :
    ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcATolRegion w₂ (φ 0) := by
  have hφ0 := smul_add_smul_evcExpansion hwv.ne' (φ 0)
  have hψ0 := smul_add_smul_evcExpansion hwv.ne' (ψ 0)
  rw [linear_case1c_exhibitsTolerance_iff h hlam hv hw rfl rfl hφ0 hψ0, gt_iff_lt,
    evcExpansion_fst_lt_iff_of_lt hwv (ψ 0) (φ 0),
    evcExpansion_snd_gt_iff_of_lt hwv (ψ 0) (φ 0), mem_evcATolRegion_iff]
  refine ⟨fun ⟨h1, _⟩ ↦ ⟨h.psi_nonneg 0 le_rfl, h.a3, h1⟩, fun ⟨_, ha3, h1⟩ ↦ ⟨h1, ?_⟩⟩
  nlinarith [sub_nonneg.mpr ha3]

/-- Nonemptiness of `evcATolRegion w₂ p_r` when `0 ≤ p_r.1` and `0 < p_r.2`. -/
theorem evcATolRegion_nonempty {w₂ : ℝ} {p_r : ℝ × ℝ} (hx : 0 ≤ p_r.1) (hy : 0 < p_r.2) :
    (evcATolRegion w₂ p_r).Nonempty :=
  ⟨(p_r.1, 0), mem_evcATolRegion_iff.mpr ⟨mem_nonnegQuad_iff.mpr ⟨hx, le_rfl⟩, le_rfl, by simpa⟩⟩

/-- **EVC `(a)` Region 2a (`0 < y_r < v₂ * x_r`)**: when `w₂ < 0 < v₂`,
`(evcATolRegion w₂ (φ 0)).Nonempty`, `c₁ > 0`, `c₂ > 0`, and tolerance holds iff
`ψ 0 ∈ evcATolRegion w₂ (φ 0)` (`𝕀𝕍_{2a}`). -/
theorem evcA_region2a_exhibitsTolerance_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ w₂ v₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁) (hw₂ : w₂ < 0) (hv₂ : 0 < v₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂))
    (hreg : 0 < (φ 0).2 ∧ (φ 0).2 < v₂ * (φ 0).1) :
    (evcATolRegion w₂ (φ 0)).Nonempty ∧
      0 < (evcExpansion v₂ w₂ (φ 0)).1 ∧
      0 < (evcExpansion v₂ w₂ (φ 0)).2 ∧
      (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcATolRegion w₂ (φ 0)) := by
  have hwv : w₂ < v₂ := hw₂.trans hv₂
  have hw_neg : w₂ * (φ 0).1 < 0 := mul_neg_of_neg_of_pos hw₂ h.phi_init_pos
  refine ⟨evcATolRegion_nonempty h.phi_init_pos.le hreg.1, ?_, ?_,
    evcA_exhibitsTolerance_iff h hlam hwv hv hw⟩
  · rw [evcExpansion_apply]
    exact div_pos_of_neg_of_neg (by linarith [hreg.1]) (sub_neg.mpr hwv)
  · rw [evcExpansion_apply]
    exact div_pos_of_neg_of_neg (by linarith [hreg.2]) (sub_neg.mpr hwv)

/-- **EVC `(a)` Region 3a (`v₂ * x_r < y_r`)**: when `w₂ < 0 < v₂`,
`(evcATolRegion w₂ (φ 0)).Nonempty`, `c₁ > 0`, `c₂ < 0`, and tolerance holds iff
`ψ 0 ∈ evcATolRegion w₂ (φ 0)` (`𝕀𝕍_{3a}`). -/
theorem evcA_region3a_exhibitsTolerance_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ w₂ v₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁) (hw₂ : w₂ < 0) (hv₂ : 0 < v₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂))
    (hreg : v₂ * (φ 0).1 < (φ 0).2) :
    (evcATolRegion w₂ (φ 0)).Nonempty ∧
      0 < (evcExpansion v₂ w₂ (φ 0)).1 ∧
      (evcExpansion v₂ w₂ (φ 0)).2 < 0 ∧
      (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcATolRegion w₂ (φ 0)) := by
  have hwv : w₂ < v₂ := hw₂.trans hv₂
  have hy_pos : 0 < (φ 0).2 := (mul_pos hv₂ h.phi_init_pos).trans hreg
  have hw_neg : w₂ * (φ 0).1 < 0 := mul_neg_of_neg_of_pos hw₂ h.phi_init_pos
  refine ⟨evcATolRegion_nonempty h.phi_init_pos.le hy_pos, ?_, ?_,
    evcA_exhibitsTolerance_iff h hlam hwv hv hw⟩
  · rw [evcExpansion_apply]
    exact div_pos_of_neg_of_neg (by linarith) (sub_neg.mpr hwv)
  · rw [evcExpansion_apply]
    exact div_neg_of_pos_of_neg (by linarith [hreg]) (sub_neg.mpr hwv)

/-- Boundedness of `evcATolRegion w₂ p_r` in `x` when `w₂ < 0`. -/
theorem evcATolRegion_bounded {w₂ : ℝ} (hw₂ : w₂ < 0) {p_r p : ℝ × ℝ}
    (hp : p ∈ evcATolRegion w₂ p_r) : p.1 < p_r.1 - p_r.2 / w₂ := by
  have hp' := mem_evcATolRegion_iff.mp hp
  have hp2 : 0 ≤ p.2 := (mem_nonnegQuad_iff.mp hp'.1).2
  have hlt : 0 < p_r.2 + w₂ * (p.1 - p_r.1) := lt_of_le_of_lt hp2 hp'.2.2
  have hdiv : p.1 - p_r.1 < -p_r.2 / w₂ := by
    rw [lt_div_iff_of_neg hw₂]
    linarith
  rw [neg_div] at hdiv
  linarith

end EVCA

/-! ### 4. EVC `(b)` Regions of Tolerance (`0 < v₂ < w₂`) -/

section EVCB

/-- Tolerance region (`𝕀_{1b}`, `𝕀_{2b}`, `𝕀𝕀_{3b}`) for EVC `(b)` (`0 < v₂ < w₂`) with
reference point `p_r = (x_r, y_r)`:
`{p ∈ nonnegQuad | p.2 ≤ w₂ * p.1 ∧ p_r.1 ≤ p.1 ∧ p_r.2 + w₂ * (p.1 - p_r.1) < p.2}`. -/
def evcBTolRegion (w₂ : ℝ) (p_r : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p ∈ nonnegQuad | p.2 ≤ w₂ * p.1 ∧ p_r.1 ≤ p.1 ∧ p_r.2 + w₂ * (p.1 - p_r.1) < p.2}

/-- Explicit defining formula for `evcBTolRegion`. -/
theorem evcBTolRegion_def (w₂ : ℝ) (p_r : ℝ × ℝ) :
    evcBTolRegion w₂ p_r =
      {p ∈ nonnegQuad | p.2 ≤ w₂ * p.1 ∧ p_r.1 ≤ p.1 ∧ p_r.2 + w₂ * (p.1 - p_r.1) < p.2} := by
  rfl

/-- Membership characterization for `evcBTolRegion`. -/
@[simp, grind =]
theorem mem_evcBTolRegion_iff {w₂ : ℝ} {p_r p : ℝ × ℝ} :
    p ∈ evcBTolRegion w₂ p_r ↔
      p ∈ nonnegQuad ∧ p.2 ≤ w₂ * p.1 ∧ p_r.1 ≤ p.1 ∧ p_r.2 + w₂ * (p.1 - p_r.1) < p.2 := by
  rfl

/-- Geometric truncation identity for EVC `(b)`: the subregion `{d₁ < c₁ ∧ c₂ < d₂}` inside
the sector `{p ∈ nonnegQuad | p.2 ≤ w₂ * p.1}` truncated to `p_r.1 ≤ p.1` equals
`evcBTolRegion w₂ p_r`. -/
theorem evcB_subregion_eq {v₂ w₂ : ℝ} (hvw : v₂ < w₂) (p_r : ℝ × ℝ) :
    {p ∈ {q ∈ nonnegQuad | q.2 ≤ w₂ * q.1} | p_r.1 ≤ p.1 ∧
      (evcExpansion v₂ w₂ p).1 < (evcExpansion v₂ w₂ p_r).1 ∧
      (evcExpansion v₂ w₂ p_r).2 < (evcExpansion v₂ w₂ p).2} = evcBTolRegion w₂ p_r := by
  ext p
  rw [mem_ofPred_eq, mem_ofPred_eq, mem_evcBTolRegion_iff,
    evcExpansion_fst_lt_iff_of_gt hvw p p_r, evcExpansion_snd_gt_iff_of_gt hvw p p_r]
  refine ⟨fun ⟨⟨hp, hsec⟩, hx, hd1, _⟩ ↦ ⟨hp, hsec, hx, hd1⟩,
    fun ⟨hp, hsec, hx, hd1⟩ ↦ ⟨⟨hp, hsec⟩, hx, hd1, ?_⟩⟩
  nlinarith [sub_nonneg.mpr hx]

/-- **EVC `(b)` exact tolerance equivalence** (`0 < v₂ < w₂`): under `(A1)–(A3)`,
`ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcBTolRegion w₂ (φ 0)`. -/
theorem evcB_exhibitsTolerance_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ v₂ w₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁) (hvw : v₂ < w₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂)) :
    ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcBTolRegion w₂ (φ 0) := by
  have hφ0 := smul_add_smul_evcExpansion hvw.ne (φ 0)
  have hψ0 := smul_add_smul_evcExpansion hvw.ne (ψ 0)
  rw [linear_case1c_exhibitsTolerance_iff h hlam hv hw rfl rfl hφ0 hψ0, gt_iff_lt,
    evcExpansion_fst_lt_iff_of_gt hvw (ψ 0) (φ 0),
    evcExpansion_snd_gt_iff_of_gt hvw (ψ 0) (φ 0), mem_evcBTolRegion_iff]
  have hsec : (ψ 0).2 ≤ w₂ * (ψ 0).1 := by
    let d₁ : ℝ := (evcExpansion v₂ w₂ (ψ 0)).1
    let d₂ : ℝ := (evcExpansion v₂ w₂ (ψ 0)).2
    have hψ_eq := linear_eqOn_Ici_eigenComb hv hw h.psi_sol hψ0
    have h1 : ∀ t ≥ 0, 0 ≤ d₁ * Real.exp (lam₁ * t) + d₂ * Real.exp (lam₂ * t) := by
      intro t ht
      have h0 := (mem_nonnegQuad_iff.mp (h.psi_nonneg t ht)).1
      rw [hψ_eq t ht] at h0
      simpa [d₁, d₂, smul_eq_mul] using h0
    have hd1_nn : 0 ≤ d₁ := ((forall_exp_comb_nonneg_iff hlam).mp h1).2
    have hden : 0 < w₂ - v₂ := sub_pos.mpr hvw
    dsimp [d₁] at hd1_nn
    rw [evcExpansion_apply, div_nonneg_iff] at hd1_nn
    rcases hd1_nn with ⟨hnum, _⟩ | ⟨_, hden'⟩
    · linarith
    · linarith
  refine ⟨fun ⟨h1, _⟩ ↦ ⟨h.psi_nonneg 0 le_rfl, hsec, h.a3, h1⟩,
    fun ⟨_, _, ha3, h1⟩ ↦ ⟨h1, ?_⟩⟩
  nlinarith [sub_nonneg.mpr ha3]

/-- Unboundedness of `evcBTolRegion w₂ p_r` in `x` whenever `0 < w₂` and `p_r.2 < w₂ * p_r.1`
(covering Regions 1b, 2b, and 3b). -/
theorem evcBTolRegion_unbounded {w₂ : ℝ} (hw₂ : 0 < w₂) {p_r : ℝ × ℝ}
    (hx : 0 ≤ p_r.1) (hy : 0 ≤ p_r.2) (hbelow : p_r.2 < w₂ * p_r.1) (R : ℝ) :
    ∃ p ∈ evcBTolRegion w₂ p_r, R < p.1 := by
  let x : ℝ := max R p_r.1 + 1
  let y : ℝ := w₂ * x - (w₂ * p_r.1 - p_r.2) / 2
  have hx_ge : p_r.1 ≤ x := by dsimp [x]; linarith [le_max_right R p_r.1]
  have hx_pos : 0 < x := lt_of_le_of_lt hx (by dsimp [x]; linarith [le_max_right R p_r.1])
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    nlinarith
  refine ⟨(x, y), mem_evcBTolRegion_iff.mpr ⟨mem_nonnegQuad_iff.mpr ⟨hx_pos.le, hy_nonneg⟩, ?_,
    hx_ge, ?_⟩, by dsimp [x]; linarith [le_max_left R p_r.1]⟩
  · dsimp [y]; linarith
  · dsimp [y]; linarith

/-- **EVC `(b)` Region 1b (`y_r = 0`)**: when `0 < v₂ < w₂`, `(evcBTolRegion w₂ (φ 0)).Nonempty`,
`c₁ > 0`, `c₂ < 0`, and tolerance holds iff `ψ 0 ∈ evcBTolRegion w₂ (φ 0)` (`𝕀_{1b}`). -/
theorem evcB_region1b_exhibitsTolerance_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ v₂ w₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁) (hv₂ : 0 < v₂) (hvw : v₂ < w₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂))
    (hreg : (φ 0).2 = 0) :
    (evcBTolRegion w₂ (φ 0)).Nonempty ∧
      0 < (evcExpansion v₂ w₂ (φ 0)).1 ∧
      (evcExpansion v₂ w₂ (φ 0)).2 < 0 ∧
      (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcBTolRegion w₂ (φ 0)) := by
  have hw₂ : 0 < w₂ := hv₂.trans hvw
  have hbelow : (φ 0).2 < w₂ * (φ 0).1 := by rw [hreg]; exact mul_pos hw₂ h.phi_init_pos
  obtain ⟨p, hp, _⟩ := evcBTolRegion_unbounded hw₂ h.phi_init_pos.le (by linarith) hbelow 0
  refine ⟨⟨p, hp⟩, ?_, ?_, evcB_exhibitsTolerance_iff h hlam hvw hv hw⟩
  · rw [evcExpansion_apply]
    exact div_pos (by linarith) (sub_pos.mpr hvw)
  · rw [evcExpansion_apply, hreg, zero_sub]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hv₂ h.phi_init_pos)) (sub_pos.mpr hvw)

/-- **EVC `(b)` Region 2b (`0 < y_r < v₂ * x_r`)**: when `0 < v₂ < w₂`,
`(evcBTolRegion w₂ (φ 0)).Nonempty`, `c₁ > 0`, `c₂ < 0`, and tolerance holds iff
`ψ 0 ∈ evcBTolRegion w₂ (φ 0)` (`𝕀_{2b}`). -/
theorem evcB_region2b_exhibitsTolerance_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ v₂ w₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁) (hv₂ : 0 < v₂) (hvw : v₂ < w₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂))
    (hreg : 0 < (φ 0).2 ∧ (φ 0).2 < v₂ * (φ 0).1) :
    (evcBTolRegion w₂ (φ 0)).Nonempty ∧
      0 < (evcExpansion v₂ w₂ (φ 0)).1 ∧
      (evcExpansion v₂ w₂ (φ 0)).2 < 0 ∧
      (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcBTolRegion w₂ (φ 0)) := by
  have hw₂ : 0 < w₂ := hv₂.trans hvw
  have hbelow : (φ 0).2 < w₂ * (φ 0).1 := hreg.2.trans (mul_lt_mul_of_pos_right hvw h.phi_init_pos)
  obtain ⟨p, hp, _⟩ := evcBTolRegion_unbounded hw₂ h.phi_init_pos.le hreg.1.le hbelow 0
  refine ⟨⟨p, hp⟩, ?_, ?_, evcB_exhibitsTolerance_iff h hlam hvw hv hw⟩
  · rw [evcExpansion_apply]
    exact div_pos (by linarith) (sub_pos.mpr hvw)
  · rw [evcExpansion_apply]
    exact div_neg_of_neg_of_pos (by linarith [hreg.2]) (sub_pos.mpr hvw)

/-- **EVC `(b)` Region 3b (`v₂ * x_r < y_r < w₂ * x_r`)**: when `0 < v₂ < w₂`,
`(evcBTolRegion w₂ (φ 0)).Nonempty`, `c₁ > 0`, `c₂ > 0`, and tolerance holds iff
`ψ 0 ∈ evcBTolRegion w₂ (φ 0)` (`𝕀𝕀_{3b}`). -/
theorem evcB_region3b_exhibitsTolerance_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ v₂ w₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁) (hv₂ : 0 < v₂) (hvw : v₂ < w₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂))
    (hreg : v₂ * (φ 0).1 < (φ 0).2 ∧ (φ 0).2 < w₂ * (φ 0).1) :
    (evcBTolRegion w₂ (φ 0)).Nonempty ∧
      0 < (evcExpansion v₂ w₂ (φ 0)).1 ∧
      0 < (evcExpansion v₂ w₂ (φ 0)).2 ∧
      (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcBTolRegion w₂ (φ 0)) := by
  have hw₂ : 0 < w₂ := hv₂.trans hvw
  have hy_pos : 0 < (φ 0).2 := (mul_pos hv₂ h.phi_init_pos).trans hreg.1
  obtain ⟨p, hp, _⟩ := evcBTolRegion_unbounded hw₂ h.phi_init_pos.le hy_pos.le hreg.2 0
  refine ⟨⟨p, hp⟩, ?_, ?_, evcB_exhibitsTolerance_iff h hlam hvw hv hw⟩
  · rw [evcExpansion_apply]
    exact div_pos (by linarith [hreg.2]) (sub_pos.mpr hvw)
  · rw [evcExpansion_apply]
    exact div_pos (by linarith [hreg.1]) (sub_pos.mpr hvw)

/-- Boundary non-tolerance for EVC `(b)`: when `(φ 0).2 = w₂ * (φ 0).1`, `evcBTolRegion` is
empty and `NotExhibitsTolerance φ ψ` holds. -/
theorem evcB_boundary_notExhibitsTolerance {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ v₂ w₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁) (hvw : v₂ < w₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂))
    (hbdy : (φ 0).2 = w₂ * (φ 0).1) :
    evcBTolRegion w₂ (φ 0) = ∅ ∧ NotExhibitsTolerance φ ψ := by
  have hemp : evcBTolRegion w₂ (φ 0) = ∅ := by
    ext p
    rw [mem_evcBTolRegion_iff, iff_false_right (notMem_empty p)]
    rintro ⟨_, hsec, _, hlt⟩
    rw [hbdy] at hlt
    linarith
  refine ⟨hemp, (notExhibitsTolerance_iff_not h.a3).mpr ?_⟩
  rw [evcB_exhibitsTolerance_iff h hlam hvw hv hw, hemp]
  exact notMem_empty _

end EVCB

end Papers.arxiv_0804_0248
