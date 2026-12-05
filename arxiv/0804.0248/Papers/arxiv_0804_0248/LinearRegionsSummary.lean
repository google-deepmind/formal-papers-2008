module

public import Papers.arxiv_0804_0248.LinearRegions

/-!
# Eigenvector Configurations `(c)`–`(d)` and Table 1 Summary (`arXiv:0804.0248v1`, Section 4.3)

Continuation of Section 4.3 (`\label{section: EVCRegions}`, lines 1262–1304) and Table 1
(`\label{Tab: EVCResults}`, lines 1149–1187) of Judy Day, Jonathan Rubin, and Carson C. Chow,
*Competition between transients in the rate of approach to a fixed point* (`arXiv:0804.0248v1`, DOI
`10.1137/080718929`, `Day_Article.tex`, `CC-PDDC`), proved under
standard Lean axioms:

1. **EVC `(c)` (`0 < w₂ < v₂`)**: Regions 1c (`w₂ * x_r < y_r < v₂ * x_r`) and 2c
   (`v₂ * x_r < y_r`) (`evcCTolRegion`), unboundedness, and boundary non-tolerance at
   `y_r = w₂ * x_r`.
2. **EVC `(d)` (Case 2b(i), `v = (1, v₂)` with `v₂ ≥ 0`, `vBar = (0, vBar₂)` with `vBar₂ > 0`)**:
   Region 1d (`v₂ * x_r < y_r`) (`evcDTolRegion`), unboundedness, and boundary non-tolerance at
   `y_r = v₂ * x_r`.
3. **Table 1 summary and `2 × 2` matrix non-vacuity witnesses**:
   - Modular summaries `evcA_summary`–`evcD_summary`, `table1_evc_summary`, and concrete integer
     `2 × 2` matrix witnesses `evcA_witness`–`evcD_witness` satisfying `StandingAssumptions`.

## Main declarations

- `Papers.«arxiv-0804.0248».evcCTolRegion`, `Papers.«arxiv-0804.0248».evcDTolRegion`
- `Papers.«arxiv-0804.0248».evcC_exhibitsTolerance_iff`,
  `Papers.«arxiv-0804.0248».evcD_exhibitsTolerance_iff`
- `Papers.«arxiv-0804.0248».evcA_summary`, `Papers.«arxiv-0804.0248».evcB_summary`,
  `Papers.«arxiv-0804.0248».evcC_summary`, `Papers.«arxiv-0804.0248».evcD_summary`,
  `Papers.«arxiv-0804.0248».table1_evc_summary`
- `Papers.«arxiv-0804.0248».evcA_witness`, `Papers.«arxiv-0804.0248».evcB_witness`,
  `Papers.«arxiv-0804.0248».evcC_witness`, `Papers.«arxiv-0804.0248».evcD_witness`

## Source correspondence

- `Day_Article.tex`:
  - Section 4.3 (`\label{section: EVCRegions}`, lines 1135–1304): Table 1
    (`\label{Tab: EVCResults}`), EVCs `(a)`–`(d)`, Regions `1c–2c`, `1d`.

## Formalization notes

None for the declarations in this module.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_0804_0248

private lemma tendsto_exp_mul_zero_of_neg' {lam : ℝ} (hlam : lam < 0) :
    Tendsto (fun t : ℝ ↦ Real.exp (lam * t)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (neg_pos.mpr hlam))
  simpa only [Function.comp_def, id_eq, neg_mul, neg_neg] using h

private lemma forall_exp_comb_nonneg_iff' {lam₁ lam₂ a b : ℝ} (hlam : lam₂ < lam₁) :
    (∀ t ≥ 0, 0 ≤ a * Real.exp (lam₁ * t) + b * Real.exp (lam₂ * t)) ↔
      0 ≤ a + b ∧ 0 ≤ a := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 le_rfl, ?_⟩
    have hlim : Tendsto (fun t : ℝ ↦ a + b * Real.exp ((lam₂ - lam₁) * t)) atTop (𝓝 a) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((lam₂ - lam₁) * t)) atTop (𝓝 0) :=
        tendsto_exp_mul_zero_of_neg' (sub_neg.mpr hlam)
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

private lemma forall_linear_exp_nonneg_iff' {lam a b : ℝ} :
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

/-! ### 1. EVC `(c)` Regions of Tolerance (`0 < w₂ < v₂`) -/

section EVCC

/-- Tolerance region (`𝕀𝕍_{1c}`, `𝕀𝕍_{2c}`) for EVC `(c)` (`0 < w₂ < v₂`) with reference initial
point `p_r = (x_r, y_r)`:
`{p ∈ nonnegQuad | p_r.1 ≤ p.1 ∧ w₂ * p.1 ≤ p.2 ∧ p.2 < p_r.2 + w₂ * (p.1 - p_r.1)}`. -/
def evcCTolRegion (w₂ : ℝ) (p_r : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p ∈ nonnegQuad | p_r.1 ≤ p.1 ∧ w₂ * p.1 ≤ p.2 ∧ p.2 < p_r.2 + w₂ * (p.1 - p_r.1)}

/-- Explicit defining formula for `evcCTolRegion`. -/
theorem evcCTolRegion_def (w₂ : ℝ) (p_r : ℝ × ℝ) :
    evcCTolRegion w₂ p_r =
      {p ∈ nonnegQuad | p_r.1 ≤ p.1 ∧ w₂ * p.1 ≤ p.2 ∧ p.2 < p_r.2 + w₂ * (p.1 - p_r.1)} := by
  rfl

/-- Membership characterization for `evcCTolRegion`. -/
@[simp, grind =]
theorem mem_evcCTolRegion_iff {w₂ : ℝ} {p_r p : ℝ × ℝ} :
    p ∈ evcCTolRegion w₂ p_r ↔
      p ∈ nonnegQuad ∧ p_r.1 ≤ p.1 ∧ w₂ * p.1 ≤ p.2 ∧ p.2 < p_r.2 + w₂ * (p.1 - p_r.1) := by
  rfl

/-- Geometric truncation identity for EVC `(c)`: the subregion `{d₁ < c₁ ∧ c₂ < d₂}` inside
the sector `{p ∈ nonnegQuad | w₂ * p.1 ≤ p.2}` truncated to `p_r.1 ≤ p.1` equals
`evcCTolRegion w₂ p_r`. -/
theorem evcC_subregion_eq {w₂ v₂ : ℝ} (hwv : w₂ < v₂) (p_r : ℝ × ℝ) :
    {p ∈ {q ∈ nonnegQuad | w₂ * q.1 ≤ q.2} | p_r.1 ≤ p.1 ∧
      (evcExpansion v₂ w₂ p).1 < (evcExpansion v₂ w₂ p_r).1 ∧
      (evcExpansion v₂ w₂ p_r).2 < (evcExpansion v₂ w₂ p).2} = evcCTolRegion w₂ p_r := by
  ext p
  rw [mem_ofPred_eq, mem_ofPred_eq, mem_evcCTolRegion_iff,
    evcExpansion_fst_lt_iff_of_lt hwv p p_r, evcExpansion_snd_gt_iff_of_lt hwv p p_r]
  refine ⟨fun ⟨⟨hp, hsec⟩, hx, hd1, _⟩ ↦ ⟨hp, hx, hsec, hd1⟩,
    fun ⟨hp, hx, hsec, hd1⟩ ↦ ⟨⟨hp, hsec⟩, hx, hd1, ?_⟩⟩
  nlinarith [sub_nonneg.mpr hx]

/-- **EVC `(c)` exact tolerance equivalence** (`0 < w₂ < v₂`): under `(A1)–(A3)`,
`ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcCTolRegion w₂ (φ 0)`. -/
theorem evcC_exhibitsTolerance_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ w₂ v₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁) (hwv : w₂ < v₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂)) :
    ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcCTolRegion w₂ (φ 0) := by
  have hφ0 := smul_add_smul_evcExpansion hwv.ne' (φ 0)
  have hψ0 := smul_add_smul_evcExpansion hwv.ne' (ψ 0)
  rw [linear_case1c_exhibitsTolerance_iff h hlam hv hw rfl rfl hφ0 hψ0, gt_iff_lt,
    evcExpansion_fst_lt_iff_of_lt hwv (ψ 0) (φ 0),
    evcExpansion_snd_gt_iff_of_lt hwv (ψ 0) (φ 0), mem_evcCTolRegion_iff]
  have hsec : w₂ * (ψ 0).1 ≤ (ψ 0).2 := by
    let d₁ : ℝ := (evcExpansion v₂ w₂ (ψ 0)).1
    let d₂ : ℝ := (evcExpansion v₂ w₂ (ψ 0)).2
    have hψ_eq := linear_eqOn_Ici_eigenComb hv hw h.psi_sol hψ0
    have h1 : ∀ t ≥ 0, 0 ≤ d₁ * Real.exp (lam₁ * t) + d₂ * Real.exp (lam₂ * t) := by
      intro t ht
      have h0 := (mem_nonnegQuad_iff.mp (h.psi_nonneg t ht)).1
      rw [hψ_eq t ht] at h0
      simpa [d₁, d₂, smul_eq_mul] using h0
    have hd1_nn : 0 ≤ d₁ := ((forall_exp_comb_nonneg_iff' hlam).mp h1).2
    have hden : 0 < v₂ - w₂ := sub_pos.mpr hwv
    have heq : d₁ = ((ψ 0).2 - w₂ * (ψ 0).1) / (v₂ - w₂) := by
      dsimp [d₁]
      rw [evcExpansion_apply]
      field_simp [hden.ne', (sub_ne_zero.mpr hwv.ne)]
      ring
    rw [heq, div_nonneg_iff] at hd1_nn
    rcases hd1_nn with ⟨hnum, _⟩ | ⟨_, hden'⟩
    · linarith
    · linarith
  refine ⟨fun ⟨h1, _⟩ ↦ ⟨h.psi_nonneg 0 le_rfl, h.a3, hsec, h1⟩,
    fun ⟨_, ha3, _, h1⟩ ↦ ⟨h1, ?_⟩⟩
  nlinarith [sub_nonneg.mpr ha3]

/-- Unboundedness of `evcCTolRegion w₂ p_r` in `x` whenever `0 < w₂` and `w₂ * p_r.1 < p_r.2`
(covering Regions 1c and 2c). -/
theorem evcCTolRegion_unbounded {w₂ : ℝ} (hw₂ : 0 < w₂) {p_r : ℝ × ℝ}
    (hx : 0 ≤ p_r.1) (habove : w₂ * p_r.1 < p_r.2) (R : ℝ) :
    ∃ p ∈ evcCTolRegion w₂ p_r, R < p.1 := by
  let x : ℝ := max R p_r.1 + 1
  let y : ℝ := w₂ * x + (p_r.2 - w₂ * p_r.1) / 2
  have hx_ge : p_r.1 ≤ x := by dsimp [x]; linarith [le_max_right R p_r.1]
  have hx_pos : 0 < x := lt_of_le_of_lt hx (by dsimp [x]; linarith [le_max_right R p_r.1])
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    nlinarith
  refine ⟨(x, y), mem_evcCTolRegion_iff.mpr ⟨mem_nonnegQuad_iff.mpr ⟨hx_pos.le, hy_nonneg⟩,
    hx_ge, ?_, ?_⟩, by dsimp [x]; linarith [le_max_left R p_r.1]⟩
  · dsimp [y]; linarith
  · dsimp [y]; linarith

/-- **EVC `(c)` Region 1c (`w₂ * x_r < y_r < v₂ * x_r`)**: when `0 < w₂ < v₂`,
`(evcCTolRegion w₂ (φ 0)).Nonempty`, `c₁ > 0`, `c₂ > 0`, and tolerance holds iff
`ψ 0 ∈ evcCTolRegion w₂ (φ 0)` (`𝕀𝕍_{1c}`). -/
theorem evcC_region1c_exhibitsTolerance_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ w₂ v₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁) (hw₂ : 0 < w₂) (hwv : w₂ < v₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂))
    (hreg : w₂ * (φ 0).1 < (φ 0).2 ∧ (φ 0).2 < v₂ * (φ 0).1) :
    (evcCTolRegion w₂ (φ 0)).Nonempty ∧
      0 < (evcExpansion v₂ w₂ (φ 0)).1 ∧
      0 < (evcExpansion v₂ w₂ (φ 0)).2 ∧
      (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcCTolRegion w₂ (φ 0)) := by
  obtain ⟨p, hp, _⟩ := evcCTolRegion_unbounded hw₂ h.phi_init_pos.le hreg.1 0
  refine ⟨⟨p, hp⟩, ?_, ?_, evcC_exhibitsTolerance_iff h hlam hwv hv hw⟩
  · rw [evcExpansion_apply]
    exact div_pos_of_neg_of_neg (by linarith [hreg.1]) (sub_neg.mpr hwv)
  · rw [evcExpansion_apply]
    exact div_pos_of_neg_of_neg (by linarith [hreg.2]) (sub_neg.mpr hwv)

/-- **EVC `(c)` Region 2c (`v₂ * x_r < y_r`)**: when `0 < w₂ < v₂`,
`(evcCTolRegion w₂ (φ 0)).Nonempty`, `c₁ > 0`, `c₂ < 0`, and tolerance holds iff
`ψ 0 ∈ evcCTolRegion w₂ (φ 0)` (`𝕀𝕍_{2c}`). -/
theorem evcC_region2c_exhibitsTolerance_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ w₂ v₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁) (hw₂ : 0 < w₂) (hwv : w₂ < v₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂))
    (hreg : v₂ * (φ 0).1 < (φ 0).2) :
    (evcCTolRegion w₂ (φ 0)).Nonempty ∧
      0 < (evcExpansion v₂ w₂ (φ 0)).1 ∧
      (evcExpansion v₂ w₂ (φ 0)).2 < 0 ∧
      (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcCTolRegion w₂ (φ 0)) := by
  have habove : w₂ * (φ 0).1 < (φ 0).2 := (mul_lt_mul_of_pos_right hwv h.phi_init_pos).trans hreg
  obtain ⟨p, hp, _⟩ := evcCTolRegion_unbounded hw₂ h.phi_init_pos.le habove 0
  refine ⟨⟨p, hp⟩, ?_, ?_, evcC_exhibitsTolerance_iff h hlam hwv hv hw⟩
  · rw [evcExpansion_apply]
    exact div_pos_of_neg_of_neg (by linarith) (sub_neg.mpr hwv)
  · rw [evcExpansion_apply]
    exact div_neg_of_pos_of_neg (by linarith [hreg]) (sub_neg.mpr hwv)

/-- Boundary non-tolerance for EVC `(c)`: when `(φ 0).2 = w₂ * (φ 0).1`, `evcCTolRegion` is
empty and `NotExhibitsTolerance φ ψ` holds. -/
theorem evcC_boundary_notExhibitsTolerance {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ w₂ v₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁) (hwv : w₂ < v₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂))
    (hbdy : (φ 0).2 = w₂ * (φ 0).1) :
    evcCTolRegion w₂ (φ 0) = ∅ ∧ NotExhibitsTolerance φ ψ := by
  have hemp : evcCTolRegion w₂ (φ 0) = ∅ := by
    ext p
    rw [mem_evcCTolRegion_iff, iff_false_right (notMem_empty p)]
    rintro ⟨_, _, hsec, hlt⟩
    rw [hbdy] at hlt
    linarith
  refine ⟨hemp, (notExhibitsTolerance_iff_not h.a3).mpr ?_⟩
  rw [evcC_exhibitsTolerance_iff h hlam hwv hv hw, hemp]
  exact notMem_empty _

end EVCC

/-! ### 2. EVC `(d)` Region of Tolerance (Case 2b(i)) -/

section EVCD

/-- Tolerance region (`𝕀𝕍_{1d}`) for EVC `(d)` (Case 2b(i), `v = (1, v₂)` with `v₂ ≥ 0`,
`vBar = (0, vBar₂)` with `vBar₂ > 0`) with reference point `p_r = (x_r, y_r)`:
`{p ∈ nonnegQuad | p_r.1 ≤ p.1 ∧ v₂ * p.1 ≤ p.2 ∧ p.2 < p_r.2 + v₂ * (p.1 - p_r.1)}`. -/
def evcDTolRegion (v₂ : ℝ) (p_r : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p ∈ nonnegQuad | p_r.1 ≤ p.1 ∧ v₂ * p.1 ≤ p.2 ∧ p.2 < p_r.2 + v₂ * (p.1 - p_r.1)}

/-- Explicit defining formula for `evcDTolRegion`. -/
theorem evcDTolRegion_def (v₂ : ℝ) (p_r : ℝ × ℝ) :
    evcDTolRegion v₂ p_r =
      {p ∈ nonnegQuad | p_r.1 ≤ p.1 ∧ v₂ * p.1 ≤ p.2 ∧ p.2 < p_r.2 + v₂ * (p.1 - p_r.1)} := by
  rfl

/-- Membership characterization for `evcDTolRegion`. -/
@[simp, grind =]
theorem mem_evcDTolRegion_iff {v₂ : ℝ} {p_r p : ℝ × ℝ} :
    p ∈ evcDTolRegion v₂ p_r ↔
      p ∈ nonnegQuad ∧ p_r.1 ≤ p.1 ∧ v₂ * p.1 ≤ p.2 ∧ p.2 < p_r.2 + v₂ * (p.1 - p_r.1) := by
  rfl

/-- **EVC `(d)` exact tolerance equivalence** (Case 2b(i), `v = (1, v₂)`, `vBar = (0, vBar₂)` with
`vBar₂ > 0`): under `(A1)–(A3)` and `lam < 0`,
`ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcDTolRegion v₂ (φ 0)`. -/
theorem evcD_exhibitsTolerance_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam v₂ vBar₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam < 0) (hvbar₂ : 0 < vBar₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam • (1, v₂))
    (hvbar : ODE.prodMatrixCLM A (0, vBar₂) - lam • (0, vBar₂) = (1, v₂)) :
    ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcDTolRegion v₂ (φ 0) := by
  let c₁ : ℝ := (φ 0).1
  let c₂ : ℝ := ((φ 0).2 - v₂ * (φ 0).1) / vBar₂
  let d₁ : ℝ := (ψ 0).1
  let d₂ : ℝ := ((ψ 0).2 - v₂ * (ψ 0).1) / vBar₂
  have hφ0 : φ 0 = c₁ • (1, v₂) + c₂ • (0, vBar₂) := by
    ext <;> simp [c₁, c₂, smul_eq_mul]
    field_simp [hvbar₂.ne']
    ring
  have hψ0 : ψ 0 = d₁ • (1, v₂) + d₂ • (0, vBar₂) := by
    ext <;> simp [d₁, d₂, smul_eq_mul]
    field_simp [hvbar₂.ne']
    ring
  rw [linear_case2bi_exhibitsTolerance_iff h hlam hv hvbar rfl rfl hφ0 hψ0, mem_evcDTolRegion_iff]
  have hd2_nn : 0 ≤ d₂ := by
    have hψ_eq := linear_eqOn_Ici_genEigenComb hv hvbar h.psi_sol hψ0
    have h1 : ∀ t ≥ 0, 0 ≤ (d₁ + d₂ * t) * Real.exp (lam * t) := by
      intro t ht
      have := (mem_nonnegQuad_iff.mp (h.psi_nonneg t ht)).1
      have heq : (ψ t).1 = (d₁ + d₂ * t) * Real.exp (lam * t) := by
        rw [hψ_eq t ht]
        simp [smul_eq_mul]
        ring
      linarith
    exact (forall_linear_exp_nonneg_iff'.mp h1).2
  have hsec : v₂ * (ψ 0).1 ≤ (ψ 0).2 := by
    dsimp [d₂] at hd2_nn
    rw [div_nonneg_iff] at hd2_nn
    rcases hd2_nn with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  have hc2_gt : c₂ > d₂ ↔ (ψ 0).2 < (φ 0).2 + v₂ * ((ψ 0).1 - (φ 0).1) := by
    dsimp [c₂, d₂]
    rw [gt_iff_lt, div_lt_div_iff_of_pos_right hvbar₂]
    constructor <;> intro hlt <;> linarith
  rw [hc2_gt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h.psi_nonneg 0 le_rfl, h1, hsec, h2⟩,
    fun ⟨_, h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Unboundedness of `evcDTolRegion v₂ p_r` in `x` whenever `0 ≤ v₂` and `v₂ * p_r.1 < p_r.2`
(Region 1d). -/
theorem evcDTolRegion_unbounded {v₂ : ℝ} (hv₂ : 0 ≤ v₂) {p_r : ℝ × ℝ}
    (hx : 0 ≤ p_r.1) (habove : v₂ * p_r.1 < p_r.2) (R : ℝ) :
    ∃ p ∈ evcDTolRegion v₂ p_r, R < p.1 := by
  let x : ℝ := max R p_r.1 + 1
  let y : ℝ := v₂ * x + (p_r.2 - v₂ * p_r.1) / 2
  have hx_ge : p_r.1 ≤ x := by dsimp [x]; linarith [le_max_right R p_r.1]
  have hx_pos : 0 < x := lt_of_le_of_lt hx (by dsimp [x]; linarith [le_max_right R p_r.1])
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    nlinarith
  refine ⟨(x, y), mem_evcDTolRegion_iff.mpr ⟨mem_nonnegQuad_iff.mpr ⟨hx_pos.le, hy_nonneg⟩,
    hx_ge, ?_, ?_⟩, by dsimp [x]; linarith [le_max_left R p_r.1]⟩
  · dsimp [y]; linarith
  · dsimp [y]; linarith

/-- **EVC `(d)` Region 1d (`v₂ * x_r < y_r`)**: when `0 ≤ v₂` and `0 < vBar₂`,
`(evcDTolRegion v₂ (φ 0)).Nonempty`, generalized coordinate `c₂ = ((φ 0).2 - v₂ * (φ 0).1) / vBar₂`
is strictly positive, and tolerance holds iff `ψ 0 ∈ evcDTolRegion v₂ (φ 0)` (`𝕀𝕍_{1d}`). -/
theorem evcD_region1d_exhibitsTolerance_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam v₂ vBar₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam < 0) (hv₂ : 0 ≤ v₂) (hvbar₂ : 0 < vBar₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam • (1, v₂))
    (hvbar : ODE.prodMatrixCLM A (0, vBar₂) - lam • (0, vBar₂) = (1, v₂))
    (hreg : v₂ * (φ 0).1 < (φ 0).2) :
    (evcDTolRegion v₂ (φ 0)).Nonempty ∧
      0 < ((φ 0).2 - v₂ * (φ 0).1) / vBar₂ ∧
      (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcDTolRegion v₂ (φ 0)) := by
  obtain ⟨p, hp, _⟩ := evcDTolRegion_unbounded hv₂ h.phi_init_pos.le hreg 0
  exact ⟨⟨p, hp⟩, div_pos (by linarith) hvbar₂, evcD_exhibitsTolerance_iff h hlam hvbar₂ hv hvbar⟩

/-- Boundary non-tolerance for EVC `(d)`: when `(φ 0).2 = v₂ * (φ 0).1`, `evcDTolRegion` is
empty and `NotExhibitsTolerance φ ψ` holds. -/
theorem evcD_boundary_notExhibitsTolerance {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam v₂ vBar₂ : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam < 0) (hvbar₂ : 0 < vBar₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam • (1, v₂))
    (hvbar : ODE.prodMatrixCLM A (0, vBar₂) - lam • (0, vBar₂) = (1, v₂))
    (hbdy : (φ 0).2 = v₂ * (φ 0).1) :
    evcDTolRegion v₂ (φ 0) = ∅ ∧ NotExhibitsTolerance φ ψ := by
  have hemp : evcDTolRegion v₂ (φ 0) = ∅ := by
    ext p
    rw [mem_evcDTolRegion_iff, iff_false_right (notMem_empty p)]
    rintro ⟨_, _, hsec, hlt⟩
    rw [hbdy] at hlt
    linarith
  refine ⟨hemp, (notExhibitsTolerance_iff_not h.a3).mpr ?_⟩
  rw [evcD_exhibitsTolerance_iff h hlam hvbar₂ hv hvbar, hemp]
  exact notMem_empty _

end EVCD

/-! ### 3. Table 1 Summary (`\label{Tab: EVCResults}`) and `2 × 2` Matrix Witnesses -/

section Table1AndWitnesses

/-- Modular summary of **EVC `(a)`** (`w₂ < 0 < v₂`) in Table 1 (`\label{Tab: EVCResults}`):
`basinPos = nonnegQuad`, Region 1a (`y_r = 0`) yields `NotExhibitsTolerance`, and Regions 2a and 3a
yield tolerance iff `ψ 0 ∈ evcATolRegion w₂ (φ 0)` (which is nonempty and bounded). -/
theorem evcA_summary {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ w₂ v₂ : ℝ}
    (hlam₂ : lam₂ < lam₁) (hlam₁ : lam₁ < 0) (hw₂ : w₂ < 0) (hv₂ : 0 < v₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂)) :
    basinPos (linearF A) (linearG A) = nonnegQuad ∧
      (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
        (φ 0).2 = 0 → NotExhibitsTolerance φ ψ) ∧
      (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
        0 < (φ 0).2 ∧ (φ 0).2 < v₂ * (φ 0).1 →
          (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcATolRegion w₂ (φ 0))) ∧
      (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
        v₂ * (φ 0).1 < (φ 0).2 →
          (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcATolRegion w₂ (φ 0))) ∧
      (∀ p_r : ℝ × ℝ, 0 ≤ p_r.1 → 0 < p_r.2 → (evcATolRegion w₂ p_r).Nonempty) :=
  ⟨evcA_basinPos_eq hlam₂ hlam₁ hw₂ hv₂ hv hw,
    fun _ _ h hy ↦ evcA_region1a_notExhibitsTolerance h hlam₂ hw₂ hv₂ hv hw hy,
    fun _ _ h hreg ↦ (evcA_region2a_exhibitsTolerance_iff h hlam₂ hw₂ hv₂ hv hw hreg).2.2.2,
    fun _ _ h hreg ↦ (evcA_region3a_exhibitsTolerance_iff h hlam₂ hw₂ hv₂ hv hw hreg).2.2.2,
    fun _ hx hy ↦ evcATolRegion_nonempty hx hy⟩

/-- Modular summary of **EVC `(b)`** (`0 < v₂ < w₂`) in Table 1 (`\label{Tab: EVCResults}`):
`basinPos = {p ∈ nonnegQuad | p.2 ≤ w₂ * p.1}`, Regions 1b–3b yield tolerance iff
`ψ 0 ∈ evcBTolRegion w₂ (φ 0)` (unbounded), and the boundary `y_r = w₂ * x_r` excludes tolerance. -/
theorem evcB_summary {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ v₂ w₂ : ℝ}
    (hlam₂ : lam₂ < lam₁) (hlam₁ : lam₁ < 0) (hv₂ : 0 < v₂) (hvw : v₂ < w₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂)) :
    basinPos (linearF A) (linearG A) = {p ∈ nonnegQuad | p.2 ≤ w₂ * p.1} ∧
      (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
        (φ 0).2 = 0 → (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcBTolRegion w₂ (φ 0))) ∧
      (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
        0 < (φ 0).2 ∧ (φ 0).2 < v₂ * (φ 0).1 →
          (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcBTolRegion w₂ (φ 0))) ∧
      (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
        v₂ * (φ 0).1 < (φ 0).2 ∧ (φ 0).2 < w₂ * (φ 0).1 →
          (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcBTolRegion w₂ (φ 0))) ∧
      (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
        (φ 0).2 = w₂ * (φ 0).1 → NotExhibitsTolerance φ ψ) ∧
      (∀ p_r : ℝ × ℝ, 0 ≤ p_r.1 → 0 ≤ p_r.2 → p_r.2 < w₂ * p_r.1 →
        ∀ R : ℝ, ∃ p ∈ evcBTolRegion w₂ p_r, R < p.1) :=
  ⟨evcB_basinPos_eq hlam₂ hlam₁ hv₂ hvw hv hw,
    fun _ _ h hreg ↦ (evcB_region1b_exhibitsTolerance_iff h hlam₂ hv₂ hvw hv hw hreg).2.2.2,
    fun _ _ h hreg ↦ (evcB_region2b_exhibitsTolerance_iff h hlam₂ hv₂ hvw hv hw hreg).2.2.2,
    fun _ _ h hreg ↦ (evcB_region3b_exhibitsTolerance_iff h hlam₂ hv₂ hvw hv hw hreg).2.2.2,
    fun _ _ h hbdy ↦ (evcB_boundary_notExhibitsTolerance h hlam₂ hvw hv hw hbdy).2,
    fun _ hx hy hb R ↦ evcBTolRegion_unbounded (hv₂.trans hvw) hx hy hb R⟩

/-- Modular summary of **EVC `(c)`** (`0 < w₂ < v₂`) in Table 1 (`\label{Tab: EVCResults}`):
`basinPos = {p ∈ nonnegQuad | w₂ * p.1 ≤ p.2}`, Regions 1c–2c yield tolerance iff
`ψ 0 ∈ evcCTolRegion w₂ (φ 0)` (unbounded), and the boundary `y_r = w₂ * x_r` excludes tolerance. -/
theorem evcC_summary {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ w₂ v₂ : ℝ}
    (hlam₂ : lam₂ < lam₁) (hlam₁ : lam₁ < 0) (hw₂ : 0 < w₂) (hwv : w₂ < v₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂))
    (hw : ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂)) :
    basinPos (linearF A) (linearG A) = {p ∈ nonnegQuad | w₂ * p.1 ≤ p.2} ∧
      (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
        w₂ * (φ 0).1 < (φ 0).2 ∧ (φ 0).2 < v₂ * (φ 0).1 →
          (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcCTolRegion w₂ (φ 0))) ∧
      (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
        v₂ * (φ 0).1 < (φ 0).2 →
          (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcCTolRegion w₂ (φ 0))) ∧
      (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
        (φ 0).2 = w₂ * (φ 0).1 → NotExhibitsTolerance φ ψ) ∧
      (∀ p_r : ℝ × ℝ, 0 ≤ p_r.1 → w₂ * p_r.1 < p_r.2 →
        ∀ R : ℝ, ∃ p ∈ evcCTolRegion w₂ p_r, R < p.1) :=
  ⟨evcC_basinPos_eq hlam₂ hlam₁ hw₂ hwv hv hw,
    fun _ _ h hreg ↦ (evcC_region1c_exhibitsTolerance_iff h hlam₂ hw₂ hwv hv hw hreg).2.2.2,
    fun _ _ h hreg ↦ (evcC_region2c_exhibitsTolerance_iff h hlam₂ hw₂ hwv hv hw hreg).2.2.2,
    fun _ _ h hbdy ↦ (evcC_boundary_notExhibitsTolerance h hlam₂ hwv hv hw hbdy).2,
    fun _ hx ha R ↦ evcCTolRegion_unbounded hw₂ hx ha R⟩

/-- Modular summary of **EVC `(d)`** (Case 2b(i), `v₂ ≥ 0`, `vBar₂ > 0`) in Table 1
(`\label{Tab: EVCResults}`): `basinPos = {p ∈ nonnegQuad | v₂ * p.1 ≤ p.2}`, Region 1d yields
tolerance iff `ψ 0 ∈ evcDTolRegion v₂ (φ 0)` (unbounded), and the boundary `y_r = v₂ * x_r`
excludes tolerance. -/
theorem evcD_summary {A : Matrix (Fin 2) (Fin 2) ℝ} {lam v₂ vBar₂ : ℝ}
    (hlam : lam < 0) (hv₂ : 0 ≤ v₂) (hvbar₂ : 0 < vBar₂)
    (hv : ODE.prodMatrixCLM A (1, v₂) = lam • (1, v₂))
    (hvbar : ODE.prodMatrixCLM A (0, vBar₂) - lam • (0, vBar₂) = (1, v₂)) :
    basinPos (linearF A) (linearG A) = {p ∈ nonnegQuad | v₂ * p.1 ≤ p.2} ∧
      (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
        v₂ * (φ 0).1 < (φ 0).2 →
          (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcDTolRegion v₂ (φ 0))) ∧
      (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
        (φ 0).2 = v₂ * (φ 0).1 → NotExhibitsTolerance φ ψ) ∧
      (∀ p_r : ℝ × ℝ, 0 ≤ p_r.1 → v₂ * p_r.1 < p_r.2 →
        ∀ R : ℝ, ∃ p ∈ evcDTolRegion v₂ p_r, R < p.1) :=
  ⟨evcD_basinPos_eq hlam hv₂ hvbar₂ hv hvbar,
    fun _ _ h hreg ↦ (evcD_region1d_exhibitsTolerance_iff h hlam hv₂ hvbar₂ hv hvbar hreg).2.2,
    fun _ _ h hbdy ↦ (evcD_boundary_notExhibitsTolerance h hlam hvbar₂ hv hvbar hbdy).2,
    fun _ hx ha R ↦ evcDTolRegion_unbounded hv₂ hx ha R⟩

/-- **Table 1 (`\label{Tab: EVCResults}`, `Day_Article.tex` lines 1149–1187)**: complete geometric
classification across EVCs `(a)`–`(d)` and Regions `1a–3a`, `1b–3b`, `1c–2c`, `1d`. -/
theorem table1_evc_summary :
    (∀ {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ w₂ v₂ : ℝ},
      lam₂ < lam₁ → lam₁ < 0 → w₂ < 0 → 0 < v₂ →
      ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂) →
      ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂) →
      basinPos (linearF A) (linearG A) = nonnegQuad ∧
        (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
          (φ 0).2 = 0 → NotExhibitsTolerance φ ψ) ∧
        (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
          0 < (φ 0).2 ∧ (φ 0).2 < v₂ * (φ 0).1 →
            (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcATolRegion w₂ (φ 0))) ∧
        (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
          v₂ * (φ 0).1 < (φ 0).2 →
            (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcATolRegion w₂ (φ 0))) ∧
        (∀ p_r : ℝ × ℝ, 0 ≤ p_r.1 → 0 < p_r.2 → (evcATolRegion w₂ p_r).Nonempty)) ∧
    (∀ {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ v₂ w₂ : ℝ},
      lam₂ < lam₁ → lam₁ < 0 → 0 < v₂ → v₂ < w₂ →
      ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂) →
      ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂) →
      basinPos (linearF A) (linearG A) = {p ∈ nonnegQuad | p.2 ≤ w₂ * p.1} ∧
        (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
          (φ 0).2 = 0 → (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcBTolRegion w₂ (φ 0))) ∧
        (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
          0 < (φ 0).2 ∧ (φ 0).2 < v₂ * (φ 0).1 →
            (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcBTolRegion w₂ (φ 0))) ∧
        (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
          v₂ * (φ 0).1 < (φ 0).2 ∧ (φ 0).2 < w₂ * (φ 0).1 →
            (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcBTolRegion w₂ (φ 0))) ∧
        (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
          (φ 0).2 = w₂ * (φ 0).1 → NotExhibitsTolerance φ ψ) ∧
        (∀ p_r : ℝ × ℝ, 0 ≤ p_r.1 → 0 ≤ p_r.2 → p_r.2 < w₂ * p_r.1 →
          ∀ R : ℝ, ∃ p ∈ evcBTolRegion w₂ p_r, R < p.1)) ∧
    (∀ {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ w₂ v₂ : ℝ},
      lam₂ < lam₁ → lam₁ < 0 → 0 < w₂ → w₂ < v₂ →
      ODE.prodMatrixCLM A (1, v₂) = lam₁ • (1, v₂) →
      ODE.prodMatrixCLM A (1, w₂) = lam₂ • (1, w₂) →
      basinPos (linearF A) (linearG A) = {p ∈ nonnegQuad | w₂ * p.1 ≤ p.2} ∧
        (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
          w₂ * (φ 0).1 < (φ 0).2 ∧ (φ 0).2 < v₂ * (φ 0).1 →
            (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcCTolRegion w₂ (φ 0))) ∧
        (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
          v₂ * (φ 0).1 < (φ 0).2 →
            (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcCTolRegion w₂ (φ 0))) ∧
        (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
          (φ 0).2 = w₂ * (φ 0).1 → NotExhibitsTolerance φ ψ) ∧
        (∀ p_r : ℝ × ℝ, 0 ≤ p_r.1 → w₂ * p_r.1 < p_r.2 →
          ∀ R : ℝ, ∃ p ∈ evcCTolRegion w₂ p_r, R < p.1)) ∧
    (∀ {A : Matrix (Fin 2) (Fin 2) ℝ} {lam v₂ vBar₂ : ℝ},
      lam < 0 → 0 ≤ v₂ → 0 < vBar₂ →
      ODE.prodMatrixCLM A (1, v₂) = lam • (1, v₂) →
      ODE.prodMatrixCLM A (0, vBar₂) - lam • (0, vBar₂) = (1, v₂) →
      basinPos (linearF A) (linearG A) = {p ∈ nonnegQuad | v₂ * p.1 ≤ p.2} ∧
        (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
          v₂ * (φ 0).1 < (φ 0).2 →
            (ExhibitsTolerance φ ψ ↔ ψ 0 ∈ evcDTolRegion v₂ (φ 0))) ∧
        (∀ φ ψ : ℝ → ℝ × ℝ, StandingAssumptions (linearF A) (linearG A) φ ψ →
          (φ 0).2 = v₂ * (φ 0).1 → NotExhibitsTolerance φ ψ) ∧
        (∀ p_r : ℝ × ℝ, 0 ≤ p_r.1 → v₂ * p_r.1 < p_r.2 →
          ∀ R : ℝ, ∃ p ∈ evcDTolRegion v₂ p_r, R < p.1)) :=
  ⟨fun hlam₂ hlam₁ hw₂ hv₂ hv hw ↦ evcA_summary hlam₂ hlam₁ hw₂ hv₂ hv hw,
    fun hlam₂ hlam₁ hv₂ hvw hv hw ↦ evcB_summary hlam₂ hlam₁ hv₂ hvw hv hw,
    fun hlam₂ hlam₁ hw₂ hwv hv hw ↦ evcC_summary hlam₂ hlam₁ hw₂ hwv hv hw,
    fun hlam hv₂ hvbar₂ hv hvbar ↦ evcD_summary hlam hv₂ hvbar₂ hv hvbar⟩

private lemma standingAssumptions_of_finTwo_realNode {A : Matrix (Fin 2) (Fin 2) ℝ}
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

/-- Non-vacuity witness for **EVC `(a)`**: `A = [[-3, 1], [1, -3]]` (`λ₁ = -2`, `λ₂ = -4`,
`v = (1, 1)`, `w = (1, -1)`), `φ(0) = (12, 4)` in Region 2a, and `ψ(0) = (13, 1) ∈ evcATolRegion`
satisfy `StandingAssumptions` and `ExhibitsTolerance φ ψ`. -/
theorem evcA_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = j then (-3 : ℝ) else 1
    let φ : ℝ → ℝ × ℝ := fun t ↦
      (8 * Real.exp (-2 * t) + 4 * Real.exp (-4 * t),
        8 * Real.exp (-2 * t) - 4 * Real.exp (-4 * t))
    let ψ : ℝ → ℝ × ℝ := fun t ↦
      (7 * Real.exp (-2 * t) + 6 * Real.exp (-4 * t),
        7 * Real.exp (-2 * t) - 6 * Real.exp (-4 * t))
    StandingAssumptions (linearF A) (linearG A) φ ψ ∧
      ODE.prodMatrixCLM A (1, 1) = (-2 : ℝ) • (1, 1) ∧
      ODE.prodMatrixCLM A (1, -1) = (-4 : ℝ) • (1, -1) ∧
      0 < (φ 0).2 ∧ (φ 0).2 < (1 : ℝ) * (φ 0).1 ∧
      ψ 0 ∈ evcATolRegion (-1) (φ 0) ∧
      ExhibitsTolerance φ ψ := by
  intro A φ ψ
  have hv : ODE.prodMatrixCLM A (1, 1) = (-2 : ℝ) • (1, 1) := by
    refine Prod.ext ?_ ?_
    · simp [A, ODE.prodMatrixCLM_apply]; norm_num
    · simp [A, ODE.prodMatrixCLM_apply]; norm_num
  have hw : ODE.prodMatrixCLM A (1, -1) = (-4 : ℝ) • (1, -1) := by
    refine Prod.ext ?_ ?_
    · simp [A, ODE.prodMatrixCLM_apply]; norm_num
    · simp [A, ODE.prodMatrixCLM_apply]; norm_num
  have hφ_eq : φ = fun t ↦ (8 * Real.exp (-2 * t)) • (1, 1) +
      (4 * Real.exp (-4 * t)) • (1, -1) := by
    funext t; refine Prod.ext (by simp [φ]) (by simp [φ]; ring)
  have hψ_eq : ψ = fun t ↦ (7 * Real.exp (-2 * t)) • (1, 1) +
      (6 * Real.exp (-4 * t)) • (1, -1) := by
    funext t; refine Prod.ext (by simp [ψ]) (by simp [ψ]; ring)
  have hφ_nn : ∀ t ≥ 0, φ t ∈ nonnegQuad := fun t ht ↦ by
    rw [mem_nonnegQuad_iff]
    have hexp : Real.exp (-4 * t) ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith)
    have hpos := Real.exp_pos (-4 * t)
    dsimp [φ]
    exact ⟨by linarith, by linarith⟩
  have hψ_nn : ∀ t ≥ 0, ψ t ∈ nonnegQuad := fun t ht ↦ by
    rw [mem_nonnegQuad_iff]
    have hexp : Real.exp (-4 * t) ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith)
    have hpos := Real.exp_pos (-4 * t)
    dsimp [ψ]
    exact ⟨by linarith, by linarith⟩
  have hst := standingAssumptions_of_finTwo_realNode
    (by simp [A, Matrix.trace_fin_two]) (by simp [A, Matrix.det_fin_two]; norm_num)
    (by simp [A, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num)
    (hφ_eq ▸ linear_isForwardSol_eigenComb hv hw 8 4)
    (hψ_eq ▸ linear_isForwardSol_eigenComb hv hw 7 6)
    (by simp [φ]; norm_num) (by simp [ψ]; norm_num) hφ_nn hψ_nn (by simp [φ, ψ]; norm_num)
  have hmem : ψ 0 ∈ evcATolRegion (-1) (φ 0) := by
    rw [mem_evcATolRegion_iff]
    exact ⟨hψ_nn 0 le_rfl, by simp [φ, ψ]; norm_num, by simp [φ, ψ]; norm_num⟩
  exact ⟨hst, hv, hw, by simp [φ]; norm_num, by simp [φ]; norm_num, hmem,
    (evcA_exhibitsTolerance_iff hst (by norm_num) (by norm_num) hv hw).mpr hmem⟩

/-- Non-vacuity witness for **EVC `(b)`**: `A = [[0, -1], [2, -3]]` (`λ₁ = -1`, `λ₂ = -2`,
`v = (1, 1)`, `w = (1, 2)`), `φ(0) = (1, 0)` in Region 1b, and `ψ(0) = (2, 3) ∈ evcBTolRegion`
satisfy `StandingAssumptions` and `ExhibitsTolerance φ ψ`. -/
theorem evcB_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (0 : ℝ) else -1) else (if j = 0 then 2 else -3)
    let φ : ℝ → ℝ × ℝ := fun t ↦
      (2 * Real.exp (-t) - Real.exp (-2 * t), 2 * Real.exp (-t) - 2 * Real.exp (-2 * t))
    let ψ : ℝ → ℝ × ℝ := fun t ↦
      (Real.exp (-t) + Real.exp (-2 * t), Real.exp (-t) + 2 * Real.exp (-2 * t))
    StandingAssumptions (linearF A) (linearG A) φ ψ ∧
      ODE.prodMatrixCLM A (1, 1) = (-1 : ℝ) • (1, 1) ∧
      ODE.prodMatrixCLM A (1, 2) = (-2 : ℝ) • (1, 2) ∧
      (φ 0).2 = 0 ∧
      ψ 0 ∈ evcBTolRegion 2 (φ 0) ∧
      ExhibitsTolerance φ ψ := by
  intro A φ ψ
  have hv : ODE.prodMatrixCLM A (1, 1) = (-1 : ℝ) • (1, 1) := by
    refine Prod.ext ?_ ?_
    · simp [A, ODE.prodMatrixCLM_apply]
    · simp [A, ODE.prodMatrixCLM_apply]; norm_num
  have hw : ODE.prodMatrixCLM A (1, 2) = (-2 : ℝ) • (1, 2) := by
    refine Prod.ext ?_ ?_
    · simp [A, ODE.prodMatrixCLM_apply]
    · simp [A, ODE.prodMatrixCLM_apply]; norm_num
  have hφ_eq : φ = fun t ↦ (2 * Real.exp (-1 * t)) • (1, 1) +
      ((-1 : ℝ) * Real.exp (-2 * t)) • (1, 2) := by
    funext t; refine Prod.ext (by simp [φ]; ring) (by simp [φ]; ring)
  have hψ_eq : ψ = fun t ↦ (1 * Real.exp (-1 * t)) • (1, 1) +
      (1 * Real.exp (-2 * t)) • (1, 2) := by
    funext t; refine Prod.ext (by simp [ψ]) (by simp [ψ]; ring)
  have hφ_nn : ∀ t ≥ 0, φ t ∈ nonnegQuad := fun t ht ↦ by
    rw [mem_nonnegQuad_iff]
    have hexp : Real.exp (-2 * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    have hpos := Real.exp_pos (-2 * t)
    dsimp [φ]
    exact ⟨by linarith, by linarith⟩
  have hψ_nn : ∀ t ≥ 0, ψ t ∈ nonnegQuad := fun t _ ↦ by
    rw [mem_nonnegQuad_iff]; constructor <;> positivity
  have hst := standingAssumptions_of_finTwo_realNode
    (by simp [A, Matrix.trace_fin_two]) (by simp [A, Matrix.det_fin_two])
    (by simp [A, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num)
    (hφ_eq ▸ linear_isForwardSol_eigenComb hv hw 2 (-1))
    (hψ_eq ▸ linear_isForwardSol_eigenComb hv hw 1 1)
    (by simp [φ]) (by simp [ψ]) hφ_nn hψ_nn (by simp [φ, ψ]; norm_num)
  have hmem : ψ 0 ∈ evcBTolRegion 2 (φ 0) := by
    rw [mem_evcBTolRegion_iff]
    exact ⟨hψ_nn 0 le_rfl, by simp [ψ]; norm_num, by simp [φ, ψ]; norm_num,
      by simp [φ, ψ]; norm_num⟩
  exact ⟨hst, hv, hw, by simp [φ], hmem,
    (evcB_exhibitsTolerance_iff hst (by norm_num) (by norm_num) hv hw).mpr hmem⟩

/-- Non-vacuity witness for **EVC `(c)`**: `A = [[-3, 1], [-2, 0]]` (`λ₁ = -1`, `λ₂ = -2`,
`v = (1, 2)`, `w = (1, 1)`), `φ(0) = (3, 5)` in Region 1c, and `ψ(0) = (4, 5) ∈ evcCTolRegion`
satisfy `StandingAssumptions` and `ExhibitsTolerance φ ψ`. -/
theorem evcC_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (-3 : ℝ) else 1) else (if j = 0 then -2 else 0)
    let φ : ℝ → ℝ × ℝ := fun t ↦
      (2 * Real.exp (-t) + Real.exp (-2 * t), 4 * Real.exp (-t) + Real.exp (-2 * t))
    let ψ : ℝ → ℝ × ℝ := fun t ↦
      (Real.exp (-t) + 3 * Real.exp (-2 * t), 2 * Real.exp (-t) + 3 * Real.exp (-2 * t))
    StandingAssumptions (linearF A) (linearG A) φ ψ ∧
      ODE.prodMatrixCLM A (1, 2) = (-1 : ℝ) • (1, 2) ∧
      ODE.prodMatrixCLM A (1, 1) = (-2 : ℝ) • (1, 1) ∧
      (1 : ℝ) * (φ 0).1 < (φ 0).2 ∧ (φ 0).2 < (2 : ℝ) * (φ 0).1 ∧
      ψ 0 ∈ evcCTolRegion 1 (φ 0) ∧
      ExhibitsTolerance φ ψ := by
  intro A φ ψ
  have hv : ODE.prodMatrixCLM A (1, 2) = (-1 : ℝ) • (1, 2) := by
    refine Prod.ext ?_ ?_
    · simp [A, ODE.prodMatrixCLM_apply]; norm_num
    · simp [A, ODE.prodMatrixCLM_apply]
  have hw : ODE.prodMatrixCLM A (1, 1) = (-2 : ℝ) • (1, 1) := by
    refine Prod.ext ?_ ?_
    · simp [A, ODE.prodMatrixCLM_apply]; norm_num
    · simp [A, ODE.prodMatrixCLM_apply]
  have hφ_eq : φ = fun t ↦ (2 * Real.exp (-1 * t)) • (1, 2) +
      (1 * Real.exp (-2 * t)) • (1, 1) := by
    funext t; refine Prod.ext (by simp [φ]) (by simp [φ]; ring)
  have hψ_eq : ψ = fun t ↦ (1 * Real.exp (-1 * t)) • (1, 2) +
      (3 * Real.exp (-2 * t)) • (1, 1) := by
    funext t; refine Prod.ext (by simp [ψ]) (by simp [ψ]; ring)
  have hφ_nn : ∀ t ≥ 0, φ t ∈ nonnegQuad := fun t _ ↦ by
    rw [mem_nonnegQuad_iff]; constructor <;> positivity
  have hψ_nn : ∀ t ≥ 0, ψ t ∈ nonnegQuad := fun t _ ↦ by
    rw [mem_nonnegQuad_iff]; constructor <;> positivity
  have hst := standingAssumptions_of_finTwo_realNode
    (by simp [A, Matrix.trace_fin_two]) (by simp [A, Matrix.det_fin_two])
    (by simp [A, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num)
    (hφ_eq ▸ linear_isForwardSol_eigenComb hv hw 2 1)
    (hψ_eq ▸ linear_isForwardSol_eigenComb hv hw 1 3)
    (by simp [φ]; norm_num) (by simp [ψ]; norm_num) hφ_nn hψ_nn (by simp [φ, ψ]; norm_num)
  have hmem : ψ 0 ∈ evcCTolRegion 1 (φ 0) := by
    rw [mem_evcCTolRegion_iff]
    exact ⟨hψ_nn 0 le_rfl, by simp [φ, ψ]; norm_num, by simp [ψ], by simp [φ, ψ]; norm_num⟩
  exact ⟨hst, hv, hw, by simp [φ]; norm_num, by simp [φ]; norm_num, hmem,
    (evcC_exhibitsTolerance_iff hst (by norm_num) (by norm_num) hv hw).mpr hmem⟩

/-- Non-vacuity witness for **EVC `(d)`**: `A = [[-2, 1], [-1, 0]]` (`λ = -1`, `v = (1, 1)`,
`vBar = (0, 1)`), `φ(0) = (1, 3)` in Region 1d, and `ψ(0) = (2, 3) ∈ evcDTolRegion` satisfy
`StandingAssumptions` and `ExhibitsTolerance φ ψ`. -/
theorem evcD_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (-2 : ℝ) else 1) else (if j = 0 then -1 else 0)
    let φ : ℝ → ℝ × ℝ := fun t ↦
      ((1 + 2 * t) * Real.exp (-t), (3 + 2 * t) * Real.exp (-t))
    let ψ : ℝ → ℝ × ℝ := fun t ↦
      ((2 + t) * Real.exp (-t), (3 + t) * Real.exp (-t))
    StandingAssumptions (linearF A) (linearG A) φ ψ ∧
      ODE.prodMatrixCLM A (1, 1) = (-1 : ℝ) • (1, 1) ∧
      ODE.prodMatrixCLM A (0, 1) - (-1 : ℝ) • (0, 1) = (1, 1) ∧
      (1 : ℝ) * (φ 0).1 < (φ 0).2 ∧
      ψ 0 ∈ evcDTolRegion 1 (φ 0) ∧
      ExhibitsTolerance φ ψ := by
  intro A φ ψ
  have hv : ODE.prodMatrixCLM A (1, 1) = (-1 : ℝ) • (1, 1) := by
    refine Prod.ext ?_ ?_
    · simp [A, ODE.prodMatrixCLM_apply]; norm_num
    · simp [A, ODE.prodMatrixCLM_apply]
  have hvbar : ODE.prodMatrixCLM A (0, 1) - (-1 : ℝ) • (0, 1) = (1, 1) := by
    ext <;> simp [A, ODE.prodMatrixCLM_apply]
  have hφ_eq : φ = fun t ↦ (1 * Real.exp (-1 * t)) • (1, 1) +
      (2 * t * Real.exp (-1 * t)) • (1, 1) + (2 * Real.exp (-1 * t)) • (0, 1) := by
    funext t; refine Prod.ext (by simp [φ]; ring) (by simp [φ]; ring)
  have hψ_eq : ψ = fun t ↦ (2 * Real.exp (-1 * t)) • (1, 1) +
      (1 * t * Real.exp (-1 * t)) • (1, 1) + (1 * Real.exp (-1 * t)) • (0, 1) := by
    funext t; refine Prod.ext (by simp [ψ]; ring) (by simp [ψ]; ring)
  have hφ_nn : ∀ t ≥ 0, φ t ∈ nonnegQuad := fun t ht ↦ by
    rw [mem_nonnegQuad_iff]; constructor <;> positivity
  have hψ_nn : ∀ t ≥ 0, ψ t ∈ nonnegQuad := fun t ht ↦ by
    rw [mem_nonnegQuad_iff]; constructor <;> positivity
  have hst := standingAssumptions_of_finTwo_realNode
    (by simp [A, Matrix.trace_fin_two]) (by simp [A, Matrix.det_fin_two])
    (by simp [A, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num)
    (hφ_eq ▸ linear_isForwardSol_genEigenComb hv hvbar 1 2)
    (hψ_eq ▸ linear_isForwardSol_genEigenComb hv hvbar 2 1)
    (by simp [φ]) (by simp [ψ]) hφ_nn hψ_nn (by simp [φ, ψ])
  have hmem : ψ 0 ∈ evcDTolRegion 1 (φ 0) := by
    rw [mem_evcDTolRegion_iff]
    exact ⟨hψ_nn 0 le_rfl, by simp [φ, ψ], by simp [ψ]; norm_num, by simp [φ, ψ]⟩
  exact ⟨hst, hv, hvbar, by simp [φ], hmem,
    (evcD_exhibitsTolerance_iff hst (by norm_num) (by norm_num) hv hvbar).mpr hmem⟩

end Table1AndWitnesses

end Papers.arxiv_0804_0248
