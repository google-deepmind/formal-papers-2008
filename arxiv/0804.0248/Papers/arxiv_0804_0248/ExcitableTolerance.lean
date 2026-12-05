module

public import Papers.arxiv_0804_0248.Excitability

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Topology.JordanCurve.Path

/-!
# Tolerance Regions for Excitable Trajectories (`arXiv:0804.0248v1`, Section 3.1)

Formalization of the sufficient tolerance results for $n$-excitable reference trajectories from
Section 3.1 (`\label{sub: basic}`) of Judy Day, Jonathan Rubin, and Carson C. Chow,
*Competition between transients in the rate of approach to a fixed point* (`arXiv:0804.0248v1`,
DOI `10.1137/080718929`, `Day_Article.tex`).

## Main declarations

- `Papers.«arxiv-0804.0248».excitableRegionT_nonempty`: nonemptiness of $T = G \cup S$ for an
  $n$-excitable trajectory.
- `Papers.«arxiv-0804.0248».exhibitsTolerance_of_mem_excitableRegionT`:
  Proposition 3.8 (`\label{Prop: Psi_inRegionS}`, $T \neq \emptyset$ and every $(x_p, y_p) \in T$
  exhibits tolerance).
- `Papers.«arxiv-0804.0248».exhibitsTolerance_of_mem_excitableRegionTHat`:
  Proposition 3.10 (`\label{THM: Inhibition_suf}`, if $f \le 0$ on $\hat{T}$ and
  $(x_p, y_p) \in \hat{T}$, tolerance is exhibited).
- `Papers.«arxiv-0804.0248».excitable_tolerance_witness`: concrete closed-form planar ODE system
  jointly inhabiting `IsOneExcitable`, `StandingAssumptions`, `excitableRegionS`
  (`TauCeti.jordanInside`), and `excitableRegionTHat` with `f ≤ 0`.

## Source correspondence

- `Day_Article.tex`:
  - Section 3.1 (`\label{sub: basic}`, lines 342–390):
    Proposition 3.8 (`\label{Prop: Psi_inRegionS}`),
    Proposition 3.10 (`\label{THM: Inhibition_suf}`).

## Formalization notes

None for the declarations in this module. (While the proof sketch of Proposition 3.10 on
line 388 asserts $\psi_1(t) \le x_p$ for all $t \ge 0$, which could fail if $\psi$ exits the
bottom of $\hat{T}$, the Jordan-arc trapping argument around $\phi([0, t_M])$ shows the
proposition itself holds unconditionally as stated.)
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_0804_0248

/-! ### 1. Tolerance in $T = G \cup S$ (Proposition 3.8) -/

section RegionT

/-- For an `n`-excitable forward trajectory satisfying `(A1)` and `(A2)`, the region `T = G ∪ S`
is nonempty. -/
theorem excitableRegionT_nonempty {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hex : IsExcitable n f g φ) (hφ : IsForwardSol f g φ) (hφ_init : 0 < (φ 0).1)
    (hφ_lim : Tendsto φ atTop (𝓝 (0, 0))) : (excitableRegionT φ).Nonempty := by
  have hl := hex.landmarks hφ hφ_init hφ_lim
  refine ⟨φ (excitableReturnTime φ), mem_excitableRegionT_iff.mpr (Or.inl ?_)⟩
  rw [mem_excitableGraphSegment_iff]
  exact ⟨excitableReturnTime φ, ⟨hl.1, le_rfl⟩, rfl⟩

/-- Any initial value in the graph segment `G = φ((0, t_r])` yields tolerance with respect to an
`n`-excitable reference trajectory `φ`. -/
theorem exhibitsTolerance_of_mem_excitableGraphSegment {n : ℕ} {f g : ℝ → ℝ → ℝ}
    {φ ψ : ℝ → ℝ × ℝ} (hex : IsExcitable n f g φ) (h : StandingAssumptions f g φ ψ)
    (hG : ψ 0 ∈ excitableGraphSegment φ) : ExhibitsTolerance φ ψ := by
  have hl := hex.landmarks h.phi_sol h.phi_init_pos h.phi_tendsto
  rw [mem_excitableGraphSegment_iff] at hG
  obtain ⟨τ, hτ, hτ_eq⟩ := hG
  have hshift_sol : IsForwardSol f g (fun t ↦ φ (t + τ)) := h.phi_sol.shift_forward hτ.1.le
  have hshift_nn : ∀ t ≥ 0, φ (t + τ) ∈ nonnegQuad := fun t ht ↦
    h.phi_nonneg (t + τ) (add_nonneg ht hτ.1.le)
  have heq : EqOn ψ (fun t ↦ φ (t + τ)) (Ici 0) :=
    eqOn_Ici_of_locallyLipschitzOn_nonnegQuad h.locLip (h.psi_sol.mono Subset.rfl)
      (hshift_sol.mono Subset.rfl) h.psi_nonneg hshift_nn (by simpa using hτ_eq.symm)
  let t_M := excitableMaxMaxTime φ
  have htM_pos : 0 < t_M := hl.2.2.2.2.2.2.1.trans_le hl.2.2.2.2.2.2.2.1
  have hlt_M : (φ (t_M + τ)).1 < excitableMaxX φ :=
    hl.2.2.2.2.2.2.2.2.2.2.2.1 (t_M + τ) (by linarith [hτ.1])
  rw [exhibitsTolerance_iff]
  refine ⟨t_M, htM_pos, ?_⟩
  rw [congrArg Prod.fst (heq htM_pos.le), hl.2.2.2.2.2.2.2.2.2.2.1]
  exact hlt_M

private lemma exhibitsTolerance_of_mem_jordanInside_of_pos_times {n : ℕ} {f g : ℝ → ℝ → ℝ}
    {φ ψ : ℝ → ℝ × ℝ} (hex : IsExcitable n f g φ) (h : StandingAssumptions f g φ ψ)
    (hy : (φ 0).2 < (φ (excitableReturnTime φ)).2) {t₀ : ℝ} (ht₀_nn : 0 ≤ t₀)
    (ht₀_lt_tm : t₀ < excitableMaxMinTime φ)
    (hψ_left : ∀ s ∈ Ioc 0 t₀, (φ 0).1 < (ψ s).1)
    (hψ_not_arc : ψ 0 ∉ φ '' Icc 0 (excitableReturnTime φ))
    (hz₀ : Complex.equivRealProdCLM.toHomeomorph.symm (ψ t₀) ∈
      TauCeti.jordanInside (excitableBoundaryCurve φ)) : ExhibitsTolerance φ ψ := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  let C := excitableBoundaryCurve φ
  let t_r := excitableReturnTime φ
  let M := excitableMaxX φ
  let t_m := excitableMaxMinTime φ
  have hl := hex.landmarks h.phi_sol h.phi_init_pos h.phi_tendsto
  have hC := hex.isJordanCurve_boundaryCurve h.locLip h.phi_sol h.phi_nonneg
    h.phi_init_pos h.phi_tendsto hy
  let A : Set ℝ := {t : ℝ | t₀ ≤ t ∧ e.symm (ψ t) ∉ TauCeti.jordanInside C}
  have hA_ne : A.Nonempty := by
    have hlim : Tendsto (fun t ↦ (ψ t).1) atTop (𝓝 0) :=
      continuous_fst.continuousAt.tendsto.comp h.psi_tendsto
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds h.phi_init_pos))
    let T' := max t₀ T
    have hout := halfplane_lt_re_subset_jordanOutside hC
      (hex.boundaryCurve_re_ge h.phi_sol h.phi_init_pos h.phi_tendsto)
      (show (e.symm (ψ T')).re < (φ 0).1 from hT T' (le_max_right _ _))
    exact ⟨T', le_max_left _ _,
      disjoint_right.mp (TauCeti.disjoint_jordanInside_jordanOutside C) hout⟩
  have hA_closed : IsClosed A := by
    have heq : A = {t ∈ Ici t₀ | e.symm (ψ t) ∈ (TauCeti.jordanInside C)ᶜ} := rfl
    rw [heq]
    exact (e.symm.continuous.comp_continuousOn
      (h.psi_sol.continuousOn.mono (Ici_subset_Ici.mpr ht₀_nn))).preimage_isClosed_of_isClosed
      isClosed_Ici hC.isOpen_jordanInside.isClosed_compl
  have hA_bdd : BddBelow A := ⟨t₀, fun _ hs ↦ hs.1⟩
  let t_exit : ℝ := sInf A
  have htexit_mem : t_exit ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
  have htexit_gt : t₀ < t_exit := lt_of_le_of_ne htexit_mem.1 fun heq ↦
    htexit_mem.2 (heq ▸ hz₀)
  have htexit_in_arc : ∀ t ∈ Ico t₀ t_exit, e.symm (ψ t) ∈ TauCeti.jordanInside C :=
    fun t ht ↦ by
      by_contra hnot
      exact not_lt_of_ge (csInf_le hA_bdd ⟨ht.1, hnot⟩) ht.2
  have hsub := hex.jordanInside_boundaryCurve_subset h.locLip h.phi_sol h.phi_nonneg
    h.phi_init_pos h.phi_tendsto hy
  have htexit_fst_gt : ∀ t ∈ Ico t₀ t_exit, (φ 0).1 < (ψ t).1 ∧ (ψ t).1 < M := fun t ht ↦ by
    have hmem := hsub ⟨e.symm (ψ t), htexit_in_arc t ht, e.apply_symm_apply _⟩
    exact ⟨hmem.1.1, hmem.1.2⟩
  have hfr : e.symm (ψ t_exit) ∈ C := by
    have hcl : e.symm (ψ t_exit) ∈ closure (TauCeti.jordanInside C) := by
      refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      have hcont : ContinuousWithinAt (fun t ↦ e.symm (ψ t)) (Ico t₀ t_exit) t_exit :=
        (e.symm.continuous.continuousAt.comp_continuousWithinAt
          (h.psi_sol.continuousOn.continuousWithinAt (ht₀_nn.trans htexit_mem.1))).mono
          (fun _ ht ↦ ht₀_nn.trans ht.1)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        (hcont.eventually (Metric.ball_mem_nhds _ hε))
      let s := max t₀ (t_exit - min (δ / 2) ((t_exit - t₀) / 2))
      have hmin_pos : 0 < min (δ / 2) ((t_exit - t₀) / 2) :=
        lt_min (half_pos hδ) (half_pos (sub_pos.mpr htexit_gt))
      have hs_mem : s ∈ Ico t₀ t_exit :=
        ⟨le_max_left _ _, max_lt htexit_gt (sub_lt_self t_exit hmin_pos)⟩
      have hs_dist : dist s t_exit < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_mem.2)]
        have hs_ge : t_exit - min (δ / 2) ((t_exit - t₀) / 2) ≤ s := le_max_right _ _
        linarith [min_le_left (δ / 2) ((t_exit - t₀) / 2)]
      exact ⟨e.symm (ψ s), htexit_in_arc s hs_mem, by
        simpa [dist_comm] using hball ⟨hs_dist, hs_mem⟩⟩
    have hfr_eq : frontier (TauCeti.jordanInside C) = C := hC.frontier_jordanInside
    rw [← hfr_eq]
    exact ⟨hcl, by rw [hC.isOpen_jordanInside.interior_eq]; exact htexit_mem.2⟩
  have htexit_fst : (ψ t_exit).1 = (φ 0).1 := by
    rw [mem_excitableBoundaryCurve_iff] at hfr
    obtain ⟨p, hp, hpeq⟩ := hfr
    have hpeq' : p = ψ t_exit := e.symm.injective hpeq
    rw [← hpeq']
    rcases hp with ⟨s, hs, rfl⟩ | ⟨hp1, _⟩
    · have htraj := traj_eq_of_eq_nonnegQuad h.locLip h.psi_sol h.phi_sol h.psi_nonneg
        h.phi_nonneg (ht₀_nn.trans htexit_mem.1) hs.1 hpeq'.symm
      rcases htraj with ⟨hle, h0⟩ | ⟨hle, h0⟩
      · exfalso
        exact hψ_not_arc ⟨s - t_exit, ⟨sub_nonneg.mpr hle, by linarith [hs.2]⟩, h0.symm⟩
      · by_cases hs0 : s = 0
        · rw [hs0, sub_zero] at h0
          exact congrArg Prod.fst (hpeq'.trans (h0 ▸ rfl))
        · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          have hlt_exit : t_exit - s < t_exit := by linarith
          rcases le_or_gt (t_exit - s) t₀ with hle' | hgt'
          · rcases (sub_nonneg.mpr hle).eq_or_lt with h0eq | hpos'
            · exfalso
              have h0' : ψ 0 = φ 0 := by rwa [← h0eq] at h0
              exact hψ_not_arc ⟨0, ⟨le_rfl, hl.1.le⟩, h0'.symm⟩
            · exfalso
              have := hψ_left (t_exit - s) ⟨hpos', hle'⟩
              linarith [congrArg Prod.fst h0]
          · exfalso
            have := (htexit_fst_gt (t_exit - s) ⟨hgt'.le, hlt_exit⟩).1
            linarith [congrArg Prod.fst h0]
    · exact hp1
  rcases lt_or_ge t_exit t_r with hlt_r | hge_r
  · have hpos_exit : 0 < t_exit := ht₀_nn.trans_lt htexit_gt
    exact exhibitsTolerance_iff.mpr
      ⟨t_exit, hpos_exit, htexit_fst ▸ hl.2.2.1 t_exit ⟨hpos_exit, hlt_r⟩⟩
  · have htm_pos : 0 < t_m := hl.2.2.2.2.2.2.1
    have htm_lt_exit : t_m < t_exit :=
      (hl.2.2.2.2.2.2.2.1.trans_lt hl.2.2.2.2.2.2.2.2.1).trans_le hge_r
    rw [exhibitsTolerance_iff]
    refine ⟨t_m, htm_pos, ?_⟩
    rw [hl.2.2.2.2.2.2.2.2.2.1]
    exact (htexit_fst_gt t_m ⟨ht₀_lt_tm.le, htm_lt_exit⟩).2

/-- Proposition 3.8 (`\label{Prop: Psi_inRegionS}`): for an `n`-excitable trajectory `φ`
satisfying `(A1)` and `(A2)`, the region `T = G ∪ S` is nonempty, and every pair `(φ, ψ)`
satisfying `(A1)-(A3)` with `ψ 0 ∈ T` exhibits tolerance. -/
theorem exhibitsTolerance_of_mem_excitableRegionT {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (hex : IsExcitable n f g φ) (h : StandingAssumptions f g φ ψ)
    (hψ_mem : ψ 0 ∈ excitableRegionT φ) :
    (excitableRegionT φ).Nonempty ∧ ExhibitsTolerance φ ψ := by
  refine ⟨excitableRegionT_nonempty hex h.phi_sol h.phi_init_pos h.phi_tendsto, ?_⟩
  rw [mem_excitableRegionT_iff] at hψ_mem
  rcases hψ_mem with hG | hS
  · exact exhibitsTolerance_of_mem_excitableGraphSegment hex h hG
  · rw [mem_excitableRegionS_iff] at hS
    have hl := hex.landmarks h.phi_sol h.phi_init_pos h.phi_tendsto
    rcases hS with hL | ⟨hy, hz_in⟩
    · rw [mem_excitableLeftSegment_iff] at hL
      have hy_tr : (φ 0).2 < (φ (excitableReturnTime φ)).2 := hL.2.1.trans_le hL.2.2
      rcases eq_or_lt_of_le hL.2.2 with hy_eq | hy_lt
      · have heq : ψ 0 = φ (excitableReturnTime φ) :=
          Prod.ext (hL.1.trans hl.2.1.symm) hy_eq
        refine exhibitsTolerance_of_mem_excitableGraphSegment hex h ?_
        rw [mem_excitableGraphSegment_iff]
        exact ⟨excitableReturnTime φ, ⟨hl.1, le_rfl⟩, heq.symm⟩
      · let e := Complex.equivRealProdCLM.toHomeomorph
        have hC := hex.isJordanCurve_boundaryCurve h.locLip h.phi_sol h.phi_nonneg
          h.phi_init_pos h.phi_tendsto hy_tr
        have hK_comp : IsCompact (e.symm '' (φ '' Icc 0 (excitableReturnTime φ))) :=
          (isCompact_Icc.image_of_continuousOn
            (h.phi_sol.continuousOn.mono Icc_subset_Ici_self)).image e.symm.continuous
        have hout_left := halfplane_lt_re_subset_jordanOutside hC
          (hex.boundaryCurve_re_ge h.phi_sol h.phi_init_pos h.phi_tendsto)
        have hnot_arc : e.symm ((φ 0).1, (ψ 0).2) ∉
            e.symm '' (φ '' Icc 0 (excitableReturnTime φ)) :=
          hex.not_mem_arc_of_fst_eq h.phi_sol h.phi_init_pos h.phi_tendsto
            (p := ((φ 0).1, (ψ 0).2)) rfl ⟨hL.2.1, hy_lt⟩
        have hC_rw : excitableBoundaryCurve φ =
            e.symm '' (φ '' Icc 0 (excitableReturnTime φ)) ∪
              e.symm '' ({(φ 0).1} ×ˢ Icc (φ 0).2 (φ (excitableReturnTime φ)).2) :=
          excitableBoundaryCurve_eq_union φ
        obtain ⟨r, hr, hball⟩ := exists_ball_right_subset_jordanInside_of_vertical
          (x₀ := (φ 0).1) hK_comp (hC_rw ▸ hC) (hC_rw ▸ hout_left) ⟨hL.2.1, hy_lt⟩ hnot_arc
        have hcont0 : ContinuousWithinAt (fun s ↦ e.symm (ψ s)) (Ici 0) 0 :=
          e.symm.continuous.continuousAt.comp_continuousWithinAt
            (h.psi_sol.continuousOn.continuousWithinAt le_rfl)
        obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp
          (hcont0.eventually (Metric.ball_mem_nhds _ hr))
        by_cases hhit : ∃ s ∈ Ioo 0 (min δ (excitableMaxMinTime φ)), (ψ s).1 ≤ (φ 0).1
        · obtain ⟨s, hs, hle⟩ := hhit
          have hs_lt_r : s < excitableReturnTime φ := hs.2.trans_le
            ((min_le_right _ _).trans
              (hl.2.2.2.2.2.2.2.1.trans_lt hl.2.2.2.2.2.2.2.2.1).le)
          exact exhibitsTolerance_iff.mpr ⟨s, hs.1, hle.trans_lt (hl.2.2.1 s ⟨hs.1, hs_lt_r⟩)⟩
        · push Not at hhit
          let t₀ : ℝ := (min δ (excitableMaxMinTime φ)) / 2
          have ht₀_pos : 0 < t₀ := half_pos (lt_min hδ hl.2.2.2.2.2.2.1)
          have ht₀_lt_min : t₀ < min δ (excitableMaxMinTime φ) :=
            half_lt_self (lt_min hδ hl.2.2.2.2.2.2.1)
          have ht₀_lt_tm : t₀ < excitableMaxMinTime φ := ht₀_lt_min.trans_le (min_le_right _ _)
          have ht₀_lt_δ : t₀ < δ := ht₀_lt_min.trans_le (min_le_left _ _)
          have hball_t₀ : e.symm (ψ t₀) ∈ ball (e.symm ((φ 0).1, (ψ 0).2)) r := by
            have hb := hδ_ball ⟨by
              rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; exact ht₀_lt_δ,
              ht₀_pos.le⟩
            dsimp only at hb
            rwa [show ψ 0 = ((φ 0).1, (ψ 0).2) from Prod.ext hL.1 rfl] at hb
          have hz_in' : e.symm (ψ t₀) ∈ TauCeti.jordanInside (excitableBoundaryCurve φ) := by
            rw [hC_rw]
            exact hball ⟨hball_t₀, hhit t₀ ⟨ht₀_pos, ht₀_lt_min⟩⟩
          exact exhibitsTolerance_of_mem_jordanInside_of_pos_times hex h hy_tr ht₀_pos.le
            ht₀_lt_tm (fun s hs ↦ hhit s ⟨hs.1, hs.2.trans_lt ht₀_lt_min⟩)
            (fun hmem ↦ hnot_arc ⟨ψ 0, hmem, congrArg e.symm (Prod.ext hL.1 rfl)⟩) hz_in'
    · let e := Complex.equivRealProdCLM.toHomeomorph
      have hnot_arc : ψ 0 ∉ φ '' Icc 0 (excitableReturnTime φ) := by
        rintro hmem
        have hz_C : e.symm (ψ 0) ∈ excitableBoundaryCurve φ := by
          rw [excitableBoundaryCurve_eq_union]
          exact Or.inl ⟨ψ 0, hmem, rfl⟩
        exact disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) hz_in hz_C
      exact exhibitsTolerance_of_mem_jordanInside_of_pos_times hex h hy le_rfl
        hl.2.2.2.2.2.2.1 (fun _ hs ↦ absurd hs.1 (not_lt.mpr hs.2)) hnot_arc hz_in

end RegionT

/-! ### 2. Tolerance in $\hat{T}$ (Proposition 3.10) -/

section RegionTHat

private lemma exists_ball_left_subset_jordanInside_of_vertical
    {K : Set ℂ} (hK : IsCompact K) {x₀ a b : ℝ}
    (hC : TauCeti.IsJordanCurve
      (K ∪ Complex.equivRealProdCLM.toHomeomorph.symm '' ({x₀} ×ˢ Icc a b)))
    (hout_right : {z : ℂ | x₀ < z.re} ⊆
      TauCeti.jordanOutside
        (K ∪ Complex.equivRealProdCLM.toHomeomorph.symm '' ({x₀} ×ˢ Icc a b)))
    {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo a b)
    (hp₀ : Complex.equivRealProdCLM.toHomeomorph.symm (x₀, y₀) ∉ K) :
    let e := Complex.equivRealProdCLM.toHomeomorph
    ∃ r > 0, {z ∈ ball (e.symm (x₀, y₀)) r | z.re < x₀} ⊆
      TauCeti.jordanInside (K ∪ e.symm '' ({x₀} ×ˢ Icc a b)) := by
  intro e
  let C := K ∪ e.symm '' ({x₀} ×ˢ Icc a b)
  let p₀ : ℂ := e.symm (x₀, y₀)
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl p₀ hp₀
  let r : ℝ := min r₀ (min (y₀ - a) (b - y₀))
  have hr : 0 < r := lt_min hr₀ (lt_min (sub_pos.mpr hy₀.1) (sub_pos.mpr hy₀.2))
  let H : Set ℂ := {z ∈ ball p₀ r | z.re < x₀}
  have hH_conv : Convex ℝ H :=
    (convex_ball p₀ r).inter ((convex_Iio x₀).linear_preimage Complex.reCLM.toLinearMap)
  have hH_disj : Disjoint H C := by
    refine disjoint_left.mpr fun z ⟨hz_ball, hz_re⟩ hzC ↦ ?_
    rcases hzC with hzK | ⟨q, ⟨hq1, _⟩, rfl⟩
    · exact hball₀ (ball_subset_ball (min_le_left _ _) hz_ball) hzK
    · have hre : (e.symm q).re = q.1 := rfl
      rw [mem_singleton_iff] at hq1
      linarith [hre, hq1]
  refine ⟨r, hr, ?_⟩
  rcases hC.subset_jordanInside_or_jordanOutside hH_conv.isPreconnected hH_disj with hin | hout
  · exact hin
  · exfalso
    have hball_sub : ball p₀ r ⊆ (TauCeti.jordanInside C)ᶜ := by
      intro z hz
      rw [← TauCeti.self_union_jordanOutside C]
      rcases lt_trichotomy z.re x₀ with hlt | heq | hgt
      · exact Or.inr (hout ⟨hz, hlt⟩)
      · refine Or.inl (Or.inr ⟨e z, ⟨?_, ?_⟩, e.symm_apply_apply z⟩)
        · change z.re = x₀; exact heq
        · have him : |z.im - y₀| < r := by
            have h1 : |z.im - p₀.im| ≤ ‖z - p₀‖ := by
              simpa using Complex.abs_im_le_norm (z - p₀)
            have hp₀_im : p₀.im = y₀ := rfl
            rw [hp₀_im] at h1
            exact h1.trans_lt (mem_ball_iff_norm.mp hz)
          have him' := abs_lt.mp him
          have hmin1 : r ≤ y₀ - a := (min_le_right _ _).trans (min_le_left _ _)
          have hmin2 : r ≤ b - y₀ := (min_le_right _ _).trans (min_le_right _ _)
          have he2 : (e z).2 = z.im := rfl
          rw [he2]
          exact ⟨by linarith, by linarith⟩
      · exact Or.inr (hout_right hgt)
    have hp₀_C : p₀ ∈ C := Or.inr ⟨(x₀, y₀), ⟨rfl, hy₀.1.le, hy₀.2.le⟩, rfl⟩
    have hp₀_fr : p₀ ∈ frontier (TauCeti.jordanInside C) := hC.frontier_jordanInside.symm ▸ hp₀_C
    obtain ⟨w, hw_in, hw_ball⟩ := Metric.mem_closure_iff.mp hp₀_fr.1 r hr
    exact hball_sub (by simpa [mem_ball, dist_comm] using hw_ball) hw_in

private lemma injOn_Icc_of_tendsto_zero {f g : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ × ℝ}
    (hv : LocallyLipschitzOn nonnegQuad (planarField f g)) (hψ : IsForwardSol f g ψ)
    (hψ_nn : ∀ t ≥ 0, ψ t ∈ nonnegQuad) (hψ_lim : Tendsto ψ atTop (𝓝 (0, 0)))
    {a b : ℝ} (ha : 0 ≤ a) (hnonzero : ∀ t ∈ Icc a b, ψ t ≠ (0, 0)) :
    InjOn ψ (Icc a b) := by
  intro s hs t ht heq
  by_contra hne
  wlog hst : s < t
  · exact this hv hψ hψ_nn hψ_lim ha hnonzero ht hs heq.symm (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hst) (Ne.symm hne))
  have hs0 : 0 ≤ s := ha.trans hs.1
  have ht0 : 0 ≤ t := ha.trans ht.1
  have h1 : IsForwardSol f g (fun u ↦ ψ (s + u)) := by
    simpa only [add_comm] using hψ.shift_forward hs0
  have h2 : IsForwardSol f g (fun u ↦ ψ (t + u)) := by
    simpa only [add_comm] using hψ.shift_forward ht0
  have hper : ∀ u ≥ 0, ψ (s + u) = ψ (t + u) :=
    eqOn_Ici_of_locallyLipschitzOn_nonnegQuad hv (h1.mono Subset.rfl) (h2.mono Subset.rfl)
      (fun u hu ↦ hψ_nn (s + u) (add_nonneg hs0 hu))
      (fun u hu ↦ hψ_nn (t + u) (add_nonneg ht0 hu)) (by simpa using heq)
  let p : ℝ := t - s
  have hp : 0 < p := sub_pos.mpr hst
  have hpow : ∀ k : ℕ, ψ (s + (k : ℝ) * p) = ψ s := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hper ((k : ℝ) * p) (mul_nonneg (Nat.cast_nonneg k) hp.le)
      rw [show s + ((k + 1 : ℕ) : ℝ) * p = t + (k : ℝ) * p by push_cast; dsimp [p]; ring]
      rw [← hstep, ih]
  have hlim_k : Tendsto (fun k : ℕ ↦ ψ (s + (k : ℝ) * p)) atTop (𝓝 (0, 0)) :=
    hψ_lim.comp (tendsto_atTop_add_const_left atTop s
      ((tendsto_natCast_atTop_atTop).atTop_mul_const hp))
  have hlim_c : Tendsto (fun k : ℕ ↦ ψ (s + (k : ℝ) * p)) atTop (𝓝 (ψ s)) := by
    simp only [hpow]; exact tendsto_const_nhds
  exact hnonzero s hs (tendsto_nhds_unique hlim_c hlim_k)

private noncomputable def outerFrameFun (x₀ M y_end y_M u : ℝ) : ℝ × ℝ :=
  if u ≤ 1 / 4 then (x₀, y_M + 4 * u)
  else if u ≤ 1 / 2 then (x₀ + (4 * u - 1) * (M + 1 - x₀), y_M + 1)
  else if u ≤ 3 / 4 then (M + 1, (y_M + 1) - (4 * u - 2) * (y_M + 1 - y_end))
  else (M + 1 - (4 * u - 3), y_end)

private lemma outerFrameFun_continuous (x₀ M y_end y_M : ℝ) :
    Continuous (outerFrameFun x₀ M y_end y_M) := by
  have hc1 : Continuous (fun u : ℝ ↦ (x₀, y_M + 4 * u)) := by fun_prop
  have hc2 : Continuous (fun u : ℝ ↦ (x₀ + (4 * u - 1) * (M + 1 - x₀), y_M + 1)) := by fun_prop
  have hc3 :
      Continuous (fun u : ℝ ↦ (M + 1, (y_M + 1) - (4 * u - 2) * (y_M + 1 - y_end))) := by
    fun_prop
  have hc4 : Continuous (fun u : ℝ ↦ (M + 1 - (4 * u - 3), y_end)) := by fun_prop
  refine hc1.if_le (hc2.if_le (hc3.if_le hc4 continuous_id continuous_const ?_)
    continuous_id continuous_const ?_) continuous_id continuous_const ?_
  · intro u hu; rw [hu]; apply Prod.ext <;> ring
  · intro u hu; rw [hu]
    simp only [show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num, ↓reduceIte]
    apply Prod.ext <;> ring
  · intro u hu; rw [hu]
    simp only [show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]
    apply Prod.ext <;> ring

private lemma outerFrameFun_injOn (x₀ M y_end y_M : ℝ) (hx : x₀ < M) (hy : y_end < y_M) :
    InjOn (outerFrameFun x₀ M y_end y_M) (Icc 0 1) := by
  intro u₁ hu₁ u₂ hu₂ heq
  rcases le_or_gt u₁ (1 / 4) with h1a | h1b <;>
    rcases le_or_gt u₂ (1 / 4) with h2a | h2b
  · simp only [outerFrameFun, h1a, h2a, ↓reduceIte, Prod.mk.injEq] at heq
    linarith [heq.2]
  · simp only [outerFrameFun, h1a, ↓reduceIte] at heq
    rcases le_or_gt u₂ (1 / 2) with h2c | h2d
    · simp only [not_le.mpr h2b, ↓reduceIte, h2c, Prod.mk.injEq] at heq
      have hmul : (4 * u₂ - 1) * (M + 1 - x₀) = 0 := by linarith [heq.1]
      rcases mul_eq_zero.mp hmul with h | h <;> linarith
    · rcases le_or_gt u₂ (3 / 4) with h2e | h2f
      · simp only [not_le.mpr h2b, ↓reduceIte, not_le.mpr h2d, h2e, Prod.mk.injEq] at heq
        linarith [heq.1]
      · simp only [not_le.mpr h2b, ↓reduceIte, not_le.mpr h2d, not_le.mpr h2f,
          Prod.mk.injEq] at heq
        linarith [heq.1, hu₂.2]
  · simp only [outerFrameFun, h2a, ↓reduceIte] at heq
    rcases le_or_gt u₁ (1 / 2) with h1c | h1d
    · simp only [not_le.mpr h1b, ↓reduceIte, h1c, Prod.mk.injEq] at heq
      have hmul : (4 * u₁ - 1) * (M + 1 - x₀) = 0 := by linarith [heq.1]
      rcases mul_eq_zero.mp hmul with h | h <;> linarith
    · rcases le_or_gt u₁ (3 / 4) with h1e | h1f
      · simp only [not_le.mpr h1b, ↓reduceIte, not_le.mpr h1d, h1e, Prod.mk.injEq] at heq
        linarith [heq.1]
      · simp only [not_le.mpr h1b, ↓reduceIte, not_le.mpr h1d, not_le.mpr h1f,
          Prod.mk.injEq] at heq
        linarith [heq.1, hu₁.2]
  · rcases le_or_gt u₁ (1 / 2) with h1c | h1d <;>
      rcases le_or_gt u₂ (1 / 2) with h2c | h2d
    · simp only [outerFrameFun, not_le.mpr h1b, not_le.mpr h2b, h1c, h2c, ↓reduceIte,
        Prod.mk.injEq] at heq
      have hmul : 4 * (u₁ - u₂) * (M + 1 - x₀) = 0 := by linear_combination heq.1
      rcases mul_eq_zero.mp hmul with h | h <;> linarith
    · rcases le_or_gt u₂ (3 / 4) with h2e | h2f
      · simp only [outerFrameFun, not_le.mpr h1b, not_le.mpr h2b, h1c, not_le.mpr h2d, h2e,
          ↓reduceIte, Prod.mk.injEq] at heq
        have hmul1 : (4 * u₁ - 2) * (M + 1 - x₀) = 0 := by linarith [heq.1]
        have hmul2 : (4 * u₂ - 2) * (y_M + 1 - y_end) = 0 := by linarith [heq.2]
        rcases mul_eq_zero.mp hmul1 with ha | hb <;>
          rcases mul_eq_zero.mp hmul2 with hc | hd <;> linarith
      · simp only [outerFrameFun, not_le.mpr h1b, not_le.mpr h2b, h1c, not_le.mpr h2d,
          not_le.mpr h2f, ↓reduceIte, Prod.mk.injEq] at heq
        linarith [heq.2]
    · rcases le_or_gt u₁ (3 / 4) with h1e | h1f
      · simp only [outerFrameFun, not_le.mpr h1b, not_le.mpr h2b, not_le.mpr h1d, h1e, h2c,
          ↓reduceIte, Prod.mk.injEq] at heq
        have hmul1 : (4 * u₂ - 2) * (M + 1 - x₀) = 0 := by linarith [heq.1]
        have hmul2 : (4 * u₁ - 2) * (y_M + 1 - y_end) = 0 := by linarith [heq.2]
        rcases mul_eq_zero.mp hmul1 with ha | hb <;>
          rcases mul_eq_zero.mp hmul2 with hc | hd <;> linarith
      · simp only [outerFrameFun, not_le.mpr h1b, not_le.mpr h2b, not_le.mpr h1d, not_le.mpr h1f,
          h2c, ↓reduceIte, Prod.mk.injEq] at heq
        linarith [heq.2]
    · rcases le_or_gt u₁ (3 / 4) with h1e | h1f <;>
        rcases le_or_gt u₂ (3 / 4) with h2e | h2f
      · simp only [outerFrameFun, not_le.mpr h1b, not_le.mpr h2b, not_le.mpr h1d, not_le.mpr h2d,
          h1e, h2e, ↓reduceIte, Prod.mk.injEq] at heq
        have hmul : 4 * (u₁ - u₂) * (y_M + 1 - y_end) = 0 := by linear_combination -heq.2
        rcases mul_eq_zero.mp hmul with h | h <;> linarith
      · simp only [outerFrameFun, not_le.mpr h1b, not_le.mpr h2b, not_le.mpr h1d, not_le.mpr h2d,
          h1e, not_le.mpr h2f, ↓reduceIte, Prod.mk.injEq] at heq
        have hmul2 : (4 * u₁ - 3) * (y_M + 1 - y_end) = 0 := by linarith [heq.2]
        rcases mul_eq_zero.mp hmul2 with h | h <;> linarith [heq.1]
      · simp only [outerFrameFun, not_le.mpr h1b, not_le.mpr h2b, not_le.mpr h1d, not_le.mpr h2d,
          not_le.mpr h1f, h2e, ↓reduceIte, Prod.mk.injEq] at heq
        have hmul2 : (4 * u₂ - 3) * (y_M + 1 - y_end) = 0 := by linarith [heq.2]
        rcases mul_eq_zero.mp hmul2 with h | h <;> linarith [heq.1]
      · simp only [outerFrameFun, not_le.mpr h1b, not_le.mpr h2b, not_le.mpr h1d, not_le.mpr h2d,
          not_le.mpr h1f, not_le.mpr h2f, ↓reduceIte, Prod.mk.injEq] at heq
        linarith [heq.1]

private lemma outerFrameFun_mem_or_lt (x₀ M y_end y_M : ℝ) (hx : x₀ < M) (hy : y_end < y_M)
    {u : ℝ} (hu : u ∈ Icc 0 1) :
    let p := outerFrameFun x₀ M y_end y_M u
    x₀ ≤ p.1 ∧ p.1 ≤ M + 1 ∧ y_end ≤ p.2 ∧ p.2 ≤ y_M + 1 ∧
      (p = (x₀, y_M) ∨ p = (M, y_end) ∨ M < p.1 ∨ y_M < p.2) := by
  intro p
  dsimp only [p, outerFrameFun]
  split_ifs with h1 h2 h3
  · refine ⟨le_rfl, by linarith, by linarith [hu.1], by linarith, ?_⟩
    rcases hu.1.eq_or_lt with rfl | hpos
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (Or.inr (by dsimp; linarith)))
  · have hm1 : 0 < 4 * u - 1 := by linarith
    have hm2 : 4 * u - 1 ≤ 1 := by linarith
    refine ⟨by nlinarith, by nlinarith, by linarith, le_rfl,
      Or.inr (Or.inr (Or.inr (by dsimp; linarith)))⟩
  · have hm1 : 0 ≤ 4 * u - 2 := by linarith
    have hm2 : 4 * u - 2 ≤ 1 := by linarith
    refine ⟨by linarith, le_rfl, by nlinarith, by nlinarith,
      Or.inr (Or.inr (Or.inl (by dsimp; linarith)))⟩
  · have hm1 : 0 < 4 * u - 3 := by linarith
    have hm2 : 4 * u - 3 ≤ 1 := by linarith [hu.2]
    refine ⟨by linarith, by linarith, le_rfl, by linarith, ?_⟩
    rcases hu.2.eq_or_lt with rfl | hlt
    · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inr (Or.inr (Or.inl (by dsimp; linarith)))

private lemma outerFrameFun_jordanInside_corner {x₀ M y_end y_M : ℝ} (hx : x₀ < M)
    (hy : y_end < y_M) (γ₁ : Path (Complex.equivRealProdCLM.toHomeomorph.symm (x₀, y_M))
      (Complex.equivRealProdCLM.toHomeomorph.symm (M, y_end)))
    (hγ₁_re_le : ∀ u : unitInterval, (γ₁ u).re ≤ M)
    (hγ₁_int : ∀ u : unitInterval, u ≠ 0 → u ≠ 1 → (γ₁ u).re < M ∧ (γ₁ u).im < y_M)
    (hJ : TauCeti.IsJordanCurve (range γ₁ ∪
      range (fun u : unitInterval ↦
        Complex.equivRealProdCLM.toHomeomorph.symm (outerFrameFun x₀ M y_end y_M u))))
    (hJ_re_le : ∀ z ∈ range γ₁ ∪
      range (fun u : unitInterval ↦
        Complex.equivRealProdCLM.toHomeomorph.symm (outerFrameFun x₀ M y_end y_M u)),
      z.re ≤ M + 1) :
    Complex.equivRealProdCLM.toHomeomorph.symm (M, y_M) ∈
      TauCeti.jordanInside (range γ₁ ∪
        range (fun u : unitInterval ↦
          Complex.equivRealProdCLM.toHomeomorph.symm (outerFrameFun x₀ M y_end y_M u))) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  let γ₂f : unitInterval → ℂ := fun u ↦ e.symm (outerFrameFun x₀ M y_end y_M u)
  let J := range γ₁ ∪ range γ₂f
  let V : Set ℂ := e.symm '' ({M + 1} ×ˢ Icc y_end (y_M + 1))
  let K : Set ℂ := range γ₁ ∪ e.symm '' (outerFrameFun x₀ M y_end y_M ''
    (Icc 0 (1 / 2) ∪ Icc (3 / 4) 1))
  have hJ_eq : J = K ∪ V := by
    ext z
    simp only [J, K, V, γ₂f, mem_union, mem_range, mem_image, mem_prod, mem_singleton_iff]
    constructor
    · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact Or.inl (Or.inl ⟨u, rfl⟩)
      · rcases le_or_gt (u : ℝ) (1 / 2) with h12 | h12
        · exact Or.inl (Or.inr ⟨_, ⟨u, Or.inl ⟨u.2.1, h12⟩, rfl⟩, rfl⟩)
        · rcases le_or_gt (u : ℝ) (3 / 4) with h34 | h34
          · refine Or.inr ⟨_, ⟨?_, ?_, ?_⟩, rfl⟩
            · dsimp only [outerFrameFun]
              split_ifs <;> linarith
            · exact (outerFrameFun_mem_or_lt x₀ M y_end y_M hx hy u.2).2.2.1
            · exact (outerFrameFun_mem_or_lt x₀ M y_end y_M hx hy u.2).2.2.2.1
          · exact Or.inl (Or.inr ⟨_, ⟨u, Or.inr ⟨h34.le, u.2.2⟩, rfl⟩, rfl⟩)
    · rintro ((⟨u, rfl⟩ | ⟨p, ⟨u, hu, rfl⟩, rfl⟩) | ⟨p, ⟨hp1, hp2⟩, rfl⟩)
      · exact Or.inl ⟨u, rfl⟩
      · have hu' : u ∈ Icc (0 : ℝ) 1 := by
          rcases hu with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
        exact Or.inr ⟨⟨u, hu'⟩, rfl⟩
      · have hy_pos : 0 < y_M + 1 - y_end := by linarith
        let v : ℝ := (2 + ((y_M + 1) - p.2) / (y_M + 1 - y_end)) / 4
        have hv_mem : v ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
          have hd1 : 0 ≤ (y_M + 1 - p.2) / (y_M + 1 - y_end) := div_nonneg (by linarith [hp2.2])
            hy_pos.le
          have hd2 : (y_M + 1 - p.2) / (y_M + 1 - y_end) ≤ 1 :=
            (div_le_one hy_pos).mpr (by linarith [hp2.1])
          dsimp [v]
          exact ⟨by linarith [hd1], by linarith [hd2]⟩
        refine Or.inr ⟨⟨v, by linarith [hv_mem.1], by linarith [hv_mem.2]⟩, ?_⟩
        apply congrArg e.symm
        apply Prod.ext
        · dsimp only [outerFrameFun]
          split_ifs with h14 h12 h34
          · linarith [hv_mem.1]
          · have hv12 : v = 1 / 2 := le_antisymm h12 hv_mem.1
            dsimp
            rw [hv12, hp1]
            ring
          · exact hp1.symm
          · exact absurd hv_mem.2 h34
        · dsimp only [outerFrameFun]
          split_ifs with h14 h12 h34
          · linarith [hv_mem.1]
          · have hv12 : v = 1 / 2 := le_antisymm h12 hv_mem.1
            dsimp [v] at hv12
            have hdiv : (y_M + 1 - p.2) / (y_M + 1 - y_end) = 0 := by linarith [hv12]
            have hnum : y_M + 1 - p.2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hy_pos.ne'
            linarith [hnum]
          · dsimp [v]; field_simp [hy_pos.ne']; ring
          · exact absurd hv_mem.2 h34
  have hK_comp : IsCompact K := (isCompact_range γ₁.continuous).union
    (((isCompact_Icc.union isCompact_Icc).image
      (outerFrameFun_continuous x₀ M y_end y_M)).image e.symm.continuous)
  have hnotK : e.symm (M + 1, y_M + 1 / 2) ∉ K := by
    rintro (⟨u, hu⟩ | ⟨p, ⟨u, hu, rfl⟩, hp⟩)
    · have h1 := hγ₁_re_le u
      have hp' := congrArg Complex.re hu
      change (γ₁ u).re = M + 1 at hp'
      linarith
    · have hpeq := e.symm.injective hp
      dsimp only [outerFrameFun] at hpeq
      rcases hu with hu12 | hu34
      · split_ifs at hpeq with h14 h12 <;>
          have h1 := congrArg Prod.fst hpeq <;> have h2 := congrArg Prod.snd hpeq <;>
          dsimp at h1 h2 <;> nlinarith [hu12.1, hu12.2, hx, hy]
      · split_ifs at hpeq with h14 h12 h34 <;>
          have h1 := congrArg Prod.fst hpeq <;> have h2 := congrArg Prod.snd hpeq <;>
          dsimp at h1 h2 <;> nlinarith [hu34.1, hu34.2, hx, hy]
  have hout_right := halfplane_gt_re_subset_jordanOutside hJ hJ_re_le
  obtain ⟨r, hr, hball_left⟩ := exists_ball_left_subset_jordanInside_of_vertical hK_comp
    (hJ_eq ▸ hJ) (hJ_eq ▸ hout_right) (show y_M + 1 / 2 ∈ Ioo y_end (y_M + 1) by
      exact ⟨by linarith, by linarith⟩) hnotK
  let δ := min (r / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  let p₁ : ℂ := e.symm (M + 1 - δ, y_M + 1 / 2)
  have hp₁_in : p₁ ∈ TauCeti.jordanInside J := by
    rw [hJ_eq]
    refine hball_left ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      have hdiff : p₁ - e.symm (M + 1, y_M + 1 / 2) = ((-δ : ℝ) : ℂ) := by
        apply Complex.ext
        · change (M + 1 - δ) - (M + 1) = -δ; ring
        · change (y_M + 1 / 2) - (y_M + 1 / 2) = 0; ring
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (neg_lt_zero.mpr hδ), neg_neg]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    · change M + 1 - δ < M + 1; linarith
  let seg : ℝ → ℂ := fun u ↦ e.symm ((1 - u) * (M + 1 - δ) + u * M,
    (1 - u) * (y_M + 1 / 2) + u * y_M)
  have hseg_disj : ∀ u ∈ Icc 0 1, seg u ∉ J := fun u hu hmem ↦ by
    have hre_b : M ≤ (seg u).re ∧ (seg u).re < M + 1 :=
      ⟨by change M ≤ (1 - u) * (M + 1 - δ) + u * M
          nlinarith [hu.1, hu.2, min_le_right (r / 2) (1 / 2)],
        by change (1 - u) * (M + 1 - δ) + u * M < M + 1
           have : (1 - u) * (M + 1 - δ) + u * M = M + (1 - u) * (1 - δ) := by ring
           nlinarith [hu.1, hu.2, hδ, min_le_right (r / 2) (1 / 2)]⟩
    have him_b : y_M ≤ (seg u).im ∧ (seg u).im < y_M + 1 :=
      ⟨by change y_M ≤ (1 - u) * (y_M + 1 / 2) + u * y_M; nlinarith [hu.1, hu.2],
        by change (1 - u) * (y_M + 1 / 2) + u * y_M < y_M + 1; nlinarith [hu.1, hu.2]⟩
    rcases hmem with ⟨v, hv⟩ | ⟨v, hv⟩
    · by_cases hv0 : v = 0
      · have : (seg u).re = x₀ := by rw [← hv, hv0, γ₁.source]; rfl
        linarith [hre_b.1]
      · by_cases hv1 : v = 1
        · have : (seg u).im = y_end := by rw [← hv, hv1, γ₁.target]; rfl
          linarith [him_b.1]
        · have := (hγ₁_int v hv0 hv1).1
          rw [hv] at this
          linarith [hre_b.1]
    · have hveq := e.symm.injective hv
      have hre : (outerFrameFun x₀ M y_end y_M v).1 = (seg u).re := congrArg Prod.fst hveq
      have him : (outerFrameFun x₀ M y_end y_M v).2 = (seg u).im := congrArg Prod.snd hveq
      dsimp only [outerFrameFun] at hre him
      split_ifs at hre him with h1 h2 h3
      · linarith [hre_b.1]
      · linarith [him_b.2]
      · linarith [hre_b.2]
      · linarith [him_b.1]
  have hseg_cont : ContinuousOn seg (Icc 0 1) := by fun_prop
  have hseg_conn : IsConnected (seg '' Icc 0 1) :=
    (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).image seg hseg_cont
  have hseg_disj' : Disjoint (seg '' Icc 0 1) J :=
    disjoint_left.mpr fun z ⟨u, hu, hz⟩ ↦ hz ▸ hseg_disj u hu
  rcases hJ.subset_jordanInside_or_jordanOutside hseg_conn.isPreconnected hseg_disj' with hin | hout
  · exact hin ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [seg, e]⟩
  · exfalso
    have hp₁_seg : p₁ = seg 0 := by simp [p₁, seg]
    exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside J) hp₁_in
      (hout ⟨0, ⟨le_rfl, zero_le_one⟩, hp₁_seg.symm⟩)

private lemma outerFrameFun_trapping_contradiction {x_r x₀ M y_end y_M : ℝ}
    (hxr : x_r < x₀) (hx : x₀ < M) (hy : y_end < y_M)
    {ψ_arc : ℝ → ℝ × ℝ} {t₀ t_hit : ℝ} (ht₀ : t₀ < t_hit)
    (hψ_cont : ContinuousOn ψ_arc (Icc t₀ t_hit)) (hψ_inj : InjOn ψ_arc (Icc t₀ t_hit))
    (hψ_start : ψ_arc t₀ = (x₀, y_M)) (hψ_end : ψ_arc t_hit = (M, y_end))
    (hψ_int : ∀ t ∈ Ioo t₀ t_hit,
      x_r < (ψ_arc t).1 ∧ (ψ_arc t).1 < M ∧ (ψ_arc t).2 < y_M)
    (hψ_lo : ∀ t ∈ Icc t₀ t_hit, x_r < (ψ_arc t).1)
    {φ_arc : ℝ → ℝ × ℝ} {t_M : ℝ} (htM : 0 < t_M)
    (hφ_cont : ContinuousOn φ_arc (Icc 0 t_M))
    (hφ_start : (φ_arc 0).1 = x_r) (hφ_end : φ_arc t_M = (M, y_M))
    (hφ_box : ∀ s ∈ Icc 0 t_M, x_r ≤ (φ_arc s).1 ∧ (φ_arc s).1 ≤ M ∧ (φ_arc s).2 ≤ y_M)
    (hφ_top : ∀ s ∈ Ico 0 t_M, (φ_arc s).2 < y_M)
    (hdisj : ∀ s ∈ Icc 0 t_M, ∀ t ∈ Icc t₀ t_hit, φ_arc s ≠ ψ_arc t) : False := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  let γ₁ : Path (e.symm (x₀, y_M)) (e.symm (M, y_end)) :=
    { toFun := fun u ↦ e.symm (ψ_arc ((1 - (u : ℝ)) * t₀ + (u : ℝ) * t_hit))
      continuous_toFun := e.symm.continuous.comp (hψ_cont.comp_continuous
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const))
        fun u ↦ ⟨by nlinarith [u.2.1, u.2.2, ht₀.le], by nlinarith [u.2.1, u.2.2, ht₀.le]⟩)
      source' := by simp [hψ_start]
      target' := by simp [hψ_end] }
  let γ₂ : Path (e.symm (x₀, y_M)) (e.symm (M, y_end)) :=
    { toFun := fun u ↦ e.symm (outerFrameFun x₀ M y_end y_M u)
      continuous_toFun := e.symm.continuous.comp
        ((outerFrameFun_continuous x₀ M y_end y_M).comp continuous_subtype_val)
      source' := by simp [outerFrameFun]
      target' := by apply congrArg e.symm; norm_num [outerFrameFun] }
  have hγ₁_inj : Function.Injective γ₁ := fun u₁ u₂ hu ↦ by
    have hm₁ : (1 - (u₁ : ℝ)) * t₀ + (u₁ : ℝ) * t_hit ∈ Icc t₀ t_hit :=
      ⟨by nlinarith [u₁.2.1, u₁.2.2, ht₀.le], by nlinarith [u₁.2.1, u₁.2.2, ht₀.le]⟩
    have hm₂ : (1 - (u₂ : ℝ)) * t₀ + (u₂ : ℝ) * t_hit ∈ Icc t₀ t_hit :=
      ⟨by nlinarith [u₂.2.1, u₂.2.2, ht₀.le], by nlinarith [u₂.2.1, u₂.2.2, ht₀.le]⟩
    have heq := hψ_inj hm₁ hm₂ (e.symm.injective hu)
    apply Subtype.ext
    have hmul : ((u₁ : ℝ) - u₂) * (t_hit - t₀) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · exact absurd h (sub_pos.mpr ht₀).ne'
  have hγ₂_inj : Function.Injective γ₂ := fun u₁ u₂ hu ↦ Subtype.ext <|
    outerFrameFun_injOn x₀ M y_end y_M hx hy u₁.2 u₂.2 (e.symm.injective hu)
  have hmeet : range γ₁ ∩ range γ₂ = {e.symm (x₀, y_M), e.symm (M, y_end)} := by
    apply Subset.antisymm
    · rintro z ⟨⟨u₁, rfl⟩, ⟨u₂, hu₂⟩⟩
      rcases eq_or_lt_of_le u₁.2.1 with h0 | h0
      · exact Or.inl (by rw [show u₁ = 0 from Subtype.ext h0.symm, γ₁.source])
      · rcases eq_or_lt_of_le u₁.2.2 with h1 | h1
        · exact Or.inr (by rw [show u₁ = 1 from Subtype.ext h1, γ₁.target]; exact mem_singleton _)
        · exfalso
          let t := (1 - (u₁ : ℝ)) * t₀ + (u₁ : ℝ) * t_hit
          have h1' := hψ_int t ⟨by nlinarith, by nlinarith⟩
          have h2' := outerFrameFun_mem_or_lt x₀ M y_end y_M hx hy u₂.2
          have hpeq := e.symm.injective hu₂
          rcases h2'.2.2.2.2 with heq | heq | hM | hyM
          · have : (ψ_arc t).2 = y_M := by rw [← hpeq, heq]
            linarith [h1'.2.2]
          · have : (ψ_arc t).1 = M := by rw [← hpeq, heq]
            linarith [h1'.2.1]
          · rw [hpeq] at hM; linarith [h1'.2.1]
          · rw [hpeq] at hyM; linarith [h1'.2.2]
    · rintro z (rfl | rfl)
      · exact ⟨γ₁.source_mem_range, γ₂.source_mem_range⟩
      · exact ⟨γ₁.target_mem_range, γ₂.target_mem_range⟩
  let J := range γ₁ ∪ range γ₂
  have hJ : TauCeti.IsJordanCurve J :=
    TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hγ₁_inj hγ₂_inj hmeet
  have hγ₁_re_le : ∀ u : unitInterval, (γ₁ u).re ≤ M := fun u ↦ by
    rcases eq_or_lt_of_le u.2.1 with h0 | h0
    · rw [show u = 0 from Subtype.ext h0.symm, γ₁.source]; exact hx.le
    · rcases eq_or_lt_of_le u.2.2 with h1 | h1
      · rw [show u = 1 from Subtype.ext h1, γ₁.target]; rfl
      · exact (hψ_int _ ⟨by nlinarith, by nlinarith⟩).2.1.le
  have hγ₁_int : ∀ u : unitInterval, u ≠ 0 → u ≠ 1 →
      (γ₁ u).re < M ∧ (γ₁ u).im < y_M := fun u hu0 hu1 ↦ by
    have h0 : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 fun h ↦ hu0 (Subtype.ext h.symm)
    have h1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h ↦ hu1 (Subtype.ext h)
    have hi := hψ_int ((1 - (u : ℝ)) * t₀ + (u : ℝ) * t_hit) ⟨by nlinarith, by nlinarith⟩
    exact ⟨hi.2.1, hi.2.2⟩
  have hJ_re_le : ∀ z ∈ J, z.re ≤ M + 1 := by
    rintro z (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact (hγ₁_re_le u).trans (by linarith)
    · exact (outerFrameFun_mem_or_lt x₀ M y_end y_M hx hy u.2).2.1
  have hJ_re_gt : ∀ z ∈ J, x_r < z.re := by
    rintro z (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact hψ_lo _ ⟨by nlinarith [u.2.1, u.2.2, ht₀.le], by nlinarith [u.2.1, u.2.2, ht₀.le]⟩
    · exact hxr.trans_le (outerFrameFun_mem_or_lt x₀ M y_end y_M hx hy u.2).1
  have hφ_end_in : e.symm (φ_arc t_M) ∈ TauCeti.jordanInside J := by
    rw [hφ_end]
    exact outerFrameFun_jordanInside_corner hx hy γ₁ hγ₁_re_le hγ₁_int hJ hJ_re_le
  have hJ_comp : IsCompact J :=
    (isCompact_range γ₁.continuous).union (isCompact_range γ₂.continuous)
  obtain ⟨z_min, hz_min, hmin⟩ :=
    hJ_comp.exists_isMinOn ⟨γ₂ 0, Or.inr ⟨0, rfl⟩⟩ Complex.continuous_re.continuousOn
  have hφ_start_out : e.symm (φ_arc 0) ∈ TauCeti.jordanOutside J := by
    refine halfplane_lt_re_subset_jordanOutside hJ (a := (x_r + z_min.re) / 2) ?_ ?_
    · exact fun z hz ↦ le_trans (by linarith [hJ_re_gt z_min hz_min]) (hmin hz)
    · change (φ_arc 0).1 < (x_r + z_min.re) / 2
      rw [hφ_start]
      linarith [hJ_re_gt z_min hz_min]
  have hφ_disj : Disjoint (e.symm '' (φ_arc '' Icc 0 t_M)) J := by
    refine disjoint_left.mpr fun z ⟨_, ⟨s, hs, rfl⟩, hzeq⟩ hzJ ↦ ?_
    have hz' : z = e.symm (φ_arc s) := hzeq.symm
    rw [hz'] at hzJ
    rcases hzJ with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hu_mem : (1 - (u : ℝ)) * t₀ + (u : ℝ) * t_hit ∈ Icc t₀ t_hit :=
        ⟨by nlinarith [u.2.1, u.2.2, ht₀.le], by nlinarith [u.2.1, u.2.2, ht₀.le]⟩
      exact hdisj s hs _ hu_mem (e.symm.injective hu.symm)
    · have hm := outerFrameFun_mem_or_lt x₀ M y_end y_M hx hy u.2
      have hpeq := e.symm.injective hu
      rcases hm.2.2.2.2 with heq | heq | hM | hyM
      · have hs_eq : s = t_M := by
          by_contra hsne
          have hlt := hφ_top s ⟨hs.1, lt_of_le_of_ne hs.2 hsne⟩
          have : (φ_arc s).2 = y_M := by rw [← hpeq, heq]
          linarith
        have : (φ_arc t_M).1 = x₀ := by rw [← hs_eq, ← hpeq, heq]
        rw [hφ_end] at this
        linarith
      · exact hdisj s hs t_hit ⟨ht₀.le, le_rfl⟩
          ((e.symm.injective hu).symm.trans (heq.trans hψ_end.symm))
      · have : (φ_arc s).1 = (outerFrameFun x₀ M y_end y_M u).1 := congrArg Prod.fst hpeq.symm
        linarith [(hφ_box s hs).2.1]
      · have : (φ_arc s).2 = (outerFrameFun x₀ M y_end y_M u).2 := congrArg Prod.snd hpeq.symm
        linarith [(hφ_box s hs).2.2]
  have hconn : IsConnected (e.symm '' (φ_arc '' Icc 0 t_M)) :=
    ((isConnected_Icc htM.le).image _ hφ_cont).image _ e.symm.continuous.continuousOn
  rcases hJ.subset_jordanInside_or_jordanOutside hconn.isPreconnected hφ_disj with hin | hout
  · exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside J)
      (hin ⟨φ_arc 0, ⟨0, ⟨le_rfl, htM.le⟩, rfl⟩, rfl⟩) hφ_start_out
  · exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside J)
      hφ_end_in (hout ⟨φ_arc t_M, ⟨t_M, ⟨htM.le, le_rfl⟩, rfl⟩, rfl⟩)

/-- Proposition 3.10 (`\label{THM: Inhibition_suf}`): for an `n`-excitable reference trajectory
`φ` under `StandingAssumptions`, if `f ≤ 0` on `T̂ = excitableRegionTHat f g φ` and `ψ 0 ∈ T̂`,
then tolerance is exhibited. -/
theorem exhibitsTolerance_of_mem_excitableRegionTHat {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (hex : IsExcitable n f g φ) (h : StandingAssumptions f g φ ψ)
    (hψ_mem : ψ 0 ∈ excitableRegionTHat f g φ)
    (hf_nonpos : ∀ p ∈ excitableRegionTHat f g φ, f p.1 p.2 ≤ 0) :
    ExhibitsTolerance φ ψ := by
  by_contra hnot
  have hge_all : ∀ t ≥ 0, (φ t).1 ≤ (ψ t).1 :=
    notExhibitsTolerance_iff.mp ((notExhibitsTolerance_iff_not h.a3).mpr hnot)
  rw [isExcitable_iff] at hex
  obtain ⟨te, hte⟩ := hex
  have hex' : IsExcitable n f g φ := isExcitable_iff.mpr ⟨te, hte⟩
  have hl := hex'.landmarks h.phi_sol h.phi_init_pos h.phi_tendsto
  let t_r := excitableReturnTime φ
  let M := excitableMaxX φ
  let t_M := excitableMaxMaxTime φ
  let y_M := (φ t_M).2
  have htM_pos : 0 < t_M := hl.2.2.2.2.2.2.1.trans_le hl.2.2.2.2.2.2.2.1
  have htM_lt_r : t_M < t_r := hl.2.2.2.2.2.2.2.2.1
  have hφ_tM : φ t_M = (M, y_M) := Prod.ext hl.2.2.2.2.2.2.2.2.2.2.1 rfl
  rw [mem_excitableRegionTHat_iff] at hψ_mem
  obtain ⟨hx_p, hy_p, hnot_T, _⟩ := hψ_mem
  let A_hit : Set ℝ := {t ∈ Icc 0 t_M | M ≤ (ψ t).1}
  have hAhit_ne : A_hit.Nonempty :=
    ⟨t_M, ⟨htM_pos.le, le_rfl⟩,
      calc M = (φ t_M).1 := hl.2.2.2.2.2.2.2.2.2.2.1.symm
        _ ≤ (ψ t_M).1 := hge_all t_M htM_pos.le⟩
  have hAhit_closed : IsClosed A_hit :=
    (h.psi_sol.continuousOn_fst.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let t_hit : ℝ := sInf A_hit
  have hthit_mem : t_hit ∈ A_hit := hAhit_closed.csInf_mem hAhit_ne ⟨0, fun _ ht ↦ ht.1.1⟩
  have hthit_pos : 0 < t_hit := lt_of_le_of_ne hthit_mem.1.1 fun heq ↦
    not_le_of_gt hx_p.2 (heq ▸ hthit_mem.2)
  have hthit_lt_M : ∀ t ∈ Ico 0 t_hit, (ψ t).1 < M := fun t ht ↦ by
    by_contra hge
    exact not_lt_of_ge (csInf_le (⟨0, fun _ hs ↦ hs.1.1⟩ : BddBelow A_hit)
      ⟨⟨ht.1, ht.2.le.trans hthit_mem.1.2⟩, not_lt.mp hge⟩) ht.2
  have hthit_fst : (ψ t_hit).1 = M := le_antisymm (by
    by_contra hgt
    push Not at hgt
    have hcont : ContinuousWithinAt (fun t ↦ (ψ t).1) (Icc 0 t_hit) t_hit :=
      (h.psi_sol.continuousOn_fst.continuousWithinAt hthit_mem.1.1).mono
        (fun _ ht ↦ ht.1)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcont.eventually (lt_mem_nhds hgt))
    let s := max 0 (t_hit - min (δ / 2) (t_hit / 2))
    have hmin_pos : 0 < min (δ / 2) (t_hit / 2) := lt_min (half_pos hδ) (half_pos hthit_pos)
    have hs_mem : s ∈ Ico 0 t_hit :=
      ⟨le_max_left _ _, max_lt hthit_pos (sub_lt_self t_hit hmin_pos)⟩
    have hs_dist : dist s t_hit < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_mem.2)]
      have hs_ge : t_hit - min (δ / 2) (t_hit / 2) ≤ s := le_max_right _ _
      linarith [min_le_left (δ / 2) (t_hit / 2)]
    have hlt := hball ⟨hs_dist, hs_mem.1, hs_mem.2.le⟩
    exact absurd hlt (not_lt.mpr (hthit_lt_M s hs_mem).le)) hthit_mem.2
  have hψ_xr_gt : ∀ t ∈ Icc 0 t_hit, (φ 0).1 < (ψ t).1 := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact hx_p.1
    · exact (hl.2.2.1 t ⟨ht0, ht.2.trans_lt (hthit_mem.1.2.trans_lt htM_lt_r)⟩).trans_le
        (hge_all t ht.1)
  have hdisj : ∀ s ∈ Icc 0 t_r, ∀ t ∈ Icc 0 t_hit, φ s ≠ ψ t := fun s hs t ht heq ↦ by
    rcases traj_eq_of_eq_nonnegQuad h.locLip h.phi_sol h.psi_sol h.phi_nonneg h.psi_nonneg
        hs.1 ht.1 heq with ⟨hle, h0⟩ | ⟨hle, h0⟩
    · have ht_sub : t - s ∈ Icc 0 t_hit := ⟨sub_nonneg.mpr hle, by linarith [ht.2, hs.1]⟩
      linarith [congrArg Prod.fst h0, hψ_xr_gt (t - s) ht_sub]
    · have hs_sub : 0 < s - t := lt_of_le_of_ne (sub_nonneg.mpr hle) fun heq0 ↦ by
        have h0' : φ 0 = ψ 0 := by rwa [← heq0] at h0
        linarith [congrArg Prod.fst h0', hx_p.1]
      exact hnot_T (mem_excitableRegionT_iff.mpr (Or.inl (mem_excitableGraphSegment_iff.mpr
        ⟨s - t, ⟨hs_sub, by linarith [hs.2, ht.1]⟩, h0⟩)))
  have hψ_not_T : ∀ t ∈ Icc 0 t_hit, ψ t ∉ excitableRegionT φ := fun t ht hmem ↦ by
    rw [mem_excitableRegionT_iff] at hmem
    rcases hmem with hG | hS
    · rw [mem_excitableGraphSegment_iff] at hG
      obtain ⟨s, hs, hseq⟩ := hG
      exact hdisj s ⟨hs.1.le, hs.2⟩ t ht hseq
    · rw [mem_excitableRegionS_iff] at hS
      rcases hS with hL | ⟨hy, hz_in⟩
      · rw [mem_excitableLeftSegment_iff] at hL
        linarith [hL.1, hψ_xr_gt t ht]
      · let e := Complex.equivRealProdCLM.toHomeomorph
        let C := excitableBoundaryCurve φ
        have hC := hex'.isJordanCurve_boundaryCurve h.locLip h.phi_sol h.phi_nonneg
          h.phi_init_pos h.phi_tendsto hy
        have h0_out : e.symm (ψ 0) ∈ TauCeti.jordanOutside C := by
          have h0_not_in : e.symm (ψ 0) ∉ TauCeti.jordanInside C := fun hi ↦
            hnot_T (mem_excitableRegionT_iff.mpr
              (Or.inr (mem_excitableRegionS_iff.mpr (Or.inr ⟨hy, hi⟩))))
          have h0_not_C : e.symm (ψ 0) ∉ C := by
            rw [mem_excitableBoundaryCurve_iff]
            rintro ⟨p, hp, hpeq⟩
            have hpeq' := e.symm.injective hpeq
            rcases hp with ⟨s, hs, rfl⟩ | ⟨hp1, _⟩
            · exact hdisj s hs 0 ⟨le_rfl, hthit_pos.le⟩ hpeq'
            · linarith [mem_singleton_iff.mp hp1, congrArg Prod.fst hpeq', hx_p.1]
          have h0_compl :
              e.symm (ψ 0) ∈ TauCeti.jordanInside C ∪ TauCeti.jordanOutside C := by
            rw [TauCeti.jordanInside_union_jordanOutside C]
            exact h0_not_C
          exact h0_compl.resolve_left h0_not_in
        have hC_disj : Disjoint (e.symm '' (ψ '' Icc 0 t_hit)) C := by
          refine disjoint_left.mpr fun z ⟨_, ⟨s, hs, rfl⟩, hzeq⟩ hzC ↦ ?_
          rw [← hzeq, mem_excitableBoundaryCurve_iff] at hzC
          obtain ⟨p, hp, hpeq⟩ := hzC
          have hpeq' := e.symm.injective hpeq
          rcases hp with ⟨r, hr, rfl⟩ | ⟨hp1, _⟩
          · exact hdisj r hr s hs hpeq'
          · linarith [mem_singleton_iff.mp hp1, congrArg Prod.fst hpeq', hψ_xr_gt s hs]
        have hconn : IsConnected (e.symm '' (ψ '' Icc 0 t_hit)) :=
          ((isConnected_Icc hthit_pos.le).image _
            (h.psi_sol.continuousOn.mono Icc_subset_Ici_self)).image _
            e.symm.continuous.continuousOn
        rcases hC.subset_jordanInside_or_jordanOutside hconn.isPreconnected hC_disj with hin | hout
        · exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside C)
            (hin ⟨ψ 0, ⟨0, ⟨le_rfl, hthit_pos.le⟩, rfl⟩, rfl⟩) h0_out
        · exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside C)
            hz_in (hout ⟨ψ t, ⟨t, ht, rfl⟩, rfl⟩)
  have hthit_lt_yM : (ψ t_hit).2 < y_M := by
    refine lt_of_le_of_ne ?_ fun heq ↦ by
      have hsame : φ t_M = ψ t_hit := Prod.ext (hl.2.2.2.2.2.2.2.2.2.2.1.trans hthit_fst.symm)
        heq.symm
      exact hdisj t_M ⟨htM_pos.le, htM_lt_r.le⟩ t_hit ⟨hthit_pos.le, le_rfl⟩ hsame
    by_contra hgt
    push Not at hgt
    have hcont : ContinuousWithinAt (fun t ↦ (ψ t).2) (Icc 0 t_hit) t_hit :=
      (h.psi_sol.continuousOn_snd.continuousWithinAt hthit_mem.1.1).mono (fun _ ht ↦ ht.1)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcont.eventually (lt_mem_nhds hgt))
    let a := max 0 (t_hit - δ / 2)
    have ha_lt : a < t_hit := by
      rcases max_cases 0 (t_hit - δ / 2) with ⟨hm, _⟩ | ⟨hm, _⟩
      · linarith
      · linarith [hm]
    have ha_nn : 0 ≤ a := le_max_left _ _
    have hderiv_nonpos : ∀ t ∈ interior (Icc a t_hit), deriv (fun s ↦ (ψ s).1) t ≤ 0 := by
      intro t ht
      rw [interior_Icc] at ht
      have ht_nn : 0 ≤ t := ha_nn.trans ht.1.le
      have ht_mem_hit : t ∈ Ico 0 t_hit := ⟨ht_nn, ht.2⟩
      have ht_dist : dist t t_hit < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
        linarith [le_max_right 0 (t_hit - δ / 2), ht.1]
      have hy_gt : y_M < (ψ t).2 := hball ⟨ht_dist, ht_nn, ht.2.le⟩
      have hbasin : ψ t ∈ basinPosRight f g (φ 0).1 :=
        mem_basinPosRight_iff.mpr
          ⟨mem_basinPos_iff.mpr ⟨fun u ↦ ψ (u + t), by simp, h.psi_sol.shift_forward ht_nn,
            fun u hu ↦ h.psi_nonneg (u + t) (add_nonneg hu ht_nn),
            h.psi_tendsto.comp (tendsto_atTop_add_const_right atTop t tendsto_id)⟩,
            (hψ_xr_gt t ⟨ht_nn, ht.2.le⟩).le,
            (mem_nonnegQuad_iff.mp (h.psi_nonneg t ht_nn)).2⟩
      have hmem_That : ψ t ∈ excitableRegionTHat f g φ := mem_excitableRegionTHat_iff.mpr
        ⟨⟨hψ_xr_gt t ⟨ht_nn, ht.2.le⟩, hthit_lt_M t ht_mem_hit⟩, hy_gt,
          hψ_not_T t ⟨ht_nn, ht.2.le⟩, hbasin⟩
      rw [(h.psi_sol.hasDerivAt_fst_of_pos (ha_nn.trans_lt ht.1)).deriv]
      exact hf_nonpos (ψ t) hmem_That
    have hdiff_on : DifferentiableOn ℝ (fun s ↦ (ψ s).1) (interior (Icc a t_hit)) := fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (h.psi_sol.hasDerivAt_fst_of_pos
        (ha_nn.trans_lt ht.1)).differentiableAt.differentiableWithinAt
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a t_hit)
      (h.psi_sol.continuousOn_fst.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha_nn)))
      hdiff_on hderiv_nonpos
    have hle := hanti ⟨le_rfl, ha_lt.le⟩ ⟨ha_lt.le, le_rfl⟩ ha_lt.le
    linarith [hthit_fst, hthit_lt_M a ⟨ha_nn, ha_lt⟩]
  let A_top : Set ℝ := {t ∈ Icc 0 t_hit | y_M ≤ (ψ t).2}
  have hAtop_ne : A_top.Nonempty := ⟨0, ⟨le_rfl, hthit_pos.le⟩, hy_p.le⟩
  have hAtop_closed : IsClosed A_top :=
    (h.psi_sol.continuousOn_snd.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let t₀ : ℝ := sSup A_top
  have ht₀_mem : t₀ ∈ A_top := hAtop_closed.csSup_mem hAtop_ne ⟨t_hit, fun _ ht ↦ ht.1.2⟩
  have ht₀_lt : t₀ < t_hit := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦
    not_lt_of_ge (heq ▸ ht₀_mem.2) hthit_lt_yM
  have ht₀_lt_yM : ∀ t ∈ Ioc t₀ t_hit, (ψ t).2 < y_M := fun t ht ↦ by
    by_contra hge
    exact not_lt_of_ge (le_csSup (⟨t_hit, fun _ hs ↦ hs.1.2⟩ : BddAbove A_top)
      ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, not_lt.mp hge⟩) ht.1
  have ht₀_snd : (ψ t₀).2 = y_M := le_antisymm (by
    by_contra hgt
    push Not at hgt
    have hcont : ContinuousWithinAt (fun t ↦ (ψ t).2) (Icc t₀ t_hit) t₀ :=
      (h.psi_sol.continuousOn_snd.continuousWithinAt ht₀_mem.1.1).mono
        (fun _ ht ↦ ht₀_mem.1.1.trans ht.1)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcont.eventually (lt_mem_nhds hgt))
    let s := min t_hit (t₀ + δ / 2)
    have hs_gt : t₀ < s := lt_min ht₀_lt (by linarith)
    have hs_dist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      linarith [min_le_right t_hit (t₀ + δ / 2)]
    have hgt' := hball ⟨hs_dist, hs_gt.le, min_le_left _ _⟩
    exact absurd hgt' (not_lt.mpr (ht₀_lt_yM s ⟨hs_gt, min_le_left _ _⟩).le)) ht₀_mem.2
  have hψ_inj := injOn_Icc_of_tendsto_zero h.locLip h.psi_sol h.psi_nonneg h.psi_tendsto
    ht₀_mem.1.1 fun t ht heq0 ↦ by
      linarith [congrArg Prod.fst heq0, hψ_xr_gt t ⟨ht₀_mem.1.1.trans ht.1, ht.2⟩, h.phi_init_pos]
  have hx₀_lt : (ψ t₀).1 < M := hthit_lt_M t₀ ⟨ht₀_mem.1.1, ht₀_lt⟩
  have hx₀_gt : (φ 0).1 < (ψ t₀).1 := hψ_xr_gt t₀ ht₀_mem.1
  have hφ_snd_mono := hex'.strictMonoOn_snd h.phi_sol h.phi_init_pos h.phi_tendsto
  have hφ_box : ∀ s ∈ Icc 0 t_M, (φ 0).1 ≤ (φ s).1 ∧ (φ s).1 ≤ M ∧ (φ s).2 ≤ y_M :=
    fun s hs ↦ by
      refine ⟨?_, hl.2.2.2.2.2.1 s hs.1, hφ_snd_mono.monotoneOn hs ⟨htM_pos.le, le_rfl⟩ hs.2⟩
      rcases hs.1.eq_or_lt with rfl | hs0
      · exact le_rfl
      · exact (hl.2.2.1 s ⟨hs0, hs.2.trans_lt htM_lt_r⟩).le
  have hφ_top : ∀ s ∈ Ico 0 t_M, (φ s).2 < y_M := fun s hs ↦
    hφ_snd_mono ⟨hs.1, hs.2.le⟩ ⟨htM_pos.le, le_rfl⟩ hs.2
  exact outerFrameFun_trapping_contradiction hx₀_gt hx₀_lt hthit_lt_yM ht₀_lt
    (h.psi_sol.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀_mem.1.1)))
    hψ_inj (Prod.ext rfl ht₀_snd) (Prod.ext hthit_fst rfl)
    (fun t ht ↦ ⟨hψ_xr_gt t ⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le⟩,
      hthit_lt_M t ⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, ht₀_lt_yM t ⟨ht.1, ht.2.le⟩⟩)
    (fun t ht ↦ hψ_xr_gt t ⟨ht₀_mem.1.1.trans ht.1, ht.2⟩)
    htM_pos (h.phi_sol.continuousOn.mono Icc_subset_Ici_self) rfl hφ_tM hφ_box hφ_top
    fun s hs t ht ↦ hdisj s ⟨hs.1, hs.2.trans htM_lt_r.le⟩ t ⟨ht₀_mem.1.1.trans ht.1, ht.2⟩

end RegionTHat

/-! ### 3. Concrete Intended-Domain Non-Vacuity Witness (`IsOneExcitable`, `T`, and `T̂`) -/

section ExcitableWitness

private lemma hasDerivAt_exp_neg_mul (k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-k * s)) (-k * Real.exp (-k * t)) t := by
  have hd := ((hasDerivAt_id t).const_mul (-k)).exp
  exact (show HasDerivAt (fun s : ℝ ↦ Real.exp (-k * s)) _ t from hd).congr_deriv (by simp; ring)

/-- Concrete intended-domain non-vacuity witness for `IsOneExcitable` (`IsExcitable 1`),
`StandingAssumptions`, `excitableRegionS` (strictly inside `TauCeti.jordanInside`), and
`excitableRegionTHat` with `f ≤ 0`, instantiating both Proposition 3.8 and Proposition 3.10 on
`ẋ = x - 2y`, `ẏ = 3x - 4y` with reference trajectory
`φ(t) = (3 exp(-t) - 2 exp(-2t), 3 exp(-t) - 3 exp(-2t))` (`φ(0) = (1, 0)`, `t_r = log 2`,
`M = 9/8`, `t_M = log(4/3)`). -/
theorem excitable_tolerance_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x - 2 * y
    let g : ℝ → ℝ → ℝ := fun x y ↦ 3 * x - 4 * y
    let φ : ℝ → ℝ × ℝ := fun t ↦
      (3 * Real.exp (-t) - 2 * Real.exp (-2 * t), 3 * Real.exp (-t) - 3 * Real.exp (-2 * t))
    ∃ ψ_S ψ_THat : ℝ → ℝ × ℝ,
      IsOneExcitable f g φ ∧
      excitableReturnTime φ = Real.log 2 ∧
      excitableMaxX φ = 9 / 8 ∧
      excitableMaxMaxTime φ = Real.log (4 / 3) ∧
      (φ 0).2 < (φ (excitableReturnTime φ)).2 ∧
      StandingAssumptions f g φ ψ_S ∧
      Complex.equivRealProdCLM.toHomeomorph.symm (ψ_S 0) ∈
        TauCeti.jordanInside (excitableBoundaryCurve φ) ∧
      ψ_S 0 ∈ excitableRegionS φ ∧
      ψ_S 0 ∈ excitableRegionT φ ∧
      ExhibitsTolerance φ ψ_S ∧
      StandingAssumptions f g φ ψ_THat ∧
      ψ_THat 0 = (17 / 16, 1) ∧
      ψ_THat 0 ∈ excitableRegionTHat f g φ ∧
      (∀ p ∈ excitableRegionTHat f g φ, f p.1 p.2 ≤ 0) ∧
      ExhibitsTolerance φ ψ_THat := by
  intro f g φ
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (1 : ℝ) else -2) else (if j = 0 then 3 else -4)
  have hfderiv : ∀ p : ℝ × ℝ, HasFDerivAt (planarField f g) (ODE.prodMatrixCLM A) p := fun p ↦ by
    rw [planarField_def]
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ f q.1 q.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ - (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (2 : ℝ))
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ g q.1 q.2)
        ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - (4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (3 : ℝ)).sub
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (4 : ℝ))
    refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun q ↦ Prod.ext ?_ ?_)
    · simp [A, ODE.prodMatrixCLM_apply]; ring
    · simp [A, ODE.prodMatrixCLM_apply]; ring
  have hplanar_eq : planarField f g = ODE.prodMatrixCLM A := by
    funext p
    ext <;> simp [planarField_apply, f, g, A, ODE.prodMatrixCLM_apply] <;> ring
  have hlocLip : LocallyLipschitzOn nonnegQuad (planarField f g) := by
    rw [hplanar_eq]
    exact (ODE.prodMatrixCLM A).lipschitzWith.locallyLipschitz.locallyLipschitzOn.mono
      (subset_univ _)
  have ha1 : IsStableRealNodeAtZero f g := by
    rw [isStableRealNodeAtZero_iff, hplanar_eq]
    have htr : A.trace < 0 := by simp [A, Matrix.trace_fin_two]
    have hdet : 0 < A.det := by simp [A, Matrix.det_fin_two]; norm_num
    have hdisc : 4 * A.det < A.trace ^ 2 := by
      simp [A, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num
    refine ⟨(ODE.isGloballyAsymptoticallyStableIn_prodMatrixCLM htr hdet).isLyapunovStable,
      A, (ODE.prodMatrixCLM A).hasFDerivAt, fun μ hμ ↦ ?_⟩
    have hnode := ODE.charpoly_finTwo_stableNode htr hdet hdisc
    dsimp only at hnode
    rcases (hnode.2.2.2 μ).mp hμ with rfl | rfl
    · exact ⟨Complex.ofReal_im _, by simpa using hnode.2.1⟩
    · exact ⟨Complex.ofReal_im _, by simpa using hnode.2.2.1⟩
  let sol : ℝ → ℝ → ℝ → ℝ × ℝ := fun x₀ y₀ t ↦
    ((3 * x₀ - 2 * y₀) * Real.exp (-t) + (2 * y₀ - 2 * x₀) * Real.exp (-2 * t),
      (3 * x₀ - 2 * y₀) * Real.exp (-t) + (3 * y₀ - 3 * x₀) * Real.exp (-2 * t))
  have hsol_zero : ∀ x₀ y₀ : ℝ, sol x₀ y₀ 0 = (x₀, y₀) := fun x₀ y₀ ↦ by
    ext <;> simp [sol] <;> ring
  have hsol_fwd : ∀ x₀ y₀ : ℝ, IsForwardSol f g (sol x₀ y₀) := fun x₀ y₀ ↦ by
    rw [isForwardSol_iff]
    intro t _
    have he1 := (hasDerivAt_exp_neg_mul 1 t).const_mul (3 * x₀ - 2 * y₀)
    have he2 := (hasDerivAt_exp_neg_mul 2 t).const_mul (2 * y₀ - 2 * x₀)
    have he3 := (hasDerivAt_exp_neg_mul 2 t).const_mul (3 * y₀ - 3 * x₀)
    have hd1 : HasDerivAt (fun s ↦ (sol x₀ y₀ s).1) (f (sol x₀ y₀ t).1 (sol x₀ y₀ t).2) t := by
      have hsum : HasDerivAt (fun s ↦ (sol x₀ y₀ s).1)
          ((3 * x₀ - 2 * y₀) * (-1 * Real.exp (-1 * t)) +
            (2 * y₀ - 2 * x₀) * (-2 * Real.exp (-2 * t))) t :=
        (he1.add he2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by dsimp [sol]; rw [neg_one_mul])
      exact hsum.congr_deriv (by
        dsimp [sol, f]
        have h1t : -1 * t = -t := neg_one_mul t
        rw [h1t]
        ring)
    have hd2 : HasDerivAt (fun s ↦ (sol x₀ y₀ s).2) (g (sol x₀ y₀ t).1 (sol x₀ y₀ t).2) t := by
      have hsum : HasDerivAt (fun s ↦ (sol x₀ y₀ s).2)
          ((3 * x₀ - 2 * y₀) * (-1 * Real.exp (-1 * t)) +
            (3 * y₀ - 3 * x₀) * (-2 * Real.exp (-2 * t))) t :=
        (he1.add he3).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by dsimp [sol]; rw [neg_one_mul])
      exact hsum.congr_deriv (by
        dsimp [sol, g]
        have h1t : -1 * t = -t := neg_one_mul t
        rw [h1t]
        ring)
    have hd_prod : HasDerivWithinAt (sol x₀ y₀)
        (f (sol x₀ y₀ t).1 (sol x₀ y₀ t).2, g (sol x₀ y₀ t).1 (sol x₀ y₀ t).2) (Ici 0) t :=
      hd1.hasDerivWithinAt.prodMk hd2.hasDerivWithinAt
    simpa [planarField_apply] using hd_prod
  have hsol_lim : ∀ x₀ y₀ : ℝ, Tendsto (sol x₀ y₀) atTop (𝓝 (0, 0)) := fun x₀ y₀ ↦ by
    have he1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have he2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      simpa only [Function.comp_def, id_eq, neg_mul] using h
    refine Tendsto.prodMk_nhds ?_ ?_
    · simpa using (he1.const_mul (3 * x₀ - 2 * y₀)).add (he2.const_mul (2 * y₀ - 2 * x₀))
    · simpa using (he1.const_mul (3 * x₀ - 2 * y₀)).add (he2.const_mul (3 * y₀ - 3 * x₀))
  have hexp2 : ∀ t : ℝ, Real.exp (-2 * t) = Real.exp (-t) ^ 2 := fun t ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsol_nn : ∀ x₀ y₀ : ℝ, 0 ≤ x₀ → 0 ≤ y₀ → 2 * y₀ ≤ 3 * x₀ →
      ∀ t ≥ 0, sol x₀ y₀ t ∈ nonnegQuad := fun x₀ y₀ hx₀ hy₀ hsec t ht ↦ by
    rw [mem_nonnegQuad_iff]
    let u := Real.exp (-t)
    have hu_pos : 0 < u := Real.exp_pos (-t)
    have hu_le1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp [sol]
    rw [hexp2]
    change 0 ≤ (3 * x₀ - 2 * y₀) * u + (2 * y₀ - 2 * x₀) * u ^ 2 ∧
      0 ≤ (3 * x₀ - 2 * y₀) * u + (3 * y₀ - 3 * x₀) * u ^ 2
    have h1 : (3 * x₀ - 2 * y₀) * u + (2 * y₀ - 2 * x₀) * u ^ 2 =
        u * ((1 - u) * (3 * x₀ - 2 * y₀) + u * x₀) := by ring
    have h2 : (3 * x₀ - 2 * y₀) * u + (3 * y₀ - 3 * x₀) * u ^ 2 =
        u * ((1 - u) * (3 * x₀ - 2 * y₀) + u * y₀) := by ring
    rw [h1, h2]
    exact ⟨mul_nonneg hu_pos.le (by nlinarith), mul_nonneg hu_pos.le (by nlinarith)⟩
  have hφ_eq_sol : φ = sol 1 0 := by
    funext t; ext <;> dsimp [φ, sol] <;> ring
  have hφ_fwd : IsForwardSol f g φ := hφ_eq_sol ▸ hsol_fwd 1 0
  have hφ_nn : ∀ t ≥ 0, φ t ∈ nonnegQuad := hφ_eq_sol ▸ hsol_nn 1 0 zero_le_one le_rfl (by norm_num)
  have hφ_lim : Tendsto φ atTop (𝓝 (0, 0)) := hφ_eq_sol ▸ hsol_lim 1 0
  have hφ0 : φ 0 = (1, 0) := by ext <;> simp [φ]; norm_num
  have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hexp_neg_log : ∀ {r : ℝ}, 0 < r → Real.exp (-Real.log r) = r⁻¹ := fun {r} hr ↦ by
    rw [Real.exp_neg, Real.exp_log hr]
  have hex : IsOneExcitable f g φ := by
    rw [isOneExcitable_iff, isExcitable_iff]
    refine ⟨![0, Real.log (4 / 3)], ?_⟩
    rw [isExcitableAt_iff]
    refine ⟨Nat.one_pos, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · simpa using hlog43_pos
      · exact absurd hij (not_lt.mpr (Nat.zero_le _))
      · exact absurd hij (lt_irrefl _)
    · intro i hi
      fin_cases i
      · exact absurd rfl hi
      · change (φ 0).1 < (φ (Real.log (4 / 3))).1
        rw [hφ0]
        dsimp [φ]
        rw [hexp2, hexp_neg_log (by norm_num : (0 : ℝ) < 4 / 3)]
        norm_num
    · intro t ht
      dsimp [φ, g]
      rw [hexp2]
      let u := Real.exp (-t)
      have hu_pos : 0 < u := Real.exp_pos (-t)
      have ht_le : t ≤ Real.log (4 / 3) := ht.2
      have hu_ge : 3 / 4 ≤ u := by
        have := Real.exp_le_exp.mpr (neg_le_neg ht_le)
        rwa [hexp_neg_log (by norm_num : (0 : ℝ) < 4 / 3), inv_div] at this
      change 0 < 3 * (3 * u - 2 * u ^ 2) - 4 * (3 * u - 3 * u ^ 2)
      nlinarith
    · intro t ht
      dsimp [φ, f]
      rw [hexp2]
      let u := Real.exp (-t)
      have hu_pos : 0 < u := Real.exp_pos (-t)
      have ht_lt : t < Real.log (4 / 3) := ht.2
      have hu_gt : 3 / 4 < u := by
        have := Real.exp_lt_exp.mpr (neg_lt_neg ht_lt)
        rwa [hexp_neg_log (by norm_num : (0 : ℝ) < 4 / 3), inv_div] at this
      change 0 < (3 * u - 2 * u ^ 2) - 2 * (3 * u - 3 * u ^ 2)
      nlinarith
    · intro i hi; fin_cases i; exact absurd rfl hi
    · intro i; exact Fin.elim0 i
    · intro t ht
      dsimp [φ, f]
      rw [hexp2]
      let u := Real.exp (-t)
      have hu_pos : 0 < u := Real.exp_pos (-t)
      have ht_gt : Real.log (4 / 3) < t := ht
      have hu_lt : u < 3 / 4 := by
        have := Real.exp_lt_exp.mpr (neg_lt_neg ht_gt)
        rwa [hexp_neg_log (by norm_num : (0 : ℝ) < 4 / 3), inv_div] at this
      change (3 * u - 2 * u ^ 2) - 2 * (3 * u - 3 * u ^ 2) < 0
      nlinarith
  have hex1 : IsExcitable 1 f g φ := isOneExcitable_iff.mp hex
  have hl := hex1.landmarks hφ_fwd (by rw [hφ0]; norm_num) hφ_lim
  have htr_eq : excitableReturnTime φ = Real.log 2 := by
    have htr_pos : 0 < excitableReturnTime φ := hl.1
    have htr_fst : (φ (excitableReturnTime φ)).1 = 1 := hl.2.1.trans (by rw [hφ0])
    dsimp [φ] at htr_fst
    rw [hexp2] at htr_fst
    let u := Real.exp (-excitableReturnTime φ)
    have hu_lt1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hquad : (u - 1) * (2 * u - 1) = 0 := by linear_combination -htr_fst
    have hu_eq : u = 1 / 2 := by
      rcases mul_eq_zero.mp hquad with h1 | h2
      · linarith
      · linarith
    have hlog := congrArg Real.log hu_eq
    dsimp [u] at hlog
    rw [Real.log_exp, one_div, Real.log_inv] at hlog
    linarith
  have hM_le : ∀ t : ℝ, (φ t).1 ≤ 9 / 8 := fun t ↦ by
    dsimp [φ]; rw [hexp2]
    have hsq : 0 ≤ (4 * Real.exp (-t) - 3) ^ 2 := sq_nonneg _
    linarith
  have htM_val : (φ (Real.log (4 / 3))).1 = 9 / 8 := by
    dsimp [φ]; rw [hexp2, hexp_neg_log (by norm_num : (0 : ℝ) < 4 / 3)]; norm_num
  have hM_eq : excitableMaxX φ = 9 / 8 := by
    refine le_antisymm ?_ ?_
    · exact le_of_eq_of_le hl.2.2.2.2.2.2.2.2.2.2.1.symm (hM_le _)
    · exact htM_val ▸ hl.2.2.2.2.2.1 (Real.log (4 / 3)) hlog43_pos.le
  have htM_eq : excitableMaxMaxTime φ = Real.log (4 / 3) := by
    have htM_fst : (φ (excitableMaxMaxTime φ)).1 = 9 / 8 := hl.2.2.2.2.2.2.2.2.2.2.1.trans hM_eq
    dsimp [φ] at htM_fst
    rw [hexp2] at htM_fst
    have hsq : (4 * Real.exp (-excitableMaxMaxTime φ) - 3) ^ 2 = 0 := by
      linear_combination -8 * htM_fst
    have hu_eq : Real.exp (-excitableMaxMaxTime φ) = 3 / 4 := by
      linarith [sq_eq_zero_iff.mp hsq]
    have hlog := congrArg Real.log hu_eq
    rw [Real.log_exp, show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
    linarith
  have hy_ret_val : (φ (excitableReturnTime φ)).2 = 3 / 4 := by
    rw [htr_eq]; dsimp [φ]; rw [hexp2, hexp_neg_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hy_ret : (φ 0).2 < (φ (excitableReturnTime φ)).2 := by
    rw [hφ0, hy_ret_val]; norm_num
  have hyM_val : (φ (excitableMaxMaxTime φ)).2 = 9 / 16 := by
    rw [htM_eq]; dsimp [φ]; rw [hexp2, hexp_neg_log (by norm_num : (0 : ℝ) < 4 / 3)]; norm_num
  -- Construct p_S strictly inside TauCeti.jordanInside (excitableBoundaryCurve φ)
  let e := Complex.equivRealProdCLM.toHomeomorph
  have hC := hex1.isJordanCurve_boundaryCurve hlocLip hφ_fwd hφ_nn (by rw [hφ0]; norm_num)
    hφ_lim hy_ret
  have hK_comp : IsCompact (e.symm '' (φ '' Icc 0 (excitableReturnTime φ))) :=
    (isCompact_Icc.image_of_continuousOn
      (hφ_fwd.continuousOn.mono Icc_subset_Ici_self)).image e.symm.continuous
  have hout_left := halfplane_lt_re_subset_jordanOutside hC
    (hex1.boundaryCurve_re_ge hφ_fwd (by rw [hφ0]; norm_num) hφ_lim)
  have hy_mid : (3 / 8 : ℝ) ∈ Ioo (φ 0).2 (φ (excitableReturnTime φ)).2 := by
    rw [hφ0, hy_ret_val]; constructor <;> norm_num
  have hnot_arc : e.symm ((φ 0).1, (3 / 8 : ℝ)) ∉
      e.symm '' (φ '' Icc 0 (excitableReturnTime φ)) :=
    hex1.not_mem_arc_of_fst_eq hφ_fwd (by rw [hφ0]; norm_num) hφ_lim
      (p := ((φ 0).1, (3 / 8 : ℝ))) rfl hy_mid
  have hC_rw : excitableBoundaryCurve φ =
      e.symm '' (φ '' Icc 0 (excitableReturnTime φ)) ∪
        e.symm '' ({(φ 0).1} ×ˢ Icc (φ 0).2 (φ (excitableReturnTime φ)).2) :=
    excitableBoundaryCurve_eq_union φ
  obtain ⟨r_S, hr_S, hball_S⟩ := exists_ball_right_subset_jordanInside_of_vertical
    (x₀ := (φ 0).1) hK_comp (hC_rw ▸ hC) (hC_rw ▸ hout_left) hy_mid hnot_arc
  let δ_S : ℝ := min (r_S / 2) (1 / 16)
  have hδ_S_pos : 0 < δ_S := lt_min (half_pos hr_S) (by norm_num)
  have hδ_S_le : δ_S ≤ 1 / 16 := min_le_right _ _
  let p_S : ℝ × ℝ := (1 + δ_S, 3 / 8)
  have hz_S_in : e.symm p_S ∈ TauCeti.jordanInside (excitableBoundaryCurve φ) := by
    have hmem : e.symm p_S ∈ {z ∈ ball (e.symm ((φ 0).1, 3 / 8)) r_S | (φ 0).1 < z.re} := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball]
        have hdiff : e.symm p_S - e.symm ((φ 0).1, 3 / 8) = ((δ_S : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [e, p_S, hφ0]
        rw [dist_eq_norm, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_S_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_S)
      · change (φ 0).1 < p_S.1
        rw [hφ0]; dsimp [p_S]; linarith
    exact hC_rw.symm ▸ hball_S hmem
  let ψ_S : ℝ → ℝ × ℝ := sol p_S.1 p_S.2
  have hψS_0 : ψ_S 0 = p_S := hsol_zero p_S.1 p_S.2
  have hst_S : StandingAssumptions f g φ ψ_S :=
    { locLip := hlocLip
      a1 := ha1
      phi_sol := hφ_fwd
      psi_sol := hsol_fwd p_S.1 p_S.2
      phi_init_pos := by rw [hφ0]; norm_num
      psi_init_pos := by rw [hψS_0]; dsimp [p_S]; linarith
      phi_nonneg := hφ_nn
      psi_nonneg := hsol_nn p_S.1 p_S.2 (by dsimp [p_S]; linarith) (by dsimp [p_S]; norm_num)
        (by dsimp [p_S]; linarith)
      phi_tendsto := hφ_lim
      psi_tendsto := hsol_lim p_S.1 p_S.2
      a3 := by rw [hφ0, hψS_0]; dsimp [p_S]; linarith }
  have hψS_mem_S : ψ_S 0 ∈ excitableRegionS φ :=
    mem_excitableRegionS_iff.mpr (Or.inr ⟨hy_ret, hψS_0 ▸ hz_S_in⟩)
  have hψS_mem_T : ψ_S 0 ∈ excitableRegionT φ :=
    mem_excitableRegionT_iff.mpr (Or.inr hψS_mem_S)
  have htol_S : ExhibitsTolerance φ ψ_S :=
    (exhibitsTolerance_of_mem_excitableRegionT hex1 hst_S hψS_mem_T).2
  -- Construct ψ_THat starting at (17/16, 1) ∈ excitableRegionTHat f g φ
  let ψ_THat : ℝ → ℝ × ℝ := sol (17 / 16) 1
  have hψT_0 : ψ_THat 0 = (17 / 16, 1) := hsol_zero (17 / 16) 1
  have hψT_nn : ∀ t ≥ 0, ψ_THat t ∈ nonnegQuad :=
    hsol_nn (17 / 16) 1 (by norm_num) (by norm_num) (by norm_num)
  have hst_THat : StandingAssumptions f g φ ψ_THat :=
    { locLip := hlocLip
      a1 := ha1
      phi_sol := hφ_fwd
      psi_sol := hsol_fwd (17 / 16) 1
      phi_init_pos := by rw [hφ0]; norm_num
      psi_init_pos := by rw [hψT_0]; norm_num
      phi_nonneg := hφ_nn
      psi_nonneg := hψT_nn
      phi_tendsto := hφ_lim
      psi_tendsto := hsol_lim (17 / 16) 1
      a3 := by rw [hφ0, hψT_0]; norm_num }
  have hφ_snd_lt1 : ∀ t ≥ 0, (φ t).2 < 1 := fun t ht ↦ by
    dsimp [φ]; rw [hexp2]
    let u := Real.exp (-t)
    have hu_le1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hu_pos : 0 < u := Real.exp_pos (-t)
    have : 3 * u - 3 * u ^ 2 ≤ 3 / 4 := by
      have hsq : 0 ≤ (2 * u - 1) ^ 2 := sq_nonneg _
      linarith
    linarith
  have hC_im_le : ∀ z ∈ excitableBoundaryCurve φ, z.im ≤ 3 / 4 := by
    rintro z hz
    rw [mem_excitableBoundaryCurve_iff] at hz
    rcases hz with ⟨p, hp, rfl⟩
    change p.2 ≤ 3 / 4
    rcases hp with ⟨t, ht, rfl⟩ | ⟨_, hp2⟩
    · dsimp [φ]; rw [hexp2]
      have hsq : 0 ≤ (2 * Real.exp (-t) - 1) ^ 2 := sq_nonneg _
      linarith
    · rw [hy_ret_val] at hp2; exact hp2.2
  have hout_top : {z : ℂ | (3 / 4 : ℝ) < z.im} ⊆
      TauCeti.jordanOutside (excitableBoundaryCurve φ) := by
    have hconv : Convex ℝ {z : ℂ | (3 / 4 : ℝ) < z.im} :=
      (convex_Ioi (3 / 4 : ℝ)).linear_preimage Complex.imCLM.toLinearMap
    have hdisj' : Disjoint {z : ℂ | (3 / 4 : ℝ) < z.im} (excitableBoundaryCurve φ) :=
      disjoint_left.mpr fun z hz hzC ↦ not_le_of_gt hz (hC_im_le z hzC)
    rcases hC.subset_jordanInside_or_jordanOutside hconv.isPreconnected hdisj' with hin | hout
    · exfalso
      obtain ⟨R, hR⟩ := hC.isBounded_jordanInside.subset_closedBall (0 : ℂ)
      let w : ℂ := ((max 1 (R + 1) : ℝ) : ℂ) * Complex.I
      have hw_im : w.im = max 1 (R + 1) := by simp [w]
      have hw_mem : w ∈ {z : ℂ | (3 / 4 : ℝ) < z.im} := by
        change (3 / 4 : ℝ) < w.im
        rw [hw_im]
        linarith [le_max_left (1 : ℝ) (R + 1)]
      have hw_ball := mem_closedBall_zero_iff.mp (hR (hin hw_mem))
      have hpos : 0 < max (1 : ℝ) (R + 1) := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hnorm : R + 1 ≤ ‖w‖ := by
        calc R + 1 ≤ max (1 : ℝ) (R + 1) := le_max_right _ _
          _ = |max (1 : ℝ) (R + 1)| := (abs_of_pos hpos).symm
          _ = ‖w‖ := by simp [w]
      linarith
    · exact hout
  have hψT_not_T : ((17 / 16 : ℝ), (1 : ℝ)) ∉ excitableRegionT φ := by
    rw [mem_excitableRegionT_iff]
    rintro (hG | hS)
    · rw [mem_excitableGraphSegment_iff] at hG
      obtain ⟨t, ht, hteq⟩ := hG
      linarith [congrArg Prod.snd hteq, hφ_snd_lt1 t ht.1.le]
    · rw [mem_excitableRegionS_iff] at hS
      rcases hS with hL | ⟨_, hz_in⟩
      · rw [mem_excitableLeftSegment_iff, hφ0] at hL
        norm_num at hL
      · have hz_out : e.symm ((17 / 16 : ℝ), (1 : ℝ)) ∈
            TauCeti.jordanOutside (excitableBoundaryCurve φ) :=
          hout_top (show (3 / 4 : ℝ) < (e.symm ((17 / 16 : ℝ), (1 : ℝ))).im by
            change (3 / 4 : ℝ) < 1; norm_num)
        exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) hz_in hz_out
  have hψT_mem_THat : ψ_THat 0 ∈ excitableRegionTHat f g φ := by
    rw [hψT_0, mem_excitableRegionTHat_iff, hφ0, hM_eq, hyM_val]
    refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, hψT_not_T, ?_⟩
    rw [mem_basinPosRight_iff]
    exact ⟨mem_basinPos_iff.mpr ⟨ψ_THat, hψT_0, hsol_fwd (17 / 16) 1, hψT_nn,
      hsol_lim (17 / 16) 1⟩, by norm_num, by norm_num⟩
  have hf_THat : ∀ p ∈ excitableRegionTHat f g φ, f p.1 p.2 ≤ 0 := by
    intro p hp
    rw [mem_excitableRegionTHat_iff, hM_eq, hyM_val] at hp
    dsimp [f]
    linarith [hp.1.2, hp.2.1]
  have htol_THat : ExhibitsTolerance φ ψ_THat :=
    exhibitsTolerance_of_mem_excitableRegionTHat hex1 hst_THat hψT_mem_THat hf_THat
  exact ⟨ψ_S, ψ_THat, hex, htr_eq, hM_eq, htM_eq, hy_ret, hst_S, hψS_0 ▸ hz_S_in, hψS_mem_S,
    hψS_mem_T, htol_S, hst_THat, hψT_0, hψT_mem_THat, hf_THat, htol_THat⟩

end ExcitableWitness

end Papers.arxiv_0804_0248
