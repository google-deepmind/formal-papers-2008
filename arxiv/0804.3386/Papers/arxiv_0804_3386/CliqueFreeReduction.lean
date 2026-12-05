module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. V. Petrov, A. M. Vershik, "Uncountable
   Graphs and Invariant Measures on the Set of Universal Countable Graphs", arXiv:0804.3386v3,
   https://arxiv.org/abs/0804.3386. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0804_3386.ContinuousGraphs
public import Papers.arxiv_0804_3386.Defs
public import Papers.arxiv_0804_3386.DoubleRandomization

import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Infinite
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Reduction to Vertex Randomization for `K_s`-Free Universal Graphs (§4.2.2)

Formalization of Section 4.2.2 (Theorem 10) of F. V. Petrov and A. M. Vershik, *Uncountable Graphs
and Invariant Measures on the Set of Universal Countable Graphs* (`arXiv:0804.3386v3`, `30.06.09`):
for every `s ≥ 3`, every permutation-ergodic probability measure on `SimpleGraph ℕ` concentrated on
countably `s`-clique-free universal graphs arises by vertex randomization from an `s`-clique-free
universal measurable graph `M` on `([0, 1], volume)` (no edge randomization is needed).

## Main declarations

- `theorem10_cliqueFree_vertexRandomization_only`

## Source correspondence

- `main.tex:997-1010` (Theorem 10, `K_s`-free `s ≥ 3` reduction to vertex randomization):
  `theorem10_cliqueFree_vertexRandomization_only`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_0804_3386

open TauCeti.DenseGraphLimits DenseGraphLimits

section CliqueFreeReduction

private lemma isPure_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U V : Graphon Ω μ} (hV : V.IsPure)
    (hae : ∀ᵐ p ∂(μ.prod μ), U p.1 p.2 = V p.1 p.2) : U.IsPure := by
  rw [Graphon.isPure_iff] at hV ⊢
  obtain ⟨N₀, hN₀m, hN₀0, hV_pure⟩ := hV
  let N₁ : Set Ω := toMeasurable μ {x : Ω | ¬ ∀ᵐ z ∂μ, U x z = V x z}
  refine ⟨N₀ ∪ N₁, hN₀m.union (measurableSet_toMeasurable _ _),
    measure_union_null hN₀0 ?_,
    fun x hx y hy hxy ↦ hV_pure x (fun h ↦ hx (Or.inl h)) y (fun h ↦ hy (Or.inl h)) ?_⟩
  · rw [measure_toMeasurable]; exact ae_iff.1 (Measure.ae_ae_of_ae_prod hae)
  · have hax : ∀ᵐ z ∂μ, U x z = V x z :=
      by_contra fun hc ↦ hx (Or.inr (subset_toMeasurable _ _ hc))
    have hay : ∀ᵐ z ∂μ, U y z = V y z :=
      by_contra fun hc ↦ hy (Or.inr (subset_toMeasurable _ _ hc))
    filter_upwards [hax, hay, hxy] with z h1z h2z h3z; exact h1z.symm.trans (h3z.trans h2z)

private lemma uniformMeasure_Ioo_eq_one {a b : ℝ} (hab : a < b) :
    TauCeti.Probability.uniformMeasure a b (Set.Ioo a b) = 1 := by
  rw [TauCeti.Probability.uniformMeasure_apply,
    Set.inter_eq_left.2 Set.Ioo_subset_Ioc_self, Real.volume_Ioo]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne' ENNReal.ofReal_ne_top

private lemma ae_uniform_Ioo :
    ∀ᵐ u ∂(Measure.infinitePi fun _ : Sym2 ℕ ↦ TauCeti.Probability.uniformMeasure 0 1),
      ∀ e : Sym2 ℕ, u e ∈ Set.Ioo 0 1 := by
  let γ₀ := TauCeti.Probability.uniformMeasure 0 1
  let _ : IsProbabilityMeasure γ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  refine ae_all_iff.2 fun e ↦ ?_
  have hmp : MeasurePreserving (fun u : Sym2 ℕ → ℝ ↦ u e)
      (Measure.infinitePi fun _ : Sym2 ℕ ↦ γ₀) γ₀ :=
    ⟨measurable_pi_apply e, Measure.infinitePi_map_eval (fun _ : Sym2 ℕ ↦ γ₀) e⟩
  exact hmp.quasiMeasurePreserving.ae (ae_iff.2 (by
    rw [show {a : ℝ | ¬ a ∈ Set.Ioo 0 1} = (Set.Ioo 0 1)ᶜ from rfl,
      measure_compl measurableSet_Ioo (measure_ne_top _ _), measure_univ,
      uniformMeasure_Ioo_eq_one zero_lt_one, tsub_self]))

private lemma exists_almostClique_of_hasCliqueFreeExtensionProperty
    {G : SimpleGraph ℕ} {s : ℕ} (hs : 3 ≤ s) (hcf : G.HasCliqueFreeExtensionProperty s)
    (h01 : ¬ G.Adj 0 1) :
    ∀ k ≤ s - 2, ∃ A : Finset ℕ, 0 ∈ A ∧ 1 ∈ A ∧ A.card = k + 2 ∧
      ∀ u ∈ A, ∀ v ∈ A, u ≠ v → s(u, v) ≠ s(0, 1) → G.Adj u v := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨{0, 1}, by simp, by simp, Finset.card_pair (by decide : (0 : ℕ) ≠ 1),
      fun u hu v hv huv hne ↦ ?_⟩
    exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [huv rfl, hne rfl, hne Sym2.eq_swap, huv rfl]
  | succ k ih =>
    obtain ⟨A, h0A, h1A, hcard, hadj⟩ := ih (Nat.le_of_succ_le hk)
    have hAcf : (G.induce A).CliqueFree (s - 1) := by
      intro t ht
      have hteq : t = Finset.univ := Finset.eq_univ_of_card t (le_antisymm (Finset.card_le_univ t)
        (ht.card_eq.symm ▸ by simp [hcard]; omega))
      have h0t : (⟨0, h0A⟩ : ↥A) ∈ (t : Set ↥A) := by rw [hteq]; simp
      have h1t : (⟨1, h1A⟩ : ↥A) ∈ (t : Set ↥A) := by rw [hteq]; simp
      exact h01 (ht.1 h0t h1t (by simp [Subtype.ext_iff]))
    obtain ⟨z, hzA, -, hz_adj, -⟩ :=
      (SimpleGraph.hasCliqueFreeExtensionProperty_iff_not_mem_union.1 hcf) A ∅
        (Finset.disjoint_empty_right A) hAcf
    refine ⟨insert z A, Finset.mem_insert_of_mem h0A, Finset.mem_insert_of_mem h1A,
      by rw [Finset.card_insert_of_notMem hzA, hcard], fun u hu v hv huv hne ↦ ?_⟩
    simp only [Finset.mem_insert] at hu hv
    rcases hu with rfl | huA <;> rcases hv with rfl | hvA
    exacts [(huv rfl).elim, hz_adj v hvA, (hz_adj u huA).symm, hadj u huA v hvA huv hne]

private lemma graphon_isDeterministic_of_cliqueFree {s : ℕ} (hs : 3 ≤ s)
    (W : Graphon I (volume : Measure I))
    (hsource : ∀ᵐ p ∂doubleRandomizationSource (volume : Measure I),
      (doubleRandomizationGraph W p.1 p.2).IsCountablyUniversalCliqueFree s) :
    W.IsDeterministic := by
  classical
  let μX : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  let γ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μU : Measure (Sym2 ℕ → ℝ) := Measure.infinitePi fun _ : Sym2 ℕ ↦ γ₀
  let _ : IsProbabilityMeasure γ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let S0 : Set (Sym2 ℕ) := {s(0, 1)}; let S1 : Set (Sym2 ℕ) := S0ᶜ
  let μU₁ : Measure (↥S1 → ℝ) := Measure.infinitePi fun _ : ↥S1 ↦ γ₀
  let combine (u₀ : ℝ) (u₁ : ↥S1 → ℝ) : Sym2 ℕ → ℝ :=
    fun e ↦ if he : e = s(0, 1) then u₀ else u₁ ⟨e, by simpa [S1, S0] using he⟩
  let eSplit : (Sym2 ℕ → ℝ) ≃ᵐ (ℝ × (↥S1 → ℝ)) :=
    { toFun := fun u ↦ (u s(0, 1), S1.domRestrict u)
      invFun := fun p ↦ combine p.1 p.2
      left_inv := fun u ↦ funext fun e ↦ by by_cases he : e = s(0, 1) <;> simp [combine, he]
      right_inv := fun p ↦ Prod.ext (by simp [combine]) (funext fun ⟨e, he⟩ ↦ by
        have hne : e ≠ s(0, 1) := by simpa [S1, S0] using he
        simp only [Set.domRestrict_apply, combine, dite_eq_right hne])
      measurable_toFun := (measurable_pi_apply s(0, 1)).prodMk (Set.measurable_restrict S1)
      measurable_invFun := measurable_pi_iff.2 fun e ↦ by
        change Measurable fun p : ℝ × (↥S1 → ℝ) ↦ combine p.1 p.2 e
        by_cases he : e = s(0, 1)
        · subst he; simpa [combine] using measurable_fst
        · have : (fun p : ℝ × (↥S1 → ℝ) ↦ combine p.1 p.2 e) =
              fun p ↦ p.2 ⟨e, by simpa [S1, S0] using he⟩ := by
            ext p; simp only [combine, he, ↓reduceDIte]
          rw [this]; exact (measurable_pi_apply _).comp measurable_snd }
  have hmp_split : MeasurePreserving eSplit μU (γ₀.prod μU₁) := by
    let _ : Unique ↥S0 := ⟨⟨⟨s(0, 1), rfl⟩⟩, fun a ↦ Subtype.ext a.2⟩
    have hmp0 : MeasurePreserving (MeasurableEquiv.piUnique fun _ : ↥S0 ↦ ℝ)
        (Measure.infinitePi fun _ : ↥S0 ↦ γ₀) γ₀ := by
      rw [Measure.infinitePi_eq_pi]; exact MeasureTheory.measurePreserving_piUnique _
    have hmp_dom : MeasurePreserving (fun u ↦ (S0.domRestrict u, S1.domRestrict u)) μU
        ((Measure.infinitePi fun _ : ↥S0 ↦ γ₀).prod μU₁) :=
      ⟨(Set.measurable_restrict S0).prodMk (Set.measurable_restrict S1),
        TauCeti.Probability.infinitePi_map_pair_domRestrict (fun _ : Sym2 ℕ ↦ γ₀)
          disjoint_compl_right⟩
    exact (hmp0.prod (MeasurePreserving.id μU₁)).comp hmp_dom
  have hmp_comb : MeasurePreserving (fun p : ((ℕ → I) × (↥S1 → ℝ)) × ℝ ↦
      (p.1.1, combine p.2 p.1.2)) ((μX.prod μU₁).prod γ₀) (doubleRandomizationSource volume) := by
    rw [doubleRandomizationSource_def]
    exact ((MeasurePreserving.id μX).prod
      (hmp_split.symm.comp Measure.measurePreserving_swap)).comp
      (measurePreserving_prodAssoc μX μU₁ γ₀)
  by_contra hndet
  let BadPairs : Set (I × I) := {p | 0 < W p.1 p.2 ∧ W p.1 p.2 < 1}
  have hBadm : MeasurableSet BadPairs := (measurableSet_lt measurable_const W.measurable).inter
    (measurableSet_lt W.measurable measurable_const)
  have hBad_pos : 0 < ((volume : Measure I).prod volume) BadPairs := by
    by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0; apply hndet
    rw [Graphon.isDeterministic_iff, ae_iff]
    rw [show {p : I × I | ¬ (W p.1 p.2 = 0 ∨ W p.1 p.2 = 1)} = BadPairs by
      ext p; simp only [BadPairs, Set.mem_ofPred_eq, not_or]
      exact ⟨fun ⟨h0p, h1p⟩ ↦ ⟨lt_of_le_of_ne (W.nonneg _ _) (Ne.symm h0p),
        lt_of_le_of_ne (W.le_one _ _) h1p⟩, fun ⟨h0p, h1p⟩ ↦ ⟨h0p.ne', h1p.ne⟩⟩]
    exact h0
  have hpre_pos :
      0 < (μX.prod μU₁) {q : (ℕ → I) × (↥S1 → ℝ) | (q.1 0, q.1 1) ∈ BadPairs} := by
    rw [show {q : (ℕ → I) × (↥S1 → ℝ) | (q.1 0, q.1 1) ∈ BadPairs} =
        ((fun x : ℕ → I ↦ (x 0, x 1)) ⁻¹' BadPairs) ×ˢ Set.univ by ext ⟨x, u⟩; simp,
      Measure.prod_prod, measure_univ, mul_one,
      ← Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hBadm,
      show μX.map (fun x : ℕ → I ↦ (x 0, x 1)) = (volume : Measure I).prod volume from by
        simpa using Measure.infinitePi_map_eval_prod (by decide : (0 : ℕ) ≠ 1)]
    exact hBad_pos
  have hae_fib : ∀ᵐ q ∂(μX.prod μU₁), ∀ᵐ u₀ ∂γ₀,
      (doubleRandomizationGraph W q.1 (combine u₀ q.2)).IsCountablyUniversalCliqueFree s :=
    Measure.ae_ae_of_ae_prod (hmp_comb.quasiMeasurePreserving.ae hsource)
  have hinter_pos : 0 < (μX.prod μU₁) ({q | (q.1 0, q.1 1) ∈ BadPairs} ∩ {q | ∀ᵐ u₀ ∂γ₀,
      (doubleRandomizationGraph W q.1 (combine u₀ q.2)).IsCountablyUniversalCliqueFree s}) := by
    rwa [MeasureTheory.measure_inter_conull (ae_iff.1 hae_fib)]
  obtain ⟨⟨x, u₁⟩, hxBad, hxae⟩ := nonempty_of_measure_ne_zero hinter_pos.ne'
  have hIoo_pos (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : 0 < γ₀ (Set.Ioo a b) := by
    rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_eq_left.2
      (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc ha hb)), Real.volume_Ioo]
    simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul, ENNReal.ofReal_pos]
    exact sub_pos.2 hab
  have hpos1 : 0 < γ₀ (Set.Ioo 0 (W (x 0) (x 1)) ∩ {u₀ |
      (doubleRandomizationGraph W x (combine u₀ u₁)).IsCountablyUniversalCliqueFree s}) := by
    rw [MeasureTheory.measure_inter_conull (ae_iff.1 hxae)]
    exact hIoo_pos 0 (W (x 0) (x 1)) le_rfl hxBad.1 (W.le_one _ _)
  obtain ⟨u₁', hu₁'_mem, hu₁'_univ⟩ := nonempty_of_measure_ne_zero hpos1.ne'
  have hpos0 : 0 < γ₀ (Set.Ioo (W (x 0) (x 1)) 1 ∩ {u₀ |
      (doubleRandomizationGraph W x (combine u₀ u₁)).IsCountablyUniversalCliqueFree s}) := by
    rw [MeasureTheory.measure_inter_conull (ae_iff.1 hxae)]
    exact hIoo_pos (W (x 0) (x 1)) 1 (W.nonneg _ _) hxBad.2 le_rfl
  obtain ⟨u₀', hu₀'_mem, hu₀'_univ⟩ := nonempty_of_measure_ne_zero hpos0.ne'
  let G₁ := doubleRandomizationGraph W x (combine u₁' u₁)
  let G₀ := doubleRandomizationGraph W x (combine u₀' u₁)
  have hG₁_cf : G₁.CliqueFree s := (SimpleGraph.isCountablyUniversalCliqueFree_iff.1 hu₁'_univ).1
  have hG₀_ext : G₀.HasCliqueFreeExtensionProperty s :=
    (SimpleGraph.isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty hs
      (SimpleGraph.isCountablyUniversalCliqueFree_iff.1 hu₀'_univ).1).1 hu₀'_univ
  have h01_G₁ : G₁.Adj 0 1 :=
    (doubleRandomizationGraph_adj W x _ 0 1).2 ⟨by decide, by simpa [combine] using hu₁'_mem.2⟩
  have hn01_G₀ : ¬ G₀.Adj 0 1 := fun h ↦ lt_asymm hu₀'_mem.1
    (by simpa [combine] using ((doubleRandomizationGraph_adj W x _ 0 1).1 h).2)
  have hagree : ∀ a b : ℕ, s(a, b) ≠ s(0, 1) → (G₀.Adj a b ↔ G₁.Adj a b) := fun a b hne ↦ by
    simp only [G₀, G₁, doubleRandomizationGraph_adj, combine]
    split_ifs with h
    · exact absurd h hne
    · rfl
  obtain ⟨A, -, -, hcardA, hA_adj⟩ :=
    exists_almostClique_of_hasCliqueFreeExtensionProperty hs hG₀_ext hn01_G₀ (s - 2) le_rfl
  refine hG₁_cf A ⟨fun u hu v hv huv ↦ ?_, by omega⟩
  by_cases h01 : s(u, v) = s(0, 1)
  · rw [Sym2.eq_iff] at h01; rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h01_G₁, h01_G₁.symm]
  · exact (hagree u v h01).1 (hA_adj u hu v hv huv h01)

private lemma twinSet_measure_zero_of_cliqueFree {s : ℕ} (hs : 3 ≤ s)
    (W : Graphon I (volume : Measure I)) (hW_det : W.IsDeterministic)
    (hsource : ∀ᵐ p ∂doubleRandomizationSource (volume : Measure I),
      (doubleRandomizationGraph W p.1 p.2).IsCountablyUniversalCliqueFree s) :
    ((volume : Measure I).prod volume) {p : I × I | ∀ᵐ z ∂volume, W p.1 z = W p.2 z} = 0 := by
  classical
  let μX : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  let twinSet : Set (I × I) := {p : I × I | ∀ᵐ z ∂volume, W p.1 z = W p.2 z}
  have hdiff_m : Measurable (fun q : (I × I) × I ↦ |W q.1.1 q.2 - W q.1.2 q.2|) :=
    continuous_abs.measurable.comp
      ((W.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
        (W.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have htwin_eq : twinSet = {p : I × I | ∫ z : I, |W p.1 z - W p.2 z| ∂volume = 0} := by
    ext p; simp only [twinSet, Set.mem_ofPred_eq]
    have hint : Integrable (fun z : I ↦ |W p.1 z - W p.2 z|) (volume : Measure I) :=
      (integrable_const (1 : ℝ)).mono'
        (hdiff_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_sub_le_iff]
          exact ⟨by linarith [W.le_one p.1 z, W.nonneg p.2 z],
            by linarith [W.le_one p.2 z, W.nonneg p.1 z]⟩)
    rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint]
    exact ⟨fun h ↦ h.mono fun z hz ↦ by simp [hz],
      fun h ↦ h.mono fun z hz ↦ by simpa [abs_eq_zero, sub_eq_zero] using hz⟩
  have htwin_m : MeasurableSet twinSet := by
    rw [htwin_eq]
    exact hdiff_m.stronglyMeasurable.integral_prod_right'.measurable (measurableSet_singleton 0)
  by_contra hne0
  have hpos : 0 < ((volume : Measure I).prod volume) twinSet := pos_iff_ne_zero.2 hne0
  have hae_twin : ∀ k : ℕ, 2 ≤ k → ∀ᵐ x ∂μX,
      (x 0, x 1) ∈ twinSet → W (x 0) (x k) = W (x 1) (x k) := by
    intro k hk
    let e3 : Fin 3 → ℕ := ![0, 1, k]
    have he3 : Function.Injective e3 := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp [e3] at h ⊢ <;> omega
    have h1 : MeasurePreserving (fun x : ℕ → I ↦ fun i : Fin 3 ↦ x (e3 i)) μX
        (Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)) :=
      ⟨measurable_pi_iff.2 fun i ↦ measurable_pi_apply _, by
        rw [Measure.map_infinitePi_infinitePi_of_inj he3, Measure.infinitePi_eq_pi]⟩
    let φ : (ℕ → I) → (I × I) × I := fun x ↦ ((x 0, x 1), x k)
    have hφ : φ = ⇑MeasurableEquiv.prodAssoc.symm ∘ ⇑TauCeti.finThreeArrow ∘
        fun x (i : Fin 3) ↦ x (e3 i) := by
      funext x
      simp only [Function.comp_apply, TauCeti.finThreeArrow_apply, e3, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rfl
    have hmap : μX.map φ = ((volume : Measure I).prod volume).prod volume := by
      rw [hφ]
      exact ((measurePreserving_prodAssoc (volume : Measure I) volume volume).symm.comp
        ((TauCeti.measurePreserving_finThreeArrow volume).comp h1)).map_eq
    let BadK : Set ((I × I) × I) := {q | q.1 ∈ twinSet ∧ W q.1.1 q.2 ≠ W q.1.2 q.2}
    have hBadKm : MeasurableSet BadK := (htwin_m.preimage measurable_fst).inter
      (measurableSet_eq_fun (W.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd))
        (W.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).compl
    have h0_BadK : (((volume : Measure I).prod volume).prod volume) BadK = 0 := by
      rw [Measure.prod_apply hBadKm]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hBadKm)).2
        (ae_of_all _ fun p ↦ ?_)
      simp only [Pi.zero_apply]
      by_cases hp : p ∈ twinSet
      · rw [show Prod.mk p ⁻¹' BadK = {z : I | W p.1 z ≠ W p.2 z} by ext z; simp [BadK, hp]]
        exact ae_iff.1 hp
      · rw [show Prod.mk p ⁻¹' BadK = ∅ by ext z; simp [BadK, hp], measure_empty]
    rw [← hmap, Measure.map_apply (((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk
      (measurable_pi_apply k)) hBadKm] at h0_BadK
    have hae_not : ∀ᵐ x ∂μX, ¬ ((x 0, x 1) ∈ twinSet ∧ W (x 0) (x k) ≠ W (x 1) (x k)) :=
      ae_iff.2 (by simpa [φ, BadK] using h0_BadK)
    exact hae_not.mono fun x hx hxt ↦ by_contra fun hne ↦ hx ⟨hxt, hne⟩
  have hae_det_k : ∀ k : ℕ, 2 ≤ k → ∀ᵐ x ∂μX, W (x 0) (x k) = 0 ∨ W (x 0) (x k) = 1 := by
    intro k hk
    have hmp : MeasurePreserving (fun x : ℕ → I ↦ (x 0, x k)) μX
        ((volume : Measure I).prod volume) :=
      ⟨(measurable_pi_apply 0).prodMk (measurable_pi_apply k), by
        simpa using Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ (volume : Measure I))
          (by omega : (0 : ℕ) ≠ k)⟩
    exact hmp.quasiMeasurePreserving.ae ((Graphon.isDeterministic_iff W).1 hW_det)
  have hae_all : ∀ᵐ p ∂doubleRandomizationSource (volume : Measure I),
      (doubleRandomizationGraph W p.1 p.2).IsCountablyUniversalCliqueFree s ∧
      (∀ k ≥ 2, (p.1 0, p.1 1) ∈ twinSet → W (p.1 0) (p.1 k) = W (p.1 1) (p.1 k)) ∧
      (∀ k ≥ 2, W (p.1 0) (p.1 k) = 0 ∨ W (p.1 0) (p.1 k) = 1) ∧
      ∀ e : Sym2 ℕ, p.2 e ∈ Set.Ioo 0 1 := by
    have haX : ∀ᵐ x ∂μX,
        (∀ k ≥ 2, (x 0, x 1) ∈ twinSet → W (x 0) (x k) = W (x 1) (x k)) ∧
        (∀ k ≥ 2, W (x 0) (x k) = 0 ∨ W (x 0) (x k) = 1) :=
      (ae_all_iff.2 fun k ↦ if hk : 2 ≤ k then (hae_twin k hk).mono fun x hx (_ : 2 ≤ k) ↦ hx
        else ae_of_all _ fun _ h ↦ (hk h).elim).and
      (ae_all_iff.2 fun k ↦ if hk : 2 ≤ k then (hae_det_k k hk).mono fun x hx (_ : 2 ≤ k) ↦ hx
        else ae_of_all _ fun _ h ↦ (hk h).elim)
    rw [doubleRandomizationSource_def] at hsource ⊢
    dsimp only [μX] at haX
    filter_upwards [hsource, measurePreserving_fst.quasiMeasurePreserving.ae haX,
      measurePreserving_snd.quasiMeasurePreserving.ae ae_uniform_Ioo] with p hp1 hp2 hp3
    exact ⟨hp1, hp2.1, hp2.2, hp3⟩
  have hpos_src : 0 < doubleRandomizationSource (volume : Measure I)
      {p | (p.1 0, p.1 1) ∈ twinSet} := by
    rw [doubleRandomizationSource_def,
      show {p : (ℕ → I) × (Sym2 ℕ → ℝ) | (p.1 0, p.1 1) ∈ twinSet} =
        ((fun x : ℕ → I ↦ (x 0, x 1)) ⁻¹' twinSet) ×ˢ Set.univ by ext ⟨x, u⟩; simp,
      Measure.prod_prod, measure_univ, mul_one,
      ← Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) htwin_m,
      show μX.map (fun x : ℕ → I ↦ (x 0, x 1)) = (volume : Measure I).prod volume from by
        simpa using Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ (volume : Measure I))
          (by decide : (0 : ℕ) ≠ 1)]
    exact hpos
  have hinter_src : 0 < doubleRandomizationSource (volume : Measure I)
      ({p | (p.1 0, p.1 1) ∈ twinSet} ∩ {p |
        (doubleRandomizationGraph W p.1 p.2).IsCountablyUniversalCliqueFree s ∧
        (∀ k ≥ 2, (p.1 0, p.1 1) ∈ twinSet → W (p.1 0) (p.1 k) = W (p.1 1) (p.1 k)) ∧
        (∀ k ≥ 2, W (p.1 0) (p.1 k) = 0 ∨ W (p.1 0) (p.1 k) = 1) ∧
        ∀ e : Sym2 ℕ, p.2 e ∈ Set.Ioo 0 1}) := by
    rwa [MeasureTheory.measure_inter_conull (ae_iff.1 hae_all)]
  obtain ⟨⟨x, u⟩, htwin_xu, huniv_xu, htwk, hdetk, hcoin⟩ :=
    nonempty_of_measure_ne_zero hinter_src.ne'
  let G := doubleRandomizationGraph W x u
  have hG_ext : G.HasCliqueFreeExtensionProperty s :=
    (SimpleGraph.isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty hs
      (SimpleGraph.isCountablyUniversalCliqueFree_iff.1 huniv_xu).1).1 huniv_xu
  have h0cf : (G.induce ({0} : Finset ℕ)).CliqueFree (s - 1) :=
    SimpleGraph.cliqueFree_of_card_lt (by simp; omega : Fintype.card ({0} : Finset ℕ) < s - 1)
  obtain ⟨z, hz0, hz1, hz_adj0, hz_nadj1⟩ :=
    (SimpleGraph.hasCliqueFreeExtensionProperty_iff_not_mem_union.1 hG_ext) {0} {1}
      (Finset.disjoint_singleton.2 (by decide)) h0cf
  have hz0' : z ≠ 0 := by simpa using hz0
  have hz1' : z ≠ 1 := by simpa using hz1
  have hz2 : 2 ≤ z := by omega
  rcases hdetk z hz2 with h0val | h1val
  · have hadj :=
      (doubleRandomizationGraph_adj W x u 0 z).1 (hz_adj0 0 (Finset.mem_singleton_self 0)).symm
    linarith [(hcoin s(0, z)).1, hadj.2, h0val]
  · apply hz_nadj1 1 (Finset.mem_singleton_self 1)
    rw [doubleRandomizationGraph_adj, W.symm, ← htwk z hz2 htwin_xu, h1val]
    exact ⟨hz1', (hcoin s(z, 1)).2⟩

/-- **Theorem 10 (reduction to vertex randomization for `K_s`-free universal graphs, §4.2.2,
`main.tex:997-1010`).** For every `s ≥ 3`, every permutation-ergodic probability measure `ν`
concentrated on countably `s`-clique-free universal graphs arises by vertex randomization from
some `s`-clique-free universal measurable graph `M` on `([0, 1], volume)`. -/
theorem theorem10_cliqueFree_vertexRandomization_only
    (s : ℕ) (hs : 3 ≤ s) {ν : Measure (SimpleGraph ℕ)}
    (hν_erg : IsPermErgodic ν)
    (hν_univ : ν {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree s} = 1) :
    ∃ M : MeasurableGraph I (volume : Measure I),
      M.IsCliqueFreeUniversal s ∧ ν = M.vertexMeasure := by
  classical
  obtain ⟨W, hW⟩ := theorem8_aldous_representation hν_erg
  have hsource : ∀ᵐ p ∂doubleRandomizationSource (volume : Measure I),
      (doubleRandomizationGraph W p.1 p.2).IsCountablyUniversalCliqueFree s := by
    have h1 : doubleRandomizationSource (volume : Measure I)
        ((fun p : (ℕ → I) × (Sym2 ℕ → ℝ) ↦ doubleRandomizationGraph W p.1 p.2) ⁻¹'
          {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree s}) = 1 := by
      rw [← Measure.map_apply (measurable_doubleRandomizationGraph W)
        (measurableSet_isCountablyUniversalCliqueFree hs), ← doubleRandomization_def, hW, hν_univ]
    exact ae_iff.2 ((prob_compl_eq_zero_iff ((measurable_doubleRandomizationGraph W)
      (measurableSet_isCountablyUniversalCliqueFree hs))).2 h1)
  have hW_det := graphon_isDeterministic_of_cliqueFree hs W hsource
  have htwin := twinSet_measure_zero_of_cliqueFree hs W hW_det hsource
  obtain ⟨V, f, hf, hV_pure, hWV⟩ := Graphon.exists_pure_quotient W htwin
  have hVW_law : infiniteSampleLaw V = ν := by
    have h1 := infiniteSampleLaw_eq_of_ae_eq (U := W) (W := V.comap f hf.measurable volume)
      (hWV.mono fun p hp ↦ by simpa only [Graphon.comap_apply] using hp)
    have h2 := infiniteSampleLaw_eq_of_cutDist_eq_zero V (V.comap f hf.measurable volume)
      (by rw [cutDist_comap_right V V hf, cutDist_self])
    rw [← hW, doubleRandomization_eq_infiniteSampleLaw]
    exact h2.trans h1.symm
  have hV_det : V.IsDeterministic := by
    rw [Graphon.isDeterministic_iff]
    have hV_m : MeasurableSet {p : I × I | V p.1 p.2 = 0 ∨ V p.1 p.2 = 1} :=
      ((measurableSet_singleton (0 : ℝ)).preimage V.measurable).union
        ((measurableSet_singleton (1 : ℝ)).preimage V.measurable)
    have hae_V_pull : ∀ᵐ p ∂((volume : Measure I).prod volume),
        V (f p.1) (f p.2) = 0 ∨ V (f p.1) (f p.2) = 1 := by
      filter_upwards [(Graphon.isDeterministic_iff W).1 hW_det, hWV] with p hp hpw
      rwa [← hpw]
    rw [← (hf.prod hf).map_eq]
    exact (ae_map_iff (hf.prod hf).measurable.aemeasurable hV_m).2 hae_V_pull
  obtain ⟨E, hEm, hEs, -, haeE, hlawE⟩ :=
    Graphon.IsDeterministic.exists_rel_infiniteSampleLaw_eq hV_det
  have hE_law : (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).map (vertexMap E) = ν := by
    rw [show vertexMap E = fun x ↦ SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ E
        from funext (vertexMap_def E),
      ← infiniteSampleLaw_ofRel_eq_map_infinitePi (volume : Measure I) E hEm hEs]
    exact hlawE.trans hVW_law
  have hE_pos : 0 < ((volume : Measure I).prod volume) E := by
    by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
    have hae_zero : ∀ᵐ p ∂((volume : Measure I).prod volume),
        Graphon.ofRel volume E hEm hEs p.1 p.2 = (Graphon.const (volume : Measure I) 0) p.1 p.2 :=
      (ae_iff.2 (by rw [show {p : I × I | ¬ p ∉ E} = E by ext p; simp]; exact h0)).mono
        fun p hp ↦ by rw [Graphon.ofRel_apply_of_notMem hEm hEs hp, Graphon.const_apply]; rfl
    have hbot_eq : doubleRandomization (Graphon.const (volume : Measure I) 0) = ν := by
      rw [doubleRandomization_eq_infiniteSampleLaw, ← infiniteSampleLaw_eq_of_ae_eq hae_zero]
      exact hlawE.trans hVW_law
    have hae_coin : ∀ᵐ p ∂doubleRandomizationSource (volume : Measure I),
        ∀ e : Sym2 ℕ, 0 ≤ p.2 e := by
      rw [doubleRandomizationSource_def]
      exact (measurePreserving_snd.quasiMeasurePreserving.ae ae_uniform_Ioo).mono fun p hp e ↦
        (hp e).1.le
    have hbot_prob : ν {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree s} = 0 := by
      have hae_not : ∀ᵐ p ∂doubleRandomizationSource (volume : Measure I),
          ¬ (doubleRandomizationGraph (Graphon.const (volume : Measure I) 0)
            p.1 p.2).IsCountablyUniversalCliqueFree s := by
        refine hae_coin.mono fun p hcoin hG ↦ ?_
        have hGext :=
          (SimpleGraph.isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty hs
            (SimpleGraph.isCountablyUniversalCliqueFree_iff.1 hG).1).1 hG
        obtain ⟨z, -, hz⟩ := (SimpleGraph.hasCliqueFreeExtensionProperty_def
          (G := doubleRandomizationGraph (Graphon.const (volume : Measure I) 0) p.1 p.2)).1
          hGext {0} ∅ (Finset.disjoint_empty_right _) (SimpleGraph.cliqueFree_of_card_lt
            (by simp; omega : Fintype.card ({0} : Finset ℕ) < s - 1))
        have hadj := (doubleRandomizationGraph_adj (Graphon.const (volume : Measure I) 0) p.1 p.2
          z 0).1 (hz.1 0 (Finset.mem_singleton_self 0))
        simp only [Graphon.const_apply, Set.Icc.coe_zero] at hadj
        linarith [hcoin s(z, 0), hadj.2]
      rw [← hbot_eq, doubleRandomization_def, Measure.map_apply
        (measurable_doubleRandomizationGraph _) (measurableSet_isCountablyUniversalCliqueFree hs)]
      convert ae_iff.1 hae_not using 2
      ext p; simp
    rw [hν_univ] at hbot_prob; exact one_ne_zero hbot_prob
  let M : MeasurableGraph I (volume : Measure I) :=
    { edgeSet := E, measurable_edgeSet := hEm, symm := fun _ _ h ↦ hEs _ _ h,
      pos_measure := hE_pos }
  refine ⟨M, ?_, ?_⟩
  · rw [MeasurableGraph.isCliqueFreeUniversal_iff]
    refine ⟨?_, ?_⟩
    · rw [MeasurableGraph.isPure_def]
      exact isPure_of_ae_eq hV_pure (by simpa only [MeasurableGraph.toGraphon_def] using haeE)
    · have h1 : (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
          (vertexMap M.edgeSet ⁻¹' {G | G.IsCountablyUniversalCliqueFree s}) = 1 := by
        rw [← Measure.map_apply (measurable_vertexMap M.measurable_edgeSet)
          (measurableSet_isCountablyUniversalCliqueFree hs), hE_law, hν_univ]
      exact ae_iff.2 ((prob_compl_eq_zero_iff ((measurable_vertexMap M.measurable_edgeSet)
        (measurableSet_isCountablyUniversalCliqueFree hs))).2 h1)
  · rw [MeasurableGraph.vertexMeasure_eq_map_infinitePi]; exact hE_law.symm

end CliqueFreeReduction

end Papers.arxiv_0804_3386

end
end
