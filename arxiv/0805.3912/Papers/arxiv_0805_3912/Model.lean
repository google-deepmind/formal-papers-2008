module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Aletti, Enea G. Bongiorno, Vincenzo
   Capasso, "A set-valued framework for birth-and-growth process", arXiv:0805.3912 (v1),
   https://arxiv.org/abs/0805.3912, DOI: https://doi.org/10.1051/ps/2010009. Original paper
   copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0805_3912.Hyperspace
public import Papers.arxiv_0805_3912.MeasurableSets
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Predictable
public import PaperLib.Probability.Martingale.DoobMeyer.CadlagModification

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.MetricSpace.Dilation

/-!
# Standing Model Assumptions and Predictable $\sigma$-Algebras

Formalizes Section 2 and Proposition 3.3 of Aletti, Bongiorno, and Capasso (`arXiv:0805.3912v1`),
stated on canonical `MeasureTheory.Filtration`, `MeasureTheory.Filtration.SatisfiesUsualConditions`,
and `MeasureTheory.Filtration.predictable` carriers and proved under standard Lean axioms:

- Bottom element `iccOrderBot` on `[t₀, T]` and canonical `MeasureTheory.Filtration` /
  `MeasureTheory.Filtration.SatisfiesUsualConditions`.
- Adapted and left-continuous set-valued processes (`IsAdaptedSetProcess`,
  `HasLeftContinuousTrajectories`, `HasLeftContinuousTrajectoriesAE`), the previsible
  $\sigma$-algebra $\mathcal{P}$ (`previsibleMeasurableSpace`), the rectangle-generated
  $\sigma$-algebra $\mathcal{P}'$ (`previsibleRectMeasurableSpace`), and their equality
  `previsibleMeasurableSpace_eq_previsibleRectMeasurableSpace` (Proposition 2.1).
- Predictable real-valued processes (`IsPredictableReal`), compatibility with Mathlib's
  `MeasureTheory.Filtration.predictable` (`comap_swap_previsibleRectMeasurableSpace_le`,
  `IsPredictableReal.measurable_swap_predictable`), and joint/section Borel measurability
  (`IsPredictableReal.measurable_uncurry`, `IsPredictableReal.measurable_section`, Proposition 3.3).
- Separability of a real normed space with separable strong dual
  (`separableSpace_of_separableSpace_strongDual`, Dunford–Schwartz Lemma II.3.16) and the standing
  continuous-time birth-and-growth model assumptions `(A-0)` through `(A-6)`
  (`BirthGrowthModel`).

## Main declarations

- `Papers.«arxiv-0805.3912».iccOrderBot`.
- `Papers.«arxiv-0805.3912».IsAdaptedSetProcess`,
  `Papers.«arxiv-0805.3912».HasLeftContinuousTrajectories`,
  `Papers.«arxiv-0805.3912».HasLeftContinuousTrajectoriesAE`,
  `Papers.«arxiv-0805.3912».previsibleMeasurableSpace`,
  `Papers.«arxiv-0805.3912».previsibleRectMeasurableSpace`,
  `Papers.«arxiv-0805.3912».previsibleMeasurableSpace_eq_previsibleRectMeasurableSpace`.
- `Papers.«arxiv-0805.3912».IsPredictableReal`,
  `Papers.«arxiv-0805.3912».comap_swap_previsibleRectMeasurableSpace_le`,
  `Papers.«arxiv-0805.3912».IsPredictableReal.measurable_swap_predictable`,
  `Papers.«arxiv-0805.3912».IsPredictableReal.measurable_uncurry`,
  `Papers.«arxiv-0805.3912».IsPredictableReal.measurable_section`.
- `Papers.«arxiv-0805.3912».separableSpace_of_separableSpace_strongDual`,
  `Papers.«arxiv-0805.3912».BirthGrowthModel`.

## Source correspondence

- Source paper: `main.tex` (`arXiv:0805.3912v1`), Section 2
  (`\label{sec:assumptions}`, Assumptions `(A-0)` through `(A-6)` and Proposition 2.1) and
  Section 3 Proposition 3.3 (`\label{pro: real-valued stochastic results}`).
-/

@[expose] public section

namespace Papers.arxiv_0805_3912

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal

/-! ### Bottom element on $[t_0, T]$ for canonical `MeasureTheory.Filtration` -/

section Filtration

/-- Canonical bottom element $t_0 \in [t_0, T]$ when $t_0 \le T$. -/
@[instance_reducible]
def iccOrderBot {t₀ T : ℝ} (ht₀T : t₀ ≤ T) : OrderBot (Icc t₀ T) where
  bot := ⟨t₀, left_mem_Icc.mpr ht₀T⟩
  bot_le x := Subtype.mk_le_mk.mpr x.2.1

end Filtration

/-! ### Left-continuous processes and previsible $\sigma$-algebras (Proposition 2.1) -/

section PrevisibleSigmaAlgebra

/-- A set-valued process $X : \Omega \times [t_0, T] \to \mathbb{F}(E)$ is adapted to
$\{\mathcal{F}_t\}_{t \in [t_0, T]}$ if $X(\cdot, t)$ is $\mathcal{F}_t$-weakly measurable for
every $t \in [t_0, T]$. -/
def IsAdaptedSetProcess {Ω E : Type*} [TopologicalSpace E] {t₀ T : ℝ}
    (ℱ : Icc t₀ T → MeasurableSpace Ω) (X : Ω → Icc t₀ T → NonemptyCloseds E) : Prop :=
  ∀ t : Icc t₀ T, @IsWeaklyMeasurable Ω E (ℱ t) _ (fun ω ↦ X ω t)

/-- Definitional unfolding of `IsAdaptedSetProcess`. -/
theorem isAdaptedSetProcess_def {Ω E : Type*} [TopologicalSpace E] {t₀ T : ℝ}
    (ℱ : Icc t₀ T → MeasurableSpace Ω) (X : Ω → Icc t₀ T → NonemptyCloseds E) :
    IsAdaptedSetProcess ℱ X =
      ∀ t : Icc t₀ T, @IsWeaklyMeasurable Ω E (ℱ t) _ (fun ω ↦ X ω t) := rfl

/-- A set-valued process $X$ on $[t_0, T]$ has left-continuous trajectories in Hausdorff distance if
for every $\omega \in \Omega$ and $\bar{t} \in [t_0, T]$,
$\delta_H^e(X(\omega, t), X(\omega, \bar{t})) \to 0$ as $t \uparrow \bar{t}$. -/
def HasLeftContinuousTrajectories {Ω E : Type*} [PseudoMetricSpace E] {t₀ T : ℝ}
    (X : Ω → Icc t₀ T → NonemptyCloseds E) : Prop :=
  ∀ (ω : Ω) (tbar : Icc t₀ T),
    Filter.Tendsto (fun t : Icc t₀ T ↦ Metric.hausdorffEDist (X ω t : Set E) (X ω tbar : Set E))
      (𝓝[<] tbar) (𝓝 0)

/-- Definitional unfolding of `HasLeftContinuousTrajectories`. -/
theorem hasLeftContinuousTrajectories_def {Ω E : Type*} [PseudoMetricSpace E] {t₀ T : ℝ}
    (X : Ω → Icc t₀ T → NonemptyCloseds E) :
    HasLeftContinuousTrajectories X =
      ∀ (ω : Ω) (tbar : Icc t₀ T),
        Filter.Tendsto
          (fun t : Icc t₀ T ↦ Metric.hausdorffEDist (X ω t : Set E) (X ω tbar : Set E))
          (𝓝[<] tbar) (𝓝 0) := rfl

/-- Almost-sure version of `HasLeftContinuousTrajectories`. -/
def HasLeftContinuousTrajectoriesAE {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (P : Measure Ω) {t₀ T : ℝ} (X : Ω → Icc t₀ T → NonemptyCloseds E) : Prop :=
  ∀ᵐ ω ∂P, ∀ tbar : Icc t₀ T,
    Filter.Tendsto (fun t : Icc t₀ T ↦ Metric.hausdorffEDist (X ω t : Set E) (X ω tbar : Set E))
      (𝓝[<] tbar) (𝓝 0)

/-- The previsible (predictable) $\sigma$-algebra $\mathcal{P}$ on $\Omega \times [t_0, T]$,
generated by all adapted set-valued processes with left-continuous trajectories. -/
@[instance_reducible]
def previsibleMeasurableSpace {Ω : Type*} (E : Type*) [PseudoMetricSpace E] {t₀ T : ℝ}
    (ℱ : Icc t₀ T → MeasurableSpace Ω) : MeasurableSpace (Ω × Icc t₀ T) :=
  ⨆ (X : Ω → Icc t₀ T → NonemptyCloseds E)
    (_ : IsAdaptedSetProcess ℱ X ∧ HasLeftContinuousTrajectories X),
    MeasurableSpace.comap (Function.uncurry X) (effrosMeasurableSpace E)

/-- The rectangle-generated $\sigma$-algebra $\mathcal{P}'$ on $\Omega \times [t_0, T]$, generated
by $A \times \{t_0\}$ ($A \in \mathcal{F}_{t_0}$) and $A \times (s, u]$
($A \in \mathcal{F}_s$, $(s, u] \subseteq [t_0, T]$). -/
@[instance_reducible]
def previsibleRectMeasurableSpace {Ω : Type*} {t₀ T : ℝ}
    (ℱ : Icc t₀ T → MeasurableSpace Ω) : MeasurableSpace (Ω × Icc t₀ T) :=
  MeasurableSpace.generateFrom
    ({S : Set (Ω × Icc t₀ T) | ∃ (ht₀ : t₀ ∈ Icc t₀ T) (A : Set Ω),
        MeasurableSet[ℱ ⟨t₀, ht₀⟩] A ∧ S = A ×ˢ ({⟨t₀, ht₀⟩} : Set (Icc t₀ T))} ∪
     {S : Set (Ω × Icc t₀ T) | ∃ (s u : Icc t₀ T) (A : Set Ω),
        s ≤ u ∧ MeasurableSet[ℱ s] A ∧
          S = A ×ˢ (Subtype.val ⁻¹' Ioc (s : ℝ) (u : ℝ) : Set (Icc t₀ T))})

/-- Definitional unfolding of `previsibleRectMeasurableSpace`. -/
theorem previsibleRectMeasurableSpace_def {Ω : Type*} {t₀ T : ℝ}
    (ℱ : Icc t₀ T → MeasurableSpace Ω) :
    previsibleRectMeasurableSpace ℱ =
      MeasurableSpace.generateFrom
        ({S : Set (Ω × Icc t₀ T) | ∃ (ht₀ : t₀ ∈ Icc t₀ T) (A : Set Ω),
            MeasurableSet[ℱ ⟨t₀, ht₀⟩] A ∧ S = A ×ˢ ({⟨t₀, ht₀⟩} : Set (Icc t₀ T))} ∪
         {S : Set (Ω × Icc t₀ T) | ∃ (s u : Icc t₀ T) (A : Set Ω),
            s ≤ u ∧ MeasurableSet[ℱ s] A ∧
              S = A ×ˢ (Subtype.val ⁻¹' Ioc (s : ℝ) (u : ℝ) : Set (Icc t₀ T))}) := rfl

/-- Helper: for any $t \in [t_0, T]$, any $\mathcal{F}_t$-weakly measurable map
$Y : \Omega \to \mathrm{CL}(E)$, and any time set $J \subseteq [t_0, T]$ whose rectangles
$A \times J$ ($A \in \mathcal{F}_t$) lie in a measurable space $m$, the map
$(\omega, v) \mapsto Y(\omega)$ restricted to $\Omega \times J$ is measurable. -/
private lemma measurable_const_time_piece {Ω E : Type*} [TopologicalSpace E] {t₀ T : ℝ}
    {m : MeasurableSpace (Ω × Icc t₀ T)} {mΩt : MeasurableSpace Ω}
    {Y : Ω → NonemptyCloseds E} (hY : @IsWeaklyMeasurable Ω E mΩt _ Y)
    {J : Set (Icc t₀ T)}
    (hrect : ∀ A : Set Ω, MeasurableSet[mΩt] A → MeasurableSet[m] (A ×ˢ J))
    {S : Set (NonemptyCloseds E)}
    (hS : @MeasurableSet (NonemptyCloseds E) (effrosMeasurableSpace E) S) :
    MeasurableSet[m] (((fun p : Ω × Icc t₀ T ↦ Y p.1) ⁻¹' S) ∩ (Set.univ ×ˢ J)) := by
  induction hS with
  | basic _ hU =>
    rcases hU with ⟨U, hU, rfl⟩
    have hA : MeasurableSet[mΩt] {ω | ((Y ω : Set E) ∩ U).Nonempty} := hY U hU
    have hEq : (((fun p : Ω × Icc t₀ T ↦ Y p.1) ⁻¹' NonemptyCloseds.lower U) ∩ (Set.univ ×ˢ J)) =
        {ω | ((Y ω : Set E) ∩ U).Nonempty} ×ˢ J := by
      ext ⟨ω, v⟩; simp [NonemptyCloseds.mem_lower_iff]
    exact hEq ▸ hrect _ hA
  | empty => simp
  | compl T' _ ih =>
    have hEq : (((fun p : Ω × Icc t₀ T ↦ Y p.1) ⁻¹' T'ᶜ) ∩ (Set.univ ×ˢ J)) =
        (Set.univ ×ˢ J) \ (((fun p : Ω × Icc t₀ T ↦ Y p.1) ⁻¹' T') ∩ (Set.univ ×ˢ J)) := by
      ext ⟨ω, v⟩; simp [and_comm]
    have hUnivJ : MeasurableSet[m] (Set.univ ×ˢ J) := hrect Set.univ MeasurableSet.univ
    exact hEq ▸ hUnivJ.diff ih
  | iUnion f _ ih =>
    have hEq : (((fun p : Ω × Icc t₀ T ↦ Y p.1) ⁻¹' ⋃ n, f n) ∩ (Set.univ ×ˢ J)) =
        ⋃ n, (((fun p : Ω × Icc t₀ T ↦ Y p.1) ⁻¹' f n) ∩ (Set.univ ×ˢ J)) := by
      ext ⟨ω, v⟩; simp
    exact hEq ▸ MeasurableSet.iUnion ih

/-- Real coordinate $t_0 + \frac{k}{2^n}(T - t_0)$ of the dyadic grid. -/
private noncomputable def dyadicPos (t₀ T : ℝ) (n k : ℕ) : ℝ :=
  t₀ + (k : ℝ) * (T - t₀) / (2 ^ n : ℝ)

private lemma dyadicPos_mem_Icc {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    dyadicPos t₀ T n k ∈ Icc t₀ T := by
  dsimp only [dyadicPos]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk
  have hlen : 0 ≤ T - t₀ := sub_nonneg.mpr ht₀T
  refine ⟨by linarith [div_nonneg (mul_nonneg hk0 hlen) h2.le], ?_⟩
  have hfrac : (k : ℝ) * (T - t₀) / (2 : ℝ) ^ n ≤ T - t₀ := by rw [div_le_iff₀ h2]; nlinarith
  linarith

private lemma dyadicPos_lt_iff {t₀ T : ℝ} (ht₀T : t₀ < T) (n k : ℕ) (x : ℝ) :
    dyadicPos t₀ T n k < x ↔ (k : ℝ) < (x - t₀) * (2 ^ n : ℝ) / (T - t₀) := by
  dsimp only [dyadicPos]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlen : 0 < T - t₀ := sub_pos.mpr ht₀T
  rw [lt_div_iff₀ hlen]
  constructor
  · intro h
    have h1 : (k : ℝ) * (T - t₀) / (2 : ℝ) ^ n < x - t₀ := by linarith
    exact (div_lt_iff₀ h2).mp h1
  · intro h
    have h1 : (k : ℝ) * (T - t₀) / (2 : ℝ) ^ n < x - t₀ := (div_lt_iff₀ h2).mpr h
    linarith

private lemma le_dyadicPos_iff {t₀ T : ℝ} (ht₀T : t₀ < T) (n k : ℕ) (x : ℝ) :
    x ≤ dyadicPos t₀ T n k ↔ (x - t₀) * (2 ^ n : ℝ) / (T - t₀) ≤ (k : ℝ) := by
  dsimp only [dyadicPos]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlen : 0 < T - t₀ := sub_pos.mpr ht₀T
  rw [div_le_iff₀ hlen]
  constructor
  · intro h
    have h1 : x - t₀ ≤ (k : ℝ) * (T - t₀) / (2 : ℝ) ^ n := by linarith
    exact (le_div_iff₀ h2).mp h1
  · intro h
    have h1 : x - t₀ ≤ (k : ℝ) * (T - t₀) / (2 : ℝ) ^ n := (le_div_iff₀ h2).mpr h
    linarith

/-- Dyadic grid point $t_0 + \frac{k}{2^n}(T - t_0)$ in $[t_0, T]$ for $k \le 2^n$. -/
private noncomputable def dyadicGridPt {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (n k : ℕ)
    (hk : k ≤ 2 ^ n) : Icc t₀ T :=
  ⟨dyadicPos t₀ T n k, dyadicPos_mem_Icc ht₀T n k hk⟩

/-- Dyadic left-continuous piecewise-constant approximation $X_n$ of a process $X$ on $[t_0, T]$:
$X_n(\omega, t_0) = X(\omega, t_0)$, and for $t \in (g_{n, k}, g_{n, k+1}]$,
$X_n(\omega, t) = X(\omega, g_{n, k})$ where $k = \lceil \frac{t - t_0}{T - t_0} 2^n \rceil - 1$.
-/
private noncomputable def dyadicApproxProcess {Ω E : Type*} [TopologicalSpace E] {t₀ T : ℝ}
    (ht₀T : t₀ ≤ T) (X : Ω → Icc t₀ T → NonemptyCloseds E) (n : ℕ) :
    Ω → Icc t₀ T → NonemptyCloseds E :=
  fun ω t ↦
    if (t : ℝ) = t₀ then X ω ⟨t₀, left_mem_Icc.mpr ht₀T⟩
    else
      let k := Nat.ceil (((t : ℝ) - t₀) * (2 ^ n : ℝ) / (T - t₀)) - 1
      have hk : k ≤ 2 ^ n := (Nat.sub_le _ _).trans
        (Nat.ceil_le.mpr (by
          have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hlen : 0 ≤ T - t₀ := sub_nonneg.mpr ht₀T
          rcases eq_or_lt_of_le hlen with h0 | hpos
          · simp [← h0]
          · push_cast; rw [div_le_iff₀ hpos]; nlinarith [t.2.2]))
      X ω (dyadicGridPt ht₀T n k hk)

private lemma dyadicApproxProcess_eq_piece {Ω E : Type*} [TopologicalSpace E] {t₀ T : ℝ}
    (ht₀T : t₀ < T) (X : Ω → Icc t₀ T → NonemptyCloseds E) (n k : ℕ) (hk : k < 2 ^ n)
    {ω : Ω} {t : Icc t₀ T}
    (ht : t ∈ (Subtype.val ⁻¹' Ioc (dyadicGridPt ht₀T.le n k hk.le : ℝ)
      (dyadicGridPt ht₀T.le n (k + 1) hk : ℝ) : Set (Icc t₀ T))) :
    dyadicApproxProcess ht₀T.le X n ω t = X ω (dyadicGridPt ht₀T.le n k hk.le) := by
  rw [mem_preimage, mem_Ioc] at ht
  have ht0 : (t : ℝ) ≠ t₀ := by
    have hge : t₀ ≤ dyadicPos t₀ T n k := (dyadicPos_mem_Icc ht₀T.le n k hk.le).1
    have hlt : dyadicPos t₀ T n k < (t : ℝ) := ht.1
    linarith
  have hlow : (k : ℝ) < ((t : ℝ) - t₀) * (2 ^ n : ℝ) / (T - t₀) :=
    (dyadicPos_lt_iff ht₀T n k t).mp ht.1
  have hup : ((t : ℝ) - t₀) * (2 ^ n : ℝ) / (T - t₀) ≤ (k : ℝ) + 1 := by
    have h := (le_dyadicPos_iff ht₀T n (k + 1) t).mp ht.2
    push_cast at h; exact h
  have hceil : Nat.ceil (((t : ℝ) - t₀) * (2 ^ n : ℝ) / (T - t₀)) = k + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    push_cast
    exact ⟨hlow, hup⟩
  simp only [dyadicApproxProcess, ht0, ↓reduceIte, hceil, Nat.add_sub_cancel]

private lemma measurable_dyadicApproxProcess {Ω E : Type*} [TopologicalSpace E] {t₀ T : ℝ}
    (ht₀T : t₀ < T) {ℱ : Icc t₀ T → MeasurableSpace Ω}
    {X : Ω → Icc t₀ T → NonemptyCloseds E} (hX : IsAdaptedSetProcess ℱ X) (n : ℕ) :
    @Measurable (Ω × Icc t₀ T) (NonemptyCloseds E)
      (previsibleRectMeasurableSpace ℱ) (effrosMeasurableSpace E)
      (Function.uncurry (dyadicApproxProcess ht₀T.le X n)) := by
  intro S hS
  have hcov : (Set.univ : Set (Ω × Icc t₀ T)) =
      (Set.univ ×ˢ ({⟨t₀, left_mem_Icc.mpr ht₀T.le⟩} : Set (Icc t₀ T))) ∪
        ⋃ (k : ℕ) (hk : k < 2 ^ n),
          (Set.univ ×ˢ (Subtype.val ⁻¹' Ioc (dyadicGridPt ht₀T.le n k hk.le : ℝ)
            (dyadicGridPt ht₀T.le n (k + 1) hk : ℝ) : Set (Icc t₀ T))) := by
    ext ⟨ω, t⟩
    simp only [mem_univ, mem_union, mem_prod, true_and, mem_singleton_iff,
      mem_iUnion, mem_preimage, mem_Ioc]
    refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    rcases eq_or_lt_of_le t.2.1 with ht0 | htgt
    · exact Or.inl (Subtype.ext ht0.symm)
    · right
      have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlen : 0 < T - t₀ := sub_pos.mpr ht₀T
      let x : ℝ := ((t : ℝ) - t₀) * (2 ^ n : ℝ) / (T - t₀)
      have hx_pos : 0 < x := div_pos (mul_pos (sub_pos.mpr htgt) h2) hlen
      have hx_le : x ≤ (2 ^ n : ℕ) := by
        push_cast; rw [div_le_iff₀ hlen]; nlinarith [t.2.2]
      let m := Nat.ceil x
      have hm_pos : 0 < m := Nat.ceil_pos.mpr hx_pos
      have hm_le : m ≤ 2 ^ n := Nat.ceil_le.mpr hx_le
      refine ⟨m - 1, by omega, ?_, ?_⟩
      · change dyadicPos t₀ T n (m - 1) < (t : ℝ)
        rw [dyadicPos_lt_iff ht₀T, Nat.cast_sub (by omega), Nat.cast_one]
        linarith [Nat.ceil_lt_add_one hx_pos.le]
      · change (t : ℝ) ≤ dyadicPos t₀ T n (m - 1 + 1)
        rw [le_dyadicPos_iff ht₀T, show m - 1 + 1 = m by omega]
        exact Nat.le_ceil x
  have hpre : (Function.uncurry (dyadicApproxProcess ht₀T.le X n)) ⁻¹' S =
      (((fun p : Ω × Icc t₀ T ↦ X p.1 ⟨t₀, left_mem_Icc.mpr ht₀T.le⟩) ⁻¹' S) ∩
        (Set.univ ×ˢ ({⟨t₀, left_mem_Icc.mpr ht₀T.le⟩} : Set (Icc t₀ T)))) ∪
      ⋃ (k : ℕ) (hk : k < 2 ^ n),
        (((fun p : Ω × Icc t₀ T ↦ X p.1 (dyadicGridPt ht₀T.le n k hk.le)) ⁻¹' S) ∩
          (Set.univ ×ˢ (Subtype.val ⁻¹' Ioc (dyadicGridPt ht₀T.le n k hk.le : ℝ)
            (dyadicGridPt ht₀T.le n (k + 1) hk : ℝ) : Set (Icc t₀ T)))) := by
    calc (Function.uncurry (dyadicApproxProcess ht₀T.le X n)) ⁻¹' S
        = ((Function.uncurry (dyadicApproxProcess ht₀T.le X n)) ⁻¹' S) ∩ Set.univ := by simp
      _ = _ := by
        rw [hcov, inter_union_distrib_left, inter_iUnion]
        congr 1
        · ext ⟨ω, t⟩
          simp only [Function.uncurry, mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and,
            mem_singleton_iff]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
          · rw [h2] at h1; simpa [dyadicApproxProcess] using h1
          · rw [h2]; simpa [dyadicApproxProcess] using h1
        · refine iUnion_congr fun k ↦ ?_
          rw [inter_iUnion]
          refine iUnion_congr fun hk ↦ ?_
          ext ⟨ω, t⟩
          simp only [Function.uncurry, mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
          · rwa [dyadicApproxProcess_eq_piece ht₀T X n k hk h2] at h1
          · rwa [dyadicApproxProcess_eq_piece ht₀T X n k hk h2]
  rw [hpre]
  refine MeasurableSet.union
    (measurable_const_time_piece (hX ⟨t₀, left_mem_Icc.mpr ht₀T.le⟩)
      (fun A hA ↦ MeasurableSpace.measurableSet_generateFrom
        (Or.inl ⟨left_mem_Icc.mpr ht₀T.le, A, hA, rfl⟩)) hS)
    (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun hk ↦
      measurable_const_time_piece (hX (dyadicGridPt ht₀T.le n k hk.le))
        (fun A hA ↦ MeasurableSpace.measurableSet_generateFrom
          (Or.inr ⟨dyadicGridPt ht₀T.le n k hk.le, dyadicGridPt ht₀T.le n (k + 1) hk, A,
            Subtype.mk_le_mk.mpr (by
              dsimp only [dyadicGridPt, dyadicPos]
              have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
              have hlen : 0 ≤ T - t₀ := sub_nonneg.mpr ht₀T.le
              gcongr; omega),
            hA, rfl⟩)) hS)

private lemma tendsto_dyadicApproxProcess {Ω E : Type*} [PseudoMetricSpace E] {t₀ T : ℝ}
    (ht₀T : t₀ < T) {X : Ω → Icc t₀ T → NonemptyCloseds E}
    (hcont : HasLeftContinuousTrajectories X) (ω : Ω) (t : Icc t₀ T) :
    Filter.Tendsto
      (fun n ↦ Metric.hausdorffEDist (dyadicApproxProcess ht₀T.le X n ω t : Set E) (X ω t : Set E))
      Filter.atTop (𝓝 0) := by
  rcases eq_or_lt_of_le t.2.1 with ht0 | htgt
  · have hEq : ∀ n, dyadicApproxProcess ht₀T.le X n ω t = X ω t := fun n ↦ by
      simp only [dyadicApproxProcess, ht0.symm, ↓reduceIte]
      congr 1; exact Subtype.ext ht0
    simp [hEq]
  · have h2 : ∀ n : ℕ, (0 : ℝ) < (2 : ℝ) ^ n := fun _ ↦ by positivity
    have hlen : 0 < T - t₀ := sub_pos.mpr ht₀T
    let g : ℕ → Icc t₀ T := fun n ↦
      let k := Nat.ceil (((t : ℝ) - t₀) * (2 ^ n : ℝ) / (T - t₀)) - 1
      have hk : k ≤ 2 ^ n := (Nat.sub_le _ _).trans
        (Nat.ceil_le.mpr (by push_cast; rw [div_le_iff₀ hlen]; nlinarith [t.2.2, h2 n]))
      dyadicGridPt ht₀T.le n k hk
    have hg_lt : ∀ n : ℕ, g n < t := fun n ↦ by
      rw [Subtype.mk_lt_mk]
      change dyadicPos t₀ T n (Nat.ceil (((t : ℝ) - t₀) * (2 ^ n : ℝ) / (T - t₀)) - 1) < (t : ℝ)
      have hx_pos : 0 < ((t : ℝ) - t₀) * (2 ^ n : ℝ) / (T - t₀) :=
        div_pos (mul_pos (sub_pos.mpr htgt) (h2 n)) hlen
      have hm_pos : 0 < Nat.ceil (((t : ℝ) - t₀) * (2 ^ n : ℝ) / (T - t₀)) :=
        Nat.ceil_pos.mpr hx_pos
      rw [dyadicPos_lt_iff ht₀T, Nat.cast_sub (by omega), Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hx_pos.le]
    have hg_ge : ∀ n : ℕ, (t : ℝ) - (T - t₀) / (2 : ℝ) ^ n ≤ (g n : ℝ) := fun n ↦ by
      change (t : ℝ) - (T - t₀) / (2 : ℝ) ^ n ≤
        dyadicPos t₀ T n (Nat.ceil (((t : ℝ) - t₀) * (2 ^ n : ℝ) / (T - t₀)) - 1)
      have hx_pos : 0 < ((t : ℝ) - t₀) * (2 ^ n : ℝ) / (T - t₀) :=
        div_pos (mul_pos (sub_pos.mpr htgt) (h2 n)) hlen
      have hm_pos : 0 < Nat.ceil (((t : ℝ) - t₀) * (2 ^ n : ℝ) / (T - t₀)) :=
        Nat.ceil_pos.mpr hx_pos
      dsimp only [dyadicPos]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hceil := Nat.le_ceil (((t : ℝ) - t₀) * (2 ^ n : ℝ) / (T - t₀))
      rw [div_le_iff₀ hlen] at hceil
      have hdiv : ((t : ℝ) - t₀) - (T - t₀) / (2 : ℝ) ^ n ≤
          ((Nat.ceil (((t : ℝ) - t₀) * (2 ^ n : ℝ) / (T - t₀)) : ℝ) - 1) * (T - t₀) /
            (2 : ℝ) ^ n := by
        rw [le_div_iff₀ (h2 n), sub_mul, div_mul_cancel₀ _ (h2 n).ne']
        linarith
      linarith
    have hg_tendsto : Filter.Tendsto g Filter.atTop (𝓝[<] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_subtype_rng.mpr ?_, Eventually.of_forall hg_lt⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ ↦ (t : ℝ) - (T - t₀) * (1 / 2 : ℝ) ^ n) (h := fun _ ↦ (t : ℝ)) ?_
        tendsto_const_nhds (fun n ↦ by simpa [div_eq_mul_inv, one_div, inv_pow] using hg_ge n)
        (fun n ↦ (hg_lt n).le)
      have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)
    have hEq : ∀ n, dyadicApproxProcess ht₀T.le X n ω t = X ω (g n) := fun n ↦ by
      simp [dyadicApproxProcess, htgt.ne', g]
    have hcomp := (hcont ω t).comp hg_tendsto
    exact hcomp.congr fun n ↦ by
      have : ((fun u : Icc t₀ T ↦ Metric.hausdorffEDist (X ω u : Set E) (X ω t : Set E)) ∘ g) n =
          Metric.hausdorffEDist (X ω (g n) : Set E) (X ω t : Set E) := rfl
      rw [this, hEq n]

/-- Indicator set-valued process taking `{b}` on `A ×ˢ J` and `{x₀}` outside. -/
private noncomputable def singletonIndicatorProcess {Ω E : Type*} [TopologicalSpace E] [T1Space E]
    {t₀ T : ℝ} (A : Set Ω) (J : Set (Icc t₀ T)) (x₀ b : E) :
    Ω → Icc t₀ T → NonemptyCloseds E := by
  classical
  exact fun ω t ↦
    if ω ∈ A ∧ t ∈ J then NonemptyCloseds.singleton b else NonemptyCloseds.singleton x₀

private lemma adapted_singletonIndicatorProcess {Ω E : Type*} [TopologicalSpace E] [T1Space E]
    {t₀ T : ℝ} {ℱ : Icc t₀ T → MeasurableSpace Ω}
    (hmono : ∀ {s t : Icc t₀ T}, s ≤ t → ℱ s ≤ ℱ t)
    {s : Icc t₀ T} {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {J : Set (Icc t₀ T)} (hJ : ∀ t ∈ J, s ≤ t) (x₀ b : E) :
    IsAdaptedSetProcess ℱ (singletonIndicatorProcess A J x₀ b) := by
  classical
  intro t U hU
  rw [SetValuedMap.preimage_def]
  by_cases htJ : t ∈ J
  · have hAt : MeasurableSet[ℱ t] A := hmono (hJ t htJ) A hA
    by_cases hbU : b ∈ U <;> by_cases hxU : x₀ ∈ U
    · have hEq : {ω | ((singletonIndicatorProcess A J x₀ b ω t : Set E) ∩ U).Nonempty} =
          Set.univ := by
        ext ω; by_cases hω : ω ∈ A <;> simp [singletonIndicatorProcess, hω, htJ, hbU, hxU]
      rw [hEq]; exact @MeasurableSet.univ Ω (ℱ t)
    · have hEq : {ω | ((singletonIndicatorProcess A J x₀ b ω t : Set E) ∩ U).Nonempty} = A := by
        ext ω; by_cases hω : ω ∈ A <;> simp [singletonIndicatorProcess, hω, htJ, hbU, hxU]
      rw [hEq]; exact hAt
    · have hEq : {ω | ((singletonIndicatorProcess A J x₀ b ω t : Set E) ∩ U).Nonempty} = Aᶜ := by
        ext ω; by_cases hω : ω ∈ A <;> simp [singletonIndicatorProcess, hω, htJ, hbU, hxU]
      rw [hEq]; exact hAt.compl
    · have hEq : {ω | ((singletonIndicatorProcess A J x₀ b ω t : Set E) ∩ U).Nonempty} = ∅ := by
        ext ω; by_cases hω : ω ∈ A <;> simp [singletonIndicatorProcess, hω, htJ, hbU, hxU]
      rw [hEq]; exact @MeasurableSet.empty Ω (ℱ t)
  · by_cases hxU : x₀ ∈ U
    · have hEq : {ω | ((singletonIndicatorProcess A J x₀ b ω t : Set E) ∩ U).Nonempty} =
          Set.univ := by
        ext ω; simp [singletonIndicatorProcess, htJ, hxU]
      rw [hEq]; exact @MeasurableSet.univ Ω (ℱ t)
    · have hEq : {ω | ((singletonIndicatorProcess A J x₀ b ω t : Set E) ∩ U).Nonempty} = ∅ := by
        ext ω; simp [singletonIndicatorProcess, htJ, hxU]
      rw [hEq]; exact @MeasurableSet.empty Ω (ℱ t)

private lemma leftCont_singletonIndicatorProcess {Ω E : Type*} [PseudoMetricSpace E] [T1Space E]
    {t₀ T : ℝ} {J : Set (Icc t₀ T)}
    (hJ_left : ∀ tbar : Icc t₀ T, ∀ᶠ t : Icc t₀ T in 𝓝[<] tbar, (t ∈ J) ↔ (tbar ∈ J))
    (A : Set Ω) (x₀ b : E) :
    HasLeftContinuousTrajectories (singletonIndicatorProcess A J x₀ b) := by
  classical
  intro ω tbar
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [hJ_left tbar] with t ht
  by_cases hω : ω ∈ A
  · by_cases htbarJ : tbar ∈ J
    · have htJ : t ∈ J := ht.mpr htbarJ
      simp [singletonIndicatorProcess, hω, htJ, htbarJ]
    · have htJ : t ∉ J := fun h ↦ htbarJ (ht.mp h)
      simp [singletonIndicatorProcess, hω, htJ, htbarJ]
  · simp [singletonIndicatorProcess, hω]

private lemma preimage_singletonIndicatorProcess {Ω E : Type*} [TopologicalSpace E] [T1Space E]
    {t₀ T : ℝ} (A : Set Ω) (J : Set (Icc t₀ T)) {x₀ b : E} (hb : x₀ ≠ b) :
    (Function.uncurry (singletonIndicatorProcess A J x₀ b)) ⁻¹' NonemptyCloseds.lower ({x₀}ᶜ) =
      A ×ˢ J := by
  classical
  ext ⟨ω, t⟩
  simp only [Function.uncurry, singletonIndicatorProcess, mem_preimage,
    NonemptyCloseds.mem_lower_iff, mem_prod]
  by_cases h : ω ∈ A ∧ t ∈ J
  · simp [h, hb.symm]
  · simp [h]

/-- **Proposition 2.1**: Over a nontrivial separable metric space $E$ and a time interval
$[t_0, T]$ with $t_0 < T$, the previsible $\sigma$-algebra $\mathcal{P}$ generated by adapted
left-continuous set-valued processes coincides with the $\sigma$-algebra $\mathcal{P}'$ generated
by $A \times \{t_0\}$ ($A \in \mathcal{F}_{t_0}$) and $A \times (s, u]$ ($A \in \mathcal{F}_s$). -/
theorem previsibleMeasurableSpace_eq_previsibleRectMeasurableSpace {Ω E : Type*}
    [MetricSpace E] [TopologicalSpace.SeparableSpace E] [Nontrivial E]
    {t₀ T : ℝ} (ht₀T : t₀ < T) {ℱ : Icc t₀ T → MeasurableSpace Ω}
    (hmono : ∀ {s t : Icc t₀ T}, s ≤ t → ℱ s ≤ ℱ t) :
    previsibleMeasurableSpace E ℱ = previsibleRectMeasurableSpace ℱ := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun X ⟨hX_adapt, hX_cont⟩ ↦ measurable_iff_comap_le.mp ?_
    let mP' := previsibleRectMeasurableSpace ℱ
    let Xₙ : ℕ → Ω × Icc t₀ T → NonemptyCloseds E :=
      fun n ↦ Function.uncurry (dyadicApproxProcess ht₀T.le X n)
    have hXₙ_weak : ∀ n, @IsWeaklyMeasurable (Ω × Icc t₀ T) E mP' _ (Xₙ n) := fun n ↦
      (isWeaklyMeasurable_iff_measurable_effros (Xₙ n)).mpr
        (measurable_dyadicApproxProcess ht₀T hX_adapt n)
    have hlim_weak : @IsWeaklyMeasurable (Ω × Icc t₀ T) E mP' _ (Function.uncurry X) :=
      @IsWeaklyMeasurable.of_tendsto_hausdorffEDist (Ω × Icc t₀ T) E mP' _ _ Xₙ
        (Function.uncurry X) hXₙ_weak fun ⟨ω, t⟩ ↦ tendsto_dyadicApproxProcess ht₀T hX_cont ω t
    exact (isWeaklyMeasurable_iff_measurable_effros (Function.uncurry X)).mp hlim_weak
  · obtain ⟨x₀, b, hb⟩ := exists_pair_ne E
    unfold previsibleRectMeasurableSpace
    refine MeasurableSpace.generateFrom_le fun S hS ↦ ?_
    rcases hS with ⟨ht₀, A, hA, rfl⟩ | ⟨s, u, A, _, hA, rfl⟩
    · let J : Set (Icc t₀ T) := {⟨t₀, ht₀⟩}
      let X := singletonIndicatorProcess A J x₀ b
      have hX_adapt : IsAdaptedSetProcess ℱ X :=
        adapted_singletonIndicatorProcess hmono hA
          (fun t ht ↦ by rw [mem_singleton_iff.mp ht]) x₀ b
      have hX_cont : HasLeftContinuousTrajectories X :=
        leftCont_singletonIndicatorProcess (fun tbar ↦ by
          rcases eq_or_lt_of_le tbar.2.1 with ht0 | htgt
          · have hempty : (∅ : Set (Icc t₀ T)) ∈ 𝓝[<] tbar := by
              refine Filter.mem_of_superset self_mem_nhdsWithin fun t (ht : t < tbar) ↦ ?_
              have hlt : (t : ℝ) < (tbar : ℝ) := ht
              linarith [t.2.1]
            rw [Filter.empty_mem_iff_bot.mp hempty]
            simp
          · have hnhds : Ioi ⟨t₀, ht₀⟩ ∈ 𝓝[<] tbar := nhdsWithin_le_nhds
              ((isOpen_Ioi.preimage continuous_subtype_val).mem_nhds htgt)
            filter_upwards [hnhds] with t (ht0 : ⟨t₀, ht₀⟩ < t)
            have ht_ne : t ∉ J := fun h ↦ by
              rw [mem_singleton_iff.mp h] at ht0
              exact lt_irrefl _ ht0
            have htbar_ne : tbar ∉ J := fun h ↦ by
              have hval : (tbar : ℝ) = t₀ := congrArg Subtype.val (mem_singleton_iff.mp h)
              linarith
            simp [ht_ne, htbar_ne]) A x₀ b
      have hGen : MeasurableSet[MeasurableSpace.comap (Function.uncurry X)
          (effrosMeasurableSpace E)] (A ×ˢ J) :=
        ⟨NonemptyCloseds.lower ({x₀}ᶜ),
          MeasurableSpace.measurableSet_generateFrom ⟨{x₀}ᶜ, isClosed_singleton.isOpen_compl, rfl⟩,
          preimage_singletonIndicatorProcess A J hb⟩
      exact le_iSup₂ (f := fun (Y : Ω → Icc t₀ T → NonemptyCloseds E)
          (_ : IsAdaptedSetProcess ℱ Y ∧ HasLeftContinuousTrajectories Y) ↦
            MeasurableSpace.comap (Function.uncurry Y) (effrosMeasurableSpace E))
        X ⟨hX_adapt, hX_cont⟩ (A ×ˢ J) hGen
    · let J : Set (Icc t₀ T) := (Subtype.val ⁻¹' Ioc (s : ℝ) (u : ℝ) : Set (Icc t₀ T))
      let X := singletonIndicatorProcess A J x₀ b
      have hX_adapt : IsAdaptedSetProcess ℱ X :=
        adapted_singletonIndicatorProcess hmono hA
          (fun t ht ↦ Subtype.mk_le_mk.mpr (mem_Ioc.mp ht).1.le) x₀ b
      have hX_cont : HasLeftContinuousTrajectories X :=
        leftCont_singletonIndicatorProcess (fun tbar ↦ by
          rcases le_or_gt (tbar : ℝ) (s : ℝ) with hle_s | hgt_s
          · filter_upwards [self_mem_nhdsWithin] with t (ht : t < tbar)
            have ht_ne : t ∉ J := fun h ↦
              not_lt_of_ge hle_s ((mem_Ioc.mp h).1.trans (show (t : ℝ) < (tbar : ℝ) from ht))
            have htbar_ne : tbar ∉ J := fun h ↦ not_lt_of_ge hle_s (mem_Ioc.mp h).1
            simp [ht_ne, htbar_ne]
          · rcases le_or_gt (tbar : ℝ) (u : ℝ) with hle_u | hgt_u
            · have hnhds : Ioi s ∈ 𝓝[<] tbar := nhdsWithin_le_nhds
                ((isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hgt_s)
              filter_upwards [self_mem_nhdsWithin, hnhds] with t (ht : t < tbar) (hts : s < t)
              have ht_in : t ∈ J := ⟨hts, (Subtype.mk_lt_mk.mp ht).le.trans hle_u⟩
              have htbar_in : tbar ∈ J := ⟨hgt_s, hle_u⟩
              simp [ht_in, htbar_in]
            · have hnhds : Ioi u ∈ 𝓝[<] tbar := nhdsWithin_le_nhds
                ((isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hgt_u)
              filter_upwards [hnhds] with t (htu : u < t)
              have ht_ne : t ∉ J := fun h ↦ not_lt_of_ge (mem_Ioc.mp h).2 htu
              have htbar_ne : tbar ∉ J := fun h ↦ not_lt_of_ge (mem_Ioc.mp h).2 hgt_u
              simp [ht_ne, htbar_ne]) A x₀ b
      have hGen : MeasurableSet[MeasurableSpace.comap (Function.uncurry X)
          (effrosMeasurableSpace E)] (A ×ˢ J) :=
        ⟨NonemptyCloseds.lower ({x₀}ᶜ),
          MeasurableSpace.measurableSet_generateFrom ⟨{x₀}ᶜ, isClosed_singleton.isOpen_compl, rfl⟩,
          preimage_singletonIndicatorProcess A J hb⟩
      exact le_iSup₂ (f := fun (Y : Ω → Icc t₀ T → NonemptyCloseds E)
          (_ : IsAdaptedSetProcess ℱ Y ∧ HasLeftContinuousTrajectories Y) ↦
            MeasurableSpace.comap (Function.uncurry Y) (effrosMeasurableSpace E))
        X ⟨hX_adapt, hX_cont⟩ (A ×ˢ J) hGen

end PrevisibleSigmaAlgebra

/-! ### Predictable real-valued processes and product measurability (Proposition 3.3) -/

section RealPredictable

/-- Inclusion of `previsibleRectMeasurableSpace ℱ` into the product $\sigma$-algebra
$\mathcal{F} \otimes \mathcal{B}_{[t_0, T]}$. -/
theorem previsibleRectMeasurableSpace_le_prod {Ω : Type*} {mΩ : MeasurableSpace Ω} {t₀ T : ℝ}
    {ℱ : Icc t₀ T → MeasurableSpace Ω} (hle : ∀ t : Icc t₀ T, ℱ t ≤ mΩ) :
    previsibleRectMeasurableSpace ℱ ≤ mΩ.prod inferInstance := by
  unfold previsibleRectMeasurableSpace
  refine MeasurableSpace.generateFrom_le fun S hS ↦ ?_
  rcases hS with ⟨ht₀, A, hA, rfl⟩ | ⟨s, u, A, _, hA, rfl⟩
  · exact (hle ⟨t₀, ht₀⟩ A hA).prod (measurableSet_singleton _)
  · exact (hle s A hA).prod
      (measurableSet_Ioc.preimage (measurable_subtype_coe (p := (· ∈ Icc t₀ T))))

/-- Restriction of `previsibleRectMeasurableSpace ℱ` to $\Omega \times [t_0, t]$ is measurable
with respect to $\mathcal{F}_t \otimes \mathcal{B}_{[t_0, t]}$ when $\mathcal{F}$ is monotone. -/
theorem measurable_restrict_time_previsibleRect {Ω : Type*} {t₀ T : ℝ}
    {ℱ : Icc t₀ T → MeasurableSpace Ω}
    (hmono : ∀ {s u : Icc t₀ T}, s ≤ u → ℱ s ≤ ℱ u) (t : Icc t₀ T) :
    @Measurable (Ω × Icc t₀ t.1) (Ω × Icc t₀ T)
      ((ℱ t).prod inferInstance) (previsibleRectMeasurableSpace ℱ)
      (fun p ↦ (p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.trans t.2.2⟩)) := by
  let _ : MeasurableSpace (Ω × Icc t₀ t.1) := (ℱ t).prod inferInstance
  unfold previsibleRectMeasurableSpace
  refine measurable_generateFrom fun S hS ↦ ?_
  rcases hS with ⟨ht₀, A, hA, rfl⟩ | ⟨s, u, A, _, hA, rfl⟩
  · have hAt : MeasurableSet[ℱ t] A := hmono (Subtype.mk_le_mk.mpr t.2.1) A hA
    have hEq : (fun p : Ω × Icc t₀ t.1 ↦
        (p.1, (⟨p.2.1, p.2.2.1, p.2.2.2.trans t.2.2⟩ : Icc t₀ T))) ⁻¹'
        (A ×ˢ ({⟨t₀, ht₀⟩} : Set (Icc t₀ T))) =
        A ×ˢ ({⟨t₀, left_mem_Icc.mpr t.2.1⟩} : Set (Icc t₀ t.1)) := by
      ext ⟨ω, v⟩; simp [Subtype.ext_iff]
    rw [hEq]
    exact hAt.prod (measurableSet_singleton _)
  · by_cases hst : s ≤ t
    · have hAt : MeasurableSet[ℱ t] A := hmono hst A hA
      have hEq : (fun p : Ω × Icc t₀ t.1 ↦
          (p.1, (⟨p.2.1, p.2.2.1, p.2.2.2.trans t.2.2⟩ : Icc t₀ T))) ⁻¹'
          (A ×ˢ (Subtype.val ⁻¹' Ioc (s : ℝ) (u : ℝ) : Set (Icc t₀ T))) =
          A ×ˢ (Subtype.val ⁻¹' Ioc (s : ℝ) (u : ℝ) : Set (Icc t₀ t.1)) := by
        ext ⟨ω, v⟩
        simp only [mem_preimage, mem_prod, mem_Ioc]
      rw [hEq]
      exact hAt.prod (measurableSet_Ioc.preimage (measurable_subtype_coe (p := (· ∈ Icc t₀ t.1))))
    · push Not at hst
      have hEq : (fun p : Ω × Icc t₀ t.1 ↦
          (p.1, (⟨p.2.1, p.2.2.1, p.2.2.2.trans t.2.2⟩ : Icc t₀ T))) ⁻¹'
          (A ×ˢ (Subtype.val ⁻¹' Ioc (s : ℝ) (u : ℝ) : Set (Icc t₀ T))) = ∅ := by
        ext ⟨ω, v⟩
        simp only [mem_preimage, mem_prod, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
        intro _ hsv
        linarith [v.2.2, Subtype.mk_lt_mk.mp hst]
      rw [hEq]
      exact MeasurableSet.empty

/-- A real-valued process $X : \Omega \times [t_0, T] \to \mathbb{R}$ is predictable if
`Function.uncurry X` is measurable with respect to `previsibleRectMeasurableSpace ℱ`. -/
def IsPredictableReal {Ω : Type*} {t₀ T : ℝ}
    (ℱ : Icc t₀ T → MeasurableSpace Ω) (X : Ω → Icc t₀ T → ℝ) : Prop :=
  @Measurable (Ω × Icc t₀ T) ℝ (previsibleRectMeasurableSpace ℱ) inferInstance
    (Function.uncurry X)

/-- Definitional unfolding of `IsPredictableReal`. -/
theorem isPredictableReal_def {Ω : Type*} {t₀ T : ℝ}
    (ℱ : Icc t₀ T → MeasurableSpace Ω) (X : Ω → Icc t₀ T → ℝ) :
    IsPredictableReal ℱ X =
      @Measurable (Ω × Icc t₀ T) ℝ (previsibleRectMeasurableSpace ℱ) inferInstance
        (Function.uncurry X) := rfl

/-- Compatibility of `previsibleRectMeasurableSpace ℱ` with Mathlib's predictable $\sigma$-algebra
`MeasureTheory.Filtration.predictable` on $[t_0, T] \times \Omega$ under `Prod.swap`. -/
theorem comap_swap_previsibleRectMeasurableSpace_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (ℱ : MeasureTheory.Filtration (Icc t₀ T) mΩ) :
    let _ : OrderBot (Icc t₀ T) := iccOrderBot ht₀T
    MeasurableSpace.comap Prod.swap (previsibleRectMeasurableSpace ℱ) ≤ ℱ.predictable := by
  let _ : OrderBot (Icc t₀ T) := iccOrderBot ht₀T
  rw [MeasurableSpace.comap_le_iff_le_map]
  unfold previsibleRectMeasurableSpace
  refine MeasurableSpace.generateFrom_le fun S hS ↦ ?_
  rcases hS with ⟨ht₀, A, hA, rfl⟩ | ⟨s, u, A, _, hA, rfl⟩
  · change MeasurableSet[ℱ.predictable] (Prod.swap ⁻¹' (A ×ˢ ({⟨t₀, ht₀⟩} : Set (Icc t₀ T))))
    have hpre : Prod.swap ⁻¹' (A ×ˢ ({⟨t₀, ht₀⟩} : Set (Icc t₀ T))) =
        ({⊥} : Set (Icc t₀ T)) ×ˢ A := by
      ext ⟨v, ω⟩
      simp only [mem_preimage, Prod.swap_prod_mk, mem_prod, mem_singleton_iff, Subtype.ext_iff]
      exact and_comm
    rw [hpre]
    exact measurableSet_predictable_singleton_bot_prod hA
  · change MeasurableSet[ℱ.predictable]
      (Prod.swap ⁻¹' (A ×ˢ (Subtype.val ⁻¹' Ioc (s : ℝ) (u : ℝ) : Set (Icc t₀ T))))
    have hpre : Prod.swap ⁻¹'
        (A ×ˢ (Subtype.val ⁻¹' Ioc (s : ℝ) (u : ℝ) : Set (Icc t₀ T))) =
        Set.Ioc s u ×ˢ A := by
      ext ⟨v, ω⟩
      simp only [mem_preimage, Prod.swap_prod_mk, mem_prod, mem_Ioc]
      tauto
    rw [hpre]
    exact measurableSet_predictable_Ioc_prod s u hA

/-- Every `IsPredictableReal` process on $[t_0, T]$ is measurable with respect to Mathlib's
predictable $\sigma$-algebra `ℱ.predictable` on $[t_0, T] \times \Omega$ under `Prod.swap`. -/
theorem IsPredictableReal.measurable_swap_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {ℱ : MeasureTheory.Filtration (Icc t₀ T) mΩ}
    {X : Ω → Icc t₀ T → ℝ} (hX : IsPredictableReal ℱ X) :
    let _ : OrderBot (Icc t₀ T) := iccOrderBot ht₀T
    @Measurable (Icc t₀ T × Ω) ℝ ℱ.predictable inferInstance
      (fun p : Icc t₀ T × Ω ↦ X p.2 p.1) := by
  let _ : OrderBot (Icc t₀ T) := iccOrderBot ht₀T
  have hswap : @Measurable (Icc t₀ T × Ω) (Ω × Icc t₀ T)
      ℱ.predictable (previsibleRectMeasurableSpace ℱ) Prod.swap :=
    measurable_iff_comap_le.mpr (comap_swap_previsibleRectMeasurableSpace_le ht₀T ℱ)
  exact hX.comp hswap

/-- **Proposition 3.3 (part 1)**: Every predictable real-valued process is jointly
$(\mathcal{F} \otimes \mathcal{B}_{[t_0, T]}, \mathcal{B}_{\mathbb{R}})$-measurable. -/
theorem IsPredictableReal.measurable_uncurry {Ω : Type*} {mΩ : MeasurableSpace Ω} {t₀ T : ℝ}
    {ℱ : Icc t₀ T → MeasurableSpace Ω} (hle : ∀ t : Icc t₀ T, ℱ t ≤ mΩ)
    {X : Ω → Icc t₀ T → ℝ} (hX : IsPredictableReal ℱ X) :
    @Measurable (Ω × Icc t₀ T) ℝ (mΩ.prod inferInstance) inferInstance (Function.uncurry X) :=
  hX.mono (previsibleRectMeasurableSpace_le_prod hle) le_rfl

/-- **Proposition 3.3 (part 2)**: For every $\omega \in \Omega$, the trajectory $X(\omega, \cdot)$
of a predictable real-valued process is Borel measurable on $[t_0, T]$. -/
theorem IsPredictableReal.measurable_section {Ω : Type*} {mΩ : MeasurableSpace Ω} {t₀ T : ℝ}
    {ℱ : Icc t₀ T → MeasurableSpace Ω} (hle : ∀ t : Icc t₀ T, ℱ t ≤ mΩ)
    {X : Ω → Icc t₀ T → ℝ} (hX : IsPredictableReal ℱ X) (ω : Ω) :
    Measurable (X ω) :=
  (hX.measurable_uncurry hle).of_uncurry_left

end RealPredictable

/-! ### Standing continuous-time model assumptions `(A-0)` through `(A-6)` -/

section ModelStructure

/-- **Dunford–Schwartz Lemma II.3.16**: a real normed space whose strong dual `StrongDual ℝ E`
is separable is itself separable. -/
theorem separableSpace_of_separableSpace_strongDual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] :
    TopologicalSpace.SeparableSpace E := by
  classical
  rcases subsingleton_or_nontrivial E with _ | _
  · exact ⟨⟨{0}, Set.countable_singleton 0, fun x ↦ by
      rw [Subsingleton.elim x 0]; exact subset_closure (mem_singleton 0)⟩⟩
  obtain ⟨f, hf_dense⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ E)
  let P : ℕ → ℕ → Prop := fun n m ↦
    ∃ x : E, ‖x‖ ≤ 1 ∧ ‖f n‖ - 1 / ((m : ℝ) + 1) ≤ f n x
  have hP : ∀ n m, P n m := fun n m ↦ by
    by_cases hfn : ‖f n‖ = 0
    · exact ⟨0, by simp, by
        rw [hfn, map_zero, zero_sub, Left.neg_nonpos_iff]; positivity⟩
    · by_contra hall
      dsimp only [P] at hall
      push Not at hall
      have hbound : ‖f n‖ ≤ max 0 (‖f n‖ - 1 / ((m : ℝ) + 1)) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (le_max_left _ _) fun x ↦ ?_
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have hpos : f n (‖x‖⁻¹ • x) < ‖f n‖ - 1 / ((m : ℝ) + 1) :=
            hall _ (by
              rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hxpos.ne'])
          have hneg : f n (‖x‖⁻¹ • (-x)) < ‖f n‖ - 1 / ((m : ℝ) + 1) :=
            hall _ (by rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_inv, abs_norm,
              inv_mul_cancel₀ hxpos.ne'])
          rw [map_smul, smul_eq_mul, inv_mul_lt_iff₀ hxpos] at hpos hneg
          rw [map_neg] at hneg
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by nlinarith [le_max_right (0 : ℝ) (‖f n‖ - 1 / ((m : ℝ) + 1))],
            by nlinarith [le_max_right (0 : ℝ) (‖f n‖ - 1 / ((m : ℝ) + 1))]⟩
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hpos_norm : 0 < ‖f n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfn)
      rcases max_cases (0 : ℝ) (‖f n‖ - 1 / ((m : ℝ) + 1)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · have : ‖f n‖ ≤ 0 := hmax ▸ hbound
        linarith
      · linarith [hmax ▸ hbound]
  let xnm : ℕ × ℕ → E := fun p ↦ Classical.choose (hP p.1 p.2)
  have hxnm_norm : ∀ p : ℕ × ℕ, ‖xnm p‖ ≤ 1 := fun p ↦ (Classical.choose_spec (hP p.1 p.2)).1
  have hxnm_val : ∀ p : ℕ × ℕ, ‖f p.1‖ - 1 / ((p.2 : ℝ) + 1) ≤ f p.1 (xnm p) :=
    fun p ↦ (Classical.choose_spec (hP p.1 p.2)).2
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range xnm)
  have hS_dense : Dense (S : Set E) := by
    intro y
    by_contra hy
    obtain ⟨ψ, u, hψS, hψy⟩ := geometric_hahn_banach_closed_point
      S.topologicalClosure.convex S.isClosed_topologicalClosure hy
    have hu0 : 0 < u := by simpa using hψS 0 S.topologicalClosure.zero_mem
    have hψ_zero : ∀ z ∈ S.topologicalClosure, ψ z = 0 := fun z hz ↦ by
      by_contra hne
      have hlt := hψS (((u + 1) / ψ z) • z) (S.topologicalClosure.smul_mem _ hz)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
      linarith
    have hψ_ne : ψ ≠ 0 := by rintro rfl; simp at hψy; linarith
    have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ_ne
    let g : StrongDual ℝ E := ‖ψ‖⁻¹ • ψ
    have hg_norm : ‖g‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hψ_pos.ne']
    have hg_zero : ∀ z ∈ S.topologicalClosure, g z = 0 := fun z hz ↦ by
      simp [g, hψ_zero z hz]
    obtain ⟨n, hn⟩ := hf_dense.exists_dist_lt g (by norm_num : (0 : ℝ) < 1 / 4)
    rw [dist_eq_norm, norm_sub_rev] at hn
    have hfn_gt : 3 / 4 < ‖f n‖ := by
      have htri : ‖g‖ ≤ ‖f n - g‖ + ‖f n‖ := by
        calc ‖g‖ = ‖f n - (f n - g)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖f n‖ + ‖f n - g‖ := norm_sub_le _ _
          _ = ‖f n - g‖ + ‖f n‖ := add_comm _ _
      linarith
    have hmem_S : xnm (n, 4) ∈ S.topologicalClosure :=
      S.le_topologicalClosure (Submodule.subset_span ⟨(n, 4), rfl⟩)
    have hval_le : f n (xnm (n, 4)) ≤ 1 / 4 := by
      have heq : f n (xnm (n, 4)) = (f n - g) (xnm (n, 4)) := by
        simp [hg_zero _ hmem_S]
      rw [heq]
      calc (f n - g) (xnm (n, 4)) ≤ ‖(f n - g) (xnm (n, 4))‖ := le_abs_self _
        _ ≤ ‖f n - g‖ * ‖xnm (n, 4)‖ := (f n - g).le_opNorm _
        _ ≤ (1 / 4) * 1 :=
          mul_le_mul hn.le (hxnm_norm (n, 4)) (norm_nonneg _) (by norm_num)
        _ = 1 / 4 := mul_one _
    have hval_ge : 3 / 4 - 1 / 5 < f n (xnm (n, 4)) := by
      have h4 := hxnm_val (n, 4)
      push_cast at h4
      linarith
    linarith
  let φ : List (ℕ × ℕ × ℚ) → E := fun l ↦ (l.map fun t ↦ (t.2.2 : ℝ) • xnm (t.1, t.2.1)).sum
  refine ⟨⟨Set.range φ, Set.countable_range φ, ?_⟩⟩
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z, hzS, hzy⟩ := Metric.mem_closure_iff.mp (hS_dense y) (ε / 2) (half_pos hε)
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hzS
  obtain ⟨c, rfl⟩ := hzS
  let s : Finset (ℕ × ℕ) := c.support
  have happrox : ∀ p : ℕ × ℕ, ∃ q : ℚ, |(c p : ℝ) - (q : ℝ)| <
      (ε / 2) / ((s.card : ℝ) + 1) := fun p ↦ by
    have hδ : 0 < (ε / 2) / ((s.card : ℝ) + 1) := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c p - (ε / 2) / ((s.card : ℝ) + 1) < c p by
      linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using happrox
  let l : List (ℕ × ℕ × ℚ) := s.toList.map fun p ↦ (p.1, p.2, q p)
  refine ⟨φ l, ⟨l, rfl⟩, ?_⟩
  have hsum_eq : φ l = ∑ p ∈ s, (q p : ℝ) • xnm p := by
    dsimp only [φ, l]
    rw [List.map_map]
    exact Finset.sum_map_toList s fun p ↦ (q p : ℝ) • xnm p
  have hdiff_le : dist (c.sum fun p v ↦ v • xnm p) (φ l) ≤
      ∑ p ∈ s, |(c p : ℝ) - (q p : ℝ)| := by
    change dist (∑ p ∈ s, c p • xnm p) (φ l) ≤ _
    rw [hsum_eq, dist_eq_norm, ← Finset.sum_sub_distrib]
    refine (norm_sum_le s _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hxnm_norm p)
  have hsum_lt : (∑ p ∈ s, |(c p : ℝ) - (q p : ℝ)|) < ε / 2 := by
    calc (∑ p ∈ s, |(c p : ℝ) - (q p : ℝ)|)
        ≤ ∑ _p ∈ s, (ε / 2) / ((s.card : ℝ) + 1) := Finset.sum_le_sum fun p _ ↦ (hq p).le
      _ = (s.card : ℝ) * ((ε / 2) / ((s.card : ℝ) + 1)) := by simp
      _ < ε / 2 := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [half_pos hε]
  rw [dist_comm]
  calc dist (φ l) y
      ≤ dist (φ l) (c.sum fun p v ↦ v • xnm p) + dist (c.sum fun p v ↦ v • xnm p) y :=
        dist_triangle _ _ _
    _ = dist (c.sum fun p v ↦ v • xnm p) (φ l) + dist y (c.sum fun p v ↦ v • xnm p) := by
        rw [dist_comm (φ l) _, dist_comm _ y]
    _ < ε / 2 + ε / 2 := add_lt_add (hdiff_le.trans_lt hsum_lt) hzy
    _ = ε := add_halves ε

/-- Complete package of standing model assumptions `(A-0)` through `(A-6)` for the
continuous-time birth-and-growth process on a reflexive Banach space $E$ with separable dual over
time interval $[t_0, T]$. -/
structure BirthGrowthModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Ω : Type*) (t₀ T : ℝ) where
  /-- Ambient $\sigma$-algebra $\mathcal{F}$ on $\Omega$. -/
  mΩ : MeasurableSpace Ω
  /-- Filtration $\{\mathcal{F}_t\}_{t \in [t_0, T]}$. -/
  ℱ : MeasureTheory.Filtration (Icc t₀ T) mΩ
  /-- Ambient probability measure $\mathbb{P}$. -/
  P : Measure Ω
  /-- `(A-0)` Non-degenerate time observation interval $t_0 \le T$. -/
  t₀_le_T : t₀ ≤ T
  /-- `(A-0)` Reflexivity of the ambient Banach space $E$. -/
  refl_E : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)
  /-- `(A-0)` Separability of the strong dual space $E^*$. -/
  sep_dual : TopologicalSpace.SeparableSpace (StrongDual ℝ E)
  /-- `(A-0)` Ambient probability measure condition. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- `(A-0)` Completeness of the ambient probability space $(\Omega, \mathcal{F}, \mathbb{P})$. -/
  isComplete : @Measure.IsComplete Ω mΩ P
  /-- `(A-0)` Usual conditions (right-continuity and $P$-null sets in $\mathcal{F}_{t_0}$) of the
  filtered probability space. -/
  usual : @PaperLib.MeasureTheory.Filtration.SatisfiesUsualConditions (Icc t₀ T) Ω _
    (iccOrderBot t₀_le_T) mΩ ℱ P
  /-- Nucleation process $B : \Omega \times [t_0, T] \to \mathbb{F}(E)$. -/
  B : Ω → Icc t₀ T → NonemptyCloseds E
  /-- `(A-1)` Adaptedness of the nucleation process $B_t$ to $\mathcal{F}_t$. -/
  B_adapted : IsAdaptedSetProcess ℱ B
  /-- `(A-2)` Monotonicity $B_s \subseteq B_t$ for $s \le t$. -/
  B_mono : ∀ (ω : Ω) {s t : Icc t₀ T}, s ≤ t → B ω s ≤ B ω t
  /-- Growth process $G : \Omega \times [t_0, T] \to \mathbb{F}(E)$. -/
  G : Ω → Icc t₀ T → NonemptyCloseds E
  /-- `(A-3)` Origin membership $0 \in G(\omega, t)$ for all $(\omega, t)$. -/
  zero_mem_G : ∀ (ω : Ω) (t : Icc t₀ T), (0 : E) ∈ (G ω t : Set E)
  /-- `(A-4)` Convexity of $G(\omega, t)$ for all $(\omega, t)$. -/
  G_convex : ∀ (ω : Ω) (t : Icc t₀ T), Convex ℝ (G ω t : Set E)
  /-- `(A-5)` Uniform bounding set $K \in \mathbb{F}_b(E)$. -/
  boundSet : NonemptyCloseds E
  /-- `(A-5)` Boundedness of $K$. -/
  isBounded_boundSet : Bornology.IsBounded (boundSet : Set E)
  /-- `(A-5)` Uniform inclusion $G(\omega, t) \subseteq K$ for all $(\omega, t)$. -/
  G_le_boundSet : ∀ (ω : Ω) (t : Icc t₀ T), G ω t ≤ boundSet
  /-- `(A-6)` Previsible measurability of $G$ on $\Omega \times [t_0, T]$. -/
  G_previsible : @Measurable (Ω × Icc t₀ T) (NonemptyCloseds E)
    (previsibleRectMeasurableSpace ℱ) (effrosMeasurableSpace E) (Function.uncurry G)

/-- Separability of the Banach space $E$ deduced from separability of its dual $E^*$
(Assumption `(A-0)`). -/
theorem BirthGrowthModel.separableSpace_E {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Type*} {t₀ T : ℝ} (M : BirthGrowthModel E Ω t₀ T) :
    TopologicalSpace.SeparableSpace E :=
  @separableSpace_of_separableSpace_strongDual E _ _ M.sep_dual

/-- Boundedness of every value $G(\omega, t)$ deduced from `(A-5)`. -/
theorem BirthGrowthModel.isBounded_G {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Type*} {t₀ T : ℝ} (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) (t : Icc t₀ T) : Bornology.IsBounded (M.G ω t : Set E) :=
  M.isBounded_boundSet.subset (M.G_le_boundSet ω t)

/-- Uniform Hausdorff norm bound $\|G(\omega, t)\|_h \le \|K\|_h$ deduced from `(A-5)`. -/
theorem BirthGrowthModel.hausdorffNorm_G_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Type*} {t₀ T : ℝ} (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) (t : Icc t₀ T) : hausdorffNorm (M.G ω t : Set E) ≤ hausdorffNorm (M.boundSet : Set E) :=
  hausdorffNorm_mono (M.G_le_boundSet ω t) M.isBounded_boundSet

end ModelStructure

end Papers.arxiv_0805_3912
