module

/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

Formalization of:
Scott Morrison, Emily Peters, Noah Snyder,
"Skein theory for the D_{2n} planar algebras",
arXiv:0808.0764v4 (2008), licensed under CC BY 3.0.
-/

public import Papers.arxiv_0808_0764.SkeinTheory

/-!
# Section 3.2 Corollaries: At Most One `S`, Closed Diagram Evaluation, and Sphericality

This module proves the three corollaries of Theorem 3.2 (`d2nPA_pullover`, `d2nPA_pullunder`)
from Section 3.2 of Morrison, Peters, and Snyder (2008):

1. **Corollary 3.3 (`cor:atmost1S`)**: Every diagram in `D2nPA n hn` is a linear combination of
   diagrams with at most one `S` box (`d2nPA_at_most_one_S`).
2. **Corollary 3.4 (`cor:evaluation`)**: Every closed diagram in `(D2nPA n hn).Hom 0 0` is a
   scalar multiple of the empty diagram `id 0` (`d2nPA_closed_eq_smul`).
3. **Corollary 3.5 (`cor:spherical`)**: `D2nPA n hn` is spherical (`d2nPA_isSpherical`).

Our proof uses an inductive cup-after-cap normal form `IsTLNormalGen` / `tlNormal` for
Temperley-Lieb diagrams inside any unshaded planar algebra with a circle value `δ`.
-/

namespace Papers.arxiv_0808_0764

public section

/-! ### Cup-after-cap normal form for Temperley-Lieb diagrams -/

namespace UnshadedPlanarAlgebra

/-- Inductive generators for Temperley-Lieb diagrams in cup-after-cap normal form:
starting from an identity `P.id a`, prepend caps on the domain side (`preCap`) and
append cups on the codomain side (`postCup`). -/
inductive IsTLNormalGen (P : UnshadedPlanarAlgebra) : ∀ {a b : ℕ}, P.Hom a b → Prop
  | id (a : ℕ) : IsTLNormalGen P (P.id a)
  | preCap {a' a b : ℕ} (i r : ℕ) (h₁ : i + 2 + r = a') (h₂ : i + 0 + r = a)
      {g : P.Hom a b} (hg : IsTLNormalGen P g) :
      IsTLNormalGen P (P.comp (P.atPos i P.cap r h₁ h₂) g)
  | postCup {a b b' : ℕ} (j r : ℕ) (h₁ : j + 0 + r = b) (h₂ : j + 2 + r = b')
      {f : P.Hom a b} (hf : IsTLNormalGen P f) :
      IsTLNormalGen P (P.comp f (P.atPos j P.cup r h₁ h₂))

/-- The `ℂ`-submodule of `P.Hom a b` spanned by cup-after-cap Temperley-Lieb normal forms. -/
def tlNormal (P : UnshadedPlanarAlgebra) (a b : ℕ) : Submodule ℂ (P.Hom a b) :=
  Submodule.span ℂ { f | IsTLNormalGen P f }

lemma tlNormal_induction {P : UnshadedPlanarAlgebra} {a b : ℕ}
    {motive : P.Hom a b → Prop}
    (gen : ∀ {f : P.Hom a b}, IsTLNormalGen P f → motive f)
    (zero : motive 0)
    (add : ∀ {x y : P.Hom a b}, motive x → motive y → motive (x + y))
    (smul : ∀ (c : ℂ) {x : P.Hom a b}, motive x → motive (c • x))
    {t : P.Hom a b} (ht : t ∈ P.tlNormal a b) : motive t :=
  Submodule.span_induction (fun _ hf ↦ gen hf) zero (fun _ _ _ _ hx hy ↦ add hx hy)
    (fun c _ _ hx ↦ smul c hx) ht

variable (P : UnshadedPlanarAlgebra)

lemma gen_mem_tlNormal {a b : ℕ} {f : P.Hom a b} (hf : IsTLNormalGen P f) :
    f ∈ P.tlNormal a b :=
  Submodule.subset_span hf

lemma id_mem_tlNormal (a : ℕ) : P.id a ∈ P.tlNormal a a :=
  P.gen_mem_tlNormal (.id a)

lemma cap_mem_tlNormal : P.cap ∈ P.tlNormal 2 0 := by
  have h : IsTLNormalGen P
      (P.comp (P.atPos 0 P.cap 0 (by omega : 0 + 2 + 0 = 2) (by omega : 0 + 0 + 0 = 0))
        (P.id 0)) :=
    .preCap 0 0 (by omega) (by omega) (.id 0)
  rw [P.comp_id, P.atPos_zero_zero] at h
  exact P.gen_mem_tlNormal h

lemma cup_mem_tlNormal : P.cup ∈ P.tlNormal 0 2 := by
  have h : IsTLNormalGen P
      (P.comp (P.id 0)
        (P.atPos 0 P.cup 0 (by omega : 0 + 0 + 0 = 0) (by omega : 0 + 2 + 0 = 2))) :=
    .postCup 0 0 (by omega) (by omega) (.id 0)
  rw [P.id_comp, P.atPos_zero_zero] at h
  exact P.gen_mem_tlNormal h

lemma castHom_mem_tlNormal {a b a' b' : ℕ} (ha : a = a') (hb : b = b') {f : P.Hom a b}
    (hf : f ∈ P.tlNormal a b) : P.castHom ha hb f ∈ P.tlNormal a' b' := by
  subst ha; subst hb; simpa only [P.castHom_rfl] using hf

lemma atPos_cap_comp_mem_tlNormal {a' a b : ℕ} (i r : ℕ) (h₁ : i + 2 + r = a')
    (h₂ : i + 0 + r = a) {g : P.Hom a b} (hg : g ∈ P.tlNormal a b) :
    P.comp (P.atPos i P.cap r h₁ h₂) g ∈ P.tlNormal a' b := by
  refine Submodule.span_induction (p := fun g _ ↦ P.comp (P.atPos i P.cap r h₁ h₂) g ∈
    P.tlNormal a' b) ?_ ?_ ?_ ?_ hg
  · intro g hg; exact P.gen_mem_tlNormal (.preCap i r h₁ h₂ hg)
  · rw [P.comp_zero_right]; exact Submodule.zero_mem _
  · intro g₁ g₂ _ _ ih₁ ih₂; rw [P.comp_add_right]; exact Submodule.add_mem _ ih₁ ih₂
  · intro c g _ ih; rw [P.comp_smul_right]; exact Submodule.smul_mem _ c ih

lemma comp_atPos_cup_mem_tlNormal {a b b' : ℕ} (j r : ℕ) (h₁ : j + 0 + r = b)
    (h₂ : j + 2 + r = b') {f : P.Hom a b} (hf : f ∈ P.tlNormal a b) :
    P.comp f (P.atPos j P.cup r h₁ h₂) ∈ P.tlNormal a b' := by
  refine Submodule.span_induction (p := fun f _ ↦ P.comp f (P.atPos j P.cup r h₁ h₂) ∈
    P.tlNormal a b') ?_ ?_ ?_ ?_ hf
  · intro f hf; exact P.gen_mem_tlNormal (.postCup j r h₁ h₂ hf)
  · rw [P.comp_zero_left]; exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ ih₁ ih₂; rw [P.comp_add_left]; exact Submodule.add_mem _ ih₁ ih₂
  · intro c f _ ih; rw [P.comp_smul_left]; exact Submodule.smul_mem _ c ih

lemma atPos_gen_isTLNormalGen (l : ℕ) {a b : ℕ} {f : P.Hom a b} (hf : IsTLNormalGen P f)
    (r : ℕ) {m₁ m₂ : ℕ} (h₁ : l + a + r = m₁) (h₂ : l + b + r = m₂) :
    IsTLNormalGen P (P.atPos l f r h₁ h₂) := by
  induction hf generalizing l r m₁ m₂ with
  | id a =>
    have hm : m₁ = m₂ := by omega
    subst hm
    rw [P.atPos_id]
    exact .id m₁
  | @preCap a' a₀ b i r' h₁' h₂' g hg ih =>
    rw [← P.atPos_comp l (P.atPos i P.cap r' h₁' h₂') g r h₁
        (by omega : l + a₀ + r = l + a₀ + r) h₂,
      P.atPos_atPos]
    exact .preCap (l + i) (r' + r) (by omega) (by omega) (ih l r (by omega) h₂)
  | @postCup a b₀ b' j r' h₁' h₂' f' hf' ih =>
    rw [← P.atPos_comp l f' (P.atPos j P.cup r' h₁' h₂') r h₁
        (by omega : l + b₀ + r = l + b₀ + r) h₂,
      P.atPos_atPos]
    exact .postCup (l + j) (r' + r) (by omega) (by omega) (ih l r h₁ (by omega))

lemma atPos_mem_tlNormal (l : ℕ) {a b : ℕ} {f : P.Hom a b} (hf : f ∈ P.tlNormal a b) (r : ℕ)
    {m₁ m₂ : ℕ} (h₁ : l + a + r = m₁) (h₂ : l + b + r = m₂) :
    P.atPos l f r h₁ h₂ ∈ P.tlNormal m₁ m₂ := by
  refine Submodule.span_induction
    (p := fun f _ ↦ P.atPos l f r h₁ h₂ ∈ P.tlNormal m₁ m₂) ?_ ?_ ?_ ?_ hf
  · intro f hf; exact P.gen_mem_tlNormal (P.atPos_gen_isTLNormalGen l hf r h₁ h₂)
  · rw [P.atPos_zero]; exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ ih₁ ih₂; rw [P.atPos_add]; exact Submodule.add_mem _ ih₁ ih₂
  · intro c f _ ih; rw [P.atPos_smul]; exact Submodule.smul_mem _ c ih

private lemma skCor_comp_postCup_tlNormal {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0)
    {a₀ b₀ j r₁ : ℕ} {h₁ : j + 0 + r₁ = b₀} {f' : P.Hom a₀ b₀} (hf' : IsTLNormalGen P f')
    {b₁' c₀ : ℕ} {g₁ : P.Hom b₁' c₀} (hg₁ : IsTLNormalGen P g₁) (h₂' : j + 2 + r₁ = b₁')
    (ihb' : ∀ m < b₁', ∀ {a c : ℕ} {f : P.Hom a m} {g : P.Hom m c},
      f ∈ P.tlNormal a m → g ∈ P.tlNormal m c → P.comp f g ∈ P.tlNormal a c) :
    P.comp (P.comp f' (P.atPos j P.cup r₁ h₁ h₂')) g₁ ∈ P.tlNormal a₀ c₀ := by
  induction hg₁ with
  | id _ =>
    rw [P.comp_id]; exact P.gen_mem_tlNormal (.postCup j r₁ h₁ h₂' hf')
  | postCup j' r' h₁' h₂'' hg' ihg =>
    rw [← P.comp_assoc]
    exact P.comp_atPos_cup_mem_tlNormal j' r' h₁' h₂'' (ihg h₂' ihb')
  | @preCap a' b₃ c₀ i r₂ h₃ h₄ g' hg' _ =>
    rw [P.comp_assoc, ← P.comp_assoc (P.atPos j P.cup r₁ h₁ h₂')]
    have hlt : b₀ < a' := by omega
    have hbb : b₃ = b₀ := by omega
    subst hbb
    by_cases hij : i = j
    · subst hij
      have hmid : P.comp (P.atPos i P.cup r₁ h₁ h₂') (P.atPos i P.cap r₂ h₃ h₄) =
          δ • P.id b₃ := by
        have hcc := P.atPos_cup_cap hδ i r₁ b₃ h₁
        have ha' : a' = b₃ + 2 := by omega
        subst ha'
        rw [← hcc, P.atPos_congr_lr rfl (by omega : r₂ = r₁)]
      rw [hmid, P.comp_smul_left, P.id_comp, P.comp_smul_right]
      exact Submodule.smul_mem _ δ
        (ihb' b₃ hlt (P.gen_mem_tlNormal hf') (P.gen_mem_tlNormal hg'))
    · by_cases hij1 : i = j + 1
      · subst hij1
        have hmid : P.comp (P.atPos j P.cup r₁ h₁ h₂')
            (P.atPos (j + 1) P.cap r₂ h₃ h₄) = P.id b₃ := by
          have hz := P.atPos_zig_left j r₂ b₃ (by omega : j + 1 + r₂ = b₃)
          have ha' : a' = b₃ + 2 := by omega
          subst ha'
          rw [← hz, P.atPos_congr_lr rfl (by omega : r₁ = r₂ + 1)]
        rw [hmid, P.id_comp]
        exact ihb' b₃ hlt (P.gen_mem_tlNormal hf') (P.gen_mem_tlNormal hg')
      · by_cases hji1 : j = i + 1
        · subst hji1
          have hmid : P.comp (P.atPos (i + 1) P.cup r₁ h₁ h₂')
              (P.atPos i P.cap r₂ h₃ h₄) = P.id b₃ := by
            have hz := P.atPos_zig_right i r₁ b₃ (by omega : i + 1 + r₁ = b₃)
            have ha' : a' = b₃ + 2 := by omega
            subst ha'
            rw [← hz, P.atPos_congr_lr rfl (by omega : r₂ = r₁ + 1)]
          rw [hmid, P.id_comp]
          exact ihb' b₃ hlt (P.gen_mem_tlNormal hf') (P.gen_mem_tlNormal hg')
        · rcases lt_or_gt_of_ne hij with hlt_ij | hgt_ij
          · set m := j - (i + 2)
            have hc := P.atPos_comm i P.cap m P.cup r₁
              (by omega : i + 2 + (m + 0 + r₁) = b₃)
              (by omega : i + 0 + (m + 0 + r₁) = b₃ - 2)
              (by omega : i + 2 + m + 2 + r₁ = a')
              (by omega : i + 0 + m + 2 + r₁ = b₃)
            rw [P.atPos_congr_lr rfl (by omega : m + 0 + r₁ = r₂ - 2),
              P.atPos_congr_lr (by omega : i + 0 + m = j - 2) rfl,
              P.atPos_congr_lr (by omega : i + 2 + m = j) rfl,
              P.atPos_congr_lr rfl (by omega : m + 2 + r₁ = r₂)] at hc
            rw [← hc, P.comp_assoc (P.atPos i P.cap (r₂ - 2) _ _),
              ← P.comp_assoc f']
            have h1 : P.comp f' (P.atPos i P.cap (r₂ - 2)
                  (by omega : i + 2 + (r₂ - 2) = b₃)
                  (by omega : i + 0 + (r₂ - 2) = b₃ - 2)) ∈
                P.tlNormal a₀ (b₃ - 2) :=
              ihb' b₃ hlt (P.gen_mem_tlNormal hf')
                (P.atPos_mem_tlNormal i P.cap_mem_tlNormal (r₂ - 2) (by omega) (by omega))
            have h2 : P.comp (P.atPos (j - 2) P.cup r₁
                  (by omega : j - 2 + 0 + r₁ = b₃ - 2)
                  (by omega : j - 2 + 2 + r₁ = b₃)) g' ∈
                P.tlNormal (b₃ - 2) c₀ :=
              ihb' b₃ hlt
                (P.atPos_mem_tlNormal (j - 2) P.cup_mem_tlNormal r₁ (by omega) (by omega))
                (P.gen_mem_tlNormal hg')
            exact ihb' (b₃ - 2) (by omega) h1 h2
          · set m := i - (j + 2)
            have hc := P.atPos_comm j P.cup m P.cap r₂
              (by omega : j + 0 + (m + 2 + r₂) = b₃)
              (by omega : j + 2 + (m + 2 + r₂) = a')
              (by omega : j + 0 + m + 0 + r₂ = b₃ - 2)
              (by omega : j + 2 + m + 0 + r₂ = b₃)
            rw [P.atPos_congr_lr rfl (by omega : m + 2 + r₂ = r₁),
              P.atPos_congr_lr (by omega : j + 2 + m = i) rfl,
              P.atPos_congr_lr (by omega : j + 0 + m = i - 2) rfl,
              P.atPos_congr_lr rfl (by omega : m + 0 + r₂ = r₁ - 2)] at hc
            rw [hc, P.comp_assoc (P.atPos (i - 2) P.cap r₂ _ _),
              ← P.comp_assoc f']
            have h1 : P.comp f' (P.atPos (i - 2) P.cap r₂
                  (by omega : i - 2 + 2 + r₂ = b₃)
                  (by omega : i - 2 + 0 + r₂ = b₃ - 2)) ∈
                P.tlNormal a₀ (b₃ - 2) :=
              ihb' b₃ hlt (P.gen_mem_tlNormal hf')
                (P.atPos_mem_tlNormal (i - 2) P.cap_mem_tlNormal r₂ (by omega) (by omega))
            have h2 : P.comp (P.atPos j P.cup (r₁ - 2)
                  (by omega : j + 0 + (r₁ - 2) = b₃ - 2)
                  (by omega : j + 2 + (r₁ - 2) = b₃)) g' ∈
                P.tlNormal (b₃ - 2) c₀ :=
              ihb' b₃ hlt
                (P.atPos_mem_tlNormal j P.cup_mem_tlNormal (r₁ - 2) (by omega) (by omega))
                (P.gen_mem_tlNormal hg')
            exact ihb' (b₃ - 2) (by omega) h1 h2

/-- Composition of two Temperley-Lieb normal-form diagrams stays in `tlNormal`, provided
a closed loop evaluates to a scalar `δ • id 0`. -/
lemma comp_mem_tlNormal {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0) :
    ∀ {b a c : ℕ} {f : P.Hom a b} {g : P.Hom b c},
      f ∈ P.tlNormal a b → g ∈ P.tlNormal b c → P.comp f g ∈ P.tlNormal a c := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ihb =>
    intro a c f g hf hg
    refine Submodule.span_induction
      (p := fun f _ ↦ P.comp f g ∈ P.tlNormal a c) ?_ ?_ ?_ ?_ hf
    · intro f₀ hfgen
      refine Submodule.span_induction
        (p := fun g _ ↦ P.comp f₀ g ∈ P.tlNormal a c) ?_ ?_ ?_ ?_ hg
      · intro g₀ hggen
        clear hf hg f g
        revert ihb g₀ hggen
        induction hfgen with
        | id _ =>
          intro _ _ hggen; rw [P.id_comp]; exact P.gen_mem_tlNormal hggen
        | preCap i r h₁ h₂ hf' ihf =>
          intro ihb g₀ hggen; rw [P.comp_assoc]
          exact P.atPos_cap_comp_mem_tlNormal i r h₁ h₂ (ihf ihb g₀ hggen)
        | @postCup a₀ b₀ b₁ j r₁ h₁ h₂ f' hf' _ =>
          intro ihb g₀ hggen
          exact P.skCor_comp_postCup_tlNormal hδ hf' hggen h₂ ihb
      · rw [P.comp_zero_right]; exact Submodule.zero_mem _
      · intro g₁ g₂ _ _ ih₁ ih₂; rw [P.comp_add_right]; exact Submodule.add_mem _ ih₁ ih₂
      · intro r g _ ih; rw [P.comp_smul_right]; exact Submodule.smul_mem _ r ih
    · rw [P.comp_zero_left]; exact Submodule.zero_mem _
    · intro f₁ f₂ _ _ ih₁ ih₂; rw [P.comp_add_left]; exact Submodule.add_mem _ ih₁ ih₂
    · intro r f _ ih; rw [P.comp_smul_left]; exact Submodule.smul_mem _ r ih

lemma tensor_mem_tlNormal {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0)
    {a₁ b₁ a₂ b₂ : ℕ} {f : P.Hom a₁ b₁} {g : P.Hom a₂ b₂}
    (hf : f ∈ P.tlNormal a₁ b₁) (hg : g ∈ P.tlNormal a₂ b₂) :
    P.tensor f g ∈ P.tlNormal (a₁ + a₂) (b₁ + b₂) := by
  rw [P.tensor_eq_comp_atPos f g]
  exact P.comp_mem_tlNormal hδ
    (P.atPos_mem_tlNormal 0 hf a₂ (by omega) (by omega))
    (P.atPos_mem_tlNormal b₁ hg 0 (by omega) (by omega))

lemma nestedCup_mem_tlNormal {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0) :
    ∀ k : ℕ, P.nestedCup k ∈ P.tlNormal 0 (k + k)
  | 0 => by rw [P.nestedCup_zero]; exact P.id_mem_tlNormal 0
  | k + 1 => by
    rw [P.nestedCup_succ k]
    exact P.comp_mem_tlNormal hδ (nestedCup_mem_tlNormal hδ k)
      (P.atPos_mem_tlNormal k P.cup_mem_tlNormal k (by omega) (by omega))

lemma nestedCap_mem_tlNormal {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0) :
    ∀ k : ℕ, P.nestedCap k ∈ P.tlNormal (k + k) 0
  | 0 => by rw [P.nestedCap_zero]; exact P.id_mem_tlNormal 0
  | k + 1 => by
    rw [P.nestedCap_succ k]
    exact P.comp_mem_tlNormal hδ
      (P.atPos_mem_tlNormal k P.cap_mem_tlNormal k (by omega) (by omega))
      (nestedCap_mem_tlNormal hδ k)

lemma unbendRight_mem_tlNormal {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0)
    (a b : ℕ) {f : P.Hom b a} (hf : f ∈ P.tlNormal b a) :
    P.unbendRight a b f ∈ P.tlNormal 0 (a + b) := by
  rw [P.unbendRight_def]
  exact P.comp_mem_tlNormal hδ (P.nestedCup_mem_tlNormal hδ b)
    (P.atPos_mem_tlNormal 0 hf b (by omega) (by omega))

lemma eAt_mem_tlNormal {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0)
    (m i : ℕ) (hi : i + 1 < m) : P.eAt m i hi ∈ P.tlNormal m m := by
  rw [P.eAt_def]
  exact P.atPos_mem_tlNormal i
    (P.comp_mem_tlNormal hδ P.cap_mem_tlNormal P.cup_mem_tlNormal)
    (m - i - 2) (by omega) (by omega)

lemma jwPA_mem_tlNormal {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0) (n : ℕ) :
    ∀ m : ℕ, P.jwPA n m ∈ P.tlNormal m m
  | 0 => by rw [P.jwPA_zero]; exact P.id_mem_tlNormal 0
  | 1 => by rw [P.jwPA_one]; exact P.id_mem_tlNormal 1
  | m + 2 => by
    rw [P.jwPA_succ_succ]
    have h1 : P.atPos 0 (P.jwPA n (m + 1)) 1 (by omega) (by omega) ∈
        P.tlNormal (m + 2) (m + 2) :=
      P.atPos_mem_tlNormal 0 (jwPA_mem_tlNormal hδ n (m + 1)) 1 (by omega) (by omega)
    exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _
      (P.comp_mem_tlNormal hδ h1
        (P.comp_mem_tlNormal hδ (P.eAt_mem_tlNormal hδ (m + 2) m (by omega)) h1)))

lemma overCrossing_mem_tlNormal {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0) (A : ℂ) :
    P.overCrossing A ∈ P.tlNormal 2 2 := by
  rw [P.overCrossing_def]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (P.id_mem_tlNormal 2))
    (Submodule.smul_mem _ _ (P.comp_mem_tlNormal hδ P.cap_mem_tlNormal P.cup_mem_tlNormal))

lemma passOverRight_mem_tlNormal {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0) (A : ℂ) :
    ∀ k : ℕ, P.passOverRight A k ∈ P.tlNormal (1 + k) (k + 1)
  | 0 => by rw [P.passOverRight_zero]; exact P.id_mem_tlNormal 1
  | k + 1 => by
    rw [P.passOverRight_succ]
    exact P.comp_mem_tlNormal hδ
      (P.atPos_mem_tlNormal 0 (passOverRight_mem_tlNormal hδ A k) 1
        (by omega : 0 + (1 + k) + 1 = 1 + (k + 1)) (by omega : 0 + (k + 1) + 1 = k + 2))
      (P.atPos_mem_tlNormal k (P.overCrossing_mem_tlNormal hδ A) 0
        (by omega : k + 2 + 0 = k + 2) (by omega : k + 2 + 0 = k + 1 + 1))

lemma passOverRightInv_mem_tlNormal {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0) (A : ℂ) (k : ℕ) :
    P.passOverRightInv A k ∈ P.tlNormal (k + 1) (1 + k) := by
  induction k with
  | zero =>
    rw [P.passOverRightInv_zero]; exact P.id_mem_tlNormal 1
  | succ k ih =>
    rw [P.passOverRightInv_succ]
    exact P.comp_mem_tlNormal hδ
      (P.atPos_mem_tlNormal k (by
        rw [P.underCrossing_eq_overCrossing_inv]; exact P.overCrossing_mem_tlNormal hδ A⁻¹)
        0 (by omega : k + 2 + 0 = k + 1 + 1) (by omega : k + 2 + 0 = k + 2))
      (P.atPos_mem_tlNormal 0 ih 1 (by omega : 0 + (k + 1) + 1 = k + 2)
        (by omega : 0 + (1 + k) + 1 = 1 + (k + 1)))

/-! ### Three structural consequences of `tlNormal` -/

/-- Every closed Temperley-Lieb diagram `0 → 0` is a scalar multiple of `P.id 0`. -/
lemma tlNormal_zero_zero {f : P.Hom 0 0} (hf : f ∈ P.tlNormal 0 0) :
    ∃ c : ℂ, f = c • P.id 0 := by
  refine Submodule.span_induction (p := fun f _ ↦ ∃ c : ℂ, f = c • P.id 0) ?_ ?_ ?_ ?_ hf
  · intro f hfgen
    cases hfgen with
    | id _ => exact ⟨1, (one_smul ℂ _).symm⟩
    | preCap _ _ h₁ _ _ => omega
    | postCup _ _ _ h₂ _ => omega
  · exact ⟨0, (zero_smul ℂ _).symm⟩
  · rintro f₁ f₂ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, (add_smul c₁ c₂ _).symm⟩
  · rintro r f _ ⟨c, rfl⟩; exact ⟨r * c, (mul_smul r c _).symm⟩

/-- If an `(0, m)`-box `S` (`m ≥ 2`) is annihilated by all adjacent caps, then composing `S`
with any Temperley-Lieb diagram `g : m → 0` yields `0`. -/
lemma comp_tlNormal_zero_of_capAt_eq_zero {m : ℕ} (hm : 2 ≤ m) (S : P.Hom 0 m)
    (hcap : ∀ j (hj : j + 2 ≤ m), P.capAt m j hj S = 0)
    {g : P.Hom m 0} (hg : g ∈ P.tlNormal m 0) : P.comp S g = 0 := by
  refine Submodule.span_induction (p := fun g _ ↦ P.comp S g = 0) ?_ ?_ ?_ ?_ hg
  · intro g hggen
    cases hggen with
    | id _ => omega
    | postCup _ _ _ h₂ _ => omega
    | @preCap _ a₀ _ i r h₁ h₂ _ _ =>
      have ha₀ : a₀ = m - 2 := by omega
      subst ha₀
      rw [← P.comp_assoc]
      have hc := hcap i (by omega)
      rw [P.capAt_def] at hc
      have hsame : P.atPos i P.cap r h₁ h₂ =
          P.atPos i P.cap (m - i - 2) (by omega) (by omega) := by
        have hr : r = m - i - 2 := by omega
        subst hr; rfl
      rw [hsame, hc, P.comp_zero_left]
  · exact P.comp_zero_right S
  · intro g₁ g₂ _ _ ih₁ ih₂; rw [P.comp_add_right, ih₁, ih₂, add_zero]
  · intro c g _ ih; rw [P.comp_smul_right, ih, smul_zero]

/-- Left trace is cyclic, immediately from `rightTrace_rightMate` and `rightTrace_comp_comm`. -/
lemma leftTrace_comp_comm {a b : ℕ} (f : P.Hom a b) (g : P.Hom b a) :
    P.leftTrace (P.comp f g) = P.leftTrace (P.comp g f) := by
  rw [← P.rightTrace_rightMate, ← P.rightTrace_rightMate, P.rightMate_comp, P.rightMate_comp,
    P.rightTrace_comp_comm]

/-- Left and right traces agree on every Temperley-Lieb endomorphism `f ∈ tlNormal P a a`. -/
lemma tlNormal_spherical {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0) :
    ∀ {a : ℕ} {f : P.Hom a a}, f ∈ P.tlNormal a a → P.rightTrace f = P.leftTrace f := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a iha =>
    intro f hf
    refine Submodule.span_induction
      (p := fun f _ ↦ P.rightTrace f = P.leftTrace f) ?_ ?_ ?_ ?_ hf
    · intro f hfgen
      cases hfgen with
      | id _ =>
        rw [← P.rightTrace_rightMate, P.rightMate_id]
      | @preCap _ a₀ _ i r h₁ h₂ g hg =>
        rw [P.rightTrace_comp_comm, P.leftTrace_comp_comm]
        exact iha a₀ (by omega)
          (P.comp_mem_tlNormal hδ (P.gen_mem_tlNormal hg)
            (P.atPos_mem_tlNormal i P.cap_mem_tlNormal r h₁ h₂))
      | @postCup _ b₀ _ j r h₁ h₂ f' hf' =>
        rw [P.rightTrace_comp_comm, P.leftTrace_comp_comm]
        exact iha b₀ (by omega)
          (P.comp_mem_tlNormal hδ
            (P.atPos_mem_tlNormal j P.cup_mem_tlNormal r h₁ h₂)
            (P.gen_mem_tlNormal hf'))
    · rw [P.rightTrace_zero, ← P.rightTrace_rightMate, P.rightMate_zero, P.rightTrace_zero]
    · intro f₁ f₂ _ _ ih₁ ih₂
      rw [P.rightTrace_add, ← P.rightTrace_rightMate, P.rightMate_add, P.rightTrace_add,
        P.rightTrace_rightMate, P.rightTrace_rightMate, ih₁, ih₂]
    · intro c f _ ih
      rw [P.rightTrace_smul, ← P.rightTrace_rightMate, P.rightMate_smul, P.rightTrace_smul,
        P.rightTrace_rightMate, ih]

end UnshadedPlanarAlgebra

/-! ### Two-`S` tensor reduction and iterated pulling past `l` strands -/

/-- The tensor product `S ⊗ S` is a Temperley-Lieb diagram (specifically
`[2n - 1]_q • unbendRight (4n - 4) (4n - 4) (jwPA n (4n - 4))`). -/
lemma d2nPA_tensor_genS_genS (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).tensor (genS n hn) (genS n hn) =
      (D2nPA n hn).castHom (by omega : 0 = 0 + 0) rfl
        (qNum n (2 * n - 1) •
          (D2nPA n hn).unbendRight (4 * n - 4) (4 * n - 4)
            ((D2nPA n hn).jwPA n (4 * n - 4))) := by
  set P := D2nPA n hn
  set k := 4 * n - 4
  have h := congrArg (P.unbendRight k k) (d2nPA_twoS n hn)
  have hsmul : P.unbendRight k k (qNum n (2 * n - 1) • P.jwPA n k) =
      qNum n (2 * n - 1) • P.unbendRight k k (P.jwPA n k) := by
    rw [P.unbendRight_def, P.unbendRight_def, P.atPos_smul, P.comp_smul_right]
  rw [hsmul, P.unbendRight_def,
    ← P.atPos_comp 0 (genSDown n hn) (genS n hn) k (by omega) (by omega : 0 + 0 + k = k)
      (by omega),
    ← P.comp_assoc, genSDown_def n hn] at h
  have hslide := congrArg (P.castHom rfl (Nat.zero_add k))
    (P.rightMate_slide_cup_left (genS n hn))
  rw [P.nestedCup_zero, P.id_comp, P.atPos_zero_zero_cast, P.castHom_trans, P.castHom_rfl,
    ← P.castHom_comp_right, P.castHom_atPos] at hslide
  rw [hslide] at h
  have ht : P.comp (genS n hn) (P.atPos 0 (genS n hn) k (by omega) (by omega)) =
      P.castHom (by omega : 0 + 0 = 0) rfl (P.tensor (genS n hn) (genS n hn)) := by
    have hcomp := P.tensor_comp (P.id 0) (genS n hn) (genS n hn) (P.id k)
    rw [P.id_comp, P.comp_id] at hcomp
    rw [P.atPos_zero_left,
      ← P.castHom_trans (by omega : 0 + k = k) rfl rfl (by omega : k + k = k + k),
      P.castHom_comp_right, P.castHom_rfl,
      ← P.castHom_comp_mid (by omega : k = 0 + k)]
    have h0 : P.castHom rfl (by omega : k = 0 + k) (genS n hn) =
        P.castHom (by omega : 0 + 0 = 0) rfl (P.tensor (P.id 0) (genS n hn)) := by
      have ht0 := P.tensor_id_left_castHom (genS n hn)
      exact (congrArg (P.castHom rfl (by omega : k = 0 + k)) ht0).symm.trans
        (P.castHom_trans _ _ _ _ _)
    rw [h0, P.castHom_comp_left, hcomp]
  rw [ht] at h
  have h' := congrArg (P.castHom (by omega : 0 = 0 + 0) rfl) h
  rw [P.castHom_trans, P.castHom_rfl] at h'
  exact h'

lemma d2nPA_tensor_genS_genS_mem_tlNormal (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).tensor (genS n hn) (genS n hn) ∈
      (D2nPA n hn).tlNormal (0 + 0) ((4 * n - 4) + (4 * n - 4)) := by
  rw [d2nPA_tensor_genS_genS n hn]
  exact (D2nPA n hn).castHom_mem_tlNormal _ _
    (Submodule.smul_mem _ _
      ((D2nPA n hn).unbendRight_mem_tlNormal (d2nPA_delta n hn) _ _
        ((D2nPA n hn).jwPA_mem_tlNormal (d2nPA_delta n hn) n _)))

/-- Iterated strand-sliding of `S` across `l` strands on the left: there is a Temperley-Lieb
normal-form diagram `α : (4n - 4) + l → l + (4n - 4)` such that
`(S ⊗ id l) ∘ α = id l ⊗ S`. -/
lemma d2nPA_pullOver_left_many (n : ℕ) (hn : 2 ≤ n) :
    ∀ l : ℕ, ∃ α : (D2nPA n hn).Hom ((4 * n - 4) + l) (l + (4 * n - 4)),
      α ∈ (D2nPA n hn).tlNormal ((4 * n - 4) + l) (l + (4 * n - 4)) ∧
      (D2nPA n hn).comp
        ((D2nPA n hn).atPos 0 (genS n hn) l (by omega : 0 + 0 + l = l)
          (by omega : 0 + (4 * n - 4) + l = (4 * n - 4) + l)) α =
        (D2nPA n hn).atPos l (genS n hn) 0 (by omega : l + 0 + 0 = l)
          (by omega : l + (4 * n - 4) + 0 = l + (4 * n - 4)) := by
  set P := D2nPA n hn
  set k := 4 * n - 4
  intro l
  induction l with
  | zero =>
    refine ⟨P.castHom rfl (by omega : k + 0 = 0 + k) (P.id (k + 0)),
      P.castHom_mem_tlNormal _ _ (P.id_mem_tlNormal _), ?_⟩
    rw [P.castHom_comp_right, P.comp_id, P.castHom_atPos]
  | succ l ih =>
    rcases ih with ⟨α, hα_mem, hα_eq⟩
    refine ⟨P.comp
        (P.atPos 0 (P.passOverRightInv (d2nA n : ℂ) k) l
          (by omega : 0 + (k + 1) + l = k + (l + 1))
          (by omega : 0 + (1 + k) + l = 1 + (k + l)))
        (P.atPos 1 α 0 (by omega : 1 + (k + l) + 0 = 1 + (k + l))
          (by omega : 1 + (l + k) + 0 = l + 1 + k)),
      P.comp_mem_tlNormal (d2nPA_delta n hn)
        (P.atPos_mem_tlNormal 0
          (P.passOverRightInv_mem_tlNormal (d2nPA_delta n hn) (d2nA n : ℂ) k) l
          (by omega) (by omega))
        (P.atPos_mem_tlNormal 1 hα_mem 0 (by omega) (by omega)), ?_⟩
    rw [← P.comp_assoc,
      -- `atPos 0 S (l + 1)` as `atPos 0 (atPos 0 S 1) l`
      show P.atPos 0 (genS n hn) (l + 1) (by omega : 0 + 0 + (l + 1) = l + 1)
          (by omega : 0 + k + (l + 1) = k + (l + 1)) =
        P.atPos 0 (P.atPos 0 (genS n hn) 1 (by omega : 0 + 0 + 1 = 1)
            (by omega : 0 + k + 1 = k + 1)) l
          (by omega : 0 + 1 + l = l + 1) (by omega : 0 + (k + 1) + l = k + (l + 1)) from by
        rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + l = l + 1)],
      P.atPos_comp, d2nPA_pullOver_left n hn, P.atPos_atPos,
      -- `atPos (0 + 1) S (0 + l)` as `atPos 1 (atPos 0 S l) 0`
      show P.atPos (0 + 1) (genS n hn) (0 + l) (by omega : 0 + 1 + 0 + (0 + l) = l + 1)
          (by omega : 0 + 1 + k + (0 + l) = 1 + (k + l)) =
        P.atPos 1 (P.atPos 0 (genS n hn) l (by omega : 0 + 0 + l = l)
            (by omega : 0 + k + l = k + l)) 0
          (by omega : 1 + l + 0 = l + 1) (by omega : 1 + (k + l) + 0 = 1 + (k + l)) from by
        rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 1 + 0 = 0 + 1)
          (by omega : l + 0 = 0 + l)],
      P.atPos_comp, hα_eq, P.atPos_atPos,
      P.atPos_congr_lr (by omega : 1 + l = l + 1) (by omega : 0 + 0 = 0)]

/-! ### Corollary 3.3 (`cor:atmost1S`): At most one `S` box -/

/-- Elements of `(D2nPA n hn).Hom a b` expressible as `t + (S ⊗ id a) ∘ g` with `t, g` in
Temperley-Lieb normal form (i.e., linear combinations of diagrams with at most one `S` box). -/
@[expose] def OneSForm (n : ℕ) (hn : 2 ≤ n) (a b : ℕ) (x : (D2nPA n hn).Hom a b) : Prop :=
  ∃ t : (D2nPA n hn).Hom a b, t ∈ (D2nPA n hn).tlNormal a b ∧
  ∃ g : (D2nPA n hn).Hom ((4 * n - 4) + a) b,
    g ∈ (D2nPA n hn).tlNormal ((4 * n - 4) + a) b ∧
    x = t + (D2nPA n hn).comp
      ((D2nPA n hn).atPos 0 (genS n hn) a (by omega) (by omega)) g

private lemma oneSForm_of_tlNormal {n : ℕ} {hn : 2 ≤ n} {a b : ℕ}
    {t : (D2nPA n hn).Hom a b} (ht : t ∈ (D2nPA n hn).tlNormal a b) :
    OneSForm n hn a b t :=
  ⟨t, ht, 0, Submodule.zero_mem _, by rw [(D2nPA n hn).comp_zero_right, add_zero]⟩

private lemma oneSForm_zero {n : ℕ} {hn : 2 ≤ n} {a b : ℕ} :
    OneSForm n hn a b 0 :=
  oneSForm_of_tlNormal (Submodule.zero_mem _)

private lemma oneSForm_add {n : ℕ} {hn : 2 ≤ n} {a b : ℕ}
    {x y : (D2nPA n hn).Hom a b} (hx : OneSForm n hn a b x) (hy : OneSForm n hn a b y) :
    OneSForm n hn a b (x + y) := by
  rcases hx with ⟨t₁, ht₁, g₁, hg₁, rfl⟩
  rcases hy with ⟨t₂, ht₂, g₂, hg₂, rfl⟩
  refine ⟨t₁ + t₂, Submodule.add_mem _ ht₁ ht₂, g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, ?_⟩
  rw [(D2nPA n hn).comp_add_right]
  abel

private lemma oneSForm_smul {n : ℕ} {hn : 2 ≤ n} {a b : ℕ} (c : ℂ)
    {x : (D2nPA n hn).Hom a b} (hx : OneSForm n hn a b x) :
    OneSForm n hn a b (c • x) := by
  rcases hx with ⟨t, ht, g, hg, rfl⟩
  refine ⟨c • t, Submodule.smul_mem _ c ht, c • g, Submodule.smul_mem _ c hg, ?_⟩
  rw [smul_add, (D2nPA n hn).comp_smul_right]

private lemma oneSForm_comp {n : ℕ} {hn : 2 ≤ n} {a b c : ℕ}
    {x : (D2nPA n hn).Hom a b} {y : (D2nPA n hn).Hom b c}
    (hx : OneSForm n hn a b x) (hy : OneSForm n hn b c y) :
    OneSForm n hn a c ((D2nPA n hn).comp x y) := by
  set P := D2nPA n hn
  set k := 4 * n - 4
  have hδ := d2nPA_delta n hn
  rcases hx with ⟨t₁, ht₁, g₁, hg₁, rfl⟩
  rcases hy with ⟨t₂, ht₂, g₂, hg₂, rfl⟩
  rw [P.comp_add_left, P.comp_add_right, P.comp_add_right]
  -- Term 1: `t₁ ∘ t₂ ∈ tlNormal`
  have h1 : OneSForm n hn a c (P.comp t₁ t₂) :=
    oneSForm_of_tlNormal (P.comp_mem_tlNormal hδ ht₁ ht₂)
  -- Term 2: `t₁ ∘ ((S ⊗ id b) ∘ g₂) = (S ⊗ id a) ∘ ((id k ⊗ t₁) ∘ g₂)`
  have hcomm_t₁ : P.comp t₁ (P.atPos 0 (genS n hn) b (by omega : 0 + 0 + b = b)
        (by omega : 0 + k + b = k + b)) =
      P.comp (P.atPos 0 (genS n hn) a (by omega : 0 + 0 + a = a) (by omega : 0 + k + a = k + a))
        (P.atPos k t₁ 0 (by omega : k + a + 0 = k + a) (by omega : k + b + 0 = k + b)) := by
    have hc := P.atPos_comm 0 (genS n hn) 0 t₁ 0
      (by omega : 0 + 0 + (0 + a + 0) = a)
      (by omega : 0 + k + (0 + a + 0) = k + a)
      (by omega : 0 + 0 + 0 + b + 0 = b)
      (by omega : 0 + k + 0 + b + 0 = k + b)
    rw [P.atPos_congr_lr rfl (by omega : 0 + a + 0 = a),
      P.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl,
      P.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + b + 0 = b),
      P.atPos_zero_zero] at hc
    exact hc.symm
  have h2 : OneSForm n hn a c
      (P.comp t₁ (P.comp (P.atPos 0 (genS n hn) b (by omega) (by omega)) g₂)) := by
    refine ⟨0, Submodule.zero_mem _, P.comp (P.atPos k t₁ 0 (by omega) (by omega)) g₂,
      P.comp_mem_tlNormal hδ (P.atPos_mem_tlNormal k ht₁ 0 (by omega) (by omega)) hg₂, ?_⟩
    rw [zero_add (P.comp _ _), ← P.comp_assoc, hcomm_t₁, P.comp_assoc]
  -- Term 3: `((S ⊗ id a) ∘ g₁) ∘ t₂ = (S ⊗ id a) ∘ (g₁ ∘ t₂)`
  have h3 : OneSForm n hn a c
      (P.comp (P.comp (P.atPos 0 (genS n hn) a (by omega) (by omega)) g₁) t₂) := by
    refine ⟨0, Submodule.zero_mem _, P.comp g₁ t₂, P.comp_mem_tlNormal hδ hg₁ ht₂, ?_⟩
    rw [zero_add (P.comp _ _), P.comp_assoc]
  -- Term 4: `((S ⊗ id a) ∘ g₁) ∘ ((S ⊗ id b) ∘ g₂) ∈ tlNormal` via `S ⊗ S ∈ tlNormal`
  have hcomm_g₁ : P.comp g₁ (P.atPos 0 (genS n hn) b (by omega : 0 + 0 + b = b)
        (by omega : 0 + k + b = k + b)) =
      P.comp (P.atPos 0 (genS n hn) (k + a) (by omega : 0 + 0 + (k + a) = k + a)
          (by omega : 0 + k + (k + a) = k + k + a))
        (P.atPos k g₁ 0 (by omega : k + (k + a) + 0 = k + k + a)
          (by omega : k + b + 0 = k + b)) := by
    have hc := P.atPos_comm 0 (genS n hn) 0 g₁ 0
      (by omega : 0 + 0 + (0 + (k + a) + 0) = k + a)
      (by omega : 0 + k + (0 + (k + a) + 0) = k + k + a)
      (by omega : 0 + 0 + 0 + b + 0 = b)
      (by omega : 0 + k + 0 + b + 0 = k + b)
    rw [P.atPos_congr_lr rfl (by omega : 0 + (k + a) + 0 = k + a),
      P.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl,
      P.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + b + 0 = b),
      P.atPos_zero_zero] at hc
    exact hc.symm
  have hSS : P.comp (P.atPos 0 (genS n hn) a (by omega : 0 + 0 + a = a)
        (by omega : 0 + k + a = k + a))
      (P.atPos 0 (genS n hn) (k + a) (by omega : 0 + 0 + (k + a) = k + a)
        (by omega : 0 + k + (k + a) = k + k + a)) =
      P.atPos 0 (P.tensor (genS n hn) (genS n hn)) a
        (by omega : 0 + (0 + 0) + a = a) (by omega : 0 + (k + k) + a = k + k + a) := by
    rw [P.tensor_eq_comp_atPos (genS n hn) (genS n hn),
      ← P.atPos_comp 0 _ _ a (by omega) (by omega : 0 + (k + 0) + a = k + a) (by omega),
      P.atPos_atPos, P.atPos_atPos]
    have hswap := P.atPos_comm 0 (genS n hn) 0 (genS n hn) a
      (by omega : 0 + 0 + (0 + 0 + a) = a)
      (by omega : 0 + k + (0 + 0 + a) = k + a)
      (by omega : 0 + 0 + 0 + k + a = k + a)
      (by omega : 0 + k + 0 + k + a = k + k + a)
    rw [P.atPos_congr_lr rfl (by omega : 0 + 0 + a = a),
      P.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl,
      P.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + k + a = k + a)] at hswap
    rw [P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 0 + a = a),
      P.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + a = a), ← hswap]
  have h4 : OneSForm n hn a c
      (P.comp (P.comp (P.atPos 0 (genS n hn) a (by omega) (by omega)) g₁)
        (P.comp (P.atPos 0 (genS n hn) b (by omega) (by omega)) g₂)) := by
    rw [P.comp_assoc, ← P.comp_assoc g₁, hcomm_g₁, ← P.comp_assoc (P.atPos 0 (genS n hn) a _ _),
      ← P.comp_assoc (P.atPos 0 (genS n hn) a _ _), hSS, P.comp_assoc]
    exact oneSForm_of_tlNormal
      (P.comp_mem_tlNormal hδ
        (P.atPos_mem_tlNormal 0 (d2nPA_tensor_genS_genS_mem_tlNormal n hn) a (by omega) (by omega))
        (P.comp_mem_tlNormal hδ (P.atPos_mem_tlNormal k hg₁ 0 (by omega) (by omega)) hg₂))
  exact oneSForm_add (oneSForm_add h1 h2) (oneSForm_add h3 h4)

private lemma oneSForm_atPos_zero_right {n : ℕ} {hn : 2 ≤ n} {a b : ℕ} (r : ℕ)
    {x : (D2nPA n hn).Hom a b} (hx : OneSForm n hn a b x) :
    OneSForm n hn (a + r) (b + r)
      ((D2nPA n hn).atPos 0 x r (by omega) (by omega)) := by
  set P := D2nPA n hn
  set k := 4 * n - 4
  rcases hx with ⟨t, ht, g, hg, rfl⟩
  rw [P.atPos_add,
    ← P.atPos_comp 0 (P.atPos 0 (genS n hn) a (by omega) (by omega)) g r
      (by omega) (by omega : 0 + (k + a) + r = k + (a + r)) (by omega),
    P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : a + r = a + r)]
  exact ⟨P.atPos 0 t r (by omega) (by omega),
    P.atPos_mem_tlNormal 0 ht r (by omega) (by omega),
    P.atPos 0 g r (by omega) (by omega),
    P.atPos_mem_tlNormal 0 hg r (by omega) (by omega), rfl⟩

private lemma oneSForm_atPos_left_zero {n : ℕ} {hn : 2 ≤ n} (l : ℕ) {a b : ℕ}
    {x : (D2nPA n hn).Hom a b} (hx : OneSForm n hn a b x) :
    OneSForm n hn (l + a) (l + b)
      ((D2nPA n hn).atPos l x 0 (by omega) (by omega)) := by
  set P := D2nPA n hn
  set k := 4 * n - 4
  have hδ := d2nPA_delta n hn
  rcases hx with ⟨t, ht, g, hg, rfl⟩
  rcases d2nPA_pullOver_left_many n hn l with ⟨α, hα_mem, hα_eq⟩
  rw [P.atPos_add,
    ← P.atPos_comp l (P.atPos 0 (genS n hn) a (by omega) (by omega)) g 0
      (by omega) (by omega : l + (k + a) + 0 = l + k + a) (by omega),
    P.atPos_atPos,
    -- `atPos (l + 0) S (a + 0)` as `atPos 0 (atPos l S 0) a`
    show P.atPos (l + 0) (genS n hn) (a + 0) (by omega : l + 0 + 0 + (a + 0) = l + a)
          (by omega : l + 0 + k + (a + 0) = l + k + a)
        = P.atPos 0 (P.atPos l (genS n hn) 0 (by omega : l + 0 + 0 = l)
            (by omega : l + k + 0 = l + k)) a
          (by omega : 0 + l + a = l + a) (by omega : 0 + (l + k) + a = l + k + a) from by
      rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + l = l + 0) (by omega : 0 + a = a + 0)],
    ← hα_eq,
    ← P.atPos_comp 0 (P.atPos 0 (genS n hn) l (by omega) (by omega : 0 + k + l = k + l)) α a
      (by omega) (by omega : 0 + (k + l) + a = k + (l + a)) (by omega),
    P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : l + a = l + a),
    P.comp_assoc]
  exact ⟨P.atPos l t 0 (by omega) (by omega),
    P.atPos_mem_tlNormal l ht 0 (by omega) (by omega),
    P.comp (P.atPos 0 α a (by omega) (by omega)) (P.atPos l g 0 (by omega) (by omega)),
    P.comp_mem_tlNormal hδ
      (P.atPos_mem_tlNormal 0 hα_mem a (by omega) (by omega))
      (P.atPos_mem_tlNormal l hg 0 (by omega) (by omega)), rfl⟩

private lemma oneSForm_tensor {n : ℕ} {hn : 2 ≤ n} {a₁ b₁ a₂ b₂ : ℕ}
    {x : (D2nPA n hn).Hom a₁ b₁} {y : (D2nPA n hn).Hom a₂ b₂}
    (hx : OneSForm n hn a₁ b₁ x) (hy : OneSForm n hn a₂ b₂ y) :
    OneSForm n hn (a₁ + a₂) (b₁ + b₂) ((D2nPA n hn).tensor x y) := by
  rw [(D2nPA n hn).tensor_eq_comp_atPos x y]
  exact oneSForm_comp (oneSForm_atPos_zero_right a₂ hx) (oneSForm_atPos_left_zero b₁ hy)

/-- **Corollary 3.3 (`cor:atmost1S`)**: Every element of `(D2nPA n hn).Hom a b` can be written
as `t + (S ⊗ id a) ∘ g`, where `t` and `g` lie in the Temperley-Lieb submodule `tlNormal`. -/
theorem d2nPA_at_most_one_S (n : ℕ) (hn : 2 ≤ n) {a b : ℕ} (x : (D2nPA n hn).Hom a b) :
    OneSForm n hn a b x := by
  refine D2nPA.hom_ind (motive := fun {a b} x ↦ OneSForm n hn a b x)
    oneSForm_zero
    oneSForm_add
    oneSForm_smul
    (fun a ↦ oneSForm_of_tlNormal ((D2nPA n hn).id_mem_tlNormal a))
    oneSForm_comp
    oneSForm_tensor
    (oneSForm_of_tlNormal (D2nPA n hn).cup_mem_tlNormal)
    (oneSForm_of_tlNormal (D2nPA n hn).cap_mem_tlNormal)
    ⟨0, Submodule.zero_mem _,
      (D2nPA n hn).castHom (Nat.add_zero _).symm rfl ((D2nPA n hn).id (4 * n - 4)),
      (D2nPA n hn).castHom_mem_tlNormal _ _ ((D2nPA n hn).id_mem_tlNormal _), by
      rw [zero_add ((D2nPA n hn).comp _ _), (D2nPA n hn).atPos_zero_zero_cast,
        (D2nPA n hn).castHom_comp_mid (Nat.add_zero _).symm,
        (D2nPA n hn).castHom_trans, (D2nPA n hn).castHom_rfl,
        (D2nPA n hn).comp_id]⟩ x

/-! ### Corollary 3.4 (`cor:evaluation`): Closed diagram evaluation -/

/-- **Corollary 3.4 (`cor:evaluation`)**: Every closed diagram in `(D2nPA n hn).Hom 0 0` is a
scalar multiple of the empty diagram `(D2nPA n hn).id 0`. -/
theorem d2nPA_closed_eq_smul (n : ℕ) (hn : 2 ≤ n) (x : (D2nPA n hn).Hom 0 0) :
    ∃ c : ℂ, x = c • (D2nPA n hn).id 0 := by
  let P := D2nPA n hn
  rcases d2nPA_at_most_one_S n hn x with ⟨t, ht, g, hg, hx⟩
  have hS : P.comp (P.atPos 0 (genS n hn) 0 (by omega : 0 + 0 + 0 = 0)
      (by omega : 0 + (4 * n - 4) + 0 = 4 * n - 4 + 0)) g = 0 := by
    rw [P.atPos_zero_zero_cast, P.castHom_comp_mid (Nat.add_zero _).symm]
    exact P.comp_tlNormal_zero_of_capAt_eq_zero (by omega) (genS n hn)
      (d2nPA_otherScaps n hn) (P.castHom_mem_tlNormal (Nat.add_zero _) rfl hg)
  rw [hx, hS, add_zero]
  exact P.tlNormal_zero_zero ht

/-! ### Corollary 3.5 (`cor:spherical`): Sphericality of `D2nPA n hn` -/

/-- **Corollary 3.5 (`cor:spherical`)**: The planar algebra `D2nPA n hn` is spherical:
`rightTrace x = leftTrace x` for every endomorphism `x : (D2nPA n hn).Hom a a`. -/
theorem d2nPA_isSpherical (n : ℕ) (hn : 2 ≤ n) : (D2nPA n hn).IsSpherical := by
  intro a x
  let P := D2nPA n hn
  set k := 4 * n - 4
  have hδ := d2nPA_delta n hn
  rcases d2nPA_at_most_one_S n hn x with ⟨t, ht, g, hg, hx⟩
  have ht_sph : P.rightTrace t = P.leftTrace t := P.tlNormal_spherical hδ ht
  have hR : P.rightTrace (P.comp (P.atPos 0 (genS n hn) a (by omega) (by omega)) g) = 0 := by
    rw [P.rightTrace_def,
      ← P.atPos_comp 0 (P.atPos 0 (genS n hn) a (by omega) (by omega)) g a
        (by omega) (by omega : 0 + (k + a) + a = k + (a + a)) (by omega),
      P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : a + a = a + a),
      ← P.comp_assoc (P.nestedCup a), ← P.comp_assoc (P.nestedCup a)]
    have hcomm := P.atPos_comm 0 (genS n hn) 0 (P.nestedCup a) 0
      (by omega : 0 + 0 + (0 + 0 + 0) = 0)
      (by omega : 0 + k + (0 + 0 + 0) = k)
      (by omega : 0 + 0 + 0 + (a + a) + 0 = a + a)
      (by omega : 0 + k + 0 + (a + a) + 0 = k + (a + a))
    rw [P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
      P.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl,
      P.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + (a + a) + 0 = a + a),
      P.atPos_zero_zero, P.atPos_zero_zero] at hcomm
    rw [← hcomm, P.comp_assoc (genS n hn), P.comp_assoc (genS n hn),
      P.comp_assoc (P.atPos k (P.nestedCup a) 0 _ _)]
    exact P.comp_tlNormal_zero_of_capAt_eq_zero (by omega) (genS n hn)
      (d2nPA_otherScaps n hn)
      (P.comp_mem_tlNormal hδ
        (P.atPos_mem_tlNormal k (P.nestedCup_mem_tlNormal hδ a) 0
          (by omega : k + 0 + 0 = k) (by omega : k + (a + a) + 0 = k + (a + a)))
        (P.comp_mem_tlNormal hδ
          (P.atPos_mem_tlNormal 0 hg a
            (by omega : 0 + (k + a) + a = k + (a + a)) (by omega : 0 + a + a = a + a))
          (P.nestedCap_mem_tlNormal hδ a)))
  have hL : P.leftTrace (P.comp (P.atPos 0 (genS n hn) a (by omega) (by omega)) g) = 0 := by
    rcases d2nPA_pullOver_left_many n hn a with ⟨α, hα_mem, hα_eq⟩
    rw [P.leftTrace_def,
      ← P.atPos_comp a (P.atPos 0 (genS n hn) a (by omega) (by omega)) g 0
        (by omega) (by omega : a + (k + a) + 0 = a + k + a) (by omega),
      P.atPos_atPos,
      -- `atPos (a + 0) S (a + 0)` as `atPos 0 (atPos a S 0) a`
      show P.atPos (a + 0) (genS n hn) (a + 0) (by omega : a + 0 + 0 + (a + 0) = a + a)
          (by omega : a + 0 + k + (a + 0) = a + k + a) =
        P.atPos 0 (P.atPos a (genS n hn) 0 (by omega : a + 0 + 0 = a)
            (by omega : a + k + 0 = a + k)) a
          (by omega : 0 + a + a = a + a) (by omega : 0 + (a + k) + a = a + k + a) from by
        rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + a = a + 0)
          (by omega : 0 + a = a + 0)],
      ← hα_eq,
      ← P.atPos_comp 0 (P.atPos 0 (genS n hn) a (by omega) (by omega : 0 + k + a = k + a)) α a
        (by omega) (by omega : 0 + (k + a) + a = k + (a + a)) (by omega),
      P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : a + a = a + a),
      ← P.comp_assoc (P.nestedCup a), ← P.comp_assoc (P.nestedCup a),
      ← P.comp_assoc (P.nestedCup a)]
    have hcomm := P.atPos_comm 0 (genS n hn) 0 (P.nestedCup a) 0
      (by omega : 0 + 0 + (0 + 0 + 0) = 0)
      (by omega : 0 + k + (0 + 0 + 0) = k)
      (by omega : 0 + 0 + 0 + (a + a) + 0 = a + a)
      (by omega : 0 + k + 0 + (a + a) + 0 = k + (a + a))
    rw [P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
      P.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl,
      P.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + (a + a) + 0 = a + a),
      P.atPos_zero_zero, P.atPos_zero_zero] at hcomm
    rw [← hcomm, P.comp_assoc (genS n hn), P.comp_assoc (genS n hn), P.comp_assoc (genS n hn),
      P.comp_assoc (P.atPos k (P.nestedCup a) 0 _ _),
      P.comp_assoc (P.atPos k (P.nestedCup a) 0 _ _),
      P.comp_assoc (P.atPos 0 α a _ _)]
    exact P.comp_tlNormal_zero_of_capAt_eq_zero (by omega) (genS n hn)
      (d2nPA_otherScaps n hn)
      (P.comp_mem_tlNormal hδ
        (P.atPos_mem_tlNormal k (P.nestedCup_mem_tlNormal hδ a) 0
          (by omega : k + 0 + 0 = k) (by omega : k + (a + a) + 0 = k + (a + a)))
        (P.comp_mem_tlNormal hδ
          (P.atPos_mem_tlNormal 0 hα_mem a
            (by omega : 0 + (k + a) + a = k + (a + a))
            (by omega : 0 + (a + k) + a = a + k + a))
          (P.comp_mem_tlNormal hδ
            (P.atPos_mem_tlNormal a hg 0
              (by omega : a + (k + a) + 0 = a + k + a) (by omega : a + a + 0 = a + a))
            (P.nestedCap_mem_tlNormal hδ a))))
  rw [hx, P.rightTrace_add, ← P.rightTrace_rightMate, P.rightMate_add, P.rightTrace_add,
    P.rightTrace_rightMate, P.rightTrace_rightMate, ht_sph, hR, hL]

end

end Papers.arxiv_0808_0764
