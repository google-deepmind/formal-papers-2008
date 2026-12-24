module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, Emily Peters, Noah Snyder,
   "Skein theory for the D_{2n} planar algebras", arXiv:0808.0764 (v4),
   https://arxiv.org/abs/0808.0764. Original paper copyright (c) 2008 the authors, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0808_0764.TadpoleQuantum

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-!
# Pure Planar-Algebra Boson Identities for $T_n$ (Appendix A)

This module proves the pure planar-algebra identities for the top Jones-Wenzl projection
`f^{(2n + 1)}` in any unshaded planar algebra `P` with loop value `tnDelta n = 2 cos(π / (2n + 3))`
and `P.tnJwPA n (2 * n + 2) = 0`:

* `rightMate_tnJwPA`: `P.rightMate (P.tnJwPA n m) = P.tnJwPA n m` for `m ≤ 2n + 2`.
* `tnJwPA_comp_atPos_tnJwPA` / `atPos_tnJwPA_comp_tnJwPA`: absorption of smaller `tnJwPA`.
* `tnMirrorU` / `tnMirrorD`, `tnMirrorD_comp_tnMirrorU`, `tnMirrorU_comp_tnMirrorD`: explicit
  isomorphisms `f^{(2n + 1)} ⊗ f^{(r)} ≅ f^{(2n + 1 - r)}` for every `r ≤ 2n + 1`.
* `tnBosonCup` / `tnBosonCap` and all pure planar-algebra boson axioms (`tnBosonCup_comp_cap`,
  `tnBosonCap_comp_cup`, `tnBoson_zig_left`, `tnBoson_zig_right`, `tnBoson_reassoc`).
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

variable {P : UnshadedPlanarAlgebra}

/-! ### Part 1: Nested cup/cap splitting, TL ideals, and `rightMate_tnJwPA` -/

lemma nestedCup_add_tn (P : UnshadedPlanarAlgebra) (k : ℕ) :
    ∀ a : ℕ,
      P.nestedCup (k + a) =
        P.comp (P.nestedCup k) (P.atPos k (P.nestedCup a) k (by omega) (by omega))
  | 0 => by simp only [Nat.add_zero, P.nestedCup_zero, P.atPos_id, P.comp_id]
  | a + 1 => by
      have ih := nestedCup_add_tn P k a
      change P.nestedCup ((k + a) + 1) = _ -- `k + (a + 1)` is `(k + a) + 1`
      rw [P.nestedCup_succ (k + a), P.nestedCup_succ a, ih, P.comp_assoc]
      congr 1
      rw [← P.atPos_comp k (P.nestedCup a) (P.atPos a P.cup a _ _) k
          (by omega) (by omega : k + (a + a) + k = (k + a) + (k + a)) (by omega),
        P.atPos_atPos, P.atPos_congr_lr (by omega : k + a = k + a) (by omega : a + k = k + a)]

lemma nestedCap_add_tn (P : UnshadedPlanarAlgebra) (k : ℕ) :
    ∀ a : ℕ,
      P.nestedCap (k + a) =
        P.comp (P.atPos k (P.nestedCap a) k (by omega) (by omega)) (P.nestedCap k)
  | 0 => by simp only [Nat.add_zero, P.nestedCap_zero, P.atPos_id, P.id_comp]
  | a + 1 => by
      have ih := nestedCap_add_tn P k a
      change P.nestedCap ((k + a) + 1) = _ -- `k + (a + 1)` is `(k + a) + 1`
      rw [P.nestedCap_succ (k + a), P.nestedCap_succ a, ih, ← P.comp_assoc]
      congr 1
      rw [← P.atPos_comp k (P.atPos a P.cap a _ _) (P.nestedCap a) k
          (by omega) (by omega : k + (a + a) + k = (k + a) + (k + a)) (by omega),
        P.atPos_atPos, P.atPos_congr_lr (by omega : k + a = k + a) (by omega : a + k = k + a)]

private def tlRightIdeal (P : UnshadedPlanarAlgebra) (m : ℕ) : Submodule ℂ (P.Hom m m) :=
  Submodule.span ℂ { x | ∃ (i : ℕ) (hi : i + 1 < m) (v : P.Hom m m), x = P.comp (P.eAt m i hi) v }

private def tlLeftIdeal (P : UnshadedPlanarAlgebra) (m : ℕ) : Submodule ℂ (P.Hom m m) :=
  Submodule.span ℂ { x | ∃ (i : ℕ) (hi : i + 1 < m) (u : P.Hom m m), x = P.comp u (P.eAt m i hi) }

private lemma tlRightIdeal_comp_right {m : ℕ} {x : P.Hom m m} (hx : x ∈ tlRightIdeal P m)
    (w : P.Hom m m) : P.comp x w ∈ tlRightIdeal P m := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, v, rfl⟩
    rw [P.comp_assoc]
    exact Submodule.subset_span ⟨i, hi, P.comp v w, rfl⟩
  · rw [P.comp_zero_left]; exact Submodule.zero_mem _
  · intro _ _ _ _ ih1 ih2; rw [P.comp_add_left]; exact Submodule.add_mem _ ih1 ih2
  · intro c _ _ ih; rw [P.comp_smul_left]; exact Submodule.smul_mem _ c ih

private lemma tlLeftIdeal_comp_left {m : ℕ} {x : P.Hom m m} (hx : x ∈ tlLeftIdeal P m)
    (w : P.Hom m m) : P.comp w x ∈ tlLeftIdeal P m := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, u, rfl⟩
    rw [← P.comp_assoc]
    exact Submodule.subset_span ⟨i, hi, P.comp w u, rfl⟩
  · rw [P.comp_zero_right]; exact Submodule.zero_mem _
  · intro _ _ _ _ ih1 ih2; rw [P.comp_add_right]; exact Submodule.add_mem _ ih1 ih2
  · intro c _ _ ih; rw [P.comp_smul_right]; exact Submodule.smul_mem _ c ih

private lemma tlRightIdeal_atPos {l m r M : ℕ} (h : l + m + r = M) {x : P.Hom m m}
    (hx : x ∈ tlRightIdeal P m) : P.atPos l x r h h ∈ tlRightIdeal P M := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, v, rfl⟩
    rw [← P.atPos_comp l (P.eAt m i hi) v r h h h]
    have he : P.atPos l (P.eAt m i hi) r h h = P.eAt M (l + i) (by omega) := by
      rw [P.eAt_def, P.eAt_def, P.atPos_atPos,
        P.atPos_congr_lr rfl (by omega : m - i - 2 + r = M - (l + i) - 2)]
    rw [he]
    exact Submodule.subset_span ⟨l + i, by omega, P.atPos l v r h h, rfl⟩
  · rw [P.atPos_zero]; exact Submodule.zero_mem _
  · intro _ _ _ _ ih1 ih2; rw [P.atPos_add]; exact Submodule.add_mem _ ih1 ih2
  · intro c _ _ ih; rw [P.atPos_smul]; exact Submodule.smul_mem _ c ih

private lemma tlLeftIdeal_atPos {l m r M : ℕ} (h : l + m + r = M) {x : P.Hom m m}
    (hx : x ∈ tlLeftIdeal P m) : P.atPos l x r h h ∈ tlLeftIdeal P M := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, u, rfl⟩
    rw [← P.atPos_comp l u (P.eAt m i hi) r h h h]
    have he : P.atPos l (P.eAt m i hi) r h h = P.eAt M (l + i) (by omega) := by
      rw [P.eAt_def, P.eAt_def, P.atPos_atPos,
        P.atPos_congr_lr rfl (by omega : m - i - 2 + r = M - (l + i) - 2)]
    rw [he]
    exact Submodule.subset_span ⟨l + i, by omega, P.atPos l u r h h, rfl⟩
  · rw [P.atPos_zero]; exact Submodule.zero_mem _
  · intro _ _ _ _ ih1 ih2; rw [P.atPos_add]; exact Submodule.add_mem _ ih1 ih2
  · intro c _ _ ih; rw [P.atPos_smul]; exact Submodule.smul_mem _ c ih

private lemma tnJwPA_sub_id_mem_ideals (P : UnshadedPlanarAlgebra) (n : ℕ) :
    ∀ m : ℕ, P.tnJwPA n m - P.id m ∈ tlRightIdeal P m ∧ P.tnJwPA n m - P.id m ∈ tlLeftIdeal P m
  | 0 => ⟨by rw [P.tnJwPA_zero, sub_self]; exact Submodule.zero_mem _,
          by rw [P.tnJwPA_zero, sub_self]; exact Submodule.zero_mem _⟩
  | 1 => ⟨by rw [P.tnJwPA_one, sub_self]; exact Submodule.zero_mem _,
          by rw [P.tnJwPA_one, sub_self]; exact Submodule.zero_mem _⟩
  | m + 2 => by
      have ⟨ihR, ihL⟩ := tnJwPA_sub_id_mem_ideals P n (m + 1)
      let F : P.Hom (m + 2) (m + 2) := P.atPos 0 (P.tnJwPA n (m + 1)) 1 (by omega) (by omega)
      let e : P.Hom (m + 2) (m + 2) := P.eAt (m + 2) m (by omega)
      have hFR : F - P.id (m + 2) ∈ tlRightIdeal P (m + 2) := by
        have h1 := tlRightIdeal_atPos (P := P) (l := 0) (r := 1)
          (by omega : 0 + (m + 1) + 1 = m + 2) ihR
        rwa [P.atPos_sub, P.atPos_id] at h1
      have hFL : F - P.id (m + 2) ∈ tlLeftIdeal P (m + 2) := by
        have h1 := tlLeftIdeal_atPos (P := P) (l := 0) (r := 1)
          (by omega : 0 + (m + 1) + 1 = m + 2) ihL
        rwa [P.atPos_sub, P.atPos_id] at h1
      have hFeFR : P.comp F (P.comp e F) ∈ tlRightIdeal P (m + 2) := by
        have hsplit : P.comp F (P.comp e F) =
            P.comp (P.id (m + 2) + (F - P.id (m + 2))) (P.comp e F) := by
          congr 1; abel
        rw [hsplit, P.comp_add_left, P.id_comp]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨m, by omega, F, rfl⟩)
          (tlRightIdeal_comp_right hFR (P.comp e F))
      have hFeFL : P.comp F (P.comp e F) ∈ tlLeftIdeal P (m + 2) := by
        have hsplit : P.comp F (P.comp e F) =
            P.comp (P.comp F e) (P.id (m + 2) + (F - P.id (m + 2))) := by
          rw [P.comp_assoc]; congr 2; abel
        rw [hsplit, P.comp_add_right, P.comp_id]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨m, by omega, F, rfl⟩)
          (tlLeftIdeal_comp_left hFL (P.comp F e))
      have hrew : P.tnJwPA n (m + 2) - P.id (m + 2) =
          (F - P.id (m + 2)) -
            (tnQNum n (m + 1) * Ring.inverse (tnQNum n (m + 2))) • P.comp F (P.comp e F) := by
        rw [P.tnJwPA_succ_succ]; abel
      rw [hrew]
      exact ⟨Submodule.sub_mem _ hFR (Submodule.smul_mem _ _ hFeFR),
        Submodule.sub_mem _ hFL (Submodule.smul_mem _ _ hFeFL)⟩

private lemma rightMate_eAt_tn (P : UnshadedPlanarAlgebra) (m i : ℕ) (hi : i + 1 < m) :
    P.rightMate (P.eAt m i hi) = P.eAt m (m - i - 2) (by omega) := by
  have h1 : P.rightMate (P.atPos i P.cap (m - i - 2) (by omega : i + 2 + (m - i - 2) = m)
      (by omega : i + 0 + (m - i - 2) = m - 2)) =
      P.atPos (m - i - 2) P.cup i (by omega : (m - i - 2) + 0 + i = m - 2) (by omega) := by
    rw [P.rightMate_atPos, P.rightMate_cap]
  have h2 : P.rightMate (P.atPos i P.cup (m - i - 2)
      (by omega : i + 0 + (m - i - 2) = m - 2) (by omega : i + 2 + (m - i - 2) = m)) =
      P.atPos (m - i - 2) P.cap i (by omega) (by omega : (m - i - 2) + 0 + i = m - 2) := by
    rw [P.rightMate_atPos, P.rightMate_cup]
  rw [P.eAt_eq_comp_cap_cup, P.rightMate_comp, h1, h2, P.eAt_eq_comp_cap_cup,
    P.atPos_congr_lr rfl (by omega : m - (m - i - 2) - 2 = i),
    P.atPos_congr_lr rfl (by omega : m - (m - i - 2) - 2 = i)]

private lemma rightMate_mem_tlLeftIdeal {m : ℕ} {x : P.Hom m m} (hx : x ∈ tlRightIdeal P m) :
    P.rightMate x ∈ tlLeftIdeal P m := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, v, rfl⟩
    rw [P.rightMate_comp, rightMate_eAt_tn P m i hi]
    exact Submodule.subset_span ⟨m - i - 2, by omega, P.rightMate v, rfl⟩
  · rw [P.rightMate_zero]; exact Submodule.zero_mem _
  · intro _ _ _ _ ih1 ih2; rw [P.rightMate_add]; exact Submodule.add_mem _ ih1 ih2
  · intro c _ _ ih; rw [P.rightMate_smul]; exact Submodule.smul_mem _ c ih

private lemma comp_mem_tlRightIdeal_eq_zero {m : ℕ} {f : P.Hom m m}
    (hf : ∀ (i : ℕ) (hi : i + 1 < m), P.comp f (P.eAt m i hi) = 0)
    {x : P.Hom m m} (hx : x ∈ tlRightIdeal P m) : P.comp f x = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, v, rfl⟩; rw [← P.comp_assoc, hf i hi, P.comp_zero_left]
  · rw [P.comp_zero_right]
  · intro _ _ _ _ ih1 ih2; rw [P.comp_add_right, ih1, ih2, add_zero]
  · intro c _ _ ih; rw [P.comp_smul_right, ih, smul_zero]

private lemma comp_mem_tlLeftIdeal_eq_zero {m : ℕ} {f : P.Hom m m}
    (hf : ∀ (i : ℕ) (hi : i + 1 < m), P.comp (P.eAt m i hi) f = 0)
    {x : P.Hom m m} (hx : x ∈ tlLeftIdeal P m) : P.comp x f = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, u, rfl⟩; rw [P.comp_assoc, hf i hi, P.comp_zero_right]
  · rw [P.comp_zero_left]
  · intro _ _ _ _ ih1 ih2; rw [P.comp_add_left, ih1, ih2, add_zero]
  · intro c _ _ ih; rw [P.comp_smul_left, ih, smul_zero]

/-- `tnJwPA n m` absorbs any smaller `tnJwPA n r` on the right (`m ≤ 2n + 2`). -/
theorem tnJwPA_comp_atPos_tnJwPA {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    {l r s m : ℕ} (hm : m ≤ 2 * n + 2) (h : l + r + s = m) :
    P.comp (P.tnJwPA n m) (P.atPos l (P.tnJwPA n r) s h h) = P.tnJwPA n m := by
  have hmem : P.atPos l (P.tnJwPA n r) s h h - P.id m ∈ tlRightIdeal P m := by
    have h1 := tlRightIdeal_atPos (P := P) (l := l) (r := s) h
      (tnJwPA_sub_id_mem_ideals P n r).left
    rwa [P.atPos_sub, P.atPos_id] at h1
  have hzero := comp_mem_tlRightIdeal_eq_zero
    (fun i hi ↦ P.tnJwPA_comp_eAt hδ hm hi) hmem
  rw [P.comp_sub_right, P.comp_id] at hzero
  exact sub_eq_zero.mp hzero

/-- `tnJwPA n m` absorbs any smaller `tnJwPA n r` on the left (`m ≤ 2n + 2`). -/
theorem atPos_tnJwPA_comp_tnJwPA {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    {l r s m : ℕ} (hm : m ≤ 2 * n + 2) (h : l + r + s = m) :
    P.comp (P.atPos l (P.tnJwPA n r) s h h) (P.tnJwPA n m) = P.tnJwPA n m := by
  have hmem : P.atPos l (P.tnJwPA n r) s h h - P.id m ∈ tlLeftIdeal P m := by
    have h1 := tlLeftIdeal_atPos (P := P) (l := l) (r := s) h
      (tnJwPA_sub_id_mem_ideals P n r).right
    rwa [P.atPos_sub, P.atPos_id] at h1
  have hzero := comp_mem_tlLeftIdeal_eq_zero
    (fun i hi ↦ P.eAt_comp_tnJwPA hδ hm hi) hmem
  rw [P.comp_sub_left, P.id_comp] at hzero
  exact sub_eq_zero.mp hzero

/-- Every Jones-Wenzl projection `tnJwPA n m` (`m ≤ 2n + 2`) is self-dual (`rightMate f = f`). -/
theorem rightMate_tnJwPA {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    {m : ℕ} (hm : m ≤ 2 * n + 2) :
    P.rightMate (P.tnJwPA n m) = P.tnJwPA n m := by
  have h1 : P.comp (P.rightMate (P.tnJwPA n m)) (P.tnJwPA n m) =
      P.rightMate (P.tnJwPA n m) := by
    have hz := comp_mem_tlRightIdeal_eq_zero (f := P.rightMate (P.tnJwPA n m)) (by
      intro i hi
      have hkill : P.comp (P.eAt m (m - i - 2) (by omega)) (P.tnJwPA n m) = 0 :=
        P.eAt_comp_tnJwPA hδ hm (by omega)
      have hrm := congrArg P.rightMate hkill
      rw [P.rightMate_comp, P.rightMate_zero, rightMate_eAt_tn P m (m - i - 2) (by omega)] at hrm
      simpa only [show m - (m - i - 2) - 2 = i by omega] using hrm)
      (tnJwPA_sub_id_mem_ideals P n m).left
    rw [P.comp_sub_right, P.comp_id] at hz
    exact sub_eq_zero.mp hz
  have h2 : P.comp (P.rightMate (P.tnJwPA n m)) (P.tnJwPA n m) = P.tnJwPA n m := by
    have hmemL : P.rightMate (P.tnJwPA n m) - P.id m ∈ tlLeftIdeal P m := by
      have hrm := rightMate_mem_tlLeftIdeal (tnJwPA_sub_id_mem_ideals P n m).left
      have hsub : P.rightMate (P.tnJwPA n m - P.id m) = P.rightMate (P.tnJwPA n m) - P.id m := by
        rw [show P.tnJwPA n m - P.id m = P.tnJwPA n m + (-1 : ℂ) • P.id m by module,
          P.rightMate_add, P.rightMate_smul, P.rightMate_id]
        module
      rwa [hsub] at hrm
    have hz := comp_mem_tlLeftIdeal_eq_zero (fun i hi ↦ P.eAt_comp_tnJwPA hδ hm hi) hmemL
    rw [P.comp_sub_left, P.id_comp] at hz
    exact sub_eq_zero.mp hz
  exact h1.symm.trans h2

/-! ### Part 2: Mirror Isomorphisms `f^{(2n+1)} ⊗ f^{(r)} ≅ f^{(2n+1-r)}` and Boson Cup/Cap -/

/-- Upward nested-cap map `f^{(2n+1)} ⊗ f^{(r)} → f^{(2n+1-r)}`. -/
noncomputable def tnMirrorU (P : UnshadedPlanarAlgebra) (n r : ℕ) (hr : r ≤ 2 * n + 1) :
    P.Hom ((2 * n + 1) + r) (2 * n + 1 - r) :=
  P.comp (P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n r))
    (P.comp (P.atPos (2 * n + 1 - r) (P.nestedCap r) 0 (by omega) (by omega))
      (P.tnJwPA n (2 * n + 1 - r)))

/-- Downward nested-cup map `f^{(2n+1-r)} → f^{(2n+1)} ⊗ f^{(r)}`. -/
noncomputable def tnMirrorD (P : UnshadedPlanarAlgebra) (n r : ℕ) (hr : r ≤ 2 * n + 1) :
    P.Hom (2 * n + 1 - r) ((2 * n + 1) + r) :=
  tnQNum n (2 * n + 1 - r + 1) •
    P.comp (P.tnJwPA n (2 * n + 1 - r))
      (P.comp (P.atPos (2 * n + 1 - r) (P.nestedCup r) 0 (by omega) (by omega))
        (P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n r)))

private lemma tensor_eq_comp_atPos_rev {a₁ b₁ a₂ b₂ : ℕ} (f : P.Hom a₁ b₁) (g : P.Hom a₂ b₂) :
    P.tensor f g =
      P.comp (P.atPos a₁ g 0 (by omega) (by omega : a₁ + b₂ + 0 = a₁ + b₂))
        (P.atPos 0 f b₂ (by omega) (by omega)) := by
  have h := P.atPos_comm 0 f 0 g 0 (by omega : 0 + a₁ + (0 + a₂ + 0) = a₁ + a₂)
    (by omega : 0 + b₁ + (0 + a₂ + 0) = b₁ + a₂)
    (by omega : 0 + a₁ + 0 + b₂ + 0 = a₁ + b₂)
    (by omega : 0 + b₁ + 0 + b₂ + 0 = b₁ + b₂)
  rw [P.atPos_congr_lr rfl (by omega : 0 + a₂ + 0 = a₂),
    P.atPos_congr_lr (by omega : 0 + b₁ + 0 = b₁) rfl,
    P.atPos_congr_lr (by omega : 0 + a₁ + 0 = a₁) rfl,
    P.atPos_congr_lr rfl (by omega : 0 + b₂ + 0 = b₂)] at h
  rw [P.tensor_eq_comp_atPos, h]

private lemma nestedCup_comp_tensor_tnJwPA {n r : ℕ}
    (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0) (hr : r ≤ 2 * n + 1) :
    P.comp (P.atPos (2 * n + 1 - r) (P.nestedCup r) 0
        (by omega : (2 * n + 1 - r) + 0 + 0 = 2 * n + 1 - r)
        (by omega : (2 * n + 1 - r) + (r + r) + 0 = (2 * n + 1) + r))
      (P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n r)) =
    P.comp (P.atPos (2 * n + 1 - r) (P.nestedCup r) 0
        (by omega : (2 * n + 1 - r) + 0 + 0 = 2 * n + 1 - r)
        (by omega : (2 * n + 1 - r) + (r + r) + 0 = (2 * n + 1) + r))
      (P.atPos 0 (P.tnJwPA n (2 * n + 1)) r (by omega) (by omega)) := by
  set k := 2 * n + 1
  set m := k - r
  rw [tensor_eq_comp_atPos_rev, ← P.comp_assoc]
  have hrm := P.rightMate_slide_cup_right (P.tnJwPA n r)
  rw [rightMate_tnJwPA hδ (by omega)] at hrm
  have hrm_pos := congrArg (fun u ↦ P.atPos m u 0 (by omega : m + 0 + 0 = m)
      (by omega : m + (r + r) + 0 = k + r)) hrm
  rw [← P.atPos_comp m (P.nestedCup r) (P.atPos r (P.tnJwPA n r) 0 _ _) 0
      (by omega : m + 0 + 0 = m) (by omega : m + (r + r) + 0 = k + r)
      (by omega : m + (r + r) + 0 = k + r),
    ← P.atPos_comp m (P.nestedCup r) (P.atPos 0 (P.tnJwPA n r) r _ _) 0
      (by omega : m + 0 + 0 = m) (by omega : m + (r + r) + 0 = k + r)
      (by omega : m + (r + r) + 0 = k + r),
    P.atPos_atPos, P.atPos_atPos,
    P.atPos_congr_lr (by omega : m + r = k) (by omega : 0 + 0 = 0),
    P.atPos_congr_lr (by omega : m + 0 = m) (by omega : r + 0 = r)] at hrm_pos
  rw [hrm_pos, P.comp_assoc]
  congr 1
  have h1 : P.atPos m (P.tnJwPA n r) r (by omega : m + r + r = k + r)
      (by omega : m + r + r = k + r) =
      P.atPos 0 (P.atPos m (P.tnJwPA n r) 0 (by omega : m + r + 0 = k)
          (by omega : m + r + 0 = k)) r
        (by omega) (by omega) := by
    rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + m = m) (by omega : 0 + r = r)]
  rw [h1, P.atPos_comp]
  congr 1
  exact atPos_tnJwPA_comp_tnJwPA hδ (by omega) (by omega)

private lemma tensor_tnJwPA_comp_nestedCap {n r : ℕ}
    (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0) (hr : r ≤ 2 * n + 1) :
    P.comp (P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n r))
      (P.atPos (2 * n + 1 - r) (P.nestedCap r) 0 (by omega : (2 * n + 1 - r) + (r + r) + 0 =
        (2 * n + 1) + r) (by omega : (2 * n + 1 - r) + 0 + 0 = 2 * n + 1 - r)) =
    P.comp (P.atPos 0 (P.tnJwPA n (2 * n + 1)) r (by omega) (by omega))
      (P.atPos (2 * n + 1 - r) (P.nestedCap r) 0
        (by omega : (2 * n + 1 - r) + (r + r) + 0 = (2 * n + 1) + r)
        (by omega : (2 * n + 1 - r) + 0 + 0 = 2 * n + 1 - r)) := by
  set k := 2 * n + 1
  set m := k - r
  rw [P.tensor_eq_comp_atPos, P.comp_assoc]
  have hrm := P.rightMate_slide_cap_left (P.tnJwPA n r)
  rw [rightMate_tnJwPA hδ (by omega)] at hrm
  have hrm_pos := congrArg (fun u ↦ P.atPos m u 0 (by omega : m + (r + r) + 0 = k + r)
      (by omega : m + 0 + 0 = m)) hrm.symm
  rw [← P.atPos_comp m (P.atPos r (P.tnJwPA n r) 0 _ _) (P.nestedCap r) 0
      (by omega : m + (r + r) + 0 = k + r) (by omega : m + (r + r) + 0 = k + r)
      (by omega : m + 0 + 0 = m),
    ← P.atPos_comp m (P.atPos 0 (P.tnJwPA n r) r _ _) (P.nestedCap r) 0
      (by omega : m + (r + r) + 0 = k + r) (by omega : m + (r + r) + 0 = k + r)
      (by omega : m + 0 + 0 = m),
    P.atPos_atPos, P.atPos_atPos,
    P.atPos_congr_lr (by omega : m + r = k) (by omega : 0 + 0 = 0),
    P.atPos_congr_lr (by omega : m + 0 = m) (by omega : r + 0 = r)] at hrm_pos
  rw [hrm_pos, ← P.comp_assoc]
  congr 1
  have h1 : P.atPos m (P.tnJwPA n r) r (by omega : m + r + r = k + r)
      (by omega : m + r + r = k + r) =
      P.atPos 0 (P.atPos m (P.tnJwPA n r) 0 (by omega : m + r + 0 = k)
          (by omega : m + r + 0 = k)) r
        (by omega) (by omega) := by
    rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + m = m) (by omega : 0 + r = r)]
  rw [h1, P.atPos_comp]
  congr 1
  exact tnJwPA_comp_atPos_tnJwPA hδ (by omega) (by omega)

lemma tnMirrorD_comp_tnMirrorU {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (r : ℕ) (hr : r ≤ 2 * n + 1) :
    P.comp (tnMirrorD P n r hr) (tnMirrorU P n r hr) = P.tnJwPA n (2 * n + 1 - r) := by
  set k := 2 * n + 1
  set m := k - r
  have hqP : P.comp (P.tnJwPA n k) (P.tnJwPA n k) = P.tnJwPA n k := P.tnJwPA_idem hδ (by omega)
  have hqr : P.comp (P.tnJwPA n r) (P.tnJwPA n r) = P.tnJwPA n r := P.tnJwPA_idem hδ (by omega)
  have hqm : P.comp (P.tnJwPA n m) (P.tnJwPA n m) = P.tnJwPA n m := P.tnJwPA_idem hδ (by omega)
  unfold tnMirrorD tnMirrorU
  rw [P.comp_smul_left, P.comp_assoc, P.comp_assoc,
    ← P.comp_assoc (P.tensor (P.tnJwPA n k) (P.tnJwPA n r))
      (P.tensor (P.tnJwPA n k) (P.tnJwPA n r)),
    P.tensor_comp, hqP, hqr, ← P.comp_assoc (P.atPos m (P.nestedCup r) 0 _ _),
    nestedCup_comp_tensor_tnJwPA hδ hr, P.comp_assoc (P.atPos m (P.nestedCup r) 0 _ _),
    ← P.comp_assoc (P.atPos 0 (P.tnJwPA n k) r _ _)]
  have hpt : P.comp (P.atPos m (P.nestedCup r) 0 (by omega : m + 0 + 0 = m)
        (by omega : m + (r + r) + 0 = m + r + r))
      (P.comp (P.atPos 0 (P.castHom (by omega : k = m + r) (by omega : k = m + r)
          (P.tnJwPA n k)) r (by omega) (by omega : 0 + (m + r) + r = m + (r + r)))
        (P.atPos m (P.nestedCap r) 0 (by omega) (by omega : m + 0 + 0 = m))) =
      P.rightPartialTrace m m r (P.tnJwPA n (m + r)) := by
    rw [P.castHom_tnJwPA n (by omega : k = m + r), P.rightPartialTrace_def]
  have hpt' : P.comp (P.atPos m (P.nestedCup r) 0 (by omega : m + 0 + 0 = m)
        (by omega : m + (r + r) + 0 = k + r))
      (P.comp (P.atPos 0 (P.tnJwPA n k) r (by omega) (by omega : 0 + k + r = k + r))
        (P.atPos m (P.nestedCap r) 0 (by omega) (by omega : m + 0 + 0 = m))) =
      (tnQNum n (m + r + 1) * Ring.inverse (tnQNum n (m + 1))) • P.tnJwPA n m := by
    have h1 := congrArg (P.castHom rfl rfl) hpt
    rw [← P.castHom_comp (hb := (by omega : m + r + r = k + r)),
      ← P.castHom_comp (hb := (by omega : m + (r + r) = k + r)),
      P.castHom_atPos, P.castHom_atPos, P.castHom_atPos, P.atPos_castHom,
      P.castHom_rfl] at h1
    rw [h1, P.nestedPartialTrace_tnJwPA hδ m r (by omega) (by omega)]
  rw [← P.comp_assoc (P.atPos m (P.nestedCup r) 0 _ _), hpt', P.comp_smul_left, P.comp_smul_right,
    hqm, hqm, smul_smul, show m + r + 1 = 2 * n + 2 by omega, tnQNum_top_one, one_mul,
    Ring.inverse_eq_inv', mul_inv_cancel₀ (tnQNum_ne_zero (by omega) (by omega)), one_smul]

private lemma tb_tnJwPA_wenzl_succ (P : UnshadedPlanarAlgebra) (n t : ℕ) (ht : 1 ≤ t) :
    P.tnJwPA n (t + 1) =
      P.atPos 0 (P.tnJwPA n t) 1 (by omega) (by omega) -
        (tnQNum n t * Ring.inverse (tnQNum n (t + 1))) •
          P.comp (P.atPos 0 (P.tnJwPA n t) 1 (by omega) (by omega))
            (P.comp (P.eAt (t + 1) (t - 1) (by omega))
              (P.atPos 0 (P.tnJwPA n t) 1 (by omega) (by omega))) := by
  have ht_eq : (t - 1) + 2 = t + 1 := by omega
  have h0 := P.tnJwPA_succ_succ n (t - 1)
  have h1 := congrArg (P.castHom ht_eq ht_eq) h0
  rw [P.castHom_tnJwPA n ht_eq, P.castHom_sub, P.castHom_smul, P.castHom_atPos,
    ← P.castHom_comp (hb := ht_eq), ← P.castHom_comp (hb := ht_eq),
    P.castHom_atPos] at h1
  have hcast_jw : P.atPos 0 (P.tnJwPA n ((t - 1) + 1)) 1
      (by omega : 0 + ((t - 1) + 1) + 1 = t + 1)
      (by omega : 0 + ((t - 1) + 1) + 1 = t + 1) =
      P.atPos 0 (P.tnJwPA n t) 1 (by omega) (by omega) := by
    have htt : (t - 1) + 1 = t := by omega
    rw [← P.castHom_tnJwPA n htt, P.atPos_castHom]
  have hcast_e : P.castHom ht_eq ht_eq (P.eAt ((t - 1) + 2) (t - 1) (by omega)) =
      P.eAt (t + 1) (t - 1) (by omega) := by
    rw [P.eAt_def, P.eAt_def, P.castHom_atPos,
      P.atPos_congr_lr rfl (by omega : (t - 1) + 2 - (t - 1) - 2 = (t + 1) - (t - 1) - 2)]
  rw [hcast_jw, hcast_e] at h1
  simpa only [show (t - 1) + 1 = t by omega, show (t - 1) + 2 = t + 1 by omega] using h1

private lemma tb_nestedCup_outer (P : UnshadedPlanarAlgebra) (r : ℕ) (hr : 1 ≤ r) :
    P.nestedCup r =
      P.comp P.cup (P.atPos 1 (P.nestedCup (r - 1)) 1 (by omega : 1 + 0 + 1 = 2)
        (by omega : 1 + ((r - 1) + (r - 1)) + 1 = r + r)) := by
  have h := nestedCup_add_tn P 1 (r - 1)
  have h1r : 1 + (r - 1) = r := by omega
  have hcast : ∀ {a b : ℕ} (hab : a = b),
      P.castHom rfl (by rw [hab]) (P.nestedCup a) = P.nestedCup b := by rintro _ _ rfl; simp
  have h' := congrArg (P.castHom rfl (by omega : 1 + (r - 1) + (1 + (r - 1)) = r + r)) h
  rw [hcast h1r, P.nestedCup_one, ← P.castHom_comp (hb := rfl), P.castHom_rfl, P.castHom_atPos]
    at h'
  exact h'

private lemma tb_nestedCap_outer (P : UnshadedPlanarAlgebra) (r : ℕ) (hr : 1 ≤ r) :
    P.nestedCap r =
      P.comp (P.atPos 1 (P.nestedCap (r - 1)) 1 (by omega : 1 + ((r - 1) + (r - 1)) + 1 = r + r)
        (by omega : 1 + 0 + 1 = 2)) P.cap := by
  have h := nestedCap_add_tn P 1 (r - 1)
  have h1r : 1 + (r - 1) = r := by omega
  have hcast : ∀ {a b : ℕ} (hab : a = b),
      P.castHom (by rw [hab]) rfl (P.nestedCap a) = P.nestedCap b := by rintro _ _ rfl; simp
  have h' := congrArg (P.castHom (by omega : 1 + (r - 1) + (1 + (r - 1)) = r + r) rfl) h
  rw [hcast h1r, P.nestedCap_one, ← P.castHom_comp (hb := rfl), P.castHom_rfl, P.castHom_atPos]
    at h'
  exact h'

private lemma tb_nestedCup_succ (P : UnshadedPlanarAlgebra) (r : ℕ) :
    P.nestedCup (r + 1) =
      P.comp P.cup (P.atPos 1 (P.nestedCup r) 1 (by omega : 1 + 0 + 1 = 2)
        (by omega : 1 + (r + r) + 1 = (r + 1) + (r + 1))) :=
  tb_nestedCup_outer P (r + 1) (by omega)

private lemma tb_nestedCap_succ (P : UnshadedPlanarAlgebra) (r : ℕ) :
    P.nestedCap (r + 1) =
      P.comp (P.atPos 1 (P.nestedCap r) 1 (by omega : 1 + (r + r) + 1 = (r + 1) + (r + 1))
        (by omega : 1 + 0 + 1 = 2)) P.cap :=
  tb_nestedCap_outer P (r + 1) (by omega)

private lemma tb_atPos_tensor_one (P : UnshadedPlanarAlgebra) (n r : ℕ) :
    let k := 2 * n + 1
    P.atPos 0 (P.tensor (P.tnJwPA n k) (P.tnJwPA n r)) 1
      (by omega : 0 + (k + r) + 1 = k + (r + 1))
      (by omega : 0 + (k + r) + 1 = k + (r + 1)) =
    P.tensor (P.tnJwPA n k) (P.atPos 0 (P.tnJwPA n r) 1
      (by omega : 0 + r + 1 = r + 1) (by omega : 0 + r + 1 = r + 1)) := by
  dsimp only
  rw [P.atPos_zero_left, P.castHom_rfl, P.atPos_zero_left, P.castHom_rfl,
    ← P.tensor_assoc_castHom, P.castHom_rfl]

private lemma tb_tnMirrorU_eq_no_top {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (r : ℕ) (hr : r ≤ 2 * n + 1) :
    tnMirrorU P n r hr =
      P.comp (P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n r))
        (P.atPos (2 * n + 1 - r) (P.nestedCap r) 0 (by omega) (by omega)) := by
  set k := 2 * n + 1
  set m := k - r
  unfold tnMirrorU
  have hcomm := P.atPos_comm 0 (P.tnJwPA n m) 0 (P.nestedCap r) 0
    (by omega : 0 + m + (0 + (r + r) + 0) = k + r)
    (by omega : 0 + m + (0 + (r + r) + 0) = k + r)
    (by omega : 0 + m + 0 + 0 + 0 = m)
    (by omega : 0 + m + 0 + 0 + 0 = m)
  rw [P.atPos_congr_lr rfl (by omega : 0 + (r + r) + 0 = r + r),
    P.atPos_congr_lr (by omega : 0 + m + 0 = m) rfl,
    P.atPos_zero_zero] at hcomm
  rw [← hcomm, ← P.comp_assoc, P.tensor_eq_comp_atPos,
    P.comp_assoc (P.atPos 0 (P.tnJwPA n k) r _ _)]
  have hcomm2 := P.atPos_comm 0 (P.tnJwPA n m) (k - m) (P.tnJwPA n r) 0
    (by omega : 0 + m + (k - m + r + 0) = k + r)
    (by omega : 0 + m + (k - m + r + 0) = k + r)
    (by omega : 0 + m + (k - m) + r + 0 = k + r)
    (by omega : 0 + m + (k - m) + r + 0 = k + r)
  rw [P.atPos_congr_lr rfl (by omega : k - m + r + 0 = r + r),
    P.atPos_congr_lr (by omega : 0 + m + (k - m) = k) rfl] at hcomm2
  rw [← hcomm2, ← P.comp_assoc (P.atPos 0 (P.tnJwPA n k) r _ _)]
  have habs : P.comp (P.atPos 0 (P.tnJwPA n k) r
        (by omega : 0 + k + r = k + r) (by omega : 0 + k + r = k + r))
      (P.atPos 0 (P.tnJwPA n m) (r + r) (by omega : 0 + m + (r + r) = k + r)
        (by omega : 0 + m + (r + r) = k + r)) =
      P.atPos 0 (P.tnJwPA n k) r (by omega : 0 + k + r = k + r)
        (by omega : 0 + k + r = k + r) := by
    have h3 : P.atPos 0 (P.tnJwPA n m) (r + r)
        (by omega : 0 + m + (r + r) = k + r)
        (by omega : 0 + m + (r + r) = k + r) =
        P.atPos 0 (P.atPos 0 (P.tnJwPA n m) r (by omega : 0 + m + r = k)
          (by omega : 0 + m + r = k)) r (by omega) (by omega) := by
      rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : r + r = r + r)]
    rw [h3, P.atPos_comp]
    congr 1
    exact tnJwPA_comp_atPos_tnJwPA hδ (by omega) (by omega)
  rw [habs, ← P.tensor_eq_comp_atPos]

private lemma tb_tnMirrorD_eq_no_bot {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (r : ℕ) (hr : r ≤ 2 * n + 1) :
    tnMirrorD P n r hr =
      tnQNum n (2 * n + 1 - r + 1) •
        P.comp (P.atPos (2 * n + 1 - r) (P.nestedCup r) 0 (by omega) (by omega))
          (P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n r)) := by
  set k := 2 * n + 1
  set m := k - r
  unfold tnMirrorD
  congr 1
  have hcomm := (P.atPos_comm 0 (P.tnJwPA n m) 0 (P.nestedCup r) 0
    (by omega : 0 + m + (0 + 0 + 0) = m)
    (by omega : 0 + m + (0 + 0 + 0) = m)
    (by omega : 0 + m + 0 + (r + r) + 0 = k + r)
    (by omega : 0 + m + 0 + (r + r) + 0 = k + r)).symm
  rw [P.atPos_zero_zero, P.atPos_congr_lr (by omega : 0 + m + 0 = m) rfl,
    P.atPos_congr_lr rfl (by omega : 0 + (r + r) + 0 = r + r)] at hcomm
  rw [← P.comp_assoc, ← hcomm, P.comp_assoc, tensor_eq_comp_atPos_rev]
  have hcomm2 := (P.atPos_comm 0 (P.tnJwPA n m) (k - m) (P.tnJwPA n r) 0
    (by omega : 0 + m + (k - m + r + 0) = k + r)
    (by omega : 0 + m + (k - m + r + 0) = k + r)
    (by omega : 0 + m + (k - m) + r + 0 = k + r)
    (by omega : 0 + m + (k - m) + r + 0 = k + r)).symm
  rw [P.atPos_congr_lr rfl (by omega : k - m + r + 0 = r + r),
    P.atPos_congr_lr (by omega : 0 + m + (k - m) = k) rfl] at hcomm2
  rw [← P.comp_assoc (P.atPos 0 (P.tnJwPA n m) (r + r) _ _), ← hcomm2,
    P.comp_assoc (P.atPos k (P.tnJwPA n r) 0 _ _)]
  have habs : P.comp (P.atPos 0 (P.tnJwPA n m) (r + r)
        (by omega : 0 + m + (r + r) = k + r) (by omega : 0 + m + (r + r) = k + r))
      (P.atPos 0 (P.tnJwPA n k) r (by omega : 0 + k + r = k + r)
        (by omega : 0 + k + r = k + r)) =
      P.atPos 0 (P.tnJwPA n k) r (by omega : 0 + k + r = k + r)
        (by omega : 0 + k + r = k + r) := by
    have h3 : P.atPos 0 (P.tnJwPA n m) (r + r)
        (by omega : 0 + m + (r + r) = k + r)
        (by omega : 0 + m + (r + r) = k + r) =
        P.atPos 0 (P.atPos 0 (P.tnJwPA n m) r (by omega : 0 + m + r = k)
          (by omega : 0 + m + r = k)) r (by omega) (by omega) := by
      rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + 0 = 0) rfl]
    rw [h3, P.atPos_comp]
    congr 1
    exact atPos_tnJwPA_comp_tnJwPA hδ (by omega) (by omega)
  rw [habs, ← tensor_eq_comp_atPos_rev]

private lemma tb_cross_D_abs {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (r : ℕ) (hr2 : r < 2 * n + 1) :
    let k := 2 * n + 1
    let m := k - r
    P.comp (P.atPos 0 (tnMirrorD P n r (by omega)) 1 (by omega : 0 + m + 1 = m + 1)
        (by omega : 0 + (k + r) + 1 = k + (r + 1)))
      (P.atPos k (P.atPos 0 (P.tnJwPA n r) 1 (by omega : 0 + r + 1 = r + 1)
        (by omega : 0 + r + 1 = r + 1)) 0 (by omega) (by omega)) =
    P.atPos 0 (tnMirrorD P n r (by omega)) 1 (by omega : 0 + m + 1 = m + 1)
      (by omega : 0 + (k + r) + 1 = k + (r + 1)) := by
  dsimp only
  set k := 2 * n + 1
  have heq : P.atPos k (P.atPos 0 (P.tnJwPA n r) 1 (by omega : 0 + r + 1 = r + 1)
        (by omega : 0 + r + 1 = r + 1)) 0 (by omega : k + (r + 1) + 0 = k + (r + 1))
        (by omega : k + (r + 1) + 0 = k + (r + 1)) =
      P.atPos 0 (P.atPos k (P.tnJwPA n r) 0 (by omega : k + r + 0 = k + r)
        (by omega : k + r + 0 = k + r)) 1 (by omega) (by omega) := by
    rw [P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : k + 0 = 0 + k) (by omega : 1 + 0 = 0 + 1)]
  rw [heq, P.atPos_comp]
  congr 1
  unfold tnMirrorD
  rw [P.comp_smul_left, P.comp_assoc, P.comp_assoc]
  congr 3
  rw [P.tensor_eq_comp_atPos, P.comp_assoc, P.atPos_comp, P.tnJwPA_idem hδ (by omega)]

private lemma tb_cross_U_abs {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (r : ℕ) (hr2 : r < 2 * n + 1) :
    let k := 2 * n + 1
    let m := k - r
    P.comp (P.atPos k (P.atPos 0 (P.tnJwPA n r) 1 (by omega : 0 + r + 1 = r + 1)
        (by omega : 0 + r + 1 = r + 1)) 0 (by omega : k + (r + 1) + 0 = k + (r + 1))
        (by omega : k + (r + 1) + 0 = k + (r + 1)))
      (P.atPos 0 (tnMirrorU P n r (by omega)) 1 (by omega : 0 + (k + r) + 1 = k + (r + 1))
        (by omega : 0 + m + 1 = m + 1)) =
    P.atPos 0 (tnMirrorU P n r (by omega)) 1 (by omega : 0 + (k + r) + 1 = k + (r + 1))
      (by omega : 0 + m + 1 = m + 1) := by
  dsimp only
  set k := 2 * n + 1
  have heq : P.atPos k (P.atPos 0 (P.tnJwPA n r) 1 (by omega : 0 + r + 1 = r + 1)
        (by omega : 0 + r + 1 = r + 1)) 0 (by omega : k + (r + 1) + 0 = k + (r + 1))
        (by omega : k + (r + 1) + 0 = k + (r + 1)) =
      P.atPos 0 (P.atPos k (P.tnJwPA n r) 0 (by omega : k + r + 0 = k + r)
        (by omega : k + r + 0 = k + r)) 1 (by omega) (by omega) := by
    rw [P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : k + 0 = 0 + k) (by omega : 1 + 0 = 0 + 1)]
  rw [heq, P.atPos_comp]
  congr 1
  unfold tnMirrorU
  rw [← P.comp_assoc]
  congr 1
  rw [tensor_eq_comp_atPos_rev, ← P.comp_assoc, P.atPos_comp, P.tnJwPA_idem hδ (by omega)]

private lemma tb_cross_top {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < 2 * n + 1) :
    let k := 2 * n + 1
    let m := k - r
    P.comp (P.atPos 0 (tnMirrorD P n r (by omega)) 1 (by omega : 0 + m + 1 = m + 1)
        (by omega : 0 + (k + r) + 1 = k + (r + 1)))
      (P.atPos (k + r - 1) P.cap 0 (by omega) (by omega : (k + r - 1) + 0 + 0 = k + (r - 1))) =
    tnQNum n (m + 1) •
      P.comp (P.atPos 0 (P.tnJwPA n m) 1 (by omega : 0 + m + 1 = m + 1)
          (by omega : 0 + m + 1 = m + 1))
        (P.comp (P.atPos (m + 1) (P.nestedCup (r - 1)) 0 (by omega)
            (by omega : (m + 1) + ((r - 1) + (r - 1)) + 0 = k + (r - 1)))
          (P.atPos 0 (P.tnJwPA n k) (r - 1) (by omega) (by omega))) := by
  dsimp only
  set k := 2 * n + 1
  set m := k - r
  unfold tnMirrorD
  rw [P.atPos_smul, P.comp_smul_left]
  congr 1
  rw [← P.atPos_comp 0 (P.tnJwPA n m) _ 1 (by omega) (by omega : 0 + m + 1 = m + 1) (by omega),
    nestedCup_comp_tensor_tnJwPA hδ (by omega),
    ← P.atPos_comp 0 (P.atPos m (P.nestedCup r) 0 _ _) (P.atPos 0 (P.tnJwPA n k) r _ _) 1
      (by omega) (by omega : 0 + (k + r) + 1 = k + (r + 1)) (by omega),
    P.comp_assoc, P.comp_assoc]
  congr 1
  rw [P.atPos_atPos, P.atPos_atPos,
    P.atPos_congr_lr (by omega : 0 + m = m) (by omega : 0 + 1 = 1),
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : r + 1 = r + 1)]
  have hcomm_cap := P.atPos_comm 0 (P.tnJwPA n k) (r - 1) P.cap 0
    (by omega : 0 + k + (r - 1 + 2 + 0) = k + (r + 1))
    (by omega : 0 + k + (r - 1 + 2 + 0) = k + (r + 1))
    (by omega : 0 + k + (r - 1) + 0 + 0 = k + (r - 1))
    (by omega : 0 + k + (r - 1) + 0 + 0 = k + (r - 1))
  rw [P.atPos_congr_lr rfl (by omega : r - 1 + 2 + 0 = r + 1),
    P.atPos_congr_lr (by omega : 0 + k + (r - 1) = k + r - 1) rfl,
    P.atPos_congr_lr rfl (by omega : r - 1 + 0 + 0 = r - 1)] at hcomm_cap
  rw [hcomm_cap, ← P.comp_assoc]
  congr 1
  rw [tb_nestedCup_outer P r hr1,
    ← P.atPos_comp m P.cup (P.atPos 1 (P.nestedCup (r - 1)) 1 _ _) 1
      (by omega) (by omega : m + 2 + 1 = m + 3) (by omega),
    P.atPos_atPos, P.atPos_congr_lr (by omega : m + 1 = m + 1) (by omega : 1 + 1 = 2),
    P.comp_assoc]
  have hcomm2 := P.atPos_comm (m + 1) (P.nestedCup (r - 1)) 0 P.cap 0
    (by omega : (m + 1) + 0 + (0 + 2 + 0) = m + 3)
    (by omega : (m + 1) + ((r - 1) + (r - 1)) + (0 + 2 + 0) = k + (r + 1))
    (by omega : (m + 1) + 0 + 0 + 0 + 0 = m + 1)
    (by omega : (m + 1) + ((r - 1) + (r - 1)) + 0 + 0 + 0 = k + (r - 1))
  rw [P.atPos_congr_lr rfl (by omega : 0 + 2 + 0 = 2),
    P.atPos_congr_lr (by omega : (m + 1) + ((r - 1) + (r - 1)) + 0 = k + r - 1) rfl,
    P.atPos_congr_lr (by omega : (m + 1) + 0 + 0 = m + 1) rfl,
    P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0)] at hcomm2
  rw [hcomm2, ← P.comp_assoc, P.atPos_zig_left m 0 (m + 1) (by omega), P.id_comp]

private lemma tb_cross_bot {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < 2 * n + 1) :
    let k := 2 * n + 1
    let m := k - r
    P.comp (P.atPos (k + r - 1) P.cup 0 (by omega : (k + r - 1) + 0 + 0 = k + (r - 1))
        (by omega : (k + r - 1) + 2 + 0 = k + (r + 1)))
      (P.atPos 0 (tnMirrorU P n r (by omega)) 1 (by omega : 0 + (k + r) + 1 = k + (r + 1))
        (by omega : 0 + m + 1 = m + 1)) =
    P.comp (P.atPos 0 (P.tnJwPA n k) (r - 1) (by omega) (by omega))
      (P.comp (P.atPos (m + 1) (P.nestedCap (r - 1)) 0
          (by omega : (m + 1) + ((r - 1) + (r - 1)) + 0 = k + (r - 1))
          (by omega : (m + 1) + 0 + 0 = m + 1))
        (P.atPos 0 (P.tnJwPA n m) 1 (by omega) (by omega))) := by
  dsimp only
  set k := 2 * n + 1
  set m := k - r
  unfold tnMirrorU
  rw [← P.comp_assoc (P.tensor (P.tnJwPA n k) (P.tnJwPA n r)),
    tensor_tnJwPA_comp_nestedCap hδ (by omega),
    ← P.atPos_comp 0 (P.comp (P.atPos 0 (P.tnJwPA n k) r _ _) (P.atPos m (P.nestedCap r) 0 _ _))
      (P.tnJwPA n m) 1 (by omega : 0 + (k + r) + 1 = k + (r + 1))
      (by omega : 0 + m + 1 = m + 1) (by omega : 0 + m + 1 = m + 1),
    ← P.atPos_comp 0 (P.atPos 0 (P.tnJwPA n k) r _ _) (P.atPos m (P.nestedCap r) 0 _ _) 1
      (by omega : 0 + (k + r) + 1 = k + (r + 1))
      (by omega : 0 + (k + r) + 1 = k + (r + 1)) (by omega : 0 + m + 1 = m + 1),
    ← P.comp_assoc, ← P.comp_assoc, ← P.comp_assoc (P.atPos 0 (P.tnJwPA n k) (r - 1) _ _)]
  congr 1
  rw [P.atPos_atPos, P.atPos_atPos,
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : r + 1 = r + 1),
    P.atPos_congr_lr (by omega : 0 + m = m) (by omega : 0 + 1 = 1)]
  have hcomm_cup := (P.atPos_comm 0 (P.tnJwPA n k) (r - 1) P.cup 0
    (by omega : 0 + k + (r - 1 + 0 + 0) = k + (r - 1))
    (by omega : 0 + k + (r - 1 + 0 + 0) = k + (r - 1))
    (by omega : 0 + k + (r - 1) + 2 + 0 = k + (r + 1))
    (by omega : 0 + k + (r - 1) + 2 + 0 = k + (r + 1))).symm
  rw [P.atPos_congr_lr rfl (by omega : r - 1 + 0 + 0 = r - 1),
    P.atPos_congr_lr (by omega : 0 + k + (r - 1) = k + r - 1) rfl,
    P.atPos_congr_lr rfl (by omega : r - 1 + 2 + 0 = r + 1)] at hcomm_cup
  rw [hcomm_cup, P.comp_assoc]
  congr 1
  rw [tb_nestedCap_outer P r hr1,
    ← P.atPos_comp m (P.atPos 1 (P.nestedCap (r - 1)) 1 _ _) P.cap 1
      (by omega) (by omega : m + 2 + 1 = m + 3) (by omega),
    P.atPos_atPos, P.atPos_congr_lr (by omega : m + 1 = m + 1) (by omega : 1 + 1 = 2),
    ← P.comp_assoc]
  have hcomm2 := (P.atPos_comm (m + 1) (P.nestedCap (r - 1)) 0 P.cup 0
    (by omega : (m + 1) + ((r - 1) + (r - 1)) + (0 + 0 + 0) = k + (r - 1))
    (by omega : (m + 1) + 0 + (0 + 0 + 0) = m + 1)
    (by omega : (m + 1) + ((r - 1) + (r - 1)) + 0 + 2 + 0 = k + (r + 1))
    (by omega : (m + 1) + 0 + 0 + 2 + 0 = m + 3)).symm
  rw [P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
    P.atPos_congr_lr (by omega : (m + 1) + ((r - 1) + (r - 1)) + 0 = k + r - 1) rfl,
    P.atPos_congr_lr (by omega : (m + 1) + 0 + 0 = m + 1) rfl,
    P.atPos_congr_lr rfl (by omega : 0 + 2 + 0 = 2)] at hcomm2
  rw [hcomm2, P.comp_assoc,
    P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
    P.atPos_congr_lr (by omega : m + 1 + 0 + 0 = m + 1) rfl,
    P.atPos_zig_right m 0 (m + 1) (by omega), P.comp_id]

/-- Key vanishing identity for the induction step of `tnMirrorU_comp_tnMirrorD`:
for `1 ≤ r < 2n + 1`, `f^{(m + 1)} ∘ (d r ▷ 1) ∘ (1_k ⊗ f^{(r + 1)}) ∘ (u r ▷ 1) ∘ f^{(m + 1)} = 0`
where `m = 2n + 1 - r`. -/
private lemma tnMirror_cross_vanish {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < 2 * n + 1) :
    let k := 2 * n + 1
    let m := k - r
    P.comp (P.tnJwPA n (m + 1))
      (P.comp (P.atPos 0 (tnMirrorD P n r (by omega)) 1 (by omega : 0 + m + 1 = m + 1)
          (by omega : 0 + (k + r) + 1 = k + (r + 1)))
        (P.comp (P.atPos k (P.tnJwPA n (r + 1)) 0 (by omega)
            (by omega : k + (r + 1) + 0 = k + (r + 1)))
          (P.comp (P.atPos 0 (tnMirrorU P n r (by omega)) 1 (by omega) (by omega))
            (P.tnJwPA n (m + 1))))) = 0 := by
  dsimp only
  set k := 2 * n + 1
  set m := k - r
  have hterm1 : P.comp (P.tnJwPA n (m + 1))
      (P.comp (P.atPos 0 (tnMirrorD P n r (by omega)) 1 (by omega)
          (by omega : 0 + (k + r) + 1 = k + (r + 1)))
        (P.comp (P.atPos 0 (tnMirrorU P n r (by omega)) 1 (by omega) (by omega))
          (P.tnJwPA n (m + 1)))) = P.tnJwPA n (m + 1) := by
    rw [← P.comp_assoc (P.atPos 0 (tnMirrorD P n r _) 1 _ _),
      P.atPos_comp, tnMirrorD_comp_tnMirrorU hδ r (by omega),
      ← P.comp_assoc (P.tnJwPA n (m + 1)),
      tnJwPA_comp_atPos_tnJwPA hδ (by omega) (by omega), P.tnJwPA_idem hδ (by omega)]
  rw [tb_tnJwPA_wenzl_succ P n r hr1, P.atPos_sub, P.atPos_smul, P.comp_sub_left,
    P.comp_sub_right, P.comp_sub_right, P.comp_smul_left, P.comp_smul_right, P.comp_smul_right,
    ← P.comp_assoc (P.atPos 0 (tnMirrorD P n r _) 1 _ _), tb_cross_D_abs hδ r hr2, hterm1]
  rw [← P.atPos_comp k (P.atPos 0 (P.tnJwPA n r) 1 _ _) _ 0 (by omega)
      (by omega : k + (r + 1) + 0 = k + (r + 1)) (by omega),
    ← P.atPos_comp k (P.eAt (r + 1) (r - 1) (by omega)) (P.atPos 0 (P.tnJwPA n r) 1 _ _) 0
      (by omega) (by omega : k + (r + 1) + 0 = k + (r + 1)) (by omega),
    ← P.comp_assoc (P.atPos 0 (tnMirrorD P n r _) 1 _ _),
    ← P.comp_assoc (P.atPos 0 (tnMirrorD P n r _) 1 _ _), tb_cross_D_abs hδ r hr2]
  simp only [P.comp_assoc]
  rw [← P.comp_assoc (P.atPos k (P.atPos 0 (P.tnJwPA n r) 1 _ _) 0 _ _)
      (P.atPos 0 (tnMirrorU P n r _) 1 _ _), tb_cross_U_abs hδ r hr2]
  have he_pos : P.atPos k (P.eAt (r + 1) (r - 1) (by omega)) 0
      (by omega : k + (r + 1) + 0 = k + (r + 1))
      (by omega : k + (r + 1) + 0 = k + (r + 1)) =
      P.comp (P.atPos (k + r - 1) P.cap 0
          (by omega : (k + r - 1) + 2 + 0 = k + (r + 1))
          (by omega : (k + r - 1) + 0 + 0 = k + (r - 1)))
        (P.atPos (k + r - 1) P.cup 0 (by omega : (k + r - 1) + 0 + 0 = k + (r - 1))
          (by omega : (k + r - 1) + 2 + 0 = k + (r + 1))) := by
    rw [P.eAt_eq_comp_cap_cup, ← P.atPos_comp k _ _ 0 (by omega)
        (by omega : k + ((r + 1) - 2) + 0 = k + (r - 1)) (by omega),
      P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : k + (r - 1) = k + r - 1)
        (by omega : r + 1 - (r - 1) - 2 + 0 = 0),
      P.atPos_congr_lr (by omega : k + (r - 1) = k + r - 1)
        (by omega : r + 1 - (r - 1) - 2 + 0 = 0)]
  rw [he_pos, ← P.comp_assoc (P.atPos 0 (tnMirrorD P n r _) 1 _ _),
    ← P.comp_assoc (P.atPos 0 (tnMirrorD P n r _) 1 _ _), tb_cross_top hδ r hr1 hr2,
    P.comp_assoc (tnQNum n (m + 1) • _),
    ← P.comp_assoc (P.atPos (k + r - 1) P.cup 0 _ _), tb_cross_bot hδ r hr1 hr2,
    P.comp_smul_left, P.comp_smul_right, smul_smul]
  simp only [P.comp_assoc]
  rw [← P.comp_assoc (P.tnJwPA n (m + 1)) (P.atPos 0 (P.tnJwPA n m) 1 _ _),
    tnJwPA_comp_atPos_tnJwPA hδ (by omega) (by omega),
    atPos_tnJwPA_comp_tnJwPA hδ (by omega) (by omega),
    ← P.comp_assoc (P.atPos 0 (P.tnJwPA n k) (r - 1) _ _) (P.atPos 0 (P.tnJwPA n k) (r - 1) _ _),
    P.atPos_comp, P.tnJwPA_idem hδ (by omega)]
  have hpt : P.comp (P.atPos (m + 1) (P.nestedCup (r - 1)) 0 (by omega)
        (by omega : (m + 1) + ((r - 1) + (r - 1)) + 0 = k + (r - 1)))
      (P.comp (P.atPos 0 (P.tnJwPA n k) (r - 1) (by omega : 0 + k + (r - 1) = k + (r - 1))
          (by omega : 0 + k + (r - 1) = k + (r - 1)))
        (P.atPos (m + 1) (P.nestedCap (r - 1)) 0 (by omega) (by omega))) =
      (tnQNum n (m + 1 + (r - 1) + 1) * Ring.inverse (tnQNum n (m + 2))) • P.tnJwPA n (m + 1) := by
    have hpt0 : P.comp (P.atPos (m + 1) (P.nestedCup (r - 1)) 0 (by omega)
          (by omega : (m + 1) + ((r - 1) + (r - 1)) + 0 = (m + 1) + (r - 1) + (r - 1)))
        (P.comp (P.atPos 0 (P.castHom (by omega : k = (m + 1) + (r - 1))
            (by omega : k = (m + 1) + (r - 1)) (P.tnJwPA n k)) (r - 1) (by omega)
            (by omega : 0 + ((m + 1) + (r - 1)) + (r - 1) = (m + 1) + ((r - 1) + (r - 1))))
          (P.atPos (m + 1) (P.nestedCap (r - 1)) 0 (by omega) (by omega))) =
        P.rightPartialTrace (m + 1) (m + 1) (r - 1) (P.tnJwPA n ((m + 1) + (r - 1))) := by
      rw [P.castHom_tnJwPA n (by omega : k = (m + 1) + (r - 1)), P.rightPartialTrace_def]
    have h1 := congrArg (P.castHom rfl rfl) hpt0
    rw [← P.castHom_comp (hb := (by omega : (m + 1) + (r - 1) + (r - 1) = k + (r - 1))),
      ← P.castHom_comp (hb := (by omega : (m + 1) + ((r - 1) + (r - 1)) = k + (r - 1))),
      P.castHom_atPos, P.castHom_atPos, P.castHom_atPos, P.atPos_castHom, P.castHom_rfl] at h1
    rw [h1, P.nestedPartialTrace_tnJwPA hδ (m + 1) (r - 1) (by omega) (by omega)]
  rw [← P.comp_assoc (P.atPos 0 (P.tnJwPA n k) (r - 1) _ _)
      (P.atPos (m + 1) (P.nestedCap (r - 1)) 0 _ _),
    ← P.comp_assoc (P.atPos (m + 1) (P.nestedCup (r - 1)) 0 _ _), hpt,
    P.comp_smul_left, P.comp_smul_right, P.tnJwPA_idem hδ (by omega), P.tnJwPA_idem hδ (by omega),
    smul_smul]
  have hcoef : (tnQNum n r * Ring.inverse (tnQNum n (r + 1)) * tnQNum n (m + 1)) *
      (tnQNum n (m + 1 + (r - 1) + 1) * Ring.inverse (tnQNum n (m + 2))) = 1 := by
    have hsym1 : tnQNum n (m + 1) = tnQNum n (r + 1) := by
      have h := tnQNum_symm (n := n) (m := r + 1) (by omega)
      simpa only [show 2 * n + 3 - (r + 1) = m + 1 by omega] using h
    have hsym2 : tnQNum n (m + 2) = tnQNum n r := by
      have h := tnQNum_symm (n := n) (m := r) (by omega)
      simpa only [show 2 * n + 3 - r = m + 2 by omega] using h
    rw [show m + 1 + (r - 1) + 1 = 2 * n + 2 by omega, tnQNum_top_one, one_mul, hsym1, hsym2,
      Ring.inverse_eq_inv']
    have hr0 : tnQNum n r ≠ 0 := tnQNum_ne_zero (by omega) (by omega)
    have hr1' : tnQNum n (r + 1) ≠ 0 := tnQNum_ne_zero (by omega) (by omega)
    field_simp
  rw [hcoef, one_smul, sub_self]

private lemma tb_step_hu_cap {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (r : ℕ) (hr : r + 1 ≤ 2 * n + 1) :
    let k := 2 * n + 1
    let m := k - r
    P.comp (P.atPos k (P.tnJwPA n (r + 1)) 0
        (by omega : k + (r + 1) + 0 = k + (r + 1))
        (by omega : k + (r + 1) + 0 = k + (r + 1)))
      (P.comp (P.atPos 0 (tnMirrorU P n r (by omega)) 1
          (by omega : 0 + (k + r) + 1 = k + (r + 1)) (by omega : 0 + m + 1 = m + 1))
        (P.atPos (m - 1) P.cap 0 (by omega) (by omega : (m - 1) + 0 + 0 = k - (r + 1)))) =
    P.comp (tnMirrorU P n (r + 1) hr) (P.tnJwPA n (k - (r + 1))) := by
  dsimp only
  set k := 2 * n + 1
  set m := k - r
  have hcap_merge : P.comp (P.atPos 0 (P.atPos m (P.nestedCap r) 0
          (by omega : m + (r + r) + 0 = k + r) (by omega : m + 0 + 0 = m))
        1 (by omega : 0 + (k + r) + 1 = k + (r + 1)) (by omega : 0 + m + 1 = m + 1))
      (P.atPos (m - 1) P.cap 0 (by omega : (m - 1) + 2 + 0 = m + 1)
        (by omega : (m - 1) + 0 + 0 = k - (r + 1))) =
      P.atPos (k - (r + 1)) (P.nestedCap (r + 1)) 0 (by omega) (by omega) := by
    rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + m = m) (by omega : 0 + 1 = 1),
      tb_nestedCap_succ P r,
      ← P.atPos_comp (k - (r + 1)) (P.atPos 1 (P.nestedCap r) 1 _ _) P.cap 0
        (by omega) (by omega : (k - (r + 1)) + 2 + 0 = m + 1) (by omega),
      P.atPos_atPos,
      P.atPos_congr_lr (by omega : k - (r + 1) + 1 = m) (by omega : 1 + 0 = 1),
      P.atPos_congr_lr (by omega : k - (r + 1) = m - 1) rfl]
  rw [tb_tnMirrorU_eq_no_top hδ r (by omega),
    ← P.atPos_comp 0 (P.tensor (P.tnJwPA n k) (P.tnJwPA n r))
      (P.atPos m (P.nestedCap r) 0 _ _) 1 (by omega)
      (by omega : 0 + (k + r) + 1 = k + (r + 1)) (by omega),
    P.comp_assoc (P.atPos 0 (P.tensor _ _) 1 _ _), hcap_merge]
  have hten : P.comp (P.atPos k (P.tnJwPA n (r + 1)) 0
        (by omega : k + (r + 1) + 0 = k + (r + 1))
        (by omega : k + (r + 1) + 0 = k + (r + 1)))
      (P.atPos 0 (P.tensor (P.tnJwPA n k) (P.tnJwPA n r)) 1
        (by omega : 0 + (k + r) + 1 = k + (r + 1))
        (by omega : 0 + (k + r) + 1 = k + (r + 1))) =
      P.tensor (P.tnJwPA n k) (P.tnJwPA n (r + 1)) := by
    rw [tb_atPos_tensor_one P n r, tensor_eq_comp_atPos_rev, ← P.comp_assoc, P.atPos_comp,
      tnJwPA_comp_atPos_tnJwPA hδ (by omega) (by omega), ← tensor_eq_comp_atPos_rev]
  rw [← P.comp_assoc, hten]
  have hU_rhs : P.comp (tnMirrorU P n (r + 1) hr) (P.tnJwPA n (k - (r + 1))) =
      tnMirrorU P n (r + 1) hr := by
    unfold tnMirrorU
    rw [P.comp_assoc, P.comp_assoc, P.tnJwPA_idem hδ (by omega)]
  rw [hU_rhs, tb_tnMirrorU_eq_no_top hδ (r + 1) hr]

private lemma tb_step_hd_cup {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (r : ℕ) (hr : r + 1 ≤ 2 * n + 1) :
    let k := 2 * n + 1
    let m := k - r
    P.comp (P.atPos (m - 1) P.cup 0 (by omega : (m - 1) + 0 + 0 = k - (r + 1))
        (by omega : (m - 1) + 2 + 0 = m + 1))
      (P.comp (P.atPos 0 (tnMirrorD P n r (by omega)) 1
          (by omega : 0 + m + 1 = m + 1) (by omega : 0 + (k + r) + 1 = k + (r + 1)))
        (P.atPos k (P.tnJwPA n (r + 1)) 0 (by omega) (by omega))) =
    (tnQNum n (m + 1) * Ring.inverse (tnQNum n m)) •
      P.comp (P.tnJwPA n (k - (r + 1))) (tnMirrorD P n (r + 1) hr) := by
  dsimp only
  set k := 2 * n + 1
  set m := k - r
  have hcup_merge : P.comp (P.atPos (m - 1) P.cup 0
        (by omega : (m - 1) + 0 + 0 = k - (r + 1))
        (by omega : (m - 1) + 2 + 0 = m + 1))
      (P.atPos 0 (P.atPos m (P.nestedCup r) 0
          (by omega : m + 0 + 0 = m) (by omega : m + (r + r) + 0 = k + r)) 1
        (by omega : 0 + m + 1 = m + 1) (by omega : 0 + (k + r) + 1 = k + (r + 1))) =
      P.atPos (k - (r + 1)) (P.nestedCup (r + 1)) 0 (by omega) (by omega) := by
    rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + m = m) (by omega : 0 + 1 = 1),
      tb_nestedCup_succ P r,
      ← P.atPos_comp (k - (r + 1)) P.cup (P.atPos 1 (P.nestedCup r) 1 _ _) 0
        (by omega) (by omega : (k - (r + 1)) + 2 + 0 = m + 1) (by omega),
      P.atPos_atPos,
      P.atPos_congr_lr (by omega : k - (r + 1) + 1 = m) (by omega : 1 + 0 = 1),
      P.atPos_congr_lr (by omega : k - (r + 1) = m - 1) rfl]
  rw [tb_tnMirrorD_eq_no_bot hδ r (by omega), P.atPos_smul, P.comp_smul_left, P.comp_smul_right,
    ← P.atPos_comp 0 (P.atPos m (P.nestedCup r) 0 _ _)
      (P.tensor (P.tnJwPA n k) (P.tnJwPA n r)) 1 (by omega)
      (by omega : 0 + (k + r) + 1 = k + (r + 1)) (by omega),
    P.comp_assoc (P.atPos 0 (P.atPos m (P.nestedCup r) 0 _ _) 1 _ _),
    ← P.comp_assoc (P.atPos (m - 1) P.cup 0 _ _), hcup_merge]
  have hten : P.comp (P.atPos 0 (P.tensor (P.tnJwPA n k) (P.tnJwPA n r)) 1
        (by omega : 0 + (k + r) + 1 = k + (r + 1))
        (by omega : 0 + (k + r) + 1 = k + (r + 1)))
      (P.atPos k (P.tnJwPA n (r + 1)) 0 (by omega) (by omega)) =
      P.tensor (P.tnJwPA n k) (P.tnJwPA n (r + 1)) := by
    rw [tb_atPos_tensor_one P n r, P.tensor_eq_comp_atPos, P.comp_assoc, P.atPos_comp,
      atPos_tnJwPA_comp_tnJwPA hδ (by omega) (by omega), ← P.tensor_eq_comp_atPos]
  rw [hten]
  have hD_rhs : P.comp (P.tnJwPA n (k - (r + 1))) (tnMirrorD P n (r + 1) hr) =
      tnMirrorD P n (r + 1) hr := by
    unfold tnMirrorD
    rw [P.comp_smul_right, ← P.comp_assoc, P.tnJwPA_idem hδ (by omega)]
  have hkm : k - (r + 1) + 1 = m := by omega
  rw [hD_rhs, tb_tnMirrorD_eq_no_bot hδ (r + 1) hr, smul_smul,
    hkm, mul_assoc, Ring.inverse_eq_inv',
    inv_mul_cancel₀ (tnQNum_ne_zero (by omega) (by omega)), mul_one]

private lemma tb_step_split {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (r : ℕ) (hr : r + 1 ≤ 2 * n + 1)
    (hih : P.comp (tnMirrorU P n r (by omega)) (tnMirrorD P n r (by omega)) =
      P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n r)) :
    let k := 2 * n + 1
    let m := k - r
    let A : P.Hom (k + (r + 1)) (m + 1) :=
      P.comp (P.atPos k (P.tnJwPA n (r + 1)) 0 (by omega) (by omega))
        (P.comp (P.atPos 0 (tnMirrorU P n r (by omega)) 1
            (by omega : 0 + (k + r) + 1 = k + (r + 1)) (by omega : 0 + m + 1 = m + 1))
          (P.tnJwPA n (m + 1)))
    let B : P.Hom (m + 1) (k + (r + 1)) :=
      P.comp (P.tnJwPA n (m + 1))
        (P.comp (P.atPos 0 (tnMirrorD P n r (by omega)) 1 (by omega : 0 + m + 1 = m + 1)
            (by omega : 0 + (k + r) + 1 = k + (r + 1)))
          (P.atPos k (P.tnJwPA n (r + 1)) 0 (by omega) (by omega)))
    P.tensor (P.tnJwPA n k) (P.tnJwPA n (r + 1)) =
      P.comp A B + P.comp (tnMirrorU P n (r + 1) hr) (tnMirrorD P n (r + 1) hr) := by
  intro k m A B
  set p : P.Hom (k + (r + 1)) (k + (r + 1)) := P.tensor (P.tnJwPA n k) (P.tnJwPA n (r + 1))
  have hp_wrap : p =
      P.comp (P.atPos k (P.tnJwPA n (r + 1)) 0 (by omega) (by omega))
        (P.comp (P.atPos 0 (P.tensor (P.tnJwPA n k) (P.tnJwPA n r)) 1
            (by omega : 0 + (k + r) + 1 = k + (r + 1))
            (by omega : 0 + (k + r) + 1 = k + (r + 1)))
          (P.atPos k (P.tnJwPA n (r + 1)) 0 (by omega) (by omega))) := by
    rw [tb_atPos_tensor_one P n r,
      tensor_eq_comp_atPos_rev (P.tnJwPA n k) (P.atPos 0 (P.tnJwPA n r) 1 _ _),
      ← P.comp_assoc, ← P.comp_assoc (P.atPos k (P.tnJwPA n (r + 1)) 0 _ _),
      P.atPos_comp, tnJwPA_comp_atPos_tnJwPA hδ (by omega) (by omega),
      -- `atPos k jw ≫ atPos 0 jw` is the tensor `p`
      show P.comp (P.atPos k (P.tnJwPA n (r + 1)) 0 (by omega) (by omega))
          (P.atPos 0 (P.tnJwPA n k) (r + 1) (by omega) (by omega)) = p from
        (tensor_eq_comp_atPos_rev _ _).symm]
    dsimp only [p]
    rw [P.tensor_eq_comp_atPos, P.comp_assoc, P.atPos_comp, P.tnJwPA_idem hδ (by omega)]
  have hwenzl_m := eq_add_of_sub_eq (tb_tnJwPA_wenzl_succ P n m (by omega)).symm
  have hu_abs : P.comp (P.atPos 0 (tnMirrorU P n r (by omega)) 1
        (by omega : 0 + (k + r) + 1 = k + (r + 1)) (by omega : 0 + m + 1 = m + 1))
      (P.atPos 0 (P.tnJwPA n m) 1 (by omega : 0 + m + 1 = m + 1)
        (by omega : 0 + m + 1 = m + 1)) =
      P.atPos 0 (tnMirrorU P n r (by omega)) 1 (by omega : 0 + (k + r) + 1 = k + (r + 1))
        (by omega : 0 + m + 1 = m + 1) := by
    rw [P.atPos_comp]; congr 1; unfold tnMirrorU
    rw [P.comp_assoc, P.comp_assoc, P.tnJwPA_idem hδ (by omega)]
  have hd_abs : P.comp (P.atPos 0 (P.tnJwPA n m) 1 (by omega : 0 + m + 1 = m + 1)
        (by omega : 0 + m + 1 = m + 1))
      (P.atPos 0 (tnMirrorD P n r (by omega)) 1 (by omega : 0 + m + 1 = m + 1)
        (by omega : 0 + (k + r) + 1 = k + (r + 1))) =
      P.atPos 0 (tnMirrorD P n r (by omega)) 1 (by omega : 0 + m + 1 = m + 1)
        (by omega : 0 + (k + r) + 1 = k + (r + 1)) := by
    rw [P.atPos_comp]; congr 1; unfold tnMirrorD
    rw [P.comp_smul_right, ← P.comp_assoc, P.tnJwPA_idem hδ (by omega)]
  rw [hp_wrap, ← hih, ← P.atPos_comp 0 (tnMirrorU P n r _) (tnMirrorD P n r _) 1
      (by omega) (by omega : 0 + m + 1 = m + 1) (by omega),
    ← hu_abs, P.comp_assoc (P.atPos 0 (tnMirrorU P n r _) 1 _ _),
    hwenzl_m, P.comp_add_left, P.comp_add_right, P.comp_add_left, P.comp_add_right]
  congr 1
  · dsimp only [A, B]
    simp only [P.comp_assoc]
    rw [← P.comp_assoc (P.tnJwPA n (m + 1)) (P.tnJwPA n (m + 1)), P.tnJwPA_idem hδ (by omega)]
  · rw [P.comp_smul_left, P.comp_smul_right, P.comp_smul_left, P.comp_smul_right,
      P.comp_assoc (P.atPos 0 (P.tnJwPA n m) 1 _ _),
      P.comp_assoc (P.eAt (m + 1) (m - 1) _), hd_abs,
      ← P.comp_assoc (P.atPos 0 (tnMirrorU P n r _) 1 _ _), hu_abs]
    have he_split : P.eAt (m + 1) (m - 1) (by omega) =
        P.comp (P.atPos (m - 1) P.cap 0 (by omega) (by omega : (m - 1) + 0 + 0 = m - 1))
          (P.atPos (m - 1) P.cup 0 (by omega) (by omega)) := by
      rw [P.eAt_eq_comp_cap_cup,
        P.atPos_congr_lr rfl (by omega : (m + 1) - (m - 1) - 2 = 0),
        P.atPos_congr_lr rfl (by omega : (m + 1) - (m - 1) - 2 = 0)]
    rw [he_split]
    simp only [P.comp_assoc]
    rw [tb_step_hd_cup hδ r hr, P.comp_smul_right, P.comp_smul_right, P.comp_smul_right, smul_smul,
      ← P.comp_assoc (P.atPos (m - 1) P.cap 0 _ _) (P.tnJwPA n (k - (r + 1))),
      ← P.comp_assoc (P.atPos 0 (tnMirrorU P n r _) 1 _ _),
      ← P.comp_assoc (P.atPos k (P.tnJwPA n (r + 1)) 0 _ _),
      ← P.comp_assoc (P.atPos 0 (tnMirrorU P n r _) 1 _ _) (P.atPos (m - 1) P.cap 0 _ _),
      ← P.comp_assoc (P.atPos k (P.tnJwPA n (r + 1)) 0 _ _), tb_step_hu_cap hδ r hr]
    have hsc : (tnQNum n m * Ring.inverse (tnQNum n (m + 1))) *
        (tnQNum n (m + 1) * Ring.inverse (tnQNum n m)) = 1 := by
      have hm0 : tnQNum n m ≠ 0 := tnQNum_ne_zero (by omega) (by omega)
      have hm1' : tnQNum n (m + 1) ≠ 0 := tnQNum_ne_zero (by omega) (by omega)
      rw [Ring.inverse_eq_inv']; field_simp
    rw [hsc, one_smul]
    simp only [P.comp_assoc]
    rw [← P.comp_assoc (P.tnJwPA n (k - (r + 1))) (P.tnJwPA n (k - (r + 1))),
      P.tnJwPA_idem hδ (by omega)]
    unfold tnMirrorD
    rw [P.comp_smul_right, P.comp_smul_right, ← P.comp_assoc (P.tnJwPA n (k - (r + 1))),
      P.tnJwPA_idem hδ (by omega), P.comp_smul_right]

/-- **Mirror isomorphism resolution** (`f^{(2n+1)} ⊗ f^{(r)} ≅ f^{(2n+1-r)}`):
in any unshaded planar algebra with `tnJwPA n (2n + 2) = 0`, `tnMirrorU r ∘ tnMirrorD r =
f^{(2n+1)} ⊗ f^{(r)}` for every `r ≤ 2n + 1`. -/
theorem tnMirrorU_comp_tnMirrorD {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (htop : P.tnJwPA n (2 * n + 2) = 0) :
    ∀ (r : ℕ) (hr : r ≤ 2 * n + 1),
      P.comp (tnMirrorU P n r hr) (tnMirrorD P n r hr) =
        P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n r)
  | 0, _ => by
      unfold tnMirrorU tnMirrorD
      simp only [Nat.sub_zero, P.tnJwPA_zero, P.nestedCap_zero, P.nestedCup_zero,
        P.atPos_id, P.id_comp, P.tensor_id_right, tnQNum_top_one, one_smul]
      rw [P.tnJwPA_idem hδ (by omega), P.tnJwPA_idem hδ (by omega)]
  | r + 1, hr => by
      set k := 2 * n + 1
      set m := k - r
      have hih := tnMirrorU_comp_tnMirrorD hδ htop r (by omega)
      let p : P.Hom (k + (r + 1)) (k + (r + 1)) := P.tensor (P.tnJwPA n k) (P.tnJwPA n (r + 1))
      let q : P.Hom (k + (r + 1)) (k + (r + 1)) :=
        P.comp (tnMirrorU P n (r + 1) hr) (tnMirrorD P n (r + 1) hr)
      have hp_idem : P.comp p p = p := by
        dsimp only [p]; rw [P.tensor_comp, P.tnJwPA_idem hδ (by omega), P.tnJwPA_idem hδ (by omega)]
      have hq_idem : P.comp q q = q := by
        dsimp only [q]
        rw [P.comp_assoc, ← P.comp_assoc (tnMirrorD P n (r + 1) hr),
          tnMirrorD_comp_tnMirrorU hδ (r + 1) hr]
        unfold tnMirrorU
        rw [P.comp_assoc, P.comp_assoc, ← P.comp_assoc (P.tnJwPA n (2 * n + 1 - (r + 1))),
          P.tnJwPA_idem hδ (by omega)]
        simp only [P.comp_assoc]
      have hpq : P.comp p q = q := by
        dsimp only [p, q]; unfold tnMirrorU
        rw [← P.comp_assoc, ← P.comp_assoc, P.tensor_comp,
          P.tnJwPA_idem hδ (by omega), P.tnJwPA_idem hδ (by omega)]
      have hqp : P.comp q p = q := by
        dsimp only [p, q]; unfold tnMirrorD
        rw [P.comp_smul_right, P.comp_smul_left, P.comp_assoc, P.comp_assoc, P.comp_assoc,
          P.tensor_comp, P.tnJwPA_idem hδ (by omega), P.tnJwPA_idem hδ (by omega)]
      let A : P.Hom (k + (r + 1)) (m + 1) :=
        P.comp (P.atPos k (P.tnJwPA n (r + 1)) 0 (by omega) (by omega))
          (P.comp (P.atPos 0 (tnMirrorU P n r (by omega)) 1
              (by omega : 0 + (k + r) + 1 = k + (r + 1)) (by omega : 0 + m + 1 = m + 1))
            (P.tnJwPA n (m + 1)))
      let B : P.Hom (m + 1) (k + (r + 1)) :=
        P.comp (P.tnJwPA n (m + 1))
          (P.comp (P.atPos 0 (tnMirrorD P n r (by omega)) 1 (by omega : 0 + m + 1 = m + 1)
              (by omega : 0 + (k + r) + 1 = k + (r + 1)))
            (P.atPos k (P.tnJwPA n (r + 1)) 0 (by omega) (by omega)))
      have hsplit : p = P.comp A B + q := tb_step_split hδ r hr hih
      have hAB_eq : P.comp A B = p - q := eq_sub_of_add_eq hsplit.symm
      have hAB_idem : P.comp (P.comp A B) (P.comp A B) = P.comp A B := by
        rw [hAB_eq, P.comp_sub_left, P.comp_sub_right, P.comp_sub_right,
          hp_idem, hpq, hqp, hq_idem]; abel
      have hBA : P.comp B A = 0 := by
        by_cases hr0 : r = 0
        · subst hr0
          have hm_top : m + 1 = 2 * n + 2 := by omega
          have htop' : P.tnJwPA n (m + 1) = 0 := by
            rw [← P.castHom_tnJwPA n hm_top.symm, htop, P.castHom_zero]
          dsimp only [B]
          rw [htop', P.comp_zero_left, P.comp_zero_left]
        · dsimp only [A, B]
          rw [P.comp_assoc, P.comp_assoc, ← P.comp_assoc (P.atPos k (P.tnJwPA n (r + 1)) 0 _ _),
            P.atPos_comp, P.tnJwPA_idem hδ (by omega)]
          exact tnMirror_cross_vanish hδ r (by omega) (by omega)
      have hAB_zero : P.comp A B = 0 := by
        rw [← hAB_idem, P.comp_assoc A B, ← P.comp_assoc B A, hBA, P.comp_zero_left,
          P.comp_zero_right]
      rw [hAB_zero, zero_add] at hsplit
      exact hsplit.symm

/-! ### Part 3: Boson Cup/Cap and Pure Boson Axioms in Any Planar Algebra -/

/-- Boson cup `0 → (2n + 1) + (2n + 1)` in `P`. -/
noncomputable def tnBosonCup (P : UnshadedPlanarAlgebra) (n : ℕ) :
    P.Hom 0 ((2 * n + 1) + (2 * n + 1)) :=
  P.comp (P.nestedCup (2 * n + 1)) (P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n (2 * n + 1)))

lemma tnBosonCup_def (P : UnshadedPlanarAlgebra) (n : ℕ) :
    tnBosonCup P n =
      P.comp (P.nestedCup (2 * n + 1))
        (P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n (2 * n + 1))) := by rfl

/-- Boson cap `(2n + 1) + (2n + 1) → 0` in `P`. -/
noncomputable def tnBosonCap (P : UnshadedPlanarAlgebra) (n : ℕ) :
    P.Hom ((2 * n + 1) + (2 * n + 1)) 0 :=
  P.comp (P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n (2 * n + 1))) (P.nestedCap (2 * n + 1))

lemma tnBosonCap_def (P : UnshadedPlanarAlgebra) (n : ℕ) :
    tnBosonCap P n =
      P.comp (P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n (2 * n + 1)))
        (P.nestedCap (2 * n + 1)) := by rfl

lemma tnBosonCap_abs_left {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0) :
    P.comp (P.atPos 0 (P.tnJwPA n (2 * n + 1)) (2 * n + 1) (by omega) (by omega))
      (tnBosonCap P n) = tnBosonCap P n := by
  unfold tnBosonCap
  rw [← P.comp_assoc, P.tensor_eq_comp_atPos, ← P.comp_assoc, P.atPos_comp,
    P.tnJwPA_idem hδ (by omega)]

lemma tnBosonCap_abs_right {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0) :
    P.comp (P.atPos (2 * n + 1) (P.tnJwPA n (2 * n + 1)) 0 (by omega) (by omega))
      (tnBosonCap P n) = tnBosonCap P n := by
  unfold tnBosonCap
  rw [← P.comp_assoc, tensor_eq_comp_atPos_rev, ← P.comp_assoc, P.atPos_comp,
    P.tnJwPA_idem hδ (by omega)]

lemma tnBosonCup_comp_cap {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0) :
    P.comp (tnBosonCup P n) (tnBosonCap P n) = P.id 0 := by
  have h := tnMirrorD_comp_tnMirrorU (P := P) hδ (2 * n + 1) le_rfl
  unfold tnMirrorD tnMirrorU at h
  have haux : ∀ (a : ℕ) (ha : a = 0),
      P.comp (tnQNum n (a + 1) • P.comp (P.tnJwPA n a)
        (P.comp (P.atPos a (P.nestedCup (2 * n + 1)) 0 (by omega) (by omega : a + _ + 0 = _))
          (P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n (2 * n + 1)))))
        (P.comp (P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n (2 * n + 1)))
          (P.comp (P.atPos a (P.nestedCap (2 * n + 1)) 0 (by omega : a + _ + 0 = _) (by omega))
            (P.tnJwPA n a))) = P.tnJwPA n a →
      P.comp (tnBosonCup P n) (tnBosonCap P n) = P.id 0 := by
    rintro _ rfl h0
    simp only [zero_add, tnQNum_one, one_smul, P.tnJwPA_zero, P.id_comp, P.comp_id,
      P.atPos_zero_zero] at h0
    unfold tnBosonCup tnBosonCap
    rw [P.comp_assoc, ← P.comp_assoc (P.tensor _ _) (P.tensor _ _), P.tensor_comp,
      P.tnJwPA_idem hδ (by omega), ← P.comp_assoc]
    rw [P.comp_assoc, ← P.comp_assoc (P.tensor _ _) (P.tensor _ _), P.tensor_comp,
      P.tnJwPA_idem hδ (by omega), ← P.comp_assoc] at h0
    exact h0
  exact haux (2 * n + 1 - (2 * n + 1)) (Nat.sub_self _) h

lemma tnBosonCap_comp_cup {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (htop : P.tnJwPA n (2 * n + 2) = 0) :
    P.comp (tnBosonCap P n) (tnBosonCup P n) =
      P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n (2 * n + 1)) := by
  have h := tnMirrorU_comp_tnMirrorD (P := P) hδ htop (2 * n + 1) le_rfl
  unfold tnMirrorU tnMirrorD at h
  have haux : ∀ (a : ℕ) (ha : a = 0),
      P.comp (P.comp (P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n (2 * n + 1)))
        (P.comp (P.atPos a (P.nestedCap (2 * n + 1)) 0 (by omega : a + _ + 0 = _) (by omega))
          (P.tnJwPA n a)))
        (tnQNum n (a + 1) • P.comp (P.tnJwPA n a)
          (P.comp (P.atPos a (P.nestedCup (2 * n + 1)) 0 (by omega) (by omega : a + _ + 0 = _))
            (P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n (2 * n + 1))))) =
        P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n (2 * n + 1)) →
      P.comp (tnBosonCap P n) (tnBosonCup P n) =
        P.tensor (P.tnJwPA n (2 * n + 1)) (P.tnJwPA n (2 * n + 1)) := by
    rintro _ rfl h0
    simp only [zero_add, tnQNum_one, one_smul, P.tnJwPA_zero, P.id_comp, P.comp_id,
      P.atPos_zero_zero] at h0
    exact h0
  exact haux (2 * n + 1 - (2 * n + 1)) (Nat.sub_self _) h

lemma tnBoson_zig_left {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0) :
    P.comp (P.atPos 0 (tnBosonCup P n) (2 * n + 1) (by omega)
        (by omega : 0 + ((2 * n + 1) + (2 * n + 1)) + (2 * n + 1) =
          (2 * n + 1) + ((2 * n + 1) + (2 * n + 1))))
      (P.atPos (2 * n + 1) (tnBosonCap P n) 0 (by omega) (by omega)) =
    P.tnJwPA n (2 * n + 1) := by
  set k := 2 * n + 1
  set qP := P.tnJwPA n k
  have hcup_l : tnBosonCup P n = P.comp (P.nestedCup k) (P.atPos 0 qP k (by omega) (by omega)) := by
    unfold tnBosonCup
    have hs := P.rightMate_slide_cup_right qP
    rw [rightMate_tnJwPA hδ (by omega)] at hs
    rw [tensor_eq_comp_atPos_rev, ← P.comp_assoc, hs, P.comp_assoc, P.atPos_comp,
      P.tnJwPA_idem hδ (by omega)]
  have hcap_r : tnBosonCap P n = P.comp (P.atPos 0 qP k (by omega) (by omega)) (P.nestedCap k) := by
    unfold tnBosonCap
    have hs := P.rightMate_slide_cap_left qP
    rw [rightMate_tnJwPA hδ (by omega)] at hs
    rw [P.tensor_eq_comp_atPos, P.comp_assoc, ← hs, ← P.comp_assoc, P.atPos_comp,
      P.tnJwPA_idem hδ (by omega)]
  rw [hcup_l, hcap_r,
    ← P.atPos_comp 0 (P.nestedCup k) (P.atPos 0 qP k _ _) k (by omega)
      (by omega : 0 + (k + k) + k = k + (k + k)) (by omega),
    ← P.atPos_comp k (P.atPos 0 qP k _ _) (P.nestedCap k) 0 (by omega)
      (by omega : k + (k + k) + 0 = k + (k + k)) (by omega),
    P.atPos_atPos, P.atPos_atPos,
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : k + k = k + k),
    P.atPos_congr_lr (by omega : k + 0 = k) (by omega : k + 0 = k), P.comp_assoc]
  have hcomm1 := (P.atPos_comm 0 qP 0 qP k
    (by omega : 0 + k + (0 + k + k) = k + (k + k))
    (by omega : 0 + k + (0 + k + k) = k + (k + k))
    (by omega : 0 + k + 0 + k + k = k + (k + k))
    (by omega : 0 + k + 0 + k + k = k + (k + k)))
  rw [P.atPos_congr_lr rfl (by omega : 0 + k + k = k + k),
    P.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl] at hcomm1
  -- Slide `atPos 0 qP (k + k)` past `nestedCap k` and `atPos k qP k` across `nestedCup`.
  have hslide := P.atPos_comm 0 qP 0 (P.nestedCap k) 0
    (by omega : 0 + k + (0 + (k + k) + 0) = k + (k + k))
    (by omega : 0 + k + (0 + (k + k) + 0) = k + (k + k))
    (by omega : 0 + k + 0 + 0 + 0 = k)
    (by omega : 0 + k + 0 + 0 + 0 = k)
  rw [P.atPos_congr_lr rfl (by omega : 0 + (k + k) + 0 = k + k),
    P.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl, P.atPos_zero_zero] at hslide
  rw [← P.comp_assoc (P.atPos 0 qP (k + k) _ _), hcomm1, P.comp_assoc, hslide,
    ← P.comp_assoc (P.atPos 0 (P.nestedCup k) k _ _)]
  -- Wait: `atPos 0 (nestedCup k) k ∘ atPos k qP k = atPos 0 (nestedCup k ∘ atPos k qP 0) k`
  -- and `nestedCup k ∘ atPos k qP 0 = nestedCup k ∘ atPos 0 qP k`!
  have hmove : P.comp (P.atPos 0 (P.nestedCup k) k (by omega : 0 + 0 + k = k)
        (by omega : 0 + (k + k) + k = k + (k + k)))
      (P.atPos k qP k (by omega : k + k + k = k + (k + k))
        (by omega : k + k + k = k + (k + k))) =
      P.comp (P.atPos 0 (P.nestedCup k) k (by omega : 0 + 0 + k = k)
          (by omega : 0 + (k + k) + k = k + (k + k)))
        (P.atPos 0 qP (k + k) (by omega) (by omega)) := by
    have hs := P.rightMate_slide_cup_right qP
    rw [rightMate_tnJwPA hδ (by omega)] at hs
    have hs' := congrArg (fun u ↦ P.atPos 0 u k (by omega : 0 + 0 + k = k)
        (by omega : 0 + (k + k) + k = k + (k + k))) hs
    rw [← P.atPos_comp 0 (P.nestedCup k) (P.atPos k qP 0 _ _) k (by omega : 0 + 0 + k = k)
        (by omega : 0 + (k + k) + k = k + (k + k)) (by omega : 0 + (k + k) + k = k + (k + k)),
      ← P.atPos_comp 0 (P.nestedCup k) (P.atPos 0 qP k _ _) k (by omega : 0 + 0 + k = k)
        (by omega : 0 + (k + k) + k = k + (k + k)) (by omega : 0 + (k + k) + k = k + (k + k)),
      P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + k = k),
      P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : k + k = k + k)] at hs'
    exact hs'
  rw [hmove, P.comp_assoc (P.atPos 0 (P.nestedCup k) k _ _),
    ← P.comp_assoc (P.atPos 0 qP (k + k) _ _), hslide, P.comp_assoc,
    ← P.comp_assoc (P.atPos 0 (P.nestedCup k) k _ _),
    P.nested_zig_left k, P.id_comp, P.tnJwPA_idem hδ (by omega)]

lemma tnBoson_zig_right {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0) :
    P.comp (P.atPos (2 * n + 1) (tnBosonCup P n) 0 (by omega)
        (by omega : (2 * n + 1) + ((2 * n + 1) + (2 * n + 1)) + 0 =
          ((2 * n + 1) + (2 * n + 1)) + (2 * n + 1)))
      (P.atPos 0 (tnBosonCap P n) (2 * n + 1) (by omega) (by omega)) =
    P.tnJwPA n (2 * n + 1) := by
  set k := 2 * n + 1
  set qP := P.tnJwPA n k
  have hcup_r : tnBosonCup P n = P.comp (P.nestedCup k) (P.atPos k qP 0 (by omega) (by omega)) := by
    unfold tnBosonCup
    have hs := P.rightMate_slide_cup_right qP
    rw [rightMate_tnJwPA hδ (by omega)] at hs
    rw [P.tensor_eq_comp_atPos, ← P.comp_assoc, ← hs, P.comp_assoc, P.atPos_comp,
      P.tnJwPA_idem hδ (by omega)]
  have hcap_l : tnBosonCap P n = P.comp (P.atPos k qP 0 (by omega) (by omega)) (P.nestedCap k) := by
    unfold tnBosonCap
    have hs := P.rightMate_slide_cap_left qP
    rw [rightMate_tnJwPA hδ (by omega)] at hs
    rw [tensor_eq_comp_atPos_rev, P.comp_assoc, hs, ← P.comp_assoc, P.atPos_comp,
      P.tnJwPA_idem hδ (by omega)]
  rw [hcup_r, hcap_l,
    ← P.atPos_comp k (P.nestedCup k) (P.atPos k qP 0 _ _) 0 (by omega)
      (by omega : k + (k + k) + 0 = (k + k) + k) (by omega),
    ← P.atPos_comp 0 (P.atPos k qP 0 _ _) (P.nestedCap k) k (by omega)
      (by omega : 0 + (k + k) + k = (k + k) + k) (by omega),
    P.atPos_atPos, P.atPos_atPos,
    P.atPos_congr_lr (by omega : k + k = k + k) (by omega : 0 + 0 = 0),
    P.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + k = k), P.comp_assoc]
  have hcomm1 := (P.atPos_comm k qP 0 qP 0
    (by omega : k + k + (0 + k + 0) = (k + k) + k)
    (by omega : k + k + (0 + k + 0) = (k + k) + k)
    (by omega : k + k + 0 + k + 0 = (k + k) + k)
    (by omega : k + k + 0 + k + 0 = (k + k) + k)).symm
  rw [P.atPos_congr_lr rfl (by omega : 0 + k + 0 = k),
    P.atPos_congr_lr (by omega : k + k + 0 = k + k) rfl] at hcomm1
  have hslide := (P.atPos_comm 0 (P.nestedCap k) 0 qP 0
    (by omega : 0 + (k + k) + (0 + k + 0) = (k + k) + k)
    (by omega : 0 + 0 + (0 + k + 0) = k)
    (by omega : 0 + (k + k) + 0 + k + 0 = (k + k) + k)
    (by omega : 0 + 0 + 0 + k + 0 = k)).symm
  rw [P.atPos_congr_lr rfl (by omega : 0 + k + 0 = k),
    P.atPos_congr_lr (by omega : 0 + (k + k) + 0 = k + k) rfl,
    P.atPos_zero_zero] at hslide
  rw [← P.comp_assoc (P.atPos (k + k) qP 0 _ _), hcomm1, P.comp_assoc, hslide,
    ← P.comp_assoc (P.atPos k (P.nestedCup k) 0 _ _)]
  have hmove : P.comp (P.atPos k (P.nestedCup k) 0 (by omega : k + 0 + 0 = k)
        (by omega : k + (k + k) + 0 = (k + k) + k))
      (P.atPos k qP k (by omega : k + k + k = (k + k) + k)
        (by omega : k + k + k = (k + k) + k)) =
      P.comp (P.atPos k (P.nestedCup k) 0 (by omega : k + 0 + 0 = k)
          (by omega : k + (k + k) + 0 = (k + k) + k))
        (P.atPos (k + k) qP 0 (by omega) (by omega)) := by
    have hs := (P.rightMate_slide_cup_right qP).symm
    rw [rightMate_tnJwPA hδ (by omega)] at hs
    have hs' := congrArg (fun u ↦ P.atPos k u 0 (by omega : k + 0 + 0 = k)
        (by omega : k + (k + k) + 0 = (k + k) + k)) hs
    rw [← P.atPos_comp k (P.nestedCup k) (P.atPos 0 qP k _ _) 0 (by omega : k + 0 + 0 = k)
        (by omega : k + (k + k) + 0 = (k + k) + k) (by omega : k + (k + k) + 0 = (k + k) + k),
      ← P.atPos_comp k (P.nestedCup k) (P.atPos k qP 0 _ _) 0 (by omega : k + 0 + 0 = k)
        (by omega : k + (k + k) + 0 = (k + k) + k) (by omega : k + (k + k) + 0 = (k + k) + k),
      P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : k + 0 = k) (by omega : k + 0 = k),
      P.atPos_congr_lr (by omega : k + k = k + k) (by omega : 0 + 0 = 0)] at hs'
    exact hs'
  rw [hmove, P.comp_assoc (P.atPos k (P.nestedCup k) 0 _ _),
    ← P.comp_assoc (P.atPos (k + k) qP 0 _ _), hslide, P.comp_assoc,
    ← P.comp_assoc (P.atPos k (P.nestedCup k) 0 _ _),
    P.nested_zig_right k, P.id_comp, P.tnJwPA_idem hδ (by omega)]

lemma tnBoson_reassoc {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (htop : P.tnJwPA n (2 * n + 2) = 0) :
    P.comp (P.tnJwPA n (2 * n + 1))
        (P.atPos (2 * n + 1) (tnBosonCup P n) 0 (by omega)
          (by omega : (2 * n + 1) + ((2 * n + 1) + (2 * n + 1)) + 0 =
            (2 * n + 1) + ((2 * n + 1) + (2 * n + 1)))) =
      P.comp (P.tnJwPA n (2 * n + 1))
        (P.atPos 0 (tnBosonCup P n) (2 * n + 1) (by omega)
          (by omega : 0 + ((2 * n + 1) + (2 * n + 1)) + (2 * n + 1) =
            (2 * n + 1) + ((2 * n + 1) + (2 * n + 1)))) := by
  set k := 2 * n + 1
  set qP := P.tnJwPA n k
  have h1 : P.comp qP (P.atPos k (tnBosonCup P n) 0 (by omega : k + 0 + 0 = k)
        (by omega : k + (k + k) + 0 = k + (k + k))) =
      P.comp (P.atPos 0 (tnBosonCup P n) k (by omega) (by omega : 0 + (k + k) + k = k + (k + k)))
        (P.comp (P.atPos k (tnBosonCap P n) 0 (by omega : k + (k + k) + 0 = k + (k + k))
            (by omega : k + 0 + 0 = k))
          (P.atPos k (tnBosonCup P n) 0 (by omega : k + 0 + 0 = k)
            (by omega : k + (k + k) + 0 = k + (k + k)))) := by
    rw [← P.comp_assoc, tnBoson_zig_left hδ]
  rw [h1, P.atPos_comp, tnBosonCap_comp_cup hδ htop]
  have habs_cup : P.comp (P.atPos 0 (tnBosonCup P n) k (by omega : 0 + 0 + k = k)
        (by omega : 0 + (k + k) + k = k + (k + k)))
      (P.atPos k (P.tensor qP qP) 0 (by omega)
        (by omega : k + (k + k) + 0 = k + (k + k))) =
      P.comp qP (P.atPos 0 (tnBosonCup P n) k (by omega) (by omega)) := by
    have hcomm := (P.atPos_comm 0 (tnBosonCup P n) 0 qP 0
      (by omega : 0 + 0 + (0 + k + 0) = k)
      (by omega : 0 + (k + k) + (0 + k + 0) = k + (k + k))
      (by omega : 0 + 0 + 0 + k + 0 = k)
      (by omega : 0 + (k + k) + 0 + k + 0 = k + (k + k))).symm
    rw [P.atPos_zero_zero, P.atPos_congr_lr rfl (by omega : 0 + k + 0 = k),
      P.atPos_congr_lr (by omega : 0 + (k + k) + 0 = k + k) rfl] at hcomm
    rw [P.tensor_eq_comp_atPos qP qP,
      ← P.atPos_comp k (P.atPos 0 qP k _ _) (P.atPos k qP 0 _ _) 0
        (by omega : k + (k + k) + 0 = k + (k + k))
        (by omega : k + (k + k) + 0 = k + (k + k)) (by omega : k + (k + k) + 0 = k + (k + k)),
      P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : k + 0 = k) (by omega : k + 0 = k),
      P.atPos_congr_lr (by omega : k + k = k + k) (by omega : 0 + 0 = 0),
      ← P.comp_assoc]
    have habs_mid : P.comp (P.atPos 0 (tnBosonCup P n) k (by omega : 0 + 0 + k = k)
          (by omega : 0 + (k + k) + k = k + (k + k)))
        (P.atPos k qP k (by omega : k + k + k = k + (k + k))
          (by omega : k + k + k = k + (k + k))) =
        P.atPos 0 (tnBosonCup P n) k (by omega : 0 + 0 + k = k)
          (by omega : 0 + (k + k) + k = k + (k + k)) := by
      have h2 : P.atPos k qP k (by omega : k + k + k = k + (k + k))
          (by omega : k + k + k = k + (k + k)) =
          P.atPos 0 (P.atPos k qP 0 (by omega : k + k + 0 = k + k)
            (by omega : k + k + 0 = k + k)) k (by omega) (by omega) := by
        rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + k = k)]
      rw [h2, P.atPos_comp]
      congr 1; unfold tnBosonCup
      rw [P.comp_assoc, P.tensor_eq_comp_atPos, P.comp_assoc, P.atPos_comp,
        P.tnJwPA_idem hδ (by omega)]
    rw [habs_mid, hcomm]
  exact habs_cup

end Papers.arxiv_0808_0764

end
