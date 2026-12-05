module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Ren, Ni Cao, "Finding Short Cycles in
   an Embedded Graph in Polynomial Time", arXiv:0807.1620, https://arxiv.org/abs/0807.1620.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0807_1620.Algorithm
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Turing Machine Complexity of Theorem B (`ArrayMachine`)

This module proves deterministic polynomial-time computability
(`Computability.ComputableInPolyTime`, i.e. `Turing.TM2ComputableInPolyTime`) for the two
Theorem B algorithms of Ren and Cao (`arXiv:0807.1620`, Theorem B) using
`PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine` and row-major
`adjMaskOfSimpleGraph` encodings of finite graphs `Σ n : ℕ, SimpleGraph (Fin n)`:

1. **Injective input/output encodings (`encodeFinGraphMask`, `EmbeddedFinGraph`,
   `encodeEmbeddedFinGraph`, `encodeOptionMask`, `encodeMaskList`)**: encodes finite graphs
   `I : Σ n : ℕ, SimpleGraph (Fin n)` and embedded finite graphs `(G, Π)` injectively in
   polynomial length `O(|V|^3)`, `Option (List Bool)` outputs injectively, and `List (List Bool)`
   outputs self-delimitingly into `List Bool`.
2. **ArrayMachine combinators (`poly_bfsDistLayers`, `poly_treeRootPathMask`,
   `poly_isSimpleCycleMask`, `poly_findShortestTwosidedMask`, `poly_findAllShortestEvenMasks`)**:
   composes unary iteration, bounded quantifiers/counts, and `List Bool` builders to certify
   polynomial runtime for every step of the BFS, fundamental-cycle, XOR, and selection pipeline.
3. **Theorem B (`findShortestTwosidedMask_computableInPolyTime`,
   `findShortestTwosidedMask_scheme_computableInPolyTime`,
   `findAllShortestEvenMasks_computableInPolyTime`, `theoremB`)**: establishes both deterministic
   polynomial-time computability and unconditional correctness on every connected finite graph.

## Source correspondence

`main.tex` (`arXiv:0807.1620`, Section 1):
* Theorem B (`154-156`): polynomially bounded algorithms to find a shortest $\Pi$-twosided cycle
  in a $\Pi$-embedded graph and all shortest even cycles in a graph.
-/

public section

namespace Papers.arxiv_0807_1620

open Computability SimpleGraph

/-! ### 1. Canonical Input/Output Encodings and Injectivity -/

section Encodings

/-- Canonical row-major $n \times n$ Boolean adjacency-matrix encoding of a finite simple graph
`I = ⟨n, G⟩ : Σ n : ℕ, SimpleGraph (Fin n)` using `adjMaskOfSimpleGraph`. -/
noncomputable def encodeFinGraphMask (I : Σ n : ℕ, SimpleGraph (Fin n)) : List Bool :=
  let _ := Classical.decRel I.2.Adj
  adjMaskOfSimpleGraph I.1 I.2

lemma encodeFinGraphMask_def (I : Σ n : ℕ, SimpleGraph (Fin n)) :
    encodeFinGraphMask I =
      (let _ := Classical.decRel I.2.Adj
       adjMaskOfSimpleGraph I.1 I.2) := by rfl

@[simp]
lemma length_encodeFinGraphMask (I : Σ n : ℕ, SimpleGraph (Fin n)) :
    (encodeFinGraphMask I).length = I.1 * I.1 := by
  let _ := Classical.decRel I.2.Adj
  rw [encodeFinGraphMask_def]
  exact length_adjMaskOfSimpleGraph I.1 I.2

theorem encodeFinGraphMask_injective : Function.Injective encodeFinGraphMask := by
  rintro ⟨n₁, G₁⟩ ⟨n₂, G₂⟩ h
  have hlen : n₁ * n₁ = n₂ * n₂ := by
    simpa [length_encodeFinGraphMask] using congrArg List.length h
  have hn : n₁ = n₂ := by nlinarith
  subst hn
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext u v
  have hget := congrArg (fun m ↦ edgeMaskGet n₁ m u.1 v.1) h
  rw [encodeFinGraphMask_def, encodeFinGraphMask_def,
    @edgeMaskGet_adjMaskOfSimpleGraph n₁ G₁ (Classical.decRel G₁.Adj) u v,
    @edgeMaskGet_adjMaskOfSimpleGraph n₁ G₂ (Classical.decRel G₂.Adj) u v] at hget
  simpa using congrArg (· = true) hget

lemma encodeFinGraphMask_eq_adjMaskOfSimpleGraph (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : encodeFinGraphMask ⟨n, G⟩ = adjMaskOfSimpleGraph n G := by
  classical
  simp only [encodeFinGraphMask_def, adjMaskOfSimpleGraph_def]
  congr 1; funext i; congr 1; funext j; simp

/-- Canonical carrier of finite simple graphs equipped with a generalized embedding scheme
$\Pi = (\pi, \lambda)$. -/
abbrev EmbeddedFinGraph : Type :=
  Σ I : (Σ n : ℕ, SimpleGraph (Fin n)), GeneralizedEmbeddingScheme I.2

/-- Flat `n * n * n` row-major Boolean encoding of the rotation system `scheme.rot` on `Fin n`:
entry `(u, v, w)` is `true` iff `G.Adj u v` and `scheme.rot` maps dart `(u, v)` to `(u, w)`. -/
noncomputable def rotMaskOfScheme (n : ℕ) {G : SimpleGraph (Fin n)}
    (scheme : GeneralizedEmbeddingScheme G) : List Bool :=
  (List.finRange n).flatMap fun u ↦ (List.finRange n).flatMap fun v ↦
    (List.finRange n).map fun w ↦
      let _ := Classical.propDecidable (G.Adj u v)
      if h : G.Adj u v then decide ((scheme.rot ⟨(u, v), h⟩).snd = w) else false

lemma rotMaskOfScheme_def (n : ℕ) {G : SimpleGraph (Fin n)}
    (scheme : GeneralizedEmbeddingScheme G) :
    rotMaskOfScheme n scheme =
      (List.finRange n).flatMap fun u ↦ (List.finRange n).flatMap fun v ↦
        (List.finRange n).map fun w ↦
          let _ := Classical.propDecidable (G.Adj u v)
          if h : G.Adj u v then decide ((scheme.rot ⟨(u, v), h⟩).snd = w) else false := by
  rfl

/-- Canonical polynomial-size encoding of `E : EmbeddedFinGraph` combining
`encodeFinGraphMask E.1`, `negMaskOfScheme E.1.1 E.2`, and `rotMaskOfScheme E.1.1 E.2`. -/
noncomputable def encodeEmbeddedFinGraph (E : EmbeddedFinGraph) :
    List ((Bool ⊕ Bool) ⊕ Bool) :=
  encodeProdList (encodeProdList encodeFinGraphMask (id : List Bool → List Bool))
    (id : List Bool → List Bool)
    ((E.1, negMaskOfScheme E.1.1 E.2), rotMaskOfScheme E.1.1 E.2)

lemma encodeEmbeddedFinGraph_def (E : EmbeddedFinGraph) :
    encodeEmbeddedFinGraph E =
      encodeProdList (encodeProdList encodeFinGraphMask (id : List Bool → List Bool))
        (id : List Bool → List Bool)
        ((E.1, negMaskOfScheme E.1.1 E.2), rotMaskOfScheme E.1.1 E.2) := by
  rfl

/-- Canonical injective encoding of `Option (List Bool)` into `List Bool`. -/
def encodeOptionMask : Option (List Bool) → List Bool
  | none => [false]
  | some m => true :: m

lemma encodeOptionMask_def (o : Option (List Bool)) :
    encodeOptionMask o = match o with | none => [false] | some m => true :: m := by
  rfl

lemma encodeOptionMask_injective : Function.Injective encodeOptionMask := by
  rintro (_ | m₁) (_ | m₂) h
  · rfl
  · simp [encodeOptionMask] at h
  · simp [encodeOptionMask] at h
  · simp only [encodeOptionMask, List.cons.injEq, true_and] at h
    exact congrArg some h

/-- Prefix-free encoding of a single Boolean mask `m`, doubling each bit `b` to `[true, b]`
and terminating with `[false]`. -/
def encodeOneMask (m : List Bool) : List Bool :=
  m.flatMap (fun b ↦ [true, b]) ++ [false]

lemma encodeOneMask_def (m : List Bool) :
    encodeOneMask m = m.flatMap (fun b ↦ [true, b]) ++ [false] := by
  rfl

/-- Prefix-free injective encoding of `List (List Bool)` into `List Bool`. -/
def encodeMaskList (ms : List (List Bool)) : List Bool :=
  ms.flatMap encodeOneMask

lemma encodeMaskList_def (ms : List (List Bool)) :
    encodeMaskList ms = ms.flatMap encodeOneMask := by
  rfl

private lemma encodeOneMask_append_inj :
    ∀ (m₁ m₂ : List Bool) (r₁ r₂ : List Bool),
      encodeOneMask m₁ ++ r₁ = encodeOneMask m₂ ++ r₂ → m₁ = m₂ ∧ r₁ = r₂
  | [], [], r₁, r₂, h => by
    simp only [encodeOneMask_def, List.flatMap_nil, List.nil_append, List.cons_append] at h
    exact ⟨rfl, (List.cons.inj h).2⟩
  | [], _ :: _, _, _, h => by simp [encodeOneMask_def] at h
  | _ :: _, [], _, _, h => by simp [encodeOneMask_def] at h
  | b₁ :: m₁, b₂ :: m₂, r₁, r₂, h => by
    simp only [encodeOneMask_def, List.flatMap_cons, List.cons_append, List.nil_append] at h
    rcases List.cons.inj h with ⟨_, h'⟩
    rcases List.cons.inj h' with ⟨hb, htail⟩
    subst hb
    obtain ⟨hm, hr⟩ := encodeOneMask_append_inj m₁ m₂ r₁ r₂ htail
    exact ⟨congrArg (b₁ :: ·) hm, hr⟩

theorem encodeMaskList_injective : Function.Injective encodeMaskList := by
  intro ms₁
  induction ms₁ with
  | nil =>
    intro ms₂ h
    cases ms₂ with
    | nil => rfl
    | cons _ _ => simp [encodeMaskList_def, encodeOneMask_def] at h
  | cons m₁ ms₁ ih =>
    intro ms₂ h
    cases ms₂ with
    | nil => simp [encodeMaskList_def, encodeOneMask_def] at h
    | cons m₂ ms₂ =>
      simp only [encodeMaskList_def, List.flatMap_cons] at h
      obtain ⟨hm, htail⟩ := encodeOneMask_append_inj m₁ m₂ _ _ h
      subst hm
      exact congrArg (m₁ :: ·) (ih htail)

private lemma eq_of_flatMap_eq_of_length_eq {α β : Type*} {f g : α → List β}
    (hlen : ∀ a, (f a).length = (g a).length) :
    ∀ L : List α, L.flatMap f = L.flatMap g → ∀ a ∈ L, f a = g a
  | [], _, _, ha => by cases ha
  | a :: L, heq, b, hb => by
    simp only [List.flatMap_cons] at heq
    obtain ⟨h1, h2⟩ := List.append_inj heq (hlen a)
    rcases List.mem_cons.mp hb with rfl | hbL
    · exact h1
    · exact eq_of_flatMap_eq_of_length_eq hlen L h2 b hbL

private lemma encodeProdList_inj_components {α β αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {p₁ p₂ : α × β}
    (h : encodeProdList ea eb p₁ = encodeProdList ea eb p₂) :
    ea p₁.1 = ea p₂.1 ∧ eb p₁.2 = eb p₂.2 := by
  have h1 := congrArg (List.filterMap (Sum.elim some fun _ ↦ none)) h
  have h2 := congrArg (List.filterMap (Sum.elim (fun _ ↦ none) some)) h
  have hfL : ∀ L : List αΓ,
      (L.map Sum.inl).filterMap (Sum.elim some (fun _ : βΓ ↦ (none : Option αΓ))) = L :=
    fun L ↦ by induction L with | nil => rfl | cons _ _ ih => simp [ih]
  have hfR : ∀ L : List βΓ,
      (L.map Sum.inr).filterMap (Sum.elim some (fun _ : βΓ ↦ (none : Option αΓ))) = [] :=
    fun L ↦ by induction L with | nil => rfl | cons _ _ _ => simp
  have hgL : ∀ L : List αΓ,
      (L.map Sum.inl).filterMap (Sum.elim (fun _ : αΓ ↦ (none : Option βΓ)) some) = [] :=
    fun L ↦ by induction L with | nil => rfl | cons _ _ _ => simp
  have hgR : ∀ L : List βΓ,
      (L.map Sum.inr).filterMap (Sum.elim (fun _ : αΓ ↦ (none : Option βΓ)) some) = L :=
    fun L ↦ by induction L with | nil => rfl | cons _ _ ih => simp [ih]
  simp only [encodeProdList_def, List.filterMap_append, hfL, hfR, hgL, hgR, List.append_nil,
    List.nil_append] at h1 h2
  exact ⟨h1, h2⟩

private lemma mem_map_eq_of_list_map_eq {α β : Type*} {f g : α → β} {L : List α}
    (h : L.map f = L.map g) : ∀ a ∈ L, f a = g a := by
  induction L with
  | nil => intro _ ha; cases ha
  | cons x xs ih =>
    intro a ha; simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact h.1
    · exact ih h.2 a ha'

theorem encodeEmbeddedFinGraph_injective : Function.Injective encodeEmbeddedFinGraph := by
  rintro ⟨⟨n₁, G₁⟩, sc₁⟩ ⟨⟨n₂, G₂⟩, sc₂⟩ h
  rw [encodeEmbeddedFinGraph_def, encodeEmbeddedFinGraph_def] at h
  obtain ⟨h12, hrot⟩ := encodeProdList_inj_components h
  obtain ⟨hG, hneg⟩ := encodeProdList_inj_components h12
  have hI : (⟨n₁, G₁⟩ : Σ n : ℕ, SimpleGraph (Fin n)) = ⟨n₂, G₂⟩ :=
    encodeFinGraphMask_injective hG
  cases hI
  have hsig : sc₁.sig = sc₂.sig := by
    funext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [negMaskOfScheme_def, negMaskOfScheme_def] at hneg
      have hu := eq_of_flatMap_eq_of_length_eq (fun _ ↦ by simp) (List.finRange n₁) hneg u
        (List.mem_finRange u)
      have huv := mem_map_eq_of_list_map_eq hu v (List.mem_finRange v)
      rcases Int.units_eq_one_or (sc₁.sig s(u, v)) with h1 | h1 <;>
        rcases Int.units_eq_one_or (sc₂.sig s(u, v)) with h2 | h2
      · exact h1.trans h2.symm
      · simp [h1, h2] at huv
      · simp [h1, h2] at huv
      · exact h1.trans h2.symm
  have hrot_eq : sc₁.rot = sc₂.rot := Equiv.ext fun d ↦ by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · exact (sc₁.isGraphRotation.fst_apply d).trans (sc₂.isGraphRotation.fst_apply d).symm
    · rcases d with ⟨⟨u, v⟩, hadj⟩
      rw [rotMaskOfScheme_def, rotMaskOfScheme_def] at hrot
      have hlen1 : ∀ a : Fin n₁,
          ((List.finRange n₁).flatMap fun v' ↦ (List.finRange n₁).map fun w ↦
            let _ := Classical.propDecidable (G₁.Adj a v')
            if h : G₁.Adj a v' then decide ((sc₁.rot ⟨(a, v'), h⟩).snd = w) else false).length =
          ((List.finRange n₁).flatMap fun v' ↦ (List.finRange n₁).map fun w ↦
            let _ := Classical.propDecidable (G₁.Adj a v')
            if h : G₁.Adj a v' then decide ((sc₂.rot ⟨(a, v'), h⟩).snd = w) else false).length :=
        fun a ↦ by simp [List.length_flatMap, List.sum_replicate]
      have hu := eq_of_flatMap_eq_of_length_eq hlen1 (List.finRange n₁) hrot u
        (List.mem_finRange u)
      have hv := eq_of_flatMap_eq_of_length_eq (fun _ ↦ by simp) (List.finRange n₁) hu v
        (List.mem_finRange v)
      have hpt := mem_map_eq_of_list_map_eq hv (sc₁.rot ⟨(u, v), hadj⟩).snd
        (List.mem_finRange _)
      classical
      simp only [dite_eq_left hadj, decide_true] at hpt
      exact (decide_eq_true_eq.mp hpt.symm).symm
  have hsc : sc₁ = sc₂ := GeneralizedEmbeddingScheme.ext hrot_eq hsig
  subst hsc; rfl

end Encodings

/-! ### 2. General `ArrayMachine` Polynomial-Time Combinators -/

section PolyTimeCombinators

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma p_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma p_mul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma p_sub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma p_div {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma p_mod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma p_succ {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + 1) :=
  hf.comp computableInPolyTime_succ_unary

private lemma p_lt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma p_eq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma p_getD {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool} {i : α → ℕ}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (L x).getD (i x) false) :=
  (hL.prodMk hi).comp computableInPolyTime_list_getD

private lemma p_set {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool} {i : α → ℕ}
    {b : α → Bool} (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L)
    (hi : ComputableInPolyTime ea unaryUnit i) (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (L x).set (i x) (b x)) :=
  ((hL.prodMk hi).prodMk hb).comp computableInPolyTime_list_set

private lemma p_length {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (L x).length) :=
  hL.comp (computableInPolyTime_length (id : List Bool → List Bool))

private lemma p_replicate {α αΓ : Type} {ea : α → List αΓ} {k : α → ℕ} {b : α → Bool}
    (hk : ComputableInPolyTime ea unaryUnit k) (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ List.replicate (k x) (b x)) :=
  (hk.prodMk hb).comp computableInPolyTime_list_replicate

private lemma p_append {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : α → List Bool}
    (h₁ : ComputableInPolyTime ea (id : List Bool → List Bool) L₁)
    (h₂ : ComputableInPolyTime ea (id : List Bool → List Bool) L₂) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ L₁ x ++ L₂ x) :=
  (h₁.prodMk h₂).comp computableInPolyTime_list_append

private lemma p_cons {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool} {L : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b)
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ b x :: L x) :=
  (hb.prodMk hL).comp computableInPolyTime_list_cons

private lemma poly_edgeMaskGet {α αΓ : Type} {ea : α → List αΓ}
    {nOf uOf vOf : α → ℕ} {mOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hm : ComputableInPolyTime ea (id : List Bool → List Bool) mOf)
    (hu : ComputableInPolyTime ea unaryUnit uOf)
    (hv : ComputableInPolyTime ea unaryUnit vOf) :
    ComputableInPolyTime ea encodeBool (fun x ↦ edgeMaskGet (nOf x) (mOf x) (uOf x) (vOf x)) :=
  (p_getD hm (p_add (p_mul hu hn) hv)).of_eq fun _ ↦ (edgeMaskGet_def _ _ _ _).symm

private lemma poly_emptyEdgeMask {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf : α → ℕ} (hn : ComputableInPolyTime ea unaryUnit nOf) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ emptyEdgeMask (nOf x)) :=
  (p_replicate (p_mul hn hn) (pconst false)).of_eq fun _ ↦ (emptyEdgeMask_def _).symm

private lemma poly_edgeMaskSetSym {α αΓ : Type} {ea : α → List αΓ}
    {nOf uOf vOf : α → ℕ} {mOf : α → List Bool} {bOf : α → Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hm : ComputableInPolyTime ea (id : List Bool → List Bool) mOf)
    (hu : ComputableInPolyTime ea unaryUnit uOf)
    (hv : ComputableInPolyTime ea unaryUnit vOf)
    (hb : ComputableInPolyTime ea encodeBool bOf) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ edgeMaskSetSym (nOf x) (mOf x) (uOf x) (vOf x) (bOf x)) :=
  (ComputableInPolyTime.ite ((p_lt hu hn).and (p_lt hv hn))
    (p_set (p_set hm (p_add (p_mul hu hn) hv) hb) (p_add (p_mul hv hn) hu) hb) hm).of_eq fun x ↦ by
    rw [edgeMaskSetSym_def]; simp

private lemma poly_singleEdgeMask {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf uOf vOf : α → ℕ} (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hu : ComputableInPolyTime ea unaryUnit uOf) (hv : ComputableInPolyTime ea unaryUnit vOf) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ singleEdgeMask (nOf x) (uOf x) (vOf x)) :=
  (ComputableInPolyTime.ite (p_eq hu hv) (poly_emptyEdgeMask hn)
    (poly_edgeMaskSetSym hn (poly_emptyEdgeMask hn) hu hv (pconst true))).of_eq fun x ↦ by
    rw [singleEdgeMask_def]; simp

private lemma poly_xorMask {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {m₁ m₂ : α → List Bool} (h₁ : ComputableInPolyTime ea (id : List Bool → List Bool) m₁)
    (h₂ : ComputableInPolyTime ea (id : List Bool → List Bool) m₂) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ xorMask (m₁ x) (m₂ x)) :=
  ((p_length h₁).build_bool_list
    ((p_getD (pfst.comp h₁) psnd).beq_bool (p_getD (pfst.comp h₂) psnd)).not).of_eq fun x ↦ by
    rw [xorMask_def]; refine List.map_congr_left fun i _ ↦ ?_
    dsimp only [Function.comp_def]
    cases (m₁ x).getD i false <;> cases (m₂ x).getD i false <;> rfl

private lemma poly_bfsInitLayer {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf xOf : α → ℕ} (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hx : ComputableInPolyTime ea unaryUnit xOf) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun p ↦ bfsInitLayer (nOf p) (xOf p)) :=
  (hn.build_bool_list (p_eq psnd (pfst.comp hx))).of_eq fun _ ↦ by rw [bfsInitLayer_def]; rfl

private lemma poly_bfsReachLayer {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf : α → ℕ} {adjOf prevOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf)
    (hprev : ComputableInPolyTime ea (id : List Bool → List Bool) prevOf) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun p ↦ bfsReachLayer (nOf p) (adjOf p) (prevOf p)) :=
  (hn.build_bool_list
    ((p_getD (pfst.comp hprev) psnd).or
      ((pfst.comp hn).exists_lt
        ((p_getD ((pfst.comp pfst).comp hprev) psnd).and
          (poly_edgeMaskGet ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hadj)
            psnd (pfst.comp psnd)))))).of_eq fun _ ↦ by rw [bfsReachLayer_def]; rfl

private lemma poly_bfsDistLayers {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf xOf kOf : α → ℕ} {adjOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf)
    (hx : ComputableInPolyTime ea unaryUnit xOf)
    (hk : ComputableInPolyTime ea unaryUnit kOf) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun p ↦ bfsDistLayers (nOf p) (adjOf p) (xOf p) (kOf p)) := by
  obtain ⟨Bn, hBn⟩ := hn.exists_output_length_poly
  let step : (α × ℕ) × List Bool → List Bool :=
    fun q ↦ bfsReachLayer (nOf q.1.1) (adjOf q.1.1) q.2
  have hinv : ∀ p j, iterUnary step (fun q ↦ bfsInitLayer (nOf q) (xOf q)) p j =
      bfsDistLayers (nOf p) (adjOf p) (xOf p) j := fun p j ↦ by
    induction j with
    | zero => rw [iterUnary_zero, bfsDistLayers_zero]
    | succ j ih => rw [iterUnary_succ, ih, bfsDistLayers_succ]
  have hiter := hk.iterate_unary (poly_bfsInitLayer hn hx) (step := step)
    (poly_bfsReachLayer ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hadj) psnd) Bn
    fun p j _ ↦ by
      rw [hinv p j, length_bfsDistLayers]; simpa [length_unaryUnit] using hBn p
  exact hiter.of_eq fun p ↦ hinv p (kOf p)

private lemma poly_bfsDistMask {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf xOf vOf : α → ℕ} {adjOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf)
    (hx : ComputableInPolyTime ea unaryUnit xOf)
    (hv : ComputableInPolyTime ea unaryUnit vOf) :
    ComputableInPolyTime ea unaryUnit
      (fun p ↦ bfsDistMask (nOf p) (adjOf p) (xOf p) (vOf p)) :=
  (hn.count_lt
    (p_getD (poly_bfsDistLayers (pfst.comp hn) (pfst.comp hadj) (pfst.comp hx) psnd)
      (pfst.comp hv)).not).of_eq fun _ ↦ by rw [bfsDistMask_def]; rfl

private lemma poly_isBfsParentCand {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf xOf vOf uOf : α → ℕ} {adjOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf)
    (hx : ComputableInPolyTime ea unaryUnit xOf)
    (hv : ComputableInPolyTime ea unaryUnit vOf)
    (hu : ComputableInPolyTime ea unaryUnit uOf) :
    ComputableInPolyTime ea encodeBool
      (fun p ↦ isBfsParentCand (nOf p) (adjOf p) (xOf p) (vOf p) (uOf p)) :=
  ((poly_edgeMaskGet hn hadj hu hv).and
    (p_eq (p_succ (poly_bfsDistMask hn hadj hx hu))
      (poly_bfsDistMask hn hadj hx hv))).of_eq fun _ ↦ (isBfsParentCand_def _ _ _ _ _).symm

private lemma poly_bfsParentIdx {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf xOf vOf : α → ℕ} {adjOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf)
    (hx : ComputableInPolyTime ea unaryUnit xOf)
    (hv : ComputableInPolyTime ea unaryUnit vOf) :
    ComputableInPolyTime ea unaryUnit
      (fun p ↦ bfsParentIdx (nOf p) (adjOf p) (xOf p) (vOf p)) :=
  (hn.count_lt
    ((p_succ psnd).exists_lt
      (poly_isBfsParentCand ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hadj)
        ((pfst.comp pfst).comp hx) ((pfst.comp pfst).comp hv) psnd)).not).of_eq fun _ ↦ by
    rw [bfsParentIdx_def]; rfl

private lemma treeRootPathAux_eq_iterate (n : ℕ) (adj : List Bool) (x : ℕ) :
    ∀ (k curr : ℕ) (mask : List Bool),
      treeRootPathAux n adj x k curr mask = ((treeRootPathStep n adj x)^[k] (curr, mask)).2
  | 0, curr, mask => treeRootPathAux_zero n adj x curr mask
  | k + 1, curr, mask => by
    rw [treeRootPathAux_succ, Function.iterate_succ_apply]
    exact treeRootPathAux_eq_iterate n adj x k _ _

private lemma iterate_treeRootPathStep_inv (n : ℕ) (adj : List Bool) (x k curr : ℕ)
    (mask : List Bool) (hc : curr < n) (hm : mask.length = n * n) :
    ((treeRootPathStep n adj x)^[k] (curr, mask)).1 < n ∧
      ((treeRootPathStep n adj x)^[k] (curr, mask)).2.length = n * n := by
  induction k generalizing curr mask with
  | zero => exact ⟨hc, hm⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply, treeRootPathStep_eq_ite]
    dsimp only; split_ifs with hu
    · exact ih _ _ hu (by simpa using hm)
    · exact ih _ _ hc hm

private lemma getD_append_replicate_true {mask : List Bool} {k i : ℕ} (hi : i < mask.length) :
    (mask ++ List.replicate k true).getD i false = mask.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi (by simp)),
    List.getElem?_eq_getElem hi, Option.getD_some, Option.getD_some,
    List.getElem_append_left hi]

private lemma range_map_getD_eq_self (m : List Bool) :
    (List.range m.length).map (fun i ↦ m.getD i false) = m :=
  List.ext_getElem (by simp) fun i hi _ ↦ by
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using hi), Option.getD_some]

private lemma poly_treeRootPathMask {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf xOf vOf : α → ℕ} {adjOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf)
    (hx : ComputableInPolyTime ea unaryUnit xOf)
    (hv : ComputableInPolyTime ea unaryUnit vOf) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun p ↦ treeRootPathMask (nOf p) (adjOf p) (xOf p) (vOf p)) := by
  obtain ⟨Bn, hBn⟩ := hn.exists_output_length_poly
  let init : α → List Bool := fun p ↦
    if decide (vOf p < nOf p) then emptyEdgeMask (nOf p) ++ List.replicate (vOf p) true
    else emptyEdgeMask (nOf p)
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    let n := nOf q.1.1; let adj := adjOf q.1.1; let x := xOf q.1.1
    let curr := q.2.length - n * n
    let mask := (List.range (n * n)).map fun i ↦ q.2.getD i false
    let u := bfsParentIdx n adj x curr
    if decide (u < n) then edgeMaskSetSym n mask curr u true ++ List.replicate u true else q.2
  have hinit_poly : ComputableInPolyTime ea (id : List Bool → List Bool) init :=
    ComputableInPolyTime.ite (p_lt hv hn)
      (p_append (poly_emptyEdgeMask hn) (p_replicate hv (pconst true))) (poly_emptyEdgeMask hn)
  have hn_step : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)) unaryUnit
      (fun q ↦ nOf q.1.1) := (pfst.comp pfst).comp hn
  have hadj_step : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun q ↦ adjOf q.1.1) := (pfst.comp pfst).comp hadj
  have hx_step : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)) unaryUnit
      (fun q ↦ xOf q.1.1) := (pfst.comp pfst).comp hx
  have hcurr_poly : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)) unaryUnit
      (fun q ↦ q.2.length - nOf q.1.1 * nOf q.1.1) :=
    p_sub (p_length psnd) (p_mul hn_step hn_step)
  have hmask_poly : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun q ↦ (List.range (nOf q.1.1 * nOf q.1.1)).map fun i ↦ q.2.getD i false) :=
    (p_mul hn_step hn_step).build_bool_list (p_getD (pfst.comp psnd) psnd)
  have hu_poly : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)) unaryUnit
      (fun q ↦ bfsParentIdx (nOf q.1.1) (adjOf q.1.1) (xOf q.1.1)
        (q.2.length - nOf q.1.1 * nOf q.1.1)) :=
    poly_bfsParentIdx hn_step hadj_step hx_step hcurr_poly
  have hstep_poly : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite (p_lt hu_poly hn_step)
      (p_append (poly_edgeMaskSetSym hn_step hmask_poly hcurr_poly hu_poly (pconst true))
        (p_replicate hu_poly (pconst true)))
      psnd
  have hlen_bound : ∀ p j,
      (iterUnary step init p j).length ≤ (Bn * Bn + Bn).eval (ea p).length := by
    intro p j
    have hn_le : nOf p ≤ Bn.eval (ea p).length := by simpa [length_unaryUnit] using hBn p
    have hstep_le : ∀ k, (iterUnary step init p k).length ≤ nOf p * nOf p + nOf p := fun k ↦ by
      induction k with
      | zero =>
        rw [iterUnary_zero]; dsimp only [init]; split_ifs with hv_lt
        · have hv' : vOf p < nOf p := decide_eq_true_eq.mp hv_lt
          rw [List.length_append, length_emptyEdgeMask, List.length_replicate]; omega
        · rw [length_emptyEdgeMask]; omega
      | succ k ih =>
        rw [iterUnary_succ]; dsimp only [step]; split_ifs with hu
        · have hu' := decide_eq_true_eq.mp hu
          rw [List.length_append, length_edgeMaskSetSym, List.length_map, List.length_range,
            List.length_replicate]; omega
        · exact ih
    calc (iterUnary step init p j).length
        ≤ nOf p * nOf p + nOf p := hstep_le j
      _ ≤ Bn.eval (ea p).length * Bn.eval (ea p).length + Bn.eval (ea p).length :=
          Nat.add_le_add (Nat.mul_le_mul hn_le hn_le) hn_le
      _ = (Bn * Bn + Bn).eval (ea p).length := by simp [Polynomial.eval_add, Polynomial.eval_mul]
  have hiter := hn.iterate_unary hinit_poly (step := step) hstep_poly (Bn * Bn + Bn)
    fun p j _ ↦ hlen_bound p j
  have hinv_lt : ∀ p, vOf p < nOf p → ∀ k : ℕ,
      iterUnary step init p k =
        let st := (treeRootPathStep (nOf p) (adjOf p) (xOf p))^[k]
          (vOf p, emptyEdgeMask (nOf p))
        st.2 ++ List.replicate st.1 true := by
    intro p hp k; induction k with
    | zero => simp [init, hp]
    | succ k ih =>
      rw [iterUnary_succ, ih, Function.iterate_succ_apply']
      set st := (treeRootPathStep (nOf p) (adjOf p) (xOf p))^[k]
        (vOf p, emptyEdgeMask (nOf p))
      have hst := iterate_treeRootPathStep_inv (nOf p) (adjOf p) (xOf p) k (vOf p)
        (emptyEdgeMask (nOf p)) hp (length_emptyEdgeMask (nOf p))
      have hlen_curr : (st.2 ++ List.replicate st.1 true).length - nOf p * nOf p = st.1 := by
        rw [List.length_append, hst.2, List.length_replicate]; omega
      have hget_mask : (List.range (nOf p * nOf p)).map
          (fun i ↦ (st.2 ++ List.replicate st.1 true).getD i false) = st.2 := by
        have hrw : (List.range (nOf p * nOf p)).map
            (fun i ↦ (st.2 ++ List.replicate st.1 true).getD i false) =
            (List.range st.2.length).map (fun i ↦ st.2.getD i false) := by
          rw [hst.2]; refine List.map_congr_left fun i hi ↦ ?_
          exact getD_append_replicate_true (hst.2 ▸ List.mem_range.mp hi)
        rw [hrw, range_map_getD_eq_self]
      dsimp only [step]; rw [hlen_curr, hget_mask, treeRootPathStep_eq_ite]
      dsimp only; simp only [decide_eq_true_eq]; split_ifs <;> rfl
  have hpref : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun p ↦ (List.range (nOf p * nOf p)).map
        fun i ↦ (iterUnary step init p (nOf p)).getD i false) :=
    (p_mul hn hn).build_bool_list (p_getD (pfst.comp hiter) psnd)
  refine (ComputableInPolyTime.ite (p_lt hv hn) hpref (poly_emptyEdgeMask hn)).of_eq fun p ↦ ?_
  rw [treeRootPathMask_def]; simp only [decide_eq_true_eq]; split_ifs with hp
  · rw [hinv_lt p hp (nOf p), treeRootPathAux_eq_iterate]
    set st := (treeRootPathStep (nOf p) (adjOf p) (xOf p))^[nOf p]
      (vOf p, emptyEdgeMask (nOf p))
    have hst := iterate_treeRootPathStep_inv (nOf p) (adjOf p) (xOf p) (nOf p) (vOf p)
      (emptyEdgeMask (nOf p)) hp (length_emptyEdgeMask (nOf p))
    have hrw : (List.range (nOf p * nOf p)).map
        (fun i ↦ (st.2 ++ List.replicate st.1 true).getD i false) =
        (List.range st.2.length).map (fun i ↦ st.2.getD i false) := by
      rw [hst.2]; refine List.map_congr_left fun i hi ↦ ?_
      exact getD_append_replicate_true (hst.2 ▸ List.mem_range.mp hi)
    rw [hrw, range_map_getD_eq_self]
  · rfl

private lemma poly_fundCycleMask {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf xOf aOf bOf : α → ℕ} {adjOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf)
    (hx : ComputableInPolyTime ea unaryUnit xOf)
    (ha : ComputableInPolyTime ea unaryUnit aOf)
    (hb : ComputableInPolyTime ea unaryUnit bOf) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun p ↦ fundCycleMask (nOf p) (adjOf p) (xOf p) (aOf p) (bOf p)) :=
  (poly_xorMask (poly_singleEdgeMask hn ha hb)
    (poly_xorMask (poly_treeRootPathMask hn hadj hx ha)
      (poly_treeRootPathMask hn hadj hx hb))).of_eq fun _ ↦ (fundCycleMask_def _ _ _ _ _).symm

private lemma poly_maskDeg {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf vOf : α → ℕ} {mOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hm : ComputableInPolyTime ea (id : List Bool → List Bool) mOf)
    (hv : ComputableInPolyTime ea unaryUnit vOf) :
    ComputableInPolyTime ea unaryUnit (fun p ↦ maskDeg (nOf p) (mOf p) (vOf p)) :=
  (hn.count_lt (poly_edgeMaskGet (pfst.comp hn) (pfst.comp hm) (pfst.comp hv) psnd)).of_eq
    fun _ ↦ by rw [maskDeg_def]; rfl

private lemma poly_isSimpleCycleMask {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf : α → ℕ} {adjOf mOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf)
    (hm : ComputableInPolyTime ea (id : List Bool → List Bool) mOf) :
    ComputableInPolyTime ea encodeBool
      (fun p ↦ isSimpleCycleMask (nOf p) (adjOf p) (mOf p)) := by
  have h1 := p_eq (p_length hm) (p_mul hn hn)
  have h2 := hn.forall_lt ((pfst.comp hn).forall_lt
    ((poly_edgeMaskGet ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hm)
        (pfst.comp psnd) psnd).not.or
      (((p_lt (pfst.comp psnd) psnd).or (p_lt psnd (pfst.comp psnd))).and
        ((poly_edgeMaskGet ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hm)
          psnd (pfst.comp psnd)).and
        (poly_edgeMaskGet ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hadj)
          (pfst.comp psnd) psnd)))))
  have h3 := hn.exists_lt ((pfst.comp hn).exists_lt
    (poly_edgeMaskGet ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hm)
      (pfst.comp psnd) psnd))
  have h4 := hn.forall_lt
    ((p_eq (poly_maskDeg (pfst.comp hn) (pfst.comp hm) psnd) (pconst 0)).or
      (p_eq (poly_maskDeg (pfst.comp hn) (pfst.comp hm) psnd) (pconst 2)))
  have h5 := hn.forall_lt ((pfst.comp hn).forall_lt
    (((p_eq (poly_maskDeg ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hm)
        (pfst.comp psnd)) (pconst 2)).and
      (p_eq (poly_maskDeg ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hm) psnd)
        (pconst 2))).not.or
      (p_getD (poly_bfsDistLayers ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hm)
        (pfst.comp psnd) ((pfst.comp pfst).comp hn)) psnd)))
  refine ((((h1.and h2).and h3).and h4).and h5).of_eq fun p ↦ ?_
  rw [isSimpleCycleMask_def]
  congr 4
  refine List.all_congr rfl fun i ↦ ?_
  dsimp only
  refine List.all_congr rfl fun j ↦ ?_
  congr 1
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, hij.not_gt, hij.ne]
  · simp
  · simp [hij, hij.not_gt, hij.ne']

private lemma isValidTriple_eq_idx (n : ℕ) (adj : List Bool) (t : ℕ) :
    isValidTriple n adj t =
      (let x := tripleX n t; let a := tripleA n t; let b := tripleB n t
       decide (a < b) && edgeMaskGet n adj a b &&
         !(decide (bfsParentIdx n adj x a < n) && decide (bfsParentIdx n adj x a = b)) &&
         !(decide (bfsParentIdx n adj x b < n) && decide (bfsParentIdx n adj x b = a))) := by
  rw [isValidTriple_def, isChordTriple_def]
  have hpar : ∀ u v, decide (bfsParentOf n adj (tripleX n t) u ≠ some v) =
      !(decide (bfsParentIdx n adj (tripleX n t) u < n) &&
        decide (bfsParentIdx n adj (tripleX n t) u = v)) := fun u v ↦ by
    rw [bfsParentOf_eq_ite_bfsParentIdx]
    split_ifs with h <;> simp [h]
  dsimp only; rw [hpar, hpar]

private lemma poly_tripleCount {α αΓ : Type} {ea : α → List αΓ}
    {nOf : α → ℕ} (hn : ComputableInPolyTime ea unaryUnit nOf) :
    ComputableInPolyTime ea unaryUnit (fun p ↦ tripleCount (nOf p)) :=
  (p_mul (p_mul hn hn) hn).of_eq fun _ ↦ (tripleCount_def _).symm

private lemma poly_totalCandCount {α αΓ : Type} {ea : α → List αΓ}
    {nOf : α → ℕ} (hn : ComputableInPolyTime ea unaryUnit nOf) :
    ComputableInPolyTime ea unaryUnit (fun p ↦ totalCandCount (nOf p)) :=
  (p_add (poly_tripleCount hn) (p_mul (poly_tripleCount hn) (poly_tripleCount hn))).of_eq
    fun _ ↦ by rw [totalCandCount_def, pairCount_def]

private lemma poly_isValidTriple {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf tOf : α → ℕ} {adjOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf)
    (ht : ComputableInPolyTime ea unaryUnit tOf) :
    ComputableInPolyTime ea encodeBool (fun p ↦ isValidTriple (nOf p) (adjOf p) (tOf p)) := by
  let xOf : α → ℕ := fun p ↦ tripleX (nOf p) (tOf p)
  let aOf : α → ℕ := fun p ↦ tripleA (nOf p) (tOf p)
  let bOf : α → ℕ := fun p ↦ tripleB (nOf p) (tOf p)
  have hx : ComputableInPolyTime ea unaryUnit xOf :=
    (p_div ht (p_mul hn hn)).of_eq fun _ ↦ (tripleX_def _ _).symm
  have ha : ComputableInPolyTime ea unaryUnit aOf :=
    (p_mod (p_div ht hn) hn).of_eq fun _ ↦ (tripleA_def _ _).symm
  have hb : ComputableInPolyTime ea unaryUnit bOf :=
    (p_mod ht hn).of_eq fun _ ↦ (tripleB_def _ _).symm
  refine ((((p_lt ha hb).and (poly_edgeMaskGet hn hadj ha hb)).and
    ((p_lt (poly_bfsParentIdx hn hadj hx ha) hn).and
      (p_eq (poly_bfsParentIdx hn hadj hx ha) hb)).not).and
    ((p_lt (poly_bfsParentIdx hn hadj hx hb) hn).and
      (p_eq (poly_bfsParentIdx hn hadj hx hb) ha)).not).of_eq fun p ↦ ?_
  exact (isValidTriple_eq_idx (nOf p) (adjOf p) (tOf p)).symm

private lemma poly_candMaskOfTriple {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf tOf : α → ℕ} {adjOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf)
    (ht : ComputableInPolyTime ea unaryUnit tOf) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun p ↦ candMaskOfTriple (nOf p) (adjOf p) (tOf p)) :=
  (poly_fundCycleMask hn hadj
    ((p_div ht (p_mul hn hn)).of_eq fun _ ↦ (tripleX_def _ _).symm)
    ((p_mod (p_div ht hn) hn).of_eq fun _ ↦ (tripleA_def _ _).symm)
    ((p_mod ht hn).of_eq fun _ ↦ (tripleB_def _ _).symm)).of_eq fun _ ↦
    (candMaskOfTriple_def _ _ _).symm

private lemma poly_candidateMaskAt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf cOf : α → ℕ} {adjOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf)
    (hc : ComputableInPolyTime ea unaryUnit cOf) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun p ↦ candidateMaskAt (nOf p) (adjOf p) (cOf p)) := by
  let tc := fun p ↦ tripleCount (nOf p)
  have htc := poly_tripleCount hn
  let q := fun p ↦ cOf p - tc p
  have hq := p_sub hc htc
  exact (ComputableInPolyTime.ite (p_lt hc htc)
    (poly_candMaskOfTriple hn hadj hc)
    (poly_xorMask (poly_candMaskOfTriple hn hadj (p_div hq htc))
      (poly_candMaskOfTriple hn hadj (p_mod hq htc)))).of_eq fun p ↦ by
    rw [candidateMaskAt_def]; simp

private lemma poly_isValidCandIdx {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf cOf : α → ℕ} {adjOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf)
    (hc : ComputableInPolyTime ea unaryUnit cOf) :
    ComputableInPolyTime ea encodeBool
      (fun p ↦ isValidCandIdx (nOf p) (adjOf p) (cOf p)) := by
  let htc := poly_tripleCount hn
  let hq := p_sub hc htc
  have hpart := ComputableInPolyTime.ite (p_lt hc htc)
    (poly_isValidTriple hn hadj hc)
    ((poly_isValidTriple hn hadj (p_div hq htc)).and (poly_isValidTriple hn hadj (p_mod hq htc)))
  exact (hpart.and (poly_isSimpleCycleMask hn hadj (poly_candidateMaskAt hn hadj hc))).of_eq
    fun p ↦ by rw [isValidCandIdx_def]; simp

private lemma poly_maskEdgeCount {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf : α → ℕ} {mOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hm : ComputableInPolyTime ea (id : List Bool → List Bool) mOf) :
    ComputableInPolyTime ea unaryUnit (fun p ↦ maskEdgeCount (nOf p) (mOf p)) :=
  ((p_mul hn hn).count_lt
    ((p_lt (p_div psnd (pfst.comp hn)) (p_mod psnd (pfst.comp hn))).and
      (poly_edgeMaskGet (pfst.comp hn) (pfst.comp hm)
        (p_div psnd (pfst.comp hn)) (p_mod psnd (pfst.comp hn))))).of_eq fun _ ↦ by
    rw [maskEdgeCount_def]; rfl

private lemma poly_maskNegCount {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf : α → ℕ} {mOf negOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hm : ComputableInPolyTime ea (id : List Bool → List Bool) mOf)
    (hneg : ComputableInPolyTime ea (id : List Bool → List Bool) negOf) :
    ComputableInPolyTime ea unaryUnit (fun p ↦ maskNegCount (nOf p) (mOf p) (negOf p)) :=
  ((p_mul hn hn).count_lt
    (((p_lt (p_div psnd (pfst.comp hn)) (p_mod psnd (pfst.comp hn))).and
      (poly_edgeMaskGet (pfst.comp hn) (pfst.comp hm)
        (p_div psnd (pfst.comp hn)) (p_mod psnd (pfst.comp hn)))).and
      (poly_edgeMaskGet (pfst.comp hn) (pfst.comp hneg)
        (p_div psnd (pfst.comp hn)) (p_mod psnd (pfst.comp hn))))).of_eq fun _ ↦ by
    rw [maskNegCount_def]; rfl

private lemma poly_isTwosidedMask {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf : α → ℕ} {mOf negOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hm : ComputableInPolyTime ea (id : List Bool → List Bool) mOf)
    (hneg : ComputableInPolyTime ea (id : List Bool → List Bool) negOf) :
    ComputableInPolyTime ea encodeBool
      (fun p ↦ isTwosidedMask (nOf p) (mOf p) (negOf p)) :=
  (p_eq (p_mod (poly_maskNegCount hn hm hneg) (pconst 2)) (pconst 0)).of_eq fun _ ↦
    (isTwosidedMask_def _ _ _).symm

private lemma poly_findShortestTwosidedMask {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf : α → ℕ} {adjOf negOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf)
    (hneg : ComputableInPolyTime ea (id : List Bool → List Bool) negOf) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun p ↦ encodeOptionMask (findShortestTwosidedMask (nOf p) (adjOf p) (negOf p))) := by
  obtain ⟨Bn, hBn⟩ := hn.exists_output_length_poly
  let step : (α × ℕ) × List Bool → List Bool :=
    fun q ↦ shortestTwosidedStep (nOf q.1.1) (adjOf q.1.1) (negOf q.1.1) q.1.2 q.2
  have hn_s : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)) unaryUnit
      (fun q ↦ nOf q.1.1) := (pfst.comp pfst).comp hn
  have hadj_s : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun q ↦ adjOf q.1.1) := (pfst.comp pfst).comp hadj
  have hneg_s : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun q ↦ negOf q.1.1) := (pfst.comp pfst).comp hneg
  have hk_s : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)) unaryUnit
      (fun q ↦ q.1.2) := pfst.comp psnd
  have hcand_s := poly_candidateMaskAt hn_s hadj_s hk_s
  have hpick := ComputableInPolyTime.ite
    ((p_eq (p_length psnd) (pconst 0)).or
      (p_lt (poly_maskEdgeCount hn_s hcand_s) (poly_maskEdgeCount hn_s psnd)))
    hcand_s psnd
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (ComputableInPolyTime.ite
      ((poly_isValidCandIdx hn_s hadj_s hk_s).and
        (poly_isTwosidedMask hn_s hcand_s hneg_s))
      hpick psnd).of_eq fun q ↦ by
      dsimp only [step]; simp only [shortestTwosidedStep_def, pickBetterMask_def]
  have hinv : ∀ p j, iterUnary step (fun _ ↦ []) p j =
      findShortestTwosidedLoop (nOf p) (adjOf p) (negOf p) j := fun p j ↦ by
    induction j with
    | zero => rw [iterUnary_zero, findShortestTwosidedLoop_zero]
    | succ j ih => rw [iterUnary_succ, ih, findShortestTwosidedLoop_succ]
  have hlen : ∀ p j, (findShortestTwosidedLoop (nOf p) (adjOf p) (negOf p) j).length ≤
      nOf p * nOf p := fun p j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [findShortestTwosidedLoop_succ, shortestTwosidedStep_def]
      dsimp only; split_ifs with hc
      · rw [pickBetterMask_def]; split_ifs
        · rw [length_candidateMaskAt]
        · exact ih
      · exact ih
  have hiter := (poly_totalCandCount hn).iterate_unary (pconst []) (step := step) hstep (Bn * Bn)
    fun p j _ ↦ by
      have hn_le : nOf p ≤ Bn.eval (ea p).length := by simpa [length_unaryUnit] using hBn p
      rw [hinv p j]
      exact (hlen p j).trans (by
        simpa [Polynomial.eval_mul] using Nat.mul_le_mul hn_le hn_le)
  have hloop : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun p ↦ findShortestTwosidedLoop (nOf p) (adjOf p) (negOf p) (totalCandCount (nOf p))) :=
    hiter.of_eq fun p ↦ hinv p (totalCandCount (nOf p))
  exact (ComputableInPolyTime.ite (p_eq (p_length hloop) (pconst 0)) (pconst [false])
    (p_cons (pconst true) hloop)).of_eq fun p ↦ by
    rw [findShortestTwosidedMask_def]; dsimp only
    simp only [decide_eq_true_eq]; split_ifs <;> rw [encodeOptionMask_def]

private lemma poly_isEvenCycleMask {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf : α → ℕ} {adjOf mOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf)
    (hm : ComputableInPolyTime ea (id : List Bool → List Bool) mOf) :
    ComputableInPolyTime ea encodeBool (fun p ↦ isEvenCycleMask (nOf p) (adjOf p) (mOf p)) :=
  ((poly_isSimpleCycleMask hn hadj hm).and
    (p_eq (p_mod (poly_maskEdgeCount hn hm) (pconst 2)) (pconst 0))).of_eq fun _ ↦
    (isEvenCycleMask_def _ _ _).symm

private lemma poly_isValidMinEvenIdx {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf lOf cOf : α → ℕ} {adjOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf)
    (hl : ComputableInPolyTime ea unaryUnit lOf)
    (hc : ComputableInPolyTime ea unaryUnit cOf) :
    ComputableInPolyTime ea encodeBool
      (fun p ↦ isValidMinEvenIdx (nOf p) (adjOf p) (lOf p) (cOf p)) :=
  (((poly_isValidCandIdx hn hadj hc).and
    (poly_isEvenCycleMask hn hadj (poly_candidateMaskAt hn hadj hc))).and
    (p_eq (poly_maskEdgeCount hn (poly_candidateMaskAt hn hadj hc)) hl)).of_eq fun _ ↦
    (isValidMinEvenIdx_def _ _ _ _).symm

private lemma poly_minEvenCycleLen {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf : α → ℕ} {adjOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf) :
    ComputableInPolyTime ea unaryUnit (fun p ↦ minEvenCycleLen (nOf p) (adjOf p)) := by
  have h_has : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q ↦ hasEvenCandOfLen (nOf q.1) (adjOf q.1) q.2) :=
    ((poly_totalCandCount (pfst.comp hn)).exists_lt
      (poly_isValidMinEvenIdx ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hadj)
        (pfst.comp psnd) psnd)).of_eq fun _ ↦ by
      rw [hasEvenCandOfLen_def]; simp only [isValidMinEvenIdx_def]; rfl
  exact ((p_succ hn).count_lt
    ((p_succ psnd).exists_lt
      (((pfst.comp pfst).prodMk psnd).comp h_has)).not).of_eq fun _ ↦ by
    rw [minEvenCycleLen_def]; rfl

private lemma poly_maskEq {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {m₁ m₂ : α → List Bool} (h₁ : ComputableInPolyTime ea (id : List Bool → List Bool) m₁)
    (h₂ : ComputableInPolyTime ea (id : List Bool → List Bool) m₂) :
    ComputableInPolyTime ea encodeBool (fun p ↦ maskEq (m₁ p) (m₂ p)) :=
  ((p_eq (p_length h₁) (p_length h₂)).and
    ((p_length h₁).forall_lt
      ((p_getD (pfst.comp h₁) psnd).beq_bool (p_getD (pfst.comp h₂) psnd)))).of_eq fun _ ↦
    (maskEq_def _ _).symm

private lemma encodeMaskList_filter_map {K : ℕ} (P : ℕ → Bool) (f : ℕ → List Bool) :
    encodeMaskList (((List.range K).filter P).map f) =
      (List.range K).flatMap fun c ↦ if P c then encodeOneMask (f c) else [] := by
  induction K with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ, List.filter_append, List.map_append, encodeMaskList_def,
      List.flatMap_append] at ih ⊢
    rw [ih]; congr 1
    by_cases hp : P k = true <;> simp [hp]

private lemma encodeOneMask_eq_range_flatMap (m : List Bool) :
    encodeOneMask m =
      (List.range m.length).flatMap (fun i ↦ [true, m.getD i false]) ++ [false] := by
  rw [encodeOneMask_def]; congr 1
  induction m with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.getD_cons_zero]
    congr 1

private lemma poly_encodeFindAllShortestEvenMasks {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {nOf : α → ℕ} {adjOf : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nOf)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjOf) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun p ↦ encodeMaskList (findAllShortestEvenMasks (nOf p) (adjOf p))) := by
  have hfirst : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q ↦ isFirstMinEvenCand (nOf q.1) (adjOf q.1) q.2) := by
    have hl : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit
        (fun q ↦ minEvenCycleLen (nOf q.1) (adjOf q.1)) :=
      pfst.comp (poly_minEvenCycleLen hn hadj)
    have hv := poly_isValidMinEvenIdx (pfst.comp hn) (pfst.comp hadj) hl psnd
    have hany := psnd.exists_lt
      ((poly_isValidMinEvenIdx ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hadj)
          (pfst.comp hl) psnd).and
        (poly_maskEq
          (poly_candidateMaskAt ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hadj) psnd)
          (poly_candidateMaskAt ((pfst.comp pfst).comp hn) ((pfst.comp pfst).comp hadj)
            (pfst.comp psnd))))
    exact (hv.and hany.not).of_eq fun _ ↦ (isFirstMinEvenCand_def _ _ _).symm
  have hcand := poly_candidateMaskAt (pfst.comp hn) (pfst.comp hadj) psnd
  have henc_one : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun q ↦ encodeOneMask (candidateMaskAt (nOf q.1) (adjOf q.1) q.2)) :=
    (p_append
      ((p_length hcand).build_flatMap_bool
        (p_cons (pconst true) (p_cons (p_getD (pfst.comp hcand) psnd) (pconst []))))
      (pconst [false])).of_eq fun q ↦ by
      rw [encodeOneMask_eq_range_flatMap]; rfl
  exact ((poly_totalCandCount hn).build_flatMap_bool
    (ComputableInPolyTime.ite hfirst henc_one (pconst []))).of_eq fun p ↦ by
    rw [findAllShortestEvenMasks_def, encodeMaskList_filter_map]

end PolyTimeCombinators

/-! ### 3. Polynomial-Time Turing Machine Proofs for Theorem B -/

section TheoremBPolyTime

private lemma p_finGraph_adjMask :
    ComputableInPolyTime encodeFinGraphMask (id : List Bool → List Bool) encodeFinGraphMask :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma p_finGraph_n :
    ComputableInPolyTime encodeFinGraphMask unaryUnit
      (fun I : Σ n : ℕ, SimpleGraph (Fin n) ↦ I.1) :=
  ((computableInPolyTime_length encodeFinGraphMask).comp computableInPolyTime_isqrt_unary).of_eq
    fun I ↦ by simp [length_encodeFinGraphMask, Nat.sqrt_eq]

private lemma computableInPolyTime_of_encode_id {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x))) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩

private lemma filterMap_encodeProdList_fst {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    (encodeProdList ea eb p).filterMap
        (Sum.elim some (fun _ : βΓ ↦ (none : Option αΓ))) = ea p.1 := by
  rw [encodeProdList_def, List.filterMap_append]
  have hL : ∀ L : List αΓ,
      (L.map Sum.inl).filterMap (Sum.elim some (fun _ : βΓ ↦ (none : Option αΓ))) = L :=
    fun L ↦ by induction L with | nil => rfl | cons _ _ ih => simp [ih]
  have hR : ∀ L : List βΓ,
      (L.map Sum.inr).filterMap (Sum.elim some (fun _ : βΓ ↦ (none : Option αΓ))) = [] :=
    fun L ↦ by induction L with | nil => rfl | cons _ _ _ => simp
  rw [hL, hR, List.append_nil]

/-- **Theorem B (`arXiv:0807.1620`, `main.tex:154-156`) — Polynomial-time complexity of shortest
$\Pi$-twosided cycle search (raw mask signature input)**: `findShortestTwosidedMask` is
computable by a deterministic polynomial-time multi-stack Turing machine (`ComputableInPolyTime`)
on `(I, negMask) : (Σ n : ℕ, SimpleGraph (Fin n)) × List Bool` under
`encodeProdList encodeFinGraphMask id`. -/
theorem findShortestTwosidedMask_computableInPolyTime :
    ComputableInPolyTime (encodeProdList encodeFinGraphMask (id : List Bool → List Bool))
      encodeOptionMask (fun p : (Σ n : ℕ, SimpleGraph (Fin n)) × List Bool ↦
        findShortestTwosidedMask p.1.1 (encodeFinGraphMask p.1) p.2) :=
  computableInPolyTime_of_encode_id
    (poly_findShortestTwosidedMask (pfst.comp p_finGraph_n) (pfst.comp p_finGraph_adjMask) psnd)

/-- **Theorem B (`arXiv:0807.1620`, `main.tex:154-156`) — Polynomial-time complexity of shortest
$\Pi$-twosided cycle search (`EmbeddedFinGraph`)**: under the canonical injective encoding
`encodeEmbeddedFinGraph` of `(G, Π)`, finding a shortest $\Pi$-twosided simple cycle edge mask
is in deterministic polynomial time (`ComputableInPolyTime`). -/
theorem findShortestTwosidedMask_scheme_computableInPolyTime :
    ComputableInPolyTime encodeEmbeddedFinGraph encodeOptionMask
      (fun E : EmbeddedFinGraph ↦
        findShortestTwosidedMask E.1.1 (encodeFinGraphMask E.1) (negMaskOfScheme E.1.1 E.2)) :=
  ((computableInPolyTime_filterMap
      (Sum.elim some (fun _ : Bool ↦ (none : Option (Bool ⊕ Bool))))).reencode
    (ea := encodeEmbeddedFinGraph)
    (eb := encodeProdList encodeFinGraphMask (id : List Bool → List Bool))
    (f := fun E : EmbeddedFinGraph ↦ (E.1, negMaskOfScheme E.1.1 E.2))
    fun E ↦ by
      rw [encodeEmbeddedFinGraph_def, filterMap_encodeProdList_fst]).comp
    findShortestTwosidedMask_computableInPolyTime

/-- **Theorem B (`arXiv:0807.1620`, `main.tex:154-156`) — Polynomial-time complexity of listing all
shortest even cycles**: `findAllShortestEvenMasks` is computable by a deterministic
polynomial-time multi-stack Turing machine under `encodeFinGraphMask` and the injective encoding
`encodeMaskList`. -/
theorem findAllShortestEvenMasks_computableInPolyTime :
    ComputableInPolyTime encodeFinGraphMask encodeMaskList
      (fun I : Σ n : ℕ, SimpleGraph (Fin n) ↦
        findAllShortestEvenMasks I.1 (encodeFinGraphMask I)) :=
  computableInPolyTime_of_encode_id
    (poly_encodeFindAllShortestEvenMasks p_finGraph_n p_finGraph_adjMask)

/-- **Theorem B (`arXiv:0807.1620`, Section 1, `main.tex:154-156`)**: there exist deterministic
polynomial-time algorithms (`Computability.ComputableInPolyTime`, with injective encodings
`encodeEmbeddedFinGraph`, `encodeFinGraphMask`, `encodeOptionMask`, and `encodeMaskList`) that,
on every connected finite graph `G : SimpleGraph (Fin n)` with generalized embedding scheme
`scheme`:
1. decide whether `(G, scheme)` has a $\Pi$-twosided simple cycle and, when one exists, output
   the flat edge mask of a shortest $\Pi$-twosided simple cycle; and
2. output the deduplicated list of flat edge masks of all shortest even simple cycles of `G`. -/
theorem theoremB :
    ∃ (findTwosided : EmbeddedFinGraph → Option (List Bool))
      (findAllEven : (Σ n : ℕ, SimpleGraph (Fin n)) → List (List Bool)),
      ComputableInPolyTime encodeEmbeddedFinGraph encodeOptionMask findTwosided ∧
      ComputableInPolyTime encodeFinGraphMask encodeMaskList findAllEven ∧
      (∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
        (_hG : G.Connected) (scheme : GeneralizedEmbeddingScheme G),
        (match findTwosided ⟨⟨n, G⟩, scheme⟩ with
          | none => ¬ ∃ γ : SimpleCycle G, scheme.IsTwosided γ
          | some m => ∃ γ : SimpleCycle G,
              m = finsetToEdgeMask n γ.edges ∧ IsShortestTwosided G scheme γ) ∧
        (findAllEven ⟨n, G⟩).Nodup ∧
        (∀ m : List Bool, m ∈ findAllEven ⟨n, G⟩ ↔
          ∃ γ : SimpleCycle G, IsShortestEven G γ ∧ m = finsetToEdgeMask n γ.edges) ∧
        (∀ γ : SimpleCycle G,
          finsetToEdgeMask n γ.edges ∈ findAllEven ⟨n, G⟩ ↔ IsShortestEven G γ)) := by
  refine ⟨fun E ↦
      findShortestTwosidedMask E.1.1 (encodeFinGraphMask E.1) (negMaskOfScheme E.1.1 E.2),
    fun I ↦ findAllShortestEvenMasks I.1 (encodeFinGraphMask I),
    findShortestTwosidedMask_scheme_computableInPolyTime,
    findAllShortestEvenMasks_computableInPolyTime, fun {n} {G} _ hG scheme ↦ ?_⟩
  have h1 := findShortestTwosidedMask_correct hG scheme
  have h2 := findAllShortestEvenMasks_correct hG
  have hnodup := findAllShortestEvenMasks_nodup n (adjMaskOfSimpleGraph n G)
  rw [← encodeFinGraphMask_eq_adjMaskOfSimpleGraph n G] at h1 h2 hnodup
  exact ⟨h1, hnodup, h2.1, h2.2⟩

end TheoremBPolyTime

end Papers.arxiv_0807_1620
