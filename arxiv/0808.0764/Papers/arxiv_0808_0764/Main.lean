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

public import Papers.arxiv_0808_0764.D2nFusion
public import Papers.arxiv_0808_0764.TreeBasis
public import Papers.arxiv_0808_0764.TadpoleCategory
public import Papers.arxiv_0808_0764.EvalAlgorithm

/-!
# Skein Theory for the $D_{2n}$ Planar Algebras (`arXiv:0808.0764v4`)

Entry point importing the complete formalization of Scott Morrison, Emily Peters, and Noah Snyder,
*Skein theory for the $D_{2n}$ planar algebras* (`arXiv:0808.0764v4`), including:

* **Sections 1-2** (`QuantumNumbers.lean`, `SpecialTL.lean`, `SpecialTLTop.lean`,
  `SpecialTLBoson.lean`, `PlanarAlgebraBase.lean`, `PlanarAlgebra.lean`, `PlanarAlgebraTL.lean`,
  `PlanarPresentation.lean`, `D2nPresentation.lean`):
  the generators-and-relations presentation `D2nPA` (Definition 1.1), quantum numbers `qNum`,
  Temperley-Lieb pictures (`TauCeti.PlanarMatching`), Jones-Wenzl projectors (`jwq`, the image
  of `TauCeti.TemperleyLieb.jonesWenzl`), and the $f^{(4n - 4)}$ cabling
  lemmas (Lemmas 2.4-2.6).
* **Section 3** (`SkeinTheory.lean`, `SkeinCorollaries.lean`, `BosonExtBase.lean`,
  `BosonExt.lean`, `SpinTLQuotPA.lean`, `TLQuotPA.lean`, `TLQuotBosonBase.lean`,
  `TLQuotBoson.lean`, `EvalModel.lean`, `Consistency.lean`, `EvalAlgorithm.lean`): skein
  consequences (Theorem 3.1), braiding up to sign across $S$ (Theorem 3.2), evaluation and
  sphericity (Corollaries 3.3-3.5), consistency `d2nPA_id_zero_ne_zero` (Theorem 3.6), and the
  evaluation algorithm `EvalAlgorithm` with `evalAlgorithm_existsUnique` (Definition 3.7,
  Theorem 3.8).
* **Section 4 & Main Theorem** (`ProjectionCategory.lean`, `D2nProjections.lean`,
  `D2nTensorXBase.lean`, `D2nTensorX.lean`, `D2nCategory.lean`, `D2nMult.lean`, `D2nFusion.lean`,
  `TreeBasis.lean`): projection and matrix categories (Definitions 4.1-4.6, Lemma 4.3),
  semisimplicity and principal graph $D_{2n}$ (`d2nPA_isSemisimple`, `d2nPA_principalGraphMult`,
  Theorem 4.7, Lemmas 4.8-4.13), the full commutative fusion table (`matIso_tensor_comm`,
  Theorem 4.14), tree basis and positive definiteness (`d2nPA_id_eq_sum_tree`, `d2nTreeBasis`,
  `d2nPA_pos_def`, Definitions 4.15-4.16, Theorems 4.17-4.18, Corollary 4.19), and the Main Theorem
  (`d2nPA_main_theorem`).
* **Appendix A** (`TadpoleQuantum.lean`, `TadpoleBoson.lean`, `TadpoleModel.lean`,
  `TadpolePresentation.lean`, `TadpolePA.lean`, `TadpoleCategory.lean`): the tadpole planar
  algebras `TnPA`, including the proof `tnPA_genS_eq_zero_of_rot_eq_I_smul` that the printed
  rotation-by-$i$ relation collapses odd-strand $T_n$, passing strands across $S$
  (`tnPA_braided_mod4_eq3`, `tnPA_bosonCrossing_eq_neg_mod4_eq1`), consistency
  (`tnPA_id_zero_ne_zero`), semisimplicity (`tnPA_isSemisimple`), and principal graph $T_n$
  (`tnPA_principalGraphMult`).
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

/-- Non-vacuity witness for $D_4$ ($n = 2$). -/
example :
    IsSubfactorPlanarAlgebra (D2nPA 2 (by omega)) ∧
      IsSemisimplePA (D2nPA 2 (by omega)) (D2nLabel 2) (d2nObj 2 (by omega)) ∧
      (∀ (a b : D2nLabel 2),
        principalGraphMult (D2nPA 2 (by omega)) (d2nObj 2 (by omega) a) (d2nObj 2 (by omega) b) =
          if d2nAdj 2 a b then 1 else 0) ∧
      StarPlanarAlgebra.adj (genSSquare 2 (by omega)) = genSSquare 2 (by omega) ∧
      Module.finrank ℂ ((D2nPA 2 (by omega)).Hom 0 0) = 1 :=
  d2nPA_main_theorem 2 (by omega)

/-- Non-vacuity witness for the Fibonacci tadpole planar algebra $T_1$ ($n = 1$). -/
example :
    IsSemisimplePA (TnPA 1) (TnLabel 1) (tnObj 1) ∧
      (∀ (a b : TnLabel 1),
        principalGraphMult (TnPA 1) (tnObj 1 a) (tnObj 1 b) = if tnAdj 1 a b then 1 else 0) :=
  ⟨tnPA_isSemisimple 1, tnPA_principalGraphMult 1⟩

end Papers.arxiv_0808_0764
