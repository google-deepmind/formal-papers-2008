module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. G. Barriuso, J. J. Monzon, L. L.
   Sanchez-Soto, A. F. Costa, "Escherlike quasiperiodic heterostructures", arXiv:0807.2619 (v1),
   https://arxiv.org/abs/0807.2619. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Core Definitions for Escherlike Quasiperiodic Heterostructures

This module defines the mathematical objects of Barriuso, Monzón, Sánchez-Soto, and Costa,
*Escherlike quasiperiodic heterostructures* (`arXiv:0807.2619v1`):

* Electric field amplitude vectors (Eq. (1), `\label{Evec}`), transfer matrix action (Eq. (2),
  `\label{M1}`), and lossless optical transfer matrices (Eq. (3), `\label{Mlossless}`).
* The group $\mathrm{SU}(1,1)$ of $2 \times 2$ complex unimodular pseudo-unitary matrices.
* Field quotients (Eq. (4)) and the Möbius transfer function on $\mathbb{C}$ (Eq. (5),
  `\label{accion}`), together with the open unit disk, unit circle, and exterior region.
* Fixed-point branches (Eq. (6)) and the trace classification of $\mathrm{SU}(1,1)$ actions into
  elliptic, hyperbolic, and parabolic transformations.
* Euclidean and hyperbolic regular tessellation conditions $\{p, q\}$.
* The explicit Fuchsian generators $\mathsf{A}$ and $\mathsf{B}$ (Eq. (7), `\label{mattrian}`) and
  the vertices of the fundamental ideal equilateral triangle.
* The recursive Farey dual-tree word rules (Table I, `\label{unica}`), the zig-zag path words
  (Eq. (8), `\label{eq:1}`), and the alternating normal-form words (Eq. (9), `\label{eq:Antoine}`).
* The ternary phase assignment, discrete Fourier transform (Eq. (10)), and structure factor.
-/

public section

namespace Papers.arxiv_0807_2619

open Complex Matrix
open scoped Matrix ComplexConjugate

/-! ## 1. Electric Field Vectors, Lossless Transfer Matrices, and $\mathrm{SU}(1,1)$ -/

/-- The indefinite Hermitian signature matrix $\eta = \mathrm{diag}(1, -1)$ defining
$\mathrm{SU}(1,1)$.

Source correspondence: `prlv1.tex:145–147` ($\mathrm{SU}(1,1)$ transfer matrices). -/
noncomputable def etaMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

lemma etaMatrix_def : etaMatrix = !![1, 0; 0, -1] := by rfl

@[simp] lemma etaMatrix_apply_zero_zero : etaMatrix 0 0 = 1 := by rfl
@[simp] lemma etaMatrix_apply_zero_one : etaMatrix 0 1 = 0 := by rfl
@[simp] lemma etaMatrix_apply_one_zero : etaMatrix 1 0 = 0 := by rfl
@[simp] lemma etaMatrix_apply_one_one : etaMatrix 1 1 = -1 := by rfl

/-- The canonical $2 \times 2$ matrix representation $\begin{pmatrix} \alpha & \beta \\
\beta^\ast & \alpha^\ast \end{pmatrix}$ of an $\mathrm{SU}(1,1)$ element with parameters
$\alpha, \beta \in \mathbb{C}$.

Source correspondence: `prlv1.tex:133–142`, Eq. (3) (`\label{Mlossless}`) and `prlv1.tex:163–168`,
Eq. (5) (`\label{accion}`). -/
noncomputable def su11Matrix (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![α, β; star β, star α]

lemma su11Matrix_def (α β : ℂ) : su11Matrix α β = !![α, β; star β, star α] := by rfl

@[simp] lemma su11Matrix_apply_zero_zero (α β : ℂ) : su11Matrix α β 0 0 = α := by rfl
@[simp] lemma su11Matrix_apply_zero_one (α β : ℂ) : su11Matrix α β 0 1 = β := by rfl
@[simp] lemma su11Matrix_apply_one_zero (α β : ℂ) : su11Matrix α β 1 0 = star β := by rfl
@[simp] lemma su11Matrix_apply_one_one (α β : ℂ) : su11Matrix α β 1 1 = star α := by rfl

/-- A $2 \times 2$ complex matrix $M$ belongs to $\mathrm{SU}(1,1)$ if it is of the form
$\begin{pmatrix} \alpha & \beta \\ \beta^\ast & \alpha^\ast \end{pmatrix}$ with unit determinant
$|\alpha|^2 - |\beta|^2 = 1$ (equivalently $M^\dagger \eta M = \eta$ and $\det M = 1$).

Source correspondence: `prlv1.tex:133–147`, Eq. (3) (`\label{Mlossless}`). -/
def IsSU11 (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M 1 0 = star (M 0 1) ∧ M 1 1 = star (M 0 0) ∧ M.det = 1

lemma isSU11_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsSU11 M ↔ M 1 0 = star (M 0 1) ∧ M 1 1 = star (M 0 0) ∧ M.det = 1 := by rfl

/-- Two-component electric field vector $\mathbf{E} = (E^{(+)}, E^{(-)})^T$ of forward- and
backward-traveling plane-wave amplitudes.

Source correspondence: `prlv1.tex:114–123`, Eq. (1) (`\label{Evec}`). -/
def electricFieldVec (ePlus eMinus : ℂ) : Fin 2 → ℂ :=
  ![ePlus, eMinus]

lemma electricFieldVec_def (ePlus eMinus : ℂ) :
    electricFieldVec ePlus eMinus = ![ePlus, eMinus] := by rfl

@[simp] lemma electricFieldVec_zero (ePlus eMinus : ℂ) :
    electricFieldVec ePlus eMinus 0 = ePlus := by rfl

@[simp] lemma electricFieldVec_one (ePlus eMinus : ℂ) :
    electricFieldVec ePlus eMinus 1 = eMinus := by rfl

/-- The lossless optical transfer matrix
$\mathsf{M} = \begin{pmatrix} 1/T & R^\ast/T^\ast \\ R/T & 1/T^\ast \end{pmatrix}$ in terms of the
complex reflection and transmission coefficients $R$ and $T$.

Source correspondence: `prlv1.tex:133–142`, Eq. (3) (`\label{Mlossless}`). -/
noncomputable def losslessTransferMatrix (R T : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / T, star R / star T; R / T, 1 / star T]

lemma losslessTransferMatrix_def (R T : ℂ) :
    losslessTransferMatrix R T = !![1 / T, star R / star T; R / T, 1 / star T] := by rfl

@[simp] lemma losslessTransferMatrix_apply_zero_zero (R T : ℂ) :
    losslessTransferMatrix R T 0 0 = 1 / T := by rfl

@[simp] lemma losslessTransferMatrix_apply_zero_one (R T : ℂ) :
    losslessTransferMatrix R T 0 1 = star R / star T := by rfl

@[simp] lemma losslessTransferMatrix_apply_one_zero (R T : ℂ) :
    losslessTransferMatrix R T 1 0 = R / T := by rfl

@[simp] lemma losslessTransferMatrix_apply_one_one (R T : ℂ) :
    losslessTransferMatrix R T 1 1 = 1 / star T := by rfl

/-! ## 2. Field Quotients, Möbius Transfer Function, and Disk Domains -/

/-- Complex field quotient $z = E^{(-)} / E^{(+)}$ of backward to forward plane-wave amplitudes.

Source correspondence: `prlv1.tex:154–156`, Eq. (4). -/
noncomputable def fieldQuotient (E : Fin 2 → ℂ) : ℂ :=
  E 1 / E 0

@[simp] lemma fieldQuotient_apply (E : Fin 2 → ℂ) : fieldQuotient E = E 1 / E 0 := by rfl

lemma fieldQuotient_electricFieldVec (ePlus eMinus : ℂ) :
    fieldQuotient (electricFieldVec ePlus eMinus) = eMinus / ePlus := by rfl

/-- The Möbius transfer function $z_a = f_{\mathsf{M}}(z_s) =
\frac{M_{10} + M_{11} z_s}{M_{00} + M_{01} z_s} =
\frac{\beta^\ast + \alpha^\ast z_s}{\alpha + \beta z_s}$ induced by a $2 \times 2$ transfer matrix
$\mathsf{M}$.

Source correspondence: `prlv1.tex:158–168`, Eq. (5) (`\label{accion}`). -/
noncomputable def transferFun (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : ℂ :=
  (M 1 0 + M 1 1 * z) / (M 0 0 + M 0 1 * z)

lemma transferFun_def (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    transferFun M z = (M 1 0 + M 1 1 * z) / (M 0 0 + M 0 1 * z) := by rfl

@[simp] lemma transferFun_su11Matrix (α β z : ℂ) :
    transferFun (su11Matrix α β) z = (star β + star α * z) / (α + β * z) := by rfl

/-- The open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$.

Source correspondence: `prlv1.tex:170–173`. -/
noncomputable def openUnitDisk : Set ℂ :=
  Metric.ball (0 : ℂ) 1

lemma openUnitDisk_def : openUnitDisk = Metric.ball (0 : ℂ) 1 := by rfl

@[simp] lemma mem_openUnitDisk_iff (z : ℂ) : z ∈ openUnitDisk ↔ ‖z‖ < 1 := by
  simp [openUnitDisk]

/-- The unit circle $\partial\mathbb{D} = \{z \in \mathbb{C} : |z| = 1\}$.

Source correspondence: `prlv1.tex:170–173`. -/
noncomputable def unitCircle : Set ℂ :=
  Metric.sphere (0 : ℂ) 1

lemma unitCircle_def : unitCircle = Metric.sphere (0 : ℂ) 1 := by rfl

@[simp] lemma mem_unitCircle_iff (z : ℂ) : z ∈ unitCircle ↔ ‖z‖ = 1 := by
  simp [unitCircle]

/-- The exterior region $\{z \in \mathbb{C} : |z| > 1\}$ outside the closed unit disk.

Source correspondence: `prlv1.tex:170–172`. -/
def exteriorDisk : Set ℂ :=
  {z : ℂ | 1 < ‖z‖}

lemma exteriorDisk_def : exteriorDisk = {z : ℂ | 1 < ‖z‖} := by rfl

@[simp] lemma mem_exteriorDisk_iff (z : ℂ) : z ∈ exteriorDisk ↔ 1 < ‖z‖ := by rfl

/-! ## 3. Fixed Points and Trace Classification of $\mathrm{SU}(1,1)$ Actions -/

/-- The trace discriminant $[\mathrm{Tr}(\mathsf{M})]^2 - 4$ (using the real part of the trace,
which equals $\mathrm{Tr}(\mathsf{M})$ for all $\mathsf{M} \in \mathrm{SU}(1,1)$).

Source correspondence: `prlv1.tex:184–201`, Eq. (6). -/
noncomputable def traceDiscr (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (M.trace).re ^ 2 - 4

@[simp] lemma traceDiscr_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    traceDiscr M = (M.trace).re ^ 2 - 4 := by rfl

/-- An $\mathrm{SU}(1,1)$ transfer matrix action is elliptic when $[\mathrm{Tr}(\mathsf{M})]^2 < 4$.

Source correspondence: `prlv1.tex:188–191`. -/
def IsEllipticAction (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (M.trace).re ^ 2 < 4

@[simp] lemma isEllipticAction_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsEllipticAction M ↔ (M.trace).re ^ 2 < 4 := by rfl

/-- An $\mathrm{SU}(1,1)$ transfer matrix action is hyperbolic when
$[\mathrm{Tr}(\mathsf{M})]^2 > 4$.

Source correspondence: `prlv1.tex:193–197`. -/
def IsHyperbolicAction (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  4 < (M.trace).re ^ 2

@[simp] lemma isHyperbolicAction_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsHyperbolicAction M ↔ 4 < (M.trace).re ^ 2 := by rfl

/-- An $\mathrm{SU}(1,1)$ transfer matrix action is parabolic when
$[\mathrm{Tr}(\mathsf{M})]^2 = 4$ (and $\mathsf{M}$ is non-scalar, i.e., $M_{01} \neq 0$).

Source correspondence: `prlv1.tex:199–201`. -/
def IsParabolicAction (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (M.trace).re ^ 2 = 4 ∧ M 0 1 ≠ 0

@[simp] lemma isParabolicAction_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsParabolicAction M ↔ (M.trace).re ^ 2 = 4 ∧ M 0 1 ≠ 0 := by rfl

/-- The complex square root of $[\mathrm{Tr}(\mathsf{M})]^2 - 4$: equals
$\sqrt{[\mathrm{Tr}(\mathsf{M})]^2 - 4}$ when $[\mathrm{Tr}(\mathsf{M})]^2 \ge 4$, and
$i\sqrt{4 - [\mathrm{Tr}(\mathsf{M})]^2}$ when $[\mathrm{Tr}(\mathsf{M})]^2 < 4$.

Source correspondence: `prlv1.tex:184–187`, Eq. (6). -/
noncomputable def traceDiscrSqrt (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  if 0 ≤ traceDiscr M then
    (Real.sqrt (traceDiscr M) : ℂ)
  else
    Complex.I * (Real.sqrt (-traceDiscr M) : ℂ)

lemma traceDiscrSqrt_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    traceDiscrSqrt M =
      if 0 ≤ traceDiscr M then (Real.sqrt (traceDiscr M) : ℂ)
      else Complex.I * (Real.sqrt (-traceDiscr M) : ℂ) := by rfl

/-- The $+$ branch of the fixed-point formula
$z_f = \frac{1}{2\beta}\left\{-2i\,\mathrm{Im}(\alpha) + \sqrt{[\mathrm{Tr}(\mathsf{M})]^2 - 4}
\right\}$.

Source correspondence: `prlv1.tex:184–187`, Eq. (6). -/
noncomputable def fixedPointPlus (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (1 / (2 * M 0 1)) * (-2 * Complex.I * ((M 0 0).im : ℂ) + traceDiscrSqrt M)

lemma fixedPointPlus_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    fixedPointPlus M =
      (1 / (2 * M 0 1)) * (-2 * Complex.I * ((M 0 0).im : ℂ) + traceDiscrSqrt M) := by rfl

/-- The $-$ branch of the fixed-point formula
$z_f = \frac{1}{2\beta}\left\{-2i\,\mathrm{Im}(\alpha) - \sqrt{[\mathrm{Tr}(\mathsf{M})]^2 - 4}
\right\}$.

Source correspondence: `prlv1.tex:184–187`, Eq. (6). -/
noncomputable def fixedPointMinus (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (1 / (2 * M 0 1)) * (-2 * Complex.I * ((M 0 0).im : ℂ) - traceDiscrSqrt M)

lemma fixedPointMinus_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    fixedPointMinus M =
      (1 / (2 * M 0 1)) * (-2 * Complex.I * ((M 0 0).im : ℂ) - traceDiscrSqrt M) := by rfl

/-! ## 4. Euclidean and Hyperbolic Regular Tessellations $\{p, q\}$ -/

/-- A pair $\{p, q\}$ of polygon edge count $p \ge 3$ and vertex valency $q \ge 3$ defines a
regular Euclidean tessellation if $(p - 2)(q - 2) = 4$.

Source correspondence: `prlv1.tex:213–221`. -/
def IsEuclideanRegularTiling (p q : ℕ) : Prop :=
  3 ≤ p ∧ 3 ≤ q ∧ (p - 2) * (q - 2) = 4

@[simp] lemma isEuclideanRegularTiling_iff (p q : ℕ) :
    IsEuclideanRegularTiling p q ↔ 3 ≤ p ∧ 3 ≤ q ∧ (p - 2) * (q - 2) = 4 := by rfl

/-- A pair $\{p, q\}$ of polygon edge count $p \ge 3$ and vertex valency $q \ge 3$ defines a
regular hyperbolic tessellation of the unit disk if $(p - 2)(q - 2) > 4$.

Source correspondence: `prlv1.tex:223–225`. -/
def IsHyperbolicRegularTiling (p q : ℕ) : Prop :=
  3 ≤ p ∧ 3 ≤ q ∧ 4 < (p - 2) * (q - 2)

@[simp] lemma isHyperbolicRegularTiling_iff (p q : ℕ) :
    IsHyperbolicRegularTiling p q ↔ 3 ≤ p ∧ 3 ≤ q ∧ 4 < (p - 2) * (q - 2) := by rfl

/-! ## 5. Fuchsian Generators $\mathsf{A}$ and $\mathsf{B}$ and Fundamental Ideal Triangle -/

/-- The parabolic generator
$\mathsf{A} = \begin{pmatrix} 1 + i/\sqrt{3} & 1/\sqrt{3} \\ 1/\sqrt{3} & 1 - i/\sqrt{3}
\end{pmatrix}$ fixing the vertex $-i$.

Source correspondence: `prlv1.tex:262–271`, Eq. (7) (`\label{mattrian}`). -/
noncomputable def matrixA : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 + Complex.I / (Real.sqrt 3 : ℂ), 1 / (Real.sqrt 3 : ℂ);
     1 / (Real.sqrt 3 : ℂ), 1 - Complex.I / (Real.sqrt 3 : ℂ)]

lemma matrixA_def :
    matrixA =
      !![1 + Complex.I / (Real.sqrt 3 : ℂ), 1 / (Real.sqrt 3 : ℂ);
         1 / (Real.sqrt 3 : ℂ), 1 - Complex.I / (Real.sqrt 3 : ℂ)] := by rfl

@[simp] lemma matrixA_apply_zero_zero : matrixA 0 0 = 1 + Complex.I / (Real.sqrt 3 : ℂ) := by rfl
@[simp] lemma matrixA_apply_zero_one : matrixA 0 1 = 1 / (Real.sqrt 3 : ℂ) := by rfl
@[simp] lemma matrixA_apply_one_zero : matrixA 1 0 = 1 / (Real.sqrt 3 : ℂ) := by rfl
@[simp] lemma matrixA_apply_one_one : matrixA 1 1 = 1 - Complex.I / (Real.sqrt 3 : ℂ) := by rfl

/-- The elliptic generator
$\mathsf{B} = \begin{pmatrix} 2i/\sqrt{3} & -1/\sqrt{3} \\ -1/\sqrt{3} & -2i/\sqrt{3}
\end{pmatrix}$ fixing the midpoint $i(2 - \sqrt{3})$ of the upper edge of the fundamental
triangle.

Source correspondence: `prlv1.tex:273–280`, Eq. (7) (`\label{mattrian}`). -/
noncomputable def matrixB : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2 * Complex.I / (Real.sqrt 3 : ℂ), -1 / (Real.sqrt 3 : ℂ);
     -1 / (Real.sqrt 3 : ℂ), -2 * Complex.I / (Real.sqrt 3 : ℂ)]

lemma matrixB_def :
    matrixB =
      !![2 * Complex.I / (Real.sqrt 3 : ℂ), -1 / (Real.sqrt 3 : ℂ);
         -1 / (Real.sqrt 3 : ℂ), -2 * Complex.I / (Real.sqrt 3 : ℂ)] := by rfl

@[simp] lemma matrixB_apply_zero_zero :
    matrixB 0 0 = 2 * Complex.I / (Real.sqrt 3 : ℂ) := by rfl
@[simp] lemma matrixB_apply_zero_one : matrixB 0 1 = -1 / (Real.sqrt 3 : ℂ) := by rfl
@[simp] lemma matrixB_apply_one_zero : matrixB 1 0 = -1 / (Real.sqrt 3 : ℂ) := by rfl
@[simp] lemma matrixB_apply_one_one :
    matrixB 1 1 = -2 * Complex.I / (Real.sqrt 3 : ℂ) := by rfl

/-- Integer power $M^k$ ($k \in \mathbb{Z}$) of an invertible $2 \times 2$ complex matrix $M$:
equals $M^k$ for $k \ge 0$ and $(M^{-1})^{-k}$ for $k < 0$. -/
noncomputable def matrixZPow (M : Matrix (Fin 2) (Fin 2) ℂ) (k : ℤ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if 0 ≤ k then M ^ k.toNat else M⁻¹ ^ (-k).toNat

lemma matrixZPow_def (M : Matrix (Fin 2) (Fin 2) ℂ) (k : ℤ) :
    matrixZPow M k = if 0 ≤ k then M ^ k.toNat else M⁻¹ ^ (-k).toNat := by rfl

@[simp] lemma matrixZPow_zero (M : Matrix (Fin 2) (Fin 2) ℂ) : matrixZPow M 0 = 1 := by
  simp [matrixZPow_def]

@[simp] lemma matrixZPow_one (M : Matrix (Fin 2) (Fin 2) ℂ) : matrixZPow M 1 = M := by
  simp [matrixZPow_def]

@[simp] lemma matrixZPow_neg_one (M : Matrix (Fin 2) (Fin 2) ℂ) : matrixZPow M (-1) = M⁻¹ := by
  simp [matrixZPow_def]

@[simp] lemma matrixZPow_natCast (M : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    matrixZPow M (n : ℤ) = M ^ n := by
  simp [matrixZPow_def]

/-- The fixed point $i(2 - \sqrt{3})$ of $\mathsf{B}$ inside the open unit disk.

Source correspondence: `prlv1.tex:281–282`. -/
noncomputable def diskFixedPointB : ℂ :=
  Complex.I * (2 - (Real.sqrt 3 : ℂ))

lemma diskFixedPointB_def :
    diskFixedPointB = Complex.I * (2 - (Real.sqrt 3 : ℂ)) := by rfl

/-- The bottom ideal vertex $-i$ of the fundamental equilateral triangle (fixed point of
$\mathsf{A}$).

Source correspondence: `prlv1.tex:281` and `prlv1.tex:328–331`. -/
def idealVertex0 : ℂ :=
  -Complex.I

lemma idealVertex0_def : idealVertex0 = -Complex.I := by rfl

/-- The upper-right ideal vertex $\exp(i\pi/6) = \frac{\sqrt{3} + i}{2}$ of the fundamental
equilateral triangle (fixed point of $\mathsf{A}\mathsf{B}$).

Source correspondence: `prlv1.tex:328–331`. -/
noncomputable def idealVertex1 : ℂ :=
  Complex.exp (Complex.I * (Real.pi : ℂ) / 6)

lemma idealVertex1_def :
    idealVertex1 = Complex.exp (Complex.I * (Real.pi : ℂ) / 6) := by rfl

/-- The upper-left ideal vertex $\exp(i 5\pi/6) = \frac{-\sqrt{3} + i}{2}$ of the fundamental
equilateral triangle (fixed point of $\mathsf{B}\mathsf{A}$).

Source correspondence: `prlv1.tex:328–331`. -/
noncomputable def idealVertex2 : ℂ :=
  Complex.exp (Complex.I * 5 * (Real.pi : ℂ) / 6)

lemma idealVertex2_def :
    idealVertex2 = Complex.exp (Complex.I * 5 * (Real.pi : ℂ) / 6) := by rfl

/-! ## 6. Farey Dual-Tree Word Rules (Table I, Eq. (8), Eq. (9)) -/

/-- The ternary alphabet $\{\mathsf{B}, \mathsf{A}, \mathsf{A}^{-1}\}$ of basic optical layers used
to build quasiperiodic words.

Source correspondence: `prlv1.tex:243–246`, `prlv1.tex:284–288`, `prlv1.tex:336–338`, and
`prlv1.tex:413–415`. -/
inductive Letter : Type
  | B : Letter
  | A : Letter
  | AInv : Letter
  deriving DecidableEq, Repr

/-- A word in the basic alphabet $\{\mathsf{B}, \mathsf{A}, \mathsf{A}^{-1}\}$.

Source correspondence: `prlv1.tex:103–104` and `prlv1.tex:336–338`. -/
abbrev Word : Type := List Letter

/-- Formal inverse of a single letter in $\{\mathsf{B}, \mathsf{A}, \mathsf{A}^{-1}\}$, using the
projective identity $\mathsf{B}^{-1} \equiv \mathsf{B}$ (`prlv1.tex:286–287`). -/
@[expose]
def Letter.inv : Letter → Letter
  | .B => .B
  | .A => .AInv
  | .AInv => .A

@[simp] lemma Letter.inv_B : Letter.B.inv = .B := by rfl
@[simp] lemma Letter.inv_A : Letter.A.inv = .AInv := by rfl
@[simp] lemma Letter.inv_AInv : Letter.AInv.inv = .A := by rfl
@[simp] lemma Letter.inv_inv (l : Letter) : l.inv.inv = l := by cases l <;> rfl

/-- Formal inverse of a word, reversing letter order and inverting each letter. -/
@[expose]
def wordInv (W : Word) : Word :=
  (W.map Letter.inv).reverse

@[simp] lemma wordInv_nil : wordInv [] = [] := by rfl
@[simp] lemma wordInv_singleton (l : Letter) : wordInv [l] = [l.inv] := by rfl
lemma wordInv_def (W : Word) : wordInv W = (W.map Letter.inv).reverse := by rfl

@[simp] lemma wordInv_append (W₁ W₂ : Word) : wordInv (W₁ ++ W₂) = wordInv W₂ ++ wordInv W₁ := by
  simp [wordInv_def]

@[simp] lemma wordInv_wordInv (W : Word) : wordInv (wordInv W) = W := by
  simp [wordInv_def, List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def]

/-- Checks whether two adjacent letters cancel in the projective group
$\langle \mathsf{A}, \mathsf{B} \mid \mathsf{B}^2 = 1 \rangle$. -/
@[expose]
def Letter.cancels (l₁ l₂ : Letter) : Bool :=
  l₁.inv == l₂

lemma Letter.cancels_def (l₁ l₂ : Letter) : l₁.cancels l₂ = (l₁.inv == l₂) := by rfl

@[simp] lemma Letter.cancels_eq_true_iff (l₁ l₂ : Letter) :
    l₁.cancels l₂ = true ↔ l₁.inv = l₂ := by
  simp [Letter.cancels_def]

/-- Right-to-left stack-based free reduction of a word in
$\langle \mathsf{A}, \mathsf{B} \mid \mathsf{B}^2 = 1 \rangle$. -/
@[expose]
def reduceWord : Word → Word :=
  List.foldr
    (fun l acc =>
      match acc with
      | [] => [l]
      | h :: t => if l.cancels h then t else l :: h :: t)
    []

@[simp] lemma reduceWord_nil : reduceWord [] = [] := by rfl

lemma reduceWord_cons (l : Letter) (W : Word) :
    reduceWord (l :: W) =
      match reduceWord W with
      | [] => [l]
      | h :: t => if l.cancels h then t else l :: h :: t := by
  rfl

/-- The transfer matrix in $\mathrm{SU}(1,1)$ associated to a single letter.

Source correspondence: `prlv1.tex:262–288`, Eq. (7). -/
noncomputable def Letter.toMatrix : Letter → Matrix (Fin 2) (Fin 2) ℂ
  | .B => matrixB
  | .A => matrixA
  | .AInv => !![1 - Complex.I / (Real.sqrt 3 : ℂ), -1 / (Real.sqrt 3 : ℂ);
                -1 / (Real.sqrt 3 : ℂ), 1 + Complex.I / (Real.sqrt 3 : ℂ)]

@[simp] lemma Letter.toMatrix_B : Letter.B.toMatrix = matrixB := by rfl
@[simp] lemma Letter.toMatrix_A : Letter.A.toMatrix = matrixA := by rfl

lemma Letter.toMatrix_AInv :
    Letter.AInv.toMatrix =
      !![1 - Complex.I / (Real.sqrt 3 : ℂ), -1 / (Real.sqrt 3 : ℂ);
         -1 / (Real.sqrt 3 : ℂ), 1 + Complex.I / (Real.sqrt 3 : ℂ)] := by rfl

/-- The transfer matrix of a word, obtained by multiplying the matrices of its letters in order.

Source correspondence: `prlv1.tex:147–149`. -/
noncomputable def wordToMatrix (W : Word) : Matrix (Fin 2) (Fin 2) ℂ :=
  (W.map Letter.toMatrix).prod

lemma wordToMatrix_def (W : Word) : wordToMatrix W = (W.map Letter.toMatrix).prod := by rfl
@[simp] lemma wordToMatrix_nil : wordToMatrix [] = 1 := by rfl
@[simp] lemma wordToMatrix_cons (l : Letter) (W : Word) :
    wordToMatrix (l :: W) = l.toMatrix * wordToMatrix W := by rfl
lemma wordToMatrix_singleton (l : Letter) : wordToMatrix [l] = l.toMatrix := by
  simp [wordToMatrix_def]
@[simp] lemma wordToMatrix_append (W₁ W₂ : Word) :
    wordToMatrix (W₁ ++ W₂) = wordToMatrix W₁ * wordToMatrix W₂ := by
  simp [wordToMatrix_def, List.map_append, List.prod_append]

/-- Orientation coloring of triangles in the hyperbolic tessellation:
`red` (clockwise oriented from the barycenter) and `yellow` (counterclockwise oriented).

Source correspondence: `prlv1.tex:309–310` and `prlv1.tex:345–350`, Table I (`\label{unica}`). -/
inductive TriangleColor : Type
  | red : TriangleColor
  | yellow : TriangleColor
  deriving DecidableEq, Repr

/-- Opposite triangle color after crossing an edge of the tessellation. -/
@[expose]
def TriangleColor.flip : TriangleColor → TriangleColor
  | .red => .yellow
  | .yellow => .red

@[simp] lemma TriangleColor.flip_red : TriangleColor.red.flip = .yellow := by rfl
@[simp] lemma TriangleColor.flip_yellow : TriangleColor.yellow.flip = .red := by rfl
@[simp] lemma TriangleColor.flip_flip (c : TriangleColor) : c.flip.flip = c := by cases c <;> rfl

/-- Recursive generator state $(\mathsf{A}_n, \mathsf{B}_n)$ of words at generation $n$ in Table I,
together with the current triangle color.

Source correspondence: `prlv1.tex:302–324` and `prlv1.tex:351–362`, Table I (`\label{unica}`). -/
@[ext]
structure TableWordState where
  /-- Orientation coloring (`red` or `yellow`) of the current triangle. -/
  color : TriangleColor
  /-- Word representing the parabolic generator $\mathsf{A}_n$. -/
  wordA : Word
  /-- Word representing the elliptic involution generator $\mathsf{B}_n$. -/
  wordB : Word
  deriving DecidableEq, Repr

/-- The initial state at the origin $z_0 = 0$ (red fundamental triangle) with
$\mathsf{A}_0 = \mathsf{A}$ and $\mathsf{B}_0 = \mathsf{B}$.

Source correspondence: `prlv1.tex:359–361`. -/
@[expose]
def initTableWordState : TableWordState :=
  { color := .red, wordA := [.A], wordB := [.B] }

lemma initTableWordState_def :
    initTableWordState = { color := .red, wordA := [.A], wordB := [.B] } := by rfl

@[simp] lemma initTableWordState_color : initTableWordState.color = .red := by rfl
@[simp] lemma initTableWordState_wordA : initTableWordState.wordA = [.A] := by rfl
@[simp] lemma initTableWordState_wordB : initTableWordState.wordB = [.B] := by rfl

/-- The partial transition word $\mathrm{Trans}$ in Table I for a given starting triangle color and
crossed side $s \in \{0, 1, 2\}$.

Source correspondence: `prlv1.tex:308–323`, Table I (`\label{unica}`), columns ``Trans''. -/
@[expose]
def tableTransWord (st : TableWordState) (side : Fin 3) : Word :=
  match st.color, side.val with
  | .red, 0 => st.wordB
  | .red, 1 => st.wordA
  | .red, _ => wordInv st.wordA
  | .yellow, 0 => st.wordB
  | .yellow, 1 => wordInv st.wordA
  | .yellow, _ => st.wordA

/-- Single recursive step of Table I updating $(\mathsf{A}_n, \mathsf{B}_n)$ to
$(\mathsf{A}_{n+1}, \mathsf{B}_{n+1})$ (freely reduced in
$\langle \mathsf{A}, \mathsf{B} \mid \mathsf{B}^2 = 1 \rangle$) and flipping the triangle color.

Source correspondence: `prlv1.tex:308–323`, Table I (`\label{unica}`). -/
@[expose]
def tableNextWordState (st : TableWordState) (side : Fin 3) : TableWordState :=
  match st.color, side.val with
  | .red, 0 =>
      { color := .yellow, wordA := reduceWord (st.wordB ++ st.wordA ++ st.wordB),
        wordB := st.wordB }
  | .red, 1 =>
      { color := .yellow, wordA := st.wordA,
        wordB := reduceWord (st.wordA ++ st.wordB ++ wordInv st.wordA) }
  | .red, _ =>
      { color := .yellow, wordA := wordInv st.wordA,
        wordB := reduceWord (wordInv st.wordA ++ st.wordB ++ st.wordA) }
  | .yellow, 0 =>
      { color := .red, wordA := reduceWord (st.wordB ++ wordInv st.wordA ++ st.wordB),
        wordB := st.wordB }
  | .yellow, 1 =>
      { color := .red, wordA := st.wordA,
        wordB := reduceWord (wordInv st.wordA ++ st.wordB ++ st.wordA) }
  | .yellow, _ =>
      { color := .red, wordA := wordInv st.wordA,
        wordB := reduceWord (st.wordA ++ st.wordB ++ wordInv st.wordA) }

/-- The side crossed at step $n$ along the zig-zag path in Fig. 2: periodic sequence
$0, 1, 2, 0, 1, 2, \dots$.

Source correspondence: `prlv1.tex:364–383`, Eq. (8) (`\label{eq:1}`) and Fig. 2. -/
@[expose]
def zigZagSide (n : ℕ) : Fin 3 :=
  ⟨n % 3, Nat.mod_lt n (by decide)⟩

/-- The Table I generator state at generation $n$ along the zig-zag path of Fig. 2. -/
@[expose]
def zigZagWordState : ℕ → TableWordState
  | 0 => initTableWordState
  | n + 1 => tableNextWordState (zigZagWordState n) (zigZagSide n)

@[simp] lemma zigZagWordState_zero : zigZagWordState 0 = initTableWordState := by rfl
@[simp] lemma zigZagWordState_succ (n : ℕ) :
    zigZagWordState (n + 1) = tableNextWordState (zigZagWordState n) (zigZagSide n) := by rfl

/-- The partial word transforming $z_n$ into $z_{n+1}$ along the zig-zag path of Fig. 2.

Source correspondence: `prlv1.tex:368–383`, Eq. (8) (`\label{eq:1}`). -/
@[expose]
def zigZagStepWord (n : ℕ) : Word :=
  tableTransWord (zigZagWordState n) (zigZagSide n)

/-- The total concatenated word connecting the origin $z_0$ with $z_n$ along the zig-zag path of
Fig. 2 in partial-step order.

Source correspondence: `prlv1.tex:384–385` and `prlv1.tex:402–404` (Fig. 3 caption). -/
@[expose]
def zigZagTotalWord : ℕ → Word
  | 0 => []
  | n + 1 => zigZagTotalWord n ++ zigZagStepWord n

@[simp] lemma zigZagTotalWord_zero : zigZagTotalWord 0 = [] := by rfl
@[simp] lemma zigZagTotalWord_succ (n : ℕ) :
    zigZagTotalWord (n + 1) = zigZagTotalWord n ++ zigZagStepWord n := by rfl

/-- The total composed word connecting the origin $z_0$ with $z_n$ along the zig-zag path of
Fig. 2 in Möbius function-composition order $f_{\mathrm{Trans}_{n-1}} \circ \cdots \circ
f_{\mathrm{Trans}_0}$.

Source correspondence: `prlv1.tex:351–385`, Eq. (8) (`\label{eq:1}`) and Fig. 2. -/
@[expose]
def zigZagComposedWord : ℕ → Word
  | 0 => []
  | n + 1 => zigZagStepWord n ++ zigZagComposedWord n

@[simp] lemma zigZagComposedWord_zero : zigZagComposedWord 0 = [] := by rfl
@[simp] lemma zigZagComposedWord_succ (n : ℕ) :
    zigZagComposedWord (n + 1) = zigZagStepWord n ++ zigZagComposedWord n := by rfl

/-- Matrix-level state $(\mathsf{A}_n, \mathsf{B}_n)$ for Table I recursion in
$\mathrm{SU}(1,1)$.

Source correspondence: `prlv1.tex:308–323`, Table I (`\label{unica}`). -/
@[ext]
structure TableMatrixState where
  /-- Orientation coloring (`red` or `yellow`) of the current triangle. -/
  color : TriangleColor
  /-- $\mathrm{SU}(1,1)$ matrix representing the parabolic generator $\mathsf{A}_n$. -/
  matA : Matrix (Fin 2) (Fin 2) ℂ
  /-- $\mathrm{SU}(1,1)$ matrix representing the elliptic involution $\mathsf{B}_n$. -/
  matB : Matrix (Fin 2) (Fin 2) ℂ

/-- Initial matrix state $(\mathsf{A}_0, \mathsf{B}_0) = (\mathsf{A}, \mathsf{B})$ at $z_0 = 0$. -/
noncomputable def initTableMatrixState : TableMatrixState :=
  { color := .red, matA := matrixA, matB := matrixB }

lemma initTableMatrixState_def :
    initTableMatrixState = { color := .red, matA := matrixA, matB := matrixB } := by rfl

@[simp] lemma initTableMatrixState_color : initTableMatrixState.color = .red := by rfl
@[simp] lemma initTableMatrixState_matA : initTableMatrixState.matA = matrixA := by rfl
@[simp] lemma initTableMatrixState_matB : initTableMatrixState.matB = matrixB := by rfl

/-- The transition matrix $\mathrm{Trans}_n$ in Table I for a given matrix state and side
$s \in \{0, 1, 2\}$. -/
noncomputable def tableTransMatrix (st : TableMatrixState) (side : Fin 3) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  match st.color, side.val with
  | .red, 0 => st.matB
  | .red, 1 => st.matA
  | .red, _ => st.matA⁻¹
  | .yellow, 0 => st.matB
  | .yellow, 1 => st.matA⁻¹
  | .yellow, _ => st.matA

@[simp] lemma tableTransMatrix_red_zero (st : TableMatrixState) (hc : st.color = .red) :
    tableTransMatrix st 0 = st.matB := by simp [tableTransMatrix, hc]
@[simp] lemma tableTransMatrix_red_one (st : TableMatrixState) (hc : st.color = .red) :
    tableTransMatrix st 1 = st.matA := by simp [tableTransMatrix, hc]
@[simp] lemma tableTransMatrix_red_two (st : TableMatrixState) (hc : st.color = .red) :
    tableTransMatrix st 2 = st.matA⁻¹ := by simp [tableTransMatrix, hc]
@[simp] lemma tableTransMatrix_yellow_zero (st : TableMatrixState) (hc : st.color = .yellow) :
    tableTransMatrix st 0 = st.matB := by simp [tableTransMatrix, hc]
@[simp] lemma tableTransMatrix_yellow_one (st : TableMatrixState) (hc : st.color = .yellow) :
    tableTransMatrix st 1 = st.matA⁻¹ := by simp [tableTransMatrix, hc]
@[simp] lemma tableTransMatrix_yellow_two (st : TableMatrixState) (hc : st.color = .yellow) :
    tableTransMatrix st 2 = st.matA := by simp [tableTransMatrix, hc]

/-- Matrix-level recursive step of Table I updating $(\mathsf{A}_n, \mathsf{B}_n)$ to
$(\mathsf{A}_{n+1}, \mathsf{B}_{n+1})$. -/
noncomputable def tableNextMatrixState (st : TableMatrixState) (side : Fin 3) :
    TableMatrixState :=
  match st.color, side.val with
  | .red, 0 =>
      { color := .yellow, matA := st.matB * st.matA * st.matB, matB := st.matB }
  | .red, 1 =>
      { color := .yellow, matA := st.matA, matB := st.matA * st.matB * st.matA⁻¹ }
  | .red, _ =>
      { color := .yellow, matA := st.matA⁻¹, matB := st.matA⁻¹ * st.matB * st.matA }
  | .yellow, 0 =>
      { color := .red, matA := st.matB * st.matA⁻¹ * st.matB, matB := st.matB }
  | .yellow, 1 =>
      { color := .red, matA := st.matA, matB := st.matA⁻¹ * st.matB * st.matA }
  | .yellow, _ =>
      { color := .red, matA := st.matA⁻¹, matB := st.matA * st.matB * st.matA⁻¹ }

lemma tableNextMatrixState_red_zero (st : TableMatrixState) (hc : st.color = .red) :
    tableNextMatrixState st 0 =
      { color := .yellow, matA := st.matB * st.matA * st.matB, matB := st.matB } := by
  simp [tableNextMatrixState, hc]
lemma tableNextMatrixState_red_one (st : TableMatrixState) (hc : st.color = .red) :
    tableNextMatrixState st 1 =
      { color := .yellow, matA := st.matA, matB := st.matA * st.matB * st.matA⁻¹ } := by
  simp [tableNextMatrixState, hc]
lemma tableNextMatrixState_red_two (st : TableMatrixState) (hc : st.color = .red) :
    tableNextMatrixState st 2 =
      { color := .yellow, matA := st.matA⁻¹, matB := st.matA⁻¹ * st.matB * st.matA } := by
  simp [tableNextMatrixState, hc]
lemma tableNextMatrixState_yellow_zero (st : TableMatrixState) (hc : st.color = .yellow) :
    tableNextMatrixState st 0 =
      { color := .red, matA := st.matB * st.matA⁻¹ * st.matB, matB := st.matB } := by
  simp [tableNextMatrixState, hc]
lemma tableNextMatrixState_yellow_one (st : TableMatrixState) (hc : st.color = .yellow) :
    tableNextMatrixState st 1 =
      { color := .red, matA := st.matA, matB := st.matA⁻¹ * st.matB * st.matA } := by
  simp [tableNextMatrixState, hc]
lemma tableNextMatrixState_yellow_two (st : TableMatrixState) (hc : st.color = .yellow) :
    tableNextMatrixState st 2 =
      { color := .red, matA := st.matA⁻¹, matB := st.matA * st.matB * st.matA⁻¹ } := by
  simp [tableNextMatrixState, hc]

/-- The core alternating product $\mathsf{A}^{k_1} \mathsf{B} \mathsf{A}^{k_2} \cdots \mathsf{B}
\mathsf{A}^{k_r}$ inside Eq. (9). -/
noncomputable def antoineCoreMatrix : List ℤ → Matrix (Fin 2) (Fin 2) ℂ
  | [] => 1
  | [k] => matrixZPow matrixA k
  | k :: k' :: rest => matrixZPow matrixA k * matrixB * antoineCoreMatrix (k' :: rest)

@[simp] lemma antoineCoreMatrix_nil : antoineCoreMatrix [] = 1 := by rfl
@[simp] lemma antoineCoreMatrix_singleton (k : ℤ) :
    antoineCoreMatrix [k] = matrixZPow matrixA k := by rfl
@[simp] lemma antoineCoreMatrix_cons_cons (k k' : ℤ) (rest : List ℤ) :
    antoineCoreMatrix (k :: k' :: rest) =
      matrixZPow matrixA k * matrixB * antoineCoreMatrix (k' :: rest) := by rfl

/-- The alternating normal-form transfer matrix
$\mathsf{M}(s, k_1, \ldots, k_r) = \mathsf{B}^{s_1} \mathsf{A}^{k_1} \mathsf{B} \mathsf{A}^{k_2}
\cdots \mathsf{B} \mathsf{A}^{k_r} \mathsf{B}^{s_2}$ with $s_1, s_2 \in \{0, 1\}$ (encoded as
Booleans) and integer exponents $[k_1, \ldots, k_r]$.

Source correspondence: `prlv1.tex:387–397`, Eq. (9) (`\label{eq:Antoine}`). -/
noncomputable def antoineWordMatrix (s₁ s₂ : Bool) (ks : List ℤ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (if s₁ then matrixB else 1) * antoineCoreMatrix ks * (if s₂ then matrixB else 1)

lemma antoineWordMatrix_def (s₁ s₂ : Bool) (ks : List ℤ) :
    antoineWordMatrix s₁ s₂ ks =
      (if s₁ then matrixB else 1) * antoineCoreMatrix ks * (if s₂ then matrixB else 1) := by rfl

/-! ## 7. Discrete Fourier Transform and Structure Factor (Eq. (10)) -/

/-- Complex cube-root-of-unity numerical assignment $f_n \in \{1, e^{2\pi i/3}, e^{-2\pi i/3}\}$
for the letters $\mathsf{B}, \mathsf{A}, \mathsf{A}^{-1}$.

Source correspondence: `prlv1.tex:413–415`. -/
noncomputable def letterPhase : Letter → ℂ
  | .B => 1
  | .A => Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
  | .AInv => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I / 3)

@[simp] lemma letterPhase_B : letterPhase .B = 1 := by rfl
@[simp] lemma letterPhase_A :
    letterPhase .A = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) := by rfl
@[simp] lemma letterPhase_AInv :
    letterPhase .AInv = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I / 3) := by rfl

/-- Numerical sequence $f_n$ associated to the $n$-th letter of a word $W$ (0 outside $n < L$).

Source correspondence: `prlv1.tex:413–416`. -/
noncomputable def wordPhaseSeq (W : Word) (n : ℕ) : ℂ :=
  match W[n]? with
  | some l => letterPhase l
  | none => 0

lemma wordPhaseSeq_def (W : Word) (n : ℕ) :
    wordPhaseSeq W n =
      match W[n]? with
      | some l => letterPhase l
      | none => 0 := by rfl

/-- The discrete Fourier transform
$F_k = \sum_{n=0}^{L-1} f_n \exp\left(-\frac{2\pi i k n}{L}\right)$ of a word $W$ of length
$L = W.\mathrm{length}$.

Source correspondence: `prlv1.tex:416–420`, Eq. (10). -/
noncomputable def wordDFT (W : Word) (k : ℕ) : ℂ :=
  ∑ n ∈ Finset.range W.length,
    wordPhaseSeq W n *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (n : ℂ) / (W.length : ℂ)))

lemma wordDFT_def (W : Word) (k : ℕ) :
    wordDFT W k =
      ∑ n ∈ Finset.range W.length,
        wordPhaseSeq W n *
          Complex.exp
            (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (n : ℂ) / (W.length : ℂ))) := by rfl

/-- The structure factor (power spectrum) $|F_k|^2$ of a word $W$ at mode $k$.

Source correspondence: `prlv1.tex:420–421`. -/
noncomputable def structureFactor (W : Word) (k : ℕ) : ℝ :=
  ‖wordDFT W k‖ ^ 2

@[simp] lemma structureFactor_apply (W : Word) (k : ℕ) :
    structureFactor W k = ‖wordDFT W k‖ ^ 2 := by rfl

end Papers.arxiv_0807_2619
