module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Algebraic Connectivity
   Characterization of Ensemble Random Hypergraphs", arXiv:2310.08700,
   https://arxiv.org/abs/2310.08700. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LiebConcavity
public import PaperLib.Probability.Concentration.MatrixChernoff
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Order-2M Square Tensors, Einstein Product, and Spectral Functional Calculus

This module formalizes Section 2 (`\label{sec: Tensor Review}`) of Shih-Yu Chang,
*Algebraic Connectivity Characterization of Ensemble Random Hypergraphs*
(`TenConHypergraph_v2.tex`, `arXiv:2310.08700`).

An order-`2M` square tensor in `𝕜^{I₁ × ... × I_M × I₁ × ... × I_M}` is represented over the
canonical multi-index type `MultiIndex M I := ∀ r : Fin M, Fin (I r)` as a square matrix
`SquareTensor M I 𝕜 := Matrix (MultiIndex M I) (MultiIndex M I) 𝕜`, with the uniform specialization
`UniformTensor M m 𝕜 := Matrix (Fin M → Fin m) (Fin M → Fin m) 𝕜` of dimension `m ^ M × m ^ M`.
Under this canonical multi-index identification, the Einstein product `⋆_M` coincides with matrix
multiplication, the identity tensor `ℐ` with `1`, conjugate transpose `𝒳^H` with `Xᴴ`, semidefinite
ordering `𝒳 ⪰ 𝒴` with Loewner order `Y ≤ X`, tensor functional calculus `g(𝒳)` with `cfc g X`,
tensor exponential `e^𝒳` with `NormedSpace.exp X`, and tensor logarithm with `cfc Real.log X`.

## Main declarations

- `MultiIndex`, `SquareTensor`, `UniformTensor`, `card_multiIndex`, `card_uniformIndex`
- `einsteinMul`, `einsteinMul_def`, `einsteinMul_apply`, `identityTensor_apply_eq_prod_ite`
- `IsUnitaryTensor`, `IsInverseTensor`, `tensorInner`, `tensorFrobNorm`
- `kthEigenvalue`, `kthEigenvalue_def`, `kthEigenvalue_antitone`, `kthEigenvalue_one_eq_lambdaMax`,
  `kthEigenvalue_card_eq_lambdaMin`, `kthEigenvalue_neg`
- `tensorFunc`, `tensorFunc_mono`, `tensorExp`, `tensorLog`, `posDef_tensorExp`,
  `tensorLog_tensorExp`, `tensorExp_tensorLog`, `convexOn_re_tensorTrace_tensorExp`,
  `re_tensorTrace_tensorExp_mono`, `tensorLog_mono`, `tensorLog_concave`

## Source correspondence

All references are to `TenConHypergraph_v2.tex`:
- Section 2.1.1 (`\label{sec:Tensor Notations}`, Definitions `\label{def: zero tensor}` through
  `\label{def: inverse of a tensor}`, Equations (3)–(10)): `MultiIndex`, `SquareTensor`,
  `UniformTensor`, `einsteinMul`, `identityTensor_apply_eq_prod_ite`, `IsUnitaryTensor`,
  `IsInverseTensor`, `tensorInner`, `tensorFrobNorm`.
- Section 2.1.2 (`\label{sec:Tensor Functions}`, Definition `\label{def: tensor exponential}`,
  Equations (11)–(17)): `kthEigenvalue`, `tensorFunc`, `tensorFunc_mono`, `tensorExp`,
  `tensorLog`, `posDef_tensorExp`, `convexOn_re_tensorTrace_tensorExp`,
  `re_tensorTrace_tensorExp_mono`, `tensorLog_mono`, `tensorLog_concave`.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory NormedSpace
open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2310_08700

/-! ### 1. Multi-Index Carriers and Order-2M Square Tensors -/

/-- Multi-index type `(i₁, ..., i_M)` with `1 ≤ i_r ≤ I_r` (0-indexed via `Fin (I r)`). -/
abbrev MultiIndex (M : ℕ) (I : Fin M → ℕ) : Type := ∀ r : Fin M, Fin (I r)

/-- Square order-`2M` tensor over `𝕜` with mode dimensions `I : Fin M → ℕ`, represented as a
square matrix indexed by `MultiIndex M I`. -/
abbrev SquareTensor (M : ℕ) (I : Fin M → ℕ) (𝕜 : Type*) : Type _ :=
  Matrix (MultiIndex M I) (MultiIndex M I) 𝕜

/-- Uniform order-`2M` square tensor over `𝕜` with equal mode dimension `m` on all `M` modes. -/
abbrev UniformTensor (M m : ℕ) (𝕜 : Type*) : Type _ :=
  Matrix (Fin M → Fin m) (Fin M → Fin m) 𝕜

/-- Total multi-index cardinality `𝕀_M = ∏_{r=1}^M I_r`. -/
lemma card_multiIndex (M : ℕ) (I : Fin M → ℕ) :
    Fintype.card (MultiIndex M I) = ∏ r : Fin M, I r := by
  simp [MultiIndex]

/-- Uniform multi-index cardinality `m ^ M`. -/
lemma card_uniformIndex (M m : ℕ) :
    Fintype.card (Fin M → Fin m) = m ^ M := by
  simp

/-! ### 2. Einstein Product, Identity, Unitary, Inverse, Trace, and Frobenius Norm -/

/-- Einstein contraction product `𝒳 ⋆_M 𝒴` of two order-`2M` square tensors over `M` shared
modes, coinciding with matrix multiplication over the multi-index carrier. -/
def einsteinMul {ι : Type*} [Fintype ι] {𝕜 : Type*} [Mul 𝕜] [AddCommMonoid 𝕜]
    (X Y : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 := X * Y

/-- Definitional unfolding of `einsteinMul`. -/
lemma einsteinMul_def {ι : Type*} [Fintype ι] {𝕜 : Type*} [Mul 𝕜] [AddCommMonoid 𝕜]
    (X Y : Matrix ι ι 𝕜) : einsteinMul X Y = X * Y := by rfl

/-- Entrywise contraction formula for the Einstein product `𝒳 ⋆_M 𝒴`. -/
@[simp]
lemma einsteinMul_apply {M : ℕ} {I : Fin M → ℕ} {𝕜 : Type*} [Mul 𝕜] [AddCommMonoid 𝕜]
    (X Y : SquareTensor M I 𝕜) (i k : MultiIndex M I) :
    einsteinMul X Y i k = ∑ j : MultiIndex M I, X i j * Y j k :=
  Matrix.mul_apply

/-- Entrywise Kronecker-delta product formula for the identity tensor `ℐ`. -/
lemma identityTensor_apply_eq_prod_ite {M : ℕ} {I : Fin M → ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (i j : MultiIndex M I) :
    (1 : SquareTensor M I 𝕜) i j = ∏ r : Fin M, if i r = j r then (1 : 𝕜) else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · simp only [Matrix.one_apply, hij, ↓reduceIte]
    have hex : ∃ r : Fin M, i r ≠ j r := by
      by_contra hall; push Not at hall; exact hij (funext hall)
    obtain ⟨r₀, hr₀⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)

/-- A square tensor `𝒰` is unitary (`\label{def: unitary tensor}`) if
`𝒰^H ⋆_M 𝒰 = 𝒰 ⋆_M 𝒰^H = ℐ`. -/
def IsUnitaryTensor {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (U : Matrix ι ι 𝕜) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

/-- Definitional characterization of `IsUnitaryTensor`. -/
@[simp]
lemma isUnitaryTensor_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] (U : Matrix ι ι 𝕜) :
    IsUnitaryTensor U ↔ Uᴴ * U = 1 ∧ U * Uᴴ = 1 := Iff.rfl

/-- `𝒴` is a two-sided tensor inverse of `𝒳` (`\label{def: inverse of a tensor}`) if
`𝒳 ⋆_M 𝒴 = 𝒴 ⋆_M 𝒳 = ℐ`. -/
def IsInverseTensor {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [CommRing 𝕜]
    (X Y : Matrix ι ι 𝕜) : Prop :=
  X * Y = 1 ∧ Y * X = 1

/-- Definitional characterization of `IsInverseTensor`. -/
@[simp]
lemma isInverseTensor_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [CommRing 𝕜]
    (X Y : Matrix ι ι 𝕜) :
    IsInverseTensor X Y ↔ X * Y = 1 ∧ Y * X = 1 := Iff.rfl

/-- Frobenius inner product `⟨𝒳, 𝒴⟩ = Tr(𝒳^H ⋆_M 𝒴)` of two square tensors. -/
def tensorInner {ι : Type*} [Fintype ι] {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (X Y : Matrix ι ι 𝕜) : 𝕜 :=
  (Xᴴ * Y).trace

/-- Definitional unfolding of `tensorInner`. -/
lemma tensorInner_def {ι : Type*} [Fintype ι] {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (X Y : Matrix ι ι 𝕜) : tensorInner X Y = (Xᴴ * Y).trace := by rfl

/-- Frobenius norm `‖𝒳‖_F = √(Re ⟨𝒳, 𝒳⟩)` of a square tensor over an `RCLike` scalar field. -/
def tensorFrobNorm {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    (X : Matrix ι ι 𝕜) : ℝ :=
  Real.sqrt (RCLike.re (tensorInner X X))

/-- Definitional unfolding of `tensorFrobNorm`. -/
lemma tensorFrobNorm_def {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    (X : Matrix ι ι 𝕜) : tensorFrobNorm X = Real.sqrt (RCLike.re (tensorInner X X)) := by rfl

/-- Nonnegativity of `tensorInner X X`. -/
lemma re_tensorInner_self_nonneg {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    (X : Matrix ι ι 𝕜) : 0 ≤ RCLike.re (tensorInner X X) := by
  simp only [tensorInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact sq_nonneg _

/-- Squared Frobenius norm equals `Re Tr(𝒳^H ⋆_M 𝒳)`. -/
lemma tensorFrobNorm_sq {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    (X : Matrix ι ι 𝕜) : tensorFrobNorm X ^ 2 = RCLike.re (tensorInner X X) :=
  Real.sq_sqrt (re_tensorInner_self_nonneg X)

/-! ### 3. Ordered Eigenvalues `λ_k` and Tensor Functional Calculus -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜]

private lemma eigenvalues₀_neg_eq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (j : Fin (Fintype.card ι)) : hA.neg.eigenvalues₀ j = -hA.eigenvalues₀ j.rev := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  set μ : Fin (Fintype.card ι) → ℝ := fun r ↦ -hA.eigenvalues₀ r.rev
  have hw : ∀ r, (-A).toEuclideanLin (w r) = (μ r : 𝕜) • w r := fun r ↦ by
    simp only [w, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      map_neg, LinearMap.neg_apply, hT.apply_eigenvectorBasis finrank_euclideanSpace r.rev,
      μ, Matrix.IsHermitian.eigenvalues₀, neg_smul]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.neg) finrank_euclideanSpace w
    (fun _ _ hrs ↦ neg_le_neg (hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hrs))) hw
  simpa only [Matrix.IsHermitian.eigenvalues₀, μ] using congrFun heq j

/-- 1-indexed `k`-th largest eigenvalue `λ_k(𝒜)` of a Hermitian tensor `𝒜` (`1 ≤ k ≤ card ι`,
defaulting to `0` if `𝒜` is not Hermitian or `k` is out of range). -/
def kthEigenvalue (A : Matrix ι ι 𝕜) (k : ℕ) : ℝ :=
  if hA : A.IsHermitian then
    if hk : 1 ≤ k ∧ k ≤ Fintype.card ι then
      hA.eigenvalues₀ ⟨k - 1, by omega⟩
    else 0
  else 0

/-- Definitional evaluation of `kthEigenvalue` for a Hermitian tensor at a valid index
`1 ≤ k ≤ card ι`. -/
lemma kthEigenvalue_of_isHermitian {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card ι) :
    kthEigenvalue A k = hA.eigenvalues₀ ⟨k - 1, by omega⟩ := by
  simp only [kthEigenvalue, hA, ↓reduceDIte, hk1, hk2, and_self]

/-- For non-Hermitian `A`, `kthEigenvalue` defaults to `0`. -/
lemma kthEigenvalue_of_not_isHermitian {A : Matrix ι ι 𝕜} (hA : ¬A.IsHermitian) (k : ℕ) :
    kthEigenvalue A k = 0 := by
  simp only [kthEigenvalue, hA, ↓reduceDIte]

/-- For `k = 0` or `k > card ι`, `kthEigenvalue` defaults to `0`. -/
lemma kthEigenvalue_of_not_mem_Icc (A : Matrix ι ι 𝕜) {k : ℕ}
    (hk : ¬(1 ≤ k ∧ k ≤ Fintype.card ι)) :
    kthEigenvalue A k = 0 := by
  simp only [kthEigenvalue, hk, ↓reduceDIte, dite_eq_ite, ite_self]

/-- Antitonicity `λ_j(𝒜) ≤ λ_i(𝒜)` for `1 ≤ i ≤ j ≤ card ι`. -/
lemma IsHermitian.kthEigenvalue_antitone {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ Fintype.card ι) :
    kthEigenvalue A j ≤ kthEigenvalue A i := by
  rw [kthEigenvalue_of_isHermitian hA hi (hij.trans hj),
    kthEigenvalue_of_isHermitian hA (hi.trans hij) hj]
  exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))

/-- For a real Hermitian tensor on nonempty `ι`, `kthEigenvalue A 1 = A.lambdaMax`. -/
lemma kthEigenvalue_one_eq_lambdaMax [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    kthEigenvalue A 1 = A.lambdaMax := by
  rw [kthEigenvalue_of_isHermitian hA le_rfl Fintype.card_pos, hA.lambdaMax_eq_eigenvalues₀]

/-- For a real Hermitian tensor on nonempty `ι`, `kthEigenvalue A (card ι) = A.lambdaMin`. -/
lemma kthEigenvalue_card_eq_lambdaMin [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    kthEigenvalue A (Fintype.card ι) = A.lambdaMin := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  rw [kthEigenvalue_of_isHermitian hA hcard le_rfl, Matrix.lambdaMin_def,
    hA.neg.lambdaMax_eq_eigenvalues₀, eigenvalues₀_neg_eq hA]
  simp only [Fin.rev, neg_neg]

/-- Eigenvalue negation duality `λ_k(-𝒜) = -λ_{card ι - k + 1}(𝒜)` for `1 ≤ k ≤ card ι`. -/
lemma IsHermitian.kthEigenvalue_neg {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card ι) :
    kthEigenvalue (-A) k = -kthEigenvalue A (Fintype.card ι - k + 1) := by
  rw [kthEigenvalue_of_isHermitian hA.neg hk1 hk2,
    kthEigenvalue_of_isHermitian hA (by omega) (by omega), eigenvalues₀_neg_eq hA]
  simp only [Fin.rev, neg_inj]
  congr 1
  ext
  dsimp
  omega

/-- Tensor functional calculus `g(𝒳) = 𝒰 ⋆_M g(Λ) ⋆_M 𝒰^H` (`\label{sec:Tensor Functions}`). -/
def tensorFunc (g : ℝ → ℝ) (X : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  cfc g X

/-- Definitional unfolding of `tensorFunc`. -/
lemma tensorFunc_def (g : ℝ → ℝ) (X : Matrix ι ι 𝕜) : tensorFunc g X = cfc g X := by rfl

/-- Spectral order preservation (`\label{eq:tensor psd ordering}`): if `f(x) ≤ g(x)` on the
spectrum of Hermitian `X`, then `f(X) ≤ g(X)` in Loewner order. -/
theorem tensorFunc_le_tensorFunc {f g : ℝ → ℝ} {X : Matrix ι ι 𝕜} (hX : X.IsHermitian)
    (hfg : ∀ i : ι, f (hX.eigenvalues i) ≤ g (hX.eigenvalues i)) :
    tensorFunc f X ≤ tensorFunc g X := by
  have hfin := X.finite_real_spectrum
  refine cfc_mono (fun x hx ↦ ?_) (hfin.continuousOn f) (hfin.continuousOn g)
  rw [hX.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hfg i

/-- Tensor exponential `e^𝒳 = ∑_{k=0}^∞ 𝒳^k / k!` (`\label{def: tensor exponential}`). -/
def tensorExp (X : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  NormedSpace.exp X

/-- Definitional unfolding of `tensorExp`. -/
lemma tensorExp_def (X : Matrix ι ι 𝕜) : tensorExp X = NormedSpace.exp X := by rfl

/-- Tensor logarithm `log(𝒳)` on positive-definite tensors (`\label{def: tensor exponential}`). -/
def tensorLog (X : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  cfc Real.log X

/-- Definitional unfolding of `tensorLog`. -/
lemma tensorLog_def (X : Matrix ι ι 𝕜) : tensorLog X = cfc Real.log X := by rfl

/-- The tensor exponential of any Hermitian tensor is positive definite. -/
theorem IsHermitian.posDef_tensorExp {X : Matrix ι ι 𝕜} (hX : X.IsHermitian) :
    (tensorExp X).PosDef :=
  hX.posDef_exp

/-- `log(e^𝒳) = 𝒳` for every Hermitian tensor `𝒳`. -/
@[simp]
theorem IsHermitian.tensorLog_tensorExp {X : Matrix ι ι 𝕜} (hX : X.IsHermitian) :
    tensorLog (tensorExp X) = X :=
  hX.cfc_log_exp

/-- `e^{log 𝒫} = 𝒫` for every positive-definite tensor `𝒫`. -/
@[simp]
theorem PosDef.tensorExp_tensorLog {P : Matrix ι ι 𝕜} (hP : P.PosDef) :
    tensorExp (tensorLog P) = P :=
  hP.exp_cfc_log

/-- Convexity of `𝒳 ↦ Re Tr(e^𝒳)` on Hermitian tensors. -/
theorem convexOn_re_tensorTrace_tensorExp :
    ConvexOn ℝ {H : Matrix ι ι 𝕜 | H.IsHermitian} (fun H ↦ RCLike.re (tensorExp H).trace) :=
  Matrix.convexOn_re_trace_exp

/-- Loewner monotonicity of `Re Tr(e^𝒳)` (`\label{eq:trace exp monotone}`). -/
theorem re_tensorTrace_tensorExp_mono {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hab : A ≤ B) :
    RCLike.re (tensorExp A).trace ≤ RCLike.re (tensorExp B).trace :=
  Matrix.re_trace_exp_le_of_le hA hab

/-- Operator monotonicity of the tensor logarithm (`\label{eq:log monotone}`). -/
theorem tensorLog_mono {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hab : A ≤ B) :
    tensorLog A ≤ tensorLog B :=
  Matrix.cfc_log_le_cfc_log_of_le hA hab

private lemma re_quad_cfc_eq_sum {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) (v : ι → 𝕜) :
    RCLike.re (star v ⬝ᵥ cfc f A *ᵥ v) =
      ∑ i, f (hA.eigenvalues i) * ‖((hA.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ *ᵥ v) i‖ ^ 2 := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose]
  have hvec : star v ᵥ* (hA.eigenvectorUnitary : Matrix ι ι 𝕜) =
      star ((hA.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ *ᵥ v) := by
    ext p
    simp only [vecMul, dotProduct, Pi.star_apply, mulVec, conjTranspose_apply, star_sum, star_mul,
      star_star]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvec]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    dsimp only [Function.comp_apply]
    rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
      RCLike.ofReal_re]

private lemma cfc_inv_add_eq {A : Matrix ι ι 𝕜} (hA : A.PosDef) {s : ℝ} (hs : 0 ≤ s) :
    cfc (fun x : ℝ ↦ (s + x)⁻¹) A = (s • (1 : Matrix ι ι 𝕜) + A)⁻¹ := by
  have hfin := A.finite_real_spectrum
  rw [show s • (1 : Matrix ι ι 𝕜) + A = cfc (fun x : ℝ ↦ s + x) A by
    rw [cfc_add A (fun _ : ℝ ↦ s) (fun x : ℝ ↦ x) (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_const s A hA.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
      cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]]
  symm
  apply Matrix.inv_eq_right_inv
  rw [← cfc_mul _ _ A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_congr (g := fun _ : ℝ ↦ (1 : ℝ)) fun x hx ↦ ?_, cfc_const (1 : ℝ) A, map_one]
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact mul_inv_cancel₀ (ne_of_gt (add_pos_of_nonneg_of_pos hs (hA.eigenvalues_pos i)))

private lemma continuousOn_relEntTerm {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M) :
    ContinuousOn (fun s : ℝ ↦ a ^ 2 / (s * a + b) - a / (s + 1)) (Set.uIcc 0 M) := by
  rw [Set.uIcc_of_le hM]
  exact (continuousOn_const.div (by fun_prop) fun s hs ↦
    ne_of_gt (by have := hs.1; positivity)).sub
    (continuousOn_const.div (by fun_prop) fun s hs ↦ ne_of_gt (by linarith [hs.1]))

private lemma scalar_relEnt_integral {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M) :
    ∫ s in (0 : ℝ)..M, (a ^ 2 / (s * a + b) - a / (s + 1)) =
      a * Real.log ((M * a + b) / (M + 1)) - a * Real.log b := by
  let F : ℝ → ℝ := (fun s ↦ a * Real.log (s * a + b)) - (fun s ↦ a * Real.log (s + 1))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) M,
      HasDerivAt F (a ^ 2 / (s * a + b) - a / (s + 1)) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hM] at hs
    have := hs.1
    have hd1 : HasDerivAt (fun x : ℝ ↦ x * a + b) a s := by
      simpa only [one_mul] using ((hasDerivAt_id' s).mul_const a).add_const b
    convert ((hd1.log (ne_of_gt (by positivity))).const_mul a).sub
      ((((hasDerivAt_id' s).add_const (1 : ℝ)).log (ne_of_gt (by linarith))).const_mul a) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuousOn_relEntTerm ha hb hM).intervalIntegrable]
  simp only [F, Pi.sub_apply, zero_mul, zero_add, Real.log_one, mul_zero, sub_zero]
  rw [Real.log_div (ne_of_gt (by positivity)) (ne_of_gt (by linarith))]
  ring

private lemma tendsto_scalar_relEnt_integral {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Filter.Tendsto (fun M : ℝ ↦ a * Real.log ((M * a + b) / (M + 1)) - a * Real.log b)
      Filter.atTop (nhds (a * Real.log a - a * Real.log b)) := by
  have hrat : Filter.Tendsto (fun M : ℝ ↦ (M * a + b) / (M + 1)) Filter.atTop (nhds a) := by
    have h1 : Filter.Tendsto (fun M : ℝ ↦ (a + b * M⁻¹) / (1 + M⁻¹)) Filter.atTop
        (nhds ((a + b * 0) / (1 + 0))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).div
        (tendsto_const_nhds.add tendsto_inv_atTop_zero) (by norm_num)
    simp only [mul_zero, add_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
    have hM1 : M + 1 ≠ 0 := by linarith
    field_simp [hM.ne', hM1]
  exact (((Real.continuousAt_log ha.ne').tendsto.comp hrat).const_mul a).sub_const _

private lemma intervalIntegrable_sum_relEntTerm {κ : Type*} [Fintype κ] {a b w : κ → ℝ}
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) {f : ℝ → ℝ}
    (hf : ∀ s, 0 ≤ s → f s = ∑ k, (a k ^ 2 / (s * a k + b k) - a k / (s + 1)) * w k)
    {M : ℝ} (hM : 0 ≤ M) : IntervalIntegrable f volume 0 M :=
  (continuousOn_finsetSum Finset.univ fun k _ ↦
    (continuousOn_relEntTerm (ha k) (hb k) hM).mul continuousOn_const).intervalIntegrable.congr
    fun s hs ↦ by rw [Set.uIoc_of_le hM] at hs; exact (hf s hs.1.le).symm

private lemma tendsto_integral_sum_relEntTerm {κ : Type*} [Fintype κ] {a b w : κ → ℝ}
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) {f : ℝ → ℝ}
    (hf : ∀ s, 0 ≤ s → f s = ∑ k, (a k ^ 2 / (s * a k + b k) - a k / (s + 1)) * w k) :
    Filter.Tendsto (fun M : ℝ ↦ ∫ s in (0 : ℝ)..M, f s) Filter.atTop
      (nhds (∑ k, (a k * Real.log (a k) - a k * Real.log (b k)) * w k)) := by
  refine (tendsto_finsetSum Finset.univ fun k _ ↦
    (tendsto_scalar_relEnt_integral (ha k) (b k)).mul_const (w k)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with M hM
  have hint (k : κ) : IntervalIntegrable
      (fun s : ℝ ↦ (a k ^ 2 / (s * a k + b k) - a k / (s + 1)) * w k) volume 0 M :=
    ((continuousOn_relEntTerm (ha k) (hb k) hM).mul continuousOn_const).intervalIntegrable
  symm
  rw [intervalIntegral.integral_congr (g := fun s ↦ ∑ k,
        (a k ^ 2 / (s * a k + b k) - a k / (s + 1)) * w k)
      (fun s hs ↦ by rw [Set.uIcc_of_le hM] at hs; exact hf s hs.1),
    intervalIntegral.integral_finsetSum (s := Finset.univ) fun k _ ↦ hint k]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [intervalIntegral.integral_mul_const, scalar_relEnt_integral (ha k) (hb k) hM]

/-- Operator concavity of the tensor logarithm (`\label{eq:log concave}`). -/
theorem tensorLog_concave {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • tensorLog A + (1 - t) • tensorLog B ≤ tensorLog (t • A + (1 - t) • B) := by
  rw [tensorLog_def, tensorLog_def, tensorLog_def, Matrix.le_iff]
  set C : Matrix ι ι 𝕜 := t • A + (1 - t) • B
  have hC : C.PosDef :=
    TauCeti.convex_setOfPred_posDef hA hB ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
  have hH : (cfc Real.log C - (t • cfc Real.log A + (1 - t) • cfc Real.log B)).IsHermitian :=
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)).sub
      (((Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)).smul (star_trivial t)).add
        ((Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)).smul
          (star_trivial (1 - t))))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self v⟩
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, map_sub, map_add, RCLike.real_smul_eq_coe_mul, sub_nonneg]
  rw [← map_sub (algebraMap ℝ 𝕜), RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
  let g (P : Matrix ι ι 𝕜) (s : ℝ) : ℝ :=
    RCLike.re (star v ⬝ᵥ ((s • (1 : Matrix ι ι 𝕜) + P)⁻¹ - (s + 1)⁻¹ • (1 : Matrix ι ι 𝕜)) *ᵥ v)
  have hg_eq {P : Matrix ι ι 𝕜} (hP : P.PosDef) (s : ℝ) (hs : 0 ≤ s) :
      g P s = ∑ i, ((1 : ℝ) ^ 2 / (s * 1 + hP.isHermitian.eigenvalues i) - 1 / (s + 1)) *
        ‖((hP.isHermitian.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ *ᵥ v) i‖ ^ 2 := by
    simp only [g]
    have hconst : (s + 1)⁻¹ • (1 : Matrix ι ι 𝕜) = cfc (fun _ : ℝ ↦ (s + 1)⁻¹) P := by
      rw [cfc_const (s + 1)⁻¹ P hP.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
    rw [show (s • (1 : Matrix ι ι 𝕜) + P)⁻¹ - (s + 1)⁻¹ • (1 : Matrix ι ι 𝕜) =
        cfc (fun x : ℝ ↦ (1 : ℝ) ^ 2 / (s * 1 + x) - 1 / (s + 1)) P by
      rw [← cfc_inv_add_eq hP hs, hconst, ← cfc_sub _ _ P (P.finite_real_spectrum.continuousOn _)
        (P.finite_real_spectrum.continuousOn _)]
      exact cfc_congr fun x _ ↦ by simp [one_div]]
    exact re_quad_cfc_eq_sum hP.isHermitian _ v
  have hg_lim {P : Matrix ι ι 𝕜} (hP : P.PosDef) :
      Filter.Tendsto (fun M : ℝ ↦ ∫ s in (0 : ℝ)..M, g P s) Filter.atTop
        (nhds (-RCLike.re (star v ⬝ᵥ cfc Real.log P *ᵥ v))) := by
    simpa only [Real.log_one, mul_zero, one_mul, zero_sub, neg_mul, Finset.sum_neg_distrib,
      ← re_quad_cfc_eq_sum hP.isHermitian] using tendsto_integral_sum_relEntTerm
        (a := fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) hP.eigenvalues_pos (hg_eq hP)
  have hlim_rhs :
      Filter.Tendsto (fun M : ℝ ↦ t * (∫ s in (0 : ℝ)..M, g A s) +
          (1 - t) * (∫ s in (0 : ℝ)..M, g B s)) Filter.atTop
        (nhds (t * (-RCLike.re (star v ⬝ᵥ cfc Real.log A *ᵥ v)) +
          (1 - t) * (-RCLike.re (star v ⬝ᵥ cfc Real.log B *ᵥ v)))) :=
    ((hg_lim hA).const_mul t).add ((hg_lim hB).const_mul (1 - t))
  have hneg_le : -RCLike.re (star v ⬝ᵥ cfc Real.log C *ᵥ v) ≤
      t * (-RCLike.re (star v ⬝ᵥ cfc Real.log A *ᵥ v)) +
        (1 - t) * (-RCLike.re (star v ⬝ᵥ cfc Real.log B *ᵥ v)) := by
    refine le_of_tendsto_of_tendsto (hg_lim hC) hlim_rhs ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with M hM
    have hiA := intervalIntegrable_sum_relEntTerm (a := fun _ : ι ↦ 1)
      (fun _ ↦ zero_lt_one) hA.eigenvalues_pos (hg_eq hA) hM
    have hiB := intervalIntegrable_sum_relEntTerm (a := fun _ : ι ↦ 1)
      (fun _ ↦ zero_lt_one) hB.eigenvalues_pos (hg_eq hB) hM
    have hiC := intervalIntegrable_sum_relEntTerm (a := fun _ : ι ↦ 1)
      (fun _ ↦ zero_lt_one) hC.eigenvalues_pos (hg_eq hC) hM
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hiA.const_mul t) (hiB.const_mul (1 - t))]
    refine intervalIntegral.integral_mono_on hM hiC
      ((hiA.const_mul t).add (hiB.const_mul (1 - t))) fun s hs ↦ ?_
    have hAs : (s • (1 : Matrix ι ι 𝕜) + A).PosDef := by
      simpa only [add_comm] using hA.add_posSemidef (PosDef.one.posSemidef.smul hs.1)
    have hBs : (s • (1 : Matrix ι ι 𝕜) + B).PosDef := by
      simpa only [add_comm] using hB.add_posSemidef (PosDef.one.posSemidef.smul hs.1)
    have hcomb : (1 - (1 - t)) • (s • (1 : Matrix ι ι 𝕜) + A) +
        (1 - t) • (s • (1 : Matrix ι ι 𝕜) + B) = s • (1 : Matrix ι ι 𝕜) + C := by
      simp only [sub_sub_cancel, smul_add, C]
      module
    have hinv := hAs.inv_one_sub_smul_add_smul_le hBs ⟨sub_nonneg.mpr ht1, by linarith⟩
    rw [hcomb, sub_sub_cancel] at hinv
    have hnn := (Matrix.le_iff.mp hinv).re_dotProduct_nonneg v
    simp only [g, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, map_sub, map_add, RCLike.real_smul_eq_coe_mul] at hnn ⊢
    rw [RCLike.re_ofReal_mul, ← map_sub (algebraMap ℝ 𝕜), RCLike.re_ofReal_mul] at hnn
    linarith
  linarith

end Spectral

end Papers.arxiv_2310_08700
