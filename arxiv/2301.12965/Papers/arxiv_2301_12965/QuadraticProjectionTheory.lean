module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhai, Hengchao Chen, Qiang Sun,
   "Quadratic Matrix Factorization with Applications to Manifold Learning", arXiv:2301.12965
   (v1), https://arxiv.org/abs/2301.12965. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12965.QuadraticProjection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Quadratic Projection Theory: Derivatives, Hessian Bounds, and Erratum

Formalization of the derivative and Hessian analysis in Section `\ref{sec:2.2}` of Zhai, Chen,
and Sun, *Quadratic Matrix Factorization with Applications to Manifold Learning*
(`arXiv:2301.12965v1`), proved under standard Lean axioms.

## Main declarations

* `gradSurrogateTau`, `gradSurrogateEta`, `gradSurrogateCLM`, `hessSurrogateCLM`,
  `hasFDerivAt_surrogateObj`, `hasFDerivAt_gradSurrogate`,
  `hasFDerivAt_projObj_zero_of_surrogateObj`: gradients and Fréchet derivatives of `g` and `∇g`
  matching `hessSurrogate`, plus stationary-point transfer to `h(τ) = g(τ, τ)`.
* `hessOffDiag_singularValue_le`, `erratum_equ35_counterexample`: sharp upper bound on
  `σ_1(H_{η, τ})` and concrete `D = 1, d = 1` counterexample refuting `\eqref{equ:35}` under
  `\eqref{equ:34b}`.
* `hessSurrogate_quadForm_ge`, `posDef_hessSurrogate`, `minSingularValue_hessSurrogate_ge`:
  positive definiteness and minimum singular value bound `σ_min(H_g(τ, η)) ≥ σ_d(A)^2 / 4`
  directly under `\eqref{equ:34b}`.

## Source correspondence

* `manuscript.tex` (`arXiv:2301.12965v1`), Section `\ref{sec:2.2}` (`\eqref{equ:21}`,
  `\eqref{equ:25}`–`\eqref{equ:38}`, and Theorem `\ref{thm:2}`).

## Formalization Notes

* In `manuscript.tex`, the proof of Theorem `\ref{thm:2}` claims `\eqref{equ:35}`
  (`σ_1(H_{η,τ}) ≤ σ_d(A)^2 / 4`) under `\eqref{equ:34b}` (`3 D α^2 b^2` rather than
  `4 D α^2 b^2`), omitting the factor `2` in `-2 B^*(-B(τ, η))`. `erratum_equ35_counterexample`
  refutes `\eqref{equ:35}`, while `hessSurrogate_quadForm_ge` establishes the Hessian lower bound
  directly via a regrouping of the full Hessian quadratic form.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12965

open Matrix
open scoped InnerProductSpace Topology

/-! ### 1. Local Euclidean, Matrix, and Singular-Value Helpers -/

private lemma abs_dotProduct_le_vecL2Norm_mul {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ vecL2Norm u * vecL2Norm v := by
  have h := abs_real_inner_le_norm
    (WithLp.toLp 2 u : EuclideanSpace ℝ ι) (WithLp.toLp 2 v : EuclideanSpace ℝ ι)
  simpa only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm v u,
    ← vecL2Norm_eq_euclidean_norm] using h

private lemma vecL2NormSq_sum_elim {d : ℕ} (u v : Fin d → ℝ) :
    vecL2NormSq (Sum.elim u v) = vecL2NormSq u + vecL2NormSq v := by
  simp [vecL2NormSq_def, Fintype.sum_sum_type]

private lemma pos_of_singularValue_pos {D d : ℕ} {A : Matrix (Fin D) (Fin d) ℝ}
    (hσ : 0 < singularValue A d) : 0 < d := by
  by_contra hd0
  obtain rfl : d = 0 := by omega
  rw [singularValue_def, (Matrix.toEuclideanLin A).singularValues_of_finrank_le (by simp)] at hσ
  exact lt_irrefl _ hσ

private lemma posDef_and_minSingularValue_ge_of_quadForm_ge {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ} (hMsymm : M.IsSymm) {c : ℝ} (hc : 0 < c)
    (hquad : ∀ u : ι → ℝ, c * vecL2NormSq u ≤ u ⬝ᵥ (M *ᵥ u)) :
    M.PosDef ∧ c ≤ minSingularValue M := by
  have hH : M.IsHermitian := by simpa only [isHermitian_iff_isSymm] using hMsymm
  have hpd : M.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ by
    have hpos : 0 < vecL2NormSq x := lt_of_le_of_ne (vecL2NormSq_nonneg x)
      (Ne.symm fun h ↦ hx ((vecL2NormSq_eq_zero_iff x).mp h))
    simpa only [star_trivial] using lt_of_lt_of_le (mul_pos hc hpos) (hquad x)
  refine ⟨hpd, ?_⟩
  rw [minSingularValue_def, min_self]
  let L := Matrix.toEuclideanLin M; let b := L.rightSingularBasis
  have hidx : Fintype.card ι - 1 < Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos one_pos
  let i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) := ⟨Fintype.card ι - 1, hidx⟩
  have hu1 : vecL2NormSq (b i).ofLp = 1 := by
    rw [vecL2NormSq_eq_euclidean_norm_sq]
    change ‖(b i : EuclideanSpace ℝ ι)‖ ^ 2 = 1; rw [b.norm_eq_one i, one_pow]
  have hinner : (b i).ofLp ⬝ᵥ (M *ᵥ (b i).ofLp) = ⟪b i, L (b i)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  have hcs : ⟪b i, L (b i)⟫_ℝ ≤ ‖L (b i)‖ := by
    simpa [b.norm_eq_one i] using (le_abs_self _).trans (abs_real_inner_le_norm (b i) (L (b i)))
  have hqu := hquad (b i).ofLp; rw [hu1, mul_one, hinner] at hqu
  simpa only [L, b, i, LinearMap.norm_apply_rightSingularBasis] using hqu.trans hcs

private lemma singularValue_one_le_of_abs_dotProduct_mulVec_le {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {M : Matrix ι κ ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (u : ι → ℝ) (v : κ → ℝ), |u ⬝ᵥ (M *ᵥ v)| ≤ K * vecL2Norm u * vecL2Norm v) :
    singularValue M 1 ≤ K := by
  refine singularValue_one_le_of_vecL2Norm_mulVec_le hK fun v ↦ ?_
  by_cases hv : vecL2Norm (M *ᵥ v) = 0
  · rw [hv]; exact mul_nonneg hK (vecL2Norm_nonneg v)
  · have hpos : 0 < vecL2Norm (M *ᵥ v) := lt_of_le_of_ne (vecL2Norm_nonneg _) (Ne.symm hv)
    have h1 := h (M *ᵥ v) v
    rw [← vecL2NormSq_eq_dotProduct, abs_of_nonneg (vecL2NormSq_nonneg _), ← sq_vecL2Norm, sq] at h1
    exact le_of_mul_le_mul_right (by linarith) hpos

private lemma vecL1Norm_mulVec_le_rowL2L1Norm {D d : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (v : Fin d → ℝ) : vecL1Norm (A *ᵥ v) ≤ A.rowL2L1Norm * vecL2Norm v := by
  rw [vecL1Norm_def, Matrix.rowL2L1Norm_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simpa only [mulVec, Matrix.rowL2Norm_def, vecL2Norm_def, vecL2NormSq_def] using
    abs_dotProduct_le_vecL2Norm_mul (A k) v

private lemma abs_tensorEval_le {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (u₁ u₂ : Fin d → ℝ) (k : Fin D) :
    |tensorEval B u₁ u₂ k| ≤ tensorSliceMaxSV B * vecL2Norm u₁ * vecL2Norm u₂ := by
  rw [tensorEval_apply]
  have h1 := abs_dotProduct_le_vecL2Norm_mul u₁ (B k *ᵥ u₂)
  have h2 := vecL2Norm_mulVec_le_singularValue_one (B k) u₂
  have hb := mul_le_mul_of_nonneg_right (singularValue_slice_le_tensorSliceMaxSV B k)
    (vecL2Norm_nonneg u₂)
  exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans hb) (vecL2Norm_nonneg u₁)).trans_eq
    (by ring))

private lemma vecL1Norm_tensorEval_le {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (tau eta : Fin d → ℝ) :
    vecL1Norm (tensorEval B tau eta) ≤
      (D : ℝ) * tensorSliceMaxSV B * vecL2Norm tau * vecL2Norm eta := by
  rw [vecL1Norm_def]
  refine (Finset.sum_le_sum fun k _ ↦ abs_tensorEval_le B tau eta k).trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul]; ring

private def mvCLM {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    (n → ℝ) →L[ℝ] (m → ℝ) := (Matrix.mulVecLin M).toContinuousLinearMap

private def dotCLM {n : Type*} [Fintype n] (w : n → ℝ) : (n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ w ⬝ᵥ v, map_add' := dotProduct_add w,
      map_smul' := fun r u ↦ dotProduct_smul r w u }

/-! ### 2. Gradients and Fréchet Derivatives of `surrogateObj` and `projObj` -/

/-- Partial gradient of `g(τ, η)` with respect to `τ`: `∇_τ g(τ, η) = Γ_η τ - ζ_η`. -/
def gradSurrogateTau {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) : Fin d → ℝ :=
  gammaMat A B eta *ᵥ tau - zetaVec x c A B eta

/-- Definitional expansion of `gradSurrogateTau`. -/
theorem gradSurrogateTau_def {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) :
    gradSurrogateTau x c A B tau eta = gammaMat A B eta *ᵥ tau - zetaVec x c A B eta := by rfl

@[simp]
theorem gradSurrogateTau_apply {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) (i : Fin d) :
    gradSurrogateTau x c A B tau eta i =
      (gammaMat A B eta *ᵥ tau) i - zetaVec x c A B eta i := by rfl

/-- Residual-sum representation of `gradSurrogateTau`. -/
theorem gradSurrogateTau_eq_sum {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) :
    gradSurrogateTau x c A B tau eta =
      -((A + tensorAction B eta)ᵀ *ᵥ (x - c - A *ᵥ tau - tensorEval B tau eta) +
        (tensorAction B eta)ᵀ *ᵥ (x - c - A *ᵥ eta - tensorEval B tau eta)) := by
  have h1 : x - c - A *ᵥ tau - tensorEval B tau eta =
      (x - c) - (A + tensorAction B eta) *ᵥ tau := by
    rw [Matrix.add_mulVec, tensorAction_mulVec]; ext k; simp; ring
  have h2 : x - c - A *ᵥ eta - tensorEval B tau eta =
      (x - c - A *ᵥ eta) - tensorAction B eta *ᵥ tau := by rw [tensorAction_mulVec]
  rw [gradSurrogateTau_def, gammaMat_def, zetaVec_def, h1, h2, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  ext i; simp_rw [Matrix.mulVec_sub]; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring

/-- Partial gradient of `g(τ, η)` with respect to `η`: `∇_η g(τ, η) = Γ_τ η - ζ_τ`. -/
def gradSurrogateEta {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) : Fin d → ℝ :=
  gradSurrogateTau x c A B eta tau

/-- Definitional expansion of `gradSurrogateEta`. -/
theorem gradSurrogateEta_def {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) :
    gradSurrogateEta x c A B tau eta = gradSurrogateTau x c A B eta tau := by rfl

@[simp]
theorem gradSurrogateEta_apply {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) (i : Fin d) :
    gradSurrogateEta x c A B tau eta i = gradSurrogateTau x c A B eta tau i := by rfl

/-- Continuous linear map representing the Fréchet derivative of `surrogateObj` at `(τ, η)`. -/
def gradSurrogateCLM {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) :
    (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dv ↦ gradSurrogateTau x c A B tau eta ⬝ᵥ dv.1 +
        gradSurrogateEta x c A B tau eta ⬝ᵥ dv.2
      map_add' := fun u v ↦ by simp [dotProduct_add]; ring
      map_smul' := fun r u ↦ by simp [dotProduct_smul]; ring }

/-- Definitional expansion of `gradSurrogateCLM`. -/
theorem gradSurrogateCLM_def {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) :
    gradSurrogateCLM x c A B tau eta =
      LinearMap.toContinuousLinearMap
        { toFun := fun dv ↦ gradSurrogateTau x c A B tau eta ⬝ᵥ dv.1 +
            gradSurrogateEta x c A B tau eta ⬝ᵥ dv.2
          map_add' := fun u v ↦ by simp [dotProduct_add]; ring
          map_smul' := fun r u ↦ by simp [dotProduct_smul]; ring } := by rfl

@[simp]
theorem gradSurrogateCLM_apply {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ)
    (dv : (Fin d → ℝ) × (Fin d → ℝ)) :
    gradSurrogateCLM x c A B tau eta dv =
      gradSurrogateTau x c A B tau eta ⬝ᵥ dv.1 +
        gradSurrogateEta x c A B tau eta ⬝ᵥ dv.2 := by rfl

/-- Continuous linear map corresponding to `hessSurrogate x c A B tau eta`. -/
def hessSurrogateCLM {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) :
    (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) × (Fin d → ℝ) :=
  ((Matrix.mulVecLin (gammaMat A B eta)).toContinuousLinearMap.coprod
      (Matrix.mulVecLin (hessOffDiag x c A B tau eta)).toContinuousLinearMap).prod
    ((Matrix.mulVecLin (hessOffDiag x c A B tau eta)ᵀ).toContinuousLinearMap.coprod
      (Matrix.mulVecLin (gammaMat A B tau)).toContinuousLinearMap)

/-- Definitional expansion of `hessSurrogateCLM`. -/
theorem hessSurrogateCLM_def {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) :
    hessSurrogateCLM x c A B tau eta =
      ((Matrix.mulVecLin (gammaMat A B eta)).toContinuousLinearMap.coprod
          (Matrix.mulVecLin (hessOffDiag x c A B tau eta)).toContinuousLinearMap).prod
        ((Matrix.mulVecLin (hessOffDiag x c A B tau eta)ᵀ).toContinuousLinearMap.coprod
          (Matrix.mulVecLin (gammaMat A B tau)).toContinuousLinearMap) := by rfl

@[simp]
theorem hessSurrogateCLM_apply {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ)
    (dv : (Fin d → ℝ) × (Fin d → ℝ)) :
    hessSurrogateCLM x c A B tau eta dv =
      (gammaMat A B eta *ᵥ dv.1 + hessOffDiag x c A B tau eta *ᵥ dv.2,
        (hessOffDiag x c A B tau eta)ᵀ *ᵥ dv.1 + gammaMat A B tau *ᵥ dv.2) := by
  simp only [hessSurrogateCLM_def, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coprod_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply]

private lemma hasFDerivAt_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : Type*} [Fintype n] {M : E → Matrix m n ℝ}
    {M' : m → n → (E →L[ℝ] ℝ)} {v : E → (n → ℝ)} {v' : E →L[ℝ] (n → ℝ)} {p : E}
    (hM : ∀ i j, HasFDerivAt (fun q ↦ M q i j) (M' i j) p) (hv : HasFDerivAt v v' p) :
    HasFDerivAt (fun q ↦ M q *ᵥ v q)
      (ContinuousLinearMap.pi fun i ↦
        ∑ j : n, (M p i j • (ContinuousLinearMap.proj j).comp v' + v p j • M' i j)) p := by
  refine hasFDerivAt_pi.mpr fun i ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hvj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).hasFDerivAt.comp p hv
  exact ((hM i j).mul hvj).congr_fderiv (ContinuousLinearMap.ext fun dv ↦ by simp [smul_eq_mul])

private lemma hasFDerivAt_tensorAction_entry {D d : ℕ}
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (p : (Fin d → ℝ) × (Fin d → ℝ)) (k : Fin D)
    (i : Fin d) :
    HasFDerivAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ tensorAction B q.2 k i)
      (∑ j : Fin d, B k i j •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
          (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)))) p := by
  rw [show (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ tensorAction B q.2 k i) =
      fun q ↦ ∑ j : Fin d, B k i j * q.2 j by ext q; simp [tensorAction_apply, mulVec, dotProduct]]
  exact HasFDerivAt.fun_sum fun j _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))).hasFDerivAt).const_smul (B k i j)

private lemma hasFDerivAt_res1 {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B) (tau eta : Fin d → ℝ) :
    HasFDerivAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        x - c - A *ᵥ q.1 - tensorEval B q.1 q.2)
      ((mvCLM (-(A + tensorAction B eta))).coprod (mvCLM (-tensorAction B tau))) (tau, eta) := by
  have hfst := (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).hasFDerivAt (x := (tau, eta))
  have h1 := (((mvCLM (-A)).comp
    (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ))).hasFDerivAt (x := (tau, eta))).const_add
    (x - c)
  have h2 := hasFDerivAt_mulVec (M := fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ tensorAction B q.2)
    (fun k i ↦ hasFDerivAt_tensorAction_entry B (tau, eta) k i) hfst
  rw [show (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ x - c - A *ᵥ q.1 - tensorEval B q.1 q.2) =
      fun q ↦ ((x - c) + mvCLM (-A) q.1) - tensorAction B q.2 *ᵥ q.1 by
    ext q k; rw [tensorAction_mulVec]; simp [mvCLM]; ring]
  refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun dv ↦ ?_)
  ext k
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    smul_eq_mul, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coprod_apply, mvCLM, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Pi.add_apply, Pi.sub_apply]
  rw [Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.add_mulVec, Pi.neg_apply,
    Pi.neg_apply, Pi.neg_apply, Pi.add_apply, Finset.sum_add_distrib]
  have h1eq : (∑ j : Fin d, (tensorAction B eta) k j * dv.1 j) =
      (tensorAction B eta *ᵥ dv.1) k := rfl
  have h2eq : (∑ j : Fin d, tau j * ∑ x : Fin d, B k j x * dv.2 x) =
      (tensorAction B tau *ᵥ dv.2) k := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    simp only [mulVec, dotProduct, tensorAction_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [((isSymTensor_iff B).mp hB k).apply j i]; ring
  rw [h1eq, h2eq]; ring

private lemma hasFDerivAt_res2 {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B) (tau eta : Fin d → ℝ) :
    HasFDerivAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        x - c - A *ᵥ q.2 - tensorEval B q.1 q.2)
      ((mvCLM (-tensorAction B eta)).coprod (mvCLM (-(A + tensorAction B tau)))) (tau, eta) := by
  let swap : (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) × (Fin d → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).prod
      (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ))
  have hcomp := (hasFDerivAt_res1 x c A hB eta tau).comp (tau, eta) swap.hasFDerivAt
  rw [show (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ x - c - A *ᵥ q.2 - tensorEval B q.1 q.2) =
      (fun q ↦ x - c - A *ᵥ q.1 - tensorEval B q.1 q.2) ∘ swap by
    ext q k; simp [swap, tensorEval_symm hB q.1 q.2]]
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun dv ↦ ?_)
  ext k; simp [swap, mvCLM, add_comm]

/-- Fréchet derivative of `(τ, η) ↦ g(τ, η)`. -/
theorem hasFDerivAt_surrogateObj {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B) (tau eta : Fin d → ℝ) :
    HasFDerivAt (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ surrogateObj x c A B p.1 p.2)
      (gradSurrogateCLM x c A B tau eta) (tau, eta) := by
  have hhalf : ∀ {r : (Fin d → ℝ) × (Fin d → ℝ) → Fin D → ℝ}
      {r' : (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] Fin D → ℝ},
      HasFDerivAt r r' (tau, eta) →
      HasFDerivAt (fun q ↦ (1 / 2 : ℝ) * vecL2NormSq (r q))
        ((dotCLM (r (tau, eta))).comp r') (tau, eta) := fun {r r'} hr ↦ by
    have hk : ∀ k : Fin D, HasFDerivAt (fun q ↦ (r q k) ^ 2) ((2 • r (tau, eta) k) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) k).comp r'))
        (tau, eta) := fun k ↦
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) k).hasFDerivAt.comp
        (tau, eta) hr).pow 2).congr_fderiv
        (ContinuousLinearMap.ext fun dv ↦ by simp [nsmul_eq_mul])
    have hsum := ((HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin D)))
      fun k _ ↦ hk k).const_mul (1 / 2 : ℝ))
    rw [show (fun q ↦ (1 / 2 : ℝ) * vecL2NormSq (r q)) =
        fun q ↦ (1 / 2 : ℝ) * ∑ k : Fin D, (r q k) ^ 2 by funext q; rw [vecL2NormSq_def]]
    refine hsum.congr_fderiv (ContinuousLinearMap.ext fun dv ↦ ?_)
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, dotCLM,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, dotProduct]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum := (hhalf (hasFDerivAt_res1 x c A hB tau eta)).add
    (hhalf (hasFDerivAt_res2 x c A hB tau eta))
  rw [show (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ surrogateObj x c A B p.1 p.2) =
      (fun p ↦ (1 / 2 : ℝ) * vecL2NormSq (x - c - A *ᵥ p.1 - tensorEval B p.1 p.2)) +
      (fun p ↦ (1 / 2 : ℝ) * vecL2NormSq (x - c - A *ᵥ p.2 - tensorEval B p.1 p.2)) by
    ext p; exact surrogateObj_def x c A B p.1 p.2]
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun dv ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    dotCLM, mvCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mulVecLin_apply, gradSurrogateCLM_apply]
  rw [gradSurrogateEta_def, gradSurrogateTau_eq_sum x c A B eta tau,
    gradSurrogateTau_eq_sum x c A B tau eta, tensorEval_symm hB eta tau]
  simp only [neg_dotProduct, add_dotProduct, dotProduct_neg, Matrix.transpose_add,
    Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_add, dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  ring

private lemma hasFDerivAt_gradSurrogateTau {D d : ℕ} (x c : Fin D → ℝ)
    (A : Matrix (Fin D) (Fin d) ℝ) {B : Fin D → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymTensor B) (tau eta : Fin d → ℝ) :
    HasFDerivAt (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ gradSurrogateTau x c A B p.1 p.2)
      ((mvCLM (gammaMat A B eta)).coprod (mvCLM (hessOffDiag x c A B tau eta))) (tau, eta) := by
  let M' : Fin d → Fin D → ((Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] ℝ) := fun i k ↦
    ∑ j : Fin d, B k i j •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)))
  have hM1 : ∀ i k, HasFDerivAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (A + tensorAction B q.2)ᵀ i k) (M' i k) (tau, eta) := fun i k ↦ by
    simpa only [Matrix.transpose_apply, Matrix.add_apply] using
      (hasFDerivAt_tensorAction_entry B (tau, eta) k i).const_add (A k i)
  have hM2 : ∀ i k, HasFDerivAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (tensorAction B q.2)ᵀ i k) (M' i k) (tau, eta) := fun i k ↦ by
    simpa only [Matrix.transpose_apply] using hasFDerivAt_tensorAction_entry B (tau, eta) k i
  have hm := ((hasFDerivAt_mulVec hM1 (hasFDerivAt_res1 x c A hB tau eta)).add
    (hasFDerivAt_mulVec hM2 (hasFDerivAt_res2 x c A hB tau eta))).neg
  rw [show (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ gradSurrogateTau x c A B p.1 p.2) =
      fun p ↦ -((A + tensorAction B p.2)ᵀ *ᵥ (x - c - A *ᵥ p.1 - tensorEval B p.1 p.2) +
        (tensorAction B p.2)ᵀ *ᵥ (x - c - A *ᵥ p.2 - tensorEval B p.1 p.2)) by
    funext p; exact gradSurrogateTau_eq_sum x c A B p.1 p.2]
  refine hm.congr_fderiv (ContinuousLinearMap.ext fun dv ↦ ?_)
  have hM' : ∀ i k, M' i k dv = (B k *ᵥ dv.2) i := fun i k ↦ by simp [M', mulVec, dotProduct]
  have hadj : ∀ v : Fin D → ℝ,
      (fun i ↦ ∑ k : Fin D, v k * (B k *ᵥ dv.2) i) = tensorAdjoint B v *ᵥ dv.2 := fun v ↦ by
    ext i; simp only [mulVec, dotProduct, tensorAdjoint_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let r1 := x - c - A *ᵥ tau - tensorEval B tau eta
  let r2 := x - c - A *ᵥ eta - tensorEval B tau eta
  have hr12 : r1 + r2 =
      (2 : ℝ) • (x - c - (1 / 2 : ℝ) • (A *ᵥ (tau + eta)) - tensorEval B tau eta) := by
    ext k; simp only [r1, r2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_add]; ring
  have hadj_sum : -(tensorAdjoint B r1 *ᵥ dv.2 + tensorAdjoint B r2 *ᵥ dv.2) =
      ((-2 : ℝ) • tensorAdjoint B
        (x - c - (1 / 2 : ℝ) • (A *ᵥ (tau + eta)) - tensorEval B tau eta)) *ᵥ dv.2 := by
    rw [← Matrix.add_mulVec, ← tensorAdjoint_add, hr12, tensorAdjoint_smul,
      Matrix.smul_mulVec, Matrix.smul_mulVec]
    ext j; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  ext i
  simp only [neg_apply, add_apply, ContinuousLinearMap.pi_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coprod_apply, mvCLM,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, hM', Pi.neg_apply,
    Pi.add_apply]
  have hsum1 : (∑ k : Fin D, ((A + tensorAction B eta)ᵀ i k *
      ((-(A + tensorAction B eta) *ᵥ dv.1) k + (-tensorAction B tau *ᵥ dv.2) k) +
      r1 k * (B k *ᵥ dv.2) i)) =
      ((A + tensorAction B eta)ᵀ *ᵥ
        (-(A + tensorAction B eta) *ᵥ dv.1 + -tensorAction B tau *ᵥ dv.2)) i +
        (tensorAdjoint B r1 *ᵥ dv.2) i := by rw [Finset.sum_add_distrib, ← hadj r1]; rfl
  have hsum2 : (∑ k : Fin D, ((tensorAction B eta)ᵀ i k *
      ((-tensorAction B eta *ᵥ dv.1) k + (-(A + tensorAction B tau) *ᵥ dv.2) k) +
      r2 k * (B k *ᵥ dv.2) i)) =
      ((tensorAction B eta)ᵀ *ᵥ
        (-tensorAction B eta *ᵥ dv.1 + -(A + tensorAction B tau) *ᵥ dv.2)) i +
        (tensorAdjoint B r2 *ᵥ dv.2) i := by rw [Finset.sum_add_distrib, ← hadj r2]; rfl
  rw [hsum1, hsum2]
  have hneg := congr_fun hadj_sum i
  simp only [gammaMat_def, hessOffDiag_def, Matrix.add_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_neg, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply,
    Pi.neg_apply] at hneg ⊢
  linarith [hneg]

/-- Fréchet derivative of `(τ, η) ↦ (∇_τ g(τ, η), ∇_η g(τ, η))` matching `hessSurrogate`. -/
theorem hasFDerivAt_gradSurrogate {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B) (tau eta : Fin d → ℝ) :
    HasFDerivAt (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (gradSurrogateTau x c A B p.1 p.2, gradSurrogateEta x c A B p.1 p.2))
      (hessSurrogateCLM x c A B tau eta) (tau, eta) := by
  let swap : (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) × (Fin d → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).prod
      (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ))
  have h1 := hasFDerivAt_gradSurrogateTau x c A hB tau eta
  have h2 := (hasFDerivAt_gradSurrogateTau x c A hB eta tau).comp (tau, eta) swap.hasFDerivAt
  rw [← show (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ gradSurrogateEta x c A B p.1 p.2) =
      (fun p ↦ gradSurrogateTau x c A B p.1 p.2) ∘ swap by
    ext p i; exact gradSurrogateEta_apply x c A B p.1 p.2 i] at h2
  refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun dv ↦ ?_)
  rw [hessSurrogateCLM_apply]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coprod_apply, mvCLM, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, swap, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    transpose_hessOffDiag x c A hB tau eta]
  ext i <;> simp [add_comm]

/-- Stationary-point transfer: if `∇g(τ*, τ*) = 0`, then `fderiv ℝ h τ* = 0`. -/
theorem hasFDerivAt_projObj_zero_of_surrogateObj {D d : ℕ} (x c : Fin D → ℝ)
    (A : Matrix (Fin D) (Fin d) ℝ) {B : Fin D → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymTensor B) {tauStar : Fin d → ℝ}
    (ht : gradSurrogateTau x c A B tauStar tauStar = 0)
    (he : gradSurrogateEta x c A B tauStar tauStar = 0) :
    HasFDerivAt (projObj x c A B) (0 : (Fin d → ℝ) →L[ℝ] ℝ) tauStar ∧
      fderiv ℝ (projObj x c A B) tauStar = 0 := by
  have hdiag : HasFDerivAt (fun t : Fin d → ℝ ↦ (t, t))
      ((ContinuousLinearMap.id ℝ (Fin d → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin d → ℝ)))
      tauStar := (hasFDerivAt_id tauStar).prodMk (hasFDerivAt_id tauStar)
  have hcomp := HasFDerivAt.comp
    (g := fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ surrogateObj x c A B p.1 p.2)
    (f := fun t : Fin d → ℝ ↦ (t, t)) tauStar
    (hasFDerivAt_surrogateObj x c A hB tauStar tauStar) hdiag
  have hproj : (fun t ↦ projObj x c A B t) =
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ surrogateObj x c A B p.1 p.2) ∘
        (fun t : Fin d → ℝ ↦ (t, t)) := by ext t; exact (surrogateObj_diag x c A B t).symm
  have hz : (gradSurrogateCLM x c A B tauStar tauStar).comp
      ((ContinuousLinearMap.id ℝ (Fin d → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin d → ℝ))) =
      0 := by ext u; simp [ht, he]
  rw [← hproj, hz] at hcomp
  exact ⟨hcomp, hcomp.fderiv⟩

/-! ### 3. Off-Diagonal Bound, Erratum `\eqref{equ:35}`, and Full Hessian SPD -/

private lemma abs_dotProduct_tensorEval_le {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (w : Fin D → ℝ) (u₁ u₂ : Fin d → ℝ) :
    |w ⬝ᵥ tensorEval B u₁ u₂| ≤
      vecL1Norm w * tensorSliceMaxSV B * vecL2Norm u₁ * vecL2Norm u₂ := by
  rw [dotProduct, vecL1Norm_def]
  have hle := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦
    mul_le_mul_of_nonneg_left (abs_tensorEval_le B u₁ u₂ k) (abs_nonneg (w k))
  have heq : ∑ k : Fin D, |w k * tensorEval B u₁ u₂ k| =
      ∑ k : Fin D, |w k| * |tensorEval B u₁ u₂ k| := Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((heq ▸ hle).trans_eq ?_)
  rw [← Finset.sum_mul]; ring

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (a : m → ℝ) (b : n → ℝ) :
    b ⬝ᵥ (Mᵀ *ᵥ a) = a ⬝ᵥ (M *ᵥ b) := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm, transpose_transpose]

private lemma abs_dotProduct_mulVec_tensorEval_le {D d : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) {alpha : ℝ}
    {w : Fin d → ℝ} (hw : vecL2Norm w ≤ alpha) (u₁ u₂ : Fin d → ℝ) :
    |(A *ᵥ u₁) ⬝ᵥ tensorEval B u₂ w| ≤
      (alpha * A.rowL2L1Norm * tensorSliceMaxSV B) * (vecL2Norm u₁ * vecL2Norm u₂) := by
  have h1 := abs_dotProduct_tensorEval_le B (A *ᵥ u₁) u₂ w
  have h2 := vecL1Norm_mulVec_le_rowL2L1Norm A u₁
  have hb := tensorSliceMaxSV_nonneg B; have hA := Matrix.rowL2L1Norm_nonneg A
  have hu₁ := vecL2Norm_nonneg u₁; have hu₂ := vecL2Norm_nonneg u₂
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hb) hu₂) hw
    (vecL2Norm_nonneg w) (by positivity)
  exact h1.trans (hmul.trans_eq (by ring))

private lemma vecL1Norm_rMid_le {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) {alpha : ℝ} {tau eta : Fin d → ℝ}
    (htau : vecL2Norm tau ≤ alpha) (heta : vecL2Norm eta ≤ alpha) :
    vecL1Norm (x - c - (1 / 2 : ℝ) • (A *ᵥ (tau + eta)) - tensorEval B tau eta) ≤
      vecL1Norm (x - c) + alpha * A.rowL2L1Norm +
        (D : ℝ) * alpha ^ 2 * tensorSliceMaxSV B := by
  have hsub : ∀ p q : Fin D → ℝ, vecL1Norm (p - q) ≤ vecL1Norm p + vecL1Norm q := fun p q ↦ by
    rw [sub_eq_add_neg]; exact (vecL1Norm_add_le p (-q)).trans_eq (by rw [vecL1Norm_neg])
  have h1 := hsub (x - c - (1 / 2 : ℝ) • (A *ᵥ (tau + eta))) (tensorEval B tau eta)
  have h2 := hsub (x - c) ((1 / 2 : ℝ) • (A *ᵥ (tau + eta)))
  have hA : vecL1Norm ((1 / 2 : ℝ) • (A *ᵥ (tau + eta))) ≤ alpha * A.rowL2L1Norm := by
    rw [vecL1Norm_smul, abs_of_nonneg (by norm_num), Matrix.mulVec_add]
    have hsum := (vecL1Norm_add_le (A *ᵥ tau) (A *ᵥ eta)).trans
      (add_le_add (vecL1Norm_mulVec_le_rowL2L1Norm A tau) (vecL1Norm_mulVec_le_rowL2L1Norm A eta))
    nlinarith [Matrix.rowL2L1Norm_nonneg A]
  have hB := vecL1Norm_tensorEval_le B tau eta
  have hn := mul_le_mul htau heta (vecL2Norm_nonneg eta) ((vecL2Norm_nonneg tau).trans htau)
  have hB2 := (mul_le_mul_of_nonneg_left hn
    (mul_nonneg (Nat.cast_nonneg D) (tensorSliceMaxSV_nonneg B))).trans_eq
    (by ring : ((D : ℝ) * tensorSliceMaxSV B) * (alpha * alpha) =
      (D : ℝ) * alpha ^ 2 * tensorSliceMaxSV B)
  linarith

private lemma hessOffDiag_dotProduct_eq {D d : ℕ} (x c : Fin D → ℝ)
    (A : Matrix (Fin D) (Fin d) ℝ) (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (tau eta u v : Fin d → ℝ) :
    u ⬝ᵥ (hessOffDiag x c A B tau eta *ᵥ v) =
      -2 * ((x - c - (1 / 2 : ℝ) • (A *ᵥ (tau + eta)) - tensorEval B tau eta) ⬝ᵥ
          tensorEval B u v) +
        (A *ᵥ v) ⬝ᵥ tensorEval B u eta + (A *ᵥ u) ⬝ᵥ tensorEval B v tau +
        2 * (tensorEval B u eta ⬝ᵥ tensorEval B v tau) := by
  rw [hessOffDiag_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_tensorAdjoint_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec,
    dotProduct_transpose_mulVec, Matrix.add_mulVec, Matrix.add_mulVec]
  simp_rw [tensorAction_mulVec]
  rw [add_dotProduct, dotProduct_add, dotProduct_comm (tensorEval B v tau) (A *ᵥ u),
    dotProduct_comm (tensorEval B v tau) (tensorEval B u eta), smul_eq_mul]
  ring

/-- Sharp upper bound on the top singular value of the off-diagonal Hessian block `H_{η, τ}`:
`σ_1(H_{η, τ}) ≤ (2‖x - c‖_1 + 4α‖A‖_{2,1}) b + 4 D α^2 b^2` for `τ, η ∈ S_α`. -/
theorem hessOffDiag_singularValue_le {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (_hB : IsSymTensor B)
    {alpha : ℝ} (halpha : 0 ≤ alpha) {tau eta : Fin d → ℝ}
    (htau : vecL2Norm tau ≤ alpha) (heta : vecL2Norm eta ≤ alpha) :
    singularValue (hessOffDiag x c A B tau eta) 1 ≤
      (2 * vecL1Norm (x - c) + 4 * alpha * A.rowL2L1Norm) * tensorSliceMaxSV B +
        4 * (D : ℝ) * alpha ^ 2 * tensorSliceMaxSV B ^ 2 := by
  let b := tensorSliceMaxSV B
  have hb := tensorSliceMaxSV_nonneg B; have hxc := vecL1Norm_nonneg (x - c)
  have hA := Matrix.rowL2L1Norm_nonneg A
  refine singularValue_one_le_of_abs_dotProduct_mulVec_le (by positivity) fun u v ↦ ?_
  rw [hessOffDiag_dotProduct_eq]
  let rMid := x - c - (1 / 2 : ℝ) • (A *ᵥ (tau + eta)) - tensorEval B tau eta
  have hr1 := abs_dotProduct_tensorEval_le B rMid u v
  have hr2 := abs_dotProduct_mulVec_tensorEval_le A B heta v u
  have hr3 := abs_dotProduct_mulVec_tensorEval_le A B htau u v
  have hu := vecL2Norm_nonneg u; have hv := vecL2Norm_nonneg v
  have hr4 : |tensorEval B u eta ⬝ᵥ tensorEval B v tau| ≤
      (D : ℝ) * alpha ^ 2 * tensorSliceMaxSV B ^ 2 * vecL2Norm u * vecL2Norm v := by
    have h1 := abs_dotProduct_tensorEval_le B (tensorEval B u eta) v tau
    have h2 := vecL1Norm_tensorEval_le B u eta
    have hpre : vecL1Norm (tensorEval B u eta) * b * vecL2Norm v ≤
        ((D : ℝ) * b * vecL2Norm u * alpha) * b * vecL2Norm v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (h2.trans (mul_le_mul_of_nonneg_left heta (by positivity))) hb) hv
    exact h1.trans ((mul_le_mul hpre htau (vecL2Norm_nonneg tau) (by positivity)).trans_eq
      (by ring))
  have hrMid := mul_le_mul_of_nonneg_right (vecL1Norm_rMid_le x c A B htau heta) hb
  have hm := mul_le_mul_of_nonneg_right hrMid (mul_nonneg hu hv)
  have ha1 := abs_add_le (-2 * (rMid ⬝ᵥ tensorEval B u v) + (A *ᵥ v) ⬝ᵥ tensorEval B u eta +
    (A *ᵥ u) ⬝ᵥ tensorEval B v tau) (2 * (tensorEval B u eta ⬝ᵥ tensorEval B v tau))
  have ha2 := abs_add_le (-2 * (rMid ⬝ᵥ tensorEval B u v) + (A *ᵥ v) ⬝ᵥ tensorEval B u eta)
    ((A *ᵥ u) ⬝ᵥ tensorEval B v tau)
  have ha3 := abs_add_le (-2 * (rMid ⬝ᵥ tensorEval B u v)) ((A *ᵥ v) ⬝ᵥ tensorEval B u eta)
  simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha1 ha3
  linarith

private lemma singularValue_one_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) :
    singularValue M 1 = |M 0 0| := by
  rw [singularValue_def, Nat.sub_self]
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have he : ‖e‖ = 1 := by
    rw [← vecL2Norm_eq_euclidean_norm, vecL2Norm_def, vecL2NormSq_def]; simp
  rw [(Matrix.toEuclideanLin M).singularValues_eq_single_of_finrank_eq_one
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) he, Finsupp.single_eq_same]
  have hnorm : ‖Matrix.toEuclideanLin M e‖ = vecL2Norm (M *ᵥ ![1]) := by
    rw [vecL2Norm_eq_euclidean_norm]; rfl
  rw [hnorm, vecL2Norm_def, vecL2NormSq_def]; simp [mulVec, dotProduct, Real.sqrt_sq_eq_abs]

/-- Counterexample refuting `\eqref{equ:35}` (`σ_1(H_{η, τ}) ≤ σ_d(A)^2 / 4`) under
`\eqref{equ:34b}` alone (`1755 ≤ 1764` holds, yet `σ_1(H_{η, τ}) = 1780 > 1764`). -/
theorem erratum_equ35_counterexample :
    ∃ (x c : Fin 1 → ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (alpha : ℝ) (tau eta : Fin 1 → ℝ),
      IsSymTensor B ∧ 0 < singularValue A 1 ∧ 0 < alpha ∧
      vecL2Norm tau ≤ alpha ∧ vecL2Norm eta ≤ alpha ∧
      (2 * vecL1Norm (x - c) + 4 * alpha * A.rowL2L1Norm) * tensorSliceMaxSV B +
        3 * (1 : ℝ) * alpha ^ 2 * tensorSliceMaxSV B ^ 2 ≤ singularValue A 1 ^ 2 / 4 ∧
      singularValue A 1 ^ 2 / 4 < singularValue (hessOffDiag x c A B tau eta) 1 := by
  refine ⟨0, 0, !![84], fun _ ↦ !![5], 1, ![1], ![1], ?_⟩
  have hsym : IsSymTensor (fun _ : Fin 1 ↦ !![(5 : ℝ)]) := by
    rw [isSymTensor_iff]; intro k; ext i j; fin_cases i; fin_cases j; rfl
  have hA : singularValue !![(84 : ℝ)] 1 = 84 := by rw [singularValue_one_fin1]; simp
  have hb : tensorSliceMaxSV (fun _ : Fin 1 ↦ !![(5 : ℝ)]) = 5 := by
    rw [tensorSliceMaxSV_def]
    simp only [Nat.zero_lt_one, ↓reduceDIte, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sup'_singleton, singularValue_one_fin1]; simp
  have hrow : !![(84 : ℝ)].rowL2L1Norm = 84 := by
    simp [Matrix.rowL2L1Norm_def, Matrix.rowL2Norm_def]
  have hn1 : vecL2Norm ![1] = 1 := by simp [vecL2Norm_def, vecL2NormSq_def]
  have hH : singularValue (hessOffDiag 0 0 !![(84 : ℝ)]
      (fun _ ↦ !![(5 : ℝ)]) ![1] ![1]) 1 = 1780 := by
    rw [singularValue_one_fin1, hessOffDiag_def]
    simp [tensorAdjoint_apply, tensorEval_apply, mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, tensorAction_apply]
    norm_num
  refine ⟨hsym, by linarith, by norm_num, by rw [hn1], by rw [hn1], ?_, ?_⟩
  · rw [hA, hb, hrow, sub_self, vecL1Norm_zero]; norm_num
  · rw [hA, hH]; norm_num

/-- Direct quadratic-form lower bound on the full surrogate Hessian `H_g(τ, η)` under
`\eqref{equ:34b}`, bypassing the erroneous intermediate claim `\eqref{equ:35}`:
`zᵀ H_g(τ, η) z ≥ (σ_d(A)^2 / 4) ‖z‖_2^2` for all `τ, η ∈ S_α` and `z : Fin d ⊕ Fin d → ℝ`. -/
theorem hessSurrogate_quadForm_ge {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B)
    (hσ : 0 < singularValue A d) {alpha : ℝ} (halpha : 0 ≤ alpha)
    {tau eta : Fin d → ℝ} (htau : vecL2Norm tau ≤ alpha) (heta : vecL2Norm eta ≤ alpha)
    (hb : (2 * vecL1Norm (x - c) + 4 * alpha * A.rowL2L1Norm) * tensorSliceMaxSV B +
        3 * (D : ℝ) * alpha ^ 2 * tensorSliceMaxSV B ^ 2 ≤ singularValue A d ^ 2 / 4)
    (z : Fin d ⊕ Fin d → ℝ) :
    (singularValue A d ^ 2 / 4) * vecL2NormSq z ≤
      z ⬝ᵥ (hessSurrogate x c A B tau eta *ᵥ z) := by
  let u : Fin d → ℝ := z ∘ Sum.inl; let v : Fin d → ℝ := z ∘ Sum.inr
  have hz_eq : z = Sum.elim u v := by ext i; rcases i with i | i <;> rfl
  have hnorm_z : vecL2NormSq z = vecL2NormSq u + vecL2NormSq v := by
    rw [hz_eq, vecL2NormSq_sum_elim]
  have hquad_split : z ⬝ᵥ (hessSurrogate x c A B tau eta *ᵥ z) =
      u ⬝ᵥ (gammaMat A B eta *ᵥ u) + v ⬝ᵥ (gammaMat A B tau *ᵥ v) +
        2 * (u ⬝ᵥ (hessOffDiag x c A B tau eta *ᵥ v)) := by
    let w := hessSurrogate x c A B tau eta *ᵥ Sum.elim u v
    have hdot : z ⬝ᵥ (hessSurrogate x c A B tau eta *ᵥ z) =
        u ⬝ᵥ (w ∘ Sum.inl) + v ⬝ᵥ (w ∘ Sum.inr) := by
      rw [hz_eq]; simp [dotProduct, Fintype.sum_sum_type, w]
    have hwl : w ∘ Sum.inl = gammaMat A B eta *ᵥ u + hessOffDiag x c A B tau eta *ᵥ v := by
      ext i; simp [w, hessSurrogate_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    have hwr : w ∘ Sum.inr = (hessOffDiag x c A B tau eta)ᵀ *ᵥ u + gammaMat A B tau *ᵥ v := by
      ext i; simp [w, hessSurrogate_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    have hsym : v ⬝ᵥ ((hessOffDiag x c A B tau eta)ᵀ *ᵥ u) =
        u ⬝ᵥ (hessOffDiag x c A B tau eta *ᵥ v) := by
      rw [transpose_hessOffDiag x c A hB tau eta, hessOffDiag_dotProduct_eq,
        hessOffDiag_dotProduct_eq, tensorEval_symm hB v u, tensorEval_symm hB tau eta,
        add_comm eta tau]
      simp only [dotProduct_comm]; ring
    rw [hdot, hwl, hwr, dotProduct_add, dotProduct_add, hsym]; ring
  have hgamma : ∀ (w y : Fin d → ℝ),
      w ⬝ᵥ (gammaMat A B y *ᵥ w) = vecL2NormSq (A *ᵥ w) +
        2 * ((A *ᵥ w) ⬝ᵥ tensorEval B w y) + 2 * vecL2NormSq (tensorEval B w y) := fun w y ↦ by
    rw [gammaMat_def, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_transpose_mulVec,
      Matrix.add_mulVec]
    simp_rw [tensorAction_mulVec]
    rw [← vecL2NormSq_eq_dotProduct, ← vecL2NormSq_eq_dotProduct, vecL2NormSq_eq_dotProduct,
      add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (tensorEval B w y) (A *ᵥ w)]
    simp_rw [← vecL2NormSq_eq_dotProduct]; ring
  let b₁ := tensorEval B u eta; let b₂ := tensorEval B v tau
  let rMid := x - c - (1 / 2 : ℝ) • (A *ᵥ (tau + eta)) - tensorEval B tau eta
  have h_id : z ⬝ᵥ (hessSurrogate x c A B tau eta *ᵥ z) =
      vecL2NormSq (A *ᵥ u) + vecL2NormSq (A *ᵥ v) + 2 * vecL2NormSq (b₁ + b₂) +
        2 * ((A *ᵥ u) ⬝ᵥ b₁ + (A *ᵥ v) ⬝ᵥ b₂ + (A *ᵥ v) ⬝ᵥ b₁ + (A *ᵥ u) ⬝ᵥ b₂) -
        4 * (rMid ⬝ᵥ tensorEval B u v) := by
    have hb12 : vecL2NormSq (b₁ + b₂) = vecL2NormSq b₁ + 2 * (b₁ ⬝ᵥ b₂) + vecL2NormSq b₂ := by
      simp only [vecL2NormSq_eq_dotProduct, add_dotProduct, dotProduct_add, dotProduct_comm b₂ b₁]
      ring
    rw [hquad_split, hgamma u eta, hgamma v tau, hessOffDiag_dotProduct_eq, hb12]; ring
  have hA_sq : ∀ w : Fin d → ℝ, singularValue A d ^ 2 * vecL2NormSq w ≤ vecL2NormSq (A *ᵥ w) :=
    fun w ↦ by
      have h1 := pow_le_pow_left₀ (mul_nonneg hσ.le (vecL2Norm_nonneg w))
        (singularValue_mul_vecL2Norm_le_mulVec A hσ w) 2
      rwa [mul_pow, sq_vecL2Norm, sq_vecL2Norm] at h1
  let b := tensorSliceMaxSV B
  have hbb := tensorSliceMaxSV_nonneg B; have hA := Matrix.rowL2L1Norm_nonneg A
  have hxc := vecL1Norm_nonneg (x - c)
  have hnn_z := add_nonneg (vecL2NormSq_nonneg u) (vecL2NormSq_nonneg v)
  have hcross1' := (neg_le_abs _).trans (abs_dotProduct_mulVec_tensorEval_le A B heta u u)
  have hcross2' := (neg_le_abs _).trans (abs_dotProduct_mulVec_tensorEval_le A B htau v v)
  have hcross3' := (neg_le_abs _).trans (abs_dotProduct_mulVec_tensorEval_le A B heta v u)
  have hcross4' := (neg_le_abs _).trans (abs_dotProduct_mulVec_tensorEval_le A B htau u v)
  rw [← sq, sq_vecL2Norm] at hcross1' hcross2'
  rw [mul_comm (vecL2Norm v) (vecL2Norm u)] at hcross3'
  have huv_sq : 2 * (vecL2Norm u * vecL2Norm v) ≤ vecL2NormSq u + vecL2NormSq v := by
    nlinarith [sq_nonneg (vecL2Norm u - vecL2Norm v), sq_vecL2Norm u, sq_vecL2Norm v]
  have hr_abs := (le_abs_self _).trans (abs_dotProduct_tensorEval_le B rMid u v)
  have hr_bd : 4 * (rMid ⬝ᵥ tensorEval B u v) ≤
      2 * (vecL1Norm (x - c) + alpha * A.rowL2L1Norm + (D : ℝ) * alpha ^ 2 * b) * b *
        (vecL2NormSq u + vecL2NormSq v) := by
    have h0 := mul_le_mul_of_nonneg_left huv_sq (mul_nonneg (vecL1Norm_nonneg rMid) hbb)
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (vecL1Norm_rMid_le x c A B htau heta) hbb) hnn_z
    linarith [hr_abs, h0, h1]
  have hA_bd : -((A *ᵥ u) ⬝ᵥ b₁ + (A *ᵥ v) ⬝ᵥ b₂ + (A *ᵥ v) ⬝ᵥ b₁ + (A *ᵥ u) ⬝ᵥ b₂) ≤
      2 * alpha * A.rowL2L1Norm * b * (vecL2NormSq u + vecL2NormSq v) := by
    linarith [hcross1', hcross2', hcross3', hcross4',
      mul_le_mul_of_nonneg_left huv_sq (mul_nonneg (mul_nonneg halpha hA) hbb)]
  dsimp only [b] at hb hr_bd hA_bd
  have herr_sum : (2 * vecL1Norm (x - c) + 6 * alpha * A.rowL2L1Norm) * tensorSliceMaxSV B +
      2 * (D : ℝ) * alpha ^ 2 * tensorSliceMaxSV B ^ 2 ≤ singularValue A d ^ 2 / 2 := by
    linarith [mul_nonneg hxc hbb, mul_nonneg (mul_nonneg halpha hA) hbb,
      show (0 : ℝ) ≤ (D : ℝ) * alpha ^ 2 * tensorSliceMaxSV B ^ 2 by positivity]
  have herr_mul := mul_le_mul_of_nonneg_right herr_sum hnn_z
  have h2b : 0 ≤ 2 * vecL2NormSq (b₁ + b₂) := mul_nonneg (by norm_num) (vecL2NormSq_nonneg _)
  rw [h_id, hnorm_z]
  linarith [hA_sq u, hA_sq v, h2b, hA_bd, hr_bd, herr_mul,
    mul_nonneg (sq_nonneg (singularValue A d)) hnn_z]

private lemma hessSurrogate_posDef_and_minSV {D d : ℕ} (x c : Fin D → ℝ)
    (A : Matrix (Fin D) (Fin d) ℝ) {B : Fin D → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymTensor B) (hσ : 0 < singularValue A d) {alpha : ℝ} (halpha : 0 ≤ alpha)
    {tau eta : Fin d → ℝ} (htau : vecL2Norm tau ≤ alpha) (heta : vecL2Norm eta ≤ alpha)
    (hb : (2 * vecL1Norm (x - c) + 4 * alpha * A.rowL2L1Norm) * tensorSliceMaxSV B +
        3 * (D : ℝ) * alpha ^ 2 * tensorSliceMaxSV B ^ 2 ≤ singularValue A d ^ 2 / 4) :
    (hessSurrogate x c A B tau eta).PosDef ∧
      singularValue A d ^ 2 / 4 ≤ minSingularValue (hessSurrogate x c A B tau eta) := by
  have : Nonempty (Fin d ⊕ Fin d) := ⟨Sum.inl ⟨0, pos_of_singularValue_pos hσ⟩⟩
  have hsym : (hessSurrogate x c A B tau eta).IsSymm :=
    isHermitian_iff_isSymm.mp (isHermitian_hessSurrogate x c A B tau eta)
  exact posDef_and_minSingularValue_ge_of_quadForm_ge hsym (by positivity)
    (hessSurrogate_quadForm_ge x c A hB hσ halpha htau heta hb)

/-- Positive definiteness of `hessSurrogate x c A B tau eta` on `S_α × S_α` under `\eqref{equ:34b}`.
-/
theorem posDef_hessSurrogate {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B)
    (hσ : 0 < singularValue A d) {alpha : ℝ} (halpha : 0 ≤ alpha)
    {tau eta : Fin d → ℝ} (htau : vecL2Norm tau ≤ alpha) (heta : vecL2Norm eta ≤ alpha)
    (hb : (2 * vecL1Norm (x - c) + 4 * alpha * A.rowL2L1Norm) * tensorSliceMaxSV B +
        3 * (D : ℝ) * alpha ^ 2 * tensorSliceMaxSV B ^ 2 ≤ singularValue A d ^ 2 / 4) :
    (hessSurrogate x c A B tau eta).PosDef :=
  (hessSurrogate_posDef_and_minSV x c A hB hσ halpha htau heta hb).1

/-- Minimum singular value lower bound `σ_min(H_g(τ, η)) ≥ σ_d(A)^2 / 4` on `S_α × S_α` under
`\eqref{equ:34b}`. -/
theorem minSingularValue_hessSurrogate_ge {D d : ℕ} (x c : Fin D → ℝ)
    (A : Matrix (Fin D) (Fin d) ℝ) {B : Fin D → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymTensor B) (hσ : 0 < singularValue A d) {alpha : ℝ} (halpha : 0 ≤ alpha)
    {tau eta : Fin d → ℝ} (htau : vecL2Norm tau ≤ alpha) (heta : vecL2Norm eta ≤ alpha)
    (hb : (2 * vecL1Norm (x - c) + 4 * alpha * A.rowL2L1Norm) * tensorSliceMaxSV B +
        3 * (D : ℝ) * alpha ^ 2 * tensorSliceMaxSV B ^ 2 ≤ singularValue A d ^ 2 / 4) :
    singularValue A d ^ 2 / 4 ≤ minSingularValue (hessSurrogate x c A B tau eta) :=
  (hessSurrogate_posDef_and_minSV x c A hB hσ halpha htau heta hb).2

end Papers.arxiv_2301_12965
