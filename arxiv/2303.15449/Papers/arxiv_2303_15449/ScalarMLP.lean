module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, Ekin Akyurek, Yuyang Wang,
   "Backpropagation through Back Substitution with a Backslash", arXiv:2303.15449 (v2),
   https://arxiv.org/abs/2303.15449. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15449.WeightedDAG
public import Papers.arxiv_2303_15449.DAGExamples
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Scalar Multilayer Perceptrons and Backpropagation via Back Substitution

Formalization of the scalar multilayer perceptron models (with and without biases) from Table 2
rows (i)–(ii) and Sections 5.1–5.2 of Edelman, Akyürek, and Wang, *Backpropagation through Back
Substitution with a Backslash* (`arXiv:2303.15449v2`), under standard Lean axioms:

1. **Scalar neural network without bias**: forward activations `scalarMlpAct`, local activation
   derivatives `scalarMlpDelta`, diagonal sensitivity matrix `scalarMlpM`, strictly
   lower-triangular transition matrix `scalarMlpL`, equivalence of back substitution, matrix
   inversion, and explicit suffix products (`scalarMlp_gradVec_eq`), coordinate partial
   derivatives (`hasDerivAt_scalarMlpLoss_coord`), Euclidean gradient
   (`hasGradientAt_scalarMlpLoss`), and the explicit 4-layer gradient (`scalarMlp4_gradient_eq`).
2. **Scalar neural network with bias (matrices of vectors)**: forward activations
   `scalarBiasMlpAct`, local derivatives `scalarBiasMlpDelta`, transition matrix
   `scalarBiasMlpL`, block matrix `scalarBiasMlpM` of `1 × 2` row vectors whose recursive
   transpose packages weight and bias gradients, coordinate partial derivatives
   (`hasDerivAt_scalarBiasMlpLoss_weight`, `hasDerivAt_scalarBiasMlpLoss_bias`), and the joint
   Euclidean gradient (`hasGradientAt_scalarBiasMlpLoss`).
3. **Counterexamples for source discrepancies**: concrete 4-layer differentiable scalar MLP
   counterexamples for the shifted subdiagonal weight index (`paperShiftedL4`,
   `erratum_shifted_index_scalarMlp_counterexample`,
   `erratum_shifted_index_scalarBiasMlp_counterexample`) and the lower-triangular annihilation
   identity (`lowerTriangular_inv_mulVec_single_last`) underlying the missing transpose on
   `(I - L)⁻ᵀ` (`erratum_missing_transpose_table2_counterexample`).
-/

public section

open Matrix Finset

namespace Papers.arxiv_2303_15449

/-! ### Internal Linear-Algebra and Calculus Helpers -/

section Helpers

private def linDot {ι : Type*} [Fintype ι] (c : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i

private theorem linDot_apply {ι : Type*} [Fintype ι] (c v : ι → ℝ) :
    linDot c v = ∑ i : ι, c i * v i := by simp [linDot]

private theorem linDot_zero {ι : Type*} [Fintype ι] : linDot (0 : ι → ℝ) = 0 := by
  ext v; simp [linDot_apply]

private theorem linDot_add {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    linDot (a + b) = linDot a + linDot b := by
  ext v; simp [linDot_apply, add_mul, Finset.sum_add_distrib]

private theorem linDot_smul {ι : Type*} [Fintype ι] (r : ℝ) (c : ι → ℝ) :
    linDot (r • c) = r • linDot c := by
  ext v; simp [linDot_apply, Finset.mul_sum, mul_assoc]

private theorem linDot_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    linDot (Pi.single i (1 : ℝ)) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i := by
  ext v; simp [linDot_apply, Pi.single_apply]

private theorem hasDerivAt_of_hasFDerivAt_linDot {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {c p : ι → ℝ} (hf : HasFDerivAt f (linDot c) p) (i : ι) :
    HasDerivAt (fun t : ℝ ↦ f (Function.update p i t)) (c i) (p i) := by
  let e : ℝ →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun j ↦
    if j = i then ContinuousLinearMap.id ℝ ℝ else 0
  have hupd : HasFDerivAt (fun t : ℝ ↦ Function.update p i t) e (p i) := by
    rw [hasFDerivAt_pi]
    intro j
    by_cases hji : j = i
    · subst hji
      have hfn : (fun t : ℝ ↦ Function.update p j t j) = id := by ext t; simp
      rw [hfn]; simpa [e] using hasFDerivAt_id (p j)
    · simpa [e, Function.update, hji] using hasFDerivAt_const (p j) (p i)
  have hf' : HasFDerivAt f (linDot c) (Function.update p i (p i)) := by
    rwa [Function.update_eq_self]
  have hval : ((linDot c).comp e) 1 = c i := by
    simp only [ContinuousLinearMap.comp_apply, linDot_apply, e, ContinuousLinearMap.pi_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  have hd := (hf'.comp (p i) hupd).hasDerivAt
  rw [hval] at hd
  exact hd

private theorem hasGradientAt_of_hasFDerivAt_linDot {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} {c p : ι → ℝ} (hf : HasFDerivAt f (linDot c) p) :
    HasGradientAt (fun v : EuclideanSpace ℝ ι ↦ f v.ofLp)
      (WithLp.toLp 2 c) (WithLp.toLp 2 p) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let ofLpCLM : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap
  have hfd := hf.comp (WithLp.toLp 2 p) ofLpCLM.hasFDerivAt
  have hdual : (linDot c).comp ofLpCLM =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 c) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, linDot_apply,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (c i) (v.ofLp i)
  rwa [hdual] at hfd

private def shiftedSpineVec {N : ℕ} (a : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ if hlt : i.val + 1 < N then a ⟨i.val + 1, hlt⟩ else 0

private theorem shiftedSpine_inv_col_zero {N : ℕ} (a : Fin N → ℝ) (i : Fin N) (h0 : 0 < N) :
    ((1 - mlpSpineMatrix (shiftedSpineVec a))⁻¹) i ⟨0, h0⟩ = if i = ⟨0, h0⟩ then 1 else 0 := by
  rw [one_sub_mlpSpineMatrix_inv, mlpSpinePathMatrix_apply]
  by_cases hi : i = ⟨0, h0⟩
  · subst hi
    have hempty : Finset.univ.filter (fun k : Fin N ↦ ⟨0, h0⟩ ≤ k ∧ k < ⟨0, h0⟩) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ not_lt_of_ge h.1 h.2
    simp [hempty]
  · have hnotle : ¬ (i ≤ ⟨0, h0⟩) := by
      change ¬ (i.val ≤ 0); have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); omega
    simp [hi, hnotle]

private theorem shiftedSpine_inv_col_succ {N : ℕ} (a : Fin N → ℝ) (i j : Fin N)
    (hlt : j.val + 1 < N) :
    ((1 - mlpSpineMatrix (shiftedSpineVec a))⁻¹) i ⟨j.val + 1, hlt⟩ =
      (if i = ⟨j.val + 1, hlt⟩ then 1 else 0) +
        ((1 - mlpSpineMatrix (shiftedSpineVec a))⁻¹) i j * a ⟨j.val + 1, hlt⟩ := by
  let U := mlpSpineMatrix (shiftedSpineVec a)
  have hdet : IsUnit (1 - U).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_of_isStrictlyUpperTriangular (isStrictlyUpperTriangular_mlpSpineMatrix _))
  have hentry := congrFun (congrFun (Matrix.nonsing_inv_mul (1 - U) hdet) i) ⟨j.val + 1, hlt⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  have hsub : ∑ k : Fin N, (1 - U)⁻¹ i k * (1 - U) k ⟨j.val + 1, hlt⟩ =
      (1 - U)⁻¹ i ⟨j.val + 1, hlt⟩ - ∑ k : Fin N, (1 - U)⁻¹ i k * U k ⟨j.val + 1, hlt⟩ := by
    simp only [Matrix.sub_apply, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcol : ∑ k : Fin N, (1 - U)⁻¹ i k * U k ⟨j.val + 1, hlt⟩ =
      (1 - U)⁻¹ i j * a ⟨j.val + 1, hlt⟩ := by
    rw [Finset.sum_eq_single j]
    · simp [U, shiftedSpineVec, hlt]
    · intro k _ hne; have hval : k.val ≠ j.val := fun h ↦ hne (Fin.ext h); simp [U, hval]
    · exact fun hmem ↦ (hmem (Finset.mem_univ j)).elim
  rw [hsub, hcol] at hentry; linarith

private theorem shiftedSpine_inv_apply_eq_prod {N : ℕ} (a : Fin N → ℝ) (i j : Fin N) :
    ((1 - mlpSpineMatrix (shiftedSpineVec a))⁻¹) i j =
      if i ≤ j then ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ i < k ∧ k ≤ j), a k else 0 := by
  rw [one_sub_mlpSpineMatrix_inv, mlpSpinePathMatrix_apply]
  split_ifs with hij
  · refine Finset.prod_bij
      (fun k hk ↦ ⟨k.val + 1, by
        have hlt : k.val < j.val := (Finset.mem_filter.mp hk).2.2
        have hj := j.isLt; omega⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def] at hk ⊢
        omega)
      (fun k₁ _ k₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun m hm ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def] at hm
        refine ⟨⟨m.val - 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]; omega)
      (fun k hk ↦ by
        have hlt : k.val < j.val := (Finset.mem_filter.mp hk).2.2
        have hbound : k.val + 1 < N := by have hj := j.isLt; omega
        simp [shiftedSpineVec, hbound])
  · rfl

private def affineRec {N : ℕ} (h : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ) :
    Fin (N + 1) → ℝ :=
  Fin.induction x₀ (fun i acc ↦ h i (w i * acc + b i))

private theorem hasFDerivAt_affineRec {N : ℕ}
    (h : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b δ : Fin N → ℝ)
    (hh : ∀ i : Fin N, HasDerivAt (h i) (δ i) (w i * affineRec h x₀ w b i.castSucc + b i)) :
    let P : Matrix (Fin N) (Fin N) ℝ :=
      (1 - mlpSpineMatrix (shiftedSpineVec fun i ↦ δ i * w i))⁻¹
    ∀ k : Fin (N + 1),
      HasFDerivAt
        (fun p : Fin N × Fin 2 → ℝ ↦
          affineRec h x₀ (fun i ↦ p (i, 0)) (fun i ↦ p (i, 1)) k)
        (linDot (Fin.cases (0 : Fin N × Fin 2 → ℝ)
          (fun j p ↦ (if p.2 = 0 then δ p.1 * affineRec h x₀ w b p.1.castSucc else δ p.1) *
            P p.1 j) k))
        (fun p ↦ if p.2 = 0 then w p.1 else b p.1) := by
  intro P
  let p₀ : Fin N × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then w p.1 else b p.1
  let G : Fin (N + 1) → Fin N × Fin 2 → ℝ := Fin.cases 0 fun j p ↦
    (if p.2 = 0 then δ p.1 * affineRec h x₀ w b p.1.castSucc else δ p.1) * P p.1 j
  have hw₀ : (fun i ↦ p₀ (i, 0)) = w := by ext i; simp [p₀]
  have hb₀ : (fun i ↦ p₀ (i, 1)) = b := by ext i; simp [p₀]
  refine Fin.induction ?_ ?_
  · simp only [affineRec, Fin.induction_zero, Fin.cases_zero, linDot_zero]
    exact hasFDerivAt_const x₀ p₀
  · intro j ih
    let projW : (Fin N × Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin 2 ↦ ℝ) (j, 0)
    let projB : (Fin N × Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin 2 ↦ ℝ) (j, 1)
    have haff := (projW.hasFDerivAt.mul ih).add projB.hasFDerivAt
    have hhj : HasDerivAt (h j) (δ j)
        (p₀ (j, 0) * affineRec h x₀ (fun i ↦ p₀ (i, 0)) (fun i ↦ p₀ (i, 1)) j.castSucc +
          p₀ (j, 1)) := by simpa [p₀, hw₀, hb₀] using hh j
    have hcomp := hhj.comp_hasFDerivAt p₀ haff
    have hfn :
        (h j ∘ ((⇑projW * fun p ↦
            affineRec h x₀ (fun i ↦ p (i, 0)) (fun i ↦ p (i, 1)) j.castSucc) + ⇑projB)) =
        fun p ↦ affineRec h x₀ (fun i ↦ p (i, 0)) (fun i ↦ p (i, 1)) j.succ := by
      ext p; simp [affineRec, projW, projB]
    rw [hfn] at hcomp
    have hclm : δ j • (p₀ (j, 0) • linDot (G j.castSucc) +
        affineRec h x₀ (fun i ↦ p₀ (i, 0)) (fun i ↦ p₀ (i, 1)) j.castSucc • projW + projB) =
        linDot (G j.succ) := by
      rw [show projW = linDot (Pi.single (j, (0 : Fin 2)) (1 : ℝ)) from (linDot_single _).symm,
        show projB = linDot (Pi.single (j, (1 : Fin 2)) (1 : ℝ)) from (linDot_single _).symm,
        ← linDot_smul, ← linDot_smul, ← linDot_add, ← linDot_add, ← linDot_smul]
      congr 1; ext ⟨i, c⟩
      simp only [G, Fin.cases_succ, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hw₀, hb₀,
        show p₀ (j, 0) = w j by simp [p₀]]
      cases hval : j.val with
      | zero =>
        have h0 : 0 < N := by omega
        have hj0 : j = ⟨0, h0⟩ := Fin.ext hval
        have hcast : j.castSucc = (0 : Fin (N + 1)) := Fin.ext hval
        have hcol0 := shiftedSpine_inv_col_zero (fun r ↦ δ r * w r) i h0
        rw [← hj0] at hcol0
        rw [hcast, Fin.cases_zero, Pi.zero_apply, mul_zero, zero_add,
          show P i j = if i = j then 1 else 0 from hcol0]
        fin_cases c <;> by_cases hij : i = j
        · subst hij; simp [hcast]
        · simp [hij]
        · subst hij; simp
        · simp [hij]
      | succ m =>
        let jPrev : Fin N := ⟨m, by omega⟩
        have hcast : j.castSucc = jPrev.succ := Fin.ext (by simp [jPrev, hval])
        have hlt : jPrev.val + 1 < N := by simp [jPrev]; omega
        have hjEq : (⟨jPrev.val + 1, hlt⟩ : Fin N) = j := Fin.ext (by simp [jPrev, hval])
        have hcol := shiftedSpine_inv_col_succ (fun r ↦ δ r * w r) i jPrev hlt
        rw [hjEq] at hcol
        rw [hcast, Fin.cases_succ,
          show P i j = (if i = j then 1 else 0) + P i jPrev * (δ j * w j) from hcol]
        fin_cases c <;> by_cases hij : i = j
        · subst hij; simp [hcast, -mul_eq_mul_left_iff]; ring
        · simp [hij]; ring
        · subst hij; simp [-mul_eq_mul_left_iff]; ring
        · simp [hij]; ring
    exact hclm ▸ hcomp

private def embedWCLM (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin N × Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun p ↦
    if p.2 = 0 then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p.1 else 0

private theorem linDot_comp_embedWCLM {N : ℕ} (c : Fin N × Fin 2 → ℝ) :
    (linDot c).comp (embedWCLM N) = linDot (fun i ↦ c (i, 0)) := by
  ext v; simp [linDot_apply, embedWCLM, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem hasFDerivAt_affineRecLoss {n : ℕ}
    (h : Fin (n + 1) → ℝ → ℝ) (x₀ : ℝ) (w b δ : Fin (n + 1) → ℝ) (loss : ℝ → ℝ) (gN : ℝ)
    (hloss : HasDerivAt loss gN (affineRec h x₀ w b (Fin.last (n + 1))))
    (hh : ∀ i : Fin (n + 1),
      HasDerivAt (h i) (δ i) (w i * affineRec h x₀ w b i.castSucc + b i)) :
    HasFDerivAt
      (fun p : Fin (n + 1) × Fin 2 → ℝ ↦
        loss (affineRec h x₀ (fun i ↦ p (i, 0)) (fun i ↦ p (i, 1)) (Fin.last (n + 1))))
      (linDot fun p ↦
        (if p.2 = 0 then δ p.1 * affineRec h x₀ w b p.1.castSucc else δ p.1) *
        (((1 - mlpSpineMatrix (shiftedSpineVec fun r ↦ δ r * w r))⁻¹ *ᵥ
          Pi.single (Fin.last n) gN) p.1))
      (fun p ↦ if p.2 = 0 then w p.1 else b p.1) := by
  have hrec := hasFDerivAt_affineRec h x₀ w b δ hh (Fin.last (n + 1))
  have hlast : Fin.last (n + 1) = (Fin.last n).succ := Fin.ext rfl
  rw [hlast, Fin.cases_succ, ← hlast] at hrec
  let p₀ : Fin (n + 1) × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then w p.1 else b p.1
  have hw₀ : (fun i ↦ p₀ (i, 0)) = w := by ext i; simp [p₀]
  have hb₀ : (fun i ↦ p₀ (i, 1)) = b := by ext i; simp [p₀]
  have hloss' : HasDerivAt loss gN
      (affineRec h x₀ (fun i ↦ p₀ (i, 0)) (fun i ↦ p₀ (i, 1)) (Fin.last (n + 1))) := by
    simpa [hw₀, hb₀] using hloss
  have hcomp := hloss'.comp_hasFDerivAt p₀ hrec
  rw [← linDot_smul] at hcomp
  have hvec : (gN • fun p : Fin (n + 1) × Fin 2 ↦
      (if p.2 = 0 then δ p.1 * affineRec h x₀ w b p.1.castSucc else δ p.1) *
      ((1 - mlpSpineMatrix (shiftedSpineVec fun r ↦ δ r * w r))⁻¹) p.1 (Fin.last n)) =
      fun p ↦ (if p.2 = 0 then δ p.1 * affineRec h x₀ w b p.1.castSucc else δ p.1) *
        (((1 - mlpSpineMatrix (shiftedSpineVec fun r ↦ δ r * w r))⁻¹ *ᵥ
          Pi.single (Fin.last n) gN) p.1) := by
    ext ⟨i, c⟩
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, Matrix.col_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring
  rwa [hvec] at hcomp

end Helpers

/-! ### 1. Scalar Neural Network Without Bias -/

section ScalarMLPNoBias

variable {N : ℕ}

/-- Forward activations `x₀, x₁, ..., x_N` of an `N`-layer scalar neural network without bias:
`x₀` is the input and `x_{i+1} = h_i (w_i * x_i)`. -/
def scalarMlpAct (h : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.induction x₀ (fun i acc ↦ h i (w i * acc))

/-- Definitional unfolding of `scalarMlpAct`. -/
theorem scalarMlpAct_def (h : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) :
    scalarMlpAct h x₀ w = Fin.induction x₀ (fun i acc ↦ h i (w i * acc)) := by rfl

/-- Initial activation `x₀` of a scalar neural network without bias. -/
@[simp] theorem scalarMlpAct_zero (h : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) :
    scalarMlpAct h x₀ w 0 = x₀ := by rfl

/-- Layer recursion `x_{i+1} = h_i (w_i * x_i)` for a scalar neural network without bias. -/
@[simp] theorem scalarMlpAct_succ (h : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) (i : Fin N) :
    scalarMlpAct h x₀ w i.succ = h i (w i * scalarMlpAct h x₀ w i.castSucc) := by
  simp [scalarMlpAct]

/-- Local activation derivative `δ_i = h'_i (w_i * x_i)` at layer `i`. -/
def scalarMlpDelta (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  h' i (w i * scalarMlpAct h x₀ w i.castSucc)

/-- Definitional unfolding of `scalarMlpDelta`. -/
theorem scalarMlpDelta_def (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) (i : Fin N) :
    scalarMlpDelta h h' x₀ w i = h' i (w i * scalarMlpAct h x₀ w i.castSucc) := by rfl

/-- Diagonal parameter-sensitivity matrix `M` with diagonal entries `δ_i * x_i`. -/
def scalarMlpM (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ scalarMlpDelta h h' x₀ w i * scalarMlpAct h x₀ w i.castSucc

/-- Definitional unfolding of `scalarMlpM`. -/
theorem scalarMlpM_def (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) :
    scalarMlpM h h' x₀ w =
      Matrix.diagonal fun i ↦ scalarMlpDelta h h' x₀ w i * scalarMlpAct h x₀ w i.castSucc := by
  rfl

/-- Entry formula for `scalarMlpM`. -/
@[simp] theorem scalarMlpM_apply (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) (i j : Fin N) :
    scalarMlpM h h' x₀ w i j =
      if i = j then scalarMlpDelta h h' x₀ w i * scalarMlpAct h x₀ w i.castSucc else 0 := by
  simp [scalarMlpM, Matrix.diagonal]

/-- The diagonal matrix `scalarMlpM` is symmetric. -/
theorem scalarMlpM_transpose (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) :
    (scalarMlpM h h' x₀ w)ᵀ = scalarMlpM h h' x₀ w := by simp [scalarMlpM]

/-- Strictly lower-triangular layer-transition matrix `L` of the bias-free scalar MLP, with
subdiagonal entry `(i, i - 1)` equal to `δ_i * w_i`. -/
def scalarMlpL (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (mlpSpineMatrix (shiftedSpineVec fun i ↦ scalarMlpDelta h h' x₀ w i * w i))ᵀ

/-- Definitional unfolding of `scalarMlpL`. -/
theorem scalarMlpL_def (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) :
    scalarMlpL h h' x₀ w =
      (mlpSpineMatrix fun i : Fin N ↦
        if hlt : i.val + 1 < N then
          scalarMlpDelta h h' x₀ w ⟨i.val + 1, hlt⟩ * w ⟨i.val + 1, hlt⟩
        else 0)ᵀ := by rfl

/-- Transpose of `scalarMlpL` as an upper-triangular MLP spine matrix. -/
theorem scalarMlpL_transpose (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) :
    (scalarMlpL h h' x₀ w)ᵀ =
      mlpSpineMatrix fun i : Fin N ↦
        if hlt : i.val + 1 < N then
          scalarMlpDelta h h' x₀ w ⟨i.val + 1, hlt⟩ * w ⟨i.val + 1, hlt⟩
        else 0 := by rfl

/-- Entry formula for `scalarMlpL`: entry `(i, j)` is `δ_i * w_i` when `j + 1 = i`, and `0`
otherwise. -/
@[simp] theorem scalarMlpL_apply (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) (i j : Fin N) :
    scalarMlpL h h' x₀ w i j =
      if j.val + 1 = i.val then scalarMlpDelta h h' x₀ w i * w i else 0 := by
  simp only [scalarMlpL, Matrix.transpose_apply, mlpSpineMatrix_apply, shiftedSpineVec]
  split_ifs with hji hlt
  · rw [show (⟨j.val + 1, hlt⟩ : Fin N) = i from Fin.ext hji]
  · exact absurd (hji ▸ i.isLt) hlt
  · rfl

/-- `scalarMlpLᵀ` is strictly upper triangular (so `scalarMlpL` is strictly lower triangular). -/
theorem isStrictlyUpperTriangular_scalarMlpL_transpose
    (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) :
    (scalarMlpL h h' x₀ w)ᵀ.IsStrictlyUpperTriangular := by
  rw [scalarMlpL_transpose]; exact isStrictlyUpperTriangular_mlpSpineMatrix _

/-- Equivalence of back substitution, matrix inversion, and explicit suffix products for the
bias-free scalar MLP gradient vector. -/
theorem scalarMlp_gradVec_eq {n : ℕ}
    (h h' : Fin (n + 1) → ℝ → ℝ) (x₀ : ℝ) (w : Fin (n + 1) → ℝ) (gN : ℝ) :
    (scalarMlpM h h' x₀ w)ᵀ *ᵥ
        backSubst (scalarMlpL h h' x₀ w)ᵀ (Pi.single (Fin.last n) gN) =
      (scalarMlpM h h' x₀ w)ᵀ *ᵥ
        (((1 - scalarMlpL h h' x₀ w)ᵀ)⁻¹ *ᵥ Pi.single (Fin.last n) gN) ∧
    ∀ i : Fin (n + 1),
      ((scalarMlpM h h' x₀ w)ᵀ *ᵥ
        (((1 - scalarMlpL h h' x₀ w)ᵀ)⁻¹ *ᵥ Pi.single (Fin.last n) gN)) i =
        scalarMlpDelta h h' x₀ w i * scalarMlpAct h x₀ w i.castSucc *
          (∏ j ∈ Finset.univ.filter (i < ·), scalarMlpDelta h h' x₀ w j * w j) * gN := by
  have hsub : 1 - (scalarMlpL h h' x₀ w)ᵀ = (1 - scalarMlpL h h' x₀ w)ᵀ := by simp
  refine ⟨by rw [backSubst_eq_inv_mulVec
      (isStrictlyUpperTriangular_scalarMlpL_transpose ..), hsub], fun i ↦ ?_⟩
  have hL : (scalarMlpL h h' x₀ w)ᵀ =
      mlpSpineMatrix (shiftedSpineVec fun j ↦ scalarMlpDelta h h' x₀ w j * w j) := rfl
  rw [← hsub, hL, scalarMlpM_transpose, scalarMlpM_def, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, shiftedSpine_inv_apply_eq_prod]
  have hfilter : Finset.univ.filter (fun k : Fin (n + 1) ↦ i < k ∧ k ≤ Fin.last n) =
      Finset.univ.filter (i < ·) := by ext k; simp [Fin.le_last]
  simp only [Fin.le_last i, ↓reduceIte, hfilter]; ring

private theorem hasFDerivAt_scalarMlpLoss {n : ℕ}
    (h h' : Fin (n + 1) → ℝ → ℝ) (x₀ : ℝ) (w : Fin (n + 1) → ℝ) (loss : ℝ → ℝ) (gN : ℝ)
    (hloss : HasDerivAt loss gN (scalarMlpAct h x₀ w (Fin.last (n + 1))))
    (hh : ∀ i : Fin (n + 1),
      HasDerivAt (h i) (scalarMlpDelta h h' x₀ w i) (w i * scalarMlpAct h x₀ w i.castSucc)) :
    HasFDerivAt
      (fun v : Fin (n + 1) → ℝ ↦ loss (scalarMlpAct h x₀ v (Fin.last (n + 1))))
      (linDot ((scalarMlpM h h' x₀ w)ᵀ *ᵥ
        (((1 - scalarMlpL h h' x₀ w)ᵀ)⁻¹ *ᵥ Pi.single (Fin.last n) gN))) w := by
  have haffEq : ∀ v : Fin (n + 1) → ℝ, affineRec h x₀ v 0 = scalarMlpAct h x₀ v := fun v ↦
    funext fun k ↦ Fin.induction rfl (fun _ _ ↦ by simp [affineRec, scalarMlpAct]) k
  have hrec := hasFDerivAt_affineRecLoss h x₀ w 0 (scalarMlpDelta h h' x₀ w) loss gN
    (by simpa [haffEq w] using hloss) (fun i ↦ by simpa [haffEq w] using hh i)
  have hp0 : (fun p : Fin (n + 1) × Fin 2 ↦
      if p.2 = 0 then w p.1 else (0 : Fin (n + 1) → ℝ) p.1) = embedWCLM (n + 1) w := by
    ext p; by_cases hp : p.2 = 0 <;> simp [embedWCLM, hp]
  rw [hp0] at hrec
  have hcomp := hrec.comp w (embedWCLM (n + 1)).hasFDerivAt
  rw [linDot_comp_embedWCLM] at hcomp
  have hfn : ((fun p : Fin (n + 1) × Fin 2 → ℝ ↦
      loss (affineRec h x₀ (fun i ↦ p (i, 0)) (fun i ↦ p (i, 1)) (Fin.last (n + 1)))) ∘
      embedWCLM (n + 1)) = fun v ↦ loss (scalarMlpAct h x₀ v (Fin.last (n + 1))) := by
    ext v
    have h1 : (fun i ↦ embedWCLM (n + 1) v (i, 0)) = v := by ext i; simp [embedWCLM]
    have h2 : (fun i ↦ embedWCLM (n + 1) v (i, 1)) = 0 := by ext i; simp [embedWCLM]
    rw [Function.comp_apply, h1, h2, haffEq v]
  have hvec : (fun i : Fin (n + 1) ↦
      (if (0 : Fin 2) = 0 then scalarMlpDelta h h' x₀ w i * affineRec h x₀ w 0 i.castSucc
        else scalarMlpDelta h h' x₀ w i) *
      (((1 - mlpSpineMatrix (shiftedSpineVec fun r ↦ scalarMlpDelta h h' x₀ w r * w r))⁻¹ *ᵥ
        Pi.single (Fin.last n) gN) i)) =
      (scalarMlpM h h' x₀ w)ᵀ *ᵥ
        (((1 - scalarMlpL h h' x₀ w)ᵀ)⁻¹ *ᵥ Pi.single (Fin.last n) gN) := by
    ext i
    rw [scalarMlpM_transpose, scalarMlpM_def, Matrix.mulVec_diagonal, haffEq w]
    simp [scalarMlpL]
  rwa [hfn, hvec] at hcomp

/-- Coordinate partial derivative of the bias-free scalar MLP loss with respect to weight `w i`,
computed via back substitution on `Lᵀ`. -/
theorem hasDerivAt_scalarMlpLoss_coord {n : ℕ}
    (h h' : Fin (n + 1) → ℝ → ℝ) (x₀ : ℝ) (w : Fin (n + 1) → ℝ) (loss : ℝ → ℝ) (gN : ℝ)
    (hloss : HasDerivAt loss gN (scalarMlpAct h x₀ w (Fin.last (n + 1))))
    (hh : ∀ i : Fin (n + 1),
      HasDerivAt (h i) (scalarMlpDelta h h' x₀ w i) (w i * scalarMlpAct h x₀ w i.castSucc))
    (i : Fin (n + 1)) :
    HasDerivAt
      (fun t ↦ loss (scalarMlpAct h x₀ (Function.update w i t) (Fin.last (n + 1))))
      (((scalarMlpM h h' x₀ w)ᵀ *ᵥ
        backSubst (scalarMlpL h h' x₀ w)ᵀ (Pi.single (Fin.last n) gN)) i) (w i) := by
  have hfd := hasFDerivAt_scalarMlpLoss h h' x₀ w loss gN hloss hh
  rw [← (scalarMlp_gradVec_eq h h' x₀ w gN).1] at hfd
  exact hasDerivAt_of_hasFDerivAt_linDot hfd i

/-- Euclidean gradient of the bias-free scalar MLP loss on `EuclideanSpace ℝ (Fin (n + 1))`,
equaling `Mᵀ *ᵥ ((1 - L)ᵀ)⁻¹ *ᵥ Pi.single (Fin.last n) gN`. -/
theorem hasGradientAt_scalarMlpLoss {n : ℕ}
    (h h' : Fin (n + 1) → ℝ → ℝ) (x₀ : ℝ) (w : Fin (n + 1) → ℝ) (loss : ℝ → ℝ) (gN : ℝ)
    (hloss : HasDerivAt loss gN (scalarMlpAct h x₀ w (Fin.last (n + 1))))
    (hh : ∀ i : Fin (n + 1),
      HasDerivAt (h i) (scalarMlpDelta h h' x₀ w i) (w i * scalarMlpAct h x₀ w i.castSucc)) :
    HasGradientAt
      (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦
        loss (scalarMlpAct h x₀ v.ofLp (Fin.last (n + 1))))
      (WithLp.toLp 2
        ((scalarMlpM h h' x₀ w)ᵀ *ᵥ
          (((1 - scalarMlpL h h' x₀ w)ᵀ)⁻¹ *ᵥ Pi.single (Fin.last n) gN)))
      (WithLp.toLp 2 w) :=
  hasGradientAt_of_hasFDerivAt_linDot (hasFDerivAt_scalarMlpLoss h h' x₀ w loss gN hloss hh)

/-- Explicit 4-layer specialization of the bias-free scalar MLP gradient vector. -/
theorem scalarMlp4_gradient_eq
    (h h' : Fin 4 → ℝ → ℝ) (x₀ : ℝ) (w : Fin 4 → ℝ) (loss : ℝ → ℝ) (g4 : ℝ)
    (hloss : HasDerivAt loss g4 (scalarMlpAct h x₀ w 4))
    (hh : ∀ i : Fin 4,
      HasDerivAt (h i) (scalarMlpDelta h h' x₀ w i) (w i * scalarMlpAct h x₀ w i.castSucc)) :
    let δ := scalarMlpDelta h h' x₀ w
    let x := scalarMlpAct h x₀ w
    gradient (fun v : EuclideanSpace ℝ (Fin 4) ↦ loss (scalarMlpAct h x₀ v.ofLp 4))
        (WithLp.toLp 2 w) =
      WithLp.toLp 2
        ![δ 0 * x 0 * (δ 1 * w 1) * (δ 2 * w 2) * (δ 3 * w 3) * g4,
          δ 1 * x 1 * (δ 2 * w 2) * (δ 3 * w 3) * g4,
          δ 2 * x 2 * (δ 3 * w 3) * g4,
          δ 3 * x 3 * g4] := by
  intro δ x
  have hgrad := (hasGradientAt_scalarMlpLoss h h' x₀ w loss g4 hloss hh).gradient
  rw [show (4 : Fin 5) = Fin.last 4 from rfl, hgrad]
  congr 1; ext i
  rw [(scalarMlp_gradVec_eq h h' x₀ w g4).2 i]
  fin_cases i <;>
    simp [δ, x, Finset.prod_filter, Fin.prod_univ_four, -mul_eq_mul_right_iff] <;> ring

end ScalarMLPNoBias

/-! ### 2. Scalar Neural Network With Bias (Matrices of Vectors) -/

section ScalarMLPWithBias

variable {N : ℕ}

/-- Forward activations `x₀, x₁, ..., x_N` of an `N`-layer scalar neural network with bias:
`x₀` is the input and `x_{i+1} = h_i (w_i * x_i + b_i)`. -/
def scalarBiasMlpAct (h : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.induction x₀ (fun i acc ↦ h i (w i * acc + b i))

/-- Definitional unfolding of `scalarBiasMlpAct`. -/
theorem scalarBiasMlpAct_def (h : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ) :
    scalarBiasMlpAct h x₀ w b = Fin.induction x₀ (fun i acc ↦ h i (w i * acc + b i)) := by rfl

/-- Initial activation `x₀` of a scalar neural network with bias. -/
@[simp] theorem scalarBiasMlpAct_zero (h : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ) :
    scalarBiasMlpAct h x₀ w b 0 = x₀ := by rfl

/-- Layer recursion `x_{i+1} = h_i (w_i * x_i + b_i)` for a scalar neural network with bias. -/
@[simp] theorem scalarBiasMlpAct_succ (h : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ) (i : Fin N) :
    scalarBiasMlpAct h x₀ w b i.succ =
      h i (w i * scalarBiasMlpAct h x₀ w b i.castSucc + b i) := by simp [scalarBiasMlpAct]

/-- With zero biases, `scalarBiasMlpAct` reduces to `scalarMlpAct`. -/
theorem scalarBiasMlpAct_zero_bias (h : Fin N → ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) :
    scalarBiasMlpAct h x₀ w 0 = scalarMlpAct h x₀ w :=
  funext fun k ↦ Fin.induction (by simp) (fun _ ih ↦ by simp [ih]) k

/-- Local activation derivative `δ_i = h'_i (w_i * x_i + b_i)` at layer `i`. -/
def scalarBiasMlpDelta (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ) (i : Fin N) : ℝ :=
  h' i (w i * scalarBiasMlpAct h x₀ w b i.castSucc + b i)

/-- Definitional unfolding of `scalarBiasMlpDelta`. -/
theorem scalarBiasMlpDelta_def (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ) (i : Fin N) :
    scalarBiasMlpDelta h h' x₀ w b i =
      h' i (w i * scalarBiasMlpAct h x₀ w b i.castSucc + b i) := by rfl

/-- Strictly lower-triangular layer-transition matrix `L` of the biased scalar MLP, with
subdiagonal entry `(i, i - 1)` equal to `δ_i * w_i`. -/
def scalarBiasMlpL (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (mlpSpineMatrix (shiftedSpineVec fun i ↦ scalarBiasMlpDelta h h' x₀ w b i * w i))ᵀ

/-- Definitional unfolding of `scalarBiasMlpL`. -/
theorem scalarBiasMlpL_def (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ) :
    scalarBiasMlpL h h' x₀ w b =
      (mlpSpineMatrix fun i : Fin N ↦
        if hlt : i.val + 1 < N then
          scalarBiasMlpDelta h h' x₀ w b ⟨i.val + 1, hlt⟩ * w ⟨i.val + 1, hlt⟩
        else 0)ᵀ := by rfl

/-- Transpose of `scalarBiasMlpL` as an upper-triangular MLP spine matrix. -/
theorem scalarBiasMlpL_transpose (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ) :
    (scalarBiasMlpL h h' x₀ w b)ᵀ =
      mlpSpineMatrix fun i : Fin N ↦
        if hlt : i.val + 1 < N then
          scalarBiasMlpDelta h h' x₀ w b ⟨i.val + 1, hlt⟩ * w ⟨i.val + 1, hlt⟩
        else 0 := by rfl

/-- Entry formula for `scalarBiasMlpL`. -/
@[simp] theorem scalarBiasMlpL_apply (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ)
    (i j : Fin N) :
    scalarBiasMlpL h h' x₀ w b i j =
      if j.val + 1 = i.val then scalarBiasMlpDelta h h' x₀ w b i * w i else 0 := by
  simp only [scalarBiasMlpL, Matrix.transpose_apply, mlpSpineMatrix_apply, shiftedSpineVec]
  split_ifs with hji hlt
  · rw [show (⟨j.val + 1, hlt⟩ : Fin N) = i from Fin.ext hji]
  · exact absurd (hji ▸ i.isLt) hlt
  · rfl

/-- `scalarBiasMlpLᵀ` is strictly upper triangular. -/
theorem isStrictlyUpperTriangular_scalarBiasMlpL_transpose
    (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ) :
    (scalarBiasMlpL h h' x₀ w b)ᵀ.IsStrictlyUpperTriangular := by
  rw [scalarBiasMlpL_transpose]; exact isStrictlyUpperTriangular_mlpSpineMatrix _

/-- Diagonal block matrix `M` of `1 × 2` row vectors `[δ_i * x_i, δ_i]`, represented as a
`Matrix (Fin N) (Fin N × Fin 2) ℝ` whose recursive transpose `Mᵀ` packages weight and bias
sensitivities at each neuron. -/
def scalarBiasMlpM (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ) :
    Matrix (Fin N) (Fin N × Fin 2) ℝ :=
  Matrix.of fun i p ↦ if i = p.1 then
    if p.2 = 0 then scalarBiasMlpDelta h h' x₀ w b i * scalarBiasMlpAct h x₀ w b i.castSucc
    else scalarBiasMlpDelta h h' x₀ w b i else 0

/-- Definitional unfolding of `scalarBiasMlpM`. -/
theorem scalarBiasMlpM_def (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ) :
    scalarBiasMlpM h h' x₀ w b = Matrix.of fun i p ↦ if i = p.1 then
      if p.2 = 0 then scalarBiasMlpDelta h h' x₀ w b i * scalarBiasMlpAct h x₀ w b i.castSucc
      else scalarBiasMlpDelta h h' x₀ w b i else 0 := by rfl

/-- Entry formula for `scalarBiasMlpM`. -/
@[simp] theorem scalarBiasMlpM_apply (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ)
    (i : Fin N) (p : Fin N × Fin 2) :
    scalarBiasMlpM h h' x₀ w b i p = if i = p.1 then
      if p.2 = 0 then scalarBiasMlpDelta h h' x₀ w b i * scalarBiasMlpAct h x₀ w b i.castSucc
      else scalarBiasMlpDelta h h' x₀ w b i else 0 := by rfl

/-- Action of the recursive transpose `(scalarBiasMlpM ...)ᵀ` on a vector `v : Fin N → ℝ`. -/
@[simp] theorem scalarBiasMlpM_transpose_mulVec (h h' : Fin N → ℝ → ℝ) (x₀ : ℝ) (w b : Fin N → ℝ)
    (v : Fin N → ℝ) (i : Fin N) (c : Fin 2) :
    ((scalarBiasMlpM h h' x₀ w b)ᵀ *ᵥ v) (i, c) =
      (if c = 0 then scalarBiasMlpDelta h h' x₀ w b i * scalarBiasMlpAct h x₀ w b i.castSucc
       else scalarBiasMlpDelta h h' x₀ w b i) * v i := by
  simp [Matrix.mulVec, dotProduct, scalarBiasMlpM_apply]

/-- Pack weight and bias vectors `(w, b)` into the joint parameter vector `p : Fin N × Fin 2 → ℝ`
with `p (i, 0) = w i` and `p (i, 1) = b i`. -/
def packWeightBias (w b : Fin N → ℝ) : Fin N × Fin 2 → ℝ :=
  fun p ↦ if p.2 = 0 then w p.1 else b p.1

/-- Definitional unfolding of `packWeightBias`. -/
theorem packWeightBias_def (w b : Fin N → ℝ) :
    packWeightBias w b = fun p ↦ if p.2 = 0 then w p.1 else b p.1 := by rfl

/-- Entry formula for `packWeightBias`. -/
@[simp] theorem packWeightBias_apply (w b : Fin N → ℝ) (p : Fin N × Fin 2) :
    packWeightBias w b p = if p.2 = 0 then w p.1 else b p.1 := by rfl

/-- Equivalence of back substitution, matrix inversion, and explicit suffix products for the
biased scalar MLP gradient vector. -/
theorem scalarBiasMlp_gradVec_eq {n : ℕ}
    (h h' : Fin (n + 1) → ℝ → ℝ) (x₀ : ℝ) (w b : Fin (n + 1) → ℝ) (gN : ℝ) :
    (scalarBiasMlpM h h' x₀ w b)ᵀ *ᵥ
        backSubst (scalarBiasMlpL h h' x₀ w b)ᵀ (Pi.single (Fin.last n) gN) =
      (scalarBiasMlpM h h' x₀ w b)ᵀ *ᵥ
        (((1 - scalarBiasMlpL h h' x₀ w b)ᵀ)⁻¹ *ᵥ Pi.single (Fin.last n) gN) ∧
    ∀ (i : Fin (n + 1)) (c : Fin 2),
      ((scalarBiasMlpM h h' x₀ w b)ᵀ *ᵥ
        (((1 - scalarBiasMlpL h h' x₀ w b)ᵀ)⁻¹ *ᵥ Pi.single (Fin.last n) gN)) (i, c) =
        (if c = 0 then scalarBiasMlpDelta h h' x₀ w b i * scalarBiasMlpAct h x₀ w b i.castSucc
         else scalarBiasMlpDelta h h' x₀ w b i) *
          (∏ j ∈ Finset.univ.filter (i < ·), scalarBiasMlpDelta h h' x₀ w b j * w j) * gN := by
  have hsub : 1 - (scalarBiasMlpL h h' x₀ w b)ᵀ = (1 - scalarBiasMlpL h h' x₀ w b)ᵀ := by simp
  refine ⟨by rw [backSubst_eq_inv_mulVec
    (isStrictlyUpperTriangular_scalarBiasMlpL_transpose ..), hsub], fun i c ↦ ?_⟩
  have hL : (scalarBiasMlpL h h' x₀ w b)ᵀ =
      mlpSpineMatrix (shiftedSpineVec fun j ↦ scalarBiasMlpDelta h h' x₀ w b j * w j) := rfl
  rw [scalarBiasMlpM_transpose_mulVec, ← hsub, hL]
  simp only [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, shiftedSpine_inv_apply_eq_prod]
  have hfilter : Finset.univ.filter (fun k : Fin (n + 1) ↦ i < k ∧ k ≤ Fin.last n) =
      Finset.univ.filter (i < ·) := by ext k; simp [Fin.le_last]
  simp only [Fin.le_last i, ↓reduceIte, hfilter]; ring

private theorem hasFDerivAt_scalarBiasMlpLoss {n : ℕ}
    (h h' : Fin (n + 1) → ℝ → ℝ) (x₀ : ℝ) (w b : Fin (n + 1) → ℝ) (loss : ℝ → ℝ) (gN : ℝ)
    (hloss : HasDerivAt loss gN (scalarBiasMlpAct h x₀ w b (Fin.last (n + 1))))
    (hh : ∀ i : Fin (n + 1),
      HasDerivAt (h i) (scalarBiasMlpDelta h h' x₀ w b i)
        (w i * scalarBiasMlpAct h x₀ w b i.castSucc + b i)) :
    HasFDerivAt
      (fun p : Fin (n + 1) × Fin 2 → ℝ ↦
        loss (scalarBiasMlpAct h x₀ (fun i ↦ p (i, 0)) (fun i ↦ p (i, 1)) (Fin.last (n + 1))))
      (linDot ((scalarBiasMlpM h h' x₀ w b)ᵀ *ᵥ
        (((1 - scalarBiasMlpL h h' x₀ w b)ᵀ)⁻¹ *ᵥ Pi.single (Fin.last n) gN)))
      (packWeightBias w b) := by
  have hcomp :=
    hasFDerivAt_affineRecLoss h x₀ w b (scalarBiasMlpDelta h h' x₀ w b) loss gN hloss hh
  have hvec : (fun p : Fin (n + 1) × Fin 2 ↦
      (if p.2 = 0 then
        scalarBiasMlpDelta h h' x₀ w b p.1 * affineRec h x₀ w b p.1.castSucc
       else scalarBiasMlpDelta h h' x₀ w b p.1) *
      (((1 - mlpSpineMatrix (shiftedSpineVec fun r ↦ scalarBiasMlpDelta h h' x₀ w b r * w r))⁻¹ *ᵥ
        Pi.single (Fin.last n) gN) p.1)) =
      (scalarBiasMlpM h h' x₀ w b)ᵀ *ᵥ
        (((1 - scalarBiasMlpL h h' x₀ w b)ᵀ)⁻¹ *ᵥ Pi.single (Fin.last n) gN) := by
    ext ⟨i, c⟩
    rw [scalarBiasMlpM_transpose_mulVec]
    simp [scalarBiasMlpL, scalarBiasMlpAct, affineRec]
  rwa [hvec] at hcomp

/-- Partial derivative of the biased scalar MLP loss with respect to weight `w i`, equaling the
`(i, 0)` component of `Mᵀ *ᵥ backSubst Lᵀ g`. -/
theorem hasDerivAt_scalarBiasMlpLoss_weight {n : ℕ}
    (h h' : Fin (n + 1) → ℝ → ℝ) (x₀ : ℝ) (w b : Fin (n + 1) → ℝ) (loss : ℝ → ℝ) (gN : ℝ)
    (hloss : HasDerivAt loss gN (scalarBiasMlpAct h x₀ w b (Fin.last (n + 1))))
    (hh : ∀ i : Fin (n + 1),
      HasDerivAt (h i) (scalarBiasMlpDelta h h' x₀ w b i)
        (w i * scalarBiasMlpAct h x₀ w b i.castSucc + b i))
    (i : Fin (n + 1)) :
    HasDerivAt
      (fun t ↦ loss (scalarBiasMlpAct h x₀ (Function.update w i t) b (Fin.last (n + 1))))
      (((scalarBiasMlpM h h' x₀ w b)ᵀ *ᵥ
        backSubst (scalarBiasMlpL h h' x₀ w b)ᵀ (Pi.single (Fin.last n) gN)) (i, 0)) (w i) := by
  have hfd := hasFDerivAt_scalarBiasMlpLoss h h' x₀ w b loss gN hloss hh
  rw [← (scalarBiasMlp_gradVec_eq h h' x₀ w b gN).1] at hfd
  have hd := hasDerivAt_of_hasFDerivAt_linDot hfd (i, (0 : Fin 2))
  have hfn : (fun t : ℝ ↦ loss (scalarBiasMlpAct h x₀
        (fun j ↦ Function.update (packWeightBias w b) (i, (0 : Fin 2)) t (j, 0))
        (fun j ↦ Function.update (packWeightBias w b) (i, (0 : Fin 2)) t (j, 1))
        (Fin.last (n + 1)))) =
      fun t ↦ loss (scalarBiasMlpAct h x₀ (Function.update w i t) b (Fin.last (n + 1))) := by
    ext t; congr 2
    · ext j; by_cases hji : j = i
      · subst hji; simp [Function.update]
      · simp [Function.update, hji]
    · ext j; simp [Function.update]
  rw [hfn] at hd; simpa using hd

/-- Partial derivative of the biased scalar MLP loss with respect to bias `b i`, equaling the
`(i, 1)` component of `Mᵀ *ᵥ backSubst Lᵀ g`. -/
theorem hasDerivAt_scalarBiasMlpLoss_bias {n : ℕ}
    (h h' : Fin (n + 1) → ℝ → ℝ) (x₀ : ℝ) (w b : Fin (n + 1) → ℝ) (loss : ℝ → ℝ) (gN : ℝ)
    (hloss : HasDerivAt loss gN (scalarBiasMlpAct h x₀ w b (Fin.last (n + 1))))
    (hh : ∀ i : Fin (n + 1),
      HasDerivAt (h i) (scalarBiasMlpDelta h h' x₀ w b i)
        (w i * scalarBiasMlpAct h x₀ w b i.castSucc + b i))
    (i : Fin (n + 1)) :
    HasDerivAt
      (fun t ↦ loss (scalarBiasMlpAct h x₀ w (Function.update b i t) (Fin.last (n + 1))))
      (((scalarBiasMlpM h h' x₀ w b)ᵀ *ᵥ
        backSubst (scalarBiasMlpL h h' x₀ w b)ᵀ (Pi.single (Fin.last n) gN)) (i, 1)) (b i) := by
  have hfd := hasFDerivAt_scalarBiasMlpLoss h h' x₀ w b loss gN hloss hh
  rw [← (scalarBiasMlp_gradVec_eq h h' x₀ w b gN).1] at hfd
  have hd := hasDerivAt_of_hasFDerivAt_linDot hfd (i, (1 : Fin 2))
  have hfn : (fun t : ℝ ↦ loss (scalarBiasMlpAct h x₀
        (fun j ↦ Function.update (packWeightBias w b) (i, (1 : Fin 2)) t (j, 0))
        (fun j ↦ Function.update (packWeightBias w b) (i, (1 : Fin 2)) t (j, 1))
        (Fin.last (n + 1)))) =
      fun t ↦ loss (scalarBiasMlpAct h x₀ w (Function.update b i t) (Fin.last (n + 1))) := by
    ext t; congr 2
    · ext j; simp [Function.update]
    · ext j; by_cases hji : j = i
      · subst hji; simp [Function.update]
      · simp [Function.update, hji]
  rw [hfn] at hd; simpa using hd

/-- Joint Euclidean gradient of the biased scalar MLP loss on
`EuclideanSpace ℝ (Fin (n + 1) × Fin 2)`, equaling
`Mᵀ *ᵥ ((1 - L)ᵀ)⁻¹ *ᵥ Pi.single (Fin.last n) gN`. -/
theorem hasGradientAt_scalarBiasMlpLoss {n : ℕ}
    (h h' : Fin (n + 1) → ℝ → ℝ) (x₀ : ℝ) (w b : Fin (n + 1) → ℝ) (loss : ℝ → ℝ) (gN : ℝ)
    (hloss : HasDerivAt loss gN (scalarBiasMlpAct h x₀ w b (Fin.last (n + 1))))
    (hh : ∀ i : Fin (n + 1),
      HasDerivAt (h i) (scalarBiasMlpDelta h h' x₀ w b i)
        (w i * scalarBiasMlpAct h x₀ w b i.castSucc + b i)) :
    HasGradientAt
      (fun p : EuclideanSpace ℝ (Fin (n + 1) × Fin 2) ↦
        loss (scalarBiasMlpAct h x₀ (fun i ↦ p.ofLp (i, 0)) (fun i ↦ p.ofLp (i, 1))
          (Fin.last (n + 1))))
      (WithLp.toLp 2
        ((scalarBiasMlpM h h' x₀ w b)ᵀ *ᵥ
          (((1 - scalarBiasMlpL h h' x₀ w b)ᵀ)⁻¹ *ᵥ Pi.single (Fin.last n) gN)))
      (WithLp.toLp 2 (packWeightBias w b)) :=
  hasGradientAt_of_hasFDerivAt_linDot
    (hasFDerivAt_scalarBiasMlpLoss h h' x₀ w b loss gN hloss hh)

end ScalarMLPWithBias

/-! ### 3. Counterexamples for Source Discrepancies -/

section SourceErrataCounterexamples

/-- Strictly lower-triangular 4-by-4 matrix with shifted subdiagonal weight indices
`δ 1 * w 0`, `δ 2 * w 1`, `δ 3 * w 2`. -/
def paperShiftedL4 (δ w : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; δ 1 * w 0, 0, 0, 0; 0, δ 2 * w 1, 0, 0; 0, 0, δ 3 * w 2, 0]

/-- Definitional unfolding of `paperShiftedL4`. -/
theorem paperShiftedL4_def (δ w : Fin 4 → ℝ) :
    paperShiftedL4 δ w =
      !![0, 0, 0, 0; δ 1 * w 0, 0, 0, 0; 0, δ 2 * w 1, 0, 0; 0, 0, δ 3 * w 2, 0] := by rfl

/-- Entry formula for `paperShiftedL4`. -/
@[simp] theorem paperShiftedL4_apply (δ w : Fin 4 → ℝ) (i j : Fin 4) :
    paperShiftedL4 δ w i j =
      ![![0, 0, 0, 0], ![δ 1 * w 0, 0, 0, 0], ![0, δ 2 * w 1, 0, 0], ![0, 0, δ 3 * w 2, 0]] i j :=
  by rfl

private theorem paperShiftedL4_inv_mulVec (δ w : Fin 4 → ℝ) :
    ((1 - paperShiftedL4 δ w)ᵀ)⁻¹ *ᵥ ![0, 0, 0, 1] =
      ![(δ 1 * w 0) * (δ 2 * w 1) * (δ 3 * w 2), (δ 2 * w 1) * (δ 3 * w 2), δ 3 * w 2, 1] := by
  have htr : (paperShiftedL4 δ w)ᵀ = mlpSpineMatrix ![δ 1 * w 0, δ 2 * w 1, δ 3 * w 2, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsub : (1 - paperShiftedL4 δ w)ᵀ =
      1 - mlpSpineMatrix ![δ 1 * w 0, δ 2 * w 1, δ 3 * w 2, 0] := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, htr]
  rw [hsub, one_sub_mlpSpineMatrix_inv]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Finset.prod_filter, Fin.prod_univ_four,
      mul_assoc]

/-- Counterexample for the shifted subdiagonal weight index on a genuine differentiable 4-layer
bias-free scalar neural network (`h_i = id`, `loss = id`, `x₀ = 1`, `w = ![1, 2, 3, 5]`): the true
partial derivative with respect to `w 0` and the repaired formula both equal `30`, whereas the
shifted-index matrix yields `6 ≠ 30`. -/
theorem erratum_shifted_index_scalarMlp_counterexample :
    let h : Fin 4 → ℝ → ℝ := fun _ t ↦ t
    let h' : Fin 4 → ℝ → ℝ := fun _ _ ↦ 1
    let loss : ℝ → ℝ := id
    let x₀ : ℝ := 1
    let w : Fin 4 → ℝ := ![1, 2, 3, 5]
    let δ : Fin 4 → ℝ := scalarMlpDelta h h' x₀ w
    let M := scalarMlpM h h' x₀ w
    let L := scalarMlpL h h' x₀ w
    (HasDerivAt loss 1 (scalarMlpAct h x₀ w 4) ∧
      ∀ i : Fin 4, HasDerivAt (h i) (δ i) (w i * scalarMlpAct h x₀ w i.castSucc)) ∧
    deriv (fun t ↦ loss (scalarMlpAct h x₀ (Function.update w 0 t) 4)) (w 0) = 30 ∧
    (Mᵀ *ᵥ (((1 - L)ᵀ)⁻¹ *ᵥ ![0, 0, 0, 1])) 0 = 30 ∧
    (Mᵀ *ᵥ (((1 - paperShiftedL4 δ w)ᵀ)⁻¹ *ᵥ ![0, 0, 0, 1])) 0 = 6 ∧
    (Mᵀ *ᵥ (((1 - paperShiftedL4 δ w)ᵀ)⁻¹ *ᵥ ![0, 0, 0, 1])) 0 ≠
      deriv (fun t ↦ loss (scalarMlpAct h x₀ (Function.update w 0 t) 4)) (w 0) := by
  intro h h' loss x₀ w δ M L
  have hloss : HasDerivAt loss 1 (scalarMlpAct h x₀ w 4) := hasDerivAt_id _
  have hh : ∀ i : Fin 4, HasDerivAt (h i) (δ i) (w i * scalarMlpAct h x₀ w i.castSucc) :=
    fun _ ↦ hasDerivAt_id _
  have hsingle : (![0, 0, 0, 1] : Fin 4 → ℝ) = Pi.single (Fin.last 3) 1 := by
    ext i; fin_cases i <;> simp [Fin.last]
  have hrep : (Mᵀ *ᵥ (((1 - L)ᵀ)⁻¹ *ᵥ ![0, 0, 0, 1])) 0 = 30 := by
    rw [hsingle, (scalarMlp_gradVec_eq h h' x₀ w 1).2 0]
    simp [h, h', x₀, w, scalarMlpDelta_def, Finset.prod_filter, Fin.prod_univ_four]; norm_num
  have htrue : deriv (fun t ↦ loss (scalarMlpAct h x₀ (Function.update w 0 t) 4)) (w 0) = 30 := by
    have hd := hasDerivAt_scalarMlpLoss_coord h h' x₀ w loss 1 hloss hh 0
    rw [show (4 : Fin 5) = Fin.last 4 from rfl, hd.deriv,
      (scalarMlp_gradVec_eq h h' x₀ w 1).1, ← hsingle, hrep]
  have hshifted : (Mᵀ *ᵥ (((1 - paperShiftedL4 δ w)ᵀ)⁻¹ *ᵥ ![0, 0, 0, 1])) 0 = 6 := by
    rw [paperShiftedL4_inv_mulVec]
    simp [M, δ, h, h', x₀, w, scalarMlpM_def, scalarMlpDelta_def, Matrix.mulVec_diagonal]
    norm_num
  refine ⟨⟨hloss, hh⟩, htrue, hrep, hshifted, ?_⟩
  rw [hshifted, htrue]; norm_num

/-- Counterexample for the shifted subdiagonal weight index on a genuine differentiable 4-layer
biased scalar neural network (`h_i = id`, `loss = id`, `x₀ = 1`, `w = ![1, 2, 3, 5]`, `b = 0`):
the true weight partial derivative and the repaired formula both equal `30`, whereas the
shifted-index matrix yields `6 ≠ 30`. -/
theorem erratum_shifted_index_scalarBiasMlp_counterexample :
    let h : Fin 4 → ℝ → ℝ := fun _ t ↦ t
    let h' : Fin 4 → ℝ → ℝ := fun _ _ ↦ 1
    let loss : ℝ → ℝ := id
    let x₀ : ℝ := 1
    let w : Fin 4 → ℝ := ![1, 2, 3, 5]
    let b : Fin 4 → ℝ := 0
    let δ : Fin 4 → ℝ := scalarBiasMlpDelta h h' x₀ w b
    let M := scalarBiasMlpM h h' x₀ w b
    let L := scalarBiasMlpL h h' x₀ w b
    (HasDerivAt loss 1 (scalarBiasMlpAct h x₀ w b 4) ∧
      ∀ i : Fin 4, HasDerivAt (h i) (δ i) (w i * scalarBiasMlpAct h x₀ w b i.castSucc + b i)) ∧
    deriv (fun t ↦ loss (scalarBiasMlpAct h x₀ (Function.update w 0 t) b 4)) (w 0) = 30 ∧
    (Mᵀ *ᵥ (((1 - L)ᵀ)⁻¹ *ᵥ ![0, 0, 0, 1])) (0, 0) = 30 ∧
    (Mᵀ *ᵥ (((1 - paperShiftedL4 δ w)ᵀ)⁻¹ *ᵥ ![0, 0, 0, 1])) (0, 0) = 6 ∧
    (Mᵀ *ᵥ (((1 - paperShiftedL4 δ w)ᵀ)⁻¹ *ᵥ ![0, 0, 0, 1])) (0, 0) ≠
      deriv (fun t ↦ loss (scalarBiasMlpAct h x₀ (Function.update w 0 t) b 4)) (w 0) := by
  intro h h' loss x₀ w b δ M L
  have hloss : HasDerivAt loss 1 (scalarBiasMlpAct h x₀ w b 4) := hasDerivAt_id _
  have hh : ∀ i : Fin 4,
      HasDerivAt (h i) (δ i) (w i * scalarBiasMlpAct h x₀ w b i.castSucc + b i) :=
    fun _ ↦ hasDerivAt_id _
  have hsingle : (![0, 0, 0, 1] : Fin 4 → ℝ) = Pi.single (Fin.last 3) 1 := by
    ext i; fin_cases i <;> simp [Fin.last]
  have hrep : (Mᵀ *ᵥ (((1 - L)ᵀ)⁻¹ *ᵥ ![0, 0, 0, 1])) (0, 0) = 30 := by
    rw [hsingle, (scalarBiasMlp_gradVec_eq h h' x₀ w b 1).2 0 0]
    simp [h, h', x₀, w, b, scalarBiasMlpDelta_def, Finset.prod_filter, Fin.prod_univ_four]
    norm_num
  have htrue :
      deriv (fun t ↦ loss (scalarBiasMlpAct h x₀ (Function.update w 0 t) b 4)) (w 0) = 30 := by
    have hd := hasDerivAt_scalarBiasMlpLoss_weight h h' x₀ w b loss 1 hloss hh 0
    rw [show (4 : Fin 5) = Fin.last 4 from rfl, hd.deriv,
      (scalarBiasMlp_gradVec_eq h h' x₀ w b 1).1, ← hsingle, hrep]
  have hshifted : (Mᵀ *ᵥ (((1 - paperShiftedL4 δ w)ᵀ)⁻¹ *ᵥ ![0, 0, 0, 1])) (0, 0) = 6 := by
    rw [paperShiftedL4_inv_mulVec]
    simp [M, δ, h, h', x₀, w, b, scalarBiasMlpDelta_def]; norm_num
  refine ⟨⟨hloss, hh⟩, htrue, hrep, hshifted, ?_⟩
  rw [hshifted, htrue]; norm_num

/-- For any strictly lower-triangular matrix `L` (i.e. `Lᵀ` strictly upper triangular),
`(1 - L)⁻¹ *ᵥ Pi.single (Fin.last n) c = Pi.single (Fin.last n) c`: dropping the transpose in
`(1 - L)⁻ᵀ` annihilates all non-last components of the adjoint vector. -/
theorem lowerTriangular_inv_mulVec_single_last {n : ℕ} {R : Type*} [CommRing R]
    {L : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hL : Lᵀ.IsStrictlyUpperTriangular) (c : R) :
    (1 - L)⁻¹ *ᵥ Pi.single (Fin.last n) c = Pi.single (Fin.last n) c := by
  have hfix : (1 - L) *ᵥ Pi.single (Fin.last n) c = Pi.single (Fin.last n) c := by
    ext i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec]
    have hzero : L i (Fin.last n) = 0 :=
      Matrix.isStrictlyUpperTriangular_iff.mp hL (not_lt_of_ge (Fin.le_last i))
    simp [Matrix.mulVec_single, hzero]
  have hdet : IsUnit (1 - L).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_transpose_isStrictlyUpperTriangular hL)
  calc (1 - L)⁻¹ *ᵥ Pi.single (Fin.last n) c
      = (1 - L)⁻¹ *ᵥ ((1 - L) *ᵥ Pi.single (Fin.last n) c) := by rw [hfix]
    _ = ((1 - L)⁻¹ * (1 - L)) *ᵥ Pi.single (Fin.last n) c := by rw [Matrix.mulVec_mulVec]
    _ = Pi.single (Fin.last n) c := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Counterexample for omitting the transpose on `(1 - L)⁻ᵀ` on a genuine differentiable 4-layer
scalar neural network (`h_i = id`, `loss = id`, `x₀ = 1`, `w = ![1, 2, 3, 5]`): the true partial
derivative with respect to `w 0` is `30`, whereas evaluating `Mᵀ *ᵥ (1 - L)⁻¹ *ᵥ ![0, 0, 0, 1]`
gives `0 ≠ 30`. -/
theorem erratum_missing_transpose_table2_counterexample :
    let h : Fin 4 → ℝ → ℝ := fun _ t ↦ t
    let h' : Fin 4 → ℝ → ℝ := fun _ _ ↦ 1
    let loss : ℝ → ℝ := id
    let x₀ : ℝ := 1
    let w : Fin 4 → ℝ := ![1, 2, 3, 5]
    let δ : Fin 4 → ℝ := scalarMlpDelta h h' x₀ w
    let M := scalarMlpM h h' x₀ w
    let L := scalarMlpL h h' x₀ w
    (HasDerivAt loss 1 (scalarMlpAct h x₀ w 4) ∧
      ∀ i : Fin 4, HasDerivAt (h i) (δ i) (w i * scalarMlpAct h x₀ w i.castSucc)) ∧
    deriv (fun t ↦ loss (scalarMlpAct h x₀ (Function.update w 0 t) 4)) (w 0) = 30 ∧
    (Mᵀ *ᵥ ((1 - L)⁻¹ *ᵥ ![0, 0, 0, 1])) 0 = 0 ∧
    (Mᵀ *ᵥ ((1 - L)⁻¹ *ᵥ ![0, 0, 0, 1])) 0 ≠
      deriv (fun t ↦ loss (scalarMlpAct h x₀ (Function.update w 0 t) 4)) (w 0) := by
  intro h h' loss x₀ w δ M L
  have hloss : HasDerivAt loss 1 (scalarMlpAct h x₀ w 4) := hasDerivAt_id _
  have hh : ∀ i : Fin 4, HasDerivAt (h i) (δ i) (w i * scalarMlpAct h x₀ w i.castSucc) :=
    fun _ ↦ hasDerivAt_id _
  have hsingle : (![0, 0, 0, 1] : Fin 4 → ℝ) = Pi.single (Fin.last 3) 1 := by
    ext i; fin_cases i <;> simp [Fin.last]
  have htrue : deriv (fun t ↦ loss (scalarMlpAct h x₀ (Function.update w 0 t) 4)) (w 0) = 30 :=
    erratum_shifted_index_scalarMlp_counterexample.2.1
  have huntrans : (Mᵀ *ᵥ ((1 - L)⁻¹ *ᵥ ![0, 0, 0, 1])) 0 = 0 := by
    rw [hsingle,
      lowerTriangular_inv_mulVec_single_last (isStrictlyUpperTriangular_scalarMlpL_transpose ..)]
    simp [M, scalarMlpM_def, Matrix.mulVec_diagonal, Fin.last]
  refine ⟨⟨hloss, hh⟩, htrue, huntrans, ?_⟩
  rw [huntrans, htrue]; norm_num

end SourceErrataCounterexamples

end Papers.arxiv_2303_15449
