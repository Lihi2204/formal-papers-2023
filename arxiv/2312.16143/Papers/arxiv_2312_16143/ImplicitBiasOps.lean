module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierfrancesco Beneventano, "On the
   Trajectories of SGD Without Replacement", arXiv:2312.16143 (v1),
   https://arxiv.org/abs/2312.16143. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16143.Defs
public import Papers.arxiv_2312_16143.Schedules
public import Papers.arxiv_2312_16143.Discretization
public import Papers.arxiv_2312_16143.UniversalMobius

import Mathlib.Data.Nat.Choose.Basic

/-!
# Implicit Bias Operators and Algebraic Expansion Helpers

This module defines the Hessian polynomial weights and empirical covariance drift terms appearing in
Theorem `theo:SGD_bias_eta` and Theorem `theo:intro` of Pierfrancesco Beneventano,
*"On the Trajectories of SGD Without Replacement"* (`arXiv:2312.16143v1`), on an arbitrary real
Hilbert space `E` without `[FiniteDimensional]`:

- `hessWeightSum`, `biasWeightOp`: operator polynomial weights `S_i` in `-η • ∇²L` and symmetry
  lemmas `hessWeightSum_isSymmetric`, `biasWeightOp_isSymmetric`,
- `biasMainSum`, `hessPairBiasTerm`: repaired gradient-Hessian covariance drift and
  away-from-stationary-point Hessian-Hessian covariance drift acting on `∇L`,
- `biasMainSum_eq_gradient_raw`, `biasMainSum_eq_gradient`: exact weighted-covariance gradient
  representations,
- algebraic representation and remainder helpers (`clmVecProd_one_rep`, `clmVecProd_two_rep`,
  `wrExpectation_shuffle_eq`, `hessNegProd_eq_clmVecProd_of_batchLoss`,
  `binomial_remainder_sum_le`).

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2312_16143

open TauCeti (hessianOperator)

/-! ### Weight operators and symmetry -/

section WeightOps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Operator polynomial weight `∑_{h = i + 2}^k C(k, h) T^{h - i - 2}` appearing at preconditioning
level `i` in `theo:SGD_bias_eta`. -/
def hessWeightSum (T : E →L[ℝ] E) (k i : ℕ) : E →L[ℝ] E :=
  ∑ h ∈ Finset.Icc (i + 2) k, (Nat.choose k h : ℝ) • T ^ (h - i - 2)

/-- Defining formula for `hessWeightSum`. -/
theorem hessWeightSum_def (T : E →L[ℝ] E) (k i : ℕ) :
    hessWeightSum T k i =
      ∑ h ∈ Finset.Icc (i + 2) k, (Nat.choose k h : ℝ) • T ^ (h - i - 2) := rfl

/-- Scaled regularizer weight operator `S_i = (η² / (2 c)) • hessWeightSum (-η • H) k i`
(with `c = η k`, so `η² / (2c) = η / (2k)`). -/
def biasWeightOp (H : E →L[ℝ] E) (η : ℝ) (k i : ℕ) : E →L[ℝ] E :=
  ((2 : ℝ)⁻¹ * η / (k : ℝ)) • hessWeightSum (-η • H) k i

/-- Defining formula for `biasWeightOp`. -/
theorem biasWeightOp_def (H : E →L[ℝ] E) (η : ℝ) (k i : ℕ) :
    biasWeightOp H η k i =
      ((2 : ℝ)⁻¹ * η / (k : ℝ)) • hessWeightSum (-η • H) k i := rfl

private theorem clm_pow_isSymmetric {T : E →L[ℝ] E} (hT : T.toLinearMap.IsSymmetric) :
    ∀ n : ℕ, (T ^ n).toLinearMap.IsSymmetric
  | 0 => fun x y => by simp
  | n + 1 => fun x y => by
    dsimp only [ContinuousLinearMap.coe_coe]
    conv_lhs => rw [pow_succ]
    conv_rhs => rw [pow_succ']
    change ⟪(T ^ n) (T x), y⟫ = ⟪x, T ((T ^ n) y)⟫
    have ih := clm_pow_isSymmetric hT n (T x) y
    dsimp only [ContinuousLinearMap.coe_coe] at ih
    exact ih.trans (by simpa [ContinuousLinearMap.coe_coe] using hT x ((T ^ n) y))

/-- `hessWeightSum (-η • H) k i` is symmetric whenever `H` is symmetric. -/
theorem hessWeightSum_isSymmetric {H : E →L[ℝ] E} (hH : H.toLinearMap.IsSymmetric) (η : ℝ)
    (k i : ℕ) : (hessWeightSum (-η • H) k i).toLinearMap.IsSymmetric := by
  intro x y
  have hneg : (-η • H).toLinearMap.IsSymmetric := fun u v => by
    dsimp only [ContinuousLinearMap.coe_coe]
    change ⟪(-η) • H u, v⟫ = ⟪u, (-η) • H v⟫
    rw [real_inner_smul_left, real_inner_smul_right]
    congr 1
    exact hH u v
  simp only [hessWeightSum_def, ContinuousLinearMap.coe_coe, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, inner_sum, sum_inner, real_inner_smul_left,
    real_inner_smul_right]
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  exact clm_pow_isSymmetric hneg (h - i - 2) x y

/-- `biasWeightOp H η k i` is symmetric whenever `H` is symmetric. -/
theorem biasWeightOp_isSymmetric {H : E →L[ℝ] E} (hH : H.toLinearMap.IsSymmetric) (η : ℝ)
    (k i : ℕ) : (biasWeightOp H η k i).toLinearMap.IsSymmetric := by
  intro x y
  dsimp only [ContinuousLinearMap.coe_coe]
  rw [biasWeightOp_def]
  change ⟪((2 : ℝ)⁻¹ * η / (k : ℝ)) • hessWeightSum (-η • H) k i x, y⟫ =
    ⟪x, ((2 : ℝ)⁻¹ * η / (k : ℝ)) • hessWeightSum (-η • H) k i y⟫
  rw [real_inner_smul_left, real_inner_smul_right]
  congr 1
  exact hessWeightSum_isSymmetric hH η k i x y

end WeightOps

/-! ### Covariance drift terms and gradient representations -/

section DriftTerms

variable {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Repaired main gradient-Hessian covariance bias vector from `theo:SGD_bias_eta`:
`-(|D| - 1)⁻¹ η² ∑_{i=0}^{k-2} (-η ∇²L)^i Cov_{z ∈ D}(∇²L(z), S_i^raw ∇L(z))`. -/
def biasMainSum (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k : ℕ) (θ : E) : E :=
  -((D.card : ℝ) - 1)⁻¹ • η ^ 2 •
    ∑ i ∈ Finset.range (k - 1),
      ((-η • hessianOperator (batchLoss L D) θ) ^ i)
        (empGradHessCov D (hessWeightSum (-η • hessianOperator (batchLoss L D) θ) k i) L θ)

/-- Defining formula for `biasMainSum`. -/
theorem biasMainSum_def (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k : ℕ) (θ : E) :
    biasMainSum L η D k θ =
      -((D.card : ℝ) - 1)⁻¹ • η ^ 2 •
        ∑ i ∈ Finset.range (k - 1),
          ((-η • hessianOperator (batchLoss L D) θ) ^ i)
            (empGradHessCov D
              (hessWeightSum (-η • hessianOperator (batchLoss L D) θ) k i) L θ) := rfl

/-- Exact away-from-stationary-point Hessian-Hessian covariance drift acting on the full-batch
gradient `gradient (batchLoss L D) θ` under without-replacement sampling. -/
def hessPairBiasTerm (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k : ℕ) (θ : E) : E :=
  ((D.card : ℝ) - 1)⁻¹ • ∑ m ∈ Finset.Icc 2 k, (Nat.choose k m : ℝ) •
    ∑ i : Fin (m - 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
      η ^ 3 • ((-η • hessianOperator (batchLoss L D) θ) ^ i.1)
        (empAvg D fun z =>
          (hessianOperator (L z) θ - hessianOperator (batchLoss L D) θ)
            (((-η • hessianOperator (batchLoss L D) θ) ^ (j.1 - i.1 - 1))
              ((hessianOperator (L z) θ - hessianOperator (batchLoss L D) θ)
                (((-η • hessianOperator (batchLoss L D) θ) ^ (m - 2 - j.1))
                  (gradient (batchLoss L D) θ)))))

/-- Defining formula for `hessPairBiasTerm`. -/
theorem hessPairBiasTerm_def (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k : ℕ) (θ : E) :
    hessPairBiasTerm L η D k θ =
      ((D.card : ℝ) - 1)⁻¹ • ∑ m ∈ Finset.Icc 2 k, (Nat.choose k m : ℝ) •
        ∑ i : Fin (m - 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
          η ^ 3 • ((-η • hessianOperator (batchLoss L D) θ) ^ i.1)
            (empAvg D fun z =>
              (hessianOperator (L z) θ - hessianOperator (batchLoss L D) θ)
                (((-η • hessianOperator (batchLoss L D) θ) ^ (j.1 - i.1 - 1))
                  ((hessianOperator (L z) θ - hessianOperator (batchLoss L D) θ)
                    (((-η • hessianOperator (batchLoss L D) θ) ^ (m - 2 - j.1))
                      (gradient (batchLoss L D) θ))))) := rfl

/-- At any stationary point of the full-batch loss (`∇L(D, θ) = 0`), the Hessian-Hessian pair bias
term vanishes identically. -/
theorem hessPairBiasTerm_eq_zero_of_gradient_eq_zero (L : Z → E → ℝ) (η : ℝ) (D : Finset Z)
    (k : ℕ) (θ : E) (hstat : gradient (batchLoss L D) θ = 0) :
    hessPairBiasTerm L η D k θ = 0 := by
  simp [hessPairBiasTerm_def, hstat, empAvg_def]

/-- Scalar homogeneity of `empGradHessCov` in the weight operator `S`. -/
theorem empGradHessCov_smul (D : Finset Z) (a : ℝ) (S : E →L[ℝ] E) (L : Z → E → ℝ) (θ : E) :
    empGradHessCov D (a • S) L θ = a • empGradHessCov D S L θ := by
  rw [empGradHessCov_def, empGradHessCov_def, ← empAvg_smul]
  refine congrArg (empAvg D) (funext fun z => ?_)
  change (hessianOperator (L z) θ - hessianOperator (batchLoss L D) θ)
    (a • S (gradient (L z) θ - gradient (batchLoss L D) θ)) = _
  rw [map_smul]

/-- Finite-sum additivity of `empGradHessCov` in the weight operator `S`. -/
theorem empGradHessCov_sum {ι : Type*} (s : Finset ι) (D : Finset Z)
    (S : ι → (E →L[ℝ] E)) (L : Z → E → ℝ) (θ : E) :
    empGradHessCov D (∑ j ∈ s, S j) L θ = ∑ j ∈ s, empGradHessCov D (S j) L θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [empGradHessCov_def, empAvg_def]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih, empGradHessCov_def,
      empGradHessCov_def, empGradHessCov_def, ← empAvg_add]
    refine congrArg (empAvg D) (funext fun z => ?_)
    change (hessianOperator (L z) θ - hessianOperator (batchLoss L D) θ)
      ((S j + ∑ k ∈ s, S k) (gradient (L z) θ - gradient (batchLoss L D) θ)) = _
    rw [add_apply, map_add]

/-- Exact gradient-of-weighted-norm-squared formula for `biasMainSum` (`theo:SGD_bias_eta`),
connecting `empGradHessCov` to the gradient of `empGradCovWeightedNormSq` with weights
`hessWeightSum (-η • ∇²L) k i` held fixed at `θ`. -/
theorem biasMainSum_eq_gradient_raw (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k : ℕ) (θ : E)
    (hL : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) θ) :
    biasMainSum L η D k θ =
      -((D.card : ℝ) - 1)⁻¹ • η ^ 2 •
        ∑ i ∈ Finset.range (k - 1),
          ((-η • hessianOperator (batchLoss L D) θ) ^ i)
            (gradient (fun x => (2 : ℝ)⁻¹ *
              empGradCovWeightedNormSq D
                (hessWeightSum (-η • hessianOperator (batchLoss L D) θ) k i) L x) θ) := by
  have hsym := hessian_isSymmetric (contDiffAt_batchLoss L D θ hL)
  rw [biasMainSum_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgrad := (hasGradientAt_half_empGradCovWeightedNormSq D
    (hessWeightSum (-η • hessianOperator (batchLoss L D) θ) k i)
    (hessWeightSum_isSymmetric hsym η k i) L θ hL).gradient
  rw [hgrad]

/-- Scaled `c := η * k` gradient representation matching `biasWeightOp` (`theo:SGD_bias_eta`),
with repaired prefactor `-((n - 1)⁻¹ * c)` replacing the paper's `-(η / (b - 1))`. -/
theorem biasMainSum_eq_gradient (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k : ℕ}
    (hk : 0 < k) (hη : η ≠ 0) (θ : E) (hL : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) θ) :
    let c : ℝ := η * k
    biasMainSum L η D k θ =
      -(((D.card : ℝ) - 1)⁻¹ * c) •
        ∑ i ∈ Finset.range (k - 1),
          ((-η • hessianOperator (batchLoss L D) θ) ^ i)
            (gradient (fun x => empGradCovWeightedNormSq D
              (biasWeightOp (hessianOperator (batchLoss L D) θ) η k i) L x) θ) := by
  intro c
  have hsym := hessian_isSymmetric (contDiffAt_batchLoss L D θ hL)
  have hterm : ∀ i ∈ Finset.range (k - 1),
      η ^ 2 • ((-η • hessianOperator (batchLoss L D) θ) ^ i)
        (empGradHessCov D (hessWeightSum (-η • hessianOperator (batchLoss L D) θ) k i) L θ) =
      c • ((-η • hessianOperator (batchLoss L D) θ) ^ i)
        (gradient (fun x => empGradCovWeightedNormSq D
          (biasWeightOp (hessianOperator (batchLoss L D) θ) η k i) L x) θ) := fun i _ => by
    have hgrad_raw := hasGradientAt_half_empGradCovWeightedNormSq D
      (biasWeightOp (hessianOperator (batchLoss L D) θ) η k i)
      (biasWeightOp_isSymmetric hsym η k i) L θ hL
    have hgrad_mul : HasGradientAt
        (fun x => empGradCovWeightedNormSq D
          (biasWeightOp (hessianOperator (batchLoss L D) θ) η k i) L x)
        ((2 : ℝ) • empGradHessCov D (biasWeightOp (hessianOperator (batchLoss L D) θ) η k i) L θ)
        θ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hgrad_raw.hasFDerivAt.const_mul (2 : ℝ) using 1
      · ext x; ring
      · ext v
        simp only [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul,
          real_inner_smul_left]
    rw [hgrad_mul.gradient, biasWeightOp_def, empGradHessCov_smul, smul_smul, map_smul, smul_smul]
    congr 1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    dsimp only [c]
    field_simp
  rw [biasMainSum_def, Finset.smul_sum, Finset.sum_congr rfl hterm, ← Finset.smul_sum, smul_smul]
  congr 1
  ring

end DriftTerms

/-! ### Algebraic decomposition helpers -/

section Helpers

variable {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem list_ofFn_const_prod_eq_pow {m : ℕ} (T : E →L[ℝ] E) :
    (List.ofFn fun _ : Fin m => T).prod = T ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, pow_succ']

/-- Evaluation of a `clmVecProd` whose factors equal `T₀` everywhere except at one index `p`. -/
theorem clmVecProd_one_rep {r : ℕ} (T₀ T₁ : E →L[ℝ] E) (p : Fin r) (w : E) :
    clmVecProd (fun q : Fin r => if q = p then T₁ else T₀) w =
      (T₀ ^ p.1) (T₁ ((T₀ ^ (r - 1 - p.1)) w)) := by
  induction r with
  | zero => exact p.elim0
  | succ r ih =>
    rw [clmVecProd_def, List.ofFn_succ, List.prod_cons]
    change (if (0 : Fin (r + 1)) = p then T₁ else T₀)
      ((List.ofFn fun q : Fin r => if q.succ = p then T₁ else T₀).prod w) = _
    cases p using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, ↓reduceIte, pow_zero, one_apply_eq_self, Nat.add_sub_cancel,
        Nat.sub_zero]
      have hrest : (fun q : Fin r => if q.succ = (0 : Fin (r + 1)) then T₁ else T₀) =
          fun _ => T₀ := funext fun q => by simp [Fin.succ_ne_zero]
      rw [hrest, list_ofFn_const_prod_eq_pow]
    | succ p' =>
      have h0 : (0 : Fin (r + 1)) ≠ p'.succ := (Fin.succ_ne_zero p').symm
      simp only [h0, ↓reduceIte, Fin.val_succ, pow_succ']
      change T₀ ((List.ofFn fun q : Fin r => if q.succ = p'.succ then T₁ else T₀).prod w) =
        T₀ ((T₀ ^ p'.1) (T₁ ((T₀ ^ (r + 1 - 1 - (p'.1 + 1))) w)))
      have hf : (fun q : Fin r => if q.succ = p'.succ then T₁ else T₀) =
          fun q => if q = p' then T₁ else T₀ := funext fun q => by simp [Fin.succ_inj]
      have ih' := ih p'
      rw [clmVecProd_def] at ih'
      rw [hf, ih', Nat.add_sub_cancel, show r - (p'.1 + 1) = r - 1 - p'.1 by omega]

/-- Evaluation of a `clmVecProd` whose factors equal `T₀` everywhere except at two indices
`p < q`. -/
theorem clmVecProd_two_rep {r : ℕ} (T₀ T₁ : E →L[ℝ] E) {p q : Fin r}
    (hpq : p < q) (w : E) :
    clmVecProd (fun s : Fin r => if s = p ∨ s = q then T₁ else T₀) w =
      (T₀ ^ p.1) (T₁ ((T₀ ^ (q.1 - p.1 - 1)) (T₁ ((T₀ ^ (r - 1 - q.1)) w)))) := by
  induction r with
  | zero => exact p.elim0
  | succ r ih =>
    rw [clmVecProd_def, List.ofFn_succ, List.prod_cons]
    change (if (0 : Fin (r + 1)) = p ∨ (0 : Fin (r + 1)) = q then T₁ else T₀)
      ((List.ofFn fun s : Fin r => if s.succ = p ∨ s.succ = q then T₁ else T₀).prod w) = _
    cases p using Fin.cases with
    | zero =>
      obtain ⟨q', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hpq)
      simp only [Fin.val_zero, true_or, ↓reduceIte, pow_zero, one_apply_eq_self,
        Fin.val_succ, Nat.sub_zero, Nat.add_sub_cancel]
      have h1 := clmVecProd_one_rep T₀ T₁ q' w
      rw [clmVecProd_def] at h1
      have hf : (fun s : Fin r =>
            if s.succ = (0 : Fin (r + 1)) ∨ s.succ = q'.succ then T₁ else T₀) =
          fun s => if s = q' then T₁ else T₀ := funext fun s => by
        have hs0 : s.succ ≠ (0 : Fin (r + 1)) := Fin.succ_ne_zero s
        simp [hs0, Fin.succ_inj]
      rw [hf, h1, show r - (q'.1 + 1) = r - 1 - q'.1 by omega]
    | succ p' =>
      obtain ⟨q', rfl⟩ :=
        Fin.exists_succ_eq.mpr (ne_of_gt ((Fin.zero_le p'.succ).trans_lt hpq))
      have hne0p : (0 : Fin (r + 1)) ≠ p'.succ := (Fin.succ_ne_zero p').symm
      have hne0q : (0 : Fin (r + 1)) ≠ q'.succ := (Fin.succ_ne_zero q').symm
      simp only [hne0p, hne0q, or_self, ↓reduceIte, Fin.val_succ, pow_succ']
      change T₀ ((List.ofFn fun s : Fin r =>
          if s.succ = p'.succ ∨ s.succ = q'.succ then T₁ else T₀).prod w) =
        T₀ ((T₀ ^ p'.1) (T₁ ((T₀ ^ (q'.1 + 1 - (p'.1 + 1) - 1))
          (T₁ ((T₀ ^ (r + 1 - 1 - (q'.1 + 1))) w)))))
      have hf : (fun s : Fin r => if s.succ = p'.succ ∨ s.succ = q'.succ then T₁ else T₀) =
          fun s => if s = p' ∨ s = q' then T₁ else T₀ :=
        funext fun s => by simp [Fin.succ_inj]
      have hpq' : p' < q' := Fin.succ_lt_succ_iff.mp hpq
      have ih' := ih hpq'
      rw [clmVecProd_def] at ih'
      rw [hf, ih', Nat.add_sub_cancel, show q'.1 + 1 - (p'.1 + 1) - 1 = q'.1 - p'.1 - 1 by omega,
        show r - (q'.1 + 1) = r - 1 - q'.1 by omega]

/-- Uniform without-replacement schedule expectation absorbs inner `shuffleExpectation` over batch
permutations. -/
theorem wrExpectation_shuffle_eq (D : Finset Z) (k b : ℕ)
    (F : (Fin k → Finset Z) → E) :
    wrExpectation D k b (fun B => shuffleExpectation k fun σ => F (B ∘ σ)) =
      wrExpectation D k b F := by
  simp_rw [shuffleExpectation_def, wrExpectation_def, empAvg_def]
  rw [Finset.smul_sum]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hperm : ∀ σ : Equiv.Perm (Fin k),
      (∑ B ∈ withoutReplacementSchedules D k b, F (B ∘ σ)) =
        ∑ B ∈ withoutReplacementSchedules D k b, F B := fun σ => by
    have h := wrExpectation_perm D k b σ F
    rw [wrExpectation_def, empAvg_def, wrExpectation_def, empAvg_def] at h
    by_cases hne : (withoutReplacementSchedules D k b).Nonempty
    · have hc : ((withoutReplacementSchedules D k b).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hne.card_ne_zero
      have := congrArg (((withoutReplacementSchedules D k b).card : ℝ) • ·) h
      rwa [smul_smul, mul_inv_cancel₀ hc, one_smul, smul_smul, mul_inv_cancel₀ hc,
        one_smul] at this
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  simp_rw [← Finset.smul_sum, hperm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'), mul_one]

variable [CompleteSpace E]

private theorem hessNegProd_eq_clmVecProd_succ (L : Z → E → ℝ) (η : ℝ) {k : ℕ}
    (r : ℕ) (hrk : r + 1 ≤ k) (B : Fin k → Finset Z) (θ v : E) :
    hessNegProd L η B θ 1 (r + 1) v =
      clmVecProd (fun j : Fin r =>
          -η • hessianOperator (batchLoss L (B ⟨r - j.1, by omega⟩)) θ) v := by
  induction r with
  | zero =>
    rw [zero_add, hessNegProd_self, one_apply_eq_self, clmVecProd_def, List.ofFn_zero,
      List.prod_nil, one_apply_eq_self]
  | succ r ih =>
    have hr1k : r + 1 < k := by omega
    rw [hessNegProd_succ L η B θ (by omega) hr1k, ContinuousLinearMap.comp_apply,
      ih (by omega), clmVecProd_def, clmVecProd_def, List.ofFn_succ, List.prod_cons]
    change (-η • hessianOperator (batchLoss L (B ⟨r + 1, hr1k⟩)) θ)
        ((List.ofFn fun j : Fin r =>
          -η • hessianOperator (batchLoss L (B ⟨r - j.1, by omega⟩)) θ).prod v) =
      (-η • hessianOperator (batchLoss L (B ⟨r + 1 - 0, by omega⟩)) θ)
        ((List.ofFn fun j : Fin r =>
          -η • hessianOperator (batchLoss L (B ⟨r + 1 - j.succ.1, by omega⟩)) θ).prod v)
    congr 2
    exact congrArg List.prod (congrArg List.ofFn (funext fun j => by
      have hidx : (⟨r - j.1, by omega⟩ : Fin k) = ⟨r + 1 - j.succ.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]))

/-- Express `hessNegProd L η B θ 1 m v` as `clmVecProd` over batch Hessians in reversed step
order. -/
theorem hessNegProd_eq_clmVecProd_of_batchLoss (L : Z → E → ℝ) (η : ℝ) {k m : ℕ}
    (hm1 : 1 ≤ m) (hmk : m ≤ k) (B : Fin k → Finset Z) (θ v : E) :
    hessNegProd L η B θ 1 m v =
      clmVecProd (fun j : Fin (m - 1) =>
          -η • hessianOperator (batchLoss L (B ⟨m - 1 - j.1, by omega⟩)) θ) v := by
  cases m with
  | zero => omega
  | succ r => exact hessNegProd_eq_clmVecProd_succ L η r hmk B θ v

/-- Binomial remainder bound used in `wrExpectation_sgdSubGdLinApprox_approx`. -/
theorem binomial_remainder_sum_le (k : ℕ) {M₂ G η : ℝ} (hM₂ : 0 ≤ M₂) (hG : 0 ≤ G) :
    (∑ m ∈ Finset.Icc 2 k, (Nat.choose k m : ℝ) * (m.factorial : ℝ) *
        (3 * (|η| * M₂)) ^ (m - 1) * (3 * (|η| * G))) ≤
      (k.factorial : ℝ) * (k : ℝ) * (3 / 2 : ℝ) * |η| * G *
        ((1 + 3 * |η| * M₂) ^ (k - 1) - 1) := by
  by_cases hk2 : k < 2
  · have hIcc : Finset.Icc 2 k = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
  · have hk1 : 1 ≤ k := by omega
    have hterm : ∀ m ∈ Finset.Icc 2 k,
        (Nat.choose k m : ℝ) * (m.factorial : ℝ) * (3 * (|η| * M₂)) ^ (m - 1) *
            (3 * (|η| * G)) ≤
          (k.factorial : ℝ) * ((k : ℝ) / 2) * (3 * |η| * G) *
            ((Nat.choose (k - 1) (m - 1) : ℝ) * (3 * |η| * M₂) ^ (m - 1)) := fun m hm => by
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
      have hch : m * Nat.choose k m = k * Nat.choose (k - 1) (m - 1) := by
        have hs1 := Nat.choose_mul_succ_eq (k - 1) (m - 1)
        have hs2 := Nat.choose_succ_right_eq k (m - 1)
        rw [Nat.sub_add_cancel hk1] at hs1
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hs2
        nlinarith [hs1, hs2]
      have hch_real :
          (Nat.choose k m : ℝ) ≤ ((k : ℝ) / 2) * (Nat.choose (k - 1) (m - 1) : ℝ) := by
        have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        have heq :
            (m : ℝ) * (Nat.choose k m : ℝ) = (k : ℝ) * (Nat.choose (k - 1) (m - 1) : ℝ) := by
          exact_mod_cast hch
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose k m)]
      have hfac : (m.factorial : ℝ) ≤ (k.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hmk
      have hpow : 0 ≤ (3 * |η| * M₂) ^ (m - 1) := pow_nonneg (by positivity) _
      rw [show 3 * (|η| * M₂) = 3 * |η| * M₂ by ring, show 3 * (|η| * G) = 3 * |η| * G by ring]
      calc
        (Nat.choose k m : ℝ) * (m.factorial : ℝ) * (3 * |η| * M₂) ^ (m - 1) * (3 * |η| * G)
            ≤ (((k : ℝ) / 2) * (Nat.choose (k - 1) (m - 1) : ℝ)) * (k.factorial : ℝ) *
                (3 * |η| * M₂) ^ (m - 1) * (3 * |η| * G) := by
              gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hshift : ∑ m ∈ Finset.Icc 2 k,
        (Nat.choose (k - 1) (m - 1) : ℝ) * (3 * |η| * M₂) ^ (m - 1) =
        ∑ j ∈ Finset.Icc 1 (k - 1), (Nat.choose (k - 1) j : ℝ) * (3 * |η| * M₂) ^ j :=
      Finset.sum_bij (fun m _ => m - 1)
        (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun m₁ hm₁ m₂ hm₂ h => by
          have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
        (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega),
          by omega⟩)
        (fun _ _ => rfl)
    have hbin : (∑ j ∈ Finset.Icc 1 (k - 1), (Nat.choose (k - 1) j : ℝ) * (3 * |η| * M₂) ^ j) =
        (1 + 3 * |η| * M₂) ^ (k - 1) - 1 := by
      have hexp := add_pow (3 * |η| * M₂) (1 : ℝ) (k - 1)
      simp only [one_pow, mul_one, add_comm (3 * |η| * M₂) 1] at hexp
      rw [show Finset.range (k - 1 + 1) = insert 0 (Finset.Icc 1 (k - 1)) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul]
        at hexp
      simp_rw [mul_comm ((3 * |η| * M₂) ^ _)] at hexp
      linarith
    rw [hshift, hbin]
    exact le_of_eq (by ring)

end Helpers

end Papers.arxiv_2312_16143
