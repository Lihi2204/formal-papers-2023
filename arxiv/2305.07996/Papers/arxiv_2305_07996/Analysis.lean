module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuesheng Xu,
   "Successive Affine Learning for Deep Neural Networks",
   arXiv:2305.07996 (v1), https://arxiv.org/abs/2305.07996. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07996.AveragePooling
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Theoretical Analysis of Successive Affine Learning

This module formalizes Section 5 (together with discrete SAL and the $1 + l$ hybrid MGDL--SAL
model from Section 3, and counterexamples for source statement discrepancies) of Yuesheng Xu,
*"Successive Affine Learning for Deep Neural Networks"* (`arXiv:2305.07996v1`):

1. **Discrete SAL and $1 + l$ hybrid MGDL--SAL models**: `discreteSALOptError`, `discreteSALObj`,
   `IsDiscreteSALSequence`, `discreteSAL_residual_antitone`, `exists_discreteSAL_step_minimizer`,
   `hybridSALHidden`, `hybridSALAtom`, `memLp_hybridSALAtom`, `hybridSALAtomLp`,
   `hybridSALGradeFnLp`, `hybridSALOptErrorLp`, `IsHybridMGDLAndSAL`, and
   `exists_hybrid_sal_continuation`.
2. **Unrolled DNN representation**: `salHidden_eq_dnnHiddenLayer`,
   `salGradeFnPt_succ_eq_dnnHiddenLayer`, `sal_representation_pt`, `sal_representation_lp`, and
   `sal_representation_ae`.
3. **Hidden-layer $L_2$ regularity and subspace realization**: `salHiddenLp`, `coeFn_salHiddenLp`,
   and `lemma_cNk_in_L2`.
4. **Orthogonal projection, Pythagorean, and Parseval identities**:
   `salGradeFnLp_eq_starProjection`, `inner_salOptErrorLp_succ_salGradeFnLp_eq_zero`,
   `sal_pythagorean_step`, `sal_gradeFn_eq_zero_iff_norm_optError_eq`,
   `sal_norm_optError_succ_le`, `sal_norm_optError_antitone`, `sal_exists_limit_norm_optError`,
   `sal_gradeFn_eq_zero_or_norm_optError_lt`, `sal_norm_optError_eq_of_hidden_eq_zero`,
   `theorem_error_pooling`, `sal_k_term_pythagorean`, `sal_summable_norm_sq_gradeFn`,
   `sal_parseval_identity`, `sal_tendsto_sum_gradeFn`, and `theorem_error_pooling3`.
5. **Finite termination or strict error decay without pooling**:
   `sal_square_terminates_of_gradeFn_eq_zero`, `theorem_error_pooling2`, `shiftedAct`, and
   `shiftedAct_zero`.
6. **Counterexamples for source discrepancies**: `erratum_gradeFn_not_mutually_orthogonal` and
   `erratum_hidden_not_in_L2_on_unbounded_domain`.
7. **Intended-domain non-degeneracy witnesses**: `discreteSALSequence_nondegenerate_witness` and
   `hybridMGDLAndSAL_nondegenerate_witness`.

## Source correspondence

- Section 3 (`\label{Linear}`, lines 465--513):
  - `\eqref{Error-Discrete1}`--`\eqref{step(k+1)-d}` (lines 465--502): `discreteSALOptError`,
    `discreteSALOptError_zero`, `discreteSALOptError_succ`, `discreteSALObj`,
    `IsDiscreteSALSequence`, `discreteSAL_residual_antitone`, `exists_discreteSAL_step_minimizer`
  - "$1 + l$" hybrid MGDL--SAL model (lines 509--513): `hybridSALHidden`, `hybridSALAtom`,
    `memLp_hybridSALAtom`, `hybridSALAtomLp`, `hybridSALGradeFnLp`, `hybridSALOptErrorLp`,
    `IsHybridMGDLAndSAL`, `IsHybridMGDLAndSAL.mem_dnnHypothesisSet`,
    `exists_hybrid_sal_continuation`
- Section 5 (lines 665--952):
  - `\eqref{cN^P_j}`, `\eqref{ff^P_j}`, `\eqref{representation_of_ff}` (lines 672--695):
    `salHidden_eq_dnnHiddenLayer`, `salGradeFnPt_succ_eq_dnnHiddenLayer`, `sal_representation_pt`,
    `sal_representation_lp`, `sal_representation_ae`
  - `Lemma \ref{cN_k-inL2}` (lines 716--724): `salHiddenLp`, `coeFn_salHiddenLp`, `lemma_cNk_in_L2`
  - `\eqref{step(k+1)-G2}` & `Theorem \ref{Theorem-error-Pooling}` (lines 745--783):
    `salGradeFnLp_eq_starProjection`, `inner_salOptErrorLp_succ_salGradeFnLp_eq_zero`,
    `sal_pythagorean_step`, `sal_gradeFn_eq_zero_iff_norm_optError_eq`,
    `sal_norm_optError_succ_le`, `sal_norm_optError_antitone`, `sal_exists_limit_norm_optError`,
    `sal_gradeFn_eq_zero_or_norm_optError_lt`, `sal_norm_optError_eq_of_hidden_eq_zero`,
    `theorem_error_pooling`
  - `Theorem \ref{Theorem-error-Pooling3}` (lines 858--874): `sal_k_term_pythagorean`,
    `sal_summable_norm_sq_gradeFn`, `sal_parseval_identity`, `sal_tendsto_sum_gradeFn`,
    `theorem_error_pooling3`
  - `Theorem \ref{Theorem-error-Pooling2}` & shifted activation (lines 928--951):
    `sal_square_terminates_of_gradeFn_eq_zero`, `theorem_error_pooling2`, `shiftedAct`,
    `shiftedAct_zero`

## Formalization Notes

1. Section 4, line 645 (following `\eqref{Orthogonal-expansion}`): distinct grade increments need
   not be mutually orthogonal; disproved with $\langle f_1, f_2 \rangle = \frac{1}{138} \ne 0$ in
   `erratum_gradeFn_not_mutually_orthogonal`.
2. Section 5, `Lemma \ref{cN_k-inL2}` (line 718): omits domain boundedness/measurability and
   activation measurability; disproved on $\mathbb{D} = \mathbb{R}$ in
   `erratum_hidden_not_in_L2_on_unbounded_domain`.
-/

public section

namespace Papers.arxiv_2305_07996

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace Matrix

private theorem affineMap_add_left {m n : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin n) ℝ)
    (v₁ v₂ : Euclid m) (x : Euclid n) :
    affineMap (M₁ + M₂) (v₁ + v₂) x = affineMap M₁ v₁ x + affineMap M₂ v₂ x := by
  ext i
  simp only [WithLp.ofLp_add, Pi.add_apply, affineMap_apply, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]
  ring

private theorem affineMap_smul_left {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Euclid m) (x : Euclid n) :
    affineMap (c • M) (c • v) x = c • affineMap M v x := by
  ext i
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, affineMap_apply, Matrix.smul_apply,
    mul_add, Finset.mul_sum]
  exact congrArg (· + c * v.ofLp i) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private theorem affineMap_zero_zero {m n : ℕ} (x : Euclid n) :
    affineMap (0 : Matrix (Fin m) (Fin n) ℝ) (0 : Euclid m) x = 0 := by
  ext i; simp [affineMap_apply]

/-! ### Discrete SAL Model -/

/-- Sample-indexed optimal residual $\mathbf{e}_k^*(j) := \mathbf{y}_j -
\overline{\mathbf{f}}_k(\mathbf{x}_j)$ after $k$ grades of discrete square-matrix SAL. -/
noncomputable def discreteSALOptError {N s t : ℕ} (xData : Fin N → Euclid s)
    (yData : Fin N → Euclid t) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ)
    (b : ∀ _k : ℕ, Euclid t) (k : ℕ) (j : Fin N) : Euclid t :=
  yData j - salSuperpositionPt (m := fun r ↦ if r = 0 then s else t) t σ W b k (xData j)

/-- Definitional equation for `discreteSALOptError`. -/
theorem discreteSALOptError_def {N s t : ℕ} (xData : Fin N → Euclid s)
    (yData : Fin N → Euclid t) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ)
    (b : ∀ _k : ℕ, Euclid t) (k : ℕ) (j : Fin N) :
    discreteSALOptError xData yData σ W b k j =
      yData j -
        salSuperpositionPt (m := fun r ↦ if r = 0 then s else t) t σ W b k (xData j) := by rfl

/-- Base case $k = 0$ of `discreteSALOptError`: $\mathbf{e}_0^*(j) = \mathbf{y}_j$. -/
@[simp, grind =]
theorem discreteSALOptError_zero {N s t : ℕ} (xData : Fin N → Euclid s)
    (yData : Fin N → Euclid t) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ)
    (b : ∀ _k : ℕ, Euclid t) (j : Fin N) :
    discreteSALOptError xData yData σ W b 0 j = yData j := by
  let m : ℕ → ℕ := fun r ↦ if r = 0 then s else t
  have hsup := salSuperpositionPt_def (m := m) t σ (fun r ↦ W r) (fun r ↦ b r) 0 (xData j)
  rw [discreteSALOptError_def]; exact (congrArg (yData j - ·) hsup).trans (by simp)

/-- Recursive step of `discreteSALOptError`: $\mathbf{e}_{k+1}^*(j) = \mathbf{e}_k^*(j) -
\mathbf{f}_{k+1}(\mathbf{x}_j)$. -/
@[simp, grind =]
theorem discreteSALOptError_succ {N s t : ℕ} (xData : Fin N → Euclid s)
    (yData : Fin N → Euclid t) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ)
    (b : ∀ _k : ℕ, Euclid t) (k : ℕ) (j : Fin N) :
    discreteSALOptError xData yData σ W b (k + 1) j =
      discreteSALOptError xData yData σ W b k j -
        salGradeFnPt (m := fun r ↦ if r = 0 then s else t) t σ W b (k + 1) (xData j) := by
  let m : ℕ → ℕ := fun r ↦ if r = 0 then s else t
  have h1 := salSuperpositionPt_def (m := m) t σ (fun r ↦ W r) (fun r ↦ b r) (k + 1) (xData j)
  have h2 := salSuperpositionPt_def (m := m) t σ (fun r ↦ W r) (fun r ↦ b r) k (xData j)
  rw [discreteSALOptError_def, discreteSALOptError_def]
  change yData j - salSuperpositionPt (m := m) t σ (fun r ↦ W r) (fun r ↦ b r) (k + 1) (xData j) =
    yData j - salSuperpositionPt (m := m) t σ (fun r ↦ W r) (fun r ↦ b r) k (xData j) -
      salGradeFnPt (m := m) t σ (fun r ↦ W r) (fun r ↦ b r) (k + 1) (xData j)
  rw [h1, h2, Finset.sum_range_succ, sub_add_eq_sub_sub]

/-- Discrete grade-$(k + 1)$ empirical least-squares objective on $N$ sample pairs. -/
noncomputable def discreteSALObj {N s t : ℕ} (xData : Fin N → Euclid s)
    (yData : Fin N → Euclid t) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ)
    (b : ∀ _k : ℕ, Euclid t) (k : ℕ)
    (M : Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ) (v : Euclid t) : ℝ :=
  ∑ j : Fin N,
    ‖discreteSALOptError xData yData σ W b k j -
      affineMap M v (salHidden (m := fun r ↦ if r = 0 then s else t) σ W b k (xData j))‖ ^ 2

/-- Definitional equation for `discreteSALObj`. -/
theorem discreteSALObj_def {N s t : ℕ} (xData : Fin N → Euclid s)
    (yData : Fin N → Euclid t) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ)
    (b : ∀ _k : ℕ, Euclid t) (k : ℕ)
    (M : Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ) (v : Euclid t) :
    discreteSALObj xData yData σ W b k M v =
      ∑ j : Fin N,
        ‖discreteSALOptError xData yData σ W b k j -
          affineMap M v
            (salHidden (m := fun r ↦ if r = 0 then s else t) σ W b k (xData j))‖ ^ 2 := by rfl

/-- Discrete square-matrix SAL optimality condition across all grades $k \ge 0$. -/
def IsDiscreteSALSequence {N s t : ℕ} (xData : Fin N → Euclid s) (yData : Fin N → Euclid t)
    (σ : ℝ → ℝ) (W : ∀ k : ℕ, Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ)
    (b : ∀ _k : ℕ, Euclid t) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ) (v : Euclid t),
    discreteSALObj xData yData σ W b k (W k) (b k) ≤ discreteSALObj xData yData σ W b k M v

/-- Unfolding characterization of `IsDiscreteSALSequence`. -/
theorem isDiscreteSALSequence_iff {N s t : ℕ} (xData : Fin N → Euclid s)
    (yData : Fin N → Euclid t) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ)
    (b : ∀ _k : ℕ, Euclid t) :
    IsDiscreteSALSequence xData yData σ W b ↔
      ∀ (k : ℕ) (M : Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ) (v : Euclid t),
        discreteSALObj xData yData σ W b k (W k) (b k) ≤
          discreteSALObj xData yData σ W b k M v := by rfl

/-- Monotone non-increase of the discrete SAL residual sum of squares across grades. -/
theorem discreteSAL_residual_antitone {N s t : ℕ} (xData : Fin N → Euclid s)
    (yData : Fin N → Euclid t) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ)
    (b : ∀ _k : ℕ, Euclid t) (hdisc : IsDiscreteSALSequence xData yData σ W b) (k : ℕ) :
    discreteSALObj xData yData σ W b (k + 1) (W (k + 1)) (b (k + 1)) ≤
      discreteSALObj xData yData σ W b k (W k) (b k) := by
  refine (hdisc (k + 1) 0 0).trans (le_of_eq ?_)
  let m : ℕ → ℕ := fun r ↦ if r = 0 then s else t
  rw [discreteSALObj_def, discreteSALObj_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hg := congrFun (salGradeFnPt_succ (m := m) t σ (fun r ↦ W r) (fun r ↦ b r) k) (xData j)
  have hatom := salAtom_def (m := m) t σ (fun r ↦ W r) (fun r ↦ b r) k (W k) (b k) (xData j)
  have hpool : avgPoolTo t (m (k + 1))
      (affineMap (W k) (b k) (salHidden (m := m) σ (fun r ↦ W r) (fun r ↦ b r) k (xData j))) =
      affineMap (W k) (b k) (salHidden (m := m) σ W b k (xData j)) :=
    congrArg (fun f : Euclid t →L[ℝ] Euclid t ↦
      f (affineMap (W k) (b k) (salHidden (m := m) σ W b k (xData j)))) (avgPoolTo_self t)
  rw [affineMap_zero_zero, sub_zero, discreteSALOptError_succ]
  exact congrArg (fun z ↦ ‖discreteSALOptError xData yData σ W b k j - z‖ ^ 2)
    (hg.trans (hatom.trans hpool))

/-- Unconditional existence of an optimal affine parameter pair $(\mathbf{W}^*, \mathbf{b}^*)$
minimizing `discreteSALObj` at grade $k + 1$ for any discrete dataset. -/
theorem exists_discreteSAL_step_minimizer {N s t : ℕ} (xData : Fin N → Euclid s)
    (yData : Fin N → Euclid t) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ)
    (b : ∀ _k : ℕ, Euclid t) (k : ℕ) :
    ∃ (Wstar : Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ) (bstar : Euclid t),
      ∀ (M : Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ) (v : Euclid t),
        discreteSALObj xData yData σ W b k Wstar bstar ≤
          discreteSALObj xData yData σ W b k M v := by
  let d : ℕ := if k = 0 then s else t
  let E := PiLp 2 (fun _ : Fin N ↦ Euclid t)
  let feat : Fin N → Euclid d := fun j ↦
    salHidden (m := fun r ↦ if r = 0 then s else t) σ W b k (xData j)
  let L : (Matrix (Fin t) (Fin d) ℝ × Euclid t) →ₗ[ℝ] E :=
    { toFun := fun p ↦ WithLp.toLp 2 (fun j : Fin N ↦ affineMap p.1 p.2 (feat j))
      map_add' := fun p q ↦ by
        ext j i
        change (affineMap (p.1 + q.1) (p.2 + q.2) (feat j)).ofLp i =
          (affineMap p.1 p.2 (feat j) + affineMap q.1 q.2 (feat j)).ofLp i
        rw [affineMap_add_left]
      map_smul' := fun c p ↦ by
        ext j i
        change (affineMap (c • p.1) (c • p.2) (feat j)).ofLp i =
          (c • affineMap p.1 p.2 (feat j)).ofLp i
        rw [affineMap_smul_left] }
  let K : Submodule ℝ E := LinearMap.range L
  have : CompleteSpace K := K.isClosed_of_finiteDimensional.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let r : E := WithLp.toLp 2 (fun j : Fin N ↦ discreteSALOptError xData yData σ W b k j)
  let p : E := K.starProjection r
  have hp_mem : p ∈ K := K.starProjection_apply_mem r
  obtain ⟨⟨Wstar, bstar⟩, hwb⟩ := LinearMap.mem_range.mp hp_mem
  have hobj : ∀ (M : Matrix (Fin t) (Fin d) ℝ) (v : Euclid t),
      discreteSALObj xData yData σ W b k M v = ‖r - L (M, v)‖ ^ 2 := fun M v ↦ by
    rw [discreteSALObj_def, PiLp.norm_sq_eq_of_L2]; rfl
  refine ⟨Wstar, bstar, fun M v ↦ ?_⟩
  rw [hobj Wstar bstar, hobj M v, hwb]
  have hortho : inner ℝ (r - p) (p - L (M, v)) = 0 :=
    K.starProjection_inner_eq_zero r (p - L (M, v))
      (K.sub_mem hp_mem (LinearMap.mem_range_self L (M, v)))
  rw [show r - L (M, v) = (r - p) + (p - L (M, v)) from (sub_add_sub_cancel r p _).symm,
    norm_add_sq_real, hortho]
  nlinarith [norm_nonneg (p - L (M, v))]

/-! ### Unrolled DNN Representation -/

/-- Equivalence between the $j$-th SAL hidden network $\mathcal{N}_j^P$ and the consecutive
hidden-layer composition $\bigodot_{i=1}^j \sigma(\mathbf{W}_i^* \cdot + \mathbf{b}_i^*)$. -/
theorem salHidden_eq_dnnHiddenLayer {m : ℕ → ℕ} (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (j : ℕ) (x : Euclid (m 0)) :
    salHidden σ W b j x = dnnHiddenLayer σ W b j x := by
  induction j with
  | zero => rw [salHidden_zero, dnnHiddenLayer_zero]
  | succ j ih => rw [salHidden_succ, dnnHiddenLayer_succ, ih]

/-- Unrolled formula
$\mathbf{f}_{j+1}^P(\mathbf{x}) = \mathcal{P}_{\mu_{j+1}}\bigl(\mathbf{W}_{j+1}^*
\bigodot_{i=1}^j \sigma(\mathbf{W}_i^* \cdot + \mathbf{b}_i^*)(\mathbf{x}) +
\mathbf{b}_{j+1}^*\bigr)$ for the $(j + 1)$-st SAL grade function. -/
theorem salGradeFnPt_succ_eq_dnnHiddenLayer {m : ℕ → ℕ} (t : ℕ) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (j : ℕ) (x : Euclid (m 0)) :
    salGradeFnPt t σ W b (j + 1) x =
      avgPoolTo t (m (j + 1)) (affineMap (W j) (b j) (dnnHiddenLayer σ W b j x)) := by
  rw [salGradeFnPt_succ, salAtom_def, salHidden_eq_dnnHiddenLayer]

/-- Pointwise unrolled DNN representation for SAL with average pooling. -/
theorem sal_representation_pt {m : ℕ → ℕ} {t : ℕ} (f : Euclid (m 0) → Euclid t) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) (x : Euclid (m 0)) :
    f x =
      (∑ j ∈ Finset.range k,
        avgPoolTo t (m (j + 1)) (affineMap (W j) (b j) (dnnHiddenLayer σ W b j x))) +
      salOptErrorPt f σ W b k x := by
  simp only [salOptErrorPt_def, salSuperpositionPt_def, salGradeFnPt_succ_eq_dnnHiddenLayer,
    add_sub_cancel]

/-- Unrolled DNN representation in $L_2(\mathbb{D}, \mathbb{R}^t)$ for SAL with average pooling. -/
theorem sal_representation_lp {m : ℕ → ℕ} {𝔻 : Set (Euclid (m 0))}
    (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
    {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
    {t : ℕ} (f : DomainL2 (m 0) t 𝔻)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    f = (∑ j ∈ Finset.range k, salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b j (W j) (b j)) +
      salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k := by
  simpa only [salGradeFnLp_succ] using sal_expansion_lp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k

/-- Almost-everywhere unrolled DNN identity on $\mathbb{D}$ for SAL with average pooling. -/
theorem sal_representation_ae {m : ℕ → ℕ} {𝔻 : Set (Euclid (m 0))}
    (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
    {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
    {t : ℕ} (f : DomainL2 (m 0) t 𝔻)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    ∀ᵐ x ∂(volume.restrict 𝔻),
      (f : Euclid (m 0) → Euclid t) x =
        (∑ j ∈ Finset.range k,
          avgPoolTo t (m (j + 1)) (affineMap (W j) (b j) (dnnHiddenLayer σ W b j x))) +
        (salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k : Euclid (m 0) → Euclid t) x := by
  have hsum_ae : ∀ᵐ x ∂(volume.restrict 𝔻),
      ((∑ j ∈ Finset.range k, salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b j (W j) (b j) :
        DomainL2 (m 0) t 𝔻) : Euclid (m 0) → Euclid t) x =
      ∑ j ∈ Finset.range k,
        avgPoolTo t (m (j + 1)) (affineMap (W j) (b j) (dnnHiddenLayer σ W b j x)) := by
    induction k with
    | zero =>
      filter_upwards [Lp.coeFn_zero (Euclid t) 2 (volume.restrict 𝔻)] with x hx
      rw [Finset.sum_range_zero, hx, Pi.zero_apply, Finset.sum_range_zero]
    | succ k ih =>
      filter_upwards [ih,
        Lp.coeFn_add
          (∑ j ∈ Finset.range k, salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b j (W j) (b j))
          (salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k (W k) (b k)),
        coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k (W k) (b k)] with x hih hadd hatom
      rw [Finset.sum_range_succ, hadd, Pi.add_apply, hih, hatom, salAtom_def,
        salHidden_eq_dnnHiddenLayer, Finset.sum_range_succ]
  have hrep := sal_representation_lp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k
  filter_upwards [hsum_ae,
    Lp.coeFn_add
      (∑ j ∈ Finset.range k, salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b j (W j) (b j))
      (salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k)] with x hs ha
  conv_lhs => rw [hrep]
  rw [ha, Pi.add_apply, hs]

/-! ### $1 + l$ Hybrid MGDL--SAL Model -/

/-- Hidden-layer feature map $\mathcal{N}_{r+1} : \mathbb{R}^s \to \mathbb{R}^t$ at SAL
continuation stage $r$ (overall grade $r + 2$) of the $1 + l$ hybrid MGDL--SAL model, stacked on
top of $\mathcal{N}_1(\mathbf{x}) := \mathrm{step}_1.\mathrm{eval}\,\sigma(\mathbf{x})$. -/
noncomputable def hybridSALHidden {s t : ℕ} (σ : ℝ → ℝ) (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t)
    (r : ℕ) (x : Euclid s) : Euclid t :=
  salHidden (m := fun _ ↦ t) σ W b r (step₁.eval σ x)

/-- Definitional equation for `hybridSALHidden`. -/
theorem hybridSALHidden_def {s t : ℕ} (σ : ℝ → ℝ) (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t)
    (r : ℕ) (x : Euclid s) :
    hybridSALHidden σ step₁ W b r x =
      salHidden (m := fun _ ↦ t) σ W b r (step₁.eval σ x) := by rfl

/-- Base case $r = 0$ of `hybridSALHidden`. -/
@[simp, grind =]
theorem hybridSALHidden_zero {s t : ℕ} (σ : ℝ → ℝ) (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t) (x : Euclid s) :
    hybridSALHidden σ step₁ W b 0 x = step₁.eval σ x := by
  rw [hybridSALHidden_def, salHidden_zero]

/-- Recursive step of `hybridSALHidden`. -/
@[simp, grind =]
theorem hybridSALHidden_succ {s t : ℕ} (σ : ℝ → ℝ) (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t)
    (r : ℕ) (x : Euclid s) :
    hybridSALHidden σ step₁ W b (r + 1) x =
      vecAct σ (affineMap (W r) (b r) (hybridSALHidden σ step₁ W b r x)) := by
  rw [hybridSALHidden_def, hybridSALHidden_def, salHidden_succ]

/-- Candidate affine atom $\mathbf{x} \mapsto \mathbf{M}\mathcal{N}_{r+1}(\mathbf{x}) +
\mathbf{v}$ at SAL continuation stage $r$ of the $1 + l$ hybrid MGDL--SAL model. -/
noncomputable def hybridSALAtom {s t : ℕ} (σ : ℝ → ℝ) (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t) (r : ℕ)
    (M : Matrix (Fin t) (Fin t) ℝ) (v : Euclid t) (x : Euclid s) : Euclid t :=
  affineMap M v (hybridSALHidden σ step₁ W b r x)

/-- Definitional equation for `hybridSALAtom`. -/
theorem hybridSALAtom_def {s t : ℕ} (σ : ℝ → ℝ) (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t) (r : ℕ)
    (M : Matrix (Fin t) (Fin t) ℝ) (v : Euclid t) (x : Euclid s) :
    hybridSALAtom σ step₁ W b r M v x = affineMap M v (hybridSALHidden σ step₁ W b r x) := by rfl

private theorem norm_euclid_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (x : Euclid d₂) :
    ‖(WithLp.toLp 2 fun j : Fin d₁ ↦ x.ofLp (Fin.cast h j) : Euclid d₁)‖ = ‖x‖ := by
  subst h; rfl

private theorem measurable_mgdlGradeStep_eval {s t : ℕ} {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (step₁ : MGDLGradeStep s t) : Measurable (step₁.eval σ) := by
  have hcastIn : Measurable (fun x : Euclid s ↦
      (WithLp.toLp 2 fun j : Fin (step₁.widths 0) ↦
        x.ofLp (Fin.cast step₁.width_zero j) : Euclid (step₁.widths 0))) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      PiLp.continuous_apply 2 _ (Fin.cast step₁.width_zero j))).measurable
  have hcastOut : Measurable (fun z : Euclid (step₁.widths (step₁.depth + 1)) ↦
      (WithLp.toLp 2 fun i : Fin t ↦ z.ofLp (Fin.cast step₁.width_last.symm i) : Euclid t)) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      PiLp.continuous_apply 2 _ (Fin.cast step₁.width_last.symm i))).measurable
  have heq : step₁.eval σ = fun x : Euclid s ↦
      (WithLp.toLp 2 fun i : Fin t ↦
        (affineMap (step₁.weights step₁.depth) (step₁.biases step₁.depth)
          (salHidden σ step₁.weights step₁.biases step₁.depth
            (WithLp.toLp 2 fun j : Fin (step₁.widths 0) ↦
              x.ofLp (Fin.cast step₁.width_zero j)))).ofLp
          (Fin.cast step₁.width_last.symm i)) := by
    ext x i; rw [MGDLGradeStep.eval_def]; simp only [dnnEval_def, ← salHidden_eq_dnnHiddenLayer]
  rw [heq]
  exact hcastOut.comp ((measurable_affineMap _ _).comp
    ((measurable_salHidden hσ_meas _ _ _).comp hcastIn))

private theorem exists_bound_mgdlGradeStep_eval_on {s t : ℕ} {𝔻 : Set (Euclid s)}
    (h𝔻_bdd : Bornology.IsBounded 𝔻) {σ : ℝ → ℝ} (hσ_bdd : IsLocallyBoundedReal σ)
    (step₁ : MGDLGradeStep s t) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ 𝔻, ‖step₁.eval σ x‖ ≤ C := by
  let castIn : Euclid s → Euclid (step₁.widths 0) := fun x ↦
    WithLp.toLp 2 fun j : Fin (step₁.widths 0) ↦ x.ofLp (Fin.cast step₁.width_zero j)
  obtain ⟨R, hR⟩ := h𝔻_bdd.subset_closedBall 0
  have hcast_bdd : Bornology.IsBounded (castIn '' 𝔻) := by
    refine (Metric.isBounded_closedBall (x := (0 : Euclid (step₁.widths 0))) (r := R)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_euclid_cast step₁.width_zero x]
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  obtain ⟨Ch, _, hCh⟩ :=
    exists_bound_salHidden_on hcast_bdd hσ_bdd step₁.weights step₁.biases step₁.depth
  let Wsum : ℝ :=
    ∑ i : Fin (step₁.widths (step₁.depth + 1)),
      ∑ j : Fin (step₁.widths step₁.depth), |step₁.weights step₁.depth i j|
  have hWsum : 0 ≤ Wsum :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨Wsum * Ch + ‖step₁.biases step₁.depth‖, by positivity, fun x hx ↦ ?_⟩
  rw [MGDLGradeStep.eval_def, norm_euclid_cast step₁.width_last.symm, dnnEval_def,
    ← salHidden_eq_dnnHiddenLayer]
  exact (norm_affineMap_le _ _ _).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hCh (castIn x) ⟨x, hx, rfl⟩) hWsum) _)

section HybridSalLp

variable {s t : ℕ} {𝔻 : Set (Euclid s)}
  (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
  {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
include h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd

/-- Square-integrability of `hybridSALAtom` on a bounded measurable domain $\mathbb{D}$. -/
theorem memLp_hybridSALAtom (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t) (r : ℕ)
    (M : Matrix (Fin t) (Fin t) ℝ) (v : Euclid t) :
    MemLp (hybridSALAtom σ step₁ W b r M v) 2 (volume.restrict 𝔻) := by
  obtain ⟨Ce, _, hCe⟩ := exists_bound_mgdlGradeStep_eval_on h𝔻_bdd hσ_bdd step₁
  have himg_bdd : Bornology.IsBounded (step₁.eval σ '' 𝔻) := by
    refine (Metric.isBounded_closedBall (x := (0 : Euclid t)) (r := Ce)).subset ?_
    rintro _ ⟨x, hx, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hCe x hx
  obtain ⟨Cr, _, hCr⟩ := exists_bound_salHidden_on (m := fun _ ↦ t) himg_bdd hσ_bdd W b r
  have hmeas : Measurable (hybridSALAtom σ step₁ W b r M v) :=
    (measurable_affineMap M v).comp ((measurable_salHidden (m := fun _ ↦ t) hσ_meas W b r).comp
      (measurable_mgdlGradeStep_eval hσ_meas step₁))
  refine memLp_domainL2_of_bounded_measurable h𝔻_meas h𝔻_bdd hmeas
    (C := (∑ i : Fin t, ∑ j : Fin t, |M i j|) * Cr + ‖v‖) fun x hx ↦ ?_
  rw [hybridSALAtom_def, hybridSALHidden_def]
  refine (norm_affineMap_le M v _).trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_left (hCr (step₁.eval σ x) ⟨x, hx, rfl⟩)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Element of $L_2(\mathbb{D}, \mathbb{R}^t)$ corresponding to `hybridSALAtom`. -/
noncomputable def hybridSALAtomLp (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t) (r : ℕ)
    (M : Matrix (Fin t) (Fin t) ℝ) (v : Euclid t) : DomainL2 s t 𝔻 :=
  (memLp_hybridSALAtom h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r M v).toLp _

/-- Almost-everywhere pointwise representative of `hybridSALAtomLp`. -/
theorem coeFn_hybridSALAtomLp (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t) (r : ℕ)
    (M : Matrix (Fin t) (Fin t) ℝ) (v : Euclid t) :
    ⇑(hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r M v) =ᵐ[volume.restrict 𝔻]
      hybridSALAtom σ step₁ W b r M v := by exact MemLp.coeFn_toLp _

/-- SAL continuation grade increment in $L_2(\mathbb{D}, \mathbb{R}^t)$ for the $1 + l$ hybrid
MGDL--SAL model (zero at $0$ and $\mathbf{W}_{r+2}^* \mathcal{N}_{r+1} + \mathbf{b}_{r+2}^*$ at
$r + 1$). -/
noncomputable def hybridSALGradeFnLp (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t) : ℕ → DomainL2 s t 𝔻
  | 0 => 0
  | r + 1 => hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r (W r) (b r)

/-- Base case $r = 0$ of `hybridSALGradeFnLp`. -/
@[simp, grind =]
theorem hybridSALGradeFnLp_zero (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t) :
    hybridSALGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b 0 = 0 := by rfl

/-- Recursive step of `hybridSALGradeFnLp`. -/
@[simp, grind =]
theorem hybridSALGradeFnLp_succ (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t) (r : ℕ) :
    hybridSALGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b (r + 1) =
      hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r (W r) (b r) := by rfl

/-- Optimal residual $\mathbf{e}_{r+1}^* \in L_2(\mathbb{D}, \mathbb{R}^t)$ after $r$ SAL
continuation stages in the $1 + l$ hybrid MGDL--SAL model, starting from $\mathbf{f} -
\mathbf{f}_1$ at $r = 0$. -/
noncomputable def hybridSALOptErrorLp (f f₁ : DomainL2 s t 𝔻) (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t) (r : ℕ) :
    DomainL2 s t 𝔻 :=
  (f - f₁) - ∑ j ∈ Finset.range r,
    hybridSALGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b (j + 1)

/-- Definitional equation for `hybridSALOptErrorLp`. -/
theorem hybridSALOptErrorLp_def (f f₁ : DomainL2 s t 𝔻) (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t) (r : ℕ) :
    hybridSALOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ step₁ W b r =
      (f - f₁) - ∑ j ∈ Finset.range r,
        hybridSALGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b (j + 1) := by rfl

/-- Base case $r = 0$ of `hybridSALOptErrorLp`: $\mathbf{e}_1^* = \mathbf{f} - \mathbf{f}_1$. -/
@[simp, grind =]
theorem hybridSALOptErrorLp_zero (f f₁ : DomainL2 s t 𝔻) (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t) :
    hybridSALOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ step₁ W b 0 = f - f₁ := by
  rw [hybridSALOptErrorLp_def, Finset.sum_range_zero, sub_zero]

/-- Recursive step of `hybridSALOptErrorLp`. -/
@[simp, grind =]
theorem hybridSALOptErrorLp_succ (f f₁ : DomainL2 s t 𝔻) (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t) (r : ℕ) :
    hybridSALOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ step₁ W b (r + 1) =
      hybridSALOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ step₁ W b r -
        hybridSALGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b (r + 1) := by
  rw [hybridSALOptErrorLp_def, hybridSALOptErrorLp_def, Finset.sum_range_succ, sub_add_eq_sub_sub]

/-- The $1 + l$ hybrid MGDL--SAL model: Grade 1 learns a shallow network `step₁` of depth $k_1$
representing $\mathbf{f}_1$ that minimizes $\|\mathbf{f} - \mathbf{g}\|^2$ over
`dnnHypothesisSet 𝔻 σ k₁`, and grades $r + 2$ ($r \ge 0$) stack optimal $t \times t$ SAL layers
on top of $\mathcal{N}_1(\mathbf{x}) = \mathrm{step}_1.\mathrm{eval}\,\sigma(\mathbf{x})$. -/
def IsHybridMGDLAndSAL (f f₁ : DomainL2 s t 𝔻) (k₁ : ℕ) (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t) : Prop :=
  step₁.depth = k₁ ∧
  (∀ᵐ x ∂(volume.restrict 𝔻), (f₁ : Euclid s → Euclid t) x = step₁.eval σ x) ∧
  (∀ g ∈ dnnHypothesisSet 𝔻 σ k₁, ‖f - f₁‖ ^ 2 ≤ ‖f - g‖ ^ 2) ∧
  ∀ (r : ℕ) (M : Matrix (Fin t) (Fin t) ℝ) (v : Euclid t),
    ‖hybridSALOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ step₁ W b r -
        hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r (W r) (b r)‖ ^ 2 ≤
      ‖hybridSALOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ step₁ W b r -
        hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r M v‖ ^ 2

/-- Unfolding characterization of `IsHybridMGDLAndSAL`. -/
theorem isHybridMGDLAndSAL_iff (f f₁ : DomainL2 s t 𝔻) (k₁ : ℕ) (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t) :
    IsHybridMGDLAndSAL h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ k₁ step₁ W b ↔
      step₁.depth = k₁ ∧
      (∀ᵐ x ∂(volume.restrict 𝔻), (f₁ : Euclid s → Euclid t) x = step₁.eval σ x) ∧
      (∀ g ∈ dnnHypothesisSet 𝔻 σ k₁, ‖f - f₁‖ ^ 2 ≤ ‖f - g‖ ^ 2) ∧
      ∀ (r : ℕ) (M : Matrix (Fin t) (Fin t) ℝ) (v : Euclid t),
        ‖hybridSALOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ step₁ W b r -
            hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r (W r) (b r)‖ ^ 2 ≤
          ‖hybridSALOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ step₁ W b r -
            hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r M v‖ ^ 2 := by rfl

private theorem exists_hybrid_sal_step_minimizer (step₁ : MGDLGradeStep s t)
    (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t)
    (r : ℕ) (err : DomainL2 s t 𝔻) :
    ∃ (Wstar : Matrix (Fin t) (Fin t) ℝ) (bstar : Euclid t),
      ∀ (M : Matrix (Fin t) (Fin t) ℝ) (v : Euclid t),
        ‖err - hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r Wstar bstar‖ ^ 2 ≤
          ‖err - hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r M v‖ ^ 2 := by
  let L : (Matrix (Fin t) (Fin t) ℝ × Euclid t) →ₗ[ℝ] DomainL2 s t 𝔻 :=
    { toFun := fun p ↦ hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r p.1 p.2
      map_add' := fun p q ↦ by
        rw [Lp.ext_iff]; simp only [Prod.fst_add, Prod.snd_add]
        filter_upwards [
          coeFn_hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r (p.1 + q.1) (p.2 + q.2),
          Lp.coeFn_add (hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r p.1 p.2)
            (hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r q.1 q.2),
          coeFn_hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r p.1 p.2,
          coeFn_hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r q.1 q.2] with
          x hsum hadd hp hq
        rw [hsum, hadd, Pi.add_apply, hp, hq, hybridSALAtom_def, hybridSALAtom_def,
          hybridSALAtom_def, affineMap_add_left]
      map_smul' := fun c p ↦ by
        rw [Lp.ext_iff]; simp only [Prod.smul_fst, Prod.smul_snd]
        filter_upwards [
          coeFn_hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r (c • p.1) (c • p.2),
          Lp.coeFn_smul c (hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r p.1 p.2),
          coeFn_hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r p.1 p.2] with
          x hsm hsmul hp
        rw [RingHom.id_apply, hsm, hsmul, Pi.smul_apply, hp, hybridSALAtom_def, hybridSALAtom_def,
          affineMap_smul_left] }
  let K : Submodule ℝ (DomainL2 s t 𝔻) := LinearMap.range L
  have : CompleteSpace K := K.isClosed_of_finiteDimensional.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let p : DomainL2 s t 𝔻 := K.starProjection err
  have hp_mem : p ∈ K := K.starProjection_apply_mem err
  obtain ⟨⟨Wstar, bstar⟩, hwb⟩ := LinearMap.mem_range.mp hp_mem
  refine ⟨Wstar, bstar, fun M v ↦ ?_⟩
  change ‖err - L (Wstar, bstar)‖ ^ 2 ≤ ‖err - L (M, v)‖ ^ 2
  rw [hwb]
  have hortho : inner ℝ (err - p) (p - L (M, v)) = 0 :=
    K.starProjection_inner_eq_zero err (p - L (M, v))
      (K.sub_mem hp_mem (LinearMap.mem_range_self L (M, v)))
  rw [show err - L (M, v) = (err - p) + (p - L (M, v)) from (sub_add_sub_cancel err p _).symm,
    norm_add_sq_real, hortho]
  nlinarith [norm_nonneg (p - L (M, v))]

private noncomputable def hybridSALParamsSeq (f f₁ : DomainL2 s t 𝔻)
    (step₁ : MGDLGradeStep s t) : ℕ → (ℕ → Matrix (Fin t) (Fin t) ℝ) × (ℕ → Euclid t)
  | 0 => (0, 0)
  | r + 1 =>
    let prev := hybridSALParamsSeq f f₁ step₁ r
    let hex := exists_hybrid_sal_step_minimizer h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ prev.1 prev.2 r
      (hybridSALOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ step₁ prev.1 prev.2 r)
    (Function.update prev.1 r (Classical.choose hex),
     Function.update prev.2 r (Classical.choose (Classical.choose_spec hex)))

/-- Unconditional existence of an infinite optimal SAL continuation sequence `(W, b)` for any
Grade-1 shallow network `step₁` and any `f, f₁ ∈ L_2(\mathbb{D}, \mathbb{R}^t)`. -/
theorem exists_hybrid_sal_continuation (f f₁ : DomainL2 s t 𝔻) (step₁ : MGDLGradeStep s t) :
    ∃ (W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ) (b : ∀ _r : ℕ, Euclid t),
      ∀ (r : ℕ) (M : Matrix (Fin t) (Fin t) ℝ) (v : Euclid t),
        ‖hybridSALOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ step₁ W b r -
            hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r (W r) (b r)‖ ^ 2 ≤
          ‖hybridSALOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ step₁ W b r -
            hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W b r M v‖ ^ 2 := by
  let seq := hybridSALParamsSeq h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ step₁
  let W : ℕ → Matrix (Fin t) (Fin t) ℝ := fun r ↦ (seq (r + 1)).1 r
  let b : ℕ → Euclid t := fun r ↦ (seq (r + 1)).2 r
  have hstab : ∀ j n : ℕ, j < n → (seq n).1 j = W j ∧ (seq n).2 j = b j := fun j n hjn ↦ by
    induction n, hjn using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ n _ ih =>
      exact ⟨(Function.update_of_ne (by omega) _ _).trans ih.1,
        (Function.update_of_ne (by omega) _ _).trans ih.2⟩
  have hhid_eq : ∀ {W₁ W₂ : ℕ → Matrix (Fin t) (Fin t) ℝ} {b₁ b₂ : ℕ → Euclid t} (r : ℕ),
      (∀ j < r, W₁ j = W₂ j) → (∀ j < r, b₁ j = b₂ j) →
      hybridSALHidden σ step₁ W₁ b₁ r = hybridSALHidden σ step₁ W₂ b₂ r := by
    intro W₁ W₂ b₁ b₂ r hW hb
    induction r with
    | zero => funext x; rw [hybridSALHidden_zero, hybridSALHidden_zero]
    | succ r ih =>
      funext x; rw [hybridSALHidden_succ, hybridSALHidden_succ,
        ih (fun j hj ↦ hW j (by omega)) (fun j hj ↦ hb j (by omega)), hW r (by omega),
        hb r (by omega)]
  have hatom_eq : ∀ {W₁ W₂ : ℕ → Matrix (Fin t) (Fin t) ℝ} {b₁ b₂ : ℕ → Euclid t} (r : ℕ),
      (∀ j < r, W₁ j = W₂ j) → (∀ j < r, b₁ j = b₂ j) →
      ∀ M' v', hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W₁ b₁ r M' v' =
        hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W₂ b₂ r M' v' := by
    intro W₁ W₂ b₁ b₂ r hW hb M' v'; rw [Lp.ext_iff]
    filter_upwards [coeFn_hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W₁ b₁ r M' v',
      coeFn_hybridSALAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁ W₂ b₂ r M' v'] with x hx₁ hx₂
    rw [hx₁, hx₂, hybridSALAtom_def, hybridSALAtom_def, hhid_eq r hW hb]
  have herr_eq : ∀ {W₁ W₂ : ℕ → Matrix (Fin t) (Fin t) ℝ} {b₁ b₂ : ℕ → Euclid t} (r : ℕ),
      (∀ j < r, W₁ j = W₂ j) → (∀ j < r, b₁ j = b₂ j) →
      hybridSALOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ step₁ W₁ b₁ r =
        hybridSALOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ step₁ W₂ b₂ r := by
    intro W₁ W₂ b₁ b₂ r hW hb
    induction r with
    | zero => rw [hybridSALOptErrorLp_zero, hybridSALOptErrorLp_zero]
    | succ r ih =>
      rw [hybridSALOptErrorLp_succ, hybridSALOptErrorLp_succ,
        ih (fun j hj ↦ hW j (by omega)) (fun j hj ↦ hb j (by omega)),
        hybridSALGradeFnLp_succ, hybridSALGradeFnLp_succ,
        hatom_eq r (fun j hj ↦ hW j (by omega)) (fun j hj ↦ hb j (by omega)),
        hW r (by omega), hb r (by omega)]
  refine ⟨W, b, fun r M v ↦ ?_⟩
  have hpW : ∀ j < r, (seq r).1 j = W j := fun j hj ↦ (hstab j r hj).1
  have hpb : ∀ j < r, (seq r).2 j = b j := fun j hj ↦ (hstab j r hj).2
  let hex := exists_hybrid_sal_step_minimizer h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd step₁
    (seq r).1 (seq r).2 r
    (hybridSALOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ step₁ (seq r).1 (seq r).2 r)
  have hWr : W r = Classical.choose hex := Function.update_self r _ (seq r).1
  have hbr : b r = Classical.choose (Classical.choose_spec hex) :=
    Function.update_self r _ (seq r).2
  rw [← herr_eq r hpW hpb, ← hatom_eq r hpW hpb, ← hatom_eq r hpW hpb, hWr, hbr]
  exact Classical.choose_spec (Classical.choose_spec hex) M v

end HybridSalLp

/-- In any $1 + l$ hybrid MGDL--SAL configuration, $\mathbf{f}_1 \in$ `dnnHypothesisSet 𝔻 σ k₁`. -/
theorem IsHybridMGDLAndSAL.mem_dnnHypothesisSet {s t : ℕ} {𝔻 : Set (Euclid s)}
    {h𝔻_meas : MeasurableSet 𝔻} {h𝔻_bdd : Bornology.IsBounded 𝔻}
    {σ : ℝ → ℝ} {hσ_meas : Measurable σ} {hσ_bdd : IsLocallyBoundedReal σ}
    {f f₁ : DomainL2 s t 𝔻} {k₁ : ℕ} {step₁ : MGDLGradeStep s t}
    {W : ∀ _r : ℕ, Matrix (Fin t) (Fin t) ℝ} {b : ∀ _r : ℕ, Euclid t}
    (h : IsHybridMGDLAndSAL h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f f₁ k₁ step₁ W b) :
    f₁ ∈ dnnHypothesisSet 𝔻 σ k₁ := by
  obtain ⟨rfl, hae, _, _⟩ := h
  rw [mem_dnnHypothesisSet_iff]
  refine ⟨step₁.widths, step₁.width_zero, step₁.width_last, step₁.weights, step₁.biases, ?_⟩
  filter_upwards [hae] with x hx; rw [hx, MGDLGradeStep.eval_def]

/-! ### Hidden-Layer Square-Integrability and Orthogonal Projection -/

section SalAnalysis

variable {m : ℕ → ℕ} {𝔻 : Set (Euclid (m 0))}
  (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
  {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
include h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd

/-- Element of $L_2(\mathbb{D}, \mathbb{R}^{m_k})$ representing the $k$-th SAL hidden network
$\mathcal{N}_k^P$. -/
noncomputable def salHiddenLp (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) : DomainL2 (m 0) (m k) 𝔻 :=
  (memLp_salHidden h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd W b k).toLp _

/-- Almost-everywhere pointwise representative of `salHiddenLp`. -/
theorem coeFn_salHiddenLp (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    ⇑(salHiddenLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd W b k) =ᵐ[volume.restrict 𝔻]
      salHidden σ W b k := by exact MemLp.coeFn_toLp _

/-- Square-integrability of hidden features and pooled affine atoms, together with equality of the
$L_2$ atom family and `salPoolSubspace`. -/
theorem lemma_cNk_in_L2 (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    MemLp (salHidden σ W b k) 2 (volume.restrict 𝔻) ∧
      (∀ (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1))),
        MemLp (salAtom t σ W b k M v) 2 (volume.restrict 𝔻)) ∧
      {g : DomainL2 (m 0) t 𝔻 |
        ∃ (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1))),
          ⇑g =ᵐ[volume.restrict 𝔻] salAtom t σ W b k M v} =
        (salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k : Set (DomainL2 (m 0) t 𝔻)) := by
  refine ⟨memLp_salHidden h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd W b k,
    memLp_salAtom h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k, Set.ext fun g ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe,
    mem_salPoolSubspace_iff h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k g]
  exact ⟨fun ⟨M, v, hae⟩ ↦ ⟨M, v, Lp.ext_iff.mpr
      ((coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v).trans hae.symm)⟩,
    fun ⟨M, v, h⟩ ↦ ⟨M, v, h ▸ coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v⟩⟩

/-- Orthogonal projection characterization: for any SAL sequence, $\mathbf{f}_{k+1}^P$ equals the
orthogonal projection of $\mathbf{e}_k^{P*}$ onto $\mathcal{A}_{k+1}^P$. -/
theorem salGradeFnLp_eq_starProjection {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ}
    {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b) (k : ℕ) :
    salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) =
      (salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k).starProjection
        (salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k) :=
  ((eq_starProjection_iff_forall_norm_sq_le h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k
    (salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k)
    (salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1))
    (salGradeFnLp_mem_salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k)).mpr
      ((isSALSequence_iff h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b).mp hsal k)).symm

/-- Orthogonality $\langle \mathbf{e}_{k+1}^{P*}, \mathbf{f}_{k+1}^P \rangle = 0$ of the
grade-$(k + 1)$ optimal error and the grade-$(k + 1)$ SAL approximation. -/
theorem inner_salOptErrorLp_succ_salGradeFnLp_eq_zero {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ}
    {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b) (k : ℕ) :
    inner ℝ (salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1))
      (salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1)) = 0 := by
  let K := salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k
  let e := salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k
  rw [salOptErrorLp_succ, salGradeFnLp_eq_starProjection h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal k]
  exact K.starProjection_inner_eq_zero e (K.starProjection e) (K.starProjection_apply_mem e)

/-! ### Pythagorean Identity and Residual Error Monotonicity -/

/-- One-step Pythagorean identity $\|\mathbf{e}_k^{P*}\|^2 = \|\mathbf{e}_{k+1}^{P*}\|^2 +
\|\mathbf{f}_{k+1}^P\|^2$ for all $k \ge 0$. -/
theorem sal_pythagorean_step {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ}
    {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b) (k : ℕ) :
    ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖ ^ 2 =
      ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1)‖ ^ 2 +
        ‖salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1)‖ ^ 2 := by
  conv_lhs => rw [show salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k =
      salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1) +
        salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) by
    rw [salOptErrorLp_succ, sub_add_cancel]]
  rw [norm_add_sq_real,
    inner_salOptErrorLp_succ_salGradeFnLp_eq_zero h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal k]
  ring

/-- Characterization of zero grade increments: $\mathbf{f}_{k+1}^P = \mathbf{0}$ if and only if
$\|\mathbf{e}_{k+1}^{P*}\| = \|\mathbf{e}_k^{P*}\|$. -/
theorem sal_gradeFn_eq_zero_iff_norm_optError_eq {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ}
    {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b) (k : ℕ) :
    salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) = 0 ↔
      ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1)‖ =
        ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖ := by
  have hpyth := sal_pythagorean_step h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal k
  refine ⟨fun hf0 ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hpyth, hf0]; simp),
    fun hnorm ↦ ?_⟩
  have hnorm_sq : ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1)‖ ^ 2 =
      ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖ ^ 2 := by rw [hnorm]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [hpyth, hnorm_sq]))

/-- Stepwise residual norm monotonicity $\|\mathbf{e}_{k+1}^{P*}\| \le \|\mathbf{e}_k^{P*}\|$. -/
theorem sal_norm_optError_succ_le {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ}
    {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b) (k : ℕ) :
    ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1)‖ ≤
      ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖ := by
  have hpyth := sal_pythagorean_step h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal k
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  nlinarith [sq_nonneg ‖salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1)‖]

/-- Antitonicity of the optimal residual norm sequence $k \mapsto \|\mathbf{e}_k^{P*}\|$. -/
theorem sal_norm_optError_antitone {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ}
    {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b) :
    Antitone (fun k : ℕ ↦ ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖) :=
  antitone_nat_of_succ_le (sal_norm_optError_succ_le h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal)

/-- Convergence of the optimal residual norms $\|\mathbf{e}_k^{P*}\|$, $k \in \mathbb{N}$, to a
nonnegative limit $L \ge 0$. -/
theorem sal_exists_limit_norm_optError {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ}
    {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun k : ℕ ↦ ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖)
        atTop (𝓝 L) := by
  let seq : ℕ → ℝ := fun k ↦ ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖
  exact ⟨⨅ k, seq k, le_ciInf fun _ ↦ norm_nonneg _,
    tendsto_atTop_ciInf (sal_norm_optError_antitone h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal)
      ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩⟩

/-- Dichotomy at each grade $k \ge 0$: either $\mathbf{f}_{k+1}^P = \mathbf{0}$ or
$\|\mathbf{e}_{k+1}^{P*}\| < \|\mathbf{e}_k^{P*}\|$. -/
theorem sal_gradeFn_eq_zero_or_norm_optError_lt {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ}
    {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b) (k : ℕ) :
    salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) = 0 ∨
      ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1)‖ <
        ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖ := by
  by_cases hf0 : salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) = 0
  · exact Or.inl hf0
  · exact Or.inr (lt_of_le_of_ne
      (sal_norm_optError_succ_le h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal k) fun heq ↦
        hf0 ((sal_gradeFn_eq_zero_iff_norm_optError_eq
          h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal k).mpr heq))

/-- Stagnation upon vanishing hidden features: if $\mathcal{N}_k^P = \mathbf{0}$ almost everywhere
on $\mathbb{D}$ for some $k \ge 1$ with $m_k \ge t$, then
$\|\mathbf{e}_{k+1}^{P*}\| = \|\mathbf{e}_k^{P*}\|$. -/
theorem sal_norm_optError_eq_of_hidden_eq_zero {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ} {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b) {k : ℕ} (hk : 1 ≤ k) (hmk : t ≤ m k)
    (hhidden : salHidden σ W b k =ᵐ[volume.restrict 𝔻] 0) :
    ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1)‖ =
      ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let y : Euclid t := avgPoolTo t (m (j + 2)) (b (j + 1))
  obtain ⟨bTilde, hbTilde⟩ := avgPoolTo_surjective_of_le hmk y
  have hgrade2_eq : salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 2) =
      salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1) 0 (b (j + 1)) := by
    rw [salGradeFnLp_succ, Lp.ext_iff]
    filter_upwards [coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1) (W (j + 1))
        (b (j + 1)),
      coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1) 0 (b (j + 1)), hhidden] with
      x hx₁ hx₂ hh
    rw [hx₁, hx₂, salAtom_def, salAtom_def, hh, Pi.zero_apply]
    congr 1; ext i; simp [affineMap_apply]
  have hatom_shift : salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b j (W j) (b j + bTilde) =
      salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1) +
        salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 2) := by
    rw [hgrade2_eq, salGradeFnLp_succ, Lp.ext_iff]
    filter_upwards [coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b j (W j) (b j + bTilde),
      Lp.coeFn_add (salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b j (W j) (b j))
        (salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1) 0 (b (j + 1))),
      coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b j (W j) (b j),
      coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1) 0 (b (j + 1))] with x
        hshift hadd h1 h2
    rw [hshift, hadd, Pi.add_apply, h1, h2]
    have haff : affineMap (W j) (b j + bTilde) (salHidden σ W b j x) =
        affineMap (W j) (b j) (salHidden σ W b j x) + bTilde := by
      ext i; simp [affineMap_apply, add_assoc]
    have hzero_atom : salAtom t σ W b (j + 1) 0 (b (j + 1)) x = y := by
      rw [salAtom_def]; congr 1; ext i; simp [affineMap_apply]
    rw [salAtom_def, haff, map_add, hbTilde, salAtom_def, hzero_atom]
  have herr_shift : salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (j + 2) =
      salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b j -
        salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b j (W j) (b j + bTilde) := by
    rw [salOptErrorLp_succ, salOptErrorLp_succ, hatom_shift, sub_add_eq_sub_sub]
  have hmin := (isSALSequence_iff h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b).mp hsal j (W j)
    (b j + bTilde)
  rw [← salOptErrorLp_succ, ← herr_shift] at hmin
  exact le_antisymm (sal_norm_optError_succ_le h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal (j + 1))
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hmin)

/-- Combined optimal-error theorem for SAL with average pooling: Pythagorean identity and
zero-increment characterization, residual monotonicity and convergence, strict-decrease dichotomy,
and vanishing-feature stagnation. -/
theorem theorem_error_pooling {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ} {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b) (hm : ∀ k : ℕ, 1 ≤ k → t ≤ m k) :
    (∀ k : ℕ, ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖ ^ 2 =
        ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1)‖ ^ 2 +
          ‖salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1)‖ ^ 2 ∧
      (salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) = 0 ↔
        ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1)‖ =
          ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖)) ∧
    ((∀ k : ℕ, ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1)‖ ≤
        ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖) ∧
      ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun k : ℕ ↦ ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖)
        atTop (𝓝 L)) ∧
    (∀ k : ℕ, salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) = 0 ∨
      ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1)‖ <
        ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖) ∧
    (∀ k : ℕ, 1 ≤ k → salHidden σ W b k =ᵐ[volume.restrict 𝔻] 0 →
      ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1)‖ =
        ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖) :=
  ⟨fun k ↦ ⟨sal_pythagorean_step h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal k,
      sal_gradeFn_eq_zero_iff_norm_optError_eq h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal k⟩,
    ⟨sal_norm_optError_succ_le h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal,
      sal_exists_limit_norm_optError h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal⟩,
    sal_gradeFn_eq_zero_or_norm_optError_lt h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal,
    fun k hk hh ↦ sal_norm_optError_eq_of_hidden_eq_zero h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal
      hk (hm k hk) hh⟩

/-! ### Parseval Identity and $L_2$ Series Expansion -/

/-- Finite-grade $k$-term Pythagorean energy decomposition
$\|\mathbf{f}\|^2 = \sum_{j=1}^k \|\mathbf{f}_j^P\|^2 + \|\mathbf{e}_k^{P*}\|^2$. -/
theorem sal_k_term_pythagorean {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ} {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b) (k : ℕ) :
    ‖f‖ ^ 2 =
      (∑ j ∈ Finset.range k, ‖salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1)‖ ^ 2) +
        ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc,
      add_comm (‖salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1)‖ ^ 2),
      ← sal_pythagorean_step h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal k, ← ih]

/-- Bessel-type summability $\sum_{j=1}^\infty \|\mathbf{f}_j^P\|^2 \le \|\mathbf{f}\|^2$ for SAL
grade increments. -/
theorem sal_summable_norm_sq_gradeFn {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ} {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b) :
    Summable (fun j : ℕ ↦ ‖salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1)‖ ^ 2) ∧
      (∑' j : ℕ, ‖salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1)‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  have hle : ∀ k : ℕ,
      (∑ j ∈ Finset.range k, ‖salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1)‖ ^ 2) ≤
        ‖f‖ ^ 2 := fun k ↦ by
    have hpyth := sal_k_term_pythagorean h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal k
    nlinarith [sq_nonneg ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖]
  have hsum := summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hle
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hle⟩

/-- Parseval identity $\|\mathbf{f}\|^2 = \sum_{j=1}^\infty \|\mathbf{f}_j^P\|^2$ under
$\|\mathbf{e}_k^{P*}\| \to 0$. -/
theorem sal_parseval_identity {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ} {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b)
    (hconv : Tendsto (fun k : ℕ ↦ ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖)
      atTop (𝓝 0)) :
    ‖f‖ ^ 2 = ∑' j : ℕ, ‖salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1)‖ ^ 2 := by
  obtain ⟨hsum, _⟩ := sal_summable_norm_sq_gradeFn h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal
  have ht2 : Tendsto (fun k : ℕ ↦ ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖ ^ 2)
      atTop (𝓝 (0 ^ 2)) := hconv.pow 2
  rw [zero_pow (by norm_num)] at ht2
  have ht := hsum.hasSum.tendsto_sum_nat.add ht2
  rw [add_zero, show (fun k : ℕ ↦
      (∑ j ∈ Finset.range k, ‖salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1)‖ ^ 2) +
        ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖ ^ 2) = fun _ ↦ ‖f‖ ^ 2 from
    funext fun k ↦ (sal_k_term_pythagorean h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal k).symm] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- Convergence of partial sums $\sum_{j=1}^k \mathbf{f}_j^P \to \mathbf{f}$ in
$L_2(\mathbb{D}, \mathbb{R}^t)$ under $\|\mathbf{e}_k^{P*}\| \to 0$. -/
theorem sal_tendsto_sum_gradeFn {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ} {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hconv : Tendsto (fun k : ℕ ↦ ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖)
      atTop (𝓝 0)) :
    Tendsto
      (fun k : ℕ ↦ ∑ j ∈ Finset.range k, salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1))
      atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, show (fun k : ℕ ↦
      ‖(∑ j ∈ Finset.range k, salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1)) - f‖) =
      fun k : ℕ ↦ ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖ from funext fun k ↦ by
    rw [← salSuperpositionLp_def, ← norm_neg, neg_sub, salOptErrorLp_def]]
  exact hconv

/-- Combined Parseval and $L_2$-expansion theorem for SAL with average pooling. -/
theorem theorem_error_pooling3 {t : ℕ} {f : DomainL2 (m 0) t 𝔻}
    {W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ} {b : ∀ k : ℕ, Euclid (m (k + 1))}
    (hsal : IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b) :
    (∀ k : ℕ, ‖f‖ ^ 2 =
      (∑ j ∈ Finset.range k, ‖salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1)‖ ^ 2) +
        ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖ ^ 2) ∧
    (Tendsto (fun k : ℕ ↦ ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖) atTop (𝓝 0) →
      ‖f‖ ^ 2 = (∑' j : ℕ, ‖salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1)‖ ^ 2) ∧
      Tendsto (fun k : ℕ ↦
        ∑ j ∈ Finset.range k, salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1))
        atTop (𝓝 f)) :=
  ⟨sal_k_term_pythagorean h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal,
    fun hconv ↦ ⟨sal_parseval_identity h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal hconv,
      sal_tendsto_sum_gradeFn h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hconv⟩⟩

end SalAnalysis

/-! ### Finite Termination or Strict Error Decay Without Pooling -/

/-- Termination propagation for square-matrix SAL without pooling: if $\sigma(0) = 0$ and
$\mathbf{f}_k = \mathbf{0}$ for some $k \ge 1$, then $\mathbf{f}_n = \mathbf{0}$ and
$\mathbf{e}_n^* = \mathbf{e}_k^*$ for all $n \ge k$. -/
theorem sal_square_terminates_of_gradeFn_eq_zero {s t : ℕ} {𝔻 : Set (Euclid s)}
    (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
    {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ) (hσ0 : σ 0 = 0)
    {f : DomainL2 s t 𝔻} {W : ∀ k : ℕ, Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ}
    {b : ∀ _k : ℕ, Euclid t} (hsq : IsSquareSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b)
    {k : ℕ} (hk : 1 ≤ k)
    (hfk : salGradeFnLp (m := fun j ↦ if j = 0 then s else t)
      h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k = 0) :
    ∀ n : ℕ, k ≤ n →
      salGradeFnLp (m := fun j ↦ if j = 0 then s else t)
        h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b n = 0 ∧
      salOptErrorLp (m := fun j ↦ if j = 0 then s else t)
        h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b n =
        salOptErrorLp (m := fun j ↦ if j = 0 then s else t)
          h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k := by
  let m : ℕ → ℕ := fun j ↦ if j = 0 then s else t
  let W' : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ := fun k ↦ W k
  let b' : ∀ k : ℕ, Euclid (m (k + 1)) := fun k ↦ b k
  have hsal : IsSALSequence (m := m) h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W' b' :=
    (isSquareSALSequence_iff_isSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b).mp hsq
  have hfk' : salGradeFnLp (m := m) h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W' b' k = 0 := hfk
  change ∀ n : ℕ, k ≤ n → salGradeFnLp (m := m) h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W' b' n = 0 ∧
    salOptErrorLp (m := m) h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W' b' n =
      salOptErrorLp (m := m) h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W' b' k
  have hstep : ∀ r : ℕ, 1 ≤ r →
      salGradeFnLp (m := m) h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W' b' r = 0 →
      salGradeFnLp (m := m) h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W' b' (r + 1) = 0 := by
    intro r hr hfr
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hae0 : salGradeFnPt (m := m) t σ W' b' (j + 1) =ᵐ[volume.restrict 𝔻] 0 := by
      have h1 := coeFn_salAtomLp (m := m) h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W' b' j (W' j) (b' j)
      rw [← salGradeFnLp_succ, hfr] at h1
      filter_upwards [h1, Lp.coeFn_zero (Euclid t) 2 (volume.restrict 𝔻)] with x hx1 hx2
      rw [salGradeFnPt_succ, ← hx1, hx2, Pi.zero_apply]
    have hhidden0 : salHidden (m := m) σ W' b' (j + 1) =ᵐ[volume.restrict 𝔻] 0 := by
      filter_upwards [hae0] with x hx
      have hpool : avgPoolTo t (m (j + 1)) = ContinuousLinearMap.id ℝ (Euclid t) := avgPoolTo_self t
      rw [salGradeFnPt_succ, salAtom_def, hpool] at hx
      have hx' : affineMap (W' j) (b' j) (salHidden (m := m) σ W' b' j x) = 0 := hx
      rw [salHidden_succ, hx', vecAct_zero_of_map_zero hσ0 (m (j + 1)), Pi.zero_apply]
    exact (sal_gradeFn_eq_zero_iff_norm_optError_eq (m := m)
      h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal (j + 1)).mpr
      (sal_norm_optError_eq_of_hidden_eq_zero (m := m)
        h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal (by omega : 1 ≤ j + 1) (by simp [m]) hhidden0)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨hfk', rfl⟩
  | succ n hkn ih =>
    have hfn1 := hstep n (le_trans hk hkn) ih.1
    exact ⟨hfn1, by rw [salOptErrorLp_succ, hfn1, sub_zero, ih.2]⟩

/-- Finite termination or strict residual-norm decay $\|\mathbf{e}_{k+1}^*\| < \|\mathbf{e}_k^*\|$
for all $k \ge 0$ in square-matrix SAL without pooling when $\sigma(0) = 0$. -/
theorem theorem_error_pooling2 {s t : ℕ} {𝔻 : Set (Euclid s)}
    (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
    {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ) (hσ0 : σ 0 = 0)
    {f : DomainL2 s t 𝔻} {W : ∀ k : ℕ, Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ}
    {b : ∀ _k : ℕ, Euclid t} (hsq : IsSquareSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b) :
    (∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℕ, k ≤ n →
      salGradeFnLp (m := fun j ↦ if j = 0 then s else t)
        h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b n = 0 ∧
      salOptErrorLp (m := fun j ↦ if j = 0 then s else t)
        h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b n =
        salOptErrorLp (m := fun j ↦ if j = 0 then s else t)
          h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k) ∨
    ((∀ k : ℕ, ‖salOptErrorLp (m := fun j ↦ if j = 0 then s else t)
        h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1)‖ <
      ‖salOptErrorLp (m := fun j ↦ if j = 0 then s else t)
        h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖) ∧
      ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun k : ℕ ↦
        ‖salOptErrorLp (m := fun j ↦ if j = 0 then s else t)
          h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k‖) atTop (𝓝 L)) := by
  let m : ℕ → ℕ := fun j ↦ if j = 0 then s else t
  have hsal : IsSALSequence (m := m) h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b :=
    (isSquareSALSequence_iff_isSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b).mp hsq
  by_cases hterm : ∃ k : ℕ, 1 ≤ k ∧
      salGradeFnLp (m := m) h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k = 0
  · obtain ⟨k, hk, hfk⟩ := hterm
    exact Or.inl ⟨k, hk, sal_square_terminates_of_gradeFn_eq_zero
      h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hσ0 hsq hk hfk⟩
  · refine Or.inr ⟨fun k ↦ (sal_gradeFn_eq_zero_or_norm_optError_lt (m := m)
      h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal k).resolve_left fun h0 ↦ hterm ⟨k + 1, by omega, h0⟩,
      sal_exists_limit_norm_optError (m := m) h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hsal⟩

/-- Origin-centered activation $\tilde{\sigma}(x) := \sigma(x) - \sigma(0)$. -/
def shiftedAct (σ : ℝ → ℝ) (x : ℝ) : ℝ := σ x - σ 0

/-- Evaluation of `shiftedAct`. -/
@[simp, grind =]
theorem shiftedAct_apply (σ : ℝ → ℝ) (x : ℝ) : shiftedAct σ x = σ x - σ 0 := by rfl

/-- Every origin-centered activation $\tilde{\sigma}$ vanishes at $0$: $\tilde{\sigma}(0) = 0$. -/
theorem shiftedAct_zero (σ : ℝ → ℝ) : shiftedAct σ 0 = 0 := by simp

/-! ### Counterexamples for Source Statement Discrepancies -/

/-- Closed unit interval $[0, 1] \subseteq \mathbb{R}^1$ used in one-dimensional counterexamples. -/
def unitInterval1 : Set (Euclid 1) := {x : Euclid 1 | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Membership characterization for `unitInterval1`. -/
@[simp, grind =]
theorem mem_unitInterval1_iff (x : Euclid 1) :
    x ∈ unitInterval1 ↔ x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Borel measurability of `unitInterval1`. -/
theorem measurableSet_unitInterval1 : MeasurableSet unitInterval1 := by
  rw [show unitInterval1 = (fun x : Euclid 1 ↦ x.ofLp 0) ⁻¹' Set.Icc (0 : ℝ) 1 by ext x; simp]
  exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable isClosed_Icc.measurableSet

/-- Metric boundedness of `unitInterval1`. -/
theorem isBounded_unitInterval1 : Bornology.IsBounded unitInterval1 := by
  refine (Metric.isBounded_closedBall (x := (0 : Euclid 1)) (r := 1)).subset fun x hx ↦ ?_
  rw [mem_unitInterval1_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
    Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
  exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩

private theorem setIntegral_unitInterval1_eq (g : ℝ → ℝ) :
    ∫ x in unitInterval1, g (x.ofLp 0) = ∫ t in (0 : ℝ)..1, g t := by
  have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
  have hemb1 := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding
  have hpre1 : (WithLp.toLp 2 : (Fin 1 → ℝ) → Euclid 1) ⁻¹' unitInterval1 =
      Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) := by ext y; simp [Pi.le_def]
  rw [← hmp1.setIntegral_preimage_emb hemb1 (fun x : Euclid 1 ↦ g (x.ofLp 0)) unitInterval1]
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp, hpre1]
  have hmp2 := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  have hemb2 := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
  have hpre2 : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹'
      (Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)) = Set.Icc (0 : ℝ) 1 := by
    ext t; simp [Pi.le_def]
  have heq2 := hmp2.setIntegral_preimage_emb hemb2
    (fun y : Fin 1 → ℝ ↦ g (MeasurableEquiv.funUnique (Fin 1) ℝ y))
    (Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1))
  simp only [MeasurableEquiv.apply_symm_apply, MeasurableEquiv.funUnique_apply, hpre2] at heq2
  rw [show (default : Fin 1) = 0 from rfl] at heq2
  have heq3 : ∫ (x : Fin 1 → ℝ) in Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1), g (x 0) =
      ∫ t in Set.Icc (0 : ℝ) 1, g t := heq2.symm
  rw [heq3, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

private theorem integral_quartic_01 (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    ∫ t in (0 : ℝ)..1, (a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t ^ 1 + a₀) =
      a₄ / 5 + a₃ / 4 + a₂ / 3 + a₁ / 2 + a₀ := by
  have hi (g : ℝ → ℝ) (hg : Continuous g) : IntervalIntegrable g volume 0 1 :=
    hg.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) intervalIntegrable_const,
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow, integral_pow, intervalIntegral.integral_const]
  norm_num; ring

/-- Non-orthogonality of distinct SAL grade increments: for $s = t = 1$, $\mathbb{D} = [0, 1]$,
$\sigma(z) = z^2$, and $f(x) = x^2$, the canonical SAL sequence produces $f_1(x) = x -
\frac{1}{6}$ and $f_2(x) = \frac{3}{23}\bigl((x - \frac{1}{6})^2 - \frac{7}{36}\bigr)$, with
$\langle f_1, f_2 \rangle = \frac{1}{138} \ne 0$. -/
theorem erratum_gradeFn_not_mutually_orthogonal :
    let hσm : Measurable (fun z : ℝ ↦ z ^ 2) := by fun_prop
    let hσb : IsLocallyBoundedReal (fun z : ℝ ↦ z ^ 2) :=
      Continuous.isLocallyBoundedReal (by fun_prop)
    ∃ (f : DomainL2 1 1 unitInterval1)
      (W : ∀ _k : ℕ, Matrix (Fin 1) (Fin 1) ℝ) (b : ∀ _k : ℕ, Euclid 1),
      IsSALSequence (m := fun _ ↦ 1) measurableSet_unitInterval1 isBounded_unitInterval1
        hσm hσb f W b ∧
      inner ℝ
        (salGradeFnLp (m := fun _ ↦ 1) measurableSet_unitInterval1 isBounded_unitInterval1
          hσm hσb 1 W b 1)
        (salGradeFnLp (m := fun _ ↦ 1) measurableSet_unitInterval1 isBounded_unitInterval1
          hσm hσb 1 W b 2) = 1 / 138 ∧
      inner ℝ
        (salGradeFnLp (m := fun _ ↦ 1) measurableSet_unitInterval1 isBounded_unitInterval1
          hσm hσb 1 W b 1)
        (salGradeFnLp (m := fun _ ↦ 1) measurableSet_unitInterval1 isBounded_unitInterval1
          hσm hσb 1 W b 2) ≠ 0 := by
  intro hσm hσb
  let uM := measurableSet_unitInterval1
  let uB := isBounded_unitInterval1
  let σ : ℝ → ℝ := fun z ↦ z ^ 2
  have hf_mem : MemLp (fun x : Euclid 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (x.ofLp 0) ^ 2)
      2 (volume.restrict unitInterval1) :=
    memLp_domainL2_of_bounded_measurable uM uB (by fun_prop) (C := 1) fun x hx ↦ by
      rw [mem_unitInterval1_iff] at hx
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
        Real.sqrt_sq (abs_nonneg _), abs_sq]
      nlinarith [hx.1, hx.2]
  let f : DomainL2 1 1 unitInterval1 := hf_mem.toLp _
  let W := canonicalSALWeights (m := fun _ ↦ 1) uM uB hσm hσb f
  let b := canonicalSALBiases (m := fun _ ↦ 1) uM uB hσm hσb f
  have hsal := canonicalSALParams_isSALSequence (m := fun _ ↦ 1) uM uB hσm hσb f
  let g₁ := salAtomLp (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 0
    (Matrix.of fun _ _ ↦ (1 : ℝ)) (WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 / 6 : ℝ))
  have hg₁_ae : ⇑g₁ =ᵐ[volume.restrict unitInterval1]
      fun x : Euclid 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x.ofLp 0 - 1 / 6 := by
    filter_upwards [coeFn_salAtomLp (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 0
      (Matrix.of fun _ _ ↦ (1 : ℝ)) (WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 / 6 : ℝ))] with x hx
    change (g₁ : Euclid 1 → Euclid 1) x = _ at hx
    rw [hx, salAtom_def, avgPoolTo_self]
    ext i; fin_cases i
    simp [ContinuousLinearMap.id_apply, affineMap_apply, Matrix.of_apply, salHidden_zero]; ring
  have hf1_eq : salGradeFnLp (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 1 = g₁ := by
    rw [salGradeFnLp_eq_starProjection (m := fun _ ↦ 1) uM uB hσm hσb hsal 0, salOptErrorLp_zero]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (salAtomLp_mem_salPoolSubspace (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 0 _ _) fun w hw ↦ ?_
    obtain ⟨M, v, rfl⟩ := (mem_salPoolSubspace_iff (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 0 w).mp hw
    rw [inner_domainL2_eq_sum_integral, Fin.sum_univ_one]
    have hae : (fun x : Euclid 1 ↦
        (((f - g₁ : DomainL2 1 1 unitInterval1) : Euclid 1 → Euclid 1) x).ofLp 0 *
          ((salAtomLp (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 0 M v :
            Euclid 1 → Euclid 1) x).ofLp 0) =ᵐ[volume.restrict unitInterval1]
        fun x : Euclid 1 ↦ 0 * (x.ofLp 0) ^ 4 + M 0 0 * (x.ofLp 0) ^ 3 +
          (v.ofLp 0 - M 0 0) * (x.ofLp 0) ^ 2 + ((1 / 6 : ℝ) * M 0 0 - v.ofLp 0) * (x.ofLp 0) ^ 1 +
          (1 / 6 : ℝ) * v.ofLp 0 := by
      filter_upwards [Lp.coeFn_sub f g₁, MemLp.coeFn_toLp hf_mem, hg₁_ae,
        coeFn_salAtomLp (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 0 M v] with x hsub hfx hg1x hatom
      have hatom' : (salAtomLp (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 0 M v : Euclid 1 → Euclid 1) x =
          salAtom (m := fun _ ↦ 1) 1 σ W b 0 M v x := hatom
      rw [hsub, Pi.sub_apply, hfx, hg1x, hatom', salAtom_def, avgPoolTo_self]
      simp [ContinuousLinearMap.id_apply, affineMap_apply, salHidden_zero]; ring
    rw [integral_congr_ae hae, setIntegral_unitInterval1_eq (fun t : ℝ ↦
        0 * t ^ 4 + M 0 0 * t ^ 3 + (v.ofLp 0 - M 0 0) * t ^ 2 +
          ((1 / 6 : ℝ) * M 0 0 - v.ofLp 0) * t ^ 1 + (1 / 6 : ℝ) * v.ofLp 0),
      integral_quartic_01]; ring
  have hhid1_ae : salHidden (m := fun _ ↦ 1) σ W b 1 =ᵐ[volume.restrict unitInterval1]
      fun x : Euclid 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (x.ofLp 0 - 1 / 6) ^ 2 := by
    have h1 := coeFn_salAtomLp (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 0 (W 0) (b 0)
    rw [← salGradeFnLp_succ, hf1_eq] at h1
    filter_upwards [h1, hg₁_ae] with x hx1 hg1x
    have hx1' : (g₁ : Euclid 1 → Euclid 1) x = salAtom (m := fun _ ↦ 1) 1 σ W b 0 (W 0) (b 0) x :=
      hx1
    rw [salAtom_def, avgPoolTo_self, ContinuousLinearMap.id_apply, salHidden_zero] at hx1'
    rw [salHidden_succ, salHidden_zero, ← hx1', hg1x]
    ext i; fin_cases i; simp [vecAct_apply, σ]
  let u := salAtomLp (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 1
    (Matrix.of fun _ _ ↦ (1 : ℝ)) (WithLp.toLp 2 fun _ : Fin 1 ↦ (-7 / 36 : ℝ))
  have hu_ae : ⇑u =ᵐ[volume.restrict unitInterval1]
      fun x : Euclid 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (x.ofLp 0 - 1 / 6) ^ 2 - 7 / 36 := by
    filter_upwards [coeFn_salAtomLp (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 1
        (Matrix.of fun _ _ ↦ (1 : ℝ)) (WithLp.toLp 2 fun _ : Fin 1 ↦ (-7 / 36 : ℝ)),
      hhid1_ae] with x hx hh
    change (u : Euclid 1 → Euclid 1) x = _ at hx
    rw [hx, salAtom_def, avgPoolTo_self, ContinuousLinearMap.id_apply, hh]
    ext i; fin_cases i; simp [affineMap_apply, Matrix.of_apply]; ring
  let g₂ : DomainL2 1 1 unitInterval1 := (3 / 23 : ℝ) • u
  have hg₂_mem : g₂ ∈ salPoolSubspace (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 1 :=
    Submodule.smul_mem _ _
      (salAtomLp_mem_salPoolSubspace (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 1 _ _)
  have hf2_eq : salGradeFnLp (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 2 = g₂ := by
    rw [salGradeFnLp_eq_starProjection (m := fun _ ↦ 1) uM uB hσm hσb hsal 1,
      salOptErrorLp_succ, salOptErrorLp_zero, hf1_eq]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hg₂_mem fun w hw ↦ ?_
    obtain ⟨M, v, rfl⟩ := (mem_salPoolSubspace_iff (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 1 w).mp hw
    rw [inner_domainL2_eq_sum_integral, Fin.sum_univ_one]
    have hae : (fun x : Euclid 1 ↦
        ((((f - g₁) - g₂ : DomainL2 1 1 unitInterval1) : Euclid 1 → Euclid 1) x).ofLp 0 *
          ((salAtomLp (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 1 M v :
            Euclid 1 → Euclid 1) x).ofLp 0) =ᵐ[volume.restrict unitInterval1]
        fun x : Euclid 1 ↦
          ((20 / 23 : ℝ) * M 0 0) * (x.ofLp 0) ^ 4 + (-(86 / 69 : ℝ) * M 0 0) * (x.ofLp 0) ^ 3 +
            ((110 / 207 : ℝ) * M 0 0 + (20 / 23 : ℝ) * v.ofLp 0) * (x.ofLp 0) ^ 2 +
            (-(37 / 414 : ℝ) * M 0 0 - (22 / 23 : ℝ) * v.ofLp 0) * (x.ofLp 0) ^ 1 +
            ((13 / 2484 : ℝ) * M 0 0 + (13 / 69 : ℝ) * v.ofLp 0) := by
      filter_upwards [Lp.coeFn_sub (f - g₁) g₂, Lp.coeFn_sub f g₁, Lp.coeFn_smul (3 / 23 : ℝ) u,
        MemLp.coeFn_toLp hf_mem, hg₁_ae, hu_ae, hhid1_ae,
        coeFn_salAtomLp (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 1 M v] with
        x hsub2 hsub1 hsmul hfx hg1x hux hh hatom
      have hatom' : (salAtomLp (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 1 M v : Euclid 1 → Euclid 1) x =
          salAtom (m := fun _ ↦ 1) 1 σ W b 1 M v x := hatom
      rw [hsub2, Pi.sub_apply, hsub1, Pi.sub_apply, hsmul, Pi.smul_apply, hfx, hg1x, hux,
        hatom', salAtom_def, avgPoolTo_self, hh]
      simp [ContinuousLinearMap.id_apply, affineMap_apply]; ring
    rw [integral_congr_ae hae, setIntegral_unitInterval1_eq (fun t : ℝ ↦
        ((20 / 23 : ℝ) * M 0 0) * t ^ 4 + (-(86 / 69 : ℝ) * M 0 0) * t ^ 3 +
          ((110 / 207 : ℝ) * M 0 0 + (20 / 23 : ℝ) * v.ofLp 0) * t ^ 2 +
          (-(37 / 414 : ℝ) * M 0 0 - (22 / 23 : ℝ) * v.ofLp 0) * t ^ 1 +
          ((13 / 2484 : ℝ) * M 0 0 + (13 / 69 : ℝ) * v.ofLp 0)),
      integral_quartic_01]; ring
  have hinner_eq : inner ℝ
      (salGradeFnLp (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 1)
      (salGradeFnLp (m := fun _ ↦ 1) uM uB hσm hσb 1 W b 2) = 1 / 138 := by
    rw [hf1_eq, hf2_eq, inner_domainL2_eq_sum_integral, Fin.sum_univ_one]
    have hae : (fun x : Euclid 1 ↦ ((g₁ : Euclid 1 → Euclid 1) x).ofLp 0 *
        ((g₂ : Euclid 1 → Euclid 1) x).ofLp 0) =ᵐ[volume.restrict unitInterval1]
        fun x : Euclid 1 ↦ 0 * (x.ofLp 0) ^ 4 + (3 / 23 : ℝ) * (x.ofLp 0) ^ 3 +
          (-(3 / 46 : ℝ)) * (x.ofLp 0) ^ 2 + (-(1 / 69 : ℝ)) * (x.ofLp 0) ^ 1 + (1 / 276 : ℝ) := by
      filter_upwards [hg₁_ae, Lp.coeFn_smul (3 / 23 : ℝ) u, hu_ae] with x hg1x hsmul hux
      rw [hg1x, hsmul, Pi.smul_apply, hux]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [integral_congr_ae hae, setIntegral_unitInterval1_eq (fun t : ℝ ↦
        0 * t ^ 4 + (3 / 23 : ℝ) * t ^ 3 + (-(3 / 46 : ℝ)) * t ^ 2 +
          (-(1 / 69 : ℝ)) * t ^ 1 + (1 / 276 : ℝ)),
      integral_quartic_01]; norm_num
  exact ⟨f, W, b, hsal, hinner_eq, by rw [hinner_eq]; norm_num⟩

/-- Failure of `Lemma \ref{cN_k-inL2}` on $\mathbb{D} = \mathbb{R}$ ($s = t = 1$): for
$f = 0 \in L_2(\mathbb{R}, \mathbb{R})$ and $\sigma(z) \equiv 1$, $(0, 0)$ is the unique
global Grade-1 SAL minimizer, yet $\mathcal{N}_1^P, (x \mapsto 1) \notin
L_2(\mathbb{R}, \mathbb{R})$. -/
theorem erratum_hidden_not_in_L2_on_unbounded_domain :
    let m : ℕ → ℕ := fun _ ↦ 1
    let σ : ℝ → ℝ := fun _ ↦ 1
    let W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ := fun _ ↦ 0
    let b : ∀ k : ℕ, Euclid (m (k + 1)) := fun _ ↦ 0
    Continuous σ ∧ IsLocallyBoundedReal σ ∧
      (∀ (M : Matrix (Fin 1) (Fin 1) ℝ) (v : Euclid 1),
        eLpNorm (salPoolErrorPt (m := m) (0 : Euclid 1 → Euclid 1) σ W b 0 (W 0) (b 0)) 2
          (volume.restrict (Set.univ : Set (Euclid 1))) ≤
        eLpNorm (salPoolErrorPt (m := m) (0 : Euclid 1 → Euclid 1) σ W b 0 M v) 2
          (volume.restrict (Set.univ : Set (Euclid 1)))) ∧
      (∀ (M : Matrix (Fin 1) (Fin 1) ℝ) (v : Euclid 1),
        eLpNorm (salPoolErrorPt (m := m) (0 : Euclid 1 → Euclid 1) σ W b 0 M v) 2
          (volume.restrict (Set.univ : Set (Euclid 1))) = 0 ↔ M = 0 ∧ v = 0) ∧
      ¬ MemLp (salHidden (m := m) σ W b 1) 2 (volume.restrict (Set.univ : Set (Euclid 1))) ∧
      ¬ MemLp (salAtom (m := m) 1 σ W b 1 (Matrix.of fun _ _ ↦ 1) 0) 2
          (volume.restrict (Set.univ : Set (Euclid 1))) := by
  intro m σ W b
  have herr_eq : ∀ (M : Matrix (Fin 1) (Fin 1) ℝ) (v : Euclid 1),
      salPoolErrorPt (m := m) (0 : Euclid 1 → Euclid 1) σ W b 0 M v =
        fun x : Euclid 1 ↦ - affineMap M v x := fun M v ↦ funext fun x ↦ by
    simp only [salPoolErrorPt_def, salOptErrorPt_def, salSuperpositionPt_def,
      Finset.sum_range_zero, Pi.zero_apply, sub_zero, zero_sub, salAtom_def]
    rw [avgPoolTo_self, ContinuousLinearMap.id_apply, salHidden_zero]
  have hzero_norm : ∀ (M : Matrix (Fin 1) (Fin 1) ℝ) (v : Euclid 1),
      eLpNorm (salPoolErrorPt (m := m) (0 : Euclid 1 → Euclid 1) σ W b 0 M v) 2
        (volume.restrict (Set.univ : Set (Euclid 1))) = 0 ↔ M = 0 ∧ v = 0 := fun M v ↦ by
    rw [herr_eq, Measure.restrict_univ]
    refine ⟨fun h0 ↦ ?_, fun ⟨hM, hv⟩ ↦ by
      rw [hM, hv, show (fun x : Euclid 1 ↦ - affineMap (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (0 : Euclid 1) x) = 0 from funext fun x ↦ by simp [affineMap_zero_zero], eLpNorm_zero]⟩
    have hfun := (Continuous.ae_eq_iff_eq volume (continuous_affineMap M v).neg continuous_zero).mp
      ((eLpNorm_eq_zero_iff (by norm_num : (2 : ENNReal) ≠ 0)).mp h0)
    have hv : v = 0 := by
      ext i; fin_cases i
      simpa [affineMap_apply] using
        congrArg (fun z : Euclid 1 ↦ z.ofLp 0) (neg_eq_zero.mp (congrFun hfun 0))
    refine ⟨?_, hv⟩; ext i j; fin_cases i; fin_cases j
    simpa [affineMap_apply, hv] using congrArg (fun z : Euclid 1 ↦ z.ofLp 0)
      (neg_eq_zero.mp (congrFun hfun (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))))
  let c₁ : Euclid 1 → Euclid 1 := fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have hnot_c1 : ¬ MemLp c₁ 2 (volume.restrict (Set.univ : Set (Euclid 1))) := by
    intro hmem; rw [Measure.restrict_univ] at hmem
    have hint := hmem.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    rw [ENNReal.toReal_ofNat, show (fun x : Euclid 1 ↦ ‖c₁ x‖ ^ (2 : ℝ)) = fun _ ↦ (1 : ℝ) from
      funext fun _ ↦ by simp [c₁, EuclideanSpace.norm_eq]] at hint
    exact absurd ((by simp : volume (Set.univ : Set (Euclid 1)) = ⊤) ▸
      ((integrable_const_iff.mp hint).resolve_left one_ne_zero).measure_univ_lt_top) (lt_irrefl ⊤)
  have hhid_eq : salHidden (m := m) σ W b 1 = c₁ :=
    funext fun x ↦ by ext i; fin_cases i; simp [c₁, salHidden_succ, salHidden_zero, vecAct_apply, σ]
  have hatom_eq : salAtom (m := m) 1 σ W b 1 (Matrix.of fun _ _ ↦ 1) 0 = c₁ := funext fun x ↦ by
    rw [salAtom_def, avgPoolTo_self, ContinuousLinearMap.id_apply, hhid_eq]; ext i; fin_cases i
    simp [c₁, affineMap_apply, Matrix.of_apply]
  exact ⟨continuous_const, Continuous.isLocallyBoundedReal continuous_const,
    fun M v ↦ by rw [(hzero_norm (W 0) (b 0)).mpr ⟨rfl, rfl⟩]; exact bot_le,
    hzero_norm, hhid_eq ▸ hnot_c1, hatom_eq ▸ hnot_c1⟩

/-! ### Intended-Domain Non-Degeneracy Witnesses -/

/-- Concrete non-degenerate witness for `IsDiscreteSALSequence` ($N = 2$, $s = t = 1$,
$\sigma(z) = z^2$): Grade 1 achieves zero empirical residual while $(0, 0)$ gives $5 > 0$. -/
theorem discreteSALSequence_nondegenerate_witness :
    let xData : Fin 2 → Euclid 1 := fun j : Fin 2 ↦ WithLp.toLp 2 fun _ ↦ (j.1 : ℝ)
    let yData : Fin 2 → Euclid 1 := fun j : Fin 2 ↦ WithLp.toLp 2 fun _ ↦ (j.1 : ℝ) + 1
    let σ : ℝ → ℝ := fun z ↦ z ^ 2
    ∃ (W : ∀ k : ℕ, Matrix (Fin 1) (Fin (if k = 0 then 1 else 1)) ℝ)
      (b : ∀ _k : ℕ, Euclid 1),
      IsDiscreteSALSequence xData yData σ W b ∧
        discreteSALObj xData yData σ W b 0 (W 0) (b 0) = 0 ∧
        0 < discreteSALObj xData yData σ W b 0 0 0 := by
  intro xData yData σ
  let W : ∀ k : ℕ, Matrix (Fin 1) (Fin (if k = 0 then 1 else 1)) ℝ
    | 0 => Matrix.of fun _ _ ↦ 1 | _ + 1 => 0
  let b : ∀ _k : ℕ, Euclid 1 | 0 => WithLp.toLp 2 fun _ ↦ 1 | _ + 1 => 0
  have hstep : ∀ (k : ℕ) (x : Euclid 1),
      salGradeFnPt (m := fun r ↦ if r = 0 then 1 else 1) 1 σ W b (k + 1) x =
        affineMap (W k) (b k)
          (salHidden (m := fun r ↦ if r = 0 then 1 else 1) σ W b k x) := fun k x ↦
    (congrFun (salGradeFnPt_succ (m := fun r ↦ if r = 0 then 1 else 1) 1 σ
      (fun r ↦ W r) (fun r ↦ b r) k) x).trans
      ((salAtom_def (m := fun r ↦ if r = 0 then 1 else 1) 1 σ
        (fun r ↦ W r) (fun r ↦ b r) k (W k) (b k) x).trans
        (congrArg (fun f : Euclid 1 →L[ℝ] Euclid 1 ↦ f _) (avgPoolTo_self 1)))
  let hhid0 := fun x ↦
    salHidden_zero (m := fun r ↦ if r = 0 then 1 else 1) σ (fun r ↦ W r) (fun r ↦ b r) x
  have haff0 : ∀ j : Fin 2, affineMap (W 0) (b 0) (xData j) = yData j := fun j ↦ by
    ext i; fin_cases i; simp [W, b, xData, yData, affineMap_apply, Matrix.of_apply]
  have herr_succ : ∀ (k : ℕ) (j : Fin 2), discreteSALOptError xData yData σ W b (k + 1) j = 0 :=
    Nat.rec (fun j ↦ by simp [hstep, hhid0, haff0])
      (fun k ih j ↦ by rw [discreteSALOptError_succ, ih, hstep, affineMap_zero_zero, sub_zero])
  have hobj_opt : ∀ k : ℕ, discreteSALObj xData yData σ W b k (W k) (b k) = 0
    | 0 => by simp [discreteSALObj_def, hhid0, haff0]
    | k + 1 => (by
      rw [discreteSALObj_def]; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [herr_succ, affineMap_zero_zero, sub_zero, norm_zero, zero_pow (by norm_num)])
  refine ⟨W, b, fun k M v ↦ by
    rw [hobj_opt k, discreteSALObj_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
    hobj_opt 0, ?_⟩
  rw [discreteSALObj_def, Fin.sum_univ_two]
  simp only [discreteSALOptError_zero, affineMap_zero_zero, sub_zero, EuclideanSpace.norm_eq,
    Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sq_nonneg _), yData, Fin.val_zero,
    CharP.cast_eq_zero, zero_add, Fin.val_one, Nat.cast_one]
  norm_num

/-- Concrete non-degenerate witness for `IsHybridMGDLAndSAL` on $\mathbb{D} = [0, 1]$
($s = t = 1$, $k_1 = 1$, $\sigma = \tanh$) with nonzero target $f = f_1$. -/
theorem hybridMGDLAndSAL_nondegenerate_witness :
    ∃ (f : DomainL2 1 1 unitInterval1) (step₁ : MGDLGradeStep 1 1)
      (W : ∀ _r : ℕ, Matrix (Fin 1) (Fin 1) ℝ) (b : ∀ _r : ℕ, Euclid 1),
      f ≠ 0 ∧ step₁.depth = 1 ∧
        IsHybridMGDLAndSAL measurableSet_unitInterval1 isBounded_unitInterval1
          Real.continuous_tanh.measurable (Continuous.isLocallyBoundedReal Real.continuous_tanh)
          f f 1 step₁ W b := by
  let step₁ : MGDLGradeStep 1 1 :=
    { depth := 1, widths := fun _ ↦ 1, width_zero := rfl, width_last := rfl
      weights := fun _ ↦ Matrix.of fun _ _ ↦ 1, biases := fun _ ↦ WithLp.toLp 2 fun _ ↦ 1 }
  obtain ⟨C, _, hC⟩ := exists_bound_mgdlGradeStep_eval_on isBounded_unitInterval1
    (Continuous.isLocallyBoundedReal Real.continuous_tanh) step₁
  have hf_mem := memLp_domainL2_of_bounded_measurable measurableSet_unitInterval1
    isBounded_unitInterval1 (measurable_mgdlGradeStep_eval Real.continuous_tanh.measurable step₁) hC
  obtain ⟨W, b, hsal⟩ := exists_hybrid_sal_continuation measurableSet_unitInterval1
    isBounded_unitInterval1 Real.continuous_tanh.measurable
    (Continuous.isLocallyBoundedReal Real.continuous_tanh) (hf_mem.toLp _) (hf_mem.toLp _) step₁
  refine ⟨hf_mem.toLp _, step₁, W, b, fun hf0 ↦ ?_, rfl, rfl, MemLp.coeFn_toLp hf_mem,
    fun g _ ↦ by simp, hsal⟩
  have hfalse : ∀ᵐ _x ∂(volume.restrict unitInterval1), False := by
    filter_upwards [hf0 ▸ Lp.coeFn_zero (Euclid 1) 2 (volume.restrict unitInterval1),
      MemLp.coeFn_toLp hf_mem, ae_restrict_mem measurableSet_unitInterval1] with x hx0 hxf hxmem
    linarith [Real.tanh_nonneg (by linarith [(mem_unitInterval1_iff x).mp hxmem |>.1] :
      0 ≤ x.ofLp 0 + 1), show Real.tanh (x.ofLp 0 + 1) + 1 = 0 from by
      simpa [step₁, MGDLGradeStep.eval_def, dnnEval_def, dnnHiddenLayer_succ,
        dnnHiddenLayer_zero, affineMap_apply, vecAct_apply, Matrix.of_apply] using
        congrArg (fun z : Euclid 1 ↦ z.ofLp 0) (hxf.symm.trans hx0)]
  have hint1 : (∫ _x in unitInterval1, (1 : ℝ)) = 1 := by
    rw [setIntegral_unitInterval1_eq (fun _ : ℝ ↦ (1 : ℝ))]; simp
  rw [Measure.restrict_eq_zero.mpr (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hfalse),
    integral_zero_measure] at hint1
  exact one_ne_zero hint1.symm

end Papers.arxiv_2305_07996
