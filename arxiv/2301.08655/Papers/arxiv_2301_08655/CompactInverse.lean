module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slawomir Klimek, Matt McBride, Kaoru Sakai,
   "Implementations of Derivations on the Quantum Annulus", arXiv:2301.08655v1,
   https://arxiv.org/abs/2301.08655v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2301_08655.KernelEstimates
public import Papers.arxiv_2301_08655.Parametrices
public import Papers.arxiv_2301_08655.WeightedImplementations

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact Parametrices and Perturbations for Exponential Weights

Formalizes the main theorem (`\label{compact_inverse}`, lines 507–513) and the bounded
perturbation remark (lines 678–680) of *Implementations of Derivations on the Quantum Annulus*
(`arXiv:2301.08655`):

* Compatibility of the exponential parameters `w_a(l) = e^{-a|l|}`, `w_b(l) = e^{-b|l|}`,
  `β(l) = l + 1/2`, and `α(l) = e^{-γ/2} β(l)` (`isConvergentSeq_betaStdC_diff`,
  `alphaCondition_exp`), and specialization of the mode inverse identities to `modeD.closure`
  (`modeQOp_mem_modeD_closure`, `modeQOp_modeD_closure_right_inv`,
  `modeQOp_modeD_closure_left_inv`).
* Construction of the full block inverse `fullQOp = ⊕_n Q_n` via `shiftFourierLeft` and
  `lp.mapCLM`, proof of compactness `isCompactOperator_fullQOp` by norm approximation with
  finite-mode truncations, two-sided inversion of `\bar D` (`fullQOp_mem_domain`,
  `closure_weightedDerivOp_fullQOp`, `fullQOp_closure_weightedDerivOp`), and the main theorem
  `hasCompactParametrices_exp`.
* Repaired bounded perturbation theorem (`alphaCondition_perturb`, `perturbCLM`,
  `closure_weightedDerivOp_perturb_eq`, `hasCompactParametrices_perturb`).

## Source correspondence

* `Implem_Der_Annulus.tex` (Sections 3.5, 4, 4.1):
  * Mode parametrix inversion on `dom(\bar D_n)` (lines 413–423, repaired):
    `modeQOp_mem_modeD_closure`, `modeQOp_modeD_closure_right_inv`,
    `modeQOp_modeD_closure_left_inv`.
  * Exponential compatibility (lines 461–465): `isConvergentSeq_betaStdC_diff`,
    `alphaCondition_exp`.
  * Compact inverse theorem `\label{compact_inverse}` (lines 507–513, repaired):
    `shiftFourierLeft`, `fullQOp`, `isCompactOperator_fullQOp`, `fullQOp_mem_domain`,
    `closure_weightedDerivOp_fullQOp`, `fullQOp_closure_weightedDerivOp`,
    `hasBoundedRightInverse_exp`, `hasCompactRightInverse_exp`, `hasCompactParametrices_exp`.
  * Bounded perturbation remark (lines 678–680, repaired):
    `alphaCondition_perturb`, `perturbCLM`, `closure_weightedDerivOp_perturb_eq`,
    `hasCompactParametrices_perturb`.

## Formalization notes

* In `Implem_Der_Annulus.tex` line 510 (`\label{compact_inverse}`), the convergence proof
  requires the factor-2 conditions `exp(-(a - b)/2) + 2 * exp(-(γ + a)/2) < 1` and
  `exp(-(a - b)/2) + 2 * exp(-(γ - b)/2) < 1`.
* In the Remark (lines 678–680), the paper considers bounded additive perturbations of `β` and
  `α` as in the equal-weight case `a = b`; when `a > b`, `D - β₀ D_std` is bounded from
  `H_{w_a}` to `H_{w_b}` when `β = β₀ β_std` and the perturbation `α_hat(l)` satisfies the
  exponential decay bound `‖α_hat(l)‖ ≤ C * exp(-((a - b)/2) * |l|)`.
-/

public section

open Complex ContinuousLinearMap Filter Finset Topology
open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2301_08655

section ModeBridge

/-- Successor differences of `betaStdC` are constant equal to `1`, hence convergent. -/
theorem isConvergentSeq_betaStdC_diff :
    IsConvergentSeq (fun l : ℤ ↦ betaStdC (l + 1) - betaStdC l) := by
  have hconst : (fun l : ℤ ↦ betaStdC (l + 1) - betaStdC l) = fun _ ↦ (1 : ℂ) := by
    ext l; simp only [betaStdC_apply, betaStd_apply]; push_cast; ring
  rw [hconst]; exact (isEventuallyConst_const 1).isConvergentSeq

/-- The standard exponential parameters `(expWeight b, betaStdC, alphaExp γ)` satisfy
`AlphaCondition` whenever `0 < b`. -/
theorem alphaCondition_exp {b : ℝ} (hb : 0 < b) (γ : ℝ) :
    AlphaCondition (expWeight b) betaStdC (alphaExp γ) := by
  rw [alphaCondition_def]
  let c : ℝ := ‖(1 : ℂ) - (Real.exp (-(γ / 2)) : ℂ)‖
  let K : ℝ := c ^ 2 * ((4 / b) * Real.exp (b / 4)) ^ 2
  refine (((isSummablePosWeight_expWeight (half_pos hb)).summable).mul_left K).of_nonneg_of_le
    (fun l ↦ mul_nonneg (sq_nonneg _) (expWeight_pos b l).le) fun l ↦ ?_
  have hdiff : betaStdC l - alphaExp γ l =
      ((1 : ℂ) - (Real.exp (-(γ / 2)) : ℂ)) * betaStdC l := by
    rw [alphaExp_apply]; ring
  have hlin : |(l : ℝ)| + 1 ≤ (4 / b) * Real.exp (b / 4) * Real.exp ((b / 4) * |(l : ℝ)|) := by
    have h1 := ((lt_add_one ((b / 4) * (|(l : ℝ)| + 1))).le.trans
      (Real.add_one_le_exp _))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / b)
    have hmul : (4 / b) * ((b / 4) * (|(l : ℝ)| + 1)) = |(l : ℝ)| + 1 := by
      field_simp [hb.ne']
    have hexp : Real.exp ((b / 4) * (|(l : ℝ)| + 1)) =
        Real.exp (b / 4) * Real.exp ((b / 4) * |(l : ℝ)|) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hmul, hexp] at h2; exact h2.trans_eq (by ring)
  have hbeta : ‖betaStdC l‖ ≤ |(l : ℝ)| + 1 := by
    rw [betaStdC_apply, Complex.norm_real, Real.norm_eq_abs, betaStd_apply]
    exact (abs_add_le (l : ℝ) (1 / 2)).trans (by norm_num [abs_of_nonneg])
  have hsq : ‖betaStdC l - alphaExp γ l‖ ^ 2 ≤
      K * Real.exp ((b / 2) * |(l : ℝ)|) := by
    rw [hdiff, norm_mul]
    have hnorm : ‖(1 : ℂ) - (Real.exp (-(γ / 2)) : ℂ)‖ * ‖betaStdC l‖ ≤
        c * ((4 / b) * Real.exp (b / 4) * Real.exp ((b / 4) * |(l : ℝ)|)) :=
      mul_le_mul_of_nonneg_left (hbeta.trans hlin) (norm_nonneg _)
    calc (‖(1 : ℂ) - (Real.exp (-(γ / 2)) : ℂ)‖ * ‖betaStdC l‖) ^ 2
        ≤ (c * ((4 / b) * Real.exp (b / 4) * Real.exp ((b / 4) * |(l : ℝ)|))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hnorm 2
      _ = K * Real.exp ((b / 2) * |(l : ℝ)|) := by
          dsimp [K]; rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
  calc ‖betaStdC l - alphaExp γ l‖ ^ 2 * expWeight b l
      = ‖betaStdC l - alphaExp γ l‖ ^ 2 * Real.exp (-b * |(l : ℝ)|) := by rw [expWeight_apply]
    _ ≤ (K * Real.exp ((b / 2) * |(l : ℝ)|)) * Real.exp (-b * |(l : ℝ)|) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = K * expWeight (b / 2) l := by
        rw [expWeight_apply, mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma modeD00_exp_happly {a b γ : ℝ} (hb : 0 < b) (hab : b < a) (n : ℤ)
    (h : (modeD00 (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
      (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
      isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ) n).domain) (l : ℤ) :
    modeD00 (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
      (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
      isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ) n h l =
      modeDDiff betaStdC (expMu γ) n
        (fun k ↦ (h : WeightedSeqSpace (expWeight a) (expWeight_pos a)) k) l := by
  rw [modeD00_apply, modeDDiff_apply, alphaExp_eq_betaStdC_mul_expMu]

/-- For every `g : ℓ²_{w_b}(ℤ)`, `modeQOp a b γ hγ hab hb n g` lies in
`(modeD ... n).closure.domain`. -/
theorem modeQOp_mem_modeD_closure {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ)
    (g : WeightedSeqSpace (expWeight b) (expWeight_pos b)) :
    modeQOp a b γ hγ hab hb n g ∈
      (modeD (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
        (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
        isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ) n).closure.domain := by
  rw [← modeD00_closure_eq_modeD_closure]
  exact modeQOp_mem_closure hγ hab hb n _ (modeD00_domain _ _ _ _ _ _ _ _ n)
    (modeD00_exp_happly hb hab n) g

/-- Right-inverse identity on `(modeD ... n).closure`: `D̄_n (Q_n g) = g` for all
`g : ℓ²_{w_b}(ℤ)`. -/
theorem modeQOp_modeD_closure_right_inv {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (n : ℤ) (g : WeightedSeqSpace (expWeight b) (expWeight_pos b))
    (hmem : modeQOp a b γ hγ hab hb n g ∈
      (modeD (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
        (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
        isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ) n).closure.domain :=
      modeQOp_mem_modeD_closure hγ hab hb n g) :
    (modeD (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
      (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
      isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ) n).closure
        ⟨modeQOp a b γ hγ hab hb n g, hmem⟩ = g := by
  let Dn := modeD (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
    (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
    isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ) n
  let D₀ := modeD00 (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
    (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
    isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ) n
  have hcleq : D₀.closure = Dn.closure := modeD00_closure_eq_modeD_closure _ _ _ _ _ _ _ _ n
  have hg := modeQOp_mem_closure_graph hγ hab hb n D₀ (modeD00_domain _ _ _ _ _ _ _ _ n)
    (modeD00_exp_happly hb hab n) g
  rw [hcleq] at hg
  exact ((Dn.closure.image_iff hmem).mpr hg).symm

/-- Left-inverse identity on `(modeD ... n).closure`: `Q_n (D̄_n f) = f` for all
`f ∈ dom(D̄_n)`. -/
theorem modeQOp_modeD_closure_left_inv {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (n : ℤ)
    (f : (modeD (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
      (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
      isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ) n).closure.domain) :
    modeQOp a b γ hγ hab hb n
        ((modeD (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
          (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
          isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ) n).closure f) =
      (f : WeightedSeqSpace (expWeight a) (expWeight_pos a)) := by
  let Dn := modeD (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
    (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
    isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ) n
  let D₀ := modeD00 (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
    (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
    isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ) n
  have hcleq : D₀.closure = Dn.closure := modeD00_closure_eq_modeD_closure _ _ _ _ _ _ _ _ n
  have hmem₀ : (f : WeightedSeqSpace (expWeight a) (expWeight_pos a)) ∈ D₀.closure.domain :=
    (congrArg LinearPMap.domain hcleq).ge f.2
  have hg : ((f : WeightedSeqSpace (expWeight a) (expWeight_pos a)), Dn.closure f) ∈
      D₀.closure.graph := by
    rw [hcleq]; exact Dn.closure.mem_graph f
  have hfeq : Dn.closure f = D₀.closure ⟨f.1, hmem₀⟩ :=
    (D₀.closure.image_iff hmem₀).mpr hg
  rw [hfeq]
  exact modeQOp_closure_left_inv hγ hab hb n D₀ (modeD00_domain _ _ _ _ _ _ _ _ n)
    (modeD00_exp_happly hb hab n) ⟨f.1, hmem₀⟩

end ModeBridge

section FullInverse

/-- Left Fourier-mode shift unitary `(shiftFourierLeft w hw f) n = f (n + 1)` on
`WeightedFourierSpace w hw`. -/
noncomputable def shiftFourierLeft (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) :
    WeightedFourierSpace w hw ≃ₗᵢ[ℂ] WeightedFourierSpace w hw where
  toFun f := ⟨fun n ↦ f (n + 1), memℓp_gen <|
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr ((lp.memℓp f).summable (by norm_num))⟩
  invFun f := ⟨fun n ↦ f (n - 1), memℓp_gen <|
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr ((lp.memℓp f).summable (by norm_num))⟩
  left_inv f := by ext n l; simp
  right_inv f := by ext n l; simp
  map_add' _ _ := by ext n l; rfl
  map_smul' _ _ := by ext n l; rfl
  norm_map' f := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp <|
    HasSum.unique (weightedFourier_hasSum_norm_sq _)
      ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (weightedFourier_hasSum_norm_sq f))

/-- Mode-wise evaluation of `shiftFourierLeft`. -/
@[simp] theorem shiftFourierLeft_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l)
    (f : WeightedFourierSpace w hw) (n : ℤ) : shiftFourierLeft w hw f n = f (n + 1) := by rfl

/-- Mode-wise evaluation of `(shiftFourierLeft w hw).symm`. -/
@[simp] theorem shiftFourierLeft_symm_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l)
    (f : WeightedFourierSpace w hw) (n : ℤ) :
    (shiftFourierLeft w hw).symm f n = f (n - 1) := by rfl

private lemma norm_modeQOp_uniform_bound {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℤ, ‖modeQOp a b γ hγ hab hb n‖ ≤ K := by
  obtain ⟨K, hK⟩ := exists_norm_qKernelOp_le hγ hab hb hcond_pos hcond_neg
  refine ⟨K, (norm_nonneg _).trans (hK 0), fun n ↦ ?_⟩
  rw [norm_modeQOp_eq]; exact hK n

/-- Full inverse operator `Q = ⊕_n Q_n : H_{w_b} →L[ℂ] H_{w_a}` mapping `(Q g)_n = Q_n (g_{n+1})`
(`Theorem \ref{compact_inverse}`, line 512). -/
noncomputable def fullQOp (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1) :
    WeightedFourierSpace (expWeight b) (expWeight_pos b) →L[ℂ]
      WeightedFourierSpace (expWeight a) (expWeight_pos a) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let hK := norm_modeQOp_uniform_bound hγ hab hb hcond_pos hcond_neg
  (lp.mapCLM 2 (fun n ↦ modeQOp a b γ hγ hab hb n) hK.choose_spec.1 hK.choose_spec.2).comp
    (shiftFourierLeft (expWeight b) (expWeight_pos b)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Mode-wise evaluation `(fullQOp ... g) n = modeQOp ... n (g (n + 1))`. -/
@[simp] theorem fullQOp_apply_mode (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1)
    (g : WeightedFourierSpace (expWeight b) (expWeight_pos b)) (n : ℤ) :
    fullQOp a b γ hγ hab hb hcond_pos hcond_neg g n = modeQOp a b γ hγ hab hb n (g (n + 1)) := by
  rfl

/-- `fullQOp` is a compact operator from `H_{w_b}` to `H_{w_a}` (norm limit of finite direct sums
of compact operators `modeQOp ... n`). -/
theorem isCompactOperator_fullQOp (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1) :
    IsCompactOperator (fullQOp a b γ hγ hab hb hcond_pos hcond_neg) := by
  let singleQOp (n : ℤ) :
      WeightedFourierSpace (expWeight b) (expWeight_pos b) →L[ℂ]
        WeightedFourierSpace (expWeight a) (expWeight_pos a) :=
    (lp.singleContinuousLinearMap ℂ
      (fun _ : ℤ ↦ WeightedSeqSpace (expWeight a) (expWeight_pos a)) 2 n).comp
      ((modeQOp a b γ hγ hab hb n).comp
        (lp.evalCLM ℂ (fun _ : ℤ ↦ WeightedSeqSpace (expWeight b) (expWeight_pos b)) 2 (n + 1)))
  have hsingle_compact (n : ℤ) : IsCompactOperator (singleQOp n) :=
    ((isCompactOperator_modeQOp a b γ hγ hab hb n).comp_clm
      (lp.evalCLM ℂ (fun _ : ℤ ↦ WeightedSeqSpace (expWeight b) (expWeight_pos b)) 2
        (n + 1))).clm_comp
      (lp.singleContinuousLinearMap ℂ
        (fun _ : ℤ ↦ WeightedSeqSpace (expWeight a) (expWeight_pos a)) 2 n)
  let fullQTrunc (N : ℕ) := ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), singleQOp n
  have htrunc_compact (N : ℕ) : IsCompactOperator (fullQTrunc N) :=
    Finset.sum_induction singleQOp (fun T ↦ IsCompactOperator T) (fun _ _ ha hb ↦ ha.add hb)
      isCompactOperator_zero fun n _ ↦ hsingle_compact n
  have htrunc_apply (N : ℕ) (g : WeightedFourierSpace (expWeight b) (expWeight_pos b)) (m : ℤ) :
      fullQTrunc N g m =
        if m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then modeQOp a b γ hγ hab hb m (g (m + 1)) else 0 := by
    simp only [fullQTrunc, sum_apply, lp.coeFn_sum, Finset.sum_apply, singleQOp,
      ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, lp.evalCLM_apply,
      lp.single_apply, Pi.single_apply]
    convert Finset.sum_ite_eq (Finset.Icc (-(N : ℤ)) (N : ℤ)) m
      fun n ↦ modeQOp a b γ hγ hab hb n (g (n + 1))
  have htend : Tendsto fullQTrunc atTop (𝓝 (fullQOp a b γ hγ hab hb hcond_pos hcond_neg)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hfin : {n : ℤ | ¬ ‖qKernelOp a b γ hγ hab hb n‖ < ε / 2}.Finite :=
      eventually_cofinite.mp <| by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using
          (Metric.tendsto_nhds.mp (tendsto_norm_qKernelOp_cofinite hγ hab hb hcond_pos hcond_neg))
            (ε / 2) (half_pos hε)
    let N₀ : ℕ := hfin.toFinset.sup Int.natAbs + 1
    refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt (opNorm_le_bound _ (half_pos hε).le fun g ↦ ?_) (half_lt_self hε)
    have hsq_le : ‖(fullQOp a b γ hγ hab hb hcond_pos hcond_neg - fullQTrunc N) g‖ ^ 2 ≤
        ((ε / 2) * ‖g‖) ^ 2 := by
      have hterm (m : ℤ) :
          ‖((fullQOp a b γ hγ hab hb hcond_pos hcond_neg - fullQTrunc N) g) m‖ ^ 2 ≤
            (ε / 2) ^ 2 * ‖g (m + 1)‖ ^ 2 := by
        rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, fullQOp_apply_mode, htrunc_apply]
        split_ifs with hm
        · rw [sub_self, norm_zero, sq, zero_mul]; positivity
        · rw [sub_zero]
          have hm_not : m ∉ hfin.toFinset := fun hmem ↦ by
            have hle : m.natAbs ≤ hfin.toFinset.sup Int.natAbs := Finset.le_sup hmem
            rw [Finset.mem_Icc] at hm; exact hm ⟨by omega, by omega⟩
          have hnorm_lt : ‖modeQOp a b γ hγ hab hb m‖ < ε / 2 := by
            rw [norm_modeQOp_eq]; exact not_not.mp fun hc ↦ hm_not (hfin.mem_toFinset.mpr hc)
          have hle := ((modeQOp a b γ hγ hab hb m).le_opNorm (g (m + 1))).trans
            (mul_le_mul_of_nonneg_right hnorm_lt.le (norm_nonneg _))
          exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow _ _ 2)
      have hhs1 := weightedFourier_hasSum_norm_sq
        ((fullQOp a b γ hγ hab hb hcond_pos hcond_neg - fullQTrunc N) g)
      have hhs2 : HasSum (fun m : ℤ ↦ (ε / 2) ^ 2 * ‖g (m + 1)‖ ^ 2) ((ε / 2) ^ 2 * ‖g‖ ^ 2) :=
        ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (weightedFourier_hasSum_norm_sq g)).mul_left _
      calc ‖(fullQOp a b γ hγ hab hb hcond_pos hcond_neg - fullQTrunc N) g‖ ^ 2
          = ∑' m : ℤ, ‖((fullQOp a b γ hγ hab hb hcond_pos hcond_neg - fullQTrunc N) g) m‖ ^ 2 :=
            hhs1.tsum_eq.symm
        _ ≤ ∑' m : ℤ, (ε / 2) ^ 2 * ‖g (m + 1)‖ ^ 2 :=
            hhs1.summable.tsum_le_tsum hterm hhs2.summable
        _ = ((ε / 2) * ‖g‖) ^ 2 := by rw [hhs2.tsum_eq, mul_pow]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq_le
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall htrunc_compact)

/-- Every `fullQOp ... g` belongs to `(weightedDerivOp ...).closure.domain`. -/
theorem fullQOp_mem_domain {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1)
    (g : WeightedFourierSpace (expWeight b) (expWeight_pos b)) :
    fullQOp a b γ hγ hab hb hcond_pos hcond_neg g ∈
      (weightedDerivOp (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
        (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
        isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ)).closure.domain := by
  rw [mem_weightedDerivOp_closure_domain_iff]
  have hfn (n : ℤ) : fullQOp a b γ hγ hab hb hcond_pos hcond_neg g n ∈
      (modeD (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
        (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
        isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ) n).closure.domain := by
    rw [fullQOp_apply_mode]; exact modeQOp_mem_modeD_closure hγ hab hb n (g (n + 1))
  refine ⟨hfn, ?_⟩
  have hmode (n : ℤ) :
      (modeD (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
        (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
        isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ) n).closure
        ⟨fullQOp a b γ hγ hab hb hcond_pos hcond_neg g n, hfn n⟩ = g (n + 1) :=
    modeQOp_modeD_closure_right_inv hγ hab hb n (g (n + 1))
      (by simpa only [fullQOp_apply_mode] using hfn n)
  have heq : (fun n : ℤ ↦
      (modeD (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
        (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
        isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ) n).closure
        ⟨fullQOp a b γ hγ hab hb hcond_pos hcond_neg g n, hfn n⟩) =
      fun n : ℤ ↦ g (n + 1) := funext hmode
  rw [heq]
  exact lp.memℓp (shiftFourierLeft (expWeight b) (expWeight_pos b) g)

/-- Right-inverse identity for `fullQOp`: `\bar D (Q g) = g` for all `g : H_{w_b}`. -/
theorem closure_weightedDerivOp_fullQOp {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1)
    (g : WeightedFourierSpace (expWeight b) (expWeight_pos b))
    (hmem : fullQOp a b γ hγ hab hb hcond_pos hcond_neg g ∈
      (weightedDerivOp (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
        (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
        isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ)).closure.domain :=
      fullQOp_mem_domain hγ hab hb hcond_pos hcond_neg g) :
    (weightedDerivOp (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
      (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
      isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ)).closure
        ⟨fullQOp a b γ hγ hab hb hcond_pos hcond_neg g, hmem⟩ = g := by
  refine lp.ext (funext fun m ↦ ?_)
  have hm_eq := modeD_closure_apply_mode (expWeight a) (expWeight b)
    (isSummablePosWeight_expWeight (lt_trans hb hab)) (isSummablePosWeight_expWeight hb)
    betaStdC (alphaExp γ) isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ)
    ⟨fullQOp a b γ hγ hab hb hcond_pos hcond_neg g, hmem⟩ (m - 1)
  rw [show (m - 1) + 1 = m from sub_add_cancel m 1] at hm_eq
  have hinv := modeQOp_modeD_closure_right_inv hγ hab hb (m - 1) (g m)
    (by simpa only [fullQOp_apply_mode, sub_add_cancel] using
      weightedDerivOp_closure_mem_modeD_closure _ _ _ _ _ _ _ _ hmem (m - 1))
  have hsub : (⟨fullQOp a b γ hγ hab hb hcond_pos hcond_neg g (m - 1),
      weightedDerivOp_closure_mem_modeD_closure _ _ _ _ _ _ _ _ hmem (m - 1)⟩ :
      (modeD (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
        (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
        isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ) (m - 1)).closure.domain) =
      ⟨modeQOp a b γ hγ hab hb (m - 1) (g m),
        by simpa only [fullQOp_apply_mode, sub_add_cancel] using
          weightedDerivOp_closure_mem_modeD_closure _ _ _ _ _ _ _ _ hmem (m - 1)⟩ :=
    Subtype.ext (by dsimp; rw [fullQOp_apply_mode, sub_add_cancel])
  exact hm_eq.trans ((congrArg _ hsub).trans hinv)

/-- Left-inverse identity for `fullQOp`: `Q (\bar D f) = f` for all `f ∈ dom(\bar D)`. -/
theorem fullQOp_closure_weightedDerivOp {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1)
    (f : (weightedDerivOp (expWeight a) (expWeight b)
      (isSummablePosWeight_expWeight (lt_trans hb hab))
      (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
      isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ)).closure.domain) :
    fullQOp a b γ hγ hab hb hcond_pos hcond_neg
        ((weightedDerivOp (expWeight a) (expWeight b)
          (isSummablePosWeight_expWeight (lt_trans hb hab))
          (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
          isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ)).closure f) =
      (f : WeightedFourierSpace (expWeight a) (expWeight_pos a)) := by
  refine lp.ext (funext fun n ↦ ?_)
  rw [fullQOp_apply_mode, modeD_closure_apply_mode]
  exact modeQOp_modeD_closure_left_inv hγ hab hb n
    ⟨(f : WeightedFourierSpace (expWeight a) (expWeight_pos a)) n,
      weightedDerivOp_closure_mem_modeD_closure _ _ _ _ _ _ _ _ f.2 n⟩

/-- `\bar D` admits a bounded two-sided inverse `Q = fullQOp`. -/
theorem hasBoundedRightInverse_exp {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1) :
    HasBoundedRightInverse (weightedDerivOp (expWeight a) (expWeight b)
      (isSummablePosWeight_expWeight (lt_trans hb hab)) (isSummablePosWeight_expWeight hb)
      betaStdC (alphaExp γ) isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ)).closure :=
  ⟨⟨fullQOp a b γ hγ hab hb hcond_pos hcond_neg,
    fullQOp_mem_domain hγ hab hb hcond_pos hcond_neg,
    fun g ↦ closure_weightedDerivOp_fullQOp hγ hab hb hcond_pos hcond_neg g _,
    fullQOp_closure_weightedDerivOp hγ hab hb hcond_pos hcond_neg⟩⟩

/-- `\bar D` admits a compact bounded two-sided inverse `Q = fullQOp`. -/
theorem hasCompactRightInverse_exp {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1) :
    HasCompactRightInverse (weightedDerivOp (expWeight a) (expWeight b)
      (isSummablePosWeight_expWeight (lt_trans hb hab)) (isSummablePosWeight_expWeight hb)
      betaStdC (alphaExp γ) isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ)).closure :=
  ⟨⟨fullQOp a b γ hγ hab hb hcond_pos hcond_neg,
    isCompactOperator_fullQOp a b γ hγ hab hb hcond_pos hcond_neg,
    fullQOp_mem_domain hγ hab hb hcond_pos hcond_neg,
    fun g ↦ closure_weightedDerivOp_fullQOp hγ hab hb hcond_pos hcond_neg g _,
    fullQOp_closure_weightedDerivOp hγ hab hb hcond_pos hcond_neg⟩⟩

/-- **Main Theorem (`\label{compact_inverse}`, repaired)**: for `0 < b < a < γ` satisfying the
two factor-2 conditions `exp(-(a - b)/2) + 2 * exp(-(γ + a)/2) < 1` and
`exp(-(a - b)/2) + 2 * exp(-(γ - b)/2) < 1`, the closure `\bar D` of `weightedDerivOp` for
`β(l) = l + 1/2`, `α(l) = e^{-γ/2} β(l)` is a closed operator with compact parametrices. -/
theorem hasCompactParametrices_exp {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1) :
    HasCompactParametrices (weightedDerivOp (expWeight a) (expWeight b)
      (isSummablePosWeight_expWeight (lt_trans hb hab)) (isSummablePosWeight_expWeight hb)
      betaStdC (alphaExp γ) isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ)).closure :=
  (hasCompactRightInverse_exp hγ hab hb hcond_pos hcond_neg).hasCompactParametrices
    (isClosable_weightedDerivOp _ _ _ _ _ _ _ _).closure_isClosed

end FullInverse

section BoundedPerturbation

/-- Successor differences of the scaled sequence `β₀ * betaStdC` are constant and convergent. -/
theorem isConvergentSeq_betaPerturb_diff (β₀ : ℂ) :
    IsConvergentSeq (fun l : ℤ ↦ β₀ * betaStdC (l + 1) - β₀ * betaStdC l) := by
  simpa only [mul_sub] using isConvergentSeq_betaStdC_diff.smul β₀

/-- Perturbed parameters `β(l) = β₀ * betaStdC l` and `α(l) = β₀ * alphaExp γ l + α_hat l`
satisfy `AlphaCondition (expWeight b) β α` whenever `α_hat` decays like `e^{-((a - b)/2) |l|}`
for `0 < b < a`. -/
theorem alphaCondition_perturb {a b : ℝ} (hab : b < a) (hb : 0 < b) (γ : ℝ) (β₀ : ℂ)
    {α_hat : ℤ → ℂ}
    (hα_hat : ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℤ, ‖α_hat l‖ ≤ C * Real.exp (-((a - b) / 2) * |(l : ℝ)|)) :
    AlphaCondition (expWeight b) (fun l ↦ β₀ * betaStdC l)
      (fun l ↦ β₀ * alphaExp γ l + α_hat l) := by
  obtain ⟨C, hC0, hC⟩ := hα_hat
  rw [alphaCondition_def]
  have hs1 : Summable fun l : ℤ ↦ 2 * (‖β₀‖ ^ 2 * (‖betaStdC l - alphaExp γ l‖ ^ 2 *
      expWeight b l)) :=
    (((alphaCondition_def _ _ _).mp (alphaCondition_exp hb γ)).mul_left (‖β₀‖ ^ 2)).mul_left 2
  have hs2 : Summable fun l : ℤ ↦ 2 * (C ^ 2 * expWeight a l) :=
    ((isSummablePosWeight_expWeight (lt_trans hb hab)).summable.mul_left (C ^ 2)).mul_left 2
  refine (hs1.add hs2).of_nonneg_of_le (fun l ↦ mul_nonneg (sq_nonneg _) (expWeight_pos b l).le)
    fun l ↦ ?_
  have heq : β₀ * betaStdC l - (β₀ * alphaExp γ l + α_hat l) =
      β₀ * (betaStdC l - alphaExp γ l) - α_hat l := by ring
  have hsub : ‖β₀ * (betaStdC l - alphaExp γ l) - α_hat l‖ ^ 2 ≤
      2 * (‖β₀‖ ^ 2 * ‖betaStdC l - alphaExp γ l‖ ^ 2 + ‖α_hat l‖ ^ 2) := by
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (β₀ * (betaStdC l - alphaExp γ l)) (α_hat l)) 2
    rw [norm_mul] at hsq1
    nlinarith [sq_nonneg (‖β₀‖ * ‖betaStdC l - alphaExp γ l‖ - ‖α_hat l‖)]
  have hhat_sq : ‖α_hat l‖ ^ 2 * expWeight b l ≤ C ^ 2 * expWeight a l := by
    calc ‖α_hat l‖ ^ 2 * expWeight b l
        = ‖α_hat l‖ ^ 2 * Real.exp (-b * |(l : ℝ)|) := by rw [expWeight_apply]
      _ ≤ (C * Real.exp (-((a - b) / 2) * |(l : ℝ)|)) ^ 2 * Real.exp (-b * |(l : ℝ)|) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hC l) 2) (Real.exp_pos _).le
      _ = C ^ 2 * (Real.exp (-((a - b) / 2) * |(l : ℝ)|) ^ 2 * Real.exp (-b * |(l : ℝ)|)) := by
          ring
      _ = C ^ 2 * expWeight a l := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, expWeight_apply]; congr 2; ring
  rw [heq]
  calc ‖β₀ * (betaStdC l - alphaExp γ l) - α_hat l‖ ^ 2 * expWeight b l
      ≤ 2 * (‖β₀‖ ^ 2 * ‖betaStdC l - alphaExp γ l‖ ^ 2 + ‖α_hat l‖ ^ 2) * expWeight b l :=
        mul_le_mul_of_nonneg_right hsub (expWeight_pos b l).le
    _ = 2 * (‖β₀‖ ^ 2 * (‖betaStdC l - alphaExp γ l‖ ^ 2 * expWeight b l)) +
          2 * (‖α_hat l‖ ^ 2 * expWeight b l) := by ring
    _ ≤ _ := by gcongr

private lemma perturbMode_norm_sq_bound {a b : ℝ} (ha : 0 < a) {α_hat : ℤ → ℂ} {C : ℝ}
    (hC : ∀ l : ℤ, ‖α_hat l‖ ≤ C * Real.exp (-((a - b) / 2) * |(l : ℝ)|))
    (u : WeightedSeqSpace (expWeight a) (expWeight_pos a)) :
    Summable (fun l : ℤ ↦ expWeight b l * ‖-α_hat l * u (l + 1)‖ ^ 2) ∧
      (∑' l : ℤ, expWeight b l * ‖-α_hat l * u (l + 1)‖ ^ 2) ≤
        (C * Real.exp (a / 2) * ‖u‖) ^ 2 := by
  have hs_shift : HasSum (fun l : ℤ ↦ expWeight a (l + 1) * ‖u (l + 1)‖ ^ 2) (‖u‖ ^ 2) :=
    (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (WeightedSeqSpace.hasSum_norm_sq u)
  have hle (l : ℤ) : expWeight b l * ‖-α_hat l * u (l + 1)‖ ^ 2 ≤
      (C * Real.exp (a / 2)) ^ 2 * (expWeight a (l + 1) * ‖u (l + 1)‖ ^ 2) := by
    have habs : |(l + 1 : ℝ)| ≤ |(l : ℝ)| + 1 := by simpa using abs_add_le (l : ℝ) 1
    have hexp_le : Real.exp (-a * |(l : ℝ)|) ≤
        Real.exp a * Real.exp (-a * |((l + 1 : ℤ) : ℝ)|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by push_cast; nlinarith [ha.le])
    have hnorm : ‖-α_hat l * u (l + 1)‖ ≤
        (C * Real.exp (-((a - b) / 2) * |(l : ℝ)|)) * ‖u (l + 1)‖ := by
      rw [norm_mul, norm_neg]; exact mul_le_mul_of_nonneg_right (hC l) (norm_nonneg _)
    calc expWeight b l * ‖-α_hat l * u (l + 1)‖ ^ 2
        = Real.exp (-b * |(l : ℝ)|) * ‖-α_hat l * u (l + 1)‖ ^ 2 := by rw [expWeight_apply]
      _ ≤ Real.exp (-b * |(l : ℝ)|) *
            ((C * Real.exp (-((a - b) / 2) * |(l : ℝ)|)) * ‖u (l + 1)‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
            (Real.exp_pos _).le
      _ = C ^ 2 * Real.exp (-a * |(l : ℝ)|) * ‖u (l + 1)‖ ^ 2 := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
          have h1 : Real.exp (-b * |(l : ℝ)|) * Real.exp (2 * (-((a - b) / 2) * |(l : ℝ)|)) =
              Real.exp (-a * |(l : ℝ)|) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (-b * |(l : ℝ)|) *
                (C ^ 2 * Real.exp (↑2 * (-((a - b) / 2) * |(l : ℝ)|)) * ‖u (l + 1)‖ ^ 2)
              = C ^ 2 * (Real.exp (-b * |(l : ℝ)|) *
                  Real.exp (2 * (-((a - b) / 2) * |(l : ℝ)|))) * ‖u (l + 1)‖ ^ 2 := by
                norm_num; ring
            _ = _ := by rw [h1]
      _ ≤ C ^ 2 * (Real.exp a * Real.exp (-a * |((l + 1 : ℤ) : ℝ)|)) * ‖u (l + 1)‖ ^ 2 := by
          gcongr
      _ = (C * Real.exp (a / 2)) ^ 2 * (expWeight a (l + 1) * ‖u (l + 1)‖ ^ 2) := by
          rw [expWeight_apply, mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hdom : Summable fun l : ℤ ↦
      (C * Real.exp (a / 2)) ^ 2 * (expWeight a (l + 1) * ‖u (l + 1)‖ ^ 2) :=
    hs_shift.summable.mul_left _
  refine ⟨hdom.of_nonneg_of_le (fun l ↦ mul_nonneg (expWeight_pos b l).le (sq_nonneg _)) hle, ?_⟩
  exact (hdom.of_nonneg_of_le (fun l ↦ mul_nonneg (expWeight_pos b l).le (sq_nonneg _)) hle
    |>.tsum_le_tsum hle hdom).trans_eq (by rw [tsum_mul_left, hs_shift.tsum_eq]; ring)

private noncomputable def perturbModeCLM {a b : ℝ} (ha : 0 < a) (α_hat : ℤ → ℂ) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ l : ℤ, ‖α_hat l‖ ≤ C * Real.exp (-((a - b) / 2) * |(l : ℝ)|)) :
    WeightedSeqSpace (expWeight a) (expWeight_pos a) →L[ℂ]
      WeightedSeqSpace (expWeight b) (expWeight_pos b) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WeightedSeqSpace.ofSummable (expWeight b) (expWeight_pos b)
        (fun l ↦ -α_hat l * u (l + 1)) (perturbMode_norm_sq_bound ha hC u).1
      map_add' := fun _ _ ↦ by ext l; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext l; simp [mul_left_comm] }
    (C * Real.exp (a / 2)) fun u ↦ (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) (norm_nonneg _)) two_ne_zero).mp <| by
      rw [WeightedSeqSpace.norm_sq_eq_tsum]
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, WeightedSeqSpace.ofSummable_apply] using
        (perturbMode_norm_sq_bound ha hC u).2

/-- Bounded perturbation operator `B : H_{w_a} →L[ℂ] H_{w_b}` given mode-wise by
`(B f (n + 1)) l = -α_hat l * f n (l + 1)`. -/
noncomputable def perturbCLM {a b : ℝ} (ha : 0 < a) (α_hat : ℤ → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ l : ℤ, ‖α_hat l‖ ≤ C * Real.exp (-((a - b) / 2) * |(l : ℝ)|)) :
    WeightedFourierSpace (expWeight a) (expWeight_pos a) →L[ℂ]
      WeightedFourierSpace (expWeight b) (expWeight_pos b) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  (lp.mapCLM 2 (fun _ : ℤ ↦ perturbModeCLM ha α_hat hC0 hC)
    (mul_nonneg hC0 (Real.exp_pos _).le) fun _ ↦
      LinearMap.mkContinuous_norm_le _ (mul_nonneg hC0 (Real.exp_pos _).le) _).comp
    (shiftFourierLeft (expWeight a)
      (expWeight_pos a)).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Mode-wise coordinate evaluation `(perturbCLM ... f m) l = -α_hat l * f (m - 1) (l + 1)`. -/
@[simp] theorem perturbCLM_apply_mode {a b : ℝ} (ha : 0 < a) (α_hat : ℤ → ℂ) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ l : ℤ, ‖α_hat l‖ ≤ C * Real.exp (-((a - b) / 2) * |(l : ℝ)|))
    (f : WeightedFourierSpace (expWeight a) (expWeight_pos a)) (m l : ℤ) :
    perturbCLM ha α_hat hC0 hC f m l = -α_hat l * f (m - 1) (l + 1) := by
  change perturbModeCLM ha α_hat hC0 hC (f (m - 1)) l = -α_hat l * f (m - 1) (l + 1)
  exact WeightedSeqSpace.ofSummable_apply _ _ _ _ l

/-- Operator norm bound `‖perturbCLM ...‖ ≤ C * Real.exp (a / 2)`. -/
theorem norm_perturbCLM_le {a b : ℝ} (ha : 0 < a) (α_hat : ℤ → ℂ) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ l : ℤ, ‖α_hat l‖ ≤ C * Real.exp (-((a - b) / 2) * |(l : ℝ)|)) :
    ‖perturbCLM ha α_hat hC0 hC‖ ≤ C * Real.exp (a / 2) :=
  opNorm_le_bound _ (mul_nonneg hC0 (Real.exp_pos _).le) fun f ↦ by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    have hnorm := (lp.mapCLM 2 (fun _ : ℤ ↦ perturbModeCLM ha α_hat hC0 hC)
      (mul_nonneg hC0 (Real.exp_pos _).le) fun _ ↦
        LinearMap.mkContinuous_norm_le _ (mul_nonneg hC0 (Real.exp_pos _).le) _).le_opNorm
      ((shiftFourierLeft (expWeight a) (expWeight_pos a)).symm f)
    have hle := hnorm.trans (mul_le_mul_of_nonneg_right
      (lp.norm_mapCLM_le 2 _ (mul_nonneg hC0 (Real.exp_pos _).le) _) (norm_nonneg _))
    rw [LinearIsometryEquiv.norm_map] at hle
    exact hle

/-- Closure identity for perturbed derivations:
`\bar D_{β, α} = B +ᵥ (β₀ • \bar D_{β_std, α_exp})` whenever `β₀ ≠ 0`. -/
theorem closure_weightedDerivOp_perturb_eq {a b γ : ℝ} (hab : b < a) (hb : 0 < b)
    {β₀ : ℂ} (hβ₀ : β₀ ≠ 0) {α_hat : ℤ → ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ l : ℤ, ‖α_hat l‖ ≤ C * Real.exp (-((a - b) / 2) * |(l : ℝ)|)) :
    (weightedDerivOp (expWeight a) (expWeight b) (isSummablePosWeight_expWeight (lt_trans hb hab))
      (isSummablePosWeight_expWeight hb) (fun l ↦ β₀ * betaStdC l)
      (fun l ↦ β₀ * alphaExp γ l + α_hat l) (isConvergentSeq_betaPerturb_diff β₀)
      (alphaCondition_perturb hab hb γ β₀ ⟨C, hC0, hC⟩)).closure =
      (perturbCLM (lt_trans hb hab) α_hat hC0 hC).toLinearMap +ᵥ
        (β₀ • (weightedDerivOp (expWeight a) (expWeight b)
          (isSummablePosWeight_expWeight (lt_trans hb hab))
          (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
          isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ)).closure) := by
  let ha : 0 < a := lt_trans hb hab
  let Dstd := weightedDerivOp (expWeight a) (expWeight b) (isSummablePosWeight_expWeight ha)
    (isSummablePosWeight_expWeight hb) betaStdC (alphaExp γ)
    isConvergentSeq_betaStdC_diff (alphaCondition_exp hb γ)
  let Dp := weightedDerivOp (expWeight a) (expWeight b) (isSummablePosWeight_expWeight ha)
    (isSummablePosWeight_expWeight hb) (fun l ↦ β₀ * betaStdC l)
    (fun l ↦ β₀ * alphaExp γ l + α_hat l) (isConvergentSeq_betaPerturb_diff β₀)
    (alphaCondition_perturb hab hb γ β₀ ⟨C, hC0, hC⟩)
  let B := perturbCLM ha α_hat hC0 hC
  have hDp_eq : Dp = B.toLinearMap +ᵥ (β₀ • Dstd) := by
    refine LinearPMap.ext (by simp [Dp, Dstd, LinearPMap.vadd_domain, LinearPMap.smul_domain])
      fun f hf1 hf2 ↦ ?_
    rw [LinearPMap.vadd_apply, LinearPMap.smul_apply]
    ext m l
    rw [lp.coeFn_add, Pi.add_apply, WeightedSeqSpace.add_apply, lp.coeFn_smul, Pi.smul_apply,
      WeightedSeqSpace.smul_apply, weightedDerivOp_apply, weightedDerivOp_apply,
      ContinuousLinearMap.coe_coe, perturbCLM_apply_mode]
    change (β₀ * betaStdC (l + (m - 1))) * f (m - 1) l -
        (β₀ * alphaExp γ l + α_hat l) * f (m - 1) (l + 1) =
      (-α_hat l * f (m - 1) (l + 1)) +
        β₀ * (betaStdC (l + (m - 1)) * f (m - 1) l - alphaExp γ l * f (m - 1) (l + 1))
    ring
  let φ : (WeightedFourierSpace (expWeight a) (expWeight_pos a) ×
      WeightedFourierSpace (expWeight b) (expWeight_pos b)) ≃L[ℂ]
      (WeightedFourierSpace (expWeight a) (expWeight_pos a) ×
        WeightedFourierSpace (expWeight b) (expWeight_pos b)) :=
    { toFun := fun p ↦ (p.1, β₀ • p.2 + B p.1)
      invFun := fun p ↦ (p.1, β₀⁻¹ • (p.2 - B p.1))
      left_inv := fun p ↦ Prod.ext rfl (by simp [smul_smul, hβ₀])
      right_inv := fun p ↦ Prod.ext rfl (by simp [smul_smul, hβ₀])
      map_add' := fun p q ↦ Prod.ext rfl (by simp [smul_add]; abel)
      map_smul' := fun c p ↦ Prod.ext rfl (by simp [smul_add, smul_comm β₀ c])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have himage (E : WeightedFourierSpace (expWeight a) (expWeight_pos a) →ₗ.[ℂ]
      WeightedFourierSpace (expWeight b) (expWeight_pos b)) :
      (((B.toLinearMap +ᵥ (β₀ • E)).graph : Submodule ℂ _) : Set _) =
        (φ.toHomeomorph : _ → _) '' ((E.graph : Submodule ℂ _) : Set _) := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, LinearPMap.vadd_domain,
      LinearPMap.smul_domain, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨hx, h1, h2⟩; subst h1
      refine ⟨(hx : _), E hx, ⟨hx, rfl, rfl⟩, Prod.ext rfl ?_⟩
      dsimp [φ]; rw [← h2, LinearPMap.vadd_apply, LinearPMap.smul_apply, add_comm]; rfl
    · rintro ⟨x', y', ⟨hx', h1, h2⟩, hxy⟩; subst h1
      have hxy' : ((hx' : WeightedFourierSpace (expWeight a) (expWeight_pos a)),
          β₀ • y' + B hx') = (x, y) := hxy
      have hx1 : (hx' : _) = x := congrArg Prod.fst hxy'
      have hy1 : β₀ • y' + B hx' = y := congrArg Prod.snd hxy'
      have hxmem : x ∈ E.domain := hx1 ▸ hx'.2
      refine ⟨⟨x, hxmem⟩, rfl, ?_⟩
      rw [LinearPMap.vadd_apply, LinearPMap.smul_apply]
      have hEeq : E ⟨x, hxmem⟩ = y' := by rw [← h2]; congr 1; exact Subtype.ext hx1.symm
      rw [hEeq, add_comm]; change β₀ • y' + B x = y; rwa [← hx1]
  have hDp_clos : Dp.IsClosable := isClosable_weightedDerivOp _ _ _ _ _ _ _ _
  have hDstd_clos : Dstd.IsClosable := isClosable_weightedDerivOp _ _ _ _ _ _ _ _
  have hgraph : (Dp.closure.graph : Submodule ℂ _) =
      (B.toLinearMap +ᵥ (β₀ • Dstd.closure)).graph := by
    apply SetLike.coe_injective
    rw [← hDp_clos.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe,
      hDp_eq, himage Dstd, ← φ.toHomeomorph.image_closure, ← Submodule.topologicalClosure_coe,
      hDstd_clos.graph_closure_eq_closure_graph, himage Dstd.closure]
  exact LinearPMap.eq_of_eq_graph hgraph

/-- **Repaired Bounded Perturbation Remark** (lines 678–680): under the hypotheses of
`hasCompactParametrices_exp`, any perturbation `β(l) = β₀ * betaStdC l` (`β₀ ≠ 0`),
`α(l) = β₀ * alphaExp γ l + α_hat l` with `‖α_hat l‖ ≤ C * exp(-((a - b)/2) * |l|)` yields a
closed operator `\bar D_{β, α}` with compact parametrices. -/
theorem hasCompactParametrices_perturb {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1)
    {β₀ : ℂ} (hβ₀ : β₀ ≠ 0) {α_hat : ℤ → ℂ}
    (hα_hat : ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℤ, ‖α_hat l‖ ≤ C * Real.exp (-((a - b) / 2) * |(l : ℝ)|)) :
    HasCompactParametrices (weightedDerivOp (expWeight a) (expWeight b)
      (isSummablePosWeight_expWeight (lt_trans hb hab)) (isSummablePosWeight_expWeight hb)
      (fun l ↦ β₀ * betaStdC l) (fun l ↦ β₀ * alphaExp γ l + α_hat l)
      (isConvergentSeq_betaPerturb_diff β₀)
      (alphaCondition_perturb hab hb γ β₀ hα_hat)).closure := by
  obtain ⟨C, hC0, hC⟩ := hα_hat
  rw [closure_weightedDerivOp_perturb_eq hab hb hβ₀ hC0 hC]
  exact ((hasCompactParametrices_exp hγ hab hb hcond_pos hcond_neg).smul hβ₀).vadd_bounded
    (perturbCLM (lt_trans hb hab) α_hat hC0 hC)

end BoundedPerturbation

end Papers.arxiv_2301_08655
