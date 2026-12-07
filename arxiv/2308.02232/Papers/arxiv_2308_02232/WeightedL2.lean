module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xu, Xiuwu Zhu, "Error term in the
   Cohen-Lenstra heuristic via random matrix approach", arXiv:2308.02232,
   https://arxiv.org/abs/2308.02232. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Weighted $\ell^2(\pi)$ Hilbert Spaces and Reversible Markov Operators

This module formalizes the weighted Hilbert spaces $\ell^2(\pi)$ and $\ell^2_{\mathrm{old}}(\pi)$,
the total variation bound $\|\mu\|_{\mathrm{tv}} \le \|\mu\|_\pi$, canonical vectors
(`delta`, `piVec`, `piScale`), and bounded self-adjoint reversible Markov operators `markovOp` on
$\ell^2(\pi)$ from Section 1.3 and Section 2.1 of Xu and Zhu (*Error term in the Cohen-Lenstra
heuristic via random matrix approach*, `arXiv:2308.02232`).

## Main declarations

* **Weighted $\ell^2(\pi)$ space**: `WeightedL2 hπ`, `FunLike` coercion `μ i = √(π i) * μ.toLp i`,
  `toLpEquiv : WeightedL2 hπ ≃ₗᵢ[ℂ] ℓ²(I, ℂ)`, Hilbert space instances (`NormedAddCommGroup`,
  `InnerProductSpace ℂ`, `CompleteSpace`, `[Countable I] → SeparableSpace (WeightedL2 hπ)`),
  `inner_eq_tsum`, `norm_sq_eq_tsum`, `summable_norm_sq_div`, `ofSeq`, and `paperInner`.
* **Old weighted space and unitary equivalence**: `WeightedL2Old hπ`, `WeightedL2Old.toLpEquiv`,
  `WeightedL2Old.inner_eq_tsum`, `WeightedL2Old.norm_sq_eq_tsum`, and
  `phiEquiv : WeightedL2 hπ ≃ₗᵢ[ℂ] WeightedL2Old hπ` sending `μ ↦ (i ↦ μ i / π i)`.
* **Modified total variation norm**: `tvNorm`, `summable_norm_of_weightedL2`, `tvNorm_le_norm`,
  `tvNorm_nonneg`, `tvNorm_smul`, `tvNorm_add_le`, `abs_apply_le_tvNorm`.
* **Canonical vectors and pairings**: `delta`, `piVec`, `dotOne`, `inner_piVec_eq_dotOne`,
  `piScale`, `piScale_memℓp`.
* **Reversible Markov matrices and operators**: `IsMarkovMatrix`, `IsReversible`,
  `IsAperiodicDiag`, `markovPow`, `IsIrreducible`, `IsAperiodic`, `IsAperiodicDiag.isAperiodic`,
  `markovOp`, `markovOp_apply`, `norm_markovOp_le_one`, `isSymmetric_markovOp`,
  `isSelfAdjoint_markovOp`, `markovOp_pow_apply`, `markovOp_pow_delta`, `markovOp_piVec`,
  `phiEquiv_markovOp`.
* **Non-vacuity witness**: `geomWeight`, `lazyReflectedWalk`, and joint verification on `ℕ`.

## Source correspondence

* `Error_term.tex`:
  - Section 1.3 (lines 296--303) and Section 2.1 (lines 384--436): `WeightedL2`,
    `WeightedL2.inner_eq_tsum`, `WeightedL2.norm_sq_eq_tsum`, `WeightedL2.instSeparableSpace`,
    `tvNorm`, `tvNorm_le_norm`, `WeightedL2Old`, `phiEquiv`, `markovOp`, `norm_markovOp_le_one`,
    `isSelfAdjoint_markovOp`, `phiEquiv_markovOp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02232

open Filter Function
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

noncomputable section

/-! ### Private analytic and algebraic helpers -/

section Helpers

private lemma complex_ofReal_sqrt_mul_self {r : ℝ} (hr : 0 ≤ r) :
    (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
  rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt hr]

private lemma complex_star_ofReal (r : ℝ) : starRingEnd ℂ (r : ℂ) = (r : ℂ) :=
  Complex.conj_ofReal r

private lemma separableSpace_complex : TopologicalSpace.SeparableSpace ℂ := by
  let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hcont : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hrange : Set.range φ = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ ⟨(z.re, z.im), Complex.re_add_im z⟩
  rw [← TopologicalSpace.isSeparable_univ_iff, ← hrange]
  exact TopologicalSpace.isSeparable_range hcont

private lemma summable_mul_of_sq_summable {I : Type*} {f g : I → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hg_nn : ∀ i, 0 ≤ g i)
    (hf : Summable fun i ↦ f i ^ 2) (hg : Summable fun i ↦ g i ^ 2) :
    (Summable fun i ↦ f i * g i) ∧
      (∑' i, f i * g i) ^ 2 ≤ (∑' i, f i ^ 2) * (∑' i, g i ^ 2) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hholder := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq hf_nn hg_nn
    (by simpa [Real.rpow_two] using hf) (by simpa [Real.rpow_two] using hg)
  refine ⟨hholder.1, ?_⟩
  have hle : ∑' i, f i * g i ≤
      Real.sqrt (∑' i, f i ^ 2) * Real.sqrt (∑' i, g i ^ 2) := by
    have h2 : ∑' i, f i * g i ≤
        (∑' i, f i ^ 2) ^ (2 : ℝ)⁻¹ * (∑' i, g i ^ 2) ^ (2 : ℝ)⁻¹ := by
      simpa [Real.rpow_two] using hholder.2
    simpa only [← one_div, ← Real.sqrt_eq_rpow] using h2
  have hsq := pow_le_pow_left₀ (tsum_nonneg fun i ↦ mul_nonneg (hf_nn i) (hg_nn i)) hle 2
  rwa [mul_pow, Real.sq_sqrt (tsum_nonneg fun i ↦ sq_nonneg _),
    Real.sq_sqrt (tsum_nonneg fun i ↦ sq_nonneg _)] at hsq

private lemma reversible_symm_kernel_hasSum {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    {P : I → I → ℝ} (hP_row : ∀ i, HasSum (P i) 1)
    (hrev : ∀ i j, π i * P i j = π j * P j i) (j : I) :
    HasSum (fun i ↦ π i * P i j / π j) 1 := by
  have hfun : (fun i ↦ π i * P i j / π j) = P j := by
    ext i; rw [hrev i j, mul_div_cancel_left₀ _ (hπ j).ne']
  rw [hfun]; exact hP_row j

private lemma summable_lp_norm_sq {I : Type*} (x : lp (fun _ : I ↦ ℂ) 2) :
    Summable fun i ↦ ‖x i‖ ^ 2 := by
  have h := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa [Real.rpow_two] using h

private lemma tsum_lp_norm_sq {I : Type*} (x : lp (fun _ : I ↦ ℂ) 2) :
    ∑' i, ‖x i‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := (lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x).symm
  simpa [Real.rpow_two] using h

private lemma tsum_comm_real {I : Type*} {F : I → I → ℝ}
    (hF : Summable fun p : I × I ↦ F p.1 p.2) :
    ∑' j, ∑' i, F i j = ∑' i, ∑' j, F i j :=
  hF.tsum_comm' (fun i ↦ hF.prod_factor i) (fun j ↦ hF.prod_symm.prod_factor j)

private lemma tsum_comm_complex {I : Type*} {F : I → I → ℂ}
    (hF : Summable fun p : I × I ↦ F p.1 p.2) :
    ∑' j, ∑' i, F i j = ∑' i, ∑' j, F i j :=
  hF.tsum_comm' (fun i ↦ hF.prod_factor i) (fun j ↦ hF.prod_symm.prod_factor j)

private lemma reversible_markov_schur_bound {I : Type*} {π : I → ℝ}
    (hπ : ∀ i, 0 < π i) {P : I → I → ℝ}
    (hP_nn : ∀ i j, 0 ≤ P i j) (hP_row : ∀ i, HasSum (P i) 1)
    (hrev : ∀ i j, π i * P i j = π j * P j i)
    (x : lp (fun _ : I ↦ ℂ) 2) :
    (∀ j, Summable fun i ↦
      x i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ)) ∧
      Summable (fun j ↦
        ‖∑' i, x i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ)‖ ^ 2) ∧
      ∑' j, ‖∑' i, x i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ)‖ ^ 2 ≤
        ‖x‖ ^ 2 := by
  have hker : ∀ j, HasSum (fun i ↦ π i * P i j / π j) 1 :=
    reversible_symm_kernel_hasSum hπ hP_row hrev
  have hx2 : Summable fun i ↦ ‖x i‖ ^ 2 := summable_lp_norm_sq x
  have hnorm_term : ∀ i j,
      ‖x i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ)‖ =
        Real.sqrt (π i * P i j / π j) * (Real.sqrt (P i j) * ‖x i‖) := by
    intro i j
    have h1 : Real.sqrt (π i * P i j / π j) * Real.sqrt (P i j) =
        Real.sqrt (π i) * P i j / Real.sqrt (π j) := by
      rw [Real.sqrt_div (mul_nonneg (hπ i).le (hP_nn i j)),
        Real.sqrt_mul (hπ i).le, div_mul_eq_mul_div, mul_assoc,
        Real.mul_self_sqrt (hP_nn i j)]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (hP_nn i j)]
    calc
      ‖x i‖ * Real.sqrt (π i) * P i j / Real.sqrt (π j)
        = (Real.sqrt (π i) * P i j / Real.sqrt (π j)) * ‖x i‖ := by ring
      _ = (Real.sqrt (π i * P i j / π j) * Real.sqrt (P i j)) * ‖x i‖ := by rw [h1]
      _ = Real.sqrt (π i * P i j / π j) * (Real.sqrt (P i j) * ‖x i‖) := by ring
  have hrow_cs : ∀ j,
      (Summable fun i ↦ Real.sqrt (π i * P i j / π j) * (Real.sqrt (P i j) * ‖x i‖)) ∧
      (∑' i, Real.sqrt (π i * P i j / π j) * (Real.sqrt (P i j) * ‖x i‖)) ^ 2 ≤
        ∑' i, P i j * ‖x i‖ ^ 2 := by
    intro j
    have hfg := summable_mul_of_sq_summable
      (f := fun i ↦ Real.sqrt (π i * P i j / π j))
      (g := fun i ↦ Real.sqrt (P i j) * ‖x i‖)
      (fun _ ↦ Real.sqrt_nonneg _)
      (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (by
        simpa only [Real.sq_sqrt (div_nonneg (mul_nonneg (hπ _).le (hP_nn _ j)) (hπ j).le)]
          using (hker j).summable)
      (by
        have hp_le : ∀ i, P i j ≤ 1 := fun i ↦ by
          have h1 : P i j ≤ ∑' k, P i k :=
            (hP_row i).summable.le_tsum j fun k _ ↦ hP_nn i k
          rwa [(hP_row i).tsum_eq] at h1
        refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) hx2
        rw [mul_pow, Real.sq_sqrt (hP_nn i j)]
        exact mul_le_of_le_one_left (sq_nonneg _) (hp_le i))
    have hker_sq : ∑' i, (Real.sqrt (π i * P i j / π j)) ^ 2 = 1 := by
      have heq : (fun i ↦ (Real.sqrt (π i * P i j / π j)) ^ 2) = fun i ↦ π i * P i j / π j :=
        funext fun i ↦ Real.sq_sqrt (div_nonneg (mul_nonneg (hπ i).le (hP_nn i j)) (hπ j).le)
      rw [heq, (hker j).tsum_eq]
    have hg_sq : (fun i ↦ (Real.sqrt (P i j) * ‖x i‖) ^ 2) = fun i ↦ P i j * ‖x i‖ ^ 2 := by
      ext i; rw [mul_pow, Real.sq_sqrt (hP_nn i j)]
    refine ⟨hfg.1, ?_⟩
    have hle := hfg.2
    rw [hker_sq, one_mul, hg_sq] at hle
    exact hle
  have hs_complex : ∀ j,
      Summable fun i ↦ x i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ) := by
    intro j
    refine Summable.of_norm_bounded (hrow_cs j).1 fun i ↦ ?_
    rw [hnorm_term i j]
  have hj_bound : ∀ j,
      ‖∑' i, x i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ)‖ ^ 2 ≤
        ∑' i, P i j * ‖x i‖ ^ 2 := by
    intro j
    have h1 :
        ‖∑' i, x i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ)‖ ≤
          ∑' i, Real.sqrt (π i * P i j / π j) * (Real.sqrt (P i j) * ‖x i‖) := by
      have hsub := norm_tsum_le_tsum_norm (hs_complex j).norm
      refine hsub.trans_eq (tsum_congr fun i ↦ hnorm_term i j)
    calc
      ‖∑' i, x i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ)‖ ^ 2
        ≤ (∑' i, Real.sqrt (π i * P i j / π j) * (Real.sqrt (P i j) * ‖x i‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ ∑' i, P i j * ‖x i‖ ^ 2 := (hrow_cs j).2
  have hprod_sum : Summable fun p : I × I ↦ P p.1 p.2 * ‖x p.1‖ ^ 2 := by
    refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (hP_nn p.1 p.2) (sq_nonneg _)).2 ⟨?_, ?_⟩
    · intro i; exact (hP_row i).summable.mul_right (‖x i‖ ^ 2)
    · have heq : (fun i ↦ ∑' j, P i j * ‖x i‖ ^ 2) = fun i ↦ ‖x i‖ ^ 2 := by
        ext i; rw [tsum_mul_right, (hP_row i).tsum_eq, one_mul]
      rw [heq]; exact hx2
  have hsum_col : Summable fun j ↦ ∑' i, P i j * ‖x i‖ ^ 2 := hprod_sum.prod_symm.prod
  have hsum_j : Summable fun j ↦
      ‖∑' i, x i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hj_bound hsum_col
  have hcomm : ∑' j, ∑' i, P i j * ‖x i‖ ^ 2 = ‖x‖ ^ 2 := by
    calc
      ∑' j, ∑' i, P i j * ‖x i‖ ^ 2 = ∑' i, ∑' j, P i j * ‖x i‖ ^ 2 := tsum_comm_real hprod_sum
      _ = ∑' i, ‖x i‖ ^ 2 := tsum_congr fun i ↦ by rw [tsum_mul_right, (hP_row i).tsum_eq, one_mul]
      _ = ‖x‖ ^ 2 := tsum_lp_norm_sq x
  refine ⟨hs_complex, hsum_j, ?_⟩
  exact (hsum_j.tsum_le_tsum hj_bound hsum_col).trans_eq hcomm

end Helpers

/-! ### Section 1: Weighted Hilbert Space $\ell^2(\pi)$ -/

section WeightedL2Def

/-- The weighted Hilbert space $\ell^2(\pi)$ of complex-valued sequences $\mu : I \to \mathbb{C}$
with $\sum_{i \in I} |\mu(i)|^2 / \pi(i) < \infty$, carrying the strict positivity proof `hπ` on
the weights `π : I → ℝ`. Represented via its canonical isometric identification
`μ ↦ (i ↦ μ(i) / √(π(i)))` with `ℓ²(I, ℂ) = lp (fun _ : I ↦ ℂ) 2`. -/
@[ext]
structure WeightedL2 {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i) : Type _ where
  /-- The underlying `ℓ²(I, ℂ)` sequence `(μ(i) / √(π(i)))_{i ∈ I}`. -/
  toLp : lp (fun _ : I ↦ ℂ) 2

namespace WeightedL2

section Core

variable {I : Type*} {π : I → ℝ} {hπ : ∀ i, 0 < π i}

/-- View `μ : WeightedL2 hπ` as a sequence `I → ℂ` via `μ i = √(π i) * μ.toLp i`. -/
instance instFunLike : FunLike (WeightedL2 hπ) I ℂ where
  coe μ i := (Real.sqrt (π i) : ℂ) * μ.toLp i
  coe_injective := by
    rintro ⟨x⟩ ⟨y⟩ h
    congr 1; ext i
    have hi := congrFun h i
    have hsq : (Real.sqrt (π i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hπ i)).ne'
    exact mul_left_cancel₀ hsq hi

theorem coe_apply (μ : WeightedL2 hπ) (i : I) :
    μ i = (Real.sqrt (π i) : ℂ) * μ.toLp i := rfl

@[ext]
theorem ext_apply {μ ν : WeightedL2 hπ} (h : ∀ i, μ i = ν i) : μ = ν :=
  DFunLike.ext μ ν h

instance instZero : Zero (WeightedL2 hπ) := ⟨⟨0⟩⟩
instance instAdd : Add (WeightedL2 hπ) := ⟨fun μ ν ↦ ⟨μ.toLp + ν.toLp⟩⟩
instance instNeg : Neg (WeightedL2 hπ) := ⟨fun μ ↦ ⟨-μ.toLp⟩⟩
instance instSub : Sub (WeightedL2 hπ) := ⟨fun μ ν ↦ ⟨μ.toLp - ν.toLp⟩⟩
instance instSMulNat : SMul ℕ (WeightedL2 hπ) := ⟨fun n μ ↦ ⟨n • μ.toLp⟩⟩
instance instSMulInt : SMul ℤ (WeightedL2 hπ) := ⟨fun n μ ↦ ⟨n • μ.toLp⟩⟩
instance instSMulComplex : SMul ℂ (WeightedL2 hπ) := ⟨fun c μ ↦ ⟨c • μ.toLp⟩⟩

theorem toLp_injective : Function.Injective (WeightedL2.toLp : WeightedL2 hπ → _) :=
  fun _ _ ↦ WeightedL2.ext

instance instAddCommGroup : AddCommGroup (WeightedL2 hπ) :=
  toLp_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleComplex : Module ℂ (WeightedL2 hπ) :=
  toLp_injective.module ℂ ⟨⟨WeightedL2.toLp, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp, grind =] theorem toLp_zero : (0 : WeightedL2 hπ).toLp = 0 := rfl
@[simp, grind =] theorem toLp_add (μ ν : WeightedL2 hπ) : (μ + ν).toLp = μ.toLp + ν.toLp := rfl
@[simp, grind =] theorem toLp_neg (μ : WeightedL2 hπ) : (-μ).toLp = -μ.toLp := rfl
@[simp, grind =] theorem toLp_sub (μ ν : WeightedL2 hπ) : (μ - ν).toLp = μ.toLp - ν.toLp := rfl
@[simp, grind =] theorem toLp_smul (c : ℂ) (μ : WeightedL2 hπ) : (c • μ).toLp = c • μ.toLp := rfl

/-- Linear equivalence identifying `WeightedL2 hπ` with `ℓ²(I, ℂ)`. -/
@[expose] def toLpLinearEquiv : WeightedL2 hπ ≃ₗ[ℂ] lp (fun _ : I ↦ ℂ) 2 where
  toFun := WeightedL2.toLp
  invFun x := ⟨x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedL2 hπ) :=
  NormedAddCommGroup.induced _ _ (toLpLinearEquiv : WeightedL2 hπ ≃ₗ[ℂ] _)
    toLpLinearEquiv.injective

instance instNormedSpace : NormedSpace ℂ (WeightedL2 hπ) :=
  NormedSpace.induced ℂ _ _ (toLpLinearEquiv : WeightedL2 hπ ≃ₗ[ℂ] _)

instance instInnerProductSpace : InnerProductSpace ℂ (WeightedL2 hπ) :=
  InnerProductSpace.induced (toLpLinearEquiv : WeightedL2 hπ ≃ₗ[ℂ] _)

/-- Canonical linear isometric equivalence `WeightedL2 hπ ≃ₗᵢ[ℂ] ℓ²(I, ℂ)`. -/
@[expose] def toLpEquiv : WeightedL2 hπ ≃ₗᵢ[ℂ] lp (fun _ : I ↦ ℂ) 2 :=
  { toLpLinearEquiv with norm_map' := fun _ ↦ rfl }

@[simp, grind =] theorem toLpEquiv_apply (μ : WeightedL2 hπ) : toLpEquiv μ = μ.toLp := rfl
@[simp, grind =] theorem toLpEquiv_symm_apply (x : lp (fun _ : I ↦ ℂ) 2) :
    (toLpEquiv (hπ := hπ)).symm x = ⟨x⟩ := rfl
@[simp] theorem norm_toLp (μ : WeightedL2 hπ) : ‖μ.toLp‖ = ‖μ‖ := rfl
theorem norm_def (μ : WeightedL2 hπ) : ‖μ‖ = ‖μ.toLp‖ := rfl

instance instCompleteSpace : CompleteSpace (WeightedL2 hπ) :=
  (toLpEquiv (hπ := hπ)).toIsometryEquiv.completeSpace_iff.2 inferInstance

instance instSeparableSpace [Countable I] : TopologicalSpace.SeparableSpace (WeightedL2 hπ) := by
  have : TopologicalSpace.SeparableSpace ℂ := separableSpace_complex
  have : TopologicalSpace.SeparableSpace (lp (fun _ : I ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  exact (toLpEquiv (hπ := hπ)).symm.surjective.denseRange.separableSpace
    (toLpEquiv (hπ := hπ)).symm.continuous

@[simp, grind =] theorem zero_apply (i : I) : (0 : WeightedL2 hπ) i = 0 := by simp [coe_apply]
@[simp, grind =] theorem add_apply (μ ν : WeightedL2 hπ) (i : I) : (μ + ν) i = μ i + ν i := by
  simp [coe_apply, mul_add]
@[simp, grind =] theorem neg_apply (μ : WeightedL2 hπ) (i : I) : (-μ) i = -μ i := by
  simp [coe_apply]
@[simp, grind =] theorem sub_apply (μ ν : WeightedL2 hπ) (i : I) : (μ - ν) i = μ i - ν i := by
  simp [coe_apply, mul_sub]
@[simp, grind =] theorem smul_apply (c : ℂ) (μ : WeightedL2 hπ) (i : I) :
    (c • μ) i = c * μ i := by
  simp only [coe_apply, toLp_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
theorem sum_apply {κ : Type*} (s : Finset κ) (f : κ → WeightedL2 hπ) (i : I) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

theorem toLp_apply_eq_div_sqrt (μ : WeightedL2 hπ) (i : I) :
    μ.toLp i = μ i / (Real.sqrt (π i) : ℂ) := by
  have hsq : (Real.sqrt (π i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hπ i)).ne'
  rw [coe_apply, mul_comm, mul_div_cancel_right₀ _ hsq]

theorem norm_toLp_apply_sq (μ : WeightedL2 hπ) (i : I) :
    ‖μ.toLp i‖ ^ 2 = ‖μ i‖ ^ 2 / π i := by
  rw [coe_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hπ i).le, mul_div_cancel_left₀ _ (hπ i).ne']

/-- For `μ, ν : WeightedL2 hπ`, the weighted summand `μ i * conj (ν i) / π i` is summable. -/
theorem summable_mul_conj_div (μ ν : WeightedL2 hπ) :
    Summable fun i ↦ μ i * conj (ν i) / (π i : ℂ) := by
  have hsum : Summable fun i ↦ ⟪ν.toLp i, μ.toLp i⟫_ℂ := lp.summable_inner ν.toLp μ.toLp
  refine hsum.congr fun i ↦ ?_
  rw [RCLike.inner_apply, coe_apply, coe_apply, map_mul, starRingEnd_apply]
  have hsq : (Real.sqrt (π i) : ℂ) * (Real.sqrt (π i) : ℂ) = (π i : ℂ) :=
    complex_ofReal_sqrt_mul_self (hπ i).le
  have hpi0 : (π i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hπ i).ne'
  have hsr : star (Real.sqrt (π i) : ℂ) = (Real.sqrt (π i) : ℂ) :=
    complex_star_ofReal (Real.sqrt (π i))
  calc
    μ.toLp i * star (ν.toLp i)
      = (μ.toLp i * star (ν.toLp i)) * ((π i : ℂ) / (π i : ℂ)) := by rw [div_self hpi0, mul_one]
    _ = ((Real.sqrt (π i) : ℂ) * μ.toLp i * ((Real.sqrt (π i) : ℂ) * star (ν.toLp i))) /
          (π i : ℂ) := by rw [← hsq]; ring
    _ = ((Real.sqrt (π i) : ℂ) * μ.toLp i * (star (Real.sqrt (π i) : ℂ) * star (ν.toLp i))) /
          (π i : ℂ) := by rw [hsr]

/-- The paper's convention
$\langle \mu, \nu \rangle_\pi = \sum_{i \in I} \mu(i)\overline{\nu(i)} / \pi(i)$
is linear in the first argument and conjugate-linear in the second (matching `inner ℂ ν μ`). -/
@[expose] def paperInner (μ ν : WeightedL2 hπ) : ℂ :=
  ∑' i, μ i * conj (ν i) / (π i : ℂ)

theorem paperInner_def (μ ν : WeightedL2 hπ) :
    paperInner μ ν = ∑' i, μ i * conj (ν i) / (π i : ℂ) := rfl

/-- Lean's Mathlib inner product `⟪μ, ν⟫_ℂ` on `WeightedL2 hπ` equals
`∑' i, conj (μ i) * ν i / π i`. -/
theorem inner_eq_tsum (μ ν : WeightedL2 hπ) :
    ⟪μ, ν⟫_ℂ = ∑' i, conj (μ i) * ν i / (π i : ℂ) := by
  change ⟪μ.toLp, ν.toLp⟫_ℂ = _
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [RCLike.inner_apply, coe_apply, coe_apply, map_mul, starRingEnd_apply]
  have hsq : (Real.sqrt (π i) : ℂ) * (Real.sqrt (π i) : ℂ) = (π i : ℂ) :=
    complex_ofReal_sqrt_mul_self (hπ i).le
  have hpi0 : (π i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hπ i).ne'
  have hsr : star (Real.sqrt (π i) : ℂ) = (Real.sqrt (π i) : ℂ) :=
    complex_star_ofReal (Real.sqrt (π i))
  calc
    ν.toLp i * star (μ.toLp i)
      = (star (μ.toLp i) * ν.toLp i) * ((π i : ℂ) / (π i : ℂ)) := by
          rw [div_self hpi0, mul_one, mul_comm]
    _ = (((Real.sqrt (π i) : ℂ) * star (μ.toLp i)) * ((Real.sqrt (π i) : ℂ) * ν.toLp i)) /
          (π i : ℂ) := by rw [← hsq]; ring
    _ = ((star (Real.sqrt (π i) : ℂ) * star (μ.toLp i)) * ((Real.sqrt (π i) : ℂ) * ν.toLp i)) /
          (π i : ℂ) := by rw [hsr]

theorem paperInner_eq_inner (μ ν : WeightedL2 hπ) : paperInner μ ν = ⟪ν, μ⟫_ℂ := by
  rw [paperInner_def, inner_eq_tsum]
  exact tsum_congr fun i ↦ by rw [mul_comm]

theorem paperInner_eq_conj_inner (μ ν : WeightedL2 hπ) :
    paperInner μ ν = conj ⟪μ, ν⟫_ℂ := by
  rw [paperInner_eq_inner, inner_conj_symm]

/-- Summability of `‖μ i‖ ^ 2 / π i` for every `μ : WeightedL2 hπ`. -/
theorem summable_norm_sq_div (μ : WeightedL2 hπ) :
    Summable fun i ↦ ‖μ i‖ ^ 2 / π i :=
  (summable_lp_norm_sq μ.toLp).congr fun i ↦ norm_toLp_apply_sq μ i

/-- Exact squared-norm identity `‖μ‖ ^ 2 = ∑' i, ‖μ i‖ ^ 2 / π i`. -/
theorem norm_sq_eq_tsum (μ : WeightedL2 hπ) :
    ‖μ‖ ^ 2 = ∑' i, ‖μ i‖ ^ 2 / π i := by
  rw [norm_def, ← tsum_lp_norm_sq μ.toLp]
  exact tsum_congr fun i ↦ norm_toLp_apply_sq μ i

/-- Construct an element of `WeightedL2 hπ` from a sequence `f : I → ℂ` with
`Summable fun i ↦ ‖f i‖ ^ 2 / π i`. -/
@[expose] def ofSeq (f : I → ℂ) (hf : Summable fun i ↦ ‖f i‖ ^ 2 / π i) : WeightedL2 hπ :=
  ⟨⟨fun i ↦ f i / (Real.sqrt (π i) : ℂ), by
    refine memℓp_gen ?_
    refine hf.congr fun i ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hπ i).le]⟩⟩

@[simp, grind =]
theorem ofSeq_apply (f : I → ℂ) (hf : Summable fun i ↦ ‖f i‖ ^ 2 / π i) (i : I) :
    ofSeq (hπ := hπ) f hf i = f i := by
  have hsq : (Real.sqrt (π i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hπ i)).ne'
  change (Real.sqrt (π i) : ℂ) * (f i / (Real.sqrt (π i) : ℂ)) = f i
  exact mul_div_cancel₀ (f i) hsq

theorem ofSeq_norm_sq (f : I → ℂ) (hf : Summable fun i ↦ ‖f i‖ ^ 2 / π i) :
    ‖ofSeq (hπ := hπ) f hf‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 / π i := by
  rw [norm_sq_eq_tsum]
  exact tsum_congr fun i ↦ by rw [ofSeq_apply]

end Core

end WeightedL2

end WeightedL2Def

/-! ### Section 2: The Old Weighted Space $\ell^2_{\mathrm{old}}(\pi)$ and Equivalence $\phi$ -/

section WeightedL2OldDef

/-- The weighted space $\ell^2_{\mathrm{old}}(\pi)$ of complex-valued sequences
`f : I → ℂ` with $\sum_{i \in I} |f(i)|^2 \pi(i) < \infty$, represented isometrically via
`f ↦ (i ↦ √(π i) * f i)` in `ℓ²(I, ℂ)`. -/
@[ext]
structure WeightedL2Old {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i) : Type _ where
  /-- The underlying `ℓ²(I, ℂ)` sequence `(√(π(i)) * f(i))_{i ∈ I}`. -/
  toLp : lp (fun _ : I ↦ ℂ) 2

namespace WeightedL2Old

section Core

variable {I : Type*} {π : I → ℝ} {hπ : ∀ i, 0 < π i}

/-- View `f : WeightedL2Old hπ` as a sequence `I → ℂ` via `f i = f.toLp i / √(π i)`. -/
instance instFunLike : FunLike (WeightedL2Old hπ) I ℂ where
  coe f i := f.toLp i / (Real.sqrt (π i) : ℂ)
  coe_injective := by
    rintro ⟨x⟩ ⟨y⟩ h
    congr 1; ext i
    have hi := congrFun h i
    have hsq : (Real.sqrt (π i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hπ i)).ne'
    have hmul : x i * (Real.sqrt (π i) : ℂ) = y i * (Real.sqrt (π i) : ℂ) :=
      (div_eq_div_iff hsq hsq).1 hi
    exact mul_right_cancel₀ hsq hmul

theorem coe_apply (f : WeightedL2Old hπ) (i : I) :
    f i = f.toLp i / (Real.sqrt (π i) : ℂ) := rfl

@[ext]
theorem ext_apply {f g : WeightedL2Old hπ} (h : ∀ i, f i = g i) : f = g :=
  DFunLike.ext f g h

instance instZero : Zero (WeightedL2Old hπ) := ⟨⟨0⟩⟩
instance instAdd : Add (WeightedL2Old hπ) := ⟨fun f g ↦ ⟨f.toLp + g.toLp⟩⟩
instance instNeg : Neg (WeightedL2Old hπ) := ⟨fun f ↦ ⟨-f.toLp⟩⟩
instance instSub : Sub (WeightedL2Old hπ) := ⟨fun f g ↦ ⟨f.toLp - g.toLp⟩⟩
instance instSMulNat : SMul ℕ (WeightedL2Old hπ) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩
instance instSMulInt : SMul ℤ (WeightedL2Old hπ) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩
instance instSMulComplex : SMul ℂ (WeightedL2Old hπ) := ⟨fun c f ↦ ⟨c • f.toLp⟩⟩

theorem toLp_injective : Function.Injective (WeightedL2Old.toLp : WeightedL2Old hπ → _) :=
  fun _ _ ↦ WeightedL2Old.ext

instance instAddCommGroup : AddCommGroup (WeightedL2Old hπ) :=
  toLp_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleComplex : Module ℂ (WeightedL2Old hπ) :=
  toLp_injective.module ℂ ⟨⟨WeightedL2Old.toLp, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Linear equivalence identifying `WeightedL2Old hπ` with `ℓ²(I, ℂ)`. -/
@[expose] def toLpLinearEquiv : WeightedL2Old hπ ≃ₗ[ℂ] lp (fun _ : I ↦ ℂ) 2 where
  toFun := WeightedL2Old.toLp
  invFun x := ⟨x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedL2Old hπ) :=
  NormedAddCommGroup.induced _ _ (toLpLinearEquiv : WeightedL2Old hπ ≃ₗ[ℂ] _)
    toLpLinearEquiv.injective

instance instNormedSpace : NormedSpace ℂ (WeightedL2Old hπ) :=
  NormedSpace.induced ℂ _ _ (toLpLinearEquiv : WeightedL2Old hπ ≃ₗ[ℂ] _)

instance instInnerProductSpace : InnerProductSpace ℂ (WeightedL2Old hπ) :=
  InnerProductSpace.induced (toLpLinearEquiv : WeightedL2Old hπ ≃ₗ[ℂ] _)

/-- Canonical linear isometric equivalence `WeightedL2Old hπ ≃ₗᵢ[ℂ] ℓ²(I, ℂ)`. -/
@[expose] def toLpEquiv : WeightedL2Old hπ ≃ₗᵢ[ℂ] lp (fun _ : I ↦ ℂ) 2 :=
  { toLpLinearEquiv with norm_map' := fun _ ↦ rfl }

instance instCompleteSpace : CompleteSpace (WeightedL2Old hπ) :=
  (toLpEquiv (hπ := hπ)).toIsometryEquiv.completeSpace_iff.2 inferInstance

@[simp, grind =] theorem zero_apply (i : I) : (0 : WeightedL2Old hπ) i = 0 := by
  change (0 : lp (fun _ : I ↦ ℂ) 2) i / (Real.sqrt (π i) : ℂ) = 0; simp

@[simp, grind =] theorem add_apply (f g : WeightedL2Old hπ) (i : I) :
    (f + g) i = f i + g i := by
  change (f.toLp i + g.toLp i) / (Real.sqrt (π i) : ℂ) =
    f.toLp i / (Real.sqrt (π i) : ℂ) + g.toLp i / (Real.sqrt (π i) : ℂ)
  exact add_div _ _ _

@[simp, grind =] theorem smul_apply (c : ℂ) (f : WeightedL2Old hπ) (i : I) :
    (c • f) i = c * f i := by
  change (c * f.toLp i) / (Real.sqrt (π i) : ℂ) = c * (f.toLp i / (Real.sqrt (π i) : ℂ)); ring

/-- Exact inner product formula `⟪f, g⟫_ℂ = ∑' i, conj (f i) * g i * π i` on `WeightedL2Old hπ`. -/
theorem inner_eq_tsum (f g : WeightedL2Old hπ) :
    ⟪f, g⟫_ℂ = ∑' i, conj (f i) * g i * (π i : ℂ) := by
  change ⟪f.toLp, g.toLp⟫_ℂ = _
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [RCLike.inner_apply, coe_apply, coe_apply, map_div₀, starRingEnd_apply]
  have hsq : (Real.sqrt (π i) : ℂ) * (Real.sqrt (π i) : ℂ) = (π i : ℂ) :=
    complex_ofReal_sqrt_mul_self (hπ i).le
  have hsq_ne : (Real.sqrt (π i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hπ i)).ne'
  have hsr : star (Real.sqrt (π i) : ℂ) = (Real.sqrt (π i) : ℂ) :=
    complex_star_ofReal (Real.sqrt (π i))
  calc
    g.toLp i * star (f.toLp i)
      = (star (f.toLp i) / (Real.sqrt (π i) : ℂ)) * (g.toLp i / (Real.sqrt (π i) : ℂ)) *
          ((Real.sqrt (π i) : ℂ) * (Real.sqrt (π i) : ℂ)) := by field_simp [hsq_ne]
    _ = (star (f.toLp i) / (Real.sqrt (π i) : ℂ)) * (g.toLp i / (Real.sqrt (π i) : ℂ)) *
          (π i : ℂ) := by rw [hsq]
    _ = (star (f.toLp i) / star (Real.sqrt (π i) : ℂ)) * (g.toLp i / (Real.sqrt (π i) : ℂ)) *
          (π i : ℂ) := by rw [hsr]

/-- Exact squared norm formula `‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 * π i` on `WeightedL2Old hπ`. -/
theorem norm_sq_eq_tsum (f : WeightedL2Old hπ) :
    ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 * π i := by
  change ‖f.toLp‖ ^ 2 = _
  rw [← tsum_lp_norm_sq f.toLp]
  refine tsum_congr fun i ↦ ?_
  rw [coe_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt (hπ i).le, div_mul_cancel₀ _ (hπ i).ne']

end Core

end WeightedL2Old

/-- The unitary equivalence $\phi : \ell^2(\pi) \to \ell^2_{\mathrm{old}}(\pi)$ sending
`μ ↦ (i ↦ μ i / π i)`. -/
@[expose] def phiEquiv {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i) :
    WeightedL2 hπ ≃ₗᵢ[ℂ] WeightedL2Old hπ :=
  (WeightedL2.toLpEquiv (hπ := hπ)).trans (WeightedL2Old.toLpEquiv (hπ := hπ)).symm

@[simp, grind =]
theorem phiEquiv_apply {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    (μ : WeightedL2 hπ) (i : I) :
    phiEquiv hπ μ i = μ i / (π i : ℂ) := by
  change μ.toLp i / (Real.sqrt (π i) : ℂ) = ((Real.sqrt (π i) : ℂ) * μ.toLp i) / (π i : ℂ)
  have hsq : (Real.sqrt (π i) : ℂ) * (Real.sqrt (π i) : ℂ) = (π i : ℂ) :=
    complex_ofReal_sqrt_mul_self (hπ i).le
  have hsq_ne : (Real.sqrt (π i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hπ i)).ne'
  rw [← hsq]; field_simp [hsq_ne]

@[simp, grind =]
theorem phiEquiv_symm_apply {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    (f : WeightedL2Old hπ) (i : I) :
    (phiEquiv hπ).symm f i = (π i : ℂ) * f i := by
  change (Real.sqrt (π i) : ℂ) * f.toLp i = (π i : ℂ) * (f.toLp i / (Real.sqrt (π i) : ℂ))
  have hsq : (Real.sqrt (π i) : ℂ) * (Real.sqrt (π i) : ℂ) = (π i : ℂ) :=
    complex_ofReal_sqrt_mul_self (hπ i).le
  have hsq_ne : (Real.sqrt (π i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hπ i)).ne'
  rw [← hsq]; field_simp [hsq_ne]

end WeightedL2OldDef

/-! ### Section 3: Modified Total Variation Norm and Cauchy–Schwarz Bound -/

section TotalVariation

/-- Modified total variation norm `‖μ‖_{tv} := ∑' i, ‖μ i‖` (without the factor `1 / 2`) for any
sequence `μ : I → ℂ`. -/
@[expose] def tvNorm {I : Type*} (μ : I → ℂ) : ℝ := ∑' i, ‖μ i‖

theorem tvNorm_def {I : Type*} (μ : I → ℂ) : tvNorm μ = ∑' i, ‖μ i‖ := rfl
theorem tvNorm_nonneg {I : Type*} (μ : I → ℂ) : 0 ≤ tvNorm μ := tsum_nonneg fun _ ↦ norm_nonneg _
@[simp, grind =] theorem tvNorm_zero {I : Type*} : tvNorm (0 : I → ℂ) = 0 := by simp [tvNorm_def]
theorem tvNorm_neg {I : Type*} (μ : I → ℂ) : tvNorm (-μ) = tvNorm μ := by simp [tvNorm_def]
theorem tvNorm_smul {I : Type*} (c : ℂ) (μ : I → ℂ) :
    tvNorm (fun i ↦ c * μ i) = ‖c‖ * tvNorm μ := by
  simp only [tvNorm_def, norm_mul, tsum_mul_left]

/-- Every `μ ∈ WeightedL2 hπ` is absolutely summable whenever `Summable π`, with
`(∑' i, ‖μ i‖)^2 ≤ (∑' i, π i) * ‖μ‖^2`. -/
theorem summable_norm_and_tvNorm_sq_le {I : Type*} {π : I → ℝ} {hπ : ∀ i, 0 < π i}
    (hπ_sum : Summable π) (μ : WeightedL2 hπ) :
    Summable (fun i ↦ ‖μ i‖) ∧ tvNorm μ ^ 2 ≤ (∑' i, π i) * ‖μ‖ ^ 2 := by
  have hcs := summable_mul_of_sq_summable
    (f := fun i ↦ Real.sqrt (π i)) (g := fun i ↦ ‖μ.toLp i‖)
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ norm_nonneg _)
    (by simpa only [Real.sq_sqrt (hπ _).le] using hπ_sum) (summable_lp_norm_sq μ.toLp)
  have hterm : (fun i ↦ Real.sqrt (π i) * ‖μ.toLp i‖) = fun i ↦ ‖μ i‖ := by
    ext i; rw [WeightedL2.coe_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hpi_eq : ∑' i, Real.sqrt (π i) ^ 2 = ∑' i, π i := tsum_congr fun i ↦ Real.sq_sqrt (hπ i).le
  have hmu_eq : ∑' i, ‖μ.toLp i‖ ^ 2 = ‖μ‖ ^ 2 := tsum_lp_norm_sq μ.toLp
  refine ⟨hterm ▸ hcs.1, ?_⟩
  have hle := hcs.2
  rwa [hterm, ← tvNorm_def, hpi_eq, hmu_eq] at hle

theorem summable_norm_of_weightedL2 {I : Type*} {π : I → ℝ} {hπ : ∀ i, 0 < π i}
    (hπ_sum : Summable π) (μ : WeightedL2 hπ) : Summable fun i ↦ ‖μ i‖ :=
  (summable_norm_and_tvNorm_sq_le hπ_sum μ).1

theorem summable_of_weightedL2 {I : Type*} {π : I → ℝ} {hπ : ∀ i, 0 < π i}
    (hπ_sum : Summable π) (μ : WeightedL2 hπ) : Summable (⇑μ) :=
  Summable.of_norm (summable_norm_of_weightedL2 hπ_sum μ)

/-- **Cauchy–Schwarz total variation bound**: for a probability weight `HasSum π 1`,
`tvNorm μ ≤ ‖μ‖` for every `μ ∈ WeightedL2 hπ`. -/
theorem tvNorm_le_norm {I : Type*} {π : I → ℝ} {hπ : ∀ i, 0 < π i}
    (hπ_one : HasSum π 1) (μ : WeightedL2 hπ) : tvNorm μ ≤ ‖μ‖ := by
  have hsq := (summable_norm_and_tvNorm_sq_le hπ_one.summable μ).2
  rw [hπ_one.tsum_eq, one_mul] at hsq
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg μ) hsq

theorem tvNorm_add_le {I : Type*} {μ ν : I → ℂ}
    (hμ : Summable fun i ↦ ‖μ i‖) (hν : Summable fun i ↦ ‖ν i‖) :
    tvNorm (μ + ν) ≤ tvNorm μ + tvNorm ν := by
  have hadd : Summable fun i ↦ ‖μ i‖ + ‖ν i‖ := hμ.add hν
  have hsum : Summable fun i ↦ ‖(μ + ν) i‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ norm_add_le (μ i) (ν i)) hadd
  calc
    tvNorm (μ + ν) = ∑' i, ‖(μ + ν) i‖ := rfl
    _ ≤ ∑' i, (‖μ i‖ + ‖ν i‖) := hsum.tsum_le_tsum (fun i ↦ norm_add_le (μ i) (ν i)) hadd
    _ = tvNorm μ + tvNorm ν := hμ.tsum_add hν

theorem tvNorm_sub_le {I : Type*} {μ ν : I → ℂ}
    (hμ : Summable fun i ↦ ‖μ i‖) (hν : Summable fun i ↦ ‖ν i‖) :
    tvNorm (μ - ν) ≤ tvNorm μ + tvNorm ν := by
  rw [sub_eq_add_neg]
  have hneg : Summable fun i ↦ ‖(-ν) i‖ := by simpa using hν
  exact (tvNorm_add_le hμ hneg).trans_eq (by simp [tvNorm_neg])

theorem abs_tvNorm_sub_le_tvNorm_sub {I : Type*} {μ ν : I → ℂ}
    (hμ : Summable fun i ↦ ‖μ i‖) (hν : Summable fun i ↦ ‖ν i‖) :
    |tvNorm μ - tvNorm ν| ≤ tvNorm (μ - ν) := by
  have hsub : Summable fun i ↦ ‖(μ - ν) i‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ norm_sub_le (μ i) (ν i)) (hμ.add hν)
  have h1 : tvNorm μ ≤ tvNorm ν + tvNorm (μ - ν) := by
    have h := tvNorm_add_le hν hsub
    have hsum : ν + (μ - ν) = μ := add_sub_cancel ν μ
    rwa [hsum] at h
  have h2 : tvNorm ν ≤ tvNorm μ + tvNorm (μ - ν) := by
    have hsub' : Summable fun i ↦ ‖(ν - μ) i‖ := hsub.congr fun i ↦ norm_sub_rev (μ i) (ν i)
    have h := tvNorm_add_le hμ hsub'
    have hsum : μ + (ν - μ) = ν := add_sub_cancel μ ν
    have hneg : tvNorm (ν - μ) = tvNorm (μ - ν) := by
      simp only [tvNorm_def, Pi.sub_apply, norm_sub_rev]
    rw [hsum, hneg] at h; exact h
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem abs_apply_le_tvNorm {I : Type*} {μ : I → ℂ} (hμ : Summable fun i ↦ ‖μ i‖) (i : I) :
    ‖μ i‖ ≤ tvNorm μ :=
  hμ.le_tsum i fun _ _ ↦ norm_nonneg _

end TotalVariation

/-! ### Section 4: Canonical Vectors (`delta`, `piVec`, `piScale`) and Pairings -/

section CanonicalVectors

variable {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)

/-- The point-mass vector `δ_i ∈ WeightedL2 hπ` with `(delta hπ i) j = if j = i then 1 else 0`. -/
@[expose] def delta [DecidableEq I] (i : I) : WeightedL2 hπ :=
  ⟨lp.single 2 i ((Real.sqrt (π i) : ℂ)⁻¹)⟩

@[simp, grind =]
theorem delta_apply [DecidableEq I] (i j : I) :
    delta hπ i j = if j = i then 1 else 0 := by
  change (Real.sqrt (π j) : ℂ) * lp.single (E := fun _ : I ↦ ℂ) 2 i ((Real.sqrt (π i) : ℂ)⁻¹) j =
    if j = i then 1 else 0
  by_cases h : j = i
  · subst h
    have hsq_ne : (Real.sqrt (π j) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hπ j)).ne'
    rw [lp.single_apply, Pi.single_eq_same]; simp [mul_inv_cancel₀ hsq_ne]
  · rw [lp.single_apply, Pi.single_eq_of_ne h]; simp [h]

theorem delta_norm_sq [DecidableEq I] (i : I) : ‖delta hπ i‖ ^ 2 = (π i)⁻¹ := by
  change ‖lp.single (E := fun _ : I ↦ ℂ) 2 i ((Real.sqrt (π i) : ℂ)⁻¹)‖ ^ 2 = (π i)⁻¹
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (hπ i).le]

theorem delta_norm [DecidableEq I] (i : I) : ‖delta hπ i‖ = (Real.sqrt (π i))⁻¹ := by
  change ‖lp.single (E := fun _ : I ↦ ℂ) 2 i ((Real.sqrt (π i) : ℂ)⁻¹)‖ = (Real.sqrt (π i))⁻¹
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The stationary distribution vector `π ∈ WeightedL2 hπ` when `Summable π`. -/
@[expose] def piVec (hπ_sum : Summable π) : WeightedL2 hπ :=
  WeightedL2.ofSeq (fun i ↦ (π i : ℂ)) (by
    refine hπ_sum.congr fun i ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hπ i).le, sq, mul_div_cancel_right₀ _ (hπ i).ne'])

@[simp, grind =]
theorem piVec_apply (hπ_sum : Summable π) (i : I) :
    piVec hπ hπ_sum i = (π i : ℂ) := WeightedL2.ofSeq_apply _ _ i

theorem piVec_norm_sq (hπ_sum : Summable π) : ‖piVec hπ hπ_sum‖ ^ 2 = ∑' i, π i := by
  rw [piVec, WeightedL2.ofSeq_norm_sq]
  exact tsum_congr fun i ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hπ i).le, sq, mul_div_cancel_right₀ _ (hπ i).ne']

theorem piVec_norm_eq_one (hπ_one : HasSum π 1) : ‖piVec hπ hπ_one.summable‖ = 1 := by
  have hsq : ‖piVec hπ hπ_one.summable‖ ^ 2 = 1 ^ 2 := by
    rw [piVec_norm_sq hπ hπ_one.summable, hπ_one.tsum_eq, one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 hsq

/-- Pairing `μ · 1 := ∑' i, μ i` for `μ : WeightedL2 hπ`. -/
@[expose] def dotOne (μ : WeightedL2 hπ) : ℂ := ∑' i, μ i
theorem dotOne_def (μ : WeightedL2 hπ) : dotOne hπ μ = ∑' i, μ i := rfl
theorem dotOne_zero : dotOne hπ 0 = 0 := by simp [dotOne_def]

theorem dotOne_add (hπ_sum : Summable π) (μ ν : WeightedL2 hπ) :
    dotOne hπ (μ + ν) = dotOne hπ μ + dotOne hπ ν := by
  simp only [dotOne_def, WeightedL2.add_apply]
  exact (summable_of_weightedL2 hπ_sum μ).tsum_add (summable_of_weightedL2 hπ_sum ν)

theorem dotOne_smul (c : ℂ) (μ : WeightedL2 hπ) :
    dotOne hπ (c • μ) = c * dotOne hπ μ := by
  simp only [dotOne_def, WeightedL2.smul_apply, tsum_mul_left]

theorem dotOne_delta [DecidableEq I] (i : I) : dotOne hπ (delta hπ i) = 1 := by
  rw [dotOne_def, tsum_eq_single i]
  · simp
  · intro j hj; simp [hj]

theorem dotOne_piVec (hπ_one : HasSum π 1) : dotOne hπ (piVec hπ hπ_one.summable) = 1 := by
  rw [dotOne_def]
  simpa using (Complex.hasSum_ofReal.mpr hπ_one).tsum_eq

/-- For `μ : WeightedL2 hπ` with `Summable π`, `⟪piVec hπ hπ_sum, μ⟫_ℂ = dotOne hπ μ`. -/
theorem inner_piVec_eq_dotOne (hπ_sum : Summable π) (μ : WeightedL2 hπ) :
    ⟪piVec hπ hπ_sum, μ⟫_ℂ = dotOne hπ μ := by
  rw [WeightedL2.inner_eq_tsum, dotOne_def]
  exact tsum_congr fun i ↦ by
    rw [piVec_apply, complex_star_ofReal, mul_comm (π i : ℂ) (μ i),
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (hπ i).ne')]

theorem inner_eq_conj_dotOne (hπ_sum : Summable π) (μ : WeightedL2 hπ) :
    ⟪μ, piVec hπ hπ_sum⟫_ℂ = conj (dotOne hπ μ) := by
  rw [← inner_conj_symm, inner_piVec_eq_dotOne]

theorem paperInner_piVec_eq_dotOne (hπ_sum : Summable π) (μ : WeightedL2 hπ) :
    WeightedL2.paperInner μ (piVec hπ hπ_sum) = dotOne hπ μ := by
  rw [WeightedL2.paperInner_eq_inner, inner_piVec_eq_dotOne]

theorem norm_dotOne_le (hπ_one : HasSum π 1) (μ : WeightedL2 hπ) : ‖dotOne hπ μ‖ ≤ ‖μ‖ := by
  rw [← inner_piVec_eq_dotOne hπ hπ_one.summable μ]
  calc
    ‖⟪piVec hπ hπ_one.summable, μ⟫_ℂ‖ ≤ ‖piVec hπ hπ_one.summable‖ * ‖μ‖ :=
      norm_inner_le_norm _ _
    _ = ‖μ‖ := by rw [piVec_norm_eq_one hπ hπ_one, one_mul]

/-- The sequence `i ↦ π(i) * g(i)` belongs to `WeightedL2 hπ` whenever
`Summable fun i ↦ ‖g i‖ ^ 2 * π i`. -/
theorem piScale_memℓp {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    (g : I → ℂ) (hg : Summable fun i ↦ ‖g i‖ ^ 2 * π i) :
    Summable fun i ↦ ‖(π i : ℂ) * g i‖ ^ 2 / π i :=
  hg.congr fun i ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hπ i).le, mul_pow, sq, sq]
    have hpi : π i ≠ 0 := (hπ i).ne'
    field_simp [hpi]

/-- Construct `μ = (π(i) * g(i))_{i ∈ I}` in `WeightedL2 hπ` from `g : I → ℂ` satisfying
`Summable fun i ↦ ‖g i‖ ^ 2 * π i`. -/
@[expose] def piScale (g : I → ℂ) (hg : Summable fun i ↦ ‖g i‖ ^ 2 * π i) : WeightedL2 hπ :=
  WeightedL2.ofSeq (fun i ↦ (π i : ℂ) * g i) (piScale_memℓp hπ g hg)

@[simp, grind =]
theorem piScale_apply (g : I → ℂ) (hg : Summable fun i ↦ ‖g i‖ ^ 2 * π i) (i : I) :
    piScale hπ g hg i = (π i : ℂ) * g i := WeightedL2.ofSeq_apply _ _ i

end CanonicalVectors

/-! ### Section 5: Reversible Markov Matrices and Operators on $\ell^2(\pi)$ -/

section MarkovOperators

variable {I : Type*}

/-- A stochastic (Markov) transition matrix `P : I → I → ℝ`: nonnegative entries and row sums
`HasSum (P i) 1` for every `i : I`. -/
structure IsMarkovMatrix (P : I → I → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  row_hasSum : ∀ i, HasSum (P i) 1

theorem IsMarkovMatrix.row_summable {P : I → I → ℝ} (hP : IsMarkovMatrix P) (i : I) :
    Summable (P i) := (hP.row_hasSum i).summable
theorem IsMarkovMatrix.row_tsum {P : I → I → ℝ} (hP : IsMarkovMatrix P) (i : I) :
    ∑' j, P i j = 1 := (hP.row_hasSum i).tsum_eq
theorem IsMarkovMatrix.le_one {P : I → I → ℝ} (hP : IsMarkovMatrix P) (i j : I) : P i j ≤ 1 := by
  have hle : P i j ≤ ∑' k, P i k := (hP.row_summable i).le_tsum j fun k _ ↦ hP.nonneg i k
  rwa [hP.row_tsum i] at hle

/-- Detailed balance (reversibility) of `P` with respect to `π`: `π i * P i j = π j * P j i`. -/
@[expose] def IsReversible (P : I → I → ℝ) (π : I → ℝ) : Prop :=
  ∀ i j, π i * P i j = π j * P j i

theorem isReversible_def (P : I → I → ℝ) (π : I → ℝ) :
    IsReversible P π = (∀ i j, π i * P i j = π j * P j i) := rfl

@[simp, grind =]
theorem isReversible_iff {P : I → I → ℝ} {π : I → ℝ} :
    IsReversible P π ↔ ∀ i j, π i * P i j = π j * P j i := Iff.rfl

/-- A sufficient aperiodicity predicate: positive diagonal entries `0 < P i i` for all `i`. -/
@[expose] def IsAperiodicDiag (P : I → I → ℝ) : Prop := ∀ i, 0 < P i i

/-- Column sums of a reversible Markov matrix give `π` as a stationary measure. -/
theorem IsReversible.stationary_hasSum {P : I → I → ℝ} {π : I → ℝ}
    (hP : IsMarkovMatrix P) (hrev : IsReversible P π) (j : I) :
    HasSum (fun i ↦ π i * P i j) (π j) := by
  have hfun : (fun i ↦ π i * P i j) = fun i ↦ π j * P j i := funext fun i ↦ hrev i j
  rw [hfun]; simpa only [mul_one] using (hP.row_hasSum j).mul_left (π j)

theorem IsReversible.stationary_tsum {P : I → I → ℝ} {π : I → ℝ}
    (hP : IsMarkovMatrix P) (hrev : IsReversible P π) (j : I) :
    ∑' i, π i * P i j = π j := (hrev.stationary_hasSum hP j).tsum_eq

/-- The `n`-step transition kernel `P^n(i, j)` of a stochastic matrix `P : I → I → ℝ`. -/
@[expose] def markovPow (P : I → I → ℝ) : ℕ → I → I → ℝ
  | 0, i, j => by classical exact if i = j then 1 else 0
  | n + 1, i, j => ∑' k, markovPow P n i k * P k j

@[simp, grind =]
theorem markovPow_zero (P : I → I → ℝ) [DecidableEq I] (i j : I) :
    markovPow P 0 i j = if i = j then 1 else 0 := by classical simp [markovPow]

theorem markovPow_succ (P : I → I → ℝ) (n : ℕ) (i j : I) :
    markovPow P (n + 1) i j = ∑' k, markovPow P n i k * P k j := rfl

theorem markovPow_one (P : I → I → ℝ) (i j : I) : markovPow P 1 i j = P i j := by
  classical
  rw [markovPow_succ]; simp only [markovPow_zero, ite_mul, one_mul, zero_mul]
  exact tsum_ite_eq' i (fun k ↦ P k j)

theorem markovPow_nonneg {P : I → I → ℝ} (hP : IsMarkovMatrix P) :
    ∀ n i j, 0 ≤ markovPow P n i j := by
  intro n; induction n with
  | zero => intro i j; classical simp [markovPow_zero]; split_ifs <;> norm_num
  | succ n ih => exact fun i j ↦ tsum_nonneg fun k ↦ mul_nonneg (ih i k) (hP.nonneg k j)

theorem markovPow_isMarkovMatrix {P : I → I → ℝ} (hP : IsMarkovMatrix P) :
    ∀ n, IsMarkovMatrix (markovPow P n)
  | 0 => by
    classical
    refine ⟨markovPow_nonneg hP 0, fun i ↦ ?_⟩
    have hfun : markovPow P 0 i = fun j ↦ if i = j then 1 else 0 :=
      funext fun j ↦ by simp [markovPow_zero]
    rw [hfun]; exact hasSum_ite_eq' i (1 : ℝ)
  | n + 1 => by
    have ih := markovPow_isMarkovMatrix hP n
    refine ⟨markovPow_nonneg hP (n + 1), fun i ↦ ?_⟩
    have hprod : Summable fun p : I × I ↦ markovPow P n i p.1 * P p.1 p.2 := by
      refine (summable_prod_of_nonneg fun p ↦
        mul_nonneg (ih.nonneg i p.1) (hP.nonneg p.1 p.2)).2 ⟨?_, ?_⟩
      · intro k; exact (hP.row_summable k).mul_left (markovPow P n i k)
      · have heq : (fun k ↦ ∑' j, markovPow P n i k * P k j) = markovPow P n i := by
          ext k; rw [tsum_mul_left, hP.row_tsum k, mul_one]
        rw [heq]; exact ih.row_summable i
    have hcomm : ∑' p : I × I, markovPow P n i p.1 * P p.1 p.2 = 1 := by
      calc
        ∑' p : I × I, markovPow P n i p.1 * P p.1 p.2
          = ∑' k, ∑' j, markovPow P n i k * P k j :=
            hprod.tsum_prod' fun k ↦ (hP.row_summable k).mul_left (markovPow P n i k)
        _ = ∑' k, markovPow P n i k := tsum_congr fun k ↦ by
            rw [tsum_mul_left, hP.row_tsum k, mul_one]
        _ = 1 := ih.row_tsum i
    have hswap_sum : (∑' p : I × I, markovPow P n i p.swap.1 * P p.swap.1 p.swap.2) = 1 := by
      calc
        (∑' p : I × I, markovPow P n i p.swap.1 * P p.swap.1 p.swap.2)
          = ∑' p : I × I, markovPow P n i ((Equiv.prodComm I I) p).1 *
              P ((Equiv.prodComm I I) p).1 ((Equiv.prodComm I I) p).2 := rfl
        _ = ∑' p : I × I, markovPow P n i p.1 * P p.1 p.2 :=
            (Equiv.prodComm I I).tsum_eq fun p : I × I ↦ markovPow P n i p.1 * P p.1 p.2
        _ = 1 := hcomm
    have hfib : HasSum (fun j ↦ ∑' k, markovPow P n i k * P k j)
        (∑' p : I × I, markovPow P n i p.swap.1 * P p.swap.1 p.swap.2) :=
      hprod.prod_symm.hasSum.prod_fiberwise fun j ↦ (hprod.prod_symm.prod_factor j).hasSum
    rwa [hswap_sum] at hfib

theorem markovPow_add {P : I → I → ℝ} (hP : IsMarkovMatrix P) (m n : ℕ) (i j : I) :
    markovPow P (m + n) i j = ∑' k, markovPow P m i k * markovPow P n k j := by
  induction n generalizing i j with
  | zero =>
    classical
    simp only [Nat.add_zero, markovPow_zero, mul_ite, mul_one, mul_zero]
    exact (tsum_ite_eq j (fun k ↦ markovPow P m i k)).symm
  | succ n ih =>
    have hPm := markovPow_isMarkovMatrix hP m
    have hPn := markovPow_isMarkovMatrix hP n
    have hprod :
        Summable fun p : I × I ↦ markovPow P m i p.1 * (markovPow P n p.1 p.2 * P p.2 j) := by
      refine (summable_prod_of_nonneg fun p ↦
        mul_nonneg (hPm.nonneg i p.1) (mul_nonneg (hPn.nonneg p.1 p.2) (hP.nonneg p.2 j))).2
        ⟨?_, ?_⟩
      · intro k
        refine Summable.of_nonneg_of_le
          (fun l ↦ mul_nonneg (hPm.nonneg i k) (mul_nonneg (hPn.nonneg k l) (hP.nonneg l j)))
          (fun l ↦ mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (hPn.nonneg k l) (hP.le_one l j)) (hPm.nonneg i k))
          ((hPn.row_summable k).mul_left (markovPow P m i k))
      · have hle : ∀ k, (∑' l, markovPow P m i k * (markovPow P n k l * P l j)) ≤
            markovPow P m i k := by
          intro k
          have hsum_l : Summable fun l ↦ markovPow P n k l * P l j :=
            Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (hPn.nonneg k l) (hP.nonneg l j))
              (fun l ↦ mul_le_of_le_one_right (hPn.nonneg k l) (hP.le_one l j))
              (hPn.row_summable k)
          rw [tsum_mul_left]
          refine mul_le_of_le_one_right (hPm.nonneg i k) ?_
          calc
            ∑' l, markovPow P n k l * P l j ≤ ∑' l, markovPow P n k l :=
              hsum_l.tsum_le_tsum (fun l ↦ mul_le_of_le_one_right (hPn.nonneg k l) (hP.le_one l j))
                (hPn.row_summable k)
            _ = 1 := hPn.row_tsum k
        exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦
          mul_nonneg (hPm.nonneg i _) (mul_nonneg (hPn.nonneg _ _) (hP.nonneg _ j))) hle
          (hPm.row_summable i)
    calc
      markovPow P (m + (n + 1)) i j = ∑' l, markovPow P (m + n) i l * P l j := rfl
      _ = ∑' l, (∑' k, markovPow P m i k * markovPow P n k l) * P l j :=
          tsum_congr fun l ↦ by rw [ih i l]
      _ = ∑' l, ∑' k, markovPow P m i k * (markovPow P n k l * P l j) := by
          refine tsum_congr fun l ↦ ?_
          have hsum_k : Summable fun k ↦ markovPow P m i k * markovPow P n k l :=
            Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hPm.nonneg i k) (hPn.nonneg k l))
              (fun k ↦ mul_le_of_le_one_right (hPm.nonneg i k) (hPn.le_one k l))
              (hPm.row_summable i)
          rw [← hsum_k.tsum_mul_right]
          exact tsum_congr fun k ↦ mul_assoc _ _ _
      _ = ∑' k, ∑' l, markovPow P m i k * (markovPow P n k l * P l j) :=
          tsum_comm_real hprod
      _ = ∑' k, markovPow P m i k * markovPow P (n + 1) k j :=
          tsum_congr fun k ↦ by rw [tsum_mul_left, markovPow_succ]

theorem markovPow_succ_comm {P : I → I → ℝ} (hP : IsMarkovMatrix P) (n : ℕ) (i j : I) :
    markovPow P (n + 1) i j = ∑' k, P i k * markovPow P n k j := by
  rw [Nat.add_comm n 1, markovPow_add hP 1 n i j]
  exact tsum_congr fun k ↦ by rw [markovPow_one]

theorem markovPow_isReversible {P : I → I → ℝ} {π : I → ℝ} (hP : IsMarkovMatrix P)
    (hrev : IsReversible P π) : ∀ n, IsReversible (markovPow P n) π
  | 0 => by
    classical
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · simp only [markovPow_zero, h, Ne.symm h, ↓reduceIte, mul_zero]
  | n + 1 => by
    have ih := markovPow_isReversible hP hrev n
    have hPn := markovPow_isMarkovMatrix hP n
    intro i j
    have hs_l : Summable fun k ↦ markovPow P n i k * P k j :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hPn.nonneg i k) (hP.nonneg k j))
        (fun k ↦ mul_le_of_le_one_right (hPn.nonneg i k) (hP.le_one k j)) (hPn.row_summable i)
    have hsum_r : Summable fun k ↦ P j k * markovPow P n k i :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hP.nonneg j k) (hPn.nonneg k i))
        (fun k ↦ mul_le_of_le_one_right (hP.nonneg j k) (hPn.le_one k i)) (hP.row_summable j)
    rw [markovPow_succ, markovPow_succ_comm hP n j i, ← hs_l.tsum_mul_left, ← hsum_r.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    calc
      π i * (markovPow P n i k * P k j) = (π i * markovPow P n i k) * P k j := by ring
      _ = (π k * markovPow P n k i) * P k j := by rw [ih i k]
      _ = (π k * P k j) * markovPow P n k i := by ring
      _ = (π j * P j k) * markovPow P n k i := by rw [hrev k j]
      _ = π j * (P j k * markovPow P n k i) := by ring

/-- Irreducibility of `P`: every state `j` is reachable from `i` in `n ≥ 1` steps. -/
@[expose] def IsIrreducible (P : I → I → ℝ) : Prop :=
  ∀ i j : I, ∃ n : ℕ, 0 < n ∧ 0 < markovPow P n i j

/-- Aperiodicity of `P`: every state `i` has period `1`, i.e., `gcd {n ≥ 1 | P^n(i, i) > 0} = 1`
(every common divisor `d` of all return times `n ≥ 1` with `0 < markovPow P n i i` equals `1`). -/
@[expose] def IsAperiodic (P : I → I → ℝ) : Prop :=
  ∀ i : I, ∀ d : ℕ, (∀ n : ℕ, 0 < n → 0 < markovPow P n i i → d ∣ n) → d = 1

theorem isAperiodic_def (P : I → I → ℝ) : IsAperiodic P =
    (∀ i : I, ∀ d : ℕ, (∀ n : ℕ, 0 < n → 0 < markovPow P n i i → d ∣ n) → d = 1) := rfl

/-- Positive diagonal entries (`IsAperiodicDiag P`) imply general aperiodicity (`IsAperiodic P`). -/
theorem IsAperiodicDiag.isAperiodic {P : I → I → ℝ} (h : IsAperiodicDiag P) : IsAperiodic P :=
  fun i _ hd ↦ Nat.dvd_one.mp (hd 1 one_pos (by rw [markovPow_one]; exact h i))

section Operator

variable {π : I → ℝ} (hπ : ∀ i, 0 < π i) {P : I → I → ℝ}

/-- Underlying sequence map of `markovOp` on `WeightedL2 hπ`. -/
def markovOpFun (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (μ : WeightedL2 hπ) : WeightedL2 hπ :=
  ⟨⟨fun j ↦ ∑' i, μ.toLp i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ), by
    have hschur := reversible_markov_schur_bound hπ hP.nonneg hP.row_hasSum hrev μ.toLp
    refine memℓp_gen ?_
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hschur.2.1⟩⟩

/-- The bounded linear operator `μ ↦ μ P` on `WeightedL2 hπ` induced by a reversible Markov
transition matrix `P`, with operator norm `≤ 1`. -/
def markovOp (hP : IsMarkovMatrix P) (hrev : IsReversible P π) :
    WeightedL2 hπ →L[ℂ] WeightedL2 hπ :=
  LinearMap.mkContinuous
    { toFun := markovOpFun hπ hP hrev
      map_add' := fun μ ν ↦ by
        apply WeightedL2.ext; ext j
        have hschur_μ := reversible_markov_schur_bound hπ hP.nonneg hP.row_hasSum hrev μ.toLp
        have hschur_ν := reversible_markov_schur_bound hπ hP.nonneg hP.row_hasSum hrev ν.toLp
        change (∑' i, (μ + ν).toLp i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) /
            (Real.sqrt (π j) : ℂ)) =
          (∑' i, μ.toLp i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ)) +
            ∑' i, ν.toLp i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ)
        rw [← (hschur_μ.1 j).tsum_add (hschur_ν.1 j)]
        refine tsum_congr fun i ↦ ?_
        rw [WeightedL2.toLp_add, lp.coeFn_add, Pi.add_apply]; ring
      map_smul' := fun c μ ↦ by
        apply WeightedL2.ext; ext j
        change (∑' i, (c • μ).toLp i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) /
            (Real.sqrt (π j) : ℂ)) =
          c * ∑' i, μ.toLp i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ)
        rw [← tsum_mul_left]
        refine tsum_congr fun i ↦ ?_
        rw [WeightedL2.toLp_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }
    1
    fun μ ↦ by
      rw [one_mul]
      have hschur := reversible_markov_schur_bound hπ hP.nonneg hP.row_hasSum hrev μ.toLp
      change ‖(markovOpFun hπ hP hrev μ).toLp‖ ≤ ‖μ‖
      refine lp.norm_le_of_tsum_le (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (norm_nonneg μ) ?_
      have hb : ∑' j, ‖((markovOpFun hπ hP hrev μ).toLp j)‖ ^ (2 : ℝ≥0∞).toReal ≤
          ‖μ‖ ^ (2 : ℝ≥0∞).toReal := by
        have hb' := hschur.2.2
        change ∑' j, ‖∑' i, μ.toLp i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) /
            (Real.sqrt (π j) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖μ.toLp‖ ^ (2 : ℝ≥0∞).toReal
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hb'
      exact hb

theorem summable_mul_trans (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (μ : WeightedL2 hπ) (j : I) : Summable fun i ↦ μ i * (P i j : ℂ) := by
  have hschur := reversible_markov_schur_bound hπ hP.nonneg hP.row_hasSum hrev μ.toLp
  have hmul := (hschur.1 j).mul_left (Real.sqrt (π j) : ℂ)
  refine hmul.congr fun i ↦ ?_
  have hsq_ne : (Real.sqrt (π j) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hπ j)).ne'
  rw [WeightedL2.coe_apply]
  field_simp [hsq_ne]

@[simp, grind =]
theorem markovOp_apply (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (μ : WeightedL2 hπ) (j : I) :
    markovOp hπ hP hrev μ j = ∑' i, μ i * (P i j : ℂ) := by
  have hschur := reversible_markov_schur_bound hπ hP.nonneg hP.row_hasSum hrev μ.toLp
  change (Real.sqrt (π j) : ℂ) *
      (∑' i, μ.toLp i * (Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ)) =
    ∑' i, μ i * (P i j : ℂ)
  rw [← (hschur.1 j).tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  have hsq_ne : (Real.sqrt (π j) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hπ j)).ne'
  rw [WeightedL2.coe_apply]
  field_simp [hsq_ne]

/-- `markovOp` is a contraction on `WeightedL2 hπ`: `‖markovOp hπ hP hrev‖ ≤ 1`. -/
theorem norm_markovOp_le_one (hP : IsMarkovMatrix P) (hrev : IsReversible P π) :
    ‖markovOp hπ hP hrev‖ ≤ 1 :=
  (LinearMap.mkContinuous_norm_le _ zero_le_one _ : ‖markovOp hπ hP hrev‖ ≤ 1)

/-- **Symmetry of `markovOp`**: detailed balance implies `⟪markovOp μ, ν⟫_ℂ = ⟪μ, markovOp ν⟫_ℂ`. -/
theorem isSymmetric_markovOp (hP : IsMarkovMatrix P) (hrev : IsReversible P π) :
    (markovOp hπ hP hrev : WeightedL2 hπ →ₗ[ℂ] WeightedL2 hπ).IsSymmetric := by
  intro μ ν
  have hprod : Summable fun p : I × I ↦
      conj (μ.toLp p.1) * ν.toLp p.2 * (Real.sqrt (π p.1 * P p.1 p.2 / π p.2) : ℂ) *
        (Real.sqrt (P p.1 p.2) : ℂ) := by
    have hbnd : ∀ p : I × I,
        ‖conj (μ.toLp p.1) * ν.toLp p.2 * (Real.sqrt (π p.1 * P p.1 p.2 / π p.2) : ℂ) *
          (Real.sqrt (P p.1 p.2) : ℂ)‖ ≤
          (1 / 2 : ℝ) * (‖μ.toLp p.1‖ ^ 2 * P p.1 p.2 +
            ‖ν.toLp p.2‖ ^ 2 * (π p.1 * P p.1 p.2 / π p.2)) := by
      intro ⟨i, j⟩
      have hsq_le : ∀ a b : ℝ, a * b ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := fun a b ↦ by
        nlinarith [sq_nonneg (a - b)]
      have h1 : ‖conj (μ.toLp i) * ν.toLp j * (Real.sqrt (π i * P i j / π j) : ℂ) *
          (Real.sqrt (P i j) : ℂ)‖ =
          (‖μ.toLp i‖ * Real.sqrt (P i j)) *
            (‖ν.toLp j‖ * Real.sqrt (π i * P i j / π j)) := by
        rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        ring
      rw [h1]
      refine (hsq_le _ _).trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (hP.nonneg i j),
        Real.sq_sqrt (div_nonneg (mul_nonneg (hπ i).le (hP.nonneg i j)) (hπ j).le)]
    have hμ2 : Summable fun i ↦ ‖μ.toLp i‖ ^ 2 := summable_lp_norm_sq μ.toLp
    have hν2 : Summable fun j ↦ ‖ν.toLp j‖ ^ 2 := summable_lp_norm_sq ν.toLp
    have hs1 : Summable fun p : I × I ↦ ‖μ.toLp p.1‖ ^ 2 * P p.1 p.2 := by
      refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (hP.nonneg p.1 p.2)).2
        ⟨fun i ↦ (hP.row_summable i).mul_left (‖μ.toLp i‖ ^ 2), ?_⟩
      simpa [tsum_mul_left, hP.row_tsum] using hμ2
    have hs2 : Summable fun p : I × I ↦ ‖ν.toLp p.2‖ ^ 2 * (π p.1 * P p.1 p.2 / π p.2) := by
      have hker := reversible_symm_kernel_hasSum hπ hP.row_hasSum hrev
      have hs2' : Summable fun p : I × I ↦ ‖ν.toLp p.1‖ ^ 2 * (π p.2 * P p.2 p.1 / π p.1) := by
        refine (summable_prod_of_nonneg fun p ↦
          mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (hπ p.2).le (hP.nonneg p.2 p.1))
            (hπ p.1).le)).2 ⟨fun j ↦ (hker j).summable.mul_left (‖ν.toLp j‖ ^ 2), ?_⟩
        simpa [tsum_mul_left, (hker _).tsum_eq] using hν2
      exact hs2'.prod_symm
    exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbnd
      ((hs1.add hs2).mul_left (1 / 2 : ℝ))).of_norm
  have hterm : ∀ i j,
      conj (μ.toLp i) * ν.toLp j * (Real.sqrt (π i * P i j / π j) : ℂ) *
        (Real.sqrt (P i j) : ℂ) =
      conj (μ i) * (P i j : ℂ) * ν j / (π j : ℂ) := by
    intro i j
    have hsqrt_eq : (Real.sqrt (π i * P i j / π j) : ℂ) * (Real.sqrt (P i j) : ℂ) =
        (Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ) := by
      have hr : Real.sqrt (π i * P i j / π j) * Real.sqrt (P i j) =
          Real.sqrt (π i) * P i j / Real.sqrt (π j) := by
        rw [Real.sqrt_div (mul_nonneg (hπ i).le (hP.nonneg i j)), Real.sqrt_mul (hπ i).le,
          div_mul_eq_mul_div, mul_assoc, Real.mul_self_sqrt (hP.nonneg i j)]
      exact_mod_cast hr
    have hsq_j : (Real.sqrt (π j) : ℂ) * (Real.sqrt (π j) : ℂ) = (π j : ℂ) :=
      complex_ofReal_sqrt_mul_self (hπ j).le
    have hsq_j_ne : (Real.sqrt (π j) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hπ j)).ne'
    rw [mul_assoc (conj (μ.toLp i) * ν.toLp j), hsqrt_eq,
      WeightedL2.coe_apply, WeightedL2.coe_apply, map_mul, starRingEnd_apply, complex_star_ofReal]
    calc
      conj (μ.toLp i) * ν.toLp j * ((Real.sqrt (π i) : ℂ) * (P i j : ℂ) / (Real.sqrt (π j) : ℂ))
        = (Real.sqrt (π i) : ℂ) * conj (μ.toLp i) * (P i j : ℂ) *
            ((Real.sqrt (π j) : ℂ) * ν.toLp j) /
            ((Real.sqrt (π j) : ℂ) * (Real.sqrt (π j) : ℂ)) := by field_simp [hsq_j_ne]
      _ = (Real.sqrt (π i) : ℂ) * conj (μ.toLp i) * (P i j : ℂ) *
            ((Real.sqrt (π j) : ℂ) * ν.toLp j) / (π j : ℂ) := by rw [hsq_j]
  have hterm_rev : ∀ i j,
      conj (μ i) * (P i j : ℂ) * ν j / (π j : ℂ) =
        conj (μ i) * (ν j * (P j i : ℂ)) / (π i : ℂ) := by
    intro i j
    have hpi_i : (π i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hπ i).ne'
    have hpi_j : (π j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hπ j).ne'
    have hrev_c : (π i : ℂ) * (P i j : ℂ) = (π j : ℂ) * (P j i : ℂ) := by exact_mod_cast hrev i j
    field_simp [hpi_i, hpi_j]
    calc
      conj (μ i) * (P i j : ℂ) * ν j * (π i : ℂ)
        = conj (μ i) * ν j * ((π i : ℂ) * (P i j : ℂ)) := by ring
      _ = conj (μ i) * ν j * ((π j : ℂ) * (P j i : ℂ)) := by rw [hrev_c]
      _ = conj (μ i) * ν j * (π j : ℂ) * (P j i : ℂ) := by ring
  have hprod_bij :
      Summable fun p : I × I ↦ conj (μ p.1) * (P p.1 p.2 : ℂ) * ν p.2 / (π p.2 : ℂ) :=
    hprod.congr fun ⟨i, j⟩ ↦ hterm i j
  rw [WeightedL2.inner_eq_tsum, WeightedL2.inner_eq_tsum]
  calc
    ∑' j, conj (markovOp hπ hP hrev μ j) * ν j / (π j : ℂ)
      = ∑' j, (∑' i, conj (μ i) * (P i j : ℂ)) * ν j / (π j : ℂ) := by
          refine tsum_congr fun j ↦ ?_
          rw [markovOp_apply]
          have hmap : conj (∑' i, μ i * (P i j : ℂ)) = ∑' i, conj (μ i) * (P i j : ℂ) := by
            rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
            exact tsum_congr fun i ↦ by
              rw [Complex.conjCLE_apply, map_mul, starRingEnd_apply, complex_star_ofReal]
          rw [hmap]
    _ = ∑' j, ∑' i, conj (μ i) * (P i j : ℂ) * ν j / (π j : ℂ) := by
          refine tsum_congr fun j ↦ ?_
          have hs_i : Summable fun i ↦ conj (μ i * (P i j : ℂ)) :=
            (summable_mul_trans hπ hP hrev μ j).map Complex.conjCLE Complex.conjCLE.continuous
          have hs_i' : Summable fun i ↦ conj (μ i) * (P i j : ℂ) :=
            hs_i.congr fun i ↦ by
              change Complex.conjCLE (μ i * (P i j : ℂ)) = conj (μ i) * (P i j : ℂ)
              rw [Complex.conjCLE_apply, map_mul, starRingEnd_apply, complex_star_ofReal]
          rw [← hs_i'.tsum_mul_right, ← tsum_div_const]
    _ = ∑' i, ∑' j, conj (μ i) * (P i j : ℂ) * ν j / (π j : ℂ) :=
          tsum_comm_complex hprod_bij
    _ = ∑' i, ∑' j, conj (μ i) * (ν j * (P j i : ℂ)) / (π i : ℂ) :=
          tsum_congr fun i ↦ tsum_congr fun j ↦ hterm_rev i j
    _ = ∑' i, conj (μ i) * (∑' j, ν j * (P j i : ℂ)) / (π i : ℂ) := by
          refine tsum_congr fun i ↦ ?_
          have hs_j := summable_mul_trans hπ hP hrev ν i
          rw [← hs_j.tsum_mul_left, ← tsum_div_const]
    _ = ∑' i, conj (μ i) * markovOp hπ hP hrev ν i / (π i : ℂ) :=
          tsum_congr fun i ↦ by rw [markovOp_apply]

/-- **`markovOp` is self-adjoint** on `WeightedL2 hπ`. -/
theorem isSelfAdjoint_markovOp (hP : IsMarkovMatrix P) (hrev : IsReversible P π) :
    IsSelfAdjoint (markovOp hπ hP hrev) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_markovOp hπ hP hrev)

theorem markovOp_pow_apply (hP : IsMarkovMatrix P) (hrev : IsReversible P π) :
    ∀ (n : ℕ) (μ : WeightedL2 hπ) (j : I),
      ((markovOp hπ hP hrev ^ n) μ) j = ∑' i, μ i * (markovPow P n i j : ℂ)
  | 0, μ, j => by
    classical
    simp only [pow_zero, one_apply_eq_self, markovPow_zero]
    have hfun : ∀ i, μ i * (((if i = j then (1 : ℝ) else 0) : ℝ) : ℂ) =
        if j = i then μ i else 0 := fun i ↦ by
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [hfun]
    exact (tsum_ite_eq' j (fun i ↦ μ i)).symm
  | n + 1, μ, j => by
    have ih := markovOp_pow_apply hP hrev n μ
    have hPn := markovPow_isMarkovMatrix hP n
    have hrev_n := markovPow_isReversible hP hrev n
    have hprod : Summable fun p : I × I ↦ μ p.1 * (markovPow P n p.1 p.2 : ℂ) * (P p.2 j : ℂ) := by
      have hμ2 : Summable fun i ↦ ‖μ.toLp i‖ ^ 2 := summable_lp_norm_sq μ.toLp
      have hbnd : ∀ p : I × I,
          ‖μ p.1‖ * markovPow P n p.1 p.2 * P p.2 j ≤
            (1 / 2 : ℝ) * (‖μ.toLp p.1‖ ^ 2 * markovPow P n p.1 p.2 * P p.2 j +
              π j * (P j p.2 * markovPow P n p.2 p.1)) := by
        intro ⟨i, k⟩
        have hnn1 : 0 ≤ markovPow P n i k * P k j := mul_nonneg (hPn.nonneg i k) (hP.nonneg k j)
        have h1 : ‖μ i‖ * markovPow P n i k * P k j =
            (‖μ.toLp i‖ * Real.sqrt (markovPow P n i k * P k j)) *
              Real.sqrt (π i * (markovPow P n i k * P k j)) := by
          rw [WeightedL2.coe_apply, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          calc
            Real.sqrt (π i) * ‖μ.toLp i‖ * markovPow P n i k * P k j
              = ‖μ.toLp i‖ * Real.sqrt (π i) * (markovPow P n i k * P k j) := by ring
            _ = ‖μ.toLp i‖ * Real.sqrt (π i) *
                  (Real.sqrt (markovPow P n i k * P k j) *
                    Real.sqrt (markovPow P n i k * P k j)) := by rw [Real.mul_self_sqrt hnn1]
            _ = (‖μ.toLp i‖ * Real.sqrt (markovPow P n i k * P k j)) *
                  (Real.sqrt (π i) * Real.sqrt (markovPow P n i k * P k j)) := by ring
            _ = (‖μ.toLp i‖ * Real.sqrt (markovPow P n i k * P k j)) *
                  Real.sqrt (π i * (markovPow P n i k * P k j)) := by rw [← Real.sqrt_mul (hπ i).le]
        have hsq_le : ∀ a b : ℝ, a * b ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := fun a b ↦ by
          nlinarith [sq_nonneg (a - b)]
        rw [h1]; refine (hsq_le _ _).trans_eq ?_
        rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt (mul_nonneg (hπ i).le hnn1)]
        have hrev_ik : π i * (markovPow P n i k * P k j) = π j * (P j k * markovPow P n k i) := by
          calc
            π i * (markovPow P n i k * P k j) = (π i * markovPow P n i k) * P k j := by ring
            _ = (π k * markovPow P n k i) * P k j := by rw [hrev_n i k]
            _ = (π k * P k j) * markovPow P n k i := by ring
            _ = (π j * P j k) * markovPow P n k i := by rw [hrev k j]
            _ = π j * (P j k * markovPow P n k i) := by ring
        rw [hrev_ik, mul_assoc (‖μ.toLp i‖ ^ 2)]
      have hs1 : Summable fun p : I × I ↦ ‖μ.toLp p.1‖ ^ 2 * markovPow P n p.1 p.2 * P p.2 j := by
        refine (summable_prod_of_nonneg fun p ↦
          mul_nonneg (mul_nonneg (sq_nonneg _) (hPn.nonneg p.1 p.2)) (hP.nonneg p.2 j)).2
          ⟨?_, ?_⟩
        · intro i
          refine Summable.of_nonneg_of_le
            (fun k ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hPn.nonneg i k)) (hP.nonneg k j))
            (fun k ↦ mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (hPn.nonneg i k))
              (hP.le_one k j))
            ((hPn.row_summable i).mul_left (‖μ.toLp i‖ ^ 2))
        · refine Summable.of_nonneg_of_le (fun i ↦ tsum_nonneg fun k ↦
            mul_nonneg (mul_nonneg (sq_nonneg _) (hPn.nonneg i k)) (hP.nonneg k j))
            (fun i ↦ ?_) hμ2
          have hs_k : Summable fun k ↦ ‖μ.toLp i‖ ^ 2 * markovPow P n i k * P k j :=
            Summable.of_nonneg_of_le
              (fun k ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hPn.nonneg i k)) (hP.nonneg k j))
              (fun k ↦ mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (hPn.nonneg i k))
                (hP.le_one k j))
              ((hPn.row_summable i).mul_left (‖μ.toLp i‖ ^ 2))
          calc
            ∑' k, ‖μ.toLp i‖ ^ 2 * markovPow P n i k * P k j
              ≤ ∑' k, ‖μ.toLp i‖ ^ 2 * markovPow P n i k :=
                hs_k.tsum_le_tsum
                  (fun k ↦ mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (hPn.nonneg i k))
                    (hP.le_one k j))
                  ((hPn.row_summable i).mul_left (‖μ.toLp i‖ ^ 2))
            _ = ‖μ.toLp i‖ ^ 2 := by rw [tsum_mul_left, hPn.row_tsum i, mul_one]
      have hs2 : Summable fun p : I × I ↦ π j * (P j p.2 * markovPow P n p.2 p.1) := by
        have hs2' : Summable fun p : I × I ↦ π j * (P j p.1 * markovPow P n p.1 p.2) := by
          refine (summable_prod_of_nonneg fun p ↦
            mul_nonneg (hπ j).le (mul_nonneg (hP.nonneg j p.1) (hPn.nonneg p.1 p.2))).2
            ⟨fun k ↦ ((hPn.row_summable k).mul_left (P j k)).mul_left (π j), ?_⟩
          have heq : (fun k ↦ ∑' i, π j * (P j k * markovPow P n k i)) = fun k ↦ π j * P j k := by
            ext k; rw [tsum_mul_left, tsum_mul_left, hPn.row_tsum k, mul_one]
          rw [heq]; exact (hP.row_summable j).mul_left (π j)
        exact hs2'.prod_symm
      have hnorm : Summable fun p : I × I ↦ ‖μ p.1‖ * markovPow P n p.1 p.2 * P p.2 j :=
        Summable.of_nonneg_of_le (fun _ ↦
          mul_nonneg (mul_nonneg (norm_nonneg _) (hPn.nonneg _ _)) (hP.nonneg _ j))
          hbnd ((hs1.add hs2).mul_left (1 / 2 : ℝ))
      refine Summable.of_norm_bounded hnorm fun ⟨i, k⟩ ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hPn.nonneg i k), Real.norm_of_nonneg (hP.nonneg k j)]
    calc
      ((markovOp hπ hP hrev ^ (n + 1)) μ) j
        = (markovOp hπ hP hrev ((markovOp hπ hP hrev ^ n) μ)) j := by
            rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      _ = ∑' k, ((markovOp hπ hP hrev ^ n) μ) k * (P k j : ℂ) := markovOp_apply hπ hP hrev _ j
      _ = ∑' k, (∑' i, μ i * (markovPow P n i k : ℂ)) * (P k j : ℂ) :=
          tsum_congr fun k ↦ by rw [ih k]
      _ = ∑' k, ∑' i, μ i * (markovPow P n i k : ℂ) * (P k j : ℂ) :=
          tsum_congr fun k ↦ by
            have hs_i := summable_mul_trans hπ hPn hrev_n μ k
            rw [← hs_i.tsum_mul_right]
      _ = ∑' i, ∑' k, μ i * (markovPow P n i k : ℂ) * (P k j : ℂ) := tsum_comm_complex hprod
      _ = ∑' i, μ i * (markovPow P (n + 1) i j : ℂ) := by
          refine tsum_congr fun i ↦ ?_
          rw [markovPow_succ]
          have hs_k : Summable fun k ↦ markovPow P n i k * P k j :=
            Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hPn.nonneg i k) (hP.nonneg k j))
              (fun k ↦ mul_le_of_le_one_right (hPn.nonneg i k) (hP.le_one k j))
              (hPn.row_summable i)
          have hs_k_c : Summable fun k ↦ (markovPow P n i k : ℂ) * (P k j : ℂ) := by
            simpa only [← Complex.ofReal_mul] using Complex.summable_ofReal.mpr hs_k
          calc
            ∑' k, μ i * (markovPow P n i k : ℂ) * (P k j : ℂ)
              = ∑' k, μ i * ((markovPow P n i k : ℂ) * (P k j : ℂ)) :=
                  tsum_congr fun k ↦ mul_assoc _ _ _
            _ = μ i * ∑' k, (markovPow P n i k : ℂ) * (P k j : ℂ) := hs_k_c.tsum_mul_left _
            _ = μ i * ((∑' k, markovPow P n i k * P k j : ℝ) : ℂ) := by
                  congr 1
                  have hsum_c : HasSum (fun k ↦ (markovPow P n i k : ℂ) * (P k j : ℂ))
                      ((∑' k, markovPow P n i k * P k j : ℝ) : ℂ) := by
                    simpa only [← Complex.ofReal_mul] using Complex.hasSum_ofReal.mpr hs_k.hasSum
                  exact hsum_c.tsum_eq

@[simp, grind =]
theorem markovOp_pow_delta [DecidableEq I] (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (n : ℕ) (i j : I) :
    ((markovOp hπ hP hrev ^ n) (delta hπ i)) j = (markovPow P n i j : ℂ) := by
  rw [markovOp_pow_apply hπ hP hrev, tsum_eq_single i]
  · simp
  · intro k hk; simp [hk]

/-- `piVec` is an eigenvector of `markovOp` with eigenvalue `1`. -/
theorem markovOp_piVec (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (hπ_sum : Summable π) :
    markovOp hπ hP hrev (piVec hπ hπ_sum) = piVec hπ hπ_sum := by
  ext j
  rw [markovOp_apply]
  have hst := hrev.stationary_hasSum hP j
  simpa only [piVec_apply, ← Complex.ofReal_mul] using (Complex.hasSum_ofReal.mpr hst).tsum_eq

/-- Compatibility of `phiEquiv` with the old-space operator `f ↦ (i ↦ ∑' j, P i j * f j)`. -/
theorem phiEquiv_markovOp (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (μ : WeightedL2 hπ) (i : I) :
    phiEquiv hπ (markovOp hπ hP hrev μ) i =
      ∑' j, (P i j : ℂ) * (phiEquiv hπ μ j) := by
  rw [phiEquiv_apply, markovOp_apply hπ hP hrev, ← tsum_div_const]
  refine tsum_congr fun j ↦ ?_
  rw [phiEquiv_apply]
  have hpi_i : (π i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hπ i).ne'
  have hpi_j : (π j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hπ j).ne'
  have hrev_c : (π i : ℂ) * (P i j : ℂ) = (π j : ℂ) * (P j i : ℂ) := by exact_mod_cast hrev i j
  field_simp [hpi_i, hpi_j]
  calc
    μ j * (P j i : ℂ) * (π j : ℂ) = μ j * ((π j : ℂ) * (P j i : ℂ)) := by ring
    _ = μ j * ((π i : ℂ) * (P i j : ℂ)) := by rw [← hrev_c]
    _ = μ j * (π i : ℂ) * (P i j : ℂ) := by ring

end Operator

end MarkovOperators

/-! ### Section 6: Concrete Non-Vacuity Witness on `ℕ` -/

section NonVacuityWitness

/-- Geometric distribution `n ↦ (1 - r) * r ^ n` on `ℕ` for `0 < r < 1`. -/
@[expose] def geomWeight (r : ℝ) (n : ℕ) : ℝ := (1 - r) * r ^ n

theorem geomWeight_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    0 < geomWeight r n := mul_pos (sub_pos.mpr hr1) (pow_pos hr0 n)

theorem geomWeight_hasSum {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (geomWeight r) 1 := by
  have hgeom : HasSum (fun n : ℕ ↦ r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0.le hr1
  have h := hgeom.mul_left (1 - r)
  rwa [mul_inv_cancel₀ (sub_pos.mpr hr1).ne'] at h

/-- A lazy reflected nearest-neighbor random walk on `ℕ` reversible with respect to
`geomWeight (1 / 2)` (`2⁻¹ * (1 / 2)^n`). -/
@[expose] def lazyReflectedWalk (i j : ℕ) : ℝ :=
  if j = i + 1 then 1 / 4
  else if i = j + 1 then 1 / 2
  else if j = i then (if i = 0 then 3 / 4 else 1 / 4)
  else 0

theorem lazyReflectedWalk_isMarkovMatrix : IsMarkovMatrix lazyReflectedWalk := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · dsimp [lazyReflectedWalk]; split_ifs <;> norm_num
  · rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hconst : ∀ n, i + 2 ≤ n → ∑ j ∈ Finset.range n, lazyReflectedWalk i j = 1 := by
        intro n hn
        have hzero : ∀ j, i + 2 ≤ j → lazyReflectedWalk i j = 0 := fun j hj ↦ by
          dsimp [lazyReflectedWalk]; split_ifs <;> first | omega | rfl
        have hsplit : ∑ j ∈ Finset.range n, lazyReflectedWalk i j =
            ∑ j ∈ Finset.range (i + 2), lazyReflectedWalk i j := by
          rw [← Finset.sum_sdiff (Finset.range_mono hn)]
          have hs : ∑ j ∈ Finset.range n \ Finset.range (i + 2), lazyReflectedWalk i j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hj
              exact hzero j hj.2
          rw [hs, zero_add]
        rw [hsplit]
        cases i with
        | zero =>
          simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            zero_add, lazyReflectedWalk]
          norm_num
        | succ k =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
          have hlow : ∑ j ∈ Finset.range k, lazyReflectedWalk (k + 1) j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_range] at hj
              dsimp [lazyReflectedWalk]; split_ifs <;> first | omega | rfl
          rw [hlow, zero_add]
          dsimp [lazyReflectedWalk]; split_ifs <;> first | omega | norm_num
      exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨i + 2, fun n hn ↦ (hconst n hn).symm⟩)
    · refine summable_of_ne_finset_zero (s := Finset.range (i + 2)) fun j hj ↦ ?_
      rw [Finset.mem_range, not_lt] at hj
      have h0 : lazyReflectedWalk i j = 0 := by
        dsimp [lazyReflectedWalk]; split_ifs <;> first | omega | rfl
      simp [h0]

theorem lazyReflectedWalk_isReversible :
    IsReversible lazyReflectedWalk (geomWeight (1 / 2)) := by
  intro i j; dsimp [geomWeight, lazyReflectedWalk]
  by_cases h1 : j = i + 1
  · subst h1; simp only [↓reduceIte, show ¬ i = i + 1 + 1 by omega, pow_succ]; ring
  · by_cases h2 : i = j + 1
    · subst h2; simp only [h1, ↓reduceIte, pow_succ]; ring
    · by_cases h3 : j = i
      · subst h3; rfl
      · simp only [h1, h2, h3, Ne.symm h3, ↓reduceIte, mul_zero]

theorem lazyReflectedWalk_isAperiodicDiag : IsAperiodicDiag lazyReflectedWalk := fun i ↦ by
  dsimp [lazyReflectedWalk]; split_ifs <;> first | omega | norm_num

theorem lazyReflectedWalk_isAperiodic : IsAperiodic lazyReflectedWalk :=
  lazyReflectedWalk_isAperiodicDiag.isAperiodic

end NonVacuityWitness
end
end Papers.arxiv_2308_02232
