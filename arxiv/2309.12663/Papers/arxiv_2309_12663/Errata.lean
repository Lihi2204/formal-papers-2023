module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Aryampilly, Muthukumar Balasundaram,
   Aamir Rashid, "Quantization of Length in Spaces with Position-Dependent Noncommutativity",
   arXiv:2309.12663 (v1), https://arxiv.org/abs/2309.12663, DOI:
   https://doi.org/10.1142/S021988782450244X. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12663.SpinRealization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies

Formalizes compiling counterexamples on genuine canonical objects satisfying all standing paper
assumptions together with the sharp repairs for the three mathematical errata in
`Quantization_of_length.tex` (`arXiv:2309.12663v1`).

## Main declarations

* `Papers.arxiv_2309_12663.erratum_eigen_transposed_alphaMinus`,
  `Papers.arxiv_2309_12663.erratum_eigen_transposed_alphaPlus`,
  `Papers.arxiv_2309_12663.erratum_eigen_transposed_counterexample`:
  disproves the transposed index order in Eq. `(eigen)` (Section 3, line 173), which flips the
  eigenvalue signs on `alphaMinusVec` and `alphaPlusVec` for every $\theta \ne 0$ (repaired in
  `thetaMatrix3_eigen_alphaMinus` and `thetaMatrix3_eigen_alphaPlus`).
* `Papers.arxiv_2309_12663.erratum_aaaPlus_commutator_diff`,
  `Papers.arxiv_2309_12663.erratum_aaaPlus_commutator_counterexample`:
  quantifies the missing square on $B$ in Eq. `(aaa+commutator)` (Section 3, line 218) and
  exhibits a concrete bounded self-adjoint Hilbert-space counterexample on
  `spinCoordCLM 1 1 2 0` (repaired in `comm_numberOp_aPlusOp`).
* `Papers.arxiv_2309_12663.erratum_sec4_nonneg_above_quarter_counterexample`,
  `Papers.arxiv_2309_12663.erratum_sec4_quarter_not_necessary`,
  `Papers.arxiv_2309_12663.erratum_sec4_sharp_threshold_iff`,
  `Papers.arxiv_2309_12663.erratum_sec4_gGround_not_min_and_nonmonotone`:
  disproves the Section 4 lines 423–425 claims that $\hat{L}^2 \ge 0$ forces
  $\theta / B^2 \le 1 / (4\sqrt{3})$, that this enforces $\hat{L}^2_{\min} = 3\theta^2 / B^2$
  precisely at that bound, and that $-3\theta / B$ is the minimum of $g(\bar{n})$ making
  $\hat{L}^2_{\min} \ge 3\theta^2 / B^2$ follow monotonically from Eq. `(lensq-op3)`, while
  proving the sharp threshold $\theta / B^2 \le \sqrt{3} / 4$.

## Source correspondence

* Section 3 Eq. `(eigen)` (line 173), Section 3 Eq. `(aaa+commutator)` (line 218), and
  Section 4 lines 423–425 of `Quantization_of_length.tex`.
-/

public section

namespace Papers.arxiv_2309_12663

open scoped InnerProductSpace

section Erratum1EigenIndexOrder

/-- Transposing the indices on $\theta$ as written in Eq. `(eigen)` (`2i θ^k{}_m α_k`) flips the
sign of the eigenvalue on `alphaMinusVec` from $-2\sqrt{3}\theta$ to $+2\sqrt{3}\theta$. -/
theorem erratum_eigen_transposed_alphaMinus (θ δ₁ : ℝ) (μ : Fin 3) :
    2 * Complex.I * ∑ k : Fin 3, (thetaMatrix3 θ k μ : ℂ) * alphaMinusVec δ₁ k =
      ((2 * √3 * θ : ℝ) : ℂ) * alphaMinusVec δ₁ μ := by
  have hflip : ∀ k : Fin 3, thetaMatrix3 θ k μ = -thetaMatrix3 θ μ k := by
    intro k
    have h := congrFun (congrFun (thetaMatrix3_antisymm θ) μ) k
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hsum :
      ∑ k : Fin 3, (thetaMatrix3 θ k μ : ℂ) * alphaMinusVec δ₁ k =
        - ∑ k : Fin 3, (thetaMatrix3 θ μ k : ℂ) * alphaMinusVec δ₁ k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hflip k, Complex.ofReal_neg, neg_mul]
  rw [hsum, mul_neg, thetaMatrix3_eigen_alphaMinus θ δ₁ μ]
  push_cast
  ring

/-- Transposing the indices on $\theta$ as written in Eq. `(eigen)` (`2i θ^k{}_m α_k`) flips the
sign of the eigenvalue on `alphaPlusVec` from $+2\sqrt{3}\theta$ to $-2\sqrt{3}\theta$. -/
theorem erratum_eigen_transposed_alphaPlus (θ δ₁ : ℝ) (μ : Fin 3) :
    2 * Complex.I * ∑ k : Fin 3, (thetaMatrix3 θ k μ : ℂ) * alphaPlusVec δ₁ k =
      ((-2 * √3 * θ : ℝ) : ℂ) * alphaPlusVec δ₁ μ := by
  have hflip : ∀ k : Fin 3, thetaMatrix3 θ k μ = -thetaMatrix3 θ μ k := by
    intro k
    have h := congrFun (congrFun (thetaMatrix3_antisymm θ) μ) k
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hsum :
      ∑ k : Fin 3, (thetaMatrix3 θ k μ : ℂ) * alphaPlusVec δ₁ k =
        - ∑ k : Fin 3, (thetaMatrix3 θ μ k : ℂ) * alphaPlusVec δ₁ k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hflip k, Complex.ofReal_neg, neg_mul]
  rw [hsum, mul_neg, thetaMatrix3_eigen_alphaPlus θ δ₁ μ]
  push_cast
  ring

/-- Counterexample to Eq. `(eigen)` (`Quantization_of_length.tex`, line 173) for every
$\theta \ne 0$ and $\delta_1 \in \mathbb{R}$: `alphaMinusVec` fails the transposed eigenvalue
equation for $\lambda = -2\sqrt{3}\theta$, and `alphaPlusVec` fails it for
$\lambda = +2\sqrt{3}\theta$. (Repaired by `thetaMatrix3_eigen_alphaMinus` and
`thetaMatrix3_eigen_alphaPlus` using $2i \theta_{\mu\rho}\alpha_\rho = \lambda \alpha_\mu$.) -/
theorem erratum_eigen_transposed_counterexample {θ : ℝ} (hθ : θ ≠ 0) (δ₁ : ℝ) :
    ∃ μ : Fin 3,
      2 * Complex.I * ∑ k : Fin 3, (thetaMatrix3 θ k μ : ℂ) * alphaMinusVec δ₁ k ≠
        ((-2 * √3 * θ : ℝ) : ℂ) * alphaMinusVec δ₁ μ ∧
      2 * Complex.I * ∑ k : Fin 3, (thetaMatrix3 θ k μ : ℂ) * alphaPlusVec δ₁ k ≠
        ((2 * √3 * θ : ℝ) : ℂ) * alphaPlusVec δ₁ μ := by
  refine ⟨2, ?_, ?_⟩
  · rw [erratum_eigen_transposed_alphaMinus]
    intro heq
    have h2 : alphaMinusVec δ₁ 2 = rhoConst δ₁ := alphaMinusVec_2 δ₁
    rw [h2] at heq
    have hcoeff : ((2 * √3 * θ : ℝ) : ℂ) = ((-2 * √3 * θ : ℝ) : ℂ) :=
      mul_right_cancel₀ (rhoConst_ne_zero δ₁) heq
    have hr : 2 * √3 * θ = -2 * √3 * θ := Complex.ofReal_injective hcoeff
    have hpos : (0 : ℝ) < √3 := by positivity
    have hz : 4 * √3 * θ = 0 := by linarith
    rcases mul_eq_zero.mp hz with h4 | hθ0
    · linarith
    · exact hθ hθ0
  · rw [erratum_eigen_transposed_alphaPlus]
    intro heq
    have hstar_ne : star (rhoConst δ₁) ≠ 0 := by
      intro h0
      have h1 := star_rhoConst_mul δ₁
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    have h2 : alphaPlusVec δ₁ 2 = star (rhoConst δ₁) := by
      rw [alphaPlusVec_apply, alphaMinusVec_2]
    rw [h2] at heq
    have hcoeff : ((-2 * √3 * θ : ℝ) : ℂ) = ((2 * √3 * θ : ℝ) : ℂ) :=
      mul_right_cancel₀ hstar_ne heq
    have hr : -2 * √3 * θ = 2 * √3 * θ := Complex.ofReal_injective hcoeff
    have hpos : (0 : ℝ) < √3 := by positivity
    have hz : 4 * √3 * θ = 0 := by linarith
    rcases mul_eq_zero.mp hz with h4 | hθ0
    · linarith
    · exact hθ hθ0

end Erratum1EigenIndexOrder

section Erratum2MissingSquareInAAAPlus

/-- Exact discrepancy between the true commutator $[\hat{a}_+ \hat{a}_-, \hat{a}_+]$
(`comm_numberOp_aPlusOp`) and Eq. `(aaa+commutator)` (line 218 of `Quantization_of_length.tex`),
which prints $\sqrt{3} B$ in place of $\sqrt{3} B^2$. -/
theorem erratum_aaaPlus_commutator_diff {A : Type*} [Ring A] [Algebra ℂ A] {θ B : ℝ}
    {x : Fin 3 → A} (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) :
    ⁅aPlusOp δ₁ x * aMinusOp δ₁ x, aPlusOp δ₁ x⁆ -
        ((√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x +
          ((√3 * B : ℝ) : ℂ) • (1 : A))) * aPlusOp δ₁ x =
      ((3 * (B ^ 2 - B) : ℝ) : ℂ) • aPlusOp δ₁ x := by
  rw [comm_numberOp_aPlusOp hcomm δ₁, ← sub_mul]
  have h1 :
      (√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x +
          ((√3 * B ^ 2 : ℝ) : ℂ) • (1 : A)) -
        (√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x +
          ((√3 * B : ℝ) : ℂ) • (1 : A)) =
        ((3 * (B ^ 2 - B) : ℝ) : ℂ) • (1 : A) := by
    rw [← smul_sub]
    have hs :
        ((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x + ((√3 * B ^ 2 : ℝ) : ℂ) • (1 : A) -
          (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x + ((√3 * B : ℝ) : ℂ) • (1 : A)) =
          ((√3 * (B ^ 2 - B) : ℝ) : ℂ) • (1 : A) := by
      push_cast
      module
    rw [hs, smul_smul, ← Complex.ofReal_mul]
    have h3 : √3 * (√3 * (B ^ 2 - B)) = 3 * (B ^ 2 - B) := by
      have hsq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
      calc
        √3 * (√3 * (B ^ 2 - B)) = √3 ^ 2 * (B ^ 2 - B) := by ring
        _ = 3 * (B ^ 2 - B) := by rw [hsq]
    rw [h3]
  rw [h1, Algebra.smul_mul_assoc, one_mul]

/-- Concrete bounded self-adjoint linear-independent Hilbert-space counterexample to Eq.
`(aaa+commutator)` (`Quantization_of_length.tex`, line 218) on `EuclideanSpace ℂ (Fin 2)` with
$m = 1$, $\theta = 1 > 0$, $B = 2 > 0$, and $\delta_1 = 0$: all standing assumptions hold, yet
$[\hat{a}_+\hat{a}_-, \hat{a}_+]$ disagrees with $\sqrt{3}(3\theta + B\hat{b} + \sqrt{3}B)\hat{a}_+$
on the ground state `EuclideanSpace.single 0 1`
(by $(6 : \mathbb{C}) \cdot \hat{a}_+ v_0 \ne 0$). -/
theorem erratum_aaaPlus_commutator_counterexample :
    let x := spinCoordCLM 1 1 2 0
    let x_lm := fun i ↦ (x i : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
    let v₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    (∀ i, IsSelfAdjoint (x i)) ∧
    Has3DPositionDepCommutator 1 2 x ∧
    LinearIndependent ℂ ![(1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      x_lm 0, x_lm 1, x_lm 2] ∧
    ⁅aPlusOp 0 x_lm * aMinusOp 0 x_lm, aPlusOp 0 x_lm⁆ v₀ ≠
      (((√3 : ℂ) • (((3 * (1 : ℝ) : ℝ) : ℂ) •
        (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) +
        (2 : ℂ) • bOp x_lm + ((√3 * (2 : ℝ) : ℝ) : ℂ) •
        (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))) *
        aPlusOp 0 x_lm) v₀ := by
  intro x x_lm v₀
  have hcomm_lm : Has3DPositionDepCommutator 1 2 x_lm :=
    has3DPositionDepCommutator_spinCoordCLM_lm 1 1 (by norm_num) 0
  refine ⟨isSelfAdjoint_spinCoordCLM 1 1 2 0,
    has3DPositionDepCommutator_spinCoordCLM 1 1 (by norm_num) 0,
    linearIndependent_spinCoordCLM (by omega) 1 (by norm_num) 0, ?_⟩
  intro heq
  have hdiff := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) ↦ T v₀)
    (erratum_aaaPlus_commutator_diff hcomm_lm 0)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Complex.ofReal_ofNat] at hdiff
  rw [heq, sub_self] at hdiff
  have hc := spinCoordCLM_ladderChain 1 (nBar := 0) (nTilde := 1) rfl 1
    (by norm_num : (2 : ℝ) ≠ 0) 0
  have hv0 : spinState 1 0 0 = v₀ := by
    rw [spinState_of_mem (by omega) (by omega)]
    rfl
  have hap := hc.2.1 0 (by omega) (by omega)
  rw [hv0] at hap
  have hc_ne : spinCoeff 1 2 1 ≠ 0 := spinCoeff_ne_zero (by norm_num) le_rfl le_rfl
  have hnorm_s : ‖spinState 1 0 (0 + 1)‖ = 1 := norm_spinState 1 0 (0 + 1)
  have hap_ne : aPlusOp 0 x_lm v₀ ≠ 0 := by
    rw [hap]
    intro h0
    have hn := congrArg norm h0
    have hcond : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 := by omega
    rw [norm_smul, hnorm_s, mul_one, norm_zero] at hn
    simp only [Int.sub_self, Int.toNat_zero, zero_add, hcond, and_self, ite_true,
      Complex.norm_real, Real.norm_eq_abs] at hn
    exact hc_ne (abs_eq_zero.mp hn)
  have hcoeff : ((3 * ((2 : ℝ) ^ 2 - (2 : ℝ)) : ℝ) : ℂ) = (6 : ℂ) := by norm_num
  rw [hcoeff] at hdiff
  have h6 : (6 : ℂ) • aPlusOp 0 x_lm v₀ = 0 := hdiff.symm
  rcases smul_eq_zero.mp h6 with h60 | hv0'
  · norm_num at h60
  · exact hap_ne hv0'

end Erratum2MissingSquareInAAAPlus

section Erratum3Section4Thresholds

/-- Concrete bounded self-adjoint linear-independent counterexample (`m = 1 > 0`, `θ = 1 > 0`,
`B = 1 > 0`) to Section 4 lines 423–425 of `Quantization_of_length.tex`: on
`EuclideanSpace ℂ (Fin 2)`, $\hat{L}^2 \ge 0$ holds unconditionally on all vectors (and the
ground-state eigenvalue is strictly positive, $15/4 - \sqrt{3} > 0$), even though
$\theta / B^2 = 1 > 1 / (4\sqrt{3})$, and moreover
$\hat{L}^2_{\min} = 15/4 - \sqrt{3} < 3 = 3\theta^2 / B^2$ (refuting the claim that
$\hat{L}^2 \ge 0$ restricts $\theta / B^2 \le 1/(4\sqrt{3})$ and forces
$\hat{L}^2_{\min} = 3\theta^2 / B^2$ for all $m > 0$). -/
theorem erratum_sec4_nonneg_above_quarter_counterexample :
    let x := spinCoordCLM 1 1 1 0
    let x_lm := fun i ↦ (x i : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
    let v₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    (∀ i, IsSelfAdjoint (x i)) ∧
    Has3DPositionDepCommutator 1 1 x ∧
    LinearIndependent ℂ ![(1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      x_lm 0, x_lm 1, x_lm 2] ∧
    (∀ ψ : EuclideanSpace ℂ (Fin 2), 0 ≤ Complex.re ⟪ψ, lengthSq3 x_lm ψ⟫_ℂ) ∧
    lengthSq3 x_lm v₀ = (lengthSqEigval 1 1 1 0 0 : ℂ) • v₀ ∧
    0 < lengthSqEigval 1 1 1 0 0 ∧
    1 / (4 * √3) < (1 : ℝ) / (1 : ℝ) ^ 2 ∧
    lengthSqEigval 1 1 1 0 0 < 3 * (1 : ℝ) ^ 2 / (1 : ℝ) ^ 2 := by
  intro x x_lm v₀
  have hjoint := spinCoordCLM_joint_nonvacuity (m := 1) (θ := 1) (B := 1)
    (by omega) (by norm_num) (by norm_num) 0
  have hsq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hnonneg_sqrt : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hlt1 : 3 / 4 < √3 := by
    by_contra h
    push Not at h
    nlinarith [hsq, hnonneg_sqrt]
  have hlt2 : √3 < 15 / 4 := by
    by_contra h
    push Not at h
    nlinarith [hsq, hnonneg_sqrt]
  have heig : lengthSqEigval 1 1 1 0 0 = 15 / 4 - √3 := by
    rw [lengthSqEigval_def]
    norm_num
    ring
  have hquarter : 1 / (4 * √3) < (1 : ℝ) / (1 : ℝ) ^ 2 := by
    have hpos : (0 : ℝ) < 4 * √3 := by positivity
    rw [div_lt_div_iff₀ hpos (by positivity)]
    by_contra h
    push Not at h
    nlinarith [hsq, hnonneg_sqrt]
  refine ⟨hjoint.1, hjoint.2.1, hjoint.2.2.2.2.1,
    inner_lengthSq3_nonneg (isSymmetric_spinCoordCLM 1 1 1 0),
    hjoint.2.2.2.2.2.2.2 0, ?_, hquarter, ?_⟩
  · linarith [heig, hlt2]
  · rw [heig]
    norm_num
    linarith [hlt1]

/-- Counterexample showing $\theta / B^2 \le 1 / (4\sqrt{3})$ (and even $\le 1 / (2\sqrt{3})$) is
not necessary for $\hat{L}^2_{\min} \ge 3\theta^2 / B^2$ across all integer multiplets: for
$\theta = 1$ and $B = \sqrt{3}$, we have $1 / (4\sqrt{3}) < 1 / (2\sqrt{3}) < \theta / B^2 = 1/3$,
yet $3\theta^2 / B^2 \le \mathrm{lengthSqEigval}\,\theta\,B\,\tilde{n}\,\bar{n}\,\bar{n}$ holds
for every $\bar{n} \le \tilde{n}$. -/
theorem erratum_sec4_quarter_not_necessary :
    1 / (4 * √3) < (1 : ℝ) / (√3) ^ 2 ∧
    1 / (2 * √3) < (1 : ℝ) / (√3) ^ 2 ∧
    ∀ nTilde nBar : ℤ, nBar ≤ nTilde →
      3 * (1 : ℝ) ^ 2 / (√3) ^ 2 ≤ lengthSqEigval 1 (√3) nTilde nBar nBar := by
  have hsq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hnonneg_sqrt : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hlt1 : 1 / (4 * √3) < (1 : ℝ) / (√3) ^ 2 := by
    rw [hsq, div_lt_div_iff₀ (by positivity) (by positivity)]
    by_contra h
    push Not at h
    nlinarith [hsq, hnonneg_sqrt]
  have hlt2 : 1 / (2 * √3) < (1 : ℝ) / (√3) ^ 2 := by
    rw [hsq, div_lt_div_iff₀ (by positivity) (by positivity)]
    by_contra h
    push Not at h
    nlinarith [hsq, hnonneg_sqrt]
  have hsharp : (1 : ℝ) / (√3) ^ 2 ≤ √3 / 4 := by
    rw [hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    by_contra h
    push Not at h
    nlinarith [hsq, hnonneg_sqrt]
  refine ⟨hlt1, hlt2, fun nTilde nBar hle ↦ ?_⟩
  exact lengthSqEigval_ground_ge_base_of_sharp (by positivity) hle hsharp

/-- Sharp threshold characterizing when the ground-state eigenvalue satisfies
$3\theta^2 / B^2 \le \hat{L}^2_{\min}$ across all integer multiplets
$m = \tilde{n} - \bar{n} \ge 0$:
this holds if and only if $\theta / B^2 \le \sqrt{3} / 4$ (rather than $1 / (4\sqrt{3})$ or
$1 / (2\sqrt{3})$). -/
theorem erratum_sec4_sharp_threshold_iff {θ B : ℝ} (hB : B ≠ 0) :
    (∀ m : ℕ, 3 * θ ^ 2 / B ^ 2 ≤ lengthSqEigval θ B (m : ℤ) 0 0) ↔
      θ / B ^ 2 ≤ √3 / 4 := by
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    have h1 := h 1
    have hlt : lengthSqEigval θ B 1 0 0 < 3 * θ ^ 2 / B ^ 2 := by
      refine (lengthSqEigval_ground_lt_base_iff (θ := θ) (nTilde := 1) (nBar := 0) hB
        (by omega)).mpr ⟨by omega, ?_⟩
      have hsq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
      have hmul : 4 * √3 * (√3 / 4) < 4 * √3 * (θ / B ^ 2) :=
        mul_lt_mul_of_pos_left hgt (by positivity)
      have hval : 4 * √3 * (√3 / 4) = 3 := by
        calc
          4 * √3 * (√3 / 4) = √3 ^ 2 := by ring
          _ = 3 := hsq
      rw [hval] at hmul
      push_cast
      linarith [show 4 * √3 * (θ / B ^ 2) = 4 * √3 * θ / B ^ 2 by ring]
    linarith [h1, hlt]
  · intro hle m
    exact lengthSqEigval_ground_ge_base_of_sharp hB (by omega) hle

/-- Disproof of the two supporting claims in Section 4 line 424 ("since the minimum of
Eq. `(g(n-bar))` is $-3\theta / B$" and deducing $\hat{L}^2_{\min} = 3\theta^2 / B^2$ from
Eq. `(lensq-op3)`):
1. When $B < 0$ is permitted (here $B = -1, \theta = 0, \tilde{n} - \bar{n} = 2$),
   $g(\bar{n}) = -\sqrt{3} < 0 = -3\theta / B$.
2. Even when $\theta = 1 > 0$ and $B = 1 > 0$ (so $-3\theta / B \le g(\bar{n})$ holds), at $m = 1$
   we have $-3\theta / B \le g(\bar{n})$, yet `lengthSqEigvalAux` is strictly smaller at
   $g(\bar{n})$ than at $-3\theta / B$, because $\sqrt{3} B g + g^2$ is not monotone increasing on
   $[-3\theta / B, \infty)$ when $\theta / B^2 > 1 / (2\sqrt{3})$. -/
theorem erratum_sec4_gGround_not_min_and_nonmonotone :
    gGroundFormula 0 (-1) 2 0 < -3 * (0 : ℝ) / (-1 : ℝ) ∧
    (-3 * (1 : ℝ) / (1 : ℝ) ≤ gGroundFormula 1 1 1 0 ∧
      lengthSqEigvalAux 1 1 (gGroundFormula 1 1 1 0) 0 0 <
        lengthSqEigvalAux 1 1 (-3 * (1 : ℝ) / (1 : ℝ)) 0 0) := by
  have hsq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hnonneg_sqrt : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hg_neg : gGroundFormula 0 (-1) 2 0 = -√3 := by
    rw [gGroundFormula_def]
    norm_num
  have hlt1 : 3 / 4 < √3 := by
    by_contra h
    push Not at h
    nlinarith [hsq, hnonneg_sqrt]
  refine ⟨?_, ?_, ?_⟩
  · rw [hg_neg]
    norm_num
  · rw [gGroundFormula_def]
    norm_num
  · rw [lengthSqEigvalAux_of_gGround (by norm_num : (1 : ℝ) ≠ 0), lengthSqEigval_def,
      lengthSqEigvalAux_def]
    norm_num
    linarith [hlt1]

end Erratum3Section4Thresholds

end Papers.arxiv_2309_12663
