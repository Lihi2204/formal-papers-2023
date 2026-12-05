module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman,
   "Generalized weighted composition-differentiation operators on weighted Bergman spaces",
   arXiv:2308.13197 (v1), https://arxiv.org/abs/2308.13197. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic
public import Papers.arxiv_2308_13197.WeightedBergmanOperators

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complex Symmetry and Normality of Weighted Composition-Differentiation Operators

Characterizes $\mathcal{C}_{\mu,\eta}$-symmetry and establishes normality criteria for weighted
composition-differentiation operators $D_{n,\psi,\phi}$ and generalized weighted
composition-differentiation operators $L_{n,\psi,\phi} = \sum_{k=1}^n c_k D_{k,\psi_k,\phi}$ on the
weighted Bergman Hilbert space $\mathcal{A}^2_\alpha(\mathbb{D})$ (`WeightedBergmanHilbert α`,
$\alpha > -1$) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_13197.mul_cpow_ofReal_of_re_pos`,
  `Papers.arxiv_2308_13197.exists_pow_mul_eq_of_differentiableOn_ball`: principal-branch real
  power multiplicativity on the open right half-plane and analytic zero-order factorization on the
  unit disc.
* `Papers.arxiv_2308_13197.weightedCompDiffOp_isCSymmetric_iff_kernel`,
  `Papers.arxiv_2308_13197.weightedCompDiffOp_isCSymmetric_of_symbol`,
  `Papers.arxiv_2308_13197.weightedCompDiffOp_eq_symbol_of_isCSymmetric`,
  `Papers.arxiv_2308_13197.weightedCompDiffOp_isCSymmetric_iff`,
  `Papers.arxiv_2308_13197.weightedCompDiffOp_one_isCSymmetric_iff`: complete symbol
  characterization and unique parameter extraction for $\mathcal{C}_{\mu,\eta}$-symmetric
  single-term operators $D_{n,\psi,\phi}$ for all $n \in \mathbb{N}$ and at $n = 1$.
* `Papers.arxiv_2308_13197.genWeightedCompDiffOp_isCSymmetric_iff_kernel`,
  `Papers.arxiv_2308_13197.genWeightedCompDiffOp_isCSymmetric_of_symbol`,
  `Papers.arxiv_2308_13197.genWeightedCompDiffOp_isCSymmetric_componentwise_iff`:
  reproducing-kernel symmetry criterion, linear-fractional symbol sufficiency, and componentwise
  $\mathcal{C}_{\mu,\eta}$-symmetry equivalence for $L_{n,\psi,\phi}$.
* `Papers.arxiv_2308_13197.diagModalEigenvalue`,
  `Papers.arxiv_2308_13197.genWeightedCompDiffOp_monomial_of_monomial_symbol`,
  `Papers.arxiv_2308_13197.genWeightedCompDiffOp_orthonormalBasis_of_monomial_symbol`,
  `Papers.arxiv_2308_13197.adjoint_genWeightedCompDiffOp_orthonormalBasis_of_monomial_symbol`,
  `Papers.arxiv_2308_13197.genWeightedCompDiffOp_isStarNormal_of_monomial_symbol`,
  `Papers.arxiv_2308_13197.weightedCompDiffOp_isStarNormal_of_apply_zero_eq_zero`,
  `Papers.arxiv_2308_13197.weightedCompDiffOp_one_isStarNormal_of_apply_zero_eq_zero`,
  `Papers.arxiv_2308_13197.exists_nondegenerate_csymmetric_genWeightedCompDiffOp`: modal
  diagonalization, normality theorems, and non-origin-fixing multi-term witness.

## Source correspondence

* Section 2 (`main.tex`, lines 351--505): Theorem 2.1, unnumbered Corollary (lines 361--367),
  Corollary 2.2,
  Theorem 2.2, unnumbered Corollary (lines 470--472), and Corollary 2.4.

## Formalization Notes

In `arXiv:2308.13197v1`, the necessity argument of Theorem 2.1 (line 398, equation `(2.4)`) passes
from equality of two $n$-term sums over $k = 1, \dots, n$ to termwise equality for each $k$, and
Theorem 2.2 (lines 479--482) invokes that necessity step when $\phi(0) = 0$ to specialize
$\psi_k(z) = a_k z^k$ and $\phi(z) = c_0 z$. Here we prove the exact reproducing-kernel
characterization for arbitrary $n$, the unconditional sufficiency direction of Theorem 2.1, the
sharp componentwise equivalence when each summand $c_k D_{k,\psi_k,\phi}$ is
$\mathcal{C}_{\mu,\eta}$-symmetric, the unconditional single-term characterizations for all
$n \in \mathbb{N}$, and normality (`IsStarNormal`) for monomial symbols as well as for
$\mathcal{C}_{\mu,\eta}$-symmetric single-term and componentwise-symmetric multi-term operators
fixing the origin. See `README.md#formalization-notes` for details.
-/

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open PaperLib
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal InnerProductSpace Real

namespace Papers.arxiv_2308_13197

public section
noncomputable section

/-! ### 1. Principal-Branch Complex Powers and Analytic Zero-Order Factorization -/

/-- Principal-branch complex powers with real exponent distribute over products of complex numbers
in the open right half-plane (`0 < x.re`, `0 < y.re`). -/
theorem mul_cpow_ofReal_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (r : ℝ) :
    (x * y) ^ (r : ℂ) = x ^ (r : ℂ) * y ^ (r : ℂ) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hx_arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))
  have hy_arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy))
  have hlog : Complex.log (x * y) = Complex.log x + Complex.log y :=
    Complex.log_mul hx0 hy0 ⟨by linarith, by linarith⟩
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hx0 hy0), Complex.cpow_def_of_ne_zero hx0,
    Complex.cpow_def_of_ne_zero hy0, hlog, add_mul, Complex.exp_add]

private lemma iteratedDeriv_eq_factorial_mul_of_eqOn_pow_mul {ψ g : ℂ → ℂ} (m : ℕ)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hEq : ∀ z ∈ ball (0 : ℂ) 1, ψ z = z ^ m * g z) :
    iteratedDeriv m ψ 0 = (m.factorial : ℂ) * g 0 := by
  have hg_an : AnalyticAt ℂ g 0 :=
    (hg.analyticOnNhd isOpen_ball) 0 (mem_ball_self zero_lt_one)
  have hp_cd : ContDiffAt ℂ m (· ^ m) (0 : ℂ) := by
    simpa using (contDiffAt_id (𝕜 := ℂ) (x := (0 : ℂ))).pow m
  have hev : ψ =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ m * g z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    exact hEq z hz
  rw [hev.iteratedDeriv_eq m, iteratedDeriv_fun_mul hp_cd (hg_an.contDiffAt.of_le le_top),
    Finset.sum_eq_single m]
  · rw [iteratedDeriv_fun_pow_zero]; simp
  · intro i _ him
    rw [iteratedDeriv_fun_pow_zero]; simp [him]
  · intro hm_mem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_mem

private lemma exists_pow_mul_of_iteratedDeriv_zero_lt (m : ℕ) {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hzero : ∀ j < m, iteratedDeriv j ψ 0 = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ψ z = z ^ m * g z := by
  induction m with
  | zero =>
    exact ⟨ψ, hψ, fun z _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨g, hg, hψg⟩ := ih fun j hj ↦ hzero j (Nat.lt_succ_of_lt hj)
    have hk0 : iteratedDeriv k ψ 0 = 0 := hzero k (Nat.lt_succ_self k)
    have hfac : (k.factorial : ℂ) * g 0 = 0 := by
      rw [← iteratedDeriv_eq_factorial_mul_of_eqOn_pow_mul k hg hψg, hk0]
    have hg0 : g 0 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    have hd_an : AnalyticOnNhd ℂ (dslope g 0) (ball (0 : ℂ) 1) :=
      (hg.analyticOnNhd isOpen_ball).dslope 0
    refine ⟨dslope g 0, hd_an.differentiableOn, fun z hz ↦ ?_⟩
    have hsub := sub_smul_dslope g 0 z
    rw [sub_zero, hg0, sub_zero, smul_eq_mul] at hsub
    rw [hψg z hz, ← hsub, pow_succ]; ring

/-- Every holomorphic function `ψ` on `Metric.ball (0 : ℂ) 1` that is not identically zero factors
on the unit disc as `ψ z = z ^ m * g z` for some order `m : ℕ` and holomorphic `g` on
`Metric.ball (0 : ℂ) 1` satisfying `g 0 ≠ 0` and `g 0 = (m!)⁻¹ * iteratedDeriv m ψ 0`. -/
theorem exists_pow_mul_eq_of_differentiableOn_ball {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ),
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 ≠ 0 ∧
        g 0 = (m.factorial : ℂ)⁻¹ * iteratedDeriv m ψ 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, ψ z = z ^ m * g z := by
  classical
  have hex : ∃ k : ℕ, iteratedDeriv k ψ 0 ≠ 0 := by
    by_contra h_all
    push Not at h_all
    obtain ⟨z₀, hz₀, hψz₀⟩ := hψ_ne
    have hsum := Complex.hasSum_taylorSeries_on_ball hψ hz₀
    simp only [h_all, smul_zero] at hsum
    exact hψz₀ (hasSum_zero.unique hsum).symm
  let m : ℕ := Nat.find hex
  have hm_ne : iteratedDeriv m ψ 0 ≠ 0 := Nat.find_spec hex
  have hm_min : ∀ j < m, iteratedDeriv j ψ 0 = 0 := fun j hj ↦ not_not.mp (Nat.find_min hex hj)
  obtain ⟨g, hg, hψg⟩ := exists_pow_mul_of_iteratedDeriv_zero_lt m hψ hm_min
  have hderiv : iteratedDeriv m ψ 0 = (m.factorial : ℂ) * g 0 :=
    iteratedDeriv_eq_factorial_mul_of_eqOn_pow_mul m hg hψg
  have hf_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hg0_eq : g 0 = (m.factorial : ℂ)⁻¹ * iteratedDeriv m ψ 0 := by
    rw [hderiv, inv_mul_cancel_left₀ hf_ne]
  have hg0_ne : g 0 ≠ 0 := by
    rw [hg0_eq]
    exact mul_ne_zero (inv_ne_zero hf_ne) hm_ne
  exact ⟨m, g, hg, hg0_ne, hg0_eq, hψg⟩

/-! ### 2. Reproducing-Kernel $\mathcal{C}_{\mu,\eta}$-Symmetry Criteria -/

private lemma isCSymmetric_weightedBergmanConj_iff_reproducingKernel {α : ℝ} [Fact (-1 < α)]
    {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1)
    (T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α) :
    ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη) T ↔
      ∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1), ∀ z ∈ ball (0 : ℂ) 1,
        T (weightedBergmanConj α μ η hμ hη (reproducingKernel α w hw)) z =
          weightedBergmanConj α μ η hμ hη (T.adjoint (reproducingKernel α w hw)) z := by
  let C := weightedBergmanConj α μ η hμ hη
  have hC : InnerProductSpace.IsConjugation C := isConjugation_weightedBergmanConj α μ η hμ hη
  rw [hC.isCSymmetric_iff_intertwine]
  constructor
  · intro h w hw z _
    exact congrArg (fun f : WeightedBergmanHilbert α ↦ f z) (h (reproducingKernel α w hw))
  · intro h
    have hOp : InnerProductSpace.conjOp C T = T.adjoint :=
      eq_of_eq_on_reproducingKernel fun w hw ↦ by
        have hKw : T (C (reproducingKernel α w hw)) = C (T.adjoint (reproducingKernel α w hw)) :=
          WeightedBergmanHilbert.ext fun z hz ↦ h w hw z hz
        rw [InnerProductSpace.conjOp_apply, hKw, hC.apply_apply]
    intro x
    have hx := congrArg (fun S : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α ↦ C (S x))
      hOp
    simpa [InnerProductSpace.conjOp_apply, hC.apply_apply] using hx

private lemma sum_weightedBergmanHilbert_apply_local {α : ℝ} {ι : Type*} (s : Finset ι)
    (F : ι → WeightedBergmanHilbert α) (z : ℂ) : (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, WeightedBergmanHilbert.add_apply, ih]

/-- Reproducing-kernel characterization of $\mathcal{C}_{\mu,\eta}$-symmetry for a bounded
generalized weighted composition-differentiation operator $L_{n,\psi,\phi}$ on
`WeightedBergmanHilbert α`. -/
theorem genWeightedCompDiffOp_isCSymmetric_iff_kernel {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {c : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1)
    (hφ : IsAnalyticSelfMap φ) (hL : IsBoundedGenWeightedCompDiff α n c ψ φ) :
    ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
        (genWeightedCompDiffOp hL) ↔
      ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        ∑ k ∈ Finset.Icc 1 n,
            c k * (pochhammerWeight α k : ℂ) * ψ k z * (η * w) ^ k /
              (1 - η * w * φ z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ) =
          ∑ k ∈ Finset.Icc 1 n,
            c k * (pochhammerWeight α k : ℂ) * ψ k w * (η * z) ^ k /
              (1 - η * z * φ w) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ) := by
  have hμ0 : μ ≠ 0 := by intro h; simp [h] at hμ
  rw [isCSymmetric_weightedBergmanConj_iff_reproducingKernel hμ hη (genWeightedCompDiffOp hL)]
  have hLHS : ∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
      genWeightedCompDiffOp hL (weightedBergmanConj α μ η hμ hη (reproducingKernel α w hw)) z =
        μ * ∑ k ∈ Finset.Icc 1 n,
          c k * (pochhammerWeight α k : ℂ) * ψ k z * (η * w) ^ k /
            (1 - η * w * φ z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ) := by
    intro w hw z hz
    rw [genWeightedCompDiffOp_apply_of_mem hL _ hz, genWeightedCompDiffFun_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weightedCompDiffFun_apply,
      iteratedDeriv_weightedBergmanConj_reproducingKernel α μ η hμ hη k hw (hφ.mapsTo hz)]
    ring
  have hRHS : ∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
      weightedBergmanConj α μ η hμ hη
          ((genWeightedCompDiffOp hL).adjoint (reproducingKernel α w hw)) z =
        μ * ∑ k ∈ Finset.Icc 1 n,
          c k * (pochhammerWeight α k : ℂ) * ψ k w * (η * z) ^ k /
            (1 - η * z * φ w) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ) := by
    intro w hw z hz
    rw [adjoint_genWeightedCompDiffOp_reproducingKernel hφ hL hw, map_sum,
      sum_weightedBergmanHilbert_apply_local, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smulₛₗ, Complex.star_def, Complex.conj_conj, WeightedBergmanHilbert.smul_apply,
      weightedBergmanConj_derivReproducingKernel_apply_of_mem α μ η hμ hη k (hφ.mapsTo hw) hz,
      show 1 - φ w * η * z = 1 - η * z * φ w by ring]
    ring
  constructor
  · intro h z hz w hw
    have heq := h w hw z hz
    rw [hLHS w hw hz, hRHS w hw hz] at heq
    exact mul_left_cancel₀ hμ0 heq
  · intro h w hw z hz
    rw [hLHS w hw hz, hRHS w hw hz, h z hz w hw]

/-- Reproducing-kernel characterization of $\mathcal{C}_{\mu,\eta}$-symmetry for a bounded
single-term weighted composition-differentiation operator $D_{n,\psi,\phi}$ (`n : ℕ`) on
`WeightedBergmanHilbert α`. -/
theorem weightedCompDiffOp_isCSymmetric_iff_kernel {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {ψ φ : ℂ → ℂ} {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) (hφ : IsAnalyticSelfMap φ)
    (hD : IsBoundedWeightedCompDiff α n ψ φ) :
    ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
        (weightedCompDiffOp hD) ↔
      ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        ψ z * w ^ n / (1 - η * w * φ z) ^ (((n : ℝ) + α + 2 : ℝ) : ℂ) =
          ψ w * z ^ n / (1 - η * z * φ w) ^ (((n : ℝ) + α + 2 : ℝ) : ℂ) := by
  have hα : -1 < α := Fact.out
  have hμ0 : μ ≠ 0 := by intro h; simp [h] at hμ
  have hη0 : η ≠ 0 := by intro h; simp [h] at hη
  have hp0 : (pochhammerWeight α n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pochhammerWeight_pos hα n).ne'
  have hc0 : μ * (pochhammerWeight α n : ℂ) * η ^ n ≠ 0 :=
    mul_ne_zero (mul_ne_zero hμ0 hp0) (pow_ne_zero n hη0)
  rw [isCSymmetric_weightedBergmanConj_iff_reproducingKernel hμ hη (weightedCompDiffOp hD)]
  have hLHS : ∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
      weightedCompDiffOp hD (weightedBergmanConj α μ η hμ hη (reproducingKernel α w hw)) z =
        (μ * (pochhammerWeight α n : ℂ) * η ^ n) *
          (ψ z * w ^ n / (1 - η * w * φ z) ^ (((n : ℝ) + α + 2 : ℝ) : ℂ)) := by
    intro w hw z hz
    rw [weightedCompDiffOp_apply_of_mem hD _ hz, weightedCompDiffFun_apply,
      iteratedDeriv_weightedBergmanConj_reproducingKernel α μ η hμ hη n hw (hφ.mapsTo hz), mul_pow]
    ring
  have hRHS : ∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
      weightedBergmanConj α μ η hμ hη
          ((weightedCompDiffOp hD).adjoint (reproducingKernel α w hw)) z =
        (μ * (pochhammerWeight α n : ℂ) * η ^ n) *
          (ψ w * z ^ n / (1 - η * z * φ w) ^ (((n : ℝ) + α + 2 : ℝ) : ℂ)) := by
    intro w hw z hz
    rw [adjoint_weightedCompDiffOp_reproducingKernel hφ hD hw, map_smulₛₗ,
      Complex.star_def, Complex.conj_conj, WeightedBergmanHilbert.smul_apply,
      weightedBergmanConj_derivReproducingKernel_apply_of_mem α μ η hμ hη n (hφ.mapsTo hw) hz,
      show 1 - φ w * η * z = 1 - η * z * φ w by ring, mul_pow]
    ring
  constructor
  · intro h z hz w hw
    have heq := h w hw z hz
    rw [hLHS w hw hz, hRHS w hw hz] at heq
    exact mul_left_cancel₀ hc0 heq
  · intro h w hw z hz
    rw [hLHS w hw hz, hRHS w hw hz, h z hz w hw]

/-! ### 3. Single-Term and Multi-Term $\mathcal{C}_{\mu,\eta}$-Symmetry Characterizations -/

private lemma norm_mul_mul_lt_one {η u v : ℂ} (hη : ‖η‖ = 1) (hu : u ∈ ball (0 : ℂ) 1)
    (hv : v ∈ ball (0 : ℂ) 1) : ‖η * u * v‖ < 1 := by
  rw [norm_mul, norm_mul, hη, one_mul]
  exact (mul_le_of_le_one_right (norm_nonneg u) (mem_ball_zero_iff.mp hv).le).trans_lt
    (mem_ball_zero_iff.mp hu)

private lemma linearFractional_denom_prod_eq {η b c₀ : ℂ} {φ : ℂ → ℂ} (hη : ‖η‖ = 1)
    (hb : b ∈ ball (0 : ℂ) 1) (hφ : IsAnalyticSelfMap φ)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = b + c₀ * z / (1 - η * b * z))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) (s : ℝ) :
    (1 - η * b * z) ^ (s : ℂ) * (1 - η * w * φ z) ^ (s : ℂ) =
      (1 - η * b * z - η * b * w + η ^ 2 * b ^ 2 * w * z - η * c₀ * w * z) ^ (s : ℂ) := by
  have hnbz : ‖η * b * z‖ < 1 := norm_mul_mul_lt_one hη hb hz
  have hnwφ : ‖η * w * φ z‖ < 1 := norm_mul_mul_lt_one hη hw (hφ.mapsTo hz)
  have hne : 1 - η * b * z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hnbz
  rw [← mul_cpow_ofReal_of_re_pos (re_one_sub_pos_of_norm_lt_one hnbz)
    (re_one_sub_pos_of_norm_lt_one hnwφ) s, hφ_eq z hz]
  congr 1
  field_simp [hne]
  ring

private lemma symbol_kernel_term_symm {η b c₀ : ℂ} {φ : ℂ → ℂ} (hη : ‖η‖ = 1)
    (hb : b ∈ ball (0 : ℂ) 1) (hφ : IsAnalyticSelfMap φ)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = b + c₀ * z / (1 - η * b * z))
    (k : ℕ) (s : ℝ) (a : ℂ) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    (a * z ^ k / (1 - η * b * z) ^ (s : ℂ)) * w ^ k / (1 - η * w * φ z) ^ (s : ℂ) =
      (a * w ^ k / (1 - η * b * w) ^ (s : ℂ)) * z ^ k / (1 - η * z * φ w) ^ (s : ℂ) := by
  rw [div_mul_eq_mul_div, div_div, linearFractional_denom_prod_eq hη hb hφ hφ_eq hz hw s,
    div_mul_eq_mul_div, div_div, linearFractional_denom_prod_eq hη hb hφ hφ_eq hw hz s]
  congr 1
  · ring
  · congr 1; ring

/-- Sufficiency of linear-fractional symbols for $\mathcal{C}_{\mu,\eta}$-symmetry of a bounded
single-term weighted composition-differentiation operator $D_{n,\psi,\phi}$ (`n : ℕ`). -/
theorem weightedCompDiffOp_isCSymmetric_of_symbol {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {ψ φ : ℂ → ℂ} {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1)
    {a c₀ b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) (hφ : IsAnalyticSelfMap φ)
    (hD : IsBoundedWeightedCompDiff α n ψ φ)
    (hψ_eq : ∀ z ∈ ball (0 : ℂ) 1,
      ψ z = a * z ^ n / (1 - η * b * z) ^ (((n : ℝ) + α + 2 : ℝ) : ℂ))
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = b + c₀ * z / (1 - η * b * z)) :
    ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
      (weightedCompDiffOp hD) := by
  rw [weightedCompDiffOp_isCSymmetric_iff_kernel hμ hη hφ hD]
  intro z hz w hw
  rw [hψ_eq z hz, hψ_eq w hw]
  exact symbol_kernel_term_symm hη hb hφ hφ_eq n ((n : ℝ) + α + 2) a hz hw

-- Theorem 2.1 (`\label{thm-2.1}`, sufficiency direction `⇐`)
/-- Sufficiency of linear-fractional symbols for $\mathcal{C}_{\mu,\eta}$-symmetry of a bounded
generalized weighted composition-differentiation operator $L_{n,\psi,\phi}$. -/
theorem genWeightedCompDiffOp_isCSymmetric_of_symbol {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {c a : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1)
    {c₀ b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) (hφ : IsAnalyticSelfMap φ)
    (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hψ_eq : ∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1,
      ψ k z = a k * z ^ k / (1 - η * b * z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ))
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = b + c₀ * z / (1 - η * b * z)) :
    ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
      (genWeightedCompDiffOp hL) := by
  rw [genWeightedCompDiffOp_isCSymmetric_iff_kernel hμ hη hφ hL]
  intro z hz w hw
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hterm := symbol_kernel_term_symm hη hb hφ hφ_eq k ((k : ℝ) + α + 2) (a k) hz hw
  rw [hψ_eq k hk z hz, hψ_eq k hk w hw, mul_pow η w k, mul_pow η z k]
  calc c k * (pochhammerWeight α k : ℂ) *
        (a k * z ^ k / (1 - η * b * z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ)) * (η ^ k * w ^ k) /
          (1 - η * w * φ z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ)
      = (c k * (pochhammerWeight α k : ℂ) * η ^ k) *
          ((a k * z ^ k / (1 - η * b * z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ)) * w ^ k /
            (1 - η * w * φ z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ)) := by ring
    _ = (c k * (pochhammerWeight α k : ℂ) * η ^ k) *
          ((a k * w ^ k / (1 - η * b * w) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ)) * z ^ k /
            (1 - η * z * φ w) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ)) := by rw [hterm]
    _ = c k * (pochhammerWeight α k : ℂ) *
        (a k * w ^ k / (1 - η * b * w) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ)) * (η ^ k * z ^ k) /
          (1 - η * z * φ w) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ) := by ring

private lemma tendsto_inv_add_two_zero :
    Tendsto (fun j : ℕ ↦ (((j + 2 : ℕ) : ℂ)⁻¹)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun j : ℕ ↦ (((j + 2 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  exact ((Complex.continuous_ofReal.tendsto 0).comp hreal).congr fun j ↦ by simp

private lemma inv_add_two_mem_ball (j : ℕ) : (((j + 2 : ℕ) : ℂ)⁻¹) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_inv, Complex.norm_natCast]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < j + 2 by omega))

private lemma inv_add_two_ne_zero (j : ℕ) : (((j + 2 : ℕ) : ℂ)⁻¹) ≠ 0 :=
  inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))

private lemma continuousAt_cpow_denom_zero {η : ℂ} (hη : ‖η‖ = 1) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (s : ℝ) :
    ContinuousAt (fun w : ℂ ↦ (1 - η * w * φ z) ^ (s : ℂ)) 0 ∧
      ContinuousAt (fun w : ℂ ↦ (1 - η * z * φ w) ^ (s : ℂ)) 0 := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hφ_diff : DifferentiableAt ℂ φ 0 :=
    hφ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0_mem)
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - η * w * φ z) 0 :=
    (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_id.const_mul η).mul_const (φ z))
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - η * z * φ w) 0 :=
    (differentiableAt_const (1 : ℂ)).sub (hφ_diff.const_mul (η * z))
  have hs1 : (1 - η * (0 : ℂ) * φ z) ∈ Complex.slitPlane := by simp [Complex.one_mem_slitPlane]
  have hs2 : (1 - η * z * φ 0) ∈ Complex.slitPlane :=
    one_sub_mem_slitPlane_of_norm_lt_one (norm_mul_mul_lt_one hη hz (hφ.mapsTo h0_mem))
  exact ⟨(hd1.cpow_const hs1).continuousAt, (hd2.cpow_const hs2).continuousAt⟩

/-- Unique Taylor parameter extraction for any $\mathcal{C}_{\mu,\eta}$-symmetric bounded
single-term operator $D_{n,\psi,\phi}$ with `ψ` holomorphic and not identically zero on
`Metric.ball (0 : ℂ) 1`: the symbol parameters equal `a = (n!)⁻¹ * iteratedDeriv n ψ 0 ≠ 0`,
`b = φ 0 ∈ Metric.ball (0 : ℂ) 1`, and `c₀ = deriv φ 0`. -/
theorem weightedCompDiffOp_eq_symbol_of_isCSymmetric {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {ψ φ : ℂ → ℂ} {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) (hφ : IsAnalyticSelfMap φ)
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0)
    (hD : IsBoundedWeightedCompDiff α n ψ φ)
    (hSymm : ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
      (weightedCompDiffOp hD)) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n ψ 0 ≠ 0 ∧ φ 0 ∈ ball (0 : ℂ) 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        ψ z = ((n.factorial : ℂ)⁻¹ * iteratedDeriv n ψ 0) * z ^ n /
          (1 - η * φ 0 * z) ^ (((n : ℝ) + α + 2 : ℝ) : ℂ)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, φ z = φ 0 + deriv φ 0 * z / (1 - η * φ 0 * z)) := by
  have hα : -1 < α := Fact.out
  set s : ℝ := (n : ℝ) + α + 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hη_ne : η ≠ 0 := by intro h; simp [h] at hη
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hb_mem : φ 0 ∈ ball (0 : ℂ) 1 := hφ.mapsTo h0_mem
  have hker := (weightedCompDiffOp_isCSymmetric_iff_kernel hμ hη hφ hD).mp hSymm
  obtain ⟨m, g, hg, hg0_ne, hg0_eq, hψg⟩ := exists_pow_mul_eq_of_differentiableOn_ball hψ hψ_ne
  let u : ℕ → ℂ := fun j ↦ (((j + 2 : ℕ) : ℂ)⁻¹)
  have hu_tend : Tendsto u atTop (𝓝 0) := tendsto_inv_add_two_zero
  have hg_cont0 : ContinuousAt g 0 :=
    hg.continuousOn.continuousAt (isOpen_ball.mem_nhds h0_mem)
  have hlim : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → z ≠ 0 →
      z ^ (m - n) * g z * (0 : ℂ) ^ (n - m) =
        (0 : ℂ) ^ (m - n) * g 0 * z ^ (n - m) / (1 - η * z * φ 0) ^ (s : ℂ) := by
    intro z hz hz_ne
    obtain ⟨hc1, hc2⟩ := continuousAt_cpow_denom_zero hη hφ hz s
    have hden0_ne : (1 - η * z * φ 0) ^ (s : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr <| Or.inl <|
        one_sub_ne_zero_of_norm_lt_one (norm_mul_mul_lt_one hη hz hb_mem)
    let d : ℕ := min m n
    have hdm : d + (m - n) = m := by omega
    have hdn : d + (n - m) = n := by omega
    have hseq : ∀ j : ℕ,
        z ^ (m - n) * g z * (u j) ^ (n - m) / (1 - η * u j * φ z) ^ (s : ℂ) =
          (u j) ^ (m - n) * g (u j) * z ^ (n - m) / (1 - η * z * φ (u j)) ^ (s : ℂ) := by
      intro j
      have hij := hker z hz (u j) (inv_add_two_mem_ball j)
      rw [hψg z hz, hψg (u j) (inv_add_two_mem_ball j),
        show z ^ m = z ^ d * z ^ (m - n) by rw [← pow_add, hdm],
        show z ^ n = z ^ d * z ^ (n - m) by rw [← pow_add, hdn],
        show (u j) ^ m = (u j) ^ d * (u j) ^ (m - n) by rw [← pow_add, hdm],
        show (u j) ^ n = (u j) ^ d * (u j) ^ (n - m) by rw [← pow_add, hdn]] at hij
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d hz_ne)
        (pow_ne_zero d (inv_add_two_ne_zero j)))
      calc (z ^ d * (u j) ^ d) *
            (z ^ (m - n) * g z * (u j) ^ (n - m) / (1 - η * u j * φ z) ^ (s : ℂ))
          = (z ^ d * z ^ (m - n)) * g z * ((u j) ^ d * (u j) ^ (n - m)) /
              (1 - η * u j * φ z) ^ (s : ℂ) := by ring
        _ = ((u j) ^ d * (u j) ^ (m - n)) * g (u j) * (z ^ d * z ^ (n - m)) /
              (1 - η * z * φ (u j)) ^ (s : ℂ) := hij
        _ = (z ^ d * (u j) ^ d) *
            ((u j) ^ (m - n) * g (u j) * z ^ (n - m) / (1 - η * z * φ (u j)) ^ (s : ℂ)) := by ring
    have hL : Tendsto
        (fun j : ℕ ↦ z ^ (m - n) * g z * (u j) ^ (n - m) / (1 - η * u j * φ z) ^ (s : ℂ))
        atTop (𝓝 (z ^ (m - n) * g z * (0 : ℂ) ^ (n - m) / (1 - η * 0 * φ z) ^ (s : ℂ))) :=
      (tendsto_const_nhds.mul (hu_tend.pow (n - m))).div (hc1.tendsto.comp hu_tend) (by simp)
    have hR : Tendsto
        (fun j : ℕ ↦ (u j) ^ (m - n) * g (u j) * z ^ (n - m) / (1 - η * z * φ (u j)) ^ (s : ℂ))
        atTop (𝓝 ((0 : ℂ) ^ (m - n) * g 0 * z ^ (n - m) / (1 - η * z * φ 0) ^ (s : ℂ))) :=
      (((hu_tend.pow (m - n)).mul (hg_cont0.tendsto.comp hu_tend)).mul tendsto_const_nhds).div
        (hc2.tendsto.comp hu_tend) hden0_ne
    have heq := tendsto_nhds_unique hL (hR.congr fun j ↦ (hseq j).symm)
    simpa using heq
  have hmn : m = n := by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hz_half : (2⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 := by simp; norm_num
      have hz_ne : (2⁻¹ : ℂ) ≠ 0 := by norm_num
      have heq := hlim hz_half hz_ne
      have hden0_ne : (1 - η * (2⁻¹ : ℂ) * φ 0) ^ (s : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr <| Or.inl <|
          one_sub_ne_zero_of_norm_lt_one (norm_mul_mul_lt_one hη hz_half hb_mem)
      rw [Nat.sub_eq_zero_of_le hlt.le, pow_zero, one_mul, pow_zero, one_mul,
        zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero] at heq
      have hnum0 := (div_eq_zero_iff.mp heq.symm).resolve_right hden0_ne
      exact absurd ((mul_eq_zero.mp hnum0).resolve_right (pow_ne_zero _ hz_ne)) hg0_ne
    · rfl
    · obtain ⟨z₀, hz₀, hψz₀⟩ := hψ_ne
      exfalso
      apply hψz₀
      rcases eq_or_ne z₀ 0 with rfl | hz₀_ne
      · rw [hψg 0 hz₀, zero_pow (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le n) hgt)), zero_mul]
      · have heq := hlim hz₀ hz₀_ne
        rw [Nat.sub_eq_zero_of_le hgt.le, pow_zero, mul_one,
          zero_pow (Nat.sub_ne_zero_of_lt hgt), zero_mul, zero_mul, zero_div] at heq
        rw [hψg z₀ hz₀, (mul_eq_zero.mp heq).resolve_left (pow_ne_zero _ hz₀_ne), mul_zero]
  subst hmn
  have hg_formula : ∀ z ∈ ball (0 : ℂ) 1, g z = g 0 / (1 - η * φ 0 * z) ^ (s : ℂ) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz_ne
    · simp
    · have heq := hlim hz hz_ne
      simp only [Nat.sub_self, pow_zero, one_mul, mul_one] at heq
      rw [heq, show 1 - η * z * φ 0 = 1 - η * φ 0 * z by ring]
  have hψ_formula : ∀ z ∈ ball (0 : ℂ) 1,
      ψ z = ((m.factorial : ℂ)⁻¹ * iteratedDeriv m ψ 0) * z ^ m /
        (1 - η * φ 0 * z) ^ (s : ℂ) := by
    intro z hz
    rw [hψg z hz, hg_formula z hz, hg0_eq]
    ring
  have hcpow_eq : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      ((1 - η * φ 0 * z) * (1 - η * w * φ z)) ^ (s : ℂ) =
        ((1 - η * φ 0 * w) * (1 - η * z * φ w)) ^ (s : ℂ) := by
    intro z hz w hw
    have h1 : 0 < (1 - η * φ 0 * z).re :=
      re_one_sub_pos_of_norm_lt_one (norm_mul_mul_lt_one hη hb_mem hz)
    have h2 : 0 < (1 - η * w * φ z).re :=
      re_one_sub_pos_of_norm_lt_one (norm_mul_mul_lt_one hη hw (hφ.mapsTo hz))
    have h3 : 0 < (1 - η * φ 0 * w).re :=
      re_one_sub_pos_of_norm_lt_one (norm_mul_mul_lt_one hη hb_mem hw)
    have h4 : 0 < (1 - η * z * φ w).re :=
      re_one_sub_pos_of_norm_lt_one (norm_mul_mul_lt_one hη hz (hφ.mapsTo hw))
    rw [mul_cpow_ofReal_of_re_pos h1 h2 s, mul_cpow_ofReal_of_re_pos h3 h4 s]
    rcases eq_or_ne z 0 with rfl | hz_ne
    · simp [show η * φ 0 * w = η * w * φ 0 by ring]
    rcases eq_or_ne w 0 with rfl | hw_ne
    · simp [show η * φ 0 * z = η * z * φ 0 by ring]
    have hij := hker z hz w hw
    rw [hψg z hz, hg_formula z hz, hψg w hw, hg_formula w hw] at hij
    have hnum_ne : g 0 * z ^ m * w ^ m ≠ 0 :=
      mul_ne_zero (mul_ne_zero hg0_ne (pow_ne_zero m hz_ne)) (pow_ne_zero m hw_ne)
    have hinv : ((1 - η * φ 0 * z) ^ (s : ℂ) * (1 - η * w * φ z) ^ (s : ℂ))⁻¹ =
        ((1 - η * φ 0 * w) ^ (s : ℂ) * (1 - η * z * φ w) ^ (s : ℂ))⁻¹ := by
      apply mul_left_cancel₀ hnum_ne
      calc (g 0 * z ^ m * w ^ m) *
            ((1 - η * φ 0 * z) ^ (s : ℂ) * (1 - η * w * φ z) ^ (s : ℂ))⁻¹
          = z ^ m * (g 0 / (1 - η * φ 0 * z) ^ (s : ℂ)) * w ^ m /
              (1 - η * w * φ z) ^ (s : ℂ) := by rw [mul_inv]; ring
        _ = w ^ m * (g 0 / (1 - η * φ 0 * w) ^ (s : ℂ)) * z ^ m /
              (1 - η * z * φ w) ^ (s : ℂ) := hij
        _ = (g 0 * z ^ m * w ^ m) *
            ((1 - η * φ 0 * w) ^ (s : ℂ) * (1 - η * z * φ w) ^ (s : ℂ))⁻¹ := by rw [mul_inv]; ring
    exact inv_injective hinv
  have hφ_formula : ∀ z ∈ ball (0 : ℂ) 1, φ z = φ 0 + deriv φ 0 * z / (1 - η * φ 0 * z) := by
    intro z hz
    have hnbz : ‖η * φ 0 * z‖ < 1 := norm_mul_mul_lt_one hη hb_mem hz
    have hslit : 1 - η * φ 0 * z ∈ Complex.slitPlane := one_sub_mem_slitPlane_of_norm_lt_one hnbz
    have hne : 1 - η * φ 0 * z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hnbz
    let F₁ : ℂ → ℂ := fun w ↦ (1 - η * φ 0 * z) * (1 - η * w * φ z)
    let F₂ : ℂ → ℂ := fun w ↦ (1 - η * φ 0 * w) * (1 - η * z * φ w)
    have hF₁0 : F₁ 0 = 1 - η * φ 0 * z := by simp [F₁]
    have hF₂0 : F₂ 0 = 1 - η * φ 0 * z := by simp [F₂]; ring
    have hdF₁ : HasDerivAt F₁ ((1 - η * φ 0 * z) * (-(η * φ z))) 0 := by
      have hw1 : HasDerivAt (fun w : ℂ ↦ 1 - η * w * φ z) (-(η * φ z)) 0 := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_id (0 : ℂ)).const_mul (η * φ z)).const_sub (1 : ℂ)
      exact hw1.const_mul (1 - η * φ 0 * z)
    have hdφ0 : HasDerivAt φ (deriv φ 0) 0 :=
      (hφ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hdF₂ : HasDerivAt F₂
        ((-(η * φ 0)) * (1 - η * z * φ 0) + (1 - η * φ 0 * 0) * (-(η * z * deriv φ 0))) 0 := by
      have hw1 : HasDerivAt (fun w : ℂ ↦ 1 - η * φ 0 * w) (-(η * φ 0)) 0 := by
        simpa [mul_assoc] using ((hasDerivAt_id (0 : ℂ)).const_mul (η * φ 0)).const_sub (1 : ℂ)
      have hw2 : HasDerivAt (fun w : ℂ ↦ 1 - η * z * φ w) (-(η * z * deriv φ 0)) 0 := by
        simpa [mul_assoc] using (hdφ0.const_mul (η * z)).const_sub (1 : ℂ)
      exact hw1.fun_mul hw2
    have hd1 := hdF₁.cpow_const (c := (s : ℂ)) (by rwa [hF₁0])
    have hd2 := hdF₂.cpow_const (c := (s : ℂ)) (by rwa [hF₂0])
    have hev : (fun w : ℂ ↦ (F₁ w) ^ (s : ℂ)) =ᶠ[𝓝 (0 : ℂ)] (fun w : ℂ ↦ (F₂ w) ^ (s : ℂ)) := by
      filter_upwards [isOpen_ball.mem_nhds h0_mem] with w hw
      exact hcpow_eq z hz w hw
    have hderiv_eq :
        (s : ℂ) * (F₁ 0) ^ ((s : ℂ) - 1) * ((1 - η * φ 0 * z) * (-(η * φ z))) =
          (s : ℂ) * (F₂ 0) ^ ((s : ℂ) - 1) *
            ((-(η * φ 0)) * (1 - η * z * φ 0) + (1 - η * φ 0 * 0) * (-(η * z * deriv φ 0))) := by
      rw [← hd1.deriv, ← hd2.deriv]
      exact hev.deriv_eq
    rw [hF₁0, hF₂0] at hderiv_eq
    have hpow_ne : (1 - η * φ 0 * z) ^ ((s : ℂ) - 1) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
    have hinner := mul_left_cancel₀ (mul_ne_zero hs_ne hpow_ne) hderiv_eq
    have hlin : (1 - η * φ 0 * z) * φ z = φ 0 * (1 - η * φ 0 * z) + deriv φ 0 * z := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr hη_ne)
      linear_combination hinner
    apply mul_left_cancel₀ hne
    rw [mul_add, mul_div_cancel₀ _ hne, hlin]
    ring
  exact ⟨hg0_eq ▸ hg0_ne, hb_mem, hψ_formula, hφ_formula⟩

/-- Any linear-fractional symbol parameters `(a, c₀, b)` representing `ψ` and `φ` on
`Metric.ball (0 : ℂ) 1` are uniquely determined by Taylor data at the origin:
`a = (n!)⁻¹ * iteratedDeriv n ψ 0`, `b = φ 0`, and `c₀ = deriv φ 0`. -/
theorem eq_taylor_params_of_symbol {n : ℕ} {ψ φ : ℂ → ℂ} {η a c₀ b : ℂ} (hη : ‖η‖ = 1)
    (hb : b ∈ ball (0 : ℂ) 1) (s : ℝ)
    (hψ_eq : ∀ z ∈ ball (0 : ℂ) 1, ψ z = a * z ^ n / (1 - η * b * z) ^ (s : ℂ))
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = b + c₀ * z / (1 - η * b * z)) :
    a = (n.factorial : ℂ)⁻¹ * iteratedDeriv n ψ 0 ∧ b = φ 0 ∧ c₀ = deriv φ 0 := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hb_eq : b = φ 0 := by
    have h0 := hφ_eq 0 h0_mem
    simpa using h0.symm
  have hg_diff : DifferentiableOn ℂ (fun z : ℂ ↦ a / (1 - η * b * z) ^ (s : ℂ))
      (ball (0 : ℂ) 1) := by
    have hsub : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - η * b * z) (ball (0 : ℂ) 1) :=
      (differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (η * b))
    have hpow := hsub.cpow_const (c := ((-s : ℝ) : ℂ)) fun z hz ↦
      one_sub_mem_slitPlane_of_norm_lt_one (norm_mul_mul_lt_one hη hb hz)
    refine ((differentiableOn_const a).mul hpow).congr fun z _ ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [div_eq_mul_inv, Complex.ofReal_neg, Complex.cpow_neg]
  have hderiv_ψ :=
    iteratedDeriv_eq_factorial_mul_of_eqOn_pow_mul (ψ := ψ) n hg_diff fun z hz ↦ by
      rw [hψ_eq z hz]; ring
  simp only [mul_zero, sub_zero, Complex.one_cpow, div_one] at hderiv_ψ
  have ha_eq : a = (n.factorial : ℂ)⁻¹ * iteratedDeriv n ψ 0 := by
    rw [hderiv_ψ, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  have hc_eq : c₀ = deriv φ 0 := by
    have hev : φ =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ b + c₀ * z / (1 - η * b * z) := by
      filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
      exact hφ_eq z hz
    have hd_num : HasDerivAt (fun z : ℂ ↦ c₀ * z) c₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul c₀
    have hd_den : HasDerivAt (fun z : ℂ ↦ 1 - η * b * z) (-(η * b)) 0 := by
      simpa [mul_assoc] using ((hasDerivAt_id (0 : ℂ)).const_mul (η * b)).const_sub (1 : ℂ)
    have hd_rhs : HasDerivAt (fun z : ℂ ↦ b + c₀ * z / (1 - η * b * z)) c₀ 0 := by
      simpa using (hd_num.div hd_den (by simp)).const_add b
    rw [hev.deriv_eq, hd_rhs.deriv]
  exact ⟨ha_eq, hb_eq, hc_eq⟩

-- Unnumbered Corollary (`main.tex`, lines 361--367)
/-- Complete symbol characterization of $\mathcal{C}_{\mu,\eta}$-symmetry for a bounded weighted
composition-differentiation operator $D_{n,\psi,\phi}$ (`n : ℕ`) with nonzero holomorphic weight
`ψ` on `WeightedBergmanHilbert α`. -/
theorem weightedCompDiffOp_isCSymmetric_iff {α : ℝ} [Fact (-1 < α)] {n : ℕ} {ψ φ : ℂ → ℂ}
    {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) (hφ : IsAnalyticSelfMap φ)
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0)
    (hD : IsBoundedWeightedCompDiff α n ψ φ) :
    ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
        (weightedCompDiffOp hD) ↔
      ∃ (a c₀ : ℂ) (b : ℂ), b ∈ ball (0 : ℂ) 1 ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          ψ z = a * z ^ n / (1 - η * b * z) ^ (((n : ℝ) + α + 2 : ℝ) : ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1, φ z = b + c₀ * z / (1 - η * b * z)) := by
  constructor
  · intro hSymm
    obtain ⟨_, hb, hψ_eq, hφ_eq⟩ :=
      weightedCompDiffOp_eq_symbol_of_isCSymmetric hμ hη hφ hψ hψ_ne hD hSymm
    exact ⟨(n.factorial : ℂ)⁻¹ * iteratedDeriv n ψ 0, deriv φ 0, φ 0, hb, hψ_eq, hφ_eq⟩
  · rintro ⟨a, c₀, b, hb, hψ_eq, hφ_eq⟩
    exact weightedCompDiffOp_isCSymmetric_of_symbol hμ hη hb hφ hD hψ_eq hφ_eq

-- Corollary 2.2 (`\label{cor-2.2}`, lines 369--375)
/-- Explicit `n = 1` symbol characterization of $\mathcal{C}_{\mu,\eta}$-symmetry for a bounded
first-order weighted composition-differentiation operator $D_{1,\psi,\phi}$ with nonzero
holomorphic weight `ψ` on `WeightedBergmanHilbert α`. -/
theorem weightedCompDiffOp_one_isCSymmetric_iff {α : ℝ} [Fact (-1 < α)] {ψ φ : ℂ → ℂ}
    {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) (hφ : IsAnalyticSelfMap φ)
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0)
    (hD : IsBoundedWeightedCompDiff α 1 ψ φ) :
    ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
        (weightedCompDiffOp hD) ↔
      ∃ (a c₀ : ℂ) (b : ℂ), b ∈ ball (0 : ℂ) 1 ∧
        (∀ z ∈ ball (0 : ℂ) 1, ψ z = a * z / (1 - η * b * z) ^ ((α + 3 : ℝ) : ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1, φ z = b + c₀ * z / (1 - η * b * z)) := by
  rw [weightedCompDiffOp_isCSymmetric_iff hμ hη hφ hψ hψ_ne hD]
  have hexp : (((1 : ℕ) : ℝ) + α + 2 : ℝ) = α + 3 := by push_cast; ring
  simp_rw [pow_one, hexp]

/-- Componentwise $\mathcal{C}_{\mu,\eta}$-symmetry equivalence for the summands
`c k • weightedCompDiffOp (hD k hk)` (`1 ≤ k ≤ n`) with nonzero coefficients `c k ≠ 0` and nonzero
holomorphic weights `ψ k`. -/
theorem genWeightedCompDiffOp_isCSymmetric_componentwise_iff {α : ℝ} [Fact (-1 < α)]
    {n : ℕ} (hn : 1 ≤ n) {c : ℕ → ℂ} (hc : ∀ k ∈ Finset.Icc 1 n, c k ≠ 0)
    {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1)
    (hφ : IsAnalyticSelfMap φ)
    (hψ : ∀ k ∈ Finset.Icc 1 n, DifferentiableOn ℂ (ψ k) (ball (0 : ℂ) 1))
    (hψ_ne : ∀ k ∈ Finset.Icc 1 n, ∃ z ∈ ball (0 : ℂ) 1, ψ k z ≠ 0)
    (hD : ∀ k ∈ Finset.Icc 1 n, IsBoundedWeightedCompDiff α k (ψ k) φ) :
    (∀ (k : ℕ) (hk : k ∈ Finset.Icc 1 n),
        ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
          (c k • weightedCompDiffOp (hD k hk))) ↔
      ∃ (a : ℕ → ℂ) (c₀ : ℂ) (b : ℂ), b ∈ ball (0 : ℂ) 1 ∧
        (∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1,
          ψ k z = a k * z ^ k / (1 - η * b * z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1, φ z = b + c₀ * z / (1 - η * b * z)) := by
  constructor
  · intro hComp
    have hSymm_k : ∀ (k : ℕ) (hk : k ∈ Finset.Icc 1 n),
        ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
          (weightedCompDiffOp (hD k hk)) := fun k hk ↦ by
      have h1 := (hComp k hk).smul (c k)⁻¹
      rwa [inv_smul_smul₀ (hc k hk)] at h1
    have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    obtain ⟨_, hb, _, hφ_eq⟩ := weightedCompDiffOp_eq_symbol_of_isCSymmetric hμ hη hφ
      (hψ 1 h1_mem) (hψ_ne 1 h1_mem) (hD 1 h1_mem) (hSymm_k 1 h1_mem)
    refine ⟨fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k (ψ k) 0, deriv φ 0, φ 0, hb,
      fun k hk ↦ (weightedCompDiffOp_eq_symbol_of_isCSymmetric hμ hη hφ
        (hψ k hk) (hψ_ne k hk) (hD k hk) (hSymm_k k hk)).2.2.1,
      hφ_eq⟩
  · rintro ⟨a, c₀, b, hb, hψ_eq, hφ_eq⟩ k hk
    exact (weightedCompDiffOp_isCSymmetric_of_symbol hμ hη hb hφ (hD k hk)
      (hψ_eq k hk) hφ_eq).smul (c k)

/-! ### 4. Modal Diagonalization and Normality for Monomial and Origin-Fixing Symbols -/

/-- Diagonal modal eigenvalue
$\lambda_m = \sum_{k=1}^{\min(n,m)} c_k a_k \frac{m!}{(m-k)!}\,c_0^{m-k}$ of $L_{n,\psi,\phi}$ on
the $m$-th monomial $z^m$ when $\psi_k(z) = a_k z^k$ and $\phi(z) = c_0 z$. -/
def diagModalEigenvalue (n : ℕ) (c a : ℕ → ℂ) (c₀ : ℂ) (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 (min n m), c k * a k * (Nat.descFactorial m k : ℂ) * c₀ ^ (m - k)

/-- Definitional expansion of `diagModalEigenvalue`. -/
theorem diagModalEigenvalue_def (n : ℕ) (c a : ℕ → ℂ) (c₀ : ℂ) (m : ℕ) :
    diagModalEigenvalue n c a c₀ m =
      ∑ k ∈ Finset.Icc 1 (min n m), c k * a k * (Nat.descFactorial m k : ℂ) * c₀ ^ (m - k) := by
  rfl

/-- Extending the sum in `diagModalEigenvalue` to `Finset.Icc 1 n` leaves the value unchanged since
`Nat.descFactorial m k = 0` for `m < k`. -/
theorem diagModalEigenvalue_eq_sum_Icc (n : ℕ) (c a : ℕ → ℂ) (c₀ : ℂ) (m : ℕ) :
    diagModalEigenvalue n c a c₀ m =
      ∑ k ∈ Finset.Icc 1 n, c k * a k * (Nat.descFactorial m k : ℂ) * c₀ ^ (m - k) := by
  rw [diagModalEigenvalue_def]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left n m)) fun k hk hnot ↦ ?_
  have hmk : m < k := by
    rw [Finset.mem_Icc] at hk hnot
    push Not at hnot
    have hlt := hnot hk.1
    omega
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmk, Nat.cast_zero, mul_zero, zero_mul]

/-- At degree `m = 0`, `diagModalEigenvalue n c a c₀ 0` vanishes. -/
@[simp] theorem diagModalEigenvalue_zero (n : ℕ) (c a : ℕ → ℂ) (c₀ : ℂ) :
    diagModalEigenvalue n c a c₀ 0 = 0 := by
  simp [diagModalEigenvalue_def]

private lemma orthonormalBasis_eigenvector_of_monomial {α : ℝ} [Fact (-1 < α)]
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α} {d : ℕ → ℂ}
    (hT : ∀ m : ℕ, T (monomial α m) = d m • monomial α m) (m : ℕ) :
    T (orthonormalBasis α m) = d m • orthonormalBasis α m := by
  rw [orthonormalBasis_apply, map_smul, hT m, smul_comm]

private lemma adjoint_orthonormalBasis_eigenvector_of_monomial {α : ℝ} [Fact (-1 < α)]
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α} {d : ℕ → ℂ}
    (hT : ∀ m : ℕ, T (monomial α m) = d m • monomial α m) (m : ℕ) :
    T.adjoint (orthonormalBasis α m) = star (d m) • orthonormalBasis α m := by
  have hb := orthonormalBasis_eigenvector_of_monomial hT
  have horth := orthonormal_iff_ite.mp (orthonormalBasis α).orthonormal
  apply (orthonormalBasis α).repr.injective
  ext j
  rw [(orthonormalBasis α).repr_apply_apply, (orthonormalBasis α).repr_apply_apply,
    ContinuousLinearMap.adjoint_inner_right, hb j, inner_smul_left, inner_smul_right,
    horth j m, Complex.star_def]
  split_ifs with hjm
  · subst hjm; simp
  · simp

private lemma adjoint_monomial_eigenvector_of_monomial {α : ℝ} [Fact (-1 < α)]
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α} {d : ℕ → ℂ}
    (hT : ∀ m : ℕ, T (monomial α m) = d m • monomial α m) (m : ℕ) :
    T.adjoint (monomial α m) = star (d m) • monomial α m := by
  have hα : -1 < α := Fact.out
  let γ : ℝ := Real.sqrt (Real.Gamma ((m : ℝ) + α + 2) / ((m.factorial : ℝ) * Real.Gamma (2 + α)))
  have hγ_pos : 0 < γ :=
    Real.sqrt_pos.mpr (div_pos (Real.Gamma_pos_of_pos (by linarith [(Nat.cast_nonneg m :
        (0 : ℝ) ≤ m)])) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))
        (Real.Gamma_pos_of_pos (by linarith))))
  have hγ_ne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_pos.ne'
  have hbasis : orthonormalBasis α m = (γ : ℂ) • monomial α m := orthonormalBasis_apply α m
  have hadj := adjoint_orthonormalBasis_eigenvector_of_monomial hT m
  rw [hbasis, map_smul, smul_comm] at hadj
  have hsmul := congrArg (fun u : WeightedBergmanHilbert α ↦ (γ : ℂ)⁻¹ • u) hadj
  rwa [inv_smul_smul₀ hγ_ne, inv_smul_smul₀ hγ_ne] at hsmul

private lemma isStarNormal_of_monomial_eigenvector {α : ℝ} [Fact (-1 < α)]
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α} {d : ℕ → ℂ}
    (hT : ∀ m : ℕ, T (monomial α m) = d m • monomial α m) :
    IsStarNormal T := by
  have hadj := adjoint_monomial_eigenvector_of_monomial hT
  refine ⟨?_⟩
  change star T * T = T * star T
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine eq_of_eq_on_monomial fun m ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hT m, map_smul, hadj m, map_smul, hT m,
    smul_smul, smul_smul, mul_comm]

/-- Action of $L_{n,\psi,\phi}$ on `monomial α m` when $\psi_k(z) = a_k z^k$ (`1 ≤ k ≤ n`) and
$\phi(z) = c_0 z$ on `Metric.ball (0 : ℂ) 1`. -/
theorem genWeightedCompDiffOp_monomial_of_monomial_symbol {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {c a : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {c₀ : ℂ} (hφ : IsAnalyticSelfMap φ)
    (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hψ_eq : ∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1, ψ k z = a k * z ^ k)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) (m : ℕ) :
    genWeightedCompDiffOp hL (monomial α m) = diagModalEigenvalue n c a c₀ m • monomial α m := by
  have heq_mon : Set.EqOn (monomial α m : ℂ → ℂ) (· ^ m) (ball (0 : ℂ) 1) :=
    fun w hw ↦ monomial_apply_of_mem α m hw
  ext z hz
  rw [genWeightedCompDiffOp_apply_of_mem hL _ hz, genWeightedCompDiffFun_apply,
    WeightedBergmanHilbert.smul_apply, monomial_apply_of_mem α m hz,
    diagModalEigenvalue_eq_sum_Icc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [weightedCompDiffFun_apply, hψ_eq k hk z hz,
    heq_mon.iteratedDeriv_of_isOpen isOpen_ball k (hφ.mapsTo hz), iteratedDeriv_pow, hφ_eq z hz]
  rcases le_or_gt k m with hkm | hmk
  · rw [mul_pow, show c k * (a k * z ^ k * ((m.descFactorial k : ℂ) *
        (c₀ ^ (m - k) * z ^ (m - k)))) =
      c k * a k * (m.descFactorial k : ℂ) * c₀ ^ (m - k) * (z ^ k * z ^ (m - k)) by ring,
      ← pow_add, Nat.add_sub_of_le hkm]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmk, Nat.cast_zero]; ring

/-- Action of $L_{n,\psi,\phi}$ on the canonical orthonormal basis vector `orthonormalBasis α m`
when $\psi_k(z) = a_k z^k$ (`1 ≤ k ≤ n`) and $\phi(z) = c_0 z$ on `Metric.ball (0 : ℂ) 1`. -/
theorem genWeightedCompDiffOp_orthonormalBasis_of_monomial_symbol {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {c a : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {c₀ : ℂ} (hφ : IsAnalyticSelfMap φ)
    (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hψ_eq : ∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1, ψ k z = a k * z ^ k)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) (m : ℕ) :
    genWeightedCompDiffOp hL (orthonormalBasis α m) =
      diagModalEigenvalue n c a c₀ m • orthonormalBasis α m :=
  orthonormalBasis_eigenvector_of_monomial
    (genWeightedCompDiffOp_monomial_of_monomial_symbol hφ hL hψ_eq hφ_eq) m

/-- Action of the Hilbert-space adjoint $L^*_{n,\psi,\phi}$ on `orthonormalBasis α m` when
$\psi_k(z) = a_k z^k$ (`1 ≤ k ≤ n`) and $\phi(z) = c_0 z$ on `Metric.ball (0 : ℂ) 1`. -/
theorem adjoint_genWeightedCompDiffOp_orthonormalBasis_of_monomial_symbol {α : ℝ} [Fact (-1 < α)]
    {n : ℕ} {c a : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {c₀ : ℂ} (hφ : IsAnalyticSelfMap φ)
    (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hψ_eq : ∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1, ψ k z = a k * z ^ k)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) (m : ℕ) :
    (genWeightedCompDiffOp hL).adjoint (orthonormalBasis α m) =
      star (diagModalEigenvalue n c a c₀ m) • orthonormalBasis α m :=
  adjoint_orthonormalBasis_eigenvector_of_monomial
    (genWeightedCompDiffOp_monomial_of_monomial_symbol hφ hL hψ_eq hφ_eq) m

/-- Action of the Hilbert-space adjoint $L^*_{n,\psi,\phi}$ on `monomial α m` when
$\psi_k(z) = a_k z^k$ (`1 ≤ k ≤ n`) and $\phi(z) = c_0 z$ on `Metric.ball (0 : ℂ) 1`. -/
theorem adjoint_genWeightedCompDiffOp_monomial_of_monomial_symbol {α : ℝ} [Fact (-1 < α)]
    {n : ℕ} {c a : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {c₀ : ℂ} (hφ : IsAnalyticSelfMap φ)
    (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hψ_eq : ∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1, ψ k z = a k * z ^ k)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) (m : ℕ) :
    (genWeightedCompDiffOp hL).adjoint (monomial α m) =
      star (diagModalEigenvalue n c a c₀ m) • monomial α m :=
  adjoint_monomial_eigenvector_of_monomial
    (genWeightedCompDiffOp_monomial_of_monomial_symbol hφ hL hψ_eq hφ_eq) m

-- Theorem 2.2 (`\label{thm-2.2}`, repaired monomial-symbol normality theorem)
/-- Every bounded generalized weighted composition-differentiation operator $L_{n,\psi,\phi}$ on
`WeightedBergmanHilbert α` with monomial weights $\psi_k(z) = a_k z^k$ (`1 ≤ k ≤ n`) and linear
origin-fixing symbol $\phi(z) = c_0 z$ is normal (`IsStarNormal`). -/
theorem genWeightedCompDiffOp_isStarNormal_of_monomial_symbol {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {c a : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {c₀ : ℂ} (hφ : IsAnalyticSelfMap φ)
    (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hψ_eq : ∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1, ψ k z = a k * z ^ k)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) :
    IsStarNormal (genWeightedCompDiffOp hL) :=
  isStarNormal_of_monomial_eigenvector
    (genWeightedCompDiffOp_monomial_of_monomial_symbol hφ hL hψ_eq hφ_eq)

/-- Componentwise $\mathcal{C}_{\mu,\eta}$-symmetric generalized weighted
composition-differentiation operators $L_{n,\psi,\phi}$ (`1 ≤ n`, `c k ≠ 0`) whose analytic
self-map fixes the origin (`φ 0 = 0`) are normal (`IsStarNormal`). -/
theorem genWeightedCompDiffOp_isStarNormal_of_componentwise_isCSymmetric {α : ℝ} [Fact (-1 < α)]
    {n : ℕ} (hn : 1 ≤ n) {c : ℕ → ℂ} (hc : ∀ k ∈ Finset.Icc 1 n, c k ≠ 0)
    {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1)
    (hφ : IsAnalyticSelfMap φ) (hφ0 : φ 0 = 0)
    (hψ : ∀ k ∈ Finset.Icc 1 n, DifferentiableOn ℂ (ψ k) (ball (0 : ℂ) 1))
    (hψ_ne : ∀ k ∈ Finset.Icc 1 n, ∃ z ∈ ball (0 : ℂ) 1, ψ k z ≠ 0)
    (hD : ∀ k ∈ Finset.Icc 1 n, IsBoundedWeightedCompDiff α k (ψ k) φ)
    (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hComp : ∀ (k : ℕ) (hk : k ∈ Finset.Icc 1 n),
      ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
        (c k • weightedCompDiffOp (hD k hk))) :
    IsStarNormal (genWeightedCompDiffOp hL) := by
  obtain ⟨a, c₀, b, hb, hψ_sym, hφ_sym⟩ :=
    (genWeightedCompDiffOp_isCSymmetric_componentwise_iff hn hc hμ hη hφ hψ hψ_ne hD).mp hComp
  have hb0 : b = 0 := by
    have h0 := hφ_sym 0 (mem_ball_self zero_lt_one)
    simpa [hφ0] using h0.symm
  subst hb0
  exact genWeightedCompDiffOp_isStarNormal_of_monomial_symbol (a := a) (c₀ := c₀) hφ hL
    (fun k hk z hz ↦ by simpa using hψ_sym k hk z hz)
    (fun z hz ↦ by simpa using hφ_sym z hz)

/-- Action of a bounded single-term operator $D_{n,\psi,\phi}$ (`n : ℕ`) on `monomial α m` when
$\psi(z) = a z^n$ and $\phi(z) = c_0 z$ on `Metric.ball (0 : ℂ) 1`. -/
theorem weightedCompDiffOp_monomial_of_monomial_symbol {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {ψ φ : ℂ → ℂ} {a c₀ : ℂ} (hφ : IsAnalyticSelfMap φ)
    (hD : IsBoundedWeightedCompDiff α n ψ φ)
    (hψ_eq : ∀ z ∈ ball (0 : ℂ) 1, ψ z = a * z ^ n)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) (m : ℕ) :
    weightedCompDiffOp hD (monomial α m) =
      (a * (Nat.descFactorial m n : ℂ) * c₀ ^ (m - n)) • monomial α m := by
  have heq_mon : Set.EqOn (monomial α m : ℂ → ℂ) (· ^ m) (ball (0 : ℂ) 1) :=
    fun w hw ↦ monomial_apply_of_mem α m hw
  ext z hz
  rw [weightedCompDiffOp_apply_of_mem hD _ hz, weightedCompDiffFun_apply,
    WeightedBergmanHilbert.smul_apply, monomial_apply_of_mem α m hz, hψ_eq z hz,
    heq_mon.iteratedDeriv_of_isOpen isOpen_ball n (hφ.mapsTo hz), iteratedDeriv_pow, hφ_eq z hz]
  rcases le_or_gt n m with hnm | hmn
  · rw [mul_pow, show a * z ^ n * ((m.descFactorial n : ℂ) * (c₀ ^ (m - n) * z ^ (m - n))) =
        a * (m.descFactorial n : ℂ) * c₀ ^ (m - n) * (z ^ n * z ^ (m - n)) by ring,
      ← pow_add, Nat.add_sub_of_le hnm]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmn, Nat.cast_zero]; ring

-- Unnumbered Corollary (`main.tex`, lines 470--472)
/-- Every $\mathcal{C}_{\mu,\eta}$-symmetric bounded single-term weighted
composition-differentiation operator $D_{n,\psi,\phi}$ (`n : ℕ`) with nonzero holomorphic weight
`ψ` and origin-fixing symbol (`φ 0 = 0`) is normal (`IsStarNormal`). -/
theorem weightedCompDiffOp_isStarNormal_of_apply_zero_eq_zero {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {ψ φ : ℂ → ℂ} {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) (hφ : IsAnalyticSelfMap φ)
    (hφ0 : φ 0 = 0) (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) (hD : IsBoundedWeightedCompDiff α n ψ φ)
    (hSymm : ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
      (weightedCompDiffOp hD)) :
    IsStarNormal (weightedCompDiffOp hD) := by
  obtain ⟨_, _, hψ_eq, hφ_eq⟩ :=
    weightedCompDiffOp_eq_symbol_of_isCSymmetric hμ hη hφ hψ hψ_ne hD hSymm
  exact isStarNormal_of_monomial_eigenvector
    (weightedCompDiffOp_monomial_of_monomial_symbol
      (a := (n.factorial : ℂ)⁻¹ * iteratedDeriv n ψ 0) (c₀ := deriv φ 0) hφ hD
      (fun z hz ↦ by simpa [hφ0] using hψ_eq z hz)
      (fun z hz ↦ by simpa [hφ0] using hφ_eq z hz))

-- Corollary 2.4 (`\label{cor-2.4}`, lines 474--476)
/-- Every $\mathcal{C}_{\mu,\eta}$-symmetric bounded first-order weighted
composition-differentiation operator $D_{1,\psi,\phi}$ with nonzero holomorphic weight `ψ` and
origin-fixing symbol (`φ 0 = 0`) is normal (`IsStarNormal`). -/
theorem weightedCompDiffOp_one_isStarNormal_of_apply_zero_eq_zero {α : ℝ} [Fact (-1 < α)]
    {ψ φ : ℂ → ℂ} {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) (hφ : IsAnalyticSelfMap φ)
    (hφ0 : φ 0 = 0) (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) (hD : IsBoundedWeightedCompDiff α 1 ψ φ)
    (hSymm : ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
      (weightedCompDiffOp hD)) :
    IsStarNormal (weightedCompDiffOp hD) :=
  weightedCompDiffOp_isStarNormal_of_apply_zero_eq_zero hμ hη hφ hφ0 hψ hψ_ne hD hSymm

/-! ### 5. Non-Origin-Fixing Multi-Term Intended-Domain Witness -/

/-- For every `-1 < α` and unimodular parameters `‖μ‖ = 1`, `‖η‖ = 1`, the concrete two-term
generalized weighted composition-differentiation operator (`n = 2`, `c 1 = c 2 = 1`,
`a 1 = a 2 = 1`, `b = 1 / 4 ≠ 0`, `c₀ = 1 / 4 ≠ 0`) is bounded, nonzero, genuinely
non-origin-fixing (`φ 0 = 1 / 4 ≠ 0`), and $\mathcal{C}_{\mu,\eta}$-symmetric on
`WeightedBergmanHilbert α`. -/
theorem exists_nondegenerate_csymmetric_genWeightedCompDiffOp (α : ℝ) [Fact (-1 < α)]
    {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) :
    ∃ (c a : ℕ → ℂ) (ψ : ℕ → ℂ → ℂ) (φ : ℂ → ℂ) (c₀ b : ℂ)
      (hL : IsBoundedGenWeightedCompDiff α 2 c ψ φ),
      b ∈ ball (0 : ℂ) 1 ∧ b ≠ 0 ∧ c₀ ≠ 0 ∧ φ 0 ≠ 0 ∧ IsAnalyticSelfMap φ ∧
        (∀ k ∈ Finset.Icc 1 2, ∃ z ∈ ball (0 : ℂ) 1, ψ k z ≠ 0) ∧
        (∀ k ∈ Finset.Icc 1 2, ∀ z ∈ ball (0 : ℂ) 1,
          ψ k z = a k * z ^ k / (1 - η * b * z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1, φ z = b + c₀ * z / (1 - η * b * z)) ∧
        genWeightedCompDiffOp hL ≠ 0 ∧
        ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
          (genWeightedCompDiffOp hL) := by
  have hα : -1 < α := Fact.out
  let b : ℂ := 1 / 4
  let c₀ : ℂ := 1 / 4
  let c : ℕ → ℂ := fun _ ↦ 1
  let a : ℕ → ℂ := fun _ ↦ 1
  let φ : ℂ → ℂ := fun z ↦ b + c₀ * z / (1 - η * b * z)
  let ψ : ℕ → ℂ → ℂ := fun k z ↦ a k * z ^ k / (1 - η * b * z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ)
  have hb_norm : ‖b‖ = 1 / 4 := by norm_num [b]
  have hc₀_norm : ‖c₀‖ = 1 / 4 := by norm_num [c₀]
  have hb_ball : b ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hb_norm]; norm_num
  have hden_ge : ∀ z ∈ ball (0 : ℂ) 1, (3 / 4 : ℝ) ≤ ‖1 - η * b * z‖ := by
    intro z hz
    have hnbz : ‖η * b * z‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_mul, hη, hb_norm, one_mul]
      linarith [(mem_ball_zero_iff.mp hz).le]
    have htri := norm_sub_norm_le (1 : ℂ) (η * b * z)
    rw [norm_one] at htri
    linarith
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - η * b * z ≠ 0 :=
    fun z hz ↦ one_sub_ne_zero_of_norm_lt_one (norm_mul_mul_lt_one hη hb_ball hz)
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    (differentiableOn_const b).add <|
      ((differentiableOn_id.const_mul c₀).div
        ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (η * b))) hden_ne)
  have hφ_maps_r : Set.MapsTo φ (ball (0 : ℂ) 1) (closedBall (0 : ℂ) (7 / 12)) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    have hge := hden_ge z hz
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    have hdiv_le : ‖c₀ * z / (1 - η * b * z)‖ ≤ 1 / 3 := by
      rw [norm_div, norm_mul, hc₀_norm]
      have hnum : (1 / 4 : ℝ) * ‖z‖ ≤ 1 / 4 := by linarith
      calc (1 / 4 : ℝ) * ‖z‖ / ‖1 - η * b * z‖
          ≤ (1 / 4 : ℝ) / (3 / 4 : ℝ) :=
            div_le_div₀ (by norm_num) hnum (by norm_num) hge
        _ = 1 / 3 := by norm_num
    calc ‖b + c₀ * z / (1 - η * b * z)‖
        ≤ ‖b‖ + ‖c₀ * z / (1 - η * b * z)‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 3 := by linarith [hb_norm]
      _ = 7 / 12 := by norm_num
  have hφ_self : IsAnalyticSelfMap φ :=
    isAnalyticSelfMap_iff.mpr ⟨hφ_diff, hφ_maps_r.mono_right (closedBall_subset_ball (by norm_num))⟩
  have hψ_diff : ∀ k ∈ Finset.Icc 1 2, DifferentiableOn ℂ (ψ k) (ball (0 : ℂ) 1) := by
    intro k _
    have hsub : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - η * b * z) (ball (0 : ℂ) 1) :=
      (differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (η * b))
    have hpow := hsub.cpow_const (c := ((-((k : ℝ) + α + 2) : ℝ) : ℂ)) fun z hz ↦
      one_sub_mem_slitPlane_of_norm_lt_one (norm_mul_mul_lt_one hη hb_ball hz)
    refine (((differentiableOn_const (a k)).mul (differentiableOn_pow k)).mul hpow).congr
      fun z _ ↦ ?_
    dsimp only [ψ, Pi.mul_apply]
    rw [div_eq_mul_inv, Complex.ofReal_neg, Complex.cpow_neg]
  have hψ_bdd : ∀ k ∈ Finset.Icc 1 2, ∃ M ≥ 0, ∀ z ∈ ball (0 : ℂ) 1, ‖ψ k z‖ ≤ M := by
    intro k _
    have hs_nonneg : 0 ≤ (k : ℝ) + α + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    refine ⟨((3 / 4 : ℝ) ^ ((k : ℝ) + α + 2))⁻¹, by positivity, fun z hz ↦ ?_⟩
    have hge := hden_ge z hz
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    dsimp only [ψ, a]
    rw [one_mul, norm_div, norm_pow, Complex.norm_cpow_of_ne_zero (hden_ne z hz),
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one, div_eq_mul_inv]
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_le_rpow (by norm_num) hge hs_nonneg)
    calc ‖z‖ ^ k * (‖1 - η * b * z‖ ^ ((k : ℝ) + α + 2))⁻¹
        ≤ 1 * ((3 / 4 : ℝ) ^ ((k : ℝ) + α + 2))⁻¹ :=
          mul_le_mul (pow_le_one₀ (norm_nonneg z) hz1) hinv
            (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _)) zero_le_one
      _ = ((3 / 4 : ℝ) ^ ((k : ℝ) + α + 2))⁻¹ := one_mul _
  have hL : IsBoundedGenWeightedCompDiff α 2 c ψ φ :=
    isBoundedGenWeightedCompDiff_of_mapsTo_closedBall 2 c hψ_diff hψ_bdd hφ_diff
      ⟨7 / 12, by norm_num, by norm_num, hφ_maps_r⟩
  have hψ_ne : ∀ k ∈ Finset.Icc 1 2, ∃ z ∈ ball (0 : ℂ) 1, ψ k z ≠ 0 := by
    intro k _
    have hz_half : (2⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 := by simp; norm_num
    refine ⟨2⁻¹, hz_half, ?_⟩
    dsimp only [ψ, a]
    exact div_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero k (by norm_num)))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (hden_ne 2⁻¹ hz_half)))
  have hOp_ne : genWeightedCompDiffOp hL ≠ 0 := by
    intro h0
    have hz_half : (2⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 := by simp; norm_num
    have heval := congrArg (fun T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α ↦
      T (monomial α 1) 2⁻¹) h0
    simp only [zero_apply, WeightedBergmanHilbert.zero_apply,
      genWeightedCompDiffOp_apply_of_mem hL _ hz_half, genWeightedCompDiffFun_apply] at heval
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    have heq_mon : Set.EqOn (monomial α 1 : ℂ → ℂ) (· ^ 1) (ball (0 : ℂ) 1) :=
      fun w hw ↦ monomial_apply_of_mem α 1 hw
    rw [hIcc, Finset.sum_pair (by decide), weightedCompDiffFun_apply, weightedCompDiffFun_apply,
      heq_mon.iteratedDeriv_of_isOpen isOpen_ball 1 (hφ_self.mapsTo hz_half),
      heq_mon.iteratedDeriv_of_isOpen isOpen_ball 2 (hφ_self.mapsTo hz_half),
      iteratedDeriv_pow, iteratedDeriv_pow] at heval
    simp only [Nat.descFactorial_self, Nat.factorial_one, Nat.cast_one, Nat.sub_self, pow_zero,
      mul_one, show Nat.descFactorial 1 2 = 0 by decide, Nat.cast_zero, zero_mul, c] at heval
    have heval0 : ψ 1 2⁻¹ = 0 := by linear_combination heval
    have hψ1_ne : ψ 1 2⁻¹ ≠ 0 := by
      dsimp only [ψ, a]
      exact div_ne_zero (mul_ne_zero one_ne_zero (by norm_num))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (hden_ne 2⁻¹ hz_half)))
    exact hψ1_ne heval0
  refine ⟨c, a, ψ, φ, c₀, b, hL, hb_ball, by norm_num [b], by norm_num [c₀], ?_, hφ_self, hψ_ne,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, hOp_ne,
    genWeightedCompDiffOp_isCSymmetric_of_symbol hμ hη hb_ball hφ_self hL
      (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩
  simp [φ, b]

end
end

end Papers.arxiv_2308_13197
