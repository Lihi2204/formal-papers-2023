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

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2308_13197.ComplexSymmetryNormality
public import Papers.arxiv_2308_13197.SelfAdjointnessKernel

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Compactness Criteria and Spectral Theory on Weighted Bergman Spaces

Establishes concrete compactness criteria and full spectral characterizations for bounded
weighted composition-differentiation operators $D_{n,\psi,\phi}$ (`weightedCompDiffOp`) and
generalized weighted composition-differentiation operators
$L_{n,\psi,\phi} = \sum_{k=1}^n c_k D_{k,\psi_k,\phi}$ (`genWeightedCompDiffOp`) on the weighted
Bergman Hilbert space $\mathcal{A}^2_\alpha(\mathbb{D})$ (`WeightedBergmanHilbert α`, $\alpha > -1$)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_13197.isCompactOperator_of_orthonormalBasis_tendsto_zero`,
  `Papers.arxiv_2308_13197.isCompactOperator_of_monomial_tendsto_zero`,
  `Papers.arxiv_2308_13197.isBoundedWeightedCompDiff_monomial_linear`,
  `Papers.arxiv_2308_13197.isBoundedGenWeightedCompDiff_monomial_linear`,
  `Papers.arxiv_2308_13197.isCompactOperator_weightedCompDiffOp_monomial_symbol`,
  `Papers.arxiv_2308_13197.isCompactOperator_genWeightedCompDiffOp_monomial_symbol`:
  compactness of diagonal operators with eigenvalues tending to `0`, boundedness for linear
  contractive symbols, and compactness of $D_{n,\psi,\phi}$ and $L_{n,\psi,\phi}$ for monomial
  symbols when $\|c_0\| < 1$.
* `Papers.arxiv_2308_13197.hasEigenvector_monomial_genWeightedCompDiffOp`,
  `Papers.arxiv_2308_13197.hasEigenvector_monomial_genWeightedCompDiffOp_of_lt`,
  `Papers.arxiv_2308_13197.hasEigenvector_monomial_genWeightedCompDiffOp_of_le`,
  `Papers.arxiv_2308_13197.spectrum_genWeightedCompDiffOp_of_monomial_symbol_eq_insert`,
  `Papers.arxiv_2308_13197.spectrum_genWeightedCompDiffOp_of_monomial_symbol`,
  `Papers.arxiv_2308_13197.spectrum_genWeightedCompDiffOp_of_componentwise_isCSymmetric`:
  monomial eigenvectors and full spectrum characterizations for compact generalized operators
  $L_{n,\psi,\phi}$ with monomial symbols or componentwise $\mathcal{C}_{\mu,\eta}$-symmetry
  and $\phi(0) = 0$.
* `Papers.arxiv_2308_13197.spectrum_weightedCompDiffOp_of_apply_zero_eq_zero`,
  `Papers.arxiv_2308_13197.spectrum_weightedCompDiffOp_bergman_c1`: spectral characterization
  and monomial eigenvectors for compact $\mathcal{C}_{\mu,\eta}$-symmetric single-term operators
  with $\phi(0) = 0$ and its unweighted $\mathcal{C}_1$-symmetric specialization.
* `Papers.arxiv_2308_13197.eq_const_of_isCSymmetric_of_deriv_zero`,
  `Papers.arxiv_2308_13197.exists_vec_eqOn_of_isBoundedWeightedCompDiff`,
  `Papers.arxiv_2308_13197.spectrum_weightedCompDiffOp_of_deriv_zero`,
  `Papers.arxiv_2308_13197.spectrum_weightedCompDiffOp_bergman_c1_of_deriv_zero`: rank-one
  representation and unconditional spectrum characterization for $\mathcal{C}_{\mu,\eta}$-symmetric
  $D_{n,\psi,\phi}$ when $\phi'(0) = 0$.
* `Papers.arxiv_2308_13197.exists_nondegenerate_compact_spectrum_genWeightedCompDiffOp`,
  `Papers.arxiv_2308_13197.exists_nondegenerate_rankOne_spectrum_weightedCompDiffOp`: concrete
  non-degenerate witnesses for the multi-term compact spectrum theorem and the $\phi'(0) = 0$
  rank-one spectrum theorem.

## Source correspondence

* Section 4 (`main.tex`, lines 723--866):
  - First cited theorem (lines 733--739): `spectrum_weightedCompDiffOp_bergman_c1`.
  - Second cited theorem (lines 741--750): `eq_const_of_isCSymmetric_of_deriv_zero`,
    `spectrum_weightedCompDiffOp_of_deriv_zero`,
    `spectrum_weightedCompDiffOp_bergman_c1_of_deriv_zero`.
  - Theorem 4.1 (`\label{Th-4.1}`, lines 753--763, 772--866):
    `hasEigenvector_monomial_genWeightedCompDiffOp`,
    `hasEigenvector_monomial_genWeightedCompDiffOp_of_lt`,
    `hasEigenvector_monomial_genWeightedCompDiffOp_of_le`,
    `spectrum_genWeightedCompDiffOp_of_monomial_symbol_eq_insert`,
    `spectrum_genWeightedCompDiffOp_of_monomial_symbol`,
    `spectrum_genWeightedCompDiffOp_of_componentwise_isCSymmetric`.
  - Unnumbered Corollary (lines 765--771): `spectrum_weightedCompDiffOp_of_apply_zero_eq_zero`.

## Formalization Notes

In `arXiv:2308.13197v1`, Section 4 exhibits several related gaps and typographical misprints:
1. Theorem 4.1 (`\label{Th-4.1}`, lines 753--763) invokes the necessity direction of Theorem 2.1
   at $\phi(0) = 0$ without ruling out cross-term cancellation in the $n$-term sum, and writes
   $(m - k)$ in place of $(m - k)!$ on lines 760 and 770 (as well as $\sum_{k=1}^n$ instead of
   $\sum_{k=1}^m$ for $m < n$ on line 762). Here we establish the exact spectrum under monomial
   symbols and under componentwise $\mathcal{C}_{\mu,\eta}$-symmetry.
2. In the cited $\phi'(0) = 0$ theorem (lines 741--750), the hypothesis that $\phi$ is non-constant
   on $\mathbb{D}$ is incompatible with $\mathcal{C}_1$-symmetry and $\phi'(0) = 0$ (since any
   $\mathcal{C}_{\mu,\eta}$-symmetric $D_{n,\psi,\phi}$ with $\psi \not\equiv 0$ satisfies
   $\phi(z) = \phi(0) + \phi'(0) z / (1 - \eta \phi(0) z)$). Omitting `IsNonConstantOnDisk φ` yields
   the true rank-one spectral dichotomy without assuming compactness of $D_{n,\psi,\phi}$.
See `README.md#formalization-notes` for details.
-/

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open PaperLib
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal InnerProductSpace Real

namespace Papers.arxiv_2308_13197

public section
noncomputable section

/-! ### 1. Concrete Compactness Criteria on `WeightedBergmanHilbert α` -/

private lemma isCompactOperator_innerSL_smulRight {α : ℝ} [Fact (-1 < α)]
    (v w : WeightedBergmanHilbert α) :
    IsCompactOperator ((innerSL ℂ v).smulRight w) := by
  have hL : IsCompactOperator (innerSL ℂ v : WeightedBergmanHilbert α → ℂ) :=
    isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ v)
  exact hL.continuous_comp (continuous_id.smul continuous_const)

private lemma orthonormalBasis_repr_apply_of_diagonal {α : ℝ} [Fact (-1 < α)]
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α} {d : ℕ → ℂ}
    (hT : ∀ m : ℕ, T (orthonormalBasis α m) = d m • orthonormalBasis α m)
    (f : WeightedBergmanHilbert α) (j : ℕ) :
    (orthonormalBasis α).repr (T f) j = d j * (orthonormalBasis α).repr f j := by
  have hα : -1 < α := Fact.out
  let b := orthonormalBasis α
  let L₁ : WeightedBergmanHilbert α →L[ℂ] ℂ := (innerSL ℂ (b j)).comp T
  let L₂ : WeightedBergmanHilbert α →L[ℂ] ℂ := d j • innerSL ℂ (b j)
  have hEq : L₁ = L₂ := eq_of_eq_on_monomial fun m ↦ by
    let γ : ℝ := Real.sqrt (Real.Gamma ((m : ℝ) + α + 2) / ((m.factorial : ℝ) * Real.Gamma (2 + α)))
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (div_pos
      (Real.Gamma_pos_of_pos (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (Real.Gamma_pos_of_pos (by linarith))))
    have hγ_ne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_pos.ne'
    have hbm : b m = (γ : ℂ) • monomial α m := orthonormalBasis_apply α m
    have hEq_b : L₁ (b m) = L₂ (b m) := by
      simp only [L₁, L₂, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
        smul_eq_mul]
      dsimp only [b]
      rw [hT m, inner_smul_right, orthonormal_iff_ite.mp (orthonormalBasis α).orthonormal j m]
      split_ifs with hjm
      · subst hjm; ring
      · simp
    rw [hbm, map_smul, map_smul] at hEq_b
    exact smul_right_injective ℂ hγ_ne hEq_b
  have hpt := congrArg (fun L : WeightedBergmanHilbert α →L[ℂ] ℂ ↦ L f) hEq
  simpa [L₁, L₂, b, HilbertBasis.repr_apply_apply] using hpt

/-- Any bounded linear operator `T` on `WeightedBergmanHilbert α` that is diagonal in the canonical
orthonormal basis `orthonormalBasis α` with eigenvalues `d m` tending to `0` is compact. -/
theorem isCompactOperator_of_orthonormalBasis_tendsto_zero {α : ℝ} [Fact (-1 < α)]
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α} {d : ℕ → ℂ}
    (hT : ∀ m : ℕ, T (orthonormalBasis α m) = d m • orthonormalBasis α m)
    (hd : Tendsto d atTop (𝓝 0)) :
    IsCompactOperator T := by
  let b := orthonormalBasis α
  let F : ℕ → WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α := fun N ↦
    ∑ m ∈ Finset.range N, d m • (innerSL ℂ (b m)).smulRight (b m)
  have hF_compact : ∀ N : ℕ, IsCompactOperator (F N) := fun N ↦
    Submodule.sum_mem
      (compactOperator (RingHom.id ℂ) (WeightedBergmanHilbert α) (WeightedBergmanHilbert α))
      fun m _ ↦ Submodule.smul_mem _ (d m) (isCompactOperator_innerSL_smulRight (b m) (b m))
  have hF_repr : ∀ (N : ℕ) (f : WeightedBergmanHilbert α) (j : ℕ),
      b.repr (F N f) j = if j < N then d j * b.repr f j else 0 := by
    intro N f j
    rw [b.repr_apply_apply]
    dsimp only [F]
    rw [sum_apply, inner_sum]
    have hterm : ∀ m : ℕ, ⟪b j, (d m • (innerSL ℂ (b m)).smulRight (b m)) f⟫ =
        if j = m then d j * b.repr f j else 0 := fun m ↦ by
      rw [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
        inner_smul_right, orthonormal_iff_ite.mp b.orthonormal j m]
      split_ifs with hjm
      · subst hjm; rw [b.repr_apply_apply]; ring
      · simp
    simp_rw [hterm]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
  have hdiff_bound : ∀ (N : ℕ) {ε : ℝ}, 0 ≤ ε → (∀ m ≥ N, ‖d m‖ ≤ ε) →
      ∀ f : WeightedBergmanHilbert α, ‖(T - F N) f‖ ≤ ε * ‖f‖ := by
    intro N ε hε hbd f
    have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have hLHS := lp.hasSum_norm h2pos (b.repr ((T - F N) f))
    have hRHS := (lp.hasSum_norm h2pos (b.repr f)).mul_left (ε ^ 2)
    have hterm : ∀ j : ℕ, ‖b.repr ((T - F N) f) j‖ ^ (2 : ℝ≥0∞).toReal ≤
        ε ^ 2 * ‖b.repr f j‖ ^ (2 : ℝ≥0∞).toReal := fun j ↦ by
      have hrep : b.repr ((T - F N) f) j = if j < N then 0 else d j * b.repr f j := by
        rw [sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
          show b.repr (T f) j = d j * b.repr f j from
            orthonormalBasis_repr_apply_of_diagonal hT f j,
          hF_repr N f j]
        split_ifs <;> simp
      rw [hrep]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      split_ifs with hj
      · rw [norm_zero, zero_pow two_ne_zero]
        positivity
      · rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hbd j (Nat.le_of_not_lt hj)) 2) (sq_nonneg _)
    have hsq : ‖b.repr ((T - F N) f)‖ ^ (2 : ℝ≥0∞).toReal ≤
        ε ^ 2 * ‖b.repr f‖ ^ (2 : ℝ≥0∞).toReal := hasSum_le hterm hLHS hRHS
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr.norm_map] at hsq
    rw [← Real.sqrt_sq (norm_nonneg ((T - F N) f)),
      ← Real.sqrt_sq (mul_nonneg hε (norm_nonneg f))]
    exact Real.sqrt_le_sqrt (hsq.trans_eq (by ring))
  have hTend : Tendsto F atTop (𝓝 T) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hd (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hle : ∀ m ≥ N, ‖d m‖ ≤ ε / 2 := fun m hm ↦ by
      simpa [dist_zero_right] using (hN₀ m (hN.trans hm)).le
    have hop : ‖T - F N‖ ≤ ε / 2 :=
      ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le (hdiff_bound N (half_pos hε).le hle)
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    exact hop.trans_lt (half_lt_self hε)
  exact isCompactOperator_of_tendsto hTend (Eventually.of_forall hF_compact)

/-- Any bounded linear operator `T` on `WeightedBergmanHilbert α` that is diagonal on all analytic
monomials `monomial α m` with eigenvalues `d m` tending to `0` is compact. -/
theorem isCompactOperator_of_monomial_tendsto_zero {α : ℝ} [Fact (-1 < α)]
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α} {d : ℕ → ℂ}
    (hT : ∀ m : ℕ, T (monomial α m) = d m • monomial α m)
    (hd : Tendsto d atTop (𝓝 0)) :
    IsCompactOperator T :=
  isCompactOperator_of_orthonormalBasis_tendsto_zero
    (fun m ↦ by rw [orthonormalBasis_apply, map_smul, hT m, smul_comm]) hd

/-- Boundedness of the single-term monomial-symbol operator $D_{n, a z^n, c_0 z}$ on
`WeightedBergmanHilbert α` whenever `‖c₀‖ < 1`. -/
theorem isBoundedWeightedCompDiff_monomial_linear {α : ℝ} [Fact (-1 < α)] (n : ℕ) (a : ℂ)
    {c₀ : ℂ} (hc₀ : ‖c₀‖ < 1) :
    IsBoundedWeightedCompDiff α n (fun z ↦ a * z ^ n) (fun z ↦ c₀ * z) := by
  refine isBoundedWeightedCompDiff_of_mapsTo_closedBall n ?_ ?_ ?_ ?_
  · exact (differentiableOn_const a).mul (differentiableOn_pow n)
  · refine ⟨‖a‖, norm_nonneg a, fun z hz ↦ ?_⟩
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg a)
      (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)
  · exact differentiableOn_id.const_mul c₀
  · refine ⟨‖c₀‖, hc₀, norm_nonneg c₀, fun z hz ↦ ?_⟩
    rw [mem_closedBall_zero_iff, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg c₀) (mem_ball_zero_iff.mp hz).le

/-- Boundedness of the generalized monomial-symbol operator $L_{n, \psi, \phi}$ with
$\psi_k(z) = a_k z^k$ and $\phi(z) = c_0 z$ on `WeightedBergmanHilbert α` whenever `‖c₀‖ < 1`. -/
theorem isBoundedGenWeightedCompDiff_monomial_linear {α : ℝ} [Fact (-1 < α)] (n : ℕ)
    (c a : ℕ → ℂ) {c₀ : ℂ} (hc₀ : ‖c₀‖ < 1) :
    IsBoundedGenWeightedCompDiff α n c (fun k z ↦ a k * z ^ k) (fun z ↦ c₀ * z) :=
  isBoundedGenWeightedCompDiff_of_forall c fun k _ ↦
    isBoundedWeightedCompDiff_monomial_linear k (a k) hc₀

private lemma tendsto_descFactorial_mul_pow_zero (k : ℕ) {c₀ : ℂ} (hc₀ : ‖c₀‖ < 1) :
    Tendsto (fun m : ℕ ↦ (Nat.descFactorial m k : ℂ) * c₀ ^ (m - k)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat k]
  have hlim : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ k * ((j : ℝ) ^ k * ‖c₀‖ ^ j)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one k (norm_nonneg c₀) hc₀).const_mul
      ((2 : ℝ) ^ k)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop k] with j hj
  rw [Nat.add_sub_cancel, norm_mul, norm_pow, Complex.norm_natCast]
  have hdesc : (Nat.descFactorial (j + k) k : ℝ) ≤ ((j + k : ℕ) : ℝ) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow (j + k) k
  have hpow : ((j + k : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ k * (j : ℝ) ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    push_cast
    linarith [show (k : ℝ) ≤ (j : ℝ) by exact_mod_cast hj]
  exact (mul_le_mul_of_nonneg_right (hdesc.trans hpow) (pow_nonneg (norm_nonneg _) j)).trans_eq
    (by ring)

/-- Compactness of a bounded single-term weighted composition-differentiation operator
$D_{n,\psi,\phi}$ with $\psi(z) = a z^n$ and $\phi(z) = c_0 z$ on `Metric.ball (0 : ℂ) 1` when
`‖c₀‖ < 1`. -/
theorem isCompactOperator_weightedCompDiffOp_monomial_symbol {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {ψ φ : ℂ → ℂ} {a c₀ : ℂ} (hc₀ : ‖c₀‖ < 1) (hφ : IsAnalyticSelfMap φ)
    (hD : IsBoundedWeightedCompDiff α n ψ φ) (hψ_eq : ∀ z ∈ ball (0 : ℂ) 1, ψ z = a * z ^ n)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) :
    IsCompactOperator (weightedCompDiffOp hD) := by
  refine isCompactOperator_of_monomial_tendsto_zero
    (d := fun m ↦ a * (Nat.descFactorial m n : ℂ) * c₀ ^ (m - n))
    (weightedCompDiffOp_monomial_of_monomial_symbol hφ hD hψ_eq hφ_eq) ?_
  simpa [mul_assoc] using (tendsto_descFactorial_mul_pow_zero n hc₀).const_mul a

/-- Compactness of a bounded generalized weighted composition-differentiation operator
$L_{n,\psi,\phi}$ with $\psi_k(z) = a_k z^k$ (`1 ≤ k ≤ n`) and $\phi(z) = c_0 z$ on
`Metric.ball (0 : ℂ) 1` when `‖c₀‖ < 1`. -/
theorem isCompactOperator_genWeightedCompDiffOp_monomial_symbol {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {c a : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {c₀ : ℂ} (hc₀ : ‖c₀‖ < 1)
    (hφ : IsAnalyticSelfMap φ) (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hψ_eq : ∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1, ψ k z = a k * z ^ k)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) :
    IsCompactOperator (genWeightedCompDiffOp hL) := by
  refine isCompactOperator_of_monomial_tendsto_zero (d := diagModalEigenvalue n c a c₀)
    (genWeightedCompDiffOp_monomial_of_monomial_symbol hφ hL hψ_eq hφ_eq) ?_
  rw [show diagModalEigenvalue n c a c₀ = fun m : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
      c k * a k * (Nat.descFactorial m k : ℂ) * c₀ ^ (m - k) from
    funext (diagModalEigenvalue_eq_sum_Icc n c a c₀)]
  suffices hsum : ∀ s : Finset ℕ, Tendsto (fun m : ℕ ↦ ∑ k ∈ s,
      c k * a k * (Nat.descFactorial m k : ℂ) * c₀ ^ (m - k)) atTop (𝓝 0) from
    hsum (Finset.Icc 1 n)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    have hk : Tendsto (fun m : ℕ ↦
        c k * a k * (Nat.descFactorial m k : ℂ) * c₀ ^ (m - k)) atTop (𝓝 0) := by
      simpa [mul_assoc] using (tendsto_descFactorial_mul_pow_zero k hc₀).const_mul (c k * a k)
    simpa using hk.add ih

/-! ### 2. Spectral Theory of Generalized Operators (`Theorem 4.1`) -/

private lemma monomial_ne_zero {α : ℝ} [Fact (-1 < α)] (m : ℕ) : monomial α m ≠ 0 := by
  intro h
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by simp; norm_num
  have h0 := congrArg (fun f : WeightedBergmanHilbert α ↦ f (1 / 2)) h
  rw [monomial_apply_of_mem α m hhalf, WeightedBergmanHilbert.zero_apply] at h0
  exact pow_ne_zero m (by norm_num) h0

private lemma taylorCoeffCLM_diagonal_of_monomial {α : ℝ} [Fact (-1 < α)]
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α} {d : ℕ → ℂ}
    (hT : ∀ m : ℕ, T (monomial α m) = d m • monomial α m)
    (f : WeightedBergmanHilbert α) (m : ℕ) :
    taylorCoeffCLM α m (T f) = d m * taylorCoeffCLM α m f := by
  let L₁ : WeightedBergmanHilbert α →L[ℂ] ℂ := (taylorCoeffCLM α m).comp T
  let L₂ : WeightedBergmanHilbert α →L[ℂ] ℂ := d m • taylorCoeffCLM α m
  have hEq : L₁ = L₂ := eq_of_eq_on_monomial fun k ↦ by
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, hT k, map_smul,
      taylorCoeffCLM_monomial]
    split_ifs with hmk
    · subst hmk; ring
    · simp
  exact congrArg (fun L : WeightedBergmanHilbert α →L[ℂ] ℂ ↦ L f) hEq

private lemma hasEigenvector_monomial_of_monomial_action {α : ℝ} [Fact (-1 < α)]
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α} {d : ℕ → ℂ}
    (hT : ∀ m : ℕ, T (monomial α m) = d m • monomial α m) (m : ℕ) :
    Module.End.HasEigenvector (T : Module.End ℂ (WeightedBergmanHilbert α))
      (d m) (monomial α m) :=
  ⟨Module.End.mem_eigenspace_iff.mpr (hT m), monomial_ne_zero m⟩

private lemma exists_eq_of_hasEigenvalue_of_monomial {α : ℝ} [Fact (-1 < α)]
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α} {d : ℕ → ℂ}
    (hT : ∀ m : ℕ, T (monomial α m) = d m • monomial α m) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (T : Module.End ℂ (WeightedBergmanHilbert α)) μ) :
    ∃ m : ℕ, μ = d m := by
  obtain ⟨f, hf_mem, hf_ne⟩ := hμ.exists_hasEigenvector
  have hTf : T f = μ • f := Module.End.mem_eigenspace_iff.mp hf_mem
  have hex : ∃ m : ℕ, taylorCoeffCLM α m f ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf_ne (ext_of_taylorCoeffCLM_eq fun m ↦ by rw [hall m, map_zero])
  obtain ⟨m, hm⟩ := hex
  have hcoeff : μ * taylorCoeffCLM α m f = d m * taylorCoeffCLM α m f := by
    calc μ * taylorCoeffCLM α m f
        = taylorCoeffCLM α m (μ • f) := by rw [map_smul, smul_eq_mul]
      _ = taylorCoeffCLM α m (T f) := by rw [hTf]
      _ = d m * taylorCoeffCLM α m f := taylorCoeffCLM_diagonal_of_monomial hT f m
  exact ⟨m, mul_right_cancel₀ hm hcoeff⟩

private lemma spectrum_eq_insert_of_isCompactOperator_of_monomial {α : ℝ} [Fact (-1 < α)]
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α} {d : ℕ → ℂ}
    (hT : ∀ m : ℕ, T (monomial α m) = d m • monomial α m) (hd0 : d 0 = 0)
    (hK : IsCompactOperator T) :
    spectrum ℂ T = insert 0 (Set.range fun m : ℕ ↦ d (m + 1)) := by
  ext μ
  constructor
  · intro hμ
    by_cases h0 : μ = 0
    · simp [h0]
    · obtain ⟨m, rfl⟩ := exists_eq_of_hasEigenvalue_of_monomial hT
        ((hK.hasEigenvalue_iff_mem_spectrum h0).mpr hμ)
      rcases m with _ | m
      · simp [hd0]
      · exact Set.mem_insert_of_mem _ ⟨m, rfl⟩
  · intro hμ
    rw [ContinuousLinearMap.spectrum_eq]
    rcases Set.mem_insert_iff.mp hμ with rfl | ⟨m, rfl⟩
    · exact (Module.End.hasEigenvalue_of_hasEigenvector
        (hd0 ▸ hasEigenvector_monomial_of_monomial_action hT 0)).mem_spectrum
    · exact (Module.End.hasEigenvalue_of_hasEigenvector
        (hasEigenvector_monomial_of_monomial_action hT (m + 1))).mem_spectrum

private lemma descFactorial_cast_eq_div {m k : ℕ} (hkm : k ≤ m) :
    (Nat.descFactorial m k : ℂ) = (m.factorial : ℂ) / ((m - k).factorial : ℂ) := by
  have hfac : ((m - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  have hnat : ((m - k).factorial : ℂ) * (Nat.descFactorial m k : ℂ) = (m.factorial : ℂ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hkm
  exact (eq_div_iff_mul_eq hfac).mpr (by rw [mul_comm, hnat])

/-- Explicit factorial-sum expansion of `diagModalEigenvalue n c a c₀ m` for `m < n`. -/
theorem diagModalEigenvalue_eq_sum_factorial_of_lt {n m : ℕ} (hm : m < n) (c a : ℕ → ℂ)
    (c₀ : ℂ) :
    diagModalEigenvalue n c a c₀ m =
      ∑ k ∈ Finset.Icc 1 m,
        a k * c k * ((m.factorial : ℂ) / ((m - k).factorial : ℂ)) * c₀ ^ (m - k) := by
  rw [diagModalEigenvalue_def, min_eq_right hm.le]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [descFactorial_cast_eq_div (Finset.mem_Icc.mp hk).2]
  ring

/-- Explicit factorial-sum expansion of `diagModalEigenvalue n c a c₀ m` for `n ≤ m`. -/
theorem diagModalEigenvalue_eq_sum_factorial_of_le {n m : ℕ} (hm : n ≤ m) (c a : ℕ → ℂ)
    (c₀ : ℂ) :
    diagModalEigenvalue n c a c₀ m =
      ∑ k ∈ Finset.Icc 1 n,
        a k * c k * ((m.factorial : ℂ) / ((m - k).factorial : ℂ)) * c₀ ^ (m - k) := by
  rw [diagModalEigenvalue_def, min_eq_left hm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [descFactorial_cast_eq_div ((Finset.mem_Icc.mp hk).2.trans hm)]
  ring

/-- Every analytic monomial `monomial α m` is an eigenvector of $L_{n,\psi,\phi}$ with eigenvalue
`diagModalEigenvalue n c a c₀ m` when $\psi_k(z) = a_k z^k$ (`1 ≤ k ≤ n`) and
$\phi(z) = c_0 z$ on `Metric.ball (0 : ℂ) 1`. -/
theorem hasEigenvector_monomial_genWeightedCompDiffOp {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {c a : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {c₀ : ℂ} (hφ : IsAnalyticSelfMap φ)
    (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hψ_eq : ∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1, ψ k z = a k * z ^ k)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) (m : ℕ) :
    Module.End.HasEigenvector
      (genWeightedCompDiffOp hL : Module.End ℂ (WeightedBergmanHilbert α))
      (diagModalEigenvalue n c a c₀ m) (monomial α m) :=
  hasEigenvector_monomial_of_monomial_action
    (genWeightedCompDiffOp_monomial_of_monomial_symbol hφ hL hψ_eq hφ_eq) m

/-- For `m < n`, `monomial α m` is an eigenvector of $L_{n,\psi,\phi}$ with eigenvalue
$\sum_{k=1}^m a_k c_k \frac{m!}{(m-k)!} c_0^{m-k}$ under monomial symbols. -/
theorem hasEigenvector_monomial_genWeightedCompDiffOp_of_lt {α : ℝ} [Fact (-1 < α)] {n m : ℕ}
    (hm : m < n) {c a : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {c₀ : ℂ}
    (hφ : IsAnalyticSelfMap φ) (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hψ_eq : ∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1, ψ k z = a k * z ^ k)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) :
    Module.End.HasEigenvector
      (genWeightedCompDiffOp hL : Module.End ℂ (WeightedBergmanHilbert α))
      (∑ k ∈ Finset.Icc 1 m,
        a k * c k * ((m.factorial : ℂ) / ((m - k).factorial : ℂ)) * c₀ ^ (m - k))
      (monomial α m) := by
  rw [← diagModalEigenvalue_eq_sum_factorial_of_lt hm c a c₀]
  exact hasEigenvector_monomial_genWeightedCompDiffOp hφ hL hψ_eq hφ_eq m

/-- For `n ≤ m`, `monomial α m` is an eigenvector of $L_{n,\psi,\phi}$ with eigenvalue
$\sum_{k=1}^n a_k c_k \frac{m!}{(m-k)!} c_0^{m-k}$ under monomial symbols. -/
theorem hasEigenvector_monomial_genWeightedCompDiffOp_of_le {α : ℝ} [Fact (-1 < α)] {n m : ℕ}
    (hm : n ≤ m) {c a : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {c₀ : ℂ}
    (hφ : IsAnalyticSelfMap φ) (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hψ_eq : ∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1, ψ k z = a k * z ^ k)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) :
    Module.End.HasEigenvector
      (genWeightedCompDiffOp hL : Module.End ℂ (WeightedBergmanHilbert α))
      (∑ k ∈ Finset.Icc 1 n,
        a k * c k * ((m.factorial : ℂ) / ((m - k).factorial : ℂ)) * c₀ ^ (m - k))
      (monomial α m) := by
  rw [← diagModalEigenvalue_eq_sum_factorial_of_le hm c a c₀]
  exact hasEigenvector_monomial_genWeightedCompDiffOp hφ hL hψ_eq hφ_eq m

/-- Compact-operator spectrum of $L_{n,\psi,\phi}$ with monomial weights $\psi_k(z) = a_k z^k$ and
origin-fixing linear symbol $\phi(z) = c_0 z$, expressed as `insert 0 (Set.range ...)`. -/
theorem spectrum_genWeightedCompDiffOp_of_monomial_symbol_eq_insert {α : ℝ} [Fact (-1 < α)]
    {n : ℕ} {c a : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {c₀ : ℂ}
    (hφ : IsAnalyticSelfMap φ) (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hK : IsCompactOperator (genWeightedCompDiffOp hL))
    (hψ_eq : ∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1, ψ k z = a k * z ^ k)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) :
    spectrum ℂ (genWeightedCompDiffOp hL) =
      insert 0 (Set.range fun m : ℕ ↦ diagModalEigenvalue n c a c₀ (m + 1)) :=
  spectrum_eq_insert_of_isCompactOperator_of_monomial
    (genWeightedCompDiffOp_monomial_of_monomial_symbol hφ hL hψ_eq hφ_eq)
    (diagModalEigenvalue_zero n c a c₀) hK

-- Theorem 4.1 (`\label{Th-4.1}`, `main.tex`, lines 753--866)
/-- Spectral characterization for a compact generalized weighted composition-differentiation
operator $L_{n,\psi,\phi}$ (`1 ≤ n`) with $\psi_k(z) = a_k z^k$ (`1 ≤ k ≤ n`) and
$\phi(z) = c_0 z$: the spectrum is $\{0\}$ together with the modal eigenvalues for
$1 \le m \le n - 1$ and $m \ge n$. -/
theorem spectrum_genWeightedCompDiffOp_of_monomial_symbol {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    (hn : 1 ≤ n) {c a : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {c₀ : ℂ}
    (hφ : IsAnalyticSelfMap φ) (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hK : IsCompactOperator (genWeightedCompDiffOp hL))
    (hψ_eq : ∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1, ψ k z = a k * z ^ k)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) :
    spectrum ℂ (genWeightedCompDiffOp hL) =
      ({0} : Set ℂ) ∪
        {ν : ℂ | ∃ m ∈ Finset.Icc 1 (n - 1),
          ν = ∑ k ∈ Finset.Icc 1 m,
            a k * c k * ((m.factorial : ℂ) / ((m - k).factorial : ℂ)) * c₀ ^ (m - k)} ∪
        {ν : ℂ | ∃ m ≥ n,
          ν = ∑ k ∈ Finset.Icc 1 n,
            a k * c k * ((m.factorial : ℂ) / ((m - k).factorial : ℂ)) * c₀ ^ (m - k)} := by
  rw [spectrum_genWeightedCompDiffOp_of_monomial_symbol_eq_insert hφ hL hK hψ_eq hφ_eq]
  ext μ
  simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, Finset.mem_Icc]
  constructor
  · rintro (rfl | ⟨m, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · rcases lt_or_ge (m + 1) n with hlt | hge
      · exact Or.inl (Or.inr ⟨m + 1, ⟨Nat.succ_pos m, Nat.le_sub_one_of_lt hlt⟩,
          diagModalEigenvalue_eq_sum_factorial_of_lt hlt c a c₀⟩)
      · exact Or.inr ⟨m + 1, hge, diagModalEigenvalue_eq_sum_factorial_of_le hge c a c₀⟩
  · rintro ((rfl | ⟨m, ⟨hm1, hmn⟩, rfl⟩) | ⟨m, hmn, rfl⟩)
    · exact Or.inl rfl
    · have hm_lt : m < n := by omega
      refine Or.inr ⟨m - 1, ?_⟩
      rw [Nat.sub_add_cancel hm1]
      exact diagModalEigenvalue_eq_sum_factorial_of_lt hm_lt c a c₀
    · have hm1 : 1 ≤ m := hn.trans hmn
      refine Or.inr ⟨m - 1, ?_⟩
      rw [Nat.sub_add_cancel hm1]
      exact diagModalEigenvalue_eq_sum_factorial_of_le hmn c a c₀

/-- Spectral characterization for a compact, componentwise $\mathcal{C}_{\mu,\eta}$-symmetric
generalized operator $L_{n,\psi,\phi}$ (`1 ≤ n`, `c k ≠ 0`) with $\phi(0) = 0$ and nonzero
holomorphic weights $\psi_k$, expressed in terms of $a_k = \psi_k^{(k)}(0) / k!$ and
$c_0 = \phi'(0)$. -/
theorem spectrum_genWeightedCompDiffOp_of_componentwise_isCSymmetric {α : ℝ} [Fact (-1 < α)]
    {n : ℕ} (hn : 1 ≤ n) {c : ℕ → ℂ} (hc : ∀ k ∈ Finset.Icc 1 n, c k ≠ 0)
    {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1)
    (hφ : IsAnalyticSelfMap φ) (hφ0 : φ 0 = 0)
    (hψ : ∀ k ∈ Finset.Icc 1 n, DifferentiableOn ℂ (ψ k) (ball (0 : ℂ) 1))
    (hψ_ne : ∀ k ∈ Finset.Icc 1 n, ∃ z ∈ ball (0 : ℂ) 1, ψ k z ≠ 0)
    (hD : ∀ k ∈ Finset.Icc 1 n, IsBoundedWeightedCompDiff α k (ψ k) φ)
    (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hK : IsCompactOperator (genWeightedCompDiffOp hL))
    (hComp : ∀ (k : ℕ) (hk : k ∈ Finset.Icc 1 n),
      ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
        (c k • weightedCompDiffOp (hD k hk))) :
    let a : ℕ → ℂ := fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k (ψ k) 0
    let c₀ : ℂ := deriv φ 0
    spectrum ℂ (genWeightedCompDiffOp hL) =
      ({0} : Set ℂ) ∪
        {ν : ℂ | ∃ m ∈ Finset.Icc 1 (n - 1),
          ν = ∑ k ∈ Finset.Icc 1 m,
            a k * c k * ((m.factorial : ℂ) / ((m - k).factorial : ℂ)) * c₀ ^ (m - k)} ∪
        {ν : ℂ | ∃ m ≥ n,
          ν = ∑ k ∈ Finset.Icc 1 n,
            a k * c k * ((m.factorial : ℂ) / ((m - k).factorial : ℂ)) * c₀ ^ (m - k)} := by
  intro a c₀
  obtain ⟨a', c₀', b, hb, hψ_sym, hφ_sym⟩ :=
    (genWeightedCompDiffOp_isCSymmetric_componentwise_iff hn hc hμ hη hφ hψ hψ_ne hD).mp hComp
  have hb0 : b = 0 := by
    have h0 := hφ_sym 0 (mem_ball_self zero_lt_one)
    simpa [hφ0] using h0.symm
  subst hb0
  have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hc₀_eq : c₀' = c₀ :=
    (eq_taylor_params_of_symbol hη hb (((1 : ℕ) : ℝ) + α + 2)
      (fun z hz ↦ hψ_sym 1 h1_mem z hz) hφ_sym).2.2
  have ha_eq : ∀ k ∈ Finset.Icc 1 n, a' k = a k := fun k hk ↦
    (eq_taylor_params_of_symbol hη hb (((k : ℕ) : ℝ) + α + 2)
      (fun z hz ↦ hψ_sym k hk z hz) hφ_sym).1
  refine spectrum_genWeightedCompDiffOp_of_monomial_symbol hn hφ hL hK
    (fun k hk z hz ↦ by
      rw [← ha_eq k hk]
      simpa using hψ_sym k hk z hz)
    (fun z hz ↦ by
      rw [← hc₀_eq]
      simpa using hφ_sym z hz)

/-! ### 3. Single-Term Spectral Characterizations and the $\phi'(0) = 0$ Rank-One Case -/

/-- Canonical witness `Fact (-1 < (0 : ℝ))` for the unweighted Bergman space
$\mathcal{A}^2(\mathbb{D})$ (`WeightedBergmanHilbert 0`). -/
instance instFactNegOneLtZeroSpectral : Fact (-1 < (0 : ℝ)) := ⟨by norm_num⟩

-- Unnumbered Corollary (`main.tex`, lines 765--771)
/-- Spectral characterization and monomial eigenvectors for a compact,
$\mathcal{C}_{\mu,\eta}$-symmetric bounded weighted composition-differentiation operator
$D_{n,\psi,\phi}$ (`1 ≤ n`) with nonzero holomorphic weight $\psi$ and $\phi(0) = 0$. -/
theorem spectrum_weightedCompDiffOp_of_apply_zero_eq_zero {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    (hn : 1 ≤ n) {ψ φ : ℂ → ℂ} {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1)
    (hφ : IsAnalyticSelfMap φ) (hφ0 : φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0)
    (hD : IsBoundedWeightedCompDiff α n ψ φ) (hK : IsCompactOperator (weightedCompDiffOp hD))
    (hCS : ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
      (weightedCompDiffOp hD)) :
    let a_n : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n ψ 0
    let c₀ : ℂ := deriv φ 0
    spectrum ℂ (weightedCompDiffOp hD) =
      ({0} : Set ℂ) ∪ {ν : ℂ | ∃ m ≥ n,
        ν = a_n * ((m.factorial : ℂ) / ((m - n).factorial : ℂ)) * c₀ ^ (m - n)} ∧
      (∀ m ≥ n, Module.End.HasEigenvector
        (weightedCompDiffOp hD : Module.End ℂ (WeightedBergmanHilbert α))
        (a_n * ((m.factorial : ℂ) / ((m - n).factorial : ℂ)) * c₀ ^ (m - n))
        (monomial α m)) := by
  intro a_n c₀
  obtain ⟨_, _, hψ_sym, hφ_sym⟩ :=
    weightedCompDiffOp_eq_symbol_of_isCSymmetric hμ hη hφ hψ hψ_ne hD hCS
  have hψ_eq : ∀ z ∈ ball (0 : ℂ) 1, ψ z = a_n * z ^ n := fun z hz ↦ by
    simpa [a_n, hφ0] using hψ_sym z hz
  have hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z := fun z hz ↦ by
    simpa [c₀, hφ0] using hφ_sym z hz
  let d : ℕ → ℂ := fun m ↦ a_n * (Nat.descFactorial m n : ℂ) * c₀ ^ (m - n)
  have hT_mon : ∀ m : ℕ, weightedCompDiffOp hD (monomial α m) = d m • monomial α m :=
    weightedCompDiffOp_monomial_of_monomial_symbol hφ hD hψ_eq hφ_eq
  have hd0 : d 0 = 0 := by
    have hn0 : 0 < n := hn
    simp [d, Nat.descFactorial_eq_zero_iff_lt.mpr hn0]
  have hspec := spectrum_eq_insert_of_isCompactOperator_of_monomial hT_mon hd0 hK
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [hspec]
    ext μ
    simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨m, rfl⟩)
      · exact Or.inl rfl
      · rcases lt_or_ge (m + 1) n with hlt | hge
        · left
          simp [d, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
        · right
          exact ⟨m + 1, hge, by simp [d, descFactorial_cast_eq_div hge]⟩
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact Or.inl rfl
      · have hm1 : 1 ≤ m := hn.trans hm
        refine Or.inr ⟨m - 1, ?_⟩
        rw [Nat.sub_add_cancel hm1]
        simp [d, descFactorial_cast_eq_div hm]
  · have hd_eq : d m = a_n * ((m.factorial : ℂ) / ((m - n).factorial : ℂ)) * c₀ ^ (m - n) := by
      simp [d, descFactorial_cast_eq_div hm]
    rw [← hd_eq]
    exact hasEigenvector_monomial_of_monomial_action hT_mon m

/-- Specialization to the unweighted Bergman space $\mathcal{A}^2(\mathbb{D})$ (`α = 0`) and
canonical conjugation $\mathcal{C}_1 = \mathcal{C}_{1,1}$ for compact
$\mathcal{C}_1$-symmetric $D_{n,\psi,\phi}$ with $\phi(0) = 0$. -/
theorem spectrum_weightedCompDiffOp_bergman_c1 {n : ℕ} (hn : 1 ≤ n)
    {ψ φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) (hφ0 : φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0)
    (hD : IsBoundedWeightedCompDiff 0 n ψ φ) (hK : IsCompactOperator (weightedCompDiffOp hD))
    (hCS : ContinuousLinearMap.IsCSymmetric (weightedBergmanConj 0 1 1 norm_one norm_one)
      (weightedCompDiffOp hD)) :
    spectrum ℂ (weightedCompDiffOp hD) =
      ({0} : Set ℂ) ∪ {ν : ℂ | ∃ m ≥ n,
        ν = iteratedDeriv n ψ 0 * (Nat.descFactorial m n : ℂ) * deriv φ 0 ^ (m - n) /
          (n.factorial : ℂ)} ∧
      (∀ m ≥ n, Module.End.HasEigenvector
        (weightedCompDiffOp hD : Module.End ℂ (WeightedBergmanHilbert 0))
        (iteratedDeriv n ψ 0 * (Nat.descFactorial m n : ℂ) * deriv φ 0 ^ (m - n) /
          (n.factorial : ℂ))
        (monomial 0 m)) := by
  have hmain :=
    spectrum_weightedCompDiffOp_of_apply_zero_eq_zero hn norm_one norm_one hφ hφ0 hψ hψ_ne hD hK hCS
  have heig_eq : ∀ {m : ℕ} (_ : n ≤ m),
      ((n.factorial : ℂ)⁻¹ * iteratedDeriv n ψ 0) *
          ((m.factorial : ℂ) / ((m - n).factorial : ℂ)) * deriv φ 0 ^ (m - n) =
        iteratedDeriv n ψ 0 * (Nat.descFactorial m n : ℂ) * deriv φ 0 ^ (m - n) /
          (n.factorial : ℂ) := fun hm ↦ by
    rw [← descFactorial_cast_eq_div hm]
    ring
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [hmain.1]
    congr 1
    ext ν
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨m, hm, rfl⟩ <;> exact ⟨m, hm, by rw [heig_eq hm]⟩
  · rw [← heig_eq hm]
    exact hmain.2 m hm

/-- Any $\mathcal{C}_{\mu,\eta}$-symmetric bounded operator $D_{n,\psi,\phi}$ with nonzero
holomorphic weight `ψ` and `deriv φ 0 = 0` has constant symbol `φ z = φ 0` on
`Metric.ball (0 : ℂ) 1`. -/
theorem eq_const_of_isCSymmetric_of_deriv_zero {α : ℝ} [Fact (-1 < α)] {n : ℕ} {ψ φ : ℂ → ℂ}
    {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) (hφ : IsAnalyticSelfMap φ)
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0)
    (hD : IsBoundedWeightedCompDiff α n ψ φ)
    (hCS : ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
      (weightedCompDiffOp hD))
    (hφ' : deriv φ 0 = 0) :
    ∀ z ∈ ball (0 : ℂ) 1, φ z = φ 0 := by
  obtain ⟨_, _, _, hφ_sym⟩ :=
    weightedCompDiffOp_eq_symbol_of_isCSymmetric hμ hη hφ hψ hψ_ne hD hCS
  intro z hz
  simpa [hφ'] using hφ_sym z hz

/-- Any nonzero holomorphic function `ψ` inducing a bounded operator $D_{n,\psi,\phi}$ with
analytic self-map `φ` realizes a nonzero element `Ψ` of `WeightedBergmanHilbert α` agreeing with
`ψ` on `Metric.ball (0 : ℂ) 1` (via the image of $(n!)^{-1} z^n$). -/
theorem exists_vec_eqOn_of_isBoundedWeightedCompDiff {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {ψ φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0)
    (hD : IsBoundedWeightedCompDiff α n ψ φ) :
    ∃ Ψ : WeightedBergmanHilbert α, Ψ ≠ 0 ∧ ∀ z ∈ ball (0 : ℂ) 1, Ψ z = ψ z := by
  let Ψ : WeightedBergmanHilbert α :=
    weightedCompDiffOp hD (((n.factorial : ℂ)⁻¹) • monomial α n)
  have hΨ_eq : ∀ z ∈ ball (0 : ℂ) 1, Ψ z = ψ z := fun z hz ↦ by
    have heq : Set.EqOn ((((n.factorial : ℂ)⁻¹) • monomial α n : WeightedBergmanHilbert α) :
        ℂ → ℂ) (fun w : ℂ ↦ (n.factorial : ℂ)⁻¹ * w ^ n) (ball (0 : ℂ) 1) :=
      fun w hw ↦ by rw [WeightedBergmanHilbert.smul_apply, monomial_apply_of_mem α n hw]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [weightedCompDiffOp_apply_of_mem hD _ hz, weightedCompDiffFun_apply,
      heq.iteratedDeriv_of_isOpen isOpen_ball n (hφ.mapsTo hz), iteratedDeriv_const_mul_field,
      iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
      inv_mul_cancel₀ hfac, mul_one]
  have hΨ_ne : Ψ ≠ 0 := by
    obtain ⟨z₀, hz₀, hψz₀⟩ := hψ_ne
    intro h0
    have hpt := congrArg (fun f : WeightedBergmanHilbert α ↦ f z₀) h0
    rw [hΨ_eq z₀ hz₀, WeightedBergmanHilbert.zero_apply] at hpt
    exact hψz₀ hpt
  exact ⟨Ψ, hΨ_ne, hΨ_eq⟩

private lemma spectrum_rankOne_of_ker_nontrivial {α : ℝ} [Fact (-1 < α)]
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α}
    (ℓ : WeightedBergmanHilbert α →L[ℂ] ℂ) (Ψ : WeightedBergmanHilbert α) (hΨ : Ψ ≠ 0)
    (hT : T = ℓ.smulRight Ψ) (hker0 : ∃ v : WeightedBergmanHilbert α, v ≠ 0 ∧ ℓ v = 0) :
    spectrum ℂ T = if ℓ Ψ ≠ 0 then ({0} : Set ℂ) ∪ {ℓ Ψ} else {0} := by
  have hTT : T * T = (ℓ Ψ) • T := by
    ext f
    simp [hT, ContinuousLinearMap.smulRight_apply, map_smul, smul_smul, mul_comm]
  ext μ
  split_ifs with hγ
  · simp only [Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro hμ
      by_contra hne
      push Not at hne
      rcases hne with ⟨hμ0, hμγ⟩
      have hsub_ne : μ - ℓ Ψ ≠ 0 := sub_ne_zero.mpr hμγ
      let S : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α :=
        μ⁻¹ • (1 + (μ - ℓ Ψ)⁻¹ • T)
      have hL :
          (μ • (1 : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α) - T) * S = 1 := by
        calc (μ • 1 - T) * (μ⁻¹ • (1 + (μ - ℓ Ψ)⁻¹ • T))
            = μ⁻¹ • ((μ • 1 - T) * 1 + (μ - ℓ Ψ)⁻¹ • ((μ • 1 - T) * T)) := by
              rw [mul_smul_comm, mul_add, mul_smul_comm]
          _ = μ⁻¹ • (μ • 1 - T + (μ - ℓ Ψ)⁻¹ • (μ • T - (ℓ Ψ) • T)) := by
              rw [mul_one, sub_mul, smul_mul_assoc, one_mul, hTT]
          _ = μ⁻¹ • (μ • 1 + (-1 + (μ - ℓ Ψ)⁻¹ * (μ - ℓ Ψ)) • T) := by
              rw [← sub_smul, smul_smul, sub_eq_add_neg, add_assoc]
              congr 1
              rw [← neg_one_smul ℂ T, ← add_smul]
          _ = 1 := by
              rw [inv_mul_cancel₀ hsub_ne, neg_add_cancel, zero_smul, add_zero, smul_smul,
                inv_mul_cancel₀ hμ0, one_smul]
      have hR :
          S * (μ • (1 : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α) - T) = 1 := by
        calc (μ⁻¹ • (1 + (μ - ℓ Ψ)⁻¹ • T)) * (μ • 1 - T)
            = μ⁻¹ • (1 * (μ • 1 - T) + (μ - ℓ Ψ)⁻¹ • (T * (μ • 1 - T))) := by
              rw [smul_mul_assoc, add_mul, smul_mul_assoc]
          _ = μ⁻¹ • (μ • 1 - T + (μ - ℓ Ψ)⁻¹ • (μ • T - (ℓ Ψ) • T)) := by
              rw [one_mul, mul_sub, mul_smul_comm, mul_one, hTT]
          _ = μ⁻¹ • (μ • 1 + (-1 + (μ - ℓ Ψ)⁻¹ * (μ - ℓ Ψ)) • T) := by
              rw [← sub_smul, smul_smul, sub_eq_add_neg, add_assoc]
              congr 1
              rw [← neg_one_smul ℂ T, ← add_smul]
          _ = 1 := by
              rw [inv_mul_cancel₀ hsub_ne, neg_add_cancel, zero_smul, add_zero, smul_smul,
                inv_mul_cancel₀ hμ0, one_smul]
      have hu : IsUnit
          (algebraMap ℂ (WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α) μ - T) := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact ⟨⟨μ • 1 - T, S, hL, hR⟩, rfl⟩
      exact (spectrum.mem_iff.mp hμ) hu
    · rintro (rfl | rfl)
      · rw [ContinuousLinearMap.spectrum_eq]
        obtain ⟨v, hv_ne, hv_ker⟩ := hker0
        exact (Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr (by simp [hT, hv_ker]), hv_ne⟩).mem_spectrum
      · rw [ContinuousLinearMap.spectrum_eq]
        exact (Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr (by simp [hT]), hΨ⟩).mem_spectrum
  · rw [not_not] at hγ
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hμ
      by_contra hμ0
      have hTT0 : T * T = 0 := by rw [hTT, hγ, zero_smul]
      let S : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α := μ⁻¹ • (1 + μ⁻¹ • T)
      have hL :
          (μ • (1 : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α) - T) * S = 1 := by
        calc (μ • 1 - T) * (μ⁻¹ • (1 + μ⁻¹ • T))
            = μ⁻¹ • ((μ • 1 - T) * 1 + μ⁻¹ • ((μ • 1 - T) * T)) := by
              rw [mul_smul_comm, mul_add, mul_smul_comm]
          _ = μ⁻¹ • (μ • 1 - T + μ⁻¹ • (μ • T)) := by
              rw [mul_one, sub_mul, smul_mul_assoc, one_mul, hTT0, sub_zero]
          _ = μ⁻¹ • (μ • 1) := by
              rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul, sub_add_cancel]
          _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
      have hR :
          S * (μ • (1 : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α) - T) = 1 := by
        calc (μ⁻¹ • (1 + μ⁻¹ • T)) * (μ • 1 - T)
            = μ⁻¹ • (1 * (μ • 1 - T) + μ⁻¹ • (T * (μ • 1 - T))) := by
              rw [smul_mul_assoc, add_mul, smul_mul_assoc]
          _ = μ⁻¹ • (μ • 1 - T + μ⁻¹ • (μ • T)) := by
              rw [one_mul, mul_sub, mul_smul_comm, mul_one, hTT0, sub_zero]
          _ = μ⁻¹ • (μ • 1) := by
              rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul, sub_add_cancel]
          _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
      have hu : IsUnit
          (algebraMap ℂ (WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α) μ - T) := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact ⟨⟨μ • 1 - T, S, hL, hR⟩, rfl⟩
      exact (spectrum.mem_iff.mp hμ) hu
    · rintro rfl
      rw [ContinuousLinearMap.spectrum_eq]
      obtain ⟨v, hv_ne, hv_ker⟩ := hker0
      exact (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by simp [hT, hv_ker]), hv_ne⟩).mem_spectrum

/-- Repaired rank-one spectral characterization for any bounded $\mathcal{C}_{\mu,\eta}$-symmetric
operator $D_{n,\psi,\phi}$ (`1 ≤ n`, any `-1 < α`) with nonzero holomorphic weight $\psi$ and
$\phi'(0) = 0$ (without compactness hypotheses). -/
theorem spectrum_weightedCompDiffOp_of_deriv_zero {α : ℝ} [Fact (-1 < α)] {n : ℕ} (hn : 1 ≤ n)
    {ψ φ : ℂ → ℂ} {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) (hφ : IsAnalyticSelfMap φ)
    (hφ' : deriv φ 0 = 0) (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) (hD : IsBoundedWeightedCompDiff α n ψ φ)
    (hCS : ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
      (weightedCompDiffOp hD)) :
    spectrum ℂ (weightedCompDiffOp hD) =
        (if iteratedDeriv n ψ (φ 0) ≠ 0 then ({0} : Set ℂ) ∪ {iteratedDeriv n ψ (φ 0)} else {0}) ∧
      ∃ Ψ : WeightedBergmanHilbert α, Ψ ≠ 0 ∧ (∀ z ∈ ball (0 : ℂ) 1, Ψ z = ψ z) ∧
        (∀ f : WeightedBergmanHilbert α,
          weightedCompDiffOp hD f = iteratedDeriv n f (φ 0) • Ψ) ∧
        (iteratedDeriv n ψ (φ 0) ≠ 0 →
          Module.End.HasEigenvector
            (weightedCompDiffOp hD : Module.End ℂ (WeightedBergmanHilbert α))
            (iteratedDeriv n ψ (φ 0)) Ψ) := by
  have hφ_const := eq_const_of_isCSymmetric_of_deriv_zero hμ hη hφ hψ hψ_ne hD hCS hφ'
  obtain ⟨Ψ, hΨ_ne, hΨ_eq⟩ := exists_vec_eqOn_of_isBoundedWeightedCompDiff hφ hψ_ne hD
  have hact : ∀ f : WeightedBergmanHilbert α,
      weightedCompDiffOp hD f = iteratedDeriv n f (φ 0) • Ψ := fun f ↦
    WeightedBergmanHilbert.ext fun z hz ↦ by
      rw [weightedCompDiffOp_apply_of_mem hD f hz, weightedCompDiffFun_apply, hφ_const z hz,
        WeightedBergmanHilbert.smul_apply, hΨ_eq z hz, mul_comm]
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hφ0_mem : φ 0 ∈ ball (0 : ℂ) 1 := hφ.mapsTo h0_mem
  let ℓ : WeightedBergmanHilbert α →L[ℂ] ℂ :=
    innerSL ℂ (derivReproducingKernel α n (φ 0) hφ0_mem)
  have hℓ_apply : ∀ f : WeightedBergmanHilbert α, ℓ f = iteratedDeriv n f (φ 0) := fun f ↦ by
    simp [ℓ, inner_derivReproducingKernel]
  have hℓ_Ψ : ℓ Ψ = iteratedDeriv n ψ (φ 0) := by
    have heq : Set.EqOn (Ψ : ℂ → ℂ) ψ (ball (0 : ℂ) 1) := fun z hz ↦ hΨ_eq z hz
    rw [hℓ_apply Ψ, heq.iteratedDeriv_of_isOpen isOpen_ball n hφ0_mem]
  have hOp_eq : weightedCompDiffOp hD = ℓ.smulRight Ψ := by
    ext f
    rw [ContinuousLinearMap.smulRight_apply, hact f, hℓ_apply f]
  have hker0 : ∃ v : WeightedBergmanHilbert α, v ≠ 0 ∧ ℓ v = 0 := by
    refine ⟨monomial α 0, monomial_ne_zero 0, ?_⟩
    have heq0 : Set.EqOn (monomial α 0 : ℂ → ℂ) (· ^ 0) (ball (0 : ℂ) 1) :=
      fun w hw ↦ monomial_apply_of_mem α 0 hw
    rw [hℓ_apply, heq0.iteratedDeriv_of_isOpen isOpen_ball n hφ0_mem, iteratedDeriv_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.zero_lt_of_ne_zero (by omega)), Nat.cast_zero,
      zero_mul]
  have hspec := spectrum_rankOne_of_ker_nontrivial ℓ Ψ hΨ_ne hOp_eq hker0
  rw [hℓ_Ψ] at hspec
  refine ⟨hspec, Ψ, hΨ_ne, hΨ_eq, hact, fun hne ↦ ?_⟩
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hΨ_ne⟩
  rw [hOp_eq]
  change (ℓ.smulRight Ψ) Ψ = iteratedDeriv n ψ (φ 0) • Ψ
  rw [ContinuousLinearMap.smulRight_apply, hℓ_Ψ]

/-- Specialization of `spectrum_weightedCompDiffOp_of_deriv_zero` to the unweighted Bergman space
$\mathcal{A}^2(\mathbb{D})$ (`α = 0`) and conjugation $\mathcal{C}_1 = \mathcal{C}_{1,1}$. -/
theorem spectrum_weightedCompDiffOp_bergman_c1_of_deriv_zero {n : ℕ}
    (hn : 1 ≤ n) {ψ φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) (hφ' : deriv φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0)
    (hD : IsBoundedWeightedCompDiff 0 n ψ φ)
    (hCS : ContinuousLinearMap.IsCSymmetric (weightedBergmanConj 0 1 1 norm_one norm_one)
      (weightedCompDiffOp hD)) :
    spectrum ℂ (weightedCompDiffOp hD) =
        (if iteratedDeriv n ψ (φ 0) ≠ 0 then ({0} : Set ℂ) ∪ {iteratedDeriv n ψ (φ 0)} else {0}) ∧
      ∃ Ψ : WeightedBergmanHilbert 0, Ψ ≠ 0 ∧ (∀ z ∈ ball (0 : ℂ) 1, Ψ z = ψ z) ∧
        (iteratedDeriv n ψ (φ 0) ≠ 0 →
          Module.End.HasEigenvector
            (weightedCompDiffOp hD : Module.End ℂ (WeightedBergmanHilbert 0))
            (iteratedDeriv n ψ (φ 0)) Ψ) := by
  obtain ⟨hspec, Ψ, hΨ_ne, hΨ_eq, _, heig⟩ :=
    spectrum_weightedCompDiffOp_of_deriv_zero hn norm_one norm_one hφ hφ' hψ hψ_ne hD hCS
  exact ⟨hspec, Ψ, hΨ_ne, hΨ_eq, heig⟩

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Concrete non-degenerate compact two-term witness (`n = 2`, `c₀ = 1/2`, `a = 1`, `c = 1`) for
`spectrum_genWeightedCompDiffOp_of_monomial_symbol` on `WeightedBergmanHilbert α` for every
`-1 < α`. -/
theorem exists_nondegenerate_compact_spectrum_genWeightedCompDiffOp (α : ℝ) [Fact (-1 < α)] :
    ∃ (c a : ℕ → ℂ) (ψ : ℕ → ℂ → ℂ) (φ : ℂ → ℂ) (c₀ : ℂ)
      (hL : IsBoundedGenWeightedCompDiff α 2 c ψ φ),
      IsAnalyticSelfMap φ ∧ IsNonConstantOnDisk φ ∧
        (∀ k ∈ Finset.Icc 1 2, ∃ z ∈ ball (0 : ℂ) 1, ψ k z ≠ 0) ∧
        (∀ k ∈ Finset.Icc 1 2, ∀ z ∈ ball (0 : ℂ) 1, ψ k z = a k * z ^ k) ∧
        (∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) ∧
        IsCompactOperator (genWeightedCompDiffOp hL) ∧
        IsStarNormal (genWeightedCompDiffOp hL) ∧
        genWeightedCompDiffOp hL ≠ 0 ∧
        (0 : ℂ) ∈ spectrum ℂ (genWeightedCompDiffOp hL) ∧
        (1 : ℂ) ∈ spectrum ℂ (genWeightedCompDiffOp hL) ∧
        (3 : ℂ) ∈ spectrum ℂ (genWeightedCompDiffOp hL) ∧
        spectrum ℂ (genWeightedCompDiffOp hL) =
          ({0} : Set ℂ) ∪
            {ν : ℂ | ∃ m ∈ Finset.Icc 1 1,
              ν = ∑ k ∈ Finset.Icc 1 m,
                a k * c k * ((m.factorial : ℂ) / ((m - k).factorial : ℂ)) * c₀ ^ (m - k)} ∪
            {ν : ℂ | ∃ m ≥ 2,
              ν = ∑ k ∈ Finset.Icc 1 2,
                a k * c k * ((m.factorial : ℂ) / ((m - k).factorial : ℂ)) * c₀ ^ (m - k)} := by
  let c : ℕ → ℂ := fun _ ↦ 1
  let a : ℕ → ℂ := fun _ ↦ 1
  let c₀ : ℂ := 1 / 2
  let ψ : ℕ → ℂ → ℂ := fun k z ↦ a k * z ^ k
  let φ : ℂ → ℂ := fun z ↦ c₀ * z
  have hc₀_norm : ‖c₀‖ < 1 := by norm_num [c₀]
  have hL : IsBoundedGenWeightedCompDiff α 2 c ψ φ :=
    isBoundedGenWeightedCompDiff_monomial_linear 2 c a hc₀_norm
  have hφ_self : IsAnalyticSelfMap φ := by
    refine isAnalyticSelfMap_iff.mpr ⟨differentiableOn_id.const_mul c₀, fun z hz ↦ ?_⟩
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg c₀) (mem_ball_zero_iff.mp hz).le).trans_lt hc₀_norm
  have hφ_nc : IsNonConstantOnDisk φ := by
    rw [isNonConstantOnDisk_iff]
    rintro ⟨b, hb⟩
    have h0 := hb 0 (mem_ball_self zero_lt_one)
    have hhalf := hb (1 / 2) (by simp; norm_num)
    have heq := h0.trans hhalf.symm
    norm_num [φ, c₀] at heq
  have hψ_ne : ∀ k ∈ Finset.Icc 1 2, ∃ z ∈ ball (0 : ℂ) 1, ψ k z ≠ 0 := fun k _ ↦
    ⟨1 / 2, by simp; norm_num, by simp [ψ, a]⟩
  have hK : IsCompactOperator (genWeightedCompDiffOp hL) :=
    isCompactOperator_genWeightedCompDiffOp_monomial_symbol hc₀_norm hφ_self hL
      (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hNorm : IsStarNormal (genWeightedCompDiffOp hL) :=
    genWeightedCompDiffOp_isStarNormal_of_monomial_symbol hφ_self hL
      (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hspec :=
    spectrum_genWeightedCompDiffOp_of_monomial_symbol (n := 2) (by decide) hφ_self hL hK
      (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have h0_mem : (0 : ℂ) ∈ spectrum ℂ (genWeightedCompDiffOp hL) := by
    rw [hspec]; simp
  have h1_eq : (1 : ℂ) = diagModalEigenvalue 2 c a c₀ 1 := by
    have hIcc : Finset.Icc 1 (min 2 1) = ({1} : Finset ℕ) := by decide
    rw [diagModalEigenvalue_def, hIcc]
    simp [c, a]
  have h3_eq : (3 : ℂ) = diagModalEigenvalue 2 c a c₀ 2 := by
    have hIcc : Finset.Icc 1 (min 2 2) = ({1, 2} : Finset ℕ) := by decide
    rw [diagModalEigenvalue_def, hIcc, Finset.sum_pair (by decide)]
    norm_num [c, a, c₀]
  have h1_mem : (1 : ℂ) ∈ spectrum ℂ (genWeightedCompDiffOp hL) := by
    rw [ContinuousLinearMap.spectrum_eq, h1_eq]
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      (hasEigenvector_monomial_genWeightedCompDiffOp hφ_self hL
        (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) 1)).mem_spectrum
  have h3_mem : (3 : ℂ) ∈ spectrum ℂ (genWeightedCompDiffOp hL) := by
    rw [ContinuousLinearMap.spectrum_eq, h3_eq]
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      (hasEigenvector_monomial_genWeightedCompDiffOp hφ_self hL
        (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) 2)).mem_spectrum
  have hne : genWeightedCompDiffOp hL ≠ 0 := by
    intro h0
    have h1 := congrArg (fun T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α ↦
      T (monomial α 1)) h0
    rw [genWeightedCompDiffOp_monomial_of_monomial_symbol hφ_self hL
      (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) 1, ← h1_eq, one_smul, zero_apply] at h1
    exact monomial_ne_zero 1 h1
  exact ⟨c, a, ψ, φ, c₀, hL, hφ_self, hφ_nc, hψ_ne, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl,
    hK, hNorm, hne, h0_mem, h1_mem, h3_mem, hspec⟩

/-- Concrete non-degenerate rank-one witness (`n = 1`, `b = (α + 4)⁻¹ ≠ 0`, `c₀ = 0`,
$\psi(z) = z / (1 - \eta b z)^{\alpha + 3}$, $\phi(z) = b$) inhabiting
`spectrum_weightedCompDiffOp_of_deriv_zero` with strictly two-point spectrum
`{0, deriv ψ b}` for every `-1 < α` and unimodular `‖μ‖ = 1`, `‖η‖ = 1`. -/
theorem exists_nondegenerate_rankOne_spectrum_weightedCompDiffOp (α : ℝ) [Fact (-1 < α)]
    {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) :
    ∃ (ψ φ : ℂ → ℂ) (b : ℂ) (hD : IsBoundedWeightedCompDiff α 1 ψ φ),
      b ∈ ball (0 : ℂ) 1 ∧ b ≠ 0 ∧ IsAnalyticSelfMap φ ∧ φ 0 = b ∧ deriv φ 0 = 0 ∧
        DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧ (∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) ∧
        ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
          (weightedCompDiffOp hD) ∧
        iteratedDeriv 1 ψ (φ 0) ≠ 0 ∧
        spectrum ℂ (weightedCompDiffOp hD) = ({0} : Set ℂ) ∪ {iteratedDeriv 1 ψ (φ 0)} := by
  have hα : -1 < α := Fact.out
  have hα4 : 3 < α + 4 := by linarith
  have hα4_pos : 0 < α + 4 := by linarith
  let b : ℂ := (((α + 4)⁻¹ : ℝ) : ℂ)
  let φ : ℂ → ℂ := fun _ ↦ b
  let ψ : ℂ → ℂ := fun z ↦ z / (1 - η * b * z) ^ ((α + 3 : ℝ) : ℂ)
  have hb_norm : ‖b‖ = (α + 4)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα4_pos.le)]
  have hb_lt_third : ‖b‖ < 1 / 3 := by
    rw [hb_norm]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  have hb_ball : b ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    linarith
  have hb_ne : b ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hα4_pos.ne')
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := differentiableOn_const b
  have hφ_maps : Set.MapsTo φ (ball (0 : ℂ) 1) (closedBall (0 : ℂ) ‖b‖) := fun _ _ ↦ by
    simp [φ]
  have hφ_self : IsAnalyticSelfMap φ :=
    isAnalyticSelfMap_iff.mpr ⟨hφ_diff, hφ_maps.mono_right (closedBall_subset_ball (by linarith))⟩
  have hφ_deriv : deriv φ 0 = 0 := deriv_const 0 b
  have hnbz_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖η * b * z‖ < 1 / 3 := fun z hz ↦ by
    rw [norm_mul, norm_mul, hη, one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg b) (mem_ball_zero_iff.mp hz).le).trans_lt hb_lt_third
  have hden_ge : ∀ z ∈ ball (0 : ℂ) 1, (2 / 3 : ℝ) ≤ ‖1 - η * b * z‖ := fun z hz ↦ by
    have htri := norm_sub_norm_le (1 : ℂ) (η * b * z)
    rw [norm_one] at htri
    linarith [hnbz_lt z hz]
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - η * b * z ≠ 0 := fun z hz ↦
    one_sub_ne_zero_of_norm_lt_one ((hnbz_lt z hz).trans (by norm_num))
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := by
    have hsub : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - η * b * z) (ball (0 : ℂ) 1) :=
      (differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (η * b))
    have hpow := hsub.cpow_const (c := ((-(α + 3) : ℝ) : ℂ)) fun z hz ↦
      one_sub_mem_slitPlane_of_norm_lt_one ((hnbz_lt z hz).trans (by norm_num))
    refine (differentiableOn_id.mul hpow).congr fun z _ ↦ ?_
    dsimp only [ψ, Pi.mul_apply]
    rw [id_eq, div_eq_mul_inv, Complex.ofReal_neg, Complex.cpow_neg]
  have hψ_bdd : ∃ M ≥ 0, ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ M := by
    have hs_nonneg : 0 ≤ α + 3 := by linarith
    refine ⟨((2 / 3 : ℝ) ^ (α + 3))⁻¹, by positivity, fun z hz ↦ ?_⟩
    have hge := hden_ge z hz
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    dsimp only [ψ]
    rw [norm_div, Complex.norm_cpow_of_ne_zero (hden_ne z hz), Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, Real.exp_zero, div_one, div_eq_mul_inv]
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_le_rpow (by norm_num) hge hs_nonneg)
    calc ‖z‖ * (‖1 - η * b * z‖ ^ (α + 3))⁻¹
        ≤ 1 * ((2 / 3 : ℝ) ^ (α + 3))⁻¹ :=
          mul_le_mul hz1 hinv (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _)) zero_le_one
      _ = ((2 / 3 : ℝ) ^ (α + 3))⁻¹ := one_mul _
  have hD : IsBoundedWeightedCompDiff α 1 ψ φ :=
    isBoundedWeightedCompDiff_of_mapsTo_closedBall 1 hψ_diff hψ_bdd hφ_diff
      ⟨‖b‖, by linarith, norm_nonneg b, hφ_maps⟩
  have hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0 := by
    have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by simp; norm_num
    refine ⟨1 / 2, hhalf, div_ne_zero (by norm_num) ?_⟩
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (hden_ne (1 / 2) hhalf))
  have hCS : ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
      (weightedCompDiffOp hD) := by
    refine weightedCompDiffOp_isCSymmetric_of_symbol (a := 1) (c₀ := 0) hμ hη hb_ball hφ_self hD
      (fun z _ ↦ ?_) (fun z _ ↦ ?_)
    · rw [show (((1 : ℕ) : ℝ) + α + 2 : ℝ) = α + 3 by push_cast; ring]
      simp [ψ]
    · simp [φ]
  have hderiv_ne : iteratedDeriv 1 ψ (φ 0) ≠ 0 := by
    rw [iteratedDeriv_one]
    change deriv ψ b ≠ 0
    have hsub_ne : 1 - η * b * b ≠ 0 := hden_ne b hb_ball
    have hsub_slit : 1 - η * b * b ∈ Complex.slitPlane :=
      one_sub_mem_slitPlane_of_norm_lt_one ((hnbz_lt b hb_ball).trans (by norm_num))
    have hd_sub : HasDerivAt (fun z : ℂ ↦ 1 - η * b * z) (-(η * b)) b := by
      simpa [mul_assoc] using ((hasDerivAt_id b).const_mul (η * b)).const_sub (1 : ℂ)
    have hd_cpow : HasDerivAt (fun z : ℂ ↦ (1 - η * b * z) ^ ((-(α + 3) : ℝ) : ℂ))
        (((-(α + 3) : ℝ) : ℂ) * (1 - η * b * b) ^ (((-(α + 3) : ℝ) : ℂ) - 1) * (-(η * b))) b :=
      hd_sub.cpow_const hsub_slit
    have hd_prod : HasDerivAt (fun z : ℂ ↦ z * (1 - η * b * z) ^ ((-(α + 3) : ℝ) : ℂ))
        (1 * (1 - η * b * b) ^ ((-(α + 3) : ℝ) : ℂ) +
          b * (((-(α + 3) : ℝ) : ℂ) * (1 - η * b * b) ^ (((-(α + 3) : ℝ) : ℂ) - 1) *
            (-(η * b)))) b :=
      (hasDerivAt_id b).mul hd_cpow
    have hev_ψ : ψ = fun z : ℂ ↦ z * (1 - η * b * z) ^ ((-(α + 3) : ℝ) : ℂ) := by
      ext z
      dsimp only [ψ]
      rw [div_eq_mul_inv, Complex.ofReal_neg, Complex.cpow_neg]
    rw [hev_ψ, hd_prod.deriv]
    have hsplit : (1 - η * b * b) ^ ((-(α + 3) : ℝ) : ℂ) =
        (1 - η * b * b) * (1 - η * b * b) ^ (((-(α + 3) : ℝ) : ℂ) - 1) := by
      calc (1 - η * b * b) ^ ((-(α + 3) : ℝ) : ℂ)
          = (1 - η * b * b) ^ ((1 : ℂ) + (((-(α + 3) : ℝ) : ℂ) - 1)) := by ring_nf
        _ = (1 - η * b * b) ^ (1 : ℂ) * (1 - η * b * b) ^ (((-(α + 3) : ℝ) : ℂ) - 1) :=
            Complex.cpow_add _ _ hsub_ne
        _ = (1 - η * b * b) * (1 - η * b * b) ^ (((-(α + 3) : ℝ) : ℂ) - 1) := by
            rw [Complex.cpow_one]
    have hfac_eq :
        1 * (1 - η * b * b) ^ ((-(α + 3) : ℝ) : ℂ) +
          b * (((-(α + 3) : ℝ) : ℂ) * (1 - η * b * b) ^ (((-(α + 3) : ℝ) : ℂ) - 1) *
            (-(η * b))) =
          (1 - η * b * b) ^ (((-(α + 3) : ℝ) : ℂ) - 1) * (1 + ((α + 2 : ℝ) : ℂ) * η * b * b) := by
      rw [hsplit]
      push_cast
      ring
    rw [hfac_eq]
    have hpow_ne : (1 - η * b * b) ^ (((-(α + 3) : ℝ) : ℂ) - 1) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hsub_ne)
    have hlin_ne : 1 + ((α + 2 : ℝ) : ℂ) * η * b * b ≠ 0 := by
      have hα2_pos : 0 < α + 2 := by linarith
      have hnorm_lt : ‖((α + 2 : ℝ) : ℂ) * η * b * b‖ < 1 := by
        rw [norm_mul, norm_mul, norm_mul, hη, mul_one, hb_norm, Complex.norm_real,
          Real.norm_of_nonneg hα2_pos.le]
        have h1 : α + 2 < (α + 4) * (α + 4) := by nlinarith
        calc (α + 2) * (α + 4)⁻¹ * (α + 4)⁻¹
            = (α + 2) / ((α + 4) * (α + 4)) := by rw [div_eq_mul_inv, mul_inv]; ring
          _ < 1 := (div_lt_one (mul_pos hα4_pos hα4_pos)).mpr h1
      intro h0
      have hneg1 : ((α + 2 : ℝ) : ℂ) * η * b * b = -1 := eq_neg_of_add_eq_zero_right h0
      rw [hneg1, norm_neg, norm_one] at hnorm_lt
      exact lt_irrefl (1 : ℝ) hnorm_lt
    exact mul_ne_zero hpow_ne hlin_ne
  obtain ⟨hspec, _⟩ :=
    spectrum_weightedCompDiffOp_of_deriv_zero (n := 1) le_rfl hμ hη hφ_self hφ_deriv hψ_diff
      hψ_ne hD hCS
  split_ifs at hspec
  exact ⟨ψ, φ, b, hD, hb_ball, hb_ne, hφ_self, rfl, hφ_deriv, hψ_diff, hψ_ne, hCS, hderiv_ne,
    hspec⟩

end
end

end Papers.arxiv_2308_13197
