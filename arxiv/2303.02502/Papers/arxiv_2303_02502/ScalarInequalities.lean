module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502v1, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import TauCeti.Analysis.Calculus.Morse.Linearization
-- Private: derivative algebra, Taylor integral remainders, and convexity of `rpow` are used
-- only inside proofs below.
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Bounded regularity, Euclidean ball Taylor bounds, and scalar `p`-Laplacian inequalities

Analytic and scalar infrastructure for asymptotic mean-value expansions:
1. **Bounded $C_b^k(\Omega)$ regularity, norms, and non-critical radius**: `IsBoundedContDiffOn`,
   `iteratedFDerivSupNorm`, `boundedContDiffNorm`, `gradInfNorm`, and `noncritRadius`.
2. **Euclidean Taylor bounds on balls**: 2nd, 3rd, and 4th-order remainder estimates on
   `ball x₀ (R / 2)` for `φ ∈ C_b^k(ball x₀ R)`, and symmetric second-difference error bounds.
3. **Scalar `pLaplaceVec p (ξ : ℝ)` expansions**: multiplicative factorization, Hölder and
   Lipschitz bounds, global/homogeneous/cone Taylor remainders, and symmetric-pair corollaries.
4. **Non-vacuity witnesses**: positive and negative witnesses for `IsBoundedContDiffOn` on `ℝ`.

## Main declarations
* `IsBoundedContDiffOn`, `iteratedFDerivSupNorm`,
  `boundedContDiffNorm`, `gradInfNorm`, `noncritRadius`.
* `cubicTerm`, `abs_sub_firstOrderTaylor_le`,
  `abs_sub_secondOrderTaylor_le`, `abs_sub_thirdOrderTaylor_le`,
  `abs_symmSecondDiff_sub_hessian_le`.
* `pLaplaceVec_real_eq`, `pLaplaceVec_real_mul`, `pLaplaceVec_add_eq_mul_div`,
  `abs_pLaplaceVec_sub_le_of_le_two`,
  `abs_pLaplaceVec_sub_le_add_rpow_mul`, `abs_pLaplaceVec_sub_le_of_two_le`,
  `abs_pLaplaceVec_secondTaylor_le_of_four_le`,
  `abs_pLaplaceVec_secondTaylor_le_of_three_le_four`,
  `abs_pLaplaceVec_firstTaylor_le_of_two_le_three`,
  `abs_pLaplaceVec_homog_firstTaylor_le`,
  `abs_pLaplaceVec_homog_secondTaylor_le`,
  `abs_pLaplaceVec_cone_secondTaylor_le`,
  `abs_pLaplaceVec_cone_thirdTaylor_le`,
  `abs_pLaplaceVec_symmPair_le_of_four_le`,
  `abs_pLaplaceVec_symmPair_le_of_three_le_four`,
  `abs_pLaplaceVec_symmPair_le_of_two_le_three`.

## Source correspondence
* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  * Notation `C_b^k(\Omega)`, `\|\phi\|_{C_b^k(\Omega)}` (lines 353–356),
    and Eq. (2.7) in Theorem 2.3 (lines 424–428).
  * Scalar `J_p` Taylor and Hölder expansions (Lemmas 3.3–3.13, lines 696–1148).

## Formalization notes
None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2303_02502

open TauCeti TauCeti.PDE

/-! ### Section 1: Bounded `C_b^k` Regularity, Norms, and Non-Critical Radius -/
section BoundedContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued function `φ` belongs to `C_b^k(Ω)` if it is `k`-times continuously
differentiable on `Ω` and the operator norm of `iteratedFDeriv ℝ j φ` is bounded on `Ω` for every
`j ≤ k`. -/
def IsBoundedContDiffOn (k : ℕ) (Ω : Set E) (φ : E → ℝ) : Prop :=
  ContDiffOn ℝ k φ Ω ∧ ∀ j ≤ k, BddAbove ((fun z ↦ ‖iteratedFDeriv ℝ j φ z‖) '' Ω)

/-- Unfolding lemma for `IsBoundedContDiffOn`. -/
theorem isBoundedContDiffOn_def (k : ℕ) (Ω : Set E) (φ : E → ℝ) :
    IsBoundedContDiffOn k Ω φ =
      (ContDiffOn ℝ k φ Ω ∧ ∀ j ≤ k, BddAbove ((fun z ↦ ‖iteratedFDeriv ℝ j φ z‖) '' Ω)) := by rfl

/-- Characterization of `IsBoundedContDiffOn`. -/
@[grind =]
theorem isBoundedContDiffOn_iff {k : ℕ} {Ω : Set E} {φ : E → ℝ} :
    IsBoundedContDiffOn k Ω φ ↔
      ContDiffOn ℝ k φ Ω ∧ ∀ j ≤ k, BddAbove ((fun z ↦ ‖iteratedFDeriv ℝ j φ z‖) '' Ω) := by rfl

/-- Underlying `ContDiffOn ℝ k` regularity from `IsBoundedContDiffOn`. -/
theorem IsBoundedContDiffOn.contDiffOn {k : ℕ} {Ω : Set E} {φ : E → ℝ}
    (h : IsBoundedContDiffOn k Ω φ) : ContDiffOn ℝ k φ Ω := h.1

/-- Boundedness of `‖iteratedFDeriv ℝ j φ ·‖` on `Ω` for `j ≤ k`. -/
theorem IsBoundedContDiffOn.bddAbove {k j : ℕ} {Ω : Set E} {φ : E → ℝ}
    (h : IsBoundedContDiffOn k Ω φ) (hj : j ≤ k) :
    BddAbove ((fun z ↦ ‖iteratedFDeriv ℝ j φ z‖) '' Ω) := h.2 j hj

/-- Monotonicity of `IsBoundedContDiffOn` in the order `k`. -/
theorem IsBoundedContDiffOn.of_le {k m : ℕ} {Ω : Set E} {φ : E → ℝ}
    (h : IsBoundedContDiffOn k Ω φ) (hm : m ≤ k) : IsBoundedContDiffOn m Ω φ :=
  ⟨h.contDiffOn.of_le (by exact_mod_cast hm), fun j hj ↦ h.bddAbove (hj.trans hm)⟩

/-- Monotonicity of `IsBoundedContDiffOn` under shrinking the domain. -/
theorem IsBoundedContDiffOn.mono {k : ℕ} {Ω₁ Ω₂ : Set E} {φ : E → ℝ}
    (h : IsBoundedContDiffOn k Ω₂ φ) (hΩ : Ω₁ ⊆ Ω₂) : IsBoundedContDiffOn k Ω₁ φ :=
  ⟨h.contDiffOn.mono hΩ, fun _ hj ↦ (h.bddAbove hj).mono (Set.image_mono hΩ)⟩

private theorem iteratedFDeriv_const_eq (c : ℝ) (j : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ j (fun _ : E ↦ c) z‖ ≤ |c| := by
  rcases j with _ | j <;> [simp; simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]]

/-- Constant functions belong to `C_b^k(Ω)` for every `k` and `Ω`. -/
theorem isBoundedContDiffOn_const (k : ℕ) (Ω : Set E) (c : ℝ) :
    IsBoundedContDiffOn k Ω (fun _ ↦ c) :=
  ⟨contDiffOn_const, fun _ _ ↦ ⟨|c|, by rintro _ ⟨z, _, rfl⟩; exact iteratedFDeriv_const_eq c _ z⟩⟩

private theorem iteratedFDeriv_const_mul_eq (c : ℝ) (j : ℕ) (φ : E → ℝ) (z : E) :
    iteratedFDeriv ℝ j (fun w ↦ c * φ w) z = c • iteratedFDeriv ℝ j φ z := by
  by_cases hc : c = 0
  · subst hc; simp only [zero_mul, zero_smul]
    rcases j with _ | j
    · ext v; simp
    · ext v; simp
  · let _ : Invertible c := invertibleOfNonzero hc
    induction j generalizing z with
    | zero => ext v; simp [iteratedFDeriv_zero_apply, smul_eq_mul]
    | succ j ih =>
      ext v
      have hfun : iteratedFDeriv ℝ j (fun w ↦ c * φ w) = c • iteratedFDeriv ℝ j φ := by
        ext w u; simpa using congrArg (fun T ↦ T u) (ih w)
      rw [iteratedFDeriv_succ_apply_left, hfun, fderiv_const_smul_of_invertible]
      simp [iteratedFDeriv_succ_apply_left]

/-- Scalar multiplication preserves `IsBoundedContDiffOn`. -/
theorem IsBoundedContDiffOn.const_mul {k : ℕ} {Ω : Set E} {φ : E → ℝ}
    (h : IsBoundedContDiffOn k Ω φ) (c : ℝ) : IsBoundedContDiffOn k Ω (fun w ↦ c * φ w) := by
  obtain hcd := contDiffOn_const.mul h.contDiffOn
  refine ⟨hcd, fun j hj ↦ ?_⟩
  obtain ⟨M, hM⟩ := h.bddAbove hj
  exact ⟨|c| * M, by
    rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [iteratedFDeriv_const_mul_eq, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM ⟨z, hz, rfl⟩) (abs_nonneg c)⟩

/-- Negation preserves `IsBoundedContDiffOn`. -/
theorem IsBoundedContDiffOn.neg {k : ℕ} {Ω : Set E} {φ : E → ℝ}
    (h : IsBoundedContDiffOn k Ω φ) : IsBoundedContDiffOn k Ω (-φ) := by
  rw [show (-φ) = fun w ↦ (-1 : ℝ) * φ w by ext w; simp]; exact h.const_mul (-1)

/-- Addition preserves `IsBoundedContDiffOn` on open domains. -/
theorem IsBoundedContDiffOn.add {k : ℕ} {Ω : Set E} (hΩ : IsOpen Ω) {φ ψ : E → ℝ}
    (hφ : IsBoundedContDiffOn k Ω φ) (hψ : IsBoundedContDiffOn k Ω ψ) :
    IsBoundedContDiffOn k Ω (φ + ψ) := by
  refine ⟨hφ.contDiffOn.add hψ.contDiffOn, fun j hj ↦ ?_⟩
  obtain ⟨M₁, hM₁⟩ := hφ.bddAbove hj; obtain ⟨M₂, hM₂⟩ := hψ.bddAbove hj
  exact ⟨M₁ + M₂, by
    rintro _ ⟨z, hz, rfl⟩; dsimp only
    rw [iteratedFDeriv_add_apply
      ((hφ.contDiffOn.contDiffAt (hΩ.mem_nhds hz)).of_le (by exact_mod_cast hj))
      ((hψ.contDiffOn.contDiffAt (hΩ.mem_nhds hz)).of_le (by exact_mod_cast hj))]
    exact (norm_add_le _ _).trans (add_le_add (hM₁ ⟨z, hz, rfl⟩) (hM₂ ⟨z, hz, rfl⟩))⟩

/-- Subtraction preserves `IsBoundedContDiffOn` on open domains. -/
theorem IsBoundedContDiffOn.sub {k : ℕ} {Ω : Set E} (hΩ : IsOpen Ω) {φ ψ : E → ℝ}
    (hφ : IsBoundedContDiffOn k Ω φ) (hψ : IsBoundedContDiffOn k Ω ψ) :
    IsBoundedContDiffOn k Ω (φ - ψ) := by
  rw [sub_eq_add_neg]; exact hφ.add hΩ hψ.neg

private theorem iteratedFDeriv_eqOn_of_isOpen {Ω : Set E} (hΩ : IsOpen Ω) {φ ψ : E → ℝ}
    (heq : Set.EqOn φ ψ Ω) (j : ℕ) :
    Set.EqOn (iteratedFDeriv ℝ j φ) (iteratedFDeriv ℝ j ψ) Ω := by
  induction j with
  | zero => intro z hz; ext v; simpa [iteratedFDeriv_zero_apply] using heq hz
  | succ j ih =>
    intro z hz; ext v
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left,
      (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) ih).fderiv_eq]

/-- Congruence of `IsBoundedContDiffOn` under pointwise equality on an open set. -/
theorem IsBoundedContDiffOn.congr_of_isOpen {k : ℕ} {Ω : Set E} (hΩ : IsOpen Ω) {φ ψ : E → ℝ}
    (hψ : IsBoundedContDiffOn k Ω ψ) (heq : Set.EqOn φ ψ Ω) : IsBoundedContDiffOn k Ω φ := by
  refine ⟨hψ.contDiffOn.congr heq, fun j hj ↦ ?_⟩
  obtain ⟨M, hM⟩ := hψ.bddAbove hj
  exact ⟨M, by
    rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [iteratedFDeriv_eqOn_of_isOpen hΩ heq j hz]
    exact hM ⟨z, hz, rfl⟩⟩

/-- Globally `C^k` functions are `IsBoundedContDiffOn k` on any bounded set in finite dimension. -/
theorem ContDiff.isBoundedContDiffOn_of_isBounded [FiniteDimensional ℝ E] {k : ℕ} {Ω : Set E}
    {φ : E → ℝ} (hφ : ContDiff ℝ k φ) (hΩ : Bornology.IsBounded Ω) :
    IsBoundedContDiffOn k Ω φ := by
  refine ⟨hφ.contDiffOn, fun j hj ↦ ?_⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hΩ
  exact ((isCompact_closedBall (0 : E) R).image
    (hφ.continuous_iteratedFDeriv (by exact_mod_cast hj)).norm).bddAbove.mono (Set.image_mono hR)

/-- The supremum norm `sup_{z ∈ Ω} ‖iteratedFDeriv ℝ j φ z‖` of the `j`-th Fréchet derivative.
Defaults to `0` when `Ω` is empty or the image is unbounded above. -/
def iteratedFDerivSupNorm (j : ℕ) (Ω : Set E) (φ : E → ℝ) : ℝ :=
  sSup ((fun z ↦ ‖iteratedFDeriv ℝ j φ z‖) '' Ω)

/-- Unfolding lemma for `iteratedFDerivSupNorm`. -/
theorem iteratedFDerivSupNorm_def (j : ℕ) (Ω : Set E) (φ : E → ℝ) :
    iteratedFDerivSupNorm j Ω φ = sSup ((fun z ↦ ‖iteratedFDeriv ℝ j φ z‖) '' Ω) := by rfl

/-- `iteratedFDerivSupNorm` is always nonnegative. -/
theorem iteratedFDerivSupNorm_nonneg (j : ℕ) (Ω : Set E) (φ : E → ℝ) :
    0 ≤ iteratedFDerivSupNorm j Ω φ :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)

/-- Pointwise bound on `‖iteratedFDeriv ℝ j φ z‖` by `iteratedFDerivSupNorm j Ω φ`. -/
theorem norm_iteratedFDeriv_le_iteratedFDerivSupNorm {k j : ℕ} {Ω : Set E} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn k Ω φ) (hj : j ≤ k) {z : E} (hz : z ∈ Ω) :
    ‖iteratedFDeriv ℝ j φ z‖ ≤ iteratedFDerivSupNorm j Ω φ :=
  le_csSup (hφ.bddAbove hj) ⟨z, hz, rfl⟩

/-- Domain monotonicity of `iteratedFDerivSupNorm`. -/
theorem iteratedFDerivSupNorm_mono {k j : ℕ} {Ω₁ Ω₂ : Set E} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn k Ω₂ φ) (hj : j ≤ k) (hΩ : Ω₁ ⊆ Ω₂) :
    iteratedFDerivSupNorm j Ω₁ φ ≤ iteratedFDerivSupNorm j Ω₂ φ := by
  rcases Set.eq_empty_or_nonempty Ω₁ with rfl | hne
  · simpa [iteratedFDerivSupNorm] using iteratedFDerivSupNorm_nonneg j Ω₂ φ
  · exact csSup_le (hne.image _) (by
      rintro _ ⟨z, hz, rfl⟩; exact norm_iteratedFDeriv_le_iteratedFDerivSupNorm hφ hj (hΩ hz))

/-- The `C_b^k(Ω)` norm `∑ j ∈ Finset.range (k + 1), iteratedFDerivSupNorm j Ω φ`. -/
def boundedContDiffNorm (k : ℕ) (Ω : Set E) (φ : E → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), iteratedFDerivSupNorm j Ω φ

/-- Unfolding lemma for `boundedContDiffNorm`. -/
theorem boundedContDiffNorm_def (k : ℕ) (Ω : Set E) (φ : E → ℝ) :
    boundedContDiffNorm k Ω φ = ∑ j ∈ Finset.range (k + 1), iteratedFDerivSupNorm j Ω φ := by rfl

/-- `boundedContDiffNorm` is always nonnegative. -/
theorem boundedContDiffNorm_nonneg (k : ℕ) (Ω : Set E) (φ : E → ℝ) :
    0 ≤ boundedContDiffNorm k Ω φ :=
  Finset.sum_nonneg fun j _ ↦ iteratedFDerivSupNorm_nonneg j Ω φ

/-- Each order-`j` derivative supremum norm is bounded by `boundedContDiffNorm k` for `j ≤ k`. -/
theorem iteratedFDerivSupNorm_le_boundedContDiffNorm {k j : ℕ} (Ω : Set E) (φ : E → ℝ)
    (hj : j ≤ k) : iteratedFDerivSupNorm j Ω φ ≤ boundedContDiffNorm k Ω φ :=
  Finset.single_le_sum (fun i _ ↦ iteratedFDerivSupNorm_nonneg i Ω φ)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Pointwise bound on `‖iteratedFDeriv ℝ j φ z‖` by `boundedContDiffNorm k Ω φ`. -/
theorem norm_iteratedFDeriv_le_boundedContDiffNorm {k j : ℕ} {Ω : Set E} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn k Ω φ) (hj : j ≤ k) {z : E} (hz : z ∈ Ω) :
    ‖iteratedFDeriv ℝ j φ z‖ ≤ boundedContDiffNorm k Ω φ :=
  (norm_iteratedFDeriv_le_iteratedFDerivSupNorm hφ hj hz).trans
    (iteratedFDerivSupNorm_le_boundedContDiffNorm Ω φ hj)
end BoundedContDiff

section InnerProductNorms
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient norm bound by `iteratedFDerivSupNorm 1`. -/
theorem norm_gradient_le_iteratedFDerivSupNorm {k : ℕ} {Ω : Set E} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn k Ω φ) (hk : 1 ≤ k) {z : E} (hz : z ∈ Ω) :
    ‖∇ φ z‖ ≤ iteratedFDerivSupNorm 1 Ω φ := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv, ← norm_iteratedFDeriv_one (𝕜 := ℝ)]
  exact norm_iteratedFDeriv_le_iteratedFDerivSupNorm hφ hk hz

/-- Operator norm identity comparing `TauCeti.hessianOperator` with `iteratedFDeriv ℝ 2`. -/
theorem norm_hessianOperator_eq_norm_iteratedFDeriv (φ : E → ℝ) (z : E) :
    ‖TauCeti.hessianOperator φ z‖ = ‖iteratedFDeriv ℝ 2 φ z‖ := by
  rw [TauCeti.hessianOperator_eq_continuousLinearMapOfBilin,
    ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := φ) (x := z) (n := 1),
    norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ φ) (x := z)]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_)
  · set T := InnerProductSpace.continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ φ) z)
    rcases eq_or_lt_of_le (norm_nonneg (T v)) with h0 | hpos
    · rw [← h0]; positivity
    · have hsq : ‖T v‖ * ‖T v‖ ≤ ‖fderiv ℝ (fderiv ℝ φ) z‖ * ‖v‖ * ‖T v‖ := by
        calc ‖T v‖ * ‖T v‖ = ⟪T v, T v⟫_ℝ := by rw [real_inner_self_eq_norm_sq, sq]
          _ = fderiv ℝ (fderiv ℝ φ) z v (T v) :=
              InnerProductSpace.continuousLinearMapOfBilin_apply _ _ _
          _ ≤ |fderiv ℝ (fderiv ℝ φ) z v (T v)| := le_abs_self _
          _ ≤ ‖fderiv ℝ (fderiv ℝ φ) z‖ * ‖v‖ * ‖T v‖ := by
              simpa [Real.norm_eq_abs, mul_assoc] using (fderiv ℝ (fderiv ℝ φ) z).le_opNorm₂ v (T v)
      exact le_of_mul_le_mul_right hsq hpos
  · rw [← InnerProductSpace.continuousLinearMapOfBilin_apply]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg w))

/-- Hessian operator norm bound by `iteratedFDerivSupNorm 2`. -/
theorem norm_hessianOperator_le_iteratedFDerivSupNorm {k : ℕ} {Ω : Set E} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn k Ω φ) (hk : 2 ≤ k) {z : E} (hz : z ∈ Ω) :
    ‖TauCeti.hessianOperator φ z‖ ≤ iteratedFDerivSupNorm 2 Ω φ := by
  rw [norm_hessianOperator_eq_norm_iteratedFDeriv]
  exact norm_iteratedFDeriv_le_iteratedFDerivSupNorm hφ hk hz

/-- The infimum of `‖∇ φ z‖` over `Ω`. Defaults to `0` when `Ω` is empty. -/
def gradInfNorm (Ω : Set E) (φ : E → ℝ) : ℝ := sInf ((fun z ↦ ‖∇ φ z‖) '' Ω)

/-- Unfolding lemma for `gradInfNorm`. -/
theorem gradInfNorm_def (Ω : Set E) (φ : E → ℝ) :
    gradInfNorm Ω φ = sInf ((fun z ↦ ‖∇ φ z‖) '' Ω) := by rfl

/-- `gradInfNorm` is always nonnegative. -/
theorem gradInfNorm_nonneg (Ω : Set E) (φ : E → ℝ) : 0 ≤ gradInfNorm Ω φ :=
  Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)

/-- Pointwise upper bound on `gradInfNorm` at any point of `Ω`. -/
theorem gradInfNorm_le {Ω : Set E} {φ : E → ℝ} {z : E} (hz : z ∈ Ω) :
    gradInfNorm Ω φ ≤ ‖∇ φ z‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨z, hz, rfl⟩

/-- Lower bound on `gradInfNorm` on a nonempty domain. -/
theorem le_gradInfNorm {Ω : Set E} (hΩ : Ω.Nonempty) {φ : E → ℝ} {c : ℝ}
    (hc : ∀ z ∈ Ω, c ≤ ‖∇ φ z‖) : c ≤ gradInfNorm Ω φ :=
  le_csInf (hΩ.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hc z hz)

/-- In finite dimension, if `Ω` is bounded and nonempty and `∇ φ` is continuous and non-vanishing
on `closure Ω`, then `gradInfNorm Ω φ > 0`. -/
theorem gradInfNorm_pos_of_continuousOn_closure [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) {φ : E → ℝ}
    (hcont : ContinuousOn (∇ φ) (closure Ω)) (hne : ∀ z ∈ closure Ω, ∇ φ z ≠ 0) :
    0 < gradInfNorm Ω φ := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hΩb
  have hcpt : IsCompact (closure Ω) := (isCompact_closedBall (0 : E) R).of_isClosed_subset
    isClosed_closure (closure_minimal hR isClosed_closedBall)
  obtain ⟨z₀, hz₀, hmin⟩ := hcpt.exists_isMinOn hΩne.closure hcont.norm
  exact (norm_pos_iff.mpr (hne z₀ hz₀)).trans_le
    (le_gradInfNorm hΩne fun z hz ↦ hmin (subset_closure hz))

/-- Non-critical radius `R₀` truncated to `R / 2`, corresponding to
`min (inf |∇φ| / (√2 ‖D²φ‖)) (R / 2)`. When `iteratedFDerivSupNorm 2 (ball x R) φ = 0`,
takes `R / 2`. -/
def noncritRadius (x : E) (R : ℝ) (φ : E → ℝ) : ℝ :=
  if iteratedFDerivSupNorm 2 (ball x R) φ = 0 then R / 2
  else min
    (gradInfNorm (ball x R) φ / (Real.sqrt 2 * iteratedFDerivSupNorm 2 (ball x R) φ)) (R / 2)

/-- Unfolding lemma for `noncritRadius`. -/
theorem noncritRadius_def (x : E) (R : ℝ) (φ : E → ℝ) :
    noncritRadius x R φ =
      if iteratedFDerivSupNorm 2 (ball x R) φ = 0 then R / 2
      else min
        (gradInfNorm (ball x R) φ / (Real.sqrt 2 * iteratedFDerivSupNorm 2 (ball x R) φ))
        (R / 2) := by rfl

/-- Positivity of `noncritRadius` when `R > 0` and `gradInfNorm (ball x R) φ > 0`. -/
theorem noncritRadius_pos {x : E} {R : ℝ} (hR : 0 < R) {φ : E → ℝ}
    (hgrad : 0 < gradInfNorm (ball x R) φ) : 0 < noncritRadius x R φ := by
  rw [noncritRadius_def]; split_ifs with h0
  · linarith
  · have hM2 : 0 < iteratedFDerivSupNorm 2 (ball x R) φ :=
      lt_of_le_of_ne (iteratedFDerivSupNorm_nonneg _ _ _) (Ne.symm h0)
    exact lt_min (div_pos hgrad (mul_pos (by positivity) hM2)) (by linarith)

/-- `noncritRadius x R φ` never exceeds `R / 2`. -/
theorem noncritRadius_le_half (x : E) (R : ℝ) (φ : E → ℝ) : noncritRadius x R φ ≤ R / 2 := by
  rw [noncritRadius_def]; split_ifs <;> [exact le_rfl; exact min_le_right _ _]

/-- On the ball `ball x R`, whenever `‖y‖ < noncritRadius x R φ`, the quadratic Hessian bound is
dominated by `(1 / (2 * √2)) * ‖∇ φ z‖ * ‖y‖` for every `z ∈ ball x R`. -/
theorem half_iteratedFDerivSupNorm_two_mul_norm_sq_le_of_lt_noncritRadius {x : E} {R : ℝ}
    {φ : E → ℝ} {z y : E} (hz : z ∈ ball x R) (hy : ‖y‖ < noncritRadius x R φ) :
    (1 / 2 : ℝ) * iteratedFDerivSupNorm 2 (ball x R) φ * ‖y‖ ^ 2 ≤
      (1 / (2 * Real.sqrt 2)) * ‖∇ φ z‖ * ‖y‖ := by
  set M₂ := iteratedFDerivSupNorm 2 (ball x R) φ
  by_cases hM2 : M₂ = 0
  · simp only [hM2, mul_zero, zero_mul]; positivity
  · have hM2_pos : 0 < M₂ := lt_of_le_of_ne (iteratedFDerivSupNorm_nonneg _ _ _) (Ne.symm hM2)
    have hrad : ‖y‖ ≤ gradInfNorm (ball x R) φ / (Real.sqrt 2 * M₂) := by
      rw [noncritRadius_def] at hy; split_ifs at hy with h0
      · exact False.elim (hM2 h0)
      · exact hy.le.trans (min_le_left _ _)
    have h1 : M₂ * ‖y‖ ≤ ‖∇ φ z‖ / Real.sqrt 2 :=
      (mul_le_mul_of_nonneg_left hrad hM2_pos.le).trans_eq (by field_simp) |>.trans
        (div_le_div_of_nonneg_right (gradInfNorm_le hz) (by positivity))
    calc (1 / 2 : ℝ) * M₂ * ‖y‖ ^ 2 = (1 / 2 : ℝ) * (M₂ * ‖y‖) * ‖y‖ := by ring
      _ ≤ (1 / 2 : ℝ) * (‖∇ φ z‖ / Real.sqrt 2) * ‖y‖ := by gcongr
      _ = (1 / (2 * Real.sqrt 2)) * ‖∇ φ z‖ * ‖y‖ := by ring

/-- Cone dominance inequality: inside `‖y‖ < noncritRadius x R φ` and the cone
`(1 / √2) * ‖∇ φ z‖ * ‖y‖ ≤ |⟪∇ φ z, y⟫_ℝ|`, the quadratic remainder is at most
`(1 / 2) * |⟪∇ φ z, y⟫_ℝ|`. -/
theorem half_iteratedFDerivSupNorm_two_mul_norm_sq_le_half_abs_inner {x : E} {R : ℝ} {φ : E → ℝ}
    {z y : E} (hz : z ∈ ball x R) (hy : ‖y‖ < noncritRadius x R φ)
    (hcone : (1 / Real.sqrt 2) * ‖∇ φ z‖ * ‖y‖ ≤ |⟪∇ φ z, y⟫_ℝ|) :
    (1 / 2 : ℝ) * iteratedFDerivSupNorm 2 (ball x R) φ * ‖y‖ ^ 2 ≤
      (1 / 2 : ℝ) * |⟪∇ φ z, y⟫_ℝ| :=
  calc (1 / 2 : ℝ) * iteratedFDerivSupNorm 2 (ball x R) φ * ‖y‖ ^ 2
      ≤ (1 / (2 * Real.sqrt 2)) * ‖∇ φ z‖ * ‖y‖ :=
        half_iteratedFDerivSupNorm_two_mul_norm_sq_le_of_lt_noncritRadius hz hy
    _ = (1 / 2 : ℝ) * ((1 / Real.sqrt 2) * ‖∇ φ z‖ * ‖y‖) := by ring
    _ ≤ (1 / 2 : ℝ) * |⟪∇ φ z, y⟫_ℝ| := by gcongr
end InnerProductNorms

/-! ### Section 2: Euclidean 2nd, 3rd, and 4th-Order Taylor Bounds on Balls -/
section CubicTermDef
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cubic term `(1 / 6) * D³φ(x)(y, y, y)` in the third-order Taylor expansion of `φ`. -/
def cubicTerm (φ : E → ℝ) (x y : E) : ℝ :=
  (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 φ x (fun _ ↦ y)

/-- Unfolding lemma for `cubicTerm`. -/
theorem cubicTerm_def (φ : E → ℝ) (x y : E) :
    cubicTerm φ x y = (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 φ x (fun _ ↦ y) := by rfl

/-- Oddness of `cubicTerm φ x` in the increment `y`. -/
@[simp, grind =]
theorem cubicTerm_neg (φ : E → ℝ) (x y : E) : cubicTerm φ x (-y) = -cubicTerm φ x y := by
  simp only [cubicTerm_def]
  rw [show (fun _ : Fin 3 ↦ -y) = fun _ : Fin 3 ↦ (-1 : ℝ) • y by ext; simp,
    ContinuousMultilinearMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- Bound on `|cubicTerm φ x y|` in terms of `iteratedFDerivSupNorm 3`. -/
theorem abs_cubicTerm_le {x₀ : E} {R : ℝ} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 3 (ball x₀ R) φ) {x : E} (hx : x ∈ ball x₀ R) (y : E) :
    |cubicTerm φ x y| ≤ (1 / 6 : ℝ) * iteratedFDerivSupNorm 3 (ball x₀ R) φ * ‖y‖ ^ 3 := by
  rw [cubicTerm_def, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 6)]
  have h1 : |iteratedFDeriv ℝ 3 φ x (fun _ ↦ y)| ≤ ‖iteratedFDeriv ℝ 3 φ x‖ * ‖y‖ ^ 3 := by
    simpa [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (iteratedFDeriv ℝ 3 φ x).le_opNorm (fun _ : Fin 3 ↦ y)
  have h2 := norm_iteratedFDeriv_le_iteratedFDerivSupNorm hφ le_rfl hx
  calc (1 / 6 : ℝ) * |iteratedFDeriv ℝ 3 φ x (fun _ ↦ y)|
      ≤ (1 / 6 : ℝ) * (‖iteratedFDeriv ℝ 3 φ x‖ * ‖y‖ ^ 3) := by gcongr
    _ ≤ (1 / 6 : ℝ) * (iteratedFDerivSupNorm 3 (ball x₀ R) φ * ‖y‖ ^ 3) := by gcongr
    _ = (1 / 6 : ℝ) * iteratedFDerivSupNorm 3 (ball x₀ R) φ * ‖y‖ ^ 3 := by ring

private theorem add_smul_mem_ball {x₀ x y : E} {R : ℝ} (hx : x ∈ ball x₀ (R / 2))
    (hy : ‖y‖ < R / 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : x + t • y ∈ ball x₀ R := by
  rw [mem_ball] at hx ⊢
  calc dist (x + t • y) x₀ ≤ dist (x + t • y) x + dist x x₀ := dist_triangle _ _ _
    _ = t * ‖y‖ + dist x x₀ := by simp [dist_eq_norm, norm_smul, Real.norm_of_nonneg ht0]
    _ ≤ 1 * ‖y‖ + dist x x₀ := by gcongr
    _ < R / 2 + R / 2 := by linarith
    _ = R := by ring

private theorem taylor_term_zero (φ : E → ℝ) (x y : E) :
    (Nat.factorial 0 : ℝ)⁻¹ * iteratedFDeriv ℝ 0 φ x (fun _ ↦ y) = φ x := by
  simp [iteratedFDeriv_zero_apply]

private theorem taylor_term_three (φ : E → ℝ) (x y : E) :
    (Nat.factorial 3 : ℝ)⁻¹ * iteratedFDeriv ℝ 3 φ x (fun _ ↦ y) = cubicTerm φ x y := by
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [h3, ← one_div, cubicTerm_def]
end CubicTermDef

section BallTaylor
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem integral_one_sub_pow_zero_one (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ k = (1 / (k + 1 : ℝ)) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ (k + 1) / (k + 1 : ℝ)) ((1 - t) ^ k) t := fun t _ ↦ by
    have hne : (k + 1 : ℝ) ≠ 0 := by positivity
    exact (((((hasDerivAt_id t).const_sub (1 : ℝ)).pow (k + 1)).neg).div_const
      (k + 1 : ℝ)).congr_deriv (by simp [hne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp; ring

omit [CompleteSpace E] in
private theorem abs_sub_taylor_sum_le_of_ball {n : ℕ} {x₀ : E} {R : ℝ} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn (n + 1) (ball x₀ R) φ) {x y : E} (hx : x ∈ ball x₀ (R / 2))
    (hy : ‖y‖ < R / 2) :
    |φ (x + y) - ∑ k ∈ Finset.range (n + 1),
        (Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k φ x (fun _ ↦ y)| ≤
      (Nat.factorial (n + 1) : ℝ)⁻¹ * iteratedFDerivSupNorm (n + 1) (ball x₀ R) φ *
        ‖y‖ ^ (n + 1) := by
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (fun t ht ↦
    hφ.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (add_smul_mem_ball hx hy ht.1 ht.2)))
  simp only [smul_eq_mul] at htaylor
  rw [sub_eq_iff_eq_add'.mpr htaylor, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  set M := iteratedFDerivSupNorm (n + 1) (ball x₀ R) φ
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(1 - t) ^ n * iteratedFDeriv ℝ (n + 1) φ (x + t • y) (fun _ ↦ y)‖ ≤
        (1 - t) ^ n * (M * ‖y‖ ^ (n + 1)) := fun t ht ↦ by
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) n)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr ht.2) n)
    have hle1 : ‖iteratedFDeriv ℝ (n + 1) φ (x + t • y) (fun _ ↦ y)‖ ≤
        ‖iteratedFDeriv ℝ (n + 1) φ (x + t • y)‖ * ‖y‖ ^ (n + 1) := by
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ (n + 1) φ (x + t • y)).le_opNorm (fun _ : Fin (n + 1) ↦ y)
    exact hle1.trans (mul_le_mul_of_nonneg_right
      (norm_iteratedFDeriv_le_iteratedFDerivSupNorm hφ le_rfl
        (add_smul_mem_ball hx hy ht.1.le ht.2))
      (pow_nonneg (norm_nonneg y) _))
  have hint_le : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ n *
      iteratedFDeriv ℝ (n + 1) φ (x + t • y) (fun _ ↦ y)‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ n * (M * ‖y‖ ^ (n + 1)) :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun t ht ↦ hbound t (by simpa [Set.uIoc_of_le zero_le_one] using ht))
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_mul_const, integral_one_sub_pow_zero_one,
    Real.norm_eq_abs] at hint_le
  have hfac : (Nat.factorial n : ℝ)⁻¹ * ((1 / (n + 1 : ℝ)) * (M * ‖y‖ ^ (n + 1))) =
      (Nat.factorial (n + 1) : ℝ)⁻¹ * M * ‖y‖ ^ (n + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq hfac

private theorem taylor_term_one (φ : E → ℝ) (x y : E) :
    (Nat.factorial 1 : ℝ)⁻¹ * iteratedFDeriv ℝ 1 φ x (fun _ ↦ y) = ⟪∇ φ x, y⟫_ℝ := by
  simp [iteratedFDeriv_one_apply, gradient]

private theorem taylor_term_two (φ : E → ℝ) (x y : E) :
    (Nat.factorial 2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 φ x (fun _ ↦ y) =
      (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x y, y⟫_ℝ := by
  have h2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  rw [h2, one_div, iteratedFDeriv_two_apply, TauCeti.inner_hessianOperator_left]

/-- First-order Taylor remainder bound on `ball x₀ (R / 2)` for `φ ∈ C_b^2(ball x₀ R)`. -/
theorem abs_sub_firstOrderTaylor_le {x₀ : E} {R : ℝ} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 2 (ball x₀ R) φ) {x y : E} (hx : x ∈ ball x₀ (R / 2))
    (hy : ‖y‖ < R / 2) :
    |φ (x + y) - φ x - ⟪∇ φ x, y⟫_ℝ| ≤
      (1 / 2 : ℝ) * iteratedFDerivSupNorm 2 (ball x₀ R) φ * ‖y‖ ^ 2 := by
  have h := abs_sub_taylor_sum_le_of_ball (n := 1) hφ hx hy
  rw [Finset.sum_range_succ, Finset.sum_range_one, taylor_term_zero, taylor_term_one] at h
  simpa [sub_sub, show (Nat.factorial 2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num] using h

/-- Second-order Taylor remainder bound on `ball x₀ (R / 2)` for `φ ∈ C_b^3(ball x₀ R)`. -/
theorem abs_sub_secondOrderTaylor_le {x₀ : E} {R : ℝ} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 3 (ball x₀ R) φ) {x y : E} (hx : x ∈ ball x₀ (R / 2))
    (hy : ‖y‖ < R / 2) :
    |φ (x + y) - φ x - ⟪∇ φ x, y⟫_ℝ - (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x y, y⟫_ℝ| ≤
      (1 / 6 : ℝ) * iteratedFDerivSupNorm 3 (ball x₀ R) φ * ‖y‖ ^ 3 := by
  have h := abs_sub_taylor_sum_le_of_ball (n := 2) hφ hx hy
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    taylor_term_zero, taylor_term_one, taylor_term_two] at h
  simpa [sub_sub, add_assoc, show (Nat.factorial 3 : ℝ)⁻¹ = (1 / 6 : ℝ) by norm_num] using h

/-- Third-order Taylor remainder bound on `ball x₀ (R / 2)` for `φ ∈ C_b^4(ball x₀ R)`. -/
theorem abs_sub_thirdOrderTaylor_le {x₀ : E} {R : ℝ} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (ball x₀ R) φ) {x y : E} (hx : x ∈ ball x₀ (R / 2))
    (hy : ‖y‖ < R / 2) :
    |φ (x + y) - φ x - ⟪∇ φ x, y⟫_ℝ - (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x y, y⟫_ℝ -
        cubicTerm φ x y| ≤
      (1 / 24 : ℝ) * iteratedFDerivSupNorm 4 (ball x₀ R) φ * ‖y‖ ^ 4 := by
  have h := abs_sub_taylor_sum_le_of_ball (n := 3) hφ hx hy
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    taylor_term_zero, taylor_term_one, taylor_term_two, taylor_term_three] at h
  simpa [sub_sub, add_assoc, show (Nat.factorial 4 : ℝ)⁻¹ = (1 / 24 : ℝ) by norm_num] using h

/-- Fourth-order error bound for the symmetric second difference of `φ ∈ C_b^4(ball x₀ R)`. -/
theorem abs_symmSecondDiff_sub_hessian_le {x₀ : E} {R : ℝ} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (ball x₀ R) φ) {x y : E} (hx : x ∈ ball x₀ (R / 2))
    (hy : ‖y‖ < R / 2) :
    |φ (x + y) + φ (x - y) - 2 * φ x - ⟪TauCeti.hessianOperator φ x y, y⟫_ℝ| ≤
      (1 / 12 : ℝ) * iteratedFDerivSupNorm 4 (ball x₀ R) φ * ‖y‖ ^ 4 := by
  have hp := abs_sub_thirdOrderTaylor_le hφ hx hy
  have hm := abs_sub_thirdOrderTaylor_le hφ hx (y := -y) (by simpa [norm_neg] using hy)
  simp only [← sub_eq_add_neg, inner_neg_right, map_neg, inner_neg_left, neg_neg, cubicTerm_neg,
    norm_neg] at hm
  rw [show φ (x + y) + φ (x - y) - 2 * φ x - ⟪TauCeti.hessianOperator φ x y, y⟫_ℝ =
    (φ (x + y) - φ x - ⟪∇ φ x, y⟫_ℝ -
      (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x y, y⟫_ℝ - cubicTerm φ x y) +
    (φ (x - y) - φ x - -⟪∇ φ x, y⟫_ℝ -
      (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x y, y⟫_ℝ - -cubicTerm φ x y) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hp hm).trans_eq (by ring))
end BallTaylor

/-! ### Section 3: Scalar `pLaplaceVec p (ξ : ℝ)` Algebra, Hölder/Lipschitz, and Taylor Bounds -/
section ScalarPLaplace
/-- Explicit scalar formula for `pLaplaceVec p (ξ : ℝ)`. -/
theorem pLaplaceVec_real_eq (p ξ : ℝ) : pLaplaceVec p ξ = |ξ| ^ (p - 2) * ξ := by
  simp [pLaplaceVec_def, Real.norm_eq_abs, smul_eq_mul]

/-- Value of `pLaplaceVec p` at `1 : ℝ`. -/
@[simp, grind =]
theorem pLaplaceVec_real_one (p : ℝ) : pLaplaceVec p (1 : ℝ) = 1 := by
  simp [pLaplaceVec_real_eq]

/-- For `1 < p` and `0 ≤ ξ`, `pLaplaceVec p ξ = ξ ^ (p - 1)`. -/
theorem pLaplaceVec_real_of_nonneg {p ξ : ℝ} (hp : 1 < p) (hξ : 0 ≤ ξ) :
    pLaplaceVec p ξ = ξ ^ (p - 1) := by
  rw [pLaplaceVec_real_eq, abs_of_nonneg hξ]
  rcases eq_or_lt_of_le hξ with rfl | hpos
  · simp [sub_ne_zero.mpr hp.ne']
  · rw [← Real.rpow_add_one hpos.ne']; ring_nf

/-- For `1 < p` and `ξ ≤ 0`, `pLaplaceVec p ξ = -((-ξ) ^ (p - 1))`. -/
theorem pLaplaceVec_real_of_nonpos {p ξ : ℝ} (hp : 1 < p) (hξ : ξ ≤ 0) :
    pLaplaceVec p ξ = -((-ξ) ^ (p - 1)) := by
  rw [show pLaplaceVec p ξ = -pLaplaceVec p (-ξ) by rw [← pLaplaceVec_neg, neg_neg],
    pLaplaceVec_real_of_nonneg hp (neg_nonneg.mpr hξ)]

/-- Scaling identity `pLaplaceVec p (c * t) = pLaplaceVec p c * pLaplaceVec p t` on `ℝ`. -/
theorem pLaplaceVec_real_mul (p c t : ℝ) :
    pLaplaceVec p (c * t) = pLaplaceVec p c * pLaplaceVec p t := by
  simp only [pLaplaceVec_real_eq, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg t)]; ring

/-- Multiplicative factorization
`pLaplaceVec p (a + b) = pLaplaceVec p a * pLaplaceVec p (1 + b / a)` for nonzero `a`. -/
theorem pLaplaceVec_add_eq_mul_div {p a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    pLaplaceVec p (a + b) = pLaplaceVec p a * pLaplaceVec p (1 + b / a) := by
  rw [show a + b = a * (1 + b / a) by field_simp, pLaplaceVec_real_mul]

/-- Sharp global `(p - 1)`-Hölder bound for `pLaplaceVec p` on `ℝ` when `1 < p ≤ 2`. -/
theorem abs_pLaplaceVec_sub_le_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (u v : ℝ) :
    |pLaplaceVec p u - pLaplaceVec p v| ≤ 2 ^ (2 - p) * |u - v| ^ (p - 1) := by
  wlog hvu : v ≤ u generalizing u v
  · rw [abs_sub_comm (pLaplaceVec p u), abs_sub_comm u v]; exact this v u (le_of_not_ge hvu)
  have hpm1_nonneg : 0 ≤ p - 1 := by linarith
  have hpm1_le : p - 1 ≤ 1 := by linarith
  have hconst_ge_one : (1 : ℝ) ≤ 2 ^ (2 - p) := Real.one_le_rpow (by norm_num) (by linarith)
  by_cases hv : 0 ≤ v
  · have hu : 0 ≤ u := hv.trans hvu
    rw [pLaplaceVec_real_of_nonneg hp1 hu, pLaplaceVec_real_of_nonneg hp1 hv,
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hv hvu hpm1_nonneg)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    have hsub := Real.rpow_add_le_add_rpow hv (sub_nonneg.mpr hvu) hpm1_nonneg hpm1_le
    rw [add_sub_cancel] at hsub
    exact (by linarith : u ^ (p - 1) - v ^ (p - 1) ≤ (u - v) ^ (p - 1)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (sub_nonneg.mpr hvu) _) hconst_ge_one)
  · push Not at hv
    by_cases hu : u ≤ 0
    · have hmuv : -u ≤ -v := neg_le_neg hvu
      have h0mu : 0 ≤ -u := neg_nonneg.mpr hu
      rw [pLaplaceVec_real_of_nonpos hp1 hu, pLaplaceVec_real_of_nonpos hp1 hv.le,
        show -((-u) ^ (p - 1)) - -((-v) ^ (p - 1)) = (-v) ^ (p - 1) - (-u) ^ (p - 1) by ring,
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow h0mu hmuv hpm1_nonneg)),
        abs_of_nonneg (sub_nonneg.mpr hvu)]
      have hsub := Real.rpow_add_le_add_rpow h0mu (sub_nonneg.mpr hmuv) hpm1_nonneg hpm1_le
      rw [show -u + (-v - -u) = -v by ring] at hsub
      exact (by linarith : (-v) ^ (p - 1) - (-u) ^ (p - 1) ≤ (-v - -u) ^ (p - 1)).trans_eq
        (by ring_nf) |>.trans (le_mul_of_one_le_left
          (Real.rpow_nonneg (sub_nonneg.mpr hvu) _) hconst_ge_one)
    · push Not at hu
      rw [pLaplaceVec_real_of_nonneg hp1 hu.le, pLaplaceVec_real_of_nonpos hp1 hv.le,
        sub_neg_eq_add, abs_of_nonneg (add_nonneg (Real.rpow_nonneg hu.le _)
          (Real.rpow_nonneg (neg_nonneg.mpr hv.le) _)), abs_of_nonneg (sub_nonneg.mpr hvu)]
      have hjensen := (Real.concaveOn_rpow hpm1_nonneg hpm1_le).2
        (Set.mem_Ici.mpr hu.le) (Set.mem_Ici.mpr (neg_nonneg.mpr hv.le))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hjensen
      rw [show (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * (-v) = (u - v) / 2 by ring,
        Real.div_rpow (sub_nonneg.mpr hvu) (by norm_num)] at hjensen
      calc u ^ (p - 1) + (-v) ^ (p - 1)
          ≤ 2 * ((u - v) ^ (p - 1) / 2 ^ (p - 1)) := by linarith
        _ = (2 ^ (1 : ℝ) / 2 ^ (p - 1)) * (u - v) ^ (p - 1) := by simp; ring
        _ = 2 ^ (2 - p) * (u - v) ^ (p - 1) := by rw [← Real.rpow_sub (by norm_num)]; ring_nf

/-- Singular Lipschitz bound `|J_p(u) - J_p(v)| ≤ 4 * (|u| + |v|) ^ (p - 2) * |u - v|` for
`1 < p ≤ 2` and all `u, v : ℝ`. -/
theorem abs_pLaplaceVec_sub_le_add_rpow_mul {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (u v : ℝ) :
    |pLaplaceVec p u - pLaplaceVec p v| ≤ 4 * (|u| + |v|) ^ (p - 2) * |u - v| := by
  by_cases hzero : |u| + |v| = 0
  · obtain ⟨hu, hv⟩ := add_eq_zero_iff_of_nonneg (abs_nonneg u) (abs_nonneg v) |>.mp hzero
    rw [abs_eq_zero.mp hu, abs_eq_zero.mp hv]; simp
  have hS_pos : 0 < |u| + |v| := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
  set S := |u| + |v|
  suffices hunit : ∀ x y : ℝ, |x| + |y| = 1 → |pLaplaceVec p x - pLaplaceVec p y| ≤ 4 * |x - y| by
    have h1 := hunit (u / S) (v / S)
      (by rw [abs_div, abs_div, abs_of_pos hS_pos, ← add_div, div_self hS_pos.ne'])
    have hscale : ∀ w : ℝ, pLaplaceVec p w = S ^ (p - 1) * pLaplaceVec p (w / S) := fun w ↦ by
      rw [← pLaplaceVec_real_of_nonneg hp1 hS_pos.le, ← pLaplaceVec_real_mul]
      field_simp [hS_pos.ne']
    rw [hscale u, hscale v, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hS_pos.le _)]
    calc S ^ (p - 1) * |pLaplaceVec p (u / S) - pLaplaceVec p (v / S)|
        ≤ S ^ (p - 1) * (4 * |u / S - v / S|) := by gcongr
      _ = 4 * (S ^ (p - 1) * S ^ (-1 : ℝ)) * |u - v| := by
          rw [← sub_div, abs_div, abs_of_pos hS_pos, Real.rpow_neg_one]; ring
      _ = 4 * S ^ (p - 2) * |u - v| := by rw [← Real.rpow_add hS_pos]; ring_nf
  intro x y hxy
  wlog hyx : y ≤ x generalizing x y
  · rw [abs_sub_comm (pLaplaceVec p x), abs_sub_comm x y]
    exact this y x (by linarith) (le_of_not_ge hyx)
  wlog hx0 : 0 ≤ x generalizing x y
  · push Not at hx0
    have hneg := this (-y) (-x) (by simpa [abs_neg, add_comm] using hxy) (neg_le_neg hyx)
      (neg_nonneg.mpr (hyx.trans_lt hx0).le)
    rw [pLaplaceVec_neg, pLaplaceVec_neg,
      show -pLaplaceVec p y - -pLaplaceVec p x = pLaplaceVec p x - pLaplaceVec p y by ring,
      show -y - -x = x - y by ring] at hneg
    simpa [abs_sub_comm] using hneg
  by_cases hy0 : y ≤ 0
  · rw [show |x - y| = 1 by
        rw [abs_of_nonneg (sub_nonneg.mpr hyx),
          show x - y = |x| + |y| by rw [abs_of_nonneg hx0, abs_of_nonpos hy0]; ring, hxy],
      mul_one, pLaplaceVec_real_of_nonneg hp1 hx0, pLaplaceVec_real_of_nonpos hp1 hy0,
      sub_neg_eq_add, abs_of_nonneg (add_nonneg (Real.rpow_nonneg hx0 _)
        (Real.rpow_nonneg (neg_nonneg.mpr hy0) _))]
    have hrx : x ^ (p - 1) ≤ 1 :=
      Real.rpow_le_one hx0 (by linarith [abs_of_nonneg hx0, abs_nonneg y]) (by linarith)
    have hry : (-y) ^ (p - 1) ≤ 1 := Real.rpow_le_one (neg_nonneg.mpr hy0)
      (by linarith [abs_of_nonpos hy0, abs_nonneg x]) (by linarith)
    linarith
  · push Not at hy0
    have hxy_sum : x + y = 1 := by linarith [abs_of_nonneg hx0, abs_of_pos hy0]
    by_cases hy14 : y ≤ 1 / 4
    · have hdiff : 1 / 2 ≤ |x - y| := by rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; linarith
      rw [pLaplaceVec_real_of_nonneg hp1 hx0, pLaplaceVec_real_of_nonneg hp1 hy0.le,
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy0.le hyx (by linarith)))]
      have hrx : x ^ (p - 1) ≤ 1 := Real.rpow_le_one hx0 (by linarith) (by linarith)
      have hry : 0 ≤ y ^ (p - 1) := Real.rpow_nonneg hy0.le _
      linarith
    · push Not at hy14
      have hderiv : ∀ t ∈ Set.Icc y x,
          HasDerivAt (fun s : ℝ ↦ s ^ (p - 1)) ((p - 1) * t ^ (p - 2)) t := fun t ht ↦
        ((hasDerivAt_id t).rpow_const (p := p - 1) (Or.inl (hy0.trans_le ht.1).ne')).congr_deriv
          (by simp only [id_eq]; ring_nf)
      have hbd : ∀ t ∈ Set.Ico y x, ‖(p - 1) * t ^ (p - 2)‖ ≤ 4 := fun t ht ↦ by
        have ht_pos : 0 < t := hy0.trans_le ht.1
        rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht_pos.le _))]
        have hr1 : t ^ (p - 2) ≤ (1 / 4 : ℝ) ^ (p - 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (hy14.le.trans ht.1) (by linarith)
        have hr2 : (1 / 4 : ℝ) ^ (p - 2) = 4 ^ (2 - p) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
        have hr3 : (4 : ℝ) ^ (2 - p) ≤ 4 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
            (by linarith : 2 - p ≤ 1)
        calc (p - 1) * t ^ (p - 2) ≤ 1 * t ^ (p - 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht_pos.le _)
          _ = t ^ (p - 2) := one_mul _
          _ ≤ 4 := hr1.trans (hr2.symm ▸ hr3)
      rw [pLaplaceVec_real_of_nonneg hp1 hx0, pLaplaceVec_real_of_nonneg hp1 hy0.le,
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
        (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbd x (Set.right_mem_Icc.mpr hyx)

private theorem hasDerivAt_signed_rpow {q : ℝ} (hq : 1 ≤ q) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ (q - 1) * s) (q * |t| ^ (q - 1)) t := by
  rcases eq_or_lt_of_le hq with rfl | hgt
  · have hlin : (fun s : ℝ ↦ |s| ^ (1 - 1 : ℝ) * s) = id := by ext s; simp
    rw [hlin]; simpa using hasDerivAt_id t
  · have hqm1_pos : 0 < q - 1 := sub_pos.mpr hgt
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : (fun s : ℝ ↦ |s| ^ (q - 1) * s) =ᶠ[𝓝 t] fun s : ℝ ↦ -((-s) ^ q) := by
        filter_upwards [eventually_lt_nhds ht] with s hs
        rw [abs_of_neg hs, show (-s) ^ (q - 1) * s = -((-s) ^ (q - 1) * (-s)) by ring,
          ← Real.rpow_add_one (neg_pos.mpr hs).ne']; ring_nf
      rw [abs_of_neg ht]
      exact ((((hasDerivAt_id t).neg.rpow_const (p := q)
        (Or.inl (neg_pos.mpr ht).ne')).neg).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring)).congr_of_eventuallyEq hev
    · simp only [abs_zero, Real.zero_rpow hqm1_pos.ne', mul_zero]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hc : ContinuousAt (fun h : ℝ ↦ |h| ^ (q - 1)) 0 :=
        (continuous_abs.rpow_const (fun _ ↦ Or.inr hqm1_pos.le)).continuousAt
      refine (by simpa [hqm1_pos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun h : ℝ ↦ |h| ^ (q - 1)) (𝓝[≠] 0) (𝓝 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simp only [abs_zero, Real.zero_rpow hqm1_pos.ne', zero_mul, sub_zero, smul_eq_mul, zero_add]
      field_simp [hh]
    · have hev : (fun s : ℝ ↦ |s| ^ (q - 1) * s) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ q := by
        filter_upwards [eventually_gt_nhds ht] with s hs
        rw [abs_of_pos hs, ← Real.rpow_add_one hs.ne']; ring_nf
      rw [abs_of_pos ht]
      exact (((hasDerivAt_id t).rpow_const (p := q) (Or.inl ht.ne')).congr_deriv
        (by simp only [id_eq]; ring)).congr_of_eventuallyEq hev

private theorem hasDerivAt_abs_rpow_real {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ q) (q * |t| ^ (q - 2) * t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 t] fun s : ℝ ↦ (-s) ^ q := by
      filter_upwards [eventually_lt_nhds ht] with s hs; rw [abs_of_neg hs]
    have h1 : HasDerivAt (fun s : ℝ ↦ (-s) ^ q) (q * (-t) ^ (q - 1) * (-1)) t := by
      simpa using (hasDerivAt_id t).neg.rpow_const (p := q) (Or.inl (neg_pos.mpr ht).ne')
    refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht, show (-t) ^ (q - 1) = (-t) ^ (q - 2) * (-t) by
      rw [← Real.rpow_add_one (neg_pos.mpr ht).ne']; ring_nf]; ring
  · simp only [abs_zero, mul_zero]; rw [hasDerivAt_iff_tendsto_slope_zero]
    have hqm1_pos : 0 < q - 1 := sub_pos.mpr hq
    have hc : ContinuousAt (fun h : ℝ ↦ |h| ^ (q - 1)) 0 :=
      (continuous_abs.rpow_const (fun _ ↦ Or.inr hqm1_pos.le)).continuousAt
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (q - 1) * (if 0 ≤ h then (1 : ℝ) else -1))
        (𝓝[≠] 0) (𝓝 0) := by
      refine (tendsto_zero_iff_norm_tendsto_zero.mpr ?_).mono_left nhdsWithin_le_nhds
      have hnorm : (fun h : ℝ ↦ ‖|h| ^ (q - 1) * (if 0 ≤ h then (1 : ℝ) else -1)‖) =
          fun h : ℝ ↦ |h| ^ (q - 1) := by
        ext h; split_ifs <;>
          simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) _)]
      rw [hnorm]; simpa [hqm1_pos.ne'] using hc.tendsto
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [abs_zero, Real.zero_rpow (by linarith : q ≠ 0), sub_zero, smul_eq_mul, zero_add]
    rw [show |h| ^ q = |h| ^ (q - 1) * |h| by
      rw [← Real.rpow_add_one (abs_pos.mpr hh).ne']; ring_nf]
    split_ifs with h0
    · rw [abs_of_nonneg h0]; field_simp [hh]
    · rw [abs_of_neg (not_le.mp h0)]; field_simp [hh]
  · have hev : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ q := by
      filter_upwards [eventually_gt_nhds ht] with s hs; rw [abs_of_pos hs]
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ q) (q * t ^ (q - 1)) t :=
      ((hasDerivAt_id t).rpow_const (p := q) (Or.inl ht.ne')).congr_deriv
        (by simp only [id_eq]; ring)
    refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht, show t ^ (q - 1) = t ^ (q - 2) * t by
      rw [← Real.rpow_add_one ht.ne']; ring_nf]; ring

private theorem hasDerivAt_pLaplaceVec_real {p : ℝ} (hp : 2 ≤ p) (t : ℝ) :
    HasDerivAt (pLaplaceVec p) ((p - 1) * |t| ^ (p - 2)) t := by
  rw [show (pLaplaceVec p : ℝ → ℝ) = fun s : ℝ ↦ |s| ^ ((p - 1) - 1) * s by
    ext s; rw [pLaplaceVec_real_eq, show (p - 1) - 1 = p - 2 by ring]]
  exact (hasDerivAt_signed_rpow (q := p - 1) (by linarith) t).congr_deriv
    (by rw [show (p - 1) - 1 = p - 2 by ring])

/-- Local Lipschitz bound for `pLaplaceVec p` on `ℝ` when `2 ≤ p`. -/
theorem abs_pLaplaceVec_sub_le_of_two_le {p : ℝ} (hp : 2 ≤ p) (u v : ℝ) :
    |pLaplaceVec p u - pLaplaceVec p v| ≤ (p - 1) * (max |u| |v|) ^ (p - 2) * |u - v| := by
  wlog hvu : v ≤ u generalizing u v
  · rw [abs_sub_comm (pLaplaceVec p u), abs_sub_comm u v, max_comm]
    exact this v u (le_of_not_ge hvu)
  have hbd : ∀ t ∈ Set.Ico v u,
      ‖(p - 1) * |t| ^ (p - 2)‖ ≤ (p - 1) * (max |u| |v|) ^ (p - 2) := fun t ht ↦ by
    have htabs : |t| ≤ max |u| |v| := abs_le.mpr
      ⟨(neg_le_neg (le_max_right |u| |v|)).trans ((neg_abs_le v).trans ht.1),
       ht.2.le.trans ((le_abs_self u).trans (le_max_left |u| |v|))⟩
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg t) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg t) htabs (by linarith)) (by linarith)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hvu), mul_assoc] using
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ ↦ (hasDerivAt_pLaplaceVec_real hp t).hasDerivWithinAt) hbd u
      (Set.right_mem_Icc.mpr hvu)

private theorem hasDerivAt_pLaplaceVec_deriv {p : ℝ} (hp : 3 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (p - 1) * |s| ^ (p - 2))
      ((p - 1) * (p - 2) * |t| ^ (p - 4) * t) t := by
  refine ((hasDerivAt_abs_rpow_real (q := p - 2) (by linarith) t).const_mul (p - 1)).congr_deriv ?_
  ring_nf

private theorem hasDerivAt_pLaplaceVec_secondDeriv {p : ℝ} (hp : 4 ≤ p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (p - 1) * (p - 2) * |s| ^ (p - 4) * s)
      ((p - 1) * (p - 2) * (p - 3) * |t| ^ (p - 4)) t := by
  rw [show (fun s : ℝ ↦ (p - 1) * (p - 2) * |s| ^ (p - 4) * s) =
    fun s : ℝ ↦ ((p - 1) * (p - 2)) * (|s| ^ ((p - 3) - 1) * s) by
      ext s; rw [show (p - 3) - 1 = p - 4 by ring]; ring]
  refine ((hasDerivAt_signed_rpow (q := p - 3) (by linarith) t).const_mul
    ((p - 1) * (p - 2))).congr_deriv ?_
  rw [show (p - 3) - 1 = p - 4 by ring]; ring

private theorem abs_taylor_sub_sum_le_of_hasDerivAt {n : ℕ} {f : ℕ → ℝ → ℝ} {a b M : ℝ}
    (hderiv : ∀ k ≤ n, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (f k) (f (k + 1) (a + s * b)) (a + s * b))
    (hfcont : ContinuousOn (f (n + 1)) (Set.image (fun s : ℝ ↦ a + s * b) (Set.Icc 0 1)))
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f (n + 1) (a + s * b)| ≤ M) :
    |f 0 (a + b) - ∑ k ∈ Finset.range (n + 1), (b ^ k / (Nat.factorial k : ℝ)) * f k a| ≤
      (M / (Nat.factorial (n + 1) : ℝ)) * |b| ^ (n + 1) := by
  let term : ℕ → ℝ → ℝ :=
    fun k s ↦ ((1 - s) ^ k / (Nat.factorial k : ℝ)) * b ^ k * f k (a + s * b)
  let rem : ℕ → ℝ → ℝ :=
    fun k s ↦ ((1 - s) ^ k / (Nat.factorial k : ℝ)) * b ^ (k + 1) * f (k + 1) (a + s * b)
  let H : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range (n + 1), term k s
  let dterm : ℕ → ℝ → ℝ := fun k s ↦ match k with
    | 0 => rem 0 s
    | m + 1 => rem (m + 1) s - rem m s
  have hH : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (rem n s) s := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hsum_eq : ∑ k ∈ Finset.range (n + 1), dterm k s = rem n s := by
      clear hs hderiv hfcont hM
      induction n with
      | zero => simp [dterm]
      | succ m ih => rw [Finset.sum_range_succ, ih]; simp [dterm]
    rw [← hsum_eq]; dsimp only [H]
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have haff : HasDerivAt (fun t : ℝ ↦ a + t * b) b s := by
      simpa using ((hasDerivAt_id s).mul_const b).const_add a
    have hfk : HasDerivAt (fun t : ℝ ↦ f k (a + t * b)) (f (k + 1) (a + s * b) * b) s :=
      (hderiv k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) s hs).comp s haff
    cases k with
    | zero => simpa [term, dterm, rem, mul_comm] using hfk
    | succ m =>
      have hc : HasDerivAt
          (fun t : ℝ ↦ ((1 - t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) * b ^ (m + 1))
          (-(((1 - s) ^ m / (Nat.factorial m : ℝ)) * b ^ (m + 1))) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (m + 1))
            (-((m + 1 : ℝ) * (1 - s) ^ m)) s :=
          (((hasDerivAt_id s).const_sub (1 : ℝ)).pow (m + 1)).congr_deriv (by simp)
        refine ((h1.div_const (Nat.factorial (m + 1) : ℝ)).mul_const (b ^ (m + 1))).congr_deriv ?_
        have hfac : (Nat.factorial (m + 1) : ℝ) = (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
          push_cast [Nat.factorial_succ]; ring
        have hm0 : (Nat.factorial m : ℝ) ≠ 0 := by positivity
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        rw [hfac]; field_simp [hm0, hm1]
      refine (hc.mul hfk).congr_deriv ?_
      dsimp only [dterm, rem, term]; rw [pow_succ b (m + 1)]; ring
  have hint : IntervalIntegrable (rem n) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
    exact ((((continuousOn_const.sub continuousOn_id).pow n).div_const _).mul
      continuousOn_const).mul (hfcont.comp (by fun_prop) (fun s hs ↦ ⟨s, hs, rfl⟩))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH hint
  have hH1 : H 1 = f 0 (a + b) := by
    dsimp only [H]; rw [Finset.sum_eq_single 0]
    · simp [term]
    · intro k _ hk0; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0; simp [term]
    · intro h0; simp at h0
  have hH0 : H 0 = ∑ k ∈ Finset.range (n + 1), (b ^ k / (Nat.factorial k : ℝ)) * f k a :=
    Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [term]; simp only [sub_zero, one_pow, add_zero, zero_mul]; ring
  rw [hH1, hH0] at hftc
  rw [← hftc]
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖rem n s‖ ≤ (1 - s) ^ n * ((M / (Nat.factorial n : ℝ)) * |b| ^ (n + 1)) := fun s hs ↦ by
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    rw [Real.norm_eq_abs]; dsimp only [rem]
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (pow_nonneg h1s _),
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    exact (mul_le_mul_of_nonneg_left (hM s ⟨hs.1.le, hs.2⟩)
      (mul_nonneg (div_nonneg (pow_nonneg h1s _) (Nat.cast_nonneg _))
        (pow_nonneg (abs_nonneg b) _))).trans_eq (by ring)
  have hint_le : ‖∫ s in (0 : ℝ)..1, rem n s‖ ≤
      ∫ s in (0 : ℝ)..1, (1 - s) ^ n * ((M / (Nat.factorial n : ℝ)) * |b| ^ (n + 1)) :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun s hs ↦ hbound s (by simpa [Set.uIoc_of_le zero_le_one] using hs))
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_mul_const, integral_one_sub_pow_zero_one,
    Real.norm_eq_abs] at hint_le
  refine hint_le.trans_eq ?_
  have hfac : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
    push_cast [Nat.factorial_succ]; ring
  rw [hfac]; field_simp

/-- Global second-order Taylor remainder bound for `pLaplaceVec p` when `4 ≤ p`. -/
theorem abs_pLaplaceVec_secondTaylor_le_of_four_le {p : ℝ} (hp : 4 ≤ p) (a b : ℝ) :
    |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b -
        ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * b ^ 2| ≤
      ((p - 1) * (p - 2) * (p - 3) / 6) * (|a| + |b|) ^ (p - 4) * |b| ^ 3 := by
  let f : ℕ → ℝ → ℝ := fun k s ↦ match k with
    | 0 => pLaplaceVec p s
    | 1 => (p - 1) * |s| ^ (p - 2)
    | 2 => (p - 1) * (p - 2) * |s| ^ (p - 4) * s
    | _ + 3 => (p - 1) * (p - 2) * (p - 3) * |s| ^ (p - 4)
  let M := (p - 1) * (p - 2) * (p - 3) * (|a| + |b|) ^ (p - 4)
  have hderiv : ∀ k ≤ 2, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (f k) (f (k + 1) (a + s * b)) (a + s * b) := fun k _ s _ ↦ by
    match k with
    | 0 => exact hasDerivAt_pLaplaceVec_real (by linarith) _
    | 1 => exact hasDerivAt_pLaplaceVec_deriv (by linarith) _
    | 2 => exact hasDerivAt_pLaplaceVec_secondDeriv hp _
  have hfcont : ContinuousOn (f 3) (Set.image (fun s : ℝ ↦ a + s * b) (Set.Icc 0 1)) :=
    (continuous_const.mul (continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith)))).continuousOn
  have hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f 3 (a + s * b)| ≤ M := fun s hs ↦ by
    dsimp only [f, M]
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hab : |a + s * b| ≤ |a| + |b| := (abs_add_le a (s * b)).trans (by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg b) hs.2))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hab (by linarith))
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have htay := abs_taylor_sub_sum_le_of_hasDerivAt hderiv hfcont hM
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, div_one, one_mul, f] at htay
  rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at htay
  exact (le_of_eq (by congr 1; ring)).trans (htay.trans_eq (by dsimp only [M]; ring))

private theorem abs_pSub_one_rpow_mul_add {p a e₁ e₂ : ℝ} (hp : 1 ≤ p) :
    |(p - 1) * |a| ^ (p - 2) * (e₁ + e₂)| ≤ (p - 1) * |a| ^ (p - 2) * (|e₁| + |e₂|) := by
  rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg a) _))]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _)
    (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg a) _))

private theorem abs_pLaplaceVec_symmPair_of_secondTaylor {p : ℝ} (hp : 2 ≤ p) {R : ℝ → ℝ → ℝ}
    (hrem : ∀ a b : ℝ,
      |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b -
          ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * b ^ 2| ≤ R a b)
    (a B c e₁ e₂ : ℝ) :
    |(pLaplaceVec p (a + (B + c + e₁)) + pLaplaceVec p (-a + (B - c + e₂))) -
        (p - 1) * |a| ^ (p - 2) * (2 * B)| ≤
      (p - 1) * |a| ^ (p - 2) * (|e₁| + |e₂|) +
        ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * |a| *
          |2 * B + e₁ + e₂| * |2 * c + e₁ - e₂| +
        (R a (B + c + e₁) + R (-a) (B - c + e₂)) := by
  set b₁ := B + c + e₁; set b₂ := B - c + e₂
  have h1 := hrem a b₁; have h2 := hrem (-a) b₂; rw [abs_neg] at h2
  set Q₁ := pLaplaceVec p (a + b₁) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b₁ -
    ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * b₁ ^ 2
  set Q₂ := pLaplaceVec p (-a + b₂) - pLaplaceVec p (-a) - (p - 1) * |a| ^ (p - 2) * b₂ -
    ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * (-a) * b₂ ^ 2
  have hid :
      (pLaplaceVec p (a + b₁) + pLaplaceVec p (-a + b₂)) - (p - 1) * |a| ^ (p - 2) * (2 * B) =
      (p - 1) * |a| ^ (p - 2) * (e₁ + e₂) +
        ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * ((2 * B + e₁ + e₂) * (2 * c + e₁ - e₂)) +
        (Q₁ + Q₂) := by
    calc (pLaplaceVec p (a + b₁) + pLaplaceVec p (-a + b₂)) - (p - 1) * |a| ^ (p - 2) * (2 * B)
        = (p - 1) * |a| ^ (p - 2) * (b₁ + b₂ - 2 * B) +
            ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * (b₁ ^ 2 - b₂ ^ 2) + (Q₁ + Q₂) := by
          dsimp only [Q₁, Q₂]; rw [pLaplaceVec_neg]; ring
      _ = _ := by rw [show b₁ + b₂ - 2 * B = e₁ + e₂ by dsimp only [b₁, b₂]; ring,
          show b₁ ^ 2 - b₂ ^ 2 = (2 * B + e₁ + e₂) * (2 * c + e₁ - e₂) by dsimp only [b₁, b₂]; ring]
  have ha2 : |((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a *
      ((2 * B + e₁ + e₂) * (2 * c + e₁ - e₂))| =
      ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * |a| *
        |2 * B + e₁ + e₂| * |2 * c + e₁ - e₂| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]; ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (by
      linarith [abs_pSub_one_rpow_mul_add (a := a) (e₁ := e₁) (e₂ := e₂) (by linarith : 1 ≤ p),
        ha2]))
    ((abs_add_le _ _).trans (add_le_add h1 h2)))

/-- Symmetric-pair corollary for `4 ≤ p`. -/
theorem abs_pLaplaceVec_symmPair_le_of_four_le {p : ℝ} (hp : 4 ≤ p)
    (a B c e₁ e₂ : ℝ) :
    |(pLaplaceVec p (a + (B + c + e₁)) + pLaplaceVec p (-a + (B - c + e₂))) -
        (p - 1) * |a| ^ (p - 2) * (2 * B)| ≤
      (p - 1) * |a| ^ (p - 2) * (|e₁| + |e₂|) +
        ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * |a| *
          |2 * B + e₁ + e₂| * |2 * c + e₁ - e₂| +
        ((p - 1) * (p - 2) * (p - 3) / 6) *
          ((|a| + |B + c + e₁|) ^ (p - 4) * |B + c + e₁| ^ 3 +
           (|a| + |B - c + e₂|) ^ (p - 4) * |B - c + e₂| ^ 3) := by
  have h := abs_pLaplaceVec_symmPair_of_secondTaylor (by linarith)
    (abs_pLaplaceVec_secondTaylor_le_of_four_le hp) a B c e₁ e₂
  simpa [abs_neg, mul_add, mul_assoc] using h

private def oneAddDeriv (p : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  (∏ i ∈ Finset.range k, (p - 1 - (i : ℝ))) * (1 + u) ^ (p - 1 - (k : ℝ))

private theorem hasDerivAt_oneAddDeriv (p : ℝ) (k : ℕ) {u : ℝ} (hu : -(1 / 2) ≤ u) :
    HasDerivAt (oneAddDeriv p k) (oneAddDeriv p (k + 1) u) u := by
  have hpos : 0 < 1 + u := by linarith
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (p - 1 - (k : ℝ)))
      ((p - 1 - (k : ℝ)) * (1 + u) ^ (p - 1 - ((k + 1 : ℕ) : ℝ))) u := by
    refine (((hasDerivAt_id u).const_add 1).rpow_const (p := p - 1 - (k : ℝ))
      (Or.inl hpos.ne')).congr_deriv ?_
    simp only [id_eq, Nat.cast_add, Nat.cast_one]
    rw [show p - 1 - ((k : ℝ) + 1) = p - 1 - (k : ℝ) - 1 by ring]; ring
  refine (h1.const_mul (∏ i ∈ Finset.range k, (p - 1 - (i : ℝ)))).congr_deriv ?_
  dsimp only [oneAddDeriv]; rw [Finset.prod_range_succ]; ring

private theorem abs_one_add_rpow_taylor_le_of_le_half (n : ℕ) (p t : ℝ) (ht : |t| ≤ 1 / 2) :
    |(1 + t) ^ (p - 1) - ∑ k ∈ Finset.range (n + 1),
        (t ^ k / (Nat.factorial k : ℝ)) * (∏ i ∈ Finset.range k, (p - 1 - (i : ℝ)))| ≤
      (|∏ i ∈ Finset.range (n + 1), (p - 1 - (i : ℝ))| *
        max ((1 / 2 : ℝ) ^ (p - 1 - ((n + 1 : ℕ) : ℝ)))
            ((3 / 2 : ℝ) ^ (p - 1 - ((n + 1 : ℕ) : ℝ))) /
          (Nat.factorial (n + 1) : ℝ)) * |t| ^ (n + 1) := by
  have hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, -(1 / 2) ≤ 0 + s * t ∧ 0 + s * t ≤ 1 / 2 := fun s hs ↦ by
    have hst : |s * t| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg t)).trans (by simpa using ht)
    rw [zero_add]; exact abs_le.mp hst
  let q := p - 1 - ((n + 1 : ℕ) : ℝ)
  let M := |∏ i ∈ Finset.range (n + 1), (p - 1 - (i : ℝ))| *
    max ((1 / 2 : ℝ) ^ q) ((3 / 2 : ℝ) ^ q)
  have hfcont : ContinuousOn (oneAddDeriv p (n + 1))
      (Set.image (fun s : ℝ ↦ 0 + s * t) (Set.Icc 0 1)) :=
    continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
      (by rintro u ⟨s, hs, rfl⟩; exact Or.inl (by linarith [(hle s hs).1])))
  have hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |oneAddDeriv p (n + 1) (0 + s * t)| ≤ M := fun s hs ↦ by
    have hhs := hle s hs; dsimp only [oneAddDeriv, M]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [hhs.1]) _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    by_cases hq : 0 ≤ q
    · exact (Real.rpow_le_rpow (by linarith [hhs.1]) (by linarith [hhs.2]) hq).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hhs.1])
        (not_le.mp hq).le).trans (le_max_left _ _)
  have htay := abs_taylor_sub_sum_le_of_hasDerivAt
    (fun k _ s hs ↦ hasDerivAt_oneAddDeriv p k (hle s hs).1) hfcont hM
  refine htay.trans_eq' (congrArg abs ?_)
  dsimp only [oneAddDeriv]; simp only [zero_add, add_zero, Real.one_rpow, mul_one,
    Finset.prod_range_zero, Nat.cast_zero, sub_zero, one_mul]

private theorem abs_one_add_firstTaylor_le_of_le_half (p t : ℝ) (ht : |t| ≤ 1 / 2) :
    |(1 + t) ^ (p - 1) - 1 - (p - 1) * t| ≤
      (|p - 1| * |p - 2| * max ((1 / 2 : ℝ) ^ (p - 3)) ((3 / 2 : ℝ) ^ (p - 3)) / 2) *
        |t| ^ 2 := by
  have h0 := abs_one_add_rpow_taylor_le_of_le_half 1 p t ht
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.prod_range_succ, Finset.prod_empty, Nat.cast_zero, Nat.cast_one, sub_zero,
    one_mul] at h0
  rw [show (1 + t) ^ (p - 1) -
      (t ^ 0 / (Nat.factorial 0 : ℝ) * 1 + t ^ 1 / (Nat.factorial 1 : ℝ) * (p - 1)) =
      (1 + t) ^ (p - 1) - 1 - (p - 1) * t by norm_num [Nat.factorial]; ring,
    abs_mul, show p - 1 - (1 : ℝ) = p - 2 by ring,
    show p - 1 - ((1 + 1 : ℕ) : ℝ) = p - 3 by push_cast; ring,
    show (Nat.factorial (1 + 1) : ℝ) = 2 by norm_num [Nat.factorial]] at h0
  exact h0

private theorem abs_one_add_secondTaylor_le_of_le_half (p t : ℝ) (ht : |t| ≤ 1 / 2) :
    |(1 + t) ^ (p - 1) - 1 - (p - 1) * t - ((p - 1) * (p - 2) / 2) * t ^ 2| ≤
      (|p - 1| * |p - 2| * |p - 3| * max ((1 / 2 : ℝ) ^ (p - 4)) ((3 / 2 : ℝ) ^ (p - 4)) / 6) *
        |t| ^ 3 := by
  have h0 := abs_one_add_rpow_taylor_le_of_le_half 2 p t ht
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.prod_range_succ, Finset.prod_empty, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    sub_zero, one_mul] at h0
  rw [show (1 + t) ^ (p - 1) -
      (t ^ 0 / (Nat.factorial 0 : ℝ) * 1 + t ^ 1 / (Nat.factorial 1 : ℝ) * (p - 1) +
        t ^ 2 / (Nat.factorial 2 : ℝ) * ((p - 1) * (p - 1 - 1))) =
      (1 + t) ^ (p - 1) - 1 - (p - 1) * t - ((p - 1) * (p - 2) / 2) * t ^ 2 by
        norm_num [Nat.factorial]; ring,
    show (p - 1) * (p - 1 - 1) * (p - 1 - 2) = (p - 1) * (p - 2) * (p - 3) by ring,
    abs_mul, abs_mul, show p - 1 - ((2 + 1 : ℕ) : ℝ) = p - 4 by push_cast; ring,
    show (Nat.factorial (2 + 1) : ℝ) = 6 by norm_num [Nat.factorial]] at h0
  exact h0

private theorem abs_one_add_thirdTaylor_le_of_le_half (p t : ℝ) (ht : |t| ≤ 1 / 2) :
    |(1 + t) ^ (p - 1) - 1 - (p - 1) * t - ((p - 1) * (p - 2) / 2) * t ^ 2 -
        ((p - 1) * (p - 2) * (p - 3) / 6) * t ^ 3| ≤
      (|p - 1| * |p - 2| * |p - 3| * |p - 4| *
        max ((1 / 2 : ℝ) ^ (p - 5)) ((3 / 2 : ℝ) ^ (p - 5)) / 24) * |t| ^ 4 := by
  have h0 := abs_one_add_rpow_taylor_le_of_le_half 3 p t ht
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.prod_range_succ, Finset.prod_empty, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    sub_zero, one_mul] at h0
  rw [show (1 + t) ^ (p - 1) -
      (t ^ 0 / (Nat.factorial 0 : ℝ) * 1 + t ^ 1 / (Nat.factorial 1 : ℝ) * (p - 1) +
        t ^ 2 / (Nat.factorial 2 : ℝ) * ((p - 1) * (p - 1 - 1)) +
        t ^ 3 / (Nat.factorial 3 : ℝ) * ((p - 1) * (p - 1 - 1) * (p - 1 - 2))) =
      (1 + t) ^ (p - 1) - 1 - (p - 1) * t - ((p - 1) * (p - 2) / 2) * t ^ 2 -
        ((p - 1) * (p - 2) * (p - 3) / 6) * t ^ 3 by norm_num [Nat.factorial]; ring,
    show (p - 1) * (p - 1 - 1) * (p - 1 - 2) * (p - 1 - 3) =
      (p - 1) * (p - 2) * (p - 3) * (p - 4) by ring,
    abs_mul, abs_mul, abs_mul, show p - 1 - ((3 + 1 : ℕ) : ℝ) = p - 5 by push_cast; ring,
    show (Nat.factorial (3 + 1) : ℝ) = 24 by norm_num [Nat.factorial]] at h0
  exact h0

private theorem abs_pLaplaceVec_real_eq {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |pLaplaceVec p x| = |x| ^ (p - 1) := by
  rw [pLaplaceVec_real_eq, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
  · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
  · rw [← Real.rpow_add_one hpos.ne']; ring_nf

private theorem pLaplaceVec_taylor1_factor {p a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b =
      pLaplaceVec p a * (pLaplaceVec p (1 + b / a) - 1 - (p - 1) * (b / a)) := by
  rw [pLaplaceVec_add_eq_mul_div ha b, pLaplaceVec_real_eq,
    show (p - 1) * |a| ^ (p - 2) * b = (|a| ^ (p - 2) * a) * ((p - 1) * (b / a)) by
      field_simp [ha]]
  ring

private theorem abs_rpow_sub_two_eq {p a : ℝ} (ha : a ≠ 0) :
    |a| ^ (p - 2) * (a ^ 2)⁻¹ = |a| ^ (p - 4) := by
  rw [← sq_abs a, ← Real.rpow_natCast |a| 2, ← Real.rpow_neg (abs_nonneg a),
    ← Real.rpow_add (abs_pos.mpr ha)]
  norm_num; ring_nf

private theorem pLaplaceVec_taylor2_factor {p a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b -
        ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * b ^ 2 =
      pLaplaceVec p a * (pLaplaceVec p (1 + b / a) - 1 - (p - 1) * (b / a) -
        ((p - 1) * (p - 2) / 2) * (b / a) ^ 2) := by
  have ha2 : |a| ^ (p - 2) * a * (b / a) ^ 2 = |a| ^ (p - 4) * a * b ^ 2 := by
    rw [show |a| ^ (p - 2) * a * (b / a) ^ 2 = (|a| ^ (p - 2) * (a ^ 2)⁻¹) * (a * b ^ 2) by
      field_simp [ha], abs_rpow_sub_two_eq ha]; ring
  rw [show pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b -
      ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * b ^ 2 =
    (pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b) -
      ((p - 1) * (p - 2) / 2) * (|a| ^ (p - 4) * a * b ^ 2) by ring,
    pLaplaceVec_taylor1_factor ha b, ← ha2, pLaplaceVec_real_eq]
  ring

private theorem pLaplaceVec_taylor3_factor {p a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b -
        ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * b ^ 2 -
        ((p - 1) * (p - 2) * (p - 3) / 6) * |a| ^ (p - 4) * b ^ 3 =
      pLaplaceVec p a * (pLaplaceVec p (1 + b / a) - 1 - (p - 1) * (b / a) -
        ((p - 1) * (p - 2) / 2) * (b / a) ^ 2 -
        ((p - 1) * (p - 2) * (p - 3) / 6) * (b / a) ^ 3) := by
  have ha3 : |a| ^ (p - 2) * a * (b / a) ^ 3 = |a| ^ (p - 4) * b ^ 3 := by
    rw [show |a| ^ (p - 2) * a * (b / a) ^ 3 = (|a| ^ (p - 2) * (a ^ 2)⁻¹) * b ^ 3 by
      field_simp [ha], abs_rpow_sub_two_eq ha]
  rw [show pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b -
      ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * b ^ 2 -
      ((p - 1) * (p - 2) * (p - 3) / 6) * |a| ^ (p - 4) * b ^ 3 =
    (pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b -
      ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * b ^ 2) -
      ((p - 1) * (p - 2) * (p - 3) / 6) * (|a| ^ (p - 4) * b ^ 3) by ring,
    pLaplaceVec_taylor2_factor ha b, ← ha3, pLaplaceVec_real_eq]
  ring

private theorem scale_rpow_div {a b p γ : ℝ} (ha : a ≠ 0) :
    |a| ^ (p - 1) * |b / a| ^ γ = |a| ^ (p - 1 - γ) * |b| ^ γ := by
  rw [abs_div, Real.div_rpow (abs_nonneg b) (abs_nonneg a), div_eq_mul_inv,
    ← Real.rpow_neg (abs_nonneg a), mul_left_comm, ← Real.rpow_add (abs_pos.mpr ha),
    show p - 1 + -γ = p - 1 - γ by ring]; ring

private theorem large_t_rpow_bounds {p γ t : ℝ} (hp : 1 < p) (hpγ : p - 1 ≤ γ)
    (ht : 1 / 2 < |t|) :
    (1 : ℝ) ≤ 2 ^ γ * |t| ^ γ ∧
      (∀ k : ℕ, (k : ℝ) ≤ γ → |t| ^ k ≤ 2 ^ (γ - k) * |t| ^ γ) ∧
      |1 + t| ^ (p - 1) ≤ 3 ^ γ * |t| ^ γ := by
  have h2t : 1 ≤ 2 * |t| := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg t)] using
      Real.rpow_le_rpow (by norm_num) h2t (by linarith)
  · intro k hk
    calc |t| ^ k = 1 * |t| ^ k := (one_mul _).symm
      _ ≤ (2 * |t|) ^ (γ - k) * |t| ^ k :=
        mul_le_mul_of_nonneg_right (Real.one_le_rpow h2t (by linarith)) (by positivity)
      _ = 2 ^ (γ - k) * (|t| ^ (γ - k) * |t| ^ (k : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (abs_nonneg t)]; norm_cast; ring
      _ = 2 ^ (γ - k) * |t| ^ γ := by
        rw [← Real.rpow_add (lt_trans (by norm_num) ht), sub_add_cancel]
  · have h1t : |1 + t| ≤ 3 * |t| := (abs_add_le (1 : ℝ) t).trans (by rw [abs_one]; linarith)
    calc |1 + t| ^ (p - 1) ≤ (3 * |t|) ^ (p - 1) :=
          Real.rpow_le_rpow (abs_nonneg _) h1t (by linarith)
      _ ≤ (3 * |t|) ^ γ := Real.rpow_le_rpow_of_exponent_le (by linarith) hpγ
      _ = 3 ^ γ * |t| ^ γ := Real.mul_rpow (by norm_num) (abs_nonneg t)

private theorem abs_pow_le_rpow_of_le_one {t : ℝ} {n : ℕ} (hn : n ≠ 0) {γ : ℝ}
    (hγ0 : 0 < γ) (ht : |t| ≤ 1) (hγn : γ ≤ n) : |t| ^ n ≤ |t| ^ γ := by
  rw [← Real.rpow_natCast |t| n]
  rcases eq_or_lt_of_le (abs_nonneg t) with ht0 | ht0
  · rw [← ht0, Real.zero_rpow (Nat.cast_ne_zero.mpr hn), Real.zero_rpow hγ0.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge ht0 ht hγn

private theorem abs_pLaplaceVec_firstTaylor_scale {p γ : ℝ} (hp : 1 < p)
    (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ 2) (hpγ : p - 1 ≤ γ) :
    ∃ C > 0, ∀ a b : ℝ, a ≠ 0 →
      |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b| ≤
        C * |a| ^ (p - 1 - γ) * |b| ^ γ := by
  let C₁ := |p - 1| * |p - 2| * max ((1 / 2 : ℝ) ^ (p - 3)) ((3 / 2 : ℝ) ^ (p - 3)) / 2
  let C₂ := (3 : ℝ) ^ γ + 2 ^ γ + |p - 1| * 2 ^ (γ - 1)
  refine ⟨max C₁ C₂ + 1, by positivity, fun a b ha ↦ ?_⟩
  set t := b / a
  have h1d : |pLaplaceVec p (1 + t) - 1 - (p - 1) * t| ≤ (max C₁ C₂ + 1) * |t| ^ γ := by
    by_cases ht : |t| ≤ 1 / 2
    · rw [pLaplaceVec_real_of_nonneg hp (by linarith [(abs_le.mp ht).1] : 0 ≤ 1 + t)]
      exact (abs_one_add_firstTaylor_le_of_le_half p t ht).trans
        (mul_le_mul ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
          (abs_pow_le_rpow_of_le_one (n := 2) (by norm_num) (by linarith) (by linarith)
            (by norm_num; exact hγ2)) (by positivity) (by positivity))
    · obtain ⟨h1_le, hk_le, h1t_le⟩ := large_t_rpow_bounds hp hpγ (not_le.mp ht)
      have ht_le : |t| ≤ 2 ^ (γ - 1) * |t| ^ γ := by simpa using hk_le 1 (by simpa using hγ1)
      have htri : |pLaplaceVec p (1 + t) - 1 - (p - 1) * t| ≤
          |1 + t| ^ (p - 1) + 1 + |p - 1| * |t| := by
        calc |pLaplaceVec p (1 + t) - 1 - (p - 1) * t|
            ≤ |pLaplaceVec p (1 + t) - 1| + |(p - 1) * t| := abs_sub _ _
          _ ≤ (|pLaplaceVec p (1 + t)| + |1|) + |p - 1| * |t| := by
            rw [abs_mul]; gcongr; exact abs_sub _ _
          _ = |1 + t| ^ (p - 1) + 1 + |p - 1| * |t| := by rw [abs_pLaplaceVec_real_eq hp]; norm_num
      calc |pLaplaceVec p (1 + t) - 1 - (p - 1) * t|
          ≤ |1 + t| ^ (p - 1) + 1 + |p - 1| * |t| := htri
        _ ≤ 3 ^ γ * |t| ^ γ + 2 ^ γ * |t| ^ γ + |p - 1| * (2 ^ (γ - 1) * |t| ^ γ) := by gcongr
        _ = C₂ * |t| ^ γ := by dsimp only [C₂]; ring
        _ ≤ (max C₁ C₂ + 1) * |t| ^ γ := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
  rw [pLaplaceVec_taylor1_factor ha b, abs_mul, abs_pLaplaceVec_real_eq hp]
  calc |a| ^ (p - 1) * |pLaplaceVec p (1 + t) - 1 - (p - 1) * t|
      ≤ |a| ^ (p - 1) * ((max C₁ C₂ + 1) * |t| ^ γ) := by gcongr
    _ = (max C₁ C₂ + 1) * |a| ^ (p - 1 - γ) * |b| ^ γ := by
      rw [mul_left_comm, mul_assoc, scale_rpow_div ha]

private theorem abs_pLaplaceVec_secondTaylor_scale {p γ : ℝ} (hp : 1 < p)
    (hγ1 : 2 ≤ γ) (hγ2 : γ ≤ 3) (hpγ : p - 1 ≤ γ) :
    ∃ C > 0, ∀ a b : ℝ, a ≠ 0 →
      |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b -
          ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * b ^ 2| ≤
        C * |a| ^ (p - 1 - γ) * |b| ^ γ := by
  let C₁ := |p - 1| * |p - 2| * |p - 3| * max ((1 / 2 : ℝ) ^ (p - 4)) ((3 / 2 : ℝ) ^ (p - 4)) / 6
  let C₂ := (3 : ℝ) ^ γ + 2 ^ γ + |p - 1| * 2 ^ (γ - 1) + |(p - 1) * (p - 2) / 2| * 2 ^ (γ - 2)
  refine ⟨max C₁ C₂ + 1, by positivity, fun a b ha ↦ ?_⟩
  set t := b / a
  have h1d :
      |pLaplaceVec p (1 + t) - 1 - (p - 1) * t - ((p - 1) * (p - 2) / 2) * t ^ 2| ≤
        (max C₁ C₂ + 1) * |t| ^ γ := by
    by_cases ht : |t| ≤ 1 / 2
    · rw [pLaplaceVec_real_of_nonneg hp (by linarith [(abs_le.mp ht).1] : 0 ≤ 1 + t)]
      exact (abs_one_add_secondTaylor_le_of_le_half p t ht).trans
        (mul_le_mul ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
          (abs_pow_le_rpow_of_le_one (n := 3) (by norm_num) (by linarith) (by linarith)
            (by norm_num; exact hγ2)) (by positivity) (by positivity))
    · obtain ⟨h1_le, hk_le, h1t_le⟩ := large_t_rpow_bounds hp hpγ (not_le.mp ht)
      have ht_le : |t| ≤ 2 ^ (γ - 1) * |t| ^ γ := by simpa using hk_le 1 (by norm_num; linarith)
      have ht2_le : |t| ^ 2 ≤ 2 ^ (γ - 2) * |t| ^ γ := by
        simpa using hk_le 2 (by norm_num; exact hγ1)
      have htri : |pLaplaceVec p (1 + t) - 1 - (p - 1) * t - ((p - 1) * (p - 2) / 2) * t ^ 2| ≤
          |1 + t| ^ (p - 1) + 1 + |p - 1| * |t| + |(p - 1) * (p - 2) / 2| * |t| ^ 2 := by
        calc |pLaplaceVec p (1 + t) - 1 - (p - 1) * t - ((p - 1) * (p - 2) / 2) * t ^ 2|
            ≤ |pLaplaceVec p (1 + t) - 1 - (p - 1) * t| + |((p - 1) * (p - 2) / 2) * t ^ 2| :=
              abs_sub _ _
          _ ≤ (|pLaplaceVec p (1 + t) - 1| + |(p - 1) * t|) +
                |(p - 1) * (p - 2) / 2| * |t| ^ 2 := by
              rw [abs_mul, abs_pow]; gcongr; exact abs_sub _ _
          _ ≤ ((|pLaplaceVec p (1 + t)| + |1|) + |p - 1| * |t|) +
                |(p - 1) * (p - 2) / 2| * |t| ^ 2 := by rw [abs_mul]; gcongr; exact abs_sub _ _
          _ = |1 + t| ^ (p - 1) + 1 + |p - 1| * |t| + |(p - 1) * (p - 2) / 2| * |t| ^ 2 := by
            rw [abs_pLaplaceVec_real_eq hp]; norm_num
      calc |pLaplaceVec p (1 + t) - 1 - (p - 1) * t - ((p - 1) * (p - 2) / 2) * t ^ 2|
          ≤ |1 + t| ^ (p - 1) + 1 + |p - 1| * |t| + |(p - 1) * (p - 2) / 2| * |t| ^ 2 := htri
        _ ≤ 3 ^ γ * |t| ^ γ + 2 ^ γ * |t| ^ γ + |p - 1| * (2 ^ (γ - 1) * |t| ^ γ) +
              |(p - 1) * (p - 2) / 2| * (2 ^ (γ - 2) * |t| ^ γ) := by gcongr
        _ = C₂ * |t| ^ γ := by dsimp only [C₂]; ring
        _ ≤ (max C₁ C₂ + 1) * |t| ^ γ := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
  rw [pLaplaceVec_taylor2_factor ha b, abs_mul, abs_pLaplaceVec_real_eq hp]
  calc |a| ^ (p - 1) *
          |pLaplaceVec p (1 + t) - 1 - (p - 1) * t - ((p - 1) * (p - 2) / 2) * t ^ 2|
      ≤ |a| ^ (p - 1) * ((max C₁ C₂ + 1) * |t| ^ γ) := by gcongr
    _ = (max C₁ C₂ + 1) * |a| ^ (p - 1 - γ) * |b| ^ γ := by
      rw [mul_left_comm, mul_assoc, scale_rpow_div ha]

/-- Global first-order Taylor remainder bound for `pLaplaceVec p` when `2 ≤ p ≤ 3`. -/
theorem abs_pLaplaceVec_firstTaylor_le_of_two_le_three {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ C > 0, ∀ a b : ℝ,
      |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b| ≤
        C * |b| ^ (p - 1) := by
  obtain ⟨C, _, hC⟩ := abs_pLaplaceVec_firstTaylor_scale (p := p) (γ := p - 1)
    (by linarith) (by linarith) (by linarith) le_rfl
  refine ⟨max C 1, by positivity, fun a b ↦ ?_⟩
  by_cases ha : a = 0
  · subst ha; by_cases hp2eq : p = 2
    · subst hp2eq; rw [pLaplaceVec_real_eq, pLaplaceVec_zero]; norm_num
    · simp only [zero_add, pLaplaceVec_zero, sub_zero, abs_zero,
        Real.zero_rpow (sub_ne_zero.mpr hp2eq), zero_mul, mul_zero]
      rw [abs_pLaplaceVec_real_eq (by linarith)]
      exact le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg b) _) (le_max_right _ _)
  · simpa using (hC a b ha).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (abs_nonneg b) _))

/-- Global second-order Taylor remainder bound for `pLaplaceVec p` when `3 ≤ p ≤ 4`. -/
theorem abs_pLaplaceVec_secondTaylor_le_of_three_le_four {p : ℝ} (hp3 : 3 ≤ p) (hp4 : p ≤ 4) :
    ∃ C > 0, ∀ a b : ℝ,
      |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b -
          ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * b ^ 2| ≤
        C * |b| ^ (p - 1) := by
  obtain ⟨C, _, hC⟩ := abs_pLaplaceVec_secondTaylor_scale (p := p) (γ := p - 1)
    (by linarith) (by linarith) (by linarith) le_rfl
  refine ⟨max C 1, by positivity, fun a b ↦ ?_⟩
  by_cases ha : a = 0
  · subst ha
    simp only [zero_add, pLaplaceVec_zero, sub_zero, abs_zero,
      Real.zero_rpow (by linarith : p - 2 ≠ 0), zero_mul, mul_zero]
    rw [abs_pLaplaceVec_real_eq (by linarith)]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg b) _) (le_max_right _ _)
  · simpa using (hC a b ha).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (abs_nonneg b) _))

/-- Homogeneous `(1 + β)`-order Taylor bound for `1 < p < 2` and `0 < β < p - 1` (`a ≠ 0`). -/
theorem abs_pLaplaceVec_homog_firstTaylor_le {p β : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hβ0 : 0 < β) (hβ1 : β < p - 1) :
    ∃ C > 0, ∀ a b : ℝ, a ≠ 0 →
      |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b| ≤
        C * |a| ^ (p - 2 - β) * |b| ^ (1 + β) := by
  obtain ⟨C, hC_pos, hC⟩ := abs_pLaplaceVec_firstTaylor_scale (p := p) (γ := 1 + β)
    hp1 (by linarith) (by linarith) (by linarith)
  exact ⟨C, hC_pos, fun a b ha ↦ by
    simpa [show p - 1 - (1 + β) = p - 2 - β by ring] using hC a b ha⟩

/-- Homogeneous `(2 + β)`-order Taylor bound for `2 < p < 3` and `0 < β < p - 2` (`a ≠ 0`). -/
theorem abs_pLaplaceVec_homog_secondTaylor_le {p β : ℝ} (hp2 : 2 < p) (hp3 : p < 3)
    (hβ0 : 0 < β) (hβ2 : β < p - 2) :
    ∃ C > 0, ∀ a b : ℝ, a ≠ 0 →
      |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b -
          ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * b ^ 2| ≤
        C * |a| ^ (p - 3 - β) * |b| ^ (2 + β) := by
  obtain ⟨C, hC_pos, hC⟩ := abs_pLaplaceVec_secondTaylor_scale (p := p) (γ := 2 + β)
    (one_lt_two.trans hp2) (by linarith) (by linarith) (by linarith)
  exact ⟨C, hC_pos, fun a b ha ↦ by
    simpa [show p - 1 - (2 + β) = p - 3 - β by ring] using hC a b ha⟩

private theorem abs_div_le_half {a b : ℝ} (ha : a ≠ 0) (hba : |b| ≤ |a| / 2) : |b / a| ≤ 1 / 2 := by
  rw [abs_div]; exact (div_le_div_of_nonneg_right hba (abs_nonneg a)).trans_eq
    (by field_simp [abs_ne_zero.mpr ha])

/-- Cone second-order Taylor remainder bound for `1 < p` (`a ≠ 0`, `|b| ≤ |a| / 2`). -/
theorem abs_pLaplaceVec_cone_secondTaylor_le {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ a b : ℝ, a ≠ 0 → |b| ≤ |a| / 2 →
      |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b -
          ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * b ^ 2| ≤
        C * |a| ^ (p - 4) * |b| ^ 3 := by
  let C := |p - 1| * |p - 2| * |p - 3| * max ((1 / 2 : ℝ) ^ (p - 4)) ((3 / 2 : ℝ) ^ (p - 4)) / 6 + 1
  refine ⟨C, by positivity, fun a b ha hba ↦ ?_⟩
  set t := b / a; have ht := abs_div_le_half ha hba
  have h0' : |pLaplaceVec p (1 + t) - 1 - (p - 1) * t - ((p - 1) * (p - 2) / 2) * t ^ 2| ≤
      C * |t| ^ 3 := by
    rw [pLaplaceVec_real_of_nonneg hp (by linarith [(abs_le.mp ht).1] : 0 ≤ 1 + t)]
    exact (abs_one_add_secondTaylor_le_of_le_half p t ht).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity))
  rw [pLaplaceVec_taylor2_factor ha b, abs_mul, abs_pLaplaceVec_real_eq hp]
  calc |a| ^ (p - 1) *
          |pLaplaceVec p (1 + t) - 1 - (p - 1) * t - ((p - 1) * (p - 2) / 2) * t ^ 2|
      ≤ |a| ^ (p - 1) * (C * |t| ^ 3) := by gcongr
    _ = C * (|a| ^ (p - 1) * |b / a| ^ (3 : ℝ)) := by norm_cast; ring
    _ = C * |a| ^ (p - 4) * |b| ^ 3 := by
      rw [scale_rpow_div ha, show p - 1 - 3 = p - 4 by ring]; norm_cast; ring

/-- Cone third-order Taylor remainder bound for `1 < p` (`a ≠ 0`, `|b| ≤ |a| / 2`). -/
theorem abs_pLaplaceVec_cone_thirdTaylor_le {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ a b : ℝ, a ≠ 0 → |b| ≤ |a| / 2 →
      |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b -
          ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * b ^ 2 -
          ((p - 1) * (p - 2) * (p - 3) / 6) * |a| ^ (p - 4) * b ^ 3| ≤
        C * |a| ^ (p - 5) * |b| ^ 4 := by
  let C := |p - 1| * |p - 2| * |p - 3| * |p - 4| *
    max ((1 / 2 : ℝ) ^ (p - 5)) ((3 / 2 : ℝ) ^ (p - 5)) / 24 + 1
  refine ⟨C, by positivity, fun a b ha hba ↦ ?_⟩
  set t := b / a; have ht := abs_div_le_half ha hba
  have h0' : |pLaplaceVec p (1 + t) - 1 - (p - 1) * t - ((p - 1) * (p - 2) / 2) * t ^ 2 -
      ((p - 1) * (p - 2) * (p - 3) / 6) * t ^ 3| ≤ C * |t| ^ 4 := by
    rw [pLaplaceVec_real_of_nonneg hp (by linarith [(abs_le.mp ht).1] : 0 ≤ 1 + t)]
    exact (abs_one_add_thirdTaylor_le_of_le_half p t ht).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity))
  rw [pLaplaceVec_taylor3_factor ha b, abs_mul, abs_pLaplaceVec_real_eq hp]
  calc |a| ^ (p - 1) * |pLaplaceVec p (1 + t) - 1 - (p - 1) * t -
          ((p - 1) * (p - 2) / 2) * t ^ 2 - ((p - 1) * (p - 2) * (p - 3) / 6) * t ^ 3|
      ≤ |a| ^ (p - 1) * (C * |t| ^ 4) := by gcongr
    _ = C * (|a| ^ (p - 1) * |b / a| ^ (4 : ℝ)) := by norm_cast; ring
    _ = C * |a| ^ (p - 5) * |b| ^ 4 := by
      rw [scale_rpow_div ha, show p - 1 - 4 = p - 5 by ring]; norm_cast; ring

/-- Symmetric-pair corollary for `2 ≤ p ≤ 3`. -/
theorem abs_pLaplaceVec_symmPair_le_of_two_le_three {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ C > 0, ∀ a B c e₁ e₂ : ℝ,
      |(pLaplaceVec p (a + (B + c + e₁)) + pLaplaceVec p (-a + (B - c + e₂))) -
          (p - 1) * |a| ^ (p - 2) * (2 * B)| ≤
        (p - 1) * |a| ^ (p - 2) * (|e₁| + |e₂|) +
          C * (|B + c + e₁| ^ (p - 1) + |B - c + e₂| ^ (p - 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := abs_pLaplaceVec_firstTaylor_le_of_two_le_three hp2 hp3
  refine ⟨C, hC_pos, fun a B c e₁ e₂ ↦ ?_⟩
  set b₁ := B + c + e₁; set b₂ := B - c + e₂
  have h1 := hC a b₁; have h2 := hC (-a) b₂; rw [abs_neg] at h2
  set Q₁ := pLaplaceVec p (a + b₁) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b₁
  set Q₂ := pLaplaceVec p (-a + b₂) - pLaplaceVec p (-a) - (p - 1) * |a| ^ (p - 2) * b₂
  have hid :
      (pLaplaceVec p (a + b₁) + pLaplaceVec p (-a + b₂)) - (p - 1) * |a| ^ (p - 2) * (2 * B) =
      (p - 1) * |a| ^ (p - 2) * (e₁ + e₂) + (Q₁ + Q₂) := by
    have hb : b₁ + b₂ - 2 * B = e₁ + e₂ := by dsimp only [b₁, b₂]; ring
    dsimp only [Q₁, Q₂]; rw [pLaplaceVec_neg]; linarith [hb]
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_pSub_one_rpow_mul_add (a := a) (e₁ := e₁) (e₂ := e₂) (by linarith : 1 ≤ p))
    ((abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))))

/-- Symmetric-pair corollary for `3 ≤ p ≤ 4`. -/
theorem abs_pLaplaceVec_symmPair_le_of_three_le_four {p : ℝ} (hp3 : 3 ≤ p) (hp4 : p ≤ 4) :
    ∃ C > 0, ∀ a B c e₁ e₂ : ℝ,
      |(pLaplaceVec p (a + (B + c + e₁)) + pLaplaceVec p (-a + (B - c + e₂))) -
          (p - 1) * |a| ^ (p - 2) * (2 * B)| ≤
        (p - 1) * |a| ^ (p - 2) * (|e₁| + |e₂|) +
          ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * |a| *
            |2 * B + e₁ + e₂| * |2 * c + e₁ - e₂| +
          C * (|B + c + e₁| ^ (p - 1) + |B - c + e₂| ^ (p - 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := abs_pLaplaceVec_secondTaylor_le_of_three_le_four hp3 hp4
  exact ⟨C, hC_pos, fun a B c e₁ e₂ ↦ by
    simpa [mul_add, mul_assoc] using
      abs_pLaplaceVec_symmPair_of_secondTaylor (by linarith) hC a B c e₁ e₂⟩
end ScalarPLaplace

/-! ### Section 4: Positive and Negative Witnesses for `IsBoundedContDiffOn` -/
section Witnesses
/-- Positive `[Nontrivial]` witness: the identity on `ball (0 : ℝ) 1` belongs to `C_b^1`. -/
theorem isBoundedContDiffOn_id_ball :
    IsBoundedContDiffOn 1 (Metric.ball (0 : ℝ) 1) (id : ℝ → ℝ) := by
  refine ⟨contDiffOn_id, fun j hj ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · refine ⟨1, ?_⟩; rintro _ ⟨z, hz, rfl⟩
    exact (by simpa [iteratedFDeriv_zero_eq_comp, mem_ball, dist_zero_right] using hz :
      ‖iteratedFDeriv ℝ 0 (id : ℝ → ℝ) z‖ < 1).le
  · refine ⟨1, ?_⟩; rintro _ ⟨z, _, rfl⟩
    simp [norm_iteratedFDeriv_one, fderiv_id]

/-- Negative witness: the identity on `Set.univ : Set ℝ` fails `IsBoundedContDiffOn 0`. -/
theorem not_isBoundedContDiffOn_id_univ :
    ¬ IsBoundedContDiffOn 0 (Set.univ : Set ℝ) (id : ℝ → ℝ) := by
  intro h; obtain ⟨M, hM⟩ := h.bddAbove le_rfl
  have hle := hM ⟨max M 0 + 1, Set.mem_univ _, rfl⟩
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map,
    Real.norm_eq_abs, id_eq] at hle
  linarith [le_max_left M 0, le_abs_self (max M 0 + 1)]

/-- Negative witness on a bounded ball: `|·|` fails `IsBoundedContDiffOn 1 (ball 0 1)`. -/
theorem not_isBoundedContDiffOn_abs_ball :
    ¬ IsBoundedContDiffOn 1 (Metric.ball (0 : ℝ) 1) (abs : ℝ → ℝ) := by
  intro h
  have hd : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
    (h.contDiffOn.differentiableOn (by norm_num)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hr : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr (fun x hx ↦ abs_of_nonneg hx) (by simp)
  have hl : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Set.Iic 0) 0 :=
    ((hasDerivWithinAt_id (0 : ℝ) (Set.Iic 0)).neg).congr (fun x hx ↦ abs_of_nonpos hx) (by simp)
  have h1 := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  have h2 := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)
  rw [hr.derivWithin (uniqueDiffWithinAt_Ici 0)] at h1
  rw [hl.derivWithin (uniqueDiffWithinAt_Iic 0)] at h2; linarith
end Witnesses
end Papers.arxiv_2303_02502
end
