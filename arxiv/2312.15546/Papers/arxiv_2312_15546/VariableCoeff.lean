module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Tadmor, "Runge-Kutta methods are
   stable", arXiv:2312.15546v1, https://arxiv.org/abs/2312.15546. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15546.PeriodicConstant

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Variable-Coefficient Periodic Stencils and Discrete Sharp Gårding Stability

Formalizes Section 5.2 (`Tadmor_RK_is_stable_2023-12-24_.tex`, lines 1157–1223) of
`arXiv:2312.15546v1` (*Runge-Kutta methods are stable*, Eitan Tadmor, 2023) under standard Lean
axioms: `varCoeffStencilOp` (`\label{eq:variable-coeff}`), `varCoeffSymbol`, uniform discrete
sharp Gårding inequality `re_varCoeffStencilOp_le_sharpGarding` (`\label{eq:Garding}`),
Proposition 5.7 (`variableCoeff_rk_stability`, `variableCoeff_rk_stability_of_numericalRadius`,
`\label{prop:variable}`), and counterexamples to literal Eq. (5.9)
(`literal_local_stencil_stray_dx_counterexample`) and literal Eq. (5.11)
(`prop57_missing_dt_in_statement_counterexample`, `prop57_missing_dt_rk3_counterexample`).

## Source correspondence & formalization notes
- `Tadmor_RK_is_stable_2023-12-24_.tex`, lines 1157–1223 (`\label{sec:periodic-var}` through
  `\label{eq:CFL-negative-QxE}`).
- **Eq. (5.9) discrepancy** (line 1172): stray $\Delta x = 1/N$ factor in locality condition.
- **Eq. (5.11) discrepancy** (line 1207): omitted $\Delta t$ factor inside $\mathcal{P}_s(\cdot)$.
-/

public section

noncomputable section

open Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Pointwise
open scoped Polynomial Fin.IntCast Fin.NatCast

namespace Papers.arxiv_2312_15546

/-! ### Variable-Coefficient Periodic Stencil and Symbol (`\label{eq:variable-coeff}`) -/

/-- Uniform periodic grid point $x_i = i / N \in [0, 1)$ for $i \in \mathrm{Fin}\,N$. -/
def periodicGridPoint (N : ℕ) (i : Fin N) : ℝ := (i : ℝ) / (N : ℝ)
theorem periodicGridPoint_def (N : ℕ) :
    periodicGridPoint N = fun i : Fin N ↦ (i : ℝ) / (N : ℝ) := by rfl
@[simp, grind =] theorem periodicGridPoint_apply (N : ℕ) (i : Fin N) :
    periodicGridPoint N i = (i : ℝ) / (N : ℝ) := by rfl

/-- Variable-coefficient periodic finite-difference operator
$Q(x, \mathbb{E}_N) = N \sum_{\alpha \in S} \mathrm{diag}(q_\alpha(x_i)) \mathbb{E}_N^\alpha$
(`\label{eq:variable-coeff}`). -/
def varCoeffStencilOp (N : ℕ) [NeZero N] (S : Finset ℤ) (q : ℤ → ℝ → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (N : ℂ) • ∑ α ∈ S,
    Matrix.diagonal (fun i ↦ q α (periodicGridPoint N i)) * periodicShiftPow N α
theorem varCoeffStencilOp_def (N : ℕ) [NeZero N] (S : Finset ℤ) (q : ℤ → ℝ → ℂ) :
    varCoeffStencilOp N S q = (N : ℂ) • ∑ α ∈ S,
      Matrix.diagonal (fun i ↦ q α (periodicGridPoint N i)) * periodicShiftPow N α := by rfl

/-- Formal spatial symbol
$\widehat{Q}(x, \xi) = N \sum_{\alpha \in S} q_\alpha(x) e^{i \alpha \xi}$
associated with `varCoeffStencilOp`. -/
def varCoeffSymbol (N : ℕ) (S : Finset ℤ) (q : ℤ → ℝ → ℂ) (x ξ : ℝ) : ℂ :=
  (N : ℂ) * ∑ α ∈ S, q α x * Complex.exp (Complex.I * (α : ℂ) * (ξ : ℂ))
theorem varCoeffSymbol_def (N : ℕ) (S : Finset ℤ) (q : ℤ → ℝ → ℂ) (x ξ : ℝ) :
    varCoeffSymbol N S q x ξ =
      (N : ℂ) * ∑ α ∈ S, q α x * Complex.exp (Complex.I * (α : ℂ) * (ξ : ℂ)) := by rfl

/-- For spatially constant coefficients $q_\alpha(x) \equiv c_\alpha$, `varCoeffStencilOp`
coincides with `periodicStencilOp` at $\Delta x = 1/N$. -/
theorem varCoeffStencilOp_eq_frozen_at (N : ℕ) [NeZero N] (S : Finset ℤ) (c : ℤ → ℂ) :
    varCoeffStencilOp N S (fun α _ ↦ c α) = periodicStencilOp N ((N : ℝ)⁻¹) S c := by
  rw [varCoeffStencilOp_def, periodicStencilOp_def, Complex.ofReal_inv, inv_inv,
    Complex.ofReal_natCast]; congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_; ext i j; simp [Matrix.diagonal_mul]

/-- Explicit sharp Gårding semi-boundedness constant
$\eta = \sum_{\alpha \in S} \bigl(7 \alpha^2 M_{0,\alpha} +
\max(4, |\alpha|/2) M_{1,\alpha} + \tfrac{1}{2} M_{2,\alpha}\bigr)$. -/
def sharpGardingBound (S : Finset ℤ) (M0 M1 M2 : ℤ → ℝ) : ℝ :=
  ∑ α ∈ S, (7 * ((α : ℝ) ^ 2) * M0 α + max 4 (|(α : ℝ)| / 2) * M1 α + (1 / 2 : ℝ) * M2 α)
theorem sharpGardingBound_def (S : Finset ℤ) (M0 M1 M2 : ℤ → ℝ) :
    sharpGardingBound S M0 M1 M2 = ∑ α ∈ S, (7 * ((α : ℝ) ^ 2) * M0 α +
      max 4 (|(α : ℝ)| / 2) * M1 α + (1 / 2 : ℝ) * M2 α) := by rfl
theorem sharpGardingBound_nonneg {S : Finset ℤ} {M0 M1 M2 : ℤ → ℝ}
    (h0 : ∀ α ∈ S, 0 ≤ M0 α) (h1 : ∀ α ∈ S, 0 ≤ M1 α) (h2 : ∀ α ∈ S, 0 ≤ M2 α) :
    0 ≤ sharpGardingBound S M0 M1 M2 := by
  rw [sharpGardingBound_def]; refine Finset.sum_nonneg fun α hα ↦ ?_
  have := h0 α hα; have := h1 α hα; have := h2 α hα
  have : (0 : ℝ) ≤ max 4 (|(α : ℝ)| / 2) := le_max_of_le_left (by norm_num); positivity

/-! ### Discrete Lax–Nirenberg Sharp Gårding Inequality (`\label{eq:Garding}`) -/

private lemma fin_intCast_add {N : ℕ} [NeZero N] (a b : ℤ) : ((a + b : ℤ) : Fin N) =
    (a : Fin N) + (b : Fin N) := open scoped Fin.CommRing in Int.cast_add a b
private lemma fin_intCast_sub {N : ℕ} [NeZero N] (a b : ℤ) : ((a - b : ℤ) : Fin N) =
    (a : Fin N) - (b : Fin N) := open scoped Fin.CommRing in Int.cast_sub a b
private lemma fin_intCast_neg {N : ℕ} [NeZero N] (a : ℤ) :
    ((-a : ℤ) : Fin N) = -(a : Fin N) := open scoped Fin.CommRing in Int.cast_neg a

private lemma varCoeffSymbol_frozen_eq (N : ℕ) (S : Finset ℤ) (q : ℤ → ℝ → ℂ)
    (x ξ : ℝ) : varCoeffSymbol N S q x ξ = periodicStencilSymbol ((N : ℝ)⁻¹) S (q · x) ξ := by
  rw [varCoeffSymbol_def, periodicStencilSymbol_def, Complex.ofReal_inv, inv_inv,
    Complex.ofReal_natCast]
private lemma re_inner_le_of_semiBounded {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {B : ℝ}
    (hA : Aᴴ * 1 + 1 * A ≤ (2 * B : ℝ) • 1) (u : EuclideanSpace ℂ (Fin N)) :
    (⟪u, A.toEuclideanLin u⟫_ℂ).re ≤ B * ‖u‖ ^ 2 := by
  have h1 := re_weightedInner_le_of_le hA u
  have h2 := re_weightedInner_self_apply_eq
    (Matrix.PosDef.one (n := Fin N) (R := ℂ)).isHermitian A u
  have hrhs : (weightedInner ((2 * B : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ)) u u).re =
      2 * B * ‖u‖ ^ 2 := by
    rw [show ((2 * B : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ)) = ((2 * B : ℝ) : ℂ) • 1 by
      ext a b; simp [Complex.real_smul], weightedInner_apply, map_smul, LinearMap.smul_apply,
      toEuclideanLin, toLpLin_one, LinearMap.id_apply, inner_smul_right, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  simp only [one_mul, mul_one, weightedInner_one, RCLike.re_to_complex] at h1 h2 hrhs; linarith
private lemma re_inner_frozen_nonpos {N : ℕ} [NeZero N] {S : Finset ℤ} {q : ℤ → ℝ → ℂ}
    (hneg : ∀ x ξ : ℝ, (varCoeffSymbol N S q x ξ).re ≤ 0) (x : ℝ)
    (v : EuclideanSpace ℂ (Fin N)) :
    (⟪v, (periodicStencilOp N ((N : ℝ)⁻¹) S (q · x)).toEuclideanLin v⟫_ℂ).re ≤ 0 := by
  set Qx := periodicStencilOp N ((N : ℝ)⁻¹) S (q · x)
  have hw : ∀ z ∈ weightedNumericalRange (1 : Matrix (Fin N) (Fin N) ℂ) Qx, z.re ≤ 0 :=
    fun z hz ↦ by
      rw [weightedNumericalRange_one_periodicStencilOp_eq_convexHull] at hz
      refine (convex_halfSpace_le Complex.reLm.isLinear 0).convexHull_subset_iff.mpr ?_ hz
      rintro _ ⟨j, rfl⟩; change (periodicStencilSymbol ((N : ℝ)⁻¹) S (q · x) _).re ≤ 0
      rw [← varCoeffSymbol_frozen_eq]; exact hneg x _
  simpa using re_inner_le_of_semiBounded (B := 0) (by simpa using
    (weightedNegative_iff_re_weightedNumericalRange_nonpos (Matrix.PosDef.one) Qx).mpr hw) v
private lemma inner_varCoeffStencilOp_eq {N : ℕ} [NeZero N] (S : Finset ℤ) (q : ℤ → ℝ → ℂ)
    (u : EuclideanSpace ℂ (Fin N)) : ⟪u, (varCoeffStencilOp N S q).toEuclideanLin u⟫_ℂ =
      (N : ℂ) * ∑ α ∈ S, ∑ i : Fin N, q α (periodicGridPoint N i) * star (u i) *
        u (i + (α : Fin N)) := by
  have hrow : ∀ i : Fin N, ((varCoeffStencilOp N S q).toEuclideanLin u) i =
      (N : ℂ) * ∑ α ∈ S, q α (periodicGridPoint N i) * u (i + (α : Fin N)) := fun i ↦ by
    change ((varCoeffStencilOp N S q) *ᵥ u.ofLp) i = _
    rw [varCoeffStencilOp_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.sum_mulVec,
      Finset.sum_apply]; refine congrArg ((N : ℂ) * ·) (Finset.sum_congr rfl fun α _ ↦ ?_)
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single_of_mem (i + (α : Fin N)) (Finset.mem_univ _) fun j _ hj ↦ by
        simp [periodicShiftPow_apply, Pi.single_eq_of_ne (fun h : j - i = (α : Fin N) ↦
          hj (by rw [← h, add_sub_cancel]))]]; simp [periodicShiftPow_apply]
  rw [PiLp.inner_apply]; simp_rw [RCLike.inner_apply, ← RCLike.star_def, hrow, mul_assoc,
    ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact congrArg ((N : ℂ) * ·) (Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun _ _ ↦
    by ring)
private lemma inner_frozenStencilOp_eq {N : ℕ} [NeZero N] (S : Finset ℤ) (c : ℤ → ℂ)
    (v : EuclideanSpace ℂ (Fin N)) : ⟪v, (periodicStencilOp N ((N : ℝ)⁻¹) S c).toEuclideanLin
      v⟫_ℂ = (N : ℂ) * ∑ α ∈ S, ∑ i : Fin N, c α * star (v i) * v (i + (α : Fin N)) := by
  rw [← varCoeffStencilOp_eq_frozen_at]; exact inner_varCoeffStencilOp_eq S (fun α _ ↦ c α) v
private lemma sum_norm_mul_shift_le_norm_sq {N : ℕ} [NeZero N] (a : Fin N)
    (u : EuclideanSpace ℂ (Fin N)) : ∑ i : Fin N, ‖u i‖ * ‖u (i + a)‖ ≤ ‖u‖ ^ 2 := by
  have hshift : ∑ i : Fin N, ‖u (i + a)‖ ^ 2 = ∑ i : Fin N, ‖u i‖ ^ 2 :=
    Equiv.sum_comp (Equiv.addRight a) (fun i ↦ ‖u i‖ ^ 2)
  refine (Finset.sum_le_sum fun i _ ↦ (by nlinarith [sq_nonneg (‖u i‖ - ‖u (i + a)‖)] :
    ‖u i‖ * ‖u (i + a)‖ ≤ (‖u i‖ ^ 2 + ‖u (i + a)‖ ^ 2) / 2)).trans_eq ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, hshift, EuclideanSpace.norm_sq_eq]; ring
private lemma norm_sub_sub_deriv_le_of_contDiff_two {f : ℝ → ℂ} {M2 : ℝ} (hf : ContDiff ℝ 2 f)
    (hM2 : ∀ y : ℝ, ‖iteratedDeriv 2 f y‖ ≤ M2) (x₀ h : ℝ) :
    ‖f (x₀ + h) - f x₀ - h • deriv f x₀‖ ≤ (1 / 2 : ℝ) * h ^ 2 * M2 := by
  have hlip : ∀ y : ℝ, ‖deriv f (x₀ + y) - deriv f x₀‖ ≤ M2 * |y| := fun y ↦ by
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by decide) z)
        (fun z _ ↦ by rw [← iteratedDeriv_one, ← iteratedDeriv_succ']; exact hM2 z)
        (Set.mem_univ x₀) (Set.mem_univ (x₀ + y))
  have hφ : ∀ t : ℝ, HasDerivAt (fun s ↦ f (x₀ + s * h) - f x₀ - s • (h • deriv f x₀))
      (h • (deriv f (x₀ + t * h) - deriv f x₀)) t := fun t ↦
    ((((hf.differentiable (by decide) _).hasDerivAt.scomp t (by
      simpa using ((hasDerivAt_id t).mul_const h).const_add x₀)).sub
      (hasDerivAt_const t _)).sub (by
      simpa using (hasDerivAt_id t).smul_const (h • deriv f x₀))).congr_deriv
      (by simp [smul_sub])
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖h • (deriv f (x₀ + t * h) - deriv f x₀)‖ ≤
      M2 * h ^ 2 * t := fun t ht ↦ by
    rw [norm_smul, Real.norm_eq_abs]; refine (mul_le_mul_of_nonneg_left (hlip (t * h))
      (abs_nonneg h)).trans_eq ?_; rw [abs_mul, abs_of_nonneg ht.1, ← sq_abs]; ring
  have hB : ∀ t : ℝ, HasDerivAt (fun s ↦ (1 / 2 : ℝ) * h ^ 2 * M2 * s ^ 2) (M2 * h ^ 2 * t) t :=
    fun t ↦ by convert ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * h ^ 2 * M2)) using 1; ring
  simpa using image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt) (fun t _ ↦ (hφ t).hasDerivWithinAt)
    (by simp) hB hbd (Set.right_mem_Icc.mpr zero_le_one)
private def tentWindow (M : ℕ) (m : ℤ) : ℝ := if |m| < (M : ℤ) then (M : ℝ) - (|m| : ℝ) else 0
private def tentSupport (M : ℕ) : Finset ℤ := Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)
private lemma mem_tentSupport_iff {M : ℕ} (m : ℤ) : m ∈ tentSupport M ↔ |m| < (M : ℤ) := by
  simp only [tentSupport, Finset.mem_Icc, abs_lt]; constructor <;> intro h <;> omega
private lemma tentWindow_eq_zero_of_not_mem {M : ℕ} {m : ℤ} (hm : m ∉ tentSupport M) :
    tentWindow M m = 0 := by rw [mem_tentSupport_iff] at hm; simp [tentWindow, hm]
private lemma tentWindow_neg (M : ℕ) (m : ℤ) : tentWindow M (-m) = tentWindow M m := by
  simp [tentWindow, abs_neg]
private lemma tentWindow_nonneg (M : ℕ) (m : ℤ) : 0 ≤ tentWindow M m := by
  dsimp only [tentWindow]
  split_ifs with h <;> [exact sub_nonneg.mpr (by exact_mod_cast h.le); rfl]
private lemma tentWindow_lipschitz (M : ℕ) (m₁ m₂ : ℤ) :
    |tentWindow M m₁ - tentWindow M m₂| ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
  have hmax : ∀ x : ℤ, tentWindow M x = max ((M : ℝ) - |(x : ℝ)|) 0 := fun x ↦ by
    dsimp only [tentWindow]; split_ifs with hx <;> [exact (max_eq_left (sub_nonneg.mpr (by
      exact_mod_cast hx.le))).symm; exact (max_eq_right (sub_nonpos.mpr (by
      exact_mod_cast not_lt.mp hx))).symm]
  rw [hmax m₁, hmax m₂]; refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using
    abs_abs_sub_abs_le_abs_sub (m₂ : ℝ) (m₁ : ℝ)
private lemma tentSupport_card {M : ℕ} (hM : 1 ≤ M) : (tentSupport M).card = 2 * M - 1 := by
  rw [tentSupport, Int.card_Icc]; omega
private lemma tentWindow_sums (M : ℕ) : (∑ m ∈ tentSupport M, tentWindow M m = (M : ℝ) ^ 2) ∧
    (3 * ∑ m ∈ tentSupport M, tentWindow M m ^ 2 = (M : ℝ) * (2 * (M : ℝ) ^ 2 + 1)) := by
  induction M with
  | zero => simp [show tentSupport 0 = ∅ by ext m; simp [mem_tentSupport_iff]]
  | succ M ih =>
    rcases eq_or_ne M 0 with rfl | hM0
    · simp [show tentSupport 1 = {0} by ext m; simp [mem_tentSupport_iff], tentWindow]; norm_num
    have hsplit : tentSupport (M + 1) = insert (-(M : ℤ)) (insert (M : ℤ) (tentSupport M)) := by
      ext m; simp only [mem_tentSupport_iff, Finset.mem_insert, abs_lt]; omega
    have hsuc : ∀ m ∈ tentSupport M, tentWindow (M + 1) m = tentWindow M m + 1 := fun m hm ↦ by
      rw [mem_tentSupport_iff] at hm; simp [tentWindow, hm, show |m| < (M : ℤ) + 1 by omega]; ring
    have hc : ((tentSupport M).card : ℝ) = 2 * (M : ℝ) - 1 := by
      rw [tentSupport_card (Nat.pos_of_ne_zero hM0), Nat.cast_sub (by omega)]; push_cast; ring
    have hm1 : -(M : ℤ) ∉ insert (M : ℤ) (tentSupport M) := by
      simp only [Finset.mem_insert, mem_tentSupport_iff, abs_lt]; omega
    refine ⟨?_, ?_⟩ <;> rw [hsplit, Finset.sum_insert hm1,
      Finset.sum_insert (by simp [mem_tentSupport_iff]),
      show tentWindow (M + 1) (-(M : ℤ)) = 1 by simp [tentWindow, abs_neg],
      show tentWindow (M + 1) (M : ℤ) = 1 by simp [tentWindow]]
    · rw [Finset.sum_congr rfl hsuc, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, hc, ih.1]; push_cast; ring
    · rw [Finset.sum_congr rfl fun m hm ↦ by rw [hsuc m hm, add_sq, one_pow, mul_one],
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, mul_one, hc, ih.1]; push_cast; linarith [ih.2]
private def symmRem (α : ℤ) (N : ℕ) : ℤ :=
  let r := α % (N : ℤ); if 2 * r ≤ (N : ℤ) then r else r - (N : ℤ)
private lemma symmRem_props (N : ℕ) [NeZero N] (α : ℤ) : ((symmRem α N : ℤ) : Fin N) =
    (α : Fin N) ∧ 2 * |symmRem α N| ≤ (N : ℤ) ∧ |symmRem α N| ≤ |α| := by
  have hNpos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hr0 := Int.emod_nonneg α hNpos.ne'; have hrN := Int.emod_lt_of_pos α hNpos
  have hrc : ((α % (N : ℤ) : ℤ) : Fin N) = (α : Fin N) := by ext; simp [Fin.val_intCast]
  refine ⟨by dsimp only [symmRem]; split_ifs <;> [exact hrc; simp [fin_intCast_sub, hrc,
      Fin.ext_iff, Fin.val_intCast]], by dsimp only [symmRem]; split_ifs <;>
      [rw [abs_of_nonneg hr0]; rw [abs_of_neg (by omega)]] <;> omega, ?_⟩
  by_cases hsmall : 2 * |α| ≤ (N : ℤ) <;> dsimp only [symmRem]
  · rcases le_or_gt 0 α with ha | ha
    · have hα := abs_of_nonneg ha; rw [hα] at hsmall ⊢; rw [Int.emod_eq_of_lt ha (by omega),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)), hα]
    · have hα := abs_of_neg ha; rw [hα] at hsmall; rw [show α % (N : ℤ) = α + (N : ℤ) by
        rw [← show (α + (N : ℤ)) % (N : ℤ) = α % (N : ℤ) by simp, Int.emod_eq_of_lt (by omega)
          (by omega)]]; split_ifs <;> [rw [abs_of_nonneg (by omega), hα];
        rw [abs_of_neg (by omega), hα]] <;> omega
  · split_ifs <;> [rw [abs_of_nonneg hr0]; rw [abs_of_neg (by omega)]] <;> omega
private lemma intCast_fin_eq_iff (N : ℕ) [NeZero N] (a b : ℤ) :
    (a : Fin N) = (b : Fin N) ↔ (N : ℤ) ∣ (a - b) := by
  have hNpos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ by
    ext; simp [Fin.val_intCast, show a = b + (N : ℤ) * k by omega]⟩
  have hv := congrArg Fin.val h; simp only [Fin.val_intCast] at hv
  have hmod : a % (N : ℤ) = b % (N : ℤ) := by
    have hz := congrArg (Nat.cast (R := ℤ)) hv; rwa [Int.toNat_of_nonneg (Int.emod_nonneg a
      hNpos.ne'), Int.toNat_of_nonneg (Int.emod_nonneg b hNpos.ne')] at hz
  exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
private lemma eq_of_intCast_fin_eq_of_abs_lt {N : ℕ} [NeZero N] {a b : ℤ}
    (h : (a : Fin N) = (b : Fin N)) (hlt : |a - b| < (N : ℤ)) : a = b := by
  obtain ⟨k, hk⟩ := (intCast_fin_eq_iff N a b).mp h; have hab := abs_lt.mp hlt
  have hNpos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
  rcases lt_trichotomy k 0 with _ | rfl | _ <;> [nlinarith; omega; nlinarith]
private lemma periodic_gridPoint_sub {N : ℕ} [NeZero N] (i : Fin N) (m : ℤ) :
    ∃ z : ℤ, periodicGridPoint N (i - (m : Fin N)) + (z : ℝ) =
      periodicGridPoint N i - (m : ℝ) / (N : ℝ) := by
  have fin_eq : ∀ x : Fin N, ((x : ℤ) : Fin N) = x := fun x ↦ by
    ext; simp [Fin.val_intCast, Int.emod_eq_of_lt (Int.natCast_nonneg x.val)
      (Int.ofNat_lt.mpr x.isLt)]
  obtain ⟨z, hz⟩ := (intCast_fin_eq_iff N ((i - (m : Fin N) : Fin N) : ℤ) ((i : ℤ) - m)).mp
    (by rw [fin_eq, fin_intCast_sub, fin_eq])
  refine ⟨-z, ?_⟩; rw [periodicGridPoint_apply, periodicGridPoint_apply]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]; push_cast
  linarith [(by exact_mod_cast hz : (((i - (m : Fin N) : Fin N) : ℕ) : ℝ) -
    (((i : ℕ) : ℝ) - (m : ℝ)) = (N : ℝ) * (z : ℝ))]
private lemma re_varCoeffStencilOp_le_sharpGarding_small {N : ℕ} [NeZero N] (hN : N ≤ 4)
    {S : Finset ℤ} {q : ℤ → ℝ → ℂ} {M0 M1 M2 : ℤ → ℝ} (hc : ∀ α ∈ S, ContDiff ℝ 2 (q α))
    (hb0 : ∀ α ∈ S, ∀ x : ℝ, ‖q α x‖ ≤ M0 α) (hb1 : ∀ α ∈ S, ∀ x : ℝ, ‖deriv (q α) x‖ ≤ M1 α)
    (hb2 : ∀ α ∈ S, ∀ x : ℝ, ‖iteratedDeriv 2 (q α) x‖ ≤ M2 α)
    (hneg : ∀ x ξ : ℝ, (varCoeffSymbol N S q x ξ).re ≤ 0) (u : EuclideanSpace ℂ (Fin N)) :
    (⟪u, (varCoeffStencilOp N S q).toEuclideanLin u⟫_ℂ).re ≤
      sharpGardingBound S M0 M1 M2 * ‖u‖ ^ 2 := by
  have h1 := fun α hα ↦ (norm_nonneg _).trans (hb1 α hα 0)
  have hQ0 := re_inner_frozen_nonpos hneg 0 u
  have hdiff_re : (⟪u, (varCoeffStencilOp N S q).toEuclideanLin u⟫_ℂ).re -
      (⟪u, (periodicStencilOp N ((N : ℝ)⁻¹) S (q · 0)).toEuclideanLin u⟫_ℂ).re = (N : ℝ) *
      ∑ α ∈ S, ∑ i : Fin N, ((q α (periodicGridPoint N i) - q α 0) * star (u i) *
        u (i + (α : Fin N))).re := by
    rw [inner_varCoeffStencilOp_eq, inner_frozenStencilOp_eq, ← Complex.sub_re, ← mul_sub,
      ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    simp_rw [← Finset.sum_sub_distrib, Complex.re_sum, ← sub_mul]
  have hsum_le : (N : ℝ) * ∑ α ∈ S, ∑ i : Fin N, ((q α (periodicGridPoint N i) - q α 0) *
      star (u i) * u (i + (α : Fin N))).re ≤ (∑ α ∈ S, (N : ℝ) * M1 α) * ‖u‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := S) fun α hα ↦
      ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm).trans
        (mul_le_mul_of_nonneg_left (sum_norm_mul_shift_le_norm_sq (α : Fin N) u)
          (h1 α hα))) (Nat.cast_nonneg N)).trans_eq
      (by simp_rw [Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul])
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦
      (hc α hα).differentiable (by decide) x) (fun x _ ↦ hb1 α hα x) (Set.mem_univ 0)
      (Set.mem_univ (periodicGridPoint N i))
    have hxi_le : ‖periodicGridPoint N i - 0‖ ≤ 1 := by
      rw [sub_zero, periodicGridPoint_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_le_one (Nat.cast_pos.mpr (NeZero.pos N))]; exact_mod_cast i.isLt.le
    exact ((Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_mul, norm_star,
      mul_assoc])).trans (mul_le_mul_of_nonneg_right
        (hmv.trans (mul_le_of_le_one_right (h1 α hα) hxi_le)) (by positivity))
  have hbound : ∑ α ∈ S, (N : ℝ) * M1 α ≤ sharpGardingBound S M0 M1 M2 :=
    Finset.sum_le_sum fun α hα ↦ by
      have := (norm_nonneg _).trans (hb0 α hα 0); have := (norm_nonneg _).trans (hb2 α hα 0)
      nlinarith [mul_le_mul_of_nonneg_right (le_max_of_le_left (by exact_mod_cast hN) :
        (N : ℝ) ≤ max 4 (|(α : ℝ)| / 2)) (h1 α hα), sq_nonneg (α : ℝ)]
  nlinarith [sq_nonneg ‖u‖]
private lemma sharpGarding_local_coeff_bound {N : ℕ} (hN : 5 ≤ N) {q_α : ℝ → ℂ} {M0 M1 M2 : ℝ}
    (hc : ContDiff ℝ 2 q_α) (hb0 : ∀ x, ‖q_α x‖ ≤ M0) (hb1 : ∀ x, ‖deriv q_α x‖ ≤ M1)
    (hb2 : ∀ x, ‖iteratedDeriv 2 q_α x‖ ≤ M2) (α : ℤ) (xi : ℝ) :
    let M := Nat.sqrt N; let I := tentSupport M; let Snorm := ∑ m ∈ I, tentWindow M m ^ 2
    let w : ℤ → ℝ := fun m ↦ tentWindow M m / Real.sqrt Snorm
    (N : ℝ) * ‖q_α xi - ∑ m ∈ I, ((w m * w (m + symmRem α N) : ℝ) : ℂ) *
        q_α (xi - (m : ℝ) / (N : ℝ))‖ ≤
      7 * (α : ℝ) ^ 2 * M0 + max 4 (|(α : ℝ)| / 2) * M1 + (1 / 2 : ℝ) * M2 := by
  intro M I Snorm w; have : NeZero N := ⟨by omega⟩; have hNposR : (0 : ℝ) < N := by positivity
  have hM2 : 2 ≤ M := Nat.le_sqrt.mpr (by omega)
  have hm1 : (M - 1) ^ 2 < N := lt_of_lt_of_le (by zify [show 1 ≤ M by omega]; nlinarith)
    (Nat.sqrt_le' N)
  have hSnorm_ge : (2 / 3 : ℝ) * (M : ℝ) ^ 3 ≤ Snorm := by nlinarith [(tentWindow_sums M).2]
  have hSnorm_pos : 0 < Snorm := by nlinarith [pow_pos (by positivity : (0 : ℝ) < M) 3]
  have hw_nn : ∀ m, 0 ≤ w m := fun m ↦ div_nonneg (tentWindow_nonneg M m) (Real.sqrt_nonneg _)
  have hw_zero : ∀ m ∉ I, w m = 0 := fun m hm ↦ by simp [w, tentWindow_eq_zero_of_not_mem hm]
  have hw_sq_sum : ∑ m ∈ I, w m ^ 2 = 1 := by
    simp_rw [w, div_pow, Real.sq_sqrt hSnorm_pos.le, ← Finset.sum_div]
    exact div_self hSnorm_pos.ne'
  set β := symmRem α N; have hβle := (symmRem_props N α).2.2
  let c : ℝ := ∑ m ∈ I, w m * w (m + β); let c1 : ℝ := ∑ m ∈ I, (m : ℝ) * w m * w (m + β)
  have hc_nn : 0 ≤ c := Finset.sum_nonneg fun m _ ↦ mul_nonneg (hw_nn m) (hw_nn _)
  let J := I ∪ I.image (· - β)
  have hJ_card : (J.card : ℝ) ≤ 4 * M := by
    have h1 : J.card ≤ I.card + (I.image (· - β)).card := Finset.card_union_le _ _
    have h2 : (I.image (· - β)).card ≤ I.card := Finset.card_image_le
    have h3 : I.card = 2 * M - 1 := tentSupport_card (by omega)
    exact_mod_cast (by omega : J.card ≤ 4 * M)
  have hwJ1 : ∑ m ∈ J, w m ^ 2 = 1 := (Finset.sum_subset Finset.subset_union_left fun m _ hm ↦
    by rw [hw_zero m hm, zero_pow two_ne_zero]).symm.trans hw_sq_sum
  have hwJ2 : ∑ m ∈ J, w (m + β) ^ 2 = 1 := by
    rw [← Finset.sum_subset Finset.subset_union_right fun m _ hm ↦ by rw [hw_zero (m + β) fun h ↦
        hm (Finset.mem_image.mpr ⟨m + β, h, by omega⟩), zero_pow two_ne_zero],
      Finset.sum_image fun a _ b _ h ↦ by omega]; simp_rw [sub_add_cancel]; exact hw_sq_sum
  have hdiff_sq : 2 * (1 - c) = ∑ m ∈ J, (w m - w (m + β)) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
      hwJ1, hwJ2]
    rw [(Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ by
      rw [hw_zero m hm, zero_mul]).symm]; ring
  have hc_le1 : c ≤ 1 := by
    linarith [hdiff_sq, Finset.sum_nonneg (s := J) fun m _ ↦ sq_nonneg (w m - w (m + β))]
  have hterm0 : (N : ℝ) * (1 - c) ≤ 7 * (α : ℝ) ^ 2 := by
    have hfac : (N : ℝ) * (2 * (M : ℝ) / Snorm) ≤ 6 := by
      have : (N : ℝ) ≤ 2 * (M : ℝ) ^ 2 :=
        by exact_mod_cast (by have := Nat.lt_succ_sqrt' N; nlinarith : N ≤ 2 * M ^ 2)
      rw [← mul_div_assoc, div_le_iff₀ hSnorm_pos]; nlinarith
    have hg : 2 * (1 - c) ≤ 2 * (2 * (M : ℝ) / Snorm) * (β : ℝ) ^ 2 := by
      refine hdiff_sq ▸ ((Finset.sum_le_sum (s := J) fun m _ ↦ (?_ : (w m - w (m + β)) ^ 2 ≤
        (β : ℝ) ^ 2 / Snorm)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        ((mul_le_mul_of_nonneg_right hJ_card (by positivity)).trans_eq (by ring))
      rw [← sub_div, div_pow, Real.sq_sqrt hSnorm_pos.le, ← sq_abs]
      exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Int.cast_add, abs_neg] using tentWindow_lipschitz M m (m + β)) 2).trans_eq
        (sq_abs _)) hSnorm_pos.le
    nlinarith [mul_le_mul_of_nonneg_left hg hNposR.le,
      mul_le_mul_of_nonneg_right hfac (sq_nonneg (β : ℝ)),
      (sq_le_sq.mpr (by exact_mod_cast hβle) : (β : ℝ) ^ 2 ≤ (α : ℝ) ^ 2)]
  have hterm1 : |c1| ≤ |(α : ℝ)| / 2 := by
    let I0 := I.filter (fun m ↦ m + β ∈ I)
    have hI0 : ∀ g : ℤ → ℝ, ∑ m ∈ I, g m * w (m + β) = ∑ m ∈ I0, g m * w (m + β) := fun g ↦
      (Finset.sum_subset (Finset.filter_subset _ I) fun m hmI hm0 ↦ by
        rw [hw_zero (m + β) fun h ↦ hm0 (Finset.mem_filter.mpr ⟨hmI, h⟩), mul_zero]).symm
    have hinv_I0 : ∀ m ∈ I0, -m - β ∈ I0 := fun m hm ↦ by
      simp only [I0, I, Finset.mem_filter, mem_tentSupport_iff, abs_lt] at hm ⊢; omega
    have hinv : ∑ m ∈ I0, ((-m - β : ℤ) : ℝ) * w (-m - β) * w (-m - β + β) = c1 :=
      (Finset.sum_bij (fun m _ ↦ -m - β) hinv_I0 (fun a _ b _ h ↦ by omega)
        (fun m hm ↦ ⟨-m - β, hinv_I0 m hm, by ring⟩) (fun _ _ ↦ rfl)).trans
        (hI0 (fun m ↦ (m : ℝ) * w m)).symm
    have hsum : c1 = -c1 - (β : ℝ) * c := hinv.symm.trans (by
      rw [Finset.sum_congr rfl fun m _ ↦ show ((-m - β : ℤ) : ℝ) * w (-m - β) * w (-m - β + β) =
          -((m : ℝ) * w m * w (m + β)) - (β : ℝ) * (w m * w (m + β)) by
          simp only [w, show -m - β = -(m + β) by ring, tentWindow_neg,
            show -(m + β) + β = -m by ring]; push_cast; ring,
        Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← hI0 (fun m ↦ (m : ℝ) * w m),
        ← Finset.mul_sum, ← hI0 w])
    rw [show c1 = -(β : ℝ) / 2 * c by linarith, abs_mul, abs_div, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hc_nn]
    exact (mul_le_mul (div_le_div_of_nonneg_right (by exact_mod_cast hβle) two_pos.le)
      hc_le1 hc_nn (by positivity)).trans_eq (mul_one _)
  have hterm2 : (N : ℝ) * ∑ m ∈ I, (w m * w (m + β)) *
        ((1 / 2 : ℝ) * (-(m : ℝ) / (N : ℝ)) ^ 2 * M2) ≤ (1 / 2 : ℝ) * M2 := by
    have hsum2 : ∑ m ∈ I, (w m * w (m + β)) * ((1 / 2 : ℝ) * (-(m : ℝ) / (N : ℝ)) ^ 2 * M2) ≤
        c * ((1 / 2 : ℝ) * (N : ℝ)⁻¹ * M2) := by
      refine (Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ((norm_nonneg _).trans (hb2 0)))
        (mul_nonneg (hw_nn m) (hw_nn _))).trans_eq (Finset.sum_mul _ _ _).symm
      have := (mem_tentSupport_iff m).mp hm; have hma : |(m : ℝ)| ^ 2 ≤ ((M : ℝ) - 1) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast (by omega : |m| ≤ (M : ℤ) - 1)) 2
      have hm1R : ((M : ℝ) - 1) ^ 2 ≤ N := by simpa [Nat.cast_sub (by omega : 1 ≤ M)] using
        (by exact_mod_cast hm1.le : ((M - 1 : ℕ) : ℝ) ^ 2 ≤ N)
      rw [div_pow, neg_sq, inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hNposR) hNposR, one_mul,
        ← sq_abs (m : ℝ)]; nlinarith
    exact ((mul_le_mul_of_nonneg_left hsum2 hNposR.le).trans_eq (by
      field_simp [hNposR.ne'])).trans (mul_le_of_le_one_left
        (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hb2 0))) hc_le1)
  let err : ℂ := ∑ m ∈ I, ((w m * w (m + β) : ℝ) : ℂ) *
    (q_α (xi + (-(m : ℝ) / (N : ℝ))) - q_α xi - (-(m : ℝ) / (N : ℝ)) • deriv q_α xi)
  have hdiff : ∑ m ∈ I, ((w m * w (m + β) : ℝ) : ℂ) * q_α (xi - (m : ℝ) / (N : ℝ)) =
      (c : ℂ) * q_α xi - ((c1 / (N : ℝ) : ℝ) : ℂ) * deriv q_α xi + err := by
    rw [show (c : ℂ) = ∑ m ∈ I, ((w m * w (m + β) : ℝ) : ℂ) by simp [c],
      show ((c1 / (N : ℝ) : ℝ) : ℂ) = ∑ m ∈ I, (((m : ℝ) * w m * w (m + β) / (N : ℝ) : ℝ) : ℂ)
        by simp [c1, Finset.sum_div], Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show xi - (m : ℝ) / (N : ℝ) = xi + (-(m : ℝ) / (N : ℝ)) by ring, Complex.real_smul]
    push_cast; ring
  have htri : ‖q_α xi - ∑ m ∈ I, ((w m * w (m + β) : ℝ) : ℂ) *
      q_α (xi - (m : ℝ) / (N : ℝ))‖ ≤ (1 - c) * M0 + (|c1| / (N : ℝ)) * M1 +
      ∑ m ∈ I, (w m * w (m + β)) * ((1 / 2 : ℝ) * (-(m : ℝ) / (N : ℝ)) ^ 2 * M2) := by
    rw [hdiff, show q_α xi - ((c : ℂ) * q_α xi - ((c1 / (N : ℝ) : ℝ) : ℂ) * deriv q_α xi + err) =
      ((1 - c : ℝ) : ℂ) * q_α xi + ((c1 / (N : ℝ) : ℝ) : ℂ) * deriv q_α xi - err by
      push_cast; ring]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc_le1)]
      exact mul_le_mul_of_nonneg_left (hb0 xi) (sub_nonneg.mpr hc_le1)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hNposR]
      exact mul_le_mul_of_nonneg_left (hb1 xi) (div_nonneg (abs_nonneg c1) hNposR.le)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn m),
        abs_of_nonneg (hw_nn (m + β))] using mul_le_mul_of_nonneg_left
        (norm_sub_sub_deriv_le_of_contDiff_two hc hb2 xi (-(m : ℝ) / (N : ℝ)))
        (mul_nonneg (hw_nn m) (hw_nn (m + β)))
  have hscaled := mul_le_mul_of_nonneg_left htri hNposR.le
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hNposR.ne'] at hscaled
  linarith [mul_le_mul_of_nonneg_right hterm0 ((norm_nonneg _).trans (hb0 0)),
    mul_le_mul_of_nonneg_right (hterm1.trans (le_max_right 4 (|(α : ℝ)| / 2)))
      ((norm_nonneg _).trans (hb1 0)), hterm2]
private lemma re_varCoeffStencilOp_le_sharpGarding_large {N : ℕ} [NeZero N] (hN : 5 ≤ N)
    {S : Finset ℤ} {q : ℤ → ℝ → ℂ} {M0 M1 M2 : ℤ → ℝ}
    (hp : ∀ α ∈ S, Function.Periodic (q α) 1) (hc : ∀ α ∈ S, ContDiff ℝ 2 (q α))
    (hb0 : ∀ α ∈ S, ∀ x : ℝ, ‖q α x‖ ≤ M0 α) (hb1 : ∀ α ∈ S, ∀ x : ℝ, ‖deriv (q α) x‖ ≤ M1 α)
    (hb2 : ∀ α ∈ S, ∀ x : ℝ, ‖iteratedDeriv 2 (q α) x‖ ≤ M2 α)
    (hneg : ∀ x ξ : ℝ, (varCoeffSymbol N S q x ξ).re ≤ 0) (u : EuclideanSpace ℂ (Fin N)) :
    (⟪u, (varCoeffStencilOp N S q).toEuclideanLin u⟫_ℂ).re ≤
      sharpGardingBound S M0 M1 M2 * ‖u‖ ^ 2 := by
  set M := Nat.sqrt N; have hM2 : 2 ≤ M := Nat.le_sqrt.mpr (by omega)
  have hlt_abs : ∀ {m n β : ℤ}, |m| < (M : ℤ) → |n| < (M : ℤ) → 2 * |β| ≤ (N : ℤ) →
      |n - (m + β)| < (N : ℤ) := fun {m n β} hm' hn' hβ' ↦ by
    have h4M : 4 * (M : ℤ) - 4 < (N : ℤ) := by
      have : (M : ℤ) ^ 2 ≤ (N : ℤ) := by exact_mod_cast Nat.sqrt_le' N
      rcases eq_or_lt_of_le hM2 with hMeq | _ <;> [rw [← hMeq]; nlinarith]; omega
    have h2β : |2 * β| ≤ (N : ℤ) := by rw [abs_mul, abs_of_pos two_pos]; exact hβ'
    rw [abs_le] at h2β; rw [abs_lt] at hm' hn' ⊢; omega
  set I := tentSupport M; set Snorm := ∑ m ∈ I, tentWindow M m ^ 2
  let w : ℤ → ℝ := fun m ↦ tentWindow M m / Real.sqrt Snorm
  let wfin : Fin N → ℝ := fun r ↦ ∑ m ∈ I, if (m : Fin N) = r then w m else 0
  have hwfin_shift : ∀ m ∈ I, ∀ β : ℤ, 2 * |β| ≤ (N : ℤ) →
      wfin ((m + β : ℤ) : Fin N) = w (m + β) := fun m hm β hβ ↦ by
    have hinj : ∀ n ∈ I, (n : Fin N) = ((m + β : ℤ) : Fin N) → n = m + β := fun n hn hc' ↦
      eq_of_intCast_fin_eq_of_abs_lt hc'
        (hlt_abs ((mem_tentSupport_iff m).mp hm) ((mem_tentSupport_iff n).mp hn) hβ)
    dsimp only [wfin]; by_cases hmb : m + β ∈ I
    · rw [Finset.sum_eq_single (m + β) (fun n hn hne ↦ ite_eq_right_iff.mpr fun hc' ↦
        False.elim (hne (hinj n hn hc'))) (fun h ↦ absurd hmb h)]; simp
    · rw [show w (m + β) = 0 by simp [w, tentWindow_eq_zero_of_not_mem hmb]]
      exact Finset.sum_eq_zero fun n hn ↦ ite_eq_right_iff.mpr fun hc' ↦
        False.elim (hmb (hinj n hn hc' ▸ hn))
  let uloc : Fin N → EuclideanSpace ℂ (Fin N) :=
    fun k ↦ WithLp.toLp 2 (fun i : Fin N ↦ (wfin (i - k) : ℂ) * u i)
  let Qx : Fin N → Matrix (Fin N) (Fin N) ℂ :=
    fun k ↦ periodicStencilOp N ((N : ℝ)⁻¹) S (q · (periodicGridPoint N k))
  have hloc_nonpos : ∑ k : Fin N, (⟪uloc k, (Qx k).toEuclideanLin (uloc k)⟫_ℂ).re ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ re_inner_frozen_nonpos hneg (periodicGridPoint N k) (uloc k)
  let avg := fun α (i : Fin N) ↦ ∑ m ∈ I,
    ((w m * w (m + symmRem α N) : ℝ) : ℂ) * q α (periodicGridPoint N i - (m : ℝ) / (N : ℝ))
  have hdiff_C : ⟪u, (varCoeffStencilOp N S q).toEuclideanLin u⟫_ℂ -
        ∑ k : Fin N, ⟪uloc k, (Qx k).toEuclideanLin (uloc k)⟫_ℂ =
      (N : ℂ) * ∑ α ∈ S, ∑ i : Fin N,
        (q α (periodicGridPoint N i) - avg α i) * star (u i) * u (i + (α : Fin N)) := by
    have hswap : ∀ f : Fin N → ℤ → Fin N → ℂ, ∑ k, ∑ α ∈ S, ∑ i, f k α i =
        ∑ α ∈ S, ∑ i, ∑ k, f k α i :=
      fun f ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
    rw [inner_varCoeffStencilOp_eq]; simp_rw [Qx, inner_frozenStencilOp_eq, ← Finset.mul_sum,
      ← mul_sub]; congr 1
    rw [hswap, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    set β := symmRem α N; obtain ⟨hβcast, hβhalf, _⟩ := symmRem_props N α
    suffices hsum : ∑ k : Fin N, q α (periodicGridPoint N k) * star (uloc k i) *
        uloc k (i + (α : Fin N)) = avg α i * star (u i) * u (i + (α : Fin N)) by rw [hsum]; ring
    have htk : ∀ k : Fin N, q α (periodicGridPoint N k) * star (uloc k i) *
        uloc k (i + (α : Fin N)) = ((wfin (i - k) : ℂ) * (wfin (i + (α : Fin N) - k) : ℂ) *
        q α (periodicGridPoint N k)) * star (u i) * u (i + (α : Fin N)) := fun k ↦ by
      change q α (periodicGridPoint N k) * star ((wfin (i - k) : ℂ) * u i) *
        ((wfin (i + (α : Fin N) - k) : ℂ) * u (i + (α : Fin N))) = _
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    have hwfinC : ∀ r : Fin N, (wfin r : ℂ) = ∑ m ∈ I, if (m : Fin N) = r then (w m : ℂ) else 0 :=
      fun r ↦ by dsimp only [wfin]; simp [apply_ite Complex.ofReal]
    simp_rw [htk, ← Finset.sum_mul]; congr 2; simp_rw [fun k ↦ hwfinC (i - k), Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm ↦ (Finset.sum_eq_single_of_mem
      (i - (m : Fin N)) (Finset.mem_univ _) fun k _ hk ↦ by rw [ite_eq_right_iff.mpr fun h ↦
        False.elim (hk (by rw [h]; abel)), zero_mul, zero_mul]).trans ?_
    obtain ⟨z, hz⟩ := periodic_gridPoint_sub i m
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by abel : (m : Fin N) = i - (i - (m : Fin N))) h,
      show i + (α : Fin N) - (i - (m : Fin N)) = ((m + β : ℤ) : Fin N) by
        rw [fin_intCast_add, hβcast]; abel, hwfin_shift m hm β hβhalf, show q α
        (periodicGridPoint N (i - (m : Fin N))) = q α (periodicGridPoint N i - (m : ℝ) / (N : ℝ))
        by rw [← hz]; simpa using (Function.Periodic.int_mul (hp α hα) z _).symm]; push_cast; ring
  have hdiff_id := congrArg Complex.re hdiff_C
  simp_rw [Complex.sub_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum]
    at hdiff_id
  have hre_le : (N : ℝ) * ∑ α ∈ S, ∑ i : Fin N,
        ((q α (periodicGridPoint N i) - avg α i) * star (u i) * u (i + (α : Fin N))).re ≤
      sharpGardingBound S M0 M1 M2 * ‖u‖ ^ 2 := by
    rw [Finset.mul_sum, sharpGardingBound_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    have := (norm_nonneg _).trans (hb0 α hα 0); have := (norm_nonneg _).trans (hb1 α hα 0)
    have := (norm_nonneg _).trans (hb2 α hα 0)
    have : (0 : ℝ) ≤ max 4 (|(α : ℝ)| / 2) := le_max_of_le_left (by norm_num)
    rw [Finset.mul_sum]; refine ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left
      (sum_norm_mul_shift_le_norm_sq (α : Fin N) u) (by positivity))
    exact (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_mul,
      norm_star, mul_assoc])) (Nat.cast_nonneg N)).trans ((mul_le_mul_of_nonneg_right
      (sharpGarding_local_coeff_bound hN (hc α hα) (hb0 α hα) (hb1 α hα) (hb2 α hα) α
      (periodicGridPoint N i)) (by positivity)).trans_eq' (mul_assoc _ _ _))
  linarith [hloc_nonpos, hdiff_id, hre_le]

/-- **Discrete Lax–Nirenberg Sharp Gårding Inequality** (`\label{eq:Garding}`, Eq. (5.10)
semi-boundedness): for a $1$-periodic $C^2$ variable-coefficient stencil with negative symbol
$\mathrm{Re}\,\widehat{Q}(x, \xi) \le 0$, the matrix $Q(x, \mathbb{E}_N)$ is semi-bounded
uniformly in $N \ge 1$:
$Q(x, \mathbb{E}_N)^* + Q(x, \mathbb{E}_N) \le 2 \eta \mathbb{I}$, where
$\eta = \mathrm{sharpGardingBound}\;S\;M_0\;M_1\;M_2 \ge 0$. -/
theorem re_varCoeffStencilOp_le_sharpGarding (N : ℕ) [NeZero N] (S : Finset ℤ) (q : ℤ → ℝ → ℂ)
    (M0 M1 M2 : ℤ → ℝ) (hp : ∀ α ∈ S, Function.Periodic (q α) 1)
    (hc : ∀ α ∈ S, ContDiff ℝ 2 (q α)) (hb0 : ∀ α ∈ S, ∀ x : ℝ, ‖q α x‖ ≤ M0 α)
    (hb1 : ∀ α ∈ S, ∀ x : ℝ, ‖deriv (q α) x‖ ≤ M1 α)
    (hb2 : ∀ α ∈ S, ∀ x : ℝ, ‖iteratedDeriv 2 (q α) x‖ ≤ M2 α)
    (hneg : ∀ x ξ : ℝ, (varCoeffSymbol N S q x ξ).re ≤ 0) :
    let η := sharpGardingBound S M0 M1 M2
    0 ≤ η ∧ (varCoeffStencilOp N S q)ᴴ * 1 + 1 * varCoeffStencilOp N S q ≤ (2 * η : ℝ) • 1 := by
  intro η; refine ⟨sharpGardingBound_nonneg (fun α hα ↦ (norm_nonneg _).trans (hb0 α hα 0))
    (fun α hα ↦ (norm_nonneg _).trans (hb1 α hα 0))
    (fun α hα ↦ (norm_nonneg _).trans (hb2 α hα 0)), ?_⟩
  rw [semiBounded_iff_re_weightedNumericalRange_le (Matrix.PosDef.one (n := Fin N) (R := ℂ))]
  intro z hz; rw [mem_weightedNumericalRange_iff] at hz; rcases hz with ⟨u, hu1, rfl⟩
  rw [weightedNorm_one] at hu1
  by_cases hN : N ≤ 4
  · simpa [weightedInner_one, hu1] using
      re_varCoeffStencilOp_le_sharpGarding_small hN hc hb0 hb1 hb2 hneg u
  · simpa [weightedInner_one, hu1] using
      re_varCoeffStencilOp_le_sharpGarding_large (by omega) hp hc hb0 hb1 hb2 hneg u

/-! ### Proposition 5.7: Variable-Coefficient Runge-Kutta Stability (`\label{prop:variable}`) -/

/-- **Proposition 5.7** (`\label{prop:variable}`): Runge-Kutta finite-time exponential $\ell^2$
stability for $1$-periodic $C^2$ variable-coefficient finite-difference schemes with negative
symbol $\mathrm{Re}\,\widehat{Q}(x, \xi) \le 0$ under the shifted CFL condition
$\Delta t\, r(Q(x, \mathbb{E}_N) - \eta \mathbb{I}) \le \mathcal{C}_s$. -/
theorem variableCoeff_rk_stability (N : ℕ) [NeZero N] (S : Finset ℤ) (q : ℤ → ℝ → ℂ)
    (M0 M1 M2 : ℤ → ℝ) (hp : ∀ α ∈ S, Function.Periodic (q α) 1)
    (hc : ∀ α ∈ S, ContDiff ℝ 2 (q α)) (hb0 : ∀ α ∈ S, ∀ x : ℝ, ‖q α x‖ ≤ M0 α)
    (hb1 : ∀ α ∈ S, ∀ x : ℝ, ‖deriv (q α) x‖ ≤ M1 α)
    (hb2 : ∀ α ∈ S, ∀ x : ℝ, ‖iteratedDeriv 2 (q α) x‖ ≤ M2 α)
    (hneg : ∀ x ξ : ℝ, (varCoeffSymbol N S q x ξ).re ≤ 0)
    (P : ℝ[X]) {Δt C_s : ℝ} (hΔt : 0 ≤ Δt) (hCs : 0 ≤ C_s)
    (hsub : leftSemiDisc C_s ⊆ absStabilityRegion P)
    (hcfl : Δt * weightedNumericalRadius 1
      (varCoeffStencilOp N S q - (sharpGardingBound S M0 M1 M2 : ℂ) • 1) ≤ C_s) :
    let η := sharpGardingBound S M0 M1 M2
    let K_lip : ℝ := ∑ k ∈ Finset.range (P.natDegree + 1),
      |P.coeff k| * k * (C_s + Δt * η) ^ (k - 1)
    (∀ m : ℕ, weightedOpNorm 1
        ((rkStep P Δt (varCoeffStencilOp N S q - (η : ℂ) • 1)) ^ m) ≤ 1 + Real.sqrt 2) ∧
      (∀ (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ),
        ‖rkIterate P Δt (varCoeffStencilOp N S q) u₀ m‖ ≤
          (1 + Real.sqrt 2) * Real.exp (K_lip * η * (m * Δt)) * ‖u₀‖) := by
  intro η K_lip; obtain ⟨hη_nn, hsemi⟩ :=
    re_varCoeffStencilOp_le_sharpGarding N S q M0 M1 M2 hp hc hb0 hb1 hb2 hneg
  have hres := norm_rkIterate_le_exp_of_semiBounded (Matrix.PosDef.one (n := Fin N) (R := ℂ))
    one_pos (by simp) (by simp) hη_nn P hCs hsub hsemi hΔt hcfl
  exact ⟨hres.1, fun u₀ m ↦ by simpa using hres.2 u₀ m⟩

/-- **Proposition 5.7, numerical-radius CFL corollary** (matching line 1221 + semi-boundedness
shift): stability under $\Delta t (r(Q(x, \mathbb{E}_N)) + \eta) \le \mathcal{C}_s$. -/
theorem variableCoeff_rk_stability_of_numericalRadius (N : ℕ) [NeZero N] (S : Finset ℤ)
    (q : ℤ → ℝ → ℂ) (M0 M1 M2 : ℤ → ℝ) (hp : ∀ α ∈ S, Function.Periodic (q α) 1)
    (hc : ∀ α ∈ S, ContDiff ℝ 2 (q α)) (hb0 : ∀ α ∈ S, ∀ x : ℝ, ‖q α x‖ ≤ M0 α)
    (hb1 : ∀ α ∈ S, ∀ x : ℝ, ‖deriv (q α) x‖ ≤ M1 α)
    (hb2 : ∀ α ∈ S, ∀ x : ℝ, ‖iteratedDeriv 2 (q α) x‖ ≤ M2 α)
    (hneg : ∀ x ξ : ℝ, (varCoeffSymbol N S q x ξ).re ≤ 0)
    (P : ℝ[X]) {Δt C_s : ℝ} (hΔt : 0 ≤ Δt) (hCs : 0 ≤ C_s)
    (hsub : leftSemiDisc C_s ⊆ absStabilityRegion P)
    (hcfl : Δt * (weightedNumericalRadius 1 (varCoeffStencilOp N S q) +
      sharpGardingBound S M0 M1 M2) ≤ C_s) :
    let η := sharpGardingBound S M0 M1 M2
    let K_lip : ℝ := ∑ k ∈ Finset.range (P.natDegree + 1),
      |P.coeff k| * k * (C_s + Δt * η) ^ (k - 1)
    (∀ m : ℕ, weightedOpNorm 1
        ((rkStep P Δt (varCoeffStencilOp N S q - (η : ℂ) • 1)) ^ m) ≤ 1 + Real.sqrt 2) ∧
      (∀ (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ),
        ‖rkIterate P Δt (varCoeffStencilOp N S q) u₀ m‖ ≤
          (1 + Real.sqrt 2) * Real.exp (K_lip * η * (m * Δt)) * ‖u₀‖) := by
  intro η K_lip; set Q := varCoeffStencilOp N S q
  have hη_nn : 0 ≤ η :=
    (re_varCoeffStencilOp_le_sharpGarding N S q M0 M1 M2 hp hc hb0 hb1 hb2 hneg).1
  have hr_shift : weightedNumericalRadius 1 (Q - (η : ℂ) • 1) ≤
      weightedNumericalRadius 1 Q + η := by
    rw [weightedNumericalRadius_one, weightedNumericalRadius_one, Matrix.numericalRadius_def]
    refine csSup_le ⟨_, ⟨_, Matrix.diag_mem_numericalRange _ ⟨0, NeZero.pos N⟩, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩; rcases Matrix.mem_numericalRange_iff.mp hz with ⟨x, hx1, rfl⟩
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_smul, LinearMap.smul_apply,
      inner_smul_right, show ⟪x, (1 : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin x⟫_ℂ = 1 by
        simp [toEuclideanLin, toLpLin_one, inner_self_eq_norm_sq_to_K, hx1], mul_one]
    have h2 := norm_sub_le (⟪x, Q.toEuclideanLin x⟫_ℂ) (η : ℂ)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη_nn] at h2
    linarith [Matrix.norm_le_numericalRadius_of_mem (A := Q)
      ((Matrix.mem_numericalRange_iff (A := Q)).mpr ⟨x, hx1, rfl⟩)]
  exact variableCoeff_rk_stability N S q M0 M1 M2 hp hc hb0 hb1 hb2 hneg P hΔt hCs hsub
    ((mul_le_mul_of_nonneg_left hr_shift hΔt).trans hcfl)

/-! ### Source Discrepancy Counterexamples (Equations (5.9) and (5.11)) -/

private lemma sum_fin_two_support {N : ℕ} {M' : Type*} [AddCommMonoid M'] {i0 i1 : Fin N}
    (hi : i0 ≠ i1) (F : Fin N → M') (hF : ∀ i, i ≠ i0 → i ≠ i1 → F i = 0) :
    ∑ i : Fin N, F i = F i0 + F i1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← Finset.add_sum_erase _ _
    (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i1⟩), Finset.sum_eq_zero fun i h ↦ hF i
      (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 (Finset.mem_erase.mp h).1, add_zero]
private lemma strayDx_sin_derivs (N : ℕ) : let f : ℝ → ℂ :=
      fun x ↦ (((N : ℝ) / (8 * Real.pi ^ 2) * Real.sin (2 * Real.pi * x) : ℝ) : ℂ)
    (∀ x, f (x + 1) = f x) ∧ ContDiff ℝ 2 f ∧ (∀ x, ‖f x‖ ≤ (N : ℝ) / (8 * Real.pi ^ 2) ∧
      ‖deriv f x‖ ≤ (N : ℝ) / (4 * Real.pi) ∧ ‖iteratedDeriv 2 f x‖ ≤ (N : ℝ) / 2) := by
  intro f; have hlin : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x :=
    fun x ↦ by simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hd1 : ∀ x, deriv f x =
      (((N : ℝ) / (4 * Real.pi) * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := fun x ↦ by
    have hc : HasDerivAt f _ x := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      (((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x (hlin x)).const_mul
        ((N : ℝ) / (8 * Real.pi ^ 2)))
    rw [hc.deriv, Complex.ofRealCLM_apply]; congr 1; field_simp [Real.pi_ne_zero]; ring
  have hd2 : ∀ x, iteratedDeriv 2 f x =
      (-((N : ℝ) / 2 * Real.sin (2 * Real.pi * x) : ℝ) : ℂ) := fun x ↦ by
    have hc : HasDerivAt (fun t ↦ (((N : ℝ) / (4 * Real.pi) * Real.cos (2 * Real.pi * t) : ℝ) :
        ℂ)) _ x := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (((Real.hasDerivAt_cos
      (2 * Real.pi * x)).comp x (hlin x)).const_mul ((N : ℝ) / (4 * Real.pi)))
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv f = fun t ↦
      (((N : ℝ) / (4 * Real.pi) * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) from funext hd1, hc.deriv,
      Complex.ofRealCLM_apply, ← Complex.ofReal_neg]; congr 1; field_simp [Real.pi_ne_zero]; ring
  refine ⟨fun x ↦ by dsimp only [f]; rw [mul_add, mul_one, Real.sin_add_two_pi],
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul contDiff_id))), fun x ↦ ⟨?_, ?_, ?_⟩⟩ <;> (
      simp only [f, hd1, hd2, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right (by positivity)
        (by first | exact Real.abs_sin_le_one _ | exact Real.abs_cos_le_one _))

/-- **Counterexample to the literal $\Delta x$-scaled locality condition in Eq. (5.9)**
(`\label{eq:local-stencil}`, line 1172): for $S = \{-1, 1\}$ and
$q_N(1, x) = -q_N(-1, x) = \frac{N}{8\pi^2} \sin(2\pi x)$, every symbol $\widehat{Q}_N(x, \xi)$
is purely imaginary ($\mathrm{Re}\,\widehat{Q}_N = 0$), and the literal $\Delta x$-weighted $C^2$
sum $\frac{1}{N} \sum_{\alpha \in S} \alpha^2 (M_{0,\alpha} + M_{1,\alpha} + M_{2,\alpha})$ is
uniformly bounded by $2$, yet the discrete Rayleigh quotient of $Q_N(x, \mathbb{E}_N)$ diverges as
$\Omega(N)$, violating $Q_N^* + Q_N \le 2 B \mathbb{I}$ for every constant $B$. -/
theorem literal_local_stencil_stray_dx_counterexample :
    let S : Finset ℤ := {-1, 1}
    let q_N : ℕ → ℤ → ℝ → ℂ := fun N α x ↦
      if α = 1 then (((N : ℝ) / (8 * Real.pi ^ 2) * Real.sin (2 * Real.pi * x) : ℝ) : ℂ)
      else if α = -1 then -(((N : ℝ) / (8 * Real.pi ^ 2) * Real.sin (2 * Real.pi * x) : ℝ) : ℂ)
      else 0
    let M0_N : ℕ → ℝ := fun N ↦ (N : ℝ) / (8 * Real.pi ^ 2)
    let M1_N : ℕ → ℝ := fun N ↦ (N : ℝ) / (4 * Real.pi)
    let M2_N : ℕ → ℝ := fun N ↦ (N : ℝ) / 2
    (∀ (N : ℕ) [NeZero N], ∀ α ∈ S, Function.Periodic (q_N N α) 1) ∧
      (∀ (N : ℕ) [NeZero N], ∀ α ∈ S, ContDiff ℝ 2 (q_N N α)) ∧
      (∀ (N : ℕ) [NeZero N], ∀ α ∈ S, ∀ x : ℝ,
        ‖q_N N α x‖ ≤ M0_N N ∧ ‖deriv (q_N N α) x‖ ≤ M1_N N ∧
          ‖iteratedDeriv 2 (q_N N α) x‖ ≤ M2_N N) ∧
      (∀ (N : ℕ) [NeZero N], ∀ x ξ : ℝ, (varCoeffSymbol N S (q_N N) x ξ).re = 0) ∧
      (∀ (N : ℕ) [NeZero N],
        (1 / (N : ℝ)) * ∑ α ∈ S, (α : ℝ) ^ 2 * (M0_N N + M1_N N + M2_N N) ≤ 2) ∧
      (∀ B : ℝ, ∃ N : ℕ, ∃ _ : NeZero N,
        ¬ ((varCoeffStencilOp N S (q_N N))ᴴ * 1 + 1 * varCoeffStencilOp N S (q_N N) ≤
          (2 * B : ℝ) • 1)) := by
  dsimp only; let f : ℕ → ℝ → ℂ :=
    fun N x ↦ (((N : ℝ) / (8 * Real.pi ^ 2) * Real.sin (2 * Real.pi * x) : ℝ) : ℂ)
  have hfn : ∀ N, (fun t ↦ if (-1 : ℤ) = 1 then f N t else if (-1 : ℤ) = -1 then -f N t else
      0) = -f N ∧ (fun t ↦ if (1 : ℤ) = 1 then f N t else if (1 : ℤ) = -1 then -f N t else
      0) = f N := fun _ ↦ ⟨funext fun _ ↦ by simp, funext fun _ ↦ by simp⟩
  refine ⟨fun N _ α hα x ↦ ?_, fun N _ α hα ↦ ?_, fun N _ α hα x ↦ ?_, fun N _ x ξ ↦ ?_,
    fun N _ ↦ ?_, fun B ↦ ?_⟩
  · obtain rfl | rfl := by simpa using hα
    · simpa [(by decide : (-1 : ℤ) ≠ 1)] using congrArg Neg.neg ((strayDx_sin_derivs N).1 x)
    · simpa using (strayDx_sin_derivs N).1 x
  · obtain rfl | rfl := by simpa using hα
    · exact (hfn N).1 ▸ (strayDx_sin_derivs N).2.1.neg
    · exact (hfn N).2 ▸ (strayDx_sin_derivs N).2.1
  · have hb := (strayDx_sin_derivs N).2.2 x; obtain rfl | rfl := by simpa using hα
    · change ‖(-f N) x‖ ≤ _ ∧ ‖deriv _ x‖ ≤ _ ∧ ‖iteratedDeriv 2 _ x‖ ≤ _
      rw [(hfn N).1, Pi.neg_apply, norm_neg, congrFun deriv.neg' x, norm_neg,
        iteratedDeriv_neg, norm_neg]; exact hb
    · change ‖f N x‖ ≤ _ ∧ ‖deriv _ x‖ ≤ _ ∧ ‖iteratedDeriv 2 _ x‖ ≤ _; rw [(hfn N).2]; exact hb
  · rw [varCoeffSymbol_def, Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
    simp only [↓reduceIte, (by decide : (-1 : ℤ) ≠ 1), Int.cast_neg, Int.cast_one, mul_neg,
      mul_one, neg_mul, show -(Complex.I * (ξ : ℂ)) = Complex.I * ((-ξ : ℝ) : ℂ) from by
        push_cast; ring, show ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) +
        (Real.sin θ : ℂ) * Complex.I from fun θ ↦ by
        rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin], Real.cos_neg,
      Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N); have hpi2 := Real.two_le_pi
    rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1), show (1 / (N : ℝ)) * (((-1 : ℤ) : ℝ) ^ 2 *
      ((N : ℝ) / (8 * Real.pi ^ 2) + (N : ℝ) / (4 * Real.pi) + (N : ℝ) / 2) + ((1 : ℤ) : ℝ) ^ 2 *
      ((N : ℝ) / (8 * Real.pi ^ 2) + (N : ℝ) / (4 * Real.pi) + (N : ℝ) / 2)) = 2 * (1 /
      (8 * Real.pi ^ 2) + 1 / (4 * Real.pi) + 1 / 2) by push_cast; field_simp [hNne]; ring]
    linarith [one_div_le_one_div_of_le (by norm_num) (by nlinarith : (32 : ℝ) ≤ 8 * Real.pi ^ 2),
      one_div_le_one_div_of_le (by norm_num) (by linarith : (8 : ℝ) ≤ 4 * Real.pi)]
  · obtain ⟨M, hM⟩ := exists_nat_gt (16 * Real.pi * (max B 0 + 1))
    let N : ℕ := max 6 M; have hN6 : 6 ≤ N := le_max_left _ _; have : NeZero N := ⟨by omega⟩
    refine ⟨N, this, fun hle ↦ ?_⟩
    let q : ℤ → ℝ → ℂ := fun α x ↦ if α = 1 then f N x else if α = -1 then -f N x else 0
    let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
    have h1fin : ((1 : ℤ) : Fin N) = i1 := by
      ext; simp [i1, Fin.val_intCast, Int.emod_eq_of_lt (by omega) (by omega : (1 : ℤ) < N)]
    let u : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single i0 1 - EuclideanSpace.single i1 1
    have hu_sq : ‖u‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, sum_fin_two_support hi01 (fun i ↦ ‖u.ofLp i‖ ^ 2)
        fun i h0 h1 ↦ by simp [u, h0, h1]]; simp [u, hi01, hi01.symm]; norm_num
    have hre_le := re_inner_le_of_semiBounded hle u
    have hinner_eq : (⟪u, (varCoeffStencilOp N {-1, 1} q).toEuclideanLin u⟫_ℂ).re =
        (N : ℝ) ^ 2 / (8 * Real.pi ^ 2) * Real.sin (2 * Real.pi / (N : ℝ)) := by
      rw [inner_varCoeffStencilOp_eq, Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
      have hfx0 : f N (periodicGridPoint N i0) = 0 := by simp [f, periodicGridPoint_apply, i0]
      have hu_term : ∀ (c : ℂ) (α : ℤ), ∑ i : Fin N, (c * f N (periodicGridPoint N i)) *
          star (u i) * u (i + (α : Fin N)) = -c * f N (periodicGridPoint N i1) *
          u (i1 + (α : Fin N)) := fun c α ↦ by
        rw [sum_fin_two_support hi01 _ fun i h0 h1 ↦ by simp [u, h0, h1]]
        simp [-periodicGridPoint_apply, u, hi01, hi01.symm, hfx0]
      simp only [show ∀ x, q (-1) x = (-1 : ℂ) * f N x from fun _ ↦ by simp [q],
        show ∀ x, q 1 x = (1 : ℂ) * f N x from fun _ ↦ by simp [q]]
      rw [hu_term (-1) (-1), hu_term 1 1, show i1 + ((-1 : ℤ) : Fin N) = i0 by
          rw [fin_intCast_neg, h1fin]; exact add_neg_cancel i1, show u i0 = 1 by simp [u, hi01],
        show u (i1 + ((1 : ℤ) : Fin N)) = 0 by simp [u, h1fin, Fin.ext_iff, i0, i1, Fin.val_add,
          Nat.mod_eq_of_lt (by omega : 2 < N)]]
      simp only [f, periodicGridPoint_apply, i1, Nat.cast_one, one_div, mul_zero, add_zero,
        neg_neg, one_mul, mul_one]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, ← div_eq_mul_inv]
      ring
    have hsin_lb : Real.pi / (N : ℝ) ≤ Real.sin (2 * Real.pi / (N : ℝ)) := by
      have hderiv : ∀ x ∈ interior (Set.Icc (0 : ℝ) (Real.pi / 3)),
          (1 / 2 : ℝ) ≤ deriv Real.sin x := fun x hx ↦ by
        rw [Real.deriv_sin, ← Real.cos_pi_div_three]; exact Real.cos_le_cos_of_nonneg_of_le_pi
          (interior_subset hx).1 (by linarith [Real.pi_pos]) (interior_subset hx).2
      have hmv := (convex_Icc (0 : ℝ) (Real.pi / 3)).mul_sub_le_image_sub_of_le_deriv
        Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn hderiv 0
        (Set.left_mem_Icc.mpr (by positivity)) (2 * Real.pi / (N : ℝ)) ⟨by positivity,
          (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 6)
            (by exact_mod_cast hN6)).trans_eq (by ring)⟩ (by positivity)
      simp only [Real.sin_zero, sub_zero] at hmv
      rwa [show (1 / 2 : ℝ) * (2 * Real.pi / (N : ℝ)) = Real.pi / (N : ℝ) by ring] at hmv
    have hray_lb : (N : ℝ) / (8 * Real.pi) ≤ (N : ℝ) ^ 2 / (8 * Real.pi ^ 2) *
        Real.sin (2 * Real.pi / (N : ℝ)) := (mul_le_mul_of_nonneg_left hsin_lb
      (by positivity)).trans_eq' (by field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0),
        Real.pi_ne_zero])
    have hN_gt : 2 * (max B 0 + 1) < (N : ℝ) / (8 * Real.pi) := (lt_div_iff₀ (by positivity)).mpr
      (by linarith [lt_of_lt_of_le hM (by exact_mod_cast le_max_right 6 M : (M : ℝ) ≤ N)])
    rw [hinner_eq, hu_sq] at hre_le; linarith [le_max_left B 0]

private lemma aeval_mulVec_of_eigvec {n : Type*} [Fintype n] [DecidableEq n]
    (P : ℝ[X]) (A : Matrix n n ℂ) (c : ℂ) (v : n → ℂ) (hv : A *ᵥ v = c • v) :
    Polynomial.aeval A P *ᵥ v = Polynomial.aeval c P • v := by
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = (c ^ k) • v := fun k ↦ by induction k with
    | zero => simp | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul,
      ih, smul_smul, mul_comm, ← pow_succ]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.add_mulVec, add_smul, hp, hq]
  | monomial k a => simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow k]; ext i; simp [Complex.real_smul]; ring
private lemma rk_eigvec_norm_pair {N : ℕ} (P : ℝ[X]) (Δt : ℝ) (Q : Matrix (Fin N) (Fin N) ℂ)
    (u₀ : EuclideanSpace ℂ (Fin N)) (lam : ℂ) (hQ : Q *ᵥ u₀.ofLp = lam • u₀.ofLp) :
    rkStep P Δt Q *ᵥ u₀.ofLp = Polynomial.aeval ((Δt : ℂ) * lam) P • u₀.ofLp ∧
      ‖rkIterate P Δt Q u₀ 1‖ = ‖Polynomial.aeval ((Δt : ℂ) * lam) P‖ * ‖u₀‖ ∧
      ‖(Polynomial.aeval Q P).toEuclideanLin u₀‖ = ‖Polynomial.aeval lam P‖ * ‖u₀‖ := by
  have hn : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (c : ℂ), A *ᵥ u₀.ofLp = c • u₀.ofLp →
      ‖A.toEuclideanLin u₀‖ = ‖c‖ * ‖u₀‖ := fun A c h ↦ by
    rw [show A.toEuclideanLin u₀ = c • u₀ from by ext i; exact congrFun h i, norm_smul]
  have hs := rkStep_apply P Δt Q ▸ aeval_mulVec_of_eigvec P ((Δt : ℝ) • Q) ((Δt : ℂ) * lam)
    u₀.ofLp (by rw [Matrix.smul_mulVec, hQ]; ext i; simp [Complex.real_smul, mul_assoc])
  exact ⟨hs, by rw [rkIterate_apply, pow_one]; exact hn _ _ hs,
    hn _ _ (aeval_mulVec_of_eigvec P Q lam u₀.ofLp hQ)⟩
private lemma missing_dt_witness_setup :
    let S : Finset ℤ := {0, 1}
    let q : ℤ → ℝ → ℂ := fun α _ ↦ if α = 0 then -(1 : ℂ) else if α = 1 then 1 else 0
    let Q := varCoeffStencilOp 2 S q; let u₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
    (∀ x ξ : ℝ, (varCoeffSymbol 2 S q x ξ).re ≤ 0) ∧
      (∀ x ξ : ℝ, ‖((1 / 4 : ℝ) : ℂ) * varCoeffSymbol 2 S q x ξ‖ ≤ Real.sqrt 3) ∧
      Q *ᵥ u₀.ofLp = (-4 : ℂ) • u₀.ofLp ∧ 0 < ‖u₀‖ ∧ Real.sqrt 2 < 3 / 2 := by
  intro S q Q u₀
  have hQ_eq : Q = periodicOneSidedDiff 2 (1 / 2 : ℝ) 1 := by
    rw [show Q = varCoeffStencilOp 2 S q from rfl, varCoeffStencilOp_eq_frozen_at,
      periodicOneSidedDiff_eq_periodicStencilOp]; dsimp only [S]; norm_num
  refine ⟨fun x ξ ↦ by rw [varCoeffSymbol_frozen_eq]; simpa [S, q] using
      periodicOneSidedDiff_symbol_re_nonpos zero_le_one (by norm_num) ξ, fun x ξ ↦ ?_, ?_, ?_, ?_⟩
  · have h1 := periodicOneSidedDiff_symbol ((2 : ℕ) : ℝ)⁻¹ 1 ξ
    have hq1 : (fun α : ℤ ↦ if α = 0 then -((1 : ℝ) : ℂ)
        else if α = 1 then ((1 : ℝ) : ℂ) else 0) = (q · x) := funext fun α ↦ by simp [q]
    rw [varCoeffSymbol_frozen_eq, show S = {0, 1} from rfl, ← hq1, h1, ← mul_assoc,
      show ((1 / 4 : ℝ) : ℂ) * ((1 / ((2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by
        push_cast; norm_num,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hexp : ‖Complex.exp (Complex.I * (ξ : ℂ)) - 1‖ ≤ 2 := (norm_sub_le _ _).trans
      (by simp [Complex.norm_exp, show (Complex.I * (ξ : ℂ)).re = 0 by simp]; norm_num)
    linarith [Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 3)]
  · rw [hQ_eq]; ext i; fin_cases i <;> simp [u₀, periodicOneSidedDiff_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, periodicShift_apply] <;> norm_num
  · have hsq : ‖u₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u₀, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg u₀]
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- **Counterexample to the omitted $\Delta t$ factor in literal Eq. (5.11)**
(`\label{eq:negative-QE-variable}`, line 1207): for $N = 2$, $S = \{0, 1\}$, $q_0 = -1$,
$q_1 = 1$, $\Delta t = 1/2$, and $P = \mathcal{P}_1$, the scheme satisfies
$\mathrm{Re}\,\widehat{Q} \le 0$ and the damped step $\mathcal{P}_1(\Delta t Q)$ is contractive on
$u_0 = (1, -1)$, whereas literal Eq. (5.11) $\mathcal{P}_1(Q)$ amplifies $u_0$ by factor
$3 > 1 + \sqrt{2}$. -/
theorem prop57_missing_dt_in_statement_counterexample :
    let S : Finset ℤ := {0, 1}
    let q : ℤ → ℝ → ℂ := fun α _ ↦ if α = 0 then -(1 : ℂ) else if α = 1 then 1 else 0
    let Q := varCoeffStencilOp 2 S q
    let u₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
    (∀ x ξ : ℝ, (varCoeffSymbol 2 S q x ξ).re ≤ 0) ∧
      Polynomial.aeval Q rkPoly1 ≠ rkStep rkPoly1 (1 / 2) Q ∧
      ‖rkIterate rkPoly1 (1 / 2) Q u₀ 1‖ = ‖u₀‖ ∧
      ‖(Polynomial.aeval Q rkPoly1).toEuclideanLin u₀‖ = 3 * ‖u₀‖ ∧
      (1 + Real.sqrt 2) * ‖u₀‖ < ‖(Polynomial.aeval Q rkPoly1).toEuclideanLin u₀‖ := by
  intro S q Q u₀; obtain ⟨hsym, _, heig, hnorm_pos, hsqrt2⟩ := missing_dt_witness_setup
  obtain ⟨hs, h1, h3⟩ := rk_eigvec_norm_pair rkPoly1 (1 / 2) Q u₀ (-4) heig
  have h3' : ‖(Polynomial.aeval Q rkPoly1).toEuclideanLin u₀‖ = 3 * ‖u₀‖ := by
    rw [h3, aeval_rkPoly1, show (1 : ℂ) + (-4 : ℂ) = -3 by norm_num]; simp
  refine ⟨hsym, fun heq ↦ ?_, ?_, h3', h3'.symm ▸ mul_lt_mul_of_pos_right (by linarith) hnorm_pos⟩
  · have hmul := congrArg (· *ᵥ u₀.ofLp) heq
    rw [aeval_mulVec_of_eigvec rkPoly1 Q (-4) u₀.ofLp heig, hs,
      show ((1 / 2 : ℝ) : ℂ) * (-4 : ℂ) = -2 by norm_num, aeval_rkPoly1, aeval_rkPoly1] at hmul
    have h0 := congrFun hmul 0; simp [u₀] at h0
  · rw [h1, show ((1 / 2 : ℝ) : ℂ) * (-4 : ℂ) = -2 by norm_num, aeval_rkPoly1,
      show (1 : ℂ) + (-2 : ℂ) = -1 by norm_num, norm_neg, norm_one, one_mul]

/-- Companion RK3 witness for the omitted $\Delta t$ factor in literal Eq. (5.11) where all
hypotheses of Proposition 5.7—including `leftSemiDisc (Real.sqrt 3) ⊆ absStabilityRegion rkPoly3`
and the CFL condition $\Delta t |\widehat{Q}(x, \xi)| \le \sqrt{3}$—hold simultaneously:
with $\Delta t = 1/4$, $\mathcal{P}_3(\Delta t Q) u_0 = \tfrac{1}{3} u_0$ whereas literal Eq.
(5.11) $\mathcal{P}_3(Q) u_0 = -\tfrac{17}{3} u_0$ exceeds $(1 + \sqrt{2}) |u_0|$. -/
theorem prop57_missing_dt_rk3_counterexample :
    let S : Finset ℤ := {0, 1}
    let q : ℤ → ℝ → ℂ := fun α _ ↦ if α = 0 then -(1 : ℂ) else if α = 1 then 1 else 0
    let Q := varCoeffStencilOp 2 S q
    let u₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
    leftSemiDisc (Real.sqrt 3) ⊆ absStabilityRegion rkPoly3 ∧
      (∀ x ξ : ℝ, (varCoeffSymbol 2 S q x ξ).re ≤ 0) ∧
      (∀ x ξ : ℝ, ‖((1 / 4 : ℝ) : ℂ) * varCoeffSymbol 2 S q x ξ‖ ≤ Real.sqrt 3) ∧
      ‖rkIterate rkPoly3 (1 / 4) Q u₀ 1‖ = (1 / 3 : ℝ) * ‖u₀‖ ∧
      ‖(Polynomial.aeval Q rkPoly3).toEuclideanLin u₀‖ = (17 / 3 : ℝ) * ‖u₀‖ ∧
      (1 + Real.sqrt 2) * ‖u₀‖ < ‖(Polynomial.aeval Q rkPoly3).toEuclideanLin u₀‖ := by
  intro S q Q u₀; obtain ⟨hsym, hcfl, heig, hnorm_pos, hsqrt2⟩ := missing_dt_witness_setup
  obtain ⟨_, h1, h3⟩ := rk_eigvec_norm_pair rkPoly3 (1 / 4) Q u₀ (-4) heig
  have h3' : ‖(Polynomial.aeval Q rkPoly3).toEuclideanLin u₀‖ = (17 / 3 : ℝ) * ‖u₀‖ := by
    rw [h3, aeval_rkPoly3, show (1 : ℂ) + (-4 : ℂ) + (1 / 2 : ℝ) • (-4 : ℂ) ^ 2 +
        (1 / 6 : ℝ) • (-4 : ℂ) ^ 3 = (-17 / 3 : ℂ) by simp [Complex.real_smul]; norm_num,
      norm_div, norm_neg, Complex.norm_ofNat, Complex.norm_ofNat]
  exact ⟨leftSemiDisc_sqrt_three_subset_rkPoly3, hsym, hcfl, by
    rw [h1, show ((1 / 4 : ℝ) : ℂ) * (-4 : ℂ) = -1 by norm_num, aeval_rkPoly3, show (1 : ℂ) +
        (-1 : ℂ) + (1 / 2 : ℝ) • (-1 : ℂ) ^ 2 + (1 / 6 : ℝ) • (-1 : ℂ) ^ 3 = (1 / 3 : ℂ) by
        simp [Complex.real_smul]; norm_num, one_div, norm_inv, Complex.norm_ofNat, one_div],
    h3', h3'.symm ▸ mul_lt_mul_of_pos_right (by linarith) hnorm_pos⟩

end Papers.arxiv_2312_15546
