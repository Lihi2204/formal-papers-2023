module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Wilder Lavington, Sharan Vaswani,
   Reza Babanezhad, Mark Schmidt, Nicolas Le Roux, "Target-based Surrogates for Stochastic
   Optimization", arXiv:2302.02607 (v2), https://arxiv.org/abs/2302.02607v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Target-based Surrogates for Stochastic Optimization: Appendix D.5 Helper Lemmas

Analytic inequalities, exponential step-size sums, telescoping product-sum identities, and the
quadratic recursion upper bound of Appendix D.5 for `arXiv:2302.02607v2` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2302_02607.expStepFactor`: exponential step-size base factor
  `α = (β / T) ^ (1 / T)` together with positivity, `< 1`, power, and inverse-logarithm lemmas.
- `Papers.arxiv_2302_02607.one_div_sub_one_le_two_div_log`: `1 / (x - 1) ≤ 2 / ln x` for `x > 1`.
- `Papers.arxiv_2302_02607.exp_neg_le_div_exp_rpow`, `exp_neg_le_sq_div_exp_sq`:
  `exp(-x) ≤ (γ / (e x)) ^ γ` for `x, γ > 0` and its `γ = 2` specialization.
- `Papers.arxiv_2302_02607.expStepFactor_pow_succ_div_one_sub_le`, `sum_expStepFactor_pow_ge`:
  geometric tail bound and lower bound on `A = ∑_{t=1}^T α^t`.
- `Papers.arxiv_2302_02607.sum_sq_mul_exp_neg_tail_le`: upper bound on the exponential step-size
  variance sum `B_T`.
- `Papers.arxiv_2302_02607.sum_exp_neg_tail_Icc_le_card`, `sum_exp_neg_tail_Icc_le_mul_exp`,
  `sum_exp_neg_strict_tail_le_card`, `sum_exp_neg_strict_tail_le_mul_exp`,
  `lemma_C_bound_printed_counterexample`: repaired sharp bounds on `C_T` and concrete
  counterexample to the printed RHS of `lemma:C-bound`.
- `Papers.arxiv_2302_02607.prod_one_sub_add_sum_mul_prod`,
  `prod_one_sub_add_sum_mul_prod_range`: finite telescoping identity
  `∏_{t=1}^T (1 - α_t) + ∑_{t=1}^T α_t ∏_{i=t+1}^T (1 - α_i) = 1`.
- `Papers.arxiv_2302_02607.schmidt_quadratic_recursion_bound`,
  `schmidt_quadratic_recursion_bound_add_sqrt`: Schmidt-Le Roux-Bach quadratic recursion bound.

## Source correspondence

- `Appendix/Proofs.tex` (`lem:ineq1`, lines 407-420): `one_div_sub_one_le_two_div_log`.
- `Appendix/Proofs.tex` (`lem:ineq2`, lines 423-449): `exp_neg_le_div_exp_rpow`,
  `exp_neg_le_sq_div_exp_sq`.
- `Appendix/Proofs.tex` (`lemma:A-bound`, `ineq:lemma-A-bound`, lines 451-473):
  `expStepFactor_pow_succ_div_one_sub_le`, `sum_expStepFactor_pow_ge`.
- `Appendix/Proofs.tex` (`lemma:B-bound`, lines 475-507): `sum_sq_mul_exp_neg_tail_le`.
- `Appendix/Proofs.tex` (`lemma:C-bound`, lines 509-529): `sum_exp_neg_tail_Icc_le_card`,
  `sum_exp_neg_tail_Icc_le_mul_exp`, `sum_exp_neg_strict_tail_le_card`,
  `sum_exp_neg_strict_tail_le_mul_exp`, `lemma_C_bound_printed_counterexample`.
- `Appendix/Proofs.tex` (`lem:sum-prod-eq`, lines 532-551): `prod_one_sub_add_sum_mul_prod`,
  `prod_one_sub_add_sum_mul_prod_range`.
- `Appendix/Proofs.tex` (`lem:slb_upperbound`, lines 555-599):
  `schmidt_quadratic_recursion_bound`, `schmidt_quadratic_recursion_bound_add_sqrt`.

## Formalization Notes

In `Appendix/Proofs.tex` (`lemma:C-bound`, line 527), the final equality rewrites the `T`-term
constant sum `∑_{t=1}^T exp(2 β / (ζ ln(T / β))) = T exp(2 β / (ζ ln(T / β)))` as
`exp(2 β ln(T) / (ζ ln(T / β)))` instead of `exp(ln(T) + 2 β / (ζ ln(T / β)))`. At `T = 4`,
`β = 1`, `ζ = 8`, the printed bound is strictly smaller than the left-hand sum
(`lemma_C_bound_printed_counterexample`). Both the proof's corrected bound
`T * exp(2 β / (ζ ln(T / β)))` and the sharper bound `T` (from nonnegativity of `∑ α^i`) are
proved here; see `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_02607

open Set
open scoped BigOperators

/-! ### Exponential step-size factor -/

/-- The exponential step-size base factor `α := (β / T) ^ (1 / T)` for horizon `T` and parameter
`β`. -/
def expStepFactor (β : ℝ) (T : ℕ) : ℝ :=
  (β / (T : ℝ)) ^ (1 / (T : ℝ))

theorem expStepFactor_def (β : ℝ) (T : ℕ) :
    expStepFactor β T = (β / (T : ℝ)) ^ (1 / (T : ℝ)) := by rfl

/-- For `1 ≤ T` and `0 < β`, the exponential step-size factor `expStepFactor β T` is strictly
positive. -/
theorem expStepFactor_pos {β : ℝ} {T : ℕ} (hT : 1 ≤ T) (hβ0 : 0 < β) :
    0 < expStepFactor β T := by
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  rw [expStepFactor_def]
  exact Real.rpow_pos_of_pos (div_pos hβ0 hT0) _

/-- For `1 ≤ T` and `0 < β < T`, the exponential step-size factor satisfies
`expStepFactor β T < 1`. -/
theorem expStepFactor_lt_one {β : ℝ} {T : ℕ} (hT : 1 ≤ T) (hβ0 : 0 < β) (hβT : β < (T : ℝ)) :
    expStepFactor β T < 1 := by
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  rw [expStepFactor_def]
  exact Real.rpow_lt_one (div_nonneg hβ0.le hT0.le) ((div_lt_one hT0).mpr hβT) (one_div_pos.mpr hT0)

/-- For `1 ≤ T` and `0 < β < T`, the reciprocal `(expStepFactor β T)⁻¹` is strictly greater than
`1`. -/
theorem one_lt_inv_expStepFactor {β : ℝ} {T : ℕ} (hT : 1 ≤ T) (hβ0 : 0 < β)
    (hβT : β < (T : ℝ)) :
    1 < (expStepFactor β T)⁻¹ :=
  (one_lt_inv₀ (expStepFactor_pos hT hβ0)).mpr (expStepFactor_lt_one hT hβ0 hβT)

/-- Raising `expStepFactor β T` to the `T`-th power recovers `β / T` when `1 ≤ T` and `0 < β`. -/
theorem expStepFactor_pow_eq_div {β : ℝ} {T : ℕ} (hT : 1 ≤ T) (hβ0 : 0 < β) :
    (expStepFactor β T) ^ T = β / (T : ℝ) := by
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  rw [expStepFactor_def, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hβ0.le hT0.le),
    one_div_mul_cancel hT0.ne', Real.rpow_one]

/-- For `1 ≤ T` and `0 < β`, `ln ((expStepFactor β T)⁻¹) = ln (T / β) / T`. -/
theorem log_inv_expStepFactor {β : ℝ} {T : ℕ} (hT : 1 ≤ T) (hβ0 : 0 < β) :
    Real.log (expStepFactor β T)⁻¹ = Real.log ((T : ℝ) / β) / (T : ℝ) := by
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  rw [expStepFactor_def, Real.log_inv, Real.log_rpow (div_pos hβ0 hT0),
    Real.log_div hβ0.ne' hT0.ne', Real.log_div hT0.ne' hβ0.ne']
  ring

private lemma one_sub_le_log_inv {x : ℝ} (hx : 0 < x) : 1 - x ≤ Real.log x⁻¹ := by
  rw [Real.log_inv]; linarith [Real.log_le_sub_one_of_pos hx]

private lemma geom_sum_Icc_of_ne_one {α : ℝ} (hα : α ≠ 1) {k T : ℕ} (hk : k ≤ T + 1) :
    ∑ i ∈ Finset.Icc k T, α ^ i = (α ^ k - α ^ (T + 1)) / (1 - α) := by
  have hIcc : Finset.Icc k T = Finset.Ico k (T + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, geom_sum_Ico' hα hk]

private lemma card_Icc_one {T : ℕ} (hT : 1 ≤ T) : (Finset.Icc 1 T).card = T := by
  rw [Nat.card_Icc]; omega

private lemma Icc_succ_right_of_le {a b : ℕ} (hab : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-! ### Elementary logarithmic and exponential inequalities -/

/-- For every `x > 1`, `1 / (x - 1) ≤ 2 / ln x`. -/
theorem one_div_sub_one_le_two_div_log {x : ℝ} (hx : 1 < x) :
    1 / (x - 1) ≤ 2 / Real.log x := by
  let f : ℝ → ℝ := fun t ↦ 2 * t - 2 - Real.log t
  have hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt f (2 - t⁻¹) t := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u - 2) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ) |>.sub_const 2
    exact h1.sub (Real.hasDerivAt_log ht0.ne')
  have hmono : StrictMonoOn f (Ici 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t ↦ 2 - t⁻¹) (convex_Ici 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by linarith [inv_le_one_of_one_le₀ (interior_subset ht)])
  have hf1 : f 1 = 0 := by simp [f]
  have hfx : 0 < f x := hf1 ▸ hmono (le_rfl : (1 : ℝ) ∈ Ici 1) hx.le hx
  rw [div_le_div_iff₀ (sub_pos.mpr hx) (Real.log_pos hx)]
  dsimp [f] at hfx; linarith

/-- For all `x > 0` and `γ > 0`, `exp (-x) ≤ (γ / (e * x)) ^ γ`. -/
theorem exp_neg_le_div_exp_rpow {x γ : ℝ} (hx : 0 < x) (hγ : 0 < γ) :
    Real.exp (-x) ≤ (γ / (Real.exp 1 * x)) ^ γ := by
  have hex : 0 < Real.exp 1 * x := mul_pos (Real.exp_pos 1) hx
  let g : ℝ → ℝ := fun t ↦ t * Real.log t - t * Real.log (Real.exp 1 * x)
  have hg_log : Real.log (Real.exp 1 * x) = 1 + Real.log x := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hx.ne', Real.log_exp]
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt g (Real.log t - Real.log x) t := fun t ht ↦ by
    have hmul : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
    have hlin : HasDerivAt (fun u : ℝ ↦ u * Real.log (Real.exp 1 * x))
        (1 * Real.log (Real.exp 1 * x)) t :=
      (hasDerivAt_id t).mul_const (Real.log (Real.exp 1 * x))
    have hsub := hmul.sub hlin
    have heq : 1 * Real.log t + t * t⁻¹ - 1 * Real.log (Real.exp 1 * x) =
        Real.log t - Real.log x := by rw [mul_inv_cancel₀ ht.ne', hg_log]; ring
    rwa [heq] at hsub
  have hgx : g x = -x := by dsimp [g]; rw [hg_log]; ring
  have hmin : -x ≤ g γ := by
    rw [← hgx]
    rcases le_total γ x with hγx | hxγ
    · have hanti : AntitoneOn g (Ioc 0 x) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ Real.log t - Real.log x)
          (convex_Ioc 0 x) (fun t ht ↦ (hderiv t ht.1).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hderiv t (interior_subset ht).1).hasDerivWithinAt)
          (fun _ ht ↦ sub_nonpos.mpr (Real.log_le_log (interior_subset ht).1
            (interior_subset ht).2))
      exact hanti ⟨hγ, hγx⟩ ⟨hx, le_rfl⟩ hγx
    · have hmono : MonotoneOn g (Ici x) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ Real.log t - Real.log x)
          (convex_Ici x)
          (fun t ht ↦ (hderiv t (lt_of_lt_of_le hx ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hderiv t (lt_of_lt_of_le hx (interior_subset ht))).hasDerivWithinAt)
          (fun _ ht ↦ sub_nonneg.mpr (Real.log_le_log hx (interior_subset ht)))
      exact hmono (le_rfl : x ∈ Ici x) hxγ hxγ
  have hrpow : (γ / (Real.exp 1 * x)) ^ γ = Real.exp (g γ) := by
    rw [Real.rpow_def_of_pos (div_pos hγ hex), Real.log_div hγ.ne' hex.ne']; dsimp [g]; ring_nf
  rw [hrpow]; exact Real.exp_le_exp.mpr hmin

/-- Specialization of `exp_neg_le_div_exp_rpow` to `γ = 2`: for `x > 0`,
`exp (-x) ≤ (2 / (e * x)) ^ 2`. -/
theorem exp_neg_le_sq_div_exp_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ (2 / (Real.exp 1 * x)) ^ 2 := by
  simpa [Real.rpow_two] using exp_neg_le_div_exp_rpow hx two_pos

/-! ### Exponential step-size series bounds (`A`, `B_T`, `C_T`) -/

/-- Geometric tail upper bound for `α = expStepFactor β T`: for `1 ≤ T` and `0 < β < T`,
`α ^ (T + 1) / (1 - α) ≤ 2 * β / ln (T / β)`. -/
theorem expStepFactor_pow_succ_div_one_sub_le {β : ℝ} {T : ℕ} (hT : 1 ≤ T) (hβ0 : 0 < β)
    (hβT : β < (T : ℝ)) :
    (expStepFactor β T) ^ (T + 1) / (1 - expStepFactor β T) ≤
      2 * β / Real.log ((T : ℝ) / β) := by
  set α := expStepFactor β T
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hα0 : 0 < α := expStepFactor_pos hT hβ0
  have hα1 : α < 1 := expStepFactor_lt_one hT hβ0 hβT
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hinv : 1 < α⁻¹ := one_lt_inv_expStepFactor hT hβ0 hβT
  have hlogTβ : 0 < Real.log ((T : ℝ) / β) := Real.log_pos ((one_lt_div hβ0).mpr hβT)
  have hrew : α ^ (T + 1) / (1 - α) = (β / (T : ℝ)) * (1 / (α⁻¹ - 1)) := by
    rw [pow_succ, expStepFactor_pow_eq_div hT hβ0]
    field_simp [hα0.ne', h1α.ne', hT0.ne', sub_ne_zero.mpr hinv.ne']
  have hmul : (β / (T : ℝ)) * (1 / (α⁻¹ - 1)) ≤ (β / (T : ℝ)) * (2 / Real.log α⁻¹) :=
    mul_le_mul_of_nonneg_left (one_div_sub_one_le_two_div_log hinv) (div_nonneg hβ0.le hT0.le)
  have hrhs : (β / (T : ℝ)) * (2 / Real.log α⁻¹) = 2 * β / Real.log ((T : ℝ) / β) := by
    rw [log_inv_expStepFactor hT hβ0]; field_simp [hT0.ne', hlogTβ.ne']
  rw [hrew, ← hrhs]; exact hmul

/-- Lower bound on the geometric step-size sum `A = ∑_{t=1}^T α^t` for `α = expStepFactor β T`,
`1 ≤ T`, and `0 < β < T`. -/
theorem sum_expStepFactor_pow_ge {β : ℝ} {T : ℕ} (hT : 1 ≤ T) (hβ0 : 0 < β)
    (hβT : β < (T : ℝ)) :
    expStepFactor β T * (T : ℝ) / Real.log ((T : ℝ) / β) -
        2 * β / Real.log ((T : ℝ) / β) ≤
      ∑ t ∈ Finset.Icc 1 T, (expStepFactor β T) ^ t := by
  set α := expStepFactor β T
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hα0 : 0 < α := expStepFactor_pos hT hβ0
  have hα1 : α < 1 := expStepFactor_lt_one hT hβ0 hβT
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hlogTβ : 0 < Real.log ((T : ℝ) / β) := Real.log_pos ((one_lt_div hβ0).mpr hβT)
  have hgeom : ∑ t ∈ Finset.Icc 1 T, α ^ t = α / (1 - α) - α ^ (T + 1) / (1 - α) := by
    rw [geom_sum_Icc_of_ne_one hα1.ne (by omega), pow_one, sub_div]
  have htail := expStepFactor_pow_succ_div_one_sub_le hT hβ0 hβT
  have hhead : α * (T : ℝ) / Real.log ((T : ℝ) / β) ≤ α / (1 - α) := by
    have hdiv : α / Real.log α⁻¹ ≤ α / (1 - α) :=
      div_le_div_of_nonneg_left hα0.le h1α (one_sub_le_log_inv hα0)
    have heq : α / Real.log α⁻¹ = α * (T : ℝ) / Real.log ((T : ℝ) / β) := by
      rw [log_inv_expStepFactor hT hβ0]; field_simp [hT0.ne', hlogTβ.ne']
    rwa [heq] at hdiv
  rw [hgeom]; linarith

/-- Upper bound on the variance sum `B_T = ∑_{t=1}^T α^{2t} exp(-(1 / (2 κ)) ∑_{i=t+1}^T α^i)` for
`α = expStepFactor β T`, `1 ≤ T`, `0 < β < T`, and `0 < κ`. -/
theorem sum_sq_mul_exp_neg_tail_le {β κ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hβ0 : 0 < β)
    (hβT : β < (T : ℝ)) (hκ : 0 < κ) :
    (∑ t ∈ Finset.Icc 1 T,
      (expStepFactor β T) ^ (2 * t) *
        Real.exp (-(1 / (2 * κ)) * ∑ i ∈ Finset.Icc (t + 1) T, (expStepFactor β T) ^ i)) ≤
      16 * κ ^ 2 * Real.exp (1 / (2 * κ) * (2 * β / Real.log ((T : ℝ) / β))) *
        (Real.log ((T : ℝ) / β)) ^ 2 /
        ((Real.exp 1) ^ 2 * (expStepFactor β T) ^ 2 * (T : ℝ)) := by
  set α := expStepFactor β T
  set c2 := Real.exp (1 / (2 * κ) * (2 * β / Real.log ((T : ℝ) / β)))
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hα0 : 0 < α := expStepFactor_pos hT hβ0
  have hα1 : α < 1 := expStepFactor_lt_one hT hβ0 hβT
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hc2 : 0 < c2 := Real.exp_pos _
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have htail := expStepFactor_pow_succ_div_one_sub_le hT hβ0 hβT
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      α ^ (2 * t) * Real.exp (-(1 / (2 * κ)) * ∑ i ∈ Finset.Icc (t + 1) T, α ^ i) ≤
        c2 * (16 * κ ^ 2 * (1 - α) ^ 2 / ((Real.exp 1) ^ 2 * α ^ 2)) := by
    intro t ht
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hgeom : ∑ i ∈ Finset.Icc (t + 1) T, α ^ i =
        α ^ (t + 1) / (1 - α) - α ^ (T + 1) / (1 - α) := by
      rw [geom_sum_Icc_of_ne_one hα1.ne (by omega), sub_div]
    have hsum_ge : α ^ (t + 1) / (1 - α) - 2 * β / Real.log ((T : ℝ) / β) ≤
        ∑ i ∈ Finset.Icc (t + 1) T, α ^ i := by rw [hgeom]; linarith
    have h2κ : 0 < 1 / (2 * κ) := by positivity
    have hexp_arg : -(1 / (2 * κ)) * ∑ i ∈ Finset.Icc (t + 1) T, α ^ i ≤
        1 / (2 * κ) * (2 * β / Real.log ((T : ℝ) / β)) +
          -(1 / (2 * κ) * (α ^ (t + 1) / (1 - α))) := by
      linarith [mul_le_mul_of_nonneg_left hsum_ge h2κ.le]
    have hexp1 : Real.exp (-(1 / (2 * κ)) * ∑ i ∈ Finset.Icc (t + 1) T, α ^ i) ≤
        c2 * Real.exp (-(1 / (2 * κ) * (α ^ (t + 1) / (1 - α)))) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp_arg
    have hx_pos : 0 < 1 / (2 * κ) * (α ^ (t + 1) / (1 - α)) := by positivity
    have halg : α ^ (2 * t) *
        (2 / (Real.exp 1 * (1 / (2 * κ) * (α ^ (t + 1) / (1 - α))))) ^ 2 =
        16 * κ ^ 2 * (1 - α) ^ 2 / ((Real.exp 1) ^ 2 * α ^ 2) := by
      rw [pow_mul', pow_succ]
      field_simp [he1.ne', hκ.ne', h1α.ne', hα0.ne', pow_ne_zero t hα0.ne']
      ring
    calc
      α ^ (2 * t) * Real.exp (-(1 / (2 * κ)) * ∑ i ∈ Finset.Icc (t + 1) T, α ^ i)
          ≤ c2 * (α ^ (2 * t) * Real.exp (-(1 / (2 * κ) * (α ^ (t + 1) / (1 - α))))) := by
        linarith [mul_le_mul_of_nonneg_left hexp1 (pow_nonneg hα0.le (2 * t))]
      _ ≤ c2 * (α ^ (2 * t) *
            (2 / (Real.exp 1 * (1 / (2 * κ) * (α ^ (t + 1) / (1 - α))))) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (exp_neg_le_sq_div_exp_sq hx_pos) (pow_nonneg hα0.le _)) hc2.le
      _ = c2 * (16 * κ ^ 2 * (1 - α) ^ 2 / ((Real.exp 1) ^ 2 * α ^ 2)) := by rw [halg]
  have hsum_le : (∑ t ∈ Finset.Icc 1 T,
      α ^ (2 * t) * Real.exp (-(1 / (2 * κ)) * ∑ i ∈ Finset.Icc (t + 1) T, α ^ i)) ≤
      (T : ℝ) * (c2 * (16 * κ ^ 2 * (1 - α) ^ 2 / ((Real.exp 1) ^ 2 * α ^ 2))) := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, card_Icc_one hT, nsmul_eq_mul]
  have h1α_le : 1 - α ≤ Real.log ((T : ℝ) / β) / (T : ℝ) :=
    log_inv_expStepFactor hT hβ0 ▸ one_sub_le_log_inv hα0
  have hsq_le : (1 - α) ^ 2 ≤ (Real.log ((T : ℝ) / β) / (T : ℝ)) ^ 2 :=
    pow_le_pow_left₀ h1α.le h1α_le 2
  calc
    (∑ t ∈ Finset.Icc 1 T,
        α ^ (2 * t) * Real.exp (-(1 / (2 * κ)) * ∑ i ∈ Finset.Icc (t + 1) T, α ^ i))
        ≤ ((T : ℝ) * c2 * 16 * κ ^ 2 / ((Real.exp 1) ^ 2 * α ^ 2)) * (1 - α) ^ 2 :=
      hsum_le.trans_eq (by ring)
    _ ≤ ((T : ℝ) * c2 * 16 * κ ^ 2 / ((Real.exp 1) ^ 2 * α ^ 2)) *
          (Real.log ((T : ℝ) / β) / (T : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = 16 * κ ^ 2 * c2 * (Real.log ((T : ℝ) / β)) ^ 2 /
          ((Real.exp 1) ^ 2 * α ^ 2 * (T : ℝ)) := by
      field_simp [he1.ne', hα0.ne', hT0.ne']

/-! ### Repaired bounds on `C_T` and counterexample to the printed RHS -/

private lemma sum_exp_neg_nonneg_le_card {ζ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hζ : 0 < ζ)
    {s : ℕ → ℝ} (hs : ∀ t ∈ Finset.Icc 1 T, 0 ≤ s t) :
    (∑ t ∈ Finset.Icc 1 T, Real.exp (-(1 / ζ) * s t)) ≤ (T : ℝ) := by
  refine (Finset.sum_le_sum fun t ht ↦ Real.exp_le_one_iff.mpr ?_).trans_eq ?_
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (one_div_nonneg.mpr hζ.le)) (hs t ht)
  · rw [Finset.sum_const, card_Icc_one hT, nsmul_eq_mul, mul_one]

/-- Sharp upper bound `≤ T` on `∑_{t=1}^T exp(-(1 / ζ) ∑_{i=t}^T α^i)` for `1 ≤ T`, `0 < β`,
and `0 < ζ`, using nonnegativity of the geometric tail sum. -/
theorem sum_exp_neg_tail_Icc_le_card {β ζ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hβ0 : 0 < β) (hζ : 0 < ζ) :
    (∑ t ∈ Finset.Icc 1 T,
      Real.exp (-(1 / ζ) * ∑ i ∈ Finset.Icc t T, (expStepFactor β T) ^ i)) ≤ (T : ℝ) :=
  sum_exp_neg_nonneg_le_card hT hζ fun _ _ ↦
    Finset.sum_nonneg fun i _ ↦ pow_nonneg (expStepFactor_pos hT hβ0).le i

/-- Repaired upper bound `≤ T * exp(2 β / (ζ ln(T / β)))` on
`∑_{t=1}^T exp(-(1 / ζ) ∑_{i=t}^T α^i)` for `1 ≤ T`, `0 < β < T`, and `0 < ζ`, following the
geometric tail argument with the `T`-fold sum evaluated accurately. -/
theorem sum_exp_neg_tail_Icc_le_mul_exp {β ζ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hβ0 : 0 < β)
    (hβT : β < (T : ℝ)) (hζ : 0 < ζ) :
    (∑ t ∈ Finset.Icc 1 T,
      Real.exp (-(1 / ζ) * ∑ i ∈ Finset.Icc t T, (expStepFactor β T) ^ i)) ≤
      (T : ℝ) * Real.exp (2 * β / (ζ * Real.log ((T : ℝ) / β))) := by
  set α := expStepFactor β T
  have hα0 : 0 < α := expStepFactor_pos hT hβ0
  have hα1 : α < 1 := expStepFactor_lt_one hT hβ0 hβT
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have htail := expStepFactor_pow_succ_div_one_sub_le hT hβ0 hβT
  calc
    (∑ t ∈ Finset.Icc 1 T, Real.exp (-(1 / ζ) * ∑ i ∈ Finset.Icc t T, α ^ i))
        ≤ ∑ _t ∈ Finset.Icc 1 T, Real.exp (2 * β / (ζ * Real.log ((T : ℝ) / β))) := by
      refine Finset.sum_le_sum fun t ht ↦ Real.exp_le_exp.mpr ?_
      have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
      have hgeom : ∑ i ∈ Finset.Icc t T, α ^ i = α ^ t / (1 - α) - α ^ (T + 1) / (1 - α) := by
        rw [geom_sum_Icc_of_ne_one hα1.ne (by omega), sub_div]
      have hhead_nonneg : 0 ≤ α ^ t / (1 - α) := div_nonneg (pow_nonneg hα0.le t) h1α.le
      have hsum_ge : -(2 * β / Real.log ((T : ℝ) / β)) ≤ ∑ i ∈ Finset.Icc t T, α ^ i := by
        rw [hgeom]; linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (one_div_nonneg.mpr hζ.le)
      have heq : 1 / ζ * (2 * β / Real.log ((T : ℝ) / β)) =
          2 * β / (ζ * Real.log ((T : ℝ) / β)) := by ring
      linarith
    _ = (T : ℝ) * Real.exp (2 * β / (ζ * Real.log ((T : ℝ) / β))) := by
      rw [Finset.sum_const, card_Icc_one hT, nsmul_eq_mul]

/-- Sharp upper bound `≤ T` on the strict-tail sum `C_T = ∑_{t=1}^T exp(-(1 / ζ) ∑_{i=t+1}^T α^i)`
for `1 ≤ T`, `0 < β`, and `0 < ζ`. -/
theorem sum_exp_neg_strict_tail_le_card {β ζ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hβ0 : 0 < β)
    (hζ : 0 < ζ) :
    (∑ t ∈ Finset.Icc 1 T,
      Real.exp (-(1 / ζ) * ∑ i ∈ Finset.Icc (t + 1) T, (expStepFactor β T) ^ i)) ≤ (T : ℝ) :=
  sum_exp_neg_nonneg_le_card hT hζ fun _ _ ↦
    Finset.sum_nonneg fun i _ ↦ pow_nonneg (expStepFactor_pos hT hβ0).le i

/-- Repaired upper bound `≤ T * exp(2 β / (ζ ln(T / β)))` on the strict-tail sum
`C_T = ∑_{t=1}^T exp(-(1 / ζ) ∑_{i=t+1}^T α^i)` for `1 ≤ T`, `0 < β < T`, and `0 < ζ`. -/
theorem sum_exp_neg_strict_tail_le_mul_exp {β ζ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hβ0 : 0 < β)
    (hβT : β < (T : ℝ)) (hζ : 0 < ζ) :
    (∑ t ∈ Finset.Icc 1 T,
      Real.exp (-(1 / ζ) * ∑ i ∈ Finset.Icc (t + 1) T, (expStepFactor β T) ^ i)) ≤
      (T : ℝ) * Real.exp (2 * β / (ζ * Real.log ((T : ℝ) / β))) := by
  have hlogTβ : 0 < Real.log ((T : ℝ) / β) := Real.log_pos ((one_lt_div hβ0).mpr hβT)
  exact (sum_exp_neg_strict_tail_le_card hT hβ0 hζ).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg T) (Real.one_le_exp (by positivity)))

/-- Concrete counterexample at `T = 4`, `β = 1`, `ζ = 8`: all hypotheses `1 ≤ T`, `0 < β < T`,
and `0 < ζ` hold, yet `exp(2 β ln(T) / (ζ ln(T / β)))` is strictly smaller than
`∑_{t=1}^T exp(-(1 / ζ) ∑_{i=t}^T α^i)`. -/
theorem lemma_C_bound_printed_counterexample :
    (1 ≤ (4 : ℕ) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < (4 : ℝ) ∧ (0 : ℝ) < 8) ∧
      Real.exp (2 * 1 * Real.log (4 : ℝ) / (8 * Real.log ((4 : ℝ) / 1))) <
        ∑ t ∈ Finset.Icc 1 4,
          Real.exp (-(1 / (8 : ℝ)) * ∑ i ∈ Finset.Icc t 4, (expStepFactor 1 4) ^ i) := by
  refine ⟨by norm_num, ?_⟩
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hrhs_eq :
      Real.exp (2 * 1 * Real.log (4 : ℝ) / (8 * Real.log ((4 : ℝ) / 1))) = Real.exp (1 / 4) := by
    congr 1; rw [div_one]; field_simp [hlog4.ne']; ring
  have hα0 : 0 < expStepFactor 1 4 := expStepFactor_pos (by decide) zero_lt_one
  have hα1 : expStepFactor 1 4 < 1 := expStepFactor_lt_one (by decide) zero_lt_one (by norm_num)
  have hsum_ge : 4 * Real.exp (-(1 / 2)) ≤
      ∑ t ∈ Finset.Icc 1 4,
        Real.exp (-(1 / (8 : ℝ)) * ∑ i ∈ Finset.Icc t 4, (expStepFactor 1 4) ^ i) := by
    have hconst : ∑ _t ∈ Finset.Icc (1 : ℕ) 4, Real.exp (-(1 / 2)) = 4 * Real.exp (-(1 / 2)) := by
      rw [Finset.sum_const, card_Icc_one (by decide), nsmul_eq_mul]; norm_num
    rw [← hconst]
    refine Finset.sum_le_sum fun t ht ↦ Real.exp_le_exp.mpr ?_
    have htail_le : ∑ i ∈ Finset.Icc t 4, (expStepFactor 1 4) ^ i ≤ 4 := by
      calc
        ∑ i ∈ Finset.Icc t 4, (expStepFactor 1 4) ^ i
            ≤ ∑ i ∈ Finset.Icc 1 4, (expStepFactor 1 4) ^ i :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_left (Finset.mem_Icc.mp ht).1) fun i _ _ ↦ pow_nonneg hα0.le i
        _ ≤ ∑ _i ∈ Finset.Icc (1 : ℕ) 4, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ pow_le_one₀ hα0.le hα1.le
        _ = 4 := by rw [Finset.sum_const, card_Icc_one (by decide), nsmul_eq_mul]; norm_num
    linarith
  have hexp34_lt : Real.exp (3 / 4) < 4 := by
    have hpow4 : (Real.exp (3 / 4)) ^ 4 < (4 : ℝ) ^ 4 := by
      have he3 : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
      have hpow_eq : (Real.exp (3 / 4)) ^ 4 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      rw [hpow_eq]; linarith
    by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hge 4]
  have hexp_lt : Real.exp (1 / 4) < 4 * Real.exp (-(1 / 2)) := by
    have hmul : Real.exp (1 / 4) * Real.exp (1 / 2) <
        (4 * Real.exp (-(1 / 2))) * Real.exp (1 / 2) := by
      have hl : Real.exp (1 / 4) * Real.exp (1 / 2) = Real.exp (3 / 4) := by
        rw [← Real.exp_add]; norm_num
      have hr : (4 * Real.exp (-(1 / 2))) * Real.exp (1 / 2) = 4 := by
        rw [mul_assoc, ← Real.exp_add]; norm_num
      rwa [hl, hr]
    exact lt_of_mul_lt_mul_right hmul (Real.exp_pos _).le
  rw [hrhs_eq]; exact hexp_lt.trans_le hsum_ge

/-! ### Telescoping sum-product identity -/

/-- For any sequence `α : ℕ → ℝ` and horizon `T`,
`(∏_{t=1}^T (1 - α_t)) + ∑_{t=1}^T α_t (∏_{i=t+1}^T (1 - α_i)) = 1`. -/
theorem prod_one_sub_add_sum_mul_prod (α : ℕ → ℝ) (T : ℕ) :
    (∏ t ∈ Finset.Icc 1 T, (1 - α t)) +
      ∑ t ∈ Finset.Icc 1 T, α t * (∏ i ∈ Finset.Icc (t + 1) T, (1 - α i)) = 1 := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hnotin : T + 1 ∉ Finset.Icc 1 T := by simp only [Finset.mem_Icc]; omega
    rw [Icc_succ_right_of_le (by omega), Finset.prod_insert hnotin, Finset.sum_insert hnotin]
    have hempty : Finset.Icc (T + 1 + 1) (T + 1) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    have hsum_split :
        ∑ t ∈ Finset.Icc 1 T, α t * (∏ i ∈ Finset.Icc (t + 1) (T + 1), (1 - α i)) =
          (1 - α (T + 1)) *
            ∑ t ∈ Finset.Icc 1 T, α t * (∏ i ∈ Finset.Icc (t + 1) T, (1 - α i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
      have hnotin_t : T + 1 ∉ Finset.Icc (t + 1) T := by simp only [Finset.mem_Icc]; omega
      rw [Icc_succ_right_of_le (by omega), Finset.prod_insert hnotin_t]; ring
    rw [hempty, Finset.prod_empty, mul_one, hsum_split]
    linear_combination (1 - α (T + 1)) * ih

/-- Zero-indexed `Finset.range` version of `prod_one_sub_add_sum_mul_prod`: for any `α : ℕ → ℝ`
and `T : ℕ`, `(∏_{t < T} (1 - α_t)) + ∑_{t < T} α_t (∏_{t + 1 ≤ i < T} (1 - α_i)) = 1`. -/
theorem prod_one_sub_add_sum_mul_prod_range (α : ℕ → ℝ) (T : ℕ) :
    (∏ t ∈ Finset.range T, (1 - α t)) +
      ∑ t ∈ Finset.range T, α t * (∏ i ∈ Finset.Ico (t + 1) T, (1 - α i)) = 1 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one]
    have hsum_split :
        ∑ t ∈ Finset.range T, α t * (∏ i ∈ Finset.Ico (t + 1) (T + 1), (1 - α i)) =
          (1 - α T) * ∑ t ∈ Finset.range T, α t * (∏ i ∈ Finset.Ico (t + 1) T, (1 - α i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.prod_Ico_succ_top (Finset.mem_range.mp ht)]; ring
    rw [hsum_split]
    linear_combination (1 - α T) * ih

/-! ### Schmidt-Le Roux-Bach quadratic recursion bound -/

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hsq : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_cases ha : a ≤ 0
  · linarith
  · nlinarith

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine le_of_sq_le_sq_of_nonneg ?_ (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
  have hprod : 0 ≤ 2 * (Real.sqrt a * Real.sqrt b) := by positivity
  rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

/-- Upper bound for a nonnegative sequence `v` satisfying the quadratic recursion
`v_τ^2 ≤ S_τ + ∑_{t=1}^τ λ_t v_t` (`τ ≥ 1`) with `S` monotone, `v_0^2 ≤ S_0`, and `λ_t ≥ 0`:
for all `τ ≥ 1`,
`v_τ ≤ (1 / 2) ∑_{t=1}^τ λ_t + √(S_τ + ((1 / 2) ∑_{t=1}^τ λ_t)^2)`. -/
theorem schmidt_quadratic_recursion_bound {v S lam : ℕ → ℝ} (hv : ∀ τ, 0 ≤ v τ)
    (hS : Monotone S) (hS0 : v 0 ^ 2 ≤ S 0) (hlam : ∀ t, 1 ≤ t → 0 ≤ lam t)
    (hrec : ∀ τ, 1 ≤ τ → v τ ^ 2 ≤ S τ + ∑ t ∈ Finset.Icc 1 τ, lam t * v t) {τ : ℕ}
    (hτ : 1 ≤ τ) :
    v τ ≤ (1 / 2) * (∑ t ∈ Finset.Icc 1 τ, lam t) +
      Real.sqrt (S τ + ((1 / 2) * ∑ t ∈ Finset.Icc 1 τ, lam t) ^ 2) := by
  let ψ : ℕ → ℝ := fun n ↦ ∑ t ∈ Finset.Icc 1 n, lam t
  let B : ℕ → ℝ := fun n ↦ (1 / 2) * ψ n + Real.sqrt (S n + ((1 / 2) * ψ n) ^ 2)
  have hS_nonneg : ∀ n, 0 ≤ S n := fun n ↦
    (sq_nonneg (v 0)).trans (hS0.trans (hS (Nat.zero_le n)))
  have hψ_nonneg : ∀ n, 0 ≤ ψ n := fun n ↦
    Finset.sum_nonneg fun t ht ↦ hlam t (Finset.mem_Icc.mp ht).1
  have hψ_mono : Monotone ψ := fun m n hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
      fun t ht _ ↦ hlam t (Finset.mem_Icc.mp ht).1
  have hψ_succ : ∀ k, ψ (k + 1) = ψ k + lam (k + 1) := fun k ↦ by
    dsimp [ψ]
    rw [Icc_succ_right_of_le (by omega), Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have hB0 : v 0 ≤ B 0 := by
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    dsimp [B]; rw [hψ0]; simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add]
    exact (Real.sqrt_sq (hv 0)).symm.trans_le (Real.sqrt_le_sqrt hS0)
  suffices hall : ∀ n, 1 ≤ n → ∀ m, 1 ≤ m → m ≤ n → v m ≤ B m from hall τ hτ τ hτ le_rfl
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro m hm1 hmle
    obtain rfl : m = 1 := le_antisymm hmle hm1
    have hr1 := hrec 1 le_rfl
    have hsum1 : ∑ t ∈ Finset.Icc 1 1, lam t * v t = lam 1 * v 1 := by simp
    have hψ1 : ψ 1 = lam 1 := by simp [ψ]
    rw [hsum1] at hr1
    set R1 := Real.sqrt (S 1 + ((1 / 2) * ψ 1) ^ 2)
    have hsq1 : (v 1 - (1 / 2) * ψ 1) ^ 2 ≤ R1 ^ 2 := by
      rw [Real.sq_sqrt (add_nonneg (hS_nonneg 1) (sq_nonneg _)), hψ1]
      linarith [sub_sq (v 1) ((1 / 2) * lam 1)]
    have hv1 := le_of_sq_le_sq_of_nonneg hsq1 (Real.sqrt_nonneg _)
    dsimp [B]; linarith
  | succ k hk ih =>
    intro m hm1 hmle
    rcases Nat.of_le_succ hmle with hmk | rfl
    · exact ih m hm1 hmk
    · obtain ⟨kStar, hkStar_mem, hkStar_max⟩ :=
        Finset.exists_max_image (Finset.Iic k) v ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
      have hkStar_le : kStar ≤ k := Finset.mem_Iic.mp hkStar_mem
      have hvkStar : v kStar ≤ B kStar := by
        rcases eq_or_ne kStar 0 with rfl | hkStar0
        · exact hB0
        · exact ih kStar (Nat.pos_of_ne_zero hkStar0) hkStar_le
      have hr := hrec (k + 1) (by omega)
      rw [Icc_succ_right_of_le (by omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hr
      have hsum_k : ∑ t ∈ Finset.Icc 1 k, lam t * v t ≤ ψ k * v kStar := by
        dsimp [ψ]; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht_mem := Finset.mem_Icc.mp ht
        exact mul_le_mul_of_nonneg_left
          (hkStar_max t (Finset.mem_Iic.mpr ht_mem.2)) (hlam t ht_mem.1)
      set R := Real.sqrt (S (k + 1) + ((1 / 2) * ψ (k + 1)) ^ 2)
      have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
      have hR_sq : R ^ 2 = S (k + 1) + ((1 / 2) * ψ (k + 1)) ^ 2 :=
        Real.sq_sqrt (add_nonneg (hS_nonneg (k + 1)) (sq_nonneg _))
      have hsqrt_mono : Real.sqrt (S kStar + ((1 / 2) * ψ kStar) ^ 2) ≤ R := by
        refine Real.sqrt_le_sqrt (add_le_add (hS (hkStar_le.trans (Nat.le_succ k))) ?_)
        refine pow_le_pow_left₀ (mul_nonneg (by positivity) (hψ_nonneg kStar)) ?_ 2
        exact mul_le_mul_of_nonneg_left
          (hψ_mono (hkStar_le.trans (Nat.le_succ k))) (by positivity)
      have hψk : 0 ≤ ψ k := hψ_nonneg k
      have hlam_k1 : 0 ≤ lam (k + 1) := hlam (k + 1) (by omega)
      have hB_bound : ψ k * B kStar ≤ (1 / 2) * ψ k ^ 2 + ψ k * R := by
        dsimp [B]
        have hψ_prod : ψ k * ((1 / 2) * ψ kStar) ≤ (1 / 2) * ψ k ^ 2 := by
          nlinarith [hψ_mono hkStar_le]
        linarith [mul_le_mul_of_nonneg_left hsqrt_mono hψk]
      have hψ_sq_le : (1 / 4) * lam (k + 1) ^ 2 + (1 / 4) * ψ k ^ 2 ≤
          ((1 / 2) * ψ (k + 1)) ^ 2 := by rw [hψ_succ k]; nlinarith
      have hsq_step : (v (k + 1) - (1 / 2) * lam (k + 1)) ^ 2 ≤ (R + (1 / 2) * ψ k) ^ 2 := by
        have h1 : (v (k + 1) - (1 / 2) * lam (k + 1)) ^ 2 ≤
            S (k + 1) + (1 / 4) * lam (k + 1) ^ 2 + ψ k * v kStar := by nlinarith
        have h2 : ψ k * v kStar ≤ ψ k * B kStar := mul_le_mul_of_nonneg_left hvkStar hψk
        calc
          (v (k + 1) - (1 / 2) * lam (k + 1)) ^ 2
              ≤ S (k + 1) + ((1 / 4) * lam (k + 1) ^ 2 + (1 / 4) * ψ k ^ 2) +
                ψ k * R + (1 / 4) * ψ k ^ 2 := by linarith
          _ ≤ S (k + 1) + ((1 / 2) * ψ (k + 1)) ^ 2 + ψ k * R + (1 / 4) * ψ k ^ 2 := by linarith
          _ = R ^ 2 + ψ k * R + (1 / 4) * ψ k ^ 2 := by rw [hR_sq]
          _ = (R + (1 / 2) * ψ k) ^ 2 := by ring
      have hv_step := le_of_sq_le_sq_of_nonneg hsq_step (by positivity)
      change v (k + 1) ≤ (1 / 2) * ψ (k + 1) + R
      rw [hψ_succ k]; linarith

/-- Simplified corollary of `schmidt_quadratic_recursion_bound` using `√(a + b) ≤ √a + √b`:
under the same hypotheses, `v_τ ≤ (∑_{t=1}^τ λ_t) + √(S_τ)` for all `τ ≥ 1`. -/
theorem schmidt_quadratic_recursion_bound_add_sqrt {v S lam : ℕ → ℝ} (hv : ∀ τ, 0 ≤ v τ)
    (hS : Monotone S) (hS0 : v 0 ^ 2 ≤ S 0) (hlam : ∀ t, 1 ≤ t → 0 ≤ lam t)
    (hrec : ∀ τ, 1 ≤ τ → v τ ^ 2 ≤ S τ + ∑ t ∈ Finset.Icc 1 τ, lam t * v t) {τ : ℕ}
    (hτ : 1 ≤ τ) :
    v τ ≤ (∑ t ∈ Finset.Icc 1 τ, lam t) + Real.sqrt (S τ) := by
  have hmain := schmidt_quadratic_recursion_bound hv hS hS0 hlam hrec hτ
  set ψτ := ∑ t ∈ Finset.Icc 1 τ, lam t
  have hSτ : 0 ≤ S τ := (sq_nonneg (v 0)).trans (hS0.trans (hS (Nat.zero_le τ)))
  have hψτ : 0 ≤ (1 / 2) * ψτ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun t ht ↦ hlam t (Finset.mem_Icc.mp ht).1)
  have hsqrt : Real.sqrt (S τ + ((1 / 2) * ψτ) ^ 2) ≤ Real.sqrt (S τ) + (1 / 2) * ψτ :=
    (sqrt_add_le_add_sqrt hSτ (sq_nonneg _)).trans_eq (by rw [Real.sqrt_sq hψτ])
  linarith

end Papers.arxiv_2302_02607
