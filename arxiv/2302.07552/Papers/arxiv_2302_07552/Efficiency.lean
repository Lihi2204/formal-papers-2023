module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiba Nassar, Krzysztof Podgórski, "Splinets
   1.5.0 -- Periodic Splinets", arXiv:2302.07552v1, https://arxiv.org/abs/2302.07552. Original
   paper copyright (c) 2023 Hiba Nassar and Krzysztof Podgórski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PeriodicBSpline.Basic
public import PaperLib.NumericalAnalysis.Approximation.DyadicSplinet.Basic
public import PaperLib.NumericalAnalysis.Approximation.DyadicSplinet.PeriodicLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Locality and Inner-Product Efficiency of Periodic Splinets

Formalization of Section 5 ("Efficiency of the periodic splinets") of Hiba Nassar
and Krzysztof Podgórski, *Splinets 1.5.0 -- Periodic Splinets* (`arXiv:2302.07552v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Relative size of total support (Remark 1)**: For a dyadic periodic splinet of
   order `k ≥ 1` over `n = k 2^N` (`N ≥ 1`) subintervals with periodic boundary `ξ₀ = ξₙ`, the
   regular splinet contributes `k log(n / k) / log 2 = k N` and the `k` extra splines contribute
   `k`, giving `k log(2n / k) / log 2 = k(N + 1)` independent of knot locations, connected
   directly to `BSpline.periodicDyadicSplinetLp` via
   `BSpline.dyadicOrthogonalize_dyadicRegularBSplineTreeLp_ae_support` and
   `BSpline.dyadicPeriodicSupportCount_eq`.
2. **Inner-product evaluation counts (Proposition 1)**: Exact counts for one-sided Gram–Schmidt
   (`2nk - 2k² - k`) and dyadic periodic splinets using the `2N - 1` distinct boundary
   `k`-tuplets from `BSpline.projExtra_periodicBSplineLp_eq_localized` (`((5k - 1)/2) n - 3k²`),
   together with the `2N`-boundary overcount `dyadicPeriodicSplinetUpperBound`
   (`((5k - 1)/2) n - 2k²`) and logarithmic cancellation identity.
3. **Universal disproofs & non-vacuity witnesses**: Universal disproofs of the printed
   Proposition 1 expressions (`J¹_n`, `J²_n`, one-sided extra count, and regular-splinet count)
   under all standing hypotheses (`1 ≤ k`, `1 ≤ N`, `n = k * 2 ^ N`), non-integrality of `J²_n`
   for even `k` and `2 ≤ N`, and explicit non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2302_07552

/-! ### 1. Relative Size of Total Support (Remark 1) -/

/-- Relative total support `k * (log (n / k) / log 2)` of the regular dyadic splinet. -/
@[expose] noncomputable def regularSplinetRelTotalSupport (n k : ℕ) : ℝ :=
  (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2)

/-- Unapplied definitional equality for `regularSplinetRelTotalSupport`. -/
theorem regularSplinetRelTotalSupport_def :
    regularSplinetRelTotalSupport =
      fun (n k : ℕ) ↦ (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) :=
  rfl

/-- Applied definitional equality for `regularSplinetRelTotalSupport`. -/
@[simp]
theorem regularSplinetRelTotalSupport_apply (n k : ℕ) :
    regularSplinetRelTotalSupport n k = (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) :=
  rfl

/-- Relative total support `regularSplinetRelTotalSupport n k + k` of the periodic splinet. -/
@[expose] noncomputable def periodicSplinetRelTotalSupport (n k : ℕ) : ℝ :=
  regularSplinetRelTotalSupport n k + (k : ℝ)

/-- Unapplied definitional equality for `periodicSplinetRelTotalSupport`. -/
theorem periodicSplinetRelTotalSupport_def :
    periodicSplinetRelTotalSupport =
      fun (n k : ℕ) ↦ regularSplinetRelTotalSupport n k + (k : ℝ) :=
  rfl

/-- Applied definitional equality for `periodicSplinetRelTotalSupport`. -/
@[simp]
theorem periodicSplinetRelTotalSupport_apply (n k : ℕ) :
    periodicSplinetRelTotalSupport n k = regularSplinetRelTotalSupport n k + (k : ℝ) :=
  rfl

/-- **Remark 1 (logarithmic form)**: for `1 ≤ k` and `1 ≤ n`, the relative total
support of the periodic splinet equals `k * (log (2 * n / k) / log 2)`. -/
theorem periodicSplinetRelTotalSupport_eq_log {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    periodicSplinetRelTotalSupport n k =
      (k : ℝ) * (Real.log (2 * (n : ℝ) / (k : ℝ)) / Real.log 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [periodicSplinetRelTotalSupport_apply, regularSplinetRelTotalSupport_apply]
  have hdiv : 2 * (n : ℝ) / (k : ℝ) = 2 * ((n : ℝ) / (k : ℝ)) := by ring
  rw [hdiv, Real.log_mul two_ne_zero (div_pos hn_pos hk_pos).ne']
  field_simp [hlog2]
  ring

/-- **Remark 1 (dyadic level form)**: for `n = k * 2 ^ N` (`1 ≤ k`), the regular
and periodic relative total supports are `k * N` and `k * (N + 1)`, independent of knots. -/
theorem periodicSplinetRelTotalSupport_dyadic {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    regularSplinetRelTotalSupport (k * 2 ^ N) k = (k : ℝ) * (N : ℝ) ∧
      periodicSplinetRelTotalSupport (k * 2 ^ N) k = (k : ℝ) * ((N : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hreg : regularSplinetRelTotalSupport (k * 2 ^ N) k = (k : ℝ) * (N : ℝ) := by
    rw [regularSplinetRelTotalSupport_apply]
    push_cast
    rw [mul_div_cancel_left₀ _ hk_pos.ne', Real.log_pow, mul_div_cancel_right₀ _ hlog2]
  refine ⟨hreg, ?_⟩
  rw [periodicSplinetRelTotalSupport_apply, hreg]
  ring

/-- Relative total support `k * N` of a height-`N` regular dyadic splinet
(recalling `BSpline.dyadicRegularSupportCount`). -/
abbrev dyadicRegularSupportCount := BSpline.dyadicRegularSupportCount

/-- Relative total support `k * (N + 1)` of a height-`N` periodic dyadic splinet
(recalling `BSpline.dyadicPeriodicSupportCount`). -/
abbrev dyadicPeriodicSupportCount := BSpline.dyadicPeriodicSupportCount

/-- Relative total support of a regular dyadic splinet over any monotone knot lattice
(recalling `BSpline.dyadicRegularSupportCount_eq`). -/
theorem dyadicRegularSupportCount_eq (knots : ℕ → ℝ) {N k : ℕ}
    (hdom : knots 0 < knots (k * 2 ^ N)) :
    (∑ _j : Fin k, ∑ p : BSpline.DyadicNodeIdx N,
        (knots ((BSpline.dyadicSubtreeRange N p).2 * k) -
          knots ((BSpline.dyadicSubtreeRange N p).1 * k))) /
        (knots (k * 2 ^ N) - knots 0) =
      (dyadicRegularSupportCount N k : ℝ) :=
  BSpline.dyadicRegularSupportCount_eq knots hdom

/-- Relative total support of a periodic dyadic splinet over any monotone knot lattice
(recalling `BSpline.dyadicPeriodicSupportCount_eq`). -/
theorem dyadicPeriodicSupportCount_eq (knots : ℕ → ℝ) {N k : ℕ}
    (hdom : knots 0 < knots (k * 2 ^ N)) :
    ((∑ _j : Fin k, ∑ p : BSpline.DyadicNodeIdx N,
        (knots ((BSpline.dyadicSubtreeRange N p).2 * k) -
          knots ((BSpline.dyadicSubtreeRange N p).1 * k))) +
        ∑ _j : Fin k, (knots (k * 2 ^ N) - knots 0)) /
        (knots (k * 2 ^ N) - knots 0) =
      (dyadicPeriodicSupportCount N k : ℝ) :=
  BSpline.dyadicPeriodicSupportCount_eq knots hdom

/-- **Remark 1 (`L²` realization independent of knot placement)**: for any strictly
increasing knot vector `ξ` (`hξ : StrictMonoOn ξ (Set.Iic (n + 1))`) with `hn : n + 1 = k * 2 ^ N`,
`1 ≤ k`, `1 ≤ N`, `BSpline.periodicDyadicSplinetLp hξ hn` is orthonormal in `L²([ξ₀, ξ_{n+1}])`,
each regular node `(p, j)` has a.e. support in
`[ξ ((BSpline.dyadicSubtreeRange N p).1 * k), ξ ((BSpline.dyadicSubtreeRange N p).2 * k))`,
each extra element has a.e. support in `[ξ 0, ξ (n + 1))`, and the total relative support
length equals `k * (N + 1) = periodicSplinetRelTotalSupport (k * 2 ^ N) k`. -/
theorem periodicDyadicSplinetLp_relTotalSupport_dyadic {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N)
    (hk : 1 ≤ k) (hN : 1 ≤ N) :
    Orthonormal ℝ (BSpline.periodicDyadicSplinetLp hξ hn) ∧
    (∀ (p : BSpline.DyadicNodeIdx N) (j : Fin k),
      ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
        (BSpline.periodicDyadicSplinetLp hξ hn (Sum.inl (p, j)) : ℝ → ℝ) x ≠ 0 →
          x ∈ Set.Ico (ξ ((BSpline.dyadicSubtreeRange N p).1 * k))
            (ξ ((BSpline.dyadicSubtreeRange N p).2 * k))) ∧
    (∀ j : Fin k,
      ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
        (BSpline.periodicDyadicSplinetLp hξ hn (Sum.inr j) : ℝ → ℝ) x ≠ 0 →
          x ∈ Set.Ico (ξ 0) (ξ (n + 1))) ∧
    ((∑ idx : BSpline.DyadicNodeIdx N × Fin k ⊕ Fin k,
        Sum.elim
          (fun (p, _) ↦ ξ ((BSpline.dyadicSubtreeRange N p).2 * k) -
            ξ ((BSpline.dyadicSubtreeRange N p).1 * k))
          (fun _ ↦ ξ (n + 1) - ξ 0) idx) / (ξ (n + 1) - ξ 0) =
      (k : ℝ) * ((N : ℝ) + 1) ∧
      (k : ℝ) * ((N : ℝ) + 1) = periodicSplinetRelTotalSupport (k * 2 ^ N) k) := by
  refine ⟨BSpline.orthonormal_periodicDyadicSplinetLp hξ hn hN, ?_, ?_, ?_⟩
  · intro p j
    rw [BSpline.periodicDyadicSplinetLp_apply_inl]
    exact BSpline.dyadicOrthogonalize_dyadicRegularBSplineTreeLp_ae_support hξ hn p j
  · intro _
    have hIoc := MeasureTheory.ae_restrict_mem
      (μ := MeasureTheory.volume) (s := Set.Ioc (ξ 0) (ξ (n + 1))) measurableSet_Ioc
    have hne_end :
        ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))), x ≠ ξ (n + 1) :=
      MeasureTheory.ae_iff.mpr
        (le_antisymm (le_trans (MeasureTheory.Measure.restrict_apply_le _ _) (by simp)) bot_le)
    filter_upwards [hIoc, hne_end] with x hx hxb _
    exact ⟨hx.1.le, lt_of_le_of_ne hx.2 hxb⟩
  · have hpos : 0 < k * 2 ^ N := Nat.mul_pos hk (Nat.two_pow_pos N)
    have hdom : ξ 0 < ξ (k * 2 ^ N) := by
      rw [← hn]
      exact hξ (Set.mem_Iic.mpr (Nat.zero_le (n + 1))) (Set.mem_Iic.mpr le_rfl) (by omega)
    have hsum :
        (∑ idx : BSpline.DyadicNodeIdx N × Fin k ⊕ Fin k,
          Sum.elim
            (fun (p, _) ↦ ξ ((BSpline.dyadicSubtreeRange N p).2 * k) -
              ξ ((BSpline.dyadicSubtreeRange N p).1 * k))
            (fun _ ↦ ξ (n + 1) - ξ 0) idx) =
          (∑ _j : Fin k, ∑ p : BSpline.DyadicNodeIdx N,
            (ξ ((BSpline.dyadicSubtreeRange N p).2 * k) -
              ξ ((BSpline.dyadicSubtreeRange N p).1 * k))) +
            ∑ _j : Fin k, (ξ (k * 2 ^ N) - ξ 0) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_comm]
      simp [hn]
    rw [hsum, hn, dyadicPeriodicSupportCount_eq ξ hdom]
    have hcast :
        ((dyadicPeriodicSupportCount N k : ℕ) : ℝ) = (k : ℝ) * ((N : ℝ) + 1) := by
      change ((k * (N + 1) : ℕ) : ℝ) = (k : ℝ) * ((N : ℝ) + 1)
      push_cast
      ring
    exact ⟨hcast, (periodicSplinetRelTotalSupport_dyadic hk N).2.symm⟩

/-- Non-vacuity witness for `periodicDyadicSplinetLp_relTotalSupport_dyadic` on uniform knots
`ξ i = i / 12` (`k = 3, N = 2, n = 11`). -/
theorem exists_periodicDyadicSplinetLp_relTotalSupport_witness :
    ∃ (ξ : ℕ → ℝ) (n k N : ℕ) (hξ : StrictMonoOn ξ (Set.Iic (n + 1)))
      (hn : n + 1 = k * 2 ^ N), 1 ≤ k ∧ 1 ≤ N ∧
      periodicSplinetRelTotalSupport (k * 2 ^ N) k = (k : ℝ) * ((N : ℝ) + 1) ∧
      Orthonormal ℝ (BSpline.periodicDyadicSplinetLp hξ hn) := by
  let ξ : ℕ → ℝ := fun i ↦ (i : ℝ) / 12
  have hξ : StrictMonoOn ξ (Set.Iic (11 + 1)) := by
    intro a _ b _ hab
    have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    simp only [ξ]
    linarith
  have hn : 11 + 1 = 3 * 2 ^ 2 := by decide
  exact ⟨ξ, 11, 3, 2, hξ, hn, by decide, by decide,
    (periodicSplinetRelTotalSupport_dyadic (by decide : 1 ≤ 3) 2).2,
    BSpline.orthonormal_periodicDyadicSplinetLp hξ hn (by decide)⟩

/-! ### 2. Inner-Product Counts for One-Sided Gram–Schmidt (Proposition 1, Part 1) -/

/-- One-sided Gram–Schmidt inner-product count `∑_{i < n - k} min(i, k)` for regular B-splines. -/
@[expose] def oneSidedGSRegularInnerProds (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n - k), min i k

/-- Unapplied definitional equality for `oneSidedGSRegularInnerProds`. -/
theorem oneSidedGSRegularInnerProds_def :
    oneSidedGSRegularInnerProds = fun (n k : ℕ) ↦ ∑ i ∈ Finset.range (n - k), min i k :=
  rfl

/-- Applied definitional equality for `oneSidedGSRegularInnerProds`. -/
@[simp]
theorem oneSidedGSRegularInnerProds_apply (n k : ℕ) :
    oneSidedGSRegularInnerProds n k = ∑ i ∈ Finset.range (n - k), min i k :=
  rfl

/-- One-sided Gram–Schmidt inner-product count `∑_{j < k} (n - k + j)` for extra B-splines. -/
@[expose] def oneSidedGSExtraInnerProds (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (n - k + j)

/-- Unapplied definitional equality for `oneSidedGSExtraInnerProds`. -/
theorem oneSidedGSExtraInnerProds_def :
    oneSidedGSExtraInnerProds = fun (n k : ℕ) ↦ ∑ j ∈ Finset.range k, (n - k + j) :=
  rfl

/-- Applied definitional equality for `oneSidedGSExtraInnerProds`. -/
@[simp]
theorem oneSidedGSExtraInnerProds_apply (n k : ℕ) :
    oneSidedGSExtraInnerProds n k = ∑ j ∈ Finset.range k, (n - k + j) :=
  rfl

/-- Total inner-product count for one-sided Gram–Schmidt orthogonalization of `n` periodic
splines of order `k`. -/
@[expose] def oneSidedGSPeriodicTotal (n k : ℕ) : ℕ :=
  oneSidedGSRegularInnerProds n k + oneSidedGSExtraInnerProds n k

/-- Unapplied definitional equality for `oneSidedGSPeriodicTotal`. -/
theorem oneSidedGSPeriodicTotal_def :
    oneSidedGSPeriodicTotal =
      fun (n k : ℕ) ↦ oneSidedGSRegularInnerProds n k + oneSidedGSExtraInnerProds n k :=
  rfl

/-- Applied definitional equality for `oneSidedGSPeriodicTotal`. -/
@[simp]
theorem oneSidedGSPeriodicTotal_apply (n k : ℕ) :
    oneSidedGSPeriodicTotal n k =
      oneSidedGSRegularInnerProds n k + oneSidedGSExtraInnerProds n k :=
  rfl

private lemma sum_range_id_mul_two (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, i = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

/-- Closed form for `oneSidedGSRegularInnerProds n k` when `2 * k ≤ n`. -/
theorem two_mul_oneSidedGSRegularInnerProds_add {n k : ℕ} (hkn : 2 * k ≤ n) :
    2 * oneSidedGSRegularInnerProds n k + 3 * k ^ 2 + k = 2 * n * k := by
  rw [oneSidedGSRegularInnerProds_apply]
  have hsplit : n - k = k + (n - 2 * k) := by omega
  rw [hsplit, Finset.sum_range_add]
  have h1 : ∑ i ∈ Finset.range k, min i k = ∑ i ∈ Finset.range k, i :=
    Finset.sum_congr rfl fun i hi ↦ min_eq_left (Finset.mem_range.mp hi).le
  have h2 : ∑ i ∈ Finset.range (n - 2 * k), min (k + i) k = (n - 2 * k) * k := by
    have hconst : ∀ i ∈ Finset.range (n - 2 * k), min (k + i) k = k := fun i _ ↦ by omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [h1, h2, mul_add, sum_range_id_mul_two]
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel]; zify [hkn]; ring

/-- Closed form for `oneSidedGSExtraInnerProds n k` when `k ≤ n`. -/
theorem two_mul_oneSidedGSExtraInnerProds_add {n k : ℕ} (hkn : k ≤ n) :
    2 * oneSidedGSExtraInnerProds n k + k ^ 2 + k = 2 * n * k := by
  rw [oneSidedGSExtraInnerProds_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul, mul_add, sum_range_id_mul_two]
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel]; zify [hkn]; ring

/-- **Proposition 1 (Part 1, exact count)**: for `2 * k ≤ n`, `oneSidedGSPeriodicTotal n k`
equals `2 * n * k - 2 * k ^ 2 - k`. -/
theorem oneSidedGSPeriodicTotal_eq {n k : ℕ} (hkn : 2 * k ≤ n) :
    oneSidedGSPeriodicTotal n k = 2 * n * k - 2 * k ^ 2 - k := by
  have hreg := two_mul_oneSidedGSRegularInnerProds_add hkn
  have hext := two_mul_oneSidedGSExtraInnerProds_add (by omega : k ≤ n)
  rw [oneSidedGSPeriodicTotal_apply]
  omega

/-- Regular periodic B-splines `BSpline.periodicBSplineLp hξ k i₁` and
`BSpline.periodicBSplineLp hξ k i₂` with `i₁.1 + k + 1 ≤ i₂.1` have disjoint support intervals
and are `L²`-orthogonal on `(ξ 0, ξ (n + 1)]`. -/
theorem inner_regularBSplineLp_eq_zero_of_add_le {ξ : ℕ → ℝ} {n k : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) {i₁ i₂ : Fin (n + 1)}
    (hi₁ : i₁.1 < n + 1 - k) (hi₂ : i₂.1 < n + 1 - k) (hsep : i₁.1 + k + 1 ≤ i₂.1) :
    inner ℝ (BSpline.periodicBSplineLp hξ k i₁) (BSpline.periodicBSplineLp hξ k i₂) = 0 := by
  have hdisj :
      Disjoint (Set.Ico (ξ i₁.1) (ξ (i₁.1 + k + 1)))
        (Set.Ico (ξ i₂.1) (ξ (i₂.1 + k + 1))) := by
    rw [Set.disjoint_iff]
    intro x ⟨hx₁, hx₂⟩
    have hi₂_end : i₂.1 + k + 1 ≤ n + 1 := by omega
    have hi₂_le : i₂.1 ≤ n + 1 :=
      le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hi₂_end)
    have hle : ξ (i₁.1 + k + 1) ≤ ξ i₂.1 :=
      hξ.monotoneOn (Set.mem_Iic.mpr (hsep.trans hi₂_le)) (Set.mem_Iic.mpr hi₂_le) hsep
    linarith [hx₁.2, hx₂.1]
  exact BSpline.inner_periodicBSplineLp_eq_zero_of_ae_disjoint
    (BSpline.periodicBSplineLp_support_ae_subset_regular hξ hi₁)
    (BSpline.periodicBSplineLp_support_ae_subset_regular hξ hi₂)
    hdisj.aedisjoint

/-! ### 3. Exact Inner-Product Counts for Dyadic Periodic Splinets (Proposition 1, Part 2) -/

/-- Exact regular dyadic splinet inner-product count
(recalling `BSpline.dyadicRegularInnerProds`). -/
abbrev dyadicRegularSplinetInnerProds := BSpline.dyadicRegularInnerProds

/-- Exact extra-tuplet inner-product count across the `2 * N - 1` distinct boundary `k`-tuplets
and internal Löwdin orthogonalization (recalling `BSpline.dyadicExtraInnerProds`). -/
abbrev dyadicExtraSplinetInnerProds := BSpline.dyadicExtraInnerProds

/-- Total exact inner-product count for constructing a periodic splinet of order `k` over
`n = k * 2 ^ N` intervals using the `2 * N - 1` distinct boundary `k`-tuplets. -/
@[expose] def dyadicPeriodicSplinetTotal (N k : ℕ) : ℕ :=
  dyadicRegularSplinetInnerProds N k + dyadicExtraSplinetInnerProds N k

/-- Unapplied definitional equality for `dyadicPeriodicSplinetTotal`. -/
theorem dyadicPeriodicSplinetTotal_def :
    dyadicPeriodicSplinetTotal =
      fun (N k : ℕ) ↦ dyadicRegularSplinetInnerProds N k + dyadicExtraSplinetInnerProds N k :=
  rfl

/-- Applied definitional equality for `dyadicPeriodicSplinetTotal`. -/
@[simp]
theorem dyadicPeriodicSplinetTotal_apply (N k : ℕ) :
    dyadicPeriodicSplinetTotal N k =
      dyadicRegularSplinetInnerProds N k + dyadicExtraSplinetInnerProds N k :=
  rfl

/-- Upper-bound inner-product count when all `2 * N` leftmost/rightmost boundary `k`-tuplets
across `N` levels are counted without deduplicating the single root `k`-tuplet. -/
@[expose] def dyadicPeriodicSplinetUpperBound (N k : ℕ) : ℕ :=
  BSpline.dyadicRegularInnerProds N k + (2 * k ^ 2 * N + k * (k - 1) / 2)

/-- Unapplied definitional equality for `dyadicPeriodicSplinetUpperBound`. -/
theorem dyadicPeriodicSplinetUpperBound_def :
    dyadicPeriodicSplinetUpperBound =
      fun (N k : ℕ) ↦
        BSpline.dyadicRegularInnerProds N k + (2 * k ^ 2 * N + k * (k - 1) / 2) :=
  rfl

/-- Applied definitional equality for `dyadicPeriodicSplinetUpperBound`. -/
@[simp]
theorem dyadicPeriodicSplinetUpperBound_apply (N k : ℕ) :
    dyadicPeriodicSplinetUpperBound N k =
      BSpline.dyadicRegularInnerProds N k + (2 * k ^ 2 * N + k * (k - 1) / 2) :=
  rfl

/-- Level-by-level summation formula for `dyadicRegularSplinetInnerProds`
(recalling `BSpline.dyadicRegularInnerProds_eq_sum`). -/
theorem dyadicRegularSplinetInnerProds_eq_sum (N k : ℕ) :
    dyadicRegularSplinetInnerProds N k =
      ∑ ℓ ∈ Finset.range N, 2 ^ (N - 1 - ℓ) * (k * (k - 1) / 2 + 2 * ℓ * k ^ 2) :=
  BSpline.dyadicRegularInnerProds_eq_sum N k

/-- Additive closed form for `dyadicRegularSplinetInnerProds`
(recalling `BSpline.dyadicRegularInnerProds_formula`). -/
theorem two_mul_dyadicRegularSplinetInnerProds_add (N k : ℕ) :
    2 * dyadicRegularSplinetInnerProds N k + (5 * k ^ 2 - k) + 4 * k ^ 2 * N =
      (5 * k - 1) * (k * 2 ^ N) :=
  BSpline.dyadicRegularInnerProds_formula N k

private lemma dyadicExtraInnerProds_eq (N k : ℕ) :
    dyadicExtraSplinetInnerProds N k = (2 * N - 1) * k ^ 2 + k * (k - 1) / 2 :=
  rfl

/-- **Boundary-chain localization of the extra periodic `k`-tuplet in `L²([ξ₀, ξ_{n+1}])`**:
by `BSpline.projExtra_periodicBSplineLp_eq_localized`, `BSpline.projExtra` reduces identically to
`BSpline.projExtraLocalized` over the `2 * N - 1` distinct boundary `k`-tuplets (since the root
`k`-tuplet lies on both the leftmost and rightmost spines), requiring
`dyadicExtraSplinetInnerProds N k` inner products. -/
theorem projExtra_periodicBSplineLp_boundary_count {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) :
    BSpline.projExtra (BSpline.dyadicOrthogonalize (BSpline.dyadicRegularBSplineTreeLp hξ hn))
        (BSpline.dyadicExtraBSplineLp hξ hn) =
      BSpline.projExtraLocalized
        (BSpline.dyadicOrthogonalize (BSpline.dyadicRegularBSplineTreeLp hξ hn))
        (BSpline.dyadicExtraBSplineLp hξ hn) ∧
      (Finset.univ.filter
          (fun p : BSpline.DyadicNodeIdx N ↦ p.isLeftmost ∨ p.isRightmost)).card =
        2 * N - 1 ∧
      (Finset.univ.filter
          (fun p : BSpline.DyadicNodeIdx N ↦ p.isLeftmost ∨ p.isRightmost)).card * k ^ 2 +
        k * (k - 1) / 2 = dyadicExtraSplinetInnerProds N k := by
  refine ⟨BSpline.projExtra_periodicBSplineLp_eq_localized hξ hn,
    BSpline.card_filter_boundaryNodes N, ?_⟩
  rw [BSpline.card_filter_boundaryNodes N, dyadicExtraInnerProds_eq]

private lemma dyadicRegularInnerProds_zero_right (N : ℕ) :
    BSpline.dyadicRegularInnerProds N 0 = 0 := by
  rw [BSpline.dyadicRegularInnerProds_eq_sum]
  simp

/-- **Proposition 1 (Part 2, exact dyadic inner-product count)**: for `1 ≤ N` and `n = k * 2 ^ N`,
`2 * dyadicPeriodicSplinetTotal N k + 6 * k ^ 2 = (5 * k - 1) * (k * 2 ^ N)`
(i.e., `((5 * k - 1) / 2) * n - 3 * k ^ 2`). -/
theorem two_mul_dyadicPeriodicSplinetTotal_add {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    2 * dyadicPeriodicSplinetTotal N k + 6 * k ^ 2 = (5 * k - 1) * (k * 2 ^ N) := by
  rw [dyadicPeriodicSplinetTotal_apply, dyadicExtraInnerProds_eq]
  cases k with
  | zero => simp [dyadicRegularInnerProds_zero_right]
  | succ k =>
    have hreg := BSpline.dyadicRegularInnerProds_formula N (k + 1)
    have heven : 2 ∣ (k + 1) * (k + 1 - 1) := Nat.even_mul_pred_self (k + 1) |>.two_dvd
    have hdiv : 2 * ((k + 1) * k / 2) = (k + 1) * k := by
      simpa [Nat.add_sub_cancel] using Nat.mul_div_cancel' heven
    rw [Nat.add_sub_cancel]
    have h2N : 1 ≤ 2 * N := by omega
    have hk5 : 1 ≤ 5 * (k + 1) := by omega
    have hkm : k + 1 ≤ 5 * (k + 1) ^ 2 := by nlinarith
    zify [h2N, hk5, hkm] at hreg ⊢
    have hdivZ : (2 : ℤ) * (((k + 1) * k / 2 : ℕ) : ℤ) = ((k + 1 : ℤ) * (k : ℤ)) := by
      exact_mod_cast hdiv
    nlinarith [hreg, hdivZ]

/-- Real-valued closed form for `dyadicPeriodicSplinetTotal N k` (`1 ≤ N`, `n = k * 2 ^ N`). -/
theorem dyadicPeriodicSplinetTotal_eq_real {k N n : ℕ} (hN : 1 ≤ N) (hn : n = k * 2 ^ N) :
    (dyadicPeriodicSplinetTotal N k : ℝ) =
      (5 * (k : ℝ) - 1) / 2 * (n : ℝ) - 3 * (k : ℝ) ^ 2 := by
  cases k with
  | zero =>
    subst hn
    simp [dyadicPeriodicSplinetTotal_apply, dyadicExtraInnerProds_eq,
      dyadicRegularInnerProds_zero_right]
  | succ k =>
    have hnat := two_mul_dyadicPeriodicSplinetTotal_add hN (k + 1)
    rw [← hn] at hnat
    have hk5 : 1 ≤ 5 * (k + 1) := by omega
    zify [hk5] at hnat
    have hreal :
        (2 : ℝ) * (dyadicPeriodicSplinetTotal N (k + 1) : ℝ) + 6 * ((k + 1 : ℕ) : ℝ) ^ 2 =
          (5 * ((k + 1 : ℕ) : ℝ) - 1) * (n : ℝ) := by
      exact_mod_cast hnat
    linarith

/-- Additive closed form for the `2 * N`-boundary overcount
`dyadicPeriodicSplinetUpperBound N k`. -/
theorem two_mul_dyadicPeriodicSplinetUpperBound_add (N k : ℕ) :
    2 * dyadicPeriodicSplinetUpperBound N k + 4 * k ^ 2 = (5 * k - 1) * (k * 2 ^ N) := by
  rw [dyadicPeriodicSplinetUpperBound_apply]
  cases k with
  | zero => simp [dyadicRegularInnerProds_zero_right]
  | succ k =>
    have hreg := BSpline.dyadicRegularInnerProds_formula N (k + 1)
    have heven : 2 ∣ (k + 1) * (k + 1 - 1) := Nat.even_mul_pred_self (k + 1) |>.two_dvd
    have hdiv : 2 * ((k + 1) * k / 2) = (k + 1) * k := by
      simpa [Nat.add_sub_cancel] using Nat.mul_div_cancel' heven
    rw [Nat.add_sub_cancel]
    have hk5 : 1 ≤ 5 * (k + 1) := by omega
    have hkm : k + 1 ≤ 5 * (k + 1) ^ 2 := by nlinarith
    zify [hk5, hkm] at hreg ⊢
    have hdivZ : (2 : ℤ) * (((k + 1) * k / 2 : ℕ) : ℤ) = ((k + 1 : ℤ) * (k : ℤ)) := by
      exact_mod_cast hdiv
    nlinarith [hreg, hdivZ]

/-- Deduplicating the single root `k`-tuplet reduces the inner-product count by `k ^ 2`. -/
theorem dyadicPeriodicSplinetTotal_add_sq_eq_upperBound {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    dyadicPeriodicSplinetTotal N k + k ^ 2 = dyadicPeriodicSplinetUpperBound N k := by
  have h1 := two_mul_dyadicPeriodicSplinetTotal_add hN k
  have h2 := two_mul_dyadicPeriodicSplinetUpperBound_add N k
  omega

/-- Block-level inner-product invariance between sequential one-sided block Gram–Schmidt on
`k`-tuplets and the dyadic splinet (recalling `BSpline.oneSidedGS_total_eq_dyadic_total`):
`BSpline.oneSidedGSRegularCount` and `BSpline.oneSidedGSExtraCount` count *block-level*
sequential Gram–Schmidt on `k`-tuplets, as distinct from the element-by-element counts
`oneSidedGSRegularInnerProds` and `oneSidedGSExtraInnerProds`. -/
theorem oneSidedGS_total_eq_dyadic_total (N k : ℕ) :
    BSpline.oneSidedGSRegularCount N k + BSpline.oneSidedGSExtraCount N k =
      dyadicPeriodicSplinetTotal N k := by
  rw [dyadicPeriodicSplinetTotal_apply]
  exact BSpline.oneSidedGS_total_eq_dyadic_total N k

/-- **Proposition 1 (logarithmic cancellation step in proof lines 320–325)**: substituting
`N = log (n / k) / log 2` cancels the logarithmic terms identically and simplifies to
`((5k - 1) / 4) n - 5k² / 2 - (6k - 1) / 4`. -/
theorem proposition1_splinet_log_cancellation {n k : ℝ} (hk : 0 < k) (hn : 0 < n) :
    ((5 * k - 1) / 4 * (n - 1) - 2 * k ^ 2 / Real.log 2 * Real.log n + k / 4 - 3 * k ^ 2 +
        2 * k ^ 2 * (Real.log k / Real.log 2)) +
      k * (k - 1) / 2 + 2 * k ^ 2 * (Real.log (n / k) / Real.log 2) =
    (5 * k - 1) / 4 * n - 5 * k ^ 2 / 2 - (6 * k - 1) / 4 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Real.log_div hn.ne' hk.ne']
  field_simp [hlog2]
  ring

/-! ### 4. Universal Disproofs of Printed Proposition 1 Expressions & Witnesses -/

/-- Printed expression `J¹_n = 2 n k - 3 k² - k` in Proposition 1 (line 305). -/
@[expose] def printedJ1 (n k : ℕ) : ℤ :=
  2 * (n : ℤ) * (k : ℤ) - 3 * (k : ℤ) ^ 2 - (k : ℤ)

/-- Unapplied definitional equality for `printedJ1`. -/
theorem printedJ1_def :
    printedJ1 = fun (n k : ℕ) ↦ 2 * (n : ℤ) * (k : ℤ) - 3 * (k : ℤ) ^ 2 - (k : ℤ) :=
  rfl

/-- Applied definitional equality for `printedJ1`. -/
@[simp]
theorem printedJ1_apply (n k : ℕ) :
    printedJ1 n k = 2 * (n : ℤ) * (k : ℤ) - 3 * (k : ℤ) ^ 2 - (k : ℤ) :=
  rfl

/-- Printed expression `J²_n = (5k - 1)/4 * n - 5k²/2 - (3k - 1)/4` in Proposition 1
(line 309). -/
@[expose] noncomputable def printedJ2 (n k : ℝ) : ℝ :=
  (5 * k - 1) / 4 * n - 5 * k ^ 2 / 2 - (3 * k - 1) / 4

/-- Unapplied definitional equality for `printedJ2`. -/
theorem printedJ2_def :
    printedJ2 = fun (n k : ℝ) ↦ (5 * k - 1) / 4 * n - 5 * k ^ 2 / 2 - (3 * k - 1) / 4 :=
  rfl

/-- Applied definitional equality for `printedJ2`. -/
@[simp]
theorem printedJ2_apply (n k : ℝ) :
    printedJ2 n k = (5 * k - 1) / 4 * n - 5 * k ^ 2 / 2 - (3 * k - 1) / 4 :=
  rfl

/-- Printed regular-splinet formula in Proposition 1 proof (line 322). -/
@[expose] noncomputable def printedRegularProp6 (n k : ℝ) : ℝ :=
  (5 * k - 1) / 4 * (n - 1) - 2 * k ^ 2 / Real.log 2 * Real.log n +
    4 / k - 3 * k ^ 2 + 2 * k ^ 2 * (Real.log k / Real.log 2)

/-- Unapplied definitional equality for `printedRegularProp6`. -/
theorem printedRegularProp6_def :
    printedRegularProp6 =
      fun (n k : ℝ) ↦
        (5 * k - 1) / 4 * (n - 1) - 2 * k ^ 2 / Real.log 2 * Real.log n +
          4 / k - 3 * k ^ 2 + 2 * k ^ 2 * (Real.log k / Real.log 2) :=
  rfl

/-- Applied definitional equality for `printedRegularProp6`. -/
@[simp]
theorem printedRegularProp6_apply (n k : ℝ) :
    printedRegularProp6 n k =
      (5 * k - 1) / 4 * (n - 1) - 2 * k ^ 2 / Real.log 2 * Real.log n +
        4 / k - 3 * k ^ 2 + 2 * k ^ 2 * (Real.log k / Real.log 2) :=
  rfl

private lemma two_le_two_pow {N : ℕ} (hN : 1 ≤ N) : 2 ≤ 2 ^ N :=
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN

/-- **Universal disproof (Proposition 1 proof, line 318)**: under all Proposition 1
hypotheses (`1 ≤ k`, `1 ≤ N`, `n = k * 2 ^ N`), `oneSidedGSExtraInnerProds n k` strictly exceeds
the printed `n k - 3 k² / 2 - k / 2`. -/
theorem oneSidedGSExtraInnerProds_ne_printed {k N n : ℕ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hn : n = k * 2 ^ N) :
    (oneSidedGSExtraInnerProds n k : ℝ) ≠
      (n : ℝ) * (k : ℝ) - 3 * (k : ℝ) ^ 2 / 2 - (k : ℝ) / 2 := by
  have h2N : 2 ≤ 2 ^ N := two_le_two_pow hN
  have hkn : k ≤ n := by nlinarith
  have hreal :
      (2 : ℝ) * (oneSidedGSExtraInnerProds n k : ℝ) + (k : ℝ) ^ 2 + (k : ℝ) =
        2 * (n : ℝ) * (k : ℝ) := by
    exact_mod_cast two_mul_oneSidedGSExtraInnerProds_add hkn
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  intro heq
  rw [heq] at hreal
  nlinarith

/-- **Universal disproof (Proposition 1, `J¹_n` in line 305)**: under all Proposition 1
hypotheses (`1 ≤ k`, `1 ≤ N`, `n =
  k * 2 ^ N`), `(oneSidedGSPeriodicTotal n k : ℤ) ≠ printedJ1 n k`. -/
theorem oneSidedGSPeriodicTotal_ne_printedJ1 {k N n : ℕ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hn : n = k * 2 ^ N) :
    (oneSidedGSPeriodicTotal n k : ℤ) ≠ printedJ1 n k := by
  have h2N : 2 ≤ 2 ^ N := two_le_two_pow hN
  have hkn : 2 * k ≤ n := by nlinarith
  have htot := oneSidedGSPeriodicTotal_eq hkn
  have hle1 : 2 * k ^ 2 ≤ 2 * n * k := by nlinarith
  have hle : 2 * k ^ 2 + k ≤ 2 * n * k := by nlinarith
  have hle2 : k ≤ 2 * n * k - 2 * k ^ 2 := by omega
  have htotZ :
      (oneSidedGSPeriodicTotal n k : ℤ) =
        2 * (n : ℤ) * (k : ℤ) - 2 * (k : ℤ) ^ 2 - (k : ℤ) := by
    rw [htot]
    zify [hle1, hle2]
  rw [htotZ, printedJ1_apply]
  have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  intro heq
  nlinarith

/-- **Universal disproof (Proposition 1, `J²_n` in line 309 vs. exact dyadic count)**:
for ALL `1 ≤ k`, `1 ≤ N`, `n =
  k * 2 ^ N`, `(dyadicPeriodicSplinetTotal N k : ℝ) ≠ printedJ2 n k`. -/
theorem dyadicPeriodicSplinetTotal_ne_printedJ2 {k N n : ℕ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hn : n = k * 2 ^ N) :
    (dyadicPeriodicSplinetTotal N k : ℝ) ≠ printedJ2 n k := by
  have hreal :
      (2 : ℝ) * (dyadicPeriodicSplinetTotal N k : ℝ) + 6 * (k : ℝ) ^ 2 =
        (5 * (k : ℝ) - 1) * (n : ℝ) := by
    rw [dyadicPeriodicSplinetTotal_eq_real hN hn]
    ring
  have h2N : 2 ≤ 2 ^ N := two_le_two_pow hN
  have hkn : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 2 * k ≤ n by nlinarith)
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  intro heq
  rw [printedJ2_apply] at heq
  have hdiff : (5 * (k : ℝ) - 1) * (n : ℝ) - 2 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1 = 0 := by
    linarith
  nlinarith

/-- **Universal disproof (Proposition 1, `J²_n` vs. `2N`-boundary overcount)**:
for ALL `1 ≤ k`, `1 ≤ N`, `n = k * 2 ^ N`,
`(dyadicPeriodicSplinetUpperBound N k : ℝ) ≠ printedJ2 n k`. -/
theorem dyadicPeriodicSplinetUpperBound_ne_printedJ2 {k N n : ℕ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hn : n = k * 2 ^ N) :
    (dyadicPeriodicSplinetUpperBound N k : ℝ) ≠ printedJ2 n k := by
  have hreal :
      (2 : ℝ) * (dyadicPeriodicSplinetUpperBound N k : ℝ) + 4 * (k : ℝ) ^ 2 =
        (5 * (k : ℝ) - 1) * (n : ℝ) := by
    have hnat := two_mul_dyadicPeriodicSplinetUpperBound_add N k
    rw [← hn] at hnat
    have hk5 : 1 ≤ 5 * k := by omega
    zify [hk5] at hnat
    exact_mod_cast hnat
  have h2N : 2 ≤ 2 ^ N := two_le_two_pow hN
  have hkn : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 2 * k ≤ n by nlinarith)
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  intro heq
  rw [printedJ2_apply] at heq
  have hdiff : (5 * (k : ℝ) - 1) * (n : ℝ) + 2 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1 = 0 := by
    linarith
  nlinarith

/-- **Non-integrality of `printedJ2 n k` for even order `k`**: for `2 ∣ k`, `1 ≤ k`,
`2 ≤ N`, `n = k * 2 ^ N`, `¬ ∃ m : ℤ, printedJ2 n k = m`. -/
theorem printedJ2_not_integer_of_even {k N n : ℕ}
    (heven : 2 ∣ k) (hk : 1 ≤ k) (hN : 2 ≤ N) (hn : n = k * 2 ^ N) :
    ¬ ∃ m : ℤ, printedJ2 n k = m := by
  rcases heven with ⟨q, rfl⟩
  have hq : 1 ≤ q := by omega
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN
  rintro ⟨m, hm⟩
  rw [printedJ2_apply] at hm
  have h4R :
      ((4 * m : ℤ) : ℝ) =
        (((10 * (q : ℤ) - 1) * (8 * (q : ℤ) * (2 : ℤ) ^ N') - 40 * (q : ℤ) ^ 2 -
          (6 * (q : ℤ) - 1) : ℤ) : ℝ) := by
    have hnR : (n : ℝ) = ((2 * q : ℕ) : ℝ) * (2 : ℝ) ^ (N' + 2) := by exact_mod_cast hn
    have h4m : (4 : ℝ) * (m : ℝ) =
        (5 * ((2 * q : ℕ) : ℝ) - 1) * (n : ℝ) - 10 * ((2 * q : ℕ) : ℝ) ^ 2 -
          (3 * ((2 * q : ℕ) : ℝ) - 1) := by
      linarith
    rw [hnR] at h4m
    push_cast at h4m ⊢
    linear_combination h4m
  have h4Z :
      4 * m =
        (10 * (q : ℤ) - 1) * (8 * (q : ℤ) * (2 : ℤ) ^ N') - 40 * (q : ℤ) ^ 2 -
          (6 * (q : ℤ) - 1) :=
    Int.cast_injective h4R
  have hodd :
      2 * (2 * m) =
        2 * ((10 * (q : ℤ) - 1) * (4 * (q : ℤ) * (2 : ℤ) ^ N') - 20 * (q : ℤ) ^ 2 -
          3 * (q : ℤ)) + 1 := by
    linarith
  omega

/-- Explicit rational values and non-integrality of `printedJ2` at `(8, 2)` (`27 / 4`) and
`(32, 4)` (`437 / 4`). -/
theorem printedJ2_examples_not_integer :
    printedJ2 8 2 = 27 / 4 ∧ printedJ2 32 4 = 437 / 4 ∧
      (¬ ∃ m : ℤ, printedJ2 8 2 = m) ∧ (¬ ∃ m : ℤ, printedJ2 32 4 = m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [printedJ2_apply]
  · norm_num [printedJ2_apply]
  · exact printedJ2_not_integer_of_even (k := 2) (N := 2) (n := 8)
      (by decide) (by decide) (by decide) (by decide)
  · exact printedJ2_not_integer_of_even (k := 4) (N := 3) (n := 32)
      (by decide) (by decide) (by decide) (by decide)

private lemma poly_pos_of_prop6_domain {k N n : ℕ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hn : n = k * 2 ^ N) (h2 : 2 ≤ k ∨ 2 ≤ N) :
    (17 : ℝ) ≤
      (k : ℝ) * (5 * (k : ℝ) - 1) * (n : ℝ) + 2 * (k : ℝ) ^ 3 +
        (k : ℝ) * (7 * (k : ℝ) - 1) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rcases h2 with hk2 | hN2
  · have h2N : 2 ≤ 2 ^ N := two_le_two_pow hN
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by nlinarith)
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have h1 : (18 : ℝ) ≤ (k : ℝ) * (5 * (k : ℝ) - 1) := by nlinarith
    have hterm1 : (72 : ℝ) ≤ (k : ℝ) * (5 * (k : ℝ) - 1) * (n : ℝ) := by nlinarith
    nlinarith
  · have h2N : 4 ≤ 2 ^ N :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN2
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by nlinarith)
    have h1 : (4 : ℝ) ≤ (k : ℝ) * (5 * (k : ℝ) - 1) := by nlinarith
    have hterm1 : (16 : ℝ) ≤ (k : ℝ) * (5 * (k : ℝ) - 1) * (n : ℝ) := by nlinarith
    have hk2R : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hk3R : (1 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
    nlinarith

/-- **Universal disproof (Proposition 1 proof, line 322)**: for ALL `1 ≤ k`, `1 ≤ N`,
and `n = k * 2 ^ N` with `2 ≤ k ∨ 2 ≤ N`,
`(BSpline.dyadicRegularInnerProds N k : ℝ) ≠ printedRegularProp6 n k`. -/
theorem dyadicRegularInnerProds_ne_printedRegularProp6 {k N n : ℕ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hn : n = k * 2 ^ N) (h2 : 2 ≤ k ∨ 2 ≤ N) :
    (BSpline.dyadicRegularInnerProds N k : ℝ) ≠ printedRegularProp6 n k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hregR :
      (2 : ℝ) * (BSpline.dyadicRegularInnerProds N k : ℝ) +
          (5 * (k : ℝ) ^ 2 - (k : ℝ)) + 4 * (k : ℝ) ^ 2 * (N : ℝ) =
        (5 * (k : ℝ) - 1) * (n : ℝ) := by
    have hnat := BSpline.dyadicRegularInnerProds_formula N k
    rw [← hn] at hnat
    have hk5 : 1 ≤ 5 * k := by omega
    have hkm : k ≤ 5 * k ^ 2 := by nlinarith
    zify [hk5, hkm] at hnat
    exact_mod_cast hnat
  have hlog_simp :
      -2 * (k : ℝ) ^ 2 / Real.log 2 * Real.log (n : ℝ) +
          2 * (k : ℝ) ^ 2 * (Real.log (k : ℝ) / Real.log 2) =
        -2 * (k : ℝ) ^ 2 * (N : ℝ) := by
    have hnR : (n : ℝ) = (k : ℝ) * (2 : ℝ) ^ N := by exact_mod_cast hn
    rw [hnR, Real.log_mul hk_pos.ne' (by positivity), Real.log_pow]
    field_simp [hlog2]
    ring
  have hpolyR := poly_pos_of_prop6_domain hk hN hn h2
  intro heq
  have hP :
      printedRegularProp6 n k =
        (5 * (k : ℝ) - 1) / 4 * ((n : ℝ) - 1) - 2 * (k : ℝ) ^ 2 * (N : ℝ) +
          4 / (k : ℝ) - 3 * (k : ℝ) ^ 2 := by
    rw [printedRegularProp6_apply]
    linear_combination hlog_simp
  have hdiff :
      (5 * (k : ℝ) - 1) / 4 * (n : ℝ) + (k : ℝ) ^ 2 / 2 +
          (7 * (k : ℝ) - 1) / 4 - 4 / (k : ℝ) = 0 := by
    linarith [hregR, heq, hP]
  have hmul :
      4 * (k : ℝ) * ((5 * (k : ℝ) - 1) / 4 * (n : ℝ) + (k : ℝ) ^ 2 / 2 +
          (7 * (k : ℝ) - 1) / 4 - 4 / (k : ℝ)) =
        (k : ℝ) * (5 * (k : ℝ) - 1) * (n : ℝ) + 2 * (k : ℝ) ^ 3 +
          (k : ℝ) * (7 * (k : ℝ) - 1) - 16 := by
    field_simp [hk_pos.ne']
    ring
  rw [hdiff, mul_zero] at hmul
  linarith

/-- Concrete verification that the printed regular-splinet constant `4 / k` (line 322) differs
from `k / 4` at `k = 2`. -/
theorem printed_regular_four_div_k_ne :
    (4 : ℝ) / 2 ≠ (2 : ℝ) / 4 := by
  norm_num

/-- Concrete verification that the true combined constant term `- (6k - 1) / 4` differs from the
printed `- (3k - 1) / 4` in Proposition 1 (line 309) at `k = 2, n = 8`. -/
theorem printed_J2_ne_log_sum :
    ((5 * (2 : ℝ) - 1) / 4 * (8 : ℝ) - 5 * (2 : ℝ) ^ 2 / 2 - (6 * (2 : ℝ) - 1) / 4) ≠
      printedJ2 8 2 := by
  norm_num [printedJ2_apply]

/-- Universal verification that the true combined constant term `- (6k - 1) / 4` differs from the
printed `- (3k - 1) / 4` in Proposition 1 (line 309) for all `k : ℕ` with `1 ≤ k` and `n : ℕ`. -/
theorem printed_log_sum_ne_printedJ2 {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ((5 * (k : ℝ) - 1) / 4 * (n : ℝ) - 5 * (k : ℝ) ^ 2 / 2 - (6 * (k : ℝ) - 1) / 4) ≠
      printedJ2 n k := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [printedJ2_apply]
  intro heq
  linarith

/-- Standing-hypothesis non-vacuity witness for Proposition 1 (`k = 3, N = 2, n = 12`). -/
theorem exists_proposition1_intended_domain_witness :
    ∃ k N n : ℕ, 1 ≤ k ∧ 1 ≤ N ∧ n = k * 2 ^ N ∧ k = 3 ∧ N = 2 ∧ n = 12 ∧
      oneSidedGSPeriodicTotal n k = 51 ∧ dyadicPeriodicSplinetTotal N k = 57 ∧
      dyadicPeriodicSplinetUpperBound N k = 66 ∧
      (oneSidedGSPeriodicTotal n k : ℤ) ≠ printedJ1 n k ∧
      (dyadicPeriodicSplinetTotal N k : ℝ) ≠ printedJ2 n k := by
  refine ⟨3, 2, 12, by decide, by decide, by decide, rfl, rfl, rfl,
    by decide, by decide, by decide, ?_, ?_⟩
  · exact oneSidedGSPeriodicTotal_ne_printedJ1 (N := 2) (by decide) (by decide) (by decide)
  · exact dyadicPeriodicSplinetTotal_ne_printedJ2 (N := 2) (by decide) (by decide) (by decide)

end Papers.arxiv_2302_07552
