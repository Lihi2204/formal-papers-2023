/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharadwaj B V K, Pallav Kumar Baruah,
   "Oscillation criteria for higher order coupled systems", arXiv:2303.02914,
   https://arxiv.org/abs/2303.02914. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02914.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Counterexamples for Missing Parity and Boundedness Hypotheses in Theorems 3.1 and 3.2

Constructs explicit, standard-Lean-axioms counterexamples demonstrating why both standing
structural hypotheses added in our formalization of Bharadwaj and Baruah (`arXiv:2303.02914v1`)
are sharp and indispensable for Theorems 3.1 and 3.2:

1. **Odd differential orders (`erratum_theorem1_odd_order_counterexample`)**: for
   `(n₁, n₂) = (2, 3)` (`n₁ + n₂ = 5` odd), `lam₁ = lam₂ = 2` (`lam₁ * lam₂ = 4 > 1`),
   `a₁(t) = 2(t + 1)⁻¹`, and `a₂(t) = 6(t + 1)⁻²`, the bounded $C^\infty$ pair
   `x₁(t) = x₂(t) = (t + 1)⁻¹` satisfies every hypothesis of Theorems 3.1 and 3.2 except parity,
   yet is strictly positive and non-oscillating on `[0, ∞)`.
2. **Unbounded proper solutions (`erratum_theorem1_unbounded_counterexample`)**: even for even
   differential orders `(n₁, n₂) = (2, 2)`, superlinear exponents `lam₁ = 4`, `lam₂ = 1 / 2`
   (`lam₁ * lam₂ = 2 > 1`), and two-sided sign-power bounds with `M = 1`, when the global
   boundedness hypothesis on `(x₁, x₂)` is dropped there exists a Carathéodory system with
   divergent first moment integral, convergent second moment integral, and divergent nested
   moment integral admitting an unbounded proper non-oscillating solution `x₁(t), x₂(t) ≥ 1`.

## Main declarations

* `Papers.«arxiv-2303.02914».erratum_theorem1_odd_order_counterexample`: bounded $C^\infty$
  non-oscillating counterexample for `(n₁, n₂) = (2, 3)`.
* `Papers.«arxiv-2303.02914».erratum_theorem1_unbounded_counterexample`: unbounded proper
  non-oscillating counterexample for `(n₁, n₂) = (2, 2)` and `(lam₁, lam₂) = (4, 1 / 2)`.

## Formalization notes

See `README.md#formalization-notes` for full mathematical details of Discrepancies 1 and 2.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2303_02914

/-! ### 1. Shared Sign-Bound and Integral Divergence Helpers -/

private lemma satisfiesSignBounds_of_mul_rpow_sign {a₁ a₂ : ℝ → ℝ}
    (ha₁ : ∀ t ≥ (0 : ℝ), 0 ≤ a₁ t) (ha₂ : ∀ t ≥ (0 : ℝ), 0 ≤ a₂ t)
    (lam₁ lam₂ : ℝ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    SatisfiesSignBounds
      (fun t y ↦ a₁ t * |y| ^ lam₁ * Real.sign y)
      (fun t y ↦ -(a₂ t * |y| ^ lam₂ * Real.sign y))
      a₁ a₂ lam₁ lam₂ 1 := by
  intro t ht y
  have hsign_sq : (Real.sign y) ^ 2 ≤ 1 := by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [Real.sign_of_neg hy]
    · simp
    · simp [Real.sign_of_pos hy]
  have h_gen : ∀ (c lam : ℝ), 0 ≤ c → 0 < lam →
      c * |y| ^ lam ≤ c * |y| ^ lam * Real.sign y * Real.sign y ∧
        c * |y| ^ lam * Real.sign y * Real.sign y ≤ 1 * c * |y| ^ lam := by
    intro c lam hc hlam
    refine ⟨?_, ?_⟩
    · rcases eq_or_ne y 0 with rfl | hy
      · simp [Real.zero_rpow (ne_of_gt hlam)]
      · have hsq : Real.sign y * Real.sign y = 1 := by
          rcases lt_trichotomy y 0 with h | rfl | h
          · simp [Real.sign_of_neg h]
          · exact absurd rfl hy
          · simp [Real.sign_of_pos h]
        exact le_of_eq (by
          calc c * |y| ^ lam = c * |y| ^ lam * (Real.sign y * Real.sign y) := by
                rw [hsq, mul_one]
            _ = c * |y| ^ lam * Real.sign y * Real.sign y := by ring)
    · have h1 : c * |y| ^ lam * Real.sign y * Real.sign y =
          c * |y| ^ lam * (Real.sign y) ^ 2 := by ring
      rw [h1, one_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsign_sq
        (mul_nonneg hc (Real.rpow_nonneg (abs_nonneg _) _))
  refine ⟨h_gen (a₁ t) lam₁ (ha₁ t ht) hlam₁, ?_⟩
  have heq : -(-(a₂ t * |y| ^ lam₂ * Real.sign y)) * Real.sign y =
      a₂ t * |y| ^ lam₂ * Real.sign y * Real.sign y := by ring
  rw [heq]
  exact h_gen (a₂ t) lam₂ (ha₂ t ht) hlam₂

private lemma disjoint_Ico_of_step {α : ℕ → ℝ} (hstep : ∀ k, α k + 1 ≤ α (k + 1)) :
    Pairwise fun j k ↦ Disjoint (Set.Ico (α j) (α j + 1)) (Set.Ico (α k) (α k + 1)) := by
  have hlt : ∀ {j k : ℕ}, j < k → α j + 1 ≤ α k := by
    intro j k hjk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with rfl | hjk'
      · exact hstep j
      · exact le_trans (ih hjk') (by linarith [hstep k])
  intro j k hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact Set.disjoint_left.mpr fun t hj hk ↦ by linarith [hj.2, hk.1, hlt h]
  · exact Set.disjoint_left.mpr fun t hj hk ↦ by linarith [hk.2, hj.1, hlt h]

private lemma not_integrableOn_Ioi_of_unit_intervals {α : ℕ → ℝ}
    (hα₀ : 0 < α 0) (hstep : ∀ k, α k + 1 ≤ α (k + 1))
    {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : ∀ k : ℕ, ∀ t ∈ Set.Ico (α k) (α k + 1), c ≤ g t) :
    ¬ IntegrableOn g (Set.Ioi 0) := by
  intro hint
  have hα_pos : ∀ k : ℕ, 0 < α k := by
    intro k
    induction k with
    | zero => exact hα₀
    | succ k ih => linarith [hstep k]
  have hsub : ∀ k : ℕ, Set.Ico (α k) (α k + 1) ⊆ Set.Ioi 0 :=
    fun k t ht ↦ lt_of_lt_of_le (hα_pos k) ht.1
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ t in Set.Ioi (0 : ℝ), ‖g t‖) / c)
  have hNc : ∫ t in Set.Ioi (0 : ℝ), ‖g t‖ < (N : ℝ) * c := (div_lt_iff₀ hc).mp hN
  let U : Set ℝ := ⋃ k ∈ Finset.range N, Set.Ico (α k) (α k + 1)
  have hU_sub : U ⊆ Set.Ioi 0 := Set.iUnion₂_subset fun k _ ↦ hsub k
  have hdisj := (disjoint_Ico_of_step hstep).set_pairwise (Finset.range N : Set ℕ)
  have h_union : ∫ t in U, ‖g t‖ =
      ∑ k ∈ Finset.range N, ∫ t in Set.Ico (α k) (α k + 1), ‖g t‖ :=
    MeasureTheory.integral_biUnion_finset (Finset.range N)
      (fun _ _ ↦ measurableSet_Ico) hdisj
      (fun k _ ↦ IntegrableOn.mono_set hint.norm (hsub k))
  have h_term : ∀ k : ℕ, c ≤ ∫ t in Set.Ico (α k) (α k + 1), ‖g t‖ := by
    intro k
    have hconst : ∫ _ in Set.Ico (α k) (α k + 1), c = c := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by linarith)]
      ring
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ico_lt_top.ne))
      (IntegrableOn.mono_set hint.norm (hsub k)) measurableSet_Ico
      fun t ht ↦ le_trans (hg k t ht) (Real.le_norm_self (g t))
  have h_sum : (N : ℝ) * c ≤ ∫ t in U, ‖g t‖ := by
    rw [h_union]
    calc (N : ℝ) * c = ∑ _ ∈ Finset.range N, c := by simp
      _ ≤ ∑ k ∈ Finset.range N, ∫ t in Set.Ico (α k) (α k + 1), ‖g t‖ :=
          Finset.sum_le_sum fun k _ ↦ h_term k
  have h_mono : ∫ t in U, ‖g t‖ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖g t‖ :=
    setIntegral_mono_set hint.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun _ h ↦ hU_sub h)
  linarith

/-! ### 2. Counterexample for Odd Differential Orders (Erratum 1) -/

private lemma hasDerivAt_inv_add_one (t : ℝ) (ht : t + 1 ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (s + 1)⁻¹) (-((t + 1) ^ 2)⁻¹) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
  refine (HasDerivAt.inv h1 ht).congr_deriv ?_
  ring

private lemma hasDerivAt_neg_inv_sq_add_one (t : ℝ) (ht : t + 1 ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ -((s + 1) ^ 2)⁻¹) (2 * ((t + 1) ^ 3)⁻¹) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
  have h2 := HasDerivAt.pow h1 2
  have hinv := HasDerivAt.inv h2 (pow_ne_zero 2 ht)
  have h3 := HasDerivAt.const_mul (-1 : ℝ) hinv
  have h4 : HasDerivAt (fun s : ℝ ↦ -((s + 1) ^ 2)⁻¹)
      (-1 * (-(↑(2 : ℕ) * (t + 1) ^ (2 - 1) * 1) / ((fun s : ℝ ↦ s + 1) ^ 2) t ^ 2)) t := by
    convert h3 using 1
    ext s; simp
  refine h4.congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  field_simp [ht]

private lemma hasDerivAt_two_inv_cube_add_one (t : ℝ) (ht : t + 1 ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ 2 * ((s + 1) ^ 3)⁻¹) (-6 * ((t + 1) ^ 4)⁻¹) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
  have h3 := HasDerivAt.pow h1 3
  have hinv := HasDerivAt.inv h3 (pow_ne_zero 3 ht)
  have hmul : HasDerivAt (fun s : ℝ ↦ 2 * ((s + 1) ^ 3)⁻¹) _ t :=
    HasDerivAt.const_mul (2 : ℝ) hinv
  refine hmul.congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, mul_one]
  field_simp [ht]
  ring

private lemma contDiffOn_inv_add_one (m : ℕ) :
    ContDiffOn ℝ (m : WithTop ℕ∞) (fun s : ℝ ↦ (s + 1)⁻¹) (Set.Ici 0) := by
  have hbase : ContDiffOn ℝ ⊤ (fun s : ℝ ↦ s + 1) (Set.Ici 0) :=
    (contDiff_id.add contDiff_const).contDiffOn
  have hcont : ContDiffOn ℝ ⊤ (fun s : ℝ ↦ (s + 1)⁻¹) (Set.Ici 0) :=
    hbase.inv fun s hs ↦ by
      have hs0 : 0 ≤ s := hs
      linarith
  exact hcont.of_le le_top

private lemma iteratedDerivWithin_inv_add_one_eq {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    iteratedDerivWithin 1 (fun s : ℝ ↦ (s + 1)⁻¹) (Set.Ici 0) t = -((t + 1) ^ 2)⁻¹ ∧
      iteratedDerivWithin 2 (fun s : ℝ ↦ (s + 1)⁻¹) (Set.Ici 0) t = 2 * ((t + 1) ^ 3)⁻¹ ∧
      iteratedDerivWithin 3 (fun s : ℝ ↦ (s + 1)⁻¹) (Set.Ici 0) t = -6 * ((t + 1) ^ 4)⁻¹ := by
  have ht1 : t + 1 ≠ 0 := by linarith [Set.mem_Ici.mp ht]
  have h1 : ∀ s ∈ Set.Ici (0 : ℝ),
      iteratedDerivWithin 1 (fun r : ℝ ↦ (r + 1)⁻¹) (Set.Ici 0) s = -((s + 1) ^ 2)⁻¹ := by
    intro s hs
    have hs1 : s + 1 ≠ 0 := by linarith [Set.mem_Ici.mp hs]
    rw [iteratedDerivWithin_one]
    exact (hasDerivAt_inv_add_one s hs1).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s hs)
  have h2 : ∀ s ∈ Set.Ici (0 : ℝ),
      iteratedDerivWithin 2 (fun r : ℝ ↦ (r + 1)⁻¹) (Set.Ici 0) s = 2 * ((s + 1) ^ 3)⁻¹ := by
    intro s hs
    have hs1 : s + 1 ≠ 0 := by linarith [Set.mem_Ici.mp hs]
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ]
    have hd := ((hasDerivAt_neg_inv_sq_add_one s hs1).hasDerivWithinAt.congr
      (fun r hr ↦ h1 r hr) (h1 s hs))
    exact hd.derivWithin (uniqueDiffOn_Ici 0 s hs)
  have h3 : iteratedDerivWithin 3 (fun r : ℝ ↦ (r + 1)⁻¹) (Set.Ici 0) t =
      -6 * ((t + 1) ^ 4)⁻¹ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ]
    have hd := ((hasDerivAt_two_inv_cube_add_one t ht1).hasDerivWithinAt.congr
      (fun r hr ↦ h2 r hr) (h2 t ht))
    exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)
  exact ⟨h1 t ht, h2 t ht, h3⟩

private lemma not_integrableOn_Ioi_of_ge_one_tail {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ∀ t ≥ T, 1 ≤ g t) : ¬ IntegrableOn g (Set.Ioi 0) := by
  intro hint
  have hintT : IntegrableOn g (Set.Ioi T) := hint.mono_set (Set.Ioi_subset_Ioi hT)
  obtain ⟨N, hN⟩ := exists_nat_gt (∫ t in Set.Ioi T, ‖g t‖)
  have hle : (N : ℝ) ≤ ∫ t in Set.Ioi T, ‖g t‖ := by
    have hsub : Set.Ioc T (T + N) ⊆ Set.Ioi T := Set.Ioc_subset_Ioi_self
    have h1 : ∫ t in Set.Ioc T (T + N), (1 : ℝ) ≤
        ∫ t in Set.Ioc T (T + N), ‖g t‖ := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (IntegrableOn.mono_set hintT.norm hsub) measurableSet_Ioc fun t ht ↦ ?_
      have hgt : 1 ≤ g t := hg t (le_of_lt ht.1)
      rw [Real.norm_of_nonneg (le_trans zero_le_one hgt)]
      exact hgt
    have h2 : ∫ t in Set.Ioc T (T + N), ‖g t‖ ≤ ∫ t in Set.Ioi T, ‖g t‖ :=
      setIntegral_mono_set hintT.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun _ h ↦ hsub h)
    have h_const : ∫ t in Set.Ioc T (T + N), (1 : ℝ) = (N : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc]
      simp
    linarith
  linarith

/-- **Counterexample demonstrating the necessity of even orders in Theorems 3.1 and 3.2**:
for `(n₁, n₂) = (2, 3)`, `lam₁ = lam₂ = 2` (`lam₁ * lam₂ = 4 > 1`), `a₁(t) = 2 (t + 1)⁻¹`,
`a₂(t) = 6 (t + 1)⁻²`, `f₁(t, y) = a₁(t) |y|² sign y`, `f₂(t, y) = -a₂(t) |y|² sign y`,
the $C^\infty$ pair `x₁(t) = (t + 1)⁻¹`, `x₂(t) = (t + 1)⁻¹` is a bounded (`0 < x_i(t) ≤ 1`),
proper solution on `[0, ∞)` satisfying all standing hypotheses of Theorems 3.1 and 3.2
(including nonnegativity, local integrability, Carathéodory conditions, two-sided sign-power
bounds with `M = 1`, and divergence of both moment integrals (3.2) and (3.3)), yet `x₁(t) > 0`
and `x₂(t) > 0` for all `t ≥ 0`. -/
theorem erratum_theorem1_odd_order_counterexample :
    let a₁ : ℝ → ℝ := fun t ↦ 2 * (t + 1)⁻¹
    let a₂ : ℝ → ℝ := fun t ↦ 6 * ((t + 1) ^ 2)⁻¹
    let f₁ : ℝ → ℝ → ℝ := fun t y ↦ a₁ t * |y| ^ (2 : ℝ) * Real.sign y
    let f₂ : ℝ → ℝ → ℝ := fun t y ↦ -(a₂ t * |y| ^ (2 : ℝ) * Real.sign y)
    let x₁ : ℝ → ℝ := fun t ↦ (t + 1)⁻¹
    let x₂ : ℝ → ℝ := fun t ↦ (t + 1)⁻¹
    (∀ t ≥ (0 : ℝ), 0 ≤ a₁ t) ∧ (∀ t ≥ (0 : ℝ), 0 ≤ a₂ t) ∧
      LocallyIntegrableOn a₁ (Set.Ici 0) ∧ LocallyIntegrableOn a₂ (Set.Ici 0) ∧
      IsCaratheodoryOn f₁ 0 ∧ IsCaratheodoryOn f₂ 0 ∧
      SatisfiesSignBounds f₁ f₂ a₁ a₂ 2 2 1 ∧
      DivergesMomentIntegral 2 a₁ ∧ DivergesMomentIntegral 3 a₂ ∧
      IsProperSolution 2 3 f₁ f₂ 0 x₁ x₂ ∧
      (∀ t ≥ (0 : ℝ), |x₁ t| ≤ 1 ∧ |x₂ t| ≤ 1) ∧
      IsNonOscillatingOn 0 x₁ x₂ ∧ ¬ IsOscillatingOn 0 x₁ x₂ := by
  intro a₁ a₂ f₁ f₂ x₁ x₂
  have ha₁_nn : ∀ t ≥ (0 : ℝ), 0 ≤ a₁ t := fun t ht ↦ by
    have : 0 < t + 1 := by linarith
    dsimp only [a₁]; positivity
  have ha₂_nn : ∀ t ≥ (0 : ℝ), 0 ≤ a₂ t := fun t ht ↦ by
    have : 0 < t + 1 := by linarith
    dsimp only [a₂]; positivity
  have ha₁_cont : ContinuousOn a₁ (Set.Ici 0) :=
    continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun s hs ↦ by
      have hs0 : 0 ≤ s := hs
      linarith)
  have ha₂_cont : ContinuousOn a₂ (Set.Ici 0) :=
    continuousOn_const.mul
      (ContinuousOn.inv₀ ((continuousOn_id.add continuousOn_const).pow 2) fun s hs ↦ by
        have hs0 : 0 ≤ s := hs
        have hpos : 0 < s + 1 := by linarith
        positivity)
  have ha₁_loc : LocallyIntegrableOn a₁ (Set.Ici 0) :=
    ha₁_cont.locallyIntegrableOn measurableSet_Ici
  have ha₂_loc : LocallyIntegrableOn a₂ (Set.Ici 0) :=
    ha₂_cont.locallyIntegrableOn measurableSet_Ici
  have hf₁_cara : IsCaratheodoryOn f₁ 0 := by
    have h0 := IsCaratheodoryOn.of_mul_rpow_sign (c := 1) (a := a₁) (lam := 2) (t₀ := 0)
      (by fun_prop) ha₁_loc (by norm_num)
    convert h0 using 2
    ext t; simp [f₁, a₁]
  have hf₂_cara : IsCaratheodoryOn f₂ 0 := by
    have h0 := IsCaratheodoryOn.of_mul_rpow_sign (c := -1) (a := a₂) (lam := 2) (t₀ := 0)
      (by fun_prop) ha₂_loc (by norm_num)
    convert h0 using 2
    ext t; simp [f₂, a₂]
  have hbounds : SatisfiesSignBounds f₁ f₂ a₁ a₂ 2 2 1 :=
    satisfiesSignBounds_of_mul_rpow_sign ha₁_nn ha₂_nn 2 2 (by norm_num) (by norm_num)
  have hdiv₁ : DivergesMomentIntegral 2 a₁ := by
    rw [divergesMomentIntegral_def]
    refine not_integrableOn_Ioi_of_ge_one_tail zero_le_one fun t ht ↦ ?_
    have ht1 : 0 < t + 1 := by linarith
    have heq : (t ^ (2 - 1) / ((2 - 1).factorial : ℝ)) * a₁ t = 2 * t * (t + 1)⁻¹ := by
      dsimp only [a₁]
      simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      ring
    rw [heq, le_mul_inv_iff₀ ht1]
    linarith
  have hdiv₂ : DivergesMomentIntegral 3 a₂ := by
    rw [divergesMomentIntegral_def]
    refine not_integrableOn_Ioi_of_ge_one_tail (by norm_num : (0 : ℝ) ≤ 3) fun t ht ↦ ?_
    have ht1 : 0 < (t + 1) ^ 2 := by positivity
    have heq : (t ^ (3 - 1) / ((3 - 1).factorial : ℝ)) * a₂ t =
        3 * t ^ 2 * ((t + 1) ^ 2)⁻¹ := by
      dsimp only [a₂]
      have hfac : ((3 - 1).factorial : ℝ) = 2 := by norm_num
      rw [hfac]
      ring
    rw [heq, le_mul_inv_iff₀ ht1]
    nlinarith
  have hsol : IsProperSolution 2 3 f₁ f₂ 0 x₁ x₂ := by
    have hcar₁ : ODE.HasCaratheodoryDerivOn 2 x₁ (fun t ↦ f₁ t (x₂ t)) 0 := by
      have hbase := ODE.HasCaratheodoryDerivOn.of_contDiffOn (by decide : 1 ≤ 2)
        (contDiffOn_inv_add_one 2)
      rcases hbase with ⟨hn, hc, hint⟩
      refine ⟨hn, hc, fun a b ha hab ↦ ?_⟩
      rcases hint a b ha hab with ⟨hi, heq⟩
      have hcongr : ∀ s ∈ Set.Icc a b,
          iteratedDerivWithin 2 x₁ (Set.Ici 0) s = f₁ s (x₂ s) := by
        intro s hs
        have hs0 : s ∈ Set.Ici (0 : ℝ) := le_trans ha hs.1
        have hs1 : 0 < s + 1 := by linarith [Set.mem_Ici.mp hs0]
        rw [(iteratedDerivWithin_inv_add_one_eq hs0).2.1]
        dsimp only [f₁, a₁, x₂]
        rw [abs_of_pos (inv_pos.mpr hs1), Real.sign_of_pos (inv_pos.mpr hs1), Real.rpow_two]
        field_simp [ne_of_gt hs1]
      refine ⟨hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
          (Filter.Eventually.of_forall fun s hs ↦
            hcongr s (Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc hs))),
        heq.trans (intervalIntegral.integral_congr fun s hs ↦
          hcongr s (Set.uIcc_of_le hab ▸ hs))⟩
    have hcar₂ : ODE.HasCaratheodoryDerivOn 3 x₂ (fun t ↦ f₂ t (x₁ t)) 0 := by
      have hbase := ODE.HasCaratheodoryDerivOn.of_contDiffOn (by decide : 1 ≤ 3)
        (contDiffOn_inv_add_one 3)
      rcases hbase with ⟨hn, hc, hint⟩
      refine ⟨hn, hc, fun a b ha hab ↦ ?_⟩
      rcases hint a b ha hab with ⟨hi, heq⟩
      have hcongr : ∀ s ∈ Set.Icc a b,
          iteratedDerivWithin 3 x₂ (Set.Ici 0) s = f₂ s (x₁ s) := by
        intro s hs
        have hs0 : s ∈ Set.Ici (0 : ℝ) := le_trans ha hs.1
        have hs1 : 0 < s + 1 := by linarith [Set.mem_Ici.mp hs0]
        rw [(iteratedDerivWithin_inv_add_one_eq hs0).2.2]
        dsimp only [f₂, a₂, x₁]
        rw [abs_of_pos (inv_pos.mpr hs1), Real.sign_of_pos (inv_pos.mpr hs1), Real.rpow_two]
        field_simp [ne_of_gt hs1]
      refine ⟨hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
          (Filter.Eventually.of_forall fun s hs ↦
            hcongr s (Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc hs))),
        heq.trans (intervalIntegral.integral_congr fun s hs ↦
          hcongr s (Set.uIcc_of_le hab ▸ hs))⟩
    refine IsProperSolution.of_nonOscillating ⟨hcar₁, hcar₂⟩ ⟨0, le_rfl, fun t ht ↦ ?_⟩
    have ht1 : t + 1 ≠ 0 := by linarith
    exact ⟨inv_ne_zero ht1, inv_ne_zero ht1⟩
  have hbdd : ∀ t ≥ (0 : ℝ), |x₁ t| ≤ 1 ∧ |x₂ t| ≤ 1 := by
    intro t ht
    have ht1 : 0 < t + 1 := by linarith
    have hle : (t + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [abs_of_pos (inv_pos.mpr ht1)]
    exact ⟨hle, hle⟩
  have hnonosc : IsNonOscillatingOn 0 x₁ x₂ := by
    refine ⟨0, le_rfl, fun t ht ↦ ?_⟩
    have ht1 : t + 1 ≠ 0 := by linarith
    exact ⟨inv_ne_zero ht1, inv_ne_zero ht1⟩
  have hnot_osc : ¬ IsOscillatingOn 0 x₁ x₂ := by
    intro hosc
    obtain ⟨t, ht, hxt⟩ := hosc.1 0 le_rfl
    have ht1 : t + 1 ≠ 0 := by linarith
    exact inv_ne_zero ht1 hxt
  exact ⟨ha₁_nn, ha₂_nn, ha₁_loc, ha₂_loc, hf₁_cara, hf₂_cara, hbounds, hdiv₁, hdiv₂,
    hsol, hbdd, hnonosc, hnot_osc⟩

/-! ### 3. Pulse Sequences, Disjoint-Interval Sums, and Unbounded Counterexample (Erratum 2) -/

private def seqT : ℕ → ℝ
  | 0 => 2
  | k + 1 => (32 : ℝ) ^ (k + 1) * (seqT k) ^ 8

private def seqS (k : ℕ) : ℝ := (seqT k) ^ 4

private lemma seqT_zero : seqT 0 = 2 := rfl

private lemma seqT_succ (k : ℕ) : seqT (k + 1) = (32 : ℝ) ^ (k + 1) * (seqT k) ^ 8 := rfl

private lemma seqS_def (k : ℕ) : seqS k = (seqT k) ^ 4 := rfl

private lemma two_le_seqT (k : ℕ) : 2 ≤ seqT k := by
  induction k with
  | zero => norm_num [seqT]
  | succ k ih =>
    rw [seqT_succ]
    have h32 : (1 : ℝ) ≤ (32 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have h8 : (2 : ℝ) ≤ (seqT k) ^ 8 := by
      calc (2 : ℝ) ≤ 2 ^ 8 := by norm_num
        _ ≤ (seqT k) ^ 8 := pow_le_pow_left₀ (by norm_num) ih 8
    calc (2 : ℝ) = 1 * 2 := (one_mul 2).symm
      _ ≤ (32 : ℝ) ^ (k + 1) * (seqT k) ^ 8 := mul_le_mul h32 h8 (by norm_num) (by positivity)

private lemma seqT_pos (k : ℕ) : 0 < seqT k :=
  lt_of_lt_of_le (by norm_num) (two_le_seqT k)

private lemma sixteen_le_seqS (k : ℕ) : 16 ≤ seqS k := by
  rw [seqS_def]
  calc (16 : ℝ) = 2 ^ 4 := by norm_num
    _ ≤ (seqT k) ^ 4 := pow_le_pow_left₀ (by norm_num) (two_le_seqT k) 4

private lemma seqS_pos (k : ℕ) : 0 < seqS k :=
  lt_of_lt_of_le (by norm_num) (sixteen_le_seqS k)

private lemma two_mul_seqT_add_one_le_seqS (k : ℕ) : 2 * (seqT k + 1) ≤ seqS k := by
  have ht : 2 ≤ seqT k := two_le_seqT k
  have h2 : 4 ≤ (seqT k) ^ 2 := by nlinarith
  have h3 : 8 ≤ (seqT k) ^ 3 := by nlinarith
  have h4 : 8 * seqT k ≤ (seqT k) ^ 4 := by nlinarith
  rw [seqS_def]
  linarith

private lemma seqT_add_one_lt_seqS (k : ℕ) : seqT k + 1 < seqS k := by
  linarith [seqT_pos k, two_mul_seqT_add_one_le_seqS k]

private lemma two_mul_seqS_add_one_le_seqT_succ (k : ℕ) : 2 * (seqS k + 1) ≤ seqT (k + 1) := by
  rw [seqT_succ, show (seqT k) ^ 8 = (seqS k) ^ 2 by rw [seqS_def]; ring]
  have hs : 16 ≤ seqS k := sixteen_le_seqS k
  have hs2 : 16 * seqS k ≤ (seqS k) ^ 2 := by nlinarith
  have h32 : (32 : ℝ) ≤ (32 : ℝ) ^ (k + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero k)
  have hmul : 32 * (16 * seqS k) ≤ (32 : ℝ) ^ (k + 1) * (seqS k) ^ 2 := by gcongr
  linarith

private lemma seqS_add_one_lt_seqT_succ (k : ℕ) : seqS k + 1 < seqT (k + 1) := by
  linarith [seqS_pos k, two_mul_seqS_add_one_le_seqT_succ k]

private lemma seqT_add_one_le_succ (k : ℕ) : seqT k + 1 ≤ seqT (k + 1) := by
  linarith [seqT_add_one_lt_seqS k, seqS_add_one_lt_seqT_succ k]

private lemma seqS_add_one_le_succ (k : ℕ) : seqS k + 1 ≤ seqS (k + 1) := by
  linarith [seqS_add_one_lt_seqT_succ k, seqT_add_one_lt_seqS (k + 1)]

private lemma seqT_mono : Monotone seqT :=
  monotone_nat_of_le_succ fun k ↦ by linarith [seqT_add_one_le_succ k]

private noncomputable def pulseSum (α c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, (Set.Ico (α k) (α k + 1)).indicator (fun _ ↦ c k) t

private lemma pulseSum_eq_of_mem {α c : ℕ → ℝ} (hstep : ∀ k, α k + 1 ≤ α (k + 1))
    {k : ℕ} {t : ℝ} (ht : t ∈ Set.Ico (α k) (α k + 1)) :
    pulseSum α c t = c k := by
  dsimp only [pulseSum]
  rw [tsum_eq_single k (fun j hj ↦
    Set.indicator_of_notMem (Set.disjoint_right.mp (disjoint_Ico_of_step hstep hj) ht) _),
    Set.indicator_of_mem ht]

private lemma pulseSum_eq_zero_of_forall_notMem {α c : ℕ → ℝ} {t : ℝ}
    (ht : ∀ k, t ∉ Set.Ico (α k) (α k + 1)) :
    pulseSum α c t = 0 := by
  simp [pulseSum, Set.indicator_of_notMem (ht _)]

private lemma pulseSum_nonneg {α c : ℕ → ℝ} (hstep : ∀ k, α k + 1 ≤ α (k + 1))
    (hc : ∀ k, 0 ≤ c k) (t : ℝ) :
    0 ≤ pulseSum α c t := by
  by_cases h : ∃ k, t ∈ Set.Ico (α k) (α k + 1)
  · obtain ⟨k, hk⟩ := h
    rw [pulseSum_eq_of_mem hstep hk]
    exact hc k
  · push Not at h
    rw [pulseSum_eq_zero_of_forall_notMem h]

private lemma pulseSum_measurable {α c : ℕ → ℝ} (hstep : ∀ k, α k + 1 ≤ α (k + 1)) :
    Measurable (pulseSum α c) := by
  let g : ℕ → ℝ → ℝ := fun k t ↦ (Set.Ico (α k) (α k + 1)).indicator (fun _ ↦ c k) t
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ measurable_const.indicator measurableSet_Ico
  have h_tend : ∀ t : ℝ,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, g k t) atTop (𝓝 (pulseSum α c t)) := by
    intro t
    refine HasSum.tendsto_sum_nat ?_
    by_cases h : ∃ k, t ∈ Set.Ico (α k) (α k + 1)
    · obtain ⟨k, hk⟩ := h
      rw [pulseSum_eq_of_mem hstep hk]
      have hsingle : HasSum (fun j ↦ g j t) (g k t) :=
        hasSum_single k fun j hj ↦
          Set.indicator_of_notMem (Set.disjoint_right.mp (disjoint_Ico_of_step hstep hj) hk) _
      simpa [g, Set.indicator_of_mem hk] using hsingle
    · push Not at h
      rw [pulseSum_eq_zero_of_forall_notMem h]
      simp [g, Set.indicator_of_notMem (h _)]
  exact measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum _ fun k _ ↦ hg_meas k)
    (tendsto_pi_nhds.mpr h_tend)

private lemma pulseSum_integrable_and_integral_le {α c : ℕ → ℝ}
    (hstep : ∀ k, α k + 1 ≤ α (k + 1)) (hc_nn : ∀ k, 0 ≤ c k)
    {M : ℝ} (hM : 0 ≤ M) (hc_le : ∀ k, c k ≤ M * (2 : ℝ)⁻¹ ^ k) :
    Integrable (pulseSum α c) volume ∧ ∫ t, pulseSum α c t ≤ 2 * M := by
  have hmeas := pulseSum_measurable (c := c) hstep
  have hnn := pulseSum_nonneg hstep hc_nn
  let g : ℕ → ℝ → ℝ := fun k t ↦ (Set.Ico (α k) (α k + 1)).indicator (fun _ ↦ c k) t
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ measurable_const.indicator measurableSet_Ico
  have h_enorm : ∀ t : ℝ, ‖pulseSum α c t‖ₑ = ∑' k : ℕ, ‖g k t‖ₑ := by
    intro t
    by_cases h : ∃ k, t ∈ Set.Ico (α k) (α k + 1)
    · obtain ⟨k, hk⟩ := h
      rw [pulseSum_eq_of_mem hstep hk]
      have hsingle : ∑' j : ℕ, ‖g j t‖ₑ = ‖g k t‖ₑ :=
        tsum_eq_single k fun j hj ↦ by
          simp [g, Set.indicator_of_notMem
            (Set.disjoint_right.mp (disjoint_Ico_of_step hstep hj) hk)]
      rw [hsingle]
      simp [g, Set.indicator_of_mem hk]
    · push Not at h
      rw [pulseSum_eq_zero_of_forall_notMem h]
      simp [g, Set.indicator_of_notMem (h _)]
  have h_lint_eq : ∫⁻ t, ‖pulseSum α c t‖ₑ ∂volume = ∑' k : ℕ, ∫⁻ t, ‖g k t‖ₑ ∂volume := by
    rw [lintegral_congr h_enorm]
    exact MeasureTheory.lintegral_tsum fun k ↦ (hg_meas k).eNorm.aemeasurable
  have h_term : ∀ k : ℕ, (∫⁻ t, ‖g k t‖ₑ ∂volume) ≤ ENNReal.ofReal M * (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have h_ind : (fun t ↦ ‖g k t‖ₑ) = (Set.Ico (α k) (α k + 1)).indicator (fun _ ↦ ‖c k‖ₑ) := by
      ext t
      by_cases ht : t ∈ Set.Ico (α k) (α k + 1) <;> simp [g, ht]
    rw [h_ind, lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
      show (α k + 1) - α k = 1 by ring, ENNReal.ofReal_one, mul_one,
      Real.eNorm_of_nonneg (hc_nn k)]
    calc ENNReal.ofReal (c k)
        ≤ ENNReal.ofReal (M * (2 : ℝ)⁻¹ ^ k) := ENNReal.ofReal_le_ofReal (hc_le k)
      _ = ENNReal.ofReal M * (2⁻¹ : ℝ≥0∞) ^ k := by
          rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
  have h_lint_le : ∫⁻ t, ‖pulseSum α c t‖ₑ ∂volume ≤ ENNReal.ofReal (2 * M) := by
    rw [h_lint_eq]
    calc ∑' k : ℕ, ∫⁻ t, ‖g k t‖ₑ ∂volume
        ≤ ∑' k : ℕ, ENNReal.ofReal M * (2⁻¹ : ℝ≥0∞) ^ k := tsum_le_tsum h_term
      _ = ENNReal.ofReal M * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal M * 2 := by
          rw [ENNReal.tsum_geometric]
          norm_num
      _ = ENNReal.ofReal (2 * M) := by
          rw [mul_comm, ENNReal.ofReal_mul (by norm_num)]
          norm_num
  refine ⟨⟨hmeas.aestronglyMeasurable, lt_of_le_of_lt h_lint_le ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
    hmeas.aestronglyMeasurable]
  have h_congr : ∫⁻ t, ENNReal.ofReal (pulseSum α c t) ∂volume = ∫⁻ t, ‖pulseSum α c t‖ₑ ∂volume :=
    lintegral_congr fun t ↦ (Real.eNorm_of_nonneg (hnn t)).symm
  rw [h_congr]
  calc (∫⁻ t, ‖pulseSum α c t‖ₑ ∂volume).toReal
      ≤ (ENNReal.ofReal (2 * M)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lint_le
    _ = 2 * M := ENNReal.toReal_ofReal (by positivity)

private lemma setIntegral_Ioi_pulseSum {α c : ℕ → ℝ}
    (hc_nn : ∀ k, 0 ≤ c k) {M : ℝ} (hc_le : ∀ k, c k ≤ M * (2 : ℝ)⁻¹ ^ k)
    (u : ℝ) :
    ∫ s in Set.Ioi u, pulseSum α c s =
      ∑' j : ℕ, ∫ s in Set.Ioi u, (Set.Ico (α j) (α j + 1)).indicator (fun _ ↦ c j) s := by
  let F : ℕ → ℝ → ℝ := fun j s ↦ (Set.Ico (α j) (α j + 1)).indicator (fun _ ↦ c j) s
  have hF_full_int : ∀ j : ℕ, Integrable (F j) volume := fun j ↦
    (integrableOn_const (C := c j) (hs := measure_Ico_lt_top.ne)).integrable_indicator
      measurableSet_Ico
  have hF_int : ∀ j : ℕ, Integrable (F j) (volume.restrict (Set.Ioi u)) :=
    fun j ↦ (hF_full_int j).integrableOn
  have hF_sum : Summable fun j : ℕ ↦ ∫ s in Set.Ioi u, ‖F j s‖ := by
    refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_geometric_two.mul_left M).congr fun j ↦ by rw [one_div])
    have h_norm : (fun s ↦ ‖F j s‖) = F j := by
      ext s
      by_cases hs : s ∈ Set.Ico (α j) (α j + 1)
      · simp [F, hs, Real.norm_of_nonneg (hc_nn j)]
      · simp [F, hs]
    rw [h_norm]
    calc ∫ s in Set.Ioi u, F j s
        ≤ ∫ s, F j s :=
          setIntegral_le_integral (hF_full_int j)
            (Filter.Eventually.of_forall fun s ↦ Set.indicator_nonneg (fun _ _ ↦ hc_nn j) s)
      _ = c j := by
          rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
            Real.volume_real_Ico_of_le (by linarith)]
          ring
      _ ≤ M * (2 : ℝ)⁻¹ ^ j := hc_le j
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ u in a..b, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h_eq : (fun u ↦ f i u + ∑ j ∈ s, f j u) = fun u ↦ f i u + (∑ j ∈ s, f j) u := by
      ext u
      simp
    rw [h_eq, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
    simp only [Finset.sum_apply]
    rw [ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma hasCaratheodoryDerivOn_two_of_deriv {u u' g : ℝ → ℝ}
    (hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t)
    (hu'_cont : Continuous u')
    (hg_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable g volume a b)
    (hu'_eq : ∀ a b : ℝ, 0 ≤ a → a ≤ b → u' b - u' a = ∫ s in a..b, g s) :
    ODE.HasCaratheodoryDerivOn 2 u g 0 := by
  have hdw : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin u (Set.Ici 0) t = u' t :=
    fun t ht ↦ (hu_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hcd : ContDiffOn ℝ 1 u (Set.Ici 0) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mpr
      ⟨fun t _ ↦ (hu_deriv t).differentiableAt.differentiableWithinAt,
        hu'_cont.continuousOn.congr hdw⟩
  refine ⟨by decide, by simpa using hcd, fun a b ha hab ↦ ⟨hg_int a b ha hab, ?_⟩⟩
  rw [show 2 - 1 = 1 from rfl, iteratedDerivWithin_one, hdw b (le_trans ha hab), hdw a ha]
  exact hu'_eq a b ha hab

private noncomputable def pulse₁ (t : ℝ) : ℝ :=
  pulseSum seqT (fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1)) t

private noncomputable def pulse₂ (t : ℝ) : ℝ :=
  pulseSum seqS (fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1) * ((seqT k) ^ 2)⁻¹) t

private lemma pulse₁_props :
    (∀ t, 0 ≤ pulse₁ t) ∧ Measurable pulse₁ ∧ Integrable pulse₁ volume ∧ ∫ t, pulse₁ t ≤ 1 := by
  have hc_nn : ∀ k : ℕ, (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := fun _ ↦ by positivity
  have hc_le : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ k := fun k ↦
    le_of_eq (by rw [pow_succ']; ring)
  have hint := pulseSum_integrable_and_integral_le seqT_add_one_le_succ hc_nn (by norm_num) hc_le
  exact ⟨pulseSum_nonneg seqT_add_one_le_succ hc_nn, pulseSum_measurable seqT_add_one_le_succ,
    hint.1, by simpa [pulse₁] using hint.2⟩

private lemma pulse₂_props :
    (∀ t, 0 ≤ pulse₂ t) ∧ Measurable pulse₂ ∧ Integrable pulse₂ volume ∧ ∫ t, pulse₂ t ≤ 1 := by
  have hc_nn : ∀ k : ℕ, (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) * ((seqT k) ^ 2)⁻¹ := fun _ ↦ by positivity
  have hc_le : ∀ k : ℕ,
      (2 : ℝ)⁻¹ ^ (k + 1) * ((seqT k) ^ 2)⁻¹ ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ k := by
    intro k
    have ht1 : 1 ≤ (seqT k) ^ 2 := one_le_pow₀ (by linarith [two_le_seqT k])
    have hinv : ((seqT k) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
    calc (2 : ℝ)⁻¹ ^ (k + 1) * ((seqT k) ^ 2)⁻¹
        ≤ (2 : ℝ)⁻¹ ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ k := by rw [pow_succ']; ring
  have hint := pulseSum_integrable_and_integral_le seqS_add_one_le_succ hc_nn (by norm_num) hc_le
  exact ⟨pulseSum_nonneg seqS_add_one_le_succ hc_nn, pulseSum_measurable seqS_add_one_le_succ,
    hint.1, by simpa [pulse₂] using hint.2⟩

private lemma x₂_upper_on_Icc {x₂ x₂' : ℝ → ℝ}
    (hx₂_eq : ∀ t : ℝ, x₂ t = 1 + ∫ u in (0 : ℝ)..t, x₂' u)
    (hx₂'_eq : ∀ u : ℝ, x₂' u = ∫ s in Set.Ioi u, pulse₂ s)
    (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht_le : t ≤ seqT (k + 1) + 1) :
    (x₂ t) ^ 4 ≤ 81 * (seqS k) ^ 2 := by
  let c₂ : ℕ → ℝ := fun j ↦ (2 : ℝ)⁻¹ ^ (j + 1) * ((seqT j) ^ 2)⁻¹
  have hc₂_nn : ∀ j, 0 ≤ c₂ j := fun j ↦ by dsimp only [c₂]; positivity
  have hc₂_le : ∀ j, c₂ j ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ j := fun j ↦ by
    have ht1 : 1 ≤ (seqT j) ^ 2 := one_le_pow₀ (by linarith [two_le_seqT j])
    calc c₂ j = (2 : ℝ)⁻¹ ^ (j + 1) * ((seqT j) ^ 2)⁻¹ := rfl
      _ ≤ (2 : ℝ)⁻¹ ^ (j + 1) * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ ht1) (by positivity)
      _ = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ j := by rw [pow_succ']; ring
  let term : ℕ → ℝ → ℝ := fun j s ↦ (Set.Ico (seqS j) (seqS j + 1)).indicator (fun _ ↦ c₂ j) s
  have hterm_int : ∀ j, Integrable (term j) volume := fun j ↦
    (integrableOn_const (C := c₂ j) (hs := measure_Ico_lt_top.ne)).integrable_indicator
      measurableSet_Ico
  have hterm_nn : ∀ j s, 0 ≤ term j s :=
    fun j s ↦ Set.indicator_nonneg (fun _ _ ↦ hc₂_nn j) s
  have hterm_full : ∀ j, ∫ s, term j s = c₂ j := by
    intro j
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le (by linarith)]
    ring
  have h_ioi_le_full : ∀ j u, ∫ s in Set.Ioi u, term j s ≤ c₂ j := by
    intro j u
    calc ∫ s in Set.Ioi u, term j s
        ≤ ∫ s, term j s :=
          setIntegral_le_integral (hterm_int j) (Filter.Eventually.of_forall (hterm_nn j))
      _ = c₂ j := hterm_full j
  have h_ioi_le_ind : ∀ j u, 0 ≤ u →
      ∫ s in Set.Ioi u, term j s ≤ (Set.Ico 0 (seqS j + 1)).indicator (fun _ ↦ c₂ j) u := by
    intro j u hu0
    by_cases hu : u ∈ Set.Ico 0 (seqS j + 1)
    · rw [Set.indicator_of_mem hu]
      exact h_ioi_le_full j u
    · rw [Set.indicator_of_notMem hu]
      have hu_ge : seqS j + 1 ≤ u := by
        simp only [Set.mem_Ico, not_and, not_lt] at hu
        exact hu hu0
      have h_eq0 : ∫ s in Set.Ioi u, term j s = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have hs_not : s ∉ Set.Ico (seqS j) (seqS j + 1) := by
          intro hmem
          linarith [show u < s from hs, hmem.2]
        exact Set.indicator_of_notMem hs_not _
      rw [h_eq0]
  have h_ioi_tail : ∀ m u,
      ∫ s in Set.Ioi u, term (m + (k + 1)) s ≤
        ((seqT (k + 1)) ^ 2)⁻¹ * (2 : ℝ)⁻¹ ^ (m + (k + 2)) := by
    intro m u
    have hT_le : seqT (k + 1) ≤ seqT (m + (k + 1)) := seqT_mono (by omega)
    have hsq_le : (seqT (k + 1)) ^ 2 ≤ (seqT (m + (k + 1))) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (seqT_pos _)) hT_le 2
    have hinv_le : ((seqT (m + (k + 1))) ^ 2)⁻¹ ≤ ((seqT (k + 1)) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos (seqT_pos _)) hsq_le
    calc ∫ s in Set.Ioi u, term (m + (k + 1)) s
        ≤ c₂ (m + (k + 1)) := h_ioi_le_full (m + (k + 1)) u
      _ = (2 : ℝ)⁻¹ ^ (m + (k + 2)) * ((seqT (m + (k + 1))) ^ 2)⁻¹ := rfl
      _ ≤ (2 : ℝ)⁻¹ ^ (m + (k + 2)) * ((seqT (k + 1)) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = ((seqT (k + 1)) ^ 2)⁻¹ * (2 : ℝ)⁻¹ ^ (m + (k + 2)) := by ring
  let head : ℝ → ℝ := fun u ↦
    ∑ j ∈ Finset.range (k + 1), (Set.Ico 0 (seqS j + 1)).indicator (fun _ ↦ c₂ j) u
  let tailConst : ℝ := ((seqT (k + 1)) ^ 2)⁻¹
  have hx₂'_le : ∀ u : ℝ, 0 ≤ u → x₂' u ≤ head u + tailConst := by
    intro u hu0
    rw [hx₂'_eq u]
    simp only [pulse₂]
    rw [setIntegral_Ioi_pulseSum hc₂_nn hc₂_le u]
    have hsum : Summable fun j : ℕ ↦ ∫ s in Set.Ioi u, term j s := by
      refine Summable.of_nonneg_of_le
        (fun j ↦ setIntegral_nonneg measurableSet_Ioi fun s _ ↦ hterm_nn j s)
        (fun j ↦ le_trans (h_ioi_le_full j u) (hc₂_le j))
        ((summable_geometric_two.mul_left (1 / 2)).congr fun j ↦ by rw [one_div])
    rw [← hsum.sum_add_tsum_nat_add (k + 1)]
    have h1 : ∑ j ∈ Finset.range (k + 1), ∫ s in Set.Ioi u, term j s ≤ head u :=
      Finset.sum_le_sum fun j _ ↦ h_ioi_le_ind j u hu0
    have h2 : ∑' m : ℕ, ∫ s in Set.Ioi u, term (m + (k + 1)) s ≤ tailConst := by
      have h_rhs_sum : Summable fun m : ℕ ↦ tailConst * (2 : ℝ)⁻¹ ^ (m + (k + 2)) :=
        ((summable_geometric_two.mul_left ((2 : ℝ)⁻¹ ^ (k + 2))).mul_left tailConst).congr
          fun m ↦ by rw [one_div, pow_add]; ring
      calc ∑' m : ℕ, ∫ s in Set.Ioi u, term (m + (k + 1)) s
          ≤ ∑' m : ℕ, tailConst * (2 : ℝ)⁻¹ ^ (m + (k + 2)) :=
            (hsum.comp_injective (add_left_injective (k + 1))).tsum_le_tsum
              (fun m ↦ h_ioi_tail m u) h_rhs_sum
        _ = tailConst * ((2 : ℝ)⁻¹ ^ (k + 2) * ∑' m : ℕ, (2 : ℝ)⁻¹ ^ m) := by
            have h_eq : (fun m : ℕ ↦ tailConst * (2 : ℝ)⁻¹ ^ (m + (k + 2))) =
                fun m : ℕ ↦ (tailConst * (2 : ℝ)⁻¹ ^ (k + 2)) * (2 : ℝ)⁻¹ ^ m := by
              ext m
              rw [pow_add]
              ring
            rw [h_eq, tsum_mul_left, mul_assoc]
        _ ≤ tailConst * 1 := by
            have hgeo : (2 : ℝ)⁻¹ ^ (k + 2) * ∑' m : ℕ, (2 : ℝ)⁻¹ ^ m ≤ 1 := by
              have hts : ∑' m : ℕ, (2 : ℝ)⁻¹ ^ m = 2 := by
                simpa only [one_div] using tsum_geometric_two
              rw [hts]
              have hpow : (2 : ℝ)⁻¹ ^ (k + 2) ≤ (2 : ℝ)⁻¹ ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              linarith
            exact mul_le_mul_of_nonneg_left hgeo (by dsimp only [tailConst]; positivity)
        _ = tailConst := mul_one _
    linarith
  have hx₂'_int : IntervalIntegrable x₂' volume 0 t := by
    have hp₂ := pulse₂_props.2.2.1
    have h_eq_fn : x₂' = fun u ↦ (∫ s in Set.Ioi 0, pulse₂ s) - ∫ s in (0 : ℝ)..u, pulse₂ s := by
      ext u
      rw [hx₂'_eq u, ← intervalIntegral.integral_Ioi_sub_Ioi' hp₂.integrableOn hp₂.integrableOn]
      ring
    rw [h_eq_fn]
    have hprim := intervalIntegral.continuous_primitive (fun _ _ ↦ hp₂.intervalIntegrable) 0
    exact (continuous_const.sub hprim).intervalIntegrable 0 t
  have hhead_int : ∀ j ∈ Finset.range (k + 1),
      IntervalIntegrable (fun u ↦ (Set.Ico 0 (seqS j + 1)).indicator (fun _ ↦ c₂ j) u)
        volume 0 t :=
    fun j _ ↦ ((integrableOn_const (C := c₂ j)
      (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico).intervalIntegrable
  have hhead_sum_int : IntervalIntegrable head volume 0 t := by
    convert IntervalIntegrable.sum (Finset.range (k + 1)) hhead_int using 1
    ext u
    simp [head]
  have h_int_x₂' : ∫ u in (0 : ℝ)..t, x₂' u ≤
      (∫ u in (0 : ℝ)..t, head u) + ∫ u in (0 : ℝ)..t, tailConst := by
    rw [← intervalIntegral.integral_add hhead_sum_int intervalIntegrable_const]
    exact intervalIntegral.integral_mono_on ht0 hx₂'_int
      (hhead_sum_int.add intervalIntegrable_const) fun u hu ↦ hx₂'_le u hu.1
  have h_head_bound : ∫ u in (0 : ℝ)..t, head u ≤ 2 * (seqT k) ^ 2 := by
    rw [intervalIntegral_sum (Finset.range (k + 1)) hhead_int]
    have h_j : ∀ j ∈ Finset.range (k + 1),
        ∫ u in (0 : ℝ)..t, (Set.Ico 0 (seqS j + 1)).indicator (fun _ ↦ c₂ j) u ≤
          (2 : ℝ)⁻¹ ^ j * (seqT k) ^ 2 := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h_ind_full_int :
          Integrable (fun u ↦ (Set.Ico 0 (seqS j + 1)).indicator (fun _ ↦ c₂ j) u) volume :=
        (integrableOn_const (C := c₂ j) (hs := measure_Ico_lt_top.ne)).integrable_indicator
          measurableSet_Ico
      have h_le_full :
          ∫ u in (0 : ℝ)..t, (Set.Ico 0 (seqS j + 1)).indicator (fun _ ↦ c₂ j) u ≤
            (seqS j + 1) * c₂ j := by
        rw [intervalIntegral.integral_of_le ht0]
        calc ∫ u in Set.Ioc 0 t, (Set.Ico 0 (seqS j + 1)).indicator (fun _ ↦ c₂ j) u
            ≤ ∫ u, (Set.Ico 0 (seqS j + 1)).indicator (fun _ ↦ c₂ j) u :=
              setIntegral_le_integral h_ind_full_int
                (Filter.Eventually.of_forall fun u ↦ Set.indicator_nonneg (fun _ _ ↦ hc₂_nn j) u)
          _ = (seqS j + 1) * c₂ j := by
              rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
                Real.volume_real_Ico_of_le (by linarith [seqS_pos j])]
              ring
      have hS_le : seqS j + 1 ≤ 2 * (seqT j) ^ 4 := by
        have h16 : 16 ≤ seqS j := sixteen_le_seqS j
        rw [seqS_def] at h16 ⊢
        linarith
      have hT_sq : (seqT j) ^ 2 ≤ (seqT k) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt (seqT_pos j)) (seqT_mono hjk) 2
      have hT_pos : 0 < seqT j := seqT_pos j
      calc ∫ u in (0 : ℝ)..t, (Set.Ico 0 (seqS j + 1)).indicator (fun _ ↦ c₂ j) u
          ≤ (seqS j + 1) * c₂ j := h_le_full
        _ ≤ (2 * (seqT j) ^ 4) * ((2 : ℝ)⁻¹ ^ (j + 1) * ((seqT j) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right hS_le (hc₂_nn j)
        _ = (2 : ℝ)⁻¹ ^ j * (seqT j) ^ 2 := by
            have hne : seqT j ≠ 0 := ne_of_gt hT_pos
            rw [pow_succ']
            field_simp [hne]
            ring
        _ ≤ (2 : ℝ)⁻¹ ^ j * (seqT k) ^ 2 :=
            mul_le_mul_of_nonneg_left hT_sq (by positivity)
    calc ∑ j ∈ Finset.range (k + 1),
            ∫ u in (0 : ℝ)..t, (Set.Ico 0 (seqS j + 1)).indicator (fun _ ↦ c₂ j) u
        ≤ ∑ j ∈ Finset.range (k + 1), (2 : ℝ)⁻¹ ^ j * (seqT k) ^ 2 :=
          Finset.sum_le_sum h_j
      _ = (∑ j ∈ Finset.range (k + 1), (2 : ℝ)⁻¹ ^ j) * (seqT k) ^ 2 := by
          rw [Finset.sum_mul]
      _ ≤ 2 * (seqT k) ^ 2 := by
          have h_geo : ∑ j ∈ Finset.range (k + 1), (2 : ℝ)⁻¹ ^ j ≤ 2 := by
            have hle := sum_le_hasSum (Finset.range (k + 1)) (fun _ _ ↦ by positivity)
              hasSum_geometric_two
            simpa only [one_div] using hle
          exact mul_le_mul_of_nonneg_right h_geo (sq_nonneg _)
  have h_tail_bound : ∫ u in (0 : ℝ)..t, tailConst ≤ 1 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hT1 : 2 ≤ seqT (k + 1) := two_le_seqT (k + 1)
    have ht_2T : t ≤ 2 * seqT (k + 1) := by linarith
    calc t * tailConst
        ≤ (2 * seqT (k + 1)) * ((seqT (k + 1)) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right ht_2T (by dsimp only [tailConst]; positivity)
      _ = 2 * (seqT (k + 1))⁻¹ := by
          have hne : seqT (k + 1) ≠ 0 := ne_of_gt (seqT_pos (k + 1))
          field_simp [hne]
      _ ≤ 2 * (2 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT1) (by norm_num)
      _ = 1 := by norm_num
  have hx₂_le : x₂ t ≤ 3 * (seqT k) ^ 2 := by
    have hk2 : 4 ≤ (seqT k) ^ 2 := by nlinarith [two_le_seqT k]
    linarith [hx₂_eq t]
  have hx₂_nn : 0 ≤ x₂ t := by
    rw [hx₂_eq t]
    have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..t, x₂' u :=
      intervalIntegral.integral_nonneg ht0 fun u _ ↦ by
        rw [hx₂'_eq u]
        exact setIntegral_nonneg measurableSet_Ioi fun s _ ↦ pulse₂_props.1 s
    linarith
  calc (x₂ t) ^ 4
      ≤ (3 * (seqT k) ^ 2) ^ 4 := pow_le_pow_left₀ hx₂_nn hx₂_le 4
    _ = 81 * (seqS k) ^ 2 := by rw [seqS_def]; ring

/-- **Counterexample demonstrating the necessity of solution boundedness in Theorems 3.1 and 3.2**:
even for even differential orders `(n₁, n₂) = (2, 2)`, superlinear exponents `lam₁ = 4` and
`lam₂ = 1 / 2` (`lam₁ * lam₂ = 2 > 1`), and two-sided sign-power bounds with `M = 1`, when the
boundedness hypothesis on `(x₁, x₂)` is omitted there exists a Carathéodory system with
`a₁, a₂ ≥ 0` locally integrable on `[0, ∞)` satisfying `DivergesMomentIntegral 2 a₁`,
`ConvergesMomentIntegral 2 a₂`, and `DivergesNestedMomentIntegral 2 2 a₁ a₂ 4` that admits an
unbounded proper non-oscillating solution `(x₁, x₂)` on `[0, ∞)` (`x₁(t) ≥ t + 1`, `x₂(t) ≥ 1`). -/
theorem erratum_theorem1_unbounded_counterexample :
    ∃ a₁ a₂ : ℝ → ℝ, ∃ f₁ f₂ : ℝ → ℝ → ℝ, ∃ x₁ x₂ : ℝ → ℝ,
      (∀ t ≥ (0 : ℝ), 0 ≤ a₁ t) ∧ (∀ t ≥ (0 : ℝ), 0 ≤ a₂ t) ∧
      LocallyIntegrableOn a₁ (Set.Ici 0) ∧ LocallyIntegrableOn a₂ (Set.Ici 0) ∧
      IsCaratheodoryOn f₁ 0 ∧ IsCaratheodoryOn f₂ 0 ∧
      SatisfiesSignBounds f₁ f₂ a₁ a₂ 4 (1 / 2) 1 ∧
      DivergesMomentIntegral 2 a₁ ∧
      ConvergesMomentIntegral 2 a₂ ∧
      DivergesNestedMomentIntegral 2 2 a₁ a₂ 4 ∧
      IsProperSolution 2 2 f₁ f₂ 0 x₁ x₂ ∧
      IsNonOscillatingOn 0 x₁ x₂ ∧ ¬ IsOscillatingOn 0 x₁ x₂ := by
  let x₁' : ℝ → ℝ := fun t ↦ 1 + ∫ s in (0 : ℝ)..t, pulse₁ s
  let x₁ : ℝ → ℝ := fun t ↦ 1 + ∫ s in (0 : ℝ)..t, x₁' s
  let x₂' : ℝ → ℝ := fun t ↦ ∫ s in Set.Ioi t, pulse₂ s
  let x₂ : ℝ → ℝ := fun t ↦ 1 + ∫ s in (0 : ℝ)..t, x₂' s
  let a₁ : ℝ → ℝ := fun t ↦ pulse₁ t / (x₂ t) ^ 4
  let a₂ : ℝ → ℝ := fun t ↦ pulse₂ t / (x₁ t) ^ (1 / 2 : ℝ)
  let f₁ : ℝ → ℝ → ℝ := fun t y ↦ a₁ t * |y| ^ (4 : ℝ) * Real.sign y
  let f₂ : ℝ → ℝ → ℝ := fun t y ↦ -(a₂ t * |y| ^ (1 / 2 : ℝ) * Real.sign y)
  refine ⟨a₁, a₂, f₁, f₂, x₁, x₂, ?_⟩
  rcases pulse₁_props with ⟨hp₁_nn, hp₁_meas, hp₁_int, hp₁_le⟩
  rcases pulse₂_props with ⟨hp₂_nn, hp₂_meas, hp₂_int, _⟩
  have hx₁'_cont : Continuous x₁' :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hp₁_int.intervalIntegrable) 0)
  have hx₂'_eq_prim : ∀ t : ℝ,
      x₂' t = (∫ s in Set.Ioi (0 : ℝ), pulse₂ s) - ∫ s in (0 : ℝ)..t, pulse₂ s := by
    intro t
    dsimp only [x₂']
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' hp₂_int.integrableOn hp₂_int.integrableOn]
    ring
  have hx₂'_cont : Continuous x₂' := by
    have hfn : x₂' = fun t ↦ (∫ s in Set.Ioi (0 : ℝ), pulse₂ s) - ∫ s in (0 : ℝ)..t, pulse₂ s :=
      funext hx₂'_eq_prim
    rw [hfn]
    exact continuous_const.sub
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hp₂_int.intervalIntegrable) 0)
  have hx₁'_bounds : ∀ t ≥ (0 : ℝ), 1 ≤ x₁' t ∧ x₁' t ≤ 2 := by
    intro t ht
    have h_nn : 0 ≤ ∫ s in (0 : ℝ)..t, pulse₁ s :=
      intervalIntegral.integral_nonneg ht fun s _ ↦ hp₁_nn s
    have h_le : ∫ s in (0 : ℝ)..t, pulse₁ s ≤ 1 := by
      rw [intervalIntegral.integral_of_le ht]
      calc ∫ s in Set.Ioc 0 t, pulse₁ s
          ≤ ∫ s, pulse₁ s :=
            setIntegral_le_integral hp₁_int (Filter.Eventually.of_forall hp₁_nn)
        _ ≤ 1 := hp₁_le
    exact ⟨by dsimp only [x₁']; linarith, by dsimp only [x₁']; linarith⟩
  have hx₁_bounds : ∀ t ≥ (0 : ℝ), t + 1 ≤ x₁ t ∧ x₁ t ≤ 2 * t + 1 := by
    intro t ht
    have h1 : ∫ _ in (0 : ℝ)..t, (1 : ℝ) ≤ ∫ s in (0 : ℝ)..t, x₁' s :=
      intervalIntegral.integral_mono_on ht intervalIntegrable_const
        (hx₁'_cont.intervalIntegrable 0 t) fun s hs ↦ (hx₁'_bounds s hs.1).1
    have h2 : ∫ s in (0 : ℝ)..t, x₁' s ≤ ∫ _ in (0 : ℝ)..t, (2 : ℝ) :=
      intervalIntegral.integral_mono_on ht (hx₁'_cont.intervalIntegrable 0 t)
        intervalIntegrable_const fun s hs ↦ (hx₁'_bounds s hs.1).2
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1 h2
    exact ⟨by dsimp only [x₁]; linarith, by dsimp only [x₁]; linarith⟩
  have hx₁_ge_one : ∀ t ≥ (0 : ℝ), 1 ≤ x₁ t :=
    fun t ht ↦ by linarith [(hx₁_bounds t ht).1]
  have hx₂'_nn : ∀ t : ℝ, 0 ≤ x₂' t :=
    fun t ↦ setIntegral_nonneg measurableSet_Ioi fun s _ ↦ hp₂_nn s
  have hx₂_ge_one : ∀ t ≥ (0 : ℝ), 1 ≤ x₂ t := by
    intro t ht
    have h_nn : 0 ≤ ∫ s in (0 : ℝ)..t, x₂' s :=
      intervalIntegral.integral_nonneg ht fun s _ ↦ hx₂'_nn s
    dsimp only [x₂]
    linarith
  have ha₁_nn : ∀ t : ℝ, 0 ≤ a₁ t := fun t ↦
    div_nonneg (hp₁_nn t) (Even.pow_nonneg (by decide) (x₂ t))
  have ha₂_nn : ∀ t : ℝ, 0 ≤ a₂ t := fun t ↦ by
    rcases le_or_gt 0 (x₁ t) with hx | hx
    · exact div_nonneg (hp₂_nn t) (Real.rpow_nonneg hx _)
    · have hp0 : pulse₂ t = 0 := by
        refine pulseSum_eq_zero_of_forall_notMem fun k hk ↦ ?_
        have ht0 : 0 ≤ t := le_trans (le_of_lt (seqS_pos k)) hk.1
        linarith [hx₁_ge_one t ht0]
      simp [a₂, hp0]
  have ha₁_le_p₁ : ∀ t : ℝ, a₁ t ≤ pulse₁ t := by
    intro t
    rcases le_total 0 t with ht | ht
    · have hpow : 1 ≤ (x₂ t) ^ 4 := one_le_pow₀ (hx₂_ge_one t ht)
      exact div_le_self (hp₁_nn t) hpow
    · have hp0 : pulse₁ t = 0 := by
        refine pulseSum_eq_zero_of_forall_notMem fun k hk ↦ ?_
        linarith [two_le_seqT k, hk.1]
      simp [a₁, hp0]
  have ha₂_le_p₂ : ∀ t : ℝ, a₂ t ≤ pulse₂ t := by
    intro t
    rcases le_total 0 t with ht | ht
    · have hrpow : 1 ≤ (x₁ t) ^ (1 / 2 : ℝ) := Real.one_le_rpow (hx₁_ge_one t ht) (by norm_num)
      exact div_le_self (hp₂_nn t) hrpow
    · have hp0 : pulse₂ t = 0 := by
        refine pulseSum_eq_zero_of_forall_notMem fun k hk ↦ ?_
        linarith [sixteen_le_seqS k, hk.1]
      simp [a₂, hp0]
  have hx₁_cont : Continuous x₁ :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b ↦ hx₁'_cont.intervalIntegrable a b) 0)
  have hx₂_cont : Continuous x₂ :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b ↦ hx₂'_cont.intervalIntegrable a b) 0)
  have ha₁_meas : Measurable a₁ := hp₁_meas.div (hx₂_cont.measurable.pow_const 4)
  have ha₂_meas : Measurable a₂ := hp₂_meas.div (hx₁_cont.measurable.pow_const (1 / 2 : ℝ))
  have ha₁_int : Integrable a₁ volume :=
    hp₁_int.mono' ha₁_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (ha₁_nn t)]
        exact ha₁_le_p₁ t)
  have ha₂_int : Integrable a₂ volume :=
    hp₂_int.mono' ha₂_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (ha₂_nn t)]
        exact ha₂_le_p₂ t)
  have ha₁_loc : LocallyIntegrableOn a₁ (Set.Ici 0) :=
    ha₁_int.locallyIntegrable.locallyIntegrableOn _
  have ha₂_loc : LocallyIntegrableOn a₂ (Set.Ici 0) :=
    ha₂_int.locallyIntegrable.locallyIntegrableOn _
  have hf₁_cara : IsCaratheodoryOn f₁ 0 := by
    have h0 := IsCaratheodoryOn.of_mul_rpow_sign (c := 1) (a := a₁) (lam := 4) (t₀ := 0)
      ha₁_meas ha₁_loc (by norm_num)
    convert h0 using 2
    ext t; simp [f₁]
  have hf₂_cara : IsCaratheodoryOn f₂ 0 := by
    have h0 := IsCaratheodoryOn.of_mul_rpow_sign (c := -1) (a := a₂) (lam := 1 / 2) (t₀ := 0)
      ha₂_meas ha₂_loc (by norm_num)
    convert h0 using 2
    ext t; simp [f₂]
  have hbounds : SatisfiesSignBounds f₁ f₂ a₁ a₂ 4 (1 / 2) 1 :=
    satisfiesSignBounds_of_mul_rpow_sign (fun t _ ↦ ha₁_nn t) (fun t _ ↦ ha₂_nn t)
      4 (1 / 2) (by norm_num) (by norm_num)
  have h_ta₁_low : ∀ k : ℕ, ∀ t ∈ Set.Ico (seqT (k + 1)) (seqT (k + 1) + 1),
      (8 / 81 : ℝ) * (16 : ℝ) ^ k ≤ t * a₁ t := by
    intro k t ht
    have ht0 : 0 ≤ t := le_trans (le_of_lt (seqT_pos (k + 1))) ht.1
    have hp_val : pulse₁ t = (2 : ℝ)⁻¹ ^ (k + 2) :=
      pulseSum_eq_of_mem seqT_add_one_le_succ ht
    have hx₂_pow : (x₂ t) ^ 4 ≤ 81 * (seqS k) ^ 2 :=
      x₂_upper_on_Icc (fun _ ↦ rfl) (fun _ ↦ rfl) k ht0 (le_of_lt ht.2)
    have hx₂_pos : 0 < (x₂ t) ^ 4 := pow_pos (by linarith [hx₂_ge_one t ht0]) 4
    have ha₁_low : (2 : ℝ)⁻¹ ^ (k + 2) / (81 * (seqS k) ^ 2) ≤ a₁ t := by
      dsimp only [a₁]
      rw [hp_val]
      exact div_le_div_of_nonneg_left (by positivity) hx₂_pos hx₂_pow
    have hS_ne : seqS k ≠ 0 := ne_of_gt (seqS_pos k)
    calc (8 / 81 : ℝ) * (16 : ℝ) ^ k
        = ((32 : ℝ) ^ (k + 1) * (seqS k) ^ 2) *
            ((2 : ℝ)⁻¹ ^ (k + 2) / (81 * (seqS k) ^ 2)) := by
          rw [show (32 : ℝ) ^ (k + 1) = 32 * (16 : ℝ) ^ k * (2 : ℝ) ^ k by
            rw [pow_succ', show (32 : ℝ) = 16 * 2 by norm_num, mul_pow]
            ring]
          rw [show (2 : ℝ)⁻¹ ^ (k + 2) = (2 : ℝ)⁻¹ ^ 2 * ((2 : ℝ) ^ k)⁻¹ by
            rw [pow_add, inv_pow]
            ring]
          have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
          field_simp [hS_ne, h2k]
          norm_num
      _ ≤ t * a₁ t := by
          have hT_eq : seqT (k + 1) = (32 : ℝ) ^ (k + 1) * (seqS k) ^ 2 := by
            rw [seqT_succ, seqS_def]
            ring
          exact mul_le_mul (hT_eq ▸ ht.1) ha₁_low (by positivity) ht0
  have hdiv₁ : DivergesMomentIntegral 2 a₁ := by
    rw [divergesMomentIntegral_def]
    refine not_integrableOn_Ioi_of_unit_intervals (seqT_pos 1)
      (fun k ↦ seqT_add_one_le_succ (k + 1)) (by norm_num : (0 : ℝ) < 8 / 81) fun k t ht ↦ ?_
    simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc (8 / 81 : ℝ) = (8 / 81 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (8 / 81 : ℝ) * (16 : ℝ) ^ k := mul_le_mul_of_nonneg_left h16 (by norm_num)
      _ ≤ t * a₁ t := h_ta₁_low k t ht
  have hconv₂ : ConvergesMomentIntegral 2 a₂ := by
    rw [convergesMomentIntegral_def]
    let c₂' : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k
    have hg₂_nn : ∀ s, 0 ≤ pulseSum seqS c₂' s :=
      pulseSum_nonneg seqS_add_one_le_succ fun k ↦ by dsimp only [c₂']; positivity
    have hg₂_props := pulseSum_integrable_and_integral_le (c := c₂') seqS_add_one_le_succ
      (fun k ↦ by dsimp only [c₂']; positivity) zero_le_one
      (fun k ↦ by dsimp only [c₂']; rw [one_mul])
    have hmeas_int : Measurable fun t : ℝ ↦ (t ^ (2 - 1) / ((2 - 1).factorial : ℝ)) * a₂ t :=
      ((measurable_id.pow_const _).div_const _).mul ha₂_meas
    refine hg₂_props.1.integrableOn.mono' hmeas_int.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [Real.norm_of_nonneg (mul_nonneg ht0 (ha₂_nn t))]
    by_cases hk : ∃ k, t ∈ Set.Ico (seqS k) (seqS k + 1)
    · obtain ⟨k, hk_mem⟩ := hk
      have hg₂_val : pulseSum seqS c₂' t = (2 : ℝ)⁻¹ ^ k :=
        pulseSum_eq_of_mem seqS_add_one_le_succ hk_mem
      have hp_val : pulse₂ t = (2 : ℝ)⁻¹ ^ (k + 1) * ((seqT k) ^ 2)⁻¹ :=
        pulseSum_eq_of_mem seqS_add_one_le_succ hk_mem
      have ht_le : t ≤ 2 * (seqT k) ^ 4 := by
        have h16 : 16 ≤ seqS k := sixteen_le_seqS k
        have hlt := hk_mem.2
        rw [seqS_def] at h16 hlt
        linarith
      have hx₁_ge : (seqT k) ^ 4 ≤ x₁ t := by
        have h1 := (hx₁_bounds t ht0).1
        have h2 := hk_mem.1
        rw [seqS_def] at h2
        linarith
      have hrpow_ge : (seqT k) ^ 2 ≤ (x₁ t) ^ (1 / 2 : ℝ) := by
        have h_eq : ((seqT k) ^ 4 : ℝ) ^ (1 / 2 : ℝ) = (seqT k) ^ 2 := by
          rw [show (seqT k) ^ 4 = ((seqT k) ^ 2) ^ (2 : ℕ) by ring,
            ← Real.rpow_natCast ((seqT k) ^ 2) 2,
            ← Real.rpow_mul (sq_nonneg (seqT k))]
          norm_num
        rw [← h_eq]
        exact Real.rpow_le_rpow (by positivity) hx₁_ge (by norm_num)
      have hT_pos : 0 < seqT k := seqT_pos k
      have hT_ne : seqT k ≠ 0 := ne_of_gt hT_pos
      have hp_nn' : 0 ≤ (2 : ℝ)⁻¹ ^ (k + 1) * ((seqT k) ^ 2)⁻¹ := by positivity
      calc t * a₂ t
          = t * (pulse₂ t / (x₁ t) ^ (1 / 2 : ℝ)) := rfl
        _ ≤ (2 * (seqT k) ^ 4) *
              (((2 : ℝ)⁻¹ ^ (k + 1) * ((seqT k) ^ 2)⁻¹) / (seqT k) ^ 2) := by
            refine mul_le_mul ht_le ?_ ?_ (by positivity)
            · rw [hp_val]
              exact div_le_div_of_nonneg_left hp_nn' (sq_pos_of_pos hT_pos) hrpow_ge
            · exact div_nonneg (hp₂_nn t) (Real.rpow_nonneg (by linarith [hx₁_ge_one t ht0]) _)
        _ = (2 : ℝ)⁻¹ ^ k := by
            rw [pow_succ']
            field_simp [hT_ne]
            ring
        _ = pulseSum seqS c₂' t := hg₂_val.symm
    · push Not at hk
      have hp0 : pulse₂ t = 0 := pulseSum_eq_zero_of_forall_notMem hk
      simpa [a₂, hp0] using hg₂_nn t
  have hdiv_nest : DivergesNestedMomentIntegral 2 2 a₁ a₂ 4 := by
    rw [divergesNestedMomentIntegral_def]
    let c₀ : ℝ := (8 / 81 : ℝ) * (2 : ℝ)⁻¹ ^ 16
    have hc₀_pos : 0 < c₀ := by positivity
    refine not_integrableOn_Ioi_of_unit_intervals (seqT_pos 1)
      (fun k ↦ seqT_add_one_le_succ (k + 1)) hc₀_pos fun k t ht ↦ ?_
    simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    have ht0 : 0 ≤ t := le_trans (le_of_lt (seqT_pos (k + 1))) ht.1
    have h_tail_low : (2 : ℝ)⁻¹ ^ (k + 4) ≤ ODE.tailPolyIntegral 1 a₂ t := by
      rw [ODE.tailPolyIntegral_apply]
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      have h_sub_Ioi : Set.Ico (seqS (k + 1)) (seqS (k + 1) + 1) ⊆ Set.Ioi t := by
        intro τ hτ
        have h1 : t < seqT (k + 1) + 1 := ht.2
        have h2 : seqT (k + 1) + 1 < seqS (k + 1) := seqT_add_one_lt_seqS (k + 1)
        exact lt_of_lt_of_le (lt_trans h1 h2) hτ.1
      have h_int_Ioi : IntegrableOn (fun τ ↦ (τ - t) * a₂ τ) (Set.Ioi t) := by
        have hmom : IntegrableOn (fun τ ↦ τ * a₂ τ) (Set.Ioi 0) := by
          simpa [convergesMomentIntegral_def] using hconv₂
        have hmeas : AEStronglyMeasurable (fun τ ↦ (τ - t) * a₂ τ)
            (volume.restrict (Set.Ioi t)) :=
          ((continuous_id.sub continuous_const).aestronglyMeasurable).mul
            ha₂_meas.aestronglyMeasurable
        refine (hmom.mono_set (Set.Ioi_subset_Ioi ht0)).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
        have hτt : 0 ≤ τ - t := sub_nonneg.mpr (le_of_lt hτ)
        rw [Real.norm_of_nonneg (mul_nonneg hτt (ha₂_nn τ))]
        exact mul_le_mul_of_nonneg_right (by linarith) (ha₂_nn τ)
      have h_const_eq :
          ∫ _ in Set.Ico (seqS (k + 1)) (seqS (k + 1) + 1), (2 : ℝ)⁻¹ ^ (k + 4) =
            (2 : ℝ)⁻¹ ^ (k + 4) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by linarith)]
        ring
      have h_mono1 :
          ∫ _ in Set.Ico (seqS (k + 1)) (seqS (k + 1) + 1), (2 : ℝ)⁻¹ ^ (k + 4) ≤
            ∫ τ in Set.Ico (seqS (k + 1)) (seqS (k + 1) + 1), (τ - t) * a₂ τ := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ico_lt_top.ne))
          (h_int_Ioi.mono_set h_sub_Ioi) measurableSet_Ico fun τ hτ ↦ ?_
        have hτ0 : 0 ≤ τ := le_trans (le_of_lt (seqS_pos (k + 1))) hτ.1
        have h_diff_ge : (1 / 2 : ℝ) * (seqT (k + 1)) ^ 4 ≤ τ - t := by
          have h2T : 2 * (seqT (k + 1) + 1) ≤ seqS (k + 1) :=
            two_mul_seqT_add_one_le_seqS (k + 1)
          have ht_lt : t < seqT (k + 1) + 1 := ht.2
          have hτ_ge : seqS (k + 1) ≤ τ := hτ.1
          rw [seqS_def] at h2T hτ_ge
          linarith
        have hp_val : pulse₂ τ = (2 : ℝ)⁻¹ ^ (k + 2) * ((seqT (k + 1)) ^ 2)⁻¹ :=
          pulseSum_eq_of_mem seqS_add_one_le_succ hτ
        have hx₁_le : x₁ τ ≤ 4 * (seqT (k + 1)) ^ 4 := by
          have h1 : x₁ τ ≤ 2 * τ + 1 := (hx₁_bounds τ hτ0).2
          have h2 : τ < seqS (k + 1) + 1 := hτ.2
          have h16 : 16 ≤ seqS (k + 1) := sixteen_le_seqS (k + 1)
          rw [seqS_def] at h2 h16
          linarith
        have hrpow_le : (x₁ τ) ^ (1 / 2 : ℝ) ≤ 2 * (seqT (k + 1)) ^ 2 := by
          have h_eq : (4 * (seqT (k + 1)) ^ 4 : ℝ) ^ (1 / 2 : ℝ) = 2 * (seqT (k + 1)) ^ 2 := by
            rw [show (4 : ℝ) * (seqT (k + 1)) ^ 4 = (2 * (seqT (k + 1)) ^ 2) ^ (2 : ℕ) by ring,
              ← Real.rpow_natCast (2 * (seqT (k + 1)) ^ 2) 2,
              ← Real.rpow_mul (by positivity)]
            norm_num
          rw [← h_eq]
          exact Real.rpow_le_rpow (by linarith [hx₁_ge_one τ hτ0]) hx₁_le (by norm_num)
        have hT_pos : 0 < seqT (k + 1) := seqT_pos (k + 1)
        have hT_ne : seqT (k + 1) ≠ 0 := ne_of_gt hT_pos
        have hrpow_pos : 0 < (x₁ τ) ^ (1 / 2 : ℝ) :=
          Real.rpow_pos_of_pos (by linarith [hx₁_ge_one τ hτ0]) _
        have ha₂_low :
            ((2 : ℝ)⁻¹ ^ (k + 2) * ((seqT (k + 1)) ^ 2)⁻¹) / (2 * (seqT (k + 1)) ^ 2) ≤
              a₂ τ := by
          dsimp only [a₂]
          rw [hp_val]
          exact div_le_div_of_nonneg_left (by positivity) hrpow_pos hrpow_le
        calc (2 : ℝ)⁻¹ ^ (k + 4)
            = ((1 / 2 : ℝ) * (seqT (k + 1)) ^ 4) *
                (((2 : ℝ)⁻¹ ^ (k + 2) * ((seqT (k + 1)) ^ 2)⁻¹) / (2 * (seqT (k + 1)) ^ 2)) := by
              rw [show k + 4 = (k + 2) + 2 by omega, pow_add]
              field_simp [hT_ne]
          _ ≤ (τ - t) * a₂ τ :=
              mul_le_mul h_diff_ge ha₂_low (by positivity) (le_trans (by positivity) h_diff_ge)
      have h_mono2 :
          ∫ τ in Set.Ico (seqS (k + 1)) (seqS (k + 1) + 1), (τ - t) * a₂ τ ≤
            ∫ τ in Set.Ioi t, (τ - t) * a₂ τ :=
        setIntegral_mono_set h_int_Ioi
          (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦
            mul_nonneg (sub_nonneg.mpr (le_of_lt hτ)) (ha₂_nn τ))
          (Filter.Eventually.of_forall fun _ h ↦ h_sub_Ioi h)
      linarith
    have h_rpow_low :
        (2 : ℝ)⁻¹ ^ 16 * (16 : ℝ)⁻¹ ^ k ≤ (ODE.tailPolyIntegral 1 a₂ t) ^ (4 : ℝ) := by
      have h_pow : ((2 : ℝ)⁻¹ ^ (k + 4) : ℝ) ^ (4 : ℝ) ≤ (ODE.tailPolyIntegral 1 a₂ t) ^ (4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h_tail_low (by norm_num)
      have h_eq : ((2 : ℝ)⁻¹ ^ (k + 4) : ℝ) ^ (4 : ℝ) = (2 : ℝ)⁻¹ ^ 16 * (16 : ℝ)⁻¹ ^ k := by
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, ← pow_mul,
          show (k + 4) * 4 = 16 + 4 * k by ring, pow_add, pow_mul]
        norm_num
      linarith
    have h_ta₁ := h_ta₁_low k t ht
    calc c₀
        = ((8 / 81 : ℝ) * (16 : ℝ) ^ k) * ((2 : ℝ)⁻¹ ^ 16 * (16 : ℝ)⁻¹ ^ k) := by
          dsimp only [c₀]
          have h16 : (16 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
          rw [inv_pow, inv_pow]
          field_simp [h16]
      _ ≤ (t * a₁ t) * (ODE.tailPolyIntegral 1 a₂ t) ^ (4 : ℝ) :=
          mul_le_mul h_ta₁ h_rpow_low (by positivity) (mul_nonneg ht0 (ha₁_nn t))
  have hsol : IsProperSolution 2 2 f₁ f₂ 0 x₁ x₂ := by
    have hx₁_deriv : ∀ t : ℝ, HasDerivAt x₁ (x₁' t) t := by
      intro t
      have hd := (hasDerivAt_const t (1 : ℝ)).add
        (intervalIntegral.integral_hasDerivAt_right
          (hx₁'_cont.intervalIntegrable 0 t)
          (hx₁'_cont.stronglyMeasurableAtFilter volume (𝓝 t))
          hx₁'_cont.continuousAt)
      exact hd.congr_deriv (by ring)
    have hx₂_deriv : ∀ t : ℝ, HasDerivAt x₂ (x₂' t) t := by
      intro t
      have hd := (hasDerivAt_const t (1 : ℝ)).add
        (intervalIntegral.integral_hasDerivAt_right
          (hx₂'_cont.intervalIntegrable 0 t)
          (hx₂'_cont.stronglyMeasurableAtFilter volume (𝓝 t))
          hx₂'_cont.continuousAt)
      exact hd.congr_deriv (by ring)
    have hcar_p₁ : ODE.HasCaratheodoryDerivOn 2 x₁ pulse₁ 0 :=
      hasCaratheodoryDerivOn_two_of_deriv hx₁_deriv hx₁'_cont
        (fun a b _ _ ↦ hp₁_int.intervalIntegrable)
        (fun a b _ _ ↦ by
          dsimp only [x₁']
          linarith [intervalIntegral.integral_add_adjacent_intervals
            (hp₁_int.intervalIntegrable (a := 0) (b := a))
            (hp₁_int.intervalIntegrable (a := a) (b := b))])
    have hcar_p₂ : ODE.HasCaratheodoryDerivOn 2 x₂ (fun t ↦ -pulse₂ t) 0 :=
      hasCaratheodoryDerivOn_two_of_deriv hx₂_deriv hx₂'_cont
        (fun a b _ _ ↦ hp₂_int.neg.intervalIntegrable)
        (fun a b _ hab ↦ by
          dsimp only [x₂']
          rw [intervalIntegral.integral_neg,
            ← intervalIntegral.integral_Ioi_sub_Ioi hp₂_int.integrableOn hab]
          ring)
    have hf₁_eq : ∀ s : ℝ, 0 ≤ s → f₁ s (x₂ s) = pulse₁ s := by
      intro s hs
      have hx_pos : 0 < x₂ s := lt_of_lt_of_le zero_lt_one (hx₂_ge_one s hs)
      have hx_ne : x₂ s ≠ 0 := ne_of_gt hx_pos
      dsimp only [f₁, a₁]
      rw [abs_of_pos hx_pos, Real.sign_of_pos hx_pos, show (4 : ℝ) = (4 : ℕ) by norm_num,
        Real.rpow_natCast]
      field_simp [hx_ne]
    have hf₂_eq : ∀ s : ℝ, 0 ≤ s → f₂ s (x₁ s) = -pulse₂ s := by
      intro s hs
      have hx_pos : 0 < x₁ s := lt_of_lt_of_le zero_lt_one (hx₁_ge_one s hs)
      have hrpow_ne : (x₁ s) ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx_pos _)
      dsimp only [f₂, a₂]
      rw [abs_of_pos hx_pos, Real.sign_of_pos hx_pos]
      field_simp [hrpow_ne]
    have hcar₁ : ODE.HasCaratheodoryDerivOn 2 x₁ (fun t ↦ f₁ t (x₂ t)) 0 := by
      rcases hcar_p₁ with ⟨hn, hc, hint⟩
      refine ⟨hn, hc, fun a b ha hab ↦ ?_⟩
      rcases hint a b ha hab with ⟨hi, heq⟩
      have hcongr : ∀ s ∈ Set.uIcc a b, pulse₁ s = f₁ s (x₂ s) := fun s hs ↦
        (hf₁_eq s (le_trans ha (Set.uIcc_of_le hab ▸ hs).1)).symm
      refine ⟨hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
          (Filter.Eventually.of_forall fun s hs ↦ hcongr s (Set.uIoc_subset_uIcc hs))),
        heq.trans (intervalIntegral.integral_congr hcongr)⟩
    have hcar₂ : ODE.HasCaratheodoryDerivOn 2 x₂ (fun t ↦ f₂ t (x₁ t)) 0 := by
      rcases hcar_p₂ with ⟨hn, hc, hint⟩
      refine ⟨hn, hc, fun a b ha hab ↦ ?_⟩
      rcases hint a b ha hab with ⟨hi, heq⟩
      have hcongr : ∀ s ∈ Set.uIcc a b, -pulse₂ s = f₂ s (x₁ s) := fun s hs ↦
        (hf₂_eq s (le_trans ha (Set.uIcc_of_le hab ▸ hs).1)).symm
      refine ⟨hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
          (Filter.Eventually.of_forall fun s hs ↦ hcongr s (Set.uIoc_subset_uIcc hs))),
        heq.trans (intervalIntegral.integral_congr hcongr)⟩
    refine IsProperSolution.of_nonOscillating ⟨hcar₁, hcar₂⟩ ⟨0, le_rfl, fun t ht ↦ ?_⟩
    exact ⟨ne_of_gt (lt_of_lt_of_le zero_lt_one (hx₁_ge_one t ht)),
      ne_of_gt (lt_of_lt_of_le zero_lt_one (hx₂_ge_one t ht))⟩
  have hnonosc : IsNonOscillatingOn 0 x₁ x₂ :=
    ⟨0, le_rfl, fun t ht ↦ ⟨ne_of_gt (lt_of_lt_of_le zero_lt_one (hx₁_ge_one t ht)),
      ne_of_gt (lt_of_lt_of_le zero_lt_one (hx₂_ge_one t ht))⟩⟩
  have hnot_osc : ¬ IsOscillatingOn 0 x₁ x₂ := by
    intro hosc
    obtain ⟨t, ht, hxt⟩ := hosc.1 0 le_rfl
    linarith [hx₁_ge_one t ht]
  exact ⟨fun t _ ↦ ha₁_nn t, fun t _ ↦ ha₂_nn t, ha₁_loc, ha₂_loc, hf₁_cara, hf₂_cara,
    hbounds, hdiv₁, hconv₂, hdiv_nest, hsol, hnonosc, hnot_osc⟩

end Papers.arxiv_2303_02914
