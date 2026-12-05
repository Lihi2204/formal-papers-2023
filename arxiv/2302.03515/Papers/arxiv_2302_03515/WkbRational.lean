module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. V. Sukumar, "Comment on WKB series of
   all orders", arXiv:2302.03515 (v1), https://arxiv.org/abs/2302.03515. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2302_03515.WkbRecursion

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Order.Interval.Finset.Nat

/-!
# Branch-Free Rational Representation and Reality of Odd WKB Terms

This module constructs the branch-free rational differential representation `(wkbRatG Q n,
wkbRatF Q n)` of the rescaled WKB sequences (`G_j = -T_{2j}/T_0`, `F_j = 2 T_{2j+1}`), proves
their agreement with `wkbG (wkbT T₀)` and `wkbF (wkbT T₀)` for any local square-root branch
`T₀^2 = Q`, establishes complex holomorphy on `{z ∈ U | Q z ≠ 0}`, and proves real-axis
reality of odd WKB terms (`S_{2n+1}' ∈ ℝ`) and pure imaginariness of even WKB terms in classically
allowed regions (`Q < 0`).

## Main declarations

- `wkbRatPair`, `wkbRatG`, `wkbRatF`, `wkbRatG_add_two`, `wkbRatF_add_two`: branch-free
  rational differential recursion independent of the square root `√Q`.
- `wkbG_eq_wkbRatG`, `wkbF_eq_wkbRatF`: identification with `wkbG (wkbT T₀)` and `wkbF (wkbT T₀)`
  on open sets where `T₀^2 = Q` and `T₀ ≠ 0`.
- `differentiableOn_wkbT_complex`, `wkbG_eq_wkbRatG_complex`, `wkbF_eq_wkbRatF_complex`,
  `differentiableOn_wkbRatG_complex`, `differentiableOn_wkbRatF_complex`: holomorphy over `ℂ`.
- `wkbRatG_real_of_realOn`, `wkbRatF_real_of_realOn`, `wkbRatG_eq_ofReal`, `wkbRatF_eq_ofReal`,
  `wkbT_odd_im_eq_zero_of_realOn`, `wkbT_odd_eq_ofReal_wkbRatF`,
  `wkbT_even_re_eq_zero_of_re_eq_zero`, `wkbT_even_re_eq_zero_of_neg`,
  `wkbT_even_im_eq_zero_of_pos`: real-valuedness and real-rational representation of odd WKB
  terms (`L69`--`L70`), pure imaginariness of even WKB terms for `Q < 0` (`L69`), and reality of
  even WKB terms in classically forbidden regions (`Q > 0`).

All declarations are proved under standard Lean axioms.

Source correspondence: arXiv:2302.03515v1, Section 1 (`L69`) and Section 2 (`L85`--`L91`).
Formalization notes: None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03515

section RationalForm

section Defs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Branch-free rational differential pair `(G_n^rat, F_n^rat)` associated to `Q`, built from
`Q` and its derivatives without taking square roots. -/
def wkbRatPair (Q : 𝕜 → 𝕜) : ℕ → (𝕜 → 𝕜) × (𝕜 → 𝕜)
  | 0 => (fun _ ↦ -1, fun x ↦ -deriv Q x / (2 * Q x))
  | 1 =>
    let G₁ := fun x ↦ (deriv (fun y ↦ -deriv Q y / (4 * Q y)) x +
      (-deriv Q x / (4 * Q x)) ^ 2) / (2 * Q x)
    (G₁, deriv G₁)
  | j + 2 =>
    let prev : Fin (j + 2) → (𝕜 → 𝕜) × (𝕜 → 𝕜) := fun k ↦ wkbRatPair Q k.1
    let Gprev := fun k : Fin (j + 2) ↦ (prev k).1
    let Fprev := fun k : Fin (j + 2) ↦ (prev k).2
    let Ftop := Fprev ⟨j + 1, Nat.lt_succ_self (j + 1)⟩
    let Gnext := fun x ↦
      (deriv Ftop x - Ftop x * (deriv Q x / (2 * Q x))) / (4 * Q x) +
        (1 / 2 : 𝕜) * ∑ k : Fin (j + 1),
          Gprev ⟨k.1 + 1, by omega⟩ x * Gprev ⟨j + 1 - k.1, by omega⟩ x +
        (∑ k : Fin j, Fprev ⟨k.1 + 1, by omega⟩ x * Fprev ⟨j - k.1, by omega⟩ x) / (8 * Q x)
    let Fnext := fun x ↦
      deriv Gnext x + ∑ k : Fin (j + 1),
        Gprev ⟨k.1 + 1, by omega⟩ x * Fprev ⟨j + 1 - k.1, by omega⟩ x
    (Gnext, Fnext)

/-- Branch-free rational representation of the rescaled even WKB term `G_n = -T_{2n} / T_0`. -/
def wkbRatG (Q : 𝕜 → 𝕜) (n : ℕ) : 𝕜 → 𝕜 :=
  (wkbRatPair Q n).1

/-- Branch-free rational representation of the rescaled odd WKB term `F_n = 2 T_{2n+1}`. -/
def wkbRatF (Q : 𝕜 → 𝕜) (n : ℕ) : 𝕜 → 𝕜 :=
  (wkbRatPair Q n).2

/-- Function-level unfolding of `wkbRatG`. -/
theorem wkbRatG_def (Q : 𝕜 → 𝕜) (n : ℕ) : wkbRatG Q n = (wkbRatPair Q n).1 := (rfl)

/-- Function-level unfolding of `wkbRatF`. -/
theorem wkbRatF_def (Q : 𝕜 → 𝕜) (n : ℕ) : wkbRatF Q n = (wkbRatPair Q n).2 := (rfl)

@[simp]
theorem wkbRatG_zero (Q : 𝕜 → 𝕜) (x : 𝕜) : wkbRatG Q 0 x = -1 := by
  rw [wkbRatG_def, wkbRatPair]

@[simp]
theorem wkbRatF_zero (Q : 𝕜 → 𝕜) (x : 𝕜) :
    wkbRatF Q 0 x = -deriv Q x / (2 * Q x) := by
  rw [wkbRatF_def, wkbRatPair]

@[simp]
theorem wkbRatG_one (Q : 𝕜 → 𝕜) (x : 𝕜) :
    wkbRatG Q 1 x =
      (deriv (fun y ↦ -deriv Q y / (4 * Q y)) x + (-deriv Q x / (4 * Q x)) ^ 2) /
        (2 * Q x) := by
  rw [wkbRatG_def, wkbRatPair]

@[simp]
theorem wkbRatF_one (Q : 𝕜 → 𝕜) (x : 𝕜) :
    wkbRatF Q 1 x = deriv (wkbRatG Q 1) x := by
  simp only [wkbRatF_def, wkbRatG_def, wkbRatPair]

private lemma fin_sum_eq_Icc_sum {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    (∑ k : Fin m, f (k.1 + 1)) = ∑ k ∈ Finset.Icc 1 m, f k := by
  refine Finset.sum_bij (fun k _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
  · intro k _; simp only [Finset.mem_Icc]; omega
  · intro k₁ _ k₂ _ h; ext; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only; omega
  · intro k _; rfl

theorem wkbRatG_add_two (Q : 𝕜 → 𝕜) (j : ℕ) (x : 𝕜) :
    wkbRatG Q (j + 2) x =
      (deriv (wkbRatF Q (j + 1)) x - wkbRatF Q (j + 1) x * (deriv Q x / (2 * Q x))) /
          (4 * Q x) +
        (1 / 2 : 𝕜) * ∑ m ∈ Finset.Icc 1 (j + 1),
          wkbRatG Q m x * wkbRatG Q (j + 2 - m) x +
        (∑ m ∈ Finset.Icc 1 j, wkbRatF Q m x * wkbRatF Q (j + 1 - m) x) / (8 * Q x) := by
  have hG :
      (∑ k : Fin (j + 1),
          (wkbRatPair Q (k.1 + 1)).1 x * (wkbRatPair Q (j + 1 - k.1)).1 x) =
        ∑ m ∈ Finset.Icc 1 (j + 1), wkbRatG Q m x * wkbRatG Q (j + 2 - m) x := by
    simp only [wkbRatG_def]
    rw [← fin_sum_eq_Icc_sum (j + 1)
      fun m ↦ (wkbRatPair Q m).1 x * (wkbRatPair Q (j + 2 - m)).1 x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : j + 2 - (k.1 + 1) = j + 1 - k.1 := by omega
    rw [hk]
  have hF :
      (∑ k : Fin j,
          (wkbRatPair Q (k.1 + 1)).2 x * (wkbRatPair Q (j - k.1)).2 x) =
        ∑ m ∈ Finset.Icc 1 j, wkbRatF Q m x * wkbRatF Q (j + 1 - m) x := by
    simp only [wkbRatF_def]
    rw [← fin_sum_eq_Icc_sum j
      fun m ↦ (wkbRatPair Q m).2 x * (wkbRatPair Q (j + 1 - m)).2 x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : j + 1 - (k.1 + 1) = j - k.1 := by omega
    rw [hk]
  simp only [wkbRatG, wkbRatF, wkbRatPair] at hG hF ⊢
  rw [hG, hF]

theorem wkbRatF_add_two (Q : 𝕜 → 𝕜) (j : ℕ) (x : 𝕜) :
    wkbRatF Q (j + 2) x =
      deriv (wkbRatG Q (j + 2)) x +
        ∑ m ∈ Finset.Icc 1 (j + 1), wkbRatG Q m x * wkbRatF Q (j + 2 - m) x := by
  have hS :
      (∑ k : Fin (j + 1),
          (wkbRatPair Q (k.1 + 1)).1 x * (wkbRatPair Q (j + 1 - k.1)).2 x) =
        ∑ m ∈ Finset.Icc 1 (j + 1), wkbRatG Q m x * wkbRatF Q (j + 2 - m) x := by
    simp only [wkbRatG_def, wkbRatF_def]
    rw [← fin_sum_eq_Icc_sum (j + 1)
      fun m ↦ (wkbRatPair Q m).1 x * (wkbRatPair Q (j + 2 - m)).2 x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : j + 2 - (k.1 + 1) = j + 1 - k.1 := by omega
    rw [hk]
  simp only [wkbRatF, wkbRatG, wkbRatPair] at hS ⊢
  rw [hS]

private lemma deriv_sq_eq_of_sq_eq (T₀ Q : 𝕜 → 𝕜) (U : Set 𝕜)
    (hU : IsOpen U) (hT₀ : ∀ y ∈ U, (T₀ y) ^ 2 = Q y)
    (hT₀_diff : DifferentiableOn 𝕜 T₀ U) {x : 𝕜} (hx : x ∈ U) :
    deriv Q x = 2 * T₀ x * deriv T₀ x := by
  have hQ_eq : Q =ᶠ[nhds x] fun y ↦ (T₀ y) ^ 2 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hT₀ y hy).symm
  rw [hQ_eq.deriv_eq]
  have hdx := (hT₀_diff x hx).differentiableAt (hU.mem_nhds hx)
  exact ((hdx.hasDerivAt.pow 2)).deriv.trans (by ring)

end Defs

section Agreement

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
private lemma wkbT_zero_fun (T₀ : 𝕜 → 𝕜) : wkbT T₀ 0 = T₀ := by
  funext x
  exact wkbT_zero T₀ x

private lemma sum_Icc_two_even_odd {α : Type*} [AddCommMonoid α]
    (a : ℕ → α) (j : ℕ) :
    ∑ m ∈ Finset.Icc 2 (2 * j + 2), a m =
      (∑ r ∈ Finset.Icc 1 (j + 1), a (2 * r)) +
        ∑ r ∈ Finset.Icc 1 j, a (2 * r + 1) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 2 (2 * j + 2)) (p := Even)]
  congr 1
  · refine Finset.sum_bij' (fun m _ ↦ m / 2) (fun r _ ↦ 2 * r) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      exact ⟨⟨by omega, by omega⟩, even_two_mul r⟩
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm.2 with ⟨k, rfl⟩
      omega
    · intro r _; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm.2 with ⟨k, rfl⟩
      rw [show 2 * ((k + k) / 2) = k + k by omega]
  · refine Finset.sum_bij' (fun m _ ↦ (m - 1) / 2) (fun r _ ↦ 2 * r + 1) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      rw [Nat.not_even_iff_odd] at hm
      rcases hm.2 with ⟨k, rfl⟩
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.even_add_one]
      simp [even_two_mul r]
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Nat.not_even_iff_odd] at hm
      rcases hm.2 with ⟨k, rfl⟩
      omega
    · intro r _; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Nat.not_even_iff_odd] at hm
      rcases hm.2 with ⟨k, rfl⟩
      rw [show 2 * ((2 * k + 1 - 1) / 2) + 1 = 2 * k + 1 by omega]

private lemma wkbGF_eq_wkbRatGF (T₀ Q : 𝕜 → 𝕜) (U : Set 𝕜)
    (hU : IsOpen U) (hT₀ : ∀ y ∈ U, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0)
    (hT₀_diff : DifferentiableOn 𝕜 T₀ U) :
    ∀ n : ℕ,
      ((∀ k < 2 * n, DifferentiableOn 𝕜 (wkbT T₀ k) U) →
        ∀ j ≤ n, ∀ x ∈ U, wkbG (wkbT T₀) j x = wkbRatG Q j x) ∧
      ((∀ k ≤ 2 * n, DifferentiableOn 𝕜 (wkbT T₀ k) U) →
        ∀ j ≤ n, ∀ x ∈ U, wkbF (wkbT T₀) j x = wkbRatF Q j x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hG_step :
        (∀ k < 2 * n, DifferentiableOn 𝕜 (wkbT T₀ k) U) →
          ∀ x ∈ U, wkbG (wkbT T₀) n x = wkbRatG Q n x := by
      intro hdiff x hx
      have hsq : (T₀ x) ^ 2 = Q x := (hT₀ x hx).1
      have hne : T₀ x ≠ 0 := (hT₀ x hx).2
      have hQne : Q x ≠ 0 := by
        intro hq
        rw [← hsq] at hq
        exact hne (sq_eq_zero_iff.mp hq)
      rcases n with _ | _ | j
      · simp [wkbG_apply, wkbRatG_zero, hne]
      · have hF0 : ∀ y ∈ U, wkbF (wkbT T₀) 0 y = wkbRatF Q 0 y :=
          (ih 0 (by omega)).2 (fun k hk ↦ hdiff k (by omega)) 0 le_rfl
        have hT1_eq : ∀ y ∈ U, wkbT T₀ 1 y = -deriv Q y / (4 * Q y) := by
          intro y hy
          have h := hF0 y hy
          rw [wkbF_apply, wkbRatF_zero] at h
          linear_combination (1 / 2 : 𝕜) * h
        have hderivT1 :
            deriv (wkbT T₀ 1) x = deriv (fun y ↦ -deriv Q y / (4 * Q y)) x := by
          refine Filter.EventuallyEq.deriv_eq ?_
          filter_upwards [hU.mem_nhds hx] with y hy
          exact hT1_eq y hy
        rw [wkbG_apply, Nat.mul_one, wkbT_two, wkbT_zero, wkbRatG_one, hderivT1,
          hT1_eq x hx, ← hsq]
        field_simp
      · have h3 : 3 ≤ 2 * (j + 2) := by omega
        have hT₀_at : DifferentiableAt 𝕜 T₀ x :=
          (hT₀_diff x hx).differentiableAt (hU.mem_nhds hx)
        have hT_top_at : DifferentiableAt 𝕜 (wkbT T₀ (2 * (j + 2) - 1)) x :=
          ((hdiff (2 * (j + 2) - 1) (by omega)) x hx).differentiableAt (hU.mem_nhds hx)
        have hB3 := wkbT_eq_deriv_div_sub T₀ h3 x hne hT₀_at hT_top_at
        have htop_eq :
            ∀ y ∈ U, wkbT T₀ (2 * (j + 2) - 1) y / T₀ y =
              wkbRatF Q (j + 1) y / (2 * T₀ y) := by
          intro y hy
          have hFy := (ih (j + 1) (by omega)).2 (fun k hk ↦ hdiff k (by omega)) (j + 1) le_rfl y hy
          rw [wkbF_apply] at hFy
          rw [show 2 * (j + 2) - 1 = 2 * (j + 1) + 1 by omega, ← hFy]
          ring
        have hF_diff_x : DifferentiableAt 𝕜 (wkbRatF Q (j + 1)) x := by
          have heq : wkbRatF Q (j + 1) =ᶠ[nhds x] fun y ↦ 2 * wkbT T₀ (2 * (j + 1) + 1) y := by
            filter_upwards [hU.mem_nhds hx] with y hy
            rw [← wkbF_apply]
            exact ((ih (j + 1) (by omega)).2
              (fun k hk ↦ hdiff k (by omega)) (j + 1) le_rfl y hy).symm
          have h2T : DifferentiableAt 𝕜 (fun y ↦ 2 * wkbT T₀ (2 * (j + 1) + 1) y) x :=
            (((hdiff (2 * (j + 1) + 1) (by omega)) x hx).differentiableAt
              (hU.mem_nhds hx)).const_mul 2
          exact h2T.congr_of_eventuallyEq heq
        have hderiv_top :
            deriv (fun y ↦ wkbT T₀ (2 * (j + 2) - 1) y / T₀ y) x =
              (deriv (wkbRatF Q (j + 1)) x -
                wkbRatF Q (j + 1) x * (deriv Q x / (2 * Q x))) / (2 * T₀ x) := by
          have hev :
              (fun y ↦ wkbT T₀ (2 * (j + 2) - 1) y / T₀ y) =ᶠ[nhds x]
                fun y ↦ wkbRatF Q (j + 1) y / (2 * T₀ y) := by
            filter_upwards [hU.mem_nhds hx] with y hy
            exact htop_eq y hy
          rw [hev.deriv_eq, deriv_fun_div hF_diff_x (hT₀_at.const_mul 2)
            (mul_ne_zero two_ne_zero hne), deriv_const_mul _ hT₀_at]
          have hdQ := deriv_sq_eq_of_sq_eq T₀ Q U hU (fun y hy ↦ (hT₀ y hy).1) hT₀_diff hx
          rw [hdQ, ← hsq]
          field_simp
        have hsum_split :
            ∑ m ∈ Finset.Icc 2 (2 * (j + 2) - 2),
                wkbT T₀ m x * wkbT T₀ (2 * (j + 2) - m) x =
              T₀ x ^ 2 * (∑ r ∈ Finset.Icc 1 (j + 1),
                  wkbRatG Q r x * wkbRatG Q (j + 2 - r) x) +
                (∑ r ∈ Finset.Icc 1 j, wkbRatF Q r x * wkbRatF Q (j + 1 - r) x) / 4 := by
          have heq_upper : 2 * (j + 2) - 2 = 2 * j + 2 := by omega
          rw [heq_upper, sum_Icc_two_even_odd
            (fun m ↦ wkbT T₀ m x * wkbT T₀ (2 * (j + 2) - m) x) j]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [Finset.mem_Icc] at hr
            have hr1 := (ih r (by omega)).1 (fun k hk ↦ hdiff k (by omega)) r le_rfl x hx
            have hr2 := (ih (j + 2 - r) (by omega)).1
              (fun k hk ↦ hdiff k (by omega)) (j + 2 - r) le_rfl x hx
            rw [wkbG_apply, wkbT_zero] at hr1 hr2
            rw [← hr1, ← hr2, show 2 * (j + 2 - r) = 2 * (j + 2) - 2 * r by omega]
            field_simp
          · rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [Finset.mem_Icc] at hr
            have hr1 := (ih r (by omega)).2 (fun k hk ↦ hdiff k (by omega)) r le_rfl x hx
            have hr2 := (ih (j + 1 - r) (by omega)).2
              (fun k hk ↦ hdiff k (by omega)) (j + 1 - r) le_rfl x hx
            rw [wkbF_apply] at hr1 hr2
            rw [← hr1, ← hr2, show 2 * (j + 1 - r) + 1 = 2 * (j + 2) - (2 * r + 1) by omega]
            ring
        rw [wkbG_apply, hB3, hderiv_top, hsum_split, wkbT_zero, wkbRatG_add_two, ← hsq]
        field_simp
        ring
    refine ⟨?_, ?_⟩
    · intro hdiff j hj x hx
      by_cases hjn : j = n
      · subst hjn; exact hG_step hdiff x hx
      · exact (ih j (by omega)).1 (fun k hk ↦ hdiff k (by omega)) j le_rfl x hx
    · intro hdiff j hj x hx
      by_cases hjn : j = n
      · subst hjn
        have hsq : (T₀ x) ^ 2 = Q x := (hT₀ x hx).1
        have hne : T₀ x ≠ 0 := (hT₀ x hx).2
        have hQne : Q x ≠ 0 := by
          intro hq
          rw [← hsq] at hq
          exact hne (sq_eq_zero_iff.mp hq)
        have hT₀_at : DifferentiableAt 𝕜 T₀ x :=
          (hT₀_diff x hx).differentiableAt (hU.mem_nhds hx)
        cases j with
        | zero =>
          rw [wkbF_apply, Nat.mul_zero, Nat.zero_add, wkbT_one, wkbRatF_zero]
          have hdQ := deriv_sq_eq_of_sq_eq T₀ Q U hU (fun y hy ↦ (hT₀ y hy).1) hT₀_diff hx
          rw [hdQ, ← hsq]
          field_simp
        | succ m =>
          cases m with
          | zero =>
            have hT2_at : DifferentiableAt 𝕜 (wkbT T₀ 2) x :=
              ((hdiff 2 (by omega)) x hx).differentiableAt (hU.mem_nhds hx)
            have hrec1 := wkbF_rec T₀ le_rfl x hne hT₀_at hT2_at
            have hG1 : ∀ y ∈ U, wkbG (wkbT T₀) 1 y = wkbRatG Q 1 y :=
              fun y hy ↦ hG_step (fun k hk ↦ hdiff k (by omega)) y hy
            have hderivG1 : deriv (wkbG (wkbT T₀) 1) x = deriv (wkbRatG Q 1) x := by
              refine Filter.EventuallyEq.deriv_eq ?_
              filter_upwards [hU.mem_nhds hx] with y hy
              exact hG1 y hy
            simpa [wkbRatF_one, hderivG1] using hrec1
          | succ r =>
            have hTtop_at : DifferentiableAt 𝕜 (wkbT T₀ (2 * (r + 2))) x :=
              ((hdiff (2 * (r + 2)) (by omega)) x hx).differentiableAt (hU.mem_nhds hx)
            have hrecr := wkbF_rec T₀ (by omega : 1 ≤ r + 2) x hne hT₀_at hTtop_at
            have hGr : ∀ y ∈ U, wkbG (wkbT T₀) (r + 2) y = wkbRatG Q (r + 2) y :=
              fun y hy ↦ hG_step (fun k hk ↦ hdiff k (by omega)) y hy
            have hderivGr :
                deriv (wkbG (wkbT T₀) (r + 2)) x = deriv (wkbRatG Q (r + 2)) x := by
              refine Filter.EventuallyEq.deriv_eq ?_
              filter_upwards [hU.mem_nhds hx] with y hy
              exact hGr y hy
            rw [hrecr, hderivGr, wkbRatF_add_two]
            congr 1
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [Finset.mem_Icc] at hm
            have hm1 := (ih m (by omega)).1 (fun k hk ↦ hdiff k (by omega)) m le_rfl x hx
            have hm2 := (ih (r + 2 - m) (by omega)).2
              (fun k hk ↦ hdiff k (by omega)) (r + 2 - m) le_rfl x hx
            rw [hm1, hm2]
      · exact (ih j (by omega)).2 (fun k hk ↦ hdiff k (by omega)) j le_rfl x hx

/-- On an open domain `U` where `T₀^2 = Q` and `T₀ ≠ 0`, `wkbG (wkbT T₀) j x = wkbRatG Q j x`
for all `j ≤ n` and `x ∈ U`, provided `T₀` and `wkbT T₀ k` (`k < 2 * n`) are differentiable on
`U`. -/
theorem wkbG_eq_wkbRatG (T₀ Q : 𝕜 → 𝕜) (U : Set 𝕜) (n : ℕ)
    (hU : IsOpen U) (hT₀ : ∀ y ∈ U, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0)
    (hT₀_diff : DifferentiableOn 𝕜 T₀ U)
    (hdiff : ∀ k < 2 * n, DifferentiableOn 𝕜 (wkbT T₀ k) U) :
    ∀ j ≤ n, ∀ x ∈ U, wkbG (wkbT T₀) j x = wkbRatG Q j x :=
  (wkbGF_eq_wkbRatGF T₀ Q U hU hT₀ hT₀_diff n).1 hdiff

/-- On an open domain `U` where `T₀^2 = Q` and `T₀ ≠ 0`, `wkbF (wkbT T₀) j x = wkbRatF Q j x`
for all `j ≤ n` and `x ∈ U`, provided `wkbT T₀ k` (`k ≤ 2 * n`) are differentiable on `U`. -/
theorem wkbF_eq_wkbRatF (T₀ Q : 𝕜 → 𝕜) (U : Set 𝕜) (n : ℕ)
    (hU : IsOpen U) (hT₀ : ∀ y ∈ U, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0)
    (hdiff : ∀ k ≤ 2 * n, DifferentiableOn 𝕜 (wkbT T₀ k) U) :
    ∀ j ≤ n, ∀ x ∈ U, wkbF (wkbT T₀) j x = wkbRatF Q j x :=
  (wkbGF_eq_wkbRatGF T₀ Q U hU hT₀ ((wkbT_zero_fun T₀) ▸ hdiff 0 (Nat.zero_le _)) n).2 hdiff

end Agreement

end RationalForm

section ComplexReality

/-- Over `ℂ`, every WKB term `wkbT T₀ k` is holomorphic on an open set `U` where `T₀` is
holomorphic and nonvanishing. -/
theorem differentiableOn_wkbT_complex (T₀ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hT₀_diff : DifferentiableOn ℂ T₀ U) (hT₀_ne : ∀ y ∈ U, T₀ y ≠ 0) :
    ∀ k : ℕ, DifferentiableOn ℂ (wkbT T₀ k) U := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have h0 : wkbT T₀ 0 = T₀ := by funext y; exact wkbT_zero T₀ y
      simpa [h0] using hT₀_diff
    | succ m =>
      have hm := ih m (Nat.lt_succ_self m)
      have hdm : DifferentiableOn ℂ (deriv (wkbT T₀ m)) U := hm.deriv hU
      have hsum : DifferentiableOn ℂ
          (fun y ↦ ∑ j ∈ Finset.Icc 1 m, wkbT T₀ j y * wkbT T₀ (m + 1 - j) y) U := by
        refine DifferentiableOn.fun_sum fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
        exact (ih j (Nat.lt_succ_of_le hjm)).mul (ih (m + 1 - j) (by omega))
      have hnum : DifferentiableOn ℂ
          (fun y ↦ -(deriv (wkbT T₀ m) y +
            ∑ j ∈ Finset.Icc 1 m, wkbT T₀ j y * wkbT T₀ (m + 1 - j) y)) U :=
        (hdm.add hsum).neg
      have hden : DifferentiableOn ℂ (fun y ↦ 2 * T₀ y) U := hT₀_diff.const_mul 2
      have hden_ne : ∀ y ∈ U, 2 * T₀ y ≠ 0 := fun y hy ↦ mul_ne_zero two_ne_zero (hT₀_ne y hy)
      have hdiv := hnum.div hden hden_ne
      refine hdiv.congr fun y _ ↦ ?_
      exact wkbT_succ T₀ m y

/-- Over `ℂ`, `wkbG (wkbT T₀) j x = wkbRatG Q j x` holds on any open set `U` where `T₀` is
holomorphic, `T₀^2 = Q`, and `T₀ ≠ 0`. -/
theorem wkbG_eq_wkbRatG_complex (T₀ Q : ℂ → ℂ) (U : Set ℂ) (n : ℕ)
    (hU : IsOpen U) (hT₀ : ∀ y ∈ U, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0)
    (hT₀_diff : DifferentiableOn ℂ T₀ U) :
    ∀ j ≤ n, ∀ x ∈ U, wkbG (wkbT T₀) j x = wkbRatG Q j x :=
  wkbG_eq_wkbRatG T₀ Q U n hU hT₀ hT₀_diff
    fun k _ ↦ differentiableOn_wkbT_complex T₀ U hU hT₀_diff (fun y hy ↦ (hT₀ y hy).2) k

/-- Over `ℂ`, `wkbF (wkbT T₀) j x = wkbRatF Q j x` holds on any open set `U` where `T₀` is
holomorphic, `T₀^2 = Q`, and `T₀ ≠ 0`. -/
theorem wkbF_eq_wkbRatF_complex (T₀ Q : ℂ → ℂ) (U : Set ℂ) (n : ℕ)
    (hU : IsOpen U) (hT₀ : ∀ y ∈ U, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0)
    (hT₀_diff : DifferentiableOn ℂ T₀ U) :
    ∀ j ≤ n, ∀ x ∈ U, wkbF (wkbT T₀) j x = wkbRatF Q j x :=
  wkbF_eq_wkbRatF T₀ Q U n hU hT₀
    fun k _ ↦ differentiableOn_wkbT_complex T₀ U hU hT₀_diff (fun y hy ↦ (hT₀ y hy).2) k

private lemma deriv_im_eq_zero_of_realOn {f : ℂ → ℂ} {U : Set ℂ} {a b : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hsub : ∀ x ∈ Set.Ioo a b, (x : ℂ) ∈ U)
    (hreal : ∀ x ∈ Set.Ioo a b, (f (x : ℂ)).im = 0)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    (deriv f (x : ℂ)).im = 0 := by
  have hdx : HasDerivAt f (deriv f (x : ℂ)) (x : ℂ) :=
    ((hf (x : ℂ) (hsub x hx)).differentiableAt (hU.mem_nhds (hsub x hx))).hasDerivAt
  have him_deriv : HasDerivAt (fun y : ℝ ↦ (f (y : ℂ)).im) ((deriv f (x : ℂ)).im) x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hdx.comp_ofReal
  have hzero : (fun y : ℝ ↦ (f (y : ℂ)).im) =ᶠ[nhds x] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact hreal y hy
  exact him_deriv.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hzero)

private lemma im_div_eq_zero_of_im_eq_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) :
    (z / w).im = 0 := by
  simp [Complex.div_im, hz, hw]

private lemma im_mul_eq_zero_of_im_eq_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) :
    (z * w).im = 0 := by
  simp [Complex.mul_im, hz, hw]

private lemma wkbRat_diff_and_real (Q : ℂ → ℂ) (U : Set ℂ) (a b : ℝ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_ne : ∀ y ∈ U, Q y ≠ 0)
    (hsub : ∀ x ∈ Set.Ioo a b, (x : ℂ) ∈ U)
    (hreal : ∀ x ∈ Set.Ioo a b, (Q (x : ℂ)).im = 0) :
    ∀ n : ℕ,
      DifferentiableOn ℂ (wkbRatG Q n) U ∧
      DifferentiableOn ℂ (wkbRatF Q n) U ∧
      (∀ x ∈ Set.Ioo a b, (wkbRatG Q n (x : ℂ)).im = 0) ∧
      (∀ x ∈ Set.Ioo a b, (wkbRatF Q n (x : ℂ)).im = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hdQ : DifferentiableOn ℂ (deriv Q) U := hQ_diff.deriv hU
    have hdQ_im : ∀ x ∈ Set.Ioo a b, (deriv Q (x : ℂ)).im = 0 :=
      fun x hx ↦ deriv_im_eq_zero_of_realOn hU hQ_diff hsub hreal hx
    rcases n with _ | _ | j
    · have hG0 : DifferentiableOn ℂ (wkbRatG Q 0) U :=
        (differentiableOn_const (-1 : ℂ)).congr fun y _ ↦ wkbRatG_zero Q y
      have hF0 : DifferentiableOn ℂ (wkbRatF Q 0) U := by
        have hd := hdQ.neg.div (hQ_diff.const_mul 2)
          fun y hy ↦ mul_ne_zero two_ne_zero (hQ_ne y hy)
        exact hd.congr fun y _ ↦ wkbRatF_zero Q y
      refine ⟨hG0, hF0, fun x _ ↦ by simp [wkbRatG_zero], fun x hx ↦ ?_⟩
      rw [wkbRatF_zero]
      exact im_div_eq_zero_of_im_eq_zero (by simp [hdQ_im x hx]) (by simp [hreal x hx])
    · have haux_diff : DifferentiableOn ℂ (fun y ↦ -deriv Q y / (4 * Q y)) U :=
        hdQ.neg.div (hQ_diff.const_mul 4) fun y hy ↦ mul_ne_zero (by norm_num) (hQ_ne y hy)
      have hG1 : DifferentiableOn ℂ (wkbRatG Q 1) U := by
        have hd := ((haux_diff.deriv hU).add (haux_diff.pow 2)).div (hQ_diff.const_mul 2)
          fun y hy ↦ mul_ne_zero two_ne_zero (hQ_ne y hy)
        exact hd.congr fun y _ ↦ wkbRatG_one Q y
      have hF1 : DifferentiableOn ℂ (wkbRatF Q 1) U :=
        (hG1.deriv hU).congr fun y _ ↦ wkbRatF_one Q y
      have hG1_im : ∀ x ∈ Set.Ioo a b, (wkbRatG Q 1 (x : ℂ)).im = 0 := by
        intro x hx
        have haux_im : ∀ y ∈ Set.Ioo a b, ((-deriv Q (y : ℂ) / (4 * Q (y : ℂ))).im = 0) :=
          fun y hy ↦ im_div_eq_zero_of_im_eq_zero (by simp [hdQ_im y hy]) (by simp [hreal y hy])
        have hd_aux_im := deriv_im_eq_zero_of_realOn hU haux_diff hsub haux_im hx
        rw [wkbRatG_one]
        refine im_div_eq_zero_of_im_eq_zero ?_ (by simp [hreal x hx])
        have hsq_im : (((-deriv Q (x : ℂ) / (4 * Q (x : ℂ))) ^ 2).im = 0) := by
          rw [sq]
          exact im_mul_eq_zero_of_im_eq_zero (haux_im x hx) (haux_im x hx)
        simp [Complex.add_im, hd_aux_im, hsq_im]
      refine ⟨hG1, hF1, hG1_im, fun x hx ↦ ?_⟩
      have hF1_eq : wkbRatF Q 1 =ᶠ[nhds (x : ℂ)] deriv (wkbRatG Q 1) := by
        filter_upwards with y; exact wkbRatF_one Q y
      rw [wkbRatF_one]
      exact deriv_im_eq_zero_of_realOn hU hG1 hsub hG1_im hx
    · have hFj1_diff := (ih (j + 1) (by omega)).2.1
      have hFj1_im := (ih (j + 1) (by omega)).2.2.2
      have hterm1 : DifferentiableOn ℂ
          (fun y ↦ (deriv (wkbRatF Q (j + 1)) y -
            wkbRatF Q (j + 1) y * (deriv Q y / (2 * Q y))) / (4 * Q y)) U := by
        have hq := hdQ.div (hQ_diff.const_mul 2) fun y hy ↦ mul_ne_zero two_ne_zero (hQ_ne y hy)
        exact ((hFj1_diff.deriv hU).sub (hFj1_diff.mul hq)).div (hQ_diff.const_mul 4)
          fun y hy ↦ mul_ne_zero (by norm_num) (hQ_ne y hy)
      have hterm2 : DifferentiableOn ℂ
          (fun y ↦ (1 / 2 : ℂ) * ∑ m ∈ Finset.Icc 1 (j + 1),
            wkbRatG Q m y * wkbRatG Q (j + 2 - m) y) U := by
        refine (DifferentiableOn.fun_sum fun m hm ↦ ?_).const_mul _
        rw [Finset.mem_Icc] at hm
        exact (ih m (by omega)).1.mul (ih (j + 2 - m) (by omega)).1
      have hterm3 : DifferentiableOn ℂ
          (fun y ↦ (∑ m ∈ Finset.Icc 1 j, wkbRatF Q m y * wkbRatF Q (j + 1 - m) y) /
            (8 * Q y)) U := by
        have hs : DifferentiableOn ℂ
            (fun y ↦ ∑ m ∈ Finset.Icc 1 j, wkbRatF Q m y * wkbRatF Q (j + 1 - m) y) U := by
          refine DifferentiableOn.fun_sum fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          exact (ih m (by omega)).2.1.mul (ih (j + 1 - m) (by omega)).2.1
        exact hs.div (hQ_diff.const_mul 8) fun y hy ↦ mul_ne_zero (by norm_num) (hQ_ne y hy)
      have hGnext_diff : DifferentiableOn ℂ (wkbRatG Q (j + 2)) U :=
        ((hterm1.add hterm2).add hterm3).congr fun y _ ↦ wkbRatG_add_two Q j y
      have hFnext_diff : DifferentiableOn ℂ (wkbRatF Q (j + 2)) U := by
        have hs : DifferentiableOn ℂ
            (fun y ↦ ∑ m ∈ Finset.Icc 1 (j + 1), wkbRatG Q m y * wkbRatF Q (j + 2 - m) y) U := by
          refine DifferentiableOn.fun_sum fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          exact (ih m (by omega)).1.mul (ih (j + 2 - m) (by omega)).2.1
        exact ((hGnext_diff.deriv hU).add hs).congr fun y _ ↦ wkbRatF_add_two Q j y
      have hGnext_im : ∀ x ∈ Set.Ioo a b, (wkbRatG Q (j + 2) (x : ℂ)).im = 0 := by
        intro x hx
        rw [wkbRatG_add_two]
        have him1 : ((deriv (wkbRatF Q (j + 1)) (x : ℂ) -
            wkbRatF Q (j + 1) (x : ℂ) * (deriv Q (x : ℂ) / (2 * Q (x : ℂ)))) /
            (4 * Q (x : ℂ))).im = 0 := by
          refine im_div_eq_zero_of_im_eq_zero ?_ (by simp [hreal x hx])
          have hd1 := deriv_im_eq_zero_of_realOn hU hFj1_diff hsub hFj1_im hx
          have hq : (deriv Q (x : ℂ) / (2 * Q (x : ℂ))).im = 0 :=
            im_div_eq_zero_of_im_eq_zero (hdQ_im x hx)
              (im_mul_eq_zero_of_im_eq_zero (by simp) (hreal x hx))
          have hm := im_mul_eq_zero_of_im_eq_zero (hFj1_im x hx) hq
          simp [Complex.sub_im, hd1, hm]
        have him2 : ((1 / 2 : ℂ) * ∑ m ∈ Finset.Icc 1 (j + 1),
            wkbRatG Q m (x : ℂ) * wkbRatG Q (j + 2 - m) (x : ℂ)).im = 0 := by
          have hs : (∑ m ∈ Finset.Icc 1 (j + 1),
              wkbRatG Q m (x : ℂ) * wkbRatG Q (j + 2 - m) (x : ℂ)).im = 0 := by
            rw [Complex.im_sum]
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            rw [Finset.mem_Icc] at hm
            exact im_mul_eq_zero_of_im_eq_zero
              ((ih m (by omega)).2.2.1 x hx) ((ih (j + 2 - m) (by omega)).2.2.1 x hx)
          exact im_mul_eq_zero_of_im_eq_zero (by simp) hs
        have him3 : ((∑ m ∈ Finset.Icc 1 j,
            wkbRatF Q m (x : ℂ) * wkbRatF Q (j + 1 - m) (x : ℂ)) /
            (8 * Q (x : ℂ))).im = 0 := by
          refine im_div_eq_zero_of_im_eq_zero ?_ (by simp [hreal x hx])
          rw [Complex.im_sum]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          exact im_mul_eq_zero_of_im_eq_zero
            ((ih m (by omega)).2.2.2 x hx) ((ih (j + 1 - m) (by omega)).2.2.2 x hx)
        simp only [Complex.add_im, him1, him2, him3, add_zero]
      have hFnext_im : ∀ x ∈ Set.Ioo a b, (wkbRatF Q (j + 2) (x : ℂ)).im = 0 := by
        intro x hx
        rw [wkbRatF_add_two]
        have hd := deriv_im_eq_zero_of_realOn hU hGnext_diff hsub hGnext_im hx
        have hs : (∑ m ∈ Finset.Icc 1 (j + 1),
            wkbRatG Q m (x : ℂ) * wkbRatF Q (j + 2 - m) (x : ℂ)).im = 0 := by
          rw [Complex.im_sum]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          exact im_mul_eq_zero_of_im_eq_zero
            ((ih m (by omega)).2.2.1 x hx) ((ih (j + 2 - m) (by omega)).2.2.2 x hx)
        simp [Complex.add_im, hd, hs]
      exact ⟨hGnext_diff, hFnext_diff, hGnext_im, hFnext_im⟩

/-- Holomorphy of the rational even WKB term `wkbRatG Q n` on an open set `U` where `Q` is
holomorphic and nonvanishing. -/
theorem differentiableOn_wkbRatG_complex (Q : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_ne : ∀ y ∈ U, Q y ≠ 0)
    (n : ℕ) : DifferentiableOn ℂ (wkbRatG Q n) U :=
  (wkbRat_diff_and_real Q U 1 0 hU hQ_diff hQ_ne
    (fun _ hx ↦ False.elim (by linarith [hx.1, hx.2]))
    (fun _ hx ↦ False.elim (by linarith [hx.1, hx.2])) n).1

/-- Holomorphy of the rational odd WKB term `wkbRatF Q n` on an open set `U` where `Q` is
holomorphic and nonvanishing. -/
theorem differentiableOn_wkbRatF_complex (Q : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_ne : ∀ y ∈ U, Q y ≠ 0)
    (n : ℕ) : DifferentiableOn ℂ (wkbRatF Q n) U :=
  (wkbRat_diff_and_real Q U 1 0 hU hQ_diff hQ_ne
    (fun _ hx ↦ False.elim (by linarith [hx.1, hx.2]))
    (fun _ hx ↦ False.elim (by linarith [hx.1, hx.2])) n).2.1

/-- Reality of `wkbRatG Q n` along an open real interval `Ioo a b` where `Q` is real-valued,
holomorphic, and nonvanishing (`L69`). -/
theorem wkbRatG_real_of_realOn (Q : ℂ → ℂ) (U : Set ℂ) (a b : ℝ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_ne : ∀ y ∈ U, Q y ≠ 0)
    (hsub : ∀ x ∈ Set.Ioo a b, (x : ℂ) ∈ U)
    (hreal : ∀ x ∈ Set.Ioo a b, (Q (x : ℂ)).im = 0)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    (wkbRatG Q n (x : ℂ)).im = 0 :=
  (wkbRat_diff_and_real Q U a b hU hQ_diff hQ_ne hsub hreal n).2.2.1 x hx

/-- Reality of `wkbRatF Q n` along an open real interval `Ioo a b` where `Q` is real-valued,
holomorphic, and nonvanishing (`L69`). -/
theorem wkbRatF_real_of_realOn (Q : ℂ → ℂ) (U : Set ℂ) (a b : ℝ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_ne : ∀ y ∈ U, Q y ≠ 0)
    (hsub : ∀ x ∈ Set.Ioo a b, (x : ℂ) ∈ U)
    (hreal : ∀ x ∈ Set.Ioo a b, (Q (x : ℂ)).im = 0)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    (wkbRatF Q n (x : ℂ)).im = 0 :=
  (wkbRat_diff_and_real Q U a b hU hQ_diff hQ_ne hsub hreal n).2.2.2 x hx

/-- Branch independence and reality of odd WKB terms (`L69`): for any local holomorphic square
root `T₀^2 = Q` on an open neighborhood `V ⊆ U` of `x ∈ Ioo a b`, `wkbT T₀ (2 * n + 1) x`
equals `wkbRatF Q n x / 2` and has zero imaginary part, even in the classically allowed region
`Q(x) < 0`. -/
theorem wkbT_odd_im_eq_zero_of_realOn (Q T₀ : ℂ → ℂ) (U V : Set ℂ) (a b : ℝ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_ne : ∀ y ∈ U, Q y ≠ 0)
    (hsub : ∀ y ∈ Set.Ioo a b, (y : ℂ) ∈ U)
    (hreal : ∀ y ∈ Set.Ioo a b, (Q (y : ℂ)).im = 0)
    (hV : IsOpen V) (hVU : V ⊆ U) (hT₀_diff : DifferentiableOn ℂ T₀ V)
    (hsq : ∀ y ∈ V, (T₀ y) ^ 2 = Q y)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo a b) (hxV : (x : ℂ) ∈ V) :
    (wkbT T₀ (2 * n + 1) (x : ℂ)).im = 0 := by
  have hT₀ : ∀ y ∈ V, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0 := fun y hy ↦ by
    refine ⟨hsq y hy, fun h0 ↦ hQ_ne y (hVU hy) ?_⟩
    simpa [h0] using (hsq y hy).symm
  have hF := wkbF_eq_wkbRatF_complex T₀ Q V n hV hT₀ hT₀_diff n le_rfl (x : ℂ) hxV
  have hT : wkbT T₀ (2 * n + 1) (x : ℂ) = wkbRatF Q n (x : ℂ) / 2 := by
    rw [← hF, wkbF_apply]
    ring
  rw [hT]
  exact im_div_eq_zero_of_im_eq_zero
    (wkbRatF_real_of_realOn Q U a b hU hQ_diff hQ_ne hsub hreal n hx) (by simp)

/-- Pure imaginariness of even WKB terms in classically allowed regions (`L69`): when `T₀` is
purely imaginary at `x ∈ Ioo a b` (`(T₀ x).re = 0`), `wkbT T₀ (2 * n) x` has zero real part. -/
theorem wkbT_even_re_eq_zero_of_re_eq_zero (Q T₀ : ℂ → ℂ) (U V : Set ℂ) (a b : ℝ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_ne : ∀ y ∈ U, Q y ≠ 0)
    (hsub : ∀ y ∈ Set.Ioo a b, (y : ℂ) ∈ U)
    (hreal : ∀ y ∈ Set.Ioo a b, (Q (y : ℂ)).im = 0)
    (hV : IsOpen V) (hVU : V ⊆ U) (hT₀_diff : DifferentiableOn ℂ T₀ V)
    (hsq : ∀ y ∈ V, (T₀ y) ^ 2 = Q y)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo a b) (hxV : (x : ℂ) ∈ V)
    (hT₀_re : (T₀ (x : ℂ)).re = 0) :
    (wkbT T₀ (2 * n) (x : ℂ)).re = 0 := by
  have hT₀ : ∀ y ∈ V, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0 := fun y hy ↦ by
    refine ⟨hsq y hy, fun h0 ↦ hQ_ne y (hVU hy) ?_⟩
    simpa [h0] using (hsq y hy).symm
  have hG := wkbG_eq_wkbRatG_complex T₀ Q V n hV hT₀ hT₀_diff n le_rfl (x : ℂ) hxV
  have hT : wkbT T₀ (2 * n) (x : ℂ) = -T₀ (x : ℂ) * wkbRatG Q n (x : ℂ) := by
    rw [← hG, wkbG_apply, wkbT_zero]
    have hne := (hT₀ (x : ℂ) hxV).2
    field_simp
  have him := wkbRatG_real_of_realOn Q U a b hU hQ_diff hQ_ne hsub hreal n hx
  rw [hT]
  simp [Complex.mul_re, hT₀_re, him]

/-- Pure imaginariness of even WKB terms in the classically allowed region `Q(x) < 0` (`L69`). -/
theorem wkbT_even_re_eq_zero_of_neg (Q T₀ : ℂ → ℂ) (U V : Set ℂ) (a b : ℝ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_ne : ∀ y ∈ U, Q y ≠ 0)
    (hsub : ∀ y ∈ Set.Ioo a b, (y : ℂ) ∈ U)
    (hreal : ∀ y ∈ Set.Ioo a b, (Q (y : ℂ)).im = 0)
    (hV : IsOpen V) (hVU : V ⊆ U) (hT₀_diff : DifferentiableOn ℂ T₀ V)
    (hsq : ∀ y ∈ V, (T₀ y) ^ 2 = Q y)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo a b) (hxV : (x : ℂ) ∈ V)
    (hQ_neg : (Q (x : ℂ)).re < 0) :
    (wkbT T₀ (2 * n) (x : ℂ)).re = 0 := by
  have hT₀_re : (T₀ (x : ℂ)).re = 0 := by
    have h1 := congrArg Complex.im (hsq (x : ℂ) hxV)
    have h2 := congrArg Complex.re (hsq (x : ℂ) hxV)
    simp only [sq, Complex.mul_im, Complex.mul_re, hreal x hx] at h1 h2
    have hmul : (T₀ (x : ℂ)).re * (T₀ (x : ℂ)).im = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hre | him
    · exact hre
    · exfalso
      nlinarith [sq_nonneg (T₀ (x : ℂ)).re]
  exact wkbT_even_re_eq_zero_of_re_eq_zero Q T₀ U V a b hU hQ_diff hQ_ne hsub hreal hV hVU
    hT₀_diff hsq n hx hxV hT₀_re

private lemma deriv_eq_ofReal_deriv {f : ℂ → ℂ} {g : ℝ → ℝ} {U : Set ℂ} {a b : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hsub : ∀ x ∈ Set.Ioo a b, (x : ℂ) ∈ U)
    (hfg : ∀ x ∈ Set.Ioo a b, f (x : ℂ) = ((g x : ℝ) : ℂ))
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    deriv f (x : ℂ) = ((deriv g x : ℝ) : ℂ) := by
  have hreal : ∀ y ∈ Set.Ioo a b, (f (y : ℂ)).im = 0 := fun y hy ↦ by
    rw [hfg y hy, Complex.ofReal_im]
  have hdx : HasDerivAt f (deriv f (x : ℂ)) (x : ℂ) :=
    ((hf (x : ℂ) (hsub x hx)).differentiableAt (hU.mem_nhds (hsub x hx))).hasDerivAt
  have hre_deriv : HasDerivAt (fun y : ℝ ↦ (f (y : ℂ)).re) ((deriv f (x : ℂ)).re) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdx.comp_ofReal
  have hev : (fun y : ℝ ↦ (f (y : ℂ)).re) =ᶠ[nhds x] g := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [hfg y hy, Complex.ofReal_re]
  have hre : (deriv f (x : ℂ)).re = deriv g x :=
    hre_deriv.deriv.symm.trans hev.deriv_eq
  have him : (deriv f (x : ℂ)).im = 0 :=
    deriv_im_eq_zero_of_realOn hU hf hsub hreal hx
  apply Complex.ext
  · simp [hre]
  · simp [him]

private lemma wkbRatGF_eq_ofReal (Q : ℂ → ℂ) (U : Set ℂ) (a b : ℝ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_ne : ∀ y ∈ U, Q y ≠ 0)
    (hsub : ∀ x ∈ Set.Ioo a b, (x : ℂ) ∈ U)
    (hreal : ∀ x ∈ Set.Ioo a b, (Q (x : ℂ)).im = 0) :
    let Q_real : ℝ → ℝ := fun y ↦ (Q (y : ℂ)).re
    ∀ n : ℕ,
      (∀ x ∈ Set.Ioo a b, wkbRatG Q n (x : ℂ) = ((wkbRatG Q_real n x : ℝ) : ℂ)) ∧
      (∀ x ∈ Set.Ioo a b, wkbRatF Q n (x : ℂ) = ((wkbRatF Q_real n x : ℝ) : ℂ)) := by
  intro Q_real n
  have hQ_eq : ∀ y ∈ Set.Ioo a b, Q (y : ℂ) = ((Q_real y : ℝ) : ℂ) := fun y hy ↦ by
    apply Complex.ext
    · rfl
    · exact hreal y hy
  have hdQ_eq : ∀ x ∈ Set.Ioo a b, deriv Q (x : ℂ) = ((deriv Q_real x : ℝ) : ℂ) :=
    fun x hx ↦ deriv_eq_ofReal_deriv hU hQ_diff hsub hQ_eq hx
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | j
    · refine ⟨fun x _ ↦ ?_, fun x hx ↦ ?_⟩
      · simp [wkbRatG_zero]
      · rw [wkbRatF_zero, wkbRatF_zero, hdQ_eq x hx, hQ_eq x hx]
        push_cast
        rfl
    · have haux_diff : DifferentiableOn ℂ (fun y ↦ -deriv Q y / (4 * Q y)) U :=
        (hQ_diff.deriv hU).neg.div (hQ_diff.const_mul 4)
          fun y hy ↦ mul_ne_zero (by norm_num) (hQ_ne y hy)
      have haux_eq :
          ∀ y ∈ Set.Ioo a b,
            (-deriv Q (y : ℂ) / (4 * Q (y : ℂ))) =
              (((-deriv Q_real y / (4 * Q_real y) : ℝ)) : ℂ) := by
        intro y hy
        rw [hdQ_eq y hy, hQ_eq y hy]
        push_cast
        rfl
      have hG1 : ∀ x ∈ Set.Ioo a b,
          wkbRatG Q 1 (x : ℂ) = ((wkbRatG Q_real 1 x : ℝ) : ℂ) := by
        intro x hx
        have hd_aux := deriv_eq_ofReal_deriv hU haux_diff hsub haux_eq hx
        rw [wkbRatG_one, wkbRatG_one, hd_aux, hdQ_eq x hx, hQ_eq x hx]
        push_cast
        rfl
      refine ⟨hG1, fun x hx ↦ ?_⟩
      have hG1_diff : DifferentiableOn ℂ (wkbRatG Q 1) U :=
        (wkbRat_diff_and_real Q U a b hU hQ_diff hQ_ne hsub hreal 1).1
      have hd_G1 := deriv_eq_ofReal_deriv hU hG1_diff hsub hG1 hx
      rw [wkbRatF_one, wkbRatF_one, hd_G1]
    · have hFj1_diff : DifferentiableOn ℂ (wkbRatF Q (j + 1)) U :=
        (wkbRat_diff_and_real Q U a b hU hQ_diff hQ_ne hsub hreal (j + 1)).2.1
      have hd_Fj1 : ∀ x ∈ Set.Ioo a b,
          deriv (wkbRatF Q (j + 1)) (x : ℂ) = ((deriv (wkbRatF Q_real (j + 1)) x : ℝ) : ℂ) :=
        fun x hx ↦ deriv_eq_ofReal_deriv hU hFj1_diff hsub (ih (j + 1) (by omega)).2 hx
      have hGnext : ∀ x ∈ Set.Ioo a b,
          wkbRatG Q (j + 2) (x : ℂ) = ((wkbRatG Q_real (j + 2) x : ℝ) : ℂ) := by
        intro x hx
        rw [wkbRatG_add_two, wkbRatG_add_two, hd_Fj1 x hx,
          (ih (j + 1) (by omega)).2 x hx, hdQ_eq x hx, hQ_eq x hx]
        have hsG :
            (∑ m ∈ Finset.Icc 1 (j + 1),
              wkbRatG Q m (x : ℂ) * wkbRatG Q (j + 2 - m) (x : ℂ)) =
              ((∑ m ∈ Finset.Icc 1 (j + 1),
                wkbRatG Q_real m x * wkbRatG Q_real (j + 2 - m) x : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          rw [(ih m (by omega)).1 x hx, (ih (j + 2 - m) (by omega)).1 x hx]
        have hsF :
            (∑ m ∈ Finset.Icc 1 j,
              wkbRatF Q m (x : ℂ) * wkbRatF Q (j + 1 - m) (x : ℂ)) =
              ((∑ m ∈ Finset.Icc 1 j,
                wkbRatF Q_real m x * wkbRatF Q_real (j + 1 - m) x : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          rw [(ih m (by omega)).2 x hx, (ih (j + 1 - m) (by omega)).2 x hx]
        rw [hsG, hsF]
        push_cast
        rfl
      refine ⟨hGnext, fun x hx ↦ ?_⟩
      have hGnext_diff : DifferentiableOn ℂ (wkbRatG Q (j + 2)) U :=
        (wkbRat_diff_and_real Q U a b hU hQ_diff hQ_ne hsub hreal (j + 2)).1
      have hd_Gnext := deriv_eq_ofReal_deriv hU hGnext_diff hsub hGnext hx
      rw [wkbRatF_add_two, wkbRatF_add_two, hd_Gnext]
      have hsGF :
          (∑ m ∈ Finset.Icc 1 (j + 1),
            wkbRatG Q m (x : ℂ) * wkbRatF Q (j + 2 - m) (x : ℂ)) =
            ((∑ m ∈ Finset.Icc 1 (j + 1),
              wkbRatG Q_real m x * wkbRatF Q_real (j + 2 - m) x : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        rw [(ih m (by omega)).1 x hx, (ih (j + 2 - m) (by omega)).2 x hx]
      rw [hsGF]
      push_cast
      rfl

/-- Along an open real interval `Ioo a b` where `Q` is real-valued, holomorphic, and
nonvanishing, `wkbRatG Q n x` coincides with the real rational recursion evaluated on
`y ↦ (Q y).re` (`L69`--`L70`). -/
theorem wkbRatG_eq_ofReal (Q : ℂ → ℂ) (U : Set ℂ) (a b : ℝ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_ne : ∀ y ∈ U, Q y ≠ 0)
    (hsub : ∀ x ∈ Set.Ioo a b, (x : ℂ) ∈ U)
    (hreal : ∀ x ∈ Set.Ioo a b, (Q (x : ℂ)).im = 0)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    wkbRatG Q n (x : ℂ) = ((wkbRatG (fun y : ℝ ↦ (Q (y : ℂ)).re) n x : ℝ) : ℂ) :=
  (wkbRatGF_eq_ofReal Q U a b hU hQ_diff hQ_ne hsub hreal n).1 x hx

/-- Along an open real interval `Ioo a b` where `Q` is real-valued, holomorphic, and
nonvanishing, `wkbRatF Q n x` coincides with the real rational recursion evaluated on
`y ↦ (Q y).re` (`L69`--`L70`). -/
theorem wkbRatF_eq_ofReal (Q : ℂ → ℂ) (U : Set ℂ) (a b : ℝ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_ne : ∀ y ∈ U, Q y ≠ 0)
    (hsub : ∀ x ∈ Set.Ioo a b, (x : ℂ) ∈ U)
    (hreal : ∀ x ∈ Set.Ioo a b, (Q (x : ℂ)).im = 0)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    wkbRatF Q n (x : ℂ) = ((wkbRatF (fun y : ℝ ↦ (Q (y : ℂ)).re) n x : ℝ) : ℂ) :=
  (wkbRatGF_eq_ofReal Q U a b hU hQ_diff hQ_ne hsub hreal n).2 x hx

/-- Real-rational representation of odd WKB terms (`L69`--`L70`): for any local holomorphic
square root `T₀^2 = Q` on an open neighborhood `V ⊆ U` of `x ∈ Ioo a b`, `wkbT T₀ (2 * n + 1) x`
is the coercion to `ℂ` of the real rational expression `wkbRatF (fun y ↦ (Q y).re) n x / 2`,
containing no fractional powers of `Q`. -/
theorem wkbT_odd_eq_ofReal_wkbRatF (Q T₀ : ℂ → ℂ) (U V : Set ℂ) (a b : ℝ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_ne : ∀ y ∈ U, Q y ≠ 0)
    (hsub : ∀ y ∈ Set.Ioo a b, (y : ℂ) ∈ U)
    (hreal : ∀ y ∈ Set.Ioo a b, (Q (y : ℂ)).im = 0)
    (hV : IsOpen V) (hVU : V ⊆ U) (hT₀_diff : DifferentiableOn ℂ T₀ V)
    (hsq : ∀ y ∈ V, (T₀ y) ^ 2 = Q y)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo a b) (hxV : (x : ℂ) ∈ V) :
    wkbT T₀ (2 * n + 1) (x : ℂ) =
      ((wkbRatF (fun y : ℝ ↦ (Q (y : ℂ)).re) n x / 2 : ℝ) : ℂ) := by
  have hT₀ : ∀ y ∈ V, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0 := fun y hy ↦ by
    refine ⟨hsq y hy, fun h0 ↦ hQ_ne y (hVU hy) ?_⟩
    simpa [h0] using (hsq y hy).symm
  have hF := wkbF_eq_wkbRatF_complex T₀ Q V n hV hT₀ hT₀_diff n le_rfl (x : ℂ) hxV
  have hT : wkbT T₀ (2 * n + 1) (x : ℂ) = wkbRatF Q n (x : ℂ) / 2 := by
    rw [← hF, wkbF_apply]
    ring
  rw [hT, wkbRatF_eq_ofReal Q U a b hU hQ_diff hQ_ne hsub hreal n hx]
  push_cast
  rfl

/-- Reality of even WKB terms in the classically forbidden region `Q(x) > 0` (`L69`): when
`0 < (Q x).re` and `(Q x).im = 0`, any local square root `T₀` is real at `x`, so
`wkbT T₀ (2 * n) x` has zero imaginary part. -/
theorem wkbT_even_im_eq_zero_of_pos (Q T₀ : ℂ → ℂ) (U V : Set ℂ) (a b : ℝ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_ne : ∀ y ∈ U, Q y ≠ 0)
    (hsub : ∀ y ∈ Set.Ioo a b, (y : ℂ) ∈ U)
    (hreal : ∀ y ∈ Set.Ioo a b, (Q (y : ℂ)).im = 0)
    (hV : IsOpen V) (hVU : V ⊆ U) (hT₀_diff : DifferentiableOn ℂ T₀ V)
    (hsq : ∀ y ∈ V, (T₀ y) ^ 2 = Q y)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo a b) (hxV : (x : ℂ) ∈ V)
    (hQ_pos : 0 < (Q (x : ℂ)).re) :
    (wkbT T₀ (2 * n) (x : ℂ)).im = 0 := by
  have hT₀_im : (T₀ (x : ℂ)).im = 0 := by
    have h1 := congrArg Complex.im (hsq (x : ℂ) hxV)
    have h2 := congrArg Complex.re (hsq (x : ℂ) hxV)
    simp only [sq, Complex.mul_im, Complex.mul_re, hreal x hx] at h1 h2
    have hmul : (T₀ (x : ℂ)).re * (T₀ (x : ℂ)).im = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hre | him
    · exfalso
      nlinarith [sq_nonneg (T₀ (x : ℂ)).im]
    · exact him
  have hT₀ : ∀ y ∈ V, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0 := fun y hy ↦ by
    refine ⟨hsq y hy, fun h0 ↦ hQ_ne y (hVU hy) ?_⟩
    simpa [h0] using (hsq y hy).symm
  have hG := wkbG_eq_wkbRatG_complex T₀ Q V n hV hT₀ hT₀_diff n le_rfl (x : ℂ) hxV
  have hT : wkbT T₀ (2 * n) (x : ℂ) = -T₀ (x : ℂ) * wkbRatG Q n (x : ℂ) := by
    rw [← hG, wkbG_apply, wkbT_zero]
    have hne := (hT₀ (x : ℂ) hxV).2
    field_simp
  have him := wkbRatG_real_of_realOn Q U a b hU hQ_diff hQ_ne hsub hreal n hx
  rw [hT]
  simp [Complex.mul_im, hT₀_im, him]

end ComplexReality

end Papers.arxiv_2302_03515

end
end
