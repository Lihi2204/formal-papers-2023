module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.FejerRieszSignChange
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.Real.Irrational

/-!
# Real-Frequency Trigonometric Sign-Change Criterion (Lemma 3)

Formalization of Lemma 3 (`signchange`, `main.tex:252-256`) from Section 4 of Benjamin Bedert,
*"On the zeros of reciprocal Littlewood polynomials"* (`arXiv:2312.04454v1`), proved under standard
Lean axioms via the rational/irrational splitting (`signchange_of_rat_case`), conjugate-frequency
folding (`trig_fold_int`), and first/second-derivative moment estimates (`trig_half_second_moment`).

## Main declarations

- `signchange`: Lemma 3 (`main.tex:252-256`) showing infinite sign changes with a uniform margin
  `η > 0` for real-valued trigonometric sums with frequencies `0 < ρ 0 < ... < ρ (l - 1) = 1`.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Polynomial Complex Real Set Finset Filter

private lemma hasDerivAt_eUnit_mul (ρ x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ eUnit (ρ * u))
      ((2 * (Real.pi : ℂ) * (ρ : ℂ) * Complex.I) * eUnit (ρ * x)) x := by
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (Real.pi : ℂ) * ((ρ * u : ℝ) : ℂ) * Complex.I)
      (2 * (Real.pi : ℂ) * (ρ : ℂ) * Complex.I) x := by
    have : (fun u : ℝ ↦ 2 * (Real.pi : ℂ) * ((ρ * u : ℝ) : ℂ) * Complex.I) =
        fun u : ℝ ↦ (2 * (Real.pi : ℂ) * (ρ : ℂ) * Complex.I) * (u : ℂ) := by
      ext; push_cast; ring
    rw [this]
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (2 * (Real.pi : ℂ) * (ρ : ℂ) * Complex.I)
  simpa only [eUnit_apply, mul_comm] using hlin.cexp

private lemma taylor_order_two_bound {f f' f'' : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hC : ∀ x, |f'' x| ≤ C) (x h : ℝ) :
    |f (x + h) - f x - f' x * h| ≤ C * h ^ 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  have hbound : ∀ {a b : ℝ}, a < b → ∃ c ∈ Set.Ioo a b, f b - f a = f' c * (b - a) := fun hab ↦ by
    rcases exists_hasDerivAt_eq_slope f f' hab (fun y _ ↦ (hf y).continuousAt.continuousWithinAt)
      (fun y _ ↦ hf y) with ⟨c, hc, hs⟩
    exact ⟨c, hc, (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hs.symm⟩
  have hbound' : ∀ {a b : ℝ}, a < b → |f' b - f' a| ≤ C * |b - a| := fun hab ↦ by
    rcases exists_hasDerivAt_eq_slope f' f'' hab
      (fun y _ ↦ (hf' y).continuousAt.continuousWithinAt) (fun y _ ↦ hf' y) with ⟨c, _, hs⟩
    rw [(div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hs.symm, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC c) (abs_nonneg _)
  rcases lt_trichotomy h 0 with hlt | rfl | hgt
  · rcases hbound (show x + h < x by linarith) with ⟨c, hc, hfc⟩
    rw [show f (x + h) - f x - f' x * h = (f' c - f' x) * h by
      rw [show f (x + h) - f x = -(f x - f (x + h)) by ring, hfc]; ring, abs_mul]
    have hcx : |x - c| ≤ |h| := by
      rw [abs_of_pos (sub_pos.mpr hc.2), abs_of_neg hlt]; linarith [hc.1]
    calc |f' c - f' x| * |h| ≤ (C * |x - c|) * |h| := by
          rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_right (hbound' hc.2) (abs_nonneg _)
      _ ≤ (C * |h|) * |h| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcx hC0) (abs_nonneg _)
      _ = C * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  · simp
  · rcases hbound (show x < x + h by linarith) with ⟨c, hc, hfc⟩
    rw [show f (x + h) - f x - f' x * h = (f' c - f' x) * h by rw [hfc]; ring, abs_mul]
    have hcx : |c - x| ≤ |h| := by
      rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos hgt]; linarith [hc.2]
    calc |f' c - f' x| * |h| ≤ (C * |c - x|) * |h| :=
          mul_le_mul_of_nonneg_right (hbound' hc.1) (abs_nonneg _)
      _ ≤ (C * |h|) * |h| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcx hC0) (abs_nonneg _)
      _ = C * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private noncomputable def foldCoeff {l : ℕ} (Iset : Finset (Fin l)) (ρ : Fin l → ℝ)
    (b : Fin l → ℂ) (x : ℝ) : ℂ :=
  (∑ j ∈ Iset.filter fun j ↦ ρ j = x, b j) +
    ∑ j ∈ Iset.filter fun j ↦ ρ j = 1 - x, starRingEnd ℂ (b j)

private lemma trig_fold_int {l : ℕ} {Iset : Finset (Fin l)} {ρ : Fin l → ℝ}
    (_hI_bounds : ∀ j ∈ Iset, 0 < ρ j ∧ ρ j < 1)
    (_hI_irr : ∀ j ∈ Iset, Irrational (ρ j)) (b : Fin l → ℂ) (m : ℕ) :
    let Shalf := Iset.image fun j ↦ min (ρ j) (1 - ρ j)
    ∑ j ∈ Iset, (b j * eUnit ((m : ℝ) * ρ j) +
      starRingEnd ℂ (b j) * eUnit (-((m : ℝ) * ρ j))).re =
    ∑ x ∈ Shalf, (foldCoeff Iset ρ b x * eUnit ((m : ℝ) * x) +
      starRingEnd ℂ (foldCoeff Iset ρ b x) * eUnit (-((m : ℝ) * x))).re := by
  classical
  intro Shalf
  rw [(Finset.sum_fiberwise_of_maps_to (t := Shalf)
    (fun j hj ↦ Finset.mem_image_of_mem (fun j ↦ min (ρ j) (1 - ρ j)) hj) _).symm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨j₀, hj₀I, rfl⟩
  set x₀ := min (ρ j₀) (1 - ρ j₀)
  have hx₀_lt : x₀ < 1 / 2 := by
    have hne : ρ j₀ ≠ 1 / 2 := fun h ↦ (_hI_irr j₀ hj₀I).ne_rat (1 / 2 : ℚ) (by push_cast; exact h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact (min_le_left _ _).trans_lt h
    · exact (min_le_right _ _).trans_lt (by linarith)
  have hpart : ∀ j ∈ Iset, min (ρ j) (1 - ρ j) = x₀ ↔ ρ j = x₀ ∨ ρ j = 1 - x₀ := fun j _ ↦ by
    rcases min_cases (ρ j) (1 - ρ j) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;>
      exact ⟨fun h ↦ by first | exact Or.inl h | exact Or.inr (by linarith),
        fun h ↦ by rcases h with h | h <;> linarith⟩
  have hdisj : Disjoint (Iset.filter fun j ↦ ρ j = x₀) (Iset.filter fun j ↦ ρ j = 1 - x₀) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hfib : (Iset.filter fun j ↦ min (ρ j) (1 - ρ j) = x₀) =
      (Iset.filter fun j ↦ ρ j = x₀) ∪ (Iset.filter fun j ↦ ρ j = 1 - x₀) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hj, h⟩ ↦ ((hpart j hj).mp h).elim (fun h ↦ Or.inl ⟨hj, h⟩) (fun h ↦ Or.inr ⟨hj, h⟩),
      fun h ↦ h.elim (fun ⟨hj, h⟩ ↦ ⟨hj, (hpart j hj).mpr (Or.inl h)⟩)
        (fun ⟨hj, h⟩ ↦ ⟨hj, (hpart j hj).mpr (Or.inr h)⟩)⟩
  rw [hfib, Finset.sum_union hdisj]
  have hleft : ∑ j ∈ Iset.filter (fun j ↦ ρ j = x₀),
      (b j * eUnit ((m : ℝ) * ρ j) + starRingEnd ℂ (b j) * eUnit (-((m : ℝ) * ρ j))).re =
      ((∑ j ∈ Iset.filter (fun j ↦ ρ j = x₀), b j) * eUnit ((m : ℝ) * x₀) +
        starRingEnd ℂ (∑ j ∈ Iset.filter (fun j ↦ ρ j = x₀), b j) *
          eUnit (-((m : ℝ) * x₀))).re := by
    rw [Finset.sum_mul, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Complex.re_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  have hright : ∑ j ∈ Iset.filter (fun j ↦ ρ j = 1 - x₀),
      (b j * eUnit ((m : ℝ) * ρ j) + starRingEnd ℂ (b j) * eUnit (-((m : ℝ) * ρ j))).re =
      ((∑ j ∈ Iset.filter (fun j ↦ ρ j = 1 - x₀), starRingEnd ℂ (b j)) * eUnit ((m : ℝ) * x₀) +
        starRingEnd ℂ (∑ j ∈ Iset.filter (fun j ↦ ρ j = 1 - x₀), starRingEnd ℂ (b j)) *
          eUnit (-((m : ℝ) * x₀))).re := by
    rw [Finset.sum_mul, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hr := (Finset.mem_filter.mp hj).2
    rw [show eUnit ((m : ℝ) * ρ j) = eUnit (-((m : ℝ) * x₀)) by
        rw [hr, show (m : ℝ) * (1 - x₀) = ((m : ℤ) : ℝ) + -((m : ℝ) * x₀) by push_cast; ring,
          eUnit_add, eUnit_int, one_mul],
      show eUnit (-((m : ℝ) * ρ j)) = eUnit ((m : ℝ) * x₀) by
        rw [hr, show -((m : ℝ) * (1 - x₀)) = ((-m : ℤ) : ℝ) + (m : ℝ) * x₀ by push_cast; ring,
          eUnit_add, eUnit_int, one_mul], Complex.conj_conj, add_comm]
  rw [hleft, hright]; simp only [foldCoeff, add_mul, map_add, Complex.add_re]; ring

private lemma trig_half_second_moment {Shalf : Finset ℝ}
    (hS : ∀ x ∈ Shalf, 0 < x ∧ x < 1 / 2) (d : ℝ → ℂ) :
    let f : ℕ → ℝ := fun m ↦ ∑ x ∈ Shalf,
      (d x * eUnit ((m : ℝ) * x) + starRingEnd ℂ (d x) * eUnit (-((m : ℝ) * x))).re
    let S₂ : ℝ := ∑ x ∈ Shalf, 2 * ‖d x‖ ^ 2
    ∃ B₂ : ℝ, ∀ n : ℕ, |(∑ m ∈ Finset.range n, f m ^ 2) - (n : ℝ) * S₂| ≤ B₂ := by
  classical
  intro f S₂
  let term : ℝ → ℝ → ℕ → ℂ := fun x y m ↦
    d x * d y * eUnit ((m : ℝ) * (x + y)) +
      starRingEnd ℂ (d x) * starRingEnd ℂ (d y) * eUnit ((m : ℝ) * (-(x + y))) +
      d x * starRingEnd ℂ (d y) * eUnit ((m : ℝ) * (x - y)) +
      starRingEnd ℂ (d x) * d y * eUnit ((m : ℝ) * (y - x))
  have hf_eq : ∀ m : ℕ, ((f m : ℝ) : ℂ) = ∑ x ∈ Shalf,
      (d x * eUnit ((m : ℝ) * x) + starRingEnd ℂ (d x) * eUnit (-((m : ℝ) * x))) := fun m ↦ by
    simp only [f, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hc : starRingEnd ℂ (d x * eUnit ((m : ℝ) * x)) =
        starRingEnd ℂ (d x) * eUnit (-((m : ℝ) * x)) := by rw [map_mul, ← eUnit_neg]
    rw [← hc]; exact (add_conj_eq_re _).symm
  have hsq : ∀ m : ℕ, ((f m ^ 2 : ℝ) : ℂ) = ∑ x ∈ Shalf, ∑ y ∈ Shalf, term x y m := fun m ↦ by
    rw [sq, Complex.ofReal_mul, hf_eq, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hmul : ∀ u v : ℝ, eUnit ((m : ℝ) * u) * eUnit ((m : ℝ) * v) =
        eUnit ((m : ℝ) * (u + v)) := fun u v ↦ by rw [← eUnit_add]; congr 1; ring
    have h1 := hmul x y; have h2 := hmul (-x) (-y); have h3 := hmul x (-y); have h4 := hmul (-x) y
    simp only [mul_neg] at h2 h3 h4; dsimp only [term]
    rw [show -(x + y) = -x + -y by ring, show x - y = x + -y by ring, show y - x = -x + y by ring,
      ← h1, ← h2, ← h3, ← h4]; ring
  have hsum_ne : ∀ x ∈ Shalf, ∀ y ∈ Shalf, eUnit (x + y) ≠ 1 ∧ eUnit (-(x + y)) ≠ 1 :=
    fun x hx y hy ↦ by
      have hp : eUnit (x + y) ≠ 1 := eUnit_ne_one_of_forall_ne_int fun k heq ↦ by
        rcases hS x hx with ⟨_, _⟩; rcases hS y hy with ⟨_, _⟩
        have : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
        have : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
        omega
      exact ⟨hp, fun hn ↦ hp (by
        have h := congrArg (starRingEnd ℂ) hn; rwa [← eUnit_neg, neg_neg, map_one] at h)⟩
  have hdiff_ne : ∀ x ∈ Shalf, ∀ y ∈ Shalf, x ≠ y → eUnit (x - y) ≠ 1 :=
    fun x hx y hy hne ↦ eUnit_ne_one_of_forall_ne_int fun k heq ↦ by
      rcases hS x hx with ⟨_, _⟩; rcases hS y hy with ⟨_, _⟩
      have : -1 < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
      have : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
      have hk0 : k = 0 := by omega
      rw [hk0, Int.cast_zero] at heq; exact hne (sub_eq_zero.mp heq)
  have hterm_bdd : ∀ (γ : ℝ) (coeff : ℂ), eUnit γ ≠ 1 → ∃ B : ℝ, ∀ n : ℕ,
      ‖∑ m ∈ Finset.range n, coeff * eUnit ((m : ℝ) * γ)‖ ≤ B := fun γ coeff h1 ↦
    ⟨‖coeff‖ * (2 / ‖eUnit γ - 1‖), fun n ↦ by
      rw [← Finset.mul_sum, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_sum_eUnit_nat_le h1 n) (norm_nonneg _)⟩
  have hpair : ∀ x ∈ Shalf, ∀ y ∈ Shalf, ∃ B : ℝ, ∀ n : ℕ,
      ‖(∑ m ∈ Finset.range n, term x y m) -
        (if x = y then (n : ℂ) * ((2 * ‖d x‖ ^ 2 : ℝ) : ℂ) else 0)‖ ≤ B := fun x hx y hy ↦ by
    rcases hsum_ne x hx y hy with ⟨h1, h2⟩
    rcases hterm_bdd (x + y) (d x * d y) h1 with ⟨B1, hB1⟩
    rcases hterm_bdd (-(x + y)) (starRingEnd ℂ (d x) * starRingEnd ℂ (d y)) h2 with ⟨B2, hB2⟩
    by_cases hxy : x = y
    · subst hxy; refine ⟨B1 + B2, fun n ↦ ?_⟩
      simp only [term, ↓reduceIte, sub_self, mul_zero, eUnit_zero, mul_one, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hdiag : (n : ℂ) * (d x * starRingEnd ℂ (d x)) + (n : ℂ) * (starRingEnd ℂ (d x) * d x) =
          (n : ℂ) * ((2 * ‖d x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm (starRingEnd ℂ (d x)) (d x), Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      rw [show (∑ m ∈ Finset.range n, d x * d x * eUnit ((m : ℝ) * (x + x))) +
          (∑ m ∈ Finset.range n, starRingEnd ℂ (d x) * starRingEnd ℂ (d x) *
            eUnit ((m : ℝ) * (-(x + x)))) +
          (n : ℂ) * (d x * starRingEnd ℂ (d x)) + (n : ℂ) * (starRingEnd ℂ (d x) * d x) -
          (n : ℂ) * ((2 * ‖d x‖ ^ 2 : ℝ) : ℂ) =
          (∑ m ∈ Finset.range n, d x * d x * eUnit ((m : ℝ) * (x + x))) +
          (∑ m ∈ Finset.range n, starRingEnd ℂ (d x) * starRingEnd ℂ (d x) *
            eUnit ((m : ℝ) * (-(x + x)))) by rw [add_assoc _ ((n : ℂ) * _), hdiag]; ring]
      exact (norm_add_le _ _).trans (add_le_add (hB1 n) (hB2 n))
    · rcases hterm_bdd (x - y) (d x * starRingEnd ℂ (d y)) (hdiff_ne x hx y hy hxy) with ⟨B3, hB3⟩
      rcases hterm_bdd (y - x) (starRingEnd ℂ (d x) * d y) (hdiff_ne y hy x hx (Ne.symm hxy)) with
        ⟨B4, hB4⟩
      refine ⟨B1 + B2 + B3 + B4, fun n ↦ ?_⟩
      simp only [term, hxy, ↓reduceIte, sub_zero, Finset.sum_add_distrib]
      linarith [norm_add_le
        ((∑ m ∈ Finset.range n, d x * d y * eUnit ((m : ℝ) * (x + y))) +
         (∑ m ∈ Finset.range n, starRingEnd ℂ (d x) * starRingEnd ℂ (d y) *
            eUnit ((m : ℝ) * (-(x + y)))) +
         (∑ m ∈ Finset.range n, d x * starRingEnd ℂ (d y) * eUnit ((m : ℝ) * (x - y))))
        (∑ m ∈ Finset.range n, starRingEnd ℂ (d x) * d y * eUnit ((m : ℝ) * (y - x))),
        norm_add_le
        ((∑ m ∈ Finset.range n, d x * d y * eUnit ((m : ℝ) * (x + y))) +
         (∑ m ∈ Finset.range n, starRingEnd ℂ (d x) * starRingEnd ℂ (d y) *
            eUnit ((m : ℝ) * (-(x + y)))))
        (∑ m ∈ Finset.range n, d x * starRingEnd ℂ (d y) * eUnit ((m : ℝ) * (x - y))),
        norm_add_le (∑ m ∈ Finset.range n, d x * d y * eUnit ((m : ℝ) * (x + y)))
          (∑ m ∈ Finset.range n, starRingEnd ℂ (d x) * starRingEnd ℂ (d y) *
            eUnit ((m : ℝ) * (-(x + y)))),
        hB1 n, hB2 n, hB3 n, hB4 n]
  choose Bpair hBpair using fun (p : ℝ × ℝ) (hp : p ∈ Shalf ×ˢ Shalf) ↦
    hpair p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
  refine ⟨∑ p ∈ Shalf ×ˢ Shalf, if hp : p ∈ Shalf ×ˢ Shalf then Bpair p hp else 0, fun n ↦ ?_⟩
  have hS2_eq : (((n : ℝ) * S₂ : ℝ) : ℂ) = ∑ p ∈ Shalf ×ˢ Shalf,
      (if p.1 = p.2 then (n : ℂ) * ((2 * ‖d p.1‖ ^ 2 : ℝ) : ℂ) else 0) := by
    simp only [S₂, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Finset.mul_sum,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx ↦ ?_; symm
    refine (Finset.sum_eq_single x (fun _ _ hne ↦ by simp [hne.symm]) fun h ↦ absurd hx h).trans ?_
    simp [Complex.ofReal_pow]
  have hdiffC : (((∑ m ∈ Finset.range n, f m ^ 2) - (n : ℝ) * S₂ : ℝ) : ℂ) =
      ∑ p ∈ Shalf ×ˢ Shalf, ((∑ m ∈ Finset.range n, term p.1 p.2 m) -
        if p.1 = p.2 then (n : ℂ) * ((2 * ‖d p.1‖ ^ 2 : ℝ) : ℂ) else 0) := by
    rw [Complex.ofReal_sub, Complex.ofReal_sum, hS2_eq]; simp_rw [hsq]
    rw [Finset.sum_comm, Finset.sum_product, Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm]
    simp only [Finset.sum_product, Finset.sum_sub_distrib]
  calc |(∑ m ∈ Finset.range n, f m ^ 2) - (n : ℝ) * S₂|
      = ‖(((∑ m ∈ Finset.range n, f m ^ 2) - (n : ℝ) * S₂ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ p ∈ Shalf ×ˢ Shalf, ‖_‖ := by rw [hdiffC]; exact norm_sum_le _ _
    _ ≤ ∑ p ∈ Shalf ×ˢ Shalf, if hp : p ∈ Shalf ×ˢ Shalf then Bpair p hp else 0 :=
        Finset.sum_le_sum fun p hp ↦ by simp only [hp, ↓reduceDIte]; exact hBpair p hp n

public section

/-- Lemma 3 (`main.tex:252-256`): a real-valued real-frequency trigonometric sum
`H u = a₀ + ∑ j, (a j * eUnit (ρ j * u) + star (a j) * eUnit (-ρ j * u)).re` with
`0 < ρ 0 < ... < ρ (l-1) = 1` and either `2 * ‖a last‖ > |a₀|` or (`2 * ‖a last‖ ≥ |a₀|` and
some `a j ≠ 0` with `j < last`) attains both `≥ η` and `≤ -η` at arbitrarily large positive `u`
for a uniform margin `η > 0`. -/
theorem signchange {l : ℕ} (hl : 1 ≤ l) (a₀ : ℝ) (a : Fin l → ℂ) (ρ : Fin l → ℝ)
    (hρ_mono : StrictMono ρ) (hρ_pos : ∀ j, 0 < ρ j) (hρ_last : ρ ⟨l - 1, by omega⟩ = 1)
    (hcond : 2 * ‖a ⟨l - 1, by omega⟩‖ > |a₀| ∨
      (2 * ‖a ⟨l - 1, by omega⟩‖ ≥ |a₀| ∧ ∃ j : Fin l, j.val + 1 < l ∧ a j ≠ 0)) :
    let H : ℝ → ℝ := fun u ↦
      a₀ + ∑ j : Fin l, (a j * eUnit (ρ j * u) + starRingEnd ℂ (a j) * eUnit (-ρ j * u)).re
    ∃ η : ℝ, 0 < η ∧ ∀ M : ℝ, ∃ u₁ u₂ : ℝ, M < u₁ ∧ M < u₂ ∧ η ≤ H u₁ ∧ H u₂ ≤ -η := by
  classical
  intro H
  let last : Fin l := ⟨l - 1, by omega⟩
  have hlast_eq : ∀ j : Fin l, j.val + 1 < l ↔ j ≠ last := fun j ↦
    ⟨fun h heq ↦ by rw [heq] at h; dsimp [last] at h; omega,
     fun h ↦ by have := j.isLt; by_contra hge; exact h (Fin.ext (by dsimp [last]; omega))⟩
  have hρ_lt1 : ∀ j : Fin l, j ≠ last → ρ j < 1 := fun j hj ↦
    hρ_last ▸ hρ_mono (by
      have := j.isLt; change j.val < l - 1; by_contra hge
      exact hj (Fin.ext (by dsimp [last]; omega)))
  let Qset : Finset (Fin l) := Finset.univ.filter fun j ↦ ¬ Irrational (ρ j)
  let Iset : Finset (Fin l) := Finset.univ.filter fun j ↦ Irrational (ρ j)
  have hlast_Q : last ∈ Qset := by
    simp only [Qset, Finset.mem_filter, Finset.mem_univ, true_and, Irrational, Set.mem_range,
      not_not]
    exact ⟨1, by simp [last, hρ_last]⟩
  by_cases hcase1 : 2 * ‖a last‖ > |a₀| ∨
      (2 * ‖a last‖ = |a₀| ∧ ∃ j ∈ Qset, j ≠ last ∧ a j ≠ 0)
  · exact signchange_of_rat_case a₀ a ρ hρ_mono hρ_pos last hρ_last
      (fun j ↦ Fin.le_def.mpr (by have := j.isLt; dsimp [last]; omega))
      Qset Iset (fun j ↦ by simp [Qset]) (fun j ↦ by simp [Iset]) hlast_Q hcase1
  · push Not at hcase1; rcases hcase1 with ⟨hle_last, hno_rat⟩
    have heq_last : 2 * ‖a last‖ = |a₀| := by rcases hcond with hgt | ⟨hge, _⟩ <;> linarith
    have hrat_zero : ∀ j ∈ Qset, j ≠ last → a j = 0 := hno_rat heq_last
    have hex_irr : ∃ j₀ ∈ Iset, a j₀ ≠ 0 := by
      rcases hcond with hgt | ⟨_, j₀, hj₀lt, hj₀ne⟩
      · linarith
      · by_cases hj₀I : j₀ ∈ Iset
        · exact ⟨j₀, hj₀I, hj₀ne⟩
        · have hj₀Q : j₀ ∈ Qset := by
            simpa only [Iset, Qset, Finset.mem_filter, Finset.mem_univ, true_and] using hj₀I
          exact absurd (hrat_zero j₀ hj₀Q ((hlast_eq j₀).mp hj₀lt)) hj₀ne
    have hθ_ex : ∃ θ : ℝ, a last * eUnit θ = -((a₀ / 2 : ℝ) : ℂ) := by
      by_cases ha0 : a₀ = 0
      · exact ⟨0, by simp [ha0, norm_eq_zero.mp (by rw [ha0, abs_zero] at heq_last; linarith)]⟩
      · have hal_ne : a last ≠ 0 := fun h ↦ by
          rw [h, norm_zero, mul_zero] at heq_last; exact ha0 (abs_eq_zero.mp heq_last.symm)
        let z : ℂ := -((a₀ / 2 : ℝ) : ℂ) / a last
        have hz_norm : ‖z‖ = 1 := by
          dsimp only [z]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), ← heq_last,
            mul_div_cancel_left₀ _ two_ne_zero, div_self (norm_ne_zero_iff.mpr hal_ne)]
        refine ⟨z.arg / (2 * Real.pi), ?_⟩
        have hexp : eUnit (z.arg / (2 * Real.pi)) = z := by
          rw [eUnit_apply, show 2 * (Real.pi : ℂ) * ((z.arg / (2 * Real.pi) : ℝ) : ℂ) *
              Complex.I = (z.arg : ℂ) * Complex.I by
            have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
              exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
            push_cast; field_simp]
          simpa [hz_norm] using Complex.norm_mul_exp_arg_mul_I z
        rw [hexp]; dsimp only [z]; exact mul_div_cancel₀ _ hal_ne
    rcases hθ_ex with ⟨θ, hθ⟩
    let w₁ : ℝ → ℝ := fun u ↦
      a₀ + ∑ j ∈ Qset, (a j * eUnit (ρ j * u) + starRingEnd ℂ (a j) * eUnit (-ρ j * u)).re
    let w₂ : ℝ → ℝ := fun u ↦
      ∑ j ∈ Iset, (a j * eUnit (ρ j * u) + starRingEnd ℂ (a j) * eUnit (-ρ j * u)).re
    have hH_split : ∀ u, H u = w₁ u + w₂ u := fun u ↦ by
      simp only [H, w₁, w₂, Qset, Iset, add_assoc]; congr 1; rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ Irrational (ρ j)) _).symm
    have hw₁_zero : ∀ m : ℤ, w₁ (θ + (m : ℝ)) = 0 := fun m ↦ by
      have hw₁_eq : w₁ (θ + (m : ℝ)) = a₀ + (a last * eUnit (θ + (m : ℝ)) +
          starRingEnd ℂ (a last) * eUnit (-(θ + (m : ℝ)))).re := by
        simp only [w₁]; congr 1
        exact (Finset.sum_eq_single last (fun j hj hne ↦ by simp [hrat_zero j hj hne])
          fun h ↦ absurd hlast_Q h).trans (by rw [hρ_last, one_mul, neg_one_mul])
      rw [hw₁_eq, eUnit_add, eUnit_int, mul_one,
        show -(θ + (m : ℝ)) = -θ + ((-m : ℤ) : ℝ) by push_cast; ring,
        eUnit_add, eUnit_int, mul_one, eUnit_neg, ← map_mul, hθ]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, map_neg, Complex.conj_ofReal]
      ring
    have hI_ne1 : ∀ j ∈ Iset, eUnit (ρ j) ≠ 1 := fun j hj ↦
      eUnit_ne_one_of_forall_ne_int fun k ↦ (Finset.mem_filter.mp hj).2.ne_int k
    have hI_irr : ∀ j ∈ Iset, Irrational (ρ j) := fun j hj ↦ (Finset.mem_filter.mp hj).2
    have hI_bounds : ∀ j ∈ Iset, 0 < ρ j ∧ ρ j < 1 := fun j hj ↦
      ⟨hρ_pos j, hρ_lt1 j fun h ↦ (hI_irr j hj) (h ▸ hρ_last ▸ ⟨1, by simp⟩)⟩
    let Shalf : Finset ℝ := Iset.image fun j ↦ min (ρ j) (1 - ρ j)
    have hS_bounds : ∀ x ∈ Shalf, 0 < x ∧ x < 1 / 2 := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩; rcases hI_bounds j hj with ⟨h0, h1⟩
      have hne : ρ j ≠ 1 / 2 := fun h ↦ (hI_irr j hj).ne_rat (1 / 2 : ℚ) (by push_cast; exact h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨lt_min h0 (by linarith), (min_le_left _ _).trans_lt h⟩
      · exact ⟨lt_min h0 (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
    have hshift : ∀ (f : Fin l → ℂ) (m : ℕ), ∑ j ∈ Iset, (f j * eUnit (ρ j * (θ + (m : ℝ))) +
          starRingEnd ℂ (f j) * eUnit (-ρ j * (θ + (m : ℝ)))).re =
        ∑ j ∈ Iset, ((f j * eUnit (ρ j * θ)) * eUnit ((m : ℝ) * ρ j) +
          starRingEnd ℂ (f j * eUnit (ρ j * θ)) * eUnit (-((m : ℝ) * ρ j))).re := fun f m ↦
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show ρ j * (θ + (m : ℝ)) = ρ j * θ + (m : ℝ) * ρ j by ring, eUnit_add,
          show -ρ j * (θ + (m : ℝ)) = -(ρ j * θ) + -((m : ℝ) * ρ j) by ring, eUnit_add,
          map_mul, ← eUnit_neg]; ring_nf
    let cI : Fin l → ℂ := fun j ↦ a j * eUnit (ρ j * θ)
    have hH_raw : ∀ m : ℕ, H (θ + (m : ℝ)) = ∑ j ∈ Iset,
        (cI j * eUnit ((m : ℝ) * ρ j) + starRingEnd ℂ (cI j) * eUnit (-((m : ℝ) * ρ j))).re :=
      fun m ↦ by
        rw [hH_split, show (m : ℝ) = ((m : ℤ) : ℝ) by simp, hw₁_zero (m : ℤ), zero_add,
          ← show (m : ℝ) = ((m : ℤ) : ℝ) by simp]; exact hshift a m
    have hH_int : ∀ m : ℕ, H (θ + (m : ℝ)) = ∑ x ∈ Shalf,
        (foldCoeff Iset ρ cI x * eUnit ((m : ℝ) * x) +
          starRingEnd ℂ (foldCoeff Iset ρ cI x) * eUnit (-((m : ℝ) * x))).re := fun m ↦ by
      rw [hH_raw m]; exact trig_fold_int hI_bounds hI_irr cI m
    have hM1 : ∃ B₁ : ℝ, ∀ n : ℕ, |∑ m ∈ Finset.range n, H (θ + (m : ℝ))| ≤ B₁ := by
      refine ⟨∑ j ∈ Iset, 2 * ‖cI j‖ * (2 / ‖eUnit (ρ j) - 1‖), fun n ↦ ?_⟩
      have heq : ∑ m ∈ Finset.range n, H (θ + (m : ℝ)) = ∑ j ∈ Iset,
          (cI j * (∑ m ∈ Finset.range n, eUnit ((m : ℝ) * ρ j)) +
            starRingEnd ℂ (cI j) * (∑ m ∈ Finset.range n, eUnit (-((m : ℝ) * ρ j)))).re := by
        simp_rw [hH_raw]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Complex.re_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [heq]; exact re_add_conj_mul_sum_eUnit_le Iset cI ρ hI_ne1 n
    let S₂c : ℝ := ∑ x ∈ Shalf, 2 * ‖foldCoeff Iset ρ cI x‖ ^ 2
    have hS2c_nonneg : 0 ≤ S₂c := Finset.sum_nonneg fun _ _ ↦ by positivity
    by_cases hS2pos : 0 < S₂c
    · rcases hM1 with ⟨B₁, hB₁⟩
      rcases trig_half_second_moment hS_bounds (foldCoeff Iset ρ cI) with ⟨B₂, hB₂⟩
      let B_sup : ℝ := |a₀| + ∑ j : Fin l, 2 * ‖a j‖
      have hH_bdd : ∀ u : ℝ, |H u| ≤ B_sup := fun u ↦ (abs_add_le _ _).trans (add_le_add le_rfl
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          simpa only [neg_mul] using real_trig_re_abs_le (a j) (ρ j * u))))
      have hBsup_nn : 0 ≤ B_sup := (abs_nonneg _).trans (hH_bdd 0)
      let η : ℝ := S₂c / (4 * (B_sup + 1)); have hη : 0 < η := div_pos hS2pos (by positivity)
      refine ⟨η, hη, fun M ↦ ?_⟩
      have hsign_arg : ∀ s : ℝ, |s| = 1 → ∃ u, M < u ∧ η ≤ s * H u := fun s hsabs ↦ by
        let m₀ : ℕ := ⌈max (0 : ℝ) (M - θ)⌉₊ + 1
        by_contra! hall
        have htail_le : ∀ n : ℕ, ∑ m ∈ Finset.range (m₀ + n), H (θ + (m : ℝ)) ^ 2 ≤
            (m₀ : ℝ) * B_sup ^ 2 + B_sup * (2 * η * (n : ℝ) + 2 * B₁) := fun n ↦ by
          rw [Finset.sum_range_add]
          have h1 : ∑ m ∈ Finset.range m₀, H (θ + (m : ℝ)) ^ 2 ≤ (m₀ : ℝ) * B_sup ^ 2 :=
            calc ∑ m ∈ Finset.range m₀, H (θ + (m : ℝ)) ^ 2
                ≤ ∑ _m ∈ Finset.range m₀, B_sup ^ 2 := Finset.sum_le_sum fun m _ ↦ by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hH_bdd _) 2
              _ = (m₀ : ℝ) * B_sup ^ 2 := by simp
          have h2 : ∑ m ∈ Finset.range n, H (θ + ((m₀ + m : ℕ) : ℝ)) ^ 2 ≤
              B_sup * (2 * η * (n : ℝ) + 2 * B₁) := by
            have hsum_tail := Finset.sum_le_sum (s := Finset.range n) fun (m : ℕ) _ ↦ show
                H (θ + ((m₀ + m : ℕ) : ℝ)) ^ 2 ≤ B_sup * (2 * η - s * H (θ + ((m₀ + m : ℕ) : ℝ))) by
              have hMlt : M < θ + ((m₀ + m : ℕ) : ℝ) := by
                have := Nat.le_ceil (max (0 : ℝ) (M - θ)); have := le_max_right (0 : ℝ) (M - θ)
                dsimp [m₀]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
              have hlt := hall (θ + ((m₀ + m : ℕ) : ℝ)) hMlt
              have habs_le : |H (θ + ((m₀ + m : ℕ) : ℝ))| ≤
                  2 * η - s * H (θ + ((m₀ + m : ℕ) : ℝ)) := by
                rw [show |H (θ + ((m₀ + m : ℕ) : ℝ))| = |s * H (θ + ((m₀ + m : ℕ) : ℝ))| by
                  rw [abs_mul, hsabs, one_mul]]
                rcases le_or_gt 0 (s * H (θ + ((m₀ + m : ℕ) : ℝ))) with hnn | hneg
                · rw [abs_of_nonneg hnn]; linarith
                · rw [abs_of_neg hneg]; linarith
              rw [← sq_abs, sq]; exact mul_le_mul (hH_bdd _) habs_le (abs_nonneg _) hBsup_nn
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, ← Finset.mul_sum] at hsum_tail
            have hdiff_M1 : |∑ m ∈ Finset.range n, H (θ + ((m₀ + m : ℕ) : ℝ))| ≤ 2 * B₁ := by
              rw [show ∑ m ∈ Finset.range n, H (θ + ((m₀ + m : ℕ) : ℝ)) =
                (∑ m ∈ Finset.range (m₀ + n), H (θ + (m : ℝ))) -
                  ∑ m ∈ Finset.range m₀, H (θ + (m : ℝ)) by
                rw [Finset.sum_range_add, add_sub_cancel_left]]
              exact (abs_sub _ _).trans (by linarith [hB₁ (m₀ + n), hB₁ m₀])
            have hs_tail : -(s * ∑ m ∈ Finset.range n, H (θ + ((m₀ + m : ℕ) : ℝ))) ≤ 2 * B₁ := by
              have h := abs_le.mp (show |s * ∑ m ∈ Finset.range n,
                  H (θ + ((m₀ + m : ℕ) : ℝ))| ≤ 2 * B₁ by
                rw [abs_mul, hsabs, one_mul]; exact hdiff_M1)
              linarith
            exact hsum_tail.trans (mul_le_mul_of_nonneg_left (by linarith) hBsup_nn)
          linarith
        have hgap : 0 < S₂c - 2 * B_sup * η := by
          have : 2 * B_sup * η = S₂c * (B_sup / (2 * (B_sup + 1))) := by dsimp [η]; field_simp; ring
          have : B_sup / (2 * (B_sup + 1)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
          nlinarith
        let n_big : ℕ :=
          ⌈(B₂ + (m₀ : ℝ) * B_sup ^ 2 + 2 * B_sup * B₁ + 1) / (S₂c - 2 * B_sup * η)⌉₊ + 1
        have hlb : ((m₀ + n_big : ℕ) : ℝ) * S₂c - B₂ ≤
            ∑ m ∈ Finset.range (m₀ + n_big), H (θ + (m : ℝ)) ^ 2 := by
          have h := (abs_le.mp (hB₂ (m₀ + n_big))).1; simp_rw [hH_int]; linarith
        have hub := htail_le n_big
        have hcontra_ineq := (div_lt_iff₀ hgap).mp (show
          (B₂ + (m₀ : ℝ) * B_sup ^ 2 + 2 * B_sup * B₁ + 1) / (S₂c - 2 * B_sup * η) < (n_big : ℝ) by
          have := Nat.le_ceil
            ((B₂ + (m₀ : ℝ) * B_sup ^ 2 + 2 * B_sup * B₁ + 1) / (S₂c - 2 * B_sup * η))
          dsimp [n_big]; push_cast; linarith)
        have : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ 0)
        push_cast at hlb; nlinarith
      rcases hsign_arg 1 (by norm_num) with ⟨u₁, hu₁M, hu₁⟩
      rcases hsign_arg (-1) (by norm_num) with ⟨u₂, hu₂M, hu₂⟩
      exact ⟨u₁, u₂, hu₁M, hu₂M, by linarith, by linarith⟩
    · have hfold_zero : ∀ x ∈ Shalf, foldCoeff Iset ρ cI x = 0 := fun x hx ↦
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by
          have hS2c0 : S₂c = 0 := le_antisymm (not_lt.mp hS2pos) hS2c_nonneg
          linarith [(Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hS2c0 x hx]))
      have hH_zero : ∀ m : ℕ, H (θ + (m : ℝ)) = 0 := fun m ↦ by
        rw [hH_int m]; exact Finset.sum_eq_zero fun x hx ↦ by simp [hfold_zero x hx]
      let a' : Fin l → ℂ := fun j ↦ (2 * (Real.pi : ℂ) * (ρ j : ℂ) * Complex.I) * a j
      let a'' : Fin l → ℂ := fun j ↦ (2 * (Real.pi : ℂ) * (ρ j : ℂ) * Complex.I) * a' j
      let H' : ℝ → ℝ := fun u ↦ ∑ j : Fin l, (a' j * eUnit (ρ j * u) +
        starRingEnd ℂ (a' j) * eUnit (-ρ j * u)).re
      let H'' : ℝ → ℝ := fun u ↦ ∑ j : Fin l, (a'' j * eUnit (ρ j * u) +
        starRingEnd ℂ (a'' j) * eUnit (-ρ j * u)).re
      have hderiv_step : ∀ (f : Fin l → ℂ) (x : ℝ),
          HasDerivAt (fun u ↦ ∑ j : Fin l, (f j * eUnit (ρ j * u) +
            starRingEnd ℂ (f j) * eUnit (-ρ j * u)).re)
          (∑ j : Fin l, (((2 * (Real.pi : ℂ) * (ρ j : ℂ) * Complex.I) * f j) * eUnit (ρ j * x) +
            starRingEnd ℂ ((2 * (Real.pi : ℂ) * (ρ j : ℂ) * Complex.I) * f j) *
              eUnit (-ρ j * x)).re) x := fun f x ↦ by
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin l)),
            HasDerivAt (fun u ↦ (f j * eUnit (ρ j * u) +
              starRingEnd ℂ (f j) * eUnit (-ρ j * u)).re)
            ((((2 * (Real.pi : ℂ) * (ρ j : ℂ) * Complex.I) * f j) * eUnit (ρ j * x) +
              starRingEnd ℂ ((2 * (Real.pi : ℂ) * (ρ j : ℂ) * Complex.I) * f j) *
                eUnit (-ρ j * x)).re) x := fun j _ ↦ by
          have hd1 : HasDerivAt (fun u ↦ f j * eUnit (ρ j * u))
              (((2 * (Real.pi : ℂ) * (ρ j : ℂ) * Complex.I) * f j) * eUnit (ρ j * x)) x := by
            convert (hasDerivAt_eUnit_mul (ρ j) x).const_mul (f j) using 1; ring
          have hd2 : HasDerivAt (fun u ↦ starRingEnd ℂ (f j) * eUnit (-ρ j * u))
              (starRingEnd ℂ ((2 * (Real.pi : ℂ) * (ρ j : ℂ) * Complex.I) * f j) *
                eUnit (-ρ j * x)) x := by
            convert (hasDerivAt_eUnit_mul (-ρ j) x).const_mul (starRingEnd ℂ (f j)) using 1
            simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
            ring
          exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd1.add hd2)
        simpa using HasDerivAt.fun_sum hterm
      have hH_hd : ∀ x, HasDerivAt H (H' x) x := fun x ↦ by
        simpa [H, H', a'] using (hderiv_step a x).const_add a₀
      have hH'_hd : ∀ x, HasDerivAt H' (H'' x) x := fun x ↦ hderiv_step a' x
      let C_dd : ℝ := 1 + ∑ j : Fin l, 2 * ‖a'' j‖
      have hCdd_pos : 0 < C_dd := by dsimp [C_dd]; positivity
      have hH''_bdd : ∀ x, |H'' x| ≤ C_dd := fun x ↦
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
          simpa only [neg_mul] using real_trig_re_abs_le (a'' j) (ρ j * x)).trans (by
            dsimp [C_dd]; linarith))
      let cI' : Fin l → ℂ := fun j ↦ (2 * (Real.pi : ℂ) * (ρ j : ℂ) * Complex.I) * cI j
      have hH'_int : ∀ m : ℕ, H' (θ + (m : ℝ)) = ∑ x ∈ Shalf,
          (foldCoeff Iset ρ cI' x * eUnit ((m : ℝ) * x) +
            starRingEnd ℂ (foldCoeff Iset ρ cI' x) * eUnit (-((m : ℝ) * x))).re := fun m ↦ by
        dsimp only [H']
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ Irrational (ρ j))]
        have hQ0 : ∑ j ∈ Qset, (a' j * eUnit (ρ j * (θ + (m : ℝ))) +
            starRingEnd ℂ (a' j) * eUnit (-ρ j * (θ + (m : ℝ)))).re = 0 := by
          rw [Finset.sum_eq_single last]
          · have hrl : ρ last = 1 := hρ_last
            rw [show a' last = (2 * (Real.pi : ℂ) * Complex.I) * a last by
                simp only [a', hrl, Complex.ofReal_one, mul_one], hrl, one_mul, neg_one_mul,
              eUnit_add, show (m : ℝ) = ((m : ℤ) : ℝ) by simp, eUnit_int, mul_one,
              show -(θ + ((m : ℤ) : ℝ)) = -θ + ((-m : ℤ) : ℝ) by push_cast; ring,
              eUnit_add, eUnit_int, mul_one, eUnit_neg,
              show 2 * (Real.pi : ℂ) * Complex.I * a last * eUnit θ =
                (2 * (Real.pi : ℂ) * Complex.I) * -((a₀ / 2 : ℝ) : ℂ) by rw [mul_assoc, hθ],
              show starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * a last) *
                starRingEnd ℂ (eUnit θ) =
                starRingEnd ℂ ((2 * (Real.pi : ℂ) * Complex.I) * -((a₀ / 2 : ℝ) : ℂ)) by
                rw [← map_mul, mul_assoc, hθ], Complex.add_re, Complex.conj_re]
            have h1 : ((2 * (Real.pi : ℂ) * Complex.I) * -((a₀ / 2 : ℝ) : ℂ)).re = 0 := by
              rw [show (2 * (Real.pi : ℂ) * Complex.I) * -((a₀ / 2 : ℝ) : ℂ) =
                ((-(Real.pi * a₀) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.mul_I_re, Complex.ofReal_im, neg_zero]
            rw [h1, add_zero]
          · intro j hj hne; simp [a', hrat_zero j hj hne]
          · intro h; exact absurd hlast_Q h
        change (∑ j ∈ Iset, _) + (∑ j ∈ Qset, _) = _; rw [hQ0, add_zero]
        have hIeq : ∑ j ∈ Iset, (a' j * eUnit (ρ j * (θ + (m : ℝ))) +
              starRingEnd ℂ (a' j) * eUnit (-ρ j * (θ + (m : ℝ)))).re =
            ∑ j ∈ Iset, (cI' j * eUnit ((m : ℝ) * ρ j) +
              starRingEnd ℂ (cI' j) * eUnit (-((m : ℝ) * ρ j))).re := by
          rw [hshift a' m]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hc : a' j * eUnit (ρ j * θ) = cI' j := by dsimp [a', cI', cI]; ring
          rw [hc]
        rw [hIeq]; exact trig_fold_int hI_bounds hI_irr cI' m
      let S₂' : ℝ := ∑ x ∈ Shalf, 2 * ‖foldCoeff Iset ρ cI' x‖ ^ 2
      have hS2'_pos : 0 < S₂' := by
        rcases hex_irr with ⟨j₀, hj₀I, haj₀⟩
        have hcIj₀ : cI j₀ ≠ 0 :=
          mul_ne_zero haj₀ (norm_ne_zero_iff.mp (by rw [norm_eUnit]; norm_num))
        let x₀ := min (ρ j₀) (1 - ρ j₀)
        have hx₀ : x₀ ∈ Shalf := Finset.mem_image_of_mem _ hj₀I
        have hfc : foldCoeff Iset ρ cI x₀ = 0 := hfold_zero x₀ hx₀
        have hsing : ∀ y (j : Fin l), j ∈ Iset → ρ j = y →
            (Iset.filter fun i ↦ ρ i = y) = {j} := fun y j hj hy ↦ by
          ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, hi⟩ ↦ hρ_mono.injective (hi.trans hy.symm), fun h ↦ h ▸ ⟨hj, hy⟩⟩
        have hex_mate : ∃ j₁ ∈ Iset, ∃ j₂ ∈ Iset,
            ρ j₁ = x₀ ∧ ρ j₂ = 1 - x₀ ∧ cI j₁ + starRingEnd ℂ (cI j₂) = 0 ∧ cI j₁ ≠ 0 := by
          rcases min_cases (ρ j₀) (1 - ρ j₀) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · have hx0 : ρ j₀ = x₀ := hmin.symm
            rw [foldCoeff, hsing x₀ j₀ hj₀I hx0, Finset.sum_singleton] at hfc
            have hne0 : (Iset.filter fun i ↦ ρ i = 1 - x₀).Nonempty := by
              by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty.mp hmt, Finset.sum_empty,
                add_zero] at hfc; exact hcIj₀ hfc
            rcases hne0 with ⟨j₂, hj₂⟩; rcases Finset.mem_filter.mp hj₂ with ⟨hj₂I, hj₂eq⟩
            rw [hsing (1 - x₀) j₂ hj₂I hj₂eq, Finset.sum_singleton] at hfc
            exact ⟨j₀, hj₀I, j₂, hj₂I, hx0, hj₂eq, hfc, hcIj₀⟩
          · have hx1 : ρ j₀ = 1 - x₀ := by dsimp [x₀]; rw [hmin]; ring
            rw [foldCoeff, hsing (1 - x₀) j₀ hj₀I hx1, Finset.sum_singleton] at hfc
            have hne0 : (Iset.filter fun i ↦ ρ i = x₀).Nonempty := by
              by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty.mp hmt, Finset.sum_empty,
                zero_add] at hfc
              exact hcIj₀ ((starRingEnd ℂ).injective (by simpa using hfc))
            rcases hne0 with ⟨j₁, hj₁⟩; rcases Finset.mem_filter.mp hj₁ with ⟨hj₁I, hj₁eq⟩
            rw [hsing x₀ j₁ hj₁I hj₁eq, Finset.sum_singleton] at hfc
            exact ⟨j₁, hj₁I, j₀, hj₀I, hj₁eq, hx1, hfc, fun h ↦ by
              rw [h, zero_add] at hfc; exact hcIj₀ ((starRingEnd ℂ).injective (by simpa using hfc))⟩
        rcases hex_mate with ⟨j₁, hj₁I, j₂, hj₂I, hρ₁, hρ₂, hsum0, hj₁ne⟩
        have hf' : foldCoeff Iset ρ cI' x₀ = (2 * (Real.pi : ℂ) * Complex.I) * cI j₁ := by
          dsimp only [foldCoeff]
          rw [hsing x₀ j₁ hj₁I hρ₁, hsing (1 - x₀) j₂ hj₂I hρ₂, Finset.sum_singleton,
            Finset.sum_singleton]
          have hst : starRingEnd ℂ (cI j₂) = -cI j₁ := eq_neg_of_add_eq_zero_right hsum0
          dsimp only [cI']; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, hst]
          rw [hρ₁, hρ₂]; push_cast; ring
        have hpos_term : 0 < 2 * ‖foldCoeff Iset ρ cI' x₀‖ ^ 2 := by
          rw [hf']
          have hne_coeff : (2 * (Real.pi : ℂ) * Complex.I) * cI j₁ ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
              (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hj₁ne
          positivity
        exact Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨x₀, hx₀, hpos_term⟩
      rcases trig_half_second_moment hS_bounds (foldCoeff Iset ρ cI') with ⟨B₂', hB₂'⟩
      let c_der : ℝ := Real.sqrt (S₂' / 2)
      have hc_pos : 0 < c_der := Real.sqrt_pos.mpr (half_pos hS2'_pos)
      have hc_sq : c_der ^ 2 = S₂' / 2 := Real.sq_sqrt (half_pos hS2'_pos).le
      let hstep : ℝ := c_der / (2 * C_dd); have hhstep : 0 < hstep := div_pos hc_pos (by positivity)
      let η : ℝ := c_der ^ 2 / (4 * C_dd)
      have hη : 0 < η := div_pos (sq_pos_of_pos hc_pos) (by positivity)
      refine ⟨η, hη, fun M ↦ ?_⟩
      let m₀ : ℕ := ⌈max (0 : ℝ) (M + hstep - θ)⌉₊ + 1
      have hex_m : ∃ m : ℕ, m₀ ≤ m ∧ c_der ≤ |H' (θ + (m : ℝ))| := by
        by_contra! hall
        let n_big : ℕ :=
          ⌈(2 * B₂' + 2 * (∑ m ∈ Finset.range m₀, H' (θ + (m : ℝ)) ^ 2) + 1) / S₂'⌉₊ + 1
        have hlb : ((m₀ + n_big : ℕ) : ℝ) * S₂' - B₂' ≤
            ∑ m ∈ Finset.range (m₀ + n_big), H' (θ + (m : ℝ)) ^ 2 := by
          have h := (abs_le.mp (hB₂' (m₀ + n_big))).1; simp_rw [hH'_int]; linarith
        have hub : ∑ m ∈ Finset.range (m₀ + n_big), H' (θ + (m : ℝ)) ^ 2 ≤
            (∑ m ∈ Finset.range m₀, H' (θ + (m : ℝ)) ^ 2) + (n_big : ℝ) * (S₂' / 2) := by
          rw [Finset.sum_range_add]
          have htail : ∑ m ∈ Finset.range n_big, H' (θ + ((m₀ + m : ℕ) : ℝ)) ^ 2 ≤
              (n_big : ℝ) * (S₂' / 2) :=
            calc ∑ m ∈ Finset.range n_big, H' (θ + ((m₀ + m : ℕ) : ℝ)) ^ 2
                ≤ ∑ _m ∈ Finset.range n_big, (S₂' / 2) := Finset.sum_le_sum fun m _ ↦ by
                    rw [← sq_abs, ← hc_sq]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hall (m₀ + m) (by omega)).le 2
              _ = (n_big : ℝ) * (S₂' / 2) := by simp
          linarith
        have hcontra_ineq := (div_lt_iff₀ hS2'_pos).mp (show
          (2 * B₂' + 2 * (∑ m ∈ Finset.range m₀, H' (θ + (m : ℝ)) ^ 2) + 1) / S₂' < (n_big : ℝ) by
          have := Nat.le_ceil
            ((2 * B₂' + 2 * (∑ m ∈ Finset.range m₀, H' (θ + (m : ℝ)) ^ 2) + 1) / S₂')
          dsimp [n_big]; push_cast; linarith)
        push_cast at hlb; nlinarith
      rcases hex_m with ⟨m, hm₀, hder⟩
      have hM_lt : M < θ + (m : ℝ) - hstep := by
        have := Nat.le_ceil (max (0 : ℝ) (M + hstep - θ))
        have := le_max_right (0 : ℝ) (M + hstep - θ)
        have h3 : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₀
        dsimp [m₀] at h3; push_cast at h3; linarith
      have ht_pos := taylor_order_two_bound hH_hd hH'_hd hH''_bdd (θ + (m : ℝ)) hstep
      have ht_neg := taylor_order_two_bound hH_hd hH'_hd hH''_bdd (θ + (m : ℝ)) (-hstep)
      rw [hH_zero m, sub_zero] at ht_pos ht_neg
      rw [show θ + (m : ℝ) + -hstep = θ + (m : ℝ) - hstep by ring, neg_sq] at ht_neg
      have hquad : C_dd * hstep ^ 2 = η := by dsimp only [hstep, η]; field_simp; ring
      have hlin : c_der * hstep = 2 * η := by dsimp only [hstep, η]; field_simp; ring
      rcases le_or_gt 0 (H' (θ + (m : ℝ))) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hder
        have := mul_le_mul_of_nonneg_right hder hhstep.le
        exact ⟨θ + (m : ℝ) + hstep, θ + (m : ℝ) - hstep, by linarith, hM_lt,
          by linarith [(abs_le.mp ht_pos).1], by linarith [(abs_le.mp ht_neg).2]⟩
      · rw [abs_of_neg hneg] at hder
        have := mul_le_mul_of_nonneg_right hder hhstep.le
        exact ⟨θ + (m : ℝ) - hstep, θ + (m : ℝ) + hstep, hM_lt, by linarith,
          by linarith [(abs_le.mp ht_neg).1], by linarith [(abs_le.mp ht_pos).2]⟩

end

end Papers.arxiv_2312_04454
