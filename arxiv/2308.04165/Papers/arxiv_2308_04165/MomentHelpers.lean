module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Chandrasekran, D. J. Prabhakaran,
   "Univalent Functions involving Generalized Hypergeometric Series", arXiv:2308.04165 (v1),
   https://arxiv.org/abs/2308.04165. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04165.EulerCoffeyIntegrals

/-!
# Shared Moment, Pochhammer, and Real-Coercion Helpers for `arxiv-2308.04165`

Common series expansions, non-vanishing and Pochhammer utilities, falling-factorial index-shift
summability lemmas, and real-imaginary projection helpers used by the Section 2 and Section 3
moment identities and inclusion theorems.

## Main declarations

* `seriesFourThree_eq_tsum_generalizedCoeff`, `seriesFourThree_one_eq_tsum_generalizedCoeff`,
  `seriesFiveFour_eq_tsum_generalizedCoeff`, `seriesFiveFour_one_eq_tsum_generalizedCoeff`.
* `add_natCast_ne_zero_of_re_pos`, `sub_natCast_add_natCast_ne_zero`,
  `ascPochhammer_eval_ne_zero_of_re_pos`, `ofReal_ascPochhammer_eval`.
* `ofReal_generalizedCoeff_four_three`, `ofReal_generalizedCoeff_five_four`,
  `im_tsum_ofReal`, `real_tsum_of_complex`.
* `summable_natCast_mul_of_succ_mul`, `summable_falling_two_of_succ_mul`,
  `summable_falling_three_of_succ_mul`, `summable_div_succ_of_div_succ`.
* `tsum_succ_mul_of_moments`, `tsum_succ_sq_mul_of_moments`, `tsum_succ_cube_mul_of_moments`.
* `summable_int_pow_mul_of_rpow`, `summable_int_pow_mul_of_rpow_complex`.

## Source correspondence

* `main.tex` (`arXiv:2308.04165v1`, `2023-08-08`), Sections 2.2
  (`L369-L417`, `\label{lem3eqn1}`) and 3.2 (`L856-L906`, `\label{chp5lem3eqn1}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_04165

open Complex Filter Finset Polynomial
open scoped Nat

/-- Expansion of `seriesFourThree a b c z` as a `tsum` of `Hypergeometric.generalizedCoeff`. -/
theorem seriesFourThree_eq_tsum_generalizedCoeff (a b c z : ℂ) :
    seriesFourThree a b c z =
      ∑' n : ℕ, Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] z n := by
  rw [seriesFourThree_eq, Hypergeometric.generalized_def]

/-- Expansion of `seriesFourThree a b c 1` as a `tsum` of `Hypergeometric.generalizedCoeff`. -/
theorem seriesFourThree_one_eq_tsum_generalizedCoeff (a b c : ℂ) :
    seriesFourThree a b c 1 =
      ∑' n : ℕ, Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n :=
  seriesFourThree_eq_tsum_generalizedCoeff a b c 1

/-- Expansion of `seriesFiveFour a b c z` as a `tsum` of `Hypergeometric.generalizedCoeff`. -/
theorem seriesFiveFour_eq_tsum_generalizedCoeff (a b c z : ℂ) :
    seriesFiveFour a b c z =
      ∑' n : ℕ, Hypergeometric.generalizedCoeff
        ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] z n := by
  rw [seriesFiveFour_eq, Hypergeometric.generalized_def]

/-- Expansion of `seriesFiveFour a b c 1` as a `tsum` of `Hypergeometric.generalizedCoeff`. -/
theorem seriesFiveFour_one_eq_tsum_generalizedCoeff (a b c : ℂ) :
    seriesFiveFour a b c 1 =
      ∑' n : ℕ, Hypergeometric.generalizedCoeff
        ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n :=
  seriesFiveFour_eq_tsum_generalizedCoeff a b c 1

/-- Adding a natural number to a complex number with positive real part is nonzero. -/
lemma add_natCast_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) (k : ℕ) : w + (k : ℂ) ≠ 0 := by
  intro h
  have hre : w.re + (k : ℝ) = 0 := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Subtracting `k < c.re` preserves non-resonance of `c - k + m`. -/
lemma sub_natCast_add_natCast_ne_zero {c : ℂ} {k : ℕ} (hk : (k : ℝ) < c.re) (m : ℕ) :
    (c - (k : ℂ)) + (m : ℂ) ≠ 0 :=
  add_natCast_ne_zero_of_re_pos (by simp only [sub_re, natCast_re]; linarith) m

/-- Ascending Pochhammer polynomials do not vanish at parameters with positive real part. -/
lemma ascPochhammer_eval_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    (ascPochhammer ℂ k).eval w ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, _, hj⟩
  exact add_natCast_ne_zero_of_re_pos hw j (by linear_combination hj)

/-- Commutativity of real-to-complex coercion with `(ascPochhammer _ n).eval`. -/
lemma ofReal_ascPochhammer_eval (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

/-- Real-to-complex cast of `₄F₃` `generalizedCoeff` at `1`. -/
lemma ofReal_generalizedCoeff_four_three (a b c : ℝ) (n : ℕ) :
    ((Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n : ℝ) : ℂ) =
      Hypergeometric.generalizedCoeff
        ![(a : ℂ), (b : ℂ) / 3, ((b : ℂ) + 1) / 3, ((b : ℂ) + 2) / 3]
        ![(c : ℂ) / 3, ((c : ℂ) + 1) / 3, ((c : ℂ) + 2) / 3] 1 n := by
  simp only [Hypergeometric.generalizedCoeff_four_three_mul_three, one_pow, mul_one,
    ofReal_div, ofReal_mul, ofReal_ascPochhammer_eval, ofReal_natCast]

/-- Real-to-complex cast of `₅F₄` `generalizedCoeff` at `1`. -/
lemma ofReal_generalizedCoeff_five_four (a b c : ℝ) (n : ℕ) :
    ((Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n : ℝ) : ℂ) =
      Hypergeometric.generalizedCoeff
        ![(a : ℂ), (b : ℂ) / 4, ((b : ℂ) + 1) / 4, ((b : ℂ) + 2) / 4, ((b : ℂ) + 3) / 4]
        ![(c : ℂ) / 4, ((c : ℂ) + 1) / 4, ((c : ℂ) + 2) / 4, ((c : ℂ) + 3) / 4] 1 n := by
  simp only [Hypergeometric.generalizedCoeff_five_four_mul_four, one_pow, mul_one,
    ofReal_div, ofReal_mul, ofReal_ascPochhammer_eval, ofReal_natCast]

/-- Imaginary part of a `tsum` of coerced real terms vanishes unconditionally. -/
lemma im_tsum_ofReal (f : ℕ → ℝ) : (∑' n : ℕ, (f n : ℂ)).im = 0 := by
  by_cases hf : Summable f
  · have h : ((∑' n : ℕ, f n : ℝ) : ℂ) = ∑' n : ℕ, (f n : ℂ) := Complex.ofRealCLM.map_tsum hf
    rw [← h, ofReal_im]
  · have hnc : ¬ Summable (fun n : ℕ ↦ (f n : ℂ)) := fun hc ↦
      hf ((Complex.reCLM.summable hc).congr fun n ↦ by simp)
    rw [tsum_eq_zero_of_not_summable hnc, zero_im]

/-- Extracts a real `tsum` identity from a summable complex `tsum` equality. -/
lemma real_tsum_of_complex {f : ℕ → ℝ} {R : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (f n : ℂ))) (heq : (∑' n : ℕ, (f n : ℂ)) = R) :
    (∑' n : ℕ, f n) = R.re := by
  have hmap := Complex.reCLM.map_tsum hsum
  simp only [reCLM_apply, ofReal_re] at hmap
  rw [← hmap, heq]

/-- First falling-moment summability and sum from `(n + 1) * f (n + 1) = C * g n`. -/
lemma summable_natCast_mul_of_succ_mul {f g : ℕ → ℂ} {C : ℂ}
    (hshift : ∀ n : ℕ, ((n : ℂ) + 1) * f (n + 1) = C * g n) (hg : Summable g) :
    Summable (fun n : ℕ ↦ (n : ℂ) * f n) ∧
      ∑' n : ℕ, (n : ℂ) * f n = C * ∑' n : ℕ, g n := by
  have hstep : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * f (n + 1)) = fun n : ℕ ↦ C * g n := by
    ext n; rw [Nat.cast_add, Nat.cast_one, hshift n]
  have hs : Summable (fun n : ℕ ↦ (n : ℂ) * f n) :=
    (summable_nat_add_iff 1).mp (by rw [hstep]; exact hg.mul_left C)
  refine ⟨hs, ?_⟩
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add, hstep, tsum_mul_left]

/-- Second falling-moment summability and sum from `(n + 1) * f (n + 1) = C * g n`. -/
lemma summable_falling_two_of_succ_mul {f g : ℕ → ℂ} {C : ℂ}
    (hshift : ∀ n : ℕ, ((n : ℂ) + 1) * f (n + 1) = C * g n)
    (hg : Summable (fun n : ℕ ↦ (n : ℂ) * g n)) :
    Summable (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) * f n) ∧
      ∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) * f n = C * ∑' n : ℕ, (n : ℂ) * g n := by
  have hstep : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) - 1) * f (n + 1)) =
      fun n : ℕ ↦ C * ((n : ℂ) * g n) := by
    ext n
    have h1 : (((n + 1 : ℕ) : ℂ) - 1) = (n : ℂ) := by push_cast; ring
    rw [h1, mul_right_comm, Nat.cast_add, Nat.cast_one, hshift n]; ring
  have hs : Summable (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) * f n) :=
    (summable_nat_add_iff 1).mp (by rw [hstep]; exact hg.mul_left C)
  refine ⟨hs, ?_⟩
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_mul, zero_add, hstep, tsum_mul_left]

/-- Third falling-moment summability and sum from `(n + 1) * f (n + 1) = C * g n`. -/
lemma summable_falling_three_of_succ_mul {f g : ℕ → ℂ} {C : ℂ}
    (hshift : ∀ n : ℕ, ((n : ℂ) + 1) * f (n + 1) = C * g n)
    (hg : Summable (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) * g n)) :
    Summable (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * f n) ∧
      ∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * f n =
        C * ∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) * g n := by
  have hstep : (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) - 1) * (((n + 1 : ℕ) : ℂ) - 2) * f (n + 1)) =
      fun n : ℕ ↦ C * ((n : ℂ) * ((n : ℂ) - 1) * g n) := by
    ext n
    have h1 : (((n + 1 : ℕ) : ℂ) - 1) = (n : ℂ) := by push_cast; ring
    have h2 : (((n + 1 : ℕ) : ℂ) - 2) = (n : ℂ) - 1 := by push_cast; ring
    rw [h1, h2, Nat.cast_add, Nat.cast_one,
      show ((n : ℂ) + 1) * (n : ℂ) * ((n : ℂ) - 1) * f (n + 1) =
        (n : ℂ) * ((n : ℂ) - 1) * (((n : ℂ) + 1) * f (n + 1)) by ring, hshift n]; ring
  have hs : Summable (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * f n) :=
    (summable_nat_add_iff 1).mp (by rw [hstep]; exact hg.mul_left C)
  refine ⟨hs, ?_⟩
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_mul, zero_mul, zero_add, hstep,
    tsum_mul_left]

/-- Inverse first-moment summability and evaluation from `f n / (n + 1) = C * g (n + 1)`. -/
lemma summable_div_succ_of_div_succ {f g : ℕ → ℂ} {C : ℂ}
    (hdiv : ∀ n : ℕ, f n / ((n : ℂ) + 1) = C * g (n + 1)) (hg : Summable g)
    (hg0 : g 0 = 1) :
    Summable (fun n : ℕ ↦ f n / ((n : ℂ) + 1)) ∧
      ∑' n : ℕ, f n / ((n : ℂ) + 1) = C * ((∑' n : ℕ, g n) - 1) := by
  have hstep : (fun n : ℕ ↦ f n / ((n : ℂ) + 1)) = fun n : ℕ ↦ C * g (n + 1) := funext hdiv
  have hs : Summable (fun n : ℕ ↦ f n / ((n : ℂ) + 1)) := by
    rw [hstep]; exact ((summable_nat_add_iff 1).mpr hg).mul_left C
  refine ⟨hs, ?_⟩
  rw [hstep, tsum_mul_left, hg.tsum_eq_zero_add, hg0]; ring

/-- Linear expansion of `∑' n, (n + 1) * f n` into falling-factorial moments. -/
lemma tsum_succ_mul_of_moments {f : ℕ → ℂ} (h0 : Summable f)
    (h1 : Summable (fun n : ℕ ↦ (n : ℂ) * f n)) :
    (∑' n : ℕ, ((n : ℂ) + 1) * f n) = (∑' n : ℕ, (n : ℂ) * f n) + ∑' n : ℕ, f n := by
  have h_eq : (fun n : ℕ ↦ ((n : ℂ) + 1) * f n) = fun n : ℕ ↦ (n : ℂ) * f n + f n :=
    funext fun n ↦ by ring
  rw [h_eq, h1.tsum_add h0]

/-- Quadratic expansion of `∑' n, (n + 1)^2 * f n` into falling-factorial moments. -/
lemma tsum_succ_sq_mul_of_moments {f : ℕ → ℂ} (h0 : Summable f)
    (h1 : Summable (fun n : ℕ ↦ (n : ℂ) * f n))
    (h2 : Summable (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) * f n)) :
    (∑' n : ℕ, ((n : ℂ) + 1) ^ 2 * f n) =
      (∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) * f n) +
        3 * (∑' n : ℕ, (n : ℂ) * f n) + ∑' n : ℕ, f n := by
  have h_eq : (fun n : ℕ ↦ ((n : ℂ) + 1) ^ 2 * f n) =
      fun n : ℕ ↦ ((n : ℂ) * ((n : ℂ) - 1) * f n + 3 * ((n : ℂ) * f n)) + f n :=
    funext fun n ↦ by ring
  rw [h_eq, (h2.add (h1.mul_left 3)).tsum_add h0, h2.tsum_add (h1.mul_left 3),
    tsum_mul_left]

/-- Cubic expansion of `∑' n, (n + 1)^3 * f n` into falling-factorial moments. -/
lemma tsum_succ_cube_mul_of_moments {f : ℕ → ℂ} (h0 : Summable f)
    (h1 : Summable (fun n : ℕ ↦ (n : ℂ) * f n))
    (h2 : Summable (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) * f n))
    (h3 : Summable (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * f n)) :
    (∑' n : ℕ, ((n : ℂ) + 1) ^ 3 * f n) =
      (∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * f n) +
        6 * (∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) * f n) +
        7 * (∑' n : ℕ, (n : ℂ) * f n) + ∑' n : ℕ, f n := by
  have h_eq : (fun n : ℕ ↦ ((n : ℂ) + 1) ^ 3 * f n) = fun n : ℕ ↦
      (((n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * f n +
        6 * ((n : ℂ) * ((n : ℂ) - 1) * f n)) + 7 * ((n : ℂ) * f n)) + f n :=
    funext fun n ↦ by ring
  rw [h_eq, ((h3.add (h2.mul_left 6)).add (h1.mul_left 7)).tsum_add h0,
    (h3.add (h2.mul_left 6)).tsum_add (h1.mul_left 7), h3.tsum_add (h2.mul_left 6),
    tsum_mul_left, tsum_mul_left]

/-- Converts `rpow`-weighted norm summability into integer-power real summability. -/
lemma summable_int_pow_mul_of_rpow {f : ℕ → ℝ} (k : ℤ)
    (hf : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (k : ℝ) * ‖f n‖)) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * f n) := by
  refine Summable.of_norm (hf.congr fun n ↦ ?_)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rw [norm_mul, norm_zpow, Real.norm_of_nonneg hn.le, ← Real.rpow_intCast]

/-- Converts `rpow`-weighted norm summability into integer-power complex summability. -/
lemma summable_int_pow_mul_of_rpow_complex {f : ℕ → ℂ} (k : ℤ)
    (hf : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (k : ℝ) * ‖f n‖)) :
    Summable (fun n : ℕ ↦ (((n : ℂ) + 1) ^ k) * f n) := by
  refine Summable.of_norm (hf.congr fun n ↦ ?_)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rw [norm_mul, norm_zpow, show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg hn.le, ← Real.rpow_intCast]

end Papers.arxiv_2308_04165

end
