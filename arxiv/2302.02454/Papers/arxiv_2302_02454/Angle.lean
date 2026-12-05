module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongkang Ni, Haoya Li, Lexing Ying, "On
   low-depth algorithms for quantum phase estimation", arXiv:2302.02454,
   https://arxiv.org/abs/2302.02454, DOI: https://doi.org/10.22331/q-2023-11-06-1165. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angle Distance Modulo 2π and Iterative Phase Pruning

This module formalizes the modulo-$2\pi$ angular distance `|θ|_{2π}` from Section 2 of
Ni–Li–Ying (`arXiv:2302.02454`), the geometric disk-to-angle lemma underlying Lemmas 1 and 3,
and the deterministic iterative pruning loop shared by Algorithms 1 and 2.

## Main definitions

* `Papers.arxiv_2302_02454.angleNorm`: the minimum distance of a real angle to `0` modulo `2π`,
  implemented via the canonical norm on `Real.Angle` (`AddCircle (2 * π)`).
* `Papers.arxiv_2302_02454.candidate`: the `k`-th candidate phase `(2kπ + arg Z_j) / 2^j`
  in the candidate set `S_j`.
* `Papers.arxiv_2302_02454.pruningStep`: one iteration choosing `θ_j ∈ S_j` minimizing
  `angleNorm (θ - θ_{j-1})`.
* `Papers.arxiv_2302_02454.pruningLoop`: the full `j = 0, …, J` deterministic post-processing
  loop of Algorithms 1 and 2.

## Main results

* `Papers.arxiv_2302_02454.angleNorm_eq_pi_sub_abs_mod`: verifies equivalence with the paper's
  formula `π - |(θ mod 2π) - π|`.
* `Papers.arxiv_2302_02454.ne_zero_and_angleNorm_sub_arg_lt`: geometric disk-to-angle bound
  showing that `‖z - p e^{iφ}‖ < p sin θ` implies `z ≠ 0` and `|φ - arg z|_{2π} < θ`.
* `Papers.arxiv_2302_02454.pruningStep_unique_min`: under the inductive angle bounds, the
  candidate nearest to `θ_{j-1}` is unique and achieves half the previous angular error.
* `Papers.arxiv_2302_02454.pruningLoop_accuracy`: deterministic inductive accuracy guarantee
  `|θ_J - λ₀|_{2π} < π ξ / (3 · 2^J)` for `0 < ξ ≤ 1`.
-/

public section

namespace Papers.arxiv_2302_02454

open Real

/-- Minimum distance of an angle `θ : ℝ` to `0` modulo `2π`, denoted `|θ|_{2π}` in Section 2 of
`arXiv:2302.02454`. Defined canonically as the norm of `(θ : Real.Angle)` on
`AddCircle (2 * π)`. -/
noncomputable def angleNorm (θ : ℝ) : ℝ :=
  ‖(θ : Real.Angle)‖

/-- `angleNorm θ` is always nonnegative. -/
theorem angleNorm_nonneg (θ : ℝ) : 0 ≤ angleNorm θ :=
  norm_nonneg _

/-- `angleNorm θ` is bounded above by `π`. -/
theorem angleNorm_le_pi (θ : ℝ) : angleNorm θ ≤ π := by
  have h := AddCircle.norm_le_half_period (p := 2 * π) (x := (θ : Real.Angle))
    (ne_of_gt two_pi_pos)
  rw [abs_of_pos two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero] at h
  exact h

/-- `angleNorm 0 = 0`. -/
@[simp]
theorem angleNorm_zero : angleNorm 0 = 0 := by
  simp [angleNorm]

/-- `angleNorm` is even: `|-θ|_{2π} = |θ|_{2π}`. -/
@[simp]
theorem angleNorm_neg (θ : ℝ) : angleNorm (-θ) = angleNorm θ := by
  simp [angleNorm]

/-- Symmetry of angular distance: `|a - b|_{2π} = |b - a|_{2π}`. -/
theorem angleNorm_sub_comm (a b : ℝ) : angleNorm (a - b) = angleNorm (b - a) := by
  rw [← neg_sub b a, angleNorm_neg]

/-- Periodicity of `angleNorm` by integer multiples of `2π`. -/
theorem angleNorm_add_two_pi_mul_int (θ : ℝ) (k : ℤ) :
    angleNorm (θ + 2 * π * k) = angleNorm θ := by
  have hcoe : ((θ + 2 * π * k : ℝ) : Real.Angle) = (θ : Real.Angle) := by
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    exact ⟨k, by ring⟩
  simp [angleNorm, hcoe]

/-- Periodicity of `angleNorm` under subtracting integer multiples of `2π`. -/
theorem angleNorm_sub_two_pi_mul_int (θ : ℝ) (k : ℤ) :
    angleNorm (θ - 2 * π * k) = angleNorm θ := by
  simpa [sub_eq_add_neg, mul_neg] using angleNorm_add_two_pi_mul_int θ (-k)

/-- Subadditivity of `angleNorm`. -/
theorem angleNorm_add_le (θ₁ θ₂ : ℝ) : angleNorm (θ₁ + θ₂) ≤ angleNorm θ₁ + angleNorm θ₂ := by
  simpa [angleNorm, Real.Angle.coe_add] using
    norm_add_le (θ₁ : Real.Angle) (θ₂ : Real.Angle)

/-- Triangle inequality for angular distance. -/
theorem angleNorm_sub_le_add (a b c : ℝ) :
    angleNorm (a - c) ≤ angleNorm (a - b) + angleNorm (b - c) := by
  have h : a - c = (a - b) + (b - c) := by ring
  rw [h]
  exact angleNorm_add_le (a - b) (b - c)

/-- When `|θ| ≤ π`, `angleNorm θ = |θ|`. -/
theorem angleNorm_eq_abs_of_abs_le_pi {θ : ℝ} (hθ : |θ| ≤ π) : angleNorm θ = |θ| := by
  have h := (AddCircle.norm_coe_eq_abs_iff (p := 2 * π) (x := θ) (ne_of_gt two_pi_pos)).mpr
  rw [abs_of_pos two_pi_pos] at h
  exact h (by linarith)

/-- `angleNorm θ ≤ |θ|` for every real angle `θ`. -/
theorem angleNorm_le_abs (θ : ℝ) : angleNorm θ ≤ |θ| := by
  by_cases hθ : |θ| ≤ π
  · rw [angleNorm_eq_abs_of_abs_le_pi hθ]
  · linarith [angleNorm_le_pi θ]

/-- Equivalence between `angleNorm θ` and the paper's explicit formula
`π - |(θ mod 2π) - π|` (Section 2 of `arXiv:2302.02454`). -/
theorem angleNorm_eq_pi_sub_abs_mod (θ : ℝ) :
    angleNorm θ = π - |(θ - 2 * π * ↑⌊θ / (2 * π)⌋) - π| := by
  set k : ℤ := ⌊θ / (2 * π)⌋
  set r : ℝ := θ - 2 * π * k
  have h2pi : (0 : ℝ) < 2 * π := two_pi_pos
  have hk_le : (k : ℝ) ≤ θ / (2 * π) := Int.floor_le (θ / (2 * π))
  have hk_lt : θ / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one (θ / (2 * π))
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ h2pi).mp hk_le
    linarith
  have hr2pi : r < 2 * π := by
    have := (div_lt_iff₀ h2pi).mp hk_lt
    linarith
  have hper : angleNorm θ = angleNorm r := (angleNorm_sub_two_pi_mul_int θ k).symm
  rw [hper]
  by_cases hrpi : r ≤ π
  · rw [angleNorm_eq_abs_of_abs_le_pi (by rw [abs_of_nonneg hr0]; exact hrpi),
      abs_of_nonneg hr0, abs_of_nonpos (by linarith)]
    ring
  · push Not at hrpi
    have hshift : angleNorm r = angleNorm (r - 2 * π) := by
      simpa using (angleNorm_sub_two_pi_mul_int r 1).symm
    have habs : |r - 2 * π| ≤ π := by
      rw [abs_of_neg (by linarith)]
      linarith
    rw [hshift, angleNorm_eq_abs_of_abs_le_pi habs,
      abs_of_neg (by linarith), abs_of_pos (by linarith)]
    ring

/-- Characterization of `angleNorm θ < r`: there is an integer multiple of `2π` within `r` of
`θ`. -/
theorem angleNorm_lt_iff {θ r : ℝ} :
    angleNorm θ < r ↔ ∃ k : ℤ, |θ - 2 * π * k| < r := by
  constructor
  · intro h
    have hnorm : angleNorm θ = |θ - (round ((2 * π)⁻¹ * θ) : ℝ) * (2 * π)| :=
      AddCircle.norm_eq (p := 2 * π) (x := θ)
    rw [hnorm] at h
    refine ⟨round ((2 * π)⁻¹ * θ), ?_⟩
    have heq : θ - 2 * π * (round ((2 * π)⁻¹ * θ) : ℝ) =
        θ - (round ((2 * π)⁻¹ * θ) : ℝ) * (2 * π) := by ring
    rwa [heq]
  · rintro ⟨k, hk⟩
    calc
      angleNorm θ = angleNorm (θ - 2 * π * k) := (angleNorm_sub_two_pi_mul_int θ k).symm
      _ ≤ |θ - 2 * π * k| := angleNorm_le_abs _
      _ < r := hk

/-- Open-interval modulo `2π` characterization matching equations `(3)`, `(6)`, `(8)`, `(11)` of
`arXiv:2302.02454`. -/
theorem angleNorm_sub_lt_iff_mem_Ioo_mod {x a r : ℝ} :
    angleNorm (x - a) < r ↔ ∃ k : ℤ, x - 2 * π * k ∈ Set.Ioo (a - r) (a + r) := by
  rw [angleNorm_lt_iff]
  refine exists_congr fun k ↦ ?_
  rw [Set.mem_Ioo, abs_lt]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Distinct `n`-th roots of unity on the circle are separated in `angleNorm` by at least
`2π / n`. -/
theorem angleNorm_two_pi_div_ge {n : ℕ} (hn : 0 < n) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    2 * π / n ≤ angleNorm (2 * π * ((k₁ : ℝ) - (k₂ : ℝ)) / n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← not_lt, angleNorm_lt_iff]
  rintro ⟨m, hm⟩
  have hdiv : 2 * π * ((k₁ : ℝ) - (k₂ : ℝ)) / n - 2 * π * m =
      (2 * π / n) * (((k₁ : ℤ) - (k₂ : ℤ) - m * (n : ℤ) : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [hdiv, abs_mul, abs_of_pos (div_pos two_pi_pos hnR)] at hm
  have hint_lt : (|((k₁ : ℤ) - (k₂ : ℤ) - m * (n : ℤ))| : ℝ) < 1 := by
    have hpos : (0 : ℝ) < 2 * π / n := div_pos two_pi_pos hnR
    have hcast : (|((k₁ : ℤ) - (k₂ : ℤ) - m * (n : ℤ))| : ℝ) =
        |(((k₁ : ℤ) - (k₂ : ℤ) - m * (n : ℤ) : ℤ) : ℝ)| := by simp
    rw [hcast]
    nlinarith
  have hint_zero : (k₁ : ℤ) - (k₂ : ℤ) - m * (n : ℤ) = 0 := by
    have hlt1 : |((k₁ : ℤ) - (k₂ : ℤ) - m * (n : ℤ))| < 1 := by exact_mod_cast hint_lt
    have hnn : 0 ≤ |((k₁ : ℤ) - (k₂ : ℤ) - m * (n : ℤ))| := abs_nonneg _
    exact abs_eq_zero.mp (by omega)
  have hdiff : (k₁ : ℤ) - (k₂ : ℤ) = m * (n : ℤ) := by linarith
  have hk1 : (k₁ : ℤ) < n := Int.ofNat_lt.mpr k₁.isLt
  have hk2 : (k₂ : ℤ) < n := Int.ofNat_lt.mpr k₂.isLt
  have hm0 : m = 0 := by
    by_contra hmne
    have habs : (1 : ℤ) ≤ |m| := Int.one_le_abs hmne
    have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    have hmul : (n : ℤ) ≤ |m * (n : ℤ)| := by
      rw [abs_mul, abs_of_pos hnZ]
      nlinarith
    have hbound : |(k₁ : ℤ) - (k₂ : ℤ)| < n := by
      rw [abs_lt]
      omega
    rw [hdiff] at hbound
    omega
  rw [hm0, zero_mul] at hdiff
  exact hne (Fin.ext (by omega))

/-- Core geometric disk-to-angle lemma used in both Lemma 1 (`θ = π/3`) and Lemma 3
(`θ = π ξ / 3`): if `z ∈ ℂ` lies inside the open ball of radius `p sin θ` around `p e^{iφ}`
with `p > 0` and `0 < θ ≤ π / 2`, then `z ≠ 0` and `|φ - arg z|_{2π} < θ`. -/
theorem ne_zero_and_angleNorm_sub_arg_lt {p θ φ : ℝ} {z : ℂ}
    (hp : 0 < p) (hθ0 : 0 < θ) (hθpi : θ ≤ π / 2)
    (hz : ‖z - (p : ℂ) * Complex.exp (Complex.I * φ)‖ < p * sin θ) :
    z ≠ 0 ∧ angleNorm (φ - Complex.arg z) < θ := by
  set e : ℂ := Complex.exp (Complex.I * φ)
  set w : ℂ := z * Complex.exp (-(Complex.I * φ))
  have he_inv_norm : ‖Complex.exp (-(Complex.I * φ))‖ = 1 := by
    have : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]
    exact Complex.norm_exp_ofReal_mul_I (-φ)
  have hw_sub : ‖w - (p : ℂ)‖ = ‖z - (p : ℂ) * e‖ := by
    have hfact : w - (p : ℂ) = (z - (p : ℂ) * e) * Complex.exp (-(Complex.I * φ)) := by
      have hmul : e * Complex.exp (-(Complex.I * φ)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      calc
        w - (p : ℂ) = z * Complex.exp (-(Complex.I * φ)) - (p : ℂ) * 1 := by simp [w]
        _ = z * Complex.exp (-(Complex.I * φ)) -
            (p : ℂ) * (e * Complex.exp (-(Complex.I * φ))) := by rw [hmul]
        _ = (z - (p : ℂ) * e) * Complex.exp (-(Complex.I * φ)) := by ring
    rw [hfact, norm_mul, he_inv_norm, mul_one]
  have hw_lt : ‖w - (p : ℂ)‖ < p * sin θ := by rwa [hw_sub]
  have hsin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have hsin_le : sin θ ≤ 1 := sin_le_one θ
  have hw_re_pos : 0 < w.re := by
    have hre : |w.re - p| ≤ ‖w - (p : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (w - (p : ℂ))
    have hlt : |w.re - p| < p := lt_of_le_of_lt hre (lt_of_lt_of_le hw_lt (by nlinarith))
    linarith [(abs_lt.mp hlt).1]
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0] at hw_re_pos
    simp at hw_re_pos
  have hz_ne : z ≠ 0 := by
    intro h0
    apply hw_ne
    simp [w, h0]
  have hnorm_sq : (w.re - p) ^ 2 + w.im ^ 2 < (p * sin θ) ^ 2 := by
    have hsq : ‖w - (p : ℂ)‖ ^ 2 < (p * sin θ) ^ 2 :=
      pow_lt_pow_left₀ hw_lt (norm_nonneg _) two_ne_zero
    have hcsq : ‖w - (p : ℂ)‖ ^ 2 = (w.re - p) ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    linarith
  have hcos_nonneg : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθpi⟩
  have hsin_sq_add : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  have him_lt : w.im ^ 2 < ‖w‖ ^ 2 * sin θ ^ 2 := by
    have hwsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rw [hwsq]
    by_cases hcos0 : cos θ = 0
    · have hsin1 : sin θ ^ 2 = 1 := by nlinarith
      rw [hsin1, mul_one]
      nlinarith [sq_pos_of_pos hw_re_pos]
    · have hcos_pos : 0 < cos θ := lt_of_le_of_ne hcos_nonneg (Ne.symm hcos0)
      have hkey : w.re ^ 2 * sin θ ^ 2 - w.im ^ 2 * cos θ ^ 2 =
          (w.re - p * cos θ ^ 2) ^ 2 +
            cos θ ^ 2 * ((p * sin θ) ^ 2 - ((w.re - p) ^ 2 + w.im ^ 2)) := by
        have hcs : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith [hsin_sq_add]
        rw [hcs]
        ring
      have hpos_rhs : 0 < (w.re - p * cos θ ^ 2) ^ 2 +
          cos θ ^ 2 * ((p * sin θ) ^ 2 - ((w.re - p) ^ 2 + w.im ^ 2)) := by
        have h1 : 0 ≤ (w.re - p * cos θ ^ 2) ^ 2 := sq_nonneg _
        have h2 : 0 < cos θ ^ 2 * ((p * sin θ) ^ 2 - ((w.re - p) ^ 2 + w.im ^ 2)) :=
          mul_pos (sq_pos_of_pos hcos_pos) (by linarith)
        linarith
      have hstrict : w.im ^ 2 * cos θ ^ 2 < w.re ^ 2 * sin θ ^ 2 := by linarith
      nlinarith [hsin_sq_add, hstrict]
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have habs_sin_lt : |sin (Complex.arg w)| < sin θ := by
    rw [Complex.sin_arg, abs_div, abs_of_pos hw_norm_pos, div_lt_iff₀ hw_norm_pos]
    have hsq : |w.im| ^ 2 < (sin θ * ‖w‖) ^ 2 := by
      rw [sq_abs]
      nlinarith
    have hle_lhs : 0 ≤ |w.im| := abs_nonneg _
    have hle_rhs : 0 ≤ sin θ * ‖w‖ := mul_nonneg (le_of_lt hsin_pos) (le_of_lt hw_norm_pos)
    nlinarith
  have harg_half : |Complex.arg w| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)
  have harg_lt : |Complex.arg w| < θ := by
    have hsin_abs : sin |Complex.arg w| = |sin (Complex.arg w)| := by
      rcases le_or_gt 0 (Complex.arg w) with hge | hlt
      · have hle_pi : Complex.arg w ≤ π := by linarith [(abs_lt.mp harg_half).2, pi_pos]
        rw [abs_of_nonneg hge,
          abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hge hle_pi)]
      · have hneg_lt_pi : -Complex.arg w < π := by linarith [(abs_lt.mp harg_half).1, pi_pos]
        have hsin_neg : sin (Complex.arg w) < 0 := by
          have h := sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) hneg_lt_pi
          rw [sin_neg] at h
          linarith
        rw [abs_of_neg hlt, sin_neg, abs_of_neg hsin_neg]
    rw [← hsin_abs] at habs_sin_lt
    exact (Real.strictMonoOn_sin.lt_iff_lt
      ⟨by linarith [abs_nonneg (Complex.arg w), pi_pos], le_of_lt harg_half⟩
      ⟨by linarith [pi_pos], hθpi⟩).mp habs_sin_lt
  have harg_coe :
      (Complex.arg w : Real.Angle) = (Complex.arg z : Real.Angle) - (φ : Real.Angle) := by
    have hexp_ne : Complex.exp (-(Complex.I * φ)) ≠ 0 := Complex.exp_ne_zero _
    rw [show w = z * Complex.exp (-(Complex.I * φ)) from rfl,
      Complex.arg_mul_coe_angle hz_ne hexp_ne]
    have harg_exp :
        (Complex.arg (Complex.exp (-(Complex.I * φ))) : Real.Angle) = -(φ : Real.Angle) := by
      have h1 : Complex.exp (-(Complex.I * (φ : ℂ))) =
          (Real.Angle.cos (-(φ : Real.Angle)) : ℂ) +
            (Real.Angle.sin (-(φ : Real.Angle)) : ℂ) * Complex.I := by
        rw [show -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
        simp [Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [h1]
      exact Complex.arg_cos_add_sin_mul_I_coe_angle (-(φ : Real.Angle))
    rw [harg_exp, sub_eq_add_neg]
  refine ⟨hz_ne, ?_⟩
  have hnorm_eq : angleNorm (φ - Complex.arg z) = angleNorm (Complex.arg w) := by
    rw [angleNorm, angleNorm, Real.Angle.coe_sub, ← neg_sub (Complex.arg z : Real.Angle) φ,
      norm_neg, harg_coe]
  rw [hnorm_eq, angleNorm_eq_abs_of_abs_le_pi (by linarith [pi_pos])]
  exact harg_lt

/-- The `k`-th candidate phase `(2kπ + arg Z_j) / 2^j` in the candidate set `S_j` of
Algorithms 1 and 2 (`arXiv:2302.02454`, lines 174 and 276). -/
noncomputable def candidate (j : ℕ) (z : ℂ) (k : Fin (2 ^ j)) : ℝ :=
  (2 * (k : ℝ) * π + Complex.arg z) / (2 : ℝ) ^ j

/-- Index `k ∈ {0, …, 2^j - 1}` minimizing `|candidate j z k - θPrev|_{2π}`. -/
noncomputable def pruningIndex (j : ℕ) (z : ℂ) (θPrev : ℝ) : Fin (2 ^ j) :=
  Classical.choose
    ((Finset.univ : Finset (Fin (2 ^ j))).exists_min_image
      (fun k ↦ angleNorm (candidate j z k - θPrev))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, pow_pos (by decide) j⟩⟩))

/-- One step of the iterative phase pruning in Algorithms 1 and 2: select
`θ_j = argmin_{θ ∈ S_j} |θ - θ_{j-1}|_{2π}`. -/
noncomputable def pruningStep (j : ℕ) (z : ℂ) (θPrev : ℝ) : ℝ :=
  candidate j z (pruningIndex j z θPrev)

/-- `pruningStep j z θPrev` attains the minimum angular distance to `θPrev` over `S_j`. -/
theorem pruningStep_le (j : ℕ) (z : ℂ) (θPrev : ℝ) (k : Fin (2 ^ j)) :
    angleNorm (pruningStep j z θPrev - θPrev) ≤ angleNorm (candidate j z k - θPrev) :=
  (Classical.choose_spec
    ((Finset.univ : Finset (Fin (2 ^ j))).exists_min_image
      (fun k ↦ angleNorm (candidate j z k - θPrev))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, pow_pos (by decide) j⟩⟩))).2 k (Finset.mem_univ k)

/-- At level `j = 0`, `S_0 = {arg Z_0}` is a singleton, so `pruningStep 0 z θPrev = arg z`. -/
@[simp]
theorem pruningStep_zero (z : ℂ) (θPrev : ℝ) : pruningStep 0 z θPrev = Complex.arg z := by
  have hk : pruningIndex 0 z θPrev = ⟨0, by decide⟩ :=
    Fin.ext (Nat.lt_one_iff.mp (pruningIndex 0 z θPrev).isLt)
  simp [pruningStep, candidate, hk]

/-- Existence of a candidate `kStar ∈ Fin (2^j)` within `r / 2^j` of `lam₀` whenever
`|2^j lam₀ - arg z|_{2π} < r`. -/
private theorem exists_candidate_angleNorm_lt {j : ℕ} {z : ℂ} {lam₀ r : ℝ}
    (hz : angleNorm ((2 : ℝ) ^ j * lam₀ - Complex.arg z) < r) :
    ∃ kStar : Fin (2 ^ j), angleNorm (candidate j z kStar - lam₀) < r / (2 : ℝ) ^ j := by
  obtain ⟨m, hm⟩ := angleNorm_lt_iff.mp hz
  set N : ℕ := 2 ^ j
  have hNpos : 0 < N := pow_pos (by decide) j
  have hNposZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hNpos
  have hNposR : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  set kNat : ℕ := (m % (N : ℤ)).toNat
  have hmod_nonneg : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (ne_of_gt hNposZ)
  have hmod_lt : m % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos m hNposZ
  have hkLt : kNat < N := by omega
  refine ⟨⟨kNat, hkLt⟩, ?_⟩
  set q : ℤ := m / (N : ℤ)
  have hdiv_mod : m = (N : ℤ) * q + (kNat : ℤ) := by
    have := Int.mul_ediv_add_emod m (N : ℤ)
    have htoNat : (kNat : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    rw [htoNat]
    linarith
  rw [angleNorm_lt_iff]
  refine ⟨-q, ?_⟩
  have hdiff : candidate j z ⟨kNat, hkLt⟩ - lam₀ - 2 * π * ((-q : ℤ) : ℝ) =
      -((2 : ℝ) ^ j * lam₀ - Complex.arg z - 2 * π * m) / (2 : ℝ) ^ j := by
    have hmR : (m : ℝ) = (2 : ℝ) ^ j * (q : ℝ) + (kNat : ℝ) := by
      have hcast : (m : ℝ) = ((N : ℤ) * q + (kNat : ℤ) : ℤ) := by exact_mod_cast hdiv_mod
      push_cast [N] at hcast
      exact hcast
    unfold candidate
    rw [hmR]
    push_cast
    field_simp
    ring
  rw [hdiff, abs_div, abs_neg, abs_of_pos hNposR]
  exact div_lt_div_of_pos_right hm hNposR

/-- Uniqueness of the nearest candidate and inductive accuracy of a single pruning step
(key inductive step in the proofs of Theorems 2 and 5 of `arXiv:2302.02454`). -/
theorem pruningStep_unique_min {j : ℕ} (hj : 1 ≤ j) {z : ℂ} {θPrev lam₀ ξ : ℝ}
    (hξ_hi : ξ ≤ 1)
    (hprev : angleNorm (θPrev - lam₀) < π * ξ / (3 * (2 : ℝ) ^ (j - 1)))
    (hz : angleNorm ((2 : ℝ) ^ j * lam₀ - Complex.arg z) < π * ξ / 3) :
    ∃ kStar : Fin (2 ^ j),
      angleNorm (candidate j z kStar - lam₀) < π * ξ / (3 * (2 : ℝ) ^ j) ∧
      (∀ k : Fin (2 ^ j), k ≠ kStar →
        angleNorm (candidate j z kStar - θPrev) < angleNorm (candidate j z k - θPrev)) ∧
      pruningIndex j z θPrev = kStar := by
  obtain ⟨kStar, hkStar⟩ := exists_candidate_angleNorm_lt hz
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hpow_rel : (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ j / 2 := by
    cases j with
    | zero => omega
    | succ j' =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have hkStar' : angleNorm (candidate j z kStar - lam₀) < π * ξ / (3 * (2 : ℝ) ^ j) := by
    simpa [div_div] using hkStar
  have hprev' : angleNorm (lam₀ - θPrev) < 2 * π * ξ / (3 * (2 : ℝ) ^ j) := by
    rw [angleNorm_sub_comm, hpow_rel] at hprev
    have heq : π * ξ / (3 * ((2 : ℝ) ^ j / 2)) = 2 * π * ξ / (3 * (2 : ℝ) ^ j) := by
      field_simp
    rwa [heq] at hprev
  have hclose : angleNorm (candidate j z kStar - θPrev) < π * ξ / (2 : ℝ) ^ j := by
    calc
      angleNorm (candidate j z kStar - θPrev)
          ≤ angleNorm (candidate j z kStar - lam₀) + angleNorm (lam₀ - θPrev) :=
            angleNorm_sub_le_add _ _ _
      _ < π * ξ / (3 * (2 : ℝ) ^ j) + 2 * π * ξ / (3 * (2 : ℝ) ^ j) := add_lt_add hkStar' hprev'
      _ = π * ξ / (2 : ℝ) ^ j := by ring
  have hstrict : ∀ k : Fin (2 ^ j), k ≠ kStar →
      angleNorm (candidate j z kStar - θPrev) < angleNorm (candidate j z k - θPrev) := by
    intro k hne
    have hsep : 2 * π / (2 : ℝ) ^ j ≤
        angleNorm (candidate j z k - candidate j z kStar) := by
      have hdiff : candidate j z k - candidate j z kStar =
          2 * π * ((k : ℝ) - (kStar : ℝ)) / ((2 ^ j : ℕ) : ℝ) := by
        unfold candidate
        push_cast
        ring
      rw [hdiff]
      simpa using angleNorm_two_pi_div_ge (n := 2 ^ j) (pow_pos (by decide) j) hne
    have htri : angleNorm (candidate j z k - candidate j z kStar) ≤
        angleNorm (candidate j z k - θPrev) + angleNorm (candidate j z kStar - θPrev) := by
      rw [angleNorm_sub_comm (candidate j z kStar) θPrev]
      exact angleNorm_sub_le_add _ _ _
    have hpi_ξ : π * ξ / (2 : ℝ) ^ j ≤ π / (2 : ℝ) ^ j := by
      gcongr
      nlinarith [pi_pos]
    have h2pi_div : 2 * π / (2 : ℝ) ^ j = 2 * (π / (2 : ℝ) ^ j) := by ring
    linarith
  have hidx : pruningIndex j z θPrev = kStar := by
    by_contra hne
    have h1 := hstrict (pruningIndex j z θPrev) hne
    have h2 := pruningStep_le j z θPrev kStar
    unfold pruningStep at h2
    linarith
  exact ⟨kStar, hkStar', hstrict, hidx⟩

/-- Accuracy of a single pruning step at level `j ≥ 1`. -/
theorem pruningStep_accuracy {j : ℕ} (hj : 1 ≤ j) {z : ℂ} {θPrev lam₀ ξ : ℝ}
    (hξ_hi : ξ ≤ 1)
    (hprev : angleNorm (θPrev - lam₀) < π * ξ / (3 * (2 : ℝ) ^ (j - 1)))
    (hz : angleNorm ((2 : ℝ) ^ j * lam₀ - Complex.arg z) < π * ξ / 3) :
    angleNorm (pruningStep j z θPrev - lam₀) < π * ξ / (3 * (2 : ℝ) ^ j) := by
  obtain ⟨kStar, hkStar, _, hidx⟩ := pruningStep_unique_min hj hξ_hi hprev hz
  simpa [pruningStep, hidx] using hkStar

/-- Auxiliary prefix recursion for the `j = 0, 1, …, J` loop of Algorithms 1 and 2, starting from
`θ_{-1} = 0`. -/
noncomputable def pruningLoopAux (J : ℕ) (Z : Fin (J + 1) → ℂ) :
    (j : ℕ) → j ≤ J → ℝ
  | 0, h => pruningStep 0 (Z ⟨0, Nat.lt_succ_of_le h⟩) 0
  | j + 1, h =>
      pruningStep (j + 1) (Z ⟨j + 1, Nat.lt_succ_of_le h⟩)
        (pruningLoopAux J Z j (Nat.le_of_succ_le h))

/-- Output `θ_J` of the deterministic iterative pruning loop of Algorithms 1 and 2 given the
complex estimates `Z_0, …, Z_J`. -/
noncomputable def pruningLoop (J : ℕ) (Z : Fin (J + 1) → ℂ) : ℝ :=
  pruningLoopAux J Z J le_rfl

/-- Inductive invariant of the pruning loop (equations `(6)` and `(11)` in `arXiv:2302.02454`):
at each level `j ≤ J`, `|θ_j - λ₀|_{2π} < π ξ / (3 · 2^j)`. -/
theorem pruningLoopAux_accuracy {J : ℕ} {Z : Fin (J + 1) → ℂ} {lam₀ ξ : ℝ}
    (hξ_hi : ξ ≤ 1)
    (hZ : ∀ j : Fin (J + 1),
      angleNorm ((2 : ℝ) ^ (j : ℕ) * lam₀ - Complex.arg (Z j)) < π * ξ / 3)
    (j : ℕ) (hj : j ≤ J) :
    angleNorm (pruningLoopAux J Z j hj - lam₀) < π * ξ / (3 * (2 : ℝ) ^ j) := by
  induction j with
  | zero =>
    simp only [pruningLoopAux, pruningStep_zero, pow_zero, mul_one]
    have h0 := hZ ⟨0, Nat.lt_succ_of_le hj⟩
    simp only [pow_zero, one_mul] at h0
    rwa [angleNorm_sub_comm]
  | succ j ih =>
    simp only [pruningLoopAux]
    exact pruningStep_accuracy (Nat.succ_le_succ (Nat.zero_le j)) hξ_hi
      (ih (Nat.le_of_succ_le hj)) (hZ ⟨j + 1, Nat.lt_succ_of_le hj⟩)

/-- Deterministic accuracy guarantee for the full pruning loop of Algorithms 1 and 2:
under the levelwise angular bounds `|2^j λ₀ - arg Z_j|_{2π} < π ξ / 3` for all `j = 0, …, J`,
the final output satisfies `|θ_J - λ₀|_{2π} < π ξ / (3 · 2^J)`. -/
theorem pruningLoop_accuracy {J : ℕ} {Z : Fin (J + 1) → ℂ} {lam₀ ξ : ℝ}
    (hξ_hi : ξ ≤ 1)
    (hZ : ∀ j : Fin (J + 1),
      angleNorm ((2 : ℝ) ^ (j : ℕ) * lam₀ - Complex.arg (Z j)) < π * ξ / 3) :
    angleNorm (pruningLoop J Z - lam₀) < π * ξ / (3 * (2 : ℝ) ^ J) :=
  pruningLoopAux_accuracy hξ_hi hZ J le_rfl

end Papers.arxiv_2302_02454
