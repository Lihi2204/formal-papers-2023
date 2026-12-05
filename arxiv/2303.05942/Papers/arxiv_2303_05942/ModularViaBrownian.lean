module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05942.BrownianKernelSpectral
public import Papers.arxiv_2303_05942.ModularIdentities

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Direct Derivations of the Four Modular Identities via Brownian Motion

Section 4 (`main.tex:456-633`) of Salminen and Vignat (`arXiv:2303.05942v1`), deriving all four
Jacobi theta modular identities directly from the Brownian motion spectral representations
`spectral_rep_KBM` (`(KBM)`) and `spectral_rep_RBM` (`(RBM)`) at $y \in \{0, -1, 1\}$ and
$t = 8s / \pi$, together with counterexamples and sharp repairs for the omitted factors of `2` in
`(ss1)` and `(ss2)`.

## Main declarations

* `Papers.«arxiv-2303.05942».repaired_ss1`, `Papers.«arxiv-2303.05942».erratum_ss1_counterexample`,
  `Papers.«arxiv-2303.05942».repaired_ss2`, `Papers.«arxiv-2303.05942».erratum_ss2_counterexample`,
  `Papers.«arxiv-2303.05942».first_modular_identity_via_KBM`: Section 4.1 direct derivation of
  `(eq:1)` from `spectral_rep_KBM` and explicit counterexamples to the omitted factors of `2`.
* `Papers.«arxiv-2303.05942».second_modular_identity_gaussian_via_KBM`,
  `Papers.«arxiv-2303.05942».second_modular_identity_cosh_via_KBM`,
  `Papers.«arxiv-2303.05942».second_modular_identity_via_KBM`,
  `Papers.«arxiv-2303.05942».theta2_theta4_zero_modular_via_KBM`: Section 4.2 direct derivations
  of `(eq:21)`, `(243)`, and `(eq:42)`.
* `Papers.«arxiv-2303.05942».lh1_eq`, `Papers.«arxiv-2303.05942».lh2_eq`,
  `Papers.«arxiv-2303.05942».lh3_eq`, `Papers.«arxiv-2303.05942».third_modular_identity_via_RBM`,
  `Papers.«arxiv-2303.05942».theta3_zero_modular_via_RBM`,
  `Papers.«arxiv-2303.05942».biane_lattice_via_RBM`: Section 4.3 direct derivations of `(eq:31)`,
  `(eq:32)`, and `(lh10)`.
* `Papers.«arxiv-2303.05942».lh11_eq`, `Papers.«arxiv-2303.05942».fourth_modular_identity_via_RBM`,
  `Papers.«arxiv-2303.05942».fourth_modular_from_second_via_complex`: Section 4.4 direct
  derivations of `(eq:41)` and Remark `r44`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.05942v1`, Section 4,
lines 456–633).
-/

public section

noncomputable section

open Filter Topology
open scoped Real

namespace Papers.arxiv_2303_05942

private lemma sin_nat_add_one_mul_pi_div_two (k : ℕ) :
    Real.sin ((k + 1 : ℝ) * Real.pi / 2) =
      if Even k then (-1 : ℝ) ^ (k / 2) else 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    have hdiv : (m + m) / 2 = m := by omega
    simp only [hev, ↓reduceIte, hdiv]
    rw [show ((m + m : ℕ) + 1 : ℝ) * Real.pi / 2 =
        Real.pi / 2 + (m : ℝ) * Real.pi by push_cast; ring,
      Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
  · have hodd : ¬ Even (2 * m + 1) := by intro h; obtain ⟨j, hj⟩ := h; omega
    simp only [hodd, ↓reduceIte]
    rw [show ((2 * m + 1 : ℕ) + 1 : ℝ) * Real.pi / 2 = ((m + 1 : ℕ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_nat_mul_pi]

private lemma tsum_nat_even_odd {f : ℕ → ℝ} (hf : Summable f) :
    ∑' k : ℕ, f k = (∑' n : ℕ, f (2 * n)) + ∑' n : ℕ, f (2 * n + 1) := by
  let e : Bool × ℕ ≃ ℕ :=
    { toFun := fun
        | (true, n) => 2 * n
        | (false, n) => 2 * n + 1
      invFun := fun k ↦ if k % 2 = 0 then (true, k / 2) else (false, k / 2)
      left_inv := fun p ↦ by
        rcases p with ⟨b, n⟩
        cases b
        · simp; omega
        · simp
      right_inv := fun k ↦ by
        by_cases hk : k % 2 = 0 <;> simp [hk] <;> omega }
  have he : Summable (fun p : Bool × ℕ ↦ f (e p)) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f, he.tsum_prod' (fun _ ↦ he.comp_injective (Prod.mk_right_injective _)),
    tsum_fintype]
  simp [e]

private lemma tsum_int_even_odd {f : ℤ → ℝ} (hf : Summable f) :
    ∑' m : ℤ, f m = (∑' n : ℤ, f (2 * n)) + ∑' n : ℤ, f (2 * n + 1) := by
  let e : Bool × ℤ ≃ ℤ :=
    { toFun := fun
        | (true, n) => 2 * n
        | (false, n) => 2 * n + 1
      invFun := fun m ↦ if m % 2 = 0 then (true, m / 2) else (false, (m - 1) / 2)
      left_inv := fun p ↦ by
        rcases p with ⟨b, n⟩
        cases b <;> simp
      right_inv := fun m ↦ by
        by_cases hm : m % 2 = 0 <;> simp [hm] <;> omega }
  have he : Summable (fun p : Bool × ℤ ↦ f (e p)) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f, he.tsum_prod' (fun _ ↦ he.comp_injective (Prod.mk_right_injective _)),
    tsum_fintype]
  simp [e]

private lemma summable_exp_neg_sq_add_linear (a b : ℝ) (ha : 0 < a) :
    Summable fun n : ℤ ↦ Real.exp (-a * (n : ℝ) ^ 2 + b * (n : ℝ)) := by
  have hpos : 0 < 1 / (2 * a) := by positivity
  have hs : 0 < Real.sqrt (1 / (2 * a)) := Real.sqrt_pos.mpr hpos
  have hgauss := Real.summable_pow_mul_exp_neg_sub_sq 0 (b / (2 * a))
    (s := Real.sqrt (1 / (2 * a))) hs.ne'
  refine (hgauss.mul_left (Real.exp (b ^ 2 / (4 * a)))).congr fun n ↦ ?_
  have hsq : Real.sqrt (1 / (2 * a)) ^ 2 = 1 / (2 * a) := Real.sq_sqrt hpos.le
  simp only [pow_zero, one_mul]
  rw [← Real.exp_add]
  congr 1
  rw [hsq]
  field_simp
  ring

/-! ### 1. First Modular Identity from `spectral_rep_KBM` -/

/-- Repaired intermediate identity at `y = 0` and `t = 8s / π` deduced from `spectral_rep_KBM`,
with the leading factor `4 * √s` on the right-hand side. -/
theorem repaired_ss1 (x : ℝ) {s : ℝ} (hs : 0 < s) :
    ∑' n : ℤ, (Real.exp (-(x + 4 * (n : ℝ)) ^ 2 / (16 * s / Real.pi)) -
        Real.exp (-(x + 4 * (n : ℝ) + 2) ^ 2 / (16 * s / Real.pi))) =
      4 * Real.sqrt s * ∑' n : ℕ, (-1 : ℝ) ^ n *
        Real.exp (-(2 * (n : ℝ) + 1) ^ 2 * Real.pi * s) *
        Real.sin ((2 * (n : ℝ) + 1) * Real.pi * (x + 1) / 2) := by
  have ht : 0 < 8 * s / Real.pi := by positivity
  have hkbm := spectral_rep_KBM x 0 ht
  rw [pY_apply] at hkbm
  have hsqrt : Real.sqrt (2 * Real.pi * (8 * s / Real.pi)) = 4 * Real.sqrt s := by
    rw [show 2 * Real.pi * (8 * s / Real.pi) = 4 ^ 2 * s by
        field_simp [Real.pi_ne_zero]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hlhs_exp : (∑' n : ℤ, (Real.exp (-(x - 0 + 4 * (n : ℝ)) ^ 2 / (2 * (8 * s / Real.pi))) -
        Real.exp (-(x + 0 + 4 * (n : ℝ) + 2) ^ 2 / (2 * (8 * s / Real.pi))))) =
      ∑' n : ℤ, (Real.exp (-(x + 4 * (n : ℝ)) ^ 2 / (16 * s / Real.pi)) -
        Real.exp (-(x + 4 * (n : ℝ) + 2) ^ 2 / (16 * s / Real.pi))) :=
    tsum_congr fun n ↦ by
      congr 1
      · congr 1; ring
      · congr 1; ring
  have hrhs_split :
      (∑' k : ℕ, Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * (8 * s / Real.pi)) *
          Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.sin ((k + 1 : ℝ) * Real.pi * (0 + 1) / 2)) =
        ∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-(2 * (n : ℝ) + 1) ^ 2 * Real.pi * s) *
          Real.sin ((2 * (n : ℝ) + 1) * Real.pi * (x + 1) / 2) := by
    rw [tsum_nat_even_odd (summable_spectral_KBM_term x 0 ht)]
    have h_even : (∑' n : ℕ, Real.exp (-(((2 * n : ℕ) + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) *
          (8 * s / Real.pi)) *
          Real.sin (((2 * n : ℕ) + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.sin (((2 * n : ℕ) + 1 : ℝ) * Real.pi * (0 + 1) / 2)) =
        ∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-(2 * (n : ℝ) + 1) ^ 2 * Real.pi * s) *
          Real.sin ((2 * (n : ℝ) + 1) * Real.pi * (x + 1) / 2) := by
      refine tsum_congr fun n ↦ ?_
      have harg : (((2 * n : ℕ) + 1 : ℝ) * Real.pi * (0 + 1) / 2) =
          ((2 * n : ℕ) + 1 : ℝ) * Real.pi / 2 := by ring
      have hev : Even (2 * n) := even_two_mul n
      rw [harg, sin_nat_add_one_mul_pi_div_two (2 * n)]
      simp only [hev, ↓reduceIte, Nat.mul_div_right n two_pos]
      have hexp : -(((2 * n : ℕ) + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * (8 * s / Real.pi) =
          -(2 * (n : ℝ) + 1) ^ 2 * Real.pi * s := by
        push_cast; field_simp [Real.pi_ne_zero]
      rw [hexp]; push_cast; ring
    have h_odd : (∑' n : ℕ, Real.exp (-(((2 * n + 1 : ℕ) + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) *
          (8 * s / Real.pi)) *
          Real.sin (((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.sin (((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * (0 + 1) / 2)) = 0 := by
      refine (tsum_congr fun n ↦ ?_).trans tsum_zero
      have harg : (((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * (0 + 1) / 2) =
          ((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi / 2 := by ring
      have hodd : ¬ Even (2 * n + 1) := Nat.not_even_bit1 n
      rw [harg, sin_nat_add_one_mul_pi_div_two (2 * n + 1)]
      simp [hodd]
    rw [h_even, h_odd, add_zero]
  rw [hsqrt, hlhs_exp, hrhs_split] at hkbm
  have hs_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  set S₁ := ∑' n : ℤ, (Real.exp (-(x + 4 * (n : ℝ)) ^ 2 / (16 * s / Real.pi)) -
    Real.exp (-(x + 4 * (n : ℝ) + 2) ^ 2 / (16 * s / Real.pi)))
  set S₂ := ∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-(2 * (n : ℝ) + 1) ^ 2 * Real.pi * s) *
    Real.sin ((2 * (n : ℝ) + 1) * Real.pi * (x + 1) / 2)
  have hinv : (1 / (2 * (4 * Real.sqrt s))) * (8 * Real.sqrt s) = 1 := by field_simp [hs_ne]; ring
  linear_combination 8 * Real.sqrt s * hkbm - S₁ * hinv

/-- Counterexample showing that replacing `4 * √s` by `2 * √s` fails at `s = 1 / 4` and `x = 0`. -/
theorem erratum_ss1_counterexample :
    ∑' n : ℤ, (Real.exp (-(0 + 4 * (n : ℝ)) ^ 2 / (16 * (1 / 4 : ℝ) / Real.pi)) -
        Real.exp (-(0 + 4 * (n : ℝ) + 2) ^ 2 / (16 * (1 / 4 : ℝ) / Real.pi))) ≠
      2 * Real.sqrt (1 / 4 : ℝ) * ∑' n : ℕ, (-1 : ℝ) ^ n *
        Real.exp (-(2 * (n : ℝ) + 1) ^ 2 * Real.pi * (1 / 4 : ℝ)) *
        Real.sin ((2 * (n : ℝ) + 1) * Real.pi * (0 + 1) / 2) := by
  rw [repaired_ss1 0 (by norm_num : (0 : ℝ) < 1 / 4)]
  have hsum_pos : 0 < ∑' n : ℕ, (-1 : ℝ) ^ n *
      Real.exp (-(2 * (n : ℝ) + 1) ^ 2 * Real.pi * (1 / 4 : ℝ)) *
      Real.sin ((2 * (n : ℝ) + 1) * Real.pi * (0 + 1) / 2) := by
    have heq : (fun n : ℕ ↦ (-1 : ℝ) ^ n *
          Real.exp (-(2 * (n : ℝ) + 1) ^ 2 * Real.pi * (1 / 4 : ℝ)) *
          Real.sin ((2 * (n : ℝ) + 1) * Real.pi * (0 + 1) / 2)) =
        fun n : ℕ ↦ Real.exp (-(2 * (n : ℝ) + 1) ^ 2 * Real.pi * (1 / 4 : ℝ)) := by
      ext n
      have harg : (2 * (n : ℝ) + 1) * Real.pi * (0 + 1) / 2 =
          ((2 * n : ℕ) + 1 : ℝ) * Real.pi / 2 := by push_cast; ring
      have hev : Even (2 * n) := even_two_mul n
      rw [harg, sin_nat_add_one_mul_pi_div_two (2 * n)]
      simp only [hev, ↓reduceIte, Nat.mul_div_right n two_pos]
      have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
        rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      linear_combination Real.exp (-(2 * (n : ℝ) + 1) ^ 2 * Real.pi * (1 / 4 : ℝ)) * hsq
    rw [heq]
    have hs : Summable fun n : ℕ ↦
        Real.exp (-(2 * (n : ℝ) + 1) ^ 2 * Real.pi * (1 / 4 : ℝ)) := by
      have hle : ∀ n : ℕ, Real.exp (-(2 * (n : ℝ) + 1) ^ 2 * Real.pi * (1 / 4 : ℝ)) ≤
          Real.exp (-Real.pi) ^ n := fun n ↦ by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (n : ℝ) ≤ (2 * (n : ℝ) + 1) ^ 2 / 4 := by
          have : 0 ≤ (2 * (n : ℝ)) ^ 2 + 1 := by positivity
          linarith
        nlinarith [Real.pi_pos]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))).of_nonneg_of_le
        (fun _ ↦ (Real.exp_pos _).le) hle
    exact hs.tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]; linarith

/-- Repaired Gaussian-difference hyperbolic-sine series identity for all `z : ℝ` and `v > 0`,
with the leading factor `2` included on the right-hand side. -/
theorem repaired_ss2 (z : ℝ) {v : ℝ} (hv : 0 < v) :
    ∑' n : ℤ, (Real.exp (-(2 * z / Real.pi + 4 * (n : ℝ) - 1) ^ 2 / (4 * v / Real.pi)) -
        Real.exp (-(2 * z / Real.pi + 4 * (n : ℝ) + 1) ^ 2 / (4 * v / Real.pi))) =
      2 * Real.exp (-z ^ 2 / (Real.pi * v)) * ∑' n : ℕ, (-1 : ℝ) ^ n *
        Real.exp (-((n : ℝ) + 1 / 2) ^ 2 * Real.pi / v) *
        Real.sinh ((2 * (n : ℝ) + 1) * z / v) := by
  have hs1 : Summable fun n : ℤ ↦
      Real.exp (-(2 * z / Real.pi - 1 + 4 * (n : ℝ)) ^ 2 / (2 * (2 * v / Real.pi))) :=
    summable_exp_four_shift (2 * z / Real.pi - 1) (by positivity)
  have hs2 : Summable fun n : ℤ ↦
      Real.exp (-(2 * z / Real.pi + 1 + 4 * (n : ℝ)) ^ 2 / (2 * (2 * v / Real.pi))) :=
    summable_exp_four_shift (2 * z / Real.pi + 1) (by positivity)
  have hre1 : (∑' n : ℤ,
        Real.exp (-(2 * z / Real.pi + 4 * (n : ℝ) - 1) ^ 2 / (4 * v / Real.pi))) =
      Real.exp (-z ^ 2 / (Real.pi * v)) * ∑' n : ℤ,
        Real.exp (-(4 * (n : ℝ) - 1) ^ 2 * Real.pi / (4 * v)) *
          Real.exp (-z * (4 * (n : ℝ) - 1) / v) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    field_simp; ring
  have hre2 : (∑' n : ℤ,
        Real.exp (-(2 * z / Real.pi + 4 * (n : ℝ) + 1) ^ 2 / (4 * v / Real.pi))) =
      Real.exp (-z ^ 2 / (Real.pi * v)) * ∑' n : ℤ,
        Real.exp (-(4 * (n : ℝ) - 1) ^ 2 * Real.pi / (4 * v)) *
          Real.exp (z * (4 * (n : ℝ) - 1) / v) := by
    rw [← (Equiv.neg ℤ).tsum_eq
      (fun n : ℤ ↦ Real.exp (-(2 * z / Real.pi + 4 * (n : ℝ) + 1) ^ 2 / (4 * v / Real.pi))),
      ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg]
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    field_simp; ring
  have h1s : Summable fun n : ℤ ↦
      Real.exp (-(4 * (n : ℝ) - 1) ^ 2 * Real.pi / (4 * v)) *
        Real.exp (-z * (4 * (n : ℝ) - 1) / v) := by
    have heq : (fun n : ℤ ↦ Real.exp (-(4 * (n : ℝ) - 1) ^ 2 * Real.pi / (4 * v)) *
          Real.exp (-z * (4 * (n : ℝ) - 1) / v)) =
        fun n : ℤ ↦ Real.exp (z ^ 2 / (Real.pi * v)) *
          Real.exp (-(2 * z / Real.pi + 4 * (n : ℝ) - 1) ^ 2 / (4 * v / Real.pi)) := by
      ext n; rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
    rw [heq]
    exact (hs1.congr fun n ↦ by congr 1; ring).mul_left _
  have h2s : Summable fun n : ℤ ↦
      Real.exp (-(4 * (n : ℝ) - 1) ^ 2 * Real.pi / (4 * v)) *
        Real.exp (z * (4 * (n : ℝ) - 1) / v) := by
    have heq : (fun n : ℤ ↦ Real.exp (-(4 * (n : ℝ) - 1) ^ 2 * Real.pi / (4 * v)) *
          Real.exp (z * (4 * (n : ℝ) - 1) / v)) =
        fun n : ℤ ↦ Real.exp (z ^ 2 / (Real.pi * v)) *
          Real.exp (-(2 * z / Real.pi + 4 * ((-n : ℤ) : ℝ) + 1) ^ 2 / (4 * v / Real.pi)) := by
      ext n; push_cast; rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
    rw [heq]
    have hneg_s : Summable fun n : ℤ ↦
        Real.exp (-(2 * z / Real.pi + 4 * ((-n : ℤ) : ℝ) + 1) ^ 2 / (4 * v / Real.pi)) :=
      ((Equiv.neg ℤ).summable_iff.mpr hs2).congr fun n ↦ by
        change Real.exp
            (-(2 * z / Real.pi + 1 + 4 * ((-n : ℤ) : ℝ)) ^ 2 / (2 * (2 * v / Real.pi))) =
          Real.exp (-(2 * z / Real.pi + 4 * ((-n : ℤ) : ℝ) + 1) ^ 2 / (4 * v / Real.pi))
        congr 1; ring
    exact hneg_s.mul_left _
  rw [(hs1.congr fun n ↦ by congr 1; ring).tsum_sub
    (hs2.congr fun n ↦ by congr 1; ring), hre1, hre2, ← mul_sub, ← h1s.tsum_sub h2s]
  let d : ℤ → ℝ := fun n ↦
    Real.exp (-(4 * (n : ℝ) - 1) ^ 2 * Real.pi / (4 * v)) *
      Real.exp (-z * (4 * (n : ℝ) - 1) / v) -
    Real.exp (-(4 * (n : ℝ) - 1) ^ 2 * Real.pi / (4 * v)) *
      Real.exp (z * (4 * (n : ℝ) - 1) / v)
  have hdiff_s : Summable d := h1s.sub h2s
  have hd_zero : d 0 + ∑' k : ℕ, d (-(k + 1 : ℤ)) = ∑' k : ℕ, d (-(k : ℤ)) := by
    have hs_neg : Summable fun k : ℕ ↦ d (-(k : ℤ)) :=
      hdiff_s.comp_injective fun a b h ↦ by omega
    rw [hs_neg.tsum_eq_zero_add]
    simp only [Nat.cast_zero, neg_zero]
    congr 1
  have hd_pos : ∑' k : ℕ, d (k : ℤ) = d 0 + ∑' k : ℕ, d ((k : ℤ) + 1) := by
    have hs_pos : Summable fun k : ℕ ↦ d (k : ℤ) :=
      hdiff_s.comp_injective Nat.cast_injective
    rw [hs_pos.tsum_eq_zero_add]
    simp only [Nat.cast_zero]
    congr 1
  have hd_split : ∑' n : ℤ, d n = (∑' k : ℕ, d (-(k : ℤ))) + ∑' k : ℕ, d ((k : ℤ) + 1) := by
    rw [tsum_of_nat_of_neg_add_one (hdiff_s.comp_injective Nat.cast_injective)
      (hdiff_s.comp_injective fun a b h ↦ by omega), hd_pos]
    calc d 0 + ∑' k : ℕ, d ((k : ℤ) + 1) + ∑' n : ℕ, d (-((n : ℤ) + 1))
        = (d 0 + ∑' n : ℕ, d (-((n : ℤ) + 1))) + ∑' k : ℕ, d ((k : ℤ) + 1) := by ring
      _ = (∑' k : ℕ, d (-(k : ℤ))) + ∑' k : ℕ, d ((k : ℤ) + 1) := by rw [hd_zero]
  change _ = _
  have hlhs_d : (∑' n : ℤ, (Real.exp (-(4 * (n : ℝ) - 1) ^ 2 * Real.pi / (4 * v)) *
        Real.exp (-z * (4 * (n : ℝ) - 1) / v) -
      Real.exp (-(4 * (n : ℝ) - 1) ^ 2 * Real.pi / (4 * v)) *
        Real.exp (z * (4 * (n : ℝ) - 1) / v))) = ∑' n : ℤ, d n := rfl
  rw [hlhs_d, hd_split]
  have hs_even : Summable fun k : ℕ ↦ d (-(k : ℤ)) :=
    hdiff_s.comp_injective fun a b h ↦ by omega
  have hs_odd : Summable fun k : ℕ ↦ d ((k : ℤ) + 1) :=
    hdiff_s.comp_injective fun a b h ↦ by omega
  have heq_even : (fun k : ℕ ↦ d (-(k : ℤ))) =
      fun k : ℕ ↦ 2 * ((-1 : ℝ) ^ (2 * k) *
        Real.exp (-(((2 * k : ℕ) : ℝ) + 1 / 2) ^ 2 * Real.pi / v) *
        Real.sinh ((2 * ((2 * k : ℕ) : ℝ) + 1) * z / v)) := by
    ext k; dsimp only [d]; push_cast; rw [Real.sinh_eq]
    have hsq : -(4 * -(k : ℝ) - 1) ^ 2 * Real.pi / (4 * v) =
        -((2 * (k : ℝ)) + 1 / 2) ^ 2 * Real.pi / v := by ring
    have h1 : -z * (4 * -(k : ℝ) - 1) / v = (2 * (2 * (k : ℝ)) + 1) * z / v := by ring
    have h2 : z * (4 * -(k : ℝ) - 1) / v = -((2 * (2 * (k : ℝ)) + 1) * z / v) := by ring
    rw [hsq, h1, h2, pow_mul, neg_one_sq, one_pow]; ring
  have heq_odd : (fun k : ℕ ↦ d ((k : ℤ) + 1)) =
      fun k : ℕ ↦ 2 * ((-1 : ℝ) ^ (2 * k + 1) *
        Real.exp (-(((2 * k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 * Real.pi / v) *
        Real.sinh ((2 * ((2 * k + 1 : ℕ) : ℝ) + 1) * z / v)) := by
    ext k; dsimp only [d]; push_cast; rw [Real.sinh_eq]
    have hsq : -(4 * ((k : ℝ) + 1) - 1) ^ 2 * Real.pi / (4 * v) =
        -(((2 * (k : ℝ) + 1) : ℝ) + 1 / 2) ^ 2 * Real.pi / v := by ring
    have h1 : -z * (4 * ((k : ℝ) + 1) - 1) / v =
        -((2 * (2 * (k : ℝ) + 1) + 1) * z / v) := by ring
    have h2 : z * (4 * ((k : ℝ) + 1) - 1) / v = (2 * (2 * (k : ℝ) + 1) + 1) * z / v := by ring
    rw [hsq, h1, h2, pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; ring
  have hs_all : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n *
      Real.exp (-((n : ℝ) + 1 / 2) ^ 2 * Real.pi / v) *
      Real.sinh ((2 * (n : ℝ) + 1) * z / v) := by
    have hs_e := ((hs_even.congr (fun k ↦ congrFun heq_even k)).div_const 2).congr
      fun k ↦ mul_div_cancel_left₀ _ two_ne_zero
    have hs_o := ((hs_odd.congr (fun k ↦ congrFun heq_odd k)).div_const 2).congr
      fun k ↦ mul_div_cancel_left₀ _ two_ne_zero
    exact (hs_e.hasSum.even_add_odd hs_o.hasSum).summable
  rw [heq_even, heq_odd, tsum_mul_left, tsum_mul_left, ← mul_add,
    ← tsum_nat_even_odd hs_all]
  ring

/-- Counterexample showing that omitting the leading factor `2` in `repaired_ss2` fails at
`z = π / 2` and `v = 1`. -/
theorem erratum_ss2_counterexample :
    ∑' n : ℤ, (Real.exp (-(2 * (Real.pi / 2) / Real.pi + 4 * (n : ℝ) - 1) ^ 2 /
          (4 * (1 : ℝ) / Real.pi)) -
        Real.exp (-(2 * (Real.pi / 2) / Real.pi + 4 * (n : ℝ) + 1) ^ 2 /
          (4 * (1 : ℝ) / Real.pi))) ≠
      Real.exp (-(Real.pi / 2) ^ 2 / (Real.pi * 1)) * ∑' n : ℕ, (-1 : ℝ) ^ n *
        Real.exp (-((n : ℝ) + 1 / 2) ^ 2 * Real.pi / 1) *
        Real.sinh ((2 * (n : ℝ) + 1) * (Real.pi / 2) / 1) := by
  rw [repaired_ss2 (Real.pi / 2) one_pos]
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) + 1 / 2) ^ 2 * Real.pi / 1) *
    Real.sinh ((2 * (n : ℝ) + 1) * (Real.pi / 2) / 1)
  have hsinh_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.sinh u := fun u hu ↦ by
    rw [Real.sinh_eq]
    linarith [Real.exp_le_exp.mpr (by linarith : -u ≤ u)]
  have hf_sum : Summable f := by
    have hbd : ∀ n : ℕ, ‖f n‖ ≤ Real.exp (Real.pi / 4) * Real.exp (-(n : ℝ) * Real.pi) := fun n ↦ by
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (hsinh_nn _ (by positivity)),
        Real.sinh_eq]
      have h1 : (Real.exp ((2 * (n : ℝ) + 1) * (Real.pi / 2) / 1) -
            Real.exp (-((2 * (n : ℝ) + 1) * (Real.pi / 2) / 1))) / 2 ≤
          Real.exp ((2 * (n : ℝ) + 1) * (Real.pi / 2)) := by
        rw [div_one]
        linarith [Real.exp_pos (-((2 * (n : ℝ) + 1) * (Real.pi / 2))),
          Real.exp_pos ((2 * (n : ℝ) + 1) * (Real.pi / 2))]
      calc
        Real.exp (-((n : ℝ) + 1 / 2) ^ 2 * Real.pi / 1) *
            ((Real.exp ((2 * (n : ℝ) + 1) * (Real.pi / 2) / 1) -
              Real.exp (-((2 * (n : ℝ) + 1) * (Real.pi / 2) / 1))) / 2)
          ≤ Real.exp (-((n : ℝ) + 1 / 2) ^ 2 * Real.pi / 1) *
              Real.exp ((2 * (n : ℝ) + 1) * (Real.pi / 2)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-((n : ℝ) ^ 2 - 1 / 4) * Real.pi) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (Real.pi / 4) * Real.exp (-(n : ℝ) * Real.pi) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
              rcases n with _ | k
              · simp
              · push_cast; nlinarith
            nlinarith [Real.pi_pos]
    refine Summable.of_norm_bounded
        (g := fun n : ℕ ↦ Real.exp (Real.pi / 4) * Real.exp (-Real.pi) ^ n) ?_ fun n ↦ ?_
    · exact (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))).mul_left _
    · simpa [← Real.exp_nat_mul, mul_comm (n : ℝ)] using hbd n
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp3_4 : (2 : ℝ) < Real.exp (Real.pi / 4) := by
    have hq := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4)
    have hlt : (2 : ℝ) < Real.exp (3 / 4 : ℝ) := by linarith
    exact hlt.trans (Real.exp_lt_exp.mpr (by linarith))
  have hexp3pi4 : (3 : ℝ) < Real.exp (3 * Real.pi / 4) := by
    have hadd := Real.add_one_le_exp (3 * Real.pi / 4)
    linarith
  have hexp_neg3pi4 : Real.exp (-3 * Real.pi / 4) < 1 / 3 := by
    rw [show -3 * Real.pi / 4 = -(3 * Real.pi / 4) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp3pi4
  have hf0 : (5 / 6 : ℝ) < f 0 := by
    dsimp only [f]
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, mul_zero, div_one, Real.sinh_eq]
    rw [show -((1 / 2 : ℝ) ^ 2) * Real.pi = -(Real.pi / 4) by ring]
    have he1 : Real.exp (-(Real.pi / 4)) * Real.exp (Real.pi / 2) = Real.exp (Real.pi / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(Real.pi / 4)) * Real.exp (-(Real.pi / 2)) =
        Real.exp (-3 * Real.pi / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have htail_bd : ∀ k : ℕ, ‖f (k + 1)‖ ≤ (1 / 2 : ℝ) * Real.exp (-3 * Real.pi / 4) ^ (k + 1) := by
    intro k
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (hsinh_nn _ (by positivity)),
      Real.sinh_eq]
    have h1 : (Real.exp ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (Real.pi / 2) / 1) -
          Real.exp (-((2 * ((k + 1 : ℕ) : ℝ) + 1) * (Real.pi / 2) / 1))) / 2 ≤
        Real.exp ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (Real.pi / 2)) / 2 := by
      rw [div_one]
      linarith [Real.exp_pos (-((2 * ((k + 1 : ℕ) : ℝ) + 1) * (Real.pi / 2)))]
    calc
      Real.exp (-(((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 * Real.pi / 1) *
          ((Real.exp ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (Real.pi / 2) / 1) -
            Real.exp (-((2 * ((k + 1 : ℕ) : ℝ) + 1) * (Real.pi / 2) / 1))) / 2)
        ≤ Real.exp (-(((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 * Real.pi / 1) *
            (Real.exp ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (Real.pi / 2)) / 2) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) * Real.exp (-((4 * ((k : ℝ) + 1) ^ 2 - 1) * Real.pi / 4)) := by
          push_cast
          have hmul : Real.exp (-(((k : ℝ) + 1) + 1 / 2) ^ 2 * Real.pi / 1) *
              (Real.exp ((2 * ((k : ℝ) + 1) + 1) * (Real.pi / 2)) / 2) =
            (1 / 2 : ℝ) * (Real.exp (-(((k : ℝ) + 1) + 1 / 2) ^ 2 * Real.pi / 1) *
              Real.exp ((2 * ((k : ℝ) + 1) + 1) * (Real.pi / 2))) := by ring
          rw [hmul, ← Real.exp_add]
          congr 2; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-3 * Real.pi / 4) ^ (k + 1) := by
          rw [← Real.exp_nat_mul]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have hsq : 3 * ((k : ℝ) + 1) ≤ 4 * ((k : ℝ) + 1) ^ 2 - 1 := by
            nlinarith [sq_nonneg (k : ℝ)]
          push_cast; nlinarith [Real.pi_pos]
  have htail_sum : ∑' k : ℕ, ‖f (k + 1)‖ < 1 / 4 := by
    have hr_lt : Real.exp (-3 * Real.pi / 4) < 1 := by linarith
    have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) * Real.exp (-3 * Real.pi / 4) ^ (k + 1) := by
      refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left
        ((1 / 2 : ℝ) * Real.exp (-3 * Real.pi / 4))).congr fun k ↦ by
        rw [pow_succ']; ring
    have hle := Summable.tsum_le_tsum htail_bd
      (hf_sum.norm.comp_injective Nat.succ_injective) hgeom
    have hgeom_val : (∑' k : ℕ, (1 / 2 : ℝ) * Real.exp (-3 * Real.pi / 4) ^ (k + 1)) =
        (1 / 2 : ℝ) * Real.exp (-3 * Real.pi / 4) / (1 - Real.exp (-3 * Real.pi / 4)) := by
      have : (fun k : ℕ ↦ (1 / 2 : ℝ) * Real.exp (-3 * Real.pi / 4) ^ (k + 1)) =
          fun k : ℕ ↦ ((1 / 2 : ℝ) * Real.exp (-3 * Real.pi / 4)) *
            Real.exp (-3 * Real.pi / 4) ^ k := funext fun k ↦ by rw [pow_succ']; ring
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt, ← div_eq_mul_inv]
    rw [hgeom_val] at hle
    have hlt_quarter : (1 / 2 : ℝ) * Real.exp (-3 * Real.pi / 4) /
        (1 - Real.exp (-3 * Real.pi / 4)) < 1 / 4 := by
      have hden : 0 < 1 - Real.exp (-3 * Real.pi / 4) := by linarith
      rw [div_lt_iff₀ hden]; linarith
    exact hle.trans_lt hlt_quarter
  have htail_abs : |∑' k : ℕ, f (k + 1)| ≤ ∑' k : ℕ, ‖f (k + 1)‖ := by
    simpa [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (hf_sum.norm.comp_injective Nat.succ_injective)
  have hf_pos : 0 < ∑' n : ℕ, f n := by
    rw [hf_sum.tsum_eq_zero_add]
    have hlow : -(∑' k : ℕ, ‖f (k + 1)‖) ≤ ∑' k : ℕ, f (k + 1) := by
      linarith [neg_abs_le (∑' k : ℕ, f (k + 1)), htail_abs]
    linarith
  have hexp_pos : 0 < Real.exp (-(Real.pi / 2) ^ 2 / (Real.pi * 1)) := Real.exp_pos _
  change 2 * Real.exp (-(Real.pi / 2) ^ 2 / (Real.pi * 1)) * (∑' n : ℕ, f n) ≠
    Real.exp (-(Real.pi / 2) ^ 2 / (Real.pi * 1)) * ∑' n : ℕ, f n
  nlinarith

/-- First Jacobi theta modular identity on the positive imaginary axis derived directly from
`spectral_rep_KBM` via `repaired_ss1` and `repaired_ss2`. -/
theorem first_modular_identity_via_KBM (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * (∑' n : ℕ, (-1 : ℝ) ^ n *
        Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) *
        Real.sin ((2 * (n : ℝ) + 1) * z)) =
      Real.exp (-z ^ 2 / (Real.pi * t)) * ∑' n : ℕ, (-1 : ℝ) ^ n *
        Real.exp (-Real.pi / t * ((n : ℝ) + 1 / 2) ^ 2) *
        Real.sinh ((2 * (n : ℝ) + 1) * z / t) := by
  have h1 := repaired_ss1 (2 * z / Real.pi - 1) (by positivity : 0 < t / 4)
  have h2 := repaired_ss2 z ht
  have hlhs_eq :
      (∑' n : ℤ, (Real.exp (-((2 * z / Real.pi - 1) + 4 * (n : ℝ)) ^ 2 /
            (16 * (t / 4) / Real.pi)) -
          Real.exp (-((2 * z / Real.pi - 1) + 4 * (n : ℝ) + 2) ^ 2 /
            (16 * (t / 4) / Real.pi)))) =
        ∑' n : ℤ, (Real.exp (-(2 * z / Real.pi + 4 * (n : ℝ) - 1) ^ 2 / (4 * t / Real.pi)) -
          Real.exp (-(2 * z / Real.pi + 4 * (n : ℝ) + 1) ^ 2 / (4 * t / Real.pi))) :=
    tsum_congr fun n ↦ by
      congr 1
      · congr 1; ring
      · congr 1; ring
  rw [hlhs_eq, h2] at h1
  have hrhs1 :
      4 * Real.sqrt (t / 4) * (∑' n : ℕ, (-1 : ℝ) ^ n *
          Real.exp (-(2 * (n : ℝ) + 1) ^ 2 * Real.pi * (t / 4)) *
          Real.sin ((2 * (n : ℝ) + 1) * Real.pi * ((2 * z / Real.pi - 1) + 1) / 2)) =
        2 * (Real.sqrt t * ∑' n : ℕ, (-1 : ℝ) ^ n *
          Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.sin ((2 * (n : ℝ) + 1) * z)) := by
    have hsqrt : Real.sqrt (t / 4) = Real.sqrt t / 2 := by
      rw [Real.sqrt_div ht.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    have hsum : (∑' n : ℕ, (-1 : ℝ) ^ n *
          Real.exp (-(2 * (n : ℝ) + 1) ^ 2 * Real.pi * (t / 4)) *
          Real.sin ((2 * (n : ℝ) + 1) * Real.pi * ((2 * z / Real.pi - 1) + 1) / 2)) =
        ∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.sin ((2 * (n : ℝ) + 1) * z) := by
      refine tsum_congr fun n ↦ ?_
      have he : -(2 * (n : ℝ) + 1) ^ 2 * Real.pi * (t / 4) =
          -Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2 := by ring
      have ha : (2 * (n : ℝ) + 1) * Real.pi * ((2 * z / Real.pi - 1) + 1) / 2 =
          (2 * (n : ℝ) + 1) * z := by
        field_simp; ring
      rw [he, ha]
    rw [hsum]; ring
  have hrhs2 :
      (∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) + 1 / 2) ^ 2 * Real.pi / t) *
          Real.sinh ((2 * (n : ℝ) + 1) * z / t)) =
        ∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-Real.pi / t * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.sinh ((2 * (n : ℝ) + 1) * z / t) :=
    tsum_congr fun n ↦ by congr 2; congr 1; ring
  rw [hrhs1, hrhs2] at h1
  linarith

/-! ### 2. Second Modular Identity from `spectral_rep_KBM` -/

private lemma sin_odd_half_pi_add (n : ℕ) (w : ℝ) :
    Real.sin ((2 * (n : ℝ) + 1) * (w + Real.pi / 2)) =
      (-1 : ℝ) ^ n * Real.cos ((2 * (n : ℝ) + 1) * w) := by
  rw [mul_add, Real.sin_add]
  have h1 : Real.sin ((2 * (n : ℝ) + 1) * (Real.pi / 2)) = (-1 : ℝ) ^ n := by
    have heq : (2 * (n : ℝ) + 1) * (Real.pi / 2) =
        (((2 * n : ℕ) + 1 : ℝ) * Real.pi / 2) := by push_cast; ring
    have hev : Even (2 * n) := even_two_mul n
    rw [heq, sin_nat_add_one_mul_pi_div_two (2 * n)]
    simp [hev, Nat.mul_div_right n two_pos]
  have h2 : Real.cos ((2 * (n : ℝ) + 1) * (Real.pi / 2)) = 0 := by
    have heq : (2 * (n : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 + (n : ℝ) * Real.pi := by ring
    rw [heq, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
  rw [h1, h2, mul_zero, zero_add, mul_comm]

private lemma tsum_int_split_nat {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = (∑' k : ℕ, f (k : ℤ)) + ∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ)) := by
  let e : Bool × ℕ ≃ ℤ :=
    { toFun := fun
        | (true, k) => (k : ℤ)
        | (false, k) => -((k + 1 : ℕ) : ℤ)
      invFun := fun
        | Int.ofNat k => (true, k)
        | Int.negSucc k => (false, k)
      left_inv := fun p ↦ by rcases p with ⟨b, k⟩; cases b <;> rfl
      right_inv := fun n ↦ by cases n <;> rfl }
  have he : Summable (fun p : Bool × ℕ ↦ f (e p)) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f, he.tsum_prod' (fun _ ↦ he.comp_injective (Prod.mk_right_injective _)),
    tsum_fintype]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]

private lemma tsum_int_even_split {f : ℤ → ℝ} (hf : Summable f)
    (heven : ∀ k : ℕ, f (-((k + 1 : ℕ) : ℤ)) = f ((k + 1 : ℕ) : ℤ)) :
    ∑' n : ℤ, f n = f 0 + 2 * ∑' k : ℕ, f (k + 1 : ℕ) := by
  have hpos_s : Summable fun k : ℕ ↦ f (k : ℤ) := hf.comp_injective Nat.cast_injective
  rw [tsum_int_split_nat hf, tsum_congr heven, hpos_s.tsum_eq_zero_add]
  simp only [Nat.cast_zero]; ring

/-- Shifted-Gaussian form of the second modular identity derived directly from `spectral_rep_KBM`.
-/
theorem second_modular_identity_gaussian_via_KBM (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * (∑' n : ℤ, Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) *
        Real.cos ((2 * (n : ℝ) + 1) * z)) =
      ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-(z + Real.pi * (n : ℝ)) ^ 2 / (Real.pi * t)) := by
  let x : ℝ := 2 * z / Real.pi
  let s : ℝ := t / 4
  have hs : 0 < s := by positivity
  have h1 := repaired_ss1 x hs
  have hlhs_eq :
      (∑' n : ℤ, (Real.exp (-(x + 4 * (n : ℝ)) ^ 2 / (16 * s / Real.pi)) -
          Real.exp (-(x + 4 * (n : ℝ) + 2) ^ 2 / (16 * s / Real.pi)))) =
        ∑' m : ℤ, (-1 : ℝ) ^ m * Real.exp (-(z + Real.pi * (m : ℝ)) ^ 2 / (Real.pi * t)) := by
    have hm_sum : Summable fun m : ℤ ↦
        (-1 : ℝ) ^ m * Real.exp (-(z + Real.pi * (m : ℝ)) ^ 2 / (Real.pi * t)) := by
      refine (summable_exp_neg_sq_add_linear (Real.pi / t) (-2 * z / t)
        (by positivity)).of_norm_bounded fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
        abs_of_pos (Real.exp_pos _)]
      refine (Real.exp_le_exp.mpr ?_)
      have hsq : 0 ≤ z ^ 2 / (Real.pi * t) := by positivity
      have hid : -(z + Real.pi * (m : ℝ)) ^ 2 / (Real.pi * t) =
          -(Real.pi / t) * (m : ℝ) ^ 2 + (-2 * z / t) * (m : ℝ) - z ^ 2 / (Real.pi * t) := by
        field_simp [Real.pi_ne_zero, ht.ne']; ring
      linarith
    have hs_ev := summable_exp_four_shift x (by positivity : 0 < 8 * s / Real.pi)
    have hs_od := summable_exp_four_shift (x + 2) (by positivity : 0 < 8 * s / Real.pi)
    rw [(hs_ev.congr fun n ↦ by congr 1; ring).tsum_sub
        (hs_od.congr fun n ↦ by congr 1; ring),
      tsum_int_even_odd hm_sum]
    have h_ev : (∑' n : ℤ, Real.exp (-(x + 4 * (n : ℝ)) ^ 2 / (16 * s / Real.pi))) =
        ∑' n : ℤ, (-1 : ℝ) ^ (2 * n) *
          Real.exp (-(z + Real.pi * ((2 * n : ℤ) : ℝ)) ^ 2 / (Real.pi * t)) := by
      refine tsum_congr fun n ↦ ?_
      have hneg : (-1 : ℝ) ^ (2 * n) = 1 := by
        rw [zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
      rw [hneg, one_mul]; congr 1
      dsimp only [x, s]; push_cast; field_simp [Real.pi_ne_zero, ht.ne']; ring
    have h_od : -(∑' n : ℤ, Real.exp (-(x + 4 * (n : ℝ) + 2) ^ 2 / (16 * s / Real.pi))) =
        ∑' n : ℤ, (-1 : ℝ) ^ (2 * n + 1) *
          Real.exp (-(z + Real.pi * ((2 * n + 1 : ℤ) : ℝ)) ^ 2 / (Real.pi * t)) := by
      rw [← tsum_neg]
      refine tsum_congr fun n ↦ ?_
      have hneg : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
          zpow_one, one_mul]
      rw [hneg, neg_one_mul]; congr 1; congr 1
      dsimp only [x, s]; push_cast; field_simp [Real.pi_ne_zero, ht.ne']; ring
    rw [sub_eq_add_neg, h_ev, h_od]
  have hrhs_eq :
      4 * Real.sqrt s * (∑' n : ℕ, (-1 : ℝ) ^ n *
          Real.exp (-(2 * (n : ℝ) + 1) ^ 2 * Real.pi * s) *
          Real.sin ((2 * (n : ℝ) + 1) * Real.pi * (x + 1) / 2)) =
        Real.sqrt t * (∑' n : ℤ, Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.cos ((2 * (n : ℝ) + 1) * z)) := by
    have hsqrt : 4 * Real.sqrt s = 2 * Real.sqrt t := by
      dsimp only [s]
      rw [Real.sqrt_div ht.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
    have hsum_nat :
        (∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-(2 * (n : ℝ) + 1) ^ 2 * Real.pi * s) *
            Real.sin ((2 * (n : ℝ) + 1) * Real.pi * (x + 1) / 2)) =
          ∑' n : ℕ, Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) *
            Real.cos ((2 * (n : ℝ) + 1) * z) := by
      refine tsum_congr fun n ↦ ?_
      have harg : (2 * (n : ℝ) + 1) * Real.pi * (x + 1) / 2 =
          (2 * (n : ℝ) + 1) * (z + Real.pi / 2) := by
        dsimp only [x]; field_simp [Real.pi_ne_zero]
      rw [harg, sin_odd_half_pi_add n z]
      have hexp : -(2 * (n : ℝ) + 1) ^ 2 * Real.pi * s =
          -Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2 := by dsimp only [s]; ring
      rw [hexp]
      have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
        rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      linear_combination Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) *
        Real.cos ((2 * (n : ℝ) + 1) * z) * hsq
    have hsum_int : (∑' n : ℤ, Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.cos ((2 * (n : ℝ) + 1) * z)) =
        2 * ∑' n : ℕ, Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.cos ((2 * (n : ℝ) + 1) * z) := by
      have hs_int : Summable fun n : ℤ ↦
          Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) * Real.cos ((2 * (n : ℝ) + 1) * z) := by
        refine (summable_exp_neg_sq_add_linear (Real.pi * t) (-Real.pi * t)
          (by positivity)).of_norm_bounded fun n ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
        rw [Real.exp_le_exp]; nlinarith [Real.pi_pos, ht]
      rw [tsum_int_split_nat hs_int]
      simp only [Int.cast_natCast, Int.cast_neg]
      have hneg : (∑' k : ℕ, Real.exp (-Real.pi * t * (-((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2) *
            Real.cos ((2 * -((k + 1 : ℕ) : ℝ) + 1) * z)) =
          ∑' k : ℕ, Real.exp (-Real.pi * t * ((k : ℝ) + 1 / 2) ^ 2) *
            Real.cos ((2 * (k : ℝ) + 1) * z) := by
        refine tsum_congr fun k ↦ ?_
        push_cast
        rw [show (-((k : ℝ) + 1) + 1 / 2) ^ 2 = ((k : ℝ) + 1 / 2) ^ 2 by ring,
          show (2 * -((k : ℝ) + 1) + 1) * z = -((2 * (k : ℝ) + 1) * z) by ring, Real.cos_neg]
      rw [hneg, two_mul]
    rw [hsqrt, hsum_nat, hsum_int]; ring
  rw [hlhs_eq, hrhs_eq] at h1
  exact h1.symm

/-- Hyperbolic `cosh` form of the second modular identity derived directly from `spectral_rep_KBM`.
-/
theorem second_modular_identity_cosh_via_KBM (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * (∑' n : ℤ, Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) *
        Real.cos ((2 * (n : ℝ) + 1) * z)) =
      Real.exp (-z ^ 2 / (Real.pi * t)) * ∑' n : ℤ, (-1 : ℝ) ^ n *
        Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.cosh (2 * (n : ℝ) * z / t) := by
  rw [second_modular_identity_gaussian_via_KBM z ht]
  have hs : Summable fun n : ℤ ↦
      (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.exp (-2 * (n : ℝ) * z / t) := by
    refine (summable_exp_neg_sq_add_linear (Real.pi / t) (-2 * z / t)
      (by positivity)).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine le_of_eq (congrArg Real.exp ?_)
    field_simp
  have hs_neg : Summable fun n : ℤ ↦
      (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.exp (2 * (n : ℝ) * z / t) := by
    refine ((Equiv.neg ℤ).summable_iff.mpr hs).congr fun n ↦ ?_
    change (-1 : ℝ) ^ (-n) * Real.exp (-Real.pi * ((-n : ℤ) : ℝ) ^ 2 / t) *
        Real.exp (-2 * ((-n : ℤ) : ℝ) * z / t) = _
    simp only [Int.cast_neg, zpow_neg, ← inv_zpow, inv_neg, inv_one, neg_sq]
    congr 2; ring
  have h1 : (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-(z + Real.pi * (n : ℝ)) ^ 2 / (Real.pi * t))) =
      Real.exp (-z ^ 2 / (Real.pi * t)) * ∑' n : ℤ,
        (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) *
          Real.exp (-2 * (n : ℝ) * z / t) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hexp : Real.exp (-(z + Real.pi * (n : ℝ)) ^ 2 / (Real.pi * t)) =
        Real.exp (-z ^ 2 / (Real.pi * t)) * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) *
          Real.exp (-2 * (n : ℝ) * z / t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
    rw [hexp]; ring
  have h2 : (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) *
        Real.exp (-2 * (n : ℝ) * z / t)) =
      ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) *
        Real.exp (2 * (n : ℝ) * z / t) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg, zpow_neg, ← inv_zpow, inv_neg, inv_one, neg_sq]
    congr 2; ring
  have havg : (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) *
        Real.exp (-2 * (n : ℝ) * z / t)) =
      ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) *
        Real.cosh (2 * (n : ℝ) * z / t) := by
    have hhalf : (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) *
          Real.exp (-2 * (n : ℝ) * z / t)) =
        ((∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) *
            Real.exp (-2 * (n : ℝ) * z / t)) +
          ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) *
            Real.exp (2 * (n : ℝ) * z / t)) / 2 := by
      rw [← h2]; ring
    rw [hhalf, ← hs.tsum_add hs_neg, ← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    rw [Real.cosh_eq, show -(2 * (n : ℝ) * z / t) = -2 * (n : ℝ) * z / t by ring]; ring
  rw [h1, havg]

/-- Second Jacobi theta modular identity (both hyperbolic `cosh` and shifted-Gaussian forms)
derived directly from `spectral_rep_KBM`. -/
theorem second_modular_identity_via_KBM (z : ℝ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t * (∑' n : ℤ, Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) *
        Real.cos ((2 * (n : ℝ) + 1) * z)) =
      Real.exp (-z ^ 2 / (Real.pi * t)) * ∑' n : ℤ, (-1 : ℝ) ^ n *
        Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.cosh (2 * (n : ℝ) * z / t)) ∧
    (Real.sqrt t * (∑' n : ℤ, Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) *
        Real.cos ((2 * (n : ℝ) + 1) * z)) =
      ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-(z + Real.pi * (n : ℝ)) ^ 2 / (Real.pi * t))) :=
  ⟨second_modular_identity_cosh_via_KBM z ht, second_modular_identity_gaussian_via_KBM z ht⟩

/-- Zero-argument $\theta_2 / \theta_4$ modular identities at both $t$ and $1 / t$ deduced from
`second_modular_identity_via_KBM`. -/
theorem theta2_theta4_zero_modular_via_KBM {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t * ∑' n : ℤ, Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) =
      ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t)) ∧
    (Real.sqrt t * ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) =
      ∑' n : ℤ, Real.exp (-Real.pi / t * ((n : ℝ) + 1 / 2) ^ 2)) := by
  have h243 : Real.sqrt t * ∑' n : ℤ, Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) =
      ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) := by
    simpa [mul_zero, zero_div, Real.cos_zero, Real.cosh_zero, Real.exp_zero] using
      second_modular_identity_cosh_via_KBM 0 ht
  refine ⟨h243, ?_⟩
  have hinv := second_modular_identity_cosh_via_KBM 0 (one_div_pos.mpr ht)
  rw [show -((0 : ℝ) ^ 2) / (Real.pi * (1 / t)) = 0 by ring, Real.exp_zero, one_mul,
    Real.sqrt_div zero_le_one, Real.sqrt_one] at hinv
  have hlhs : (∑' n : ℤ, Real.exp (-Real.pi * (1 / t) * ((n : ℝ) + 1 / 2) ^ 2) *
        Real.cos ((2 * (n : ℝ) + 1) * 0)) =
      ∑' n : ℤ, Real.exp (-Real.pi / t * ((n : ℝ) + 1 / 2) ^ 2) :=
    tsum_congr fun n ↦ by rw [mul_zero, Real.cos_zero, mul_one]; congr 1; ring
  have hrhs : (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 / (1 / t)) *
        Real.cosh (2 * (n : ℝ) * 0 / (1 / t))) =
      ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) :=
    tsum_congr fun n ↦ by
      rw [mul_zero, zero_div, Real.cosh_zero, mul_one]; congr 2; field_simp
  rw [hlhs, hrhs] at hinv
  have hs0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  set S₁ := ∑' n : ℤ, Real.exp (-Real.pi / t * ((n : ℝ) + 1 / 2) ^ 2)
  set S₂ := ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)
  have hmul : Real.sqrt t * (1 / Real.sqrt t) = 1 := mul_one_div_cancel hs0
  linear_combination S₁ * hmul - Real.sqrt t * hinv

/-! ### 3. Third Modular Identity from `spectral_rep_RBM` -/

/-- Evaluating $p_X(t; x, -1)$ collapses the two image sums into a single lattice Gaussian sum. -/
theorem lh1_eq (t x : ℝ) (ht : 0 < t) :
    pX t x (-1) =
      (1 / Real.sqrt (2 * Real.pi * t)) *
        ∑' n : ℤ, Real.exp (-(x + 1 + 4 * (n : ℝ)) ^ 2 / (2 * t)) := by
  rw [pX_apply, (summable_exp_sub_image x (-1) ht).tsum_add (summable_exp_add_image x (-1) ht)]
  have h1 : (∑' n : ℤ, Real.exp (-(x - -1 + 4 * (n : ℝ)) ^ 2 / (2 * t))) =
      ∑' n : ℤ, Real.exp (-(x + 1 + 4 * (n : ℝ)) ^ 2 / (2 * t)) :=
    tsum_congr fun n ↦ by congr 1; ring
  have h2 : (∑' n : ℤ, Real.exp (-(x + -1 + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))) =
      ∑' n : ℤ, Real.exp (-(x + 1 + 4 * (n : ℝ)) ^ 2 / (2 * t)) :=
    tsum_congr fun n ↦ by congr 1; ring
  rw [h1, h2]; ring

/-- Rewriting the reflected Brownian spectral sum at $y = -1$ as a bilateral sum over $\mathbb{Z}$.
-/
theorem lh2_eq (t x : ℝ) (ht : 0 < t) :
    (1 / 2) * (1 / 2 + ∑' n : ℕ, Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.cos ((n + 1 : ℝ) * Real.pi * (-1 + 1) / 2)) =
      (1 / 4) * ∑' n : ℤ, Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.cos ((n : ℝ) * Real.pi * (x + 1) / 2) := by
  let f : ℤ → ℝ := fun n ↦ Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
    Real.cos ((n : ℝ) * Real.pi * (x + 1) / 2)
  have hf_sum : Summable f := by
    refine (summable_exp_neg_sq_add_linear (Real.pi ^ 2 * t / 8) 0 (by positivity)).of_norm_bounded
      fun n ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
    rw [Real.exp_le_exp]; linarith [show -((n : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t =
      -(Real.pi ^ 2 * t / 8) * (n : ℝ) ^ 2 + 0 * (n : ℝ) by ring]
  have hsplit : ∑' n : ℤ, f n = f 0 + 2 * ∑' k : ℕ, f (k + 1 : ℕ) :=
    tsum_int_even_split hf_sum fun k ↦ by
      dsimp only [f]; push_cast
      rw [neg_sq, show -((k : ℝ) + 1) * Real.pi * (x + 1) / 2 =
          -(((k : ℝ) + 1) * Real.pi * (x + 1) / 2) by ring, Real.cos_neg]
  have hcos1 : ∀ n : ℕ, Real.cos ((n + 1 : ℝ) * Real.pi * (-1 + 1) / 2) = 1 := fun _ ↦ by simp
  have hf0 : f 0 = 1 := by simp [f]
  simp_rw [hcos1, mul_one]
  have hcast_f : (∑' k : ℕ, Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.cos ((k + 1 : ℝ) * Real.pi * (x + 1) / 2)) =
      ∑' k : ℕ, f (k + 1 : ℕ) := by
    refine tsum_congr fun k ↦ ?_
    simp [f, Nat.cast_add, Nat.cast_one]
  rw [hcast_f, hsplit, hf0]; ring

/-- Specializing `spectral_rep_RBM` at `y = -1`, `t = 8s / π`, and `z = π(x + 1) / 4`. -/
theorem lh3_eq (z : ℝ) {s : ℝ} (hs : 0 < s) :
    (1 / (4 * Real.sqrt s)) * Real.exp (-z ^ 2 / (Real.pi * s)) *
        ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / s) * Real.exp (-2 * (n : ℝ) * z / s) =
      (1 / 4) * ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * s) * Real.cos (2 * (n : ℝ) * z) := by
  let x : ℝ := 4 * z / Real.pi - 1
  have ht : 0 < 8 * s / Real.pi := by positivity
  have hrbm := spectral_rep_RBM x (-1) ht
  rw [lh1_eq (8 * s / Real.pi) x ht, lh2_eq (8 * s / Real.pi) x ht] at hrbm
  have hsqrt : Real.sqrt (2 * Real.pi * (8 * s / Real.pi)) = 4 * Real.sqrt s := by
    rw [show 2 * Real.pi * (8 * s / Real.pi) = 4 ^ 2 * s by
        field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hlhs_eq : (∑' n : ℤ, Real.exp (-(x + 1 + 4 * (n : ℝ)) ^ 2 / (2 * (8 * s / Real.pi)))) =
      Real.exp (-z ^ 2 / (Real.pi * s)) * ∑' n : ℤ,
        Real.exp (-Real.pi * (n : ℝ) ^ 2 / s) * Real.exp (-2 * (n : ℝ) * z / s) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    dsimp only [x]; field_simp; ring
  have hrhs_eq : (∑' n : ℤ, Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 / 8) * (8 * s / Real.pi)) *
        Real.cos ((n : ℝ) * Real.pi * (x + 1) / 2)) =
      ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * s) * Real.cos (2 * (n : ℝ) * z) := by
    refine tsum_congr fun n ↦ ?_
    have hexp : -((n : ℝ) ^ 2 * Real.pi ^ 2 / 8) * (8 * s / Real.pi) =
        -Real.pi * (n : ℝ) ^ 2 * s := by
      field_simp
    have harg : (n : ℝ) * Real.pi * (x + 1) / 2 = 2 * (n : ℝ) * z := by
      dsimp only [x]; field_simp; ring
    rw [hexp, harg]
  rw [hsqrt, hlhs_eq, hrhs_eq, ← mul_assoc] at hrbm
  exact hrbm

/-- Third Jacobi theta modular identity (both hyperbolic `cosh` and shifted-Gaussian forms)
derived directly from `spectral_rep_RBM`. -/
theorem third_modular_identity_via_RBM (z : ℝ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t * (∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) *
        Real.cos (2 * (n : ℝ) * z)) =
      Real.exp (-z ^ 2 / (Real.pi * t)) * ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) *
        Real.cosh (2 * (n : ℝ) * z / t)) ∧
    (Real.sqrt t * (∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) *
        Real.cos (2 * (n : ℝ) * z)) =
      ∑' n : ℤ, Real.exp (-(z + Real.pi * (n : ℝ)) ^ 2 / (Real.pi * t))) := by
  have h3 := lh3_eq z ht
  have hsum : Summable fun n : ℤ ↦
      Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.exp (-2 * (n : ℝ) * z / t) := by
    refine (summable_exp_neg_sq_add_linear (Real.pi / t) (-2 * z / t) (by positivity)).congr
      fun n ↦ ?_
    rw [← Real.exp_add]; congr 1; ring
  have hsum_neg : Summable fun n : ℤ ↦
      Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.exp (2 * (n : ℝ) * z / t) := by
    refine ((Equiv.neg ℤ).summable_iff.mpr hsum).congr fun n ↦ ?_
    change Real.exp (-Real.pi * ((-n : ℤ) : ℝ) ^ 2 / t) *
        Real.exp (-2 * ((-n : ℤ) : ℝ) * z / t) = _
    simp only [Int.cast_neg, neg_sq]; congr 2; ring
  have hsym : (∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) *
        Real.exp (-2 * (n : ℝ) * z / t)) =
      ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.exp (2 * (n : ℝ) * z / t) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg, neg_sq]; congr 2; ring
  have hcosh : (∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) *
        Real.exp (-2 * (n : ℝ) * z / t)) =
      ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.cosh (2 * (n : ℝ) * z / t) := by
    have hhalf : (∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) *
          Real.exp (-2 * (n : ℝ) * z / t)) =
        ((∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.exp (-2 * (n : ℝ) * z / t)) +
          ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) *
            Real.exp (2 * (n : ℝ) * z / t)) / 2 := by
      rw [← hsym]; ring
    rw [hhalf, ← hsum.tsum_add hsum_neg, ← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    rw [Real.cosh_eq, show -(2 * (n : ℝ) * z / t) = -2 * (n : ℝ) * z / t by ring]; ring
  have hgauss : Real.exp (-z ^ 2 / (Real.pi * t)) *
        (∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.exp (-2 * (n : ℝ) * z / t)) =
      ∑' n : ℤ, Real.exp (-(z + Real.pi * (n : ℝ)) ^ 2 / (Real.pi * t)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    field_simp; ring
  have hscaled : Real.sqrt t * (∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) *
        Real.cos (2 * (n : ℝ) * z)) =
      Real.exp (-z ^ 2 / (Real.pi * t)) * ∑' n : ℤ,
        Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.exp (-2 * (n : ℝ) * z / t) := by
    have hs0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    set S₁ := ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) * Real.cos (2 * (n : ℝ) * z)
    set S₂ := ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.exp (-2 * (n : ℝ) * z / t)
    have hinv : (1 / (4 * Real.sqrt t)) * (4 * Real.sqrt t) = 1 := by field_simp [hs0]
    linear_combination -4 * Real.sqrt t * h3 + Real.exp (-z ^ 2 / (Real.pi * t)) * S₂ * hinv
  exact ⟨by rwa [hcosh] at hscaled, by rwa [hgauss] at hscaled⟩

/-- Jacobi's $\theta_3$ zero-argument modular identity
$\sqrt{t}\sum_{n\in\mathbb{Z}} e^{-\pi n^2 t} = \sum_{n\in\mathbb{Z}} e^{-\pi n^2/t}$
proved directly from `third_modular_identity_via_RBM`. -/
theorem theta3_zero_modular_via_RBM {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) =
      ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) := by
  simpa [mul_zero, zero_div, Real.cos_zero, Real.cosh_zero, Real.exp_zero] using
    (third_modular_identity_via_RBM 0 ht).1

/-- Biane–Pitman–Yor shifted-lattice Gaussian identity proved directly from
`third_modular_identity_via_RBM` via $z = \pi r$ and $t = \pi v$. -/
theorem biane_lattice_via_RBM (r : ℝ) {v : ℝ} (hv : 0 < v) :
    (1 / Real.sqrt (Real.pi * v)) * ∑' n : ℤ, Real.exp (-(r + (n : ℝ)) ^ 2 / v) =
      ∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 * Real.pi ^ 2 * v) *
        Real.cos (2 * (n : ℝ) * Real.pi * r) := by
  have hpv : 0 < Real.pi * v := mul_pos Real.pi_pos hv
  have h := (third_modular_identity_via_RBM (Real.pi * r) hpv).2
  have hlhs : (∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * (Real.pi * v)) *
        Real.cos (2 * (n : ℝ) * (Real.pi * r))) =
      ∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 * Real.pi ^ 2 * v) *
        Real.cos (2 * (n : ℝ) * Real.pi * r) :=
    tsum_congr fun n ↦ by
      congr 1
      · congr 1; ring
      · congr 1; ring
  have hrhs : (∑' n : ℤ, Real.exp (-(Real.pi * r + Real.pi * (n : ℝ)) ^ 2 /
        (Real.pi * (Real.pi * v)))) =
      ∑' n : ℤ, Real.exp (-(r + (n : ℝ)) ^ 2 / v) :=
    tsum_congr fun n ↦ by congr 1; field_simp
  rw [hlhs, hrhs] at h
  have hsq : Real.sqrt (Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr hpv).ne'
  set S₁ := ∑' n : ℤ, Real.exp (-(r + (n : ℝ)) ^ 2 / v)
  set S₂ := ∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 * Real.pi ^ 2 * v) *
    Real.cos (2 * (n : ℝ) * Real.pi * r)
  have hinv : (1 / Real.sqrt (Real.pi * v)) * Real.sqrt (Real.pi * v) = 1 :=
    one_div_mul_cancel hsq
  linear_combination -(1 / Real.sqrt (Real.pi * v)) * h + S₂ * hinv

/-! ### 4. Fourth Modular Identity from `spectral_rep_RBM` -/

/-- Evaluating `spectral_rep_RBM` at `y = 1` as a bilateral alternating cosine sum. -/
theorem lh11_eq (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (1 / (2 * Real.sqrt (2 * Real.pi * t))) * ∑' n : ℤ,
        (Real.exp (-(x + 4 * (n : ℝ) - 1) ^ 2 / (2 * t)) +
          Real.exp (-(x + 4 * (n : ℝ) + 3) ^ 2 / (2 * t))) =
      (1 / 4) * ∑' n : ℤ, (-1 : ℝ) ^ n *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.cos ((n : ℝ) * Real.pi * (x + 1) / 2) := by
  have hrbm := spectral_rep_RBM x 1 ht
  rw [pX_apply] at hrbm
  have hlhs : (∑' n : ℤ, (Real.exp (-(x - 1 + 4 * (n : ℝ)) ^ 2 / (2 * t)) +
        Real.exp (-(x + 1 + 4 * (n : ℝ) + 2) ^ 2 / (2 * t)))) =
      ∑' n : ℤ, (Real.exp (-(x + 4 * (n : ℝ) - 1) ^ 2 / (2 * t)) +
        Real.exp (-(x + 4 * (n : ℝ) + 3) ^ 2 / (2 * t))) :=
    tsum_congr fun n ↦ by
      congr 1
      · congr 1; ring
      · congr 1; ring
  let f : ℤ → ℝ := fun n ↦ (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
    Real.cos ((n : ℝ) * Real.pi * (x + 1) / 2)
  have hf_sum : Summable f := by
    refine (summable_exp_neg_sq_add_linear (Real.pi ^ 2 * t / 8) 0 (by positivity)).of_norm_bounded
      fun n ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
    rw [Real.exp_le_exp]; linarith [show -((n : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t =
      -(Real.pi ^ 2 * t / 8) * (n : ℝ) ^ 2 + 0 * (n : ℝ) by ring]
  have hsplit : ∑' n : ℤ, f n = f 0 + 2 * ∑' k : ℕ, f (k + 1 : ℕ) :=
    tsum_int_even_split hf_sum fun k ↦ by
      dsimp only [f]; push_cast
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one, neg_sq,
        show -((k : ℝ) + 1) * Real.pi * (x + 1) / 2 =
          -(((k : ℝ) + 1) * Real.pi * (x + 1) / 2) by ring, Real.cos_neg]
  have hcos1 : ∀ n : ℕ, Real.cos ((n + 1 : ℝ) * Real.pi * (1 + 1) / 2) = (-1 : ℝ) ^ (n + 1) := by
    intro n
    rw [show (n + 1 : ℝ) * Real.pi * (1 + 1) / 2 = ((n + 1 : ℕ) : ℝ) * Real.pi by
      push_cast; ring, Real.cos_nat_mul_pi]
  have hterm : (∑' n : ℕ, Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.cos ((n + 1 : ℝ) * Real.pi * (1 + 1) / 2)) =
      ∑' k : ℕ, f (k + 1 : ℕ) := by
    refine tsum_congr fun n ↦ ?_
    rw [hcos1 n]
    dsimp only [f]
    rw [zpow_natCast]
    push_cast
    ring
  have hf0 : f 0 = 1 := by simp [f]
  rw [hlhs, hterm] at hrbm
  change _ = (1 / 4) * ∑' n : ℤ, f n
  rw [hrbm, hsplit, hf0]; ring

/-- Fourth Jacobi theta modular identity (both hyperbolic `cosh` and shifted-Gaussian forms)
derived directly from `spectral_rep_RBM`. -/
theorem fourth_modular_identity_via_RBM (z : ℝ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t * (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) *
        Real.cos (2 * (n : ℝ) * z)) =
      Real.exp (-z ^ 2 / (Real.pi * t)) * ∑' n : ℤ,
        Real.exp (-Real.pi / t * ((n : ℝ) + 1 / 2) ^ 2) *
        Real.cosh ((2 * (n : ℝ) + 1) * z / t)) ∧
    (Real.sqrt t * (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) *
        Real.cos (2 * (n : ℝ) * z)) =
      ∑' n : ℤ, Real.exp (-(z + Real.pi * ((n : ℝ) + 1 / 2)) ^ 2 / (Real.pi * t))) := by
  let x : ℝ := 4 * z / Real.pi - 1
  have ht' : 0 < 8 * t / Real.pi := by positivity
  have h11 := lh11_eq x ht'
  have hsqrt : Real.sqrt (2 * Real.pi * (8 * t / Real.pi)) = 4 * Real.sqrt t := by
    rw [show 2 * Real.pi * (8 * t / Real.pi) = 4 ^ 2 * t by
        field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hs_ev : Summable fun n : ℤ ↦
      Real.exp (-(x + 4 * (n : ℝ) - 1) ^ 2 / (2 * (8 * t / Real.pi))) :=
    (summable_exp_four_shift (x - 1) ht').congr fun n ↦ by congr 1; ring
  have hs_od : Summable fun n : ℤ ↦
      Real.exp (-(x + 4 * (n : ℝ) + 3) ^ 2 / (2 * (8 * t / Real.pi))) :=
    (summable_exp_four_shift (x + 3) ht').congr fun n ↦ by congr 1; ring
  have hlhs_collapse :
      (∑' n : ℤ, (Real.exp (-(x + 4 * (n : ℝ) - 1) ^ 2 / (2 * (8 * t / Real.pi))) +
          Real.exp (-(x + 4 * (n : ℝ) + 3) ^ 2 / (2 * (8 * t / Real.pi))))) =
        2 * ∑' m : ℤ, Real.exp (-(z + Real.pi * ((m : ℝ) + 1 / 2)) ^ 2 / (Real.pi * t)) := by
    rw [hs_ev.tsum_add hs_od]
    have hshift : (∑' n : ℤ, Real.exp (-(x + 4 * (n : ℝ) + 3) ^ 2 / (2 * (8 * t / Real.pi)))) =
        ∑' n : ℤ, Real.exp (-(x + 4 * (n : ℝ) - 1) ^ 2 / (2 * (8 * t / Real.pi))) := by
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq
        (fun n : ℤ ↦ Real.exp (-(x + 4 * (n : ℝ) - 1) ^ 2 / (2 * (8 * t / Real.pi))))]
      refine tsum_congr fun n ↦ ?_
      change Real.exp (-(x + 4 * (n : ℝ) + 3) ^ 2 / (2 * (8 * t / Real.pi))) =
        Real.exp (-(x + 4 * ((n + 1 : ℤ) : ℝ) - 1) ^ 2 / (2 * (8 * t / Real.pi)))
      push_cast; congr 1; ring
    rw [hshift, ← two_mul]
    congr 1
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq
      (fun n : ℤ ↦ Real.exp (-(x + 4 * (n : ℝ) - 1) ^ 2 / (2 * (8 * t / Real.pi))))]
    refine tsum_congr fun m ↦ ?_
    change Real.exp (-(x + 4 * ((m + 1 : ℤ) : ℝ) - 1) ^ 2 / (2 * (8 * t / Real.pi))) =
      Real.exp (-(z + Real.pi * ((m : ℝ) + 1 / 2)) ^ 2 / (Real.pi * t))
    dsimp only [x]; push_cast; congr 1; field_simp; ring
  have hrhs_eq : (∑' n : ℤ, (-1 : ℝ) ^ n *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 / 8) * (8 * t / Real.pi)) *
        Real.cos ((n : ℝ) * Real.pi * (x + 1) / 2)) =
      ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) *
        Real.cos (2 * (n : ℝ) * z) := by
    refine tsum_congr fun n ↦ ?_
    have hexp : -((n : ℝ) ^ 2 * Real.pi ^ 2 / 8) * (8 * t / Real.pi) =
        -Real.pi * (n : ℝ) ^ 2 * t := by
      field_simp
    have harg : (n : ℝ) * Real.pi * (x + 1) / 2 = 2 * (n : ℝ) * z := by
      dsimp only [x]; field_simp; ring
    rw [hexp, harg]
  rw [hsqrt, hlhs_collapse, hrhs_eq] at h11
  have hgauss_eq : Real.sqrt t * (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) *
        Real.cos (2 * (n : ℝ) * z)) =
      ∑' m : ℤ, Real.exp (-(z + Real.pi * ((m : ℝ) + 1 / 2)) ^ 2 / (Real.pi * t)) := by
    have ht0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    set S₁ := ∑' m : ℤ, Real.exp (-(z + Real.pi * ((m : ℝ) + 1 / 2)) ^ 2 / (Real.pi * t))
    set S₂ := ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) *
      Real.cos (2 * (n : ℝ) * z)
    have hinv : (1 / (2 * (4 * Real.sqrt t))) * (4 * Real.sqrt t) * 2 = 1 := by field_simp [ht0]
    linear_combination -4 * Real.sqrt t * h11 + S₁ * hinv
  have hsum_neg : Summable fun m : ℤ ↦
      Real.exp (-Real.pi / t * ((m : ℝ) + 1 / 2) ^ 2) *
        Real.exp (-(2 * (m : ℝ) + 1) * z / t) := by
    refine ((summable_exp_neg_sq_add_linear (Real.pi / t) (-((Real.pi + 2 * z) / t))
      (by positivity)).mul_left (Real.exp (-(Real.pi / (4 * t) + z / t)))).congr fun m ↦ ?_
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    field_simp; ring
  let e_inv : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))
  have hsum_pos : Summable fun m : ℤ ↦
      Real.exp (-Real.pi / t * ((m : ℝ) + 1 / 2) ^ 2) *
        Real.exp ((2 * (m : ℝ) + 1) * z / t) := by
    refine (e_inv.summable_iff.mpr hsum_neg).congr fun m ↦ ?_
    change Real.exp (-Real.pi / t * (((-m + -1 : ℤ) : ℝ) + 1 / 2) ^ 2) *
        Real.exp (-(2 * (((-m + -1 : ℤ) : ℝ)) + 1) * z / t) = _
    push_cast
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hsym : (∑' m : ℤ, Real.exp (-Real.pi / t * ((m : ℝ) + 1 / 2) ^ 2) *
        Real.exp (-(2 * (m : ℝ) + 1) * z / t)) =
      ∑' m : ℤ, Real.exp (-Real.pi / t * ((m : ℝ) + 1 / 2) ^ 2) *
        Real.exp ((2 * (m : ℝ) + 1) * z / t) := by
    rw [← e_inv.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    change Real.exp (-Real.pi / t * (((-m + -1 : ℤ) : ℝ) + 1 / 2) ^ 2) *
        Real.exp (-(2 * (((-m + -1 : ℤ) : ℝ)) + 1) * z / t) = _
    push_cast
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hfactor : (∑' m : ℤ, Real.exp (-(z + Real.pi * ((m : ℝ) + 1 / 2)) ^ 2 / (Real.pi * t))) =
      Real.exp (-z ^ 2 / (Real.pi * t)) * ∑' m : ℤ,
        Real.exp (-Real.pi / t * ((m : ℝ) + 1 / 2) ^ 2) *
          Real.exp (-(2 * (m : ℝ) + 1) * z / t) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    field_simp; ring
  have hcosh : (∑' m : ℤ, Real.exp (-Real.pi / t * ((m : ℝ) + 1 / 2) ^ 2) *
        Real.exp (-(2 * (m : ℝ) + 1) * z / t)) =
      ∑' m : ℤ, Real.exp (-Real.pi / t * ((m : ℝ) + 1 / 2) ^ 2) *
        Real.cosh ((2 * (m : ℝ) + 1) * z / t) := by
    have hhalf : (∑' m : ℤ, Real.exp (-Real.pi / t * ((m : ℝ) + 1 / 2) ^ 2) *
          Real.exp (-(2 * (m : ℝ) + 1) * z / t)) =
        ((∑' m : ℤ, Real.exp (-Real.pi / t * ((m : ℝ) + 1 / 2) ^ 2) *
            Real.exp (-(2 * (m : ℝ) + 1) * z / t)) +
          ∑' m : ℤ, Real.exp (-Real.pi / t * ((m : ℝ) + 1 / 2) ^ 2) *
            Real.exp ((2 * (m : ℝ) + 1) * z / t)) / 2 := by
      rw [← hsym]; ring
    rw [hhalf, ← hsum_neg.tsum_add hsum_pos, ← tsum_div_const]
    refine tsum_congr fun m ↦ ?_
    rw [Real.cosh_eq, show -((2 * (m : ℝ) + 1) * z / t) = -(2 * (m : ℝ) + 1) * z / t by ring]
    ring
  exact ⟨by rw [hgauss_eq, hfactor, hcosh], hgauss_eq⟩

/-- Complex substitution $t = 1 / s$ and $z = i x / s$ deriving the fourth modular identity at
$(x, s)$ from the complex second modular identity ($s > 0$). -/
theorem fourth_modular_from_second_via_complex (x : ℝ) {s : ℝ} (hs : 0 < s) :
    Real.sqrt s *
        (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * s) *
          Real.cos (2 * (n : ℝ) * x)) =
      Real.exp (-x ^ 2 / (Real.pi * s)) *
        ∑' n : ℤ, Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.cosh ((2 * (n : ℝ) + 1) * x / s) :=
  fourth_modular_identity_from_second x hs

end Papers.arxiv_2303_05942
