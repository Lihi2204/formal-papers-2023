module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v1), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17494.Theorem2RDM
public import Papers.arxiv_2303_17494.ExactDynamics

import PaperLib.Analysis.Fourier.TwistedLattice
import Mathlib.Analysis.PSeries

/-!
# Counterexamples to Source Discrepancies in `ρ_S^{cumul}` and Theorem 2 (§4.1 & §4.3)

Formalizes concrete genuine-carrier counterexamples to the two source discrepancies in
Sections 4.1 and 4.3 of Etienne Granet, *"Wavelet representation of hardcore bosons"*,
`arXiv:2303.17494v1`, under standard Lean axioms:

1. `theorem2_transposed_arg_counterexample`: refutes the transposed argument order
   `ψ_t(α_{q_i}, x_i) ψ_t(α_{q_j}, y_i)^*` stated in `Eq. (633)` of `main.tex` against the true
   Theorem 2 expression `ψ_t(x_i, α_{q_i}) ψ_t(y_i, α_{q_j})^*` (`Eq. 682`) at `v = 0`,
   `L = 2π`, `n = 3`, `t = π / 2`, `N = 2` (even), `M = 1`, `S = {0}`, `α₀ = ![⟨0, 0⟩, ⟨1, 0⟩]`,
   `x = ![⟨0, 0⟩]`, `y = ![⟨0, 1⟩]`.
2. `cumulativeRDM_unsigned_sorted_counterexample`: refutes the unsigned canonical sorted-subset
   expression `∑_R ⟨|sort(x ∪ R)⟩, Ψ⟩ ⟨Ψ, |sort(y ∪ R)⟩⟩` (`Eq. 587`) against `cumulativeRDMState`
   (`Eq. 649`) at `N = 2`, `M = 1`, `n = 2`, `S = {0}`, `x = ![⟨0, 2⟩] ≠ ![⟨0, 0⟩] = y`, giving
   `-1 / 2 ≠ 1 / 2`.

## Source correspondence

In `main.tex` (`arXiv:2303.17494v1`):
* §4.3, `Eq. (633)` vs `Eq. (682)`: `theorem2_transposed_arg_counterexample`.
* §4.1, `Eq. (587)` vs `Eq. (649)`: `cumulativeRDM_unsigned_sorted_counterexample`.
-/

public section

noncomputable section

open Complex Filter Set
open scoped Real Topology InnerProductSpace

namespace Papers.arxiv_2303_17494

/-! ### 1. Counterexample to Transposed Arguments in `Eq. 633` (`Theorem 2`) -/

private lemma exp_I_mul_real_eq (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) = (Real.cos r : ℂ) + (Real.sin r : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

private lemma four_case_ringPhase_identity (m : ℤ) :
    Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (((m : ℝ) + 1 / 2 : ℝ) : ℂ) ^ 2) =
      (Complex.exp (-Complex.I * Real.pi / 8) / Real.sqrt 2) *
        (Complex.exp (Complex.I * (Real.pi / 2) * ((m : ℂ) + 1 / 2)) +
          Complex.exp (-Complex.I * (Real.pi / 2) * ((m : ℂ) + 1 / 2))) := by
  have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have hr2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt two_pos.le]; norm_num
  have hsq : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (((m : ℝ) + 1 / 2 : ℝ) : ℂ) ^ 2 =
      (-Complex.I * Real.pi / 8) + (-Complex.I * ((m * (m + 1) : ℤ) : ℂ) * (Real.pi / 2)) := by
    push_cast; ring
  have hpi4_p : Complex.exp (Complex.I * (Real.pi / 2) * ((m : ℂ) + 1 / 2)) =
      ((1 + Complex.I) / Real.sqrt 2) * Complex.exp (Complex.I * (m : ℂ) * (Real.pi / 2)) := by
    rw [show Complex.I * (Real.pi / 2) * ((m : ℂ) + 1 / 2) =
        Complex.I * ((Real.pi / 4 : ℝ) : ℂ) + Complex.I * (m : ℂ) * (Real.pi / 2) by
        push_cast; ring, Complex.exp_add]
    congr 1
    rw [exp_I_mul_real_eq, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; field_simp [hr2]; rw [hr2_sq]
  have hpi4_m : Complex.exp (-Complex.I * (Real.pi / 2) * ((m : ℂ) + 1 / 2)) =
      ((1 - Complex.I) / Real.sqrt 2) * Complex.exp (-Complex.I * (m : ℂ) * (Real.pi / 2)) := by
    rw [show -Complex.I * (Real.pi / 2) * ((m : ℂ) + 1 / 2) =
        Complex.I * ((-Real.pi / 4 : ℝ) : ℂ) + (-Complex.I * (m : ℂ) * (Real.pi / 2)) by
        push_cast; ring, Complex.exp_add]
    congr 1
    rw [exp_I_mul_real_eq, neg_div, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; field_simp [hr2]; rw [hr2_sq]; ring
  rw [hsq, Complex.exp_add, hpi4_p, hpi4_m]
  have hmod : Complex.exp (-Complex.I * ((m * (m + 1) : ℤ) : ℂ) * (Real.pi / 2)) =
      ((1 + Complex.I) / 2) * Complex.exp (Complex.I * (m : ℂ) * (Real.pi / 2)) +
        ((1 - Complex.I) / 2) * Complex.exp (-Complex.I * (m : ℂ) * (Real.pi / 2)) := by
    let r : ℤ := m % 4
    let q : ℤ := m / 4
    have hm_eq : m = 4 * q + r := by omega
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    have h1 : Complex.exp (Complex.I * (m : ℂ) * (Real.pi / 2)) =
        Complex.exp (Complex.I * (r : ℂ) * (Real.pi / 2)) := by
      have harg : Complex.I * (m : ℂ) * (Real.pi / 2) =
          Complex.I * (r : ℂ) * (Real.pi / 2) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hm_eq]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h2 : Complex.exp (-Complex.I * (m : ℂ) * (Real.pi / 2)) =
        Complex.exp (-Complex.I * (r : ℂ) * (Real.pi / 2)) := by
      have harg : -Complex.I * (m : ℂ) * (Real.pi / 2) =
          -Complex.I * (r : ℂ) * (Real.pi / 2) + (-q : ℤ) * (2 * Real.pi * Complex.I) := by
        rw [hm_eq]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h3 : Complex.exp (-Complex.I * ((m * (m + 1) : ℤ) : ℂ) * (Real.pi / 2)) =
        Complex.exp (-Complex.I * ((r * (r + 1) : ℤ) : ℂ) * (Real.pi / 2)) := by
      let d : ℤ := -(q * (4 * q + 2 * r + 1))
      have harg : -Complex.I * ((m * (m + 1) : ℤ) : ℂ) * (Real.pi / 2) =
          -Complex.I * ((r * (r + 1) : ℤ) : ℂ) * (Real.pi / 2) +
            (d : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hm_eq]; dsimp [d]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h1, h2, h3]
    have hexp_half : Complex.exp (Complex.I * (Real.pi / 2)) = Complex.I := by
      rw [mul_comm, Complex.exp_pi_div_two_mul_I]
    have hexp_nhalf : Complex.exp (-Complex.I * (Real.pi / 2)) = -Complex.I := by
      rw [show -Complex.I * (Real.pi / 2 : ℂ) = Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) by
          push_cast; ring, exp_I_mul_real_eq, neg_div]
      simp [Real.cos_neg, Real.sin_neg]
    rcases hr_cases with hr | hr | hr | hr <;> rw [hr]
    · simp only [Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one]; ring
    · rw [show -Complex.I * ((1 * (1 + 1) : ℤ) : ℂ) * (Real.pi / 2) = -(Real.pi * Complex.I) by
          push_cast; ring,
        show Complex.I * ((1 : ℤ) : ℂ) * (Real.pi / 2) = Complex.I * (Real.pi / 2) by
          push_cast; ring,
        show -Complex.I * ((1 : ℤ) : ℂ) * (Real.pi / 2) = -Complex.I * (Real.pi / 2) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, hexp_half, hexp_nhalf]
      ring_nf; simp [Complex.I_sq]
    · rw [show -Complex.I * ((2 * (2 + 1) : ℤ) : ℂ) * (Real.pi / 2) =
          -(Real.pi * Complex.I) + (-1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_neg,
        Complex.exp_pi_mul_I,
        show Complex.I * ((2 : ℤ) : ℂ) * (Real.pi / 2) = Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I,
        show -Complex.I * ((2 : ℤ) : ℂ) * (Real.pi / 2) = -(Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    · rw [show -Complex.I * ((3 * (3 + 1) : ℤ) : ℂ) * (Real.pi / 2) =
          (-3 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I,
        show Complex.I * ((3 : ℤ) : ℂ) * (Real.pi / 2) =
          -Complex.I * (Real.pi / 2) + (1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hexp_nhalf,
        show -Complex.I * ((3 : ℤ) : ℂ) * (Real.pi / 2) =
          Complex.I * (Real.pi / 2) + (-1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hexp_half]
      ring_nf; simp [Complex.I_sq]
  rw [hmod]
  field_simp [hr2]
  rw [hr2_sq]
  ring

private lemma summable_exp_div_half_sq (x : ℝ) :
    Summable fun m : ℤ ↦
      Complex.exp (Complex.I * (x : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) /
        ((m : ℂ) + (1 / 2 : ℝ)) ^ 2 :=
  TwistedLattice.summable_exp_mul_div_add_sq (by norm_num) (by norm_num) x

private lemma tsum_exp_div_half_sq (x : ℝ) :
    (∑' m : ℤ,
      Complex.exp (Complex.I * (x : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) /
        ((m : ℂ) + (1 / 2 : ℝ)) ^ 2) =
      (Real.pi : ℂ) ^ 2 *
          Complex.exp (Real.pi * Complex.I * ((⌊x / (2 * Real.pi) + 1 / 2⌋ : ℤ) : ℂ)) +
        (Complex.I * Real.pi) *
          ((x : ℂ) - 2 * Real.pi * ((⌊x / (2 * Real.pi) + 1 / 2⌋ : ℤ) : ℂ)) *
          Complex.exp (Real.pi * Complex.I * (((⌊x / (2 * Real.pi)⌋ : ℤ) : ℂ) + 1 / 2)) := by
  have h := TwistedLattice.tsum_exp_mul_div_add_sq (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num) x
  have hsin : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [hsin] at h
  convert h using 1
  push_cast
  simp only [div_one]
  congr 1
  · congr 2; ring
  · congr 2; ring

private lemma tsum_exp_div_half_sq_neg (x : ℝ) :
    (∑' m : ℤ,
      Complex.exp (Complex.I * ((-x : ℝ) : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) /
        ((m : ℂ) + (1 / 2 : ℝ)) ^ 2) =
      ∑' m : ℤ,
        Complex.exp (Complex.I * (x : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) /
          ((m : ℂ) + (1 / 2 : ℝ)) ^ 2 := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun m ↦ -1 - m
      invFun := fun m ↦ -1 - m
      left_inv := fun m ↦ by dsimp; omega
      right_inv := fun m ↦ by dsimp; omega }
  rw [← e.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have hm : ((e m : ℤ) : ℂ) + (1 / 2 : ℝ) = -(((m : ℂ) + (1 / 2 : ℝ))) := by
    dsimp [e]; push_cast; ring
  rw [hm, neg_sq]
  congr 2; push_cast; ring

private lemma hasSum_symm_Icc_tendsto {f : ℤ → ℂ} {s : ℂ} (hf : HasSum f s) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, f m) atTop (nhds s) := by
  refine hf.comp ?_
  change Tendsto (fun M : ℕ ↦ Finset.Icc (-(M : ℤ)) M) atTop atTop
  rw [Filter.tendsto_atTop_atTop]
  intro t
  refine ⟨t.sup (fun m : ℤ ↦ m.natAbs), fun M hM m hm ↦ ?_⟩
  rw [Finset.mem_Icc]
  have habs : m.natAbs ≤ M := (Finset.le_sup hm).trans hM
  omega

private lemma summable_exp_div_sub_three_mul (x : ℝ) :
    Summable fun m : ℤ ↦
      Complex.exp (Complex.I * (x : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) /
        ((((m : ℂ) + (1 / 2 : ℝ)) - 3) * ((m : ℂ) + (1 / 2 : ℝ))) := by
  have hbase : Summable fun m : ℤ ↦ (16 : ℝ) / (((m : ℝ) + 1 / 2) ^ 2) := by
    have hsq := (summable_exp_div_half_sq 0).norm
    refine (hsq.mul_left 16).congr fun m ↦ ?_
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, norm_div, norm_one,
      norm_pow]
    have hnorm : ‖((m : ℂ) + ((1 / 2 : ℝ) : ℂ))‖ = |(m : ℝ) + 1 / 2| := by
      rw [show ((m : ℂ) + ((1 / 2 : ℝ) : ℂ)) = (((m : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, sq_abs]; ring
  refine Summable.of_norm_bounded_eventually (g := fun m : ℤ ↦ (16 : ℝ) / ((m : ℝ) + 1 / 2) ^ 2)
    hbase ?_
  rw [Filter.eventually_cofinite]
  refine (Finset.Icc (-10 : ℤ) 10).finite_toSet.subset fun m hm ↦ ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc] at hm ⊢
  by_contra hnot
  apply hm
  rw [norm_div, norm_mul,
    show Complex.I * (x : ℂ) * ((m : ℂ) + (1 / 2 : ℝ)) =
      (((x * ((m : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
  have h1 : ‖((m : ℂ) + ((1 / 2 : ℝ) : ℂ))‖ = |(m : ℝ) + 1 / 2| := by
    rw [show ((m : ℂ) + ((1 / 2 : ℝ) : ℂ)) = (((m : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖((m : ℂ) + ((1 / 2 : ℝ) : ℂ)) - 3‖ = |(m : ℝ) + 1 / 2 - 3| := by
    rw [show ((m : ℂ) + ((1 / 2 : ℝ) : ℂ)) - 3 = (((m : ℝ) + 1 / 2 - 3 : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
  rw [h1, h2]
  have hcases : m ≤ -11 ∨ 11 ≤ m := by omega
  have hlarge : |(m : ℝ) + 1 / 2| ≤ 4 * |(m : ℝ) + 1 / 2 - 3| := by
    rcases hcases with hle | hge
    · have hm' : (m : ℝ) ≤ -11 := by exact_mod_cast hle
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    · have hm' : (11 : ℝ) ≤ m := by exact_mod_cast hge
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  have hpos1 : 0 < |(m : ℝ) + 1 / 2| := abs_pos.mpr (by
    rcases hcases with hle | hge
    · have hm' : (m : ℝ) ≤ -11 := by exact_mod_cast hle
      linarith
    · have hm' : (11 : ℝ) ≤ m := by exact_mod_cast hge
      linarith)
  have hpos2 : 0 < |(m : ℝ) + 1 / 2 - 3| := by linarith
  rw [div_le_div_iff₀ (mul_pos hpos2 hpos1) (sq_pos_of_ne_zero (by
    intro h0; exact hpos1.ne' (by rw [h0, abs_zero])))]
  calc 1 * ((m : ℝ) + 1 / 2) ^ 2 = |(m : ℝ) + 1 / 2| * |(m : ℝ) + 1 / 2| := by
        rw [one_mul, ← sq, sq_abs]
    _ ≤ (4 * |(m : ℝ) + 1 / 2 - 3|) * |(m : ℝ) + 1 / 2| :=
        mul_le_mul_of_nonneg_right hlarge (le_of_lt hpos1)
    _ ≤ 16 * (|(m : ℝ) + 1 / 2 - 3| * |(m : ℝ) + 1 / 2|) := by
        nlinarith [mul_pos hpos2 hpos1]

private lemma sum_Icc_triple (g : ℤ → ℂ) (a : ℤ) :
    ∑ m ∈ Finset.Icc a (a + 2), g m = g a + g (a + 1) + g (a + 2) := by
  have h1 : Finset.Icc a (a + 2) = insert (a + 2) (Finset.Icc a (a + 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2 : Finset.Icc a (a + 1) = insert (a + 1) (Finset.Icc a a) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    Finset.Icc_self, Finset.sum_singleton]
  ring

private lemma tsum_exp_div_sub_three_mul {x : ℝ} (hx : ∀ k : ℤ, x ≠ 2 * Real.pi * k) :
    (∑' m : ℤ,
      Complex.exp (Complex.I * (x : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) /
        ((((m : ℂ) + (1 / 2 : ℝ)) - 3) * ((m : ℂ) + (1 / 2 : ℝ)))) =
      ((Complex.exp (3 * Complex.I * (x : ℂ)) - 1) / 3) *
        (Real.pi * Complex.exp (Real.pi * Complex.I *
          (((⌊x / (2 * Real.pi)⌋ : ℤ) : ℂ) + 1 / 2))) := by
  set f : ℤ → ℂ := fun m ↦
    Complex.exp (Complex.I * (x : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) /
      ((((m : ℂ) + (1 / 2 : ℝ)) - 3) * ((m : ℂ) + (1 / 2 : ℝ)))
  set g : ℤ → ℂ := fun m ↦
    Complex.exp (Complex.I * (x : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) / ((m : ℂ) + (1 / 2 : ℝ))
  have htend1 : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, f m) atTop (nhds (∑' m, f m)) :=
    hasSum_symm_Icc_tendsto (summable_exp_div_sub_three_mul x).hasSum
  have hbase := TwistedLattice.tendsto_sum_exp_mul_div_add (θ := (1 / 2 : ℝ)) (x := x)
    (by norm_num) (by norm_num) hx
  have hsin : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [hsin] at hbase
  set L : ℂ := Real.pi *
    Complex.exp (Real.pi * Complex.I * (((⌊x / (2 * Real.pi)⌋ : ℤ) : ℂ) + 1 / 2))
  have hbase' : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, g m) atTop (nhds L) := by
    convert hbase using 1
    dsimp [L]; push_cast; simp only [div_one]; congr 3; ring
  have htail_pos (c : ℤ) : Tendsto (fun M : ℕ ↦ g ((M : ℤ) + c)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun M : ℕ ↦ 1 / ((M : ℝ) + (c : ℝ) + 1 / 2)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (c.natAbs + 1)] with M hM
      have hpos : (0 : ℝ) < (M : ℝ) + (c : ℝ) + 1 / 2 := by
        have h1 : -((c.natAbs : ℤ) : ℝ) ≤ (c : ℝ) := by
          exact_mod_cast (show -(c.natAbs : ℤ) ≤ c by omega)
        have h2 : (c.natAbs : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM
        simp only [Int.cast_natCast] at h1
        linarith
      dsimp [g]
      rw [norm_div,
        show Complex.I * (x : ℂ) * ((((M : ℤ) + c : ℤ) : ℂ) + (1 / 2 : ℝ)) =
          (((x * ((M : ℝ) + (c : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I,
        show ((((M : ℤ) + c : ℤ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) =
          (((M : ℝ) + (c : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
  have htail_neg (c : ℤ) : Tendsto (fun M : ℕ ↦ g (-(M : ℤ) + c)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun M : ℕ ↦ 1 / ((M : ℝ) - (c : ℝ) - 1 / 2)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (c.natAbs + 2)] with M hM
      have hpos : (0 : ℝ) < (M : ℝ) - (c : ℝ) - 1 / 2 := by
        have h1 : (c : ℝ) ≤ ((c.natAbs : ℤ) : ℝ) := by
          exact_mod_cast (show c ≤ (c.natAbs : ℤ) by omega)
        have h2 : (c.natAbs : ℝ) + 2 ≤ (M : ℝ) := by exact_mod_cast hM
        simp only [Int.cast_natCast] at h1
        linarith
      dsimp [g]
      rw [norm_div,
        show Complex.I * (x : ℂ) * (((-(M : ℤ) + c : ℤ) : ℂ) + (1 / 2 : ℝ)) =
          (((x * (-(M : ℝ) + (c : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I,
        show (((-(M : ℤ) + c : ℤ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) =
          ((-(M : ℝ) + (c : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      have heq : -(-(M : ℝ) + (c : ℝ) + 1 / 2) = (M : ℝ) - (c : ℝ) - 1 / 2 := by ring
      rw [heq]
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
  have hshift : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ) - 3) ((M : ℤ) - 3), g m)
      atTop (nhds L) := by
    have hdiff : Tendsto (fun M : ℕ ↦
        (((((∑ m ∈ Finset.Icc (-(M : ℤ)) M, g m) + g (-(M : ℤ) + (-3))) +
          g (-(M : ℤ) + (-2))) + g (-(M : ℤ) + (-1))) -
          g ((M : ℤ) + (-2))) - g ((M : ℤ) + (-1)) - g ((M : ℤ) + 0)) atTop (nhds L) := by
      have h1 := hbase'.add (htail_neg (-3))
      have h2 := h1.add (htail_neg (-2))
      have h3 := h2.add (htail_neg (-1))
      have h4 := h3.sub (htail_pos (-2))
      have h5 := h4.sub (htail_pos (-1))
      have h6 := h5.sub (htail_pos 0)
      simpa only [add_zero, sub_zero] using h6
    refine hdiff.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with M hM
    have h1 : (Finset.Icc (-(M : ℤ) - 3) ((M : ℤ) - 3) ∪
        Finset.Icc ((M : ℤ) - 2) (M : ℤ)) = Finset.Icc (-(M : ℤ) - 3) (M : ℤ) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hd1 : Disjoint (Finset.Icc (-(M : ℤ) - 3) ((M : ℤ) - 3))
        (Finset.Icc ((M : ℤ) - 2) (M : ℤ)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    have h2 : (Finset.Icc (-(M : ℤ) - 3) (-(M : ℤ) - 1) ∪
        Finset.Icc (-(M : ℤ)) (M : ℤ)) = Finset.Icc (-(M : ℤ) - 3) (M : ℤ) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hd2 : Disjoint (Finset.Icc (-(M : ℤ) - 3) (-(M : ℤ) - 1))
        (Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hsum_eq : (∑ m ∈ Finset.Icc (-(M : ℤ) - 3) ((M : ℤ) - 3), g m) +
        (∑ m ∈ Finset.Icc ((M : ℤ) - 2) (M : ℤ), g m) =
        (∑ m ∈ Finset.Icc (-(M : ℤ) - 3) (-(M : ℤ) - 1), g m) +
        (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g m) := by
      rw [← Finset.sum_union hd1, h1, ← Finset.sum_union hd2, h2]
    have hl : ∑ m ∈ Finset.Icc (-(M : ℤ) - 3) (-(M : ℤ) - 1), g m =
        g (-(M : ℤ) + (-3)) + g (-(M : ℤ) + (-2)) + g (-(M : ℤ) + (-1)) := by
      have h := sum_Icc_triple g (-(M : ℤ) - 3)
      have ha : -(M : ℤ) - 3 + 2 = -(M : ℤ) - 1 := by omega
      have hb : -(M : ℤ) - 3 + 1 = -(M : ℤ) + (-2) := by omega
      have hc : -(M : ℤ) - 3 = -(M : ℤ) + (-3) := by omega
      have hd : -(M : ℤ) - 1 = -(M : ℤ) + (-1) := by omega
      rw [ha, hb] at h; rw [← hc, ← hd]; exact h
    have hr : ∑ m ∈ Finset.Icc ((M : ℤ) - 2) (M : ℤ), g m =
        g ((M : ℤ) + (-2)) + g ((M : ℤ) + (-1)) + g ((M : ℤ) + 0) := by
      have h := sum_Icc_triple g ((M : ℤ) - 2)
      have ha : (M : ℤ) - 2 + 2 = (M : ℤ) := by omega
      have hb : (M : ℤ) - 2 + 1 = (M : ℤ) + (-1) := by omega
      have hc : (M : ℤ) - 2 = (M : ℤ) + (-2) := by omega
      have hd : (M : ℤ) = (M : ℤ) + 0 := by omega
      rw [ha, hb] at h; rw [← hc, ← hd]; exact h
    rw [hl, hr] at hsum_eq
    linear_combination -hsum_eq
  have htend2 : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, f m) atTop
      (nhds (((Complex.exp (3 * Complex.I * (x : ℂ)) - 1) / 3) * L)) := by
    have hcomb := ((hshift.const_mul (Complex.exp (3 * Complex.I * (x : ℂ)))).sub hbase').div_const
      (3 : ℂ)
    have hlim : (Complex.exp (3 * Complex.I * (x : ℂ)) * L - L) / 3 =
        ((Complex.exp (3 * Complex.I * (x : ℂ)) - 1) / 3) * L := by ring
    rw [hlim] at hcomb
    refine hcomb.congr fun M ↦ ?_
    have hreidx : ∑ m ∈ Finset.Icc (-(M : ℤ) - 3) ((M : ℤ) - 3), g m =
        ∑ m ∈ Finset.Icc (-(M : ℤ)) M, g (m - 3) := by
      refine Finset.sum_bij (fun m _ ↦ m + 3) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro a _ b _ h; omega
      · intro b hb; refine ⟨b - 3, ?_, by omega⟩; simp only [Finset.mem_Icc] at hb ⊢; omega
      · intro m _; congr 1; omega
    rw [hreidx, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hnz1 : ((m : ℂ) + (1 / 2 : ℝ)) ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.intCast_re, Complex.ofReal_re, Complex.zero_re] at hre
      have hm2 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * (m : ℝ) + 1) = 0)
      omega
    have hnz2 : ((m : ℂ) + (1 / 2 : ℝ)) - 3 ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.sub_re, Complex.add_re, Complex.intCast_re, Complex.ofReal_re,
        Complex.re_ofNat, Complex.zero_re] at hre
      have hm2 : (2 * m - 5 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * (m : ℝ) - 5) = 0)
      omega
    dsimp [f, g]
    have hexp : Complex.exp (3 * Complex.I * (x : ℂ)) *
        Complex.exp (Complex.I * (x : ℂ) * (((m - 3 : ℤ) : ℂ) + (1 / 2 : ℝ))) =
        Complex.exp (Complex.I * (x : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hden : (((m - 3 : ℤ) : ℂ) + (1 / 2 : ℝ)) = ((m : ℂ) + (1 / 2 : ℝ)) - 3 := by
      push_cast; ring
    rw [← mul_div_assoc, hexp, hden]
    field_simp [hnz1, hnz2]
    ring
  exact tendsto_nhds_unique htend1 htend2

private lemma freeGreen_three_summand (u w : WaveletMode 3) (d : ℤ)
    (hdiff : (u.box.val : ℤ) - (w.box.val : ℤ) = d) (m : ℤ) :
    starRingEnd ℂ (overlapKernel (2 * Real.pi) (ringMomentum (2 * Real.pi) m) u) *
      overlapKernel (2 * Real.pi) (ringMomentum (2 * Real.pi) m) w *
      Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
        ((ringMomentum (2 * Real.pi) m : ℝ) : ℂ) ^ 2) =
    ((Complex.exp (-Complex.I * Real.pi / 8) / Real.sqrt 2) * (3 / (4 * (Real.pi : ℂ) ^ 2))) *
      ((2 * Complex.exp (Complex.I * (((2 * (d : ℝ) / 3 + 1 / 2) * Real.pi : ℝ) : ℂ) *
            ((m : ℂ) + (1 / 2 : ℝ))) +
        2 * Complex.exp (Complex.I * (((2 * (d : ℝ) / 3 - 1 / 2) * Real.pi : ℝ) : ℂ) *
            ((m : ℂ) + (1 / 2 : ℝ))) -
        Complex.exp (Complex.I * (((2 * ((d : ℝ) + 1) / 3 + 1 / 2) * Real.pi : ℝ) : ℂ) *
            ((m : ℂ) + (1 / 2 : ℝ))) -
        Complex.exp (Complex.I * (((2 * ((d : ℝ) + 1) / 3 - 1 / 2) * Real.pi : ℝ) : ℂ) *
            ((m : ℂ) + (1 / 2 : ℝ))) -
        Complex.exp (Complex.I * (((2 * ((d : ℝ) - 1) / 3 + 1 / 2) * Real.pi : ℝ) : ℂ) *
            ((m : ℂ) + (1 / 2 : ℝ))) -
        Complex.exp (Complex.I * (((2 * ((d : ℝ) - 1) / 3 - 1 / 2) * Real.pi : ℝ) : ℂ) *
            ((m : ℂ) + (1 / 2 : ℝ)))) /
      ((((m : ℂ) + (1 / 2 : ℝ)) - (modeMomentum (2 * Real.pi) u : ℂ)) *
        (((m : ℂ) + (1 / 2 : ℝ)) - (modeMomentum (2 * Real.pi) w : ℂ)))) := by
  have hmom : ringMomentum (2 * Real.pi) m = (m : ℝ) + 1 / 2 := by
    rw [ringMomentum_apply]; field_simp [Real.pi_ne_zero]
  have hbox_d : ((boxIndex u : ℝ) : ℂ) - ((boxIndex w : ℝ) : ℂ) = (d : ℂ) := by
    simp only [boxIndex_apply]
    have hd' : ((u.box.val : ℝ) - (w.box.val : ℝ)) = (d : ℝ) := by exact_mod_cast hdiff
    have : ((u.box.val + 1 : ℕ) : ℝ) - ((w.box.val + 1 : ℕ) : ℝ) = (d : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  rw [hmom, four_case_ringPhase_identity m]
  set z : ℂ := (m : ℂ) + ((1 / 2 : ℝ) : ℂ)
  set c : ℂ := Complex.exp (-Complex.I * Real.pi / 8) / Real.sqrt 2
  have hcast : (((m : ℝ) + 1 / 2 : ℝ) : ℂ) = z := by dsimp [z]; push_cast; rfl
  have hcast2 : ((m : ℂ) + 1 / 2) = z := by dsimp [z]; push_cast; rfl
  have hr3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hfac : (-Complex.I * (Real.sqrt 3 : ℂ) / (2 * Real.pi)) *
      (Complex.I * (Real.sqrt 3 : ℂ) / (2 * Real.pi)) = 3 / (4 * (Real.pi : ℂ) ^ 2) := by
    have : (-Complex.I * (Real.sqrt 3 : ℂ) / (2 * Real.pi)) *
        (Complex.I * (Real.sqrt 3 : ℂ) / (2 * Real.pi)) =
        (-(Complex.I ^ 2) * (Real.sqrt 3 : ℂ) ^ 2) / (4 * (Real.pi : ℂ) ^ 2) := by ring
    rw [this, Complex.I_sq, hr3]; ring
  have hconj_u : starRingEnd ℂ (overlapKernel (2 * Real.pi) ((m : ℝ) + 1 / 2) u) =
      (-Complex.I * (Real.sqrt 3 : ℂ) / (2 * Real.pi)) *
        ((1 - Complex.exp (-(Complex.I * (2 * Real.pi) * z / 3))) /
          (z - (modeMomentum (2 * Real.pi) u : ℂ))) *
        Complex.exp (-(-(Complex.I * (2 * Real.pi) * ((boxIndex u : ℝ) / 3) * z))) := by
    have hconj_z : starRingEnd ℂ z = z := by rw [← hcast, Complex.conj_ofReal]
    rw [overlapKernel_apply]
    simp only [map_mul, map_div₀, map_sub, map_one, map_neg, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_conj, map_natCast, hcast, hconj_z]
    push_cast
    congr 1
    · congr 1; congr 1; congr 1; congr 1; ring
    · congr 1; ring
  have hw_eq : overlapKernel (2 * Real.pi) ((m : ℝ) + 1 / 2) w =
      (Complex.I * (Real.sqrt 3 : ℂ) / (2 * Real.pi)) *
        ((1 - Complex.exp (Complex.I * (2 * Real.pi) * z / 3)) /
          (z - (modeMomentum (2 * Real.pi) w : ℂ))) *
        Complex.exp (-Complex.I * (2 * Real.pi) * ((boxIndex w : ℝ) / 3) * z) := by
    rw [overlapKernel_apply, hcast]
    congr 1
    · congr 1
      · push_cast; ring
      · congr 1; congr 1; congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hconj_u, hw_eq, hcast2]
  have hL :
      ((-Complex.I * (Real.sqrt 3 : ℂ) / (2 * Real.pi)) *
          ((1 - Complex.exp (-(Complex.I * (2 * Real.pi) * z / 3))) /
            (z - (modeMomentum (2 * Real.pi) u : ℂ))) *
          Complex.exp (-(-(Complex.I * (2 * Real.pi) * ((boxIndex u : ℝ) / 3) * z)))) *
        ((Complex.I * (Real.sqrt 3 : ℂ) / (2 * Real.pi)) *
          ((1 - Complex.exp (Complex.I * (2 * Real.pi) * z / 3)) /
            (z - (modeMomentum (2 * Real.pi) w : ℂ))) *
          Complex.exp (-Complex.I * (2 * Real.pi) * ((boxIndex w : ℝ) / 3) * z)) *
        (c * (Complex.exp (Complex.I * (Real.pi / 2) * z) +
          Complex.exp (-Complex.I * (Real.pi / 2) * z))) =
      (c * ((-Complex.I * (Real.sqrt 3 : ℂ) / (2 * Real.pi)) *
          (Complex.I * (Real.sqrt 3 : ℂ) / (2 * Real.pi)))) *
        (((1 - Complex.exp (-(Complex.I * (2 * Real.pi) * z / 3))) *
          (1 - Complex.exp (Complex.I * (2 * Real.pi) * z / 3))) *
          (Complex.exp (-(-(Complex.I * (2 * Real.pi) * ((boxIndex u : ℝ) / 3) * z))) *
            Complex.exp (-Complex.I * (2 * Real.pi) * ((boxIndex w : ℝ) / 3) * z)) *
          (Complex.exp (Complex.I * (Real.pi / 2) * z) +
            Complex.exp (-Complex.I * (Real.pi / 2) * z))) /
        ((z - (modeMomentum (2 * Real.pi) u : ℂ)) *
          (z - (modeMomentum (2 * Real.pi) w : ℂ))) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hL, hfac]
  have he_exp (a b : ℝ) :
      Complex.exp (Complex.I * (a : ℂ) * z) * Complex.exp (Complex.I * (b : ℂ) * z) =
        Complex.exp (Complex.I * ((a + b : ℝ) : ℂ) * z) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmid :
      (1 - Complex.exp (-(Complex.I * (2 * Real.pi) * z / 3))) *
        (1 - Complex.exp (Complex.I * (2 * Real.pi) * z / 3)) =
      2 - Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) * z) -
        Complex.exp (Complex.I * ((-2 * Real.pi / 3 : ℝ) : ℂ) * z) := by
    have he1 : Complex.exp (-(Complex.I * (2 * Real.pi) * z / 3)) *
        Complex.exp (Complex.I * (2 * Real.pi) * z / 3) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have h2 : Complex.exp (-(Complex.I * (2 * Real.pi) * z / 3)) =
        Complex.exp (Complex.I * ((-2 * Real.pi / 3 : ℝ) : ℂ) * z) := by congr 1; push_cast; ring
    have h3 : Complex.exp (Complex.I * (2 * Real.pi) * z / 3) =
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) * z) := by congr 1; push_cast; ring
    calc (1 - Complex.exp (-(Complex.I * (2 * Real.pi) * z / 3))) *
          (1 - Complex.exp (Complex.I * (2 * Real.pi) * z / 3))
        = 1 + Complex.exp (-(Complex.I * (2 * Real.pi) * z / 3)) *
            Complex.exp (Complex.I * (2 * Real.pi) * z / 3) -
          Complex.exp (Complex.I * (2 * Real.pi) * z / 3) -
          Complex.exp (-(Complex.I * (2 * Real.pi) * z / 3)) := by ring
      _ = _ := by rw [he1, h2, h3]; ring
  have hbox_exp :
      Complex.exp (-(-(Complex.I * (2 * Real.pi) * ((boxIndex u : ℝ) / 3) * z))) *
        Complex.exp (-Complex.I * (2 * Real.pi) * ((boxIndex w : ℝ) / 3) * z) =
      Complex.exp (Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z) := by
    rw [← Complex.exp_add]; congr 1
    calc -(-(Complex.I * (2 * Real.pi) * ((boxIndex u : ℝ) / 3) * z)) +
          -Complex.I * (2 * Real.pi) * ((boxIndex w : ℝ) / 3) * z
        = Complex.I * (2 * Real.pi / 3) *
            (((boxIndex u : ℝ) : ℂ) - ((boxIndex w : ℝ) : ℂ)) * z := by ring
      _ = Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z := by
          rw [hbox_d]; push_cast; ring
  have hnorm4 : Complex.exp (-Complex.I * (Real.pi / 2) * z) =
      Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) * z) := by congr 1; push_cast; ring
  have hnorm5 : Complex.exp (Complex.I * (Real.pi / 2) * z) =
      Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * z) := by congr 1; push_cast; ring
  rw [hmid, hbox_exp, hnorm4, hnorm5]
  have hdist :
      (2 - Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) * z) -
          Complex.exp (Complex.I * ((-2 * Real.pi / 3 : ℝ) : ℂ) * z)) *
        Complex.exp (Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z) *
        (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * z) +
          Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) * z)) =
      2 * Complex.exp (Complex.I * (((2 * (d : ℝ) / 3 + 1 / 2) * Real.pi : ℝ) : ℂ) * z) +
        2 * Complex.exp (Complex.I * (((2 * (d : ℝ) / 3 - 1 / 2) * Real.pi : ℝ) : ℂ) * z) -
        Complex.exp (Complex.I * (((2 * ((d : ℝ) + 1) / 3 + 1 / 2) * Real.pi : ℝ) : ℂ) * z) -
        Complex.exp (Complex.I * (((2 * ((d : ℝ) + 1) / 3 - 1 / 2) * Real.pi : ℝ) : ℂ) * z) -
        Complex.exp (Complex.I * (((2 * ((d : ℝ) - 1) / 3 + 1 / 2) * Real.pi : ℝ) : ℂ) * z) -
        Complex.exp (Complex.I * (((2 * ((d : ℝ) - 1) / 3 - 1 / 2) * Real.pi : ℝ) : ℂ) * z) := by
    have hA : Complex.exp (Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z) *
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * z) =
        Complex.exp (Complex.I * (((2 * (d : ℝ) / 3 + 1 / 2) * Real.pi : ℝ) : ℂ) * z) := by
      rw [he_exp]; congr 3; push_cast; ring
    have hB : Complex.exp (Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z) *
        Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) * z) =
        Complex.exp (Complex.I * (((2 * (d : ℝ) / 3 - 1 / 2) * Real.pi : ℝ) : ℂ) * z) := by
      rw [he_exp]; congr 3; push_cast; ring
    have hC : Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) * z) *
        Complex.exp (Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z) *
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * z) =
        Complex.exp (Complex.I * (((2 * ((d : ℝ) + 1) / 3 + 1 / 2) * Real.pi : ℝ) : ℂ) * z) := by
      rw [he_exp, he_exp]; congr 3; push_cast; ring
    have hD : Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) * z) *
        Complex.exp (Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z) *
        Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) * z) =
        Complex.exp (Complex.I * (((2 * ((d : ℝ) + 1) / 3 - 1 / 2) * Real.pi : ℝ) : ℂ) * z) := by
      rw [he_exp, he_exp]; congr 3; push_cast; ring
    have hE : Complex.exp (Complex.I * ((-2 * Real.pi / 3 : ℝ) : ℂ) * z) *
        Complex.exp (Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z) *
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * z) =
        Complex.exp (Complex.I * (((2 * ((d : ℝ) - 1) / 3 + 1 / 2) * Real.pi : ℝ) : ℂ) * z) := by
      rw [he_exp, he_exp]; congr 3; push_cast; ring
    have hF : Complex.exp (Complex.I * ((-2 * Real.pi / 3 : ℝ) : ℂ) * z) *
        Complex.exp (Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z) *
        Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) * z) =
        Complex.exp (Complex.I * (((2 * ((d : ℝ) - 1) / 3 - 1 / 2) * Real.pi : ℝ) : ℂ) * z) := by
      rw [he_exp, he_exp]; congr 3; push_cast; ring
    calc (2 - Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) * z) -
            Complex.exp (Complex.I * ((-2 * Real.pi / 3 : ℝ) : ℂ) * z)) *
          Complex.exp (Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z) *
          (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * z) +
            Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) * z))
        = 2 * (Complex.exp (Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z) *
              Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * z)) +
            2 * (Complex.exp (Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z) *
              Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) * z)) -
            (Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) * z) *
              Complex.exp (Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z) *
              Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * z)) -
            (Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) * z) *
              Complex.exp (Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z) *
              Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) * z)) -
            (Complex.exp (Complex.I * ((-2 * Real.pi / 3 : ℝ) : ℂ) * z) *
              Complex.exp (Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z) *
              Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * z)) -
            (Complex.exp (Complex.I * ((-2 * Real.pi / 3 : ℝ) : ℂ) * z) *
              Complex.exp (Complex.I * ((2 * (d : ℝ) / 3 * Real.pi : ℝ) : ℂ) * z) *
              Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) * z)) := by ring
      _ = _ := by rw [hA, hB, hC, hD, hE, hF]
  rw [hdist]
  ring

private lemma freeGreen_twoPi_piDivTwo_zero_one :
    freeGreen (2 * Real.pi) (Real.pi / 2) (⟨0, 0⟩ : WaveletMode 3) (⟨1, 0⟩ : WaveletMode 3) =
      (Complex.exp (-Complex.I * Real.pi / 8) / Real.sqrt 2) * (3 / 4 : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := Complex.exp (-Complex.I * Real.pi / 8) / Real.sqrt 2
  set Q : ℝ → ℂ := fun x ↦ ∑' m : ℤ,
    Complex.exp (Complex.I * (x : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) / ((m : ℂ) + (1 / 2 : ℝ)) ^ 2
  have hterm (m : ℤ) :
      starRingEnd ℂ (overlapKernel (2 * Real.pi) (ringMomentum (2 * Real.pi) m)
          (⟨0, 0⟩ : WaveletMode 3)) *
        overlapKernel (2 * Real.pi) (ringMomentum (2 * Real.pi) m) (⟨1, 0⟩ : WaveletMode 3) *
        Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
          ((ringMomentum (2 * Real.pi) m : ℝ) : ℂ) ^ 2) =
      (c * (3 / (4 * (Real.pi : ℂ) ^ 2))) *
        (2 * (Complex.exp (Complex.I * ((-Real.pi / 6 : ℝ) : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) /
            ((m : ℂ) + (1 / 2 : ℝ)) ^ 2) +
          2 * (Complex.exp (Complex.I * ((-7 * Real.pi / 6 : ℝ) : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) /
            ((m : ℂ) + (1 / 2 : ℝ)) ^ 2) -
          (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) /
            ((m : ℂ) + (1 / 2 : ℝ)) ^ 2) -
          (Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) /
            ((m : ℂ) + (1 / 2 : ℝ)) ^ 2) -
          (Complex.exp (Complex.I * ((-5 * Real.pi / 6 : ℝ) : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) /
            ((m : ℂ) + (1 / 2 : ℝ)) ^ 2) -
          (Complex.exp (Complex.I * ((-11 * Real.pi / 6 : ℝ) : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) /
            ((m : ℂ) + (1 / 2 : ℝ)) ^ 2)) := by
    rw [freeGreen_three_summand ⟨0, 0⟩ ⟨1, 0⟩ (-1) (by decide) m]
    have hm0 : modeMomentum (2 * Real.pi) (⟨0, 0⟩ : WaveletMode 3) = 0 := by
      simp [modeMomentum_apply, boxMomentum_apply]
    have hm1 : modeMomentum (2 * Real.pi) (⟨1, 0⟩ : WaveletMode 3) = 0 := by
      simp [modeMomentum_apply, boxMomentum_apply]
    rw [hm0, hm1]
    simp only [Int.cast_neg, Int.cast_one, Complex.ofReal_zero, sub_zero]
    have e1 : (2 * (-1 : ℝ) / 3 + 1 / 2) * Real.pi = -Real.pi / 6 := by ring
    have e2 : (2 * (-1 : ℝ) / 3 - 1 / 2) * Real.pi = -7 * Real.pi / 6 := by ring
    have e3 : (2 * ((-1 : ℝ) + 1) / 3 + 1 / 2) * Real.pi = Real.pi / 2 := by ring
    have e4 : (2 * ((-1 : ℝ) + 1) / 3 - 1 / 2) * Real.pi = -Real.pi / 2 := by ring
    have e5 : (2 * ((-1 : ℝ) - 1) / 3 + 1 / 2) * Real.pi = -5 * Real.pi / 6 := by ring
    have e6 : (2 * ((-1 : ℝ) - 1) / 3 - 1 / 2) * Real.pi = -11 * Real.pi / 6 := by ring
    rw [e1, e2, e3, e4, e5, e6]; ring
  rw [freeGreen_def, tsum_congr hterm, tsum_mul_left]
  have s1 := (summable_exp_div_half_sq (-Real.pi / 6)).mul_left 2
  have s2 := (summable_exp_div_half_sq (-7 * Real.pi / 6)).mul_left 2
  have s3 := summable_exp_div_half_sq (Real.pi / 2)
  have s4 := summable_exp_div_half_sq (-Real.pi / 2)
  have s5 := summable_exp_div_half_sq (-5 * Real.pi / 6)
  have s6 := summable_exp_div_half_sq (-11 * Real.pi / 6)
  rw [Summable.tsum_sub (((s1.add s2).sub s3).sub s4 |>.sub s5) s6,
    Summable.tsum_sub (((s1.add s2).sub s3).sub s4) s5,
    Summable.tsum_sub ((s1.add s2).sub s3) s4,
    Summable.tsum_sub (s1.add s2) s3,
    Summable.tsum_add s1 s2, tsum_mul_left, tsum_mul_left]
  have hexp_half : Complex.exp (Real.pi * Complex.I * (1 / 2 : ℂ)) = Complex.I := by
    rw [show Real.pi * Complex.I * (1 / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hexp_nhalf : Complex.exp (Real.pi * Complex.I * (-1 + 1 / 2 : ℂ)) = -Complex.I := by
    rw [show Real.pi * Complex.I * (-1 + 1 / 2 : ℂ) = Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) by
      push_cast; ring, exp_I_mul_real_eq, neg_div]
    simp [Real.cos_neg, Real.sin_neg]
  have hQ1 : Q (-Real.pi / 6) = 5 * (Real.pi : ℂ) ^ 2 / 6 := by
    dsimp [Q]; rw [tsum_exp_div_half_sq]
    have hf1 : ⌊(-Real.pi / 6) / (2 * Real.pi) + 1 / 2⌋ = (0 : ℤ) := by
      rw [show (-Real.pi / 6) / (2 * Real.pi) + 1 / 2 = 5 / 12 by
        field_simp [Real.pi_ne_zero]; ring]
      exact Int.floor_eq_iff.mpr (by norm_num)
    have hf2 : ⌊(-Real.pi / 6) / (2 * Real.pi)⌋ = (-1 : ℤ) := by
      rw [show (-Real.pi / 6) / (2 * Real.pi) = -1 / 12 by field_simp [Real.pi_ne_zero]; ring]
      exact Int.floor_eq_iff.mpr (by norm_num)
    rw [hf1, hf2]; simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, mul_zero, Complex.exp_zero,
      mul_one, sub_zero, hexp_nhalf]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  have hQ2 : Q (-7 * Real.pi / 6) = -(Real.pi : ℂ) ^ 2 / 6 := by
    dsimp [Q]; rw [tsum_exp_div_half_sq]
    have hf1 : ⌊(-7 * Real.pi / 6) / (2 * Real.pi) + 1 / 2⌋ = (-1 : ℤ) := by
      rw [show (-7 * Real.pi / 6) / (2 * Real.pi) + 1 / 2 = -1 / 12 by
        field_simp [Real.pi_ne_zero]; ring]
      exact Int.floor_eq_iff.mpr (by norm_num)
    have hf2 : ⌊(-7 * Real.pi / 6) / (2 * Real.pi)⌋ = (-1 : ℤ) := by
      rw [show (-7 * Real.pi / 6) / (2 * Real.pi) = -7 / 12 by field_simp [Real.pi_ne_zero]; ring]
      exact Int.floor_eq_iff.mpr (by norm_num)
    rw [hf1, hf2]; simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, Complex.exp_neg,
      Complex.exp_pi_mul_I, hexp_nhalf]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  have hQ3 : Q (Real.pi / 2) = (Real.pi : ℂ) ^ 2 / 2 := by
    dsimp [Q]; rw [tsum_exp_div_half_sq]
    have hf1 : ⌊(Real.pi / 2) / (2 * Real.pi) + 1 / 2⌋ = (0 : ℤ) := by
      rw [show (Real.pi / 2) / (2 * Real.pi) + 1 / 2 = 3 / 4 by field_simp [Real.pi_ne_zero]; ring]
      exact Int.floor_eq_iff.mpr (by norm_num)
    have hf2 : ⌊(Real.pi / 2) / (2 * Real.pi)⌋ = (0 : ℤ) := by
      rw [show (Real.pi / 2) / (2 * Real.pi) = 1 / 4 by field_simp [Real.pi_ne_zero]; ring]
      exact Int.floor_eq_iff.mpr (by norm_num)
    rw [hf1, hf2]; simp only [Int.cast_zero, mul_zero, Complex.exp_zero, mul_one, sub_zero,
      zero_add, hexp_half]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  have hQ4 : Q (-Real.pi / 2) = (Real.pi : ℂ) ^ 2 / 2 := by
    dsimp [Q]; rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, tsum_exp_div_half_sq_neg]
    exact hQ3
  have hQ5 : Q (-5 * Real.pi / 6) = (Real.pi : ℂ) ^ 2 / 6 := by
    dsimp [Q]; rw [tsum_exp_div_half_sq]
    have hf1 : ⌊(-5 * Real.pi / 6) / (2 * Real.pi) + 1 / 2⌋ = (0 : ℤ) := by
      rw [show (-5 * Real.pi / 6) / (2 * Real.pi) + 1 / 2 = 1 / 12 by
        field_simp [Real.pi_ne_zero]; ring]
      exact Int.floor_eq_iff.mpr (by norm_num)
    have hf2 : ⌊(-5 * Real.pi / 6) / (2 * Real.pi)⌋ = (-1 : ℤ) := by
      rw [show (-5 * Real.pi / 6) / (2 * Real.pi) = -5 / 12 by field_simp [Real.pi_ne_zero]; ring]
      exact Int.floor_eq_iff.mpr (by norm_num)
    rw [hf1, hf2]; simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, mul_zero, Complex.exp_zero,
      mul_one, sub_zero, hexp_nhalf]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  have hQ6 : Q (-11 * Real.pi / 6) = -5 * (Real.pi : ℂ) ^ 2 / 6 := by
    dsimp [Q]; rw [tsum_exp_div_half_sq]
    have hf1 : ⌊(-11 * Real.pi / 6) / (2 * Real.pi) + 1 / 2⌋ = (-1 : ℤ) := by
      rw [show (-11 * Real.pi / 6) / (2 * Real.pi) + 1 / 2 = -5 / 12 by
        field_simp [Real.pi_ne_zero]; ring]
      exact Int.floor_eq_iff.mpr (by norm_num)
    have hf2 : ⌊(-11 * Real.pi / 6) / (2 * Real.pi)⌋ = (-1 : ℤ) := by
      rw [show (-11 * Real.pi / 6) / (2 * Real.pi) = -11 / 12 by
        field_simp [Real.pi_ne_zero]; ring]
      exact Int.floor_eq_iff.mpr (by norm_num)
    rw [hf1, hf2]; simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, Complex.exp_neg,
      Complex.exp_pi_mul_I, hexp_nhalf]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  change (c * (3 / (4 * (Real.pi : ℂ) ^ 2))) *
      (2 * Q (-Real.pi / 6) + 2 * Q (-7 * Real.pi / 6) - Q (Real.pi / 2) - Q (-Real.pi / 2) -
        Q (-5 * Real.pi / 6) - Q (-11 * Real.pi / 6)) = c * (3 / 4 : ℂ)
  rw [hQ1, hQ2, hQ3, hQ4, hQ5, hQ6]
  field_simp [hpi]
  ring

private lemma freeGreen_twoPi_piDivTwo_one_zero :
    freeGreen (2 * Real.pi) (Real.pi / 2) (⟨1, 0⟩ : WaveletMode 3) (⟨0, 0⟩ : WaveletMode 3) =
      (Complex.exp (-Complex.I * Real.pi / 8) / Real.sqrt 2) * (3 / 4 : ℂ) := by
  rw [← freeGreen_twoPi_piDivTwo_zero_one, freeGreen_def, freeGreen_def]
  let e : ℤ ≃ ℤ :=
    { toFun := fun m ↦ -1 - m
      invFun := fun m ↦ -1 - m
      left_inv := fun m ↦ by dsimp; omega
      right_inv := fun m ↦ by dsimp; omega }
  rw [← e.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have h1 := freeGreen_three_summand (⟨1, 0⟩ : WaveletMode 3) (⟨0, 0⟩ : WaveletMode 3) 1
    (by decide) (e m)
  have h2 := freeGreen_three_summand (⟨0, 0⟩ : WaveletMode 3) (⟨1, 0⟩ : WaveletMode 3) (-1)
    (by decide) m
  have hm0 : modeMomentum (2 * Real.pi) (⟨0, 0⟩ : WaveletMode 3) = 0 := by
    simp [modeMomentum_apply, boxMomentum_apply]
  have hm1 : modeMomentum (2 * Real.pi) (⟨1, 0⟩ : WaveletMode 3) = 0 := by
    simp [modeMomentum_apply, boxMomentum_apply]
  rw [h1, h2, hm0, hm1]
  have hem : ((e m : ℤ) : ℂ) + (1 / 2 : ℝ) = -(((m : ℂ) + (1 / 2 : ℝ))) := by
    dsimp [e]; push_cast; ring
  rw [hem]
  simp only [Int.cast_one, Int.cast_neg, Complex.ofReal_zero, sub_zero, neg_mul_neg]
  congr 1; congr 1
  have heq (a b : ℝ) (hab : a = -b) :
      Complex.exp (Complex.I * (a : ℂ) * -((m : ℂ) + (1 / 2 : ℝ))) =
        Complex.exp (Complex.I * (b : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) := by
    rw [hab]; congr 1; push_cast; ring
  rw [heq ((2 * (1 : ℝ) / 3 + 1 / 2) * Real.pi) ((2 * (-1 : ℝ) / 3 - 1 / 2) * Real.pi) (by ring),
    heq ((2 * (1 : ℝ) / 3 - 1 / 2) * Real.pi) ((2 * (-1 : ℝ) / 3 + 1 / 2) * Real.pi) (by ring),
    heq ((2 * ((1 : ℝ) + 1) / 3 + 1 / 2) * Real.pi) ((2 * ((-1 : ℝ) - 1) / 3 - 1 / 2) * Real.pi)
      (by ring),
    heq ((2 * ((1 : ℝ) + 1) / 3 - 1 / 2) * Real.pi) ((2 * ((-1 : ℝ) - 1) / 3 + 1 / 2) * Real.pi)
      (by ring),
    heq ((2 * ((1 : ℝ) - 1) / 3 + 1 / 2) * Real.pi) ((2 * ((-1 : ℝ) + 1) / 3 - 1 / 2) * Real.pi)
      (by ring),
    heq ((2 * ((1 : ℝ) - 1) / 3 - 1 / 2) * Real.pi) ((2 * ((-1 : ℝ) + 1) / 3 + 1 / 2) * Real.pi)
      (by ring)]
  ring

private lemma not_two_pi_int_of_odd_sixth (a : ℤ) (hodd : a % 2 = 1) :
    ∀ k : ℤ, ((a : ℝ) / 6) * Real.pi ≠ 2 * Real.pi * k := by
  intro k h
  have h1 : (a : ℝ) = 12 * (k : ℝ) := by
    have h2 : ((a : ℝ) - 12 * (k : ℝ)) * Real.pi = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 Real.pi_ne_zero
  have ha : a = 12 * k := by exact_mod_cast h1
  omega

private lemma freeGreen_twoPi_piDivTwo_freqOne_eval (d : ℤ) (hd : d = -1 ∨ d = 1)
    (u w : WaveletMode 3) (hdiff : (u.box.val : ℤ) - (w.box.val : ℤ) = d)
    (hfreq : (u.freq = 1 ∧ w.freq = 0) ∨ (u.freq = 0 ∧ w.freq = 1)) :
    freeGreen (2 * Real.pi) (Real.pi / 2) u w =
      (Complex.exp (-Complex.I * Real.pi / 8) / Real.sqrt 2) *
        (if d = -1 then (Complex.I - 1) / (2 * Real.pi)
         else (-Complex.I - 1) / (2 * Real.pi)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := Complex.exp (-Complex.I * Real.pi / 8) / Real.sqrt 2
  set R : ℝ → ℂ := fun x ↦ ∑' m : ℤ,
    Complex.exp (Complex.I * (x : ℂ) * ((m : ℂ) + (1 / 2 : ℝ))) /
      ((((m : ℂ) + (1 / 2 : ℝ)) - 3) * ((m : ℂ) + (1 / 2 : ℝ)))
  have hden (m : ℤ) :
      (((m : ℂ) + (1 / 2 : ℝ)) - (modeMomentum (2 * Real.pi) u : ℂ)) *
        (((m : ℂ) + (1 / 2 : ℝ)) - (modeMomentum (2 * Real.pi) w : ℂ)) =
      ((((m : ℂ) + (1 / 2 : ℝ)) - 3) * ((m : ℂ) + (1 / 2 : ℝ))) := by
    rcases hfreq with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · have hmu : modeMomentum (2 * Real.pi) u = 3 := by
        rw [modeMomentum_apply, hu, boxMomentum_apply]; field_simp [Real.pi_ne_zero]; ring
      have hmw : modeMomentum (2 * Real.pi) w = 0 := by
        rw [modeMomentum_apply, hw, boxMomentum_apply]; simp
      rw [hmu, hmw]; push_cast; ring
    · have hmu : modeMomentum (2 * Real.pi) u = 0 := by
        rw [modeMomentum_apply, hu, boxMomentum_apply]; simp
      have hmw : modeMomentum (2 * Real.pi) w = 3 := by
        rw [modeMomentum_apply, hw, boxMomentum_apply]; field_simp [Real.pi_ne_zero]; ring
      rw [hmu, hmw]; push_cast; ring
  have hterm (m : ℤ) :
      starRingEnd ℂ (overlapKernel (2 * Real.pi) (ringMomentum (2 * Real.pi) m) u) *
        overlapKernel (2 * Real.pi) (ringMomentum (2 * Real.pi) m) w *
        Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
          ((ringMomentum (2 * Real.pi) m : ℝ) : ℂ) ^ 2) =
      (c * (3 / (4 * (Real.pi : ℂ) ^ 2))) *
        (2 * (Complex.exp (Complex.I * (((2 * (d : ℝ) / 3 + 1 / 2) * Real.pi : ℝ) : ℂ) *
              ((m : ℂ) + (1 / 2 : ℝ))) /
            ((((m : ℂ) + (1 / 2 : ℝ)) - 3) * ((m : ℂ) + (1 / 2 : ℝ)))) +
          2 * (Complex.exp (Complex.I * (((2 * (d : ℝ) / 3 - 1 / 2) * Real.pi : ℝ) : ℂ) *
              ((m : ℂ) + (1 / 2 : ℝ))) /
            ((((m : ℂ) + (1 / 2 : ℝ)) - 3) * ((m : ℂ) + (1 / 2 : ℝ)))) -
          (Complex.exp (Complex.I * (((2 * ((d : ℝ) + 1) / 3 + 1 / 2) * Real.pi : ℝ) : ℂ) *
              ((m : ℂ) + (1 / 2 : ℝ))) /
            ((((m : ℂ) + (1 / 2 : ℝ)) - 3) * ((m : ℂ) + (1 / 2 : ℝ)))) -
          (Complex.exp (Complex.I * (((2 * ((d : ℝ) + 1) / 3 - 1 / 2) * Real.pi : ℝ) : ℂ) *
              ((m : ℂ) + (1 / 2 : ℝ))) /
            ((((m : ℂ) + (1 / 2 : ℝ)) - 3) * ((m : ℂ) + (1 / 2 : ℝ)))) -
          (Complex.exp (Complex.I * (((2 * ((d : ℝ) - 1) / 3 + 1 / 2) * Real.pi : ℝ) : ℂ) *
              ((m : ℂ) + (1 / 2 : ℝ))) /
            ((((m : ℂ) + (1 / 2 : ℝ)) - 3) * ((m : ℂ) + (1 / 2 : ℝ)))) -
          (Complex.exp (Complex.I * (((2 * ((d : ℝ) - 1) / 3 - 1 / 2) * Real.pi : ℝ) : ℂ) *
              ((m : ℂ) + (1 / 2 : ℝ))) /
            ((((m : ℂ) + (1 / 2 : ℝ)) - 3) * ((m : ℂ) + (1 / 2 : ℝ))))) := by
    rw [freeGreen_three_summand u w d hdiff m, hden m]; ring
  rw [freeGreen_def, tsum_congr hterm, tsum_mul_left]
  have s1 := (summable_exp_div_sub_three_mul ((2 * (d : ℝ) / 3 + 1 / 2) * Real.pi)).mul_left 2
  have s2 := (summable_exp_div_sub_three_mul ((2 * (d : ℝ) / 3 - 1 / 2) * Real.pi)).mul_left 2
  have s3 := summable_exp_div_sub_three_mul ((2 * ((d : ℝ) + 1) / 3 + 1 / 2) * Real.pi)
  have s4 := summable_exp_div_sub_three_mul ((2 * ((d : ℝ) + 1) / 3 - 1 / 2) * Real.pi)
  have s5 := summable_exp_div_sub_three_mul ((2 * ((d : ℝ) - 1) / 3 + 1 / 2) * Real.pi)
  have s6 := summable_exp_div_sub_three_mul ((2 * ((d : ℝ) - 1) / 3 - 1 / 2) * Real.pi)
  rw [Summable.tsum_sub (((s1.add s2).sub s3).sub s4 |>.sub s5) s6,
    Summable.tsum_sub (((s1.add s2).sub s3).sub s4) s5,
    Summable.tsum_sub ((s1.add s2).sub s3) s4,
    Summable.tsum_sub (s1.add s2) s3,
    Summable.tsum_add s1 s2, tsum_mul_left, tsum_mul_left]
  have hR_eval (a : ℤ) (hodd : a % 2 = 1) :
      R (((a : ℝ) / 6) * Real.pi) =
        ((Complex.exp (Complex.I * ((((a : ℝ) / 2) * Real.pi : ℝ) : ℂ)) - 1) / 3) *
          (Real.pi * Complex.exp (Real.pi * Complex.I *
            (((⌊(a : ℝ) / 12⌋ : ℤ) : ℂ) + 1 / 2))) := by
    dsimp [R]
    rw [tsum_exp_div_sub_three_mul (not_two_pi_int_of_odd_sixth a hodd)]
    have hdiv : ((a : ℝ) / 6) * Real.pi / (2 * Real.pi) = (a : ℝ) / 12 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hdiv]
    congr 2; congr 1; congr 1; push_cast; ring
  have hexp_half : Complex.exp (Real.pi * Complex.I * (1 / 2 : ℂ)) = Complex.I := by
    rw [show Real.pi * Complex.I * (1 / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hexp_nhalf : Complex.exp (Real.pi * Complex.I * (-1 + 1 / 2 : ℂ)) = -Complex.I := by
    rw [show Real.pi * Complex.I * (-1 + 1 / 2 : ℂ) = Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) by
      push_cast; ring, exp_I_mul_real_eq, neg_div]
    simp [Real.cos_neg, Real.sin_neg]
  have hexp_n (a : ℤ) :
      Complex.exp (Complex.I * ((((a : ℝ) / 2) * Real.pi : ℝ) : ℂ)) =
        if a % 4 = 0 then 1 else if a % 4 = 1 then Complex.I else if a % 4 = 2 then -1
        else -Complex.I := by
    let r : ℤ := a % 4
    let q : ℤ := a / 4
    have ha : a = 4 * q + r := by omega
    have hshift : Complex.exp (Complex.I * ((((a : ℝ) / 2) * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((((r : ℝ) / 2) * Real.pi : ℝ) : ℂ)) := by
      have harg : Complex.I * ((((a : ℝ) / 2) * Real.pi : ℝ) : ℂ) =
          Complex.I * ((((r : ℝ) / 2) * Real.pi : ℝ) : ℂ) +
            (q : ℂ) * (2 * Real.pi * Complex.I) := by rw [ha]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hshift]
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr with h | h | h | h
    · rw [show a % 4 = 0 by omega, h]; simp
    · rw [show a % 4 = 1 by omega, h]
      norm_num
      rw [show Complex.I * (1 / 2 * (Real.pi : ℂ)) =
          (Real.pi / 2 : ℂ) * Complex.I by ring, Complex.exp_pi_div_two_mul_I]
    · rw [show a % 4 = 2 by omega, h]
      norm_num
      rw [mul_comm, Complex.exp_pi_mul_I]
    · rw [show a % 4 = 3 by omega, h]
      norm_num
      rw [show Complex.I * (3 / 2 * (Real.pi : ℂ)) =
        Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) + (1 : ℤ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, exp_I_mul_real_eq, neg_div]
      simp [Real.cos_neg, Real.sin_neg]
  have hexp_eval (a : ℤ) (v : ℂ) (hv :
      (if a % 4 = 0 then (1 : ℂ) else if a % 4 = 1 then Complex.I
        else if a % 4 = 2 then -1 else -Complex.I) = v) :
      Complex.exp (Complex.I * ((((a : ℝ) / 2) * Real.pi : ℝ) : ℂ)) = v :=
    (hexp_n a).trans hv
  rcases hd with rfl | rfl
  · simp only [↓reduceIte, Int.cast_neg, Int.cast_one]
    change (c * (3 / (4 * (Real.pi : ℂ) ^ 2))) *
        (2 * R ((2 * (-1 : ℝ) / 3 + 1 / 2) * Real.pi) +
          2 * R ((2 * (-1 : ℝ) / 3 - 1 / 2) * Real.pi) -
          R ((2 * ((-1 : ℝ) + 1) / 3 + 1 / 2) * Real.pi) -
          R ((2 * ((-1 : ℝ) + 1) / 3 - 1 / 2) * Real.pi) -
          R ((2 * ((-1 : ℝ) - 1) / 3 + 1 / 2) * Real.pi) -
          R ((2 * ((-1 : ℝ) - 1) / 3 - 1 / 2) * Real.pi)) =
      c * ((Complex.I - 1) / (2 * Real.pi))
    have e1 : (2 * (-1 : ℝ) / 3 + 1 / 2) * Real.pi = (((-1 : ℤ) : ℝ) / 6) * Real.pi := by
      push_cast; ring
    have e2 : (2 * (-1 : ℝ) / 3 - 1 / 2) * Real.pi = (((-7 : ℤ) : ℝ) / 6) * Real.pi := by
      push_cast; ring
    have e3 : (2 * ((-1 : ℝ) + 1) / 3 + 1 / 2) * Real.pi = (((3 : ℤ) : ℝ) / 6) * Real.pi := by
      push_cast; ring
    have e4 : (2 * ((-1 : ℝ) + 1) / 3 - 1 / 2) * Real.pi = (((-3 : ℤ) : ℝ) / 6) * Real.pi := by
      push_cast; ring
    have e5 : (2 * ((-1 : ℝ) - 1) / 3 + 1 / 2) * Real.pi = (((-5 : ℤ) : ℝ) / 6) * Real.pi := by
      push_cast; ring
    have e6 : (2 * ((-1 : ℝ) - 1) / 3 - 1 / 2) * Real.pi = (((-11 : ℤ) : ℝ) / 6) * Real.pi := by
      push_cast; ring
    rw [e1, e2, e3, e4, e5, e6, hR_eval (-1) (by omega), hR_eval (-7) (by omega),
      hR_eval 3 (by omega), hR_eval (-3) (by omega), hR_eval (-5) (by omega),
      hR_eval (-11) (by omega),
      hexp_eval (-1) (-Complex.I) (by norm_num), hexp_eval (-7) Complex.I (by norm_num),
      hexp_eval 3 (-Complex.I) (by norm_num), hexp_eval (-3) Complex.I (by norm_num),
      hexp_eval (-5) (-Complex.I) (by norm_num), hexp_eval (-11) Complex.I (by norm_num)]
    have f1 : ⌊((-1 : ℤ) : ℝ) / 12⌋ = (-1 : ℤ) := Int.floor_eq_iff.mpr (by norm_num)
    have f2 : ⌊((-7 : ℤ) : ℝ) / 12⌋ = (-1 : ℤ) := Int.floor_eq_iff.mpr (by norm_num)
    have f3 : ⌊((3 : ℤ) : ℝ) / 12⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by norm_num)
    have f4 : ⌊((-3 : ℤ) : ℝ) / 12⌋ = (-1 : ℤ) := Int.floor_eq_iff.mpr (by norm_num)
    have f5 : ⌊((-5 : ℤ) : ℝ) / 12⌋ = (-1 : ℤ) := Int.floor_eq_iff.mpr (by norm_num)
    have f6 : ⌊((-11 : ℤ) : ℝ) / 12⌋ = (-1 : ℤ) := Int.floor_eq_iff.mpr (by norm_num)
    rw [f1, f2, f3, f4, f5, f6]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_add, hexp_nhalf, hexp_half]
    field_simp [hpi]
    ring_nf; simp [Complex.I_sq]; ring
  · simp only [show (1 : ℤ) ≠ -1 by omega, ↓reduceIte, Int.cast_one]
    change (c * (3 / (4 * (Real.pi : ℂ) ^ 2))) *
        (2 * R ((2 * (1 : ℝ) / 3 + 1 / 2) * Real.pi) +
          2 * R ((2 * (1 : ℝ) / 3 - 1 / 2) * Real.pi) -
          R ((2 * ((1 : ℝ) + 1) / 3 + 1 / 2) * Real.pi) -
          R ((2 * ((1 : ℝ) + 1) / 3 - 1 / 2) * Real.pi) -
          R ((2 * ((1 : ℝ) - 1) / 3 + 1 / 2) * Real.pi) -
          R ((2 * ((1 : ℝ) - 1) / 3 - 1 / 2) * Real.pi)) =
      c * ((-Complex.I - 1) / (2 * Real.pi))
    have e1 : (2 * (1 : ℝ) / 3 + 1 / 2) * Real.pi = (((7 : ℤ) : ℝ) / 6) * Real.pi := by
      push_cast; ring
    have e2 : (2 * (1 : ℝ) / 3 - 1 / 2) * Real.pi = (((1 : ℤ) : ℝ) / 6) * Real.pi := by
      push_cast; ring
    have e3 : (2 * ((1 : ℝ) + 1) / 3 + 1 / 2) * Real.pi = (((11 : ℤ) : ℝ) / 6) * Real.pi := by
      push_cast; ring
    have e4 : (2 * ((1 : ℝ) + 1) / 3 - 1 / 2) * Real.pi = (((5 : ℤ) : ℝ) / 6) * Real.pi := by
      push_cast; ring
    have e5 : (2 * ((1 : ℝ) - 1) / 3 + 1 / 2) * Real.pi = (((3 : ℤ) : ℝ) / 6) * Real.pi := by
      push_cast; ring
    have e6 : (2 * ((1 : ℝ) - 1) / 3 - 1 / 2) * Real.pi = (((-3 : ℤ) : ℝ) / 6) * Real.pi := by
      push_cast; ring
    rw [e1, e2, e3, e4, e5, e6, hR_eval 7 (by omega), hR_eval 1 (by omega),
      hR_eval 11 (by omega), hR_eval 5 (by omega), hR_eval 3 (by omega),
      hR_eval (-3) (by omega),
      hexp_eval 7 (-Complex.I) (by norm_num), hexp_eval 1 Complex.I (by norm_num),
      hexp_eval 11 (-Complex.I) (by norm_num), hexp_eval 5 Complex.I (by norm_num),
      hexp_eval 3 (-Complex.I) (by norm_num), hexp_eval (-3) Complex.I (by norm_num)]
    have f1 : ⌊((7 : ℤ) : ℝ) / 12⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by norm_num)
    have f2 : ⌊((1 : ℤ) : ℝ) / 12⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by norm_num)
    have f3 : ⌊((11 : ℤ) : ℝ) / 12⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by norm_num)
    have f4 : ⌊((5 : ℤ) : ℝ) / 12⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by norm_num)
    have f5 : ⌊((3 : ℤ) : ℝ) / 12⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by norm_num)
    have f6 : ⌊((-3 : ℤ) : ℝ) / 12⌋ = (-1 : ℤ) := Int.floor_eq_iff.mpr (by norm_num)
    rw [f1, f2, f3, f4, f5, f6]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_add, hexp_nhalf, hexp_half]
    field_simp [hpi]
    ring_nf; simp [Complex.I_sq]; ring

private lemma freeGreen_symm_of_box_eq (L t : ℝ) {n : ℕ} {u w : WaveletMode n}
    (hbox : u.box = w.box) :
    freeGreen L t u w = freeGreen L t w u := by
  rw [freeGreen_def, freeGreen_def]
  refine tsum_congr fun m ↦ ?_
  have hbi : boxIndex u = boxIndex w := by simp only [boxIndex_apply, hbox]
  let lam : ℝ := ringMomentum L m
  let P : ℂ := (Complex.I * Real.sqrt n / L) *
    (1 - Complex.exp (Complex.I * L * lam / n)) *
    Complex.exp (-Complex.I * L * ((boxIndex u : ℝ) / n) * lam)
  have hu : overlapKernel L lam u = P / ((lam : ℂ) - modeMomentum L u) := by
    rw [overlapKernel_apply]; dsimp [P, lam]; ring
  have hw : overlapKernel L lam w = P / ((lam : ℂ) - modeMomentum L w) := by
    rw [overlapKernel_apply, ← hbi]; dsimp [P, lam]; ring
  have hterm :
      starRingEnd ℂ (overlapKernel L lam u) * overlapKernel L lam w =
      starRingEnd ℂ (overlapKernel L lam w) * overlapKernel L lam u := by
    rw [hu, hw, map_div₀, map_div₀, map_sub, map_sub, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal]
    ring
  change starRingEnd ℂ (overlapKernel L lam u) * overlapKernel L lam w * _ =
    starRingEnd ℂ (overlapKernel L lam w) * overlapKernel L lam u * _
  rw [hterm]

/-- **Counterexample to the transposed argument order in `Eq. (633)` (Theorem 2)**:
at `L = 2π`, `n = 3`, `t = π / 2`, `v = 0`, `N = 2` (even, satisfying `main.tex:228`), `M = 1`,
`S = {0}`, `α₀ = ![⟨0, 0⟩, ⟨1, 0⟩]`, `x = ![⟨0, 0⟩]`, `y = ![⟨0, 1⟩]`, the true cumulative reduced
density matrix (`Eq. 682`) differs from the transposed determinant formula
`∑_q det_{i,j}[ψ_t(α_{q_i}, x_i) ψ_t(α_{q_j}, y_i)^*]` written in `main.tex` `Eq. (633)`. -/
theorem theorem2_transposed_arg_counterexample :
    let L : ℝ := 2 * Real.pi
    let hL : 0 < L := Real.two_pi_pos
    let n : ℕ := 3
    let hn : 0 < n := by decide
    let v : ℝ → Fin n → ℝ := fun _ _ ↦ 0
    let hv : Continuous v := continuous_const
    let t : ℝ := Real.pi / 2
    let α₀ : {α : Fin 2 → WaveletMode n // StrictMono α} :=
      ⟨![⟨0, 0⟩, ⟨1, 0⟩], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide)
                | exact (WaveletMode.lt_iff _ _).mpr (Or.inl (by decide))⟩
    let x : Fin 1 → WaveletMode n := fun _ ↦ ⟨0, 0⟩
    let y : Fin 1 → WaveletMode n := fun _ ↦ ⟨0, 1⟩
    evolvedCumulativeRDM L hL hn hv t ({0} : Finset (Fin n)) α₀ x y ≠
      ∑ q : Fin 1 → Fin 2,
        (Matrix.of fun i j : Fin 1 ↦
          dressedPsi L hL hn hv t (α₀.1 (q i)) (x i) *
            starRingEnd ℂ (dressedPsi L hL hn hv t (α₀.1 (q j)) (y i))).det := by
  intro L hL n hn v hv t α₀ x y
  rw [theorem2_evolvedCumulativeRDM L hL hn hv t ({0} : Finset (Fin n)) α₀ (by decide)
    (fun _ ↦ by simp [x]) (fun _ ↦ by simp [y])]
  let e : (Fin 1 → Fin 2) ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
  rw [← e.symm.sum_comp, ← e.symm.sum_comp, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.det_fin_one, Matrix.of_apply, cumulRDMDetTerm_def, e]
  have hpsi (u w : WaveletMode 3) :
      dressedPsi L hL hn hv t u w = freeGreen (2 * Real.pi) (Real.pi / 2) u w :=
    dressedPsi_zero_potential (2 * Real.pi) hL hn (Real.pi / 2) u w
  simp_rw [hpsi]
  have hbox_x : (x 0).box = (α₀.1 (e.symm 0 0)).box := by rfl
  have hbox_y : (y 0).box = (α₀.1 (e.symm 0 0)).box := by rfl
  have hq0_x : freeGreen (2 * Real.pi) (Real.pi / 2) (x 0) (α₀.1 (e.symm 0 0)) =
      freeGreen (2 * Real.pi) (Real.pi / 2) (α₀.1 (e.symm 0 0)) (x 0) :=
    freeGreen_symm_of_box_eq (2 * Real.pi) (Real.pi / 2) hbox_x
  have hq0_y : freeGreen (2 * Real.pi) (Real.pi / 2) (y 0) (α₀.1 (e.symm 0 0)) =
      freeGreen (2 * Real.pi) (Real.pi / 2) (α₀.1 (e.symm 0 0)) (y 0) :=
    freeGreen_symm_of_box_eq (2 * Real.pi) (Real.pi / 2) hbox_y
  have hq1_eval :
      (α₀.1 (e.symm 1 0) = ⟨1, 0⟩ ∧ x 0 = ⟨0, 0⟩ ∧ y 0 = ⟨0, 1⟩) := ⟨rfl, rfl, rfl⟩
  rw [hq0_x, hq0_y, hq1_eval.1, hq1_eval.2.1, hq1_eval.2.2,
    freeGreen_twoPi_piDivTwo_zero_one, freeGreen_twoPi_piDivTwo_one_zero]
  have hg1 : freeGreen (2 * Real.pi) (Real.pi / 2) (⟨0, 1⟩ : WaveletMode 3)
      (⟨1, 0⟩ : WaveletMode 3) =
      (Complex.exp (-Complex.I * Real.pi / 8) / Real.sqrt 2) *
        ((Complex.I - 1) / (2 * Real.pi)) := by
    simpa using freeGreen_twoPi_piDivTwo_freqOne_eval (-1) (Or.inl rfl) ⟨0, 1⟩ ⟨1, 0⟩
      (by decide) (Or.inl ⟨rfl, rfl⟩)
  have hg2 : freeGreen (2 * Real.pi) (Real.pi / 2) (⟨1, 0⟩ : WaveletMode 3)
      (⟨0, 1⟩ : WaveletMode 3) =
      (Complex.exp (-Complex.I * Real.pi / 8) / Real.sqrt 2) *
        ((-Complex.I - 1) / (2 * Real.pi)) := by
    simpa using freeGreen_twoPi_piDivTwo_freqOne_eval 1 (Or.inr rfl) ⟨1, 0⟩ ⟨0, 1⟩
      (by decide) (Or.inr ⟨rfl, rfl⟩)
  rw [hg1, hg2]
  set c : ℂ := Complex.exp (-Complex.I * Real.pi / 8) / Real.sqrt 2
  have hc_ne : c ≠ 0 := div_ne_zero (Complex.exp_ne_zero _)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos))
  have hc_mul_conj_ne : c * starRingEnd ℂ c ≠ 0 :=
    mul_ne_zero hc_ne ((map_ne_zero (starRingEnd ℂ)).mpr hc_ne)
  intro heq
  have heq' := add_left_cancel heq
  have h1 : (c * starRingEnd ℂ c) *
        ((3 / 4 : ℂ) * starRingEnd ℂ ((Complex.I - 1) / (2 * Real.pi))) =
      (c * starRingEnd ℂ c) *
        ((3 / 4 : ℂ) * starRingEnd ℂ ((-Complex.I - 1) / (2 * Real.pi))) := by
    calc (c * starRingEnd ℂ c) *
            ((3 / 4 : ℂ) * starRingEnd ℂ ((Complex.I - 1) / (2 * Real.pi)))
        = (c * (3 / 4 : ℂ)) * starRingEnd ℂ (c * ((Complex.I - 1) / (2 * Real.pi))) := by
          rw [map_mul]; ring
      _ = (c * (3 / 4 : ℂ)) * starRingEnd ℂ (c * ((-Complex.I - 1) / (2 * Real.pi))) := heq'
      _ = _ := by rw [map_mul]; ring
  have h2 := mul_left_cancel₀ hc_mul_conj_ne h1
  have h3 := mul_left_cancel₀ (by norm_num : (3 / 4 : ℂ) ≠ 0) h2
  have h4 := (starRingEnd ℂ).injective h3
  have h5 := (div_left_inj₀ (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).mp h4
  have him := congr_arg Complex.im h5
  norm_num at him

/-! ### 2. Counterexample to Unsigned Sorted Subsets in `Eq. 587` (`ρ_b^{cumul}`) -/

private lemma waveletMode_lt_of_box_eq {n : ℕ} {b : Fin n} {k₁ k₂ : ℤ} (h : k₁ < k₂) :
    (⟨b, k₁⟩ : WaveletMode n) < ⟨b, k₂⟩ :=
  (WaveletMode.lt_iff ⟨b, k₁⟩ ⟨b, k₂⟩).mpr (Or.inr ⟨rfl, h⟩)

private def sortedTuple {n M N : ℕ} (hLe : M ≤ N) (x : Fin M → WaveletMode n)
    (R : Fin (N - M) → WaveletMode n) (hInj : Function.Injective (appendModes hLe x R)) :
    {α : Fin N → WaveletMode n // StrictMono α} :=
  ((Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm
    ⟨appendModes hLe x R, hInj⟩).1

private lemma sortedTuple_eq_of_perm {n M N : ℕ} (hLe : M ≤ N)
    {x : Fin M → WaveletMode n} {R : Fin (N - M) → WaveletMode n}
    (hInj : Function.Injective (appendModes hLe x R))
    (α : {α : Fin N → WaveletMode n // StrictMono α})
    (σ : Equiv.Perm (Fin N)) (hcomp : appendModes hLe x R = α.1 ∘ σ) :
    sortedTuple hLe x R hInj = α := by
  dsimp [sortedTuple]
  exact congr_arg Prod.fst (strictMonoProdPerm_symm_eq hInj α σ hcomp)

private lemma appendModes_one_one_zero {n : ℕ} (x R : Fin 1 → WaveletMode n) :
    appendModes (by omega : 1 ≤ 2) x R 0 = x 0 := by
  have h0 : (0 : Fin 2) =
      Fin.cast (Nat.add_sub_of_le (by omega : 1 ≤ 2)) (Fin.castAdd (2 - 1) 0) := by
    ext; rfl
  rw [h0, appendModes_castAdd]

private lemma appendModes_one_one_one {n : ℕ} (x R : Fin 1 → WaveletMode n) :
    appendModes (by omega : 1 ≤ 2) x R 1 = R 0 := by
  have h1 : (1 : Fin 2) =
      Fin.cast (Nat.add_sub_of_le (by omega : 1 ≤ 2)) (Fin.natAdd 1 0) := by
    ext; rfl
  rw [h1, appendModes_natAdd]

/-- **Counterexample to the unsigned sorted-subset formula in `Eq. (587)`**:
for `n = 2`, `N = 2`, `M = 1`, `S = {0}`, `x = ![⟨0, 2⟩]`, `y = ![⟨0, 0⟩]`, and the normalized
two-particle state `Ψ = (1 / √2) (|⟨0, 0⟩, ⟨0, 1⟩⟩ + |⟨0, 1⟩, ⟨0, 2⟩⟩)`, the ordered-slot
cumulative RDM (`Eq. 649`, `cumulativeRDMState`) equals `-1 / 2`, whereas the unsigned canonical
sorted-subset sum `∑_R ⟨|sort(x ∪ R)⟩, Ψ⟩ ⟨Ψ, |sort(y ∪ R)⟩⟩` (`Eq. 587`) equals `+1 / 2`. -/
theorem cumulativeRDM_unsigned_sorted_counterexample :
    let S : Finset (Fin 2) := {0}
    let u₀ : WaveletMode 2 := ⟨0, 0⟩
    let u₁ : WaveletMode 2 := ⟨0, 1⟩
    let u₂ : WaveletMode 2 := ⟨0, 2⟩
    let α₁ : {α : Fin 2 → WaveletMode 2 // StrictMono α} :=
      ⟨![u₀, u₁], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide) | exact waveletMode_lt_of_box_eq (by omega)⟩
    let α₂ : {α : Fin 2 → WaveletMode 2 // StrictMono α} :=
      ⟨![u₁, u₂], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide) | exact waveletMode_lt_of_box_eq (by omega)⟩
    let Ψ : SlaterSector 2 2 :=
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (slaterBasis 2 2 α₁ + slaterBasis 2 2 α₂)
    let x : Fin 1 → WaveletMode 2 := ![u₂]
    let y : Fin 1 → WaveletMode 2 := ![u₀]
    let unsignedSortedSum : ℂ :=
      ∑' R : {R : Fin 1 → WaveletMode 2 // StrictMono R},
        if h : Function.Injective (appendModes (by omega : 1 ≤ 2) x R.1) ∧
            Function.Injective (appendModes (by omega : 1 ≤ 2) y R.1) then
          ⟪slaterBasis 2 2 ((Matrix.strictMonoProdPermEquivInjective 2 (WaveletMode 2)).symm
              ⟨appendModes (by omega : 1 ≤ 2) x R.1, h.1⟩).1, Ψ⟫_ℂ *
            ⟪Ψ, slaterBasis 2 2 ((Matrix.strictMonoProdPermEquivInjective 2 (WaveletMode 2)).symm
              ⟨appendModes (by omega : 1 ≤ 2) y R.1, h.2⟩).1⟫_ℂ
        else 0
    ‖Ψ‖ = 1 ∧
      cumulativeRDMState S Ψ x y = -(1 / 2 : ℂ) ∧
      unsignedSortedSum = (1 / 2 : ℂ) ∧
      cumulativeRDMState S Ψ x y ≠ unsignedSortedSum := by
  intro S u₀ u₁ u₂ α₁ α₂ Ψ x y unsignedSortedSum
  have hα_ne : α₁ ≠ α₂ := by
    intro h
    have h0 := congr_arg (fun a : {α : Fin 2 → WaveletMode 2 // StrictMono α} ↦ (a.1 0).freq) h
    norm_num [α₁, α₂, u₀, u₁] at h0
  have hinner_b (a b : {α : Fin 2 → WaveletMode 2 // StrictMono α}) :
      ⟪slaterBasis 2 2 a, slaterBasis 2 2 b⟫_ℂ = if a = b then 1 else 0 :=
    orthonormal_iff_ite.mp (slaterBasis 2 2).orthonormal a b
  have hinner_bΨ (a : {α : Fin 2 → WaveletMode 2 // StrictMono α}) :
      ⟪slaterBasis 2 2 a, Ψ⟫_ℂ =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((if a = α₁ then 1 else 0) + (if a = α₂ then 1 else 0)) := by
    change ⟪slaterBasis 2 2 a,
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • (slaterBasis 2 2 α₁ + slaterBasis 2 2 α₂)⟫_ℂ = _
    rw [inner_smul_right, inner_add_right, hinner_b a α₁, hinner_b a α₂]
  have hnormΨ : ‖Ψ‖ = 1 := by
    have hsq : ‖Ψ‖ ^ 2 = 1 := by
      refine Complex.ofReal_injective ?_
      have hself : ((‖Ψ‖ ^ 2 : ℝ) : ℂ) = ⟪Ψ, Ψ⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
      rw [hself, Complex.ofReal_one]
      change ⟪((1 / Real.sqrt 2 : ℝ) : ℂ) • (slaterBasis 2 2 α₁ + slaterBasis 2 2 α₂),
          ((1 / Real.sqrt 2 : ℝ) : ℂ) • (slaterBasis 2 2 α₁ + slaterBasis 2 2 α₂)⟫_ℂ = 1
      rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
        hinner_b α₁ α₁, hinner_b α₁ α₂, hinner_b α₂ α₁, hinner_b α₂ α₂]
      simp only [hα_ne, hα_ne.symm, ↓reduceIte, Complex.conj_ofReal, add_zero, zero_add]
      have hr2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt two_pos.le]; norm_num
      have hr2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
      push_cast; field_simp [hr2_ne]; rw [hr2]; ring
    nlinarith [norm_nonneg Ψ]
  let R₁ : {R : Fin 1 → WaveletMode 2 // StrictMono R} :=
    ⟨![u₁], fun i j hij ↦ by omega⟩
  have happ_xR1 : appendModes (by omega : 1 ≤ 2) x R₁.1 =
      α₂.1 ∘ (Equiv.swap (0 : Fin 2) 1) := by
    funext i; fin_cases i
    · exact (appendModes_one_one_zero x R₁.1).trans rfl
    · exact (appendModes_one_one_one x R₁.1).trans rfl
  have happ_yR1 : appendModes (by omega : 1 ≤ 2) y R₁.1 = α₁.1 ∘ (1 : Equiv.Perm (Fin 2)) := by
    funext i; fin_cases i
    · exact (appendModes_one_one_zero y R₁.1).trans rfl
    · exact (appendModes_one_one_one y R₁.1).trans rfl
  have hInj_xR1 : Function.Injective (appendModes (by omega : 1 ≤ 2) x R₁.1) := by
    rw [happ_xR1]; exact α₂.2.injective.comp (Equiv.swap (0 : Fin 2) 1).injective
  have hInj_yR1 : Function.Injective (appendModes (by omega : 1 ≤ 2) y R₁.1) := by
    rw [happ_yR1]; exact α₁.2.injective
  have hsort_xR1 : sortedTuple (by omega : 1 ≤ 2) x R₁.1 hInj_xR1 = α₂ :=
    sortedTuple_eq_of_perm (by omega : 1 ≤ 2) hInj_xR1 α₂ (Equiv.swap 0 1) happ_xR1
  have hsort_yR1 : sortedTuple (by omega : 1 ≤ 2) y R₁.1 hInj_yR1 = α₁ :=
    sortedTuple_eq_of_perm (by omega : 1 ≤ 2) hInj_yR1 α₁ 1 happ_yR1
  have hne_sorted (R : {R : Fin 1 → WaveletMode 2 // StrictMono R}) (hR : R ≠ R₁)
      (hInj : Function.Injective (appendModes (by omega : 1 ≤ 2) y R.1)) :
      sortedTuple (by omega : 1 ≤ 2) y R.1 hInj ≠ α₁ ∧
        sortedTuple (by omega : 1 ≤ 2) y R.1 hInj ≠ α₂ := by
    have hR0 : R.1 0 ≠ u₁ := by
      intro heq; apply hR; apply Subtype.ext; funext i; fin_cases i; exact heq
    have hR0_ne_u0 : R.1 0 ≠ u₀ := by
      intro heq
      have h01 : appendModes (by omega : 1 ≤ 2) y R.1 0 =
          appendModes (by omega : 1 ≤ 2) y R.1 1 := by
        rw [appendModes_one_one_zero, appendModes_one_one_one]; exact heq.symm
      exact absurd (hInj h01) (by decide)
    set β := sortedTuple (by omega : 1 ≤ 2) y R.1 hInj
    set σ := ((Matrix.strictMonoProdPermEquivInjective 2 (WaveletMode 2)).symm
      ⟨appendModes (by omega : 1 ≤ 2) y R.1, hInj⟩).2
    have hcomp : appendModes (by omega : 1 ≤ 2) y R.1 = β.1 ∘ σ :=
      strictMonoProdPerm_apply_symm hInj
    constructor
    · intro hβ
      have hmem : R.1 0 ∈ Set.range α₁.1 := by
        refine ⟨σ 1, ?_⟩
        have h1 := congr_fun hcomp 1
        rw [appendModes_one_one_one] at h1
        rw [← hβ]; exact h1.symm
      rcases hmem with ⟨i, hi⟩
      fin_cases i
      · exact hR0_ne_u0 hi.symm
      · exact hR0 hi.symm
    · intro hβ
      have hmem : u₀ ∈ Set.range α₂.1 := by
        refine ⟨σ 0, ?_⟩
        have h0 := congr_fun hcomp 0
        rw [appendModes_one_one_zero] at h0
        rw [← hβ]; exact h0.symm
      rcases hmem with ⟨i, hi⟩
      fin_cases i <;> simp [α₂, u₀, u₁, u₂] at hi
  have hhr2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * starRingEnd ℂ ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt two_pos.le]
    rw [this]; push_cast; rfl
  have hcumul : cumulativeRDMState S Ψ x y = -(1 / 2 : ℂ) := by
    rw [cumulativeRDMState_eq_tsum S Ψ (by omega : 1 ≤ 2)
      (fun i ↦ by fin_cases i; simp [S, x, u₂]) (fun i ↦ by fin_cases i; simp [S, y, u₀])]
    rw [tsum_eq_single R₁]
    · rw [rdmTerm_def, happ_xR1, happ_yR1,
        slaterModeVec_of_injective α₂ (Equiv.swap (0 : Fin 2) 1) rfl,
        slaterModeVec_of_injective α₁ 1 rfl,
        inner_smul_left, inner_smul_left, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
        map_one]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, map_neg, map_one,
        neg_mul, one_mul]
      rw [hinner_bΨ α₂, hinner_bΨ α₁]
      simp only [hα_ne, hα_ne.symm, ↓reduceIte, zero_add, add_zero, mul_one]
      rw [hhr2]
    · intro R hR
      rw [rdmTerm_def]
      by_cases hInj : Function.Injective (appendModes (by omega : 1 ≤ 2) y R.1)
      · set β := sortedTuple (by omega : 1 ≤ 2) y R.1 hInj
        set σ := ((Matrix.strictMonoProdPermEquivInjective 2 (WaveletMode 2)).symm
          ⟨appendModes (by omega : 1 ≤ 2) y R.1, hInj⟩).2
        have hcomp : appendModes (by omega : 1 ≤ 2) y R.1 = β.1 ∘ σ :=
          strictMonoProdPerm_apply_symm hInj
        rw [slaterModeVec_of_injective β σ hcomp, inner_smul_left]
        have ⟨hne1, hne2⟩ := hne_sorted R hR hInj
        change β ≠ α₁ at hne1
        change β ≠ α₂ at hne2
        rw [hinner_bΨ β]
        simp [hne1, hne2]
      · rw [slaterModeVec_eq_zero_of_not_injective hInj, inner_zero_left, map_zero, mul_zero]
  have hunsign : unsignedSortedSum = (1 / 2 : ℂ) := by
    dsimp [unsignedSortedSum]
    rw [tsum_eq_single R₁]
    · rw [dite_eq_left ⟨hInj_xR1, hInj_yR1⟩]
      change ⟪slaterBasis 2 2 (sortedTuple (by omega : 1 ≤ 2) x R₁.1 hInj_xR1), Ψ⟫_ℂ *
          ⟪Ψ, slaterBasis 2 2 (sortedTuple (by omega : 1 ≤ 2) y R₁.1 hInj_yR1)⟫_ℂ = 1 / 2
      rw [hsort_xR1, hsort_yR1, ← inner_conj_symm Ψ (slaterBasis 2 2 α₁),
        hinner_bΨ α₂, hinner_bΨ α₁]
      simp only [hα_ne, hα_ne.symm, ↓reduceIte, zero_add, add_zero, mul_one]
      exact hhr2
    · intro R hR
      split_ifs with h
      · have ⟨hne1, hne2⟩ := hne_sorted R hR h.2
        change ⟪slaterBasis 2 2 (sortedTuple (by omega : 1 ≤ 2) x R.1 h.1), Ψ⟫_ℂ *
            ⟪Ψ, slaterBasis 2 2 (sortedTuple (by omega : 1 ≤ 2) y R.1 h.2)⟫_ℂ = 0
        rw [← inner_conj_symm Ψ (slaterBasis 2 2 _),
          hinner_bΨ (sortedTuple (by omega : 1 ≤ 2) y R.1 h.2)]
        simp [hne1, hne2]
      · rfl
  refine ⟨hnormΨ, hcumul, hunsign, ?_⟩
  rw [hcumul, hunsign]
  norm_num

end Papers.arxiv_2303_17494

end
