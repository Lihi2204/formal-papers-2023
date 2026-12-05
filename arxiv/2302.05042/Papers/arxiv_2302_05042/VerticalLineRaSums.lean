module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Senping Luo, Juncheng Wei, "On lattice
   hexagonal crystallization for non-monotone potentials", arXiv:2302.05042,
   https://arxiv.org/abs/2302.05042, DOI: https://doi.org/10.1063/5.0200485. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05042.Defs
public import Papers.arxiv_2302_05042.VerticalLineRdSums

import PaperLib.NumberTheory.ModularForms.JacobiTheta.LatticeThetaMinimal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Vertical-Line Lattice Sums, Mixed Derivatives, and Tail Bounds for Region $\mathcal{R}_a$

Formalizes higher-order auxiliary lattice sums `S_d5`, `S_d6`, the mixed $\alpha$-derivative
identity `lemma429`, the lower bound `lemma432`, upper bounds `regionRa_S_d3_le`,
`regionRa_S_d4_le`, `lemma433_repaired`, and the repaired lower bound `lemma430_repaired` on
`regionRa` under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Complex Filter Set Topology
open scoped Real UpperHalfPlane

/-! ### 1. Higher-Order Lattice Sums $S_{d,5}$ and $S_{d,6}$ -/

/-- Fifth auxiliary lattice sum $S_{d,5}(\alpha, y)$ along $\mathrm{Re}\, z = \frac{1}{2}$. -/
def S_d5 (α y : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2) ^ 2 *
    (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y) ^ 2 *
    Real.exp (-Real.pi * α * (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y))

/-- Unapplied definitional unfolding of `S_d5`. -/
lemma S_d5_def : S_d5 = fun α y ↦ ∑' p : ℤ × ℤ,
    ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2) ^ 2 *
      (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y) ^ 2 *
      Real.exp (-Real.pi * α * (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y)) :=
  by rfl

/-- Applied definitional unfolding of `S_d5`. -/
@[simp] theorem S_d5_apply (α y : ℝ) : S_d5 α y = ∑' p : ℤ × ℤ,
    ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2) ^ 2 *
      (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y) ^ 2 *
      Real.exp (-Real.pi * α * (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y)) :=
  by rfl

/-- Sixth auxiliary lattice sum $S_{d,6}(\alpha, y)$ along $\mathrm{Re}\, z = \frac{1}{2}$. -/
def S_d6 (α y : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, (p.1 : ℝ) ^ 2 *
    (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y) ^ 2 *
    Real.exp (-Real.pi * α * (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y))

/-- Unapplied definitional unfolding of `S_d6`. -/
lemma S_d6_def : S_d6 = fun α y ↦ ∑' p : ℤ × ℤ, (p.1 : ℝ) ^ 2 *
    (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y) ^ 2 *
    Real.exp (-Real.pi * α * (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y)) :=
  by rfl

/-- Applied definitional unfolding of `S_d6`. -/
@[simp] theorem S_d6_apply (α y : ℝ) : S_d6 α y = ∑' p : ℤ × ℤ, (p.1 : ℝ) ^ 2 *
    (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y) ^ 2 *
    Real.exp (-Real.pi * α * (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y)) :=
  by rfl

private lemma sq_le_rdQ_div (p : ℤ × ℤ) {y : ℝ} (hy : 0 < y) :
    (p.1 : ℝ) ^ 2 ≤ rdQ p.1 p.2 y / y := by
  rw [le_div_iff₀ hy, rdQ_apply, mul_comm y _]
  linarith [div_nonneg (sq_nonneg ((p.2 : ℝ) + (p.1 : ℝ) / 2)) hy.le]

private lemma rdA_le_rdQ_sq_div (p : ℤ × ℤ) {y : ℝ} (hy : 0 < y) :
    rdA p.1 p.2 y ≤ rdQ p.1 p.2 y ^ 2 / y ^ 2 := by
  have h1 := sq_le_rdQ_div p hy
  have h2 : ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2 ≤ rdQ p.1 p.2 y / y := by
    rw [le_div_iff₀ hy, rdQ_apply, div_mul_eq_mul_div,
      show ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 * y / y ^ 2 =
        ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y by field_simp [hy.ne']]
    linarith [mul_nonneg hy.le (sq_nonneg (p.1 : ℝ))]
  rw [rdA_apply, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [sq_nonneg (p.1 : ℝ)],
    by linarith [div_nonneg (sq_nonneg ((p.2 : ℝ) + (p.1 : ℝ) / 2)) (sq_nonneg y)]⟩)
    2).trans_eq (div_pow _ _ 2)

/-- Summability of the defining series of `S_d5` for $\alpha > 0$, $y > 0$. -/
theorem summable_S_d5_term {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    Summable fun p : ℤ × ℤ ↦
      rdA p.1 p.2 y * rdQ p.1 p.2 y ^ 2 * Real.exp (-Real.pi * α * rdQ p.1 p.2 y) :=
  ((summable_rdQ_pow_mul_exp 4 hα hy).mul_left (1 / y ^ 2)).of_nonneg_of_le
    (fun p ↦ mul_nonneg (mul_nonneg (rdA_nonneg _ _ _) (sq_nonneg _)) (Real.exp_pos _).le)
    fun p ↦ by
      have := rdA_le_rdQ_sq_div p hy; have := rdQ_nonneg p.1 p.2 hy
      exact (by gcongr : rdA p.1 p.2 y * rdQ p.1 p.2 y ^ 2 * _ ≤
        (rdQ p.1 p.2 y ^ 2 / y ^ 2) * rdQ p.1 p.2 y ^ 2 * _).trans_eq (by ring)

/-- Summability of the defining series of `S_d6` for $\alpha > 0$, $y > 0$. -/
theorem summable_S_d6_term {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    Summable fun p : ℤ × ℤ ↦
      (p.1 : ℝ) ^ 2 * rdQ p.1 p.2 y ^ 2 * Real.exp (-Real.pi * α * rdQ p.1 p.2 y) :=
  ((summable_rdQ_pow_mul_exp 3 hα hy).mul_left (1 / y)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun p ↦ by
      have := sq_le_rdQ_div p hy; have := rdQ_nonneg p.1 p.2 hy
      exact (by gcongr : (p.1 : ℝ) ^ 2 * rdQ p.1 p.2 y ^ 2 * _ ≤
        (rdQ p.1 p.2 y / y) * rdQ p.1 p.2 y ^ 2 * _).trans_eq (by ring)

/-! ### 2. Mixed $\alpha$-Derivative Identity along $\mathrm{Re}\, z = \frac{1}{2}$ -/

private lemma hasDerivAt_tsum_mul_exp_rdQ {α y : ℝ} (hα : 0 < α) (hy : 0 < y)
    {f : ℝ → ℝ} {d : ℝ} (c : ℤ × ℤ → ℝ) (hc_nn : ∀ p, 0 ≤ c p)
    (hf : ∀ a, f a = ∑' p : ℤ × ℤ, c p * Real.exp (-Real.pi * a * rdQ p.1 p.2 y))
    (hd : d = -Real.pi * ∑' p : ℤ × ℤ,
      c p * rdQ p.1 p.2 y * Real.exp (-Real.pi * α * rdQ p.1 p.2 y))
    (hsum_α : Summable fun p : ℤ × ℤ ↦ c p * Real.exp (-Real.pi * α * rdQ p.1 p.2 y))
    (hsum_half : Summable fun p : ℤ × ℤ ↦
      c p * rdQ p.1 p.2 y * Real.exp (-Real.pi * (α / 2) * rdQ p.1 p.2 y)) :
    HasDerivAt f d α := by
  have hterm : ∀ p : ℤ × ℤ, ∀ a ∈ Ioo (α / 2) (2 * α),
      HasDerivAt (fun t : ℝ ↦ c p * Real.exp (-Real.pi * t * rdQ p.1 p.2 y))
        (-Real.pi * (c p * rdQ p.1 p.2 y * Real.exp (-Real.pi * a * rdQ p.1 p.2 y))) a :=
    fun p a _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ -Real.pi * t * rdQ p.1 p.2 y)
          (-Real.pi * rdQ p.1 p.2 y) a := by
        simpa using ((hasDerivAt_id a).const_mul (-Real.pi)).mul_const (rdQ p.1 p.2 y)
      exact (hlin.exp.const_mul (c p)).congr_deriv (by ring)
  have hbd : ∀ p : ℤ × ℤ, ∀ a ∈ Ioo (α / 2) (2 * α),
      ‖-Real.pi * (c p * rdQ p.1 p.2 y * Real.exp (-Real.pi * a * rdQ p.1 p.2 y))‖ ≤
        Real.pi * (c p * rdQ p.1 p.2 y * Real.exp (-Real.pi * (α / 2) * rdQ p.1 p.2 y)) :=
    fun p a ha ↦ by
      have hc := hc_nn p; have hQ := rdQ_nonneg p.1 p.2 hy
      have hle : -Real.pi * a * rdQ p.1 p.2 y ≤ -Real.pi * (α / 2) * rdQ p.1 p.2 y :=
        mul_le_mul_of_nonneg_right (by nlinarith [ha.1, Real.pi_pos]) hQ
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
        abs_of_nonneg (mul_nonneg (mul_nonneg hc hQ) (Real.exp_pos _).le)]
      gcongr
  have hmem : α ∈ Ioo (α / 2) (2 * α) := ⟨half_lt_self hα, by linarith⟩
  rw [show f = fun a ↦ ∑' p : ℤ × ℤ, c p * Real.exp (-Real.pi * a * rdQ p.1 p.2 y) from
    funext hf, hd]
  simpa only [← tsum_mul_left, neg_mul] using
    hasDerivAt_tsum_of_isPreconnected (hsum_half.mul_left Real.pi)
      isOpen_Ioo isPreconnected_Ioo hterm hbd hmem hsum_α hmem

private lemma hasDerivAt_S_d1_fst {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    HasDerivAt (fun a : ℝ ↦ S_d1 a y) (-Real.pi * S_d5 α y) α :=
  hasDerivAt_tsum_mul_exp_rdQ hα hy (fun p ↦ rdA p.1 p.2 y * rdQ p.1 p.2 y)
    (fun p ↦ mul_nonneg (rdA_nonneg _ _ _) (rdQ_nonneg _ _ hy))
    (fun a ↦ by rw [S_d1_apply]; simp only [← rdA_apply, ← rdQ_apply])
    (by rw [S_d5_apply]; simp only [← rdA_apply, ← rdQ_apply]; congr 1
        exact tsum_congr fun _ ↦ by ring)
    ((summable_S_d1_term hα hy).congr fun _ ↦ by ring)
    ((summable_S_d5_term (half_pos hα) hy).congr fun _ ↦ by ring)

private lemma hasDerivAt_S_d2_fst {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    HasDerivAt (fun a : ℝ ↦ S_d2 a y) (-Real.pi * S_d4 α y) α :=
  hasDerivAt_tsum_mul_exp_rdQ hα hy (fun p ↦ (p.1 : ℝ) ^ 2) (fun _ ↦ sq_nonneg _)
    (fun a ↦ by rw [S_d2_apply]; simp only [← rdQ_apply])
    (by rw [S_d4_apply]; simp only [← rdQ_apply])
    (summable_S_d2_term hα hy) (summable_S_d4_term (half_pos hα) hy)

private lemma hasDerivAt_S_d3_fst {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    HasDerivAt (fun a : ℝ ↦ S_d3 a y) (-Real.pi * S_d1 α y) α :=
  hasDerivAt_tsum_mul_exp_rdQ hα hy (fun p ↦ rdA p.1 p.2 y) (fun p ↦ rdA_nonneg _ _ _)
    (fun a ↦ by rw [S_d3_apply]; simp only [← rdA_apply, ← rdQ_apply])
    (by rw [S_d1_apply]; simp only [← rdA_apply, ← rdQ_apply])
    (summable_S_d3_term hα hy) (summable_S_d1_term (half_pos hα) hy)

private lemma hasDerivAt_S_d4_fst {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    HasDerivAt (fun a : ℝ ↦ S_d4 a y) (-Real.pi * S_d6 α y) α :=
  hasDerivAt_tsum_mul_exp_rdQ hα hy (fun p ↦ (p.1 : ℝ) ^ 2 * rdQ p.1 p.2 y)
    (fun p ↦ mul_nonneg (sq_nonneg _) (rdQ_nonneg _ _ hy))
    (fun a ↦ by rw [S_d4_apply]; simp only [← rdQ_apply])
    (by rw [S_d6_apply]; simp only [← rdQ_apply]; congr 1; exact tsum_congr fun _ ↦ by ring)
    ((summable_S_d4_term hα hy).congr fun _ ↦ by ring)
    ((summable_S_d6_term (half_pos hα) hy).congr fun _ ↦ by ring)

/-- Mixed $\alpha$-derivative identity for
$(\partial_{yy} + \frac{2}{y}\partial_y)\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$
in `HasDerivAt` form for $\alpha > 0$ and $y > 0$. -/
theorem hasDerivAt_deriv2_add_deriv1_W_half {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    HasDerivAt
      (fun a : ℝ ↦
        deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) a
          (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t) y +
        (2 / y) * deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) a
          (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y)
      ((9 / 2) * Real.pi ^ 2 * α * S_d1 α y + (2 * Real.pi ^ 2 * α / y) * S_d6 α y -
        (5 * Real.pi / 2) * S_d3 α y - (5 * Real.pi / y) * S_d4 α y -
        Real.pi ^ 3 * α ^ 2 * S_d5 α y) α := by
  have hd1 := (((hasDerivAt_id α).const_mul Real.pi).fun_pow 2).fun_mul
    (hasDerivAt_S_d1_fst hα hy)
  have hd2 := (hasDerivAt_S_d2_fst hα hy).const_mul (3 / y)
  have hd3 := ((hasDerivAt_id α).const_mul ((5 / 2) * Real.pi)).fun_mul
    (hasDerivAt_S_d3_fst hα hy)
  have hd4 := ((hasDerivAt_id α).const_mul (2 * Real.pi / y)).fun_mul
    (hasDerivAt_S_d4_fst hα hy)
  refine ((((hd1.fun_add hd2).fun_sub hd3).fun_sub hd4).congr_of_eventuallyEq ?_).congr_deriv
    (by simp only [id_eq]; ring)
  filter_upwards [isOpen_Ioi.mem_nhds hα] with a ha
  exact (lemma420 ha hy).trans (by simp only [id_eq]; ring)

/-- Exact mixed $\alpha$-derivative identity for
$(\partial_{yy} + \frac{2}{y}\partial_y)\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$
expressed in terms of `S_d1` and `S_d3`--`S_d6`. -/
theorem lemma429 {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    deriv (fun a : ℝ ↦
        deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) a
          (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t) y +
        (2 / y) * deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) a
          (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y) α =
      (9 / 2) * Real.pi ^ 2 * α * S_d1 α y + (2 * Real.pi ^ 2 * α / y) * S_d6 α y -
        (5 * Real.pi / 2) * S_d3 α y - (5 * Real.pi / y) * S_d4 α y -
        Real.pi ^ 3 * α ^ 2 * S_d5 α y :=
  (hasDerivAt_deriv2_add_deriv1_W_half hα hy).deriv

/-! ### 3. Lower Bound for $S_{d,6}$, Parameter Bounds on $\mathcal{R}_a$, and Tail Helpers -/

/-- Lower bound for `S_d6` retaining the four minimal nonzero-$n$ lattice pairs. -/
theorem lemma432 {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    4 * (y + 1 / (4 * y)) ^ 2 * Real.exp (-Real.pi * α * (y + 1 / (4 * y))) ≤ S_d6 α y := by
  let F : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (1, -1), (-1, 1)}
  have hle := (summable_S_d6_term hα hy).sum_le_tsum F (fun _ _ ↦ by positivity)
  have hq (a b : ℝ) (ha : a ^ 2 = 1) (hb : (b + a / 2) ^ 2 = 1 / 4) :
      y * a ^ 2 + (b + a / 2) ^ 2 / y = y + 1 / (4 * y) := by rw [ha, hb]; ring
  have hsum : ∑ p ∈ F, (p.1 : ℝ) ^ 2 * rdQ p.1 p.2 y ^ 2 * Real.exp (-Real.pi * α * rdQ p.1 p.2 y) =
      4 * (y + 1 / (4 * y)) ^ 2 * Real.exp (-Real.pi * α * (y + 1 / (4 * y))) := by
    dsimp [F]; simp only [rdQ_apply]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; push_cast
    rw [hq 1 0 (by norm_num) (by norm_num), hq (-1) 0 (by norm_num) (by norm_num),
      hq 1 (-1) (by norm_num) (by norm_num), hq (-1) 1 (by norm_num) (by norm_num)]; ring
  rw [hsum] at hle; simpa only [S_d6_apply, rdQ_apply] using hle

private lemma half_sqrt3_gt : (0.866 : ℝ) < Real.sqrt 3 / 2 := by
  have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1.732 : ℝ) ^ 2 < 3)
  rw [Real.sqrt_sq (by norm_num)] at h; linarith

/-- Parameter inequalities implied by membership in `regionRa`. -/
theorem regionRa_bounds {α y : ℝ} (hRa : (α, y) ∈ regionRa) :
    1 ≤ α ∧ α ≤ 6 / 5 ∧ Real.sqrt 3 / 2 ≤ y ∧ y ≤ 1 ∧
      1 ≤ α / y ∧ 3 / 4 ≤ y ^ 2 ∧ 0 < y ∧ 0.866 < y := by
  rcases (mem_regionRa_iff (α, y)).mp hRa with ⟨hα1, hα2, hy_lo, hy_hi⟩
  have hy_pos : 0 < y := by linarith [half_sqrt3_gt.trans_le hy_lo]
  have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2) hy_lo 2
  rw [div_pow, Real.sq_sqrt (by norm_num)] at h
  exact ⟨hα1, hα2, hy_lo, hy_hi, (le_div_iff₀ hy_pos).mpr (by linarith), by linarith, hy_pos,
    half_sqrt3_gt.trans_le hy_lo⟩

private lemma exp_neg_three_pi_lt : Real.exp (-Real.pi * 3) < 0.0000811 :=
  Real.exp_neg_pi_mul_lt_of_bound 3 0.0000811 10 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma exp_neg_nine_quarters_pi_lt : Real.exp (-Real.pi * (9 / 4 : ℝ)) < 0.000854 :=
  Real.exp_neg_pi_mul_lt_of_bound (9 / 4) 0.000854 8 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma exp_neg_pi_mul_23094_lt : Real.exp (-Real.pi * 2.3094) < 0.00071 :=
  Real.exp_neg_pi_mul_lt_of_bound 2.3094 0.00071 10 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma exp_pi_div_four_le : Real.exp (Real.pi / 4) ≤ 3 := by
  have hadd : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 5 : ℝ)]
  have h15 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    rw [show (1 / 5 : ℝ) = -(-1 / 5) by norm_num, Real.exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num) hadd).trans_eq (by norm_num)
  have h45 : Real.exp (Real.pi / 4) ≤ Real.exp ((4 : ℕ) * (1 / 5 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d4])
  rw [Real.exp_nat_mul] at h45
  exact h45.trans ((pow_le_pow_left₀ (Real.exp_pos _).le h15 4).trans (by norm_num))

private lemma exp_neg_pi_step_le (m : ℕ) {x y : ℝ} (h : (m : ℝ) ≤ y - x) :
    Real.exp (-Real.pi * y) ≤ Real.exp (-Real.pi * x) * (0.044 : ℝ) ^ m := by
  rw [show -Real.pi * y = -Real.pi * x + -Real.pi * (y - x) by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (exp_neg_pi_mul_nat_lt m h) (Real.exp_pos _).le

private lemma lin_sub_inv_ge_of_ge {a b y₀ y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy₀ : 0 < y₀) (hy : y₀ ≤ y) : a * y₀ - b / y₀ ≤ a * y - b / y := by
  have hy_pos : 0 < y := lt_of_lt_of_le hy₀ hy
  have hdiff : a * y - b / y - (a * y₀ - b / y₀) = (y - y₀) * (a + b / (y * y₀)) := by
    field_simp [hy_pos.ne', hy₀.ne']; ring
  linarith [mul_nonneg (sub_nonneg.mpr hy) (by positivity : 0 ≤ a + b / (y * y₀))]

private lemma lin_sub_inv_ge_sqrt3 {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : Real.sqrt 3 / 2 ≤ y) (hval : 3 * a - 4 * b = 8) : 2.3094 < a * y - b / y := by
  have h1 := lin_sub_inv_ge_of_ge ha hb (by positivity : 0 < Real.sqrt 3 / 2) hy
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt : 2.3094 < 4 / Real.sqrt 3 := by
    rw [lt_div_iff₀ (by positivity)]
    have hsq : (2.3094 * Real.sqrt 3) ^ 2 < 4 ^ 2 := by rw [mul_pow, h3sq]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have heq : a * (Real.sqrt 3 / 2) - b / (Real.sqrt 3 / 2) = 4 / Real.sqrt 3 := by
    rw [show a * (Real.sqrt 3 / 2) - b / (Real.sqrt 3 / 2) =
      (a * Real.sqrt 3 ^ 2 - 4 * b) / (2 * Real.sqrt 3) by
      field_simp [show Real.sqrt 3 ≠ 0 by positivity]; ring, h3sq,
      show a * 3 - 4 * b = 8 by linarith [hval]]
    ring
  linarith

private lemma y_pow_mul_exp_4y_sub_inv_le (k : ℕ) (hk : k ≤ 8) {a y : ℝ}
    (ha_gt : 0.866 < a) (hay : a ≤ y) (hy1 : y ≤ 1) :
    y ^ k * Real.exp (-Real.pi * (4 * y - 1 / y)) ≤
      a ^ k * Real.exp (-Real.pi * (4 * a - 1 / a)) := by
  have ha_pos : 0 < a := by linarith
  have hy_pos : 0 < y := by linarith
  have hpow : y ^ k ≤ a ^ k * Real.exp ((k : ℝ) / a * (y - a)) := by
    have h1 := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (y / a - 1)] : y / a ≤ Real.exp (y / a - 1)) k
    rw [div_pow, ← Real.exp_nat_mul, div_le_iff₀ (by positivity)] at h1
    exact h1.trans_eq (by rw [show (k : ℝ) * (y / a - 1) = (k : ℝ) / a * (y - a) by
      field_simp [ha_pos.ne']]; ring)
  have hexp : Real.exp ((k : ℝ) / a * (y - a)) * Real.exp (-Real.pi * (4 * y - 1 / y)) ≤
      Real.exp (-Real.pi * (4 * a - 1 / a)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hya : 1 ≤ 1 / (y * a) := (one_le_div (mul_pos hy_pos ha_pos)).mpr (by nlinarith)
    have hk_le : (k : ℝ) ≤ 8 := by exact_mod_cast hk
    have hka : (k : ℝ) / a ≤ 10 := (div_le_iff₀ ha_pos).mpr (by linarith)
    have hpi : 15.7075 ≤ Real.pi * (4 + 1 / (y * a)) :=
      (by norm_num : (15.7075 : ℝ) ≤ 3.1415 * 5).trans
        (mul_le_mul Real.pi_gt_d4.le (by linarith) (by norm_num) Real.pi_pos.le)
    have hprod := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hay)
      (by linarith : (k : ℝ) / a - Real.pi * (4 + 1 / (y * a)) ≤ 0)
    rw [show (k : ℝ) / a * (y - a) + -Real.pi * (4 * y - 1 / y) =
      -Real.pi * (4 * a - 1 / a) + (y - a) * ((k : ℝ) / a - Real.pi * (4 + 1 / (y * a))) by
      field_simp [hy_pos.ne', ha_pos.ne']; ring]
    linarith
  exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp (by positivity))

private lemma tsum_pow_exp_geom_le {g E : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (hE : ∀ k, 0 ≤ E k)
    {p : ℕ} (hp : p ≤ 8) {d e r : ℝ} (hd : 1 ≤ d) (he : 0 ≤ e) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdr : d ^ 8 * e ≤ r) (hg_step : ∀ k, g (k + 1) ≤ d * g k)
    (hE_step : ∀ k, E (k + 1) ≤ e * E k) :
    (Summable fun k : ℕ ↦ g k ^ p * E k) ∧
      (∑' k : ℕ, g k ^ p * E k) ≤ g 0 ^ p * E 0 / (1 - r) :=
  Real.summable_and_tsum_le_geom (fun k ↦ mul_nonneg (pow_nonneg (hg k) p) (hE k)) hr0 hr1
    fun k ↦ by
      have hp_r : g (k + 1) ^ p ≤ d ^ p * g k ^ p :=
        (pow_le_pow_left₀ (hg (k + 1)) (hg_step k) p).trans_eq (mul_pow _ _ _)
      have hnn : 0 ≤ g k ^ p * E k := mul_nonneg (pow_nonneg (hg k) p) (hE k)
      calc g (k + 1) ^ p * E (k + 1)
        _ ≤ (d ^ p * e) * (g k ^ p * E k) :=
            (mul_le_mul hp_r (hE_step k) (hE (k + 1))
              (mul_nonneg (pow_nonneg (by linarith) p) (pow_nonneg (hg k) p))).trans_eq (by ring)
        _ ≤ (d ^ 8 * e) * (g k ^ p * E k) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd hp) he) hnn
        _ ≤ r * (g k ^ p * E k) := mul_le_mul_of_nonneg_right hdr hnn

private lemma tsum_nat_k2_pow_exp4_le (p : ℕ) (hp : p ≤ 8) :
    (Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ p * (0.044 : ℝ) ^ (4 * k)) ∧
      (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ p * (0.044 : ℝ) ^ (4 * k)) ≤
        (2 : ℝ) ^ p / (1 - 1 / 1000) := by
  have hg := tsum_pow_exp_geom_le (g := fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ))
    (E := fun k : ℕ ↦ (0.044 : ℝ) ^ (4 * k)) (fun _ ↦ by positivity) (fun _ ↦ by positivity) hp
    (d := 3 / 2) (e := (0.044 : ℝ) ^ 4) (r := 1 / 1000) (by norm_num) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by push_cast; linarith) fun k ↦
      le_of_eq <| by
        rw [mul_comm ((0.044 : ℝ) ^ 4), ← pow_add, show 4 * k + 4 = 4 * (k + 1) by ring]
  exact ⟨hg.1, hg.2.trans_eq (by norm_num)⟩

private lemma tsum_nat_x52_pow_exp_le (p : ℕ) (hp : p ≤ 8) :
    (Summable fun k : ℕ ↦ ((k : ℝ) + 5 / 2) ^ p * Real.exp (-Real.pi * ((k : ℝ) + 5 / 2) ^ 2)) ∧
      (∑' k : ℕ, ((k : ℝ) + 5 / 2) ^ p *
        Real.exp (-Real.pi * ((k : ℝ) + 5 / 2) ^ 2)) ≤ 0.00002 := by
  have hg := tsum_pow_exp_geom_le (g := fun k : ℕ ↦ (k : ℝ) + 5 / 2)
    (E := fun k : ℕ ↦ Real.exp (-Real.pi * ((k : ℝ) + 5 / 2) ^ 2)) (fun _ ↦ by positivity)
    (fun _ ↦ (Real.exp_pos _).le) hp (d := 7 / 5) (e := (0.044 : ℝ) ^ 6) (r := 1 / 100)
    (by norm_num) (by positivity) (by norm_num) (by norm_num) (by norm_num)
    (fun k ↦ by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    fun k ↦ (exp_neg_pi_step_le 6 (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k] :
      (6 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 5 / 2) ^ 2 - ((k : ℝ) + 5 / 2) ^ 2)).trans_eq (mul_comm _ _)
  have ha0 := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5 / 2) hp)
    (exp_neg_pi_mul_nat_lt 6 (by norm_num : ((6 : ℕ) : ℝ) ≤ (5 / 2 : ℝ) ^ 2))
    (Real.exp_pos _).le (by positivity)
  refine ⟨hg.1, hg.2.trans ?_⟩
  simpa using (div_le_div_of_nonneg_right ha0 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 100)).trans
    (by norm_num)

private lemma summable_shift_one_exp (a : ℝ) :
    Summable fun m : ℤ ↦ Real.exp (-Real.pi * ((m : ℝ) + a) ^ 2) :=
  (Real.summable_sub_pow_mul_exp_neg_pi_mul_sq_div 0 one_pos (-a)).congr fun m ↦ by
    rw [pow_zero, one_mul, sub_neg_eq_add, div_one]

private lemma tsum_shift_one_exp_le (a : ℝ) :
    (∑' m : ℤ, Real.exp (-Real.pi * ((m : ℝ) + a) ^ 2)) ≤ 1.09 := by
  have h0 : (∑' m : ℤ, Real.exp (-Real.pi * ((m : ℝ) + a) ^ 2)) ≤ Real.jacobiTheta₃ 1 := by
    simpa only [mul_one] using Real.tsum_exp_neg_pi_mul_add_sq_le_jacobiTheta₃ zero_lt_one a
  refine h0.trans ?_
  rw [Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi zero_lt_one, Real.riemannPsi_def]
  let b : ℕ → ℝ := fun n ↦ Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * 1)
  have hg := Real.summable_and_tsum_le_geom (a := b) (fun _ ↦ (Real.exp_pos _).le)
    (by norm_num) (by norm_num : (1 / 1000 : ℝ) < 1) fun n ↦ by
      have hexp : b (n + 1) ≤ Real.exp (-Real.pi * 3) * b n := by
        dsimp [b]; rw [← Real.exp_add, Real.exp_le_exp]
        push_cast; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
      exact hexp.trans (mul_le_mul_of_nonneg_right
        (exp_neg_three_pi_lt.le.trans (by norm_num)) (Real.exp_pos _).le)
  have hb0 : b 0 ≤ (0.044 : ℝ) := by
    simpa [b] using exp_neg_pi_mul_nat_lt 1 (by norm_num : ((1 : ℕ) : ℝ) ≤ 1)
  linarith [hg.2.trans (div_le_div_of_nonneg_right hb0 (by norm_num))]

private lemma x_pow_mul_exp_neg_two_fifths_le {p : ℕ} (hp : 1 ≤ p) {b B : ℝ}
    (hb : Real.exp (-(p : ℝ)) ≤ b) (hB : (p : ℝ) ^ p * b / (3.1415 * (2 / 5 : ℝ)) ^ p ≤ B)
    (x : ℝ) : x ^ (2 * p) * Real.exp (-Real.pi * (2 / 5 : ℝ) * x ^ 2) ≤ B := by
  let c : ℝ := Real.pi * (2 / 5 : ℝ)
  have hc : (3.1415 : ℝ) * (2 / 5) ≤ c := by dsimp [c]; linarith [Real.pi_gt_d4]
  rw [show x ^ (2 * p) * Real.exp (-Real.pi * (2 / 5 : ℝ) * x ^ 2) =
    ((c * x ^ 2) ^ p * Real.exp (-(c * x ^ 2))) / c ^ p by
    dsimp [c]; rw [mul_pow, pow_mul]; field_simp]
  exact ((div_le_div_of_nonneg_right (pow_mul_exp_neg_le p hp (by positivity))
    (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hc p))).trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
      (by positivity)).trans hB)

private lemma regionRa_R1_exp_le {α y : ℝ} (hRa : (α, y) ∈ regionRa) (k : ℕ) :
    Real.exp (-Real.pi * α * rdQ 1 ((k + 1 : ℕ) : ℤ) y) ≤
      Real.exp (-Real.pi * α / y) * Real.exp (-Real.pi * ((k : ℝ) + 3 / 2) ^ 2) := by
  obtain ⟨hα, _, _, hy1, _, _, hy_pos, _⟩ := regionRa_bounds hRa
  let x : ℝ := (k : ℝ) + 3 / 2
  have hx94 : 9 / 4 ≤ x ^ 2 := by dsimp [x]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hex : x ^ 2 ≤ y + (x ^ 2 - 1) / y := by
    rw [← sub_nonneg, show y + (x ^ 2 - 1) / y - x ^ 2 = (1 - y) * (x ^ 2 - 1 - y) / y by
      field_simp [hy_pos.ne']; ring]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hy_pos.le
  rw [← Real.exp_add, Real.exp_le_exp]
  have hq : rdQ 1 ((k + 1 : ℕ) : ℤ) y = 1 / y + (y + (x ^ 2 - 1) / y) := by
    simp only [rdQ_apply, x]; push_cast; field_simp [hy_pos.ne']; ring
  have h1 := mul_le_mul_of_nonneg_left
    (hex.trans (le_mul_of_one_le_left (by linarith) hα)) Real.pi_pos.le
  rw [hq, show -Real.pi * α * (1 / y + (y + (x ^ 2 - 1) / y)) =
    -Real.pi * α / y + -(Real.pi * (α * (y + (x ^ 2 - 1) / y))) by ring]
  dsimp only [x] at h1 ⊢; linarith

private lemma regionRa_R2_exp_split_le {α y : ℝ} (hRa : (α, y) ∈ regionRa) (k : ℕ) (m : ℤ)
    {b₁ b₂ : ℝ} (hb₂ : 0 ≤ b₂)
    (hid : rdQ ((k + 2 : ℕ) : ℤ) m y = b₁ + b₂ + (((k + 2 : ℕ) : ℝ) ^ 2 - 4) * y +
      ((m : ℝ) + ((k + 2 : ℕ) : ℝ) / 2) ^ 2 / y) :
    Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y) ≤
      Real.exp (-Real.pi * α * b₁) * Real.exp (-Real.pi * b₂) * (0.044 : ℝ) ^ (4 * k) *
        Real.exp (-Real.pi * ((m : ℝ) + ((k + 2 : ℕ) : ℝ) / 2) ^ 2) := by
  obtain ⟨hα, _, _, hy1, _, _, hy_pos, hy_gt⟩ := regionRa_bounds hRa
  let n : ℝ := ((k + 2 : ℕ) : ℝ); let x : ℝ := (m : ℝ) + n / 2
  have hk_le : 5 * (k : ℝ) ≤ n ^ 2 - 4 := by
    rcases k with _ | k
    · dsimp [n]; norm_num
    · have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; dsimp [n]; push_cast; nlinarith
  have hk4 : ((4 * k : ℕ) : ℝ) ≤ α * ((n ^ 2 - 4) * y) := by
    have h5y : 4 * (k : ℝ) ≤ (5 * (k : ℝ)) * y :=
      (by linarith : 4 * (k : ℝ) ≤ (5 * (k : ℝ)) * 0.866).trans
        (mul_le_mul_of_nonneg_left hy_gt.le (by positivity))
    exact (by push_cast; linarith [h5y] : ((4 * k : ℕ) : ℝ) ≤ 5 * (k : ℝ) * y).trans
      ((mul_le_mul_of_nonneg_right hk_le hy_pos.le).trans
        (le_mul_of_one_le_left (mul_nonneg (by linarith) hy_pos.le) hα))
  have hex_tail : Real.exp (-Real.pi * α * ((n ^ 2 - 4) * y)) ≤ (0.044 : ℝ) ^ (4 * k) :=
    (exp_neg_pi_mul_nat_lt (4 * k) hk4).trans_eq' (by congr 1; ring)
  have h1 : Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y) ≤
      Real.exp (-Real.pi * α * b₁) * Real.exp (-Real.pi * b₂) *
        Real.exp (-Real.pi * α * ((n ^ 2 - 4) * y)) * Real.exp (-Real.pi * x ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hx_le := mul_le_mul_of_nonneg_left ((le_div_self (sq_nonneg x) hy_pos hy1).trans
      (le_mul_of_one_le_left (by positivity) hα)) Real.pi_pos.le
    have hb2_le := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hb₂ hα) Real.pi_pos.le
    rw [show -Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y =
      -Real.pi * α * b₁ + -Real.pi * (α * b₂) + -Real.pi * α * ((n ^ 2 - 4) * y) +
        -Real.pi * (α * (x ^ 2 / y)) by rw [hid]; dsimp [n, x]; ring]
    linarith
  exact h1.trans (by gcongr)

private lemma regionRa_R0_pow_le {α y b eb : ℝ} (hRa : (α, y) ∈ regionRa)
    (p : ℕ) (hp : p ≤ 8) (hb_pos : 0 < b) (hb1 : b ≤ 1) (hyb : y ≤ b)
    (heb : Real.exp (-Real.pi * (3 / b)) ≤ eb) :
    ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ p *
        Real.exp (-Real.pi * α * rdQ 0 ((k + 2 : ℕ) : ℤ) y) ≤
      ((2 : ℝ) ^ p * eb / (1 - 0.001)) * Real.exp (-Real.pi * α / y) := by
  obtain ⟨hα, _, _, _, _, _, hy_pos, _⟩ := regionRa_bounds hRa
  have h1b : 1 ≤ 1 / b := (one_le_div hb_pos).mpr hb1
  let E : ℕ → ℝ := fun k ↦ Real.exp (-Real.pi * (1 / b) * (((k + 2 : ℕ) : ℝ) ^ 2 - 1))
  have hg := tsum_pow_exp_geom_le (g := fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)) (E := E)
    (fun _ ↦ by positivity) (fun _ ↦ (Real.exp_pos _).le) hp (d := 3 / 2) (e := (0.044 : ℝ) ^ 5)
    (r := 1 / 1000) (by norm_num) (by positivity) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ by push_cast; linarith) fun k ↦ by
      have hdiff : (5 : ℝ) ≤ (1 / b) * (((k + 3 : ℕ) : ℝ) ^ 2 - 1) -
          (1 / b) * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) := by
        rw [← mul_sub, show (((k + 3 : ℕ) : ℝ) ^ 2 - 1) - (((k + 2 : ℕ) : ℝ) ^ 2 - 1) =
          2 * ((k + 2 : ℕ) : ℝ) + 1 by push_cast; ring]
        exact (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k] :
          (5 : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) + 1).trans (le_mul_of_one_le_left (by positivity) h1b)
      dsimp [E]; rw [show k + 1 + 2 = k + 3 by omega, mul_assoc (-Real.pi), mul_assoc (-Real.pi)]
      exact (exp_neg_pi_step_le 5 hdiff).trans_eq (mul_comm _ _)
  have ha0 : ((0 + 2 : ℕ) : ℝ) ^ p * E 0 / (1 - 1 / 1000) ≤ (2 : ℝ) ^ p * eb / (1 - 0.001) := by
    have hE0 : E 0 ≤ eb := by
      rw [show E 0 = Real.exp (-Real.pi * (3 / b)) by dsimp [E]; norm_num; ring_nf]; exact heb
    rw [show ((0 + 2 : ℕ) : ℝ) = 2 by norm_num, show (1 - 1 / 1000 : ℝ) = 1 - 0.001 by norm_num]
    gcongr
  have hterm : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ p *
      Real.exp (-Real.pi * α * rdQ 0 ((k + 2 : ℕ) : ℤ) y) ≤
      Real.exp (-Real.pi * α / y) * (((k + 2 : ℕ) : ℝ) ^ p * E k) := fun k ↦ by
    have hQ : Real.exp (-Real.pi * α * rdQ 0 ((k + 2 : ℕ) : ℤ) y) ≤
        Real.exp (-Real.pi * α / y) * E k := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hnn : 0 ≤ ((k + 2 : ℕ) : ℝ) ^ 2 - 1 := by
        have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
        nlinarith
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((one_div_le_one_div_of_le hy_pos hyb).trans (div_le_div_of_nonneg_right hα hy_pos.le))
        Real.pi_pos.le) hnn
      simp only [rdQ_apply, Int.cast_zero, Int.cast_natCast] at h1 ⊢; push_cast at h1 ⊢
      rw [show -Real.pi * α * (y * 0 ^ 2 + (((k : ℝ) + 2 + 0 / 2) ^ 2 / y)) =
        -Real.pi * α / y + -Real.pi * (α / y) * (((k : ℝ) + 2) ^ 2 - 1) by
        field_simp [hy_pos.ne']; ring]
      linarith
    exact (mul_le_mul_of_nonneg_left hQ (by positivity)).trans_eq (by ring)
  exact (((hg.1.mul_left _).of_nonneg_of_le (fun _ ↦ by positivity) hterm).tsum_le_tsum hterm
    (hg.1.mul_left _)).trans <| by
      rw [tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left (hg.2.trans ha0) (Real.exp_pos _).le).trans_eq (mul_comm _ _)

private lemma regionRa_R1_split_bound {g : ℤ → ℝ} (hg : Summable g) (hg_nn : ∀ m, 0 ≤ g m)
    {p : ℕ} (hp : p ≤ 8) {B₀ B₁ C : ℝ} (hB₁ : 0 ≤ B₁) (hC : 0 ≤ C) (h0 : 4 * g 1 ≤ B₀ * C)
    (ht : ∀ k : ℕ, 4 * g ((k + 2 : ℕ) : ℤ) ≤
      B₁ * C * (((k : ℝ) + 5 / 2) ^ p * Real.exp (-Real.pi * ((k : ℝ) + 5 / 2) ^ 2))) :
    4 * (∑' k : ℕ, g ((k + 1 : ℕ) : ℤ)) ≤ (B₀ + B₁ * 0.00002) * C := by
  rw [(summable_int_add hg 1).tsum_eq_zero_add]
  obtain ⟨hsx, hx_le⟩ := tsum_nat_x52_pow_exp_le p hp
  have hs4 : Summable fun k : ℕ ↦ 4 * g (((k + 1) + 1 : ℕ) : ℤ) :=
    (hsx.mul_left (B₁ * C)).of_nonneg_of_le (fun _ ↦ mul_nonneg (by norm_num) (hg_nn _)) ht
  have hsum := hs4.tsum_le_tsum ht (hsx.mul_left (B₁ * C))
  rw [tsum_mul_left, tsum_mul_left] at hsum
  have hts := hsum.trans (mul_le_mul_of_nonneg_left hx_le (mul_nonneg hB₁ hC))
  change 4 * (g 1 + ∑' k : ℕ, g (((k + 1) + 1 : ℕ) : ℤ)) ≤ _; rw [mul_add]; linarith

private lemma regionRa_R2_double_sum_le (g : ℤ → ℤ → ℝ)
    (hg_row : ∀ n : ℤ, Summable fun m : ℤ ↦ g n m)
    (hg_col : Summable fun n : ℤ ↦ ∑' m : ℤ, g n m)
    {p₁ p₂ q : ℕ} (hp₁ : p₁ ≤ 8) (hp₂ : p₂ ≤ 8)
    {A₁ A₂ M : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hM : 0 ≤ M)
    (hMx : ∀ x : ℝ, x ^ (2 * q) * Real.exp (-Real.pi * (2 / 5 : ℝ) * x ^ 2) ≤ M)
    (hpt : ∀ (k : ℕ) (m : ℤ), g ((k + 2 : ℕ) : ℤ) m ≤ (0.044 : ℝ) ^ (4 * k) *
      (A₁ * ((k + 2 : ℕ) : ℝ) ^ p₁ +
        A₂ * ((k + 2 : ℕ) : ℝ) ^ p₂ * ((m : ℝ) + ((k + 2 : ℕ) : ℝ) / 2) ^ (2 * q)) *
      Real.exp (-Real.pi * ((m : ℝ) + ((k + 2 : ℕ) : ℝ) / 2) ^ 2)) :
    2 * (∑' k : ℕ, ∑' m : ℤ, g ((k + 2 : ℕ) : ℤ) m) ≤
      2 * (A₁ * 1.09 * ((2 : ℝ) ^ p₁ / (1 - 1 / 1000)) +
        A₂ * M * 1.35 * ((2 : ℝ) ^ p₂ / (1 - 1 / 1000))) := by
  have hk_bd : ∀ k : ℕ, (∑' m : ℤ, g ((k + 2 : ℕ) : ℤ) m) ≤
      (A₁ * 1.09) * (((k + 2 : ℕ) : ℝ) ^ p₁ * (0.044 : ℝ) ^ (4 * k)) +
        (A₂ * M * 1.35) * (((k + 2 : ℕ) : ℝ) ^ p₂ * (0.044 : ℝ) ^ (4 * k)) := fun k ↦ by
    let n : ℝ := ((k + 2 : ℕ) : ℝ)
    let c1 : ℝ := (0.044 : ℝ) ^ (4 * k) * (A₁ * n ^ p₁)
    let c2 : ℝ := (0.044 : ℝ) ^ (4 * k) * (A₂ * M * n ^ p₂)
    have hs1 := (summable_shift_one_exp (n / 2)).mul_left c1
    have hs2 := (summable_shift_three_fifths_exp (n / 2)).mul_left c2
    have hpt' : ∀ m : ℤ, g ((k + 2 : ℕ) : ℤ) m ≤
        c1 * Real.exp (-Real.pi * ((m : ℝ) + n / 2) ^ 2) +
          c2 * Real.exp (-Real.pi * (3 / 5 : ℝ) * ((m : ℝ) + n / 2) ^ 2) := fun m ↦ by
      let x : ℝ := (m : ℝ) + n / 2
      have hsplit_e : Real.exp (-Real.pi * x ^ 2) = Real.exp (-Real.pi * (2 / 5 : ℝ) * x ^ 2) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      have hx_le : ((0.044 : ℝ) ^ (4 * k) * (A₂ * n ^ p₂)) *
          (x ^ (2 * q) * Real.exp (-Real.pi * (2 / 5 : ℝ) * x ^ 2)) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) ≤
          c2 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMx x)
          (by positivity : 0 ≤ (0.044 : ℝ) ^ (4 * k) * (A₂ * n ^ p₂)))
          (Real.exp_pos (-Real.pi * (3 / 5 : ℝ) * x ^ 2)).le).trans_eq (by dsimp [c2]; ring)
      calc g ((k + 2 : ℕ) : ℤ) m
        _ ≤ (0.044 : ℝ) ^ (4 * k) * (A₁ * n ^ p₁ + A₂ * n ^ p₂ * x ^ (2 * q)) *
              Real.exp (-Real.pi * x ^ 2) := hpt k m
        _ = c1 * Real.exp (-Real.pi * x ^ 2) + ((0.044 : ℝ) ^ (4 * k) * (A₂ * n ^ p₂)) *
              (x ^ (2 * q) * Real.exp (-Real.pi * (2 / 5 : ℝ) * x ^ 2)) *
              Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) := by rw [hsplit_e]; dsimp [c1, n, x]; ring
        _ ≤ c1 * Real.exp (-Real.pi * x ^ 2) + c2 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) :=
            add_le_add le_rfl hx_le
    have hts := (hg_row ((k + 2 : ℕ) : ℤ)).tsum_le_tsum hpt' (hs1.add hs2)
    rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left] at hts
    exact (hts.trans (add_le_add
      (mul_le_mul_of_nonneg_left (tsum_shift_one_exp_le (n / 2)) (by positivity : 0 ≤ c1))
      (mul_le_mul_of_nonneg_left (tsum_shift_three_fifths_exp_le (n / 2))
        (by positivity : 0 ≤ c2)))).trans_eq (by dsimp [c1, c2, n]; ring)
  obtain ⟨hs1, hle1⟩ := tsum_nat_k2_pow_exp4_le p₁ hp₁
  obtain ⟨hs2, hle2⟩ := tsum_nat_k2_pow_exp4_le p₂ hp₂
  have hts := (summable_int_add hg_col 2).tsum_le_tsum hk_bd
    ((hs1.mul_left (A₁ * 1.09)).add (hs2.mul_left (A₂ * M * 1.35)))
  rw [(hs1.mul_left (A₁ * 1.09)).tsum_add (hs2.mul_left (A₂ * M * 1.35)),
    tsum_mul_left, tsum_mul_left] at hts
  exact mul_le_mul_of_nonneg_left (hts.trans (add_le_add
    (mul_le_mul_of_nonneg_left hle1 (by positivity))
    (mul_le_mul_of_nonneg_left hle2 (by positivity)))) (by norm_num)

private lemma regionRa_aniso_R1_le {α y : ℝ} (hRa : (α, y) ∈ regionRa)
    (g : ℤ → ℝ) (hg : Summable g) (hg_nn : ∀ m, 0 ≤ g m) (s r : ℕ) {B₀ : ℝ} (hs2 : s ≤ 2)
    (hB0 : 2 * ((9 / 4 : ℝ) ^ s - (3 / 4 : ℝ) ^ s) ^ 2 * 0.000854 + 2 * 0.00002 ≤ B₀)
    (hbd : ∀ m : ℕ, g ((m + 1 : ℕ) : ℤ) ≤
      ((((m : ℝ) + 3 / 2) ^ (2 * s) - y ^ (2 * s)) ^ 2 / y ^ r) *
        Real.exp (-Real.pi * α * rdQ 1 ((m + 1 : ℕ) : ℤ) y)) :
    4 * (∑' k : ℕ, g ((k + 1 : ℕ) : ℤ)) ≤ B₀ * ((2 / y ^ r) * Real.exp (-Real.pi * α / y)) := by
  obtain ⟨_, _, _, hy1, _, hy2, hy_pos, _⟩ := regionRa_bounds hRa
  let C : ℝ := (2 / y ^ r) * Real.exp (-Real.pi * α / y)
  refine (regionRa_R1_split_bound hg hg_nn (p := 4 * s) (by omega)
    (B₀ := 2 * ((9 / 4 : ℝ) ^ s - (3 / 4 : ℝ) ^ s) ^ 2 * 0.000854) (B₁ := 2) (by norm_num)
    (by positivity) ?_ ?_).trans (mul_le_mul_of_nonneg_right hB0 (by positivity))
  · have h0 := hbd 0; simp only [Nat.cast_zero, zero_add] at h0
    have hy2s : (3 / 4 : ℝ) ^ s ≤ y ^ (2 * s) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) hy2 s
    have h94 : y ^ (2 * s) ≤ (9 / 4 : ℝ) ^ s := by
      rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg y) (by nlinarith [hy_pos] : y ^ 2 ≤ 9 / 4) s
    have hsq : ((3 / 2 : ℝ) ^ (2 * s) - y ^ (2 * s)) ^ 2 ≤
        ((9 / 4 : ℝ) ^ s - (3 / 4 : ℝ) ^ s) ^ 2 := by
      rw [show (3 / 2 : ℝ) ^ (2 * s) = (9 / 4 : ℝ) ^ s by rw [pow_mul]; norm_num]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have he : Real.exp (-Real.pi * α * rdQ 1 1 y) ≤ Real.exp (-Real.pi * α / y) * 0.000854 := by
      have hre := regionRa_R1_exp_le hRa 0; rw [Nat.cast_zero, zero_add] at hre
      exact hre.trans (mul_le_mul_of_nonneg_left (by
        simpa only [show ((0 : ℝ) + 3 / 2) ^ 2 = 9 / 4 by norm_num, neg_mul] using
          exp_neg_nine_quarters_pi_lt.le) (Real.exp_pos _).le)
    calc 4 * g 1
      _ ≤ 4 * ((((3 / 2 : ℝ) ^ (2 * s) - y ^ (2 * s)) ^ 2 / y ^ r) *
            Real.exp (-Real.pi * α * rdQ 1 1 y)) := mul_le_mul_of_nonneg_left h0 (by norm_num)
      _ ≤ 4 * ((((9 / 4 : ℝ) ^ s - (3 / 4 : ℝ) ^ s) ^ 2 / y ^ r) *
            (Real.exp (-Real.pi * α / y) * 0.000854)) := by gcongr
      _ = 2 * ((9 / 4 : ℝ) ^ s - (3 / 4 : ℝ) ^ s) ^ 2 * 0.000854 * C := by dsimp [C]; ring
  · intro k; let x : ℝ := (k : ℝ) + 5 / 2
    have h1 := hbd (k + 1); have he := regionRa_R1_exp_le hRa (k + 1)
    rw [show ((k + 1 : ℕ) : ℝ) + 3 / 2 = x by dsimp [x]; push_cast; ring] at h1 he
    have hx2s : y ^ (2 * s) ≤ x ^ (2 * s) :=
      pow_le_pow_left₀ hy_pos.le (by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]) (2 * s)
    have hsq : (x ^ (2 * s) - y ^ (2 * s)) ^ 2 ≤ x ^ (4 * s) :=
      (pow_le_pow_left₀ (by linarith) (by linarith [pow_nonneg hy_pos.le (2 * s)]) 2).trans_eq
        (by rw [← pow_mul]; congr 1; ring)
    calc 4 * g ((k + 2 : ℕ) : ℤ)
      _ ≤ 4 * (((x ^ (2 * s) - y ^ (2 * s)) ^ 2 / y ^ r) *
            Real.exp (-Real.pi * α * rdQ 1 ((k + 2 : ℕ) : ℤ) y)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 4 * ((x ^ (4 * s) / y ^ r) *
            (Real.exp (-Real.pi * α / y) * Real.exp (-Real.pi * x ^ 2))) := by gcongr
      _ = 2 * C * (x ^ (4 * s) * Real.exp (-Real.pi * x ^ 2)) := by dsimp [C, x]; ring

private lemma regionRa_R2_aniso_le {α y : ℝ} (hRa : (α, y) ∈ regionRa)
    (g : ℤ → ℤ → ℝ) (hg_row : ∀ n : ℤ, Summable fun m : ℤ ↦ g n m)
    (hg_col : Summable fun n : ℤ ↦ ∑' m : ℤ, g n m) (s r : ℕ) (hs2 : s ≤ 2)
    {a ea M : ℝ} (ha_gt : 0.866 < a) (hay : a ≤ y) (hM : 0 ≤ M)
    (hea : Real.exp (-Real.pi * (4 * a - 1 / a)) ≤ ea)
    (hMx : ∀ x : ℝ, x ^ (4 * s) * Real.exp (-Real.pi * (2 / 5 : ℝ) * x ^ 2) ≤ M)
    (hbd : ∀ (k : ℕ) (m : ℤ), g ((k + 2 : ℕ) : ℤ) m ≤
      ((((k + 2 : ℕ) : ℝ) ^ (2 * s) * y ^ (2 * s) -
        ((m : ℝ) + ((k + 2 : ℕ) : ℝ) / 2) ^ (2 * s)) ^ 2 / y ^ r) *
        Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y)) :
    2 * (∑' k : ℕ, ∑' m : ℤ, g ((k + 2 : ℕ) : ℤ) m) ≤
      (a ^ (4 * s) * ea * 1.09 * ((2 : ℝ) ^ (4 * s) / (1 - 1 / 1000)) +
        ea * M * 1.35 * (1 / (1 - 1 / 1000))) * ((2 / y ^ r) * Real.exp (-Real.pi * α / y)) := by
  obtain ⟨_, _, hy_lo, hy1, _, _, hy_pos, _⟩ := regionRa_bounds hRa
  let C : ℝ := (2 / y ^ r) * Real.exp (-Real.pi * α / y)
  have ha_pos : 0 < a := by linarith
  have hea_nn : 0 ≤ ea := (Real.exp_pos _).le.trans hea
  have h4nn : 0 ≤ 4 * y - 1 / y := by
    linarith [lin_sub_inv_ge_sqrt3 (a := 4) (b := 1) (by norm_num) (by norm_num)
      hy_lo (by norm_num)]
  have h4y_exp : Real.exp (-Real.pi * (4 * y - 1 / y)) ≤ ea :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (lin_sub_inv_ge_of_ge (by norm_num) (by norm_num) ha_pos hay)
      (by linarith [Real.pi_pos]))).trans hea
  have hy_exp : y ^ (4 * s) * Real.exp (-Real.pi * (4 * y - 1 / y)) ≤ a ^ (4 * s) * ea :=
    (y_pow_mul_exp_4y_sub_inv_le (4 * s) (by omega) ha_gt hay hy1).trans
      (mul_le_mul_of_nonneg_left hea (by positivity))
  have hsum := regionRa_R2_double_sum_le g hg_row hg_col (p₁ := 4 * s) (p₂ := 0) (q := 2 * s)
    (by omega) (by norm_num) (A₁ := (C / 2) * (a ^ (4 * s) * ea)) (A₂ := (C / 2) * ea) (M := M)
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) hea_nn))
    (mul_nonneg (by positivity) hea_nn) hM (fun x ↦ (hMx x).trans_eq' (by congr 2; ring))
    fun k m ↦ by
      let n : ℝ := ((k + 2 : ℕ) : ℝ); let x : ℝ := (m : ℝ) + n / 2
      have hx2s : 0 ≤ x ^ (2 * s) := by rw [pow_mul]; positivity
      have hx4s : 0 ≤ x ^ (4 * s) := by
        rw [show 4 * s = 2 * (2 * s) by omega, pow_mul]; positivity
      have hsq_le : (n ^ (2 * s) * y ^ (2 * s) - x ^ (2 * s)) ^ 2 ≤
          n ^ (4 * s) * y ^ (4 * s) + x ^ (4 * s) := by
        have hcross : 0 ≤ n ^ (2 * s) * y ^ (2 * s) * x ^ (2 * s) := mul_nonneg (by positivity) hx2s
        rw [show 4 * s = 2 * s + 2 * s by omega, pow_add, pow_add, pow_add]; linarith
      have hE := regionRa_R2_exp_split_le hRa k m (b₁ := 1 / y) (b₂ := 4 * y - 1 / y) h4nn (by
        simp only [rdQ_apply, Int.cast_natCast]; push_cast; field_simp [hy_pos.ne']; ring)
      have hid : ((n ^ (4 * s) * y ^ (4 * s) + x ^ (4 * s)) / y ^ r) *
          (Real.exp (-Real.pi * α * (1 / y)) * Real.exp (-Real.pi * (4 * y - 1 / y)) *
            (0.044 : ℝ) ^ (4 * k) * Real.exp (-Real.pi * x ^ 2)) =
          (0.044 : ℝ) ^ (4 * k) * ((C / 2) *
            (y ^ (4 * s) * Real.exp (-Real.pi * (4 * y - 1 / y))) * n ^ (4 * s) +
            (C / 2) * Real.exp (-Real.pi * (4 * y - 1 / y)) * x ^ (4 * s)) *
            Real.exp (-Real.pi * x ^ 2) := by
        dsimp [C]; rw [show -Real.pi * α * (1 / y) = -Real.pi * α / y by ring]; ring
      have hstep := mul_le_mul (div_le_div_of_nonneg_right hsq_le (pow_nonneg hy_pos.le r))
        hE (Real.exp_pos _).le (div_nonneg (by positivity) (pow_nonneg hy_pos.le r))
      have hleft : (C / 2) * (y ^ (4 * s) * Real.exp (-Real.pi * (4 * y - 1 / y))) * n ^ (4 * s) +
          (C / 2) * Real.exp (-Real.pi * (4 * y - 1 / y)) * x ^ (4 * s) ≤
          (C / 2) * (a ^ (4 * s) * ea) * n ^ (4 * s) + (C / 2) * ea * x ^ (4 * s) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_exp (by positivity))
          (by positivity)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4y_exp
            (by positivity)) hx4s)
      have hfin := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hleft (pow_nonneg (by norm_num : (0 : ℝ) ≤ 0.044) (4 * k)))
        (Real.exp_pos (-Real.pi * x ^ 2)).le
      exact (hbd k m).trans ((hstep.trans_eq hid).trans (by
        simpa [n, x, pow_zero, mul_one, show 2 * (2 * s) = 4 * s by omega] using hfin))
  exact hsum.trans_eq (by dsimp [C]; simp only [pow_zero]; ring)

/-! ### 4. Upper Bounds on $S_{d,3}$, $S_{d,4}$, and $S_{d,5}$ in $\mathcal{R}_a$ -/

private lemma regionRa_aniso_series_le {α y : ℝ} (hRa : (α, y) ∈ regionRa)
    (f : ℤ × ℤ → ℝ) (hf_nn : ∀ p, 0 ≤ f p) (hf_sum : Summable f)
    (hneg : ∀ n m : ℤ, f (-n, -m) = f (n, m)) (h0neg : ∀ m : ℤ, f (0, -m) = f (0, m))
    (h1neg : ∀ k : ℕ, f (1, -((k + 1 : ℕ) : ℤ)) = f (1, (k : ℤ))) (h00 : f (0, 0) = 0)
    (s r : ℕ) (hs2 : s ≤ 2) {a b ea eb B₀ M eps : ℝ}
    (hb_pos : 0 < b) (hb1 : b ≤ 1) (hyb : y ≤ b) (ha_gt : 0.866 < a) (hay : a ≤ y) (hM : 0 ≤ M)
    (heb : Real.exp (-Real.pi * (3 / b)) ≤ eb) (hea : Real.exp (-Real.pi * (4 * a - 1 / a)) ≤ ea)
    (hMx : ∀ x : ℝ, x ^ (4 * s) * Real.exp (-Real.pi * (2 / 5 : ℝ) * x ^ 2) ≤ M)
    (hB0 : 2 * ((9 / 4 : ℝ) ^ s - (3 / 4 : ℝ) ^ s) ^ 2 * 0.000854 + 2 * 0.00002 ≤ B₀)
    (heps : (2 : ℝ) ^ (4 * s) * eb / (1 - 0.001) + B₀ +
      (a ^ (4 * s) * ea * 1.09 * ((2 : ℝ) ^ (4 * s) / (1 - 1 / 1000)) +
        ea * M * 1.35 * (1 / (1 - 1 / 1000))) ≤ eps)
    (hf01 : 2 * f (0, 1) = (2 / y ^ r) * Real.exp (-Real.pi * α / y))
    (hf0k : ∀ k : ℕ, f (0, ((k + 2 : ℕ) : ℤ)) =
      (1 / y ^ r) * (((k + 2 : ℕ) : ℝ) ^ (4 * s) *
        Real.exp (-Real.pi * α * rdQ 0 ((k + 2 : ℕ) : ℤ) y)))
    (hf1k : ∀ m : ℕ, f (1, ((m + 1 : ℕ) : ℤ)) ≤
      ((((m : ℝ) + 3 / 2) ^ (2 * s) - y ^ (2 * s)) ^ 2 / y ^ r) *
        Real.exp (-Real.pi * α * rdQ 1 ((m + 1 : ℕ) : ℤ) y))
    (hfk2 : ∀ (k : ℕ) (m : ℤ), f (((k + 2 : ℕ) : ℤ), m) ≤
      ((((k + 2 : ℕ) : ℝ) ^ (2 * s) * y ^ (2 * s) -
        ((m : ℝ) + ((k + 2 : ℕ) : ℝ) / 2) ^ (2 * s)) ^ 2 / y ^ r) *
        Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y)) :
    ∑' p : ℤ × ℤ, f p ≤
      (1 + eps) * ((2 / y ^ r) * Real.exp (-Real.pi * α / y)) + 4 * f (1, 0) := by
  obtain ⟨_, _, _, _, _, _, hy_pos, _⟩ := regionRa_bounds hRa
  obtain ⟨hf_row, hf_col⟩ := (summable_prod_of_nonneg hf_nn).mp hf_sum
  have hsplit := tsum_prod_symm_split hf_nn hf_sum hneg h0neg h1neg h00
  let C : ℝ := (2 / y ^ r) * Real.exp (-Real.pi * α / y)
  have hC_pos : 0 < C := by positivity
  have h0 := regionRa_R0_pow_le hRa (4 * s) (by omega) hb_pos hb1 hyb heb
  have hR0 : 2 * (∑' k : ℕ, f (0, ((k + 2 : ℕ) : ℤ))) ≤
      ((2 : ℝ) ^ (4 * s) * eb / (1 - 0.001)) * C := by
    rw [show (∑' k : ℕ, f (0, ((k + 2 : ℕ) : ℤ))) = (1 / y ^ r) * ∑' k : ℕ,
      ((k + 2 : ℕ) : ℝ) ^ (4 * s) * Real.exp (-Real.pi * α * rdQ 0 ((k + 2 : ℕ) : ℤ) y) by
      rw [← tsum_mul_left]; exact tsum_congr hf0k]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 (by positivity))
      (by norm_num)).trans_eq (by dsimp [C]; ring)
  have hR1 := regionRa_aniso_R1_le hRa (fun m ↦ f (1, m)) (hf_row 1) (fun _ ↦ hf_nn _) s r hs2
    hB0 hf1k
  have hR2 := regionRa_R2_aniso_le hRa (fun n m ↦ f (n, m)) hf_row hf_col s r hs2 ha_gt hay hM
    hea hMx hfk2
  have hepsC := mul_le_mul_of_nonneg_right heps hC_pos.le
  rw [add_mul, add_mul] at hepsC
  rw [hsplit, hf01]
  dsimp only [C] at hR0 hR1 hR2 hepsC
  linarith [hR0, hR1, hR2, hepsC]

/-- Upper bound for `S_d3` throughout `regionRa`. -/
theorem regionRa_S_d3_le {α y : ℝ} (hRa : (α, y) ∈ regionRa) :
    S_d3 α y ≤
      (1 + 0.015) * (2 / y ^ 4) * Real.exp (-Real.pi * α / y) +
        4 * (1 - 1 / (4 * y ^ 2)) ^ 2 * Real.exp (-Real.pi * α * (y + 1 / (4 * y))) := by
  obtain ⟨hα, _, hy_lo, hy1, _, _, hy_pos, _⟩ := regionRa_bounds hRa
  have hα_pos : 0 < α := by linarith
  let f : ℤ × ℤ → ℝ := fun p ↦ rdA p.1 p.2 y * Real.exp (-Real.pi * α * rdQ p.1 p.2 y)
  have he0 : Real.exp (-Real.pi * (4 * (Real.sqrt 3 / 2) - 1 / (Real.sqrt 3 / 2))) ≤ 0.00071 :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (lin_sub_inv_ge_sqrt3 (a := 4) (b := 1)
      (by norm_num) (by norm_num) le_rfl (by norm_num)).le
      (by linarith [Real.pi_pos]))).trans exp_neg_pi_mul_23094_lt.le
  have hpow4 : (Real.sqrt 3 / 2) ^ (4 * 1) = 9 / 16 := by
    rw [div_pow, show Real.sqrt 3 ^ (4 * 1) = (Real.sqrt 3 ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]; norm_num
  have h := regionRa_aniso_series_le hRa f
    (fun p ↦ mul_nonneg (rdA_nonneg _ _ _) (Real.exp_pos _).le) (summable_S_d3_term hα_pos hy_pos)
    (fun n m ↦ by simp only [f, rdA_apply, rdQ_apply]; push_cast; ring)
    (fun m ↦ by simp only [f, rdA_apply, rdQ_apply]; push_cast; ring)
    (fun k ↦ by simp only [f, rdA_apply, rdQ_apply]; push_cast; ring) (by simp [f, rdA_apply])
    1 4 (by norm_num) zero_lt_one le_rfl hy1 half_sqrt3_gt hy_lo (by norm_num : (0 : ℝ) ≤ 0.37)
    (eps := 0.015) (by simpa using exp_neg_three_pi_lt.le) he0
    (x_pow_mul_exp_neg_two_fifths_le (p := 2) (by norm_num) (b := 1 / 7) (B := 0.37)
      (by simpa using exp_neg_two_lt.le) (by norm_num))
    (by norm_num : _ ≤ (0.0040 : ℝ)) (by rw [hpow4]; norm_num)
    (by dsimp [f]; simp only [rdA_apply, rdQ_apply]; ring_nf)
    (fun k ↦ by dsimp [f]; simp only [rdA_apply, rdQ_apply, Int.cast_zero]; push_cast; simp; ring)
    (fun m ↦ le_of_eq <| by
      simp only [f, rdA_apply, Int.cast_one, Int.cast_natCast]
      push_cast; field_simp [hy_pos.ne']; ring)
    (fun k m ↦ le_of_eq <| by
      simp only [f, rdA_apply, Int.cast_natCast]; push_cast; field_simp [hy_pos.ne'])
  have hf10 : 4 * f (1, 0) =
      4 * (1 - 1 / (4 * y ^ 2)) ^ 2 * Real.exp (-Real.pi * α * (y + 1 / (4 * y))) := by
    dsimp [f]; simp only [rdA_apply, rdQ_apply]; ring_nf
  rw [S_d3_apply]; simp only [← rdA_apply, ← rdQ_apply]
  exact h.trans_eq (by rw [hf10]; ring)

/-- Upper bound for `S_d4` throughout `regionRa`. -/
theorem regionRa_S_d4_le {α y : ℝ} (hRa : (α, y) ∈ regionRa) :
    S_d4 α y ≤
      4 * (1 + 0.015) * (y + 1 / (4 * y)) * Real.exp (-Real.pi * α * (y + 1 / (4 * y))) := by
  obtain ⟨hα, _, hy_lo, hy1, hαy, hy2, hy_pos, _⟩ := regionRa_bounds hRa
  have hα_pos : 0 < α := by linarith
  let f : ℤ × ℤ → ℝ := fun p ↦
    (p.1 : ℝ) ^ 2 * rdQ p.1 p.2 y * Real.exp (-Real.pi * α * rdQ p.1 p.2 y)
  have hf_sum := summable_S_d4_term hα_pos hy_pos
  obtain ⟨hf_row, hf_col⟩ := (summable_prod_of_nonneg (fun p ↦ mul_nonneg
    (mul_nonneg (sq_nonneg _) (rdQ_nonneg _ _ hy_pos)) (Real.exp_pos _).le)).mp hf_sum
  have hsplit := tsum_prod_symm_split (f := f)
    (fun p ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (rdQ_nonneg _ _ hy_pos)) (Real.exp_pos _).le)
    hf_sum (fun n m ↦ by simp only [f, rdQ_apply]; push_cast; ring)
    (fun m ↦ by simp [f]) (fun k ↦ by simp only [f, rdQ_apply]; push_cast; ring) (by simp [f])
  let D : ℝ := 4 * (y + 1 / (4 * y)) * Real.exp (-Real.pi * α * (y + 1 / (4 * y)))
  have hD_pos : 0 < D := by positivity
  have hR1 : 4 * (∑' k : ℕ, f (1, ((k + 1 : ℕ) : ℤ))) ≤ 0.006 * D := by
    refine (regionRa_R1_split_bound (hf_row 1)
      (fun m ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (rdQ_nonneg _ _ hy_pos)) (Real.exp_pos _).le)
      (p := 2) (by norm_num) (B₀ := 3 * (0.044 : ℝ) ^ 2) (B₁ := 6) (by norm_num) hD_pos.le
      ?_ ?_).trans (mul_le_mul_of_nonneg_right (by norm_num) hD_pos.le)
    · have hq : rdQ 1 1 y ≤ 3 * (y + 1 / (4 * y)) := by
        rw [rdQ_apply, ← sub_nonneg]; push_cast
        rw [show 3 * (y + 1 / (4 * y)) - (y * 1 ^ 2 + (1 + 1 / 2) ^ 2 / y) =
          2 * (y ^ 2 - 3 / 4) / y by field_simp [hy_pos.ne']; ring]
        exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) hy_pos.le
      have he : Real.exp (-Real.pi * α * rdQ 1 1 y) ≤
          Real.exp (-Real.pi * α * (y + 1 / (4 * y))) * (0.044 : ℝ) ^ 2 := by
        have h1 : rdQ 1 1 y = y + 1 / (4 * y) + 2 / y := by
          simp only [rdQ_apply]; push_cast; field_simp [hy_pos.ne']; ring
        have h2 : (2 : ℝ) ≤ α * (2 / y) := by rw [show α * (2 / y) = 2 * (α / y) by ring]; linarith
        rw [h1, show -Real.pi * α * (y + 1 / (4 * y) + 2 / y) =
          -Real.pi * α * (y + 1 / (4 * y)) + -Real.pi * (α * (2 / y)) by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h2
          (by linarith [Real.pi_pos]))).trans (exp_neg_pi_mul_nat_lt 2 le_rfl))
          (Real.exp_pos _).le
      calc 4 * f (1, 1) = 4 * rdQ 1 1 y * Real.exp (-Real.pi * α * rdQ 1 1 y) := by dsimp [f]; ring
        _ ≤ 4 * (3 * (y + 1 / (4 * y))) *
              (Real.exp (-Real.pi * α * (y + 1 / (4 * y))) * (0.044 : ℝ) ^ 2) := by gcongr
        _ = 3 * (0.044 : ℝ) ^ 2 * D := by dsimp [D]; ring
    · intro k; let x : ℝ := (k : ℝ) + 5 / 2
      have hx2 : 25 / 4 ≤ x ^ 2 := by dsimp [x]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hq : rdQ 1 ((k + 2 : ℕ) : ℤ) y ≤ 2 * x ^ 2 * (y + 1 / (4 * y)) := by
        rw [rdQ_apply, ← sub_nonneg]; push_cast
        rw [show 2 * x ^ 2 * (y + 1 / (4 * y)) - (y * 1 ^ 2 + ((k : ℝ) + 2 + 1 / 2) ^ 2 / y) =
          ((2 * x ^ 2 - 1) * y ^ 2 - x ^ 2 / 2) / y by dsimp [x]; field_simp [hy_pos.ne']; ring]
        exact div_nonneg (by nlinarith) hy_pos.le
      have he : Real.exp (-Real.pi * α * rdQ 1 ((k + 2 : ℕ) : ℤ) y) ≤
          Real.exp (-Real.pi * α * (y + 1 / (4 * y))) * (3 * Real.exp (-Real.pi * x ^ 2)) := by
        have h1 : rdQ 1 ((k + 2 : ℕ) : ℤ) y = (y + 1 / (4 * y)) + (x ^ 2 - 1 / 4) / y := by
          simp only [rdQ_apply, x]; push_cast; field_simp [hy_pos.ne']; ring
        have h2 := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (by linarith : 0 ≤ x ^ 2 - 1 / 4) hαy) Real.pi_pos.le
        have hex1 : Real.exp (-Real.pi * α * rdQ 1 ((k + 2 : ℕ) : ℤ) y) ≤
            Real.exp (-Real.pi * α * (y + 1 / (4 * y))) *
              (Real.exp (Real.pi / 4) * Real.exp (-Real.pi * x ^ 2)) := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, h1,
            show -Real.pi * α * (y + 1 / (4 * y) + (x ^ 2 - 1 / 4) / y) =
              -Real.pi * α * (y + 1 / (4 * y)) + -(Real.pi * (α / y * (x ^ 2 - 1 / 4))) by ring]
          linarith
        exact hex1.trans (by gcongr; exact exp_pi_div_four_le)
      calc 4 * f (1, ((k + 2 : ℕ) : ℤ))
        _ = 4 * rdQ 1 ((k + 2 : ℕ) : ℤ) y *
              Real.exp (-Real.pi * α * rdQ 1 ((k + 2 : ℕ) : ℤ) y) := by dsimp [f]; push_cast; ring
        _ ≤ 4 * (2 * x ^ 2 * (y + 1 / (4 * y))) *
              (Real.exp (-Real.pi * α * (y + 1 / (4 * y))) *
                (3 * Real.exp (-Real.pi * x ^ 2))) := by gcongr
        _ = 6 * D * (x ^ 2 * Real.exp (-Real.pi * x ^ 2)) := by dsimp [D]; ring
  have h3ge : 2.3094 < 3 * y - 1 / (4 * y) := by
    linarith [lin_sub_inv_ge_sqrt3 (a := 3) (b := 1 / 4) (by norm_num) (by norm_num) hy_lo
      (by norm_num), show (1 / 4 : ℝ) / y = 1 / (4 * y) by ring]
  have h3y_exp : Real.exp (-Real.pi * (3 * y - 1 / (4 * y))) ≤ 0.00071 :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h3ge.le
      (by linarith [Real.pi_pos]))).trans exp_neg_pi_mul_23094_lt.le
  have hR2 := regionRa_R2_double_sum_le (fun n m ↦ f (n, m)) hf_row hf_col
    (p₁ := 4) (p₂ := 2) (q := 1) (by norm_num) (by norm_num)
    (A₁ := (D / 4) * 0.00071) (A₂ := (D / 4) * 0.00071) (M := 0.32)
    (by positivity) (by positivity) (by norm_num)
    (x_pow_mul_exp_neg_two_fifths_le (p := 1) le_rfl (b := 2 / 5) (B := 0.32)
      (by simpa using exp_neg_one_lt.le) (by norm_num))
    fun k m ↦ by
      let n : ℝ := ((k + 2 : ℕ) : ℝ); let x : ℝ := (m : ℝ) + n / 2
      have hq : rdQ ((k + 2 : ℕ) : ℤ) m y ≤ (n ^ 2 + x ^ 2) * (y + 1 / (4 * y)) := by
        rw [← sub_nonneg, rdQ_apply]; simp only [Int.cast_natCast]
        rw [show (n ^ 2 + x ^ 2) * (y + 1 / (4 * y)) - (y * n ^ 2 + x ^ 2 / y) =
          (n ^ 2 / 4 + (y ^ 2 - 3 / 4) * x ^ 2) / y by field_simp [hy_pos.ne']; ring]
        exact div_nonneg (add_nonneg (by positivity) (mul_nonneg (by linarith) (sq_nonneg x)))
          hy_pos.le
      have hE := regionRa_R2_exp_split_le hRa k m (b₁ := y + 1 / (4 * y))
        (b₂ := 3 * y - 1 / (4 * y)) (by linarith) (by
          simp only [rdQ_apply, Int.cast_natCast]; push_cast; field_simp [hy_pos.ne']; ring)
      calc f (((k + 2 : ℕ) : ℤ), m)
        _ ≤ n ^ 2 * ((n ^ 2 + x ^ 2) * (y + 1 / (4 * y))) *
              (Real.exp (-Real.pi * α * (y + 1 / (4 * y))) *
                Real.exp (-Real.pi * (3 * y - 1 / (4 * y))) *
                (0.044 : ℝ) ^ (4 * k) * Real.exp (-Real.pi * x ^ 2)) := by
            dsimp only [f]; rw [Int.cast_natCast]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hq (sq_nonneg n)) hE
              (Real.exp_pos _).le (by positivity)
        _ = (0.044 : ℝ) ^ (4 * k) * (D / 4) * n ^ 2 *
              ((n ^ 2 + x ^ 2) * Real.exp (-Real.pi * (3 * y - 1 / (4 * y)))) *
              Real.exp (-Real.pi * x ^ 2) := by dsimp [D]; ring
        _ ≤ (0.044 : ℝ) ^ (4 * k) * (D / 4) * n ^ 2 * ((n ^ 2 + x ^ 2) * 0.00071) *
              Real.exp (-Real.pi * x ^ 2) := by gcongr
        _ = _ := by dsimp [n, x]; ring
  have hR2' : 2 * (∑' k : ℕ, ∑' m : ℤ, f (((k + 2 : ℕ) : ℤ), m)) ≤ 0.0069 * D :=
    hR2.trans (by norm_num; linarith)
  have hf01 : f (0, 1) = 0 := by simp [f]
  have hf0k : (∑' k : ℕ, f (0, ((k + 2 : ℕ) : ℤ))) = 0 := by simp [f]
  have hf10 : 4 * f (1, 0) = D := by dsimp [f, D]; simp only [rdQ_apply]; ring_nf
  rw [S_d4_apply]; simp only [← rdQ_apply]
  change ∑' p : ℤ × ℤ, f p ≤ _; rw [hsplit, hf01, hf0k, hf10]
  linarith [hR2', show 4 * (1 + 0.015) * (y + 1 / (4 * y)) *
    Real.exp (-Real.pi * α * (y + 1 / (4 * y))) = (1 + 0.015) * D by dsimp [D]; ring]

/-- Repaired upper bound for `S_d5` throughout `regionRa`. -/
theorem lemma433_repaired {α y : ℝ} (hRa : (α, y) ∈ regionRa) :
    S_d5 α y ≤
      (1 + 0.11) * (2 / y ^ 6) * Real.exp (-Real.pi * α / y) +
        4 * (1 - 1 / (4 * y ^ 2)) ^ 2 * (y + 1 / (4 * y)) ^ 2 *
          Real.exp (-Real.pi * α * (y + 1 / (4 * y))) := by
  obtain ⟨hα, _, hy_lo, hy1, _, _, hy_pos, _⟩ := regionRa_bounds hRa
  have hα_pos : 0 < α := by linarith
  let f : ℤ × ℤ → ℝ := fun p ↦
    rdA p.1 p.2 y * rdQ p.1 p.2 y ^ 2 * Real.exp (-Real.pi * α * rdQ p.1 p.2 y)
  have hf10 : 4 * f (1, 0) = 4 * (1 - 1 / (4 * y ^ 2)) ^ 2 * (y + 1 / (4 * y)) ^ 2 *
      Real.exp (-Real.pi * α * (y + 1 / (4 * y))) := by
    dsimp [f]; simp only [rdA_apply, rdQ_apply]; ring_nf
  have hmain := fun {a b ea eb : ℝ} (hb_pos : 0 < b) (hb1 : b ≤ 1) (hyb : y ≤ b)
      (ha_gt : 0.866 < a) (hay : a ≤ y) (heb : Real.exp (-Real.pi * (3 / b)) ≤ eb)
      (hea : Real.exp (-Real.pi * (4 * a - 1 / a)) ≤ ea)
      (hnum : (2 : ℝ) ^ 8 * eb / (1 - 0.001) + 0.0355 +
        (a ^ 8 * ea * 1.09 * ((2 : ℝ) ^ 8 / (1 - 1 / 1000)) +
          ea * 1.91 * 1.35 * (1 / (1 - 1 / 1000))) ≤ 0.11) ↦
    regionRa_aniso_series_le hRa f
      (fun p ↦ mul_nonneg (mul_nonneg (rdA_nonneg _ _ _) (sq_nonneg _)) (Real.exp_pos _).le)
      (summable_S_d5_term hα_pos hy_pos)
      (fun n m ↦ by simp only [f, rdA_apply, rdQ_apply]; push_cast; ring)
      (fun m ↦ by simp only [f, rdA_apply, rdQ_apply]; push_cast; ring)
      (fun k ↦ by simp only [f, rdA_apply, rdQ_apply]; push_cast; ring) (by simp [f, rdA_apply])
      2 6 le_rfl hb_pos hb1 hyb ha_gt hay (by norm_num : (0 : ℝ) ≤ 1.91) heb hea
      (x_pow_mul_exp_neg_two_fifths_le (p := 4) (by norm_num) (b := 1 / 54) (B := 1.91)
        (by simpa using exp_neg_four_lt.le) (by norm_num))
      (by norm_num : _ ≤ (0.0355 : ℝ)) hnum
      (by dsimp [f]; simp only [rdA_apply, rdQ_apply]; ring_nf)
      (fun k ↦ by dsimp [f]; simp only [rdA_apply, rdQ_apply, Int.cast_zero]; push_cast; simp; ring)
      (fun m ↦ le_of_eq <| by
        simp only [f, rdA_apply, rdQ_apply, Int.cast_one, Int.cast_natCast]
        push_cast; field_simp [hy_pos.ne']; ring)
      (fun k m ↦ le_of_eq <| by
        simp only [f, rdA_apply, rdQ_apply, Int.cast_natCast]; push_cast; field_simp [hy_pos.ne']
        ring)
  rw [S_d5_apply]; simp only [← rdA_apply, ← rdQ_apply]
  rcases le_or_gt y 0.92 with hy92 | hy92
  · have h75 : Real.exp (-Real.pi * (3 / (0.92 : ℝ))) ≤ 0.0000359 := by
      rw [show (3 / (0.92 : ℝ)) = 75 / 23 by norm_num]
      exact (Real.exp_neg_pi_mul_lt_of_bound (75 / 23) 0.0000359 10 (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])).le
    have he0 : Real.exp (-Real.pi * (4 * (Real.sqrt 3 / 2) - 1 / (Real.sqrt 3 / 2))) ≤ 0.00071 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (lin_sub_inv_ge_sqrt3 (a := 4) (b := 1)
        (by norm_num) (by norm_num) le_rfl (by norm_num)).le
        (by linarith [Real.pi_pos]))).trans exp_neg_pi_mul_23094_lt.le
    have hpow8 : (Real.sqrt 3 / 2) ^ 8 = 81 / 256 := by
      rw [div_pow, show Real.sqrt 3 ^ 8 = (Real.sqrt 3 ^ 2) ^ 4 by ring,
        Real.sq_sqrt (by norm_num)]; norm_num
    exact (hmain (by norm_num) (by norm_num) hy92 half_sqrt3_gt hy_lo h75 he0
      (by rw [hpow8]; norm_num)).trans_eq (by rw [hf10]; ring)
  · have he92 : Real.exp (-Real.pi * (4 * (0.92 : ℝ) - 1 / 0.92)) ≤ 0.000291 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by norm_num :
        2.593 ≤ 4 * (0.92 : ℝ) - 1 / 0.92) (by linarith [Real.pi_pos]))).trans
        (Real.exp_neg_pi_mul_lt_of_bound 2.593 0.000291 10 (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])).le
    exact (hmain zero_lt_one le_rfl hy1 (by norm_num) hy92.le
      (by simpa using exp_neg_three_pi_lt.le) he92 (by norm_num)).trans_eq (by rw [hf10]; ring)

/-! ### 5. Repaired Lower-Bound Function and Mixed-Derivative Lower Bound on $\mathcal{R}_a$ -/

/-- Repaired subleading coefficient $H_{\mathrm{rep}}(\alpha, y)$ in the mixed-derivative lower
bound on $\mathcal{R}_a$. -/
def H_rep (α y : ℝ) : ℝ :=
  18 * Real.pi * α * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) +
    8 * Real.pi * α * y ^ 3 * (y + 1 / (4 * y)) ^ 2 - 10 * (y ^ 2 - 1 / 4) ^ 2 -
    20 * (1 + 0.015) * y ^ 3 * (y + 1 / (4 * y)) -
    4 * Real.pi ^ 2 * α ^ 2 * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) ^ 2

/-- Unapplied definitional unfolding of `H_rep`. -/
lemma H_rep_def : H_rep = fun α y ↦
    18 * Real.pi * α * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) +
      8 * Real.pi * α * y ^ 3 * (y + 1 / (4 * y)) ^ 2 - 10 * (y ^ 2 - 1 / 4) ^ 2 -
      20 * (1 + 0.015) * y ^ 3 * (y + 1 / (4 * y)) -
      4 * Real.pi ^ 2 * α ^ 2 * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) ^ 2 := by rfl

/-- Applied definitional unfolding of `H_rep`. -/
@[simp] theorem H_rep_apply (α y : ℝ) : H_rep α y =
    18 * Real.pi * α * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) +
      8 * Real.pi * α * y ^ 3 * (y + 1 / (4 * y)) ^ 2 - 10 * (y ^ 2 - 1 / 4) ^ 2 -
      20 * (1 + 0.015) * y ^ 3 * (y + 1 / (4 * y)) -
      4 * Real.pi ^ 2 * α ^ 2 * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) ^ 2 := by rfl

/-- Repaired lower-bound function $\mathcal{L}_{a,\mathrm{rep}}(\alpha; y)$ controlling
$(\partial_{yy\alpha} + \frac{2}{y}\partial_{y\alpha})\mathcal{W}_{1/(2\pi)}(\alpha;
\frac{1}{2} + i y)$ on $\mathcal{R}_a$. -/
def lowerBoundLa_repaired (α y : ℝ) : ℝ :=
  9 * Real.pi * α / y - 5 * (1 + 0.015) - 2 * (1 + 0.11) * Real.pi ^ 2 * α ^ 2 / y ^ 2 +
    H_rep α y * Real.exp (-Real.pi * α * (y - 3 / (4 * y)))

/-- Unapplied definitional unfolding of `lowerBoundLa_repaired`. -/
lemma lowerBoundLa_repaired_def : lowerBoundLa_repaired = fun α y ↦
    9 * Real.pi * α / y - 5 * (1 + 0.015) - 2 * (1 + 0.11) * Real.pi ^ 2 * α ^ 2 / y ^ 2 +
      H_rep α y * Real.exp (-Real.pi * α * (y - 3 / (4 * y))) := by rfl

/-- Applied definitional unfolding of `lowerBoundLa_repaired`. -/
@[simp] theorem lowerBoundLa_repaired_apply (α y : ℝ) : lowerBoundLa_repaired α y =
    9 * Real.pi * α / y - 5 * (1 + 0.015) - 2 * (1 + 0.11) * Real.pi ^ 2 * α ^ 2 / y ^ 2 +
      H_rep α y * Real.exp (-Real.pi * α * (y - 3 / (4 * y))) := by rfl

/-- Repaired lower bound for $(\partial_{yy\alpha} + \frac{2}{y}\partial_{y\alpha})
\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ throughout `regionRa`. -/
theorem lemma430_repaired {α y : ℝ} (hRa : (α, y) ∈ regionRa) :
    Real.pi / y ^ 4 * Real.exp (-Real.pi * α / y) * lowerBoundLa_repaired α y ≤
      deriv (fun a : ℝ ↦
        deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) a
          (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t) y +
        (2 / y) * deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) a
          (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y) α := by
  obtain ⟨hα, _, _, _, _, _, hy_pos, _⟩ := regionRa_bounds hRa
  have hα_pos : 0 < α := by linarith
  have h1 := mul_le_mul_of_nonneg_left (lemma423 hα_pos hy_pos)
    (show 0 ≤ (9 / 2) * Real.pi ^ 2 * α by positivity)
  have h6 := mul_le_mul_of_nonneg_left (lemma432 hα_pos hy_pos)
    (show 0 ≤ 2 * Real.pi ^ 2 * α / y by positivity)
  have h3 := mul_le_mul_of_nonneg_left (regionRa_S_d3_le hRa)
    (show 0 ≤ 5 * Real.pi / 2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left (regionRa_S_d4_le hRa)
    (show 0 ≤ 5 * Real.pi / y by positivity)
  have h5 := mul_le_mul_of_nonneg_left (lemma433_repaired hRa)
    (show 0 ≤ Real.pi ^ 3 * α ^ 2 by positivity)
  rw [lemma429 hα_pos hy_pos]
  have he : Real.exp (-Real.pi * α * (y + 1 / (4 * y))) =
      Real.exp (-Real.pi * α / y) * Real.exp (-Real.pi * α * (y - 3 / (4 * y))) := by
    rw [← Real.exp_add]; congr 1; field_simp [hy_pos.ne']; ring
  have hcomb :
      (9 / 2) * Real.pi ^ 2 * α * ((2 / y ^ 5) * Real.exp (-Real.pi * α / y) +
        4 * (1 - 1 / (4 * y ^ 2)) ^ 2 * (y + 1 / (4 * y)) *
          Real.exp (-Real.pi * α * (y + 1 / (4 * y)))) +
      (2 * Real.pi ^ 2 * α / y) * (4 * (y + 1 / (4 * y)) ^ 2 *
        Real.exp (-Real.pi * α * (y + 1 / (4 * y)))) -
      (5 * Real.pi / 2) * ((1 + 0.015) * (2 / y ^ 4) * Real.exp (-Real.pi * α / y) +
        4 * (1 - 1 / (4 * y ^ 2)) ^ 2 * Real.exp (-Real.pi * α * (y + 1 / (4 * y)))) -
      (5 * Real.pi / y) * (4 * (1 + 0.015) * (y + 1 / (4 * y)) *
        Real.exp (-Real.pi * α * (y + 1 / (4 * y)))) -
      Real.pi ^ 3 * α ^ 2 * ((1 + 0.11) * (2 / y ^ 6) * Real.exp (-Real.pi * α / y) +
        4 * (1 - 1 / (4 * y ^ 2)) ^ 2 * (y + 1 / (4 * y)) ^ 2 *
          Real.exp (-Real.pi * α * (y + 1 / (4 * y)))) ≤
      (9 / 2) * Real.pi ^ 2 * α * S_d1 α y + (2 * Real.pi ^ 2 * α / y) * S_d6 α y -
        (5 * Real.pi / 2) * S_d3 α y - (5 * Real.pi / y) * S_d4 α y -
        Real.pi ^ 3 * α ^ 2 * S_d5 α y := by linarith
  refine le_trans (le_of_eq ?_) hcomb
  rw [lowerBoundLa_repaired_apply, H_rep_apply, he]
  field_simp [Real.pi_ne_zero, hα_pos.ne', hy_pos.ne']; ring

end Papers.arxiv_2302_05042

end
