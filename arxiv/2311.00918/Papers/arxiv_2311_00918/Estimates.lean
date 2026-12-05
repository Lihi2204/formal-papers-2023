module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, Xiaowen Zhu, "Topological
   Edge Spectrum Along Curved Interfaces", arXiv:2311.00918, https://arxiv.org/abs/2311.00918,
   DOI: https://doi.org/10.1093/imrn/rnae212. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00918.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Normed.Ring.Units

/-!
# Lattice Decay Estimates, Schur Test, Trace-Class Kernels, and Combes–Thomas Resolvent Bounds

This module proves the quantitative lattice sum bounds, Schur operator norm test, operator-kernel
constructors, Combes–Thomas sum estimates, two-site lattice convolution estimate, Hilbert–Schmidt
and trace-class kernel criteria, and the Combes–Thomas resolvent decay theorem on
$\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$ under standard Lean axioms.

## Main declarations

- `summable_exp_neg_two_mul_int`, `tsum_exp_neg_two_mul_int_le`,
  `summable_exp_neg_two_mul_l1Norm`, `tsum_exp_neg_two_mul_l1Norm_le`,
  `tsum_exp_neg_two_mul_l1Norm_tail_le`: exponential lattice sum bounds on $\mathbb{Z}$ and
  $\mathbb{Z}^2$ (`\label{eq-1e}`).
- `norm_le_of_schur`, `mkOfBlockKernel`, `opBlock_mkOfBlockKernel`, `norm_mkOfBlockKernel_le`,
  `norm_le_four_div_cube_of_isShortRange`: Schur's test, bounded operator construction from
  block kernels, and the $\nu$-short-range operator norm bound $\|H\| \le 4\nu^{-3}$
  (`\label{eq-1g}`).
- `summable_combesThomasSum_term`, `combesThomasSum_nonneg`, `combesThomasSum_div_le_div`,
  `combesThomasSum_div_le_sixteen_div_pow_four`: finiteness and monotonicity bounds
  $S_\alpha / \alpha \le S_\nu / \nu \le 16 \nu^{-4}$ for the Combes–Thomas kernel sum
  (`\label{eq-1h}`).
- `tsum_exp_neg_two_mul_conv_le`, `summable_pair_exp_chain`, `tsum_pair_exp_chain_le`:
  one-dimensional exponential convolution (`\label{eq-1o}`) and the two-site lattice convolution
  estimate (`\label{eq-1r}`).
- `isHilbertSchmidt_of_summable_opBlock_sq`, `mem_traceClass_of_opBlock_le_exp`,
  `norm_operatorTrace_le_mul_tsum_opBlock_diag`: Hilbert–Schmidt and trace-class criteria from
  block kernel decay and diagonal trace bounds.
- `notMem_spectrum_and_norm_inv_le_of_infDist_pos`, `combesThomas_resolvent_bound`:
  self-adjoint resolvent norm bound and the Combes–Thomas exponential resolvent decay estimate
  (`\label{prop: CTthm}`).

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2311.00918`):
- Section 3.1 & Appendix A (`\label{eq-1e}`, `\label{eq-1g}`, `\label{eq-1h}`, `\label{eq-1o}`,
  `\label{eq-1r}`): lattice exponential sums, Schur bound, $S_\alpha$, and two-site convolution.
- Section 3.1 (Proposition 2): `combesThomas_resolvent_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00918

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 1. Exponential Lattice Sum Bounds (`\label{eq-1e}`) -/

private lemma summable_and_tsum_exp_neg_two_mul_int {a : ℝ} (ha : 0 < a) :
    Summable (fun s : ℤ ↦ Real.exp (-2 * a * |(s : ℝ)|)) ∧
      (∑' s : ℤ, Real.exp (-2 * a * |(s : ℝ)|)) =
        (1 + Real.exp (-2 * a)) / (1 - Real.exp (-2 * a)) := by
  set r : ℝ := Real.exp (-2 * a)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeom : Summable fun n : ℕ ↦ r ^ n := summable_geometric_of_lt_one hr0 hr1
  have hpos_fun :
      (fun n : ℕ ↦ Real.exp (-2 * a * |((n : ℤ) : ℝ)|)) = fun n : ℕ ↦ r ^ n := by
    ext n
    simp only [Int.cast_natCast, Nat.abs_cast, r, ← Real.exp_nat_mul]
    ring_nf
  have hneg_fun :
      (fun n : ℕ ↦ Real.exp (-2 * a * |((-(n + 1 : ℤ) : ℤ) : ℝ)|)) =
        fun n : ℕ ↦ r * r ^ n := by
    ext n
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hcast : (((-(n + 1 : ℤ) : ℤ) : ℝ)) = -((n : ℝ) + 1) := by push_cast; ring
    rw [hcast, abs_neg, abs_of_nonneg hpos]
    simp only [r, ← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  have h1 : Summable fun n : ℕ ↦ Real.exp (-2 * a * |((n : ℤ) : ℝ)|) := by
    rw [hpos_fun]; exact hgeom
  have h2 : Summable fun n : ℕ ↦ Real.exp (-2 * a * |((-(n + 1 : ℤ) : ℤ) : ℝ)|) := by
    rw [hneg_fun]; exact hgeom.mul_left r
  refine ⟨Summable.of_nat_of_neg_add_one h1 h2, ?_⟩
  rw [tsum_of_nat_of_neg_add_one h1 h2, hpos_fun, hneg_fun, tsum_mul_left,
    tsum_geometric_of_lt_one hr0 hr1]
  have hne : 1 - r ≠ 0 := sub_ne_zero.2 hr1.ne'
  field_simp

theorem summable_exp_neg_two_mul_int {a : ℝ} (ha : 0 < a) :
    Summable fun s : ℤ ↦ Real.exp (-2 * a * |(s : ℝ)|) :=
  (summable_and_tsum_exp_neg_two_mul_int ha).1

private lemma tsum_exp_neg_two_mul_int_eq_cosh_div_sinh {a : ℝ} (ha : 0 < a) :
    (∑' s : ℤ, Real.exp (-2 * a * |(s : ℝ)|)) = Real.cosh a / Real.sinh a := by
  rw [(summable_and_tsum_exp_neg_two_mul_int ha).2, Real.cosh_eq, Real.sinh_eq]
  have hexp : Real.exp a ≠ 0 := Real.exp_ne_zero a
  have hmul : Real.exp a * Real.exp (-2 * a) = Real.exp (-a) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp a * (1 + Real.exp (-2 * a)) = Real.exp a + Real.exp (-a) := by
    rw [mul_add, mul_one, hmul]
  have h2 : Real.exp a * (1 - Real.exp (-2 * a)) = Real.exp a - Real.exp (-a) := by
    rw [mul_sub, mul_one, hmul]
  have hden : Real.exp a - Real.exp (-a) ≠ 0 := by
    have hlt : Real.exp (-a) < Real.exp a := Real.exp_lt_exp.2 (by linarith)
    linarith
  have hden2 : 1 - Real.exp (-2 * a) ≠ 0 :=
    sub_ne_zero.2 (Real.exp_lt_one_iff.2 (by linarith)).ne'
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_div_iff hden2 hden]
  calc
    (1 + Real.exp (-2 * a)) * (Real.exp a - Real.exp (-a))
        = (Real.exp a * (1 + Real.exp (-2 * a))) * (1 - Real.exp (-2 * a)) := by
          rw [← h2]; ring
    _ = (Real.exp a + Real.exp (-a)) * (1 - Real.exp (-2 * a)) := by rw [h1]

private lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  let f : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hcont : ContinuousOn f (Set.Icc 0 u) := by fun_prop
  have hderiv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt f (t * Real.sinh t) t := by
    intro t _
    have h1 := (hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)
    have h2 := h1.sub (Real.hasDerivAt_sinh t)
    convert h2 using 1
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hu_pos hcont hderiv
  have hc0 : 0 ≤ c := hc.1.le
  have hder0 : 0 ≤ c * Real.sinh c := mul_nonneg hc0 (Real.sinh_nonneg_iff.2 hc0)
  rw [hslope] at hder0
  have hf0 : f 0 = 0 := by simp [f]
  have hfu : 0 ≤ f u := by
    have hmul : 0 ≤ (f u - f 0) / (u - 0) * (u - 0) :=
      mul_nonneg hder0 (sub_pos.2 hu_pos).le
    rwa [div_mul_cancel₀ _ (sub_ne_zero.2 hu_pos.ne'), hf0, sub_zero] at hmul
  linarith [show f u = u * Real.cosh u - Real.sinh u from rfl]

private lemma mul_cosh_le_two_sinh {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    a * Real.cosh a ≤ 2 * Real.sinh a := by
  let g : ℝ → ℝ := fun t ↦ 2 * Real.sinh t - t * Real.cosh t
  have hcont : ContinuousOn g (Set.Icc 0 a) := by fun_prop
  have hderiv : ∀ t ∈ Set.Ioo 0 a, HasDerivAt g (Real.cosh t - t * Real.sinh t) t := by
    intro t _
    have h1 := ((Real.hasDerivAt_sinh t).const_mul 2).sub
      ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t))
    convert h1 using 1
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ ha0 hcont hderiv
  have hc0 : 0 ≤ c := hc.1.le
  have hc1 : c ≤ 1 := hc.2.le.trans ha1
  have hsinh0 : 0 ≤ Real.sinh c := Real.sinh_nonneg_iff.2 hc0
  have hsub : Real.sinh c < Real.cosh c := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-c)]
  have hder0 : 0 ≤ Real.cosh c - c * Real.sinh c := by
    have hcs : c * Real.sinh c ≤ 1 * Real.sinh c := mul_le_mul_of_nonneg_right hc1 hsinh0
    linarith
  rw [hslope] at hder0
  have hg0 : g 0 = 0 := by simp [g]
  have hga : 0 ≤ g a := by
    have hmul : 0 ≤ (g a - g 0) / (a - 0) * (a - 0) :=
      mul_nonneg hder0 (sub_pos.2 ha0).le
    rwa [div_mul_cancel₀ _ (sub_ne_zero.2 ha0.ne'), hg0, sub_zero] at hmul
  linarith [show g a = 2 * Real.sinh a - a * Real.cosh a from rfl]

private lemma three_mul_cosh_le_four_sinh {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    3 * u * Real.cosh u ≤ 4 * Real.sinh u := by
  let g : ℝ → ℝ := fun t ↦ 4 * Real.sinh t - 3 * t * Real.cosh t
  have hcont : ContinuousOn g (Set.Icc 0 u) := by fun_prop
  have hderiv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt g (Real.cosh t - 3 * t * Real.sinh t) t := by
    intro t _
    have h1 := ((Real.hasDerivAt_sinh t).const_mul 4).sub
      (((hasDerivAt_id' t).const_mul 3).mul (Real.hasDerivAt_cosh t))
    convert h1 using 1
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hu0 hcont hderiv
  have hc0 : 0 ≤ c := hc.1.le
  have hc1 : c ≤ 1 / 2 := hc.2.le.trans hu1
  have hsinh : Real.sinh c ≤ c * Real.cosh c := sinh_le_mul_cosh hc0
  have hcosh_pos : 0 < Real.cosh c := Real.cosh_pos c
  have hsq : c ^ 2 ≤ 1 / 4 := by nlinarith
  have hder0 : 0 ≤ Real.cosh c - 3 * c * Real.sinh c := by
    have h1 : 3 * c * Real.sinh c ≤ 3 * c * (c * Real.cosh c) :=
      mul_le_mul_of_nonneg_left hsinh (by linarith)
    have h2 : 3 * c * (c * Real.cosh c) = (3 * c ^ 2) * Real.cosh c := by ring
    have h3 : (3 * c ^ 2) * Real.cosh c ≤ (3 / 4 : ℝ) * Real.cosh c :=
      mul_le_mul_of_nonneg_right (by linarith) hcosh_pos.le
    linarith
  rw [hslope] at hder0
  have hg0 : g 0 = 0 := by simp [g]
  have hgu : 0 ≤ g u := by
    have hmul : 0 ≤ (g u - g 0) / (u - 0) * (u - 0) :=
      mul_nonneg hder0 (sub_pos.2 hu0).le
    rwa [div_mul_cancel₀ _ (sub_ne_zero.2 hu0.ne'), hg0, sub_zero] at hmul
  linarith [show g u = 4 * Real.sinh u - 3 * u * Real.cosh u from rfl]

theorem tsum_exp_neg_two_mul_int_le {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (∑' s : ℤ, Real.exp (-2 * a * |(s : ℝ)|)) ≤ 2 / a := by
  rw [tsum_exp_neg_two_mul_int_eq_cosh_div_sinh ha0]
  have hsinh : 0 < Real.sinh a := Real.sinh_pos_iff.2 ha0
  rw [div_le_div_iff₀ hsinh ha0]
  linarith [mul_cosh_le_two_sinh ha0 ha1]

theorem summable_exp_neg_two_mul_l1Norm {a : ℝ} (ha : 0 < a) :
    Summable fun x : ℤ × ℤ ↦ Real.exp (-2 * a * (l1Norm x : ℝ)) := by
  have hs := summable_exp_neg_two_mul_int ha
  have hprod : Summable fun x : ℤ × ℤ ↦
      Real.exp (-2 * a * |(x.1 : ℝ)|) * Real.exp (-2 * a * |(x.2 : ℝ)|) :=
    summable_mul_of_summable_norm hs.norm hs.norm
  refine hprod.congr fun x ↦ ?_
  rw [l1Norm_cast_real, mul_add, Real.exp_add]

theorem tsum_exp_neg_two_mul_l1Norm_le {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (∑' x : ℤ × ℤ, Real.exp (-2 * a * (l1Norm x : ℝ))) ≤ 4 / a ^ 2 := by
  have hs := summable_exp_neg_two_mul_int ha0
  have heq : (fun x : ℤ × ℤ ↦ Real.exp (-2 * a * (l1Norm x : ℝ))) =
      fun x : ℤ × ℤ ↦ Real.exp (-2 * a * |(x.1 : ℝ)|) * Real.exp (-2 * a * |(x.2 : ℝ)|) := by
    ext x
    rw [l1Norm_cast_real, mul_add, Real.exp_add]
  rw [heq, (tsum_mul_tsum_of_summable_norm hs.norm hs.norm).symm]
  have hle := tsum_exp_neg_two_mul_int_le ha0 ha1
  have hnonneg : 0 ≤ ∑' s : ℤ, Real.exp (-2 * a * |(s : ℝ)|) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  calc
    (∑' s : ℤ, Real.exp (-2 * a * |(s : ℝ)|)) * (∑' s : ℤ, Real.exp (-2 * a * |(s : ℝ)|))
        ≤ (2 / a) * (2 / a) := mul_le_mul hle hle hnonneg (by positivity)
    _ = 4 / a ^ 2 := by ring

private lemma tsum_exp_neg_l1Norm_le {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (∑' x : ℤ × ℤ, Real.exp (-a * (l1Norm x : ℝ))) ≤ 8 / a ^ 2 := by
  have hu0 : 0 < a / 2 := by positivity
  have hu1 : a / 2 ≤ 1 / 2 := by linarith
  have h1d : (∑' s : ℤ, Real.exp (-a * |(s : ℝ)|)) ≤ 8 / (3 * a) := by
    have heq : (fun s : ℤ ↦ Real.exp (-a * |(s : ℝ)|)) =
        fun s : ℤ ↦ Real.exp (-2 * (a / 2) * |(s : ℝ)|) := by
      ext s; ring_nf
    rw [heq, tsum_exp_neg_two_mul_int_eq_cosh_div_sinh hu0]
    have hsinh : 0 < Real.sinh (a / 2) := Real.sinh_pos_iff.2 hu0
    rw [div_le_div_iff₀ hsinh (by positivity)]
    have hbound := three_mul_cosh_le_four_sinh hu0 hu1
    linarith
  have hs : Summable fun s : ℤ ↦ Real.exp (-a * |(s : ℝ)|) :=
    (summable_exp_neg_two_mul_int hu0).congr fun s ↦ by congr 1; ring
  have heq2 : (fun x : ℤ × ℤ ↦ Real.exp (-a * (l1Norm x : ℝ))) =
      fun x : ℤ × ℤ ↦ Real.exp (-a * |(x.1 : ℝ)|) * Real.exp (-a * |(x.2 : ℝ)|) := by
    ext x
    rw [l1Norm_cast_real, mul_add, Real.exp_add]
  rw [heq2, (tsum_mul_tsum_of_summable_norm hs.norm hs.norm).symm]
  have hnonneg : 0 ≤ ∑' s : ℤ, Real.exp (-a * |(s : ℝ)|) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  calc
    (∑' s : ℤ, Real.exp (-a * |(s : ℝ)|)) * (∑' s : ℤ, Real.exp (-a * |(s : ℝ)|))
        ≤ (8 / (3 * a)) * (8 / (3 * a)) := mul_le_mul h1d h1d hnonneg (by positivity)
    _ = 64 / (9 * a ^ 2) := by ring
    _ ≤ 8 / a ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos ha0]

theorem tsum_exp_neg_two_mul_l1Norm_tail_le {a R : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (_hR : 0 ≤ R) :
    (∑' x : {x : ℤ × ℤ // R ≤ (l1Norm x : ℝ)}, Real.exp (-2 * a * (l1Norm x.1 : ℝ))) ≤
      (8 / a ^ 2) * Real.exp (-a * R) := by
  have hs_half : Summable fun x : ℤ × ℤ ↦ Real.exp (-a * (l1Norm x : ℝ)) :=
    (summable_exp_neg_two_mul_l1Norm (by positivity : 0 < a / 2)).congr fun x ↦ by
      congr 1; ring
  have hs_sub :
      Summable fun x : {x : ℤ × ℤ // R ≤ (l1Norm x : ℝ)} ↦
        Real.exp (-2 * a * (l1Norm x.1 : ℝ)) :=
    (summable_exp_neg_two_mul_l1Norm ha0).subtype _
  have hs_dom :
      Summable fun x : {x : ℤ × ℤ // R ≤ (l1Norm x : ℝ)} ↦
        Real.exp (-a * R) * Real.exp (-a * (l1Norm x.1 : ℝ)) :=
    (hs_half.subtype _).mul_left _
  have hle_pt :
      ∀ x : {x : ℤ × ℤ // R ≤ (l1Norm x : ℝ)},
        Real.exp (-2 * a * (l1Norm x.1 : ℝ)) ≤
          Real.exp (-a * R) * Real.exp (-a * (l1Norm x.1 : ℝ)) := by
    rintro ⟨x, hx⟩
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  calc
    (∑' x : {x : ℤ × ℤ // R ≤ (l1Norm x : ℝ)}, Real.exp (-2 * a * (l1Norm x.1 : ℝ)))
        ≤ ∑' x : {x : ℤ × ℤ // R ≤ (l1Norm x : ℝ)},
            Real.exp (-a * R) * Real.exp (-a * (l1Norm x.1 : ℝ)) :=
          hs_sub.tsum_le_tsum hle_pt hs_dom
    _ = Real.exp (-a * R) *
          ∑' x : {x : ℤ × ℤ // R ≤ (l1Norm x : ℝ)}, Real.exp (-a * (l1Norm x.1 : ℝ)) :=
          tsum_mul_left
    _ ≤ Real.exp (-a * R) * ∑' x : ℤ × ℤ, Real.exp (-a * (l1Norm x : ℝ)) := by
          gcongr
          exact Summable.tsum_subtype_le (fun x : ℤ × ℤ ↦ Real.exp (-a * (l1Norm x : ℝ)))
            {x : ℤ × ℤ | R ≤ (l1Norm x : ℝ)} (fun _ ↦ (Real.exp_pos _).le) hs_half
    _ ≤ Real.exp (-a * R) * (8 / a ^ 2) := by
          gcongr
          exact tsum_exp_neg_l1Norm_le ha0 ha1
    _ = (8 / a ^ 2) * Real.exp (-a * R) := mul_comm _ _

/-! ### 2. Schur Test, Kernel Operators, and Combes–Thomas (`\label{eq-1g}`, `\label{eq-1h}`) -/

private lemma summable_kernel_apply_of_row {d : ℕ}
    (K : ℤ × ℤ → ℤ × ℤ → FiberSpace d →L[ℂ] FiberSpace d)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖)) (u : LatticeL2 d) (x : ℤ × ℤ) :
    Summable fun y : ℤ × ℤ ↦ K x y (u y) := by
  refine .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
    ((hrow x).mul_right ‖u‖))
  calc
    ‖K x y (u y)‖ ≤ ‖K x y‖ * ‖u y‖ := (K x y).le_opNorm (u y)
    _ ≤ ‖K x y‖ * ‖u‖ := by gcongr; exact lp.norm_apply_le_norm (by norm_num) u y

private lemma schur_kernel_memℓp_and_norm_le {d : ℕ}
    (K : ℤ × ℤ → ℤ × ℤ → FiberSpace d →L[ℂ] FiberSpace d) {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖) ∧ ∑' y, ‖K x y‖ ≤ M₁)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖) ∧ ∑' x, ‖K x y‖ ≤ M₂)
    (u : LatticeL2 d) :
    Memℓp (fun x : ℤ × ℤ ↦ ∑' y : ℤ × ℤ, K x y (u y)) 2 ∧
      (∑' x : ℤ × ℤ, ‖∑' y : ℤ × ℤ, K x y (u y)‖ ^ 2) ≤ M₁ * M₂ * ‖u‖ ^ 2 := by
  have hu2 : Summable fun y : ℤ × ℤ ↦ ‖u y‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have htsum_u2 : (∑' y : ℤ × ℤ, ‖u y‖ ^ 2) = ‖u‖ ^ 2 := by
    have hs := lp.hasSum_norm (p := 2) (by norm_num) u
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs.tsum_eq
  have hswap : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ ‖K p.2 p.1‖ * ‖u p.1‖ ^ 2 := by
    refine (summable_prod_of_nonneg (fun p ↦ by positivity)).2 ⟨?_, ?_⟩
    · intro y
      exact (hcol y).1.mul_right (‖u y‖ ^ 2)
    · refine .of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun y ↦ ?_)
        (hu2.mul_left M₂)
      dsimp only
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (hcol y).2 (sq_nonneg _)
  have hprod_sum : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ ‖K p.1 p.2‖ * ‖u p.2‖ ^ 2 := by
    simpa only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] using hswap.prod_symm
  have hiter_sum : Summable fun x : ℤ × ℤ ↦ ∑' y : ℤ × ℤ, ‖K x y‖ * ‖u y‖ ^ 2 :=
    ((summable_prod_of_nonneg (fun p ↦ by positivity)).1 hprod_sum).2
  have hrow_u2 (x : ℤ × ℤ) : Summable fun y : ℤ × ℤ ↦ ‖K x y‖ * ‖u y‖ ^ 2 :=
    ((summable_prod_of_nonneg (fun p ↦ by positivity)).1 hprod_sum).1 x
  have hrow_u (x : ℤ × ℤ) : Summable fun y : ℤ × ℤ ↦ ‖K x y‖ * ‖u y‖ :=
    .of_nonneg_of_le (fun _ ↦ by positivity)
      (fun y ↦ mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) u y)
        (norm_nonneg _))
      ((hrow x).1.mul_right ‖u‖)
  have hpt_sq (x : ℤ × ℤ) :
      ‖∑' y : ℤ × ℤ, K x y (u y)‖ ^ 2 ≤ M₁ * ∑' y : ℤ × ℤ, ‖K x y‖ * ‖u y‖ ^ 2 := by
    have hnorm_le : ‖∑' y : ℤ × ℤ, K x y (u y)‖ ≤ ∑' y : ℤ × ℤ, ‖K x y‖ * ‖u y‖ := by
      have h1 : ‖∑' y : ℤ × ℤ, K x y (u y)‖ ≤ ∑' y : ℤ × ℤ, ‖K x y (u y)‖ :=
        norm_tsum_le_tsum_norm (summable_kernel_apply_of_row K (fun z ↦ (hrow z).1) u x).norm
      have h2 : (∑' y : ℤ × ℤ, ‖K x y (u y)‖) ≤ ∑' y : ℤ × ℤ, ‖K x y‖ * ‖u y‖ :=
        (summable_kernel_apply_of_row K (fun z ↦ (hrow z).1) u x).norm.tsum_le_tsum
          (fun y ↦ (K x y).le_opNorm (u y)) (hrow_u x)
      exact h1.trans h2
    have hcs : (∑' y : ℤ × ℤ, ‖K x y‖ * ‖u y‖) ^ 2 ≤
        M₁ * ∑' y : ℤ × ℤ, ‖K x y‖ * ‖u y‖ ^ 2 := by
      have hfin : ∀ s : Finset (ℤ × ℤ),
          (∑ y ∈ s, ‖K x y‖ * ‖u y‖) ^ 2 ≤
            M₁ * ∑' y : ℤ × ℤ, ‖K x y‖ * ‖u y‖ ^ 2 := by
        intro s
        have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq s
          (fun y ↦ Real.sqrt ‖K x y‖) (fun y ↦ Real.sqrt ‖K x y‖ * ‖u y‖)
        have hrewrite :
            (∑ y ∈ s, Real.sqrt ‖K x y‖ * (Real.sqrt ‖K x y‖ * ‖u y‖)) =
              ∑ y ∈ s, ‖K x y‖ * ‖u y‖ := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
        have hsq1 : (∑ y ∈ s, Real.sqrt ‖K x y‖ ^ 2) = ∑ y ∈ s, ‖K x y‖ :=
          Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (norm_nonneg _)
        have hsq2 :
            (∑ y ∈ s, (Real.sqrt ‖K x y‖ * ‖u y‖) ^ 2) = ∑ y ∈ s, ‖K x y‖ * ‖u y‖ ^ 2 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
        rw [hrewrite, hsq1, hsq2] at hcs0
        have h1 : (∑ y ∈ s, ‖K x y‖) ≤ M₁ :=
          ((hrow x).1.sum_le_tsum s fun _ _ ↦ norm_nonneg _).trans (hrow x).2
        have h2 : (∑ y ∈ s, ‖K x y‖ * ‖u y‖ ^ 2) ≤ ∑' y : ℤ × ℤ, ‖K x y‖ * ‖u y‖ ^ 2 :=
          (hrow_u2 x).sum_le_tsum s fun _ _ ↦ by positivity
        exact hcs0.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ by positivity) hM₁)
      have htend :
          Tendsto (fun s : Finset (ℤ × ℤ) ↦ (∑ y ∈ s, ‖K x y‖ * ‖u y‖) ^ 2) atTop
            (𝓝 ((∑' y : ℤ × ℤ, ‖K x y‖ * ‖u y‖) ^ 2)) :=
        ((hrow_u x).hasSum.pow 2)
      exact le_of_tendsto htend (Eventually.of_forall hfin)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs
  have hs_out : Summable fun x : ℤ × ℤ ↦ ‖∑' y : ℤ × ℤ, K x y (u y)‖ ^ 2 :=
    .of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt_sq (hiter_sum.mul_left M₁)
  refine ⟨?_, ?_⟩
  · rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs_out
  · calc
      (∑' x : ℤ × ℤ, ‖∑' y : ℤ × ℤ, K x y (u y)‖ ^ 2)
          ≤ ∑' x : ℤ × ℤ, M₁ * ∑' y : ℤ × ℤ, ‖K x y‖ * ‖u y‖ ^ 2 :=
            hs_out.tsum_le_tsum hpt_sq (hiter_sum.mul_left M₁)
      _ = M₁ * ∑' x : ℤ × ℤ, ∑' y : ℤ × ℤ, ‖K x y‖ * ‖u y‖ ^ 2 := tsum_mul_left
      _ = M₁ * ∑' y : ℤ × ℤ, ∑' x : ℤ × ℤ, ‖K x y‖ * ‖u y‖ ^ 2 := by
            rw [(hprod_sum.tsum_comm' (fun x ↦ hrow_u2 x)
              (fun y ↦ (hcol y).1.mul_right _)).symm]
      _ = M₁ * ∑' y : ℤ × ℤ, (∑' x : ℤ × ℤ, ‖K x y‖) * ‖u y‖ ^ 2 := by
            rw [tsum_congr fun y ↦ tsum_mul_right]
      _ ≤ M₁ * ∑' y : ℤ × ℤ, M₂ * ‖u y‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ hM₁
            have hs_col_u2 :
                Summable fun y : ℤ × ℤ ↦ (∑' x : ℤ × ℤ, ‖K x y‖) * ‖u y‖ ^ 2 := by
              simpa only [tsum_mul_right] using
                ((summable_prod_of_nonneg (fun p ↦ by positivity)).1 hswap).2
            exact hs_col_u2.tsum_le_tsum
              (fun y ↦ mul_le_mul_of_nonneg_right (hcol y).2 (sq_nonneg _))
              (hu2.mul_left M₂)
      _ = M₁ * (M₂ * ∑' y : ℤ × ℤ, ‖u y‖ ^ 2) := by rw [tsum_mul_left]
      _ = M₁ * M₂ * ‖u‖ ^ 2 := by rw [htsum_u2]; ring

theorem norm_le_of_schur {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d) {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖opBlock A x y‖) ∧ ∑' y, ‖opBlock A x y‖ ≤ M₁)
    (hcol : ∀ y, Summable (fun x ↦ ‖opBlock A x y‖) ∧ ∑' x, ‖opBlock A x y‖ ≤ M₂) :
    ‖A‖ ≤ Real.sqrt (M₁ * M₂) := by
  refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  have hsq : ‖A u‖ ^ 2 ≤ M₁ * M₂ * ‖u‖ ^ 2 := by
    have hnorm := lp.hasSum_norm (p := 2) (by norm_num) (A u)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
    rw [← hnorm.tsum_eq]
    have heq : (fun x : ℤ × ℤ ↦ ‖(A u) x‖ ^ 2) =
        fun x : ℤ × ℤ ↦ ‖∑' y : ℤ × ℤ, opBlock A x y (u y)‖ ^ 2 := by
      ext x
      rw [(hasSum_opBlock_apply A u x).tsum_eq]
    rw [heq]
    exact (schur_kernel_memℓp_and_norm_le (opBlock A) hM₁ hrow hcol u).2
  have hrhs : (Real.sqrt (M₁ * M₂) * ‖u‖) ^ 2 = M₁ * M₂ * ‖u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hM₁ hM₂)]
  rw [← Real.sqrt_sq (norm_nonneg (A u)), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
    (norm_nonneg u))]
  exact Real.sqrt_le_sqrt (hsq.trans_eq hrhs.symm)

/-- Construct a bounded operator on $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$ from a block kernel
$K(\mathbf{x}, \mathbf{y})$ satisfying uniform row and column $\ell^1$-bounds (Schur's test). -/
def mkOfBlockKernel {d : ℕ} (K : ℤ × ℤ → ℤ × ℤ → FiberSpace d →L[ℂ] FiberSpace d)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖) ∧ ∑' y, ‖K x y‖ ≤ M₁)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖) ∧ ∑' x, ‖K x y‖ ≤ M₂) :
    LatticeL2 d →L[ℂ] LatticeL2 d :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun x ↦ ∑' y : ℤ × ℤ, K x y (u y),
          (schur_kernel_memℓp_and_norm_le K hM₁ hrow hcol u).1⟩
      map_add' := fun u v ↦ lp.ext (funext fun x ↦ by
        change (∑' y, K x y (u y + v y)) =
          (∑' y, K x y (u y)) + (∑' y, K x y (v y))
        simp_rw [map_add]
        exact (summable_kernel_apply_of_row K (fun z ↦ (hrow z).1) u x).tsum_add
          (summable_kernel_apply_of_row K (fun z ↦ (hrow z).1) v x))
      map_smul' := fun c u ↦ lp.ext (funext fun x ↦ by
        change (∑' y, K x y (c • u y)) = c • (∑' y, K x y (u y))
        simp_rw [map_smul]
        exact (summable_kernel_apply_of_row K (fun z ↦ (hrow z).1) u x).tsum_const_smul c) }
    (Real.sqrt (M₁ * M₂))
    fun u ↦ by
      have hmem := schur_kernel_memℓp_and_norm_le K hM₁ hrow hcol u
      have hnorm := lp.hasSum_norm (p := 2) (by norm_num)
        (⟨fun x ↦ ∑' y : ℤ × ℤ, K x y (u y), hmem.1⟩ : LatticeL2 d)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
      have hsq : ‖(⟨fun x ↦ ∑' y : ℤ × ℤ, K x y (u y), hmem.1⟩ : LatticeL2 d)‖ ^ 2 ≤
          (Real.sqrt (M₁ * M₂) * ‖u‖) ^ 2 := by
        rw [← hnorm.tsum_eq, mul_pow, Real.sq_sqrt (mul_nonneg hM₁ hM₂)]
        exact hmem.2
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
        (norm_nonneg u))]
      exact Real.sqrt_le_sqrt hsq

@[simp]
theorem opBlock_mkOfBlockKernel {d : ℕ}
    (K : ℤ × ℤ → ℤ × ℤ → FiberSpace d →L[ℂ] FiberSpace d) {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖) ∧ ∑' y, ‖K x y‖ ≤ M₁)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖) ∧ ∑' x, ‖K x y‖ ≤ M₂)
    (x y : ℤ × ℤ) :
    opBlock (mkOfBlockKernel K hM₁ hM₂ hrow hcol) x y = K x y := by
  apply ContinuousLinearMap.ext
  intro v
  rw [opBlock_apply]
  change (∑' z : ℤ × ℤ,
    K x z ((lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v) z)) = K x y v
  rw [tsum_eq_single y]
  · simp
  · intro z hz
    have h0 : (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v) z = 0 :=
      lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v hz
    rw [h0, map_zero]

theorem norm_mkOfBlockKernel_le {d : ℕ}
    (K : ℤ × ℤ → ℤ × ℤ → FiberSpace d →L[ℂ] FiberSpace d) {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖) ∧ ∑' y, ‖K x y‖ ≤ M₁)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖) ∧ ∑' x, ‖K x y‖ ≤ M₂) :
    ‖mkOfBlockKernel K hM₁ hM₂ hrow hcol‖ ≤ Real.sqrt (M₁ * M₂) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

@[simp]
theorem opBlock_mulOp_mul {d : ℕ} (f : ℤ × ℤ → ℂ) {K : ℝ} (hK0 : 0 ≤ K)
    (hf : ∀ x, ‖f x‖ ≤ K) (A : LatticeL2 d →L[ℂ] LatticeL2 d) (x y : ℤ × ℤ) :
    opBlock (mulOp d f hK0 hf * A) x y = f x • opBlock A x y := by
  ext v
  simp [opBlock_apply, mulOp_apply]

@[simp]
theorem opBlock_mul_mulOp {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d) (f : ℤ × ℤ → ℂ)
    {K : ℝ} (hK0 : 0 ≤ K) (hf : ∀ x, ‖f x‖ ≤ K) (x y : ℤ × ℤ) :
    opBlock (A * mulOp d f hK0 hf) x y = f y • opBlock A x y := by
  have hcomp : (mulOp d f hK0 hf).comp (siteIncl d y) = f y • siteIncl d y := by
    apply ContinuousLinearMap.ext
    intro v
    refine lp.ext (funext fun z ↦ ?_)
    rw [comp_apply, smul_apply, siteIncl_apply, mulOp_apply]
    by_cases hzy : z = y
    · subst hzy; simp
    · have h1 : (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v) z = 0 :=
        lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v hzy
      rw [h1, smul_zero, lp.coeFn_smul, Pi.smul_apply, h1, smul_zero]
  rw [opBlock_def, ContinuousLinearMap.mul_def, comp_assoc A, hcomp, comp_smul, comp_smul,
    ← opBlock_def]

@[simp]
theorem opBlock_mulOp_self {d : ℕ} (f : ℤ × ℤ → ℂ) {K : ℝ} (hK0 : 0 ≤ K)
    (hf : ∀ x, ‖f x‖ ≤ K) (x : ℤ × ℤ) :
    opBlock (mulOp d f hK0 hf) x x = f x • ContinuousLinearMap.id ℂ (FiberSpace d) := by
  ext v
  simp [opBlock_apply, mulOp_apply]

theorem opBlock_mulOp_of_ne {d : ℕ} (f : ℤ × ℤ → ℂ) {K : ℝ} (hK0 : 0 ≤ K)
    (hf : ∀ x, ‖f x‖ ≤ K) {x y : ℤ × ℤ} (hxy : x ≠ y) :
    opBlock (mulOp d f hK0 hf) x y = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [opBlock_apply, mulOp_apply, zero_apply]
  have h0 : (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v) x = 0 :=
    lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v hxy
  rw [h0, smul_zero]

theorem norm_le_four_div_cube_of_isShortRange {d : ℕ} {ν : ℝ}
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hH : IsShortRange ν H) :
    ‖H‖ ≤ 4 / ν ^ 3 := by
  have hsum_row (x : ℤ × ℤ) :
      Summable (fun y ↦ ‖opBlock H x y‖) ∧ ∑' y, ‖opBlock H x y‖ ≤ 4 / ν ^ 3 := by
    have hdom : Summable fun y : ℤ × ℤ ↦ ν⁻¹ * Real.exp (-2 * ν * l1Dist x y) := by
      have he := (Equiv.subLeft x).summable_iff.2 (summable_exp_neg_two_mul_l1Norm hν0)
      refine (he.congr fun y ↦ ?_).mul_left ν⁻¹
      simp [l1Dist_def]
    have hs : Summable fun y : ℤ × ℤ ↦ ‖opBlock H x y‖ :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ isShortRange_iff.1 hH x y) hdom
    refine ⟨hs, ?_⟩
    calc
      (∑' y : ℤ × ℤ, ‖opBlock H x y‖)
          ≤ ∑' y : ℤ × ℤ, ν⁻¹ * Real.exp (-2 * ν * l1Dist x y) :=
            hs.tsum_le_tsum (fun y ↦ isShortRange_iff.1 hH x y) hdom
      _ = ν⁻¹ * ∑' y : ℤ × ℤ, Real.exp (-2 * ν * (l1Norm (x - y) : ℝ)) := by
            simp_rw [l1Dist_def]; exact tsum_mul_left
      _ = ν⁻¹ * ∑' z : ℤ × ℤ, Real.exp (-2 * ν * (l1Norm z : ℝ)) := by
            congr 1
            exact (Equiv.subLeft x).tsum_eq fun z : ℤ × ℤ ↦ Real.exp (-2 * ν * (l1Norm z : ℝ))
      _ ≤ ν⁻¹ * (4 / ν ^ 2) := by
            gcongr; exact tsum_exp_neg_two_mul_l1Norm_le hν0 hν1
      _ = 4 / ν ^ 3 := by ring
  have hsum_col (y : ℤ × ℤ) :
      Summable (fun x ↦ ‖opBlock H x y‖) ∧ ∑' x, ‖opBlock H x y‖ ≤ 4 / ν ^ 3 := by
    have hdom : Summable fun x : ℤ × ℤ ↦ ν⁻¹ * Real.exp (-2 * ν * l1Dist x y) := by
      have he := (Equiv.subRight y).summable_iff.2 (summable_exp_neg_two_mul_l1Norm hν0)
      refine (he.congr fun x ↦ ?_).mul_left ν⁻¹
      simp [l1Dist_def]
    have hs : Summable fun x : ℤ × ℤ ↦ ‖opBlock H x y‖ :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ isShortRange_iff.1 hH x y) hdom
    refine ⟨hs, ?_⟩
    calc
      (∑' x : ℤ × ℤ, ‖opBlock H x y‖)
          ≤ ∑' x : ℤ × ℤ, ν⁻¹ * Real.exp (-2 * ν * l1Dist x y) :=
            hs.tsum_le_tsum (fun x ↦ isShortRange_iff.1 hH x y) hdom
      _ = ν⁻¹ * ∑' x : ℤ × ℤ, Real.exp (-2 * ν * (l1Norm (x - y) : ℝ)) := by
            simp_rw [l1Dist_def]; exact tsum_mul_left
      _ = ν⁻¹ * ∑' z : ℤ × ℤ, Real.exp (-2 * ν * (l1Norm z : ℝ)) := by
            congr 1
            exact (Equiv.subRight y).tsum_eq fun z : ℤ × ℤ ↦ Real.exp (-2 * ν * (l1Norm z : ℝ))
      _ ≤ ν⁻¹ * (4 / ν ^ 2) := by
            gcongr; exact tsum_exp_neg_two_mul_l1Norm_le hν0 hν1
      _ = 4 / ν ^ 3 := by ring
  have hschur := norm_le_of_schur H (by positivity) (by positivity) hsum_row hsum_col
  have hsq : Real.sqrt ((4 / ν ^ 3) * (4 / ν ^ 3)) = 4 / ν ^ 3 :=
    Real.sqrt_mul_self (by positivity)
  exact hschur.trans_eq hsq

private lemma summable_and_tsum_combesThomas_le {d : ℕ} {ν α : ℝ}
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} (hν0 : 0 < ν) (hα0 : 0 ≤ α) (hα : α < 2 * ν)
    (hH : IsShortRange ν H) (x : ℤ × ℤ) :
    Summable (fun y : ℤ × ℤ ↦ ‖opBlock H x y‖ * (Real.exp (α * l1Dist x y) - 1)) ∧
      (∑' y : ℤ × ℤ, ‖opBlock H x y‖ * (Real.exp (α * l1Dist x y) - 1)) ≤
        ν⁻¹ * ∑' z : ℤ × ℤ, Real.exp (-2 * ((2 * ν - α) / 2) * (l1Norm z : ℝ)) := by
  set a : ℝ := (2 * ν - α) / 2
  have ha0 : 0 < a := by simp only [a]; linarith
  have hdom : Summable fun y : ℤ × ℤ ↦ ν⁻¹ * Real.exp (-2 * a * (l1Norm (x - y) : ℝ)) :=
    ((Equiv.subLeft x).summable_iff.2 (summable_exp_neg_two_mul_l1Norm ha0)).mul_left ν⁻¹
  have hpt (y : ℤ × ℤ) :
      0 ≤ ‖opBlock H x y‖ * (Real.exp (α * l1Dist x y) - 1) ∧
        ‖opBlock H x y‖ * (Real.exp (α * l1Dist x y) - 1) ≤
          ν⁻¹ * Real.exp (-2 * a * (l1Norm (x - y) : ℝ)) := by
    have hd0 : 0 ≤ l1Dist x y := l1Dist_nonneg x y
    have hexp1 : 1 ≤ Real.exp (α * l1Dist x y) := Real.one_le_exp (mul_nonneg hα0 hd0)
    refine ⟨mul_nonneg (norm_nonneg _) (sub_nonneg.2 hexp1), ?_⟩
    calc
      ‖opBlock H x y‖ * (Real.exp (α * l1Dist x y) - 1)
          ≤ (ν⁻¹ * Real.exp (-2 * ν * l1Dist x y)) * Real.exp (α * l1Dist x y) := by
            gcongr
            · exact isShortRange_iff.1 hH x y
            · linarith
      _ = ν⁻¹ * Real.exp (-2 * a * (l1Norm (x - y) : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add, l1Dist_def]
            congr 2; simp only [a]; ring
  have hs : Summable fun y : ℤ × ℤ ↦ ‖opBlock H x y‖ * (Real.exp (α * l1Dist x y) - 1) :=
    .of_nonneg_of_le (fun y ↦ (hpt y).1) (fun y ↦ (hpt y).2) hdom
  refine ⟨hs, ?_⟩
  calc
    (∑' y : ℤ × ℤ, ‖opBlock H x y‖ * (Real.exp (α * l1Dist x y) - 1))
        ≤ ∑' y : ℤ × ℤ, ν⁻¹ * Real.exp (-2 * a * (l1Norm (x - y) : ℝ)) :=
          hs.tsum_le_tsum (fun y ↦ (hpt y).2) hdom
    _ = ν⁻¹ * ∑' y : ℤ × ℤ, Real.exp (-2 * a * (l1Norm (x - y) : ℝ)) := tsum_mul_left
    _ = ν⁻¹ * ∑' z : ℤ × ℤ, Real.exp (-2 * a * (l1Norm z : ℝ)) := by
          congr 1
          exact (Equiv.subLeft x).tsum_eq fun z : ℤ × ℤ ↦ Real.exp (-2 * a * (l1Norm z : ℝ))

theorem summable_combesThomasSum_term {d : ℕ} {ν α : ℝ} {H : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hν0 : 0 < ν) (hα0 : 0 < α) (hα : α < 2 * ν) (hH : IsShortRange ν H) (x : ℤ × ℤ) :
    Summable fun y : ℤ × ℤ ↦ ‖opBlock H x y‖ * (Real.exp (α * l1Dist x y) - 1) :=
  (summable_and_tsum_combesThomas_le hν0 hα0.le hα hH x).1

private lemma bddAbove_combesThomasSum {d : ℕ} {ν α : ℝ} {H : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hν0 : 0 < ν) (hα0 : 0 ≤ α) (hα : α < 2 * ν) (hH : IsShortRange ν H) :
    BddAbove (Set.range fun x : ℤ × ℤ ↦
      ∑' y : ℤ × ℤ, ‖opBlock H x y‖ * (Real.exp (α * l1Dist x y) - 1)) := by
  refine ⟨ν⁻¹ * ∑' z : ℤ × ℤ, Real.exp (-2 * ((2 * ν - α) / 2) * (l1Norm z : ℝ)), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (summable_and_tsum_combesThomas_le hν0 hα0 hα hH x).2

theorem combesThomasSum_nonneg {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (H : LatticeL2 d →L[ℂ] LatticeL2 d) : 0 ≤ combesThomasSum α H := by
  rw [combesThomasSum_def]
  refine Real.iSup_nonneg fun x ↦ tsum_nonneg fun y ↦ ?_
  have hexp : 1 ≤ Real.exp (α * l1Dist x y) := Real.one_le_exp (mul_nonneg hα (l1Dist_nonneg x y))
  exact mul_nonneg (norm_nonneg _) (sub_nonneg.2 hexp)

theorem combesThomasSum_div_le_div {d : ℕ} {ν α : ℝ} {H : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hν0 : 0 < ν) (hα0 : 0 < α) (hαν : α ≤ ν) (hH : IsShortRange ν H) :
    combesThomasSum α H / α ≤ combesThomasSum ν H / ν := by
  rcases eq_or_lt_of_le hαν with rfl | hlt
  · exact le_rfl
  have hν_lt : ν < 2 * ν := by linarith
  have hα_lt : α < 2 * ν := hαν.trans_lt hν_lt
  have hbdd_ν := bddAbove_combesThomasSum hν0 hν0.le hν_lt hH
  have hpt (x y : ℤ × ℤ) :
      (‖opBlock H x y‖ * (Real.exp (α * l1Dist x y) - 1)) / α ≤
        (‖opBlock H x y‖ * (Real.exp (ν * l1Dist x y) - 1)) / ν := by
    have hd0 : 0 ≤ l1Dist x y := l1Dist_nonneg x y
    rcases eq_or_lt_of_le hd0 with hd_eq | hd_pos
    · simp [← hd_eq]
    have hsec :
        (Real.exp (α * l1Dist x y) - Real.exp 0) / (α * l1Dist x y - 0) ≤
          (Real.exp (ν * l1Dist x y) - Real.exp 0) / (ν * l1Dist x y - 0) :=
      convexOn_exp.secant_mono (Set.mem_univ 0) (Set.mem_univ _) (Set.mem_univ _)
        (mul_pos hα0 hd_pos).ne' (mul_pos hν0 hd_pos).ne' (mul_lt_mul_of_pos_right hlt hd_pos).le
    simp only [Real.exp_zero, sub_zero] at hsec
    have hslope : (Real.exp (α * l1Dist x y) - 1) / α ≤ (Real.exp (ν * l1Dist x y) - 1) / ν := by
      have hmul := mul_le_mul_of_nonneg_right hsec hd0
      have hL : (Real.exp (α * l1Dist x y) - 1) / (α * l1Dist x y) * l1Dist x y =
          (Real.exp (α * l1Dist x y) - 1) / α := by
        field_simp [hα0.ne', hd_pos.ne']
      have hR : (Real.exp (ν * l1Dist x y) - 1) / (ν * l1Dist x y) * l1Dist x y =
          (Real.exp (ν * l1Dist x y) - 1) / ν := by
        field_simp [hν0.ne', hd_pos.ne']
      linarith
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hslope (norm_nonneg _)
  rw [div_le_iff₀ hα0, combesThomasSum_def]
  refine ciSup_le fun x ↦ ?_
  rw [← div_le_iff₀ hα0]
  have hsα := summable_combesThomasSum_term hν0 hα0 hα_lt hH x
  have hsν := summable_combesThomasSum_term hν0 hν0 hν_lt hH x
  calc
    (∑' y : ℤ × ℤ, ‖opBlock H x y‖ * (Real.exp (α * l1Dist x y) - 1)) / α
        = ∑' y : ℤ × ℤ, (‖opBlock H x y‖ * (Real.exp (α * l1Dist x y) - 1)) / α :=
          (tsum_div_const).symm
    _ ≤ ∑' y : ℤ × ℤ, (‖opBlock H x y‖ * (Real.exp (ν * l1Dist x y) - 1)) / ν :=
          (hsα.div_const α).tsum_le_tsum (fun y ↦ hpt x y) (hsν.div_const ν)
    _ = (∑' y : ℤ × ℤ, ‖opBlock H x y‖ * (Real.exp (ν * l1Dist x y) - 1)) / ν := tsum_div_const
    _ ≤ combesThomasSum ν H / ν := by
          gcongr; rw [combesThomasSum_def]; exact le_ciSup hbdd_ν x

theorem combesThomasSum_div_le_sixteen_div_pow_four {d : ℕ} {ν : ℝ}
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hH : IsShortRange ν H) :
    combesThomasSum ν H / ν ≤ 16 / ν ^ 4 := by
  have hν_lt : ν < 2 * ν := by linarith
  have hsum_le : combesThomasSum ν H ≤ 16 / ν ^ 3 := by
    rw [combesThomasSum_def]
    refine ciSup_le fun x ↦ ?_
    have h1 := (summable_and_tsum_combesThomas_le hν0 hν0.le hν_lt hH x).2
    have heq : (2 * ν - ν) / 2 = ν / 2 := by ring
    rw [heq] at h1
    have h2 := tsum_exp_neg_two_mul_l1Norm_le (by positivity : 0 < ν / 2) (by linarith)
    calc
      (∑' y : ℤ × ℤ, ‖opBlock H x y‖ * (Real.exp (ν * l1Dist x y) - 1))
          ≤ ν⁻¹ * ∑' z : ℤ × ℤ, Real.exp (-2 * (ν / 2) * (l1Norm z : ℝ)) := h1
      _ ≤ ν⁻¹ * (4 / (ν / 2) ^ 2) := by gcongr
      _ = 16 / ν ^ 3 := by ring
  calc
    combesThomasSum ν H / ν ≤ (16 / ν ^ 3) / ν := by gcongr
    _ = 16 / ν ^ 4 := by ring

/-! ### 3. Two-Site Lattice Convolution Estimate (`\label{eq-1r}`) -/

theorem tsum_exp_neg_two_mul_conv_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (t : ℤ) :
    (∑' s : ℤ, Real.exp (-2 * β * |(t : ℝ) - (s : ℝ)| - 2 * β * |(s : ℝ)|)) ≤
      (4 / β) * Real.exp (-β * |(t : ℝ)|) := by
  have hdom : Summable fun s : ℤ ↦
      Real.exp (-β * |(t : ℝ)|) * Real.exp (-2 * (β / 2) * |(s : ℝ)|) :=
    (summable_exp_neg_two_mul_int (by positivity : 0 < β / 2)).mul_left _
  have hpt (s : ℤ) :
      Real.exp (-2 * β * |(t : ℝ) - (s : ℝ)| - 2 * β * |(s : ℝ)|) ≤
        Real.exp (-β * |(t : ℝ)|) * Real.exp (-2 * (β / 2) * |(s : ℝ)|) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have htri : |(t : ℝ)| ≤ |(t : ℝ) - (s : ℝ)| + |(s : ℝ)| := by
      simpa [sub_add_cancel] using abs_add_le ((t : ℝ) - (s : ℝ)) (s : ℝ)
    nlinarith [abs_nonneg ((t : ℝ) - (s : ℝ))]
  have hs : Summable fun s : ℤ ↦ Real.exp (-2 * β * |(t : ℝ) - (s : ℝ)| - 2 * β * |(s : ℝ)|) :=
    .of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hpt hdom
  calc
    (∑' s : ℤ, Real.exp (-2 * β * |(t : ℝ) - (s : ℝ)| - 2 * β * |(s : ℝ)|))
        ≤ ∑' s : ℤ, Real.exp (-β * |(t : ℝ)|) * Real.exp (-2 * (β / 2) * |(s : ℝ)|) :=
          hs.tsum_le_tsum hpt hdom
    _ = Real.exp (-β * |(t : ℝ)|) * ∑' s : ℤ, Real.exp (-2 * (β / 2) * |(s : ℝ)|) :=
          tsum_mul_left
    _ ≤ Real.exp (-β * |(t : ℝ)|) * (2 / (β / 2)) := by
          gcongr
          exact tsum_exp_neg_two_mul_int_le (by positivity) (by linarith)
    _ = (4 / β) * Real.exp (-β * |(t : ℝ)|) := by ring

private def pairChainEquiv : (ℤ × ℤ) × (ℤ × ℤ) ≃ ℤ × ℤ × (ℤ × ℤ) where
  toFun p := (p.1.1, p.2.1, (p.1.2, p.2.2))
  invFun q := ((q.1, q.2.2.1), (q.2.1, q.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private lemma summable_exp_conv_1d {β : ℝ} (hβ : 0 < β) (t : ℤ) :
    Summable fun s : ℤ ↦ Real.exp (-2 * β * |(t : ℝ) - (s : ℝ)| - 2 * β * |(s : ℝ)|) := by
  have hdom : Summable fun s : ℤ ↦ Real.exp (-2 * β * |(s : ℝ)|) :=
    summable_exp_neg_two_mul_int hβ
  refine .of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun s ↦ ?_) hdom
  exact Real.exp_le_exp.2 (by nlinarith [abs_nonneg ((t : ℝ) - (s : ℝ))])

private lemma summable_exp_chain_2d {β : ℝ} (hβ : 0 < β) (t : ℤ) :
    Summable fun q : ℤ × ℤ ↦
      Real.exp (-2 * β * |(t : ℝ) - (q.1 : ℝ)| - 2 * β * |(q.1 : ℝ) - (q.2 : ℝ)| -
        2 * β * |(q.2 : ℝ)|) := by
  have h1 : Summable fun y₂ : ℤ ↦ Real.exp (-2 * β * |(t : ℝ) - (y₂ : ℝ)|) := by
    have he := (Equiv.subLeft t).summable_iff.2 (summable_exp_neg_two_mul_int hβ)
    refine he.congr fun y₂ ↦ ?_
    simp [Int.cast_sub]
  have h2 : Summable fun z₂ : ℤ ↦ Real.exp (-2 * β * |(z₂ : ℝ)|) :=
    summable_exp_neg_two_mul_int hβ
  have hprod := summable_mul_of_summable_norm h1.norm h2.norm
  refine .of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun q ↦ ?_) hprod
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [abs_nonneg ((q.1 : ℝ) - (q.2 : ℝ))])

theorem summable_pair_exp_chain {β : ℝ} (hβ : 0 < β) (x w : ℤ × ℤ) :
    Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
      Real.exp (-2 * β * l1Dist x p.1 - 2 * β * |(p.1.2 : ℝ) - p.2.2| -
        2 * β * |(p.1.1 : ℝ)| - 2 * β * |(p.2.1 : ℝ)| -
        2 * β * |(p.2.1 : ℝ) - w.1| - 2 * β * |(p.2.2 : ℝ)| -
        2 * β * |(w.2 : ℝ)|) := by
  have hf1 : Summable fun y₁ : ℤ ↦
      Real.exp (-2 * β * |(x.1 : ℝ) - y₁| - 2 * β * |(y₁ : ℝ)|) :=
    summable_exp_conv_1d hβ x.1
  have hf2 : Summable fun z₁ : ℤ ↦
      Real.exp (-2 * β * |(w.1 : ℝ) - z₁| - 2 * β * |(z₁ : ℝ)|) :=
    summable_exp_conv_1d hβ w.1
  have hf3 : Summable fun q : ℤ × ℤ ↦
      Real.exp (-2 * β * |(x.2 : ℝ) - q.1| - 2 * β * |(q.1 : ℝ) - q.2| -
        2 * β * |(q.2 : ℝ)|) :=
    summable_exp_chain_2d hβ x.2
  have h23 := summable_mul_of_summable_norm hf2.norm hf3.norm
  have h123 := (summable_mul_of_summable_norm hf1.norm h23.norm).mul_left
    (Real.exp (-2 * β * |(w.2 : ℝ)|))
  have hcomp := pairChainEquiv.summable_iff.2 h123
  refine hcomp.congr fun p ↦ ?_
  simp only [Function.comp_apply, pairChainEquiv, Equiv.coe_fn_mk, l1Dist_eq_abs_add_abs]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [abs_sub_comm (w.1 : ℝ) (p.2.1 : ℝ)]
  ring

theorem tsum_pair_exp_chain_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (x w : ℤ × ℤ) :
    (∑' p : (ℤ × ℤ) × (ℤ × ℤ),
      Real.exp (-2 * β * l1Dist x p.1 - 2 * β * |(p.1.2 : ℝ) - p.2.2| -
        2 * β * |(p.1.1 : ℝ)| - 2 * β * |(p.2.1 : ℝ)| -
        2 * β * |(p.2.1 : ℝ) - w.1| - 2 * β * |(p.2.2 : ℝ)| -
        2 * β * |(w.2 : ℝ)|)) ≤
      (4 / β) ^ 4 * Real.exp (-β * (l1Norm x : ℝ) - β * (l1Norm w : ℝ)) := by
  let f1 : ℤ → ℝ := fun y₁ ↦ Real.exp (-2 * β * |(x.1 : ℝ) - y₁| - 2 * β * |(y₁ : ℝ)|)
  let f2 : ℤ → ℝ := fun z₁ ↦ Real.exp (-2 * β * |(w.1 : ℝ) - z₁| - 2 * β * |(z₁ : ℝ)|)
  let f3 : ℤ × ℤ → ℝ := fun q ↦
    Real.exp (-2 * β * |(x.2 : ℝ) - q.1| - 2 * β * |(q.1 : ℝ) - q.2| - 2 * β * |(q.2 : ℝ)|)
  have hf1 : Summable f1 := summable_exp_conv_1d hβ0 x.1
  have hf2 : Summable f2 := summable_exp_conv_1d hβ0 w.1
  have hf3 : Summable f3 := summable_exp_chain_2d hβ0 x.2
  have h23 : Summable fun q : ℤ × ℤ × ℤ ↦ f2 q.1 * f3 q.2 :=
    summable_mul_of_summable_norm hf2.norm hf3.norm
  have hrewrite :
      (∑' p : (ℤ × ℤ) × (ℤ × ℤ),
        Real.exp (-2 * β * l1Dist x p.1 - 2 * β * |(p.1.2 : ℝ) - p.2.2| -
          2 * β * |(p.1.1 : ℝ)| - 2 * β * |(p.2.1 : ℝ)| -
          2 * β * |(p.2.1 : ℝ) - w.1| - 2 * β * |(p.2.2 : ℝ)| -
          2 * β * |(w.2 : ℝ)|)) =
        Real.exp (-2 * β * |(w.2 : ℝ)|) *
          ((∑' y₁, f1 y₁) * ((∑' z₁, f2 z₁) * ∑' q, f3 q)) := by
    let g : ℤ × ℤ × (ℤ × ℤ) → ℝ := fun q ↦
      Real.exp (-2 * β * |(w.2 : ℝ)|) * (f1 q.1 * (f2 q.2.1 * f3 q.2.2))
    have hpt (p : (ℤ × ℤ) × (ℤ × ℤ)) :
        Real.exp (-2 * β * l1Dist x p.1 - 2 * β * |(p.1.2 : ℝ) - p.2.2| -
          2 * β * |(p.1.1 : ℝ)| - 2 * β * |(p.2.1 : ℝ)| -
          2 * β * |(p.2.1 : ℝ) - w.1| - 2 * β * |(p.2.2 : ℝ)| -
          2 * β * |(w.2 : ℝ)|) =
          g (pairChainEquiv p) := by
      simp only [g, pairChainEquiv, Equiv.coe_fn_mk, l1Dist_eq_abs_add_abs, f1, f2, f3]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [abs_sub_comm (w.1 : ℝ) (p.2.1 : ℝ)]
      ring
    rw [tsum_congr hpt, pairChainEquiv.tsum_eq g]
    dsimp only [g]
    rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hf1.norm h23.norm,
      ← tsum_mul_tsum_of_summable_norm hf2.norm hf3.norm]
  have hbound3 : (∑' q : ℤ × ℤ, f3 q) ≤ (4 / β) ^ 2 * Real.exp (-β * |(x.2 : ℝ)|) := by
    have hiter := ((summable_prod_of_nonneg (fun q ↦ (Real.exp_pos _).le)).1 hf3)
    rw [hf3.tsum_prod' hiter.1]
    have hinner (y₂ : ℤ) :
        (∑' z₂ : ℤ, f3 (y₂, z₂)) ≤
          (4 / β) * Real.exp (-2 * β * |(x.2 : ℝ) - y₂| - β * |(y₂ : ℝ)|) := by
      have heq : (fun z₂ : ℤ ↦ f3 (y₂, z₂)) =
          fun z₂ : ℤ ↦ Real.exp (-2 * β * |(x.2 : ℝ) - y₂|) *
            Real.exp (-2 * β * |(y₂ : ℝ) - (z₂ : ℝ)| - 2 * β * |(z₂ : ℝ)|) := by
        ext z₂
        simp only [f3, ← Real.exp_add]
        congr 1; ring
      rw [heq, tsum_mul_left]
      have hconv := tsum_exp_neg_two_mul_conv_le hβ0 hβ1 y₂
      calc
        Real.exp (-2 * β * |(x.2 : ℝ) - y₂|) *
            ∑' z₂ : ℤ, Real.exp (-2 * β * |(y₂ : ℝ) - z₂| - 2 * β * |(z₂ : ℝ)|)
            ≤ Real.exp (-2 * β * |(x.2 : ℝ) - y₂|) * ((4 / β) * Real.exp (-β * |(y₂ : ℝ)|)) := by
              gcongr
        _ = (4 / β) * Real.exp (-2 * β * |(x.2 : ℝ) - y₂| - β * |(y₂ : ℝ)|) := by
              rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
              congr 2; ring
    have hdom_y2 : Summable fun y₂ : ℤ ↦
        (4 / β) * Real.exp (-β * |(x.2 : ℝ)|) * Real.exp (-2 * (β / 2) * |(x.2 : ℝ) - y₂|) := by
      have he := (Equiv.subLeft x.2).summable_iff.2
        (summable_exp_neg_two_mul_int (by positivity : 0 < β / 2))
      exact (he.congr fun y₂ ↦ by simp [Int.cast_sub]).mul_left _
    have houter (y₂ : ℤ) :
        (4 / β) * Real.exp (-2 * β * |(x.2 : ℝ) - y₂| - β * |(y₂ : ℝ)|) ≤
          (4 / β) * Real.exp (-β * |(x.2 : ℝ)|) *
            Real.exp (-2 * (β / 2) * |(x.2 : ℝ) - y₂|) := by
      rw [mul_assoc (4 / β), ← Real.exp_add]
      gcongr
      have htri : |(x.2 : ℝ)| ≤ |(x.2 : ℝ) - y₂| + |(y₂ : ℝ)| := by
        simpa [sub_add_cancel] using abs_add_le ((x.2 : ℝ) - y₂) (y₂ : ℝ)
      nlinarith
    calc
      (∑' y₂ : ℤ, ∑' z₂ : ℤ, f3 (y₂, z₂))
          ≤ ∑' y₂ : ℤ, (4 / β) * Real.exp (-2 * β * |(x.2 : ℝ) - y₂| - β * |(y₂ : ℝ)|) :=
            hiter.2.tsum_le_tsum hinner (by
              refine .of_nonneg_of_le (fun _ ↦ by positivity) houter hdom_y2)
      _ ≤ ∑' y₂ : ℤ, (4 / β) * Real.exp (-β * |(x.2 : ℝ)|) *
            Real.exp (-2 * (β / 2) * |(x.2 : ℝ) - y₂|) := by
            have hs_mid :
                Summable fun y₂ : ℤ ↦
                  (4 / β) * Real.exp (-2 * β * |(x.2 : ℝ) - y₂| - β * |(y₂ : ℝ)|) :=
              .of_nonneg_of_le (fun _ ↦ by positivity) houter hdom_y2
            exact hs_mid.tsum_le_tsum houter hdom_y2
      _ = (4 / β) * Real.exp (-β * |(x.2 : ℝ)|) *
            ∑' y₂ : ℤ, Real.exp (-2 * (β / 2) * |(x.2 : ℝ) - y₂|) := tsum_mul_left
      _ = (4 / β) * Real.exp (-β * |(x.2 : ℝ)|) *
            ∑' s : ℤ, Real.exp (-2 * (β / 2) * |(s : ℝ)|) := by
            congr 1
            have heq : ∀ y₂ : ℤ,
                Real.exp (-2 * (β / 2) * |(x.2 : ℝ) - y₂|) =
                  Real.exp (-2 * (β / 2) * |((Equiv.subLeft x.2 y₂ : ℤ) : ℝ)|) := by
              intro y₂; simp [Int.cast_sub]
            rw [tsum_congr heq, (Equiv.subLeft x.2).tsum_eq fun s : ℤ ↦
              Real.exp (-2 * (β / 2) * |(s : ℝ)|)]
      _ ≤ (4 / β) * Real.exp (-β * |(x.2 : ℝ)|) * (2 / (β / 2)) := by
            gcongr
            exact tsum_exp_neg_two_mul_int_le (by positivity) (by linarith)
      _ = (4 / β) ^ 2 * Real.exp (-β * |(x.2 : ℝ)|) := by ring
  have h1 : (∑' y₁, f1 y₁) ≤ (4 / β) * Real.exp (-β * |(x.1 : ℝ)|) :=
    tsum_exp_neg_two_mul_conv_le hβ0 hβ1 x.1
  have h2 : (∑' z₁, f2 z₁) ≤ (4 / β) * Real.exp (-β * |(w.1 : ℝ)|) :=
    tsum_exp_neg_two_mul_conv_le hβ0 hβ1 w.1
  have hw2 : Real.exp (-2 * β * |(w.2 : ℝ)|) ≤ Real.exp (-β * |(w.2 : ℝ)|) :=
    Real.exp_le_exp.2 (by nlinarith [abs_nonneg (w.2 : ℝ)])
  rw [hrewrite]
  calc
    Real.exp (-2 * β * |(w.2 : ℝ)|) *
        ((∑' y₁, f1 y₁) * ((∑' z₁, f2 z₁) * ∑' q, f3 q))
        ≤ Real.exp (-β * |(w.2 : ℝ)|) *
            (((4 / β) * Real.exp (-β * |(x.1 : ℝ)|)) *
              (((4 / β) * Real.exp (-β * |(w.1 : ℝ)|)) *
                ((4 / β) ^ 2 * Real.exp (-β * |(x.2 : ℝ)|)))) := by
          gcongr
    _ = (4 / β) ^ 4 * Real.exp (-β * (l1Norm x : ℝ) - β * (l1Norm w : ℝ)) := by
          rw [l1Norm_cast_real, l1Norm_cast_real]
          have hexp :
              Real.exp (-β * |(w.2 : ℝ)|) *
                (Real.exp (-β * |(x.1 : ℝ)|) *
                  (Real.exp (-β * |(w.1 : ℝ)|) * Real.exp (-β * |(x.2 : ℝ)|))) =
                Real.exp (-β * (|(x.1 : ℝ)| + |(x.2 : ℝ)|) -
                  β * (|(w.1 : ℝ)| + |(w.2 : ℝ)|)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          calc
            Real.exp (-β * |(w.2 : ℝ)|) *
                (((4 / β) * Real.exp (-β * |(x.1 : ℝ)|)) *
                  (((4 / β) * Real.exp (-β * |(w.1 : ℝ)|)) *
                    ((4 / β) ^ 2 * Real.exp (-β * |(x.2 : ℝ)|))))
                = (4 / β) ^ 4 * (Real.exp (-β * |(w.2 : ℝ)|) *
                    (Real.exp (-β * |(x.1 : ℝ)|) *
                      (Real.exp (-β * |(w.1 : ℝ)|) * Real.exp (-β * |(x.2 : ℝ)|)))) := by ring
            _ = (4 / β) ^ 4 * Real.exp (-β * (|(x.1 : ℝ)| + |(x.2 : ℝ)|) -
                  β * (|(w.1 : ℝ)| + |(w.2 : ℝ)|)) := by rw [hexp]

/-! ### 4. Hilbert–Schmidt and Trace-Class Kernel Helpers -/

theorem isHilbertSchmidt_of_summable_opBlock_sq {d : ℕ}
    (A : LatticeL2 d →L[ℂ] LatticeL2 d)
    (hA : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ ‖opBlock A p.1 p.2‖ ^ 2) :
    A.IsHilbertSchmidt := by
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ (latticeBasis d),
    A.hilbertSchmidtEnergy_ne_top_iff_summable (latticeBasis d)]
  have hcol_sum : Summable fun y : ℤ × ℤ ↦ ∑' x : ℤ × ℤ, ‖opBlock A x y‖ ^ 2 :=
    ((summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).1 hA.prod_symm).2
  have hpt_le (y : ℤ × ℤ) (j : Fin d) :
      ‖A (latticeBasis d (y, j))‖ ^ 2 ≤ ∑' x : ℤ × ℤ, ‖opBlock A x y‖ ^ 2 := by
    have hnorm := lp.hasSum_norm (p := 2) (by norm_num) (A (latticeBasis d (y, j)))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
    rw [← hnorm.tsum_eq]
    have hle_x (x : ℤ × ℤ) :
        ‖(A (latticeBasis d (y, j))) x‖ ^ 2 ≤ ‖opBlock A x y‖ ^ 2 := by
      rw [latticeBasis_apply, ← opBlock_apply]
      have hbasis : ‖EuclideanSpace.basisFun (Fin d) ℂ j‖ = 1 :=
        (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.1 j
      have h1 : ‖opBlock A x y (EuclideanSpace.basisFun (Fin d) ℂ j)‖ ≤ ‖opBlock A x y‖ := by
        simpa [hbasis] using (opBlock A x y).le_opNorm (EuclideanSpace.basisFun (Fin d) ℂ j)
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hs_y : Summable fun x : ℤ × ℤ ↦ ‖opBlock A x y‖ ^ 2 :=
      ((summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).1 hA.prod_symm).1 y
    have hs_A : Summable fun x : ℤ × ℤ ↦ ‖(A (latticeBasis d (y, j))) x‖ ^ 2 :=
      .of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_x hs_y
    exact hs_A.tsum_le_tsum hle_x hs_y
  have hs_dom : Summable fun p : (ℤ × ℤ) × Fin d ↦ ∑' x : ℤ × ℤ, ‖opBlock A x p.1‖ ^ 2 := by
    refine (summable_prod_of_nonneg (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)).2
      ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using hcol_sum.mul_left (d : ℝ)
  exact .of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun ⟨y, j⟩ ↦ hpt_le y j) hs_dom

theorem mem_traceClass_of_opBlock_le_exp {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d)
    {K β : ℝ} (hβ : 0 < β)
    (hA : ∀ x w : ℤ × ℤ,
      ‖opBlock A x w‖ ≤ K * Real.exp (-β * (l1Norm x : ℝ) - β * (l1Norm w : ℝ))) :
    A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
  set K' : ℝ := max K 0
  have hK'0 : 0 ≤ K' := le_max_right K 0
  have hA' (x w : ℤ × ℤ) :
      ‖opBlock A x w‖ ≤ K' * Real.exp (-β * (l1Norm x : ℝ) - β * (l1Norm w : ℝ)) :=
    (hA x w).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.exp_pos _).le)
  have hhalf_pos : 0 < β / 2 := by positivity
  let fD : ℤ × ℤ → ℂ := fun x ↦ (Real.exp (-(β / 2) * (l1Norm x : ℝ)) : ℂ)
  have hfD_le (x : ℤ × ℤ) : ‖fD x‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  let D : LatticeL2 d →L[ℂ] LatticeL2 d := mulOp d fD zero_le_one hfD_le
  have hD_hs : D.IsHilbertSchmidt := by
    refine isHilbertSchmidt_of_summable_opBlock_sq D ?_
    have hdiag : Summable fun x : ℤ × ℤ ↦ Real.exp (-β * (l1Norm x : ℝ)) :=
      (summable_exp_neg_two_mul_l1Norm hhalf_pos).congr fun x ↦ by congr 1; ring
    have hdiag_pair : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
        if p.1 = p.2 then Real.exp (-β * (l1Norm p.1 : ℝ)) else 0 := by
      have hemb : (fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
          if p.1 = p.2 then Real.exp (-β * (l1Norm p.1 : ℝ)) else 0) =
          Function.extend (fun x : ℤ × ℤ ↦ (x, x))
            (fun x : ℤ × ℤ ↦ Real.exp (-β * (l1Norm x : ℝ))) 0 := by
        ext ⟨x, y⟩
        by_cases hxy : x = y
        · subst hxy
          have hinj : Function.Injective (fun z : ℤ × ℤ ↦ (z, z)) :=
            fun a b hab ↦ (Prod.ext_iff.1 hab).1
          have he := hinj.extend_apply (fun x : ℤ × ℤ ↦ Real.exp (-β * (l1Norm x : ℝ))) 0 x
          rw [ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), he]
        · have hnot : (x, y) ∉ Set.range (fun z : ℤ × ℤ ↦ (z, z)) := by
            rintro ⟨z, hz⟩
            exact hxy ((Prod.ext_iff.1 hz).1.symm.trans (Prod.ext_iff.1 hz).2)
          rw [ite_eq_right_iff.2 (fun h ↦ (hxy h).elim),
            Function.extend_apply' _ _ _ hnot, Pi.zero_apply]
      rw [hemb]
      exact (summable_extend_zero (fun a b hab ↦ (Prod.ext_iff.1 hab).1)).2 hdiag
    refine .of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun ⟨x, y⟩ ↦ ?_) hdiag_pair
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), opBlock_mulOp_self]
      have hnorm_id : ‖ContinuousLinearMap.id ℂ (FiberSpace d)‖ ≤ 1 := norm_id_le
      have h1 : ‖fD x • ContinuousLinearMap.id ℂ (FiberSpace d)‖ ≤
          Real.exp (-(β / 2) * (l1Norm x : ℝ)) := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_right (Real.exp_pos _).le hnorm_id
      have h2 : (Real.exp (-(β / 2) * (l1Norm x : ℝ))) ^ 2 = Real.exp (-β * (l1Norm x : ℝ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq h2
    · rw [ite_eq_right_iff.2 (fun h ↦ (hxy h).elim),
        opBlock_mulOp_of_ne fD zero_le_one hfD_le hxy, norm_zero, sq, mul_zero]
  let KM : ℤ × ℤ → ℤ × ℤ → FiberSpace d →L[ℂ] FiberSpace d := fun x w ↦
    (Real.exp ((β / 2) * (l1Norm x : ℝ)) : ℂ) • opBlock A x w
  have hKM_le (x w : ℤ × ℤ) :
      ‖KM x w‖ ≤ K' * Real.exp (-(β / 2) * (l1Norm x : ℝ) - β * (l1Norm w : ℝ)) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      Real.exp ((β / 2) * (l1Norm x : ℝ)) * ‖opBlock A x w‖
          ≤ Real.exp ((β / 2) * (l1Norm x : ℝ)) *
              (K' * Real.exp (-β * (l1Norm x : ℝ) - β * (l1Norm w : ℝ))) := by
            gcongr; exact hA' x w
      _ = K' * Real.exp (-(β / 2) * (l1Norm x : ℝ) - β * (l1Norm w : ℝ)) := by
            rw [mul_left_comm, ← Real.exp_add]
            congr 2; ring
  have hs_beta : Summable fun w : ℤ × ℤ ↦ Real.exp (-β * (l1Norm w : ℝ)) :=
    (summable_exp_neg_two_mul_l1Norm hhalf_pos).congr fun w ↦ by congr 1; ring
  have hs_half : Summable fun x : ℤ × ℤ ↦ Real.exp (-(β / 2) * (l1Norm x : ℝ)) :=
    (summable_exp_neg_two_mul_l1Norm (by positivity : 0 < β / 4)).congr fun x ↦ by congr 1; ring
  set M₁ : ℝ := K' * ∑' w : ℤ × ℤ, Real.exp (-β * (l1Norm w : ℝ))
  set M₂ : ℝ := K' * ∑' x : ℤ × ℤ, Real.exp (-(β / 2) * (l1Norm x : ℝ))
  have hM₁ : 0 ≤ M₁ := mul_nonneg hK'0 (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hM₂ : 0 ≤ M₂ := mul_nonneg hK'0 (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hKM_row (x : ℤ × ℤ) : Summable (fun w ↦ ‖KM x w‖) ∧ ∑' w, ‖KM x w‖ ≤ M₁ := by
    have hpt (w : ℤ × ℤ) : ‖KM x w‖ ≤ K' * Real.exp (-β * (l1Norm w : ℝ)) := by
      refine (hKM_le x w).trans ?_
      gcongr
      nlinarith [show (0 : ℝ) ≤ (l1Norm x : ℝ) from Nat.cast_nonneg _]
    have hdom := hs_beta.mul_left K'
    have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom
    exact ⟨hs, (hs.tsum_le_tsum hpt hdom).trans_eq tsum_mul_left⟩
  have hKM_col (w : ℤ × ℤ) : Summable (fun x ↦ ‖KM x w‖) ∧ ∑' x, ‖KM x w‖ ≤ M₂ := by
    have hpt (x : ℤ × ℤ) : ‖KM x w‖ ≤ K' * Real.exp (-(β / 2) * (l1Norm x : ℝ)) := by
      refine (hKM_le x w).trans ?_
      gcongr
      nlinarith [show (0 : ℝ) ≤ (l1Norm w : ℝ) from Nat.cast_nonneg _]
    have hdom := hs_half.mul_left K'
    have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom
    exact ⟨hs, (hs.tsum_le_tsum hpt hdom).trans_eq tsum_mul_left⟩
  let M : LatticeL2 d →L[ℂ] LatticeL2 d := mkOfBlockKernel KM hM₁ hM₂ hKM_row hKM_col
  have hM_hs : M.IsHilbertSchmidt := by
    refine isHilbertSchmidt_of_summable_opBlock_sq M ?_
    have hs_2beta : Summable fun w : ℤ × ℤ ↦ Real.exp (-2 * β * (l1Norm w : ℝ)) :=
      summable_exp_neg_two_mul_l1Norm hβ
    have hdom : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
        K' ^ 2 * (Real.exp (-β * (l1Norm p.1 : ℝ)) * Real.exp (-2 * β * (l1Norm p.2 : ℝ))) :=
      (summable_mul_of_summable_norm hs_beta.norm hs_2beta.norm).mul_left (K' ^ 2)
    refine .of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun ⟨x, w⟩ ↦ ?_) hdom
    rw [opBlock_mkOfBlockKernel]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hKM_le x w) 2
    refine h1.trans_eq ?_
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have hfac : A = D ∘L M := by
    rw [← ContinuousLinearMap.mul_def]
    refine ext_opBlock fun x w ↦ ?_
    rw [opBlock_mulOp_mul, opBlock_mkOfBlockKernel]
    simp only [KM, fD, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    have hexp0 : -(β / 2) * (l1Norm x : ℝ) + (β / 2) * (l1Norm x : ℝ) = 0 := by ring
    rw [hexp0, Real.exp_zero, Complex.ofReal_one, one_smul]
  rw [hfac]
  exact hD_hs.comp_mem_traceClass hM_hs

theorem norm_operatorTrace_le_mul_tsum_opBlock_diag {d : ℕ}
    (A : LatticeL2 d →L[ℂ] LatticeL2 d)
    (hAT : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (LatticeL2 d) (LatticeL2 d)).finiteSubmodule)
    (hsum : Summable fun x : ℤ × ℤ ↦ ‖opBlock A x x‖) :
    ‖A.operatorTrace‖ ≤ (d : ℝ) * ∑' x : ℤ × ℤ, ‖opBlock A x x‖ := by
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    hAT (latticeBasis d)]
  have hs_diag :=
    ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hAT (latticeBasis d)
  have hpt : ∀ p : (ℤ × ℤ) × Fin d, ‖⟪latticeBasis d p, A (latticeBasis d p)⟫_ℂ‖ ≤
      ‖opBlock A p.1 p.1‖ := by
    rintro ⟨x, j⟩
    rw [latticeBasis_apply]
    dsimp only
    rw [lp.inner_eq_tsum, tsum_eq_single x]
    · simp only [lp.single_apply_self, ← opBlock_apply]
      have hbasis : ‖EuclideanSpace.basisFun (Fin d) ℂ j‖ = 1 :=
        (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.1 j
      have h2 : ‖opBlock A x x (EuclideanSpace.basisFun (Fin d) ℂ j)‖ ≤ ‖opBlock A x x‖ := by
        simpa [hbasis] using (opBlock A x x).le_opNorm (EuclideanSpace.basisFun (Fin d) ℂ j)
      calc
        ‖⟪EuclideanSpace.basisFun (Fin d) ℂ j,
            opBlock A x x (EuclideanSpace.basisFun (Fin d) ℂ j)⟫_ℂ‖
            ≤ ‖EuclideanSpace.basisFun (Fin d) ℂ j‖ *
                ‖opBlock A x x (EuclideanSpace.basisFun (Fin d) ℂ j)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * ‖opBlock A x x‖ := by rw [hbasis]; gcongr
        _ = ‖opBlock A x x‖ := one_mul _
    · intro y hy
      have h0 : (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 x
          (EuclideanSpace.basisFun (Fin d) ℂ j)) y = 0 :=
        lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 x _ hy
      rw [h0, inner_zero_left]
  have hs_dom : Summable fun p : (ℤ × ℤ) × Fin d ↦ ‖opBlock A p.1 p.1‖ := by
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using hsum.mul_left (d : ℝ)
  have hle_sum :
      (∑' p : (ℤ × ℤ) × Fin d, ‖⟪latticeBasis d p, A (latticeBasis d p)⟫_ℂ‖) ≤
        (d : ℝ) * ∑' x : ℤ × ℤ, ‖opBlock A x x‖ := by
    have hiter := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).1 hs_dom
    calc
      (∑' p : (ℤ × ℤ) × Fin d, ‖⟪latticeBasis d p, A (latticeBasis d p)⟫_ℂ‖)
          ≤ ∑' p : (ℤ × ℤ) × Fin d, ‖opBlock A p.1 p.1‖ :=
            hs_diag.tsum_le_tsum hpt hs_dom
      _ = ∑' x : ℤ × ℤ, ∑' _j : Fin d, ‖opBlock A x x‖ := hs_dom.tsum_prod' hiter.1
      _ = ∑' x : ℤ × ℤ, (d : ℝ) * ‖opBlock A x x‖ := by
            congr 1; ext x
            simp [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
      _ = (d : ℝ) * ∑' x : ℤ × ℤ, ‖opBlock A x x‖ := tsum_mul_left
  exact (norm_tsum_le_tsum_norm hs_diag).trans hle_sum

/-! ### 5. Combes–Thomas Resolvent Decay Theorem (`\label{prop: CTthm}`) -/

theorem notMem_spectrum_and_norm_inv_le_of_infDist_pos {d : ℕ}
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} (hHsa : IsSelfAdjoint H) {z : ℂ}
    (hΔ : 0 < Metric.infDist z (spectrum ℂ H)) :
    z ∉ spectrum ℂ H ∧ IsUnit (H - z • 1) ∧
      ‖Ring.inverse (H - z • 1)‖ ≤ (Metric.infDist z (spectrum ℂ H))⁻¹ := by
  have hz : z ∉ spectrum ℂ H := by
    intro hmem
    rw [Metric.infDist_zero_of_mem hmem] at hΔ
    exact lt_irrefl 0 hΔ
  have hunit : IsUnit (H - z • 1) := by
    have h1 : IsUnit (algebraMap ℂ (LatticeL2 d →L[ℂ] LatticeL2 d) z - H) :=
      (spectrum.notMem_iff).1 hz
    rw [Algebra.algebraMap_eq_smul_one] at h1
    have h2 : H - z • 1 = -(z • 1 - H) := (neg_sub (z • 1) H).symm
    rw [h2]
    exact h1.neg
  refine ⟨hz, hunit, ?_⟩
  rcases subsingleton_or_nontrivial (LatticeL2 d) with hsub | hnontriv
  · have : Subsingleton (LatticeL2 d →L[ℂ] LatticeL2 d) := inferInstance
    rw [Subsingleton.elim (Ring.inverse (H - z • 1)) 0, norm_zero]
    exact inv_nonneg.2 hΔ.le
  · have hnorm : IsStarNormal H := hHsa.isStarNormal
    let f : ℂ → ℂ := fun w ↦ (w - z)⁻¹
    have hcont : ContinuousOn f (spectrum ℂ H) :=
      continuousOn_id.sub continuousOn_const |>.inv₀ fun w hw h0 ↦
        hz (by rwa [← sub_eq_zero.1 (show w - z = 0 from h0)])
    have hcont_lin : ContinuousOn (fun w : ℂ ↦ w - z) (spectrum ℂ H) :=
      continuousOn_id.sub continuousOn_const
    have hmul1 : cfc (fun w : ℂ ↦ w - z) H * cfc f H = 1 := by
      rw [← cfc_mul _ _ H hcont_lin hcont, ← cfc_const_one ℂ H]
      refine cfc_congr fun w hw ↦ ?_
      have hwz : w - z ≠ 0 := fun h ↦ hz (by rw [← sub_eq_zero.1 h]; exact hw)
      exact mul_inv_cancel₀ hwz
    have hmul2 : cfc f H * cfc (fun w : ℂ ↦ w - z) H = 1 := by
      rw [← cfc_mul _ _ H hcont hcont_lin, ← cfc_const_one ℂ H]
      refine cfc_congr fun w hw ↦ ?_
      have hwz : w - z ≠ 0 := fun h ↦ hz (by rw [← sub_eq_zero.1 h]; exact hw)
      exact inv_mul_cancel₀ hwz
    have hcfc_lin : cfc (fun w : ℂ ↦ w - z) H = H - z • 1 := by
      rw [show (fun w : ℂ ↦ w - z) = fun x : ℂ ↦ id x - z from rfl]
      rw [cfc_sub id (fun _ ↦ z) H continuousOn_id continuousOn_const, cfc_id ℂ H, cfc_const z H,
        Algebra.algebraMap_eq_smul_one]
    rw [hcfc_lin] at hmul1 hmul2
    have hinv_eq : Ring.inverse (H - z • 1) = cfc f H := by
      obtain ⟨u, hu⟩ := hunit
      rw [← hu, Ring.inverse_unit]
      calc
        (↑u⁻¹ : LatticeL2 d →L[ℂ] LatticeL2 d)
            = ↑u⁻¹ * ((H - z • 1) * cfc f H) := by rw [hmul1, mul_one]
        _ = (↑u⁻¹ * ↑u) * cfc f H := by rw [hu, mul_assoc]
        _ = cfc f H := by rw [Units.inv_mul, one_mul]
    rw [hinv_eq]
    refine norm_cfc_le (inv_nonneg.2 hΔ.le) fun w hw ↦ ?_
    have hdist : Metric.infDist z (spectrum ℂ H) ≤ ‖w - z‖ :=
      (Metric.infDist_le_dist_of_mem (x := z) hw).trans_eq (by rw [dist_eq_norm, norm_sub_rev])
    rw [norm_inv]
    exact inv_anti₀ hΔ hdist

theorem combesThomas_resolvent_bound {d : ℕ} {ν α : ℝ} {H : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hHsa : IsSelfAdjoint H) (hν : 0 < ν) (hH : IsShortRange ν H) (hα0 : 0 < α)
    (hα : α < 2 * ν) {z : ℂ} (hΔ : combesThomasSum α H < Metric.infDist z (spectrum ℂ H)) :
    IsUnit (H - z • 1) ∧
      ∀ x y : ℤ × ℤ,
        ‖opBlock (Ring.inverse (H - z • 1)) x y‖ ≤
          (Metric.infDist z (spectrum ℂ H) - combesThomasSum α H)⁻¹ *
            Real.exp (-α * l1Dist x y) := by
  set Δ : ℝ := Metric.infDist z (spectrum ℂ H)
  set Sα : ℝ := combesThomasSum α H
  have hSα0 : 0 ≤ Sα := combesThomasSum_nonneg hα0.le H
  have hΔpos : 0 < Δ := hSα0.trans_lt hΔ
  obtain ⟨hz, hunit, hRnorm⟩ := notMem_spectrum_and_norm_inv_le_of_infDist_pos hHsa hΔpos
  refine ⟨hunit, fun x y ↦ ?_⟩
  have hnontriv : Nontrivial (LatticeL2 d) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have : Subsingleton (LatticeL2 d →L[ℂ] LatticeL2 d) := inferInstance
    have hspec : spectrum ℂ H = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false, spectrum.mem_iff, not_not]
      exact ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
    have h0 : Δ = 0 := by dsimp [Δ]; rw [hspec, Metric.infDist_empty]
    linarith
  have hnorm1 : NormOneClass (LatticeL2 d →L[ℂ] LatticeL2 d) := inferInstance
  let φ : ℤ × ℤ → ℝ := fun n ↦ min (l1Dist x n) (l1Dist x y)
  have hφ_nonneg (n : ℤ × ℤ) : 0 ≤ φ n := le_min (l1Dist_nonneg x n) (l1Dist_nonneg x y)
  have hφ_le (n : ℤ × ℤ) : φ n ≤ l1Dist x y := min_le_right _ _
  let w : ℤ × ℤ → ℂ := fun n ↦ (Real.exp (-α * φ n) : ℂ)
  let winv : ℤ × ℤ → ℂ := fun n ↦ (Real.exp (α * φ n) : ℂ)
  have hw_le (n : ℤ × ℤ) : ‖w n‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hφ_nonneg n))
  have hwinv_le (n : ℤ × ℤ) : ‖winv n‖ ≤ Real.exp (α * l1Dist x y) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hφ_le n) hα0.le)
  let W : LatticeL2 d →L[ℂ] LatticeL2 d := mulOp d w zero_le_one hw_le
  let Winv : LatticeL2 d →L[ℂ] LatticeL2 d :=
    mulOp d winv (Real.exp_pos _).le hwinv_le
  have hW_mul_Winv : W * Winv = 1 := by
    ext u n
    simp only [W, Winv, mul_apply_eq_comp, mulOp_apply, smul_smul, one_apply_eq_self]
    have hmul : w n * winv n = 1 := by
      simp only [w, winv, ← Complex.ofReal_mul, ← Real.exp_add]
      have : -α * φ n + α * φ n = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one]
    rw [hmul, one_smul]
  have hWinv_mul_W : Winv * W = 1 := by
    ext u n
    simp only [W, Winv, mul_apply_eq_comp, mulOp_apply, smul_smul, one_apply_eq_self]
    have hmul : winv n * w n = 1 := by
      simp only [w, winv, ← Complex.ofReal_mul, ← Real.exp_add]
      have : α * φ n + -α * φ n = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one]
    rw [hmul, one_smul]
  let B : LatticeL2 d →L[ℂ] LatticeL2 d := W * H * Winv - H
  have hB_block (m n : ℤ × ℤ) :
      ‖opBlock B m n‖ ≤ ‖opBlock H m n‖ * (Real.exp (α * l1Dist m n) - 1) := by
    have heq : opBlock B m n = (w m * winv n - 1) • opBlock H m n := by
      simp only [B, opBlock_sub, W, Winv, mul_assoc]
      rw [opBlock_mulOp_mul, opBlock_mul_mulOp, smul_smul]
      ext v
      simp [sub_smul]
    rw [heq, norm_smul]
    have hdiff_φ : |φ n - φ m| ≤ l1Dist m n := by
      have hmin_lip : |min (l1Dist x n) (l1Dist x y) - min (l1Dist x m) (l1Dist x y)| ≤
          |l1Dist x n - l1Dist x m| := by
        have hsub (a b c : ℝ) : min a c - min b c ≤ |a - b| := by
          have hab : a ≤ b + |a - b| := by linarith [le_abs_self (a - b)]
          rcases le_total a c with hac | hca
          · rcases le_total b c with hbc | hcb
            · rw [min_eq_left hac, min_eq_left hbc]; linarith
            · rw [min_eq_left hac, min_eq_right hcb]; linarith [abs_nonneg (a - b)]
          · rcases le_total b c with hbc | hcb
            · rw [min_eq_right hca, min_eq_left hbc]; linarith
            · rw [min_eq_right hca, min_eq_right hcb]; simp [abs_nonneg]
        rw [abs_sub_le_iff]
        exact ⟨hsub _ _ _, by rw [abs_sub_comm]; exact hsub _ _ _⟩
      have htri : |l1Dist x n - l1Dist x m| ≤ l1Dist m n := by
        rw [abs_sub_le_iff]
        constructor
        · linarith [l1Dist_triangle x m n]
        · linarith [l1Dist_triangle x n m, l1Dist_comm n m]
      exact hmin_lip.trans htri
    have hscalar : ‖w m * winv n - 1‖ ≤ Real.exp (α * l1Dist m n) - 1 := by
      have hw_eq : w m * winv n - 1 = ((Real.exp (α * (φ n - φ m)) - 1 : ℝ) : ℂ) := by
        simp only [w, winv, Complex.ofReal_sub, Complex.ofReal_one, ← Complex.ofReal_mul,
          ← Real.exp_add]
        congr 3; ring
      rw [hw_eq, Complex.norm_real, Real.norm_eq_abs]
      set t : ℝ := α * (φ n - φ m)
      have habs_exp : |Real.exp t - 1| ≤ Real.exp |t| - 1 := by
        rcases le_total 0 t with ht | ht
        · rw [abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp ht)), abs_of_nonneg ht]
        · rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_one_iff.2 ht)), abs_of_nonpos ht]
          have h1 : 1 - Real.exp t = Real.exp t * (Real.exp (-t) - 1) := by
            rw [mul_sub, ← Real.exp_add]; simp
          rw [neg_sub, h1]
          exact mul_le_of_le_one_left (sub_nonneg.2 (Real.one_le_exp (neg_nonneg.2 ht)))
            (Real.exp_le_one_iff.2 ht)
      have hle_abs : |t| ≤ α * l1Dist m n := by
        simpa [t, abs_mul, abs_of_pos hα0] using mul_le_mul_of_nonneg_left hdiff_φ hα0.le
      exact habs_exp.trans (sub_le_sub_right (Real.exp_le_exp.2 hle_abs) 1)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hscalar (norm_nonneg _)
  have hbdd := bddAbove_combesThomasSum hν hα0.le hα hH
  have hrow (m : ℤ × ℤ) :
      Summable (fun n ↦ ‖opBlock B m n‖) ∧ ∑' n, ‖opBlock B m n‖ ≤ Sα := by
    have hs_dom := summable_combesThomasSum_term hν hα0 hα hH m
    have hs : Summable fun n ↦ ‖opBlock B m n‖ :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hB_block m n) hs_dom
    refine ⟨hs, (hs.tsum_le_tsum (fun n ↦ hB_block m n) hs_dom).trans ?_⟩
    rw [show Sα = combesThomasSum α H from rfl, combesThomasSum_def]
    exact le_ciSup hbdd m
  have hcol (n : ℤ × ℤ) :
      Summable (fun m ↦ ‖opBlock B m n‖) ∧ ∑' m, ‖opBlock B m n‖ ≤ Sα := by
    have hB_col (m : ℤ × ℤ) :
        ‖opBlock B m n‖ ≤ ‖opBlock H n m‖ * (Real.exp (α * l1Dist n m) - 1) := by
      simpa only [norm_opBlock_symm_of_isSelfAdjoint hHsa m n, l1Dist_comm m n] using hB_block m n
    have hs_dom := summable_combesThomasSum_term hν hα0 hα hH n
    have hs : Summable fun m ↦ ‖opBlock B m n‖ :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hB_col hs_dom
    refine ⟨hs, (hs.tsum_le_tsum hB_col hs_dom).trans ?_⟩
    rw [show Sα = combesThomasSum α H from rfl, combesThomasSum_def]
    exact le_ciSup hbdd n
  have hBnorm : ‖B‖ ≤ Sα := by
    have h1 := norm_le_of_schur B hSα0 hSα0 hrow hcol
    simpa only [Real.sqrt_mul_self hSα0] using h1
  obtain ⟨u, hu⟩ := id hunit
  have hu_inv : ‖(↑u⁻¹ : LatticeL2 d →L[ℂ] LatticeL2 d)‖ ≤ Δ⁻¹ := by
    simpa only [← Ring.inverse_unit, hu] using hRnorm
  have hlt1 : ‖(↑u⁻¹ : LatticeL2 d →L[ℂ] LatticeL2 d)‖ * ‖B‖ < 1 := by
    have hmul : ‖(↑u⁻¹ : LatticeL2 d →L[ℂ] LatticeL2 d)‖ * ‖B‖ ≤ Δ⁻¹ * Sα :=
      mul_le_mul hu_inv hBnorm (norm_nonneg _) (inv_nonneg.2 hΔpos.le)
    have hlt_one : Δ⁻¹ * Sα < 1 := by
      rw [inv_mul_lt_one₀ hΔpos]
      exact hΔ
    exact hmul.trans_lt hlt_one
  have hconj_eq : (↑u : LatticeL2 d →L[ℂ] LatticeL2 d) + B = W * (H - z • 1) * Winv := by
    rw [hu]
    have hsmul : W * (z • (1 : LatticeL2 d →L[ℂ] LatticeL2 d)) * Winv = z • 1 := by
      rw [mul_smul_comm, smul_mul_assoc, mul_one, hW_mul_Winv]
    simp only [B, mul_sub, sub_mul, hsmul]
    abel
  have hinv_conj :
      Ring.inverse ((↑u : LatticeL2 d →L[ℂ] LatticeL2 d) + B) =
        W * Ring.inverse (H - z • 1) * Winv := by
    have hconj_unit : IsUnit (W * (H - z • 1) * Winv) := by
      rw [← hconj_eq]
      have hpos : 0 < ‖(↑u⁻¹ : LatticeL2 d →L[ℂ] LatticeL2 d)‖ := Units.norm_pos u⁻¹
      exact (u.add B (by rw [inv_eq_one_div, lt_div_iff₀ hpos, mul_comm]; exact hlt1)).isUnit
    have hR : (W * (H - z • 1) * Winv) * (W * Ring.inverse (H - z • 1) * Winv) = 1 := by
      calc
        (W * (H - z • 1) * Winv) * (W * Ring.inverse (H - z • 1) * Winv)
            = W * (H - z • 1) * (Winv * W) * Ring.inverse (H - z • 1) * Winv := by
              simp only [mul_assoc]
        _ = W * ((H - z • 1) * Ring.inverse (H - z • 1)) * Winv := by
              rw [hWinv_mul_W, mul_one]; simp only [mul_assoc]
        _ = W * 1 * Winv := by rw [Ring.mul_inverse_cancel (H - z • 1) hunit]
        _ = 1 := by rw [mul_one, hW_mul_Winv]
    rw [hconj_eq]
    obtain ⟨v, hv⟩ := hconj_unit
    rw [← hv, Ring.inverse_unit]
    calc
      (↑v⁻¹ : LatticeL2 d →L[ℂ] LatticeL2 d)
          = ↑v⁻¹ * ((W * (H - z • 1) * Winv) * (W * Ring.inverse (H - z • 1) * Winv)) := by
            rw [hR, mul_one]
      _ = (↑v⁻¹ * ↑v) * (W * Ring.inverse (H - z • 1) * Winv) := by
            rw [← mul_assoc (↑v⁻¹ : LatticeL2 d →L[ℂ] LatticeL2 d), ← hv]
      _ = W * Ring.inverse (H - z • 1) * Winv := by
            rw [Units.inv_mul, one_mul]
  have hbound_inv :
      ‖Ring.inverse ((↑u : LatticeL2 d →L[ℂ] LatticeL2 d) + B)‖ ≤ (Δ - Sα)⁻¹ := by
    have hnorm_add := NormedRing.norm_inverse_add_le u hlt1
    refine hnorm_add.trans ?_
    have hden1 : 0 < 1 - ‖(↑u⁻¹ : LatticeL2 d →L[ℂ] LatticeL2 d)‖ * ‖B‖ := sub_pos.2 hlt1
    have hden2 : 0 < Δ - Sα := sub_pos.2 hΔ
    rw [div_le_iff₀ hden1, inv_mul_eq_div, le_div_iff₀ hden2]
    have h1 : ‖(↑u⁻¹ : LatticeL2 d →L[ℂ] LatticeL2 d)‖ * (Δ - Sα + ‖B‖) ≤
        ‖(↑u⁻¹ : LatticeL2 d →L[ℂ] LatticeL2 d)‖ * Δ :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have h2 : ‖(↑u⁻¹ : LatticeL2 d →L[ℂ] LatticeL2 d)‖ * Δ ≤ Δ⁻¹ * Δ :=
      mul_le_mul_of_nonneg_right hu_inv hΔpos.le
    rw [inv_mul_cancel₀ hΔpos.ne'] at h2
    linarith
  have hblock_conj :
      opBlock (W * Ring.inverse (H - z • 1) * Winv) x y =
        (Real.exp (α * l1Dist x y) : ℂ) • opBlock (Ring.inverse (H - z • 1)) x y := by
    simp only [W, Winv, mul_assoc]
    rw [opBlock_mulOp_mul, opBlock_mul_mulOp, smul_smul]
    have hx0 : φ x = 0 := by simp [φ, l1Dist_nonneg]
    have hy : φ y = l1Dist x y := by simp [φ]
    simp only [w, winv, hx0, hy, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hnorm_xy :
      Real.exp (α * l1Dist x y) * ‖opBlock (Ring.inverse (H - z • 1)) x y‖ ≤ (Δ - Sα)⁻¹ := by
    have h1 : ‖opBlock (W * Ring.inverse (H - z • 1) * Winv) x y‖ ≤
        ‖W * Ring.inverse (H - z • 1) * Winv‖ := norm_opBlock_le _ x y
    rw [hblock_conj, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    rw [hinv_conj] at hbound_inv
    exact h1.trans hbound_inv
  calc
    ‖opBlock (Ring.inverse (H - z • 1)) x y‖
        = (Real.exp (α * l1Dist x y) * ‖opBlock (Ring.inverse (H - z • 1)) x y‖) *
            Real.exp (-α * l1Dist x y) := by
          rw [mul_comm, ← mul_assoc, mul_comm (Real.exp _), ← Real.exp_add]
          have : α * l1Dist x y + -α * l1Dist x y = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
    _ ≤ (Δ - Sα)⁻¹ * Real.exp (-α * l1Dist x y) :=
          mul_le_mul_of_nonneg_right hnorm_xy (Real.exp_pos _).le

end Papers.arxiv_2311_00918
