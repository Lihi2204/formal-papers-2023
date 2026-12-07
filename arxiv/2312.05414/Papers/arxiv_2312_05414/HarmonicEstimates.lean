module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaosong Liu, "Fisher zeros and critical
   behavior for the Ising model on Sierpinski gasket", arXiv:2312.05414v2,
   https://arxiv.org/abs/2312.05414. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.NumberTheory.ZetaValues

/-!
# Section 5 (Part I): Domains, Square Root, Discriminant, and Harmonic Estimates

Formalization of the first half of Section 5 of Shaosong Liu, *Fisher Zeros and its Critical
Behavior for the Ising Model on Sierpinski Gasket* (`arXiv:2312.05414v2`), under standard Lean
axioms.

We define the renormalization rational map $f(x) = (x^2 - x + 4)/(x + 3)$, the right half-planes
$\mathbb{H}_0 = \{\Re(x) > 10\}$ and $\mathbb{H}^+ = \{\Re(x) > 0\}$, and the branch-cut
segment $[-15, 1]$; establish the principal square root on `Complex.slitPlane` (Lemma 5.2) and
bounds on the discriminant $\mathfrak{a}(x) = 1 - 64/(x + 7)^2$ (Lemma 5.3);
and prove the five harmonic series inequalities used in the asymptotic analysis of the inverse
branch $h$ (Lemma 5.4, equations (5.3)–(5.7)).

## Main declarations

- `Papers.arxiv_2312_05414.ratF`: the renormalization map $f(x) = (x^2 - x + 4)/(x + 3)$.
- `Papers.arxiv_2312_05414.rightHalfPlaneTen`, `Papers.arxiv_2312_05414.rightHalfPlane`:
  right half-planes $\mathbb{H}_0 = \{\Re(x) > 10\}$ and $\mathbb{H}^+ = \{\Re(x) > 0\}$.
- `Papers.arxiv_2312_05414.closedSegmentNegFifteenOne`: branch-cut segment $[-15, 1]$.
- `Papers.arxiv_2312_05414.principalSqrt`: principal square root on `Complex.slitPlane`
  (Lemma 5.2).
- `Papers.arxiv_2312_05414.quadDiscrA`: discriminant $\mathfrak{a}(x) = 1 - 64/(x + 7)^2$ and
  its slit-plane and norm lower bounds (Lemma 5.3).
- `Papers.arxiv_2312_05414.norm_sum_inv_sub_log_lt`, `Papers.arxiv_2312_05414.norm_sum_inv_lt`,
  `Papers.arxiv_2312_05414.sum_inv_cube_lt`, `Papers.arxiv_2312_05414.sum_inv_sq_lt`,
  `Papers.arxiv_2312_05414.sum_log_div_sq_lt`: the five harmonic series estimates (Lemma 5.4,
  equations (5.3)–(5.7)).

## Source correspondence

- Lemma 5.2: `principalSqrt`, `differentiableOn_principalSqrt`, `principalSqrt_sq`,
  `principalSqrt_re_pos`, `principalSqrt_ofReal_nonneg`.
- Lemma 5.3: `quadDiscrA`, `quadDiscrA_mem_slitPlane`,
  `quadDiscrA_re_pos`, `norm_quadDiscrA_gt`, `re_principalSqrt_quadDiscrA_gt`,
  `norm_principalSqrt_quadDiscrA_gt`.
- Lemma 5.4 (eqs. (5.3)–(5.7)): `norm_sum_inv_sub_log_lt`,
  `norm_sum_inv_lt`, `sum_inv_cube_lt`, `sum_inv_sq_lt`, `sum_log_div_sq_lt`.
-/

public section

namespace Papers.arxiv_2312_05414

open Complex Filter Topology Set

/-! ### Domains and the Renormalization Rational Map -/

/-- The renormalization rational map $f(x) = \frac{x^2 - x + 4}{x + 3}$. -/
@[expose] noncomputable def ratF (x : ℂ) : ℂ := (x ^ 2 - x + 4) / (x + 3)

theorem ratF_def (x : ℂ) : ratF x = (x ^ 2 - x + 4) / (x + 3) := rfl

@[simp, grind =]
theorem ratF_apply (x : ℂ) : ratF x = (x ^ 2 - x + 4) / (x + 3) := rfl

/-- The invariant right half-plane $\mathbb{H}_0 = \{x \in \mathbb{C} \mid \Re(x) > 10\}$. -/
@[expose] def rightHalfPlaneTen : Set ℂ := {x : ℂ | 10 < x.re}

theorem rightHalfPlaneTen_def : rightHalfPlaneTen = {x : ℂ | 10 < x.re} := rfl

@[simp, grind =]
theorem mem_rightHalfPlaneTen {x : ℂ} : x ∈ rightHalfPlaneTen ↔ 10 < x.re := Iff.rfl

/-- The open right half-plane $\mathbb{H}^+ = \{x \in \mathbb{C} \mid \Re(x) > 0\}$. -/
@[expose] def rightHalfPlane : Set ℂ := {x : ℂ | 0 < x.re}

theorem rightHalfPlane_def : rightHalfPlane = {x : ℂ | 0 < x.re} := rfl

@[simp, grind =]
theorem mem_rightHalfPlane {x : ℂ} : x ∈ rightHalfPlane ↔ 0 < x.re := Iff.rfl

/-- Every point of $\mathbb{H}_0$ lies in $\mathbb{H}^+$. -/
theorem rightHalfPlaneTen_subset_rightHalfPlane : rightHalfPlaneTen ⊆ rightHalfPlane :=
  fun _ hx ↦ lt_trans (by norm_num : (0 : ℝ) < 10) hx

/-- The branch-cut segment $[-15, 1] \subset \mathbb{C}$ between the critical values of $f$. -/
@[expose] def closedSegmentNegFifteenOne : Set ℂ := {x : ℂ | x.im = 0 ∧ -15 ≤ x.re ∧ x.re ≤ 1}

theorem closedSegmentNegFifteenOne_def :
    closedSegmentNegFifteenOne = {x : ℂ | x.im = 0 ∧ -15 ≤ x.re ∧ x.re ≤ 1} := rfl

@[simp, grind =]
theorem mem_closedSegmentNegFifteenOne {x : ℂ} :
    x ∈ closedSegmentNegFifteenOne ↔ x.im = 0 ∧ -15 ≤ x.re ∧ x.re ≤ 1 := Iff.rfl

/-- Points outside $[-15, 1]$ satisfy $x + 7 \neq 0$. -/
lemma add_seven_ne_zero_of_notMem {x : ℂ} (hx : x ∉ closedSegmentNegFifteenOne) :
    x + 7 ≠ 0 := fun h ↦ by
  apply hx; rw [eq_neg_of_add_eq_zero_left h, mem_closedSegmentNegFifteenOne]; norm_num

/-- Points with $\Re(x) > 1$ lie outside $[-15, 1]$. -/
lemma notMem_closedSegmentNegFifteenOne_of_re_pos {x : ℂ} (hx : 1 < x.re) :
    x ∉ closedSegmentNegFifteenOne := by
  simp only [mem_closedSegmentNegFifteenOne, not_and]; intro _ _ hle; linarith

/-- Points with $|x| > 15$ lie outside $[-15, 1]$. -/
lemma notMem_closedSegmentNegFifteenOne_of_norm_gt {x : ℂ} (hx : 15 < ‖x‖) :
    x ∉ closedSegmentNegFifteenOne := by
  intro ⟨him, hlo, hhi⟩
  have hnorm : ‖x‖ = |x.re| := by
    rw [← Complex.re_add_im x, him]; simp [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm] at hx; rcases abs_cases x.re with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

/-- The segment $[-15, 1] \subset \mathbb{C}$ is closed. -/
lemma isClosed_closedSegmentNegFifteenOne : IsClosed closedSegmentNegFifteenOne := by
  have heq : closedSegmentNegFifteenOne =
      {x : ℂ | x.im = 0} ∩ ({x : ℂ | -15 ≤ x.re} ∩ {x : ℂ | x.re ≤ 1}) := by
    ext x; simp only [mem_closedSegmentNegFifteenOne, mem_inter_iff, mem_ofPred_eq]
  rw [heq]
  exact (isClosed_eq Complex.continuous_im continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const))

/-- The slit domain $\mathbb{C} \setminus [-15, 1]$ is preconnected. -/
lemma isPreconnected_compl_closedSegmentNegFifteenOne :
    IsPreconnected closedSegmentNegFifteenOneᶜ := by
  let U₁ : Set ℂ := {z : ℂ | 0 < z.im}
  let U₂ : Set ℂ := {z : ℂ | z.im < 0}
  let U₃ : Set ℂ := {z : ℂ | z.re < -15}
  let U₄ : Set ℂ := {z : ℂ | 1 < z.re}
  have hunion : closedSegmentNegFifteenOneᶜ = (((U₁ ∪ U₃) ∪ U₄) ∪ U₂) := by
    ext z
    simp only [mem_compl_iff, mem_closedSegmentNegFifteenOne, mem_union, mem_ofPred_eq, U₁, U₂,
      U₃, U₄]
    constructor
    · intro hz
      by_cases him : z.im = 0
      · by_cases hlo : -15 ≤ z.re
        · left; right; push Not at hz; exact hz him hlo
        · left; left; right; push Not at hlo; exact hlo
      · rcases lt_trichotomy z.im 0 with hlt | heq | hgt
        · right; exact hlt
        · exact False.elim (him heq)
        · left; left; left; exact hgt
    · rintro (((h1 | h3) | h4) | h2) ⟨him, hlo, hhi⟩ <;> linarith
  have hc₁₃ : IsPreconnected (U₁ ∪ U₃) :=
    (convex_halfSpace_im_gt 0).isPreconnected.union (-16 + Complex.I)
      (by simp [U₁]) (by simp [U₃]; norm_num) (convex_halfSpace_re_lt (-15)).isPreconnected
  have hc₁₃₄ : IsPreconnected ((U₁ ∪ U₃) ∪ U₄) :=
    hc₁₃.union (2 + Complex.I) (Or.inl (by simp [U₁])) (by simp [U₄])
      (convex_halfSpace_re_gt 1).isPreconnected
  rw [hunion]
  exact hc₁₃₄.union (2 - Complex.I) (Or.inr (by simp [U₄])) (by simp [U₂])
    (convex_halfSpace_im_lt 0).isPreconnected

/-! ### Lemma 5.2: Principal Square Root on the Slit Plane -/

/-- The principal square root $s(w) = \exp(\log(w)/2)$ on `Complex.slitPlane`. -/
@[expose] noncomputable def principalSqrt (w : ℂ) : ℂ := Complex.exp (Complex.log w / 2)

theorem principalSqrt_def (w : ℂ) : principalSqrt w = Complex.exp (Complex.log w / 2) := rfl

/-- `principalSqrt` is complex-differentiable on `Complex.slitPlane` (Lemma 5.2). -/
theorem differentiableOn_principalSqrt : DifferentiableOn ℂ principalSqrt Complex.slitPlane :=
  fun _ hw ↦ ((Complex.hasDerivAt_log hw).differentiableAt.div_const 2).cexp.differentiableWithinAt

/-- Squaring `principalSqrt w` recovers `w` for `w ∈ Complex.slitPlane` (Lemma 5.2). -/
theorem principalSqrt_sq {w : ℂ} (hw : w ∈ Complex.slitPlane) : principalSqrt w ^ 2 = w := by
  rw [principalSqrt_def, ← Complex.exp_nat_mul]
  have hmul : (2 : ℕ) * (Complex.log w / 2) = Complex.log w := by push_cast; ring
  rw [hmul]
  exact Complex.exp_log (Complex.slitPlane_ne_zero hw)

/-- The real part of `principalSqrt w` is strictly positive on `Complex.slitPlane`. -/
theorem principalSqrt_re_pos {w : ℂ} (hw : w ∈ Complex.slitPlane) : 0 < (principalSqrt w).re := by
  rw [principalSqrt_def, Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  have harg_gt : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
  have harg_lt : w.arg < Real.pi :=
    (Complex.arg_le_pi w).lt_of_ne (Complex.slitPlane_arg_ne_pi hw)
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im]
  constructor <;> linarith

/-- On positive real inputs, `principalSqrt` agrees with `Real.sqrt`. -/
theorem principalSqrt_ofReal_nonneg {r : ℝ} (hr : 0 < r) :
    principalSqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [principalSqrt_def, ← Complex.ofReal_log hr.le, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]
  ring_nf

/-! ### Lemma 5.3: Discriminant $\mathfrak{a}(x) = 1 - 64/(x + 7)^2$ -/

/-- The discriminant function $\mathfrak{a}(x) = 1 - \frac{64}{(x + 7)^2}$ (Lemma 5.3). -/
@[expose] noncomputable def quadDiscrA (x : ℂ) : ℂ := 1 - 64 / (x + 7) ^ 2

theorem quadDiscrA_def (x : ℂ) : quadDiscrA x = 1 - 64 / (x + 7) ^ 2 := rfl

/-- For $x \in \mathbb{C} \setminus [-15, 1]$, $\mathfrak{a}(x)$ lies in `Complex.slitPlane`
(Lemma 5.3). -/
theorem quadDiscrA_mem_slitPlane {x : ℂ} (hx : x ∉ closedSegmentNegFifteenOne) :
    quadDiscrA x ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union, mem_union, mem_ofPred_eq, mem_ofPred_eq]
  by_contra hnot
  push Not at hnot
  obtain ⟨hre_le, him_eq⟩ := hnot
  have hx7 : x + 7 ≠ 0 := add_seven_ne_zero_of_notMem hx
  set r : ℝ := -(quadDiscrA x).re
  have hr_nonneg : 0 ≤ r := neg_nonneg.mpr hre_le
  have ha_eq : quadDiscrA x = -(r : ℂ) := Complex.ext (by simp [r]) (by simp [him_eq])
  have hdiv : (64 : ℂ) / (x + 7) ^ 2 = ((1 + r : ℝ) : ℂ) := by
    have h1 : 1 - 64 / (x + 7) ^ 2 = -(r : ℂ) := ha_eq
    push_cast; linear_combination -h1
  have h1r_pos : 0 < 1 + r := by linarith
  have hsq : (x + 7) ^ 2 = ((64 / (1 + r) : ℝ) : ℂ) := by
    rw [div_eq_iff (pow_ne_zero 2 hx7)] at hdiv
    rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr h1r_pos.ne')]
    simp only [Complex.ofReal_ofNat]; rw [mul_comm]; exact hdiv.symm
  have hsq_im : 2 * (x + 7).re * (x + 7).im = 0 := by
    have h := congr_arg Complex.im hsq
    simp only [sq, mul_im, ofReal_im] at h; linarith
  have hx7_im : (x + 7).im = 0 := by
    rcases mul_eq_zero.mp hsq_im with h2re | him0
    · exfalso
      have hre0 : (x + 7).re = 0 := by linarith
      have hsq_re := congr_arg Complex.re hsq
      simp only [sq, mul_re, hre0, zero_mul, zero_sub, ofReal_re] at hsq_re
      have hpos : 0 < 64 / (1 + r) := div_pos (by norm_num) h1r_pos
      nlinarith [sq_nonneg (x + 7).im]
    · exact him0
  have hx_im : x.im = 0 := by simpa using hx7_im
  have hsq_re : (x.re + 7) ^ 2 = 64 / (1 + r) := by
    have h := congr_arg Complex.re hsq
    simp only [sq, mul_re, hx7_im, mul_zero, sub_zero, add_re, ofReal_re] at h
    norm_num at h; linarith
  have hsq_le : (x.re + 7) ^ 2 ≤ 64 := by rw [hsq_re, div_le_iff₀ h1r_pos]; nlinarith
  have habs : |x.re + 7| ≤ 8 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; linarith
  rw [abs_le] at habs
  exact hx ⟨hx_im, by linarith, by linarith⟩

private lemma norm_sixtyFour_div_add_seven_sq_lt {x : ℂ} (hx : x ∈ rightHalfPlaneTen) :
    ‖(64 : ℂ) / (x + 7) ^ 2‖ < 64 / 289 := by
  have hx7_re : 17 < (x + 7).re := by
    simp only [add_re]; norm_num; linarith [mem_rightHalfPlaneTen.mp hx]
  have hx7_norm : 17 < ‖x + 7‖ := lt_of_lt_of_le hx7_re (Complex.re_le_norm (x + 7))
  rw [norm_div, norm_pow, show (64 : ℂ) = ((64 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)

/-- For $x \in \mathbb{H}_0$, $\Re(\mathfrak{a}(x)) > 0$ (Lemma 5.3). -/
theorem quadDiscrA_re_pos {x : ℂ} (hx : x ∈ rightHalfPlaneTen) : 0 < (quadDiscrA x).re := by
  have hlt := norm_sixtyFour_div_add_seven_sq_lt hx
  have hre_le := Complex.re_le_norm ((64 : ℂ) / (x + 7) ^ 2)
  rw [quadDiscrA_def, sub_re, one_re]; linarith

/-- For $x \in \mathbb{H}_0$, $|\mathfrak{a}(x)| > \mathfrak{a}(10) = 225/289$
(Lemma 5.3). -/
theorem norm_quadDiscrA_gt {x : ℂ} (hx : x ∈ rightHalfPlaneTen) : 225 / 289 < ‖quadDiscrA x‖ := by
  have hlt := norm_sixtyFour_div_add_seven_sq_lt hx
  have htri : ‖(1 : ℂ)‖ - ‖(64 : ℂ) / (x + 7) ^ 2‖ ≤ ‖(1 : ℂ) - 64 / (x + 7) ^ 2‖ :=
    norm_sub_norm_le _ _
  rw [norm_one] at htri; rw [quadDiscrA_def]; linarith

/-- For $x \in \mathbb{H}_0$, $|s(\mathfrak{a}(x))| > 15/17$. -/
theorem norm_principalSqrt_quadDiscrA_gt {x : ℂ} (hx : x ∈ rightHalfPlaneTen) :
    15 / 17 < ‖principalSqrt (quadDiscrA x)‖ := by
  have hslit : quadDiscrA x ∈ Complex.slitPlane :=
    quadDiscrA_mem_slitPlane (notMem_closedSegmentNegFifteenOne_of_re_pos
      (lt_trans (by norm_num) (mem_rightHalfPlaneTen.mp hx)))
  have hsq : ‖principalSqrt (quadDiscrA x)‖ ^ 2 = ‖quadDiscrA x‖ := by
    rw [← norm_pow, principalSqrt_sq hslit]
  have hgt : (15 / 17 : ℝ) ^ 2 < ‖principalSqrt (quadDiscrA x)‖ ^ 2 := by
    rw [hsq]; linarith [norm_quadDiscrA_gt hx]
  nlinarith [norm_nonneg (principalSqrt (quadDiscrA x))]

/-- For $x \in \mathbb{H}_0$, $\Re(s(\mathfrak{a}(x))) > 15/17$. -/
theorem re_principalSqrt_quadDiscrA_gt {x : ℂ} (hx : x ∈ rightHalfPlaneTen) :
    15 / 17 < (principalSqrt (quadDiscrA x)).re := by
  have hslit : quadDiscrA x ∈ Complex.slitPlane :=
    quadDiscrA_mem_slitPlane (notMem_closedSegmentNegFifteenOne_of_re_pos
      (lt_trans (by norm_num) (mem_rightHalfPlaneTen.mp hx)))
  set s := principalSqrt (quadDiscrA x)
  have hs_re_pos : 0 < s.re := principalSqrt_re_pos hslit
  have hsq : s ^ 2 = quadDiscrA x := principalSqrt_sq hslit
  have hre_id : 2 * s.re ^ 2 = ‖quadDiscrA x‖ + (quadDiscrA x).re := by
    have h1 : ‖quadDiscrA x‖ = s.re ^ 2 + s.im ^ 2 := by
      rw [← hsq, norm_pow, Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : (quadDiscrA x).re = s.re ^ 2 - s.im ^ 2 := by rw [← hsq, sq, mul_re]; ring
    linarith
  have ha_re_gt : 225 / 289 < (quadDiscrA x).re := by
    have hlt := norm_sixtyFour_div_add_seven_sq_lt hx
    have hre_le := Complex.re_le_norm ((64 : ℂ) / (x + 7) ^ 2)
    rw [quadDiscrA_def, sub_re, one_re]; linarith
  have ha_norm_gt := norm_quadDiscrA_gt hx
  have hs_sq_gt : (15 / 17 : ℝ) ^ 2 < s.re ^ 2 := by linarith
  nlinarith

/-! ### Lemma 5.4: Harmonic Series Inequalities -/

/-- Argument formula $\arg(u) = \arcsin(\Im(u)/|u|)$ in the right half-plane $\Re(u) > 0$. -/
lemma arg_of_re_pos_eq_arcsin {u : ℂ} (hu : 0 < u.re) :
    u.arg = Real.arcsin (u.im / ‖u‖) :=
  (Complex.arg_eq_nhds_of_re_pos hu).self_of_nhds

private lemma arg_mem_Ioo_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    u.arg ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  rw [arg_of_re_pos_eq_arcsin hu]
  have habs : |u.im / ‖u‖| < 1 := by
    rw [abs_div, abs_of_pos (norm_pos_iff.mpr hu0), div_lt_one (norm_pos_iff.mpr hu0)]
    have hnorm : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← sq_lt_sq₀ (abs_nonneg _) (norm_nonneg u), sq_abs]; nlinarith
  rw [abs_lt] at habs
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arcsin.mpr habs.1],
    Real.arcsin_lt_pi_div_two.mpr habs.2⟩

/-- Logarithm of a quotient in the right half-plane: $\log(v/u) = \log v - \log u$. -/
lemma complex_log_div_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    Complex.log (v / u) = Complex.log v - Complex.log u := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have harg_u := arg_mem_Ioo_of_re_pos hu
  have harg_v := arg_mem_Ioo_of_re_pos hv
  have him_gt : -Real.pi < (Complex.log v - Complex.log u).im := by
    simp only [sub_im, Complex.log_im]; linarith [harg_v.1, harg_u.2]
  have him_le : (Complex.log v - Complex.log u).im ≤ Real.pi := by
    simp only [sub_im, Complex.log_im]; linarith [harg_v.2, harg_u.1]
  rw [← Complex.log_exp him_gt him_le, Complex.exp_sub, Complex.exp_log hv0, Complex.exp_log hu0]

private lemma complex_log_sub_eq_integral {a : ℂ} (ha : 0 < a.re) {p : ℝ} (hp : 0 < p) :
    Complex.log (a + (p : ℂ)) - Complex.log a =
      ∫ t : ℝ in (0 : ℝ)..1, (p : ℂ) / (a + (p : ℂ) * (t : ℂ)) := by
  have hre : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < (a + (p : ℂ) * (t : ℂ)).re := by
    intro t ht; rw [uIcc_of_le zero_le_one] at ht
    simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; nlinarith [ht.1]
  have hslit : ∀ t ∈ uIcc (0 : ℝ) 1, a + (p : ℂ) * (t : ℂ) ∈ Complex.slitPlane := by
    intro t ht; rw [Complex.slitPlane_eq_union]; exact Or.inl (hre t ht)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.log (a + (p : ℂ) * (s : ℂ)))
        ((p : ℂ) / (a + (p : ℂ) * (t : ℂ))) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ ↦ a + (p : ℂ) * (s : ℂ)) (p : ℂ) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (p : ℂ)).const_add a
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
      (Complex.hasDerivAt_log (hslit t ht)).comp t hline
  have hint : IntervalIntegrable (fun t : ℝ ↦ (p : ℂ) / (a + (p : ℂ) * (t : ℂ)))
      MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt
      (continuousAt_const.div
        (continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))
        (Complex.slitPlane_ne_zero (hslit t ht)))
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

private lemma norm_inv_sub_log_step_lt {a : ℂ} (ha : 0 < a.re) {p : ℝ} (hp : 0 < p) :
    ‖(1 : ℂ) / a - (1 / (p : ℂ)) * (Complex.log (a + (p : ℂ)) - Complex.log a)‖ <
      p / ‖a‖ ^ 2 := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hre : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < (a + (p : ℂ) * (t : ℂ)).re := by
    intro t ht; rw [uIcc_of_le zero_le_one] at ht
    simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; nlinarith [ht.1]
  have hne : ∀ t ∈ uIcc (0 : ℝ) 1, a + (p : ℂ) * (t : ℂ) ≠ 0 :=
    fun t ht h ↦ by have := hre t ht; simp [h] at this
  have hconst1 : ∫ _ : ℝ in (0 : ℝ)..1, (1 : ℂ) / a = (1 : ℂ) / a := by simp
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℂ) / a) MeasureTheory.volume 0 1 :=
    continuousOn_const.intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 : ℂ) / (a + (p : ℂ) * (t : ℂ)))
      MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt
      (continuousAt_const.div
        (continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))
        (hne t ht))
  have hsimp : (∫ t : ℝ in (0 : ℝ)..1, (1 / (p : ℂ)) * ((p : ℂ) / (a + (p : ℂ) * (t : ℂ)))) =
      ∫ t : ℝ in (0 : ℝ)..1, (1 : ℂ) / (a + (p : ℂ) * (t : ℂ)) :=
    intervalIntegral.integral_congr fun _ _ ↦ by field_simp [hp0]
  have hdiff_eq : (1 : ℂ) / a - (1 / (p : ℂ)) * (Complex.log (a + (p : ℂ)) - Complex.log a) =
      ∫ t : ℝ in (0 : ℝ)..1, ((p : ℂ) * (t : ℂ)) / (a * (a + (p : ℂ) * (t : ℂ))) := by
    rw [complex_log_sub_eq_integral ha hp, ← intervalIntegral.integral_const_mul, hsimp]
    conv_lhs => rw [← hconst1]
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hnet := hne t ht; field_simp [ha0, hp0, hnet]; ring
  rw [hdiff_eq]
  have hnorm_le :
      ‖∫ t : ℝ in (0 : ℝ)..1, ((p : ℂ) * (t : ℂ)) / (a * (a + (p : ℂ) * (t : ℂ)))‖ ≤
        ∫ t : ℝ in (0 : ℝ)..1, ‖((p : ℂ) * (t : ℂ)) / (a * (a + (p : ℂ) * (t : ℂ)))‖ :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hcont_lhs : ContinuousOn
      (fun t : ℝ ↦ ‖((p : ℂ) * (t : ℂ)) / (a * (a + (p : ℂ) * (t : ℂ)))‖) (Icc 0 1) := by
    intro t ht; have htu : t ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
    exact ContinuousAt.continuousWithinAt
      (((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).div
        (continuousAt_const.mul
          (continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)))
        (mul_ne_zero ha0 (hne t htu))).norm)
  have hnorm_add_ge : ∀ t : ℝ, 0 ≤ t → ‖a‖ ≤ ‖a + (p : ℂ) * (t : ℂ)‖ := by
    intro t ht; have hsq : ‖a‖ ^ 2 ≤ ‖a + (p : ℂ) * (t : ℂ)‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
        ofReal_re, ofReal_im, mul_zero, sub_zero]
      have h1 : 0 ≤ a.re * p * t * 2 := by positivity
      have h2 : 0 ≤ p ^ 2 * t ^ 2 := by positivity
      ring_nf; linarith
    nlinarith [norm_nonneg a, norm_nonneg (a + (p : ℂ) * (t : ℂ))]
  have hle_pt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖((p : ℂ) * (t : ℂ)) / (a * (a + (p : ℂ) * (t : ℂ)))‖ ≤ p / ‖a‖ ^ 2 := by
    intro t ht; rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hp.le, Real.norm_of_nonneg ht.1]
    have hdenom : ‖a‖ ^ 2 ≤ ‖a‖ * ‖a + (p : ℂ) * (t : ℂ)‖ := by
      nlinarith [norm_nonneg a, hnorm_add_ge t ht.1]
    calc p * t / (‖a‖ * ‖a + (p : ℂ) * (t : ℂ)‖)
        ≤ p * 1 / (‖a‖ * ‖a + (p : ℂ) * (t : ℂ)‖) := by gcongr; exact ht.2
      _ ≤ p / ‖a‖ ^ 2 := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left hp.le (sq_pos_of_pos (norm_pos_iff.mpr ha0)) hdenom
  have hlt_half :
      ‖((p : ℂ) * ((1 / 2 : ℝ) : ℂ)) / (a * (a + (p : ℂ) * ((1 / 2 : ℝ) : ℂ)))‖ <
        p / ‖a‖ ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (by norm_num)]
    have ha_le := hnorm_add_ge (1 / 2) (by norm_num)
    have hdenom : ‖a‖ ^ 2 ≤ ‖a‖ * ‖a + (p : ℂ) * ((1 / 2 : ℝ) : ℂ)‖ := by nlinarith [norm_nonneg a]
    calc p * (1 / 2) / (‖a‖ * ‖a + (p : ℂ) * ((1 / 2 : ℝ) : ℂ)‖)
        < p / (‖a‖ * ‖a + (p : ℂ) * ((1 / 2 : ℝ) : ℂ)‖) :=
          div_lt_div_of_pos_right (by linarith)
            (mul_pos (norm_pos_iff.mpr ha0) (lt_of_lt_of_le (norm_pos_iff.mpr ha0) ha_le))
      _ ≤ p / ‖a‖ ^ 2 :=
          div_le_div_of_nonneg_left hp.le (sq_pos_of_pos (norm_pos_iff.mpr ha0)) hdenom
  have hint_lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one hcont_lhs continuousOn_const (fun t ht ↦ hle_pt t (Ioc_subset_Icc_self ht))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hlt_half⟩
  have hconst_int : ∫ _ : ℝ in (0 : ℝ)..1, p / ‖a‖ ^ 2 = p / ‖a‖ ^ 2 := by simp
  linarith

/-- First harmonic estimate in Lemma 5.4 (eq. (5.3)). -/
theorem norm_sum_inv_sub_log_lt {x : ℂ} (hx : 0 < x.re) {p : ℝ} (hp : 0 < p) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖(∑ j ∈ Finset.range n, (1 : ℂ) / (x + (p : ℂ) * j)) -
        (1 / (p : ℂ)) * Complex.log ((x + (p : ℂ) * n) / x)‖ <
      ∑ j ∈ Finset.range n, p / ‖x + (p : ℂ) * j‖ ^ 2 := by
  have hre_j : ∀ j : ℕ, 0 < (x + (p : ℂ) * j).re := by
    intro j
    simp only [add_re, mul_re, ofReal_re, ofReal_im, natCast_re, natCast_im, mul_zero, sub_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hlog_tel : Complex.log ((x + (p : ℂ) * n) / x) =
      ∑ j ∈ Finset.range n, (Complex.log (x + (p : ℂ) * ((j + 1 : ℕ) : ℂ)) -
        Complex.log (x + (p : ℂ) * (j : ℂ))) := by
    rw [complex_log_div_of_re_pos hx (hre_j n),
      Finset.sum_range_sub (fun j ↦ Complex.log (x + (p : ℂ) * j))]
    simp
  have hdiff : (∑ j ∈ Finset.range n, (1 : ℂ) / (x + (p : ℂ) * j)) -
        (1 / (p : ℂ)) * Complex.log ((x + (p : ℂ) * n) / x) =
      ∑ j ∈ Finset.range n, ((1 : ℂ) / (x + (p : ℂ) * j) -
        (1 / (p : ℂ)) * (Complex.log ((x + (p : ℂ) * j) + (p : ℂ)) -
          Complex.log (x + (p : ℂ) * j))) := by
    rw [hlog_tel, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show x + (p : ℂ) * ((j + 1 : ℕ) : ℂ) = (x + (p : ℂ) * j) + (p : ℂ) by push_cast; ring]
  rw [hdiff]
  calc ‖∑ j ∈ Finset.range n, ((1 : ℂ) / (x + (p : ℂ) * j) -
          (1 / (p : ℂ)) * (Complex.log ((x + (p : ℂ) * j) + (p : ℂ)) -
            Complex.log (x + (p : ℂ) * j)))‖
      ≤ ∑ j ∈ Finset.range n, ‖(1 : ℂ) / (x + (p : ℂ) * j) -
          (1 / (p : ℂ)) * (Complex.log ((x + (p : ℂ) * j) + (p : ℂ)) -
            Complex.log (x + (p : ℂ) * j))‖ := norm_sum_le _ _
    _ < ∑ j ∈ Finset.range n, p / ‖x + (p : ℂ) * j‖ ^ 2 :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
          fun j _ ↦ norm_inv_sub_log_step_lt (hre_j j) hp

/-- Strict lower bound $2 < \log 10$. -/
lemma real_log_ten_gt_two : 2 < Real.log 10 := by
  have hq : Real.exp (1 / 4) < 4 / 3 := by
    have hneg : 3 / 4 < Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : -(1 / 4 : ℝ) ≠ 0)]
    rw [Real.exp_neg] at hneg
    rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hneg
    linarith
  have h2 : Real.exp 2 < 10 := by
    have hpow : Real.exp (1 / 4) ^ 8 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hlt8 : Real.exp (1 / 4) ^ 8 < (4 / 3 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ hq (Real.exp_pos _).le (by norm_num)
    linarith [show (4 / 3 : ℝ) ^ 8 < 10 by norm_num]
  rw [← Real.log_exp 2]
  exact Real.log_lt_log (Real.exp_pos 2) h2

private lemma norm_log_div_lt_norm_log {x : ℂ} (hx : x ∈ rightHalfPlaneTen) {c : ℝ}
    (hc : 0 < c) :
    ‖Complex.log ((x + (c : ℂ)) / x)‖ < ‖Complex.log (x + (c : ℂ))‖ := by
  have hx_re : 10 < x.re := mem_rightHalfPlaneTen.mp hx
  have hx_pos : 0 < x.re := by linarith
  have hxc_pos : 0 < (x + (c : ℂ)).re := by simp; linarith
  rw [complex_log_div_of_re_pos hx_pos hxc_pos]
  set w₁ := Complex.log (x + (c : ℂ))
  set w₀ := Complex.log x
  have hw₀_re : 2 < w₀.re := by
    rw [Complex.log_re]
    linarith [real_log_ten_gt_two, Real.log_lt_log (by norm_num)
      (lt_of_lt_of_le hx_re (Complex.re_le_norm x))]
  have hw₁_gt_w₀ : w₀.re < w₁.re := by
    rw [Complex.log_re, Complex.log_re]
    apply Real.log_lt_log (lt_of_lt_of_le hx_pos (Complex.re_le_norm x))
    have hsq : ‖x‖ ^ 2 < ‖x + (c : ℂ)‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, ofReal_re, ofReal_im,
        add_zero]
      nlinarith
    nlinarith [norm_nonneg x, norm_nonneg (x + (c : ℂ))]
  have him_prod : 0 ≤ w₁.im * w₀.im := by
    rw [show w₀.im = Real.arcsin (x.im / ‖x‖) by
          rw [Complex.log_im, arg_of_re_pos_eq_arcsin hx_pos],
      show w₁.im = Real.arcsin ((x + (c : ℂ)).im / ‖x + (c : ℂ)‖) by
          rw [Complex.log_im, arg_of_re_pos_eq_arcsin hxc_pos]]
    simp only [add_im, ofReal_im, add_zero]
    rcases le_total 0 x.im with him | him
    · exact mul_nonneg (Real.arcsin_nonneg.mpr (div_nonneg him (norm_nonneg _)))
        (Real.arcsin_nonneg.mpr (div_nonneg him (norm_nonneg _)))
    · have hle1 : Real.arcsin (x.im / ‖x + (c : ℂ)‖) ≤ 0 :=
        Real.arcsin_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg him (norm_nonneg _))
      have hle0 : Real.arcsin (x.im / ‖x‖) ≤ 0 :=
        Real.arcsin_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg him (norm_nonneg _))
      nlinarith
  have hw₀_im_sq : w₀.im ^ 2 < 4 := by
    have harg := arg_mem_Ioo_of_re_pos hx_pos
    rw [Complex.log_im]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have habs : |x.arg| < 2 := abs_lt.mpr ⟨by linarith [harg.1], by linarith [harg.2]⟩
    rw [← sq_abs]; nlinarith [abs_nonneg x.arg]
  have hsq_lt : ‖w₁ - w₀‖ ^ 2 < ‖w₁‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im]; nlinarith
  nlinarith [norm_nonneg (w₁ - w₀), norm_nonneg w₁]

/-- Second harmonic estimate in Lemma 5.4 (eq. (5.4)). -/
theorem norm_sum_inv_lt {x : ℂ} (hx : x ∈ rightHalfPlaneTen) {p : ℝ} (hp1 : 1 ≤ p)
    (hp10 : p ≤ 10) {n : ℕ} (hn : 1 ≤ n) :
    ‖∑ j ∈ Finset.range n, (1 : ℂ) / (x + (p : ℂ) * j)‖ <
      (2 / p) * ‖Complex.log (x + (p : ℂ) * n)‖ := by
  have hp_pos : 0 < p := by linarith
  have hx_re : 10 < x.re := mem_rightHalfPlaneTen.mp hx
  have hx_pos : 0 < x.re := by linarith
  have h1 := norm_sum_inv_sub_log_lt hx_pos hp_pos hn
  have htri : ‖∑ j ∈ Finset.range n, (1 : ℂ) / (x + (p : ℂ) * j)‖ ≤
      ‖(∑ j ∈ Finset.range n, (1 : ℂ) / (x + (p : ℂ) * j)) -
          (1 / (p : ℂ)) * Complex.log ((x + (p : ℂ) * n) / x)‖ +
        ‖(1 / (p : ℂ)) * Complex.log ((x + (p : ℂ) * n) / x)‖ := by
    simpa [sub_add_cancel] using
      norm_add_le ((∑ j ∈ Finset.range n, (1 : ℂ) / (x + (p : ℂ) * j)) -
        (1 / (p : ℂ)) * Complex.log ((x + (p : ℂ) * n) / x))
        ((1 / (p : ℂ)) * Complex.log ((x + (p : ℂ) * n) / x))
  have htail : ∑ j ∈ Finset.range n, p / ‖x + (p : ℂ) * j‖ ^ 2 < 2 / p := by
    have hterm : ∀ j ∈ Finset.range n,
        p / ‖x + (p : ℂ) * j‖ ^ 2 < (1 / p) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
      intro j _
      have hre_gt : p * ((j + 1 : ℕ) : ℝ) < (x + (p : ℂ) * j).re := by
        simp only [add_re, mul_re, ofReal_re, ofReal_im, natCast_re, natCast_im, mul_zero,
          sub_zero, Nat.cast_add, Nat.cast_one]
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hnorm_gt : p * ((j + 1 : ℕ) : ℝ) < ‖x + (p : ℂ) * j‖ :=
        lt_of_lt_of_le hre_gt (Complex.re_le_norm _)
      have hpos_j : 0 < p * ((j + 1 : ℕ) : ℝ) := by positivity
      have hsq_gt : p ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 < ‖x + (p : ℂ) * j‖ ^ 2 := by nlinarith
      calc p / ‖x + (p : ℂ) * j‖ ^ 2
          < p / (p ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2) :=
            div_lt_div_of_pos_left hp_pos (by positivity) hsq_gt
        _ = (1 / p) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by field_simp [hp_pos.ne']
    have hsum_lt : ∑ j ∈ Finset.range n, p / ‖x + (p : ℂ) * j‖ ^ 2 <
        (1 / p) * ∑ j ∈ Finset.range n, 1 / ((j + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hterm
    have hzeta_le : ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
      have hsub : ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 =
          ∑ k ∈ Finset.Ico 1 (n + 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.sum_Ico_eq_sum_range]; simp [add_comm]
      rw [hsub, ← hasSum_zeta_two.tsum_eq]
      exact hasSum_zeta_two.summable.sum_le_tsum (Finset.Ico 1 (n + 1)) (fun k _ ↦ by positivity)
    have hpi_lt : Real.pi ^ 2 / 6 < 2 := by
      have hpi_d2 : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      nlinarith
    calc ∑ j ∈ Finset.range n, p / ‖x + (p : ℂ) * j‖ ^ 2
        < (1 / p) * ∑ j ∈ Finset.range n, 1 / ((j + 1 : ℕ) : ℝ) ^ 2 := hsum_lt
      _ ≤ (1 / p) * (Real.pi ^ 2 / 6) := by gcongr
      _ < (1 / p) * 2 := by gcongr
      _ = 2 / p := by ring
  have hlog_norm : ‖(1 / (p : ℂ)) * Complex.log ((x + (p : ℂ) * n) / x)‖ <
      (1 / p) * ‖Complex.log (x + (p : ℂ) * n)‖ := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hp_pos.le]
    have hpn_pos : 0 < p * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      nlinarith
    rw [show (x + (p : ℂ) * (n : ℂ)) = x + ((p * (n : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact mul_lt_mul_of_pos_left (norm_log_div_lt_norm_log hx hpn_pos) (one_div_pos.mpr hp_pos)
  have hlog_gt_two : 2 < ‖Complex.log (x + (p : ℂ) * n)‖ := by
    have hre_gt : 10 < (x + (p : ℂ) * n).re := by
      simp only [add_re, mul_re, ofReal_re, ofReal_im, natCast_re, natCast_im, mul_zero, sub_zero]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hlog_re : 2 < (Complex.log (x + (p : ℂ) * n)).re := by
      rw [Complex.log_re]
      linarith [real_log_ten_gt_two, Real.log_lt_log (by norm_num)
        (lt_of_lt_of_le hre_gt (Complex.re_le_norm _))]
    exact lt_of_lt_of_le hlog_re (Complex.re_le_norm _)
  have h2_div : 2 / p < (1 / p) * ‖Complex.log (x + (p : ℂ) * n)‖ := by
    rw [show 2 / p = (1 / p) * 2 by ring]
    exact mul_lt_mul_of_pos_left hlog_gt_two (one_div_pos.mpr hp_pos)
  have hsum_eq : (1 / p) * ‖Complex.log (x + (p : ℂ) * n)‖ +
      (1 / p) * ‖Complex.log (x + (p : ℂ) * n)‖ = (2 / p) * ‖Complex.log (x + (p : ℂ) * n)‖ := by
    ring
  linarith

/-- Third harmonic estimate in Lemma 5.4 (eq. (5.5)). -/
theorem sum_inv_cube_lt {x p : ℝ} (hx : 10 < x) (hp1 : 1 ≤ p) (hp6 : p ≤ 6) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, (1 : ℝ) / (x + p * j) ^ 3 < 10 / (p * x ^ 2) := by
  have hp_pos : 0 < p := by linarith
  have hx_pos : 0 < x := by linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, mul_zero, add_zero]
  have h0 : (1 : ℝ) / x ^ 3 < 1 / (p * x ^ 2) :=
    div_lt_div_of_pos_left zero_lt_one (by positivity) (by nlinarith)
  have htail : ∑ k ∈ Finset.range m, (1 : ℝ) / (x + p * ((k + 1 : ℕ) : ℝ)) ^ 3 ≤
      (1 / (2 * p)) * (1 / x ^ 2) := by
    have hterm : ∀ k ∈ Finset.range m,
        (1 : ℝ) / (x + p * ((k + 1 : ℕ) : ℝ)) ^ 3 ≤
          (1 / (2 * p)) * ((1 : ℝ) / (x + p * k) ^ 2 -
            (1 : ℝ) / (x + p * ((k + 1 : ℕ) : ℝ)) ^ 2) := by
      intro k _; set a := x + p * (k : ℝ); set b := x + p * ((k + 1 : ℕ) : ℝ)
      have ha_pos : 0 < a := by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hb_eq : b = a + p := by dsimp [a, b]; push_cast; ring
      have hb_pos : 0 < b := by linarith
      have hid : (1 / (2 * p)) * (1 / a ^ 2 - 1 / b ^ 2) - 1 / b ^ 3 =
          ((b - a) * (b + a) * b - 2 * p * a ^ 2) / (2 * p * a ^ 2 * b ^ 3) := by
        field_simp [hp_pos.ne', ha_pos.ne', hb_pos.ne']; ring
      have hnum : 0 ≤ (b - a) * (b + a) * b - 2 * p * a ^ 2 := by rw [hb_eq]; ring_nf; nlinarith
      have hsub : 0 ≤ (1 / (2 * p)) * (1 / a ^ 2 - 1 / b ^ 2) - 1 / b ^ 3 := by
        rw [hid]; exact div_nonneg hnum (by positivity)
      linarith
    calc ∑ k ∈ Finset.range m, (1 : ℝ) / (x + p * ((k + 1 : ℕ) : ℝ)) ^ 3
        ≤ ∑ k ∈ Finset.range m, (1 / (2 * p)) *
            ((1 : ℝ) / (x + p * k) ^ 2 - (1 : ℝ) / (x + p * ((k + 1 : ℕ) : ℝ)) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (1 / (2 * p)) * ((1 : ℝ) / x ^ 2 - (1 : ℝ) / (x + p * m) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ (1 : ℝ) / (x + p * k) ^ 2)]; simp
      _ ≤ (1 / (2 * p)) * (1 / x ^ 2) := by
          have : 0 ≤ (1 : ℝ) / (x + p * m) ^ 2 := by positivity
          nlinarith [one_div_pos.mpr (show 0 < 2 * p by linarith)]
  have hsum_bound : 1 / (p * x ^ 2) + (1 / (2 * p)) * (1 / x ^ 2) < 10 / (p * x ^ 2) := by
    rw [show 1 / (p * x ^ 2) + (1 / (2 * p)) * (1 / x ^ 2) = (3 / 2) / (p * x ^ 2) by ring]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  linarith

/-- Fourth harmonic estimate in Lemma 5.4 (eq. (5.6)). -/
theorem sum_inv_sq_lt {x p : ℝ} (hx : 10 < x) (hp1 : 1 ≤ p) (hp6 : p ≤ 6) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, (1 : ℝ) / (x + p * j) ^ 2 < 10 / (p * x) := by
  have hp_pos : 0 < p := by linarith
  have hx_pos : 0 < x := by linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, mul_zero, add_zero]
  have h0 : (1 : ℝ) / x ^ 2 < 1 / (p * x) :=
    div_lt_div_of_pos_left zero_lt_one (by positivity) (by nlinarith)
  have htail : ∑ k ∈ Finset.range m, (1 : ℝ) / (x + p * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
      (1 / p) * (1 / x) := by
    have hterm : ∀ k ∈ Finset.range m,
        (1 : ℝ) / (x + p * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
          (1 / p) * ((1 : ℝ) / (x + p * k) - (1 : ℝ) / (x + p * ((k + 1 : ℕ) : ℝ))) := by
      intro k _; set a := x + p * (k : ℝ); set b := x + p * ((k + 1 : ℕ) : ℝ)
      have ha_pos : 0 < a := by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hb_eq : b = a + p := by dsimp [a, b]; push_cast; ring
      have hb_pos : 0 < b := by linarith
      have hid : (1 / p) * (1 / a - 1 / b) - 1 / b ^ 2 =
          ((b - a) * b - p * a) / (p * a * b ^ 2) := by
        field_simp [hp_pos.ne', ha_pos.ne', hb_pos.ne']
      have hsub : 0 ≤ (1 / p) * (1 / a - 1 / b) - 1 / b ^ 2 := by
        rw [hid]; exact div_nonneg (by rw [hb_eq]; ring_nf; nlinarith) (by positivity)
      linarith
    calc ∑ k ∈ Finset.range m, (1 : ℝ) / (x + p * ((k + 1 : ℕ) : ℝ)) ^ 2
        ≤ ∑ k ∈ Finset.range m, (1 / p) *
            ((1 : ℝ) / (x + p * k) - (1 : ℝ) / (x + p * ((k + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (1 / p) * ((1 : ℝ) / x - (1 : ℝ) / (x + p * m)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ (1 : ℝ) / (x + p * k))]; simp
      _ ≤ (1 / p) * (1 / x) := by
          have : 0 ≤ (1 : ℝ) / (x + p * m) := by positivity
          nlinarith [one_div_pos.mpr hp_pos]
  have hsum_bound : 1 / (p * x) + (1 / p) * (1 / x) < 10 / (p * x) := by
    rw [show 1 / (p * x) + (1 / p) * (1 / x) = 2 / (p * x) by ring]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  linarith

/-- Fifth harmonic estimate in Lemma 5.4 (eq. (5.7)). -/
theorem sum_log_div_sq_lt {x p : ℝ} (hx : 10 < x) (hp1 : 1 ≤ p) (hp6 : p ≤ 6) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, Real.log (x + p * j) / (x + p * j) ^ 2 < 10 * Real.log x / (p * x) := by
  have hp_pos : 0 < p := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_gt : 2 < Real.log x := lt_trans real_log_ten_gt_two (Real.log_lt_log (by norm_num) hx)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, mul_zero, add_zero]
  have h0 : Real.log x / x ^ 2 < Real.log x / (p * x) :=
    div_lt_div_of_pos_left (by linarith) (by positivity) (by nlinarith)
  let g : ℝ → ℝ := fun u ↦ (1 + Real.log u) / u
  have htail : ∑ k ∈ Finset.range m,
      Real.log (x + p * ((k + 1 : ℕ) : ℝ)) / (x + p * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
        (2 / p) * g x := by
    have hterm : ∀ k ∈ Finset.range m,
        Real.log (x + p * ((k + 1 : ℕ) : ℝ)) / (x + p * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
          (2 / p) * (g (x + p * k) - g (x + p * ((k + 1 : ℕ) : ℝ))) := by
      intro k _; set a := x + p * (k : ℝ); set b := x + p * ((k + 1 : ℕ) : ℝ)
      have ha_gt : 10 < a := by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have ha_pos : 0 < a := by linarith
      have hb_eq : b = a + p := by dsimp [a, b]; push_cast; ring
      have hb_gt : 10 < b := by linarith
      have hb_pos : 0 < b := by linarith
      have hlogb_gt : 2 < Real.log b :=
        lt_trans real_log_ten_gt_two (Real.log_lt_log (by norm_num) hb_gt)
      have hlog_ba : Real.log (b / a) ≤ p / a := by
        have hle := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
        have hdiv : b / a - 1 = p / a := by rw [hb_eq, add_div, div_self ha_pos.ne']; ring
        linarith
      have hlog_sub : Real.log a = Real.log b - Real.log (b / a) := by
        rw [Real.log_div hb_pos.ne' ha_pos.ne']; ring
      have hg_diff : g a - g b =
          (p * (1 + Real.log b) - b * Real.log (b / a)) / (a * b) := by
        dsimp [g]; rw [hlog_sub, hb_eq]; field_simp [ha_pos.ne', hb_pos.ne']; ring
      have hblog : b * Real.log (b / a) ≤ p * (1 + p / a) := by
        calc b * Real.log (b / a) ≤ b * (p / a) := mul_le_mul_of_nonneg_left hlog_ba hb_pos.le
          _ = p * (1 + p / a) := by rw [hb_eq]; field_simp [ha_pos.ne']
      have hpa_lt : p / a < 1 := by rw [div_lt_one ha_pos]; linarith
      have hnum_ge : p * (Real.log b / 2) ≤ p * (1 + Real.log b) - b * Real.log (b / a) := by
        nlinarith
      have hab_lt : a * b < b ^ 2 := by nlinarith
      have hstep1 : (p / 2) * (Real.log b / b ^ 2) ≤ g a - g b := by
        calc (p / 2) * (Real.log b / b ^ 2) = p * (Real.log b / 2) / b ^ 2 := by ring
          _ ≤ p * (Real.log b / 2) / (a * b) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hab_lt.le
          _ ≤ (p * (1 + Real.log b) - b * Real.log (b / a)) / (a * b) :=
              div_le_div_of_nonneg_right hnum_ge (by positivity)
          _ = g a - g b := hg_diff.symm
      calc Real.log b / b ^ 2 = (2 / p) * ((p / 2) * (Real.log b / b ^ 2)) := by
            field_simp [hp_pos.ne']
        _ ≤ (2 / p) * (g a - g b) := mul_le_mul_of_nonneg_left hstep1 (by positivity)
    calc ∑ k ∈ Finset.range m,
          Real.log (x + p * ((k + 1 : ℕ) : ℝ)) / (x + p * ((k + 1 : ℕ) : ℝ)) ^ 2
        ≤ ∑ k ∈ Finset.range m, (2 / p) * (g (x + p * k) - g (x + p * ((k + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (2 / p) * (g x - g (x + p * m)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ g (x + p * k))]; simp
      _ ≤ (2 / p) * g x := by
          have hgm_pos : 0 ≤ g (x + p * m) := by
            dsimp [g]; have hm_gt : 10 < x + p * m := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
            have hlog_pos : 0 < Real.log (x + p * m) := Real.log_pos (by linarith)
            positivity
          nlinarith [show (0 : ℝ) < 2 / p by positivity]
  have hgx_lt : (2 / p) * g x < 4 * Real.log x / (p * x) := by
    dsimp [g]; rw [show (2 / p) * ((1 + Real.log x) / x) = (2 + 2 * Real.log x) / (p * x) by ring]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have htotal : Real.log x / (p * x) + 4 * Real.log x / (p * x) < 10 * Real.log x / (p * x) := by
    rw [show Real.log x / (p * x) + 4 * Real.log x / (p * x) = 5 * Real.log x / (p * x) by ring]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  linarith

end Papers.arxiv_2312_05414

end
