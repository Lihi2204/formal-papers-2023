module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradovic, Nikola Tuneski, "On the
   difference of initial logarithmic coefficients for the class of univalent functions",
   arXiv:2311.16178, https://arxiv.org/abs/2311.16178v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact

/-!
# Compact-Domain Real Optimizations for Initial Logarithmic Coefficient Differences

This module formalizes the two two-variable compact-domain real optimization problems from
Section 2 of Milutin Obradović and Nikola Tuneski, *"On the difference of initial logarithmic
coefficients for the class of univalent functions"*, `arXiv:2311.16178v1`, proved under standard
Lean axioms:

1. Maximization of $\Phi(u, v) = \frac{1}{\sqrt{5}}\sqrt{1 - u^2 - 3v^2} + \frac{1}{6}u^3$ over
   $\Omega = \{(u, v) \in \mathbb{R}^2 : 0 \le u \le 1,\;
   0 \le v \le \frac{1}{\sqrt{3}}\sqrt{1 - u^2}\}$, establishing compactness, radicand
   nonnegativity, absence of interior critical points via $\Phi'_v(u, v) = 0 \iff v = 0$, the
   exact boundary bounds on all three boundary arcs of $\Omega$, global attainment of the maximum
   $1 / \sqrt{5}$ at $(0, 0)$, and strict uniqueness at $(0, 0)$.
2. Maximization of
   $\Psi(s, t) = \frac{1}{\sqrt{7}}\sqrt{1 - s - 3t} + \frac{1}{2}t + \frac{1}{12}s^2$ over
   $\{(s, t) \in \mathbb{R}^2 : 0 \le s \le 1,\; 0 \le t \le \frac{1}{3}(1 - s)\}$, establishing
   compactness, radicand nonnegativity, global attainment of the maximum $1 / \sqrt{7}$ at $(0, 0)$,
   and strict uniqueness at $(0, 0)$.

## Main declarations

- `Papers.arxiv_2311_16178.phiFun`, `Papers.arxiv_2311_16178.phiDomain`,
  `Papers.arxiv_2311_16178.isCompact_phiDomain`: the first auxiliary majorant $\Phi$ and its
  compact domain $\Omega$.
- `Papers.arxiv_2311_16178.hasDerivAt_phiFun_snd`,
  `Papers.arxiv_2311_16178.deriv_phiFun_snd_eq_zero_iff`,
  `Papers.arxiv_2311_16178.deriv_phiFun_snd_ne_zero_of_pos`: partial-derivative analysis in $v$.
- `Papers.arxiv_2311_16178.phiFun_fst_zero_le`, `Papers.arxiv_2311_16178.phiFun_zero_snd_le`,
  `Papers.arxiv_2311_16178.phiFun_upper_edge`, `Papers.arxiv_2311_16178.phiFun_upper_edge_le`,
  `Papers.arxiv_2311_16178.phiFun_le_one_div_sqrt_five`,
  `Papers.arxiv_2311_16178.isMaxOn_phiFun_phiDomain`,
  `Papers.arxiv_2311_16178.phiFun_eq_one_div_sqrt_five_iff`: boundary estimates, global maximum
  $1 / \sqrt{5}$ of $\Phi$ on $\Omega$, and uniqueness at $(0, 0)$.
- `Papers.arxiv_2311_16178.psiFun`, `Papers.arxiv_2311_16178.psiDomain`,
  `Papers.arxiv_2311_16178.isCompact_psiDomain`,
  `Papers.arxiv_2311_16178.psiFun_le_one_div_sqrt_seven`,
  `Papers.arxiv_2311_16178.isMaxOn_psiFun_psiDomain`,
  `Papers.arxiv_2311_16178.psiFun_eq_one_div_sqrt_seven_iff`: the second auxiliary majorant
  $\Psi$, its compact domain, global maximum $1 / \sqrt{7}$, and uniqueness at $(0, 0)$.

## Source correspondence

- `main.tex`, lines 284–289: $\Phi(u, v)$ and $\Omega$
  (`phiFun`, `phiDomain`).
- `main.tex`, lines 292–297: $\Phi'_v(u, v) = 0 \iff v = 0$
  (`hasDerivAt_phiFun_snd`, `deriv_phiFun_snd_eq_zero_iff`, `deriv_phiFun_snd_ne_zero_of_pos`).
- `main.tex`, lines 298–305: boundary bounds and maximum
  $1 / \sqrt{5}$ on $\Omega$ (`phiFun_fst_zero_le`, `phiFun_zero_snd_le`, `phiFun_upper_edge`,
  `phiFun_upper_edge_le`, `phiFun_le_one_div_sqrt_five`, `isMaxOn_phiFun_phiDomain`,
  `phiFun_eq_one_div_sqrt_five_iff`).
- `main.tex`, lines 341–346: $\Psi(s, t)$ and its maximum
  $1 / \sqrt{7}$ at $s = t = 0$ (`psiFun`, `psiDomain`, `psiFun_le_one_div_sqrt_seven`,
  `isMaxOn_psiFun_psiDomain`, `psiFun_eq_one_div_sqrt_seven_iff`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_16178

/-! ### First auxiliary majorant `phiFun` and compact domain `phiDomain` -/

/-- The first two-variable auxiliary majorant
$\Phi(u, v) = \frac{1}{\sqrt{5}}\sqrt{1 - u^2 - 3v^2} + \frac{1}{6}u^3$. -/
noncomputable def phiFun (u v : ℝ) : ℝ :=
  (1 / Real.sqrt 5) * Real.sqrt (1 - u ^ 2 - 3 * v ^ 2) + (1 / 6) * u ^ 3

theorem phiFun_def :
    phiFun = fun u v : ℝ ↦
      (1 / Real.sqrt 5) * Real.sqrt (1 - u ^ 2 - 3 * v ^ 2) + (1 / 6) * u ^ 3 := by rfl

@[simp, grind =]
theorem phiFun_apply (u v : ℝ) :
    phiFun u v = (1 / Real.sqrt 5) * Real.sqrt (1 - u ^ 2 - 3 * v ^ 2) + (1 / 6) * u ^ 3 := by
  rfl

/-- The compact semi-elliptical parameter domain
$\Omega = \{(u, v) \in \mathbb{R}^2 :
  0 \le u \le 1,\; 0 \le v \le \frac{1}{\sqrt{3}}\sqrt{1 - u^2}\}$. -/
def phiDomain : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (1 / Real.sqrt 3) * Real.sqrt (1 - p.1 ^ 2)}

theorem phiDomain_def :
    phiDomain = {p : ℝ × ℝ |
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (1 / Real.sqrt 3) * Real.sqrt (1 - p.1 ^ 2)} := by
  rfl

@[simp, grind =]
theorem mem_phiDomain_iff {p : ℝ × ℝ} :
    p ∈ phiDomain ↔
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (1 / Real.sqrt 3) * Real.sqrt (1 - p.1 ^ 2) :=
  Iff.rfl

/-- On `phiDomain`, the upper-boundary radicand $1 - u^2$ is nonnegative. -/
theorem one_sub_sq_nonneg_of_mem_phiDomain {p : ℝ × ℝ} (hp : p ∈ phiDomain) :
    0 ≤ 1 - p.1 ^ 2 := by
  rcases mem_phiDomain_iff.mp hp with ⟨hu0, hu1, -, -⟩
  nlinarith

/-- On `phiDomain`, the radicand $1 - u^2 - 3v^2$ of `phiFun` is nonnegative. -/
theorem radicand_nonneg_of_mem_phiDomain {p : ℝ × ℝ} (hp : p ∈ phiDomain) :
    0 ≤ 1 - p.1 ^ 2 - 3 * p.2 ^ 2 := by
  have hu_rad : 0 ≤ 1 - p.1 ^ 2 := one_sub_sq_nonneg_of_mem_phiDomain hp
  rcases mem_phiDomain_iff.mp hp with ⟨-, -, hv0, hv1⟩
  have hsq : p.2 ^ 2 ≤ ((1 / Real.sqrt 3) * Real.sqrt (1 - p.1 ^ 2)) ^ 2 :=
    pow_le_pow_left₀ hv0 hv1 2
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt hu_rad] at hsq
  linarith

/-- The origin $(0, 0)$ belongs to `phiDomain`. -/
theorem zero_zero_mem_phiDomain : ((0 : ℝ), (0 : ℝ)) ∈ phiDomain := by
  simp only [mem_phiDomain_iff]
  exact ⟨le_rfl, zero_le_one, le_rfl, by positivity⟩

/-- The parameter domain `phiDomain` is compact in $\mathbb{R}^2$. -/
theorem isCompact_phiDomain : IsCompact phiDomain := by
  have hbox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd (continuous_const.mul
            (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2)))))))
  · intro p hp
    rcases mem_phiDomain_iff.mp hp with ⟨hu0, hu1, hv0, hv1⟩
    refine ⟨⟨hu0, hu1⟩, ⟨hv0, hv1.trans ?_⟩⟩
    have hsqrt1 : Real.sqrt (1 - p.1 ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have hsqrt3 : 1 ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hdiv : 1 / Real.sqrt 3 ≤ 1 := div_le_one_of_le₀ hsqrt3 (by positivity)
    nlinarith [Real.sqrt_nonneg (1 - p.1 ^ 2), Real.sqrt_nonneg 3]

/-! ### Partial-derivative analysis in the second variable -/

/-- Whenever $1 - u^2 - 3v^2 > 0$, the partial derivative of `phiFun` with respect to its second
argument at $v$ equals $-3v / (\sqrt{5}\sqrt{1 - u^2 - 3v^2})$. -/
theorem hasDerivAt_phiFun_snd {u v : ℝ} (hpos : 0 < 1 - u ^ 2 - 3 * v ^ 2) :
    HasDerivAt (fun w ↦ phiFun u w)
      (-3 * v / (Real.sqrt 5 * Real.sqrt (1 - u ^ 2 - 3 * v ^ 2))) v := by
  have hinner : HasDerivAt (fun w : ℝ ↦ 1 - u ^ 2 - 3 * w ^ 2) (-(3 * (2 * v ^ 1))) v :=
    ((hasDerivAt_pow 2 v).const_mul 3).const_sub (1 - u ^ 2)
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp v hinner
  have hfull := (hsqrt.const_mul (1 / Real.sqrt 5)).add_const ((1 / 6) * u ^ 3)
  have hfun : (fun w ↦ phiFun u w) =
      fun w ↦ (1 / Real.sqrt 5) * Real.sqrt (1 - u ^ 2 - 3 * w ^ 2) + (1 / 6) * u ^ 3 := by
    ext w; simp
  dsimp only [Function.comp_def] at hfull
  rw [hfun]
  exact hfull.congr_deriv (by field_simp)

/-- On the open region $1 - u^2 - 3v^2 > 0$, the partial derivative of `phiFun` in its second
variable vanishes if and only if $v = 0$. -/
theorem deriv_phiFun_snd_eq_zero_iff {u v : ℝ} (hpos : 0 < 1 - u ^ 2 - 3 * v ^ 2) :
    deriv (fun w ↦ phiFun u w) v = 0 ↔ v = 0 := by
  rw [(hasDerivAt_phiFun_snd hpos).deriv, div_eq_zero_iff]
  have hdenom_pos : 0 < Real.sqrt 5 * Real.sqrt (1 - u ^ 2 - 3 * v ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr hpos)
  constructor
  · rintro (hnum | hden)
    · linarith
    · exact absurd hden hdenom_pos.ne'
  · intro hv; left; simp [hv]

/-- At every point with $v > 0$ and $1 - u^2 - 3v^2 > 0$, the partial derivative of `phiFun` in
its second variable is nonzero, ruling out interior critical points of `phiFun` on `phiDomain`. -/
theorem deriv_phiFun_snd_ne_zero_of_pos {u v : ℝ} (hv : 0 < v)
    (hpos : 0 < 1 - u ^ 2 - 3 * v ^ 2) :
    deriv (fun w ↦ phiFun u w) v ≠ 0 :=
  mt (deriv_phiFun_snd_eq_zero_iff hpos).mp hv.ne'

/-! ### Exact boundary evaluations and sharp upper bounds for `phiFun` -/

/-- At $(0, 0)$, the majorant `phiFun` takes the value $1 / \sqrt{5}$. -/
theorem phiFun_zero_zero : phiFun 0 0 = 1 / Real.sqrt 5 := by
  simp [phiFun_apply]

private lemma two_mul_sqrt_five_lt_six : 2 * Real.sqrt 5 < 6 := by
  have hsq : (2 * Real.sqrt 5) ^ 2 < 6 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma phiFun_fst_zero_gap_identity {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    6 * Real.sqrt 5 * (1 + Real.sqrt (1 - u ^ 2)) * (1 / Real.sqrt 5 - phiFun u 0) =
      u ^ 2 * (6 - Real.sqrt 5 * (1 + Real.sqrt (1 - u ^ 2)) * u) := by
  have hsq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith)
  have hsqrt5_ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [phiFun_apply]
  have hsimp : 1 - u ^ 2 - 3 * (0 : ℝ) ^ 2 = 1 - u ^ 2 := by ring
  rw [hsimp]
  calc
    6 * Real.sqrt 5 * (1 + Real.sqrt (1 - u ^ 2)) *
        (1 / Real.sqrt 5 - ((1 / Real.sqrt 5) * Real.sqrt (1 - u ^ 2) + 1 / 6 * u ^ 3))
      = 6 * (Real.sqrt 5 * (1 / Real.sqrt 5)) * (1 - Real.sqrt (1 - u ^ 2) ^ 2) -
          Real.sqrt 5 * (1 + Real.sqrt (1 - u ^ 2)) * u ^ 3 := by ring
    _ = 6 * 1 * (1 - (1 - u ^ 2)) - Real.sqrt 5 * (1 + Real.sqrt (1 - u ^ 2)) * u ^ 3 := by
        rw [mul_one_div_cancel hsqrt5_ne, hsq]
    _ = u ^ 2 * (6 - Real.sqrt 5 * (1 + Real.sqrt (1 - u ^ 2)) * u) := by ring

private lemma phiFun_fst_zero_factor_pos {u : ℝ} (hu1 : u ≤ 1) :
    0 < 6 - Real.sqrt 5 * (1 + Real.sqrt (1 - u ^ 2)) * u := by
  have hs_le : Real.sqrt (1 - u ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hs_nonneg : 0 ≤ Real.sqrt (1 - u ^ 2) := Real.sqrt_nonneg _
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 5 * (1 + Real.sqrt (1 - u ^ 2)) := by positivity
  nlinarith [two_mul_sqrt_five_lt_six]

/-- Along the bottom edge $v = 0$ with $0 \le u \le 1$, `phiFun u 0` is at most $1 / \sqrt{5}$. -/
theorem phiFun_fst_zero_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    phiFun u 0 ≤ 1 / Real.sqrt 5 := by
  have hid := phiFun_fst_zero_gap_identity hu0 hu1
  have hfac := phiFun_fst_zero_factor_pos hu1
  have hlhs_pos : 0 < 6 * Real.sqrt 5 * (1 + Real.sqrt (1 - u ^ 2)) := by
    have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hs_nonneg : 0 ≤ Real.sqrt (1 - u ^ 2) := Real.sqrt_nonneg _
    positivity
  have hrhs_nonneg : 0 ≤ u ^ 2 * (6 - Real.sqrt 5 * (1 + Real.sqrt (1 - u ^ 2)) * u) :=
    mul_nonneg (sq_nonneg u) hfac.le
  rw [← hid] at hrhs_nonneg
  linarith [nonneg_of_mul_nonneg_right hrhs_nonneg hlhs_pos]

/-- Along the bottom edge $v = 0$ with $0 \le u \le 1$, `phiFun u 0` attains $1 / \sqrt{5}$ if and
only if $u = 0$. -/
theorem phiFun_fst_zero_eq_iff {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    phiFun u 0 = 1 / Real.sqrt 5 ↔ u = 0 := by
  constructor
  · intro heq
    have hid := phiFun_fst_zero_gap_identity hu0 hu1
    rw [heq, sub_self, mul_zero] at hid
    rcases mul_eq_zero.mp hid.symm with hu2 | hzero
    · exact sq_eq_zero_iff.mp hu2
    · exact absurd hzero (phiFun_fst_zero_factor_pos hu1).ne'
  · rintro rfl; exact phiFun_zero_zero

/-- Along the left vertical edge $u = 0$ with $0 \le v \le 1 / \sqrt{3}$, `phiFun 0 v` is at most
$1 / \sqrt{5}$. -/
theorem phiFun_zero_snd_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / Real.sqrt 3) :
    phiFun 0 v ≤ 1 / Real.sqrt 5 := by
  have hv_sq : v ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := pow_le_pow_left₀ hv0 hv1 2
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hv_sq
  have hsqrt_sq : Real.sqrt (1 - 3 * v ^ 2) ^ 2 = 1 - 3 * v ^ 2 := Real.sq_sqrt (by linarith)
  have hsqrt_le : Real.sqrt (1 - 3 * v ^ 2) ≤ 1 := by
    nlinarith [sq_nonneg v, Real.sqrt_nonneg (1 - 3 * v ^ 2)]
  rw [phiFun_apply]
  have hsimp : 1 - (0 : ℝ) ^ 2 - 3 * v ^ 2 = 1 - 3 * v ^ 2 := by ring
  rw [hsimp]
  have hpos : 0 ≤ 1 / Real.sqrt 5 := by positivity
  nlinarith

/-- Along the upper curved boundary $v = \frac{1}{\sqrt{3}}\sqrt{1 - u^2}$ with $0 \le u \le 1$,
`phiFun` simplifies identically to $\frac{1}{6}u^3$. -/
theorem phiFun_upper_edge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    phiFun u ((1 / Real.sqrt 3) * Real.sqrt (1 - u ^ 2)) = (1 / 6) * u ^ 3 := by
  have hrad : 0 ≤ 1 - u ^ 2 := by nlinarith
  rw [phiFun_apply]
  have hzero : 1 - u ^ 2 - 3 * ((1 / Real.sqrt 3) * Real.sqrt (1 - u ^ 2)) ^ 2 = 0 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt hrad]; ring
  rw [hzero, Real.sqrt_zero, mul_zero, zero_add]

/-- Along the upper curved boundary $v = \frac{1}{\sqrt{3}}\sqrt{1 - u^2}$ with $0 \le u \le 1$,
`phiFun` is bounded above by $1 / 6$. -/
theorem phiFun_upper_edge_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    phiFun u ((1 / Real.sqrt 3) * Real.sqrt (1 - u ^ 2)) ≤ 1 / 6 := by
  rw [phiFun_upper_edge hu0 hu1]
  linarith [pow_le_pow_left₀ hu0 hu1 3]

/-! ### Monotonicity in $v$ and global maximum of `phiFun` on `phiDomain` -/

/-- For every $(u, v) \in \mathbb{R}^2$, `phiFun u v` is bounded above by its slice value
`phiFun u 0` along $v = 0$. -/
theorem phiFun_le_phiFun_zero {u v : ℝ} : phiFun u v ≤ phiFun u 0 := by
  rw [phiFun_apply, phiFun_apply]
  have hsqrt : Real.sqrt (1 - u ^ 2 - 3 * v ^ 2) ≤ Real.sqrt (1 - u ^ 2 - 3 * (0 : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  exact add_le_add_left (mul_le_mul_of_nonneg_left hsqrt (by positivity)) _

/-- On `phiDomain`, the majorant `phiFun` never exceeds $1 / \sqrt{5}$. -/
theorem phiFun_le_one_div_sqrt_five {p : ℝ × ℝ} (hp : p ∈ phiDomain) :
    phiFun p.1 p.2 ≤ 1 / Real.sqrt 5 := by
  rcases mem_phiDomain_iff.mp hp with ⟨hu0, hu1, -, -⟩
  exact phiFun_le_phiFun_zero.trans (phiFun_fst_zero_le hu0 hu1)

/-- The majorant `phiFun` attains its global maximum over `phiDomain` at $(0, 0)$. -/
theorem isMaxOn_phiFun_phiDomain :
    IsMaxOn (Function.uncurry phiFun) phiDomain (0, 0) := by
  rw [isMaxOn_iff]
  intro p hp
  change phiFun p.1 p.2 ≤ phiFun 0 0
  rw [phiFun_zero_zero]
  exact phiFun_le_one_div_sqrt_five hp

/-- On `phiDomain`, `phiFun` equals its maximum value $1 / \sqrt{5}$ if and only if $p = (0, 0)$. -/
theorem phiFun_eq_one_div_sqrt_five_iff {p : ℝ × ℝ} (hp : p ∈ phiDomain) :
    phiFun p.1 p.2 = 1 / Real.sqrt 5 ↔ p = (0, 0) := by
  rcases p with ⟨u, v⟩
  constructor
  · intro heq
    have hrad : 0 ≤ 1 - u ^ 2 - 3 * v ^ 2 := radicand_nonneg_of_mem_phiDomain hp
    rcases mem_phiDomain_iff.mp hp with ⟨hu0, hu1, -, -⟩
    have hu_eq0 : phiFun u 0 = 1 / Real.sqrt 5 :=
      le_antisymm (phiFun_fst_zero_le hu0 hu1) (heq ▸ phiFun_le_phiFun_zero)
    have hu : u = 0 := (phiFun_fst_zero_eq_iff hu0 hu1).mp hu_eq0
    subst hu
    simp only [phiFun_apply] at heq
    have hpos : 0 < 1 / Real.sqrt 5 := by positivity
    have hmul : (1 / Real.sqrt 5) * Real.sqrt (1 - 0 ^ 2 - 3 * v ^ 2) = (1 / Real.sqrt 5) * 1 := by
      linarith [show (1 / 6 : ℝ) * 0 ^ 3 = 0 by norm_num]
    have hsqrt_eq : Real.sqrt (1 - 0 ^ 2 - 3 * v ^ 2) = 1 := mul_left_cancel₀ hpos.ne' hmul
    have hsq : Real.sqrt (1 - 0 ^ 2 - 3 * v ^ 2) ^ 2 = 1 ^ 2 := by rw [hsqrt_eq]
    rw [Real.sq_sqrt hrad] at hsq
    exact Prod.ext rfl (by nlinarith)
  · rintro ⟨rfl, rfl⟩; exact phiFun_zero_zero

/-! ### Second auxiliary majorant `psiFun` and compact domain `psiDomain` -/

/-- The second two-variable auxiliary majorant
$\Psi(s, t) = \frac{1}{\sqrt{7}}\sqrt{1 - s - 3t} + \frac{1}{2}t + \frac{1}{12}s^2$. -/
noncomputable def psiFun (s t : ℝ) : ℝ :=
  (1 / Real.sqrt 7) * Real.sqrt (1 - s - 3 * t) + (1 / 2) * t + (1 / 12) * s ^ 2

theorem psiFun_def :
    psiFun = fun s t : ℝ ↦
      (1 / Real.sqrt 7) * Real.sqrt (1 - s - 3 * t) + (1 / 2) * t + (1 / 12) * s ^ 2 := by rfl

@[simp, grind =]
theorem psiFun_apply (s t : ℝ) :
    psiFun s t =
      (1 / Real.sqrt 7) * Real.sqrt (1 - s - 3 * t) + (1 / 2) * t + (1 / 12) * s ^ 2 := by rfl

/-- The compact triangular parameter domain
$\{(s, t) \in \mathbb{R}^2 : 0 \le s \le 1,\; 0 \le t \le \frac{1}{3}(1 - s)\}$. -/
def psiDomain : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (1 / 3) * (1 - p.1)}

theorem psiDomain_def :
    psiDomain = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (1 / 3) * (1 - p.1)} := by
  rfl

@[simp, grind =]
theorem mem_psiDomain_iff {p : ℝ × ℝ} :
    p ∈ psiDomain ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (1 / 3) * (1 - p.1) :=
  Iff.rfl

/-- On `psiDomain`, the radicand $1 - s - 3t$ of `psiFun` is nonnegative. -/
theorem radicand_nonneg_of_mem_psiDomain {p : ℝ × ℝ} (hp : p ∈ psiDomain) :
    0 ≤ 1 - p.1 - 3 * p.2 := by
  rcases mem_psiDomain_iff.mp hp with ⟨-, -, -, ht1⟩
  linarith

/-- The origin $(0, 0)$ belongs to `psiDomain`. -/
theorem zero_zero_mem_psiDomain : ((0 : ℝ), (0 : ℝ)) ∈ psiDomain := by
  simp only [mem_psiDomain_iff]; norm_num

/-- The triangular parameter domain `psiDomain` is compact in $\mathbb{R}^2$. -/
theorem isCompact_psiDomain : IsCompact psiDomain := by
  have hbox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd
            (continuous_const.mul (continuous_const.sub continuous_fst)))))
  · intro p hp
    rcases mem_psiDomain_iff.mp hp with ⟨hs0, hs1, ht0, ht1⟩
    exact ⟨⟨hs0, hs1⟩, ⟨ht0, by linarith⟩⟩

/-- At $(0, 0)$, the majorant `psiFun` takes the value $1 / \sqrt{7}$. -/
theorem psiFun_zero_zero : psiFun 0 0 = 1 / Real.sqrt 7 := by
  simp [psiFun_apply]

/-! ### Global maximum and strict uniqueness for `psiFun` on `psiDomain` -/

private lemma sqrt_seven_lt_three : Real.sqrt 7 < 3 := by
  have hsq : Real.sqrt 7 ^ 2 < 3 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]; norm_num
  nlinarith [Real.sqrt_nonneg 7]

private lemma psiFun_gap_decomposition {p : ℝ × ℝ} (hp : p ∈ psiDomain) :
    1 / Real.sqrt 7 - psiFun p.1 p.2 =
      (1 - Real.sqrt (1 - p.1 - 3 * p.2)) *
        (1 / Real.sqrt 7 - (1 + Real.sqrt (1 - p.1 - 3 * p.2)) / 6) +
      p.1 * (2 - p.1) / 12 := by
  set r := Real.sqrt (1 - p.1 - 3 * p.2)
  have hr_sq : r ^ 2 = 1 - p.1 - 3 * p.2 := Real.sq_sqrt (radicand_nonneg_of_mem_psiDomain hp)
  rw [psiFun_apply]
  change 1 / Real.sqrt 7 - ((1 / Real.sqrt 7) * r + (1 / 2) * p.2 + (1 / 12) * p.1 ^ 2) =
    (1 - r) * (1 / Real.sqrt 7 - (1 + r) / 6) + p.1 * (2 - p.1) / 12
  have ht_eq : p.2 = (1 - p.1 - r ^ 2) / 3 := by linarith
  rw [ht_eq]; ring

private lemma psiFun_rad_factor_pos {p : ℝ × ℝ} (hp : p ∈ psiDomain) :
    0 < 1 / Real.sqrt 7 - (1 + Real.sqrt (1 - p.1 - 3 * p.2)) / 6 := by
  rcases mem_psiDomain_iff.mp hp with ⟨hs0, -, ht0, -⟩
  have hr_le : Real.sqrt (1 - p.1 - 3 * p.2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hinv : 1 / 3 < 1 / Real.sqrt 7 :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num)) sqrt_seven_lt_three
  linarith

/-- On `psiDomain`, the majorant `psiFun` never exceeds $1 / \sqrt{7}$. -/
theorem psiFun_le_one_div_sqrt_seven {p : ℝ × ℝ} (hp : p ∈ psiDomain) :
    psiFun p.1 p.2 ≤ 1 / Real.sqrt 7 := by
  have hdecomp := psiFun_gap_decomposition hp
  have hfac := psiFun_rad_factor_pos hp
  rcases mem_psiDomain_iff.mp hp with ⟨hs0, hs1, ht0, -⟩
  have hr_le : Real.sqrt (1 - p.1 - 3 * p.2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hterm1 : 0 ≤ (1 - Real.sqrt (1 - p.1 - 3 * p.2)) *
      (1 / Real.sqrt 7 - (1 + Real.sqrt (1 - p.1 - 3 * p.2)) / 6) :=
    mul_nonneg (by linarith) hfac.le
  have hterm2 : 0 ≤ p.1 * (2 - p.1) / 12 := by
    have h2 : 0 ≤ 2 - p.1 := by linarith
    positivity
  linarith

/-- The majorant `psiFun` attains its global maximum over `psiDomain` at $(0, 0)$. -/
theorem isMaxOn_psiFun_psiDomain :
    IsMaxOn (Function.uncurry psiFun) psiDomain (0, 0) := by
  rw [isMaxOn_iff]
  intro p hp
  change psiFun p.1 p.2 ≤ psiFun 0 0
  rw [psiFun_zero_zero]
  exact psiFun_le_one_div_sqrt_seven hp

/-- On `psiDomain`, `psiFun` equals its maximum value $1 / \sqrt{7}$ if and only if $p = (0, 0)$. -/
theorem psiFun_eq_one_div_sqrt_seven_iff {p : ℝ × ℝ} (hp : p ∈ psiDomain) :
    psiFun p.1 p.2 = 1 / Real.sqrt 7 ↔ p = (0, 0) := by
  rcases p with ⟨s, t⟩
  constructor
  · intro heq
    have hdecomp := psiFun_gap_decomposition hp
    rw [heq, sub_self] at hdecomp
    have hfac := psiFun_rad_factor_pos hp
    have hrad : 0 ≤ 1 - s - 3 * t := radicand_nonneg_of_mem_psiDomain hp
    rcases mem_psiDomain_iff.mp hp with ⟨hs0, hs1, ht0, -⟩
    have hr_le : Real.sqrt (1 - s - 3 * t) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have hterm1_nonneg : 0 ≤ (1 - Real.sqrt (1 - s - 3 * t)) *
        (1 / Real.sqrt 7 - (1 + Real.sqrt (1 - s - 3 * t)) / 6) :=
      mul_nonneg (by linarith) hfac.le
    have hterm2_nonneg : 0 ≤ s * (2 - s) / 12 := by
      have h2 : 0 ≤ 2 - s := by linarith
      positivity
    have hterm2_zero : s * (2 - s) / 12 = 0 := by linarith
    have hterm1_zero : (1 - Real.sqrt (1 - s - 3 * t)) *
        (1 / Real.sqrt 7 - (1 + Real.sqrt (1 - s - 3 * t)) / 6) = 0 := by linarith
    have hs_eq : s = 0 := by nlinarith
    have hr_eq : Real.sqrt (1 - s - 3 * t) = 1 := by
      rcases mul_eq_zero.mp hterm1_zero with hr1 | hbad
      · linarith
      · exact absurd hbad hfac.ne'
    have hr_sq : Real.sqrt (1 - s - 3 * t) ^ 2 = 1 ^ 2 := by rw [hr_eq]
    rw [Real.sq_sqrt hrad] at hr_sq
    exact Prod.ext hs_eq (by linarith)
  · rintro ⟨rfl, rfl⟩; exact psiFun_zero_zero

end Papers.arxiv_2311_16178

end
