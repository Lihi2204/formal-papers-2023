module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.ContigIntervals
public import Papers.arxiv_2305_04378.PrelimBounds

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Bootstrap Percolation Exponents, Packed Strips, and Upper Bounds

Critical exponent definitions, algebraic properties, packed horizontal strip propagation, and
upper-bound theorems for threshold-$r$ cross-neighborhood bootstrap percolation under standard
Lean axioms:

1. **Critical exponents (`bootstrapMHat`, `bootstrapGamma`, `bootstrapBeta`)**: quadratic
   characterization of $\hat{m}$, monotonicity of $\beta(m) + m$,
   $O(1)$ large-$r$ asymptotics, and small-threshold values.
2. **Packed horizontal strips (`IsPackedBootstrapStrip`)**: deterministic spanning of $B_n$ in
   $(r + 1) n$ steps when $r \le \rho$, and independent strip probability bounds.
3. **Bootstrap upper bound**: high-probability spanning of $B_{n(p)}$
   at time $(r + 1) n(p)$ when $n \gg p^{-\gamma}$, and stochastic upper bounds $T \lesssim
   p^{-\gamma}$ and $T \lesssim t$ for $t \gg p^{-\gamma}$.

## Main declarations

- `Papers.arxiv_2305_04378.bootstrapMHatInt`,
  `Papers.arxiv_2305_04378.bootstrapMHat`,
  `Papers.arxiv_2305_04378.bootstrapGamma`,
  `Papers.arxiv_2305_04378.bootstrapBeta`,
  `Papers.arxiv_2305_04378.lemma_bp_lb_dec`,
  `Papers.arxiv_2305_04378.bootstrap_asymptotics_O_one`,
  `Papers.arxiv_2305_04378.table_bp_values`.
- `Papers.arxiv_2305_04378.IsPackedBootstrapStrip`,
  `Papers.arxiv_2305_04378.isBoxSpannedAt_of_isPackedBootstrapStrip`,
  `Papers.arxiv_2305_04378.lemma_bp_upper_isBoxSpannedAt`,
  `Papers.arxiv_2305_04378.stochLe_crossOriginHitTime_bootstrapZeroSet`,
  `Papers.arxiv_2305_04378.lemma_bp_upper_hitTime`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{thm-bp}` (lines 456–466): critical exponent formulas $\hat{m}$ and $\gamma_c$.
- `\label{sec-bp-upper}`, and `\label{table-bp}` (lines 884–988):
  packed strips, upper bound proof, $O(1)$ asymptotics, and Table 1 values.
- `\label{lemma-bp-lb-dec}` (lines 1254–1273): $\beta(m)$ and strict decrease of $\beta(m) + m$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics ENNReal Finset unitInterval

/-! ### 1. Critical exponents, asymptotics, and Table 1 -/

section BootstrapExponents

/-- Signed ceiling $\left\lceil \frac{\sqrt{9 + 8 r} - 5}{2} \right\rceil \in \mathbb{Z}$. -/
noncomputable def bootstrapMHatInt (r : ℕ) : ℤ := ⌈(Real.sqrt (9 + 8 * (r : ℝ)) - 5) / 2⌉
theorem bootstrapMHatInt_def (r : ℕ) :
    bootstrapMHatInt r = ⌈(Real.sqrt (9 + 8 * (r : ℝ)) - 5) / 2⌉ := by rfl

/-- Critical clump-size parameter $\hat{m}(r) \in \mathbb{N}$ for threshold-$r$ bootstrap
percolation. -/
noncomputable def bootstrapMHat (r : ℕ) : ℕ := (bootstrapMHatInt r).toNat
theorem bootstrapMHat_def (r : ℕ) : bootstrapMHat r = (bootstrapMHatInt r).toNat := by rfl

/-- Pure critical power $\gamma_c(r) = \frac{(\hat{m} + 1)(2 r - \hat{m})}{2(\hat{m} + 2)}$ for
threshold-$r$ bootstrap percolation. -/
noncomputable def bootstrapGamma (r : ℕ) : ℝ :=
  (((bootstrapMHat r : ℝ) + 1) * (2 * (r : ℝ) - (bootstrapMHat r : ℝ))) /
    (2 * ((bootstrapMHat r : ℝ) + 2))
theorem bootstrapGamma_def (r : ℕ) : bootstrapGamma r =
    (((bootstrapMHat r : ℝ) + 1) * (2 * (r : ℝ) - (bootstrapMHat r : ℝ))) /
      (2 * ((bootstrapMHat r : ℝ) + 2)) := by rfl

/-- Clump power exponent $\beta(m) = \gamma (m + 1) - \frac{m (2 r - m + 1)}{2}$ in the bootstrap
lower-bound induction. -/
noncomputable def bootstrapBeta (r m : ℕ) : ℝ :=
  bootstrapGamma r * ((m : ℝ) + 1) - (m : ℝ) * (2 * (r : ℝ) - (m : ℝ) + 1) / 2
theorem bootstrapBeta_def (r m : ℕ) : bootstrapBeta r m =
    bootstrapGamma r * ((m : ℝ) + 1) - (m : ℝ) * (2 * (r : ℝ) - (m : ℝ) + 1) / 2 := by rfl

theorem bootstrapMHatInt_nonneg {r : ℕ} (hr : 1 ≤ r) : 0 ≤ bootstrapMHatInt r := by
  rw [bootstrapMHatInt_def]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h16 : (4 : ℝ) < Real.sqrt (9 + 8 * (r : ℝ)) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hgt : (-1 : ℝ) < (Real.sqrt (9 + 8 * (r : ℝ)) - 5) / 2 := by linarith
  have hlt_int : (-1 : ℤ) < ⌈(Real.sqrt (9 + 8 * (r : ℝ)) - 5) / 2⌉ :=
    Int.lt_ceil.mpr (by simpa using hgt)
  omega

theorem natCast_bootstrapMHat_eq {r : ℕ} (hr : 1 ≤ r) :
    ((bootstrapMHat r : ℕ) : ℤ) = ⌈(Real.sqrt (9 + 8 * (r : ℝ)) - 5) / 2⌉ := by
  rw [bootstrapMHat_def, Int.toNat_of_nonneg (bootstrapMHatInt_nonneg hr), bootstrapMHatInt_def]

/-- Quadratic characterization of $\hat{m}(r)$: for $r \ge 1$, $m \le \hat{m}(r)$ if and only if
$-m^2 - 3 m + 2 r > 0$. -/
theorem le_bootstrapMHat_iff_quad_pos {r m : ℕ} (hr : 1 ≤ r) :
    m ≤ bootstrapMHat r ↔ 0 < -(m : ℝ) ^ 2 - 3 * (m : ℝ) + 2 * (r : ℝ) := by
  have hz : m ≤ bootstrapMHat r ↔ (m : ℤ) ≤ ⌈(Real.sqrt (9 + 8 * (r : ℝ)) - 5) / 2⌉ := by
    rw [← natCast_bootstrapMHat_eq hr, Int.ofNat_le]
  rw [hz, Int.le_ceil_iff]
  push_cast
  have hm_pos : (0 : ℝ) ≤ 2 * (m : ℝ) + 3 := by positivity
  have h98 : (0 : ℝ) ≤ 9 + 8 * (r : ℝ) := by positivity
  constructor
  · intro hlt
    have h1 : 2 * (m : ℝ) + 3 < Real.sqrt (9 + 8 * (r : ℝ)) := by linarith
    have hsq : (2 * (m : ℝ) + 3) ^ 2 < (Real.sqrt (9 + 8 * (r : ℝ))) ^ 2 :=
      pow_lt_pow_left₀ h1 hm_pos (by decide)
    rw [Real.sq_sqrt h98] at hsq
    linarith
  · intro hquad
    have hsq : (2 * (m : ℝ) + 3) ^ 2 < 9 + 8 * (r : ℝ) := by linarith
    have h1 : 2 * (m : ℝ) + 3 < Real.sqrt (9 + 8 * (r : ℝ)) := by
      rw [← Real.sqrt_sq hm_pos]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith

theorem bootstrapMHat_eq_of_quad_bounds {r m : ℕ} (hr : 1 ≤ r)
    (hpos : 0 < -(m : ℝ) ^ 2 - 3 * (m : ℝ) + 2 * (r : ℝ))
    (hnonpos : -(((m + 1 : ℕ) : ℝ)) ^ 2 - 3 * ((m + 1 : ℕ) : ℝ) + 2 * (r : ℝ) ≤ 0) :
    bootstrapMHat r = m := by
  have hle : m ≤ bootstrapMHat r := (le_bootstrapMHat_iff_quad_pos hr).mpr hpos
  have hnot : ¬ m + 1 ≤ bootstrapMHat r := fun h ↦
    not_lt_of_ge hnonpos ((le_bootstrapMHat_iff_quad_pos hr).mp h)
  omega

@[simp] theorem bootstrapMHat_zero : bootstrapMHat 0 = 0 := by
  rw [bootstrapMHat_def, bootstrapMHatInt_def]
  have h9 : Real.sqrt (9 + 8 * ((0 : ℕ) : ℝ)) = 3 := by
    rw [Nat.cast_zero, mul_zero, add_zero, show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h9]; norm_num

@[simp] theorem bootstrapMHat_one : bootstrapMHat 1 = 0 :=
  bootstrapMHat_eq_of_quad_bounds le_rfl (by norm_num) (by norm_num)

@[simp] theorem bootstrapMHat_two : bootstrapMHat 2 = 0 :=
  bootstrapMHat_eq_of_quad_bounds (by decide) (by norm_num) (by norm_num)

@[simp] theorem bootstrapMHat_three : bootstrapMHat 3 = 1 :=
  bootstrapMHat_eq_of_quad_bounds (by decide) (by norm_num) (by norm_num)

@[simp] theorem bootstrapGamma_one : bootstrapGamma 1 = 1 / 2 := by
  rw [bootstrapGamma_def, bootstrapMHat_one]; norm_num

@[simp] theorem bootstrapGamma_two : bootstrapGamma 2 = 1 := by
  rw [bootstrapGamma_def, bootstrapMHat_two]; norm_num

@[simp] theorem bootstrapGamma_three : bootstrapGamma 3 = 5 / 3 := by
  rw [bootstrapGamma_def, bootstrapMHat_three]; norm_num

theorem bootstrapMHat_lt_self {r : ℕ} (hr : 1 ≤ r) : bootstrapMHat r < r := by
  by_contra hge
  have hq := (le_bootstrapMHat_iff_quad_pos hr).mp (not_lt.mp hge)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  nlinarith

theorem bootstrapMHat_add_two_le {r : ℕ} (hr : 2 ≤ r) : bootstrapMHat r + 2 ≤ r := by
  by_contra hgt
  have hle : r - 1 ≤ bootstrapMHat r := by omega
  have hq := (le_bootstrapMHat_iff_quad_pos (by omega : 1 ≤ r)).mp hle
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  rw [hcast] at hq
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  nlinarith

theorem bootstrapGamma_pos {r : ℕ} (hr : 1 ≤ r) : 0 < bootstrapGamma r := by
  rw [bootstrapGamma_def]
  have hlt : (bootstrapMHat r : ℝ) < (r : ℝ) := by exact_mod_cast bootstrapMHat_lt_self hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  exact div_pos (mul_pos (by positivity) (by linarith)) (by positivity)

theorem sub_bootstrapGamma_pos_of_le_bootstrapMHat {r m : ℕ} (hr : 1 ≤ r)
    (hm : m ≤ bootstrapMHat r) :
    0 < (r : ℝ) - (m : ℝ) - bootstrapGamma r := by
  have hq := (le_bootstrapMHat_iff_quad_pos hr).mp (le_rfl : bootstrapMHat r ≤ bootstrapMHat r)
  have hm_le : (m : ℝ) ≤ (bootstrapMHat r : ℝ) := by exact_mod_cast hm
  have hden : (0 : ℝ) < 2 * ((bootstrapMHat r : ℝ) + 2) := by positivity
  have hhat : 0 < (r : ℝ) - (bootstrapMHat r : ℝ) - bootstrapGamma r := by
    rw [bootstrapGamma_def]
    have heq : (r : ℝ) - (bootstrapMHat r : ℝ) -
        (((bootstrapMHat r : ℝ) + 1) * (2 * (r : ℝ) - (bootstrapMHat r : ℝ))) /
          (2 * ((bootstrapMHat r : ℝ) + 2)) =
        (-(bootstrapMHat r : ℝ) ^ 2 - 3 * (bootstrapMHat r : ℝ) + 2 * (r : ℝ)) /
          (2 * ((bootstrapMHat r : ℝ) + 2)) := by field_simp; ring
    rw [heq]; exact div_pos hq hden
  linarith

theorem sub_bootstrapGamma_nonpos_succ {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) - ((bootstrapMHat r + 1 : ℕ) : ℝ) - bootstrapGamma r ≤ 0 := by
  have hnot : ¬ bootstrapMHat r + 1 ≤ bootstrapMHat r := by omega
  have hq : -(((bootstrapMHat r + 1 : ℕ) : ℝ)) ^ 2 -
      3 * ((bootstrapMHat r + 1 : ℕ) : ℝ) + 2 * (r : ℝ) ≤ 0 :=
    not_lt.mp (mt (le_bootstrapMHat_iff_quad_pos hr).mpr hnot)
  push_cast at hq ⊢
  rw [bootstrapGamma_def]
  have hden : (0 : ℝ) < 2 * ((bootstrapMHat r : ℝ) + 2) := by positivity
  have heq : (r : ℝ) - ((bootstrapMHat r : ℝ) + 1) -
      (((bootstrapMHat r : ℝ) + 1) * (2 * (r : ℝ) - (bootstrapMHat r : ℝ))) /
        (2 * ((bootstrapMHat r : ℝ) + 2)) =
      (-((bootstrapMHat r : ℝ) + 1) ^ 2 - 3 * ((bootstrapMHat r : ℝ) + 1) + 2 * (r : ℝ)) /
        (2 * ((bootstrapMHat r : ℝ) + 2)) := by field_simp; ring
  rw [heq]; exact div_nonpos_of_nonpos_of_nonneg hq hden.le

@[simp] theorem bootstrapBeta_zero (r : ℕ) : bootstrapBeta r 0 = bootstrapGamma r := by
  rw [bootstrapBeta_def]; simp

@[simp] theorem bootstrapBeta_succ_bootstrapMHat (r : ℕ) :
    bootstrapBeta r (bootstrapMHat r + 1) = 0 := by
  rw [bootstrapBeta_def, bootstrapGamma_def]; push_cast
  have hden : (2 : ℝ) * ((bootstrapMHat r : ℝ) + 2) ≠ 0 := by positivity
  field_simp; ring

theorem bootstrapBeta_sub_succ (r m : ℕ) :
    bootstrapBeta r m - bootstrapBeta r (m + 1) = -bootstrapGamma r + (r : ℝ) - (m : ℝ) := by
  rw [bootstrapBeta_def, bootstrapBeta_def]; push_cast; ring

/-- **`\label{lemma-bp-lb-dec}`**: On $\{0, \dots, \hat{m}\}$, $m \mapsto \beta(m) + m$ is strictly
decreasing, and consequently $\beta(m) + m \le \gamma$ for all $0 \le m \le \hat{m}$. -/
theorem lemma_bp_lb_dec (r : ℕ) :
    StrictAntiOn (fun m : ℕ ↦ bootstrapBeta r m + (m : ℝ)) (Set.Iic (bootstrapMHat r)) ∧
      ∀ m ≤ bootstrapMHat r, bootstrapBeta r m + (m : ℝ) ≤ bootstrapGamma r := by
  have hanti : StrictAntiOn (fun m : ℕ ↦ bootstrapBeta r m + (m : ℝ))
      (Set.Iic (bootstrapMHat r)) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · intro a ha b hb hab; rw [Set.mem_Iic, bootstrapMHat_zero] at ha hb; omega
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      have hstep : ∀ k < bootstrapMHat r,
          bootstrapBeta r (k + 1) + ((k + 1 : ℕ) : ℝ) < bootstrapBeta r k + (k : ℝ) := by
        intro k hk
        have hpos := sub_bootstrapGamma_pos_of_le_bootstrapMHat hr1 (Nat.succ_le_of_lt hk)
        have hdiff := bootstrapBeta_sub_succ r k
        push_cast at hpos ⊢; linarith
      intro a ha b hb hab
      rw [Set.mem_Iic] at ha hb
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
      clear ha hab
      induction d with
      | zero => simpa [Nat.add_assoc] using hstep a (by omega)
      | succ d ih =>
        have h1 := ih (by omega)
        have h2 := hstep (a + d + 1) (by omega)
        simpa [Nat.add_assoc] using h2.trans h1
  refine ⟨hanti, fun m hm ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · simpa using (hanti (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr hm)
      (Nat.pos_of_ne_zero hm0)).le

/-- Large-$r$ asymptotics (lines 968–971): $\hat{m}(r) = \sqrt{2 r} + O(1)$ and
$\gamma_c(r) = r - \sqrt{2 r} + O(1)$ for all $r \ge 1$. -/
theorem bootstrap_asymptotics_O_one :
    ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r →
      |(bootstrapMHat r : ℝ) - Real.sqrt (2 * (r : ℝ))| ≤ C ∧
        |bootstrapGamma r - ((r : ℝ) - Real.sqrt (2 * (r : ℝ)))| ≤ C := by
  refine ⟨5 / 2, fun r hr ↦ ?_⟩
  have h2r : (0 : ℝ) ≤ 2 * (r : ℝ) := by positivity
  have hsqrt_lb : 2 * Real.sqrt (2 * (r : ℝ)) ≤ Real.sqrt (9 + 8 * (r : ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (2 * (r : ℝ)))]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt h2r]; linarith)
  have hsqrt_ub : Real.sqrt (9 + 8 * (r : ℝ)) ≤ 2 * Real.sqrt (2 * (r : ℝ)) + 3 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (2 * (r : ℝ)) + 3)]
    refine Real.sqrt_le_sqrt ?_
    have hsq : (2 * Real.sqrt (2 * (r : ℝ)) + 3) ^ 2 =
        8 * (r : ℝ) + 9 + 12 * Real.sqrt (2 * (r : ℝ)) := by
      calc (2 * Real.sqrt (2 * (r : ℝ)) + 3) ^ 2
          = (2 * Real.sqrt (2 * (r : ℝ))) ^ 2 + 12 * Real.sqrt (2 * (r : ℝ)) + 9 := by ring
        _ = 8 * (r : ℝ) + 9 + 12 * Real.sqrt (2 * (r : ℝ)) := by
            rw [mul_pow, Real.sq_sqrt h2r]; ring
    linarith [Real.sqrt_nonneg (2 * (r : ℝ))]
  have hceil_lb : (Real.sqrt (9 + 8 * (r : ℝ)) - 5) / 2 ≤ (bootstrapMHat r : ℝ) := by
    have h := Int.le_ceil ((Real.sqrt (9 + 8 * (r : ℝ)) - 5) / 2)
    rwa [← natCast_bootstrapMHat_eq hr, Int.cast_natCast] at h
  have hceil_ub : (bootstrapMHat r : ℝ) < (Real.sqrt (9 + 8 * (r : ℝ)) - 5) / 2 + 1 := by
    have h := Int.ceil_lt_add_one ((Real.sqrt (9 + 8 * (r : ℝ)) - 5) / 2)
    rwa [← natCast_bootstrapMHat_eq hr, Int.cast_natCast] at h
  have hq_pos := (le_bootstrapMHat_iff_quad_pos hr).mp (le_rfl : bootstrapMHat r ≤ bootstrapMHat r)
  have hq_np : -(((bootstrapMHat r + 1 : ℕ) : ℝ)) ^ 2 -
      3 * ((bootstrapMHat r + 1 : ℕ) : ℝ) + 2 * (r : ℝ) ≤ 0 :=
    not_lt.mp (mt (le_bootstrapMHat_iff_quad_pos hr).mpr (by omega))
  push_cast at hq_np
  have hden : (0 : ℝ) < 2 * ((bootstrapMHat r : ℝ) + 2) := by positivity
  have hrg_eq : (r : ℝ) - bootstrapGamma r =
      (2 * (r : ℝ) + (bootstrapMHat r : ℝ) ^ 2 + (bootstrapMHat r : ℝ)) /
        (2 * ((bootstrapMHat r : ℝ) + 2)) := by rw [bootstrapGamma_def]; field_simp; ring
  have hrg_lb : (bootstrapMHat r : ℝ) < (r : ℝ) - bootstrapGamma r := by
    rw [hrg_eq, lt_div_iff₀ hden]; nlinarith
  have hrg_ub : (r : ℝ) - bootstrapGamma r ≤ (bootstrapMHat r : ℝ) + 1 := by
    rw [hrg_eq, div_le_iff₀ hden]; nlinarith
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **`\label{table-bp}`**: Exact values of $(\hat{m}(r), \gamma_c(r))$ for $1 \le r \le 20$. -/
theorem table_bp_values :
    (bootstrapMHat 1, bootstrapGamma 1) = (0, 1 / 2) ∧
    (bootstrapMHat 2, bootstrapGamma 2) = (0, 1) ∧
    (bootstrapMHat 3, bootstrapGamma 3) = (1, 5 / 3) ∧
    (bootstrapMHat 4, bootstrapGamma 4) = (1, 7 / 3) ∧
    (bootstrapMHat 5, bootstrapGamma 5) = (1, 3) ∧
    (bootstrapMHat 6, bootstrapGamma 6) = (2, 15 / 4) ∧
    (bootstrapMHat 7, bootstrapGamma 7) = (2, 9 / 2) ∧
    (bootstrapMHat 8, bootstrapGamma 8) = (2, 21 / 4) ∧
    (bootstrapMHat 9, bootstrapGamma 9) = (2, 6) ∧
    (bootstrapMHat 10, bootstrapGamma 10) = (3, 34 / 5) ∧
    (bootstrapMHat 11, bootstrapGamma 11) = (3, 38 / 5) ∧
    (bootstrapMHat 12, bootstrapGamma 12) = (3, 42 / 5) ∧
    (bootstrapMHat 13, bootstrapGamma 13) = (3, 46 / 5) ∧
    (bootstrapMHat 14, bootstrapGamma 14) = (3, 10) ∧
    (bootstrapMHat 15, bootstrapGamma 15) = (4, 65 / 6) ∧
    (bootstrapMHat 16, bootstrapGamma 16) = (4, 35 / 3) ∧
    (bootstrapMHat 17, bootstrapGamma 17) = (4, 25 / 2) ∧
    (bootstrapMHat 18, bootstrapGamma 18) = (4, 40 / 3) ∧
    (bootstrapMHat 19, bootstrapGamma 19) = (4, 85 / 6) ∧
    (bootstrapMHat 20, bootstrapGamma 20) = (4, 15) := by
  have hm : ∀ r m : ℕ, 1 ≤ r → (2 * m + 3) ^ 2 < 9 + 8 * r → 9 + 8 * r ≤ (2 * m + 5) ^ 2 →
      bootstrapMHat r = m := fun r m hr h1 h2 ↦ by
    have h1r : ((2 * m + 3 : ℕ) : ℝ) ^ 2 < 9 + 8 * (r : ℝ) := by exact_mod_cast h1
    have h2r : 9 + 8 * (r : ℝ) ≤ ((2 * m + 5 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h2
    push_cast at h1r h2r
    exact bootstrapMHat_eq_of_quad_bounds hr (by linarith) (by push_cast; linarith)
  simp only [bootstrapGamma_def, bootstrapMHat_one, bootstrapMHat_two, bootstrapMHat_three,
    hm 4 1 (by decide) (by decide) (by decide), hm 5 1 (by decide) (by decide) (by decide),
    hm 6 2 (by decide) (by decide) (by decide), hm 7 2 (by decide) (by decide) (by decide),
    hm 8 2 (by decide) (by decide) (by decide), hm 9 2 (by decide) (by decide) (by decide),
    hm 10 3 (by decide) (by decide) (by decide), hm 11 3 (by decide) (by decide) (by decide),
    hm 12 3 (by decide) (by decide) (by decide), hm 13 3 (by decide) (by decide) (by decide),
    hm 14 3 (by decide) (by decide) (by decide), hm 15 4 (by decide) (by decide) (by decide),
    hm 16 4 (by decide) (by decide) (by decide), hm 17 4 (by decide) (by decide) (by decide),
    hm 18 4 (by decide) (by decide) (by decide), hm 19 4 (by decide) (by decide) (by decide),
    hm 20 4 (by decide) (by decide) (by decide)]
  norm_num

end BootstrapExponents

/-! ### 2. Packed horizontal strips and deterministic spanning -/

section PackedStrips

/-- A horizontal strip of $r$ consecutive rows $y_0, \dots, y_0 + r - 1$ in $B_n$ is *packed* if
for every $0 \le k < r$, row $y_0 + k$ contains a contiguous $(r - k)$-filled block inside
$[0, n - 1] \times \{y_0 + k\}$. -/
def IsPackedBootstrapStrip (r n y₀ : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Prop :=
  ∀ k < r, HasContigIntervalIn (horizLineMap 0 ((y₀ + k : ℕ) : ℤ)) (r - k) n ξ₀

theorem isPackedBootstrapStrip_def (r n y₀ : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    IsPackedBootstrapStrip r n y₀ ξ₀ ↔
      ∀ k < r, HasContigIntervalIn (horizLineMap 0 ((y₀ + k : ℕ) : ℤ)) (r - k) n ξ₀ := by
  exact Iff.rfl

private lemma mem_crossStep_bootstrapZeroSet_of_counts {r ρ : ℕ} {A : Set (ℤ × ℤ)} {x : ℤ × ℤ}
    (h : r ≤ crossHorizCount ρ x A + crossVertCount ρ x A) :
    x ∈ crossStep (bootstrapZeroSet r) ρ A := by
  rw [mem_crossStep]
  exact Or.inr (by rw [mem_bootstrapZeroSet, not_lt]; exact h)

private lemma bootstrap_row_expand_with_vert {r ρ n k m : ℕ} (hρ : r ≤ ρ) (hm1 : 1 ≤ m)
    (hkm : m + k = r) {A : Set (ℤ × ℤ)} (hA_box : A ⊆ (latticeBox2D n : Set (ℤ × ℤ)))
    {y : ℤ} (hy0 : 0 ≤ y) (hyn : y < (n : ℤ))
    (hvert : ∀ x : ℤ, 0 ≤ x → x < (n : ℤ) → k ≤ crossVertCount ρ (x, y) A)
    {i : ℕ} (hi : i + m ≤ n) (hcontig : ∀ j < m, (((i + j : ℕ) : ℤ), y) ∈ A) :
    ∀ (t : ℕ) (x : ℤ), 0 ≤ x → x < (n : ℤ) →
      (i : ℤ) - (t : ℤ) ≤ x → x < (i : ℤ) + (m : ℤ) + (t : ℤ) →
      (x, y) ∈ crossGrowthOn (bootstrapZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) A t := by
  intro t
  induction t with
  | zero =>
    intro x hx0 hxn hix hxi
    rw [crossGrowthOn_zero]
    have hj : (x - (i : ℤ)).toNat < m := by omega
    have hxj : (((i + (x - (i : ℤ)).toNat : ℕ) : ℤ), y) = (x, y) := by ext <;> [omega; rfl]
    exact ⟨hxj ▸ hcontig _ hj, Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
  | succ t ih =>
    intro x hx0 hxn hix hxi
    by_cases hprev : (i : ℤ) - (t : ℤ) ≤ x ∧ x < (i : ℤ) + (m : ℤ) + (t : ℤ)
    · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_succ t)
        (ih x hx0 hxn hprev.1 hprev.2)
    · rw [crossGrowthOn_succ]
      refine ⟨mem_crossStep_bootstrapZeroSet_of_counts ?_,
        Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
      let B := crossGrowthOn (bootstrapZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) A t
      have hAB : A ⊆ B := fun z hz ↦ by
        have h0 : z ∈ crossGrowthOn (bootstrapZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) A 0 := by
          rw [crossGrowthOn_zero]; exact ⟨hz, hA_box hz⟩
        exact crossGrowthOn_mono_time _ _ _ _ (Nat.zero_le t) h0
      have hv_ge : k ≤ crossVertCount ρ (x, y) B :=
        (hvert x hx0 hxn).trans (crossVertCount_mono ρ (x, y) hAB)
      have hh_ge : m ≤ crossHorizCount ρ (x, y) B := by
        rw [crossHorizCount_def]
        by_cases hleft : x = (i : ℤ) - ((t + 1 : ℕ) : ℤ)
        · let seg : Finset (ℤ × ℤ) := (Finset.range m).image fun j : ℕ ↦ (x + 1 + (j : ℤ), y)
          have hsub : (seg : Set (ℤ × ℤ)) ⊆ (crossHorizNhd ρ (x, y) : Set (ℤ × ℤ)) ∩ B := by
            intro z hz; rw [Finset.mem_coe, Finset.mem_image] at hz; obtain ⟨j, hj, rfl⟩ := hz
            rw [Finset.mem_range] at hj
            exact ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨by rw [abs_le]; omega, rfl⟩),
              ih (x + 1 + (j : ℤ)) (by omega) (by omega) (by omega) (by omega)⟩
          have hcard : #seg = m := by
            rw [Finset.card_image_of_injective _ (fun a b h ↦ by injection h; omega),
              Finset.card_range]
          have hle := Set.ncard_le_ncard hsub
            ((crossHorizNhd ρ (x, y)).finite_toSet.inter_of_left _)
          rwa [Set.ncard_coe_finset, hcard] at hle
        · have hright : x = (i : ℤ) + (m : ℤ) + (t : ℤ) := by omega
          let seg : Finset (ℤ × ℤ) := (Finset.range m).image fun j : ℕ ↦ (x - 1 - (j : ℤ), y)
          have hsub : (seg : Set (ℤ × ℤ)) ⊆ (crossHorizNhd ρ (x, y) : Set (ℤ × ℤ)) ∩ B := by
            intro z hz; rw [Finset.mem_coe, Finset.mem_image] at hz; obtain ⟨j, hj, rfl⟩ := hz
            rw [Finset.mem_range] at hj
            exact ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨by rw [abs_le]; omega, rfl⟩),
              ih (x - 1 - (j : ℤ)) (by omega) (by omega) (by omega) (by omega)⟩
          have hcard : #seg = m := by
            rw [Finset.card_image_of_injective _ (fun a b h ↦ by injection h; omega),
              Finset.card_range]
          have hle := Set.ncard_le_ncard hsub
            ((crossHorizNhd ρ (x, y)).finite_toSet.inter_of_left _)
          rwa [Set.ncard_coe_finset, hcard] at hle
      dsimp only [B] at hv_ge hh_ge
      omega

private lemma packed_strip_rows_filled {r ρ n y₀ : ℕ} (hρ : r ≤ ρ) (hy₀ : y₀ + r ≤ n)
    {ξ₀ : Set (ℤ × ℤ)} (hpack : IsPackedBootstrapStrip r n y₀ ξ₀) :
    ∀ k ≤ r, ∀ j < k, ∀ x : ℤ, 0 ≤ x → x < (n : ℤ) →
      (x, ((y₀ + j : ℕ) : ℤ)) ∈
        crossGrowthOn (bootstrapZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (k * n) := by
  intro k
  induction k with
  | zero => intro _ hj; omega
  | succ k ih =>
    intro hk1 j hj x hx0 hxn
    have hkr : k < r := by omega
    let A := crossGrowthOn (bootstrapZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (k * n)
    by_cases hjk : j < k
    · exact crossGrowthOn_mono_time _ _ _ _ (by nlinarith : k * n ≤ (k + 1) * n)
        (ih (by omega) j hjk x hx0 hxn)
    · have hjeq : j = k := by omega
      subst j
      obtain ⟨i, hi, hcontig₀⟩ := (hasContigIntervalIn_def _ _ _ _).mp (hpack k hkr)
      have hA_box : A ⊆ (latticeBox2D n : Set (ℤ × ℤ)) :=
        crossGrowthOn_subset (bootstrapZeroSet r) ρ _ ξ₀ (k * n)
      have hvert : ∀ x' : ℤ, 0 ≤ x' → x' < (n : ℤ) →
          k ≤ crossVertCount ρ (x', ((y₀ + k : ℕ) : ℤ)) A := fun x' hx'0 hx'n ↦ by
        rw [crossVertCount_def]
        let seg : Finset (ℤ × ℤ) :=
          (Finset.range k).image fun u : ℕ ↦ (x', ((y₀ + u : ℕ) : ℤ))
        have hsub : (seg : Set (ℤ × ℤ)) ⊆
            (crossVertNhd ρ (x', ((y₀ + k : ℕ) : ℤ)) : Set (ℤ × ℤ)) ∩ A := by
          intro z hz; rw [Finset.mem_coe, Finset.mem_image] at hz; obtain ⟨u, hu, rfl⟩ := hz
          rw [Finset.mem_range] at hu
          exact ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, by rw [abs_le]; omega⟩),
            ih (by omega) u hu x' hx'0 hx'n⟩
        have hcard : #seg = k := by
          rw [Finset.card_image_of_injective _ (fun a b h ↦ by injection h; omega),
            Finset.card_range]
        have hle := Set.ncard_le_ncard hsub
          ((crossVertNhd ρ (x', ((y₀ + k : ℕ) : ℤ))).finite_toSet.inter_of_left _)
        rwa [Set.ncard_coe_finset, hcard] at hle
      have hcontigA : ∀ u < r - k, (((i + u : ℕ) : ℤ), ((y₀ + k : ℕ) : ℤ)) ∈ A := fun u hu ↦ by
        have h0 : (((i + u : ℕ) : ℤ), ((y₀ + k : ℕ) : ℤ)) ∈
            crossGrowthOn (bootstrapZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ 0 := by
          rw [crossGrowthOn_zero]
          have hmemξ := hcontig₀ u hu
          rw [horizLineMap_def, zero_add] at hmemξ
          exact ⟨hmemξ, Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨by omega, by omega⟩,
            by omega, by omega⟩)⟩
        exact crossGrowthOn_mono_time _ _ _ _ (Nat.zero_le _) h0
      have hexp := bootstrap_row_expand_with_vert hρ (by omega : 1 ≤ r - k) (by omega) hA_box
        (by omega : (0 : ℤ) ≤ ((y₀ + k : ℕ) : ℤ)) (by omega : ((y₀ + k : ℕ) : ℤ) < (n : ℤ))
        hvert hi hcontigA n x hx0 hxn (by omega) (by omega)
      rwa [crossGrowthOn_add, show k * n + n = (k + 1) * n by ring] at hexp

private lemma full_strip_expands_vert {r ρ n y₀ : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ)
    (hy₀ : y₀ + r ≤ n) {A : Set (ℤ × ℤ)}
    (hstrip : ∀ j < r, ∀ x : ℤ, 0 ≤ x → x < (n : ℤ) → (x, ((y₀ + j : ℕ) : ℤ)) ∈ A) :
    ∀ (t : ℕ) (x y : ℤ), 0 ≤ x → x < (n : ℤ) → 0 ≤ y → y < (n : ℤ) →
      (y₀ : ℤ) - (t : ℤ) ≤ y → y < (y₀ : ℤ) + (r : ℤ) + (t : ℤ) →
      (x, y) ∈ crossGrowthOn (bootstrapZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) A t := by
  intro t
  induction t with
  | zero =>
    intro x y hx0 hxn hy0 hyn hly hry
    rw [crossGrowthOn_zero]
    have hj : (y - (y₀ : ℤ)).toNat < r := by omega
    have hyj : (x, ((y₀ + (y - (y₀ : ℤ)).toNat : ℕ) : ℤ)) = (x, y) := by ext <;> [rfl; omega]
    exact ⟨hyj ▸ hstrip _ hj x hx0 hxn,
      Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
  | succ t ih =>
    intro x y hx0 hxn hy0 hyn hly hry
    by_cases hprev : (y₀ : ℤ) - (t : ℤ) ≤ y ∧ y < (y₀ : ℤ) + (r : ℤ) + (t : ℤ)
    · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_succ t)
        (ih x y hx0 hxn hy0 hyn hprev.1 hprev.2)
    · rw [crossGrowthOn_succ]
      refine ⟨mem_crossStep_bootstrapZeroSet_of_counts ?_,
        Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
      let B := crossGrowthOn (bootstrapZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) A t
      suffices hv : r ≤ crossVertCount ρ (x, y) B by
        dsimp only [B] at hv; omega
      rw [crossVertCount_def]
      by_cases hbot : y = (y₀ : ℤ) - ((t + 1 : ℕ) : ℤ)
      · let seg : Finset (ℤ × ℤ) := (Finset.range r).image fun j : ℕ ↦ (x, y + 1 + (j : ℤ))
        have hsub : (seg : Set (ℤ × ℤ)) ⊆ (crossVertNhd ρ (x, y) : Set (ℤ × ℤ)) ∩ B := by
          intro z hz; rw [Finset.mem_coe, Finset.mem_image] at hz; obtain ⟨j, hj, rfl⟩ := hz
          rw [Finset.mem_range] at hj
          exact ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, by rw [abs_le]; omega⟩),
            ih x (y + 1 + (j : ℤ)) hx0 hxn (by omega) (by omega) (by omega) (by omega)⟩
        have hcard : #seg = r := by
          rw [Finset.card_image_of_injective _ (fun a b h ↦ by injection h; omega),
            Finset.card_range]
        have hle := Set.ncard_le_ncard hsub
          ((crossVertNhd ρ (x, y)).finite_toSet.inter_of_left _)
        rwa [Set.ncard_coe_finset, hcard] at hle
      · have htop : y = (y₀ : ℤ) + (r : ℤ) + (t : ℤ) := by omega
        let seg : Finset (ℤ × ℤ) := (Finset.range r).image fun j : ℕ ↦ (x, y - 1 - (j : ℤ))
        have hsub : (seg : Set (ℤ × ℤ)) ⊆ (crossVertNhd ρ (x, y) : Set (ℤ × ℤ)) ∩ B := by
          intro z hz; rw [Finset.mem_coe, Finset.mem_image] at hz; obtain ⟨j, hj, rfl⟩ := hz
          rw [Finset.mem_range] at hj
          exact ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, by rw [abs_le]; omega⟩),
            ih x (y - 1 - (j : ℤ)) hx0 hxn (by omega) (by omega) (by omega) (by omega)⟩
        have hcard : #seg = r := by
          rw [Finset.card_image_of_injective _ (fun a b h ↦ by injection h; omega),
            Finset.card_range]
        have hle := Set.ncard_le_ncard hsub
          ((crossVertNhd ρ (x, y)).finite_toSet.inter_of_left _)
        rwa [Set.ncard_coe_finset, hcard] at hle

/-- Deterministic packed-strip spanning: if $1 \le r \le \rho$, $y_0 + r \le n$, and strip $y_0$
is packed in $\xi_0$, then $B_n$ is spanned at time $(r + 1) n$. -/
theorem isBoxSpannedAt_of_isPackedBootstrapStrip {r ρ n y₀ : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ)
    (hy₀ : y₀ + r ≤ n) {ξ₀ : Set (ℤ × ℤ)} (hpack : IsPackedBootstrapStrip r n y₀ ξ₀) :
    IsBoxSpannedAt (bootstrapZeroSet r) ρ n ((r + 1) * n) ξ₀ := by
  rw [isBoxSpannedAt_def]
  refine Set.Subset.antisymm (crossGrowthOn_subset _ _ _ _ _) fun z hz ↦ ?_
  rcases z with ⟨x, y⟩
  rw [Finset.mem_coe, mem_latticeBox2D] at hz
  have hrows := packed_strip_rows_filled hρ hy₀ hpack r le_rfl
  have hexp := full_strip_expands_vert hr hρ hy₀ hrows n x y hz.1.1 hz.1.2 hz.2.1 hz.2.2
    (by omega) (by omega)
  rwa [crossGrowthOn_add, show r * n + n = (r + 1) * n by ring] at hexp

theorem measurableSet_isPackedBootstrapStrip (r n y₀ : ℕ) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | IsPackedBootstrapStrip r n y₀ ξ₀} := by
  have heq : {ξ₀ : Set (ℤ × ℤ) | IsPackedBootstrapStrip r n y₀ ξ₀} =
      ⋂ k ∈ Finset.range r,
        {ξ₀ : Set (ℤ × ℤ) |
          HasContigIntervalIn (horizLineMap 0 ((y₀ + k : ℕ) : ℤ)) (r - k) n ξ₀} := by
    ext ξ₀; simp [isPackedBootstrapStrip_def]
  rw [heq]
  exact (Finset.range r).measurableSet_biInter fun k _ ↦
    measurableSet_hasContigIntervalIn _ _ _

end PackedStrips

/-! ### 3. Bootstrap percolation upper bound -/

section BootstrapUpperProb

private lemma sum_range_sub_gamma_eq {r : ℕ} :
    (∑ k ∈ Finset.range (bootstrapMHat r + 1),
      ((r : ℝ) - (k : ℝ) - bootstrapGamma r)) = bootstrapGamma r := by
  have hsum_id : ∀ m : ℕ, 2 * (∑ k ∈ Finset.range (m + 1), (k : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have h1 : (∑ k ∈ Finset.range (bootstrapMHat r + 1),
      ((r : ℝ) - (k : ℝ) - bootstrapGamma r)) =
      ((bootstrapMHat r : ℝ) + 1) * ((r : ℝ) - bootstrapGamma r) -
        ∑ k ∈ Finset.range (bootstrapMHat r + 1), (k : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have h2 := hsum_id (bootstrapMHat r)
  have hden : (2 : ℝ) * ((bootstrapMHat r : ℝ) + 2) ≠ 0 := by positivity
  rw [h1, bootstrapGamma_def]
  field_simp
  nlinarith

private lemma isPackedBootstrapStrip_prob_ge {r n y₀ : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n)
    {p : unitInterval} (hp : 0 < (p : ℝ))
    (hnp : 1 ≤ (n : ℝ) * (p : ℝ) ^ bootstrapGamma r) :
    (p : ℝ) ^ bootstrapGamma r / (4 * (r : ℝ)) ^ r ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | IsPackedBootstrapStrip r n y₀ ξ₀} := by
  let rowSet : ℕ → Set (ℤ × ℤ) := fun k ↦ {z | z.2 = ((y₀ + k : ℕ) : ℤ)}
  let E : ℕ → Set (Set (ℤ × ℤ)) := fun k ↦
    {ξ₀ | HasContigIntervalIn (horizLineMap 0 ((y₀ + k : ℕ) : ℤ)) (r - k) n ξ₀}
  have hdisj : (Finset.range r : Set ℕ).PairwiseDisjoint rowSet := by
    intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro z hza hzb
    dsimp only [rowSet, Set.mem_ofPred_eq] at hza hzb
    have heq : y₀ + a = y₀ + b := by exact_mod_cast hza.symm.trans hzb
    exact hab (Nat.add_left_cancel heq)
  have hmE : ∀ k ∈ Finset.range r, MeasurableSet (E k) := fun k _ ↦
    measurableSet_hasContigIntervalIn _ _ _
  have hdep : ∀ k ∈ Finset.range r, ∀ S : Set (ℤ × ℤ), S ∈ E k ↔ S ∩ rowSet k ∈ E k := by
    intro k _ S
    simp only [E, Set.mem_ofPred_eq, hasContigIntervalIn_def]
    refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ ⟨h j hj, ?_⟩⟩,
      fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ (h j hj).1⟩⟩
    rw [horizLineMap_def]; rfl
  have heq_inter : {ξ₀ : Set (ℤ × ℤ) | IsPackedBootstrapStrip r n y₀ ξ₀} =
      ⋂ k ∈ Finset.range r, E k := by
    ext ξ₀; simp [isPackedBootstrapStrip_def, E]
  rw [heq_inter, setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p
    (Finset.range r) hdisj hmE hdep]
  have hfactor : ∀ k ∈ Finset.range r,
      (if k ≤ bootstrapMHat r then (p : ℝ) ^ ((r : ℝ) - (k : ℝ) - bootstrapGamma r) else 1) /
        (4 * (r : ℝ)) ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hrk1 : 1 ≤ r - k := by omega
    have hrkn : r - k ≤ n := by omega
    have hinj : Set.InjOn (horizLineMap 0 ((y₀ + k : ℕ) : ℤ)) (Finset.range n : Set ℕ) :=
      (horizLineMap_injective _ _).injOn
    have hge := hasContigIntervalIn_prob_ge hrk1 hrkn hinj p
    have hdenom : 4 * ((r - k : ℕ) : ℝ) ≤ 4 * (r : ℝ) := by
      have : ((r - k : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r k
      linarith
    have hmin_ge :
        (if k ≤ bootstrapMHat r then (p : ℝ) ^ ((r : ℝ) - (k : ℝ) - bootstrapGamma r) else 1) ≤
          min ((n : ℝ) * (p : ℝ) ^ (r - k)) 1 := by
      have hpow_eq : (n : ℝ) * (p : ℝ) ^ (r - k) =
          ((n : ℝ) * (p : ℝ) ^ bootstrapGamma r) *
            (p : ℝ) ^ ((r : ℝ) - (k : ℝ) - bootstrapGamma r) := by
        rw [mul_assoc, ← Real.rpow_add hp]
        have hexp : bootstrapGamma r + ((r : ℝ) - (k : ℝ) - bootstrapGamma r) =
            ((r - k : ℕ) : ℝ) := by
          rw [Nat.cast_sub hk.le]; ring
        rw [hexp, Real.rpow_natCast]
      split_ifs with hkm
      · have hexp_pos := sub_bootstrapGamma_pos_of_le_bootstrapMHat (by omega : 1 ≤ r) hkm
        have hrpow_le1 : (p : ℝ) ^ ((r : ℝ) - (k : ℝ) - bootstrapGamma r) ≤ 1 :=
          Real.rpow_le_one hp.le (unitInterval.le_one p) hexp_pos.le
        have hrpow_pos : 0 < (p : ℝ) ^ ((r : ℝ) - (k : ℝ) - bootstrapGamma r) :=
          Real.rpow_pos_of_pos hp _
        refine le_min ?_ hrpow_le1
        rw [hpow_eq]
        simpa using mul_le_mul_of_nonneg_right hnp hrpow_pos.le
      · have hkm' : bootstrapMHat r + 1 ≤ k := by omega
        have hexp_np : (r : ℝ) - (k : ℝ) - bootstrapGamma r ≤ 0 := by
          have hsucc := sub_bootstrapGamma_nonpos_succ (by omega : 1 ≤ r)
          have hle_k : ((bootstrapMHat r + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkm'
          linarith
        have h1_le : 1 ≤ (p : ℝ) ^ ((r : ℝ) - (k : ℝ) - bootstrapGamma r) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp (unitInterval.le_one p) hexp_np
        refine le_min ?_ le_rfl
        rw [hpow_eq]
        nlinarith
    have hnum_nn : 0 ≤
        (if k ≤ bootstrapMHat r then (p : ℝ) ^ ((r : ℝ) - (k : ℝ) - bootstrapGamma r) else 1) := by
      split_ifs <;> positivity
    calc
      (if k ≤ bootstrapMHat r then (p : ℝ) ^ ((r : ℝ) - (k : ℝ) - bootstrapGamma r) else 1) /
          (4 * (r : ℝ))
        ≤ min ((n : ℝ) * (p : ℝ) ^ (r - k)) 1 / (4 * (r : ℝ)) :=
          div_le_div_of_nonneg_right hmin_ge (by positivity)
      _ ≤ min ((n : ℝ) * (p : ℝ) ^ (r - k)) 1 / (4 * ((r - k : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left
            (le_min (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hp.le _)) zero_le_one)
            (by positivity) hdenom
      _ ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E k) := hge
  have hprod_le : (∏ k ∈ Finset.range r,
      (if k ≤ bootstrapMHat r then (p : ℝ) ^ ((r : ℝ) - (k : ℝ) - bootstrapGamma r) else 1) /
        (4 * (r : ℝ))) ≤ ∏ k ∈ Finset.range r, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E k) :=
    by gcongr with k hk; exact hfactor k hk
  refine le_trans ?_ hprod_le
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have hm_lt : bootstrapMHat r + 1 ≤ r := by have := bootstrapMHat_add_two_le hr; omega
  have htail : (∏ k ∈ Finset.Ico (bootstrapMHat r + 1) r,
      if k ≤ bootstrapMHat r then (p : ℝ) ^ ((r : ℝ) - (k : ℝ) - bootstrapGamma r) else 1) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hhead : (∏ k ∈ Finset.range (bootstrapMHat r + 1),
      if k ≤ bootstrapMHat r then (p : ℝ) ^ ((r : ℝ) - (k : ℝ) - bootstrapGamma r) else 1) =
      ∏ k ∈ Finset.range (bootstrapMHat r + 1),
        (p : ℝ) ^ ((r : ℝ) - (k : ℝ) - bootstrapGamma r) :=
    Finset.prod_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk; exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  rw [← Finset.prod_range_mul_prod_Ico _ hm_lt, htail, mul_one, hhead, ← Real.rpow_sum_of_pos hp,
    sum_range_sub_gamma_eq]

private lemma tendsto_mul_rpow_atTop_of_isLittleO {γ : ℝ} {f : unitInterval → ℝ}
    (hf_nn : ∀ᶠ p in smallProbFilter, 0 ≤ f p)
    (ho : (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) =o[smallProbFilter] f) :
    Tendsto (fun p : unitInterval ↦ f p * (p : ℝ) ^ γ) smallProbFilter atTop := by
  rw [tendsto_atTop]; intro M
  have hM'_pos : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [eventually_pos_smallProbFilter, hf_nn,
    ho.bound (inv_pos.mpr hM'_pos)] with p hp hpf hbound
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp (-γ)).le, Real.norm_of_nonneg hpf] at hbound
  have hmul := mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hM'_pos).mp hbound)
    (Real.rpow_pos_of_pos hp γ).le
  rw [mul_assoc, ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  exact (le_max_left M 1).trans hmul

/-- **`\label{lemma-bp-upper}` (box-spanning form)**: For $2 \le r \le \rho$, if
$p^{-\gamma} = o(n(p))$ as $p \to 0^+$, then $B_{n(p)}$ is spanned at time $(r + 1) n(p)$ with
high probability. -/
theorem lemma_bp_upper_isBoxSpannedAt {r ρ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ)
    {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-bootstrapGamma r)) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ))) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | IsBoxSpannedAt (bootstrapZeroSet r) ρ (n p) ((r + 1) * n p) ξ₀}) := by
  have hγ_pos : 0 < bootstrapGamma r := bootstrapGamma_pos (by omega)
  have hnp_top := tendsto_mul_rpow_atTop_of_isLittleO
    (Eventually.of_forall fun p ↦ Nat.cast_nonneg (n p)) hn
  have hn_top : Tendsto (fun p : unitInterval ↦ (n p : ℝ)) smallProbFilter atTop := by
    rw [tendsto_atTop]; intro B
    filter_upwards [(tendsto_rpow_neg_atTop_smallProbFilter hγ_pos).eventually_ge_atTop (max B 0),
      hn.bound zero_lt_one, eventually_pos_smallProbFilter] with p hpB hb hp
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
    exact (le_max_left B 0).trans (hpB.trans hb)
  rw [withHighProb_iff_tendsto_compl_zero
    (Eventually.of_forall fun p ↦ measurableSet_isBoxSpannedAt _ _ _ _)]
  let C_den : ℝ := 2 * (r : ℝ) * (4 * (r : ℝ)) ^ r
  have hexp_zero : Tendsto
      (fun p : unitInterval ↦ Real.exp (-((n p : ℝ) * (p : ℝ) ^ bootstrapGamma r / C_den)))
      smallProbFilter (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hnp_top.atTop_div_const (by positivity)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_pos_smallProbFilter, hnp_top.eventually_ge_atTop 1,
    hn_top.eventually_ge_atTop (r : ℝ)] with p hp hnp1 hnr_real
  have hrn : r ≤ n p := by exact_mod_cast hnr_real
  let M : ℕ := n p / r
  let slab : ℕ → Set (ℤ × ℤ) := fun s ↦
    {z | ((s * r : ℕ) : ℤ) ≤ z.2 ∧ z.2 < (((s + 1) * r : ℕ) : ℤ)}
  let F : ℕ → Set (Set (ℤ × ℤ)) := fun s ↦
    {ξ₀ | IsPackedBootstrapStrip r (n p) (s * r) ξ₀}ᶜ
  have hsub_compl : {ξ₀ : Set (ℤ × ℤ) |
      IsBoxSpannedAt (bootstrapZeroSet r) ρ (n p) ((r + 1) * n p) ξ₀}ᶜ ⊆
      ⋂ s ∈ Finset.range M, F s := by
    intro ξ₀ hnot; rw [Set.mem_iInter₂]; intro s hs hpack; rw [Finset.mem_range] at hs
    have hsr : s * r + r ≤ n p := by
      calc s * r + r = (s + 1) * r := by ring
        _ ≤ M * r := Nat.mul_le_mul_right r hs
        _ ≤ n p := Nat.div_mul_le_self (n p) r
    exact hnot (isBoxSpannedAt_of_isPackedBootstrapStrip (by omega) hρ hsr hpack)
  have hdisj : (Finset.range M : Set ℕ).PairwiseDisjoint slab := by
    intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro z hza hzb
    dsimp only [slab, Set.mem_ofPred_eq] at hza hzb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : (((a + 1) * r : ℕ) : ℤ) ≤ ((b * r : ℕ) : ℤ) :=
        by exact_mod_cast Nat.mul_le_mul_right r hlt
      omega
    · have hle : (((b + 1) * r : ℕ) : ℤ) ≤ ((a * r : ℕ) : ℤ) :=
        by exact_mod_cast Nat.mul_le_mul_right r hgt
      omega
  have hmF : ∀ s ∈ Finset.range M, MeasurableSet (F s) := fun s _ ↦
    (measurableSet_isPackedBootstrapStrip r (n p) (s * r)).compl
  have hFdep : ∀ s ∈ Finset.range M, ∀ S : Set (ℤ × ℤ), S ∈ F s ↔ S ∩ slab s ∈ F s := by
    intro s _ S
    simp only [F, Set.mem_compl_iff, Set.mem_ofPred_eq, isPackedBootstrapStrip_def,
      hasContigIntervalIn_def]
    refine not_congr (forall₂_congr fun k hk ↦ ?_)
    refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ ⟨h j hj, ?_⟩⟩,
      fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ (h j hj).1⟩⟩
    have hlt_sr : s * r + k < (s + 1) * r := by nlinarith
    rw [horizLineMap_def]; dsimp only [slab, Set.mem_ofPred_eq]
    exact ⟨by omega, by exact_mod_cast hlt_sr⟩
  have hprod := setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p
    (Finset.range M) hdisj hmF hFdep
  let q : ℝ := (p : ℝ) ^ bootstrapGamma r / (4 * (r : ℝ)) ^ r
  have hF_le : ∀ s ∈ Finset.range M,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (F s) ≤ 1 - q := fun s _ ↦ by
    rw [show F s = {ξ₀ | IsPackedBootstrapStrip r (n p) (s * r) ξ₀}ᶜ from rfl,
      probReal_compl_eq_one_sub (measurableSet_isPackedBootstrapStrip r (n p) (s * r))]
    linarith [isPackedBootstrapStrip_prob_ge (y₀ := s * r) hr hrn hp hnp1]
  have hM_ge : (n p : ℝ) / (2 * (r : ℝ)) ≤ (M : ℝ) := by
    have hr1 : 1 ≤ r := by omega
    have hM1 : 1 ≤ M := Nat.div_pos hrn hr1
    have hmod := Nat.div_add_mod (n p) r
    have hlt := Nat.mod_lt (n p) hr1
    have hr_le : r ≤ r * M := Nat.le_mul_of_pos_right r hM1
    have hnat : n p ≤ M * (2 * r) := by dsimp only [M] at hM1 hr_le ⊢; nlinarith
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | IsBoxSpannedAt (bootstrapZeroSet r) ρ (n p) ((r + 1) * n p) ξ₀}ᶜ
      ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (⋂ s ∈ Finset.range M, F s) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_compl)
    _ = ∏ s ∈ Finset.range M, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (F s) := hprod
    _ ≤ ∏ _s ∈ Finset.range M, (1 - q) := by gcongr with s hs; exact hF_le s hs
    _ = (1 - q) ^ M := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ (Real.exp (-q)) ^ M := by
        have h0M : 0 ∈ Finset.range M := Finset.mem_range.mpr (Nat.div_pos hrn (by omega))
        exact pow_le_pow_left₀ (measureReal_nonneg.trans (hF_le 0 h0M))
          (Real.one_sub_le_exp_neg q) M
    _ = Real.exp (-((M : ℝ) * q)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-((n p : ℝ) * (p : ℝ) ^ bootstrapGamma r / C_den)) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_right hM_ge (by positivity : 0 ≤ q)
        have hid : (n p : ℝ) / (2 * (r : ℝ)) * q =
            (n p : ℝ) * (p : ℝ) ^ bootstrapGamma r / C_den := by dsimp only [q, C_den]; ring
        linarith

/-- **`\label{lemma-bp-upper}` (`StochLe` at critical scale)**: For $2 \le r \le \rho$,
$T \lesssim p^{-\gamma_c(r)}$. -/
theorem stochLe_crossOriginHitTime_bootstrapZeroSet {r ρ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (bootstrapZeroSet r) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-bootstrapGamma r)) := by
  have hmX : ∀ p : unitInterval, Measurable (fun ξ₀ : Set (ℤ × ℤ) ↦
      (crossOriginHitTime (bootstrapZeroSet r) ρ ξ₀ : ℝ≥0∞)) :=
    fun _ ↦ (measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-bootstrapGamma r) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
  rw [stochLe_iff_withHighProb_le hmX ha_pos]
  intro t ht_pos ho
  let n : unitInterval → ℕ := fun p ↦ ⌊t p / ((r : ℝ) + 1)⌋₊
  have ht_top : Tendsto t smallProbFilter atTop := by
    rw [tendsto_atTop]; intro B
    filter_upwards [(tendsto_rpow_neg_atTop_smallProbFilter
      (@bootstrapGamma_pos r (by omega))).eventually_ge_atTop (max B 0),
      ho.bound zero_lt_one, ha_pos, ht_pos] with p hpB hb hpa hpt
    rw [one_mul, Real.norm_of_nonneg hpa.le, Real.norm_of_nonneg hpt.le] at hb
    exact (le_max_left B 0).trans (hpB.trans hb)
  have hn_o : (fun p : unitInterval ↦ (p : ℝ) ^ (-bootstrapGamma r)) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ)) := by
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    filter_upwards [ha_pos, ht_pos, ht_top.eventually_ge_atTop (2 * ((r : ℝ) + 1)),
      ho.bound (by positivity : 0 < ε / (2 * ((r : ℝ) + 1)))] with p hpa hpt htp_ge hb
    rw [Real.norm_of_nonneg hpa.le, Real.norm_of_nonneg hpt.le] at hb
    have hdiv_ge : 2 ≤ t p / ((r : ℝ) + 1) := (le_div_iff₀ hr1_pos).mpr (by linarith)
    have hfl : t p / ((r : ℝ) + 1) < (n p : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn_ge : t p / (2 * ((r : ℝ) + 1)) ≤ (n p : ℝ) := by
      have hhalf : t p / (2 * ((r : ℝ) + 1)) = (t p / ((r : ℝ) + 1)) / 2 := by field_simp
      linarith
    rw [Real.norm_of_nonneg hpa.le, Real.norm_of_nonneg (Nat.cast_nonneg (n p))]
    exact (hb.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hn_ge hε.le)
  have hspan := lemma_bp_upper_isBoxSpannedAt hr hρ hn_o
  have hn1 : ∀ᶠ p in smallProbFilter, 1 ≤ n p := by
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    filter_upwards [ht_top.eventually_ge_atTop ((r : ℝ) + 1)] with p htp
    exact Nat.le_floor ((le_div_iff₀ hr1_pos).mpr (by push_cast; linarith))
  have hhit_le := withHighProb_crossOriginHitTime_le_of_isBoxSpannedAt
    (isLowerSet_bootstrapZeroSet r) (C := (r : ℝ) + 1) hn1
    (Eventually.of_forall fun p ↦ by push_cast; linarith) hspan
  refine hhit_le.mono ?_
  filter_upwards [ht_pos] with p hpt ξ₀ hle
  refine hle.mono le_rfl ?_
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hfl : (n p : ℝ) ≤ t p / ((r : ℝ) + 1) := Nat.floor_le (div_nonneg hpt.le hr1_pos.le)
  exact ((mul_le_mul_of_nonneg_left hfl hr1_pos.le).trans_eq (mul_div_cancel₀ _ hr1_pos.ne'))

/-- **`\label{lemma-bp-upper}` (general $t \gg p^{-\gamma}$ `StochLe` form)**: For $2 \le r \le
\rho$ and any eventually nonnegative scale $t$ with $p^{-\gamma_c(r)} = o(t)$, $T \lesssim t$. -/
theorem lemma_bp_upper_hitTime {r ρ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ)
    {t : unitInterval → ℝ} (ht_nn : ∀ᶠ p in smallProbFilter, 0 ≤ t p)
    (ht : (fun p : unitInterval ↦ (p : ℝ) ^ (-bootstrapGamma r)) =o[smallProbFilter] t) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (bootstrapZeroSet r) ρ ξ₀ : ℝ≥0∞)) t := by
  have hmX : ∀ p : unitInterval, Measurable (fun ξ₀ : Set (ℤ × ℤ) ↦
      (crossOriginHitTime (bootstrapZeroSet r) ρ ξ₀ : ℝ≥0∞)) :=
    fun _ ↦ (measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-bootstrapGamma r) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
  have ht_pos : ∀ᶠ p in smallProbFilter, 0 < t p := by
    filter_upwards [ht_nn, ha_pos, ht.bound zero_lt_one] with p hpt0 hpa hb
    rw [one_mul, Real.norm_of_nonneg hpa.le, Real.norm_of_nonneg hpt0] at hb
    exact hpa.trans_le hb
  have hwhp := ((stochLe_iff_withHighProb_le hmX ha_pos).mp
    (stochLe_crossOriginHitTime_bootstrapZeroSet hr hρ)) t ht_pos ht
  have hwhp1 : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | ennrealLeReal
        (crossOriginHitTime (bootstrapZeroSet r) ρ ξ₀ : ℝ≥0∞) (1 * t p)}) := by
    simpa [one_mul] using hwhp
  exact stochLe_of_withHighProb_le ht_pos
    (Eventually.of_forall fun p ↦ measurableSet_ennrealLeReal (hmX p) (1 * t p)) hwhp1

end BootstrapUpperProb

end Papers.arxiv_2305_04378

