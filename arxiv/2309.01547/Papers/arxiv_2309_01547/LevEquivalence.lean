module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. M. Skriganov, "Discrepancies and their means", arXiv:2309.01547 (v1),
https://arxiv.org/abs/2309.01547v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_01547.MeanBounds

/-!
# Log-Convexity Interpolation and Lev's Equivalence

This module proves log-convexity interpolation for shifted $L_q$ discrepancies and derives
Skriganov's theorem on Lev's equivalence between $L_\infty[\mathscr{D}]$ and shifted
$L_q^*[\mathscr{D}]$ discrepancies for all $0 < q < \infty$ with the repaired constants
$4^d - 2^d$ (for $1 \le q$) and $(4^d - 2^d)^{1/q} 3^{d/q - d}$ (for $0 < q < 1$), as well as
the source paper's constant $(5/2)^d$ in dimensions $d \le 1$.

## Main declarations

* `Papers.arxiv_2309_01547.shiftedLpDiscrepancy_one_le_rpow_mul_rpow`,
  `Papers.arxiv_2309_01547.shiftedLpDiscrepancy_one_le_rpow_mul_shiftedLinfDiscrepancy_rpow`:
  finite-$p$ and endpoint log-convexity interpolation for $0 < q < 1$.
* `Papers.arxiv_2309_01547.levEquivSharpConst`,
  `Papers.arxiv_2309_01547.levEquivPowerConst`,
  `Papers.arxiv_2309_01547.levPaperConst`: sharp repaired, pure-power, and source-paper upper
  constants.
* `Papers.arxiv_2309_01547.lev_equivalence_lower`,
  `Papers.arxiv_2309_01547.lev_equivalence_sharp`,
  `Papers.arxiv_2309_01547.lev_equivalence`,
  `Papers.arxiv_2309_01547.lev_equivalence_paperConst_of_le_one`: Lev's equivalence for all
  $d \in \mathbb{N}$ and $0 < q < \infty$.

## Source correspondence

Formalizes lines 466–550 (`\label{eq:23}`–`\label{eq:27a}`) of M. M. Skriganov,
*Discrepancies and their means*, `arXiv:2309.01547v1`.

## Formalization Notes

Substituting the corrected Lemma 2 bound $2^{|J|-d} \lambda_J^*[\mathscr{D}] \le L_q^*[\mathscr{D}]$
into `\label{eq:21}` replaces $(5/2)^d$ in `\label{eq:23}`–`\label{eq:24}` by $4^d - 2^d$ for
$1 \le q < \infty$ and $(4^d - 2^d)^{1/q} 3^{d/q - d}$ for $0 < q < 1$; the paper's constant
$(5/2)^d$ remains valid for $d \le 1$ and fails for $d \ge 2$ (see `ErrataCounterexamples.lean`).
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2309_01547

/-! ### 6. Log-Convexity Interpolation and Lev's Equivalence -/

private lemma measurableSet_Icc_zero_one (ι : Type*) [Countable ι] :
    MeasurableSet (Set.Icc (0 : ι → ℝ) 1) := by
  rw [show Set.Icc (0 : ι → ℝ) 1 = Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 from by
    ext y; simp [Set.mem_Icc, Pi.le_def]]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma lpDiscrepancy_eq_zero_of_eq_zero {d : ℕ} {q : ℝ} (hq : 0 < q)
    {D : PeriodicPointSet d} (hDq : lpDiscrepancy q D = 0) :
    lpDiscrepancy 1 D = 0 := by
  have hint_q : ∫ Y in Set.Icc (0 : Fin d → ℝ) 1, |distLocalDiscrepancy D Y| ^ q = 0 := by
    rw [← lpDiscrepancy_rpow_eq_integral hq D, hDq, Real.zero_rpow hq.ne']
  have hae_q : (fun Y ↦ |distLocalDiscrepancy D Y| ^ q) =ᵐ[volume.restrict (Set.Icc 0 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (integrableOn_rpow_abs_distLocalDiscrepancy hq D)).mp hint_q
  have hae_1 : (fun Y ↦ |distLocalDiscrepancy D Y|) =ᵐ[volume.restrict (Set.Icc 0 1)] 0 := by
    filter_upwards [hae_q] with Y hY
    have hY0 : |distLocalDiscrepancy D Y| ^ q = 0 := hY
    exact (Real.rpow_eq_zero (abs_nonneg _) hq.ne').mp hY0
  rw [lpDiscrepancy_one_eq_integral, integral_eq_zero_of_ae hae_1]

private lemma lpDiscrepancy_one_le_rpow_mul_rpow {d : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 1 < p) (D : PeriodicPointSet d) :
    lpDiscrepancy 1 D ≤ lpDiscrepancy q D ^ (q * (p - 1) / (p - q)) *
        lpDiscrepancy p D ^ (p * (1 - q) / (p - q)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : 0 < p - q := by linarith
  set w₁ : ℝ := (p - 1) / (p - q)
  set w₂ : ℝ := (1 - q) / (p - q)
  have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) hpq.le
  have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) hpq.le
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hpq.ne']; ring
  have hqw_pw : q * w₁ + p * w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hpq.ne']; ring
  by_cases hDq : lpDiscrepancy q D = 0
  · rw [lpDiscrepancy_eq_zero_of_eq_zero hq0 hDq]
    exact mul_nonneg (Real.rpow_nonneg (lpDiscrepancy_nonneg q D) _)
      (Real.rpow_nonneg (lpDiscrepancy_nonneg p D) _)
  · by_cases hDp : lpDiscrepancy p D = 0
    · rw [lpDiscrepancy_eq_zero_of_eq_zero hp0 hDp]
      exact mul_nonneg (Real.rpow_nonneg (lpDiscrepancy_nonneg q D) _)
        (Real.rpow_nonneg (lpDiscrepancy_nonneg p D) _)
    · have hLq_pos : 0 < lpDiscrepancy q D :=
        lt_of_le_of_ne (lpDiscrepancy_nonneg q D) (Ne.symm hDq)
      have hLp_pos : 0 < lpDiscrepancy p D :=
        lt_of_le_of_ne (lpDiscrepancy_nonneg p D) (Ne.symm hDp)
      set C : ℝ := lpDiscrepancy q D ^ (q * w₁) * lpDiscrepancy p D ^ (p * w₂)
      have hC_pos : 0 < C :=
        mul_pos (Real.rpow_pos_of_pos hLq_pos _) (Real.rpow_pos_of_pos hLp_pos _)
      have hpt (Y : Fin d → ℝ) : |distLocalDiscrepancy D Y| / C ≤
            w₁ * (|distLocalDiscrepancy D Y| ^ q / lpDiscrepancy q D ^ q) +
              w₂ * (|distLocalDiscrepancy D Y| ^ p / lpDiscrepancy p D ^ p) := by
        have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
          (Real.rpow_nonneg (div_nonneg (abs_nonneg (distLocalDiscrepancy D Y)) hLq_pos.le) q)
          (Real.rpow_nonneg (div_nonneg (abs_nonneg (distLocalDiscrepancy D Y)) hLp_pos.le) p)
          hw_sum
        have hlhs : (|distLocalDiscrepancy D Y| ^ q / lpDiscrepancy q D ^ q) ^ w₁ *
              (|distLocalDiscrepancy D Y| ^ p / lpDiscrepancy p D ^ p) ^ w₂ =
            |distLocalDiscrepancy D Y| / C := by
          rw [← Real.div_rpow (abs_nonneg _) hLq_pos.le,
            ← Real.div_rpow (abs_nonneg _) hLp_pos.le,
            ← Real.rpow_mul (div_nonneg (abs_nonneg _) hLq_pos.le),
            ← Real.rpow_mul (div_nonneg (abs_nonneg _) hLp_pos.le),
            Real.div_rpow (abs_nonneg _) hLq_pos.le, Real.div_rpow (abs_nonneg _) hLp_pos.le,
            div_mul_div_comm, ← Real.rpow_add' (abs_nonneg _) (by rw [hqw_pw]; norm_num),
            hqw_pw, Real.rpow_one]
        rw [Real.div_rpow (abs_nonneg _) hLq_pos.le,
          Real.div_rpow (abs_nonneg _) hLp_pos.le] at hgm
        exact hlhs.symm.trans_le hgm
      have hq_int := (integrableOn_rpow_abs_distLocalDiscrepancy hq0 D).div_const
        (lpDiscrepancy q D ^ q)
      have hp_int := (integrableOn_rpow_abs_distLocalDiscrepancy hp0 D).div_const
        (lpDiscrepancy p D ^ p)
      have hint_le := setIntegral_mono_on
        (((integrableOn_distLocalDiscrepancy D).abs).div_const C)
        ((hq_int.const_mul w₁).add (hp_int.const_mul w₂))
        (measurableSet_Icc_zero_one (Fin d)) fun Y _ ↦ hpt Y
      rw [integral_div, ← lpDiscrepancy_one_eq_integral] at hint_le
      have hint_rhs : ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
          ((fun x ↦ w₁ * (|distLocalDiscrepancy D x| ^ q / lpDiscrepancy q D ^ q)) +
            fun x ↦ w₂ * (|distLocalDiscrepancy D x| ^ p / lpDiscrepancy p D ^ p)) x = 1 :=
        calc ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
              ((fun x ↦ w₁ * (|distLocalDiscrepancy D x| ^ q / lpDiscrepancy q D ^ q)) +
                fun x ↦ w₂ * (|distLocalDiscrepancy D x| ^ p / lpDiscrepancy p D ^ p)) x
            = (∫ x in Set.Icc (0 : Fin d → ℝ) 1,
                w₁ * (|distLocalDiscrepancy D x| ^ q / lpDiscrepancy q D ^ q)) +
              (∫ x in Set.Icc (0 : Fin d → ℝ) 1,
                w₂ * (|distLocalDiscrepancy D x| ^ p / lpDiscrepancy p D ^ p)) :=
              integral_add (hq_int.const_mul w₁) (hp_int.const_mul w₂)
          _ = w₁ * 1 + w₂ * 1 := by
              rw [integral_const_mul, integral_const_mul, integral_div, integral_div,
                ← lpDiscrepancy_rpow_eq_integral hq0 D, ← lpDiscrepancy_rpow_eq_integral hp0 D,
                div_self (Real.rpow_pos_of_pos hLq_pos q).ne',
                div_self (Real.rpow_pos_of_pos hLp_pos p).ne']
          _ = 1 := by rw [mul_one, mul_one, hw_sum]
      rw [hint_rhs] at hint_le
      simpa only [C, w₁, w₂, mul_div_assoc'] using (div_le_one hC_pos).mp hint_le

/-- Finite-$p$ log-convexity interpolation ($0 < q < 1 < p$):
$L_1^*[\mathscr{D}] \le (L_q^*[\mathscr{D}])^{q \frac{p - 1}{p - q}}
(L_p^*[\mathscr{D}])^{p \frac{1 - q}{p - q}}$. -/
theorem shiftedLpDiscrepancy_one_le_rpow_mul_rpow {d : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 1 < p) (D : PeriodicPointSet d) :
    shiftedLpDiscrepancy 1 D ≤ shiftedLpDiscrepancy q D ^ (q * (p - 1) / (p - q)) *
        shiftedLpDiscrepancy p D ^ (p * (1 - q) / (p - q)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : 0 < p - q := by linarith
  have he1 : 0 ≤ q * (p - 1) / (p - q) := div_nonneg (mul_nonneg hq0.le (by linarith)) hpq.le
  have he2 : 0 ≤ p * (1 - q) / (p - q) := div_nonneg (mul_nonneg hp0.le (by linarith)) hpq.le
  rw [shiftedLpDiscrepancy_def]
  refine csSup_le ⟨lpDiscrepancy 1 (D.torusShift 0), 0, rfl⟩ ?_
  rintro _ ⟨w, rfl⟩
  have hq_le : lpDiscrepancy q (D.torusShift w) ≤ shiftedLpDiscrepancy q D := by
    simpa [PeriodicPointSet.shift_def] using
      lpDiscrepancy_shift_le_shiftedLpDiscrepancy hq0 D (fromUnitTorus w)
  have hp_le : lpDiscrepancy p (D.torusShift w) ≤ shiftedLpDiscrepancy p D := by
    simpa [PeriodicPointSet.shift_def] using
      lpDiscrepancy_shift_le_shiftedLpDiscrepancy hp0 D (fromUnitTorus w)
  exact (lpDiscrepancy_one_le_rpow_mul_rpow hq0 hq1 hp (D.torusShift w)).trans
    (mul_le_mul (Real.rpow_le_rpow (lpDiscrepancy_nonneg q _) hq_le he1)
      (Real.rpow_le_rpow (lpDiscrepancy_nonneg p _) hp_le he2)
      (Real.rpow_nonneg (lpDiscrepancy_nonneg p _) _)
      (Real.rpow_nonneg (shiftedLpDiscrepancy_nonneg hq0 D) _))

/-- Endpoint log-convexity interpolation ($0 < q < 1$):
$L_1^*[\mathscr{D}] \le (L_q^*[\mathscr{D}])^q (L_\infty^*[\mathscr{D}])^{1 - q}$. -/
theorem shiftedLpDiscrepancy_one_le_rpow_mul_shiftedLinfDiscrepancy_rpow {d : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (D : PeriodicPointSet d) :
    shiftedLpDiscrepancy 1 D ≤
      shiftedLpDiscrepancy q D ^ q * shiftedLinfDiscrepancy D ^ (1 - q) := by
  rw [shiftedLpDiscrepancy_def]
  refine csSup_le ⟨lpDiscrepancy 1 (D.torusShift 0), 0, rfl⟩ ?_
  rintro _ ⟨w, rfl⟩
  have hpt (Y : Fin d → ℝ) (hY : Y ∈ Set.Icc (0 : Fin d → ℝ) 1) :
      |distLocalDiscrepancy (D.torusShift w) Y| ≤
        |distLocalDiscrepancy (D.torusShift w) Y| ^ q * shiftedLinfDiscrepancy D ^ (1 - q) := by
    have hsplit : |distLocalDiscrepancy (D.torusShift w) Y| =
        |distLocalDiscrepancy (D.torusShift w) Y| ^ q *
          |distLocalDiscrepancy (D.torusShift w) Y| ^ (1 - q) := by
      rw [← Real.rpow_add' (abs_nonneg _) (by norm_num), add_sub_cancel, Real.rpow_one]
    have hle : |distLocalDiscrepancy (D.torusShift w) Y| ≤ shiftedLinfDiscrepancy D :=
      (abs_distLocalDiscrepancy_le_linfDiscrepancy (D.torusShift w) hY).trans (by
        simpa [PeriodicPointSet.shift_def] using
          linfDiscrepancy_shift_le_shiftedLinfDiscrepancy D (fromUnitTorus w))
    exact hsplit.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hle (by linarith)) (Real.rpow_nonneg (abs_nonneg _) _))
  have hint := setIntegral_mono_on (integrableOn_distLocalDiscrepancy (D.torusShift w)).abs
    ((integrableOn_rpow_abs_distLocalDiscrepancy hq0 (D.torusShift w)).mul_const _)
    (measurableSet_Icc_zero_one (Fin d)) hpt
  rw [← lpDiscrepancy_one_eq_integral, integral_mul_const,
    ← lpDiscrepancy_rpow_eq_integral hq0 (D.torusShift w)] at hint
  have hq_le : lpDiscrepancy q (D.torusShift w) ≤ shiftedLpDiscrepancy q D := by
    simpa [PeriodicPointSet.shift_def] using
      lpDiscrepancy_shift_le_shiftedLpDiscrepancy hq0 D (fromUnitTorus w)
  exact hint.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (lpDiscrepancy_nonneg q _) hq_le hq0.le)
    (Real.rpow_nonneg (shiftedLinfDiscrepancy_nonneg D) _))

/-- Sharp repaired upper-bound constant in Lev's equivalence:
$4^d - 2^d$ for $1 \le q$ and $(4^d - 2^d)^{1/q} 3^{d/q - d}$ for $0 < q < 1$. -/
noncomputable def levEquivSharpConst (d : ℕ) (q : ℝ) : ℝ :=
  if 1 ≤ q then (4 : ℝ) ^ d - (2 : ℝ) ^ d
  else ((4 : ℝ) ^ d - (2 : ℝ) ^ d) ^ (1 / q) * (3 : ℝ) ^ ((d : ℝ) / q - (d : ℝ))

/-- Definitional unfolding of `levEquivSharpConst`. -/
theorem levEquivSharpConst_def (d : ℕ) (q : ℝ) :
    levEquivSharpConst d q =
      if 1 ≤ q then (4 : ℝ) ^ d - (2 : ℝ) ^ d
      else ((4 : ℝ) ^ d - (2 : ℝ) ^ d) ^ (1 / q) * (3 : ℝ) ^ ((d : ℝ) / q - (d : ℝ)) := rfl

/-- Evaluation of `levEquivSharpConst d q` for $1 \le q$. -/
@[simp] theorem levEquivSharpConst_of_one_le (d : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    levEquivSharpConst d q = (4 : ℝ) ^ d - (2 : ℝ) ^ d := ite_eq_left hq

/-- Evaluation of `levEquivSharpConst d q` for $q < 1$. -/
@[simp] theorem levEquivSharpConst_of_lt_one (d : ℕ) {q : ℝ} (hq : q < 1) :
    levEquivSharpConst d q =
      ((4 : ℝ) ^ d - (2 : ℝ) ^ d) ^ (1 / q) * (3 : ℝ) ^ ((d : ℝ) / q - (d : ℝ)) :=
  ite_eq_right (not_le.mpr hq)

/-- Pure-power repaired upper-bound constant in Lev's equivalence:
$4^d$ for $1 \le q$ and $4^{d/q} 3^{d/q - d}$ for $0 < q < 1$. -/
noncomputable def levEquivPowerConst (d : ℕ) (q : ℝ) : ℝ :=
  if 1 ≤ q then (4 : ℝ) ^ d
  else (4 : ℝ) ^ ((d : ℝ) / q) * (3 : ℝ) ^ ((d : ℝ) / q - (d : ℝ))

/-- Definitional unfolding of `levEquivPowerConst`. -/
theorem levEquivPowerConst_def (d : ℕ) (q : ℝ) :
    levEquivPowerConst d q =
      if 1 ≤ q then (4 : ℝ) ^ d
      else (4 : ℝ) ^ ((d : ℝ) / q) * (3 : ℝ) ^ ((d : ℝ) / q - (d : ℝ)) := rfl

/-- Evaluation of `levEquivPowerConst d q` for $1 \le q$. -/
@[simp] theorem levEquivPowerConst_of_one_le (d : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    levEquivPowerConst d q = (4 : ℝ) ^ d := ite_eq_left hq

/-- Evaluation of `levEquivPowerConst d q` for $q < 1$. -/
@[simp] theorem levEquivPowerConst_of_lt_one (d : ℕ) {q : ℝ} (hq : q < 1) :
    levEquivPowerConst d q = (4 : ℝ) ^ ((d : ℝ) / q) * (3 : ℝ) ^ ((d : ℝ) / q - (d : ℝ)) :=
  ite_eq_right (not_le.mpr hq)

/-- Upper-bound constant $(5/2)^d$ ($1 \le q$) and $(5/2)^{d/q} 3^{d/q - d}$ ($0 < q < 1$) from the
source paper, valid in dimensions $d \le 1$. -/
noncomputable def levPaperConst (d : ℕ) (q : ℝ) : ℝ :=
  if 1 ≤ q then (5 / 2 : ℝ) ^ d
  else (5 / 2 : ℝ) ^ ((d : ℝ) / q) * (3 : ℝ) ^ ((d : ℝ) / q - (d : ℝ))

/-- Definitional unfolding of `levPaperConst`. -/
theorem levPaperConst_def (d : ℕ) (q : ℝ) :
    levPaperConst d q =
      if 1 ≤ q then (5 / 2 : ℝ) ^ d
      else (5 / 2 : ℝ) ^ ((d : ℝ) / q) * (3 : ℝ) ^ ((d : ℝ) / q - (d : ℝ)) := rfl

/-- Evaluation of `levPaperConst d q` for $1 \le q$. -/
@[simp] theorem levPaperConst_of_one_le (d : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    levPaperConst d q = (5 / 2 : ℝ) ^ d := ite_eq_left hq

/-- Evaluation of `levPaperConst d q` for $q < 1$. -/
@[simp] theorem levPaperConst_of_lt_one (d : ℕ) {q : ℝ} (hq : q < 1) :
    levPaperConst d q = (5 / 2 : ℝ) ^ ((d : ℝ) / q) * (3 : ℝ) ^ ((d : ℝ) / q - (d : ℝ)) :=
  ite_eq_right (not_le.mpr hq)

/-- Lower bound in Lev's equivalence: $3^{-d} L_q^*[\mathscr{D}] \le L_\infty[\mathscr{D}]$ for
all $q > 0$. -/
theorem lev_equivalence_lower {d : ℕ} {q : ℝ} (hq : 0 < q) (D : PeriodicPointSet d) :
    (3 : ℝ) ^ (-(d : ℤ)) * shiftedLpDiscrepancy q D ≤ linfDiscrepancy D := by
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
  have hle := (shiftedLpDiscrepancy_le_shiftedLinfDiscrepancy hq D).trans
    (shiftedLinfDiscrepancy_le_three_pow_mul_linfDiscrepancy D)
  rw [zpow_neg, zpow_natCast]
  exact (inv_mul_le_iff₀ h3pos).mpr hle

private theorem linfDiscrepancy_le_sharpConst_mul_of_one_le {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (D : PeriodicPointSet d) :
    linfDiscrepancy D ≤ ((4 : ℝ) ^ d - (2 : ℝ) ^ d) * shiftedLpDiscrepancy q D := by
  classical
  have h1 := linfDiscrepancy_le_sum_two_pow_mul_shiftedPartialMean D
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin d)))] at h1
  simp only [Finset.card_empty, pow_zero, shiftedPartialMean_empty, mul_zero, zero_add] at h1
  have hterm : ∀ J ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅,
      (2 : ℝ) ^ J.card * shiftedPartialMean J D ≤ (2 : ℝ) ^ d * shiftedLpDiscrepancy q D := by
    intro J _
    have h2 := two_zpow_mul_shiftedPartialMean_le_shiftedLpDiscrepancy hq D J
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((J.card : ℤ) - (d : ℤ)) := by positivity
    have h2' : shiftedPartialMean J D ≤
        (2 : ℝ) ^ ((d : ℤ) - (J.card : ℤ)) * shiftedLpDiscrepancy q D := by
      calc shiftedPartialMean J D
          = ((2 : ℝ) ^ ((J.card : ℤ) - (d : ℤ)))⁻¹ *
              ((2 : ℝ) ^ ((J.card : ℤ) - (d : ℤ)) * shiftedPartialMean J D) := by
            rw [inv_mul_cancel_left₀ hpos.ne']
        _ ≤ ((2 : ℝ) ^ ((J.card : ℤ) - (d : ℤ)))⁻¹ * shiftedLpDiscrepancy q D :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
        _ = (2 : ℝ) ^ ((d : ℤ) - (J.card : ℤ)) * shiftedLpDiscrepancy q D := by
            rw [← zpow_neg, neg_sub]
    calc (2 : ℝ) ^ J.card * shiftedPartialMean J D
        ≤ (2 : ℝ) ^ J.card * ((2 : ℝ) ^ ((d : ℤ) - (J.card : ℤ)) * shiftedLpDiscrepancy q D) :=
          mul_le_mul_of_nonneg_left h2' (by positivity)
      _ = (2 : ℝ) ^ d * shiftedLpDiscrepancy q D := by
          rw [← mul_assoc, ← zpow_natCast (2 : ℝ) J.card,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_sub_cancel, zpow_natCast]
  calc linfDiscrepancy D
      ≤ ∑ J ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅,
          (2 : ℝ) ^ J.card * shiftedPartialMean J D := h1
    _ ≤ ∑ _ ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅,
          (2 : ℝ) ^ d * shiftedLpDiscrepancy q D := Finset.sum_le_sum hterm
    _ = ((4 : ℝ) ^ d - (2 : ℝ) ^ d) * shiftedLpDiscrepancy q D := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_two_pow),
          Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
          show (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d by rw [← mul_pow]; norm_num]; ring

/-- Lev's equivalence with the sharp repaired constants for all $d \in \mathbb{N}$ and
$0 < q < \infty$. -/
theorem lev_equivalence_sharp {d : ℕ} {q : ℝ} (hq : 0 < q) (D : PeriodicPointSet d) :
    (3 : ℝ) ^ (-(d : ℤ)) * shiftedLpDiscrepancy q D ≤ linfDiscrepancy D ∧
      linfDiscrepancy D ≤ levEquivSharpConst d q * shiftedLpDiscrepancy q D := by
  refine ⟨lev_equivalence_lower hq D, ?_⟩
  by_cases hq1 : 1 ≤ q
  · rw [levEquivSharpConst_of_one_le d hq1]
    exact linfDiscrepancy_le_sharpConst_mul_of_one_le hq1 D
  · have hql : q < 1 := not_le.mp hq1
    rw [levEquivSharpConst_of_lt_one d hql]
    have h42_nonneg : (0 : ℝ) ≤ (4 : ℝ) ^ d - (2 : ℝ) ^ d := by
      have hle : (2 : ℝ) ^ d ≤ (4 : ℝ) ^ d := pow_le_pow_left₀ zero_le_two (by norm_num) d
      linarith
    by_cases hL0 : linfDiscrepancy D = 0
    · rw [hL0]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h42_nonneg _)
        (Real.rpow_nonneg zero_le_three _)) (shiftedLpDiscrepancy_nonneg hq D)
    · have hLpos : 0 < linfDiscrepancy D :=
        lt_of_le_of_ne (linfDiscrepancy_nonneg D) (Ne.symm hL0)
      have h1 := linfDiscrepancy_le_sharpConst_mul_of_one_le le_rfl D
      have hinterp := shiftedLpDiscrepancy_one_le_rpow_mul_shiftedLinfDiscrepancy_rpow hq hql D
      have h3 := shiftedLinfDiscrepancy_le_three_pow_mul_linfDiscrepancy D
      have hpow_le : linfDiscrepancy D ≤
          (((4 : ℝ) ^ d - (2 : ℝ) ^ d) * (3 : ℝ) ^ ((d : ℝ) * (1 - q)) *
            shiftedLpDiscrepancy q D ^ q) * linfDiscrepancy D ^ (1 - q) := by
        calc linfDiscrepancy D
            ≤ ((4 : ℝ) ^ d - (2 : ℝ) ^ d) *
                (shiftedLpDiscrepancy q D ^ q * shiftedLinfDiscrepancy D ^ (1 - q)) :=
              h1.trans (mul_le_mul_of_nonneg_left hinterp h42_nonneg)
          _ ≤ ((4 : ℝ) ^ d - (2 : ℝ) ^ d) *
                (shiftedLpDiscrepancy q D ^ q * ((3 : ℝ) ^ d * linfDiscrepancy D) ^ (1 - q)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (shiftedLinfDiscrepancy_nonneg D) h3 (by linarith))
                (Real.rpow_nonneg (shiftedLpDiscrepancy_nonneg hq D) _)) h42_nonneg
          _ = (((4 : ℝ) ^ d - (2 : ℝ) ^ d) * (3 : ℝ) ^ ((d : ℝ) * (1 - q)) *
                shiftedLpDiscrepancy q D ^ q) * linfDiscrepancy D ^ (1 - q) := by
              rw [Real.mul_rpow (by positivity) hLpos.le,
                ← Real.rpow_natCast (3 : ℝ) d, ← Real.rpow_mul zero_le_three]; ring
      have hL1q_pos : 0 < linfDiscrepancy D ^ (1 - q) := Real.rpow_pos_of_pos hLpos (1 - q)
      have hdiv : linfDiscrepancy D ^ q ≤
          ((4 : ℝ) ^ d - (2 : ℝ) ^ d) * (3 : ℝ) ^ ((d : ℝ) * (1 - q)) *
            shiftedLpDiscrepancy q D ^ q := by
        have hmul : linfDiscrepancy D ^ q * linfDiscrepancy D ^ (1 - q) = linfDiscrepancy D := by
          rw [← Real.rpow_add hLpos, add_sub_cancel, Real.rpow_one]
        exact le_of_mul_le_mul_right (by simpa only [hmul] using hpow_le) hL1q_pos
      have hfinal := Real.rpow_le_rpow (Real.rpow_pos_of_pos hLpos q).le hdiv
        (div_nonneg zero_le_one hq.le)
      rw [← Real.rpow_mul hLpos.le, mul_one_div_cancel hq.ne', Real.rpow_one,
        Real.mul_rpow (mul_nonneg h42_nonneg (Real.rpow_nonneg zero_le_three _))
          (Real.rpow_nonneg (shiftedLpDiscrepancy_nonneg hq D) _),
        Real.mul_rpow h42_nonneg (Real.rpow_nonneg zero_le_three _),
        ← Real.rpow_mul zero_le_three, ← Real.rpow_mul (shiftedLpDiscrepancy_nonneg hq D),
        mul_one_div_cancel hq.ne', Real.rpow_one] at hfinal
      rwa [show (d : ℝ) * (1 - q) * (1 / q) = (d : ℝ) / q - (d : ℝ) by field_simp [hq.ne']]
        at hfinal

private lemma linfDiscrepancy_le_const_mul_of_sharp {d : ℕ} {q : ℝ} (hq : 0 < q)
    (D : PeriodicPointSet d) {c : ℝ} (hc : (4 : ℝ) ^ d - (2 : ℝ) ^ d ≤ c)
    {C : ℝ} (hC : C = if 1 ≤ q then c else c ^ (1 / q) * (3 : ℝ) ^ ((d : ℝ) / q - (d : ℝ))) :
    (3 : ℝ) ^ (-(d : ℤ)) * shiftedLpDiscrepancy q D ≤ linfDiscrepancy D ∧
      linfDiscrepancy D ≤ C * shiftedLpDiscrepancy q D := by
  obtain ⟨hl, hu⟩ := lev_equivalence_sharp hq D
  refine ⟨hl, hu.trans (mul_le_mul_of_nonneg_right ?_ (shiftedLpDiscrepancy_nonneg hq D))⟩
  have h42_nonneg : (0 : ℝ) ≤ (4 : ℝ) ^ d - (2 : ℝ) ^ d := by
    have hle : (2 : ℝ) ^ d ≤ (4 : ℝ) ^ d := pow_le_pow_left₀ zero_le_two (by norm_num) d
    linarith
  rw [hC]; by_cases hq1 : 1 ≤ q
  · rw [levEquivSharpConst_of_one_le d hq1, ite_eq_left hq1]; exact hc
  · rw [levEquivSharpConst_of_lt_one d (not_le.mp hq1), ite_eq_right hq1]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow h42_nonneg hc (div_nonneg zero_le_one hq.le))
      (Real.rpow_nonneg zero_le_three _)

/-- Lev's equivalence with pure-power upper-bound constants for all $d \in \mathbb{N}$ and
$0 < q < \infty$. -/
theorem lev_equivalence {d : ℕ} {q : ℝ} (hq : 0 < q) (D : PeriodicPointSet d) :
    (3 : ℝ) ^ (-(d : ℤ)) * shiftedLpDiscrepancy q D ≤ linfDiscrepancy D ∧
      linfDiscrepancy D ≤ levEquivPowerConst d q * shiftedLpDiscrepancy q D := by
  have hC : levEquivPowerConst d q = if 1 ≤ q then (4 : ℝ) ^ d
      else ((4 : ℝ) ^ d) ^ (1 / q) * (3 : ℝ) ^ ((d : ℝ) / q - (d : ℝ)) := by
    rw [levEquivPowerConst_def]; split_ifs with hq1 <;> [rfl;
      rw [← Real.rpow_natCast (4 : ℝ) d, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), mul_one_div]]
  exact linfDiscrepancy_le_const_mul_of_sharp hq D (sub_le_self _ (by positivity)) hC

/-- In dimensions $d \le 1$, Lev's equivalence holds with the paper's constant
`levPaperConst d q`. -/
theorem lev_equivalence_paperConst_of_le_one {d : ℕ} (hd : d ≤ 1) {q : ℝ} (hq : 0 < q)
    (D : PeriodicPointSet d) :
    (3 : ℝ) ^ (-(d : ℤ)) * shiftedLpDiscrepancy q D ≤ linfDiscrepancy D ∧
      linfDiscrepancy D ≤ levPaperConst d q * shiftedLpDiscrepancy q D := by
  have hC : levPaperConst d q = if 1 ≤ q then (5 / 2 : ℝ) ^ d
      else ((5 / 2 : ℝ) ^ d) ^ (1 / q) * (3 : ℝ) ^ ((d : ℝ) / q - (d : ℝ)) := by
    rw [levPaperConst_def]; split_ifs with hq1 <;> [rfl;
      rw [← Real.rpow_natCast (5 / 2 : ℝ) d,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 2), mul_one_div]]
  exact linfDiscrepancy_le_const_mul_of_sharp hq D (by interval_cases d <;> norm_num) hC


end Papers.arxiv_2309_01547
