module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vakhtang Tsagareishvili, Giorgi Tutberidze,
   Giorgi Cagareishvili, "Unconditional convergence of general Fourier series",
   arXiv:2310.02194v2, https://arxiv.org/abs/2310.02194v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.WalshBasis
public import Papers.arxiv_2310_02194.ClassicalSystems
public import Papers.arxiv_2310_02194.Defs

import PaperLib.NumericalAnalysis.QuasiMonteCarlo.Digits
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Walsh System Instantiation of Theorem 4.1

This module formalizes the Walsh-system remark in Section 4 (`\eqref{eq35}`) of
Vakhtang Tsagareishvili, Giorgi Tutberidze, and Giorgi Cagareishvili, *Unconditional convergence of
general Fourier series* (`arXiv:2310.02194`), under standard Lean axioms on canonical `Mathlib`,
`PaperLib.NumericalAnalysis.QuasiMonteCarlo.WalshBasis`, `Papers.«arxiv-2310.02194».Defs`,
and `Papers.«arxiv-2310.02194».ClassicalSystems` carriers.

## Main declarations

* `Papers.«arxiv-2310.02194».walshSystem`: the base-`2` Paley–Walsh system in `L²([0, 1])`,
  defined via `QMC.walsh 2`.
* `Papers.«arxiv-2310.02194».walshSystem_coeFn_ae`: a.e. equality on `[0, 1]` with
  `fun x ↦ (QMC.walsh 2 n x).re`.
* `Papers.«arxiv-2310.02194».orthonormal_walshSystem`: orthonormality of `walshSystem` in
  `L²([0, 1])`.
* `Papers.«arxiv-2310.02194».walshSystem_antiderivative_bound`: Fine's dyadic-cancellation bound
  `|∫₀ˣ walshSystem n(u) du| ≤ 2 / (n + 1)` uniformly in `x ∈ [0, 1]`.
* `Papers.«arxiv-2310.02194».walshSystem_meanAntiderivativeNorm_bounded`: uniform boundedness of
  `meanAntiderivativeNorm walshSystem a n` for `ε ∈ (0, 1)` and `a ∈ ℓ_{2 - ε}` (`\eqref{eq35}`).

## Source correspondence

* Section 4, proof of Theorem 4.1 (Walsh system remark, `\eqref{eq35}`): `walshSystem`,
  `orthonormal_walshSystem`, `walshSystem_antiderivative_bound`,
  `walshSystem_meanAntiderivativeNorm_bounded`.
-/

public section

namespace Papers.arxiv_2310_02194

open MeasureTheory Set Filter
open scoped NNReal ENNReal

private lemma walshRoot_two : QMC.walshRoot 2 = -1 := by
  rw [QMC.walshRoot_def]
  have h : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private noncomputable def walshFun (n : ℕ) (x : ℝ) : ℝ :=
  (QMC.walsh 2 n x).re

private lemma ofReal_walshFun (n : ℕ) (x : ℝ) :
    (walshFun n x : ℂ) = QMC.walsh 2 n x := by
  dsimp [walshFun]
  have hreal : ∃ r : ℝ, QMC.walsh 2 n x = (r : ℂ) := by
    refine ⟨∏ j ∈ Finset.range (QMC.digitLen 2 n),
      (-1 : ℝ) ^ (QMC.digit 2 n j * QMC.realDigit 2 x j), ?_⟩
    rw [QMC.walsh_def, walshRoot_two]
    push_cast
    rfl
  obtain ⟨r, hr⟩ := hreal
  rw [hr, Complex.ofReal_re]

private lemma abs_walshFun (n : ℕ) (x : ℝ) : |walshFun n x| = 1 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_walshFun, QMC.norm_walsh]

private lemma star_walsh_two (n : ℕ) (x : ℝ) :
    star (QMC.walsh 2 n x) = (walshFun n x : ℂ) := by
  rw [← ofReal_walshFun, Complex.star_def, Complex.conj_ofReal]

private lemma walshFun_zero (x : ℝ) : walshFun 0 x = 1 := by
  simp [walshFun, QMC.walsh_zero]

private lemma memLp_walshFun (n : ℕ) : MemLp (walshFun n) 2 unitMeasure := by
  have hfin : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  have hint_c : Integrable (QMC.walsh 2 n) unitMeasure := by
    rw [unitMeasure_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (QMC.intervalIntegrable_walsh (by norm_num : 1 < 2))
  have haesm : AEStronglyMeasurable (walshFun n) unitMeasure :=
    Complex.continuous_re.comp_aestronglyMeasurable hint_c.aestronglyMeasurable
  refine (memLp_top_of_bound haesm 1 (Filter.Eventually.of_forall fun x ↦ ?_)).mono_exponent
    (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)
  rw [Real.norm_eq_abs, abs_walshFun]

/-- The base-`2` orthonormal Walsh system on `[0, 1]` in `L²([0, 1])`, constructed from
`QMC.walsh 2`. -/
noncomputable def walshSystem (n : ℕ) : L2Unit :=
  (memLp_walshFun n).toLp (walshFun n)

private lemma walshSystem_coeFn_ae' (n : ℕ) :
    (walshSystem n : ℝ → ℝ) =ᵐ[unitMeasure] walshFun n :=
  (memLp_walshFun n).coeFn_toLp

/-- A.e. agreement on `[0, 1]` between `walshSystem n` and `(QMC.walsh 2 n ·).re`. -/
lemma walshSystem_coeFn_ae (n : ℕ) :
    (walshSystem n : ℝ → ℝ) =ᵐ[unitMeasure] fun x ↦ (QMC.walsh 2 n x).re :=
  walshSystem_coeFn_ae' n

private lemma intervalIntegrable_walshFun (n : ℕ) :
    IntervalIntegrable (walshFun n) MeasureTheory.volume 0 1 := by
  have hfin : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  have hint : Integrable (walshFun n) unitMeasure := (memLp_walshFun n).integrable one_le_two
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn, ← unitMeasure_eq_Ioc]
  exact hint

private lemma integral_subinterval_walsh_eq_of_ae {f g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hae : f =ᵐ[unitMeasure] g) : ∫ u in (0 : ℝ)..x, f u = ∫ u in (0 : ℝ)..x, g u := by
  rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
  have hsub : MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) x) ≤ unitMeasure := by
    rw [unitMeasure_eq_Ioc]
    exact MeasureTheory.Measure.restrict_mono (Set.Ioc_subset_Ioc_right hx.2) le_rfl
  exact MeasureTheory.integral_congr_ae (MeasureTheory.ae_mono hsub hae)

/-- Orthonormality of `walshSystem` in `L²([0, 1])`. -/
theorem orthonormal_walshSystem : Orthonormal ℝ walshSystem := by
  have hinner : ∀ m n : ℕ, inner ℝ (walshSystem m) (walshSystem n) = if m = n then 1 else 0 := by
    intro m n
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x ↦ inner ℝ ((walshSystem m : ℝ → ℝ) x) ((walshSystem n : ℝ → ℝ) x))
        =ᵐ[unitMeasure] fun x ↦ walshFun m x * walshFun n x := by
      filter_upwards [walshSystem_coeFn_ae' m, walshSystem_coeFn_ae' n] with x hm hn
      rw [hm, hn, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [MeasureTheory.integral_congr_ae hae, unitMeasure_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    have hfun : (fun x ↦ ((walshFun m x * walshFun n x : ℝ) : ℂ)) =
        fun x ↦ QMC.walsh 2 m x * star (QMC.walsh 2 n x) := by
      ext x
      rw [Complex.ofReal_mul, ofReal_walshFun, star_walsh_two]
    rw [hfun, QMC.walsh_orthonormal (by norm_num : 1 < 2) m n]
    split_ifs <;> simp
  refine ⟨fun n ↦ ?_, fun {m n} hmn ↦ ?_⟩
  · have h1 := hinner n n
    simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg (walshSystem n)]
  · exact (hinner m n).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hmn)

private lemma integral_walshFun_dyadic_cell_eq_zero {n : ℕ} (hn : 1 ≤ n) {c : ℕ}
    (hc : c < 2 ^ Nat.log 2 n) :
    ∫ u in ((c : ℝ) / (2 : ℝ) ^ Nat.log 2 n)..(((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ Nat.log 2 n),
      walshFun n u = 0 := by
  set d := Nat.log 2 n
  set k' := n - 2 ^ d
  have h2d_le : 2 ^ d ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hk'_lt : k' < 2 ^ d := by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
    omega
  have hn_eq : n = 1 * 2 ^ d + k' := by omega
  set a₀ : ℝ := (c : ℝ) / (2 : ℝ) ^ d
  set mid : ℝ := ((c * 2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (d + 1)
  set b₀ : ℝ := ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d
  have hb₀_cast : b₀ = ((c + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ d := rfl
  have ha₀_eq : a₀ = ((c * 2 + 0 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (d + 1) := by
    dsimp [a₀]; rw [pow_succ]; push_cast; ring
  have hmid_eq : mid = ((c * 2 + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (d + 1) := rfl
  have hb₀_eq : b₀ = ((c * 2 + 1 + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (d + 1) := by
    dsimp [b₀]; rw [pow_succ]; push_cast; ring
  have ha_mid : a₀ ≤ mid := by
    rw [ha₀_eq, hmid_eq]; gcongr; norm_num
  have hmid_b : mid ≤ b₀ := by
    rw [hmid_eq, hb₀_eq]; gcongr; omega
  have ha0 : 0 ≤ a₀ := by dsimp [a₀]; positivity
  have hb1 : b₀ ≤ 1 := by
    dsimp [b₀]
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : c + 1 ≤ 2 ^ d)
  have hint_all := intervalIntegrable_walshFun n
  have hint1 : IntervalIntegrable (walshFun n) MeasureTheory.volume a₀ mid := by
    refine hint_all.mono_set ?_
    rw [Set.uIcc_of_le ha_mid, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc ha0 (hmid_b.trans hb1)
  have hint2 : IntervalIntegrable (walshFun n) MeasureTheory.volume mid b₀ := by
    refine hint_all.mono_set ?_
    rw [Set.uIcc_of_le hmid_b, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc (ha0.trans ha_mid) hb1
  let w : ℝ :=
    (∏ j ∈ Finset.range d,
      QMC.walshRoot 2 ^ (QMC.digit 2 k' j * QMC.digit 2 c (d - 1 - j))).re
  have hleft_const : Set.EqOn (walshFun n) (fun _ ↦ w) (Set.Ico a₀ mid) := by
    intro u hu
    have hu_full1 : (c : ℝ) / ((2 : ℕ) : ℝ) ^ d ≤ u := by
      simpa using hu.1
    have hu_full2 : u < ((c + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ d := by
      rw [← hb₀_cast]; exact lt_of_lt_of_le hu.2 hmid_b
    have hmul : QMC.walsh 2 n u = QMC.walsh 2 (1 * 2 ^ d) u * QMC.walsh 2 k' u := by
      conv_lhs => rw [hn_eq]
      exact QMC.walsh_mul_top_digit (by norm_num : 1 < 2) hk'_lt u
    have htop : QMC.walsh 2 (1 * 2 ^ d) u = 1 := by
      have hu1 : ((c * 2 + 0 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (d + 1) ≤ u := by
        rw [← ha₀_eq]; exact hu.1
      have hu2 : u < ((c * 2 + 0 + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (d + 1) := by
        rw [← hmid_eq]; exact hu.2
      rw [QMC.walsh_single_digit_cell (by norm_num : 1 < 2) (by norm_num) (by norm_num) hu1 hu2]
      simp
    have hlow : QMC.walsh 2 k' u =
        ∏ j ∈ Finset.range d,
          QMC.walshRoot 2 ^ (QMC.digit 2 k' j * QMC.digit 2 c (d - 1 - j)) :=
      QMC.walsh_eq_on_cell (by norm_num : 1 < 2) hk'_lt hu_full1 hu_full2
    dsimp [walshFun, w]
    rw [hmul, htop, one_mul, hlow]
  have hright_const : Set.EqOn (walshFun n) (fun _ ↦ -w) (Set.Ico mid b₀) := by
    intro u hu
    have hu_full1 : (c : ℝ) / ((2 : ℕ) : ℝ) ^ d ≤ u := by
      simpa using le_trans ha_mid hu.1
    have hu_full2 : u < ((c + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ d := by
      rw [← hb₀_cast]; exact hu.2
    have hmul : QMC.walsh 2 n u = QMC.walsh 2 (1 * 2 ^ d) u * QMC.walsh 2 k' u := by
      conv_lhs => rw [hn_eq]
      exact QMC.walsh_mul_top_digit (by norm_num : 1 < 2) hk'_lt u
    have htop : QMC.walsh 2 (1 * 2 ^ d) u = -1 := by
      have hu1 : ((c * 2 + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (d + 1) ≤ u := by
        rw [← hmid_eq]; exact hu.1
      have hu2 : u < ((c * 2 + 1 + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (d + 1) := by
        rw [← hb₀_eq]; exact hu.2
      rw [QMC.walsh_single_digit_cell (by norm_num : 1 < 2) (by norm_num) (by norm_num) hu1 hu2]
      simp [walshRoot_two]
    have hlow : QMC.walsh 2 k' u =
        ∏ j ∈ Finset.range d,
          QMC.walshRoot 2 ^ (QMC.digit 2 k' j * QMC.digit 2 c (d - 1 - j)) :=
      QMC.walsh_eq_on_cell (by norm_num : 1 < 2) hk'_lt hu_full1 hu_full2
    dsimp [walshFun, w]
    rw [hmul, htop, neg_one_mul, hlow, Complex.neg_re]
  have hint_left : ∫ u in a₀..mid, walshFun n u = (mid - a₀) * w := by
    rw [intervalIntegral.integral_of_le ha_mid, ← integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico hleft_const, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le ha_mid]
  have hint_right : ∫ u in mid..b₀, walshFun n u = (b₀ - mid) * (-w) := by
    rw [intervalIntegral.integral_of_le hmid_b, ← integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico hright_const, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le hmid_b]
  have hlen : b₀ - mid = mid - a₀ := by
    rw [ha₀_eq, hmid_eq, hb₀_eq]
    push_cast
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hint_left, hint_right, hlen]
  ring

private lemma integral_walshFun_prefix_cells_eq_zero {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (hm : m ≤ 2 ^ Nat.log 2 n) :
    ∫ u in (0 : ℝ)..((m : ℝ) / (2 : ℝ) ^ Nat.log 2 n), walshFun n u = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    set d := Nat.log 2 n
    have hprev := ih (Nat.le_of_lt hm)
    have hcell := integral_walshFun_dyadic_cell_eq_zero hn (c := m) hm
    have hint_all := intervalIntegrable_walshFun n
    have hle1 : (0 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ d := by positivity
    have hle2 : (m : ℝ) / (2 : ℝ) ^ d ≤ ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d := by gcongr; omega
    have hle3 : ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hm
    have hint1 : IntervalIntegrable (walshFun n) MeasureTheory.volume 0
        ((m : ℝ) / (2 : ℝ) ^ d) := by
      refine hint_all.mono_set ?_
      rw [Set.uIcc_of_le hle1, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc le_rfl (hle2.trans hle3)
    have hint2 : IntervalIntegrable (walshFun n) MeasureTheory.volume
        ((m : ℝ) / (2 : ℝ) ^ d) (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d) := by
      refine hint_all.mono_set ?_
      rw [Set.uIcc_of_le hle2, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc hle1 hle3
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hprev, hcell, zero_add]

/-- Uniform antiderivative decay `|∫₀ˣ walshSystem n(u) du| ≤ C / (n + 1)` on `[0, 1]`
(Fine's dyadic-cancellation bound with `C = 2`). -/
theorem walshSystem_antiderivative_bound :
    ∃ C : ℝ, ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |∫ u in (0 : ℝ)..x, (walshSystem n : ℝ → ℝ) u| ≤ C / ((n : ℝ) + 1) := by
  refine ⟨2, fun n x hx ↦ ?_⟩
  rw [integral_subinterval_walsh_eq_of_ae hx (walshSystem_coeFn_ae' n)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∫ u in (0 : ℝ)..x, walshFun 0 u = x := by
      have hfun : ∫ u in (0 : ℝ)..x, walshFun 0 u = ∫ _ in (0 : ℝ)..x, (1 : ℝ) :=
        intervalIntegral.integral_congr fun u _ ↦ walshFun_zero u
      rw [hfun]
      simp
    rw [h0, abs_of_nonneg hx.1, Nat.cast_zero, zero_add, div_one]
    exact hx.2.trans (by norm_num)
  · set d := Nat.log 2 n
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hn_lt : n < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have hbound : 1 / (2 : ℝ) ^ d ≤ 2 / ((n : ℝ) + 1) := by
      have hnat : n + 1 ≤ 2 * 2 ^ d := by
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
        omega
      have hreal : (n : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ d := by exact_mod_cast hnat
      rw [div_le_div_iff₀ h2d_pos (by positivity)]
      linarith
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · have hfull : ∫ u in (0 : ℝ)..((2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ d, walshFun n u = 0 :=
        integral_walshFun_prefix_cells_eq_zero hn (2 ^ d) le_rfl
      have hdiv1 : ((2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ d = 1 := by
        push_cast; exact div_self h2d_pos.ne'
      rw [hdiv1] at hfull
      rw [hfull, abs_zero]
      positivity
    · set c₀ := Nat.floor (x * (2 : ℝ) ^ d)
      have hc₀_lt : c₀ < 2 ^ d := by
        rw [Nat.floor_lt (mul_nonneg hx.1 h2d_pos.le)]
        calc x * (2 : ℝ) ^ d < 1 * (2 : ℝ) ^ d := mul_lt_mul_of_pos_right hx1 h2d_pos
          _ = ((2 ^ d : ℕ) : ℝ) := by push_cast; ring
      have hc₀_le_x : (c₀ : ℝ) / (2 : ℝ) ^ d ≤ x := by
        rw [div_le_iff₀ h2d_pos]
        exact Nat.floor_le (mul_nonneg hx.1 h2d_pos.le)
      have hx_lt_succ : x < ((c₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d := by
        rw [lt_div_iff₀ h2d_pos]
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (x * (2 : ℝ) ^ d)
      have hpref : ∫ u in (0 : ℝ)..((c₀ : ℝ) / (2 : ℝ) ^ d), walshFun n u = 0 :=
        integral_walshFun_prefix_cells_eq_zero hn c₀ hc₀_lt.le
      have hint_all := intervalIntegrable_walshFun n
      have hint1 : IntervalIntegrable (walshFun n) MeasureTheory.volume 0
          ((c₀ : ℝ) / (2 : ℝ) ^ d) := by
        refine hint_all.mono_set ?_
        rw [Set.uIcc_of_le (by positivity), Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc le_rfl (hc₀_le_x.trans hx.2)
      have hint2 : IntervalIntegrable (walshFun n) MeasureTheory.volume
          ((c₀ : ℝ) / (2 : ℝ) ^ d) x := by
        refine hint_all.mono_set ?_
        rw [Set.uIcc_of_le hc₀_le_x, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc (by positivity) hx.2
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hpref, zero_add]
      have habs_int : |∫ u in ((c₀ : ℝ) / (2 : ℝ) ^ d)..x, walshFun n u| ≤
          x - (c₀ : ℝ) / (2 : ℝ) ^ d := by
        calc |∫ u in ((c₀ : ℝ) / (2 : ℝ) ^ d)..x, walshFun n u|
            ≤ ∫ u in ((c₀ : ℝ) / (2 : ℝ) ^ d)..x, |walshFun n u| :=
              intervalIntegral.abs_integral_le_integral_abs hc₀_le_x
          _ = ∫ _ in ((c₀ : ℝ) / (2 : ℝ) ^ d)..x, (1 : ℝ) :=
              intervalIntegral.integral_congr fun u _ ↦ abs_walshFun n u
          _ = x - (c₀ : ℝ) / (2 : ℝ) ^ d := by simp
      have hdiff_le : x - (c₀ : ℝ) / (2 : ℝ) ^ d ≤ 1 / (2 : ℝ) ^ d := by
        have hEq : ((c₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d - (c₀ : ℝ) / (2 : ℝ) ^ d =
            1 / (2 : ℝ) ^ d := by
          push_cast; ring
        linarith [hx_lt_succ]
      exact habs_int.trans (hdiff_le.trans hbound)

/-- Uniform boundedness of `meanAntiderivativeNorm walshSystem a n` for `a ∈ ℓ_{2 - ε}`
(`ε ∈ (0, 1)`), obtained by applying Theorem 4.1 (`theorem7`). -/
theorem walshSystem_meanAntiderivativeNorm_bounded {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (a : lpSeq (conjP ε)) :
    ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → meanAntiderivativeNorm walshSystem a n ≤ M :=
  theorem7 walshSystem_antiderivative_bound hε a

/-- Uniform boundedness of `meanAntiderivativeNorm walshSystem a n` for `a ∈ ℓ₂`,
obtained by applying Theorem 4.1 (`theorem7_of_lp2`). -/
theorem walshSystem_meanAntiderivativeNorm_bounded_lp2 (a : lpSeq 2) :
    ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → meanAntiderivativeNorm walshSystem a n ≤ M :=
  theorem7_of_lp2 walshSystem_antiderivative_bound a

end Papers.arxiv_2310_02194
