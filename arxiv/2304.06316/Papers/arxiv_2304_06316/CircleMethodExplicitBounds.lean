module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06316.CircleMethodErrBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Explicit Lemma `\ref{b-error-1}` Bounds $\tilde{T}_4$ and $\tilde{T}_5$

This module establishes the explicit error bounds $\tilde{T}_4$ (`explicitErrT4`) on `crankS2`
and $\tilde{T}_5$ (`explicitErrT5`) on `crankTerr` of Lemma `\ref{b-error-1}` (`L948–1049`) of
`main.tex` (`arXiv:2304.06316v1`) for all `2 ≤ k ≤ 12` under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.06316».explicitErrT4`, `Papers.«arxiv-2304.06316».explicitErrT4_def`,
  `Papers.«arxiv-2304.06316».norm_crankS2_le`
- `Papers.«arxiv-2304.06316».explicitErrT5`, `Papers.«arxiv-2304.06316».explicitErrT5_def`,
  `Papers.«arxiv-2304.06316».norm_crankTerr_le`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Lemma `\ref{b-error-1}` (`L948–963`, `L965–1049`):
    `explicitErrT4`, `explicitErrT5`, `norm_crankS2_le`, `norm_crankTerr_le`.

## Formalization notes

In `main.tex` (`L967`, `L971`, `L1037`), the proof uses $\mathrm{Re}(1/z) < p$ on the Farey arc
(which fails at $\Phi = 0$, where $\mathrm{Re}(1/z) = n/p$). In `norm_crankS2_le` we factor $q_1$
out of $C_k(\zeta_c^{ah'}; q_1) - 1$ so the combined $1/(pz)$ coefficient is $k/12 - 2 \le -1 < 0$,
proving Lemma `\ref{b-error-1}` literally for all `2 ≤ k ≤ 12` using only
$\mathrm{Re}(1/z) \ge p/2$.
-/

public section

namespace Papers.arxiv_2304_06316

open Combinatorics Complex Filter Finset MeasureTheory
open scoped BigOperators Real Topology

private lemma fareyArc_mem_bound {p n h : ℕ} (hp1 : 1 ≤ p) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Icc (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p (Nat.sqrt n) : ℝ) +
        (p : ℝ)))))
      (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p (Nat.sqrt n) : ℝ) + (p : ℝ))))) :
    |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hL : (Nat.sqrt n : ℝ) + 1 ≤ (fareyLeftDenom (h : ℤ) p (Nat.sqrt n) : ℝ) + (p : ℝ) := by
    exact_mod_cast lt_fareyLeftDenom_add (h : ℤ) hp1
  have hR : (Nat.sqrt n : ℝ) + 1 ≤ (fareyRightDenom (h : ℤ) p (Nat.sqrt n) : ℝ) + (p : ℝ) := by
    exact_mod_cast lt_fareyRightDenom_add (h : ℤ) hp1
  have h1 : -(1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1))) ≤ Φ := by
    have := one_div_le_one_div_of_le (by positivity : 0 < (p : ℝ) * ((Nat.sqrt n : ℝ) + 1))
      (mul_le_mul_of_nonneg_left hL hp_pos.le)
    linarith [hΦ.1]
  have h2 : Φ ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)) := by
    have := one_div_le_one_div_of_le (by positivity : 0 < (p : ℝ) * ((Nat.sqrt n : ℝ) + 1))
      (mul_le_mul_of_nonneg_left hR hp_pos.le)
    linarith [hΦ.2]
  exact abs_le.mpr ⟨h1, h2⟩

private lemma norm_sum_filter_Icc_sqrt_le (n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    {f : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter P, ‖f p‖ ≤ B) :
    ‖∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter P, f p‖ ≤ Real.sqrt (n : ℝ) * B := by
  have hcard : (((Finset.Icc 1 (Nat.sqrt n)).filter P).card : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hle : ((Finset.Icc 1 (Nat.sqrt n)).filter P).card ≤ Nat.sqrt n :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hsq : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : Nat.sqrt n ^ 2 ≤ n)
    calc (((Finset.Icc 1 (Nat.sqrt n)).filter P).card : ℝ)
        ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hle
      _ = Real.sqrt ((Nat.sqrt n : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
  calc ‖∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter P, f p‖
      ≤ ∑ _p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter P, B :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hf)
    _ = (((Finset.Icc 1 (Nat.sqrt n)).filter P).card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt (n : ℝ) * B := mul_le_mul_of_nonneg_right hcard hB

/-- Explicit bound $\tilde{T}_4(k, c, n)$ for $S_2$ in Lemma `\ref{b-error-1}` (`L953`). -/
noncomputable def explicitErrT4 (k c n : ℕ) : ℝ :=
  (2 : ℝ) ^ (((k : ℝ) + 6) / 4) * Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) *
    (n : ℝ) ^ ((2 - (k : ℝ)) / 4) *
    (constC1 k + 2 * (1 + |Real.cos (Real.pi / (c : ℝ))|) * (1 + constC1 k) * constC2) *
    (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24))

/-- Definitional unfolding of `explicitErrT4`. -/
theorem explicitErrT4_def (k c n : ℕ) :
    explicitErrT4 k c n =
      (2 : ℝ) ^ (((k : ℝ) + 6) / 4) * Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) *
        (n : ℝ) ^ ((2 - (k : ℝ)) / 4) *
        (constC1 k + 2 * (1 + |Real.cos (Real.pi / (c : ℝ))|) * (1 + constC1 k) * constC2) *
        (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) := by rfl

/-- Explicit $S_2$ error bound $\|S_2\| \le \tilde{T}_4$ (`L953`) for all `2 ≤ k ≤ 12`, odd `c`,
`0 < a < c`, `Nat.Coprime a c`, and `1 ≤ n`. -/
theorem norm_crankS2_le {k a c n : ℕ} (hk2 : 2 ≤ k) (hk12 : k ≤ 12) (hodd : Odd c)
    (ha0 : 0 < a) (hac : a < c) (hcop : Nat.Coprime a c) (hn : 1 ≤ n) :
    ‖crankS2 k a c n‖ ≤ explicitErrT4 k c n := by
  have hc3 : 3 ≤ c := by obtain ⟨m, rfl⟩ := hodd; omega
  have hc : 0 < c := by omega
  have hlog_nn := one_add_log_half_sub_nonneg hc3
  have hden_pos : 0 < Real.pi * (1 - Real.pi ^ 2 / 24) :=
    mul_pos Real.pi_pos one_sub_pi_sq_div_24_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hc1_nn : 0 ≤ constC1 k := constC1_nonneg k
  have hc2_nn : 0 ≤ constC2 := constC2_nonneg
  set Ck : ℝ := constC1 k + 2 * (1 + |Real.cos (Real.pi / (c : ℝ))|) * (1 + constC1 k) * constC2
  have hCk_nn : 0 ≤ Ck := by dsimp [Ck]; positivity
  set M : ℝ := (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) *
    Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 24) * Ck
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  set N : ℕ := Nat.sqrt n
  let termP : ℕ → ℂ := fun p ↦
    ∑ h ∈ coprimeResidues p,
      sigmaOnePrefactor k a c p h n *
        ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
            (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
          chordMainIntegrand k p n ((k : ℝ) / 24) Φ *
            (kCrankGenSeries k
              (Complex.exp (2 * Real.pi * Complex.I *
                ((a : ℂ) * (modNegInv (h : ℤ) p : ℂ) / (c : ℂ))))
              (Complex.exp (2 * Real.pi * Complex.I *
                tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ))) - 1)
  rw [crankS2_def]
  change ‖∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p), termP p‖ ≤ explicitErrT4 k c n
  have hp_bd : ∀ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
      ‖termP p‖ ≤ 4 * M * (1 + Real.log (((c : ℝ) - 1) / 2)) /
        (Real.pi * (1 - Real.pi ^ 2 / 24) * Real.sqrt (n : ℝ)) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp1, hpN⟩, hcp⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hint_bd : ∀ h ∈ coprimeResidues p,
        ‖∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
            (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
          chordMainIntegrand k p n ((k : ℝ) / 24) Φ *
            (kCrankGenSeries k
              (Complex.exp (2 * Real.pi * Complex.I *
                ((a : ℂ) * (modNegInv (h : ℤ) p : ℂ) / (c : ℂ))))
              (Complex.exp (2 * Real.pi * Complex.I *
                tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ))) - 1)‖ ≤
          M * (2 / ((p : ℝ) * Real.sqrt (n : ℝ))) := fun h hh ↦ by
      set aL := 1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))
      set bR := 1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))
      have haL_nn : 0 ≤ aL := by dsimp [aL]; positivity
      have hbR_nn : 0 ≤ bR := by dsimp [bR]; positivity
      have hab_le : -aL ≤ bR := by linarith
      have hcop_hp : Nat.Coprime h p := by
        rw [coprimeResidues_def, Finset.mem_filter] at hh; exact hh.2
      have hh' : (h : ℤ) * modNegInv (h : ℤ) p ≡ -1 [ZMOD (p : ℤ)] :=
        mul_modNegInv_modEq_neg_one (by simpa [Int.gcd_natCast_natCast] using hcop_hp)
      have hh'c : IsCoprime (modNegInv (h : ℤ) p) (c : ℤ) := by
        obtain ⟨t, ht⟩ := (hh'.of_dvd (Int.ofNat_dvd.mpr hcp)).symm.dvd
        exact ⟨-(h : ℤ), t, by linarith⟩
      have hndvd_ah' : ¬ (c : ℤ) ∣ (a : ℤ) * modNegInv (h : ℤ) p := fun hdvd ↦ by
        have hca : (c : ℤ) ∣ (a : ℤ) := hh'c.symm.dvd_of_dvd_mul_right hdvd
        have hnat : c ∣ a := Int.natCast_dvd_natCast.mp hca
        exact absurd (Nat.le_of_dvd ha0 hnat) (by omega)
      have hpt : ∀ Φ ∈ Set.uIoc (-aL) bR,
          ‖chordMainIntegrand k p n ((k : ℝ) / 24) Φ *
            (kCrankGenSeries k
              (Complex.exp (2 * Real.pi * Complex.I *
                ((a : ℂ) * (modNegInv (h : ℤ) p : ℂ) / (c : ℂ))))
              (Complex.exp (2 * Real.pi * Complex.I *
                tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ))) - 1)‖ ≤ M := fun Φ hΦ ↦ by
        rw [Set.uIoc_of_le hab_le] at hΦ
        have hΦ_bd : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)) :=
          fareyArc_mem_bound hp1 ⟨hΦ.1.le, hΦ.2⟩
        set h' : ℤ := modNegInv (h : ℤ) p
        set z : ℂ := chordZ p n Φ
        set q₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p z)
        set x : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ) / (c : ℂ)))
        have hz_re : 0 < z.re := by dsimp [z]; rw [chordZ_re]; positivity
        have hq1_0 : q₁ ≠ 0 := Complex.exp_ne_zero _
        have hq1_eq : q₁ = Complex.exp (2 * Real.pi * Complex.I *
            (((h' : ℂ) + Complex.I / z) / (p : ℂ))) := by
          dsimp only [q₁]; rw [tauTwo_def]
        have hq1_le : ‖q₁‖ ≤ Real.exp (-Real.pi) := by
          rw [hq1_eq]; exact norm_q1_le_exp_neg_pi h' hp1 hn hpN hΦ_bd
        have hq1_lt : ‖q₁‖ < 1 :=
          lt_of_le_of_lt hq1_le (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
        have hx_norm : ‖x‖ = 1 := by
          dsimp [x]
          rw [show 2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ) / (c : ℂ)) =
              ((2 * Real.pi * ((a : ℝ) * (h' : ℝ)) / (c : ℝ) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have hx1 : x ≠ 1 := fun h1 ↦ by
          obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
          have heq : (a : ℂ) * (h' : ℂ) / (c : ℂ) = (m : ℂ) := mul_left_cancel₀
            (by simp [Real.pi_ne_zero, Complex.I_ne_zero] :
              (2 : ℂ) * Real.pi * Complex.I ≠ 0) (by linear_combination hm)
          have hmc : (a : ℤ) * h' = m * (c : ℤ) := by
            exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr hc.ne' : (c : ℂ) ≠ 0)).mp heq
          exact hndvd_ah' ⟨m, by linarith⟩
        obtain ⟨_, heq⟩ := kCrankGenSeries_sub_one_eq k hq1_0 hq1_lt hx_norm hx1
        have heq' : kCrankGenSeries k x q₁ - 1 =
            q₁ * ∑' j : ℕ, (coloredPartitionCount k (j + 1) : ℂ) * q₁ ^ j +
              (TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k *
                ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * q₁ ^ ((m + 1) * (m + 2) / 2) *
                  ((1 - x) / (1 - x * q₁ ^ (m + 1)) +
                    (1 - x⁻¹) / (1 - x⁻¹ * q₁ ^ (m + 1))) := by
          rw [heq, inv_qPochhammerInf_pow_sub_one_eq_mul_tsum k hq1_lt]
        have hq_norm_r : ∀ {r : ℕ}, 1 ≤ r →
            ‖Complex.exp (2 * Real.pi / (p : ℂ) *
                (z * ((n : ℂ) - (k : ℂ) / 24) + (((k : ℝ) / 24 : ℝ) : ℂ) / z)) * q₁ ^ r‖ ≤
              Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 24 - (r : ℝ) * Real.pi) := fun {r} hr ↦ by
          have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hz0 : z ≠ 0 := chordZ_ne_zero hp1 hn Φ
          have harg1 : 2 * Real.pi / (p : ℂ) *
              (z * ((n : ℂ) - (k : ℂ) / 24) + (((k : ℝ) / 24 : ℝ) : ℂ) / z) =
              2 * Real.pi / (p : ℂ) * (z * ((n : ℂ) - (k : ℂ) / 24)) +
                (k : ℂ) * Real.pi / (12 * (p : ℂ) * z) := by
            push_cast; field_simp [hp0, hz0]; ring
          rw [harg1, hq1_eq]
          exact norm_exp_chord_main_mul_q1_pow_le hk12 hr h' hp1 hn hpN hΦ_bd
        have ht1_bd :
            ‖Complex.exp (2 * Real.pi / (p : ℂ) *
                (z * ((n : ℂ) - (k : ℂ) / 24) + (((k : ℝ) / 24 : ℝ) : ℂ) / z)) *
                (q₁ * ∑' j : ℕ, (coloredPartitionCount k (j + 1) : ℂ) * q₁ ^ j)‖ ≤
              Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 24) * constC1 k := by
          rw [← mul_assoc, norm_mul]
          have h1 := hq_norm_r (r := 1) le_rfl
          rw [pow_one, Nat.cast_one, one_mul] at h1
          have h2 := norm_tsum_coloredPartitionCount_mul_pow_le k hq1_le
          refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
          rw [sub_eq_add_neg, Real.exp_add, mul_assoc, ← mul_assoc (Real.exp (-Real.pi)),
            ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        have hP_le : ‖(TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k‖ ≤ 1 + constC1 k := by
          have h1 := norm_qPochhammerInf_inv_pow_sub_one_le_constC1 k hq1_le
          calc ‖(TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k‖
              = ‖((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k - 1) + 1‖ := by ring_nf
            _ ≤ ‖(TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
            _ ≤ constC1 k + 1 := by rw [norm_one]; linarith
            _ = 1 + constC1 k := add_comm _ _
        set E := Complex.exp (2 * Real.pi / (p : ℂ) *
          (z * ((n : ℂ) - (k : ℂ) / 24) + (((k : ℝ) / 24 : ℝ) : ℂ) / z))
        let g : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ (m + 1) * q₁ ^ ((m + 1) * (m + 2) / 2) *
          ((1 - x) / (1 - x * q₁ ^ (m + 1)) + (1 - x⁻¹) / (1 - x⁻¹ * q₁ ^ (m + 1)))
        have hEg_term : ∀ m : ℕ, ‖E * g m‖ ≤
            Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 24) *
              (2 * (1 + |Real.cos (Real.pi / (c : ℝ))|)) *
              (Real.exp (-Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2)) /
                (1 - Real.exp (-Real.pi * ((m : ℝ) + 1)))) := fun m ↦ by
          have hr1 : 1 ≤ (m + 1) * (m + 2) / 2 := by
            have h2 : 2 ≤ (m + 1) * (m + 2) := by nlinarith
            omega
          have hqm_lt : ‖q₁ ^ (m + 1)‖ < 1 := by
            rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q₁) hq1_lt (Nat.succ_ne_zero m)
          have hqm_le : ‖q₁ ^ (m + 1)‖ ≤ Real.exp (-Real.pi * ((m : ℝ) + 1)) := by
            rw [norm_pow, show -Real.pi * ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) * (-Real.pi) by
              push_cast; ring, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (norm_nonneg q₁) hq1_le _
          have hden_m : 0 < 1 - Real.exp (-Real.pi * ((m : ℝ) + 1)) := by
            have : Real.exp (-Real.pi * ((m : ℝ) + 1)) < 1 :=
              Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos])
                (by positivity))
            linarith
          have hpair : ‖(1 - x) / (1 - x * q₁ ^ (m + 1)) +
              (1 - x⁻¹) / (1 - x⁻¹ * q₁ ^ (m + 1))‖ ≤
              2 * (1 + |Real.cos (Real.pi / (c : ℝ))|) /
                (1 - Real.exp (-Real.pi * ((m : ℝ) + 1))) := by
            have hx_eq : x = Complex.exp (2 * Real.pi * Complex.I *
                ((((a : ℤ) * h' : ℤ) : ℂ) / (c : ℂ))) := by
              dsimp [x]; push_cast; rfl
            rw [hx_eq]
            refine (norm_one_sub_div_add_inv_le hc hodd ((a : ℤ) * h') hqm_lt).trans ?_
            exact div_le_div_of_nonneg_left (by positivity) hden_m (by linarith)
          have hEq := hq_norm_r hr1
          have h2R : (((m + 1) * (m + 2) / 2 : ℕ) : ℝ) = ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 := by
            have h2 : (2 : ℕ) ∣ (m + 1) * (m + 2) :=
              even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1))
            have hN : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) := Nat.mul_div_cancel' h2
            have hR : (2 : ℝ) * (((m + 1) * (m + 2) / 2 : ℕ) : ℝ) = ((m : ℝ) + 1) * ((m : ℝ) + 2) :=
              by exact_mod_cast hN
            linarith
          have hrew : E * g m = (-1 : ℂ) ^ (m + 1) * (E * q₁ ^ ((m + 1) * (m + 2) / 2)) *
              ((1 - x) / (1 - x * q₁ ^ (m + 1)) +
                (1 - x⁻¹) / (1 - x⁻¹ * q₁ ^ (m + 1))) := by
            dsimp only [g]; ring
          rw [hrew, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          refine (mul_le_mul hEq hpair (norm_nonneg _) (by positivity)).trans_eq ?_
          rw [h2R, sub_eq_add_neg, Real.exp_add,
            show -(((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 * Real.pi) =
              -Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2) by ring]
          ring
        have hdom_g : Summable fun m : ℕ ↦
            Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 24) *
              (2 * (1 + |Real.cos (Real.pi / (c : ℝ))|)) *
              (Real.exp (-Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2)) /
                (1 - Real.exp (-Real.pi * ((m : ℝ) + 1)))) :=
          summable_constC2.mul_left _
        have hsn_g : Summable fun m : ℕ ↦ ‖E * g m‖ :=
          hdom_g.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hEg_term
        have ht2_bd : ‖(TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k * (E * ∑' m : ℕ, g m)‖ ≤
            Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 24) *
              2 * (1 + |Real.cos (Real.pi / (c : ℝ))|) * (1 + constC1 k) * constC2 := by
          have htsum_g : ‖∑' m : ℕ, E * g m‖ ≤
              Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 24) *
                (2 * (1 + |Real.cos (Real.pi / (c : ℝ))|)) * constC2 := by
            refine (norm_tsum_le_tsum_norm hsn_g).trans ?_
            calc ∑' m : ℕ, ‖E * g m‖
                ≤ ∑' m : ℕ, _ := Summable.tsum_le_tsum hEg_term hsn_g hdom_g
              _ = _ := by rw [tsum_mul_left, constC2_def]
          rw [← tsum_mul_left, norm_mul]
          exact (mul_le_mul hP_le htsum_g (norm_nonneg _) (by positivity)).trans_eq (by ring)
        rw [chordMainIntegrand_def, heq']
        have hsplit_e : z ^ ((k : ℂ) / 2 - 1) * E *
            (q₁ * ∑' j : ℕ, (coloredPartitionCount k (j + 1) : ℂ) * q₁ ^ j +
              (TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k * ∑' m : ℕ, g m) =
            z ^ ((k : ℂ) / 2 - 1) *
              (E * (q₁ * ∑' j : ℕ, (coloredPartitionCount k (j + 1) : ℂ) * q₁ ^ j) +
                (TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k * (E * ∑' m : ℕ, g m)) := by
          dsimp only [E, g]; ring
        change ‖z ^ ((k : ℂ) / 2 - 1) * E * _‖ ≤ M
        rw [hsplit_e, norm_mul]
        have hzn := norm_chordZ_cpow_le hk2 hp1 hn hpN hΦ_bd
        have hsum_e : ‖E * (q₁ * ∑' j : ℕ, (coloredPartitionCount k (j + 1) : ℂ) * q₁ ^ j) +
              (TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k * (E * ∑' m : ℕ, g m)‖ ≤
            Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 24) * Ck := by
          refine (norm_add_le _ _).trans ?_
          exact (add_le_add ht1_bd ht2_bd).trans_eq (by dsimp only [Ck]; ring)
        exact (mul_le_mul hzn hsum_e (norm_nonneg _) (by positivity)).trans_eq
          (by dsimp only [M]; ring)
      have hint_len := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      have hlen_le : |bR - (-aL)| ≤ 2 / ((p : ℝ) * Real.sqrt (n : ℝ)) := by
        rw [sub_neg_eq_add, abs_of_nonneg (by positivity), add_comm]
        exact fareyArc_length_le (h : ℤ) hn hp1
      exact hint_len.trans (mul_le_mul_of_nonneg_left hlen_le hM_nn)
    have hsin_sum : ∑ h ∈ coprimeResidues p, ‖sigmaOnePrefactor k a c p h n‖ ≤
        2 * (p : ℝ) * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) :=
      calc ∑ h ∈ coprimeResidues p, ‖sigmaOnePrefactor k a c p h n‖
          ≤ ∑ h ∈ coprimeResidues p,
              (|Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ))|)⁻¹ :=
            Finset.sum_le_sum fun h _ ↦ norm_sigmaOnePrefactor_le k a c p h n
        _ ≤ _ := sum_inv_abs_sin_modNegInv_le hodd hc3 hp1 hcp hcop
    calc ‖termP p‖
        ≤ ∑ h ∈ coprimeResidues p,
            ‖sigmaOnePrefactor k a c p h n‖ * (M * (2 / ((p : ℝ) * Real.sqrt (n : ℝ)))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh ↦ ?_)
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hint_bd h hh) (norm_nonneg _)
      _ = (∑ h ∈ coprimeResidues p, ‖sigmaOnePrefactor k a c p h n‖) *
            (M * (2 / ((p : ℝ) * Real.sqrt (n : ℝ)))) := by rw [← Finset.sum_mul]
      _ ≤ (2 * (p : ℝ) * (1 + Real.log (((c : ℝ) - 1) / 2)) /
            (Real.pi * (1 - Real.pi ^ 2 / 24))) * (M * (2 / ((p : ℝ) * Real.sqrt (n : ℝ)))) := by
          gcongr
      _ = 4 * M * (1 + Real.log (((c : ℝ) - 1) / 2)) /
            (Real.pi * (1 - Real.pi ^ 2 / 24) * Real.sqrt (n : ℝ)) := by
          field_simp [hp_pos.ne', hden_pos.ne', hsq_pos.ne']; ring
  refine (norm_sum_filter_Icc_sqrt_le n (fun p ↦ c ∣ p) (by positivity) hp_bd).trans ?_
  have hcancel : Real.sqrt (n : ℝ) * (4 * M * (1 + Real.log (((c : ℝ) - 1) / 2)) /
        (Real.pi * (1 - Real.pi ^ 2 / 24) * Real.sqrt (n : ℝ))) =
      4 * M * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) := by
    field_simp [hden_pos.ne', hsq_pos.ne']
  rw [hcancel, explicitErrT4_def]
  have h2pow : (4 : ℝ) * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) = (2 : ℝ) ^ (((k : ℝ) + 6) / 4) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]; congr 1; ring
  have hrpow : (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) =
      (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * (n : ℝ) ^ ((2 - (k : ℝ)) / 4) := by
    rw [Real.div_rpow zero_le_two hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    congr 2 <;> ring
  have hexp_le : Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 24) ≤
      Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) := by
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ (k : ℝ) * Real.pi / 24 := by positivity
    linarith
  have hM_le : 4 * M ≤ (2 : ℝ) ^ (((k : ℝ) + 6) / 4) *
      Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) * (n : ℝ) ^ ((2 - (k : ℝ)) / 4) * Ck := by
    dsimp only [M]
    rw [hrpow]
    calc 4 * ((2 : ℝ) ^ (((k : ℝ) - 2) / 4) * (n : ℝ) ^ ((2 - (k : ℝ)) / 4) *
            Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 24) * Ck)
        = (4 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4)) *
            Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 24) *
              (n : ℝ) ^ ((2 - (k : ℝ)) / 4) * Ck := by
          ring
      _ ≤ (2 : ℝ) ^ (((k : ℝ) + 6) / 4) * Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) *
            (n : ℝ) ^ ((2 - (k : ℝ)) / 4) * Ck := by
          rw [h2pow]; gcongr
  gcongr

/-- Explicit bound $\tilde{T}_5(k, c, n)$ for $T_{\mathrm{err}}$ in `\ref{b-error-1}` (`L957`).
-/
noncomputable def explicitErrT5 (k c n : ℕ) : ℝ :=
  8 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) * (n : ℝ) ^ ((2 - (k : ℝ)) / 4) *
    errFuncGen k c

/-- Definitional unfolding of `explicitErrT5`. -/
theorem explicitErrT5_def (k c n : ℕ) :
    explicitErrT5 k c n =
      8 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) *
        (n : ℝ) ^ ((2 - (k : ℝ)) / 4) * errFuncGen k c := by rfl

/-- Explicit $T_{\mathrm{err}}$ bound $\|T_{\mathrm{err}}\| \le \tilde{T}_5$ (`L957`) for all
`2 ≤ k ≤ 12`, odd `c`, `0 < a < c`, `Nat.Coprime a c`, and `1 ≤ n`. -/
theorem norm_crankTerr_le {k a c n : ℕ} (hk2 : 2 ≤ k) (hk12 : k ≤ 12) (hodd : Odd c)
    (ha0 : 0 < a) (hac : a < c) (hcop : Nat.Coprime a c) (hn : 1 ≤ n) :
    ‖crankTerr k a c n‖ ≤ explicitErrT5 k c n := by
  have hc : 0 < c := hodd.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have herr_nn : 0 ≤ errFuncGen k c := errFuncGen_nonneg hc
  set B : ℝ := 4 * (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) * Real.exp (2 * Real.pi) * errFuncGen k c
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  set N : ℕ := Nat.sqrt n
  let termP : ℕ → ℂ := fun p ↦
    ∑ h ∈ coprimeResidues p,
      ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
          (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
        sigmaTwoErrIntegrand k a c p h n Φ
  rw [crankTerr_def]
  change ‖∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p), termP p‖ ≤ explicitErrT5 k c n
  have hp_bd : ∀ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
      ‖termP p‖ ≤ 2 * B / Real.sqrt (n : ℝ) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp1, hpN⟩, hndvd⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hint_bd : ∀ h ∈ coprimeResidues p,
        ‖∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
            (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
          sigmaTwoErrIntegrand k a c p h n Φ‖ ≤
          B * (2 / ((p : ℝ) * Real.sqrt (n : ℝ))) := fun h hh ↦ by
      set aL := 1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))
      set bR := 1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))
      have haL_nn : 0 ≤ aL := by dsimp [aL]; positivity
      have hbR_nn : 0 ≤ bR := by dsimp [bR]; positivity
      have hab_le : -aL ≤ bR := by linarith
      have hpt : ∀ Φ ∈ Set.uIoc (-aL) bR, ‖sigmaTwoErrIntegrand k a c p h n Φ‖ ≤ B :=
        fun Φ hΦ ↦ by
          rw [Set.uIoc_of_le hab_le] at hΦ
          exact norm_sigmaTwoErrIntegrand_le hk2 hk12 hodd ha0 hac hcop hn hp1 hpN hndvd hh
            (fareyArc_mem_bound hp1 ⟨hΦ.1.le, hΦ.2⟩)
      have hint_len := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      have hlen_le : |bR - (-aL)| ≤ 2 / ((p : ℝ) * Real.sqrt (n : ℝ)) := by
        rw [sub_neg_eq_add, abs_of_nonneg (by positivity), add_comm]
        exact fareyArc_length_le (h : ℤ) hn hp1
      exact hint_len.trans (mul_le_mul_of_nonneg_left hlen_le hB_nn)
    have hcard_p : ((coprimeResidues p).card : ℝ) ≤ (p : ℝ) := by
      rw [coprimeResidues_def]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    calc ‖termP p‖
        ≤ ∑ _h ∈ coprimeResidues p, B * (2 / ((p : ℝ) * Real.sqrt (n : ℝ))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hint_bd)
      _ = ((coprimeResidues p).card : ℝ) * (B * (2 / ((p : ℝ) * Real.sqrt (n : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) * (B * (2 / ((p : ℝ) * Real.sqrt (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard_p (by positivity)
      _ = 2 * B / Real.sqrt (n : ℝ) := by field_simp [hp_pos.ne', hsq_pos.ne']
  refine (norm_sum_filter_Icc_sqrt_le n (fun p ↦ ¬ c ∣ p) (by positivity) hp_bd).trans_eq ?_
  have hcancel : Real.sqrt (n : ℝ) * (2 * B / Real.sqrt (n : ℝ)) = 2 * B := by
    field_simp [hsq_pos.ne']
  have hrpow : (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) =
      (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * (n : ℝ) ^ ((2 - (k : ℝ)) / 4) := by
    rw [Real.div_rpow zero_le_two hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    congr 2 <;> ring
  rw [hcancel, explicitErrT5_def]
  dsimp only [B]
  rw [hrpow]
  ring

end Papers.arxiv_2304_06316
