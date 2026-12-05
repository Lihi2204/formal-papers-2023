module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bene Watts, Natalie Parham,
   "Unconditional Quantum Advantage for Sampling with Shallow Circuits", arXiv:2301.00995,
   https://arxiv.org/abs/2301.00995, DOI: https://doi.org/10.22331/q-2026-08-12-2188. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00995.FourierModP
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ideal-circuit failure probabilities (Lemma 5.3 & Lemma 7.6)

This module proves exact closed-form trigonometric upper bounds on the failure probabilities of
the ideal non-unitary circuits in Sections 5 and 7 of `arXiv:2301.00995`:
* `idealFailProb` and `sum_idealFailProb_le`: exact telescoping sum
  `(1/p) ∑_{k=0}^{p-1} f(k) ≤ 1/2 - 1/π + 1/(2p)`.
* `claim_ideal_circuit_prob_failure` (Lemma 5.3).
* `lem_pmmajmod_circuit_failure` (Lemma 7.6).
-/

public section

namespace Papers.arxiv_2301_00995

open Finset
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped Cslib.Probability.PMF

/-- The per-residue failure probability `f(k)` from Lemma 5.3
(`claim:ideal_circuit_prob_failure`). -/
@[expose] noncomputable def idealFailProb (p : ℕ) (k : ℤ) : ℝ :=
  if mmMod p k then
    Real.cos (-Real.pi / 4 + Real.pi * (k : ℝ) / (p : ℝ)) ^ 2
  else
    Real.sin (-Real.pi / 4 + Real.pi * (k : ℝ) / (p : ℝ)) ^ 2

theorem idealFailProb_eq (p : ℕ) (k : ℤ) :
    idealFailProb p k =
      if mmMod p k then
        Real.cos (-Real.pi / 4 + Real.pi * (k : ℝ) / (p : ℝ)) ^ 2
      else
        Real.sin (-Real.pi / 4 + Real.pi * (k : ℝ) / (p : ℝ)) ^ 2 := rfl

theorem idealFailProb_nonneg (p : ℕ) (k : ℤ) : 0 ≤ idealFailProb p k := by
  unfold idealFailProb; split_ifs <;> positivity

theorem idealFailProb_le_one (p : ℕ) (k : ℤ) : idealFailProb p k ≤ 1 := by
  unfold idealFailProb
  split_ifs
  · exact Real.cos_sq_le_one _
  · exact Real.sin_sq_le_one _

theorem idealFailProb_periodic {p : ℕ} (hp : 0 < p) (k : ℤ) :
    idealFailProb p k = idealFailProb p (k % (p : ℤ)) := by
  unfold idealFailProb
  rw [mmMod_emod]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hdiv : (k : ℝ) = ((k % (p : ℤ) : ℤ) : ℝ) + ((k / (p : ℤ) : ℤ) : ℝ) * (p : ℝ) := by
    have h := Int.emod_add_mul_ediv k p
    have hR : ((k % (p : ℤ) + (p : ℤ) * (k / (p : ℤ)) : ℤ) : ℝ) = (k : ℝ) := by exact_mod_cast h
    push_cast at hR; linarith
  have hang : -Real.pi / 4 + Real.pi * (k : ℝ) / (p : ℝ) =
      (-Real.pi / 4 + Real.pi * ((k % (p : ℤ) : ℤ) : ℝ) / (p : ℝ)) +
        ((k / (p : ℤ) : ℤ) : ℝ) * Real.pi := by
    rw [hdiv]; field_simp [hpR]; ring
  rw [hang]
  split_ifs
  · rw [Real.cos_add_int_mul_pi, mul_pow, neg_one_pow_sq, one_mul]
  · rw [Real.sin_add_int_mul_pi, mul_pow, neg_one_pow_sq, one_mul]
where
  neg_one_pow_sq (z : ℤ) : ((-1 : ℝ) ^ z) ^ 2 = 1 := by
    rw [← zpow_natCast ((-1 : ℝ) ^ z) 2, ← zpow_mul, mul_comm, zpow_mul]
    norm_num

/-- Exact closed-form upper bound on the average of `idealFailProb p k` over `k ∈ {0, ..., p - 1}`
for any odd `p ≥ 1`: `(1/p) ∑_{k=0}^{p-1} f(k) ≤ 1/2 - 1/π + 1/(2p)`. -/
theorem sum_idealFailProb_le {p : ℕ} (hp : 0 < p) (hodd : p % 2 = 1) :
    ∑ k ∈ Finset.range p, idealFailProb p (k : ℤ) ≤
      (p : ℝ) * (1 / 2 - 1 / Real.pi) + 1 / 2 := by
  set m : ℕ := (p - 1) / 2
  have hp_eq : p = 2 * m + 1 := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hf0 : idealFailProb p 0 = 1 / 2 := by
    unfold idealFailProb; simp only [mmMod_eq]
    have h0 : ¬ ((p : ℤ) ≤ 2 * ((0 : ℤ) % (p : ℤ))) := by simp; omega
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero, zero_div,
      add_zero, neg_div, Real.sin_neg, neg_sq, Real.sin_pi_div_four]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hfsin : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      idealFailProb p (k : ℤ) = (1 - Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ))) / 2 := by
    intro k hk1 hkm
    unfold idealFailProb; simp only [mmMod_eq]
    have hmod : (k : ℤ) % (p : ℤ) = k := Int.emod_eq_of_lt (by omega) (by omega)
    have hlt : ¬ ((p : ℤ) ≤ 2 * ((k : ℤ) % (p : ℤ))) := by rw [hmod]; omega
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
    have hsq : Real.sin (-Real.pi / 4 + Real.pi * (k : ℝ) / (p : ℝ)) ^ 2 =
        (1 - Real.cos (2 * (-Real.pi / 4 + Real.pi * (k : ℝ) / (p : ℝ)))) / 2 := by
      have := Real.cos_two_mul' (-Real.pi / 4 + Real.pi * (k : ℝ) / (p : ℝ))
      have hcs := Real.cos_sq_add_sin_sq (-Real.pi / 4 + Real.pi * (k : ℝ) / (p : ℝ))
      linarith
    rw [hsq]
    have hang : 2 * (-Real.pi / 4 + Real.pi * (k : ℝ) / (p : ℝ)) =
        2 * Real.pi * (k : ℝ) / (p : ℝ) - Real.pi / 2 := by ring
    rw [hang, Real.cos_sub_pi_div_two]
  have hsymm : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      idealFailProb p ((p - k : ℕ) : ℤ) = idealFailProb p (k : ℤ) := by
    intro k hk1 hkm
    unfold idealFailProb; simp only [mmMod_eq]
    have hmod1 : (k : ℤ) % (p : ℤ) = k := Int.emod_eq_of_lt (by omega) (by omega)
    have hmod2 : ((p - k : ℕ) : ℤ) % (p : ℤ) = (p - k : ℕ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have h1 : ¬ ((p : ℤ) ≤ 2 * ((k : ℤ) % (p : ℤ))) := by rw [hmod1]; omega
    have h2 : (p : ℤ) ≤ 2 * (((p - k : ℕ) : ℤ) % (p : ℤ)) := by rw [hmod2]; omega
    simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
    have hcast : ((p - k : ℕ) : ℝ) = (p : ℝ) - (k : ℝ) := by
      have : k ≤ p := by omega
      exact Nat.cast_sub this
    rw [hcast]
    have harg : -Real.pi / 4 + Real.pi * ((p : ℝ) - (k : ℝ)) / (p : ℝ) =
        Real.pi / 2 - (-Real.pi / 4 + Real.pi * (k : ℝ) / (p : ℝ)) := by
      field_simp [ne_of_gt hp_pos]; ring
    rw [harg, Real.cos_pi_div_two_sub]
  have hsplit : ∑ k ∈ Finset.range p, idealFailProb p (k : ℤ) =
      1 / 2 + 2 * ∑ k ∈ Finset.Icc 1 m, idealFailProb p (k : ℤ) := by
    have hrange : Finset.range p = insert 0 (Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    have h0_not : 0 ∉ Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by simp
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hrange, Finset.sum_insert h0_not, Finset.sum_union hdisj, Nat.cast_zero, hf0]
    have hhi : ∑ k ∈ Finset.Icc (m + 1) (2 * m), idealFailProb p (k : ℤ) =
        ∑ k ∈ Finset.Icc 1 m, idealFailProb p (k : ℤ) := by
      refine Finset.sum_nbij (fun k => p - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk
        refine ⟨p - k, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have h := hsymm (p - k) (by omega) (by omega)
        rw [show p - (p - k) = k by omega] at h
        exact h
    rw [hhi]; ring
  rw [hsplit]
  have hsum_sin : ∑ k ∈ Finset.Icc 1 m, idealFailProb p (k : ℤ) =
      ((m : ℝ) - ∑ k ∈ Finset.Icc 1 m, Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ))) / 2 := by
    calc ∑ k ∈ Finset.Icc 1 m, idealFailProb p (k : ℤ)
        = ∑ k ∈ Finset.Icc 1 m, (1 - Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ))) / 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          exact hfsin k hk.1 hk.2
      _ = ((m : ℝ) - ∑ k ∈ Finset.Icc 1 m, Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ))) / 2 := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
          simp [show m + 1 - 1 = m by omega]
  rw [hsum_sin]
  have htelesc : 2 * Real.sin (Real.pi / (p : ℝ)) *
      ∑ k ∈ Finset.Icc 1 m, Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ)) =
      Real.cos (Real.pi / (p : ℝ)) + 1 := by
    rw [Finset.mul_sum]
    have hterm : ∀ k : ℕ,
        2 * Real.sin (Real.pi / (p : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ)) =
        Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (p : ℝ)) -
        Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (p : ℝ)) := by
      intro k
      have h1 := Real.cos_sub (2 * Real.pi * (k : ℝ) / (p : ℝ)) (Real.pi / (p : ℝ))
      have h2 := Real.cos_add (2 * Real.pi * (k : ℝ) / (p : ℝ)) (Real.pi / (p : ℝ))
      have ha1 : 2 * Real.pi * (k : ℝ) / (p : ℝ) - Real.pi / (p : ℝ) =
          (2 * (k : ℝ) - 1) * Real.pi / (p : ℝ) := by ring
      have ha2 : 2 * Real.pi * (k : ℝ) / (p : ℝ) + Real.pi / (p : ℝ) =
          (2 * (k : ℝ) + 1) * Real.pi / (p : ℝ) := by ring
      rw [ha1] at h1; rw [ha2] at h2
      linarith
    simp_rw [hterm]
    have hind : ∀ r : ℕ,
        ∑ k ∈ Finset.Icc 1 r,
          (Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (p : ℝ)) -
           Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (p : ℝ))) =
        Real.cos (Real.pi / (p : ℝ)) - Real.cos ((2 * (r : ℝ) + 1) * Real.pi / (p : ℝ)) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        push_cast
        ring_nf
    rw [hind m]
    have h2m1 : (2 * (m : ℝ) + 1) * Real.pi / (p : ℝ) = Real.pi := by
      have hpR : (p : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hp_eq
      rw [hpR]; field_simp [show (2 * (m : ℝ) + 1) ≠ 0 by positivity]
    rw [h2m1, Real.cos_pi]; ring
  have hsum_ge : (p : ℝ) / Real.pi - 1 / 2 ≤
      ∑ k ∈ Finset.Icc 1 m, Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ)) := by
    by_cases hm0 : m = 0
    · have hp1 : p = 1 := by omega
      subst hp1
      simp only [hm0, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty,
        Nat.cast_one]
      have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      rw [sub_nonpos, div_le_iff₀ Real.pi_pos]; linarith
    · have hp3 : 3 ≤ p := by omega
      set x : ℝ := Real.pi / (2 * (p : ℝ))
      have hx_pos : 0 < x := by positivity
      have hx_le : x ≤ Real.pi / 6 := by
        simp only [x]
        have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
      have h2x : 2 * x = Real.pi / (p : ℝ) := by simp only [x]; ring
      rw [← h2x] at htelesc
      have hcos_pos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hsinx_pos : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_pos])
      have hS_eq : ∑ k ∈ Finset.Icc 1 m, Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ)) =
          Real.cos x / (2 * Real.sin x) := by
        have hsin2 : Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := Real.sin_two_mul x
        have hcos2 : Real.cos (2 * x) + 1 = 2 * Real.cos x ^ 2 := by
          have := Real.cos_two_mul x; linarith
        rw [hsin2, hcos2] at htelesc
        have hne : (2 * Real.sin x) ≠ 0 := by positivity
        have hcos_ne : Real.cos x ≠ 0 := ne_of_gt hcos_pos
        field_simp [hne, hcos_ne]
        nlinarith
      rw [hS_eq]
      have hp_pi : (p : ℝ) / Real.pi = 1 / (2 * x) := by
        simp only [x]; field_simp [ne_of_gt Real.pi_pos, ne_of_gt hp_pos]
      rw [hp_pi, le_div_iff₀ (by positivity)]
      have hsin_le_x : Real.sin x ≤ x := (Real.sin_lt hx_pos).le
      have hcos_ge : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
      have hx_lt_1 : x ≤ 1 := by linarith [Real.pi_lt_four]
      have hkey : (1 - x) * Real.sin x ≤ x * Real.cos x := by
        calc (1 - x) * Real.sin x ≤ (1 - x) * x :=
              mul_le_mul_of_nonneg_left hsin_le_x (by linarith)
          _ ≤ x * (1 - x ^ 2 / 2) := by nlinarith
          _ ≤ x * Real.cos x := mul_le_mul_of_nonneg_left hcos_ge hx_pos.le
      have hEq : (1 / (2 * x) - 1 / 2) * (2 * Real.sin x) = (1 - x) * Real.sin x / x := by
        field_simp [ne_of_gt hx_pos]
      rw [hEq, div_le_iff₀ hx_pos]
      linarith
  have hpR : (p : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hp_eq
  have hrhs_eq : (p : ℝ) * (1 / 2 - 1 / Real.pi) + 1 / 2 =
      (p : ℝ) / 2 - (p : ℝ) / Real.pi + 1 / 2 := by ring
  linarith

/-- Lemma 5.3 (`claim:ideal_circuit_prob_failure`): average failure probability of the ideal
non-unitary GHZ circuit is at most `1/2 - 1/π + 1/(2p) + 2 √p exp(-(n - 1)/p²)`. -/
theorem claim_ideal_circuit_prob_failure {p m : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1) :
    ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool, idealFailProb p (hammingWeight x : ℤ) ≤
      1 / 2 - 1 / Real.pi + 1 / (2 * (p : ℝ)) +
        2 * Real.sqrt p * Real.exp (-(m : ℝ) / (p : ℝ) ^ 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let μ := (uniformOfFintype (Fin m → Bool)).map
    (fun x : Fin m → Bool => (hammingWeight x : ZMod p))
  have hlhs : ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool, idealFailProb p (hammingWeight x : ℤ) =
      ∑ r : ZMod p, (μ r).toReal * idealFailProb p (r.val : ℤ) := by
    have hmap := sum_map_mul_toReal (uniformOfFintype (Fin m → Bool))
      (fun x : Fin m → Bool => (hammingWeight x : ZMod p))
      (fun r : ZMod p => idealFailProb p (r.val : ℤ))
    rw [hmap]
    simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [idealFailProb_periodic hp.pos (hammingWeight x : ℤ)]
    congr 1
    have hval : (((hammingWeight x : ZMod p).val : ℕ) : ℤ) = (hammingWeight x : ℤ) % (p : ℤ) := by
      rw [ZMod.val_natCast]; omega
    rw [hval]
  rw [hlhs]
  have hbound : ∑ r : ZMod p, (μ r).toReal * idealFailProb p (r.val : ℤ) ≤
      ∑ r : ZMod p, (p : ℝ)⁻¹ * idealFailProb p (r.val : ℤ) +
        2 * tvd μ (uniformOfFintype (ZMod p)) := by
    have hdiff : ∑ r : ZMod p, (μ r).toReal * idealFailProb p (r.val : ℤ) -
        ∑ r : ZMod p, (p : ℝ)⁻¹ * idealFailProb p (r.val : ℤ) ≤
        ∑ r : ZMod p, |(μ r).toReal - (p : ℝ)⁻¹| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← sub_mul]
      calc ((μ r).toReal - (p : ℝ)⁻¹) * idealFailProb p (r.val : ℤ)
          ≤ |(μ r).toReal - (p : ℝ)⁻¹| * idealFailProb p (r.val : ℤ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (idealFailProb_nonneg p _)
        _ ≤ |(μ r).toReal - (p : ℝ)⁻¹| * 1 :=
            mul_le_mul_of_nonneg_left (idealFailProb_le_one p _) (abs_nonneg _)
        _ = |(μ r).toReal - (p : ℝ)⁻¹| := mul_one _
    have htvd_eq : 2 * tvd μ (uniformOfFintype (ZMod p)) =
        ∑ r : ZMod p, |(μ r).toReal - (p : ℝ)⁻¹| := by
      rw [tvd_eq_half_sum]
      simp [uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv]
    linarith
  have hsum_unif : ∑ r : ZMod p, (p : ℝ)⁻¹ * idealFailProb p (r.val : ℤ) ≤
      1 / 2 - 1 / Real.pi + 1 / (2 * (p : ℝ)) := by
    rw [← Finset.mul_sum]
    have heqv : ∑ r : ZMod p, idealFailProb p (r.val : ℤ) =
        ∑ k ∈ Finset.range p, idealFailProb p (k : ℤ) := by
      refine Finset.sum_nbij ZMod.val (fun r _ => Finset.mem_range.mpr r.val_lt)
        (fun _ _ _ _ h => ZMod.val_injective p h) ?_ (fun _ _ => rfl)
      intro k hk
      exact ⟨(k : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
    rw [heqv]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hle := sum_idealFailProb_le hp.pos hodd
    calc (p : ℝ)⁻¹ * ∑ k ∈ Finset.range p, idealFailProb p (k : ℤ)
        ≤ (p : ℝ)⁻¹ * ((p : ℝ) * (1 / 2 - 1 / Real.pi) + 1 / 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / 2 - 1 / Real.pi + 1 / (2 * (p : ℝ)) := by field_simp [ne_of_gt hp_pos]
  have htvd := fact_puniform_bits (t := m) hp
  linarith

/-- Lemma 7.6 (`lem:pmmajmod_circuit_failure`): average failure probability of the ideal
Poor Man's GHZ circuit is at most
`1/2 - 1/π + 1/(2p) + 2 exp(-m/8) + 2 √p exp(-m / (4 p²))` (where `m = n - 1`). -/
theorem lem_pmmajmod_circuit_failure {p m : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1) :
    ((2 : ℝ) ^ (2 * m))⁻¹ * ∑ z : Fin (2 * m) → Bool,
        idealFailProb p (pmmajmodSum (splitVertexBits z) (splitEdgeBits z)) ≤
      1 / 2 - 1 / Real.pi + 1 / (2 * (p : ℝ)) +
        2 * Real.exp (-(m : ℝ) / 8) +
          2 * Real.sqrt p * Real.exp (-(m : ℝ) / (4 * (p : ℝ) ^ 2)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let splitZ : (Fin (2 * m) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) :=
    { toFun := fun z => (splitVertexBits z, treePathParity (splitEdgeBits z))
      invFun := fun p => fun i =>
        if hi : i.1 < m then treePathParityInv p.2 ⟨i.1, hi⟩ else p.1 ⟨i.1 - m, by omega⟩
      left_inv := fun z => by
        funext i
        by_cases hi : i.1 < m
        · simp [splitEdgeBits_eq, hi, treePathParityInv_treePathParity]
        · simp [splitVertexBits_eq, hi, show m + (i.1 - m) = i.1 by omega]
      right_inv := fun ⟨x, s⟩ => by
        ext i
        · simp [splitVertexBits_eq, show ¬ (m + i.1 < m) by omega, show m + i.1 - m = i.1 by omega]
        · have h1 : splitEdgeBits (fun j : Fin (2 * m) =>
              if hj : j.1 < m then treePathParityInv s ⟨j.1, hj⟩ else x ⟨j.1 - m, by omega⟩) =
              treePathParityInv s := by
            funext j; simp [splitEdgeBits_eq, j.2]
          simp [h1, treePathParity_treePathParityInv] }
  let signedSum (x s : Fin m → Bool) : ℤ :=
    (hammingWeight x : ℤ) + ∑ i : Fin m, (if x i then (-2 : ℤ) else 0) * ((s i).toNat : ℤ)
  have hsum_eq : ∀ z : Fin (2 * m) → Bool,
      pmmajmodSum (splitVertexBits z) (splitEdgeBits z) = signedSum (splitZ z).1 (splitZ z).2 := by
    intro z
    simp only [pmmajmodSum_eq, signedSum, splitZ, Equiv.coe_fn_mk, hammingWeight_eq, Nat.cast_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases splitVertexBits z i <;> cases treePathParity (splitEdgeBits z) i <;> simp
  have hlhs_eq : ((2 : ℝ) ^ (2 * m))⁻¹ * ∑ z : Fin (2 * m) → Bool,
        idealFailProb p (pmmajmodSum (splitVertexBits z) (splitEdgeBits z)) =
      ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool,
        (((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool, idealFailProb p (signedSum x s)) := by
    simp_rw [hsum_eq]
    rw [← Equiv.sum_comp splitZ.symm, Fintype.sum_prod_type]
    simp only [splitZ.apply_symm_apply, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    rw [show 2 * m = m + m by omega, pow_add, mul_inv]
  rw [hlhs_eq]
  have hgood : ∀ x : Fin m → Bool, (m : ℝ) / 4 ≤ (hammingWeight x : ℝ) →
      ((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool, idealFailProb p (signedSum x s) ≤
        1 / 2 - 1 / Real.pi + 1 / (2 * (p : ℝ)) +
          2 * Real.sqrt p * Real.exp (-(m : ℝ) / (4 * (p : ℝ) ^ 2)) := by
    intro x hx
    let Sx : Finset (Fin m) := Finset.univ.filter fun i => x i = true
    have hSx_card : (m : ℝ) / 4 ≤ (Sx.card : ℝ) := by
      have hcard : Sx.card = hammingWeight x := by
        unfold Sx; simp only [hammingWeight_eq]
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => by cases x i <;> simp
      exact hcard ▸ hx
    let eSx : Fin Sx.card ≃ {i : Fin m // i ∈ Sx} := (Fintype.equivFinOfCardEq (by simp)).symm
    let μx := (uniformOfFintype (Fin Sx.card → Bool)).map
      (fun u : Fin Sx.card → Bool =>
        (((hammingWeight x : ℤ) + ∑ j : Fin Sx.card, (-2 : ℤ) * ((u j).toNat : ℤ)) : ZMod p))
    have hinner_eq : ((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool, idealFailProb p (signedSum x s) =
        ∑ r : ZMod p, (μx r).toReal * idealFailProb p (r.val : ℤ) := by
      have hproj : ((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool, idealFailProb p (signedSum x s) =
          ((2 : ℝ) ^ Sx.card)⁻¹ * ∑ u : Fin Sx.card → Bool,
            idealFailProb p ((hammingWeight x : ℤ) +
              ∑ j : Fin Sx.card, (-2 : ℤ) * ((u j).toNat : ℤ)) := by
        let eqS := Equiv.piEquivPiSubtypeProd (fun i : Fin m => i ∈ Sx) (fun _ => Bool)
        rw [← Equiv.sum_comp eqS.symm, Fintype.sum_prod_type]
        have hconst : ∀ sS sSc,
            signedSum x (eqS.symm (sS, sSc)) =
            (hammingWeight x : ℤ) + ∑ i : {i : Fin m // i ∈ Sx}, (-2 : ℤ) * ((sS i).toNat : ℤ) := by
          intro sS sSc
          simp only [signedSum]
          congr 1
          rw [← Finset.sum_add_sum_compl Sx]
          have hzero : ∑ i ∈ Sxᶜ,
              (if x i then (-2 : ℤ) else 0) * ((eqS.symm (sS, sSc) i).toNat : ℤ) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hxF : x i = false := by
              simp only [Sx, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              cases h : x i <;> simp_all
            simp [hxF]
          rw [hzero, add_zero, ← Finset.sum_attach Sx]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hxT : x i.1 = true := (Finset.mem_filter.mp i.2).2
          simp [eqS, Equiv.piEquivPiSubtypeProd, hxT, i.2]
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul,
          ← Finset.mul_sum]
        have hle : Sx.card ≤ m := by
          calc Sx.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ Sx
            _ = m := by simp
        have hpow_cancel : ((2 : ℝ) ^ m)⁻¹ * ((2 ^ (m - Sx.card) : ℕ) : ℝ) =
            ((2 : ℝ) ^ Sx.card)⁻¹ := by
          push_cast
          have hmul : (2 : ℝ) ^ Sx.card * (2 : ℝ) ^ (m - Sx.card) = (2 : ℝ) ^ m := by
            rw [← pow_add, Nat.add_sub_of_le hle]
          have hpos1 : (2 : ℝ) ^ m ≠ 0 := by positivity
          have hpos2 : (2 : ℝ) ^ Sx.card ≠ 0 := by positivity
          field_simp [hpos1, hpos2]
          linarith
        rw [← mul_assoc, hpow_cancel]
        congr 1
        let eqU : (Fin Sx.card → Bool) ≃ ({i : Fin m // i ∈ Sx} → Bool) :=
          Equiv.arrowCongr eSx (Equiv.refl Bool)
        rw [← Equiv.sum_comp eqU]
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 3
        rw [← Equiv.sum_comp eSx (fun i : {i : Fin m // i ∈ Sx} => ((eqU u i).toNat : ℤ))]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [eqU]
      rw [hproj]
      have hmap := sum_map_mul_toReal (uniformOfFintype (Fin Sx.card → Bool))
        (fun u : Fin Sx.card → Bool =>
          (((hammingWeight x : ℤ) + ∑ j : Fin Sx.card, (-2 : ℤ) * ((u j).toNat : ℤ)) : ZMod p))
        (fun r : ZMod p => idealFailProb p (r.val : ℤ))
      rw [hmap]
      simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [idealFailProb_periodic hp.pos]
      congr 1
      have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
      set val : ℤ := (hammingWeight x : ℤ) + (-2 : ℤ) * ∑ j : Fin Sx.card, ((u j).toNat : ℤ)
      have hnn : 0 ≤ val % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp0)
      have hlt : (val % (p : ℤ)).toNat < p := by
        have := Int.emod_lt_of_pos val hp0; omega
      have hcast : ((val % (p : ℤ)).toNat : ZMod p) = (val : ZMod p) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
        exact ZMod.intCast_mod _ p
      have hval_zmod : ((((hammingWeight x : ℤ) : ZMod p) +
          ((((-2 : ℤ) * ∑ i : Fin Sx.card, ((u i).toNat : ℤ)) : ℤ) : ZMod p))) = (val : ZMod p) :=
        (Int.cast_add _ _).symm
      rw [hval_zmod, ← hcast, ZMod.val_natCast_of_lt hlt, Int.toNat_of_nonneg hnn]
    rw [hinner_eq]
    have htvd : tvd μx (uniformOfFintype (ZMod p)) ≤
        Real.sqrt p * Real.exp (-(Sx.card : ℝ) / (p : ℝ) ^ 2) :=
      fact_puniform hp (hammingWeight x : ℤ) (fun _ => (-2 : ℤ)) (fun _ hdvd => by
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have h2 : (p : ℤ) ∣ 2 := by simpa using hdvd
        have hle := Int.le_of_dvd (by norm_num) h2
        omega)
    have hexp_le : Real.exp (-(Sx.card : ℝ) / (p : ℝ) ^ 2) ≤
        Real.exp (-(m : ℝ) / (4 * (p : ℝ) ^ 2)) := by
      apply Real.exp_le_exp.mpr
      rw [show -(m : ℝ) / (4 * (p : ℝ) ^ 2) = -((m : ℝ) / 4) / (p : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hbound : ∑ r : ZMod p, (μx r).toReal * idealFailProb p (r.val : ℤ) ≤
        ∑ r : ZMod p, (p : ℝ)⁻¹ * idealFailProb p (r.val : ℤ) +
          2 * tvd μx (uniformOfFintype (ZMod p)) := by
      have hdiff : ∑ r : ZMod p, (μx r).toReal * idealFailProb p (r.val : ℤ) -
          ∑ r : ZMod p, (p : ℝ)⁻¹ * idealFailProb p (r.val : ℤ) ≤
          ∑ r : ZMod p, |(μx r).toReal - (p : ℝ)⁻¹| := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun r _ => ?_
        rw [← sub_mul]
        calc ((μx r).toReal - (p : ℝ)⁻¹) * idealFailProb p (r.val : ℤ)
            ≤ |(μx r).toReal - (p : ℝ)⁻¹| * idealFailProb p (r.val : ℤ) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (idealFailProb_nonneg p _)
          _ ≤ |(μx r).toReal - (p : ℝ)⁻¹| * 1 :=
              mul_le_mul_of_nonneg_left (idealFailProb_le_one p _) (abs_nonneg _)
          _ = |(μx r).toReal - (p : ℝ)⁻¹| := mul_one _
      have htvd_eq : 2 * tvd μx (uniformOfFintype (ZMod p)) =
          ∑ r : ZMod p, |(μx r).toReal - (p : ℝ)⁻¹| := by
        rw [tvd_eq_half_sum]
        simp [uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv]
      linarith
    have hsum_unif : ∑ r : ZMod p, (p : ℝ)⁻¹ * idealFailProb p (r.val : ℤ) ≤
        1 / 2 - 1 / Real.pi + 1 / (2 * (p : ℝ)) := by
      rw [← Finset.mul_sum]
      have heqv : ∑ r : ZMod p, idealFailProb p (r.val : ℤ) =
          ∑ k ∈ Finset.range p, idealFailProb p (k : ℤ) := by
        refine Finset.sum_nbij ZMod.val (fun r _ => Finset.mem_range.mpr r.val_lt)
          (fun _ _ _ _ h => ZMod.val_injective p h) ?_ (fun _ _ => rfl)
        intro k hk
        exact ⟨(k : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
      rw [heqv]
      have hle := sum_idealFailProb_le hp.pos hodd
      calc (p : ℝ)⁻¹ * ∑ k ∈ Finset.range p, idealFailProb p (k : ℤ)
          ≤ (p : ℝ)⁻¹ * ((p : ℝ) * (1 / 2 - 1 / Real.pi) + 1 / 2) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 / 2 - 1 / Real.pi + 1 / (2 * (p : ℝ)) := by field_simp [ne_of_gt hp_pos]
    have hsq : Real.sqrt p * Real.exp (-(Sx.card : ℝ) / (p : ℝ) ^ 2) ≤
        Real.sqrt p * Real.exp (-(m : ℝ) / (4 * (p : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg p)
    linarith
  have hbad_prob : ((2 : ℝ) ^ m)⁻¹ *
      ((Finset.univ.filter fun x : Fin m → Bool =>
        (hammingWeight x : ℝ) < (m : ℝ) / 4).card : ℝ) ≤
      Real.exp (-(m : ℝ) / 8) := by
    let πU := Cslib.Probability.PMF.pi (fun _ : Fin m => uniformOfFintype Bool)
    have hπU : πU = uniformOfFintype (Fin m → Bool) := by
      ext x
      simp only [πU, Cslib.Probability.PMF.pi_apply, uniformOfFintype_apply, Fintype.card_bool,
        Fintype.card_fun, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_ofNat]
      rw [← ENNReal.inv_pow]
      norm_cast
    have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
      (p := fun _ : Fin m => uniformOfFintype Bool)
      (score := fun (_ : Fin m) (b : Bool) => (b.toNat : ℝ))
      (fun _ b _ => by cases b <;> simp) (γ := 1 / 4) (by norm_num)
    have hmean : ∑ _i : Fin m, ∑ a : Bool, ((uniformOfFintype Bool a).toReal * (a.toNat : ℝ)) =
        (m : ℝ) / 2 := by
      simp [uniformOfFintype_apply, ENNReal.toReal_inv]
      ring
    rw [hmean, Fintype.card_fin] at hhoeff
    have hset_sub : {x : Fin m → Bool | (hammingWeight x : ℝ) < (m : ℝ) / 4} ⊆
        {x : Fin m → Bool | ∑ i : Fin m, ((x i).toNat : ℝ) ≤ (m : ℝ) / 2 - (m : ℝ) * (1 / 4)} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, hammingWeight_eq, Nat.cast_sum] at hx ⊢
      linarith
    have hmeas_le : (πU.toOuterMeasure {x : Fin m → Bool |
        (hammingWeight x : ℝ) < (m : ℝ) / 4}).toReal ≤
        Real.exp (-2 * (m : ℝ) * (1 / 4 : ℝ) ^ 2) := by
      have h1 : (πU.toOuterMeasure {x : Fin m → Bool |
            (hammingWeight x : ℝ) < (m : ℝ) / 4}).toReal ≤
          (πU.toOuterMeasure {x : Fin m → Bool | ∑ i : Fin m, ((x i).toNat : ℝ) ≤
            (m : ℝ) / 2 - (m : ℝ) * (1 / 4)}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ {x : Fin m → Bool | (hammingWeight x : ℝ) < (m : ℝ) / 4}
        · have hxm := hset_sub hx
          simp only [hx, hxm, ↓reduceIte, le_refl]
        · simp only [hx, ↓reduceIte]
          split_ifs <;> positivity
      exact h1.trans hhoeff
    have hprob_eq : (πU.toOuterMeasure {x : Fin m → Bool |
        (hammingWeight x : ℝ) < (m : ℝ) / 4}).toReal =
        ((2 : ℝ) ^ m)⁻¹ *
          ((Finset.univ.filter fun x : Fin m → Bool =>
            (hammingWeight x : ℝ) < (m : ℝ) / 4).card : ℝ) := by
      rw [hπU, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_filter]
      simp [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_pow, mul_comm]
    rw [← hprob_eq]
    exact hmeas_le.trans_eq (by congr 1; ring)
  set C : ℝ := 1 / 2 - 1 / Real.pi + 1 / (2 * (p : ℝ)) +
      2 * Real.sqrt p * Real.exp (-(m : ℝ) / (4 * (p : ℝ) ^ 2))
  have hC_nn : 0 ≤ C := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hinv : 1 / Real.pi < 1 / 2 := by rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith
    have h1 : (0 : ℝ) ≤ 1 / (2 * (p : ℝ)) := by positivity
    have h2 : (0 : ℝ) ≤ 2 * Real.sqrt p * Real.exp (-(m : ℝ) / (4 * (p : ℝ) ^ 2)) := by positivity
    simp only [C]
    linarith
  have hterm_le : ∀ x : Fin m → Bool,
      ((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool, idealFailProb p (signedSum x s) ≤
        C + if (hammingWeight x : ℝ) < (m : ℝ) / 4 then 1 else 0 := by
    intro x
    by_cases hx : (hammingWeight x : ℝ) < (m : ℝ) / 4
    · simp only [hx, ↓reduceIte]
      have hle1 : ((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool, idealFailProb p (signedSum x s) ≤ 1 := by
        calc ((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool, idealFailProb p (signedSum x s)
            ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ _s : Fin m → Bool, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => idealFailProb_le_one p _)
                (by positivity)
          _ = 1 := by simp
      linarith
    · simp only [hx, ↓reduceIte, add_zero]
      exact hgood x (not_lt.mp hx)
  calc ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool,
          (((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool, idealFailProb p (signedSum x s))
      ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool,
          (C + if (hammingWeight x : ℝ) < (m : ℝ) / 4 then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hterm_le x) (by positivity)
    _ = C + ((2 : ℝ) ^ m)⁻¹ *
          ((Finset.univ.filter fun x : Fin m → Bool =>
            (hammingWeight x : ℝ) < (m : ℝ) / 4).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_add, ← mul_assoc,
          Finset.sum_boole]
        have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
        push_cast
        rw [inv_mul_cancel₀ hpos, one_mul]
    _ ≤ C + Real.exp (-(m : ℝ) / 8) := by linarith
    _ ≤ 1 / 2 - 1 / Real.pi + 1 / (2 * (p : ℝ)) +
          2 * Real.exp (-(m : ℝ) / 8) +
          2 * Real.sqrt p * Real.exp (-(m : ℝ) / (4 * (p : ℝ) ^ 2)) := by
        simp only [C]; linarith [Real.exp_pos (-(m : ℝ) / 8)]

end Papers.arxiv_2301_00995
