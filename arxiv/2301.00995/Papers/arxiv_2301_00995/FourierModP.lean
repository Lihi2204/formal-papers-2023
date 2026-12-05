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

public import Papers.arxiv_2301_00995.Defs
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modular Fourier bounds, `MM_p ⊕ PAR`, and ideal-circuit failure probabilities

This module proves:
* `fact_pbernoulli_bits` (Fact B.5) and `fact_puniform` / `fact_puniform_bits` (Facts 5.4 & 6.3):
  discrete Fourier TVD bounds for weighted sums of independent (biased or uniform) bits modulo a
  prime `p`.
* `lem_MMP_of_sum_explicit` and `lem_MMP_of_sum` (Lemma 6.5): lower bounds on
  `Pr[MM_p(S) ⊕ PAR(U) = target]` for both uniform and biased independent bits.
* `claim_ideal_circuit_prob_failure` (Lemma 5.3) and `lem_pmmajmod_circuit_failure` (Lemma 7.6):
  exact closed-form trigonometric bounds on the failure probability of the ideal non-unitary
  circuits.
-/

public section

namespace Papers.arxiv_2301_00995

open Finset
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped Cslib.Probability.PMF

/-! ### Elementary summation helpers -/

/-- Expectation of a real-valued function under a mapped finite PMF. -/
theorem sum_map_mul_toReal {α β : Type*} [Fintype α] [Fintype β]
    (π : PMF α) (g : α → β) (h : β → ℝ) :
    ∑ y : β, ((π.map g) y).toReal * h y = ∑ x : α, (π x).toReal * h (g x) := by
  classical
  have hpt : ∀ y : β, ((π.map g) y).toReal * h y =
      ∑ x : α, if y = g x then (π x).toReal * h y else 0 := by
    intro y
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top]), Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq']
  simp

/-- Finite Cauchy-Schwarz inequality `(∑ x ∈ s, f x)² ≤ |s| * ∑ x ∈ s, (f x)²`. -/
theorem sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnn : (0 : ℝ) ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * (s.card : ℝ) * (∑ x ∈ s, (f x) ^ 2) - 2 * (∑ x ∈ s, f x) ^ 2 := by
    have hpt : ∀ x y : α, (f x - f y) ^ 2 = f x ^ 2 - 2 * (f x * f y) + f y ^ 2 := fun x y => by
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

/-! ### Discrete Fourier analysis on `ZMod p` -/

private noncomputable def zmodChar (p : ℕ) (k : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (p : ℂ))

private theorem zmodChar_zero (p : ℕ) : zmodChar p 0 = 1 := by
  simp [zmodChar]

private theorem zmodChar_add {p : ℕ} [NeZero p] (a b : ZMod p) :
    zmodChar p (a + b) = zmodChar p a * zmodChar p b := by
  unfold zmodChar
  rw [← Complex.exp_add]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmod : ((a + b).val : ℕ) = (a.val + b.val) % p := ZMod.val_add a b
  set q : ℕ := (a.val + b.val) / p
  have hdiv : ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) - (p : ℂ) * (q : ℂ) := by
    have h := Nat.mod_add_div (a.val + b.val) p
    rw [← hmod] at h
    have hC : (((a + b).val + p * q : ℕ) : ℂ) = ((a.val + b.val : ℕ) : ℂ) := by exact_mod_cast h
    push_cast at hC
    linear_combination hC
  have hexp : 2 * Real.pi * Complex.I * ((a + b).val : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) +
      2 * Real.pi * Complex.I * (b.val : ℂ) / (p : ℂ) -
      (q : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiv]
    field_simp [hp]
  rw [hexp, sub_eq_add_neg, Complex.exp_add]
  have hper : Complex.exp (-((q : ℂ) * (2 * Real.pi * Complex.I))) = 1 := by
    rw [show -((q : ℂ) * (2 * Real.pi * Complex.I)) =
      ((-(q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [hper, mul_one]

private theorem zmodChar_neg {p : ℕ} [NeZero p] (a : ZMod p) :
    zmodChar p (-a) = star (zmodChar p a) := by
  have h1 : zmodChar p a * zmodChar p (-a) = 1 := by
    rw [← zmodChar_add, add_neg_cancel, zmodChar_zero]
  have hnorm : ‖zmodChar p a‖ = 1 := by
    unfold zmodChar
    rw [show 2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : zmodChar p a * star (zmodChar p a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hnorm]; norm_num
  have hne : zmodChar p a ≠ 0 := by
    intro hz; rw [hz, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private theorem zmodChar_ne_one {p : ℕ} [NeZero p] {r : ZMod p} (hr : r ≠ 0) :
    zmodChar p r ≠ 1 := by
  intro h
  unfold zmodChar at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hre : (2 * Real.pi * (r.val : ℝ) / (p : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    have hlhs : (2 * Real.pi * Complex.I * (r.val : ℂ) / (p : ℂ)).im =
        2 * Real.pi * (r.val : ℝ) / (p : ℝ) := by
      rw [show 2 * Real.pi * Complex.I * (r.val : ℂ) / (p : ℂ) =
        ((2 * Real.pi * (r.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp
    have hrhs : ((k : ℂ) * (2 * Real.pi * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
      rw [show (k : ℂ) * (2 * Real.pi * Complex.I) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp
    linarith
  have hdiv : (r.val : ℝ) / (p : ℝ) = (k : ℝ) := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hmul : (2 * Real.pi) * ((r.val : ℝ) / (p : ℝ)) = (2 * Real.pi) * (k : ℝ) := by
      calc (2 * Real.pi) * ((r.val : ℝ) / (p : ℝ))
          = 2 * Real.pi * (r.val : ℝ) / (p : ℝ) := by ring
        _ = (k : ℝ) * (2 * Real.pi) := hre
        _ = (2 * Real.pi) * (k : ℝ) := by ring
    exact mul_left_cancel₀ hpi hmul
  have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun hz => hr ((ZMod.val_eq_zero r).mp hz)
  have hr_lt : r.val < p := r.val_lt
  have h0 : (0 : ℝ) < (k : ℝ) := by
    rw [← hdiv]; exact div_pos (Nat.cast_pos.mpr hr_pos) hp_pos
  have h1 : (k : ℝ) < 1 := by
    rw [← hdiv, div_lt_one hp_pos]; exact_mod_cast hr_lt
  have hk1 : (1 : ℤ) ≤ k := by
    have : (0 : ℤ) < k := by exact_mod_cast h0
    omega
  have hk2 : k < 1 := by exact_mod_cast h1
  omega

private theorem sum_zmodChar {p : ℕ} [NeZero p] (r : ZMod p) :
    ∑ k : ZMod p, zmodChar p (r * k) = if r = 0 then (p : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr
    simp [zmodChar_zero, ZMod.card]
  · simp only [hr, ↓reduceIte]
    have hshift : zmodChar p r * ∑ k : ZMod p, zmodChar p (r * k) =
        ∑ k : ZMod p, zmodChar p (r * k) := by
      rw [Finset.mul_sum]
      calc ∑ k : ZMod p, zmodChar p r * zmodChar p (r * k)
          = ∑ k : ZMod p, zmodChar p (r * (1 + k)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_add, mul_one, zmodChar_add]
        _ = ∑ k : ZMod p, zmodChar p (r * k) := by
            exact Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun _ => rfl
    have hsub : (zmodChar p r - 1) * ∑ k : ZMod p, zmodChar p (r * k) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (zmodChar_ne_one hr))

private theorem bernoulli_char_norm_sq_le {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    {b B : ℝ} (hb : |b| ≤ B) (hB : B ≤ 1 / 2) {c : ZMod p} (hc : c ≠ 0) :
    ‖(((1 / 2 + b : ℝ) : ℂ) + ((1 / 2 - b : ℝ) : ℂ) * zmodChar p c)‖ ^ 2 ≤
      Real.exp (-4 * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by
  set θ : ℝ := 2 * Real.pi * (c.val : ℝ) / (p : ℝ)
  have hchar : zmodChar p c = Complex.exp ((θ : ℂ) * Complex.I) := by
    unfold zmodChar
    congr 1
    simp only [θ]
    push_cast
    ring
  rw [hchar, Complex.exp_mul_I]
  have hre : (((1 / 2 + b : ℝ) : ℂ) + ((1 / 2 - b : ℝ) : ℂ) *
      (Complex.cos θ + Complex.sin θ * Complex.I)).re =
      (1 / 2 + b) + (1 / 2 - b) * Real.cos θ := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im]
  have him : (((1 / 2 + b : ℝ) : ℂ) + ((1 / 2 - b : ℝ) : ℂ) *
      (Complex.cos θ + Complex.sin θ * Complex.I)).im =
      (1 / 2 - b) * Real.sin θ := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im]
  have hnorm_sq : ‖(((1 / 2 + b : ℝ) : ℂ) + ((1 / 2 - b : ℝ) : ℂ) *
      (Complex.cos θ + Complex.sin θ * Complex.I))‖ ^ 2 =
      1 - (1 - 4 * b ^ 2) * Real.sin (θ / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      have h2 := Real.cos_sq_add_sin_sq (θ / 2)
      linarith
    linear_combination (1 / 2 - b) ^ 2 * hcs + 2 * (1 / 2 + b) * (1 / 2 - b) * hcos
  rw [hnorm_sq]
  have hc_pos : 1 ≤ c.val := Nat.pos_of_ne_zero fun hz => hc ((ZMod.val_eq_zero c).mp hz)
  have hc_le : c.val ≤ p - 1 := Nat.le_sub_one_of_lt c.val_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  set u : ℝ := Real.pi * (c.val : ℝ) / (p : ℝ)
  have hu_eq : θ / 2 = u := by simp only [θ, u]; ring
  rw [hu_eq]
  have hsin_ge : 2 / (p : ℝ) ≤ Real.sin u := by
    by_cases hhalf : u ≤ Real.pi / 2
    · have hu_ge : Real.pi / (p : ℝ) ≤ u := by
        simp only [u]
        have h1 : (1 : ℝ) ≤ (c.val : ℝ) := by exact_mod_cast hc_pos
        exact (div_le_div_iff_of_pos_right hp_pos).mpr (by nlinarith [Real.pi_pos])
      have h1 : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin (by positivity) hhalf
      have h2 : 2 / (p : ℝ) ≤ 2 / Real.pi * u := by
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        calc 2 / (p : ℝ) = 2 / Real.pi * (Real.pi / (p : ℝ)) := by field_simp
          _ ≤ 2 / Real.pi * u := by gcongr
      exact h2.trans h1
    · push Not at hhalf
      set v : ℝ := Real.pi - u
      have hv_eq : Real.sin u = Real.sin v := by rw [← Real.sin_pi_sub]
      rw [hv_eq]
      have hv_le : v ≤ Real.pi / 2 := by linarith
      have hv_ge : Real.pi / (p : ℝ) ≤ v := by
        have hcle : (c.val : ℝ) ≤ (p : ℝ) - 1 := by
          have : (c.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show c.val + 1 ≤ p by omega)
          linarith
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        have hu_le : u ≤ Real.pi - Real.pi / (p : ℝ) := by
          simp only [u]
          rw [show Real.pi - Real.pi / (p : ℝ) = Real.pi * ((p : ℝ) - 1) / (p : ℝ) by
            field_simp]
          exact (div_le_div_iff_of_pos_right hp_pos).mpr (by nlinarith)
        linarith
      have hv_nn : 0 ≤ v := le_trans (by positivity) hv_ge
      have h1 : 2 / Real.pi * v ≤ Real.sin v := Real.mul_le_sin hv_nn hv_le
      have h2 : 2 / (p : ℝ) ≤ 2 / Real.pi * v := by
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        calc 2 / (p : ℝ) = 2 / Real.pi * (Real.pi / (p : ℝ)) := by field_simp
          _ ≤ 2 / Real.pi * v := by gcongr
      exact h2.trans h1
  have hsin_sq : 4 / (p : ℝ) ^ 2 ≤ Real.sin u ^ 2 := by
    have hnonneg : (0 : ℝ) ≤ 2 / (p : ℝ) := by positivity
    have hmul := mul_le_mul hsin_ge hsin_ge hnonneg (hnonneg.trans hsin_ge)
    calc 4 / (p : ℝ) ^ 2 = (2 / (p : ℝ)) * (2 / (p : ℝ)) := by ring
      _ ≤ Real.sin u * Real.sin u := hmul
      _ = Real.sin u ^ 2 := (sq _).symm
  have hbias_le : 1 - 4 * B ^ 2 ≤ 1 - 4 * b ^ 2 := by
    have hb2 : b ^ 2 ≤ B ^ 2 := by
      have := sq_le_sq.mpr (hb.trans (le_abs_self B))
      simpa using this
    linarith
  have h1B_nonneg : 0 ≤ 1 - 4 * B ^ 2 := by
    have hB0 : 0 ≤ B := (abs_nonneg b).trans hb
    nlinarith
  have hstep : 1 - (1 - 4 * b ^ 2) * Real.sin u ^ 2 ≤
      1 - 4 * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2 := by
    have hmul : (1 - 4 * B ^ 2) * (4 / (p : ℝ) ^ 2) ≤ (1 - 4 * b ^ 2) * Real.sin u ^ 2 := by
      calc (1 - 4 * B ^ 2) * (4 / (p : ℝ) ^ 2)
          ≤ (1 - 4 * b ^ 2) * (4 / (p : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hbias_le (by positivity)
        _ ≤ (1 - 4 * b ^ 2) * Real.sin u ^ 2 :=
            mul_le_mul_of_nonneg_left hsin_sq (h1B_nonneg.trans hbias_le)
    linarith [show (1 - 4 * B ^ 2) * (4 / (p : ℝ) ^ 2) =
      4 * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2 by ring]
  have hexp := Real.add_one_le_exp (-4 * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2)
  linarith [show -4 * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2 = -(4 * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) by ring]

/-- General Fourier TVD bound for weighted sums of independent (possibly unequally biased)
Bernoulli random variables modulo a prime `p`. -/
theorem tvd_weighted_sum_bernoulli_mod_prime_le {p t : ℕ} [NeZero p] (hp : Nat.Prime p)
    (a₀ : ℤ) (a : Fin t → ℤ) (ha : ∀ i, ¬ ((p : ℤ) ∣ a i))
    (b : Fin t → ℝ) (B : ℝ) (hb : ∀ i, |b i| ≤ B) (hB : B ≤ 1 / 2) :
    tvd ((Cslib.Probability.PMF.pi (fun i => bernoulliPMF (b i) ((hb i).trans hB))).map
          (fun x : Fin t → Bool => ((a₀ + ∑ i, a i * ((x i).toNat : ℤ)) : ZMod p)))
        (uniformOfFintype (ZMod p)) ≤
      Real.sqrt p * Real.exp (-(t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by
  let hb' : ∀ i, |b i| ≤ 1 / 2 := fun i => (hb i).trans hB
  let μ := (Cslib.Probability.PMF.pi (fun i => bernoulliPMF (b i) (hb' i))).map
    (fun x : Fin t → Bool => ((a₀ + ∑ i, a i * ((x i).toNat : ℤ)) : ZMod p))
  change tvd μ (uniformOfFintype (ZMod p)) ≤ _
  have : Fact p.Prime := ⟨hp⟩
  let q := uniformOfFintype (ZMod p)
  have hq : ∀ x : ZMod p, (q x).toReal = (p : ℝ)⁻¹ := fun x => by
    simp [q, uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv]
  let f : ZMod p → ℂ := fun x => (((μ x).toReal - (p : ℝ)⁻¹ : ℝ) : ℂ)
  let fhat : ZMod p → ℂ := fun r => ∑ x : ZMod p, f x * zmodChar p (r * x)
  have hfhat0 : fhat 0 = 0 := by
    simp only [fhat, zero_mul, zmodChar_zero, mul_one, f]
    rw [← Complex.ofReal_sum, Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal]
    have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    simp [ZMod.card, mul_inv_cancel₀ hpne]
  have hfhat_ne : ∀ r : ZMod p, r ≠ 0 →
      fhat r = ∑ x : ZMod p, ((μ x).toReal : ℂ) * zmodChar p (r * x) := by
    intro r hr
    simp only [fhat, f, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_zmodChar r, hr, ↓reduceIte, mul_zero, sub_zero]
  have hparseval : ∑ r : ZMod p, ‖fhat r‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, ((μ x).toReal - (p : ℝ)⁻¹) ^ 2 := by
    have hC : (∑ r : ZMod p, fhat r * star (fhat r)) =
        (p : ℂ) * ∑ x : ZMod p, f x * star (f x) := by
      calc ∑ r : ZMod p, fhat r * star (fhat r)
          = ∑ r : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
              f x * star (f y) * zmodChar p (r * (x - y)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [fhat, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [← zmodChar_neg, mul_sub, sub_eq_add_neg, zmodChar_add]
            ring
        _ = ∑ x : ZMod p, ∑ y : ZMod p,
              f x * star (f y) * ∑ r : ZMod p, zmodChar p ((x - y) * r) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [mul_comm r (x - y)]
        _ = ∑ x : ZMod p, ∑ y : ZMod p,
              f x * star (f y) * (if x - y = 0 then (p : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
              rw [sum_zmodChar]
        _ = (p : ℂ) * ∑ x : ZMod p, f x * star (f x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single x]
            · simp [mul_comm]
            · intro y _ hyx
              have : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
              simp [this]
            · intro h; exact absurd (Finset.mem_univ x) h
    have hre := congrArg Complex.re hC
    have hlhs : (∑ r : ZMod p, fhat r * star (fhat r)).re = ∑ r : ZMod p, ‖fhat r‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hrhs : ((p : ℂ) * ∑ x : ZMod p, f x * star (f x)).re =
        (p : ℝ) * ∑ x : ZMod p, ((μ x).toReal - (p : ℝ)⁻¹) ^ 2 := by
      simp [f, sq]
    linarith
  have hchar_bound : ∀ r : ZMod p, r ≠ 0 →
      ‖fhat r‖ ^ 2 ≤ Real.exp (-4 * (t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by
    intro r hr
    rw [hfhat_ne r hr]
    let π := Cslib.Probability.PMF.pi (fun i => bernoulliPMF (b i) (hb' i))
    have hmap : ∑ x : ZMod p, ((μ x).toReal : ℂ) * zmodChar p (r * x) =
        ∑ u : Fin t → Bool, ((π u).toReal : ℂ) *
          zmodChar p (r * ((a₀ + ∑ i, a i * ((u i).toNat : ℤ)) : ZMod p)) := by
      have hre_map := sum_map_mul_toReal π
        (fun u : Fin t → Bool => ((a₀ + ∑ i, a i * ((u i).toNat : ℤ)) : ZMod p))
        (fun x => (zmodChar p (r * x)).re)
      have him_map := sum_map_mul_toReal π
        (fun u : Fin t → Bool => ((a₀ + ∑ i, a i * ((u i).toNat : ℤ)) : ZMod p))
        (fun x => (zmodChar p (r * x)).im)
      apply Complex.ext
      · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero]
        exact hre_map
      · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          add_zero]
        exact him_map
    rw [hmap]
    have hprod : ∑ u : Fin t → Bool, ((π u).toReal : ℂ) *
          zmodChar p (r * ((a₀ + ∑ i, a i * ((u i).toNat : ℤ)) : ZMod p)) =
        zmodChar p (r * (a₀ : ZMod p)) *
          ∏ i : Fin t, (((1 / 2 + b i : ℝ) : ℂ) +
            ((1 / 2 - b i : ℝ) : ℂ) * zmodChar p (r * (a i : ZMod p))) := by
      have hterm : ∀ u : Fin t → Bool,
          ((π u).toReal : ℂ) * zmodChar p (r * ((a₀ + ∑ i, a i * ((u i).toNat : ℤ)) : ZMod p)) =
          zmodChar p (r * (a₀ : ZMod p)) *
            ∏ i : Fin t, (((bernoulliPMF (b i) (hb' i) (u i)).toReal : ℂ) *
              zmodChar p (r * ((a i * ((u i).toNat : ℤ)) : ZMod p))) := by
        intro u
        have hpi : (π u).toReal = ∏ i : Fin t, (bernoulliPMF (b i) (hb' i) (u i)).toReal := by
          simp [π, ENNReal.toReal_prod]
        have hch : zmodChar p (r * ((a₀ + ∑ i, a i * ((u i).toNat : ℤ)) : ZMod p)) =
            zmodChar p (r * (a₀ : ZMod p)) *
              ∏ i : Fin t, zmodChar p (r * ((a i * ((u i).toNat : ℤ)) : ZMod p)) := by
          push_cast
          rw [mul_add, zmodChar_add, Finset.mul_sum]
          congr 1
          induction (Finset.univ : Finset (Fin t)) using Finset.induction_on with
          | empty => simp [zmodChar_zero]
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi, zmodChar_add, Finset.prod_insert hi, ih]
        rw [hpi, hch, Complex.ofReal_prod, Finset.prod_mul_distrib]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [← Fintype.prod_sum (fun (i : Fin t) (x : Bool) =>
        ((bernoulliPMF (b i) (hb' i) x).toReal : ℂ) *
          zmodChar p (r * ((a i * ((x.toNat : ℕ) : ℤ)) : ZMod p)))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      simp [bernoulliPMF_apply_toReal, zmodChar_zero, add_comm]
    rw [hprod, norm_mul, mul_pow]
    have hnorm0 : ‖zmodChar p (r * (a₀ : ZMod p))‖ = 1 := by
      unfold zmodChar
      rw [show 2 * Real.pi * Complex.I * (((r * (a₀ : ZMod p)).val : ℕ) : ℂ) / (p : ℂ) =
        ((2 * Real.pi * ((r * (a₀ : ZMod p)).val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hnorm0, one_pow, one_mul, norm_prod, ← Finset.prod_pow]
    calc ∏ i : Fin t, ‖(((1 / 2 + b i : ℝ) : ℂ) +
            ((1 / 2 - b i : ℝ) : ℂ) * zmodChar p (r * (a i : ZMod p)))‖ ^ 2
        ≤ ∏ _i : Fin t, Real.exp (-4 * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by
          refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => ?_
          have hai : (a i : ZMod p) ≠ 0 := by
            intro h0
            exact ha i ((ZMod.intCast_zmod_eq_zero_iff_dvd (a i) p).mp h0)
          have hne : r * (a i : ZMod p) ≠ 0 := by
            intro h0
            have h1 : p ∣ r.val * (a i : ZMod p).val := by
              rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
                ZMod.natCast_zmod_val]
              exact h0
            rcases hp.dvd_mul.mp h1 with hr0 | ha0
            · exact hr (by rw [← ZMod.natCast_zmod_val r, (ZMod.natCast_eq_zero_iff _ _).mpr hr0])
            · exact hai (by rw [← ZMod.natCast_zmod_val (a i : ZMod p),
                (ZMod.natCast_eq_zero_iff _ _).mpr ha0])
          exact bernoulli_char_norm_sq_le hp (hb i) hB hne
      _ = Real.exp (-4 * (t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1; ring
  have hsum_fhat : ∑ r : ZMod p, ‖fhat r‖ ^ 2 ≤
      (p : ℝ) * Real.exp (-4 * (t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by
    calc ∑ r : ZMod p, ‖fhat r‖ ^ 2
        ≤ ∑ _r : ZMod p, Real.exp (-4 * (t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun r _ => ?_
          by_cases hr : r = 0
          · subst hr; rw [hfhat0, norm_zero, zero_pow two_ne_zero]; positivity
          · exact hchar_bound r hr
      _ = (p : ℝ) * Real.exp (-4 * (t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by
          simp [ZMod.card]
  have hcs : (∑ x : ZMod p, |(μ x).toReal - (p : ℝ)⁻¹|) ^ 2 ≤
      (p : ℝ) * ∑ x : ZMod p, ((μ x).toReal - (p : ℝ)⁻¹) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (ZMod p))
      (fun x => |(μ x).toReal - (p : ℝ)⁻¹|)
    simpa [ZMod.card, sq_abs] using h
  have htvd_sq : (tvd μ q) ^ 2 ≤
      (p : ℝ) * Real.exp (-4 * (t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by
    rw [tvd_eq_half_sum]
    simp_rw [hq]
    have h1 : ((1 / 2 : ℝ) * ∑ x : ZMod p, |(μ x).toReal - (p : ℝ)⁻¹|) ^ 2 ≤
        (∑ x : ZMod p, |(μ x).toReal - (p : ℝ)⁻¹|) ^ 2 := by
      have hnn : 0 ≤ ∑ x : ZMod p, |(μ x).toReal - (p : ℝ)⁻¹| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith
    exact h1.trans (hcs.trans (hparseval ▸ hsum_fhat))
  have hexp_le : Real.exp (-2 * (t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) ≤
      Real.exp (-(t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by
    apply Real.exp_le_exp.mpr
    by_cases ht : t = 0
    · simp [ht]
    · have hB0 : 0 ≤ B :=
        (abs_nonneg (b ⟨0, Nat.pos_of_ne_zero ht⟩)).trans (hb ⟨0, Nat.pos_of_ne_zero ht⟩)
      have h1B : 0 ≤ 1 - 4 * B ^ 2 := by nlinarith
      have hnum : 0 ≤ (t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2 := by positivity
      linarith [show -2 * (t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2 =
        -2 * ((t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) by ring,
        show -(t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2 =
        -((t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) by ring]
  have hsqrt : tvd μ q ≤
      Real.sqrt p * Real.exp (-2 * (t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by
    have hrhs_nonneg : 0 ≤
        Real.sqrt p * Real.exp (-2 * (t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by positivity
    have hsq_eq : (Real.sqrt p * Real.exp (-2 * (t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2)) ^ 2 =
        (p : ℝ) * Real.exp (-4 * (t : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), ← Real.exp_nat_mul]
      congr 2; ring
    have htvd_nn : 0 ≤ tvd μ q := dist_nonneg
    nlinarith [htvd_sq, hsq_eq]
  exact hsqrt.trans (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg p))

/-- Fact B.5 (`fact:pbernoulli_bits`): TVD between `∑ a_i X_i mod p` for i.i.d. Bernoulli(`b`)
variables and `U_p` is at most `√p · exp(-t (1 - 4 b²) / p²)`. -/
theorem fact_pbernoulli_bits {p t : ℕ} [NeZero p] (hp : Nat.Prime p)
    (a₀ : ℤ) (a : Fin t → ℤ) (ha : ∀ i, ¬ ((p : ℤ) ∣ a i))
    (b : ℝ) (hb : |b| ≤ 1 / 2) :
    tvd ((iidBernoulliPMF t b hb).map
        (fun x : Fin t → Bool => ((a₀ + ∑ i, a i * ((x i).toNat : ℤ)) : ZMod p)))
      (uniformOfFintype (ZMod p)) ≤
      Real.sqrt p * Real.exp (-(t : ℝ) * (1 - 4 * b ^ 2) / (p : ℝ) ^ 2) := by
  have h := tvd_weighted_sum_bernoulli_mod_prime_le hp a₀ a ha (fun _ => b) |b|
    (fun _ => le_rfl) hb
  simpa [iidBernoulliPMF_eq, sq_abs] using h

/-- Fact 6.3 (`fact:puniform`, Viola 2012 Fact 3.2): TVD between `∑ a_i x_i mod p` for uniform
`x ∈ {0, 1}^t` and `U_p` is at most `√p · exp(-t / p²)`. -/
theorem fact_puniform {p t : ℕ} [NeZero p] (hp : Nat.Prime p)
    (a₀ : ℤ) (a : Fin t → ℤ) (ha : ∀ i, ¬ ((p : ℤ) ∣ a i)) :
    tvd ((uniformOfFintype (Fin t → Bool)).map
        (fun x : Fin t → Bool => ((a₀ + ∑ i, a i * ((x i).toNat : ℤ)) : ZMod p)))
      (uniformOfFintype (ZMod p)) ≤
      Real.sqrt p * Real.exp (-(t : ℝ) / (p : ℝ) ^ 2) := by
  have h := fact_pbernoulli_bits hp a₀ a ha 0 (by norm_num)
  rw [iidBernoulliPMF_zero] at h
  simpa using h

/-- Fact 5.4 (`fact:puniform_bits`): special case `a_i = 1` of `fact_puniform`. -/
theorem fact_puniform_bits {p t : ℕ} [NeZero p] (hp : Nat.Prime p) :
    tvd ((uniformOfFintype (Fin t → Bool)).map
        (fun x : Fin t → Bool => (hammingWeight x : ZMod p)))
      (uniformOfFintype (ZMod p)) ≤
      Real.sqrt p * Real.exp (-(t : ℝ) / (p : ℝ) ^ 2) := by
  have h := fact_puniform hp 0 (fun _ : Fin t => (1 : ℤ)) (fun _ hdvd => by
    have hle := Int.le_of_dvd (by norm_num) hdvd
    have := hp.two_le
    omega)
  have hfn :
      (fun x : Fin t → Bool => (((0 : ℤ) + ∑ i : Fin t, (1 : ℤ) * ((x i).toNat : ℤ)) : ZMod p)) =
      (fun x : Fin t → Bool => (hammingWeight x : ZMod p)) := by
    funext x
    simp [hammingWeight]
  convert h using 2
  rw [← hfn]

/-- Probability of landing in any subset `A ⊆ ZMod p` differs from `|A| / p` by at most TVD. -/
theorem abs_prob_mem_sub_card_div_le_tvd {p : ℕ} [NeZero p] (μ : PMF (ZMod p))
    (A : Finset (ZMod p)) :
    |(μ.toOuterMeasure (A : Set (ZMod p))).toReal - (A.card : ℝ) / (p : ℝ)| ≤
      tvd μ (uniformOfFintype (ZMod p)) := by
  have hq : ((uniformOfFintype (ZMod p)).toOuterMeasure (A : Set (ZMod p))).toReal =
      (A.card : ℝ) / (p : ℝ) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp [uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv, div_eq_mul_inv]
  rw [← hq]
  exact abs_toOuterMeasure_sub_le_tvd μ (uniformOfFintype (ZMod p)) (A : Set (ZMod p))

/-! ### Unified `MM_p(S) ⊕ PAR(U)` lemma (Lemma 6.5 & biased generalization) -/

/-- Exact parity bias of `m` independent Bernoulli(`b_i`) bits with `|b_i| ≤ B`:
`|Pr[XOR = target] - 1/2| ≤ (1/2) * (2 * B)^m`. -/
theorem abs_prob_xor_sub_half_le {m : ℕ} (b : Fin m → ℝ) (B : ℝ)
    (hb : ∀ i, |b i| ≤ B) (hB : B ≤ 1 / 2) (target : Bool) :
    |((Cslib.Probability.PMF.pi (fun i => bernoulliPMF (b i) ((hb i).trans hB))).toOuterMeasure
        {x | parity x = target}).toReal - 1 / 2| ≤ (1 / 2) * (2 * B) ^ m := by
  let hb' : ∀ i, |b i| ≤ 1 / 2 := fun i => (hb i).trans hB
  let π := Cslib.Probability.PMF.pi (fun i => bernoulliPMF (b i) (hb' i))
  change |(π.toOuterMeasure {x | parity x = target}).toReal - 1 / 2| ≤ (1 / 2) * (2 * B) ^ m
  have hsum_sign : ∑ x : Fin m → Bool, (π x).toReal * (if parity x then (-1 : ℝ) else 1) =
      ∏ i : Fin m, (2 * b i) := by
    have hpar : ∀ x : Fin m → Bool,
        (if parity x then (-1 : ℝ) else 1) = ∏ i : Fin m, (if x i then (-1 : ℝ) else 1) := by
      intro x
      have h1 : (-1 : ℝ) ^ (hammingWeight x) = ∏ i : Fin m, (if x i then (-1 : ℝ) else 1) := by
        simp only [hammingWeight_eq]
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => by cases x i <;> simp
      rw [← h1]
      simp only [parity_eq, intParity_eq]
      have hmod : (hammingWeight x : ℤ) % 2 = 0 ∨ (hammingWeight x : ℤ) % 2 = 1 :=
        Int.emod_two_eq_zero_or_one _
      rcases hmod with h0 | h1'
      · have hev : Even (hammingWeight x) := by
          rw [even_iff_two_dvd]; exact_mod_cast Int.dvd_iff_emod_eq_zero.mpr h0
        simp [h0, hev.neg_one_pow]
      · have hodd : Odd (hammingWeight x) := by
          rw [Nat.odd_iff]; omega
        simp [h1', hodd.neg_one_pow]
    simp_rw [hpar]
    have hterm : ∀ x : Fin m → Bool,
        (π x).toReal * ∏ i : Fin m, (if x i then (-1 : ℝ) else 1) =
        ∏ i : Fin m, ((bernoulliPMF (b i) (hb' i) (x i)).toReal *
          (if x i then (-1 : ℝ) else 1)) := by
      intro x
      simp only [π, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (i : Fin m) (y : Bool) =>
      (bernoulliPMF (b i) (hb' i) y).toReal * (if y then (-1 : ℝ) else 1))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [bernoulliPMF_apply_toReal, ↓reduceIte, Bool.false_eq_true]
    ring
  have hprob_eq : (π.toOuterMeasure {x | parity x = target}).toReal - 1 / 2 =
      (if target then (-1 / 2 : ℝ) else 1 / 2) * ∏ i : Fin m, (2 * b i) := by
    rw [← hsum_sign, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have htot := Cslib.Probability.PMF.sum_toReal π
    cases target
    · have hsum_eq : (∑ a : Fin m → Bool,
          @ite ℝ (a ∈ {x | parity x = false}) (Classical.propDecidable _) (π a).toReal 0) =
          ∑ x : Fin m → Bool, ((1 / 2 : ℝ) * (π x).toReal +
            (1 / 2 : ℝ) * ((π x).toReal * (if parity x then (-1 : ℝ) else 1))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : parity x = false
        · simp only [Set.mem_ofPred_eq, h, Bool.false_eq_true, ↓reduceIte]; ring
        · have ht : parity x = true := by cases hp : parity x <;> simp_all
          simp only [Set.mem_ofPred_eq, ht, Bool.true_eq_false, ↓reduceIte]; ring
      rw [hsum_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htot]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    · have hsum_eq : (∑ a : Fin m → Bool,
          @ite ℝ (a ∈ {x | parity x = true}) (Classical.propDecidable _) (π a).toReal 0) =
          ∑ x : Fin m → Bool, ((1 / 2 : ℝ) * (π x).toReal -
            (1 / 2 : ℝ) * ((π x).toReal * (if parity x then (-1 : ℝ) else 1))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : parity x = true
        · simp only [Set.mem_ofPred_eq, h, ↓reduceIte]; ring
        · have hf : parity x = false := by cases hp : parity x <;> simp_all
          simp only [Set.mem_ofPred_eq, hf, Bool.false_eq_true, ↓reduceIte]; ring
      rw [hsum_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htot]
      simp only [↓reduceIte]
      ring
  rw [hprob_eq, abs_mul]
  have hhalf : |(if target then (-1 / 2 : ℝ) else 1 / 2)| = 1 / 2 := by
    cases target <;> norm_num
  rw [hhalf, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∏ i : Fin m, |2 * b i|
      ≤ ∏ _i : Fin m, (2 * B) := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hb i]
    _ = (2 * B) ^ m := by simp

private theorem pi_toOuterMeasure_ge_of_cond {ι : Type*} [Fintype ι]
    (p : ι → PMF Bool) (P : ι → Prop) [DecidablePred P] (E : Set (ι → Bool)) (bound : ℝ)
    (h : ∀ y : ({i : ι // ¬ P i} → Bool),
      bound ≤ ((Cslib.Probability.PMF.pi (fun i : {i : ι // P i} => p i.1)).toOuterMeasure
        {xS | (Equiv.piEquivPiSubtypeProd P (fun _ => Bool)).symm (xS, y) ∈ E}).toReal) :
    bound ≤ ((Cslib.Probability.PMF.pi p).toOuterMeasure E).toReal := by
  classical
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
  let πS := Cslib.Probability.PMF.pi (fun i : {i : ι // P i} => p i.1)
  let πSc := Cslib.Probability.PMF.pi (fun i : {i : ι // ¬ P i} => p i.1)
  have hfac : ∀ x : ι → Bool,
      (Cslib.Probability.PMF.pi p x).toReal = (πS (e x).1).toReal * (πSc (e x).2).toReal := by
    intro x
    simp only [Cslib.Probability.PMF.pi_apply, πS, πSc, ENNReal.toReal_prod]
    rw [← Fintype.prod_subtype_mul_prod_subtype P (fun i => (p i (x i)).toReal)]
    rfl
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hsum_eq : ∑ x : ι → Bool, (if x ∈ E then (Cslib.Probability.PMF.pi p x).toReal else 0) =
      ∑ y : {i : ι // ¬ P i} → Bool, (πSc y).toReal *
        (πS.toOuterMeasure {xS | e.symm (xS, y) ∈ E}).toReal := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xS _ => ?_
    rw [hfac (e.symm (xS, y)), e.apply_symm_apply]
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> ring
  rw [hsum_eq]
  calc bound = ∑ y : {i : ι // ¬ P i} → Bool, (πSc y).toReal * bound := by
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    _ ≤ ∑ y : {i : ι // ¬ P i} → Bool, (πSc y).toReal *
          (πS.toOuterMeasure {xS | e.symm (xS, y) ∈ E}).toReal :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) ENNReal.toReal_nonneg

private theorem mmMod_eq_of_safe {p : ℕ} [NeZero p] (hodd : p % 2 = 1)
    (z : ZMod p) (Δ : ℕ)
    (hsafe : (z.val + Δ < (p + 1) / 2) ∨ ((p + 1) / 2 ≤ z.val ∧ z.val + Δ < p)) :
    ∀ δ : ℕ, δ ≤ Δ → mmMod p (z.val + δ : ℤ) = mmMod p (z.val : ℤ) := by
  intro δ hδ
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hmod1 : (z.val : ℤ) % (p : ℤ) = z.val :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast z.val_lt)
  have hlt : z.val + δ < p := by rcases hsafe with h1 | ⟨_, h2⟩ <;> omega
  have hmod2 : ((z.val + δ : ℤ) % (p : ℤ)) = z.val + δ :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)
  simp only [mmMod_eq]
  rw [hmod1, hmod2]
  rcases hsafe with h1 | ⟨h1, h2⟩
  · have ha : ¬ ((p : ℤ) ≤ 2 * (z.val + δ : ℤ)) := by omega
    have hb : ¬ ((p : ℤ) ≤ 2 * (z.val : ℤ)) := by omega
    simp only [ha, hb, decide_false]
  · have ha : (p : ℤ) ≤ 2 * (z.val + δ : ℤ) := by omega
    have hb : (p : ℤ) ≤ 2 * (z.val : ℤ) := by omega
    simp only [ha, hb, decide_true]

private theorem mmMod_int_eq_zmod {p : ℕ} [NeZero p] (x : ℤ) :
    mmMod p x = mmMod p (((x : ZMod p).val : ℕ) : ℤ) := by
  have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hval : (((x : ZMod p).val : ℕ) : ℤ) = x % (p : ℤ) := by
    have h1 : ((x % (p : ℤ)).toNat : ℤ) = x % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg x (ne_of_gt hp_pos))
    have hlt : (x % (p : ℤ)).toNat < p := by
      have := Int.emod_lt_of_pos x hp_pos
      omega
    have hcast : ((x % (p : ℤ)).toNat : ZMod p) = (x : ZMod p) := by
      rw [← Int.cast_natCast, h1]
      exact ZMod.intCast_mod x p
    rw [← hcast, ZMod.val_natCast_of_lt hlt, h1]
  rw [hval, mmMod_emod]

private theorem card_safeSet_ge {p : ℕ} [NeZero p] (Δ : ℕ) :
    (p : ℝ) - 2 * (Δ : ℝ) ≤
      ((Finset.univ.filter fun z : ZMod p =>
        z.val + Δ < (p + 1) / 2 ∨ ((p + 1) / 2 ≤ z.val ∧ z.val + Δ < p)).card : ℝ) := by
  classical
  let S := Finset.univ.filter fun z : ZMod p =>
    z.val + Δ < (p + 1) / 2 ∨ ((p + 1) / 2 ≤ z.val ∧ z.val + Δ < p)
  let B₁ := Finset.univ.filter fun z : ZMod p =>
    z.val < (p + 1) / 2 ∧ (p + 1) / 2 ≤ z.val + Δ
  let B₂ := Finset.univ.filter fun z : ZMod p =>
    (p + 1) / 2 ≤ z.val ∧ p ≤ z.val + Δ
  have hcompl : Sᶜ ⊆ B₁ ∪ B₂ := by
    intro z hz
    simp only [S, B₁, B₂, Finset.mem_compl, Finset.mem_filter, Finset.mem_union,
      Finset.mem_univ, true_and] at hz ⊢
    omega
  have hB1_card : B₁.card ≤ Δ := by
    have himg : B₁.image ZMod.val ⊆ Finset.Ico ((p + 1) / 2 - Δ) ((p + 1) / 2) := by
      intro k hk
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
      simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp only [Finset.mem_Ico]
      omega
    calc B₁.card = (B₁.image ZMod.val).card :=
          (Finset.card_image_of_injective _ (ZMod.val_injective p)).symm
      _ ≤ (Finset.Ico ((p + 1) / 2 - Δ) ((p + 1) / 2)).card := Finset.card_le_card himg
      _ ≤ Δ := by rw [Nat.card_Ico]; omega
  have hB2_card : B₂.card ≤ Δ := by
    have himg : B₂.image ZMod.val ⊆ Finset.Ico (p - Δ) p := by
      intro k hk
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
      simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp only [Finset.mem_Ico]
      have := z.val_lt
      omega
    calc B₂.card = (B₂.image ZMod.val).card :=
          (Finset.card_image_of_injective _ (ZMod.val_injective p)).symm
      _ ≤ (Finset.Ico (p - Δ) p).card := Finset.card_le_card himg
      _ ≤ Δ := by rw [Nat.card_Ico]; omega
  have hSc : Sᶜ.card ≤ 2 * Δ := by
    calc Sᶜ.card ≤ (B₁ ∪ B₂).card := Finset.card_le_card hcompl
      _ ≤ B₁.card + B₂.card := Finset.card_union_le _ _
      _ ≤ Δ + Δ := Nat.add_le_add hB1_card hB2_card
      _ = 2 * Δ := by omega
  have htot : S.card + Sᶜ.card = p := by
    rw [Finset.card_add_card_compl, ZMod.card]
  have hR : (S.card : ℝ) + (Sᶜ.card : ℝ) = (p : ℝ) := by exact_mod_cast htot
  have hScR : (Sᶜ.card : ℝ) ≤ 2 * (Δ : ℝ) := by exact_mod_cast hSc
  linarith

/-- Quantitative unified version of Lemma 6.5 (`lem:MMP_of_sum`) valid for both uniform (`B = 0`,
`m = 1`) and biased (`|b_i| ≤ B ≤ 1/2`, arbitrary `m ≤ t / 2`) independent Bernoulli variables. -/
theorem lem_MMP_of_sum_explicit {p t m : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1)
    (a₀ : ℤ) (a : Fin t → ℤ) (Amax : ℕ)
    (ha_pos : ∀ i, 0 < a i) (ha_le : ∀ i, a i ≤ Amax) (hAp : Amax < p)
    (u₀ : ℤ) (u : Fin t → ℤ)
    (b : Fin t → ℝ) (B : ℝ) (hb : ∀ i, |b i| ≤ B) (hB : B ≤ 1 / 2)
    (hm : m ≤ t / 2) (target : Bool) :
    (1 / 2 : ℝ) - (1 + 2 * (m : ℝ) * (Amax : ℝ)) / (p : ℝ) - (1 / 2) * (2 * B) ^ m -
        Real.sqrt p * Real.exp (-((t / 2 - m : ℕ) : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) ≤
      ((Cslib.Probability.PMF.pi (fun i => bernoulliPMF (b i) ((hb i).trans hB))).toOuterMeasure
        {x : Fin t → Bool |
          xor (mmMod p (a₀ + ∑ i, a i * ((x i).toNat : ℤ)))
              (intParity (u₀ + ∑ i, u i * ((x i).toNat : ℤ))) = target}).toReal := by
  let hb' : ∀ i, |b i| ≤ 1 / 2 := fun i => (hb i).trans hB
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have ha_ndvd : ∀ i, ¬ ((p : ℤ) ∣ a i) := by
    intro i hdvd
    have hle := Int.le_of_dvd (ha_pos i) hdvd
    have := ha_le i
    omega
  by_cases ht0 : t = 0
  · subst ht0
    have hm0 : m = 0 := by omega
    subst hm0
    have hLHS : (1 / 2 : ℝ) - (1 + 2 * ((0 : ℕ) : ℝ) * (Amax : ℝ)) / (p : ℝ) -
        (1 / 2) * (2 * B) ^ 0 -
        Real.sqrt p * Real.exp (-((0 / 2 - 0 : ℕ) : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) ≤ 0 := by
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_zero, mul_one, Nat.zero_div,
        Nat.sub_zero, neg_zero, zero_div, Real.exp_zero]
      have h1 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ Real.sqrt p := Real.sqrt_nonneg p
      linarith
    exact hLHS.trans ENNReal.toReal_nonneg
  have hB_nonneg : 0 ≤ B :=
    (abs_nonneg (b ⟨0, Nat.pos_of_ne_zero ht0⟩)).trans (hb ⟨0, Nat.pos_of_ne_zero ht0⟩)
  have h1B_nonneg : 0 ≤ 1 - 4 * B ^ 2 := by nlinarith
  let E : Finset (Fin t) := Finset.univ.filter (fun i => intParity (u i) = false)
  let O : Finset (Fin t) := Finset.univ.filter (fun i => intParity (u i) = true)
  have hEO_card : E.card + O.card = t := by
    have hdisj : Disjoint E O := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; exact Bool.false_ne_true h2
    have hunion : E ∪ O = Finset.univ := by
      ext i; simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases intParity (u i) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let targetSet : Set (Fin t → Bool) := {x |
    xor (mmMod p (a₀ + ∑ i, a i * ((x i).toNat : ℤ)))
        (intParity (u₀ + ∑ i, u i * ((x i).toNat : ℤ))) = target}
  have hintParity_sum : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → ℤ),
      intParity (∑ i, g i) =
        intParity (∑ i, if intParity (g i) then (1 : ℤ) else 0) := by
    intro ι _ _ g
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp [intParity_eq]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, intParity_add, intParity_add, ih]
      congr 1
      cases h : intParity (g i) <;> simp [intParity_eq]
  by_cases hE : t / 2 ≤ E.card
  · refine pi_toOuterMeasure_ge_of_cond (fun i => bernoulliPMF (b i) (hb' i))
      (fun i => i ∈ E) targetSet _ fun y => ?_
    let eE : Fin E.card ≃ {i : Fin t // i ∈ E} := (Fintype.equivFinOfCardEq (by simp)).symm
    let πE := Cslib.Probability.PMF.pi (fun j : Fin E.card =>
      bernoulliPMF (b (eE j).1) (hb' (eE j).1))
    let comb (xE : Fin E.card → Bool) : Fin t → Bool :=
      (Equiv.piEquivPiSubtypeProd (fun i => i ∈ E) (fun _ => Bool)).symm (fun i => xE (eE.symm i),
        y)
    refine le_trans (b := (πE.toOuterMeasure {xE | comb xE ∈ targetSet}).toReal) ?_ (le_of_eq ?_)
    swap
    · rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      let eqv : (Fin E.card → Bool) ≃ ({i : Fin t // i ∈ E} → Bool) :=
        Equiv.arrowCongr eE (Equiv.refl Bool)
      rw [← Equiv.sum_comp eqv]
      refine Finset.sum_congr rfl fun xE _ => ?_
      have heqv_app : eqv xE = fun i => xE (eE.symm i) := rfl
      by_cases h : comb xE ∈ targetSet
      · simp only [Set.mem_ofPred_eq, heqv_app]
        have h' : (Equiv.piEquivPiSubtypeProd (fun i => i ∈ E) (fun _ => Bool)).symm
            (fun i => xE (eE.symm i), y) ∈ targetSet := h
        simp only [h, h', ↓reduceIte, πE, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
        convert Fintype.prod_equiv eE (fun j => (bernoulliPMF (b (eE j).1) (hb' (eE j).1)
          (xE j)).toReal) (fun i => (bernoulliPMF (b i.1) (hb' i.1) (eqv xE i)).toReal)
          fun j => by simp [heqv_app]
        rfl
      · simp only [Set.mem_ofPred_eq, heqv_app]
        have h' : (Equiv.piEquivPiSubtypeProd (fun i => i ∈ E) (fun _ => Bool)).symm
            (fun i => xE (eE.symm i), y) ∉ targetSet := h
        simp only [h, h', ↓reduceIte]
    -- Compute fixed parity c and offset a₀'
    let a₀' : ℤ := a₀ + ∑ i : {i : Fin t // i ∉ E}, a i.1 * ((y i).toNat : ℤ)
    let c : Bool := intParity (u₀ + ∑ i : {i : Fin t // i ∉ E}, u i.1 * ((y i).toNat : ℤ))
    have hcomb_S : ∀ xE : Fin E.card → Bool,
        a₀ + ∑ i : Fin t, a i * ((comb xE i).toNat : ℤ) =
        a₀' + ∑ j : Fin E.card, a (eE j).1 * ((xE j).toNat : ℤ) := by
      intro xE
      rw [← Finset.sum_add_sum_compl E]
      have h1 : ∑ i ∈ E, a i * ((comb xE i).toNat : ℤ) =
          ∑ j : Fin E.card, a (eE j).1 * ((xE j).toNat : ℤ) := by
        rw [← Finset.sum_coe_sort E, ← Equiv.sum_comp eE]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [comb, Equiv.piEquivPiSubtypeProd]
      have h2 : ∑ i ∈ Eᶜ, a i * ((comb xE i).toNat : ℤ) =
          ∑ i : {i : Fin t // i ∉ E}, a i.1 * ((y i).toNat : ℤ) := by
        rw [← Finset.sum_coe_sort Eᶜ]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun i => Finset.mem_compl) _ _ fun i => ?_
        simp only [comb, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk,
          Finset.mem_compl.mp i.2, ↓reduceDIte]
        rfl
      rw [h1, h2]; simp only [a₀']; ring
    have hcomb_U : ∀ xE : Fin E.card → Bool,
        intParity (u₀ + ∑ i : Fin t, u i * ((comb xE i).toNat : ℤ)) = c := by
      intro xE
      rw [← Finset.sum_add_sum_compl E]
      have h1 : intParity (∑ i ∈ E, u i * ((comb xE i).toNat : ℤ)) = false := by
        rw [← Finset.sum_coe_sort E, hintParity_sum]
        have hzero : ∀ i : {i : Fin t // i ∈ E},
            intParity (u i.1 * ((comb xE i.1).toNat : ℤ)) = false := by
          intro i
          rw [intParity_mul]
          have hiE : intParity (u i.1) = false := (Finset.mem_filter.mp i.2).2
          simp [hiE]
        simp_rw [hzero]
        simp [intParity_eq]
      have h2 : ∑ i ∈ Eᶜ, u i * ((comb xE i).toNat : ℤ) =
          ∑ i : {i : Fin t // i ∉ E}, u i.1 * ((y i).toNat : ℤ) := by
        rw [← Finset.sum_coe_sort Eᶜ]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun i => Finset.mem_compl) _ _ fun i => ?_
        simp only [comb, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk,
          Finset.mem_compl.mp i.2, ↓reduceDIte]
        rfl
      rw [h2, show u₀ + ((∑ i ∈ E, u i * ((comb xE i).toNat : ℤ)) +
          ∑ i : {i : Fin t // i ∉ E}, u i.1 * ((y i).toNat : ℤ)) =
          (u₀ + ∑ i : {i : Fin t // i ∉ E}, u i.1 * ((y i).toNat : ℤ)) +
          ∑ i ∈ E, u i * ((comb xE i).toNat : ℤ) by ring,
        intParity_add, h1, Bool.xor_false]
    let wantBit : Bool := xor c target
    let M : Finset (ZMod p) := Finset.univ.filter fun z : ZMod p => mmMod p (z.val : ℤ) = wantBit
    have hM_card : (((p - 1) / 2 : ℕ) : ℝ) ≤ (M.card : ℝ) := by
      have hcard_nat : (p - 1) / 2 ≤ M.card := by
        cases hwb : wantBit
        · have hsub : (Finset.univ.filter fun z : ZMod p => z.val < (p + 1) / 2) ⊆ M := by
            intro z hz
            simp only [M, hwb, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            have hmod : (z.val : ℤ) % (p : ℤ) = z.val :=
              Int.emod_eq_of_lt (by omega) (by exact_mod_cast z.val_lt)
            simp only [mmMod_eq]; rw [hmod]
            simp only [decide_eq_false_iff_not, not_le]; omega
          have hcard1 :
              (Finset.univ.filter fun z : ZMod p => z.val < (p + 1) / 2).card = (p + 1) / 2 := by
            have heq :
                (Finset.univ.filter fun z : ZMod p => z.val < (p + 1) / 2).image ZMod.val =
                Finset.range ((p + 1) / 2) := by
              ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range]
              constructor
              · rintro ⟨z, hz, rfl⟩; exact hz
              · intro hk
                refine ⟨(k : ZMod p), ?_, ZMod.val_natCast_of_lt (by omega)⟩
                rw [ZMod.val_natCast_of_lt (by omega)]; exact hk
            rw [← Finset.card_image_of_injective _ (ZMod.val_injective p), heq, Finset.card_range]
          calc (p - 1) / 2 ≤ (p + 1) / 2 := by omega
            _ = (Finset.univ.filter fun z : ZMod p => z.val < (p + 1) / 2).card := hcard1.symm
            _ ≤ M.card := Finset.card_le_card hsub
        · have hsub : (Finset.univ.filter fun z : ZMod p => (p + 1) / 2 ≤ z.val) ⊆ M := by
            intro z hz
            simp only [M, hwb, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            have hmod : (z.val : ℤ) % (p : ℤ) = z.val :=
              Int.emod_eq_of_lt (by omega) (by exact_mod_cast z.val_lt)
            simp only [mmMod_eq]; rw [hmod]
            simp only [decide_eq_true_eq]; omega
          have hcard2 :
              (Finset.univ.filter fun z : ZMod p => (p + 1) / 2 ≤ z.val).card = (p - 1) / 2 := by
            have heq :
                (Finset.univ.filter fun z : ZMod p => (p + 1) / 2 ≤ z.val).image ZMod.val =
                Finset.Ico ((p + 1) / 2) p := by
              ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_Ico]
              constructor
              · rintro ⟨z, hz, rfl⟩; exact ⟨hz, z.val_lt⟩
              · rintro ⟨hk1, hk2⟩
                refine ⟨(k : ZMod p), ?_, ZMod.val_natCast_of_lt hk2⟩
                rw [ZMod.val_natCast_of_lt hk2]; exact hk1
            rw [← Finset.card_image_of_injective _ (ZMod.val_injective p), heq, Nat.card_Ico]
            omega
          exact hcard2 ▸ Finset.card_le_card hsub
      exact_mod_cast hcard_nat
    let gMod (xE : Fin E.card → Bool) : ZMod p :=
      ((a₀' + ∑ j : Fin E.card, a (eE j).1 * ((xE j).toNat : ℤ)) : ZMod p)
    have hset_eq :
        {xE : Fin E.card → Bool | comb xE ∈ targetSet} = gMod ⁻¹' (M : Set (ZMod p)) := by
      ext xE
      simp only [targetSet, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, M,
        Finset.mem_filter, Finset.mem_univ, true_and, hcomb_S, hcomb_U, wantBit]
      have hg : gMod xE = ((a₀' + ∑ j : Fin E.card, a (eE j).1 * ((xE j).toNat : ℤ)) : ZMod p) :=
        rfl
      rw [hg, ← Int.cast_add, ← mmMod_int_eq_zmod]
      cases mmMod p (a₀' + ∑ j : Fin E.card, a (eE j).1 * ((xE j).toNat : ℤ)) <;>
        cases c <;> cases target <;> decide
    rw [hset_eq, ← PMF.toOuterMeasure_map_apply]
    have htvd : tvd (πE.map gMod) (uniformOfFintype (ZMod p)) ≤
        Real.sqrt p * Real.exp (-(E.card : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) :=
      tvd_weighted_sum_bernoulli_mod_prime_le hp a₀' (fun j => a (eE j).1)
        (fun j => ha_ndvd (eE j).1) (fun j => b (eE j).1) B (fun j => hb (eE j).1) hB
    have hprob := abs_prob_mem_sub_card_div_le_tvd (πE.map gMod) M
    have hM_div : (1 / 2 : ℝ) - 1 / (2 * (p : ℝ)) ≤ (M.card : ℝ) / (p : ℝ) := by
      have hp_odd_R : (((p - 1) / 2 : ℕ) : ℝ) = ((p : ℝ) - 1) / 2 := by
        have h1 : 2 * ((p - 1) / 2) + 1 = p := by omega
        have h2 : ((2 * ((p - 1) / 2) + 1 : ℕ) : ℝ) = (p : ℝ) := by exact_mod_cast h1
        push_cast at h2; linarith
      have hle' : ((p : ℝ) - 1) / 2 ≤ (M.card : ℝ) := hp_odd_R ▸ hM_card
      rw [show (1 / 2 : ℝ) - 1 / (2 * (p : ℝ)) = ((p : ℝ) - 1) / (2 * (p : ℝ)) by
        field_simp]
      rw [div_le_div_iff₀ (by positivity) hp_pos]
      nlinarith
    have hexp_mono : Real.exp (-(E.card : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) ≤
        Real.exp (-((t / 2 - m : ℕ) : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hcard_le : ((t / 2 - m : ℕ) : ℝ) ≤ (E.card : ℝ) := by
        exact_mod_cast (show t / 2 - m ≤ E.card by omega)
      have hfac_nn : 0 ≤ (1 - 4 * B ^ 2) / (p : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hcard_le hfac_nn
      linarith [show -(E.card : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2 =
        -((E.card : ℝ) * ((1 - 4 * B ^ 2) / (p : ℝ) ^ 2)) by ring,
        show -((t / 2 - m : ℕ) : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2 =
        -(((t / 2 - m : ℕ) : ℝ) * ((1 - 4 * B ^ 2) / (p : ℝ) ^ 2)) by ring]
    have hmain : (M.card : ℝ) / (p : ℝ) -
        Real.sqrt p * Real.exp (-(E.card : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) ≤
        ((πE.map gMod).toOuterMeasure (M : Set (ZMod p))).toReal := by
      have hab := (abs_le.mp hprob).1
      linarith [htvd]
    have h1 : 1 / (2 * (p : ℝ)) ≤ (1 + 2 * (m : ℝ) * (Amax : ℝ)) / (p : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hp_pos]
      have : (0 : ℝ) ≤ 2 * (m : ℝ) * (Amax : ℝ) := by positivity
      nlinarith
    have h2 : 0 ≤ (1 / 2 : ℝ) * (2 * B) ^ m := by positivity
    nlinarith [Real.sqrt_nonneg p]
  · -- Case 2: more than t / 2 of u_i are odd (so t / 2 ≤ O.card). Fix all even coordinates.
    have hO : t / 2 ≤ O.card := by omega
    refine pi_toOuterMeasure_ge_of_cond (fun i => bernoulliPMF (b i) (hb' i))
      (fun i => i ∈ O) targetSet _ fun y => ?_
    let eO : Fin O.card ≃ {i : Fin t // i ∈ O} := (Fintype.equivFinOfCardEq (by simp)).symm
    let πO := Cslib.Probability.PMF.pi (fun j : Fin O.card =>
      bernoulliPMF (b (eO j).1) (hb' (eO j).1))
    let comb (xO : Fin O.card → Bool) : Fin t → Bool :=
      (Equiv.piEquivPiSubtypeProd (fun i => i ∈ O) (fun _ => Bool)).symm
        (fun i => xO (eO.symm i), y)
    refine le_trans (b := (πO.toOuterMeasure {xO | comb xO ∈ targetSet}).toReal) ?_ (le_of_eq ?_)
    swap
    · rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      let eqv : (Fin O.card → Bool) ≃ ({i : Fin t // i ∈ O} → Bool) :=
        Equiv.arrowCongr eO (Equiv.refl Bool)
      rw [← Equiv.sum_comp eqv]
      refine Finset.sum_congr rfl fun xO _ => ?_
      have heqv_app : eqv xO = fun i => xO (eO.symm i) := rfl
      by_cases h : comb xO ∈ targetSet
      · simp only [Set.mem_ofPred_eq, heqv_app]
        have h' : (Equiv.piEquivPiSubtypeProd (fun i => i ∈ O) (fun _ => Bool)).symm
            (fun i => xO (eO.symm i), y) ∈ targetSet := h
        simp only [h, h', ↓reduceIte, πO, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
        convert Fintype.prod_equiv eO (fun j => (bernoulliPMF (b (eO j).1) (hb' (eO j).1)
          (xO j)).toReal) (fun i => (bernoulliPMF (b i.1) (hb' i.1) (eqv xO i)).toReal)
          fun j => by simp [heqv_app]
        rfl
      · simp only [Set.mem_ofPred_eq, heqv_app]
        have h' : (Equiv.piEquivPiSubtypeProd (fun i => i ∈ O) (fun _ => Bool)).symm
            (fun i => xO (eO.symm i), y) ∉ targetSet := h
        simp only [h, h', ↓reduceIte]
    -- Split Fin O.card into first k₁ = O.card - m indices and last m indices
    let k₁ : ℕ := O.card - m
    have hk_eq : k₁ + m = O.card := by omega
    let idx₁ (j : Fin k₁) : Fin O.card := ⟨j.1, by omega⟩
    let idx₂ (j : Fin m) : Fin O.card := ⟨k₁ + j.1, by omega⟩
    let splitEquivO : (Fin O.card → Bool) ≃ (Fin k₁ → Bool) × (Fin m → Bool) :=
      { toFun := fun x => (fun j => x (idx₁ j), fun j => x (idx₂ j))
        invFun := fun p => fun i =>
          if hi : i.1 < k₁ then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - k₁, by omega⟩
        left_inv := fun x => by
          funext i
          by_cases hi : i.1 < k₁
          · simp [idx₁, hi]
          · simp [idx₂, hi, show k₁ + (i.1 - k₁) = i.1 by omega]
        right_inv := fun ⟨x₁, x₂⟩ => by
          ext j
          · simp [idx₁, j.2]
          · simp [idx₂, show ¬ (k₁ + j.1 < k₁) by omega, show k₁ + j.1 - k₁ = j.1 by omega] }
    let π₁ := Cslib.Probability.PMF.pi (fun j : Fin k₁ =>
      bernoulliPMF (b (eO (idx₁ j)).1) (hb' (eO (idx₁ j)).1))
    let π₂ := Cslib.Probability.PMF.pi (fun j : Fin m =>
      bernoulliPMF (b (eO (idx₂ j)).1) (hb' (eO (idx₂ j)).1))
    have hfacO : ∀ x₁ : Fin k₁ → Bool, ∀ x₂ : Fin m → Bool,
        (πO (splitEquivO.symm (x₁, x₂))).toReal = (π₁ x₁).toReal * (π₂ x₂).toReal := by
      intro x₁ x₂
      simp only [πO, π₁, π₂, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      have hpart : ∀ f : Fin O.card → ℝ,
          ∏ i : Fin O.card, f i = (∏ j : Fin k₁, f (idx₁ j)) * (∏ j : Fin m, f (idx₂ j)) := by
        intro f
        let eFin : Fin O.card ≃ Fin k₁ ⊕ Fin m :=
          (finCongr hk_eq.symm).trans finSumFinEquiv.symm
        rw [← Equiv.prod_comp eFin.symm, Fintype.prod_sum_type]
        refine congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun j _ => congrArg f (Fin.ext (by simp [eFin, idx₁])))
          (Finset.prod_congr rfl fun j _ => congrArg f (Fin.ext (by simp [eFin, idx₂])))
      rw [hpart]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp [splitEquivO, idx₁, j.2]
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp [splitEquivO, idx₂, show ¬ (k₁ + j.1 < k₁) by omega,
          show k₁ + j.1 - k₁ = j.1 by omega]
    let a₀' : ℤ := a₀ + ∑ i : {i : Fin t // i ∉ O}, a i.1 * ((y i).toNat : ℤ)
    let c₀ : Bool := intParity (u₀ + ∑ i : {i : Fin t // i ∉ O}, u i.1 * ((y i).toNat : ℤ))
    let S₁ (x₁ : Fin k₁ → Bool) : ℤ := a₀' + ∑ j : Fin k₁, a (eO (idx₁ j)).1 * ((x₁ j).toNat : ℤ)
    let S₂ (x₂ : Fin m → Bool) : ℤ := ∑ j : Fin m, a (eO (idx₂ j)).1 * ((x₂ j).toNat : ℤ)
    have hS_split : ∀ x₁ x₂,
        a₀ + ∑ i : Fin t, a i * ((comb (splitEquivO.symm (x₁, x₂)) i).toNat : ℤ) =
        S₁ x₁ + S₂ x₂ := by
      intro x₁ x₂
      rw [← Finset.sum_add_sum_compl O]
      have h1 : ∑ i ∈ O, a i * ((comb (splitEquivO.symm (x₁, x₂)) i).toNat : ℤ) =
          (∑ j : Fin k₁, a (eO (idx₁ j)).1 * ((x₁ j).toNat : ℤ)) +
          (∑ j : Fin m, a (eO (idx₂ j)).1 * ((x₂ j).toNat : ℤ)) := by
        rw [← Finset.sum_coe_sort O, ← Equiv.sum_comp eO]
        have hpart : ∀ f : Fin O.card → ℤ,
            ∑ i : Fin O.card, f i = (∑ j : Fin k₁, f (idx₁ j)) + (∑ j : Fin m, f (idx₂ j)) := by
          intro f
          let eFin : Fin O.card ≃ Fin k₁ ⊕ Fin m :=
            (finCongr hk_eq.symm).trans finSumFinEquiv.symm
          rw [← Equiv.sum_comp eFin.symm, Fintype.sum_sum_type]
          refine congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext (by simp [eFin, idx₁])))
            (Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext (by simp [eFin, idx₂])))
        rw [hpart]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp [comb, Equiv.piEquivPiSubtypeProd, splitEquivO, idx₁, j.2]
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp [comb, Equiv.piEquivPiSubtypeProd, splitEquivO, idx₂,
            show ¬ (k₁ + j.1 < k₁) by omega, show k₁ + j.1 - k₁ = j.1 by omega]
      have h2 : ∑ i ∈ Oᶜ, a i * ((comb (splitEquivO.symm (x₁, x₂)) i).toNat : ℤ) =
          ∑ i : {i : Fin t // i ∉ O}, a i.1 * ((y i).toNat : ℤ) := by
        rw [← Finset.sum_coe_sort Oᶜ]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun i => Finset.mem_compl) _ _ fun i => ?_
        simp only [comb, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk,
          Finset.mem_compl.mp i.2, ↓reduceDIte]
        rfl
      rw [h1, h2]; simp only [S₁, S₂, a₀']; ring
    have hU_split : ∀ x₁ x₂,
        intParity (u₀ + ∑ i : Fin t, u i * ((comb (splitEquivO.symm (x₁, x₂)) i).toNat : ℤ)) =
        xor c₀ (xor (parity x₁) (parity x₂)) := by
      intro x₁ x₂
      rw [← Finset.sum_add_sum_compl O]
      have h2 : ∑ i ∈ Oᶜ, u i * ((comb (splitEquivO.symm (x₁, x₂)) i).toNat : ℤ) =
          ∑ i : {i : Fin t // i ∉ O}, u i.1 * ((y i).toNat : ℤ) := by
        rw [← Finset.sum_coe_sort Oᶜ]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun i => Finset.mem_compl) _ _ fun i => ?_
        simp only [comb, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk,
          Finset.mem_compl.mp i.2, ↓reduceDIte]
        rfl
      have h1 : intParity (∑ i ∈ O, u i * ((comb (splitEquivO.symm (x₁, x₂)) i).toNat : ℤ)) =
          xor (parity x₁) (parity x₂) := by
        rw [← Finset.sum_coe_sort O, hintParity_sum, ← Equiv.sum_comp eO]
        have hpart : ∀ f : Fin O.card → ℤ,
            ∑ i : Fin O.card, f i = (∑ j : Fin k₁, f (idx₁ j)) + (∑ j : Fin m, f (idx₂ j)) := by
          intro f
          let eFin : Fin O.card ≃ Fin k₁ ⊕ Fin m :=
            (finCongr hk_eq.symm).trans finSumFinEquiv.symm
          rw [← Equiv.sum_comp eFin.symm, Fintype.sum_sum_type]
          refine congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext (by simp [eFin, idx₁])))
            (Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext (by simp [eFin, idx₂])))
        rw [hpart, intParity_add]
        refine congrArg₂ xor ?_ ?_
        · simp only [parity_eq, hammingWeight_eq]
          congr 1; push_cast
          refine Finset.sum_congr rfl fun j _ => ?_
          have hoddj : intParity (u (eO (idx₁ j)).1) = true :=
            (Finset.mem_filter.mp (eO (idx₁ j)).2).2
          have hbit : comb (splitEquivO.symm (x₁, x₂)) (eO (idx₁ j)).1 = x₁ j := by
            simp [comb, Equiv.piEquivPiSubtypeProd, splitEquivO, idx₁, j.2]
          rw [hbit, intParity_mul, hoddj]
          cases x₁ j <;> simp [intParity_eq]
        · simp only [parity_eq, hammingWeight_eq]
          congr 1; push_cast
          refine Finset.sum_congr rfl fun j _ => ?_
          have hoddj : intParity (u (eO (idx₂ j)).1) = true :=
            (Finset.mem_filter.mp (eO (idx₂ j)).2).2
          have hbit : comb (splitEquivO.symm (x₁, x₂)) (eO (idx₂ j)).1 = x₂ j := by
            simp [comb, Equiv.piEquivPiSubtypeProd, splitEquivO, idx₂,
              show ¬ (k₁ + j.1 < k₁) by omega, show k₁ + j.1 - k₁ = j.1 by omega]
          rw [hbit, intParity_mul, hoddj]
          cases x₂ j <;> simp [intParity_eq]
      rw [h2, show u₀ + ((∑ i ∈ O, u i * ((comb (splitEquivO.symm (x₁, x₂)) i).toNat : ℤ)) +
          ∑ i : {i : Fin t // i ∉ O}, u i.1 * ((y i).toNat : ℤ)) =
          (u₀ + ∑ i : {i : Fin t // i ∉ O}, u i.1 * ((y i).toNat : ℤ)) +
          ∑ i ∈ O, u i * ((comb (splitEquivO.symm (x₁, x₂)) i).toNat : ℤ) by ring,
        intParity_add, h1]
    let Δ : ℕ := m * Amax
    let SafeSet : Finset (ZMod p) := Finset.univ.filter fun z : ZMod p =>
      z.val + Δ < (p + 1) / 2 ∨ ((p + 1) / 2 ≤ z.val ∧ z.val + Δ < p)
    have hS2_bounds : ∀ x₂ : Fin m → Bool, 0 ≤ S₂ x₂ ∧ S₂ x₂ ≤ (Δ : ℤ) := by
      intro x₂
      constructor
      · refine Finset.sum_nonneg fun j _ => ?_
        exact mul_nonneg (ha_pos _).le (Nat.cast_nonneg _)
      · calc S₂ x₂ ≤ ∑ _j : Fin m, (Amax : ℤ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              cases x₂ j
              · simp
              · simp [ha_le]
          _ = (Δ : ℤ) := by simp [Δ]
    have hinner : ∀ x₁ : Fin k₁ → Bool, (S₁ x₁ : ZMod p) ∈ SafeSet →
        (1 / 2 : ℝ) - (1 / 2) * (2 * B) ^ m ≤
          ∑ x₂ : Fin m → Bool,
            if comb (splitEquivO.symm (x₁, x₂)) ∈ targetSet then (π₂ x₂).toReal else 0 := by
      intro x₁ hsafe1
      have hsafe' : ((S₁ x₁ : ZMod p).val + Δ < (p + 1) / 2) ∨
          ((p + 1) / 2 ≤ (S₁ x₁ : ZMod p).val ∧ (S₁ x₁ : ZMod p).val + Δ < p) :=
        (Finset.mem_filter.mp hsafe1).2
      let wantPar : Bool := xor (mmMod p (S₁ x₁)) (xor c₀ target)
      have hmatch : ∀ x₂ : Fin m → Bool,
          comb (splitEquivO.symm (x₁, x₂)) ∈ targetSet ↔
            parity x₂ = xor (parity x₁) wantPar := by
        intro x₂
        simp only [targetSet, Set.mem_ofPred_eq, hS_split, hU_split]
        have hmm : mmMod p (S₁ x₁ + S₂ x₂) = mmMod p (S₁ x₁) := by
          obtain ⟨hnn, hle⟩ := hS2_bounds x₂
          set δ : ℕ := (S₂ x₂).toNat
          have hδ_eq : (δ : ℤ) = S₂ x₂ := Int.toNat_of_nonneg hnn
          have hδ_le : δ ≤ Δ := by omega
          have hmod_eq : (S₁ x₁ + S₂ x₂) % (p : ℤ) =
              (((S₁ x₁ : ZMod p).val : ℤ) + (δ : ℤ)) % (p : ℤ) := by
            have h1 : (((S₁ x₁ : ZMod p).val : ℕ) : ℤ) = S₁ x₁ % (p : ℤ) := by
              have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
              have hnn1 : 0 ≤ S₁ x₁ % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp0)
              have hlt1 : (S₁ x₁ % (p : ℤ)).toNat < p := by
                have := Int.emod_lt_of_pos (S₁ x₁) hp0; omega
              have hcast : ((S₁ x₁ % (p : ℤ)).toNat : ZMod p) = (S₁ x₁ : ZMod p) := by
                rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn1]
                exact ZMod.intCast_mod _ p
              rw [← hcast, ZMod.val_natCast_of_lt hlt1, Int.toNat_of_nonneg hnn1]
            rw [h1, hδ_eq, Int.emod_add_emod]
          calc mmMod p (S₁ x₁ + S₂ x₂)
              = mmMod p ((S₁ x₁ + S₂ x₂) % (p : ℤ)) := (mmMod_emod p _).symm
            _ = mmMod p ((((S₁ x₁ : ZMod p).val : ℤ) + (δ : ℤ)) % (p : ℤ)) := by rw [hmod_eq]
            _ = mmMod p (((S₁ x₁ : ZMod p).val : ℤ) + (δ : ℤ)) := mmMod_emod p _
            _ = mmMod p (((S₁ x₁ : ZMod p).val : ℕ) : ℤ) :=
                mmMod_eq_of_safe hodd _ Δ hsafe' δ hδ_le
            _ = mmMod p (S₁ x₁) := (mmMod_int_eq_zmod (S₁ x₁)).symm
        rw [hmm]
        simp only [wantPar]
        cases mmMod p (S₁ x₁) <;> cases c₀ <;> cases parity x₁ <;>
          cases parity x₂ <;> cases target <;> decide
      have hpar_bound := abs_prob_xor_sub_half_le (fun j => b (eO (idx₂ j)).1) B
        (fun j => hb (eO (idx₂ j)).1) hB (xor (parity x₁) wantPar)
      have hlow : (1 / 2 : ℝ) - (1 / 2) * (2 * B) ^ m ≤
          (π₂.toOuterMeasure {x₂ | parity x₂ = xor (parity x₁) wantPar}).toReal := by
        linarith [(abs_le.mp hpar_bound).1]
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hlow
      refine hlow.trans_eq ?_
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      simp [hmatch x₂]
    -- Outer probability over x₁
    have hprob_safe : 1 - 2 * (Δ : ℝ) / (p : ℝ) -
        Real.sqrt p * Real.exp (-(k₁ : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) ≤
        (π₁.toOuterMeasure {x₁ | (S₁ x₁ : ZMod p) ∈ SafeSet}).toReal := by
      let g₁ (x₁ : Fin k₁ → Bool) : ZMod p :=
        ((a₀' + ∑ j : Fin k₁, a (eO (idx₁ j)).1 * ((x₁ j).toNat : ℤ)) : ZMod p)
      have hset : {x₁ : Fin k₁ → Bool | (S₁ x₁ : ZMod p) ∈ SafeSet} =
          g₁ ⁻¹' (SafeSet : Set (ZMod p)) := by
        ext x₁; simp [g₁, S₁]
      rw [hset, ← PMF.toOuterMeasure_map_apply]
      have htvd : tvd (π₁.map g₁) (uniformOfFintype (ZMod p)) ≤
          Real.sqrt p * Real.exp (-(k₁ : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) :=
        tvd_weighted_sum_bernoulli_mod_prime_le hp a₀' (fun j => a (eO (idx₁ j)).1)
          (fun j => ha_ndvd (eO (idx₁ j)).1) (fun j => b (eO (idx₁ j)).1) B
          (fun j => hb (eO (idx₁ j)).1) hB
      have hmem := abs_prob_mem_sub_card_div_le_tvd (π₁.map g₁) SafeSet
      have hcard := card_safeSet_ge (p := p) Δ
      have hdiv : 1 - 2 * (Δ : ℝ) / (p : ℝ) ≤ (SafeSet.card : ℝ) / (p : ℝ) := by
        rw [show (1 : ℝ) - 2 * (Δ : ℝ) / (p : ℝ) = ((p : ℝ) - 2 * (Δ : ℝ)) / (p : ℝ) by field_simp]
        exact (div_le_div_iff_of_pos_right hp_pos).mpr hcard
      have hab := (abs_le.mp hmem).1
      linarith [htvd]
    -- Combine outer and inner bounds
    have htotal : ((1 / 2 : ℝ) - (1 / 2) * (2 * B) ^ m) *
        (π₁.toOuterMeasure {x₁ | (S₁ x₁ : ZMod p) ∈ SafeSet}).toReal ≤
        (πO.toOuterMeasure {xO | comb xO ∈ targetSet}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
      rw [← Equiv.sum_comp splitEquivO.symm, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x₁ _ => ?_
      by_cases hsafe1 : (S₁ x₁ : ZMod p) ∈ SafeSet
      · simp only [Set.mem_ofPred_eq, hsafe1, ↓reduceIte]
        rw [mul_comm]
        refine (mul_le_mul_of_nonneg_left (hinner x₁ hsafe1) ENNReal.toReal_nonneg).trans_eq ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [hfacO]; split_ifs <;> ring
      · simp only [Set.mem_ofPred_eq, hsafe1, ↓reduceIte, mul_zero]
        exact Finset.sum_nonneg fun x₂ _ => by split_ifs <;> positivity
    have hhalf_nn : 0 ≤ (1 / 2 : ℝ) - (1 / 2) * (2 * B) ^ m := by
      have h2B1 : 2 * B ≤ 1 := by linarith
      have hpow : (2 * B) ^ m ≤ 1 := pow_le_one₀ (by positivity) h2B1
      linarith
    have hhalf_le : (1 / 2 : ℝ) - (1 / 2) * (2 * B) ^ m ≤ 1 / 2 := by
      have : (0 : ℝ) ≤ (1 / 2) * (2 * B) ^ m := by positivity
      linarith
    have hexp_mono : Real.exp (-(k₁ : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) ≤
        Real.exp (-((t / 2 - m : ℕ) : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hkle : ((t / 2 - m : ℕ) : ℝ) ≤ (k₁ : ℝ) := by
        exact_mod_cast (show t / 2 - m ≤ k₁ by omega)
      have hfac_nn : 0 ≤ (1 - 4 * B ^ 2) / (p : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hkle hfac_nn
      linarith [show -(k₁ : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2 =
        -((k₁ : ℝ) * ((1 - 4 * B ^ 2) / (p : ℝ) ^ 2)) by ring,
        show -((t / 2 - m : ℕ) : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2 =
        -(((t / 2 - m : ℕ) : ℝ) * ((1 - 4 * B ^ 2) / (p : ℝ) ^ 2)) by ring]
    have hΔR : (Δ : ℝ) = (m : ℝ) * (Amax : ℝ) := by simp [Δ]
    have hprod_ge : (1 / 2 : ℝ) - (1 + 2 * (m : ℝ) * (Amax : ℝ)) / (p : ℝ) -
          (1 / 2) * (2 * B) ^ m -
          Real.sqrt p * Real.exp (-((t / 2 - m : ℕ) : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) ≤
        ((1 / 2 : ℝ) - (1 / 2) * (2 * B) ^ m) *
          (1 - 2 * (Δ : ℝ) / (p : ℝ) -
            Real.sqrt p * Real.exp (-(k₁ : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2)) := by
      set q₁ : ℝ := 2 * (Δ : ℝ) / (p : ℝ) +
          Real.sqrt p * Real.exp (-(k₁ : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2)
      have hq1_nn : 0 ≤ q₁ := by positivity
      have hq1_le : q₁ ≤ (1 + 2 * (m : ℝ) * (Amax : ℝ)) / (p : ℝ) +
          Real.sqrt p * Real.exp (-((t / 2 - m : ℕ) : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) := by
        simp only [q₁, hΔR]
        have h1p : 0 ≤ 1 / (p : ℝ) := by positivity
        have hsq : Real.sqrt p * Real.exp (-(k₁ : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) ≤
            Real.sqrt p * Real.exp (-((t / 2 - m : ℕ) : ℝ) * (1 - 4 * B ^ 2) / (p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_mono (Real.sqrt_nonneg p)
        linarith [show (1 + 2 * (m : ℝ) * (Amax : ℝ)) / (p : ℝ) =
          1 / (p : ℝ) + 2 * ((m : ℝ) * (Amax : ℝ)) / (p : ℝ) by ring]
      have hmul1 : ((1 / 2 : ℝ) - (1 / 2) * (2 * B) ^ m) * (1 - q₁) ≥
          ((1 / 2 : ℝ) - (1 / 2) * (2 * B) ^ m) - (1 / 2) * q₁ := by nlinarith
      linarith
    exact hprod_ge.trans ((mul_le_mul_of_nonneg_left hprob_safe hhalf_nn).trans htotal)

/-- Specialization of `lem_MMP_of_sum_explicit` to uniform bits (`B = 0`, `m = 1`), directly
proving the explicit form of Lemma 6.5 (`lem:MMP_of_sum`). -/
theorem lem_MMP_of_sum {p t : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1)
    (ht : 2 ≤ t) (a₀ : ℤ) (a : Fin t → ℤ) (Amax : ℕ)
    (ha_pos : ∀ i, 0 < a i) (ha_le : ∀ i, a i ≤ Amax) (hAp : Amax < p)
    (u₀ : ℤ) (u : Fin t → ℤ) (target : Bool) :
    (1 / 2 : ℝ) - (1 + 2 * (Amax : ℝ)) / (p : ℝ) -
        Real.sqrt p * Real.exp (-((t / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) ≤
      ((uniformOfFintype (Fin t → Bool)).toOuterMeasure {x : Fin t → Bool |
        xor (mmMod p (a₀ + ∑ i, a i * ((x i).toNat : ℤ)))
            (intParity (u₀ + ∑ i, u i * ((x i).toNat : ℤ))) = target}).toReal := by
  have h := lem_MMP_of_sum_explicit (m := 1) hp hodd a₀ a Amax ha_pos ha_le hAp u₀ u
    (fun _ => 0) 0 (fun _ => by norm_num) (by norm_num) (by omega) target
  have hpi : Cslib.Probability.PMF.pi (fun _ : Fin t => bernoulliPMF 0 (by norm_num)) =
      uniformOfFintype (Fin t → Bool) := iidBernoulliPMF_zero t
  rw [hpi] at h
  simpa using h

end Papers.arxiv_2301_00995
