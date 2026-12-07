module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Sanjeev Kumar,
   "Irreducibility via location of zeros", arXiv:2309.08502, https://arxiv.org/abs/2309.08502.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2309_08502.Examples

import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_08502.Example1Structure
import Papers.arxiv_2309_08502.FactorizationLemmas
import Papers.arxiv_2309_08502.MainTheorems

/-!
# Higher-Order Irreducibility for Example 1 (`example1Poly`)

This module complements `Papers.arxiv_2309_08502.Examples` with direct irreducibility theorems
for Section 3, Example 1 (`JSSK2023v4.tex`, lines 288–300) of Jitender Singh and Sanjeev Kumar,
*Irreducibility via location of zeros* (`arXiv:2309.08502v2`), bypassing the paper's higher-order
derivation of Theorem 1 for `ℓ ≥ 2`.

## Main declarations

* `Papers.arxiv_2309_08502.irreducible_example1Poly_of_coprime_sub`: irreducibility of
  `example1Poly p ℓ m k d ε` for all `ℓ ≥ 1` with `k.Coprime (m - ℓ)`.
* `Papers.arxiv_2309_08502.irreducible_example1Poly_of_not_dvd_tri`: irreducibility of
  `example1Poly p ℓ m k d ε` for all `ℓ ≥ 1` with `¬ p ∣ (ℓ * (ℓ + 1) / 2)`.
* `Papers.arxiv_2309_08502.irreducible_example1Poly_of_d_eq_one_of_not_sq_dvd_tri`:
  irreducibility of `example1Poly p ℓ m k 1 ε` for all `ℓ ≥ 1` with `¬ p ^ 2 ∣ (ℓ * (ℓ + 1) / 2)`.
* `Papers.arxiv_2309_08502.irreducible_example1Poly`: unconditional irreducibility of
  `example1Poly p ℓ m k d ε` in `ℤ[X]` for all `ℓ ≥ 1` under the parameter hypotheses of
  Example 1.
* `Papers.arxiv_2309_08502.irreducible_example1Poly_of_ell_le_five`: corollary for `1 ≤ ℓ ≤ 5`
  under the exact parameter hypotheses of Example 1.
-/

public section

open Polynomial

namespace Papers.arxiv_2309_08502

private lemma coeff_finset_sum_loc' {ι : Type*} (s : Finset ι) (g : ι → ℤ[X]) (i : ℕ) :
    (∑ x ∈ s, g x).coeff i = ∑ x ∈ s, (g x).coeff i :=
  map_sum (Polynomial.lcoeff ℤ i) g s

/-- For all `ℓ ≥ 1` and `m > ℓ`, `k ≥ m + ℓ`, `d ≥ 1`, prime `p ≥ 1 + d` with `p.Coprime ℓ`,
sign `ε ∈ {1, -1}`, if `k.Coprime (m - ℓ)`, then `example1Poly p ℓ m k d ε` is irreducible in
`ℤ[X]`. -/
theorem irreducible_example1Poly_of_coprime_sub {p ℓ m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 1 ≤ ℓ) (hm : ℓ < m) (hk : m + ℓ ≤ k) (hd1 : 1 ≤ d) (hpd : 1 + d ≤ p)
    (hpℓ : p.Coprime ℓ) (hcop : k.Coprime (m - ℓ)) (hε : ε = 1 ∨ ε = -1) :
    Irreducible (example1Poly p ℓ m k d ε) := by
  set f := example1Poly p ℓ m k d ε
  refine ⟨not_isUnit_example1Poly hp hm hd1 hε, fun f₁ f₂ hmul ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hnu₁, hnu₂⟩ := hboth
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, _, _, _, _, _, _, _,
    hp_lc₁, hp_lc₂, hf₁_deg, hf₂_deg, -, -, -, -, -, _, _, _, _⟩ :=
    example1Poly_factor_structure hp hℓ hm hk hd1 hpd hpℓ hε hnu₁ hnu₂ hmul
  have hdeg := natDegree_example1Poly (ε := ε) (k := k) hp hm hd1 hε
  have hnot_pd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd1 (by omega)
  have hres := dvd_coeff_sub_of_dvd_leadingCoeff_mul hf₁_deg hf₂_deg hmul hp (by omega)
    (by rw [hdeg]; omega) hcop
    (fun i hi₁ hi₂ ↦ by
      rw [hdeg, show m - (m - ℓ) = ℓ by omega] at hi₁
      rw [hdeg] at hi₂
      rcases eq_or_lt_of_le hi₂ with him_eq | him
      · dsimp [f]; rw [him_eq, coeff_example1Poly' hm]
        simp only [show ¬ m < ℓ by omega, hm.ne', ↓reduceIte]
        exact dvd_mul_of_dvd_left (dvd_mul_left ((p : ℤ) ^ k) ε) (d : ℤ)
      · dsimp [f]; rw [coeff_example1Poly' hm]
        simp only [show ¬ i < ℓ by omega, show i ≠ ℓ by omega, him.ne, ↓reduceIte]
        exact dvd_zero _)
    (fun hdvd_lc ↦ by
      rw [Polynomial.leadingCoeff, hdeg, coeff_example1Poly' hm] at hdvd_lc
      simp only [show ¬ m < ℓ by omega, hm.ne', ↓reduceIte, pow_succ] at hdvd_lc
      rcases hdvd_lc with ⟨q, hq⟩
      have hpk_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k (Int.natCast_ne_zero.mpr hp.ne_zero)
      have heq : ε * (d : ℤ) = (p : ℤ) * q := mul_left_cancel₀ hpk_ne (by linear_combination hq)
      have hpd_int : (p : ℤ) ∣ ε * (d : ℤ) := ⟨q, heq⟩
      have hpd_nat : p ∣ d := by
        rw [← Int.natCast_dvd_natCast]
        rcases hε with rfl | rfl
        · simpa using hpd_int
        · have hneg : (p : ℤ) ∣ -(d : ℤ) := by simpa using hpd_int
          exact dvd_neg.mp hneg
      exact hnot_pd hpd_nat)
    hp_lc₁ hp_lc₂
  dsimp [f] at hres
  rw [hdeg, show m - (m - ℓ) = ℓ by omega, coeff_example1Poly' hm] at hres
  simp only [show ¬ ℓ < ℓ by omega, ↓reduceIte, dvd_neg, Int.natCast_dvd_natCast] at hres
  exact hp.not_dvd_one (hpℓ ▸ Nat.dvd_gcd (dvd_refl p) hres)

private lemma example1Poly_pow_dvd_tri_of_factor {p ℓ m k d : ℕ} {ε : ℤ} {a : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : ℓ < m) (_hk : m + ℓ ≤ k) {h₁ h₂ : ℤ[X]} {u₁ r₁ u₂ r₂ : ℕ}
    (ha₁ : a ≤ u₁ - r₁) (ha₂ : a ≤ u₂ - r₂)
    (_hr₁_lt : 1 ≤ u₂ - r₂) (hu_sum : u₁ + u₂ = k + m) (hr_sum : r₁ + r₂ = ℓ)
    (hr₁ : r₁ ≤ u₁) (hr₂ : r₂ ≤ u₂)
    (hH_eq : h₁ * h₂ =
      (∑ i ∈ Finset.range ℓ, X ^ i) - C (ℓ : ℤ) * X ^ ℓ +
        C (ε * (p : ℤ) ^ (k + m - ℓ) * (d : ℤ)) * X ^ m)
    (hdvd₁ : (p : ℤ) ^ (u₁ - r₁) ∣ h₁.eval 1) (hdvd₂ : (p : ℤ) ^ (u₂ - r₂) ∣ h₂.eval 1) :
    (p : ℤ) ^ a ∣ ((ℓ * (ℓ + 1) / 2 : ℕ) : ℤ) := by
  let H : ℤ[X] := (∑ i ∈ Finset.range ℓ, X ^ i) - C (ℓ : ℤ) * X ^ ℓ +
    C (ε * (p : ℤ) ^ (k + m - ℓ) * (d : ℤ)) * X ^ m
  have ha_le : a ≤ k + m - ℓ := by omega
  have hdvd₁' : (p : ℤ) ^ a ∣ h₁.eval 1 := (pow_dvd_pow (p : ℤ) ha₁).trans hdvd₁
  have hdvd₂' : (p : ℤ) ^ a ∣ h₂.eval 1 := (pow_dvd_pow (p : ℤ) ha₂).trans hdvd₂
  have hH_der : (p : ℤ) ^ a ∣ H.derivative.eval 1 := by
    dsimp [H]
    rw [← hH_eq, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul]
    exact dvd_add (dvd_mul_of_dvd_right hdvd₂' _) (dvd_mul_of_dvd_left hdvd₁' _)
  dsimp [H] at hH_der
  rw [eval_one_derivative_H1 hℓ] at hH_der
  have hpow_dvd : (p : ℤ) ^ a ∣ ε * (p : ℤ) ^ (k + m - ℓ) * (d : ℤ) * (m : ℤ) :=
    dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) ha_le) ε) _) _
  exact dvd_neg.mp ((dvd_add_left hpow_dvd).mp hH_der)

/-- For all `ℓ ≥ 1` and `m > ℓ`, `k ≥ m + ℓ`, `d ≥ 1`, prime `p ≥ 1 + d` with `p.Coprime ℓ`,
sign `ε ∈ {1, -1}`, if `p` does not divide `ℓ * (ℓ + 1) / 2`, then `example1Poly p ℓ m k d ε`
is irreducible in `ℤ[X]`. -/
theorem irreducible_example1Poly_of_not_dvd_tri {p ℓ m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 1 ≤ ℓ) (hm : ℓ < m) (hk : m + ℓ ≤ k) (hd1 : 1 ≤ d) (hpd : 1 + d ≤ p)
    (hpℓ : p.Coprime ℓ) (hε : ε = 1 ∨ ε = -1) (hndvd : ¬ p ∣ (ℓ * (ℓ + 1) / 2)) :
    Irreducible (example1Poly p ℓ m k d ε) := by
  refine ⟨not_isUnit_example1Poly hp hm hd1 hε, fun f₁ f₂ hmul ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hnu₁, hnu₂⟩ := hboth
  obtain ⟨r₁, r₂, v₁, v₂, δ₁, δ₂, u₁, u₂, δ₁', δ₂', h₁, h₂,
    -, -, hr_sum, hrv₁, hrv₂, _, _, _, _, _, _, _, _, _, _, _, _, hu_sum, _, _, _,
    hv₁_u₁, hv₂_u₂, _, _, _, _, _, _, _, _, hH_eq, hp_eval_h₁, hp_eval_h₂, _, _⟩ :=
    example1Poly_factor_structure hp hℓ hm hk hd1 hpd hpℓ hε hnu₁ hnu₂ hmul
  have hdvd_tri := example1Poly_pow_dvd_tri_of_factor (a := 1) hℓ hm hk
    (by omega) (by omega) (by omega) hu_sum hr_sum (by omega) (by omega)
    hH_eq hp_eval_h₁ hp_eval_h₂
  rw [pow_one, Int.natCast_dvd_natCast] at hdvd_tri
  exact hndvd hdvd_tri

/-- For `d = 1` and all `ℓ ≥ 1`, `m > ℓ`, `k ≥ m + ℓ`, prime `p ≥ 2` with `p.Coprime ℓ`,
sign `ε ∈ {1, -1}`, if `p ^ 2` does not divide `ℓ * (ℓ + 1) / 2`, then
`example1Poly p ℓ m k 1 ε` is irreducible in `ℤ[X]`. -/
theorem irreducible_example1Poly_of_d_eq_one_of_not_sq_dvd_tri {p ℓ m k : ℕ} {ε : ℤ}
    (hp : p.Prime) (hℓ : 1 ≤ ℓ) (hm : ℓ < m) (hk : m + ℓ ≤ k) (hpℓ : p.Coprime ℓ)
    (hε : ε = 1 ∨ ε = -1) (hndvd : ¬ p ^ 2 ∣ (ℓ * (ℓ + 1) / 2)) :
    Irreducible (example1Poly p ℓ m k 1 ε) := by
  refine ⟨not_isUnit_example1Poly hp hm le_rfl hε, fun f₁ f₂ hmul ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hnu₁, hnu₂⟩ := hboth
  obtain ⟨r₁, r₂, v₁, v₂, δ₁, δ₂, u₁, u₂, δ₁', δ₂', h₁, h₂,
    -, -, hr_sum, hrv₁, hrv₂, _, hrv₁', hrv₂', hδ_mul, _, _, _, _, _, _, _, _, hu_sum, _, _, _,
    hv₁_u₁, hv₂_u₂, _, _, _, _, _, _, _, _, hH_eq, hp_eval_h₁, hp_eval_h₂, _, _⟩ :=
    example1Poly_factor_structure hp hℓ hm hk le_rfl hp.two_le hpℓ hε hnu₁ hnu₂ hmul
  have hδ₁ : δ₁ = 1 := Nat.eq_one_of_dvd_one ⟨δ₂, hδ_mul.symm⟩
  have hδ₂ : δ₂ = 1 := Nat.eq_one_of_dvd_one ⟨δ₁, by rw [mul_comm, hδ_mul]⟩
  have hr₁_lt := hrv₁' hδ₁
  have hr₂_lt := hrv₂' hδ₂
  have hdvd_tri := example1Poly_pow_dvd_tri_of_factor (a := 2) hℓ hm hk
    (by omega) (by omega) (by omega) hu_sum hr_sum (by omega) (by omega)
    hH_eq hp_eval_h₁ hp_eval_h₂
  have hdvd_nat : p ^ 2 ∣ ℓ * (ℓ + 1) / 2 := by exact_mod_cast hdvd_tri
  exact hndvd hdvd_nat

private lemma two_mul_le_two_pow : ∀ n : ℕ, 2 * n ≤ 2 ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 2 => by have := two_mul_le_two_pow (n + 1); rw [pow_succ']; omega

private lemma six_mul_le_three_pow_add_three : ∀ n : ℕ, 6 * n ≤ 3 ^ n + 3
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 2 => by have := six_mul_le_three_pow_add_three (n + 1); rw [pow_succ']; omega

private lemma p_sub_two_mul_le_pow {p : ℕ} (hp : 5 ≤ p) :
    ∀ v : ℕ, 1 ≤ v → (p - 2) * v + 2 ≤ p ^ v
  | 0, hv => by omega
  | 1, _ => by simp; omega
  | v + 2, _ => by
      have ih := p_sub_two_mul_le_pow hp (v + 1) (by omega)
      have h5n : 1 ≤ p ^ (v + 1) := Nat.one_le_pow (v + 1) p (by omega)
      have hsplit : p * p ^ (v + 1) = p ^ (v + 1) + (p - 1) * p ^ (v + 1) := by
        calc p * p ^ (v + 1) = (1 + (p - 1)) * p ^ (v + 1) := by congr 1; omega
          _ = p ^ (v + 1) + (p - 1) * p ^ (v + 1) := by ring
      have hmul : p - 2 ≤ (p - 1) * p ^ (v + 1) := by
        calc p - 2 ≤ p - 1 := by omega
          _ = (p - 1) * 1 := (mul_one _).symm
          _ ≤ (p - 1) * p ^ (v + 1) := Nat.mul_le_mul_left _ h5n
      have hmul2 : (p - 2) * (v + 2) = (p - 2) * (v + 1) + (p - 2) := by ring
      rw [pow_succ', hsplit]
      omega

private lemma tri_lt_two_pow : ∀ n : ℕ, 1 ≤ n → n * (n + 1) / 2 < 2 ^ (n + 1)
  | 0, h => by omega
  | 1, _ => by norm_num
  | 2, _ => by norm_num
  | n + 3, _ => by
      have ih := tri_lt_two_pow (n + 2) (by omega)
      have he2 : 2 ∣ (n + 2) * (n + 3) := by
        rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact ⟨(q + 1) * (2 * q + 3), by ring⟩
        · exact ⟨(2 * q + 3) * (q + 2), by ring⟩
      have hmul_le : (n + 3) * (n + 4) ≤ 2 * (2 * ((n + 2) * (n + 3) / 2)) := by
        rw [Nat.mul_div_cancel' he2]; nlinarith
      have hstep : (n + 3) * (n + 4) / 2 ≤ 2 * ((n + 2) * (n + 3) / 2) :=
        Nat.div_le_of_le_mul hmul_le
      calc
        (n + 3) * (n + 4) / 2 ≤ 2 * ((n + 2) * (n + 3) / 2) := hstep
        _ < 2 * 2 ^ (n + 3) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
        _ = 2 ^ (n + 4) := (pow_succ' 2 (n + 3)).symm

private lemma example1Poly_contra_of_val_gt {p ℓ m k d A E : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ1 : 1 ≤ ℓ) (hm : ℓ < m) (hk : m + ℓ ≤ k) (hd1 : 1 ≤ d) (hpd : 1 + d ≤ p)
    (hpℓ : p.Coprime ℓ) (hε : ε = 1 ∨ ε = -1) (hdvd_tri : p ∣ ℓ * (ℓ + 1) / 2)
    (hE_pos : 1 ≤ E) (hAE : (p = 2 → A = E + 1) ∧ (p ≠ 2 → A = E))
    (h2E_lt : 2 * E < k + m - ℓ)
    {H G fP fQ hP hQ : ℤ[X]} {rP rQ vP δP uP δP' uQ δQ' : ℕ}
    (hmulPQ : example1Poly p ℓ m k d ε = fP * fQ)
    (hfP_deg : 0 < fP.natDegree) (hrP_lt : rP < fP.natDegree)
    (hrP_pos : 1 ≤ rP) (hrQ_pos : 1 ≤ rQ) (hrPQ : rP + rQ = ℓ)
    (hrvP : rP ≤ vP) (hrvP' : δP = 1 → rP < vP)
    (hδP_d : δP ∣ d) (hδP'_d : δP' ∣ d) (hδQ'_d : δQ' ∣ d)
    (hvP_uP : vP + 1 ≤ uP) (hvP_eq : fP.leadingCoeff.natAbs = p ^ vP * δP)
    (huP_eq : (fP.eval (p : ℤ)).natAbs = p ^ uP * δP')
    (heval_p_nat : fP.leadingCoeff.natAbs * d ^ fP.natDegree < (fP.eval (p : ℤ)).natAbs)
    (huQ_eq : (fQ.eval (p : ℤ)).natAbs = p ^ uQ * δQ') (hrQ_le_uQ : rQ ≤ uQ)
    (_hH_def : H = (∑ i ∈ Finset.range ℓ, X ^ i) - C (ℓ : ℤ) * X ^ ℓ +
      C (ε * (p : ℤ) ^ (k + m - ℓ) * (d : ℤ)) * X ^ m)
    (hG_def : G = H.comp (X + 1))
    (hG_c1_val : padicValInt p (G.coeff 1) = E) (hG_c0_val : padicValInt p (G.coeff 0) = k + m - ℓ)
    (hG_coeff_ge1_dvd : ∀ t, 1 ≤ t → t ≤ ℓ →
      (p : ℤ) ^ (A - padicValNat p (t + 1)) ∣ G.coeff t)
    (hG_coeff_gt_dvd : ∀ t, ℓ < t → (p : ℤ) ^ (k + m - ℓ) ∣ G.coeff t)
    (hPQ_H : hP * hQ = H)
    (hgt_hP : ∀ i, rP < i → (p : ℤ) ∣ hP.coeff i) (hndvd_hP : ¬ (p : ℤ) ∣ hP.coeff rP)
    (hP_eq : fP.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ rP) * hP)
    (hQ_eq : fQ.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ rQ) * hQ)
    (hE_lt : E < uQ - rQ) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hG_wt_lb : ∀ {a b target : ℕ},
      target ≤ a * (k + m - ℓ) →
      (∀ t, 1 ≤ t → t ≤ ℓ → target ≤ a * (A - padicValNat p (t + 1)) + b * t) →
      (∀ t, G.coeff t ≠ 0 → target ≤ a * padicValInt p (G.coeff t) + b * t) := by
    intro a b target h0 hmid t ht_ne
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [hG_c0_val]; omega
    rcases le_or_gt t ℓ with htℓ | htℓ
    · have hdvd := hG_coeff_ge1_dvd t (Nat.pos_of_ne_zero ht0) htℓ
      have hv : A - padicValNat p (t + 1) ≤ padicValInt p (G.coeff t) :=
        ((padicValInt_dvd_iff _ _).mp hdvd).resolve_left ht_ne
      have hm1 := hmid t (Nat.pos_of_ne_zero ht0) htℓ
      have hmul1 : a * (A - padicValNat p (t + 1)) ≤ a * padicValInt p (G.coeff t) :=
        Nat.mul_le_mul_left a hv
      omega
    · have hdvd := hG_coeff_gt_dvd t htℓ
      have hv : k + m - ℓ ≤ padicValInt p (G.coeff t) :=
        ((padicValInt_dvd_iff _ _).mp hdvd).resolve_left ht_ne
      have hmul2 : a * (k + m - ℓ) ≤ a * padicValInt p (G.coeff t) :=
        Nat.mul_le_mul_left a hv
      omega
  set gP := hP.comp (X + 1)
  set gQ := hQ.comp (X + 1)
  have hg_mul : gQ * gP = G := by
    dsimp [gQ, gP]; rw [hG_def, ← Polynomial.mul_comp, mul_comm hQ hP, hPQ_H]
  have hgP_ne : gP ≠ 0 := fun h0 ↦ by
    have h0' := congr_arg (fun Q : ℤ[X] ↦ Q.coeff rP) h0
    rw [Polynomial.coeff_zero] at h0'
    exact not_dvd_comp_X_add_one_coeff hgt_hP hndvd_hP (h0'.symm ▸ dvd_zero _)
  have hQ_eval1 : (hQ.eval 1).natAbs = p ^ (uQ - rQ) * δQ' := by
    have hev := congr_arg (fun Q : ℤ[X] ↦ Q.eval 1) hQ_eq
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_one] at hev
    have habs := congr_arg Int.natAbs hev
    rw [huQ_eq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
    have hpow_u : p ^ uQ = p ^ rQ * p ^ (uQ - rQ) := by
      rw [← pow_add, Nat.add_sub_cancel' hrQ_le_uQ]
    rw [hpow_u, mul_assoc] at habs
    exact (mul_left_cancel₀ (pow_ne_zero rQ hp.ne_zero) habs).symm
  have hP_eval1 : (hP.eval 1).natAbs = p ^ (uP - rP) * δP' := by
    have hev := congr_arg (fun Q : ℤ[X] ↦ Q.eval 1) hP_eq
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_one] at hev
    have habs := congr_arg Int.natAbs hev
    rw [huP_eq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
    have hpow_u : p ^ uP = p ^ rP * p ^ (uP - rP) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow_u, mul_assoc] at habs
    exact (mul_left_cancel₀ (pow_ne_zero rP hp.ne_zero) habs).symm
  have hgQ_c0 : gQ.coeff 0 = hQ.eval 1 := by
    dsimp [gQ]; rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]; simp
  have hgP_c0 : gP.coeff 0 = hP.eval 1 := by
    dsimp [gP]; rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]; simp
  have hgQ_ne : gQ ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun Q : ℤ[X] ↦ Q.coeff 0) h0
    rw [Polynomial.coeff_zero, hgQ_c0] at this
    have ha : (hQ.eval 1).natAbs = 0 := by rw [this, Int.natAbs_zero]
    rw [hQ_eval1] at ha
    have hδQ'_pos : 0 < δQ' := Nat.pos_of_ne_zero fun h0' ↦ by simp [h0'] at hδQ'_d; omega
    exact (mul_pos (pow_pos hp.pos _) hδQ'_pos).ne' ha
  have hδP_pos : 1 ≤ δP := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hδP_d; omega
  have hδP'_pos : 1 ≤ δP' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hδP'_d; omega
  have hgP_c0_val : padicValInt p (gP.coeff 0) = uP - rP := by
    rw [hgP_c0]
    have hnot_pδ : ¬ p ∣ δP' := fun h ↦
      (Nat.not_dvd_of_pos_of_lt hd1 (by omega)) (h.trans hδP'_d)
    exact padicValInt_eq_of_natAbs_eq_pow_mul hp hnot_pδ hδP'_pos hP_eval1
  have hgQ_c1 : (p : ℤ) ^ (E + 1) ∣ gQ.coeff 0 := by
    rw [hgQ_c0, ← Nat.cast_pow, Int.ofNat_dvd_left, hQ_eval1]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p hE_lt) _
  have hG1_eq : G.coeff 1 = gQ.coeff 0 * gP.coeff 1 + gQ.coeff 1 * gP.coeff 0 := by
    rw [← hg_mul, Polynomial.coeff_mul]
    have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [ha1, Finset.sum_pair (by decide)]
  have hndvd_G1 : ¬ (p : ℤ) ^ (E + 1) ∣ G.coeff 1 := by
    have hG1_ne : G.coeff 1 ≠ 0 := fun h0 ↦ by
      rw [h0, padicValInt.zero] at hG_c1_val; omega
    rw [padicValInt_dvd_iff, hG_c1_val]; push Not; exact ⟨hG1_ne, by omega⟩
  have hndvd_term : ¬ (p : ℤ) ^ (E + 1) ∣ gQ.coeff 1 * gP.coeff 0 := fun hd ↦
    hndvd_G1 (hG1_eq ▸ dvd_add (dvd_mul_of_dvd_left hgQ_c1 _) hd)
  have hgQ_c1_ne : gQ.coeff 1 ≠ 0 := fun h0 ↦ hndvd_term (by simp [h0])
  have hgQ_c1_le : padicValInt p (gQ.coeff 1) + (uP - rP) ≤ E := by
    by_contra hgt; push Not at hgt
    have hval_add : E + 1 ≤ padicValInt p (gQ.coeff 1 * gP.coeff 0) := by
      have hgP_c0_ne : gP.coeff 0 ≠ 0 := fun h0 ↦ hndvd_term (by simp [h0])
      rw [padicValInt.mul hgQ_c1_ne hgP_c0_ne, hgP_c0_val]; omega
    exact hndvd_term ((padicValInt_dvd_iff (E + 1) _).mpr (Or.inr hval_add))
  have hgP_cr_ndvd : ¬ (p : ℤ) ∣ gP.coeff rP :=
    not_dvd_comp_X_add_one_coeff hgt_hP hndvd_hP
  have heval_fP_c : ∀ {c : ℝ}, 0 ≤ c →
      (∀ θ : ℂ, Polynomial.aeval θ fP = 0 → c < ‖((p : ℤ) : ℂ) - θ‖) →
      (p : ℝ) ^ vP * (δP : ℝ) * c ^ fP.natDegree < (p : ℝ) ^ uP * (δP' : ℝ) := by
    intro c hc hsep
    have hev := abs_leadingCoeff_mul_pow_lt_abs_eval hfP_deg (x := (p : ℤ)) hc hsep
    rw [abs_intCast_eq_natAbs, abs_intCast_eq_natAbs, hvP_eq, huP_eq] at hev
    push_cast at hev; exact hev
  have hroot_fP : ∀ θ : ℂ, Polynomial.aeval θ fP = 0 → ((p : ℝ) * ‖θ‖) ^ m < 3 := fun θ hθ ↦ by
    have hθf : Polynomial.aeval θ (example1Poly p ℓ m k d ε) = 0 := by
      rw [hmulPQ, map_mul, hθ, zero_mul]
    exact norm_mul_prime_pow_lt_three hp hℓ1 hm hk hd1 hε hθf
  have hsep_of_pow : ∀ {c : ℝ} {m₀ : ℕ}, 0 < c → m₀ ≤ m → (3 : ℝ) ≤ c ^ m₀ →
      ∀ θ : ℂ, Polynomial.aeval θ fP = 0 →
        (p : ℝ) - c / (p : ℝ) < ‖((p : ℤ) : ℂ) - θ‖ := by
    intro c m₀ hc hm₀ h3 θ hθ
    have hlt3 := hroot_fP θ hθ
    have hlt_c : (p : ℝ) * ‖θ‖ < c := by
      by_contra hle; push Not at hle
      have h3_le : (3 : ℝ) ≤ c ^ m := h3.trans (pow_le_pow_right₀ (by
        by_contra hc1; push Not at hc1
        have := pow_le_one₀ hc.le hc1.le (n := m₀)
        linarith) hm₀)
      have hpow_le : c ^ m ≤ ((p : ℝ) * ‖θ‖) ^ m := pow_le_pow_left₀ hc.le hle m
      linarith
    exact norm_sub_gt_of_norm_mul_lt hc.le hlt_c (by exact_mod_cast hp.pos)
  by_cases hp2 : p = 2
  · subst hp2
    have hd_eq1 : d = 1 := by omega
    subst hd_eq1
    have hδP_1 : δP = 1 := Nat.eq_one_of_dvd_one hδP_d
    have hδP'_1 : δP' = 1 := Nat.eq_one_of_dvd_one hδP'_d
    have hrP_lt_vP : rP < vP := hrvP' hδP_1
    have hA_eq : A = E + 1 := hAE.1 rfl
    have hG_lb := hG_wt_lb (a := 2) (b := 1) (target := 2 * E + 1) (by omega)
      (fun t ht1 _ ↦ by
        rw [hA_eq]
        have hpow : 2 ^ padicValNat 2 (t + 1) ≤ t + 1 :=
          Nat.le_of_dvd (by omega)
            ((Nat.padicValNat_def (p := 2) (n := t + 1)).symm ▸
              pow_multiplicity_dvd 2 (t + 1))
        have := two_mul_le_two_pow (padicValNat 2 (t + 1)); omega)
    have host := ostrowski_comp_X_add_one_bound hp (by norm_num) le_rfl hgQ_ne hgP_ne hg_mul hG_lb
      hgQ_c1_ne hgQ_c1_le hgP_cr_ndvd
    have huP_ub : 2 * (uP - rP) ≤ rP := by omega
    have hrP4 : 4 ≤ rP := by omega
    have hℓ_odd : ¬ 2 ∣ ℓ := fun h ↦ hp.not_dvd_one (hpℓ ▸ Nat.dvd_gcd (dvd_refl 2) h)
    have hm8 : 8 ≤ m := by
      have hℓ7 : 7 ≤ ℓ := by
        by_contra hlt7
        have hℓ5_eq : ℓ = 5 := by omega
        subst hℓ5_eq; norm_num at hdvd_tri
      omega
    have hev := heval_fP_c (c := 17 / 12) (by norm_num) fun θ hθ ↦ by
      have hns := hsep_of_pow (c := 7 / 6) (m₀ := 8) (by norm_num) hm8 (by norm_num) θ hθ
      norm_num at hns; exact hns
    rw [hδP_1, hδP'_1, Nat.cast_one, mul_one, mul_one] at hev
    have hev_sq : (2 : ℝ) ^ (2 * vP) * ((17 / 12 : ℝ) ^ 2) ^ fP.natDegree < (2 : ℝ) ^ (2 * uP) := by
      have hsq := pow_lt_pow_left₀ hev (by positivity) (by norm_num : 2 ≠ 0)
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm vP 2, mul_comm uP 2,
        show (17 / 12 : ℝ) ^ (fP.natDegree * 2) = ((17 / 12 : ℝ) ^ 2) ^ fP.natDegree by
          rw [mul_comm, pow_mul]] at hsq
      exact hsq
    have h289 : (2 : ℝ) ^ fP.natDegree < ((17 / 12 : ℝ) ^ 2) ^ fP.natDegree :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) hfP_deg.ne'
    have hlhs_le : (2 : ℝ) ^ (2 * vP + fP.natDegree) < (2 : ℝ) ^ (2 * uP) := by
      rw [pow_add]
      exact (mul_lt_mul_of_pos_left h289 (by positivity)).trans hev_sq
    have hexp_lt : 2 * vP + fP.natDegree < 2 * uP := by
      exact_mod_cast (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlhs_le
    omega
  · by_cases hp3 : p = 3
    · subst hp3
      have hA_eq : A = E := hAE.2 (by norm_num)
      have hG_lb := hG_wt_lb (a := 6) (b := 1) (target := 6 * E - 4) (by omega)
        (fun t ht1 _ ↦ by
          rw [hA_eq]
          rcases eq_or_ne t 1 with rfl | ht2
          · have hp32 : padicValNat 3 2 = 0 := by
              rw [Nat.padicValNat_def]
              exact multiplicity_eq_zero_of_not_dvd (by decide)
            rw [hp32]; omega
          · have hpow : 3 ^ padicValNat 3 (t + 1) ≤ t + 1 :=
              Nat.le_of_dvd (by omega)
                ((Nat.padicValNat_def (p := 3) (n := t + 1)).symm ▸
                  pow_multiplicity_dvd 3 (t + 1))
            have := six_mul_le_three_pow_add_three (padicValNat 3 (t + 1)); omega)
      have host := ostrowski_comp_X_add_one_bound hp (by norm_num) le_rfl hgQ_ne hgP_ne hg_mul hG_lb
        hgQ_c1_ne hgQ_c1_le hgP_cr_ndvd
      have huP_ub : 6 * (uP - rP) ≤ rP + 5 := by omega
      have hd_le2 : d ≤ 2 := by omega
      have hδP'_le2 : δP' ≤ 2 := (Nat.le_of_dvd hd1 hδP'_d).trans hd_le2
      by_cases hu1 : uP - rP ≤ 1
      · have hvP_eq_rP : vP = rP := by omega
        have huP_eq_rP : uP = rP + 1 := by omega
        by_cases hδ1 : δP = 1
        · have := hrvP' hδ1; omega
        · have hd2 : d = 2 := by have := Nat.le_of_dvd hd1 hδP_d; omega
          have hδP2 : δP = 2 := by have := Nat.le_of_dvd hd1 hδP_d; omega
          rw [hvP_eq, huP_eq, hd2, hδP2, huP_eq_rP, hvP_eq_rP] at heval_p_nat
          have h4_le : 4 ≤ 2 ^ fP.natDegree :=
            (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
          have hpow3 : 3 ^ (rP + 1) * δP' ≤ 3 ^ rP * 6 := by
            rw [pow_succ, mul_assoc]
            exact Nat.mul_le_mul_left (3 ^ rP) (by omega)
          have hmul4 : 3 ^ rP * 2 * 4 ≤ 3 ^ rP * 2 * 2 ^ fP.natDegree :=
            Nat.mul_le_mul_left (3 ^ rP * 2) h4_le
          have h8lt6 : 3 ^ rP * 8 < 3 ^ rP * 6 := by
            calc 3 ^ rP * 8 = 3 ^ rP * 2 * 4 := by ring
              _ ≤ 3 ^ rP * 2 * 2 ^ fP.natDegree := hmul4
              _ < 3 ^ (rP + 1) * δP' := heval_p_nat
              _ ≤ 3 ^ rP * 6 := hpow3
          exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (3 ^ rP) (by norm_num : 6 ≤ 8))) h8lt6
      · have hrP7 : 7 ≤ rP := by omega
        have hm9 : 9 ≤ m := by omega
        have hev := heval_fP_c (c := 787 / 300) (by norm_num) fun θ hθ ↦ by
          have hns := hsep_of_pow (c := 113 / 100) (m₀ := 9) (by norm_num) hm9 (by norm_num) θ hθ
          norm_num at hns; exact hns
        have hδP_1 : (1 : ℝ) ≤ (δP : ℝ) := by exact_mod_cast hδP_pos
        have hδP'_2 : (δP' : ℝ) ≤ 2 := by exact_mod_cast hδP'_le2
        have hev' : (3 : ℝ) ^ vP * (787 / 300 : ℝ) ^ fP.natDegree < (3 : ℝ) ^ uP * 2 := by
          calc
            (3 : ℝ) ^ vP * (787 / 300 : ℝ) ^ fP.natDegree ≤
                (3 : ℝ) ^ vP * (δP : ℝ) * (787 / 300 : ℝ) ^ fP.natDegree := by
              exact mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right (by positivity) hδP_1) (by positivity)
            _ < (3 : ℝ) ^ uP * (δP' : ℝ) := hev
            _ ≤ (3 : ℝ) ^ uP * 2 := mul_le_mul_of_nonneg_left hδP'_2 (by positivity)
        have hev6 : (3 : ℝ) ^ (6 * vP) * ((787 / 300 : ℝ) ^ 6) ^ fP.natDegree <
            (3 : ℝ) ^ (6 * uP) * 64 := by
          have h6 := pow_lt_pow_left₀ hev' (by positivity) (by norm_num : 6 ≠ 0)
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm vP 6, mul_comm uP 6,
            show (787 / 300 : ℝ) ^ (fP.natDegree * 6) = ((787 / 300 : ℝ) ^ 6) ^ fP.natDegree by
              rw [mul_comm, pow_mul]] at h6
          rw [show (2 : ℝ) ^ 6 = 64 by norm_num] at h6; exact h6
        have h3pow5 : (3 : ℝ) ^ (5 * fP.natDegree) < ((787 / 300 : ℝ) ^ 6) ^ fP.natDegree := by
          rw [pow_mul]
          exact pow_lt_pow_left₀ (by norm_num) (by positivity) hfP_deg.ne'
        have hrhs : (3 : ℝ) ^ (6 * uP) * 64 < (3 : ℝ) ^ (6 * uP + 4 * rP) := by
          rw [pow_add]
          have h64 : (64 : ℝ) < (3 : ℝ) ^ (4 * rP) := by
            calc (64 : ℝ) < (3 : ℝ) ^ 4 := by norm_num
              _ ≤ (3 : ℝ) ^ (4 * rP) := pow_le_pow_right₀ (by norm_num) (by omega)
          exact mul_lt_mul_of_pos_left h64 (by positivity)
        have hlhs_lt : (3 : ℝ) ^ (6 * vP + 5 * fP.natDegree) < (3 : ℝ) ^ (6 * uP + 4 * rP) := by
          rw [pow_add]
          exact ((mul_lt_mul_of_pos_left h3pow5 (by positivity)).trans hev6).trans hrhs
        have hexp_lt : 6 * vP + 5 * fP.natDegree < 6 * uP + 4 * rP := by
          exact_mod_cast (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp hlhs_lt
        omega
    · have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
      have hp5 : 5 ≤ p := by have := hp.two_le; omega
      have hA_eq : A = E := hAE.2 hp2
      have hG_lb := hG_wt_lb (a := p - 2) (b := 1) (target := (p - 2) * E + 1)
        (by
          calc (p - 2) * E + 1 ≤ (p - 2) * E + (p - 2) := by omega
            _ = (p - 2) * (E + 1) := by ring
            _ ≤ (p - 2) * (k + m - ℓ) := Nat.mul_le_mul_left _ (by omega))
        (fun t ht1 _ ↦ by
          rw [hA_eq]
          set v := padicValNat p (t + 1)
          have hv_dvd : p ^ v ∣ t + 1 := by
            dsimp [v]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p (t + 1)
          have hpow : p ^ v ≤ t + 1 := Nat.le_of_dvd (by omega) hv_dvd
          rcases eq_or_ne v 0 with hv0 | hv0
          · simp [hv0]; omega
          · have hpv := p_sub_two_mul_le_pow hp5 v (Nat.pos_of_ne_zero hv0)
            have hmul_sub : (p - 2) * E ≤ (p - 2) * (E - v) + (p - 2) * v := by
              rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
            omega)
      have host := ostrowski_comp_X_add_one_bound hp (by omega) le_rfl hgQ_ne hgP_ne hg_mul hG_lb
        hgQ_c1_ne hgQ_c1_le hgP_cr_ndvd
      have huP_ub : (p - 2) * (uP - rP) ≤ rP := by omega
      have hrP_ge : p - 2 ≤ rP := by
        calc p - 2 = (p - 2) * 1 := (mul_one _).symm
          _ ≤ (p - 2) * (uP - rP) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ rP := huP_ub
      have hp_dvd_ell1 : p ∣ ℓ + 1 := by
        have heven : 2 ∣ ℓ * (ℓ + 1) := by
          rcases Nat.even_or_odd ℓ with ⟨q, rfl⟩ | ⟨q, rfl⟩
          · exact ⟨q * (q + q + 1), by ring⟩
          · exact ⟨(2 * q + 1) * (q + 1), by ring⟩
        have hpm : p ∣ ℓ * (ℓ + 1) := hdvd_tri.trans ⟨2, by linarith [Nat.mul_div_cancel' heven]⟩
        exact (hp.dvd_mul.mp hpm).resolve_left fun h ↦
          hp.not_dvd_one (hpℓ ▸ Nat.dvd_gcd (dvd_refl p) h)
      have hp_le_ell1 : p ≤ ℓ + 1 := Nat.le_of_dvd (by omega) hp_dvd_ell1
      have hm5 : 5 ≤ m := by omega
      have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      have hsep : ∀ θ : ℂ, Polynomial.aeval θ fP = 0 →
          (p : ℝ) - 1 / 4 < ‖((p : ℤ) : ℂ) - θ‖ := fun θ hθ ↦ by
        have hns := hsep_of_pow (c := 5 / 4) (m₀ := 5) (by norm_num) hm5 (by norm_num) θ hθ
        have hdiv : (5 / 4 : ℝ) / (p : ℝ) ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      have hev := heval_fP_c (by linarith) hsep
      have hδP_1 : (1 : ℝ) ≤ (δP : ℝ) := by exact_mod_cast hδP_pos
      have hδP'_lt : (δP' : ℝ) < (p : ℝ) := by
        have := Nat.le_of_dvd hd1 hδP'_d
        exact_mod_cast (by omega : δP' < p)
      have hp14_ge1 : (1 : ℝ) ≤ (p : ℝ) - 1 / 4 := by linarith
      have hev_simp : (p : ℝ) ^ rP * ((p : ℝ) - 1 / 4) ^ (rP + 1) < (p : ℝ) ^ (uP + 1) := by
        calc
          (p : ℝ) ^ rP * ((p : ℝ) - 1 / 4) ^ (rP + 1) ≤
              (p : ℝ) ^ vP * ((p : ℝ) - 1 / 4) ^ fP.natDegree :=
            mul_le_mul (pow_le_pow_right₀ (by linarith) hrvP)
              (pow_le_pow_right₀ hp14_ge1 (by omega)) (by positivity) (by positivity)
          _ ≤ (p : ℝ) ^ vP * (δP : ℝ) * ((p : ℝ) - 1 / 4) ^ fP.natDegree :=
            mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right (by positivity) hδP_1) (by positivity)
          _ < (p : ℝ) ^ uP * (δP' : ℝ) := hev
          _ < (p : ℝ) ^ uP * (p : ℝ) := mul_lt_mul_of_pos_left hδP'_lt (by positivity)
          _ = (p : ℝ) ^ (uP + 1) := (pow_succ (p : ℝ) uP).symm
      have hp_sq_lt : (p : ℝ) ^ 2 < ((p : ℝ) - 1 / 4) ^ (p - 2) := by
        have hp_sq_lt3 : (p : ℝ) ^ 2 < ((p : ℝ) - 1 / 4) ^ 3 := by
          have h1 : (3 / 4 : ℝ) * (p : ℝ) ≤ (p : ℝ) - 1 / 4 := by linarith
          have h2 : (3 / 4 * (p : ℝ)) ^ 3 ≤ ((p : ℝ) - 1 / 4) ^ 3 :=
            pow_le_pow_left₀ (by linarith) h1 3
          have h3 : (3 / 4 * (p : ℝ)) ^ 3 = (27 / 64 : ℝ) * (p : ℝ) ^ 3 := by ring
          have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
          have h4 : (p : ℝ) ^ 2 < (27 / 64 : ℝ) * (p : ℝ) ^ 3 := by nlinarith
          linarith
        exact hp_sq_lt3.trans_le (pow_le_pow_right₀ hp14_ge1 (by omega))
      have hev_p2 :
          (p : ℝ) ^ ((p - 2) * rP + 2 * (rP + 1)) < (p : ℝ) ^ ((p - 2) * (uP + 1)) := by
        have hpow_p2 := pow_lt_pow_left₀ hev_simp (by positivity) (by omega : p - 2 ≠ 0)
        rw [mul_pow, ← pow_mul, mul_comm rP (p - 2)] at hpow_p2
        have hp_rhs : ((p : ℝ) ^ (uP + 1)) ^ (p - 2) = (p : ℝ) ^ ((p - 2) * (uP + 1)) := by
          rw [← pow_mul, mul_comm]
        have hp_lhs : (p : ℝ) ^ (2 * (rP + 1)) <
            (((p : ℝ) - 1 / 4) ^ (rP + 1)) ^ (p - 2) := by
          calc (p : ℝ) ^ (2 * (rP + 1)) = ((p : ℝ) ^ 2) ^ (rP + 1) := pow_mul _ 2 (rP + 1)
            _ < (((p : ℝ) - 1 / 4) ^ (p - 2)) ^ (rP + 1) :=
              pow_lt_pow_left₀ hp_sq_lt (by positivity) (by omega)
            _ = (((p : ℝ) - 1 / 4) ^ (rP + 1)) ^ (p - 2) := by
              rw [← pow_mul, mul_comm, pow_mul]
        calc (p : ℝ) ^ ((p - 2) * rP + 2 * (rP + 1)) =
              (p : ℝ) ^ ((p - 2) * rP) * (p : ℝ) ^ (2 * (rP + 1)) := pow_add _ _ _
          _ < (p : ℝ) ^ ((p - 2) * rP) * (((p : ℝ) - 1 / 4) ^ (rP + 1)) ^ (p - 2) :=
            mul_lt_mul_of_pos_left hp_lhs (by positivity)
          _ < ((p : ℝ) ^ (uP + 1)) ^ (p - 2) := hpow_p2
          _ = (p : ℝ) ^ ((p - 2) * (uP + 1)) := hp_rhs
      have hexp_lt : (p - 2) * rP + 2 * (rP + 1) < (p - 2) * (uP + 1) := by
        exact_mod_cast (pow_lt_pow_iff_right₀ (by linarith : (1 : ℝ) < (p : ℝ))).mp hev_p2
      have hmul_u : (p - 2) * uP ≤ rP + (p - 2) * rP := by
        calc (p - 2) * uP = (p - 2) * ((uP - rP) + rP) := by congr 1; omega
          _ = (p - 2) * (uP - rP) + (p - 2) * rP := mul_add _ _ _
          _ ≤ rP + (p - 2) * rP := Nat.add_le_add_right huP_ub _
      have hexp_rhs : (p - 2) * (uP + 1) ≤ rP + (p - 2) * rP + (p - 2) := by
        rw [mul_add, mul_one]; omega
      omega

/-- Unconditional irreducibility of `example1Poly p ℓ m k d ε` in `ℤ[X]` for all `ℓ ≥ 1` under
the parameter assumptions of Section 3, Example 1 (`arXiv:2309.08502v2`, lines 288–300): prime
`p ≥ 1 + d`, `m > ℓ`, `k ≥ m + ℓ`, `d ≥ 1`, `p.Coprime ℓ`, and `ε ∈ {1, -1}`. -/
theorem irreducible_example1Poly {p ℓ m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ1 : 1 ≤ ℓ) (hm : ℓ < m) (hk : m + ℓ ≤ k) (hd1 : 1 ≤ d) (hpd : 1 + d ≤ p)
    (hpℓ : p.Coprime ℓ) (hε : ε = 1 ∨ ε = -1) :
    Irreducible (example1Poly p ℓ m k d ε) := by
  by_cases hdvd_tri : ¬ p ∣ (ℓ * (ℓ + 1) / 2)
  · exact irreducible_example1Poly_of_not_dvd_tri hp hℓ1 hm hk hd1 hpd hpℓ hε hdvd_tri
  push Not at hdvd_tri
  have hℓ2 : 2 ≤ ℓ := by
    by_contra hlt2
    have hℓ_eq1 : ℓ = 1 := by omega
    subst hℓ_eq1; exact hp.ne_one (by simpa using hdvd_tri)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨not_isUnit_example1Poly hp hm hd1 hε, fun f₁ f₂ hmul ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hnu₁, hnu₂⟩ := hboth
  obtain ⟨r₁, r₂, v₁, v₂, δ₁, δ₂, u₁, u₂, δ₁', δ₂', h₁, h₂,
    hr₁_pos, hr₂_pos, hr_sum, hrv₁, hrv₂, hv_sum, hrv₁', hrv₂', hδ_mul, hδ₁, hδ₂,
    hv₁_eq, hv₂_eq, _, _, hu₁_eq, hu₂_eq, hu_sum, hδ'_mul, hδ₁', hδ₂',
    hv₁_u₁, hv₂_u₂, hp_lc₁, hp_lc₂, hf₁_deg, hf₂_deg, hr₁_lt, hr₂_lt,
    h₁_eq, h₂_eq, hH_eq, _, _, heval_p₁_nat, heval_p₂_nat⟩ :=
    example1Poly_factor_structure hp hℓ1 hm hk hd1 hpd hpℓ hε hnu₁ hnu₂ hmul
  have htri_pos : 0 < ℓ * (ℓ + 1) / 2 := Nat.div_pos (by nlinarith [hℓ2]) (by norm_num)
  set A := padicValNat p (ℓ + 1)
  set E := padicValNat p (ℓ * (ℓ + 1) / 2)
  have hE_eq_mult : E = multiplicity p (ℓ * (ℓ + 1) / 2) := Nat.padicValNat_def
  have hE_pos : 1 ≤ E := by
    rw [hE_eq_mult]
    exact (multiplicity_dvd_iff_le htri_pos.ne').mp (by simpa using hdvd_tri)
  have hAE : (p = 2 → A = E + 1) ∧ (p ≠ 2 → A = E) := by
    have heven : 2 ∣ ℓ * (ℓ + 1) := by
      rcases Nat.even_or_odd ℓ with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨q * (q + q + 1), by ring⟩
      · exact ⟨(2 * q + 1) * (q + 1), by ring⟩
    have hmul_eq : 2 * (ℓ * (ℓ + 1) / 2) = ℓ * (ℓ + 1) := Nat.mul_div_cancel' heven
    have hval_ℓ : padicValNat p ℓ = 0 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd fun h ↦
        hp.not_dvd_one (hpℓ ▸ Nat.dvd_gcd (dvd_refl p) h)
    have hval_mul : padicValNat p (ℓ * (ℓ + 1)) = A := by
      rw [Nat.padicValNat_def, Nat.multiplicity_mul (by omega) (by omega),
        ← Nat.padicValNat_def, ← Nat.padicValNat_def, hval_ℓ, zero_add]
    constructor
    · intro hp2; subst hp2
      have h2_mul : padicValNat 2 (2 * (ℓ * (ℓ + 1) / 2)) = E + 1 := by
        rw [Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) htri_pos.ne',
          Nat.multiplicity_self (by norm_num), ← Nat.padicValNat_def, add_comm]
      rw [hmul_eq, hval_mul] at h2_mul; exact h2_mul
    · intro hp_ne2
      have hndvd2 : ¬ p ∣ 2 := fun h ↦ hp_ne2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left
        hp.ne_one)
      have hp_mul : padicValNat p (2 * (ℓ * (ℓ + 1) / 2)) = E := by
        rw [Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) htri_pos.ne',
          multiplicity_eq_zero_of_not_dvd hndvd2, ← Nat.padicValNat_def, zero_add]
      rw [hmul_eq, hval_mul] at hp_mul; exact hp_mul
  have h2E_lt : 2 * E < k + m - ℓ := by
    have hpE : p ^ E ≤ ℓ * (ℓ + 1) / 2 :=
      Nat.le_of_dvd htri_pos (hE_eq_mult ▸ pow_multiplicity_dvd p (ℓ * (ℓ + 1) / 2))
    have hsq_lt : (ℓ * (ℓ + 1) / 2) ^ 2 < 2 ^ (2 * ℓ + 2) := by
      calc (ℓ * (ℓ + 1) / 2) ^ 2 < (2 ^ (ℓ + 1)) ^ 2 :=
            Nat.pow_lt_pow_left (tri_lt_two_pow ℓ hℓ1) (by norm_num)
        _ = 2 ^ (2 * ℓ + 2) := by rw [← pow_mul]; ring_nf
    have hpow_cmp : p ^ (2 * E) < p ^ (k + m - ℓ) := by
      calc p ^ (2 * E) = (p ^ E) ^ 2 := by rw [pow_mul']
        _ ≤ (ℓ * (ℓ + 1) / 2) ^ 2 := Nat.pow_le_pow_left hpE 2
        _ < 2 ^ (2 * ℓ + 2) := hsq_lt
        _ ≤ p ^ (2 * ℓ + 2) := Nat.pow_le_pow_left hp.two_le _
        _ ≤ p ^ (k + m - ℓ) := Nat.pow_le_pow_right hp.pos (by omega)
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpow_cmp
  have hA_le_km : A ≤ k + m - ℓ := by
    by_cases hp2 : p = 2
    · have := hAE.1 hp2; omega
    · have := hAE.2 hp2; omega
  set H : ℤ[X] := (∑ i ∈ Finset.range ℓ, X ^ i) - C (ℓ : ℤ) * X ^ ℓ +
    C (ε * (p : ℤ) ^ (k + m - ℓ) * (d : ℤ)) * X ^ m
  set G : ℤ[X] := H.comp (X + 1)
  have hG_coeff1 : G.coeff 1 =
      -((ℓ * (ℓ + 1) / 2 : ℕ) : ℤ) + ε * (p : ℤ) ^ (k + m - ℓ) * (d : ℤ) * (m : ℤ) := by
    have h1 : G.coeff 1 = H.derivative.eval 1 := by
      have hG_der : G.derivative.coeff 0 = G.coeff 1 := by rw [Polynomial.coeff_derivative]; simp
      rw [← hG_der, Polynomial.coeff_zero_eq_eval_zero]
      dsimp [G]
      rw [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp]
      simp
    rw [h1]; exact eval_one_derivative_H1 hℓ1 ε
  have hG_c1_val : padicValInt p (G.coeff 1) = E := by
    have hpE : (p : ℤ) ^ E ∣ G.coeff 1 := by
      rw [hG_coeff1]
      have h1 : (p : ℤ) ^ E ∣ ((ℓ * (ℓ + 1) / 2 : ℕ) : ℤ) := by
        exact_mod_cast (hE_eq_mult ▸ pow_multiplicity_dvd p (ℓ * (ℓ + 1) / 2) :
          p ^ E ∣ ℓ * (ℓ + 1) / 2)
      have h2 : (p : ℤ) ^ E ∣ ε * (p : ℤ) ^ (k + m - ℓ) * (d : ℤ) * (m : ℤ) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (pow_dvd_pow (p : ℤ) (by omega)) ε) _) _
      exact dvd_add (dvd_neg.mpr h1) h2
    have hpE1 : ¬ (p : ℤ) ^ (E + 1) ∣ G.coeff 1 := by
      intro hdvd; rw [hG_coeff1] at hdvd
      have h2 : (p : ℤ) ^ (E + 1) ∣ ε * (p : ℤ) ^ (k + m - ℓ) * (d : ℤ) * (m : ℤ) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (pow_dvd_pow (p : ℤ) (by omega)) ε) _) _
      have hnat : p ^ (E + 1) ∣ ℓ * (ℓ + 1) / 2 := by
        exact_mod_cast dvd_neg.mp ((dvd_add_left h2).mp hdvd)
      have hle := (multiplicity_dvd_iff_le htri_pos.ne').mp hnat
      rw [← hE_eq_mult] at hle
      omega
    have hne : G.coeff 1 ≠ 0 := fun h0 ↦ hpE1 (h0 ▸ dvd_zero _)
    have hle := ((padicValInt_dvd_iff E (G.coeff 1)).mp hpE).resolve_left hne
    have hlt : ¬ E + 1 ≤ padicValInt p (G.coeff 1) :=
      fun h ↦ hpE1 ((padicValInt_dvd_iff (E + 1) _).mpr (Or.inr h))
    omega
  have hG_c0_val : padicValInt p (G.coeff 0) = k + m - ℓ := by
    have hnot_pd' : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd1 (by omega)
    have hG0 : G.coeff 0 = ε * (p : ℤ) ^ (k + m - ℓ) * (d : ℤ) := by
      dsimp [G, H]
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, zero_add,
        one_pow, mul_one]
      have hsum1 : (∑ i ∈ Finset.range ℓ, (X : ℤ[X]) ^ i).eval 1 = (ℓ : ℤ) := by
        rw [← Polynomial.coe_evalRingHom, map_sum]; simp
      rw [hsum1, sub_self, zero_add]
    have hz : (G.coeff 0).natAbs = p ^ (k + m - ℓ) * d := by
      rw [hG0]; exact natAbs_eps_mul_pow_mul hε p (k + m - ℓ) d
    exact padicValInt_eq_of_natAbs_eq_pow_mul hp hnot_pd' hd1 hz
  have hG_coeff_ge1_dvd : ∀ t, 1 ≤ t → t ≤ ℓ →
      (p : ℤ) ^ (A - padicValNat p (t + 1)) ∣ G.coeff t := by
    intro t ht1 _
    dsimp [G, H]
    rw [Polynomial.add_comp, Polynomial.coeff_add, coeff_P_ell_comp_X_add_one ℓ t ht1]
    have hd1_term : (p : ℤ) ^ (A - padicValNat p (t + 1)) ∣
        -(t : ℤ) * (((ℓ + 1).choose (t + 1) : ℕ) : ℤ) := by
      refine dvd_mul_of_dvd_right ?_ _; exact_mod_cast pow_sub_dvd_choose_succ hp ℓ t
    have hd2_term : (p : ℤ) ^ (A - padicValNat p (t + 1)) ∣
        ((C (ε * (p : ℤ) ^ (k + m - ℓ) * (d : ℤ)) * X ^ m).comp (X + 1)).coeff t := by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, Polynomial.coeff_C_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow (p : ℤ) (by omega)) ε) _) _
    exact dvd_add hd1_term hd2_term
  have hG_coeff_gt_dvd : ∀ t, ℓ < t → (p : ℤ) ^ (k + m - ℓ) ∣ G.coeff t := by
    intro t htℓ
    dsimp [G, H]
    rw [Polynomial.add_comp, Polynomial.coeff_add]
    have hP0 : (((∑ i ∈ Finset.range ℓ, (X : ℤ[X]) ^ i) - C (ℓ : ℤ) * X ^ ℓ).comp
        (X + 1)).coeff t = 0 := by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hdeg_P : ((∑ i ∈ Finset.range ℓ, (X : ℤ[X]) ^ i) -
          C (ℓ : ℤ) * X ^ ℓ).natDegree ≤ ℓ := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by compute_degree!))
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [Polynomial.natDegree_X_pow]
        omega
      have hdeg_comp : (((∑ i ∈ Finset.range ℓ, (X : ℤ[X]) ^ i) -
          C (ℓ : ℤ) * X ^ ℓ).comp (X + 1)).natDegree ≤
          ((∑ i ∈ Finset.range ℓ, (X : ℤ[X]) ^ i) - C (ℓ : ℤ) * X ^ ℓ).natDegree *
            (X + 1 : ℤ[X]).natDegree := Polynomial.natDegree_comp_le
      have hdeg_x1 : (X + 1 : ℤ[X]).natDegree ≤ 1 := by compute_degree!
      calc (((∑ i ∈ Finset.range ℓ, (X : ℤ[X]) ^ i) -
            C (ℓ : ℤ) * X ^ ℓ).comp (X + 1)).natDegree ≤
          ((∑ i ∈ Finset.range ℓ, (X : ℤ[X]) ^ i) - C (ℓ : ℤ) * X ^ ℓ).natDegree *
            (X + 1 : ℤ[X]).natDegree := hdeg_comp
        _ ≤ ℓ * 1 := Nat.mul_le_mul hdeg_P hdeg_x1
        _ < t := by omega
    rw [hP0, zero_add, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
      Polynomial.coeff_C_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl ε) _) _
  have h_h_gt_dvd : ∀ {P h : ℤ[X]} {r : ℕ}, P.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ r) * h →
      ∀ i, r < i → (p : ℤ) ∣ h.coeff i := by
    intro P h r hPh i hi
    have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have hcj := congr_arg (fun Q : ℤ[X] ↦ Q.coeff i) hPh
    rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul] at hcj
    have hpow : (p : ℤ) ^ i = (p : ℤ) ^ r * (p : ℤ) ^ (i - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hi.le]
    rw [hpow, mul_comm (P.coeff i), mul_assoc] at hcj
    have hcoeff_gt : h.coeff i = (p : ℤ) ^ (i - r) * P.coeff i :=
      (mul_left_cancel₀ (pow_ne_zero r hp_ne) hcj).symm
    rw [hcoeff_gt]
    exact dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) _
  have hgt_h₁ := h_h_gt_dvd h₁_eq
  have hgt_h₂ := h_h_gt_dvd h₂_eq
  have hndvd_hr₁₂ : ¬ (p : ℤ) ∣ h₁.coeff r₁ ∧ ¬ (p : ℤ) ∣ h₂.coeff r₂ := by
    have hHℓ : H.coeff ℓ = -(ℓ : ℤ) := by
      simp only [H, coeff_add, coeff_sub, coeff_finset_sum_loc', coeff_C_mul, coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      have hs0 : (∑ x ∈ Finset.range ℓ, if ℓ = x then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_range] at hx; split_ifs <;> omega
      simp [hs0, hm.ne]
    have hHℓ_ndvd : ¬ (p : ℤ) ∣ H.coeff ℓ := by
      rw [hHℓ, dvd_neg, Int.natCast_dvd_natCast]
      exact fun h ↦ hp.not_dvd_one (hpℓ ▸ Nat.dvd_gcd (dvd_refl p) h)
    have hmul_c : H.coeff ℓ = h₁.coeff r₁ * h₂.coeff r₂ +
        ∑ ij ∈ (Finset.antidiagonal ℓ).erase (r₁, r₂), h₁.coeff ij.1 * h₂.coeff ij.2 := by
      rw [← hH_eq, Polynomial.coeff_mul]
      exact (Finset.add_sum_erase (Finset.antidiagonal ℓ)
        (fun ij : ℕ × ℕ ↦ h₁.coeff ij.1 * h₂.coeff ij.2) (a := (r₁, r₂))
        (Finset.mem_antidiagonal.mpr hr_sum)).symm
    have hrest : (p : ℤ) ∣ ∑ ij ∈ (Finset.antidiagonal ℓ).erase (r₁, r₂),
        h₁.coeff ij.1 * h₂.coeff ij.2 := by
      refine Finset.dvd_sum fun ij hij ↦ ?_
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hij
      have hsum := Finset.mem_antidiagonal.mp hmem
      rcases lt_or_gt_of_ne (fun h ↦ hne (Prod.ext h (by omega))) with hlt | hgt
      · exact dvd_mul_of_dvd_right (hgt_h₂ ij.2 (by omega)) _
      · exact dvd_mul_of_dvd_left (hgt_h₁ ij.1 hgt) _
    have hndvd_prod : ¬ (p : ℤ) ∣ h₁.coeff r₁ * h₂.coeff r₂ := fun hd ↦
      hHℓ_ndvd (hmul_c ▸ dvd_add hd hrest)
    exact ⟨fun hd ↦ hndvd_prod (dvd_mul_of_dvd_left hd _),
      fun hd ↦ hndvd_prod (dvd_mul_of_dvd_right hd _)⟩
  have hδ₁_d : δ₁ ∣ d := ⟨δ₂, hδ_mul.symm⟩
  have hδ₂_d : δ₂ ∣ d := ⟨δ₁, by rw [mul_comm, hδ_mul]⟩
  have hδ₁'_d : δ₁' ∣ d := ⟨δ₂', hδ'_mul.symm⟩
  have hδ₂'_d : δ₂' ∣ d := ⟨δ₁', by rw [mul_comm, hδ'_mul]⟩
  rcases lt_or_ge E (u₂ - r₂) with hE2 | hE2
  · exact example1Poly_contra_of_val_gt hp hℓ1 hm hk hd1 hpd hpℓ hε hdvd_tri hE_pos hAE h2E_lt
      hmul hf₁_deg hr₁_lt hr₁_pos hr₂_pos hr_sum hrv₁ hrv₁' hδ₁_d hδ₁'_d hδ₂'_d hv₁_u₁
      hv₁_eq hu₁_eq heval_p₁_nat hu₂_eq (by omega) rfl rfl hG_c1_val hG_c0_val
      hG_coeff_ge1_dvd hG_coeff_gt_dvd hH_eq hgt_h₁ hndvd_hr₁₂.1 h₁_eq h₂_eq hE2
  · have hE1 : E < u₁ - r₁ := by omega
    exact example1Poly_contra_of_val_gt hp hℓ1 hm hk hd1 hpd hpℓ hε hdvd_tri hE_pos hAE h2E_lt
      (mul_comm f₂ f₁ ▸ hmul) hf₂_deg hr₂_lt hr₂_pos hr₁_pos (add_comm r₂ r₁ ▸ hr_sum) hrv₂
      hrv₂' hδ₂_d hδ₂'_d hδ₁'_d hv₂_u₂ hv₂_eq hu₂_eq heval_p₂_nat hu₁_eq (by omega) rfl rfl
      hG_c1_val hG_c0_val hG_coeff_ge1_dvd hG_coeff_gt_dvd (mul_comm h₂ h₁ ▸ hH_eq)
      hgt_h₂ hndvd_hr₁₂.2 h₂_eq h₁_eq hE1

/-- Unconditional irreducibility of `example1Poly p ℓ m k d ε` in `ℤ[X]` for all `1 ≤ ℓ ≤ 5`
under the exact parameter assumptions of Section 3, Example 1 (`arXiv:2309.08502v2`, lines
288–300): prime `p ≥ 1 + d`, `m > ℓ`, `k ≥ m + ℓ`, `d ≥ 1`, `p.Coprime ℓ`, `k.Coprime ℓ`, and
`ε ∈ {1, -1}`. -/
theorem irreducible_example1Poly_of_ell_le_five {p ℓ m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ1 : 1 ≤ ℓ) (_hℓ5 : ℓ ≤ 5) (hm : ℓ < m) (hk : m + ℓ ≤ k) (hd1 : 1 ≤ d) (hpd : 1 + d ≤ p)
    (hpℓ : p.Coprime ℓ) (_hkℓ : k.Coprime ℓ) (hε : ε = 1 ∨ ε = -1) :
    Irreducible (example1Poly p ℓ m k d ε) :=
  irreducible_example1Poly hp hℓ1 hm hk hd1 hpd hpℓ hε

end Papers.arxiv_2309_08502
