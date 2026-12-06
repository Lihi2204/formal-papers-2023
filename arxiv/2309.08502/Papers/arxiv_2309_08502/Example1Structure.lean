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
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Papers.arxiv_2309_08502.Examples

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_08502.MainTheorems

/-!
# Structural Factorization and Valuation Helpers for Example 1 (`example1Poly`)

This internal support module provides the `p`-adic factor decomposition, shifted-polynomial
(`X + 1`) binomial valuation bounds, Archimedean root bounds, and Ostrowski-weight lemmas used by
`Papers.arxiv_2309_08502.Example1HigherOrder`.
-/

public section

open Polynomial

namespace Papers.arxiv_2309_08502

private lemma natDegree_pos_of_isPrimitive_of_not_isUnit {g : ℤ[X]} (hg : g.IsPrimitive)
    (hnu : ¬ IsUnit g) : 0 < g.natDegree := by
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | hpos
  · exfalso
    have hg_eq : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hu : IsUnit (g.coeff 0) := hg (g.coeff 0) ⟨1, by rw [mul_one, ← hg_eq]⟩
    exact hnu (hg_eq ▸ hu.map C)
  · exact hpos

lemma abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  · conv_lhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

lemma natAbs_eps_mul_pow_mul {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (p e d : ℕ) :
    (ε * (p : ℤ) ^ e * (d : ℤ)).natAbs = p ^ e * d := by
  rcases hε with rfl | rfl <;> simp [Int.natAbs_mul]

private lemma nat_lt_pow_self' {p : ℕ} (hp : 2 ≤ p) : ∀ n : ℕ, n < p ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := nat_lt_pow_self' hp n
    have hp1 : 1 ≤ p ^ n := Nat.one_le_pow n p (by omega)
    rw [pow_succ']
    calc
      n + 1 < p ^ n + p ^ n := by omega
      _ = 2 * p ^ n := (two_mul _).symm
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hp

private lemma norm_multiset_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma list_prod_gt_pow :
    ∀ {L : List ℝ} {c : ℝ}, 0 ≤ c → L ≠ [] → (∀ r ∈ L, c < r) → c ^ L.length < L.prod
  | [], _, _, hne, _ => absurd rfl hne
  | [r], c, _, _, hr => by simpa using hr r (by simp)
  | r :: s :: rest, c, hc, _, hr => by
    have hr0 : c < r := hr r (by simp)
    have htail : c ^ (s :: rest).length < (s :: rest).prod :=
      list_prod_gt_pow hc (List.cons_ne_nil s rest) fun x hx ↦ hr x (List.mem_cons_of_mem r hx)
    simpa [List.length_cons, List.prod_cons, pow_succ'] using
      mul_lt_mul'' hr0 htail hc (pow_nonneg hc _)

private lemma multiset_prod_gt_pow {M : Multiset ℝ} {c : ℝ} (hc : 0 ≤ c) (hne : M ≠ 0)
    (hgt : ∀ r ∈ M, c < r) : c ^ M.card < M.prod := by
  have hlen : M.toList.length = M.card := Multiset.length_toList M
  have hlne : M.toList ≠ [] := fun h ↦ hne (Multiset.card_eq_zero.mp (by rw [← hlen, h]; rfl))
  rw [← hlen, ← Multiset.prod_toList]
  exact list_prod_gt_pow hc hlne fun r hr ↦ hgt r (Multiset.mem_toList.mp hr)

private lemma list_prod_lt_pow :
    ∀ {L : List ℝ} {c : ℝ}, L ≠ [] → (∀ r ∈ L, 0 ≤ r ∧ r < c) → L.prod < c ^ L.length
  | [], _, hne, _ => absurd rfl hne
  | [r], _, _, hr => by simpa using (hr r (by simp)).2
  | r :: s :: rest, c, _, hr => by
    have hr0 := hr r (by simp)
    have htail : (s :: rest).prod < c ^ (s :: rest).length :=
      list_prod_lt_pow (List.cons_ne_nil s rest) fun x hx ↦ hr x (List.mem_cons_of_mem r hx)
    have htail_nn : 0 ≤ (s :: rest).prod :=
      List.prod_nonneg fun x hx ↦ (hr x (List.mem_cons_of_mem r hx)).1
    simpa [List.length_cons, List.prod_cons, pow_succ'] using
      mul_lt_mul'' hr0.2 htail hr0.1 htail_nn

private lemma abs_eval_eq_abs_leadingCoeff_mul_prod_roots (P : ℤ[X]) (x : ℤ) :
    |((P.eval x : ℤ) : ℝ)| =
      |((P.leadingCoeff : ℤ) : ℝ)| *
        ((P.map (algebraMap ℤ ℂ)).roots.map fun θ ↦ ‖(x : ℂ) - θ‖).prod := by
  let Q : ℂ[X] := P.map (algebraMap ℤ ℂ)
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hQ_lc : Q.leadingCoeff = (P.leadingCoeff : ℂ) := by
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, eq_intCast]
  have hQ_eval : Q.eval (x : ℂ) = ((P.eval x : ℤ) : ℂ) := by
    change (P.map (algebraMap ℤ ℂ)).eval (algebraMap ℤ ℂ x) = algebraMap ℤ ℂ (P.eval x)
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  have hnorm_lc : ‖Q.leadingCoeff‖ = |((P.leadingCoeff : ℤ) : ℝ)| := by
    rw [hQ_lc, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  calc
    |((P.eval x : ℤ) : ℝ)| = ‖((P.eval x : ℤ) : ℂ)‖ := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖Q.eval (x : ℂ)‖ := by rw [hQ_eval]
    _ = ‖Q.leadingCoeff * (Q.roots.map ((x : ℂ) - ·)).prod‖ := by
      rw [hQ_splits.eval_eq_prod_roots (x : ℂ)]
    _ = |((P.leadingCoeff : ℤ) : ℝ)| * (Q.roots.map fun θ ↦ ‖(x : ℂ) - θ‖).prod := by
      rw [norm_mul, norm_multiset_prod, Multiset.map_map, hnorm_lc]; rfl

private lemma abs_eval_zero_lt_abs_leadingCoeff_mul_pow {P : ℤ[X]} (hP : 0 < P.natDegree)
    {c : ℝ} (hsep : ∀ θ : ℂ, Polynomial.aeval θ P = 0 → ‖θ‖ < c) :
    |((P.eval 0 : ℤ) : ℝ)| < |((P.leadingCoeff : ℤ) : ℝ)| * c ^ P.natDegree := by
  let Q : ℂ[X] := P.map (algebraMap ℤ ℂ)
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hQ_deg : Q.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hP
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
  have hlc_pos : 0 < |((P.leadingCoeff : ℤ) : ℝ)| := by
    rw [abs_intCast_eq_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  let M : Multiset ℝ := Q.roots.map fun θ ↦ ‖((0 : ℤ) : ℂ) - θ‖
  have hM_len : M.toList.length = P.natDegree := by
    rw [Multiset.length_toList, Multiset.card_map, ← hQ_splits.natDegree_eq_card_roots, hQ_deg]
  have hM_ne : M.toList ≠ [] := fun h ↦ by
    have h0 : M.toList.length = 0 := by simp [h]
    omega
  have hM_lt : ∀ r ∈ M.toList, 0 ≤ r ∧ r < c := by
    intro r hr
    rcases Multiset.mem_map.mp (Multiset.mem_toList.mp hr) with ⟨θ, hθ_mem, rfl⟩
    have hroot : Q.IsRoot θ := (Polynomial.mem_roots hQ_ne).mp hθ_mem
    have haeval : Polynomial.aeval θ P = 0 := by rwa [← Polynomial.eval_map_algebraMap]
    simpa using hsep θ haeval
  have hprod_lt : M.prod < c ^ P.natDegree := by
    rw [← hM_len, ← Multiset.prod_toList]
    exact list_prod_lt_pow hM_ne hM_lt
  rw [abs_eval_eq_abs_leadingCoeff_mul_prod_roots P 0]
  exact mul_lt_mul_of_pos_left hprod_lt hlc_pos

lemma abs_leadingCoeff_mul_pow_lt_abs_eval {P : ℤ[X]} (hP : 0 < P.natDegree) {x : ℤ}
    {c : ℝ} (hc : 0 ≤ c) (hsep : ∀ θ : ℂ, Polynomial.aeval θ P = 0 → c < ‖(x : ℂ) - θ‖) :
    |((P.leadingCoeff : ℤ) : ℝ)| * c ^ P.natDegree < |((P.eval x : ℤ) : ℝ)| := by
  let Q : ℂ[X] := P.map (algebraMap ℤ ℂ)
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hQ_deg : Q.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hP
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
  have hlc_pos : 0 < |((P.leadingCoeff : ℤ) : ℝ)| := by
    rw [abs_intCast_eq_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  let M : Multiset ℝ := Q.roots.map fun θ ↦ ‖(x : ℂ) - θ‖
  have hM_card : M.card = P.natDegree := by
    rw [Multiset.card_map, ← hQ_splits.natDegree_eq_card_roots, hQ_deg]
  have hM_ne : M ≠ 0 := fun h ↦ by rw [h, Multiset.card_zero] at hM_card; omega
  have hM_gt : ∀ r ∈ M, c < r := by
    intro r hr
    rcases Multiset.mem_map.mp hr with ⟨θ, hθ_mem, rfl⟩
    have hroot : Q.IsRoot θ := (Polynomial.mem_roots hQ_ne).mp hθ_mem
    have haeval : Polynomial.aeval θ P = 0 := by rwa [← Polynomial.eval_map_algebraMap]
    exact hsep θ haeval
  rw [abs_eval_eq_abs_leadingCoeff_mul_prod_roots P x]
  exact mul_lt_mul_of_pos_left (hM_card ▸ multiset_prod_gt_pow hc hM_ne hM_gt) hlc_pos

private lemma coeff_finset_sum_loc {ι : Type*} (s : Finset ι) (g : ι → ℤ[X]) (i : ℕ) :
    (∑ x ∈ s, g x).coeff i = ∑ x ∈ s, (g x).coeff i :=
  map_sum (Polynomial.lcoeff ℤ i) g s

private lemma exists_eq_pow_mul_not_forall_dvd {p : ℕ} (hp : p.Prime) :
    ∀ {P : ℤ[X]}, P ≠ 0 →
      ∃ (a : ℕ) (Q : ℤ[X]), P = C ((p : ℤ) ^ a) * Q ∧ ¬ ∀ i, (p : ℤ) ∣ Q.coeff i := by
  intro P hP
  induction hn : P.leadingCoeff.natAbs using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    by_cases hall : ∀ i, (p : ℤ) ∣ P.coeff i
    · have hdvd_C : C (p : ℤ) ∣ P := by
        refine ⟨∑ i ∈ P.support, monomial i (P.coeff i / (p : ℤ)), ?_⟩
        ext i
        rw [Polynomial.coeff_C_mul, coeff_finset_sum_loc]
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
          Polynomial.mem_support_iff]
        split_ifs with hi
        · exact (Int.mul_ediv_cancel' (hall i)).symm
        · rw [not_not.mp hi, mul_zero]
      rcases hdvd_C with ⟨Q', hQ'⟩
      have hQ'_ne : Q' ≠ 0 := fun h0 ↦ hP (by simp [hQ', h0])
      have hlc_eq : P.leadingCoeff = (p : ℤ) * Q'.leadingCoeff := by
        rw [hQ', Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      have hQ'_lt : Q'.leadingCoeff.natAbs < m := by
        rw [← hn, hlc_eq, Int.natAbs_mul, Int.natAbs_natCast]
        exact lt_mul_of_one_lt_left
          (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ'_ne)) hp.one_lt
      obtain ⟨a, Q, hQ_eq, hQ_ndvd⟩ := ih Q'.leadingCoeff.natAbs hQ'_lt hQ'_ne rfl
      refine ⟨a + 1, Q, ?_, hQ_ndvd⟩
      rw [hQ', hQ_eq, ← mul_assoc, ← C_mul, ← pow_succ']
    · exact ⟨0, P, by simp, hall⟩

private lemma not_forall_dvd_coeff_mul {p : ℕ} (hp : p.Prime) {A B : ℤ[X]}
    (hA : ¬ ∀ i, (p : ℤ) ∣ A.coeff i) (hB : ¬ ∀ j, (p : ℤ) ∣ B.coeff j) :
    ¬ ∀ k, (p : ℤ) ∣ (A * B).coeff k := by
  classical
  have hA_ex : ∃ i, ¬ (p : ℤ) ∣ A.coeff i := by push Not at hA; exact hA
  have hB_ex : ∃ j, ¬ (p : ℤ) ∣ B.coeff j := by push Not at hB; exact hB
  let i₀ := Nat.find hA_ex
  let j₀ := Nat.find hB_ex
  have hi₀ : ¬ (p : ℤ) ∣ A.coeff i₀ := Nat.find_spec hA_ex
  have hj₀ : ¬ (p : ℤ) ∣ B.coeff j₀ := Nat.find_spec hB_ex
  intro hall
  have hcoeff := hall (i₀ + j₀)
  rw [Polynomial.coeff_mul] at hcoeff
  rw [← Finset.add_sum_erase (Finset.antidiagonal (i₀ + j₀))
    (fun x ↦ A.coeff x.1 * B.coeff x.2) (a := (i₀, j₀)) (Finset.mem_antidiagonal.mpr rfl)] at hcoeff
  have hrest : (p : ℤ) ∣
      ∑ ij ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀), A.coeff ij.1 * B.coeff ij.2 := by
    refine Finset.dvd_sum fun ij hij ↦ ?_
    obtain ⟨hne, hanti⟩ := Finset.mem_erase.mp hij
    have hsum : ij.1 + ij.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp hanti
    rcases lt_trichotomy ij.1 i₀ with hlt | heq | hgt
    · exact dvd_mul_of_dvd_left (by simpa using Nat.find_min hA_ex hlt) _
    · exfalso; exact hne (Prod.ext heq (by omega))
    · have hj_lt : ij.2 < j₀ := by omega
      exact dvd_mul_of_dvd_right (by simpa using Nat.find_min hB_ex hj_lt) _
  have hp_mul := (dvd_add_left hrest).mp hcoeff
  have hp_nat : p ∣ (A.coeff i₀ * B.coeff j₀).natAbs := Int.ofNat_dvd_left.mp hp_mul
  rw [Int.natAbs_mul] at hp_nat
  rcases hp.dvd_mul.mp hp_nat with h1 | h2
  · exact hi₀ (Int.ofNat_dvd_left.mpr h1)
  · exact hj₀ (Int.ofNat_dvd_left.mpr h2)

private lemma comp_C_mul_X_factor {p ℓ : ℕ} (hp : p.Prime) {F A B H : ℤ[X]}
    (hmul : F = A * B) (hA : A ≠ 0) (hB : B ≠ 0)
    (hcomp : F.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ ℓ) * H)
    (hH : ¬ ∀ i, (p : ℤ) ∣ H.coeff i) :
    ∃ (a₁ a₂ : ℕ) (h₁ h₂ : ℤ[X]),
      a₁ + a₂ = ℓ ∧
      A.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ a₁) * h₁ ∧
      B.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ a₂) * h₂ ∧
      h₁ * h₂ = H ∧
      (¬ ∀ i, (p : ℤ) ∣ h₁.coeff i) ∧
      (¬ ∀ i, (p : ℤ) ∣ h₂.coeff i) := by
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hinj_comp : ∀ {P : ℤ[X]}, P ≠ 0 → P.comp (C (p : ℤ) * X) ≠ 0 := by
    intro P hP h0
    have hext : ∀ i, P.coeff i = 0 := fun i ↦ by
      have hci := congr_arg (fun Q : ℤ[X] ↦ Q.coeff i) h0
      rw [Polynomial.coeff_zero] at hci
      have hcomp_i : (P.comp (C (p : ℤ) * X)).coeff i = (p : ℤ) ^ i * P.coeff i := by
        rw [Polynomial.comp_C_mul_X_coeff]; ring
      rw [hcomp_i] at hci
      exact (mul_eq_zero.mp hci).resolve_left (pow_ne_zero i hp_ne)
    exact hP (by ext i; simp [hext i])
  obtain ⟨a₁, h₁, h₁_eq, h₁_ndvd⟩ := exists_eq_pow_mul_not_forall_dvd hp (hinj_comp hA)
  obtain ⟨a₂, h₂, h₂_eq, h₂_ndvd⟩ := exists_eq_pow_mul_not_forall_dvd hp (hinj_comp hB)
  have hprod_eq : C ((p : ℤ) ^ ℓ) * H = C ((p : ℤ) ^ (a₁ + a₂)) * (h₁ * h₂) := by
    rw [← hcomp, hmul, Polynomial.mul_comp, h₁_eq, h₂_eq, pow_add, C_mul]; ring
  have hmul_ndvd : ¬ ∀ i, (p : ℤ) ∣ (h₁ * h₂).coeff i :=
    not_forall_dvd_coeff_mul hp h₁_ndvd h₂_ndvd
  have ha_eq : a₁ + a₂ = ℓ := by
    rcases lt_trichotomy (a₁ + a₂) ℓ with hlt | heq | hgt
    · exfalso
      have hpow_eq : (p : ℤ) ^ ℓ = (p : ℤ) ^ (a₁ + a₂) * (p : ℤ) ^ (ℓ - (a₁ + a₂)) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [hpow_eq, C_mul, mul_assoc] at hprod_eq
      have hcancel := mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero (a₁ + a₂) hp_ne)) hprod_eq
      apply hmul_ndvd
      intro i
      rw [← hcancel, Polynomial.coeff_C_mul]
      exact dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) _
    · exact heq
    · exfalso
      have hpow_eq : (p : ℤ) ^ (a₁ + a₂) = (p : ℤ) ^ ℓ * (p : ℤ) ^ (a₁ + a₂ - ℓ) := by
        rw [← pow_add, Nat.add_sub_cancel' hgt.le]
      rw [hpow_eq, C_mul, mul_assoc] at hprod_eq
      have hcancel := mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero ℓ hp_ne)) hprod_eq
      apply hH
      intro i
      rw [hcancel, Polynomial.coeff_C_mul]
      exact dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) _
  have hH_eq : h₁ * h₂ = H := by
    rw [ha_eq] at hprod_eq
    exact (mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero ℓ hp_ne)) hprod_eq).symm
  exact ⟨a₁, a₂, h₁, h₂, ha_eq, h₁_eq, h₂_eq, hH_eq, h₁_ndvd, h₂_ndvd⟩

private lemma prime_dvd_of_mul_eq_prime_pow_mul_of_lt {p k d : ℕ} (hp : p.Prime)
    (hpd : ¬ p ∣ d) {x y : ℤ} (hxy : x.natAbs * y.natAbs = p ^ k * d)
    (hx_gt : d < x.natAbs) : (p : ℤ) ∣ x := by
  by_contra hpx
  have hpx_nat : ¬ p ∣ x.natAbs := fun hd ↦ hpx (Int.ofNat_dvd_left.mpr hd)
  have hcop : x.natAbs.Coprime (p ^ k) :=
    (hp.coprime_iff_not_dvd.mpr hpx_nat).symm.pow_right k
  have hdvd : x.natAbs ∣ d := hcop.dvd_of_dvd_mul_left ⟨y.natAbs, hxy.symm⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hpd (h0 ▸ dvd_zero p)
  exact hx_gt.not_ge (Nat.le_of_dvd hd_pos hdvd)

private lemma pow_dvd_of_prime_pow_mul_eq {p : ℕ} (hp : p.Prime) {a b e d : ℕ}
    (hpd : ¬ p ∣ d) (hab : a * b = p ^ e * d) :
    ∃ r₁ r₂ δ₁ δ₂ : ℕ, r₁ + r₂ = e ∧ δ₁ * δ₂ = d ∧ a = p ^ r₁ * δ₁ ∧ b = p ^ r₂ * δ₂ ∧
      ¬ p ∣ δ₁ ∧ ¬ p ∣ δ₂ := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hpd (h0 ▸ dvd_zero p)
  have hmul_pos : 0 < p ^ e * d := mul_pos (pow_pos hp.pos e) hd_pos
  have ha_pos : 0 < a :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hab; exact hmul_pos.ne' hab.symm
  have hb_pos : 0 < b :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hab; exact hmul_pos.ne' hab.symm
  have hex : ∀ {x : ℕ}, 0 < x → ∃ r δ, x = p ^ r * δ ∧ ¬ p ∣ δ := by
    intro x hx
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases hpx : p ∣ x
      · rcases hpx with ⟨x', rfl⟩
        have hx' : 0 < x' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hx
        have hlt : x' < p * x' := lt_mul_of_one_lt_left hx' hp.one_lt
        obtain ⟨r, δ, rfl, hnd⟩ := ih x' hlt hx'
        exact ⟨r + 1, δ, by rw [pow_succ', mul_assoc], hnd⟩
      · exact ⟨0, x, by simp, hpx⟩
  obtain ⟨r₁, δ₁, ha_eq, hδ₁⟩ := hex ha_pos
  obtain ⟨r₂, δ₂, hb_eq, hδ₂⟩ := hex hb_pos
  have heq : p ^ (r₁ + r₂) * (δ₁ * δ₂) = p ^ e * d := by
    calc p ^ (r₁ + r₂) * (δ₁ * δ₂) = (p ^ r₁ * δ₁) * (p ^ r₂ * δ₂) := by rw [pow_add]; ring
      _ = a * b := by rw [← ha_eq, ← hb_eq]
      _ = p ^ e * d := hab
  have hcop₁ : (p ^ (r₁ + r₂)).Coprime d :=
    (hp.coprime_iff_not_dvd.mpr hpd).pow_left (r₁ + r₂)
  have hcop₂ : (p ^ e).Coprime (δ₁ * δ₂) :=
    (hp.coprime_iff_not_dvd.mpr (fun hd ↦ (hp.dvd_mul.mp hd).elim hδ₁ hδ₂)).pow_left e
  have hdvd₁ : p ^ (r₁ + r₂) ∣ p ^ e := hcop₁.dvd_of_dvd_mul_right ⟨δ₁ * δ₂, heq.symm⟩
  have hdvd₂ : p ^ e ∣ p ^ (r₁ + r₂) := hcop₂.dvd_of_dvd_mul_right ⟨d, heq⟩
  have hpow_eq : p ^ (r₁ + r₂) = p ^ e := Nat.dvd_antisymm hdvd₁ hdvd₂
  have hr_eq : r₁ + r₂ = e := Nat.pow_right_injective hp.two_le hpow_eq
  rw [hr_eq] at heq
  have hδ_eq : δ₁ * δ₂ = d := mul_left_cancel₀ (pow_ne_zero e hp.ne_zero) heq
  exact ⟨r₁, r₂, δ₁, δ₂, hr_eq, hδ_eq, ha_eq, hb_eq, hδ₁, hδ₂⟩

lemma coeff_example1Poly' {p ℓ m k d : ℕ} (hm : ℓ < m) (ε : ℤ) (i : ℕ) :
    (example1Poly p ℓ m k d ε).coeff i =
      if i < ℓ then (p : ℤ) ^ (ℓ - i)
      else if i = ℓ then -(ℓ : ℤ)
      else if i = m then ε * (p : ℤ) ^ k * (d : ℤ)
      else 0 := by
  rw [example1Poly_def, coeff_add, coeff_sub, coeff_finset_sum_loc]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hiℓ : i < ℓ
  · rw [Finset.sum_ite_eq _ _]
    simp only [Finset.mem_range, hiℓ, ↓reduceIte, show i ≠ ℓ by omega, show i ≠ m by omega]; ring
  · have hsum0 : (∑ x ∈ Finset.range ℓ, if i = x then (p : ℤ) ^ (ℓ - x) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_range] at hx; split_ifs <;> omega
    rw [hsum0, zero_sub]; simp only [hiℓ, ↓reduceIte]; split_ifs <;> omega

lemma natDegree_example1Poly {p ℓ m k d : ℕ} {ε : ℤ} (hp : p.Prime) (hm : ℓ < m)
    (hd1 : 1 ≤ d) (hε : ε = 1 ∨ ε = -1) :
    (example1Poly p ℓ m k d ε).natDegree = m := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_) ?_
  · simp [coeff_example1Poly' hm, show ¬ i < ℓ by omega, show i ≠ ℓ by omega, hi.ne']
  · rw [coeff_example1Poly' hm]
    simp only [show ¬ m < ℓ by omega, hm.ne', ↓reduceIte]
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
    exact mul_ne_zero (mul_ne_zero hε0 (pow_ne_zero k (by exact_mod_cast hp.ne_zero)))
      (by exact_mod_cast (by omega : d ≠ 0))

private lemma isPrimitive_example1Poly {p ℓ m k d : ℕ} {ε : ℤ} (hp : p.Prime) (hm : ℓ < m)
    (hpℓ : p.Coprime ℓ) : (example1Poly p ℓ m k d ε).IsPrimitive := by
  intro r hr
  have hc0 : r ∣ (p : ℤ) ^ ℓ := by
    rcases hr with ⟨q, hq⟩
    have := congr_arg (fun P : ℤ[X] ↦ P.coeff 0) hq
    rw [Polynomial.coeff_C_mul] at this
    have h0 : (example1Poly p ℓ m k d ε).coeff 0 = (p : ℤ) ^ ℓ := by
      rcases eq_or_ne ℓ 0 with rfl | hℓ0
      · exfalso; exact hp.ne_one (by simpa using hpℓ)
      · simp [coeff_example1Poly' hm, Nat.pos_of_ne_zero hℓ0]
    exact ⟨q.coeff 0, h0 ▸ this⟩
  have hcℓ : r ∣ -(ℓ : ℤ) := by
    rcases hr with ⟨q, hq⟩
    have := congr_arg (fun P : ℤ[X] ↦ P.coeff ℓ) hq
    rw [Polynomial.coeff_C_mul] at this
    have hℓc : (example1Poly p ℓ m k d ε).coeff ℓ = -(ℓ : ℤ) := by
      simp [coeff_example1Poly' hm]
    exact ⟨q.coeff ℓ, hℓc ▸ this⟩
  have h1 : r.natAbs ∣ p ^ ℓ := by simpa using Int.natAbs_dvd_natAbs.mpr hc0
  have h2 : r.natAbs ∣ ℓ := by simpa using Int.natAbs_dvd_natAbs.mpr hcℓ
  have hdvd1 : r.natAbs ∣ 1 := (hpℓ.pow_left ℓ) ▸ Nat.dvd_gcd h1 h2
  exact Int.isUnit_iff_natAbs_eq.mpr (Nat.eq_one_of_dvd_one hdvd1)

lemma not_isUnit_example1Poly {p ℓ m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hm : ℓ < m) (hd1 : 1 ≤ d) (hε : ε = 1 ∨ ε = -1) :
    ¬ IsUnit (example1Poly p ℓ m k d ε) := by
  intro hu
  have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  have hdeg := natDegree_example1Poly (ε := ε) (k := k) hp hm hd1 hε
  omega

/-- Structural `p`-adic and Archimedean decomposition of any non-trivial factorization
`example1Poly p ℓ m k d ε = f₁ * f₂`. -/
lemma example1Poly_factor_structure {p ℓ m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 1 ≤ ℓ) (hm : ℓ < m) (hk : m + ℓ ≤ k) (hd1 : 1 ≤ d) (hpd : 1 + d ≤ p)
    (hpℓ : p.Coprime ℓ) (hε : ε = 1 ∨ ε = -1)
    {f₁ f₂ : ℤ[X]} (hnu₁ : ¬ IsUnit f₁) (hnu₂ : ¬ IsUnit f₂)
    (hmul : example1Poly p ℓ m k d ε = f₁ * f₂) :
    ∃ r₁ r₂ v₁ v₂ δ₁ δ₂ u₁ u₂ δ₁' δ₂' : ℕ, ∃ h₁ h₂ : ℤ[X],
      1 ≤ r₁ ∧ 1 ≤ r₂ ∧ r₁ + r₂ = ℓ ∧
      r₁ ≤ v₁ ∧ r₂ ≤ v₂ ∧ v₁ + v₂ = k ∧
      (δ₁ = 1 → r₁ < v₁) ∧ (δ₂ = 1 → r₂ < v₂) ∧
      δ₁ * δ₂ = d ∧ ¬ p ∣ δ₁ ∧ ¬ p ∣ δ₂ ∧
      f₁.leadingCoeff.natAbs = p ^ v₁ * δ₁ ∧ f₂.leadingCoeff.natAbs = p ^ v₂ * δ₂ ∧
      (f₁.eval 0).natAbs = p ^ r₁ ∧ (f₂.eval 0).natAbs = p ^ r₂ ∧
      (f₁.eval (p : ℤ)).natAbs = p ^ u₁ * δ₁' ∧ (f₂.eval (p : ℤ)).natAbs = p ^ u₂ * δ₂' ∧
      u₁ + u₂ = k + m ∧ δ₁' * δ₂' = d ∧ ¬ p ∣ δ₁' ∧ ¬ p ∣ δ₂' ∧
      v₁ + 1 ≤ u₁ ∧ v₂ + 1 ≤ u₂ ∧
      (p : ℤ) ∣ f₁.leadingCoeff ∧ (p : ℤ) ∣ f₂.leadingCoeff ∧
      0 < f₁.natDegree ∧ 0 < f₂.natDegree ∧
      r₁ < f₁.natDegree ∧ r₂ < f₂.natDegree ∧
      f₁.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ r₁) * h₁ ∧
      f₂.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ r₂) * h₂ ∧
      h₁ * h₂ =
        (∑ i ∈ Finset.range ℓ, X ^ i) - C (ℓ : ℤ) * X ^ ℓ +
          C (ε * (p : ℤ) ^ (k + m - ℓ) * (d : ℤ)) * X ^ m ∧
      (p : ℤ) ^ (u₁ - r₁) ∣ h₁.eval 1 ∧ (p : ℤ) ^ (u₂ - r₂) ∣ h₂.eval 1 ∧
      f₁.leadingCoeff.natAbs * d ^ f₁.natDegree < (f₁.eval (p : ℤ)).natAbs ∧
      f₂.leadingCoeff.natAbs * d ^ f₂.natDegree < (f₂.eval (p : ℤ)).natAbs := by
  set f := example1Poly p ℓ m k d ε
  have hmul' : f = f₁ * f₂ := hmul
  have hf_prim := isPrimitive_example1Poly (ε := ε) (d := d) (k := k) hp hm hpℓ
  have hdeg_f := natDegree_example1Poly (ε := ε) (k := k) hp hm hd1 hε
  have hf₁_prim : f₁.IsPrimitive := isPrimitive_of_dvd hf_prim ⟨f₂, hmul⟩
  have hf₂_prim : f₂.IsPrimitive := isPrimitive_of_dvd hf_prim
    ⟨f₁, by dsimp [f] at hmul'; rw [hmul', mul_comm]⟩
  have hf₁_deg : 0 < f₁.natDegree := natDegree_pos_of_isPrimitive_of_not_isUnit hf₁_prim hnu₁
  have hf₂_deg : 0 < f₂.natDegree := natDegree_pos_of_isPrimitive_of_not_isUnit hf₂_prim hnu₂
  have hf₁_ne : f₁ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hf₁_deg
  have hf₂_ne : f₂ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hf₂_deg
  have hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * (1 : ℝ) ^ i <
      |(f.coeff f.natDegree : ℝ)| * (1 : ℝ) ^ f.natDegree := by
    rw [hdeg_f]; simpa using perron_dom_example1Poly hp hℓ hm hk hd1 hε
  have hroot_lt : ∀ {P : ℤ[X]}, P ∣ f → ∀ θ : ℂ, Polynomial.aeval θ P = 0 → ‖θ‖ < 1 := by
    intro P hPf θ hθP
    rcases hPf with ⟨Q, hQ⟩
    have hθf : Polynomial.aeval θ f = 0 := by rw [hQ, map_mul, hθP, zero_mul]
    exact norm_lt_of_perron_dom zero_lt_one hdom hθf
  have hdist_gt : ∀ {P : ℤ[X]}, P ∣ f → ∀ θ : ℂ, Polynomial.aeval θ P = 0 →
      (d : ℝ) < ‖((p : ℤ) : ℂ) - θ‖ := by
    intro P hPf θ hθP
    have hlt := hroot_lt hPf θ hθP
    have htri := norm_sub_norm_le ((p : ℤ) : ℂ) θ
    have hpn : ‖((p : ℤ) : ℂ)‖ = (p : ℝ) := Complex.norm_natCast p
    have hpd_r : (1 : ℝ) + (d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpd
    linarith
  have hzero_lt₁ := abs_eval_zero_lt_abs_leadingCoeff_mul_pow hf₁_deg (hroot_lt ⟨f₂, hmul'⟩)
  have hzero_lt₂ := abs_eval_zero_lt_abs_leadingCoeff_mul_pow hf₂_deg
    (hroot_lt ⟨f₁, by rw [hmul', mul_comm]⟩)
  simp only [one_pow, mul_one, abs_intCast_eq_natAbs] at hzero_lt₁ hzero_lt₂
  have h0_lt₁ : (f₁.eval 0).natAbs < f₁.leadingCoeff.natAbs := by exact_mod_cast hzero_lt₁
  have h0_lt₂ : (f₂.eval 0).natAbs < f₂.leadingCoeff.natAbs := by exact_mod_cast hzero_lt₂
  have heval_p₁ := abs_leadingCoeff_mul_pow_lt_abs_eval hf₁_deg (x := (p : ℤ)) (Nat.cast_nonneg d)
    (hdist_gt ⟨f₂, hmul'⟩)
  have heval_p₂ := abs_leadingCoeff_mul_pow_lt_abs_eval hf₂_deg (x := (p : ℤ)) (Nat.cast_nonneg d)
    (hdist_gt ⟨f₁, by rw [hmul', mul_comm]⟩)
  rw [abs_intCast_eq_natAbs, abs_intCast_eq_natAbs] at heval_p₁ heval_p₂
  have heval_p₁_nat : f₁.leadingCoeff.natAbs * d ^ f₁.natDegree < (f₁.eval (p : ℤ)).natAbs := by
    exact_mod_cast heval_p₁
  have heval_p₂_nat : f₂.leadingCoeff.natAbs * d ^ f₂.natDegree < (f₂.eval (p : ℤ)).natAbs := by
    exact_mod_cast heval_p₂
  have hnot_pd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd1 (by omega)
  have hp_eval_mul : (f₁.eval (p : ℤ)).natAbs * (f₂.eval (p : ℤ)).natAbs = p ^ (k + m) * d := by
    rw [← Int.natAbs_mul, ← Polynomial.eval_mul, ← hmul', eval_example1Poly_at_prime,
      natAbs_eps_mul_pow_mul hε]
  have hf_lc : f.leadingCoeff.natAbs = p ^ k * d := by
    rw [Polynomial.leadingCoeff, hdeg_f, coeff_example1Poly' hm]
    simp only [show ¬ m < ℓ by omega, hm.ne', ↓reduceIte]
    exact natAbs_eps_mul_pow_mul hε p k d
  have hlc_mul : f₁.leadingCoeff.natAbs * f₂.leadingCoeff.natAbs = p ^ k * d := by
    rw [← Int.natAbs_mul, ← Polynomial.leadingCoeff_mul, ← hmul', hf_lc]
  have hf0 : f.eval 0 = (p : ℤ) ^ ℓ := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_example1Poly' hm]
    simp [show 0 < ℓ by omega]
  have h0_mul : (f₁.eval 0).natAbs * (f₂.eval 0).natAbs = p ^ ℓ * 1 := by
    rw [← Int.natAbs_mul, ← Polynomial.eval_mul, ← hmul', hf0, mul_one]; simp
  obtain ⟨r₁, r₂, η₁, η₂, hr_sum, hη_mul, hr₁_eq, hr₂_eq, _, _⟩ :=
    pow_dvd_of_prime_pow_mul_eq hp (hp.not_dvd_one) h0_mul
  have hη₁ : η₁ = 1 := Nat.eq_one_of_dvd_one ⟨η₂, hη_mul.symm⟩
  have hη₂ : η₂ = 1 := Nat.eq_one_of_dvd_one ⟨η₁, by rw [mul_comm, hη_mul]⟩
  rw [hη₁, mul_one] at hr₁_eq; rw [hη₂, mul_one] at hr₂_eq
  obtain ⟨v₁, v₂, δ₁, δ₂, hv_sum, hδ_mul, hv₁_eq, hv₂_eq, hδ₁, hδ₂⟩ :=
    pow_dvd_of_prime_pow_mul_eq hp hnot_pd hlc_mul
  obtain ⟨u₁, u₂, δ₁', δ₂', hu_sum, hδ'_mul, hu₁_eq, hu₂_eq, hδ₁', hδ₂'⟩ :=
    pow_dvd_of_prime_pow_mul_eq hp hnot_pd hp_eval_mul
  have h1_le_d : ∀ {x : ℕ}, x ∣ d → 1 ≤ x ∧ x ≤ d := fun hx ↦
    ⟨Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hx; omega), Nat.le_of_dvd hd1 hx⟩
  have hdp₁ := h1_le_d (⟨δ₂, hδ_mul.symm⟩ : δ₁ ∣ d)
  have hdp₂ := h1_le_d (⟨δ₁, by rw [mul_comm, hδ_mul]⟩ : δ₂ ∣ d)
  have hdp₁' := h1_le_d (⟨δ₂', hδ'_mul.symm⟩ : δ₁' ∣ d)
  have hdp₂' := h1_le_d (⟨δ₁', by rw [mul_comm, hδ'_mul]⟩ : δ₂' ∣ d)
  have hpow_le_p_mul : ∀ {r v δ : ℕ}, p ^ r < p ^ v * δ → δ ≤ d → r ≤ v ∧ (δ = 1 → r < v) := by
    intro r v δ hlt hδd
    have hlt_succ : p ^ r < p ^ (v + 1) := by
      calc p ^ r < p ^ v * δ := hlt
        _ ≤ p ^ v * d := Nat.mul_le_mul_left _ hδd
        _ < p ^ v * p := Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hp.pos v)
        _ = p ^ (v + 1) := (pow_succ p v).symm
    have hr_le : r ≤ v := by
      have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt_succ; omega
    refine ⟨hr_le, fun h1 ↦ ?_⟩
    rw [h1, mul_one] at hlt
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  obtain ⟨hrv₁, hrv₁'⟩ := hpow_le_p_mul (hr₁_eq ▸ hv₁_eq ▸ h0_lt₁) hdp₁.2
  obtain ⟨hrv₂, hrv₂'⟩ := hpow_le_p_mul (hr₂_eq ▸ hv₂_eq ▸ h0_lt₂) hdp₂.2
  have hp_dvd_eval_p₁ : (p : ℤ) ∣ f₁.eval (p : ℤ) := by
    refine prime_dvd_of_mul_eq_prime_pow_mul_of_lt hp hnot_pd hp_eval_mul ?_
    have hlc_pos₁ : 1 ≤ f₁.leadingCoeff.natAbs := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_mul] at hlc_mul; exact (mul_pos (pow_pos hp.pos k) hd1).ne' hlc_mul.symm
    have hpow_d : 1 * d ≤ f₁.leadingCoeff.natAbs * d ^ f₁.natDegree :=
      Nat.mul_le_mul hlc_pos₁ (by simpa using Nat.pow_le_pow_right hd1 hf₁_deg)
    omega
  have hp_dvd_eval_p₂ : (p : ℤ) ∣ f₂.eval (p : ℤ) := by
    refine prime_dvd_of_mul_eq_prime_pow_mul_of_lt hp hnot_pd (by rw [mul_comm, hp_eval_mul]) ?_
    have hlc_pos₂ : 1 ≤ f₂.leadingCoeff.natAbs := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hlc_mul; exact (mul_pos (pow_pos hp.pos k) hd1).ne' hlc_mul.symm
    have hpow_d : 1 * d ≤ f₂.leadingCoeff.natAbs * d ^ f₂.natDegree :=
      Nat.mul_le_mul hlc_pos₂ (by simpa using Nat.pow_le_pow_right hd1 hf₂_deg)
    omega
  have hp_dvd_eval0 : ∀ {P : ℤ[X]}, (p : ℤ) ∣ P.eval (p : ℤ) → (p : ℤ) ∣ P.eval 0 := by
    intro P hPp
    have hcongr : (p : ℤ) ∣ P.eval (p : ℤ) - P.eval 0 := by
      simpa using P.sub_dvd_eval_sub (p : ℤ) 0
    exact (dvd_sub_right hPp).mp hcongr
  have hr₁_pos : 1 ≤ r₁ := by
    have hdvd0 : p ∣ (f₁.eval 0).natAbs := Int.ofNat_dvd_left.mp (hp_dvd_eval0 hp_dvd_eval_p₁)
    rw [hr₁_eq] at hdvd0
    by_contra h0; have hr10 : r₁ = 0 := by omega
    rw [hr10, pow_zero] at hdvd0; exact hp.not_dvd_one hdvd0
  have hr₂_pos : 1 ≤ r₂ := by
    have hdvd0 : p ∣ (f₂.eval 0).natAbs := Int.ofNat_dvd_left.mp (hp_dvd_eval0 hp_dvd_eval_p₂)
    rw [hr₂_eq] at hdvd0
    by_contra h0; have hr20 : r₂ = 0 := by omega
    rw [hr20, pow_zero] at hdvd0; exact hp.not_dvd_one hdvd0
  have hp_lc₁ : (p : ℤ) ∣ f₁.leadingCoeff := by
    rw [Int.ofNat_dvd_left, hv₁_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hp_lc₂ : (p : ℤ) ∣ f₂.leadingCoeff := by
    rw [Int.ofNat_dvd_left, hv₂_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  let H : ℤ[X] := (∑ i ∈ Finset.range ℓ, X ^ i) - C (ℓ : ℤ) * X ^ ℓ +
    C (ε * (p : ℤ) ^ (k + m - ℓ) * (d : ℤ)) * X ^ m
  have hf_comp : f.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ ℓ) * H := by
    ext i
    rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul]
    simp only [f, H, coeff_add, coeff_sub, coeff_finset_sum_loc, coeff_C_mul, coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hiℓ : i < ℓ
    · have hsum_i : (∑ x ∈ Finset.range ℓ, if i = x then (1 : ℤ) else 0) = 1 := by
        rw [Finset.sum_ite_eq]; simp [Finset.mem_range.mpr hiℓ]
      rw [coeff_example1Poly' hm, hsum_i]
      simp only [hiℓ, ↓reduceIte, show i ≠ ℓ by omega, show i ≠ m by omega, sub_zero, add_zero,
        mul_one]
      rw [mul_comm, ← pow_add, show i + (ℓ - i) = ℓ by omega]
    · have hsum0 : (∑ x ∈ Finset.range ℓ, if i = x then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_range] at hx; split_ifs <;> omega
      rw [hsum0, zero_sub]
      by_cases hi_eq : i = ℓ
      · rw [hi_eq]; simp [coeff_example1Poly' hm, show ℓ ≠ m by omega]; ring
      · by_cases him : i = m
        · rw [him]
          simp only [coeff_example1Poly' hm, show ¬ m < ℓ by omega, hm.ne', ↓reduceIte]
          have hpow : (p : ℤ) ^ ℓ * (ε * (p : ℤ) ^ (k + m - ℓ) * (d : ℤ)) =
              (p : ℤ) ^ m * (ε * (p : ℤ) ^ k * (d : ℤ)) := by
            have hadd : (p : ℤ) ^ ℓ * (p : ℤ) ^ (k + m - ℓ) = (p : ℤ) ^ m * (p : ℤ) ^ k := by
              rw [← pow_add, ← pow_add, show ℓ + (k + m - ℓ) = m + k by omega]
            linear_combination ε * (d : ℤ) * hadd
          rw [neg_zero, zero_add]; linear_combination -hpow
        · simp [coeff_example1Poly' hm, hiℓ, hi_eq, him]
  have hH_ndvd : ¬ ∀ i, (p : ℤ) ∣ H.coeff i := by
    intro hall
    have hcℓ := hall ℓ
    have hHℓ : H.coeff ℓ = -(ℓ : ℤ) := by
      simp only [H, coeff_add, coeff_sub, coeff_finset_sum_loc, coeff_C_mul, coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      have hsum0 : (∑ x ∈ Finset.range ℓ, if ℓ = x then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_range] at hx; split_ifs <;> omega
      simp [hsum0, hm.ne]
    rw [hHℓ, dvd_neg, Int.natCast_dvd_natCast] at hcℓ
    exact hp.not_dvd_one (hpℓ ▸ Nat.dvd_gcd (dvd_refl p) hcℓ)
  obtain ⟨a₁, a₂, h₁, h₂, ha_sum, h₁_eq, h₂_eq, hH_eq, h₁_ndvd, h₂_ndvd⟩ :=
    comp_C_mul_X_factor hp hmul' hf₁_ne hf₂_ne hf_comp hH_ndvd
  have ha₁_le : a₁ ≤ r₁ := by
    have hev0 := congr_arg (fun P : ℤ[X] ↦ P.eval 0) h₁_eq
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero] at hev0
    have hdvd_nat : p ^ a₁ ∣ p ^ r₁ := by
      rw [← hr₁_eq]
      exact ⟨(h₁.eval 0).natAbs,
        by have h := congr_arg Int.natAbs hev0; simpa [Int.natAbs_mul] using h⟩
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd_nat
  have ha₂_le : a₂ ≤ r₂ := by
    have hev0 := congr_arg (fun P : ℤ[X] ↦ P.eval 0) h₂_eq
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero] at hev0
    have hdvd_nat : p ^ a₂ ∣ p ^ r₂ := by
      rw [← hr₂_eq]
      exact ⟨(h₂.eval 0).natAbs,
        by have h := congr_arg Int.natAbs hev0; simpa [Int.natAbs_mul] using h⟩
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd_nat
  have ha₁_eq : a₁ = r₁ := by omega
  have ha₂_eq : a₂ = r₂ := by omega
  rw [ha₁_eq] at h₁_eq; rw [ha₂_eq] at h₂_eq
  have hr_deg_lt : ∀ {P h : ℤ[X]} {r : ℕ}, P.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ r) * h →
      (p : ℤ) ∣ P.leadingCoeff → ¬ (∀ i, (p : ℤ) ∣ h.coeff i) →
      (∀ i > r, (p : ℤ) ∣ h.coeff i) ∧ (P.natDegree ≤ r → ∀ i, i ≥ r → (p : ℤ) ∣ h.coeff i) := by
    intro P h r hPh hp_lc _
    have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have hcoeff_gt : ∀ i, r < i → h.coeff i = (p : ℤ) ^ (i - r) * P.coeff i := by
      intro i hi
      have hci := congr_arg (fun Q : ℤ[X] ↦ Q.coeff i) hPh
      rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul,
        show (p : ℤ) ^ i = (p : ℤ) ^ r * (p : ℤ) ^ (i - r) by
          rw [← pow_add, Nat.add_sub_cancel' hi.le]] at hci
      have hci' : (p : ℤ) ^ r * h.coeff i = (p : ℤ) ^ r * ((p : ℤ) ^ (i - r) * P.coeff i) := by
        linear_combination -hci
      exact mul_left_cancel₀ (pow_ne_zero r hp_ne) hci'
    refine ⟨fun i hi ↦ ?_, fun hle i hi ↦ ?_⟩
    · rw [hcoeff_gt i hi]; exact dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) _
    · rcases eq_or_lt_of_le hi with rfl | hgt
      · rcases eq_or_lt_of_le hle with h_eq | h_lt
        · have hci := congr_arg (fun Q : ℤ[X] ↦ Q.coeff r) hPh
          rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul, ← h_eq,
            ← Polynomial.leadingCoeff] at hci
          have hhc : h.coeff r = P.leadingCoeff := by
            have hci' : (p : ℤ) ^ r * h.coeff r = (p : ℤ) ^ r * P.leadingCoeff := by
              rw [h_eq] at hci; linear_combination -hci
            exact mul_left_cancel₀ (pow_ne_zero r hp_ne) hci'
          rw [hhc]; exact hp_lc
        · have hci := congr_arg (fun Q : ℤ[X] ↦ Q.coeff r) hPh
          rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt h_lt, zero_mul] at hci
          have h0 : h.coeff r = 0 :=
            (mul_eq_zero.mp hci.symm).resolve_left (pow_ne_zero r hp_ne)
          rw [h0]; exact dvd_zero _
      · rw [hcoeff_gt i hgt]; exact dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) _
  have hr₁_lt : r₁ < f₁.natDegree := by
    by_contra hle; push Not at hle
    have hgt₁ := (hr_deg_lt h₁_eq hp_lc₁ h₁_ndvd).2 hle
    have hgt₂ := (hr_deg_lt h₂_eq hp_lc₂ h₂_ndvd).1
    have hHℓ_dvd : (p : ℤ) ∣ H.coeff ℓ := by
      rw [← hH_eq, Polynomial.coeff_mul]
      refine Finset.dvd_sum fun ij hij ↦ ?_
      have hsum : ij.1 + ij.2 = ℓ := Finset.mem_antidiagonal.mp hij
      by_cases hij₁ : r₁ ≤ ij.1
      · exact dvd_mul_of_dvd_left (hgt₁ ij.1 hij₁) _
      · exact dvd_mul_of_dvd_right (hgt₂ ij.2 (by omega)) _
    have hHℓ : H.coeff ℓ = -(ℓ : ℤ) := by
      simp only [H, coeff_add, coeff_sub, coeff_finset_sum_loc, coeff_C_mul, coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      have hsum0 : (∑ x ∈ Finset.range ℓ, if ℓ = x then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_range] at hx; split_ifs <;> omega
      simp [hsum0, hm.ne]
    rw [hHℓ, dvd_neg, Int.natCast_dvd_natCast] at hHℓ_dvd
    exact hp.not_dvd_one (hpℓ ▸ Nat.dvd_gcd (dvd_refl p) hHℓ_dvd)
  have hr₂_lt : r₂ < f₂.natDegree := by
    by_contra hle; push Not at hle
    have hgt₁ := (hr_deg_lt h₁_eq hp_lc₁ h₁_ndvd).1
    have hgt₂ := (hr_deg_lt h₂_eq hp_lc₂ h₂_ndvd).2 hle
    have hHℓ_dvd : (p : ℤ) ∣ H.coeff ℓ := by
      rw [← hH_eq, Polynomial.coeff_mul]
      refine Finset.dvd_sum fun ij hij ↦ ?_
      have hsum : ij.1 + ij.2 = ℓ := Finset.mem_antidiagonal.mp hij
      by_cases hij₂ : r₂ ≤ ij.2
      · exact dvd_mul_of_dvd_right (hgt₂ ij.2 hij₂) _
      · exact dvd_mul_of_dvd_left (hgt₁ ij.1 (by omega)) _
    have hHℓ : H.coeff ℓ = -(ℓ : ℤ) := by
      simp only [H, coeff_add, coeff_sub, coeff_finset_sum_loc, coeff_C_mul, coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      have hsum0 : (∑ x ∈ Finset.range ℓ, if ℓ = x then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_range] at hx; split_ifs <;> omega
      simp [hsum0, hm.ne]
    rw [hHℓ, dvd_neg, Int.natCast_dvd_natCast] at hHℓ_dvd
    exact hp.not_dvd_one (hpℓ ▸ Nat.dvd_gcd (dvd_refl p) hHℓ_dvd)
  have hdeg_f₁_ge2 : 2 ≤ f₁.natDegree := by omega
  have hdeg_f₂_ge2 : 2 ≤ f₂.natDegree := by omega
  have hu_ge_v : ∀ {u v δ δ' fdeg : ℕ}, 2 ≤ d → 2 ≤ fdeg → 1 ≤ δ → 1 ≤ δ' → δ' ≤ d →
      p ^ v * δ * d ^ fdeg < p ^ u * δ' → v + 1 ≤ u := by
    intro u v δ δ' fdeg hd2 hfdeg hδ_pos _ hδ'd hlt
    have hsq : d < d ^ fdeg := by
      calc d = d ^ 1 := (pow_one d).symm
        _ < d ^ fdeg := Nat.pow_lt_pow_right hd2 (by omega)
    have hle_rhs : p ^ v * δ' < p ^ v * δ * d ^ fdeg := by
      calc p ^ v * δ' ≤ p ^ v * d := Nat.mul_le_mul_left _ hδ'd
        _ < p ^ v * d ^ fdeg := Nat.mul_lt_mul_of_pos_left hsq (pow_pos hp.pos v)
        _ ≤ p ^ v * δ * d ^ fdeg := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hδ_pos)
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (Nat.lt_of_mul_lt_mul_right (hle_rhs.trans hlt))
  have hv₁_lt_u₁ : v₁ + 1 ≤ u₁ := by
    by_cases hd_eq1 : d = 1
    · have hδ₁_1 : δ₁ = 1 := by omega
      have hδ₁'_1 : δ₁' = 1 := by omega
      rw [hv₁_eq, hu₁_eq, hδ₁_1, hδ₁'_1, hd_eq1, one_pow, mul_one, mul_one, mul_one] at heval_p₁_nat
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp heval_p₁_nat
    · exact hu_ge_v (by omega) hdeg_f₁_ge2 hdp₁.1 hdp₁'.1 hdp₁'.2 (hv₁_eq ▸ hu₁_eq ▸ heval_p₁_nat)
  have hv₂_lt_u₂ : v₂ + 1 ≤ u₂ := by
    by_cases hd_eq1 : d = 1
    · have hδ₂_1 : δ₂ = 1 := by omega
      have hδ₂'_1 : δ₂' = 1 := by omega
      rw [hv₂_eq, hu₂_eq, hδ₂_1, hδ₂'_1, hd_eq1, one_pow, mul_one, mul_one, mul_one] at heval_p₂_nat
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp heval_p₂_nat
    · exact hu_ge_v (by omega) hdeg_f₂_ge2 hdp₂.1 hdp₂'.1 hdp₂'.2 (hv₂_eq ▸ hu₂_eq ▸ heval_p₂_nat)
  have hp_eval_h₁ : (p : ℤ) ^ (u₁ - r₁) ∣ h₁.eval 1 := by
    have hev := congr_arg (fun P : ℤ[X] ↦ P.eval 1) h₁_eq
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_one] at hev
    have hdvd_nat : p ^ u₁ ∣ (f₁.eval (p : ℤ)).natAbs := by
      rw [hu₁_eq]; exact dvd_mul_right _ _
    have hdvd_int : (p : ℤ) ^ u₁ ∣ (p : ℤ) ^ r₁ * h₁.eval 1 := by
      rw [← hev]; exact Int.ofNat_dvd_left.mpr hdvd_nat
    have hpow_u : (p : ℤ) ^ u₁ = (p : ℤ) ^ r₁ * (p : ℤ) ^ (u₁ - r₁) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow_u] at hdvd_int
    exact (mul_dvd_mul_iff_left (pow_ne_zero r₁ (Int.natCast_ne_zero.mpr hp.ne_zero))).mp hdvd_int
  have hp_eval_h₂ : (p : ℤ) ^ (u₂ - r₂) ∣ h₂.eval 1 := by
    have hev := congr_arg (fun P : ℤ[X] ↦ P.eval 1) h₂_eq
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_one] at hev
    have hdvd_nat : p ^ u₂ ∣ (f₂.eval (p : ℤ)).natAbs := by
      rw [hu₂_eq]; exact dvd_mul_right _ _
    have hdvd_int : (p : ℤ) ^ u₂ ∣ (p : ℤ) ^ r₂ * h₂.eval 1 := by
      rw [← hev]; exact Int.ofNat_dvd_left.mpr hdvd_nat
    have hpow_u : (p : ℤ) ^ u₂ = (p : ℤ) ^ r₂ * (p : ℤ) ^ (u₂ - r₂) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow_u] at hdvd_int
    exact (mul_dvd_mul_iff_left (pow_ne_zero r₂ (Int.natCast_ne_zero.mpr hp.ne_zero))).mp hdvd_int
  exact ⟨r₁, r₂, v₁, v₂, δ₁, δ₂, u₁, u₂, δ₁', δ₂', h₁, h₂,
    hr₁_pos, hr₂_pos, hr_sum, hrv₁, hrv₂, hv_sum, hrv₁', hrv₂', hδ_mul, hδ₁, hδ₂,
    hv₁_eq, hv₂_eq, hr₁_eq, hr₂_eq, hu₁_eq, hu₂_eq, hu_sum, hδ'_mul, hδ₁', hδ₂',
    hv₁_lt_u₁, hv₂_lt_u₂, hp_lc₁, hp_lc₂, hf₁_deg, hf₂_deg, hr₁_lt, hr₂_lt,
    h₁_eq, h₂_eq, hH_eq, hp_eval_h₁, hp_eval_h₂, heval_p₁_nat, heval_p₂_nat⟩

private lemma sum_range_sub_sq_eq_neg_tri {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∑ i ∈ Finset.range ℓ, (i : ℤ)) - (ℓ : ℤ) * (ℓ : ℤ) =
      -((ℓ * (ℓ + 1) / 2 : ℕ) : ℤ) := by
  have h1 : ∑ i ∈ Finset.range ℓ, i = ℓ * (ℓ - 1) / 2 := Finset.sum_range_id ℓ
  have heven₁ : 2 ∣ ℓ * (ℓ - 1) := by
    rcases Nat.even_or_odd ℓ with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨q * (q + q - 1), by ring⟩
    · exact ⟨(2 * q + 1) * q, by rw [show 2 * q + 1 - 1 = 2 * q by omega]; ring⟩
  have heven₂ : 2 ∣ ℓ * (ℓ + 1) := by
    rcases Nat.even_or_odd ℓ with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨q * (q + q + 1), by ring⟩
    · exact ⟨(2 * q + 1) * (q + 1), by ring⟩
  have hm₁ : 2 * (ℓ * (ℓ - 1) / 2) = ℓ * (ℓ - 1) := Nat.mul_div_cancel' heven₁
  have hm₂ : 2 * (ℓ * (ℓ + 1) / 2) = ℓ * (ℓ + 1) := Nat.mul_div_cancel' heven₂
  have hsum_nat : ℓ * (ℓ + 1) / 2 + ∑ i ∈ Finset.range ℓ, i = ℓ * ℓ := by
    rw [h1]
    have h2 : 2 * (ℓ * (ℓ + 1) / 2 + ℓ * (ℓ - 1) / 2) = 2 * (ℓ * ℓ) := by
      rw [mul_add, hm₂, hm₁]; zify [hℓ]; ring
    omega
  have hcast : ((ℓ * (ℓ + 1) / 2 : ℕ) : ℤ) + ∑ i ∈ Finset.range ℓ, (i : ℤ) =
      (ℓ : ℤ) * (ℓ : ℤ) := by
    have hc := congr_arg ((↑) : ℕ → ℤ) hsum_nat
    simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] using hc
  omega

lemma eval_one_derivative_H1 {p ℓ m k d : ℕ} (hℓ : 1 ≤ ℓ) (ε : ℤ) :
    ((∑ i ∈ Finset.range ℓ, (X : ℤ[X]) ^ i) - C (ℓ : ℤ) * X ^ ℓ +
        C (ε * (p : ℤ) ^ (k + m - ℓ) * (d : ℤ)) * X ^ m).derivative.eval 1 =
      -((ℓ * (ℓ + 1) / 2 : ℕ) : ℤ) +
        ε * (p : ℤ) ^ (k + m - ℓ) * (d : ℤ) * (m : ℤ) := by
  have hsum_der : (∑ i ∈ Finset.range ℓ, ((X : ℤ[X]) ^ i).derivative).eval 1 =
      ∑ i ∈ Finset.range ℓ, (i : ℤ) := by
    change (Polynomial.evalRingHom (1 : ℤ))
        (∑ i ∈ Finset.range ℓ, ((X : ℤ[X]) ^ i).derivative) =
      ∑ i ∈ Finset.range ℓ, (i : ℤ)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.derivative_X_pow]
  rw [derivative_add, derivative_sub, derivative_sum, eval_add, eval_sub, hsum_der]
  simp only [derivative_C_mul, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X,
    one_pow, mul_one]
  rw [sum_range_sub_sq_eq_neg_tri hℓ]

private noncomputable def ostrowskiWt (p a k : ℕ) (g : ℤ[X]) (i : ℕ) : ℕ :=
  a * padicValInt p (g.coeff i) + k * i

private lemma exists_max_min_ostrowskiWt (p a k : ℕ) {g : ℤ[X]} (hg : g ≠ 0) :
    ∃ M i₀, g.coeff i₀ ≠ 0 ∧ ostrowskiWt p a k g i₀ = M ∧
      (∀ x, g.coeff x ≠ 0 → M ≤ ostrowskiWt p a k g x) ∧
      (∀ x, g.coeff x ≠ 0 → i₀ < x → M < ostrowskiWt p a k g x) := by
  classical
  have hsupp : g.support.Nonempty := Polynomial.support_nonempty.mpr hg
  let M := (g.support.image (ostrowskiWt p a k g)).min' (hsupp.image _)
  have hM_mem : M ∈ g.support.image (ostrowskiWt p a k g) := Finset.min'_mem _ _
  let S := {i ∈ g.support | ostrowskiWt p a k g i = M}
  have hS : S.Nonempty := by
    rcases Finset.mem_image.mp hM_mem with ⟨i, hi, hiM⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hiM⟩⟩
  let i₀ := S.max' hS
  obtain ⟨hi₀_supp, hi₀_eq⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
  refine ⟨M, i₀, Polynomial.mem_support_iff.mp hi₀_supp, hi₀_eq, fun x hx ↦ ?_, fun x hx hlt ↦ ?_⟩
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hx))
  · have hle : M ≤ ostrowskiWt p a k g x :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hx))
    refine lt_of_le_of_ne hle fun heq ↦ not_le.mpr hlt (Finset.le_max' S x ?_)
    exact Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hx, heq.symm⟩

private lemma coeff_mul_ostrowskiWt_eq_add {p a k : ℕ} [Fact p.Prime] (_ha : 1 ≤ a)
    {g₁ g₂ : ℤ[X]} {M₁ i₁ M₂ i₂ : ℕ}
    (hi₁_ne : g₁.coeff i₁ ≠ 0) (hi₁_eq : ostrowskiWt p a k g₁ i₁ = M₁)
    (hM₁_le : ∀ x, g₁.coeff x ≠ 0 → M₁ ≤ ostrowskiWt p a k g₁ x)
    (hM₁_lt : ∀ x, g₁.coeff x ≠ 0 → i₁ < x → M₁ < ostrowskiWt p a k g₁ x)
    (hi₂_ne : g₂.coeff i₂ ≠ 0) (hi₂_eq : ostrowskiWt p a k g₂ i₂ = M₂)
    (hM₂_le : ∀ x, g₂.coeff x ≠ 0 → M₂ ≤ ostrowskiWt p a k g₂ x)
    (hM₂_lt : ∀ x, g₂.coeff x ≠ 0 → i₂ < x → M₂ < ostrowskiWt p a k g₂ x) :
    (g₁ * g₂).coeff (i₁ + i₂) ≠ 0 ∧ ostrowskiWt p a k (g₁ * g₂) (i₁ + i₂) = M₁ + M₂ := by
  let v := padicValInt p (g₁.coeff i₁) + padicValInt p (g₂.coeff i₂)
  have ht₀_val : padicValInt p (g₁.coeff i₁ * g₂.coeff i₂) = v := padicValInt.mul hi₁_ne hi₂_ne
  have ht₀_dvd : ((p : ℤ) ^ v) ∣ g₁.coeff i₁ * g₂.coeff i₂ :=
    ht₀_val ▸ padicValInt_dvd (g₁.coeff i₁ * g₂.coeff i₂)
  have ht₀_ndvd : ¬ ((p : ℤ) ^ (v + 1)) ∣ g₁.coeff i₁ * g₂.coeff i₂ := by
    rw [padicValInt_dvd_iff, ht₀_val]; push Not
    exact ⟨mul_ne_zero hi₁_ne hi₂_ne, by omega⟩
  have hrest_dvd :
      ((p : ℤ) ^ (v + 1)) ∣
        ∑ ij ∈ (Finset.antidiagonal (i₁ + i₂)).erase (i₁, i₂),
          g₁.coeff ij.1 * g₂.coeff ij.2 := by
    refine Finset.dvd_sum fun ij hij ↦ ?_
    obtain ⟨hij_ne, hij_anti⟩ := Finset.mem_erase.mp hij
    have hij_sum : ij.1 + ij.2 = i₁ + i₂ := Finset.mem_antidiagonal.mp hij_anti
    by_cases ha0 : g₁.coeff ij.1 = 0
    · simp [ha0]
    by_cases hb0 : g₂.coeff ij.2 = 0
    · simp [hb0]
    have hab_strict :
        M₁ + M₂ < ostrowskiWt p a k g₁ ij.1 + ostrowskiWt p a k g₂ ij.2 := by
      rcases lt_or_gt_of_ne (fun h1 : ij.1 = i₁ ↦ hij_ne (Prod.ext h1 (by omega))) with h1 | h1
      · have := hM₁_le ij.1 ha0; have := hM₂_lt ij.2 hb0 (by omega); omega
      · have := hM₁_lt ij.1 ha0 h1; have := hM₂_le ij.2 hb0; omega
    have hv_lt : v + 1 ≤ padicValInt p (g₁.coeff ij.1 * g₂.coeff ij.2) := by
      rw [padicValInt.mul ha0 hb0]
      dsimp [ostrowskiWt, v] at hi₁_eq hi₂_eq hab_strict ⊢
      have hk_eq : k * ij.1 + k * ij.2 = k * i₁ + k * i₂ := by
        rw [← mul_add, ← mul_add, hij_sum]
      have hmul_lt :
          a * (padicValInt p (g₁.coeff i₁) + padicValInt p (g₂.coeff i₂)) <
            a * (padicValInt p (g₁.coeff ij.1) + padicValInt p (g₂.coeff ij.2)) := by
        rw [mul_add, mul_add]; omega
      exact Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_lt)
    exact (padicValInt_dvd_iff (v + 1) _).mpr (Or.inr hv_lt)
  have hsum_eq :
      (g₁ * g₂).coeff (i₁ + i₂) =
        g₁.coeff i₁ * g₂.coeff i₂ +
          ∑ ij ∈ (Finset.antidiagonal (i₁ + i₂)).erase (i₁, i₂),
            g₁.coeff ij.1 * g₂.coeff ij.2 := by
    rw [Polynomial.coeff_mul]
    exact (Finset.add_sum_erase (Finset.antidiagonal (i₁ + i₂))
      (fun ij : ℕ × ℕ ↦ g₁.coeff ij.1 * g₂.coeff ij.2)
      (a := (i₁, i₂)) (Finset.mem_antidiagonal.mpr rfl)).symm
  have hfi₁₂_dvd : ((p : ℤ) ^ v) ∣ (g₁ * g₂).coeff (i₁ + i₂) :=
    hsum_eq ▸ dvd_add ht₀_dvd ((pow_dvd_pow (p : ℤ) (Nat.le_succ v)).trans hrest_dvd)
  have hfi₁₂_ndvd : ¬ ((p : ℤ) ^ (v + 1)) ∣ (g₁ * g₂).coeff (i₁ + i₂) :=
    fun hd ↦ ht₀_ndvd ((dvd_add_left hrest_dvd).mp (hsum_eq ▸ hd))
  have hfi₁₂_ne : (g₁ * g₂).coeff (i₁ + i₂) ≠ 0 := fun h0 ↦ hfi₁₂_ndvd (h0 ▸ dvd_zero _)
  have hfi₁₂_val : padicValInt p ((g₁ * g₂).coeff (i₁ + i₂)) = v := by
    have hle := ((padicValInt_dvd_iff v _).mp hfi₁₂_dvd).resolve_left hfi₁₂_ne
    have hlt : ¬ v + 1 ≤ padicValInt p ((g₁ * g₂).coeff (i₁ + i₂)) :=
      fun h ↦ hfi₁₂_ndvd ((padicValInt_dvd_iff (v + 1) _).mpr (Or.inr h))
    omega
  refine ⟨hfi₁₂_ne, ?_⟩
  dsimp [ostrowskiWt, v] at hi₁_eq hi₂_eq hfi₁₂_val ⊢
  rw [hfi₁₂_val, mul_add, mul_add]; omega

lemma padicValInt_eq_of_natAbs_eq_pow_mul {p v δ : ℕ} (hp : p.Prime)
    {z : ℤ} (hnd : ¬ p ∣ δ) (hδ1 : 1 ≤ δ) (hz : z.natAbs = p ^ v * δ) :
    padicValInt p z = v := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < p ^ v * δ := mul_pos (pow_pos hp.pos v) hδ1
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Int.natAbs_zero] at hz; exact hpos.ne' hz.symm
  have hdvd : (p : ℤ) ^ v ∣ z := by
    rw [← Nat.cast_pow, Int.ofNat_dvd_left, hz]; exact dvd_mul_right _ _
  have hndvd : ¬ (p : ℤ) ^ (v + 1) ∣ z := by
    intro h
    rw [← Nat.cast_pow, Int.ofNat_dvd_left, hz, pow_succ] at h
    exact hnd ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos v)).mp h)
  have hle := ((padicValInt_dvd_iff v z).mp hdvd).resolve_left hz_ne
  have hlt : ¬ v + 1 ≤ padicValInt p z :=
    fun h ↦ hndvd ((padicValInt_dvd_iff (v + 1) z).mpr (Or.inr h))
  omega

private lemma sum_pow_sub_lt_two_mul_pow {p : ℕ} (hp : 2 ≤ p) :
    ∀ ℓ : ℕ, ∑ i ∈ Finset.range ℓ, p ^ (ℓ - i) < 2 * p ^ ℓ
  | 0 => by simp
  | ℓ + 1 => by
      have ih := sum_pow_sub_lt_two_mul_pow hp ℓ
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      have hmul : (2 + p) * p ^ ℓ ≤ 2 * p * p ^ ℓ := Nat.mul_le_mul_right _ (by omega)
      calc
        (∑ x ∈ Finset.range ℓ, p ^ (ℓ - x)) + p ^ (ℓ + 1) <
            2 * p ^ ℓ + p ^ (ℓ + 1) := Nat.add_lt_add_right ih _
        _ = (2 + p) * p ^ ℓ := by rw [pow_succ']; ring
        _ ≤ 2 * p * p ^ ℓ := hmul
        _ = 2 * p ^ (ℓ + 1) := by rw [pow_succ']; ring

lemma norm_mul_prime_pow_lt_three {p ℓ m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 1 ≤ ℓ) (hm : ℓ < m) (hk : m + ℓ ≤ k) (hd1 : 1 ≤ d) (hε : ε = 1 ∨ ε = -1)
    {θ : ℂ} (hθ : Polynomial.aeval θ (example1Poly p ℓ m k d ε) = 0) :
    ((p : ℝ) * ‖θ‖) ^ m < 3 := by
  set f := example1Poly p ℓ m k d ε
  have hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * (1 : ℝ) ^ i <
      |(f.coeff f.natDegree : ℝ)| * (1 : ℝ) ^ f.natDegree := by
    rw [natDegree_example1Poly hp hm hd1 hε]
    simpa using perron_dom_example1Poly hp hℓ hm hk hd1 hε
  have hθ_lt1 : ‖θ‖ < 1 := norm_lt_of_perron_dom zero_lt_one hdom hθ
  have hθ_le1 : ‖θ‖ ≤ 1 := hθ_lt1.le
  have h_eq : (ε : ℂ) * (p : ℂ) ^ k * (d : ℂ) * θ ^ m =
      (ℓ : ℂ) * θ ^ ℓ - ∑ i ∈ Finset.range ℓ, (p : ℂ) ^ (ℓ - i) * θ ^ i := by
    have ha := hθ
    dsimp [f] at ha
    rw [example1Poly_def, map_add, map_sub, map_sum] at ha
    simp only [map_mul, map_pow, map_natCast, map_intCast, aeval_X, eq_intCast] at ha
    linear_combination ha
  have hnorm_eq : (p : ℝ) ^ k * (d : ℝ) * ‖θ‖ ^ m =
      ‖(ℓ : ℂ) * θ ^ ℓ - ∑ i ∈ Finset.range ℓ, (p : ℂ) ^ (ℓ - i) * θ ^ i‖ := by
    have h1 := congr_arg norm h_eq
    simp only [norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_natCast] at h1
    have heps : |(ε : ℝ)| = 1 := by rcases hε with rfl | rfl <;> norm_num
    simpa [heps, Real.norm_eq_abs] using h1
  have hsum_le :
      ‖(ℓ : ℂ) * θ ^ ℓ - ∑ i ∈ Finset.range ℓ, (p : ℂ) ^ (ℓ - i) * θ ^ i‖ ≤
        (ℓ : ℝ) + ∑ i ∈ Finset.range ℓ, (p : ℝ) ^ (ℓ - i) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · simp only [norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (norm_nonneg _) hθ_le1)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      simp only [norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) _)
        (pow_le_one₀ (norm_nonneg _) hθ_le1)
  have hnat_lt : ℓ + ∑ i ∈ Finset.range ℓ, p ^ (ℓ - i) < 3 * p ^ ℓ := by
    have h1 := nat_lt_pow_self' hp.two_le ℓ
    have h2 := sum_pow_sub_lt_two_mul_pow hp.two_le ℓ
    omega
  have hreal_lt : (ℓ : ℝ) + ∑ i ∈ Finset.range ℓ, (p : ℝ) ^ (ℓ - i) < 3 * (p : ℝ) ^ ℓ := by
    exact_mod_cast hnat_lt
  have hlhs_le : (p : ℝ) ^ ℓ * ((p : ℝ) * ‖θ‖) ^ m ≤ (p : ℝ) ^ k * (d : ℝ) * ‖θ‖ ^ m := by
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hpow_le : (p : ℝ) ^ (m + ℓ) ≤ (p : ℝ) ^ k :=
      pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hk
    rw [mul_pow, ← mul_assoc, ← pow_add, add_comm ℓ m]
    calc
      (p : ℝ) ^ (m + ℓ) * ‖θ‖ ^ m ≤ (p : ℝ) ^ k * ‖θ‖ ^ m :=
        mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (norm_nonneg _) _)
      _ ≤ (p : ℝ) ^ k * (d : ℝ) * ‖θ‖ ^ m := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp_pos.le _)
        exact le_mul_of_one_le_left (pow_nonneg (norm_nonneg _) _) hd_r
  have hlt_mul : (p : ℝ) ^ ℓ * ((p : ℝ) * ‖θ‖) ^ m < (p : ℝ) ^ ℓ * 3 := by
    linarith [hnorm_eq ▸ hsum_le]
  exact lt_of_mul_lt_mul_left hlt_mul (pow_nonneg (Nat.cast_nonneg _) _)

lemma norm_sub_gt_of_norm_mul_lt {p : ℕ} {c : ℝ} (_hc : 0 ≤ c) {θ : ℂ}
    (hθ : (p : ℝ) * ‖θ‖ < c) (hp_pos : (0 : ℝ) < (p : ℝ)) :
    (p : ℝ) - c / (p : ℝ) < ‖((p : ℤ) : ℂ) - θ‖ := by
  have hlt : ‖θ‖ < c / (p : ℝ) := (lt_div_iff₀ hp_pos).mpr (by linarith)
  have htri := norm_sub_norm_le ((p : ℤ) : ℂ) θ
  have hpn : ‖((p : ℤ) : ℂ)‖ = (p : ℝ) := Complex.norm_natCast p
  linarith

private lemma sum_range_choose_eq (t : ℕ) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, Nat.choose i t = Nat.choose n (t + 1)
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, sum_range_choose_eq t n, Nat.choose_succ_succ, add_comm]

lemma coeff_P_ell_comp_X_add_one (ℓ t : ℕ) (ht1 : 1 ≤ t) :
    (((∑ i ∈ Finset.range ℓ, (X : ℤ[X]) ^ i) - C (ℓ : ℤ) * X ^ ℓ).comp (X + 1)).coeff t =
      -(t : ℤ) * (((ℓ + 1).choose (t + 1) : ℕ) : ℤ) := by
  have hcomp_sum :
      ((∑ i ∈ Finset.range ℓ, (X : ℤ[X]) ^ i) - C (ℓ : ℤ) * X ^ ℓ).comp (X + 1) =
        (∑ i ∈ Finset.range ℓ, (X + 1 : ℤ[X]) ^ i) - C (ℓ : ℤ) * (X + 1 : ℤ[X]) ^ ℓ := by
    simp only [Polynomial.sub_comp, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp]
  have hpow_coeff : ∀ n : ℕ, ((X + 1 : ℤ[X]) ^ n).coeff t = (n.choose t : ℤ) := fun n ↦ by
    rw [add_pow]
    simp only [one_pow, mul_one, coeff_finset_sum_loc]
    trans ∑ x ∈ Finset.range (n + 1), (if x = t then (n.choose x : ℤ) else 0)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← C_eq_natCast, mul_comm (X ^ x), coeff_C_mul, coeff_X_pow]
      simp [eq_comm]
    · by_cases htn : t ≤ n
      · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) t (fun x ↦ (n.choose x : ℤ))]
        simp [Nat.lt_succ_of_le htn]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, Finset.sum_eq_zero]
        intro x hx; rw [Finset.mem_range] at hx; split_ifs <;> omega
  rw [hcomp_sum, coeff_sub, coeff_finset_sum_loc, coeff_C_mul]
  simp_rw [hpow_coeff]
  have hsum : (∑ i ∈ Finset.range ℓ, (i.choose t : ℤ)) = (ℓ.choose (t + 1) : ℤ) := by
    exact_mod_cast sum_range_choose_eq t ℓ
  rw [hsum]
  have hmul_id : ((t + 1 : ℕ) : ℤ) * ((ℓ.choose (t + 1) : ℤ) - (ℓ : ℤ) * (ℓ.choose t : ℤ)) =
      ((t + 1 : ℕ) : ℤ) * (-(t : ℤ) * (((ℓ + 1).choose (t + 1) : ℕ) : ℤ)) := by
    have h1 : (t + 1) * (ℓ + 1).choose (t + 1) = (ℓ + 1) * ℓ.choose t := by
      rw [mul_comm, ← Nat.add_one_mul_choose_eq]
    have h2 : (t + 1) * ℓ.choose (t + 1) = (ℓ - t) * ℓ.choose t := by
      by_cases htℓ : t ≤ ℓ
      · have hs : (t + 1) * (ℓ + 1).choose (t + 1) = (ℓ + 1) * ℓ.choose t := by
          rw [mul_comm, ← Nat.add_one_mul_choose_eq]
        rw [Nat.choose_succ_succ] at hs
        zify [htℓ] at hs ⊢; linear_combination hs
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
    have h1z : ((t + 1 : ℕ) : ℤ) * ((ℓ + 1).choose (t + 1) : ℤ) =
        ((ℓ + 1 : ℕ) : ℤ) * (ℓ.choose t : ℤ) := by exact_mod_cast h1
    have h2z : ((t + 1 : ℕ) : ℤ) * (ℓ.choose (t + 1) : ℤ) =
        ((ℓ : ℤ) - (t : ℤ)) * (ℓ.choose t : ℤ) := by
      by_cases htℓ : t ≤ ℓ
      · exact_mod_cast (by zify [htℓ] at h2 ⊢; exact h2)
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
    calc
      ((t + 1 : ℕ) : ℤ) * ((ℓ.choose (t + 1) : ℤ) - (ℓ : ℤ) * (ℓ.choose t : ℤ)) =
          ((t + 1 : ℕ) : ℤ) * (ℓ.choose (t + 1) : ℤ) -
            ((t + 1 : ℕ) : ℤ) * (ℓ : ℤ) * (ℓ.choose t : ℤ) := by ring
      _ = ((ℓ : ℤ) - (t : ℤ)) * (ℓ.choose t : ℤ) -
            ((t + 1 : ℕ) : ℤ) * (ℓ : ℤ) * (ℓ.choose t : ℤ) := by rw [h2z]
      _ = -(t : ℤ) * (((ℓ + 1 : ℕ) : ℤ) * (ℓ.choose t : ℤ)) := by push_cast; ring
      _ = -(t : ℤ) * (((t + 1 : ℕ) : ℤ) * ((ℓ + 1).choose (t + 1) : ℤ)) := by rw [h1z]
      _ = ((t + 1 : ℕ) : ℤ) * (-(t : ℤ) * (((ℓ + 1).choose (t + 1) : ℕ) : ℤ)) := by ring
  exact mul_left_cancel₀ (by positivity : ((t + 1 : ℕ) : ℤ) ≠ 0) hmul_id

lemma pow_sub_dvd_choose_succ {p : ℕ} (hp : p.Prime) (ℓ t : ℕ) :
    p ^ (padicValNat p (ℓ + 1) - padicValNat p (t + 1)) ∣ (ℓ + 1).choose (t + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set A := padicValNat p (ℓ + 1)
  set v := padicValNat p (t + 1)
  have hA_eq : A = multiplicity p (ℓ + 1) := Nat.padicValNat_def
  have hv_eq : v = multiplicity p (t + 1) := Nat.padicValNat_def
  by_cases hvA : A ≤ v
  · rw [Nat.sub_eq_zero_of_le hvA, pow_zero]; exact one_dvd _
  have hdvd_lhs : p ^ A ∣ (t + 1) * (ℓ + 1).choose (t + 1) := by
    rw [mul_comm (t + 1), ← Nat.add_one_mul_choose_eq, hA_eq]
    exact dvd_mul_of_dvd_left (pow_multiplicity_dvd p (ℓ + 1)) _
  have hv_dvd : p ^ v ∣ t + 1 := hv_eq ▸ pow_multiplicity_dvd p (t + 1)
  have hndvd_q : ¬ p ∣ (t + 1) / p ^ v := by
    intro h
    have hpow_succ : p ^ (v + 1) ∣ t + 1 := by
      rcases h with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      calc
        t + 1 = p ^ v * ((t + 1) / p ^ v) := (Nat.mul_div_cancel' hv_dvd).symm
        _ = p ^ v * (p * r) := by rw [hr]
        _ = p ^ (v + 1) * r := by rw [pow_succ, mul_assoc]
    have hle := (multiplicity_dvd_iff_le (Nat.succ_ne_zero t)).mp hpow_succ
    rw [← hv_eq] at hle
    omega
  have hcop : Nat.Coprime (p ^ (A - v)) ((t + 1) / p ^ v) :=
    (hp.coprime_iff_not_dvd.mpr hndvd_q).pow_left _
  have hdvd_mul : p ^ (A - v) ∣ ((t + 1) / p ^ v) * (ℓ + 1).choose (t + 1) := by
    have hpow_eq : p ^ A = p ^ v * p ^ (A - v) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have heq_mul : (t + 1) * (ℓ + 1).choose (t + 1) =
        p ^ v * (((t + 1) / p ^ v) * (ℓ + 1).choose (t + 1)) := by
      rw [← mul_assoc, Nat.mul_div_cancel' hv_dvd]
    rw [hpow_eq, heq_mul] at hdvd_lhs
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos v)).mp hdvd_lhs
  exact hcop.dvd_of_dvd_mul_left hdvd_mul

lemma not_dvd_comp_X_add_one_coeff {p r : ℕ} {h : ℤ[X]}
    (hgt : ∀ i, r < i → (p : ℤ) ∣ h.coeff i) (hr : ¬ (p : ℤ) ∣ h.coeff r) :
    ¬ (p : ℤ) ∣ (h.comp (X + 1)).coeff r := by
  have hdecomp : h = ∑ i ∈ Finset.range (h.natDegree + 1), C (h.coeff i) * X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow h
  have hcomp_eq : (h.comp (X + 1)).coeff r =
      ∑ i ∈ Finset.range (h.natDegree + 1), h.coeff i * ((X + 1 : ℤ[X]) ^ i).coeff r := by
    conv_lhs => rw [hdecomp]
    simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
      coeff_finset_sum_loc, coeff_C_mul]
  rw [hcomp_eq]
  intro hdvd
  by_cases hr_deg : h.natDegree < r
  · exact hr ((h.coeff_eq_zero_of_natDegree_lt hr_deg).symm ▸ dvd_zero _)
  have hmem : r ∈ Finset.range (h.natDegree + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hmem] at hdvd
  have hrest : (p : ℤ) ∣ ∑ x ∈ (Finset.range (h.natDegree + 1)).erase r,
      h.coeff x * ((X + 1 : ℤ[X]) ^ x).coeff r := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    obtain ⟨hne, _⟩ := Finset.mem_erase.mp hi
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h0 : ((X + 1 : ℤ[X]) ^ i).coeff r = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by compute_degree!)
      rw [h0, mul_zero]; exact dvd_zero _
    · exact dvd_mul_of_dvd_left (hgt i hlt) _
  have hlead_term := (dvd_add_left hrest).mp hdvd
  have hdeg_r : ((X + 1 : ℤ[X]) ^ r).coeff r = 1 := by
    have hm : (X + 1 : ℤ[X]) ^ r = (X + C 1) ^ r := by simp
    rw [hm]
    have hmon : ((X + C (1 : ℤ)) ^ r).Monic := (Polynomial.monic_X_add_C 1).pow r
    have hnd : ((X + C (1 : ℤ)) ^ r).natDegree = r := by compute_degree!
    have hcoeff_eq : ((X + C (1 : ℤ)) ^ r).coeff r =
        ((X + C (1 : ℤ)) ^ r).coeff ((X + C (1 : ℤ)) ^ r).natDegree := by rw [hnd]
    rw [hcoeff_eq]; exact hmon.coeff_natDegree
  rw [hdeg_r, mul_one] at hlead_term
  exact hr hlead_term

lemma ostrowski_comp_X_add_one_bound {p a b target E r₂ u₂ : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (_hb : 1 ≤ b) {g₁ g₂ G : ℤ[X]} (hg₁_ne : g₁ ≠ 0) (hg₂_ne : g₂ ≠ 0)
    (hmul : g₁ * g₂ = G)
    (hG_lb : ∀ t, G.coeff t ≠ 0 → target ≤ a * padicValInt p (G.coeff t) + b * t)
    (hg₁_c1_ne : g₁.coeff 1 ≠ 0) (hg₁_c1_le : padicValInt p (g₁.coeff 1) + (u₂ - r₂) ≤ E)
    (hg₂_cr_ndvd : ¬ (p : ℤ) ∣ g₂.coeff r₂) :
    target + a * (u₂ - r₂) ≤ a * E + b + b * r₂ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨M₁, i₁, hi₁_ne, hi₁_eq, hM₁_le, hM₁_lt⟩ := exists_max_min_ostrowskiWt p a b hg₁_ne
  obtain ⟨M₂, i₂, hi₂_ne, hi₂_eq, hM₂_le, hM₂_lt⟩ := exists_max_min_ostrowskiWt p a b hg₂_ne
  obtain ⟨hG_ne, hw_eq⟩ := coeff_mul_ostrowskiWt_eq_add ha
    hi₁_ne hi₁_eq hM₁_le hM₁_lt hi₂_ne hi₂_eq hM₂_le hM₂_lt
  rw [hmul] at hG_ne hw_eq
  have htarget_le : target ≤ M₁ + M₂ := by
    rw [← hw_eq]; dsimp [ostrowskiWt]; exact hG_lb (i₁ + i₂) hG_ne
  have hM₁_ub : M₁ ≤ a * (E - (u₂ - r₂)) + b := by
    have h1 := hM₁_le 1 hg₁_c1_ne
    dsimp [ostrowskiWt] at h1
    have hle_a : a * padicValInt p (g₁.coeff 1) ≤ a * (E - (u₂ - r₂)) :=
      Nat.mul_le_mul_left a (by omega)
    omega
  have hM₂_ub : M₂ ≤ b * r₂ := by
    have hne : g₂.coeff r₂ ≠ 0 := fun h0 ↦ hg₂_cr_ndvd (h0 ▸ dvd_zero _)
    have h2 := hM₂_le r₂ hne
    have hv0 : padicValInt p (g₂.coeff r₂) = 0 := padicValInt.eq_zero_of_not_dvd hg₂_cr_ndvd
    dsimp [ostrowskiWt] at h2; rw [hv0] at h2; simpa using h2
  have hua : a * (E - (u₂ - r₂)) + a * (u₂ - r₂) = a * E := by
    rw [← mul_add, Nat.sub_add_cancel (by omega)]
  omega

end Papers.arxiv_2309_08502
