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

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_08502.Example1Structure
import Papers.arxiv_2309_08502.Example2HigherOrder

/-!
# Structural Root-Product and `p`-adic Factor Helpers for Example 2 (`example2Poly`)

This internal support module provides sharp two-annulus root-product bounds, the general `p`-adic
factor decomposition (`example2Poly_factor_structure`), and shifted-polynomial (`X + 1`) binomial
valuation bounds for `example2Poly p ℓ j m k d ε`.
-/

public section

open Polynomial

namespace Papers.arxiv_2309_08502

private lemma natDegree_pos_of_isPrimitive_of_not_isUnit' {g : ℤ[X]} (hg : g.IsPrimitive)
    (hnu : ¬ IsUnit g) : 0 < g.natDegree := by
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | hpos
  · exfalso
    have hg_eq : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hu : IsUnit (g.coeff 0) := hg (g.coeff 0) ⟨1, by rw [mul_one, ← hg_eq]⟩
    exact hnu (hg_eq ▸ hu.map C)
  · exact hpos

private lemma abs_cast_eps_mul_pow_mul' {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (p e d : ℕ) :
    |((ε * (p : ℤ) ^ e * (d : ℤ) : ℤ) : ℝ)| = (p : ℝ) ^ e * (d : ℝ) := by
  rw [abs_intCast_eq_natAbs, natAbs_eps_mul_pow_mul hε]
  push_cast; rfl

private lemma sum_pow_range_lt' {p : ℕ} (hp : 2 ≤ p) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, p ^ i < p ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, pow_succ]
      have ih := sum_pow_range_lt' hp n
      have h1 : p ^ n * 2 ≤ p ^ n * p := Nat.mul_le_mul_left (p ^ n) hp
      omega

private lemma sum_pow_injOn_lt' {p B : ℕ} (hp : 2 ≤ p) {s : Finset ℕ} {e : ℕ → ℕ}
    (hinj : Set.InjOn e s) (hB : ∀ i ∈ s, e i < B) : ∑ i ∈ s, p ^ e i < p ^ B := by
  calc ∑ i ∈ s, p ^ e i = ∑ x ∈ s.image e, p ^ x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ Finset.range B, p ^ x :=
      Finset.sum_le_sum_of_subset fun x hx ↦
        let ⟨i, hi, he⟩ := Finset.mem_image.mp hx
        Finset.mem_range.mpr (he ▸ hB i hi)
    _ < p ^ B := sum_pow_range_lt' hp B

private lemma nat_lt_pow_self' {p : ℕ} (hp : 2 ≤ p) : ∀ n : ℕ, n < p ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := nat_lt_pow_self' hp n
      have h1 : p ^ n + 1 ≤ 2 * p ^ n := by
        have := Nat.one_le_pow n p (by omega); omega
      have h2 : 2 * p ^ n ≤ p * p ^ n := Nat.mul_le_mul_right _ hp
      rw [← pow_succ'] at h2; omega

private lemma coeff_finset_sum_loc' {ι : Type*} (s : Finset ι) (g : ι → ℤ[X]) (i : ℕ) :
    (∑ x ∈ s, g x).coeff i = ∑ x ∈ s, (g x).coeff i :=
  map_sum (Polynomial.lcoeff ℤ i) g s

lemma coeff_example2Poly'' {p ℓ j m k d : ℕ} (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j < m)
    (ε : ℤ) (i : ℕ) :
    (example2Poly p ℓ j m k d ε).coeff i =
      if i = 0 then (p : ℤ) ^ m
      else if i < ℓ then (p : ℤ) ^ (ℓ - i)
      else if i = ℓ then -((ℓ : ℤ) - 1)
      else if i = j then ε * (p : ℤ) ^ (k - j) * (d : ℤ)
      else if i = m then -1
      else 0 := by
  rw [example2Poly_def]
  simp only [coeff_add, coeff_sub, coeff_C, coeff_C_mul, coeff_X_pow]
  have hsum : (∑ t ∈ Finset.Ico 1 ℓ, C ((p : ℤ) ^ (ℓ - t)) * X ^ t).coeff i =
      if i = 0 then 0 else if i < ℓ then (p : ℤ) ^ (ℓ - i) else 0 := by
    rw [coeff_finset_sum_loc']
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hi0 : i = 0
    · rw [hi0]
      simp only [↓reduceIte]
      exact Finset.sum_eq_zero fun t ht ↦ by
        have ht1 := (Finset.mem_Ico.mp ht).1
        simp [show (0 : ℕ) ≠ t by omega]
    · simp only [hi0, ↓reduceIte]
      by_cases hiℓ : i < ℓ
      · rw [Finset.sum_eq_single i]
        · simp [hiℓ]
        · intro t _ hti; simp [hti.symm]
        · intro hi_mem
          exact absurd (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hi0, hiℓ⟩) hi_mem
      · simp only [hiℓ, ↓reduceIte]
        exact Finset.sum_eq_zero fun t ht ↦ by
          have htℓ := (Finset.mem_Ico.mp ht).2
          simp [show i ≠ t by omega]
  rw [hsum]
  split_ifs <;> first | (exfalso; omega) | simp

lemma natDegree_example2Poly' {p ℓ j m k d : ℕ} (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m)
    (ε : ℤ) : (example2Poly p ℓ j m k d ε).natDegree = m := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  · rw [coeff_example2Poly'' hℓ hj (by omega)]
    simp [show i ≠ 0 by omega, show ¬ i < ℓ by omega, show i ≠ ℓ by omega,
      show i ≠ j by omega, show i ≠ m by omega]
  · rw [coeff_example2Poly'' hℓ hj (by omega)]
    simp [show m ≠ 0 by omega, show ¬ m < ℓ by omega, show m ≠ ℓ by omega, show m ≠ j by omega]

private lemma norm_multiset_prod' (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_lt_of_forall {α : Type*} {M : Multiset α} {f g : α → ℝ}
    (hpos : ∀ x ∈ M, 0 ≤ f x) (hlt : ∀ x ∈ M, f x < g x) (hne : M ≠ 0) :
    (M.map f).prod < (M.map g).prod := by
  induction M using Multiset.induction with
  | empty => exact absurd rfl hne
  | cons a M ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have ha_pos : 0 ≤ f a := hpos a (Multiset.mem_cons_self a M)
      have ha_lt : f a < g a := hlt a (Multiset.mem_cons_self a M)
      by_cases hM : M = 0
      · subst hM; simp [ha_lt]
      · have ih' := ih (fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx))
          (fun x hx ↦ hlt x (Multiset.mem_cons_of_mem hx)) hM
        have hM_nonneg : 0 ≤ (M.map f).prod := Multiset.prod_nonneg fun y hy ↦ by
          rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
          exact hpos x (Multiset.mem_cons_of_mem hx)
        exact mul_lt_mul' ha_lt.le ih' hM_nonneg (ha_pos.trans_lt ha_lt)

private lemma multiset_prod_le_of_forall {α : Type*} {M : Multiset α} {f g : α → ℝ}
    (hpos : ∀ x ∈ M, 0 ≤ f x) (hle : ∀ x ∈ M, f x ≤ g x) :
    (M.map f).prod ≤ (M.map g).prod := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have ha_pos : 0 ≤ f a := hpos a (Multiset.mem_cons_self a M)
      have ha_le : f a ≤ g a := hle a (Multiset.mem_cons_self a M)
      have ih' := ih (fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx))
        (fun x hx ↦ hle x (Multiset.mem_cons_of_mem hx))
      have hM_nonneg : 0 ≤ (M.map f).prod := Multiset.prod_nonneg fun y hy ↦ by
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hpos x (Multiset.mem_cons_of_mem hx)
      exact mul_le_mul ha_le ih' hM_nonneg (ha_pos.trans ha_le)

private lemma multiset_prod_const_le {M : Multiset ℂ} {c : ℝ} {f : ℂ → ℝ}
    (hc : 0 ≤ c) (hle : ∀ θ ∈ M, c ≤ f θ) :
    c ^ M.card ≤ (M.map f).prod := by
  have h1 : (M.map fun _ : ℂ ↦ c).prod = c ^ M.card := by simp
  rw [← h1]
  exact multiset_prod_le_of_forall (fun _ _ ↦ hc) hle

private lemma multiset_prod_const_lt {M : Multiset ℂ} {c : ℝ} {f : ℂ → ℝ}
    (hc : 0 ≤ c) (hne : M ≠ 0) (hlt : ∀ θ ∈ M, c < f θ) :
    c ^ M.card < (M.map f).prod := by
  have h1 : (M.map fun _ : ℂ ↦ c).prod = c ^ M.card := by simp
  rw [← h1]
  exact multiset_prod_lt_of_forall (fun _ _ ↦ hc) hlt hne

private lemma abs_eval_eq_abs_lc_mul_prod_roots (P : ℤ[X]) (x : ℤ) :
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
  calc |((P.eval x : ℤ) : ℝ)| = ‖((P.eval x : ℤ) : ℂ)‖ := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖Q.eval (x : ℂ)‖ := by rw [hQ_eval]
    _ = ‖Q.leadingCoeff * (Q.roots.map ((x : ℂ) - ·)).prod‖ := by
        rw [hQ_splits.eval_eq_prod_roots (x : ℂ)]
    _ = |((P.leadingCoeff : ℤ) : ℝ)| * (Q.roots.map fun θ ↦ ‖(x : ℂ) - θ‖).prod := by
        rw [norm_mul, norm_multiset_prod', Multiset.map_map, hnorm_lc]; rfl

/-- Simultaneous inner/outer root-count and evaluation inequalities at `0` and `p` for any
factor `P` of `example2Poly`. -/
lemma factor_root_product_bounds {P : ℤ[X]} (hP_deg : 0 < P.natDegree)
    (hPlc : P.leadingCoeff.natAbs = 1) (hP0_ne : P.eval 0 ≠ 0) {p : ℕ} (hp : p.Prime)
    (hsep : ∀ θ : ℂ, Polynomial.aeval θ P = 0 → ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖)
    {c_in c_out : ℝ} (hc_in_pos : 0 < c_in) (hc_in_le : c_in ≤ 1 / (p : ℝ))
    (hc_out_ge : (p : ℝ) ^ 2 ≤ c_out)
    (hsep_sharp : ∀ θ : ℂ, Polynomial.aeval θ P = 0 → ‖θ‖ < c_in ∨ c_out < ‖θ‖) :
    ∃ r s : ℕ,
      r + s = P.natDegree ∧
      ((p : ℝ) - c_in) ^ r * (c_out - (p : ℝ)) ^ s < |((P.eval (p : ℤ) : ℤ) : ℝ)| ∧
      (((p : ℝ) - c_in) / c_in) ^ r * ((c_out - (p : ℝ)) / c_out) ^ s *
          |((P.eval 0 : ℤ) : ℝ)| < |((P.eval (p : ℤ) : ℤ) : ℝ)| ∧
      (1 ≤ r ∨ 1 ≤ s) ∧
      (1 < (P.eval 0).natAbs → 1 ≤ s) ∧
      (r = 0 → c_out ^ s < |((P.eval 0 : ℤ) : ℝ)|) := by
  let Q : ℂ[X] := P.map (algebraMap ℤ ℂ)
  have hQ_deg : Q.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hQ_ne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by rw [hQ_deg]; exact hP_deg)
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hR_card : Q.roots.card = P.natDegree := by
    rw [← hQ_splits.natDegree_eq_card_roots, hQ_deg]
  let R_in := Q.roots.filter fun θ : ℂ ↦ ‖θ‖ < 1 / (p : ℝ)
  let R_out := Q.roots.filter fun θ : ℂ ↦ (p : ℝ) ^ 2 < ‖θ‖
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hinv_lt_psq : 1 / (p : ℝ) < (p : ℝ) ^ 2 := by
    have h1 : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
    have h2 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    linarith
  have hc_in_lt_out : c_in < c_out := hc_in_le.trans_lt (hinv_lt_psq.trans_le hc_out_ge)
  have hnot_filter : Q.roots.filter (fun θ : ℂ ↦ ¬ ‖θ‖ < 1 / (p : ℝ)) = R_out := by
    refine Multiset.filter_congr fun θ hθ ↦ ?_
    have hθP : Polynomial.aeval θ P = 0 := by
      have hr : Q.IsRoot θ := (Polynomial.mem_roots hQ_ne).mp hθ
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hr
    rcases hsep θ hθP with hlt | hgt
    · exact ⟨fun h ↦ absurd hlt h, fun h ↦ by linarith⟩
    · exact ⟨fun _ ↦ hgt, fun h hlt ↦ by linarith⟩
  have hR_eq : R_in + R_out = Q.roots := by
    dsimp [R_in]; rw [← hnot_filter, Multiset.filter_add_not]
  have h_in_sharp : ∀ θ ∈ R_in, ‖θ‖ < c_in ∧ 0 < ‖θ‖ := by
    intro θ hθ
    obtain ⟨hm, hlt⟩ := Multiset.mem_filter.mp hθ
    have hθP : Polynomial.aeval θ P = 0 := by
      have hr : Q.IsRoot θ := (Polynomial.mem_roots hQ_ne).mp hm
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hr
    have hne0 : θ ≠ 0 := fun h0 ↦ hP0_ne (by
      rw [h0, Polynomial.aeval_def, Polynomial.eval₂_at_zero,
        Polynomial.coeff_zero_eq_eval_zero] at hθP
      have h0' : ((P.eval 0 : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by simpa using hθP
      exact Int.cast_injective h0')
    have hc : ‖θ‖ < c_in := by
      rcases hsep_sharp θ hθP with h1 | h2
      · exact h1
      · exfalso; linarith [hc_out_ge, hinv_lt_psq]
    exact ⟨hc, norm_pos_iff.mpr hne0⟩
  have h_out_sharp : ∀ θ ∈ R_out, c_out < ‖θ‖ := by
    intro θ hθ
    obtain ⟨hm, hgt⟩ := Multiset.mem_filter.mp hθ
    have hθP : Polynomial.aeval θ P = 0 := by
      have hr : Q.IsRoot θ := (Polynomial.mem_roots hQ_ne).mp hm
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hr
    rcases hsep_sharp θ hθP with h1 | h2
    · exfalso; linarith [hc_in_le, hinv_lt_psq]
    · exact h2
  have hlc_one : |((P.leadingCoeff : ℤ) : ℝ)| = 1 := by
    rw [abs_intCast_eq_natAbs, hPlc, Nat.cast_one]
  have hev_p : |((P.eval (p : ℤ) : ℤ) : ℝ)| =
      (R_in.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod *
        (R_out.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod := by
    rw [abs_eval_eq_abs_lc_mul_prod_roots, hlc_one, one_mul, ← hR_eq, Multiset.map_add,
      Multiset.prod_add]
  have hev_0 : |((P.eval 0 : ℤ) : ℝ)| =
      (R_in.map norm).prod * (R_out.map norm).prod := by
    rw [abs_eval_eq_abs_lc_mul_prod_roots, hlc_one, one_mul, ← hR_eq, Multiset.map_add,
      Multiset.prod_add]
    simp
  have hp_in_sub_pos : 0 < (p : ℝ) - c_in := by
    have : c_in < 1 := hc_in_le.trans_lt ((div_lt_one hp_pos).mpr (by linarith))
    linarith
  have hc_out_sub_pos : 0 < c_out - (p : ℝ) := by
    have : (p : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    linarith
  have h_in_dist_lt : ∀ θ ∈ R_in, (p : ℝ) - c_in < ‖((p : ℤ) : ℂ) - θ‖ := by
    intro θ hθ
    have h1 := (h_in_sharp θ hθ).1
    have htri := norm_sub_norm_le ((p : ℤ) : ℂ) θ
    have hp_c : ‖((p : ℤ) : ℂ)‖ = (p : ℝ) := by simp
    rw [hp_c] at htri
    linarith
  have h_out_dist_lt : ∀ θ ∈ R_out, c_out - (p : ℝ) < ‖((p : ℤ) : ℂ) - θ‖ := by
    intro θ hθ
    have h1 := h_out_sharp θ hθ
    have htri := norm_sub_norm_le θ ((p : ℤ) : ℂ)
    have hp_c : ‖((p : ℤ) : ℂ)‖ = (p : ℝ) := by simp
    rw [norm_sub_rev, hp_c] at htri
    linarith
  have h_in_ratio : ∀ θ ∈ R_in, ((p : ℝ) - c_in) / c_in * ‖θ‖ < ‖((p : ℤ) : ℂ) - θ‖ := by
    intro θ hθ
    obtain ⟨hlt, hpos⟩ := h_in_sharp θ hθ
    have h1 : ((p : ℝ) - c_in) / c_in * ‖θ‖ < ((p : ℝ) - c_in) / ‖θ‖ * ‖θ‖ := by
      exact mul_lt_mul_of_pos_right
        (div_lt_div_of_pos_left hp_in_sub_pos hpos hlt) hpos
    have h2 : ((p : ℝ) - c_in) / ‖θ‖ * ‖θ‖ = (p : ℝ) - c_in := div_mul_cancel₀ _ hpos.ne'
    linarith [h_in_dist_lt θ hθ]
  have h_out_ratio : ∀ θ ∈ R_out, ((c_out - (p : ℝ)) / c_out) * ‖θ‖ < ‖((p : ℤ) : ℂ) - θ‖ := by
    intro θ hθ
    have hgt := h_out_sharp θ hθ
    have hc_out_pos : 0 < c_out := hc_in_pos.trans hc_in_lt_out
    have hθ_pos : 0 < ‖θ‖ := hc_out_pos.trans hgt
    have h1 : (c_out - (p : ℝ)) / c_out = 1 - (p : ℝ) / c_out := by field_simp
    have h2 : 1 - (p : ℝ) / c_out < 1 - (p : ℝ) / ‖θ‖ := by
      have : (p : ℝ) / ‖θ‖ < (p : ℝ) / c_out :=
        div_lt_div_of_pos_left hp_pos hc_out_pos hgt
      linarith
    have h3 : (1 - (p : ℝ) / ‖θ‖) * ‖θ‖ = ‖θ‖ - (p : ℝ) := by field_simp
    have htri := norm_sub_norm_le θ ((p : ℤ) : ℂ)
    have hp_c : ‖((p : ℤ) : ℂ)‖ = (p : ℝ) := by simp
    rw [norm_sub_rev, hp_c] at htri
    calc ((c_out - (p : ℝ)) / c_out) * ‖θ‖ = (1 - (p : ℝ) / c_out) * ‖θ‖ := by rw [h1]
      _ < (1 - (p : ℝ) / ‖θ‖) * ‖θ‖ := mul_lt_mul_of_pos_right h2 hθ_pos
      _ = ‖θ‖ - (p : ℝ) := h3
      _ ≤ ‖((p : ℤ) : ℂ) - θ‖ := htri
  have hrs : R_in.card + R_out.card = P.natDegree := by
    rw [← Multiset.card_add, hR_eq, hR_card]
  have hne_both : 1 ≤ R_in.card ∨ 1 ≤ R_out.card := by omega
  have h_in_le : ((p : ℝ) - c_in) ^ R_in.card ≤
      (R_in.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod :=
    multiset_prod_const_le hp_in_sub_pos.le (fun θ hθ ↦ (h_in_dist_lt θ hθ).le)
  have h_out_le : (c_out - (p : ℝ)) ^ R_out.card ≤
      (R_out.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod :=
    multiset_prod_const_le hc_out_sub_pos.le (fun θ hθ ↦ (h_out_dist_lt θ hθ).le)
  have h_in_ratio_le : (((p : ℝ) - c_in) / c_in) ^ R_in.card * (R_in.map norm).prod ≤
      (R_in.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod := by
    have h1 : (((p : ℝ) - c_in) / c_in) ^ R_in.card * (R_in.map norm).prod =
        (R_in.map fun θ : ℂ ↦ ((p : ℝ) - c_in) / c_in * ‖θ‖).prod := by
      have hconst : (R_in.map fun _ : ℂ ↦ ((p : ℝ) - c_in) / c_in).prod =
          (((p : ℝ) - c_in) / c_in) ^ R_in.card := by simp
      rw [← hconst, ← Multiset.prod_map_mul]
    rw [h1]
    exact multiset_prod_le_of_forall
      (fun θ _ ↦ mul_nonneg (div_nonneg hp_in_sub_pos.le hc_in_pos.le) (norm_nonneg θ))
      (fun θ hθ ↦ (h_in_ratio θ hθ).le)
  have h_out_ratio_le : ((c_out - (p : ℝ)) / c_out) ^ R_out.card * (R_out.map norm).prod ≤
      (R_out.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod := by
    have hc_out_pos : 0 < c_out := hc_in_pos.trans hc_in_lt_out
    have h1 : ((c_out - (p : ℝ)) / c_out) ^ R_out.card * (R_out.map norm).prod =
        (R_out.map fun θ : ℂ ↦ ((c_out - (p : ℝ)) / c_out) * ‖θ‖).prod := by
      have hconst : (R_out.map fun _ : ℂ ↦ (c_out - (p : ℝ)) / c_out).prod =
          ((c_out - (p : ℝ)) / c_out) ^ R_out.card := by simp
      rw [← hconst, ← Multiset.prod_map_mul]
    rw [h1]
    exact multiset_prod_le_of_forall
      (fun θ _ ↦ mul_nonneg (div_nonneg hc_out_sub_pos.le hc_out_pos.le) (norm_nonneg θ))
      (fun θ hθ ↦ (h_out_ratio θ hθ).le)
  have h_in_prod_pos : 0 < (R_in.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod :=
    Multiset.prod_pos fun y hy ↦ by
      rcases Multiset.mem_map.mp hy with ⟨θ, hθ, rfl⟩
      exact hp_in_sub_pos.trans (h_in_dist_lt θ hθ)
  have h_out_prod_pos : 0 < (R_out.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod :=
    Multiset.prod_pos fun y hy ↦ by
      rcases Multiset.mem_map.mp hy with ⟨θ, hθ, rfl⟩
      exact hc_out_sub_pos.trans (h_out_dist_lt θ hθ)
  have hf2 : ((p : ℝ) - c_in) ^ R_in.card * (c_out - (p : ℝ)) ^ R_out.card <
      |((P.eval (p : ℤ) : ℤ) : ℝ)| := by
    rw [hev_p]
    rcases hne_both with hrin | hrout
    · have hne : R_in ≠ 0 := fun h0 ↦ by simp [h0] at hrin
      have h_in_lt : ((p : ℝ) - c_in) ^ R_in.card <
          (R_in.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod :=
        multiset_prod_const_lt hp_in_sub_pos.le hne (fun θ hθ ↦ h_in_dist_lt θ hθ)
      rw [mul_comm, mul_comm ((R_in.map _).prod)]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h_out_le h_in_lt
        (pow_nonneg hp_in_sub_pos.le _) h_out_prod_pos
    · have hne : R_out ≠ 0 := fun h0 ↦ by simp [h0] at hrout
      have h_out_lt : (c_out - (p : ℝ)) ^ R_out.card <
          (R_out.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod :=
        multiset_prod_const_lt hc_out_sub_pos.le hne (fun θ hθ ↦ h_out_dist_lt θ hθ)
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h_in_le h_out_lt
        (pow_nonneg hc_out_sub_pos.le _) h_in_prod_pos
  have hf1 : (((p : ℝ) - c_in) / c_in) ^ R_in.card *
      ((c_out - (p : ℝ)) / c_out) ^ R_out.card * |((P.eval 0 : ℤ) : ℝ)| <
      |((P.eval (p : ℤ) : ℤ) : ℝ)| := by
    rw [hev_p, hev_0]
    have hmul_eq : (((p : ℝ) - c_in) / c_in) ^ R_in.card *
          ((c_out - (p : ℝ)) / c_out) ^ R_out.card *
          ((R_in.map norm).prod * (R_out.map norm).prod) =
        ((((p : ℝ) - c_in) / c_in) ^ R_in.card * (R_in.map norm).prod) *
          (((c_out - (p : ℝ)) / c_out) ^ R_out.card * (R_out.map norm).prod) := by ring
    rw [hmul_eq]
    have hc_out_pos : 0 < c_out := hc_in_pos.trans hc_in_lt_out
    have h_in_nn : 0 ≤ (((p : ℝ) - c_in) / c_in) ^ R_in.card * (R_in.map norm).prod :=
      mul_nonneg (pow_nonneg (div_nonneg hp_in_sub_pos.le hc_in_pos.le) _)
        (Multiset.prod_nonneg fun y hy ↦ by
          rcases Multiset.mem_map.mp hy with ⟨θ, _, rfl⟩; exact norm_nonneg θ)
    have h_out_nn : 0 ≤ ((c_out - (p : ℝ)) / c_out) ^ R_out.card * (R_out.map norm).prod :=
      mul_nonneg (pow_nonneg (div_nonneg hc_out_sub_pos.le hc_out_pos.le) _)
        (Multiset.prod_nonneg fun y hy ↦ by
          rcases Multiset.mem_map.mp hy with ⟨θ, _, rfl⟩; exact norm_nonneg θ)
    rcases hne_both with hrin | hrout
    · have hne : R_in ≠ 0 := fun h0 ↦ by simp [h0] at hrin
      have h1 : (((p : ℝ) - c_in) / c_in) ^ R_in.card * (R_in.map norm).prod <
          (R_in.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod := by
        have hc : (R_in.map fun _ : ℂ ↦ ((p : ℝ) - c_in) / c_in).prod =
            (((p : ℝ) - c_in) / c_in) ^ R_in.card := by simp
        rw [← hc, ← Multiset.prod_map_mul]
        exact multiset_prod_lt_of_forall
          (fun θ _ ↦ mul_nonneg (div_nonneg hp_in_sub_pos.le hc_in_pos.le) (norm_nonneg θ))
          (fun θ hθ ↦ h_in_ratio θ hθ) hne
      rw [mul_comm, mul_comm ((R_in.map _).prod)]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h_out_ratio_le h1 h_in_nn h_out_prod_pos
    · have hne : R_out ≠ 0 := fun h0 ↦ by simp [h0] at hrout
      have h2 : ((c_out - (p : ℝ)) / c_out) ^ R_out.card * (R_out.map norm).prod <
          (R_out.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod := by
        have hc : (R_out.map fun _ : ℂ ↦ (c_out - (p : ℝ)) / c_out).prod =
            ((c_out - (p : ℝ)) / c_out) ^ R_out.card := by simp
        rw [← hc, ← Multiset.prod_map_mul]
        exact multiset_prod_lt_of_forall
          (fun θ _ ↦ mul_nonneg (div_nonneg hc_out_sub_pos.le hc_out_pos.le) (norm_nonneg θ))
          (fun θ hθ ↦ h_out_ratio θ hθ) hne
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h_in_ratio_le h2 h_out_nn h_in_prod_pos
  have hs_of : 1 < (P.eval 0).natAbs → 1 ≤ R_out.card := by
    intro h0_gt
    by_contra hs0
    have hs_eq0 : R_out.card = 0 := by omega
    have hRout0 : R_out = 0 := Multiset.card_eq_zero.mp hs_eq0
    have hP0_r : (1 : ℝ) < |((P.eval 0 : ℤ) : ℝ)| := by
      rw [abs_intCast_eq_natAbs]; exact_mod_cast h0_gt
    have h_in_le1 : (R_in.map norm).prod ≤ 1 := by
      have h1 : (R_in.map fun _ : ℂ ↦ (1 : ℝ)).prod = 1 := by simp
      rw [← h1]
      exact multiset_prod_le_of_forall (fun θ _ ↦ norm_nonneg θ) fun θ hθ ↦ by
        have hlt := (h_in_sharp θ hθ).1.trans_le hc_in_le
        have h1_lt : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
        linarith
    rw [hev_0, hRout0, Multiset.map_zero, Multiset.prod_zero, mul_one] at hP0_r
    linarith
  have hr0_eval0 : R_in.card = 0 → c_out ^ R_out.card < |((P.eval 0 : ℤ) : ℝ)| := by
    intro hr0
    have hRin0 : R_in = 0 := Multiset.card_eq_zero.mp hr0
    have hRout_ne : R_out ≠ 0 := by
      intro h0
      have hdeg0 : P.natDegree = 0 := by
        rw [← hrs, hr0, show R_out.card = 0 from by simp [h0]]
      omega
    have hc_out_nn : 0 ≤ c_out := (hc_in_pos.trans hc_in_lt_out).le
    calc c_out ^ R_out.card < (R_out.map norm).prod :=
          multiset_prod_const_lt hc_out_nn hRout_ne h_out_sharp
      _ = |((P.eval 0 : ℤ) : ℝ)| := by
          rw [hev_0, hRin0, Multiset.map_zero, Multiset.prod_zero, one_mul]
  exact ⟨R_in.card, R_out.card, hrs, hf2, hf1, hne_both, hs_of, hr0_eval0⟩

/-- Sharp inner-root modulus bound `‖θ‖^j < 2 * p^m / (p^(k - j) * d)` for every inner root `θ`
of `example2Poly`. -/
lemma norm_pow_inner_lt_example2Poly {p ℓ j m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d)
    (hε : ε = 1 ∨ ε = -1) {θ : ℂ}
    (hθ : Polynomial.aeval θ (example2Poly p ℓ j m k d ε) = 0)
    (hlt : ‖θ‖ < 1 / (p : ℝ)) :
    ‖θ‖ ^ j < 2 * (p : ℝ) ^ m / ((p : ℝ) ^ (k - j) * (d : ℝ)) := by
  set f := example2Poly p ℓ j m k d ε
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hθ_1 : ‖θ‖ ≤ 1 := hlt.le.trans ((div_le_one hp_pos).mpr (by linarith))
  have hdeg : f.natDegree = m := natDegree_example2Poly' hℓ hj hm ε
  have hsum_zero : (∑ i ∈ Finset.range (m + 1), (f.coeff i : ℂ) * θ ^ i) = 0 := by
    have hev : Polynomial.aeval θ f =
        ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i : ℂ) * θ ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      simp [mul_comm]
    rw [hdeg] at hev
    rw [← hev]
    exact hθ
  have hj_mem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hsplit := Finset.add_sum_erase (Finset.range (m + 1))
    (fun i ↦ (f.coeff i : ℂ) * θ ^ i) hj_mem
  have hterm : (f.coeff j : ℂ) * θ ^ j =
      - ∑ i ∈ (Finset.range (m + 1)).erase j, (f.coeff i : ℂ) * θ ^ i := by
    linear_combination hsplit + hsum_zero
  have hnorm_le : ‖(f.coeff j : ℂ) * θ ^ j‖ ≤
      ∑ i ∈ (Finset.range (m + 1)).erase j, |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i := by
    rw [hterm, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_pow, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_j : ‖(f.coeff j : ℂ) * θ ^ j‖ = (p : ℝ) ^ (k - j) * (d : ℝ) * ‖θ‖ ^ j := by
    rw [norm_mul, norm_pow, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
      coeff_example2Poly'' hℓ hj (by omega)]
    simp only [show j ≠ 0 by omega, ↓reduceIte, show ¬ j < ℓ by omega, show j ≠ ℓ by omega]
    rw [abs_cast_eps_mul_pow_mul' hε]
  have hinv_sum_lt : (∑ i ∈ Finset.range ℓ,
      |((f.coeff i : ℤ) : ℝ)| * (1 / (p : ℝ)) ^ i) < (p : ℝ) ^ m + (p : ℝ) ^ (ℓ - 1) := by
    have h0_mem : 0 ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
    have hsplit0 := Finset.add_sum_erase (Finset.range ℓ)
      (fun i ↦ |((f.coeff i : ℤ) : ℝ)| * (1 / (p : ℝ)) ^ i) h0_mem
    have h0_eq : |((f.coeff 0 : ℤ) : ℝ)| * (1 / (p : ℝ)) ^ 0 = (p : ℝ) ^ m := by
      rw [coeff_example2Poly'' hℓ hj (by omega)]
      simp [abs_of_nonneg (pow_nonneg hp_pos.le m)]
    have hrest_lt : (∑ i ∈ (Finset.range ℓ).erase 0,
        |((f.coeff i : ℤ) : ℝ)| * (1 / (p : ℝ)) ^ i) < (p : ℝ) ^ (ℓ - 1) := by
      have hsum_eq : (∑ i ∈ (Finset.range ℓ).erase 0,
          |((f.coeff i : ℤ) : ℝ)| * (1 / (p : ℝ)) ^ i) =
          (1 / (p : ℝ)) ^ ℓ * ((∑ i ∈ (Finset.range ℓ).erase 0, p ^ (2 * ℓ - 2 * i) : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hi0, hiℓ⟩ := Finset.mem_erase.mp hi
        have hiℓ' := Finset.mem_range.mp hiℓ
        rw [coeff_example2Poly'' hℓ hj (by omega)]
        simp only [hi0, ↓reduceIte, hiℓ']
        rw [abs_of_nonneg (by positivity)]
        push_cast
        have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
        have h1 : 2 * ℓ - 2 * i + i = (ℓ - i) + ℓ := by omega
        have h2 : (p : ℝ) ^ (2 * ℓ - 2 * i) = (p : ℝ) ^ (ℓ - i) * (p : ℝ) ^ ℓ / (p : ℝ) ^ i := by
          rw [eq_div_iff (pow_ne_zero i hp_ne), ← pow_add, ← pow_add, h1]
        rw [h2, one_div]
        calc (p : ℝ) ^ (ℓ - i) * (p : ℝ)⁻¹ ^ i =
              (p : ℝ) ^ (ℓ - i) * ((p : ℝ) ^ ℓ * (p : ℝ)⁻¹ ^ ℓ) * (p : ℝ)⁻¹ ^ i := by
                rw [← mul_pow, mul_inv_cancel₀ hp_ne, one_pow, mul_one]
          _ = (p : ℝ)⁻¹ ^ ℓ * ((p : ℝ) ^ (ℓ - i) * (p : ℝ) ^ ℓ / (p : ℝ) ^ i) := by
                rw [div_eq_mul_inv, inv_pow]; ring
      have hpow_nat : (∑ i ∈ (Finset.range ℓ).erase 0, p ^ (2 * ℓ - 2 * i)) < p ^ (2 * ℓ - 1) := by
        refine sum_pow_injOn_lt' hp2 (fun a ha b hb heq ↦ ?_) (fun i hi ↦ ?_)
        · obtain ⟨ha0, haℓ⟩ := Finset.mem_erase.mp ha
          obtain ⟨hb0, hbℓ⟩ := Finset.mem_erase.mp hb
          have haℓ' := Finset.mem_range.mp haℓ
          have hbℓ' := Finset.mem_range.mp hbℓ
          omega
        · obtain ⟨hi0, hiℓ⟩ := Finset.mem_erase.mp hi
          have hiℓ' := Finset.mem_range.mp hiℓ
          omega
      have hpow_r : ((∑ i ∈ (Finset.range ℓ).erase 0, p ^ (2 * ℓ - 2 * i) : ℕ) : ℝ) <
          (p : ℝ) ^ (2 * ℓ - 1) := by exact_mod_cast hpow_nat
      rw [hsum_eq]
      calc (1 / (p : ℝ)) ^ ℓ *
            ((∑ i ∈ (Finset.range ℓ).erase 0, p ^ (2 * ℓ - 2 * i) : ℕ) : ℝ) <
          (1 / (p : ℝ)) ^ ℓ * (p : ℝ) ^ (2 * ℓ - 1) :=
            mul_lt_mul_of_pos_left hpow_r (by positivity)
        _ = (p : ℝ) ^ (ℓ - 1) := by
            have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
            have h1 : ℓ + (ℓ - 1) = 2 * ℓ - 1 := by omega
            rw [← h1, pow_add, one_div, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hp_ne,
              one_pow, one_mul]
    linarith [hsplit0, h0_eq, hrest_lt]
  have hsum_le : (∑ i ∈ (Finset.range (m + 1)).erase j,
      |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i) < 2 * (p : ℝ) ^ m := by
    have hsplit_all : (∑ i ∈ (Finset.range (m + 1)).erase j,
        |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i) =
        (∑ i ∈ Finset.range ℓ, |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i) +
          |((f.coeff ℓ : ℤ) : ℝ)| * ‖θ‖ ^ ℓ +
          |((f.coeff m : ℤ) : ℝ)| * ‖θ‖ ^ m := by
      have hsub1 : (Finset.range ℓ) ⊆ (Finset.range (m + 1)).erase j := fun i hi ↦
        Finset.mem_erase.mpr ⟨by have := Finset.mem_range.mp hi; omega,
          Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)⟩
      have h1 : (∑ i ∈ (Finset.range (m + 1)).erase j, |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i) =
          (∑ i ∈ Finset.range ℓ, |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i) +
            ∑ i ∈ ((Finset.range (m + 1)).erase j) \ Finset.range ℓ,
              |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i := by
        rw [← Finset.sum_sdiff hsub1, add_comm]
      rw [h1]
      have hrest : (∑ i ∈ ((Finset.range (m + 1)).erase j) \ Finset.range ℓ,
          |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i) =
          |((f.coeff ℓ : ℤ) : ℝ)| * ‖θ‖ ^ ℓ + |((f.coeff m : ℤ) : ℝ)| * ‖θ‖ ^ m := by
        have hsub2 : ({ℓ, m} : Finset ℕ) ⊆ ((Finset.range (m + 1)).erase j) \ Finset.range ℓ := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · simp; omega
          · simp; omega
        rw [← Finset.sum_sdiff hsub2]
        have hzero : (∑ i ∈ (((Finset.range (m + 1)).erase j) \ Finset.range ℓ) \ {ℓ, m},
            |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_range,
            Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rw [coeff_example2Poly'' hℓ hj (by omega)]
          simp [show i ≠ 0 by omega, show ¬ i < ℓ by omega, hi.2.1, hi.1.1.1, hi.2.2]
        rw [hzero, zero_add, Finset.sum_pair (by omega)]
      linarith
    have hrange_le : (∑ i ∈ Finset.range ℓ, |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i) ≤
        ∑ i ∈ Finset.range ℓ, |((f.coeff i : ℤ) : ℝ)| * (1 / (p : ℝ)) ^ i :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlt.le i) (abs_nonneg _)
    have hℓ_term_lt : |((f.coeff ℓ : ℤ) : ℝ)| * ‖θ‖ ^ ℓ < 1 := by
      rw [coeff_example2Poly'' hℓ hj (by omega)]
      simp only [show ℓ ≠ 0 by omega, ↓reduceIte, lt_irrefl]
      have h1 : -((ℓ : ℤ) - 1) = -((ℓ - 1 : ℕ) : ℤ) := by omega
      rw [h1, Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast]
      have hℓ_lt_p : ((ℓ - 1 : ℕ) : ℝ) < (p : ℝ) ^ ℓ := by
        exact_mod_cast (by have := nat_lt_pow_self' hp2 ℓ; omega : ℓ - 1 < p ^ ℓ)
      have hpow_lt : ‖θ‖ ^ ℓ < (1 / (p : ℝ)) ^ ℓ :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) (by omega)
      calc ((ℓ - 1 : ℕ) : ℝ) * ‖θ‖ ^ ℓ ≤ ((ℓ - 1 : ℕ) : ℝ) * (1 / (p : ℝ)) ^ ℓ :=
            mul_le_mul_of_nonneg_left hpow_lt.le (Nat.cast_nonneg _)
        _ < (p : ℝ) ^ ℓ * (1 / (p : ℝ)) ^ ℓ := mul_lt_mul_of_pos_right hℓ_lt_p (by positivity)
        _ = 1 := by rw [← mul_pow, mul_one_div_cancel hp_pos.ne', one_pow]
    have hm_term_lt : |((f.coeff m : ℤ) : ℝ)| * ‖θ‖ ^ m < 1 := by
      rw [coeff_example2Poly'' hℓ hj (by omega)]
      simp only [show m ≠ 0 by omega, ↓reduceIte, show ¬ m < ℓ by omega,
        show m ≠ ℓ by omega, show m ≠ j by omega]
      norm_num
      exact (pow_lt_pow_left₀ hlt (norm_nonneg _) (by omega)).trans_le
        (pow_le_one₀ (by positivity) ((div_le_one hp_pos).mpr (by linarith)))
    have hp_ell_le : (p : ℝ) ^ (ℓ - 1) + 2 ≤ (p : ℝ) ^ m := by
      have hnat : p ^ (ℓ - 1) + 2 ≤ p ^ m := by
        have h1 : p ^ (ℓ - 1) ≤ p ^ (m - 3) := Nat.pow_le_pow_right hp.pos (by omega)
        have h2 : 2 ≤ p ^ (m - 3) := by
          calc 2 ≤ p ^ 1 := by simpa using hp2
            _ ≤ p ^ (m - 3) := Nat.pow_le_pow_right hp.pos (by omega)
        have h3 : p ^ (m - 3) + p ^ (m - 3) ≤ p ^ 3 * p ^ (m - 3) := by
          have h8 : 2 ≤ p ^ 3 := by
            have := Nat.pow_le_pow_left hp2 3
            omega
          calc p ^ (m - 3) + p ^ (m - 3) = 2 * p ^ (m - 3) := by ring
            _ ≤ p ^ 3 * p ^ (m - 3) := Nat.mul_le_mul_right _ h8
        rw [← pow_add, show 3 + (m - 3) = m by omega] at h3
        omega
      exact_mod_cast hnat
    linarith
  have hlt_prod : (p : ℝ) ^ (k - j) * (d : ℝ) * ‖θ‖ ^ j < 2 * (p : ℝ) ^ m :=
    (hnorm_j ▸ hnorm_le).trans_lt hsum_le
  have hden_pos : 0 < (p : ℝ) ^ (k - j) * (d : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    positivity
  exact (lt_div_iff₀ hden_pos).mpr (by linarith)

/-- Sharp outer-root modulus bound `(1 / 2) * p^(k - j) * d < ‖θ‖^(m - j)` for every outer root
`θ` of `example2Poly`. -/
lemma norm_pow_outer_gt_example2Poly {p ℓ j m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d)
    (hε : ε = 1 ∨ ε = -1) {θ : ℂ}
    (hθ : Polynomial.aeval θ (example2Poly p ℓ j m k d ε) = 0)
    (hgt : (p : ℝ) ^ 2 < ‖θ‖) :
    (1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ) < ‖θ‖ ^ (m - j) := by
  set f := example2Poly p ℓ j m k d ε
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have h1_lt_psq : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
  have h1_lt_θ : 1 < ‖θ‖ := h1_lt_psq.trans hgt
  have hθ_pos : 0 < ‖θ‖ := zero_lt_one.trans h1_lt_θ
  have hdeg : f.natDegree = m := natDegree_example2Poly' hℓ hj hm ε
  have hsum_zero : (∑ i ∈ Finset.range (m + 1), (f.coeff i : ℂ) * θ ^ i) = 0 := by
    have hev : Polynomial.aeval θ f =
        ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i : ℂ) * θ ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      simp [mul_comm]
    rw [hdeg] at hev
    rw [← hev]
    exact hθ
  have hj_mem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hsplit := Finset.add_sum_erase (Finset.range (m + 1))
    (fun i ↦ (f.coeff i : ℂ) * θ ^ i) hj_mem
  have hterm : (f.coeff j : ℂ) * θ ^ j =
      - ∑ i ∈ (Finset.range (m + 1)).erase j, (f.coeff i : ℂ) * θ ^ i := by
    linear_combination hsplit + hsum_zero
  have hnorm_le : (p : ℝ) ^ (k - j) * (d : ℝ) * ‖θ‖ ^ j ≤
      ∑ i ∈ (Finset.range (m + 1)).erase j, |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i := by
    have hnorm_j : ‖(f.coeff j : ℂ) * θ ^ j‖ = (p : ℝ) ^ (k - j) * (d : ℝ) * ‖θ‖ ^ j := by
      rw [norm_mul, norm_pow, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
        coeff_example2Poly'' hℓ hj (by omega)]
      simp only [show j ≠ 0 by omega, ↓reduceIte, show ¬ j < ℓ by omega, show j ≠ ℓ by omega]
      rw [abs_cast_eps_mul_pow_mul' hε]
    rw [← hnorm_j, hterm, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_pow, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hsplit_all : (∑ i ∈ (Finset.range (m + 1)).erase j,
      |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i) =
      (∑ i ∈ Finset.range (ℓ + 1), |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i) + ‖θ‖ ^ m := by
    have hsub1 : Finset.range (ℓ + 1) ⊆ (Finset.range (m + 1)).erase j := fun i hi ↦
      Finset.mem_erase.mpr ⟨by have := Finset.mem_range.mp hi; omega,
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)⟩
    rw [← Finset.sum_sdiff hsub1, add_comm]
    have hm_mem : m ∈ ((Finset.range (m + 1)).erase j) \ Finset.range (ℓ + 1) := by
      simp; omega
    have hsplit_m := Finset.add_sum_erase (((Finset.range (m + 1)).erase j) \ Finset.range (ℓ + 1))
      (fun i ↦ |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i) hm_mem
    have hm_coeff : |((f.coeff m : ℤ) : ℝ)| * ‖θ‖ ^ m = ‖θ‖ ^ m := by
      rw [coeff_example2Poly'' hℓ hj (by omega)]
      simp [show m ≠ 0 by omega, show ¬ m < ℓ by omega, show m ≠ ℓ by omega, show m ≠ j by omega]
    have hzero : (∑ i ∈ (((Finset.range (m + 1)).erase j) \ Finset.range (ℓ + 1)).erase m,
        |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_range] at hi
      rw [coeff_example2Poly'' hℓ hj (by omega)]
      simp [show i ≠ 0 by omega, show ¬ i < ℓ by omega, show i ≠ ℓ by omega, hi.2.1.1, hi.1]
    linarith [hsplit_m, hm_coeff, hzero]
  have hlow_sum : (∑ i ∈ Finset.range (ℓ + 1), |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i) <
      (1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ) * ‖θ‖ ^ j := by
    have hle_j : ∀ i ∈ Finset.range (ℓ + 1),
        |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i ≤ |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ j := fun i hi ↦
      mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1_lt_θ.le (by have := Finset.mem_range.mp hi; omega))
        (abs_nonneg _)
    have hsum1 : (∑ i ∈ Finset.range (ℓ + 1), |((f.coeff i : ℤ) : ℝ)|) <
        (1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ) := by
      have h0_mem : 0 ∈ Finset.range (ℓ + 1) := Finset.mem_range.mpr (by omega)
      have hsplit0 := Finset.add_sum_erase (Finset.range (ℓ + 1))
        (fun i ↦ |((f.coeff i : ℤ) : ℝ)|) h0_mem
      have h0_eq : |((f.coeff 0 : ℤ) : ℝ)| = (p : ℝ) ^ m := by
        rw [coeff_example2Poly'' hℓ hj (by omega)]
        simp [abs_of_nonneg (pow_nonneg hp_pos.le m)]
      have hℓ_mem : ℓ ∈ (Finset.range (ℓ + 1)).erase 0 := by simp; omega
      have hsplitℓ := Finset.add_sum_erase ((Finset.range (ℓ + 1)).erase 0)
        (fun i ↦ |((f.coeff i : ℤ) : ℝ)|) hℓ_mem
      have hℓ_eq : |((f.coeff ℓ : ℤ) : ℝ)| = ((ℓ - 1 : ℕ) : ℝ) := by
        rw [coeff_example2Poly'' hℓ hj (by omega)]
        simp only [show ℓ ≠ 0 by omega, ↓reduceIte, lt_irrefl]
        have h1 : -((ℓ : ℤ) - 1) = -((ℓ - 1 : ℕ) : ℤ) := by omega
        rw [h1, Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast]
      have hmid_nat : (∑ i ∈ ((Finset.range (ℓ + 1)).erase 0).erase ℓ, p ^ (ℓ - i)) < p ^ ℓ := by
        refine sum_pow_injOn_lt' hp2 (fun a ha b hb heq ↦ ?_) (fun i hi ↦ ?_)
        · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_range] at ha hb
          omega
        · simp only [Finset.mem_erase, Finset.mem_range] at hi
          omega
      have hmid_eq : (∑ i ∈ ((Finset.range (ℓ + 1)).erase 0).erase ℓ,
          |((f.coeff i : ℤ) : ℝ)|) =
          ((∑ i ∈ ((Finset.range (ℓ + 1)).erase 0).erase ℓ, p ^ (ℓ - i) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_range] at hi
        rw [coeff_example2Poly'' hℓ hj (by omega)]
        simp only [hi.2.1, ↓reduceIte, show i < ℓ by omega]
        rw [abs_of_nonneg (by positivity)]; push_cast; rfl
      have hmid_lt : (∑ i ∈ ((Finset.range (ℓ + 1)).erase 0).erase ℓ,
          |((f.coeff i : ℤ) : ℝ)|) < (p : ℝ) ^ ℓ := by
        rw [hmid_eq]; exact_mod_cast hmid_nat
      have hℓ_lt : ((ℓ - 1 : ℕ) : ℝ) < (p : ℝ) ^ ℓ := by
        exact_mod_cast (by have := nat_lt_pow_self' hp2 ℓ; omega : ℓ - 1 < p ^ ℓ)
      have hbound_pm : (p : ℝ) ^ m + (p : ℝ) ^ ℓ + (p : ℝ) ^ ℓ < 2 * (p : ℝ) ^ m := by
        have hnat2 : 2 * p ^ ℓ < p ^ m := by
          have h1 : 2 * p ^ ℓ ≤ p * p ^ ℓ := Nat.mul_le_mul_right _ hp2
          have h2 : p * p ^ ℓ = p ^ (ℓ + 1) := (pow_succ' p ℓ).symm
          have h3 : p ^ (ℓ + 1) < p ^ m := Nat.pow_lt_pow_right hp.one_lt (by omega)
          omega
        have h3 : ((2 * p ^ ℓ : ℕ) : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hnat2
        push_cast at h3; linarith
      have hbound_k : 2 * (p : ℝ) ^ m ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ) := by
        have h1 : 4 * p ^ m ≤ p ^ (k - j) := by
          have h4 : 4 ≤ p ^ 4 := by
            have := Nat.pow_le_pow_left hp2 4
            omega
          have hkm : 4 + m ≤ k - j := by omega
          calc 4 * p ^ m ≤ p ^ 4 * p ^ m := Nat.mul_le_mul_right _ h4
            _ = p ^ (4 + m) := (pow_add p 4 m).symm
            _ ≤ p ^ (k - j) := Nat.pow_le_pow_right hp.pos hkm
        have h1r : 4 * (p : ℝ) ^ m ≤ (p : ℝ) ^ (k - j) := by exact_mod_cast h1
        have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have hp_k_pos : 0 ≤ (p : ℝ) ^ (k - j) := by positivity
        nlinarith
      linarith [hsplit0, h0_eq, hsplitℓ, hℓ_eq, hmid_lt, hℓ_lt, hbound_pm, hbound_k]
    calc (∑ i ∈ Finset.range (ℓ + 1), |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ i) ≤
          ∑ i ∈ Finset.range (ℓ + 1), |((f.coeff i : ℤ) : ℝ)| * ‖θ‖ ^ j :=
            Finset.sum_le_sum hle_j
      _ = (∑ i ∈ Finset.range (ℓ + 1), |((f.coeff i : ℤ) : ℝ)|) * ‖θ‖ ^ j := by
            rw [Finset.sum_mul]
      _ < ((1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ)) * ‖θ‖ ^ j :=
            mul_lt_mul_of_pos_right hsum1 (pow_pos hθ_pos j)
  have hmain : (1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ) * ‖θ‖ ^ j < ‖θ‖ ^ m := by
    linarith [hnorm_le, hsplit_all, hlow_sum]
  have hm_eq : ‖θ‖ ^ m = ‖θ‖ ^ (m - j) * ‖θ‖ ^ j := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : j ≤ m)]
  rw [hm_eq] at hmain
  exact lt_of_mul_lt_mul_right hmain (pow_nonneg hθ_pos.le j)

private lemma exists_eq_pow_mul_not_forall_dvd' {p : ℕ} (hp : p.Prime) :
    ∀ {P : ℤ[X]}, P ≠ 0 →
      ∃ (a : ℕ) (Q : ℤ[X]), P = C ((p : ℤ) ^ a) * Q ∧ ¬ ∀ i, (p : ℤ) ∣ Q.coeff i := by
  intro P hP
  induction hn : P.leadingCoeff.natAbs using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    by_cases hall : ∀ i, (p : ℤ) ∣ P.coeff i
    · have hdvd_C : C (p : ℤ) ∣ P := by
        refine ⟨∑ i ∈ P.support, monomial i (P.coeff i / (p : ℤ)), ?_⟩
        ext i
        rw [Polynomial.coeff_C_mul, coeff_finset_sum_loc']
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

private lemma not_forall_dvd_coeff_mul' {p : ℕ} (hp : p.Prime) {A B : ℤ[X]}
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

private lemma comp_C_mul_X_factor' {p ℓ : ℕ} (hp : p.Prime) {F A B H : ℤ[X]}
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
  obtain ⟨a₁, h₁, h₁_eq, h₁_ndvd⟩ := exists_eq_pow_mul_not_forall_dvd' hp (hinj_comp hA)
  obtain ⟨a₂, h₂, h₂_eq, h₂_ndvd⟩ := exists_eq_pow_mul_not_forall_dvd' hp (hinj_comp hB)
  have hprod_eq : C ((p : ℤ) ^ ℓ) * H = C ((p : ℤ) ^ (a₁ + a₂)) * (h₁ * h₂) := by
    rw [← hcomp, hmul, Polynomial.mul_comp, h₁_eq, h₂_eq, pow_add, C_mul]; ring
  have hmul_ndvd : ¬ ∀ i, (p : ℤ) ∣ (h₁ * h₂).coeff i :=
    not_forall_dvd_coeff_mul' hp h₁_ndvd h₂_ndvd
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

private lemma prime_dvd_of_mul_eq_prime_pow_mul_of_lt' {p k d : ℕ} (hp : p.Prime)
    (hpd : ¬ p ∣ d) {x y : ℤ} (hxy : x.natAbs * y.natAbs = p ^ k * d)
    (hx_gt : d < x.natAbs) : (p : ℤ) ∣ x := by
  by_contra hpx
  have hpx_nat : ¬ p ∣ x.natAbs := fun hd ↦ hpx (Int.ofNat_dvd_left.mpr hd)
  have hcop : x.natAbs.Coprime (p ^ k) :=
    (hp.coprime_iff_not_dvd.mpr hpx_nat).symm.pow_right k
  have hdvd : x.natAbs ∣ d := hcop.dvd_of_dvd_mul_left ⟨y.natAbs, hxy.symm⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hpd (h0 ▸ dvd_zero p)
  exact hx_gt.not_ge (Nat.le_of_dvd hd_pos hdvd)

private lemma pow_dvd_of_prime_pow_mul_eq' {p : ℕ} (hp : p.Prime) {a b e d : ℕ}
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

/-- Normalized `H₂` polynomial associated with `example2Poly p ℓ j m k d ε` via
`F₂(p X) = p^ℓ * H₂(X)`. -/
noncomputable def example2ScaledPoly (p ℓ j m k d : ℕ) (ε : ℤ) : ℤ[X] :=
  C ((p : ℤ) ^ (m - ℓ)) + ((∑ i ∈ Finset.Ico 1 ℓ, X ^ i) - C ((ℓ : ℤ) - 1) * X ^ ℓ) +
    C (ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ)) * X ^ j - C ((p : ℤ) ^ (m - ℓ)) * X ^ m

/-- Definitional expansion of `example2ScaledPoly`. -/
lemma example2ScaledPoly_eq (p ℓ j m k d : ℕ) (ε : ℤ) :
    example2ScaledPoly p ℓ j m k d ε =
      C ((p : ℤ) ^ (m - ℓ)) + ((∑ i ∈ Finset.Ico 1 ℓ, X ^ i) - C ((ℓ : ℤ) - 1) * X ^ ℓ) +
        C (ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ)) * X ^ j - C ((p : ℤ) ^ (m - ℓ)) * X ^ m := by
  dsimp [example2ScaledPoly]

lemma example2Poly_comp_C_mul_X {p ℓ j m k d : ℕ} (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m)
    (hk : 2 * (m + ℓ) + j ≤ k) (ε : ℤ) :
    (example2Poly p ℓ j m k d ε).comp (C (p : ℤ) * X) =
      C ((p : ℤ) ^ ℓ) * example2ScaledPoly p ℓ j m k d ε := by
  ext i
  rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul]
  dsimp [example2ScaledPoly]
  simp only [coeff_C, coeff_finset_sum_loc', coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hi0 : i = 0
  · rw [hi0]
    have hsum0 : (∑ x ∈ Finset.Ico 1 ℓ, if (0 : ℕ) = x then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have := (Finset.mem_Ico.mp hx).1; simp [show (0 : ℕ) ≠ x by omega]
    rw [coeff_example2Poly'' hℓ hj (by omega), hsum0]
    simp only [↓reduceIte, show (0 : ℕ) ≠ ℓ by omega, show (0 : ℕ) ≠ j by omega,
      show (0 : ℕ) ≠ m by omega]
    have hpow : (p : ℤ) ^ m = (p : ℤ) ^ ℓ * (p : ℤ) ^ (m - ℓ) := by
      rw [← pow_add, show ℓ + (m - ℓ) = m by omega]
    simp only [pow_zero, mul_one, add_zero, sub_zero]; exact hpow
  · by_cases hiℓ : i < ℓ
    · have hi_mem : i ∈ Finset.Ico 1 ℓ := Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hi0, hiℓ⟩
      have hsum_i : (∑ x ∈ Finset.Ico 1 ℓ, if i = x then (1 : ℤ) else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [hxi.symm]
        · intro hm'; exact absurd hi_mem hm'
      rw [coeff_example2Poly'' hℓ hj (by omega), hsum_i]
      simp only [hi0, ↓reduceIte, hiℓ, show i ≠ ℓ by omega, show i ≠ j by omega,
        show i ≠ m by omega]
      ring_nf
      rw [← pow_add, show ℓ - i + i = ℓ by omega]
    · have hsum0 : (∑ x ∈ Finset.Ico 1 ℓ, if i = x then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have := (Finset.mem_Ico.mp hx).2; simp [show i ≠ x by omega]
      rw [coeff_example2Poly'' hℓ hj (by omega), hsum0]
      simp only [hi0, ↓reduceIte, hiℓ]
      by_cases hi_eq : i = ℓ
      · rw [hi_eq]
        simp [show ℓ ≠ j by omega, show ℓ ≠ m by omega]; ring
      · by_cases hij : i = j
        · rw [hij]
          simp only [show j ≠ ℓ by omega, ↓reduceIte, show j ≠ m by omega, add_zero, sub_zero,
            zero_add]
          have hpow : (p : ℤ) ^ ℓ * (ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ)) =
              (p : ℤ) ^ j * (ε * (p : ℤ) ^ (k - j) * (d : ℤ)) := by
            have hadd : (p : ℤ) ^ ℓ * (p : ℤ) ^ (k - ℓ) = (p : ℤ) ^ j * (p : ℤ) ^ (k - j) := by
              rw [← pow_add, ← pow_add, show ℓ + (k - ℓ) = j + (k - j) by omega]
            linear_combination ε * (d : ℤ) * hadd
          linear_combination -hpow
        · by_cases him : i = m
          · rw [him]
            simp only [show m ≠ ℓ by omega, ↓reduceIte, show m ≠ j by omega, add_zero, sub_zero,
              zero_sub]
            have hpow : (p : ℤ) ^ m = (p : ℤ) ^ ℓ * (p : ℤ) ^ (m - ℓ) := by
              rw [← pow_add, show ℓ + (m - ℓ) = m by omega]
            linear_combination -hpow
          · simp [hi_eq, hij, him]

/-- Structural `p`-adic and Archimedean decomposition of any non-trivial factorization
`example2Poly p ℓ j m k d ε = f₁ * f₂`, with the `0`-constant factor ordered first (`P` has
`|hP(0)| = 1` and `|P(0)| = p^aP`, while `Q` has `|hQ(0)| = p^(m - ℓ)` and
`|Q(0)| = p^(m - aP)`). -/
lemma example2Poly_factor_structure {p ℓ j m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d)
    (hpd : 1 + d ≤ p) (hp_sub : p.Coprime (ℓ - 1)) (hε : ε = 1 ∨ ε = -1)
    {f₁ f₂ : ℤ[X]} (hnu₁ : ¬ IsUnit f₁) (hnu₂ : ¬ IsUnit f₂)
    (hmul : example2Poly p ℓ j m k d ε = f₁ * f₂) :
    ∃ (P Q hP hQ : ℤ[X]) (aP aQ vP vQ δP δQ : ℕ),
      example2Poly p ℓ j m k d ε = P * Q ∧
      0 < P.natDegree ∧ 0 < Q.natDegree ∧
      P.leadingCoeff.natAbs = 1 ∧ Q.leadingCoeff.natAbs = 1 ∧
      1 ≤ aP ∧ 1 ≤ aQ ∧ aP + aQ = ℓ ∧
      aP ≤ P.natDegree ∧ aQ ≤ Q.natDegree ∧
      P.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ aP) * hP ∧
      Q.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ aQ) * hQ ∧
      hP * hQ = example2ScaledPoly p ℓ j m k d ε ∧
      (hP.coeff 0).natAbs = 1 ∧ (hQ.coeff 0).natAbs = p ^ (m - ℓ) ∧
      (P.eval 0).natAbs = p ^ aP ∧ (Q.eval 0).natAbs = p ^ (m - aP) ∧
      (hP.eval 1).natAbs = p ^ vP * δP ∧ (hQ.eval 1).natAbs = p ^ vQ * δQ ∧
      (P.eval (p : ℤ)).natAbs = p ^ (aP + vP) * δP ∧
      (Q.eval (p : ℤ)).natAbs = p ^ (aQ + vQ) * δQ ∧
      vP + vQ = k - ℓ ∧ δP * δQ = d ∧ ¬ p ∣ δP ∧ ¬ p ∣ δQ ∧
      (∀ i, aP < i → (p : ℤ) ∣ hP.coeff i) ∧ (∀ i, aQ < i → (p : ℤ) ∣ hQ.coeff i) ∧
      ¬ (p : ℤ) ∣ hP.coeff aP ∧ ¬ (p : ℤ) ∣ hQ.coeff aQ := by
  set f := example2Poly p ℓ j m k d ε
  have hmul' : f = f₁ * f₂ := hmul
  have hdeg_f : f.natDegree = m := natDegree_example2Poly' hℓ hj hm ε
  have hlc_f : f.leadingCoeff = -1 := by
    rw [Polynomial.leadingCoeff, hdeg_f, coeff_example2Poly'' hℓ hj (by omega)]
    simp [show m ≠ 0 by omega, show ¬ m < ℓ by omega, show m ≠ ℓ by omega, show m ≠ j by omega]
  have hf_prim : f.IsPrimitive := by
    refine fun r ⟨q, hq⟩ ↦ isUnit_of_dvd_unit ⟨q.leadingCoeff, ?_⟩ isUnit_neg_one
    change f = C r * q at hq
    have := congr_arg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc_f] at this
    exact this
  have hnot_pd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd1 (by omega)
  have hroot_sep : ∀ {A : ℤ[X]}, A ∣ f → ∀ θ : ℂ, Polynomial.aeval θ A = 0 →
      ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖ := by
    intro A ⟨B, hB⟩ θ hθA
    have hθf : Polynomial.aeval θ f = 0 := by rw [hB, map_mul, hθA, zero_mul]
    exact norm_lt_or_lt_norm_example2Poly hp hℓ hj hm hk hd1 hε hθf
  have hdist_gt : ∀ {A : ℤ[X]}, A ∣ f → ∀ θ : ℂ, Polynomial.aeval θ A = 0 →
      (d : ℝ) < ‖((p : ℤ) : ℂ) - θ‖ := by
    intro A hAf θ hθA
    have hp_real : ‖((p : ℤ) : ℂ)‖ = (p : ℝ) := by simp
    have hpd_r : (1 : ℝ) + (d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpd
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    rcases hroot_sep hAf θ hθA with hlt | hgt
    · have hinv : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
      have htri := norm_sub_norm_le ((p : ℤ) : ℂ) θ
      linarith
    · have htri := norm_sub_norm_le θ ((p : ℤ) : ℂ)
      rw [norm_sub_rev] at htri
      have hsq : (p : ℝ) ≤ (p : ℝ) ^ 2 - (p : ℝ) := by nlinarith
      linarith
  have hp_dvd_eval0 : ∀ {A : ℤ[X]}, A ∣ f → 0 < A.natDegree → (p : ℤ) ∣ A.eval 0 := by
    intro A hAf hA_deg
    have hev := abs_leadingCoeff_mul_pow_lt_abs_eval hA_deg (x := (p : ℤ))
      (Nat.cast_nonneg d) (hdist_gt hAf)
    rw [abs_intCast_eq_natAbs, abs_intCast_eq_natAbs] at hev
    have hev_nat : A.leadingCoeff.natAbs * d ^ A.natDegree < (A.eval (p : ℤ)).natAbs := by
      exact_mod_cast hev
    have hlc_pos : 1 ≤ A.leadingCoeff.natAbs := Int.natAbs_pos.mpr
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hA_deg))
    have hd_lt : d < (A.eval (p : ℤ)).natAbs := by
      have hpow : d ≤ d ^ A.natDegree := by simpa using Nat.pow_le_pow_right hd1 hA_deg
      calc d ≤ A.leadingCoeff.natAbs * d ^ A.natDegree := by nlinarith
        _ < (A.eval (p : ℤ)).natAbs := hev_nat
    rcases hAf with ⟨B, hB⟩
    have hmul_p : (A.eval (p : ℤ)).natAbs * (B.eval (p : ℤ)).natAbs = p ^ k * d := by
      rw [← Int.natAbs_mul, ← Polynomial.eval_mul, ← hB,
        eval_example2Poly_at_prime (by omega) (by omega), natAbs_eps_mul_pow_mul hε]
    have hp_evalp : (p : ℤ) ∣ A.eval (p : ℤ) :=
      prime_dvd_of_mul_eq_prime_pow_mul_of_lt' hp hnot_pd hmul_p hd_lt
    have hcongr : (p : ℤ) ∣ A.eval (p : ℤ) - A.eval 0 := by
      simpa using A.sub_dvd_eval_sub (p : ℤ) 0
    exact (dvd_sub_right hp_evalp).mp hcongr
  have hdeg₁ : 0 < f₁.natDegree :=
    natDegree_pos_of_isPrimitive_of_not_isUnit' (isPrimitive_of_dvd hf_prim ⟨f₂, hmul⟩) hnu₁
  have hdeg₂ : 0 < f₂.natDegree :=
    natDegree_pos_of_isPrimitive_of_not_isUnit'
      (isPrimitive_of_dvd hf_prim ⟨f₁, by rw [hmul, mul_comm]⟩) hnu₂
  have hne₁ : f₁ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdeg₁
  have hne₂ : f₂ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdeg₂
  have hlc_prod : f₁.leadingCoeff * f₂.leadingCoeff = -1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hmul', hlc_f]
  have hlc₁ : f₁.leadingCoeff.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp
    (isUnit_iff_exists_inv.mpr ⟨-f₂.leadingCoeff, by linear_combination -hlc_prod⟩)
  have hlc₂ : f₂.leadingCoeff.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp
    (isUnit_iff_exists_inv.mpr ⟨-f₁.leadingCoeff, by linear_combination -hlc_prod⟩)
  set H₂ := example2ScaledPoly p ℓ j m k d ε
  have hf_comp : f.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ ℓ) * H₂ :=
    example2Poly_comp_C_mul_X hℓ hj hm hk ε
  have hH₂_c1 : H₂.coeff 1 = 1 := by
    dsimp [H₂, example2ScaledPoly]
    simp only [coeff_C, coeff_finset_sum_loc', coeff_C_mul, coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    have hsum1 : (∑ x ∈ Finset.Ico 1 ℓ, if (1 : ℕ) = x then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro x _ hx1; simp [hx1.symm]
      · intro hmem; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hℓ⟩) hmem
    rw [hsum1]
    simp [show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ ℓ by omega,
      show (1 : ℕ) ≠ j by omega, show (1 : ℕ) ≠ m by omega]
  have hH₂_ndvd : ¬ ∀ i, (p : ℤ) ∣ H₂.coeff i := fun hall ↦ by
    have h1 := hall 1
    rw [hH₂_c1] at h1
    exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
  obtain ⟨a₁, a₂, h₁, h₂, ha_sum, h₁_eq, h₂_eq, hH_eq, h₁_ndvd, h₂_ndvd⟩ :=
    comp_C_mul_X_factor' hp hmul' hne₁ hne₂ hf_comp hH₂_ndvd
  have ha_pos : ∀ {A h : ℤ[X]} {a : ℕ}, A ∣ f → 0 < A.natDegree →
      A.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ a) * h → (¬ ∀ i, (p : ℤ) ∣ h.coeff i) → 1 ≤ a := by
    intro A h a hAf hA_deg hcomp hnd
    by_contra ha0
    have ha_eq0 : a = 0 := by omega
    rw [ha_eq0, pow_zero, map_one, one_mul] at hcomp
    apply hnd
    intro i
    have hci := congr_arg (fun Q : ℤ[X] ↦ Q.coeff i) hcomp
    rw [Polynomial.comp_C_mul_X_coeff] at hci
    rw [← hci]
    rcases eq_or_ne i 0 with rfl | hi0
    · simpa [Polynomial.coeff_zero_eq_eval_zero] using hp_dvd_eval0 hAf hA_deg
    · exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) hi0) _
  have ha₁_pos := ha_pos ⟨f₂, hmul'⟩ hdeg₁ h₁_eq h₁_ndvd
  have ha₂_pos := ha_pos ⟨f₁, by rw [hmul', mul_comm]⟩ hdeg₂ h₂_eq h₂_ndvd
  have hH₂_c0 : H₂.coeff 0 = (p : ℤ) ^ (m - ℓ) := by
    dsimp [H₂, example2ScaledPoly]
    simp only [coeff_C, coeff_finset_sum_loc', coeff_C_mul, coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    have hsum0 : (∑ x ∈ Finset.Ico 1 ℓ, if (0 : ℕ) = x then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have := (Finset.mem_Ico.mp hx).1; simp [show (0 : ℕ) ≠ x by omega]
    rw [hsum0]
    simp [show (0 : ℕ) ≠ ℓ by omega, show (0 : ℕ) ≠ j by omega, show (0 : ℕ) ≠ m by omega]
  have h0_nat : (h₁.coeff 0).natAbs * (h₂.coeff 0).natAbs = p ^ (m - ℓ) := by
    rw [← Int.natAbs_mul, ← Polynomial.mul_coeff_zero, hH_eq, hH₂_c0]; simp
  have hnot_both_dvd : ¬ ((p : ℤ) ∣ h₁.coeff 0 ∧ (p : ℤ) ∣ h₂.coeff 0) := by
    rintro ⟨hp1, hp2⟩
    have hc1_eq : h₁.coeff 0 * h₂.coeff 1 + h₁.coeff 1 * h₂.coeff 0 = 1 := by
      have := congr_arg (fun Q : ℤ[X] ↦ Q.coeff 1) hH_eq
      rw [hH₂_c1, Polynomial.coeff_mul] at this
      have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
      rw [hanti, Finset.sum_pair (by decide)] at this
      exact this
    have hdvd1 : (p : ℤ) ∣ 1 := by
      rw [← hc1_eq]
      exact dvd_add (dvd_mul_of_dvd_left hp1 _) (dvd_mul_of_dvd_right hp2 _)
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hdvd1)
  have build_ordered : ∀ {P Q hP hQ : ℤ[X]} {aP aQ : ℕ},
      f = P * Q → 0 < P.natDegree → 0 < Q.natDegree →
      P.leadingCoeff.natAbs = 1 → Q.leadingCoeff.natAbs = 1 →
      1 ≤ aP → 1 ≤ aQ → aP + aQ = ℓ →
      P.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ aP) * hP →
      Q.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ aQ) * hQ →
      hP * hQ = H₂ →
      ¬ (p : ℤ) ∣ hP.coeff 0 →
      ∃ (P' Q' hP' hQ' : ℤ[X]) (aP' aQ' vP' vQ' δP' δQ' : ℕ),
        example2Poly p ℓ j m k d ε = P' * Q' ∧
        0 < P'.natDegree ∧ 0 < Q'.natDegree ∧
        P'.leadingCoeff.natAbs = 1 ∧ Q'.leadingCoeff.natAbs = 1 ∧
        1 ≤ aP' ∧ 1 ≤ aQ' ∧ aP' + aQ' = ℓ ∧
        aP' ≤ P'.natDegree ∧ aQ' ≤ Q'.natDegree ∧
        P'.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ aP') * hP' ∧
        Q'.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ aQ') * hQ' ∧
        hP' * hQ' = H₂ ∧
        (hP'.coeff 0).natAbs = 1 ∧ (hQ'.coeff 0).natAbs = p ^ (m - ℓ) ∧
        (P'.eval 0).natAbs = p ^ aP' ∧ (Q'.eval 0).natAbs = p ^ (m - aP') ∧
        (hP'.eval 1).natAbs = p ^ vP' * δP' ∧ (hQ'.eval 1).natAbs = p ^ vQ' * δQ' ∧
        (P'.eval (p : ℤ)).natAbs = p ^ (aP' + vP') * δP' ∧
        (Q'.eval (p : ℤ)).natAbs = p ^ (aQ' + vQ') * δQ' ∧
        vP' + vQ' = k - ℓ ∧ δP' * δQ' = d ∧ ¬ p ∣ δP' ∧ ¬ p ∣ δQ' ∧
        (∀ i, aP' < i → (p : ℤ) ∣ hP'.coeff i) ∧
        (∀ i, aQ' < i → (p : ℤ) ∣ hQ'.coeff i) ∧
        ¬ (p : ℤ) ∣ hP'.coeff aP' ∧ ¬ (p : ℤ) ∣ hQ'.coeff aQ' := by
    intro P Q hP hQ aP aQ hPQ hP_deg hQ_deg hPlc hQlc haP haQ haPQ
      hP_comp hQ_comp hPQ_H hnd_hP0
    have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have h0_PQ : (hP.coeff 0).natAbs * (hQ.coeff 0).natAbs = p ^ (m - ℓ) := by
      rw [← Int.natAbs_mul, ← Polynomial.mul_coeff_zero, hPQ_H, hH₂_c0]; simp
    have hnd_nat : ¬ p ∣ (hP.coeff 0).natAbs := fun h ↦ hnd_hP0 (Int.ofNat_dvd_left.mpr h)
    have hcop : (hP.coeff 0).natAbs.Coprime (p ^ (m - ℓ)) :=
      (hp.coprime_iff_not_dvd.mpr hnd_nat).symm.pow_right (m - ℓ)
    have hhP0 : (hP.coeff 0).natAbs = 1 :=
      Nat.eq_one_of_dvd_one
        (hcop.dvd_of_dvd_mul_left ⟨(hQ.coeff 0).natAbs, by rw [mul_one, h0_PQ]⟩)
    have hhQ0 : (hQ.coeff 0).natAbs = p ^ (m - ℓ) := by simpa [hhP0] using h0_PQ
    have hP0_abs : (P.eval 0).natAbs = p ^ aP := by
      have hev := congr_arg (fun A : ℤ[X] ↦ A.eval 0) hP_comp
      simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, mul_zero] at hev
      rw [hev, Int.natAbs_mul, ← Polynomial.coeff_zero_eq_eval_zero, hhP0,
        Int.natAbs_pow, Int.natAbs_natCast, mul_one]
    have hQ0_abs : (Q.eval 0).natAbs = p ^ (m - aP) := by
      have hev := congr_arg (fun A : ℤ[X] ↦ A.eval 0) hQ_comp
      simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, mul_zero] at hev
      rw [hev, Int.natAbs_mul, ← Polynomial.coeff_zero_eq_eval_zero, hhQ0,
        Int.natAbs_pow, Int.natAbs_natCast, ← pow_add,
        show aQ + (m - ℓ) = m - aP by omega]
    have hp_eval_PQ : (P.eval (p : ℤ)).natAbs * (Q.eval (p : ℤ)).natAbs = p ^ k * d := by
      rw [← Int.natAbs_mul, ← Polynomial.eval_mul, ← hPQ,
        eval_example2Poly_at_prime (by omega) (by omega), natAbs_eps_mul_pow_mul hε]
    have hevP1 : P.eval (p : ℤ) = (p : ℤ) ^ aP * hP.eval 1 := by
      have hev := congr_arg (fun A : ℤ[X] ↦ A.eval 1) hP_comp
      simpa using hev
    have hevQ1 : Q.eval (p : ℤ) = (p : ℤ) ^ aQ * hQ.eval 1 := by
      have hev := congr_arg (fun A : ℤ[X] ↦ A.eval 1) hQ_comp
      simpa using hev
    have hh1_mul : (hP.eval 1).natAbs * (hQ.eval 1).natAbs = p ^ (k - ℓ) * d := by
      have h1 : p ^ ℓ * ((hP.eval 1).natAbs * (hQ.eval 1).natAbs) = p ^ ℓ * (p ^ (k - ℓ) * d) := by
        calc p ^ ℓ * ((hP.eval 1).natAbs * (hQ.eval 1).natAbs) =
              (p ^ aP * (hP.eval 1).natAbs) * (p ^ aQ * (hQ.eval 1).natAbs) := by
                rw [← haPQ, pow_add]; ring
          _ = (P.eval (p : ℤ)).natAbs * (Q.eval (p : ℤ)).natAbs := by
                rw [hevP1, hevQ1, Int.natAbs_mul, Int.natAbs_mul,
                  Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
          _ = p ^ k * d := hp_eval_PQ
          _ = p ^ ℓ * (p ^ (k - ℓ) * d) := by
                rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
      exact mul_left_cancel₀ (pow_ne_zero ℓ hp.ne_zero) h1
    obtain ⟨vP, vQ, δP, δQ, hv_sum, hδ_mul, hhP1, hhQ1, hδP, hδQ⟩ :=
      pow_dvd_of_prime_pow_mul_eq' hp hnot_pd hh1_mul
    have hPp_abs : (P.eval (p : ℤ)).natAbs = p ^ (aP + vP) * δP := by
      rw [hevP1, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, hhP1, pow_add, mul_assoc]
    have hQp_abs : (Q.eval (p : ℤ)).natAbs = p ^ (aQ + vQ) * δQ := by
      rw [hevQ1, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, hhQ1, pow_add, mul_assoc]
    have hcoeff_gt : ∀ {A h : ℤ[X]} {a : ℕ},
        A.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ a) * h →
        ∀ i, a < i → h.coeff i = (p : ℤ) ^ (i - a) * A.coeff i := by
      intro A h a hcomp i hi
      have hci := congr_arg (fun B : ℤ[X] ↦ B.coeff i) hcomp
      rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul,
        show (p : ℤ) ^ i = (p : ℤ) ^ a * (p : ℤ) ^ (i - a) by
          rw [← pow_add, Nat.add_sub_cancel' hi.le]] at hci
      have hci' : (p : ℤ) ^ a * h.coeff i = (p : ℤ) ^ a * ((p : ℤ) ^ (i - a) * A.coeff i) := by
        linear_combination -hci
      exact mul_left_cancel₀ (pow_ne_zero a hp_ne) hci'
    have hP_gt : ∀ i, aP < i → (p : ℤ) ∣ hP.coeff i := fun i hi ↦ by
      rw [hcoeff_gt hP_comp i hi]
      exact dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) _
    have hQ_gt : ∀ i, aQ < i → (p : ℤ) ∣ hQ.coeff i := fun i hi ↦ by
      rw [hcoeff_gt hQ_comp i hi]
      exact dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) _
    have hH₂_cℓ : H₂.coeff ℓ = -((ℓ : ℤ) - 1) := by
      dsimp [H₂, example2ScaledPoly]
      simp only [coeff_C, coeff_finset_sum_loc', coeff_C_mul, coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      have hsum0 : (∑ x ∈ Finset.Ico 1 ℓ, if ℓ = x then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have := (Finset.mem_Ico.mp hx).2
          simp [show ℓ ≠ x by omega]
      rw [hsum0]
      simp [show ℓ ≠ 0 by omega, show ℓ ≠ j by omega, show ℓ ≠ m by omega]
    have hH₂_mod : ¬ (p : ℤ) ∣ hP.coeff aP * hQ.coeff aQ := by
      intro hdvd
      have hℓ_eq : H₂.coeff ℓ = ∑ ij ∈ Finset.antidiagonal ℓ, hP.coeff ij.1 * hQ.coeff ij.2 := by
        rw [← hPQ_H, Polynomial.coeff_mul]
      have hmem : (aP, aQ) ∈ Finset.antidiagonal ℓ := Finset.mem_antidiagonal.mpr haPQ
      have hsplit := Finset.add_sum_erase (Finset.antidiagonal ℓ)
        (fun ij ↦ hP.coeff ij.1 * hQ.coeff ij.2) hmem
      have hrest : (p : ℤ) ∣ ∑ ij ∈ (Finset.antidiagonal ℓ).erase (aP, aQ),
          hP.coeff ij.1 * hQ.coeff ij.2 := by
        refine Finset.dvd_sum fun ij hij ↦ ?_
        obtain ⟨hne, hanti⟩ := Finset.mem_erase.mp hij
        have hsum := Finset.mem_antidiagonal.mp hanti
        by_cases hi1 : aP < ij.1
        · exact dvd_mul_of_dvd_left (hP_gt ij.1 hi1) _
        · have hj2 : aQ < ij.2 := by
            by_contra hle
            exact hne (Prod.ext (by omega) (by omega))
          exact dvd_mul_of_dvd_right (hQ_gt ij.2 hj2) _
      have hp_dvd_ℓ : (p : ℤ) ∣ H₂.coeff ℓ := by
        rw [hℓ_eq, ← hsplit]; exact dvd_add hdvd hrest
      rw [hH₂_cℓ, dvd_neg] at hp_dvd_ℓ
      have h1 : (ℓ : ℤ) - 1 = ((ℓ - 1 : ℕ) : ℤ) := by omega
      rw [h1, Int.natCast_dvd_natCast] at hp_dvd_ℓ
      exact hp.not_dvd_one (hp_sub ▸ Nat.dvd_gcd (dvd_refl p) hp_dvd_ℓ)
    have hnd_Pa : ¬ (p : ℤ) ∣ hP.coeff aP := fun h ↦ hH₂_mod (dvd_mul_of_dvd_left h _)
    have hnd_Qa : ¬ (p : ℤ) ∣ hQ.coeff aQ := fun h ↦ hH₂_mod (dvd_mul_of_dvd_right h _)
    have haP_deg : aP ≤ P.natDegree := by
      have hca : P.coeff aP ≠ 0 := by
        have hci := congr_arg (fun B : ℤ[X] ↦ B.coeff aP) hP_comp
        rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul] at hci
        intro h0
        rw [h0, zero_mul] at hci
        have hh0 : hP.coeff aP = 0 :=
          (mul_eq_zero.mp hci.symm).resolve_left (pow_ne_zero aP hp_ne)
        exact hnd_Pa (hh0 ▸ dvd_zero _)
      exact Polynomial.le_natDegree_of_ne_zero hca
    have haQ_deg : aQ ≤ Q.natDegree := by
      have hca : Q.coeff aQ ≠ 0 := by
        have hci := congr_arg (fun B : ℤ[X] ↦ B.coeff aQ) hQ_comp
        rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul] at hci
        intro h0
        rw [h0, zero_mul] at hci
        have hh0 : hQ.coeff aQ = 0 :=
          (mul_eq_zero.mp hci.symm).resolve_left (pow_ne_zero aQ hp_ne)
        exact hnd_Qa (hh0 ▸ dvd_zero _)
      exact Polynomial.le_natDegree_of_ne_zero hca
    exact ⟨P, Q, hP, hQ, aP, aQ, vP, vQ, δP, δQ, hPQ, hP_deg, hQ_deg, hPlc, hQlc,
      haP, haQ, haPQ, haP_deg, haQ_deg, hP_comp, hQ_comp, hPQ_H, hhP0, hhQ0,
      hP0_abs, hQ0_abs, hhP1, hhQ1, hPp_abs, hQp_abs, hv_sum, hδ_mul, hδP, hδQ,
      hP_gt, hQ_gt, hnd_Pa, hnd_Qa⟩
  by_cases hp1 : (p : ℤ) ∣ h₁.coeff 0
  · have hp2 : ¬ (p : ℤ) ∣ h₂.coeff 0 := fun h ↦ hnot_both_dvd ⟨hp1, h⟩
    exact build_ordered (by rw [hmul', mul_comm]) hdeg₂ hdeg₁ hlc₂ hlc₁ ha₂_pos ha₁_pos
      (by omega) h₂_eq h₁_eq (by rw [mul_comm, hH_eq]) hp2
  · exact build_ordered hmul' hdeg₁ hdeg₂ hlc₁ hlc₂ ha₁_pos ha₂_pos ha_sum
      h₁_eq h₂_eq hH_eq hp1

private lemma two_mul_sum_range_eq : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, i = n * (n - 1)
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, mul_add, two_mul_sum_range_eq n]
      rcases n with _ | n <;> simp; ring

lemma eval_one_derivative_H2 {p ℓ j m k d : ℕ} (hℓ : 2 ≤ ℓ) (ε : ℤ) :
    (example2ScaledPoly p ℓ j m k d ε).derivative.eval 1 =
      -((ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) +
        ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ) * (j : ℤ) -
        (p : ℤ) ^ (m - ℓ) * (m : ℤ) := by
  have hsum_der : (∑ x ∈ Finset.Ico 1 ℓ, ((X : ℤ[X]) ^ x).derivative).eval 1 =
      ∑ i ∈ Finset.Ico 1 ℓ, (i : ℤ) := by
    change (Polynomial.evalRingHom (1 : ℤ))
        (∑ x ∈ Finset.Ico 1 ℓ, ((X : ℤ[X]) ^ x).derivative) =
      ∑ i ∈ Finset.Ico 1 ℓ, (i : ℤ)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.derivative_X_pow]
  have hsum_tri : (∑ i ∈ Finset.Ico 1 ℓ, (i : ℤ)) - ((ℓ : ℤ) - 1) * (ℓ : ℤ) =
      -((ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) := by
    have h0_mem : 0 ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
    have h_ico : Finset.Ico 1 ℓ = (Finset.range ℓ).erase 0 := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_erase, Finset.mem_range]; omega
    have hsum_ico : (∑ i ∈ Finset.Ico 1 ℓ, (i : ℤ)) = ∑ i ∈ Finset.range ℓ, (i : ℤ) := by
      have hsplit := Finset.add_sum_erase (Finset.range ℓ) (fun i : ℕ ↦ (i : ℤ)) h0_mem
      rw [h_ico, ← hsplit]; simp
    have h1 : ∑ i ∈ Finset.range ℓ, i = ℓ * (ℓ - 1) / 2 := Finset.sum_range_id ℓ
    have h2_sum : 2 * ∑ i ∈ Finset.range ℓ, i = ℓ * (ℓ - 1) := two_mul_sum_range_eq ℓ
    have heven : 2 ∣ ℓ * (ℓ - 1) := ⟨∑ i ∈ Finset.range ℓ, i, h2_sum.symm⟩
    have hmul_nat : 2 * (ℓ * (ℓ - 1) / 2) = ℓ * (ℓ - 1) := Nat.mul_div_cancel' heven
    have hsum_z : (∑ i ∈ Finset.range ℓ, (i : ℤ)) = ((ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) := by
      have hc := congr_arg ((↑) : ℕ → ℤ) h1
      simpa only [Nat.cast_sum] using hc
    have hmul_z : ((2 * (ℓ * (ℓ - 1) / 2) : ℕ) : ℤ) = ((ℓ * (ℓ - 1) : ℕ) : ℤ) :=
      congr_arg ((↑) : ℕ → ℤ) hmul_nat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ)] at hmul_z
    rw [hsum_ico, hsum_z]
    have h2' : ((2 : ℕ) : ℤ) = 2 := rfl
    have h1' : ((1 : ℕ) : ℤ) = 1 := rfl
    rw [h2', h1'] at hmul_z
    linarith
  conv_lhs =>
    dsimp [example2ScaledPoly]
    rw [derivative_sub, derivative_add, derivative_add, derivative_sub, derivative_C,
      derivative_sum, derivative_C_mul, derivative_X_pow, derivative_C_mul, derivative_X_pow,
      derivative_C_mul, derivative_X_pow]
    rw [eval_sub, eval_add, eval_add, eval_sub, eval_zero, hsum_der]
    simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, zero_add]
    rw [hsum_tri]

lemma coeff_P_ell_ex2_comp_X_add_one {ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (ht1 : 1 ≤ t) :
    ((t : ℤ) + 1) *
      (((∑ i ∈ Finset.Ico 1 ℓ, (X : ℤ[X]) ^ i) - C ((ℓ : ℤ) - 1) * X ^ ℓ).comp (X + 1)).coeff t =
      (1 - (t : ℤ) * (ℓ : ℤ)) * (ℓ.choose t : ℤ) := by
  set P₁ : ℤ[X] := (∑ i ∈ Finset.range ℓ, (X : ℤ[X]) ^ i) - C (ℓ : ℤ) * X ^ ℓ
  set P₂ : ℤ[X] := (∑ i ∈ Finset.Ico 1 ℓ, (X : ℤ[X]) ^ i) - C ((ℓ : ℤ) - 1) * X ^ ℓ
  have hP₂_eq : P₂ = P₁ + X ^ ℓ - 1 := by
    dsimp [P₁, P₂]
    have h0_mem : 0 ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
    have hsplit := Finset.add_sum_erase (Finset.range ℓ) (fun i : ℕ ↦ (X : ℤ[X]) ^ i) h0_mem
    have h_ico : Finset.Ico 1 ℓ = (Finset.range ℓ).erase 0 := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_erase, Finset.mem_range]; omega
    rw [h_ico, ← hsplit]
    simp [sub_mul]
    ring
  have hcomp_eq : (P₂.comp (X + 1)).coeff t =
      (P₁.comp (X + 1)).coeff t + ((X + 1 : ℤ[X]) ^ ℓ).coeff t := by
    rw [hP₂_eq, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_pow_comp,
      Polynomial.one_comp, Polynomial.coeff_sub, Polynomial.coeff_add]
    have h1t : (1 : ℤ[X]).coeff t = 0 := by
      rw [← C_1, Polynomial.coeff_C]; simp [show t ≠ 0 by omega]
    rw [h1t, sub_zero]
  have hpow_coeff : ((X + 1 : ℤ[X]) ^ ℓ).coeff t = (ℓ.choose t : ℤ) := by
    rw [add_pow]
    simp only [one_pow, mul_one, coeff_finset_sum_loc']
    trans ∑ x ∈ Finset.range (ℓ + 1), (if x = t then (ℓ.choose x : ℤ) else 0)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← C_eq_natCast, mul_comm (X ^ x), coeff_C_mul, coeff_X_pow]
      simp [eq_comm]
    · by_cases htℓ : t ≤ ℓ
      · rw [Finset.sum_ite_eq' (Finset.range (ℓ + 1)) t (fun x ↦ (ℓ.choose x : ℤ))]
        simp [Nat.lt_succ_of_le htℓ]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, Finset.sum_eq_zero]
        intro x hx; rw [Finset.mem_range] at hx; split_ifs <;> omega
  rw [hcomp_eq, coeff_P_ell_comp_X_add_one ℓ t ht1, hpow_coeff]
  have h1 : (t + 1) * (ℓ + 1).choose (t + 1) = (ℓ + 1) * ℓ.choose t := by
    rw [mul_comm, ← Nat.add_one_mul_choose_eq]
  have h1z : ((t : ℤ) + 1) * (((ℓ + 1).choose (t + 1) : ℕ) : ℤ) =
      ((ℓ : ℤ) + 1) * (ℓ.choose t : ℤ) := by exact_mod_cast h1
  calc ((t : ℤ) + 1) * (-(t : ℤ) * (((ℓ + 1).choose (t + 1) : ℕ) : ℤ) + (ℓ.choose t : ℤ)) =
        -(t : ℤ) * (((t : ℤ) + 1) * (((ℓ + 1).choose (t + 1) : ℕ) : ℤ)) +
          ((t : ℤ) + 1) * (ℓ.choose t : ℤ) := by ring
    _ = -(t : ℤ) * (((ℓ : ℤ) + 1) * (ℓ.choose t : ℤ)) +
          ((t : ℤ) + 1) * (ℓ.choose t : ℤ) := by rw [h1z]
    _ = (1 - (t : ℤ) * (ℓ : ℤ)) * (ℓ.choose t : ℤ) := by ring

lemma pow_sub_dvd_ex2_coeff {p ℓ t : ℕ} (hp : p.Prime) (hℓ : 2 ≤ ℓ) (ht1 : 1 ≤ t) :
    (p : ℤ) ^ (padicValNat p ℓ - padicValNat p (t * (t + 1))) ∣
      (((∑ i ∈ Finset.Ico 1 ℓ, (X : ℤ[X]) ^ i) -
        C ((ℓ : ℤ) - 1) * X ^ ℓ).comp (X + 1)).coeff t := by
  have : Fact p.Prime := ⟨hp⟩
  set c := (((∑ i ∈ Finset.Ico 1 ℓ, (X : ℤ[X]) ^ i) - C ((ℓ : ℤ) - 1) * X ^ ℓ).comp
    (X + 1)).coeff t
  set A := padicValNat p ℓ
  set v := padicValNat p (t * (t + 1))
  by_cases hvA : A ≤ v
  · rw [Nat.sub_eq_zero_of_le hvA, pow_zero]; exact one_dvd _
  have hmul_id : ((t : ℤ) + 1) * c = (1 - (t : ℤ) * (ℓ : ℤ)) * (ℓ.choose t : ℤ) :=
    coeff_P_ell_ex2_comp_X_add_one hℓ ht1
  have hnat_choose : t * ℓ.choose t = ℓ * (ℓ - 1).choose (t - 1) := by
    have h1 : ((t - 1) + 1) * ((ℓ - 1) + 1).choose ((t - 1) + 1) =
        ((ℓ - 1) + 1) * (ℓ - 1).choose (t - 1) := by
      rw [mul_comm, ← Nat.add_one_mul_choose_eq]
    rwa [Nat.sub_add_cancel ht1, Nat.sub_add_cancel (by omega : 1 ≤ ℓ)] at h1
  have hz_mul : ((t * (t + 1) : ℕ) : ℤ) * c =
      (1 - (t : ℤ) * (ℓ : ℤ)) * (ℓ : ℤ) * (((ℓ - 1).choose (t - 1) : ℕ) : ℤ) := by
    calc ((t * (t + 1) : ℕ) : ℤ) * c = (t : ℤ) * (((t : ℤ) + 1) * c) := by push_cast; ring
      _ = (t : ℤ) * ((1 - (t : ℤ) * (ℓ : ℤ)) * (ℓ.choose t : ℤ)) := by rw [hmul_id]
      _ = (1 - (t : ℤ) * (ℓ : ℤ)) * ((t * ℓ.choose t : ℕ) : ℤ) := by push_cast; ring
      _ = (1 - (t : ℤ) * (ℓ : ℤ)) * ((ℓ * (ℓ - 1).choose (t - 1) : ℕ) : ℤ) := by rw [hnat_choose]
      _ = (1 - (t : ℤ) * (ℓ : ℤ)) * (ℓ : ℤ) * (((ℓ - 1).choose (t - 1) : ℕ) : ℤ) := by
            push_cast; ring
  have hA_eq : A = multiplicity p ℓ := Nat.padicValNat_def
  have hv_eq : v = multiplicity p (t * (t + 1)) := Nat.padicValNat_def
  have hpA_nat : p ^ A ∣ ℓ := hA_eq ▸ pow_multiplicity_dvd p ℓ
  have hpA_int : (p : ℤ) ^ A ∣ (ℓ : ℤ) := by exact_mod_cast hpA_nat
  have hdvd_lhs : (p : ℤ) ^ A ∣ ((t * (t + 1) : ℕ) : ℤ) * c := by
    rw [hz_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpA_int _) _
  have hv_dvd : p ^ v ∣ t * (t + 1) := hv_eq ▸ pow_multiplicity_dvd p (t * (t + 1))
  have hndvd_q : ¬ p ∣ (t * (t + 1)) / p ^ v := by
    intro h
    have hpow_succ : p ^ (v + 1) ∣ t * (t + 1) := by
      rcases h with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      calc t * (t + 1) = p ^ v * ((t * (t + 1)) / p ^ v) := (Nat.mul_div_cancel' hv_dvd).symm
        _ = p ^ v * (p * r) := by rw [hr]
        _ = p ^ (v + 1) * r := by rw [pow_succ, mul_assoc]
    have hle := (multiplicity_dvd_iff_le (by positivity : t * (t + 1) ≠ 0)).mp hpow_succ
    rw [← hv_eq] at hle
    omega
  have hcop : IsCoprime ((p : ℤ) ^ (A - v)) (((t * (t + 1)) / p ^ v : ℕ) : ℤ) :=
    ((hp.coprime_iff_not_dvd.mpr hndvd_q).pow_left (A - v)).isCoprime
  have hdvd_mul : (p : ℤ) ^ (A - v) ∣ (((t * (t + 1)) / p ^ v : ℕ) : ℤ) * c := by
    have hpow_eq : (p : ℤ) ^ A = (p : ℤ) ^ v * (p : ℤ) ^ (A - v) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have heq_mul : ((t * (t + 1) : ℕ) : ℤ) * c =
        (p : ℤ) ^ v * ((((t * (t + 1)) / p ^ v : ℕ) : ℤ) * c) := by
      have hdiv_z : ((t * (t + 1) : ℕ) : ℤ) = (p : ℤ) ^ v * (((t * (t + 1)) / p ^ v : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hv_dvd).symm
      rw [hdiv_z, mul_assoc]
    rw [hpow_eq, heq_mul] at hdvd_lhs
    exact (mul_dvd_mul_iff_left (pow_ne_zero v (Int.natCast_ne_zero.mpr hp.ne_zero))).mp hdvd_lhs
  exact hcop.dvd_of_dvd_mul_left hdvd_mul

end Papers.arxiv_2309_08502
