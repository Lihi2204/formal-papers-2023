module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinjie Gao, Haibin Kan, Yuan Li, Jiahua Xu,
   Qichun Wang, "Trace Monomial Boolean Functions with Large High-Order Nonlinearities",
   arXiv:2309.11229 (v1), https://arxiv.org/abs/2309.11229. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2309_11229.InverseFunction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Four

/-!
# Counterexamples Documenting Source Discrepancies in `arXiv:2309.11229v1`

This module formalizes compiling finite-field counterexamples on canonical `GaloisField 2 n`
carriers for the mathematical discrepancies in `arXiv:2309.11229v1`:

1. **`Proposition \ref{equivalent}` (`main.tex:590-596`) & `Lemma \ref{lem:PQR}` (`main.tex:1071`,
   `1099`)**: `counterexample_prop_equivalent_galoisField_two_three` (`GaloisField 2 3`) and
   `counterexample_lem_PQR_unscaled_galoisField_two_six` (`GaloisField 2 6`).
2. **`Theorem \ref{Weil's Theorem}` (`main.tex:818-824`)**:
   `counterexample_weil_typo_galoisField_two_two` (`GaloisField 2 2`).
3. **`Theorem \ref{dim4_odd}` (`main.tex:1272-1288`) & `Corollary \ref{cor_tr15}`
   (`main.tex:1358-1386`)**: `counterexample_dim4_odd_galoisField_two_five` (`GaloisField 2 5`,
   missing $n \ge 6$) and `counterexample_cor_tr15_even_six_galoisField_two_six`
   (`GaloisField 2 6`, even $n = 6$ count of $\mathrm{nl}(D_{ab} D_a f) = 0$).
4. **`Lemma \ref{nonliearity_derivative}` (`main.tex:1469-1474`)**:
   `counterexample_nonlinearity_derivative_galoisField_two_nine` (`GaloisField 2 9`, $r = 4$,
   pairwise distinct nonzero directions that are $\mathbb{F}_2$-dependent).
5. **`Theorem \ref{finv_nlr_lowerbound}` (`main.tex:1817`) & `Lemma \ref{l_r_bound}`
   (`main.tex:1781-1786`)**: `counterexample_finv_explicit_r_one_galoisField_two_six`
   (`GaloisField 2 6`, $r = 1$) and `counterexample_l_r_bound_r_two` ($r = 2, n = 8$).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2309_11229

section Counterexamples

private lemma charP_two_gf (n : ℕ) : CharP (GaloisField 2 n) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 n)).injective 2

private lemma natCard_gf (n : ℕ) [NeZero n] : Nat.card (GaloisField 2 n) = 2 ^ n :=
  GaloisField.card 2 n (Nat.ne_of_gt (NeZero.pos n))

private lemma absTrace_one_eq_finrank {F : Type*} [Field F] [Algebra (ZMod 2) F] :
    absTrace F 1 = (Module.finrank (ZMod 2) F : ZMod 2) := by
  rw [absTrace_def, show (1 : F) = algebraMap (ZMod 2) F 1 from (map_one _).symm,
    Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]

private lemma add_pow_two_gf {F : Type*} [CommRing F] [CharP F 2] (x y : F) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  simpa using add_pow_char x y 2

private lemma add_pow_four_gf {F : Type*} [CommRing F] [CharP F 2] (x y : F) :
    (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  simpa using add_pow_char_pow x y 2 2

private lemma add_pow_eight_gf {F : Type*} [CommRing F] [CharP F 2] (x y : F) :
    (x + y) ^ 8 = x ^ 8 + y ^ 8 := by
  simpa using add_pow_char_pow x y 2 3

private lemma binaryWeight_three : binaryWeight 3 = 2 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, binaryWeight_two_mul_add_one,
    show (1 : ℕ) = 2 * 0 + 1 by rfl, binaryWeight_two_mul_add_one, binaryWeight_zero]

private lemma binaryWeight_five : binaryWeight 5 = 2 := by
  rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, binaryWeight_two_mul_add_one,
    show (2 : ℕ) = 2 * 1 by rfl, binaryWeight_two_mul,
    show (1 : ℕ) = 2 * 0 + 1 by rfl, binaryWeight_two_mul_add_one, binaryWeight_zero]

private lemma linearKernel_eq_univ_of_mem_rmCodeOver_one {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {g : F → ZMod 2} (hg : g ∈ rmCodeOver F 1) :
    linearKernel F g = Set.univ := by
  ext y
  simp only [Set.mem_univ, iff_true, mem_linearKernel_iff_deriv_eq_const]
  intro z
  have h1 : deriv z (deriv y g) ∈ rmCodeOver F (-1) := by
    have := deriv_mem_rmCodeOver (deriv_mem_rmCodeOver hg y) z
    simpa using this
  rw [rmCodeOver_neg_one, Submodule.mem_bot] at h1
  have h0 := congrFun h1 0
  rw [deriv_apply, zero_add, Pi.zero_apply] at h0
  exact (CharTwo.add_eq_zero.mp h0).symm

private lemma pow_f4_sum_15 {F : Type*} [CommRing F] [CharP F 2] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (c : F) :
    c ^ 15 + (c + 1) ^ 15 + (c + ω) ^ 15 + (c + (ω + 1)) ^ 15 =
      c ^ 12 + c ^ 9 + c ^ 6 + c ^ 3 + 1 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hω2 : ω ^ 2 = ω + 1 := CharTwo.add_eq_zero.mp (by linear_combination hω)
  have hω3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = ω * ω ^ 2 := by ring
      _ = ω * (ω + 1) := by rw [hω2]
      _ = (ω ^ 2 + ω + 1) + 1 := by linear_combination -(CharTwo.add_self_eq_zero (1 : F))
      _ = 1 := by rw [hω, zero_add]
  have hω4 : ω ^ 4 = ω := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, hω3, one_mul]
  have hω1_4 : (ω + 1) ^ 4 = ω + 1 := by
    rw [add_pow_four_gf, one_pow, hω4]
  have hω1_3 : (ω + 1) ^ 3 = 1 := by
    rw [← hω2, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hω3, one_pow]
  have hexp : ∀ u : F, u ^ 4 = u →
      (c + u) ^ 15 = c ^ 15 + (c ^ 5 + (c ^ 4 + c) * c ^ 10 + (c ^ 8 + c ^ 2)) * u +
        (c ^ 5 * (c ^ 8 + c ^ 2) + (c ^ 4 + c) + c ^ 10) * u ^ 2 +
        ((c ^ 4 + c) * (c ^ 8 + c ^ 2) + 1) * u ^ 3 := fun u hu4 ↦ by
    have hu8 : u ^ 8 = u ^ 2 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hu4]
    have h1 : (c + u) * (c + u) ^ 4 = c ^ 5 + (c ^ 4 + c) * u + u ^ 2 := by
      rw [add_pow_four_gf, hu4]; ring
    have h2' : (c + u) ^ 2 * (c + u) ^ 8 = c ^ 10 + (c ^ 8 + c ^ 2) * u ^ 2 + u := by
      rw [add_pow_two_gf, add_pow_eight_gf, hu8]
      calc (c ^ 2 + u ^ 2) * (c ^ 8 + u ^ 2)
          = c ^ 10 + (c ^ 8 + c ^ 2) * u ^ 2 + u ^ 4 := by ring
        _ = c ^ 10 + (c ^ 8 + c ^ 2) * u ^ 2 + u := by rw [hu4]
    calc (c + u) ^ 15 = ((c + u) * (c + u) ^ 4) * ((c + u) ^ 2 * (c + u) ^ 8) := by ring
      _ = (c ^ 5 + (c ^ 4 + c) * u + u ^ 2) * (c ^ 10 + (c ^ 8 + c ^ 2) * u ^ 2 + u) := by
          rw [h1, h2']
      _ = c ^ 15 + (c ^ 5 + (c ^ 4 + c) * c ^ 10) * u +
            (c ^ 5 * (c ^ 8 + c ^ 2) + (c ^ 4 + c) + c ^ 10) * u ^ 2 +
            ((c ^ 4 + c) * (c ^ 8 + c ^ 2) + 1) * u ^ 3 + (c ^ 8 + c ^ 2) * u ^ 4 := by ring
      _ = _ := by rw [hu4]; ring
  rw [show c ^ 15 = (c + 0) ^ 15 by rw [add_zero], hexp 0 (zero_pow (by decide)),
    hexp 1 (one_pow 4), hexp ω hω4, hexp (ω + 1) hω1_4]
  have hsum_u : (0 : F) + 1 + ω + (ω + 1) = 0 := by
    linear_combination (1 + ω) * h2
  have hsum_u2 : (0 : F) ^ 2 + 1 ^ 2 + ω ^ 2 + (ω + 1) ^ 2 = 0 := by
    rw [zero_pow two_ne_zero, one_pow, add_pow_two_gf ω 1, one_pow]
    linear_combination (1 + ω ^ 2) * h2
  have hsum_u3 : (0 : F) ^ 3 + 1 ^ 3 + ω ^ 3 + (ω + 1) ^ 3 = 1 := by
    rw [zero_pow (by decide), one_pow, hω3, hω1_3]
    linear_combination h2
  have hcoeff3 : (c ^ 4 + c) * (c ^ 8 + c ^ 2) + 1 = c ^ 12 + c ^ 9 + c ^ 6 + c ^ 3 + 1 := by ring
  set A := c ^ 5 + (c ^ 4 + c) * c ^ 10 + (c ^ 8 + c ^ 2)
  set B := c ^ 5 * (c ^ 8 + c ^ 2) + (c ^ 4 + c) + c ^ 10
  set C := (c ^ 4 + c) * (c ^ 8 + c ^ 2) + 1
  calc (c ^ 15 + A * 0 + B * 0 ^ 2 + C * 0 ^ 3) +
        (c ^ 15 + A * 1 + B * 1 ^ 2 + C * 1 ^ 3) +
        (c ^ 15 + A * ω + B * ω ^ 2 + C * ω ^ 3) +
        (c ^ 15 + A * (ω + 1) + B * (ω + 1) ^ 2 + C * (ω + 1) ^ 3)
      = 4 * c ^ 15 + A * (0 + 1 + ω + (ω + 1)) + B * (0 ^ 2 + 1 ^ 2 + ω ^ 2 + (ω + 1) ^ 2) +
          C * (0 ^ 3 + 1 ^ 3 + ω ^ 3 + (ω + 1) ^ 3) := by ring
    _ = 2 * (2 * c ^ 15) + C * 1 := by rw [hsum_u, hsum_u2, hsum_u3]; ring
    _ = c ^ 12 + c ^ 9 + c ^ 6 + c ^ 3 + 1 := by rw [h2, zero_mul, zero_add, mul_one, hcoeff3]

/-- **Counterexample 1a (`Proposition \ref{equivalent}`, `main.tex:590-596`)**: on
$F = \mathbb{F}_8$ (`GaloisField 2 3`), there exist a quadratic Boolean function
$f : F \to \mathbb{F}_2$ and $a \in F^\times$ such that $\mathcal{E}_f \ne \mathcal{E}_{f(ax)}$. -/
theorem counterexample_prop_equivalent_galoisField_two_three :
    let F := GaloisField 2 3
    let _ : Fintype F := Fintype.ofFinite F
    ∃ (f : F → ZMod 2) (a : F), IsQuadraticFunction F f ∧ a ≠ 0 ∧
      linearKernel F f ≠ linearKernel F (fun x ↦ f (a * x)) := by
  intro F _
  have _ : CharP F 2 := charP_two_gf 3
  have hfin : Module.finrank (ZMod 2) F = 3 := GaloisField.finrank 2 (by decide)
  have hcard8 : Fintype.card F = 8 := by
    rw [← Nat.card_eq_fintype_card, natCard_gf 3]
    rfl
  have hex_a : ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
    classical
    have hlt : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
      have hle : ({0, 1} : Finset F).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      rw [Finset.card_univ, hcard8]
      omega
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha.1, ha.2⟩
  obtain ⟨a, ha0, ha1⟩ := hex_a
  let f : F → ZMod 2 := fun x ↦ absTrace F (x ^ 3)
  have hq : IsQuadraticFunction F f := by
    rw [isQuadraticFunction_iff]
    simpa [f, binaryWeight_three] using absTrace_mul_pow_mem_rmCodeOver (1 : F) 3
  have hodd : Odd (Module.finrank (ZMod 2) F) := by rw [hfin]; exact ⟨1, rfl⟩
  have h1_mem : (1 : F) ∈ linearKernel F f := by
    rw [mem_linearKernel_iff]
    right
    intro x
    simp only [deriv_apply, f]
    have hexp : (x + 1) ^ 3 = x ^ 3 + x ^ 2 + x + 1 := by
      rw [show (x + 1) ^ 3 = (x + 1) * (x + 1) ^ 2 by ring, add_pow_two_gf x 1, one_pow]
      ring
    rw [hexp, ← absTrace_add,
      show x ^ 3 + (x ^ 3 + x ^ 2 + x + 1) = (x ^ 2 + x) + 1 by
        have h2 : x ^ 3 + x ^ 3 = 0 := CharTwo.add_self_eq_zero _
        linear_combination h2,
      absTrace_add, absTrace_add, absTrace_sq, CharTwo.add_self_eq_zero, zero_add,
      absTrace_one_eq_finrank, hfin]
    decide
  have ha_not_mem : a ∉ linearKernel F f := by
    intro ha_mem
    have hpol0 : ∀ x : F, polarMap f x a = 0 :=
      mem_linearKernel_iff_polarMap_eq_zero.mp ha_mem
    have hcalc : ∀ x : F, polarMap f x a = absTrace F (x ^ 2 * (a + a ^ 4)) := fun x ↦ by
      rw [polarMap_apply]
      simp only [f, zero_pow (by decide : 3 ≠ 0), absTrace_zero, zero_add, ← absTrace_add]
      have hring : x ^ 3 + a ^ 3 + (x + a) ^ 3 = x ^ 2 * a + x * a ^ 2 := by
        have hx2 := CharTwo.add_self_eq_zero (x ^ 3)
        have ha2 := CharTwo.add_self_eq_zero (a ^ 3)
        have hxa2 := CharTwo.add_self_eq_zero (x ^ 2 * a)
        have hxaa2 := CharTwo.add_self_eq_zero (x * a ^ 2)
        linear_combination hx2 + ha2 + hxa2 + hxaa2
      rw [hring, absTrace_add, ← absTrace_sq (F := F) (x * a ^ 2), mul_pow, ← pow_mul,
        ← absTrace_add, ← mul_add]
    have ha4 : a + a ^ 4 ≠ 0 := by
      intro h0
      have hcube : a ^ 3 = 1 := by
        have hfac : a * (a ^ 3 + 1) = 0 := by linear_combination h0
        exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left ha0)
      exact ha1 ((pow_three_bijective_of_odd_finrank hodd).1 (by simpa using hcube))
    obtain ⟨u, hu⟩ : ∃ u : F, absTrace F u ≠ 0 := by
      obtain ⟨u, hu⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := F) 1
      exact ⟨u, by rw [absTrace_def, hu]; decide⟩
    let y : F := u * (a + a ^ 4)⁻¹
    let x : F := y ^ 4
    have hx2 : x ^ 2 = y := by
      dsimp only [x]
      rw [← pow_mul, show 4 * 2 = Fintype.card F by rw [hcard8], FiniteField.pow_card]
    have hp := hpol0 x
    rw [hcalc x, hx2] at hp
    dsimp only [y] at hp
    rw [mul_assoc, inv_mul_cancel₀ ha4, mul_one] at hp
    exact hu hp
  refine ⟨f, a, hq, ha0, fun heq ↦ ?_⟩
  have h1_scaled : (1 : F) ∈ linearKernel F (fun x ↦ f (a * x)) := heq ▸ h1_mem
  have ha_in : a * 1 ∈ linearKernel F f := (linearKernel_comp_mul_left f ha0).mp h1_scaled
  rw [mul_one] at ha_in
  exact ha_not_mem ha_in

/-- **Counterexample 1b (`Lemma \ref{lem:PQR}`, `main.tex:1071`, `1099`)**: on $F = \mathbb{F}_{64}$
(`GaloisField 2 6`) with $f(x) = \mathrm{tr}_6(x^{15})$, there exist $a \in F^\times$ and
$b \in F \setminus \{0, 1\}$ such that $1 \in \mathcal{E}_{(D_{ab} D_a f)(a\,\cdot)}$ (the root set
of $P(x, a, b) = 0$), whereas $1 \notin \mathcal{E}_{D_{ab} D_a f}$ (instead
$a \in \mathcal{E}_{D_{ab} D_a f}$). -/
theorem counterexample_lem_PQR_unscaled_galoisField_two_six :
    let F := GaloisField 2 6
    let f : F → ZMod 2 := fun x ↦ absTrace F (x ^ 15)
    ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      (1 : F) ∈ linearKernel F (fun x ↦ deriv (a * b) (deriv a f) (a * x)) ∧
      (1 : F) ∉ linearKernel F (deriv (a * b) (deriv a f)) := by
  intro F f
  let _ : Fintype F := Fintype.ofFinite F
  have _ : CharP F 2 := charP_two_gf 6
  have hfin : Module.finrank (ZMod 2) F = 6 := GaloisField.finrank 2 (by decide)
  have hcard64 : Fintype.card F = 64 := by
    rw [← Nat.card_eq_fintype_card, natCard_gf 6]
    rfl
  obtain ⟨ω, hω⟩ : ∃ ω : F, ω ^ 2 + ω + 1 = 0 := by
    set F4 := IntermediateField.frobeniusPow (ZMod 2) F 2
    have hdvd : 2 ∣ Module.finrank (ZMod 2) F := by rw [hfin]; decide
    have hc4 : Nat.card F4 = 4 := by
      have hc := IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod 2) (L := F) hdvd
      rwa [Nat.card_zmod] at hc
    let _ : Fintype F4 := Fintype.ofFinite F4
    obtain ⟨ω₀, hω₀⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hc4
    exact ⟨ω₀.1, by exact_mod_cast hω₀⟩
  have hω0 : ω ≠ 0 := by rintro rfl; norm_num at hω
  have hω1 : ω ≠ 1 := by
    rintro rfl
    have h1 : (1 : F) + 1 + 1 = 0 := by simpa using hω
    rw [CharTwo.add_self_eq_zero, zero_add] at h1
    exact one_ne_zero h1
  have hω2 : ω ^ 2 = ω + 1 := CharTwo.add_eq_zero.mp (by linear_combination hω)
  have hex_a : ∃ a : F, a ≠ 0 ∧ absTrace F (a ^ 3) ≠ 0 := by
    classical
    have hwt := hammingWeight_absTrace_pow_ge (F := F) (d := 3) (by decide) ⟨1, rfl⟩
    rw [hfin] at hwt
    norm_num at hwt
    have hpos : 0 < hammingWeight (fun x : F ↦ absTrace F (x ^ 3)) := by omega
    rw [hammingWeight_apply, Finset.card_pos] at hpos
    obtain ⟨a, ha⟩ := hpos
    have htr : absTrace F (a ^ 3) ≠ 0 := (Finset.mem_filter.mp ha).2
    refine ⟨a, ?_, htr⟩
    rintro rfl
    simp at htr
  obtain ⟨a, ha0, htr_a3⟩ := hex_a
  refine ⟨a, ω, ha0, hω0, hω1, ?_, ?_⟩
  · rw [linearKernel_comp_mul_left _ ha0, mul_one, mem_linearKernel_iff]
    left
    intro x
    rw [deriv_comm a (a * ω), deriv_self]
    simp [deriv_apply]
  · intro h1_mem
    have hpol0 : polarMap (deriv (a * ω) (deriv a f)) ω 1 = 0 :=
      mem_linearKernel_iff_polarMap_eq_zero.mp h1_mem ω
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
    have haω_eq : a * ω + a = a * ω ^ 2 := by rw [hω2]; ring
    have hsum16 :
        ((0 : F) ^ 15 + (1 : F) ^ 15 + ω ^ 15 + (ω + 1) ^ 15) +
        (a ^ 15 + (a + 1) ^ 15 + (a + ω) ^ 15 + (a + (ω + 1)) ^ 15) +
        ((a * ω) ^ 15 + (a * ω + 1) ^ 15 + (a * ω + ω) ^ 15 + (a * ω + (ω + 1)) ^ 15) +
        ((a * ω ^ 2) ^ 15 + (a * ω ^ 2 + 1) ^ 15 + (a * ω ^ 2 + ω) ^ 15 +
          (a * ω ^ 2 + (ω + 1)) ^ 15) =
          a ^ 3 + a ^ 6 + a ^ 9 + a ^ 12 := by
      have h0 := pow_f4_sum_15 hω (0 : F)
      simp only [zero_add] at h0
      rw [h0, pow_f4_sum_15 hω a, pow_f4_sum_15 hω (a * ω), pow_f4_sum_15 hω (a * ω ^ 2)]
      have hpow_c : ∀ k : ℕ, (a * ω) ^ (3 * k) = a ^ (3 * k) ∧
          (a * ω ^ 2) ^ (3 * k) = a ^ (3 * k) := fun k ↦ by
        rw [mul_pow, mul_pow, pow_mul ω 3 k, hω3, one_pow, mul_one,
          ← pow_mul ω 2 (3 * k), mul_comm 2 (3 * k), pow_mul ω (3 * k) 2,
          pow_mul ω 3 k, hω3, one_pow, one_pow, mul_one]
        exact ⟨rfl, rfl⟩
      have h3 := hpow_c 1; have h6 := hpow_c 2; have h9 := hpow_c 3; have h12 := hpow_c 4
      norm_num at h3 h6 h9 h12
      rw [zero_pow (by decide : 12 ≠ 0), zero_pow (by decide : 9 ≠ 0),
        zero_pow (by decide : 6 ≠ 0), zero_pow (by decide : 3 ≠ 0), h3.1, h3.2, h6.1, h6.2,
        h9.1, h9.2, h12.1, h12.2]
      calc (0 + 0 + 0 + 0 + 1) + (a ^ 12 + a ^ 9 + a ^ 6 + a ^ 3 + 1) +
            (a ^ 12 + a ^ 9 + a ^ 6 + a ^ 3 + 1) + (a ^ 12 + a ^ 9 + a ^ 6 + a ^ 3 + 1)
          = 2 * (a ^ 12 + a ^ 9 + a ^ 6 + a ^ 3 + 2) + (a ^ 3 + a ^ 6 + a ^ 9 + a ^ 12) := by
            ring
        _ = a ^ 3 + a ^ 6 + a ^ 9 + a ^ 12 := by rw [h2, zero_mul, zero_add]
    have hpart : ∀ x : F, deriv (a * ω) (deriv a f) x =
        absTrace F (x ^ 15 + (x + a) ^ 15 + (x + a * ω) ^ 15 + (x + a * ω ^ 2) ^ 15) :=
      fun x ↦ by
        simp only [deriv_apply, f, ← absTrace_add, add_assoc, haω_eq]
    have hpol_eq : polarMap (deriv (a * ω) (deriv a f)) ω 1 =
        absTrace F (a ^ 3 + a ^ 6 + a ^ 9 + a ^ 12) := by
      rw [polarMap_apply, hpart 0, hpart ω, hpart 1, hpart (ω + 1),
        ← absTrace_add, ← absTrace_add, ← absTrace_add, ← hsum16]
      congr 1
      simp only [zero_add]
      rw [add_comm ω a, add_comm ω (a * ω), add_comm ω (a * ω ^ 2),
        add_comm (1 : F) a, add_comm (1 : F) (a * ω), add_comm (1 : F) (a * ω ^ 2),
        add_comm (ω + 1) a, add_comm (ω + 1) (a * ω), add_comm (ω + 1) (a * ω ^ 2)]
      abel
    rw [hpol_eq] at hpol0
    have htr6 : absTrace F (a ^ 6) = absTrace F (a ^ 3) := by
      rw [show a ^ 6 = (a ^ 3) ^ 2 by ring, absTrace_sq]
    have htr12 : absTrace F (a ^ 12) = absTrace F (a ^ 3) := by
      rw [show a ^ 12 = (a ^ 6) ^ 2 by ring, absTrace_sq, htr6]
    have htr9 : absTrace F (a ^ 9) = 0 := by
      set F8 := IntermediateField.frobeniusPow (ZMod 2) F 3
      have hmem8 : a ^ 9 ∈ F8 := by
        rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]
        have ha64 : a ^ 64 = a := by
          rw [← hcard64]
          exact FiniteField.pow_card a
        calc (a ^ 9) ^ 2 ^ 3 = a ^ 72 := by ring
          _ = a ^ 64 * a ^ 8 := by ring
          _ = a * a ^ 8 := by rw [ha64]
          _ = a ^ 9 := by ring
      have hfin_F8 : Module.finrank (ZMod 2) F8 = 3 :=
        IntermediateField.finrank_frobeniusPow_of_dvd (K := ZMod 2) (L := F)
          (by rw [hfin]; decide : 3 ∣ Module.finrank (ZMod 2) F)
      have hrel_fin : Module.finrank F8 F = 2 := by
        have hm := Module.finrank_mul_finrank (ZMod 2) F8 F
        rw [hfin_F8, hfin] at hm
        omega
      rw [absTrace_def, ← Algebra.trace_trace (R := ZMod 2) (S := F8) (T := F)]
      have halg : a ^ 9 = algebraMap F8 F ⟨a ^ 9, hmem8⟩ := rfl
      rw [halg, Algebra.trace_algebraMap, hrel_fin, map_nsmul]
      exact (by decide : ∀ z : ZMod 2, 2 • z = 0) _
    rw [absTrace_add, absTrace_add, absTrace_add, htr6, htr12, htr9,
      CharTwo.add_self_eq_zero, add_zero, zero_add] at hpol0
    exact htr_a3 hpol0


/-- **Counterexample 2 (`Theorem \ref{Weil's Theorem}`, `main.tex:818-824`)**: on
$F = \mathbb{F}_4$ (`GaloisField 2 2`, $n = 2$, $q = 4$) with $f(X) = X^3$ ($d = 3 \ge 1$,
$\gcd(3, 4) = 1$) and the nontrivial additive character $\psi = \mathrm{traceAddChar}\;2\;F$,
$\|\sum_{x \in F} \psi(f(x))\| = 4 > (n - 1) \sqrt{q} = (2 - 1) \sqrt{4} = 2$. -/
theorem counterexample_weil_typo_galoisField_two_two :
    let F := GaloisField 2 2
    let _ : Fintype F := Fintype.ofFinite F
    let _ : CharP F 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let f : F[X] := X ^ 3
    let ψ : AddChar F ℂ := FiniteField.traceAddChar 2 F
    1 ≤ f.natDegree ∧ Nat.Coprime f.natDegree (Fintype.card F) ∧ ψ ≠ 1 ∧
      ‖∑ x : F, (ψ (f.eval x) : ℂ)‖ >
        ((Module.finrank (ZMod 2) F - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  intro F _ _ _ f ψ
  have hfin : Module.finrank (ZMod 2) F = 2 := GaloisField.finrank 2 (by decide)
  have hcard : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card, natCard_gf 2]
    rfl
  have hdeg : f.natDegree = 3 := natDegree_X_pow 3
  refine ⟨by omega, by rw [hdeg, hcard]; decide, FiniteField.traceAddChar_ne_one 2 F, ?_⟩
  have heval1 : ∀ x : F, (ψ (f.eval x) : ℂ) = 1 := by
    intro x
    have hx3 : x ^ 3 = 0 ∨ x ^ 3 = 1 := by
      by_cases hx0 : x = 0
      · exact Or.inl (by simp [hx0])
      · right
        have hp := FiniteField.pow_card_sub_one_eq_one x hx0
        rwa [hcard] at hp
    simp only [f, eval_X_pow]
    rcases hx3 with h0 | h1
    · rw [h0, AddChar.map_zero_eq_one]
    · rw [h1]
      have htr1 : Algebra.trace (ZMod 2) F 1 = 0 := by
        rw [show (1 : F) = algebraMap (ZMod 2) F 1 from (map_one _).symm,
          Algebra.trace_algebraMap, nsmul_eq_mul, mul_one, hfin]
        decide
      have hchar := ExponentialSum.traceAddChar_pow_val_mul 2 (k := F) (1 : ZMod 2) 1 (1 : F)
      rw [ZMod.val_one, one_mul, pow_one, one_mul, Nat.cast_one, one_mul, htr1,
        AddChar.map_zero_eq_one] at hchar
      exact hchar
  simp_rw [heval1]
  rw [Finset.sum_const, Finset.card_univ, hcard, hfin]
  simp only [nsmul_eq_mul, mul_one, Nat.cast_ofNat, Complex.norm_ofNat]
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- **Counterexample 3a (`Theorem \ref{dim4_odd}`, `main.tex:1272-1288` &
`Corollary \ref{cor_tr15}`, `main.tex:1358-1386`)**: without the hypothesis $n \ge 6$ (present in
`Lemma \ref{number_roots}` and `Theorem \ref{theorem_3}`), at odd $n = 5$ on
$F = \mathbb{F}_{32}$ (`GaloisField 2 5`) with
$f(x) = \mathrm{tr}_5(x^{15})$ and $a = 1 \in F^\times$, cyclotomic-coset cancellation modulo
$x^{32} = x$ reduces $D_1 f(x)$ to $1 + \mathrm{tr}_5(x^3 + x^5) \in \mathrm{RM}(2, 5)$. Hence
every second derivative $D_{ab} D_a f$ is affine, giving $\dim(\mathcal{E}_{D_{ab} D_a f}) = 5$
and $\mathrm{nl}(D_{ab} D_a f) = 0$ for all $32$ elements $b \in F$, exceeding
$13 \cdot 2^{5-4} - 12 = 14$. -/
theorem counterexample_dim4_odd_galoisField_two_five :
    let F := GaloisField 2 5
    let _ : Fintype F := Fintype.ofFinite F
    let _ : DecidableEq F := Classical.decEq F
    let f : F → ZMod 2 := fun x ↦ absTrace F (x ^ 15)
    Odd (Module.finrank (ZMod 2) F) ∧
      ∃ (a : F), a ≠ 0 ∧
        (∀ b : F, ∃ hq : IsQuadraticFunction F (deriv (a * b) (deriv a f)),
          Module.finrank (ZMod 2) (linearKernelSubmodule hq) = 5 ∧
          firstNonlinearity F (deriv (a * b) (deriv a f)) = 0) ∧
        #(Finset.univ.filter fun b : F ↦
            linearKernel F (deriv (a * b) (deriv a f)) = Set.univ) = 32 ∧
        (32 : ℕ) > 13 * 2 ^ (Module.finrank (ZMod 2) F - 4) - 12 := by
  intro F _ _ f
  have _ : CharP F 2 := charP_two_gf 5
  have hfin : Module.finrank (ZMod 2) F = 5 := GaloisField.finrank 2 (by decide)
  have hcard32 : Fintype.card F = 32 := by
    rw [← Nat.card_eq_fintype_card, natCard_gf 5]
    rfl
  have hderiv1_eq : deriv (1 : F) f =
      fun x : F ↦ 1 + absTrace F (x ^ 3) + absTrace F (x ^ 5) := by
    ext x
    simp only [deriv_apply, f]
    have hexp_prod : (x + 1) ^ 15 =
        (x + 1) * (x ^ 2 + 1) * (x ^ 4 + 1) * (x ^ 8 + 1) := by
      rw [show (x + 1) ^ 15 = (x + 1) * (x + 1) ^ 2 * (x + 1) ^ 4 * (x + 1) ^ 8 by ring,
        add_pow_two_gf x 1, add_pow_four_gf x 1, add_pow_eight_gf x 1]
      simp only [one_pow]
    have hexp : x ^ 15 + (x + 1) ^ 15 =
        1 + (x + x ^ 2 + x ^ 4 + x ^ 8) + (x ^ 3 + x ^ 6 + x ^ 12) +
          (x ^ 5 + x ^ 9 + x ^ 10) + (x ^ 7 + x ^ 14) + (x ^ 11 + x ^ 13) := by
      rw [hexp_prod,
        show (x + 1) * (x ^ 2 + 1) * (x ^ 4 + 1) * (x ^ 8 + 1) =
          x ^ 15 + (1 + (x + x ^ 2 + x ^ 4 + x ^ 8) + (x ^ 3 + x ^ 6 + x ^ 12) +
            (x ^ 5 + x ^ 9 + x ^ 10) + (x ^ 7 + x ^ 14) + (x ^ 11 + x ^ 13)) by ring,
        ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [← absTrace_add, hexp]
    have hx32 : x ^ 32 = x := by
      rw [← hcard32]
      exact FiniteField.pow_card x
    have hx44 : (x ^ 11) ^ 4 = x ^ 13 := by
      calc (x ^ 11) ^ 4 = x ^ 32 * x ^ 12 := by ring
        _ = x * x ^ 12 := by rw [hx32]
        _ = x ^ 13 := by ring
    have hx36 : (x ^ 9) ^ 4 = x ^ 5 := by
      calc (x ^ 9) ^ 4 = x ^ 32 * x ^ 4 := by ring
        _ = x * x ^ 4 := by rw [hx32]
        _ = x ^ 5 := by ring
    have htr1 : absTrace F 1 = 1 := by
      rw [absTrace_one_eq_finrank, hfin]
      decide
    have htr2 : absTrace F (x ^ 2) = absTrace F x := absTrace_sq x
    have htr4 : absTrace F (x ^ 4) = absTrace F x := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, absTrace_sq, htr2]
    have htr8 : absTrace F (x ^ 8) = absTrace F x := by
      rw [show x ^ 8 = (x ^ 4) ^ 2 by ring, absTrace_sq, htr4]
    have htr_1248 : absTrace F (x + x ^ 2 + x ^ 4 + x ^ 8) = 0 := by
      rw [absTrace_add, absTrace_add, absTrace_add, htr2, htr4, htr8]
      exact (by decide : ∀ u : ZMod 2, u + u + u + u = 0) _
    have htr6 : absTrace F (x ^ 6) = absTrace F (x ^ 3) := by
      rw [show x ^ 6 = (x ^ 3) ^ 2 by ring, absTrace_sq]
    have htr12 : absTrace F (x ^ 12) = absTrace F (x ^ 3) := by
      rw [show x ^ 12 = (x ^ 6) ^ 2 by ring, absTrace_sq, htr6]
    have htr_3612 : absTrace F (x ^ 3 + x ^ 6 + x ^ 12) = absTrace F (x ^ 3) := by
      rw [absTrace_add, absTrace_add, htr6, htr12]
      exact (by decide : ∀ u : ZMod 2, u + u + u = u) _
    have htr9 : absTrace F (x ^ 9) = absTrace F (x ^ 5) := by
      rw [← hx36, show (x ^ 9) ^ 4 = ((x ^ 9) ^ 2) ^ 2 by ring, absTrace_sq, absTrace_sq]
    have htr10 : absTrace F (x ^ 10) = absTrace F (x ^ 5) := by
      rw [show x ^ 10 = (x ^ 5) ^ 2 by ring, absTrace_sq]
    have htr_5910 : absTrace F (x ^ 5 + x ^ 9 + x ^ 10) = absTrace F (x ^ 5) := by
      rw [absTrace_add, absTrace_add, htr9, htr10]
      exact (by decide : ∀ u : ZMod 2, u + u + u = u) _
    have htr_714 : absTrace F (x ^ 7 + x ^ 14) = 0 := by
      rw [absTrace_add, show x ^ 14 = (x ^ 7) ^ 2 by ring, absTrace_sq,
        CharTwo.add_self_eq_zero]
    have htr_1113 : absTrace F (x ^ 11 + x ^ 13) = 0 := by
      rw [absTrace_add, ← hx44, show (x ^ 11) ^ 4 = ((x ^ 11) ^ 2) ^ 2 by ring,
        absTrace_sq, absTrace_sq, CharTwo.add_self_eq_zero]
    simp only [absTrace_add, htr1, htr_1248, htr_3612, htr_5910, htr_714, htr_1113, add_zero]
  have hdeg2 : deriv (1 : F) f ∈ rmCodeOver F 2 := by
    rw [hderiv1_eq]
    have hconst : (fun _ : F ↦ (1 : ZMod 2)) ∈ rmCodeOver F 2 :=
      const_mem_rmCodeOver F (by decide : 0 ≤ (2 : ℤ)) 1
    have h3 : (fun x : F ↦ absTrace F (x ^ 3)) ∈ rmCodeOver F 2 := by
      simpa [binaryWeight_three] using absTrace_mul_pow_mem_rmCodeOver (1 : F) 3
    have h5 : (fun x : F ↦ absTrace F (x ^ 5)) ∈ rmCodeOver F 2 := by
      simpa [binaryWeight_five] using absTrace_mul_pow_mem_rmCodeOver (1 : F) 5
    exact add_mem (add_mem hconst h3) h5
  have hdeg1_all : ∀ b : F, deriv (1 * b) (deriv (1 : F) f) ∈ rmCodeOver F 1 := fun b ↦ by
    simpa using deriv_mem_rmCodeOver hdeg2 (1 * b)
  refine ⟨by rw [hfin]; exact ⟨2, rfl⟩, 1, one_ne_zero, ?_, ?_, by rw [hfin]; decide⟩
  · intro b
    have hdeg1 := hdeg1_all b
    have hq : IsQuadraticFunction F (deriv (1 * b) (deriv (1 : F) f)) := by
      rw [isQuadraticFunction_iff]
      exact rmCodeOver_mono F (by decide : (1 : ℤ) ≤ 2) hdeg1
    refine ⟨hq, ?_, ?_⟩
    · have htop : linearKernelSubmodule hq = ⊤ := by
        rw [eq_top_iff]
        intro y _
        rw [mem_linearKernelSubmodule_iff, linearKernel_eq_univ_of_mem_rmCodeOver_one hdeg1]
        trivial
      rw [htop, finrank_top, hfin]
    · exact Nat.le_zero.mp ((nonlinearityOrder_le_hammingDist hdeg1).trans_eq (hammingDist_self _))
  · have hfilt : (Finset.univ.filter fun b : F ↦
        linearKernel F (deriv (1 * b) (deriv (1 : F) f)) = Set.univ) = Finset.univ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact linearKernel_eq_univ_of_mem_rmCodeOver_one (hdeg1_all b)
    rw [hfilt, Finset.card_univ, hcard32]

private lemma absTrace_gf6_eq_zero_of_pow_eight {x : GaloisField 2 6} (hx : x ^ 8 = x) :
    absTrace (GaloisField 2 6) x = 0 := by
  let F8 := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 6) = 6 := GaloisField.finrank 2 (by decide)
  have hmem8 : x ∈ F8 := by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]
    simpa using hx
  have hfin_F8 : Module.finrank (ZMod 2) F8 = 3 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := ZMod 2) (L := GaloisField 2 6)
      (by rw [hfin]; decide : 3 ∣ Module.finrank (ZMod 2) (GaloisField 2 6))
  have hrel_fin : Module.finrank F8 (GaloisField 2 6) = 2 := by
    have hm := Module.finrank_mul_finrank (ZMod 2) F8 (GaloisField 2 6)
    rw [hfin_F8, hfin] at hm
    omega
  rw [absTrace_def,
    ← Algebra.trace_trace (R := ZMod 2) (S := F8) (T := GaloisField 2 6)]
  have halg : x = algebraMap F8 (GaloisField 2 6) ⟨x, hmem8⟩ := rfl
  rw [halg, Algebra.trace_algebraMap, hrel_fin, map_nsmul]
  exact (by decide : ∀ z : ZMod 2, 2 • z = 0) _

private lemma exists_gf6_cube_add_self_add_one :
    ∃ u : GaloisField 2 6, u ≠ 0 ∧ u ≠ 1 ∧ u ^ 8 = u ∧ u ^ 3 + u + 1 = 0 := by
  set F := GaloisField 2 6
  have _ : CharP F 2 := charP_two_gf 6
  have hfin : Module.finrank (ZMod 2) F = 6 := GaloisField.finrank 2 (by decide)
  set F8 := IntermediateField.frobeniusPow (ZMod 2) F 3
  have hdvd : 3 ∣ Module.finrank (ZMod 2) F := by rw [hfin]; decide
  have hc8 : Nat.card F8 = 8 := by
    have hc := IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod 2) (L := F) hdvd
    rwa [Nat.card_zmod] at hc
  let _ : Fintype F8 := Fintype.ofFinite F8
  have hex : ∃ v : F8, v ≠ 0 ∧ v ≠ 1 := by
    classical
    have hlt : ({0, 1} : Finset F8).card < (Finset.univ : Finset F8).card := by
      have hle : ({0, 1} : Finset F8).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hc8]
      omega
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact ⟨v, hv.1, hv.2⟩
  obtain ⟨v₀, hv0, hv1⟩ := hex
  set v : F := v₀.1
  have hv0' : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hv1' : v ≠ 1 := fun h ↦ hv1 (Subtype.ext h)
  have hv8 : v ^ 8 = v := by
    have hv_mem := (IntermediateField.mem_frobeniusPow (K := ZMod 2) (L := F) (d := 3)).mp v₀.2
    rw [Nat.card_zmod] at hv_mem
    simpa using hv_mem
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hfac : v * (v + 1) * (v ^ 3 + v + 1) * (v ^ 3 + v ^ 2 + 1) = 0 := by
    have hp1 : (v ^ 3 + v + 1) * (v ^ 3 + v ^ 2 + 1) =
        v ^ 6 + v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v + 1 := by
      calc (v ^ 3 + v + 1) * (v ^ 3 + v ^ 2 + 1)
          = (v ^ 6 + v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v + 1) + 2 * v ^ 3 := by ring
        _ = v ^ 6 + v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v + 1 := by rw [h2, zero_mul, add_zero]
    have hp2 : (v + 1) * (v ^ 6 + v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v + 1) = v ^ 7 + 1 := by
      calc (v + 1) * (v ^ 6 + v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v + 1)
          = (v ^ 7 + 1) + 2 * (v ^ 6 + v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v) := by ring
        _ = v ^ 7 + 1 := by rw [h2, zero_mul, add_zero]
    calc v * (v + 1) * (v ^ 3 + v + 1) * (v ^ 3 + v ^ 2 + 1)
        = v * ((v + 1) * ((v ^ 3 + v + 1) * (v ^ 3 + v ^ 2 + 1))) := by ring
      _ = v * (v ^ 7 + 1) := by rw [hp1, hp2]
      _ = v ^ 8 + v := by ring
      _ = 0 := by rw [hv8, CharTwo.add_self_eq_zero]
  have hv1_ne : v + 1 ≠ 0 := fun h ↦ hv1' (CharTwo.add_eq_zero.mp h)
  rcases mul_eq_zero.mp hfac with h123 | h4
  · have h3 : v ^ 3 + v + 1 = 0 :=
      (mul_eq_zero.mp h123).resolve_left (mul_ne_zero hv0' hv1_ne)
    exact ⟨v, hv0', hv1', hv8, h3⟩
  · refine ⟨v⁻¹, inv_ne_zero hv0', fun h ↦ hv1' (inv_eq_one.mp h), ?_, ?_⟩
    · rw [inv_pow, hv8]
    · refine mul_right_cancel₀ (pow_ne_zero 3 hv0') ?_
      rw [zero_mul, add_mul, add_mul, one_mul, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 3 hv0'),
        show v⁻¹ * v ^ 3 = v ^ 2 by
          rw [show v ^ 3 = v * v ^ 2 by ring, ← mul_assoc, inv_mul_cancel₀ hv0', one_mul]]
      linear_combination h4

private lemma pow_fifteen_add_char2 {R : Type*} [CommRing R] [CharP R 2] (y c : R) :
    (y + c) ^ 15 =
      y ^ 15 + y ^ 14 * c + y ^ 13 * c ^ 2 + y ^ 11 * c ^ 4 + y ^ 7 * c ^ 8 +
      y ^ 12 * c ^ 3 + y ^ 10 * c ^ 5 + y ^ 9 * c ^ 6 + y ^ 6 * c ^ 9 +
      y ^ 5 * c ^ 10 + y ^ 3 * c ^ 12 +
      y ^ 8 * c ^ 7 + y ^ 4 * c ^ 11 + y ^ 2 * c ^ 13 + y * c ^ 14 + c ^ 15 := by
  rw [show (y + c) ^ 15 = (y + c) * (y + c) ^ 2 * (y + c) ^ 4 * (y + c) ^ 8 by ring,
    add_pow_two_gf, add_pow_four_gf, add_pow_eight_gf]
  ring

private lemma pow_fifteen_sum_subspace {R : Type*} [CommRing R] [CharP R 2] (y u : R) :
    y ^ 15 + (y + 1) ^ 15 + (y + u) ^ 15 + (y + (u + 1)) ^ 15 =
      y ^ 14 * (0 + 1 + u + (u + 1)) +
      y ^ 13 * (0 + 1 + u ^ 2 + (u + 1) ^ 2) +
      y ^ 11 * (0 + 1 + u ^ 4 + (u + 1) ^ 4) +
      y ^ 7 * (0 + 1 + u ^ 8 + (u + 1) ^ 8) +
      y ^ 12 * (0 + 1 + u ^ 3 + (u + 1) ^ 3) +
      y ^ 10 * (0 + 1 + u ^ 5 + (u + 1) ^ 5) +
      y ^ 9 * (0 + 1 + u ^ 6 + (u + 1) ^ 6) +
      y ^ 6 * (0 + 1 + u ^ 9 + (u + 1) ^ 9) +
      y ^ 5 * (0 + 1 + u ^ 10 + (u + 1) ^ 10) +
      y ^ 3 * (0 + 1 + u ^ 12 + (u + 1) ^ 12) +
      y ^ 8 * (1 + u ^ 7 + (u + 1) ^ 7) +
      y ^ 4 * (1 + u ^ 11 + (u + 1) ^ 11) +
      y ^ 2 * (1 + u ^ 13 + (u + 1) ^ 13) +
      y * (1 + u ^ 14 + (u + 1) ^ 14) +
      (1 + u ^ 15 + (u + 1) ^ 15) := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [show y ^ 15 = (y + 0) ^ 15 by rw [add_zero],
    pow_fifteen_add_char2 y 0, pow_fifteen_add_char2 y 1,
    pow_fifteen_add_char2 y u, pow_fifteen_add_char2 y (u + 1)]
  simp only [mul_zero, zero_pow (by decide : 15 ≠ 0), zero_pow (by decide : 14 ≠ 0),
    zero_pow (by decide : 13 ≠ 0), zero_pow (by decide : 12 ≠ 0),
    zero_pow (by decide : 11 ≠ 0), zero_pow (by decide : 10 ≠ 0),
    zero_pow (by decide : 9 ≠ 0), zero_pow (by decide : 8 ≠ 0),
    zero_pow (by decide : 7 ≠ 0), zero_pow (by decide : 6 ≠ 0),
    zero_pow (by decide : 5 ≠ 0), zero_pow (by decide : 4 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0),
    one_pow, mul_one, add_zero, zero_add]
  have hy4 : 4 * y ^ 15 = 0 := by
    rw [show (4 : R) = 2 * 2 by norm_num, h2, zero_mul, zero_mul]
  linear_combination hy4

private lemma pow_mod_seven {M : Type*} [Monoid M] {x : M} (hx : x ^ 7 = 1) (n : ℕ) :
    x ^ (n % 7) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 7, pow_add, pow_mul, hx, one_pow, one_mul]

/-- **Counterexample 3b (`Corollary \ref{cor_tr15}`, `main.tex:1358-1386`)**: at even $n = 6$ on
$F = \mathbb{F}_{64}$ (`GaloisField 2 6`) with $f(x) = \mathrm{tr}_6(x^{15})$, choosing
$a = u \in \mathbb{F}_8 \setminus \mathbb{F}_2$ with $u^3 + u + 1 = 0$ produces $4$ distinct
elements $b \in \{0, 1, u, u + 1\}$ with $\mathrm{nl}(D_{ab} D_a f) = 0$ (both the trivial
$b \in \{0, 1\}$ and the nontrivial $b \in \{u, u + 1\}$ where $D_{u^2} D_u f$ is affine),
refuting the claimed count $2$ in the table of `Corollary \ref{cor_tr15}`. -/
theorem counterexample_cor_tr15_even_six_galoisField_two_six :
    let F := GaloisField 2 6
    let _ : Fintype F := Fintype.ofFinite F
    let _ : DecidableEq F := Classical.decEq F
    let f : F → ZMod 2 := fun x ↦ absTrace F (x ^ 15)
    Even (Module.finrank (ZMod 2) F) ∧
      ∃ (a : F), a ≠ 0 ∧
        #(Finset.univ.filter fun b : F ↦
          firstNonlinearity F (deriv (a * b) (deriv a f)) = 0) ≠ 2 ∧
        4 ≤ #(Finset.univ.filter fun b : F ↦
          firstNonlinearity F (deriv (a * b) (deriv a f)) = 0) := by
  intro F _ _ f
  have _ : CharP F 2 := charP_two_gf 6
  have hfin : Module.finrank (ZMod 2) F = 6 := GaloisField.finrank 2 (by decide)
  have hcard64 : Fintype.card F = 64 := by
    rw [← Nat.card_eq_fintype_card, natCard_gf 6]
    rfl
  obtain ⟨u, hu0, hu1, hu8, hu3⟩ := exists_gf6_cube_add_self_add_one
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hu3' : u ^ 3 = u + 1 := CharTwo.add_eq_zero.mp (by linear_combination hu3)
  have hu7 : u ^ 7 = 1 := mul_right_cancel₀ hu0 (by rw [← pow_succ, one_mul, hu8])
  have hu15 : u ^ 15 = u := by
    calc u ^ 15 = u ^ 7 * u ^ 7 * u := by ring
      _ = u := by rw [hu7, one_mul, one_mul]
  have hu4 : u ^ 4 = u ^ 2 + u := by
    calc u ^ 4 = u * u ^ 3 := by ring
      _ = u * (u + 1) := by rw [hu3']
      _ = u ^ 2 + u := by ring
  have hu5 : u ^ 5 = u ^ 2 + u + 1 := by
    calc u ^ 5 = u ^ 2 * u ^ 3 := by ring
      _ = u ^ 2 * (u + 1) := by rw [hu3']
      _ = u ^ 3 + u ^ 2 := by ring
      _ = u ^ 2 + u + 1 := by rw [hu3']; ring
  have hu6 : u ^ 6 = u ^ 2 + 1 := by
    calc u ^ 6 = (u ^ 3) ^ 2 := by ring
      _ = (u + 1) ^ 2 := by rw [hu3']
      _ = u ^ 2 + 1 := by rw [add_pow_two_gf, one_pow]
  have hu9 : u ^ 9 = u ^ 2 := by
    calc u ^ 9 = u ^ 7 * u ^ 2 := by ring
      _ = u ^ 2 := by rw [hu7, one_mul]
  have hu10 : u ^ 10 = u + 1 := by
    calc u ^ 10 = u ^ 7 * u ^ 3 := by ring
      _ = u + 1 := by rw [hu7, one_mul, hu3']
  have hu12 : u ^ 12 = u ^ 2 + u + 1 := by
    calc u ^ 12 = u ^ 7 * u ^ 5 := by ring
      _ = u ^ 2 + u + 1 := by rw [hu7, one_mul, hu5]
  have hu1_3 : (u + 1) ^ 3 = u ^ 2 := by
    rw [← hu3', ← pow_mul]
    calc u ^ (3 * 3) = u ^ 7 * u ^ 2 := by ring
      _ = u ^ 2 := by rw [hu7, one_mul]
  have hu1_5 : (u + 1) ^ 5 = u := by rw [← hu3', ← pow_mul]; exact hu15
  have hu1_6 : (u + 1) ^ 6 = u ^ 4 := by
    rw [← hu3', ← pow_mul]
    calc u ^ (3 * 6) = u ^ 7 * u ^ 7 * u ^ 4 := by ring
      _ = u ^ 4 := by rw [hu7, one_mul, one_mul]
  have hu1_9 : (u + 1) ^ 9 = u ^ 6 := by
    rw [← hu3', ← pow_mul]
    calc u ^ (3 * 9) = (u ^ 7) ^ 3 * u ^ 6 := by ring
      _ = u ^ 6 := by rw [hu7, one_pow, one_mul]
  have hu1_10 : (u + 1) ^ 10 = u ^ 2 := by
    rw [← hu3', ← pow_mul]
    calc u ^ (3 * 10) = (u ^ 7) ^ 4 * u ^ 2 := by ring
      _ = u ^ 2 := by rw [hu7, one_pow, one_mul]
  have hu1_12 : (u + 1) ^ 12 = u := by
    rw [← hu3', ← pow_mul]
    calc u ^ (3 * 12) = (u ^ 7) ^ 5 * u := by ring
      _ = u := by rw [hu7, one_pow, one_mul]
  have hnl_uu : firstNonlinearity F (deriv (u * u) (deriv u f)) = 0 := by
    change nonlinearityOrder F 1 (deriv (u * u) (deriv u f)) = 0
    rw [← nonlinearityOrder_comp_mul_left 1 (deriv (u * u) (deriv u f)) hu0]
    set S7 := 1 + u ^ 7 + (u + 1) ^ 7
    set S11 := 1 + u ^ 11 + (u + 1) ^ 11
    set S13 := 1 + u ^ 13 + (u + 1) ^ 13
    set S14 := 1 + u ^ 14 + (u + 1) ^ 14
    set S15 := 1 + u ^ 15 + (u + 1) ^ 15
    have hfun : (fun y : F ↦ deriv (u * u) (deriv u f) (u * y)) = fun y : F ↦
        absTrace F (u * S7 * y ^ 8) + absTrace F (u * S11 * y ^ 4) +
          absTrace F (u * S13 * y ^ 2) + absTrace F (u * S14 * y) + absTrace F (u * S15) := by
      ext y
      simp only [deriv_apply, f, ← absTrace_add]
      have harg : (u * y) ^ 15 + (u * y + u) ^ 15 +
            ((u * y + u * u) ^ 15 + (u * y + u * u + u) ^ 15) =
          u * (y ^ 15 + (y + 1) ^ 15 + (y + u) ^ 15 + (y + (u + 1)) ^ 15) := by
        rw [show u * y + u = u * (y + 1) by ring,
          show u * y + u * u + u = u * (y + (u + 1)) by ring,
          show u * y + u * u = u * (y + u) by ring,
          mul_pow, mul_pow, mul_pow, mul_pow, hu15]
        ring
      rw [harg, pow_fifteen_sum_subspace y u]
      have hs1 : (0 : F) + 1 + u + (u + 1) = 0 := by linear_combination (1 + u) * h2
      have hs2 : (0 : F) + 1 + u ^ 2 + (u + 1) ^ 2 = 0 := by
        rw [add_pow_two_gf, one_pow]
        linear_combination (1 + u ^ 2) * h2
      have hs4 : (0 : F) + 1 + u ^ 4 + (u + 1) ^ 4 = 0 := by
        rw [add_pow_four_gf, one_pow]
        linear_combination (1 + u ^ 4) * h2
      have hs8 : (0 : F) + 1 + u ^ 8 + (u + 1) ^ 8 = 0 := by
        rw [add_pow_eight_gf, one_pow]
        linear_combination (1 + u ^ 8) * h2
      have hs3 : (0 : F) + 1 + u ^ 3 + (u + 1) ^ 3 = u ^ 4 := by
        rw [zero_add, hu3', hu1_3, hu4]; linear_combination h2
      have hs5 : (0 : F) + 1 + u ^ 5 + (u + 1) ^ 5 = u ^ 2 := by
        rw [zero_add, hu5, hu1_5]; linear_combination (1 + u) * h2
      have hs6 : (0 : F) + 1 + u ^ 6 + (u + 1) ^ 6 = u := by
        rw [zero_add, hu6, hu1_6, hu4]; linear_combination (1 + u ^ 2) * h2
      have hs9 : (0 : F) + 1 + u ^ 9 + (u + 1) ^ 9 = 0 := by
        rw [zero_add, hu9, hu1_9, hu6]; linear_combination (1 + u ^ 2) * h2
      have hs10 : (0 : F) + 1 + u ^ 10 + (u + 1) ^ 10 = u ^ 4 := by
        rw [zero_add, hu10, hu1_10, hu4]; linear_combination h2
      have hs12 : (0 : F) + 1 + u ^ 12 + (u + 1) ^ 12 = u ^ 2 := by
        rw [zero_add, hu12, hu1_12]; linear_combination (1 + u) * h2
      rw [hs1, hs2, hs4, hs8, hs3, hs5, hs6, hs9, hs10, hs12]
      simp only [mul_zero, add_zero, zero_add]
      have hmul : u * (y ^ 12 * u ^ 4 + y ^ 10 * u ^ 2 + y ^ 9 * u + y ^ 5 * u ^ 4 + y ^ 3 * u ^ 2 +
            y ^ 8 * S7 + y ^ 4 * S11 + y ^ 2 * S13 + y * S14 + S15) =
          (u ^ 5 * y ^ 12 + u ^ 3 * y ^ 3) + (u ^ 3 * y ^ 10 + u ^ 5 * y ^ 5) + u ^ 2 * y ^ 9 +
            (u * S7 * y ^ 8 + u * S11 * y ^ 4 + u * S13 * y ^ 2 + u * S14 * y + u * S15) := by
        ring
      rw [hmul, absTrace_add, absTrace_add, absTrace_add]
      have hcancel1 : absTrace F (u ^ 5 * y ^ 12 + u ^ 3 * y ^ 3) = 0 := by
        rw [absTrace_add]
        have hsq : absTrace F (u ^ 5 * y ^ 12) = absTrace F (u ^ 3 * y ^ 3) := by
          have heq : (u ^ 3 * y ^ 3) ^ 4 = u ^ 5 * y ^ 12 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            calc u ^ 12 * y ^ 12 = (u ^ 7 * u ^ 5) * y ^ 12 := by ring
              _ = u ^ 5 * y ^ 12 := by rw [hu7, one_mul]
          rw [← heq, show (u ^ 3 * y ^ 3) ^ 4 = ((u ^ 3 * y ^ 3) ^ 2) ^ 2 by ring,
            absTrace_sq, absTrace_sq]
        rw [hsq, CharTwo.add_self_eq_zero]
      have hcancel2 : absTrace F (u ^ 3 * y ^ 10 + u ^ 5 * y ^ 5) = 0 := by
        rw [absTrace_add]
        have hsq : absTrace F (u ^ 3 * y ^ 10) = absTrace F (u ^ 5 * y ^ 5) := by
          have heq : (u ^ 5 * y ^ 5) ^ 2 = u ^ 3 * y ^ 10 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            calc u ^ 10 * y ^ 10 = (u ^ 7 * u ^ 3) * y ^ 10 := by ring
              _ = u ^ 3 * y ^ 10 := by rw [hu7, one_mul]
          rw [← heq, absTrace_sq]
        rw [hsq, CharTwo.add_self_eq_zero]
      have hvan9 : absTrace F (u ^ 2 * y ^ 9) = 0 := by
        apply absTrace_gf6_eq_zero_of_pow_eight
        have hy64 : y ^ 64 = y := by
          rw [← hcard64]
          exact FiniteField.pow_card y
        rw [mul_pow, ← pow_mul, ← pow_mul]
        calc u ^ (2 * 8) * y ^ (9 * 8) = (u ^ 8) ^ 2 * (y ^ 64 * y ^ 8) := by ring
          _ = u ^ 2 * (y * y ^ 8) := by rw [hu8, hy64]
          _ = u ^ 2 * y ^ 9 := by ring
      rw [hcancel1, hcancel2, hvan9, zero_add, zero_add, zero_add, absTrace_add, absTrace_add,
        absTrace_add, absTrace_add, add_assoc, add_assoc, add_assoc]
    have hg_mem : (fun y : F ↦ deriv (u * u) (deriv u f) (u * y)) ∈ rmCodeOver F 1 := by
      rw [hfun]
      have h8 : (fun y : F ↦ absTrace F (u * S7 * y ^ 8)) ∈ rmCodeOver F 1 := by
        have hb : binaryWeight 8 = 1 := by simpa using binaryWeight_two_pow 3
        simpa [hb] using absTrace_mul_pow_mem_rmCodeOver (u * S7) 8
      have h4 : (fun y : F ↦ absTrace F (u * S11 * y ^ 4)) ∈ rmCodeOver F 1 := by
        have hb : binaryWeight 4 = 1 := by simpa using binaryWeight_two_pow 2
        simpa [hb] using absTrace_mul_pow_mem_rmCodeOver (u * S11) 4
      have h2' : (fun y : F ↦ absTrace F (u * S13 * y ^ 2)) ∈ rmCodeOver F 1 := by
        have hb : binaryWeight 2 = 1 := by simpa using binaryWeight_two_pow 1
        simpa [hb] using absTrace_mul_pow_mem_rmCodeOver (u * S13) 2
      have h1 : (fun y : F ↦ absTrace F (u * S14 * y)) ∈ rmCodeOver F 1 := by
        have hb : binaryWeight 1 = 1 := by simpa using binaryWeight_two_pow 0
        simpa [hb] using absTrace_mul_pow_mem_rmCodeOver (u * S14) 1
      have h0 : (fun _ : F ↦ absTrace F (u * S15)) ∈ rmCodeOver F 1 :=
        const_mem_rmCodeOver F (by decide : 0 ≤ (1 : ℤ)) _
      exact add_mem (add_mem (add_mem (add_mem h8 h4) h2') h1) h0
    exact Nat.le_zero.mp ((nonlinearityOrder_le_hammingDist hg_mem).trans_eq (hammingDist_self _))
  have hnl_u1 : firstNonlinearity F (deriv (u * (u + 1)) (deriv u f)) = 0 := by
    have heq : deriv (u * (u + 1)) (deriv u f) = deriv (u * u) (deriv u f) := by
      ext x
      rw [deriv_apply (u * (u + 1)), deriv_apply (u * u),
        show x + u * (u + 1) = (x + u * u) + u by ring, deriv_add_self_apply]
    rwa [heq]
  have hnl_0 : firstNonlinearity F (deriv (u * 0) (deriv u f)) = 0 := by
    rw [mul_zero, deriv_zero]
    exact Nat.le_zero.mp ((nonlinearityOrder_le_hammingDist
      (Submodule.zero_mem _)).trans_eq (hammingDist_self _))
  have hnl_1 : firstNonlinearity F (deriv (u * 1) (deriv u f)) = 0 := by
    rw [mul_one, deriv_self]
    exact Nat.le_zero.mp ((nonlinearityOrder_le_hammingDist
      (Submodule.zero_mem _)).trans_eq (hammingDist_self _))
  refine ⟨by rw [hfin]; exact ⟨3, rfl⟩, u, hu0, ?_⟩
  set S : Finset F := Finset.univ.filter fun b : F ↦
    firstNonlinearity F (deriv (u * b) (deriv u f)) = 0
  have hsub : ({0, 1, u, u + 1} : Finset F) ⊆ S := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hb with rfl | rfl | rfl | rfl <;> assumption
  have hc4 : ({0, 1, u, u + 1} : Finset F).card = 4 := by
    have h01 : (0 : F) ≠ 1 := zero_ne_one
    have h0u : (0 : F) ≠ u := hu0.symm
    have h0u1 : (0 : F) ≠ u + 1 := fun h ↦ hu1 (CharTwo.add_eq_zero.mp h.symm)
    have h1u : (1 : F) ≠ u := hu1.symm
    have h1u1 : (1 : F) ≠ u + 1 := fun h ↦ hu0 (by linear_combination -h)
    have huu1 : u ≠ u + 1 := fun h ↦ one_ne_zero (by linear_combination -h)
    rw [Finset.card_insert_of_notMem (by simp [h01, h0u, h0u1]),
      Finset.card_insert_of_notMem (by simp [h1u, h1u1]),
      Finset.card_insert_of_notMem (by simp [huu1]), Finset.card_singleton]
  have h4le : 4 ≤ S.card := hc4 ▸ Finset.card_le_card hsub
  exact ⟨by omega, h4le⟩

/-- **Counterexample 4 (`Lemma \ref{nonliearity_derivative}`, `main.tex:1469-1474`)**: at $r = 4$
and $n = 9$ on $F = \mathbb{F}_{512}$ (`GaloisField 2 9`), there exists a triple of pairwise
distinct nonzero directions $a_0, a_1, a_2 \in F^\times$ with $a_2 = a_0 + a_1$ (hence
$\mathbb{F}_2$-dependent) such that $D_{a_0} D_{a_1} D_{a_2} \mathrm{tr}_9(x^{31}) = 0$, giving
$\mathrm{nl}(D_{a_0} D_{a_1} D_{a_2} f) = 0 < 2^{9-1} - 2^{(9 + 2 \cdot 4 - 2)/2}$. -/
theorem counterexample_nonlinearity_derivative_galoisField_two_nine :
    let F := GaloisField 2 9
    let _ : Fintype F := Fintype.ofFinite F
    ∃ a : Fin 3 → F,
      (∀ i, a i ≠ 0) ∧ Function.Injective a ∧
        firstNonlinearity F (iterDeriv (List.ofFn a) (traceMersenneFunc F 4)) = 0 ∧
        (firstNonlinearity F (iterDeriv (List.ofFn a) (traceMersenneFunc F 4)) : ℝ) <
          (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
            (2 : ℝ) ^ (((Module.finrank (ZMod 2) F : ℝ) + 2 * (4 : ℝ) - 2) / 2) := by
  intro F _
  have _ : CharP F 2 := charP_two_gf 9
  have hfin : Module.finrank (ZMod 2) F = 9 := GaloisField.finrank 2 (by decide)
  have hcard512 : Fintype.card F = 512 := by
    rw [← Nat.card_eq_fintype_card, natCard_gf 9]
    rfl
  obtain ⟨b, hb0, hb1⟩ : ∃ b : F, b ≠ 0 ∧ b ≠ 1 := by
    classical
    have hlt : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
      have hle : ({0, 1} : Finset F).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      rw [Finset.card_univ, hcard512]
      omega
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact ⟨b, hb.1, hb.2⟩
  let a : Fin 3 → F := ![1, b, 1 + b]
  have hneq : (1 : F) ≠ b ∧ (1 : F) ≠ 1 + b ∧ b ≠ 1 + b :=
    ⟨hb1.symm, fun h ↦ hb0 (by linear_combination -h),
      fun h ↦ one_ne_zero (by linear_combination -h)⟩
  have ha0 : ∀ i, a i ≠ 0 := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact one_ne_zero
    · exact hb0
    · exact fun h ↦ hb1 (CharTwo.add_eq_zero.mp h).symm
  have hainj : Function.Injective a := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      try rfl
    · exact absurd hij hneq.1
    · exact absurd hij hneq.2.1
    · exact absurd hij.symm hneq.1
    · exact absurd hij hneq.2.2
    · exact absurd hij.symm hneq.2.1
    · exact absurd hij.symm hneq.2.2
  have hzero : iterDeriv (List.ofFn a) (traceMersenneFunc F 4) = 0 := by
    have hlist : List.ofFn a = [1, b, 1 + b] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      rfl
    rw [hlist]
    simp only [iterDeriv_cons, iterDeriv_nil]
    rw [deriv_comm (1 : F) b, deriv_comm (1 : F) (1 + b), deriv_comm b (1 + b)]
    ext x
    rw [deriv_apply, Pi.zero_apply]
    have hper : deriv b (deriv (1 : F) (traceMersenneFunc F 4)) (x + (1 + b)) =
        deriv b (deriv (1 : F) (traceMersenneFunc F 4)) x := by
      calc deriv b (deriv (1 : F) (traceMersenneFunc F 4)) (x + (1 + b))
          = deriv b (deriv (1 : F) (traceMersenneFunc F 4)) ((x + 1) + b) := by rw [add_assoc]
        _ = deriv b (deriv (1 : F) (traceMersenneFunc F 4)) (x + 1) :=
            deriv_add_self_apply b _ (x + 1)
        _ = deriv (1 : F) (deriv b (traceMersenneFunc F 4)) (x + 1) := by rw [deriv_comm]
        _ = deriv (1 : F) (deriv b (traceMersenneFunc F 4)) x :=
            deriv_add_self_apply (1 : F) _ x
        _ = deriv b (deriv (1 : F) (traceMersenneFunc F 4)) x := by rw [deriv_comm]
    rw [hper, CharTwo.add_self_eq_zero]
  have hnl : firstNonlinearity F (iterDeriv (List.ofFn a) (traceMersenneFunc F 4)) = 0 := by
    rw [hzero]
    exact Nat.le_zero.mp ((nonlinearityOrder_le_hammingDist
      (Submodule.zero_mem _)).trans_eq (hammingDist_self _))
  refine ⟨a, ha0, hainj, hnl, ?_⟩
  rw [hnl, hfin]
  norm_num
  have hlt : (2 : ℝ) ^ (15 / 2 : ℝ) < (2 : ℝ) ^ (8 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  norm_num at hlt
  linarith

private def gf6TIdx : Option (ZMod 7) → ZMod 7
  | none => 0
  | some k =>
    if k = 0 then 0 else if k = 1 ∨ k = 3 then 5 else if k = 2 ∨ k = 6 then 3 else 6

private def gf6TrIdx (k : ZMod 7) : ZMod 2 :=
  if k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 6 then 1 else 0

private def gf6IntSign (z : ZMod 2) : ℤ :=
  if z = 0 then 1 else -1

private lemma gf6_walsh_int_sum :
    (8 : ℤ) + ∑ p : ZMod 7 × Option (ZMod 7),
      gf6IntSign (gf6TrIdx (-p.1 - gf6TIdx p.2) + gf6TrIdx (1 + p.1)) = 16 := by
  decide

/-- **Counterexample 5a (`Theorem \ref{finv_nlr_lowerbound}` at `main.tex:1817`)**: on
$F = \mathbb{F}_{64}$ (`GaloisField 2 6`), at $r = 1$ the third term in `main.tex:1817` has
exponent $(\frac{1}{2} - 2^{-r})n = 0$ instead of $\frac{n}{2}$, giving the false claim
$\mathrm{nl}_1(f_{\mathrm{inv}}) \ge 2^5 - 2^2 - 3 \cdot 2^0 = 25$, whereas for any
$u \in \mathbb{F}_8 \setminus \mathbb{F}_2$ with $u^3 + u + 1 = 0$, $W_{f_{\mathrm{inv}}}(u) = 16$,
whence $\mathrm{nl}_1(f_{\mathrm{inv}}) \le 24 < 25$. -/
theorem counterexample_finv_explicit_r_one_galoisField_two_six :
    let F := GaloisField 2 6
    let _ : Fintype F := Fintype.ofFinite F
    (∃ u : F, walshTransform F (invFunc F) u = 16) ∧
      firstNonlinearity F (invFunc F) ≤ 24 ∧
      (firstNonlinearity F (invFunc F) : ℝ) <
        (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
          (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(1 : ℤ))) * (Module.finrank (ZMod 2) F : ℝ) -
            (2 : ℝ) ^ (-((1 : ℤ) - 1))) -
          3 * (2 : ℝ) ^ (((1 / 2 : ℝ) - (2 : ℝ) ^ (-(1 : ℤ))) *
            (Module.finrank (ZMod 2) F : ℝ)) := by
  intro F _
  have _ : CharP F 2 := charP_two_gf 6
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hfin : Module.finrank (ZMod 2) F = 6 := GaloisField.finrank 2 (by decide)
  have hcard64 : Fintype.card F = 64 := by
    rw [← Nat.card_eq_fintype_card, natCard_gf 6]
    rfl
  obtain ⟨u, hu0, hu1, hu8, hu3⟩ := exists_gf6_cube_add_self_add_one
  set F8 := IntermediateField.frobeniusPow (ZMod 2) F 3
  have _ : CharP F8 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F8).injective 2
  let _ : Fintype F8 := Fintype.ofFinite F8
  let _ : DecidableEq F8 := Classical.decEq F8
  have hdvd3 : 3 ∣ Module.finrank (ZMod 2) F := by rw [hfin]; decide
  have hc8 : Nat.card F8 = 8 := by
    have hc := IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod 2) (L := F) hdvd3
    rwa [Nat.card_zmod] at hc
  have hcardF8 : Fintype.card F8 = 8 := by rw [← Nat.card_eq_fintype_card, hc8]
  have hfin_F8 : Module.finrank (ZMod 2) F8 = 3 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := ZMod 2) (L := F) hdvd3
  have hrel_fin : Module.finrank F8 F = 2 := by
    have hm := Module.finrank_mul_finrank (ZMod 2) F8 F
    rw [hfin_F8, hfin] at hm
    omega
  have hu_mem8 : u ∈ F8 := by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]; simpa using hu8
  let u₈ : F8 := ⟨u, hu_mem8⟩
  have hu8_0 : u₈ ≠ 0 := fun h ↦ hu0 (congrArg Subtype.val h)
  have hu8_1 : u₈ ≠ 1 := fun h ↦ hu1 (congrArg Subtype.val h)
  have hu8_3 : u₈ ^ 3 = u₈ + 1 := Subtype.ext (by
    change u ^ 3 = u + 1
    exact CharTwo.add_eq_zero.mp (by linear_combination hu3))
  have hu8_7 : u₈ ^ 7 = 1 := Subtype.ext (by
    change u ^ 7 = 1
    exact mul_right_cancel₀ hu0 (by rw [← pow_succ, one_mul, hu8]))
  obtain ⟨α, hα⟩ : ∃ α : F, α ^ 2 + α + 1 = 0 := by
    set F4 := IntermediateField.frobeniusPow (ZMod 2) F 2
    have hdvd2 : 2 ∣ Module.finrank (ZMod 2) F := by rw [hfin]; decide
    have hc4 : Nat.card F4 = 4 := by
      have hc := IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod 2) (L := F) hdvd2
      rwa [Nat.card_zmod] at hc
    let _ : Fintype F4 := Fintype.ofFinite F4
    obtain ⟨α₀, hα₀⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hc4
    exact ⟨α₀.1, by exact_mod_cast hα₀⟩
  have hα2 : α ^ 2 = α + 1 := CharTwo.add_eq_zero.mp (by linear_combination hα)
  have hα4 : α ^ 4 = α := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hα2, add_pow_two_gf, one_pow, hα2]
    linear_combination h2
  have hα8 : α ^ 8 = α + 1 := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hα4, hα2]
  have hα_not8 : α ∉ F8 := by
    intro hmem
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod] at hmem
    rw [show 2 ^ 3 = 8 by rfl, hα8] at hmem
    exact one_ne_zero (by linear_combination hmem)
  have hΨ_inj : Function.Injective
      (fun s : F8 ⊕ (F8ˣ × F8) ↦ match s with
        | Sum.inl a => (a : F)
        | Sum.inr (b, c) => ((b : F8) : F) * ((c : F) + α)) := by
    have hlin_inj : ∀ (a₁ b₁ a₂ b₂ : F8),
        (a₁ : F) + (b₁ : F) * α = (a₂ : F) + (b₂ : F) * α → a₁ = a₂ ∧ b₁ = b₂ := by
      intro a₁ b₁ a₂ b₂ heq
      have hb : b₁ = b₂ := by
        by_contra hne
        have hsub : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hne
        have hsub_f : (((b₁ - b₂ : F8) : F)) ≠ 0 := fun h ↦ hsub (Subtype.ext h)
        have hα_eq : α = (((a₂ - a₁) * (b₁ - b₂)⁻¹ : F8) : F) := by
          apply mul_left_cancel₀ hsub_f
          have h1 : (((b₁ - b₂ : F8) : F)) * α = (((a₂ - a₁ : F8) : F)) := by
            push_cast; linear_combination heq
          rw [h1, ← IntermediateField.coe_mul]
          congr 1
          rw [mul_left_comm, mul_inv_cancel₀ hsub, mul_one]
        exact hα_not8 (hα_eq ▸ SetLike.coe_mem _)
      subst hb
      exact ⟨Subtype.ext (by linear_combination heq), rfl⟩
    rintro (a₁ | ⟨b₁, c₁⟩) (a₂ | ⟨b₂, c₂⟩) heq
    · exact congrArg Sum.inl (hlin_inj a₁ 0 a₂ 0 (by simpa using heq)).1
    · have hpair := hlin_inj a₁ 0 (b₂.1 * c₂) b₂.1 (by push_cast; linear_combination heq)
      exact absurd hpair.2.symm b₂.ne_zero
    · have hpair := hlin_inj (b₁.1 * c₁) b₁.1 a₂ 0 (by push_cast; linear_combination heq)
      exact absurd hpair.2 b₁.ne_zero
    · have hpair := hlin_inj (b₁.1 * c₁) b₁.1 (b₂.1 * c₂) b₂.1 (by
        push_cast; linear_combination heq)
      have hb : b₁ = b₂ := Units.ext hpair.2
      subst hb
      have hc : c₁ = c₂ := mul_left_cancel₀ b₁.ne_zero hpair.1
      subst hc
      rfl
  have hΨ_card : Fintype.card (F8 ⊕ (F8ˣ × F8)) = Fintype.card F := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_units, hcardF8, hcard64]
  let Ψ : F8 ⊕ (F8ˣ × F8) ≃ F :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hΨ_inj, hΨ_card⟩)
  have hrel_eval : ∀ z : F, algebraMap F8 F (relTrace F8 F z) = z + z ^ 8 := by
    intro z
    rw [relTrace_def, FiniteField.algebraMap_trace_eq_sum_pow F8 F z, hrel_fin, hc8,
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one]
  have hu_pow_add : ∀ i j : ZMod 7, u₈ ^ i.val * u₈ ^ j.val = u₈ ^ (i + j).val := by
    intro i j
    rw [← pow_add, ZMod.val_add, pow_mod_seven hu8_7]
  have hu_pow_inv : ∀ i : ZMod 7, (u₈ ^ i.val)⁻¹ = u₈ ^ (-i).val := by
    intro i
    apply inv_eq_of_mul_eq_one_right
    rw [hu_pow_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  have hu8_neq1 : ∀ d : ℕ, 0 < d → d < 7 → u₈ ^ d ≠ 1 := by
    intro d hd0 hd7 hpow
    rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl
    · exact hu8_1 (by simpa using hpow)
    · have hsq : (u₈ + 1) ^ 2 = 0 := by
        have h2' : (2 : F8) = 0 := CharTwo.two_eq_zero
        calc (u₈ + 1) ^ 2 = u₈ ^ 2 + 1 + 2 * u₈ := by ring
          _ = 1 + 1 := by rw [hpow, h2', zero_mul, add_zero]
          _ = 0 := CharTwo.add_self_eq_zero 1
      exact hu8_1 (CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hsq))
    · rw [hu8_3] at hpow
      exact hu8_0 (by linear_combination hpow)
    · have h8' : (u₈ ^ 4) ^ 2 = u₈ := by rw [← pow_mul]; exact Subtype.ext hu8
      rw [hpow, one_pow] at h8'
      exact hu8_1 h8'.symm
    · have h2' : u₈ ^ 2 = 1 := by
        calc u₈ ^ 2 = u₈ ^ 5 * u₈ ^ 2 := by rw [hpow, one_mul]
          _ = u₈ ^ 7 := by ring
          _ = 1 := hu8_7
      have hsq : (u₈ + 1) ^ 2 = 0 := by
        have h2'' : (2 : F8) = 0 := CharTwo.two_eq_zero
        calc (u₈ + 1) ^ 2 = u₈ ^ 2 + 1 + 2 * u₈ := by ring
          _ = 1 + 1 := by rw [h2', h2'', zero_mul, add_zero]
          _ = 0 := CharTwo.add_self_eq_zero 1
      exact hu8_1 (CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hsq))
    · have h1' : u₈ = 1 := by
        calc u₈ = 1 * u₈ := (one_mul u₈).symm
          _ = u₈ ^ 6 * u₈ := by rw [hpow]
          _ = u₈ ^ 7 := by ring
          _ = 1 := hu8_7
      exact hu8_1 h1'
  let powU : ZMod 7 → F8ˣ := fun k ↦ Units.mk0 (u₈ ^ k.val) (pow_ne_zero _ hu8_0)
  have hpowU_inj : Function.Injective powU := by
    intro i j hij
    have heq : u₈ ^ i.val = u₈ ^ j.val := congrArg Units.val hij
    have hi7 : i.val < 7 := ZMod.val_lt i
    have hj7 : j.val < 7 := ZMod.val_lt j
    suffices hval : i.val = j.val from ZMod.val_injective 7 hval
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiff : u₈ ^ (j.val - i.val) = 1 :=
        mul_left_cancel₀ (pow_ne_zero i.val hu8_0)
          (by rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, heq])
      exact hu8_neq1 (j.val - i.val) (by omega) (by omega) hdiff
    · have hdiff : u₈ ^ (i.val - j.val) = 1 :=
        mul_left_cancel₀ (pow_ne_zero j.val hu8_0)
          (by rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one, heq])
      exact hu8_neq1 (i.val - j.val) (by omega) (by omega) hdiff
  let powUEquiv : ZMod 7 ≃ F8ˣ := Equiv.ofBijective powU
    ((Fintype.bijective_iff_injective_and_card powU).mpr
      ⟨hpowU_inj, by rw [ZMod.card, Fintype.card_units, hcardF8]⟩)
  let optPowU : Option (ZMod 7) → F8
    | none => 0
    | some k => u₈ ^ k.val
  have hopt_inj : Function.Injective optPowU := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h.symm (pow_ne_zero _ hu8_0)
    · exact absurd h (pow_ne_zero _ hu8_0)
    · exact congrArg some (hpowU_inj (Units.ext h))
  let optPowUEquiv : Option (ZMod 7) ≃ F8 := Equiv.ofBijective optPowU
    ((Fintype.bijective_iff_injective_and_card optPowU).mpr
      ⟨hopt_inj, by rw [Fintype.card_option, ZMod.card, hcardF8]⟩)
  have htIdx_eq : ∀ x : Option (ZMod 7),
      (optPowU x) ^ 2 + optPowU x + 1 = u₈ ^ (gf6TIdx x).val := by
    have hu8_4 : u₈ ^ 4 = u₈ ^ 2 + u₈ := by
      calc u₈ ^ 4 = u₈ * u₈ ^ 3 := by ring
        _ = u₈ * (u₈ + 1) := by rw [hu8_3]
        _ = u₈ ^ 2 + u₈ := by ring
    have hu8_5 : u₈ ^ 5 = u₈ ^ 2 + u₈ + 1 := by
      calc u₈ ^ 5 = u₈ ^ 2 * u₈ ^ 3 := by ring
        _ = u₈ ^ 2 * (u₈ + 1) := by rw [hu8_3]
        _ = u₈ ^ 3 + u₈ ^ 2 := by ring
        _ = u₈ ^ 2 + u₈ + 1 := by rw [hu8_3]; ring
    have hu8_6 : u₈ ^ 6 = u₈ ^ 2 + 1 := by
      have h2' : (2 : F8) = 0 := CharTwo.two_eq_zero
      calc u₈ ^ 6 = (u₈ ^ 3) ^ 2 := by ring
        _ = (u₈ + 1) ^ 2 := by rw [hu8_3]
        _ = u₈ ^ 2 + 1 + 2 * u₈ := by ring
        _ = u₈ ^ 2 + 1 := by rw [h2', zero_mul, add_zero]
    have h2' : (2 : F8) = 0 := CharTwo.two_eq_zero
    rintro (_ | k)
    · simp [optPowU, gf6TIdx]
    · rcases (by decide : ∀ k : ZMod 7,
          k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) k with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show optPowU (some 0) = 1 by dsimp [optPowU]; simp,
          show gf6TIdx (some 0) = 0 by decide, ZMod.val_zero, pow_zero, one_pow,
          CharTwo.add_self_eq_zero, zero_add]
      · rw [show optPowU (some 1) = u₈ by
            dsimp [optPowU]; rw [show (1 : ZMod 7).val = 1 by decide, pow_one],
          show gf6TIdx (some 1) = 5 by decide, show (5 : ZMod 7).val = 5 by decide, hu8_5]
      · rw [show optPowU (some 2) = u₈ ^ 2 by
            dsimp [optPowU]; rw [show (2 : ZMod 7).val = 2 by decide],
          show gf6TIdx (some 2) = 3 by decide, show (3 : ZMod 7).val = 3 by decide,
          ← pow_mul, hu8_4, hu8_3]
        linear_combination u₈ ^ 2 * h2'
      · rw [show optPowU (some 3) = u₈ ^ 3 by
            dsimp [optPowU]; rw [show (3 : ZMod 7).val = 3 by decide],
          show gf6TIdx (some 3) = 5 by decide, show (5 : ZMod 7).val = 5 by decide,
          ← pow_mul, hu8_6, hu8_3, hu8_5]
        linear_combination h2'
      · rw [show optPowU (some 4) = u₈ ^ 4 by
            dsimp [optPowU]; rw [show (4 : ZMod 7).val = 4 by decide],
          show gf6TIdx (some 4) = 6 by decide, show (6 : ZMod 7).val = 6 by decide,
          ← pow_mul, show u₈ ^ 8 = u₈ by rw [show (8 : ℕ) = 7 + 1 by rfl, pow_succ, hu8_7, one_mul],
          hu8_4, hu8_6]
        linear_combination u₈ * h2'
      · rw [show optPowU (some 5) = u₈ ^ 5 by
            dsimp [optPowU]; rw [show (5 : ZMod 7).val = 5 by decide],
          show gf6TIdx (some 5) = 6 by decide, show (6 : ZMod 7).val = 6 by decide,
          ← pow_mul,
          show u₈ ^ 10 = u₈ ^ 3 by rw [show (10 : ℕ) = 7 + 3 by rfl, pow_add, hu8_7, one_mul],
          hu8_5, hu8_3, hu8_6]
        linear_combination (u₈ + 1) * h2'
      · rw [show optPowU (some 6) = u₈ ^ 6 by
            dsimp [optPowU]; rw [show (6 : ZMod 7).val = 6 by decide],
          show gf6TIdx (some 6) = 3 by decide, show (3 : ZMod 7).val = 3 by decide,
          ← pow_mul,
          show u₈ ^ 12 = u₈ ^ 5 by rw [show (12 : ℕ) = 7 + 5 by rfl, pow_add, hu8_7, one_mul],
          hu8_5, hu8_6, hu8_3]
        linear_combination (u₈ ^ 2 + 1) * h2'
  have htr_u : ∀ k : ZMod 7, absTrace F8 (u₈ ^ k.val) = gf6TrIdx k := by
    have htr1 : absTrace F8 1 = 1 := by
      rw [absTrace_one_eq_finrank, hfin_F8]
      decide
    have htr_u1 : absTrace F8 u₈ = 0 := by
      have hsum0 : u₈ + u₈ ^ 2 + u₈ ^ 4 = 0 := by
        have h2' : (2 : F8) = 0 := CharTwo.two_eq_zero
        calc u₈ + u₈ ^ 2 + u₈ ^ 4 = u₈ + u₈ ^ 2 + u₈ * (u₈ + 1) := by rw [← hu8_3]; ring
          _ = 2 * u₈ + 2 * u₈ ^ 2 := by ring
          _ = 0 := by rw [h2', zero_mul, zero_mul, add_zero]
      have htr_sum : absTrace F8 (u₈ + u₈ ^ 2 + u₈ ^ 4) = absTrace F8 u₈ := by
        have h4 : absTrace F8 (u₈ ^ 4) = absTrace F8 u₈ := by
          rw [show u₈ ^ 4 = (u₈ ^ 2) ^ 2 by ring, absTrace_sq, absTrace_sq]
        rw [absTrace_add, absTrace_add, absTrace_sq, h4]
        exact (by decide : ∀ z : ZMod 2, z + z + z = z) _
      rw [hsum0, absTrace_zero] at htr_sum
      exact htr_sum.symm
    have htr_u2 : absTrace F8 (u₈ ^ 2) = 0 := by rw [absTrace_sq, htr_u1]
    have htr_u4 : absTrace F8 (u₈ ^ 4) = 0 := by
      rw [show u₈ ^ 4 = (u₈ ^ 2) ^ 2 by ring, absTrace_sq, htr_u2]
    have htr_u3 : absTrace F8 (u₈ ^ 3) = 1 := by
      rw [hu8_3, absTrace_add, htr_u1, htr1, zero_add]
    have htr_u6 : absTrace F8 (u₈ ^ 6) = 1 := by
      rw [show u₈ ^ 6 = (u₈ ^ 3) ^ 2 by ring, absTrace_sq, htr_u3]
    have htr_u5 : absTrace F8 (u₈ ^ 5) = 1 := by
      have h12 : (u₈ ^ 6) ^ 2 = u₈ ^ 5 := by
        rw [← pow_mul]
        calc u₈ ^ 12 = u₈ ^ 7 * u₈ ^ 5 := by ring
          _ = u₈ ^ 5 := by rw [hu8_7, one_mul]
      rw [← h12, absTrace_sq, htr_u6]
    intro k
    rcases (by decide : ∀ k : ZMod 7,
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) k with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ZMod.val_zero, pow_zero, show gf6TrIdx 0 = 1 by decide]; exact htr1
    · rw [show (1 : ZMod 7).val = 1 by decide, pow_one, show gf6TrIdx 1 = 0 by decide]
      exact htr_u1
    · rw [show (2 : ZMod 7).val = 2 by decide, show gf6TrIdx 2 = 0 by decide]; exact htr_u2
    · rw [show (3 : ZMod 7).val = 3 by decide, show gf6TrIdx 3 = 1 by decide]; exact htr_u3
    · rw [show (4 : ZMod 7).val = 4 by decide, show gf6TrIdx 4 = 0 by decide]; exact htr_u4
    · rw [show (5 : ZMod 7).val = 5 by decide, show gf6TrIdx 5 = 1 by decide]; exact htr_u5
    · rw [show (6 : ZMod 7).val = 6 by decide, show gf6TrIdx 6 = 1 by decide]; exact htr_u6
  have hwalsh : walshTransform F (invFunc F) u = 16 := by
    rw [walshTransform_apply]
    simp_rw [invFunc_eq_absTrace_inv (by rw [hfin]; decide : 2 ≤ Module.finrank (ZMod 2) F),
      ← absTrace_add]
    rw [← Fintype.sum_equiv Ψ _ (fun x ↦ BooleanFunction.zmod2Sign (absTrace F (x⁻¹ + u * x)))
      fun _ ↦ rfl, Fintype.sum_sum_type]
    have hleft : (∑ a : F8, BooleanFunction.zmod2Sign (absTrace F ((Ψ (Sum.inl a))⁻¹ +
        u * Ψ (Sum.inl a)))) = 8 := by
      have hterm : ∀ a : F8, absTrace F ((a : F)⁻¹ + u * (a : F)) = 0 := fun a ↦ by
        apply absTrace_gf6_eq_zero_of_pow_eight
        have halg : (a : F)⁻¹ + u * (a : F) = ((a⁻¹ + u₈ * a : F8) : F) := by push_cast; rfl
        rw [halg]
        have hm := (IntermediateField.mem_frobeniusPow (K := ZMod 2) (L := F) (d := 3)).mp
          (a⁻¹ + u₈ * a).2
        rw [Nat.card_zmod] at hm
        exact hm
      simp only [Ψ, Equiv.ofBijective_apply]
      simp_rw [hterm, BooleanFunction.zmod2Sign_zero, Finset.sum_const, Finset.card_univ,
        hcardF8]
      norm_num
    have hright : (∑ p : F8ˣ × F8, BooleanFunction.zmod2Sign (absTrace F ((Ψ (Sum.inr p))⁻¹ +
        u * Ψ (Sum.inr p)))) =
        ∑ p : ZMod 7 × Option (ZMod 7), BooleanFunction.zmod2Sign
          (gf6TrIdx (-p.1 - gf6TIdx p.2) + gf6TrIdx (1 + p.1)) := by
      rw [← Fintype.sum_equiv (Equiv.prodCongr powUEquiv optPowUEquiv) _
        (fun p ↦ BooleanFunction.zmod2Sign (absTrace F ((Ψ (Sum.inr p))⁻¹ +
          u * Ψ (Sum.inr p)))) fun _ ↦ rfl]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases p with ⟨j, x⟩
      rw [Equiv.prodCongr_apply, Prod.map_apply]
      dsimp only
      congr 1
      set b : F8 := (powUEquiv j : F8)
      set c : F8 := optPowUEquiv x
      have hb_eq : b = u₈ ^ j.val := rfl
      have hc_eq : c = optPowU x := rfl
      set y : F := (b : F) * ((c : F) + α)
      have hy_eq : Ψ (Sum.inr (powUEquiv j, optPowUEquiv x)) = y := rfl
      rw [hy_eq]
      have hb_ne : (b : F) ≠ 0 := fun h ↦ (powUEquiv j).ne_zero (Subtype.ext h)
      have hcα_ne : (c : F) + α ≠ 0 := fun h ↦ hα_not8 ((CharTwo.add_eq_zero.mp h) ▸ c.2)
      have hy0 : y ≠ 0 := mul_ne_zero hb_ne hcα_ne
      have hb8 : (b : F) ^ 8 = (b : F) := by
        simpa [Nat.card_zmod] using (IntermediateField.mem_frobeniusPow (K := ZMod 2)
          (L := F) (d := 3)).mp b.2
      have hc8_f : (c : F) ^ 8 = (c : F) := by
        simpa [Nat.card_zmod] using (IntermediateField.mem_frobeniusPow (K := ZMod 2)
          (L := F) (d := 3)).mp c.2
      have hy8 : y ^ 8 = y + (b : F) := by
        dsimp only [y]
        rw [mul_pow, add_pow_eight_gf, hb8, hc8_f, hα8]
        ring
      have hy_prod : y * y ^ 8 = (b : F) ^ 2 * ((c : F) ^ 2 + (c : F) + 1) := by
        rw [hy8]
        dsimp only [y]
        calc (b : F) * ((c : F) + α) * ((b : F) * ((c : F) + α) + (b : F))
            = (b : F) ^ 2 * (((c : F) + α) * ((c : F) + α + 1)) := by ring
          _ = (b : F) ^ 2 * ((c : F) ^ 2 + (c : F) + (α ^ 2 + α) + 2 * ((c : F) * α)) := by
              ring
          _ = (b : F) ^ 2 * ((c : F) ^ 2 + (c : F) + 1) := by
              rw [h2, zero_mul, add_zero, hα2,
                show α + 1 + α = 1 by
                  rw [add_comm α 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]]
      have hcc_ne : c ^ 2 + c + 1 ≠ 0 := by
        intro h0
        have hc_f : (c : F) ^ 2 + (c : F) + 1 = 0 := by
          simpa using congrArg (algebraMap F8 F) h0
        rw [hc_f, mul_zero] at hy_prod
        exact absurd hy_prod (mul_ne_zero hy0 (pow_ne_zero 8 hy0))
      have hrel_z : relTrace F8 F (y⁻¹ + u * y) = b⁻¹ * (c ^ 2 + c + 1)⁻¹ + u₈ * b := by
        apply (algebraMap F8 F).injective
        rw [hrel_eval, add_pow_eight_gf, inv_pow, mul_pow u y 8, hu8, hy8]
        have hy_sum : y + y ^ 8 = (b : F) := by
          rw [hy8]; linear_combination CharTwo.add_self_eq_zero y
        have hinv_sum : y⁻¹ + (y ^ 8)⁻¹ = ((b : F))⁻¹ * (((c : F) ^ 2 + (c : F) + 1))⁻¹ := by
          have hy8_ne : y ^ 8 ≠ 0 := pow_ne_zero 8 hy0
          calc y⁻¹ + (y ^ 8)⁻¹
              = (y⁻¹ + (y ^ 8)⁻¹) * (y * y ^ 8) * (y * y ^ 8)⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ (mul_ne_zero hy0 hy8_ne), mul_one]
            _ = (y ^ 8 + y) * (y * y ^ 8)⁻¹ := by
                  congr 1
                  rw [add_mul, ← mul_assoc y⁻¹ y (y ^ 8), inv_mul_cancel₀ hy0, one_mul,
                    mul_left_comm (y ^ 8)⁻¹ y (y ^ 8), inv_mul_cancel₀ hy8_ne, mul_one]
            _ = (b : F) * ((b : F) ^ 2 * ((c : F) ^ 2 + (c : F) + 1))⁻¹ := by
                  rw [add_comm (y ^ 8) y, hy_sum, hy_prod]
            _ = ((b : F))⁻¹ * (((c : F) ^ 2 + (c : F) + 1))⁻¹ := by
                  rw [mul_inv ((b : F) ^ 2), sq, mul_inv (b : F) (b : F),
                    ← mul_assoc (b : F), ← mul_assoc (b : F), mul_inv_cancel₀ hb_ne, one_mul]
        rw [map_add, map_mul, map_mul, map_inv₀, map_inv₀, map_add, map_add, map_pow, map_one,
          show (algebraMap F8 F u₈) = u from rfl,
          show (algebraMap F8 F b) = (b : F) from rfl,
          show (algebraMap F8 F c) = (c : F) from rfl, ← hy8,
          show y⁻¹ + u * y + ((y ^ 8)⁻¹ + u * y ^ 8) = (y⁻¹ + (y ^ 8)⁻¹) + u * (y + y ^ 8) by
            ring,
          hinv_sum, hy_sum]
      rw [absTrace_eq_absTrace_relTrace (K := F8) (L := F), hrel_z, absTrace_add,
        hb_eq, hc_eq, htIdx_eq x, hu_pow_inv j, hu_pow_inv (gf6TIdx x),
        hu_pow_add (-j) (-gf6TIdx x),
        show u₈ * u₈ ^ j.val = u₈ ^ (1 : ZMod 7).val * u₈ ^ j.val by
          rw [show (1 : ZMod 7).val = 1 by decide, pow_one],
        hu_pow_add 1 j, htr_u, htr_u, sub_eq_add_neg]
    rw [hleft, hright]
    have hint : ∀ z : ZMod 2, BooleanFunction.zmod2Sign z = (gf6IntSign z : ℝ) := fun z ↦ by
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl <;> simp [gf6IntSign]
    simp_rw [hint]
    rw [← Int.cast_sum, show (8 : ℝ) = ((8 : ℤ) : ℝ) by norm_num, ← Int.cast_add,
      show (16 : ℝ) = ((16 : ℤ) : ℝ) by norm_num]
    exact congrArg Int.cast gf6_walsh_int_sum
  refine ⟨⟨u, hwalsh⟩, ?_, ?_⟩
  · have hnl := firstNonlinearity_eq_walsh (invFunc F)
    have hle := abs_walshTransform_le_maxAbsWalsh F (invFunc F) u
    rw [hwalsh] at hle
    norm_num at hle
    have hle_real : (firstNonlinearity F (invFunc F) : ℝ) ≤ 24 := by
      rw [hnl, hfin]
      norm_num
      linarith
    exact_mod_cast hle_real
  · have hnl := firstNonlinearity_eq_walsh (invFunc F)
    have hle := abs_walshTransform_le_maxAbsWalsh F (invFunc F) u
    rw [hwalsh] at hle
    norm_num at hle
    rw [hnl, hfin]
    norm_num
    linarith

/-- **Counterexample 5b (`Lemma \ref{l_r_bound}`, `main.tex:1781-1786`)**: the upper bound on
$l_r$ requires $r \ge 3$; at $r = 2$ and $n = 8$,
$l_2 = \sqrt{(2^8 - 1)(2^4 + 1) + 2^6} = \sqrt{4399} > 60 > 32\sqrt{2} + 12 =
2^{(1-2^{-2})\cdot 8 - 2^{-1}} + 3 \cdot 2^{(\frac{1}{2} - 2^{-2})\cdot 8}$. -/
theorem counterexample_l_r_bound_r_two :
    Real.sqrt (((2 : ℝ) ^ (8 : ℕ) - 1) * ((2 : ℝ) ^ ((8 : ℝ) / 2) + 1) +
        (2 : ℝ) ^ (8 - 2 : ℕ)) >
      (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(2 : ℤ))) * (8 : ℝ) - (2 : ℝ) ^ (-((2 : ℤ) - 1))) +
        3 * (2 : ℝ) ^ (((1 / 2 : ℝ) - (2 : ℝ) ^ (-(2 : ℤ))) * (8 : ℝ)) := by
  have hrad : Real.sqrt (((2 : ℝ) ^ (8 : ℕ) - 1) * ((2 : ℝ) ^ ((8 : ℝ) / 2) + 1) +
      (2 : ℝ) ^ (8 - 2 : ℕ)) = Real.sqrt 4399 := by
    congr 1
    norm_num
  have hsqrt_gt : (60 : ℝ) < Real.sqrt 4399 :=
    Real.lt_sqrt_of_sq_lt (by norm_num : (60 : ℝ) ^ 2 < 4399)
  have hrhs_eq : (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (-(2 : ℤ))) * (8 : ℝ) - (2 : ℝ) ^ (-((2 : ℤ) - 1))) +
        3 * (2 : ℝ) ^ (((1 / 2 : ℝ) - (2 : ℝ) ^ (-(2 : ℤ))) * (8 : ℝ)) =
      (2 : ℝ) ^ (5 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) + 12 := by
    rw [← Real.rpow_add two_pos]
    norm_num
  have hsqrt2 : (2 : ℝ) ^ (1 / 2 : ℝ) < 3 / 2 := by
    have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul two_pos.le]
      norm_num
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) by positivity]
  have hpow5 : (2 : ℝ) ^ (5 : ℝ) = 32 := by norm_num
  rw [hrad, hrhs_eq, hpow5]
  linarith

end Counterexamples


end Papers.arxiv_2309_11229
