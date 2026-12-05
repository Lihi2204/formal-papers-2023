module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Josu Etxezarreta Martinez,
   Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill, "An infinite class of quantum
   codes derived from duadic constacyclic codes", arXiv:2312.06504 (v1),
   https://arxiv.org/abs/2312.06504. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06504.QuantumDuadic

import Mathlib.Tactic.Ring

/-!
# Length-75 Degenerate Quantum Duadic Code Examples (`Example \ref{EX:1}`)

This module formalizes Example `\ref{EX:1}` from Section 4 (intro) of `arXiv:2312.06504v1`,
illustrating that the square-root bound `d_o(C) ≥ √(n / |X|) = 5` holds for the minimum odd-like
weight (quantum minimum distance) while failing for the classical minimum distance `d(C)`:

* **Example `\ref{EX:1}` Part (1)** (`example_EX1_part1`): for `n = 75` and `a = ω`,
  `X = Z(25)`, `S₁ = Z(1) ∪ Z(10)`, and `S₂ = Z(7) ∪ Z(55)` form a `μ_{-2}`-splitting of
  `Ω_ω` modulo `225` with `|X| = 3`. For the resulting odd-like code `C₁` and even-like subcode
  `D₁`, `d(D₁) ≤ 4` and `d(C₁) ≤ 4`, whereas the binary stabilizer code `Q₁` has parameters
  `[[75, 3, d_o(C₁)]]₂` with `d_o(C₁) ≥ 5` and is unconditionally degenerate (`Q₁.IsDegenerate`).
* **Example `\ref{EX:1}` Part (2)** (`example_EX1_part2`): for `n = 75` and `a = 1`,
  `X = Z(0) ∪ Z(25) ∪ Z(50)`, `S₁ = Z(1) ∪ Z(2) ∪ Z(3) ∪ Z(5) ∪ Z(10) ∪ Z(15)`, and
  `S₂ = Z(6) ∪ Z(7) ∪ Z(11) ∪ Z(30) ∪ Z(35) ∪ Z(55)` form a `μ_{-2}`-splitting of `Ω_1` modulo
  `75` with `|X| = 3`. Here `7 ≤ d(C₁) ≤ 8`, `d(D₁) ≤ 8`, and `Q₁` is a `[[75, 3, d_o(C₁)]]₂`
  code with `5 ≤ Q₁.minDist` (degenerate whenever `8 < Q₁.minDist`, matching the Magma
  computation `d(C₁) = 8`, `d_o(C₁) = 15`).

## Main declarations

* `Papers.arxiv_2312_06504.example_EX1_part1`
* `Papers.arxiv_2312_06504.example_EX1_part2`

## Source correspondence

* Section 4 (intro) (`Example \ref{EX:1}` Parts 1 and 2).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Cyclotomic-coset, sparse-polynomial, and Frobenius helpers -/

section Example75Helpers

private def orbit4 (m b : ℕ) (s : ZMod m) : Finset (ZMod m) :=
  (Finset.range b).image (fun k ↦ s * (4 : ZMod m) ^ k)

private lemma cyclotomicCoset4_eq_orbit4 {m : ℕ} [NeZero m] {b : ℕ} (hb : 0 < b)
    (s : ZMod m) (hfix : s * (4 : ZMod m) ^ b = s) :
    cyclotomicCoset4 m s = orbit4 m b s := by
  have hpow_mul : ∀ q : ℕ, s * (4 : ZMod m) ^ (b * q) = s := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, hfix]
  refine Finset.Subset.antisymm ?_ ?_
  · intro x hx
    rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset] at hx
    rcases hx with ⟨k, rfl⟩
    rw [orbit4, Finset.mem_image]
    refine ⟨k % b, Finset.mem_range.mpr (Nat.mod_lt k hb), ?_⟩
    simp only [Nat.cast_ofNat]
    conv_rhs => rw [← Nat.div_add_mod k b]
    rw [pow_add, ← mul_assoc, hpow_mul]
  · intro x hx
    rw [orbit4, Finset.mem_image] at hx
    rcases hx with ⟨k, _, rfl⟩
    rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]
    exact ⟨k, by simp⟩

private lemma forall_orbit4_of_range {m b : ℕ} {s₀ : ZMod m} {P : ZMod m → Prop}
    (h : ∀ k ∈ Finset.range b, P (s₀ * (4 : ZMod m) ^ k)) :
    ∀ s ∈ orbit4 m b s₀, P s := by
  intro s hs
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
  exact h k hk

private lemma isCyclotomicUnion_coset4 {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    (s : ZMod (orderOf a * n)) :
    IsCyclotomicUnion (orderOf a * n) (cyclotomicCoset4 (orderOf a * n) s) := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  intro x hx
  have heq := ZMod.cyclotomicCoset_eq_of_mem hcop4 hx
  rw [cyclotomicCoset4_def, cyclotomicCoset4_def, heq]

private lemma image_negTwo_coset4_eq {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    (s s' : ZMod (orderOf a * n)) (k : ℕ)
    (hk : (-2 : ZMod (orderOf a * n)) * s = s' * (4 : ZMod (orderOf a * n)) ^ k) :
    (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) (-2)) =
      cyclotomicCoset4 (orderOf a * n) s' := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  rw [image_negTwo_cyclotomicCoset4 hn a s, cyclotomicCoset4_def, cyclotomicCoset4_def]
  exact ZMod.cyclotomicCoset_eq_of_mem hcop4 ((ZMod.mem_cyclotomicCoset).mpr ⟨k, hk⟩)

private lemma image_negTwo_coset4_pair {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    (s s' : ZMod (orderOf a * n)) (k : ℕ)
    (hk : (-2 : ZMod (orderOf a * n)) * s = s' * (4 : ZMod (orderOf a * n)) ^ k) :
    (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) (-2)) =
        cyclotomicCoset4 (orderOf a * n) s' ∧
      (cyclotomicCoset4 (orderOf a * n) s').image (multiplier (orderOf a * n) (-2)) =
        cyclotomicCoset4 (orderOf a * n) s := by
  have h1 := image_negTwo_coset4_eq hn a s s' k hk
  refine ⟨h1, ?_⟩
  rw [← h1]
  exact image_negTwo_image_negTwo_cyclotomicCoset4 hn a s

private lemma fix_coset4_of_mem {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    (s : ZMod (orderOf a * n)) (k : ℕ)
    (hk : (-2 : ZMod (orderOf a * n)) * s = s * (4 : ZMod (orderOf a * n)) ^ k) :
    ∀ x ∈ cyclotomicCoset4 (orderOf a * n) s,
      (cyclotomicCoset4 (orderOf a * n) x).image (multiplier (orderOf a * n) (-2)) =
        cyclotomicCoset4 (orderOf a * n) x := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  intro x hx
  have heq := ZMod.cyclotomicCoset_eq_of_mem hcop4 hx
  rw [cyclotomicCoset4_def, heq, ← cyclotomicCoset4_def]
  exact image_negTwo_coset4_eq hn a s s k hk

private lemma eq_omegaSet_of_mem_card {n : ℕ} (hn : 0 < n) (a : GF4ˣ)
    (U : Finset (ZMod (orderOf a * n)))
    (hmem : ∀ s ∈ U, s.val % orderOf a = 1 % orderOf a)
    (hcard : U.card = n) :
    U = omegaSet n (orderOf a) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro s hs
    exact (mem_omegaSet_iff hn a s).mpr (hmem s hs)
  · rw [card_omegaSet hn a, hcard]

/-- Any odd-like duadic `a`-constacyclic code arising from a `μ_{-2}`-splitting is Hermitian
dual-containing. -/
theorem duadicCode_hermitianDualContaining
    {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
    {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    {X S₁ S₂ : Finset (ZMod (orderOf a * n))} (hsp : IsSplitting n a X S₁ S₂ (-2))
    {α : K} (hα : IsConstacyclicRoot n a α) :
    IsHermitianDualContaining
      (cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hsp.isUnion_S₁)) := by
  have hS₁_sub : S₁ ⊆ omegaSet n (orderOf a) := by
    rw [← hsp.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  rw [isHermitianDualContaining_iff_disjoint_negTwo hn a hα hS₁_sub hsp.isUnion_S₁, hsp.map_S₁]
  exact hsp.disjoint_S₁S₂

private lemma sparse_comp_X_pow_props (n : ℕ) {e : ℕ} (he : 0 < e)
    (p : GF4[X]) (T : Finset ℕ) (f : ℕ → GF4)
    (hp : p = ∑ j ∈ T, C (f j) * X ^ j)
    (hT_ne : T.Nonempty) (hf_ne : ∀ j ∈ T, f j ≠ 0)
    (hT_lt : ∀ j ∈ T, e * j < n) :
    (p.comp (X ^ e)).degree < (n : WithBot ℕ) ∧
    polyToCodeword n (p.comp (X ^ e)) ≠ 0 ∧
    (let _ := Classical.decEq GF4; hammingNorm (polyToCodeword n (p.comp (X ^ e)))) ≤ T.card := by
  classical
  have hcomp : p.comp (X ^ e) = ∑ j ∈ T, C (f j) * X ^ (e * j) := by
    rw [hp, Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
  have hsum_deg : ∀ S : Finset ℕ, S.Nonempty → (∀ j ∈ S, e * j < n) →
      (∑ j ∈ S, C (f j) * X ^ (e * j)).degree < (n : WithBot ℕ) := by
    intro S hSne hSlt
    induction S using Finset.induction_on with
    | empty => exact False.elim (Finset.not_nonempty_empty hSne)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have ha_deg : (C (f a) * X ^ (e * a)).degree < (n : WithBot ℕ) :=
        lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _)
          (Nat.cast_lt.mpr (hSlt a (Finset.mem_insert_self a s)))
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · simpa using ha_deg
      · have hs_deg := ih hs_ne fun j hj ↦ hSlt j (Finset.mem_insert_of_mem hj)
        exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ha_deg hs_deg)
  have hdeg_lt : (p.comp (X ^ e)).degree < (n : WithBot ℕ) := by
    rw [hcomp]
    exact hsum_deg T hT_ne hT_lt
  let w := polyToCodeword n (p.comp (X ^ e))
  have hcoeff_sum : ∀ k : ℕ,
      (p.comp (X ^ e)).coeff k = ∑ j ∈ T, (C (f j) * X ^ (e * j)).coeff k := by
    intro k
    rw [hcomp]
    simpa only [Polynomial.lcoeff_apply] using
      map_sum (Polynomial.lcoeff GF4 k) (fun j ↦ C (f j) * X ^ (e * j)) T
  have hw_coeff : ∀ i : Fin n, w i ≠ 0 → ∃ j ∈ T, e * j = i.1 := by
    intro i hi
    have hci : (p.comp (X ^ e)).coeff i.1 ≠ 0 := hi
    rw [hcoeff_sum] at hci
    obtain ⟨j, hjT, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hci
    rw [Polynomial.coeff_C_mul_X_pow] at hj_ne
    split_ifs at hj_ne with hij
    · exact ⟨j, hjT, hij.symm⟩
    · exact False.elim (hj_ne rfl)
  have hw_ne : w ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hT_ne
    let i₀ : Fin n := ⟨e * j₀, hT_lt j₀ hj₀⟩
    intro hw0
    have hi0 : w i₀ = 0 := by simp [hw0]
    have hc : w i₀ = f j₀ := by
      change (p.comp (X ^ e)).coeff (e * j₀) = f j₀
      rw [hcoeff_sum, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj_ne
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with heq
        · exfalso; exact hj_ne (Nat.eq_of_mul_eq_mul_left he heq.symm)
        · rfl
      · intro habs; exact False.elim (habs hj₀)
    rw [hi0] at hc
    exact hf_ne j₀ hj₀ hc.symm
  have hw_wt : hammingNorm w ≤ T.card := by
    change (Finset.univ.filter fun i : Fin n ↦ w i ≠ 0).card ≤ T.card
    have hsub : (Finset.univ.filter fun i : Fin n ↦ w i ≠ 0).image (fun i : Fin n ↦ i.1 / e) ⊆
        T := by
      intro j hj
      rw [Finset.mem_image] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      obtain ⟨j', hj'T, hij'⟩ := hw_coeff i (Finset.mem_filter.mp hi).2
      rw [← hij', Nat.mul_div_cancel_left _ he]
      exact hj'T
    have hinj : Set.InjOn (fun i : Fin n ↦ i.1 / e)
        (Finset.univ.filter fun i : Fin n ↦ w i ≠ 0 : Set (Fin n)) := by
      intro i₁ hi₁ i₂ hi₂ heq
      dsimp only at heq
      obtain ⟨j₁, _, hij₁⟩ := hw_coeff i₁ (Finset.mem_filter.mp hi₁).2
      obtain ⟨j₂, _, hij₂⟩ := hw_coeff i₂ (Finset.mem_filter.mp hi₂).2
      rw [← hij₁, ← hij₂, Nat.mul_div_cancel_left _ he, Nat.mul_div_cancel_left _ he] at heq
      exact Fin.ext (by rw [← hij₁, ← hij₂, heq])
    calc
      (Finset.univ.filter fun i : Fin n ↦ w i ≠ 0).card
          = ((Finset.univ.filter fun i : Fin n ↦ w i ≠ 0).image
              (fun i : Fin n ↦ i.1 / e)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ T.card := Finset.card_le_card hsub
  exact ⟨hdeg_lt, hw_ne, hw_wt⟩

private lemma aeval_comp_X_pow_eq_zero_of_mod {K : Type*} [Field K] [Algebra GF4 K]
    {m e q : ℕ} {α : K} (hαeq : (α ^ e) ^ q = 1) {g : GF4[X]}
    (R : Finset ℕ) (hgR : ∀ r ∈ R, Polynomial.aeval ((α ^ e) ^ r) g = 0)
    {s : ZMod m} (hsR : s.val % q ∈ R) :
    Polynomial.aeval (α ^ s.val) (g.comp (X ^ e)) = 0 := by
  rw [Polynomial.aeval_comp, map_pow, aeval_X]
  have hpow : (α ^ s.val) ^ e = (α ^ e) ^ (s.val % q) := by
    have hdiv : s.val = q * (s.val / q) + s.val % q := (Nat.div_add_mod s.val q).symm
    calc
      (α ^ s.val) ^ e = (α ^ e) ^ s.val := by rw [← pow_mul, mul_comm s.val e, pow_mul]
      _ = (α ^ e) ^ (q * (s.val / q) + s.val % q) := by nth_rw 1 [hdiv]
      _ = ((α ^ e) ^ q) ^ (s.val / q) * (α ^ e) ^ (s.val % q) := by rw [pow_add, pow_mul]
      _ = (α ^ e) ^ (s.val % q) := by rw [hαeq, one_pow, one_mul]
  rw [hpow]
  exact hgR _ hsR

private lemma aeval_pow_two_map_frobenius {K : Type*} [Field K] [Algebra GF4 K]
    (x : K) (p : GF4[X]) :
    Polynomial.aeval (x ^ 2) (p.map (frobenius GF4 2)) = (Polynomial.aeval x p) ^ 2 := by
  have hchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap GF4 K).injective 2
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.map_add, map_add, map_add, add_pow_char, ih₁, ih₂]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, aeval_C, map_pow, aeval_X,
      frobenius_def, map_pow, ← pow_mul, mul_comm 2 k, pow_mul]
    conv_rhs => rw [map_mul, aeval_C, map_pow, aeval_X, mul_pow]

private lemma gf4_add_self (z : GF4) : z + z = 0 := CharTwo.add_self_eq_zero z

private lemma gf4_omega_sq_add_omega : omega ^ 2 + omega = 1 := by
  calc omega ^ 2 + omega = (omega + 1) + omega := by rw [omega_sq]
    _ = (omega + omega) + 1 := by ring
    _ = 1 := by rw [gf4_add_self, zero_add]

private lemma gf4_omega_sq_sq : (omega ^ 2) ^ 2 = omega := by
  calc (omega ^ 2) ^ 2 = omega ^ 3 * omega := by ring
    _ = omega := by rw [omega_pow_three, one_mul]

private lemma gf4_omega_sq_ne_zero : omega ^ 2 ≠ 0 := pow_ne_zero 2 omega_ne_zero

end Example75Helpers

/-! ### Example `\ref{EX:1}` Part (1): `n = 75`, `a = ω`, `[[75, 3, d_o(C₁) ≥ 5]]₂` degenerate -/

section EX1Part1

private lemma splitting_75_omega_aux (t : ℕ) (ht : t = 3) :
    let X : Finset (ZMod (t * 75)) := cyclotomicCoset4 (t * 75) 25
    let S₁ : Finset (ZMod (t * 75)) :=
      cyclotomicCoset4 (t * 75) 1 ∪ cyclotomicCoset4 (t * 75) 10
    let S₂ : Finset (ZMod (t * 75)) :=
      cyclotomicCoset4 (t * 75) 7 ∪ cyclotomicCoset4 (t * 75) 55
    X = orbit4 (t * 75) 3 25 ∧
    S₁ = orbit4 (t * 75) 30 1 ∪ orbit4 (t * 75) 6 10 ∧
    S₂ = orbit4 (t * 75) 30 7 ∪ orbit4 (t * 75) 6 55 ∧
    X.card = 3 := by
  subst ht
  have hc25 : cyclotomicCoset4 (3 * 75) 25 = orbit4 (3 * 75) 3 25 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 25 (by decide)
  have hc1 : cyclotomicCoset4 (3 * 75) 1 = orbit4 (3 * 75) 30 1 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 1 (by decide)
  have hc10 : cyclotomicCoset4 (3 * 75) 10 = orbit4 (3 * 75) 6 10 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 10 (by decide)
  have hc7 : cyclotomicCoset4 (3 * 75) 7 = orbit4 (3 * 75) 30 7 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 7 (by decide)
  have hc55 : cyclotomicCoset4 (3 * 75) 55 = orbit4 (3 * 75) 6 55 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 55 (by decide)
  refine ⟨hc25, by rw [hc1, hc10], by rw [hc7, hc55], ?_⟩
  rw [hc25]; decide

private lemma splitting_75_omega :
    let X := cyclotomicCoset4 (orderOf omegaUnit * 75) 25
    let S₁ :=
      cyclotomicCoset4 (orderOf omegaUnit * 75) 1 ∪
        cyclotomicCoset4 (orderOf omegaUnit * 75) 10
    let S₂ :=
      cyclotomicCoset4 (orderOf omegaUnit * 75) 7 ∪
        cyclotomicCoset4 (orderOf omegaUnit * 75) 55
    IsSplitting 75 omegaUnit X S₁ S₂ (-2) ∧
    X.card = 3 ∧
    (∀ j ∈ Finset.range 24,
      ((28 + (j : ℤ) * 3 : ℤ) : ZMod (orderOf omegaUnit * 75)) ∈ S₁ ∪ S₂) ∧
    (∀ s ∈ S₁ ∪ X, s.val % 15 ∈ ({1, 4, 10} : Finset ℕ)) := by
  have hn : Odd 75 := ⟨37, rfl⟩
  have hcop4 := coprime_four_orderOf_mul hn omegaUnit
  have hcop2 : Nat.Coprime 2 (orderOf omegaUnit * 75) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num)] at hcop4
    exact hcop4
  obtain ⟨hX_eq, hS₁_eq, hS₂_eq, hX_card⟩ :=
    splitting_75_omega_aux (orderOf omegaUnit) orderOf_omegaUnit
  have hsub : ∀ {t : ℕ}, t = 3 →
      let oX := orbit4 (t * 75) 3 25
      let oS₁ := orbit4 (t * 75) 30 1 ∪ orbit4 (t * 75) 6 10
      let oS₂ := orbit4 (t * 75) 30 7 ∪ orbit4 (t * 75) 6 55
      (∀ s ∈ oX ∪ oS₁ ∪ oS₂, s.val % t = 1 % t) ∧
      (oX ∪ oS₁ ∪ oS₂).card = 75 ∧
      Disjoint oX oS₁ ∧ Disjoint oX oS₂ ∧ Disjoint oS₁ oS₂ ∧
      (-2 : ZMod (t * 75)) * 1 = 7 * (4 : ZMod (t * 75)) ^ 3 ∧
      (-2 : ZMod (t * 75)) * 10 = 55 * (4 : ZMod (t * 75)) ^ 2 ∧
      (-2 : ZMod (t * 75)) * 25 = 25 * (4 : ZMod (t * 75)) ^ 2 ∧
      (∀ j ∈ Finset.range 24, ((28 + (j : ℤ) * 3 : ℤ) : ZMod (t * 75)) ∈ oS₁ ∪ oS₂) ∧
      (∀ s ∈ oS₁ ∪ oX, s.val % 15 ∈ ({1, 4, 10} : Finset ℕ)) := by
    intro t ht
    subst ht
    intro oX oS₁ oS₂
    have hmem_X : ∀ s ∈ oX, s.val % 3 = 1 % 3 :=
      forall_orbit4_of_range (P := fun s : ZMod (3 * 75) ↦ s.val % 3 = 1 % 3) (by decide)
    have hmem_1 : ∀ s ∈ oS₁, s.val % 3 = 1 % 3 := fun s hs ↦ by
      rcases Finset.mem_union.mp hs with h1 | h10
      · exact forall_orbit4_of_range (P := fun s : ZMod (3 * 75) ↦ s.val % 3 = 1 % 3)
          (by decide) s h1
      · exact forall_orbit4_of_range (P := fun s : ZMod (3 * 75) ↦ s.val % 3 = 1 % 3)
          (by decide) s h10
    have hmem_2 : ∀ s ∈ oS₂, s.val % 3 = 1 % 3 := fun s hs ↦ by
      rcases Finset.mem_union.mp hs with h7 | h55
      · exact forall_orbit4_of_range (P := fun s : ZMod (3 * 75) ↦ s.val % 3 = 1 % 3)
          (by decide) s h7
      · exact forall_orbit4_of_range (P := fun s : ZMod (3 * 75) ↦ s.val % 3 = 1 % 3)
          (by decide) s h55
    have hmem : ∀ s ∈ oX ∪ oS₁ ∪ oS₂, s.val % 3 = 1 % 3 := by
      intro s hs
      rcases Finset.mem_union.mp hs with hs1 | hs2
      · rcases Finset.mem_union.mp hs1 with hsX | hsS1
        · exact hmem_X s hsX
        · exact hmem_1 s hsS1
      · exact hmem_2 s hs2
    have hd1 : Disjoint oX oS₁ := by decide
    have hd2 : Disjoint oX oS₂ := by decide
    have hd12 : Disjoint oS₁ oS₂ := by decide
    have hoX_card : oX.card = 3 := by decide
    have hoS₁_card : oS₁.card = 36 := by decide
    have hoS₂_card : oS₂.card = 36 := by decide
    have hcard : (oX ∪ oS₁ ∪ oS₂).card = 75 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, hd12⟩),
        Finset.card_union_of_disjoint hd1, hoX_card, hoS₁_card, hoS₂_card]
    have hbch_mem : ∀ j ∈ Finset.range 24,
        (fun x : ZMod (3 * 75) ↦ x ∈ oS₁ ∨ x ∈ oS₂)
          ((28 + (j : ℤ) * 3 : ℤ) : ZMod (3 * 75)) := by decide
    have hbch : ∀ j ∈ Finset.range 24,
        ((28 + (j : ℤ) * 3 : ℤ) : ZMod (3 * 75)) ∈ oS₁ ∪ oS₂ :=
      fun j hj ↦ Finset.mem_union.mpr (hbch_mem j hj)
    have hmod15_sub : ∀ s ∈ oS₁ ∪ oX, s.val % 15 ∈ ({1, 4, 10} : Finset ℕ) := fun s hs ↦ by
      rcases Finset.mem_union.mp hs with hs1 | hsX
      · rcases Finset.mem_union.mp hs1 with h1 | h10
        · exact forall_orbit4_of_range
            (P := fun s : ZMod (3 * 75) ↦ s.val % 15 ∈ ({1, 4, 10} : Finset ℕ)) (by decide) s h1
        · exact forall_orbit4_of_range
            (P := fun s : ZMod (3 * 75) ↦ s.val % 15 ∈ ({1, 4, 10} : Finset ℕ)) (by decide) s h10
      · exact forall_orbit4_of_range
          (P := fun s : ZMod (3 * 75) ↦ s.val % 15 ∈ ({1, 4, 10} : Finset ℕ)) (by decide) s hsX
    refine ⟨hmem, hcard, hd1, hd2, hd12, by decide, by decide, by decide, hbch, hmod15_sub⟩
  obtain ⟨hmem_O, hcard_O, hdisj_1, hdisj_2, hdisj_12, hk1, hk10, hk25, hbch, hmod15⟩ :=
    hsub orderOf_omegaUnit
  simp only [← hX_eq, ← hS₁_eq, ← hS₂_eq] at hmem_O hcard_O hdisj_1 hdisj_2 hdisj_12 hbch hmod15
  have hp1 := image_negTwo_coset4_pair hn omegaUnit 1 7 3 hk1
  have hp10 := image_negTwo_coset4_pair hn omegaUnit 10 55 2 hk10
  have : NeZero (orderOf omegaUnit * 75) := neZero_orderOf_mul hn.pos omegaUnit
  refine ⟨?_, hX_card, hbch, hmod15⟩
  refine
    { coprime_mul := hcop2
      isUnion_X := isCyclotomicUnion_coset4 hn omegaUnit 25
      isUnion_S₁ := isCyclotomicUnion_union (isCyclotomicUnion_coset4 hn omegaUnit 1)
        (isCyclotomicUnion_coset4 hn omegaUnit 10)
      isUnion_S₂ := isCyclotomicUnion_union (isCyclotomicUnion_coset4 hn omegaUnit 7)
        (isCyclotomicUnion_coset4 hn omegaUnit 55)
      union_eq := eq_omegaSet_of_mem_card (by decide) omegaUnit _ hmem_O hcard_O
      nonempty_X := ZMod.cyclotomicCoset_nonempty _ _ _
      nonempty_S₁ := (ZMod.cyclotomicCoset_nonempty _ _ _).mono Finset.subset_union_left
      nonempty_S₂ := (ZMod.cyclotomicCoset_nonempty _ _ _).mono Finset.subset_union_left
      disjoint_XS₁ := hdisj_1
      disjoint_XS₂ := hdisj_2
      disjoint_S₁S₂ := hdisj_12
      map_S₁ := by rw [Finset.image_union, hp1.1, hp10.1]
      map_S₂ := by rw [Finset.image_union, hp1.2, hp10.2]
      fix_coset := fix_coset4_of_mem hn omegaUnit 25 2 hk25 }

private noncomputable def quad75A : GF4[X] := X ^ 2 + X + C omega
private noncomputable def quad75B : GF4[X] := X ^ 2 + C omega * X + C omega
private noncomputable def gen75A : GF4[X] := (X + C (omega ^ 2)) * quad75A
private noncomputable def gen75B : GF4[X] := (X + C (omega ^ 2)) * quad75B

private noncomputable def coeff4 (c0 c1 c2 c3 : GF4) : ℕ → GF4
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | 3 => c3
  | _ => 0

private lemma gen75A_expand :
    gen75A = C 1 * X ^ 0 + C 1 * X ^ 1 + C omega * X ^ 2 + C 1 * X ^ 3 := by
  have hw21 : omega ^ 2 + 1 = omega := by
    calc omega ^ 2 + 1 = (omega + 1) + 1 := by rw [omega_sq]
      _ = omega + (1 + 1) := by ring
      _ = omega := by rw [gf4_add_self, add_zero]
  calc gen75A
      = X ^ 3 + C (omega ^ 2 + 1) * X ^ 2 + C (omega ^ 2 + omega) * X + C (omega ^ 3) := by
        dsimp only [gen75A, quad75A]; simp only [map_add, map_pow, map_one]; ring
    _ = C 1 * X ^ 0 + C 1 * X ^ 1 + C omega * X ^ 2 + C 1 * X ^ 3 := by
        rw [hw21, gf4_omega_sq_add_omega, omega_pow_three, map_one]; ring

private lemma gen75B_expand :
    gen75B = C 1 * X ^ 0 + C (omega ^ 2) * X ^ 1 + C 1 * X ^ 2 + C 1 * X ^ 3 := by
  have hw_add : omega ^ 3 + omega = omega ^ 2 := by
    rw [omega_pow_three, add_comm 1 omega, ← omega_sq]
  calc gen75B
      = X ^ 3 + C (omega ^ 2 + omega) * X ^ 2 + C (omega ^ 3 + omega) * X + C (omega ^ 3) := by
        dsimp only [gen75B, quad75B]; simp only [map_add, map_pow]; ring
    _ = C 1 * X ^ 0 + C (omega ^ 2) * X ^ 1 + C 1 * X ^ 2 + C 1 * X ^ 3 := by
        rw [gf4_omega_sq_add_omega, hw_add, omega_pow_three, map_one]; ring

private lemma prod_quad75_eq :
    (X + C (omega ^ 2)) * quad75A * quad75B = X ^ 5 - C omega := by
  have hq : quad75A * quad75B =
      X ^ 4 + C (omega ^ 2) * X ^ 3 + C omega * X ^ 2 + X + C (omega ^ 2) := by
    have hc2 : omega + omega + omega = omega := by rw [gf4_add_self, zero_add]
    calc quad75A * quad75B
        = X ^ 4 + C (omega + 1) * X ^ 3 + C (omega + omega + omega) * X ^ 2 +
            C (omega ^ 2 + omega) * X + C (omega ^ 2) := by
          dsimp only [quad75A, quad75B]; simp only [map_add, map_pow, map_one]; ring
      _ = X ^ 4 + C (omega ^ 2) * X ^ 3 + C omega * X ^ 2 + X + C (omega ^ 2) := by
          rw [← omega_sq, hc2, gf4_omega_sq_add_omega, map_one, one_mul]
  have hw4 : omega ^ 4 = omega := by
    calc omega ^ 4 = omega ^ 3 * omega := by ring
      _ = omega := by rw [omega_pow_three, one_mul]
  calc (X + C (omega ^ 2)) * quad75A * quad75B
      = (X + C (omega ^ 2)) * (quad75A * quad75B) := by ring
    _ = X ^ 5 + C (omega ^ 2 + omega ^ 2) * X ^ 4 + C (omega + omega ^ 4) * X ^ 3 +
          C (1 + omega ^ 3) * X ^ 2 + C (omega ^ 2 + omega ^ 2) * X + C (omega ^ 4) := by
        rw [hq]; simp only [map_add, map_pow, map_one]; ring
    _ = X ^ 5 - C omega := by
        rw [gf4_add_self (omega ^ 2), hw4, gf4_add_self omega, omega_pow_three, gf4_add_self 1,
          map_zero, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero,
          add_zero, sub_eq_add_neg, ← map_neg, CharTwo.neg_eq]

/-- **Example `\ref{EX:1}` Part (1)**: For `n = 75` and `a = ω`, `X = Z(25)`, `S₁ = Z(1) ∪ Z(10)`,
and `S₂ = Z(7) ∪ Z(55)` form a `μ_{-2}`-splitting of `Ω_ω` modulo `225` with `|X| = 3`. For any
constacyclic root `α`, the resulting odd-like code `C₁` and even-like subcode `D₁` satisfy
`d(D₁) ≤ 4` and `d(C₁) ≤ 4`, whereas the binary stabilizer code `Q₁ := crssStabilizerCode hC` has
parameters `[[75, 3, d_o(C₁)]]₂` with `5 ≤ Q₁.minDist`, and is unconditionally degenerate. -/
theorem example_EX1_part1 :
    let X := cyclotomicCoset4 (orderOf omegaUnit * 75) 25
    let S₁ :=
      cyclotomicCoset4 (orderOf omegaUnit * 75) 1 ∪
        cyclotomicCoset4 (orderOf omegaUnit * 75) 10
    let S₂ :=
      cyclotomicCoset4 (orderOf omegaUnit * 75) 7 ∪
        cyclotomicCoset4 (orderOf omegaUnit * 75) 55
    ∃ (hsp : IsSplitting 75 omegaUnit X S₁ S₂ (-2)),
      X.card = 3 ∧
      ∀ {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
        {α : K} (hα : IsConstacyclicRoot 75 omegaUnit α),
        let hS₁X := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_X
        let C₁ := cyclicCodeOfGenPoly 75 (genPolyOfSet (by decide) omegaUnit hα hsp.isUnion_S₁)
        let D₁ := cyclicCodeOfGenPoly 75 (genPolyOfSet (by decide) omegaUnit hα hS₁X)
        let hC : IsHermitianDualContaining C₁ :=
          duadicCode_hermitianDualContaining ⟨37, rfl⟩ omegaUnit hsp hα
        let Q₁ := crssStabilizerCode hC
        Q₁.logicalDim = 3 ∧
        Q₁.minDist = oddLikeMinWeight C₁ D₁ ∧
        5 ≤ Q₁.minDist ∧
        (let _ := Classical.decEq GF4; (D₁ : Set (Fin 75 → GF4)).hammingMinDist) ≤ 4 ∧
        (let _ := Classical.decEq GF4; (C₁ : Set (Fin 75 → GF4)).hammingMinDist) ≤ 4 ∧
        Q₁.IsDegenerate := by
  classical
  intro X S₁ S₂
  obtain ⟨hsp, hX_card, hbch, hmod15⟩ := splitting_75_omega
  refine ⟨hsp, hX_card, ?_⟩
  intro K _ _ _ α hα hS₁X C₁ D₁ hC Q₁
  have hn : Odd 75 := ⟨37, rfl⟩
  have hT2 := duadicCode_properties hn omegaUnit hsp hα
  rcases hT2 with ⟨_, ⟨hC_dim, _, hD_dim, _⟩, _, ⟨hdual, hCE, _⟩, ⟨hsq, _⟩⟩
  obtain ⟨hD1_dual, _, _⟩ := hdual rfl
  change hermitianDual D₁ = C₁ at hD1_dual
  have hS₁₂ := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_S₂
  let E := cyclicCodeOfGenPoly 75 (genPolyOfSet hn.pos omegaUnit hα hS₁₂)
  have hCE_eq :
      C₁ ⊓ cyclicCodeOfGenPoly 75 (genPolyOfSet hn.pos omegaUnit hα hsp.isUnion_S₂) = E := hCE
  change (↑(C₁ ⊓ cyclicCodeOfGenPoly 75 (genPolyOfSet hn.pos omegaUnit hα hsp.isUnion_S₂)) :
    Set (Fin 75 → GF4)).hammingMinDist ≤ oddLikeMinWeight C₁ D₁ ^ 2 at hsq
  rw [hCE_eq] at hsq
  have hC_dual_eq : hermitianDual C₁ = D₁ := by
    rw [← hD1_dual, hermitianDual_hermitianDual]
  have hD_le_C : D₁ ≤ C₁ := by
    rw [← hC_dual_eq]; exact hC
  have hC_dual_ne : hermitianDual C₁ ≠ C₁ := by
    rw [hC_dual_eq]
    intro heq
    have hdim := congrArg (fun M : LinearCode GF4 (Fin 75) ↦ Module.finrank GF4 M) heq
    rw [hD_dim, hC_dim, hX_card] at hdim
    omega
  have hS₁₂_sub : S₁ ∪ S₂ ⊆ omegaSet 75 (orderOf omegaUnit) := by
    rw [union_sdiff_eq_sdiff_of_splitting hsp]; exact Finset.sdiff_subset
  have hE_ne : E ≠ ⊥ := by
    intro hbot
    have hdim := congrArg (fun M : LinearCode GF4 (Fin 75) ↦ Module.finrank GF4 M) hbot
    rw [finrank_cyclicCodeOfGenPoly_genPolyOfSet hn.pos omegaUnit hα hS₁₂_sub hS₁₂,
      union_sdiff_eq_sdiff_of_splitting hsp,
      Finset.card_sdiff_of_subset (by
        rw [← hsp.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left),
      card_omegaSet hn.pos omegaUnit, hX_card, finrank_bot] at hdim
    omega
  have hE_bch : 25 ≤ (E : Set (Fin 75 → GF4)).hammingMinDist := by
    refine le_hammingMinDist_constacyclic_bch hn omegaUnit hα hE_ne (by decide : 2 ≤ 25) ⟨28, ?_⟩
    intro j hj
    rw [Finset.mem_range] at hj
    rw [definingSet_genPolyOfSet hn.pos omegaUnit hα hS₁₂_sub hS₁₂]
    have hj' := hbch j (Finset.mem_range.mpr (by omega))
    change ((28 + (j : ℤ) * 3 : ℤ) : ZMod (orderOf omegaUnit * 75)) ∈ S₁ ∪ S₂ at hj'
    simpa [orderOf_omegaUnit] using hj'
  have hQ₁_dim : Q₁.logicalDim = 3 := by
    rw [logicalDim_crssStabilizerCode, hC_dim, hX_card]
  have hQ₁_dist : Q₁.minDist = oddLikeMinWeight C₁ D₁ := by
    rw [minDist_crssStabilizerCode_of_ne hC hC_dual_ne, hC_dual_eq, oddLikeMinWeight_def]
  have h5_le_Q₁ : 5 ≤ Q₁.minDist := by
    have h25_le : 25 ≤ Q₁.minDist ^ 2 := by
      rw [hQ₁_dist]
      exact le_trans hE_bch hsq
    nlinarith
  have hm225 : orderOf omegaUnit * 75 = 225 := by rw [orderOf_omegaUnit]
  have hα225 : α ^ 225 = 1 := hm225 ▸ hα.1.pow_eq_one
  let β : K := α ^ 15
  have hβ5 : β ^ 5 = algebraMap GF4 K omega := by
    dsimp only [β]; rw [← pow_mul, show 15 * 5 = 75 by decide, hα.2, coe_omegaUnit]
  have hβ10 : β ^ 10 = algebraMap GF4 K (omega ^ 2) := by
    rw [show (10 : ℕ) = 5 * 2 by decide, pow_mul, hβ5, map_pow]
  have hβ15 : β ^ 15 = 1 := by
    dsimp only [β]; rw [← pow_mul, show 15 * 15 = 225 by decide, hα225]
  have hlin10 : Polynomial.aeval (β ^ 10) (Polynomial.X + C (omega ^ 2) : GF4[X]) = 0 := by
    have hchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap GF4 K).injective 2
    rw [map_add, aeval_X, aeval_C, hβ10, CharTwo.add_self_eq_zero]
  have hprod_ev :
      Polynomial.aeval β (Polynomial.X + C (omega ^ 2) : GF4[X]) *
        (Polynomial.aeval β quad75A * Polynomial.aeval β quad75B) = 0 := by
    rw [← mul_assoc, ← map_mul, ← map_mul, prod_quad75_eq, map_sub, map_pow, aeval_X, aeval_C,
      hβ5, sub_self]
  have hlin1_ne : Polynomial.aeval β (Polynomial.X + C (omega ^ 2) : GF4[X]) ≠ 0 := by
    intro h0
    rw [map_add, aeval_X, aeval_C] at h0
    have hβ_eq : β = algebraMap GF4 K (omega ^ 2) := by
      have hchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap GF4 K).injective 2
      have := congrArg (· + algebraMap GF4 K (omega ^ 2)) h0
      rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
    have hβ3 : β ^ 3 = 1 := by
      rw [hβ_eq, ← map_pow, ← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, omega_pow_three,
        one_pow, map_one]
    have h45 : α ^ 45 = 1 := by
      calc α ^ 45 = (α ^ 15) ^ 3 := by rw [← pow_mul]
        _ = 1 := hβ3
    have hdvd := hα.1.dvd_of_pow_eq_one 45 h45
    rw [hm225] at hdvd
    omega
  have hquad_zero : Polynomial.aeval β quad75A = 0 ∨ Polynomial.aeval β quad75B = 0 :=
    mul_eq_zero.mp ((mul_eq_zero.mp hprod_ev).resolve_left hlin1_ne)
  have hD₁_witness : ∃ w ∈ D₁, w ≠ 0 ∧ hammingNorm w ≤ 4 := by
    have hgen_witness : ∀ (g : GF4[X]) (f : ℕ → GF4),
        g = ∑ j ∈ ({0, 1, 2, 3} : Finset ℕ), C (f j) * Polynomial.X ^ j →
        (∀ j ∈ ({0, 1, 2, 3} : Finset ℕ), f j ≠ 0) →
        Polynomial.aeval (β ^ 1) g = 0 →
        Polynomial.aeval (β ^ 4) g = 0 →
        Polynomial.aeval (β ^ 10) g = 0 →
        ∃ w ∈ D₁, w ≠ 0 ∧ hammingNorm w ≤ 4 := by
      intro g f hg hf hg1 hg4 hg10
      obtain ⟨hdeg, hw_ne, hw_wt⟩ := sparse_comp_X_pow_props 75
        (by decide : 0 < 15) g {0, 1, 2, 3} f hg (by decide) hf fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl | rfl <;> decide
      have hgR : ∀ r ∈ ({1, 4, 10} : Finset ℕ), Polynomial.aeval (β ^ r) g = 0 := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;> assumption
      have hw_mem : polyToCodeword 75 (g.comp (Polynomial.X ^ 15)) ∈ D₁ := by
        change polyToCodeword 75 (g.comp (Polynomial.X ^ 15)) ∈
          cyclicCodeOfGenPoly 75 (genPolyOfSet hn.pos omegaUnit hα hS₁X)
        rw [mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn omegaUnit hα,
          codewordToPoly_polyToCodeword_of_degree_lt hdeg]
        intro s hs
        exact aeval_comp_X_pow_eq_zero_of_mod hβ15 {1, 4, 10} hgR
          (hmod15 s hs)
      exact ⟨_, hw_mem, hw_ne, hw_wt.trans (by decide)⟩
    have hsum4 : ∀ c0 c1 c2 c3 : GF4,
        ∑ j ∈ ({0, 1, 2, 3} : Finset ℕ), C (coeff4 c0 c1 c2 c3 j) * Polynomial.X ^ j =
          C c0 * Polynomial.X ^ 0 + C c1 * Polynomial.X ^ 1 + C c2 * Polynomial.X ^ 2 +
            C c3 * Polynomial.X ^ 3 := by
      intro c0 c1 c2 c3
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only [coeff4]
      simp only [add_assoc]
    rcases hquad_zero with hA | hB
    · have hgA : gen75A =
          ∑ j ∈ ({0, 1, 2, 3} : Finset ℕ), C (coeff4 1 1 omega 1 j) * Polynomial.X ^ j := by
        rw [hsum4, gen75A_expand]
      have hfA : ∀ j ∈ ({0, 1, 2, 3} : Finset ℕ), coeff4 1 1 omega 1 j ≠ 0 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · exact one_ne_zero
        · exact one_ne_zero
        · exact omega_ne_zero
        · exact one_ne_zero
      have h1 : Polynomial.aeval (β ^ 1) gen75A = 0 := by
        rw [pow_one, gen75A, map_mul, hA, mul_zero]
      have h4 : Polynomial.aeval (β ^ 4) gen75A = 0 := by
        rw [gen75A, map_mul, ← aeval_pow_four quad75A, hA, zero_pow (by decide), mul_zero]
      have h10 : Polynomial.aeval (β ^ 10) gen75A = 0 := by
        rw [gen75A, map_mul, hlin10, zero_mul]
      exact hgen_witness gen75A (coeff4 1 1 omega 1) hgA hfA h1 h4 h10
    · have hgB : gen75B =
          ∑ j ∈ ({0, 1, 2, 3} : Finset ℕ),
            C (coeff4 1 (omega ^ 2) 1 1 j) * Polynomial.X ^ j := by
        rw [hsum4, gen75B_expand]
      have hfB : ∀ j ∈ ({0, 1, 2, 3} : Finset ℕ), coeff4 1 (omega ^ 2) 1 1 j ≠ 0 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · exact one_ne_zero
        · exact gf4_omega_sq_ne_zero
        · exact one_ne_zero
        · exact one_ne_zero
      have h1 : Polynomial.aeval (β ^ 1) gen75B = 0 := by
        rw [pow_one, gen75B, map_mul, hB, mul_zero]
      have h4 : Polynomial.aeval (β ^ 4) gen75B = 0 := by
        rw [gen75B, map_mul, ← aeval_pow_four quad75B, hB, zero_pow (by decide), mul_zero]
      have h10 : Polynomial.aeval (β ^ 10) gen75B = 0 := by
        rw [gen75B, map_mul, hlin10, zero_mul]
      exact hgen_witness gen75B (coeff4 1 (omega ^ 2) 1 1) hgB hfB h1 h4 h10
  obtain ⟨w, hwD₁, hw_ne, hw_le⟩ := hD₁_witness
  have hdD₁_le : (D₁ : Set (Fin 75 → GF4)).hammingMinDist ≤ 4 :=
    (Set.hammingMinDist_le_hammingNorm D₁.zero_mem hwD₁ hw_ne).trans hw_le
  have hdC₁_le : (C₁ : Set (Fin 75 → GF4)).hammingMinDist ≤ 4 :=
    (Set.hammingMinDist_le_hammingNorm C₁.zero_mem (hD_le_C hwD₁) hw_ne).trans hw_le
  have hQ₁_deg : Q₁.IsDegenerate := by
    rw [isDegenerate_crssStabilizerCode_iff hC, hC_dual_eq]
    exact ⟨w, hwD₁, hw_ne, lt_of_le_of_lt hw_le (Nat.lt_of_lt_of_le (by decide : 4 < 5) h5_le_Q₁)⟩
  exact ⟨hQ₁_dim, hQ₁_dist, h5_le_Q₁, hdD₁_le, hdC₁_le, hQ₁_deg⟩

end EX1Part1

/-! ### Example `\ref{EX:1}` Part (2): `n = 75`, `a = 1`, `7 ≤ d(C₁) ≤ 8` and `5 ≤ Q₁.minDist` -/

section EX1Part2

private lemma splitting_75_one_aux (t : ℕ) (ht : t = 1) :
    let X : Finset (ZMod (t * 75)) :=
      cyclotomicCoset4 (t * 75) 0 ∪ cyclotomicCoset4 (t * 75) 25 ∪
        cyclotomicCoset4 (t * 75) 50
    let S₁ : Finset (ZMod (t * 75)) :=
      cyclotomicCoset4 (t * 75) 1 ∪ cyclotomicCoset4 (t * 75) 2 ∪
        cyclotomicCoset4 (t * 75) 3 ∪ cyclotomicCoset4 (t * 75) 5 ∪
        cyclotomicCoset4 (t * 75) 10 ∪ cyclotomicCoset4 (t * 75) 15
    let S₂ : Finset (ZMod (t * 75)) :=
      cyclotomicCoset4 (t * 75) 6 ∪ cyclotomicCoset4 (t * 75) 7 ∪
        cyclotomicCoset4 (t * 75) 11 ∪ cyclotomicCoset4 (t * 75) 30 ∪
        cyclotomicCoset4 (t * 75) 35 ∪ cyclotomicCoset4 (t * 75) 55
    X = orbit4 (t * 75) 1 0 ∪ orbit4 (t * 75) 1 25 ∪ orbit4 (t * 75) 1 50 ∧
    S₁ = orbit4 (t * 75) 10 1 ∪ orbit4 (t * 75) 10 2 ∪
      orbit4 (t * 75) 10 3 ∪ orbit4 (t * 75) 2 5 ∪
      orbit4 (t * 75) 2 10 ∪ orbit4 (t * 75) 2 15 ∧
    S₂ = orbit4 (t * 75) 10 6 ∪ orbit4 (t * 75) 10 7 ∪
      orbit4 (t * 75) 10 11 ∪ orbit4 (t * 75) 2 30 ∪
      orbit4 (t * 75) 2 35 ∪ orbit4 (t * 75) 2 55 ∧
    X.card = 3 := by
  subst ht
  have hc0 : cyclotomicCoset4 (1 * 75) 0 = orbit4 (1 * 75) 1 0 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 0 (by decide)
  have hc25 : cyclotomicCoset4 (1 * 75) 25 = orbit4 (1 * 75) 1 25 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 25 (by decide)
  have hc50 : cyclotomicCoset4 (1 * 75) 50 = orbit4 (1 * 75) 1 50 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 50 (by decide)
  have hc1 : cyclotomicCoset4 (1 * 75) 1 = orbit4 (1 * 75) 10 1 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 1 (by decide)
  have hc2 : cyclotomicCoset4 (1 * 75) 2 = orbit4 (1 * 75) 10 2 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 2 (by decide)
  have hc3 : cyclotomicCoset4 (1 * 75) 3 = orbit4 (1 * 75) 10 3 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 3 (by decide)
  have hc5 : cyclotomicCoset4 (1 * 75) 5 = orbit4 (1 * 75) 2 5 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 5 (by decide)
  have hc10 : cyclotomicCoset4 (1 * 75) 10 = orbit4 (1 * 75) 2 10 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 10 (by decide)
  have hc15 : cyclotomicCoset4 (1 * 75) 15 = orbit4 (1 * 75) 2 15 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 15 (by decide)
  have hc6 : cyclotomicCoset4 (1 * 75) 6 = orbit4 (1 * 75) 10 6 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 6 (by decide)
  have hc7 : cyclotomicCoset4 (1 * 75) 7 = orbit4 (1 * 75) 10 7 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 7 (by decide)
  have hc11 : cyclotomicCoset4 (1 * 75) 11 = orbit4 (1 * 75) 10 11 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 11 (by decide)
  have hc30 : cyclotomicCoset4 (1 * 75) 30 = orbit4 (1 * 75) 2 30 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 30 (by decide)
  have hc35 : cyclotomicCoset4 (1 * 75) 35 = orbit4 (1 * 75) 2 35 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 35 (by decide)
  have hc55 : cyclotomicCoset4 (1 * 75) 55 = orbit4 (1 * 75) 2 55 :=
    cyclotomicCoset4_eq_orbit4 (by decide) 55 (by decide)
  refine ⟨by rw [hc0, hc25, hc50], by rw [hc1, hc2, hc3, hc5, hc10, hc15],
    by rw [hc6, hc7, hc11, hc30, hc35, hc55], ?_⟩
  rw [hc0, hc25, hc50]; decide

private lemma splitting_75_one :
    let X :=
      cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 0 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 25 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 50
    let S₁ :=
      cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 1 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 2 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 3 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 5 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 10 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 15
    let S₂ :=
      cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 6 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 7 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 11 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 30 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 35 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 55
    IsSplitting 75 1 X S₁ S₂ (-2) ∧
    X.card = 3 ∧
    (∀ j ∈ Finset.range 6, ((15 + (j : ℤ) * 1 : ℤ) : ZMod (orderOf (1 : GF4ˣ) * 75)) ∈ S₁) ∧
    (∀ j ∈ Finset.range 24,
      ((1 + (j : ℤ) * 1 : ℤ) : ZMod (orderOf (1 : GF4ˣ) * 75)) ∈ S₁ ∪ S₂) ∧
    (∀ s ∈ S₁ ∪ X, s.val % 15 ∈ ({0, 1, 2, 3, 4, 5, 8, 10, 12} : Finset ℕ)) := by
  have hn : Odd 75 := ⟨37, rfl⟩
  have hcop4 := coprime_four_orderOf_mul hn 1
  have hcop2 : Nat.Coprime 2 (orderOf (1 : GF4ˣ) * 75) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num)] at hcop4
    exact hcop4
  obtain ⟨hX_eq, hS₁_eq, hS₂_eq, hX_card⟩ :=
    splitting_75_one_aux (orderOf (1 : GF4ˣ)) orderOf_one
  have hsub : ∀ {t : ℕ}, t = 1 →
      let oX := orbit4 (t * 75) 1 0 ∪ orbit4 (t * 75) 1 25 ∪ orbit4 (t * 75) 1 50
      let oS₁ := orbit4 (t * 75) 10 1 ∪ orbit4 (t * 75) 10 2 ∪
        orbit4 (t * 75) 10 3 ∪ orbit4 (t * 75) 2 5 ∪
        orbit4 (t * 75) 2 10 ∪ orbit4 (t * 75) 2 15
      let oS₂ := orbit4 (t * 75) 10 6 ∪ orbit4 (t * 75) 10 7 ∪
        orbit4 (t * 75) 10 11 ∪ orbit4 (t * 75) 2 30 ∪
        orbit4 (t * 75) 2 35 ∪ orbit4 (t * 75) 2 55
      (∀ s ∈ oX ∪ oS₁ ∪ oS₂, s.val % t = 1 % t) ∧
      (oX ∪ oS₁ ∪ oS₂).card = 75 ∧
      Disjoint oX oS₁ ∧ Disjoint oX oS₂ ∧ Disjoint oS₁ oS₂ ∧
      (-2 : ZMod (t * 75)) * 1 = 7 * (4 : ZMod (t * 75)) ^ 3 ∧
      (-2 : ZMod (t * 75)) * 2 = 11 * (4 : ZMod (t * 75)) ^ 8 ∧
      (-2 : ZMod (t * 75)) * 3 = 6 * (4 : ZMod (t * 75)) ^ 5 ∧
      (-2 : ZMod (t * 75)) * 5 = 35 * (4 : ZMod (t * 75)) ^ 1 ∧
      (-2 : ZMod (t * 75)) * 10 = 55 * (4 : ZMod (t * 75)) ^ 0 ∧
      (-2 : ZMod (t * 75)) * 15 = 30 * (4 : ZMod (t * 75)) ^ 1 ∧
      (-2 : ZMod (t * 75)) * 0 = 0 * (4 : ZMod (t * 75)) ^ 0 ∧
      (-2 : ZMod (t * 75)) * 25 = 25 * (4 : ZMod (t * 75)) ^ 0 ∧
      (-2 : ZMod (t * 75)) * 50 = 50 * (4 : ZMod (t * 75)) ^ 0 ∧
      (∀ j ∈ Finset.range 6, ((15 + (j : ℤ) * 1 : ℤ) : ZMod (t * 75)) ∈ oS₁) ∧
      (∀ j ∈ Finset.range 24, ((1 + (j : ℤ) * 1 : ℤ) : ZMod (t * 75)) ∈ oS₁ ∪ oS₂) ∧
      (∀ s ∈ oS₁ ∪ oX, s.val % 15 ∈ ({0, 1, 2, 3, 4, 5, 8, 10, 12} : Finset ℕ)) := by
    intro t ht
    subst ht
    intro oX oS₁ oS₂
    have hmem : ∀ s ∈ oX ∪ oS₁ ∪ oS₂, s.val % 1 = 1 % 1 := fun s _ ↦ by
      simp only [Nat.mod_one]
    have hd1 : Disjoint oX oS₁ := by decide
    have hd2 : Disjoint oX oS₂ := by decide
    have hd12 : Disjoint oS₁ oS₂ := by decide
    have hoX_card : oX.card = 3 := by decide
    have hoS₁_card : oS₁.card = 36 := by decide
    have hoS₂_card : oS₂.card = 36 := by decide
    have hcard : (oX ∪ oS₁ ∪ oS₂).card = 75 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, hd12⟩),
        Finset.card_union_of_disjoint hd1, hoX_card, hoS₁_card, hoS₂_card]
    have hbchE_mem : ∀ j ∈ Finset.range 24,
        (fun x : ZMod (1 * 75) ↦ x ∈ oS₁ ∨ x ∈ oS₂)
          ((1 + (j : ℤ) * 1 : ℤ) : ZMod (1 * 75)) := by decide
    have hbchE : ∀ j ∈ Finset.range 24, ((1 + (j : ℤ) * 1 : ℤ) : ZMod (1 * 75)) ∈ oS₁ ∪ oS₂ :=
      fun j hj ↦ Finset.mem_union.mpr (hbchE_mem j hj)
    refine ⟨hmem, hcard, hd1, hd2, hd12, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, hbchE, by decide⟩
  obtain ⟨hmem_O, hcard_O, hd1, hd2, hd12, hk1, hk2, hk3, hk5, hk10, hk15,
    hk0, hk25, hk50, hbchC, hbchE, hmod15⟩ := hsub (@orderOf_one GF4ˣ _)
  simp only [← hX_eq, ← hS₁_eq, ← hS₂_eq] at hmem_O hcard_O hd1 hd2 hd12 hbchC hbchE hmod15
  have hp1 := image_negTwo_coset4_pair hn 1 1 7 3 hk1
  have hp2 := image_negTwo_coset4_pair hn 1 2 11 8 hk2
  have hp3 := image_negTwo_coset4_pair hn 1 3 6 5 hk3
  have hp5 := image_negTwo_coset4_pair hn 1 5 35 1 hk5
  have hp10 := image_negTwo_coset4_pair hn 1 10 55 0 hk10
  have hp15 := image_negTwo_coset4_pair hn 1 15 30 1 hk15
  have : NeZero (orderOf (1 : GF4ˣ) * 75) := neZero_orderOf_mul hn.pos 1
  refine ⟨?_, hX_card, hbchC, hbchE, hmod15⟩
  refine
    { coprime_mul := hcop2
      isUnion_X := isCyclotomicUnion_union
        (isCyclotomicUnion_union (isCyclotomicUnion_coset4 hn 1 0)
          (isCyclotomicUnion_coset4 hn 1 25))
        (isCyclotomicUnion_coset4 hn 1 50)
      isUnion_S₁ := isCyclotomicUnion_union (isCyclotomicUnion_union
        (isCyclotomicUnion_union (isCyclotomicUnion_union
          (isCyclotomicUnion_union (isCyclotomicUnion_coset4 hn 1 1)
            (isCyclotomicUnion_coset4 hn 1 2))
          (isCyclotomicUnion_coset4 hn 1 3))
          (isCyclotomicUnion_coset4 hn 1 5))
          (isCyclotomicUnion_coset4 hn 1 10))
          (isCyclotomicUnion_coset4 hn 1 15)
      isUnion_S₂ := isCyclotomicUnion_union (isCyclotomicUnion_union
        (isCyclotomicUnion_union (isCyclotomicUnion_union
          (isCyclotomicUnion_union (isCyclotomicUnion_coset4 hn 1 6)
            (isCyclotomicUnion_coset4 hn 1 7))
          (isCyclotomicUnion_coset4 hn 1 11))
          (isCyclotomicUnion_coset4 hn 1 30))
          (isCyclotomicUnion_coset4 hn 1 35))
          (isCyclotomicUnion_coset4 hn 1 55)
      union_eq := eq_omegaSet_of_mem_card (by decide) 1 _ hmem_O hcard_O
      nonempty_X :=
        ((ZMod.cyclotomicCoset_nonempty _ _ _).mono Finset.subset_union_left).mono
          Finset.subset_union_left
      nonempty_S₁ :=
        (ZMod.cyclotomicCoset_nonempty _ _ _).mono Finset.subset_union_right
      nonempty_S₂ :=
        (ZMod.cyclotomicCoset_nonempty _ _ _).mono Finset.subset_union_right
      disjoint_XS₁ := hd1
      disjoint_XS₂ := hd2
      disjoint_S₁S₂ := hd12
      map_S₁ := by
        simp only [Finset.image_union, hp1.1, hp2.1, hp3.1, hp5.1, hp10.1, hp15.1]
        ext z; simp only [Finset.mem_union]; tauto
      map_S₂ := by
        simp only [Finset.image_union, hp1.2, hp2.2, hp3.2, hp5.2, hp10.2, hp15.2]
        ext z; simp only [Finset.mem_union]; tauto
      fix_coset := by
        intro s hs
        rcases Finset.mem_union.mp hs with hs025 | hs50
        · rcases Finset.mem_union.mp hs025 with hs0 | hs25
          · exact fix_coset4_of_mem hn 1 0 0 hk0 s hs0
          · exact fix_coset4_of_mem hn 1 25 0 hk25 s hs25
        · exact fix_coset4_of_mem hn 1 50 0 hk50 s hs50 }

private noncomputable def polyP3 : GF4[X] := X ^ 3 - 1
private noncomputable def polyF5A : GF4[X] := X ^ 2 + C omega * X + 1
private noncomputable def polyF5B : GF4[X] := X ^ 2 + C (omega ^ 2) * X + 1
private noncomputable def polyQ0 : GF4[X] := X ^ 2 + X + C omega
private noncomputable def polyQ1 : GF4[X] := X ^ 2 + X + C (omega ^ 2)
private noncomputable def polyQ2 : GF4[X] := X ^ 2 + C omega * X + C omega
private noncomputable def polyQ3 : GF4[X] := X ^ 2 + C (omega ^ 2) * X + C (omega ^ 2)

private noncomputable def coeff8 (c0 c1 c2 c4 c5 c7 c8 c9 : GF4) : ℕ → GF4
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | 4 => c4
  | 5 => c5
  | 7 => c7
  | 8 => c8
  | 9 => c9
  | _ => 0

private lemma polyF5A_mul_polyF5B :
    (X - 1 : GF4[X]) * polyF5A * polyF5B = X ^ 5 - 1 := by
  have hw2_sum : omega ^ 2 + omega = 1 := gf4_omega_sq_add_omega
  have hc3 : (C omega + C (omega ^ 2) : GF4[X]) = 1 := by
    rw [← map_add, add_comm omega _, hw2_sum, map_one]
  have h2p : (2 : GF4[X]) = 0 := CharTwo.two_eq_zero
  have hc2 : (2 + C omega * C (omega ^ 2) : GF4[X]) = 1 := by
    rw [← map_mul, show omega * omega ^ 2 = omega ^ 3 by ring, omega_pow_three, map_one,
      h2p, zero_add]
  have hsq : polyF5A * polyF5B = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    calc polyF5A * polyF5B
        = X ^ 4 + (C omega + C (omega ^ 2)) * X ^ 3 + (2 + C omega * C (omega ^ 2)) * X ^ 2 +
            (C omega + C (omega ^ 2)) * X + 1 := by
          dsimp only [polyF5A, polyF5B]; ring
      _ = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by rw [hc3, hc2, one_mul, one_mul, one_mul]
  rw [mul_assoc, hsq]; ring

private lemma polyQ0_mul_polyQ1 :
    polyQ0 * polyQ1 = X ^ 4 + X + 1 := by
  have hmid : (C omega + C (omega ^ 2) : GF4[X]) = 1 := by
    rw [← map_add, add_comm omega _, gf4_omega_sq_add_omega, map_one]
  have hc0 : (C omega * C (omega ^ 2) : GF4[X]) = 1 := by
    rw [← map_mul, show omega * omega ^ 2 = omega ^ 3 by ring, omega_pow_three, map_one]
  have h2p : (2 : GF4[X]) = 0 := CharTwo.two_eq_zero
  calc polyQ0 * polyQ1
      = (X ^ 2 + X) ^ 2 + (C omega + C (omega ^ 2)) * (X ^ 2 + X) + C omega * C (omega ^ 2) := by
        dsimp only [polyQ0, polyQ1]; ring
    _ = X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X + 1 := by rw [hmid, hc0]; ring
    _ = X ^ 4 + X + 1 := by rw [h2p, zero_mul, zero_mul, add_zero, add_zero]

private lemma polyQ2_mul_polyQ3 :
    polyQ2 * polyQ3 = X ^ 4 + X ^ 3 + 1 := by
  have hmid : (C omega + C (omega ^ 2) : GF4[X]) = 1 := by
    rw [← map_add, add_comm omega _, gf4_omega_sq_add_omega, map_one]
  have hc0 : (C omega * C (omega ^ 2) : GF4[X]) = 1 := by
    rw [← map_mul, show omega * omega ^ 2 = omega ^ 3 by ring, omega_pow_three, map_one]
  have h2p : (2 : GF4[X]) = 0 := CharTwo.two_eq_zero
  have h11 : (1 + 1 : GF4[X]) = 0 := CharTwo.add_self_eq_zero (1 : GF4[X])
  calc polyQ2 * polyQ3
      = X ^ 4 + (C omega + C (omega ^ 2)) * X ^ 3 +
          (C omega + C (omega ^ 2) + C omega * C (omega ^ 2)) * X ^ 2 +
          2 * C omega * C (omega ^ 2) * X + C omega * C (omega ^ 2) := by
        dsimp only [polyQ2, polyQ3]; ring
    _ = X ^ 4 + X ^ 3 + 1 := by rw [hmid, hc0, h11, h2p]; ring

private lemma prod_15_eq :
    polyP3 * (polyF5A * polyF5B) * (polyQ0 * polyQ1 * (polyQ2 * polyQ3)) = X ^ 15 - 1 := by
  have hc3 : (C omega + C (omega ^ 2) : GF4[X]) = 1 := by
    rw [← map_add, add_comm omega _, gf4_omega_sq_add_omega, map_one]
  have h2p : (2 : GF4[X]) = 0 := CharTwo.two_eq_zero
  have hc2 : (2 + C omega * C (omega ^ 2) : GF4[X]) = 1 := by
    rw [← map_mul, show omega * omega ^ 2 = omega ^ 3 by ring, omega_pow_three, map_one,
      h2p, zero_add]
  have hf5 : polyF5A * polyF5B = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    calc polyF5A * polyF5B
        = X ^ 4 + (C omega + C (omega ^ 2)) * X ^ 3 + (2 + C omega * C (omega ^ 2)) * X ^ 2 +
            (C omega + C (omega ^ 2)) * X + 1 := by
          dsimp only [polyF5A, polyF5B]; ring
      _ = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by rw [hc3, hc2, one_mul, one_mul, one_mul]
  have h4p : (4 : GF4[X]) = 0 := by rw [show (4 : GF4[X]) = 2 * 2 by norm_num, h2p, zero_mul]
  have hL : polyP3 * (polyF5A * polyF5B) = X ^ 7 + X ^ 6 + X ^ 5 + X ^ 2 + X + 1 := by
    rw [polyP3, hf5]
    calc (X ^ 3 - 1 : GF4[X]) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)
        = (X ^ 3 + 1 : GF4[X]) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by
          rw [sub_eq_add_neg, CharTwo.neg_eq (1 : GF4[X])]
      _ = X ^ 7 + X ^ 6 + X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X ^ 2 + X + 1 := by ring
      _ = X ^ 7 + X ^ 6 + X ^ 5 + X ^ 2 + X + 1 := by
          rw [h2p, zero_mul, zero_mul, add_zero, add_zero]
  have hR : polyQ0 * polyQ1 * (polyQ2 * polyQ3) =
      X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + X + 1 := by
    rw [polyQ0_mul_polyQ1, polyQ2_mul_polyQ3]
    calc (X ^ 4 + X + 1 : GF4[X]) * (X ^ 4 + X ^ 3 + 1)
        = X ^ 8 + X ^ 7 + X ^ 5 + (2 * X ^ 4 + X ^ 4) + X ^ 3 + X + 1 := by ring
      _ = X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + X + 1 := by rw [h2p, zero_mul, zero_add]
  rw [hL, hR]
  calc (X ^ 7 + X ^ 6 + X ^ 5 + X ^ 2 + X + 1 : GF4[X]) *
        (X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + X + 1)
      = X ^ 15 + 2 * (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 4 + X ^ 3 + X ^ 2 + X) +
          4 * (X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5) + 1 := by ring
    _ = X ^ 15 + 1 := by rw [h2p, h4p, zero_mul, zero_mul, add_zero, add_zero]
    _ = X ^ 15 - 1 := by rw [sub_eq_add_neg, CharTwo.neg_eq (1 : GF4[X])]

private lemma map_frobenius_polyQ :
    polyQ0.map (frobenius GF4 2) = polyQ1 ∧
    polyQ1.map (frobenius GF4 2) = polyQ0 ∧
    polyQ2.map (frobenius GF4 2) = polyQ3 ∧
    polyQ3.map (frobenius GF4 2) = polyQ2 := by
  have hw_frob : (frobenius GF4 2) omega = omega ^ 2 := rfl
  have hw2_frob : (frobenius GF4 2) (omega ^ 2) = omega := by
    rw [frobenius_def, gf4_omega_sq_sq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [polyQ0, polyQ1, polyQ2, polyQ3, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hw_frob, hw2_frob]

private lemma polyP3_mul_polyQ01_expand :
    polyP3 * (polyQ0 * polyQ1) = X ^ 7 + X ^ 3 + X + 1 := by
  rw [polyP3, polyQ0_mul_polyQ1]
  have h2p : (2 : GF4[X]) = 0 := CharTwo.two_eq_zero
  calc (X ^ 3 - 1 : GF4[X]) * (X ^ 4 + X + 1)
      = (X ^ 3 + 1 : GF4[X]) * (X ^ 4 + X + 1) := by
        rw [sub_eq_add_neg, CharTwo.neg_eq (1 : GF4[X])]
    _ = X ^ 7 + 2 * X ^ 4 + X ^ 3 + X + 1 := by ring
    _ = X ^ 7 + X ^ 3 + X + 1 := by rw [h2p, zero_mul, add_zero]

private lemma polyP3_mul_polyQ23_expand :
    polyP3 * (polyQ2 * polyQ3) = X ^ 7 + X ^ 6 + X ^ 4 + 1 := by
  rw [polyP3, polyQ2_mul_polyQ3]
  have h2p : (2 : GF4[X]) = 0 := CharTwo.two_eq_zero
  calc (X ^ 3 - 1 : GF4[X]) * (X ^ 4 + X ^ 3 + 1)
      = (X ^ 3 + 1 : GF4[X]) * (X ^ 4 + X ^ 3 + 1) := by
        rw [sub_eq_add_neg, CharTwo.neg_eq (1 : GF4[X])]
    _ = X ^ 7 + X ^ 6 + X ^ 4 + 2 * X ^ 3 + 1 := by ring
    _ = X ^ 7 + X ^ 6 + X ^ 4 + 1 := by rw [h2p, zero_mul, add_zero]

private lemma sum_T8_expand (c0 c1 c2 c4 c5 c7 c8 c9 : GF4) :
    ∑ j ∈ ({0, 1, 2, 4, 5, 7, 8, 9} : Finset ℕ),
        C (coeff8 c0 c1 c2 c4 c5 c7 c8 c9 j) * X ^ j =
      C c0 * X ^ 0 + C c1 * X ^ 1 + C c2 * X ^ 2 + C c4 * X ^ 4 +
        C c5 * X ^ 5 + C c7 * X ^ 7 + C c8 * X ^ 8 + C c9 * X ^ 9 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only [coeff8]
  simp only [add_assoc]

private lemma expand_75_one_words :
    let T8 : Finset ℕ := {0, 1, 2, 4, 5, 7, 8, 9}
    polyP3 * polyF5A * (polyQ0 * polyQ1) =
      ∑ j ∈ T8, C (coeff8 1 (omega ^ 2) (omega ^ 2) omega 1 1 omega 1 j) * X ^ j ∧
    polyP3 * polyF5A * (polyQ2 * polyQ3) =
      ∑ j ∈ T8, C (coeff8 1 omega 1 1 omega (omega ^ 2) (omega ^ 2) 1 j) * X ^ j ∧
    polyP3 * polyF5B * (polyQ0 * polyQ1) =
      ∑ j ∈ T8, C (coeff8 1 omega omega (omega ^ 2) 1 1 (omega ^ 2) 1 j) * X ^ j ∧
    polyP3 * polyF5B * (polyQ2 * polyQ3) =
      ∑ j ∈ T8, C (coeff8 1 (omega ^ 2) 1 1 (omega ^ 2) omega omega 1 j) * X ^ j := by
  have h2p : (2 : GF4[X]) = 0 := CharTwo.two_eq_zero
  have hw2_add : omega ^ 2 + 1 = omega := by
    rw [omega_sq, add_assoc, gf4_add_self, add_zero]
  have hsum_gen : ∀ (a b : GF4), b = a + 1 →
      (X ^ 7 + X ^ 3 + X + 1) * (X ^ 2 + C a * X + 1) =
        C 1 * X ^ 0 + C b * X ^ 1 + C b * X ^ 2 + C a * X ^ 4 +
          C 1 * X ^ 5 + C 1 * X ^ 7 + C a * X ^ 8 + C 1 * X ^ 9 := by
    intro a b hab
    subst hab
    calc (X ^ 7 + X ^ 3 + X + 1) * (X ^ 2 + C a * X + 1)
        = X ^ 9 + C a * X ^ 8 + X ^ 7 + X ^ 5 + C a * X ^ 4 + 2 * X ^ 3 +
            (C a + 1) * X ^ 2 + (C a + 1) * X + 1 := by ring
      _ = C 1 * X ^ 0 + C (a + 1) * X ^ 1 + C (a + 1) * X ^ 2 + C a * X ^ 4 +
            C 1 * X ^ 5 + C 1 * X ^ 7 + C a * X ^ 8 + C 1 * X ^ 9 := by
          rw [h2p, zero_mul, add_zero, map_add, map_one, one_mul, pow_zero]
          ring
  have hsum_gen2 : ∀ (a b : GF4), b = a + 1 →
      (X ^ 7 + X ^ 6 + X ^ 4 + 1) * (X ^ 2 + C a * X + 1) =
        C 1 * X ^ 0 + C a * X ^ 1 + C 1 * X ^ 2 + C 1 * X ^ 4 + C a * X ^ 5 +
          C b * X ^ 7 + C b * X ^ 8 + C 1 * X ^ 9 := by
    intro a b hab
    subst hab
    calc (X ^ 7 + X ^ 6 + X ^ 4 + 1) * (X ^ 2 + C a * X + 1)
        = X ^ 9 + (C a + 1) * X ^ 8 + (C a + 1) * X ^ 7 + 2 * X ^ 6 + C a * X ^ 5 +
            X ^ 4 + X ^ 2 + C a * X + 1 := by ring
      _ = C 1 * X ^ 0 + C a * X ^ 1 + C 1 * X ^ 2 + C 1 * X ^ 4 + C a * X ^ 5 +
            C (a + 1) * X ^ 7 + C (a + 1) * X ^ 8 + C 1 * X ^ 9 := by
          rw [h2p, zero_mul, add_zero, map_add, map_one, one_mul, pow_zero]
          ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_T8_expand, mul_right_comm, polyP3_mul_polyQ01_expand]
    exact hsum_gen omega (omega ^ 2) omega_sq
  · rw [sum_T8_expand, mul_right_comm, polyP3_mul_polyQ23_expand]
    exact hsum_gen2 omega (omega ^ 2) omega_sq
  · rw [sum_T8_expand, mul_right_comm, polyP3_mul_polyQ01_expand]
    exact hsum_gen (omega ^ 2) omega hw2_add.symm
  · rw [sum_T8_expand, mul_right_comm, polyP3_mul_polyQ23_expand]
    exact hsum_gen2 (omega ^ 2) omega hw2_add.symm

/-- **Example `\ref{EX:1}` Part (2)**: For `n = 75` and `a = 1`, `X = Z(0) ∪ Z(25) ∪ Z(50)`,
`S₁ = Z(1) ∪ Z(2) ∪ Z(3) ∪ Z(5) ∪ Z(10) ∪ Z(15)`, and
`S₂ = Z(6) ∪ Z(7) ∪ Z(11) ∪ Z(30) ∪ Z(35) ∪ Z(55)` form a `μ_{-2}`-splitting of `Ω_1` modulo
`75` with `|X| = 3`. For any primitive `75`-th root of unity `α`, the odd-like cyclic code `C₁`,
even-like subcode `D₁`, and binary stabilizer code `Q₁ := crssStabilizerCode hC` satisfy:
1. `Q₁.logicalDim = 3`, `Q₁.minDist = oddLikeMinWeight C₁ D₁`, and `5 ≤ Q₁.minDist`.
2. `7 ≤ d(C₁) ≤ 8` and `d(D₁) ≤ 8`.
3. Whenever `8 < Q₁.minDist` (for instance, at the Magma value `Q₁.minDist = 15`), `Q₁` is
   degenerate (`Q₁.IsDegenerate`). -/
theorem example_EX1_part2 :
    let X :=
      cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 0 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 25 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 50
    let S₁ :=
      cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 1 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 2 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 3 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 5 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 10 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 15
    let S₂ :=
      cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 6 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 7 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 11 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 30 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 35 ∪
        cyclotomicCoset4 (orderOf (1 : GF4ˣ) * 75) 55
    ∃ (hsp : IsSplitting 75 1 X S₁ S₂ (-2)),
      X.card = 3 ∧
      ∀ {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
        {α : K} (hα : IsConstacyclicRoot 75 1 α),
        let hS₁X := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_X
        let C₁ := cyclicCodeOfGenPoly 75 (genPolyOfSet (by decide) 1 hα hsp.isUnion_S₁)
        let D₁ := cyclicCodeOfGenPoly 75 (genPolyOfSet (by decide) 1 hα hS₁X)
        let hC : IsHermitianDualContaining C₁ :=
          duadicCode_hermitianDualContaining ⟨37, rfl⟩ 1 hsp hα
        let Q₁ := crssStabilizerCode hC
        Q₁.logicalDim = 3 ∧
        Q₁.minDist = oddLikeMinWeight C₁ D₁ ∧
        5 ≤ Q₁.minDist ∧
        7 ≤ (let _ := Classical.decEq GF4; (C₁ : Set (Fin 75 → GF4)).hammingMinDist) ∧
        (let _ := Classical.decEq GF4; (D₁ : Set (Fin 75 → GF4)).hammingMinDist) ≤ 8 ∧
        (let _ := Classical.decEq GF4; (C₁ : Set (Fin 75 → GF4)).hammingMinDist) ≤ 8 ∧
        (8 < Q₁.minDist → Q₁.IsDegenerate) := by
  classical
  intro X S₁ S₂
  obtain ⟨hsp, hX_card, hbchC, hbchE, hmod15⟩ := splitting_75_one
  refine ⟨hsp, hX_card, ?_⟩
  intro K _ _ _ α hα hS₁X C₁ D₁ hC Q₁
  have hn : Odd 75 := ⟨37, rfl⟩
  have hT2 := duadicCode_properties hn 1 hsp hα
  rcases hT2 with ⟨_, ⟨hC_dim, _, hD_dim, _⟩, _, ⟨hdual, hCE, _⟩, ⟨hsq, _⟩⟩
  obtain ⟨hD1_dual, _, _⟩ := hdual rfl
  change hermitianDual D₁ = C₁ at hD1_dual
  have hS₁₂ := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_S₂
  let E := cyclicCodeOfGenPoly 75 (genPolyOfSet hn.pos 1 hα hS₁₂)
  have hCE_eq :
      C₁ ⊓ cyclicCodeOfGenPoly 75 (genPolyOfSet hn.pos 1 hα hsp.isUnion_S₂) = E := hCE
  change (↑(C₁ ⊓ cyclicCodeOfGenPoly 75 (genPolyOfSet hn.pos 1 hα hsp.isUnion_S₂)) :
    Set (Fin 75 → GF4)).hammingMinDist ≤ oddLikeMinWeight C₁ D₁ ^ 2 at hsq
  rw [hCE_eq] at hsq
  have hC_dual_eq : hermitianDual C₁ = D₁ := by
    rw [← hD1_dual, hermitianDual_hermitianDual]
  have hD_le_C : D₁ ≤ C₁ := by
    rw [← hC_dual_eq]; exact hC
  have hC_dual_ne : hermitianDual C₁ ≠ C₁ := by
    rw [hC_dual_eq]
    intro heq
    have hdim := congrArg (fun M : LinearCode GF4 (Fin 75) ↦ Module.finrank GF4 M) heq
    rw [hD_dim, hC_dim, hX_card] at hdim
    omega
  have hC_ne : C₁ ≠ ⊥ := fun hbot ↦ by
    have hdim := congrArg (fun M : LinearCode GF4 (Fin 75) ↦ Module.finrank GF4 M) hbot
    rw [hC_dim, hX_card, finrank_bot] at hdim
    omega
  have hS₁_sub : S₁ ⊆ omegaSet 75 (orderOf (1 : GF4ˣ)) := by
    rw [← hsp.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hC_bch : 7 ≤ (C₁ : Set (Fin 75 → GF4)).hammingMinDist := by
    refine le_hammingMinDist_constacyclic_bch hn 1 hα hC_ne (by decide : 2 ≤ 7) ⟨15, ?_⟩
    intro j hj
    rw [Finset.mem_range] at hj
    rw [definingSet_genPolyOfSet hn.pos 1 hα hS₁_sub hsp.isUnion_S₁]
    have hj' := hbchC j (Finset.mem_range.mpr (by omega))
    change ((15 + (j : ℤ) * 1 : ℤ) : ZMod (orderOf (1 : GF4ˣ) * 75)) ∈ S₁ at hj'
    simpa [orderOf_one] using hj'
  have hS₁₂_sub : S₁ ∪ S₂ ⊆ omegaSet 75 (orderOf (1 : GF4ˣ)) := by
    rw [union_sdiff_eq_sdiff_of_splitting hsp]; exact Finset.sdiff_subset
  have hE_ne : E ≠ ⊥ := fun hbot ↦ by
    have hdim := congrArg (fun M : LinearCode GF4 (Fin 75) ↦ Module.finrank GF4 M) hbot
    rw [finrank_cyclicCodeOfGenPoly_genPolyOfSet hn.pos 1 hα hS₁₂_sub hS₁₂,
      union_sdiff_eq_sdiff_of_splitting hsp,
      Finset.card_sdiff_of_subset (by
        rw [← hsp.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left),
      card_omegaSet hn.pos 1, hX_card, finrank_bot] at hdim
    omega
  have hE_bch : 25 ≤ (E : Set (Fin 75 → GF4)).hammingMinDist := by
    refine le_hammingMinDist_constacyclic_bch hn 1 hα hE_ne (by decide : 2 ≤ 25) ⟨1, ?_⟩
    intro j hj
    rw [Finset.mem_range] at hj
    rw [definingSet_genPolyOfSet hn.pos 1 hα hS₁₂_sub hS₁₂]
    have hj' := hbchE j (Finset.mem_range.mpr (by omega))
    change ((1 + (j : ℤ) * 1 : ℤ) : ZMod (orderOf (1 : GF4ˣ) * 75)) ∈ S₁ ∪ S₂ at hj'
    simpa [orderOf_one] using hj'
  have hQ₁_dim : Q₁.logicalDim = 3 := by
    rw [logicalDim_crssStabilizerCode, hC_dim, hX_card]
  have hQ₁_dist : Q₁.minDist = oddLikeMinWeight C₁ D₁ := by
    rw [minDist_crssStabilizerCode_of_ne hC hC_dual_ne, hC_dual_eq, oddLikeMinWeight_def]
  have h5_le_Q₁ : 5 ≤ Q₁.minDist := by
    have h25_le : 25 ≤ Q₁.minDist ^ 2 := by
      rw [hQ₁_dist]
      exact le_trans hE_bch hsq
    nlinarith
  have hm75 : orderOf (1 : GF4ˣ) * 75 = 75 := by rw [orderOf_one, one_mul]
  have hα75 : α ^ 75 = 1 := hm75 ▸ hα.1.pow_eq_one
  let β : K := α ^ 5
  have hβ15 : β ^ 15 = 1 := by
    dsimp only [β]; rw [← pow_mul, show 5 * 15 = 75 by decide, hα75]
  have hβ3_ne1 : β ^ 3 ≠ 1 := by
    intro h1
    have h15 : α ^ 15 = 1 := by calc α ^ 15 = (α ^ 5) ^ 3 := by rw [← pow_mul]
      _ = 1 := h1
    have hdvd := hα.1.dvd_of_pow_eq_one 15 h15
    rw [hm75] at hdvd
    omega
  have hβ5_ne1 : β ^ 5 ≠ 1 := by
    intro h1
    have h25 : α ^ 25 = 1 := by calc α ^ 25 = (α ^ 5) ^ 5 := by rw [← pow_mul]
      _ = 1 := h1
    have hdvd := hα.1.dvd_of_pow_eq_one 25 h25
    rw [hm75] at hdvd
    omega
  have hf5_zero : Polynomial.aeval (β ^ 3) polyF5A = 0 ∨ Polynomial.aeval (β ^ 3) polyF5B = 0 := by
    have hpow5 : Polynomial.aeval (β ^ 3) (Polynomial.X - 1 : GF4[X]) *
        (Polynomial.aeval (β ^ 3) polyF5A * Polynomial.aeval (β ^ 3) polyF5B) = 0 := by
      rw [← mul_assoc, ← map_mul, ← map_mul, polyF5A_mul_polyF5B, map_sub, map_pow, aeval_X,
        map_one, ← pow_mul, show 3 * 5 = 15 by decide, hβ15, sub_self]
    have hlin : Polynomial.aeval (β ^ 3) (Polynomial.X - 1 : GF4[X]) ≠ 0 := by
      rw [map_sub, aeval_X, map_one, sub_ne_zero]
      exact hβ3_ne1
    exact mul_eq_zero.mp ((mul_eq_zero.mp hpow5).resolve_left hlin)
  have hQ_zero :
      (Polynomial.aeval β polyQ0 = 0 ∨ Polynomial.aeval β polyQ1 = 0) ∨
      (Polynomial.aeval β polyQ2 = 0 ∨ Polynomial.aeval β polyQ3 = 0) := by
    have h15 :
        Polynomial.aeval β polyP3 * Polynomial.aeval β (polyF5A * polyF5B) *
          (Polynomial.aeval β (polyQ0 * polyQ1) * Polynomial.aeval β (polyQ2 * polyQ3)) = 0 := by
      rw [← map_mul, ← map_mul, ← map_mul, prod_15_eq, map_sub, map_pow, aeval_X, map_one,
        hβ15, sub_self]
    have hp3_ne : Polynomial.aeval β polyP3 ≠ 0 := by
      rw [polyP3, map_sub, map_pow, aeval_X, map_one, sub_ne_zero]
      exact hβ3_ne1
    have hf5_ne : Polynomial.aeval β (polyF5A * polyF5B) ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.aeval β (Polynomial.X - 1 : GF4[X]) * ·) h0
      rw [mul_zero, ← map_mul, ← mul_assoc, polyF5A_mul_polyF5B, map_sub, map_pow, aeval_X,
        map_one, sub_eq_zero] at hev
      exact hβ5_ne1 hev
    have hprod_ne := mul_ne_zero hp3_ne hf5_ne
    have hQ12 := mul_eq_zero.mp ((mul_eq_zero.mp h15).resolve_left hprod_ne)
    rcases hQ12 with h1 | h2
    · left; rw [map_mul] at h1; exact mul_eq_zero.mp h1
    · right; rw [map_mul] at h2; exact mul_eq_zero.mp h2
  have hp3_roots : ∀ r ∈ ({0, 5, 10} : Finset ℕ), Polynomial.aeval (β ^ r) polyP3 = 0 := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [polyP3, map_sub, map_pow, aeval_X, map_one, sub_eq_zero, ← pow_mul]
    rcases hr with rfl | rfl | rfl
    · simp
    · exact hβ15
    · rw [show 10 * 3 = 15 * 2 by decide, pow_mul, hβ15, one_pow]
  have hf5_roots : ∀ {f5 : GF4[X]}, Polynomial.aeval (β ^ 3) f5 = 0 →
      Polynomial.aeval (β ^ 12) f5 = 0 := fun {f5} h ↦ by
    rw [show (12 : ℕ) = 3 * 4 by decide, pow_mul, ← aeval_pow_four, h, zero_pow (by decide)]
  have hQ_roots : ∀ {qA qB : GF4[X]},
      qA.map (frobenius GF4 2) = qB → qB.map (frobenius GF4 2) = qA →
      (Polynomial.aeval β qA = 0 ∨ Polynomial.aeval β qB = 0) →
      ∀ r ∈ ({1, 2, 4, 8} : Finset ℕ), Polynomial.aeval (β ^ r) (qA * qB) = 0 := by
    intro qA qB hAB hBA h0 r hr
    have h2 : Polynomial.aeval (β ^ 2) qB = (Polynomial.aeval β qA) ^ 2 := by
      rw [← hAB]; exact aeval_pow_two_map_frobenius β qA
    have h2' : Polynomial.aeval (β ^ 2) qA = (Polynomial.aeval β qB) ^ 2 := by
      rw [← hBA]; exact aeval_pow_two_map_frobenius β qB
    have h12 : Polynomial.aeval (β ^ 1) (qA * qB) = 0 ∧
        Polynomial.aeval (β ^ 2) (qA * qB) = 0 := by
      rcases h0 with hA | hB
      · refine ⟨by rw [pow_one, map_mul, hA, zero_mul], ?_⟩
        rw [map_mul, h2, hA, zero_pow (by decide), mul_zero]
      · refine ⟨by rw [pow_one, map_mul, hB, mul_zero], ?_⟩
        rw [map_mul, h2', hB, zero_pow (by decide), zero_mul]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h12.1
    · exact h12.2
    · rw [show (4 : ℕ) = 1 * 4 by decide, pow_mul, ← aeval_pow_four, h12.1, zero_pow (by decide)]
    · rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, ← aeval_pow_four, h12.2, zero_pow (by decide)]
  have hD₁_witness : ∃ w ∈ D₁, w ≠ 0 ∧ hammingNorm w ≤ 8 := by
    let T8 : Finset ℕ := {0, 1, 2, 4, 5, 7, 8, 9}
    have hT8_card : T8.card = 8 := by decide
    have hw_of_word : ∀ (f5 Q : GF4[X]) (v : ℕ → GF4),
        polyP3 * f5 * Q = ∑ j ∈ T8, C (v j) * Polynomial.X ^ j →
        (∀ j ∈ T8, v j ≠ 0) →
        Polynomial.aeval (β ^ 3) f5 = 0 →
        (∀ r ∈ ({1, 2, 4, 8} : Finset ℕ), Polynomial.aeval (β ^ r) Q = 0) →
        ∃ w ∈ D₁, w ≠ 0 ∧ hammingNorm w ≤ 8 := by
      intro f5 Q v hexp hv_ne hf5 hQ
      obtain ⟨hdeg, hw_ne, hw_wt⟩ := sparse_comp_X_pow_props 75
        (by decide : 0 < 5) (polyP3 * f5 * Q) T8 v hexp (by decide) hv_ne fun j hj ↦ by
          dsimp only [T8] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hgR : ∀ r ∈ ({0, 1, 2, 3, 4, 5, 8, 10, 12} : Finset ℕ),
          Polynomial.aeval (β ^ r) (polyP3 * f5 * Q) = 0 := by
        intro r hr
        simp only [map_mul]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hp3_roots 0 (by decide), zero_mul, zero_mul]
        · rw [hQ 1 (by decide), mul_zero]
        · rw [hQ 2 (by decide), mul_zero]
        · rw [hf5, mul_zero, zero_mul]
        · rw [hQ 4 (by decide), mul_zero]
        · rw [hp3_roots 5 (by decide), zero_mul, zero_mul]
        · rw [hQ 8 (by decide), mul_zero]
        · rw [hp3_roots 10 (by decide), zero_mul, zero_mul]
        · rw [hf5_roots hf5, mul_zero, zero_mul]
      have hw_mem : polyToCodeword 75 ((polyP3 * f5 * Q).comp (Polynomial.X ^ 5)) ∈ D₁ := by
        change polyToCodeword 75 ((polyP3 * f5 * Q).comp (Polynomial.X ^ 5)) ∈
          cyclicCodeOfGenPoly 75 (genPolyOfSet hn.pos 1 hα hS₁X)
        rw [mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn 1 hα,
          codewordToPoly_polyToCodeword_of_degree_lt hdeg]
        intro s hs
        exact aeval_comp_X_pow_eq_zero_of_mod hβ15
          {0, 1, 2, 3, 4, 5, 8, 10, 12} hgR (hmod15 s hs)
      exact ⟨_, hw_mem, hw_ne, hw_wt.trans_eq hT8_card⟩
    obtain ⟨hE1, hE2, hE3, hE4⟩ := expand_75_one_words
    obtain ⟨hm01, hm10, hm23, hm32⟩ := map_frobenius_polyQ
    have hcoeff8_nz : ∀ c0 c1 c2 c4 c5 c7 c8 c9 : GF4,
        c0 ≠ 0 → c1 ≠ 0 → c2 ≠ 0 → c4 ≠ 0 → c5 ≠ 0 → c7 ≠ 0 → c8 ≠ 0 → c9 ≠ 0 →
        ∀ j ∈ T8, coeff8 c0 c1 c2 c4 c5 c7 c8 c9 j ≠ 0 := by
      intro c0 c1 c2 c4 c5 c7 c8 c9 h0 h1 h2 h4 h5 h7 h8 h9 j hj
      dsimp only [T8] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h4
      · exact h5
      · exact h7
      · exact h8
      · exact h9
    rcases hf5_zero with h5A | h5B <;> rcases hQ_zero with hQ01 | hQ23
    · exact hw_of_word polyF5A (polyQ0 * polyQ1) _ hE1
        (hcoeff8_nz _ _ _ _ _ _ _ _ one_ne_zero gf4_omega_sq_ne_zero gf4_omega_sq_ne_zero
          omega_ne_zero one_ne_zero one_ne_zero omega_ne_zero one_ne_zero)
        h5A (hQ_roots hm01 hm10 hQ01)
    · exact hw_of_word polyF5A (polyQ2 * polyQ3) _ hE2
        (hcoeff8_nz _ _ _ _ _ _ _ _ one_ne_zero omega_ne_zero one_ne_zero one_ne_zero
          omega_ne_zero gf4_omega_sq_ne_zero gf4_omega_sq_ne_zero one_ne_zero)
        h5A (hQ_roots hm23 hm32 hQ23)
    · exact hw_of_word polyF5B (polyQ0 * polyQ1) _ hE3
        (hcoeff8_nz _ _ _ _ _ _ _ _ one_ne_zero omega_ne_zero omega_ne_zero gf4_omega_sq_ne_zero
          one_ne_zero one_ne_zero gf4_omega_sq_ne_zero one_ne_zero)
        h5B (hQ_roots hm01 hm10 hQ01)
    · exact hw_of_word polyF5B (polyQ2 * polyQ3) _ hE4
        (hcoeff8_nz _ _ _ _ _ _ _ _ one_ne_zero gf4_omega_sq_ne_zero one_ne_zero one_ne_zero
          gf4_omega_sq_ne_zero omega_ne_zero omega_ne_zero one_ne_zero)
        h5B (hQ_roots hm23 hm32 hQ23)
  obtain ⟨w, hwD₁, hw_ne, hw_le⟩ := hD₁_witness
  have hdD₁_le : (D₁ : Set (Fin 75 → GF4)).hammingMinDist ≤ 8 :=
    (Set.hammingMinDist_le_hammingNorm D₁.zero_mem hwD₁ hw_ne).trans hw_le
  have hdC₁_le : (C₁ : Set (Fin 75 → GF4)).hammingMinDist ≤ 8 :=
    (Set.hammingMinDist_le_hammingNorm C₁.zero_mem (hD_le_C hwD₁) hw_ne).trans hw_le
  refine ⟨hQ₁_dim, hQ₁_dist, h5_le_Q₁, hC_bch, hdD₁_le, hdC₁_le, fun hlt ↦ ?_⟩
  rw [isDegenerate_crssStabilizerCode_iff hC, hC_dual_eq]
  exact ⟨w, hwD₁, hw_ne, lt_of_le_of_lt hw_le hlt⟩

end EX1Part2

end Papers.arxiv_2312_06504
