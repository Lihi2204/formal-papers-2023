module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Jakhar, Sumandeep Kaur, Surender
   Kumar, "On power basis of a class of number fields", arXiv:2303.03138,
   https://arxiv.org/abs/2303.03138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03138.Corollaries
public import Papers.arxiv_2303_03138.DiscriminantPower
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.NumberTheory.NumberField.Index.Discriminant

/-!
# Source Discrepancy Counterexamples and Refutations of Literal Printed Claims

This file formalizes concrete counterexamples on canonical number-field and polynomial carriers
for the source formalization notes documented in `Papers/arxiv-2303.03138/README.md`, together with
explicit refutation theorems (`¬ (...)`) negating each literal printed false claim in
`main.tex` (`arXiv:2303.03138`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

## Main definitions

* `Papers.«arxiv-2303.03138».PrintedSatisfiesIndexCondition`: the literal printed conditions
  (1)–(5) of Theorem 1.1 (`main.tex:322–330`), differing from `SatisfiesIndexCondition` in
  branch (3).

## Main results

* `Papers.«arxiv-2303.03138».irreducible_quadrinomial_1_6_9_5`: irreducibility of
  `x^5 + x^2 + 6x + 9` over `ℚ`.
* `Papers.«arxiv-2303.03138».erratum1_counterexample`, `erratum2_counterexample`,
  `erratum3_counterexample`, `erratum4_counterexample`: concrete counterexamples for the four
  source discrepancies.
* `Papers.«arxiv-2303.03138».printed_theorem1_1_false`, `printed_corollary1_2_false`,
  `printed_corollary1_4_false`, `printed_corollary1_6_false`, `printed_lemma2_1_2_false`,
  `printed_lemma2_1_3_false`, `printed_lemma2_1_false`, `printed_lemma2_2_1_false`,
  `printed_example2_discr_false`, `printed_example2_monogenicity_false`, `printed_example2_false`:
  explicit refutation theorems for all 7 literal printed false claims in `main.tex`.
-/

public section

open Polynomial TauCeti.NumberField

namespace Papers.arxiv_2303_03138

/-! ### Literal printed Theorem 1.1 condition predicate -/

/-- The literal printed conditions (1)–(5) of Theorem 1.1 (`main.tex:322–330`), differing from
`SatisfiesIndexCondition` in branch (3) (`p ∤ a ∧ p ∣ c`). -/
@[expose] def PrintedSatisfiesIndexCondition (a b c : ℤ) (n p : ℕ) : Prop :=
  if (p : ℤ) ∣ a ∧ (p : ℤ) ∣ c then
    ¬ (p : ℤ) ^ 2 ∣ c
  else if (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ c then
    let r := padicValNat p n
    let c₁ := (c + (-c) ^ (p ^ r)) / (p : ℤ)
    let b₁ := b / (p : ℤ)
    1 ≤ r ∧ (((p : ℤ) ∣ b₁ ∧ ¬ (p : ℤ) ∣ c₁) ∨
      ¬ (p : ℤ) ∣ b₁ * ((-c₁) ^ n + c * b₁ ^ n))
  else if ¬ (p : ℤ) ∣ a ∧ (p : ℤ) ∣ c then
    let l := padicValNat p (n - 2)
    let a₁ := (a + (-a) ^ (p ^ l)) / (p : ℤ)
    let b₁ := b / (p : ℤ)
    let d := if 2 ∣ n - 2 then 1 else 0
    1 ≤ l ∧ (((p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ b₁) ∨
      ((a₁ : ZMod p) *
        ((-(a : ZMod p)) ^ (2 ^ (1 - d)) * (a₁ : ZMod p) ^ ((n - 2) / 2 ^ d) -
          (-(b₁ : ZMod p)) ^ ((n - 2) / 2 ^ d)) ≠ 0))
  else if p = 2 ∧ ¬ (2 : ℤ) ∣ a * c then
    a % 4 = 1 ∨ c % 4 = 1
  else
    ¬ (p : ℤ) ^ 2 ∣ (quadrinomial a b c n).discr

/-- Unfolding lemma for `PrintedSatisfiesIndexCondition`. -/
theorem PrintedSatisfiesIndexCondition_def (a b c : ℤ) (n p : ℕ) :
    PrintedSatisfiesIndexCondition a b c n p =
      (if (p : ℤ) ∣ a ∧ (p : ℤ) ∣ c then
        ¬ (p : ℤ) ^ 2 ∣ c
      else if (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ c then
        let r := padicValNat p n
        let c₁ := (c + (-c) ^ (p ^ r)) / (p : ℤ)
        let b₁ := b / (p : ℤ)
        1 ≤ r ∧ (((p : ℤ) ∣ b₁ ∧ ¬ (p : ℤ) ∣ c₁) ∨
          ¬ (p : ℤ) ∣ b₁ * ((-c₁) ^ n + c * b₁ ^ n))
      else if ¬ (p : ℤ) ∣ a ∧ (p : ℤ) ∣ c then
        let l := padicValNat p (n - 2)
        let a₁ := (a + (-a) ^ (p ^ l)) / (p : ℤ)
        let b₁ := b / (p : ℤ)
        let d := if 2 ∣ n - 2 then 1 else 0
        1 ≤ l ∧ (((p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ b₁) ∨
          ((a₁ : ZMod p) *
            ((-(a : ZMod p)) ^ (2 ^ (1 - d)) * (a₁ : ZMod p) ^ ((n - 2) / 2 ^ d) -
              (-(b₁ : ZMod p)) ^ ((n - 2) / 2 ^ d)) ≠ 0))
      else if p = 2 ∧ ¬ (2 : ℤ) ∣ a * c then
        a % 4 = 1 ∨ c % 4 = 1
      else
        ¬ (p : ℤ) ^ 2 ∣ (quadrinomial a b c n).discr) :=
  rfl

/-! ### Private irreducibility and primality helpers -/

private theorem irreducible_quadrinomial_of_eisenstein_aux {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    {p : ℕ} (hp : p.Prime) (hpa : (p : ℤ) ∣ a) (hpb : (p : ℤ) ∣ b) (hpc : (p : ℤ) ∣ c)
    (hpc2 : ¬ (p : ℤ) ^ 2 ∣ c) :
    Irreducible ((quadrinomial a b c n).map (algebraMap ℤ ℚ)) := by
  have hmon : (quadrinomial a b c n).Monic := monic_quadrinomial a b c hn
  have hmap_eq : (quadrinomial a b c n).map (algebraMap ℤ ℚ) =
      (quadrinomial a b c n).map (Int.castRingHom ℚ) := rfl
  rw [hmap_eq, ← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive]
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have heis : (quadrinomial a b c n).IsEisensteinAt P := by
    refine hmon.isEisensteinAt_of_mem_of_notMem hP_prime.ne_top ?_ ?_
    · intro k hk
      rw [natDegree_quadrinomial a b c hn] at hk
      rw [Ideal.mem_span_singleton]
      have hkne : k ≠ n := by omega
      simp only [quadrinomial_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      rcases k with _ | _ | _ | k
      · simp [hkne, hpc]
      · simp [hkne, hpb]
      · simp [hkne, hpa]
      · simp [hkne]
    · intro hmem
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
      apply hpc2
      have h0ne : (0 : ℕ) ≠ n := by omega
      simp only [quadrinomial_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, h0ne, ↓reduceIte] at hmem
      simpa using hmem
  refine heis.irreducible hP_prime hmon.isPrimitive ?_
  rw [natDegree_quadrinomial a b c hn]
  omega

private theorem irreducible_of_monic_map_zmod2 {f : ℤ[X]} (hmon : f.Monic)
    (hirr2 : Irreducible (f.map (Int.castRingHom (ZMod 2)))) :
    Irreducible (f.map (algebraMap ℤ ℚ)) := by
  have hmap_eq : f.map (algebraMap ℤ ℚ) = f.map (Int.castRingHom ℚ) := rfl
  rw [hmap_eq, ← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive]
  refine ⟨fun hu => hirr2.1 (hu.map (Polynomial.mapRingHom (Int.castRingHom (ZMod 2)))),
    fun u v huv => ?_⟩
  have hlc : u.leadingCoeff * v.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← huv, hmon.leadingCoeff]
  have hu_unit : IsUnit u.leadingCoeff := isUnit_iff_dvd_one.mpr ⟨v.leadingCoeff, hlc.symm⟩
  have hv_unit : IsUnit v.leadingCoeff :=
    isUnit_iff_dvd_one.mpr ⟨u.leadingCoeff, hlc.symm.trans (mul_comm _ _)⟩
  have hdeg_unit : ∀ w : ℤ[X], IsUnit w.leadingCoeff →
      IsUnit (w.map (Int.castRingHom (ZMod 2))) → IsUnit w := by
    intro w hw_unit hw2
    have hw_ne2 : (Int.castRingHom (ZMod 2)) w.leadingCoeff ≠ 0 := by
      rcases Int.isUnit_iff.mp hw_unit with h1 | h1 <;> simp [h1]
    have hdeg0 : w.natDegree = 0 := by
      have hle : w.natDegree ≤ (w.map (Int.castRingHom (ZMod 2))).natDegree :=
        Polynomial.le_natDegree_of_ne_zero (by
          rw [Polynomial.coeff_map, Polynomial.coeff_natDegree]
          exact hw_ne2)
      rw [Polynomial.natDegree_eq_zero_of_isUnit hw2] at hle
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0,
      show w.coeff 0 = w.leadingCoeff by rw [← Polynomial.coeff_natDegree, hdeg0]]
    exact hw_unit.map C
  rcases hirr2.isUnit_or_isUnit (by rw [huv, Polynomial.map_mul]) with hu2 | hv2
  · exact Or.inl (hdeg_unit u hu_unit hu2)
  · exact Or.inr (hdeg_unit v hv_unit hv2)

private def noDivisorInRange (N : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => len == 0 || (lo < 2 || N % lo != 0)
  | depth + 1, lo, len =>
    let half := len / 2
    noDivisorInRange N depth lo half && noDivisorInRange N depth (lo + half) (len - half)

private theorem noDivisorInRange_spec {N : ℕ} :
    ∀ (depth lo len : ℕ), len ≤ 2 ^ depth → noDivisorInRange N depth lo len = true →
      ∀ d : ℕ, 2 ≤ d → lo ≤ d → d < lo + len → ¬ d ∣ N
  | 0, lo, len, hlen, h, d, hd2, hlo, hlt => by
    have hlen1 : len ≤ 1 := by simpa using hlen
    have hdeq : d = lo := by omega
    subst hdeq
    simp only [noDivisorInRange, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      bne_iff_ne, ne_eq] at h
    rcases h with rfl | hlt2 | hmod
    · omega
    · omega
    · exact fun hdvd => hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)
  | depth + 1, lo, len, hlen, h, d, hd2, hlo, hlt => by
    simp only [noDivisorInRange, Bool.and_eq_true] at h
    let half := len / 2
    have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by ring
    by_cases hlt_half : d < lo + half
    · exact noDivisorInRange_spec depth lo half (by omega) h.1 d hd2 hlo hlt_half
    · exact noDivisorInRange_spec depth (lo + half) (len - half) (by omega) h.2 d hd2
        (by omega) (by omega)

private theorem prime_3121 : Nat.Prime 3121 := by
  rw [Nat.prime_def_lt']
  refine ⟨by decide, fun k hk2 hk_lt hdvd => ?_⟩
  have hcheck : noDivisorInRange 3121 6 2 54 = true := by decide
  by_cases hkm : k ≤ 55
  · exact noDivisorInRange_spec 6 2 54 (by decide) hcheck k hk2 hk2 (by omega) hdvd
  · have hq_eq : k * (3121 / k) = 3121 := Nat.mul_div_cancel' hdvd
    have hq_ge : 2 ≤ 3121 / k := by
      by_contra hlt
      have hle1 : 3121 / k ≤ 1 := by omega
      nlinarith
    have hq_le : 3121 / k ≤ 55 := by nlinarith
    exact noDivisorInRange_spec 6 2 54 (by decide) hcheck (3121 / k) hq_ge hq_ge (by omega)
      (Nat.div_dvd_of_dvd hdvd)

/-! ### Compiling Counterexamples for Source Discrepancies 1–4 -/

/-- Irreducibility over `ℚ` of `x^5 + x^2 + 6x + 9` via reduction modulo `2` (`x^5 + x^2 + 1`). -/
theorem irreducible_quadrinomial_1_6_9_5 :
    Irreducible ((quadrinomial 1 6 9 5).map (algebraMap ℤ ℚ)) := by
  refine irreducible_of_monic_map_zmod2 (monic_quadrinomial 1 6 9 (by omega)) ?_
  let f₂ : (ZMod 2)[X] := X ^ 5 + X ^ 2 + 1
  have hmap2 : (quadrinomial 1 6 9 5).map (Int.castRingHom (ZMod 2)) = f₂ := by
    rw [map_quadrinomial]
    have hc1 : (Int.castRingHom (ZMod 2)) 1 = 1 := rfl
    have hc6 : (Int.castRingHom (ZMod 2)) 6 = 0 := rfl
    have hc9 : (Int.castRingHom (ZMod 2)) 9 = 1 := rfl
    rw [hc1, hc6, hc9]
    simp only [f₂, map_one, one_mul, map_zero, zero_mul, add_zero]
  have hf₂_c5 : f₂.coeff 5 = 1 := by simp [f₂, coeff_X_pow, coeff_one]
  have hf₂_hi : ∀ k, 6 ≤ k → f₂.coeff k = 0 := fun k hk => by
    simp [f₂, coeff_X_pow, coeff_one, show k ≠ 5 by omega, show k ≠ 2 by omega,
      show k ≠ 0 by omega]
  have hdeg5 : f₂.natDegree = 5 :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => hf₂_hi k (by omega))
      (le_natDegree_of_ne_zero (by rw [hf₂_c5]; exact one_ne_zero))
  have hmon5 : f₂.Monic := by rw [Monic, leadingCoeff, hdeg5, hf₂_c5]
  have hf₂_ev0 : f₂.eval 0 = 1 := by simp [f₂]
  have hf₂_ev1 : f₂.eval 1 = 1 := by
    simp only [f₂, eval_add, eval_pow, eval_X, eval_one]
    decide
  have hchar2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hno_fac : ∀ a b : (ZMod 2)[X], a.Monic → (a.natDegree = 1 ∨ a.natDegree = 2) →
      a * b ≠ f₂ := by
    intro a b ha_mon ha_deg hab
    rcases ha_deg with ha1 | ha2
    · have ha_eq : a = X + C (a.coeff 0) := by
        ext k
        rcases k with _ | _ | k
        · simp
        · have : a.coeff 1 = 1 := by
            simpa [ha1] using (Polynomial.coeff_natDegree (p := a)).trans ha_mon.leadingCoeff
          simp [this]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < k + 2)]
          simp [Polynomial.coeff_X]
      rcases hchar2 (a.coeff 0) with h0 | h1
      · have hev := congrArg (eval (0 : ZMod 2)) hab
        rw [Polynomial.eval_mul, ha_eq, h0, hf₂_ev0] at hev
        simp at hev
      · have hev := congrArg (eval (1 : ZMod 2)) hab
        rw [Polynomial.eval_mul, ha_eq, h1, hf₂_ev1] at hev
        simp only [eval_add, eval_X, eval_C] at hev
        have h2 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h2, zero_mul] at hev
        exact zero_ne_one hev
    · have ha_eq : a = X ^ 2 + C (a.coeff 1) * X + C (a.coeff 0) := by
        ext k
        rcases k with _ | _ | _ | k
        · simp
        · simp
        · have : a.coeff 2 = 1 := by
            simpa [ha2] using (Polynomial.coeff_natDegree (p := a)).trans ha_mon.leadingCoeff
          simp [this]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < k + 3)]
          simp
      rcases hchar2 (a.coeff 0) with h0 | h0
      · have hev := congrArg (eval (0 : ZMod 2)) hab
        rw [Polynomial.eval_mul, ha_eq, h0, hf₂_ev0] at hev
        simp at hev
      · rcases hchar2 (a.coeff 1) with h1 | h1
        · have hev := congrArg (eval (1 : ZMod 2)) hab
          rw [Polynomial.eval_mul, ha_eq, h0, h1, hf₂_ev1] at hev
          simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C] at hev
          have h2 : (1 : ZMod 2) ^ 2 + 0 * 1 + 1 = 0 := by decide
          rw [h2, zero_mul] at hev
          exact zero_ne_one hev
        · have ha_quad : a = X ^ 2 + X + 1 := by rw [ha_eq, h0, h1]; simp
          have hf₂_div : f₂ = a * (X ^ 3 + X ^ 2) + 1 := by
            rw [ha_quad]
            have htwo : (2 : (ZMod 2)[X]) = 0 := by
              rw [← C_ofNat]
              have : (2 : ZMod 2) = 0 := by decide
              rw [this, map_zero]
            have hexp :
                (X ^ 2 + X + 1 : (ZMod 2)[X]) * (X ^ 3 + X ^ 2) + 1 =
                  X ^ 5 + X ^ 2 + 1 + 2 * (X ^ 4 + X ^ 3) := by ring
            rw [hexp, htwo, zero_mul, add_zero]
          have hunit : IsUnit a := isUnit_iff_dvd_one.mpr ⟨b - (X ^ 3 + X ^ 2), by
            rw [mul_sub, hab, hf₂_div]; ring⟩
          have := Polynomial.natDegree_eq_zero_of_isUnit hunit
          omega
  rw [hmap2]
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun u v huv => ?_⟩
  have hf₂0 : f₂ ≠ 0 := fun h0 => by rw [h0] at hf₂_ev0; simp at hf₂_ev0
  have hu0 : u ≠ 0 := fun h => hf₂0 (by simpa [h] using huv)
  have hv0 : v ≠ 0 := fun h => hf₂0 (by simpa [h] using huv)
  have hlc : u.leadingCoeff * v.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← huv, hmon5.leadingCoeff]
  have hu_mon : u.Monic := by
    change u.leadingCoeff = 1
    rcases hchar2 u.leadingCoeff with hu_lc | hu_lc
    · exact absurd hu_lc (fun h0 => by simp [h0] at hlc)
    · exact hu_lc
  have hv_mon : v.Monic := by
    change v.leadingCoeff = 1
    rcases hchar2 v.leadingCoeff with hv_lc | hv_lc
    · exact absurd hv_lc (fun h0 => by simp [h0] at hlc)
    · exact hv_lc
  have hdeg_sum : u.natDegree + v.natDegree = 5 := by
    rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hdeg5]
  by_cases hu1 : IsUnit u
  · exact Or.inl hu1
  · by_cases hv1 : IsUnit v
    · exact Or.inr hv1
    · exfalso
      have hpos_deg : ∀ w : (ZMod 2)[X], w.Monic → ¬ IsUnit w → 1 ≤ w.natDegree := by
        intro w hw_mon hw_nu
        by_contra h0
        have heq := Polynomial.eq_C_of_natDegree_eq_zero (by omega : w.natDegree = 0)
        have hlc0 : w.coeff 0 = 1 := by
          have : w.coeff 0 = w.leadingCoeff := by rw [← Polynomial.coeff_natDegree]; congr 1; omega
          rw [this, hw_mon.leadingCoeff]
        rw [heq, hlc0, map_one] at hw_nu
        exact hw_nu isUnit_one
      have hud := hpos_deg u hu_mon hu1
      have hvd := hpos_deg v hv_mon hv1
      have hcases : (u.natDegree = 1 ∨ u.natDegree = 2) ∨ (v.natDegree = 1 ∨ v.natDegree = 2) := by
        omega
      rcases hcases with hu12 | hv12
      · exact hno_fac u v hu_mon hu12 huv.symm
      · exact hno_fac v u hv_mon hv12 ((mul_comm v u).trans huv.symm)

/-- Irreducibility over `ℚ` of `x^3 + 11x^2 - 11x - 11` via Eisenstein's criterion at `p = 11`. -/
theorem irreducible_quadrinomial_11_neg11_neg11_3 :
    Irreducible ((quadrinomial 11 (-11) (-11) 3).map (algebraMap ℤ ℚ)) :=
  irreducible_quadrinomial_of_eisenstein_aux (by omega) (by decide : Nat.Prime 11)
    (by decide) (by decide) (by decide) (by decide)

/-- Irreducibility over `ℚ` of `x^4 + 5x^2 + 10x + 5` via Eisenstein's criterion at `p = 5`. -/
theorem irreducible_quadrinomial_5_10_5_4 :
    Irreducible ((quadrinomial 5 10 5 4).map (algebraMap ℤ ℚ)) :=
  irreducible_quadrinomial_of_eisenstein_aux (by omega) (by decide : Nat.Prime 5)
    (by decide) (by decide) (by decide) (by decide)

/-- **Discrepancy 1 counterexample (`main.tex` Theorem 1.1(3), line 327)**: for
`f(x) = x^5 + x^2 + 6x + 9` (`a = 1, b = 6, c = 9, n = 5`) and `p = 3`, `b^2 = 4ac`, `3 ∣ D_f`,
`3 ∤ a`, `3 ∣ c`, `l = v_3(5 - 2) = 1 ≥ 1`, `3 ∣ a_1`, and `3 ∤ b_1`, yet `3 ∣ [𝓞 K : ℤ[θ]]`. -/
theorem erratum1_counterexample :
    have : Fact (Irreducible ((quadrinomial 1 6 9 5).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_1_6_9_5⟩
    let _ := numberFieldOfQuadrinomial (a := 1) (b := 6) (c := 9) (n := 5)
    let θ := quadrinomialPrimitiveElement (a := 1) (b := 6) (c := 9) (by omega : 3 ≤ 5)
    (6 : ℤ) ^ 2 = 4 * 1 * 9 ∧
      (3 : ℤ) ∣ (quadrinomial 1 6 9 5).discr ∧
      ¬ (3 : ℤ) ∣ 1 ∧
      (3 : ℤ) ∣ 9 ∧
      padicValNat 3 (5 - 2) = 1 ∧
      (3 : ℤ) ∣ ((1 + (-1 : ℤ) ^ (3 ^ padicValNat 3 (5 - 2))) / 3) ∧
      ¬ (3 : ℤ) ∣ (6 / 3 : ℤ) ∧
      3 ∣ θ.index := by
  have : Fact (Irreducible ((quadrinomial 1 6 9 5).map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_quadrinomial_1_6_9_5⟩
  let _ := numberFieldOfQuadrinomial (a := 1) (b := 6) (c := 9) (n := 5)
  let θ := quadrinomialPrimitiveElement (a := 1) (b := 6) (c := 9) (by omega : 3 ≤ 5)
  have hb : (6 : ℤ) ^ 2 = 4 * 1 * 9 := by norm_num
  have hf : minpoly ℤ θ.1 = quadrinomial 1 6 9 5 :=
    minpoly_quadrinomialPrimitiveElement (n := 5) (by omega)
  have hD : (quadrinomial 1 6 9 5).discr = 3 ^ 8 * 3121 := by
    rw [discr_quadrinomial 1 6 9 (by omega) hb]; norm_num
  have h3D : (3 : ℤ) ∣ (quadrinomial 1 6 9 5).discr := by rw [hD]; norm_num
  have hval : padicValNat 3 (5 - 2) = 1 := by
    have : (5 - 2 : ℕ) = 3 := rfl
    rw [this, Nat.padicValNat_def]
    exact Nat.multiplicity_self (by omega : 1 < 3)
  have h3_ind : 3 ∣ θ.index := by
    by_contra h3
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hcond := (not_dvd_index_iff_conditions θ (by omega) hb hf h3D).mp h3
    rw [SatisfiesIndexCondition_def] at hcond
    norm_num at hcond
  refine ⟨hb, h3D, by decide, by decide, hval, ?_, by decide, h3_ind⟩
  rw [hval]; norm_num

private lemma zmod2_4_sub_7_sub_6 : ∀ z : ZMod 2, (4 : ZMod 2) - 7 - 6 ≠ (1 + 1) * z := by decide

/-- **Discrepancy 2 counterexample (`main.tex` Corollary 1.4, line 349)**: without the quadrinomial
relation `b^2 = 4ac`, `f(x) = x^3 + 11x^2 - 11x - 11` satisfies all stated hypotheses of
Corollary 1.4 and has `𝓞 K = ℤ[θ]`, yet `2 ∣ D_f`, `2 ∤ a`, and `2^2 ∣ D_f`. -/
theorem erratum2_counterexample :
    have : Fact (Irreducible ((quadrinomial 11 (-11) (-11) 3).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_11_neg11_neg11_3⟩
    let _ := numberFieldOfQuadrinomial (a := 11) (b := -11) (c := -11) (n := 3)
    let θ := quadrinomialPrimitiveElement (a := 11) (b := -11) (c := -11) (by omega : 3 ≤ 3)
    (-11 : ℤ) ≠ 1 ∧ (-11 : ℤ) ≠ -1 ∧
      Squarefree (-11 : ℤ) ∧
      (∀ p : ℕ, p.Prime →
        ((p : ℤ) ∣ 11 ↔ (p : ℤ) ∣ -11) ∧ ((p : ℤ) ∣ -11 ↔ (p : ℤ) ∣ -11)) ∧
      (-11 : ℤ) % 4 = 1 ∧
      θ.adjoin = ⊤ ∧
      (2 : ℤ) ∣ (quadrinomial 11 (-11) (-11) 3).discr ∧
      ¬ (2 : ℤ) ∣ 11 ∧
      (2 : ℤ) ^ 2 ∣ (quadrinomial 11 (-11) (-11) 3).discr := by
  have : Fact (Irreducible ((quadrinomial 11 (-11) (-11) 3).map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_quadrinomial_11_neg11_neg11_3⟩
  let _ := numberFieldOfQuadrinomial (a := 11) (b := -11) (c := -11) (n := 3)
  let θ := quadrinomialPrimitiveElement (a := 11) (b := -11) (c := -11) (by omega : 3 ≤ 3)
  have hf : minpoly ℤ θ.1 = quadrinomial 11 (-11) (-11) 3 :=
    minpoly_quadrinomialPrimitiveElement (n := 3) (by omega)
  have hD : (quadrinomial 11 (-11) (-11) 3).discr = 2 ^ 2 * 5 * 11 ^ 2 * 41 := by
    apply Int.cast_injective (α := ℚ)
    have hmon := monic_quadrinomial 11 (-11) (-11) (by omega : 3 ≤ 3)
    have h0 : (quadrinomial 11 (-11) (-11) 3).discr =
        -(C (3 : ℤ) * X ^ 2 + C 22 * X + C (-11)).resultant
          (quadrinomial 11 (-11) (-11) 3) := by
      have hd := discr_eq_neg_one_pow_mul_resultant_deriv hmon
      rw [natDegree_quadrinomial 11 (-11) (-11) (by omega), derivative_quadrinomial] at hd
      simpa using hd
    have h1 := congrArg (Int.castRingHom ℚ) h0
    rw [map_neg, ← Polynomial.resultant_map_map] at h1
    let fQ : ℚ[X] := (quadrinomial 11 (-11) (-11) 3).map (Int.castRingHom ℚ)
    let gQ : ℚ[X] := (C (3 : ℤ) * X ^ 2 + C 22 * X + C (-11)).map (Int.castRingHom ℚ)
    let r₁ : ℚ[X] := C (-308 / 9) * (X - C (1 / 14))
    let q₁ : ℚ[X] := C (1 / 3) * X + C (11 / 9)
    have hfQ_eq : fQ = X ^ 3 + C 11 * X ^ 2 - C 11 * X - C 11 := by
      simp only [fQ, quadrinomial_def, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_neg, Int.coe_castRingHom,
        Int.cast_ofNat, Polynomial.C_neg]
      ring
    have hgQ_eq : gQ = C 3 * X ^ 2 + C 22 * X - C 11 := by
      simp only [gQ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_neg, Int.coe_castRingHom,
        Int.cast_ofNat, Polynomial.C_neg]
      ring
    have hfQ_deg : fQ.natDegree = 3 := by
      rw [hmon.natDegree_map (Int.castRingHom ℚ), natDegree_quadrinomial 11 (-11) (-11) (by omega)]
    have hgQ_deg : gQ.natDegree = 2 := by
      have hlc : gQ.coeff 2 = 3 := by rw [hgQ_eq]; simp
      refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)
        (le_natDegree_of_ne_zero (by rw [hlc]; norm_num))
      rw [hgQ_eq]
      simp [Polynomial.coeff_C, Polynomial.coeff_X_of_ne_one (by omega : k ≠ 1),
        show k ≠ 2 by omega, show k ≠ 0 by omega]
    have hgQ_lc : gQ.leadingCoeff = 3 := by rw [leadingCoeff, hgQ_deg, hgQ_eq]; simp
    have hr₁_deg : r₁.natDegree = 1 := by
      dsimp only [r₁]; rw [natDegree_C_mul (by norm_num), natDegree_X_sub_C]
    have hr₁_lc : r₁.leadingCoeff = -308 / 9 := by
      rw [leadingCoeff, hr₁_deg]
      dsimp only [r₁]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C]
      norm_num
    have hdiv1 : fQ = gQ * q₁ + r₁ := by
      apply mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (9 : ℚ) ≠ 0))
      rw [hfQ_eq, hgQ_eq]
      dsimp only [q₁, r₁]
      have hq9 : C (9 : ℚ) * (C (1 / 3) * X + C (11 / 9)) = C 3 * X + C 11 := by
        simp only [mul_add, ← mul_assoc, ← C_mul]; norm_num
      have hr9 : C (9 : ℚ) * (C (-308 / 9) * (X - C (1 / 14))) = C (-308) * X + C 22 := by
        simp only [mul_sub, ← mul_assoc, ← C_mul]; norm_num
      calc C 9 * (X ^ 3 + C 11 * X ^ 2 - C 11 * X - C 11)
          = (C 3 * X ^ 2 + C 22 * X - C 11) * (C (9 : ℚ) * (C (1 / 3) * X + C (11 / 9))) +
              C (9 : ℚ) * (C (-308 / 9) * (X - C (1 / 14))) := by
            rw [hq9, hr9]; simp only [Polynomial.C_neg, map_ofNat]; ring
        _ = C 9 * ((C 3 * X ^ 2 + C 22 * X - C 11) * (C (1 / 3) * X + C (11 / 9)) +
              C (-308 / 9) * (X - C (1 / 14))) := by ring
    have hres1 : fQ.resultant gQ = 9 * r₁.resultant gQ := by
      rw [resultant_eq_pow_mul_resultant_rem hdiv1
        (by intro h0; rw [h0] at hgQ_lc; norm_num at hgQ_lc) (by omega),
        hfQ_deg, hgQ_deg, hr₁_deg, hgQ_lc]
      norm_num
    have hres2 : r₁.resultant gQ = gQ.resultant r₁ := by
      rw [resultant_swap, hr₁_deg, hgQ_deg]; norm_num
    have hr₁_splits : r₁.Splits :=
      Polynomial.Splits.mul (Polynomial.Splits.C (-308 / 9))
        (Polynomial.Splits.X_sub_C (1 / 14 : ℚ))
    have hr₁_roots : r₁.roots = {1 / 14} := by
      dsimp only [r₁]; rw [roots_C_mul _ (by norm_num), roots_X_sub_C]
    have hres3 : gQ.resultant r₁ = -99220 / 9 := by
      rw [resultant_eq_pow_mul_prod_eval gQ r₁ hr₁_splits, hgQ_deg, hr₁_deg, hr₁_lc, hr₁_roots]
      simp [gQ, eval_add, eval_mul, eval_pow, eval_X]
      norm_num
    have hdegG : (C (3 : ℤ) * X ^ 2 + C 22 * X + C (-11)).natDegree = 2 := by
      refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)
        (le_natDegree_of_ne_zero (by simp [Polynomial.coeff_X_of_ne_one]))
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, show k ≠ 2 by omega, show (1 : ℕ) ≠ k by omega,
        show k ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero]
    have hdegF : (quadrinomial 11 (-11) (-11) 3).natDegree = 3 :=
      natDegree_quadrinomial 11 (-11) (-11) (by omega)
    rw [hdegG, hdegF] at h1
    simp only [Int.coe_castRingHom] at h1
    have hswap0 := resultant_swap gQ fQ
    rw [hgQ_deg, hfQ_deg] at hswap0
    rw [hfQ_deg, hgQ_deg, hr₁_deg] at hres1
    rw [hr₁_deg, hgQ_deg] at hres2
    rw [hgQ_deg, hr₁_deg] at hres3
    change ((quadrinomial 11 (-11) (-11) 3).discr : ℚ) = (2 ^ 2 * 5 * 11 ^ 2 * 41 : ℤ)
    rw [h1, hswap0, hres1, hres2, hres3]
    norm_num
  have hsq11 : Squarefree (-11 : ℤ) :=
    (Associated.squarefree_iff (by exact ⟨-1, by norm_num⟩ : Associated (11 : ℤ) (-11))).mp
      (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).squarefree
  have hadj : θ.adjoin = ⊤ := by
    rw [← θ.index_eq_one_iff]
    by_contra hind_ne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hind_ne1
    have hpD : (p : ℤ) ^ 2 ∣ (quadrinomial 11 (-11) (-11) 3).discr := by
      rw [← hf, IntegralPrimitiveElement.discr_minpoly_eq_index_sq_mul_discr θ]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hpdvd) 2) _
    rw [hD] at hpD
    have hp_abs : p ^ 2 ∣ 2 ^ 2 * 5 * 11 ^ 2 * 41 := by
      have := Int.ofNat_dvd_left.mp hpD; norm_num at this; exact this
    have hp_cases : p = 2 ∨ p = 11 := by
      have h1 : p ∣ 2 ^ 2 * 5 * 11 ^ 2 * 41 := dvd_trans (dvd_pow_self p (by decide)) hp_abs
      rcases hp.dvd_mul.mp h1 with h2511 | h41
      · rcases hp.dvd_mul.mp h2511 with h25 | h11
        · rcases hp.dvd_mul.mp h25 with h2 | h5
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h2))
          · exfalso
            have h5_eq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5
            subst h5_eq; norm_num at hp_abs
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h11))
      · exfalso
        have h41_eq : p = 41 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h41
        subst h41_eq; norm_num at hp_abs
    rcases hp_cases with rfl | rfl
    · have : Fact (Nat.Prime 2) := ⟨by decide⟩
      have h2_ndvd : ¬ 2 ∣ θ.index := by
        rw [not_dvd_index_dedekind_iff θ
          (ι := Unit) (φ := fun _ => X + 1) (e := fun _ => 3)
          (fun _ => (Polynomial.monic_X_add_C (1 : ZMod 2)).irreducible_of_degree_eq_one
            (Polynomial.degree_X_add_C _))
          (fun _ => Polynomial.monic_X_add_C 1) (fun _ _ _ => rfl) (fun _ => by decide)
          (Φ := fun _ => X + 1) (fun _ => by simp [Polynomial.map_add, Polynomial.map_X])
          (H := C (4 : ℤ) * X ^ 2 - C (7 : ℤ) * X - C (6 : ℤ))
          (by rw [hf, quadrinomial_def]; simp; ring)]
        intro _; right; intro hdvd
        exact zmod2_4_sub_7_sub_6 _ (by simpa using congrArg (eval (1 : ZMod 2)) hdvd.choose_spec)
      exact h2_ndvd hpdvd
    · have : Fact (Nat.Prime 11) := ⟨by decide⟩
      have h11_ndvd : ¬ 11 ∣ θ.index := by
        rw [not_dvd_index_dedekind_iff θ
          (ι := Unit) (φ := fun _ => X) (e := fun _ => 3)
          (fun _ => irreducible_X) (fun _ => monic_X) (fun _ _ _ => rfl) (fun _ => by decide)
          (Φ := fun _ => X) (fun _ => by simp) (H := X ^ 2 - X - 1)
          (by rw [hf, quadrinomial_def]; simp; ring)]
        intro _; right; intro hdvd
        have hev := congrArg (eval (0 : ZMod 11)) hdvd.choose_spec
        simp at hev
      exact h11_ndvd hpdvd
  refine ⟨by decide, by decide, hsq11, fun p _ => ⟨dvd_neg.symm, Iff.rfl⟩, by decide, hadj,
    by rw [hD]; norm_num, by decide, by rw [hD]; norm_num⟩

/-- **Discrepancy 3 counterexample (`main.tex` Lemma 2.1(2)–(3), lines 366 and 368)**: for
`f(x) = x^3`, `g(x) = x - 2`, `q(x) = x^2 + 2x + 4`, and `r(x) = 8`, `f = g * q + r`,
`deg r < deg g`, and `g` splits, yet `R(f, g) = -8` whereas both
`g.leadingCoeff^(deg f - deg r) * R(r, g)` and `g.leadingCoeff^(deg f) * ∏ f(γ)` equal `8`. -/
theorem erratum3_counterexample :
    let f : ℤ[X] := X ^ 3
    let g : ℤ[X] := X - C 2
    let q : ℤ[X] := X ^ 2 + C 2 * X + C 4
    let r : ℤ[X] := C 8
    f = g * q + r ∧
      r.natDegree < g.natDegree ∧
      f.resultant g = -8 ∧
      g.leadingCoeff ^ (f.natDegree - r.natDegree) * r.resultant g = 8 ∧
      g.Splits ∧
      g.leadingCoeff ^ f.natDegree * (g.roots.map f.eval).prod = 8 := by
  dsimp only
  refine ⟨by simp only [map_ofNat]; ring, ?_, ?_, ?_, Splits.X_sub_C 2, ?_⟩
  · rw [natDegree_C, natDegree_X_sub_C]; decide
  · rw [resultant_eq_pow_mul_prod_eval _ _ (Splits.X_sub_C 2), natDegree_X_pow,
      natDegree_X_sub_C, leadingCoeff_X_sub_C, roots_X_sub_C]
    norm_num
  · rw [resultant_eq_pow_mul_prod_eval _ _ (Splits.X_sub_C 2), natDegree_C,
      natDegree_X_sub_C, leadingCoeff_X_sub_C, roots_X_sub_C]
    simp
  · rw [natDegree_X_pow, leadingCoeff_X_sub_C, roots_X_sub_C]
    norm_num

/-- **Discrepancy 4 counterexample (`main.tex` Lemma 2.2(1), `\eqref{df}`, line 382 & Example 4.2,
line 534)**:
1. For `f(x) = x^4 + x^2 + 2x + 1` (`n = 4, a = 1, b = 2, c = 1, b^2 = 4ac`), the true discriminant
   is `D_f = 272`, whereas the paper's formula `(-1)^{4*3/2}[4^4(-1)^3 - 4*2^2*1^4]` gives `-272`.
2. For `f(x) = x^4 + 5x^2 + 10x + 5` (`c = 5 ≡ 1 (mod 4)`), `2 ∤ c` and
   `2^2 ∣ D_f = 2^4 * 3 * 5^3 * 7`, yet `𝓞 K = ℤ[θ]`. -/
theorem erratum4_counterexample :
    ((quadrinomial 1 2 1 4).discr = 272 ∧
      (-1 : ℤ) ^ (4 * 3 / 2) * (4 ^ 4 * (-1) ^ 3 - 4 * 2 ^ 2 * 1 ^ 4) = -272) ∧
    (have : Fact (Irreducible ((quadrinomial 5 10 5 4).map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_quadrinomial_5_10_5_4⟩
     let _ := numberFieldOfQuadrinomial (a := 5) (b := 10) (c := 5) (n := 4)
     let θ := quadrinomialPrimitiveElement (a := 5) (b := 10) (c := 5) (by omega : 3 ≤ 4)
     (5 : ℤ) % 4 = 1 ∧
       ¬ (2 : ℤ) ∣ 5 ∧
       (2 : ℤ) ^ 2 ∣ (quadrinomial 5 10 5 4).discr ∧
       θ.adjoin = ⊤) := by
  refine ⟨⟨?_, by norm_num⟩, ?_⟩
  · rw [discr_quadrinomial 1 2 1 (by omega) (by norm_num)]; norm_num
  · have : Fact (Irreducible ((quadrinomial 5 10 5 4).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_5_10_5_4⟩
    let _ := numberFieldOfQuadrinomial (a := 5) (b := 10) (c := 5) (n := 4)
    let θ := quadrinomialPrimitiveElement (a := 5) (b := 10) (c := 5) (by omega : 3 ≤ 4)
    have hb : (10 : ℤ) ^ 2 = 4 * 5 * 5 := by norm_num
    have hf : minpoly ℤ θ.1 = quadrinomial 5 10 5 4 :=
      minpoly_quadrinomialPrimitiveElement (n := 4) (by omega)
    have hD : (quadrinomial 5 10 5 4).discr = 2 ^ 4 * 3 * 5 ^ 3 * 7 := by
      rw [discr_quadrinomial 5 10 5 (by omega) hb]; norm_num
    have hadj : θ.adjoin = ⊤ := by
      rw [adjoin_eq_top_iff_conditions θ (by omega) hb hf]
      intro p hp hpD
      have hpD_nat : p ∣ 2 ^ 4 * 3 * 5 ^ 3 * 7 := by rw [hD] at hpD; exact Int.ofNat_dvd_left.mp hpD
      have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
        rcases hp.dvd_mul.mp hpD_nat with h235 | h7
        · rcases hp.dvd_mul.mp h235 with h23 | h5
          · rcases hp.dvd_mul.mp h23 with h2 | h3
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h2))
            · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3))
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
              (hp.dvd_of_dvd_pow h5))))
        · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7)))
      rcases hp_cases with rfl | rfl | rfl | rfl <;>
        · rw [SatisfiesIndexCondition_def, hD]; norm_num
    exact ⟨by decide, by decide, by rw [hD]; norm_num, hadj⟩

/-! ### Explicit Refutations of the Seven Literal Printed False Claims -/

private theorem discr_quadrinomial_1_6_9_5 :
    (quadrinomial 1 6 9 5).discr = 3 ^ 8 * 3121 := by
  rw [discr_quadrinomial 1 6 9 (by omega) (by norm_num)]
  norm_num

private theorem printed_cond_1_6_9_5_three :
    PrintedSatisfiesIndexCondition 1 6 9 5 3 := by
  obtain ⟨_, _, _, _, hval, ha1, hb1, _⟩ := erratum1_counterexample
  rw [PrintedSatisfiesIndexCondition_def,
    ite_eq_right (fun h => absurd h.1 (by decide)),
    ite_eq_right (fun h => absurd h.1 (by decide)),
    ite_eq_left (by decide)]
  exact ⟨by omega, Or.inl ⟨ha1, hb1⟩⟩

/-- **Refutation 1 (literal printed Theorem 1.1, `main.tex:320–330`)**: the printed equivalence
`¬ p ∣ [𝓞 K : ℤ[θ]] ↔ PrintedSatisfiesIndexCondition a b c n p` is false under all standing
hypotheses, as witnessed by `f(x) = x^5 + x^2 + 6x + 9` and `p = 3`. -/
theorem printed_theorem1_1_false :
    ¬ (∀ (K : Type) [Field K] [NumberField K] (θ : IntegralPrimitiveElement K)
        (a b c : ℤ) (n : ℕ), 3 ≤ n → b ^ 2 = 4 * a * c →
        minpoly ℤ θ.1 = quadrinomial a b c n →
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (quadrinomial a b c n).discr →
          (¬ p ∣ θ.index ↔ PrintedSatisfiesIndexCondition a b c n p)) := by
  intro hthm
  have : Fact (Irreducible ((quadrinomial 1 6 9 5).map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_quadrinomial_1_6_9_5⟩
  let _ := numberFieldOfQuadrinomial (a := 1) (b := 6) (c := 9) (n := 5)
  let θ := quadrinomialPrimitiveElement (a := 1) (b := 6) (c := 9) (by omega : 3 ≤ 5)
  obtain ⟨hb, h3D, _, _, _, _, _, h3_ind⟩ := erratum1_counterexample
  have hf : minpoly ℤ θ.1 = quadrinomial 1 6 9 5 :=
    minpoly_quadrinomialPrimitiveElement (n := 5) (by omega)
  exact (hthm _ θ 1 6 9 5 (by omega) hb hf 3 (by decide) h3D).mpr
    printed_cond_1_6_9_5_three h3_ind

/-- **Refutation 2 (literal printed Corollary 1.2, `main.tex:333–336`)**: the printed power-basis
criterion using `PrintedSatisfiesIndexCondition` is false under all standing hypotheses, as
witnessed by `f(x) = x^5 + x^2 + 6x + 9` (`D_f = 3^8 * 3121`, `3121` prime). -/
theorem printed_corollary1_2_false :
    ¬ (∀ (K : Type) [Field K] [NumberField K] (θ : IntegralPrimitiveElement K)
        (a b c : ℤ) (n : ℕ), 3 ≤ n → b ^ 2 = 4 * a * c →
        minpoly ℤ θ.1 = quadrinomial a b c n →
        (θ.adjoin = ⊤ ↔
          ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (quadrinomial a b c n).discr →
            PrintedSatisfiesIndexCondition a b c n p)) := by
  intro hcor
  have : Fact (Irreducible ((quadrinomial 1 6 9 5).map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_quadrinomial_1_6_9_5⟩
  let _ := numberFieldOfQuadrinomial (a := 1) (b := 6) (c := 9) (n := 5)
  let θ := quadrinomialPrimitiveElement (a := 1) (b := 6) (c := 9) (by omega : 3 ≤ 5)
  obtain ⟨hb, _, _, _, _, _, _, h3_ind⟩ := erratum1_counterexample
  have hf : minpoly ℤ θ.1 = quadrinomial 1 6 9 5 :=
    minpoly_quadrinomialPrimitiveElement (n := 5) (by omega)
  have hall : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (quadrinomial 1 6 9 5).discr →
      PrintedSatisfiesIndexCondition 1 6 9 5 p := by
    intro p hp hpD
    rw [discr_quadrinomial_1_6_9_5] at hpD
    have hp_nat : p ∣ 3 ^ 8 * 3121 := Int.ofNat_dvd_left.mp hpD
    rcases hp.dvd_mul.mp hp_nat with h3 | h3121
    · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h3)
      subst hp3; exact printed_cond_1_6_9_5_three
    · have hp3121 : p = 3121 := (Nat.prime_dvd_prime_iff_eq hp prime_3121).mp h3121
      subst hp3121
      rw [PrintedSatisfiesIndexCondition_def, discr_quadrinomial_1_6_9_5]
      norm_num
  have hind1 : θ.index = 1 := θ.index_eq_one_iff.mpr ((hcor _ θ 1 6 9 5 (by omega) hb hf).mpr hall)
  rw [hind1] at h3_ind
  exact absurd h3_ind (by decide)

/-- **Refutation 3 (literal printed Corollary 1.4, `main.tex:349`)**: omitting `b^2 = 4ac`, the
literal printed criterion is false even under all stated hypotheses and `n ≥ 3`, as witnessed by
`f(x) = x^3 + 11x^2 - 11x - 11`. -/
theorem printed_corollary1_4_false :
    ¬ (∀ (K : Type) [Field K] [NumberField K] (θ : IntegralPrimitiveElement K)
        (a b c : ℤ) (n : ℕ), 3 ≤ n →
        minpoly ℤ θ.1 = quadrinomial a b c n →
        (c ≠ 1 ∧ c ≠ -1) → Squarefree c →
        (∀ p : ℕ, p.Prime → ((p : ℤ) ∣ a ↔ (p : ℤ) ∣ b) ∧ ((p : ℤ) ∣ b ↔ (p : ℤ) ∣ c)) →
        ((2 : ℤ) ∣ c ∨ a % 4 = 1 ∨ c % 4 = 1) →
        (θ.adjoin = ⊤ ↔
          ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (quadrinomial a b c n).discr → ¬ (p : ℤ) ∣ a →
            ¬ (p : ℤ) ^ 2 ∣ (quadrinomial a b c n).discr)) := by
  intro hcor
  have : Fact (Irreducible ((quadrinomial 11 (-11) (-11) 3).map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_quadrinomial_11_neg11_neg11_3⟩
  let _ := numberFieldOfQuadrinomial (a := 11) (b := -11) (c := -11) (n := 3)
  let θ := quadrinomialPrimitiveElement (a := 11) (b := -11) (c := -11) (by omega : 3 ≤ 3)
  obtain ⟨hc1, hcm1, hsq, hsame, hmod4, hadj, h2D, h2a, h4D⟩ := erratum2_counterexample
  have hf : minpoly ℤ θ.1 = quadrinomial 11 (-11) (-11) 3 :=
    minpoly_quadrinomialPrimitiveElement (n := 3) (by omega)
  exact (hcor _ θ 11 (-11) (-11) 3 (by omega) hf ⟨hc1, hcm1⟩ hsq hsame
    (Or.inr (Or.inr hmod4))).mp hadj 2 Nat.prime_two h2D h2a h4D

/-- **Refutation 4 (literal printed Corollary 1.6, `main.tex:358–360`)**: with the literal printed
Theorem 1.1 conditions, the explicit formula for `|d_K|` fails on `f(x) = x^5 + x^2 + 6x + 9`
(`|D_f| = 3^8 * 3121`, `3 ∣ b = 6`, `3121 ∤ b`, yet `|d_K| ≠ 3^8 * 3121`). -/
theorem printed_corollary1_6_false :
    ¬ (∀ (K : Type) [Field K] [NumberField K] (θ : IntegralPrimitiveElement K)
        (a b c : ℤ) (n : ℕ), 3 ≤ n → b ^ 2 = 4 * a * c →
        minpoly ℤ θ.1 = quadrinomial a b c n →
        (∀ p : ℕ, p.Prime → (p : ℤ) ∣ b → (p : ℤ) ∣ (quadrinomial a b c n).discr →
          PrintedSatisfiesIndexCondition a b c n p) →
        (NumberField.discr K).natAbs =
          (∏ p ∈ (quadrinomial a b c n).discr.natAbs.primeFactors.filter
              (fun p : ℕ => (p : ℤ) ∣ b),
            p ^ padicValNat p (quadrinomial a b c n).discr.natAbs) *
          (∏ p ∈ (quadrinomial a b c n).discr.natAbs.primeFactors.filter
              (fun p : ℕ => ¬ (p : ℤ) ∣ b),
            p ^ (padicValNat p (quadrinomial a b c n).discr.natAbs % 2))) := by
  intro hcor
  have : Fact (Irreducible ((quadrinomial 1 6 9 5).map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_quadrinomial_1_6_9_5⟩
  let _ := numberFieldOfQuadrinomial (a := 1) (b := 6) (c := 9) (n := 5)
  let θ := quadrinomialPrimitiveElement (a := 1) (b := 6) (c := 9) (by omega : 3 ≤ 5)
  obtain ⟨hb, _, _, _, _, _, _, h3_ind⟩ := erratum1_counterexample
  have hf : minpoly ℤ θ.1 = quadrinomial 1 6 9 5 :=
    minpoly_quadrinomialPrimitiveElement (n := 5) (by omega)
  have hcond : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 6 → (p : ℤ) ∣ (quadrinomial 1 6 9 5).discr →
      PrintedSatisfiesIndexCondition 1 6 9 5 p := by
    intro p hp hp6 hpD
    rw [discr_quadrinomial_1_6_9_5] at hpD
    have hp_nat : p ∣ 3 ^ 8 * 3121 := Int.ofNat_dvd_left.mp hpD
    rcases hp.dvd_mul.mp hp_nat with h3 | h3121
    · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h3)
      subst hp3; exact printed_cond_1_6_9_5_three
    · have hp3121 : p = 3121 := (Nat.prime_dvd_prime_iff_eq hp prime_3121).mp h3121
      subst hp3121; exact absurd hp6 (by decide)
  have hd_eq := hcor _ θ 1 6 9 5 (by omega) hb hf hcond
  have hD_abs : (quadrinomial 1 6 9 5).discr.natAbs = 3 ^ 8 * 3121 := by
    rw [discr_quadrinomial_1_6_9_5]; norm_num
  have hp3 : Nat.Prime 3 := by decide
  have hpf : (3 ^ 8 * 3121 : ℕ).primeFactors = {3, 3121} := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_pow _ (by decide), hp3.primeFactors, prime_3121.primeFactors]
    ext q; simp
  have hfilt1 : ({3, 3121} : Finset ℕ).filter (fun p : ℕ => (p : ℤ) ∣ 6) = {3} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hq⟩
      · rfl
      · exact absurd hq (by decide)
    · rintro rfl; exact ⟨Or.inl rfl, by decide⟩
  have hfilt2 : ({3, 3121} : Finset ℕ).filter (fun p : ℕ => ¬ (p : ℤ) ∣ 6) = {3121} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hq⟩
      · exact absurd (by decide : (3 : ℤ) ∣ 6) hq
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, by decide⟩
  have hv3 : padicValNat 3 (3 ^ 8 * 3121) = 8 := by
    have : Fact (Nat.Prime 3) := ⟨hp3⟩
    rw [Nat.padicValNat_def, Nat.multiplicity_mul (by decide) (by decide), Nat.multiplicity_pow,
      Nat.multiplicity_self (by decide), mul_one,
      multiplicity_eq_zero_of_not_dvd (by decide), add_zero]
  have hv3121 : padicValNat 3121 (3 ^ 8 * 3121) = 1 := by
    have : Fact (Nat.Prime 3121) := ⟨prime_3121⟩
    rw [Nat.padicValNat_def, Nat.multiplicity_mul (by decide) (by decide),
      multiplicity_eq_zero_of_not_dvd (by decide), Nat.multiplicity_self (by decide), zero_add]
  rw [hD_abs, hpf, hfilt1, hfilt2, Finset.prod_singleton, Finset.prod_singleton,
    hv3, hv3121] at hd_eq
  have hrel := congrArg Int.natAbs θ.discr_minpoly_eq_index_sq_mul_discr
  rw [hf, hD_abs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, hd_eq] at hrel
  have hind_ge3 : 3 ≤ θ.index := Nat.le_of_dvd θ.index_pos h3_ind
  have hsq_ge9 : 9 ≤ θ.index ^ 2 := by nlinarith
  have hrel' : 3 ^ 8 * 3121 = θ.index ^ 2 * (3 ^ 8 * 3121) := by simpa using hrel
  nlinarith

/-- **Refutation 5a (literal printed Lemma 2.1(2), `main.tex:366`)**: omitting the sign factor
`(-1)^{n(m - k)}` makes the resultant division identity false, as witnessed by `f(x) = x^3`,
`g(x) = x - 2`, `r(x) = 8`. -/
theorem printed_lemma2_1_2_false :
    ¬ (∀ f g q r : ℤ[X], f ≠ 0 → g ≠ 0 → r ≠ 0 → f = g * q + r → r.natDegree < g.natDegree →
        f.resultant g = g.leadingCoeff ^ (f.natDegree - r.natDegree) * r.resultant g) := by
  intro hlem
  obtain ⟨hdiv, hlt, hres, hrhs, _, _⟩ := erratum3_counterexample
  have hf0 : (X ^ 3 : ℤ[X]) ≠ 0 := pow_ne_zero 3 X_ne_zero
  have hg0 : (X - C 2 : ℤ[X]) ≠ 0 := (monic_X_sub_C (2 : ℤ)).ne_zero
  have hr0 : (C 8 : ℤ[X]) ≠ 0 := C_ne_zero.mpr (by decide)
  have heq := hlem _ _ _ _ hf0 hg0 hr0 hdiv hlt
  omega

/-- **Refutation 5b (literal printed Lemma 2.1(3), `main.tex:368`)**: omitting the sign factor
`(-1)^{mn}` makes the resultant root-product identity false, as witnessed by `f(x) = x^3` and
`g(x) = x - 2`. -/
theorem printed_lemma2_1_3_false :
    ¬ (∀ f g : ℤ[X], f ≠ 0 → g ≠ 0 → g.Splits →
        f.resultant g = g.leadingCoeff ^ f.natDegree * (g.roots.map f.eval).prod) := by
  intro hlem
  obtain ⟨_, _, hres, _, hsplits, hprod⟩ := erratum3_counterexample
  have hf0 : (X ^ 3 : ℤ[X]) ≠ 0 := pow_ne_zero 3 X_ne_zero
  have hg0 : (X - C 2 : ℤ[X]) ≠ 0 := (monic_X_sub_C (2 : ℤ)).ne_zero
  have heq := hlem _ _ hf0 hg0 hsplits
  omega

/-- **Refutation 5 (literal printed Lemma 2.1(2) and (3), `main.tex:366–368`)**: the conjunction of
literal printed Lemma 2.1(2) and Lemma 2.1(3) is false (indeed each part is individually false). -/
theorem printed_lemma2_1_false :
    ¬ ((∀ f g q r : ℤ[X], f ≠ 0 → g ≠ 0 → r ≠ 0 → f = g * q + r → r.natDegree < g.natDegree →
          f.resultant g = g.leadingCoeff ^ (f.natDegree - r.natDegree) * r.resultant g) ∧
       (∀ f g : ℤ[X], f ≠ 0 → g ≠ 0 → g.Splits →
          f.resultant g = g.leadingCoeff ^ f.natDegree * (g.roots.map f.eval).prod)) :=
  fun h => printed_lemma2_1_2_false h.1

/-- **Refutation 6 (literal printed Lemma 2.2(1), `main.tex:382`, `\eqref{df}`)**: the printed
discriminant formula fails for even `n ≥ 3`, as witnessed by `f(x) = x^4 + x^2 + 2x + 1`. -/
theorem printed_lemma2_2_1_false :
    ¬ (∀ (a b c : ℤ) (n : ℕ), 3 ≤ n → b ^ 2 = 4 * a * c →
        (quadrinomial a b c n).discr =
          (-1) ^ (n * (n - 1) / 2) *
            ((n : ℤ) ^ n * (-c) ^ (n - 1) - 4 * ((n - 2 : ℤ) ^ (n - 2)) * (b / 2) ^ n)) := by
  intro hlem
  obtain ⟨⟨hdiscr, _⟩, _⟩ := erratum4_counterexample
  have heq := hlem 1 2 1 4 (by omega) (by norm_num)
  norm_num [hdiscr] at heq

/-- **Refutation 7a (literal printed Section 4, Example 4.2 discriminant formula, `main.tex:534`)**:
for `c ≡ 1 (mod 4)` and irreducible `f(x) = x^n + c(x^2 + 2x + 1)`, the printed discriminant
formula has the wrong sign for even `n`, as witnessed by `n = 4, c = 5`. -/
theorem printed_example2_discr_false :
    ¬ (∀ (c : ℤ) (n : ℕ), 3 ≤ n → c % 4 = 1 →
        Irreducible ((quadrinomial c (2 * c) c n).map (algebraMap ℤ ℚ)) →
        (quadrinomial c (2 * c) c n).discr =
          (-1) ^ (n * (n - 1) / 2) * c ^ (n - 1) *
            ((-1) ^ (n - 1) * (n : ℤ) ^ n - 4 * ((n - 2 : ℤ) ^ (n - 2)) * c)) := by
  intro hclaim
  have heq := hclaim 5 4 (by omega) (by decide) irreducible_quadrinomial_5_10_5_4
  rw [discr_quadrinomial 5 (2 * 5) 5 (by omega) (by norm_num)] at heq
  norm_num at heq

/-- **Refutation 7b (literal printed Section 4, Example 4.2 monogenicity criterion,
`main.tex:534`)**: omitting `p ≠ 2` from the `p ∤ c` condition makes the printed monogenicity
equivalence false for even `n`, as witnessed by `f(x) = x^4 + 5(x^2 + 2x + 1)`. -/
theorem printed_example2_monogenicity_false :
    ¬ (∀ (K : Type) [Field K] [NumberField K] (θ : IntegralPrimitiveElement K) (c : ℤ) (n : ℕ),
        3 ≤ n → c % 4 = 1 → minpoly ℤ θ.1 = quadrinomial c (2 * c) c n →
        (θ.adjoin = ⊤ ↔
          ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (quadrinomial c (2 * c) c n).discr →
            ((p : ℤ) ∣ c → ¬ (p : ℤ) ^ 2 ∣ c) ∧
            (¬ (p : ℤ) ∣ c → ¬ (p : ℤ) ^ 2 ∣ (quadrinomial c (2 * c) c n).discr))) := by
  intro hclaim
  have : Fact (Irreducible ((quadrinomial 5 10 5 4).map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_quadrinomial_5_10_5_4⟩
  let _ := numberFieldOfQuadrinomial (a := 5) (b := 10) (c := 5) (n := 4)
  let θ := quadrinomialPrimitiveElement (a := 5) (b := 10) (c := 5) (by omega : 3 ≤ 4)
  obtain ⟨_, h5mod4, h2n5, h4D, hadj⟩ := erratum4_counterexample
  have hf : minpoly ℤ θ.1 = quadrinomial 5 (2 * 5) 5 4 :=
    minpoly_quadrinomialPrimitiveElement (n := 4) (by omega)
  have h2D : (2 : ℤ) ∣ (quadrinomial 5 (2 * 5) 5 4).discr :=
    dvd_trans (dvd_pow_self (2 : ℤ) (by decide : 2 ≠ 0)) h4D
  exact ((hclaim _ θ 5 4 (by omega) h5mod4 hf).mp hadj 2 Nat.prime_two h2D).2 h2n5 h4D

/-- **Refutation 7 (literal printed Section 4, Example 4.2, `main.tex:534`)**: neither the printed
discriminant formula nor the printed monogenicity criterion of Example 4.2 holds. -/
theorem printed_example2_false :
    ¬ ((∀ (c : ℤ) (n : ℕ), 3 ≤ n → c % 4 = 1 →
          Irreducible ((quadrinomial c (2 * c) c n).map (algebraMap ℤ ℚ)) →
          (quadrinomial c (2 * c) c n).discr =
            (-1) ^ (n * (n - 1) / 2) * c ^ (n - 1) *
              ((-1) ^ (n - 1) * (n : ℤ) ^ n - 4 * ((n - 2 : ℤ) ^ (n - 2)) * c)) ∨
       (∀ (K : Type) [Field K] [NumberField K] (θ : IntegralPrimitiveElement K) (c : ℤ) (n : ℕ),
          3 ≤ n → c % 4 = 1 → minpoly ℤ θ.1 = quadrinomial c (2 * c) c n →
          (θ.adjoin = ⊤ ↔
            ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (quadrinomial c (2 * c) c n).discr →
              ((p : ℤ) ∣ c → ¬ (p : ℤ) ^ 2 ∣ c) ∧
              (¬ (p : ℤ) ∣ c → ¬ (p : ℤ) ^ 2 ∣ (quadrinomial c (2 * c) c n).discr)))) := by
  rintro (h | h)
  · exact printed_example2_discr_false h
  · exact printed_example2_monogenicity_false h

end Papers.arxiv_2303_03138
