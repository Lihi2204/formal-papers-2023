module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Khalil Shivji, "Polynomial
   representation of additive cyclic codes and new quantum codes", arXiv:2301.00753 (v1),
   https://arxiv.org/abs/2301.00753. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00753.NearlySelfOrthogonalParameter

/-!
# Cyclotomic Coset Counts and Classification of `e(C) = 2`

Formalization of Section 4 (`AdditiveCyclicCodes_Dastbasteh-Shivji.tex`, lines 630–665) of
Dastbasteh and Shivji (`arXiv:2301.00753v1`):

1. **Lemma 4.9**: Exact counts `gcd(n, p - 1)` and `(gcd(n, p^2 - 1) - gcd(n, p - 1)) / 2` of
   singleton and size-two `p`-cyclotomic cosets modulo `n` (`card_singleton_cyclotomicCosets` and
   `card_sizeTwo_cyclotomicCosets`).
2. **Theorem 4.10**: Classification of additive cyclic codes with `e(C) = 2` in full generality
   (`polyNearlySelfOrthogonalParam_eq_two_iff`) and the two-case specialization when
   `gcd(n, p - 1) ≤ 2`, e.g., `p ∈ {2, 3}`
   (`polyNearlySelfOrthogonalParam_eq_two_iff_of_gcd_le_two`).

## Formalization Notes

* **Theorem 4.10 (lines 650–658)**: The paper states that `e(C) = 2` if and only if all
  components satisfy Theorem 4.6 except one corresponding to (1) a singleton coset in `B₁` or (2) a
  size-two coset in `B₂`. When `gcd(n, p - 1) > 2` (which requires `p ≥ 5`), non-self-negating
  pairs of singleton cosets `(Z'_j, -Z'_j)` (`|Z'_j| = 1`, `f_{j1} ≠ f_{j2}`) also yield
  `e(C) = 2|Z'_j| = 2` via sets `B₃` or `B₅` of Theorem 4.8 (for example, `p = 5, n = 4`,
  `f₁ = X - 2`, `f₂ = X - 3`, `C_{f₁} = N_{f₁}`, `C_{f₂} = ⟨u_{f₂}⟩`).
-/

@[expose] public section

open Finset Polynomial Submodule

namespace Papers.arxiv_2301_00753

attribute [local instance] zmodPolyModulePolyQuot

/-! ### Lemma 4.9 (Singleton & Size-Two `p`-Cyclotomic Cosets) and Theorem 4.10 (`e(C) = 2`) -/

section LowDefectClassification

/-- Set of elements `a : ZMod n` forming singleton `p`-cyclotomic cosets modulo `n`
(`p * a = a` in `ZMod n`, Lemma 4.9(i)). -/
def singletonCyclotomicElements (p n : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter fun a : ZMod n ↦ (p : ZMod n) * a = a

/-- Set of elements `a : ZMod n` lying in size-two `p`-cyclotomic cosets modulo `n`
(`p^2 * a = a` and `p * a ≠ a` in `ZMod n`, Lemma 4.9(ii)). -/
def sizeTwoCyclotomicElements (p n : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter fun a : ZMod n ↦ (p : ZMod n) ^ 2 * a = a ∧ (p : ZMod n) * a ≠ a

private theorem card_zmod_nat_mul_eq_zero (n m : ℕ) [NeZero n] :
    (Finset.univ.filter fun a : ZMod n ↦ ((m : ℕ) : ZMod n) * a = 0).card = Nat.gcd n m ∧
    (Finset.univ.filter fun a : ZMod n ↦ ((m : ℕ) : ZMod n) * a = 0) =
      (Finset.range (Nat.gcd n m)).image
        fun k : ℕ ↦ ((k * (n / Nat.gcd n m) : ℕ) : ZMod n) := by
  let d := Nat.gcd n m; have hn_pos : 0 < n := NeZero.pos n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m hn_pos
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n m; have hd_dvd_m : d ∣ m := Nat.gcd_dvd_right n m
  let q := n / d; have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd_n) hd_pos
  have hdq : d * q = n := Nat.mul_div_cancel' hd_dvd_n
  have hcop_qm : Nat.Coprime q (m / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hmem_iff : ∀ a : ZMod n,
      (((m : ℕ) : ZMod n) * a = 0) ↔ ∃ k ∈ Finset.range d, ((k * q : ℕ) : ZMod n) = a := by
    intro a
    have ha_val : a = ((a.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val a).symm
    have hmul_zero : (((m : ℕ) : ZMod n) * a = 0) ↔ n ∣ m * a.val := by
      conv_lhs => rw [ha_val]
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    rw [hmul_zero]; constructor
    · intro hdvd
      have hdvd1 : d * q ∣ d * ((m / d) * a.val) := by
        rw [hdq, ← mul_assoc, Nat.mul_div_cancel' hd_dvd_m]; exact hdvd
      obtain ⟨k, hk⟩ := hcop_qm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hd_pos hdvd1)
      have hk_lt : k < d := by
        have ha_lt := ZMod.val_lt a; rw [hk, ← hdq, mul_comm q k] at ha_lt
        exact (Nat.mul_lt_mul_right hq_pos).mp ha_lt
      exact ⟨k, Finset.mem_range.mpr hk_lt, by rw [mul_comm k q, ← hk, ← ha_val]⟩
    · rintro ⟨k, hk, rfl⟩
      have hkq_lt : k * q < n := by
        rw [← hdq]; exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hk) hq_pos
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkq_lt]
      refine ⟨k * (m / d), ?_⟩
      calc m * (k * q) = (d * (m / d)) * (k * q) := by rw [Nat.mul_div_cancel' hd_dvd_m]
        _ = (d * q) * (k * (m / d)) := by ring
        _ = n * (k * (m / d)) := by rw [hdq]
  have heq_set : (Finset.univ.filter fun a : ZMod n ↦ ((m : ℕ) : ZMod n) * a = 0) =
      (Finset.range d).image fun k : ℕ ↦ ((k * q : ℕ) : ZMod n) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact hmem_iff a
  have hinj : Set.InjOn (fun k : ℕ ↦ ((k * q : ℕ) : ZMod n)) (Finset.range d) := by
    intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
    have h1 : (k₁ * q) % n = (k₂ * q) % n := by
      have hval := congrArg ZMod.val heq; rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
    rw [Nat.mod_eq_of_lt (by rw [← hdq]; exact Nat.mul_lt_mul_of_pos_right hk₁ hq_pos),
      Nat.mod_eq_of_lt (by rw [← hdq]; exact Nat.mul_lt_mul_of_pos_right hk₂ hq_pos)] at h1
    exact Nat.eq_of_mul_eq_mul_right hq_pos h1
  exact ⟨by rw [heq_set, Finset.card_image_of_injOn hinj, Finset.card_range], heq_set⟩

/-- **Lemma 4.9(i)**: For any prime `p` and `n ≥ 1`, there are `d = gcd(n, p - 1)` singleton
`p`-cyclotomic cosets modulo `n`, formed by `{k * (n / d) | 0 ≤ k < d}`. -/
theorem card_singleton_cyclotomicCosets (p n : ℕ) [Fact p.Prime] [NeZero n] :
    (singletonCyclotomicElements p n).card = Nat.gcd n (p - 1) ∧
    singletonCyclotomicElements p n =
      (Finset.range (Nat.gcd n (p - 1))).image
        fun k : ℕ ↦ ((k * (n / Nat.gcd n (p - 1)) : ℕ) : ZMod n) := by
  have heq : singletonCyclotomicElements p n =
      Finset.univ.filter fun a : ZMod n ↦ (((p - 1 : ℕ) : ZMod n) * a = 0) := by
    ext a; simp only [singletonCyclotomicElements, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.cast_sub (Nat.Prime.pos Fact.out), Nat.cast_one, sub_mul, one_mul, sub_eq_zero]
  rw [heq]; exact card_zmod_nat_mul_eq_zero n (p - 1)

/-- **Lemma 4.9(ii)**: For `d = gcd(n, p - 1)` and `d' = gcd(n, p^2 - 1)`, the union of all
size-two `p`-cyclotomic cosets modulo `n` has `d' - d` elements, forming `(d' - d) / 2`
size-two `p`-cyclotomic cosets `{a, p * a}`. -/
theorem card_sizeTwo_cyclotomicCosets (p n : ℕ) [Fact p.Prime] [NeZero n] :
    (sizeTwoCyclotomicElements p n).card = Nat.gcd n (p ^ 2 - 1) - Nat.gcd n (p - 1) ∧
    Even (Nat.gcd n (p ^ 2 - 1) - Nat.gcd n (p - 1)) := by
  have hp_gt1 : 1 < p := Nat.Prime.one_lt Fact.out
  let S1 := singletonCyclotomicElements p n
  let S12 := Finset.univ.filter fun a : ZMod n ↦ (p : ZMod n) ^ 2 * a = a
  have hS12_eq : S12 =
      Finset.univ.filter fun a : ZMod n ↦ (((p ^ 2 - 1 : ℕ) : ZMod n) * a = 0) := by
    ext a; simp only [S12, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.cast_sub (by nlinarith), Nat.cast_pow, Nat.cast_one, sub_mul, one_mul, sub_eq_zero]
  have hS12_card : S12.card = Nat.gcd n (p ^ 2 - 1) := by
    rw [hS12_eq]; exact (card_zmod_nat_mul_eq_zero n (p ^ 2 - 1)).1
  have hsub : S1 ⊆ S12 := by
    intro a ha
    simp only [S1, singletonCyclotomicElements, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [S12, Finset.mem_filter, Finset.mem_univ, true_and]; rw [sq, mul_assoc, ha, ha]
  have hsdiff : sizeTwoCyclotomicElements p n = S12 \ S1 := by
    ext a; simp only [sizeTwoCyclotomicElements, S12, S1, singletonCyclotomicElements,
      Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  have hcard_diff : (sizeTwoCyclotomicElements p n).card =
      Nat.gcd n (p ^ 2 - 1) - Nat.gcd n (p - 1) := by
    rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hS12_card,
      (card_singleton_cyclotomicCosets p n).1]
  refine ⟨hcard_diff, ?_⟩
  rw [← hcard_diff, show (sizeTwoCyclotomicElements p n).card =
    ∑ _a ∈ sizeTwoCyclotomicElements p n, 1 by simp]
  refine even_sum_of_fixedPointFree_invol (sizeTwoCyclotomicElements p n)
    (fun a : ZMod n ↦ (p : ZMod n) * a) ?_ ?_ ?_ (fun _ ↦ 1) (fun _ _ ↦ rfl)
  · intro a ha
    simp only [sizeTwoCyclotomicElements, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    refine ⟨?_, fun heq ↦ ha.2 ?_⟩
    · calc
        (p : ZMod n) ^ 2 * ((p : ZMod n) * a) = (p : ZMod n) * ((p : ZMod n) ^ 2 * a) := by ring
        _ = (p : ZMod n) * a := by rw [ha.1]
    · calc
        (p : ZMod n) * a = (p : ZMod n) ^ 2 * a := by rw [sq, mul_assoc]; exact heq.symm
        _ = a := ha.1
  · intro a ha
    simp only [sizeTwoCyclotomicElements, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    calc
      (p : ZMod n) * ((p : ZMod n) * a) = (p : ZMod n) ^ 2 * a := by ring
      _ = a := ha.1
  · intro a ha
    simp only [sizeTwoCyclotomicElements, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ha.2

/-- **Theorem 4.10 (General characterization of `e(C) = 2`)**:
An additive cyclic code `C ≤ PolyQuot F n` (`Nat.Coprime n p`) has `e(C) = 2` if and only if
all irreducible components satisfy Theorem 4.6 except:
1. a single self-reciprocal factor `f` (`f* = f`) of degree `1` (`|Z_f| = 1`, singleton coset)
   with `C_f = N_f` (set `B₁`), OR
2. a single self-reciprocal factor `f` (`f* = f`) of degree `2` (`|Z_f| = 2`, size-two coset)
   with `C_f = ⟨(s + ω) u_f⟩` and `s(X⁻¹) ≢ s(X) (mod f)` (set `B₂`), OR
3. a non-self-reciprocal pair `(f, f*)` (`f* ≠ f`) of degree `1` (`|Z_f| = 1`, non-self-negating
   pair of singleton cosets) in set `B₃` or `B₅` (`componentDefect C f = 1` and
   `componentDefect C f* = 1`). -/
theorem polyNearlySelfOrthogonalParam_eq_two_iff {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    polyNearlySelfOrthogonalParam (ω := ω) C = 2 ↔
      (∃ f : irredFactors p n, recipIrredFactor f.1 = f.1 ∧ f.1.natDegree = 1 ∧
        C ⊓ componentSubmodule p F n f.1 = componentSubmodule p F n f.1 ∧
        ∀ g : irredFactors p n, g ≠ f → componentDefect (ω := ω) hcop C g = 0) ∨
      (∃ f : irredFactors p n, recipIrredFactor f.1 = f.1 ∧ f.1.natDegree = 2 ∧
        (∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
          C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 (some s) ∧
            (dualIrredSubcodeIndex hcop f.2 (some s)).map Subtype.val ≠ some s.1) ∧
        ∀ g : irredFactors p n, g ≠ f → componentDefect (ω := ω) hcop C g = 0) ∨
      (∃ f : irredFactors p n, recipIrredFactor f.1 ≠ f.1 ∧ f.1.natDegree = 1 ∧
        let fstar : irredFactors p n :=
          ⟨recipIrredFactor f.1, recipIrredFactor_mem_irredFactors hcop f.2⟩
        componentDefect (ω := ω) hcop C f = 1 ∧
        componentDefect (ω := ω) hcop C fstar = 1 ∧
        ∀ g : irredFactors p n, g ≠ f → g ≠ fstar → componentDefect (ω := ω) hcop C g = 0) := by
  classical
  rw [polyNearlySelfOrthogonalParam_eq_sum (ω := ω) hcop C]
  have hcases : ∀ g : irredFactors p n,
      componentDefect (ω := ω) hcop C g = 0 ∨
      componentDefect (ω := ω) hcop C g = g.1.natDegree ∨
      componentDefect (ω := ω) hcop C g = 2 * g.1.natDegree := by
    intro g; rw [componentDefect_def]; dsimp only; split_ifs <;> simp
  constructor
  · intro hsum2
    have hex_pos : ∃ f : irredFactors p n, 0 < componentDefect (ω := ω) hcop C f := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ f : irredFactors p n, componentDefect (ω := ω) hcop C f = 0 :=
        Finset.sum_eq_zero fun f _ ↦ Nat.eq_zero_of_le_zero (hnone f)
      omega
    obtain ⟨f, hf_pos⟩ := hex_pos
    have hrest_sum : componentDefect (ω := ω) hcop C f +
        ∑ g ∈ Finset.univ.erase f, componentDefect (ω := ω) hcop C g = 2 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun g : irredFactors p n ↦ componentDefect (ω := ω) hcop C g) (Finset.mem_univ f)] at hsum2
      exact hsum2
    by_cases hf_eq : recipIrredFactor f.1 = f.1
    · have hf_val : componentDefect (ω := ω) hcop C f = 2 := by
        rw [componentDefect_def] at hf_pos hrest_sum ⊢
        dsimp only at hf_pos hrest_sum ⊢
        rw [ite_eq_left hf_eq] at hf_pos hrest_sum ⊢
        split_ifs at hf_pos hrest_sum ⊢ with htop hbot hex
        · have hfdeg := natDegree_pos_of_mem_irredFactors f.2; omega
        · omega
        · omega
        · rcases natDegree_eq_one_or_even_of_recipIrredFactor_eq hcop f.2 hf_eq with hd1 | hev
          · exfalso
            have hne_bot : C ⊓ componentSubmodule p F n f.1 ≠ ⊥ := fun hb ↦ hbot (Or.inl hb)
            have hlt : C ⊓ componentSubmodule p F n f.1 < componentSubmodule p F n f.1 :=
              lt_of_le_of_ne inf_le_right htop
            obtain ⟨idx, hidx⟩ := exists_canonicalIrredSubcode_eq (ω := ω) hcop f.2 hlt hne_bot
            cases idx with
            | none => exact hbot (Or.inr hidx)
            | some s =>
              exact hex ⟨s, hidx,
                dualIrredSubcodeIndex_map_val_eq_self_of_deg_one hcop f.2 hf_eq hd1 s⟩
          · rcases hev with ⟨k, hk⟩; omega
      have hall_zero : ∀ g : irredFactors p n, g ≠ f → componentDefect (ω := ω) hcop C g = 0 := by
        have hsum_er : ∑ g ∈ Finset.univ.erase f, componentDefect (ω := ω) hcop C g = 0 := by
          have h2 : 2 + ∑ g ∈ Finset.univ.erase f, componentDefect (ω := ω) hcop C g = 2 := by
            convert hrest_sum using 2; exact hf_val.symm
          omega
        intro g hg
        exact (Finset.sum_eq_zero_iff.mp hsum_er) g (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩)
      rw [componentDefect_def] at hf_val; dsimp only at hf_val; rw [ite_eq_left hf_eq] at hf_val
      by_cases htop : C ⊓ componentSubmodule p F n f.1 = componentSubmodule p F n f.1
      · rw [ite_eq_left htop] at hf_val; left; exact ⟨f, hf_eq, by omega, htop, hall_zero⟩
      · rw [ite_eq_right htop] at hf_val
        by_cases hbot : C ⊓ componentSubmodule p F n f.1 = ⊥ ∨
            C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 none
        · rw [ite_eq_left hbot] at hf_val; omega
        · rw [ite_eq_right hbot] at hf_val
          by_cases hex : ∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
              C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 (some s) ∧
                (dualIrredSubcodeIndex hcop f.2 (some s)).map Subtype.val = some s.1
          · rw [ite_eq_left hex] at hf_val; omega
          · rw [ite_eq_right hex] at hf_val; right; left
            have hne_bot : C ⊓ componentSubmodule p F n f.1 ≠ ⊥ := fun hb ↦ hbot (Or.inl hb)
            have hlt : C ⊓ componentSubmodule p F n f.1 < componentSubmodule p F n f.1 :=
              lt_of_le_of_ne inf_le_right htop
            obtain ⟨idx, hidx⟩ := exists_canonicalIrredSubcode_eq (ω := ω) hcop f.2 hlt hne_bot
            cases idx with
            | none => exact absurd hidx (fun hn ↦ hbot (Or.inr hn))
            | some s =>
              exact ⟨f, hf_eq, hf_val, ⟨s, hidx, fun hdual ↦ hex ⟨s, hidx, hdual⟩⟩, hall_zero⟩
    · right; right
      let fstar : irredFactors p n :=
        ⟨recipIrredFactor f.1, recipIrredFactor_mem_irredFactors hcop f.2⟩
      have hfstar_ne : fstar ≠ f := fun h ↦ hf_eq (congrArg Subtype.val h)
      have hsym : componentDefect (ω := ω) hcop C fstar = componentDefect (ω := ω) hcop C f :=
        componentDefect_recipIrredFactor (ω := ω) hcop C f
      have hsum_two : componentDefect (ω := ω) hcop C f +
          (componentDefect (ω := ω) hcop C fstar +
            ∑ g ∈ (Finset.univ.erase f).erase fstar, componentDefect (ω := ω) hcop C g) = 2 := by
        rw [Finset.add_sum_erase (Finset.univ.erase f)
          (fun g : irredFactors p n ↦ componentDefect (ω := ω) hcop C g)
          (Finset.mem_erase.mpr ⟨hfstar_ne, Finset.mem_univ fstar⟩)]
        exact hrest_sum
      have hd1 : componentDefect (ω := ω) hcop C f = 1 := by omega
      have hd1_star : componentDefect (ω := ω) hcop C fstar = 1 := by omega
      have hdeg1 : f.1.natDegree = 1 := by
        have hfpos := natDegree_pos_of_mem_irredFactors f.2
        rcases hcases f with h0 | hdeg | h2deg <;> omega
      refine ⟨f, hf_eq, hdeg1, hd1, hd1_star, fun g hgf hgfs ↦ ?_⟩
      have hsum_er : ∑ g ∈ (Finset.univ.erase f).erase fstar,
          componentDefect (ω := ω) hcop C g = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hsum_er) g
        (Finset.mem_erase.mpr ⟨hgfs, Finset.mem_erase.mpr ⟨hgf, Finset.mem_univ g⟩⟩)
  · rintro (⟨f, hf_eq, hdeg1, htop, hall⟩ | ⟨f, hf_eq, hdeg2, ⟨s, hidx, hndual⟩, hall⟩ |
        ⟨f, hf_ne, _, hd1, hd1_star, hall⟩)
    · rw [← Finset.add_sum_erase Finset.univ
        (fun g : irredFactors p n ↦ componentDefect (ω := ω) hcop C g) (Finset.mem_univ f),
        Finset.sum_eq_zero fun g hg ↦ hall g (Finset.ne_of_mem_erase hg),
        add_zero, componentDefect_def, ite_eq_left hf_eq, ite_eq_left htop, hdeg1]
    · rw [← Finset.add_sum_erase Finset.univ
        (fun g : irredFactors p n ↦ componentDefect (ω := ω) hcop C g) (Finset.mem_univ f),
        Finset.sum_eq_zero fun g hg ↦ hall g (Finset.ne_of_mem_erase hg), add_zero]
      have hlt := (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop f.2 (some s)).1
      have hne_bot := (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop f.2 (some s)).2
      have hne_none : C ⊓ componentSubmodule p F n f.1 ≠
          canonicalIrredSubcode p F ω n f.1 none := by
        rw [hidx]; intro h0; cases canonicalIrredSubcode_injective (ω := ω) hcop f.2 h0
      rw [componentDefect_def, ite_eq_left hf_eq, hidx, ite_eq_right hlt.ne,
        ite_eq_right (fun h ↦ h.elim hne_bot (fun hn ↦ hne_none (hidx.trans hn))),
        ite_eq_right (by
          rintro ⟨s', hs_eq', hdual'⟩
          cases canonicalIrredSubcode_injective (ω := ω) hcop f.2 hs_eq'
          exact hndual hdual'), hdeg2]
    · let fstar : irredFactors p n :=
        ⟨recipIrredFactor f.1, recipIrredFactor_mem_irredFactors hcop f.2⟩
      have hfstar_ne : fstar ≠ f := fun h ↦ hf_ne (congrArg Subtype.val h)
      rw [← Finset.add_sum_erase Finset.univ
        (fun g : irredFactors p n ↦ componentDefect (ω := ω) hcop C g) (Finset.mem_univ f),
        ← Finset.add_sum_erase (Finset.univ.erase f)
          (fun g : irredFactors p n ↦ componentDefect (ω := ω) hcop C g)
          (Finset.mem_erase.mpr ⟨hfstar_ne, Finset.mem_univ fstar⟩),
        Finset.sum_eq_zero fun g hg ↦
          hall g (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg)) (Finset.ne_of_mem_erase hg),
        add_zero, hd1, hd1_star]

/-- **Theorem 4.10 (Two-case specialization when `gcd(n, p - 1) ≤ 2`, e.g. `p ∈ {2, 3}`)**:
When `Nat.gcd n (p - 1) ≤ 2`, every degree-`1` monic irreducible factor `f ∣ X^n - 1` over `ZMod p`
is self-reciprocal (`recipIrredFactor f = f`), so `e(C) = 2` holds if and only if all components
satisfy Theorem 4.6 except one corresponding to a singleton coset in `B₁` or a size-two coset in
`B₂`. -/
theorem polyNearlySelfOrthogonalParam_eq_two_iff_of_gcd_le_two {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) (hgcd : Nat.gcd n (p - 1) ≤ 2)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    polyNearlySelfOrthogonalParam (ω := ω) C = 2 ↔
      (∃ f : irredFactors p n, recipIrredFactor f.1 = f.1 ∧ f.1.natDegree = 1 ∧
        C ⊓ componentSubmodule p F n f.1 = componentSubmodule p F n f.1 ∧
        ∀ g : irredFactors p n, g ≠ f → componentDefect (ω := ω) hcop C g = 0) ∨
      (∃ f : irredFactors p n, recipIrredFactor f.1 = f.1 ∧ f.1.natDegree = 2 ∧
        (∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
          C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 (some s) ∧
            (dualIrredSubcodeIndex hcop f.2 (some s)).map Subtype.val ≠ some s.1) ∧
        ∀ g : irredFactors p n, g ≠ f → componentDefect (ω := ω) hcop C g = 0) := by
  rw [polyNearlySelfOrthogonalParam_eq_two_iff (ω := ω) hcop C]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr (Or.inl h2))⟩
  rcases h with h1 | h2 | ⟨f, hf_ne, hdeg1, _⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · exfalso; apply hf_ne
    have hmon := monic_of_mem_irredFactors f.2
    have hdvd := dvd_X_pow_sub_one_of_mem_irredFactors hcop f.2
    have hf0 := coeff_zero_ne_zero_of_dvd_X_pow_sub_one (NeZero.ne n) hdvd
    let c : ZMod p := -f.1.coeff 0
    have hf_lin : f.1 = X - Polynomial.C c := by
      ext i; cases i with
      | zero => simp [c]
      | succ i => cases i with
        | zero =>
          simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C_succ,
            ↓reduceIte, sub_zero]
          have hlc := hmon.leadingCoeff; rw [Polynomial.leadingCoeff, hdeg1] at hlc; exact hlc
        | succ i =>
          simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C_succ]
          rw [ite_eq_right (by omega), sub_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc_ne : c ≠ 0 := neg_ne_zero.mpr hf0
    have hc_pow_n : c ^ n = 1 := by
      rcases hdvd with ⟨Q, hQ⟩
      have heval := congrArg (Polynomial.eval c) hQ
      rw [hf_lin] at heval; simpa [sub_eq_zero] using heval
    have hc_pow_gcd : c ^ (Nat.gcd n (p - 1)) = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff, orderOf_dvd_iff_pow_eq_one,
        orderOf_dvd_iff_pow_eq_one]
      exact ⟨hc_pow_n, ZMod.pow_card_sub_one_eq_one hc_ne⟩
    have hc2 : c ^ 2 = 1 := by
      have hgpos : 0 < Nat.gcd n (p - 1) :=
        Nat.gcd_pos_of_pos_right n (Nat.sub_pos_of_lt (Nat.Prime.one_lt Fact.out))
      interval_cases h : Nat.gcd n (p - 1)
      · rw [pow_one] at hc_pow_gcd; rw [hc_pow_gcd, one_pow]
      · exact hc_pow_gcd
    have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hc2)
    ext i; rw [recipIrredFactor_def, hf_lin]
    have hrev : (X - Polynomial.C c).reverse = Polynomial.C (-c) * (X - Polynomial.C c⁻¹) := by
      ext j
      have hdeg_lin : (X - Polynomial.C c).natDegree = 1 := by compute_degree!
      cases j with
      | zero =>
        rw [Polynomial.coeff_reverse, hdeg_lin]
        simp [Polynomial.coeff_X, Polynomial.coeff_C_succ, hc_inv, ← sq, hc2]
      | succ j => cases j with
        | zero =>
          rw [Polynomial.coeff_reverse, hdeg_lin]
          simp [Polynomial.coeff_X]
        | succ j =>
          have hf0_lin : (X - Polynomial.C c).coeff 0 ≠ 0 := by simp [hc_ne]
          have hrev_deg : (X - Polynomial.C c).reverse.natDegree = 1 :=
            ((natDegree_reverse_eq_of_coeff_zero_ne_zero hf0_lin).1).trans hdeg_lin
          have h1 : (X - Polynomial.C c).reverse.coeff (j + 1 + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have h2 : (Polynomial.C (-c) * (X - Polynomial.C c⁻¹)).coeff (j + 1 + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by compute_degree!)
          rw [h1, h2]
    have hf0' : (X - Polynomial.C c).coeff 0 = -c := by simp
    rw [hrev, hf0', ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (neg_ne_zero.mpr hc_ne),
      map_one, one_mul, hc_inv]

end LowDefectClassification

end Papers.arxiv_2301_00753
