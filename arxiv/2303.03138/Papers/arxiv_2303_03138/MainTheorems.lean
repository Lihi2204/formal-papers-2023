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

public import Papers.arxiv_2303_03138.DoubleRootFactor
public import Papers.arxiv_2303_03138.IndexCriterion
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Papers.arxiv_2303_03138.Preliminaries

/-!
# Main Index Criterion for Quadrinomials (Theorem 1.1, Cases (3)–(5))

This file completes the proof of Theorem 1.1 of Jakhar, Kaur, and Kumar (`arXiv:2303.03138`) by
establishing Cases (3), (4), and (5) and assembling the full necessary and sufficient condition
for a prime `p ∣ D_f` not to divide the index `[𝓞 K : ℤ[θ]]`.

## Main results

* `Papers.«arxiv-2303.03138».not_dvd_index_case3`: repaired Theorem 1.1 Case (3)
  (when `p ∤ a` and `p ∣ c`, `p` always divides `[𝓞 K : ℤ[θ]]`).
* `Papers.«arxiv-2303.03138».not_dvd_index_case4`: Theorem 1.1 Case (4)
  (when `p = 2` and `2 ∤ a * c`, `2 ∤ [𝓞 K : ℤ[θ]] ↔ a ≡ 1 (mod 4) ∨ c ≡ 1 (mod 4)`).
* `Papers.«arxiv-2303.03138».not_dvd_index_case5`: Theorem 1.1 Case (5)
  (when `p ∤ b`, `p ∤ [𝓞 K : ℤ[θ]] ↔ p^2 ∤ D_f`).
* `Papers.«arxiv-2303.03138».not_dvd_index_iff_conditions`: repaired Theorem 1.1.

## Source correspondence

* Theorem 1.1 (`\label{1.1}`): `not_dvd_index_case3`, `not_dvd_index_case4`,
  `not_dvd_index_case5`, `not_dvd_index_iff_conditions`.
-/

public section

open Polynomial TauCeti.NumberField UniqueFactorizationMonoid

namespace Papers.arxiv_2303_03138

/-! ### Cases (3)–(5) of Theorem 1.1 -/

/-- **Theorem 1.1, Case (3) (repaired)**: when `p ∤ a` and `p ∣ c` (with `n ≥ 3` and
`b^2 = 4ac`), `p` always divides `[𝓞 K : ℤ[θ]]`. -/
theorem not_dvd_index_case3 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hb : b ^ 2 = 4 * a * c) (hf : minpoly ℤ θ.1 = quadrinomial a b c n)
    {p : ℕ} [Fact p.Prime] (hpa : ¬ (p : ℤ) ∣ a) (hpc : (p : ℤ) ∣ c) :
    ¬ p ∣ θ.index ↔ False := by
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpb : (p : ℤ) ∣ b :=
    hp_prime.dvd_of_dvd_pow (n := 2) (by rw [hb]; exact dvd_mul_of_dvd_right hpc _)
  -- From `b^2 = 4ac` and `p ∤ a`, `p ∣ c`, we always have `p^2 ∣ c`.
  have hpc2 : (p : ℤ) ^ 2 ∣ c := by
    rcases eq_or_ne p 2 with rfl | hp2
    · obtain ⟨c', rfl⟩ := hpc
      obtain ⟨b', rfl⟩ := hpb
      have h4_eq : 4 * (b' ^ 2 - 2 * (a * c')) = 0 := by linear_combination hb
      have h2b' : (2 : ℤ) ∣ b' ^ 2 := ⟨a * c', by omega⟩
      have hb'2 : (2 : ℤ) ∣ b' := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2b'
      obtain ⟨b'', rfl⟩ := hb'2
      have h4_eq2 : 16 * b'' ^ 2 - 8 * (a * c') = 0 := by linear_combination hb
      have h8_eq : 8 * (a * c') = 8 * (2 * b'' ^ 2) := by linear_combination -h4_eq2
      have h2ac' : (2 : ℤ) ∣ a * c' := ⟨b'' ^ 2, by omega⟩
      rcases (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_or_dvd h2ac' with h | h
      · exact absurd h hpa
      · obtain ⟨k, rfl⟩ := h
        exact ⟨k, by ring⟩
    · have hp_odd : ¬ (p : ℤ) ∣ 4 := by
        intro h4
        have h4_eq : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        have hp_dvd2 := hp_prime.dvd_of_dvd_pow (n := 2) (h4_eq ▸ h4)
        have : p ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) hp_dvd2)
        have : 2 ≤ p := (Fact.out : p.Prime).two_le
        omega
      have hpsq : (p : ℤ) ^ 2 ∣ 4 * a * c := hb ▸ pow_dvd_pow_of_dvd hpb 2
      have hcop : IsCoprime ((p : ℤ) ^ 2) (4 * a) :=
        ((hp_prime.coprime_iff_not_dvd.mpr hp_odd).mul_right
          (hp_prime.coprime_iff_not_dvd.mpr hpa)).pow_left
      exact hcop.dvd_of_dvd_mul_left hpsq
  set l : ℕ := padicValNat p (n - 2)
  have hl_def : l = multiplicity p (n - 2) := Nat.padicValNat_def
  set s : ℕ := (n - 2) / p ^ l
  have hpl_dvd : p ^ l ∣ n - 2 := hl_def ▸ pow_multiplicity_dvd p (n - 2)
  have hn2_eq : p ^ l * s = n - 2 := Nat.mul_div_cancel' hpl_dvd
  have hs_ndvd : ¬ p ∣ s := by
    intro hs
    have hdvd1 : p ^ (multiplicity p (n - 2) + 1) ∣ n - 2 := by
      rw [← hl_def, pow_succ, ← hn2_eq]
      exact Nat.mul_dvd_mul_left (p ^ l) hs
    exact pow_succ_multiplicity_not_dvd (by omega) hdvd1
  have hs_pos : 0 < s := by
    by_contra! h0
    interval_cases s
    simp at hn2_eq
    omega
  have ha_mod_ne : (a : ZMod p) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsep : Separable (X ^ s + C (a : ZMod p) : (ZMod p)[X]) :=
    separable_X_pow_add_C_zmod hs_ndvd ha_mod_ne
  have hmon_s : (X ^ s + C (a : ZMod p) : (ZMod p)[X]).Monic := by
    have hlt : (C (a : ZMod p)).degree < (X ^ s : (ZMod p)[X]).degree := by
      rw [degree_X_pow]
      exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hs_pos)
    exact (monic_X_pow s).add_of_left hlt
  obtain ⟨ι, _, _, g, hg_mon, hg_irr, hg_inj, hg_prod⟩ :=
    exists_monic_irr_factorization_of_squarefree hmon_s hsep.squarefree
  have hX_not_mem : ∀ i : ι, g i ≠ X := by
    intro i hX
    have hdvd : (X : (ZMod p)[X]) ∣ X ^ s + C (a : ZMod p) := by
      rw [← hg_prod, ← hX]
      exact Finset.dvd_prod_of_mem g (Finset.mem_univ i)
    have hev : (X ^ s + C (a : ZMod p) : (ZMod p)[X]).eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero]
      exact Polynomial.X_dvd_iff.mp hdvd
    simp only [eval_add, eval_pow, eval_X, eval_C, zero_pow (by omega : s ≠ 0), zero_add] at hev
    exact ha_mod_ne hev
  choose G hG using fun i : ι => exists_lift_zmod p (g i)
  let φ : Option ι → (ZMod p)[X] := (Option.elim · X g)
  let e : Option ι → ℕ := (Option.elim · 2 (fun _ => p ^ l))
  let Φ : Option ι → ℤ[X] := (Option.elim · X G)
  have hirr : ∀ i, Irreducible (φ i) := by
    rintro (_ | i)
    · exact irreducible_X
    · exact hg_irr i
  have hmon : ∀ i, (φ i).Monic := by
    rintro (_ | i)
    · exact monic_X
    · exact hg_mon i
  have hinj : Function.Injective φ := by
    rintro (_ | i₁) (_ | i₂) h
    · rfl
    · exact absurd h.symm (hX_not_mem i₂)
    · exact absurd h (hX_not_mem i₁)
    · exact congrArg some (hg_inj h)
  have he : ∀ i, 1 ≤ e i := by
    rintro (_ | i)
    · dsimp [e]; decide
    · exact Nat.one_le_pow l p hp_pos
  have hΦ : ∀ i, (Φ i).map (Int.castRingHom (ZMod p)) = φ i := by
    rintro (_ | i)
    · simp [Φ, φ]
    · exact hG i
  have hfact : (minpoly ℤ θ.1).map (Int.castRingHom (ZMod p)) =
      ∏ i : Option ι, φ i ^ e i := by
    have hb_mod : (b : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hpb
    have hc_mod : (c : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr hpc
    have hfro : (X ^ s + C (a : ZMod p) : (ZMod p)[X]) ^ (p ^ l) =
        X ^ (n - 2) + C (a : ZMod p) := by
      have h1 : ∀ k : ℕ, (X ^ s + C (a : ZMod p) : (ZMod p)[X]) ^ (p ^ k) =
          X ^ (s * p ^ k) + C (a : ZMod p) ^ (p ^ k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul,
            mul_assoc s (p ^ k) p, ← pow_succ]
      have h2 : ∀ k : ℕ, (a : ZMod p) ^ (p ^ k) = (a : ZMod p) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      rw [h1 l, mul_comm s (p ^ l), hn2_eq, ← C_pow, h2 l]
    have hsplit : X ^ n + C (a : ZMod p) * X ^ 2 =
        X ^ 2 * (X ^ (n - 2) + C (a : ZMod p)) := by
      have hn2 : 2 + (n - 2) = n := by omega
      calc X ^ n + C (a : ZMod p) * X ^ 2
          = X ^ (2 + (n - 2)) + X ^ 2 * C (a : ZMod p) := by rw [hn2]; ring
        _ = X ^ 2 * (X ^ (n - 2) + C (a : ZMod p)) := by rw [pow_add, mul_add]
    rw [Fintype.prod_option]
    dsimp [φ, e]
    rw [Finset.prod_pow, hg_prod, hfro, ← hsplit, hf, map_quadrinomial]
    simp only [Int.coe_castRingHom, hb_mod, hc_mod, C_0, zero_mul, add_zero]
  obtain ⟨H, hH⟩ := exists_C_mul_eq_sub_prod hfact hΦ
  rw [not_dvd_index_dedekind_iff θ hirr hmon hinj he hΦ hH]
  simp only [iff_false, not_forall, not_or]
  refine ⟨none, by dsimp [e]; decide, ?_⟩
  have hev0 := congrArg (Polynomial.eval 0) hH
  simp only [eval_mul, eval_C, eval_sub, eval_prod, eval_pow] at hev0
  have hprod0 : (∏ i : Option ι, (Φ i).eval 0 ^ e i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ none) (by simp [Φ, e])
  have hf0 : (minpoly ℤ θ.1).eval 0 = c := by
    rw [hf, eval_quadrinomial_int]
    simp [zero_pow (by omega : n ≠ 0)]
  rw [hprod0, hf0, sub_zero] at hev0
  have hpH0 : (p : ℤ) ∣ H.eval 0 := by
    have hdvd2 : (p : ℤ) ^ 2 ∣ (p : ℤ) * H.eval 0 := hev0 ▸ hpc2
    rw [sq] at hdvd2
    exact (mul_dvd_mul_iff_left hp0).mp hdvd2
  dsimp [φ]
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero,
    Int.coe_castRingHom]
  exact not_not.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpH0)

/-- **Theorem 1.1, Case (4)**: when `p = 2` and `2 ∤ a * c` (with `n ≥ 3`, `b^2 = 4ac`,
`2 ∣ D_f`), `2 ∤ [𝓞 K : ℤ[θ]] ↔ a ≡ 1 (mod 4) ∨ c ≡ 1 (mod 4)`. -/
theorem not_dvd_index_case4 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hb : b ^ 2 = 4 * a * c) (hf : minpoly ℤ θ.1 = quadrinomial a b c n)
    (h2D : (2 : ℤ) ∣ (quadrinomial a b c n).discr)
    (h2ac : ¬ (2 : ℤ) ∣ a * c) :
    ¬ 2 ∣ θ.index ↔ a % 4 = 1 ∨ c % 4 = 1 := by
  have hp2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have h2a : ¬ (2 : ℤ) ∣ a := fun h => h2ac (dvd_mul_of_dvd_left h c)
  have h2c : ¬ (2 : ℤ) ∣ c := fun h => h2ac (dvd_mul_of_dvd_right h a)
  have h2b : (2 : ℤ) ∣ b :=
    hp2.dvd_of_dvd_pow (n := 2) (by rw [hb]; exact ⟨2 * a * c, by ring⟩)
  have h4b : ¬ (4 : ℤ) ∣ b := by
    intro h4
    obtain ⟨k, rfl⟩ := h4
    have : 4 * (4 * k ^ 2 - a * c) = 0 := by linarith
    have : (2 : ℤ) ∣ a * c := ⟨2 * k ^ 2, by linarith⟩
    exact h2ac this
  -- Deduce `2 ∣ n` from `2 ∣ D_f` and Lemma 2.2(1).
  have h2n : 2 ∣ n := by
    rw [discr_quadrinomial a b c hn hb] at h2D
    have hunit : IsUnit ((-1 : ℤ) ^ (n * (n - 1) / 2)) := isUnit_one.neg.pow _
    have h2D' := hunit.dvd_mul_left.mp h2D
    have hterm2 : (2 : ℤ) ∣ (-1) ^ n * 4 * ((n - 2 : ℤ) ^ (n - 2)) * (b / 2) ^ n :=
      ⟨(-1) ^ n * 2 * ((n - 2 : ℤ) ^ (n - 2)) * (b / 2) ^ n, by ring⟩
    have hterm1 : (2 : ℤ) ∣ (n : ℤ) ^ n * c ^ (n - 1) := (dvd_add_left hterm2).mp h2D'
    rcases hp2.dvd_or_dvd hterm1 with h1 | h2
    · exact Int.natCast_dvd_natCast.mp (hp2.dvd_of_dvd_pow h1)
    · exact absurd (hp2.dvd_of_dvd_pow h2) h2c
  obtain ⟨m, rfl⟩ := h2n
  have hm_ge2 : 2 ≤ m := by omega
  let h : ℤ[X] := X ^ m + C a * X + C c
  have ha_mod1 : (a : ZMod 2) = 1 := by
    have h1 : (a : ZMod 2) = ((1 : ℤ) : ZMod 2) :=
      (ZMod.intCast_eq_intCast_iff a 1 2).mpr (Int.modEq_iff_dvd.mpr (by omega))
    simpa using h1
  have hc_mod1 : (c : ZMod 2) = 1 := by
    have h1 : (c : ZMod 2) = ((1 : ℤ) : ZMod 2) :=
      (ZMod.intCast_eq_intCast_iff c 1 2).mpr (Int.modEq_iff_dvd.mpr (by omega))
    simpa using h1
  have hh_mod : h.map (Int.castRingHom (ZMod 2)) = X ^ m + X + 1 := by
    simp only [h, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_C, Int.coe_castRingHom, Polynomial.map_X, ha_mod1, hc_mod1,
      C_1, one_mul, add_assoc]
  have hmon_h : (h.map (Int.castRingHom (ZMod 2))).Monic := by
    rw [hh_mod]
    have hlt : (X + 1 : (ZMod 2)[X]).degree < (X ^ m : (ZMod 2)[X]).degree := by
      rw [degree_X_pow]
      have hd1 : (X + 1 : (ZMod 2)[X]).degree ≤ 1 :=
        (degree_add_le _ _).trans (max_le degree_X_le (degree_one_le.trans zero_le_one))
      have hm1 : (1 : WithBot ℕ) < (m : WithBot ℕ) :=
        WithBot.coe_lt_coe.mpr (by norm_cast)
      exact lt_of_le_of_lt hd1 hm1
    rw [add_assoc]
    exact (monic_X_pow m).add_of_left hlt
  let M : Multiset ((ZMod 2)[X]) :=
    UniqueFactorizationMonoid.normalizedFactors (h.map (Int.castRingHom (ZMod 2)))
  set S : Finset ((ZMod 2)[X]) := M.toFinset
  let e₀ : {g // g ∈ S} → ℕ := fun g => Multiset.count g.1 M
  have he₀_pos : ∀ g : {g // g ∈ S}, 1 ≤ e₀ g := fun g =>
    Nat.succ_le_of_lt (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp g.2))
  have hS_irr : ∀ g : {g // g ∈ S}, Irreducible g.1 := fun g =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor g.1 (Multiset.mem_toFinset.mp g.2)
  have hS_mon : ∀ g : {g // g ∈ S}, g.1.Monic := by
    intro g
    have hne : g.1.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hS_irr g).ne_zero
    change g.1.leadingCoeff = 1
    have hlc : g.1.leadingCoeff = 0 ∨ g.1.leadingCoeff = 1 := by
      rcases g.1.leadingCoeff with ⟨_ | _ | k, hk⟩
      · left; rfl
      · right; rfl
      · simp at hk
    rcases hlc with h0 | h1
    · exact absurd h0 hne
    · exact h1
  have hS_prod : ∏ g : {g // g ∈ S}, g.1 ^ e₀ g = h.map (Int.castRingHom (ZMod 2)) := by
    have hM_eq : ∏ g : {g // g ∈ S}, g.1 ^ e₀ g = M.prod := by
      rw [Finset.prod_coe_sort S (fun g => g ^ Multiset.count g M)]
      exact (Finset.prod_multiset_count M).symm
    have hM_assoc : Associated M.prod (h.map (Int.castRingHom (ZMod 2))) :=
      UniqueFactorizationMonoid.prod_normalizedFactors hmon_h.ne_zero
    have hprod_mon : (∏ g : {g // g ∈ S}, g.1 ^ e₀ g).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun g _ => (hS_mon g).pow _
    have hdvd1 : (∏ g : {g // g ∈ S}, g.1 ^ e₀ g) ∣ h.map (Int.castRingHom (ZMod 2)) := by
      rw [hM_eq]
      exact hM_assoc.dvd
    have hdvd2 : h.map (Int.castRingHom (ZMod 2)) ∣ ∏ g : {g // g ∈ S}, g.1 ^ e₀ g := by
      rw [hM_eq]
      exact hM_assoc.symm.dvd
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      hmon_h hprod_mon hdvd2 (Polynomial.natDegree_le_of_dvd hdvd1 hmon_h.ne_zero)
  choose G hG using fun g : {g // g ∈ S} => exists_lift_zmod 2 g.1
  obtain ⟨H₁, hH₁⟩ := exists_C_mul_eq_sub_prod hS_prod.symm hG
  have hH₁' : C (2 : ℤ) * H₁ = h - ∏ i, G i ^ e₀ i := by
    norm_cast at hH₁
  have hh_eq : h = ∏ g : {g // g ∈ S}, G g ^ e₀ g + C (2 : ℤ) * H₁ := by
    linear_combination -hH₁'
  obtain ⟨T, hT⟩ := trinomial_comp_X_pow_prime_pow a c m 1 2 1
  have hT' : X ^ (m * 2) + C a * X ^ 2 + C c =
      h ^ 2 + C (2 : ℤ) * h * T + (C a * X ^ 2 + C c) + (-C a * X - C c) ^ 2 := by
    simp only [pow_one, one_mul] at hT
    norm_cast at hT
  let H : ℤ[X] :=
    C (2 : ℤ) * ((∏ g : {g // g ∈ S}, G g ^ e₀ g) * H₁ + H₁ ^ 2) + h * T + modTwoAuxPoly a b c
  have hH : C (2 : ℤ) * H = minpoly ℤ θ.1 - ∏ g : {g // g ∈ S}, G g ^ (2 * e₀ g) := by
    rw [C_ofNat]
    have hf_split : minpoly ℤ θ.1 = (X ^ (m * 2) + C a * X ^ 2 + C c) + C b * X := by
      rw [hf, quadrinomial_def]
      ring
    have hsq : h ^ 2 = ∏ g : {g // g ∈ S}, G g ^ (2 * e₀ g) +
        C (2 : ℤ) * (C (2 : ℤ) * ((∏ g : {g // g ∈ S}, G g ^ e₀ g) * H₁ + H₁ ^ 2)) := by
      rw [hh_eq, add_sq, ← Finset.prod_pow]
      simp only [pow_mul', C_ofNat]
      ring
    have h2_aa : (2 : ℤ) ∣ a + a ^ 2 := by
      rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k + 2 * k ^ 2, by ring⟩
      · exact ⟨1 + 3 * k + 2 * k ^ 2, by ring⟩
    have h2_cc : (2 : ℤ) ∣ c + c ^ 2 := by
      rcases Int.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k + 2 * k ^ 2, by ring⟩
      · exact ⟨1 + 3 * k + 2 * k ^ 2, by ring⟩
    have hrem_eq : (C a * X ^ 2 + C c) + (-C a * X - C c) ^ 2 + C b * X =
        C (2 : ℤ) * modTwoAuxPoly a b c := by
      rw [modTwoAuxPoly_def, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← C_mul,
        mul_add, Int.mul_ediv_cancel' h2_aa, Int.mul_ediv_cancel' h2b, Int.mul_ediv_cancel' h2_cc]
      simp only [C_add, C_pow, C_mul, C_ofNat]
      ring
    simp only [C_ofNat] at hrem_eq
    rw [hf_split, hT', hsq]
    simp only [H, mul_add, C_ofNat]
    linear_combination -hrem_eq
  have hf_mod : (minpoly ℤ θ.1).map (Int.castRingHom (ZMod 2)) =
      ∏ g : {g // g ∈ S}, g.1 ^ (2 * e₀ g) := by
    have : (minpoly ℤ θ.1).map (Int.castRingHom (ZMod 2)) =
        (∏ g : {g // g ∈ S}, G g ^ (2 * e₀ g) + C (2 : ℤ) * H).map (Int.castRingHom (ZMod 2)) := by
      rw [hH, add_sub_cancel]
    rw [this, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom]
    dsimp only
    rw [show ((2 : ℤ) : ZMod 2) = 0 by decide, C_0, zero_mul, add_zero, Polynomial.map_prod]
    simp only [Polynomial.map_pow, hG]
  rw [not_dvd_index_dedekind_iff θ hS_irr hS_mon (fun _ _ h => Subtype.ext h)
    (fun g => by have := he₀_pos g; omega) hG hH]
  have hH_mod : H.map (Int.castRingHom (ZMod 2)) =
      (X ^ m + X + 1) * T.map (Int.castRingHom (ZMod 2)) +
        (modTwoAuxPoly a b c).map (Int.castRingHom (ZMod 2)) := by
    have h20 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    simp only [H, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Int.coe_castRingHom, h20, C_0, zero_mul, zero_add, hh_mod]
  have hcop_iff :
      (∀ g : {g // g ∈ S}, 2 * e₀ g = 1 ∨ ¬ g.1 ∣ H.map (Int.castRingHom (ZMod 2))) ↔
        IsCoprime ((modTwoAuxPoly a b c).map (Int.castRingHom (ZMod 2))) (X ^ m + X + 1) := by
    have he2 : ∀ g : {g // g ∈ S}, 2 * e₀ g ≠ 1 := fun g => by have := he₀_pos g; omega
    simp only [he2, false_or, hH_mod, ← hh_mod]
    have hg_dvd_prod : ∀ g : {g // g ∈ S}, g.1 ∣ h.map (Int.castRingHom (ZMod 2)) := by
      intro g
      rw [← hS_prod]
      exact dvd_trans (dvd_pow_self g.1 (by have := he₀_pos g; omega))
        (Finset.dvd_prod_of_mem (fun x : {x // x ∈ S} => x.1 ^ e₀ x) (Finset.mem_univ g))
    constructor
    · intro hall
      rw [← hS_prod]
      refine IsCoprime.prod_right fun g _ => ?_
      exact IsCoprime.pow_right ((hS_irr g).coprime_iff_not_dvd.mpr fun hdvd =>
        hall g (dvd_add (dvd_mul_of_dvd_left (hg_dvd_prod g) _) hdvd)).symm
    · intro hcop g hdvd
      have hg_dvd_aux : g.1 ∣ (modTwoAuxPoly a b c).map (Int.castRingHom (ZMod 2)) :=
        (dvd_add_right (dvd_mul_of_dvd_left (hg_dvd_prod g) _)).mp hdvd
      exact (hS_irr g).not_isUnit (hcop.isUnit_of_dvd' hg_dvd_aux (hg_dvd_prod g))
  have h2m_div : 2 * m / 2 = m := Nat.mul_div_cancel_left m (by decide)
  have hiso := isCoprime_mod_two_aux h2ac h2b h4b (even_two_mul m) (by omega : 2 < 2 * m)
  rw [h2m_div] at hiso
  change IsCoprime ((modTwoAuxPoly a b c).map (Int.castRingHom (ZMod 2)))
    (h.map (Int.castRingHom (ZMod 2))) ↔ a % 4 = 1 ∨ c % 4 = 1 at hiso
  rw [hh_mod] at hiso
  exact hcop_iff.trans hiso

/-- **Theorem 1.1, Case (5)**: when `p ∤ b` (with `n ≥ 3`, `b^2 = 4ac`, `p ∣ D_f`),
`p ∤ [𝓞 K : ℤ[θ]] ↔ p^2 ∤ D_f`. -/
theorem not_dvd_index_case5 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hb : b ^ 2 = 4 * a * c) (hf : minpoly ℤ θ.1 = quadrinomial a b c n)
    {p : ℕ} [Fact p.Prime] (hpD : (p : ℤ) ∣ (quadrinomial a b c n).discr)
    (hpb : ¬ (p : ℤ) ∣ b) :
    ¬ p ∣ θ.index ↔ ¬ (p : ℤ) ^ 2 ∣ (quadrinomial a b c n).discr := by
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨hp_ne2, hpn, hpn2, u, hbar, hu_def, hmon_hbar, hbar_sep, hhbar_u, hfbar_fac⟩ :=
    quadrinomial_mod_prime_double_root_factor hn hb hpD hpb
  have hp2_ndvd : ¬ (p : ℤ) ∣ 2 := by
    intro h2
    have : p ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) h2)
    have : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hpa : ¬ (p : ℤ) ∣ a := fun h =>
    hpb (hp_prime.dvd_of_dvd_pow (n := 2)
      (by rw [hb]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 4) c))
  have hpc : ¬ (p : ℤ) ∣ c := fun h =>
    hpb (hp_prime.dvd_of_dvd_pow (n := 2) (by rw [hb]; exact dvd_mul_of_dvd_right h _))
  have ha_mod : (a : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2_mod : (2 : ZMod p) ≠ 0 := by
    intro h0
    exact hp2_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by exact_mod_cast h0))
  have hn2_mod : ((n : ZMod p) - 2) ≠ 0 := by
    intro h0
    apply hpn2
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h0
  set fbar : (ZMod p)[X] := (minpoly ℤ θ.1).map (Int.castRingHom (ZMod p))
  have hfbar_eq : fbar = (X - C u) ^ 2 * hbar := by
    simpa only [fbar, hf] using hfbar_fac
  have heval_u : fbar.eval u = 0 := by
    rw [hfbar_eq]
    simp
  -- Choose `d : ℤ` with `p^2 ∣ 2 * (n - 2) * a * d + n * b`.
  have hcop_2na : IsCoprime (2 * ((n : ℤ) - 2) * a) ((p : ℤ) ^ 2) := by
    refine (IsCoprime.mul_left (IsCoprime.mul_left ?_ ?_) ?_).pow_right
    · exact (hp_prime.coprime_iff_not_dvd.mpr hp2_ndvd).symm
    · exact (hp_prime.coprime_iff_not_dvd.mpr hpn2).symm
    · exact (hp_prime.coprime_iff_not_dvd.mpr hpa).symm
  obtain ⟨x₀, y₀, hbez⟩ := hcop_2na
  let d : ℤ := -((n : ℤ) * b) * x₀
  have hd_cong : (p : ℤ) ^ 2 ∣ 2 * ((n : ℤ) - 2) * a * d + (n : ℤ) * b := by
    refine ⟨(n : ℤ) * b * y₀, ?_⟩
    have : 2 * ((n : ℤ) - 2) * a * d + (n : ℤ) * b =
        (n : ℤ) * b * (1 - 2 * ((n : ℤ) - 2) * a * x₀) := by
      simp only [d]
      ring
    rw [this]
    linear_combination -(n : ℤ) * b * hbez
  have hd_mod : (d : ZMod p) = u := by
    have hd_p : (p : ℤ) ∣ 2 * ((n : ℤ) - 2) * a * d + (n : ℤ) * b :=
      dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd_cong
    have hd_zmod : ((2 * ((n : ℤ) - 2) * a * d + (n : ℤ) * b : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd_p
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
      Int.cast_ofNat] at hd_zmod
    rw [hu_def]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2_mod hn2_mod) ha_mod)
    rw [mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero h2_mod hn2_mod) ha_mod)]
    linear_combination hd_zmod
  obtain ⟨ι, _, _, g, hg_mon, hg_irr, hg_inj, hg_prod⟩ :=
    exists_monic_irr_factorization_of_squarefree hmon_hbar hbar_sep.squarefree
  have hu_not_mem : ∀ i : ι, g i ≠ X - C u := by
    intro i hu_eq
    have hdvd : X - C u ∣ hbar := by
      rw [← hg_prod, ← hu_eq]
      exact Finset.dvd_prod_of_mem g (Finset.mem_univ i)
    exact hhbar_u (dvd_iff_isRoot.mp hdvd)
  choose G hG using fun i : ι => exists_lift_zmod p (g i)
  let φ : Option ι → (ZMod p)[X] := fun i => Option.elim i (X - C u) g
  let e : Option ι → ℕ := fun i => Option.elim i 2 (fun _ => 1)
  let Φ : Option ι → ℤ[X] := fun i => Option.elim i (X - C d) G
  have hirr : ∀ i, Irreducible (φ i) := by
    rintro (_ | i)
    · exact irreducible_X_sub_C u
    · exact hg_irr i
  have hmon : ∀ i, (φ i).Monic := by
    rintro (_ | i)
    · exact monic_X_sub_C u
    · exact hg_mon i
  have hinj : Function.Injective φ := by
    rintro (_ | i₁) (_ | i₂) h
    · rfl
    · exact absurd h.symm (hu_not_mem i₂)
    · exact absurd h (hu_not_mem i₁)
    · exact congrArg some (hg_inj h)
  have he : ∀ i, 1 ≤ e i := by
    intro i
    cases i with
    | none => change 1 ≤ 2; decide
    | some _ => change 1 ≤ 1; decide
  have hΦ : ∀ i, (Φ i).map (Int.castRingHom (ZMod p)) = φ i := by
    rintro (_ | i)
    · simp only [Φ, φ, Option.elim_none, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Int.coe_castRingHom, hd_mod]
    · exact hG i
  have hfact : (minpoly ℤ θ.1).map (Int.castRingHom (ZMod p)) =
      ∏ i : Option ι, φ i ^ e i := by
    rw [Fintype.prod_option]
    simp only [φ, e, Option.elim_none, Option.elim_some, pow_one,
      hg_prod, ← hfbar_eq, fbar]
  -- Write `minpoly ℤ θ.1 = (X - C d)^2 * ∏ G i + C p * H`.
  let q : ℤ[X] := (minpoly ℤ θ.1) /ₘ (X - C d)
  have hdiv_d : minpoly ℤ θ.1 = (X - C d) * q + C ((minpoly ℤ θ.1).eval d) := by
    have hrem := Polynomial.modByMonic_eq_sub_mul_div (minpoly ℤ θ.1) (q := X - C d)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hrem
    linear_combination -hrem
  have hq_mod : q.map (Int.castRingHom (ZMod p)) = (X - C u) * ∏ i : ι, g i := by
    have h1 := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hdiv_d
    have hfd_mod : (((minpoly ℤ θ.1).eval d : ℤ) : ZMod p) = 0 := by
      have hev := Polynomial.eval_map_apply (Int.castRingHom (ZMod p)) d (p := minpoly ℤ θ.1)
      simp only [Int.coe_castRingHom] at hev
      rw [← hev, hd_mod]
      exact heval_u
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Int.coe_castRingHom, hd_mod, hfd_mod, C_0, add_zero] at h1
    change fbar = (X - C u) * q.map (Int.castRingHom (ZMod p)) at h1
    rw [hfbar_eq, ← hg_prod, sq, mul_assoc] at h1
    exact mul_left_cancel₀ (monic_X_sub_C u).ne_zero h1.symm
  have hq_prod_mod : q.map (Int.castRingHom (ZMod p)) =
      ∏ i : Unit, ((fun _ => (X - C d) * ∏ j : ι, G j) i).map (Int.castRingHom (ZMod p)) ^ 1 := by
    simp only [Finset.univ_unique, Finset.prod_singleton, pow_one, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_prod,
      Int.coe_castRingHom, hd_mod, hG, hq_mod]
  obtain ⟨h₁, hh₁⟩ := exists_C_mul_eq_sub_prod hq_prod_mod (fun _ : Unit => rfl)
  simp only [Finset.univ_unique, Finset.prod_singleton, pow_one] at hh₁
  have hfd_dvd : (p : ℤ) ∣ (minpoly ℤ θ.1).eval d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hev := Polynomial.eval_map_apply (Int.castRingHom (ZMod p)) d (p := minpoly ℤ θ.1)
    simp only [Int.coe_castRingHom] at hev
    rw [← hev, hd_mod]
    exact heval_u
  let H : ℤ[X] := (X - C d) * h₁ + C ((minpoly ℤ θ.1).eval d / (p : ℤ))
  have hH : C (p : ℤ) * H = minpoly ℤ θ.1 - ∏ i : Option ι, Φ i ^ e i := by
    have hq_eq : q = (X - C d) * ∏ i : ι, G i + C (p : ℤ) * h₁ := by
      linear_combination -hh₁
    have hrhs : minpoly ℤ θ.1 - ∏ i : Option ι, Φ i ^ e i =
        C (p : ℤ) * ((X - C d) * h₁) + C ((minpoly ℤ θ.1).eval d) := by
      rw [Fintype.prod_option]
      simp only [Φ, e, Option.elim_none, Option.elim_some, pow_one]
      conv_lhs => rw [hdiv_d, hq_eq]
      ring
    rw [hrhs]
    simp only [H, mul_add, ← mul_assoc, ← C_mul, Int.mul_ediv_cancel' hfd_dvd]
  rw [not_dvd_index_dedekind_iff θ hirr hmon hinj he hΦ hH]
  have h_iff_fd :
      (∀ i : Option ι, e i = 1 ∨ ¬ φ i ∣ H.map (Int.castRingHom (ZMod p))) ↔
        ¬ (p : ℤ) ^ 2 ∣ (minpoly ℤ θ.1).eval d := by
    simp only [Option.forall, e, φ, Option.elim_none, Option.elim_some, true_or,
      show (2 : ℕ) ≠ 1 by decide, false_or, implies_true, and_true]
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, ← hd_mod]
    have hevH : (H.map (Int.castRingHom (ZMod p))).eval (d : ZMod p) =
        (((minpoly ℤ θ.1).eval d / (p : ℤ) : ℤ) : ZMod p) := by
      have h1 := Polynomial.eval_map_apply (Int.castRingHom (ZMod p)) d (p := H)
      simp only [Int.coe_castRingHom] at h1
      rw [h1]
      congr 1
      simp only [H, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, zero_add]
    rw [hevH, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨k, hk⟩ := h
      rw [← Int.mul_ediv_cancel' hfd_dvd, hk]
      exact ⟨k, by ring⟩
    · obtain ⟨k, hk⟩ := h
      have : (p : ℤ) * ((minpoly ℤ θ.1).eval d / (p : ℤ)) = (p : ℤ) * ((p : ℤ) * k) := by
        rw [Int.mul_ediv_cancel' hfd_dvd, hk, sq]
        ring
      exact ⟨k, mul_left_cancel₀ hp0 this⟩
  rw [h_iff_fd, hf]
  -- Relate `p^2 ∣ (quadrinomial a b c n).eval d` to `p^2 ∣ quadrinomialEvalNum a b c n`
  -- and `p^2 ∣ D_f`.
  have h_fd_iff_num : (p : ℤ) ^ 2 ∣ (quadrinomial a b c n).eval d ↔
      (p : ℤ) ^ 2 ∣ quadrinomialEvalNum a b c n := by
    set M : ℤ := 2 * a * ((n : ℤ) - 2)
    have hM_cop : IsCoprime (M ^ n) ((p : ℤ) ^ 2) := by
      refine (IsCoprime.mul_left (IsCoprime.mul_left ?_ ?_) ?_).pow_left.pow_right
      · exact (hp_prime.coprime_iff_not_dvd.mpr hp2_ndvd).symm
      · exact (hp_prime.coprime_iff_not_dvd.mpr hpa).symm
      · exact (hp_prime.coprime_iff_not_dvd.mpr hpn2).symm
    have hcong_diff : (p : ℤ) ^ 2 ∣
        M ^ n * (quadrinomial a b c n).eval d - quadrinomialEvalNum a b c n := by
      have hn1 : n - 1 + 1 = n := by omega
      have hn2' : n - 2 + 2 = n := by omega
      have hMd : (p : ℤ) ^ 2 ∣ M * d - (-(n : ℤ) * b) := by
        have : M * d - (-(n : ℤ) * b) = 2 * ((n : ℤ) - 2) * a * d + (n : ℤ) * b := by
          simp only [M]
          ring
        rw [this]
        exact hd_cong
      have hpow_d : ∀ k : ℕ, (p : ℤ) ^ 2 ∣ (M * d) ^ k - (-(n : ℤ) * b) ^ k :=
        fun k => dvd_trans hMd (sub_dvd_pow_sub_pow (M * d) (-(n : ℤ) * b) k)
      have hexp : M ^ n * (quadrinomial a b c n).eval d - quadrinomialEvalNum a b c n =
          ((M * d) ^ n - (-(n : ℤ) * b) ^ n) +
            a * M ^ (n - 2) * ((M * d) ^ 2 - (-(n : ℤ) * b) ^ 2) +
            b * M ^ (n - 1) * ((M * d) ^ 1 - (-(n : ℤ) * b) ^ 1) := by
        have hM2 : M ^ n = M ^ (n - 2) * M ^ 2 := by
          rw [← pow_add, hn2']
        have hM1 : M ^ n = M ^ (n - 1) * M := by
          rw [← pow_succ, hn1]
        simp only [quadrinomial_def, eval_add, eval_pow, eval_mul, eval_C, eval_X,
          quadrinomialEvalNum_def, M]
        calc (2 * a * (↑n - 2)) ^ n * (d ^ n + a * d ^ 2 + b * d + c) -
              ((-↑n * b) ^ n + a * (-↑n * b) ^ 2 * (2 * a * (↑n - 2)) ^ (n - 2) +
                b * (-↑n * b) * (2 * a * (↑n - 2)) ^ (n - 1) + c * (2 * a * (↑n - 2)) ^ n)
            = ((2 * a * (↑n - 2)) ^ n * d ^ n - (-↑n * b) ^ n) +
                ((2 * a * (↑n - 2)) ^ (n - 2) * (2 * a * (↑n - 2)) ^ 2 * (a * d ^ 2) -
                  a * (-↑n * b) ^ 2 * (2 * a * (↑n - 2)) ^ (n - 2)) +
                ((2 * a * (↑n - 2)) ^ (n - 1) * (2 * a * (↑n - 2)) * (b * d) -
                  b * (-↑n * b) * (2 * a * (↑n - 2)) ^ (n - 1)) := by
              rw [← hM2, ← hM1]
              ring
          _ = ((2 * a * (↑n - 2) * d) ^ n - (-↑n * b) ^ n) +
                a * (2 * a * (↑n - 2)) ^ (n - 2) * ((2 * a * (↑n - 2) * d) ^ 2 - (-↑n * b) ^ 2) +
                b * (2 * a * (↑n - 2)) ^ (n - 1) *
                  ((2 * a * (↑n - 2) * d) ^ 1 - (-↑n * b) ^ 1) := by
              simp only [mul_pow, pow_one]
              ring
      rw [hexp]
      exact dvd_add (dvd_add (hpow_d n) (dvd_mul_of_dvd_right (hpow_d 2) _))
        (dvd_mul_of_dvd_right (hpow_d 1) _)
    constructor
    · intro hdvd
      have := dvd_sub (dvd_mul_of_dvd_right hdvd (M ^ n)) hcong_diff
      simpa using this
    · intro hdvd
      have hdvd_mul : (p : ℤ) ^ 2 ∣ M ^ n * (quadrinomial a b c n).eval d := by
        have := dvd_add hcong_diff hdvd
        simpa using this
      exact hM_cop.symm.dvd_of_dvd_mul_left hdvd_mul
  rw [h_fd_iff_num]
  refine not_congr ⟨fun hdvd => ?_, fun hdvd => ?_⟩
  · have hrel := c_pow_mul_quadrinomialEvalNum_eq a b c hn hb
    have hdvd_rhs : (p : ℤ) ^ 2 ∣
        (-1) ^ (n * (n - 1) / 2) * ((-b) ^ n * (quadrinomial a b c n).discr) := by
      rw [← mul_assoc, ← hrel]
      exact dvd_mul_of_dvd_right hdvd _
    have hunit : IsUnit ((-1 : ℤ) ^ (n * (n - 1) / 2)) := isUnit_one.neg.pow _
    have hdvd_bn : (p : ℤ) ^ 2 ∣ (-b) ^ n * (quadrinomial a b c n).discr :=
      hunit.dvd_mul_left.mp hdvd_rhs
    have hcop_b : IsCoprime ((p : ℤ) ^ 2) ((-b) ^ n) :=
      (hp_prime.coprime_iff_not_dvd.mpr fun h => hpb (dvd_neg.mp h)).pow_left.pow_right
    exact hcop_b.dvd_of_dvd_mul_left hdvd_bn
  · have hrel := c_pow_mul_quadrinomialEvalNum_eq a b c hn hb
    have hdvd_lhs : (p : ℤ) ^ 2 ∣ c ^ (n - 1) * quadrinomialEvalNum a b c n := by
      rw [hrel]
      exact dvd_mul_of_dvd_right hdvd _
    have hcop_c : IsCoprime ((p : ℤ) ^ 2) (c ^ (n - 1)) :=
      (hp_prime.coprime_iff_not_dvd.mpr hpc).pow_left.pow_right
    exact hcop_c.dvd_of_dvd_mul_left hdvd_lhs

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1 (repaired)**: let `K = ℚ(θ)` be generated by a root `θ` of an irreducible
quadrinomial `f(x) = x^n + a x^2 + b x + c ∈ ℤ[x]` with `n ≥ 3` and `b^2 = 4ac`. A prime `p`
dividing `D_f` does not divide `[𝓞 K : ℤ[θ]]` if and only if `SatisfiesIndexCondition a b c n p`. -/
theorem not_dvd_index_iff_conditions {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hb : b ^ 2 = 4 * a * c) (hf : minpoly ℤ θ.1 = quadrinomial a b c n)
    {p : ℕ} [Fact p.Prime] (hpD : (p : ℤ) ∣ (quadrinomial a b c n).discr) :
    ¬ p ∣ θ.index ↔ SatisfiesIndexCondition a b c n p := by
  rw [SatisfiesIndexCondition_def]
  split_ifs with h1 h2 h3 h4
  · exact not_dvd_index_case1 θ hn hb hf h1.1 h1.2
  · exact not_dvd_index_case2 θ hn hb hf hpD h2.1 h2.2
  · exact not_dvd_index_case3 θ hn hb hf h3.1 h3.2
  · rcases h4 with ⟨rfl, h2ac⟩
    exact not_dvd_index_case4 θ hn hb hf hpD h2ac
  · have hpb : ¬ (p : ℤ) ∣ b := by
      intro hpb
      have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
      have hpsq : (p : ℤ) ^ 2 ∣ 4 * a * c := hb ▸ pow_dvd_pow_of_dvd hpb 2
      by_cases hpa : (p : ℤ) ∣ a
      · by_cases hpc : (p : ℤ) ∣ c
        · exact h1 ⟨hpa, hpc⟩
        · exact h2 ⟨hpa, hpc⟩
      · by_cases hpc : (p : ℤ) ∣ c
        · exact h3 ⟨hpa, hpc⟩
        · have hp2 : p = 2 := by
            by_contra hp_ne2
            have hp_odd : ¬ (p : ℤ) ∣ 4 := by
              intro h4'
              have h4_eq : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
              have hp_dvd2 := hp_prime.dvd_of_dvd_pow (n := 2) (h4_eq ▸ h4')
              have : p ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) hp_dvd2)
              have : 2 ≤ p := (Fact.out : p.Prime).two_le
              omega
            have hcop : IsCoprime ((p : ℤ) ^ 2) (4 * a * c) :=
              (((hp_prime.coprime_iff_not_dvd.mpr hp_odd).mul_right
                (hp_prime.coprime_iff_not_dvd.mpr hpa)).mul_right
                (hp_prime.coprime_iff_not_dvd.mpr hpc)).pow_left
            have hp_unit : IsUnit ((p : ℤ) ^ 2) := hcop.isUnit_of_dvd' (dvd_refl _) hpsq
            exact hp_prime.not_isUnit
              (isUnit_of_dvd_unit (dvd_pow_self _ (by decide : 2 ≠ 0)) hp_unit)
          apply h4 ⟨hp2, ?_⟩
          subst hp2
          intro h2ac
          rcases (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_or_dvd h2ac with ha | hc
          · exact hpa ha
          · exact hpc hc
    exact not_dvd_index_case5 θ hn hb hf hpD hpb

end Papers.arxiv_2303_03138
