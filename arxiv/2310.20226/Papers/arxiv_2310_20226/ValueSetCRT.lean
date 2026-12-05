module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikui Shang, "Value sets of
   non-permutation polynomials over the residue class rings of integers", arXiv:2310.20226,
   https://arxiv.org/abs/2310.20226. Original paper copyright (c) 2023 Shikui Shang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Data.ZMod.QuotientRing
public import Papers.arxiv_2310_20226.Defs

import TauCeti.Data.ZMod.Divisibility

/-!
# Chinese Remainder Theorem Factorization of Polynomial Value Sets

This module formalizes the Chinese Remainder Theorem (CRT) decomposition of polynomial value sets
modulo products of pairwise coprime moduli and along the prime-power factorization of a positive
integer $m$, together with simultaneous coefficient CRT lifting of integral polynomials.

## Main declarations

- `Polynomial.mem_valueSet_iff_forall_of_ringEquiv`: componentwise characterization of
  value-set membership across any ring isomorphism `A ≃+* ∀ i, B i`.
- `Polynomial.valueSetModCoprimeEquivPi`, `Polynomial.valueSetModEquivPi`: explicit
  bijections decomposing the modular value set $V(f \bmod \prod_i q_i)$ (and $V(f \bmod m)$) into
  the product of modular value sets $V(f \bmod q_i)$ (and $V(f \bmod p^{v_p(m)})$), induced by
  `ZMod.prodEquivPi` and `ZMod.equivPi`.
- `Polynomial.valueSetCard_prod_of_coprime`, `Polynomial.valueSetCard_eq_prod_primeFactors`:
  multiplicativity of the value-set cardinality $N(f, m)$ over pairwise coprime moduli and over
  `m.primeFactors`.
- `Polynomial.isPermutation_zmod_prod_iff_of_coprime`,
  `Polynomial.isPermutation_zmod_iff_forall_primeFactors`: CRT criterion characterizing when
  $f \in \mathbb{Z}[X]$ induces a permutation of $\mathbb{Z}/m\mathbb{Z}$ via permutation
  modulo each factor $q_i$ or prime power $p^{v_p(m)}$.
- `Polynomial.exists_int_poly_map_zmod_eq_of_coprime`,
  `Polynomial.exists_int_poly_map_zmod_eq_primeFactors`: simultaneous coefficient CRT lift of a
  family of integral polynomials of arbitrary degrees.
- `Polynomial.exists_valueSetModCoprimeEquivPi`,
  `Polynomial.exists_valueSetCard_eq_prod_of_coprime`,
  `Polynomial.exists_valueSetModEquivPi_primeFactors`,
  `Polynomial.exists_valueSetCard_eq_prod_primeFactors`: realization of prescribed factor value sets
  and product value-set cardinalities by a single integral polynomial $f \in \mathbb{Z}[X]$.

## Source correspondence

Covers Section 4, lines 292–330 of `main.tex`:
- `\label{lem:4.1}` (lines 300–316): `Polynomial.valueSetModCoprimeEquivPi`,
  `Polynomial.valueSetModEquivPi`, `Polynomial.valueSetCard_prod_of_coprime`,
  `Polynomial.valueSetCard_eq_prod_primeFactors`.
- Permutation CRT criterion (line 318): `Polynomial.isPermutation_zmod_prod_iff_of_coprime`,
  `Polynomial.isPermutation_zmod_iff_forall_primeFactors`.
- `\label{lem:4.2}` (lines 323–327): `Polynomial.exists_int_poly_map_zmod_eq_of_coprime`,
  `Polynomial.exists_valueSetModCoprimeEquivPi`,
  `Polynomial.exists_valueSetCard_eq_prod_of_coprime`,
  `Polynomial.exists_int_poly_map_zmod_eq_primeFactors`,
  `Polynomial.exists_valueSetModEquivPi_primeFactors`,
  `Polynomial.exists_valueSetCard_eq_prod_primeFactors`.
-/

@[expose] public section

open _root_.Polynomial

namespace Papers.arxiv_2310_20226

namespace Polynomial

section Helpers

private lemma eval_map_intCastRingHom_hom {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (f : ℤ[X]) (x : A) :
    φ ((f.map (Int.castRingHom A)).eval x) = (f.map (Int.castRingHom B)).eval (φ x) := by
  rw [eval_map, hom_eval₂, RingHom.ext_int (φ.comp (Int.castRingHom A)) (Int.castRingHom B),
    ← eval_map]

/-- Membership in the value set of `f.map (Int.castRingHom A)` across a ring isomorphism
`e : A ≃+* ∀ i, B i` is equivalent to componentwise membership in the value sets of
`f.map (Int.castRingHom (B i))`. -/
theorem mem_valueSet_iff_forall_of_ringEquiv {ι : Type*} {A : Type*} {B : ι → Type*}
    [Ring A] [∀ i, Ring (B i)] (e : A ≃+* ∀ i, B i) (f : ℤ[X]) (y : A) :
    y ∈ valueSet (f.map (Int.castRingHom A)) ↔
      ∀ i : ι, e y i ∈ valueSet (f.map (Int.castRingHom (B i))) := by
  simp only [mem_valueSet_iff]
  constructor
  · rintro ⟨x, rfl⟩ i
    refine ⟨e x i, ?_⟩
    exact (eval_map_intCastRingHom_hom ((Pi.evalRingHom B i).comp e.toRingHom) f x).symm
  · intro h
    choose xVec hxVec using h
    refine ⟨e.symm xVec, e.injective ?_⟩
    ext i
    have hi := eval_map_intCastRingHom_hom ((Pi.evalRingHom B i).comp e.toRingHom) f (e.symm xVec)
    change e ((f.map (Int.castRingHom A)).eval (e.symm xVec)) i =
      (f.map (Int.castRingHom (B i))).eval (e (e.symm xVec) i) at hi
    rw [hi, RingEquiv.apply_symm_apply, hxVec i]

private lemma prod_eq_prod_iff_of_le_pos {ι : Type*} (s : Finset ι) {a b : ι → ℕ}
    (ha : ∀ i ∈ s, 0 < a i) (hab : ∀ i ∈ s, a i ≤ b i) :
    (∏ i ∈ s, a i = ∏ i ∈ s, b i) ↔ ∀ i ∈ s, a i = b i := by
  classical
  refine ⟨fun hprod i₀ hi₀ ↦ ?_, fun heq ↦ Finset.prod_congr rfl heq⟩
  by_contra hne
  have hlt : a i₀ < b i₀ := lt_of_le_of_ne (hab i₀ hi₀) hne
  have hpos : 0 < ∏ i ∈ s.erase i₀, a i :=
    Finset.prod_pos fun i hi ↦ ha i (Finset.mem_of_mem_erase hi)
  have hle : ∏ i ∈ s.erase i₀, a i ≤ ∏ i ∈ s.erase i₀, b i :=
    Finset.prod_le_prod fun i hi ↦ hab i (Finset.mem_of_mem_erase hi)
  have hstrict : a i₀ * ∏ i ∈ s.erase i₀, a i < b i₀ * ∏ i ∈ s.erase i₀, b i :=
    (Nat.mul_lt_mul_of_pos_right hlt hpos).trans_le (Nat.mul_le_mul_left (b i₀) hle)
  rw [← Finset.mul_prod_erase s a hi₀, ← Finset.mul_prod_erase s b hi₀] at hprod
  omega

private lemma exists_int_poly_map_zmod_eq_of_ringEquiv {ι : Type*} [Finite ι] {M : ℕ}
    {q : ι → ℕ} (e : ZMod M ≃+* ∀ i, ZMod (q i)) (fFam : ι → ℤ[X]) :
    ∃ f : ℤ[X], ∀ i : ι,
      f.map (Int.castRingHom (ZMod (q i))) = (fFam i).map (Int.castRingHom (ZMod (q i))) := by
  let _ := Fintype.ofFinite ι
  let D : ℕ := Finset.univ.sup fun i ↦ (fFam i).natDegree
  have hcoeff (k : ℕ) : ∃ a : ℤ, ∀ i : ι, (a : ZMod (q i)) = ((fFam i).coeff k : ZMod (q i)) := by
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (e.symm fun i ↦ ((fFam i).coeff k : ZMod (q i)))
    refine ⟨a, fun i ↦ ?_⟩
    have h := congrFun (congrArg (⇑e) ha) i
    rw [RingEquiv.apply_symm_apply] at h
    simpa only [map_intCast, Pi.intCast_apply] using h
  choose c hc using hcoeff
  refine ⟨∑ k ∈ Finset.range (D + 1), C (c k) * X ^ k, fun i ↦ ?_⟩
  ext k
  rw [coeff_map, coeff_map, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k ≤ D
  · have hmem : k ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rw [Finset.sum_eq_single_of_mem k hmem]
    · simp only [↓reduceIte, eq_intCast, hc k i]
    · intro j _ hj
      simp only [hj.symm, ↓reduceIte]
  · have hsum0 : ∑ j ∈ Finset.range (D + 1), (if k = j then c j else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjlt : j < D + 1 := Finset.mem_range.mp hj
        simp [show k ≠ j by omega]
    have hdeg : (fFam i).natDegree < k :=
      lt_of_le_of_lt (Finset.le_sup (f := fun i ↦ (fFam i).natDegree) (Finset.mem_univ i))
        (Nat.lt_of_not_le hk)
    rw [hsum0, coeff_eq_zero_of_natDegree_lt hdeg]

end Helpers

section CoprimeFamily

/-- Explicit CRT bijection between the modular value set of `f : ℤ[X]` modulo `∏ i, q i` and the
product of its modular value sets modulo each pairwise coprime nonzero modulus `q i`. -/
noncomputable def valueSetModCoprimeEquivPi (f : ℤ[X]) {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hcop : Pairwise (fun i j ↦ (q i).Coprime (q j))) (hq : ∀ i, q i ≠ 0) :
    { y : ZMod (∏ i, q i) //
        y ∈ @valueSetMod f (∏ i, q i) ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq i⟩ } ≃
      ∀ i : ι, { y : ZMod (q i) // y ∈ @valueSetMod f (q i) ⟨hq i⟩ } :=
  ((ZMod.prodEquivPi q hcop).toEquiv.subtypeEquiv fun y ↦ by
    have : NeZero (∏ i, q i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq i⟩
    have (i : ι) : NeZero (q i) := ⟨hq i⟩
    simpa only [mem_valueSetMod_iff, ← mem_valueSet_iff, RingEquiv.toEquiv_eq_coe,
      EquivLike.coe_coe] using
      mem_valueSet_iff_forall_of_ringEquiv (ZMod.prodEquivPi q hcop) f y).trans
    Equiv.subtypePiEquivPi

/-- Applying `Polynomial.valueSetModCoprimeEquivPi` at coordinate `i` acts by the `i`-th
component of `ZMod.prodEquivPi`. -/
theorem valueSetModCoprimeEquivPi_apply_eq (f : ℤ[X]) {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hcop : Pairwise (fun i j ↦ (q i).Coprime (q j))) (hq : ∀ i, q i ≠ 0)
    (y : { y : ZMod (∏ i, q i) //
      y ∈ @valueSetMod f (∏ i, q i) ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq i⟩ })
    (i : ι) :
    ((valueSetModCoprimeEquivPi f q hcop hq y i : ZMod (q i))) =
      ZMod.prodEquivPi q hcop (y : ZMod (∏ j, q j)) i :=
  rfl

/-- Applying `Polynomial.valueSetModCoprimeEquivPi` at coordinate `i` reduces modulo `q i` via
`ZMod.castHom`. -/
theorem valueSetModCoprimeEquivPi_apply_castHom (f : ℤ[X]) {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hcop : Pairwise (fun i j ↦ (q i).Coprime (q j))) (hq : ∀ i, q i ≠ 0)
    (y : { y : ZMod (∏ i, q i) //
      y ∈ @valueSetMod f (∏ i, q i) ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq i⟩ })
    (i : ι) :
    ((valueSetModCoprimeEquivPi f q hcop hq y i : ZMod (q i))) =
      ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ i)) (ZMod (q i))
        (y : ZMod (∏ j, q j)) := by
  rw [valueSetModCoprimeEquivPi_apply_eq, ZMod.prodEquivPi_apply]

@[simp]
theorem coe_valueSetModCoprimeEquivPi_apply (f : ℤ[X]) {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hcop : Pairwise (fun i j ↦ (q i).Coprime (q j))) (hq : ∀ i, q i ≠ 0)
    (y : { y : ZMod (∏ i, q i) //
      y ∈ @valueSetMod f (∏ i, q i) ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq i⟩ })
    (i : ι) :
    ((valueSetModCoprimeEquivPi f q hcop hq y i : ZMod (q i))) =
      ZMod.cast (y : ZMod (∏ j, q j)) := by
  rw [valueSetModCoprimeEquivPi_apply_castHom, ZMod.castHom_apply]

@[simp]
theorem coe_valueSetModCoprimeEquivPi_symm_apply (f : ℤ[X]) {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hcop : Pairwise (fun i j ↦ (q i).Coprime (q j))) (hq : ∀ i, q i ≠ 0)
    (z : ∀ i : ι, { y : ZMod (q i) // y ∈ @valueSetMod f (q i) ⟨hq i⟩ }) :
    ((valueSetModCoprimeEquivPi f q hcop hq).symm z : ZMod (∏ i, q i)) =
      (ZMod.prodEquivPi q hcop).symm (fun i ↦ (z i : ZMod (q i))) :=
  rfl

/-- Value-set cardinality of `f : ℤ[X]` is multiplicative across pairwise coprime nonzero moduli.
-/
theorem valueSetCard_prod_of_coprime (f : ℤ[X]) {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hcop : Pairwise (fun i j ↦ (q i).Coprime (q j))) (hq : ∀ i, q i ≠ 0) :
    valueSetCard f (∏ i, q i) = ∏ i, valueSetCard f (q i) := by
  classical
  have hprod : NeZero (∏ i, q i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq i⟩
  have (i : ι) : NeZero (q i) := ⟨hq i⟩
  have hcard := Fintype.card_congr (valueSetModCoprimeEquivPi f q hcop hq)
  simpa only [Fintype.card_coe, Fintype.card_pi, ← valueSetCard_eq_card_valueSetMod] using hcard

/-- CRT permutation criterion: `f : ℤ[X]` permutes `ZMod (∏ i, q i)` for pairwise coprime nonzero
moduli `q i` if and only if it permutes `ZMod (q i)` for every `i`. -/
theorem isPermutation_zmod_prod_iff_of_coprime (f : ℤ[X]) {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hcop : Pairwise (fun i j ↦ (q i).Coprime (q j))) (hq : ∀ i, q i ≠ 0) :
    (f.map (Int.castRingHom (ZMod (∏ i, q i)))).IsPermutation ↔
      ∀ i : ι, (f.map (Int.castRingHom (ZMod (q i)))).IsPermutation := by
  have hprod : NeZero (∏ i, q i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq i⟩
  have (i : ι) : NeZero (q i) := ⟨hq i⟩
  rw [isPermutation_map_zmod_iff_valueSetCard_eq f (∏ i, q i),
    valueSetCard_prod_of_coprime f q hcop hq]
  simp_rw [isPermutation_map_zmod_iff_valueSetCard_eq f]
  simpa only [Finset.mem_univ, forall_true_left] using
    prod_eq_prod_iff_of_le_pos Finset.univ
      (fun i _ ↦ valueSetCard_pos f (q i)) (fun i _ ↦ valueSetCard_le f (q i))

end CoprimeFamily

section PrimeFactors

/-- Explicit CRT bijection between the modular value set of `f : ℤ[X]` modulo a nonzero `m : ℕ`
and the product of its modular value sets modulo the exact prime powers `p ^ m.factorization p`
for `p ∈ m.primeFactors`. -/
noncomputable def valueSetModEquivPi (f : ℤ[X]) {m : ℕ} (hm : m ≠ 0) :
    { y : ZMod m // y ∈ @valueSetMod f m ⟨hm⟩ } ≃
      ∀ p : m.primeFactors,
        { y : ZMod ((p : ℕ) ^ m.factorization p) //
          y ∈ @valueSetMod f ((p : ℕ) ^ m.factorization p)
            ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩ } :=
  ((ZMod.equivPi m hm).toEquiv.subtypeEquiv fun y ↦ by
    have : NeZero m := ⟨hm⟩
    have (p : m.primeFactors) : NeZero ((p : ℕ) ^ m.factorization p) :=
      ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    simpa only [mem_valueSetMod_iff, ← mem_valueSet_iff, RingEquiv.toEquiv_eq_coe,
      EquivLike.coe_coe] using
      mem_valueSet_iff_forall_of_ringEquiv (ZMod.equivPi m hm) f y).trans
    Equiv.subtypePiEquivPi

/-- Applying `Polynomial.valueSetModEquivPi` at `p` acts by the `p`-th component of
`ZMod.equivPi`. -/
theorem valueSetModEquivPi_apply_eq (f : ℤ[X]) {m : ℕ} (hm : m ≠ 0)
    (y : { y : ZMod m // y ∈ @valueSetMod f m ⟨hm⟩ }) (p : m.primeFactors) :
    ((valueSetModEquivPi f hm y p : ZMod ((p : ℕ) ^ m.factorization p))) =
      ZMod.equivPi m hm (y : ZMod m) p :=
  rfl

/-- Applying `Polynomial.valueSetModEquivPi` at `p` reduces modulo `p ^ m.factorization p` via
`ZMod.castHom`. -/
theorem valueSetModEquivPi_apply_castHom (f : ℤ[X]) {m : ℕ} (hm : m ≠ 0)
    (y : { y : ZMod m // y ∈ @valueSetMod f m ⟨hm⟩ }) (p : m.primeFactors) :
    ((valueSetModEquivPi f hm y p : ZMod ((p : ℕ) ^ m.factorization p))) =
      ZMod.castHom (Nat.ordProj_dvd m p) (ZMod ((p : ℕ) ^ m.factorization p)) (y : ZMod m) := by
  rw [valueSetModEquivPi_apply_eq, ZMod.equivPi_apply]

@[simp]
theorem coe_valueSetModEquivPi_apply (f : ℤ[X]) {m : ℕ} (hm : m ≠ 0)
    (y : { y : ZMod m // y ∈ @valueSetMod f m ⟨hm⟩ }) (p : m.primeFactors) :
    ((valueSetModEquivPi f hm y p : ZMod ((p : ℕ) ^ m.factorization p))) =
      ZMod.cast (y : ZMod m) := by
  rw [valueSetModEquivPi_apply_castHom, ZMod.castHom_apply]

@[simp]
theorem coe_valueSetModEquivPi_symm_apply (f : ℤ[X]) {m : ℕ} (hm : m ≠ 0)
    (z : ∀ p : m.primeFactors,
      { y : ZMod ((p : ℕ) ^ m.factorization p) //
        y ∈ @valueSetMod f ((p : ℕ) ^ m.factorization p)
          ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩ }) :
    ((valueSetModEquivPi f hm).symm z : ZMod m) =
      (ZMod.equivPi m hm).symm (fun p ↦ (z p : ZMod ((p : ℕ) ^ m.factorization p))) :=
  rfl

/-- For every nonzero `m : ℕ`, the value-set cardinality `f.valueSetCard m` factors as the product
of `f.valueSetCard (p ^ m.factorization p)` over `p ∈ m.primeFactors`. -/
theorem valueSetCard_eq_prod_primeFactors (f : ℤ[X]) {m : ℕ} (hm : m ≠ 0) :
    valueSetCard f m = ∏ p ∈ m.primeFactors, valueSetCard f (p ^ m.factorization p) := by
  have : NeZero m := ⟨hm⟩
  have (p : m.primeFactors) : NeZero ((p : ℕ) ^ m.factorization p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  have hcard := Fintype.card_congr (valueSetModEquivPi f hm)
  rw [Fintype.card_coe, Fintype.card_pi, ← valueSetCard_eq_card_valueSetMod] at hcard
  simp_rw [Fintype.card_coe, ← valueSetCard_eq_card_valueSetMod] at hcard
  rwa [Finset.prod_coe_sort m.primeFactors (fun p ↦ valueSetCard f (p ^ m.factorization p))]
    at hcard

/-- For every nonzero `m : ℕ`, `f : ℤ[X]` permutes `ZMod m` if and only if it permutes
`ZMod (p ^ m.factorization p)` for every `p ∈ m.primeFactors`. -/
theorem isPermutation_zmod_iff_forall_primeFactors (f : ℤ[X]) {m : ℕ} (hm : m ≠ 0) :
    (f.map (Int.castRingHom (ZMod m))).IsPermutation ↔
      ∀ p ∈ m.primeFactors,
        (f.map (Int.castRingHom (ZMod (p ^ m.factorization p)))).IsPermutation := by
  have : NeZero m := ⟨hm⟩
  have hp_ne (p : ℕ) (hp : p ∈ m.primeFactors) : NeZero (p ^ m.factorization p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  rw [isPermutation_map_zmod_iff_valueSetCard_eq f m, valueSetCard_eq_prod_primeFactors f hm]
  conv_lhs => rhs; rw [Nat.prod_primeFactors_pow_factorization hm]
  rw [prod_eq_prod_iff_of_le_pos m.primeFactors
    (fun p hp ↦ by
      have : NeZero (p ^ m.factorization p) := hp_ne p hp
      exact valueSetCard_pos f (p ^ m.factorization p))
    (fun p hp ↦ by
      have : NeZero (p ^ m.factorization p) := hp_ne p hp
      exact valueSetCard_le f (p ^ m.factorization p))]
  refine forall₂_congr fun p hp ↦ ?_
  have : NeZero (p ^ m.factorization p) := hp_ne p hp
  exact (isPermutation_map_zmod_iff_valueSetCard_eq f (p ^ m.factorization p)).symm

end PrimeFactors

section CoefficientLifting

/-- Simultaneous CRT lift of coefficients: given pairwise coprime moduli `q : ι → ℕ` and an
arbitrary family of integral polynomials `fFam : ι → ℤ[X]` of unrestricted degrees, there exists a
single integral polynomial `f : ℤ[X]` whose reduction modulo `q i` equals that of `fFam i` for
every `i`. -/
theorem exists_int_poly_map_zmod_eq_of_coprime {ι : Type*} [Finite ι] (q : ι → ℕ)
    (hcop : Pairwise (fun i j ↦ (q i).Coprime (q j))) (fFam : ι → ℤ[X]) :
    ∃ f : ℤ[X], ∀ i : ι,
      f.map (Int.castRingHom (ZMod (q i))) = (fFam i).map (Int.castRingHom (ZMod (q i))) := by
  let _ := Fintype.ofFinite ι
  exact exists_int_poly_map_zmod_eq_of_ringEquiv (ZMod.prodEquivPi q hcop) fFam

/-- Given pairwise coprime nonzero moduli `q : ι → ℕ` and integral polynomials `fFam : ι → ℤ[X]`,
there exists `f : ℤ[X]` whose modular value set modulo `∏ i, q i` is in bijection with the product
of the modular value sets of `fFam i` modulo `q i`. -/
theorem exists_valueSetModCoprimeEquivPi {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hcop : Pairwise (fun i j ↦ (q i).Coprime (q j))) (hq : ∀ i, q i ≠ 0) (fFam : ι → ℤ[X]) :
    ∃ f : ℤ[X], Nonempty
      ({ y : ZMod (∏ i, q i) //
        y ∈ @valueSetMod f (∏ i, q i) ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq i⟩ } ≃
        ∀ i : ι, { y : ZMod (q i) // y ∈ @valueSetMod (fFam i) (q i) ⟨hq i⟩ }) := by
  have (i : ι) : NeZero (q i) := ⟨hq i⟩
  obtain ⟨f, hf⟩ := exists_int_poly_map_zmod_eq_of_coprime q hcop fFam
  refine ⟨f, ⟨(valueSetModCoprimeEquivPi f q hcop hq).trans
    (Equiv.piCongrRight fun i ↦ Equiv.subtypeEquivRight fun y ↦ ?_)⟩⟩
  rw [valueSetMod_eq_of_map_eq (hf i)]

/-- Given pairwise coprime nonzero moduli `q : ι → ℕ` and integral polynomials `fFam : ι → ℤ[X]`,
there exists `f : ℤ[X]` whose value-set cardinality modulo `∏ i, q i` equals
`∏ i, (fFam i).valueSetCard (q i)`. -/
theorem exists_valueSetCard_eq_prod_of_coprime {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hcop : Pairwise (fun i j ↦ (q i).Coprime (q j))) (hq : ∀ i, q i ≠ 0) (fFam : ι → ℤ[X]) :
    ∃ f : ℤ[X], valueSetCard f (∏ i, q i) = ∏ i, valueSetCard (fFam i) (q i) := by
  obtain ⟨f, hf⟩ := exists_int_poly_map_zmod_eq_of_coprime q hcop fFam
  refine ⟨f, ?_⟩
  rw [valueSetCard_prod_of_coprime f q hcop hq]
  exact Finset.prod_congr rfl fun i _ ↦ valueSetCard_eq_of_map_eq (hf i)

/-- Simultaneous CRT lift of coefficients along the prime-power factorization of a nonzero
natural number `m`: given `fFam : ℕ → ℤ[X]`, there exists `f : ℤ[X]` agreeing with `fFam p`
modulo `p ^ m.factorization p` for every `p ∈ m.primeFactors`. -/
theorem exists_int_poly_map_zmod_eq_primeFactors {m : ℕ} (hm : m ≠ 0) (fFam : ℕ → ℤ[X]) :
    ∃ f : ℤ[X], ∀ p ∈ m.primeFactors,
      f.map (Int.castRingHom (ZMod (p ^ m.factorization p))) =
        (fFam p).map (Int.castRingHom (ZMod (p ^ m.factorization p))) := by
  obtain ⟨f, hf⟩ := exists_int_poly_map_zmod_eq_of_ringEquiv (ZMod.equivPi m hm)
    (fun p : m.primeFactors ↦ fFam p)
  exact ⟨f, fun p hp ↦ hf ⟨p, hp⟩⟩

/-- Given a nonzero `m : ℕ` and integral polynomials `fFam : ℕ → ℤ[X]`, there exists `f : ℤ[X]`
whose modular value set modulo `m` is in bijection with the product over `p : m.primeFactors` of
the modular value sets of `fFam p` modulo `p ^ m.factorization p`. -/
theorem exists_valueSetModEquivPi_primeFactors {m : ℕ} (hm : m ≠ 0) (fFam : ℕ → ℤ[X]) :
    ∃ f : ℤ[X], Nonempty
      ({ y : ZMod m // y ∈ @valueSetMod f m ⟨hm⟩ } ≃
        ∀ p : m.primeFactors,
          { y : ZMod ((p : ℕ) ^ m.factorization p) //
            y ∈ @valueSetMod (fFam p) ((p : ℕ) ^ m.factorization p)
              ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩ }) := by
  have (p : m.primeFactors) : NeZero ((p : ℕ) ^ m.factorization p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  obtain ⟨f, hf⟩ := exists_int_poly_map_zmod_eq_primeFactors hm fFam
  refine ⟨f, ⟨(valueSetModEquivPi f hm).trans
    (Equiv.piCongrRight fun p ↦ Equiv.subtypeEquivRight fun y ↦ ?_)⟩⟩
  rw [valueSetMod_eq_of_map_eq (hf p p.2)]

/-- Given a nonzero `m : ℕ` and integral polynomials `fFam : ℕ → ℤ[X]`, there exists `f : ℤ[X]`
whose value-set cardinality modulo `m` equals
`∏ p ∈ m.primeFactors, (fFam p).valueSetCard (p ^ m.factorization p)`. -/
theorem exists_valueSetCard_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) (fFam : ℕ → ℤ[X]) :
    ∃ f : ℤ[X],
      valueSetCard f m = ∏ p ∈ m.primeFactors, valueSetCard (fFam p) (p ^ m.factorization p) := by
  obtain ⟨f, hf⟩ := exists_int_poly_map_zmod_eq_primeFactors hm fFam
  refine ⟨f, ?_⟩
  rw [valueSetCard_eq_prod_primeFactors f hm]
  exact Finset.prod_congr rfl fun p hp ↦ valueSetCard_eq_of_map_eq (hf p hp)

end CoefficientLifting

end Polynomial

end Papers.arxiv_2310_20226
