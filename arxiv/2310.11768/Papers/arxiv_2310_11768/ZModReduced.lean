module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Param Parekh, Paavan Parekh, Sourav Deb,
   Manish K Gupta, "On the Classification of Weierstrass Elliptic Curves over $\mathbb{Z}_n$",
   arXiv:2310.11768 (v2), https://arxiv.org/abs/2310.11768v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11768.FiniteFieldReduced
public import Papers.arxiv_2310_11768.PrimeResidues
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.QuotientRing

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Classification of Reduced Weierstrass Elliptic Curves over $\mathbb{Z}_n$

This module formalizes Section 5.1 (reduced curve counts, orbit sizes, automorphism orders, and
isomorphism class counts over $\mathbb{Z}_n$, $\mathbb{Z}_p$, $\mathbb{Z}_{p^m}$) of
`main-25July.tex` (`arXiv:2310.11768v2`), using Section 4 residue
counts from `PrimeResidues.lean`. Tables `NSred` and `ICred` reside in `ZModReducedTables.lean`.

## Source correspondence (`main-25July.tex`, `arXiv:2310.11768v2`)

-  (`741-752`): `numIsomReducedCurves_zmod_eq`.
-  (`813-857`): `numReducedCurves_zmod_prime_eq_sub`, `*_prime`,
  `*_prime_pow_eq_sub`, `*_prime_pow`.
-  (`1006-1072`): `numReducedCurves_zmod_eq_prod_and_totient_sq`,
  `card_autGroup_zmod_eq_prod_primeFactors`, `numIsomReducedCurves_zmod_eq_prod_primeFactors`,
  `*_eq_totient_sq`, `*_of_squarefree`, `*_odd_squarefree`, `*_prod_primes`, `*_prod_list_primes`.
-  (`1336-1339`),  (`1304-1436`): `natCard_autGroup_shortCurve_*`,
  `sum_div_natCard_autGroup_zmod`, `*_prime_pow`, `numReducedClasses_zmod_prime_pow`, `p % 12`.
-  (`1682-1763`): `card_autGroup_zmod_eq_prod_primeFactors`,
  `numIsomReducedCurves_zmod_eq_prod_primeFactors`, `numReducedClasses_zmod_eq_prod_*`.
-/

public section

namespace Papers.arxiv_2310_11768

open WeierstrassCurve

section ZModHelpers

private lemma neZero_of_coprime_six {n : ℕ} (hn : Nat.Coprime n 6) : NeZero n :=
  ⟨fun h => by simp [h] at hn⟩

private lemma isUnit_dvd_six {n : ℕ} (d : ℕ) (hn : Nat.Coprime n 6) (hd : d ∣ 6 := by decide) :
    IsUnit (d : ZMod n) :=
  (ZMod.isUnit_iff_coprime d n).mpr (hn.coprime_dvd_right hd).symm

private lemma coprime_six_of_prime_gt_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Nat.Coprime p 6 :=
  (show (6 : ℕ) = 2 * 3 by rfl) ▸
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).mul_right
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp3))

private lemma coprime_six_prime_pow {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Nat.Coprime (p ^ m) 6 := (coprime_six_of_prime_gt_three hp hp3).pow_left m

private lemma gt_three_of_prime_of_coprime_six {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p 6) :
    3 < p := by
  have := hp.two_le; by_contra h
  rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl <;> exact absurd hcop (by decide)

private lemma dvd_pow_self_pos {p m : ℕ} (hm : 1 ≤ m) : p ∣ p ^ m := dvd_pow_self p (by omega)

private lemma natCard_units_zmod {n : ℕ} [NeZero n] : Nat.card (ZMod n)ˣ = Nat.totient n := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private lemma isUnit_zmod_prime_pow_iff_castHom {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (x : ZMod (p ^ m)) : IsUnit x ↔ IsUnit (ZMod.castHom (dvd_pow_self_pos hm) (ZMod p) x) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (by omega)]

private noncomputable def addMonoidHomEquivProdKer {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) : A ≃ B × f.ker where
  toFun a := (f a, ⟨a - Classical.choose (hf (f a)), by
    rw [AddMonoidHom.mem_ker, map_sub, Classical.choose_spec (hf (f a)), sub_self]⟩)
  invFun p := Classical.choose (hf p.1) + p.2.1
  left_inv _ := add_sub_cancel _ _
  right_inv p := by
    have hfb : f (Classical.choose (hf p.1) + p.2.1) = p.1 := by
      rw [map_add, AddMonoidHom.mem_ker.mp p.2.2, add_zero, Classical.choose_spec (hf p.1)]
    exact Prod.ext hfb (Subtype.ext (by dsimp only; rw [hfb]; exact add_sub_cancel_left _ _))

private lemma natCard_ker_castHom_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    Nat.card (ZMod.castHom (dvd_pow_self_pos hm) (ZMod p)).toAddMonoidHom.ker = p ^ (m - 1) := by
  let h := dvd_pow_self_pos (p := p) hm
  have hcard := Nat.card_congr (addMonoidHomEquivProdKer
    (ZMod.castHom h (ZMod p)).toAddMonoidHom (ZMod.castHom_surjective h))
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩; have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, ZMod.card]
    at hcard
  exact (Nat.mul_left_cancel hp.pos ((by rw [← pow_succ', Nat.sub_add_cancel hm] :
    p ^ m = p * p ^ (m - 1)).symm.trans hcard)).symm

/-- Binary CRT multiplicativity for $N_R(\mathbb{Z}_{a b})$ when `a.Coprime b`. -/
theorem numReducedCurves_zmod_mul_of_coprime {a b : ℕ} [NeZero a] [NeZero b]
    (hab : Nat.Coprime a b) :
    numReducedCurves (ZMod (a * b)) = numReducedCurves (ZMod a) * numReducedCurves (ZMod b) := by
  have : ∀ i : Fin 2, NeZero (![a, b] i) := Fin.forall_fin_two.mpr ⟨‹_›, ‹_›⟩
  have h := numReducedCurves_zmod_prod ![a, b] fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hab | exact hab.symm
  rwa [Fin.prod_univ_two, Fin.prod_univ_two] at h

end ZModHelpers

section PrimeAndSquarefreeCount

/-- For any prime `p > 3`, `numReducedCurves (ZMod p) = p ^ 2 - p`, proved via the
transformation `(a, b) ↦ (3⁻¹ * a, 2⁻¹ * b)` reducing singularity to `s₁ ^ 3 + s₂ ^ 2 = 0`. -/
theorem numReducedCurves_zmod_prime_eq_sub {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    numReducedCurves (ZMod p) = p ^ 2 - p := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩; have hcop := coprime_six_of_prime_gt_three hp hp3
  have h2u : IsUnit (2 : ZMod p) := by simpa using isUnit_dvd_six 2 hcop
  have h2 := h2u.ne_zero
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using (isUnit_dvd_six 3 hcop).ne_zero
  let e : { q : ZMod p × ZMod p // ¬ (shortCurve q.1 q.2).IsElliptic } ≃
      { x : ZMod p × ZMod p // x.1 ^ 3 + x.2 ^ 2 = 0 } :=
    ⟨fun q => ⟨(3⁻¹ * q.1.1, 2⁻¹ * q.1.2), by
        have hq := q.2
        rw [shortCurve_isElliptic_iff_isUnit_of_isUnit_two h2u, isUnit_iff_ne_zero, not_not] at hq
        rw [show (3⁻¹ * q.1.1) ^ 3 + (2⁻¹ * q.1.2) ^ 2 = ((3 : ZMod p)⁻¹ ^ 3 *
            (2 : ZMod p)⁻¹ ^ 2) * (4 * q.1.1 ^ 3 + 27 * q.1.2 ^ 2) by field_simp; ring,
          hq, mul_zero]⟩,
     fun x => ⟨(3 * x.1.1, 2 * x.1.2), by
        rw [shortCurve_isElliptic_iff_isUnit_of_isUnit_two h2u, isUnit_iff_ne_zero, not_not,
          show 4 * (3 * x.1.1) ^ 3 + 27 * (2 * x.1.2) ^ 2 =
            108 * (x.1.1 ^ 3 + x.1.2 ^ 2) by ring, x.2, mul_zero]⟩,
     fun _ => Subtype.ext (Prod.ext (mul_inv_cancel_left₀ h3 _) (mul_inv_cancel_left₀ h2 _)),
     fun _ => Subtype.ext (Prod.ext (inv_mul_cancel_left₀ h3 _) (inv_mul_cancel_left₀ h2 _))⟩
  have hz : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hsum := Nat.card_congr
    (Equiv.sumCompl fun q : ZMod p × ZMod p => (shortCurve q.1 q.2).IsElliptic)
  rw [Nat.card_sum, Nat.card_congr e, natCard_cube_add_sq_eq_zero hp3, Nat.card_prod, hz, ← sq]
    at hsum
  rw [numReducedCurves_eq_card_pairs]; exact Nat.eq_sub_of_add_eq hsum

/-- For any prime `p > 3`, `numReducedCurves (ZMod p) = Nat.totient (p ^ 2)`. -/
theorem numReducedCurves_zmod_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    numReducedCurves (ZMod p) = Nat.totient (p ^ 2) := by
  rw [numReducedCurves_zmod_prime_eq_sub hp hp3, Nat.totient_prime_pow hp (by decide : 0 < 2),
    pow_one]
  zify [hp.one_lt.le, show p ≤ p ^ 2 by nlinarith]; ring

private lemma factorization_eq_one_of_squarefree {n p : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n)
    (hp : p ∈ n.primeFactors) : n.factorization p = 1 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpos := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  by_contra hne
  exact hpp.ne_one (Nat.isUnit_iff.mp (hsq p (sq p ▸
    ((hpp.pow_dvd_iff_le_factorization hn0).mpr (by omega)))))

/-- For any nonzero squarefree `n`, `numReducedCurves (ZMod n)` equals the product of
`numReducedCurves (ZMod p)` over `p ∈ n.primeFactors`. -/
theorem numReducedCurves_zmod_eq_prod_primeFactors_of_squarefree {n : ℕ} (hn0 : n ≠ 0)
    (hsq : Squarefree n) :
    numReducedCurves (ZMod n) = ∏ p ∈ n.primeFactors, numReducedCurves (ZMod p) := by
  rw [numReducedCurves_zmod_eq_prod_primeFactors hn0]
  exact Finset.prod_congr rfl fun p hp => by
    rw [factorization_eq_one_of_squarefree hn0 hsq hp, pow_one]

/-- For an odd squarefree integer `n`, `numReducedCurves (ZMod n)` factors as the product of
`numReducedCurves (ZMod p)` over `p ∈ n.primeFactors`. -/
theorem numReducedCurves_zmod_eq_prod_primeFactors_of_odd_squarefree {n : ℕ} (hn : Odd n)
    (hsq : Squarefree n) :
    numReducedCurves (ZMod n) = ∏ p ∈ n.primeFactors, numReducedCurves (ZMod p) :=
  numReducedCurves_zmod_eq_prod_primeFactors_of_squarefree hn.pos.ne' hsq

/-- For any finite set `S` of primes,
`numReducedCurves (ZMod (∏ p ∈ S, p)) = ∏ p ∈ S, numReducedCurves (ZMod p)`. -/
theorem numReducedCurves_zmod_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    numReducedCurves (ZMod (∏ p ∈ S, p)) = ∏ p ∈ S, numReducedCurves (ZMod p) := by
  have : ∀ p : S, NeZero (p : ℕ) := fun p => ⟨(hS p.1 p.2).ne_zero⟩
  have h := numReducedCurves_zmod_prod (fun p : S => (p : ℕ)) fun i j hij =>
    (Nat.coprime_primes (hS i.1 i.2) (hS j.1 j.2)).mpr fun h => hij (Subtype.ext h)
  rwa [Finset.prod_coe_sort S (fun p => p),
    Finset.prod_coe_sort S (fun p => numReducedCurves (ZMod p))] at h

/-- For any duplicate-free list `L` of primes, `numReducedCurves (ZMod L.prod)` equals the product
of `numReducedCurves (ZMod p)` over `L`. -/
theorem numReducedCurves_zmod_prod_list_primes (L : List ℕ) (hL : ∀ p ∈ L, p.Prime)
    (hnd : L.Nodup) :
    numReducedCurves (ZMod L.prod) = (L.map fun p => numReducedCurves (ZMod p)).prod := by
  induction L with
  | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil]
      have h0 := numReducedCurves_zmod_prod_primes ∅ fun _ h => absurd h (Finset.notMem_empty _)
      rwa [Finset.prod_empty, Finset.prod_empty] at h0
  | cons p L ih =>
      rw [List.nodup_cons] at hnd
      have hp := hL p List.mem_cons_self
      have hL' : ∀ q ∈ L, q.Prime := fun q hq => hL q (by simp [hq])
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero L.prod := ⟨List.prod_ne_zero fun h0 => (hL' 0 h0).ne_zero rfl⟩
      have hcop := Nat.coprime_list_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hp (hL' q hq)).mpr fun heq => hnd.1 (heq ▸ hq)
      rw [List.prod_cons, numReducedCurves_zmod_mul_of_coprime hcop, ih hL' hnd.2, List.map_cons,
        List.prod_cons]

end PrimeAndSquarefreeCount

section PrimePowerAndGeneralCount

/-- For any prime `p > 3` and `m ≥ 1`,
`numReducedCurves (ZMod (p ^ m)) = p ^ (2 * m - 2) * (p ^ 2 - p)`. -/
theorem numReducedCurves_zmod_prime_pow_eq_sub {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hm : 1 ≤ m) : numReducedCurves (ZMod (p ^ m)) = p ^ (2 * m - 2) * (p ^ 2 - p) := by
  let h := dvd_pow_self_pos (p := p) hm; let π : ZMod (p ^ m) →+* ZMod p := ZMod.castHom h (ZMod p)
  let e1 := addMonoidHomEquivProdKer π.toAddMonoidHom (ZMod.castHom_surjective h)
  let eProd := (Equiv.prodCongr e1 e1).trans (Equiv.prodProdProdComm _ _ _ _)
  have hell : ∀ q : ZMod (p ^ m) × ZMod (p ^ m), (shortCurve q.1 q.2).IsElliptic ↔
      (shortCurve (eProd q).1.1 (eProd q).1.2).IsElliptic := fun q => by
    change (shortCurve q.1 q.2).IsElliptic ↔ (shortCurve (π q.1) (π q.2)).IsElliptic
    rw [shortCurve_isElliptic_iff_isUnit_of_isUnit_two
        (isUnit_dvd_six 2 (coprime_six_prime_pow (m := m) hp hp3)),
      shortCurve_isElliptic_iff_isUnit_of_isUnit_two
        (isUnit_dvd_six 2 (coprime_six_of_prime_gt_three hp hp3)),
      isUnit_zmod_prime_pow_iff_castHom hp hm]
    simp only [map_add, map_mul, map_pow, map_ofNat]; rfl
  let eSub : { q : ZMod (p ^ m) × ZMod (p ^ m) // (shortCurve q.1 q.2).IsElliptic } ≃
      { r : ZMod p × ZMod p // (shortCurve r.1 r.2).IsElliptic } ×
        (π.toAddMonoidHom.ker × π.toAddMonoidHom.ker) :=
    ⟨fun q => (⟨(eProd q.1).1, (hell q.1).mp q.2⟩, (eProd q.1).2),
     fun x => ⟨eProd.symm (x.1.1, x.2), (hell _).mpr (by rw [eProd.apply_symm_apply]; exact x.1.2)⟩,
     fun q => Subtype.ext (eProd.symm_apply_apply q.1), fun ⟨⟨_, _⟩, _⟩ => by simp⟩
  rw [numReducedCurves_eq_card_pairs, Nat.card_congr eSub, Nat.card_prod, Nat.card_prod,
    ← numReducedCurves_eq_card_pairs, numReducedCurves_zmod_prime_eq_sub hp hp3,
    natCard_ker_castHom_prime_pow hp hm, mul_comm, ← pow_add,
    show m - 1 + (m - 1) = 2 * m - 2 by omega]

/-- For any prime `p > 3` and `m ≥ 1`,
`numReducedCurves (ZMod (p ^ m)) = Nat.totient (p ^ (2 * m))`. -/
theorem numReducedCurves_zmod_prime_pow {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : 1 ≤ m) :
    numReducedCurves (ZMod (p ^ m)) = Nat.totient (p ^ (2 * m)) := by
  rw [numReducedCurves_zmod_prime_pow_eq_sub hp hp3 hm,
    Nat.totient_prime_pow hp (by omega : 0 < 2 * m)]
  have hsub : p ^ 2 - p = p * (p - 1) := by zify [hp.one_lt.le, show p ≤ p ^ 2 by nlinarith]; ring
  rw [hsub, ← mul_assoc, ← pow_succ, show 2 * m - 2 + 1 = 2 * m - 1 by omega]

/-- For every `n : ℕ` with `Nat.Coprime n 6`, `numReducedCurves (ZMod n) = Nat.totient (n ^ 2)`. -/
theorem numReducedCurves_zmod_eq_totient_sq {n : ℕ} (hn : Nat.Coprime n 6) :
    numReducedCurves (ZMod n) = Nat.totient (n ^ 2) := by
  have hn0 : n ≠ 0 := (neZero_of_coprime_six hn).out
  rw [numReducedCurves_zmod_eq_prod_primeFactors hn0,
    Nat.totient_eq_prod_factorization (pow_ne_zero 2 hn0),
    Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow n (by decide : 2 ≠ 0)]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp; have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hpos := hpp.factorization_pos_of_dvd hn0 hdvd
  rw [numReducedCurves_zmod_prime_pow hpp
      (gt_three_of_prime_of_coprime_six hpp (hn.coprime_dvd_left hdvd)) hpos,
    Nat.totient_prime_pow hpp (by omega), Nat.factorization_pow]
  simp

/-- For every `n : ℕ` with `Nat.Coprime n 6`, `numReducedCurves (ZMod n)` factors as the
product over `n.primeFactors` prime powers and equals `Nat.totient (n ^ 2)`. -/
theorem numReducedCurves_zmod_eq_prod_and_totient_sq {n : ℕ} (hn : Nat.Coprime n 6) :
    numReducedCurves (ZMod n) =
        ∏ p ∈ n.primeFactors, numReducedCurves (ZMod (p ^ n.factorization p)) ∧
      numReducedCurves (ZMod n) = Nat.totient (n ^ 2) :=
  ⟨numReducedCurves_zmod_eq_prod_primeFactors (neZero_of_coprime_six hn).out,
   numReducedCurves_zmod_eq_totient_sq hn⟩

/-- Exact reduced curve count modulo `3 ^ m` (`1 ≤ m`):
`numReducedCurves (ZMod (3 ^ m)) = 2 * 3 ^ (2 * m - 1)`. -/
theorem numReducedCurves_zmod_three_pow {m : ℕ} (hm : 1 ≤ m) :
    numReducedCurves (ZMod (3 ^ m)) = 2 * 3 ^ (2 * m - 1) := by
  let h := dvd_pow_self_pos (p := 3) hm; let π : ZMod (3 ^ m) →+* ZMod 3 := ZMod.castHom h (ZMod 3)
  let e1 := addMonoidHomEquivProdKer π.toAddMonoidHom (ZMod.castHom_surjective h)
  have h2 : IsUnit (2 : ZMod (3 ^ m)) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ m)).mpr ((by decide : Nat.Coprime 2 3).pow_right m)
  have hell : ∀ q : ZMod (3 ^ m) × ZMod (3 ^ m),
      (shortCurve q.1 q.2).IsElliptic ↔ (e1 q.1).1 ≠ 0 := fun q => by
    change (shortCurve q.1 q.2).IsElliptic ↔ π q.1 ≠ 0
    rw [shortCurve_isElliptic_iff_isUnit_of_isUnit_two h2,
      isUnit_zmod_prime_pow_iff_castHom Nat.prime_three hm]
    have hpi : π (4 * q.1 ^ 3 + 27 * q.2 ^ 2) = (π q.1) ^ 3 := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
      rw [show (4 : ZMod 3) = 1 by decide, show (27 : ZMod 3) = 0 by decide]; ring
    rw [hpi, isUnit_iff_ne_zero, pow_ne_zero_iff (by decide : 3 ≠ 0)]
  let eSub : { q : ZMod (3 ^ m) × ZMod (3 ^ m) // (shortCurve q.1 q.2).IsElliptic } ≃
      ({ c : ZMod 3 // c ≠ 0 } × π.toAddMonoidHom.ker) × ZMod (3 ^ m) :=
    ⟨fun q => ((⟨(e1 q.1.1).1, (hell q.1).mp q.2⟩, (e1 q.1.1).2), q.1.2),
     fun x => ⟨(e1.symm (x.1.1.1, x.1.2), x.2),
       (hell _).mpr (by rw [e1.apply_symm_apply]; exact x.1.1.2)⟩,
     fun q => Subtype.ext (Prod.ext (e1.symm_apply_apply q.1.1) rfl),
     fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => by simp⟩
  have hnz3 : Nat.card { c : ZMod 3 // c ≠ 0 } = 2 := by
    classical rw [Nat.card_eq_fintype_card]; decide
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  rw [numReducedCurves_eq_card_pairs, Nat.card_congr eSub, Nat.card_prod, Nat.card_prod, hnz3,
    natCard_ker_castHom_prime_pow Nat.prime_three hm, Nat.card_eq_fintype_card, ZMod.card,
    mul_assoc, ← pow_add, show m - 1 + m = 2 * m - 1 by omega]

/-- For every odd prime `p` and `m ≥ 1`, `p ^ (2 * m - 1) ≤ numReducedCurves (ZMod (p ^ m))`. -/
theorem pow_le_numReducedCurves_zmod_prime_pow {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 1 ≤ m) : p ^ (2 * m - 1) ≤ numReducedCurves (ZMod (p ^ m)) := by
  by_cases hp3 : p = 3
  · subst hp3; rw [numReducedCurves_zmod_three_pow hm]; exact Nat.le_mul_of_pos_left _ (by decide)
  · rw [numReducedCurves_zmod_prime_pow hp (by have := hp.two_le; omega) hm,
      Nat.totient_prime_pow hp (by omega : 0 < 2 * m)]
    exact Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt)

end PrimePowerAndGeneralCount

section ZModOrbitsAndAutomorphisms

/-- For `n` coprime to `6` and any reduced elliptic curve `W` over `ZMod n`,
`Nat.card W.autGroup ∣ Nat.totient n` and
`numIsomReducedCurves W = Nat.totient n / Nat.card W.autGroup`. -/
theorem numIsomReducedCurves_zmod_eq {n : ℕ} (hn : Nat.Coprime n 6)
    (W : WeierstrassCurve (ZMod n)) [W.IsShortNF] [W.IsElliptic] :
    Nat.card W.autGroup ∣ Nat.totient n ∧
      numIsomReducedCurves W = Nat.totient n / Nat.card W.autGroup := by
  have : NeZero n := neZero_of_coprime_six hn; rw [← natCard_units_zmod (n := n)]
  exact numIsomReducedCurves_eq (isUnit_dvd_six 2 hn) (isUnit_dvd_six 3 hn) W

private def shortCurveAutSubgroup {R : Type*} [CommRing R] (a b : R) : Subgroup Rˣ where
  carrier := { u : Rˣ | (u : R) ^ 4 * a = a ∧ (u : R) ^ 6 * b = b }
  mul_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, mul_pow] at hu hv ⊢
    exact ⟨by rw [mul_assoc, hv.1, hu.1], by rw [mul_assoc, hv.2, hu.2]⟩
  one_mem' := by simp
  inv_mem' {u} hu := by
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have hinv : (↑u⁻¹ : R) * u = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h4 := congrArg ((↑u⁻¹ : R) ^ 4 * ·) hu.1.symm
    have h6 := congrArg ((↑u⁻¹ : R) ^ 6 * ·) hu.2.symm
    rw [← mul_assoc, ← mul_pow, hinv, one_pow, one_mul] at h4 h6; exact ⟨h4, h6⟩

private def autGroupShortCurveEquiv {R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    (h3 : IsUnit (3 : R)) (a b : R) : (shortCurve a b).autGroup ≃* shortCurveAutSubgroup a b where
  toFun C := ⟨C.1.u, by
    have hC : C.1 • shortCurve a b = shortCurve a b := C.2
    have : (C.1 • shortCurve a b).IsShortNF := by rw [hC]; infer_instance
    rw [variableChange_eq_scaleHom_of_isShortNF h2 h3 (shortCurve a b) C.1,
      VariableChange.scaleHom_smul_shortCurve] at hC
    exact (shortCurveAutSubgroup a b).inv_mem
      ⟨by simpa [shortCurve_a₄] using congrArg WeierstrassCurve.a₄ hC,
       by simpa [shortCurve_a₆] using congrArg WeierstrassCurve.a₆ hC⟩⟩
  invFun u := ⟨VariableChange.scaleHom u.1, by
    have hu := (shortCurveAutSubgroup a b).inv_mem u.2
    change VariableChange.scaleHom u.1 • shortCurve a b = shortCurve a b
    rw [VariableChange.scaleHom_smul_shortCurve, hu.1, hu.2]⟩
  left_inv C := by
    have hC : C.1 • shortCurve a b = shortCurve a b := C.2
    have : (C.1 • shortCurve a b).IsShortNF := by rw [hC]; infer_instance
    exact Subtype.ext (variableChange_eq_scaleHom_of_isShortNF h2 h3 (shortCurve a b) C.1).symm
  right_inv u := Subtype.ext (VariableChange.scaleHom_u u.1)
  map_mul' _ _ := Subtype.ext rfl

private lemma isUnit_or_isUnit_of_shortCurve_isElliptic_zmod_prime_pow {p m : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hm : 1 ≤ m) {a b : ZMod (p ^ m)}
    (hell : (shortCurve a b).IsElliptic) : IsUnit a ∨ IsUnit b := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [shortCurve_isElliptic_iff_isUnit_of_isUnit_two
      (isUnit_dvd_six 2 (coprime_six_prime_pow (m := m) hp hp3)),
    isUnit_zmod_prime_pow_iff_castHom hp hm] at hell
  rw [isUnit_zmod_prime_pow_iff_castHom hp hm a, isUnit_zmod_prime_pow_iff_castHom hp hm b,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  by_contra h; push Not at h; apply hell.ne_zero
  simp only [map_add, map_mul, map_pow, map_ofNat]; rw [h.1, h.2]; ring

private lemma castHom_eq_one_of_mul_eq_self {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {c x : ZMod (p ^ m)} (hx : x ≠ 0) (hcx : c * x = x) :
    ZMod.castHom (dvd_pow_self_pos hm) (ZMod p) c = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_contra hne
  have hu : IsUnit (c - 1) := (isUnit_zmod_prime_pow_iff_castHom hp hm (c - 1)).mpr
    (isUnit_iff_ne_zero.mpr (by rw [map_sub, map_one]; exact sub_ne_zero.mpr hne))
  exact hx (hu.mul_left_eq_zero.mp (by linear_combination hcx))

private lemma sq_eq_one_of_shortCurve_ne_zero_zmod_prime_pow {p m : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hm : 1 ≤ m) {a b : ZMod (p ^ m)} (hell : (shortCurve a b).IsElliptic)
    (ha : a ≠ 0) (hb : b ≠ 0) (u : (ZMod (p ^ m))ˣ) (hu : u ∈ shortCurveAutSubgroup a b) :
    u ^ 2 = 1 := by
  let π := ZMod.castHom (dvd_pow_self_pos hm) (ZMod p); let uv : ZMod (p ^ m) := u
  rcases hu with ⟨hu4, hu6⟩
  have hpi2 : π (uv ^ 2) = 1 := calc
    π (uv ^ 2) = (π uv) ^ 2 * π (uv ^ 4) := by
      rw [map_pow, castHom_eq_one_of_mul_eq_self hp hm ha hu4, mul_one]
    _ = π (uv ^ 6) := by simp only [map_pow]; ring
    _ = 1 := castHom_eq_one_of_mul_eq_self hp hm hb hu6
  have hfin : ∀ c : ZMod (p ^ m), IsUnit (π c) → c * (uv ^ 2 - 1) = 0 → u ^ 2 = 1 :=
    fun c hc hfac => Units.ext (by
      simpa [sub_eq_zero] using ((isUnit_zmod_prime_pow_iff_castHom hp hm c).mpr hc
        ).mul_right_eq_zero.mp hfac)
  have hp6 := coprime_six_of_prime_gt_three hp hp3
  rcases isUnit_or_isUnit_of_shortCurve_isElliptic_zmod_prime_pow hp hp3 hm hell with hau | hbu
  · exact hfin (uv ^ 2 + 1) (by
      rw [map_add, map_one, hpi2, show (1 + 1 : ZMod p) = 2 by norm_num]
      exact isUnit_dvd_six 2 hp6)
      (by rw [show (uv ^ 2 + 1) * (uv ^ 2 - 1) = uv ^ 4 - 1 by ring, sub_eq_zero]
          exact hau.mul_right_cancel (hu4.trans (one_mul a).symm))
  · exact hfin (uv ^ 4 + uv ^ 2 + 1) (by
      rw [show uv ^ 4 = (uv ^ 2) ^ 2 by ring, map_add, map_add, map_one, map_pow, hpi2,
        show (1 ^ 2 + 1 + 1 : ZMod p) = 3 by norm_num]; exact isUnit_dvd_six 3 hp6)
      (by rw [show (uv ^ 4 + uv ^ 2 + 1) * (uv ^ 2 - 1) = uv ^ 6 - 1 by ring, sub_eq_zero]
          exact hbu.mul_right_cancel (hu6.trans (one_mul b).symm))

private lemma natCard_autGroup_shortCurve_eq_gcd_sub_one {p m k : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hm : 1 ≤ m) {a b : ZMod (p ^ m)} (hkdvd : k ∣ 12)
    (hk : shortCurveAutSubgroup a b =
      (powMonoidHom k : (ZMod (p ^ m))ˣ →* (ZMod (p ^ m))ˣ).ker) :
    Nat.card (shortCurve a b).autGroup = (p - 1).gcd k := by
  have hcop := coprime_six_prime_pow (m := m) hp hp3
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : IsCyclic (ZMod (p ^ m))ˣ := ZMod.isCyclic_units_of_prime_pow p hp (by omega) m
  have hcop12 : Nat.Coprime (p ^ (m - 1)) 12 := by
    rw [show (12 : ℕ) = 2 * 6 by decide]; have hp6 := coprime_six_of_prime_gt_three hp hp3
    exact ((hp6.coprime_dvd_right (by decide : 2 ∣ 6)).mul_right hp6).pow_left _
  rw [Nat.card_congr (autGroupShortCurveEquiv (isUnit_dvd_six 2 hcop)
      (isUnit_dvd_six 3 hcop) a b).toEquiv, hk, IsCyclic.card_powMonoidHom_ker,
    natCard_units_zmod, Nat.totient_prime_pow hp hm,
    (hcop12.coprime_dvd_right hkdvd).gcd_mul_left_cancel (p - 1)]

/-- Over `ZMod (p ^ m)` (`p > 3`, `m ≥ 1`), an elliptic curve `shortCurve a b` with
`a ≠ 0` and `b ≠ 0` has `Nat.card (shortCurve a b).autGroup = 2`. -/
theorem natCard_autGroup_shortCurve_ne_zero_zmod_prime_pow {p m : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hm : 1 ≤ m) {a b : ZMod (p ^ m)} (hell : (shortCurve a b).IsElliptic)
    (ha : a ≠ 0) (hb : b ≠ 0) : Nat.card (shortCurve a b).autGroup = 2 := by
  rw [natCard_autGroup_shortCurve_eq_gcd_sub_one hp hp3 hm (by decide : 2 ∣ 12) (by
    ext u; rw [MonoidHom.mem_ker, powMonoidHom_apply]
    refine ⟨sq_eq_one_of_shortCurve_ne_zero_zmod_prime_pow hp hp3 hm hell ha hb u, fun hu2 => ?_⟩
    have hv : (u : ZMod (p ^ m)) ^ 2 = 1 := by simpa using congrArg Units.val hu2
    exact ⟨by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hv, one_pow, one_mul],
           by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hv, one_pow, one_mul]⟩)]
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  exact Nat.gcd_eq_right (by omega)

/-- Over `ZMod (p ^ m)` (`p > 3`, `m ≥ 1`), an elliptic curve `shortCurve 0 b` has
`Nat.card (shortCurve 0 b).autGroup = if p % 3 = 1 then 6 else 2`. -/
theorem natCard_autGroup_shortCurve_zero_left_zmod_prime_pow {p m : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hm : 1 ≤ m) {b : ZMod (p ^ m)} (hell : (shortCurve 0 b).IsElliptic) :
    Nat.card (shortCurve 0 b).autGroup = if p % 3 = 1 then 6 else 2 := by
  have : Fact (1 < p ^ m) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
  have hbu : IsUnit b := (isUnit_or_isUnit_of_shortCurve_isElliptic_zmod_prime_pow
    hp hp3 hm hell).resolve_left not_isUnit_zero
  rw [natCard_autGroup_shortCurve_eq_gcd_sub_one hp hp3 hm (by decide : 6 ∣ 12) (by
    ext u; rw [MonoidHom.mem_ker, powMonoidHom_apply]
    change ((u : ZMod (p ^ m)) ^ 4 * 0 = 0 ∧ (u : ZMod (p ^ m)) ^ 6 * b = b) ↔ u ^ 6 = 1
    simp only [mul_zero, true_and]
    exact ⟨fun h => Units.ext (by simpa using hbu.mul_right_cancel (h.trans (one_mul b).symm)),
      fun h => by rw [show (u : ZMod (p ^ m)) ^ 6 = 1 by simpa using congrArg Units.val h,
        one_mul]⟩)]
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2 : 2 ∣ Nat.gcd (p - 1) 6 := Nat.dvd_gcd (by omega) (by decide)
  have hdvd : Nat.gcd (p - 1) 6 ∣ 6 := Nat.gcd_dvd_right _ _
  have hle : Nat.gcd (p - 1) 6 ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  split_ifs with hmod3
  · exact Nat.gcd_eq_right (by omega)
  · have h3 : ¬ 3 ∣ Nat.gcd (p - 1) 6 := fun h => by
      have := h.trans (Nat.gcd_dvd_left (p - 1) 6); omega
    interval_cases h : Nat.gcd (p - 1) 6 <;> simp_all [Nat.dvd_iff_mod_eq_zero]

/-- Over `ZMod (p ^ m)` (`p > 3`, `m ≥ 1`), an elliptic curve `shortCurve a 0` has
`Nat.card (shortCurve a 0).autGroup = if p % 4 = 1 then 4 else 2`. -/
theorem natCard_autGroup_shortCurve_zero_right_zmod_prime_pow {p m : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hm : 1 ≤ m) {a : ZMod (p ^ m)} (hell : (shortCurve a 0).IsElliptic) :
    Nat.card (shortCurve a 0).autGroup = if p % 4 = 1 then 4 else 2 := by
  have : Fact (1 < p ^ m) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
  have hau : IsUnit a := (isUnit_or_isUnit_of_shortCurve_isElliptic_zmod_prime_pow
    hp hp3 hm hell).resolve_right not_isUnit_zero
  rw [natCard_autGroup_shortCurve_eq_gcd_sub_one hp hp3 hm (by decide : 4 ∣ 12) (by
    ext u; rw [MonoidHom.mem_ker, powMonoidHom_apply]
    change ((u : ZMod (p ^ m)) ^ 4 * a = a ∧ (u : ZMod (p ^ m)) ^ 6 * 0 = 0) ↔ u ^ 4 = 1
    simp only [mul_zero, and_true]
    exact ⟨fun h => Units.ext (by simpa using hau.mul_right_cancel (h.trans (one_mul a).symm)),
      fun h => by rw [show (u : ZMod (p ^ m)) ^ 4 = 1 by simpa using congrArg Units.val h,
        one_mul]⟩)]
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2 : 2 ∣ Nat.gcd (p - 1) 4 := Nat.dvd_gcd (by omega) (by decide)
  have hle : Nat.gcd (p - 1) 4 ≤ 4 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
  split_ifs with hmod4
  · exact Nat.gcd_eq_right (by omega)
  · have h4 : ¬ 4 ∣ Nat.gcd (p - 1) 4 := fun h => by
      have := h.trans (Nat.gcd_dvd_left (p - 1) 4); omega
    interval_cases h : Nat.gcd (p - 1) 4 <;> simp_all [Nat.dvd_iff_mod_eq_zero]

/-- Over `ZMod (p ^ m)` (`p > 3`, `m ≥ 1`), `Nat.card W.autGroup = 2` when `W.a₄ ≠ 0, W.a₆ ≠ 0`. -/
theorem natCard_autGroup_of_a₄_ne_zero_of_a₆_ne_zero_zmod_prime_pow {p m : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hm : 1 ≤ m) (W : WeierstrassCurve (ZMod (p ^ m))) [W.IsShortNF]
    [W.IsElliptic] (ha4 : W.a₄ ≠ 0) (ha6 : W.a₆ ≠ 0) : Nat.card W.autGroup = 2 := by
  simpa [shortCurve_a₄_a₆ W] using natCard_autGroup_shortCurve_ne_zero_zmod_prime_pow
    hp hp3 hm (by rw [shortCurve_a₄_a₆ W]; infer_instance) ha4 ha6

/-- Over `ZMod (p ^ m)` (`p > 3`, `m ≥ 1`), `Nat.card W.autGroup = if p % 3 = 1 then 6 else 2`
when `W.a₄ = 0`. -/
theorem natCard_autGroup_of_a₄_eq_zero_zmod_prime_pow {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hm : 1 ≤ m) (W : WeierstrassCurve (ZMod (p ^ m))) [W.IsShortNF] [W.IsElliptic]
    (ha4 : W.a₄ = 0) : Nat.card W.autGroup = if p % 3 = 1 then 6 else 2 := by
  have : (shortCurve 0 W.a₆).IsElliptic := by rw [← ha4, shortCurve_a₄_a₆ W]; infer_instance
  simpa [← ha4, shortCurve_a₄_a₆ W] using
    natCard_autGroup_shortCurve_zero_left_zmod_prime_pow hp hp3 hm this

/-- Over `ZMod (p ^ m)` (`p > 3`, `m ≥ 1`), `Nat.card W.autGroup = if p % 4 = 1 then 4 else 2`
when `W.a₆ = 0`. -/
theorem natCard_autGroup_of_a₆_eq_zero_zmod_prime_pow {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hm : 1 ≤ m) (W : WeierstrassCurve (ZMod (p ^ m))) [W.IsShortNF] [W.IsElliptic]
    (ha6 : W.a₆ = 0) : Nat.card W.autGroup = if p % 4 = 1 then 4 else 2 := by
  have : (shortCurve W.a₄ 0).IsElliptic := by rw [← ha6, shortCurve_a₄_a₆ W]; infer_instance
  simpa [← ha6, shortCurve_a₄_a₆ W] using
    natCard_autGroup_shortCurve_zero_right_zmod_prime_pow hp hp3 hm this

private noncomputable def autGroupZModEquivPi {n : ℕ} (hn : n ≠ 0)
    (W : WeierstrassCurve (ZMod n)) :
    W.autGroup ≃* ∀ p : n.primeFactors,
      (W.map (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))).autGroup :=
  let R (p : n.primeFactors) := ZMod ((p : ℕ) ^ n.factorization p)
  let π (p : n.primeFactors) : ZMod n →+* R p := ZMod.castHom (Nat.ordProj_dvd n p) (R p)
  let eRing := ZMod.equivPi n hn
  have hπ : ∀ p, (Pi.evalRingHom R p).comp eRing.toRingHom = π p := fun _ => Subsingleton.elim _ _
  have he : eRing.toRingHom.comp eRing.symm.toRingHom = RingHom.id _ :=
    RingHom.ext eRing.apply_symm_apply
  let liftVC (D : ∀ p : n.primeFactors, (W.map (π p)).autGroup) : VariableChange (ZMod n) :=
    (⟨MulEquiv.piUnits.symm (fun p => (D p).1.u), fun p => (D p).1.r,
      fun p => (D p).1.s, fun p => (D p).1.t⟩ : VariableChange (∀ p, R p)).map
      eRing.symm.toRingHom
  have hmap_lift : ∀ D p, (liftVC D).map (π p) = (D p).1 := fun D p => by
    dsimp only [liftVC]
    conv_lhs =>
      rw [← hπ p, ← VariableChange.map_map, VariableChange.map_map (φ := eRing.symm.toRingHom),
        he, VariableChange.map_id]
    ext <;> rfl
  { toFun := fun C p => ⟨C.1.map (π p), by
      rw [MulAction.mem_stabilizer_iff, map_variableChange, MulAction.mem_stabilizer_iff.mp C.2]⟩
    invFun := fun D => ⟨liftVC D, by
      rw [MulAction.mem_stabilizer_iff]
      apply WeierstrassCurve.map_injective (f := eRing.toRingHom) eRing.injective
      have hc : ∀ p, ((liftVC D • W).map eRing.toRingHom).map (Pi.evalRingHom R p) =
          (W.map eRing.toRingHom).map (Pi.evalRingHom R p) := fun p => by
        rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map, hπ p, ← map_variableChange,
          hmap_lift D p]
        exact MulAction.mem_stabilizer_iff.mp (D p).2
      ext p
      exacts [congrArg WeierstrassCurve.a₁ (hc p),
        congrArg WeierstrassCurve.a₂ (hc p),
        congrArg WeierstrassCurve.a₃ (hc p),
        congrArg WeierstrassCurve.a₄ (hc p),
        congrArg WeierstrassCurve.a₆ (hc p)]⟩
    left_inv := fun C => Subtype.ext <|
      VariableChange.map_injective (φ := eRing.toRingHom) eRing.injective <| by
        dsimp only [liftVC]; rw [VariableChange.map_map, he, VariableChange.map_id]
        ext p
        exacts [RingHom.congr_fun (hπ p).symm (C.1.u : ZMod n),
          RingHom.congr_fun (hπ p).symm C.1.r,
          RingHom.congr_fun (hπ p).symm C.1.s,
          RingHom.congr_fun (hπ p).symm C.1.t]
    right_inv := fun D => funext fun p => Subtype.ext (hmap_lift D p)
    map_mul' := fun C₁ C₂ => funext fun p =>
      Subtype.ext (VariableChange.map_mul (π p) C₁.1 C₂.1) }

/-- For nonzero `n` and any Weierstrass curve `W` over `ZMod n`, `Nat.card W.autGroup`
factors as the product of `Nat.card` of the automorphism groups of its prime-power reductions
(Kayal-Saxena Prop. 2.13). -/
theorem card_autGroup_zmod_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0)
    (W : WeierstrassCurve (ZMod n)) :
    Nat.card W.autGroup = ∏ p ∈ n.primeFactors,
      Nat.card (W.map
        (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))).autGroup := by
  rw [Nat.card_congr (autGroupZModEquivPi hn W).toEquiv, Nat.card_pi]
  exact Finset.prod_coe_sort n.primeFactors fun p =>
    Nat.card (W.map
      (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))).autGroup

/-- For `n` coprime to `6` and any reduced elliptic curve `W` over `ZMod n`, the orbit size
`numIsomReducedCurves W` factors as the product of the orbit sizes of its prime-power
reductions. -/
theorem numIsomReducedCurves_zmod_eq_prod_primeFactors {n : ℕ} (hn : Nat.Coprime n 6)
    (W : WeierstrassCurve (ZMod n)) [W.IsShortNF] [W.IsElliptic] :
    numIsomReducedCurves W = ∏ p ∈ n.primeFactors,
      numIsomReducedCurves (W.map
        (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))) := by
  have : NeZero n := neZero_of_coprime_six hn
  have hn0 : n ≠ 0 := NeZero.ne n
  have := finite_variableChange (R := ZMod n)
  have : Finite W.autGroup := Subtype.finite
  have : Nonempty W.autGroup := ⟨1⟩
  have hpos : 0 < Nat.card W.autGroup := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [numIsomReducedCurves_mul_card_autGroup (isUnit_dvd_six 2 hn) (isUnit_dvd_six 3 hn) W,
    natCard_units_zmod, Nat.totient_eq_prod_factorization hn0, Finsupp.prod,
    Nat.support_factorization, card_autGroup_zmod_eq_prod_primeFactors hn0 W,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hfac := hpp.factorization_pos_of_dvd hn0 hdvd
  have hcop : Nat.Coprime (p ^ n.factorization p) 6 := (hn.coprime_dvd_left hdvd).pow_left _
  have : NeZero (p ^ n.factorization p) := neZero_of_coprime_six hcop
  let π := ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))
  have : (W.map π).IsShortNF := by rw [← shortCurve_a₄_a₆ W, map_shortCurve]; infer_instance
  rw [numIsomReducedCurves_mul_card_autGroup (isUnit_dvd_six 2 hcop) (isUnit_dvd_six 3 hcop)
      (W.map π),
    natCard_units_zmod, Nat.totient_prime_pow hpp hfac]

end ZModOrbitsAndAutomorphisms

section ZModClassCount

private lemma natCard_eq_sum_fiber_zmod {n : ℕ} (hn : Nat.Coprime n 6)
    (P : { W : WeierstrassCurve (ZMod n) // W.IsShortNF ∧ W.IsElliptic } → Prop)
    (hP : ∀ W₁ W₂, (reducedSetoid (ZMod n)).r W₁ W₂ → (P W₁ ↔ P W₂))
    [Fintype { c : Quotient (reducedSetoid (ZMod n)) // P c.out }] :
    Nat.card { W // P W } = ∑ c : { c : Quotient (reducedSetoid (ZMod n)) // P c.out },
      Nat.totient n / Nat.card c.1.out.1.autGroup := by
  classical
  have := neZero_of_coprime_six hn; have := finite_weierstrassCurve (R := ZMod n)
  let _ : Fintype { W // P W } := Fintype.ofFinite _
  let f : { W // P W } → { c : Quotient (reducedSetoid (ZMod n)) // P c.out } := fun W =>
    ⟨Quotient.mk _ W.1,
      (hP W.1 (Quotient.mk _ W.1).out (Quotient.exact (Quotient.out_eq _).symm)).mp W.2⟩
  let _ : ∀ c, Fintype { W // f W = c } := fun _ => Fintype.ofFinite _
  have hfib : ∀ c, { W // f W = c } ≃ { W' : WeierstrassCurve (ZMod n) //
      W'.IsShortNF ∧ W'.IsElliptic ∧ ∃ C : VariableChange (ZMod n), C • c.1.out.1 = W' } :=
    fun c => ⟨fun W => ⟨W.1.1.1, W.1.1.2.1, W.1.1.2.2, (reducedSetoid_iff c.1.out W.1.1).mp
        (Quotient.exact ((Quotient.out_eq c.1).trans (congrArg Subtype.val W.2).symm))⟩,
      fun W' => by
        let hq : Quotient.mk (reducedSetoid (ZMod n)) ⟨W'.1, W'.2.1, W'.2.2.1⟩ = c.1 :=
          (Quotient.sound ((reducedSetoid_iff c.1.out _).mpr W'.2.2.2)).symm.trans
            (Quotient.out_eq c.1)
        exact ⟨⟨⟨W'.1, W'.2.1, W'.2.2.1⟩, (hP _ c.1.out (Quotient.exact
          (hq.trans (Quotient.out_eq c.1).symm))).mpr c.2⟩, Subtype.ext hq⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (hfib c), ← numIsomReducedCurves_def]
  let _ := c.1.out.2.1; let _ := c.1.out.2.2; exact (numIsomReducedCurves_zmod_eq hn c.1.out.1).2

/-- Orbit-counting identity over `ZMod n` when `Nat.Coprime n 6`. -/
theorem sum_div_natCard_autGroup_zmod (n : ℕ) (hn : Nat.Coprime n 6)
    [Fintype (Quotient (reducedSetoid (ZMod n)))] :
    ∑ c : Quotient (reducedSetoid (ZMod n)),
        Nat.totient n / Nat.card c.out.1.autGroup = Nat.totient (n ^ 2) := by
  classical
  let _ : Fintype { c : Quotient (reducedSetoid (ZMod n)) // True } := Fintype.ofFinite _
  have hsum := natCard_eq_sum_fiber_zmod hn (fun _ => True) fun _ _ _ => Iff.rfl
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), ← numReducedCurves_def,
    numReducedCurves_zmod_eq_totient_sq hn] at hsum
  exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ => trivial) _ _
    fun _ => rfl).symm.trans hsum.symm

/-- Prime-power specialization of `sum_div_natCard_autGroup_zmod`. -/
theorem sum_div_natCard_autGroup_zmod_prime_pow {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    [Fintype (Quotient (reducedSetoid (ZMod (p ^ m))))] :
    ∑ c : Quotient (reducedSetoid (ZMod (p ^ m))),
        Nat.totient (p ^ m) / Nat.card c.out.1.autGroup = Nat.totient (p ^ (2 * m)) := by
  simpa [← pow_mul, mul_comm m 2] using
    sum_div_natCard_autGroup_zmod (p ^ m) (coprime_six_prime_pow hp hp3)

private lemma a₆_ne_zero_of_isShortNF_of_a₄_eq_zero_zmod_prime_pow {p m : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) (W : WeierstrassCurve (ZMod (p ^ m))) [W.IsShortNF] [W.IsElliptic]
    (ha4 : W.a₄ = 0) : W.a₆ ≠ 0 := fun ha6 => by
  have : Fact (1 < p ^ m) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
  exact W.isUnit_Δ.ne_zero (by rw [Δ_of_isShortNF, ha4, ha6]; ring)

private lemma reducedSetoid_a₄_a₆_iff_zmod {n : ℕ} (hn : Nat.Coprime n 6)
    (W₁ W₂ : { W : WeierstrassCurve (ZMod n) // W.IsShortNF ∧ W.IsElliptic })
    (hr : (reducedSetoid (ZMod n)).r W₁ W₂) :
    (W₁.1.a₄ = 0 ↔ W₂.1.a₄ = 0) ∧ (W₁.1.a₆ = 0 ↔ W₂.1.a₆ = 0) := by
  let _ := W₁.2.1; let _ := W₂.2.1
  rcases (exists_variableChange_iff_exists_scaleHom (isUnit_dvd_six 2 hn)
    (isUnit_dvd_six 3 hn) W₁.1 W₂.1).mp ((reducedSetoid_iff W₁ W₂).mp hr) with ⟨u, hu⟩
  have h4 := congrArg WeierstrassCurve.a₄ hu; have h6 := congrArg WeierstrassCurve.a₆ hu
  rw [← shortCurve_a₄_a₆ W₁.1, VariableChange.scaleHom_smul_shortCurve, shortCurve_a₄] at h4
  rw [← shortCurve_a₄_a₆ W₁.1, VariableChange.scaleHom_smul_shortCurve, shortCurve_a₆] at h6
  exact ⟨by rw [← h4]; exact ((u⁻¹).isUnit.pow 4).mul_right_eq_zero.symm,
         by rw [← h6]; exact ((u⁻¹).isUnit.pow 6).mul_right_eq_zero.symm⟩

private lemma sum_const_natCard {C : Type*} [Fintype C] (g : C → ℕ) {k : ℕ} (hk : ∀ c, g c = k) :
    ∑ c : C, g c = Nat.card C * k := by
  rw [Finset.sum_congr rfl fun c _ => hk c, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

private lemma natCard_classes_of_const_aut_zmod {n : ℕ} (hn : Nat.Coprime n 6)
    (P : { W : WeierstrassCurve (ZMod n) // W.IsShortNF ∧ W.IsElliptic } → Prop)
    (hP : ∀ W₁ W₂, (reducedSetoid (ZMod n)).r W₁ W₂ → (P W₁ ↔ P W₂)) {d k : ℕ} (hd0 : 0 < d)
    (hdd : d ∣ Nat.totient n) (hcard_aut : ∀ W, P W → Nat.card W.1.autGroup = d)
    (hcard_W : Nat.card { W // P W } = k * (Nat.totient n / d)) :
    Nat.card { c : Quotient (reducedSetoid (ZMod n)) // P c.out } = k := by
  classical
  have := neZero_of_coprime_six hn; have := finite_weierstrassCurve (R := ZMod n)
  let _ : Fintype { c : Quotient (reducedSetoid (ZMod n)) // P c.out } := Fintype.ofFinite _
  have hconst := sum_const_natCard (fun c : { c : Quotient (reducedSetoid (ZMod n)) // P c.out } =>
    Nat.totient n / Nat.card c.1.out.1.autGroup) fun c => by rw [hcard_aut c.1.out c.2]
  exact Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd
      (Nat.totient_pos.mpr (NeZero.pos n)) hdd) hd0)
    (((natCard_eq_sum_fiber_zmod hn P hP).trans hconst).symm.trans hcard_W)

private noncomputable def shortCurveZeroA4EquivUnitsZMod {n : ℕ} (hn : Nat.Coprime n 6) :
    (ZMod n)ˣ ≃
      { W : { W : WeierstrassCurve (ZMod n) // W.IsShortNF ∧ W.IsElliptic } // W.1.a₄ = 0 } where
  toFun b := ⟨⟨shortCurve 0 (b : ZMod n), inferInstance, by
    rw [shortCurve_isElliptic_iff_isUnit_of_isUnit_two (isUnit_dvd_six 2 hn)]
    simpa [show (27 : ZMod n) = 3 ^ 3 by norm_num] using
      ((isUnit_dvd_six 3 hn).pow 3).mul (b.isUnit.pow 2)⟩, shortCurve_a₄ _ _⟩
  invFun := fun ⟨⟨W, _, _⟩, ha4⟩ => by
    have hell : (shortCurve 0 W.a₆).IsElliptic := by rwa [← ha4, shortCurve_a₄_a₆ W]
    rw [shortCurve_isElliptic_iff_isUnit_of_isUnit_two (isUnit_dvd_six 2 hn)] at hell
    exact ((isUnit_pow_iff (by decide : 2 ≠ 0)).mp (IsUnit.mul_iff.mp (by simpa using hell)).2).unit
  left_inv b := Units.ext (by simp)
  right_inv := fun ⟨⟨W, _, _⟩, ha4⟩ => by
    ext1; ext1; dsimp only; rw [IsUnit.unit_spec, ← ha4]; exact shortCurve_a₄_a₆ W

private noncomputable def shortCurveZeroA6EquivUnitsZMod {n : ℕ} (hn : Nat.Coprime n 6) :
    (ZMod n)ˣ ≃
      { W : { W : WeierstrassCurve (ZMod n) // W.IsShortNF ∧ W.IsElliptic } // W.1.a₆ = 0 } where
  toFun a := ⟨⟨shortCurve (a : ZMod n) 0, inferInstance, by
    rw [shortCurve_isElliptic_iff_isUnit_of_isUnit_two (isUnit_dvd_six 2 hn)]
    simpa [show (4 : ZMod n) = 2 ^ 2 by norm_num] using
      ((isUnit_dvd_six 2 hn).pow 2).mul (a.isUnit.pow 3)⟩, shortCurve_a₆ _ _⟩
  invFun := fun ⟨⟨W, _, _⟩, ha6⟩ => by
    have hell : (shortCurve W.a₄ 0).IsElliptic := by rwa [← ha6, shortCurve_a₄_a₆ W]
    rw [shortCurve_isElliptic_iff_isUnit_of_isUnit_two (isUnit_dvd_six 2 hn)] at hell
    exact ((isUnit_pow_iff (by decide : 3 ≠ 0)).mp (IsUnit.mul_iff.mp (by simpa using hell)).2).unit
  left_inv a := Units.ext (by simp)
  right_inv := fun ⟨⟨W, _, _⟩, ha6⟩ => by
    ext1; ext1; dsimp only; rw [IsUnit.unit_spec, ← ha6]; exact shortCurve_a₄_a₆ W

private noncomputable def threeWayPartitionEquivZMod {α : Type*} (P Q : α → Prop)
    (hPQ : ∀ x, P x → ¬ Q x) :
    α ≃ { x : α // P x } ⊕ { x : α // Q x } ⊕ { x : α // ¬ P x ∧ ¬ Q x } := by
  classical
  exact ⟨fun x => if hP : P x then Sum.inl ⟨x, hP⟩
      else if hQ : Q x then Sum.inr (Sum.inl ⟨x, hQ⟩) else Sum.inr (Sum.inr ⟨x, hP, hQ⟩),
    fun | Sum.inl x => x.1 | Sum.inr (Sum.inl x) => x.1 | Sum.inr (Sum.inr x) => x.1,
    fun x => by dsimp only; split_ifs <;> rfl,
    fun | Sum.inl ⟨x, hx⟩ => by simp [hx]
        | Sum.inr (Sum.inl ⟨x, hx⟩) => by
            by_cases hP : P x; · exact absurd hx (hPQ x hP)
            · simp [hP, hx]
        | Sum.inr (Sum.inr ⟨x, hx⟩) => by simp [hx.1, hx.2]⟩

private lemma sum_threeWay_zmod {α : Type*} [Fintype α] (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ x, P x → ¬ Q x) (f : α → ℕ) :
    ∑ x : α, f x = (∑ x : { x // P x }, f x.1) +
      ((∑ x : { x // Q x }, f x.1) + ∑ x : { x // ¬ P x ∧ ¬ Q x }, f x.1) := by
  rw [Fintype.sum_equiv (threeWayPartitionEquivZMod P Q hPQ) f
      (Sum.elim (fun x => f x.1) (Sum.elim (fun x => f x.1) (fun x => f x.1))) fun x => by
        dsimp [threeWayPartitionEquivZMod]; split_ifs <;> rfl]
  simp [Fintype.sum_sum_type]

/-- Exact number of reduced isomorphism classes over `ZMod (p ^ m)` (`p > 3`, `m ≥ 1`),
classified by `p % 12`. -/
theorem numReducedClasses_zmod_prime_pow {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : 1 ≤ m) :
    numReducedClasses (ZMod (p ^ m)) = 2 * p ^ m +
      (if p % 12 = 1 then 6 else if p % 12 = 5 then 2 else if p % 12 = 7 then 4 else 0) := by
  classical
  have hcop := coprime_six_prime_pow (m := m) hp hp3
  have := neZero_of_coprime_six hcop; have := finite_weierstrassCurve (R := ZMod (p ^ m))
  have := Quotient.finite (reducedSetoid (ZMod (p ^ m)))
  let C := Quotient (reducedSetoid (ZMod (p ^ m))); let _ := Fintype.ofFinite C
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hpm5 : 5 ≤ p ^ m :=
    le_trans (by omega : 5 ≤ p) (by simpa using Nat.pow_le_pow_right hp.pos hm)
  have h3nd : ¬ 3 ∣ p := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp
    ((coprime_six_of_prime_gt_three hp hp3).coprime_dvd_right (by decide : 3 ∣ 6)).symm
  let d₃ : ℕ := if p % 3 = 1 then 6 else 2; let d₄ : ℕ := if p % 4 = 1 then 4 else 2
  let tot := Nat.totient (p ^ m)
  have htot : tot = p ^ (m - 1) * (p - 1) := Nat.totient_prime_pow hp hm
  have hd₃ : d₃ ∣ tot := by
    rw [htot]; dsimp [d₃]; split_ifs <;> exact dvd_mul_of_dvd_right (by omega) _
  have hd₄ : d₄ ∣ tot := by
    rw [htot]; dsimp [d₄]; split_ifs <;> exact dvd_mul_of_dvd_right (by omega) _
  have hdd2 : 2 ∣ tot := by rw [htot]; exact dvd_mul_of_dvd_right (by omega) _
  let P : C → Prop := fun c => c.out.1.a₄ = 0; let Q : C → Prop := fun c => c.out.1.a₆ = 0
  have hPQ : ∀ c, P c → ¬ Q c := fun c h4 => by
    let _ := c.out.2.1; let _ := c.out.2.2
    exact a₆_ne_zero_of_isShortNF_of_a₄_eq_zero_zmod_prime_pow hp hm c.out.1 h4
  have hA4 : Nat.card { W : { W : WeierstrassCurve (ZMod (p ^ m)) // W.IsShortNF ∧ W.IsElliptic } //
      W.1.a₄ = 0 } = tot := by
    rw [← Nat.card_congr (shortCurveZeroA4EquivUnitsZMod hcop), natCard_units_zmod]
  have hA6 : Nat.card { W : { W : WeierstrassCurve (ZMod (p ^ m)) // W.IsShortNF ∧ W.IsElliptic } //
      W.1.a₆ = 0 } = tot := by
    rw [← Nat.card_congr (shortCurveZeroA6EquivUnitsZMod hcop), natCard_units_zmod]
  have hk1 : Nat.card { c : C // P c } = d₃ := natCard_classes_of_const_aut_zmod hcop
    (fun W => W.1.a₄ = 0) (fun W₁ W₂ hr => (reducedSetoid_a₄_a₆_iff_zmod hcop W₁ W₂ hr).1)
    (by dsimp [d₃]; split_ifs <;> decide) hd₃ (fun W hW => by
      let _ := W.2.1; let _ := W.2.2
      exact natCard_autGroup_of_a₄_eq_zero_zmod_prime_pow hp hp3 hm W.1 hW)
    (by rw [hA4, Nat.mul_div_cancel' hd₃])
  have hk2 : Nat.card { c : C // Q c } = d₄ := natCard_classes_of_const_aut_zmod hcop
    (fun W => W.1.a₆ = 0) (fun W₁ W₂ hr => (reducedSetoid_a₄_a₆_iff_zmod hcop W₁ W₂ hr).2)
    (by dsimp [d₄]; split_ifs <;> decide) hd₄ (fun W hW => by
      let _ := W.2.1; let _ := W.2.2
      exact natCard_autGroup_of_a₆_eq_zero_zmod_prime_pow hp hp3 hm W.1 hW)
    (by rw [hA6, Nat.mul_div_cancel' hd₄])
  let f : C → ℕ := fun c => tot / Nat.card c.out.1.autGroup
  have hsum : tot + (tot + Nat.card { c : C // ¬ P c ∧ ¬ Q c } * (tot / 2)) = p ^ m * tot := by
    calc tot + (tot + Nat.card { c : C // ¬ P c ∧ ¬ Q c } * (tot / 2))
      = (∑ c : { c : C // P c }, f c.1) +
          ((∑ c : { c : C // Q c }, f c.1) + ∑ c : { c : C // ¬ P c ∧ ¬ Q c }, f c.1) := by
          rw [← natCard_eq_sum_fiber_zmod hcop (fun W => W.1.a₄ = 0)
              (fun W₁ W₂ hr => (reducedSetoid_a₄_a₆_iff_zmod hcop W₁ W₂ hr).1), hA4,
            ← natCard_eq_sum_fiber_zmod hcop (fun W => W.1.a₆ = 0)
              (fun W₁ W₂ hr => (reducedSetoid_a₄_a₆_iff_zmod hcop W₁ W₂ hr).2), hA6,
            sum_const_natCard _ fun c => by
              let _ := c.1.out.2.1; let _ := c.1.out.2.2; dsimp only [f]
              rw [natCard_autGroup_of_a₄_ne_zero_of_a₆_ne_zero_zmod_prime_pow
                hp hp3 hm c.1.out.1 c.2.1 c.2.2]]
      _ = ∑ c : C, f c := (sum_threeWay_zmod P Q hPQ f).symm
      _ = p ^ m * tot := by
          rw [sum_div_natCard_autGroup_zmod_prime_pow (m := m) hp hp3,
            Nat.totient_prime_pow hp (by omega : 0 < 2 * m), htot, ← mul_assoc, ← pow_add,
            show m + (m - 1) = 2 * m - 1 by omega]
  have hmul : Nat.card { c : C // ¬ P c ∧ ¬ Q c } * (tot / 2) = (2 * p ^ m - 4) * (tot / 2) := by
    have hsub : Nat.card { c : C // ¬ P c ∧ ¬ Q c } * (tot / 2) = (p ^ m - 2) * tot := by
      have : p ^ m * tot = tot + (tot + (p ^ m - 2) * tot) := by
        zify [show 2 ≤ p ^ m by omega]; ring
      omega
    rw [hsub]; conv_lhs => rw [← Nat.mul_div_cancel' hdd2]
    rw [show (p ^ m - 2) * (2 * (tot / 2)) = (2 * (p ^ m - 2)) * (tot / 2) by ring,
      show 2 * (p ^ m - 2) = 2 * p ^ m - 4 by omega]
  have hpart := Nat.card_congr (threeWayPartitionEquivZMod P Q hPQ)
  rw [Nat.card_sum, Nat.card_sum, ← numReducedClasses_def, hk1, hk2,
    Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd
      (Nat.totient_pos.mpr (NeZero.pos (p ^ m))) hdd2) (by decide)) hmul] at hpart
  rw [hpart]; dsimp [d₃, d₄]
  rcases (by omega : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) with
    h12 | h12 | h12 | h12
  · simp [h12, show p % 3 = 1 by omega, show p % 4 = 1 by omega]; omega
  · simp [h12, show p % 3 = 2 by omega, show p % 4 = 1 by omega]; omega
  · simp [h12, show p % 3 = 1 by omega, show p % 4 = 3 by omega]; omega
  · simp [h12, show p % 3 = 2 by omega, show p % 4 = 3 by omega]; omega

/-- Specialization of `numReducedClasses_zmod_prime_pow` for `p % 12 = 1`. -/
theorem numReducedClasses_zmod_prime_pow_mod_twelve_eq_one {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hm : 1 ≤ m) (h12 : p % 12 = 1) : numReducedClasses (ZMod (p ^ m)) = 2 * p ^ m + 6 := by
  simp [numReducedClasses_zmod_prime_pow hp hp3 hm, h12]

/-- Specialization of `numReducedClasses_zmod_prime_pow` for `p % 12 = 5`. -/
theorem numReducedClasses_zmod_prime_pow_mod_twelve_eq_five {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hm : 1 ≤ m) (h12 : p % 12 = 5) : numReducedClasses (ZMod (p ^ m)) = 2 * p ^ m + 2 := by
  simp [numReducedClasses_zmod_prime_pow hp hp3 hm, h12]

/-- Specialization of `numReducedClasses_zmod_prime_pow` for `p % 12 = 7`. -/
theorem numReducedClasses_zmod_prime_pow_mod_twelve_eq_seven {p m : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hm : 1 ≤ m) (h12 : p % 12 = 7) :
    numReducedClasses (ZMod (p ^ m)) = 2 * p ^ m + 4 := by
  simp [numReducedClasses_zmod_prime_pow hp hp3 hm, h12]

/-- Specialization of `numReducedClasses_zmod_prime_pow` for `p % 12 = 11`. -/
theorem numReducedClasses_zmod_prime_pow_mod_twelve_eq_eleven {p m : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hm : 1 ≤ m) (h12 : p % 12 = 11) :
    numReducedClasses (ZMod (p ^ m)) = 2 * p ^ m := by
  simp [numReducedClasses_zmod_prime_pow hp hp3 hm, h12]

/-- For nonzero squarefree `n`, `numReducedClasses (ZMod n)` factors over `n.primeFactors`. -/
theorem numReducedClasses_zmod_eq_prod_primeFactors_of_squarefree {n : ℕ} (hn0 : n ≠ 0)
    (hsq : Squarefree n) :
    numReducedClasses (ZMod n) = ∏ p ∈ n.primeFactors, numReducedClasses (ZMod p) := by
  rw [numReducedClasses_zmod_eq_prod_primeFactors hn0]
  exact Finset.prod_congr rfl fun p hp => by
    rw [factorization_eq_one_of_squarefree hn0 hsq hp, pow_one]

/-- For odd squarefree `n`, `numReducedClasses (ZMod n)` factors over `n.primeFactors`. -/
theorem numReducedClasses_zmod_eq_prod_primeFactors_of_odd_squarefree {n : ℕ} (hn : Odd n)
    (hsq : Squarefree n) :
    numReducedClasses (ZMod n) = ∏ p ∈ n.primeFactors, numReducedClasses (ZMod p) :=
  numReducedClasses_zmod_eq_prod_primeFactors_of_squarefree hn.pos.ne' hsq

/-- For odd `n`, `numReducedClasses (ZMod n)` factors over `n.primeFactors` prime powers. -/
theorem numReducedClasses_zmod_eq_prod_primeFactors_of_odd {n : ℕ} (hn : Odd n) :
    numReducedClasses (ZMod n) =
      ∏ p ∈ n.primeFactors, numReducedClasses (ZMod (p ^ n.factorization p)) :=
  numReducedClasses_zmod_eq_prod_primeFactors hn.pos.ne'

/-- Explicit product formula for `numReducedClasses (ZMod n)` whenever `Nat.Coprime n 6`. -/
theorem numReducedClasses_zmod_eq_prod_formula {n : ℕ} (hn : Nat.Coprime n 6) :
    numReducedClasses (ZMod n) =
      ∏ p ∈ n.primeFactors, (2 * p ^ n.factorization p +
        if p % 12 = 1 then 6 else if p % 12 = 5 then 2 else if p % 12 = 7 then 4 else 0) := by
  have hn0 : n ≠ 0 := (neZero_of_coprime_six hn).out
  rw [numReducedClasses_zmod_eq_prod_primeFactors hn0]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp; have hdvd := Nat.dvd_of_mem_primeFactors hp
  exact numReducedClasses_zmod_prime_pow hpp
    (gt_three_of_prime_of_coprime_six hpp (hn.coprime_dvd_left hdvd))
    (hpp.factorization_pos_of_dvd hn0 hdvd)

end ZModClassCount

end Papers.arxiv_2310_11768
