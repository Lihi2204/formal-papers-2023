module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipp D. Denissov, Anton A. Klyachko, "The
   centre of a finitely generated strongly verbally closed group is almost always pure",
   arXiv:2308.06837 (v1), https://arxiv.org/abs/2308.06837v1, DOI:
   https://doi.org/10.1093/qmath/haae038. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Papers.arxiv_2308_06837.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.DFinsupp.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Finite
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Transfer
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_06837.FunctionLemma
import Papers.arxiv_2308_06837.MainTheorem

/-!
# Finite-Centre Splitting, Theorem KMO, and Corollary 2

Formalizes the splitting results from Sections 1 and 4 of Denissov–Klyachko
(`arXiv:2308.06837v1`), proved entirely under standard Lean axioms:

1. **Pure subgroup splitting in finite abelian groups**
   (`exists_retraction_of_isPure_finite_commGroup`): every pure subgroup of a finite abelian group
   admits a retraction (is a direct factor), proved via primary decomposition and strong induction
   on `p`-groups.
2. **Theorem KMO** (`theorem_KMO`, `[KMO23]`): the centre of a finite strongly verbally closed
   group is a direct factor, proved via the Function Lemma, verbal closedness in quotient powers,
   and pure subgroup splitting in the abelianization.
3. **Schur's transfer, Schur–Neumann equivalence, and Corollary 2** (`transferPowHom`,
   `finite_commutator_iff_finiteIndex_center`, `corollary2_of_finiteIndex_center`, `corollary2`):
   for a finitely generated strongly verbally closed group with finite commutator subgroup (or,
   equivalently, finite-index centre), the centre is a direct factor.

## Main declarations

* `Papers.arxiv_2308_06837.exists_retraction_of_isPure_finite_commGroup`
* `Papers.arxiv_2308_06837.exists_retraction_of_isAlgebraicallyClosedIn_finite`
* `Papers.arxiv_2308_06837.theorem_KMO`
* `Papers.arxiv_2308_06837.transferPowHom`
* `Papers.arxiv_2308_06837.transferPowHom_apply`
* `Papers.arxiv_2308_06837.finite_commutator_of_finiteIndex_center`
* `Papers.arxiv_2308_06837.finite_commutator_iff_finiteIndex_center`
* `Papers.arxiv_2308_06837.corollary2_of_finiteIndex_center`
* `Papers.arxiv_2308_06837.corollary2`

## Source correspondence

* `SVC-CE-E.TEX` (`arXiv:2308.06837v1`, Sections 1 and 4):
  - Section 1: Theorem KMO (`[KMO23]`), Schur–Neumann equivalence (`[Sch04]`, `[Neu51]`), and
    Corollary 2.
  - Section 4: proof of Corollary 2 via structure of finitely generated abelian groups, Schur's
    transfer homomorphism, the main theorem, direct-factor heredity of strong verbal closedness,
    and Theorem KMO.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06837

open TauCeti.GroupAlgGeom
open scoped IsMulCommutative

universe u

/-! ### 1. Primary Decomposition and Pure Subgroup Splitting in Finite Abelian Groups -/

private def finsetProdHom {G B ι : Type*} [Group G] [CommGroup B] (s : Finset ι)
    (f : ι → G →* B) : G →* B where
  toFun g := ∏ i ∈ s, f i g
  map_one' := by simp
  map_mul' x y := by simp [map_mul, Finset.prod_mul_distrib]

private def primarySubgroup (A : Type*) [CommGroup A] (p : ℕ) : Subgroup A where
  carrier := {a : A | ∃ e : ℕ, a ^ (p ^ e) = 1}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    refine ⟨max e₁ e₂, ?_⟩
    rw [mul_pow]
    obtain ⟨k₁, hk₁⟩ := Nat.pow_dvd_pow p (le_max_left e₁ e₂)
    obtain ⟨k₂, hk₂⟩ := Nat.pow_dvd_pow p (le_max_right e₁ e₂)
    have ha : a ^ (p ^ max e₁ e₂) = 1 := by rw [hk₁, pow_mul, h₁, one_pow]
    have hb : b ^ (p ^ max e₁ e₂) = 1 := by rw [hk₂, pow_mul, h₂, one_pow]
    rw [ha, hb, one_mul]
  inv_mem' := by
    rintro a ⟨e, h⟩
    exact ⟨e, by rw [inv_pow, h, inv_one]⟩

private theorem pow_natCard_eq_one' {G : Type*} [Group G] (a : G) :
    a ^ Nat.card G = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard a)

private theorem pow_ordProj_eq_one_of_mem_primarySubgroup {A : Type*} [CommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) {a : A} (ha : a ∈ primarySubgroup A p) :
    a ^ (p ^ (Nat.card A).factorization p) = 1 := by
  obtain ⟨e, he⟩ := ha
  have hN0 : Nat.card A ≠ 0 := Nat.card_pos.ne'
  have h1 : orderOf a ∣ p ^ e := orderOf_dvd_of_pow_eq_one he
  have h2 : orderOf a ∣ Nat.card A := orderOf_dvd_natCard a
  rw [← Nat.ordProj_mul_ordCompl_eq_self (Nat.card A) p] at h2
  have hcop : Nat.Coprime (orderOf a) (Nat.card A / p ^ (Nat.card A).factorization p) :=
    Nat.Coprime.coprime_dvd_left h1 ((Nat.coprime_ordCompl hp hN0).pow_left e)
  exact orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_right h2)

private noncomputable def primaryProj (A : Type*) [CommGroup A] (p : ℕ)
    (_hp : p.Prime) : A →* primarySubgroup A p :=
  let N := Nat.card A
  let q := p ^ N.factorization p
  let m := N / q
  let u : ℤ := Nat.gcdA m q
  let exp : ℤ := (m : ℤ) * u
  { toFun := fun a ↦ ⟨a ^ exp, ⟨N.factorization p, by
      have hqm : m * q = N := by
        rw [mul_comm]
        exact Nat.ordProj_mul_ordCompl_eq_self N p
      calc
        (a ^ exp) ^ q = a ^ (exp * (q : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
        _ = a ^ ((N : ℕ) * u) := by
            congr 1; dsimp only [exp]; rw [← hqm]; push_cast; ring
        _ = (a ^ N) ^ u := by rw [zpow_mul, zpow_natCast]
        _ = 1 := by rw [pow_natCard_eq_one', one_zpow]⟩⟩
    map_one' := Subtype.ext (one_zpow exp)
    map_mul' := fun a b ↦ Subtype.ext (mul_zpow a b exp) }

private theorem primaryProj_coe {A : Type*} [CommGroup A] (p : ℕ) (hp : p.Prime)
    (a : A) :
    (primaryProj A p hp a : A) =
      a ^ (((Nat.card A / p ^ (Nat.card A).factorization p : ℕ) : ℤ) *
        Nat.gcdA (Nat.card A / p ^ (Nat.card A).factorization p)
          (p ^ (Nat.card A).factorization p)) :=
  rfl

private theorem primaryProj_mem_of_mem {A : Type*} [CommGroup A] (p : ℕ)
    (hp : p.Prime) {B : Subgroup A} {a : A} (ha : a ∈ B) :
    (primaryProj A p hp a : A) ∈ B := by
  rw [primaryProj_coe]
  exact B.zpow_mem ha _

private theorem primaryProj_fix {A : Type*} [CommGroup A] [Finite A] (p : ℕ) (hp : p.Prime)
    (a : primarySubgroup A p) : primaryProj A p hp (a : A) = a := by
  ext
  rw [primaryProj_coe]
  set N := Nat.card A
  set q := p ^ N.factorization p
  set m := N / q
  have hN0 : N ≠ 0 := Nat.card_pos.ne'
  have hcop : Nat.Coprime m q := ((Nat.coprime_ordCompl hp hN0).symm).pow_right _
  have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m q + (q : ℤ) * Nat.gcdB m q := by
    have h := Nat.gcd_eq_gcd_ab m q
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  have hexp : (m : ℤ) * Nat.gcdA m q = 1 + (q : ℤ) * (-Nat.gcdB m q) := by linarith
  have hpow : (a : A) ^ q = 1 := pow_ordProj_eq_one_of_mem_primarySubgroup hp a.2
  rw [hexp, zpow_add, zpow_one, zpow_mul, zpow_natCast, hpow, one_zpow, mul_one]

private theorem primaryProj_eq_one_of_mem_primarySubgroup_ne {A : Type*} [CommGroup A] [Finite A]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a : A}
    (ha : a ∈ primarySubgroup A q) :
    primaryProj A p hp a = 1 := by
  ext
  rw [primaryProj_coe, Subgroup.coe_one]
  set N := Nat.card A
  have hpow : a ^ (q ^ N.factorization q) = 1 :=
    pow_ordProj_eq_one_of_mem_primarySubgroup hq ha
  have hdvdN : q ^ N.factorization q ∣ p ^ N.factorization p * (N / p ^ N.factorization p) :=
    (Nat.ordProj_mul_ordCompl_eq_self N p).symm ▸ Nat.ordProj_dvd N q
  have hcop : Nat.Coprime (q ^ N.factorization q) (p ^ N.factorization p) :=
    ((Nat.coprime_primes hq hp).mpr hpq.symm).pow _ _
  obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left hdvdN
  have hm : a ^ (N / p ^ N.factorization p) = 1 := by rw [hk, pow_mul, hpow, one_pow]
  rw [zpow_mul, zpow_natCast, hm, one_zpow]

private theorem prod_primaryProj_eq_self {A : Type*} [CommGroup A] [Finite A] (a : A) :
    (∏ p ∈ (Nat.card A).primeFactors.attach,
      (primaryProj A p.1 (Nat.prime_of_mem_primeFactors p.2) a : A)) = a := by
  set N := Nat.card A
  have hN0 : N ≠ 0 := Nat.card_pos.ne'
  set c : A := a * (∏ p ∈ N.primeFactors.attach,
    (primaryProj A p.1 (Nat.prime_of_mem_primeFactors p.2) a : A))⁻¹
  suffices hc : c = 1 by exact (mul_inv_eq_one.mp hc).symm
  have hproj_c : ∀ (p : ℕ) (hpMem : p ∈ N.primeFactors),
      primaryProj A p (Nat.prime_of_mem_primeFactors hpMem) c = 1 := by
    intro p hpMem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpMem
    have hprod :
        primaryProj A p hp (∏ q ∈ N.primeFactors.attach,
          (primaryProj A q.1 (Nat.prime_of_mem_primeFactors q.2) a : A)) =
        primaryProj A p hp a := by
      rw [map_prod, Finset.prod_eq_single ⟨p, hpMem⟩]
      · exact primaryProj_fix p hp (primaryProj A p hp a)
      · intro q _ hqp
        have hne : p ≠ q.1 := fun h ↦ hqp (Subtype.ext h.symm)
        exact primaryProj_eq_one_of_mem_primarySubgroup_ne hp
          (Nat.prime_of_mem_primeFactors q.2) hne (primaryProj A q.1 _ a).2
      · intro hnot; exact (hnot (Finset.mem_attach _ ⟨p, hpMem⟩)).elim
    simp only [c, map_mul, map_inv, hprod, mul_inv_cancel]
  have hord_dvd_N : orderOf c ∣ N := orderOf_dvd_natCard c
  have hord_pos : 0 < orderOf c := orderOf_pos c
  by_contra hc1
  have hord_gt1 : 1 < orderOf c := by
    have hne : orderOf c ≠ 1 := mt orderOf_eq_one_iff.mp hc1
    omega
  let p := (orderOf c).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd_ord : p ∣ orderOf c := Nat.minFac_dvd (orderOf c)
  have hpMem : p ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_ord.trans hord_dvd_N, hN0⟩
  have hpc : (primaryProj A p hp c : A) = 1 := congrArg Subtype.val (hproj_c p hpMem)
  rw [primaryProj_coe] at hpc
  set q := p ^ N.factorization p
  set m := N / q
  have hcop : Nat.Coprime m q := ((Nat.coprime_ordCompl hp hN0).symm).pow_right _
  have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m q + (q : ℤ) * Nat.gcdB m q := by
    have h := Nat.gcd_eq_gcd_ab m q
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  have hcm_u : (c ^ m) ^ Nat.gcdA m q = 1 := by rw [← zpow_natCast, ← zpow_mul]; exact hpc
  have hcm_q : (c ^ m) ^ q = 1 := by
    rw [← pow_mul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self N p]
    exact pow_natCard_eq_one' c
  have hcm : c ^ m = 1 := by
    calc
      c ^ m = (c ^ m) ^ (1 : ℤ) := (zpow_one _).symm
      _ = (c ^ m) ^ ((m : ℤ) * Nat.gcdA m q + (q : ℤ) * Nat.gcdB m q) := by rw [← hbez]
      _ = ((c ^ m) ^ Nat.gcdA m q) ^ (m : ℤ) * ((c ^ m) ^ (q : ℕ)) ^ Nat.gcdB m q := by
          rw [zpow_add, mul_comm (m : ℤ), zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      _ = 1 := by rw [hcm_u, hcm_q, one_zpow, one_zpow, one_mul]
  exact Nat.not_dvd_ordCompl hp hN0 (hp_dvd_ord.trans (orderOf_dvd_of_pow_eq_one hcm))

private theorem pow_mod_eq_pow {G : Type*} [Group G] {g : G} {n : ℕ} (hgn : g ^ n = 1) (k : ℕ) :
    g ^ (k % n) = g ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hgn, one_pow, one_mul]

private theorem exists_zpowers_retraction_of_max_order {A : Type*} [CommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hAp : ∀ a : A, ∃ e, a ^ (p ^ e) = 1)
    (B : Subgroup A) (hPure : IsPure B) (hcard : 1 < Nat.card B) :
    ∃ (b : B) (ρ : A →* Subgroup.zpowers (b : A)),
      (b : A) ≠ 1 ∧ ρ (b : A) = ⟨(b : A), Subgroup.mem_zpowers (b : A)⟩ := by
  classical
  have : Fintype B := Fintype.ofFinite B
  obtain ⟨b, _, hbmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset B) (fun x : B ↦ orderOf (x : A))
      Finset.univ_nonempty
  have hb_ne1 : (b : A) ≠ 1 := by
    have hgtF : 1 < Fintype.card B := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hgtF
    have hex : ∃ z : B, z ≠ 1 := by
      by_cases hx1 : x = 1
      · exact ⟨y, fun hy ↦ hxy (hx1.trans hy.symm)⟩
      · exact ⟨x, hx1⟩
    obtain ⟨z, hz⟩ := hex
    have hzA : (z : A) ≠ 1 := fun h ↦ hz (Subtype.ext h)
    have h1 : 1 < orderOf (z : A) := by
      have hpos : 0 < orderOf (z : A) := orderOf_pos (z : A)
      have hne : orderOf (z : A) ≠ 1 := mt orderOf_eq_one_iff.mp hzA
      omega
    have h2 : 1 < orderOf (b : A) := lt_of_lt_of_le h1 (hbmax z (Finset.mem_univ z))
    intro hb1
    rw [hb1, orderOf_one] at h2
    omega
  obtain ⟨eb, heb⟩ := hAp (b : A)
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one heb)
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    rw [hm0', pow_zero] at hm
    exact hb_ne1 (orderOf_eq_one_iff.mp hm)
  have hBpow : ∀ x : B, (x : A) ^ (p ^ m) = 1 := by
    intro x
    obtain ⟨ex, hex⟩ := hAp (x : A)
    obtain ⟨mx, _, hmx⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hex)
    have hle : p ^ mx ≤ p ^ m := by
      rw [← hmx, ← hm]
      exact hbmax x (Finset.mem_univ x)
    have hmx_le : mx ≤ m := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    exact orderOf_dvd_iff_pow_eq_one.mp (hmx ▸ Nat.pow_dvd_pow p hmx_le)
  have hb_pred_ne1 : (b : A) ^ (p ^ (m - 1)) ≠ 1 := by
    apply pow_ne_one_of_lt_orderOf (pow_ne_zero (m - 1) hp.ne_zero)
    rw [hm]
    exact Nat.pow_lt_pow_right hp.one_lt (by omega)
  obtain ⟨ι, hFinι, q, hq, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive A)
  have hex_i : ∃ i : ι,
      ¬ ∃ y : ZMod (q i ^ e i),
        (p ^ m : ℕ) • y = (p ^ (m - 1) : ℕ) • (φ (Additive.ofMul (b : A)) i) := by
    by_contra hall
    push Not at hall
    choose f hf using hall
    let u : DirectSum ι (fun i ↦ ZMod (q i ^ e i)) := DFinsupp.equivFunOnFintype.symm f
    have hu_eq : (p ^ m : ℕ) • u = (p ^ (m - 1) : ℕ) • φ (Additive.ofMul (b : A)) := by
      ext i
      change (p ^ m : ℕ) • u i = (p ^ (m - 1) : ℕ) • (φ (Additive.ofMul (b : A)) i)
      have hui : u i = f i := congrFun (DFinsupp.equivFunOnFintype.apply_symm_apply f) i
      rw [hui, hf i]
    let a : A := Additive.toMul (φ.symm u)
    have ha_pow : a ^ (p ^ m) = (b : A) ^ (p ^ (m - 1)) := by
      apply Additive.ofMul.injective
      apply φ.injective
      simp only [a, ofMul_pow, map_nsmul, ofMul_toMul, φ.apply_symm_apply, hu_eq]
    have ha_zpow : a ^ ((p ^ m : ℕ) : ℤ) = ((b ^ (p ^ (m - 1)) : B) : A) := by
      simpa only [zpow_natCast, Subgroup.coe_pow] using ha_pow
    obtain ⟨b', hb'⟩ := (isPure_iff.mp hPure (p ^ m : ℕ) (b ^ (p ^ (m - 1)))).mp ⟨a, ha_zpow⟩
    have hb'_val : (b' : A) ^ (p ^ m) = (b : A) ^ (p ^ (m - 1)) := by
      simpa only [zpow_natCast, Subgroup.coe_pow] using congrArg Subtype.val hb'
    rw [hBpow b'] at hb'_val
    exact hb_pred_ne1 hb'_val.symm
  obtain ⟨i, hi⟩ := hex_i
  have : NeZero (q i ^ e i) := ⟨pow_ne_zero (e i) (hq i).ne_zero⟩
  set c : ZMod (q i ^ e i) := φ (Additive.ofMul (b : A)) i
  have hqi_eq : q i = p := by
    by_contra hne
    have hcop : Nat.Coprime (p ^ m) (q i ^ e i) :=
      ((Nat.coprime_primes hp (hq i)).mpr (Ne.symm hne)).pow m (e i)
    have hinv : ((p ^ m : ℕ) : ZMod (q i ^ e i)) * ((p ^ m : ℕ) : ZMod (q i ^ e i))⁻¹ = 1 := by
      have h := ZMod.mul_inv_eq_gcd ((p ^ m : ℕ) : ZMod (q i ^ e i))
      have hgcd : Nat.gcd ((p ^ m : ℕ) : ZMod (q i ^ e i)).val (q i ^ e i) = 1 := by
        rw [ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hcop.gcd_eq_one
      rw [hgcd, Nat.cast_one] at h
      exact h
    apply hi
    refine ⟨((p ^ m : ℕ) : ZMod (q i ^ e i))⁻¹ * ((p ^ (m - 1) : ℕ) • c), ?_⟩
    rw [nsmul_eq_mul, ← mul_assoc, hinv, one_mul]
  have hnot_dvd : ¬ p ∣ c.val := by
    rintro ⟨d, hd⟩
    apply hi
    refine ⟨(d : ZMod (q i ^ e i)), ?_⟩
    have hpow_m : p ^ (m - 1) * p = p ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm1]
    rw [nsmul_eq_mul, nsmul_eq_mul, ← ZMod.natCast_zmod_val c, ← Nat.cast_mul, ← Nat.cast_mul,
      hd, ← mul_assoc, hpow_m]
  have hpm_c : (p ^ m : ℕ) • c = 0 := by
    have h0 : (p ^ m : ℕ) • φ (Additive.ofMul (b : A)) = 0 := by
      rw [← map_nsmul, ← ofMul_pow, hBpow b, ofMul_one, map_zero]
    exact DFunLike.congr_fun h0 i
  have hdvd_pm : q i ^ e i ∣ p ^ m * c.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact hpm_c
  have hdvd_pm' : p ^ e i ∣ p ^ m * c.val :=
    (dvd_of_eq (congrArg (· ^ e i) hqi_eq.symm)).trans hdvd_pm
  have hcop_c : Nat.Coprime (p ^ e i) c.val :=
    (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left (e i)
  have hei_le : e i ≤ m :=
    (Nat.pow_le_pow_iff_right hp.one_lt).mp
      (Nat.le_of_dvd (pow_pos hp.pos m) (hcop_c.dvd_of_dvd_mul_right hdvd_pm'))
  have hm_le : m ≤ e i := by
    by_contra hlt
    have hdvd' : q i ^ e i ∣ p ^ (m - 1) := by rw [hqi_eq]; exact Nat.pow_dvd_pow p (by omega)
    have hzero : (p ^ (m - 1) : ℕ) • c = 0 := by
      rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd', zero_mul]
    exact hi ⟨0, by rw [smul_zero, hzero]⟩
  have hN_eq : q i ^ e i = p ^ m := by rw [hqi_eq, le_antisymm hei_le hm_le]
  have hcinv : c⁻¹ * c = 1 := by
    have hcop_pm : Nat.Coprime c.val (p ^ m) :=
      (hp.coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_right m
    have hcopN : Nat.Coprime c.val (q i ^ e i) :=
      Eq.ndrec (motive := fun n ↦ Nat.Coprime c.val n) hcop_pm hN_eq.symm
    rw [mul_comm, ZMod.mul_inv_eq_gcd, hcopN.gcd_eq_one, Nat.cast_one]
  let ψ : A →* Multiplicative (ZMod (q i ^ e i)) :=
    { toFun := fun a ↦ Multiplicative.ofAdd (c⁻¹ * φ (Additive.ofMul a) i)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [ofMul_mul, map_add, DirectSum.add_apply, mul_add, ofAdd_add] }
  have hb_N : (b : A) ^ (q i ^ e i) = 1 := by rw [hN_eq]; exact hBpow b
  have hN_ne1 : q i ^ e i ≠ 1 := by
    rw [hN_eq]
    have hgt : 1 < p ^ m := one_lt_pow₀ hp.one_lt (by omega)
    omega
  let powHom : Multiplicative (ZMod (q i ^ e i)) →* Subgroup.zpowers (b : A) :=
    { toFun := fun x ↦
        ⟨(b : A) ^ (Multiplicative.toAdd x).val, pow_mem (Subgroup.mem_zpowers (b : A)) _⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by
        change (b : A) ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
          (b : A) ^ (Multiplicative.toAdd x).val * (b : A) ^ (Multiplicative.toAdd y).val
        rw [ZMod.val_add, pow_mod_eq_pow hb_N, pow_add]) }
  refine ⟨b, powHom.comp ψ, hb_ne1, Subtype.ext ?_⟩
  change (b : A) ^ (c⁻¹ * c).val = (b : A)
  rw [hcinv, ZMod.val_one'' hN_ne1, pow_one]

private theorem exists_retraction_of_isPure_pGroup {A : Type*} [CommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hAp : ∀ a : A, ∃ e, a ^ (p ^ e) = 1)
    (B : Subgroup A) (hPure : IsPure B) :
    ∃ r : A →* B, ∀ b : B, r (b : A) = b := by
  suffices h : ∀ n : ℕ, ∀ B : Subgroup A, Nat.card B = n → IsPure B →
      ∃ r : A →* B, ∀ b : B, r (b : A) = b from h (Nat.card B) B rfl hPure
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hcard hPure
    have : Fintype B := Fintype.ofFinite B
    by_cases hle : Nat.card B ≤ 1
    · have hleF : Fintype.card B ≤ 1 := by rwa [← Nat.card_eq_fintype_card]
      have hsub : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp hleF
      exact ⟨1, fun b ↦ Subsingleton.elim _ b⟩
    have hgt : 1 < Nat.card B := by omega
    obtain ⟨b, ρ₁, hb_ne1, hρ₁b⟩ :=
      exists_zpowers_retraction_of_max_order hp hAp B hPure hgt
    have hzp_le : Subgroup.zpowers (b : A) ≤ B := Subgroup.zpowers_le.mpr b.2
    have hρ₁_fix : ∀ x : Subgroup.zpowers (b : A), ρ₁ (x : A) = x := by
      intro x
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.2
      apply Subtype.ext
      rw [← hk, map_zpow, hρ₁b, Subgroup.coe_zpow]
    let B₁ : Subgroup A := B ⊓ ρ₁.ker
    have hPure₁ : IsPure B₁ := by
      rw [isPure_iff]
      intro k x
      refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨x', hx'⟩ ↦ ⟨(x' : A), by exact_mod_cast hx'⟩⟩
      obtain ⟨b₀, hb₀⟩ := (isPure_iff.mp hPure k ⟨(x : A), x.2.1⟩).mp ⟨a, ha⟩
      have hb₀_val : (b₀ : A) ^ k = (x : A) := congrArg Subtype.val hb₀
      let c : A := (b₀ : A) * (ρ₁ (b₀ : A) : A)⁻¹
      have hcB : c ∈ B := mul_mem b₀.2 (inv_mem (hzp_le (ρ₁ (b₀ : A)).2))
      have hcKer : c ∈ ρ₁.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hρ₁_fix (ρ₁ (b₀ : A)), mul_inv_cancel]
      refine ⟨⟨c, Subgroup.mem_inf.mpr ⟨hcB, hcKer⟩⟩, Subtype.ext ?_⟩
      change c ^ k = (x : A)
      have hρk : ρ₁ (b₀ : A) ^ k = 1 := by
        rw [← map_zpow, hb₀_val]
        exact MonoidHom.mem_ker.mp x.2.2
      calc
        c ^ k = (b₀ : A) ^ k * ((ρ₁ (b₀ : A) : A) ^ k)⁻¹ := by rw [mul_zpow, inv_zpow]
        _ = (x : A) * ((ρ₁ (b₀ : A) ^ k : Subgroup.zpowers (b : A)) : A)⁻¹ := by
            rw [hb₀_val, Subgroup.coe_zpow]
        _ = (x : A) := by rw [hρk, Subgroup.coe_one, inv_one, mul_one]
    have hcard₁ : Nat.card B₁ < n := by
      have : Fintype B₁ := Fintype.ofFinite B₁
      rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      let incl : B₁ → B := fun x ↦ ⟨(x : A), x.2.1⟩
      have hinj : Function.Injective incl := fun x y hxy ↦
        Subtype.ext (congrArg (fun z : B ↦ (z : A)) hxy)
      have hnotSurj : ¬ Function.Surjective incl := by
        intro hsurj
        obtain ⟨x, hx⟩ := hsurj b
        have hxval : (x : A) = (b : A) := congrArg (fun z : B ↦ (z : A)) hx
        have hker : ρ₁ (b : A) = 1 :=
          (congrArg ρ₁ hxval.symm).trans (MonoidHom.mem_ker.mp x.2.2)
        rw [hρ₁b] at hker
        exact hb_ne1 (congrArg Subtype.val hker)
      exact Fintype.card_lt_of_injective_not_surjective incl hinj hnotSurj
    obtain ⟨r₁, hr₁⟩ := ih (Nat.card B₁) hcard₁ B₁ rfl hPure₁
    let proj : A →* A :=
      { toFun := fun a ↦ a * (ρ₁ a : A)⁻¹
        map_one' := by simp
        map_mul' := fun x y ↦ by
          simp only [map_mul, Subgroup.coe_mul, mul_inv]
          exact mul_mul_mul_comm x y (ρ₁ x : A)⁻¹ (ρ₁ y : A)⁻¹ }
    let f₁ : A →* B := (Subgroup.inclusion hzp_le).comp ρ₁
    let f₂ : A →* B := ((Subgroup.inclusion (inf_le_left : B₁ ≤ B)).comp r₁).comp proj
    refine ⟨f₁ * f₂, fun x ↦ Subtype.ext ?_⟩
    have hproj_mem : proj (x : A) ∈ B₁ := by
      refine Subgroup.mem_inf.mpr ⟨mul_mem x.2 (inv_mem (hzp_le (ρ₁ (x : A)).2)), ?_⟩
      rw [MonoidHom.mem_ker]
      change ρ₁ ((x : A) * (ρ₁ (x : A) : A)⁻¹) = 1
      rw [map_mul, map_inv, hρ₁_fix (ρ₁ (x : A)), mul_inv_cancel]
    have hr₁_eq : (r₁ (proj (x : A)) : A) = proj (x : A) :=
      congrArg Subtype.val (hr₁ ⟨proj (x : A), hproj_mem⟩)
    change (ρ₁ (x : A) : A) * (r₁ (proj (x : A)) : A) = (x : A)
    rw [hr₁_eq]
    change (ρ₁ (x : A) : A) * ((x : A) * (ρ₁ (x : A) : A)⁻¹) = (x : A)
    rw [mul_comm (x : A), ← mul_assoc, mul_inv_cancel, one_mul]

/-- Every pure subgroup of a finite abelian group admits a retraction (is a direct factor). -/
theorem exists_retraction_of_isPure_finite_commGroup {A : Type*} [CommGroup A] [Finite A]
    (B : Subgroup A) (hPure : IsPure B) :
    ∃ r : A →* B, ∀ b : B, r (b : A) = b := by
  classical
  set N := Nat.card A
  have hex : ∀ p : {p : ℕ // p ∈ N.primeFactors},
      ∃ r : primarySubgroup A p.1 →* B.subgroupOf (primarySubgroup A p.1),
        ∀ b : B.subgroupOf (primarySubgroup A p.1), r (b : primarySubgroup A p.1) = b := by
    intro ⟨p, hpMem⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpMem
    have hAp : ∀ x : primarySubgroup A p, ∃ e, x ^ (p ^ e) = 1 := by
      intro x
      obtain ⟨e, he⟩ := x.2
      exact ⟨e, Subtype.ext (by simpa only [Subgroup.coe_pow, Subgroup.coe_one] using he)⟩
    have hPure_p : IsPure (B.subgroupOf (primarySubgroup A p)) := by
      rw [isPure_iff]
      intro n b
      refine ⟨fun ⟨x, hx⟩ ↦ ?_,
        fun ⟨b', hb'⟩ ↦ ⟨(b' : primarySubgroup A p), by exact_mod_cast hb'⟩⟩
      have hxA : ((x : primarySubgroup A p) : A) ^ n = ((b : primarySubgroup A p) : A) := by
        simpa only [Subgroup.coe_zpow] using congrArg Subtype.val hx
      obtain ⟨b₀, hb₀⟩ := (isPure_iff.mp hPure n ⟨((b : primarySubgroup A p) : A), b.2⟩).mp
        ⟨(x : A), hxA⟩
      have hb₀_val : (b₀ : A) ^ n = ((b : primarySubgroup A p) : A) := congrArg Subtype.val hb₀
      refine ⟨⟨primaryProj A p hp (b₀ : A), primaryProj_mem_of_mem p hp b₀.2⟩, Subtype.ext ?_⟩
      change (primaryProj A p hp (b₀ : A)) ^ n = (b : primarySubgroup A p)
      rw [← map_zpow, hb₀_val, primaryProj_fix p hp (b : primarySubgroup A p)]
    exact exists_retraction_of_isPure_pGroup hp hAp (B.subgroupOf (primarySubgroup A p)) hPure_p
  choose rp hrp using hex
  let comp (p : {p : ℕ // p ∈ N.primeFactors}) : A →* B :=
    { toFun := fun a ↦
        ⟨((rp p (primaryProj A p.1 (Nat.prime_of_mem_primeFactors p.2) a) :
            primarySubgroup A p.1) : A),
          (rp p (primaryProj A p.1 (Nat.prime_of_mem_primeFactors p.2) a)).2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp) }
  refine ⟨finsetProdHom N.primeFactors.attach comp, fun b ↦ Subtype.ext ?_⟩
  change B.subtype (∏ p ∈ N.primeFactors.attach, comp p (b : A)) = (b : A)
  rw [map_prod]
  simp only [Subgroup.coe_subtype]
  have hterm : ∀ p ∈ N.primeFactors.attach,
      (comp p (b : A) : A) =
        (primaryProj A p.1 (Nat.prime_of_mem_primeFactors p.2) (b : A) : A) := by
    intro p _
    have hmem : primaryProj A p.1 (Nat.prime_of_mem_primeFactors p.2) (b : A) ∈
        B.subgroupOf (primarySubgroup A p.1) :=
      primaryProj_mem_of_mem p.1 (Nat.prime_of_mem_primeFactors p.2) b.2
    have hfix := hrp p ⟨primaryProj A p.1 (Nat.prime_of_mem_primeFactors p.2) (b : A), hmem⟩
    exact congrArg
      (fun z : B.subgroupOf (primarySubgroup A p.1) ↦ ((z : primarySubgroup A p.1) : A)) hfix
  rw [Finset.prod_congr rfl hterm]
  exact prod_primaryProj_eq_self (b : A)

/-! ### 2. Finite Algebraic Closedness, Commuting Subgroup Bounds, and Theorem KMO -/

/-- Any subgroup that is algebraically closed in a finite overgroup is a retract of that
overgroup. -/
theorem exists_retraction_of_isAlgebraicallyClosedIn_finite {G : Type u} [Group G] [Finite G]
    {D : Subgroup G} (hAC : IsAlgebraicallyClosedIn D) :
    ∃ r : G →* D, ∀ d : D, r (d : G) = d := by
  let mulEqs : Set (GX D G) := Set.range fun p : G × G ↦
    Monoid.Coprod.inr (FreeGroup.of p.1) * Monoid.Coprod.inr (FreeGroup.of p.2) *
      (Monoid.Coprod.inr (FreeGroup.of (p.1 * p.2)))⁻¹
  let fixEqs : Set (GX D G) := Set.range fun d : D ↦
    Monoid.Coprod.inr (FreeGroup.of (d : G)) * (Monoid.Coprod.inl d)⁻¹
  let Eqs : Set (GX D G) := mulEqs ∪ fixEqs
  have hfin : Eqs.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hid : (id : G → G) ∈ V D.subtype Eqs := by
    rw [mem_V]
    rintro s (⟨⟨g₁, g₂⟩, rfl⟩ | ⟨d, rfl⟩) <;> simp
  obtain ⟨u, hu⟩ := (isAlgebraicallyClosedIn_iff.mp hAC) G Eqs hfin ⟨id, hid⟩
  have hmul : ∀ g₁ g₂ : G, u (g₁ * g₂) = u g₁ * u g₂ := by
    intro g₁ g₂
    have heq := mem_V.mp hu _ (Or.inl ⟨(g₁, g₂), rfl⟩)
    simp only [map_mul, map_inv, eval_inr_of] at heq
    exact (mul_inv_eq_one.mp heq).symm
  have hfix : ∀ d : D, u (d : G) = d := by
    intro d
    have heq := mem_V.mp hu _ (Or.inr ⟨d, rfl⟩)
    simp only [map_mul, map_inv, eval_inr_of, eval_inl, MonoidHom.id_apply] at heq
    exact mul_inv_eq_one.mp heq
  refine ⟨{ toFun := u, map_one' := by simpa using hfix 1, map_mul' := hmul }, hfix⟩

private theorem two_pow_card_le_card_quotient_center {H : Type*} [Group H]
    [Finite (H ⧸ Subgroup.center H)] {ι : Type*}
    {K : ι → Subgroup H}
    (hcomm : ∀ i j : ι, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, Commute x y)
    (htop : (⨆ i, K i) = ⊤) (T : Finset ι)
    (hnc : ∀ t ∈ T, ¬ (K t ≤ Subgroup.center H)) :
    2 ^ T.card ≤ Nat.card (H ⧸ Subgroup.center H) := by
  classical
  let mk : H →* H ⧸ Subgroup.center H := QuotientGroup.mk' (Subgroup.center H)
  have hdisj : ∀ t ∈ T, ∀ q : H ⧸ Subgroup.center H,
      q ∈ (K t).map mk → q ∈ (⨆ s ∈ T.erase t, (K s).map mk) → q = 1 := by
    intro t _ q hqt hqrest
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hqt
    have hsup : (⨆ s ∈ T.erase t, (K s).map mk) = (⨆ s ∈ T.erase t, K s).map mk := by
      simp only [Subgroup.map_iSup]
    rw [hsup] at hqrest
    obtain ⟨h', hh', hmk'⟩ := Subgroup.mem_map.mp hqrest
    have hz : h'⁻¹ * h ∈ Subgroup.center H := by
      have hker : h'⁻¹ * h ∈ mk.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hmk', inv_mul_cancel]
      simpa only [mk, QuotientGroup.ker_mk'] using hker
    have hh_eq : h = h' * (h'⁻¹ * h) := by group
    have hle_cent : (⊤ : Subgroup H) ≤ Subgroup.centralizer {h} := by
      rw [← htop]
      refine iSup_le fun i y hy ↦ Subgroup.mem_centralizer_iff.mpr fun u hu ↦ ?_
      rw [Set.mem_singleton_iff.mp hu]
      by_cases hit : i = t
      · subst hit
        have hh'_cent : h' ∈ Subgroup.centralizer {y} := by
          have hsub : (⨆ s ∈ T.erase i, K s) ≤ Subgroup.centralizer {y} :=
            iSup₂_le fun s hs w hw ↦ Subgroup.mem_centralizer_iff.mpr fun v hv ↦ by
              rw [Set.mem_singleton_iff.mp hv]
              exact (hcomm i s (Ne.symm (Finset.ne_of_mem_erase hs)) y hy w hw).eq
          exact hsub hh'
        have hc1 : Commute y h' :=
          Subgroup.mem_centralizer_iff.mp hh'_cent y (Set.mem_singleton y)
        have hc2 : Commute y (h'⁻¹ * h) := Subgroup.mem_center_iff.mp hz y
        rw [hh_eq]
        exact (hc1.mul_right hc2).eq.symm
      · exact (hcomm i t hit y hy h hh).eq.symm
    have hhZ : h ∈ Subgroup.center H := by
      rw [Subgroup.mem_center_iff]
      intro g
      exact (Subgroup.mem_centralizer_iff.mp (hle_cent trivial) h (Set.mem_singleton h)).symm
    have hker : h ∈ mk.ker := by simpa only [mk, QuotientGroup.ker_mk'] using hhZ
    exact MonoidHom.mem_ker.mp hker
  have hex_a : ∀ t : T, ∃ a : H, a ∈ K t.1 ∧ mk a ≠ 1 := by
    intro t
    have hnot : ¬ ∀ x ∈ K t.1, x ∈ Subgroup.center H := hnc t.1 t.2
    push Not at hnot
    obtain ⟨a, haK, haZ⟩ := hnot
    refine ⟨a, haK, fun h1 ↦ haZ ?_⟩
    have hker : a ∈ mk.ker := MonoidHom.mem_ker.mpr h1
    simpa only [mk, QuotientGroup.ker_mk'] using hker
  choose a haK ha_ne1 using hex_a
  let S_gen : Set (H ⧸ Subgroup.center H) := Set.range fun t : T ↦ mk (a t)
  let A_sub : Subgroup (H ⧸ Subgroup.center H) := Subgroup.closure S_gen
  have hS_comm : ∀ x ∈ S_gen, ∀ y ∈ S_gen, x * y = y * x := by
    rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩
    by_cases h12 : t₁ = t₂
    · subst h12; rfl
    · have hne : t₁.1 ≠ t₂.1 := fun h ↦ h12 (Subtype.ext h)
      exact ((hcomm t₁.1 t₂.1 hne (a t₁) (haK t₁) (a t₂) (haK t₂)).map mk).eq
  have hA_le_cent : A_sub ≤ Subgroup.centralizer (A_sub : Set (H ⧸ Subgroup.center H)) := by
    refine (Subgroup.closure_le (Subgroup.centralizer (A_sub : Set (H ⧸ Subgroup.center H)))).mpr
      fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_
    have hy_mem : y ∈ Subgroup.centralizer {x} := by
      have hsub : A_sub ≤ Subgroup.centralizer {x} :=
        (Subgroup.closure_le (Subgroup.centralizer {x})).mpr
          fun z hz ↦ Subgroup.mem_centralizer_iff.mpr fun v hv ↦ by
            rw [Set.mem_singleton_iff.mp hv]
            exact hS_comm x hx z hz
      exact hsub hy
    exact (Subgroup.mem_centralizer_iff.mp hy_mem x (Set.mem_singleton x)).symm
  have : IsMulCommutative A_sub := Subgroup.le_centralizer_iff_isMulCommutative.mp hA_le_cent
  let gen (t : T) : A_sub := ⟨mk (a t), Subgroup.subset_closure ⟨t, rfl⟩⟩
  let Φ : (T → Bool) → H ⧸ Subgroup.center H := fun ε ↦
    A_sub.subtype (∏ t : T, if ε t then gen t else 1)
  have hΦ_inj : Function.Injective Φ := by
    intro ε₁ ε₂ hEq
    funext t₀
    by_contra hne
    have hprod_eq :
        (∏ t : T, if ε₁ t then gen t else 1) = ∏ t : T, if ε₂ t then gen t else 1 :=
      Subtype.ext hEq
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀)] at hprod_eq
    set P₁ : A_sub := ∏ t ∈ Finset.univ.erase t₀, if ε₁ t then gen t else 1
    set P₂ : A_sub := ∏ t ∈ Finset.univ.erase t₀, if ε₂ t then gen t else 1
    have hP_ind : ∀ (s : Finset T) (ε : T → Bool), (∀ t ∈ s, t ≠ t₀) →
        A_sub.subtype (∏ t ∈ s, if ε t then gen t else 1) ∈
          ⨆ u ∈ T.erase t₀.1, (K u).map mk := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ _
        rw [Finset.prod_empty, map_one]
        exact Subgroup.one_mem _
      | insert t s hts ih =>
        intro ε hne_t₀
        rw [Finset.prod_insert hts, map_mul]
        refine mul_mem ?_ (ih ε fun u hu ↦ hne_t₀ u (Finset.mem_insert_of_mem hu))
        by_cases hε : ε t = true
        · simp only [hε, ↓reduceIte, gen, Subgroup.coe_subtype]
          have htne : t.1 ≠ t₀.1 := fun h ↦ hne_t₀ t (Finset.mem_insert_self t s) (Subtype.ext h)
          exact (le_biSup (fun u ↦ (K u).map mk) (Finset.mem_erase.mpr ⟨htne, t.2⟩))
            (Subgroup.mem_map_of_mem mk (haK t))
        · simp [hε]
    have h1 := hP_ind (Finset.univ.erase t₀) ε₁ fun t ht ↦ Finset.ne_of_mem_erase ht
    have h2 := hP_ind (Finset.univ.erase t₀) ε₂ fun t ht ↦ Finset.ne_of_mem_erase ht
    have hgen_mem : mk (a t₀) ∈ (K t₀.1).map mk := Subgroup.mem_map_of_mem mk (haK t₀)
    cases hb1 : ε₁ t₀ <;> cases hb2 : ε₂ t₀
    · exact hne (hb1.trans hb2.symm)
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, one_mul] at hprod_eq
      have hga : mk (a t₀) = (P₁ : H ⧸ Subgroup.center H) * (P₂ : H ⧸ Subgroup.center H)⁻¹ := by
        have hval := congrArg Subtype.val hprod_eq
        change (P₁ : H ⧸ Subgroup.center H) = mk (a t₀) * (P₂ : H ⧸ Subgroup.center H) at hval
        rw [hval, mul_inv_cancel_right]
      exact ha_ne1 t₀ (hdisj t₀.1 t₀.2 (mk (a t₀)) hgen_mem (hga ▸ mul_mem h1 (inv_mem h2)))
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, one_mul] at hprod_eq
      have hga : mk (a t₀) = (P₂ : H ⧸ Subgroup.center H) * (P₁ : H ⧸ Subgroup.center H)⁻¹ := by
        have hval := congrArg Subtype.val hprod_eq
        change mk (a t₀) * (P₁ : H ⧸ Subgroup.center H) = (P₂ : H ⧸ Subgroup.center H) at hval
        rw [← hval, mul_inv_cancel_right]
      exact ha_ne1 t₀ (hdisj t₀.1 t₀.2 (mk (a t₀)) hgen_mem (hga ▸ mul_mem h2 (inv_mem h1)))
    · exact hne (hb1.trans hb2.symm)
  have hle := Nat.card_le_card_of_injective Φ hΦ_inj
  have hcard_bool : Nat.card (T → Bool) = 2 ^ T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rwa [hcard_bool] at hle

private theorem exists_hom_center_fix_of_pow_eq_one {H : Type u} [Group H] [Finite H]
    (hSVC : IsStronglyVerballyClosed H) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (z : Subgroup.center H) (hz : (z : H) ^ (p ^ k) = 1) :
    ∃ φ : H →* Subgroup.center H, φ (z : H) = z := by
  classical
  let n : ℕ := max (Nat.card H) 1
  have hn : 1 ≤ n := le_max_right _ _
  obtain ⟨S, hFinS, _, F, hvan, hcover⟩ := function_lemma hp hk hn
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hpk_ne1 : p ^ k ≠ 1 := by
    have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
    omega
  let hom : Multiplicative F →* (S → H) :=
    { toFun := fun f s ↦ (z : H) ^ ((Multiplicative.toAdd f).1 s).val
      map_one' := by
        funext s
        change (z : H) ^ (0 : ZMod (p ^ k)).val = 1
        simp
      map_mul' := fun f g ↦ by
        funext s
        change (z : H) ^ ((Multiplicative.toAdd f).1 s + (Multiplicative.toAdd g).1 s).val =
          (z : H) ^ ((Multiplicative.toAdd f).1 s).val *
            (z : H) ^ ((Multiplicative.toAdd g).1 s).val
        rw [ZMod.val_add, pow_mod_eq_pow hz, pow_add] }
  let K : Subgroup (S → H) := hom.range
  have hKZ : K ≤ Subgroup.center (S → H) := by
    rintro x ⟨f, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro g
    funext s
    have hzs : (z : H) ^ ((Multiplicative.toAdd f).1 s).val ∈ Subgroup.center H :=
      Subgroup.pow_mem (Subgroup.center H) z.2 _
    exact Subgroup.mem_center_iff.mp hzs (g s)
  have : K.Normal := Subgroup.normal_of_le_center hKZ
  let G : Type u := (S → H) ⧸ K
  have : Finite G := Finite.of_surjective _ (QuotientGroup.mk'_surjective K)
  let ι : H →* G := (QuotientGroup.mk' K).comp (Pi.constMonoidHom S H)
  have hinj : Function.Injective ι := by
    rw [injective_iff_map_eq_one]
    intro h hh
    have hmem : Pi.constMonoidHom S H h ∈ K := by
      have hker : Pi.constMonoidHom S H h ∈ (QuotientGroup.mk' K).ker :=
        MonoidHom.mem_ker.mpr hh
      simpa only [QuotientGroup.ker_mk'] using hker
    obtain ⟨f, hf⟩ := hmem
    obtain ⟨s₀, hs₀⟩ := hvan (Multiplicative.toAdd f).1 (Multiplicative.toAdd f).2
    have hval := congrFun hf s₀
    change (z : H) ^ ((Multiplicative.toAdd f).1 s₀).val = h at hval
    rw [hs₀, ZMod.val_zero, pow_zero] at hval
    exact hval.symm
  have hVC : IsVerballyClosed ι.range := by
    rw [isVerballyClosed_iff]
    intro X w h' ⟨ψ, hψ⟩
    obtain ⟨h, hh⟩ := h'.2
    choose lift hlift_eq using fun x : X ↦ QuotientGroup.mk'_surjective K (ψ (FreeGroup.of x))
    let Ψ : FreeGroup X →* (S → H) := FreeGroup.lift lift
    have hcomp : (QuotientGroup.mk' K).comp Ψ = ψ :=
      FreeGroup.ext_hom _ _ fun x ↦ by
        rw [MonoidHom.comp_apply, show Ψ (FreeGroup.of x) = lift x by simp [Ψ]]
        exact hlift_eq x
    have hmk_eq : QuotientGroup.mk' K (Ψ w) = QuotientGroup.mk' K (Pi.constMonoidHom S H h) := by
      calc
        QuotientGroup.mk' K (Ψ w) = ψ w := DFunLike.congr_fun hcomp w
        _ = (h' : G) := hψ
        _ = ι h := hh.symm
        _ = QuotientGroup.mk' K (Pi.constMonoidHom S H h) := rfl
    have hdiff : Ψ w * (Pi.constMonoidHom S H h)⁻¹ ∈ K := by
      have hker : Ψ w * (Pi.constMonoidHom S H h)⁻¹ ∈ (QuotientGroup.mk' K).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hmk_eq, mul_inv_cancel]
      simpa only [QuotientGroup.ker_mk'] using hker
    obtain ⟨f, hf⟩ := hdiff
    obtain ⟨s₀, hs₀⟩ := hvan (Multiplicative.toAdd f).1 (Multiplicative.toAdd f).2
    have hval := congrFun hf s₀
    change (z : H) ^ ((Multiplicative.toAdd f).1 s₀).val = Ψ w s₀ * h⁻¹ at hval
    rw [hs₀, ZMod.val_zero, pow_zero] at hval
    have hsol : Ψ w s₀ = h := mul_inv_eq_one.mp hval.symm
    let φ₀ : FreeGroup X →* H := (Pi.evalMonoidHom (fun _ : S ↦ H) s₀).comp Ψ
    refine ⟨ι.rangeRestrict.comp φ₀, Subtype.ext ?_⟩
    change ι (Ψ w s₀) = (h' : G)
    rw [hsol, hh]
  have hAC : IsAlgebraicallyClosedIn ι.range :=
    (isStronglyVerballyClosed_iff.mp hSVC) G ι hinj hVC
  obtain ⟨r₀, hr₀⟩ := exists_retraction_of_isAlgebraicallyClosedIn_finite hAC
  let eι : H ≃* ι.range := MulEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), ι.rangeRestrict_surjective⟩
  let r : G →* H := (eι.symm : ι.range →* H).comp r₀
  have hrι : ∀ h : H, r (ι h) = h := by
    intro h
    change eι.symm (r₀ (ι.rangeRestrict h : G)) = h
    rw [hr₀ (ι.rangeRestrict h)]
    exact eι.symm_apply_apply h
  let R : (S → H) →* H := r.comp (QuotientGroup.mk' K)
  have hR_const : ∀ h : H, R (fun _ ↦ h) = h := fun h ↦ hrι h
  have hR_K : ∀ x ∈ K, R x = 1 := by
    intro x hx
    have hmk : QuotientGroup.mk' K x = 1 :=
      MonoidHom.mem_ker.mp (by simpa only [QuotientGroup.ker_mk'] using hx)
    change r (QuotientGroup.mk' K x) = 1
    rw [hmk, map_one]
  let Rs (s : S) : H →* H := R.comp (MonoidHom.mulSingle (fun _ : S ↦ H) s)
  have hRs_comm : ∀ s₁ s₂ : S, s₁ ≠ s₂ → ∀ x ∈ (Rs s₁).range, ∀ y ∈ (Rs s₂).range,
      Commute x y := by
    rintro s₁ s₂ hne _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have hpi : Commute (Pi.mulSingle (M := fun _ : S ↦ H) s₁ a)
        (Pi.mulSingle (M := fun _ : S ↦ H) s₂ b) := by
      change Pi.mulSingle (M := fun _ : S ↦ H) s₁ a * Pi.mulSingle (M := fun _ : S ↦ H) s₂ b =
        Pi.mulSingle (M := fun _ : S ↦ H) s₂ b * Pi.mulSingle (M := fun _ : S ↦ H) s₁ a
      funext s
      by_cases hs1 : s = s₁
      · subst hs1; simp [hne]
      · simp [hs1]
    exact hpi.map R
  have hRs_top : (⨆ s : S, (Rs s).range) = ⊤ := by
    have hfin_mem : ∀ (A : Finset S) (g : S → H), (∀ s ∉ A, g s = 1) →
        R g ∈ ⨆ s : S, (Rs s).range := by
      intro A
      induction A using Finset.induction_on with
      | empty =>
        intro g hg
        have hg1 : g = 1 := funext fun s ↦ hg s (Finset.notMem_empty s)
        rw [hg1, map_one]
        exact Subgroup.one_mem _
      | insert a A ha ih =>
        intro g hg
        let g' : S → H := Function.update g a 1
        have hdecomp : g = Pi.mulSingle (M := fun _ : S ↦ H) a (g a) * g' := by
          funext s
          by_cases hsa : s = a
          · subst hsa; simp [g']
          · simp [g', hsa]
        have hg' : ∀ s ∉ A, g' s = 1 := by
          intro s hsA
          by_cases hsa : s = a
          · subst hsa; simp [g']
          · simp [g', hsa, hg s (by simp [hsa, hsA])]
        rw [hdecomp, map_mul]
        exact mul_mem (le_iSup (fun s ↦ (Rs s).range) a ⟨g a, rfl⟩) (ih g' hg')
    rw [eq_top_iff]
    intro h _
    rw [← hR_const h]
    exact hfin_mem Finset.univ (fun _ ↦ h) (fun s hs ↦ (hs (Finset.mem_univ s)).elim)
  let T : Finset S := Finset.univ.filter (fun s : S ↦ ¬ ((Rs s).range ≤ Subgroup.center H))
  have hT_card : T.card ≤ n := by
    have h1 : 2 ^ T.card ≤ Nat.card (H ⧸ Subgroup.center H) :=
      two_pow_card_le_card_quotient_center hRs_comm hRs_top T
        (fun t ht ↦ (Finset.mem_filter.mp ht).2)
    have h2 : Nat.card (H ⧸ Subgroup.center H) ≤ Nat.card H :=
      Nat.le_of_dvd Nat.card_pos
        (Subgroup.card_dvd_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center H)))
    exact le_trans (Nat.lt_two_pow_self.le.trans (h1.trans h2)) (le_max_left _ _)
  obtain ⟨f, hfF, hfT⟩ := hcover T hT_card
  have hRs_center : ∀ (s : S) {w : H}, w ∈ Subgroup.center H → Rs s w ∈ Subgroup.center H := by
    intro s w hw
    have hle_cent : (⊤ : Subgroup H) ≤ Subgroup.centralizer {Rs s w} := by
      rw [← hRs_top]
      refine iSup_le fun s' y hy ↦ Subgroup.mem_centralizer_iff.mpr ?_
      rintro _ rfl
      by_cases hss' : s' = s
      · subst hss'
        obtain ⟨u, rfl⟩ := hy
        have hc : Commute u w := Subgroup.mem_center_iff.mp hw u
        exact (hc.map (Rs s')).eq.symm
      · exact (hRs_comm s' s hss' y hy (Rs s w) ⟨w, rfl⟩).eq.symm
    rw [Subgroup.mem_center_iff]
    intro g
    exact (Subgroup.mem_centralizer_iff.mp (hle_cent trivial) _ (Set.mem_singleton _)).symm
  have hR_central_prod : ∀ (A : Finset S) (g : S → H), (∀ s ∉ A, g s = 1) →
      (hgZ : ∀ s : S, g s ∈ Subgroup.center H) →
      R g = (Subgroup.center H).subtype
        (∏ s ∈ A, (⟨Rs s (g s), hRs_center s (hgZ s)⟩ : Subgroup.center H)) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro g hg _
      have hg1 : g = 1 := funext fun s ↦ hg s (Finset.notMem_empty s)
      conv_lhs => rw [hg1]
      rw [map_one, Finset.prod_empty, map_one]
    | insert a A ha ih =>
      intro g hg hgZ
      let g' : S → H := Function.update g a 1
      have hdecomp : g = Pi.mulSingle (M := fun _ : S ↦ H) a (g a) * g' := by
        funext s
        by_cases hsa : s = a
        · subst hsa; simp [g']
        · simp [g', hsa]
      have hg' : ∀ s ∉ A, g' s = 1 := by
        intro s hsA
        by_cases hsa : s = a
        · subst hsa; simp [g']
        · simp [g', hsa, hg s (by simp [hsa, hsA])]
      have hg'Z : ∀ s : S, g' s ∈ Subgroup.center H := by
        intro s
        by_cases hsa : s = a
        · subst hsa; simp [g']
        · simp [g', hsa, hgZ s]
      conv_lhs => rw [hdecomp]
      rw [map_mul, ih g' hg' hg'Z, Finset.prod_insert ha, map_mul]
      congr 1
      refine congrArg (Subgroup.center H).subtype
        (Finset.prod_congr rfl fun s hs ↦ Subtype.ext ?_)
      have hsa : s ≠ a := fun h ↦ ha (h ▸ hs)
      simp [g', hsa]
  let cz (s : S) : Subgroup.center H := ⟨Rs s (z : H), hRs_center s z.2⟩
  have hz_prod : z = ∏ s : S, cz s := by
    apply Subtype.ext
    rw [← hR_const (z : H)]
    exact hR_central_prod Finset.univ (fun _ ↦ (z : H))
      (fun s hs ↦ (hs (Finset.mem_univ s)).elim) (fun _ ↦ z.2)
  have h1_prod : (1 : Subgroup.center H) = ∏ s : S, cz s ^ (f s).val := by
    apply Subtype.ext
    have hK_mem : hom (Multiplicative.ofAdd ⟨f, hfF⟩) ∈ K := ⟨Multiplicative.ofAdd ⟨f, hfF⟩, rfl⟩
    rw [Subgroup.coe_one, ← hR_K _ hK_mem]
    have hgZ : ∀ s : S, hom (Multiplicative.ofAdd ⟨f, hfF⟩) s ∈ Subgroup.center H := fun s ↦
      Subgroup.pow_mem (Subgroup.center H) z.2 _
    rw [hR_central_prod Finset.univ (hom (Multiplicative.ofAdd ⟨f, hfF⟩))
      (fun s hs ↦ (hs (Finset.mem_univ s)).elim) hgZ]
    refine congrArg (Subgroup.center H).subtype (Finset.prod_congr rfl fun s _ ↦ Subtype.ext ?_)
    change Rs s ((z : H) ^ (f s).val) = (Rs s (z : H)) ^ (f s).val
    exact map_pow (Rs s) (z : H) (f s).val
  have hz_tc : z = ∏ s ∈ Tᶜ, cz s ^ (1 - ((f s).val : ℤ)) := by
    have hdiv : z = ∏ s : S, cz s ^ (1 - ((f s).val : ℤ)) := by
      calc
        z = z * (1 : Subgroup.center H)⁻¹ := by simp
        _ = (∏ s : S, cz s) * (∏ s : S, cz s ^ (f s).val)⁻¹ := by rw [← hz_prod, ← h1_prod]
        _ = ∏ s : S, (cz s * (cz s ^ (f s).val)⁻¹) := by
            rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        _ = ∏ s : S, cz s ^ (1 - ((f s).val : ℤ)) := by
            refine Finset.prod_congr rfl fun s _ ↦ ?_
            rw [sub_eq_add_neg, zpow_add, zpow_one, zpow_neg, zpow_natCast]
    rw [hdiv, ← Finset.prod_subset (Finset.subset_univ Tᶜ)]
    intro s _ hsNotTc
    have hsT : s ∈ T := by simpa using hsNotTc
    have hfs1 : (f s).val = 1 := by rw [hfT s hsT, ZMod.val_one'' hpk_ne1]
    rw [hfs1, Nat.cast_one, sub_self, zpow_zero]
  have hTc_cent : ∀ s ∈ Tᶜ, (Rs s).range ≤ Subgroup.center H := by
    intro s hs
    have hnotT : s ∉ T := Finset.mem_compl.mp hs
    simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hnotT
  let factor (s : {s : S // s ∈ Tᶜ}) : H →* Subgroup.center H :=
    { toFun := fun h ↦
        (⟨Rs s.1 h, hTc_cent s.1 s.2 ⟨h, rfl⟩⟩ : Subgroup.center H) ^ (1 - ((f s.1).val : ℤ))
      map_one' := by
        have h1 : (⟨Rs s.1 1, hTc_cent s.1 s.2 ⟨1, rfl⟩⟩ : Subgroup.center H) = 1 :=
          Subtype.ext (map_one (Rs s.1))
        rw [h1, one_zpow]
      map_mul' := fun x y ↦ by
        rw [← mul_zpow]
        congr 1
        ext
        exact map_mul (Rs s.1) x y }
  refine ⟨finsetProdHom Tᶜ.attach factor, ?_⟩
  change ∏ s ∈ Tᶜ.attach, factor s (z : H) = z
  conv_rhs => rw [hz_tc, ← Finset.prod_attach Tᶜ (fun s ↦ cz s ^ (1 - ((f s).val : ℤ)))]
  rfl

/-- **Theorem KMO** (`[KMO23]`, Section 1 of `arXiv:2308.06837v1`): the centre of a finite
strongly verbally closed group is a direct factor. -/
theorem theorem_KMO {H : Type u} [Group H] [Finite H] (hSVC : IsStronglyVerballyClosed H) :
    IsDirectFactor (Subgroup.center H) := by
  classical
  rw [isDirectFactor_iff_exists_retraction le_rfl]
  let Z := Subgroup.center H
  set N := Nat.card Z
  have : Finite (Group.Abelianization H) := Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  have hex_p : ∀ p : {p : ℕ // p ∈ N.primeFactors},
      ∃ ρ : H →* primarySubgroup Z p.1,
        ∀ z : primarySubgroup Z p.1, ρ ((z : Z) : H) = z := by
    intro ⟨p, hpMem⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpMem
    have hN0 : N ≠ 0 := Nat.card_pos.ne'
    let k := N.factorization p
    have hk : 1 ≤ k := hp.factorization_pos_of_dvd hN0 (Nat.dvd_of_mem_primeFactors hpMem)
    let Zp := primarySubgroup Z p
    have hfix_elem : ∀ z : Zp, ∃ ψ : H →* Zp, ψ ((z : Z) : H) = z := by
      intro z
      have hzpow : ((z : Z) : H) ^ (p ^ k) = 1 := by
        have hzZ : (z : Z) ^ (p ^ k) = 1 := pow_ordProj_eq_one_of_mem_primarySubgroup hp z.2
        simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg Subtype.val hzZ
      obtain ⟨φ, hφ⟩ := exists_hom_center_fix_of_pow_eq_one hSVC hp hk (z : Z) hzpow
      refine ⟨(primaryProj Z p hp).comp φ, ?_⟩
      change primaryProj Z p hp (φ ((z : Z) : H)) = z
      rw [hφ, primaryProj_fix p hp z]
    let ιp : Zp →* Group.Abelianization H :=
      (Group.Abelianization.of (G := H)).comp (Z.subtype.comp Zp.subtype)
    have hιp_inj : Function.Injective ιp := by
      rw [injective_iff_map_eq_one]
      intro z hz
      obtain ⟨ψ, hψ⟩ := hfix_elem z
      calc
        z = ψ ((z : Z) : H) := hψ.symm
        _ = Group.Abelianization.lift ψ (ιp z) :=
          (Group.Abelianization.lift_apply_of ψ ((z : Z) : H)).symm
        _ = 1 := by rw [hz, map_one]
    have hPure_p : IsPure ιp.range := by
      rw [isPure_iff]
      intro n y
      refine ⟨fun ⟨a, ha⟩ ↦ ?_,
        fun ⟨y', hy'⟩ ↦ ⟨(y' : Group.Abelianization H), by exact_mod_cast hy'⟩⟩
      obtain ⟨z, hz⟩ := y.2
      obtain ⟨ψ, hψ⟩ := hfix_elem z
      let ψbar : Group.Abelianization H →* Zp := Group.Abelianization.lift ψ
      have hψbar_z : ψbar (ιp z) = z := by
        simpa only [ψbar, ιp, MonoidHom.comp_apply, Subgroup.coe_subtype] using
          (Group.Abelianization.lift_apply_of ψ ((z : Z) : H)).trans hψ
      have hroot : (ψbar a) ^ n = z := by rw [← map_zpow, ha, ← hz, hψbar_z]
      refine ⟨⟨ιp (ψbar a), ψbar a, rfl⟩, Subtype.ext ?_⟩
      change (ιp (ψbar a)) ^ n = (y : Group.Abelianization H)
      rw [← map_zpow, hroot, hz]
    obtain ⟨rp, hrp⟩ := exists_retraction_of_isPure_finite_commGroup ιp.range hPure_p
    let ep : Zp ≃* ιp.range := MulEquiv.ofBijective ιp.rangeRestrict
      ⟨fun a b hab ↦ hιp_inj (congrArg Subtype.val hab), ιp.rangeRestrict_surjective⟩
    refine ⟨(ep.symm : ιp.range →* Zp).comp (rp.comp Group.Abelianization.of), fun z ↦ ?_⟩
    change ep.symm (rp (ιp.rangeRestrict z : Group.Abelianization H)) = z
    rw [hrp (ιp.rangeRestrict z)]
    exact ep.symm_apply_apply z
  choose ρp hρp using hex_p
  let comp (p : {p : ℕ // p ∈ N.primeFactors}) : H →* Z :=
    (primarySubgroup Z p.1).subtype.comp (ρp p)
  refine ⟨finsetProdHom N.primeFactors.attach comp, fun z ↦ ?_⟩
  change ∏ p ∈ N.primeFactors.attach, comp p (z : H) = z
  have hkill : ∀ (p q : {r : ℕ // r ∈ N.primeFactors}), p ≠ q →
      ∀ w : primarySubgroup Z q.1, ρp p ((w : Z) : H) = 1 := by
    intro p q hpq w
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hq : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
    set x := ρp p ((w : Z) : H)
    have hxp : x ^ (p.1 ^ N.factorization p.1) = 1 :=
      Subtype.ext (by
        simpa only [Subgroup.coe_pow, Subgroup.coe_one] using
          pow_ordProj_eq_one_of_mem_primarySubgroup hp x.2)
    have hxq : x ^ (q.1 ^ N.factorization q.1) = 1 := by
      have hwq : ((w : Z) : H) ^ (q.1 ^ N.factorization q.1) = 1 := by
        have h := pow_ordProj_eq_one_of_mem_primarySubgroup hq w.2
        simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg Subtype.val h
      rw [← map_pow, hwq, map_one]
    have hcop : Nat.Coprime (p.1 ^ N.factorization p.1) (q.1 ^ N.factorization q.1) :=
      ((Nat.coprime_primes hp hq).mpr hne).pow _ _
    have hord1 : orderOf x = 1 := Nat.eq_one_of_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hxp)
        (orderOf_dvd_of_pow_eq_one hxq))
    exact orderOf_eq_one_iff.mp hord1
  have hcomp_z : ∀ p ∈ N.primeFactors.attach,
      comp p (z : H) = (primaryProj Z p.1 (Nat.prime_of_mem_primeFactors p.2) z : Z) := by
    intro p hpMem
    change ((comp p).comp Z.subtype) z =
      (primaryProj Z p.1 (Nat.prime_of_mem_primeFactors p.2) z : Z)
    conv_lhs => rw [← prod_primaryProj_eq_self z]
    rw [map_prod, Finset.prod_eq_single p]
    · exact congrArg Subtype.val (hρp p (primaryProj Z p.1 (Nat.prime_of_mem_primeFactors p.2) z))
    · intro q _ hqp
      change (ρp p ((primaryProj Z q.1 (Nat.prime_of_mem_primeFactors q.2) z : Z) : H) : Z) = 1
      rw [hkill p q hqp.symm, Subgroup.coe_one]
    · intro hnot; exact (hnot hpMem).elim
  rw [Finset.prod_congr rfl hcomp_z]
  exact prod_primaryProj_eq_self z

/-! ### 3. Schur's Transfer, Schur–Neumann Equivalence, and Corollary 2 -/

private theorem conj_pow_eq_of_mem_le_center {H : Type*} [Group H] {F : Subgroup H}
    (hFZ : F ≤ Subgroup.center H) {g g₀ : H} {k : ℕ} (hk : g₀⁻¹ * g ^ k * g₀ ∈ F) :
    g₀⁻¹ * g ^ k * g₀ = g ^ k := by
  apply mul_right_cancel (b := g₀)
  have hc : g₀ * (g₀⁻¹ * g ^ k * g₀) = (g₀⁻¹ * g ^ k * g₀) * g₀ :=
    Subgroup.mem_center_iff.mp (hFZ hk) g₀
  rw [← hc]
  group

/-- **Schur's transfer homomorphism** (`[Sch04]`, Section 4 of `arXiv:2308.06837v1`): for any
central finite-index subgroup `F ≤ Z(H)`, the map `x ↦ x ^ F.index` is a group homomorphism
`H →* F`. -/
noncomputable def transferPowHom {H : Type*} [Group H] (F : Subgroup H)
    (hFZ : F ≤ Subgroup.center H) [F.FiniteIndex] : H →* F where
  toFun g := ⟨g ^ F.index, MonoidHom.transfer_eq_pow_aux g fun _ _ hk ↦
    conj_pow_eq_of_mem_le_center hFZ hk⟩
  map_one' := Subtype.ext (one_pow F.index)
  map_mul' a b := by
    have : IsMulCommutative F :=
      ⟨⟨fun x y ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hFZ y.2) x.1)⟩⟩
    have heq : ∀ g : H,
        MonoidHom.transfer (MonoidHom.id F) g =
          (⟨g ^ F.index, MonoidHom.transfer_eq_pow_aux g fun _ _ hk ↦
            conj_pow_eq_of_mem_le_center hFZ hk⟩ : F) :=
      fun g ↦ MonoidHom.transfer_eq_pow (MonoidHom.id F) g fun _ _ hk ↦
        conj_pow_eq_of_mem_le_center hFZ hk
    rw [← heq (a * b), ← heq a, ← heq b, map_mul]

/-- Underlying group-element evaluation of Schur's transfer homomorphism `transferPowHom`. -/
@[simp]
theorem transferPowHom_apply {H : Type*} [Group H] (F : Subgroup H)
    (hFZ : F ≤ Subgroup.center H) [F.FiniteIndex] (x : H) :
    (transferPowHom F hFZ x : H) = x ^ F.index := by
  unfold transferPowHom
  rfl

/-- **Schur's theorem** (`[Sch04]`): any group whose centre has finite index has finite
commutator subgroup. -/
theorem finite_commutator_of_finiteIndex_center {H : Type*} [Group H]
    [(Subgroup.center H).FiniteIndex] : Finite (commutator H) := by
  have : Finite (H ⧸ Subgroup.center H) := Subgroup.finite_quotient_of_finiteIndex
  let f : (H ⧸ Subgroup.center H) × (H ⧸ Subgroup.center H) → H :=
    fun p ↦ p.1.out * p.2.out * p.1.out⁻¹ * p.2.out⁻¹
  have hsub : commutatorSet H ⊆ Set.range f := by
    rintro _ ⟨a, b, rfl⟩
    let q₁ : H ⧸ Subgroup.center H := QuotientGroup.mk a
    let q₂ : H ⧸ Subgroup.center H := QuotientGroup.mk b
    refine ⟨(q₁, q₂), ?_⟩
    have hz₁ : q₁.out⁻¹ * a ∈ Subgroup.center H :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact' (Quotient.out_eq q₁))
    have hz₂ : q₂.out⁻¹ * b ∈ Subgroup.center H :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact' (Quotient.out_eq q₂))
    generalize hz₁_eq : q₁.out⁻¹ * a = z₁ at hz₁
    generalize hz₂_eq : q₂.out⁻¹ * b = z₂ at hz₂
    have ha : a = q₁.out * z₁ := by rw [← hz₁_eq]; group
    have hb : b = q₂.out * z₂ := by rw [← hz₂_eq]; group
    have hc1 : z₁ * (q₂.out * z₂) = (q₂.out * z₂) * z₁ :=
      (Subgroup.mem_center_iff.mp hz₁ (q₂.out * z₂)).symm
    have hc2 : z₂ * q₁.out⁻¹ = q₁.out⁻¹ * z₂ := (Subgroup.mem_center_iff.mp hz₂ q₁.out⁻¹).symm
    change q₁.out * q₂.out * q₁.out⁻¹ * q₂.out⁻¹ = a * b * a⁻¹ * b⁻¹
    rw [ha, hb, mul_inv_rev, mul_inv_rev]
    symm
    calc
      q₁.out * z₁ * (q₂.out * z₂) * (z₁⁻¹ * q₁.out⁻¹) * (z₂⁻¹ * q₂.out⁻¹)
        = q₁.out * (z₁ * (q₂.out * z₂)) * z₁⁻¹ * q₁.out⁻¹ * z₂⁻¹ * q₂.out⁻¹ := by group
      _ = q₁.out * ((q₂.out * z₂) * z₁) * z₁⁻¹ * q₁.out⁻¹ * z₂⁻¹ * q₂.out⁻¹ := by rw [hc1]
      _ = q₁.out * q₂.out * (z₂ * q₁.out⁻¹) * z₂⁻¹ * q₂.out⁻¹ := by group
      _ = q₁.out * q₂.out * (q₁.out⁻¹ * z₂) * z₂⁻¹ * q₂.out⁻¹ := by rw [hc2]
      _ = q₁.out * q₂.out * q₁.out⁻¹ * q₂.out⁻¹ := by group
  have : Finite (commutatorSet H) := Finite.Set.subset (Set.range f) hsub
  exact inferInstance

/-- **Schur–Neumann equivalence** (`[Sch04]`, `[Neu51]`, Section 1 of `arXiv:2308.06837v1`):
a finitely generated group has finite commutator subgroup if and only if its centre has finite
index. -/
theorem finite_commutator_iff_finiteIndex_center {H : Type*} [Group H] [Group.FG H] :
    Finite (commutator H) ↔ (Subgroup.center H).FiniteIndex := by
  refine ⟨fun hfin ↦ ?_, fun hfi ↦ finite_commutator_of_finiteIndex_center⟩
  have hsub : commutatorSet H ⊆ (commutator H : Set H) := by
    rw [commutator_eq_closure]
    exact Subgroup.subset_closure
  have : Finite (commutatorSet H) := Finite.Set.subset (commutator H : Set H) hsub
  exact Subgroup.finiteIndex_center

private theorem not_isInfinitelyDecomposable_of_finiteIndex_center {H : Type*} [Group H]
    [(Subgroup.center H).FiniteIndex] : ¬ IsInfinitelyDecomposable H := by
  have : Finite (H ⧸ Subgroup.center H) := Subgroup.finite_quotient_of_finiteIndex
  intro hInf
  let n : ℕ := Nat.card (H ⧸ Subgroup.center H) + 1
  obtain ⟨K, hK, hnc⟩ := (isInfinitelyDecomposable_iff.mp hInf) n (by omega)
  have hle : 2 ^ (Finset.univ : Finset (Fin n)).card ≤ Nat.card (H ⧸ Subgroup.center H) :=
    two_pow_card_le_card_quotient_center (isCommutingSubgroupProduct_iff.mp hK).1
      (isCommutingSubgroupProduct_iff.mp hK).2 Finset.univ (fun i _ ↦ hnc i)
  rw [Finset.card_fin n] at hle
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  omega

/-- **Corollary 2 (finite-index-centre form)** (Sections 1 and 4 of `arXiv:2308.06837v1`):
if the centre of a finitely generated strongly verbally closed group has finite index, then
the centre is a direct factor of the group. -/
theorem corollary2_of_finiteIndex_center {H : Type u} [Group H] [Group.FG H]
    [(Subgroup.center H).FiniteIndex] (hSVC : IsStronglyVerballyClosed H) :
    IsDirectFactor (Subgroup.center H) := by
  classical
  have : Group.FG (Subgroup.center H) := inferInstance
  obtain ⟨ι, j, hFinι, hFinj, p, hp, e, ⟨ψ⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod (Subgroup.center H)
  let A_free := j → Multiplicative ℤ
  let T := (i : ι) → Multiplicative (ZMod (p i ^ e i))
  have : ∀ i : ι, Finite (Multiplicative (ZMod (p i ^ e i))) := fun i ↦ by
    have : NeZero (p i ^ e i) := ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
    exact Finite.of_fintype _
  have : Finite T := inferInstance
  let F_Z : Subgroup (Subgroup.center H) :=
    (MonoidHom.inl A_free T).range.comap (ψ : Subgroup.center H →* A_free × T)
  let F : Subgroup H := F_Z.map (Subgroup.center H).subtype
  have hFZ : F ≤ Subgroup.center H := Subgroup.map_subtype_le F_Z
  have hF_sub : F.subgroupOf (Subgroup.center H) = F_Z := by
    ext z
    simp [F, Subgroup.mem_subgroupOf]
  have hPure_F : IsPure F :=
    IsPure.trans hFZ (hF_sub ▸ isPure_of_mulEquiv_prod_left ψ)
      (main_theorem_simplified hSVC (Or.inr not_isInfinitelyDecomposable_of_finiteIndex_center))
  have hFZ_eq_ker : F_Z = ((MonoidHom.snd A_free T).comp
      (ψ : Subgroup.center H →* A_free × T)).ker := by
    ext z
    simp only [F_Z, Subgroup.mem_comap, MonoidHom.mem_range, MonoidHom.inl_apply,
      MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.coe_snd]
    exact ⟨fun ⟨a, ha⟩ ↦ by rw [← ha], fun h2 ↦ ⟨(ψ z).1, Prod.ext rfl h2.symm⟩⟩
  have hFZ_fi : F_Z.FiniteIndex := by rw [hFZ_eq_ker]; exact Subgroup.finiteIndex_ker _
  have hF_fi : F.FiniteIndex := by
    refine ⟨?_⟩
    rw [show F = F_Z.map (Subgroup.center H).subtype from rfl, Subgroup.index_map_subtype]
    exact mul_ne_zero hFZ_fi.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hF_tf : ∀ {m : ℕ}, m ≠ 0 → ∀ x y : F, x ^ m = y ^ m → x = y := by
    intro m hm x y hxy
    have hx2 : (ψ ⟨(x : H), hFZ x.2⟩).2 = 1 := by
      have : (⟨(x : H), hFZ x.2⟩ : Subgroup.center H) ∈ F_Z := hF_sub ▸ x.2
      rwa [hFZ_eq_ker] at this
    have hy2 : (ψ ⟨(y : H), hFZ y.2⟩).2 = 1 := by
      have : (⟨(y : H), hFZ y.2⟩ : Subgroup.center H) ∈ F_Z := hF_sub ▸ y.2
      rwa [hFZ_eq_ker] at this
    have hpow_Z : (⟨(x : H), hFZ x.2⟩ : Subgroup.center H) ^ m =
        (⟨(y : H), hFZ y.2⟩ : Subgroup.center H) ^ m := by
      apply Subtype.ext
      simpa only [Subgroup.coe_pow] using congrArg Subtype.val hxy
    have hpow_1 : (ψ ⟨(x : H), hFZ x.2⟩).1 ^ m = (ψ ⟨(y : H), hFZ y.2⟩).1 ^ m := by
      have hψ := congrArg ψ hpow_Z
      rw [map_pow, map_pow] at hψ
      exact congrArg Prod.fst hψ
    have h1 : (ψ ⟨(x : H), hFZ x.2⟩).1 = (ψ ⟨(y : H), hFZ y.2⟩).1 := by
      funext k
      have hk' : Multiplicative.toAdd ((ψ ⟨(x : H), hFZ x.2⟩).1 k) * (m : ℤ) =
          Multiplicative.toAdd ((ψ ⟨(y : H), hFZ y.2⟩).1 k) * (m : ℤ) := by
        simpa only [Pi.pow_apply, toAdd_pow, nsmul_eq_mul, mul_comm (m : ℤ)] using
          congrArg Multiplicative.toAdd (congrFun hpow_1 k)
      exact Multiplicative.toAdd.injective (mul_right_cancel₀ (Nat.cast_ne_zero.mpr hm) hk')
    have hZeq : (⟨(x : H), hFZ x.2⟩ : Subgroup.center H) = ⟨(y : H), hFZ y.2⟩ :=
      ψ.injective (Prod.ext h1 (hx2.trans hy2.symm))
    exact Subtype.ext (congrArg (fun z : Subgroup.center H ↦ (z : H)) hZeq)
  let τ : H →* F := transferPowHom F hFZ
  set m : ℕ := F.index
  have hm : m ≠ 0 := hF_fi.index_ne_zero
  have hex_root : ∀ x : H, ∃ y : F, y ^ m = τ x := fun x ↦ by
    obtain ⟨y, hy⟩ := (isPure_iff.mp hPure_F (m : ℤ) (τ x)).mp
      ⟨x, by rw [zpow_natCast, transferPowHom_apply]⟩
    exact ⟨y, by simpa only [zpow_natCast] using hy⟩
  choose ρFun hρFun using hex_root
  have hF_comm : ∀ a b : F, Commute a b := fun a b ↦
    Subtype.ext (Subgroup.mem_center_iff.mp (hFZ b.2) a.1)
  let ρ : H →* F :=
    { toFun := ρFun
      map_one' := hF_tf hm (ρFun 1) 1 (by rw [hρFun 1, map_one, one_pow])
      map_mul' := fun a b ↦ hF_tf hm (ρFun (a * b)) (ρFun a * ρFun b) (by
        rw [hρFun (a * b), map_mul, (hF_comm (ρFun a) (ρFun b)).mul_pow, hρFun a, hρFun b]) }
  have hρ_fix : ∀ y : F, ρ (y : H) = y := fun y ↦
    hF_tf hm (ρ (y : H)) y (by
      change ρFun (y : H) ^ m = y ^ m
      rw [hρFun (y : H)]
      apply Subtype.ext
      rw [transferPowHom_apply, Subgroup.coe_pow])
  have hcomm_FK : ∀ a ∈ F, ∀ b ∈ ρ.ker, Commute a b :=
    fun a ha b _ ↦ (Subgroup.mem_center_iff.mp (hFZ ha) b).symm
  have hinf_FK : F ⊓ ρ.ker = ⊥ := by
    ext x
    simp only [Subgroup.mem_inf, MonoidHom.mem_ker, Subgroup.mem_bot]
    refine ⟨fun ⟨hxF, hρx⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨F.one_mem, map_one ρ⟩⟩
    have hfix := hρ_fix ⟨x, hxF⟩
    rw [hρx] at hfix
    exact congrArg Subtype.val hfix.symm
  have hsup_FK : F ⊔ ρ.ker = ⊤ := by
    ext x
    simp only [Subgroup.mem_top, iff_true]
    have hdecomp : x = (ρ x : H) * ((ρ x : H)⁻¹ * x) := by group
    rw [hdecomp]
    refine Subgroup.mul_mem_sup (ρ x).2 ?_
    rw [MonoidHom.mem_ker, map_mul, map_inv, hρ_fix (ρ x), inv_mul_cancel]
  let eH : H ≃* F × ρ.ker := mulEquivProdOfDirectFactor hcomm_FK hinf_FK hsup_FK
  have hSVC_ker : IsStronglyVerballyClosed ρ.ker := hSVC.of_mulEquiv_prod_right eH
  have : Finite ρ.ker := by
    have : Finite (H ⧸ F) := Subgroup.finite_quotient_of_finiteIndex
    let qmap : ρ.ker → H ⧸ F := fun x ↦ QuotientGroup.mk (x : H)
    have hqinj : Function.Injective qmap := by
      intro x y hxy
      have hbot : (x : H)⁻¹ * (y : H) ∈ F ⊓ ρ.ker :=
        Subgroup.mem_inf.mpr ⟨QuotientGroup.eq.mp hxy, mul_mem (inv_mem x.2) y.2⟩
      rw [hinf_FK, Subgroup.mem_bot] at hbot
      exact Subtype.ext (inv_mul_eq_one.mp hbot)
    exact Finite.of_injective qmap hqinj
  obtain ⟨r₁, hr₁⟩ := (isDirectFactor_iff_exists_retraction le_rfl).mp (theorem_KMO hSVC_ker)
  have hZker_le : ∀ z : Subgroup.center ρ.ker, ((z : ρ.ker) : H) ∈ Subgroup.center H := by
    intro z
    rw [Subgroup.mem_center_iff]
    intro h
    have hh : h = ((eH h).1 : H) * ((eH h).2 : H) := by
      simpa only [eH, mulEquivProdOfDirectFactor_symm_apply] using (eH.symm_apply_apply h).symm
    have hc1 : Commute ((eH h).1 : H) ((z : ρ.ker) : H) :=
      (Subgroup.mem_center_iff.mp (hFZ (eH h).1.2) ((z : ρ.ker) : H)).symm
    have hc2 : Commute ((eH h).2 : H) ((z : ρ.ker) : H) :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 (eH h).2)
    rw [hh]
    exact (hc1.mul_left hc2).eq
  have hZ_snd : ∀ z : Subgroup.center H, (eH (z : H)).2 ∈ Subgroup.center ρ.ker := by
    intro z
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    have hz_eq : (z : H) = ((eH (z : H)).1 : H) * ((eH (z : H)).2 : H) := by
      simpa only [eH, mulEquivProdOfDirectFactor_symm_apply] using
        (eH.symm_apply_apply (z : H)).symm
    have hb_eq : ((eH (z : H)).2 : H) = ((eH (z : H)).1 : H)⁻¹ * (z : H) :=
      eq_inv_mul_of_mul_eq hz_eq.symm
    have hc1 : Commute (y : H) ((eH (z : H)).1 : H)⁻¹ :=
      Subgroup.mem_center_iff.mp (inv_mem (hFZ (eH (z : H)).1.2)) (y : H)
    have hc2 : Commute (y : H) (z : H) := Subgroup.mem_center_iff.mp z.2 (y : H)
    change (y : H) * ((eH (z : H)).2 : H) = ((eH (z : H)).2 : H) * (y : H)
    rw [hb_eq]
    exact (hc1.mul_right hc2).eq
  rw [isDirectFactor_iff_exists_retraction le_rfl]
  let part1 : H →* Subgroup.center H :=
    (Subgroup.inclusion hFZ).comp ((MonoidHom.fst F ρ.ker).comp (eH : H →* F × ρ.ker))
  let inclZ : Subgroup.center ρ.ker →* Subgroup.center H :=
    { toFun := fun z ↦ ⟨((z : ρ.ker) : H), hZker_le z⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  let part2 : H →* Subgroup.center H :=
    inclZ.comp (r₁.comp ((MonoidHom.snd F ρ.ker).comp (eH : H →* F × ρ.ker)))
  refine ⟨part1 * part2, fun z ↦ Subtype.ext ?_⟩
  change ((eH (z : H)).1 : H) * ((r₁ (eH (z : H)).2 : ρ.ker) : H) = (z : H)
  have hfix : (r₁ (eH (z : H)).2 : ρ.ker) = (eH (z : H)).2 :=
    congrArg Subtype.val (hr₁ ⟨(eH (z : H)).2, hZ_snd z⟩)
  rw [hfix]
  simpa only [eH, mulEquivProdOfDirectFactor_symm_apply] using eH.symm_apply_apply (z : H)

/-- **Corollary 2** (Section 1 of `arXiv:2308.06837v1`): if the commutator subgroup of a finitely
generated strongly verbally closed group is finite, then its centre is a direct factor. -/
theorem corollary2 {H : Type u} [Group H] [Group.FG H] [Finite (commutator H)]
    (hSVC : IsStronglyVerballyClosed H) :
    IsDirectFactor (Subgroup.center H) := by
  have : (Subgroup.center H).FiniteIndex :=
    (finite_commutator_iff_finiteIndex_center (H := H)).mp inferInstance
  exact corollary2_of_finiteIndex_center hSVC

end Papers.arxiv_2308_06837
