module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randhir Singh, S. C. Patekar, "On the Clean
   Graph of a Ring", arXiv:2301.09433, https://arxiv.org/abs/2301.09433v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2301_09433.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Chinese Remainder Decomposition and Idempotents in $\mathbb{Z}_n$

This module formalizes the Chinese Remainder Theorem ring decomposition of $\mathbb{Z}_n$ over
its prime-power factors and Proposition 2.1 (, Hewitt & Zuckerman, 1960) of
Randhir Singh and S. C. Patekar, *On the Clean Graph of a Ring* (`arXiv:2301.09433`), counting
idempotents, nonzero idempotents, and orthogonal nonzero idempotent pairs in $\mathbb{Z}_n$.

## Main declarations

- `Papers.arxiv_2301_09433.zmodEquivPiPrimeFactors`: Chinese Remainder Theorem ring
  isomorphism $\mathbb{Z}_n \simeq+* \prod_{p \mid n} \mathbb{Z}_{p^{v_p(n)}}$ for $n \neq 0$.
- `Papers.arxiv_2301_09433.card_idempotentSub_zmod`,
  `Papers.arxiv_2301_09433.card_nonzeroIdempotent_zmod`: Proposition 2.1,
  showing $|Id(\mathbb{Z}_n)| = 2^k$ and $|Id(\mathbb{Z}_n)^*| = 2^k - 1$ where $k$ is the
  number of distinct prime factors of $n \ge 1$.
- `Papers.arxiv_2301_09433.card_orthogonal_nonzeroIdempotent_pairs`: exact count
  $3^k - 2^{k+1} + 1$ of ordered pairs $(e, f) \in Id(\mathbb{Z}_n)^* \times Id(\mathbb{Z}_n)^*$
  with $ef = 0$.

## Source correspondence

- `main.tex`: Proposition 2.1.
-/

public section

namespace Papers.arxiv_2301_09433

open scoped CleanGraph

section ChineseRemainderPrimeFactors

/-- Ring equivalence splitting off one element `a ∉ s` from a finite product over `cons a s ha`. -/
def piConsRingEquiv {ι : Type*} [DecidableEq ι] (R : ι → Type*) [∀ i, Ring (R i)]
    (a : ι) (s : Finset ι) (ha : a ∉ s) :
    (∀ i : Finset.cons a s ha, R i.1) ≃+* R a × (∀ i : s, R i.1) where
  toFun f := (f ⟨a, Finset.mem_cons_self a s⟩, fun i ↦ f ⟨i.1, Finset.mem_cons_of_mem i.2⟩)
  invFun p i :=
    if h : i.1 = a then cast (congrArg R h.symm) p.1
    else p.2 ⟨i.1, (Finset.mem_cons.mp i.2).resolve_left h⟩
  left_inv f := by
    ext ⟨i, hi⟩
    by_cases h : i = a
    · subst h
      simp
    · simp [h]
  right_inv p := by
    ext
    · simp
    · simp [ne_of_mem_of_not_mem _ ha]
  map_mul' f g := by ext <;> rfl
  map_add' f g := by ext <;> rfl

/-- Chinese Remainder Theorem ring isomorphism for any `Finset` of pairwise coprime moduli. -/
noncomputable def zmodPiEquivOfPairwiseCoprime (s : Finset ℕ) (m : ℕ → ℕ)
    (hcop : (s : Set ℕ).Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))) :
    ZMod (∏ i ∈ s, m i) ≃+* ∀ i : s, ZMod (m i.1) := by
  classical
  suffices hne : Nonempty (ZMod (∏ i ∈ s, m i) ≃+* ∀ i : s, ZMod (m i.1)) from Classical.choice hne
  revert hcop
  induction s using Finset.cons_induction with
  | empty =>
    intro _
    rw [Finset.prod_empty]
    exact ⟨
      { toFun := fun _ i ↦ False.elim (Finset.notMem_empty i.1 i.2)
        invFun := fun _ ↦ 0
        left_inv := fun x ↦ Subsingleton.elim _ _
        right_inv := fun f ↦ by ext i; exact False.elim (Finset.notMem_empty i.1 i.2)
        map_mul' := fun _ _ ↦ by ext i; exact False.elim (Finset.notMem_empty i.1 i.2)
        map_add' := fun _ _ ↦ by ext i; exact False.elim (Finset.notMem_empty i.1 i.2) }⟩
  | cons a s ha ih =>
    intro hcop_cons
    rw [Finset.prod_cons]
    have hcop_a : Nat.Coprime (m a) (∏ i ∈ s, m i) := by
      have hall : ∀ i ∈ s, Nat.Coprime (m a) (m i) := fun i hi ↦
        hcop_cons (Finset.mem_coe.mpr (Finset.mem_cons_self a s))
          (Finset.mem_coe.mpr (Finset.mem_cons_of_mem hi)) (ne_of_mem_of_not_mem hi ha).symm
      clear hcop_cons ih ha
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty]
        exact Nat.coprime_one_right _
      | insert b s hb ihs =>
        rw [Finset.prod_insert hb]
        exact Nat.Coprime.mul_right (hall b (Finset.mem_insert_self b s))
          (ihs fun i hi ↦ hall i (Finset.mem_insert_of_mem hi))
    have hcop_s : (s : Set ℕ).Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)) :=
      hcop_cons.mono (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_cons_of_mem hx))
    obtain ⟨ih_eqv⟩ := ih hcop_s
    exact ⟨((ZMod.chineseRemainder hcop_a).trans
      (RingEquiv.prodCongr (RingEquiv.refl (ZMod (m a))) ih_eqv)).trans
      (piConsRingEquiv (fun i ↦ ZMod (m i)) a s ha).symm⟩

/-- Chinese Remainder Theorem decomposition
$\mathbb{Z}_n \simeq+* \prod_{p \in n.\mathrm{primeFactors}} \mathbb{Z}_{p^{v_p(n)}}$
for every $n \neq 0$. -/
noncomputable def zmodEquivPiPrimeFactors {n : ℕ} (hn : n ≠ 0) :
    ZMod n ≃+* ∀ p : n.primeFactors, ZMod (p.1 ^ n.factorization p.1) := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn
  have hcop : (n.primeFactors : Set ℕ).Pairwise
      (fun p q ↦ Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q)) := by
    intro p hp q hq hpq
    have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp)
    have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hq)
    exact ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
  exact (ZMod.ringEquivCongr hprod.symm).trans
    (zmodPiEquivOfPairwiseCoprime n.primeFactors (fun p ↦ p ^ n.factorization p) hcop)

end ChineseRemainderPrimeFactors

section IdempotentsInZMod

/-- In $\mathbb{Z}_{p^a}$ ($p$ prime, $a \ge 1$), the only idempotents are $0$ and $1$. -/
lemma isIdempotentElem_zmod_primePow_iff {p a : ℕ} (hp : p.Prime) (_ha : 1 ≤ a)
    (e : ZMod (p ^ a)) : IsIdempotentElem e ↔ e = 0 ∨ e = 1 := by
  refine ⟨fun he ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp [IsIdempotentElem]⟩
  have hne0 : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
  have _ : NeZero (p ^ a) := ⟨hne0⟩
  by_cases he0 : e = 0
  · exact Or.inl he0
  · right
    let x : ℕ := e.val
    have hx_cast : (x : ZMod (p ^ a)) = e := ZMod.natCast_zmod_val e
    have hx_pos : 1 ≤ x := by
      by_contra hx0
      have hx0' : x = 0 := by omega
      exact he0 (by rw [← hx_cast, hx0', Nat.cast_zero])
    have hdvd_nat : p ^ a ∣ x * (x - 1) := by
      have hdvd_int : ((p ^ a : ℕ) : ℤ) ∣ (x : ℤ) * ((x : ℤ) - 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hx_cast, mul_sub, mul_one, he.eq, sub_self]
      have hcast_eq : ((x * (x - 1) : ℕ) : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hx_pos, Nat.cast_one]
      exact Int.ofNat_dvd.mp (hcast_eq ▸ hdvd_int)
    have hnot_p_dvd_x : ¬ p ∣ x := by
      intro hpx
      have hpow_cop : Nat.Coprime (p ^ a) (x - 1) := by
        refine Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr fun hpx1 ↦ ?_)
        have h1 : p ∣ x - (x - 1) := Nat.dvd_sub hpx hpx1
        have hdiff : x - (x - 1) = 1 := by omega
        rw [hdiff] at h1
        exact hp.not_dvd_one h1
      have hdvd0 : p ^ a ∣ x := hpow_cop.dvd_of_dvd_mul_right hdvd_nat
      exact he0 (by rw [← hx_cast]; exact (ZMod.natCast_eq_zero_iff x (p ^ a)).mpr hdvd0)
    have hpow_cop : Nat.Coprime (p ^ a) x :=
      Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hnot_p_dvd_x)
    have hdvd1 : p ^ a ∣ x - 1 := hpow_cop.dvd_of_dvd_mul_left hdvd_nat
    have hzero : ((x - 1 : ℕ) : ZMod (p ^ a)) = 0 :=
      (ZMod.natCast_eq_zero_iff (x - 1) (p ^ a)).mpr hdvd1
    rw [Nat.cast_sub hx_pos, hx_cast, Nat.cast_one] at hzero
    exact sub_eq_zero.mp hzero

/-- Equivalence `IdempotentSub (ZMod (p ^ a)) ≃ Bool` for $p$ prime and $a \ge 1$. -/
def idempotentSubPrimePowEquivBool {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    IdempotentSub (ZMod (p ^ a)) ≃ Bool where
  toFun e := decide (e.1 = 1)
  invFun b := cond b ⟨1, IsIdempotentElem.one⟩ ⟨0, IsIdempotentElem.zero⟩
  left_inv e := by
    have hne : (1 : ZMod (p ^ a)) ≠ 0 := by
      have _ : Fact (1 < p ^ a) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
      exact one_ne_zero
    rcases (isIdempotentElem_zmod_primePow_iff hp ha e.1).mp e.2 with h0 | h1
    · ext; simp [h0, Ne.symm hne]
    · ext; simp [h1]
  right_inv b := by
    have hne : (1 : ZMod (p ^ a)) ≠ 0 := by
      have _ : Fact (1 < p ^ a) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
      exact one_ne_zero
    cases b <;> simp [Ne.symm hne]

/-- Equivalence `IdempotentSub (ZMod n) ≃ (n.primeFactors → Bool)` for $n \neq 0$. -/
noncomputable def idempotentSubZModEquiv {n : ℕ} (hn : n ≠ 0) :
    IdempotentSub (ZMod n) ≃ (n.primeFactors → Bool) :=
  let φ := zmodEquivPiPrimeFactors hn
  have heq : IdempotentSub (ZMod n) ≃
      ∀ p : n.primeFactors, IdempotentSub (ZMod (p.1 ^ n.factorization p.1)) :=
    { toFun := fun e p ↦ ⟨φ e.1 p, by
        have h := congrFun (map_mul φ e.1 e.1) p
        simpa [IsIdempotentElem, e.2.eq] using h.symm⟩
      invFun := fun f ↦ ⟨φ.symm (fun p ↦ (f p).1), by
        rw [IsIdempotentElem, ← map_mul]
        congr 1
        ext p
        exact (f p).2.eq⟩
      left_inv := fun e ↦ by ext; simp
      right_inv := fun f ↦ by ext p; simp }
  heq.trans (Equiv.piCongrRight fun p ↦
    idempotentSubPrimePowEquivBool (Nat.prime_of_mem_primeFactors p.2)
      (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors p.2) hn
        (Nat.dvd_of_mem_primeFactors p.2)))

@[simp]
lemma idempotentSubZModEquiv_zero {n : ℕ} (hn : n ≠ 0) :
    idempotentSubZModEquiv hn ⟨0, IsIdempotentElem.zero⟩ = fun _ ↦ false := by
  ext p
  have hp := Nat.prime_of_mem_primeFactors p.2
  have ha := Nat.Prime.factorization_pos_of_dvd hp hn (Nat.dvd_of_mem_primeFactors p.2)
  have _ : Fact (1 < p.1 ^ n.factorization p.1) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
  simp [idempotentSubZModEquiv, idempotentSubPrimePowEquivBool, zero_ne_one]

@[simp]
lemma idempotentSubZModEquiv_one {n : ℕ} (hn : n ≠ 0) :
    idempotentSubZModEquiv hn ⟨1, IsIdempotentElem.one⟩ = fun _ ↦ true := by
  ext p
  simp [idempotentSubZModEquiv, idempotentSubPrimePowEquivBool]

lemma idempotentSubZModEquiv_mul_eq_zero_iff {n : ℕ} (hn : n ≠ 0)
    (e f : IdempotentSub (ZMod n)) :
    e.1 * f.1 = 0 ↔
      ∀ p : n.primeFactors,
        ¬ (idempotentSubZModEquiv hn e p = true ∧ idempotentSubZModEquiv hn f p = true) := by
  let φ := zmodEquivPiPrimeFactors hn
  have hmul : e.1 * f.1 = 0 ↔ ∀ p : n.primeFactors, φ e.1 p * φ f.1 p = 0 := by
    constructor
    · intro h p
      have := congrFun (map_mul φ e.1 f.1) p
      rw [h, map_zero] at this
      exact this.symm
    · intro hall
      apply φ.injective
      rw [map_mul, map_zero]
      ext p
      exact hall p
  rw [hmul]
  refine forall_congr' fun p ↦ ?_
  have hp := Nat.prime_of_mem_primeFactors p.2
  have ha := Nat.Prime.factorization_pos_of_dvd hp hn (Nat.dvd_of_mem_primeFactors p.2)
  have _ : Fact (1 < p.1 ^ n.factorization p.1) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
  have he_idem : IsIdempotentElem (φ e.1 p) := by
    have h := congrFun (map_mul φ e.1 e.1) p
    simpa [IsIdempotentElem, e.2.eq] using h.symm
  have hf_idem : IsIdempotentElem (φ f.1 p) := by
    have h := congrFun (map_mul φ f.1 f.1) p
    simpa [IsIdempotentElem, f.2.eq] using h.symm
  rcases (isIdempotentElem_zmod_primePow_iff hp ha (φ e.1 p)).mp he_idem with he0 | he1 <;>
    rcases (isIdempotentElem_zmod_primePow_iff hp ha (φ f.1 p)).mp hf_idem with hf0 | hf1
  · simp [φ, idempotentSubZModEquiv, idempotentSubPrimePowEquivBool, he0, hf0, zero_ne_one]
  · simp [φ, idempotentSubZModEquiv, idempotentSubPrimePowEquivBool, he0, hf1, zero_ne_one]
  · simp [φ, idempotentSubZModEquiv, idempotentSubPrimePowEquivBool, he1, hf0, zero_ne_one]
  · simp [φ, idempotentSubZModEquiv, idempotentSubPrimePowEquivBool, he1, hf1]

/-- **Proposition 2.1 (, first part)**: $\mathbb{Z}_n$ has $2^k$ idempotents,
where $k = \#(n.\mathrm{primeFactors})$. -/
theorem card_idempotentSub_zmod (n : ℕ) [NeZero n] :
    Fintype.card (IdempotentSub (ZMod n)) = 2 ^ n.primeFactors.card := by
  rw [Fintype.card_congr (idempotentSubZModEquiv (NeZero.ne n))]
  simp

/-- **Proposition 2.1 (, second part)**: $\mathbb{Z}_n$ has $2^k - 1$
nonzero idempotents, where $k = \#(n.\mathrm{primeFactors})$. -/
theorem card_nonzeroIdempotent_zmod (n : ℕ) [NeZero n] :
    Fintype.card (NonzeroIdempotent (ZMod n)) = 2 ^ n.primeFactors.card - 1 := by
  classical
  let e₀ : IdempotentSub (ZMod n) := ⟨0, IsIdempotentElem.zero⟩
  have hequiv : NonzeroIdempotent (ZMod n) ≃ {e : IdempotentSub (ZMod n) // e ≠ e₀} :=
    { toFun := fun e ↦ ⟨⟨e.1, e.2.1⟩, fun h ↦ e.2.2 (congrArg Subtype.val h)⟩
      invFun := fun e ↦ ⟨e.1.1, e.1.2, fun h ↦ e.2 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr hequiv, Fintype.card_subtype_compl, card_idempotentSub_zmod n]
  simp

/-- When $n$ has at least two distinct prime factors, $\mathbb{Z}_n$ admits a nontrivial
idempotent $e \notin \{0, 1\}$. -/
lemma exists_nontrivial_idempotent_zmod {n : ℕ} (hn : n ≠ 0) (hk : 2 ≤ n.primeFactors.card) :
    ∃ e : ZMod n, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  classical
  have _ : NeZero n := ⟨hn⟩
  have hcard : 4 ≤ Fintype.card (IdempotentSub (ZMod n)) := by
    rw [card_idempotentSub_zmod n]
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by omega) hk
  let e₀ : IdempotentSub (ZMod n) := ⟨0, IsIdempotentElem.zero⟩
  let e₁ : IdempotentSub (ZMod n) := ⟨1, IsIdempotentElem.one⟩
  have hsub_le : ({e₀, e₁} : Finset (IdempotentSub (ZMod n))).card ≤ 2 := Finset.card_le_two
  have hex : ∃ e : IdempotentSub (ZMod n), e ∉ ({e₀, e₁} : Finset (IdempotentSub (ZMod n))) := by
    by_contra hall
    push Not at hall
    have huniv : (Finset.univ : Finset (IdempotentSub (ZMod n))) ⊆ {e₀, e₁} :=
      fun x _ ↦ hall x
    have := Finset.card_le_card huniv
    rw [Finset.card_univ] at this
    omega
  obtain ⟨e, he⟩ := hex
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  exact ⟨e.1, e.2, fun h ↦ he.1 (Subtype.ext h), fun h ↦ he.2 (Subtype.ext h)⟩

/-- Number of ordered pairs $(e, f) \in Id(\mathbb{Z}_n)^* \times Id(\mathbb{Z}_n)^*$ with
$ef = 0$ equals $3^k - 2^{k+1} + 1$, where $k = \#(n.\mathrm{primeFactors})$. -/
theorem card_orthogonal_nonzeroIdempotent_pairs (n : ℕ) [NeZero n] :
    Fintype.card {p : NonzeroIdempotent (ZMod n) × NonzeroIdempotent (ZMod n) //
      p.1.1 * p.2.1 = 0} =
      3 ^ n.primeFactors.card + 1 - 2 ^ (n.primeFactors.card + 1) := by
  classical
  have hn : n ≠ 0 := NeZero.ne n
  let ι := n.primeFactors
  let bZero : ι → Bool := fun _ ↦ false
  let okPair : (ι → Bool) × (ι → Bool) → Prop :=
    fun q ↦ ∀ i : ι, ¬ (q.1 i = true ∧ q.2 i = true)
  let eqv := idempotentSubZModEquiv hn
  have hbij : {p : NonzeroIdempotent (ZMod n) × NonzeroIdempotent (ZMod n) //
      p.1.1 * p.2.1 = 0} ≃
      {q : (ι → Bool) × (ι → Bool) // okPair q ∧ q.1 ≠ bZero ∧ q.2 ≠ bZero} :=
    { toFun := fun p ↦
        ⟨(eqv ⟨p.1.1.1, p.1.1.2.1⟩, eqv ⟨p.1.2.1, p.1.2.2.1⟩),
          ⟨(idempotentSubZModEquiv_mul_eq_zero_iff hn _ _).mp p.2,
           fun h ↦ p.1.1.2.2 (congrArg Subtype.val (eqv.injective (h.trans
             (idempotentSubZModEquiv_zero hn).symm))),
           fun h ↦ p.1.2.2.2 (congrArg Subtype.val (eqv.injective (h.trans
             (idempotentSubZModEquiv_zero hn).symm)))⟩⟩
      invFun := fun q ↦
        let e1 := eqv.symm q.1.1
        let e2 := eqv.symm q.1.2
        have he1 : e1.1 ≠ 0 := by
          intro h
          apply q.2.2.1
          have h0 : e1 = ⟨0, IsIdempotentElem.zero⟩ := Subtype.ext h
          have h1 := congrArg eqv h0
          rw [idempotentSubZModEquiv_zero hn] at h1
          exact (Equiv.apply_symm_apply eqv q.1.1).symm.trans h1
        have he2 : e2.1 ≠ 0 := by
          intro h
          apply q.2.2.2
          have h0 : e2 = ⟨0, IsIdempotentElem.zero⟩ := Subtype.ext h
          have h1 := congrArg eqv h0
          rw [idempotentSubZModEquiv_zero hn] at h1
          exact (Equiv.apply_symm_apply eqv q.1.2).symm.trans h1
        ⟨(⟨e1.1, e1.2, he1⟩, ⟨e2.1, e2.2, he2⟩),
          (idempotentSubZModEquiv_mul_eq_zero_iff hn e1 e2).mpr (by
            intro p
            have hp := q.2.1 p
            dsimp [e1, e2]
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact hp)⟩
      left_inv := fun p ↦ by
        ext <;> simp [eqv]
      right_inv := fun q ↦ by
        ext i <;> simp [eqv] }
  rw [Fintype.card_congr hbij]
  let SAll : Finset ((ι → Bool) × (ι → Bool)) := Finset.univ.filter okPair
  let S1 : Finset ((ι → Bool) × (ι → Bool)) := SAll.filter (fun q ↦ q.1 = bZero)
  let S2 : Finset ((ι → Bool) × (ι → Bool)) := SAll.filter (fun q ↦ q.2 = bZero)
  have hSAll_card : SAll.card = 3 ^ ι.card := by
    let single : Type := {c : Bool × Bool // ¬ (c.1 = true ∧ c.2 = true)}
    have hsingle_card : Fintype.card single = 3 := by decide
    have heqv_sall : ↥SAll ≃ (ι → single) :=
      { toFun := fun q i ↦ ⟨(q.1.1 i, q.1.2 i), (Finset.mem_filter.mp q.2).2 i⟩
        invFun := fun f ↦
          ⟨(fun i ↦ (f i).1.1, fun i ↦ (f i).1.2),
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (f i).2⟩⟩
        left_inv := fun q ↦ by ext <;> rfl
        right_inv := fun f ↦ by ext <;> rfl }
    rw [← Fintype.card_coe SAll, Fintype.card_congr heqv_sall, Fintype.card_fun, hsingle_card,
      Fintype.card_coe]
  have hS1_card : S1.card = 2 ^ ι.card := by
    have heqv1 : {q : (ι → Bool) × (ι → Bool) // okPair q ∧ q.1 = bZero} ≃ (ι → Bool) :=
      { toFun := fun q ↦ q.1.2
        invFun := fun g ↦ ⟨(bZero, g), ⟨fun i h ↦ by simp [bZero] at h, rfl⟩⟩
        left_inv := fun q ↦ by
          ext i
          · exact congrFun q.2.2 i |>.symm
          · rfl
        right_inv := fun _ ↦ rfl }
    have hcard_sub : S1.card =
        Fintype.card {q : (ι → Bool) × (ι → Bool) // okPair q ∧ q.1 = bZero} := by
      rw [← Fintype.card_coe S1]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun x ↦ ⟨x.1, by
            have hx := Finset.mem_filter.mp x.2
            exact ⟨(Finset.mem_filter.mp hx.1).2, hx.2⟩⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.1⟩, x.2.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_sub, Fintype.card_congr heqv1, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hS2_card : S2.card = 2 ^ ι.card := by
    have heqv2 : {q : (ι → Bool) × (ι → Bool) // okPair q ∧ q.2 = bZero} ≃ (ι → Bool) :=
      { toFun := fun q ↦ q.1.1
        invFun := fun f ↦ ⟨(f, bZero), ⟨fun i h ↦ by simp [bZero] at h, rfl⟩⟩
        left_inv := fun q ↦ by
          ext i
          · rfl
          · exact congrFun q.2.2 i |>.symm
        right_inv := fun _ ↦ rfl }
    have hcard_sub : S2.card =
        Fintype.card {q : (ι → Bool) × (ι → Bool) // okPair q ∧ q.2 = bZero} := by
      rw [← Fintype.card_coe S2]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun x ↦ ⟨x.1, by
            have hx := Finset.mem_filter.mp x.2
            exact ⟨(Finset.mem_filter.mp hx.1).2, hx.2⟩⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.1⟩, x.2.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_sub, Fintype.card_congr heqv2, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hinter : S1 ∩ S2 = {(bZero, bZero)} := by
    ext q
    simp only [S1, S2, SAll, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      exact Prod.ext h1 h2
    · rintro rfl
      exact ⟨⟨fun i h ↦ by simp [bZero] at h, rfl⟩, ⟨fun i h ↦ by simp [bZero] at h, rfl⟩⟩
  have hunion_card : (S1 ∪ S2).card = 2 ^ (ι.card + 1) - 1 := by
    have h := Finset.card_union_add_card_inter S1 S2
    rw [hS1_card, hS2_card, hinter, Finset.card_singleton] at h
    have hpow : 2 ^ ι.card + 2 ^ ι.card = 2 ^ (ι.card + 1) := by ring
    omega
  have hsub : S1 ∪ S2 ⊆ SAll :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsdiff_eq : {q : (ι → Bool) × (ι → Bool) // okPair q ∧ q.1 ≠ bZero ∧ q.2 ≠ bZero} ≃
      ↥(SAll \ (S1 ∪ S2)) :=
    { toFun := fun q ↦ ⟨q.1, by
        simp only [SAll, S1, S2, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or]
        exact ⟨q.2.1, fun h ↦ q.2.2.1 h.2, fun h ↦ q.2.2.2 h.2⟩⟩
      invFun := fun q ↦ ⟨q.1, by
        have hq := Finset.mem_sdiff.mp q.2
        have hok := (Finset.mem_filter.mp hq.1).2
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter, hq.1, true_and, not_or] at hq
        exact ⟨hok, hq.1, hq.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr hsdiff_eq, Fintype.card_coe, Finset.card_sdiff_of_subset hsub,
    hSAll_card, hunion_card]
  change 3 ^ ι.card - (2 ^ (ι.card + 1) - 1) = 3 ^ ι.card + 1 - 2 ^ (ι.card + 1)
  have h2pow : 1 ≤ 2 ^ (ι.card + 1) := Nat.one_le_two_pow
  have h3pow : 2 ^ (ι.card + 1) ≤ 3 ^ ι.card + 1 := by
    induction ι.card with
    | zero => norm_num
    | succ m ih =>
      have h3m : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
      calc
        2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
        _ ≤ 2 * (3 ^ m + 1) := Nat.mul_le_mul_left 2 ih
        _ ≤ 3 * 3 ^ m + 1 := by omega
        _ = 3 ^ (m + 1) + 1 := by ring
  omega

end IdempotentsInZMod

end Papers.arxiv_2301_09433
