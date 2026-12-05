module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.MatchingSplitConfig
public import Papers.arxiv_2301_01696.MatchingSplitDet
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic

/-!
# Kronecker Symmetric-Determinant Parity Theorem for Matching-Splittable Subgraphs

This file proves `det_coeff_target_eq_ext_parity`: for a fixed core embedding `f : H[U] ↪ G` of a
splitting set `U` of `H`, the parity of `#ExtSub(H, U, f, G)` equals the coefficient of `X^T` in
the determinant of an explicit symmetric polynomial matrix `M(X)` over `(ZMod 2)[X]`, encoded via
Kronecker substitution in base `b = m + 1`.
-/

public section

namespace Papers.arxiv_2301_01696

open Polynomial Matrix

section KroneckerDet

private theorem pow_two_sum_char_two {R : Type*} [CommRing R] [CharP R 2] {ι : Type*}
    (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq, ih]
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    have hzero : 2 * f a * ∑ i ∈ s, f i = 0 := by rw [h2, zero_mul, zero_mul]
    rw [hzero, add_zero]

/-- Uniqueness of base-`b` representation for digit vectors `< b`. -/
private theorem base_repr_unique {K b : ℕ} (hb : 1 ≤ b) (d₁ d₂ : Fin K → ℕ)
    (h1 : ∀ r : Fin K, d₁ r < b) (h2 : ∀ r : Fin K, d₂ r < b)
    (heq : ∑ r : Fin K, d₁ r * b ^ r.1 = ∑ r : Fin K, d₂ r * b ^ r.1) :
    d₁ = d₂ := by
  induction K with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at heq
    have hmul1 : ∑ i : Fin k, d₁ i.succ * (b * b ^ i.1) =
        b * ∑ i : Fin k, d₁ i.succ * b ^ i.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hmul2 : ∑ i : Fin k, d₂ i.succ * (b * b ^ i.1) =
        b * ∑ i : Fin k, d₂ i.succ * b ^ i.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul1, hmul2] at heq
    have h0 : d₁ 0 = d₂ 0 := by
      have hm1 := congrArg (· % b) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (h1 0), Nat.mod_eq_of_lt (h2 0)] at hm1
      exact hm1
    have hrest : ∑ i : Fin k, d₁ i.succ * b ^ i.1 = ∑ i : Fin k, d₂ i.succ * b ^ i.1 := by
      have hq := congrArg (· / b) heq
      have hb0 : 0 < b := by omega
      rw [Nat.add_mul_div_left _ _ hb0, Nat.add_mul_div_left _ _ hb0,
        Nat.div_eq_of_lt (h1 0), Nat.div_eq_of_lt (h2 0), zero_add, zero_add] at hq
      exact hq
    have htail := ih (fun i => d₁ i.succ) (fun i => d₂ i.succ)
      (fun i => h1 i.succ) (fun i => h2 i.succ) hrest
    ext j
    cases j using Fin.cases with
    | zero => exact h0
    | succ i => exact congrFun htail i

private theorem one_add_sum_pow_eq_option_sum {R : Type*} [Semiring R] (x : R) {s : ℕ}
    (P : Fin s → Prop) [DecidablePred P]
    [DecidablePred fun o : Option (Fin s) => o.elim True P]
    (e : Fin s → ℕ) :
    1 + ∑ a ∈ Finset.univ.filter P, x ^ e a =
      ∑ o ∈ (Finset.univ : Finset (Option (Fin s))).filter (fun o => o.elim True P),
        x ^ (o.elim 0 e) := by
  have hsplit : (Finset.univ : Finset (Option (Fin s))).filter (fun o => o.elim True P) =
      insert none ((Finset.univ.filter P).map ⟨some, Option.some_injective _⟩) := by
    ext o
    cases o <;> simp
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_map]
  simp

private theorem sum_pow_two_filter_odd_eq_sum_cast {t : ℕ} (c e : Fin t → ℕ)
    [DecidablePred fun p : Fin t => Odd (c p)] :
    (∑ p ∈ Finset.univ.filter (fun p : Fin t => Odd (c p)),
      (X : Polynomial (ZMod 2)) ^ (e p)) ^ 2 =
    ∑ p : Fin t, C (c p : ZMod 2) * (X : Polynomial (ZMod 2)) ^ (2 * e p) := by
  rw [pow_two_sum_char_two]
  have hite : ∀ p : Fin t,
      C (c p : ZMod 2) * (X : Polynomial (ZMod 2)) ^ (2 * e p) =
      if Odd (c p) then ((X : Polynomial (ZMod 2)) ^ (e p)) ^ 2 else 0 := by
    intro p
    by_cases hodd : Odd (c p)
    · have h1 : (c p : ZMod 2) = 1 := by
        rcases hodd with ⟨k, hk⟩; rw [hk]; push_cast
        have h2 : (2 : ZMod 2) = 0 := rfl; rw [h2, zero_mul, zero_add]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hodd), h1, map_one, one_mul, ← pow_mul, mul_comm _ 2]
    · have h0 : (c p : ZMod 2) = 0 := by
        rcases Nat.even_or_odd (c p) with ⟨k, hk⟩ | h
        · rw [hk, ← two_mul]; push_cast
          have h2 : (2 : ZMod 2) = 0 := rfl; rw [h2, zero_mul]
        · exact absurd h hodd
      rw [ite_eq_right_of_eq_false _ _ (eq_false hodd), h0, map_zero, zero_mul]
  simp_rw [hite, ← Finset.sum_filter]

private theorem prod_diag_mul_off_coeff {m s t : ℕ} (sEq sLt : Finset (Fin m))
    (validV : Fin m → Fin s → Prop) [∀ i, DecidablePred (validV i)]
    [∀ i, DecidablePred fun o : Option (Fin s) => o.elim True (validV i)]
    (c : Fin m → Fin t → ℕ) [∀ i, DecidablePred fun p : Fin t => Odd (c i p)] (b T : ℕ) :
    ((∏ i ∈ sEq,
        (1 + ∑ a ∈ Finset.univ.filter (validV i), (X : Polynomial (ZMod 2)) ^ (b ^ a.1))) *
      (∏ i ∈ sLt,
        (∑ p ∈ Finset.univ.filter (fun p : Fin t => Odd (c i p)),
          (X : Polynomial (ZMod 2)) ^ (b ^ (s + p.1))) ^ 2)).coeff T =
    ∑ gV ∈ Finset.pi sEq (fun i => (Finset.univ : Finset (Option (Fin s))).filter
        (fun o => o.elim True (validV i))),
      ∑ gE ∈ Finset.pi sLt (fun _ : Fin m => (Finset.univ : Finset (Fin t))),
        if (∑ i ∈ sEq.attach, (gV i.1 i.2).elim 0 (fun a => b ^ a.1)) +
            (∑ i ∈ sLt.attach, 2 * b ^ (s + (gE i.1 i.2).1)) = T
        then ∏ i ∈ sLt.attach, (c i.1 (gE i.1 i.2) : ZMod 2)
        else 0 := by
  have hd : ∀ i ∈ sEq,
      (1 + ∑ a ∈ Finset.univ.filter (validV i), (X : Polynomial (ZMod 2)) ^ (b ^ a.1)) =
      ∑ o ∈ (Finset.univ : Finset (Option (Fin s))).filter (fun o => o.elim True (validV i)),
        (X : Polynomial (ZMod 2)) ^ (o.elim 0 (fun a => b ^ a.1)) := fun i _ =>
    one_add_sum_pow_eq_option_sum (X : Polynomial (ZMod 2)) (validV i) (fun a => b ^ a.1)
  have ho : ∀ i ∈ sLt,
      (∑ p ∈ Finset.univ.filter (fun p : Fin t => Odd (c i p)),
        (X : Polynomial (ZMod 2)) ^ (b ^ (s + p.1))) ^ 2 =
      ∑ p : Fin t,
        C (c i p : ZMod 2) * (X : Polynomial (ZMod 2)) ^ (2 * b ^ (s + p.1)) := fun i _ =>
    sum_pow_two_filter_odd_eq_sum_cast (c i) (fun p => b ^ (s + p.1))
  rw [Finset.prod_congr rfl hd, Finset.prod_congr rfl ho,
    Finset.prod_sum, Finset.prod_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  change (Polynomial.lcoeff (ZMod 2) T) _ = _
  rw [map_sum]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun gV _ => Finset.sum_congr rfl fun gE _ => ?_
  dsimp only [Polynomial.lcoeff_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    ← map_prod C]
  have hre :
      (X : Polynomial (ZMod 2)) ^
          (∑ x ∈ sEq.attach, (gV x.1 x.2).elim 0 (fun a => b ^ a.1)) *
        (C (∏ x ∈ sLt.attach, (c x.1 (gE x.1 x.2) : ZMod 2)) *
          (X : Polynomial (ZMod 2)) ^
            (∑ x ∈ sLt.attach, 2 * b ^ (s + (gE x.1 x.2).1))) =
      C (∏ x ∈ sLt.attach, (c x.1 (gE x.1 x.2) : ZMod 2)) *
        (X : Polynomial (ZMod 2)) ^
          ((∑ x ∈ sEq.attach, (gV x.1 x.2).elim 0 (fun a => b ^ a.1)) +
            (∑ x ∈ sLt.attach, 2 * b ^ (s + (gE x.1 x.2).1))) := by
    rw [pow_add]; ring
  rw [hre, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 <;> first | rfl | omega

private theorem expOf_eq_target_iff {m s t : ℕ} (π : Equiv.Perm (Fin m)) (hπsq : π * π = 1)
    (sEq sLt : Finset (Fin m)) (hsLt : ∀ i ∈ sLt, i < π i)
    (cV : Fin s → ℕ) (cE : Fin t → ℕ)
    (hfit : (∑ a : Fin s, cV a) + (∑ p : Fin t, 2 * cE p) ≤ m)
    (gV : (i : Fin m) → i ∈ sEq → Option (Fin s))
    (gE : (i : Fin m) → i ∈ sLt → Fin t) :
    let b := m + 1
    (∑ i ∈ sEq.attach, (gV i.1 i.2).elim 0 (fun a => b ^ a.1)) +
        (∑ i ∈ sLt.attach, 2 * b ^ (s + (gE i.1 i.2).1)) =
      (∑ a : Fin s, cV a * b ^ a.1) + (∑ p : Fin t, (2 * cE p) * b ^ (s + p.1)) ↔
      (∀ a : Fin s, (sEq.attach.filter fun i => gV i.1 i.2 = some a).card = cV a) ∧
      (∀ p : Fin t, (sLt.attach.filter fun i => gE i.1 i.2 = p).card = cE p) := by
  intro b
  let d1 : Fin (s + t) → ℕ := fun r =>
    if h : r.1 < s then (sEq.attach.filter fun i => gV i.1 i.2 = some ⟨r.1, h⟩).card
    else 2 * (sLt.attach.filter fun i => gE i.1 i.2 = ⟨r.1 - s, by omega⟩).card
  let d2 : Fin (s + t) → ℕ := fun r =>
    if h : r.1 < s then cV ⟨r.1, h⟩ else 2 * cE ⟨r.1 - s, by omega⟩
  have hd1_sum : ∑ r : Fin (s + t), d1 r * b ^ r.1 =
      (∑ i ∈ sEq.attach, (gV i.1 i.2).elim 0 (fun a => b ^ a.1)) +
        (∑ i ∈ sLt.attach, 2 * b ^ (s + (gE i.1 i.2).1)) := by
    rw [Fin.sum_univ_add]
    congr 1
    · simp only [d1, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta]
      have h1 : ∑ i ∈ sEq.attach, (gV i.1 i.2).elim 0 (fun a => b ^ a.1) =
          ∑ i ∈ sEq.attach, ∑ a : Fin s, if gV i.1 i.2 = some a then b ^ a.1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        cases gV i.1 i.2 with
        | none => simp
        | some a => simp
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    · simp only [d1, Fin.val_natAdd, show ∀ p : Fin t, ¬(s + p.1 < s) by intro p; omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      have h2 : ∑ i ∈ sLt.attach, 2 * b ^ (s + (gE i.1 i.2).1) =
          ∑ i ∈ sLt.attach, ∑ p : Fin t,
            if gE i.1 i.2 = p then 2 * b ^ (s + p.1) else 0 := by
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      ring
  have hd2_sum : ∑ r : Fin (s + t), d2 r * b ^ r.1 =
      (∑ a : Fin s, cV a * b ^ a.1) + (∑ p : Fin t, (2 * cE p) * b ^ (s + p.1)) := by
    rw [Fin.sum_univ_add]
    congr 1
    · simp [d2]
    · simp [d2, show ∀ p : Fin t, ¬(s + p.1 < s) by intro p; omega]
  have hd1_lt : ∀ r : Fin (s + t), d1 r < b := by
    intro r
    by_cases hr : r.1 < s
    · simp only [d1, hr, ↓reduceDIte]
      have hle : (sEq.attach.filter fun i => gV i.1 i.2 = some ⟨r.1, hr⟩).card ≤ m :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans
          (by rw [Finset.card_attach]; exact (Finset.card_le_univ sEq).trans (by simp))
      omega
    · simp only [d1, hr, ↓reduceDIte]
      have hdisj : Disjoint sLt (sLt.map π.toEmbedding) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hi2
        rcases hi2 with ⟨j, hj, rfl⟩
        have hlt1 := hsLt _ hi1
        have hlt2 := hsLt _ hj
        have hpinv : π (π j) = j := by
          simpa [Equiv.Perm.mul_apply] using Equiv.Perm.congr_fun hπsq j
        rw [hpinv] at hlt1
        exact lt_asymm hlt1 hlt2
      have h2le : 2 * sLt.card ≤ m := by
        have hcard_u : (sLt ∪ sLt.map π.toEmbedding).card ≤ m :=
          (Finset.card_le_univ _).trans (by simp)
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hcard_u
        omega
      have hle : (sLt.attach.filter fun i => gE i.1 i.2 = ⟨r.1 - s, by omega⟩).card ≤ sLt.card :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_attach])
      omega
  have hd2_lt : ∀ r : Fin (s + t), d2 r < b := by
    intro r
    by_cases hr : r.1 < s
    · simp only [d2, hr, ↓reduceDIte]
      have hle : cV ⟨r.1, hr⟩ ≤ ∑ a : Fin s, cV a :=
        Finset.single_le_sum (f := cV) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (⟨r.1, hr⟩ : Fin s))
      omega
    · simp only [d2, hr, ↓reduceDIte]
      have hle : 2 * cE ⟨r.1 - s, by omega⟩ ≤ ∑ p : Fin t, 2 * cE p :=
        Finset.single_le_sum (f := fun p : Fin t => 2 * cE p)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨r.1 - s, by omega⟩ : Fin t))
      omega
  constructor
  · intro heq
    have hd_eq := base_repr_unique (b := b) (by omega) d1 d2 hd1_lt hd2_lt
      (hd1_sum.trans (heq.trans hd2_sum.symm))
    refine ⟨fun a => ?_, fun p => ?_⟩
    · have h := congrFun hd_eq (Fin.castAdd t a)
      simpa [d1, d2] using h
    · have h := congrFun hd_eq (Fin.natAdd s p)
      simp only [d1, d2, Fin.val_natAdd, show ¬(s + p.1 < s) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta] at h
      omega
  · rintro ⟨hV, hE⟩
    rw [← hd1_sum, ← hd2_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r.1 < s
    · simp [d1, d2, hr, hV ⟨r.1, hr⟩]
    · simp [d1, d2, hr, hE ⟨r.1 - s, by omega⟩]

private theorem card_sigma_eq_extConfig_perm {V W : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V)
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (f : CoreEmb H U G) {m s t : ℕ} (eRest : Fin m ≃ {w : W // w ∉ Set.range f.1})
    (Vtypes : Fin s ↪ Finset U) (Etypes : Fin t ↪ Sym2 (Finset U))
    (hVcov : ∀ A : Finset U, 0 < isolatedTypeCount H U A → A ∈ Set.range Vtypes)
    (hEcov : ∀ p : Sym2 (Finset U), 0 < matchingTypeCount H U p → p ∈ Set.range Etypes)
    (hfit : (∑ a : Fin s, isolatedTypeCount H U (Vtypes a)) +
        (∑ p : Fin t, 2 * matchingTypeCount H U (Etypes p)) ≤ m)
    [Fintype (ExtConfig H U G f eRest)]
    (π : Equiv.Perm (Fin m)) (hπsq : π * π = 1)
    (sEq sLt : Finset (Fin m))
    (hsEq : ∀ i, i ∈ sEq ↔ π i = i)
    (hsLt : ∀ i, i ∈ sLt ↔ i < π i)
    [∀ i, DecidablePred fun o : Option (Fin s) =>
      o.elim True (fun a => ∀ u ∈ Vtypes a, G.Adj (eRest i).1 (f.1 u))] :
    let b := m + 1
    let validV : Fin m → Finset U → Prop := fun i A => ∀ u ∈ A, G.Adj (eRest i).1 (f.1 u)
    let validPair : Fin m → Fin m → Finset U × Finset U → Prop := fun i j ab =>
      G.Adj (eRest i).1 (eRest j).1 ∧ validV i ab.1 ∧ validV j ab.2
    let orientCard : Fin m → Fin m → Sym2 (Finset U) → ℕ := fun i j p =>
      (Finset.univ.filter fun ab : Finset U × Finset U =>
        s(ab.1, ab.2) = p ∧ validPair i j ab).card
    let FV := Finset.pi sEq fun i =>
      (Finset.univ : Finset (Option (Fin s))).filter
        (fun o => o.elim True (fun a => validV i (Vtypes a)))
    let FE := Finset.pi sLt fun _ : Fin m => (Finset.univ : Finset (Fin t))
    let expOf : ((i : Fin m) → i ∈ sEq → Option (Fin s)) →
        ((i : Fin m) → i ∈ sLt → Fin t) → ℕ := fun gV gE =>
      (∑ i ∈ sEq.attach, (gV i.1 i.2).elim 0 (fun a => b ^ a.1)) +
      (∑ i ∈ sLt.attach, 2 * b ^ (s + (gE i.1 i.2).1))
    let T : ℕ :=
      (∑ a : Fin s, isolatedTypeCount H U (Vtypes a) * b ^ a.1) +
      (∑ p : Fin t, (2 * matchingTypeCount H U (Etypes p)) * b ^ (s + p.1))
    let goodPairs := (FV ×ˢ FE).filter fun ge => expOf ge.1 ge.2 = T
    (∑ ge ∈ goodPairs,
        ∏ i ∈ sLt.attach, orientCard i.1 (π i.1) (Etypes (ge.2 i.1 i.2))) =
      (Finset.univ.filter fun c : ExtConfig H U G f eRest => c.perm = π).card := by
  intro b validV validPair orientCard FV FE expOf T goodPairs
  have hexp_iff : ∀ gV ∈ FV, ∀ gE ∈ FE,
      expOf gV gE = T ↔
        (∀ a : Fin s, (sEq.attach.filter fun i => gV i.1 i.2 = some a).card =
          isolatedTypeCount H U (Vtypes a)) ∧
        (∀ p : Fin t, (sLt.attach.filter fun i => gE i.1 i.2 = p).card =
          matchingTypeCount H U (Etypes p)) := fun gV _ gE _ =>
    expOf_eq_target_iff π hπsq sEq sLt (fun i hi => (hsLt i).mp hi)
      (fun a => isolatedTypeCount H U (Vtypes a))
      (fun p => matchingTypeCount H U (Etypes p)) hfit gV gE
  let fiberOf : (ge : ((i : Fin m) → i ∈ sEq → Option (Fin s)) ×
      ((i : Fin m) → i ∈ sLt → Fin t)) →
      Finset ((i : Fin m) → i ∈ sLt → Finset U × Finset U) := fun ge =>
    Finset.pi sLt fun i =>
      Finset.univ.filter fun ab : Finset U × Finset U =>
        if h : i ∈ sLt then s(ab.1, ab.2) = Etypes (ge.2 i h) ∧ validPair i (π i) ab
        else False
  have hfiber_card : ∀ ge ∈ goodPairs,
      (fiberOf ge).card = ∏ i ∈ sLt.attach, orientCard i.1 (π i.1) (Etypes (ge.2 i.1 i.2)) := by
    intro ge _
    rw [Finset.card_pi, ← Finset.prod_attach]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [orientCard, i.2]
  rw [← Finset.sum_congr rfl hfiber_card, ← Finset.card_sigma]
  refine Finset.card_bij
    (fun (x : Σ ge, (i : Fin m) → i ∈ sLt → Finset U × Finset U) hx =>
      let ge := x.1
      let hge := (Finset.mem_sigma.mp hx).1
      let hch := (Finset.mem_sigma.mp hx).2
      let hge' := Finset.mem_filter.mp hge
      let hgV := (Finset.mem_product.mp hge'.1).1
      let hcounts := (hexp_iff ge.1 hgV ge.2 (Finset.mem_product.mp hge'.1).2).mp hge'.2
      { perm := π
        perm_inv := hπsq
        perm_adj := fun i hi => by
          have hi' : i ∈ sLt := (hsLt i).mpr hi
          have hmem := (Finset.mem_pi.mp hch) i hi'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi', ↓reduceDIte,
            validPair] at hmem
          exact hmem.2.1
        labV := fun i => if h : i ∈ sEq then (ge.1 i h).map Vtypes else none
        labV_fixed := fun i hne => by
          have hnot : i ∉ sEq := fun hm => hne ((hsEq i).mp hm)
          simp [hnot]
        labV_valid := fun i A hA => by
          by_cases hi : i ∈ sEq
          · simp only [hi, ↓reduceDIte] at hA
            cases hgo : ge.1 i hi with
            | none => simp [hgo] at hA
            | some a =>
              simp only [hgo, Option.map_some, Option.some.injEq] at hA
              have hv := (Finset.mem_pi.mp hgV) i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              rw [hgo] at hv
              subst hA; exact hv
          · simp [hi] at hA
        labE := fun i => if h : i ∈ sLt then x.2 i h else (∅, ∅)
        labE_default := fun i h => by
          have hnot : i ∉ sLt := fun hm => h ((hsLt i).mp hm)
          simp [hnot]
        labE_valid := fun i hi => by
          have hi' : i ∈ sLt := (hsLt i).mpr hi
          have hmem := (Finset.mem_pi.mp hch) i hi'
          simp only [hi', ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and,
            validPair] at hmem ⊢
          exact hmem.2.2
        countV := fun A => by
          by_cases hA : A ∈ Set.range Vtypes
          · rcases hA with ⟨a, rfl⟩
            rw [← hcounts.1 a]
            refine Finset.card_bij (fun i hi => ⟨i, (hsEq i).mpr (Finset.mem_filter.mp hi).2.1⟩)
              ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach] at hi ⊢
              have hi' : i ∈ sEq := (hsEq i).mpr hi.1
              have h2 := hi.2; simp only [hi', ↓reduceDIte] at h2
              cases hgo : ge.1 i hi' with
              | none => simp [hgo] at h2
              | some a' =>
                simp only [hgo, Option.map_some, Option.some.injEq] at h2
                rw [Vtypes.injective h2]
            · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
            · intro ⟨i, hi⟩ hmem
              simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hmem
              refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hsEq i).mp hi, by simp [hi, hmem]⟩, rfl⟩
          · have hc0 : isolatedTypeCount H U A = 0 := by
              by_contra hne; exact hA (hVcov A (Nat.pos_of_ne_zero hne))
            rw [hc0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ ⟨hfix, hlab⟩
            have hi' : i ∈ sEq := (hsEq i).mpr hfix
            simp only [hi', ↓reduceDIte] at hlab
            cases hgo : ge.1 i hi' with
            | none => simp [hgo] at hlab
            | some a =>
              simp only [hgo, Option.map_some, Option.some.injEq] at hlab
              exact hA ⟨a, hlab⟩
        countE := fun p => by
          by_cases hp : p ∈ Set.range Etypes
          · rcases hp with ⟨q, rfl⟩
            rw [← hcounts.2 q]
            refine Finset.card_bij (fun i hi => ⟨i, (hsLt i).mpr (Finset.mem_filter.mp hi).2.1⟩)
              ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach] at hi ⊢
              have hi' : i ∈ sLt := (hsLt i).mpr hi.1
              have hmem := (Finset.mem_pi.mp hch) i hi'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi', ↓reduceDIte] at hmem
              have h2 := hi.2; simp only [hi', ↓reduceDIte] at h2
              exact Etypes.injective (hmem.1.symm.trans h2)
            · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
            · intro ⟨i, hi⟩ hmem
              simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hmem
              have hch_i := (Finset.mem_pi.mp hch) i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, ↓reduceDIte] at hch_i
              refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hsLt i).mp hi, by
                  simp only [hi, ↓reduceDIte, hch_i.1]; exact congrArg Etypes hmem⟩, rfl⟩
          · have hc0 : matchingTypeCount H U p = 0 := by
              by_contra hne; exact hp (hEcov p (Nat.pos_of_ne_zero hne))
            rw [hc0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ ⟨hlt, hlab⟩
            have hi' : i ∈ sLt := (hsLt i).mpr hlt
            have hch_i := (Finset.mem_pi.mp hch) i hi'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi', ↓reduceDIte] at hch_i
            simp only [hi', ↓reduceDIte] at hlab
            exact hp ⟨ge.2 i hi', hch_i.1.symm.trans hlab⟩ })
    ?_ ?_ ?_
  · intro _ _; simp
  · intro x₁ hx₁ x₂ hx₂ hEq
    have hlabV := congrArg ExtConfig.labV hEq
    have hlabE := congrArg ExtConfig.labE hEq
    have h1 : x₁.1.1 = x₂.1.1 := by
      funext i hi
      have h := congrFun hlabV i
      simp only [hi, ↓reduceDIte] at h
      cases h1o : x₁.1.1 i hi with
      | none =>
        cases h2o : x₂.1.1 i hi with
        | none => rfl
        | some a₂ => simp [h1o, h2o] at h
      | some a₁ =>
        cases h2o : x₂.1.1 i hi with
        | none => simp [h1o, h2o] at h
        | some a₂ =>
          simp only [h1o, h2o, Option.map_some, Option.some.injEq] at h
          exact congrArg some (Vtypes.injective h)
    have h3 : x₁.2 = x₂.2 := by
      funext i hi
      have h := congrFun hlabE i
      simpa [hi] using h
    have h2 : x₁.1.2 = x₂.1.2 := by
      funext i hi
      have hc1 := (Finset.mem_pi.mp (Finset.mem_sigma.mp hx₁).2) i hi
      have hc2 := (Finset.mem_pi.mp (Finset.mem_sigma.mp hx₂).2) i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, ↓reduceDIte] at hc1 hc2
      rw [h3] at hc1
      exact Etypes.injective (hc1.1.symm.trans hc2.1)
    cases x₁ with
    | mk ge₁ f₁ =>
      cases x₂ with
      | mk ge₂ f₂ =>
        cases ge₁; cases ge₂; simp only at h1 h2 h3
        subst h1; subst h2; subst h3; rfl
  · intro c hc
    have hcp : c.perm = π := (Finset.mem_filter.mp hc).2
    have hv_rng : ∀ (i : Fin m) (hi : i ∈ sEq) (A : Finset U),
        c.labV i = some A → A ∈ Set.range Vtypes := by
      intro i hi A hA
      apply hVcov A
      rw [← c.countV A]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hcp.symm ▸ (hsEq i).mp hi, hA⟩⟩
    have he_rng : ∀ (i : Fin m) (hi : i ∈ sLt),
        s((c.labE i).1, (c.labE i).2) ∈ Set.range Etypes := by
      intro i hi
      apply hEcov _
      rw [← c.countE _]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hcp.symm ▸ (hsLt i).mp hi, rfl⟩⟩
    let gV : (i : Fin m) → i ∈ sEq → Option (Fin s) := fun i hi =>
      match hA : c.labV i with
      | none => none
      | some A => some (hv_rng i hi A hA).choose
    let gE : (i : Fin m) → i ∈ sLt → Fin t := fun i hi => (he_rng i hi).choose
    have hgV_mem : gV ∈ FV := by
      rw [Finset.mem_pi]
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gV]
      split
      · trivial
      · rename_i A hA
        dsimp only [Option.elim]
        rw [(hv_rng i hi A hA).choose_spec]
        exact c.labV_valid i A hA
    have hgE_mem : gE ∈ FE := by rw [Finset.mem_pi]; intro _ _; exact Finset.mem_univ _
    have hexp : expOf gV gE = T := by
      rw [hexp_iff gV hgV_mem gE hgE_mem]
      refine ⟨fun a => ?_, fun p => ?_⟩
      · rw [← c.countV (Vtypes a)]
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro ⟨i, hi⟩ hmem
          simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ] at hmem ⊢
          refine ⟨hcp.symm ▸ (hsEq i).mp hi, ?_⟩
          dsimp only [gV] at hmem
          split at hmem
          · cases hmem
          · rename_i A hA
            have ha := Option.some.inj hmem
            rw [← ha, (hv_rng i hi A hA).choose_spec] at *
            exact hA
        · intro a₁ _ a₂ _ h; exact Subtype.ext h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hi' : i ∈ sEq := (hsEq i).mpr (hcp ▸ hi.1)
          refine ⟨⟨i, hi'⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
          dsimp only [gV]
          split
          · rename_i hA; rw [hi.2] at hA; cases hA
          · rename_i A hA
            congr 1
            apply Vtypes.injective
            rw [(hv_rng i hi' A hA).choose_spec]
            exact Option.some.inj (hA.symm.trans hi.2)
      · rw [← c.countE (Etypes p)]
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro ⟨i, hi⟩ hmem
          simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ] at hmem ⊢
          exact ⟨hcp.symm ▸ (hsLt i).mp hi, hmem ▸ (he_rng i hi).choose_spec.symm⟩
        · intro a₁ _ a₂ _ h; exact Subtype.ext h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hi' : i ∈ sLt := (hsLt i).mpr (hcp ▸ hi.1)
          refine ⟨⟨i, hi'⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
          exact Etypes.injective ((he_rng i hi').choose_spec.trans hi.2)
    let ch : (i : Fin m) → i ∈ sLt → Finset U × Finset U := fun i _ => c.labE i
    have hch_mem : ch ∈ fiberOf (gV, gE) := by
      rw [Finset.mem_pi]
      intro i hi
      have hlt : i < c.perm i := hcp.symm ▸ (hsLt i).mp hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, ↓reduceDIte, ch, gE, validPair]
      exact ⟨(he_rng i hi).choose_spec.symm, hcp ▸ c.perm_adj i hlt,
        (c.labE_valid i hlt).1, hcp ▸ (c.labE_valid i hlt).2⟩
    refine ⟨⟨(gV, gE), ch⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hgV_mem, hgE_mem⟩,
        hexp⟩, hch_mem⟩, ?_⟩
    have hlabV_eq : (fun i => if h : i ∈ sEq then (gV i h).map Vtypes else none) = c.labV := by
      funext i
      by_cases hi : i ∈ sEq
      · simp only [hi, ↓reduceDIte, gV]
        split
        · rename_i hA; exact hA.symm
        · rename_i A hA
          simp only [Option.map_some, (hv_rng i hi A hA).choose_spec, hA]
      · simp only [hi, ↓reduceDIte]
        have hne : c.perm i ≠ i := fun hp => hi ((hsEq i).mpr (hcp ▸ hp))
        exact (c.labV_fixed i hne).symm
    have hlabE_eq : (fun i => if h : i ∈ sLt then ch i h else (∅, ∅)) = c.labE := by
      funext i
      by_cases hi : i ∈ sLt
      · simp [hi, ch]
      · simp only [hi, ↓reduceDIte]
        have hnot : ¬(i < c.perm i) := fun hlt => hi ((hsLt i).mpr (hcp ▸ hlt))
        exact (c.labE_default i hnot).symm
    cases c with
    | mk p0 pi pa lv lvf lvv le led lev cv ce =>
      simp only at hcp hlabV_eq hlabE_eq
      subst hcp
      dsimp only
      congr 1

/-- Whether host vertex `eRest i` is adjacent to `f u` for every `u ∈ A`. -/
abbrev kroneckerValidV {V W : Type*} {H : SimpleGraph V} {U : Finset V}
    (G : SimpleGraph W) (f : CoreEmb H U G) {m : ℕ}
    (eRest : Fin m ≃ {w : W // w ∉ Set.range f.1}) (i : Fin m) (A : Finset U) : Prop :=
  ∀ u ∈ A, G.Adj (eRest i).1 (f.1 u)

/-- Number of valid ordered orientations `(A, B)` of `p : Sym2 (Finset U)` for host edge
`((eRest i).1, (eRest j).1)`. -/
@[expose]
def kroneckerOrientCard {V W : Type*} [DecidableEq V] {H : SimpleGraph V}
    (U : Finset V) (G : SimpleGraph W) [DecidableRel G.Adj] (f : CoreEmb H U G) {m : ℕ}
    (eRest : Fin m ≃ {w : W // w ∉ Set.range f.1}) (i j : Fin m) (p : Sym2 (Finset U)) : ℕ :=
  (Finset.univ.filter fun ab : Finset U × Finset U =>
    s(ab.1, ab.2) = p ∧ G.Adj (eRest i).1 (eRest j).1 ∧
      kroneckerValidV G f eRest i ab.1 ∧ kroneckerValidV G f eRest j ab.2).card

theorem kroneckerOrientCard_def {V W : Type*} [DecidableEq V] {H : SimpleGraph V}
    (U : Finset V) (G : SimpleGraph W) [DecidableRel G.Adj] (f : CoreEmb H U G) {m : ℕ}
    (eRest : Fin m ≃ {w : W // w ∉ Set.range f.1}) (i j : Fin m) (p : Sym2 (Finset U)) :
    kroneckerOrientCard U G f eRest i j p = (
      (Finset.univ.filter fun ab : Finset U × Finset U =>
        s(ab.1, ab.2) = p ∧ G.Adj (eRest i).1 (eRest j).1 ∧
          kroneckerValidV G f eRest i ab.1 ∧ kroneckerValidV G f eRest j ab.2).card) := rfl

/-- The Kronecker symmetric polynomial matrix over `(ZMod 2)[X]` encoding isolated-vertex and
matching-edge extensions of a fixed core embedding `f : H[U] ↪ G`. -/
@[expose]
noncomputable def kroneckerMatrix {V W : Type*} [DecidableEq V] {H : SimpleGraph V}
    (U : Finset V) (G : SimpleGraph W) [DecidableRel G.Adj] (f : CoreEmb H U G) {m s t : ℕ}
    (eRest : Fin m ≃ {w : W // w ∉ Set.range f.1})
    (Vtypes : Fin s ↪ Finset U) (Etypes : Fin t ↪ Sym2 (Finset U)) :
    Matrix (Fin m) (Fin m) (Polynomial (ZMod 2)) :=
  fun i j =>
    if i = j then
      1 + ∑ a ∈ Finset.univ.filter (fun a : Fin s => kroneckerValidV G f eRest i (Vtypes a)),
        (X : Polynomial (ZMod 2)) ^ ((m + 1) ^ a.1)
    else
      ∑ p ∈ Finset.univ.filter (fun p : Fin t =>
        Odd (kroneckerOrientCard U G f eRest i j (Etypes p))),
        (X : Polynomial (ZMod 2)) ^ ((m + 1) ^ (s + p.1))

theorem kroneckerMatrix_def {V W : Type*} [DecidableEq V] {H : SimpleGraph V}
    (U : Finset V) (G : SimpleGraph W) [DecidableRel G.Adj] (f : CoreEmb H U G) {m s t : ℕ}
    (eRest : Fin m ≃ {w : W // w ∉ Set.range f.1})
    (Vtypes : Fin s ↪ Finset U) (Etypes : Fin t ↪ Sym2 (Finset U)) :
    kroneckerMatrix U G f eRest Vtypes Etypes = (
      fun i j =>
        if i = j then
          1 + ∑ a ∈ Finset.univ.filter (fun a : Fin s => kroneckerValidV G f eRest i (Vtypes a)),
            (X : Polynomial (ZMod 2)) ^ ((m + 1) ^ a.1)
        else
          ∑ p ∈ Finset.univ.filter (fun p : Fin t =>
            Odd (kroneckerOrientCard U G f eRest i j (Etypes p))),
            (X : Polynomial (ZMod 2)) ^ ((m + 1) ^ (s + p.1))) := rfl

/-- The target Kronecker exponent `T` encoding the exact vertex and matching-edge multiplicities
of `H - U` in base `b = m + 1`. -/
@[expose]
def kroneckerTarget {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (U : Finset V) (m : ℕ) {s t : ℕ}
    (Vtypes : Fin s ↪ Finset U) (Etypes : Fin t ↪ Sym2 (Finset U)) : ℕ :=
  (∑ a : Fin s, isolatedTypeCount H U (Vtypes a) * (m + 1) ^ a.1) +
  (∑ p : Fin t, (2 * matchingTypeCount H U (Etypes p)) * (m + 1) ^ (s + p.1))

theorem kroneckerTarget_def {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (U : Finset V) (m : ℕ) {s t : ℕ}
    (Vtypes : Fin s ↪ Finset U) (Etypes : Fin t ↪ Sym2 (Finset U)) :
    kroneckerTarget H U m Vtypes Etypes = (
      (∑ a : Fin s, isolatedTypeCount H U (Vtypes a) * (m + 1) ^ a.1) +
      (∑ p : Fin t, (2 * matchingTypeCount H U (Etypes p)) * (m + 1) ^ (s + p.1))) := rfl

theorem kroneckerMatrix_isSymm {V W : Type*} [DecidableEq V] {H : SimpleGraph V}
    (U : Finset V) (G : SimpleGraph W) [DecidableRel G.Adj] (f : CoreEmb H U G) {m s t : ℕ}
    (eRest : Fin m ≃ {w : W // w ∉ Set.range f.1})
    (Vtypes : Fin s ↪ Finset U) (Etypes : Fin t ↪ Sym2 (Finset U)) :
    (kroneckerMatrix U G f eRest Vtypes Etypes).IsSymm := by
  refine Matrix.ext fun i j => ?_
  change kroneckerMatrix U G f eRest Vtypes Etypes j i =
    kroneckerMatrix U G f eRest Vtypes Etypes i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [kroneckerMatrix, hij, hji, ↓reduceIte]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcard_eq : kroneckerOrientCard U G f eRest j i (Etypes p) =
        kroneckerOrientCard U G f eRest i j (Etypes p) := by
      refine Finset.card_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_
      · intro ab hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
        exact ⟨by rw [Sym2.eq_swap]; exact hab.1, hab.2.1.symm, hab.2.2.2, hab.2.2.1⟩
      · intro a _ b _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro ab hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
        refine ⟨(ab.2, ab.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [Sym2.eq_swap]; exact hab.1, hab.2.1.symm, hab.2.2.2, hab.2.2.1⟩, rfl⟩
    rw [hcard_eq]

private theorem det_involution_term_eq {V W : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V)
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (f : CoreEmb H U G) {m s t : ℕ} (eRest : Fin m ≃ {w : W // w ∉ Set.range f.1})
    (Vtypes : Fin s ↪ Finset U) (Etypes : Fin t ↪ Sym2 (Finset U))
    (hVcov : ∀ A : Finset U, 0 < isolatedTypeCount H U A → A ∈ Set.range Vtypes)
    (hEcov : ∀ p : Sym2 (Finset U), 0 < matchingTypeCount H U p → p ∈ Set.range Etypes)
    (hfit : (∑ a : Fin s, isolatedTypeCount H U (Vtypes a)) +
        (∑ p : Fin t, 2 * matchingTypeCount H U (Etypes p)) ≤ m)
    [Fintype (ExtConfig H U G f eRest)]
    (π : Equiv.Perm (Fin m)) (hπsq : π * π = 1) :
    let M := kroneckerMatrix U G f eRest Vtypes Etypes
    let T := kroneckerTarget H U m Vtypes Etypes
    (∏ i : Fin m, M (π i) i).coeff T =
      ((Finset.univ.filter fun c : ExtConfig H U G f eRest => c.perm = π).card : ZMod 2) := by
  intro M T
  have : ∀ i, DecidablePred fun o : Option (Fin s) =>
      o.elim True (fun a => kroneckerValidV G f eRest i (Vtypes a)) :=
    fun i o => by cases o <;> dsimp only [Option.elim, kroneckerValidV] <;> infer_instance
  rw [prod_involution_eq_fixed_mul_pairs M
    (kroneckerMatrix_isSymm U G f eRest Vtypes Etypes) π hπsq]
  let sEq := Finset.univ.filter fun i : Fin m => π i = i
  let sLt := Finset.univ.filter fun i : Fin m => i < π i
  have hdiag : ∀ i : Fin m, M i i =
      1 + ∑ a ∈ Finset.univ.filter (fun a : Fin s => kroneckerValidV G f eRest i (Vtypes a)),
        (X : Polynomial (ZMod 2)) ^ ((m + 1) ^ a.1) := fun i => by
    dsimp only [M, kroneckerMatrix]; split_ifs with h
    · rfl
    · exact absurd rfl h
  have hoff : ∀ i ∈ sLt, M i (π i) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin t =>
        Odd (kroneckerOrientCard U G f eRest i (π i) (Etypes p))),
        (X : Polynomial (ZMod 2)) ^ ((m + 1) ^ (s + p.1)) := fun i hi => by
    have hne : i ≠ π i := ne_of_lt (Finset.mem_filter.mp hi).2
    dsimp only [M, kroneckerMatrix]; split_ifs with h
    · exact absurd h hne
    · rfl
  have hmat_eq :
      ((∏ i ∈ sEq, M i i) * (∏ i ∈ sLt, M i (π i) ^ 2)).coeff T =
        ((∏ i ∈ sEq, (1 + ∑ a ∈ Finset.univ.filter
            (fun a : Fin s => kroneckerValidV G f eRest i (Vtypes a)),
            (X : Polynomial (ZMod 2)) ^ ((m + 1) ^ a.1))) *
          (∏ i ∈ sLt, (∑ p ∈ Finset.univ.filter (fun p : Fin t =>
            Odd (kroneckerOrientCard U G f eRest i (π i) (Etypes p))),
              (X : Polynomial (ZMod 2)) ^ ((m + 1) ^ (s + p.1))) ^ 2)).coeff T := by
    refine congrArg (fun p : Polynomial (ZMod 2) => p.coeff T) ?_
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ => hdiag i)
      (Finset.prod_congr rfl fun i hi => congrArg (· ^ 2) (hoff i hi))
  have hcoeff_expand := prod_diag_mul_off_coeff sEq sLt
    (fun i a => kroneckerValidV G f eRest i (Vtypes a))
    (fun i p => kroneckerOrientCard U G f eRest i (π i) (Etypes p)) (m + 1) T
  rw [hmat_eq, hcoeff_expand, ← Finset.sum_product', ← Finset.sum_filter]
  have hnat_eq := card_sigma_eq_extConfig_perm H U G f eRest Vtypes Etypes hVcov hEcov hfit
    π hπsq sEq sLt (fun i => by simp [sEq]) (fun i => by simp [sLt])
  rw [← hnat_eq]
  push_cast
  rfl

/-- **Kronecker Symmetric-Determinant Parity Theorem**:
Let `Vtypes : Fin s ↪ Finset U` list all active isolated-vertex types (`isolatedTypeCount > 0`)
and `Etypes : Fin t ↪ Sym2 (Finset U)` list all active matching-edge types
(`matchingTypeCount > 0`), with total vertex demand
`∑ a, c1(Vtypes a) + ∑ p, 2 * c2(Etypes p) ≤ m`.
Then `((kroneckerMatrix U G f eRest Vtypes Etypes).det).coeff (kroneckerTarget H U m Vtypes Etypes)`
equals `(Nat.card (ExtSub H U f) : ZMod 2)`. -/
theorem det_coeff_target_eq_ext_parity {V W : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) (hU : IsSplittingSet H (U : Set V))
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (f : CoreEmb H U G) {m s t : ℕ} (eRest : Fin m ≃ {w : W // w ∉ Set.range f.1})
    (Vtypes : Fin s ↪ Finset U) (Etypes : Fin t ↪ Sym2 (Finset U))
    (hVcov : ∀ A : Finset U, 0 < isolatedTypeCount H U A → A ∈ Set.range Vtypes)
    (hEcov : ∀ p : Sym2 (Finset U), 0 < matchingTypeCount H U p → p ∈ Set.range Etypes)
    (hfit : (∑ a : Fin s, isolatedTypeCount H U (Vtypes a)) +
        (∑ p : Fin t, 2 * matchingTypeCount H U (Etypes p)) ≤ m) :
    (kroneckerMatrix U G f eRest Vtypes Etypes).det.coeff
        (kroneckerTarget H U m Vtypes Etypes) =
      (Nat.card (ExtSub H U f) : ZMod 2) := by
  have : Fintype (ExtConfig H U G f eRest) := Fintype.ofFinite _
  rw [det_eq_sum_involutions_char_two _ (kroneckerMatrix_isSymm U G f eRest Vtypes Etypes),
    card_extSub_eq_card_extConfig H U hU G f eRest]
  let invols := Finset.univ.filter fun π : Equiv.Perm (Fin m) => π * π = 1
  change (Polynomial.lcoeff (ZMod 2) (kroneckerTarget H U m Vtypes Etypes)) _ = _
  rw [map_sum]
  dsimp only [Polynomial.lcoeff_apply]
  rw [Finset.sum_congr rfl fun π hπ =>
      det_involution_term_eq H U G f eRest Vtypes Etypes hVcov hEcov hfit
        π (Finset.mem_filter.mp hπ).2]
  rw [← Nat.cast_sum, Nat.card_eq_fintype_card]
  congr 1
  exact (Finset.card_eq_sum_card_fiberwise (f := fun c : ExtConfig H U G f eRest => c.perm)
    (s := Finset.univ) (t := invols) fun c _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.perm_inv⟩).symm

end KroneckerDet

end Papers.arxiv_2301_01696
