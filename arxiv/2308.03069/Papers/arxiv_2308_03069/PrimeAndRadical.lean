/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "On ideals in quantales --
   I", arXiv:2308.03069, https://arxiv.org/abs/2308.03069. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03069.Basic

import Mathlib.Tactic.TFAE

/-!
# Prime, Semiprime, and Radical Ideals in Integral Commutative Quantales

This module formalizes Section 2.2 (*Prime and semiprime ideals*, `IQ.tex:587-854`) of Amartya
Goswami, *On ideals in quantales, I* (`arXiv:2308.03069`), under standard Lean axioms. (The
saturation results at `IQ.tex:856-885` are formalized in `Papers.«arxiv-2308.03069».Saturation`.)

## Main declarations

- `isPrimeIdeal_iff_idealMul`, `exists_isMinimalPrimeOver_le`,
  `finite_minimalPrimeOver_of_isNoetherianQuantale`, `isSemiprimeIdeal_iff_idealMul`,
  `inf_eq_idealMul_of_areCoprimeIdeals`, `not_isPrimeIdeal_iff_idealMul_top`,
  `not_isSemiprimeIdeal_iff_idealMul_top`: Proposition `lpsp` (`IQ.tex:604-621`) and
  counterexamples at the improper ideal `⊤`.
- `primeAvoidance`, `not_primeAvoidance_with_ne`: Prime avoidance lemma (`IQ.tex:655-659`) and
  counterexample to the unguarded `I ≠ P_j` hypothesis.
- `idealRadical_eq_sInf`, `idealPow`, `le_idealRadical`, `idealRadical_mono`, `idealRadical_idem`,
  `idealRadical_idealPow`, `idealRadical_inf`, `idealRadical_idealMul`, `iSup_idealRadical_le`,
  `idealRadical_eq_top_iff`, `idealRadical_sup_idealRadical`: Proposition `edr` and Lemma `radpr`
  (`IQ.tex:679-713`).
- `nilradical_eq_sInf_prime`, `nilradical_le_jacobsonRadical`,
  `isReduced_and_unique_minimalPrime_iff_isQuantaleDomain`: Proposition (`IQ.tex:754-769`).
- `isPrimeIdeal_iff_isMultClosed_compl`, `isPrimeIdeal_of_maximal_disjoint`,
  `mem_idealRadical_iff_forall_isMultClosed`, `exists_isMultClosed_of_isSemiprimeIdeal`,
  `isSemiprimeIdeal_tfae`, `idealRadical_isSemiprimeIdeal`, `not_isSemiprimeIdeal_tfae_top`:
  Lemmas `rpms`, `mxkp`, `rkt`, `mms`, Theorem `spkr`, its corollary (`IQ.tex:784-854`), and
  counterexample at `I = ⊤`.

## Source correspondence

- Proposition `lpsp` (`IQ.tex:604-621`): `isPrimeIdeal_iff_idealMul` (1),
  `exists_isMinimalPrimeOver_le` (2), `finite_minimalPrimeOver_of_isNoetherianQuantale` (3),
  `isSemiprimeIdeal_iff_idealMul` (4), `inf_eq_idealMul_of_areCoprimeIdeals` (5).
- Prime avoidance (`IQ.tex:655-659`): `primeAvoidance` and `not_primeAvoidance_with_ne`.
- Proposition `edr` (`IQ.tex:679-681`): `idealRadical_eq_sInf`.
- Lemma `radpr` (`IQ.tex:694-713`): `le_idealRadical` (1), `idealRadical_mono` (2),
  `idealRadical_idem` (3), `idealRadical_idealPow` (4), `idealRadical_inf` /
  `idealRadical_idealMul` (5), `iSup_idealRadical_le` (6), `idealRadical_eq_top_iff` (7),
  `idealRadical_sup_idealRadical` (8).
- Proposition (`IQ.tex:754-769`): `nilradical_eq_sInf_prime` (1),
  `nilradical_le_jacobsonRadical` (1), `isReduced_and_unique_minimalPrime_iff_isQuantaleDomain` (2).
- Lemmas `rpms`, `mxkp`, `rkt`, `mms`, Theorem `spkr`, and Corollary (`IQ.tex:784-854`).
-/

public section

namespace Papers.arxiv_2308_03069

open scoped Quantale

/-! ### Proposition `lpsp`: Prime, Minimal Prime, Semiprime, and Coprime Ideals -/

section PropositionLpsp

private theorem idealMul_principal_le {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] {I : Order.Ideal Q} {x y : Q} (hxy : x * y ∈ I) :
    idealMul (Order.Ideal.principal x) (Order.Ideal.principal y) ≤ I := by
  intro l hl
  obtain ⟨s, hs, hl⟩ := mem_idealMul_iff.mp hl
  refine I.lower hl ((Order.Ideal.finsetSup_mem_iff I).mpr fun p hp ↦ ?_)
  exact I.lower (mul_mono_both (hs p hp).1 (hs p hp).2) hxy

private theorem idealMul_sup_principal_le {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {I : Order.Ideal Q} {x y : Q} (hxy : x * y ∈ I) :
    idealMul (I ⊔ Order.Ideal.principal x) (I ⊔ Order.Ideal.principal y) ≤ I := by
  intro l hl
  obtain ⟨s, hs, hl⟩ := mem_idealMul_iff.mp hl
  refine I.lower hl ((Order.Ideal.finsetSup_mem_iff I).mpr fun p hp ↦ ?_)
  obtain ⟨m₁, hm₁, c₁, hc₁, hp1⟩ := Order.Ideal.mem_sup.mp (hs p hp).1
  obtain ⟨m₂, hm₂, c₂, hc₂, hp2⟩ := Order.Ideal.mem_sup.mp (hs p hp).2
  have hle : p.1 * p.2 ≤ (m₁ ⊔ c₁) * (m₂ ⊔ c₂) := mul_mono_both hp1 hp2
  rw [Quantale.sup_mul_distrib, Quantale.mul_sup_distrib, Quantale.mul_sup_distrib] at hle
  refine I.lower hle (I.sup_mem (I.sup_mem ?_ ?_) (I.sup_mem ?_ ?_))
  · exact I.lower (mul_le_left m₁ m₂) hm₁
  · exact I.lower (mul_le_left m₁ c₂) hm₁
  · exact I.lower (mul_le_right c₁ m₂) hm₂
  · exact I.lower (mul_mono_both hc₁ hc₂) hxy

private theorem mem_sSup_of_chain {Q : Type*} [CompleteLattice Q] {c : Set (Order.Ideal Q)}
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) {x : Q} (hx : x ∈ sSup c) :
    ∃ J ∈ c, x ∈ J := by
  obtain ⟨J₀, hJ₀⟩ := hne
  let K : Order.Ideal Q :=
    { carrier := {a : Q | ∃ J ∈ c, a ∈ J}
      lower' := fun _ _ hab ⟨J, hJ, hb⟩ ↦ ⟨J, hJ, J.lower hab hb⟩
      nonempty' := ⟨⊥, J₀, hJ₀, J₀.bot_mem⟩
      directed' := fun a ⟨J₁, hJ₁, ha⟩ b ⟨J₂, hJ₂, hb⟩ ↦ by
        rcases hc.total hJ₁ hJ₂ with h12 | h21
        · exact ⟨a ⊔ b, ⟨J₂, hJ₂, J₂.sup_mem (h12 ha) hb⟩, le_sup_left, le_sup_right⟩
        · exact ⟨a ⊔ b, ⟨J₁, hJ₁, J₁.sup_mem ha (h21 hb)⟩, le_sup_left, le_sup_right⟩ }
  have hle : sSup c ≤ K := sSup_le fun J hJ a ha ↦ ⟨J, hJ, ha⟩
  exact hle hx

/-- Proposition `lpsp`(1) (`IQ.tex:608`): an ideal `P` is prime if and only if `P` is proper and
`idealMul I J ≤ P` implies `I ≤ P ∨ J ≤ P` for all ideals `I` and `J`. -/
theorem isPrimeIdeal_iff_idealMul {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    (P : Order.Ideal Q) :
    IsPrimeIdeal P ↔
      P.IsProper ∧ ∀ I J : Order.Ideal Q, idealMul I J ≤ P → I ≤ P ∨ J ≤ P := by
  rw [isPrimeIdeal_def]
  constructor
  · rintro ⟨hprop, hprime⟩
    refine ⟨hprop, fun I J hIJ ↦ ?_⟩
    by_cases hI : I ≤ P
    · exact Or.inl hI
    · refine Or.inr fun j hj ↦ ?_
      obtain ⟨i, hiI, hiP⟩ := IsConcreteLE.not_le_iff_exists.mp hI
      exact (hprime i j (hIJ (mul_mem_idealMul hiI hj))).resolve_left hiP
  · rintro ⟨hprop, hideal⟩
    refine ⟨hprop, fun x y hxy ↦ ?_⟩
    rcases hideal (Order.Ideal.principal x) (Order.Ideal.principal y)
        (idealMul_principal_le hxy) with hx | hy
    · exact Or.inl (hx Order.Ideal.mem_principal_self)
    · exact Or.inr (hy Order.Ideal.mem_principal_self)

/-- Proposition `lpsp`(2) (`IQ.tex:610-611`): any prime ideal `P` containing an ideal `S` contains a
minimal prime ideal `P'` over `S`. -/
theorem exists_isMinimalPrimeOver_le {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    {S P : Order.Ideal Q} (hSP : S ≤ P) (hP : IsPrimeIdeal P) :
    ∃ P' : Order.Ideal Q, IsMinimalPrimeOver S P' ∧ P' ≤ P := by
  let Ω : Set (OrderDual (Order.Ideal Q)) :=
    {J | IsPrimeIdeal (OrderDual.ofDual J) ∧ S ≤ OrderDual.ofDual J ∧ OrderDual.ofDual J ≤ P}
  have hPΩ : OrderDual.toDual P ∈ Ω := ⟨hP, hSP, le_rfl⟩
  obtain ⟨m, hPm, hmax⟩ := zorn_le_nonempty₀ Ω (fun c hcΩ hchain y hyc ↦ by
    let Q₀ : Order.Ideal Q := sInf (OrderDual.ofDual '' c)
    have hSQ₀ : S ≤ Q₀ := le_sInf (Set.forall_mem_image.mpr fun z hz ↦ (hcΩ hz).2.1)
    have hQ₀P : Q₀ ≤ P := (sInf_le (Set.mem_image_of_mem _ hyc)).trans (hcΩ hyc).2.2
    have hQ₀prop : Q₀.IsProper := by
      have hPprop : P.IsProper := ((isPrimeIdeal_def P).mp hP).1
      rw [Order.Ideal.isProper_iff_top_notMem] at hPprop ⊢
      exact fun htop ↦ hPprop (hQ₀P htop)
    have hQ₀prime : IsPrimeIdeal Q₀ := by
      rw [isPrimeIdeal_def]
      refine ⟨hQ₀prop, fun a b hab ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      rw [Order.Ideal.mem_sInf, Order.Ideal.mem_sInf, not_forall, not_forall] at hnot
      obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := hnot
      rw [not_imp] at hw₁ hw₂
      obtain ⟨⟨z₁, hz₁, rfl⟩, ha⟩ := hw₁
      obtain ⟨⟨z₂, hz₂, rfl⟩, hb⟩ := hw₂
      rcases hchain.total hz₁ hz₂ with h12 | h21
      · have hQ₀z₂ : Q₀ ≤ OrderDual.ofDual z₂ :=
          sInf_le (Set.mem_image_of_mem OrderDual.ofDual hz₂)
        have hab₂ : a * b ∈ OrderDual.ofDual z₂ := hQ₀z₂ hab
        rcases ((isPrimeIdeal_def (OrderDual.ofDual z₂)).mp (hcΩ hz₂).1).2 a b hab₂ with
          ha₂ | hb₂
        · exact ha (h12 ha₂)
        · exact hb hb₂
      · have hQ₀z₁ : Q₀ ≤ OrderDual.ofDual z₁ :=
          sInf_le (Set.mem_image_of_mem OrderDual.ofDual hz₁)
        have hab₁ : a * b ∈ OrderDual.ofDual z₁ := hQ₀z₁ hab
        rcases ((isPrimeIdeal_def (OrderDual.ofDual z₁)).mp (hcΩ hz₁).1).2 a b hab₁ with
          ha₁ | hb₁
        · exact ha ha₁
        · exact hb (h21 hb₁)
    refine ⟨OrderDual.toDual Q₀, ⟨hQ₀prime, hSQ₀, hQ₀P⟩, fun z hz ↦ ?_⟩
    exact sInf_le (Set.mem_image_of_mem OrderDual.ofDual hz)) (OrderDual.toDual P) hPΩ
  refine ⟨OrderDual.ofDual m, ?_, hPm⟩
  rw [isMinimalPrimeOver_def]
  refine ⟨⟨hmax.1.1, hmax.1.2.1⟩, fun J ⟨hJp, hSJ⟩ hJm ↦ ?_⟩
  exact hmax.2 ⟨hJp, hSJ, hJm.trans hPm⟩ hJm

private def idealListProd {Q : Type*} [Mul Q] [CompleteLattice Q] :
    List (Order.Ideal Q) → Order.Ideal Q
  | [] => ⊤
  | P :: Ps => idealMul P (idealListProd Ps)

private theorem le_idealMul_top {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsIntegralQuantale Q] (I : Order.Ideal Q) : I ≤ idealMul ⊤ I := by
  intro x hx
  have h1 : (⊤ : Q) * x = x := by rw [← IsIntegralQuantale.one_eq_top, one_mul]
  rw [← h1]
  exact mul_mem_idealMul trivial hx

private theorem idealListProd_append_le {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] (L₁ L₂ : List (Order.Ideal Q)) :
    idealListProd (L₁ ++ L₂) ≤ idealMul (idealListProd L₁) (idealListProd L₂) := by
  induction L₁ with
  | nil => exact le_idealMul_top (idealListProd L₂)
  | cons P L₁ ih =>
    calc
      idealListProd ((P :: L₁) ++ L₂) = idealMul P (idealListProd (L₁ ++ L₂)) := rfl
      _ ≤ idealMul P (idealMul (idealListProd L₁) (idealListProd L₂)) := idealMul_mono le_rfl ih
      _ ≤ idealMul (idealMul P (idealListProd L₁)) (idealListProd L₂) := by
        intro l hl
        obtain ⟨s, hs, hl⟩ := mem_idealMul_iff.mp hl
        refine (idealMul (idealMul P (idealListProd L₁)) (idealListProd L₂)).lower hl
          ((Order.Ideal.finsetSup_mem_iff _).mpr fun p hp ↦ ?_)
        obtain ⟨t, ht, hp2⟩ := mem_idealMul_iff.mp (hs p hp).2
        have hmul : p.1 * p.2 ≤ t.sup (fun q ↦ (p.1 * q.1) * q.2) := by
          calc
            p.1 * p.2 ≤ p.1 * (t.sup (fun q ↦ q.1 * q.2)) := mul_mono_both le_rfl hp2
            _ = t.sup (fun q ↦ p.1 * (q.1 * q.2)) := by
              simp only [Finset.sup_eq_iSup, Quantale.mul_iSup_distrib]
              refine iSup_congr fun q ↦ ?_
              by_cases hq : q ∈ t <;> simp [hq]
            _ = t.sup (fun q ↦ (p.1 * q.1) * q.2) := by
              refine Finset.sup_congr rfl fun q _ ↦ (mul_assoc p.1 q.1 q.2).symm
        refine (idealMul (idealMul P (idealListProd L₁)) (idealListProd L₂)).lower hmul
          ((Order.Ideal.finsetSup_mem_iff _).mpr fun q hq ↦ ?_)
        exact mul_mem_idealMul (mul_mem_idealMul (hs p hp).1 (ht q hq).1) (ht q hq).2

private theorem exists_prime_le_of_idealListProd_le {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] {L : List (Order.Ideal Q)} {P : Order.Ideal Q}
    (hP : IsPrimeIdeal P) (hprod : idealListProd L ≤ P) : ∃ P' ∈ L, P' ≤ P := by
  induction L with
  | nil =>
    exfalso
    have hprop := ((isPrimeIdeal_def P).mp hP).1
    rw [Order.Ideal.isProper_iff_top_notMem] at hprop
    exact hprop (hprod trivial)
  | cons Q' L ih =>
    rcases ((isPrimeIdeal_iff_idealMul P).mp hP).2 Q' (idealListProd L) hprod with hQ' | hL
    · exact ⟨Q', List.mem_cons_self, hQ'⟩
    · obtain ⟨P', hmem, hle⟩ := ih hL
      exact ⟨P', List.mem_cons_of_mem Q' hmem, hle⟩

/-- Proposition `lpsp`(3) (`IQ.tex:613-615`): if `I` is a proper ideal in a Noetherian quantale `Q`,
then `Q` has only finitely many minimal prime ideals over `I`. -/
theorem finite_minimalPrimeOver_of_isNoetherianQuantale {Q : Type*} [CommMonoid Q]
    [CompleteLattice Q] [IsQuantale Q] [IsIntegralQuantale Q] (hN : IsNoetherianQuantale Q)
    {I : Order.Ideal Q} : {P : Order.Ideal Q | IsMinimalPrimeOver I P}.Finite := by
  have hwf : WellFounded ((· > ·) : Order.Ideal Q → Order.Ideal Q → Prop) :=
    (isNoetherianQuantale_def Q).mp hN
  have hall : ∀ J : Order.Ideal Q, I ≤ J → ∃ L : List (Order.Ideal Q),
      (∀ P ∈ L, IsPrimeIdeal P ∧ I ≤ P) ∧ idealListProd L ≤ J := by
    by_contra hnot
    push Not at hnot
    let S : Set (Order.Ideal Q) :=
      {J | I ≤ J ∧ ∀ L : List (Order.Ideal Q), (∀ P ∈ L, IsPrimeIdeal P ∧ I ≤ P) →
        ¬ (idealListProd L ≤ J)}
    obtain ⟨M, ⟨hIM, hM⟩, hmax⟩ := hwf.has_min S hnot
    have hMne : M ≠ ⊤ := fun htop ↦ hM [] (by simp) (by simp [htop, idealListProd])
    have hMprop : M.IsProper := Order.Ideal.isProper_of_ne_top hMne
    have hMnotprime : ¬ IsPrimeIdeal M := fun hMp ↦
      hM [M] (by simp [hMp, hIM]) ((idealMul_le_inf M ⊤).trans inf_le_left)
    obtain ⟨a, b, hab, haM, hbM⟩ := by
      have := mt (fun h ↦ (isPrimeIdeal_def M).mpr ⟨hMprop, h⟩) hMnotprime
      push Not at this
      exact this
    let A := M ⊔ Order.Ideal.principal a
    let B := M ⊔ Order.Ideal.principal b
    have hMA : M < A := lt_of_le_of_ne le_sup_left fun hEq ↦
      haM (hEq ▸ (le_sup_right : Order.Ideal.principal a ≤ A) Order.Ideal.mem_principal_self)
    have hMB : M < B := lt_of_le_of_ne le_sup_left fun hEq ↦
      hbM (hEq ▸ (le_sup_right : Order.Ideal.principal b ≤ B) Order.Ideal.mem_principal_self)
    have hAnotS : A ∉ S := fun hAS ↦ hmax A hAS hMA
    have hBnotS : B ∉ S := fun hBS ↦ hmax B hBS hMB
    obtain ⟨L₁, hL₁p, hL₁le⟩ : ∃ L₁ : List (Order.Ideal Q),
        (∀ P ∈ L₁, IsPrimeIdeal P ∧ I ≤ P) ∧ idealListProd L₁ ≤ A := by
      by_contra h
      push Not at h
      exact hAnotS ⟨hIM.trans le_sup_left, h⟩
    obtain ⟨L₂, hL₂p, hL₂le⟩ : ∃ L₂ : List (Order.Ideal Q),
        (∀ P ∈ L₂, IsPrimeIdeal P ∧ I ≤ P) ∧ idealListProd L₂ ≤ B := by
      by_contra h
      push Not at h
      exact hBnotS ⟨hIM.trans le_sup_left, h⟩
    refine hM (L₁ ++ L₂) (fun P hP ↦ ?_) ?_
    · rcases List.mem_append.mp hP with h1 | h2
      · exact hL₁p P h1
      · exact hL₂p P h2
    · exact (idealListProd_append_le L₁ L₂).trans
        ((idealMul_mono hL₁le hL₂le).trans (idealMul_sup_principal_le hab))
  obtain ⟨L, hLp, hLle⟩ := hall I le_rfl
  classical
  refine Set.Finite.subset L.toFinset.finite_toSet fun P hPmin ↦ ?_
  have hPmin' := (isMinimalPrimeOver_def I P).mp hPmin
  rw [Finset.mem_coe, List.mem_toFinset]
  obtain ⟨P', hP'L, hP'P⟩ := exists_prime_le_of_idealListProd_le hPmin'.1.1 (hLle.trans hPmin'.1.2)
  have hPP' : P ≤ P' := hPmin'.2 (hLp P' hP'L) hP'P
  exact le_antisymm hPP' hP'P ▸ hP'L

/-- Proposition `lpsp`(4) (`IQ.tex:617`): an ideal `I` is semiprime if and only if `I` is proper and
`idealMul J J ≤ I` implies `J ≤ I` for every ideal `J`. -/
theorem isSemiprimeIdeal_iff_idealMul {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    (I : Order.Ideal Q) :
    IsSemiprimeIdeal I ↔ I.IsProper ∧ ∀ J : Order.Ideal Q, idealMul J J ≤ I → J ≤ I := by
  rw [isSemiprimeIdeal_def]
  constructor
  · rintro ⟨hprop, hsemi⟩
    refine ⟨hprop, fun J hJJ j hj ↦ hsemi j ?_⟩
    rw [sq]
    exact hJJ (mul_mem_idealMul hj hj)
  · rintro ⟨hprop, hideal⟩
    refine ⟨hprop, fun x hx ↦ ?_⟩
    rw [sq] at hx
    exact hideal (Order.Ideal.principal x) (idealMul_principal_le hx) Order.Ideal.mem_principal_self

/-- Proposition `lpsp`(5) (`IQ.tex:619`): if `I` and `J` are coprime ideals in `Q`, then
`I ⊓ J = idealMul I J`. -/
theorem inf_eq_idealMul_of_areCoprimeIdeals {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {I J : Order.Ideal Q} (h : AreCoprimeIdeals I J) :
    I ⊓ J = idealMul I J := by
  rw [areCoprimeIdeals_def] at h
  apply le_antisymm _ (idealMul_le_inf I J)
  intro x hx
  rw [Order.Ideal.mem_inf] at hx
  have htop : (⊤ : Q) ∈ I ⊔ J := by
    rw [h]
    trivial
  obtain ⟨i, hi, j, hj, hij⟩ := Order.Ideal.mem_sup.mp htop
  have hsup : i ⊔ j = ⊤ := top_le_iff.mp hij
  have hx_eq : x = i * x ⊔ x * j := by
    calc
      x = x * 1 := (mul_one x).symm
      _ = x * ⊤ := by rw [IsIntegralQuantale.one_eq_top]
      _ = x * (i ⊔ j) := by rw [hsup]
      _ = x * i ⊔ x * j := Quantale.mul_sup_distrib
      _ = i * x ⊔ x * j := by rw [mul_comm x i]
  rw [hx_eq]
  exact (idealMul I J).sup_mem (mul_mem_idealMul hi hx.2) (mul_mem_idealMul hx.1 hj)

end PropositionLpsp

/-! ### Prime Avoidance Lemma (`IQ.tex:655-659`) -/

section PrimeAvoidance

private def elemListProd {Q : Type*} [Mul Q] [One Q] : List Q → Q
  | [] => 1
  | x :: xs => x * elemListProd xs

private theorem exists_mem_of_elemListProd_mem_prime {Q : Type*} [CommMonoid Q]
    [CompleteLattice Q] [IsIntegralQuantale Q] {P : Order.Ideal Q} (hP : IsPrimeIdeal P) :
    ∀ {L : List Q}, elemListProd L ∈ P → ∃ x ∈ L, x ∈ P
  | [], hprod => by
    exfalso
    have hprop := ((isPrimeIdeal_def P).mp hP).1
    rw [Order.Ideal.isProper_iff_top_notMem, ← IsIntegralQuantale.one_eq_top] at hprop
    exact hprop hprod
  | x :: xs, hprod => by
    rcases ((isPrimeIdeal_def P).mp hP).2 x (elemListProd xs) hprod with hx | hxs
    · exact ⟨x, List.mem_cons_self, hx⟩
    · obtain ⟨y, hy, hyP⟩ := exists_mem_of_elemListProd_mem_prime hP hxs
      exact ⟨y, List.mem_cons_of_mem x hy, hyP⟩

private theorem elemListProd_mem_of_mul_closed {Q : Type*} [CommMonoid Q]
    {I : Set Q} (hmul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I) :
    ∀ {L : List Q}, L ≠ [] → (∀ x ∈ L, x ∈ I) → elemListProd L ∈ I
  | [], hne, _ => (hne rfl).elim
  | [x], _, hx => by
    dsimp [elemListProd]
    rw [mul_one]
    exact hx x List.mem_cons_self
  | x :: y :: xs, _, hx => by
    dsimp [elemListProd]
    exact hmul x (hx x List.mem_cons_self) _
      (elemListProd_mem_of_mul_closed hmul (List.cons_ne_nil y xs) fun z hz ↦
        hx z (List.mem_cons_of_mem x hz))

/-- Prime avoidance lemma (`IQ.tex:655-659`, repaired): if `I ⊆ Q` is nonempty and closed under `⊔`
and `*`, `P_0, …, P_{n-1}` are ideals of `Q` with `P_j` prime for `j ≥ 2`, and `I ⊈ P_j` for all
`j`, then there exists `x ∈ I` avoiding every `P_j`. -/
theorem primeAvoidance {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] {I : Set Q} (hI : I.Nonempty)
    (hsup : ∀ x ∈ I, ∀ y ∈ I, x ⊔ y ∈ I) (hmul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I) :
    ∀ {n : ℕ} (P : Fin n → Order.Ideal Q),
      (∀ j : Fin n, 2 ≤ j.1 → IsPrimeIdeal (P j)) →
      (∀ j : Fin n, ¬ (I ⊆ P j)) →
      ∃ x ∈ I, ∀ j : Fin n, x ∉ P j
  | 0, _, _, _ => by
    obtain ⟨x, hx⟩ := hI
    exact ⟨x, hx, fun j ↦ Fin.elim0 j⟩
  | 1, P, _, hnot => by
    obtain ⟨x, hxI, hxP⟩ := Set.not_subset.mp (hnot 0)
    refine ⟨x, hxI, fun j ↦ ?_⟩
    fin_cases j
    exact hxP
  | n + 2, P, hP, hnot => by
    have hex : ∀ i : Fin (n + 2), ∃ x ∈ I, ∀ j : Fin (n + 2), j ≠ i → x ∉ P j := by
      intro i
      let Pi : Fin (n + 1) → Order.Ideal Q := fun k ↦ P (i.succAbove k)
      have hPi : ∀ k : Fin (n + 1), 2 ≤ k.1 → IsPrimeIdeal (Pi k) := by
        intro k hk
        refine hP (i.succAbove k) (hk.trans ?_)
        by_cases hki : k.castSucc < i
        · simp [Fin.succAbove, hki]
        · simp [Fin.succAbove, hki]
      obtain ⟨x, hxI, hxPi⟩ := primeAvoidance hI hsup hmul Pi hPi fun k ↦ hnot (i.succAbove k)
      refine ⟨x, hxI, fun j hji ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      exact hxPi k
    choose x hxI hxavoid using hex
    by_cases hsome : ∃ i : Fin (n + 2), x i ∉ P i
    · obtain ⟨i, hi⟩ := hsome
      refine ⟨x i, hxI i, fun j ↦ ?_⟩
      by_cases hji : j = i
      · exact hji ▸ hi
      · exact hxavoid i j hji
    · push Not at hsome
      cases n with
      | zero =>
        refine ⟨x 0 ⊔ x 1, hsup _ (hxI 0) _ (hxI 1), fun j ↦ ?_⟩
        fin_cases j
        · exact fun hmem ↦ hxavoid 1 0 (by decide) ((P 0).lower le_sup_right hmem)
        · exact fun hmem ↦ hxavoid 0 1 (by decide) ((P 1).lower le_sup_left hmem)
      | succ m =>
        let last : Fin (m + 3) := Fin.last (m + 2)
        have hlast_prime : IsPrimeIdeal (P last) := hP last (by simp [last])
        let prefixList : List Q := List.ofFn fun k : Fin (m + 2) ↦ x k.castSucc
        have hne : prefixList ≠ [] := by
          simp [prefixList]
        let prodPrefix : Q := elemListProd prefixList
        have hprodI : prodPrefix ∈ I := by
          refine elemListProd_mem_of_mul_closed hmul hne fun z hz ↦ ?_
          rw [List.mem_ofFn] at hz
          obtain ⟨k, rfl⟩ := hz
          exact hxI k.castSucc
        refine ⟨prodPrefix ⊔ x last, hsup _ hprodI _ (hxI last), fun j hmem ↦ ?_⟩
        by_cases hj : j = last
        · rw [hj] at hmem
          have hprodP : prodPrefix ∈ P last := (P last).lower le_sup_left hmem
          obtain ⟨z, hzL, hzP⟩ := exists_mem_of_elemListProd_mem_prime hlast_prime hprodP
          rw [List.mem_ofFn] at hzL
          obtain ⟨k, rfl⟩ := hzL
          exact hxavoid k.castSucc last (Fin.castSucc_ne_last k).symm hzP
        · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
          exact hxavoid last k.castSucc (Fin.castSucc_ne_last k)
            ((P k.castSucc).lower le_sup_right hmem)

private abbrev Bool2 := Set (Fin 2)

private instance instCommMonoidBool2 : CommMonoid Bool2 where
  mul a b := a ∩ b
  mul_assoc := Set.inter_assoc
  one := Set.univ
  one_mul := Set.univ_inter
  mul_one := Set.inter_univ
  mul_comm := Set.inter_comm

private instance instIsQuantaleBool2 : IsQuantale Bool2 where
  mul_sSup_distrib x S := by
    ext i
    simp [HMul.hMul, Mul.mul, Set.sSup_eq_sUnion, Set.mem_iUnion]
  sSup_mul_distrib S y := by
    ext i
    simp [HMul.hMul, Mul.mul, Set.sSup_eq_sUnion, Set.mem_iUnion]
    tauto

private instance instIsIntegralQuantaleBool2 : IsIntegralQuantale Bool2 where
  one_eq_top := rfl

/-- Counterexample showing that replacing `¬ (I ⊆ P j)` by `I ≠ (P j : Set Q)` in `IQ.tex:657`
fails: in `Q = Set (Fin 2)` (with `* = ∩`), `I = {∅}` is nonempty and closed under `⊔` and `*`,
and `I ≠ (P 0 : Set (Set (Fin 2)))` for `P 0 = principal {0}`, yet every element of `I` lies in
`P 0`. -/
theorem not_primeAvoidance_with_ne :
    ∃ (Q : Type) (_ : CommMonoid Q) (_ : CompleteLattice Q) (_ : IsQuantale Q)
      (_ : IsIntegralQuantale Q) (I : Set Q) (P : Fin 1 → Order.Ideal Q),
      I.Nonempty ∧
      (∀ x ∈ I, ∀ y ∈ I, x ⊔ y ∈ I) ∧
      (∀ x ∈ I, ∀ y ∈ I, x * y ∈ I) ∧
      (∀ j : Fin 1, 2 ≤ j.1 → IsPrimeIdeal (P j)) ∧
      (∀ j : Fin 1, I ≠ (P j : Set Q)) ∧
      ¬ ∃ x ∈ I, ∀ j : Fin 1, x ∉ P j := by
  let I : Set Bool2 := {∅}
  let P : Fin 1 → Order.Ideal Bool2 := fun _ ↦ Order.Ideal.principal ({0} : Bool2)
  refine ⟨Bool2, inferInstance, inferInstance, inferInstance, inferInstance,
    I, P, ⟨∅, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl _ rfl; exact Set.union_self ∅
  · rintro _ rfl _ rfl; exact Set.inter_self ∅
  · intro j hj; omega
  · intro j hEq
    fin_cases j
    have hmem : ({0} : Bool2) ∈ (P 0 : Set Bool2) := Order.Ideal.mem_principal_self
    rw [← hEq] at hmem
    simp only [I, Set.mem_singleton_iff] at hmem
    exact Set.singleton_ne_empty (0 : Fin 2) hmem
  · rintro ⟨x, hxI, hxnot⟩
    rw [Set.mem_singleton_iff] at hxI
    subst hxI
    exact hxnot 0 (P 0).bot_mem

end PrimeAvoidance

/-! ### Proposition `edr` and Lemma `radpr`: Radical of an Ideal -/

section IdealRadicalProperties

private theorem mem_of_pow_mem_prime {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    {P : Order.Ideal Q} (hP : IsPrimeIdeal P) {x : Q} :
    ∀ {n : ℕ}, 0 < n → x ^ n ∈ P → x ∈ P
  | 0, hn, _ => (lt_irrefl 0 hn).elim
  | 1, _, hx => by simpa using hx
  | n + 2, _, hx => by
    rw [pow_succ] at hx
    rcases ((isPrimeIdeal_def P).mp hP).2 _ _ hx with h1 | h2
    · exact mem_of_pow_mem_prime hP (Nat.succ_pos n) h1
    · exact h2

/-- Proposition `edr` (`IQ.tex:679-681`): the radical of an ideal `I` equals the infimum of all
prime ideals containing `I`. -/
theorem idealRadical_eq_sInf {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I : Order.Ideal Q) :
    idealRadical I = sInf {P : Order.Ideal Q | IsPrimeIdeal P ∧ I ≤ P} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨n, hn, hxn⟩ := mem_idealRadical_iff.mp hx
    rw [Order.Ideal.mem_sInf]
    rintro P ⟨hPp, hIP⟩
    exact mem_of_pow_mem_prime hPp hn (hIP hxn)
  · intro x hx
    by_contra hxrad
    let Ω : Set (Order.Ideal Q) := {J | I ≤ J ∧ ∀ n : ℕ, 0 < n → x ^ n ∉ J}
    have hIΩ : I ∈ Ω := ⟨le_rfl, fun n hn hxn ↦ hxrad (mem_idealRadical_iff.mpr ⟨n, hn, hxn⟩)⟩
    obtain ⟨P, hIP, hmax⟩ := zorn_le_nonempty₀ Ω (fun c hcΩ hchain y hyc ↦ by
      refine ⟨sSup c, ⟨(hcΩ hyc).1.trans (le_sSup hyc), fun n hn hxn ↦ ?_⟩, fun z hz ↦ le_sSup hz⟩
      obtain ⟨J, hJc, hxnJ⟩ := mem_sSup_of_chain hchain ⟨y, hyc⟩ hxn
      exact (hcΩ hJc).2 n hn hxnJ) I hIΩ
    have hPprop : P.IsProper :=
      Order.Ideal.isProper_of_notMem (by simpa using hmax.1.2 1 Nat.one_pos)
    have hPprime : IsPrimeIdeal P := by
      rw [isPrimeIdeal_def]
      refine ⟨hPprop, fun a b hab ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      let A := P ⊔ Order.Ideal.principal a
      let B := P ⊔ Order.Ideal.principal b
      have hPA : P < A := lt_of_le_of_ne le_sup_left fun hEq ↦
        hnot.1 (hEq ▸ (le_sup_right : Order.Ideal.principal a ≤ A) Order.Ideal.mem_principal_self)
      have hPB : P < B := lt_of_le_of_ne le_sup_left fun hEq ↦
        hnot.2 (hEq ▸ (le_sup_right : Order.Ideal.principal b ≤ B) Order.Ideal.mem_principal_self)
      have hAnot : A ∉ Ω := fun hAΩ ↦ (hmax.2 hAΩ hPA.le).not_gt hPA
      have hBnot : B ∉ Ω := fun hBΩ ↦ (hmax.2 hBΩ hPB.le).not_gt hPB
      obtain ⟨n, hn, hxnA⟩ : ∃ n : ℕ, 0 < n ∧ x ^ n ∈ A := by
        by_contra h
        push Not at h
        exact hAnot ⟨hIP.trans le_sup_left, h⟩
      obtain ⟨m, hm, hxmB⟩ : ∃ m : ℕ, 0 < m ∧ x ^ m ∈ B := by
        by_contra h
        push Not at h
        exact hBnot ⟨hIP.trans le_sup_left, h⟩
      have hxnm : x ^ (n + m) ∈ P := by
        rw [pow_add]
        exact idealMul_sup_principal_le hab (mul_mem_idealMul hxnA hxmB)
      exact hmax.1.2 (n + m) (Nat.add_pos_left hn m) hxnm
    rw [Order.Ideal.mem_sInf] at hx
    have hxP : x ∈ P := hx P ⟨hPprime, hIP⟩
    exact hmax.1.2 1 Nat.one_pos (by simpa using hxP)

/-- The `n`-th ideal power `I ^ n`, defined recursively with `idealPow I 0 = ⊤` and
`idealPow I (n + 1) = idealMul (idealPow I n) I`. -/
@[expose] def idealPow {Q : Type*} [Mul Q] [CompleteLattice Q]
    (I : Order.Ideal Q) : ℕ → Order.Ideal Q
  | 0 => ⊤
  | n + 1 => idealMul (idealPow I n) I

/-- Base case `idealPow I 0 = ⊤`. -/
@[simp]
theorem idealPow_zero {Q : Type*} [Mul Q] [CompleteLattice Q]
    (I : Order.Ideal Q) : idealPow I 0 = ⊤ := rfl

/-- Recursive step `idealPow I (n + 1) = idealMul (idealPow I n) I`. -/
@[simp]
theorem idealPow_succ {Q : Type*} [Mul Q] [CompleteLattice Q]
    (I : Order.Ideal Q) (n : ℕ) : idealPow I (n + 1) = idealMul (idealPow I n) I := rfl

/-- For `0 < n`, `idealPow I n ≤ I`. -/
theorem idealPow_le_self {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I : Order.Ideal Q) : ∀ {n : ℕ}, 0 < n → idealPow I n ≤ I
  | 0, hn => (lt_irrefl 0 hn).elim
  | 1, _ => (idealMul_le_inf ⊤ I).trans inf_le_right
  | _ + 2, _ => (idealMul_le_inf _ I).trans inf_le_right

/-- If `x ∈ I`, then `x ^ n ∈ idealPow I n` for every `n : ℕ`. -/
theorem pow_mem_idealPow {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] {I : Order.Ideal Q} {x : Q} (hx : x ∈ I) :
    ∀ n : ℕ, x ^ n ∈ idealPow I n
  | 0 => trivial
  | n + 1 => by
    rw [pow_succ, idealPow_succ]
    exact mul_mem_idealMul (pow_mem_idealPow hx n) hx

/-- Lemma `radpr`(1) (`IQ.tex:697`): `I ≤ idealRadical I`. -/
theorem le_idealRadical {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I : Order.Ideal Q) : I ≤ idealRadical I :=
  fun x hx ↦ mem_idealRadical_iff.mpr ⟨1, Nat.one_pos, by simpa using hx⟩

/-- Lemma `radpr`(2) (`IQ.tex:699`): `idealRadical` is monotone. -/
theorem idealRadical_mono {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] {I J : Order.Ideal Q} (h : I ≤ J) :
    idealRadical I ≤ idealRadical J := by
  intro x hx
  obtain ⟨n, hn, hxn⟩ := mem_idealRadical_iff.mp hx
  exact mem_idealRadical_iff.mpr ⟨n, hn, h hxn⟩

/-- Lemma `radpr`(3) (`IQ.tex:701`): `idealRadical` is idempotent. -/
theorem idealRadical_idem {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I : Order.Ideal Q) :
    idealRadical (idealRadical I) = idealRadical I := by
  apply le_antisymm _ (le_idealRadical (idealRadical I))
  intro x hx
  obtain ⟨n, hn, hxn⟩ := mem_idealRadical_iff.mp hx
  obtain ⟨m, hm, hxm⟩ := mem_idealRadical_iff.mp hxn
  refine mem_idealRadical_iff.mpr ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  rw [pow_mul]
  exact hxm

/-- Lemma `radpr`(4) (`IQ.tex:703`): for every positive integer `n`,
`idealRadical I = idealRadical (idealPow I n)`. -/
theorem idealRadical_idealPow {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I : Order.Ideal Q) {n : ℕ} (hn : 0 < n) :
    idealRadical I = idealRadical (idealPow I n) := by
  apply le_antisymm _ (idealRadical_mono (idealPow_le_self I hn))
  intro x hx
  obtain ⟨m, hm, hxm⟩ := mem_idealRadical_iff.mp hx
  refine mem_idealRadical_iff.mpr ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [pow_mul]
  exact pow_mem_idealPow hxm n

/-- Lemma `radpr`(5), first equality (`IQ.tex:705`):
`idealRadical (I ⊓ J) = idealRadical I ⊓ idealRadical J`. -/
theorem idealRadical_inf {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I J : Order.Ideal Q) :
    idealRadical (I ⊓ J) = idealRadical I ⊓ idealRadical J := by
  apply le_antisymm (le_inf (idealRadical_mono inf_le_left) (idealRadical_mono inf_le_right))
  intro x hx
  rw [Order.Ideal.mem_inf, mem_idealRadical_iff, mem_idealRadical_iff] at hx
  obtain ⟨⟨n, hn, hxn⟩, ⟨m, hm, hxm⟩⟩ := hx
  refine mem_idealRadical_iff.mpr ⟨n + m, Nat.add_pos_left hn m, ?_⟩
  rw [Order.Ideal.mem_inf]
  exact ⟨I.lower (pow_anti (Nat.le_add_right n m)) hxn,
    J.lower (pow_anti (Nat.le_add_left m n)) hxm⟩

/-- Lemma `radpr`(5), second equality (`IQ.tex:705`):
`idealRadical (I ⊓ J) = idealRadical (idealMul I J)`. -/
theorem idealRadical_idealMul {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I J : Order.Ideal Q) :
    idealRadical (I ⊓ J) = idealRadical (idealMul I J) := by
  apply le_antisymm _ (idealRadical_mono (idealMul_le_inf I J))
  rw [idealRadical_idealPow (I ⊓ J) (n := 2) (by decide)]
  refine idealRadical_mono ?_
  calc
    idealPow (I ⊓ J) 2 = idealMul (idealMul ⊤ (I ⊓ J)) (I ⊓ J) := rfl
    _ ≤ idealMul (I ⊓ J) (I ⊓ J) := idealMul_mono ((idealMul_le_inf ⊤ _).trans inf_le_right) le_rfl
    _ ≤ idealMul I J := idealMul_mono inf_le_left inf_le_right

/-- Lemma `radpr`(6) (`IQ.tex:707`): `⨆ i, idealRadical (I i) ≤ idealRadical (⨆ i, I i)`. -/
theorem iSup_idealRadical_le {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] {ι : Sort*} (I : ι → Order.Ideal Q) :
    (⨆ i, idealRadical (I i)) ≤ idealRadical (⨆ i, I i) :=
  iSup_le fun i ↦ idealRadical_mono (le_iSup I i)

/-- Lemma `radpr`(7) (`IQ.tex:709`): `idealRadical I = ⊤ ↔ I = ⊤`. -/
theorem idealRadical_eq_top_iff {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I : Order.Ideal Q) :
    idealRadical I = ⊤ ↔ I = ⊤ := by
  constructor
  · intro h
    have htop : (⊤ : Q) ∈ idealRadical I := by
      rw [h]
      trivial
    obtain ⟨n, _, htopn⟩ := mem_idealRadical_iff.mp htop
    rw [← IsIntegralQuantale.one_eq_top, one_pow, IsIntegralQuantale.one_eq_top] at htopn
    exact top_le_iff.mp fun x _ ↦ I.lower le_top htopn
  · rintro rfl
    exact top_le_iff.mp (le_idealRadical ⊤)

/-- Lemma `radpr`(8) (`IQ.tex:711`): `idealRadical (I ⊔ J) = idealRadical (idealRadical I ⊔
idealRadical J)`. -/
theorem idealRadical_sup_idealRadical {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I J : Order.Ideal Q) :
    idealRadical (I ⊔ J) = idealRadical (idealRadical I ⊔ idealRadical J) := by
  apply le_antisymm (idealRadical_mono (sup_le_sup (le_idealRadical I) (le_idealRadical J)))
  calc
    idealRadical (idealRadical I ⊔ idealRadical J) ≤
        idealRadical (idealRadical (I ⊔ J)) :=
      idealRadical_mono (sup_le (idealRadical_mono le_sup_left) (idealRadical_mono le_sup_right))
    _ = idealRadical (I ⊔ J) := idealRadical_idem (I ⊔ J)

end IdealRadicalProperties

/-! ### Nilradical, Jacobson Radical, and Quantale Domains (`IQ.tex:754-769`) -/

section NilradicalAndDomains

/-- Every maximal ideal in an integral commutative quantale is prime. -/
theorem IsPrimeIdeal.of_isMaximal {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] {M : Order.Ideal Q} (hM : M.IsMaximal) : IsPrimeIdeal M := by
  rw [isPrimeIdeal_def]
  refine ⟨hM.toIsProper, fun x y hxy ↦ ?_⟩
  by_cases hx : x ∈ M
  · exact Or.inl hx
  · refine Or.inr ?_
    have hlt : M < M ⊔ Order.Ideal.principal x := lt_of_le_of_ne le_sup_left fun hEq ↦
      hx (hEq ▸ (le_sup_right : Order.Ideal.principal x ≤ M ⊔ Order.Ideal.principal x)
        Order.Ideal.mem_principal_self)
    have htop_eq : M ⊔ Order.Ideal.principal x = ⊤ := hM.isCoatom.2 _ hlt
    have htop : (⊤ : Q) ∈ M ⊔ Order.Ideal.principal x := by
      rw [htop_eq]
      trivial
    obtain ⟨m, hm, c, hc, hmc⟩ := Order.Ideal.mem_sup.mp htop
    have hsup : m ⊔ c = ⊤ := top_le_iff.mp hmc
    have hy_eq : y = m * y ⊔ c * y := by
      calc
        y = y * 1 := (mul_one y).symm
        _ = y * ⊤ := by rw [IsIntegralQuantale.one_eq_top]
        _ = y * (m ⊔ c) := by rw [hsup]
        _ = y * m ⊔ y * c := Quantale.mul_sup_distrib
        _ = m * y ⊔ c * y := by rw [mul_comm y m, mul_comm y c]
    rw [hy_eq]
    exact M.sup_mem (M.lower (mul_le_left m y) hm) (M.lower (mul_mono_left hc y) hxy)

/-- Proposition (`IQ.tex:758`, first part): `nilradical Q` equals the infimum of all prime ideals
in `Q`. -/
theorem nilradical_eq_sInf_prime (Q : Type*) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] :
    nilradical Q = sInf {P : Order.Ideal Q | IsPrimeIdeal P} := by
  have h := idealRadical_eq_sInf (⊥ : Order.Ideal Q)
  ext x
  simp only [SetLike.mem_coe, mem_nilradical_iff, Order.Ideal.mem_sInf]
  constructor
  · rintro ⟨n, hn, hxn⟩ P hP
    have hmem : x ∈ idealRadical (⊥ : Order.Ideal Q) :=
      mem_idealRadical_iff.mpr ⟨n, hn, le_bot_iff.mpr hxn⟩
    rw [h, Order.Ideal.mem_sInf] at hmem
    exact hmem P ⟨hP, bot_le⟩
  · intro hall
    have hmem : x ∈ sInf {P : Order.Ideal Q | IsPrimeIdeal P ∧ (⊥ : Order.Ideal Q) ≤ P} := by
      rw [Order.Ideal.mem_sInf]
      rintro P ⟨hP, _⟩
      exact hall P hP
    rw [← h, mem_idealRadical_iff] at hmem
    obtain ⟨n, hn, hxn⟩ := hmem
    exact ⟨n, hn, le_bot_iff.mp hxn⟩

/-- Proposition (`IQ.tex:758`, second part): `nilradical Q ≤ jacobsonRadical Q`. -/
theorem nilradical_le_jacobsonRadical (Q : Type*) [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] :
    nilradical Q ≤ jacobsonRadical Q := by
  intro x hx
  rw [mem_jacobsonRadical_iff]
  intro M hM
  rw [nilradical_eq_sInf_prime, Order.Ideal.mem_sInf] at hx
  exact hx M (IsPrimeIdeal.of_isMaximal hM)

/-- A quantale `Q` is a quantale domain if and only if `⊥` is a prime ideal (`IQ.tex:749`). -/
theorem isQuantaleDomain_iff_isPrimeIdeal_bot (Q : Type*) [Mul Q] [CompleteLattice Q] :
    IsQuantaleDomain Q ↔ IsPrimeIdeal (⊥ : Order.Ideal Q) := by
  rw [isQuantaleDomain_def, isPrimeIdeal_def]
  constructor
  · rintro ⟨hbot, hdom⟩
    refine ⟨Order.Ideal.isProper_of_ne_top fun hEq ↦ hbot ?_, fun x y hxy ↦ ?_⟩
    · have htop : (⊤ : Q) ∈ (⊥ : Order.Ideal Q) := by
        rw [hEq]
        trivial
      exact top_le_iff.mp htop
    · rcases hdom x y (le_bot_iff.mp hxy) with hx | hy
      · exact Or.inl (le_bot_iff.mpr hx)
      · exact Or.inr (le_bot_iff.mpr hy)
  · rintro ⟨hprop, hprime⟩
    refine ⟨fun hbot ↦ ?_, fun x y hxy ↦ ?_⟩
    · rw [Order.Ideal.isProper_iff_top_notMem] at hprop
      exact hprop (le_bot_iff.mpr hbot.symm)
    · have hmem : x * y ∈ (⊥ : Order.Ideal Q) := le_bot_iff.mpr hxy
      rcases hprime x y hmem with hx | hy
      · exact Or.inl (le_bot_iff.mp hx)
      · exact Or.inr (le_bot_iff.mp hy)

/-- Proposition (`IQ.tex:766-767`): `Q` is reduced and has a unique minimal prime ideal over `⊥` if
and only if `Q` is a quantale domain. -/
theorem isReduced_and_unique_minimalPrime_iff_isQuantaleDomain (Q : Type*) [CommMonoid Q]
    [CompleteLattice Q] [IsQuantale Q] [IsIntegralQuantale Q] :
    (IsReducedQuantale Q ∧ ∃! P : Order.Ideal Q, IsMinimalPrimeOver ⊥ P) ↔
      IsQuantaleDomain Q := by
  rw [isQuantaleDomain_iff_isPrimeIdeal_bot, isReducedQuantale_def]
  constructor
  · rintro ⟨hred, P, hPmin, hPuniq⟩
    have hPmin' := (isMinimalPrimeOver_def ⊥ P).mp hPmin
    have hPbot : P = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hxP
      by_contra hxbot
      have hxnil : x ∉ nilradical Q := by
        rw [hred]
        exact hxbot
      rw [nilradical_eq_sInf_prime, Order.Ideal.mem_sInf, not_forall] at hxnil
      obtain ⟨P', hP'⟩ := hxnil
      rw [not_imp] at hP'
      obtain ⟨P'', hP''min, hP''P'⟩ := exists_isMinimalPrimeOver_le bot_le hP'.1
      have hEq : P'' = P := hPuniq P'' hP''min
      exact hP'.2 (hP''P' (hEq ▸ hxP))
    exact hPbot ▸ hPmin'.1.1
  · intro hbot
    refine ⟨?_, ⊥, (isMinimalPrimeOver_def ⊥ ⊥).mpr ⟨⟨hbot, bot_le⟩, fun _ _ _ ↦ bot_le⟩,
      fun P hPmin ↦ ?_⟩
    · apply le_antisymm _ bot_le
      rw [nilradical_eq_sInf_prime]
      exact sInf_le hbot
    · apply le_antisymm _ bot_le
      exact ((isMinimalPrimeOver_def ⊥ P).mp hPmin).2 ⟨hbot, bot_le⟩ bot_le

end NilradicalAndDomains

/-! ### Multiplicatively Closed Sets and Radical Ideals (`IQ.tex:784-854`) -/

section MultiplicativelyClosed

/-- Lemma `rpms` (`IQ.tex:784-786`): an ideal `P` is prime if and only if `P` is proper and its
complement `Pᶜ` is multiplicatively closed. -/
theorem isPrimeIdeal_iff_isMultClosed_compl {Q : Type*} [Mul Q] [CompleteLattice Q]
    (P : Order.Ideal Q) :
    IsPrimeIdeal P ↔ P.IsProper ∧ IsMultClosed (P : Set Q)ᶜ := by
  rw [isPrimeIdeal_def, isMultClosed_def]
  constructor
  · rintro ⟨hprop, hprime⟩
    refine ⟨hprop, (Order.Ideal.isProper_iff_top_notMem.mp hprop), fun x hx y hy hxy ↦ ?_⟩
    rcases hprime x y hxy with hxP | hyP
    · exact hx hxP
    · exact hy hyP
  · rintro ⟨hprop, _, hmul⟩
    refine ⟨hprop, fun x y hxy ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    exact hmul x hnot.1 y hnot.2 hxy

/-- Lemma `mxkp` (`IQ.tex:794-796`): if `S` is multiplicatively closed and `P` is an ideal maximal
with respect to `Disjoint (P : Set Q) S`, then `P` is a prime ideal. -/
theorem isPrimeIdeal_of_maximal_disjoint {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {S : Set Q} (hS : IsMultClosed S) {P : Order.Ideal Q}
    (hP : Maximal (fun J : Order.Ideal Q ↦ Disjoint (J : Set Q) S) P) :
    IsPrimeIdeal P := by
  rw [isMultClosed_def] at hS
  rw [isPrimeIdeal_def]
  have hPprop : P.IsProper :=
    Order.Ideal.isProper_of_notMem fun htop ↦ Set.disjoint_left.mp hP.1 htop hS.1
  refine ⟨hPprop, fun x y hxy ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  let A := P ⊔ Order.Ideal.principal x
  let B := P ⊔ Order.Ideal.principal y
  have hPA : P < A := lt_of_le_of_ne le_sup_left fun hEq ↦
    hnot.1 (hEq ▸ (le_sup_right : Order.Ideal.principal x ≤ A) Order.Ideal.mem_principal_self)
  have hPB : P < B := lt_of_le_of_ne le_sup_left fun hEq ↦
    hnot.2 (hEq ▸ (le_sup_right : Order.Ideal.principal y ≤ B) Order.Ideal.mem_principal_self)
  have hAnot : ¬ Disjoint (A : Set Q) S := fun hdisj ↦ (hP.2 hdisj hPA.le).not_gt hPA
  have hBnot : ¬ Disjoint (B : Set Q) S := fun hdisj ↦ (hP.2 hdisj hPB.le).not_gt hPB
  rw [Set.not_disjoint_iff] at hAnot hBnot
  obtain ⟨s₁, hs₁A, hs₁S⟩ := hAnot
  obtain ⟨s₂, hs₂B, hs₂S⟩ := hBnot
  have hmulP : s₁ * s₂ ∈ P := idealMul_sup_principal_le hxy (mul_mem_idealMul hs₁A hs₂B)
  exact Set.disjoint_left.mp hP.1 hmulP (hS.2 s₁ hs₁S s₂ hs₂S)

private theorem pow_mem_of_isMultClosed {Q : Type*} [Monoid Q] [LE Q] [OrderTop Q]
    {S : Set Q} (hS : IsMultClosed S) {x : Q} (hx : x ∈ S) :
    ∀ {n : ℕ}, 0 < n → x ^ n ∈ S
  | 0, hn => (lt_irrefl 0 hn).elim
  | 1, _ => by simpa using hx
  | n + 2, _ => by
    rw [pow_succ]
    exact ((isMultClosed_def S).mp hS).2 _ (pow_mem_of_isMultClosed hS hx (Nat.succ_pos n)) x hx

/-- Lemma `rkt` (`IQ.tex:809-811`): `x ∈ idealRadical I` if and only if every multiplicatively
closed subset containing `x` intersects `I`. -/
theorem mem_idealRadical_iff_forall_isMultClosed {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] (I : Order.Ideal Q) (x : Q) :
    x ∈ idealRadical I ↔
      ∀ S : Set Q, IsMultClosed S → x ∈ S → (S ∩ (I : Set Q)).Nonempty := by
  rw [mem_idealRadical_iff]
  constructor
  · rintro ⟨n, hn, hxn⟩ S hS hxS
    exact ⟨x ^ n, pow_mem_of_isMultClosed hS hxS hn, hxn⟩
  · intro hall
    by_contra hxrad
    let S : Set Q := {y : Q | ∃ n : ℕ, x ^ n ≤ y}
    have hS : IsMultClosed S := by
      rw [isMultClosed_def]
      refine ⟨⟨0, le_top⟩, ?_⟩
      rintro y₁ ⟨n, hn⟩ y₂ ⟨m, hm⟩
      refine ⟨n + m, ?_⟩
      rw [pow_add]
      exact mul_mono_both hn hm
    obtain ⟨y, ⟨n, hny⟩, hyI⟩ := hall S hS ⟨1, by rw [pow_one]⟩
    have hxnI : x ^ n ∈ I := I.lower hny hyI
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, IsIntegralQuantale.one_eq_top] at hxnI
      exact hxrad ⟨1, Nat.one_pos, by rw [pow_one]; exact I.lower le_top hxnI⟩
    · exact hxrad ⟨n, hn, hxnI⟩

/-- Lemma `mms` (`IQ.tex:819-821`): if `I` is a semiprime ideal and `x ∉ I`, then there exists a
multiplicatively closed subset `S` containing `x` and disjoint from `I`. -/
theorem exists_isMultClosed_of_isSemiprimeIdeal {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {I : Order.Ideal Q} (hI : IsSemiprimeIdeal I)
    {x : Q} (hx : x ∉ I) :
    ∃ S : Set Q, IsMultClosed S ∧ x ∈ S ∧ Disjoint S (I : Set Q) := by
  rw [isSemiprimeIdeal_def] at hI
  let seq : ℕ → Q := fun n ↦ x ^ (2 ^ n)
  have hseq_notMem : ∀ n : ℕ, seq n ∉ I := by
    intro n
    induction n with
    | zero => simpa [seq] using hx
    | succ n ih =>
      intro hmem
      have hsq : (seq n) ^ 2 ∈ I := by
        dsimp [seq] at hmem ⊢
        rw [← pow_mul, ← pow_succ]
        exact hmem
      exact ih (hI.2 (seq n) hsq)
  have hseq_anti : Antitone seq := fun m n hmn ↦
    pow_anti (Nat.pow_le_pow_right (by omega) hmn)
  let S : Set Q := {y : Q | y = ⊤ ∨ ∃ n : ℕ, seq n ≤ y}
  refine ⟨S, ?_, Or.inr ⟨0, by simp [seq]⟩, ?_⟩
  · rw [isMultClosed_def]
    refine ⟨Or.inl rfl, ?_⟩
    rintro a (rfl | ⟨m, hm⟩) b (rfl | ⟨n, hn⟩)
    · exact Or.inl (by rw [← IsIntegralQuantale.one_eq_top, one_mul])
    · refine Or.inr ⟨n, ?_⟩
      rw [← IsIntegralQuantale.one_eq_top, one_mul]
      exact hn
    · refine Or.inr ⟨m, ?_⟩
      rw [← IsIntegralQuantale.one_eq_top, mul_one]
      exact hm
    · refine Or.inr ⟨max m n + 1, ?_⟩
      have hkm : seq (max m n) ≤ a := (hseq_anti (le_max_left m n)).trans hm
      have hkn : seq (max m n) ≤ b := (hseq_anti (le_max_right m n)).trans hn
      have hsucc : seq (max m n + 1) = seq (max m n) * seq (max m n) := by
        dsimp [seq]
        rw [pow_succ, pow_mul, sq]
      rw [hsucc]
      exact mul_mono_both hkm hkn
  · rw [Set.disjoint_left]
    rintro y (rfl | ⟨n, hny⟩) hyI
    · exact Order.Ideal.isProper_iff_top_notMem.mp hI.1 hyI
    · exact hseq_notMem n (I.lower hny hyI)

/-- Theorem `spkr` (`IQ.tex:833-843`): for any proper ideal `I`, the following are equivalent:
(1) `I` is semiprime, (2) `I` is an infimum of prime ideals, and (3) `I` is radical. -/
theorem isSemiprimeIdeal_tfae {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] {I : Order.Ideal Q} (hI : I.IsProper) :
    List.TFAE [
      IsSemiprimeIdeal I,
      ∃ ℱ : Set (Order.Ideal Q), (∀ P ∈ ℱ, IsPrimeIdeal P) ∧ I = sInf ℱ,
      IsRadicalIdeal I
    ] := by
  tfae_have 1 → 3 := by
    intro hsemi
    rw [isRadicalIdeal_def]
    apply le_antisymm _ (le_idealRadical I)
    intro x hxrad
    by_contra hxI
    obtain ⟨S, hS, hxS, hdisj⟩ := exists_isMultClosed_of_isSemiprimeIdeal hsemi hxI
    obtain ⟨y, hyS, hyI⟩ := (mem_idealRadical_iff_forall_isMultClosed I x).mp hxrad S hS hxS
    exact Set.disjoint_left.mp hdisj hyS hyI
  tfae_have 3 → 2 := by
    intro hrad
    rw [isRadicalIdeal_def] at hrad
    refine ⟨{P : Order.Ideal Q | IsPrimeIdeal P ∧ I ≤ P}, fun P hP ↦ hP.1, ?_⟩
    rw [← idealRadical_eq_sInf, hrad]
  tfae_have 2 → 1 := by
    rintro ⟨ℱ, hℱ, rfl⟩
    rw [isSemiprimeIdeal_def]
    refine ⟨hI, fun x hx ↦ ?_⟩
    rw [Order.Ideal.mem_sInf] at hx ⊢
    intro P hP
    rw [sq] at hx
    rcases ((isPrimeIdeal_def P).mp (hℱ P hP)).2 x x (hx P hP) with h | h <;> exact h
  tfae_finish

/-- Corollary (`IQ.tex:851-854`): for every proper ideal `I`, `idealRadical I` is the smallest
semiprime ideal containing `I`. -/
theorem idealRadical_isSemiprimeIdeal {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] {I : Order.Ideal Q} (hI : I.IsProper) :
    IsSemiprimeIdeal (idealRadical I) ∧ I ≤ idealRadical I ∧
      ∀ J : Order.Ideal Q, IsSemiprimeIdeal J → I ≤ J → idealRadical I ≤ J := by
  have hrad_prop : (idealRadical I).IsProper := by
    rw [Order.Ideal.isProper_iff_ne_top] at hI ⊢
    exact fun hEq ↦ hI ((idealRadical_eq_top_iff I).mp hEq)
  have hJprop : ∀ J : Order.Ideal Q, IsSemiprimeIdeal J → J.IsProper :=
    fun J hJ ↦ ((isSemiprimeIdeal_def J).mp hJ).1
  have hrad_iff := isSemiprimeIdeal_tfae hrad_prop
  have hrad_rad : IsRadicalIdeal (idealRadical I) :=
    (isRadicalIdeal_def (idealRadical I)).mpr (idealRadical_idem I)
  have hrad_semi : IsSemiprimeIdeal (idealRadical I) := (hrad_iff.out 3 1).mp hrad_rad
  refine ⟨hrad_semi, le_idealRadical I, fun J hJ hIJ ↦ ?_⟩
  have hJiff := isSemiprimeIdeal_tfae (hJprop J hJ)
  have hJrad : IsRadicalIdeal J := (hJiff.out 1 3).mp hJ
  calc
    idealRadical I ≤ idealRadical J := idealRadical_mono hIJ
    _ = J := (isRadicalIdeal_def J).mp hJrad

end MultiplicativelyClosed

/-! ### Counterexamples for the Improper Ideal `⊤` (`IQ.tex:608, 617, 835, 853`) -/

section TopPropernessCounterexamples

/-- Counterexample showing why `P.IsProper` is needed in Proposition `lpsp`(1) (`IQ.tex:608`):
on `Q = Set (Fin 1)` (with `* = ∩`), the improper ideal `⊤` satisfies
`∀ I J, idealMul I J ≤ ⊤ → I ≤ ⊤ ∨ J ≤ ⊤` trivially, yet `⊤` is not prime. -/
theorem not_isPrimeIdeal_iff_idealMul_top :
    let _ : CommMonoid (Set (Fin 1)) := frameCommMonoid (Set (Fin 1))
    ¬ IsPrimeIdeal (⊤ : Order.Ideal (Set (Fin 1))) ∧
      ∀ I J : Order.Ideal (Set (Fin 1)), idealMul I J ≤ ⊤ → I ≤ ⊤ ∨ J ≤ ⊤ := by
  dsimp only
  let _ : CommMonoid (Set (Fin 1)) := frameCommMonoid (Set (Fin 1))
  refine ⟨fun hP ↦ Order.Ideal.isProper_iff_ne_top.mp ((isPrimeIdeal_def _).mp hP).1 rfl,
    fun _ _ _ ↦ Or.inl le_top⟩

/-- Counterexample showing why `I.IsProper` is needed in Proposition `lpsp`(4) (`IQ.tex:617`):
on `Q = Set (Fin 1)` (with `* = ∩`), the improper ideal `⊤` satisfies
`∀ J, idealMul J J ≤ ⊤ → J ≤ ⊤` trivially, yet `⊤` is not semiprime. -/
theorem not_isSemiprimeIdeal_iff_idealMul_top :
    let _ : CommMonoid (Set (Fin 1)) := frameCommMonoid (Set (Fin 1))
    ¬ IsSemiprimeIdeal (⊤ : Order.Ideal (Set (Fin 1))) ∧
      ∀ J : Order.Ideal (Set (Fin 1)), idealMul J J ≤ ⊤ → J ≤ ⊤ := by
  dsimp only
  let _ : CommMonoid (Set (Fin 1)) := frameCommMonoid (Set (Fin 1))
  refine ⟨fun hI ↦ Order.Ideal.isProper_iff_ne_top.mp ((isSemiprimeIdeal_def _).mp hI).1 rfl,
    fun _ _ ↦ le_top⟩

/-- Counterexample showing why `I.IsProper` is needed in Theorem `spkr` (`IQ.tex:835`) and its
corollary (`IQ.tex:853`): on `Q = Set (Fin 1)` (with `* = ∩`), `⊤` is not semiprime, yet
`⊤ = sInf {P | IsPrimeIdeal P ∧ ⊤ ≤ P}` (empty `sInf`) and `idealRadical ⊤ = ⊤`. -/
theorem not_isSemiprimeIdeal_tfae_top :
    let _ : CommMonoid (Set (Fin 1)) := frameCommMonoid (Set (Fin 1))
    have _ : IsQuantale (Set (Fin 1)) := isQuantale_of_frame (Set (Fin 1))
    have _ : IsIntegralQuantale (Set (Fin 1)) := isIntegralQuantale_of_frame (Set (Fin 1))
    ¬ IsSemiprimeIdeal (⊤ : Order.Ideal (Set (Fin 1))) ∧
      (⊤ : Order.Ideal (Set (Fin 1))) =
        sInf {P : Order.Ideal (Set (Fin 1)) | IsPrimeIdeal P ∧ ⊤ ≤ P} ∧
      idealRadical (⊤ : Order.Ideal (Set (Fin 1))) = ⊤ := by
  dsimp only
  let _ : CommMonoid (Set (Fin 1)) := frameCommMonoid (Set (Fin 1))
  have _ : IsQuantale (Set (Fin 1)) := isQuantale_of_frame (Set (Fin 1))
  have _ : IsIntegralQuantale (Set (Fin 1)) := isIntegralQuantale_of_frame (Set (Fin 1))
  refine ⟨fun hI ↦ Order.Ideal.isProper_iff_ne_top.mp ((isSemiprimeIdeal_def _).mp hI).1 rfl,
    ?_, ?_⟩
  · have hemp : {P : Order.Ideal (Set (Fin 1)) | IsPrimeIdeal P ∧ ⊤ ≤ P} = ∅ := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hP htop
      exact Order.Ideal.isProper_iff_ne_top.mp ((isPrimeIdeal_def _).mp hP).1 (top_le_iff.mp htop)
    rw [hemp, sInf_empty]
  · exact top_le_iff.mp (le_idealRadical (⊤ : Order.Ideal (Set (Fin 1))))

end TopPropernessCounterexamples

end Papers.arxiv_2308_03069
