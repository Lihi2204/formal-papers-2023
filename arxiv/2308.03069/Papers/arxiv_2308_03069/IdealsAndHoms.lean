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

import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Finset.Image

/-!
# Ideal Arithmetic, Annihilators, Maximal Ideals, and Quantale Homomorphisms

This module formalizes the remainder of Section 2.1 of Amartya Goswami,
*On ideals in quantales, I* (`arXiv:2308.03069`), covering:

- Proposition `bpi` (`IQ.tex:343-388`): all 20 algebraic identities and inequalities for ideal
  multiplication `idealMul`, ideal residuals `idealColon`, meets, and joins.
- Quantale structure on `Order.Ideal Q` (`IQ.tex:449-451`): `idealCommMonoid`, `idealIsQuantale`,
  and `idealIsIntegralQuantale`.
- Annihilator properties (`IQ.tex:468-478`): antitonicity, double annihilator inclusion, and
  triple annihilator stability.
- Existence of maximal ideals (`IQ.tex:504-515`, Theorem `emi` and Corollary `eicm`) and a
  sufficient condition for a quantale to have a unique maximal ideal (`IQ.tex:520-522`).
- Theorem `cep` (`IQ.tex:548-566`): the Galois connection, bijection on closed ideals, and
  compatibility with meets, products, and residuals under quantale homomorphisms.

## Main declarations

- `idealMul_assoc`, `idealMul_comm`, `top_idealMul`, `bot_idealMul`, `idealMul_iSup`,
  `idealMul_inf_le`, `idealMul_sup_sup_le`, `idealMul_sup_eq_top_of_sup_eq_top`,
  `inf_sup_eq_sup_of_sup_eq_top`, `idealMul_idealColon_le`, `le_idealColon`,
  `le_iff_idealColon_eq_top`, `idealColon_top`, `le_idealColon_idealMul`, `iInf_idealColon`,
  `iInf_idealColon_le_idealColon_iSup`, `idealColon_idealColon`, `idealColon_sup_right`,
  `idealColon_inf_left`: Proposition `bpi` (`IQ.tex:343-388`, together with `idealMul_le_inf`).
- `idealCommMonoid`, `idealIsQuantale`, `idealIsIntegralQuantale`: quantale structure on
  `Order.Ideal Q` (`IQ.tex:449-451`).
- `annihilator_anti`, `subset_annihilator_annihilator`, `annihilator_annihilator_annihilator`:
  basic properties of annihilators (`IQ.tex:468-478`).
- `exists_isMaximal`, `exists_le_isMaximal`, `isLocalQuantale_of_notMem_isUnit`: maximal
  ideals and local quantale criterion (`IQ.tex:504-522`).
- `idealExtensionContractionGC`, `idealExtensionContractionEquiv`, `idealExtension_inf_le`,
  `idealExtension_idealMul`, `idealExtension_idealColon_le`, `idealContraction_inf`,
  `idealMul_idealContraction_le`, `idealContraction_idealColon_le`:
  Theorem `cep` (`IQ.tex:548-566`).
-/

public section

namespace Papers.arxiv_2308_03069

open scoped Quantale

/-! ### Auxiliary Lattice and Finite-Supremum Lemmas -/

section Aux

private theorem mul_finset_sup {Q α : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    (a : Q) (s : Finset α) (f : α → Q) :
    a * s.sup f = s.sup (fun x ↦ a * f x) := by
  simp only [Finset.sup_eq_iSup, Quantale.mul_iSup_distrib]
  refine iSup_congr fun x ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx]

private theorem mem_iSup_ideal_iff {Q ι : Type*} [CompleteLattice Q]
    {J : ι → Order.Ideal Q} {x : Q} :
    x ∈ (⨆ i, J i) ↔
      ∃ s : Finset (Σ _ : ι, Q), (∀ p ∈ s, p.2 ∈ J p.1) ∧ x ≤ s.sup (fun p ↦ p.2) := by
  let K : Order.Ideal Q :=
    { carrier := {y : Q | ∃ s : Finset (Σ _ : ι, Q),
        (∀ p ∈ s, p.2 ∈ J p.1) ∧ y ≤ s.sup (fun p ↦ p.2)}
      lower' := fun _ _ hxy ⟨s, hs, hy⟩ ↦ ⟨s, hs, hxy.trans hy⟩
      nonempty' := ⟨⊥, ⟨∅, by simp, by simp⟩⟩
      directed' := fun a ⟨s₁, hs₁, ha⟩ b ⟨s₂, hs₂, hb⟩ ↦ by
        classical
        refine ⟨a ⊔ b, ⟨s₁ ∪ s₂, fun p hp ↦ ?_, ?_⟩, le_sup_left, le_sup_right⟩
        · rcases Finset.mem_union.mp hp with hp | hp
          · exact hs₁ p hp
          · exact hs₂ p hp
        · rw [Finset.sup_union]
          exact sup_le_sup ha hb }
  have hK : (⨆ i, J i) = K := by
    apply le_antisymm
    · refine iSup_le fun i y hy ↦ ?_
      refine ⟨{⟨i, y⟩}, by simp [hy], ?_⟩
      simp
    · rintro y ⟨s, hs, hy⟩
      refine (⨆ i, J i).lower hy ((Order.Ideal.finsetSup_mem_iff _).mpr fun p hp ↦ ?_)
      exact le_iSup J p.1 (hs p hp)
  rw [hK]
  rfl

private theorem mem_iInf_ideal_iff {Q ι : Type*} [CompleteLattice Q]
    {I : ι → Order.Ideal Q} {x : Q} :
    x ∈ (⨅ i, I i) ↔ ∀ i, x ∈ I i := by
  rw [iInf, Order.Ideal.mem_sInf]
  simp

private theorem idealColon_mono_left {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    {I₁ I₂ : Order.Ideal Q} (h : I₁ ≤ I₂) (J : Order.Ideal Q) :
    idealColon I₁ J ≤ idealColon I₂ J := by
  intro x hx
  rw [mem_idealColon_iff] at hx ⊢
  exact fun j hj ↦ h (hx j hj)

private theorem idealColon_anti_right {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    (I : Order.Ideal Q) {J₁ J₂ : Order.Ideal Q} (h : J₁ ≤ J₂) :
    idealColon I J₂ ≤ idealColon I J₁ := by
  intro x hx
  rw [mem_idealColon_iff] at hx ⊢
  exact fun j hj ↦ hx j (h hj)

end Aux

/-! ### Proposition `bpi`: Basic Properties of Ideal Operations (`IQ.tex:343-388`) -/

section IdealProperties

/-- Proposition `bpi`(2): ideal multiplication is commutative. -/
theorem idealMul_comm {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    (I J : Order.Ideal Q) : idealMul I J = idealMul J I := by
  classical
  ext l
  simp only [SetLike.mem_coe, mem_idealMul_iff]
  constructor
  · rintro ⟨s, hs, hl⟩
    refine ⟨s.image Prod.swap, fun q hq ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact ⟨(hs p hp).2, (hs p hp).1⟩
    · rw [Finset.sup_image]
      refine hl.trans (Finset.sup_mono_fun fun p _ ↦ ?_)
      exact (mul_comm p.1 p.2).le
  · rintro ⟨s, hs, hl⟩
    refine ⟨s.image Prod.swap, fun q hq ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact ⟨(hs p hp).2, (hs p hp).1⟩
    · rw [Finset.sup_image]
      refine hl.trans (Finset.sup_mono_fun fun p _ ↦ ?_)
      exact (mul_comm p.1 p.2).le

private theorem idealMul_assoc_le {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    (I J K : Order.Ideal Q) :
    idealMul I (idealMul J K) ≤ idealMul (idealMul I J) K := by
  classical
  intro l hl0
  rcases mem_idealMul_iff.mp hl0 with ⟨s, hs, hl⟩
  choose t ht hsup using fun p (hp : p ∈ s) ↦ (mem_idealMul_iff.mp (hs p hp).2)
  let u : Finset (Q × Q) :=
    s.attach.biUnion fun p ↦ (t p.1 p.2).image fun q ↦ (p.1.1 * q.1, q.2)
  refine mem_idealMul_iff.mpr ⟨u, fun r hr ↦ ?_, ?_⟩
  · rcases Finset.mem_biUnion.mp hr with ⟨p, _, hq⟩
    rcases Finset.mem_image.mp hq with ⟨q, hq', rfl⟩
    exact ⟨mul_mem_idealMul (hs p.1 p.2).1 (ht p.1 p.2 q hq').1, (ht p.1 p.2 q hq').2⟩
  · refine hl.trans ?_
    rw [← Finset.sup_attach]
    refine Finset.sup_le fun p _ ↦ ?_
    calc
      p.1.1 * p.1.2 ≤ p.1.1 * (t p.1 p.2).sup (fun q ↦ q.1 * q.2) :=
        mul_mono_both le_rfl (hsup p.1 p.2)
      _ = (t p.1 p.2).sup (fun q ↦ p.1.1 * (q.1 * q.2)) :=
        mul_finset_sup _ _ _
      _ ≤ u.sup (fun r ↦ r.1 * r.2) := by
        refine Finset.sup_le fun q hq ↦ ?_
        rw [← mul_assoc]
        have hmem : (p.1.1 * q.1, q.2) ∈ u :=
          Finset.mem_biUnion.mpr ⟨p, Finset.mem_attach _ _, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
        exact Finset.le_sup (f := fun r : Q × Q ↦ r.1 * r.2) hmem

/-- Proposition `bpi`(1): ideal multiplication is associative. -/
theorem idealMul_assoc {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    (I J K : Order.Ideal Q) :
    idealMul I (idealMul J K) = idealMul (idealMul I J) K := by
  apply le_antisymm (idealMul_assoc_le I J K)
  calc
    idealMul (idealMul I J) K = idealMul K (idealMul J I) := by
      rw [idealMul_comm (idealMul I J) K, idealMul_comm I J]
    _ ≤ idealMul (idealMul K J) I := idealMul_assoc_le K J I
    _ = idealMul I (idealMul J K) := by
      rw [idealMul_comm (idealMul K J) I, idealMul_comm K J]

/-- Proposition `bpi`(3): `⊤` is a left multiplicative identity on ideals. -/
@[simp]
theorem top_idealMul {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I : Order.Ideal Q) : idealMul ⊤ I = I := by
  apply le_antisymm
  · exact (idealMul_le_inf ⊤ I).trans inf_le_right
  · intro i hi
    have h1 : (⊤ : Q) * i = i := by
      rw [← IsIntegralQuantale.one_eq_top, one_mul]
    rw [← h1]
    exact mul_mem_idealMul trivial hi

/-- Right multiplicative identity law `idealMul I ⊤ = I`. -/
@[simp]
theorem idealMul_top {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I : Order.Ideal Q) : idealMul I ⊤ = I := by
  rw [idealMul_comm, top_idealMul]

/-- Proposition `bpi`(4): `⊥` is a left absorbing element for ideal multiplication. -/
@[simp]
theorem bot_idealMul {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I : Order.Ideal Q) : idealMul ⊥ I = ⊥ :=
  le_antisymm ((idealMul_le_inf ⊥ I).trans inf_le_left) bot_le

/-- Right absorbing element law `idealMul I ⊥ = ⊥`. -/
@[simp]
theorem idealMul_bot {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I : Order.Ideal Q) : idealMul I ⊥ = ⊥ := by
  rw [idealMul_comm, bot_idealMul]

/-- Proposition `bpi`(5): ideal multiplication distributes over arbitrary joins on the right. -/
theorem idealMul_iSup {Q ι : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    (I : Order.Ideal Q) (J : ι → Order.Ideal Q) :
    idealMul I (⨆ i, J i) = ⨆ i, idealMul I (J i) := by
  apply le_antisymm
  · intro l hl0
    rcases mem_idealMul_iff.mp hl0 with ⟨s, hs, hl⟩
    refine (⨆ i, idealMul I (J i)).lower hl
      ((Order.Ideal.finsetSup_mem_iff _).mpr fun p hp ↦ ?_)
    rcases mem_iSup_ideal_iff.mp (hs p hp).2 with ⟨t, ht, hp2⟩
    have hprod : p.1 * p.2 ≤ t.sup (fun q ↦ p.1 * q.2) := by
      calc
        p.1 * p.2 ≤ p.1 * t.sup (fun q ↦ q.2) := mul_mono_both le_rfl hp2
        _ = t.sup (fun q ↦ p.1 * q.2) := mul_finset_sup _ _ _
    refine (⨆ i, idealMul I (J i)).lower hprod
      ((Order.Ideal.finsetSup_mem_iff _).mpr fun q hq ↦ ?_)
    exact le_iSup (fun i ↦ idealMul I (J i)) q.1
      (mul_mem_idealMul (hs p hp).1 (ht q hq))
  · exact iSup_le fun i ↦ idealMul_mono le_rfl (le_iSup J i)

/-- Left distributivity of ideal multiplication over arbitrary joins. -/
theorem iSup_idealMul {Q ι : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    (I : ι → Order.Ideal Q) (J : Order.Ideal Q) :
    idealMul (⨆ i, I i) J = ⨆ i, idealMul (I i) J := by
  rw [idealMul_comm, idealMul_iSup]
  exact iSup_congr fun i ↦ idealMul_comm J (I i)

/-- Binary join right distributivity for ideal multiplication. -/
theorem idealMul_sup {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    (I J K : Order.Ideal Q) :
    idealMul I (J ⊔ K) = idealMul I J ⊔ idealMul I K := by
  rw [sup_eq_iSup, idealMul_iSup]
  apply le_antisymm
  · refine iSup_le fun b ↦ ?_
    cases b <;> simp
  · refine sup_le ?_ ?_
    · exact le_iSup (fun b : Bool ↦ idealMul I (cond b J K)) true
    · exact le_iSup (fun b : Bool ↦ idealMul I (cond b J K)) false

/-- Binary join left distributivity for ideal multiplication. -/
theorem sup_idealMul {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    (I J K : Order.Ideal Q) :
    idealMul (I ⊔ J) K = idealMul I K ⊔ idealMul J K := by
  rw [idealMul_comm, idealMul_sup, idealMul_comm K I, idealMul_comm K J]

/-- Proposition `bpi`(7): `idealMul I (J ⊓ K) ≤ idealMul I J ⊓ idealMul I K`. -/
theorem idealMul_inf_le {Q : Type*} [Mul Q] [CompleteLattice Q]
    (I J K : Order.Ideal Q) :
    idealMul I (J ⊓ K) ≤ idealMul I J ⊓ idealMul I K :=
  le_inf (idealMul_mono le_rfl inf_le_left) (idealMul_mono le_rfl inf_le_right)

/-- Corrected Proposition `bpi`(8) (`IQ.tex:361, 406`):
`idealMul (I ⊔ K) (J ⊔ K) ≤ idealMul I J ⊔ K`. -/
theorem idealMul_sup_sup_le {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I J K : Order.Ideal Q) :
    idealMul (I ⊔ K) (J ⊔ K) ≤ idealMul I J ⊔ K := by
  rw [sup_idealMul, idealMul_sup, idealMul_sup]
  refine sup_le (sup_le le_sup_left ?_) (sup_le ?_ ?_)
  · exact ((idealMul_le_inf I K).trans inf_le_right).trans le_sup_right
  · exact ((idealMul_le_inf K J).trans inf_le_left).trans le_sup_right
  · exact ((idealMul_le_inf K K).trans inf_le_left).trans le_sup_right

/-- Counterexample to the literal statement of Proposition `bpi`(8) (`IQ.tex:361`): on
`Set (Fin 3)` (with `* = ∩`), taking `I = ⊥`, `J = ⊤`, `K = ⊥` gives
`(I ⊔ J) * (J ⊔ K) = ⊤` while `(I * J) ⊔ K = ⊥`. -/
theorem not_forall_idealMul_sup_sup_le :
    ∃ (I J K : Order.Ideal (Set (Fin 3))),
      ¬ (@idealMul (Set (Fin 3)) (frameCommMonoid (Set (Fin 3))).toMul inferInstance
          (I ⊔ J) (J ⊔ K) ≤
        @idealMul (Set (Fin 3)) (frameCommMonoid (Set (Fin 3))).toMul inferInstance
          I J ⊔ K) := by
  let cm := frameCommMonoid (Set (Fin 3))
  let iq := isQuantale_of_frame (Set (Fin 3))
  let iiq := isIntegralQuantale_of_frame (Set (Fin 3))
  refine ⟨⊥, ⊤, ⊥, fun h ↦ ?_⟩
  rw [bot_sup_eq, sup_bot_eq, @top_idealMul _ cm inferInstance iq iiq,
    @bot_idealMul _ cm inferInstance iq iiq, bot_sup_eq] at h
  have hmem : (Set.univ : Set (Fin 3)) ∈ (⊥ : Order.Ideal (Set (Fin 3))) := h trivial
  exact Set.notMem_empty (0 : Fin 3) (Order.Ideal.mem_principal.mp hmem trivial)

/-- Proposition `bpi`(9): if `I ⊔ K = ⊤` and `J ⊔ K = ⊤`, then `idealMul I J ⊔ K = ⊤`. -/
theorem idealMul_sup_eq_top_of_sup_eq_top {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {I J K : Order.Ideal Q}
    (hIK : I ⊔ K = ⊤) (hJK : J ⊔ K = ⊤) :
    idealMul I J ⊔ K = ⊤ := by
  apply le_antisymm le_top
  calc
    (⊤ : Order.Ideal Q) = idealMul ⊤ ⊤ := (top_idealMul ⊤).symm
    _ = idealMul (I ⊔ K) (J ⊔ K) := by rw [hIK, hJK]
    _ ≤ idealMul I J ⊔ K := idealMul_sup_sup_le I J K

/-- Proposition `bpi`(10): if `I ⊔ K = ⊤`, then `(I ⊓ J) ⊔ K = J ⊔ K`. -/
theorem inf_sup_eq_sup_of_sup_eq_top {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {I J K : Order.Ideal Q} (hIK : I ⊔ K = ⊤) :
    (I ⊓ J) ⊔ K = J ⊔ K := by
  apply le_antisymm
  · exact sup_le_sup_right inf_le_right K
  · calc
      J ⊔ K = idealMul ⊤ (J ⊔ K) := (top_idealMul (J ⊔ K)).symm
      _ = idealMul (I ⊔ K) (J ⊔ K) := by rw [hIK]
      _ = (idealMul I J ⊔ idealMul I K) ⊔ (idealMul K J ⊔ idealMul K K) := by
        rw [sup_idealMul, idealMul_sup, idealMul_sup]
      _ ≤ (I ⊓ J) ⊔ K := by
        refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
        · exact (idealMul_le_inf I J).trans le_sup_left
        · exact ((idealMul_le_inf I K).trans inf_le_right).trans le_sup_right
        · exact ((idealMul_le_inf K J).trans inf_le_left).trans le_sup_right
        · exact ((idealMul_le_inf K K).trans inf_le_left).trans le_sup_right

/-- Proposition `bpi`(11): `idealMul (idealColon I J) J ≤ I`. -/
theorem idealMul_idealColon_le {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    (I J : Order.Ideal Q) :
    idealMul (idealColon I J) J ≤ I :=
  idealMul_le_iff_le_idealColon.mpr le_rfl

/-- Proposition `bpi`(12): `I ≤ idealColon I J`. -/
theorem le_idealColon {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I J : Order.Ideal Q) : I ≤ idealColon I J := by
  intro x hx
  rw [mem_idealColon_iff]
  exact fun j _ ↦ I.lower (mul_le_left x j) hx

/-- Proposition `bpi`(13): `J ≤ I` if and only if `idealColon I J = ⊤`. -/
theorem le_iff_idealColon_eq_top {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I J : Order.Ideal Q) :
    J ≤ I ↔ idealColon I J = ⊤ := by
  constructor
  · intro hJI
    refine eq_top_iff.mpr fun x _ ↦ ?_
    rw [mem_idealColon_iff]
    exact fun j hj ↦ I.lower (mul_le_right x j) (hJI hj)
  · intro htop j hj
    have hmem : (⊤ : Q) ∈ idealColon I J := by
      rw [htop]
      trivial
    have hprod : (⊤ : Q) * j ∈ I := mem_idealColon_iff.mp hmem j hj
    rwa [← IsIntegralQuantale.one_eq_top, one_mul] at hprod

/-- Proposition `bpi`(14): `idealColon I ⊤ = I`. -/
@[simp]
theorem idealColon_top {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I : Order.Ideal Q) : idealColon I ⊤ = I := by
  apply le_antisymm _ (le_idealColon I ⊤)
  intro x hx
  have hprod : x * (⊤ : Q) ∈ I := mem_idealColon_iff.mp hx ⊤ trivial
  rwa [← IsIntegralQuantale.one_eq_top, mul_one] at hprod

/-- Proposition `bpi`(15): `I ≤ idealColon (idealMul I J) J`. -/
theorem le_idealColon_idealMul {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    (I J : Order.Ideal Q) :
    I ≤ idealColon (idealMul I J) J :=
  idealMul_le_iff_le_idealColon.mp le_rfl

/-- Proposition `bpi`(16): `idealColon (⨅ i, I i) J = ⨅ i, idealColon (I i) J`. -/
theorem iInf_idealColon {Q ι : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    (I : ι → Order.Ideal Q) (J : Order.Ideal Q) :
    idealColon (⨅ i, I i) J = ⨅ i, idealColon (I i) J := by
  apply le_antisymm
  · exact le_iInf fun i ↦ idealColon_mono_left (iInf_le I i) J
  · intro x hx
    rw [mem_idealColon_iff]
    intro j hj
    rw [mem_iInf_ideal_iff]
    intro i
    exact mem_idealColon_iff.mp (mem_iInf_ideal_iff.mp hx i) j hj

/-- Proposition `bpi`(17): `⨅ i, idealColon I (J i) ≤ idealColon I (⨆ i, J i)`. -/
theorem iInf_idealColon_le_idealColon_iSup {Q ι : Type*} [Semigroup Q] [CompleteLattice Q]
    [IsQuantale Q] (I : Order.Ideal Q) (J : ι → Order.Ideal Q) :
    (⨅ i, idealColon I (J i)) ≤ idealColon I (⨆ i, J i) := by
  rw [← idealMul_le_iff_le_idealColon, idealMul_iSup]
  refine iSup_le fun i ↦ ?_
  rw [idealMul_le_iff_le_idealColon]
  exact iInf_le (fun k ↦ idealColon I (J k)) i

/-- Proposition `bpi`(18): `idealColon (idealColon I J) K = idealColon I (idealMul J K)`. -/
theorem idealColon_idealColon {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    (I J K : Order.Ideal Q) :
    idealColon (idealColon I J) K = idealColon I (idealMul J K) := by
  have hiff : ∀ L : Order.Ideal Q,
      L ≤ idealColon (idealColon I J) K ↔ L ≤ idealColon I (idealMul J K) := by
    intro L
    rw [← idealMul_le_iff_le_idealColon, ← idealMul_le_iff_le_idealColon,
      ← idealMul_assoc, idealMul_comm K J, ← idealMul_le_iff_le_idealColon]
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Proposition `bpi`(19): `idealColon I J = idealColon I (I ⊔ J)`. -/
theorem idealColon_sup_right {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I J : Order.Ideal Q) :
    idealColon I J = idealColon I (I ⊔ J) := by
  apply le_antisymm _ (idealColon_anti_right I le_sup_right)
  intro x hx
  rw [mem_idealColon_iff]
  intro z hz
  rcases Order.Ideal.mem_sup.mp hz with ⟨i, hi, j, hj, hzij⟩
  have hle : x * z ≤ i ⊔ x * j := by
    calc
      x * z ≤ x * (i ⊔ j) := mul_mono_both le_rfl hzij
      _ = x * i ⊔ x * j := Quantale.mul_sup_distrib
      _ ≤ i ⊔ x * j := sup_le_sup_right (mul_le_right x i) (x * j)
  exact I.lower hle (I.sup_mem hi (mem_idealColon_iff.mp hx j hj))

/-- Proposition `bpi`(20): `idealColon I J = idealColon (I ⊓ J) J`. -/
theorem idealColon_inf_left {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I J : Order.Ideal Q) :
    idealColon I J = idealColon (I ⊓ J) J := by
  apply le_antisymm _ (idealColon_mono_left inf_le_left J)
  intro x hx
  rw [mem_idealColon_iff]
  intro j hj
  rw [Order.Ideal.mem_inf]
  exact ⟨mem_idealColon_iff.mp hx j hj, J.lower (mul_le_right x j) hj⟩

end IdealProperties

/-! ### Quantale Structure on `Order.Ideal Q` (`IQ.tex:449-451`) -/

section IdealQuantale

/-- Commutative monoid structure on `Order.Ideal Q` given by `idealMul` and `⊤`
(`IQ.tex:449-451`). -/
@[instance_reducible]
def idealCommMonoid (Q : Type*) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] : CommMonoid (Order.Ideal Q) where
  mul := idealMul
  mul_assoc I J K := (idealMul_assoc I J K).symm
  one := ⊤
  one_mul I := top_idealMul I
  mul_one I := idealMul_top I
  mul_comm I J := idealMul_comm I J

/-- The lattice of ideals `Order.Ideal Q` of an integral commutative quantale is a quantale
(`IQ.tex:449-451`). -/
theorem idealIsQuantale (Q : Type*) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] :
    @IsQuantale (Order.Ideal Q) (idealCommMonoid Q).toSemigroup inferInstance := by
  let _ : Semigroup (Order.Ideal Q) := (idealCommMonoid Q).toSemigroup
  refine ⟨fun I S ↦ ?_, fun S J ↦ ?_⟩
  · change idealMul I (sSup S) = ⨆ y ∈ S, idealMul I y
    rw [sSup_eq_iSup, idealMul_iSup]
    refine iSup_congr fun y ↦ ?_
    by_cases hy : y ∈ S <;> simp [hy]
  · change idealMul (sSup S) J = ⨆ x ∈ S, idealMul x J
    rw [sSup_eq_iSup, iSup_idealMul]
    refine iSup_congr fun x ↦ ?_
    by_cases hx : x ∈ S <;> simp [hx]

/-- The lattice of ideals `Order.Ideal Q` satisfies `IsIntegralQuantale` (`IQ.tex:449-451`). -/
theorem idealIsIntegralQuantale (Q : Type*) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] :
    @IsIntegralQuantale (Order.Ideal Q) (idealCommMonoid Q).toMulOneClass
      inferInstance inferInstance := by
  let _ : MulOneClass (Order.Ideal Q) := (idealCommMonoid Q).toMulOneClass
  exact ⟨(rfl : (⊤ : Order.Ideal Q) = ⊤)⟩

end IdealQuantale

/-! ### Annihilator Properties (`IQ.tex:468-478`) -/

section Annihilators

/-- Lemma (`IQ.tex:472`): `S ⊆ T` implies `annihilator T ≤ annihilator S`. -/
theorem annihilator_anti {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    {S T : Set Q} (hST : S ⊆ T) :
    annihilator T ≤ annihilator S := by
  intro x hx
  rw [mem_annihilator_iff] at hx ⊢
  exact fun s hs ↦ hx s (hST hs)

/-- Lemma (`IQ.tex:474`): `S ⊆ annihilator (annihilator S)`. -/
theorem subset_annihilator_annihilator {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] (S : Set Q) :
    S ⊆ (annihilator (annihilator S : Set Q) : Set Q) := by
  intro s hs
  rw [SetLike.mem_coe, mem_annihilator_iff]
  intro x hx
  rw [mul_comm]
  exact mem_annihilator_iff.mp hx s hs

/-- Lemma (`IQ.tex:476`): `annihilator (annihilator (annihilator S)) = annihilator S`. -/
theorem annihilator_annihilator_annihilator {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] (S : Set Q) :
    annihilator (annihilator (annihilator S : Set Q) : Set Q) = annihilator S := by
  apply le_antisymm
  · exact annihilator_anti (subset_annihilator_annihilator S)
  · exact Order.Ideal.coe_subset_coe.mp
      (subset_annihilator_annihilator (annihilator S : Set Q))

end Annihilators

/-! ### Maximal Ideals and Local Quantales (`IQ.tex:504-522`) -/

section MaximalAndLocal

/-- Theorem `emi` (`IQ.tex:504-506`): every nontrivial complete lattice possesses a maximal
ideal. -/
theorem exists_isMaximal {Q : Type*} [CompleteLattice Q] [Nontrivial Q] :
    ∃ M : Order.Ideal Q, M.IsMaximal :=
  Order.Ideal.exists_maximal

/-- Corollary `eicm` (`IQ.tex:513-515`): every proper ideal is contained in a maximal ideal. -/
theorem exists_le_isMaximal {Q : Type*} [CompleteLattice Q] {I : Order.Ideal Q} (hI : I.IsProper) :
    ∃ M : Order.Ideal Q, I ≤ M ∧ M.IsMaximal :=
  hI.exists_le_maximal

/-- Proposition (`IQ.tex:520-522`): if `M ≠ ⊤` is an ideal such that every element outside `M` is
a unit, then `Q` is a local quantale and `M` is its unique maximal ideal. -/
theorem isLocalQuantale_of_notMem_isUnit {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {M : Order.Ideal Q} (hM : M ≠ ⊤)
    (hunit : ∀ x : Q, x ∉ M → IsUnit x) :
    IsLocalQuantale Q ∧ M.IsMaximal ∧ ∀ M' : Order.Ideal Q, M'.IsMaximal → M' = M := by
  have hMmax : M.IsMaximal := by
    have : M.IsProper := Order.Ideal.isProper_of_ne_top hM
    refine ⟨fun J hMJ ↦ ?_⟩
    have hnot : ¬ (J ≤ M) := not_le_of_gt hMJ
    rcases Set.not_subset.mp hnot with ⟨x, hxJ, hxM⟩
    rcases hunit x hxM with ⟨u, rfl⟩
    have htop : (⊤ : Q) ≤ (u : Q) := by
      rw [← IsIntegralQuantale.one_eq_top, ← u.mul_inv]
      exact mul_le_left _ _
    have htopJ : (⊤ : Q) ∈ J := J.lower htop hxJ
    rw [Order.Ideal.top_mem_iff_eq_top.mp htopJ, Order.Ideal.coe_top]
  have huniq : ∀ M' : Order.Ideal Q, M'.IsMaximal → M' = M := by
    intro M' hM'
    have hle : M' ≤ M := by
      intro x hxM'
      by_contra hxM
      rcases hunit x hxM with ⟨u, rfl⟩
      have htop : (⊤ : Q) ≤ (u : Q) := by
        rw [← IsIntegralQuantale.one_eq_top, ← u.mul_inv]
        exact mul_le_left _ _
      have htopM' : (⊤ : Q) ∈ M' := M'.lower htop hxM'
      exact hM'.toIsProper.ne_top (Order.Ideal.top_mem_iff_eq_top.mp htopM')
    by_contra hne
    have hlt : M' < M := lt_of_le_of_ne hle hne
    exact hM (hM'.isCoatom.2 M hlt)
  exact ⟨(isLocalQuantale_def Q).mpr ⟨M, hMmax, huniq⟩, hMmax, huniq⟩

end MaximalAndLocal

/-! ### Theorem `cep`: Contraction and Extension of Ideals (`IQ.tex:548-566`) -/

section HomomorphismIdeals

private theorem map_finset_sup {Q Q' α : Type*} [CompleteLattice Q] [Mul Q]
    [CompleteLattice Q'] [Mul Q'] (ϕ : QuantaleHom Q Q') (s : Finset α) (f : α → Q) :
    ϕ (s.sup f) = s.sup (fun x ↦ ϕ (f x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ϕ.map_sup, ih]

/-- Extension and contraction along `ϕ : QuantaleHom Q Q'` form a Galois connection
(`Basic.lean`, `idealExtension_le_iff_le_idealContraction`). -/
theorem idealExtensionContractionGC {Q Q' : Type*} [CompleteLattice Q] [Mul Q]
    [CommMonoid Q'] [CompleteLattice Q'] [IsQuantale Q'] [IsIntegralQuantale Q']
    (ϕ : QuantaleHom Q Q') :
    GaloisConnection (idealExtension ϕ) (idealContraction ϕ) :=
  fun I J ↦ idealExtension_le_iff_le_idealContraction ϕ I J

/-- Theorem `cep`(3a): `I ≤ idealContraction ϕ (idealExtension ϕ I)`. -/
theorem le_idealContraction_idealExtension {Q Q' : Type*} [CompleteLattice Q] [Mul Q]
    [CommMonoid Q'] [CompleteLattice Q'] [IsQuantale Q'] [IsIntegralQuantale Q']
    (ϕ : QuantaleHom Q Q') (I : Order.Ideal Q) :
    I ≤ idealContraction ϕ (idealExtension ϕ I) :=
  (idealExtensionContractionGC ϕ).le_u_l I

/-- Theorem `cep`(3b): `idealExtension ϕ (idealContraction ϕ J) ≤ J`. -/
theorem idealExtension_idealContraction_le {Q Q' : Type*} [CompleteLattice Q] [Mul Q]
    [CommMonoid Q'] [CompleteLattice Q'] [IsQuantale Q'] [IsIntegralQuantale Q']
    (ϕ : QuantaleHom Q Q') (J : Order.Ideal Q') :
    idealExtension ϕ (idealContraction ϕ J) ≤ J :=
  (idealExtensionContractionGC ϕ).l_u_le J

/-- Theorem `cep`(3c):
`idealContraction ϕ (idealExtension ϕ (idealContraction ϕ J)) = idealContraction ϕ J`. -/
theorem idealContraction_idealExtension_idealContraction {Q Q' : Type*} [CompleteLattice Q] [Mul Q]
    [CommMonoid Q'] [CompleteLattice Q'] [IsQuantale Q'] [IsIntegralQuantale Q']
    (ϕ : QuantaleHom Q Q') (J : Order.Ideal Q') :
    idealContraction ϕ (idealExtension ϕ (idealContraction ϕ J)) = idealContraction ϕ J :=
  (idealExtensionContractionGC ϕ).u_l_u_eq_u J

/-- Theorem `cep`(3d):
`idealExtension ϕ (idealContraction ϕ (idealExtension ϕ I)) = idealExtension ϕ I`. -/
theorem idealExtension_idealContraction_idealExtension {Q Q' : Type*} [CompleteLattice Q] [Mul Q]
    [CommMonoid Q'] [CompleteLattice Q'] [IsQuantale Q'] [IsIntegralQuantale Q']
    (ϕ : QuantaleHom Q Q') (I : Order.Ideal Q) :
    idealExtension ϕ (idealContraction ϕ (idealExtension ϕ I)) = idealExtension ϕ I :=
  (idealExtensionContractionGC ϕ).l_u_l_eq_l I

/-- Theorem `cep`(4): explicit bijection between `{I | (I^e)^c = I}` and `{J | (J^c)^e = J}`. -/
def idealExtensionContractionEquiv {Q Q' : Type*} [CompleteLattice Q] [Mul Q]
    [CommMonoid Q'] [CompleteLattice Q'] [IsQuantale Q'] [IsIntegralQuantale Q']
    (ϕ : QuantaleHom Q Q') :
    {I : Order.Ideal Q // idealContraction ϕ (idealExtension ϕ I) = I} ≃
      {J : Order.Ideal Q' // idealExtension ϕ (idealContraction ϕ J) = J} where
  toFun I := ⟨idealExtension ϕ I.1, idealExtension_idealContraction_idealExtension ϕ I.1⟩
  invFun J := ⟨idealContraction ϕ J.1, idealContraction_idealExtension_idealContraction ϕ J.1⟩
  left_inv I := Subtype.ext I.2
  right_inv J := Subtype.ext J.2

/-- Theorem `cep`(5a): `idealExtension ϕ (I₁ ⊓ I₂) ≤ idealExtension ϕ I₁ ⊓ idealExtension ϕ I₂`. -/
theorem idealExtension_inf_le {Q Q' : Type*} [CompleteLattice Q] [Mul Q]
    [CommMonoid Q'] [CompleteLattice Q'] [IsQuantale Q'] [IsIntegralQuantale Q']
    (ϕ : QuantaleHom Q Q') (I₁ I₂ : Order.Ideal Q) :
    idealExtension ϕ (I₁ ⊓ I₂) ≤ idealExtension ϕ I₁ ⊓ idealExtension ϕ I₂ :=
  le_inf ((idealExtensionContractionGC ϕ).monotone_l inf_le_left)
    ((idealExtensionContractionGC ϕ).monotone_l inf_le_right)

/-- Theorem `cep`(5b):
`idealExtension ϕ (idealMul I₁ I₂) = idealMul (idealExtension ϕ I₁) (idealExtension ϕ I₂)`. -/
theorem idealExtension_idealMul {Q Q' : Type*} [CompleteLattice Q] [Mul Q]
    [CommMonoid Q'] [CompleteLattice Q'] [IsQuantale Q'] [IsIntegralQuantale Q']
    (ϕ : QuantaleHom Q Q') (I₁ I₂ : Order.Ideal Q) :
    idealExtension ϕ (idealMul I₁ I₂) =
      idealMul (idealExtension ϕ I₁) (idealExtension ϕ I₂) := by
  apply le_antisymm
  · rw [idealExtension_le_iff_le_idealContraction]
    intro l hl0
    rcases mem_idealMul_iff.mp hl0 with ⟨s, hs, hl⟩
    rw [mem_idealContraction_iff]
    have hphi : ϕ l ≤ s.sup (fun p ↦ ϕ p.1 * ϕ p.2) := by
      calc
        ϕ l ≤ ϕ (s.sup (fun p ↦ p.1 * p.2)) := ϕ.monotone hl
        _ = s.sup (fun p ↦ ϕ (p.1 * p.2)) := map_finset_sup ϕ s _
        _ = s.sup (fun p ↦ ϕ p.1 * ϕ p.2) := by
          refine Finset.sup_congr rfl fun p _ ↦ ϕ.map_mul p.1 p.2
    refine (idealMul (idealExtension ϕ I₁) (idealExtension ϕ I₂)).lower hphi
      ((Order.Ideal.finsetSup_mem_iff _).mpr fun p hp ↦ ?_)
    refine mul_mem_idealMul ?_ ?_
    · exact (mem_idealContraction_iff ϕ _ _).mp
        (le_idealContraction_idealExtension ϕ I₁ (hs p hp).1)
    · exact (mem_idealContraction_iff ϕ _ _).mp
        (le_idealContraction_idealExtension ϕ I₂ (hs p hp).2)
  · rw [idealMul_le_iff_le_idealColon, idealExtension_le_iff_le_idealContraction]
    intro x₁ hx₁
    rw [mem_idealContraction_iff, mem_idealColon_iff]
    intro y₂ hy₂
    let K : Order.Ideal Q' :=
      { carrier := {y : Q' | ϕ x₁ * y ∈ idealExtension ϕ (idealMul I₁ I₂)}
        lower' := fun a b hab hb ↦
          (idealExtension ϕ (idealMul I₁ I₂)).lower (mul_mono_both le_rfl hab) hb
        nonempty' := ⟨⊥, by
          change ϕ x₁ * ⊥ ∈ idealExtension ϕ (idealMul I₁ I₂)
          rw [mul_bot_eq]
          exact (idealExtension ϕ (idealMul I₁ I₂)).bot_mem⟩
        directed' := fun a ha b hb ↦ ⟨a ⊔ b, by
          change ϕ x₁ * (a ⊔ b) ∈ idealExtension ϕ (idealMul I₁ I₂)
          rw [Quantale.mul_sup_distrib]
          exact (idealExtension ϕ (idealMul I₁ I₂)).sup_mem ha hb, le_sup_left, le_sup_right⟩ }
    have hK : idealExtension ϕ I₂ ≤ K := by
      rw [idealExtension_le_iff_le_idealContraction]
      intro x₂ hx₂
      rw [mem_idealContraction_iff]
      change ϕ x₁ * ϕ x₂ ∈ idealExtension ϕ (idealMul I₁ I₂)
      rw [← ϕ.map_mul]
      exact (mem_idealContraction_iff ϕ _ _).mp
        (le_idealContraction_idealExtension ϕ (idealMul I₁ I₂) (mul_mem_idealMul hx₁ hx₂))
    exact hK hy₂

/-- Theorem `cep`(5c):
`idealExtension ϕ (idealColon I₁ I₂) ≤ idealColon (idealExtension ϕ I₁) (idealExtension ϕ I₂)`. -/
theorem idealExtension_idealColon_le {Q Q' : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    [CommMonoid Q'] [CompleteLattice Q'] [IsQuantale Q'] [IsIntegralQuantale Q']
    (ϕ : QuantaleHom Q Q') (I₁ I₂ : Order.Ideal Q) :
    idealExtension ϕ (idealColon I₁ I₂) ≤
      idealColon (idealExtension ϕ I₁) (idealExtension ϕ I₂) := by
  rw [← idealMul_le_iff_le_idealColon, ← idealExtension_idealMul]
  exact (idealExtensionContractionGC ϕ).monotone_l (idealMul_idealColon_le I₁ I₂)

/-- Theorem `cep`(6a):
`idealContraction ϕ (J₁ ⊓ J₂) = idealContraction ϕ J₁ ⊓ idealContraction ϕ J₂`. -/
@[simp]
theorem idealContraction_inf {Q Q' : Type*} [CompleteLattice Q] [Mul Q]
    [CompleteLattice Q'] [Mul Q']
    (ϕ : QuantaleHom Q Q') (J₁ J₂ : Order.Ideal Q') :
    idealContraction ϕ (J₁ ⊓ J₂) = idealContraction ϕ J₁ ⊓ idealContraction ϕ J₂ := by
  ext x
  simp [Order.Ideal.mem_inf]

/-- Theorem `cep`(6b):
`idealMul (idealContraction ϕ J₁) (idealContraction ϕ J₂) ≤ idealContraction ϕ (idealMul J₁ J₂)`. -/
theorem idealMul_idealContraction_le {Q Q' : Type*} [CompleteLattice Q] [Mul Q]
    [CommMonoid Q'] [CompleteLattice Q'] [IsQuantale Q'] [IsIntegralQuantale Q']
    (ϕ : QuantaleHom Q Q') (J₁ J₂ : Order.Ideal Q') :
    idealMul (idealContraction ϕ J₁) (idealContraction ϕ J₂) ≤
      idealContraction ϕ (idealMul J₁ J₂) := by
  rw [← idealExtension_le_iff_le_idealContraction, idealExtension_idealMul]
  exact idealMul_mono (idealExtension_idealContraction_le ϕ J₁)
    (idealExtension_idealContraction_le ϕ J₂)

/-- Theorem `cep`(6c):
`idealContraction ϕ (idealColon J₁ J₂) ≤
idealColon (idealContraction ϕ J₁) (idealContraction ϕ J₂)`. -/
theorem idealContraction_idealColon_le {Q Q' : Type*} [Semigroup Q] [CompleteLattice Q]
    [IsQuantale Q] [Semigroup Q'] [CompleteLattice Q'] [IsQuantale Q']
    (ϕ : QuantaleHom Q Q') (J₁ J₂ : Order.Ideal Q') :
    idealContraction ϕ (idealColon J₁ J₂) ≤
      idealColon (idealContraction ϕ J₁) (idealContraction ϕ J₂) := by
  intro x hx
  rw [mem_idealColon_iff]
  intro y hy
  rw [mem_idealContraction_iff, ϕ.map_mul]
  exact mem_idealColon_iff.mp ((mem_idealContraction_iff ϕ _ _).mp hx) (ϕ y)
    ((mem_idealContraction_iff ϕ _ _).mp hy)

end HomomorphismIdeals

end Papers.arxiv_2308_03069
