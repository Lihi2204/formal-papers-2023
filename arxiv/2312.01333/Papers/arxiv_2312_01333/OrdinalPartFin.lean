module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palagorn Phansamdaeng and Pimpen Vejjajiva,
   "The finite sequences and the partitions whose members are finite of a set",
   arXiv:2312.01333 (v1), https://arxiv.org/abs/2312.01333v1. Original paper copyright (c) 2023
   Palagorn Phansamdaeng and Pimpen Vejjajiva, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2312_01333.ArrangementBell

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Infinite Ordinals, Finite-Block Partitions, Transfinite Diagonalization, and Hartogs' Theorem

Infinite-ordinal cardinalities, Cantor's theorem, choice-free transfinite diagonalization on
powersets of infinite ordinals, and Hartogs' theorem on `ZFSet.{u}` (under standard Lean axioms)
for Palagorn Phansamdaeng and Pimpen Vejjajiva, *"The finite sequences and the partitions whose
members are finite of a set"* (`arXiv:2312.01333v1`), Section 2:
1. **Infinite ordinals in `ZFSet.{u}`**: `isFiniteSet_toZFSet_iff`, `isInfiniteSet_toZFSet_iff`,
   `isDedekindInfinite_toZFSet_iff`, `IsOrdinal.isInfiniteSet_iff_omega_subset`, and
   `IsOrdinal.omega0_le_rank_iff`.
2. **Cantor's theorem & powerset transport**: `cardLE_powerset`, `cardLT_powerset` (Russell
   diagonal), `CardLE.powerset`, and `CardEq.powerset`.
3. **Finite sequences & finite-block partitions of infinite ordinals**:
   $|\alpha| = |\mathrm{seq}(\alpha)|$ (`cardEq_toZFSet_seq`, `cardEq_ordinal_seq`),
   $|\mathrm{Part}_{\mathrm{fin}}(\alpha)| = 2^{|\alpha|}$ (`cardEq_partFinSet_powerset_toZFSet`,
   `cardEq_partFinSet_powerset_of_isOrdinal`), finite sharpness (`not_cardEq_zfOfNat_seq`,
   `not_cardEq_partFinSet_powerset_one`), and well-orderable consequences
   (`cardLT_seq_partFinSet_of_infinite_ordinal`, `cardLT_seq_partFinSet_of_cardEq_ordinal`).
4. **Complement absorption & Hartogs' theorem**: $|A| = |A \setminus B|$ for $B \subseteq A$ with
   $|A| = 2^{|\alpha|}$ and $|B| \le |\alpha|$ (`cardEq_sdiff_of_cardEq_powerset_of_cardEq`,
   `cardEq_sdiff_of_cardEq_powerset_of_cardLE`, `cardEq_sdiff_of_cardEq_powerset_of_isOrdinal`)
   via transfinite diagonalization $g \colon \alpha + \alpha \to \mathcal{P}(\alpha)$ without
   Choice on $A$ or $B$, plus Hartogs' theorem (`exists_ordinal_not_cardLE`,
   `not_exists_injective_ordinal_to_zfSet`).

## Main declarations
* `Papers.arxiv_2312_01333.isFiniteSet_toZFSet_iff`, `isInfiniteSet_toZFSet_iff`,
  `isDedekindInfinite_toZFSet_iff`, `IsOrdinal.isInfiniteSet_iff_omega_subset`,
  `IsOrdinal.omega0_le_rank_iff`, `cardLE_powerset`, `cardLT_powerset`, `CardEq.powerset`.
* `Papers.arxiv_2312_01333.cardEq_toZFSet_seq`, `cardEq_ordinal_seq`, `not_cardEq_zfOfNat_seq`,
  `cardEq_partFinSet_powerset_toZFSet`, `cardEq_partFinSet_powerset_of_isOrdinal`,
  `cardLT_seq_partFinSet_of_infinite_ordinal`, `cardLT_seq_partFinSet_of_cardEq_ordinal`.
* `Papers.arxiv_2312_01333.cardEq_sdiff_of_cardEq_powerset_of_cardEq`,
  `cardEq_sdiff_of_cardEq_powerset_of_cardLE`, `cardEq_sdiff_of_cardEq_powerset_of_isOrdinal`,
  `exists_ordinal_not_cardLE`, `not_exists_injective_ordinal_to_zfSet`.

## Source correspondence
* `main.tex`, Section 2, Cantor's theorem & well-ordered remark
  (lines 106–107, 118): `cardLT_powerset`, `cardLT_seq_partFinSet_of_infinite_ordinal`,
  `cardLT_seq_partFinSet_of_isOrdinal`, `cardLT_seq_partFinSet_of_cardEq_ordinal`.
* `main.tex`, `\label{seq}` (lines 108–111):
  `cardEq_toZFSet_seq`, `cardEq_ordinal_seq`.
* `main.tex`, `\label{power}` (lines 113–116):
  `cardEq_partFinSet_powerset_toZFSet`, `cardEq_partFinSet_powerset_of_isOrdinal`.
* `main.tex`, `\label{COR}` (lines 124–150):
  `cardEq_sdiff_of_cardEq_powerset_of_cardEq`, `cardEq_sdiff_of_cardEq_powerset_of_cardLE`,
  `cardEq_sdiff_of_cardEq_powerset_of_isOrdinal`.
* `main.tex`, Section 2, Hartogs' theorem (line 171):
  `exists_ordinal_not_cardLE`, `not_exists_injective_ordinal_to_zfSet`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2312_01333

universe u

open ZFSet Cardinal

/-! ### 1. Infinite Ordinals in `ZFSet.{u}` and Ordinal Bridges -/

private lemma omega_subset_toZFSet_of_omega0_le {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) :
    omega ⊆ α.toZFSet := by
  rwa [omega_eq_toZFSet_omega0, Ordinal.toZFSet_subset_toZFSet_iff]

/-- For any `α : Ordinal.{u}`, `α.toZFSet` is finite if and only if `α < Ordinal.omega0`. -/
@[simp, grind =] theorem isFiniteSet_toZFSet_iff {α : Ordinal.{u}} :
    IsFiniteSet α.toZFSet ↔ α < Ordinal.omega0 := by
  refine ⟨fun hfin ↦ lt_of_not_ge fun hge ↦ ?_, fun hlt ↦ ?_⟩
  · have hded := isDedekindInfinite_iff.mpr
      (CardLE.of_subset (omega_subset_toZFSet_of_omega0_le hge))
    exact (isInfiniteSet_iff.mp hded.isInfiniteSet) hfin
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
    exact zfOfNat_eq_toZFSet n ▸ isFiniteSet_zfOfNat n

/-- For any `α : Ordinal.{u}`, `α.toZFSet` is infinite if and only if `Ordinal.omega0 ≤ α`. -/
@[simp, grind =] theorem isInfiniteSet_toZFSet_iff {α : Ordinal.{u}} :
    IsInfiniteSet α.toZFSet ↔ Ordinal.omega0 ≤ α := by
  rw [isInfiniteSet_iff, isFiniteSet_toZFSet_iff, not_lt]

/-- For any `α : Ordinal.{u}`, `α.toZFSet` is Dedekind-infinite iff `Ordinal.omega0 ≤ α`. -/
@[simp, grind =] theorem isDedekindInfinite_toZFSet_iff {α : Ordinal.{u}} :
    IsDedekindInfinite α.toZFSet ↔ Ordinal.omega0 ≤ α :=
  ⟨fun h ↦ isInfiniteSet_toZFSet_iff.mp h.isInfiniteSet,
    fun h ↦ isDedekindInfinite_iff.mpr (CardLE.of_subset (omega_subset_toZFSet_of_omega0_le h))⟩

/-- A von Neumann ordinal `x : ZFSet.{u}` has rank `≥ ω₀` if and only if it is infinite. -/
theorem IsOrdinal.omega0_le_rank_iff {x : ZFSet.{u}} (hx : x.IsOrdinal) :
    Ordinal.omega0 ≤ x.rank ↔ IsInfiniteSet x := by
  conv_rhs => rw [← hx.toZFSet_rank_eq, isInfiniteSet_toZFSet_iff]

/-- A von Neumann ordinal `x : ZFSet.{u}` is infinite if and only if `omega ⊆ x`. -/
theorem IsOrdinal.isInfiniteSet_iff_omega_subset {x : ZFSet.{u}} (hx : x.IsOrdinal) :
    IsInfiniteSet x ↔ omega ⊆ x := by
  rw [← hx.toZFSet_rank_eq, isInfiniteSet_toZFSet_iff, omega_eq_toZFSet_omega0,
    Ordinal.toZFSet_subset_toZFSet_iff]

/-- On von Neumann ordinals in `ZFSet.{u}`, Dedekind-infiniteness coincides with infiniteness. -/
theorem IsOrdinal.isDedekindInfinite_iff_isInfiniteSet {x : ZFSet.{u}} (hx : x.IsOrdinal) :
    IsDedekindInfinite x ↔ IsInfiniteSet x := by
  rw [← hx.toZFSet_rank_eq, isDedekindInfinite_toZFSet_iff, isInfiniteSet_toZFSet_iff]

private lemma rank_lt_of_mem_toZFSet {α : Ordinal.{u}} {x : ZFSet.{u}} (hx : x ∈ α.toZFSet) :
    x.rank < α :=
  Ordinal.rank_toZFSet α ▸
    (((isOrdinal_toZFSet α).mem hx).rank_lt_iff_mem (isOrdinal_toZFSet α)).mpr hx

private lemma toZFSet_rank_of_mem_toZFSet {α : Ordinal.{u}} {x : ZFSet.{u}}
    (hx : x ∈ α.toZFSet) : x.rank.toZFSet = x := ((isOrdinal_toZFSet α).mem hx).toZFSet_rank_eq

private noncomputable def toZFSetEquivIio (α : Ordinal.{u}) :
    {x : ZFSet.{u} // x ∈ α.toZFSet} ≃ Set.Iio α :=
  ⟨fun x ↦ ⟨x.1.rank, rank_lt_of_mem_toZFSet x.2⟩,
    fun ξ ↦ ⟨ξ.1.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr ξ.2⟩,
    fun x ↦ Subtype.ext (toZFSet_rank_of_mem_toZFSet x.2),
    fun ξ ↦ Subtype.ext (Ordinal.rank_toZFSet ξ.1)⟩

private noncomputable def toZFSetEquivToType (α : Ordinal.{u}) :
    {x : ZFSet.{u} // x ∈ α.toZFSet} ≃ α.ToType :=
  (toZFSetEquivIio α).trans (Ordinal.ToType.mk (o := α)).toEquiv

private lemma infinite_toType_of_omega0_le {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) :
    Infinite α.ToType :=
  Cardinal.aleph0_le_mk_iff.mp <| by
    rw [Cardinal.mk_toType, ← Ordinal.card_omega0]; exact Ordinal.card_le_card hα

/-! ### 2. Cantor's Theorem and Powerset Transport on `ZFSet.{u}` -/

/-- Explicit singleton injection `A ↪ A.powerset` (`|A| ≤ 2^{|A|}`). -/
theorem cardLE_powerset (A : ZFSet.{u}) : CardLE A A.powerset :=
  cardLE_of_injOn (fun a ↦ {a})
    (fun _ ha ↦ mem_powerset.mpr fun _ hz ↦ mem_singleton.mp hz ▸ ha)
    fun _ _ _ _ hEq ↦ mem_singleton.mp (hEq ▸ mem_singleton.mpr rfl)

/-- **Cantor's Theorem** on `ZFSet.{u}`: every set has strictly smaller cardinality than its
powerset (`|A| < 2^{|A|}`). -/
theorem cardLT_powerset (A : ZFSet.{u}) : CardLT A A.powerset := by
  refine cardLT_iff.mpr ⟨cardLE_powerset A, fun hEq ↦ ?_⟩
  obtain ⟨f, hf⟩ := cardEq_iff.mp hEq
  obtain ⟨hfunc, _, hsurj⟩ := isZFBijection_iff.mp hf
  let D : ZFSet.{u} := A.sep fun a ↦ ¬ ∃ S, pair a S ∈ f ∧ a ∈ S
  obtain ⟨a, haA, haD⟩ := hsurj D (mem_powerset.mpr sep_subset)
  have ha_iff : a ∈ D ↔ ¬ ∃ S, pair a S ∈ f ∧ a ∈ S := by simp [D, haA]
  by_cases ha_mem : a ∈ D
  · exact ha_iff.mp ha_mem ⟨D, haD, ha_mem⟩
  · exact ha_mem (ha_iff.mpr fun ⟨S, haS, ha_in_S⟩ ↦
      ha_mem ((hfunc.2 a haA).unique haS haD ▸ ha_in_S))

/-- Set-theoretic cardinal inequality `CardLE A B` pushes forward to powersets via `zfImg`. -/
theorem CardLE.powerset {A B : ZFSet.{u}} (h : CardLE A B) :
    CardLE A.powerset B.powerset := by
  obtain ⟨f, hf⟩ := cardLE_iff.mp h; obtain ⟨hfunc, hinj⟩ := isZFInjection_iff.mp hf
  have hsub : ∀ {S₁ S₂ : ZFSet.{u}}, S₁ ⊆ A → S₂ ⊆ A →
      zfImg B f S₁ ⊆ zfImg B f S₂ → S₁ ⊆ S₂ := fun hS₁ hS₂ himg a ha₁ ↦ by
    obtain ⟨b, hab, _⟩ := hfunc.2 a (hS₁ ha₁)
    obtain ⟨_, a', ha'₂, ha'b⟩ := mem_zfImg_iff.mp
      (himg (mem_zfImg_iff.mpr ⟨(pair_mem_prod.mp (hfunc.1 hab)).2, a, ha₁, hab⟩))
    exact hinj a (hS₁ ha₁) a' (hS₂ ha'₂) b hab ha'b ▸ ha'₂
  exact cardLE_of_injOn (zfImg B f) (fun _ _ ↦ mem_powerset.mpr zfImg_subset)
    fun _ hS₁ _ hS₂ hEq ↦ subset_antisymm
      (hsub (mem_powerset.mp hS₁) (mem_powerset.mp hS₂) hEq.le)
      (hsub (mem_powerset.mp hS₂) (mem_powerset.mp hS₁) hEq.symm.le)

/-- Equinumerosity `CardEq A B` transports `A.powerset` to `B.powerset`. -/
theorem CardEq.powerset {A B : ZFSet.{u}} (h : CardEq A B) :
    CardEq A.powerset B.powerset :=
  CardEq.of_cardLE_antisymm h.cardLE.powerset h.symm.cardLE.powerset

/-! ### 3. Finite Sequences on Infinite Ordinals (`|\alpha| = |\mathrm{seq}(\alpha)|`) -/

private def zfApp (Y f x : ZFSet.{u}) : ZFSet.{u} := sUnion (Y.sep fun y ↦ pair x y ∈ f)

private lemma zfApp_eq_of_pair_mem {X Y f x y : ZFSet.{u}}
    (hf : IsFunc X Y f) (hx : x ∈ X) (hxy : pair x y ∈ f) : zfApp Y f x = y := by
  have hsep : Y.sep (fun w ↦ pair x w ∈ f) = {y} := ext fun w ↦ by
    rw [mem_sep, mem_singleton]
    exact ⟨fun ⟨_, hxw⟩ ↦ (hf.2 x hx).unique hxw hxy,
      fun hEq ↦ hEq ▸ ⟨(pair_mem_prod.mp (hf.1 hxy)).2, hxy⟩⟩
  rw [zfApp, hsep, sUnion_singleton]

private lemma pair_zfApp_mem {X Y f x : ZFSet.{u}} (hf : IsFunc X Y f) (hx : x ∈ X) :
    pair x (zfApp Y f x) ∈ f :=
  let ⟨_, hxy, _⟩ := hf.2 x hx; zfApp_eq_of_pair_mem hf hx hxy ▸ hxy

private lemma zfApp_mem {X Y f x : ZFSet.{u}} (hf : IsFunc X Y f) (hx : x ∈ X) :
    zfApp Y f x ∈ Y := (pair_mem_prod.mp (hf.1 (pair_zfApp_mem hf hx))).2

private lemma zfApp_inj_of_isZFInjection {X Y f x₁ x₂ : ZFSet.{u}}
    (hf : IsZFInjection X Y f) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hEq : zfApp Y f x₁ = zfApp Y f x₂) : x₁ = x₂ :=
  let ⟨hfunc, hinj⟩ := isZFInjection_iff.mp hf
  hinj x₁ hx₁ x₂ hx₂ (zfApp Y f x₁) (pair_zfApp_mem hfunc hx₁) (hEq ▸ pair_zfApp_mem hfunc hx₂)

private lemma zfApp_zfInv_cancel {X Y f x : ZFSet.{u}}
    (hf : IsZFBijection X Y f) (hx : x ∈ X) : zfApp X (zfInv Y X f) (zfApp Y f x) = x :=
  have hfunc := (isZFBijection_iff.mp hf).1
  zfApp_eq_of_pair_mem (isZFBijection_iff.mp (zfInv_isZFBijection hf)).1 (zfApp_mem hfunc hx)
    (pair_mem_zfInv_iff.mpr ⟨zfApp_mem hfunc hx, hx, pair_zfApp_mem hfunc hx⟩)

private lemma zfInv_zfApp_cancel {X Y f y : ZFSet.{u}}
    (hf : IsZFBijection X Y f) (hy : y ∈ Y) : zfApp Y f (zfApp X (zfInv Y X f) y) = y := by
  have h1 := zfApp_zfInv_cancel (zfInv_isZFBijection hf) hy
  rwa [zfInv_zfInv (isZFBijection_iff.mp hf).1.1] at h1

private def listToSeq (A : ZFSet.{u}) (l : List {x : ZFSet.{u} // x ∈ A}) : ZFSet.{u} :=
  (prod (zfOfNat.{u} l.length) A).sep fun p ↦
    ∃ i : Fin l.length, p = pair (zfOfNat.{u} i.1) (l.get i).1

private lemma listToSeq_isFunc (A : ZFSet.{u}) (l : List {x : ZFSet.{u} // x ∈ A}) :
    IsFunc (zfOfNat.{u} l.length) A (listToSeq A l) := by
  refine ⟨sep_subset, fun x hx ↦ ?_⟩; obtain ⟨j, hj, rfl⟩ := mem_zfOfNat_iff.mp hx
  refine ⟨(l.get ⟨j, hj⟩).1,
    mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx, (l.get ⟨j, hj⟩).2⟩, ⟨j, hj⟩, rfl⟩,
    fun _ hy ↦ let ⟨_, i, hEq⟩ := mem_sep.mp hy
      (pair_injective hEq).2.trans
        (congrArg (fun t ↦ (l.get t).1) (Fin.ext (zfOfNat_inj.mp (pair_injective hEq).1)).symm)⟩

private noncomputable def seqEquivList (A : ZFSet.{u}) :
    {s : ZFSet.{u} // s ∈ seq A} ≃ List {x : ZFSet.{u} // x ∈ A} := by
  refine (Equiv.ofBijective (fun l : List {x : ZFSet.{u} // x ∈ A} ↦
    (⟨listToSeq A l, mem_seq_iff.mpr ⟨l.length, listToSeq_isFunc A l⟩⟩ :
      {s : ZFSet.{u} // s ∈ seq A})) ⟨fun l₁ l₂ hEq ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩).symm
  · have hv : listToSeq A l₁ = listToSeq A l₂ := congrArg Subtype.val hEq
    refine List.ext_get (isFunc_zfOfNat_unique (listToSeq_isFunc A l₁)
      (hv ▸ listToSeq_isFunc A l₂)) fun j hj₁ hj₂ ↦ Subtype.ext ?_
    obtain ⟨_, i, heq⟩ := mem_sep.mp (hv ▸ mem_sep.mpr ⟨pair_mem_prod.mpr
      ⟨zfOfNat_mem_zfOfNat_iff.mpr hj₁, (l₁.get ⟨j, hj₁⟩).2⟩, ⟨j, hj₁⟩, rfl⟩ :
      pair (zfOfNat.{u} j) (l₁.get ⟨j, hj₁⟩).1 ∈ listToSeq A l₂)
    exact (pair_injective heq).2.trans
      (congrArg (fun t ↦ (l₂.get t).1) (Fin.ext (zfOfNat_inj.mp (pair_injective heq).1) :
        (⟨j, hj₂⟩ : Fin l₂.length) = i).symm)
  · obtain ⟨k, hk⟩ := mem_seq_iff.mp hs
    let l := List.ofFn fun i : Fin k ↦
      (⟨zfApp A s (zfOfNat.{u} i.1), zfApp_mem hk (zfOfNat_mem_zfOfNat_iff.mpr i.2)⟩ :
        {x : ZFSet.{u} // x ∈ A})
    have hlen : l.length = k := List.length_ofFn
    refine ⟨l, Subtype.ext (ext fun p ↦ ?_)⟩; simp only [listToSeq, mem_sep]
    refine ⟨fun ⟨_, i, hp⟩ ↦ ?_, fun hp ↦ ?_⟩
    · have hg : (l.get i).1 = zfApp A s (zfOfNat.{u} i.1) := by simp [l]
      exact hp ▸ hg ▸ pair_zfApp_mem hk (zfOfNat_mem_zfOfNat_iff.mpr (hlen ▸ i.2))
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (hk.1 hp)
      obtain ⟨j, hj, rfl⟩ := mem_zfOfNat_iff.mp hx
      let i₀ : Fin l.length := ⟨j, hlen.symm ▸ hj⟩
      have hg : (l.get i₀).1 = y := by simp [l, i₀, zfApp_eq_of_pair_mem hk hx hp]
      exact ⟨pair_mem_prod.mpr ⟨hlen.symm ▸ hx, hy⟩, i₀, by rw [hg]⟩

private def mapListEquiv {α β : Type*} (e : α ≃ β) : List α ≃ List β :=
  ⟨List.map e, List.map e.symm, fun l ↦ by simp [List.map_map], fun l ↦ by simp [List.map_map]⟩

/-- For every infinite ordinal `α` (`Ordinal.omega0 ≤ α`), `α.toZFSet` is equinumerous to the set
`seq α.toZFSet` of finite sequences in `α.toZFSet` (`|\alpha| = |\mathrm{seq}(\alpha)|`). -/
theorem cardEq_toZFSet_seq {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) :
    CardEq α.toZFSet (seq α.toZFSet) := by
  have _ : Infinite α.ToType := infinite_toType_of_omega0_le hα
  obtain ⟨eList⟩ := Cardinal.eq.mp (Cardinal.mk_list_eq_mk α.ToType)
  exact cardEq_of_coe_equiv <| (toZFSetEquivToType α).trans <|
    eList.symm.trans <| (mapListEquiv (toZFSetEquivToType α).symm).trans
      (seqEquivList α.toZFSet).symm

/-- For every infinite von Neumann ordinal `α : ZFSet.{u}`, `CardEq α (seq α)`. -/
theorem cardEq_ordinal_seq {α : ZFSet.{u}} (hord : α.IsOrdinal) (hinf : IsInfiniteSet α) :
    CardEq α (seq α) := by
  simpa only [hord.toZFSet_rank_eq] using
    cardEq_toZFSet_seq ((IsOrdinal.omega0_le_rank_iff hord).mpr hinf)

/-- The set of finite sequences in the empty set consists solely of the empty sequence `{∅}`. -/
@[simp] theorem seq_empty : seq (∅ : ZFSet.{u}) = {∅} := by
  ext s; rw [mem_seq_iff, mem_singleton]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
  · rcases k with _ | m
    · exact mem_singleton.mp (seqOfLen_zero ∅ ▸ mem_seqOfLen_iff.mpr hk)
    · obtain ⟨y, hp, _⟩ := hk.2 (zfOfNat.{u} 0) (zfOfNat_mem_zfOfNat_iff.mpr (Nat.succ_pos m))
      exact (notMem_empty y (pair_mem_prod.mp (hk.1 hp)).2).elim
  · rintro rfl; exact ⟨0, mem_seqOfLen_iff.mp (by simp)⟩

/-- Sharpness on positive finite ordinals: for `n ≠ 0`, `seq (zfOfNat n)` is Dedekind-infinite. -/
theorem isDedekindInfinite_seq_zfOfNat {n : ℕ} (hn : n ≠ 0) :
    IsDedekindInfinite (seq (zfOfNat.{u} n)) := by
  have h0 : zfOfNat.{u} 0 ∈ zfOfNat.{u} n := zfOfNat_mem_zfOfNat_iff.mpr (Nat.pos_of_ne_zero hn)
  let cSeq : ZFSet.{u} → ZFSet.{u} := fun w ↦ prod w {zfOfNat.{u} 0}
  have hc_func : ∀ k : ℕ, IsFunc (zfOfNat.{u} k) (zfOfNat.{u} n) (cSeq (zfOfNat.{u} k)) :=
    fun k ↦ ⟨fun _ hp ↦ let ⟨_, hx, _, hy, hEq⟩ := mem_prod.mp hp
      hEq ▸ pair_mem_prod.mpr ⟨hx, mem_singleton.mp hy ▸ h0⟩,
      fun x hx ↦ ⟨zfOfNat.{u} 0, pair_mem_prod.mpr ⟨hx, mem_singleton.mpr rfl⟩,
        fun _ hy ↦ mem_singleton.mp (pair_mem_prod.mp hy).2⟩⟩
  refine isDedekindInfinite_iff.mpr
    (cardLE_of_injOn cSeq (fun _ hw ↦ ?_) fun _ hw₁ _ hw₂ hEq ↦ ?_)
  · obtain ⟨k, rfl⟩ := mem_omega_iff.mp hw; exact mem_seq_iff.mpr ⟨k, hc_func k⟩
  · obtain ⟨k₁, rfl⟩ := mem_omega_iff.mp hw₁; obtain ⟨k₂, rfl⟩ := mem_omega_iff.mp hw₂
    exact congrArg zfOfNat (isFunc_zfOfNat_unique (hc_func k₁) (hEq ▸ hc_func k₂))

/-- Sharpness of infinite-ordinal hypothesis: no finite ordinal `zfOfNat n` is equinumerous to
`seq (zfOfNat n)`. -/
theorem not_cardEq_zfOfNat_seq (n : ℕ) :
    ¬ CardEq (zfOfNat.{u} n) (seq (zfOfNat.{u} n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [zfOfNat_zero, seq_empty, empty_cardEq_iff]
    intro h
    have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.mpr rfl
    rw [h] at hm; exact notMem_empty ∅ hm
  · exact fun hEq ↦ isInfiniteSet_iff.mp (isDedekindInfinite_seq_zfOfNat hn).isInfiniteSet
      (hEq.isFiniteSet_iff.mp (isFiniteSet_zfOfNat n))

/-! ### 4. Canonical Bijection `\alpha \simeq \alpha + \alpha` and Finite-Block Partitions -/

private noncomputable def iioAddEquiv (a b : Ordinal.{u}) :
    Set.Iio (a + b) ≃ Set.Iio a ⊕ Set.Iio b where
  toFun x := if h : x.1 < a then Sum.inl ⟨x.1, h⟩
    else Sum.inr ⟨x.1 - a, (Ordinal.sub_lt_of_le (not_lt.mp h)).mpr x.2⟩
  invFun
    | Sum.inl x => ⟨x.1, Set.mem_Iio.mpr (x.2.trans_le le_self_add)⟩
    | Sum.inr y => ⟨a + y.1, Set.mem_Iio.mpr ((add_lt_add_iff_left a).mpr y.2)⟩
  left_inv x := by
    dsimp only; split_ifs with h <;> [rfl; exact Subtype.ext (Ordinal.add_sub_cancel_of_le
      (not_lt.mp h))]
  right_inv
    | Sum.inl x => by have hx : x.1 < a := x.2; simp [hx]
    | Sum.inr _ => by simp [not_lt.mpr (le_self_add : a ≤ a + _)]

private noncomputable def iioOmega0EquivNat : Set.Iio Ordinal.omega0.{u} ≃ ℕ :=
  (Equiv.ofBijective (fun n : ℕ ↦ (⟨n, Ordinal.natCast_lt_omega0 n⟩ : Set.Iio Ordinal.omega0.{u}))
    ⟨fun _ _ h ↦ Nat.cast_injective (congrArg Subtype.val h),
      fun ⟨_, ho⟩ ↦ let ⟨n, hn⟩ := Ordinal.lt_omega0.mp ho; ⟨n, Subtype.ext hn.symm⟩⟩).symm

private noncomputable def ordModNat (x : Ordinal.{u}) : ℕ :=
  iioOmega0EquivNat ⟨x % Ordinal.omega0, Ordinal.mod_lt x Ordinal.omega0_ne_zero⟩

private lemma div_add_ordModNat (x : Ordinal.{u}) :
    Ordinal.omega0 * (x / Ordinal.omega0) + (ordModNat x : Ordinal.{u}) = x := by
  rw [show (ordModNat x : Ordinal.{u}) = x % Ordinal.omega0 from
    congrArg Subtype.val (iioOmega0EquivNat.symm_apply_apply _), Ordinal.div_add_mod]

private lemma mul_add_nat_div_omega0 (q : Ordinal.{u}) (n : ℕ) :
    (Ordinal.omega0 * q + (n : Ordinal.{u})) / Ordinal.omega0 = q := by
  rw [Ordinal.mul_add_div q Ordinal.omega0_ne_zero,
    Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 n), add_zero]

private lemma ordModNat_mul_add_nat (q : Ordinal.{u}) (n : ℕ) :
    ordModNat (Ordinal.omega0 * q + (n : Ordinal.{u})) = n := by
  have hmod : (Ordinal.omega0 * q + (n : Ordinal.{u})) % Ordinal.omega0 = n := by
    rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (Ordinal.natCast_lt_omega0 n)]
  have hs : iioOmega0EquivNat.symm n = ⟨n, Ordinal.natCast_lt_omega0 n⟩ := rfl
  rw [ordModNat, ← iioOmega0EquivNat.eq_symm_apply, hs]; exact Subtype.ext hmod

private noncomputable def iioInfiniteEquivQuotProdNat {α : Ordinal.{u}}
    (hα : Ordinal.omega0 ≤ α) : Set.Iio α ≃ Set.Iio (α / Ordinal.omega0) × ℕ := by
  let Q : Ordinal.{u} := α / Ordinal.omega0; let r : ℕ := ordModNat α
  have hα_eq : Ordinal.omega0 * Q + (r : Ordinal.{u}) = α := div_add_ordModNat α
  have hQ_pos : 0 < Q := lt_of_not_ge fun hle ↦ by
    rw [nonpos_iff_eq_zero.mp hle, mul_zero, zero_add] at hα_eq
    exact not_lt_of_ge hα (hα_eq ▸ Ordinal.natCast_lt_omega0 r)
  have hdiv_le : ∀ x : Set.Iio α, x.1 / Ordinal.omega0 ≤ Q := fun x ↦ le_of_not_gt fun hgt ↦ by
    have h1 : α ≤ Ordinal.omega0 * (Q + 1) := by
      rw [mul_add, mul_one, ← hα_eq]
      exact (add_le_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 r).le
    exact not_lt_of_ge (h1.trans ((mul_le_mul_right (Order.add_one_le_of_lt hgt)
      Ordinal.omega0).trans (Ordinal.mul_div_le x.1 Ordinal.omega0))) x.2
  refine
    { toFun := fun x ↦
        if hqQ : x.1 / Ordinal.omega0 = Q then (⟨0, hQ_pos⟩, ordModNat x.1)
        else if _ : x.1 / Ordinal.omega0 = 0 then (⟨0, hQ_pos⟩, ordModNat x.1 + r)
        else (⟨x.1 / Ordinal.omega0, (hdiv_le x).lt_of_ne hqQ⟩, ordModNat x.1)
      invFun := fun ⟨q, n⟩ ↦
        if _ : q.1 = 0 then
          if hnr : n < r then ⟨Ordinal.omega0 * Q + n, by
            rw [Set.mem_Iio, ← hα_eq]; exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr hnr)⟩
          else ⟨((n - r : ℕ) : Ordinal.{u}), (Ordinal.natCast_lt_omega0 _).trans_le hα⟩
        else ⟨Ordinal.omega0 * q.1 + n, by
          have hlt1 : Ordinal.omega0 * q.1 + n < Ordinal.omega0 * (q.1 + 1) := by
            rw [mul_add, mul_one]; exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 n)
          exact hlt1.trans_le ((mul_le_mul_right (Order.add_one_le_of_lt q.2)
            Ordinal.omega0).trans (Ordinal.mul_div_le α Ordinal.omega0))⟩
      left_inv := fun x ↦ Subtype.ext <| by
        dsimp only; by_cases hqQ : x.1 / Ordinal.omega0 = Q
        · have hx_lt : Ordinal.omega0 * (x.1 / Ordinal.omega0) + (ordModNat x.1 : Ordinal.{u}) <
              Ordinal.omega0 * Q + (r : Ordinal.{u}) := by
            rw [div_add_ordModNat, hα_eq]; exact x.2
          rw [hqQ] at hx_lt
          simp only [hqQ, ↓reduceDIte, Nat.cast_lt.mp ((add_lt_add_iff_left _).mp hx_lt)]
          rw [← hqQ, div_add_ordModNat]
        · by_cases hq0 : x.1 / Ordinal.omega0 = 0
          · simp only [hq0, ne_of_lt hQ_pos, ↓reduceDIte, Nat.not_lt.mpr (Nat.le_add_left r _),
              Nat.add_sub_cancel]
            have h1 := div_add_ordModNat x.1; rwa [hq0, mul_zero, zero_add] at h1
          · simp only [hqQ, hq0, ↓reduceDIte, div_add_ordModNat]
      right_inv := fun ⟨q, n⟩ ↦ by
        have hq_ne_Q : q.1 ≠ Q := ne_of_lt q.2; dsimp only
        by_cases hq0 : q.1 = 0
        · obtain rfl : q = ⟨0, hQ_pos⟩ := Subtype.ext hq0
          by_cases hnr : n < r
          · simp only [↓reduceDIte, hnr, mul_add_nat_div_omega0, ordModNat_mul_add_nat]
          · have h0d : (((n - r : ℕ) : Ordinal.{u}) / Ordinal.omega0) = 0 :=
              Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 _)
            have h0m : ordModNat ((n - r : ℕ) : Ordinal.{u}) = n - r := by
              simpa using ordModNat_mul_add_nat 0 (n - r)
            simp only [↓reduceDIte, hnr, h0d, ne_of_lt hQ_pos, h0m,
              Nat.sub_add_cancel (Nat.not_lt.mp hnr)]
        · simp only [hq0, ↓reduceDIte, mul_add_nat_div_omega0, hq_ne_Q, ordModNat_mul_add_nat] }

private def natEquivNatSumNat : ℕ ≃ ℕ ⊕ ℕ where
  toFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  invFun | Sum.inl k => 2 * k | Sum.inr k => 2 * k + 1
  left_inv n := by dsimp only; by_cases h : n % 2 = 0 <;> simp [h] <;> omega
  right_inv
    | Sum.inl _ => by simp
    | Sum.inr k => by simp [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]

private noncomputable def ordinalAddSelfEquiv {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) :
    Set.Iio α ≃ Set.Iio (α + α) :=
  let e := iioInfiniteEquivQuotProdNat hα
  e.trans <| (Equiv.prodCongr (Equiv.refl _) natEquivNatSumNat).trans <|
    (Equiv.prodSumDistrib _ ℕ ℕ).trans <|
      (Equiv.sumCongr e.symm e.symm).trans (iioAddEquiv α α).symm

/-- Every infinite ordinal `α` satisfies `CardEq α.toZFSet (α + α).toZFSet`. -/
theorem cardEq_toZFSet_add_self {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) :
    CardEq α.toZFSet (α + α).toZFSet :=
  cardEq_of_coe_equiv <|
    (toZFSetEquivIio α).trans ((ordinalAddSelfEquiv hα).trans (toZFSetEquivIio (α + α)).symm)

private noncomputable def prodEquiv (A B : ZFSet.{u}) :
    {p : ZFSet.{u} // p ∈ prod A B} ≃ {x : ZFSet.{u} // x ∈ A} × {y : ZFSet.{u} // y ∈ B} :=
  (Equiv.ofBijective
    (fun q : {x : ZFSet.{u} // x ∈ A} × {y : ZFSet.{u} // y ∈ B} ↦
      (⟨pair q.1.1 q.2.1, pair_mem_prod.mpr ⟨q.1.2, q.2.2⟩⟩ : {p : ZFSet.{u} // p ∈ prod A B}))
    ⟨fun _ _ hEq ↦ let hp := pair_injective (congrArg Subtype.val hEq)
      Prod.ext (Subtype.ext hp.1) (Subtype.ext hp.2),
      fun ⟨_, hp⟩ ↦ let ⟨a, ha, b, hb, hEq⟩ := mem_prod.mp hp
        ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hEq.symm⟩⟩).symm

private lemma cardEq_prod_zfOfNat_two_toZFSet {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) :
    CardEq (prod α.toZFSet (zfOfNat.{u} 2)) α.toZFSet := by
  let fin2EquivSum : Fin 2 ≃ Unit ⊕ Unit :=
    ⟨fun i ↦ if i.1 = 0 then Sum.inl () else Sum.inr (),
      Sum.elim (fun _ ↦ ⟨0, by decide⟩) (fun _ ↦ ⟨1, by decide⟩),
      fun ⟨k, _⟩ ↦ by rcases k with _ | _ | k <;> [rfl; rfl; omega],
      fun s ↦ by rcases s with ⟨⟩ | ⟨⟩ <;> rfl⟩
  exact cardEq_of_coe_equiv <| (prodEquiv α.toZFSet (zfOfNat.{u} 2)).trans <|
    (Equiv.prodCongr (toZFSetEquivIio α) ((zfOfNatEquivFin 2).trans fin2EquivSum)).trans <|
      (Equiv.prodSumDistrib (Set.Iio α) Unit Unit).trans <|
        (Equiv.sumCongr (Equiv.prodPUnit _) (Equiv.prodPUnit _)).trans <|
          (iioAddEquiv α α).symm.trans <|
            (ordinalAddSelfEquiv hα).symm.trans (toZFSetEquivIio α).symm

private lemma cardEq_prod_self_toZFSet {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) :
    CardEq (prod α.toZFSet α.toZFSet) α.toZFSet := by
  have _ : Infinite α.ToType := infinite_toType_of_omega0_le hα
  have hmul : #(α.ToType × α.ToType) = #α.ToType := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact Cardinal.mul_eq_self (Cardinal.aleph0_le_mk α.ToType)
  obtain ⟨eProd⟩ := Cardinal.eq.mp hmul
  exact cardEq_of_coe_equiv <| (prodEquiv α.toZFSet α.toZFSet).trans <|
    (Equiv.prodCongr (toZFSetEquivToType α) (toZFSetEquivToType α)).trans <|
      eProd.trans (toZFSetEquivToType α).symm

private def partRel (A π : ZFSet.{u}) : ZFSet.{u} :=
  (prod A A).sep fun p ↦ ∃ x ∈ A, ∃ y ∈ A, p = pair x y ∧ y ∈ partBlock π x

private lemma cardLE_partSet_powerset_prod (A : ZFSet.{u}) :
    CardLE (partSet A) (prod A A).powerset := by
  refine cardLE_of_injOn (partRel A) (fun _ _ ↦ mem_powerset.mpr sep_subset)
    fun π₁ hπ₁ π₂ hπ₂ hEq ↦ ?_
  have hmem_rel : ∀ {π : ZFSet.{u}}, IsSetPartition A π → ∀ x ∈ A, ∀ y,
      y ∈ partBlock π x ↔ pair x y ∈ partRel A π := fun hp x hx y ↦
    ⟨fun hy ↦ have hyA := hp.subset (hp.partBlock_mem hx) hy
      mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx, hyA⟩, x, hx, y, hyA, rfl, hy⟩,
      fun hm ↦ let ⟨_, _, _, _, _, hpEq, hy'⟩ := mem_sep.mp hm
        (pair_injective hpEq).1 ▸ (pair_injective hpEq).2 ▸ hy'⟩
  have hsub : ∀ {σ₁ σ₂ : ZFSet.{u}}, IsSetPartition A σ₁ → IsSetPartition A σ₂ →
      partRel A σ₁ = partRel A σ₂ → σ₁ ⊆ σ₂ := fun {σ₁ σ₂} hs₁ hs₂ hrEq P hP ↦ by
    rcases eq_empty_or_nonempty P with rfl | ⟨x, hxP⟩
    · exact (hs₁.ne_empty hP rfl).elim
    · have hxA := hs₁.subset hP hxP
      have hbl : partBlock σ₁ x = partBlock σ₂ x := ext fun y ↦ by
        rw [hmem_rel hs₁ x hxA y, hrEq, ← hmem_rel hs₂ x hxA y]
      exact hs₁.partBlock_eq_of_mem hP hxP ▸ hbl ▸ hs₂.partBlock_mem hxA
  exact subset_antisymm (hsub (mem_partSet_iff.mp hπ₁) (mem_partSet_iff.mp hπ₂) hEq)
    (hsub (mem_partSet_iff.mp hπ₂) (mem_partSet_iff.mp hπ₁) hEq.symm)

/-- Every singleton `{a}` in `ZFSet.{u}` is a finite set. -/
@[simp] theorem isFiniteSet_singleton (a : ZFSet.{u}) : IsFiniteSet {a} :=
  isFiniteSet_iff.mpr ⟨1, cardEq_of_invOn (fun _ ↦ a) (fun _ ↦ zfOfNat.{u} 0)
    (fun _ _ ↦ mem_singleton.mpr rfl) (fun _ _ ↦ zfOfNat_mem_zfOfNat_iff.mpr Nat.zero_lt_one)
    (fun _ hx ↦ by
      obtain ⟨k, hk, rfl⟩ := mem_zfOfNat_iff.mp hx; obtain rfl := Nat.lt_one_iff.mp hk; rfl)
    (fun _ hy ↦ (mem_singleton.mp hy).symm)⟩

/-- Every unordered pair `{a, b}` in `ZFSet.{u}` is a finite set. -/
@[simp] theorem isFiniteSet_pair (a b : ZFSet.{u}) : IsFiniteSet {a, b} := by
  classical
  by_cases hab : a = b
  · subst hab; rw [show ({a, a} : ZFSet.{u}) = {a} by ext; simp]; exact isFiniteSet_singleton a
  · refine isFiniteSet_iff.mpr ⟨2, cardEq_of_invOn
      (fun z ↦ if z = zfOfNat.{u} 0 then a else b)
      (fun w ↦ if w = a then zfOfNat.{u} 0 else zfOfNat.{u} 1)
      (fun _ _ ↦ by split_ifs <;> [exact mem_insert a {b};
        exact mem_insert_of_mem a (mem_singleton.mpr rfl)])
      (fun _ _ ↦ by split_ifs <;> exact zfOfNat_mem_zfOfNat_iff.mpr (by decide))
      (fun _ hz ↦ ?_) (fun _ hw ↦ ?_)⟩
    · obtain ⟨k, _, rfl⟩ := mem_zfOfNat_iff.mp hz
      rcases k with _ | _ | k <;> [simp; simp [Ne.symm hab]; omega]
    · rcases mem_insert_iff.mp hw with rfl | h <;> [simp; simp [mem_singleton.mp h, Ne.symm hab]]

private def pairBlock (x : ZFSet.{u}) : ZFSet.{u} :=
  {pair x (zfOfNat.{u} 0), pair x (zfOfNat.{u} 1)}

private lemma pairBlock_subset_prod {A x : ZFSet.{u}} (hx : x ∈ A) :
    pairBlock x ⊆ prod A (zfOfNat.{u} 2) := fun _ hz ↦ by
  rcases mem_insert_iff.mp hz with rfl | hz'
  · exact pair_mem_prod.mpr ⟨hx, zfOfNat_mem_zfOfNat_iff.mpr (by decide)⟩
  · rw [mem_singleton.mp hz']
    exact pair_mem_prod.mpr ⟨hx, zfOfNat_mem_zfOfNat_iff.mpr (by decide)⟩

private def pairTogglePart (A X : ZFSet.{u}) : ZFSet.{u} :=
  (prod A (zfOfNat.{u} 2)).powerset.sep fun P ↦
    (∃ x ∈ X, P = pairBlock x) ∨ ∃ x ∈ A \ X, ∃ y ∈ zfOfNat.{u} 2, P = {pair x y}

private lemma pairTogglePart_mem_partFinSet {A X : ZFSet.{u}} :
    pairTogglePart A X ∈ partFinSet (prod A (zfOfNat.{u} 2)) := by
  have hchar : ∀ {P q : ZFSet.{u}}, P ∈ pairTogglePart A X → q ∈ P →
      ∃ x y, q = pair x y ∧ ((x ∈ X ∧ P = pairBlock x) ∨ (x ∉ X ∧ P = {q})) := fun hP hqP ↦ by
    rcases (mem_sep.mp hP).2 with ⟨x, hxX, rfl⟩ | ⟨x, hxDiff, y, _, rfl⟩
    · rcases mem_insert_iff.mp hqP with rfl | hq'
      · exact ⟨x, zfOfNat.{u} 0, rfl, Or.inl ⟨hxX, rfl⟩⟩
      · rw [mem_singleton.mp hq']; exact ⟨x, zfOfNat.{u} 1, rfl, Or.inl ⟨hxX, rfl⟩⟩
    · rw [mem_singleton.mp hqP]; exact ⟨x, y, rfl, Or.inr ⟨(mem_sdiff.mp hxDiff).2, rfl⟩⟩
  refine mem_partFinSet_iff.mpr ⟨isSetPartition_iff.mpr ⟨fun P hP ↦ ?_, ext fun q ↦ ?_,
    fun _ hP₁ _ hP₂ _ hq₁ hq₂ ↦ ?_⟩, fun _ hP ↦ ?_⟩
  · obtain ⟨hsub, hform⟩ := mem_sep.mp hP; refine ⟨fun h0 ↦ ?_, mem_powerset.mp hsub⟩
    rcases hform with ⟨x, _, rfl⟩ | ⟨x, _, y, _, rfl⟩
    · exact notMem_empty (pair x (zfOfNat.{u} 0)) (h0 ▸ mem_insert _ _)
    · exact notMem_empty (pair x y) (h0 ▸ mem_singleton.mpr rfl)
  · rw [mem_sUnion]
    refine ⟨fun ⟨_, hP, hqP⟩ ↦ mem_powerset.mp (mem_sep.mp hP).1 hqP, fun hq ↦ ?_⟩
    obtain ⟨x, hxA, y, hy2, rfl⟩ := mem_prod.mp hq
    by_cases hxX : x ∈ X
    · refine ⟨pairBlock x, mem_sep.mpr ⟨mem_powerset.mpr (pairBlock_subset_prod hxA),
        Or.inl ⟨x, hxX, rfl⟩⟩, ?_⟩
      obtain ⟨k, _, rfl⟩ := mem_zfOfNat_iff.mp hy2; rcases k with _ | _ | k <;>
        [exact mem_insert _ _; exact mem_insert_of_mem _ (mem_singleton.mpr rfl); omega]
    · exact ⟨{pair x y}, mem_sep.mpr ⟨mem_powerset.mpr fun _ hz ↦ mem_singleton.mp hz ▸ hq,
        Or.inr ⟨x, mem_sdiff.mpr ⟨hxA, hxX⟩, y, hy2, rfl⟩⟩, mem_singleton.mpr rfl⟩
  · obtain ⟨x₁, _, hqEq₁, hc₁⟩ := hchar hP₁ hq₁; obtain ⟨x₂, _, hqEq₂, hc₂⟩ := hchar hP₂ hq₂
    obtain rfl : x₁ = x₂ := (pair_injective (hqEq₁.symm.trans hqEq₂)).1
    rcases hc₁ with ⟨hxX, rfl⟩ | ⟨hnX, rfl⟩ <;> rcases hc₂ with ⟨hxX', rfl⟩ | ⟨hnX', rfl⟩ <;>
      [rfl; exact (hnX' hxX).elim; exact (hnX hxX').elim; rfl]
  · rcases (mem_sep.mp hP).2 with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
      [exact isFiniteSet_pair _ _; exact isFiniteSet_singleton _]

private lemma cardLE_powerset_partFinSet_prod_two (A : ZFSet.{u}) :
    CardLE A.powerset (partFinSet (prod A (zfOfNat.{u} 2))) := by
  have hmem_iff : ∀ {X x : ZFSet.{u}}, x ∈ A → (x ∈ X ↔ pairBlock x ∈ pairTogglePart A X) :=
    fun {X x} hxA ↦ ⟨fun hxX ↦ mem_sep.mpr
        ⟨mem_powerset.mpr (pairBlock_subset_prod hxA), Or.inl ⟨x, hxX, rfl⟩⟩,
      fun hmem ↦ by
        rcases (mem_sep.mp hmem).2 with ⟨x', hx'X, hEq⟩ | ⟨x', _, y, _, hEq⟩
        · rcases mem_insert_iff.mp (hEq ▸ mem_insert _ _ : pair x (zfOfNat.{u} 0) ∈ pairBlock x')
            with h | h
          · exact (pair_injective h).1 ▸ hx'X
          · exact (pair_injective (mem_singleton.mp h)).1 ▸ hx'X
        · have hm0 : pair x (zfOfNat.{u} 0) ∈ pairBlock x := mem_insert _ _
          have hm1 : pair x (zfOfNat.{u} 1) ∈ pairBlock x :=
            mem_insert_of_mem _ (mem_singleton.mpr rfl)
          rw [hEq, mem_singleton] at hm0 hm1
          exact (zfOfNat_inj.not.mpr Nat.zero_ne_one
            (pair_injective (hm0.trans hm1.symm)).2).elim⟩
  refine cardLE_of_injOn (pairTogglePart A) (fun _ _ ↦ pairTogglePart_mem_partFinSet)
    fun X₁ hX₁ X₂ hX₂ hEq ↦ ext fun x ↦ ?_
  have hs₁ := mem_powerset.mp hX₁; have hs₂ := mem_powerset.mp hX₂
  exact ⟨fun hx₁ ↦ (hmem_iff (hs₁ hx₁)).mpr (hEq ▸ (hmem_iff (hs₁ hx₁)).mp hx₁),
    fun hx₂ ↦ (hmem_iff (hs₂ hx₂)).mpr (hEq.symm ▸ (hmem_iff (hs₂ hx₂)).mp hx₂)⟩

/-- For every infinite ordinal `α` (`Ordinal.omega0 ≤ α`), the set `partFinSet α.toZFSet` of
finite-block partitions of `α.toZFSet` is equinumerous to `α.toZFSet.powerset`
(`|\mathrm{Part}_{\mathrm{fin}}(\alpha)| = 2^{|\alpha|}`). -/
theorem cardEq_partFinSet_powerset_toZFSet {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) :
    CardEq (partFinSet α.toZFSet) α.toZFSet.powerset :=
  CardEq.of_cardLE_antisymm
    ((CardLE.of_subset (partFinSet_subset_partSet α.toZFSet)).trans <|
      (cardLE_partSet_powerset_prod α.toZFSet).trans
        (cardEq_prod_self_toZFSet hα).powerset.cardLE)
    ((cardLE_powerset_partFinSet_prod_two α.toZFSet).trans
      (cardEq_prod_zfOfNat_two_toZFSet hα).partFinSet.cardLE)

/-- For every infinite von Neumann ordinal `α : ZFSet.{u}`, `CardEq (partFinSet α) α.powerset`. -/
theorem cardEq_partFinSet_powerset_of_isOrdinal {α : ZFSet.{u}}
    (hord : α.IsOrdinal) (hinf : IsInfiniteSet α) : CardEq (partFinSet α) α.powerset := by
  simpa only [hord.toZFSet_rank_eq] using
    cardEq_partFinSet_powerset_toZFSet ((IsOrdinal.omega0_le_rank_iff hord).mpr hinf)

/-- Sharpness of infinite-ordinal hypothesis: on `zfOfNat 1`, `partFinSet (zfOfNat 1)` has
size `1` whereas `(zfOfNat 1).powerset` has size `2`, so they are not equinumerous. -/
theorem not_cardEq_partFinSet_powerset_one :
    ¬ CardEq (partFinSet (zfOfNat.{u} 1)) (zfOfNat.{u} 1).powerset := by
  rw [partFinSet_eq_partSet_of_isFiniteSet (isFiniteSet_zfOfNat 1)]
  intro hEq; have hb : Nat.bell 1 = 1 := by simp
  exact (cardLT_powerset (zfOfNat.{u} 1)).not_cardEq
    ((hb ▸ (cardEq_partSet_zfOfNat.{u} 1).symm).trans hEq)

/-- For every infinite ordinal `α`, `CardLT (seq α.toZFSet) (partFinSet α.toZFSet)`. -/
theorem cardLT_seq_partFinSet_of_infinite_ordinal {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) :
    CardLT (seq α.toZFSet) (partFinSet α.toZFSet) :=
  ((cardEq_toZFSet_seq hα).symm.cardLT_congr (cardEq_partFinSet_powerset_toZFSet hα)).mpr
    (cardLT_powerset α.toZFSet)

/-- For every infinite von Neumann ordinal `α : ZFSet.{u}`, `CardLT (seq α) (partFinSet α)`. -/
theorem cardLT_seq_partFinSet_of_isOrdinal {α : ZFSet.{u}}
    (hord : α.IsOrdinal) (hinf : IsInfiniteSet α) : CardLT (seq α) (partFinSet α) := by
  simpa only [hord.toZFSet_rank_eq] using
    cardLT_seq_partFinSet_of_infinite_ordinal ((IsOrdinal.omega0_le_rank_iff hord).mpr hinf)

/-- For every infinite well-orderable set `A` (`CardEq α.toZFSet A` with `Ordinal.omega0 ≤ α`),
`CardLT (seq A) (partFinSet A)` (`|\mathrm{seq}(A)| < |\mathrm{Part}_{\mathrm{fin}}(A)|`). -/
theorem cardLT_seq_partFinSet_of_cardEq_ordinal {A : ZFSet.{u}} {α : Ordinal.{u}}
    (hα : Ordinal.omega0 ≤ α) (hA : CardEq α.toZFSet A) : CardLT (seq A) (partFinSet A) :=
  (hA.seq.cardLT_congr hA.partFinSet).mp (cardLT_seq_partFinSet_of_infinite_ordinal hα)

/-! ### 5. Choice-Free Transfinite Diagonal Absorption (`|A| = |A \setminus B|`) -/

private noncomputable def packTwoOrd {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    (b : Bool) (z : ZFSet.{u}) : ZFSet.{u} :=
  if hlt : z.rank < α then ((ordinalAddSelfEquiv hα).symm ((iioAddEquiv α α).symm
    (if b then Sum.inr ⟨z.rank, hlt⟩ else Sum.inl ⟨z.rank, hlt⟩))).1.toZFSet else ∅

private lemma packTwoOrd_mem {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    (b : Bool) {z : ZFSet.{u}} (hz : z ∈ α.toZFSet) : packTwoOrd hα b z ∈ α.toZFSet := by
  simp only [packTwoOrd, rank_lt_of_mem_toZFSet hz, ↓reduceDIte]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
    ((ordinalAddSelfEquiv hα).symm ((iioAddEquiv α α).symm _)).2

private lemma packTwoOrd_inj {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    {b₁ b₂ : Bool} {z₁ z₂ : ZFSet.{u}} (hz₁ : z₁ ∈ α.toZFSet) (hz₂ : z₂ ∈ α.toZFSet)
    (hEq : packTwoOrd hα b₁ z₁ = packTwoOrd hα b₂ z₂) : b₁ = b₂ ∧ z₁ = z₂ := by
  simp only [packTwoOrd, rank_lt_of_mem_toZFSet hz₁, rank_lt_of_mem_toZFSet hz₂,
    ↓reduceDIte] at hEq
  have hs := (iioAddEquiv α α).symm.injective
    ((ordinalAddSelfEquiv hα).symm.injective (Subtype.ext (Ordinal.toZFSet_injective hEq)))
  cases b₁ <;> cases b₂ <;> [skip; exact nomatch hs; exact nomatch hs; skip]
  · have hr : z₁.rank = z₂.rank := congrArg Subtype.val (Sum.inl.inj hs)
    exact ⟨rfl, by rw [← toZFSet_rank_of_mem_toZFSet hz₁, hr, toZFSet_rank_of_mem_toZFSet hz₂]⟩
  · have hr : z₁.rank = z₂.rank := congrArg Subtype.val (Sum.inr.inj hs)
    exact ⟨rfl, by rw [← toZFSet_rank_of_mem_toZFSet hz₁, hr, toZFSet_rank_of_mem_toZFSet hz₂]⟩

private noncomputable def unionPackCode {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    (U : ZFSet.{u}) (uMap vMap : ZFSet.{u} → ZFSet.{u}) (x : ZFSet.{u}) : ZFSet.{u} := by
  classical exact if x ∈ U then packTwoOrd hα false (uMap x) else packTwoOrd hα true (vMap x)

private lemma unionPackCode_mem {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    {U V : ZFSet.{u}} {uMap vMap : ZFSet.{u} → ZFSet.{u}}
    (hU : ∀ x ∈ U, uMap x ∈ α.toZFSet) (hV : ∀ x, x ∈ V → x ∉ U → vMap x ∈ α.toZFSet)
    {x : ZFSet.{u}} (hx : x ∈ U ∪ V) : unionPackCode hα U uMap vMap x ∈ α.toZFSet := by
  classical dsimp only [unionPackCode]; split_ifs with hxU
  · exact packTwoOrd_mem hα false (hU x hxU)
  · exact packTwoOrd_mem hα true (hV x ((mem_union.mp hx).resolve_left hxU) hxU)

private lemma unionPackCode_inj {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    {U V : ZFSet.{u}} {uMap vMap : ZFSet.{u} → ZFSet.{u}}
    (hU : ∀ x ∈ U, uMap x ∈ α.toZFSet) (hUi : ∀ x₁ ∈ U, ∀ x₂ ∈ U, uMap x₁ = uMap x₂ → x₁ = x₂)
    (hV : ∀ x, x ∈ V → x ∉ U → vMap x ∈ α.toZFSet)
    (hVi : ∀ x₁, x₁ ∈ V → x₁ ∉ U → ∀ x₂, x₂ ∈ V → x₂ ∉ U → vMap x₁ = vMap x₂ → x₁ = x₂)
    {x₁ x₂ : ZFSet.{u}} (hx₁ : x₁ ∈ U ∪ V) (hx₂ : x₂ ∈ U ∪ V)
    (hEq : unionPackCode hα U uMap vMap x₁ = unionPackCode hα U uMap vMap x₂) : x₁ = x₂ := by
  classical dsimp only [unionPackCode] at hEq; split_ifs at hEq with h₁U h₂U h₂U
  · exact hUi x₁ h₁U x₂ h₂U (packTwoOrd_inj hα (hU x₁ h₁U) (hU x₂ h₂U) hEq).2
  · exact nomatch (packTwoOrd_inj hα (hU x₁ h₁U)
      (hV x₂ ((mem_union.mp hx₂).resolve_left h₂U) h₂U) hEq).1
  · exact nomatch (packTwoOrd_inj hα (hV x₁ ((mem_union.mp hx₁).resolve_left h₁U) h₁U)
      (hU x₂ h₂U) hEq).1
  · have h₁V := (mem_union.mp hx₁).resolve_left h₁U
    have h₂V := (mem_union.mp hx₂).resolve_left h₂U
    exact hVi x₁ h₁V h₁U x₂ h₂V h₂U (packTwoOrd_inj hα (hV x₁ h₁V h₁U) (hV x₂ h₂V h₂U) hEq).2

private noncomputable def transfiniteDiagSeq {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    (φ : ZFSet.{u} → ZFSet.{u}) : Set.Iio (α + α) → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf (fun x : Set.Iio (α + α) ↦ x.1) wellFounded_lt) fun β rec ↦
    if _ : β.1 < α then φ β.1.toZFSet
    else α.toZFSet.sep fun x ↦ ∀ ξ : Set.Iio α, x = ξ.1.toZFSet →
      ∀ hF : (ordinalAddSelfEquiv hα ξ).1 < β.1, ξ.1.toZFSet ∉ rec (ordinalAddSelfEquiv hα ξ) hF

private lemma transfiniteDiagSeq_lt_eq {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    (φ : ZFSet.{u} → ZFSet.{u}) {β : Set.Iio (α + α)} (hβ : β.1 < α) :
    transfiniteDiagSeq hα φ β = φ β.1.toZFSet := by
  rw [transfiniteDiagSeq, WellFounded.fix_eq]; simp [hβ]

private lemma transfiniteDiagSeq_ge_eq {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    (φ : ZFSet.{u} → ZFSet.{u}) {β : Set.Iio (α + α)} (hβ : α ≤ β.1) :
    transfiniteDiagSeq hα φ β = α.toZFSet.sep fun x ↦ ∀ ξ : Set.Iio α, x = ξ.1.toZFSet →
      (ordinalAddSelfEquiv hα ξ).1 < β.1 →
        ξ.1.toZFSet ∉ transfiniteDiagSeq hα φ (ordinalAddSelfEquiv hα ξ) := by
  rw [transfiniteDiagSeq, WellFounded.fix_eq]; simp only [not_lt.mpr hβ, ↓reduceDIte]

private lemma transfiniteDiagSeq_mem_powerset {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    {φ : ZFSet.{u} → ZFSet.{u}} (hφ : ∀ z ∈ α.toZFSet, φ z ∈ α.toZFSet.powerset)
    (β : Set.Iio (α + α)) : transfiniteDiagSeq hα φ β ∈ α.toZFSet.powerset := by
  rcases lt_or_ge β.1 α with hlt | hge
  · exact transfiniteDiagSeq_lt_eq hα φ hlt ▸ hφ _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
  · rw [transfiniteDiagSeq_ge_eq hα φ hge]; exact mem_powerset.mpr sep_subset

private lemma mem_transfiniteDiagSeq_ge_iff {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    (φ : ZFSet.{u} → ZFSet.{u}) {β : Set.Iio (α + α)} (hβ : α ≤ β.1)
    {ξ : Set.Iio α} (hF : (ordinalAddSelfEquiv hα ξ).1 < β.1) :
    ξ.1.toZFSet ∈ transfiniteDiagSeq hα φ β ↔
      ξ.1.toZFSet ∉ transfiniteDiagSeq hα φ (ordinalAddSelfEquiv hα ξ) := by
  rw [transfiniteDiagSeq_ge_eq hα φ hβ, mem_sep]
  simp only [Ordinal.toZFSet_mem_toZFSet_iff.mpr ξ.2, true_and]
  exact ⟨fun H ↦ H ξ rfl hF, fun hn ξ' hEq _ ↦ Subtype.ext (Ordinal.toZFSet_injective hEq) ▸ hn⟩

private lemma transfiniteDiagSeq_injective {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    {φ : ZFSet.{u} → ZFSet.{u}}
    (hφ_inj : ∀ z₁ ∈ α.toZFSet, ∀ z₂ ∈ α.toZFSet, φ z₁ = φ z₂ → z₁ = z₂) :
    Function.Injective (transfiniteDiagSeq hα φ) := by
  have hlt_ne : ∀ γ β : Set.Iio (α + α), γ.1 < β.1 →
      transfiniteDiagSeq hα φ γ ≠ transfiniteDiagSeq hα φ β := fun γ β hlt hEq ↦ by
    rcases lt_or_ge β.1 α with hβ | hβ
    · have hγ : γ.1 < α := hlt.trans hβ
      rw [transfiniteDiagSeq_lt_eq hα φ hγ, transfiniteDiagSeq_lt_eq hα φ hβ] at hEq
      exact ne_of_lt hlt (Ordinal.toZFSet_injective (hφ_inj _
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ) _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ) hEq))
    · let ξ : Set.Iio α := (ordinalAddSelfEquiv hα).symm γ
      have hF : ordinalAddSelfEquiv hα ξ = γ := (ordinalAddSelfEquiv hα).apply_symm_apply γ
      have hiff := mem_transfiniteDiagSeq_ge_iff hα φ hβ (hF.symm ▸ hlt)
      rw [hF, hEq] at hiff; exact iff_not_self hiff
  intro β₁ β₂ hEq; rcases lt_trichotomy β₁.1 β₂.1 with hlt | heq | hgt
  · exact (hlt_ne β₁ β₂ hlt hEq).elim
  · exact Subtype.ext heq
  · exact (hlt_ne β₂ β₁ hgt hEq.symm).elim

/-- Exact-cardinality case of complement absorption: if `C ⊆ A`, `CardEq A α.toZFSet.powerset`,
and `CardEq C α.toZFSet` for an infinite ordinal `Ordinal.omega0 ≤ α`, then `CardEq A (A \ C)`,
proved without invoking Choice on `A` via transfinite diagonalization on `α + α`. -/
theorem cardEq_sdiff_of_cardEq_powerset_of_cardEq {A C : ZFSet.{u}} {α : Ordinal.{u}}
    (hα : Ordinal.omega0 ≤ α) (hC : C ⊆ A) (hA : CardEq A α.toZFSet.powerset)
    (hC_eq : CardEq C α.toZFSet) : CardEq A (A \ C) := by
  classical
  obtain ⟨fA, hfA⟩ := cardEq_iff.mp hA; obtain ⟨fC, hfC⟩ := cardEq_iff.mp hC_eq
  have hfA_f := (isZFBijection_iff.mp hfA).1; have hfC_f := (isZFBijection_iff.mp hfC).1
  let invA := zfInv α.toZFSet.powerset A fA; let invC := zfInv α.toZFSet C fC
  have hiA := zfInv_isZFBijection hfA; have hiC := zfInv_isZFBijection hfC
  have hiA_f := (isZFBijection_iff.mp hiA).1; have hiC_f := (isZFBijection_iff.mp hiC).1
  let φ : ZFSet.{u} → ZFSet.{u} := fun z ↦ zfApp α.toZFSet.powerset fA (zfApp C invC z)
  have hφ_mem : ∀ z ∈ α.toZFSet, φ z ∈ α.toZFSet.powerset := fun _ hz ↦
    zfApp_mem hfA_f (hC (zfApp_mem hiC_f hz))
  have hφ_inj : ∀ z₁ ∈ α.toZFSet, ∀ z₂ ∈ α.toZFSet, φ z₁ = φ z₂ → z₁ = z₂ :=
    fun _ hz₁ _ hz₂ hEq ↦ zfApp_inj_of_isZFInjection hiC.isZFInjection hz₁ hz₂
      (zfApp_inj_of_isZFInjection hfA.isZFInjection
        (hC (zfApp_mem hiC_f hz₁)) (hC (zfApp_mem hiC_f hz₂)) hEq)
  let g := transfiniteDiagSeq hα φ
  have hg_inj : Function.Injective g := transfiniteDiagSeq_injective hα hφ_inj
  let Gzf : ZFSet.{u} → ZFSet.{u} := fun z ↦
    if hz : z.rank < α then g ⟨α + z.rank, (add_lt_add_iff_left α).mpr hz⟩ else ∅
  have hG_mem : ∀ {z : ZFSet.{u}}, z ∈ α.toZFSet → Gzf z ∈ α.toZFSet.powerset := fun hz ↦ by
    simp only [Gzf, rank_lt_of_mem_toZFSet hz, ↓reduceDIte]
    exact transfiniteDiagSeq_mem_powerset hα hφ_mem _
  have hG_inj : ∀ {z₁ z₂ : ZFSet.{u}}, z₁ ∈ α.toZFSet → z₂ ∈ α.toZFSet →
      Gzf z₁ = Gzf z₂ → z₁ = z₂ := fun hz₁ hz₂ hEq ↦ by
    simp only [Gzf, rank_lt_of_mem_toZFSet hz₁, rank_lt_of_mem_toZFSet hz₂, ↓reduceDIte] at hEq
    rw [← toZFSet_rank_of_mem_toZFSet hz₁, add_left_cancel (congrArg Subtype.val (hg_inj hEq)),
      toZFSet_rank_of_mem_toZFSet hz₂]
  let kzf : ZFSet.{u} → ZFSet.{u} := fun z ↦ zfApp A invA (Gzf z)
  have hk_mem_sdiff : ∀ {z : ZFSet.{u}}, z ∈ α.toZFSet → kzf z ∈ A \ C := fun {z} hz ↦ by
    refine mem_sdiff.mpr ⟨zfApp_mem hiA_f (hG_mem hz), fun hkC ↦ ?_⟩
    let w := zfApp α.toZFSet fC (kzf z); have hw : w ∈ α.toZFSet := zfApp_mem hfC_f hkC
    have hw_lt : w.rank < α := rank_lt_of_mem_toZFSet hw
    let βw : Set.Iio (α + α) := ⟨w.rank, hw_lt.trans_le le_self_add⟩
    have hlt_eq : g βw = Gzf z := by
      dsimp only [g]; rw [transfiniteDiagSeq_lt_eq hα φ (β := βw) hw_lt,
        show βw.1.toZFSet = w from toZFSet_rank_of_mem_toZFSet hw]
      exact (congrArg (zfApp α.toZFSet.powerset fA) (zfApp_zfInv_cancel hfC hkC)).trans
        (zfInv_zfApp_cancel hfA (hG_mem hz))
    simp only [Gzf, rank_lt_of_mem_toZFSet hz, ↓reduceDIte] at hlt_eq
    have hidx : w.rank = α + z.rank := congrArg Subtype.val (hg_inj hlt_eq)
    exact not_lt_of_ge (le_self_add : α ≤ α + z.rank) (hidx ▸ hw_lt)
  have hk_inj : ∀ {z₁ z₂ : ZFSet.{u}}, z₁ ∈ α.toZFSet → z₂ ∈ α.toZFSet →
      kzf z₁ = kzf z₂ → z₁ = z₂ := fun hz₁ hz₂ hEq ↦
    hG_inj hz₁ hz₂ (zfApp_inj_of_isZFInjection hiA.isZFInjection (hG_mem hz₁) (hG_mem hz₂) hEq)
  let D : ZFSet.{u} := (A \ C).sep fun d ↦ ∃ z ∈ α.toZFSet, kzf z = d
  let kInv : ZFSet.{u} → ZFSet.{u} := fun d ↦ sUnion (α.toZFSet.sep fun z ↦ kzf z = d)
  have hkInv_spec : ∀ {d : ZFSet.{u}}, d ∈ D → kInv d ∈ α.toZFSet ∧ kzf (kInv d) = d :=
    fun hdD ↦ by
      obtain ⟨_, z, hz, rfl⟩ := mem_sep.mp hdD
      have hsep : (α.toZFSet.sep fun w ↦ kzf w = kzf z) = {z} := ext fun w ↦ by
        rw [mem_sep, mem_singleton]
        exact ⟨fun ⟨hw, hwEq⟩ ↦ hk_inj hw hz hwEq, fun h ↦ h.symm ▸ ⟨hz, rfl⟩⟩
      have hkEq : kInv (kzf z) = z := by simp only [kInv, hsep, sUnion_singleton]
      exact ⟨hkEq.symm ▸ hz, by rw [hkEq]⟩
  let codeCD := unionPackCode hα C (zfApp α.toZFSet fC) kInv
  have hcode_mem : ∀ {a : ZFSet.{u}}, a ∈ C ∪ D → codeCD a ∈ α.toZFSet :=
    unionPackCode_mem hα (fun _ hc ↦ zfApp_mem hfC_f hc) fun _ hd _ ↦ (hkInv_spec hd).1
  let fwd : ZFSet.{u} → ZFSet.{u} := fun a ↦ if a ∈ C ∪ D then kzf (codeCD a) else a
  have hfwd_mem : ∀ a ∈ A, fwd a ∈ A \ C := fun a haA ↦ by
    dsimp only [fwd]; split_ifs with haCD
    · exact hk_mem_sdiff (hcode_mem haCD)
    · exact mem_sdiff.mpr ⟨haA, fun haC ↦ haCD (mem_union.mpr (Or.inl haC))⟩
  have hfwd_D_iff : ∀ {a : ZFSet.{u}}, fwd a ∈ D ↔ a ∈ C ∪ D := fun {a} ↦
    ⟨fun hfD ↦ by
      by_contra hnCD; have hEq : fwd a = a := by simp only [fwd, hnCD, ↓reduceIte]
      exact hnCD (mem_union.mpr (Or.inr (hEq ▸ hfD))),
     fun haCD ↦ by
      simp only [fwd, haCD, ↓reduceIte]
      exact mem_sep.mpr ⟨hk_mem_sdiff (hcode_mem haCD), codeCD a, hcode_mem haCD, rfl⟩⟩
  have hfwd_inj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, fwd a₁ = fwd a₂ → a₁ = a₂ := fun a₁ _ a₂ _ hEq ↦ by
    by_cases h₁CD : a₁ ∈ C ∪ D
    · have h₂CD : a₂ ∈ C ∪ D := hfwd_D_iff.mp (hEq ▸ hfwd_D_iff.mpr h₁CD)
      simp only [fwd, h₁CD, h₂CD, ↓reduceIte] at hEq
      exact unionPackCode_inj hα (fun _ hc ↦ zfApp_mem hfC_f hc)
        (fun _ hc₁ _ hc₂ ↦ zfApp_inj_of_isZFInjection hfC.isZFInjection hc₁ hc₂)
        (fun _ hd _ ↦ (hkInv_spec hd).1)
        (fun _ hd₁ _ _ hd₂ _ heq ↦ by rw [← (hkInv_spec hd₁).2, ← (hkInv_spec hd₂).2, heq])
        h₁CD h₂CD (hk_inj (hcode_mem h₁CD) (hcode_mem h₂CD) hEq)
    · have h₂nCD : a₂ ∉ C ∪ D := fun h₂CD ↦ h₁CD (hfwd_D_iff.mp (hEq.symm ▸ hfwd_D_iff.mpr h₂CD))
      simpa only [fwd, h₁CD, h₂nCD, ↓reduceIte] using hEq
  exact CardEq.of_cardLE_antisymm (cardLE_of_injOn fwd hfwd_mem hfwd_inj)
    (CardLE.of_subset fun _ hx ↦ (mem_sdiff.mp hx).1)

/-- For any sets `A` and `B ⊆ A`, if `CardEq A α.toZFSet.powerset` and `CardLE B α.toZFSet` for an
infinite ordinal `Ordinal.omega0 ≤ α`, then `CardEq A (A \ B)`, proved constructively in
$\mathrm{ZF}$ without invoking Choice on `A` or `B`. -/
theorem cardEq_sdiff_of_cardEq_powerset_of_cardLE {A B : ZFSet.{u}} {α : Ordinal.{u}}
    (hα : Ordinal.omega0 ≤ α) (hB : B ⊆ A) (hA : CardEq A α.toZFSet.powerset)
    (hB_le : CardLE B α.toZFSet) : CardEq A (A \ B) := by
  obtain ⟨fA, hfA⟩ := cardEq_iff.mp hA; obtain ⟨fB, hfB⟩ := cardLE_iff.mp hB_le
  have hfB_f := (isZFInjection_iff.mp hfB).1; have hiA := zfInv_isZFBijection hfA
  have hsub_pow : α.toZFSet ⊆ α.toZFSet.powerset :=
    isTransitive_iff_subset_powerset.mp (isOrdinal_toZFSet α).isTransitive
  let A₀ : ZFSet.{u} := zfImg A (zfInv α.toZFSet.powerset A fA) α.toZFSet
  have hfA_A₀ : ∀ {x : ZFSet.{u}}, x ∈ A₀ → zfApp α.toZFSet.powerset fA x ∈ α.toZFSet :=
    fun hx ↦ by
      obtain ⟨_, z, hz, hzx⟩ := mem_zfImg_iff.mp hx
      rwa [← zfApp_eq_of_pair_mem (isZFBijection_iff.mp hiA).1 (hsub_pow hz) hzx,
        zfInv_zfApp_cancel hfA (hsub_pow hz)]
  let B' : ZFSet.{u} := B ∪ A₀
  have hB'_sub : B' ⊆ A := fun _ hx ↦ (mem_union.mp hx).elim (fun h ↦ hB h) fun h ↦ zfImg_subset h
  have hB'_le : CardLE B' α.toZFSet :=
    cardLE_of_injOn (unionPackCode hα B (zfApp α.toZFSet fB) (zfApp α.toZFSet.powerset fA))
      (fun _ hx ↦ unionPackCode_mem hα (fun _ hb ↦ zfApp_mem hfB_f hb)
        (fun _ ha _ ↦ hfA_A₀ ha) hx)
      (fun _ hx₁ _ hx₂ hEq ↦ unionPackCode_inj hα (fun _ hb ↦ zfApp_mem hfB_f hb)
        (fun _ hb₁ _ hb₂ ↦ zfApp_inj_of_isZFInjection hfB hb₁ hb₂) (fun _ ha _ ↦ hfA_A₀ ha)
        (fun _ ha₁ _ _ ha₂ _ ↦
          zfApp_inj_of_isZFInjection hfA.isZFInjection (zfImg_subset ha₁) (zfImg_subset ha₂))
        hx₁ hx₂ hEq)
  have hB'_eq : CardEq B' α.toZFSet := CardEq.of_cardLE_antisymm hB'_le
    ((zfImg_cardEq hiA hsub_pow).cardLE.trans (CardLE.of_subset fun _ hx ↦
      mem_union.mpr (Or.inr hx)))
  exact CardEq.of_cardLE_antisymm
    ((cardEq_sdiff_of_cardEq_powerset_of_cardEq hα hB'_sub hA hB'_eq).cardLE.trans
      (CardLE.of_subset fun _ ha ↦ let ⟨haA, hn⟩ := mem_sdiff.mp ha
        mem_sdiff.mpr ⟨haA, fun haB ↦ hn (mem_union.mpr (Or.inl haB))⟩))
    (CardLE.of_subset fun _ hx ↦ (mem_sdiff.mp hx).1)

/-- Von Neumann ordinal wrapper for complement absorption: if `α : ZFSet.{u}` is an infinite
ordinal, `B ⊆ A`, `CardEq A α.powerset`, and `CardLE B α`, then `CardEq A (A \ B)`. -/
theorem cardEq_sdiff_of_cardEq_powerset_of_isOrdinal {A B α : ZFSet.{u}}
    (hord : α.IsOrdinal) (hinf : IsInfiniteSet α) (hB : B ⊆ A)
    (hA : CardEq A α.powerset) (hB_le : CardLE B α) : CardEq A (A \ B) := by
  rw [← hord.toZFSet_rank_eq] at hA hB_le
  exact cardEq_sdiff_of_cardEq_powerset_of_cardLE
    ((IsOrdinal.omega0_le_rank_iff hord).mpr hinf) hB hA hB_le

/-! ### 6. Hartogs' Theorem on `ZFSet.{u}` -/

/-- **Hartogs' Theorem** on `ZFSet.{u}`: for every set `X : ZFSet.{u}`, there exists an ordinal
`γ : Ordinal.{u}` that admits no set-theoretic injection into `X` (`¬ CardLE γ.toZFSet X`). -/
theorem exists_ordinal_not_cardLE (X : ZFSet.{u}) :
    ∃ γ : Ordinal.{u}, ¬ CardLE γ.toZFSet X :=
  ⟨(Order.succ X.card).ord, fun hle_zf ↦ by
    obtain ⟨f, hf⟩ := cardLE_iff.mp hle_zf
    have hle := card_le_of_isZFInjection hf
    rw [Ordinal.card_toZFSet, Cardinal.card_ord] at hle
    exact not_lt_of_ge hle (Order.lt_succ X.card)⟩

/-- Class-sequence **Hartogs' Theorem** on `ZFSet.{u}`: no `s : Ordinal.{u} → ZFSet.{u}` valued in
`X` can be injective. -/
theorem not_exists_injective_ordinal_to_zfSet (X : ZFSet.{u}) :
    ¬ ∃ s : Ordinal.{u} → ZFSet.{u}, (∀ α, s α ∈ X) ∧ Function.Injective s := fun ⟨s, hm, hi⟩ ↦
  let ⟨_, hγ⟩ := exists_ordinal_not_cardLE X
  hγ (cardLE_of_injOn (fun z ↦ s z.rank) (fun _ _ ↦ hm _) fun _ hz₁ _ hz₂ hEq ↦ by
    rw [← toZFSet_rank_of_mem_toZFSet hz₁, hi hEq, toZFSet_rank_of_mem_toZFSet hz₂])

end Papers.arxiv_2312_01333
