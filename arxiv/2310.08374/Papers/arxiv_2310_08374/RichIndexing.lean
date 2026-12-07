module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Guffanti, "Rich doctrines and
   Henkin's Theorem", arXiv:2310.08374 (v2), https://arxiv.org/abs/2310.08374v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08374.ConstantColimitStructure
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Cardinal Indexing, Formula Enumeration, and Henkin Axioms for Section 3.2

This module formalizes the cardinal-indexed setup of Section 3.2 ("The construction of the
directed colimit `P⃗`") of Francesca Guffanti, "Rich doctrines and Henkin's Theorem"
(`arXiv:2310.08374v2`), lines 476–522.

Note on the cardinal choice: the paper sets `Λ = card(⨆_{X ∈ ob C} P(X))`, which is not
guaranteed to be infinite or regular (so the recursive choice of fresh witness indices `d^B_j < Λ`
and the fresh index `k ∈ Λ` in Section 3.4 require an infinite regular cardinal strictly above
`card(⨆_{X ∈ ob C} P(X))`). We take `richCard P := Order.succ (max ℵ₀ #(Σ X : P.C, P.fiber X))`,
which is an uncountable regular cardinal strictly dominating both `ℵ₀` and `#(Σ X : P.C, P.fiber X)`
while leaving all theorem statements unchanged.

## Main declarations

- `richCard`, `richCard_isRegular`, `aleph0_lt_richCard`, `mk_sigma_fiber_lt_richCard`,
  `mk_obj_lt_richCard`, `RichIdx`, `mk_richIdx`, `instInfiniteRichIdx`,
  `exists_strict_upper_bound_richIdx`, `exists_fresh_richIdx`: the regular index cardinal `Λ` and
  its well-ordered index type `RichIdx P`.
- `mk_constColimit_fiber_le`, `enumConstFiber`, `enumConstFiber_surjective`, `repList`,
  `repFormula`, `constColimFiberMk_rep`: surjective enumeration of every fiber `P̲(B)` by
  `RichIdx P` with chosen representatives `(φ^B_j, X̄^(B,j))`.
- `witnessIdx`, `witnessIdx_strictMono`, `lt_witnessIdx_of_mem`, `witnessIdx_not_mem`,
  `witnessIdx_injective`: well-founded recursive construction of the fresh witness indices `d^B_j`.
- `repListStar`, `henkinBaseFormula`, `henkinAxiom`, `henkinAxiom_eq_imp`: the extended constant
  list `X̄^(B,j)_⋆`, base Henkin implication `ψ^B_j`, closed Henkin axiom
  `[(ψ^B_j, X̄^(B,j)_⋆)] ∈ P̲(⊤)`, and equation `eq:comp_impl`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

/-! ### Regular infinite cardinal `richCard P` and ordinal index type `RichIdx P` -/

section IndexCardinal

/-- The uncountable regular cardinal `Λ := succ (max ℵ₀ #(Σ X : P.C, P.fiber X))` used to index
new constants and enumerate fibers of `constColimit P (RichIdx P)`. -/
def richCard (P : Doctrine.{u, v, w}) : Cardinal.{max u w} :=
  Order.succ (max Cardinal.aleph0 (Cardinal.mk (Σ X : P.C, P.fiber X)))

/-- `richCard P` is a regular cardinal. -/
theorem richCard_isRegular (P : Doctrine.{u, v, w}) : (richCard P).IsRegular :=
  Cardinal.isRegular_succ (le_max_left _ _)

/-- `richCard P` is strictly uncountable (`ℵ₀ < richCard P`). -/
theorem aleph0_lt_richCard (P : Doctrine.{u, v, w}) : Cardinal.aleph0 < richCard P :=
  (le_max_left _ _).trans_lt (Order.lt_succ _)

/-- The disjoint union of all fibers of `P` has cardinality strictly smaller than `richCard P`. -/
theorem mk_sigma_fiber_lt_richCard (P : Doctrine.{u, v, w}) :
    Cardinal.mk (Σ X : P.C, P.fiber X) < richCard P :=
  (le_max_right _ _).trans_lt (Order.lt_succ _)

/-- For a primary doctrine `P`, the object set `P.C` has lifted cardinality strictly smaller than
`richCard P`. -/
theorem mk_obj_lt_richCard (P : Doctrine.{u, v, w}) [P.IsPrimary] :
    Cardinal.lift.{w} (Cardinal.mk P.C) < richCard P := by
  have hinj : Function.Injective (fun x : ULift.{w} P.C ↦ (⟨x.down, P.top x.down⟩ :
      Σ X : P.C, P.fiber X)) := by
    intro x y h
    exact ULift.ext (congrArg Sigma.fst h)
  have hle : Cardinal.mk (ULift.{w} P.C) ≤ Cardinal.mk (Σ X : P.C, P.fiber X) :=
    Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_uLift] at hle
  exact hle.trans_lt (mk_sigma_fiber_lt_richCard P)

/-- Well-ordered index type of order type `(richCard P).ord`. -/
abbrev RichIdx (P : Doctrine.{u, v, w}) : Type (max u w) :=
  (richCard P).ord.ToType

/-- The cardinality of `RichIdx P` equals `richCard P`. -/
theorem mk_richIdx (P : Doctrine.{u, v, w}) : Cardinal.mk (RichIdx P) = richCard P :=
  (Cardinal.mk_toType (richCard P).ord).trans (Cardinal.card_ord (richCard P))

/-- `RichIdx P` is infinite. -/
instance instInfiniteRichIdx (P : Doctrine.{u, v, w}) : Infinite (RichIdx P) :=
  Cardinal.infinite_iff.mpr (by rw [mk_richIdx]; exact (aleph0_lt_richCard P).le)

/-- Any family of elements in `RichIdx P` indexed by a type of cardinality `< richCard P` admits a
strict upper bound in `RichIdx P`. -/
theorem exists_strict_upper_bound_richIdx (P : Doctrine.{u, v, w}) {α : Type (max u w)}
    (hα : Cardinal.mk α < richCard P) (f : α → RichIdx P) :
    ∃ d : RichIdx P, ∀ a, f a < d := by
  have hreg := richCard_isRegular P
  have hlt_cof :
      Cardinal.lift.{max u w} (Cardinal.mk α) < (Ordinal.lift.{max u w} (richCard P).ord).cof := by
    rw [Cardinal.lift_id, Ordinal.lift_id, hreg.cof_ord]
    exact hα
  have hsup : ⨆ a : α, (f a).toOrd.1 < (richCard P).ord := by
    have h := Ordinal.lift_iSup_lt_of_lt_cof hlt_cof (fun a ↦ (f a).toOrd.2)
    simpa only [Ordinal.lift_id] using h
  have hsucc : Order.succ (⨆ a : α, (f a).toOrd.1) < (richCard P).ord :=
    (Cardinal.isSuccLimit_ord hreg.aleph0_le).succ_lt hsup
  refine ⟨Ordinal.ToType.mk ⟨Order.succ (⨆ a : α, (f a).toOrd.1), hsucc⟩, fun a ↦ ?_⟩
  have hle : (f a).toOrd.1 ≤ ⨆ b : α, (f b).toOrd.1 :=
    Ordinal.le_iSup (fun b : α ↦ (f b).toOrd.1) a
  have hlt_ord : (f a).toOrd < ⟨Order.succ (⨆ b : α, (f b).toOrd.1), hsucc⟩ :=
    Subtype.mk_lt_mk.mpr (hle.trans_lt (Order.lt_succ _))
  simpa using Ordinal.ToType.mk.strictMono hlt_ord

/-- For every finite set `S` of indices in `RichIdx P`, there exists a fresh index `k ∉ S`. -/
theorem exists_fresh_richIdx (P : Doctrine.{u, v, w}) (S : Finset (RichIdx P)) :
    ∃ k : RichIdx P, k ∉ S :=
  Infinite.exists_notMem_finset S

end IndexCardinal

/-! ### Surjective enumeration of fibers of `constColimit P (RichIdx P)` -/

section FiberEnumeration

private lemma mk_constList_le_richCard (P : Doctrine.{u, v, w}) [P.IsPrimary] :
    Cardinal.mk (ConstList P (RichIdx P)) ≤ richCard P := by
  have hreg := richCard_isRegular P
  have hinj : Function.Injective (ConstList.entries (P := P) (Λ := RichIdx P)) := by
    intro l₁ l₂ h
    exact ConstList.ext h
  have hprod : Cardinal.mk (P.C × RichIdx P) ≤ richCard P := by
    rw [Cardinal.mk_prod, mk_richIdx]
    have h1 : Cardinal.lift.{u, max u w} (richCard P) = richCard P := Cardinal.lift_id' _
    have h2 : Cardinal.lift.{max u w, u} (Cardinal.mk P.C) =
        Cardinal.lift.{w, u} (Cardinal.mk P.C) := congrFun Cardinal.lift_umax _
    rw [h1, h2]
    have hmul : Cardinal.lift.{w, u} (Cardinal.mk P.C) * richCard P ≤
        richCard P * richCard P :=
      mul_le_mul' (mk_obj_lt_richCard P).le le_rfl
    exact hmul.trans_eq (Cardinal.mul_eq_self hreg.aleph0_le)
  have hlist : Cardinal.mk (List (P.C × RichIdx P)) ≤ richCard P :=
    (Cardinal.mk_list_le_max _).trans (max_le (aleph0_lt_richCard P).le hprod)
  exact (Cardinal.mk_le_of_injective hinj).trans hlist

/-- Every fiber of `constColimit P (RichIdx P)` has cardinality at most `richCard P`. -/
theorem mk_constColimit_fiber_le (P : Doctrine.{u, v, w}) [P.IsPrimary] (B : P.C) :
    Cardinal.mk ((constColimit P (RichIdx P)).fiber (constColimObj P (RichIdx P) B)) ≤
      richCard P := by
  have hreg := richCard_isRegular P
  let Dom := Σ l : ConstList P (RichIdx P), P.fiber (listProd P l.entries ⨯ B)
  have hsurj : Function.Surjective
      (fun p : Dom ↦ constColimFiberMk P (RichIdx P) p.1 p.2) := by
    intro α
    obtain ⟨l, φ, rfl⟩ := constColimFiberMk_surjective P (RichIdx P) α
    exact ⟨⟨l, φ⟩, rfl⟩
  have hinj : Function.Injective
      (fun p : Dom ↦ (p.1, (⟨listProd P p.1.entries ⨯ B, p.2⟩ : Σ X : P.C, P.fiber X))) := by
    rintro ⟨l₁, φ₁⟩ ⟨l₂, φ₂⟩ h
    have hl : l₁ = l₂ := congrArg Prod.fst h
    subst hl
    have hφ : (⟨listProd P l₁.entries ⨯ B, φ₁⟩ : Σ X : P.C, P.fiber X) =
        ⟨listProd P l₁.entries ⨯ B, φ₂⟩ := congrArg Prod.snd h
    exact Sigma.ext rfl (eq_of_heq (Sigma.mk.inj hφ).2 ▸ HEq.rfl)
  have hdom : Cardinal.mk Dom ≤ richCard P := by
    refine (Cardinal.mk_le_of_injective hinj).trans ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    have hmul : Cardinal.mk (ConstList P (RichIdx P)) * Cardinal.mk (Σ X : P.C, P.fiber X) ≤
        richCard P * richCard P :=
      mul_le_mul' (mk_constList_le_richCard P) (mk_sigma_fiber_lt_richCard P).le
    exact hmul.trans_eq (Cardinal.mul_eq_self hreg.aleph0_le)
  exact (Cardinal.mk_le_of_surjective hsurj).trans hdom

private lemma exists_surj_enumConstFiber (P : Doctrine.{u, v, w}) [P.IsPrimary] (B : P.C) :
    ∃ f : RichIdx P → (constColimit P (RichIdx P)).fiber (constColimObj P (RichIdx P) B),
      Function.Surjective f := by
  have hle : Cardinal.mk ((constColimit P (RichIdx P)).fiber (constColimObj P (RichIdx P) B)) ≤
      Cardinal.mk (RichIdx P) := by
    rw [mk_richIdx]
    exact mk_constColimit_fiber_le P B
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  let b₀ := (constColimit P (RichIdx P)).top (constColimObj P (RichIdx P) B)
  classical
  refine ⟨fun i ↦ if h : ∃ b, e b = i then Classical.choose h else b₀, fun b ↦ ?_⟩
  refine ⟨e b, ?_⟩
  have hex : ∃ b', e b' = e b := ⟨b, rfl⟩
  dsimp only
  simp only [hex, ↓reduceDIte]
  exact e.injective (Classical.choose_spec hex)

/-- Chosen surjective enumeration `RichIdx P → P̲(B)` of the fiber over `B` in
`constColimit P (RichIdx P)`. -/
def enumConstFiber (P : Doctrine.{u, v, w}) [P.IsPrimary] (B : P.C) :
    RichIdx P → (constColimit P (RichIdx P)).fiber (constColimObj P (RichIdx P) B) :=
  Classical.choose (exists_surj_enumConstFiber P B)

/-- `enumConstFiber P B` surjects onto `(constColimit P (RichIdx P)).fiber (constColimObj _ _ B)`.
-/
theorem enumConstFiber_surjective (P : Doctrine.{u, v, w}) [P.IsPrimary] (B : P.C) :
    Function.Surjective (enumConstFiber P B) :=
  Classical.choose_spec (exists_surj_enumConstFiber P B)

/-- Chosen representative constant list `X̄^(B,j)` for the `j`-th formula in `P̲(B)`. -/
def repList (P : Doctrine.{u, v, w}) [P.IsPrimary] (B : P.C) (j : RichIdx P) :
    ConstList P (RichIdx P) :=
  Classical.choose (constColimFiberMk_surjective P (RichIdx P) (enumConstFiber P B j))

/-- Chosen representative formula `φ^B_j ∈ P(∏ X_a^(B,j) × B)` for the `j`-th formula in `P̲(B)`.
-/
def repFormula (P : Doctrine.{u, v, w}) [P.IsPrimary] (B : P.C) (j : RichIdx P) :
    P.fiber (listProd P (repList P B j).entries ⨯ B) :=
  Classical.choose
    (Classical.choose_spec (constColimFiberMk_surjective P (RichIdx P) (enumConstFiber P B j)))

/-- The chosen representative `(repList P B j, repFormula P B j)` represents
`enumConstFiber P B j`. -/
theorem constColimFiberMk_rep (P : Doctrine.{u, v, w}) [P.IsPrimary] (B : P.C) (j : RichIdx P) :
    constColimFiberMk P (RichIdx P) (repList P B j) (repFormula P B j) = enumConstFiber P B j :=
  Classical.choose_spec
    (Classical.choose_spec (constColimFiberMk_surjective P (RichIdx P) (enumConstFiber P B j)))

end FiberEnumeration

/-! ### Well-founded recursion for fresh witness indices `witnessIdx P B j` (`d^B_j`) -/

section WitnessIndices

private lemma mk_Iio_richIdx_lt (P : Doctrine.{u, v, w}) (j : RichIdx P) :
    Cardinal.mk { h : RichIdx P // h < j } < richCard P := by
  let emb : { h : RichIdx P // h < j } → j.toOrd.1.ToType := fun h ↦
    Ordinal.ToType.mk ⟨h.1.toOrd.1, Subtype.mk_lt_mk.mp (Ordinal.ToType.mk.symm.strictMono h.2)⟩
  have hinj : Function.Injective emb := by
    intro a b hab
    apply Subtype.ext
    apply Ordinal.ToType.mk.symm.injective
    exact Subtype.ext (congrArg (fun x : { o // o < j.toOrd.1 } ↦ x.1)
      ((Ordinal.ToType.mk (o := j.toOrd.1)).injective hab))
  have hle : Cardinal.mk { h : RichIdx P // h < j } ≤ j.toOrd.1.card := by
    simpa only [Cardinal.mk_toType] using Cardinal.mk_le_of_injective hinj
  exact hle.trans_lt (Cardinal.lt_ord.mp j.toOrd.2)

private lemma mk_Iic_richIdx_lt (P : Doctrine.{u, v, w}) (j : RichIdx P) :
    Cardinal.mk { k : RichIdx P // k ≤ j } < richCard P := by
  have hreg := richCard_isRegular P
  have hsucc : Order.succ j.toOrd.1 < (richCard P).ord :=
    (Cardinal.isSuccLimit_ord hreg.aleph0_le).succ_lt j.toOrd.2
  let emb : { k : RichIdx P // k ≤ j } → (Order.succ j.toOrd.1).ToType := fun k ↦
    Ordinal.ToType.mk ⟨k.1.toOrd.1,
      (Subtype.mk_le_mk.mp (Ordinal.ToType.mk.symm.monotone k.2)).trans_lt (Order.lt_succ _)⟩
  have hinj : Function.Injective emb := by
    intro a b hab
    apply Subtype.ext
    apply Ordinal.ToType.mk.symm.injective
    exact Subtype.ext (congrArg (fun x : { o // o < Order.succ j.toOrd.1 } ↦ x.1)
      ((Ordinal.ToType.mk (o := Order.succ j.toOrd.1)).injective hab))
  have hle : Cardinal.mk { k : RichIdx P // k ≤ j } ≤ (Order.succ j.toOrd.1).card := by
    simpa only [Cardinal.mk_toType] using Cardinal.mk_le_of_injective hinj
  exact hle.trans_lt (Cardinal.lt_ord.mp hsucc)

private def witnessBoundPred (P : Doctrine.{u, v, w}) [P.IsPrimary] (B : P.C) (j : RichIdx P)
    (rec : ∀ h : RichIdx P, h < j → RichIdx P) : Set (RichIdx P) :=
  { d | (∀ h (hh : h < j), rec h hh < d) ∧
    (∀ k ≤ j, ∀ p ∈ (repList P B k).entries, p.2 < d) }

private lemma witnessBoundPred_nonempty (P : Doctrine.{u, v, w}) [P.IsPrimary] (B : P.C)
    (j : RichIdx P) (rec : ∀ h : RichIdx P, h < j → RichIdx P) :
    (witnessBoundPred P B j rec).Nonempty := by
  let α := { h : RichIdx P // h < j } ⊕ ({ k : RichIdx P // k ≤ j } × ULift.{max u w} ℕ)
  have hreg := richCard_isRegular P
  have hcard : Cardinal.mk α < richCard P := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_prod, Cardinal.lift_id,
      Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact Cardinal.add_lt_of_lt hreg.aleph0_le (mk_Iio_richIdx_lt P j)
      (Cardinal.mul_lt_of_lt hreg.aleph0_le (mk_Iic_richIdx_lt P j) (aleph0_lt_richCard P))
  let f : α → RichIdx P
    | Sum.inl ⟨h, hh⟩ => rec h hh
    | Sum.inr ⟨⟨k, _⟩, ⟨n⟩⟩ =>
        if hn : n < (repList P B k).entries.length then ((repList P B k).entries[n]'hn).2 else j
  obtain ⟨d, hd⟩ := exists_strict_upper_bound_richIdx P hcard f
  refine ⟨d, fun h hh ↦ hd (Sum.inl ⟨h, hh⟩), fun k hk p hp ↦ ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hp
  have hdn := hd (Sum.inr ⟨⟨k, hk⟩, ⟨n⟩⟩)
  simpa [f, hn] using hdn

/-- Well-founded recursive definition of the witness index `d^B_j : RichIdx P`: the least element
of `RichIdx P` strictly greater than `d^B_h` for all `h < j` and strictly greater than all
constant labels `x_a^(B,k)` occurring in `repList P B k` for all `k ≤ j`.
-/
def witnessIdx (P : Doctrine.{u, v, w}) [P.IsPrimary] (B : P.C) : RichIdx P → RichIdx P :=
  WellFounded.fix (wellFounded_lt (α := RichIdx P)) fun j rec ↦
    (wellFounded_lt (α := RichIdx P)).min (witnessBoundPred P B j rec)
      (witnessBoundPred_nonempty P B j rec)

private lemma witnessIdx_spec (P : Doctrine.{u, v, w}) [P.IsPrimary] (B : P.C) (j : RichIdx P) :
    (∀ h < j, witnessIdx P B h < witnessIdx P B j) ∧
      (∀ k ≤ j, ∀ p ∈ (repList P B k).entries, p.2 < witnessIdx P B j) := by
  have hmem := (wellFounded_lt (α := RichIdx P)).min_mem
    (witnessBoundPred P B j (fun h _ ↦ witnessIdx P B h))
    (witnessBoundPred_nonempty P B j (fun h _ ↦ witnessIdx P B h))
  have hfix : witnessIdx P B j =
      (wellFounded_lt (α := RichIdx P)).min
        (witnessBoundPred P B j (fun h _ ↦ witnessIdx P B h))
        (witnessBoundPred_nonempty P B j (fun h _ ↦ witnessIdx P B h)) :=
    WellFounded.fix_eq (wellFounded_lt (α := RichIdx P)) _ j
  rw [← hfix] at hmem
  exact hmem

/-- `witnessIdx P B` is strictly monotone in the formula index `j : RichIdx P`. -/
theorem witnessIdx_strictMono (P : Doctrine.{u, v, w}) [P.IsPrimary] (B : P.C) :
    StrictMono (witnessIdx P B) :=
  fun _ _ h ↦ (witnessIdx_spec P B _).1 _ h

/-- Every constant index occurring in `repList P B k` for `k ≤ j` is strictly below
`witnessIdx P B j`. -/
theorem lt_witnessIdx_of_mem (P : Doctrine.{u, v, w}) [P.IsPrimary] {B : P.C} {k j : RichIdx P}
    (hk : k ≤ j) {p : P.C × RichIdx P} (hp : p ∈ (repList P B k).entries) :
    p.2 < witnessIdx P B j :=
  (witnessIdx_spec P B j).2 k hk p hp

/-- The fresh witness constant `(B, witnessIdx P B j)` does not occur in `repList P B j`. -/
theorem witnessIdx_not_mem (P : Doctrine.{u, v, w}) [P.IsPrimary] (B : P.C) (j : RichIdx P) :
    (B, witnessIdx P B j) ∉ (repList P B j).entries := fun hmem ↦
  lt_irrefl _ (lt_witnessIdx_of_mem P le_rfl hmem)

/-- `witnessIdx P B` is injective. -/
theorem witnessIdx_injective (P : Doctrine.{u, v, w}) [P.IsPrimary] (B : P.C) :
    Function.Injective (witnessIdx P B) :=
  (witnessIdx_strictMono P B).injective

end WitnessIndices

/-! ### Henkin witness formulas and axioms (`eq:comp_impl`, lines 513–522) -/

section HenkinAxioms

/-- The extended constant list `X̄^(B,j)_⋆` obtained by adjoining `(B, d^B_j)` to `repList P B j`.
-/
def repListStar (P : Doctrine.{u, v, w}) [P.IsPrimary] (B : P.C) (j : RichIdx P) :
    ConstList P (RichIdx P) :=
  ConstList.cons (B, witnessIdx P B j) (repList P B j) (witnessIdx_not_mem P B j)

/-- The base Henkin implication `ψ^B_j := P(pr₁)(∃^B_{∏ X_a} φ^B_j) → φ^B_j` in
`P(∏ X_a^(B,j) × B)`. -/
def henkinBaseFormula (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.IsExistential]
    (B : P.C) (j : RichIdx P) : P.fiber (listProd P (repList P B j).entries ⨯ B) :=
  P.imp (listProd P (repList P B j).entries ⨯ B)
    (P.reindex prod.fst (P.existsQuant (listProd P (repList P B j).entries) B (repFormula P B j)))
    (repFormula P B j)

/-- The closed Henkin axiom `[(ψ^B_j, X̄^(B,j)_⋆)] ∈ P̲(⊤)`. -/
def henkinAxiom (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.IsExistential]
    (B : P.C) (j : RichIdx P) :
    (constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C) :=
  (constColimit P (RichIdx P)).reindex (constColimTerminalIso P (RichIdx P)).hom
    (constColimFiberMk P (RichIdx P) (repListStar P B j)
      (P.reindex
        (prod.fst :
          (listProd P (repList P B j).entries ⨯ B) ⨯ ⊤_ P.C ⟶
            listProd P (repList P B j).entries ⨯ B)
        (henkinBaseFormula P B j)))

/-- In `P̲(⊤)`, the Henkin axiom `henkinAxiom P B j` equals
`∃̲^B_⊤ (enumConstFiber P B j) → P̲(c^B_j)(enumConstFiber P B j)` where `c^B_j` is the fresh
witness constant labeled by `witnessIdx P B j`. -/
theorem henkinAxiom_eq_imp (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.IsExistential]
    (B : P.C) (j : RichIdx P) :
    henkinAxiom P B j =
      (constColimit P (RichIdx P)).imp (⊤_ (constColimit P (RichIdx P)).C)
        ((constColimit P (RichIdx P)).existsQuant (⊤_ (constColimit P (RichIdx P)).C)
          (constColimObj P (RichIdx P) B)
          ((constColimit P (RichIdx P)).reindex prod.snd (enumConstFiber P B j)))
        ((constColimit P (RichIdx P)).reindex
          (constColimitConst P (RichIdx P) B (witnessIdx P B j))
          (enumConstFiber P B j)) := by
  dsimp only [henkinAxiom, repListStar, henkinBaseFormula]
  rw [constColimit_comp_impl_eq P (RichIdx P) (repList P B j) B (witnessIdx P B j)
    (witnessIdx_not_mem P B j) (repFormula P B j), constColimFiberMk_rep]

end HenkinAxioms

end Papers.arxiv_2310_08374
