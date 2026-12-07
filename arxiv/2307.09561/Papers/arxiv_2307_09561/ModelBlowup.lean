module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ineke van der Berg, Andrea De Domenico,
   Giuseppe Greco, Krishna B. Manoorkar, Alessandra Palmigiano, Mattia Panettiere,
   "Non-distributive description logic", arXiv:2307.09561 (v3), https://arxiv.org/abs/2307.09561v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09561.Termination
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Exponential Model-Size Lower Bound for Consistent $\mathrm{LE}$-$\mathcal{ALC}$ ABoxes

Constructs a family `expModelABox k` (`k : ℕ`) of consistent $\mathrm{LE}$-$\mathcal{ALC}$ ABoxes
of quadratic syntactic size `(expModelABox k).size ≤ 6 * k ^ 2 + 14 * k + 2` over two necessity
roles (`RBox = Bool`) such that *every* satisfying $\mathrm{LE}$-$\mathcal{ALC}$ interpretation `M`
(whether distributive or non-distributive) has at least `2 ^ k` distinct objects. Consequently, no
polynomial in `A.size` can upper-bound the minimum model cardinality of consistent
$\mathrm{LE}$-$\mathcal{ALC}$ ABoxes.

## Main declarations

- `ModelBlowupAtom`, `allBox`, `branchForce`, `badLeafAux`, `badLeaf`, `badTree`, `expModelABox`:
  syntax of the quadratic-size binary branching ABox family over `RBox = Bool`.
- `expModelABox_size_le`: quadratic upper bound `(expModelABox k).size ≤ 6 * k ^ 2 + 14 * k + 2`.
- `isConsistentABox_expModelABox`: consistency of `expModelABox k` for every `k : ℕ`, witnessed via
  a shift-register enriched formal context on `Fin k → Bool`.
- `expModelABox_model_injection`, `expModelABox_card_ge`: in every model `M` of `expModelABox k`,
  `M.Obj` admits an injection from `Fin k → Bool` (hence has cardinality at least `2 ^ k` whenever
  finite).
- `consistent_abox_no_polynomial_model_bound`: for every `C, d : ℕ`, there exists `k : ℕ` such that
  `expModelABox k` is consistent and every finite-object model `M` of `expModelABox k` satisfies
  `C * (expModelABox k).size ^ d < Fintype.card M.Obj`.

## Source correspondence

- `samplepaper.tex` (`arXiv:2307.09561v3`), Section 4.2 Finite Model
  Property Corollary (lines 1093–1098) and Definition 4 (lines 900–902).

## Formalization Notes

- Refutes the polynomial-in-$size(\mathcal{A})$ model-size bound claimed in the Finite Model
  Property Corollary (`samplepaper.tex`, lines 1093–1095): `expModelABox k` is consistent and has
  syntactic size $O(k^2)$, whereas *every* model of `expModelABox k` requires at least $2^k$
  distinct objects. See `README.md#formalization-notes` for details.
-/

namespace Papers.arxiv_2307_09561

open Order NonClassical

public section

section ModelBlowup

/-- Atomic concept alphabet `Unit ⊕ (Fin k ⊕ Fin k)` for `expModelABox k`, consisting of one base
atom `.inl ()` together with complementary bit-atoms `.inr (.inl m)` and `.inr (.inr m)` for each
bit position `m : Fin k`. -/
abbrev ModelBlowupAtom (k : ℕ) : Type :=
  Unit ⊕ (Fin k ⊕ Fin k)

/-- Shared binary necessity-conjunction tower: `allBox 0 C = C` and
`allBox (n + 1) C = ([true] allBox n C) ∧ ([false] allBox n C)`. -/
@[expose] def allBox {k : ℕ} : ℕ → LEConcept Bool Empty (ModelBlowupAtom k) →
    LEConcept Bool Empty (ModelBlowupAtom k)
  | 0, C => C
  | n + 1, C => (LEConcept.box true (allBox n C)).and (LEConcept.box false (allBox n C))

@[simp] theorem allBox_zero {k : ℕ} (C : LEConcept Bool Empty (ModelBlowupAtom k)) :
    allBox 0 C = C := rfl

@[simp] theorem allBox_succ {k : ℕ} (n : ℕ) (C : LEConcept Bool Empty (ModelBlowupAtom k)) :
    allBox (n + 1) C = (LEConcept.box true (allBox n C)).and (LEConcept.box false (allBox n C)) :=
  rfl

private lemma allBox_subformulas_card_le {k : ℕ} :
    ∀ (n : ℕ) (C : LEConcept Bool Empty (ModelBlowupAtom k)),
      (allBox n C).subformulas.card ≤ 3 * n + C.subformulas.card
  | 0, C => by simp
  | n + 1, C => by
    let D := allBox n C
    have hsub : (allBox (n + 1) C).subformulas =
        insert (allBox (n + 1) C)
          (insert (LEConcept.box true D) (insert (LEConcept.box false D) D.subformulas)) := by
      ext E
      simp only [allBox_succ, LEConcept.mem_subformulas_and, LEConcept.mem_subformulas_box,
        Finset.mem_insert]
      tauto
    rw [hsub]
    have c1 := Finset.card_insert_le (allBox (n + 1) C)
      (insert (LEConcept.box true D) (insert (LEConcept.box false D) D.subformulas))
    have c2 := Finset.card_insert_le (LEConcept.box true D)
      (insert (LEConcept.box false D) D.subformulas)
    have c3 := Finset.card_insert_le (LEConcept.box false D) D.subformulas
    have ih : D.subformulas.card ≤ 3 * n + C.subformulas.card := allBox_subformulas_card_le n C
    omega

/-- Branching constraint at depth `m : Fin k`: along every binary role path of length `m`, the
`true`-step forces `.inr (.inl m)` after `k - 1 - m` further steps and the `false`-step forces
`.inr (.inr m)` after `k - 1 - m` further steps. -/
@[expose] def branchForce (k : ℕ) (m : Fin k) : LEConcept Bool Empty (ModelBlowupAtom k) :=
  allBox m.val
    ((LEConcept.box true (allBox (k - 1 - m.val) (.atom (.inr (.inl m))))).and
      (LEConcept.box false (allBox (k - 1 - m.val) (.atom (.inr (.inr m))))))

private lemma branchForce_size_le (k : ℕ) (m : Fin k) :
    (branchForce k m).size ≤ 6 * k + 6 := by
  let L : LEConcept Bool Empty (ModelBlowupAtom k) :=
    allBox (k - 1 - m.val) (.atom (.inr (.inl m)))
  let R : LEConcept Bool Empty (ModelBlowupAtom k) :=
    allBox (k - 1 - m.val) (.atom (.inr (.inr m)))
  let core : LEConcept Bool Empty (ModelBlowupAtom k) :=
    (LEConcept.box true L).and (LEConcept.box false R)
  have hatom_card (a : ModelBlowupAtom k) :
      (LEConcept.atom a : LEConcept Bool Empty (ModelBlowupAtom k)).subformulas.card = 1 :=
    LEConcept.size_atom a
  have hL : L.subformulas.card ≤ 3 * (k - 1 - m.val) + 1 := by
    have h := allBox_subformulas_card_le (k - 1 - m.val) (.atom (.inr (.inl m)))
    rw [hatom_card] at h
    exact h
  have hR : R.subformulas.card ≤ 3 * (k - 1 - m.val) + 1 := by
    have h := allBox_subformulas_card_le (k - 1 - m.val) (.atom (.inr (.inr m)))
    rw [hatom_card] at h
    exact h
  have hcore_eq : core.subformulas =
      insert core (insert (LEConcept.box true L)
        (insert (LEConcept.box false R) (L.subformulas ∪ R.subformulas))) := by
    ext E
    simp only [core, LEConcept.mem_subformulas_and, LEConcept.mem_subformulas_box,
      Finset.mem_insert, Finset.mem_union]
    tauto
  have hc1 := Finset.card_insert_le core
    (insert (LEConcept.box true L) (insert (LEConcept.box false R) (L.subformulas ∪ R.subformulas)))
  have hc2 := Finset.card_insert_le (LEConcept.box true L)
    (insert (LEConcept.box false R) (L.subformulas ∪ R.subformulas))
  have hc3 := Finset.card_insert_le (LEConcept.box false R) (L.subformulas ∪ R.subformulas)
  have hc4 := Finset.card_union_le L.subformulas R.subformulas
  have hbf : (branchForce k m).subformulas.card ≤ 3 * m.val + core.subformulas.card :=
    allBox_subformulas_card_le m.val core
  have hm : m.val < k := m.isLt
  rw [LEConcept.size_def]
  rw [hcore_eq] at hbf
  omega

/-- Disjunction of bit-clash conjunctions `(P_m ∧ Q_m)` across `m : Fin k` over base atom
`.inl ()`. -/
@[expose] def badLeafAux (k : ℕ) : List (Fin k) → LEConcept Bool Empty (ModelBlowupAtom k)
  | [] => .atom (.inl ())
  | m :: ms =>
    ((LEConcept.atom (.inr (.inl m))).and (.atom (.inr (.inr m)))).or (badLeafAux k ms)

/-- Leaf concept `badLeaf k` whose extent cannot contain two distinct bit-vectors at once. -/
@[expose] def badLeaf (k : ℕ) : LEConcept Bool Empty (ModelBlowupAtom k) :=
  badLeafAux k (List.finRange k)

private lemma badLeafAux_subformulas_card_le (k : ℕ) :
    ∀ ms : List (Fin k), (badLeafAux k ms).subformulas.card ≤ 4 * ms.length + 1
  | [] => by simp [badLeafAux, ← LEConcept.size_def]
  | m :: ms => by
    let pair : LEConcept Bool Empty (ModelBlowupAtom k) :=
      (LEConcept.atom (.inr (.inl m))).and (.atom (.inr (.inr m)))
    let rest := badLeafAux k ms
    have heq : (badLeafAux k (m :: ms)).subformulas =
        insert (pair.or rest) (insert pair
          (insert (.atom (.inr (.inl m))) (insert (.atom (.inr (.inr m))) rest.subformulas))) := by
      ext E
      simp only [badLeafAux, pair, rest, LEConcept.mem_subformulas_or,
        LEConcept.mem_subformulas_and, LEConcept.mem_subformulas_atom, Finset.mem_insert]
      tauto
    rw [heq]
    have h1 := Finset.card_insert_le (pair.or rest)
      (insert pair (insert (.atom (.inr (.inl m)))
        (insert (.atom (.inr (.inr m))) rest.subformulas)))
    have h2 := Finset.card_insert_le pair
      (insert (.atom (.inr (.inl m))) (insert (.atom (.inr (.inr m))) rest.subformulas))
    have h3 := Finset.card_insert_le (.atom (.inr (.inl m)))
      (insert (.atom (.inr (.inr m))) rest.subformulas)
    have h4 := Finset.card_insert_le (.atom (.inr (.inr m))) rest.subformulas
    have ih : rest.subformulas.card ≤ 4 * ms.length + 1 := badLeafAux_subformulas_card_le k ms
    simp only [List.length_cons]
    omega

/-- Shared binary necessity-disjunction tower rooted at `badLeaf k`:
`badTree k 0 = badLeaf k` and `badTree k (n + 1) = ([true] badTree k n) ∨ ([false] badTree k n)`. -/
@[expose] def badTree (k : ℕ) : ℕ → LEConcept Bool Empty (ModelBlowupAtom k)
  | 0 => badLeaf k
  | n + 1 => (LEConcept.box true (badTree k n)).or (LEConcept.box false (badTree k n))

@[simp] theorem badTree_zero (k : ℕ) : badTree k 0 = badLeaf k := rfl

@[simp] theorem badTree_succ (k n : ℕ) :
    badTree k (n + 1) = (LEConcept.box true (badTree k n)).or (LEConcept.box false (badTree k n)) :=
  rfl

private lemma badTree_subformulas_card_le (k : ℕ) :
    ∀ n : ℕ, (badTree k n).subformulas.card ≤ 3 * n + 4 * k + 1
  | 0 => by
    have h := badLeafAux_subformulas_card_le k (List.finRange k)
    simpa [badTree, badLeaf, List.length_finRange] using h
  | n + 1 => by
    let D := badTree k n
    have heq : (badTree k (n + 1)).subformulas =
        insert (badTree k (n + 1))
          (insert (LEConcept.box true D) (insert (LEConcept.box false D) D.subformulas)) := by
      ext E
      simp only [badTree_succ, LEConcept.mem_subformulas_or, LEConcept.mem_subformulas_box,
        Finset.mem_insert]
      tauto
    rw [heq]
    have h1 := Finset.card_insert_le (badTree k (n + 1))
      (insert (LEConcept.box true D) (insert (LEConcept.box false D) D.subformulas))
    have h2 := Finset.card_insert_le (LEConcept.box true D)
      (insert (LEConcept.box false D) D.subformulas)
    have h3 := Finset.card_insert_le (LEConcept.box false D) D.subformulas
    have ih : D.subformulas.card ≤ 3 * n + 4 * k + 1 := badTree_subformulas_card_le k n
    omega

/-- Consistent $\mathrm{LE}$-$\mathcal{ALC}$ ABox family of quadratic size whose models all require
at least `2 ^ k` distinct objects. -/
def expModelABox (k : ℕ) : LEABox Unit Unit Bool Empty (ModelBlowupAtom k) :=
  insert (.neg (.objMem () (badTree k k)))
    ((Finset.univ : Finset (Fin k)).image fun m ↦ .pos (.objMem () (branchForce k m)))

private lemma sum_posSet_le_aux (k : ℕ) :
    ∀ s : Finset (Fin k),
      ((s.image fun m ↦
        (LEAssertion.pos (.objMem () (branchForce k m)) :
          LEAssertion Unit Unit Bool Empty (ModelBlowupAtom k))).sum LEAssertion.size) ≤
      s.card * (6 * k + 7) := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m s hms ih =>
    let f : Fin k → LEAssertion Unit Unit Bool Empty (ModelBlowupAtom k) :=
      fun m' ↦ .pos (.objMem () (branchForce k m'))
    change ((insert m s).image f).sum LEAssertion.size ≤ (insert m s).card * (6 * k + 7)
    change (s.image f).sum LEAssertion.size ≤ s.card * (6 * k + 7) at ih
    rw [Finset.image_insert, Finset.card_insert_of_notMem hms]
    by_cases hmem : f m ∈ s.image f
    · rw [Finset.insert_eq_of_mem hmem]
      exact ih.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · rw [Finset.sum_insert hmem]
      have hfm : (f m).size ≤ 6 * k + 7 := by
        have hb := branchForce_size_le k m
        change 1 + (branchForce k m).size ≤ 6 * k + 7
        omega
      have hmul : (s.card + 1) * (6 * k + 7) = (6 * k + 7) + s.card * (6 * k + 7) := by ring
      rw [hmul]
      exact Nat.add_le_add hfm ih

/-- Quadratic upper bound `(expModelABox k).size ≤ 6 * k ^ 2 + 14 * k + 2` on the syntactic size of
`expModelABox k`. -/
theorem expModelABox_size_le (k : ℕ) :
    (expModelABox k).size ≤ 6 * k ^ 2 + 14 * k + 2 := by
  let posSet : LEABox Unit Unit Bool Empty (ModelBlowupAtom k) :=
    (Finset.univ : Finset (Fin k)).image fun m ↦ .pos (.objMem () (branchForce k m))
  let negAss : LEAssertion Unit Unit Bool Empty (ModelBlowupAtom k) :=
    .neg (.objMem () (badTree k k))
  have hins : (expModelABox k).size ≤ negAss.size + posSet.size := by
    rw [expModelABox, LEABox.size_def, LEABox.size_def]
    by_cases hmem : negAss ∈ posSet
    · rw [Finset.insert_eq_of_mem hmem]
      exact Nat.le_add_left _ _
    · rw [Finset.sum_insert hmem]
  have hneg : negAss.size ≤ 7 * k + 2 := by
    have hbt := badTree_subformulas_card_le k k
    simp only [negAss, LEAssertion.size_neg, LEAssertion.size_pos_objMem, LEConcept.size_def]
    omega
  have hpos : posSet.size ≤ k * (6 * k + 7) := by
    have h := sum_posSet_le_aux k Finset.univ
    simpa [posSet, LEABox.size_def] using h
  have hmul : k * (6 * k + 7) = 6 * k ^ 2 + 7 * k := by ring
  omega

/-! ### Consistency via a shift-register enriched formal context on `Fin k → Bool` -/

private def shiftVec {k : ℕ} (b : Bool) (u : Fin k → Bool) : Fin k → Bool :=
  fun i ↦ if h : i.val + 1 < k then u ⟨i.val + 1, h⟩ else b

private lemma upperPolar_ne_eq_compl {α : Type*} (s : Set α) :
    upperPolar (· ≠ · : α → α → Prop) s = sᶜ := by
  ext x
  rw [mem_upperPolar_iff_forall, Set.mem_compl_iff]
  exact ⟨fun h hx ↦ h x hx rfl, fun hx y hy hxy ↦ hx (hxy ▸ hy)⟩

private lemma lowerPolar_ne_eq_compl {α : Type*} (s : Set α) :
    lowerPolar (· ≠ · : α → α → Prop) s = sᶜ := by
  ext x
  rw [mem_lowerPolar_iff_forall, Set.mem_compl_iff]
  exact ⟨fun h hx ↦ h x hx rfl, fun hx y hy hxy ↦ hx (hxy.symm ▸ hy)⟩

private def boolSetConcept {k : ℕ} (s : Set (Fin k → Bool)) :
    Concept (Fin k → Bool) (Fin k → Bool) (· ≠ ·) where
  extent := s
  intent := sᶜ
  upperPolar_extent := upperPolar_ne_eq_compl s
  lowerPolar_intent := by rw [lowerPolar_ne_eq_compl, compl_compl]

private lemma isExtent_ne_all {k : ℕ} (s : Set (Fin k → Bool)) :
    Order.IsExtent (· ≠ · : (Fin k → Bool) → (Fin k → Bool) → Prop) s :=
  Concept.isExtent_iff_exists_concept.2 ⟨boolSetConcept s, rfl⟩

private lemma isIntent_ne_all {k : ℕ} (s : Set (Fin k → Bool)) :
    Order.IsIntent (· ≠ · : (Fin k → Bool) → (Fin k → Bool) → Prop) s :=
  Concept.isIntent_iff_exists_concept.2 ⟨boolSetConcept sᶜ, compl_compl s⟩

private abbrev shiftFrame (k : ℕ) :
    EnrichedConceptFrame (Fin k → Bool) (Fin k → Bool) Bool Empty where
  I u v := u ≠ v
  rBox b u v := shiftVec b u ≠ v
  rDia r := Empty.elim r
  compatBox _ := ⟨fun _ ↦ isExtent_ne_all _, fun _ ↦ isIntent_ne_all _⟩
  compatDia r := Empty.elim r

private lemma shiftFrame_intent_eq_compl {k : ℕ} (c : (shiftFrame k).ComplexAlgebra) :
    c.intent = c.extentᶜ := by
  rw [← c.upperPolar_extent]
  exact upperPolar_ne_eq_compl c.extent

private lemma shiftFrame_box_extent {k : ℕ} (b : Bool)
    (c : (shiftFrame k).ComplexAlgebra) :
    ((shiftFrame k).box b c).extent = {u | shiftVec b u ∈ c.extent} := by
  ext u
  rw [EnrichedConceptFrame.box_extent, shiftFrame_intent_eq_compl c, mem_lowerPolar_iff_forall]
  simp only [shiftFrame, Set.mem_compl_iff, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ by_contra fun hn ↦ h (shiftVec b u) hn rfl,
    fun hu v hv heq ↦ hv (heq ▸ hu)⟩

private lemma shiftFrame_or_extent {k : ℕ}
    (c₁ c₂ : (shiftFrame k).ComplexAlgebra) :
    (c₁ ⊔ c₂).extent = c₁.extent ∪ c₂.extent := by
  ext u
  rw [← (c₁ ⊔ c₂).lowerPolar_intent, Concept.intent_sup, shiftFrame_intent_eq_compl c₁,
    shiftFrame_intent_eq_compl c₂, mem_lowerPolar_iff_forall]
  simp only [shiftFrame, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
  exact ⟨fun h ↦ by_contra fun hn ↦ h u ⟨fun h1 ↦ hn (.inl h1), fun h2 ↦ hn (.inr h2)⟩ rfl,
    fun hu v ⟨hv1, hv2⟩ heq ↦ hu.elim (fun h1 ↦ hv1 (heq ▸ h1)) (fun h2 ↦ hv2 (heq ▸ h2))⟩

private def shiftConceptVal (k : ℕ) : ModelBlowupAtom k → (shiftFrame k).ComplexAlgebra
  | .inl () => boolSetConcept ∅
  | .inr (.inl m) => boolSetConcept {u | u m = true}
  | .inr (.inr m) => boolSetConcept {u | u m = false}

private abbrev shiftModel (k : ℕ) :
    LEInterpretation Unit Unit Bool Empty (ModelBlowupAtom k) where
  Obj := Fin k → Bool
  Feat := Fin k → Bool
  frame := shiftFrame k
  objVal _ := fun _ ↦ false
  featVal _ := fun _ ↦ false
  conceptVal := shiftConceptVal k

private lemma eval_or_shiftModel_extent {k : ℕ}
    (C₁ C₂ : LEConcept Bool Empty (ModelBlowupAtom k)) :
    ((C₁.or C₂).eval (shiftModel k)).extent =
      (C₁.eval (shiftModel k)).extent ∪ (C₂.eval (shiftModel k)).extent :=
  shiftFrame_or_extent (C₁.eval (shiftModel k)) (C₂.eval (shiftModel k))

private lemma eval_box_shiftModel_extent {k : ℕ} (b : Bool)
    (C : LEConcept Bool Empty (ModelBlowupAtom k)) :
    ((LEConcept.box b C).eval (shiftModel k)).extent =
      {u | shiftVec b u ∈ (C.eval (shiftModel k)).extent} :=
  shiftFrame_box_extent b (C.eval (shiftModel k))

private lemma eval_badLeafAux_shiftModel (k : ℕ) :
    ∀ ms : List (Fin k), ((badLeafAux k ms).eval (shiftModel k)).extent = ∅
  | [] => rfl
  | m :: ms => by
    rw [badLeafAux, eval_or_shiftModel_extent, eval_badLeafAux_shiftModel k ms, Set.union_empty,
      LEConcept.eval_and, Concept.extent_inf]
    ext u
    change (u m = true ∧ u m = false) ↔ False
    cases u m <;> simp

private lemma eval_badTree_shiftModel (k : ℕ) :
    ∀ n : ℕ, ((badTree k n).eval (shiftModel k)).extent = ∅
  | 0 => eval_badLeafAux_shiftModel k (List.finRange k)
  | n + 1 => by
    rw [badTree_succ, eval_or_shiftModel_extent, eval_box_shiftModel_extent,
      eval_box_shiftModel_extent, eval_badTree_shiftModel k n]
    ext u
    exact ⟨fun h ↦ h.elim id id, False.elim⟩

private def iterShift {k : ℕ} : List Bool → (Fin k → Bool) → (Fin k → Bool)
  | [], u => u
  | b :: bs, u => iterShift bs (shiftVec b u)

private lemma mem_eval_allBox_shiftModel {k : ℕ} :
    ∀ (n : ℕ) (C : LEConcept Bool Empty (ModelBlowupAtom k)) (u : Fin k → Bool),
      u ∈ ((allBox n C).eval (shiftModel k)).extent ↔
        ∀ w : List Bool, w.length = n → iterShift w u ∈ (C.eval (shiftModel k)).extent
  | 0, C, u => by
    simp only [allBox_zero, List.length_eq_zero_iff, forall_eq, iterShift]
  | n + 1, C, u => by
    rw [allBox_succ, LEConcept.eval_and, Concept.extent_inf,
      eval_box_shiftModel_extent, eval_box_shiftModel_extent]
    change (shiftVec true u ∈ ((allBox n C).eval (shiftModel k)).extent ∧
      shiftVec false u ∈ ((allBox n C).eval (shiftModel k)).extent) ↔ _
    rw [mem_eval_allBox_shiftModel n C (shiftVec true u),
      mem_eval_allBox_shiftModel n C (shiftVec false u)]
    constructor
    · rintro ⟨ht, hf⟩ w hw
      rcases w with _ | ⟨b, bs⟩
      · simp at hw
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
      cases b
      · exact hf bs hw
      · exact ht bs hw
    · intro h
      exact ⟨fun bs hbs ↦ h (true :: bs) (by simp [hbs]),
        fun bs hbs ↦ h (false :: bs) (by simp [hbs])⟩

private lemma shiftVec_apply_lt {k : ℕ} (b : Bool) (u : Fin k → Bool) (i : ℕ)
    (hi : i + 1 < k) :
    shiftVec b u ⟨i, by omega⟩ = u ⟨i + 1, hi⟩ := by
  simp [shiftVec, hi]

private lemma shiftVec_apply_last {k : ℕ} (b : Bool) (u : Fin k → Bool) (hk : 0 < k) :
    shiftVec b u ⟨k - 1, by omega⟩ = b := by
  have hnot : ¬ (k - 1) + 1 < k := by omega
  simp [shiftVec, hnot]

private lemma iterShift_coord {k : ℕ} :
    ∀ (w : List Bool) (u : Fin k → Bool) (i : ℕ) (hik : i + w.length < k),
      iterShift w u ⟨i, by omega⟩ = u ⟨i + w.length, hik⟩
  | [], u, i, hik => by simp [iterShift]
  | b :: bs, u, i, hik => by
    simp only [List.length_cons] at hik
    simp only [iterShift]
    rw [iterShift_coord bs (shiftVec b u) i (by omega),
      shiftVec_apply_lt b u (i + bs.length) (by omega)]
    exact congrArg u (Fin.ext (by dsimp only [List.length_cons]; omega))

/-- Every `expModelABox k` is consistent (`IsConsistentABox (expModelABox k)`). -/
theorem isConsistentABox_expModelABox (k : ℕ) :
    IsConsistentABox (expModelABox k) := by
  refine ⟨shiftModel k, ?_⟩
  intro φ hφ
  simp only [expModelABox, Finset.mem_insert, Finset.mem_image] at hφ
  rcases hφ with rfl | ⟨m, _, rfl⟩
  · simp only [LEInterpretation.satisfiesAssertion_neg,
      LEInterpretation.satisfiesPosAssertion_objMem]
    rw [eval_badTree_shiftModel k k]
    exact Set.notMem_empty _
  · simp only [LEInterpretation.satisfiesAssertion_pos,
      LEInterpretation.satisfiesPosAssertion_objMem, branchForce]
    rw [mem_eval_allBox_shiftModel]
    intro w₁ hw₁
    let L : LEConcept Bool Empty (ModelBlowupAtom k) :=
      allBox (k - 1 - m.val) (.atom (.inr (.inl m)))
    let R : LEConcept Bool Empty (ModelBlowupAtom k) :=
      allBox (k - 1 - m.val) (.atom (.inr (.inr m)))
    let u₀ : Fin k → Bool := fun _ ↦ false
    rw [LEConcept.eval_and, Concept.extent_inf,
      eval_box_shiftModel_extent, eval_box_shiftModel_extent]
    change shiftVec true (iterShift w₁ u₀) ∈ (L.eval (shiftModel k)).extent ∧
      shiftVec false (iterShift w₁ u₀) ∈ (R.eval (shiftModel k)).extent
    rw [mem_eval_allBox_shiftModel, mem_eval_allBox_shiftModel]
    have hm : m.val < k := m.isLt
    have hk : 0 < k := by omega
    refine ⟨fun w₂ hw₂ ↦ ?_, fun w₂ hw₂ ↦ ?_⟩
    · have hcoord := iterShift_coord w₂
        (shiftVec true (iterShift w₁ u₀)) m.val (by omega)
      have hlast : m.val + w₂.length = k - 1 := by omega
      have heq : (⟨m.val + w₂.length, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
        Fin.ext hlast
      change iterShift w₂ (shiftVec true (iterShift w₁ u₀)) m = true
      have hm_eq : (⟨m.val, by omega⟩ : Fin k) = m := Fin.eta m m.isLt
      rw [← hm_eq, hcoord, heq, shiftVec_apply_last true _ hk]
    · have hcoord := iterShift_coord w₂
        (shiftVec false (iterShift w₁ u₀)) m.val (by omega)
      have hlast : m.val + w₂.length = k - 1 := by omega
      have heq : (⟨m.val + w₂.length, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
        Fin.ext hlast
      change iterShift w₂ (shiftVec false (iterShift w₁ u₀)) m = false
      have hm_eq : (⟨m.val, by omega⟩ : Fin k) = m := Fin.eta m m.isLt
      rw [← hm_eq, hcoord, heq, shiftVec_apply_last false _ hk]

/-! ### Universal `2 ^ k` lower bound in every non-distributive model of `expModelABox k` -/

private lemma ofObject_le_iff_mem_extent_local {α β : Type*} {r : α → β → Prop} {a : α}
    {c : Concept α β r} :
    Concept.ofObject r a ≤ c ↔ a ∈ c.extent := by
  simp [Concept.ofObject]

private lemma le_ofAttribute_iff_mem_intent_local {α β : Type*} {r : α → β → Prop} {b : β}
    {c : Concept α β r} :
    c ≤ Concept.ofAttribute r b ↔ b ∈ c.intent := by
  simp [Concept.ofAttribute]

private lemma extent_subset_sup_left_local {α β : Type*} {r : α → β → Prop}
    (c₁ c₂ : Concept α β r) :
    c₁.extent ⊆ (c₁ ⊔ c₂).extent :=
  Concept.extent_subset_extent_iff.2 le_sup_left

private lemma extent_subset_sup_right_local {α β : Type*} {r : α → β → Prop}
    (c₁ c₂ : Concept α β r) :
    c₂.extent ⊆ (c₁ ⊔ c₂).extent :=
  Concept.extent_subset_extent_iff.2 le_sup_right

private lemma exists_box_refuter {k : ℕ}
    (M : LEInterpretation Unit Unit Bool Empty (ModelBlowupAtom k))
    (b : Bool) (c : M.frame.ComplexAlgebra) {u : M.Obj}
    (hu : u ∉ (M.frame.box b c).extent) :
    ∃ u' : M.Obj, u' ∉ c.extent ∧
      ∀ d : M.frame.ComplexAlgebra, u ∈ (M.frame.box b d).extent → u' ∈ d.extent := by
  rw [EnrichedConceptFrame.box_extent, mem_lowerPolar_iff_forall] at hu
  have hex : ∃ x ∈ c.intent, ¬ M.frame.rBox b u x := by
    by_contra h
    exact hu fun x hx ↦ by_contra fun hn ↦ h ⟨x, hx, hn⟩
  obtain ⟨x, hxc, hnbox⟩ := hex
  have hx_not_intent : x ∉ (M.frame.diaBlack b (Concept.ofObject M.frame.I u)).intent := by
    intro hx
    have hle : M.frame.diaBlack b (Concept.ofObject M.frame.I u) ≤
        Concept.ofAttribute M.frame.I x :=
      le_ofAttribute_iff_mem_intent_local.mpr hx
    have hle' : Concept.ofObject M.frame.I u ≤ M.frame.box b (Concept.ofAttribute M.frame.I x) :=
      (Concept.diaBlackOp_le_iff_le_boxOp M.frame.I (M.frame.rBox b)
        (M.frame.compatBox b) _ _).1 hle
    have hu_mem : u ∈ (M.frame.box b (Concept.ofAttribute M.frame.I x)).extent :=
      ofObject_le_iff_mem_extent_local.mp hle'
    rw [EnrichedConceptFrame.box_extent, mem_lowerPolar_iff_forall] at hu_mem
    have hself : x ∈ (Concept.ofAttribute M.frame.I x).intent :=
      le_ofAttribute_iff_mem_intent_local.mp le_rfl
    exact hnbox (hu_mem x hself)
  rw [← (M.frame.diaBlack b (Concept.ofObject M.frame.I u)).upperPolar_extent,
    mem_upperPolar_iff_forall] at hx_not_intent
  have hex_u : ∃ u' ∈ (M.frame.diaBlack b (Concept.ofObject M.frame.I u)).extent,
      ¬ M.frame.I u' x := by
    by_contra h
    exact hx_not_intent fun u' hu' ↦ by_contra fun hn ↦ h ⟨u', hu', hn⟩
  obtain ⟨u', hu'_ext, hnu'x⟩ := hex_u
  refine ⟨u', fun hu'c ↦ ?_, fun d hud ↦ ?_⟩
  · have hxc' : x ∈ upperPolar M.frame.I c.extent := c.upperPolar_extent ▸ hxc
    exact hnu'x (mem_upperPolar_iff_forall.mp hxc' u' hu'c)
  · have hle₁ : Concept.ofObject M.frame.I u ≤ M.frame.box b d :=
      ofObject_le_iff_mem_extent_local.mpr hud
    have hle₂ : M.frame.diaBlack b (Concept.ofObject M.frame.I u) ≤ d :=
      (Concept.diaBlackOp_le_iff_le_boxOp M.frame.I (M.frame.rBox b)
        (M.frame.compatBox b) _ _).2 hle₁
    exact Concept.extent_subset_extent_iff.2 hle₂ hu'_ext

private lemma build_refuter_tree {k : ℕ}
    (M : LEInterpretation Unit Unit Bool Empty (ModelBlowupAtom k)) :
    ∀ (n : ℕ) (u : M.Obj), u ∉ ((badTree k n).eval M).extent →
      ∃ f : (Fin n → Bool) → M.Obj,
        (∀ w : Fin n → Bool, f w ∉ ((badLeaf k).eval M).extent) ∧
        (∀ (D : LEConcept Bool Empty (ModelBlowupAtom k)) (w : Fin n → Bool),
          u ∈ ((allBox n D).eval M).extent → f w ∈ (D.eval M).extent) ∧
        (∀ (m : ℕ) (hm : m < n) (C₁ C₂ : LEConcept Bool Empty (ModelBlowupAtom k)),
          u ∈ ((allBox m ((LEConcept.box true (allBox (n - 1 - m) C₁)).and
              (LEConcept.box false (allBox (n - 1 - m) C₂)))).eval M).extent →
          ∀ w : Fin n → Bool,
            (w ⟨m, hm⟩ = true → f w ∈ (C₁.eval M).extent) ∧
            (w ⟨m, hm⟩ = false → f w ∈ (C₂.eval M).extent))
  | 0, u, hu =>
    ⟨fun _ ↦ u, fun _ ↦ hu, fun _ _ hD ↦ hD, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
  | n + 1, u, hu => by
    have hnot_true : u ∉ ((LEConcept.box true (badTree k n)).eval M).extent :=
      fun ht ↦ hu (extent_subset_sup_left_local
        ((LEConcept.box true (badTree k n)).eval M)
        ((LEConcept.box false (badTree k n)).eval M) ht)
    have hnot_false : u ∉ ((LEConcept.box false (badTree k n)).eval M).extent :=
      fun hf ↦ hu (extent_subset_sup_right_local
        ((LEConcept.box true (badTree k n)).eval M)
        ((LEConcept.box false (badTree k n)).eval M) hf)
    obtain ⟨ut, hut_bad, hut_box⟩ := exists_box_refuter M true ((badTree k n).eval M) hnot_true
    obtain ⟨uf, huf_bad, huf_box⟩ := exists_box_refuter M false ((badTree k n).eval M) hnot_false
    obtain ⟨ft, hft_leaf, hft_all, hft_step⟩ := build_refuter_tree M n ut hut_bad
    obtain ⟨ff, hff_leaf, hff_all, hff_step⟩ := build_refuter_tree M n uf huf_bad
    let tail (w : Fin (n + 1) → Bool) : Fin n → Bool := fun i ↦ w i.succ
    let f (w : Fin (n + 1) → Bool) : M.Obj :=
      if w 0 = true then ft (tail w) else ff (tail w)
    refine ⟨f, fun w ↦ ?_, fun D w hD ↦ ?_, fun m hm C₁ C₂ hbr w ↦ ?_⟩
    · dsimp only [f]
      split_ifs
      · exact hft_leaf (tail w)
      · exact hff_leaf (tail w)
    · rw [allBox_succ, LEConcept.eval_and, Concept.extent_inf, Set.mem_inter_iff] at hD
      dsimp only [f]
      split_ifs with hw0
      · exact hft_all D (tail w) (hut_box ((allBox n D).eval M) hD.1)
      · exact hff_all D (tail w) (huf_box ((allBox n D).eval M) hD.2)
    · cases m with
      | zero =>
        have hsub : n + 1 - 1 - 0 = n := by omega
        rw [allBox_zero, hsub, LEConcept.eval_and, Concept.extent_inf, Set.mem_inter_iff] at hbr
        have h0_eq : (⟨0, hm⟩ : Fin (n + 1)) = 0 := rfl
        rw [h0_eq]
        refine ⟨fun hw0 ↦ ?_, fun hw0 ↦ ?_⟩
        · simp only [f, hw0, ↓reduceIte]
          exact hft_all C₁ (tail w) (hut_box ((allBox n C₁).eval M) hbr.1)
        · simp only [f, hw0, Bool.false_eq_true, ↓reduceIte]
          exact hff_all C₂ (tail w) (huf_box ((allBox n C₂).eval M) hbr.2)
      | succ m' =>
        have hm' : m' < n := Nat.lt_of_succ_lt_succ hm
        have hsub : n + 1 - 1 - (m' + 1) = n - 1 - m' := by omega
        rw [allBox_succ, hsub, LEConcept.eval_and, Concept.extent_inf, Set.mem_inter_iff] at hbr
        have hidx : w ⟨m' + 1, hm⟩ = tail w ⟨m', hm'⟩ := rfl
        rw [hidx]
        dsimp only [f]
        split_ifs with hw0
        · exact hft_step m' hm' C₁ C₂ (hut_box _ hbr.1) (tail w)
        · exact hff_step m' hm' C₁ C₂ (huf_box _ hbr.2) (tail w)

private lemma mem_eval_badLeafAux_of_mem {k : ℕ}
    (M : LEInterpretation Unit Unit Bool Empty (ModelBlowupAtom k)) (m : Fin k)
    {u : M.Obj}
    (hu : u ∈ (((LEConcept.atom (.inr (.inl m))).and (.atom (.inr (.inr m)))).eval M).extent) :
    ∀ ms : List (Fin k), m ∈ ms → u ∈ ((badLeafAux k ms).eval M).extent
  | [], hmem => nomatch hmem
  | m' :: ms, hmem => by
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact extent_subset_sup_left_local _ _ hu
    · exact extent_subset_sup_right_local _ _
        (mem_eval_badLeafAux_of_mem M m hu ms hmem)

/-- In *every* $\mathrm{LE}$-$\mathcal{ALC}$ model `M` of `expModelABox k` (without any
distributivity or Boolean assumption), `M.Obj` admits an injection from `Fin k → Bool`. -/
theorem expModelABox_model_injection (k : ℕ)
    (M : LEInterpretation Unit Unit Bool Empty (ModelBlowupAtom k))
    (hM : M.SatisfiesABox (expModelABox k)) :
    ∃ fObj : (Fin k → Bool) → M.Obj, Function.Injective fObj := by
  have hneg_mem : LEAssertion.neg (.objMem () (badTree k k)) ∈ expModelABox k :=
    Finset.mem_insert_self _ _
  have hu_not_bad : M.objVal () ∉ ((badTree k k).eval M).extent := hM _ hneg_mem
  obtain ⟨fObj, hf_leaf, _, hf_step⟩ := build_refuter_tree M k (M.objVal ()) hu_not_bad
  refine ⟨fObj, fun w₁ w₂ hfeq ↦ ?_⟩
  ext m
  by_contra hne
  have hpos_mem : LEAssertion.pos (.objMem () (branchForce k m)) ∈ expModelABox k := by
    simp only [expModelABox, Finset.mem_insert, Finset.mem_image]
    exact .inr ⟨m, Finset.mem_univ m, rfl⟩
  have hbr : M.objVal () ∈ ((branchForce k m).eval M).extent := hM _ hpos_mem
  have hm_eta : (⟨m.val, m.isLt⟩ : Fin k) = m := Fin.eta m m.isLt
  have hw₁ := hf_step m.val m.isLt (.atom (.inr (.inl m))) (.atom (.inr (.inr m))) hbr w₁
  have hw₂ := hf_step m.val m.isLt (.atom (.inr (.inl m))) (.atom (.inr (.inr m))) hbr w₂
  rw [hm_eta] at hw₁ hw₂
  have hboth : fObj w₁ ∈
      (((LEConcept.atom (.inr (.inl m))).and (.atom (.inr (.inr m)))).eval M).extent := by
    rw [LEConcept.eval_and, Concept.extent_inf, Set.mem_inter_iff]
    cases hb₁ : w₁ m <;> cases hb₂ : w₂ m
    · exact absurd (hb₁.trans hb₂.symm) hne
    · exact ⟨hfeq ▸ hw₂.1 hb₂, hw₁.2 hb₁⟩
    · exact ⟨hw₁.1 hb₁, hfeq ▸ hw₂.2 hb₂⟩
    · exact absurd (hb₁.trans hb₂.symm) hne
  have hleaf : fObj w₁ ∈ ((badLeaf k).eval M).extent :=
    mem_eval_badLeafAux_of_mem M m hboth (List.finRange k) (List.mem_finRange m)
  exact hf_leaf w₁ hleaf

/-- Every finite-object model `M` of `expModelABox k` satisfies `2 ^ k ≤ Fintype.card M.Obj`. -/
theorem expModelABox_card_ge (k : ℕ)
    (M : LEInterpretation Unit Unit Bool Empty (ModelBlowupAtom k))
    (instObj : Fintype M.Obj)
    (hM : M.SatisfiesABox (expModelABox k)) :
    2 ^ k ≤ @Fintype.card M.Obj instObj := by
  obtain ⟨fObj, hinj⟩ := expModelABox_model_injection k M hM
  have hcard : Fintype.card (Fin k → Bool) ≤ @Fintype.card M.Obj instObj :=
    @Fintype.card_le_of_injective (Fin k → Bool) M.Obj inferInstance instObj fObj hinj
  simpa [Fintype.card_pi] using hcard

private lemma sq_lt_two_pow_add_three_local : ∀ m : ℕ, m ^ 2 < 2 ^ (m + 3)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | m + 4 => by
    have ih := sq_lt_two_pow_add_three_local (m + 3)
    have hpow : 2 ^ (m + 4 + 3) = 2 ^ (m + 3 + 3) + 2 ^ (m + 3 + 3) := by
      rw [show m + 4 + 3 = (m + 3 + 3) + 1 by omega, pow_succ, Nat.mul_two]
    have hsq : (m + 4) ^ 2 ≤ (m + 3) ^ 2 + (m + 3) ^ 2 := by
      simp only [sq]
      have h1 : (m + 4) * (m + 4) = (m + 3) * (m + 3) + (2 * m + 7) := by ring
      have h2 : 2 * m + 7 ≤ (m + 3) * (m + 3) := by
        have h3 : (m + 3) * (m + 3) = m * m + 6 * m + 9 := by ring
        have h4 : 0 ≤ m * m := Nat.zero_le _
        omega
      omega
    omega

/-- Counterexample to a polynomial-in-`size(A)` model bound: for every polynomial `C * s ^ d`, there
exists `k : ℕ` such that `expModelABox k` is consistent and *every* satisfying
$\mathrm{LE}$-$\mathcal{ALC}$ interpretation `M` with a finite object domain satisfies
`C * (expModelABox k).size ^ d < Fintype.card M.Obj`. -/
theorem consistent_abox_no_polynomial_model_bound (C d : ℕ) :
    ∃ k : ℕ,
      IsConsistentABox (expModelABox k) ∧
      ∀ (M : LEInterpretation Unit Unit Bool Empty (ModelBlowupAtom k))
        (instObj : Fintype M.Obj),
        M.SatisfiesABox (expModelABox k) →
        C * (expModelABox k).size ^ d < @Fintype.card M.Obj instObj := by
  set m : ℕ := C + 12 * d + 20 with hm_def
  set k : ℕ := (2 * d + 1) * m with hk_def
  refine ⟨k, isConsistentABox_expModelABox k, fun M instObj hM ↦ ?_⟩
  have hk_ge_four : 4 ≤ k := by
    have hd : 1 ≤ 2 * d + 1 := by omega
    have hm : 4 ≤ m := by omega
    calc 4 = 1 * 4 := by omega
      _ ≤ (2 * d + 1) * m := Nat.mul_le_mul hd hm
  have hsize_le_sq : (expModelABox k).size ≤ (4 * k) ^ 2 := by
    have h1 := expModelABox_size_le k
    have h2 : (4 * k) ^ 2 = 6 * k ^ 2 + 10 * k * k := by ring
    have h3 : 14 * k + 2 ≤ 10 * k * k := by
      have h4 : 4 * 10 * k ≤ 10 * k * k := by
        calc 4 * 10 * k = 10 * k * 4 := by ring
          _ ≤ 10 * k * k := Nat.mul_le_mul_left (10 * k) hk_ge_four
      omega
    omega
  have h4k_le : 4 * k ≤ m ^ 2 := by
    have h4d : 4 * (2 * d + 1) ≤ m := by omega
    calc 4 * k = 4 * (2 * d + 1) * m := by rw [hk_def]; ring
      _ ≤ m * m := Nat.mul_le_mul_right m h4d
      _ = m ^ 2 := (sq m).symm
  have hsize_le_pow4 : (expModelABox k).size ≤ m ^ 4 := by
    calc (expModelABox k).size
      _ ≤ (4 * k) ^ 2 := hsize_le_sq
      _ ≤ (m ^ 2) ^ 2 := Nat.pow_le_pow_left h4k_le 2
      _ = m ^ 4 := by ring
  have hm4 : m ^ 4 < 2 ^ (2 * m + 6) := by
    have hsq := sq_lt_two_pow_add_three_local m
    calc m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ < (2 ^ (m + 3)) ^ 2 := Nat.pow_lt_pow_left hsq (by decide)
      _ = 2 ^ (2 * m + 6) := by
          rw [← pow_mul]
          congr 1
          ring
  have hbase : (expModelABox k).size ^ d ≤ 2 ^ ((2 * m + 6) * d) := by
    calc (expModelABox k).size ^ d
      _ ≤ (m ^ 4) ^ d := Nat.pow_le_pow_left hsize_le_pow4 d
      _ ≤ (2 ^ (2 * m + 6)) ^ d := Nat.pow_le_pow_left (Nat.le_of_lt hm4) d
      _ = 2 ^ ((2 * m + 6) * d) := (pow_mul 2 (2 * m + 6) d).symm
  have hC : C < 2 ^ C := Nat.lt_two_pow_self
  have hexp : C + (2 * m + 6) * d < k := by
    have hk_eq : k = 2 * d * m + m := by rw [hk_def]; ring
    have hmd : (2 * m + 6) * d = 2 * d * m + 6 * d := by ring
    omega
  have hpoly : C * (expModelABox k).size ^ d < 2 ^ k := by
    calc C * (expModelABox k).size ^ d
      _ ≤ C * 2 ^ ((2 * m + 6) * d) := Nat.mul_le_mul_left C hbase
      _ < 2 ^ C * 2 ^ ((2 * m + 6) * d) :=
          Nat.mul_lt_mul_of_pos_right hC (Nat.two_pow_pos _)
      _ = 2 ^ (C + (2 * m + 6) * d) := (pow_add 2 C ((2 * m + 6) * d)).symm
      _ < 2 ^ k := Nat.pow_lt_pow_right (by omega) hexp
  exact lt_of_lt_of_le hpoly (expModelABox_card_ge k M instObj hM)

end ModelBlowup

end

end Papers.arxiv_2307_09561
