module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Bidlingmaier, "An Evaluation
   Algorithm for Datalog with Equality", arXiv:2302.05792, https://arxiv.org/abs/2302.05792.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Batteries.Data.UnionFind
public import CslibFrontier.DataStructure.DisjointSet.Spec
public import CslibFrontier.DataStructure.DisjointSet.Tarjan
public import CslibFrontier.DataStructure.DisjointSet.UnionFind
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Papers.arxiv_2302_05792.Defs
import Mathlib.Data.Finset.Range

/-!
# Setoid Reduction, Union-Find Primitives, and Naive Congruence Closure

Formalizes Section 2.2 of Martin E. Bidlingmaier, *An Evaluation Algorithm for Datalog with
Equality* (`arXiv:2302.05792`, `main.tex:269-351`):

1. The *setoid reduction* translating RHL equality atoms into equality-free Datalog with
   explicit equivalence and congruence axioms (`main.tex:272-275`).
2. Union-find class-count and partition bridges built on `Batteries.UnionFind` and
   `Cslib.DataStructure.DisjointSet.{Partition,UnionFind}` (including Tarjan's amortized
   near-constant bound from `CslibFrontier`, `main.tex:339-345`).
3. The naive binary-function congruence closure algorithm (`main.tex:294-333`), its
   termination via equivalence-class count decrease, normalization shrinkage (`main.tex:277,362`),
   and exact soundness and completeness with respect to inductive congruence closure.

## Main definitions

* `Papers.arxiv_2302_05792.setoidSig`, `setoidReduceSequent`, `setoidQuotient`:
  setoid reduction of RHL to equality-free Datalog.
* `Papers.arxiv_2302_05792.ufRoots`, `ufNumClasses`, `ufPartition`: canonical-representative
  and partition interface on `Batteries.UnionFind`.
* `Papers.arxiv_2302_05792.BinaryCongClosure`, `normalizeGraph`, `congruenceClosure`:
  inductive congruence closure and the executable naive congruence closure loop.

## Main results

* `setoidReduction_quotient_satisfies_iff`: exact semantic equivalence between quotiented
  models of the setoid reduction and RHL models (`main.tex:272-275`).
* `ufNumClasses_eq_partition_numComponents` and `ufNumClasses_union_lt`: class count matches
  `Cslib.DataStructure.DisjointSet.Partition.numComponents` and strictly decreases on
  non-trivial unions.
* `normalizeGraph_card_le`: normalization never increases relation size (`main.tex:277, 362`).
* `congruenceClosure_sound_and_complete`: the naive congruence closure algorithm terminates
  and computes the exact binary congruence closure (`main.tex:279-333`).
-/

public section

namespace Papers.arxiv_2302_05792

universe u v w

/-! ### Setoid reduction (`main.tex:272-275`) -/

/-- Signature for the setoid reduction: adds a binary equality relation symbol `.inr s` for
each sort `s` (`main.tex:272-275`). -/
abbrev setoidSig (sig : RHLSignature.{u, v}) : RHLSignature.{u, max u v} where
  Sorts := sig.Sorts
  Rels := sig.Rels ⊕ sig.Sorts
  arity
    | .inl r => sig.arity r
    | .inr s => [s, s]

/-- Translate an RHL atom into an equality-free atom over `setoidSig sig` by replacing `u ≡ v`
with the explicit binary equality relation `Eq_s(u, v)`. -/
def setoidReduceAtom {sig : RHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts} :
    RHLAtom sig varSort → RHLAtom (setoidSig sig) varSort
  | .rel r args hargs => .rel (.inl r) args hargs
  | .eq u v heq =>
      .rel (.inr (varSort v))
        (fun i ↦ if i.1 = 0 then u else v)
        (fun i ↦ by
          rcases i with ⟨k, hk⟩
          simp only [setoidSig, List.length_cons, List.length_nil] at hk
          match k with
          | 0 => exact heq
          | 1 => rfl)
  | .sort v => .sort v

/-- Every atom produced by `setoidReduceAtom` is equality-free. -/
theorem setoidReduceAtom_isEq_false {sig : RHLSignature.{u, v}} {α : Type*}
    {varSort : α → sig.Sorts} (a : RHLAtom sig varSort) :
    (setoidReduceAtom a).isEq = false := by
  cases a with
  | rel r args hargs => exact RHLAtom.isEq_rel (sig := setoidSig sig) (.inl r) args hargs
  | eq u v heq => exact RHLAtom.isEq_rel (sig := setoidSig sig) (.inr (varSort v)) _ _
  | sort v => exact RHLAtom.isEq_sort (sig := setoidSig sig) v

/-- Translate an RHL sequent into an equality-free sequent over `setoidSig sig`. -/
abbrev setoidReduceSequent {sig : RHLSignature.{u, v}} (seq : RHLSequent sig) :
    RHLSequent (setoidSig sig) where
  nPrem := seq.nPrem
  nExt := seq.nExt
  premSort := seq.premSort
  extSort := seq.extSort
  premise := seq.premise.map setoidReduceAtom
  conclusion := seq.conclusion.map setoidReduceAtom

/-- Every sequent produced by `setoidReduceSequent` is equality-free. -/
theorem setoidReduceSequent_isEqualityFree {sig : RHLSignature.{u, v}} (seq : RHLSequent sig) :
    (setoidReduceSequent seq).IsEqualityFree := by
  rw [RHLSequent.isEqualityFree_iff]
  constructor <;> intro a ha <;>
    rcases List.mem_map.mp ha with ⟨b, _, rfl⟩ <;>
    exact setoidReduceAtom_isEq_false b

/-- A structure over `setoidSig sig` satisfies the setoid axioms (equivalence relation per sort
and congruence in every argument of every relation) (`main.tex:272-275`). -/
structure IsSetoidModel {sig : RHLSignature.{u, v}}
    (M : RHLStructure.{u, max u v, w} (setoidSig sig)) : Prop where
  /-- Reflexivity of the binary equality relation on each sort. -/
  eq_refl : ∀ (s : sig.Sorts) (x : M.carrier s),
    ((fun i ↦ castSort (by
      rcases i with ⟨k, hk⟩
      simp only [setoidSig, List.length_cons, List.length_nil] at hk
      match k with | 0 => rfl | 1 => rfl) x) :
      Tuple (setoidSig sig) M.carrier (.inr s)) ∈ M.interp (.inr s)
  /-- Symmetry of the binary equality relation on each sort. -/
  eq_symm : ∀ (s : sig.Sorts) (x y : M.carrier s),
    ((fun i ↦ if i.1 = 0 then castSort (by
      rcases i with ⟨k, hk⟩
      simp only [setoidSig, List.length_cons, List.length_nil] at hk
      match k with | 0 => rfl | 1 => rfl) x else castSort (by
      rcases i with ⟨k, hk⟩
      simp only [setoidSig, List.length_cons, List.length_nil] at hk
      match k with | 0 => rfl | 1 => rfl) y) :
      Tuple (setoidSig sig) M.carrier (.inr s)) ∈ M.interp (.inr s) →
    ((fun i ↦ if i.1 = 0 then castSort (by
      rcases i with ⟨k, hk⟩
      simp only [setoidSig, List.length_cons, List.length_nil] at hk
      match k with | 0 => rfl | 1 => rfl) y else castSort (by
      rcases i with ⟨k, hk⟩
      simp only [setoidSig, List.length_cons, List.length_nil] at hk
      match k with | 0 => rfl | 1 => rfl) x) :
      Tuple (setoidSig sig) M.carrier (.inr s)) ∈ M.interp (.inr s)
  /-- Transitivity of the binary equality relation on each sort. -/
  eq_trans : ∀ (s : sig.Sorts) (x y z : M.carrier s),
    ((fun i ↦ if i.1 = 0 then castSort (by
      rcases i with ⟨k, hk⟩
      simp only [setoidSig, List.length_cons, List.length_nil] at hk
      match k with | 0 => rfl | 1 => rfl) x else castSort (by
      rcases i with ⟨k, hk⟩
      simp only [setoidSig, List.length_cons, List.length_nil] at hk
      match k with | 0 => rfl | 1 => rfl) y) :
      Tuple (setoidSig sig) M.carrier (.inr s)) ∈ M.interp (.inr s) →
    ((fun i ↦ if i.1 = 0 then castSort (by
      rcases i with ⟨k, hk⟩
      simp only [setoidSig, List.length_cons, List.length_nil] at hk
      match k with | 0 => rfl | 1 => rfl) y else castSort (by
      rcases i with ⟨k, hk⟩
      simp only [setoidSig, List.length_cons, List.length_nil] at hk
      match k with | 0 => rfl | 1 => rfl) z) :
      Tuple (setoidSig sig) M.carrier (.inr s)) ∈ M.interp (.inr s) →
    ((fun i ↦ if i.1 = 0 then castSort (by
      rcases i with ⟨k, hk⟩
      simp only [setoidSig, List.length_cons, List.length_nil] at hk
      match k with | 0 => rfl | 1 => rfl) x else castSort (by
      rcases i with ⟨k, hk⟩
      simp only [setoidSig, List.length_cons, List.length_nil] at hk
      match k with | 0 => rfl | 1 => rfl) z) :
      Tuple (setoidSig sig) M.carrier (.inr s)) ∈ M.interp (.inr s)
  /-- Congruence of every relation symbol under componentwise inferred equality. -/
  rel_cong : ∀ (r : sig.Rels) (t₁ t₂ : Tuple (setoidSig sig) M.carrier (.inl r)),
    t₁ ∈ M.interp (.inl r) →
    (∀ i : Fin (sig.arity r).length,
      ((fun j ↦ if j.1 = 0 then castSort (by
        rcases j with ⟨k, hk⟩
        simp only [setoidSig, List.length_cons, List.length_nil] at hk
        match k with | 0 => rfl | 1 => rfl) (t₁ i) else castSort (by
        rcases j with ⟨k, hk⟩
        simp only [setoidSig, List.length_cons, List.length_nil] at hk
        match k with | 0 => rfl | 1 => rfl) (t₂ i)) :
        Tuple (setoidSig sig) M.carrier (.inr (sig.arity r)[i])) ∈
        M.interp (.inr (sig.arity r)[i])) →
    t₂ ∈ M.interp (.inl r)

/-- The pair-tuple helper for the binary equality relation `Eq_s` in a setoid structure. -/
@[expose]
def setoidPair {sig : RHLSignature.{u, v}} {M : RHLStructure.{u, max u v, w} (setoidSig sig)}
    (s : sig.Sorts) (x y : M.carrier s) : Tuple (setoidSig sig) M.carrier (.inr s) :=
  fun i ↦ if i.1 = 0 then castSort (by
    rcases i with ⟨k, hk⟩
    simp only [setoidSig, List.length_cons, List.length_nil] at hk
    match k with | 0 => rfl | 1 => rfl) x else castSort (by
    rcases i with ⟨k, hk⟩
    simp only [setoidSig, List.length_cons, List.length_nil] at hk
    match k with | 0 => rfl | 1 => rfl) y

/-- The `Setoid` induced on sort `s` by a setoid model `M`. -/
def sortSetoid {sig : RHLSignature.{u, v}} {M : RHLStructure.{u, max u v, w} (setoidSig sig)}
    (hM : IsSetoidModel M) (s : sig.Sorts) : Setoid (M.carrier s) where
  r x y := setoidPair s x y ∈ M.interp (.inr s)
  iseqv :=
    ⟨fun x ↦ by
      convert hM.eq_refl s x using 1
      funext i
      rcases i with ⟨k, hk⟩
      simp only [setoidSig, List.length_cons, List.length_nil] at hk
      match k with | 0 => rfl | 1 => rfl,
     fun h ↦ hM.eq_symm s _ _ h,
     fun h₁ h₂ ↦ hM.eq_trans s _ _ _ h₁ h₂⟩

/-- Quotient an `IsSetoidModel` structure by its per-sort equality relations to obtain a genuine
RHL structure over `sig`. -/
abbrev setoidQuotient {sig : RHLSignature.{u, v}}
    {M : RHLStructure.{u, max u v, w} (setoidSig sig)} (hM : IsSetoidModel M) :
    RHLStructure.{u, v, w} sig where
  carrier s := Quotient (sortSetoid hM s)
  interp r := { t | ∃ (t' : Tuple (setoidSig sig) M.carrier (.inl r)),
    (∀ i, Quotient.mk (sortSetoid hM _) (t' i) = t i) ∧ t' ∈ M.interp (.inl r) }

/-- Quotient satisfaction of an RHL atom agrees with satisfaction of its setoid reduction. -/
theorem setoidQuotient_satisfiesAtom_iff {sig : RHLSignature.{u, v}}
    {M : RHLStructure.{u, max u v, w} (setoidSig sig)} (hM : IsSetoidModel M)
    {α : Type*} {varSort : α → sig.Sorts} (ρ : ∀ v : α, M.carrier (varSort v))
    (a : RHLAtom sig varSort) :
    SatisfiesAtom (setoidQuotient hM)
      (fun v ↦ Quotient.mk (sortSetoid hM (varSort v)) (ρ v)) a ↔
      SatisfiesAtom M ρ (setoidReduceAtom a) := by
  have hcast : ∀ {s₁ s₂ : sig.Sorts} (h : s₁ = s₂) (x : M.carrier s₁),
      castSort (M := setoidQuotient hM) h (Quotient.mk (sortSetoid hM s₁) x) =
        Quotient.mk (sortSetoid hM s₂) (castSort (M := M) h x) := by
    rintro s _ rfl _; rfl
  cases a with
  | rel r args hargs =>
    simp only [setoidReduceAtom, satisfiesAtom_rel, setoidQuotient, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t', ht'eq, ht'⟩
      refine hM.rel_cong r t' _ ht' (fun i ↦ ?_)
      have hi := ht'eq i
      rw [hcast] at hi
      exact Quotient.exact hi
    · intro h
      exact ⟨fun i ↦ castSort (hargs i) (ρ (args i)),
        fun i ↦ (hcast (hargs i) (ρ (args i))).symm, h⟩
  | eq u v heq =>
    simp only [setoidReduceAtom, satisfiesAtom_eq, satisfiesAtom_rel]
    rw [hcast]
    constructor
    · intro h
      have hrel :
          setoidPair (varSort v) (castSort heq (ρ u)) (ρ v) ∈ M.interp (.inr (varSort v)) :=
        Quotient.exact h
      convert hrel using 1
      funext i
      rcases i with ⟨k, hk⟩
      simp only [List.length_cons, List.length_nil] at hk
      match k with
      | 0 => rfl
      | 1 => rfl
    · intro h
      apply Quotient.sound
      change setoidPair (varSort v) (castSort heq (ρ u)) (ρ v) ∈ M.interp (.inr (varSort v))
      convert h using 1
      funext i
      rcases i with ⟨k, hk⟩
      simp only [List.length_cons, List.length_nil] at hk
      match k with
      | 0 => rfl
      | 1 => rfl
  | sort _ =>
    simp only [setoidReduceAtom, satisfiesAtom_sort]

/-- Exact semantic equivalence between quotiented models of the setoid reduction and RHL
models (`main.tex:272-275`). -/
theorem setoidReduction_quotient_satisfies_iff {sig : RHLSignature.{u, v}}
    {M : RHLStructure.{u, max u v, w} (setoidSig sig)} (hM : IsSetoidModel M)
    (seq : RHLSequent sig) :
    SatisfiesSequent (setoidQuotient hM) seq ↔
      SatisfiesSequent M (setoidReduceSequent seq) := by
  rw [satisfiesSequent_iff, satisfiesSequent_iff]
  constructor
  · intro h ρ hρ
    let ρq : ∀ v : Fin seq.nPrem, (setoidQuotient hM).carrier (seq.premSort v) :=
      fun v ↦ Quotient.mk (sortSetoid hM _) (ρ v)
    have hρq : SatisfiesFormula (setoidQuotient hM) ρq seq.premise := by
      rw [satisfiesFormula_iff]
      intro a ha
      exact (setoidQuotient_satisfiesAtom_iff hM ρ a).mpr
        ((satisfiesFormula_iff _ _ _).mp hρ _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
    obtain ⟨τq, hτq⟩ := h ρq hρq
    have hex : ∀ x : Fin seq.nExt, ∃ y : M.carrier (seq.extSort x),
        Quotient.mk (sortSetoid hM _) y = τq x := fun x ↦ Quotient.exists_rep (τq x)
    let τ : ∀ x : Fin seq.nExt, M.carrier (seq.extSort x) := fun x ↦ (hex x).choose
    refine ⟨τ, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ ?_⟩
    rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
    rw [← setoidQuotient_satisfiesAtom_iff hM (combineAssign ρ τ) b]
    have hcomb : (fun x ↦ Quotient.mk (sortSetoid hM (Sum.elim seq.premSort seq.extSort x))
        (combineAssign ρ τ x)) = combineAssign ρq τq := by
      funext x
      cases x with
      | inl v => rfl
      | inr w => exact (hex w).choose_spec
    rw [hcomb]
    exact (satisfiesFormula_iff _ _ _).mp hτq b hb
  · intro h ρq hρq
    have hex : ∀ v : Fin seq.nPrem, ∃ y : M.carrier (seq.premSort v),
        Quotient.mk (sortSetoid hM _) y = ρq v := fun v ↦ Quotient.exists_rep (ρq v)
    let ρ : ∀ v : Fin seq.nPrem, M.carrier (seq.premSort v) := fun v ↦ (hex v).choose
    have hρ_eq : (fun v ↦ Quotient.mk (sortSetoid hM (seq.premSort v)) (ρ v)) = ρq :=
      funext fun v ↦ (hex v).choose_spec
    have hρ : SatisfiesFormula M ρ (setoidReduceSequent seq).premise := by
      rw [satisfiesFormula_iff]
      intro a ha
      rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
      rw [← setoidQuotient_satisfiesAtom_iff hM ρ b, hρ_eq]
      exact (satisfiesFormula_iff _ _ _).mp hρq b hb
    obtain ⟨τ, hτ⟩ := h ρ hρ
    let τq : ∀ x : Fin seq.nExt, (setoidQuotient hM).carrier (seq.extSort x) :=
      fun x ↦ Quotient.mk (sortSetoid hM _) (τ x)
    refine ⟨τq, (satisfiesFormula_iff _ _ _).mpr fun b hb ↦ ?_⟩
    have hcomb : combineAssign ρq τq =
        (fun x ↦ Quotient.mk (sortSetoid hM (Sum.elim seq.premSort seq.extSort x))
          (combineAssign ρ τ x)) := by
      funext x
      cases x with
      | inl v => exact ((hex v).choose_spec).symm
      | inr w => rfl
    rw [hcomb, setoidQuotient_satisfiesAtom_iff hM (combineAssign ρ τ) b]
    exact (satisfiesFormula_iff _ _ _).mp hτ _ (List.mem_map.mpr ⟨b, hb, rfl⟩)

/-! ### Union-Find class counts and `CslibFrontier` DisjointSet bridge (`main.tex:339-345`) -/

/-- Canonical representatives (roots) among the active elements `0, ..., uf.size - 1` of a
`Batteries.UnionFind` structure. -/
def ufRoots (uf : Batteries.UnionFind) : Finset ℕ :=
  (Finset.range uf.size).filter (fun i ↦ uf.rootD i = i)

/-- Number of equivalence classes in a `Batteries.UnionFind` structure. -/
def ufNumClasses (uf : Batteries.UnionFind) : ℕ :=
  (ufRoots uf).card

/-- Characterization of `ufNumClasses` as the cardinality of `ufRoots`. -/
theorem ufNumClasses_eq_card_ufRoots (uf : Batteries.UnionFind) :
    ufNumClasses uf = (ufRoots uf).card := by rfl

/-- Membership characterization for `ufRoots`: active indices that are their own canonical root. -/
theorem mem_ufRoots {uf : Batteries.UnionFind} {i : ℕ} :
    i ∈ ufRoots uf ↔ i < uf.size ∧ uf.rootD i = i := by
  simp [ufRoots]

/-- Extract the abstract `Cslib.DataStructure.DisjointSet.Partition` represented by a
`Batteries.UnionFind` structure (`main.tex:340-341`). -/
def ufPartition (uf : Batteries.UnionFind) :
    Cslib.DataStructure.DisjointSet.Partition uf.size where
  rel x y := decide (uf.rootD x.1 = uf.rootD y.1)
  refl x := by simp
  symm h := by
    simp only [decide_eq_true_eq] at h ⊢
    exact h.symm
  trans h₁ h₂ := by
    simp only [decide_eq_true_eq] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- `ufNumClasses uf` equals `Partition.numComponents` of `ufPartition uf` from `CslibFrontier`. -/
theorem ufNumClasses_eq_partition_numComponents (uf : Batteries.UnionFind) :
    ufNumClasses uf = (ufPartition uf).numComponents := by
  classical
  let p := ufPartition uf
  have hbij : (ufRoots uf).card = p.components.card := by
    refine Finset.card_bij (fun r hr ↦ p.classOf ⟨r, (mem_ufRoots.mp hr).1⟩) ?_ ?_ ?_
    · intro r hr
      exact p.classOf_mem_components ⟨r, (mem_ufRoots.mp hr).1⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have hrel := (p.classOf_eq_iff).mp heq
      simp only [p, ufPartition, decide_eq_true_eq] at hrel
      rw [(mem_ufRoots.mp hr₁).2, (mem_ufRoots.mp hr₂).2] at hrel
      exact hrel
    · intro c hc
      obtain ⟨x, rfl⟩ := p.mem_components.mp hc
      have hlt : uf.rootD x.1 < uf.size := Batteries.UnionFind.rootD_lt.mpr x.2
      refine ⟨uf.rootD x.1, mem_ufRoots.mpr ⟨hlt, Batteries.UnionFind.rootD_rootD⟩, ?_⟩
      rw [p.classOf_eq_iff]
      simp only [p, ufPartition, decide_eq_true_eq, Batteries.UnionFind.rootD_rootD]
  exact hbij

private theorem ufRoots_union_subset (uf : Batteries.UnionFind) (x y : Fin uf.size) :
    ufRoots (uf.union x y) ⊆ ufRoots uf := by
  intro i hi
  rw [mem_ufRoots] at hi ⊢
  rw [Cslib.DataStructure.DisjointSet.UnionFind.union_size] at hi
  refine ⟨hi.1, ?_⟩
  simp only [Batteries.UnionFind.union] at hi
  set f1 := uf.find x
  set y' : Fin f1.1.size := ⟨y.1, by rw [f1.2.2]; exact y.2⟩
  set f2 := f1.1.find y'
  have hxroot : f2.1.parent f1.2.1.1 = f1.2.1.1 := by
    have h1 : f2.1.rootD f1.2.1.1 = f1.1.rootD f1.2.1.1 :=
      Batteries.UnionFind.find_root_1 f1.1 y' f1.2.1.1
    have h2 : f1.1.rootD f1.2.1.1 = f1.2.1.1 := by
      rw [Batteries.UnionFind.find_root_1, Batteries.UnionFind.find_root_2,
        Batteries.UnionFind.rootD_rootD]
    exact Batteries.UnionFind.rootD_eq_self.mp (h1.trans h2)
  have hyroot : f2.1.parent f2.2.1.1 = f2.2.1.1 := by
    have h1 : f2.1.rootD f2.2.1.1 = f1.1.rootD f2.2.1.1 :=
      Batteries.UnionFind.find_root_1 f1.1 y' f2.2.1.1
    have h2 : f2.2.1.1 = f1.1.rootD y'.1 := Batteries.UnionFind.find_root_2 f1.1 y'
    have h3 : f1.1.rootD f2.2.1.1 = f2.2.1.1 := by
      rw [h2, Batteries.UnionFind.rootD_rootD]
    exact Batteries.UnionFind.rootD_eq_self.mp (h1.trans h3)
  obtain ⟨r, hr, hlink⟩ := Batteries.UnionFind.root_link
    (self := f2.1) (x := ⟨f1.2.1.1, by rw [f2.2.2]; exact f1.2.1.2⟩) (y := f2.2.1) hxroot hyroot
  have hi_link := hlink i
  have hhi : (f2.1.link ⟨f1.2.1.1, by rw [f2.2.2]; exact f1.2.1.2⟩ f2.2.1 _).rootD i = i := hi.2
  rw [hhi] at hi_link
  have hf2_root : ∀ z, f2.1.rootD z = uf.rootD z := fun z ↦ by
    simp [f2, f1]
  split_ifs at hi_link with hcond
  · have hr_root : f2.1.rootD r.1 = r.1 := by
      rcases hr with rfl | rfl
      · exact Batteries.UnionFind.rootD_eq_self.mpr hxroot
      · exact Batteries.UnionFind.rootD_eq_self.mpr hyroot
    rw [hi_link, ← hf2_root r.1, hr_root]
  · exact (hf2_root i).symm.trans hi_link.symm

/-- Merging two nodes never increases `ufNumClasses`. -/
theorem ufNumClasses_union_le (uf : Batteries.UnionFind) (x y : Fin uf.size) :
    ufNumClasses (uf.union x y) ≤ ufNumClasses uf :=
  Finset.card_le_card (ufRoots_union_subset uf x y)

/-- Merging two inequivalent nodes strictly decreases `ufNumClasses`. -/
theorem ufNumClasses_union_lt (uf : Batteries.UnionFind) (x y : Fin uf.size)
    (hne : ¬ uf.Equiv x.1 y.1) :
    ufNumClasses (uf.union x y) < ufNumClasses uf := by
  have hsub := ufRoots_union_subset uf x y
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset hsub]
  have hrx : uf.rootD x.1 ∈ ufRoots uf :=
    mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr x.2, Batteries.UnionFind.rootD_rootD⟩
  have hry : uf.rootD y.1 ∈ ufRoots uf :=
    mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr y.2, Batteries.UnionFind.rootD_rootD⟩
  by_cases hx_mem : uf.rootD x.1 ∈ ufRoots (uf.union x y)
  · refine ⟨uf.rootD y.1, hry, fun hy_mem ↦ ?_⟩
    have hxy : (uf.union x y).Equiv x.1 y.1 :=
      (Batteries.UnionFind.equiv_union (self := uf) (x := x) (y := y)).mpr
        (.inr (.inl ⟨Batteries.UnionFind.Equiv.rfl, Batteries.UnionFind.Equiv.rfl⟩))
    have hrx_x : (uf.union x y).Equiv (uf.rootD x.1) x.1 :=
      (Batteries.UnionFind.equiv_union (self := uf) (x := x) (y := y)).mpr
        (.inl Batteries.UnionFind.equiv_rootD)
    have hry_y : (uf.union x y).Equiv y.1 (uf.rootD y.1) :=
      Batteries.UnionFind.Equiv.symm
        ((Batteries.UnionFind.equiv_union (self := uf) (x := x) (y := y)).mpr
          (.inl Batteries.UnionFind.equiv_rootD))
    have heq : (uf.union x y).Equiv (uf.rootD x.1) (uf.rootD y.1) :=
      Batteries.UnionFind.Equiv.trans hrx_x (Batteries.UnionFind.Equiv.trans hxy hry_y)
    have hrx' := (mem_ufRoots.mp hx_mem).2
    have hry' := (mem_ufRoots.mp hy_mem).2
    simp only [Batteries.UnionFind.Equiv, hrx', hry'] at heq
    exact hne heq
  · exact ⟨uf.rootD x.1, hrx, hx_mem⟩

/-- Pushing a fresh isolated element into `Batteries.UnionFind` increases `ufNumClasses` by 1. -/
theorem ufNumClasses_push (uf : Batteries.UnionFind) :
    ufNumClasses uf.push = ufNumClasses uf + 1 := by
  have heq : ufRoots uf.push = insert uf.size (ufRoots uf) := by
    ext i
    simp only [mem_ufRoots, Cslib.DataStructure.DisjointSet.UnionFind.size_push,
      Batteries.UnionFind.root_push, Finset.mem_insert]
    constructor
    · rintro ⟨hlt, hr⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | rfl
      · exact .inr ⟨hlt, hr⟩
      · exact .inl rfl
    · rintro (rfl | ⟨hlt, hr⟩)
      · refine ⟨Nat.lt_succ_self _, ?_⟩
        simp [Batteries.UnionFind.rootD]
      · exact ⟨Nat.lt_succ_of_lt hlt, hr⟩
  have hnotmem : uf.size ∉ ufRoots uf := by
    intro h
    exact Nat.lt_irrefl _ (mem_ufRoots.mp h).1
  rw [ufNumClasses, heq, Finset.card_insert_of_notMem hnotmem, ufNumClasses]

/-- Near-constant amortized runtime of union-find `find`/`union` operations (`main.tex:343`),
directly recalling `Cslib.DataStructure.DisjointSet.UnionFind.tarjanUniformAmortized` from
`CslibFrontier`. -/
theorem unionFind_near_constant_amortized (n : ℕ) :
    Cslib.DataStructure.Amortized
      (Cslib.DataStructure.DisjointSet.UnionFind.impl n) id
      (Cslib.DataStructure.DisjointSet.UnionFind.tarjanPotential n)
      (fun _ _ ↦ 5 * Nat.inverseAckermann n + 2) :=
  Cslib.DataStructure.DisjointSet.UnionFind.tarjanUniformAmortized n

/-! ### Naive Congruence Closure Algorithm (`main.tex:279-333`) -/

/-- Safe totalized union on `ℕ` indices: merges `a` and `b` when both are in bounds (`< uf.size`),
leaving `uf` unchanged otherwise. -/
@[expose]
def ufUnionD (uf : Batteries.UnionFind) (a b : ℕ) : Batteries.UnionFind :=
  if h : a < uf.size ∧ b < uf.size then
    uf.union ⟨a, h.1⟩ ⟨b, h.2⟩
  else
    uf

/-- When both indices are in bounds, `ufUnionD` agrees with `Batteries.UnionFind.union`. -/
theorem ufUnionD_eq_union {uf : Batteries.UnionFind} {a b : ℕ}
    (ha : a < uf.size) (hb : b < uf.size) :
    ufUnionD uf a b = uf.union ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [ufUnionD, ha, hb, and_self, ↓reduceDIte]

theorem ufUnionD_size (uf : Batteries.UnionFind) (a b : ℕ) :
    (ufUnionD uf a b).size = uf.size := by
  simp only [ufUnionD]
  split_ifs
  · exact Cslib.DataStructure.DisjointSet.UnionFind.union_size uf _ _
  · rfl

theorem ufUnionD_equiv {uf : Batteries.UnionFind} {a b x y : ℕ}
    (ha : a < uf.size) (hb : b < uf.size) :
    (ufUnionD uf a b).Equiv x y ↔
      uf.Equiv x y ∨ uf.Equiv x a ∧ uf.Equiv b y ∨ uf.Equiv x b ∧ uf.Equiv a y := by
  simp only [ufUnionD, ha, hb, and_self, ↓reduceDIte]
  exact Batteries.UnionFind.equiv_union

theorem ufUnionD_numClasses_le (uf : Batteries.UnionFind) (a b : ℕ) :
    ufNumClasses (ufUnionD uf a b) ≤ ufNumClasses uf := by
  simp only [ufUnionD]
  split_ifs
  · exact ufNumClasses_union_le uf _ _
  · exact Nat.le_refl _

theorem ufUnionD_numClasses_lt (uf : Batteries.UnionFind) {a b : ℕ}
    (ha : a < uf.size) (hb : b < uf.size) (hne : ¬ uf.Equiv a b) :
    ufNumClasses (ufUnionD uf a b) < ufNumClasses uf := by
  simp only [ufUnionD, ha, hb, and_self, ↓reduceDIte]
  exact ufNumClasses_union_lt uf ⟨a, ha⟩ ⟨b, hb⟩ hne

/-- Inductive binary congruence closure of an initial relation `R₀` with respect to a finite
binary-function graph `graph : Finset (ℕ × ℕ × ℕ)` (`main.tex:279-286`). -/
inductive BinaryCongClosure (R₀ : ℕ → ℕ → Prop) (graph : Finset (ℕ × ℕ × ℕ)) :
    ℕ → ℕ → Prop where
  /-- Initial equivalences. -/
  | base {a b : ℕ} : R₀ a b → BinaryCongClosure R₀ graph a b
  /-- Reflexivity. -/
  | refl (a : ℕ) : BinaryCongClosure R₀ graph a a
  /-- Symmetry. -/
  | symm {a b : ℕ} : BinaryCongClosure R₀ graph a b → BinaryCongClosure R₀ graph b a
  /-- Transitivity. -/
  | trans {a b c : ℕ} : BinaryCongClosure R₀ graph a b → BinaryCongClosure R₀ graph b c →
      BinaryCongClosure R₀ graph a c
  /-- Congruence for the binary function encoded by `graph`. -/
  | cong {x0 x1 x2 y0 y1 y2 : ℕ} :
      (x0, x1, x2) ∈ graph → (y0, y1, y2) ∈ graph →
      BinaryCongClosure R₀ graph x0 y0 → BinaryCongClosure R₀ graph x1 y1 →
      BinaryCongClosure R₀ graph x2 y2

/-- Normalize every triple `(x0, x1, x2)` in `graph` by replacing each coordinate with its
canonical representative `uf.rootD` (`main.tex:324-329`). -/
def normalizeGraph (uf : Batteries.UnionFind) (graph : Finset (ℕ × ℕ × ℕ)) :
    Finset (ℕ × ℕ × ℕ) :=
  graph.image (fun t ↦ (uf.rootD t.1, uf.rootD t.2.1, uf.rootD t.2.2))

/-- Normalization never increases the cardinality of a finite relation (`main.tex:277, 362`). -/
theorem normalizeGraph_card_le (uf : Batteries.UnionFind) (graph : Finset (ℕ × ℕ × ℕ)) :
    (normalizeGraph uf graph).card ≤ graph.card :=
  Finset.card_image_le

/-- Step 1 of naive congruence closure: collect all output pairs `(x2, y2)` from triples
`(x0, x1, x2), (y0, y1, y2) ∈ graph` sharing `(x0, x1) = (y0, y1)` (`main.tex:298-306`). -/
noncomputable def ccFindEqs (graph : Finset (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  (graph.toList.flatMap fun t₁ ↦
    graph.toList.filterMap fun t₂ ↦
      if t₁.1 = t₂.1 ∧ t₁.2.1 = t₂.2.1 then some (t₁.2.2, t₂.2.2) else none)

/-- Step 2 of naive congruence closure: merge each pair `(lhs, rhs)` in `uf`, tracking whether
any merge strictly coalesced two distinct equivalence classes (`main.tex:308-317`). -/
def ccApplyEqs (uf : Batteries.UnionFind) (eqs : List (ℕ × ℕ)) : Batteries.UnionFind × Bool :=
  eqs.foldl
    (fun (acc : Batteries.UnionFind × Bool) (p : ℕ × ℕ) ↦
      let ufCur := acc.1
      let lhs := ufCur.rootD p.1
      let rhs := ufCur.rootD p.2
      if h : lhs < ufCur.size ∧ rhs < ufCur.size ∧ lhs ≠ rhs then
        (ufCur.union ⟨lhs, h.1⟩ ⟨rhs, h.2.1⟩, true)
      else
        acc)
    (uf, false)

private theorem ccApplyEqs_spec (uf : Batteries.UnionFind) (eqs : List (ℕ × ℕ)) :
    let res := ccApplyEqs uf eqs
    res.1.size = uf.size ∧
    (∀ a b, uf.Equiv a b → res.1.Equiv a b) ∧
    (∀ p ∈ eqs, p.1 < uf.size → p.2 < uf.size → res.1.Equiv p.1 p.2) ∧
    (res.2 = true → ufNumClasses res.1 < ufNumClasses uf) ∧
    (res.2 = false → res.1 = uf ∧
      ∀ p ∈ eqs, p.1 < uf.size → p.2 < uf.size → uf.Equiv p.1 p.2) ∧
    (∀ (R : ℕ → ℕ → Prop), Equivalence R →
      (∀ a b, uf.Equiv a b → R a b) →
      (∀ p ∈ eqs, R p.1 p.2) →
      ∀ a b, res.1.Equiv a b → R a b) := by
  have hfold : ∀ (l : List (ℕ × ℕ)) (st : Batteries.UnionFind) (b : Bool),
      let res := l.foldl
        (fun (acc : Batteries.UnionFind × Bool) (p : ℕ × ℕ) ↦
          let ufCur := acc.1
          let lhs := ufCur.rootD p.1
          let rhs := ufCur.rootD p.2
          if h : lhs < ufCur.size ∧ rhs < ufCur.size ∧ lhs ≠ rhs then
            (ufCur.union ⟨lhs, h.1⟩ ⟨rhs, h.2.1⟩, true)
          else
            acc)
        (st, b)
      res.1.size = st.size ∧
      (∀ x y, st.Equiv x y → res.1.Equiv x y) ∧
      (∀ p ∈ l, p.1 < st.size → p.2 < st.size → res.1.Equiv p.1 p.2) ∧
      ufNumClasses res.1 ≤ ufNumClasses st ∧
      (b = false → res.2 = true → ufNumClasses res.1 < ufNumClasses st) ∧
      (b = false → res.2 = false → res.1 = st ∧
        ∀ p ∈ l, p.1 < st.size → p.2 < st.size → st.Equiv p.1 p.2) ∧
      (∀ (R : ℕ → ℕ → Prop), Equivalence R →
        (∀ x y, st.Equiv x y → R x y) →
        (∀ p ∈ l, R p.1 p.2) →
        ∀ x y, res.1.Equiv x y → R x y) := by
    intro l
    induction l with
    | nil =>
      intro st b
      dsimp only [List.foldl_nil]
      refine ⟨rfl, fun _ _ h ↦ h, fun _ h ↦ False.elim (List.not_mem_nil h), Nat.le_refl _,
        (fun hb h2 ↦ by rw [hb] at h2; cases h2),
        (fun _ _ ↦ ⟨rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩),
        (fun _ _ h _ _ _ h' ↦ h _ _ h')⟩
    | cons p rest ih =>
      intro st b
      simp only [List.foldl_cons]
      set lhs := st.rootD p.1
      set rhs := st.rootD p.2
      split_ifs with h
      · let st' := st.union ⟨lhs, h.1⟩ ⟨rhs, h.2.1⟩
        have hsz : st'.size = st.size :=
          Cslib.DataStructure.DisjointSet.UnionFind.union_size st _ _
        have hlt : ufNumClasses st' < ufNumClasses st :=
          ufNumClasses_union_lt st ⟨lhs, h.1⟩ ⟨rhs, h.2.1⟩ (by
            simp only [Batteries.UnionFind.Equiv, lhs, rhs, Batteries.UnionFind.rootD_rootD]
            exact h.2.2)
        have hmono : ∀ x y, st.Equiv x y → st'.Equiv x y := fun x y hxy ↦
          (Batteries.UnionFind.equiv_union (self := st) (x := ⟨lhs, h.1⟩) (y := ⟨rhs, h.2.1⟩)).mpr
            (.inl hxy)
        have hp : st'.Equiv p.1 p.2 := by
          have hlr : st'.Equiv lhs rhs :=
            (Batteries.UnionFind.equiv_union (self := st) (x := ⟨lhs, h.1⟩) (y := ⟨rhs, h.2.1⟩)).mpr
              (.inr (.inl ⟨Batteries.UnionFind.Equiv.rfl, Batteries.UnionFind.Equiv.rfl⟩))
          have h1 : st'.Equiv p.1 lhs :=
            Batteries.UnionFind.Equiv.symm (hmono lhs p.1 Batteries.UnionFind.equiv_rootD)
          have h2 : st'.Equiv rhs p.2 := hmono rhs p.2 Batteries.UnionFind.equiv_rootD
          exact Batteries.UnionFind.Equiv.trans h1 (Batteries.UnionFind.Equiv.trans hlr h2)
        obtain ⟨ih_sz, ih_mono, ih_mem, ih_le, _, _, ih_sound⟩ := ih st' true
        refine ⟨ih_sz.trans hsz, fun x y hxy ↦ ih_mono x y (hmono x y hxy), ?_,
          Nat.le_trans ih_le (Nat.le_of_lt hlt),
          fun _ _ ↦ Nat.lt_of_le_of_lt ih_le hlt,
          ?_, ?_⟩
        · intro q hq hq1 hq2
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ih_mono _ _ hp
          · exact ih_mem q hq (hsz ▸ hq1) (hsz ▸ hq2)
        · intro _ hfalse
          have htrue : ∀ (xs : List (ℕ × ℕ)) (u : Batteries.UnionFind),
              (xs.foldl (fun (acc : Batteries.UnionFind × Bool) (p : ℕ × ℕ) ↦
                let ufCur := acc.1
                let lhs := ufCur.rootD p.1
                let rhs := ufCur.rootD p.2
                if h : lhs < ufCur.size ∧ rhs < ufCur.size ∧ lhs ≠ rhs then
                  (ufCur.union ⟨lhs, h.1⟩ ⟨rhs, h.2.1⟩, true)
                else acc) (u, true)).2 = true := by
            intro xs
            induction xs with
            | nil => intro _; rfl
            | cons _ xs ihxs =>
              intro u
              simp only [List.foldl_cons]
              split_ifs <;> exact ihxs _
          rw [htrue rest st'] at hfalse
          cases hfalse
        · intro R hR hst hlist x y hxy
          refine ih_sound R hR ?_ (fun q hq ↦ hlist q (List.mem_cons_of_mem _ hq)) x y hxy
          intro u v huv
          rcases (Batteries.UnionFind.equiv_union (self := st)
              (x := ⟨lhs, h.1⟩) (y := ⟨rhs, h.2.1⟩)).mp huv with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hst u v h0
          · have hup : R u p.1 := hst u p.1 (Batteries.UnionFind.equiv_rootD_r.mp h1)
            have hpv : R p.2 v := hst p.2 v (Batteries.UnionFind.equiv_rootD_l.mp h2)
            exact hR.trans hup (hR.trans (hlist p List.mem_cons_self) hpv)
          · have hup : R u p.2 := hst u p.2 (Batteries.UnionFind.equiv_rootD_r.mp h1)
            have hpv : R p.1 v := hst p.1 v (Batteries.UnionFind.equiv_rootD_l.mp h2)
            exact hR.trans hup (hR.trans (hR.symm (hlist p List.mem_cons_self)) hpv)
      · obtain ⟨ih_sz, ih_mono, ih_mem, ih_le, ih_lt, ih_false, ih_sound⟩ := ih st b
        have hp_eq : p.1 < st.size → p.2 < st.size → st.Equiv p.1 p.2 := by
          intro h1 h2
          have h1' : lhs < st.size := Batteries.UnionFind.rootD_lt.mpr h1
          have h2' : rhs < st.size := Batteries.UnionFind.rootD_lt.mpr h2
          by_contra hne
          exact h ⟨h1', h2', hne⟩
        refine ⟨ih_sz, ih_mono, ?_, ih_le, ih_lt, ?_, ?_⟩
        · intro q hq hq1 hq2
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ih_mono _ _ (hp_eq hq1 hq2)
          · exact ih_mem q hq hq1 hq2
        · intro hb hfalse
          obtain ⟨heq_st, hrest⟩ := ih_false hb hfalse
          refine ⟨heq_st, fun q hq hq1 hq2 ↦ ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hp_eq hq1 hq2
          · exact hrest q hq hq1 hq2
        · intro R hR hst hlist
          exact ih_sound R hR hst (fun q hq ↦ hlist q (List.mem_cons_of_mem _ hq))
  obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := hfold eqs uf false
  exact ⟨h1, h2, h3, h5 rfl, h6 rfl, h7⟩

/-- Naive congruence closure loop (`main.tex:294-333`), terminating structurally by well-founded
recursion on `ufNumClasses uf`. -/
noncomputable def congruenceClosureLoop (uf : Batteries.UnionFind) (graph : Finset (ℕ × ℕ × ℕ)) :
    Batteries.UnionFind :=
  let eqs := ccFindEqs graph
  let res := ccApplyEqs uf eqs
  if h : res.2 = true then
    have : ufNumClasses res.1 < ufNumClasses uf := (ccApplyEqs_spec uf eqs).2.2.2.1 h
    congruenceClosureLoop res.1 (normalizeGraph res.1 graph)
  else
    res.1
termination_by ufNumClasses uf

/-- Top-level naive congruence closure algorithm: normalizes the initial graph and iterates
premise matching, union-find merging, and normalization until fixpoint (`main.tex:294-333`). -/
noncomputable def congruenceClosure (uf : Batteries.UnionFind) (graph : Finset (ℕ × ℕ × ℕ)) :
    Batteries.UnionFind :=
  congruenceClosureLoop uf (normalizeGraph uf graph)

private theorem congruenceClosureLoop_spec (uf : Batteries.UnionFind)
    (graph0 graph : Finset (ℕ × ℕ × ℕ))
    (hbounds : ∀ t ∈ graph0, t.1 < uf.size ∧ t.2.1 < uf.size ∧ t.2.2 < uf.size)
    (hnorm : graph = normalizeGraph uf graph0)
    (R₀ : ℕ → ℕ → Prop) (hR₀ : ∀ a b, R₀ a b → uf.Equiv a b)
    (hsub : ∀ a b, uf.Equiv a b → BinaryCongClosure R₀ graph0 a b) :
    ∀ a b, (congruenceClosureLoop uf graph).Equiv a b ↔ BinaryCongClosure R₀ graph0 a b := by
  intro a b
  unfold congruenceClosureLoop
  dsimp only
  set eqs := ccFindEqs graph
  set res := ccApplyEqs uf eqs
  have hspec := ccApplyEqs_spec uf eqs
  have hmem_eqs : ∀ p, p ∈ eqs ↔
      ∃ t₁ ∈ graph, ∃ t₂ ∈ graph, t₁.1 = t₂.1 ∧ t₁.2.1 = t₂.2.1 ∧ p = (t₁.2.2, t₂.2.2) := by
    intro p
    simp only [eqs, ccFindEqs, List.mem_flatMap, Finset.mem_toList, List.mem_filterMap,
      Option.ite_none_right_eq_some, Option.some.injEq]
    constructor
    · rintro ⟨t₁, ht₁, t₂, ht₂, ⟨h1, h2⟩, heq⟩
      exact ⟨t₁, ht₁, t₂, ht₂, h1, h2, heq.symm⟩
    · rintro ⟨t₁, ht₁, t₂, ht₂, h1, h2, rfl⟩
      exact ⟨t₁, ht₁, t₂, ht₂, ⟨h1, h2⟩, rfl⟩
  have heqs_sound : ∀ p ∈ eqs, BinaryCongClosure R₀ graph0 p.1 p.2 := by
    intro p hp
    obtain ⟨t₁, ht₁, t₂, ht₂, h1, h2, rfl⟩ := (hmem_eqs p).mp hp
    rw [hnorm, normalizeGraph, Finset.mem_image] at ht₁ ht₂
    obtain ⟨s₁, hs₁, rfl⟩ := ht₁
    obtain ⟨s₂, hs₂, rfl⟩ := ht₂
    have h0 : BinaryCongClosure R₀ graph0 s₁.1 s₂.1 := hsub _ _ h1
    have h1' : BinaryCongClosure R₀ graph0 s₁.2.1 s₂.2.1 := hsub _ _ h2
    have h2' : BinaryCongClosure R₀ graph0 s₁.2.2 s₂.2.2 :=
      BinaryCongClosure.cong hs₁ hs₂ h0 h1'
    exact BinaryCongClosure.trans
      (hsub _ _ Batteries.UnionFind.equiv_rootD)
      (BinaryCongClosure.trans h2'
        (BinaryCongClosure.symm (hsub _ _ Batteries.UnionFind.equiv_rootD)))
  have hres_sub : ∀ x y, res.1.Equiv x y → BinaryCongClosure R₀ graph0 x y := by
    refine hspec.2.2.2.2.2 (BinaryCongClosure R₀ graph0)
      ⟨BinaryCongClosure.refl, BinaryCongClosure.symm, BinaryCongClosure.trans⟩ hsub heqs_sound
  split_ifs with hchanged
  · have _ : ufNumClasses res.1 < ufNumClasses uf := hspec.2.2.2.1 hchanged
    have hnorm_comp : normalizeGraph res.1 graph = normalizeGraph res.1 graph0 := by
      rw [hnorm]
      ext t
      simp only [normalizeGraph, Finset.mem_image]
      constructor
      · rintro ⟨u, ⟨s, hs, rfl⟩, rfl⟩
        refine ⟨s, hs, ?_⟩
        have hroot : ∀ x, res.1.rootD (uf.rootD x) = res.1.rootD x := fun x ↦
          hspec.2.1 (uf.rootD x) x Batteries.UnionFind.equiv_rootD
        simp only [hroot]
      · rintro ⟨s, hs, rfl⟩
        refine ⟨(uf.rootD s.1, uf.rootD s.2.1, uf.rootD s.2.2), ⟨s, hs, rfl⟩, ?_⟩
        have hroot : ∀ x, res.1.rootD (uf.rootD x) = res.1.rootD x := fun x ↦
          hspec.2.1 (uf.rootD x) x Batteries.UnionFind.equiv_rootD
        simp only [hroot]
    exact congruenceClosureLoop_spec res.1 graph0 (normalizeGraph res.1 graph)
      (fun t ht ↦ by rw [hspec.1]; exact hbounds t ht) hnorm_comp
      R₀ (fun x y hxy ↦ hspec.2.1 x y (hR₀ x y hxy)) hres_sub a b
  · have hfalse : res.2 = false := Bool.eq_false_iff.mpr hchanged
    obtain ⟨huf_eq, hall⟩ := hspec.2.2.2.2.1 hfalse
    constructor
    · exact hres_sub a b
    · intro hcc
      rw [huf_eq]
      induction hcc with
      | base h => exact hR₀ _ _ h
      | refl _ => exact Batteries.UnionFind.Equiv.rfl
      | symm _ ih => exact Batteries.UnionFind.Equiv.symm ih
      | trans _ _ ih₁ ih₂ => exact Batteries.UnionFind.Equiv.trans ih₁ ih₂
      | @cong x0 x1 x2 y0 y1 y2 hs₁ hs₂ _ _ ih₀ ih₁ =>
        have ht₁ : (uf.rootD x0, uf.rootD x1, uf.rootD x2) ∈ graph := by
          rw [hnorm, normalizeGraph]
          exact Finset.mem_image.mpr ⟨(x0, x1, x2), hs₁, rfl⟩
        have ht₂ : (uf.rootD y0, uf.rootD y1, uf.rootD y2) ∈ graph := by
          rw [hnorm, normalizeGraph]
          exact Finset.mem_image.mpr ⟨(y0, y1, y2), hs₂, rfl⟩
        have hp_mem : (uf.rootD x2, uf.rootD y2) ∈ eqs :=
          (hmem_eqs _).mpr ⟨_, ht₁, _, ht₂, ih₀, ih₁, rfl⟩
        have hb₁ := hbounds _ hs₁
        have hb₂ := hbounds _ hs₂
        have heq_roots := hall _ hp_mem
          (Batteries.UnionFind.rootD_lt.mpr hb₁.2.2)
          (Batteries.UnionFind.rootD_lt.mpr hb₂.2.2)
        exact Batteries.UnionFind.equiv_rootD_l.mp (Batteries.UnionFind.equiv_rootD_r.mp heq_roots)
termination_by ufNumClasses uf

/-- Soundness and completeness of the naive congruence closure algorithm (`main.tex:279-333`):
on any well-formed initial union-find `uf` and finite binary-function graph `graph`,
`congruenceClosure uf graph` terminates and computes the exact binary congruence closure. -/
theorem congruenceClosure_sound_and_complete (uf : Batteries.UnionFind)
    (graph : Finset (ℕ × ℕ × ℕ))
    (hbounds : ∀ t ∈ graph, t.1 < uf.size ∧ t.2.1 < uf.size ∧ t.2.2 < uf.size) :
    ∀ a b, (congruenceClosure uf graph).Equiv a b ↔ BinaryCongClosure uf.Equiv graph a b :=
  congruenceClosureLoop_spec uf graph (normalizeGraph uf graph) hbounds rfl uf.Equiv
    (fun _ _ h ↦ h) (fun _ _ h ↦ BinaryCongClosure.base h)

end Papers.arxiv_2302_05792
