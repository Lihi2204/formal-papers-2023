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

public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2302_05792.CongruenceClosure
import Mathlib.Data.Finset.Card

/-!
# Naive Datalog Evaluation and Naive RHL Evaluation

Formalizes Sections 2.1 and 2.2 of Martin E. Bidlingmaier, *An Evaluation Algorithm for Datalog
with Equality* (`arXiv:2302.05792`, `main.tex:185-268, 352-365`):

* Finite relational structures with per-sort `Batteries.UnionFind` data structures and finite
  duplicate-free relation sets (`FinRHLState`, `main.tex:189-192, 353-362`).
* Canonical-representative invariant and normalization (`FinRHLState.normalize`,
  `main.tex:356, 360-362`), proving normalization never increases relation cardinalities.
* Premise matching (`findMatches`, `main.tex:244-259`), conclusion application
  (`applyConclusionMatch`, `main.tex:261-267, 358`), and naive RHL evaluation
  (`naiveRHLStep`, `main.tex:216-241, 352-361`).
* Weak freeness upon termination for arbitrary RHL theories and strong freeness for strong RHL
  theories (`main.tex:193-199`).

## Main definitions

* `Papers.arxiv_2302_05792.FinRHLState`: finite relational structure equipped with per-sort
  union-find structures.
* `Papers.arxiv_2302_05792.FinRHLState.normalize`, `FinRHLState.toRHLStructure`, `Evolves`:
  normalization, quotient model semantics, and monotone evolution homomorphisms.
* `Papers.arxiv_2302_05792.findMatches`, `applyConclusionMatch`, `naiveRHLStep`, `naiveRHLRun`:
  the naive RHL evaluation loop phases.

## Main results

* `FinRHLState.normalize_isCanonical` and `FinRHLState.normalize_rels_card_le`: normalization
  restores the canonical invariant without increasing relation sizes (`main.tex:356, 362`).
* `naiveRHL_terminating_weaklyFree` and `naiveRHL_terminating_stronglyFree`: terminating naive
  RHL evaluation produces a weakly free model in general and a strongly free model for strong
  theories (`main.tex:193-199`).
-/

public section

namespace Papers.arxiv_2302_05792

/-- A finite relational structure with per-sort union-find data structures (`Batteries.UnionFind`)
representing semantic equality and finite duplicate-free sets of tuples per relation
(`main.tex:189-192, 353-362`). -/
structure FinRHLState (sig : RHLSignature.{0, 0}) where
  /-- Union-find data structure for each sort; active identifiers are `0, ..., (uf s).size - 1`. -/
  uf : sig.Sorts → Batteries.UnionFind
  /-- Finite set of tuples for each relation symbol. -/
  rels : (r : sig.Rels) → Finset (Fin (sig.arity r).length → ℕ)

namespace FinRHLState

/-- Well-formedness: every identifier occurring in any stored relation tuple is in bounds for
its sort's union-find structure. -/
def WellFormed {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) : Prop :=
  ∀ (r : sig.Rels), ∀ t ∈ st.rels r, ∀ (i : Fin (sig.arity r).length),
    t i < (st.uf (sig.arity r)[i]).size

/-- Canonical-representative invariant: the structure is well-formed and every tuple stored in
any relation contains canonical union-find representatives only (`main.tex:356`). -/
def IsCanonical {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) : Prop :=
  st.WellFormed ∧
    ∀ (r : sig.Rels), ∀ t ∈ st.rels r, ∀ (i : Fin (sig.arity r).length),
      (st.uf (sig.arity r)[i]).rootD (t i) = t i

/-- Normalize a tuple in relation `r` by replacing each entry with its canonical representative. -/
@[expose]
def normTuple {sig : RHLSignature.{0, 0}} (uf : sig.Sorts → Batteries.UnionFind)
    (r : sig.Rels) (t : Fin (sig.arity r).length → ℕ) : Fin (sig.arity r).length → ℕ :=
  fun i ↦ (uf (sig.arity r)[i]).rootD (t i)

/-- Coordinatewise evaluation of `normTuple`. -/
theorem normTuple_eval {sig : RHLSignature.{0, 0}} (uf : sig.Sorts → Batteries.UnionFind)
    (r : sig.Rels) (t : Fin (sig.arity r).length → ℕ) (i : Fin (sig.arity r).length) :
    normTuple uf r t i = (uf (sig.arity r)[i]).rootD (t i) :=
  rfl

/-- Normalization step: replace every element in every tuple of every relation with its
canonical representative (`main.tex:360`). -/
@[expose]
def normalize {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) : FinRHLState sig where
  uf := st.uf
  rels r := (st.rels r).image (normTuple st.uf r)

/-- Normalization preserves the per-sort union-find family. -/
theorem normalize_uf {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) :
    st.normalize.uf = st.uf :=
  rfl

/-- Normalization maps each relation set through `normTuple`. -/
theorem normalize_rels {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) (r : sig.Rels) :
    st.normalize.rels r = (st.rels r).image (normTuple st.uf r) :=
  rfl

/-- Normalization restores the canonical-representative invariant (`main.tex:356, 360`). -/
theorem normalize_isCanonical {sig : RHLSignature.{0, 0}} {st : FinRHLState sig}
    (hwf : st.WellFormed) : st.normalize.IsCanonical := by
  refine ⟨?_, ?_⟩
  · intro r t ht i
    rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, rfl⟩
    exact Batteries.UnionFind.rootD_lt.mpr (hwf r t₀ ht₀ i)
  · intro r t ht i
    rcases Finset.mem_image.mp ht with ⟨t₀, _, rfl⟩
    exact Batteries.UnionFind.rootD_rootD

/-- Normalization never increases the cardinality of any relation (`main.tex:277, 362`). -/
theorem normalize_rels_card_le {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) (r : sig.Rels) :
    (st.normalize.rels r).card ≤ (st.rels r).card := by
  rw [FinRHLState.normalize_rels]
  exact Finset.card_image_le (s := st.rels r)

/-- Normalization is the identity on already-canonical states. -/
theorem normalize_eq_self_of_isCanonical {sig : RHLSignature.{0, 0}} {st : FinRHLState sig}
    (hcan : st.IsCanonical) : st.normalize = st := by
  cases st with
  | mk uf rels =>
    dsimp only [normalize]
    congr 1
    funext r
    ext t
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨t₀, ht₀, rfl⟩
      have heq : normTuple uf r t₀ = t₀ := funext fun i ↦ hcan.2 r t₀ ht₀ i
      rwa [heq]
    · intro ht
      exact ⟨t, ht, funext fun i ↦ hcan.2 r t ht i⟩

/-- Normalization is idempotent on relation sets. -/
theorem normalize_normalize_rels {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) (r : sig.Rels) :
    st.normalize.normalize.rels r = st.normalize.rels r := by
  ext t
  simp only [normalize, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨t₀, ht₀, rfl⟩, rfl⟩
    refine ⟨t₀, ht₀, funext fun i ↦ Batteries.UnionFind.rootD_rootD.symm⟩
  · rintro ⟨t₀, ht₀, rfl⟩
    exact ⟨normTuple st.uf r t₀, ⟨t₀, ht₀, rfl⟩, funext fun i ↦ Batteries.UnionFind.rootD_rootD⟩

/-- Semantic RHL structure represented by `st`: each sort carrier consists of its canonical
representatives `ufRoots (st.uf s)`, and each relation holds on normalized tuples. -/
abbrev toRHLStructure {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) :
    RHLStructure.{0, 0, 0} sig where
  carrier s := { x : ℕ // x < (st.uf s).size ∧ (st.uf s).rootD x = x }
  interp r := { t | (fun i ↦ (t i).1) ∈ st.normalize.rels r }

/-- Normalizing a state preserves its represented RHL structure identically. -/
theorem toRHLStructure_normalize {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) :
    st.normalize.toRHLStructure = st.toRHLStructure := by
  dsimp only [toRHLStructure]
  congr 1
  funext r
  ext t
  simp only [normalize_normalize_rels]
  rfl

/-- Canonical representative of an in-bounds identifier in `st.toRHLStructure`. -/
@[expose]
def canonOf {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) (s : sig.Sorts)
    (x : ℕ) (hx : x < (st.uf s).size) : st.toRHLStructure.carrier s :=
  ⟨(st.uf s).rootD x, Batteries.UnionFind.rootD_lt.mpr hx, Batteries.UnionFind.rootD_rootD⟩

/-- Transport along a sort equality preserves the underlying numerical identifier. -/
theorem castSort_val {sig : RHLSignature.{0, 0}} {st : FinRHLState sig}
    {s₁ s₂ : sig.Sorts} (h : s₁ = s₂) (x : st.toRHLStructure.carrier s₁) :
    (castSort (M := st.toRHLStructure) h x).1 = x.1 := by
  cases h; rfl

end FinRHLState

/-- Monotone evolution relation between finite RHL states: sort sizes only grow, union-find
equivalence relations only coarsen, and existing tuples remain present after normalization. -/
structure Evolves {sig : RHLSignature.{0, 0}} (st₁ st₂ : FinRHLState sig) : Prop where
  /-- Active identifier ranges only grow. -/
  size_le : ∀ s, (st₁.uf s).size ≤ (st₂.uf s).size
  /-- Equivalence classes only merge. -/
  equiv_mono : ∀ s a b, (st₁.uf s).Equiv a b → (st₂.uf s).Equiv a b
  /-- All tuples remain present after normalization in `st₂`. -/
  rels_mono : ∀ r t, t ∈ st₁.rels r → FinRHLState.normTuple st₂.uf r t ∈ st₂.normalize.rels r

namespace Evolves

/-- Reflexivity of state evolution. -/
theorem refl {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) : Evolves st st where
  size_le _ := Nat.le_refl _
  equiv_mono _ _ _ h := h
  rels_mono _ t ht := Finset.mem_image.mpr ⟨t, ht, rfl⟩

/-- Transitivity of state evolution. -/
theorem trans {sig : RHLSignature.{0, 0}} {st₁ st₂ st₃ : FinRHLState sig}
    (h₁ : Evolves st₁ st₂) (h₂ : Evolves st₂ st₃) : Evolves st₁ st₃ where
  size_le s := Nat.le_trans (h₁.size_le s) (h₂.size_le s)
  equiv_mono s a b hab := h₂.equiv_mono s a b (h₁.equiv_mono s a b hab)
  rels_mono r t ht := by
    have h12 := h₁.rels_mono r t ht
    rcases Finset.mem_image.mp h12 with ⟨t', ht', heq⟩
    have h23 := h₂.rels_mono r t' ht'
    have hnorm : FinRHLState.normTuple st₃.uf r t' = FinRHLState.normTuple st₃.uf r t := by
      funext i
      have hi : (st₂.uf (sig.arity r)[i]).rootD (t' i) = (st₂.uf (sig.arity r)[i]).rootD (t i) :=
        congrFun heq i
      exact h₂.equiv_mono _ _ _ hi
    rwa [← hnorm]

/-- Normalization evolves a state monotonically (both directions). -/
theorem toNormalize {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) :
    Evolves st st.normalize where
  size_le _ := Nat.le_refl _
  equiv_mono _ _ _ h := h
  rels_mono r t ht := by
    refine Finset.mem_image.mpr ⟨FinRHLState.normTuple st.uf r t,
      Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
    funext i
    exact Batteries.UnionFind.rootD_rootD

/-- Reverse evolution from `st.normalize` back to `st`. -/
theorem fromNormalize {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) :
    Evolves st.normalize st where
  size_le _ := Nat.le_refl _
  equiv_mono _ _ _ h := h
  rels_mono r t ht := by
    rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, rfl⟩
    have h : FinRHLState.normTuple st.uf r (FinRHLState.normTuple st.uf r t₀) =
        FinRHLState.normTuple st.uf r t₀ := funext fun i ↦ Batteries.UnionFind.rootD_rootD
    rw [h]
    exact Finset.mem_image.mpr ⟨t₀, ht₀, rfl⟩

/-- Canonical homomorphism `st₁.toRHLStructure → st₂.toRHLStructure` induced by `Evolves`. -/
@[expose]
def toHom {sig : RHLSignature.{0, 0}} {st₁ st₂ : FinRHLState sig} (h : Evolves st₁ st₂) :
    RHLHom st₁.toRHLStructure st₂.toRHLStructure where
  toFun s x := st₂.canonOf s x.1 (Nat.lt_of_lt_of_le x.2.1 (h.size_le s))
  map_rel r t ht := by
    rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, heq⟩
    have hmem := h.rels_mono r t₀ ht₀
    have hfun : (fun i ↦ (st₂.canonOf (sig.arity r)[i] (t i).1
        (Nat.lt_of_lt_of_le (t i).2.1 (h.size_le _))).1) =
        FinRHLState.normTuple st₂.uf r t₀ := by
      funext i
      have hi : (st₁.uf (sig.arity r)[i]).rootD (t₀ i) = (t i).1 := congrFun heq i
      have heqv : (st₁.uf (sig.arity r)[i]).Equiv (t i).1 (t₀ i) := by
        simp only [Batteries.UnionFind.Equiv, (t i).2.2, hi]
      exact h.equiv_mono _ _ _ heqv
    change (fun i ↦ (st₂.canonOf (sig.arity r)[i] (t i).1 _).1) ∈ st₂.normalize.rels r
    rwa [hfun]

/-- Reflexive evolution induces the identity homomorphism. -/
theorem toHom_refl {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) :
    (Evolves.refl st).toHom = RHLHom.id st.toRHLStructure := by
  ext s x
  change (st.uf s).rootD x.1 = x.1
  exact x.2.2

/-- Transitive evolution induces homomorphism composition. -/
theorem toHom_trans {sig : RHLSignature.{0, 0}} {st₁ st₂ st₃ : FinRHLState sig}
    (h₁ : Evolves st₁ st₂) (h₂ : Evolves st₂ st₃) :
    (h₁.trans h₂).toHom = h₂.toHom.comp h₁.toHom := by
  ext s x
  exact (h₂.equiv_mono s ((st₂.uf s).rootD x.1) x.1 Batteries.UnionFind.equiv_rootD).symm

/-- `fromNormalize` is a left inverse to `toNormalize` on homomorphisms. -/
theorem toHom_fromNormalize_comp_toNormalize {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) :
    (Evolves.fromNormalize st).toHom.comp (Evolves.toNormalize st).toHom =
      RHLHom.id st.toRHLStructure := by
  ext s x
  simp only [RHLHom.comp_toFun, RHLHom.id_toFun, Evolves.toHom, FinRHLState.canonOf]
  exact (Batteries.UnionFind.rootD_rootD (self := st.uf s)).trans x.2.2

/-- `toNormalize` is a left inverse to `fromNormalize` on homomorphisms. -/
theorem toHom_toNormalize_comp_fromNormalize {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) :
    (Evolves.toNormalize st).toHom.comp (Evolves.fromNormalize st).toHom =
      RHLHom.id st.normalize.toRHLStructure := by
  ext s x
  simp only [RHLHom.comp_toFun, RHLHom.id_toFun, Evolves.toHom, FinRHLState.canonOf]
  exact (Batteries.UnionFind.rootD_rootD (self := st.uf s)).trans x.2.2

end Evolves

/-! ### Premise matching and conclusion application (`main.tex:244-267, 353-361`) -/

/-- Decidable satisfaction of an RHL atom under a raw numerical assignment `ρ : α → ℕ` in a
finite RHL state `st` (modulo `st.uf` and `st.normalize`). -/
def MatchesAtomNat {sig : RHLSignature.{0, 0}} {α : Type*} {varSort : α → sig.Sorts}
    (st : FinRHLState sig) (ρ : α → ℕ) : RHLAtom sig varSort → Prop
  | .rel r args _ =>
      FinRHLState.normTuple st.uf r (fun i ↦ ρ (args i)) ∈ st.normalize.rels r
  | .eq u v _ => (st.uf (varSort u)).Equiv (ρ u) (ρ v)
  | .sort v => ρ v < (st.uf (varSort v)).size

/-- Lift a well-bounded numerical assignment `ρ : α → ℕ` to a canonical assignment into
`st.toRHLStructure`. -/
@[expose]
def liftAssign {sig : RHLSignature.{0, 0}} {α : Type*} {varSort : α → sig.Sorts}
    (st : FinRHLState sig) (ρ : α → ℕ) (hρ : ∀ v, ρ v < (st.uf (varSort v)).size) :
    ∀ v : α, st.toRHLStructure.carrier (varSort v) :=
  fun v ↦ st.canonOf (varSort v) (ρ v) (hρ v)

/-- Equivalence between numerical atom matching and semantic satisfaction in `st.toRHLStructure`. -/
theorem matchesAtomNat_iff_satisfiesAtom {sig : RHLSignature.{0, 0}} {α : Type*}
    {varSort : α → sig.Sorts} (st : FinRHLState sig) (ρ : α → ℕ)
    (hρ : ∀ v, ρ v < (st.uf (varSort v)).size) (a : RHLAtom sig varSort) :
    MatchesAtomNat st ρ a ↔ SatisfiesAtom st.toRHLStructure (liftAssign st ρ hρ) a := by
  cases a with
  | rel r args hargs =>
    simp only [MatchesAtomNat, satisfiesAtom_rel]
    have hfun : (fun i ↦ (castSort (M := st.toRHLStructure) (hargs i)
        (liftAssign st ρ hρ (args i))).1) = FinRHLState.normTuple st.uf r (fun i ↦ ρ (args i)) := by
      funext i
      rw [FinRHLState.castSort_val]
      simp only [liftAssign, FinRHLState.canonOf, FinRHLState.normTuple]
      rw [hargs i]
    change _ ↔ (fun i ↦ (castSort (M := st.toRHLStructure) (hargs i)
      (liftAssign st ρ hρ (args i))).1) ∈ st.normalize.rels r
    rw [hfun]
  | eq u v heq =>
    simp only [MatchesAtomNat, satisfiesAtom_eq, Batteries.UnionFind.Equiv]
    constructor
    · intro h
      apply Subtype.ext
      rw [FinRHLState.castSort_val]
      simp only [liftAssign, FinRHLState.canonOf]
      rw [← heq]; exact h
    · intro h
      have hv := congrArg Subtype.val h
      rw [FinRHLState.castSort_val] at hv
      simp only [liftAssign, FinRHLState.canonOf] at hv
      rwa [← heq] at hv
  | sort v =>
    simp only [MatchesAtomNat, satisfiesAtom_sort, iff_true]
    exact hρ v

/-- Enumerate all canonical premise matches of a sequent `seq` in a finite RHL state `st`
(`main.tex:244-259`). -/
noncomputable def findMatches {sig : RHLSignature.{0, 0}}
    (st : FinRHLState sig) (seq : RHLSequent sig) : Finset (Fin seq.nPrem → ℕ) := by
  classical
  exact (Fintype.piFinset fun v : Fin seq.nPrem ↦ ufRoots (st.uf (seq.premSort v))).filter
    fun ρ ↦ ∀ a ∈ seq.premise, MatchesAtomNat st ρ a

/-- Exact characterization of `findMatches`: it enumerates precisely the canonical assignments
satisfying `seq.premise` (`main.tex:244-259`). -/
theorem mem_findMatches_iff {sig : RHLSignature.{0, 0}} (st : FinRHLState sig)
    (seq : RHLSequent sig) (ρ : Fin seq.nPrem → ℕ) :
    ρ ∈ findMatches st seq ↔
      (∀ v, ρ v ∈ ufRoots (st.uf (seq.premSort v))) ∧
      ∀ a ∈ seq.premise, MatchesAtomNat st ρ a := by
  classical
  change ρ ∈ (Fintype.piFinset fun v : Fin seq.nPrem ↦ ufRoots (st.uf (seq.premSort v))).filter
    (fun ρ ↦ ∀ a ∈ seq.premise, MatchesAtomNat st ρ a) ↔ _
  simp

/-- Predicate checking whether a premise match `ρ` already has a canonical witness extending it
to satisfy `seq.conclusion` in `st` (`main.tex:265-266`). -/
def HasCanonExtension {sig : RHLSignature.{0, 0}} (st : FinRHLState sig)
    (seq : RHLSequent sig) (ρ : Fin seq.nPrem → ℕ) : Prop :=
  ∃ τ : Fin seq.nExt → ℕ,
    (∀ w, τ w ∈ ufRoots (st.uf (seq.extSort w))) ∧
    ∀ a ∈ seq.conclusion, MatchesAtomNat st (Sum.elim ρ τ) a

/-- Push `k` fresh elements of sorts `sorts 0, ..., sorts (k-1)` into `uf`, returning the
updated union-find family and the fresh identifier allocated for each index. -/
@[expose]
def pushFreshVars {sig : RHLSignature.{0, 0}}
    (uf : sig.Sorts → Batteries.UnionFind) [DecidableEq sig.Sorts] :
    (n : ℕ) → (sorts : Fin n → sig.Sorts) →
      (sig.Sorts → Batteries.UnionFind) × (Fin n → ℕ)
  | 0, _ => (uf, Fin.elim0)
  | n + 1, sorts =>
      let prev := pushFreshVars uf n (fun i ↦ sorts i.castSucc)
      let sLast := sorts (Fin.last n)
      let freshId := (prev.1 sLast).size
      let uf' : sig.Sorts → Batteries.UnionFind := fun s ↦
        if s = sLast then (prev.1 s).push else prev.1 s
      (uf', Fin.snoc prev.2 freshId)

/-- Pushing zero fresh variables leaves the union-find family unchanged. -/
theorem pushFreshVars_nil {sig : RHLSignature.{0, 0}} (uf : sig.Sorts → Batteries.UnionFind)
    [DecidableEq sig.Sorts] (sorts : Fin 0 → sig.Sorts) :
    pushFreshVars uf 0 sorts = (uf, Fin.elim0) := rfl

/-- Pushing one fresh variable appends a fresh element to `uf (sorts 0)`. -/
theorem pushFreshVars_one {sig : RHLSignature.{0, 0}} (uf : sig.Sorts → Batteries.UnionFind)
    [DecidableEq sig.Sorts] (sorts : Fin 1 → sig.Sorts) :
    pushFreshVars uf 1 sorts =
      (fun s ↦ if s = sorts 0 then (uf s).push else uf s, fun _ ↦ (uf (sorts 0)).size) :=
  Prod.ext rfl (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)

private theorem pushFreshVars_spec {sig : RHLSignature.{0, 0}} [DecidableEq sig.Sorts]
    (uf : sig.Sorts → Batteries.UnionFind) (n : ℕ) (sorts : Fin n → sig.Sorts) :
    let res := pushFreshVars uf n sorts
    (∀ s, (uf s).size ≤ (res.1 s).size) ∧
    (∀ s a b, (uf s).Equiv a b ↔ (res.1 s).Equiv a b) ∧
    (∀ w : Fin n, res.2 w < (res.1 (sorts w)).size ∧ (uf (sorts w)).size ≤ res.2 w) ∧
    (∀ w₁ w₂ : Fin n, sorts w₁ = sorts w₂ → res.2 w₁ = res.2 w₂ → w₁ = w₂) ∧
    (∀ s (x : ℕ), x < (res.1 s).size →
      x < (uf s).size ∨ ∃ w : Fin n, sorts w = s ∧ res.2 w = x) := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ Nat.le_refl _, fun _ _ _ ↦ Iff.rfl, fun w ↦ Fin.elim0 w,
      fun w ↦ Fin.elim0 w, fun _ _ hx ↦ .inl hx⟩
  | succ n ih =>
    obtain ⟨ih_sz, ih_eq, ih_b, ih_inj, ih_cov⟩ := ih (fun i ↦ sorts i.castSucc)
    let prev := pushFreshVars uf n (fun i ↦ sorts i.castSucc)
    let sLast := sorts (Fin.last n)
    let uf' : sig.Sorts → Batteries.UnionFind := fun s ↦
      if s = sLast then (prev.1 s).push else prev.1 s
    have hsz_step : ∀ s, (prev.1 s).size ≤ (uf' s).size := fun s ↦ by
      dsimp only [uf']
      split_ifs
      · rw [Cslib.DataStructure.DisjointSet.UnionFind.size_push]; exact Nat.le_succ _
      · exact Nat.le_refl _
    have heq_step : ∀ s a b, (prev.1 s).Equiv a b ↔ (uf' s).Equiv a b := fun s a b ↦ by
      dsimp only [uf']
      split_ifs
      · exact Batteries.UnionFind.equiv_push.symm
      · exact Iff.rfl
    refine ⟨fun s ↦ Nat.le_trans (ih_sz s) (hsz_step s),
      fun s a b ↦ (ih_eq s a b).trans (heq_step s a b), ?_, ?_, ?_⟩
    · intro w
      refine Fin.lastCases ?_ ?_ w
      · simp only [pushFreshVars, Fin.snoc_last, ↓reduceIte,
          Cslib.DataStructure.DisjointSet.UnionFind.size_push]
        exact ⟨Nat.lt_succ_self _, ih_sz sLast⟩
      · intro i
        simp only [pushFreshVars, Fin.snoc_castSucc]
        exact ⟨Nat.lt_of_lt_of_le (ih_b i).1 (hsz_step _), (ih_b i).2⟩
    · intro w₁ w₂
      refine Fin.lastCases ?_ (fun i₁ ↦ ?_) w₁
      · refine Fin.lastCases (fun _ _ ↦ rfl) (fun i₂ hs' heq' ↦ ?_) w₂
        · simp only [pushFreshVars, Fin.snoc_last, Fin.snoc_castSucc] at heq'
          have hlt := (ih_b i₂).1
          rw [← hs', ← heq'] at hlt
          exact False.elim (Nat.lt_irrefl _ hlt)
      · refine Fin.lastCases (fun hs' heq' ↦ ?_) (fun i₂ hs' heq' ↦ ?_) w₂
        · simp only [pushFreshVars, Fin.snoc_last, Fin.snoc_castSucc] at heq'
          have hlt := (ih_b i₁).1
          rw [hs', heq'] at hlt
          exact False.elim (Nat.lt_irrefl _ hlt)
        · simp only [pushFreshVars, Fin.snoc_castSucc] at heq'
          exact congrArg Fin.castSucc (ih_inj i₁ i₂ hs' heq')
    · intro s x hx
      change x < (uf' s).size at hx
      by_cases hs : s = sLast
      · subst hs
        simp only [uf', ↓reduceIte, Cslib.DataStructure.DisjointSet.UnionFind.size_push] at hx
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
        · rcases ih_cov sLast x hlt with h0 | ⟨i, hsi, rfl⟩
          · exact .inl h0
          · exact .inr ⟨i.castSucc, hsi, by simp [pushFreshVars, Fin.snoc_castSucc]⟩
        · exact .inr ⟨Fin.last n, rfl, by simp [pushFreshVars, Fin.snoc_last, prev, sLast]⟩
      · simp only [uf', hs, ↓reduceIte] at hx
        rcases ih_cov s x hx with h0 | ⟨i, hsi, rfl⟩
        · exact .inl h0
        · exact .inr ⟨i.castSucc, hsi, by simp [pushFreshVars, Fin.snoc_castSucc]⟩

/-- Apply a single RHL atom from a conclusion under assignment `assign : α → ℕ`. -/
@[expose]
def applyConclusionAtom {sig : RHLSignature.{0, 0}}
    {α : Type*} {varSort : α → sig.Sorts} (st : FinRHLState sig)
    [DecidableEq sig.Sorts] [DecidableEq sig.Rels] (assign : α → ℕ) :
    RHLAtom sig varSort → FinRHLState sig
  | .rel r args _ =>
      { st with rels := fun r' ↦
          if h : r' = r then
            insert (fun i ↦ assign (args (Fin.cast (by subst h; rfl) i))) (st.rels r')
          else st.rels r' }
  | .eq u v _ =>
      let s := varSort u
      { st with uf := fun s' ↦
          if s' = s then ufUnionD (st.uf s') (assign u) (assign v) else st.uf s' }
  | .sort _ => st

/-- Action of `applyConclusionAtom` on a relation atom. -/
theorem applyConclusionAtom_rel {sig : RHLSignature.{0, 0}} {α : Type*} {varSort : α → sig.Sorts}
    (st : FinRHLState sig) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (assign : α → ℕ) (r : sig.Rels) (args : Fin (sig.arity r).length → α)
    (hargs : ∀ i, varSort (args i) = (sig.arity r)[i]) :
    applyConclusionAtom st assign (.rel r args hargs) =
      { st with rels := fun r' ↦
          if h : r' = r then
            insert (fun i ↦ assign (args (Fin.cast (by subst h; rfl) i))) (st.rels r')
          else st.rels r' } := rfl

/-- Action of `applyConclusionAtom` on an equality atom. -/
theorem applyConclusionAtom_eq {sig : RHLSignature.{0, 0}} {α : Type*} {varSort : α → sig.Sorts}
    (st : FinRHLState sig) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (assign : α → ℕ) (u v : α) (heq : varSort u = varSort v) :
    applyConclusionAtom st assign (.eq u v heq) =
      { st with uf := fun s' ↦
          if s' = varSort u then ufUnionD (st.uf s') (assign u) (assign v) else st.uf s' } := rfl

/-- Action of `applyConclusionAtom` on a sort atom. -/
theorem applyConclusionAtom_sort {sig : RHLSignature.{0, 0}} {α : Type*} {varSort : α → sig.Sorts}
    (st : FinRHLState sig) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (assign : α → ℕ) (v : α) :
    applyConclusionAtom st assign (.sort (varSort := varSort) v) = st := rfl

/-- Apply all atoms of a conclusion formula sequentially under `assign : α → ℕ`. -/
@[expose]
def applyConclusionAtoms {sig : RHLSignature.{0, 0}} {α : Type*} {varSort : α → sig.Sorts}
    (st : FinRHLState sig) [DecidableEq sig.Sorts] [DecidableEq sig.Rels] (assign : α → ℕ)
    (atoms : List (RHLAtom sig varSort)) : FinRHLState sig :=
  atoms.foldl (fun acc a ↦ applyConclusionAtom acc assign a) st

/-- Applying an empty conclusion list leaves the state unchanged. -/
theorem applyConclusionAtoms_nil {sig : RHLSignature.{0, 0}} {α : Type*} {varSort : α → sig.Sorts}
    (st : FinRHLState sig) [DecidableEq sig.Sorts] [DecidableEq sig.Rels] (assign : α → ℕ) :
    applyConclusionAtoms st assign ([] : List (RHLAtom sig varSort)) = st := rfl

/-- Applying a cons conclusion list applies the head atom followed by the tail. -/
theorem applyConclusionAtoms_cons {sig : RHLSignature.{0, 0}} {α : Type*} {varSort : α → sig.Sorts}
    (st : FinRHLState sig) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (assign : α → ℕ) (a : RHLAtom sig varSort) (rest : List (RHLAtom sig varSort)) :
    applyConclusionAtoms st assign (a :: rest) =
      applyConclusionAtoms (applyConclusionAtom st assign a) assign rest := rfl

private theorem applyConclusionAtom_spec {sig : RHLSignature.{0, 0}} [DecidableEq sig.Sorts]
    [DecidableEq sig.Rels] {α : Type*} {varSort : α → sig.Sorts} (st : FinRHLState sig)
    (hwf : st.WellFormed) (assign : α → ℕ)
    (hassign : ∀ x, assign x < (st.uf (varSort x)).size) (a : RHLAtom sig varSort) :
    let st' := applyConclusionAtom st assign a
    st'.WellFormed ∧ Evolves st st' ∧ (∀ s, (st'.uf s).size = (st.uf s).size) ∧
    (∀ s, ufNumClasses (st'.uf s) ≤ ufNumClasses (st.uf s)) ∧
    MatchesAtomNat st' assign a := by
  cases a with
  | rel r args hargs =>
    have hwf' : (applyConclusionAtom st assign (.rel r args hargs)).WellFormed := by
      intro r' t ht i
      simp only [applyConclusionAtom] at ht ⊢
      by_cases hr : r' = r
      · subst hr
        simp only [↓reduceDIte, Finset.mem_insert] at ht
        rcases ht with rfl | ht
        · have hb := hassign (args i)
          rwa [hargs i] at hb
        · exact hwf r' t ht i
      · simp only [hr, ↓reduceDIte] at ht
        exact hwf r' t ht i
    have hev : Evolves st (applyConclusionAtom st assign (.rel r args hargs)) :=
      { size_le := fun _ ↦ Nat.le_refl _
        equiv_mono := fun _ _ _ h ↦ h
        rels_mono := fun r' t ht ↦ by
          refine Finset.mem_image.mpr ⟨t, ?_, rfl⟩
          simp only [applyConclusionAtom]
          split_ifs
          · exact Finset.mem_insert_of_mem ht
          · exact ht }
    have hmat : MatchesAtomNat (applyConclusionAtom st assign (.rel r args hargs)) assign
        (.rel r args hargs) := by
      simp only [MatchesAtomNat, FinRHLState.normalize, applyConclusionAtom, ↓reduceDIte]
      exact Finset.mem_image.mpr ⟨fun i ↦ assign (args i), Finset.mem_insert_self _ _, rfl⟩
    exact ⟨hwf', hev, fun _ ↦ rfl, fun _ ↦ Nat.le_refl _, hmat⟩
  | eq u v heq =>
    have hsz : ∀ s, ((applyConclusionAtom st assign (.eq u v heq)).uf s).size = (st.uf s).size := by
      intro s; simp only [applyConclusionAtom]; split_ifs
      · exact ufUnionD_size _ _ _
      · rfl
    have hwf' : (applyConclusionAtom st assign (.eq u v heq)).WellFormed := by
      intro r' t ht i
      rw [hsz]
      exact hwf r' t ht i
    have heq_mono : ∀ s x y, (st.uf s).Equiv x y →
        ((applyConclusionAtom st assign (.eq u v heq)).uf s).Equiv x y := by
      intro s x y hxy
      simp only [applyConclusionAtom]
      split_ifs with hs
      · subst hs
        have hu := hassign u
        have hv : assign v < (st.uf (varSort u)).size := heq ▸ hassign v
        exact (ufUnionD_equiv hu hv).mpr (.inl hxy)
      · exact hxy
    have hev : Evolves st (applyConclusionAtom st assign (.eq u v heq)) :=
      { size_le := fun s ↦ Nat.le_of_eq (hsz s).symm
        equiv_mono := heq_mono
        rels_mono := fun r' t ht ↦ Finset.mem_image.mpr ⟨t, ht, rfl⟩ }
    have hmat : MatchesAtomNat (applyConclusionAtom st assign (.eq u v heq)) assign
        (.eq u v heq) := by
      simp only [MatchesAtomNat, applyConclusionAtom, ↓reduceIte]
      have hu := hassign u
      have hv : assign v < (st.uf (varSort u)).size := heq ▸ hassign v
      exact (ufUnionD_equiv hu hv).mpr
        (.inr (.inl ⟨Batteries.UnionFind.Equiv.rfl, Batteries.UnionFind.Equiv.rfl⟩))
    have hcls : ∀ s, ufNumClasses ((applyConclusionAtom st assign (.eq u v heq)).uf s) ≤
        ufNumClasses (st.uf s) := by
      intro s; simp only [applyConclusionAtom]; split_ifs
      · exact ufUnionD_numClasses_le _ _ _
      · exact Nat.le_refl _
    exact ⟨hwf', hev, hsz, hcls, hmat⟩
  | sort v =>
    exact ⟨hwf, Evolves.refl st, fun _ ↦ rfl, fun _ ↦ Nat.le_refl _, hassign v⟩

private theorem matchesAtomNat_mono {sig : RHLSignature.{0, 0}} {α : Type*}
    {varSort : α → sig.Sorts} {st₁ st₂ : FinRHLState sig} (h : Evolves st₁ st₂)
    {ρ : α → ℕ} {a : RHLAtom sig varSort} (ha : MatchesAtomNat st₁ ρ a) :
    MatchesAtomNat st₂ ρ a := by
  cases a with
  | rel r args _ =>
    rcases Finset.mem_image.mp ha with ⟨t₀, ht₀, heq⟩
    have hmem := h.rels_mono r t₀ ht₀
    have hfun : FinRHLState.normTuple st₂.uf r t₀ =
        FinRHLState.normTuple st₂.uf r (fun i ↦ ρ (args i)) := by
      funext i
      have hi : (st₁.uf (sig.arity r)[i]).Equiv (t₀ i) (ρ (args i)) := congrFun heq i
      exact h.equiv_mono _ _ _ hi
    change FinRHLState.normTuple st₂.uf r (fun i ↦ ρ (args i)) ∈ st₂.normalize.rels r
    rwa [← hfun]
  | eq u v _ => exact h.equiv_mono _ _ _ ha
  | sort v => exact Nat.lt_of_lt_of_le ha (h.size_le _)

/-- Soundness, well-formedness, size preservation, and class-count monotonicity of
`applyConclusionAtoms`. -/
theorem applyConclusionAtoms_spec {sig : RHLSignature.{0, 0}}
    {α : Type*} {varSort : α → sig.Sorts} (st : FinRHLState sig)
    [DecidableEq sig.Sorts] [DecidableEq sig.Rels] (hwf : st.WellFormed) (assign : α → ℕ)
    (hassign : ∀ x, assign x < (st.uf (varSort x)).size) (atoms : List (RHLAtom sig varSort)) :
    let st' := applyConclusionAtoms st assign atoms
    st'.WellFormed ∧ Evolves st st' ∧ (∀ s, (st'.uf s).size = (st.uf s).size) ∧
    (∀ s, ufNumClasses (st'.uf s) ≤ ufNumClasses (st.uf s)) ∧
    ∀ a ∈ atoms, MatchesAtomNat st' assign a := by
  induction atoms generalizing st with
  | nil =>
    exact ⟨hwf, Evolves.refl st, fun _ ↦ rfl, fun _ ↦ Nat.le_refl _,
      fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons a rest ih =>
    simp only [applyConclusionAtoms, List.foldl_cons]
    obtain ⟨hwf₁, hev₁, hsz₁, hcls₁, ha₁⟩ := applyConclusionAtom_spec st hwf assign hassign a
    obtain ⟨hwf₂, hev₂, hsz₂, hcls₂, hrest⟩ :=
      ih (applyConclusionAtom st assign a) hwf₁ (fun x ↦ by rw [hsz₁]; exact hassign x)
    refine ⟨hwf₂, hev₁.trans hev₂, fun s ↦ (hsz₂ s).trans (hsz₁ s),
      fun s ↦ Nat.le_trans (hcls₂ s) (hcls₁ s), fun b hb ↦ ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact matchesAtomNat_mono hev₂ ha₁
    · exact hrest b hb

/-- Apply a single matched sequent conclusion to `st`: if an extension already exists in `st`,
return `(st, false)`; otherwise allocate fresh IDs for existential variables and insert all
conclusion equalities and relation tuples, returning `(st', true)` (`main.tex:261-267, 358`). -/
@[expose]
noncomputable def applyConclusionMatch {sig : RHLSignature.{0, 0}}
    (st : FinRHLState sig) [DecidableEq sig.Sorts] [DecidableEq sig.Rels] (seq : RHLSequent sig)
    (ρ : Fin seq.nPrem → ℕ) : FinRHLState sig × Bool := by
  classical
  exact if HasCanonExtension st seq ρ then
    (st, false)
  else
    let pushed := pushFreshVars st.uf seq.nExt seq.extSort
    let st₁ : FinRHLState sig := { st with uf := pushed.1 }
    (applyConclusionAtoms st₁ (Sum.elim ρ pushed.2) seq.conclusion, true)

/-- If a canonical extension already exists, `applyConclusionMatch` is a no-op with `false`. -/
theorem applyConclusionMatch_of_hasCanonExtension {sig : RHLSignature.{0, 0}}
    {st : FinRHLState sig} {seq : RHLSequent sig}
    {ρ : Fin seq.nPrem → ℕ} (hex : HasCanonExtension st seq ρ)
    [DecidableEq sig.Sorts] [DecidableEq sig.Rels] :
    applyConclusionMatch st seq ρ = (st, false) := by
  classical simp only [applyConclusionMatch, hex, ↓reduceIte]

/-- If no canonical extension exists, `applyConclusionMatch` allocates fresh witnesses and
applies all conclusion atoms, returning `true`. -/
theorem applyConclusionMatch_of_not_hasCanonExtension {sig : RHLSignature.{0, 0}}
    {st : FinRHLState sig} {seq : RHLSequent sig}
    {ρ : Fin seq.nPrem → ℕ} (hex : ¬ HasCanonExtension st seq ρ)
    [DecidableEq sig.Sorts] [DecidableEq sig.Rels] :
    applyConclusionMatch st seq ρ =
      (applyConclusionAtoms { st with uf := (pushFreshVars st.uf seq.nExt seq.extSort).1 }
        (Sum.elim ρ (pushFreshVars st.uf seq.nExt seq.extSort).2) seq.conclusion, true) := by
  classical simp only [applyConclusionMatch, hex, ↓reduceIte]

/-- If `applyConclusionMatch` reports `false`, the state is unchanged and a canonical extension
already existed. -/
theorem applyConclusionMatch_eq_of_snd_false {sig : RHLSignature.{0, 0}}
    (st : FinRHLState sig) [DecidableEq sig.Sorts] [DecidableEq sig.Rels] {seq : RHLSequent sig}
    {ρ : Fin seq.nPrem → ℕ} (hf : (applyConclusionMatch st seq ρ).2 = false) :
    (applyConclusionMatch st seq ρ).1 = st ∧ HasCanonExtension st seq ρ := by
  by_cases hex : HasCanonExtension st seq ρ
  · rw [applyConclusionMatch_of_hasCanonExtension hex]; exact ⟨rfl, hex⟩
  · rw [applyConclusionMatch_of_not_hasCanonExtension hex] at hf; cases hf

/-- One full iteration of the naive RHL evaluation algorithm (`main.tex:216-241, 352-361`):
1. Match premises of all sequents in `T` against `st`.
2. Apply conclusions for all found matches sequentially, tracking `changed`.
3. Normalize all relations to canonical union-find representatives. -/
@[expose]
noncomputable def naiveRHLStep {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (st : FinRHLState sig) : FinRHLState sig × Bool :=
  let allMatches : List (Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) :=
    T.map fun seq ↦ ⟨seq, (findMatches st seq).toList⟩
  let applied := allMatches.foldl
    (fun (acc : FinRHLState sig × Bool) (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
      item.2.foldl
        (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
          let res := applyConclusionMatch acc'.1 item.1 ρ
          (res.1, acc'.2 || res.2))
        acc)
    (st, false)
  (applied.1.normalize, applied.2)

/-- Resulting normalized state after one `naiveRHLStep`. -/
theorem naiveRHLStep_fst {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (st : FinRHLState sig) :
    (naiveRHLStep T st).1 =
      ((T.map fun seq ↦ (⟨seq, (findMatches st seq).toList⟩ :
          Σ s : RHLSequent sig, List (Fin s.nPrem → ℕ))).foldl
        (fun (acc : FinRHLState sig × Bool) (item : Σ s : RHLSequent sig, List (Fin s.nPrem → ℕ)) ↦
          item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
            let res := applyConclusionMatch acc'.1 item.1 ρ; (res.1, acc'.2 || res.2))
            acc) (st, false)).1.normalize := rfl

/-- Change flag returned by one `naiveRHLStep`. -/
theorem naiveRHLStep_snd {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (st : FinRHLState sig) :
    (naiveRHLStep T st).2 =
      ((T.map fun seq ↦ (⟨seq, (findMatches st seq).toList⟩ :
          Σ s : RHLSequent sig, List (Fin s.nPrem → ℕ))).foldl
        (fun (acc : FinRHLState sig × Bool) (item : Σ s : RHLSequent sig, List (Fin s.nPrem → ℕ)) ↦
          item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
            let res := applyConclusionMatch acc'.1 item.1 ρ; (res.1, acc'.2 || res.2))
            acc) (st, false)).2 := rfl

/-- Helper: homomorphism extension across a single `applyConclusionAtom` step. -/
private theorem applyConclusionAtom_hom_ext {sig : RHLSignature.{0, 0}} [DecidableEq sig.Sorts]
    [DecidableEq sig.Rels] {α : Type*} {varSort : α → sig.Sorts} (st : FinRHLState sig)
    (hwf : st.WellFormed) (assign : α → ℕ)
    (hassign : ∀ x, assign x < (st.uf (varSort x)).size) (a : RHLAtom sig varSort)
    (N : RHLStructure.{0, 0, 0} sig) (h : RHLHom st.toRHLStructure N)
    (haN : SatisfiesAtom N (fun x ↦ h.toFun (varSort x) (st.canonOf (varSort x) (assign x)
      (hassign x))) a) :
    let st' := applyConclusionAtom st assign a
    have hev : Evolves st st' := (applyConclusionAtom_spec st hwf assign hassign a).2.1
    ∃! (h' : RHLHom st'.toRHLStructure N), h'.comp hev.toHom = h := by
  have hspec := applyConclusionAtom_spec st hwf assign hassign a
  set st' := applyConclusionAtom st assign a
  have hev : Evolves st st' := hspec.2.1
  have hsz : ∀ s, (st'.uf s).size = (st.uf s).size := hspec.2.2.1
  have hEq : ∀ s x y, (st'.uf s).Equiv x y →
      ∀ (hx : x < (st.uf s).size) (hy : y < (st.uf s).size),
        h.toFun s (st.canonOf s x hx) = h.toFun s (st.canonOf s y hy) := by
    intro s x y hxy hx hy
    cases a with
    | rel _ _ _ =>
      have hroot : (st.uf s).rootD x = (st.uf s).rootD y := hxy
      exact congrArg (h.toFun s) (Subtype.ext hroot)
    | sort _ =>
      have hroot : (st.uf s).rootD x = (st.uf s).rootD y := hxy
      exact congrArg (h.toFun s) (Subtype.ext hroot)
    | eq u v heq =>
      simp only [st', applyConclusionAtom] at hxy
      by_cases hs : s = varSort u
      · subst hs
        simp only [↓reduceIte] at hxy
        have hu := hassign u
        have hv : assign v < (st.uf (varSort u)).size := heq ▸ hassign v
        have huvN : h.toFun (varSort u) (st.canonOf (varSort u) (assign u) hu) =
            h.toFun (varSort u) (st.canonOf (varSort u) (assign v) hv) := by
          rw [satisfiesAtom_eq] at haN
          have h1 := hom_castSort h heq (st.canonOf (varSort u) (assign u) hu)
          have hcast_canon : ∀ {s₁ s₂ : sig.Sorts} (hs' : s₁ = s₂) (z : ℕ)
              (hz : z < (st.uf s₁).size),
              castSort (M := st.toRHLStructure) hs' (st.canonOf s₁ z hz) =
                st.canonOf s₂ z (hs' ▸ hz) := by
            rintro _ _ rfl _ _; rfl
          have h2 := hcast_canon heq (assign u) hu
          have h3 : h.toFun (varSort v) (st.canonOf (varSort v) (assign u) (heq ▸ hu)) =
              h.toFun (varSort v) (st.canonOf (varSort v) (assign v) (hassign v)) := by
            rw [← h2, h1]; exact haN
          have hfun_eq : ∀ {s₁ s₂ : sig.Sorts} (hs' : s₁ = s₂) (a' b' : ℕ)
              (ha' : a' < (st.uf s₁).size) (hb' : b' < (st.uf s₂).size),
              h.toFun s₂ (st.canonOf s₂ a' (hs' ▸ ha')) = h.toFun s₂ (st.canonOf s₂ b' hb') →
              h.toFun s₁ (st.canonOf s₁ a' ha') = h.toFun s₁ (st.canonOf s₁ b' (hs' ▸ hb')) := by
            rintro _ _ rfl _ _ _ _ hh; exact hh
          exact hfun_eq heq (assign u) (assign v) hu (hassign v) h3
        rcases (ufUnionD_equiv hu hv).mp hxy with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact congrArg (h.toFun (varSort u)) (Subtype.ext h0)
        · have e1 : h.toFun _ (st.canonOf _ x hx) = h.toFun _ (st.canonOf _ (assign u) hu) :=
            congrArg (h.toFun _) (Subtype.ext h1)
          have e2 : h.toFun _ (st.canonOf _ (assign v) hv) = h.toFun _ (st.canonOf _ y hy) :=
            congrArg (h.toFun _) (Subtype.ext h2)
          exact e1.trans (huvN.trans e2)
        · have e1 : h.toFun _ (st.canonOf _ x hx) = h.toFun _ (st.canonOf _ (assign v) hv) :=
            congrArg (h.toFun _) (Subtype.ext h1)
          have e2 : h.toFun _ (st.canonOf _ (assign u) hu) = h.toFun _ (st.canonOf _ y hy) :=
            congrArg (h.toFun _) (Subtype.ext h2)
          exact e1.trans (huvN.symm.trans e2)
      · simp only [hs, ↓reduceIte] at hxy
        exact congrArg (h.toFun s) (Subtype.ext hxy)
  let h' : RHLHom st'.toRHLStructure N :=
    { toFun := fun s x ↦ h.toFun s (st.canonOf s x.1 (by rw [← hsz s]; exact x.2.1))
      map_rel := fun r t ht ↦ by
        rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, heq⟩
        have hagree : (fun i ↦ h.toFun (sig.arity r)[i]
            (st.canonOf _ (t i).1 (by rw [← hsz]; exact (t i).2.1))) =
            (fun i ↦ h.toFun (sig.arity r)[i]
              (st.canonOf _ (t₀ i) (by rw [← hsz]; exact hspec.1 r t₀ ht₀ i))) := by
          funext i
          refine hEq (sig.arity r)[i] (t i).1 (t₀ i) ?_ _ _
          have hi : (st'.uf (sig.arity r)[i]).rootD (t₀ i) = (t i).1 := congrFun heq i
          simp only [Batteries.UnionFind.Equiv, (t i).2.2, hi]
        rw [hagree]
        cases a with
        | eq _ _ _ =>
          exact h.map_rel r (fun i ↦ st.canonOf _ (t₀ i) (hwf r t₀ ht₀ i))
            (Finset.mem_image.mpr ⟨t₀, ht₀, rfl⟩)
        | sort _ =>
          exact h.map_rel r (fun i ↦ st.canonOf _ (t₀ i) (hwf r t₀ ht₀ i))
            (Finset.mem_image.mpr ⟨t₀, ht₀, rfl⟩)
        | rel r₀ args hargs =>
          simp only [st', applyConclusionAtom] at ht₀
          by_cases hr : r = r₀
          · subst hr
            simp only [↓reduceDIte, Finset.mem_insert] at ht₀
            rcases ht₀ with rfl | ht₀
            · rw [satisfiesAtom_rel] at haN
              have hfun_i :
                  (fun i ↦ h.toFun (sig.arity r)[i]
                    (st.canonOf (sig.arity r)[i] (assign (args (Fin.cast rfl i)))
                      (by rw [← hargs i]; exact hassign (args i)))) =
                  (fun i ↦ castSort (M := N) (hargs i)
                    (h.toFun (varSort (args i))
                      (st.canonOf (varSort (args i)) (assign (args i)) (hassign (args i))))) := by
                funext i
                rw [← hom_castSort h (hargs i)]
                congr 1
                apply Subtype.ext
                rw [FinRHLState.castSort_val]
                simp only [FinRHLState.canonOf, Fin.cast_refl]
                rw [hargs i]
                rfl
              rwa [hfun_i]
            · exact h.map_rel r (fun i ↦ st.canonOf _ (t₀ i) (hwf r t₀ ht₀ i))
                (Finset.mem_image.mpr ⟨t₀, ht₀, rfl⟩)
          · simp only [hr, ↓reduceDIte] at ht₀
            exact h.map_rel r (fun i ↦ st.canonOf _ (t₀ i) (hwf r t₀ ht₀ i))
              (Finset.mem_image.mpr ⟨t₀, ht₀, rfl⟩) }
  refine ⟨h', ?_, ?_⟩
  · ext s x
    have hx' : x.1 < (st'.uf s).size := by rw [hsz s]; exact x.2.1
    have hrx : (st'.uf s).rootD x.1 < (st.uf s).size :=
      Nat.lt_of_lt_of_eq (Batteries.UnionFind.rootD_lt.mpr hx') (hsz s)
    exact (hEq s ((st'.uf s).rootD x.1) x.1 Batteries.UnionFind.equiv_rootD hrx x.2.1).trans
      (congrArg (h.toFun s) (Subtype.ext x.2.2))
  · intro g hg
    ext s x
    have hxlt : x.1 < (st.uf s).size := by rw [← hsz s]; exact x.2.1
    have hgx := congrFun (congrFun (congrArg RHLHom.toFun hg) s) (st.canonOf s x.1 hxlt)
    simp only [RHLHom.comp_toFun, Evolves.toHom] at hgx
    have hcanon : st'.canonOf s (st.canonOf s x.1 hxlt).1
        (Nat.lt_of_lt_of_le (st.canonOf s x.1 hxlt).2.1 (hev.size_le s)) = x := by
      apply Subtype.ext
      have h1 : (st'.uf s).Equiv ((st.uf s).rootD x.1) x.1 :=
        hev.equiv_mono s _ _ Batteries.UnionFind.equiv_rootD
      exact Eq.trans h1 x.2.2
    rw [hcanon] at hgx
    exact hgx

private theorem applyConclusionAtoms_hom_ext {sig : RHLSignature.{0, 0}} [DecidableEq sig.Sorts]
    [DecidableEq sig.Rels] {α : Type*} {varSort : α → sig.Sorts} (st : FinRHLState sig)
    (hwf : st.WellFormed) (assign : α → ℕ)
    (hassign : ∀ x, assign x < (st.uf (varSort x)).size) (atoms : List (RHLAtom sig varSort))
    (N : RHLStructure.{0, 0, 0} sig) (h : RHLHom st.toRHLStructure N)
    (hN : SatisfiesFormula N (fun x ↦ h.toFun (varSort x) (st.canonOf (varSort x) (assign x)
      (hassign x))) atoms) :
    ∀ (hev : Evolves st (applyConclusionAtoms st assign atoms)),
      ∃! (h' : RHLHom (applyConclusionAtoms st assign atoms).toRHLStructure N),
        h'.comp hev.toHom = h := by
  induction atoms generalizing st with
  | nil =>
    intro hev
    change Evolves st st at hev
    change ∃! (h' : RHLHom st.toRHLStructure N), h'.comp hev.toHom = h
    refine ⟨h, by dsimp only; rw [Subsingleton.elim hev (Evolves.refl st), Evolves.toHom_refl,
      RHLHom.comp_id],
      fun g hg ↦ ?_⟩
    dsimp only at hg
    rwa [Subsingleton.elim hev (Evolves.refl st), Evolves.toHom_refl, RHLHom.comp_id] at hg
  | cons a rest ih =>
    intro hev
    change Evolves st (applyConclusionAtoms (applyConclusionAtom st assign a) assign rest) at hev
    change ∃! (h' : RHLHom
        (applyConclusionAtoms (applyConclusionAtom st assign a) assign rest).toRHLStructure N),
      h'.comp hev.toHom = h
    have hspec₁ := applyConclusionAtom_spec st hwf assign hassign a
    have haN : SatisfiesAtom N (fun x ↦ h.toFun (varSort x)
        (st.canonOf (varSort x) (assign x) (hassign x))) a :=
      (satisfiesFormula_iff _ _ _).mp hN a List.mem_cons_self
    obtain ⟨h₁, hh₁, hh₁_uniq⟩ :=
      applyConclusionAtom_hom_ext st hwf assign hassign a N h haN
    have hassign₁ : ∀ x, assign x < ((applyConclusionAtom st assign a).uf (varSort x)).size :=
      fun x ↦ by rw [hspec₁.2.2.1]; exact hassign x
    have hrestN : SatisfiesFormula N (fun x ↦ h₁.toFun (varSort x)
        ((applyConclusionAtom st assign a).canonOf (varSort x) (assign x) (hassign₁ x))) rest := by
      rw [satisfiesFormula_iff]
      intro b hb
      have hbN := (satisfiesFormula_iff _ _ _).mp hN b (List.mem_cons_of_mem _ hb)
      convert hbN using 1
      funext x
      have hx := congrFun (congrFun (congrArg RHLHom.toFun hh₁) (varSort x))
        (st.canonOf (varSort x) (assign x) (hassign x))
      simp only [RHLHom.comp_toFun, Evolves.toHom] at hx
      rw [← hx]
      congr 1
      apply Subtype.ext
      exact (hspec₁.2.1.equiv_mono (varSort x) _ _ Batteries.UnionFind.equiv_rootD).symm
    have hev₂ : Evolves (applyConclusionAtom st assign a)
        (applyConclusionAtoms (applyConclusionAtom st assign a) assign rest) :=
      (applyConclusionAtoms_spec _ hspec₁.1 assign hassign₁ rest).2.1
    obtain ⟨h₂, hh₂, hh₂_uniq⟩ :=
      ih (applyConclusionAtom st assign a) hspec₁.1 hassign₁ h₁ hrestN hev₂
    have hev_eq : hev = hspec₁.2.1.trans hev₂ := Subsingleton.elim _ _
    refine ⟨h₂, ?_, ?_⟩
    · dsimp only
      rw [hev_eq, Evolves.toHom_trans hspec₁.2.1 hev₂, ← RHLHom.comp_assoc, hh₂, hh₁]
    · intro g hg
      rw [hev_eq, Evolves.toHom_trans hspec₁.2.1 hev₂, ← RHLHom.comp_assoc] at hg
      have hg₁ := hh₁_uniq (g.comp hev₂.toHom) hg
      exact hh₂_uniq g hg₁

/-- Homomorphism extension across `applyConclusionMatch`: for any target model `N ⊨ T`,
any homomorphism `h : st.toRHLStructure → N` extends across `applyConclusionMatch` — and
*uniquely* when `T` is strong (`main.tex:193-199`). -/
theorem applyConclusionMatch_spec {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (st : FinRHLState sig)
    (hwf : st.WellFormed) (seq : RHLSequent sig) (hseq : seq ∈ T)
    (ρ : Fin seq.nPrem → ℕ) (hρb : ∀ v, ρ v < (st.uf (seq.premSort v)).size)
    (hρm : ∀ a ∈ seq.premise, MatchesAtomNat st ρ a) :
    (applyConclusionMatch st seq ρ).1.WellFormed ∧ Evolves st (applyConclusionMatch st seq ρ).1 ∧
    ∀ (hev : Evolves st (applyConclusionMatch st seq ρ).1) (N : RHLStructure.{0, 0, 0} sig),
      SatisfiesTheory N T →
      ∀ (h : RHLHom st.toRHLStructure N),
        (∃ h' : RHLHom (applyConclusionMatch st seq ρ).1.toRHLStructure N, h'.comp hev.toHom = h) ∧
        (IsStrongTheory.{0, 0, 0} T →
          ∀ h₁ h₂ : RHLHom (applyConclusionMatch st seq ρ).1.toRHLStructure N,
            h₁.comp hev.toHom = h → h₂.comp hev.toHom = h → h₁ = h₂) := by
  classical
  by_cases hex : HasCanonExtension st seq ρ
  · have hres : applyConclusionMatch st seq ρ = (st, false) := by
      simp only [applyConclusionMatch, hex, ↓reduceIte]
    rw [hres]
    refine ⟨hwf, Evolves.refl st, fun hev N _ h ↦
      ⟨⟨h, by rw [Subsingleton.elim hev (Evolves.refl st), Evolves.toHom_refl, RHLHom.comp_id]⟩,
      fun _ h₁ h₂ e₁ e₂ ↦ ?_⟩⟩
    rw [Subsingleton.elim hev (Evolves.refl st), Evolves.toHom_refl, RHLHom.comp_id] at e₁ e₂
    exact e₁.trans e₂.symm
  · let pushed := pushFreshVars st.uf seq.nExt seq.extSort
    let st₁ : FinRHLState sig := { st with uf := pushed.1 }
    have hres : applyConclusionMatch st seq ρ =
        (applyConclusionAtoms st₁ (Sum.elim ρ pushed.2) seq.conclusion, true) := by
      simp only [applyConclusionMatch, hex, ↓reduceIte, st₁, pushed]
    rw [hres]
    have hp := pushFreshVars_spec st.uf seq.nExt seq.extSort
    have hwf₁ : st₁.WellFormed := fun r t ht i ↦
      Nat.lt_of_lt_of_le (hwf r t ht i) (hp.1 _)
    have hev₁ : Evolves st st₁ :=
      { size_le := hp.1
        equiv_mono := fun s a b hab ↦ (hp.2.1 s a b).mp hab
        rels_mono := fun r t ht ↦ Finset.mem_image.mpr ⟨t, ht, rfl⟩ }
    have hassign₁ : ∀ x,
      Sum.elim ρ pushed.2 x < (st₁.uf (Sum.elim seq.premSort seq.extSort x)).size := by
      intro x; cases x with
      | inl v => exact Nat.lt_of_lt_of_le (hρb v) (hp.1 _)
      | inr w => exact (hp.2.2.1 w).1
    have hspec₂ := applyConclusionAtoms_spec st₁ hwf₁ (Sum.elim ρ pushed.2) hassign₁ seq.conclusion
    have hev_pf : Evolves st (applyConclusionAtoms st₁ (Sum.elim ρ pushed.2) seq.conclusion) :=
      hev₁.trans hspec₂.2.1
    refine ⟨hspec₂.1, hev_pf, fun hev N hN h ↦ ?_⟩
    have hev_eq : hev = hev₁.trans hspec₂.2.1 := Subsingleton.elim _ _
    have hρN : SatisfiesFormula N
        (fun v ↦ h.toFun (seq.premSort v) (st.canonOf (seq.premSort v) (ρ v) (hρb v)))
        seq.premise := by
      have hst : SatisfiesFormula st.toRHLStructure (liftAssign st ρ hρb) seq.premise := by
        rw [satisfiesFormula_iff]
        intro a ha
        exact (matchesAtomNat_iff_satisfiesAtom st ρ hρb a).mp (hρm a ha)
      exact hst.map h
    have mkPushHom : ∀ (τ : ∀ w : Fin seq.nExt, N.carrier (seq.extSort w)),
        { h₁ : RHLHom st₁.toRHLStructure N //
          h₁.comp hev₁.toHom = h ∧
          ∀ w, h₁.toFun (seq.extSort w) (st₁.canonOf (seq.extSort w) (pushed.2 w) (hp.2.2.1 w).1) =
            τ w } := by
      intro τ
      have hroot_push : ∀ s z, (st₁.uf s).rootD z = (st.uf s).rootD z := by
        have hr_eq : ∀ (u : sig.Sorts → Batteries.UnionFind) (m : ℕ)
            (ss : Fin m → sig.Sorts) (s₀ : sig.Sorts) (z : ℕ),
            ((pushFreshVars u m ss).1 s₀).rootD z = (u s₀).rootD z := by
          intro u m
          induction m with
          | zero => intro _ _ _; rfl
          | succ m ihm =>
            intro ss s₀ z
            simp only [pushFreshVars]
            split_ifs
            · rw [Batteries.UnionFind.root_push]; exact ihm _ _ _
            · exact ihm _ _ _
        exact hr_eq st.uf seq.nExt seq.extSort
      let f : (s : sig.Sorts) → st₁.toRHLStructure.carrier s → N.carrier s := fun s x ↦
        if hx : x.1 < (st.uf s).size then
          h.toFun s (st.canonOf s x.1 hx)
        else
          have hexw : ∃ w : Fin seq.nExt, seq.extSort w = s ∧ pushed.2 w = x.1 :=
            (hp.2.2.2.2 s x.1 x.2.1).resolve_left hx
          castSort hexw.choose_spec.1 (τ hexw.choose)
      have hf_old : ∀ s (x : ℕ) (hx : x < (st.uf s).size),
          f s (st₁.canonOf s x (Nat.lt_of_lt_of_le hx (hp.1 s))) =
            h.toFun s (st.canonOf s x hx) := by
        intro s x hx
        have hroot_lt : (st₁.uf s).rootD x < (st.uf s).size := by
          rw [hroot_push]; exact Batteries.UnionFind.rootD_lt.mpr hx
        simp only [f, FinRHLState.canonOf, hroot_lt, ↓reduceDIte]
        congr 1
        apply Subtype.ext
        have h1 : (st₁.uf s).Equiv ((st₁.uf s).rootD x) x := Batteries.UnionFind.equiv_rootD
        exact (hp.2.1 s _ _).mpr h1
      have hf_new : ∀ w : Fin seq.nExt,
          f (seq.extSort w) (st₁.canonOf (seq.extSort w) (pushed.2 w) (hp.2.2.1 w).1) = τ w := by
        intro w
        have hge := (hp.2.2.1 w).2
        have hroot_w : (st₁.uf (seq.extSort w)).rootD (pushed.2 w) = pushed.2 w := by
          rw [hroot_push, Batteries.UnionFind.rootD]
          split_ifs with hlt
          · exact False.elim (Nat.not_lt.mpr hge hlt)
          · rfl
        have hnotlt :
            ¬ (st₁.uf (seq.extSort w)).rootD (pushed.2 w) < (st.uf (seq.extSort w)).size := by
          rw [hroot_w]; exact Nat.not_lt.mpr hge
        simp only [f, FinRHLState.canonOf, hnotlt, ↓reduceDIte]
        generalize_proofs hexw
        have hweq : hexw.choose = w :=
          hp.2.2.2.1 hexw.choose w hexw.choose_spec.1 (hexw.choose_spec.2.trans hroot_w)
        have hgen : ∀ (w' : Fin seq.nExt) (hw' : w' = w)
            (hs : seq.extSort w' = seq.extSort w), castSort (M := N) hs (τ w') = τ w := by
          rintro _ rfl _; rfl
        exact hgen hexw.choose hweq _
      refine ⟨⟨f, fun r t ht ↦ ?_⟩, ?_, hf_new⟩
      · rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, heq⟩
        have hfun : (fun i ↦ f (sig.arity r)[i] (t i)) =
            (fun i ↦ h.toFun (sig.arity r)[i] (st.canonOf _ (t₀ i) (hwf r t₀ ht₀ i))) := by
          funext i
          have hti : t i = st₁.canonOf (sig.arity r)[i] (t₀ i)
              (Nat.lt_of_lt_of_le (hwf r t₀ ht₀ i) (hp.1 _)) :=
            Subtype.ext (congrFun heq i).symm
          rw [hti, hf_old _ _ (hwf r t₀ ht₀ i)]
        rw [hfun]
        exact h.map_rel r (fun i ↦ st.canonOf _ (t₀ i) (hwf r t₀ ht₀ i))
          (Finset.mem_image.mpr ⟨t₀, ht₀, rfl⟩)
      · ext s x
        exact (hf_old s x.1 x.2.1).trans (congrArg (h.toFun s) (Subtype.ext x.2.2))
    constructor
    · obtain ⟨τ, hτ⟩ :=
      (satisfiesSequent_iff N seq).mp ((satisfiesTheory_iff N T).mp hN seq hseq) _ hρN
      obtain ⟨h₁, hh₁_comp, hh₁_new⟩ := mkPushHom τ
      have hconcN : SatisfiesFormula N (fun x ↦ h₁.toFun (Sum.elim seq.premSort seq.extSort x)
          (st₁.canonOf _ (Sum.elim ρ pushed.2 x) (hassign₁ x))) seq.conclusion := by
        convert hτ using 1
        funext x
        cases x with
        | inl v =>
          rw [combineAssign_inl]
          have hv := congrFun (congrFun (congrArg RHLHom.toFun hh₁_comp) (seq.premSort v))
            (st.canonOf (seq.premSort v) (ρ v) (hρb v))
          simp only [RHLHom.comp_toFun, Evolves.toHom] at hv
          rw [← hv]
          congr 1
          apply Subtype.ext
          exact (hev₁.equiv_mono (seq.premSort v) _ _ Batteries.UnionFind.equiv_rootD).symm
        | inr w => exact hh₁_new w
      obtain ⟨h₂, hh₂, _⟩ :=
        applyConclusionAtoms_hom_ext st₁ hwf₁ (Sum.elim ρ pushed.2) hassign₁ seq.conclusion N h₁
          hconcN hspec₂.2.1
      exact ⟨h₂, by rw [hev_eq, Evolves.toHom_trans hev₁ hspec₂.2.1, ← RHLHom.comp_assoc, hh₂,
        hh₁_comp]⟩
    · intro hstrong hA hB heA heB
      let st₂ := applyConclusionAtoms st₁ (Sum.elim ρ pushed.2) seq.conclusion
      have hwb : ∀ w, pushed.2 w < (st₂.uf (seq.extSort w)).size := fun w ↦ by
        rw [hspec₂.2.2.1]; exact (hp.2.2.1 w).1
      let τOf (g : RHLHom st₂.toRHLStructure N) : ∀ w, N.carrier (seq.extSort w) :=
        fun w ↦ g.toFun (seq.extSort w) (st₂.canonOf (seq.extSort w) (pushed.2 w) (hwb w))
      have hsat : ∀ (g : RHLHom st₂.toRHLStructure N), g.comp hev.toHom = h →
          SatisfiesFormula N (combineAssign
            (fun v ↦ h.toFun (seq.premSort v) (st.canonOf (seq.premSort v) (ρ v) (hρb v)))
            (τOf g)) seq.conclusion := by
        intro g hg
        have hst' : SatisfiesFormula st₂.toRHLStructure
            (liftAssign st₂ (Sum.elim ρ pushed.2) (fun x ↦ by rw [hspec₂.2.2.1]; exact hassign₁ x))
            seq.conclusion := (satisfiesFormula_iff _ _ _).mpr fun a ha ↦
          (matchesAtomNat_iff_satisfiesAtom _ _ _ a).mp (hspec₂.2.2.2.2 a ha)
        convert hst'.map g using 1
        funext x; cases x with
        | inl v =>
          rw [combineAssign_inl]
          have hv := congrFun (congrFun (congrArg RHLHom.toFun hg) (seq.premSort v))
            (st.canonOf (seq.premSort v) (ρ v) (hρb v))
          simp only [RHLHom.comp_toFun, Evolves.toHom] at hv
          rw [← hv]; congr 1; apply Subtype.ext
          exact hev.equiv_mono (seq.premSort v) _ _ Batteries.UnionFind.equiv_rootD
        | inr w => rfl
      have hτeq : τOf hA = τOf hB :=
        (isStrongTheory_iff T).mp hstrong N hN seq hseq _ hρN (τOf hA) (τOf hB)
          (hsat hA heA) (hsat hB heB)
      obtain ⟨h₁, hh₁_comp, hh₁_new⟩ := mkPushHom (τOf hA)
      have hconcN : SatisfiesFormula N (fun x ↦ h₁.toFun (Sum.elim seq.premSort seq.extSort x)
          (st₁.canonOf _ (Sum.elim ρ pushed.2 x) (hassign₁ x))) seq.conclusion := by
        convert hsat hA heA using 1
        funext x; cases x with
        | inl v =>
          rw [combineAssign_inl]
          have hv := congrFun (congrFun (congrArg RHLHom.toFun hh₁_comp) (seq.premSort v))
            (st.canonOf (seq.premSort v) (ρ v) (hρb v))
          simp only [RHLHom.comp_toFun, Evolves.toHom] at hv
          rw [← hv]; congr 1; apply Subtype.ext
          exact (hev₁.equiv_mono (seq.premSort v) _ _ Batteries.UnionFind.equiv_rootD).symm
        | inr w => exact hh₁_new w
      have hagree₁ : ∀ (g : RHLHom st₂.toRHLStructure N), g.comp hev.toHom = h →
          (∀ w, τOf g w = τOf hA w) → g.comp hspec₂.2.1.toHom = h₁ := by
        intro g hg hgw
        ext s x
        by_cases hx : x.1 < (st.uf s).size
        · have hx1 := congrFun (congrFun (congrArg RHLHom.toFun hg) s) (st.canonOf s x.1 hx)
          have hx2 := congrFun (congrFun (congrArg RHLHom.toFun hh₁_comp) s) (st.canonOf s x.1 hx)
          simp only [RHLHom.comp_toFun, Evolves.toHom] at hx1 hx2 ⊢
          have hcanon₁ : st₁.canonOf s (st.canonOf s x.1 hx).1
              (Nat.lt_of_lt_of_le (st.canonOf s x.1 hx).2.1 (hev₁.size_le s)) = x :=
            Subtype.ext (Eq.trans
              ((hp.2.1 s ((st.uf s).rootD x.1) x.1).mp Batteries.UnionFind.equiv_rootD) x.2.2)
          have hcanon₂ : st₂.canonOf s (st.canonOf s x.1 hx).1
                (Nat.lt_of_lt_of_le (st.canonOf s x.1 hx).2.1 (hev.size_le s)) =
              st₂.canonOf s x.1 (Nat.lt_of_lt_of_le x.2.1 (hspec₂.2.1.size_le s)) :=
            Subtype.ext (hev.equiv_mono s _ _ Batteries.UnionFind.equiv_rootD)
          rw [← hcanon₂, hx1, ← hx2, hcanon₁]
        · obtain ⟨w, rfl, hwx⟩ := (hp.2.2.2.2 s x.1 x.2.1).resolve_left hx
          have hxw : st₁.canonOf (seq.extSort w) (pushed.2 w) (hp.2.2.1 w).1 = x := by
            apply Subtype.ext; dsimp only [FinRHLState.canonOf]; rw [hwx]; exact x.2.2
          rw [← hxw, hh₁_new w]
          simp only [RHLHom.comp_toFun, Evolves.toHom]
          have hc : st₂.canonOf (seq.extSort w)
              (st₁.canonOf (seq.extSort w) (pushed.2 w) (hp.2.2.1 w).1).1
              (Nat.lt_of_lt_of_le (st₁.canonOf (seq.extSort w) (pushed.2 w) (hp.2.2.1 w).1).2.1
                (hspec₂.2.1.size_le (seq.extSort w))) =
              st₂.canonOf (seq.extSort w) (pushed.2 w) (hwb w) :=
            Subtype.ext (hspec₂.2.1.equiv_mono _ _ _ Batteries.UnionFind.equiv_rootD)
          rw [hc]
          exact hgw w
      obtain ⟨h₂, _, hh₂_uniq⟩ :=
        applyConclusionAtoms_hom_ext st₁ hwf₁ (Sum.elim ρ pushed.2) hassign₁ seq.conclusion N h₁
          hconcN hspec₂.2.1
      exact (hh₂_uniq hA (hagree₁ hA heA (fun _ ↦ rfl))).trans
        (hh₂_uniq hB (hagree₁ hB heB (fun w ↦ (congrFun hτeq w).symm))).symm

/-- Specification of one `naiveRHLStep` iteration: preserves well-formedness & canonicality,
evolves monotonically, extends homomorphisms (uniquely for strong theories), and implies
full theory satisfaction upon fixpoint (`changed = false`) (`main.tex:193-199, 352-361`). -/
theorem naiveRHLStep_spec {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (st : FinRHLState sig) (hwf : st.WellFormed) :
    (naiveRHLStep T st).1.IsCanonical ∧ Evolves st (naiveRHLStep T st).1 ∧
    ((naiveRHLStep T st).2 = false → SatisfiesTheory (naiveRHLStep T st).1.toRHLStructure T) ∧
    ∀ (hev : Evolves st (naiveRHLStep T st).1) (N : RHLStructure.{0, 0, 0} sig),
      SatisfiesTheory N T →
      ∀ (h : RHLHom st.toRHLStructure N),
        (∃ h' : RHLHom (naiveRHLStep T st).1.toRHLStructure N, h'.comp hev.toHom = h) ∧
        (IsStrongTheory.{0, 0, 0} T →
          ∀ h₁ h₂ : RHLHom (naiveRHLStep T st).1.toRHLStructure N,
            h₁.comp hev.toHom = h → h₂.comp hev.toHom = h → h₁ = h₂) := by
  let stepInner (seq : RHLSequent sig) (ms : List (Fin seq.nPrem → ℕ))
      (init : FinRHLState sig × Bool) : FinRHLState sig × Bool :=
    ms.foldl (fun acc' ρ ↦ let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) init
  let stepOuter (items : List (Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)))
      (init : FinRHLState sig × Bool) : FinRHLState sig × Bool :=
    items.foldl (fun acc item ↦ stepInner item.1 item.2 acc) init
  have hinner : ∀ (seq : RHLSequent sig) (hseq : seq ∈ T) (ms : List (Fin seq.nPrem → ℕ))
      (hms : ∀ ρ ∈ ms, (∀ v, ρ v < (st.uf (seq.premSort v)).size) ∧
        ∀ a ∈ seq.premise, MatchesAtomNat st ρ a)
      (cur : FinRHLState sig) (b : Bool) (hcur_wf : cur.WellFormed) (hcur_ev : Evolves st cur),
      let r := stepInner seq ms (cur, b)
      r.1.WellFormed ∧ Evolves cur r.1 ∧ (b = true → r.2 = true) ∧
      (r.2 = false → r.1 = cur ∧ ∀ ρ ∈ ms, HasCanonExtension cur seq ρ) ∧
      ∀ (hev : Evolves cur r.1) (N : RHLStructure.{0, 0, 0} sig), SatisfiesTheory N T →
        ∀ (h : RHLHom cur.toRHLStructure N),
          (∃ h' : RHLHom r.1.toRHLStructure N, h'.comp hev.toHom = h) ∧
          (IsStrongTheory.{0, 0, 0} T → ∀ h₁ h₂ : RHLHom r.1.toRHLStructure N,
            h₁.comp hev.toHom = h → h₂.comp hev.toHom = h → h₁ = h₂) := by
    intro seq hseq ms
    induction ms with
    | nil =>
      intro _ cur b hcur_wf _
      dsimp only [stepInner, List.foldl_nil]
      refine ⟨hcur_wf, Evolves.refl cur, id,
        fun _ ↦ ⟨rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩,
        fun hev N _ h ↦
          ⟨⟨h, by rw [Subsingleton.elim hev (Evolves.refl cur), Evolves.toHom_refl,
            RHLHom.comp_id]⟩,
          fun _ h₁ h₂ e₁ e₂ ↦ by
            rw [Subsingleton.elim hev (Evolves.refl cur), Evolves.toHom_refl,
              RHLHom.comp_id] at e₁ e₂
            exact e₁.trans e₂.symm⟩⟩
    | cons ρ rest ih =>
      intro hms cur b hcur_wf hcur_ev
      dsimp only [stepInner] at ih ⊢
      simp only [List.foldl_cons]
      have hρ := hms ρ List.mem_cons_self
      have hρb' : ∀ v, ρ v < (cur.uf (seq.premSort v)).size := fun v ↦
        Nat.lt_of_lt_of_le (hρ.1 v) (hcur_ev.size_le _)
      have hρm' : ∀ a ∈ seq.premise, MatchesAtomNat cur ρ a := fun a ha ↦
        matchesAtomNat_mono hcur_ev (hρ.2 a ha)
      have h1 := applyConclusionMatch_spec T cur hcur_wf seq hseq ρ hρb' hρm'
      set m := applyConclusionMatch cur seq ρ
      have h2 := ih (fun ρ' hρ' ↦ hms ρ' (List.mem_cons_of_mem _ hρ')) m.1 (b || m.2)
        h1.1 (hcur_ev.trans h1.2.1)
      refine ⟨h2.1, h1.2.1.trans h2.2.1, fun hb ↦ h2.2.2.1 (by simp [hb]),
        fun hfalse ↦ ?_, fun hev N hN h ↦ ?_⟩
      · have hbm : (b || m.2) = false := by
          cases hb : (b || m.2)
          · rfl
          · have := h2.2.2.1 hb; rw [this] at hfalse; cases hfalse
        have hm1 := applyConclusionMatch_eq_of_snd_false cur (Bool.or_eq_false_iff.mp hbm).2
        obtain ⟨hr1, hrest⟩ := h2.2.2.2.1 hfalse
        refine ⟨hr1.trans hm1.1, fun ρ' hρ' ↦ ?_⟩
        rcases List.mem_cons.mp hρ' with rfl | hρ'
        · exact hm1.2
        · rw [← hm1.1]; exact hrest ρ' hρ'
      · have hev_eq : hev = h1.2.1.trans h2.2.1 := Subsingleton.elim _ _
        obtain ⟨⟨h₁, hh₁⟩, huniq₁⟩ := h1.2.2 h1.2.1 N hN h
        obtain ⟨⟨h₂, hh₂⟩, huniq₂⟩ := h2.2.2.2.2 h2.2.1 N hN h₁
        refine ⟨⟨h₂,
            by rw [hev_eq, Evolves.toHom_trans h1.2.1 h2.2.1, ← RHLHom.comp_assoc, hh₂, hh₁]⟩,
          fun hstr hA hB eA eB ↦ ?_⟩
        rw [hev_eq, Evolves.toHom_trans h1.2.1 h2.2.1, ← RHLHom.comp_assoc] at eA eB
        have hmid := huniq₁ hstr (hA.comp h2.2.1.toHom) (hB.comp h2.2.1.toHom) eA eB
        have hmidA := huniq₁ hstr (hA.comp h2.2.1.toHom) h₁ eA hh₁
        exact huniq₂ hstr hA hB hmidA (hmid.symm.trans hmidA)
  have houter : ∀ (items : List (Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)))
      (hitems : ∀ it ∈ items, it.1 ∈ T ∧
        ∀ ρ ∈ it.2, (∀ v, ρ v < (st.uf (it.1.premSort v)).size) ∧
          ∀ a ∈ it.1.premise, MatchesAtomNat st ρ a)
      (cur : FinRHLState sig) (b : Bool) (hcur_wf : cur.WellFormed) (hcur_ev : Evolves st cur),
      let r := stepOuter items (cur, b)
      r.1.WellFormed ∧ Evolves cur r.1 ∧ (b = true → r.2 = true) ∧
      (r.2 = false → r.1 = cur ∧ ∀ it ∈ items, ∀ ρ ∈ it.2, HasCanonExtension cur it.1 ρ) ∧
      ∀ (hev : Evolves cur r.1) (N : RHLStructure.{0, 0, 0} sig), SatisfiesTheory N T →
        ∀ (h : RHLHom cur.toRHLStructure N),
          (∃ h' : RHLHom r.1.toRHLStructure N, h'.comp hev.toHom = h) ∧
          (IsStrongTheory.{0, 0, 0} T → ∀ h₁ h₂ : RHLHom r.1.toRHLStructure N,
            h₁.comp hev.toHom = h → h₂.comp hev.toHom = h → h₁ = h₂) := by
    intro items
    induction items with
    | nil =>
      intro _ cur b hcur_wf _
      dsimp only [stepOuter, List.foldl_nil]
      refine ⟨hcur_wf, Evolves.refl cur, id,
        fun _ ↦ ⟨rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩,
        fun hev N _ h ↦
          ⟨⟨h, by rw [Subsingleton.elim hev (Evolves.refl cur), Evolves.toHom_refl,
            RHLHom.comp_id]⟩,
          fun _ h₁ h₂ e₁ e₂ ↦ by
            rw [Subsingleton.elim hev (Evolves.refl cur), Evolves.toHom_refl,
              RHLHom.comp_id] at e₁ e₂
            exact e₁.trans e₂.symm⟩⟩
    | cons it rest ih =>
      intro hitems cur b hcur_wf hcur_ev
      dsimp only [stepOuter] at ih ⊢
      simp only [List.foldl_cons]
      have hit := hitems it List.mem_cons_self
      have h1 := hinner it.1 hit.1 it.2 hit.2 cur b hcur_wf hcur_ev
      set mid := stepInner it.1 it.2 (cur, b)
      have h2 := ih (fun it' hit' ↦ hitems it' (List.mem_cons_of_mem _ hit')) mid.1 mid.2
        h1.1 (hcur_ev.trans h1.2.1)
      refine ⟨h2.1, h1.2.1.trans h2.2.1, fun hb ↦ h2.2.2.1 (h1.2.2.1 hb),
        fun hfalse ↦ ?_, fun hev N hN h ↦ ?_⟩
      · have hmid2 : mid.2 = false := by
          cases hm : mid.2
          · rfl
          · have := h2.2.2.1 hm; rw [this] at hfalse; cases hfalse
        obtain ⟨hm1, hall1⟩ := h1.2.2.2.1 hmid2
        obtain ⟨hr1, hall2⟩ := h2.2.2.2.1 hfalse
        refine ⟨hr1.trans hm1, fun it' hit' ρ hρ ↦ ?_⟩
        rcases List.mem_cons.mp hit' with rfl | hit'
        · exact hall1 ρ hρ
        · rw [← hm1]; exact hall2 it' hit' ρ hρ
      · have hev_eq : hev = h1.2.1.trans h2.2.1 := Subsingleton.elim _ _
        obtain ⟨⟨h₁, hh₁⟩, huniq₁⟩ := h1.2.2.2.2 h1.2.1 N hN h
        obtain ⟨⟨h₂, hh₂⟩, huniq₂⟩ := h2.2.2.2.2 h2.2.1 N hN h₁
        refine ⟨⟨h₂, by rw [hev_eq, Evolves.toHom_trans h1.2.1 h2.2.1, ← RHLHom.comp_assoc, hh₂,
          hh₁]⟩,
          fun hstr hA hB eA eB ↦ ?_⟩
        rw [hev_eq, Evolves.toHom_trans h1.2.1 h2.2.1, ← RHLHom.comp_assoc] at eA eB
        have hmid := huniq₁ hstr (hA.comp h2.2.1.toHom) (hB.comp h2.2.1.toHom) eA eB
        have hmidA := huniq₁ hstr (hA.comp h2.2.1.toHom) h₁ eA hh₁
        exact huniq₂ hstr hA hB hmidA (hmid.symm.trans hmidA)
  let items := T.map fun seq ↦ (⟨seq, (findMatches st seq).toList⟩ :
    Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ))
  have hitems : ∀ it ∈ items, it.1 ∈ T ∧
      ∀ ρ ∈ it.2, (∀ v, ρ v < (st.uf (it.1.premSort v)).size) ∧
        ∀ a ∈ it.1.premise, MatchesAtomNat st ρ a := by
    intro it hit
    rcases List.mem_map.mp hit with ⟨seq, hseq, rfl⟩
    refine ⟨hseq, fun ρ hρ ↦ ?_⟩
    have hm := (mem_findMatches_iff st seq ρ).mp (Finset.mem_toList.mp hρ)
    exact ⟨fun v ↦ (mem_ufRoots.mp (hm.1 v)).1, hm.2⟩
  have ho := houter items hitems st false hwf (Evolves.refl st)
  dsimp only [naiveRHLStep]
  set applied := stepOuter items (st, false)
  have hnorm_ev : Evolves applied.1 applied.1.normalize := Evolves.toNormalize applied.1
  have htot_ev : Evolves st applied.1.normalize := ho.2.1.trans hnorm_ev
  refine ⟨FinRHLState.normalize_isCanonical ho.1, htot_ev, fun hfalse ↦ ?_, fun hev N hN h ↦ ?_⟩
  · obtain ⟨h_eq, hall⟩ := ho.2.2.2.1 hfalse
    have hsat_st : SatisfiesTheory st.toRHLStructure T := by
      rw [satisfiesTheory_iff]
      intro seq hseq
      rw [satisfiesSequent_iff]
      intro ρ hρ
      let ρNat : Fin seq.nPrem → ℕ := fun v ↦ (ρ v).1
      have hρ_roots : ∀ v, ρNat v ∈ ufRoots (st.uf (seq.premSort v)) := fun v ↦
        mem_ufRoots.mpr (ρ v).2
      have hρ_mat : ∀ a ∈ seq.premise, MatchesAtomNat st ρNat a := by
        intro a ha
        have ha' := (satisfiesFormula_iff _ _ _).mp hρ a ha
        have hl : liftAssign st ρNat (fun v ↦ (mem_ufRoots.mp (hρ_roots v)).1) = ρ := by
          funext v; apply Subtype.ext; exact (ρ v).2.2
        exact (matchesAtomNat_iff_satisfiesAtom st ρNat _ a).mpr (hl.symm ▸ ha')
      have hmem : ρNat ∈ (findMatches st seq).toList :=
        Finset.mem_toList.mpr ((mem_findMatches_iff st seq ρNat).mpr ⟨hρ_roots, hρ_mat⟩)
      have hitem : (⟨seq, (findMatches st seq).toList⟩ :
          Σ s : RHLSequent sig, List (Fin s.nPrem → ℕ)) ∈ items :=
        List.mem_map.mpr ⟨seq, hseq, rfl⟩
      obtain ⟨τNat, hτ_roots, hτ_mat⟩ := hall _ hitem ρNat hmem
      let τ : ∀ w : Fin seq.nExt, st.toRHLStructure.carrier (seq.extSort w) := fun w ↦
        ⟨τNat w, (mem_ufRoots.mp (hτ_roots w)).1, (mem_ufRoots.mp (hτ_roots w)).2⟩
      refine ⟨τ, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ ?_⟩
      have hsat_a := (matchesAtomNat_iff_satisfiesAtom st (Sum.elim ρNat τNat)
        (fun x ↦ by cases x with
          | inl v => exact (mem_ufRoots.mp (hρ_roots v)).1
          | inr w => exact (mem_ufRoots.mp (hτ_roots w)).1) a).mp (hτ_mat a ha)
      have hcomb : liftAssign st (Sum.elim ρNat τNat)
          (fun x ↦ by cases x with
            | inl v => exact (mem_ufRoots.mp (hρ_roots v)).1
            | inr w => exact (mem_ufRoots.mp (hτ_roots w)).1) = combineAssign ρ τ := by
        funext x; cases x with
        | inl v => apply Subtype.ext; exact (ρ v).2.2
        | inr w => apply Subtype.ext; exact (mem_ufRoots.mp (hτ_roots w)).2
      rwa [hcomb] at hsat_a
    change SatisfiesTheory applied.1.normalize.toRHLStructure T
    rw [FinRHLState.toRHLStructure_normalize, h_eq]
    exact hsat_st
  · have hev_eq : hev = ho.2.1.trans hnorm_ev := Subsingleton.elim _ _
    obtain ⟨⟨h', hh'⟩, huniq⟩ := ho.2.2.2.2 ho.2.1 N hN h
    let hNorm : RHLHom applied.1.normalize.toRHLStructure N :=
      h'.comp (Evolves.fromNormalize applied.1).toHom
    refine ⟨⟨hNorm, ?_⟩, fun hstr h₁ h₂ e₁ e₂ ↦ ?_⟩
    · rw [hev_eq, Evolves.toHom_trans ho.2.1 hnorm_ev, ← RHLHom.comp_assoc,
        RHLHom.comp_assoc h' _ _, Evolves.toHom_fromNormalize_comp_toNormalize, RHLHom.comp_id, hh']
    · rw [hev_eq, Evolves.toHom_trans ho.2.1 hnorm_ev, ← RHLHom.comp_assoc] at e₁ e₂
      have heq_mid := huniq hstr (h₁.comp hnorm_ev.toHom) (h₂.comp hnorm_ev.toHom) e₁ e₂
      have hcancel : ∀ g : RHLHom applied.1.normalize.toRHLStructure N,
          (g.comp hnorm_ev.toHom).comp (Evolves.fromNormalize applied.1).toHom = g := fun g ↦ by
        rw [RHLHom.comp_assoc, Evolves.toHom_toNormalize_comp_fromNormalize, RHLHom.comp_id]
      rw [← hcancel h₁, heq_mid, hcancel h₂]

/-- Iterate `naiveRHLStep` `k` times starting from `st₀`, returning the resulting state. -/
@[expose]
noncomputable def naiveRHLRun {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (st₀ : FinRHLState sig) : ℕ → FinRHLState sig
  | 0 => st₀
  | k + 1 => (naiveRHLStep T (naiveRHLRun T st₀ k)).1

/-- Zero steps of `naiveRHLRun` returns the initial state. -/
theorem naiveRHLRun_zero {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (st₀ : FinRHLState sig) :
    naiveRHLRun T st₀ 0 = st₀ := rfl

/-- Successor step of `naiveRHLRun` applies one `naiveRHLStep`. -/
theorem naiveRHLRun_succ {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (st₀ : FinRHLState sig) (k : ℕ) :
    naiveRHLRun T st₀ (k + 1) = (naiveRHLStep T (naiveRHLRun T st₀ k)).1 := rfl

private theorem naiveRHLRun_hom_ext {sig : RHLSignature.{0, 0}} [DecidableEq sig.Sorts]
    [DecidableEq sig.Rels] (T : List (RHLSequent sig)) (st₀ : FinRHLState sig)
    (hwf : st₀.WellFormed) (n : ℕ) :
    (naiveRHLRun T st₀ n).WellFormed ∧
    ∃ (hev : Evolves st₀ (naiveRHLRun T st₀ n)),
      ∀ (N : RHLStructure.{0, 0, 0} sig), SatisfiesTheory N T →
        ∀ (f : RHLHom st₀.toRHLStructure N),
          (∃ (g : RHLHom (naiveRHLRun T st₀ n).toRHLStructure N), g.comp hev.toHom = f) ∧
          (IsStrongTheory.{0, 0, 0} T →
            ∀ g₁ g₂ : RHLHom (naiveRHLRun T st₀ n).toRHLStructure N,
              g₁.comp hev.toHom = f → g₂.comp hev.toHom = f → g₁ = g₂) := by
  induction n with
  | zero =>
    dsimp only [naiveRHLRun]
    refine ⟨hwf, Evolves.refl st₀, fun _ _ f ↦
      ⟨⟨f, by rw [Evolves.toHom_refl, RHLHom.comp_id]⟩, fun _ g₁ g₂ e₁ e₂ ↦ by
        rw [Evolves.toHom_refl, RHLHom.comp_id] at e₁ e₂; exact e₁.trans e₂.symm⟩⟩
  | succ n ih =>
    dsimp only [naiveRHLRun]
    obtain ⟨hwfn, hevn, hextn⟩ := ih
    have hs := naiveRHLStep_spec T (naiveRHLRun T st₀ n) hwfn
    refine ⟨hs.1.1, hevn.trans hs.2.1, fun N hN f ↦ ?_⟩
    obtain ⟨⟨gn, hgn⟩, hgn_uniq⟩ := hextn N hN f
    obtain ⟨⟨g', hg'⟩, huniq'⟩ := hs.2.2.2 hs.2.1 N hN gn
    refine ⟨⟨g', by rw [Evolves.toHom_trans hevn hs.2.1, ← RHLHom.comp_assoc, hg', hgn]⟩,
      fun hstr g₁ g₂ e₁ e₂ ↦ ?_⟩
    rw [Evolves.toHom_trans hevn hs.2.1, ← RHLHom.comp_assoc] at e₁ e₂
    have hmid := hgn_uniq hstr (g₁.comp hs.2.1.toHom) (g₂.comp hs.2.1.toHom) e₁ e₂
    have hmid1 := hgn_uniq hstr (g₁.comp hs.2.1.toHom) gn e₁ hgn
    exact huniq' hstr g₁ g₂ hmid1 (hmid.symm.trans hmid1)

/-- Soundness & weak freeness of terminating naive RHL evaluation (`main.tex:193-195, 352-361`):
if `naiveRHLStep T` reaches a fixpoint after `k` steps starting from well-formed `st₀`,
the resulting state is a weakly free model of `T` over `st₀.toRHLStructure`. -/
theorem naiveRHL_terminating_weaklyFree {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (st₀ : FinRHLState sig) (hwf : st₀.WellFormed) (k : ℕ)
    (hstop : (naiveRHLStep T (naiveRHLRun T st₀ k)).2 = false) :
    ∃ (hev : Evolves st₀ (naiveRHLRun T st₀ (k + 1))),
      IsWeaklyFree.{0, 0, 0, 0, 0} T st₀.toRHLStructure
        (naiveRHLRun T st₀ (k + 1)).toRHLStructure hev.toHom := by
  obtain ⟨hwfk, _⟩ := naiveRHLRun_hom_ext T st₀ hwf k
  obtain ⟨_, hev, hext⟩ := naiveRHLRun_hom_ext T st₀ hwf (k + 1)
  have hs := naiveRHLStep_spec T (naiveRHLRun T st₀ k) hwfk
  exact ⟨hev, (isWeaklyFree_iff _ _ _ _).mpr ⟨hs.2.2.1 hstop, fun N hN f ↦ (hext N hN f).1⟩⟩

/-- Strong freeness of terminating naive RHL evaluation on strong theories (`main.tex:198-199`):
if `T` is strong and `naiveRHLStep T` reaches a fixpoint after `k` steps, the resulting model
is the (strongly) free model of `T` over `st₀.toRHLStructure` (unique up to unique isomorphism). -/
theorem naiveRHL_terminating_stronglyFree {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (hstrong : IsStrongTheory.{0, 0, 0} T) (st₀ : FinRHLState sig) (hwf : st₀.WellFormed) (k : ℕ)
    (hstop : (naiveRHLStep T (naiveRHLRun T st₀ k)).2 = false) :
    ∃ (hev : Evolves st₀ (naiveRHLRun T st₀ (k + 1))),
      IsStronglyFree.{0, 0, 0, 0, 0} T st₀.toRHLStructure
        (naiveRHLRun T st₀ (k + 1)).toRHLStructure hev.toHom := by
  obtain ⟨hwfk, _⟩ := naiveRHLRun_hom_ext T st₀ hwf k
  obtain ⟨_, hev, hext⟩ := naiveRHLRun_hom_ext T st₀ hwf (k + 1)
  have hs := naiveRHLStep_spec T (naiveRHLRun T st₀ k) hwfk
  refine ⟨hev, (isStronglyFree_iff _ _ _ _).mpr ⟨hs.2.2.1 hstop, fun N hN f ↦ ?_⟩⟩
  obtain ⟨⟨g, hg⟩, huniq⟩ := hext N hN f
  exact ⟨g, hg, fun g' hg' ↦ huniq hstrong g' g hg' hg⟩

/-- Characterization of `FinRHLState.WellFormed`. -/
theorem FinRHLState.wellFormed_iff {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) :
    st.WellFormed ↔
      ∀ (r : sig.Rels), ∀ t ∈ st.rels r, ∀ (i : Fin (sig.arity r).length),
        t i < (st.uf (sig.arity r)[i]).size := by rfl

/-- Characterization of `FinRHLState.IsCanonical`. -/
theorem FinRHLState.isCanonical_iff {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) :
    st.IsCanonical ↔
      st.WellFormed ∧
        ∀ (r : sig.Rels), ∀ t ∈ st.rels r, ∀ (i : Fin (sig.arity r).length),
          (st.uf (sig.arity r)[i]).rootD (t i) = t i := by rfl

/-- Characterization of `MatchesAtomNat` on a relation atom. -/
theorem matchesAtomNat_rel_iff {sig : RHLSignature.{0, 0}} {α : Type*} {varSort : α → sig.Sorts}
    (st : FinRHLState sig) (ρ : α → ℕ) (r : sig.Rels)
    (args : Fin (sig.arity r).length → α) (hargs : ∀ i, varSort (args i) = (sig.arity r)[i]) :
    MatchesAtomNat st ρ (.rel r args hargs) ↔
      FinRHLState.normTuple st.uf r (fun i ↦ ρ (args i)) ∈ st.normalize.rels r := by rfl

/-- Characterization of `MatchesAtomNat` on an equality atom. -/
theorem matchesAtomNat_eq_iff {sig : RHLSignature.{0, 0}} {α : Type*} {varSort : α → sig.Sorts}
    (st : FinRHLState sig) (ρ : α → ℕ) (u v : α) (heq : varSort u = varSort v) :
    MatchesAtomNat st ρ (.eq u v heq) ↔ (st.uf (varSort u)).Equiv (ρ u) (ρ v) := by rfl

/-- Characterization of `MatchesAtomNat` on a sort atom. -/
theorem matchesAtomNat_sort_iff {sig : RHLSignature.{0, 0}} {α : Type*} (varSort : α → sig.Sorts)
    (st : FinRHLState sig) (ρ : α → ℕ) (v : α) :
    MatchesAtomNat st ρ (RHLAtom.sort (varSort := varSort) v) ↔
      ρ v < (st.uf (varSort v)).size := by rfl

/-- Characterization of `HasCanonExtension`. -/
theorem hasCanonExtension_iff {sig : RHLSignature.{0, 0}} (st : FinRHLState sig)
    (seq : RHLSequent sig) (ρ : Fin seq.nPrem → ℕ) :
    HasCanonExtension st seq ρ ↔
      ∃ τ : Fin seq.nExt → ℕ,
        (∀ w, τ w ∈ ufRoots (st.uf (seq.extSort w))) ∧
        ∀ a ∈ seq.conclusion, MatchesAtomNat st (Sum.elim ρ τ) a := by rfl

end Papers.arxiv_2302_05792
