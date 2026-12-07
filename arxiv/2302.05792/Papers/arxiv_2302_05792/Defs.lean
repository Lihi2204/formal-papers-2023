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

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Relational Horn Logic: Syntax, Semantics, and Free Models

Core definitions and Section 1–2 foundational results from Martin E. Bidlingmaier,
*An Evaluation Algorithm for Datalog with Equality* (`arXiv:2302.05792`).

## Main definitions

* `Papers.arxiv_2302_05792.RHLSignature`: multi-sorted relational signature.
* `Papers.arxiv_2302_05792.RHLStructure`, `RHLHom`, `RHLIso`: relational structures and
  homomorphisms.
* `Papers.arxiv_2302_05792.RHLAtom`, `RHLSequent`: relation, equality, and sort atoms and
  sequents with explicit premise and existential conclusion variable contexts.
* `Papers.arxiv_2302_05792.IsStrongTheory`, `IsWeaklyFree`, `IsStronglyFree`: strong RHL
  theories and weakly/strongly free models over an input structure.
* `Papers.arxiv_2302_05792.RHLSequent.splitConclusion`, `eliminatePremiseEq`: multi-head
  decomposition and premise equality elimination.

## Main results

* `satisfies_splitConclusion_iff_of_surjective` and
  `satisfies_splitConclusion_not_equiv_non_surjective`: multi-head decomposition holds for
  surjective sequents and fails in general for non-surjective sequents sharing an existential
  variable (`main.tex:80-82`).
* `satisfies_eliminatePremiseEq_iff`: premise equality atoms can be eliminated by variable
  substitution (`main.tex:103-104`).
* `stronglyFree_unique_up_to_iso` and `weaklyFree_not_unique`: strongly free models are unique
  up to unique isomorphism, whereas weakly free models are not (`main.tex:196-199`).
* `surjective_theory_isStrong`: every surjective RHL theory is strong (`main.tex:199`).
-/

public section

namespace Papers.arxiv_2302_05792

universe u v w w'

/-- A multi-sorted relational signature for relational Horn logic (`main.tex:63-71`). -/
structure RHLSignature where
  /-- The type of sorts. -/
  Sorts : Type u
  /-- The type of relation symbols. -/
  Rels : Type v
  /-- The list of argument sorts (arity) of each relation symbol. -/
  arity : Rels → List Sorts

/-- A tuple of elements in a family of carriers matching the arity of relation `r`. -/
abbrev Tuple (sig : RHLSignature.{u, v}) (carrier : sig.Sorts → Type w) (r : sig.Rels) : Type w :=
  ∀ i : Fin (sig.arity r).length, carrier ((sig.arity r)[i])

/-- A relational structure interpreting a signature `sig` (`main.tex:189-190`). -/
structure RHLStructure (sig : RHLSignature.{u, v}) where
  /-- The carrier set for each sort. -/
  carrier : sig.Sorts → Type w
  /-- The interpretation of each relation symbol. -/
  interp : (r : sig.Rels) → Set (Tuple sig carrier r)

/-- A homomorphism of relational structures preserving all relations. -/
@[ext]
structure RHLHom {sig : RHLSignature.{u, v}}
    (M : RHLStructure.{u, v, w} sig) (N : RHLStructure.{u, v, w'} sig) where
  /-- Underlying sort-indexed family of functions. -/
  toFun : (s : sig.Sorts) → M.carrier s → N.carrier s
  /-- Relation preservation. -/
  map_rel : ∀ (r : sig.Rels) (t : Tuple sig M.carrier r),
    t ∈ M.interp r → (fun i ↦ toFun _ (t i)) ∈ N.interp r

namespace RHLHom

/-- Identity homomorphism on a relational structure. -/
@[expose, simps]
def id {sig : RHLSignature.{u, v}} (M : RHLStructure.{u, v, w} sig) : RHLHom M M where
  toFun _ x := x
  map_rel _ _ ht := ht

/-- Composition of relational structure homomorphisms. -/
@[expose, simps]
def comp {sig : RHLSignature.{u, v}} {M : RHLStructure.{u, v, w} sig}
    {N : RHLStructure.{u, v, w'} sig} {P : RHLStructure sig}
    (g : RHLHom N P) (f : RHLHom M N) : RHLHom M P where
  toFun s x := g.toFun s (f.toFun s x)
  map_rel r t ht := g.map_rel r (fun i ↦ f.toFun _ (t i)) (f.map_rel r t ht)

@[simp]
theorem comp_id {sig : RHLSignature.{u, v}} {M : RHLStructure.{u, v, w} sig}
    {N : RHLStructure.{u, v, w'} sig} (f : RHLHom M N) :
    f.comp (id M) = f := by
  ext s x; rfl

@[simp]
theorem id_comp {sig : RHLSignature.{u, v}} {M : RHLStructure.{u, v, w} sig}
    {N : RHLStructure.{u, v, w'} sig} (f : RHLHom M N) :
    (id N).comp f = f := by
  ext s x; rfl

theorem comp_assoc {sig : RHLSignature.{u, v}} {M N P Q : RHLStructure sig}
    (h : RHLHom P Q) (g : RHLHom N P) (f : RHLHom M N) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext s x; rfl

end RHLHom

/-- An isomorphism of relational structures. -/
@[ext]
structure RHLIso {sig : RHLSignature.{u, v}}
    (M : RHLStructure.{u, v, w} sig) (N : RHLStructure.{u, v, w'} sig) where
  /-- Forward homomorphism. -/
  toHom : RHLHom M N
  /-- Backward homomorphism. -/
  invHom : RHLHom N M
  /-- Left inverse law. -/
  left_inv : invHom.comp toHom = RHLHom.id M
  /-- Right inverse law. -/
  right_inv : toHom.comp invHom = RHLHom.id N

/-- Transport an element across a sort equality. -/
@[expose]
def castSort {sig : RHLSignature.{u, v}} {M : RHLStructure.{u, v, w} sig}
    {s₁ s₂ : sig.Sorts} (h : s₁ = s₂) (x : M.carrier s₁) : M.carrier s₂ :=
  h ▸ x

@[simp]
theorem castSort_rfl {sig : RHLSignature.{u, v}} {M : RHLStructure.{u, v, w} sig}
    {s : sig.Sorts} (x : M.carrier s) :
    castSort (M := M) rfl x = x := rfl

theorem castSort_trans {sig : RHLSignature.{u, v}} {M : RHLStructure.{u, v, w} sig}
    {s₁ s₂ s₃ : sig.Sorts} (h₁ : s₁ = s₂) (h₂ : s₂ = s₃) (x : M.carrier s₁) :
    castSort h₂ (castSort h₁ x) = castSort (h₁.trans h₂) x := by
  cases h₁; cases h₂; rfl

theorem castSort_symm_cancel {sig : RHLSignature.{u, v}} {M : RHLStructure.{u, v, w} sig}
    {s₁ s₂ : sig.Sorts} (h : s₁ = s₂) (x : M.carrier s₁) :
    castSort h.symm (castSort h x) = x := by
  cases h; rfl

theorem hom_castSort {sig : RHLSignature.{u, v}} {M : RHLStructure.{u, v, w} sig}
    {N : RHLStructure.{u, v, w'} sig} (f : RHLHom M N) {s₁ s₂ : sig.Sorts}
    (h : s₁ = s₂) (x : M.carrier s₁) :
    f.toFun s₂ (castSort h x) = castSort h (f.toFun s₁ x) := by
  cases h; rfl

/-- An atomic formula of relational Horn logic over a typed variable context
`varSort : α → sig.Sorts` (`main.tex:85-102`). -/
inductive RHLAtom (sig : RHLSignature.{u, v}) {α : Type*} (varSort : α → sig.Sorts) where
  /-- A relation atom `r(v₁, ..., vₙ)`. -/
  | rel (r : sig.Rels) (args : Fin (sig.arity r).length → α)
      (hargs : ∀ i, varSort (args i) = (sig.arity r)[i])
  /-- An equality atom `u ≡ v` between variables of the same sort. -/
  | eq (u v : α) (heq : varSort u = varSort v)
  /-- A sort quantification atom `v ↓` (`v : s`). -/
  | sort (v : α)

namespace RHLAtom

/-- Predicate testing whether an atom is an equality atom. -/
def isEq {sig : RHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts} :
    RHLAtom sig varSort → Bool
  | .eq _ _ _ => true
  | _ => false

@[simp]
theorem isEq_rel {sig : RHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    (r : sig.Rels) (args : Fin (sig.arity r).length → α)
    (hargs : ∀ i, varSort (args i) = (sig.arity r)[i]) :
    (RHLAtom.rel r args hargs).isEq = false := by rfl

@[simp]
theorem isEq_eq {sig : RHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    (u v : α) (heq : varSort u = varSort v) :
    (RHLAtom.eq u v heq).isEq = true := by rfl

@[simp]
theorem isEq_sort {sig : RHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts} (v : α) :
    (RHLAtom.sort (sig := sig) (varSort := varSort) v).isEq = false := by rfl

/-- Rename variables in an atom along a sort-preserving map `f : α → β`. -/
def mapVars {sig : RHLSignature.{u, v}} {α β : Type*}
    {varSort₁ : α → sig.Sorts} {varSort₂ : β → sig.Sorts}
    (f : α → β) (hf : ∀ x, varSort₂ (f x) = varSort₁ x) :
    RHLAtom sig varSort₁ → RHLAtom sig varSort₂
  | .rel r args hargs => .rel r (fun i ↦ f (args i)) (fun i ↦ (hf (args i)).trans (hargs i))
  | .eq u v heq => .eq (f u) (f v) ((hf u).trans (heq.trans (hf v).symm))
  | .sort v => .sort (f v)

end RHLAtom

/-- Satisfaction of an RHL atom under a typed variable assignment `ρ`. -/
def SatisfiesAtom {sig : RHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    (M : RHLStructure.{u, v, w} sig) (ρ : ∀ v : α, M.carrier (varSort v)) :
    RHLAtom sig varSort → Prop
  | .rel r args hargs => (fun i ↦ castSort (hargs i) (ρ (args i))) ∈ M.interp r
  | .eq u v heq => castSort heq (ρ u) = ρ v
  | .sort _ => True

@[simp]
theorem satisfiesAtom_rel {sig : RHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    (M : RHLStructure.{u, v, w} sig) (ρ : ∀ v : α, M.carrier (varSort v))
    (r : sig.Rels) (args : Fin (sig.arity r).length → α)
    (hargs : ∀ i, varSort (args i) = (sig.arity r)[i]) :
    SatisfiesAtom M ρ (.rel r args hargs) ↔
      ((fun i ↦ castSort (hargs i) (ρ (args i))) : Tuple sig M.carrier r) ∈ M.interp r :=
  by rfl

@[simp]
theorem satisfiesAtom_eq {sig : RHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    (M : RHLStructure.{u, v, w} sig) (ρ : ∀ v : α, M.carrier (varSort v))
    (u v : α) (heq : varSort u = varSort v) :
    SatisfiesAtom M ρ (.eq u v heq) ↔ castSort heq (ρ u) = ρ v :=
  by rfl

@[simp]
theorem satisfiesAtom_sort {sig : RHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    (M : RHLStructure.{u, v, w} sig) (ρ : ∀ v : α, M.carrier (varSort v)) (v : α) :
    SatisfiesAtom M ρ (.sort v) ↔ True :=
  by rfl

/-- Satisfaction of a finite conjunction (list) of RHL atoms. -/
def SatisfiesFormula {sig : RHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    (M : RHLStructure.{u, v, w} sig) (ρ : ∀ v : α, M.carrier (varSort v))
    (φ : List (RHLAtom sig varSort)) : Prop :=
  ∀ a ∈ φ, SatisfiesAtom M ρ a

/-- Characterization of formula satisfaction as satisfaction of every constituent atom. -/
theorem satisfiesFormula_iff {sig : RHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    (M : RHLStructure.{u, v, w} sig) (ρ : ∀ v : α, M.carrier (varSort v))
    (φ : List (RHLAtom sig varSort)) :
    SatisfiesFormula M ρ φ ↔ ∀ a ∈ φ, SatisfiesAtom M ρ a :=
  by rfl

theorem satisfiesFormula_nil {sig : RHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    (M : RHLStructure.{u, v, w} sig) (ρ : ∀ v : α, M.carrier (varSort v)) :
    SatisfiesFormula M ρ [] := by
  change ∀ a ∈ ([] : List (RHLAtom sig varSort)), SatisfiesAtom M ρ a
  intro a ha; cases ha

theorem satisfiesFormula_cons {sig : RHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    (M : RHLStructure.{u, v, w} sig) (ρ : ∀ v : α, M.carrier (varSort v))
    (a : RHLAtom sig varSort) (φ : List (RHLAtom sig varSort)) :
    SatisfiesFormula M ρ (a :: φ) ↔ SatisfiesAtom M ρ a ∧ SatisfiesFormula M ρ φ := by
  constructor
  · intro h
    exact ⟨h a List.mem_cons_self, fun b hb ↦ h b (List.mem_cons_of_mem a hb)⟩
  · rintro ⟨ha, hφ⟩ b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hφ b hb

/-- Homomorphisms preserve satisfaction of RHL atoms. -/
theorem SatisfiesAtom.map {sig : RHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    {M : RHLStructure.{u, v, w} sig} {N : RHLStructure.{u, v, w'} sig}
    (f : RHLHom M N) {ρ : ∀ v : α, M.carrier (varSort v)} {a : RHLAtom sig varSort}
    (ha : SatisfiesAtom M ρ a) :
    SatisfiesAtom N (fun v ↦ f.toFun (varSort v) (ρ v)) a := by
  cases a with
  | rel r args hargs =>
    simp only [satisfiesAtom_rel] at ha ⊢
    have h := f.map_rel r (fun i ↦ castSort (hargs i) (ρ (args i))) ha
    have hfun : (fun i ↦ castSort (hargs i) (f.toFun (varSort (args i)) (ρ (args i)))) =
        (fun i ↦ f.toFun (sig.arity r)[i] (castSort (hargs i) (ρ (args i)))) :=
      funext fun i ↦ (hom_castSort f (hargs i) (ρ (args i))).symm
    rwa [hfun]
  | eq u v heq =>
    simp only [satisfiesAtom_eq] at ha ⊢
    rw [← hom_castSort f heq (ρ u), ha]
  | sort _ =>
    trivial

/-- Homomorphisms preserve satisfaction of RHL formulas. -/
theorem SatisfiesFormula.map {sig : RHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    {M : RHLStructure.{u, v, w} sig} {N : RHLStructure.{u, v, w'} sig}
    (f : RHLHom M N) {ρ : ∀ v : α, M.carrier (varSort v)} {φ : List (RHLAtom sig varSort)}
    (hφ : SatisfiesFormula M ρ φ) :
    SatisfiesFormula N (fun v ↦ f.toFun (varSort v) (ρ v)) φ :=
  fun a ha ↦ (hφ a ha).map f

/-- Variable renaming lemma for RHL atoms. -/
theorem satisfiesAtom_mapVars {sig : RHLSignature.{u, v}} {α β : Type*}
    {varSort₁ : α → sig.Sorts} {varSort₂ : β → sig.Sorts}
    (M : RHLStructure.{u, v, w} sig) (f : α → β) (hf : ∀ x, varSort₂ (f x) = varSort₁ x)
    (ρ : ∀ y : β, M.carrier (varSort₂ y)) (a : RHLAtom sig varSort₁) :
    SatisfiesAtom M ρ (a.mapVars f hf) ↔
      SatisfiesAtom M (fun x ↦ castSort (hf x) (ρ (f x))) a := by
  cases a with
  | rel r args hargs =>
    simp only [RHLAtom.mapVars, satisfiesAtom_rel M]
    have hfun : (fun i ↦ castSort ((hf (args i)).trans (hargs i)) (ρ (f (args i)))) =
        (fun i ↦ castSort (hargs i) (castSort (hf (args i)) (ρ (f (args i))))) :=
      funext fun i ↦ (castSort_trans (hf (args i)) (hargs i) (ρ (f (args i)))).symm
    rw [hfun]
  | eq u v heq =>
    simp only [RHLAtom.mapVars, satisfiesAtom_eq]
    constructor <;> intro h
    · rw [castSort_trans]
      have h1 : castSort (hf v).symm (castSort ((hf u).trans heq) (ρ (f u))) = ρ (f v) := by
        rwa [castSort_trans]
      have h2 := congrArg (castSort (hf v)) h1
      simpa [castSort_trans] using h2
    · have h1 := congrArg (castSort (hf v).symm) h
      rw [castSort_trans, castSort_trans, castSort_symm_cancel] at h1
      exact h1
  | sort _ =>
    simp [RHLAtom.mapVars]

/-- Combine a premise variable assignment and an existential conclusion variable assignment. -/
@[expose]
def combineAssign {sig : RHLSignature.{u, v}} {M : RHLStructure.{u, v, w} sig}
    {nPrem nExt : ℕ} {premSort : Fin nPrem → sig.Sorts} {extSort : Fin nExt → sig.Sorts}
    (ρ : ∀ v : Fin nPrem, M.carrier (premSort v))
    (τ : ∀ w : Fin nExt, M.carrier (extSort w)) :
    ∀ x : Fin nPrem ⊕ Fin nExt, M.carrier (Sum.elim premSort extSort x)
  | .inl v => ρ v
  | .inr w => τ w

/-- Evaluating `combineAssign` on a premise variable returns the premise assignment. -/
theorem combineAssign_inl {sig : RHLSignature.{u, v}} {M : RHLStructure.{u, v, w} sig}
    {nPrem nExt : ℕ} {premSort : Fin nPrem → sig.Sorts} {extSort : Fin nExt → sig.Sorts}
    (ρ : ∀ v : Fin nPrem, M.carrier (premSort v))
    (τ : ∀ w : Fin nExt, M.carrier (extSort w)) (v : Fin nPrem) :
    combineAssign ρ τ (.inl v) = ρ v :=
  rfl

/-- Evaluating `combineAssign` on an existential variable returns the extension assignment. -/
theorem combineAssign_inr {sig : RHLSignature.{u, v}} {M : RHLStructure.{u, v, w} sig}
    {nPrem nExt : ℕ} {premSort : Fin nPrem → sig.Sorts} {extSort : Fin nExt → sig.Sorts}
    (ρ : ∀ v : Fin nPrem, M.carrier (premSort v))
    (τ : ∀ w : Fin nExt, M.carrier (extSort w)) (w : Fin nExt) :
    combineAssign ρ τ (.inr w) = τ w :=
  rfl

/-- An RHL sequent `premise ⟹ conclusion` with explicit premise variables `Fin nPrem` and
implicitly existentially quantified conclusion-only variables `Fin nExt` (`main.tex:72-126`). -/
structure RHLSequent (sig : RHLSignature.{u, v}) where
  /-- Number of premise variables. -/
  nPrem : ℕ
  /-- Number of existentially quantified conclusion-only variables. -/
  nExt : ℕ
  /-- Sort of each premise variable. -/
  premSort : Fin nPrem → sig.Sorts
  /-- Sort of each existential conclusion variable. -/
  extSort : Fin nExt → sig.Sorts
  /-- Premise conjunction of atoms. -/
  premise : List (RHLAtom sig premSort)
  /-- Conclusion conjunction of atoms over both premise and existential variables. -/
  conclusion : List (RHLAtom sig (Sum.elim premSort extSort))

namespace RHLSequent

/-- A sequent is surjective if all conclusion variables already appear in the premise
(`main.tex:126`). -/
def IsSurjective {sig : RHLSignature.{u, v}} (seq : RHLSequent sig) : Prop :=
  seq.nExt = 0

/-- Characterization of surjectivity as having zero existential conclusion variables. -/
theorem isSurjective_iff {sig : RHLSignature.{u, v}} (seq : RHLSequent sig) :
    seq.IsSurjective ↔ seq.nExt = 0 :=
  by rfl

/-- A sequent is equality-free if neither its premise nor its conclusion contains an equality
atom. -/
def IsEqualityFree {sig : RHLSignature.{u, v}} (seq : RHLSequent sig) : Prop :=
  (∀ a ∈ seq.premise, a.isEq = false) ∧ (∀ a ∈ seq.conclusion, a.isEq = false)

/-- Characterization of equality-freeness of an RHL sequent. -/
theorem isEqualityFree_iff {sig : RHLSignature.{u, v}} (seq : RHLSequent sig) :
    seq.IsEqualityFree ↔
      (∀ a ∈ seq.premise, a.isEq = false) ∧ (∀ a ∈ seq.conclusion, a.isEq = false) :=
  by rfl

/-- Split a sequent with `k` conclusion atoms into `k` single-head sequents (`main.tex:80-82`). -/
@[expose]
def splitConclusion {sig : RHLSignature.{u, v}} (seq : RHLSequent sig) :
    List (RHLSequent sig) :=
  seq.conclusion.map fun a ↦
    { seq with conclusion := [a] }

end RHLSequent

/-- Satisfaction of an RHL sequent in a relational structure `M`. -/
def SatisfiesSequent {sig : RHLSignature.{u, v}} (M : RHLStructure.{u, v, w} sig)
    (seq : RHLSequent sig) : Prop :=
  ∀ (ρ : ∀ v : Fin seq.nPrem, M.carrier (seq.premSort v)),
    SatisfiesFormula M ρ seq.premise →
    ∃ (τ : ∀ w : Fin seq.nExt, M.carrier (seq.extSort w)),
      SatisfiesFormula M (combineAssign ρ τ) seq.conclusion

/-- Characterization of sequent satisfaction. -/
theorem satisfiesSequent_iff {sig : RHLSignature.{u, v}} (M : RHLStructure.{u, v, w} sig)
    (seq : RHLSequent sig) :
    SatisfiesSequent M seq ↔
      ∀ (ρ : ∀ v : Fin seq.nPrem, M.carrier (seq.premSort v)),
        SatisfiesFormula M ρ seq.premise →
        ∃ (τ : ∀ w : Fin seq.nExt, M.carrier (seq.extSort w)),
          SatisfiesFormula M (combineAssign ρ τ) seq.conclusion :=
  by rfl

/-- Satisfaction of an RHL theory (list of sequents) in a relational structure `M`. -/
def SatisfiesTheory {sig : RHLSignature.{u, v}} (M : RHLStructure.{u, v, w} sig)
    (T : List (RHLSequent sig)) : Prop :=
  ∀ seq ∈ T, SatisfiesSequent M seq

/-- Characterization of theory satisfaction. -/
theorem satisfiesTheory_iff {sig : RHLSignature.{u, v}} (M : RHLStructure.{u, v, w} sig)
    (T : List (RHLSequent sig)) :
    SatisfiesTheory M T ↔ ∀ seq ∈ T, SatisfiesSequent M seq :=
  by rfl

/-- An RHL theory is *strong* if in every model of `T`, the existential witness extending any
premise match of any sequent in `T` is uniquely determined (`main.tex:131`). -/
def IsStrongTheory.{u1, u2, u3} {sig : RHLSignature.{u1, u2}}
    (T : List (RHLSequent sig)) : Prop :=
  ∀ (M : RHLStructure.{u1, u2, u3} sig), SatisfiesTheory M T →
    ∀ seq ∈ T, ∀ (ρ : ∀ v : Fin seq.nPrem, M.carrier (seq.premSort v)),
      SatisfiesFormula M ρ seq.premise →
      ∀ (τ₁ τ₂ : ∀ x : Fin seq.nExt, M.carrier (seq.extSort x)),
        SatisfiesFormula M (combineAssign ρ τ₁) seq.conclusion →
        SatisfiesFormula M (combineAssign ρ τ₂) seq.conclusion →
        τ₁ = τ₂

/-- Characterization of strong RHL theories. -/
theorem isStrongTheory_iff.{u1, u2, u3} {sig : RHLSignature.{u1, u2}}
    (T : List (RHLSequent sig)) :
    IsStrongTheory.{u1, u2, u3} T ↔
      ∀ (M : RHLStructure.{u1, u2, u3} sig), SatisfiesTheory M T →
        ∀ seq ∈ T, ∀ (ρ : ∀ v : Fin seq.nPrem, M.carrier (seq.premSort v)),
          SatisfiesFormula M ρ seq.premise →
          ∀ (τ₁ τ₂ : ∀ x : Fin seq.nExt, M.carrier (seq.extSort x)),
            SatisfiesFormula M (combineAssign ρ τ₁) seq.conclusion →
            SatisfiesFormula M (combineAssign ρ τ₂) seq.conclusion →
            τ₁ = τ₂ :=
  by rfl

/-- Every surjective RHL theory is strong (`main.tex:199`). -/
theorem surjective_theory_isStrong {sig : RHLSignature.{u, v}} (T : List (RHLSequent sig))
    (hsurj : ∀ seq ∈ T, seq.IsSurjective) :
    IsStrongTheory.{u, v, w} T := by
  intro _ _ seq hseq _ _ τ₁ τ₂ _ _
  funext x
  exact Fin.elim0 (hsurj seq hseq ▸ x)

/-- A model `(M, η)` is *weakly free* for `T` over `I` if `M ⊨ T` and every homomorphism
`I → N` into a model `N ⊨ T` extends to at least one homomorphism `M → N` (`main.tex:193-195`). -/
def IsWeaklyFree.{u1, u2, u3, u4, u5} {sig : RHLSignature.{u1, u2}}
    (T : List (RHLSequent sig))
    (I : RHLStructure.{u1, u2, u3} sig) (M : RHLStructure.{u1, u2, u4} sig)
    (η : RHLHom I M) : Prop :=
  SatisfiesTheory M T ∧
    ∀ (N : RHLStructure.{u1, u2, u5} sig), SatisfiesTheory N T →
      ∀ (f : RHLHom I N), ∃ (g : RHLHom M N), g.comp η = f

/-- Characterization of weak freeness. -/
theorem isWeaklyFree_iff.{u1, u2, u3, u4, u5} {sig : RHLSignature.{u1, u2}}
    (T : List (RHLSequent sig))
    (I : RHLStructure.{u1, u2, u3} sig) (M : RHLStructure.{u1, u2, u4} sig)
    (η : RHLHom I M) :
    IsWeaklyFree.{u1, u2, u3, u4, u5} T I M η ↔
      SatisfiesTheory M T ∧
        ∀ (N : RHLStructure.{u1, u2, u5} sig), SatisfiesTheory N T →
          ∀ (f : RHLHom I N), ∃ (g : RHLHom M N), g.comp η = f :=
  by rfl

/-- A model `(M, η)` is *(strongly) free* for `T` over `I` if `M ⊨ T` and every homomorphism
`I → N` into a model `N ⊨ T` extends to a *unique* homomorphism `M → N` (`main.tex:198`). -/
def IsStronglyFree.{u1, u2, u3, u4, u5} {sig : RHLSignature.{u1, u2}}
    (T : List (RHLSequent sig))
    (I : RHLStructure.{u1, u2, u3} sig) (M : RHLStructure.{u1, u2, u4} sig)
    (η : RHLHom I M) : Prop :=
  SatisfiesTheory M T ∧
    ∀ (N : RHLStructure.{u1, u2, u5} sig), SatisfiesTheory N T →
      ∀ (f : RHLHom I N), ∃! (g : RHLHom M N), g.comp η = f

/-- Characterization of strong freeness. -/
theorem isStronglyFree_iff.{u1, u2, u3, u4, u5} {sig : RHLSignature.{u1, u2}}
    (T : List (RHLSequent sig))
    (I : RHLStructure.{u1, u2, u3} sig) (M : RHLStructure.{u1, u2, u4} sig)
    (η : RHLHom I M) :
    IsStronglyFree.{u1, u2, u3, u4, u5} T I M η ↔
      SatisfiesTheory M T ∧
        ∀ (N : RHLStructure.{u1, u2, u5} sig), SatisfiesTheory N T →
          ∀ (f : RHLHom I N), ∃! (g : RHLHom M N), g.comp η = f :=
  by rfl

/-- Strongly free models are unique up to unique isomorphism (`main.tex:198`). -/
theorem stronglyFree_unique_up_to_iso {sig : RHLSignature.{u, v}}
    {T : List (RHLSequent sig)} {I : RHLStructure.{u, v, w} sig}
    {M₁ M₂ : RHLStructure.{u, v, w'} sig} {η₁ : RHLHom I M₁} {η₂ : RHLHom I M₂}
    (h₁ : IsStronglyFree.{u, v, w, w', w'} T I M₁ η₁)
    (h₂ : IsStronglyFree.{u, v, w, w', w'} T I M₂ η₂) :
    ∃! (φ : RHLIso M₁ M₂), φ.toHom.comp η₁ = η₂ := by
  obtain ⟨g, hg, hg_uniq⟩ := h₁.2 M₂ h₂.1 η₂
  obtain ⟨k, hk, hk_uniq⟩ := h₂.2 M₁ h₁.1 η₁
  have hkg : k.comp g = RHLHom.id M₁ := by
    obtain ⟨u, _, hu_uniq⟩ := h₁.2 M₁ h₁.1 η₁
    have h1 : k.comp g = u := hu_uniq (k.comp g) (by
      change (k.comp g).comp η₁ = η₁
      rw [RHLHom.comp_assoc, hg, hk])
    have h2 : RHLHom.id M₁ = u := hu_uniq (RHLHom.id M₁) (RHLHom.id_comp η₁)
    exact h1.trans h2.symm
  have hgk : g.comp k = RHLHom.id M₂ := by
    obtain ⟨u, _, hu_uniq⟩ := h₂.2 M₂ h₂.1 η₂
    have h1 : g.comp k = u := hu_uniq (g.comp k) (by
      change (g.comp k).comp η₂ = η₂
      rw [RHLHom.comp_assoc, hk, hg])
    have h2 : RHLHom.id M₂ = u := hu_uniq (RHLHom.id M₂) (RHLHom.id_comp η₂)
    exact h1.trans h2.symm
  refine ⟨⟨g, k, hkg, hgk⟩, hg, ?_⟩
  intro φ hφ
  have hto : φ.toHom = g := hg_uniq φ.toHom hφ
  have hinv : φ.invHom = k := hk_uniq φ.invHom (by
    change φ.invHom.comp η₂ = η₁
    calc φ.invHom.comp η₂ = φ.invHom.comp (φ.toHom.comp η₁) := by rw [hφ]
      _ = (φ.invHom.comp φ.toHom).comp η₁ := (RHLHom.comp_assoc _ _ _).symm
      _ = (RHLHom.id M₁).comp η₁ := by rw [φ.left_inv]
      _ = η₁ := RHLHom.id_comp η₁)
  ext s x
  · exact congrFun (congrFun (congrArg RHLHom.toFun hto) s) x
  · exact congrFun (congrFun (congrArg RHLHom.toFun hinv) s) x

/-- Weak freeness does not determine a model uniquely up to isomorphism (`main.tex:196-197`):
on a single sort with the empty theory and initial structure `{0}`, both `Unit` and `Bool`
are weakly free models, yet they are not isomorphic. -/
theorem weaklyFree_not_unique :
    ∃ (sig : RHLSignature.{0, 0}) (T : List (RHLSequent sig))
      (I M₁ M₂ : RHLStructure.{0, 0, 0} sig) (η₁ : RHLHom I M₁) (η₂ : RHLHom I M₂),
      IsWeaklyFree.{0, 0, 0, 0, 0} T I M₁ η₁ ∧
      IsWeaklyFree.{0, 0, 0, 0, 0} T I M₂ η₂ ∧
      IsEmpty (RHLIso M₁ M₂) := by
  let sig : RHLSignature.{0, 0} := ⟨Unit, Empty, Empty.elim⟩
  let I : RHLStructure.{0, 0, 0} sig := ⟨fun _ ↦ Unit, fun r ↦ Empty.elim r⟩
  let M₁ : RHLStructure.{0, 0, 0} sig := ⟨fun _ ↦ Unit, fun r ↦ Empty.elim r⟩
  let M₂ : RHLStructure.{0, 0, 0} sig := ⟨fun _ ↦ Bool, fun r ↦ Empty.elim r⟩
  let η₁ : RHLHom I M₁ := ⟨fun _ _ ↦ (), fun r ↦ Empty.elim r⟩
  let η₂ : RHLHom I M₂ := ⟨fun _ _ ↦ false, fun r ↦ Empty.elim r⟩
  refine ⟨sig, [], I, M₁, M₂, η₁, η₂, ?_, ?_, ?_⟩
  · constructor
    · intro _ h; cases h
    · intro N _ f
      exact ⟨f, by ext s x; rfl⟩
  · constructor
    · intro _ h; cases h
    · intro N _ f
      refine ⟨⟨fun s _ ↦ f.toFun s (), fun r ↦ Empty.elim r⟩, ?_⟩
      ext s x; cases x; rfl
  · refine ⟨fun φ ↦ ?_⟩
    have h0 := congrFun (congrFun (congrArg RHLHom.toFun φ.right_inv) ()) false
    have h1 := congrFun (congrFun (congrArg RHLHom.toFun φ.right_inv) ()) true
    simp only [RHLHom.comp_toFun, RHLHom.id_toFun] at h0 h1
    have heq : φ.invHom.toFun () false = φ.invHom.toFun () true := Subsingleton.elim _ _
    rw [heq] at h0
    exact Bool.false_ne_true (h0.symm.trans h1)

/-! ### Multi-head sequent decomposition (`main.tex:80-82`) -/

/-- For a surjective sequent, splitting a multi-atom conclusion into single-atom sequents is
semantically equivalent (`main.tex:80-82`). -/
theorem satisfies_splitConclusion_iff_of_surjective {sig : RHLSignature.{u, v}}
    (M : RHLStructure.{u, v, w} sig) (seq : RHLSequent sig) (hsurj : seq.IsSurjective) :
    SatisfiesTheory M seq.splitConclusion ↔ SatisfiesSequent M seq := by
  constructor
  · intro h ρ hρ
    refine ⟨fun x ↦ Fin.elim0 (hsurj ▸ x), ?_⟩
    intro a ha
    have hmem : { seq with conclusion := [a] } ∈ seq.splitConclusion :=
      List.mem_map.mpr ⟨a, ha, rfl⟩
    obtain ⟨τ, hτ⟩ := h _ hmem ρ hρ
    have hτeq : τ = fun x ↦ Fin.elim0 (hsurj ▸ x) := by
      funext x; exact Fin.elim0 (hsurj ▸ x)
    rw [← hτeq]
    exact hτ a List.mem_cons_self
  · intro h seq' hseq' ρ hρ
    rcases List.mem_map.mp hseq' with ⟨a, ha, rfl⟩
    obtain ⟨τ, hτ⟩ := h ρ hρ
    exact ⟨τ, fun b hb ↦ by
      rw [List.mem_singleton.mp hb]
      exact hτ a ha⟩

/-- Counterexample showing that for a non-surjective sequent sharing an existential variable
across two conclusion atoms (`x : S ⟹ R₁(x, w) ∧ R₂(x, w)`), splitting into single-atom
sequents is strictly weaker (`main.tex:80-82`, see `README.md` `## Formalization Notes`). -/
theorem satisfies_splitConclusion_not_equiv_non_surjective :
    ∃ (sig : RHLSignature.{0, 0}) (seq : RHLSequent sig) (M : RHLStructure.{0, 0, 0} sig),
      2 ≤ seq.conclusion.length ∧ (∀ s, Nonempty (M.carrier s)) ∧
      SatisfiesTheory M seq.splitConclusion ∧ ¬ SatisfiesSequent M seq := by
  let sig : RHLSignature.{0, 0} :=
    ⟨Unit, Bool, fun _ ↦ [(), ()]⟩
  let a0 : RHLAtom sig (Sum.elim (fun _ : Fin 1 ↦ ()) (fun _ : Fin 1 ↦ ())) :=
    .rel false (fun i ↦ if i.1 = 0 then .inl 0 else .inr 0) (fun i ↦ by
      rcases i with ⟨k, hk⟩
      match k with
      | 0 => rfl
      | 1 => rfl)
  let a1 : RHLAtom sig (Sum.elim (fun _ : Fin 1 ↦ ()) (fun _ : Fin 1 ↦ ())) :=
    .rel true (fun i ↦ if i.1 = 0 then .inl 0 else .inr 0) (fun i ↦ by
      rcases i with ⟨k, hk⟩
      match k with
      | 0 => rfl
      | 1 => rfl)
  let seq : RHLSequent sig :=
    { nPrem := 1
      nExt := 1
      premSort := fun _ ↦ ()
      extSort := fun _ ↦ ()
      premise := [.sort 0]
      conclusion := [a0, a1] }
  let M : RHLStructure.{0, 0, 0} sig :=
    { carrier := fun _ ↦ Bool
      interp := fun r ↦ { t | t ⟨1, Nat.lt_succ_self 1⟩ = r } }
  refine ⟨sig, seq, M, by decide, fun _ ↦ ⟨false⟩, ?_, ?_⟩
  · intro seq' hseq' ρ _
    simp only [RHLSequent.splitConclusion, seq, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hseq'
    rcases hseq' with rfl | rfl
    · refine ⟨fun _ ↦ false, fun a ha ↦ ?_⟩
      rw [List.mem_singleton.mp ha]
      rfl
    · refine ⟨fun _ ↦ true, fun a ha ↦ ?_⟩
      rw [List.mem_singleton.mp ha]
      rfl
  · intro h
    obtain ⟨τ, hτ⟩ := h (fun _ ↦ false) (fun a ha ↦ by
      simp only [seq, List.mem_singleton] at ha; subst ha; trivial)
    have h0 : SatisfiesAtom M (combineAssign (fun _ ↦ false) τ) a0 :=
      hτ _ List.mem_cons_self
    have h1 : SatisfiesAtom M (combineAssign (fun _ ↦ false) τ) a1 :=
      hτ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hf : τ 0 = false := h0
    have ht : τ 0 = true := h1
    exact Bool.false_ne_true (hf.symm.trans ht)

/-! ### Premise equality elimination (`main.tex:103-104`) -/

/-- Eliminate a premise equality atom `u ≡ v` by merging `v` into `u` via a sort-preserving
variable substitution `subst : Fin seq.nPrem → Fin mPrem` (`main.tex:103-104`). -/
@[expose]
def eliminatePremiseEq {sig : RHLSignature.{u, v}} (seq : RHLSequent sig)
    (mPrem : ℕ) (newPremSort : Fin mPrem → sig.Sorts)
    (subst : Fin seq.nPrem → Fin mPrem)
    (hsubst : ∀ x, newPremSort (subst x) = seq.premSort x)
    (remPremise : List (RHLAtom sig seq.premSort)) : RHLSequent sig where
  nPrem := mPrem
  nExt := seq.nExt
  premSort := newPremSort
  extSort := seq.extSort
  premise := remPremise.map (RHLAtom.mapVars subst hsubst)
  conclusion := seq.conclusion.map
    (RHLAtom.mapVars (Sum.map subst id) (fun x ↦ by cases x with
      | inl i => exact hsubst i
      | inr j => rfl))

/-- Eliminating a premise equality atom `u ≡ v` by substituting `v` with `u` yields a
semantically equivalent sequent on every relational structure (`main.tex:103-104`). -/
theorem satisfies_eliminatePremiseEq_iff {sig : RHLSignature.{u, v}}
    (M : RHLStructure.{u, v, w} sig) (seq : RHLSequent sig)
    (u v : Fin seq.nPrem) (heq : seq.premSort u = seq.premSort v)
    (remPremise : List (RHLAtom sig seq.premSort))
    (hprem : seq.premise = RHLAtom.eq u v heq :: remPremise)
    (mPrem : ℕ) (newPremSort : Fin mPrem → sig.Sorts)
    (subst : Fin seq.nPrem → Fin mPrem)
    (hsubst : ∀ x, newPremSort (subst x) = seq.premSort x)
    (huv : subst u = subst v)
    (sec : Fin mPrem → Fin seq.nPrem)
    (hsec_right : ∀ y, subst (sec y) = y)
    (hsec_left : ∀ x, sec (subst x) = x ∨ (x = v ∧ sec (subst x) = u)) :
    SatisfiesSequent M (eliminatePremiseEq seq mPrem newPremSort subst hsubst remPremise) ↔
      SatisfiesSequent M seq := by
  have h_sum : ∀ (ρ' : ∀ y : Fin mPrem, M.carrier (newPremSort y))
      (τ : ∀ z : Fin seq.nExt, M.carrier (seq.extSort z)) (x : Fin seq.nPrem ⊕ Fin seq.nExt),
      castSort (M := M) (by cases x with
        | inl i => exact hsubst i
        | inr j => rfl)
        (combineAssign ρ' τ (Sum.map subst id x)) =
        combineAssign (fun i ↦ castSort (hsubst i) (ρ' (subst i))) τ x := by
    intro ρ' τ x
    cases x with
    | inl i => rfl
    | inr j => rfl
  have hsec_sort : ∀ y : Fin mPrem, seq.premSort (sec y) = newPremSort y := fun y ↦
    (hsubst (sec y)).symm.trans (congrArg newPremSort (hsec_right y))
  constructor
  · intro h ρ hρ
    dsimp only [SatisfiesSequent, eliminatePremiseEq] at h
    rw [hprem, satisfiesFormula_cons] at hρ
    rcases hρ with ⟨hρ_eq, hρ_rem⟩
    simp only [satisfiesAtom_eq] at hρ_eq
    let ρ' : ∀ y : Fin mPrem, M.carrier (newPremSort y) :=
      fun y ↦ castSort (hsec_sort y) (ρ (sec y))
    have hρ_agree : ∀ i : Fin seq.nPrem, castSort (hsubst i) (ρ' (subst i)) = ρ i := by
      intro i
      dsimp only [ρ']
      rw [castSort_trans]
      rcases hsec_left i with hi | ⟨hiv, hi⟩
      · have hgen : ∀ (k : Fin seq.nPrem) (hk : k = i) (hp : seq.premSort k = seq.premSort i),
            castSort hp (ρ k) = ρ i := by
          rintro _ rfl _; rfl
        exact hgen (sec (subst i)) hi _
      · subst hiv
        have hgen : ∀ (k : Fin seq.nPrem) (hk : k = u) (hp : seq.premSort k = seq.premSort i),
            castSort hp (ρ k) = ρ i := by
          rintro _ rfl _; exact hρ_eq
        exact hgen (sec (subst i)) hi _
    have hρ'_prem : SatisfiesFormula M ρ' (remPremise.map (RHLAtom.mapVars subst hsubst)) := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
      rw [satisfiesAtom_mapVars]
      have hfun : (fun x ↦ castSort (hsubst x) (ρ' (subst x))) = ρ := funext hρ_agree
      rw [hfun]
      exact hρ_rem b hb
    obtain ⟨τ, hτ⟩ := h ρ' hρ'_prem
    refine ⟨τ, fun b hb ↦ ?_⟩
    have hm : SatisfiesAtom M (combineAssign ρ' τ)
        (b.mapVars (Sum.map subst id) (fun x ↦ by cases x with
          | inl i => exact hsubst i
          | inr j => rfl)) :=
      hτ _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    rw [satisfiesAtom_mapVars] at hm
    have hfun : (fun x ↦ castSort (by cases x with
        | inl i => exact hsubst i
        | inr j => rfl) (combineAssign ρ' τ (Sum.map subst id x))) =
        combineAssign ρ τ := by
      funext x
      rw [h_sum]
      cases x with
      | inl i => exact hρ_agree i
      | inr j => rfl
    rwa [hfun] at hm
  · intro h
    dsimp only [SatisfiesSequent, eliminatePremiseEq]
    intro ρ' hρ'
    let ρ : ∀ i : Fin seq.nPrem, M.carrier (seq.premSort i) :=
      fun i ↦ castSort (hsubst i) (ρ' (subst i))
    have hρ_prem : SatisfiesFormula M ρ seq.premise := by
      rw [hprem, satisfiesFormula_cons]
      refine ⟨?_, ?_⟩
      · simp only [satisfiesAtom_eq, ρ]
        rw [castSort_trans]
        have hgen : ∀ (y₁ y₂ : Fin mPrem) (hy : y₁ = y₂)
            (hp₁ : newPremSort y₁ = seq.premSort v) (hp₂ : newPremSort y₂ = seq.premSort v),
            castSort hp₁ (ρ' y₁) = castSort hp₂ (ρ' y₂) := by
          rintro y _ rfl _ _; rfl
        exact hgen (subst u) (subst v) huv _ _
      · intro b hb
        have hm := hρ' _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
        exact (satisfiesAtom_mapVars M subst hsubst ρ' b).mp hm
    obtain ⟨τ, hτ⟩ := h ρ hρ_prem
    refine ⟨τ, fun a ha ↦ ?_⟩
    rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
    rw [satisfiesAtom_mapVars]
    have hfun : (fun x ↦ castSort (by cases x with
        | inl i => exact hsubst i
        | inr j => rfl) (combineAssign ρ' τ (Sum.map subst id x))) =
        combineAssign ρ τ := funext (h_sum ρ' τ)
    rw [hfun]
    exact hτ b hb

end Papers.arxiv_2302_05792
