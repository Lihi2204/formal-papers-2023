module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Jenei, "Densification in classes of
   involutive commutative residuated lattices", arXiv:2312.05845,
   https://arxiv.org/abs/2312.05845. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2312.05845/README.md.
-/

public import Mathlib.ModelTheory.Satisfiability
public import Papers.arxiv_2312_05845.FLeVariety

import Mathlib.ModelTheory.DirectLimit
import Mathlib.ModelTheory.Skolem

/-!
# Baldi–Terui Densification for Lattice-Ordered Varieties

This module formalizes Baldi–Terui's model-theoretic densification criterion (`Proposition 4.1`,
`BaldiTeruiREF`, citing Baldi–Terui Proposition 2.2) in Section 4 of Sándor Jenei,
*"Densification in classes of involutive commutative residuated lattices"* (`arXiv:2312.05845`,
lines 1374–1380): every nontrivial chain of cardinality $\delta > 1$ in a densifiable
lattice-ordered variety embeds into a dense chain of cardinality $\delta + \aleph_0 + |L|$.

## Main declarations

- `HasLatticeTerms`, `latMeet`, `latSup`, `latLe`, `latLt`, `IsLatGap`, `IsLatDenseOrder`:
  lattice order and gap/density predicates induced by binary join and meet symbols in an algebraic
  first-order language.
- `latticeFinEquations`, `varietyTheory`, `IsLatticeVariety`, `latticeOfChainModel`:
  lattice-variety axioms and induced `Lattice` structure on models.
- `IsChainModel`, `IsDensifiable`: chains in a variety and variety densifiability.
- `baldi_terui_densification`: Baldi–Terui Proposition 4.1 (`BaldiTeruiREF`) via compactness,
  elementary substructure extraction, direct limit of gap-filling steps, and upward
  Löwenheim–Skolem.
- `exists_countable_dense_chain_of_countable_densifiable`: countable specialization for
  countable languages.

## Source correspondence

- `IULfp_SSC.tex` (Section 4, lines 1374–1380):
  Proposition 4.1 (`BaldiTeruiREF`).
-/

@[expose] public section

namespace Papers.arxiv_2312_05845

open FirstOrder Cardinal
open FirstOrder.Language

universe u w

section LatticeVarietiesAndBaldiTerui

/-- Typeclass providing binary meet and join symbols in an algebraic language `L`. -/
class HasLatticeTerms (L : FirstOrder.Language.{u, 0}) : Type u where
  /-- Binary meet symbol `⊓`. -/ meetSym : L.Functions 2
  /-- Binary join symbol `⊔`. -/ supSym : L.Functions 2

instance instHasLatticeTermsFLe : HasLatticeTerms FLeLanguage where
  meetSym := FLeFunc.inf; supSym := FLeFunc.sup

instance instHasLatticeTermsBoundedFLe : HasLatticeTerms BoundedFLeLanguage where
  meetSym := BoundedFLeFunc.inf; supSym := BoundedFLeFunc.sup

/-- Lattice meet interpreted via `HasLatticeTerms.meetSym`. -/
def latMeet (L : FirstOrder.Language.{u, 0}) [HasLatticeTerms L] {M : Type*} [L.Structure M]
    (x y : M) : M := Structure.funMap (L := L) HasLatticeTerms.meetSym ![x, y]
/-- Lattice join interpreted via `HasLatticeTerms.supSym`. -/
def latSup (L : FirstOrder.Language.{u, 0}) [HasLatticeTerms L] {M : Type*} [L.Structure M]
    (x y : M) : M := Structure.funMap (L := L) HasLatticeTerms.supSym ![x, y]
/-- Induced lattice order `x ≤ y ↔ x ⊔ y = y`. -/
def latLe (L : FirstOrder.Language.{u, 0}) [HasLatticeTerms L] {M : Type*} [L.Structure M]
    (x y : M) : Prop := latSup L x y = y
/-- Induced strict lattice order `x < y ↔ x ≤ y ∧ ¬ (y ≤ x)`. -/
def latLt (L : FirstOrder.Language.{u, 0}) [HasLatticeTerms L] {M : Type*} [L.Structure M]
    (x y : M) : Prop := latLe L x y ∧ ¬ latLe L y x
/-- A gap `(x₁, x₂)` with respect to `latLt`. -/
def IsLatGap (L : FirstOrder.Language.{u, 0}) [HasLatticeTerms L] {M : Type*} [L.Structure M]
    (x₁ x₂ : M) : Prop := latLt L x₁ x₂ ∧ ¬ ∃ y : M, latLt L x₁ y ∧ latLt L y x₂
/-- Nontrivial dense order predicate with respect to `latLt`. -/
def IsLatDenseOrder (L : FirstOrder.Language.{u, 0}) [HasLatticeTerms L] (M : Type*)
    [L.Structure M] : Prop :=
  Nontrivial M ∧ ∀ x y : M, latLt L x y → ∃ z : M, latLt L x z ∧ latLt L z y

@[simp] theorem latLe_fle_iff {M : Type*} [FLeAlgebra M] [CompatibleFLe M] {x y : M} :
    latLe FLeLanguage x y ↔ x ≤ y := by
  simp [latLe, latSup, HasLatticeTerms.supSym, CompatibleFLe.funMap_sup]
@[simp] theorem latLt_fle_iff {M : Type*} [FLeAlgebra M] [CompatibleFLe M] {x y : M} :
    latLt FLeLanguage x y ↔ x < y := by
  simp [latLt, lt_iff_le_not_ge]
@[simp] theorem isLatGap_fle_iff {M : Type*} [FLeAlgebra M] [CompatibleFLe M] {x y : M} :
    IsLatGap FLeLanguage x y ↔ IsGap x y :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨latLt_fle_iff.mp h1, fun ⟨c, hc1, hc2⟩ ↦
      h2 ⟨c, latLt_fle_iff.mpr hc1, latLt_fle_iff.mpr hc2⟩⟩,
   fun ⟨h1, h2⟩ ↦ ⟨latLt_fle_iff.mpr h1, fun ⟨c, hc1, hc2⟩ ↦
      h2 ⟨c, latLt_fle_iff.mp hc1, latLt_fle_iff.mp hc2⟩⟩⟩
@[simp] theorem isLatDenseOrder_fle_iff {M : Type*} [FLeAlgebra M] [CompatibleFLe M] :
    IsLatDenseOrder FLeLanguage M ↔ IsDenseOrder M :=
  ⟨fun ⟨hnt, h⟩ ↦ ⟨hnt, ⟨fun x y hxy ↦ by
      simpa only [latLt_fle_iff] using h x y (latLt_fle_iff.mpr hxy)⟩⟩,
   fun ⟨hnt, hd⟩ ↦ ⟨hnt, fun x y hxy ↦ by
      simpa only [latLt_fle_iff] using hd.dense x y (latLt_fle_iff.mp hxy)⟩⟩

/-- First-order embeddings preserve and reflect `latLe`. -/
theorem latLe_map_iff {L : FirstOrder.Language.{u, 0}} [HasLatticeTerms L]
    {M N : Type*} [L.Structure M] [L.Structure N] (e : M ↪[L] N) {x y : M} :
    latLe L (e x) (e y) ↔ latLe L x y := by
  have heq : (e ∘ ![x, y]) = ![e x, e y] := by funext i; fin_cases i <;> rfl
  simp only [latLe, latSup]; rw [← heq, ← e.map_fun, e.injective.eq_iff]

/-- First-order embeddings preserve and reflect `latLt`. -/
theorem latLt_map_iff {L : FirstOrder.Language.{u, 0}} [HasLatticeTerms L]
    {M N : Type*} [L.Structure M] [L.Structure N] (e : M ↪[L] N) {x y : M} :
    latLt L (e x) (e y) ↔ latLt L x y := by simp only [latLt, latLe_map_iff]

/-- Indexed family of the six lattice equations over `L`. -/
def latticeEq (L : FirstOrder.Language.{u, 0}) [HasLatticeTerms L] : Fin 6 → L.FinEquation
  | 0 => ⟨2, Functions.apply₂ HasLatticeTerms.supSym (Term.var 0) (Term.var 1),
      Functions.apply₂ HasLatticeTerms.supSym (Term.var 1) (Term.var 0)⟩
  | 1 => ⟨3, Functions.apply₂ HasLatticeTerms.supSym
      (Functions.apply₂ HasLatticeTerms.supSym (Term.var 0) (Term.var 1)) (Term.var 2),
      Functions.apply₂ HasLatticeTerms.supSym (Term.var 0)
        (Functions.apply₂ HasLatticeTerms.supSym (Term.var 1) (Term.var 2))⟩
  | 2 => ⟨2, Functions.apply₂ HasLatticeTerms.supSym (Term.var 0)
      (Functions.apply₂ HasLatticeTerms.meetSym (Term.var 0) (Term.var 1)), Term.var 0⟩
  | 3 => ⟨2, Functions.apply₂ HasLatticeTerms.meetSym (Term.var 0) (Term.var 1),
      Functions.apply₂ HasLatticeTerms.meetSym (Term.var 1) (Term.var 0)⟩
  | 4 => ⟨3, Functions.apply₂ HasLatticeTerms.meetSym
      (Functions.apply₂ HasLatticeTerms.meetSym (Term.var 0) (Term.var 1)) (Term.var 2),
      Functions.apply₂ HasLatticeTerms.meetSym (Term.var 0)
        (Functions.apply₂ HasLatticeTerms.meetSym (Term.var 1) (Term.var 2))⟩
  | 5 => ⟨2, Functions.apply₂ HasLatticeTerms.meetSym (Term.var 0)
      (Functions.apply₂ HasLatticeTerms.supSym (Term.var 0) (Term.var 1)), Term.var 0⟩

/-- Set of the six finitary lattice identities over `L`. -/
def latticeFinEquations (L : FirstOrder.Language.{u, 0}) [HasLatticeTerms L] :
    Set L.FinEquation := Set.range (latticeEq L)

/-- First-order theory associated to a variety `V`. -/
def varietyTheory {L : FirstOrder.Language.{u, 0}} (V : L.Variety) : L.Theory :=
  (fun e : L.FinEquation ↦ equationSentence e.2.1 e.2.2) '' V.equations

/-- Modeling `varietyTheory V` is equivalent to `V.Models`. -/
@[simp] theorem varietyModelTheoryIff {L : FirstOrder.Language.{u, 0}} (V : L.Variety)
    (M : Type*) [L.Structure M] : M ⊨ varietyTheory V ↔ V.Models M := by
  simp only [varietyTheory, Theory.model_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, realize_equationSentence, Variety.models_iff]

/-- Typeclass asserting that every model of `V` satisfies the lattice identities. -/
class IsLatticeVariety {L : FirstOrder.Language.{u, 0}} [HasLatticeTerms L]
    (V : L.Variety) : Prop where
  /-- All six lattice identities are semantic consequences of `varietyTheory V`. -/
  models_lattice : ∀ i : Fin 6, varietyTheory V ⊨ᵇ equationSentence (latticeEq L i).2.1
    (latticeEq L i).2.2

private lemma isLatticeVariety_of_subset {L : FirstOrder.Language.{u, 0}} [HasLatticeTerms L]
    {V : L.Variety} (hsub : latticeFinEquations L ⊆ V.equations) : IsLatticeVariety V where
  models_lattice i := Theory.models_sentence_of_mem ⟨_, hsub ⟨i, rfl⟩, rfl⟩

private lemma latticeFinEquations_sub_oddInvolutive :
    latticeFinEquations FLeLanguage ⊆ oddInvolutiveFLeVariety.equations := by
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨.supComm, rfl⟩
  · exact ⟨.supAssoc, rfl⟩
  · exact ⟨.supInfAbsorb, rfl⟩
  · exact ⟨.infComm, rfl⟩
  · exact ⟨.infAssoc, rfl⟩
  · exact ⟨.infSupAbsorb, rfl⟩

instance instIsLatticeVarietyOddInvolutiveFLe : IsLatticeVariety oddInvolutiveFLeVariety :=
  isLatticeVariety_of_subset latticeFinEquations_sub_oddInvolutive

instance instIsLatticeVarietySemilinearOddInvolutiveFLe :
    IsLatticeVariety semilinearOddInvolutiveFLeVariety :=
  isLatticeVariety_of_subset (latticeFinEquations_sub_oddInvolutive.trans (Set.subset_insert _ _))

instance instIsLatticeVarietyIdempSymmSemilinear :
    IsLatticeVariety idempSymmSemilinearOddInvolutiveFLeVariety :=
  isLatticeVariety_of_subset (latticeFinEquations_sub_oddInvolutive.trans
    ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))

instance instIsLatticeVarietyIulFp : IsLatticeVariety iulFpVariety :=
  isLatticeVariety_of_subset <| by
    rintro _ ⟨i, rfl⟩
    refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ?_))
    fin_cases i
    · exact ⟨_, ⟨.supComm, rfl⟩, by simp [liftFLeEquation_def,
        OddInvolutiveFLeAxiom.toFinEquation_supComm, latticeEq, HasLatticeTerms.supSym]⟩
    · exact ⟨_, ⟨.supAssoc, rfl⟩, by simp [liftFLeEquation_def,
        OddInvolutiveFLeAxiom.toFinEquation_supAssoc, latticeEq, HasLatticeTerms.supSym]⟩
    · exact ⟨_, ⟨.supInfAbsorb, rfl⟩, by simp [liftFLeEquation_def,
        OddInvolutiveFLeAxiom.toFinEquation_supInfAbsorb, latticeEq, HasLatticeTerms.supSym,
        HasLatticeTerms.meetSym]⟩
    · exact ⟨_, ⟨.infComm, rfl⟩, by simp [liftFLeEquation_def,
        OddInvolutiveFLeAxiom.toFinEquation_infComm, latticeEq, HasLatticeTerms.meetSym]⟩
    · exact ⟨_, ⟨.infAssoc, rfl⟩, by simp [liftFLeEquation_def,
        OddInvolutiveFLeAxiom.toFinEquation_infAssoc, latticeEq, HasLatticeTerms.meetSym]⟩
    · exact ⟨_, ⟨.infSupAbsorb, rfl⟩, by simp [liftFLeEquation_def,
        OddInvolutiveFLeAxiom.toFinEquation_infSupAbsorb, latticeEq, HasLatticeTerms.supSym,
        HasLatticeTerms.meetSym]⟩

/-- Every model `M` of a lattice variety `V` carries a canonical `Lattice M`. -/
@[instance_reducible]
noncomputable def latticeOfChainModel {L : FirstOrder.Language.{u, 0}} [HasLatticeTerms L]
    (V : L.Variety) [hV : IsLatticeVariety V] (M : Type*) [L.Structure M]
    (hM : V.Models M) : Lattice M :=
  let hsat (i : Fin 6) : SatisfiesEquation M (latticeEq L i).2.1 (latticeEq L i).2.2 := by
    classical
    by_cases hne : Nonempty M
    · have _ : M ⊨ varietyTheory V := (varietyModelTheoryIff V M).mpr hM
      exact (realize_equationSentence _ _).mp ((hV.models_lattice i).realize_sentence M)
    · have hpos : 0 < (latticeEq L i).1 := by fin_cases i <;> exact Nat.zero_lt_succ _
      exact fun v ↦ False.elim (hne ⟨v ⟨0, hpos⟩⟩)
  latticeOfAxioms (latSup L) (latMeet L)
    (fun x y ↦ by simpa [latSup, latticeEq] using hsat 0 ![x, y])
    (fun x y z ↦ by simpa [latSup, latticeEq] using hsat 1 ![x, y, z])
    (fun x y ↦ by simpa [latSup, latMeet, latticeEq] using hsat 2 ![x, y])
    (fun x y ↦ by simpa [latMeet, latticeEq] using hsat 3 ![x, y])
    (fun x y z ↦ by simpa [latMeet, latticeEq] using hsat 4 ![x, y, z])
    (fun x y ↦ by simpa [latSup, latMeet, latticeEq] using hsat 5 ![x, y])

/-- Chain in a lattice-ordered variety `V`. -/
def IsChainModel {L : FirstOrder.Language.{u, 0}} [HasLatticeTerms L] (V : L.Variety)
    (M : Type*) [L.Structure M] : Prop := V.Models M ∧ ∀ x y : M, latLe L x y ∨ latLe L y x

@[simp, grind =] theorem isChainModel_iff {L : FirstOrder.Language.{u, 0}} [HasLatticeTerms L]
    (V : L.Variety) (M : Type*) [L.Structure M] :
    IsChainModel V M ↔ V.Models M ∧ ∀ x y : M, latLe L x y ∨ latLe L y x := Iff.rfl

/-- Compatibility between `IsChainModel` and `[FLeAlgebra M] [CompatibleFLe M] [IsLinearFLe M]`. -/
theorem isChainModel_of_isLinearFLe {M : Type*} [FLeAlgebra M] [CompatibleFLe M]
    (V : FLeLanguage.Variety) (hM : V.Models M) [IsLinearFLe M] : IsChainModel V M :=
  ⟨hM, fun x y ↦ by simpa only [latLe_fle_iff] using linearFLe_le_total x y⟩

/-- A lattice-ordered variety `V` is densifiable if every gap of every chain in `V` can be filled
by an embedding into another chain in `V`. -/
def IsDensifiable {L : FirstOrder.Language.{u, 0}} [HasLatticeTerms L] (V : L.Variety) : Prop :=
  ∀ (X : Type w) [L.Structure X], IsChainModel V X → ∀ x₁ x₂ : X, IsLatGap L x₁ x₂ →
    ∃ (Y : Type w) (_ : L.Structure Y) (ι : X ↪[L] Y) (y : Y),
      IsChainModel V Y ∧ latLt L (ι x₁) y ∧ latLt L y (ι x₂)

/-- First-order sentence expressing totality of `latLe`. -/
def chainSentence (L : FirstOrder.Language.{u, 0}) [HasLatticeTerms L] : L.Sentence :=
  let t0 : L.Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 0)
  let t1 : L.Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 1)
  ((Functions.apply₂ HasLatticeTerms.supSym t0 t1).bdEqual t1 ⊔
    (Functions.apply₂ HasLatticeTerms.supSym t1 t0).bdEqual t0).alls

@[simp] theorem realize_chainSentence {L : FirstOrder.Language.{u, 0}} [HasLatticeTerms L]
    (M : Type*) [L.Structure M] :
    M ⊨ chainSentence L ↔ ∀ x y : M, latLe L x y ∨ latLe L y x := by
  rw [chainSentence, Sentence.Realize, BoundedFormula.realize_alls]
  refine ⟨fun h x y ↦ ?_, fun h xs ↦ ?_⟩
  · simpa [latLe, latSup] using h ![x, y]
  · simpa [latLe, latSup] using h (xs 0) (xs 1)

/-- First-order sentence expressing density (`∀ x y, x < y → ∃ z, x < z ∧ z < y`). -/
def denseSentence (L : FirstOrder.Language.{u, 0}) [HasLatticeTerms L] : L.Sentence :=
  let leF {n : ℕ} (a b : L.Term (Empty ⊕ Fin n)) : L.BoundedFormula Empty n :=
    (Functions.apply₂ HasLatticeTerms.supSym a b).bdEqual b
  let ltF {n : ℕ} (a b : L.Term (Empty ⊕ Fin n)) : L.BoundedFormula Empty n :=
    leF a b ⊓ (leF b a).not
  let x2 : L.Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 0)
  let y2 : L.Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 1)
  let x3 : L.Term (Empty ⊕ Fin 3) := Term.var (Sum.inr 0)
  let y3 : L.Term (Empty ⊕ Fin 3) := Term.var (Sum.inr 1)
  let z3 : L.Term (Empty ⊕ Fin 3) := Term.var (Sum.inr 2)
  ((ltF x2 y2).imp ((ltF x3 z3 ⊓ ltF z3 y3).ex)).alls

@[simp] theorem realize_denseSentence {L : FirstOrder.Language.{u, 0}} [HasLatticeTerms L]
    (M : Type*) [L.Structure M] :
    M ⊨ denseSentence L ↔ ∀ x y : M, latLt L x y → ∃ z : M, latLt L x z ∧ latLt L z y := by
  simp only [denseSentence, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex, Term.realize_functions_apply₂,
    Term.realize_var, Sum.elim_inr]
  refine ⟨fun h x y hxy ↦ ?_, fun h xs hxs ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h ![x, y] (by simpa [latLt, latLe, latSup] using hxy)
    exact ⟨z, by simpa [latLt, latLe, latSup, Fin.snoc] using hz⟩
  · obtain ⟨z, hz1, hz2⟩ := h (xs 0) (xs 1) (by simpa [latLt, latLe, latSup] using hxs)
    exact ⟨z, by simpa [latLt, latLe, latSup, Fin.snoc] using ⟨hz1, hz2⟩⟩

private lemma infinite_of_isLatDenseOrder {L : FirstOrder.Language.{u, 0}} [HasLatticeTerms L]
    (V : L.Variety) [IsLatticeVariety V] (M : Type*) [L.Structure M] (hM : IsChainModel V M)
    (hd : IsLatDenseOrder L M) : Infinite M := by
  let lat := latticeOfChainModel V M hM.1
  have hle_anti {x y : M} (h1 : latLe L x y) (h2 : latLe L y x) : x = y :=
    @le_antisymm M lat.toPartialOrder x y h1 h2
  have hlt_trans {x y z : M} (h1 : latLt L x y) (h2 : latLt L y z) : latLt L x z :=
    @lt_trans M lat.toPreorder x y z h1 h2
  have hlt_irrefl {x : M} (h : latLt L x x) : False := @lt_irrefl M lat.toPreorder x h
  obtain ⟨a, b, hab⟩ := hd.1
  have hlt : ∃ p q : M, latLt L p q := by
    rcases hM.2 a b with h1 | h2
    · exact ⟨a, b, h1, fun hba ↦ hab (hle_anti h1 hba)⟩
    · exact ⟨b, a, h2, fun hab' ↦ hab (hle_anti hab' h2)⟩
  obtain ⟨p, q, hpq⟩ := hlt
  have hstep : ∀ x : M, latLt L x q → ∃ y : M, latLt L x y ∧ latLt L y q := fun x hx ↦ hd.2 x q hx
  let f : ℕ → {x : M // latLt L x q} :=
    Nat.rec ⟨p, hpq⟩ fun _ cur ↦ ⟨(hstep cur.1 cur.2).choose, (hstep cur.1 cur.2).choose_spec.2⟩
  have hmono (n : ℕ) : latLt L (f n).1 (f (n + 1)).1 := (hstep (f n).1 (f n).2).choose_spec.1
  have hstrict {m n : ℕ} (hmn : m < n) : latLt L (f m).1 (f n).1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hmn); clear hmn
    induction k with
    | zero => simpa using hmono m
    | succ k ih => exact hlt_trans ih (by simpa [add_assoc] using hmono (m + 1 + k))
  refine Infinite.of_injective (fun n : ℕ ↦ (f n).1) fun m n heq ↦ ?_
  dsimp only at heq
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact False.elim (hlt_irrefl (heq ▸ hstrict hmn))
  · rfl
  · exact False.elim (hlt_irrefl (heq.symm ▸ hstrict hnm))

private structure ChainModelObj (L : FirstOrder.Language.{u, 0}) [HasLatticeTerms L]
    (V : L.Variety) : Type (max u w + 1) where
  carrier : Type (max u w)
  [str : L.Structure carrier]
  [ne : Nonempty carrier]
  isChain : IsChainModel V carrier

attribute [local instance] ChainModelObj.str ChainModelObj.ne

private noncomputable def gapFillStep {L : FirstOrder.Language.{u, 0}} [L.IsAlgebraic]
    [HasLatticeTerms L] (V : L.Variety) (h_dens : IsDensifiable.{u, max u w} V)
    (M : ChainModelObj.{u, w} L V) :
    Σ' (M' : ChainModelObj.{u, w} L V) (ι : M.carrier ↪[L] M'.carrier),
      (∀ x₁ x₂ : M.carrier, IsLatGap L x₁ x₂ →
        ∃ y : M'.carrier, latLt L (ι x₁) y ∧ latLt L y (ι x₂)) ∧
      #M'.carrier ≤ #M.carrier + ℵ₀ + Cardinal.lift.{w} L.card := by
  classical
  let Gaps : Type (max u w) := {p : M.carrier × M.carrier // IsLatGap L p.1 p.2}
  let C : Type (max u w) := M.carrier ⊕ Gaps
  let L' : Language.{max u w, 0} := L[[C]]
  let φC : L →ᴸ L' := L.lhomWithConstants C
  let latLeS (t₁ t₂ : L'.Term Empty) : L'.Sentence :=
    Term.equal (Functions.apply₂ (φC.onFunction HasLatticeTerms.supSym) t₁ t₂) t₂
  let latLtS (t₁ t₂ : L'.Term Empty) : L'.Sentence := latLeS t₁ t₂ ⊓ (latLeS t₂ t₁).not
  let T_var : L'.Theory := φC.onTheory (insert (chainSentence L) (varietyTheory V))
  let T_ne : L'.Theory := {φ : L'.Sentence | ∃ (a b : M.carrier), a ≠ b ∧
    φ = (Term.equal (Constants.term (L.con (Sum.inl a : C)))
      (Constants.term (L.con (Sum.inl b : C)))).not}
  let T_fun : L'.Theory := {φ : L'.Sentence | ∃ (n : ℕ) (f : L.Functions n) (x : Fin n → M.carrier),
    φ = Term.equal (Term.func (φC.onFunction f) fun i ↦ Constants.term (L.con (Sum.inl (x i) : C)))
      (Constants.term (L.con (Sum.inl (Structure.funMap f x) : C)))}
  let T_base : L'.Theory := T_var ∪ T_ne ∪ T_fun
  let gapSent (g : Gaps) : L'.Sentence :=
    latLtS (Constants.term (L.con (Sum.inl g.1.1 : C))) (Constants.term (L.con (Sum.inr g : C))) ⊓
    latLtS (Constants.term (L.con (Sum.inr g : C))) (Constants.term (L.con (Sum.inl g.1.2 : C)))
  let T : L'.Theory := T_base ∪ Set.range gapSent
  have hfin_sat (S : Finset Gaps) : (T_base ∪ gapSent '' (S : Set Gaps)).IsSatisfiable := by
    have hind (S₀ : Finset Gaps) :
        ∃ (N : ChainModelObj.{u, w} L V) (ι : M.carrier ↪[L] N.carrier) (w : Gaps → N.carrier),
          ∀ g ∈ S₀, latLt L (ι g.1.1) (w g) ∧ latLt L (w g) (ι g.1.2) := by
      induction S₀ using Finset.induction with
      | empty => exact ⟨M, Embedding.refl L M.carrier, fun _ ↦ Classical.arbitrary M.carrier,
          fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
      | @insert g S' hg ih =>
        obtain ⟨N, ι, w, hw⟩ := ih
        have hlt_N : latLt L (ι g.1.1) (ι g.1.2) := (latLt_map_iff ι).mpr g.2.1
        by_cases hex : ∃ y : N.carrier, latLt L (ι g.1.1) y ∧ latLt L y (ι g.1.2)
        · obtain ⟨y, hy1, hy2⟩ := hex
          refine ⟨N, ι, Function.update w g y, fun g' hg' ↦ ?_⟩
          rcases Finset.mem_insert.mp hg' with rfl | hgS'
          · simpa using ⟨hy1, hy2⟩
          · simpa [Function.update_of_ne (fun h ↦ hg (h ▸ hgS') : g' ≠ g)] using hw g' hgS'
        · obtain ⟨Y, sY, κ, y, hYc, hy1, hy2⟩ :=
            h_dens N.carrier N.isChain (ι g.1.1) (ι g.1.2) ⟨hlt_N, hex⟩
          have _ : Nonempty Y := ⟨y⟩
          refine ⟨⟨Y, hYc⟩, κ.comp ι, Function.update (fun h ↦ κ (w h)) g y, fun g' hg' ↦ ?_⟩
          rcases Finset.mem_insert.mp hg' with rfl | hgS'
          · simpa using ⟨hy1, hy2⟩
          · rw [Function.update_of_ne (fun h ↦ hg (h ▸ hgS') : g' ≠ g), Embedding.comp_apply,
              Embedding.comp_apply, latLt_map_iff, latLt_map_iff]
            exact hw g' hgS'
    obtain ⟨N, ι, w, hw⟩ := hind S
    let _ : (constantsOn C).Structure N.carrier := constantsOn.structure (Sum.elim ι w)
    have _ : φC.IsExpansionOn N.carrier := L.withConstants_expansion C
    have hN_var : N.carrier ⊨ T_var := by
      rw [LHom.onTheory_model, Theory.model_insert_iff,
        realize_chainSentence, varietyModelTheoryIff]
      exact ⟨N.isChain.2, N.isChain.1⟩
    have hN_ne : N.carrier ⊨ T_ne := by
      rw [Theory.model_iff]; rintro _ ⟨a, b, hab, rfl⟩
      simp only [Sentence.Realize, Formula.realize_not, Formula.realize_equal,
        Term.realize_constants]
      exact fun heq ↦ hab (ι.injective heq)
    have hN_fun : N.carrier ⊨ T_fun := by
      rw [Theory.model_iff]; rintro _ ⟨n, f, x, rfl⟩
      simp only [Sentence.Realize, Formula.realize_equal, Term.realize_func, Term.realize_constants]
      change Structure.funMap (L := L[[C]]) (Sum.inl f) (fun i ↦ ι (x i)) =
        ι (Structure.funMap (L := L) f x)
      rw [withConstants_funMap_sumInl]; exact (ι.map_fun f x).symm
    have hN_gap : N.carrier ⊨ (gapSent '' (S : Set Gaps)) := by
      rw [Theory.model_iff]; rintro _ ⟨g, hg, rfl⟩
      obtain ⟨h1, h2⟩ := hw g hg
      simp only [gapSent, latLtS, latLeS, Sentence.Realize, Formula.realize_inf,
        Formula.realize_not, Formula.realize_equal, Term.realize_functions_apply₂,
        Term.realize_constants]
      change (Structure.funMap (L := L[[C]]) (Sum.inl HasLatticeTerms.supSym)
          ![ι g.1.1, w g] = w g ∧
          ¬ Structure.funMap (L := L[[C]]) (Sum.inl HasLatticeTerms.supSym)
            ![w g, ι g.1.1] = ι g.1.1) ∧
        (Structure.funMap (L := L[[C]]) (Sum.inl HasLatticeTerms.supSym)
          ![w g, ι g.1.2] = ι g.1.2 ∧
          ¬ Structure.funMap (L := L[[C]]) (Sum.inl HasLatticeTerms.supSym)
            ![ι g.1.2, w g] = w g)
      rw [withConstants_funMap_sumInl, withConstants_funMap_sumInl,
        withConstants_funMap_sumInl, withConstants_funMap_sumInl]
      exact ⟨h1, h2⟩
    have _ : N.carrier ⊨ T_base ∪ gapSent '' (S : Set Gaps) :=
      (hN_var.union hN_ne).union hN_fun |>.union hN_gap
    exact Theory.Model.isSatisfiable N.carrier
  have hT_sat : T.IsSatisfiable := by
    let piece : Option Gaps → L'.Theory | none => T_base | some g => {gapSent g}
    have hT_eq : T = ⋃ x : Option Gaps, piece x := by
      ext φ; simp only [T, Set.mem_union, Set.mem_range, Set.mem_iUnion]
      exact ⟨by rintro (h | ⟨g, rfl⟩); exacts [⟨none, h⟩, ⟨some g, rfl⟩],
        by rintro ⟨_ | g, h⟩; exacts [Or.inl h, Or.inr ⟨g, h.symm⟩]⟩
    rw [hT_eq, Theory.isSatisfiable_iUnion_iff_isSatisfiable_iUnion_finset]
    intro s; refine (hfin_sat (s.biUnion Option.toFinset)).mono ?_
    rintro φ hφ; rw [Set.mem_iUnion] at hφ; obtain ⟨x, hx⟩ := hφ
    rw [Set.mem_iUnion] at hx; obtain ⟨hxs, hxp⟩ := hx
    cases x with
    | none => exact Or.inl hxp
    | some g => refine Or.inr ⟨g, ?_, hxp.symm⟩; simp [hxs]
  let M₀ : Theory.ModelType.{max u w, 0, max u w} T := Classical.choice hT_sat
  let S_elem : L'.ElementarySubstructure M₀ :=
    (⊥ : (L'.sum L'.skolem₁).Substructure M₀).elementarySkolem₁Reduct
  have hS_mod : S_elem ⊨ T := inferInstance
  let _ : L.Structure S_elem := φC.reduct S_elem
  have hS_var : S_elem ⊨ T_var :=
    hS_mod.mono (Set.subset_union_left.trans Set.subset_union_left |>.trans Set.subset_union_left)
  have hS_chain : IsChainModel V S_elem := by
    rw [LHom.onTheory_model, Theory.model_insert_iff, realize_chainSentence,
      varietyModelTheoryIff] at hS_var
    exact ⟨hS_var.2, hS_var.1⟩
  have hS_ne : S_elem ⊨ T_ne :=
    hS_mod.mono (Set.subset_union_right.trans Set.subset_union_left |>.trans Set.subset_union_left)
  have hS_fun : S_elem ⊨ T_fun := hS_mod.mono (Set.subset_union_right.trans Set.subset_union_left)
  have hS_gap : S_elem ⊨ Set.range gapSent := hS_mod.mono Set.subset_union_right
  let ι : M.carrier ↪[L] S_elem :=
    { toFun m := (L.con (Sum.inl m : C) : S_elem)
      inj' a b hab := by
        dsimp only at hab
        by_contra hne
        have hsen := Theory.realize_sentence_of_mem T_ne (⟨a, b, hne, rfl⟩ : _ ∈ T_ne)
          (M := S_elem)
        simp only [Sentence.Realize, Formula.realize_not, Formula.realize_equal,
          Term.realize_constants] at hsen
        exact hsen hab
      map_fun' {_} f x := by
        have hsen := Theory.realize_sentence_of_mem T_fun (⟨_, f, x, rfl⟩ : _ ∈ T_fun) (M := S_elem)
        simp only [Sentence.Realize, Formula.realize_equal, Term.realize_func,
          Term.realize_constants] at hsen
        exact hsen.symm
      map_rel' {_} r := isEmptyElim r }
  have hcard_S : #S_elem ≤ #M.carrier + ℵ₀ + Cardinal.lift.{w} L.card := by
    have h1 : #S_elem ≤ max ℵ₀ #(Σ i, (L'.sum L'.skolem₁).Functions i) := by
      have hcl := Substructure.lift_card_closure_le (L := L'.sum L'.skolem₁) (M := M₀)
        (s := (∅ : Set M₀))
      rw [Substructure.closure_empty] at hcl
      have h0 : #(∅ : Set M₀) = 0 := Cardinal.mk_eq_zero _
      rw [h0, Cardinal.lift_zero, zero_add, Cardinal.lift_id', Cardinal.lift_id'] at hcl
      exact hcl
    have hL'_card : L'.card ≤ #M.carrier + ℵ₀ + Cardinal.lift.{w} L.card := by
      rw [card_withConstants, Cardinal.lift_id'.{u, max u w}]
      have hGaps : #Gaps ≤ #M.carrier * #M.carrier :=
        (Cardinal.mk_subtype_le _).trans_eq (by simp [Cardinal.mk_prod])
      have hmul : #M.carrier * #M.carrier ≤ #M.carrier + ℵ₀ :=
        (mul_le_mul' (le_self_add : #M.carrier ≤ #M.carrier + ℵ₀) le_self_add).trans_eq
          (Cardinal.mul_eq_self le_add_self)
      have hC : #C ≤ #M.carrier + ℵ₀ := by
        simp only [C, Cardinal.mk_sum, Cardinal.lift_id]
        calc #M.carrier + #Gaps ≤ (#M.carrier + ℵ₀) + (#M.carrier + ℵ₀) :=
              add_le_add le_self_add (hGaps.trans hmul)
          _ = #M.carrier + ℵ₀ := by rw [Cardinal.add_eq_max le_add_self, max_self]
      have hLlift : Cardinal.lift.{max u w, u} L.card = Cardinal.lift.{w, u} L.card :=
        congrFun Cardinal.lift_umax.{u, w} L.card
      rw [hLlift, add_comm]; gcongr
    have htot : max ℵ₀ (max ℵ₀ L'.card) ≤ #M.carrier + ℵ₀ + Cardinal.lift.{w} L.card := by
      rw [max_eq_right (le_max_left _ _), max_le_iff]
      exact ⟨(le_add_self : ℵ₀ ≤ #M.carrier + ℵ₀).trans le_self_add, hL'_card⟩
    exact h1.trans ((max_le_max le_rfl (card_functions_sum_skolem₁_le (L := L'))).trans htot)
  let M' : ChainModelObj.{u, w} L V :=
    { carrier := S_elem, str := φC.reduct S_elem, ne := inferInstance, isChain := hS_chain }
  refine ⟨M', ι, fun x₁ x₂ hgap ↦ ?_, hcard_S⟩
  let g : Gaps := ⟨(x₁, x₂), hgap⟩
  refine ⟨(L.con (Sum.inr g : C) : S_elem), ?_⟩
  have hg := Theory.realize_sentence_of_mem (Set.range gapSent) ⟨g, rfl⟩ (M := S_elem)
  simp only [gapSent, latLtS, latLeS, Sentence.Realize, Formula.realize_inf, Formula.realize_not,
    Formula.realize_equal, Term.realize_functions_apply₂, Term.realize_constants] at hg
  exact hg

/-- **Baldi–Terui Proposition 4.1 (`BaldiTeruiREF`, `IULfp_SSC.tex:1378–1380`)**. -/
theorem baldi_terui_densification
    {L : FirstOrder.Language.{u, 0}} [L.IsAlgebraic] [HasLatticeTerms L]
    (V : L.Variety) [IsLatticeVariety V] (h_dens : IsDensifiable.{u, max u w} V)
    {X : Type w} [L.Structure X] (hX : IsChainModel V X) (hcard : 1 < #X) :
    ∃ (Y : Type (max u w)) (_ : L.Structure Y) (_ : X ↪[L] Y),
      IsChainModel V Y ∧ IsLatDenseOrder L Y ∧
      #Y = Cardinal.lift.{u} #X + ℵ₀ + Cardinal.lift.{w} L.card := by
  have hnt : Nontrivial X := Cardinal.one_lt_iff_nontrivial.mp hcard
  let e_ul : X ≃ ULift.{u, w} X := Equiv.ulift.symm
  let _ : L.Structure (ULift.{u, w} X) := e_ul.inducedStructure
  let e_ulL : X ≃[L] ULift.{u, w} X := e_ul.inducedStructureEquiv
  let M0 : ChainModelObj.{u, w} L V :=
    { carrier := ULift.{u, w} X, str := e_ul.inducedStructure, ne := e_ul.symm.nonempty
      isChain :=
        ⟨fun e he ↦ Embedding.satisfiesEquation e_ulL.symm.toEmbedding (hX.1 e he),
         fun x y ↦ by
           have hx : e_ulL.toEmbedding (e_ul.symm x) = x := e_ul.apply_symm_apply x
           have hy : e_ulL.toEmbedding (e_ul.symm y) = y := e_ul.apply_symm_apply y
           have hxy := hX.2 (e_ul.symm x) (e_ul.symm y)
           rw [← latLe_map_iff e_ulL.toEmbedding, ← latLe_map_iff e_ulL.toEmbedding, hx, hy] at hxy
           exact hxy⟩ }
  let κ : Cardinal.{max u w} := Cardinal.lift.{u} #X + ℵ₀ + Cardinal.lift.{w} L.card
  have hκ_aleph0 : ℵ₀ ≤ κ := (le_add_self : ℵ₀ ≤ Cardinal.lift.{u} #X + ℵ₀).trans le_self_add
  have hκ_L : Cardinal.lift.{w} L.card ≤ κ := le_add_self
  let hstep_seq : ℕ → Σ' (M : ChainModelObj.{u, w} L V), #M.carrier ≤ κ :=
    Nat.rec ⟨M0, by
        simpa [M0, Cardinal.mk_congr Equiv.ulift] using
          (le_self_add.trans le_self_add : Cardinal.lift.{u} #X ≤ κ)⟩
      fun _ prev ↦
        let r := gapFillStep V h_dens prev.1
        ⟨r.1, r.2.2.2.trans (by
          calc #(prev.1).carrier + ℵ₀ + Cardinal.lift.{w} L.card ≤ κ + ℵ₀ + κ := by
                gcongr; exact prev.2
            _ = κ := by rw [Cardinal.add_eq_max hκ_aleph0, max_eq_left hκ_aleph0,
                Cardinal.add_eq_max hκ_aleph0, max_self])⟩
  let G : ℕ → Type (max u w) := fun n ↦ (hstep_seq n).1.carrier
  let fstep : ∀ n : ℕ, G n ↪[L] G (n + 1) := fun n ↦ (gapFillStep V h_dens (hstep_seq n).1).2.1
  let f : ∀ i j : ℕ, i ≤ j → G i ↪[L] G j := DirectedSystem.natLERec fstep
  let D := FirstOrder.Language.DirectLimit G f
  have hD_models : V.Models D := by
    intro eq heq v
    obtain ⟨i, y, rfl⟩ := DirectLimit.exists_quotient_mk'_sigma_mk'_eq G f v
    change eq.2.1.realize ((DirectLimit.of L ℕ G f i : G i → D) ∘ y) =
      eq.2.2.realize ((DirectLimit.of L ℕ G f i : G i → D) ∘ y)
    rw [HomClass.realize_term, HomClass.realize_term, (hstep_seq i).1.isChain.1 eq heq y]
  have hD_chain : IsChainModel V D := by
    refine ⟨hD_models, fun x y ↦ ?_⟩
    obtain ⟨i, u, huv⟩ := DirectLimit.exists_quotient_mk'_sigma_mk'_eq G f ![x, y]
    have hx : x = DirectLimit.of L ℕ G f i (u 0) := congrFun huv 0
    have hy : y = DirectLimit.of L ℕ G f i (u 1) := congrFun huv 1
    rw [hx, hy, latLe_map_iff, latLe_map_iff]
    exact (hstep_seq i).1.isChain.2 (u 0) (u 1)
  have hX_to_D : X ↪[L] D := (DirectLimit.of L ℕ G f 0).comp e_ulL.toEmbedding
  have hD_dense : IsLatDenseOrder L D := by
    refine ⟨hX_to_D.injective.nontrivial, fun x y hxy ↦ ?_⟩
    obtain ⟨i, u, huv⟩ := DirectLimit.exists_quotient_mk'_sigma_mk'_eq G f ![x, y]
    have hx : x = DirectLimit.of L ℕ G f i (u 0) := congrFun huv 0
    have hy : y = DirectLimit.of L ℕ G f i (u 1) := congrFun huv 1
    rw [hx, hy] at hxy ⊢
    have hu : latLt L (u 0) (u 1) := (latLt_map_iff (DirectLimit.of L ℕ G f i)).mp hxy
    by_cases hgap : IsLatGap L (u 0) (u 1)
    · obtain ⟨w, hw1, hw2⟩ := (gapFillStep V h_dens (hstep_seq i).1).2.2.1 (u 0) (u 1) hgap
      have hof (a : G i) :
          DirectLimit.of L ℕ G f i a = DirectLimit.of L ℕ G f (i + 1) (fstep i a) := by
        have h' := (DirectLimit.of_f (L := L) (ι := ℕ) (G := G) (f := f)
          (hij := Nat.le_succ i) (x := a)).symm
        simpa [f, DirectedSystem.coe_natLERec, Nat.leRecOn_succ, Nat.leRecOn_self] using h'
      refine ⟨DirectLimit.of L ℕ G f (i + 1) w, ?_⟩
      rw [hof (u 0), hof (u 1), latLt_map_iff, latLt_map_iff]; exact ⟨hw1, hw2⟩
    · simp only [IsLatGap, hu, true_and, not_not] at hgap
      obtain ⟨w, hw1, hw2⟩ := hgap
      refine ⟨DirectLimit.of L ℕ G f i w, ?_⟩
      rw [latLt_map_iff, latLt_map_iff]; exact ⟨hw1, hw2⟩
  have _ : Infinite D := infinite_of_isLatDenseOrder V D hD_chain hD_dense
  have hD_card : #D ≤ κ := by
    have hq : #D ≤ #(Σ i : ℕ, G i) :=
      Cardinal.mk_le_of_surjective (f := fun p : Σ i : ℕ, G i ↦ DirectLimit.of L ℕ G f p.1 p.2)
        fun z ↦ let ⟨i, x, hx⟩ := DirectLimit.exists_of z; ⟨⟨i, x⟩, hx⟩
    rw [Cardinal.mk_sigma] at hq
    refine hq.trans <| calc
      (Cardinal.sum fun i : ℕ ↦ #(G i)) ≤ Cardinal.sum fun _ : ℕ ↦ κ :=
        Cardinal.sum_le_sum _ _ fun i ↦ (hstep_seq i).2
      _ = Cardinal.lift.{max u w} #ℕ * Cardinal.lift.{0} κ := Cardinal.sum_const ℕ κ
      _ = ℵ₀ * κ := by rw [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
      _ ≤ κ * κ := mul_le_mul' hκ_aleph0 le_rfl
      _ = κ := Cardinal.mul_eq_self hκ_aleph0
  obtain ⟨Y_bd, ⟨e_elem⟩, hY_card⟩ := exists_elementaryEmbedding_card_eq_of_ge L D κ
    (by simpa [Cardinal.lift_lift] using Cardinal.lift_le.{u}.2 hκ_L) (Cardinal.lift_le.2 hD_card)
  let Y : Type (max u w) := Y_bd
  let _ : L.Structure Y := Y_bd.str
  have hY_chain : IsChainModel V Y :=
    ⟨by rw [← varietyModelTheoryIff, ← e_elem.theory_model_iff, varietyModelTheoryIff]
        exact hD_models,
     by rw [← realize_chainSentence, ← e_elem.map_sentence, realize_chainSentence]
        exact hD_chain.2⟩
  have hY_dense : IsLatDenseOrder L Y :=
    ⟨e_elem.injective.nontrivial, by
      rw [← realize_denseSentence, ← e_elem.map_sentence, realize_denseSentence]; exact hD_dense.2⟩
  exact ⟨Y, Y_bd.str, e_elem.toEmbedding.comp hX_to_D, hY_chain, hY_dense, hY_card⟩

/-- Specialization of `baldi_terui_densification` to countable chains. -/
theorem exists_countable_dense_chain_of_countable_densifiable
    {L : FirstOrder.Language.{0, 0}} [L.IsAlgebraic] [HasLatticeTerms L] [Countable L.Symbols]
    (V : L.Variety) [IsLatticeVariety V] (h_dens : IsDensifiable.{0, w} V)
    {X : Type w} [L.Structure X] [Countable X] (hX : IsChainModel V X) (hnt : Nontrivial X) :
    ∃ (Y : Type w) (_ : L.Structure Y) (_ : X ↪[L] Y),
      IsChainModel V Y ∧ IsLatDenseOrder L Y ∧ Countable Y := by
  obtain ⟨Y, sY, ι, hYc, hYd, hYcard⟩ :=
    baldi_terui_densification V h_dens hX (Cardinal.one_lt_iff_nontrivial.mpr hnt)
  have hY_le : #Y ≤ ℵ₀ := by
    rw [hYcard, Cardinal.lift_uzero]
    have hX_le : #X ≤ ℵ₀ := Cardinal.mk_le_aleph0
    have hL_le : Cardinal.lift.{w} L.card ≤ ℵ₀ := by
      rw [← Cardinal.lift_aleph0.{w, 0}]
      exact Cardinal.lift_le.2 (Cardinal.mk_le_aleph0 : L.card ≤ ℵ₀)
    calc #X + ℵ₀ + Cardinal.lift.{w} L.card ≤ ℵ₀ + ℵ₀ + ℵ₀ := by gcongr
      _ = ℵ₀ := by simp [Cardinal.add_eq_max]
  exact ⟨Y, sY, ι, hYc, hYd, Cardinal.mk_le_aleph0_iff.mp hY_le⟩

end LatticeVarietiesAndBaldiTerui

end Papers.arxiv_2312_05845
