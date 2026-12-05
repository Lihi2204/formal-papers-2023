module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola D'Aquino, Angus Macintyre,
   "Commutative unital rings elementarily equivalent to prescribed product rings",
   arXiv:2307.10465, https://arxiv.org/abs/2307.10465, DOI:
   https://doi.org/10.4064/fm232-8-2023. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.FirstOrder
public import Papers.arxiv_2307_10465.BooleanValues
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.BooleanAlgebra.Set

/-!
# Feferman–Vaught Reduction and Elementary Equivalence to Products of Stalks

This module formalizes Section 2.5 (Theorem `FVunital` and Corollary `corFVunital`) and the main
characterization theorem of Paola D'Aquino and Angus Macintyre, *Commutative unital rings
elementarily equivalent to prescribed product rings* (`arXiv:2307.10465`), strictly under
standard Lean axioms.

## Main declarations

- **Effective, uniform Feferman–Vaught reduction** (Theorem `FVunital`): `FefermanVaughtData`,
  `fefermanVaughtBounded`, `fefermanVaughtReduction`, `fefermanVaughtReduction_isPartition`,
  `fefermanVaughtReduction_realize`, and `theorem_fefermanVaught`.
- **Canonical elementary embedding of idempotent Boolean algebras**:
  `idemBoolElementaryEmbeddingProd`, `idemBoolElementaryEmbeddingProd_apply`, and
  `idemBoolElementaryEmbeddingProd_boolVal_sentence`.
- **Elementary equivalence to the full product of stalks** (Corollary `corFVunital`):
  `corollary_elementarilyEquivalent_prod_stalks`.
- **Necessary and sufficient characterization**:
  `satisfiesFefermanVaughtAxioms_iff_exists_elementarilyEquivalent_prod`.
- **Non-vacuity witness**: `satisfiesFefermanVaughtAxioms_nat_to_int`.
-/

public section

open scoped FirstOrder Papers.arxiv_2307_10465

namespace Papers.arxiv_2307_10465

open FirstOrder (Language)
open FirstOrder.Language (BoundedFormula Formula Sentence Term)

/-! ### 1. Effective, Uniform Feferman–Vaught Reduction (`Theorem FVunital`) -/

/-- Computable output of the Feferman–Vaught reduction for a `k`-ary ring formula: a finite
sequence of `k`-ary ring formulas (forming a partition sequence on every model of Axioms 1–5)
together with a Boolean algebra formula in the same number of variables. -/
structure FefermanVaughtData (k : ℕ) where
  /-- Number of formulas in the partition sequence. -/
  numParts : ℕ
  /-- The partition sequence of `k`-ary first-order ring formulas. -/
  parts : Fin numParts → Language.ring.Formula (Fin k)
  /-- The Boolean algebra formula evaluated on the Boolean truth values of `parts`. -/
  boolFormula : Language.booleanAlgebra.Formula (Fin numParts)

/-- Recursive effective Feferman–Vaught reduction for bounded ring formulas, combining the `k`
free variables and `n` bound variables into `Fin (k + n)`. -/
def fefermanVaughtBounded {k : ℕ} :
    ∀ {n : ℕ}, Language.ring.BoundedFormula (Fin k) n → FefermanVaughtData (k + n)
  | _, .falsum =>
      { numParts := 1
        parts := fun _ ↦ ⊤
        boolFormula := ⊥ }
  | n, .equal t₁ t₂ =>
      let α : Language.ring.Formula (Fin (k + n)) :=
        (t₁.relabel (Sum.inl ∘ finSumFinEquiv)).bdEqual
          (t₂.relabel (Sum.inl ∘ finSumFinEquiv))
      { numParts := 2
        parts := ![α, ∼α]
        boolFormula :=
          (.var (.inl 0) : Language.booleanAlgebra.Term (Fin 2 ⊕ Fin 0)).bdEqual
            FirstOrder.BooleanAlgebra.topTerm }
  | _, .rel r _ => r.elim
  | n, .imp φ₁ φ₂ =>
      let d₁ := fefermanVaughtBounded φ₁
      let d₂ := fefermanVaughtBounded φ₂
      let θs : Fin (d₁.numParts + d₂.numParts) → Language.ring.Formula (Fin (k + n)) :=
        Fin.append d₁.parts d₂.parts
      let ψ' : Language.booleanAlgebra.Formula (Fin (d₁.numParts + d₂.numParts)) :=
        d₁.boolFormula.relabel (Fin.castAdd d₂.numParts) ⟹
          d₂.boolFormula.relabel (Fin.natAdd d₁.numParts)
      { numParts := 2 ^ (d₁.numParts + d₂.numParts)
        parts := dnfPartitionFormulas θs
        boolFormula := dnfPartitionBoolFormula ψ' }
  | _, .all φ =>
      let d := fefermanVaughtBounded φ
      let ξs := fun j ↦ existsLastFormula (d.parts j)
      let ψ' := ∼(starFormula (∼d.boolFormula))
      { numParts := 2 ^ d.numParts
        parts := dnfPartitionFormulas ξs
        boolFormula := dnfPartitionBoolFormula ψ' }

/-- Effective, uniform Feferman–Vaught reduction of a `k`-ary first-order ring formula. -/
def fefermanVaughtReduction {k : ℕ} (θ : Language.ring.Formula (Fin k)) : FefermanVaughtData k :=
  fefermanVaughtBounded θ

/-- Unfolding identity for `fefermanVaughtReduction`. -/
theorem fefermanVaughtReduction_def {k : ℕ} (θ : Language.ring.Formula (Fin k)) :
    fefermanVaughtReduction θ = fefermanVaughtBounded θ := by rfl

private theorem fin_append_comp_finSumFinEquiv {α : Type*} {k n : ℕ}
    (f : Fin k → α) (xs : Fin n → α) :
    Fin.append f xs ∘ finSumFinEquiv = Sum.elim f xs := by
  funext x
  cases x with
  | inl i => simp [finSumFinEquiv, Fin.append_left]
  | inr j => simp [finSumFinEquiv, Fin.append_right]

private theorem fin_append_snoc {α : Type*} {k n : ℕ}
    (f : Fin k → α) (xs : Fin n → α) (g : α) :
    Fin.append f (Fin.snoc xs g) = Fin.snoc (Fin.append f xs) g := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    have hlast : Fin.last (k.add n) = Fin.natAdd k (Fin.last n) := Fin.ext (by simp)
    rw [hlast, Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · have hcast : (Fin.castAdd n a).castSucc = Fin.castAdd (n + 1) a := Fin.ext rfl
      rw [hcast, Fin.append_left, Fin.append_left]
    · have hnat : (Fin.natAdd k b).castSucc = Fin.natAdd k b.castSucc := Fin.ext rfl
      rw [hnat, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private theorem fin_append_zero {α : Type*} {k : ℕ} (f : Fin k → α) (xs : Fin 0 → α) :
    Fin.append f xs = f := by
  funext i
  have hcast : i = Fin.castAdd 0 i := Fin.ext rfl
  conv_lhs => rw [hcast]
  rw [Fin.append_left]

private theorem fefermanVaughtBounded_isPartition {R : Type*} [CommRing R]
    (h1 : HasAxiom1 R) (h2 : HasAxiom2 R) {k : ℕ} :
    ∀ {n : ℕ} (φ : Language.ring.BoundedFormula (Fin k) n),
      IsPartitionOnRing h2 (fefermanVaughtBounded φ).parts
  | _, .falsum =>
      isPartitionOnRing_of_existsUnique h1 h2 fun _ _ ↦ by
        dsimp only [fefermanVaughtBounded]
        exact ⟨0, by simp [Formula.Realize], fun j _ ↦ Subsingleton.elim j 0⟩
  | n, .equal t₁ t₂ =>
      isPartitionOnRing_of_existsUnique h1 h2 fun e f ↦ by
        dsimp only [fefermanVaughtBounded]
        let α : Language.ring.Formula (Fin (k + n)) :=
          (t₁.relabel (Sum.inl ∘ finSumFinEquiv)).bdEqual
            (t₂.relabel (Sum.inl ∘ finSumFinEquiv))
        by_cases hα : α.Realize (stalkTuple f e.1)
        · refine ⟨0, by simpa [α] using hα, fun j hj ↦ ?_⟩
          fin_cases j
          · rfl
          · exfalso
            have hnot : ¬α.Realize (stalkTuple f e.1) := by
              simpa [α, Formula.Realize] using hj
            exact hnot hα
        · refine ⟨1, by simpa [α, Formula.Realize] using hα, fun j hj ↦ ?_⟩
          fin_cases j
          · exfalso
            exact hα (by simpa [α] using hj)
          · rfl
  | _, .rel r _ => r.elim
  | _, .imp _ _ => isPartitionOnRing_dnfPartitionFormulas h1 h2 _
  | _, .all _ => isPartitionOnRing_dnfPartitionFormulas h1 h2 _

private theorem fefermanVaughtBounded_realize {R : Type*} [CommRing R]
    (hR : SatisfiesFefermanVaughtAxioms R) {k : ℕ} :
    ∀ {n : ℕ} (φ : Language.ring.BoundedFormula (Fin k) n) (f : Fin k → R) (xs : Fin n → R),
      φ.Realize f xs ↔
        (fefermanVaughtBounded φ).boolFormula.Realize
          (fun j ↦ boolVal hR.axiom2 ((fefermanVaughtBounded φ).parts j) (Fin.append f xs))
  | _, .falsum, _, _ => by
      simp [fefermanVaughtBounded, Formula.Realize, BoundedFormula.Realize]
  | n, .equal t₁ t₂, f, xs => by
      let α : Language.ring.Formula (Fin (k + n)) :=
        (t₁.relabel (Sum.inl ∘ finSumFinEquiv)).bdEqual
          (t₂.relabel (Sum.inl ∘ finSumFinEquiv))
      have hα_realize : α.Realize (Fin.append f xs) ↔
          (BoundedFormula.equal t₁ t₂).Realize f xs := by
        simp only [α, Formula.Realize, BoundedFormula.realize_bdEqual, BoundedFormula.Realize,
          Term.realize_relabel]
        have hcomp :
            Sum.elim (Fin.append f xs) (default : Fin 0 → R) ∘ (Sum.inl ∘ finSumFinEquiv) =
              Sum.elim f xs := by
          change (Sum.elim (Fin.append f xs) (default : Fin 0 → R) ∘ Sum.inl) ∘ finSumFinEquiv = _
          rw [Sum.elim_comp_inl, fin_append_comp_finSumFinEquiv]
        rw [hcomp]
      have hax4 := hR.axiom4 (k + n) α (BoundedFormula.IsAtomic.equal _ _) (Fin.append f xs)
      rw [← hα_realize, hax4]
      simp [fefermanVaughtBounded, α, Formula.Realize]
  | _, .rel r _, _, _ => r.elim
  | n, .imp φ₁ φ₂, f, xs => by
      let d₁ := fefermanVaughtBounded φ₁
      let d₂ := fefermanVaughtBounded φ₂
      let θs : Fin (d₁.numParts + d₂.numParts) → Language.ring.Formula (Fin (k + n)) :=
        Fin.append d₁.parts d₂.parts
      let ψ' : Language.booleanAlgebra.Formula (Fin (d₁.numParts + d₂.numParts)) :=
        d₁.boolFormula.relabel (Fin.castAdd d₂.numParts) ⟹
          d₂.boolFormula.relabel (Fin.natAdd d₁.numParts)
      change (φ₁.Realize f xs → φ₂.Realize f xs) ↔
        (dnfPartitionBoolFormula ψ').Realize
          (fun j ↦ boolVal hR.axiom2 (dnfPartitionFormulas θs j) (Fin.append f xs))
      rw [realize_dnfPartitionBoolFormula hR.axiom1 hR.axiom2 ψ' θs (Fin.append f xs)]
      have hψ' : ψ'.Realize (fun l ↦ boolVal hR.axiom2 (θs l) (Fin.append f xs)) ↔
          (d₁.boolFormula.Realize (fun j ↦ boolVal hR.axiom2 (d₁.parts j) (Fin.append f xs)) →
            d₂.boolFormula.Realize
              (fun j ↦ boolVal hR.axiom2 (d₂.parts j) (Fin.append f xs))) := by
        change ((d₁.boolFormula.relabel (Fin.castAdd d₂.numParts)).Realize
            (fun l ↦ boolVal hR.axiom2 (θs l) (Fin.append f xs)) →
          (d₂.boolFormula.relabel (Fin.natAdd d₁.numParts)).Realize
            (fun l ↦ boolVal hR.axiom2 (θs l) (Fin.append f xs))) ↔ _
        rw [Formula.realize_relabel, Formula.realize_relabel]
        have h1 : (fun l ↦ boolVal hR.axiom2 (θs l) (Fin.append f xs)) ∘ Fin.castAdd d₂.numParts =
            fun j ↦ boolVal hR.axiom2 (d₁.parts j) (Fin.append f xs) := by
          funext j; simp [θs, Fin.append_left]
        have h2 : (fun l ↦ boolVal hR.axiom2 (θs l) (Fin.append f xs)) ∘ Fin.natAdd d₁.numParts =
            fun j ↦ boolVal hR.axiom2 (d₂.parts j) (Fin.append f xs) := by
          funext j; simp [θs, Fin.append_right]
        rw [h1, h2]
      rw [hψ', fefermanVaughtBounded_realize hR φ₁ f xs, fefermanVaughtBounded_realize hR φ₂ f xs]
  | n, .all φ, f, xs => by
      let d := fefermanVaughtBounded φ
      let ξs := fun j ↦ existsLastFormula (d.parts j)
      let ψ' := ∼(starFormula (∼d.boolFormula))
      change (∀ g : R, φ.Realize f (Fin.snoc xs g)) ↔
        (dnfPartitionBoolFormula ψ').Realize
          (fun j ↦ boolVal hR.axiom2 (dnfPartitionFormulas ξs j) (Fin.append f xs))
      rw [realize_dnfPartitionBoolFormula hR.axiom1 hR.axiom2 ψ' ξs (Fin.append f xs)]
      have hpart : IsPartitionOnRing hR.axiom2 d.parts :=
        fefermanVaughtBounded_isPartition hR.axiom1 hR.axiom2 φ
      have hnot : (∀ g : R, φ.Realize f (Fin.snoc xs g)) ↔
          ¬∃ g : R, ¬φ.Realize f (Fin.snoc xs g) := by
        rw [not_exists_not]
      have hex : (∃ g : R, ¬φ.Realize f (Fin.snoc xs g)) ↔
          ∃ g : R, (starFormula (∼d.boolFormula)).Realize
            (fun j ↦ boolVal hR.axiom2 (d.parts j) (Fin.snoc (Fin.append f xs) g)) := by
        refine exists_congr fun g ↦ ?_
        rw [fefermanVaughtBounded_realize hR φ f (Fin.snoc xs g), fin_append_snoc]
        have hstar := realize_starFormula_of_isBoolPartition (φ := ∼d.boolFormula)
          (hpart (Fin.snoc (Fin.append f xs) g))
        simpa [Formula.Realize] using hstar.symm
      rw [hnot, hex, hR.axiom5 (k + n) d.numParts (∼d.boolFormula) d.parts hpart (Fin.append f xs)]
      simp [ψ', ξs, Formula.Realize]

/-- The sequence of formulas produced by `fefermanVaughtReduction θ` is a partition sequence on
every commutative unital ring satisfying Axioms 1–5. -/
theorem fefermanVaughtReduction_isPartition {R : Type*} [CommRing R]
    (hR : SatisfiesFefermanVaughtAxioms R) {k : ℕ} (θ : Language.ring.Formula (Fin k)) :
    IsPartitionOnRing hR.axiom2 (fefermanVaughtReduction θ).parts :=
  fefermanVaughtBounded_isPartition hR.axiom1 hR.axiom2 θ

/-- Evaluating a ring formula `θ` on a tuple `f` in a model `R` of Axioms 1–5 is equivalent to
evaluating the reduced Boolean algebra formula on the Boolean truth values of the reduced
partition sequence. -/
theorem fefermanVaughtReduction_realize {R : Type*} [CommRing R]
    (hR : SatisfiesFefermanVaughtAxioms R) {k : ℕ}
    (θ : Language.ring.Formula (Fin k)) (f : Fin k → R) :
    θ.Realize f ↔
      (fefermanVaughtReduction θ).boolFormula.Realize
        (fun j ↦ boolVal hR.axiom2 ((fefermanVaughtReduction θ).parts j) f) := by
  have h := fefermanVaughtBounded_realize hR θ f default
  rwa [fin_append_zero] at h

/-- Uniform Feferman–Vaught reduction for commutative unital rings satisfying the five
Feferman–Vaught axioms. For every `k`-ary first-order ring formula `θ`, there exist `m : ℕ`, a
sequence `θs : Fin m → Language.ring.Formula (Fin k)`, and a Boolean algebra formula
`ψ : Language.booleanAlgebra.Formula (Fin m)` depending only on `θ`, such that for every
commutative unital ring `R` satisfying the axioms, `θs` is a partition sequence on `R` and
`R ⊨ θ(f)` if and only if `IdemBool R ⊨ ψ(⟦θ₀(f)⟧, ..., ⟦θ_{m-1}(f)⟧)` for all `f : Fin k → R`. -/
theorem theorem_fefermanVaught.{u} {k : ℕ} (θ : Language.ring.Formula (Fin k)) :
    ∃ (m : ℕ) (θs : Fin m → Language.ring.Formula (Fin k))
      (ψ : Language.booleanAlgebra.Formula (Fin m)),
      ∀ (R : Type u) [CommRing R] (hR : SatisfiesFefermanVaughtAxioms R),
        IsPartitionOnRing hR.axiom2 θs ∧
          ∀ f : Fin k → R,
            θ.Realize f ↔ ψ.Realize (fun j ↦ boolVal hR.axiom2 (θs j) f) :=
  let d := fefermanVaughtReduction θ
  ⟨d.numParts, d.parts, d.boolFormula, fun _ _ hR ↦
    ⟨fefermanVaughtReduction_isPartition hR θ, fun f ↦ fefermanVaughtReduction_realize hR θ f⟩⟩

/-! ### 2. Canonical Elementary Embedding of Idempotent Boolean Algebras -/

/-- Scoped connectedness instance for the stalk at any atom of `IdemBool R`. -/
scoped instance instConnectedSpacePrimeSpectrumStalkAtom {R : Type*} [CommRing R]
    (e : AtomIdem R) : ConnectedSpace (PrimeSpectrum (Stalk R e.1)) :=
  connectedSpace_primeSpectrum_stalk_of_isAtom e.2

/-- Canonical elementary embedding of `IdemBool R` into the idempotent Boolean algebra of the full
product of stalks `∀ e : AtomIdem R, Stalk R e.1`, sending each idempotent `r` to the characteristic
idempotent of `{e : AtomIdem R | e.1 ≤ r}`. -/
noncomputable def idemBoolElementaryEmbeddingProd {R : Type*} [CommRing R]
    (hR : SatisfiesFefermanVaughtAxioms R) :
    IdemBool R ↪ₑ[Language.booleanAlgebra] IdemBool (∀ e : AtomIdem R, Stalk R e.1) :=
  have : IsAtomic (IdemBool R) := hR.axiom1
  (FirstOrder.BooleanAlgebra.languageEquivOfOrderIso
    (piIdemBoolOrderIsoSet (F := fun e : AtomIdem R ↦ Stalk R e.1))).symm.toElementaryEmbedding.comp
    (BooleanAlgebra.atomSetElementaryEmbedding (IdemBool R))

/-- Explicit evaluation of `idemBoolElementaryEmbeddingProd` via `piIdemBoolOrderIsoSet`. -/
@[simp]
theorem idemBoolElementaryEmbeddingProd_apply {R : Type*} [CommRing R]
    (hR : SatisfiesFefermanVaughtAxioms R) (r : IdemBool R) :
    idemBoolElementaryEmbeddingProd hR r =
      (piIdemBoolOrderIsoSet (F := fun e : AtomIdem R ↦ Stalk R e.1)).symm
        {e : AtomIdem R | e.1 ≤ r} := by
  have : IsAtomic (IdemBool R) := hR.axiom1
  change (FirstOrder.BooleanAlgebra.languageEquivOfOrderIso
      (piIdemBoolOrderIsoSet (F := fun e : AtomIdem R ↦ Stalk R e.1))).symm
    (BooleanAlgebra.atomSetElementaryEmbedding (IdemBool R) r) = _
  rw [BooleanAlgebra.atomSetElementaryEmbedding_apply,
    FirstOrder.BooleanAlgebra.languageEquivOfOrderIso_symm_apply]

/-- The canonical elementary embedding preserves the Boolean truth value of every ring sentence
(`0`-ary ring formula). -/
theorem idemBoolElementaryEmbeddingProd_boolVal_sentence {R : Type*} [CommRing R]
    (hR : SatisfiesFefermanVaughtAxioms R) (σ : Language.ring.Formula (Fin 0)) :
    idemBoolElementaryEmbeddingProd hR (boolVal hR.axiom2 σ Fin.elim0) =
      boolVal (hasAxiom2_pi (F := fun e : AtomIdem R ↦ Stalk R e.1)) σ Fin.elim0 := by
  apply (piIdemBoolOrderIsoSet (F := fun e : AtomIdem R ↦ Stalk R e.1)).injective
  rw [idemBoolElementaryEmbeddingProd_apply, OrderIso.apply_symm_apply]
  ext e
  rw [Set.mem_ofPred_eq, atom_le_boolVal_iff, boolVal_pi_apply]
  have htuple : stalkTuple (Fin.elim0 : Fin 0 → R) e.1 =
      (fun l : Fin 0 ↦ (Fin.elim0 : Fin 0 → ∀ a : AtomIdem R, Stalk R a.1) l e) :=
    funext fun l ↦ l.elim0
  rw [htuple]

/-! ### 3. Corollary `corFVunital` and Main Characterization -/

private theorem realize_relabel_empty_elim {S : Type*} [Language.ring.Structure S]
    (φ : Language.ring.Sentence) :
    (φ.relabel (Empty.elim : Empty → Fin 0)).Realize (Fin.elim0 : Fin 0 → S) ↔ φ.Realize S := by
  rw [Formula.realize_relabel]
  have h : (Fin.elim0 : Fin 0 → S) ∘ Empty.elim = (default : Empty → S) :=
    Subsingleton.elim _ _
  rw [h]
  rfl

/-- Every commutative unital ring `R` satisfying the five Feferman–Vaught axioms is elementarily
equivalent in `Language.ring` to the full product `∀ e : AtomIdem R, Stalk R e.1` of its stalks
at atoms of `IdemBool R`. -/
theorem corollary_elementarilyEquivalent_prod_stalks {R : Type*} [CommRing R]
    (hR : SatisfiesFefermanVaughtAxioms R) :
    Language.ring.ElementarilyEquivalent R (∀ e : AtomIdem R, Stalk R e.1) := by
  rw [Language.elementarilyEquivalent_iff]
  intro φ
  let θ : Language.ring.Formula (Fin 0) := φ.relabel Empty.elim
  let d := fefermanVaughtReduction θ
  let hP : SatisfiesFefermanVaughtAxioms (∀ e : AtomIdem R, Stalk R e.1) :=
    satisfiesFefermanVaughtAxioms_pi
  let F := idemBoolElementaryEmbeddingProd hR
  rw [← realize_relabel_empty_elim (S := R) φ,
    ← realize_relabel_empty_elim (S := ∀ e : AtomIdem R, Stalk R e.1) φ,
    fefermanVaughtReduction_realize hR θ Fin.elim0,
    fefermanVaughtReduction_realize hP θ Fin.elim0,
    ← F.map_formula d.boolFormula]
  have hcomp :
      F ∘ (fun j ↦ boolVal hR.axiom2 (d.parts j) Fin.elim0) =
        fun j ↦ boolVal hP.axiom2 (d.parts j) Fin.elim0 := by
    funext j
    exact idemBoolElementaryEmbeddingProd_boolVal_sentence hR (d.parts j)
  rw [hcomp]

/-- Necessary and sufficient characterization: a commutative unital ring `R` satisfies the five
Feferman–Vaught axioms if and only if it is elementarily equivalent in `Language.ring` to a
product of commutative unital rings with connected prime spectra. -/
theorem satisfiesFefermanVaughtAxioms_iff_exists_elementarilyEquivalent_prod.{u}
    {R : Type u} [CommRing R] :
    SatisfiesFefermanVaughtAxioms R ↔
      ∃ (I : Type u) (F : I → Type u) (_ : ∀ i, CommRing (F i))
        (_ : ∀ i, ConnectedSpace (PrimeSpectrum (F i))),
        Language.ring.ElementarilyEquivalent R (∀ i, F i) := by
  constructor
  · intro hR
    exact ⟨AtomIdem R, fun e ↦ Stalk R e.1, fun _ ↦ inferInstance,
      fun e ↦ connectedSpace_primeSpectrum_stalk_of_isAtom e.2,
      corollary_elementarilyEquivalent_prod_stalks hR⟩
  · rintro ⟨I, F, _, _, hEq⟩
    exact satisfiesFefermanVaughtAxioms_of_elementarilyEquivalent hEq.symm
      (satisfiesFefermanVaughtAxioms_pi (I := I) (F := F))

/-! ### 4. Non-vacuity Witness -/

/-- Non-vacuity witness: the ring `ℕ → ℤ` satisfies all five Feferman–Vaught axioms. -/
theorem satisfiesFefermanVaughtAxioms_nat_to_int : SatisfiesFefermanVaughtAxioms (ℕ → ℤ) := by
  have : ConnectedSpace (PrimeSpectrum ℤ) := connectedSpace_primeSpectrum_of_isDomain ℤ
  exact satisfiesFefermanVaughtAxioms_pi (I := ℕ) (F := fun _ ↦ ℤ)

end Papers.arxiv_2307_10465
