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

public import PaperLib.Order.BooleanAlgebra.Atomic
public import Papers.arxiv_2307_10465.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.ModelTheory.Syntax
import Mathlib.Order.BooleanAlgebra.Set

/-!
# Boolean Truth Values, DNF Partition Sequences, Products, and Elementary Invariance

Formalizes Boolean truth value preservation, DNF partition sequences, verification of the five
Feferman–Vaught axioms for products of connected commutative unital rings, and first-order
definability (hence elementary invariance) of the five axioms in `Language.ring`, strictly under
standard Lean axioms.
-/

public section

open scoped FirstOrder Papers.arxiv_2307_10465

namespace Papers.arxiv_2307_10465

open FirstOrder (Language)
open FirstOrder.Language (BoundedFormula Formula Sentence Term)

/-! ### 1. Boolean Value Preservation -/

section BoolValPreservation

variable {R : Type*} [CommRing R]

/-- Formulas with identical stalk truth values at every atom have the same Boolean truth value. -/
theorem boolVal_congr (h2 : HasAxiom2 R) {k : ℕ}
    {θ₁ θ₂ : Language.ring.Formula (Fin k)} {f : Fin k → R}
    (h : ∀ e : AtomIdem R, θ₁.Realize (stalkTuple f e.1) ↔ θ₂.Realize (stalkTuple f e.1)) :
    boolVal h2 θ₁ f = boolVal h2 θ₂ f :=
  boolVal_eq_of_hasBooleanValue h2 fun e ↦ (h e).trans (boolVal_spec h2 θ₂ f e)

/-- Boolean truth value preserves binary conjunction. -/
theorem boolVal_inf (h1 : HasAxiom1 R) (h2 : HasAxiom2 R) {k : ℕ}
    (θ₁ θ₂ : Language.ring.Formula (Fin k)) (f : Fin k → R) :
    boolVal h2 (θ₁ ⊓ θ₂) f = boolVal h2 θ₁ f ⊓ boolVal h2 θ₂ f := by
  have : IsAtomic (IdemBool R) := h1
  rw [idemBool_eq_iff_forall_atom]; intro e
  rw [le_inf_iff, atom_le_boolVal_iff, atom_le_boolVal_iff, atom_le_boolVal_iff]
  simp [Formula.Realize]

/-- Boolean truth value preserves negation. -/
theorem boolVal_not (h1 : HasAxiom1 R) (h2 : HasAxiom2 R) {k : ℕ}
    (θ : Language.ring.Formula (Fin k)) (f : Fin k → R) :
    boolVal h2 (∼θ) f = (boolVal h2 θ f)ᶜ := by
  have : IsAtomic (IdemBool R) := h1
  rw [idemBool_eq_iff_forall_atom]; intro e; rw [atom_le_boolVal_iff]
  have hnot : Formula.Realize (∼θ) (stalkTuple f e.1) ↔ ¬θ.Realize (stalkTuple f e.1) := by
    simp [Formula.Realize]
  rw [hnot, ← atom_le_boolVal_iff h2 θ f e]
  exact ⟨fun hle ↦ ((BooleanAlgebra.isAtom_iff_le_or_le_compl.mp e.2).2 _).resolve_left hle,
    fun hcompl hle ↦ e.2.1 (le_bot_iff.mp (by simpa using le_inf hle hcompl))⟩

/-- Boolean truth value preserves binary disjunction. -/
theorem boolVal_sup (h1 : HasAxiom1 R) (h2 : HasAxiom2 R) {k : ℕ}
    (θ₁ θ₂ : Language.ring.Formula (Fin k)) (f : Fin k → R) :
    boolVal h2 (θ₁ ⊔ θ₂) f = boolVal h2 θ₁ f ⊔ boolVal h2 θ₂ f := by
  have : IsAtomic (IdemBool R) := h1
  rw [idemBool_eq_iff_forall_atom]; intro e
  rw [atom_le_boolVal_iff, BooleanAlgebra.isAtom_le_sup_iff e.2, atom_le_boolVal_iff,
    atom_le_boolVal_iff]; simp [Formula.Realize]

/-- Boolean truth value preserves implication as `⟦θ₁⟧ᶜ ⊔ ⟦θ₂⟧`. -/
theorem boolVal_imp (h1 : HasAxiom1 R) (h2 : HasAxiom2 R) {k : ℕ}
    (θ₁ θ₂ : Language.ring.Formula (Fin k)) (f : Fin k → R) :
    boolVal h2 (θ₁ ⟹ θ₂) f = (boolVal h2 θ₁ f)ᶜ ⊔ boolVal h2 θ₂ f := by
  rw [boolVal_congr h2 (θ₂ := ∼θ₁ ⊔ θ₂) fun _ ↦ by simp [Formula.Realize, imp_iff_not_or],
    boolVal_sup h1 h2, boolVal_not h1 h2]

/-- Boolean truth value of falsum is `⊥`. -/
theorem boolVal_falsum (h1 : HasAxiom1 R) (h2 : HasAxiom2 R) {k : ℕ} (f : Fin k → R) :
    boolVal h2 (⊥ : Language.ring.Formula (Fin k)) f = ⊥ := by
  have : IsAtomic (IdemBool R) := h1
  rw [idemBool_eq_iff_forall_atom]; intro e
  rw [atom_le_boolVal_iff]; simp [Formula.Realize, le_bot_iff, e.2.1]

/-- Boolean truth value of verum is `⊤`. -/
theorem boolVal_top (h1 : HasAxiom1 R) (h2 : HasAxiom2 R) {k : ℕ} (f : Fin k → R) :
    boolVal h2 (⊤ : Language.ring.Formula (Fin k)) f = ⊤ := by
  have : IsAtomic (IdemBool R) := h1
  rw [idemBool_eq_iff_forall_atom]; intro e; rw [atom_le_boolVal_iff]; simp [Formula.Realize]

/-- Instantiating the last variable decreases the Boolean truth value of an existential formula. -/
theorem boolVal_le_existsLast (h1 : HasAxiom1 R) (h2 : HasAxiom2 R)
    {k : ℕ} (θ : Language.ring.Formula (Fin (k + 1))) (f : Fin k → R) (g : R) :
    boolVal h2 θ (Fin.snoc f g) ≤ boolVal h2 (existsLastFormula θ) f := by
  have : IsAtomic (IdemBool R) := h1
  rw [idemBool_le_iff_forall_atom]; intro e he
  rw [atom_le_boolVal_iff] at he ⊢; rw [realize_existsLastFormula]
  refine ⟨stalkMap e.1 g, ?_⟩
  rwa [show Fin.snoc (stalkTuple f e.1) (stalkMap e.1 g) = stalkTuple (Fin.snoc f g) e.1 from
    funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i]

/-- Under Axiom 3, the Boolean truth value of an existential formula is attained at some element. -/
theorem boolVal_existsLast_eq (h1 : HasAxiom1 R) (h2 : HasAxiom2 R) (h3 : HasAxiom3 h2)
    {k : ℕ} (θ : Language.ring.Formula (Fin (k + 1))) (f : Fin k → R) :
    ∃ g : R, boolVal h2 (existsLastFormula θ) f = boolVal h2 θ (Fin.snoc f g) :=
  let ⟨g, hg⟩ := h3 k θ f; ⟨g, le_antisymm hg (boolVal_le_existsLast h1 h2 θ f g)⟩

end BoolValPreservation

private def finConjBounded {L : Language} {α : Type*} {n : ℕ} :
    ∀ {m : ℕ}, (Fin m → L.BoundedFormula α n) → L.BoundedFormula α n
  | 0, _ => ⊤
  | _ + 1, φs => finConjBounded (fun i ↦ φs i.castSucc) ⊓ φs (Fin.last _)

private theorem realize_finConjBounded {L : Language} {M : Type*} [L.Structure M] {α : Type*}
    {n : ℕ} : ∀ {m : ℕ} (φs : Fin m → L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      (finConjBounded φs).Realize v xs ↔ ∀ i : Fin m, (φs i).Realize v xs
  | 0, _, _, _ => by simp [finConjBounded]
  | m + 1, φs, v, xs => by
      simp only [finConjBounded, BoundedFormula.realize_inf, realize_finConjBounded]
      exact ⟨fun ⟨hc, hl⟩ i ↦ Fin.lastCases hl hc i, fun h ↦ ⟨fun i ↦ h i.castSucc, h _⟩⟩

/-- Finite conjunction of an `m`-tuple of first-order formulas. -/
def finConjFormula {L : Language} {α : Type*} {m : ℕ} (θs : Fin m → L.Formula α) : L.Formula α :=
  finConjBounded θs

/-- Realization of `finConjFormula` in any `L`-structure. -/
@[simp]
theorem realize_finConjFormula {L : Language} {S : Type*} [L.Structure S] {α : Type*}
    {m : ℕ} (θs : Fin m → L.Formula α) (a : α → S) :
    (finConjFormula θs).Realize a ↔ ∀ i : Fin m, (θs i).Realize a :=
  realize_finConjBounded θs a default

/-- Finite disjunction of an `m`-tuple of first-order formulas. -/
def finDisjFormula {L : Language} {α : Type*} : ∀ {m : ℕ}, (Fin m → L.Formula α) → L.Formula α
  | 0, _ => ⊥
  | _ + 1, θs => finDisjFormula (fun i ↦ θs i.castSucc) ⊔ θs (Fin.last _)

/-- Realization of `finDisjFormula` in any `L`-structure. -/
@[simp]
theorem realize_finDisjFormula {L : Language} {S : Type*} [L.Structure S] {α : Type*} :
    ∀ {m : ℕ} (θs : Fin m → L.Formula α) (a : α → S),
      (finDisjFormula θs).Realize a ↔ ∃ i : Fin m, (θs i).Realize a
  | 0, _, _ => by simp [finDisjFormula, Formula.Realize]
  | m + 1, θs, a => by
      have ih := realize_finDisjFormula (S := S) (fun i : Fin m ↦ θs i.castSucc) a
      simp only [finDisjFormula, Formula.Realize, BoundedFormula.realize_sup] at ih ⊢
      rw [ih]
      exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩) (fun hl ↦ ⟨Fin.last m, hl⟩),
        fun ⟨i, hi⟩ ↦ Fin.lastCases (fun h ↦ Or.inr h) (fun j h ↦ Or.inl ⟨j, h⟩) i hi⟩

/-- Boolean truth value preserves finite conjunctions. -/
theorem boolVal_finConjFormula {R : Type*} [CommRing R] (h1 : HasAxiom1 R) (h2 : HasAxiom2 R)
    {k m : ℕ} (θs : Fin m → Language.ring.Formula (Fin k)) (f : Fin k → R) :
    boolVal h2 (finConjFormula θs) f = Finset.univ.inf (fun i ↦ boolVal h2 (θs i) f) := by
  have : IsAtomic (IdemBool R) := h1
  rw [idemBool_eq_iff_forall_atom]; intro e
  simp only [atom_le_boolVal_iff, realize_finConjFormula, Finset.le_inf_iff, Finset.mem_univ,
    forall_const]

/-- Boolean truth value preserves finite disjunctions. -/
theorem boolVal_finDisjFormula {R : Type*} [CommRing R] (h1 : HasAxiom1 R) (h2 : HasAxiom2 R)
    {k m : ℕ} (θs : Fin m → Language.ring.Formula (Fin k)) (f : Fin k → R) :
    boolVal h2 (finDisjFormula θs) f = Finset.univ.sup (fun i ↦ boolVal h2 (θs i) f) := by
  have : IsAtomic (IdemBool R) := h1
  rw [idemBool_eq_iff_forall_atom]; intro e
  simp only [atom_le_boolVal_iff, realize_finDisjFormula,
    BooleanAlgebra.isAtom_le_finset_sup_iff e.2, Finset.mem_univ, true_and]

/-- If at every atom stalk and parameter tuple exactly one formula in `θs` holds, then `θs`
forms a partition sequence on `R`. -/
theorem isPartitionOnRing_of_existsUnique {R : Type*} [CommRing R]
    (h1 : HasAxiom1 R) (h2 : HasAxiom2 R) {k m : ℕ} {θs : Fin m → Language.ring.Formula (Fin k)}
    (h : ∀ (e : AtomIdem R) (f : Fin k → R), ∃! j : Fin m, (θs j).Realize (stalkTuple f e.1)) :
    IsPartitionOnRing h2 θs := by
  have : IsAtomic (IdemBool R) := h1
  intro f; refine ⟨?_, fun i j hij ↦ ?_⟩
  · rw [idemBool_eq_iff_forall_atom]; intro e
    simp only [le_top, iff_true, BooleanAlgebra.isAtom_le_finset_sup_iff e.2, Finset.mem_univ,
      true_and, atom_le_boolVal_iff]; exact (h e f).exists
  · dsimp only; rw [disjoint_iff, idemBool_eq_iff_forall_atom]; intro e
    simp only [le_inf_iff, atom_le_boolVal_iff, le_bot_iff, e.2.1, iff_false, not_and]
    exact fun hi hj ↦ hij ((h e f).unique hi hj)

/-! ### 2. DNF Partition Sequence Construction -/

/-- The minterm ring formula corresponding to a truth assignment `σ : Fin m → Bool`. -/
def mintermRingFormula {k m : ℕ} (θs : Fin m → Language.ring.Formula (Fin k))
    (σ : Fin m → Bool) : Language.ring.Formula (Fin k) :=
  finConjFormula fun i ↦ if σ i then θs i else ∼(θs i)

/-- Unfolding identity for `mintermRingFormula`. -/
theorem mintermRingFormula_def {k m : ℕ} (θs : Fin m → Language.ring.Formula (Fin k))
    (σ : Fin m → Bool) :
    mintermRingFormula θs σ = finConjFormula fun i ↦ if σ i then θs i else ∼(θs i) := by rfl

/-- Realization of `mintermRingFormula` in any `Language.ring`-structure. -/
@[simp]
theorem realize_mintermRingFormula {S : Type*} [Language.ring.Structure S] {k m : ℕ}
    (θs : Fin m → Language.ring.Formula (Fin k)) (σ : Fin m → Bool) (a : Fin k → S) :
    (mintermRingFormula θs σ).Realize a ↔
      ∀ i : Fin m, if σ i then (θs i).Realize a else ¬(θs i).Realize a := by
  rw [mintermRingFormula_def, realize_finConjFormula]
  exact forall_congr' fun i ↦ by cases hσ : σ i <;> simp [Formula.Realize]

/-- The Boolean truth value of a minterm formula is the corresponding Boolean algebra minterm. -/
theorem boolVal_mintermRingFormula {R : Type*} [CommRing R] (h1 : HasAxiom1 R) (h2 : HasAxiom2 R)
    {k m : ℕ} (θs : Fin m → Language.ring.Formula (Fin k)) (σ : Fin m → Bool) (f : Fin k → R) :
    boolVal h2 (mintermRingFormula θs σ) f =
      BooleanAlgebra.minterm (fun i ↦ boolVal h2 (θs i) f) σ := by
  rw [mintermRingFormula_def, boolVal_finConjFormula h1 h2, BooleanAlgebra.minterm_def]
  congr 1; funext i; cases hσ : σ i
  · simp [BooleanAlgebra.polarize_false, boolVal_not h1 h2]
  · simp [BooleanAlgebra.polarize_true]

/-- Effective binary encoding equivalence between `Fin m → Bool` and `Fin (2 ^ m)`. -/
def boolFunEquivFin : (m : ℕ) → (Fin m → Bool) ≃ Fin (2 ^ m)
  | 0 => ⟨fun _ ↦ ⟨0, by decide⟩, fun _ ↦ Fin.elim0, fun _ ↦ funext fun i ↦ i.elim0,
      fun j ↦ Fin.ext (Nat.lt_one_iff.mp j.2).symm⟩
  | m + 1 =>
      let e := boolFunEquivFin m
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      let half : Fin (2 ^ (m + 1)) → Fin (2 ^ m) := fun j ↦ ⟨j.1 / 2, by have := j.2; omega⟩
      { toFun := fun σ ↦ ⟨2 * (e (Fin.init σ)).1 + if σ (Fin.last m) then 1 else 0, by
          have := (e (Fin.init σ)).2; split_ifs <;> omega⟩
        invFun := fun j ↦ Fin.snoc (α := fun _ ↦ Bool) (e.symm (half j)) (decide (j.1 % 2 = 1))
        left_inv := fun σ ↦ funext fun i ↦ Fin.lastCases
          (by simp only [Fin.snoc_last]
              rcases Bool.eq_false_or_eq_true (σ (Fin.last m)) with h | h <;> simp [h])
          (fun l ↦ by
            simp only [Fin.snoc_castSucc]
            rw [show half ⟨2 * (e (Fin.init σ)).1 + if σ (Fin.last m) then 1 else 0, by
                have := (e (Fin.init σ)).2; split_ifs <;> omega⟩ = e (Fin.init σ) from
              Fin.ext (by dsimp only [half]; split_ifs <;> omega), e.symm_apply_apply]; rfl) i
        right_inv := fun j ↦ Fin.ext <| by
          simp only [Fin.snoc_last]
          rw [show Fin.init (Fin.snoc (α := fun _ ↦ Bool) (e.symm (half j))
              (decide (j.1 % 2 = 1))) = e.symm (half j) from funext fun _ ↦ by simp [Fin.init],
            e.apply_symm_apply]; simp only [half, decide_eq_true_eq]; split_ifs <;> omega }

/-- The `2 ^ m` minterm formulas forming the DNF partition sequence associated to `θs`. -/
def dnfPartitionFormulas {k m : ℕ} (θs : Fin m → Language.ring.Formula (Fin k)) :
    Fin (2 ^ m) → Language.ring.Formula (Fin k) :=
  fun j ↦ mintermRingFormula θs ((boolFunEquivFin m).symm j)

/-- Unfolding identity for `dnfPartitionFormulas`. -/
theorem dnfPartitionFormulas_def {k m : ℕ} (θs : Fin m → Language.ring.Formula (Fin k)) :
    dnfPartitionFormulas θs = fun j ↦ mintermRingFormula θs ((boolFunEquivFin m).symm j) := by rfl

/-- Evaluation of `dnfPartitionFormulas` at an index. -/
@[simp]
theorem dnfPartitionFormulas_apply {k m : ℕ} (θs : Fin m → Language.ring.Formula (Fin k))
    (j : Fin (2 ^ m)) :
    dnfPartitionFormulas θs j = mintermRingFormula θs ((boolFunEquivFin m).symm j) := by rfl

/-- In any `Language.ring`-structure, every tuple satisfies a unique DNF minterm formula. -/
theorem existsUnique_realize_dnfPartitionFormulas {S : Type*} [Language.ring.Structure S]
    {k m : ℕ} (θs : Fin m → Language.ring.Formula (Fin k)) (a : Fin k → S) :
    ∃! j : Fin (2 ^ m), (dnfPartitionFormulas θs j).Realize a := by
  classical
  let σ : Fin m → Bool := fun i ↦ decide ((θs i).Realize a)
  refine ⟨boolFunEquivFin m σ, ?_, fun j hj ↦ ?_⟩
  · dsimp only; rw [dnfPartitionFormulas_apply, (boolFunEquivFin m).symm_apply_apply,
      realize_mintermRingFormula]; intro i; by_cases hi : (θs i).Realize a <;> simp [σ, hi]
  · dsimp only at hj; rw [dnfPartitionFormulas_apply, realize_mintermRingFormula] at hj
    apply (boolFunEquivFin m).symm.injective; rw [(boolFunEquivFin m).symm_apply_apply]; funext i
    have hi := hj i; cases hji : (boolFunEquivFin m).symm j i <;> simp_all [σ]

/-- The DNF minterm sequence is a partition sequence on every ring satisfying Axioms 1 and 2. -/
theorem isPartitionOnRing_dnfPartitionFormulas {R : Type*} [CommRing R]
    (h1 : HasAxiom1 R) (h2 : HasAxiom2 R) {k m : ℕ} (θs : Fin m → Language.ring.Formula (Fin k)) :
    IsPartitionOnRing h2 (dnfPartitionFormulas θs) :=
  isPartitionOnRing_of_existsUnique h1 h2 fun e f ↦
    existsUnique_realize_dnfPartitionFormulas θs (stalkTuple f e.1)

/-- The Boolean truth value of each DNF partition formula is the corresponding Boolean minterm. -/
theorem boolVal_dnfPartitionFormulas {R : Type*} [CommRing R] (h1 : HasAxiom1 R) (h2 : HasAxiom2 R)
    {k m : ℕ} (θs : Fin m → Language.ring.Formula (Fin k)) (j : Fin (2 ^ m)) (f : Fin k → R) :
    boolVal h2 (dnfPartitionFormulas θs j) f =
      BooleanAlgebra.minterm (fun l ↦ boolVal h2 (θs l) f) ((boolFunEquivFin m).symm j) :=
  boolVal_mintermRingFormula h1 h2 θs ((boolFunEquivFin m).symm j) f

private def finSupFilteredTerm {α : Type*} :
    ∀ {N : ℕ}, (Fin N → Bool) → (Fin N → Language.booleanAlgebra.Term α) →
      Language.booleanAlgebra.Term α
  | 0, _, _ => FirstOrder.BooleanAlgebra.botTerm
  | _ + 1, p, ts =>
      let prev := finSupFilteredTerm (fun i ↦ p i.castSucc) (fun i ↦ ts i.castSucc)
      if p (Fin.last _) then FirstOrder.BooleanAlgebra.supTerm prev (ts (Fin.last _)) else prev

private theorem realize_finSupFilteredTerm {B : Type*} [BooleanAlgebra B] {α : Type*} :
    ∀ {N : ℕ} (p : Fin N → Bool) (ts : Fin N → Language.booleanAlgebra.Term α) (v : α → B),
      (finSupFilteredTerm p ts).realize v =
        (Finset.univ.filter fun j : Fin N ↦ p j = true).sup (fun j ↦ (ts j).realize v)
  | 0, _, _, _ => by simp [finSupFilteredTerm]
  | N + 1, p, ts, v => by
      dsimp only [finSupFilteredTerm]; cases hp : p (Fin.last N)
      · simp only [Bool.false_eq_true, ↓reduceIte, realize_finSupFilteredTerm]
        refine le_antisymm (Finset.sup_le fun i hi ↦ Finset.le_sup
            (f := fun j : Fin (N + 1) ↦ (ts j).realize v) (by simpa using hi))
          (Finset.sup_le fun j hj ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Fin.lastCases (fun h ↦ by simp [hp] at h) (fun i hi ↦
          Finset.le_sup (f := fun l : Fin N ↦ (ts l.castSucc).realize v) (by simpa using hi)) j hj
      · simp only [↓reduceIte, FirstOrder.BooleanAlgebra.realize_supTerm,
          realize_finSupFilteredTerm]
        refine le_antisymm (sup_le (Finset.sup_le fun i hi ↦ Finset.le_sup
              (f := fun j : Fin (N + 1) ↦ (ts j).realize v) (by simpa using hi))
            (Finset.le_sup (f := fun j : Fin (N + 1) ↦ (ts j).realize v) (by simp [hp])))
          (Finset.sup_le fun j hj ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Fin.lastCases (fun _ ↦ le_sup_right) (fun i hi ↦ le_trans
          (Finset.le_sup (f := fun l : Fin N ↦ (ts l.castSucc).realize v) (by simpa using hi))
          le_sup_left) j hj

/-- Given a Boolean algebra formula `Φ'` in `m` variables, substitute each variable `l` by the
join of all minterm variables `j` whose assignment has bit `l = true`. -/
def dnfPartitionBoolFormula {m : ℕ} (Φ' : Language.booleanAlgebra.Formula (Fin m)) :
    Language.booleanAlgebra.Formula (Fin (2 ^ m)) :=
  Φ'.subst fun l ↦
    finSupFilteredTerm (fun j : Fin (2 ^ m) ↦ (boolFunEquivFin m).symm j l) (fun j ↦ .var j)

/-- Evaluating `dnfPartitionBoolFormula Φ'` on the Boolean values of `dnfPartitionFormulas θs`
is equivalent to evaluating `Φ'` on the Boolean values of `θs`. -/
theorem realize_dnfPartitionBoolFormula {R : Type*} [CommRing R]
    (h1 : HasAxiom1 R) (h2 : HasAxiom2 R) {k m : ℕ}
    (Φ' : Language.booleanAlgebra.Formula (Fin m))
    (θs : Fin m → Language.ring.Formula (Fin k)) (f : Fin k → R) :
    (dnfPartitionBoolFormula Φ').Realize (fun j ↦ boolVal h2 (dnfPartitionFormulas θs j) f) ↔
      Φ'.Realize (fun l ↦ boolVal h2 (θs l) f) := by
  rw [dnfPartitionBoolFormula, Formula.Realize, BoundedFormula.realize_subst]
  have harg : (fun l : Fin m ↦
      (finSupFilteredTerm (fun j : Fin (2 ^ m) ↦ (boolFunEquivFin m).symm j l)
        (fun j ↦ .var j)).realize (fun j ↦ boolVal h2 (dnfPartitionFormulas θs j) f)) =
      fun l : Fin m ↦ boolVal h2 (θs l) f := funext fun l ↦ by
    rw [realize_finSupFilteredTerm]
    simp only [Term.realize_var, boolVal_dnfPartitionFormulas h1 h2]
    rw [BooleanAlgebra.eq_sup_filter_minterm (fun i ↦ boolVal h2 (θs i) f) l]
    refine le_antisymm (Finset.sup_le fun j hj ↦ Finset.le_sup
        (f := BooleanAlgebra.minterm (fun i ↦ boolVal h2 (θs i) f)) (by simpa using hj))
      (Finset.sup_le fun σ hσ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        simpa using Finset.le_sup (f := fun j : Fin (2 ^ m) ↦
          BooleanAlgebra.minterm (fun i ↦ boolVal h2 (θs i) f) ((boolFunEquivFin m).symm j))
          (show boolFunEquivFin m σ ∈ Finset.univ.filter
            (fun j : Fin (2 ^ m) ↦ (boolFunEquivFin m).symm j l = true) by simp [hσ]))
  rw [harg]; rfl

/-! ### 3. Products of Connected Commutative Unital Rings Satisfy Axioms 1–5 -/

/-- A commutative ring with a connected prime spectrum is nontrivial. -/
theorem nontrivial_of_connectedSpace_primeSpectrum {S : Type*} [CommRing S]
    [ConnectedSpace (PrimeSpectrum S)] : Nontrivial S := by
  obtain ⟨p⟩ := ‹ConnectedSpace (PrimeSpectrum S)›.toNonempty
  refine nontrivial_of_ne (0 : S) 1 fun h01 ↦ p.isPrime.ne_top ?_
  rw [Ideal.eq_top_iff_one, ← h01]; exact p.asIdeal.zero_mem

private def piEvalRingHom {I : Type*} {F : I → Type*} [∀ i, CommRing (F i)] (i : I) :
    (∀ j, F j) →[Language.ring] F i where
  toFun x := x i
  map_fun' {n} fn x := by
    cases fn with
    | add =>
        exact (congrFun (FirstOrder.Ring.CompatibleRing.funMap_add x) i).trans
          (FirstOrder.Ring.CompatibleRing.funMap_add (R := F i)
            ((fun y : ∀ j, F j ↦ y i) ∘ x)).symm
    | mul =>
        exact (congrFun (FirstOrder.Ring.CompatibleRing.funMap_mul x) i).trans
          (FirstOrder.Ring.CompatibleRing.funMap_mul (R := F i)
            ((fun y : ∀ j, F j ↦ y i) ∘ x)).symm
    | neg =>
        exact (congrFun (FirstOrder.Ring.CompatibleRing.funMap_neg x) i).trans
          (FirstOrder.Ring.CompatibleRing.funMap_neg (R := F i)
            ((fun y : ∀ j, F j ↦ y i) ∘ x)).symm
    | zero =>
        exact (congrFun (FirstOrder.Ring.CompatibleRing.funMap_zero x) i).trans
          (FirstOrder.Ring.CompatibleRing.funMap_zero (R := F i)
            ((fun y : ∀ j, F j ↦ y i) ∘ x)).symm
    | one =>
        exact (congrFun (FirstOrder.Ring.CompatibleRing.funMap_one x) i).trans
          (FirstOrder.Ring.CompatibleRing.funMap_one (R := F i)
            ((fun y : ∀ j, F j ↦ y i) ∘ x)).symm
  map_rel' r := r.elim

section ProductConnected

variable {I : Type*} {F : I → Type*}
variable [∀ i, CommRing (F i)] [∀ i, ConnectedSpace (PrimeSpectrum (F i))]

private theorem pi_idem_eq_zero_or_one (e : IdemBool (∀ i, F i)) (i : I) :
    (e : ∀ j, F j) i = 0 ∨ (e : ∀ j, F j) i = 1 := by
  have : Nontrivial (F i) := nontrivial_of_connectedSpace_primeSpectrum
  exact (TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mp inferInstance) _
    (by simpa [IsIdempotentElem] using congrFun (isIdempotentElem_coe e).eq i)

/-- Canonical order isomorphism identifying `IdemBool (∀ i, F i)` with `Set I` when each `F i`
has a connected prime spectrum. -/
noncomputable def piIdemBoolOrderIsoSet : IdemBool (∀ i, F i) ≃o Set I := by
  classical
  refine
    { toFun := fun e ↦ {i : I | (e : ∀ j, F j) i = 1}
      invFun := fun S ↦ ⟨fun i ↦ if i ∈ S then 1 else 0, mem_idemBool_iff.mpr (by
        change (fun i ↦ if i ∈ S then (1 : F i) else 0) * _ = _
        funext i; dsimp only [Pi.mul_apply]; split_ifs <;> simp)⟩
      left_inv := fun e ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only [Set.mem_ofPred_eq]
        have : Nontrivial (F i) := nontrivial_of_connectedSpace_primeSpectrum
        rcases pi_idem_eq_zero_or_one e i with h | h <;> simp [h, zero_ne_one]
      right_inv := fun S ↦ Set.ext fun i ↦ by
        have : Nontrivial (F i) := nontrivial_of_connectedSpace_primeSpectrum
        dsimp only [Set.mem_ofPred_eq]; split_ifs with hi <;> simp [hi, zero_ne_one]
      map_rel_iff' := fun {a b} ↦ by
        rw [TauCeti.centralIdempotents_le_iff]
        refine ⟨fun hab ↦ funext fun i ↦ ?_, fun hab i ha1 ↦ ?_⟩
        · dsimp only [Pi.mul_apply]
          rcases pi_idem_eq_zero_or_one a i with ha0 | ha1
          · rw [ha0, zero_mul]
          · rw [ha1, hab ha1, mul_one]
        · have hi := congrFun hab i; dsimp only [Pi.mul_apply] at hi; rwa [ha1, one_mul] at hi }

/-- Membership in `piIdemBoolOrderIsoSet e` means the `i`-th coordinate equals `1`. -/
@[simp]
theorem mem_piIdemBoolOrderIsoSet_iff (e : IdemBool (∀ i, F i)) (i : I) :
    i ∈ piIdemBoolOrderIsoSet e ↔ (e : ∀ j, F j) i = 1 := by rfl

/-- Evaluation of `(piIdemBoolOrderIsoSet.symm S : ∀ i, F i)` at a coordinate. -/
@[simp]
theorem piIdemBoolOrderIsoSet_symm_apply (S : Set I) (i : I) :
    ((piIdemBoolOrderIsoSet (F := F).symm S : IdemBool (∀ j, F j)) : ∀ j, F j) i =
      @ite (F i) (i ∈ S) (Classical.propDecidable _) 1 0 := by rfl

/-- Canonical equivalence identifying atoms of `IdemBool (∀ i, F i)` with indices `I`. -/
noncomputable def piAtomIdemEquiv : AtomIdem (∀ i, F i) ≃ I := by
  classical
  refine
    { toFun := fun e ↦
        (Set.isAtom_iff.mp (((piIdemBoolOrderIsoSet (F := F)).isAtom_iff e.1).mpr e.2)).choose
      invFun := fun i ↦ ⟨(piIdemBoolOrderIsoSet (F := F)).symm {i},
        ((piIdemBoolOrderIsoSet (F := F)).symm.isAtom_iff {i}).mpr (Set.isAtom_singleton i)⟩
      left_inv := fun e ↦ Subtype.ext <| (piIdemBoolOrderIsoSet (F := F)).injective <| by
        rw [OrderIso.apply_symm_apply]
        exact (Set.isAtom_iff.mp
          (((piIdemBoolOrderIsoSet (F := F)).isAtom_iff e.1).mpr e.2)).choose_spec.symm
      right_inv := fun i ↦ Set.singleton_eq_singleton_iff.mp <|
        (((piIdemBoolOrderIsoSet (F := F)).apply_symm_apply {i}).symm.trans
          (Set.isAtom_iff.mp (((piIdemBoolOrderIsoSet (F := F)).isAtom_iff _).mpr
            (((piIdemBoolOrderIsoSet (F := F)).symm.isAtom_iff {i}).mpr
              (Set.isAtom_singleton i)))).choose_spec).symm }

/-- The image of the `i`-th atom under `piIdemBoolOrderIsoSet` is `{i}`. -/
@[simp]
theorem piIdemBoolOrderIsoSet_piAtomIdemEquiv_symm (i : I) :
    piIdemBoolOrderIsoSet (piAtomIdemEquiv (F := F).symm i).1 = {i} := by
  rw [show (piAtomIdemEquiv (F := F).symm i).1 = (piIdemBoolOrderIsoSet (F := F)).symm {i} by rfl,
    OrderIso.apply_symm_apply]

/-- The underlying ring element of the `i`-th atom in `∏ i, F i` is `Pi.single i 1`. -/
theorem piAtomIdemEquiv_symm_apply (i : I) :
    ((piAtomIdemEquiv (F := F).symm i).1 : ∀ j, F j) =
      @Pi.single I F _ (Classical.decEq I) i 1 := funext fun j ↦ by
  rw [show (piAtomIdemEquiv (F := F).symm i).1 = (piIdemBoolOrderIsoSet (F := F)).symm {i} by rfl,
    piIdemBoolOrderIsoSet_symm_apply]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, Set.mem_singleton_iff]

/-- An atom index `i` lies below an idempotent `e` iff `i ∈ piIdemBoolOrderIsoSet e`. -/
theorem piAtomIdemEquiv_symm_le_iff (i : I) (e : IdemBool (∀ j, F j)) :
    (piAtomIdemEquiv (F := F).symm i).1 ≤ e ↔ i ∈ piIdemBoolOrderIsoSet e := by
  rw [← (piIdemBoolOrderIsoSet (F := F)).le_iff_le, piIdemBoolOrderIsoSet_piAtomIdemEquiv_symm]
  exact Set.singleton_subset_iff

/-- Canonical ring isomorphism identifying the stalk of `∀ j, F j` at the `i`-th atom with `F i`. -/
noncomputable def piStalkEquivFactor (i : I) :
    Stalk (∀ j, F j) (piAtomIdemEquiv (F := F).symm i).1 ≃+* F i := by
  classical
  let e : IdemBool (∀ j, F j) := (piAtomIdemEquiv (F := F).symm i).1
  have he_i : (e : ∀ j, F j) i = 1 := (mem_piIdemBoolOrderIsoSet_iff e i).mp (by simp [e])
  have he_ne : ∀ j ≠ i, (e : ∀ l, F l) j = 0 := fun j hji ↦
    (pi_idem_eq_zero_or_one e j).resolve_right fun h1 ↦
      hji (by simpa [e] using (mem_piIdemBoolOrderIsoSet_iff e j).mpr h1)
  have hmem : ∀ a : F i, Pi.single i a ∈ Subsemigroup.corner (e : ∀ j, F j) := fun a ↦ by
    have hsingle : Pi.single i a = (e : ∀ j, F j) * Pi.single i a := funext fun j ↦ by
      dsimp only [Pi.mul_apply]
      by_cases hji : j = i
      · subst hji; rw [he_i, one_mul]
      · rw [he_ne j hji, zero_mul, Pi.single_eq_of_ne hji]
    rw [hsingle]
    exact mul_mem_cornerStalk e (Pi.single i a)
  exact (cornerStalkEquivStalk e).symm.trans
    { toFun := fun x ↦ x.1 i, invFun := fun a ↦ ⟨Pi.single i a, hmem a⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun j ↦ by
        dsimp only; by_cases hji : j = i
        · subst hji; simp
        · rw [Pi.single_eq_of_ne hji]
          have hx := congrFun (IsIdempotentElem.corner_val_mul _ x) j
          dsimp only [Pi.mul_apply] at hx; rwa [he_ne j hji, mul_zero] at hx
      right_inv := fun a ↦ by simp
      map_mul' := fun _ _ ↦ by rw [IsIdempotentElem.Corner.val_mul]; rfl
      map_add' := fun _ _ ↦ by rw [IsIdempotentElem.Corner.val_add]; rfl }

/-- Compatibility of `piStalkEquivFactor i` with `stalkMap`. -/
@[simp]
theorem piStalkEquivFactor_stalkMap (i : I) (f : ∀ j, F j) :
    piStalkEquivFactor i (stalkMap (piAtomIdemEquiv (F := F).symm i).1 f) = f i := by
  have he_i : ((piAtomIdemEquiv (F := F).symm i).1 : ∀ j, F j) i = 1 :=
    (mem_piIdemBoolOrderIsoSet_iff _ i).mp (by simp)
  change (((cornerStalkEquivStalk (piAtomIdemEquiv (F := F).symm i).1).symm
    (stalkMap (piAtomIdemEquiv (F := F).symm i).1 f)).1) i = f i
  rw [cornerStalkEquivStalk_symm_stalkMap]; dsimp only [Pi.mul_apply]; rw [he_i, one_mul]

private theorem realize_stalkTuple_pi_iff {k : ℕ} (θ : Language.ring.Formula (Fin k))
    (f : Fin k → ∀ j, F j) (i : I) :
    θ.Realize (stalkTuple f (piAtomIdemEquiv (F := F).symm i).1) ↔
      θ.Realize (fun l ↦ f l i) := by
  let σ := FirstOrder.Ring.languageEquivEquivRingEquiv.symm (piStalkEquivFactor (F := F) i)
  have hmap := FirstOrder.Language.StrongHomClass.realize_formula σ θ
    (v := stalkTuple f (piAtomIdemEquiv (F := F).symm i).1)
  rw [show σ ∘ stalkTuple f (piAtomIdemEquiv (F := F).symm i).1 = fun l ↦ f l i from
    funext fun l ↦ by simp only [Function.comp_apply, stalkTuple_apply]; exact
      piStalkEquivFactor_stalkMap i (f l)] at hmap
  exact hmap.symm

/-- Products of connected commutative unital rings satisfy Axiom 1. -/
theorem hasAxiom1_pi : HasAxiom1 (∀ i, F i) := ⟨fun e ↦ by
  by_cases he : e = ⊥
  · exact Or.inl he
  · right
    rcases (Set.nonempty_iff_ne_empty (s := piIdemBoolOrderIsoSet (F := F) e)).mpr
      (fun hemp ↦ he ((piIdemBoolOrderIsoSet (F := F)).injective
        (by rw [hemp, map_bot]; rfl))) with ⟨i, hi⟩
    exact ⟨(piAtomIdemEquiv (F := F).symm i).1, (piAtomIdemEquiv (F := F).symm i).2,
      (piAtomIdemEquiv_symm_le_iff i e).mpr hi⟩⟩

/-- Products of connected commutative unital rings satisfy Axiom 2. -/
theorem hasAxiom2_pi : HasAxiom2 (∀ i, F i) := by
  have : IsAtomic (IdemBool (∀ i, F i)) := hasAxiom1_pi
  intro k θ f
  let b : IdemBool (∀ i, F i) :=
    (piIdemBoolOrderIsoSet (F := F)).symm {i : I | θ.Realize (fun l ↦ f l i)}
  have hb : HasBooleanValue (∀ i, F i) θ f b := fun e ↦ by
    rw [← (piAtomIdemEquiv (F := F)).symm_apply_apply e, realize_stalkTuple_pi_iff,
      piAtomIdemEquiv_symm_le_iff]; simp [b]
  exact ⟨b, hb, fun b' hb' ↦ (idemBool_eq_iff_forall_atom).mpr fun e ↦ by rw [← hb' e, hb e]⟩

/-- Coordinatewise characterization of Boolean truth values in a product of connected rings. -/
theorem boolVal_pi_apply {k : ℕ} (θ : Language.ring.Formula (Fin k))
    (f : Fin k → ∀ j, F j) (i : I) :
    i ∈ piIdemBoolOrderIsoSet (boolVal (hasAxiom2_pi (F := F)) θ f) ↔
      θ.Realize (fun l ↦ f l i) := by
  rw [← piAtomIdemEquiv_symm_le_iff, atom_le_boolVal_iff, realize_stalkTuple_pi_iff]

/-- Products of connected commutative unital rings satisfy Axiom 3. -/
theorem hasAxiom3_pi : HasAxiom3 (hasAxiom2_pi (F := F)) := by
  classical
  intro k θ f
  let g : ∀ i, F i := fun i ↦
    if h : ∃ y : F i, θ.Realize (Fin.snoc (fun l ↦ f l i) y) then h.choose else 0
  refine ⟨g, (piIdemBoolOrderIsoSet (F := F)).le_iff_le.mp fun i hi ↦ ?_⟩
  rw [boolVal_pi_apply, realize_existsLastFormula] at hi
  rw [boolVal_pi_apply]
  have hg : g i = hi.choose := dite_eq_left hi
  rw [show (fun l : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ ∀ j, F j) f g l i) =
      Fin.snoc (fun l ↦ f l i) (g i) from
    funext fun l ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) l, hg]
  exact hi.choose_spec

/-- Products of connected commutative unital rings satisfy Axiom 4. -/
theorem hasAxiom4_pi : HasAxiom4 (hasAxiom2_pi (F := F)) := by
  intro k θ hθ f
  cases hθ with
  | equal t₁ t₂ =>
      have htop : boolVal (hasAxiom2_pi (F := F)) (t₁ =' t₂) f = ⊤ ↔
          ∀ i : I, i ∈ piIdemBoolOrderIsoSet (boolVal (hasAxiom2_pi (F := F)) (t₁ =' t₂) f) := by
        rw [← (piIdemBoolOrderIsoSet (F := F)).injective.eq_iff, map_top, Set.top_eq_univ,
          Set.eq_univ_iff_forall]
      rw [htop]; simp only [boolVal_pi_apply, Formula.Realize, BoundedFormula.realize_bdEqual]
      have hterm : ∀ (t : Language.ring.Term (Fin k ⊕ Fin 0)) (i : I),
          (t.realize (Sum.elim f (default : Fin 0 → ∀ j, F j))) i =
            t.realize (Sum.elim (fun l ↦ f l i) (default : Fin 0 → F i)) := fun t i ↦ by
        have h := (FirstOrder.Language.HomClass.realize_term (piEvalRingHom (F := F) i)
          (t := t) (v := Sum.elim f (default : Fin 0 → ∀ j, F j))).symm
        exact h.trans (congrArg (fun v ↦ t.realize v)
          (funext fun x ↦ Sum.casesOn x (fun _ ↦ rfl) fun j ↦ j.elim0))
      simp only [← hterm]; exact funext_iff
  | rel r _ => exact r.elim

/-- Products of connected commutative unital rings satisfy Axiom 5. -/
theorem hasAxiom5_pi : HasAxiom5 (hasAxiom2_pi (F := F)) := by
  classical
  intro k m φ θs _ f
  constructor
  · rintro ⟨g, hg⟩; rw [realize_starFormula] at hg ⊢
    rcases hg with ⟨w, hw, hle, hφ⟩
    exact ⟨w, hw, fun j ↦ (hle j).trans
      (boolVal_le_existsLast hasAxiom1_pi hasAxiom2_pi (θs j) f g), hφ⟩
  · intro hstar; rw [realize_starFormula] at hstar; rcases hstar with ⟨Y, hY, hle, hφ⟩
    have huniq : ∀ i : I, ∃! j : Fin m, (piAtomIdemEquiv (F := F).symm i).1 ≤ Y j := fun i ↦
      hY.existsUnique_atom_le (piAtomIdemEquiv (F := F).symm i).2
    have hex : ∀ i : I, ∃ y : F i,
        (θs (huniq i).choose).Realize (Fin.snoc (fun l ↦ f l i) y) := fun i ↦ by
      have hle_i := (huniq i).choose_spec.1.trans (hle (huniq i).choose)
      rwa [piAtomIdemEquiv_symm_le_iff, boolVal_pi_apply, realize_existsLastFormula] at hle_i
    let g : ∀ i, F i := fun i ↦ (hex i).choose
    refine ⟨g, (realize_starFormula _ _).mpr ⟨Y, hY, fun j ↦ ?_, hφ⟩⟩
    rw [← (piIdemBoolOrderIsoSet (F := F)).le_iff_le]; intro i hi
    rw [← piAtomIdemEquiv_symm_le_iff] at hi
    rw [boolVal_pi_apply, show (fun l : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ ∀ j, F j) f g l i) =
        Fin.snoc (fun l ↦ f l i) (g i) from
      funext fun l ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) l,
      (huniq i).unique hi (huniq i).choose_spec.1]
    exact (hex i).choose_spec

/-- Every product of connected commutative unital rings satisfies all five Feferman–Vaught
axioms. -/
theorem satisfiesFefermanVaughtAxioms_pi : SatisfiesFefermanVaughtAxioms (∀ i, F i) :=
  ⟨hasAxiom1_pi, hasAxiom2_pi, hasAxiom3_pi, hasAxiom4_pi, hasAxiom5_pi⟩

end ProductConnected

/-! ### 4. First-Order Definability and Elementary Invariance of Axioms 1–5 -/

/-- Translate a ring term in `Fin k ⊕ Fin n` into `Fin (k + 1) ⊕ Fin n` relativized to the corner
ring `eR` where `Fin.last k` represents `e`. -/
def stalkRelativizeTerm {k n : ℕ} :
    Language.ring.Term (Fin k ⊕ Fin n) → Language.ring.Term (Fin (k + 1) ⊕ Fin n)
  | .var (.inl i) => .var (.inl (Fin.last k)) * .var (.inl i.castSucc)
  | .var (.inr j) => .var (.inr j)
  | .func f ts => match f with
      | .zero => 0
      | .one => .var (.inl (Fin.last k))
      | .add => stalkRelativizeTerm (ts 0) + stalkRelativizeTerm (ts 1)
      | .mul => stalkRelativizeTerm (ts 0) * stalkRelativizeTerm (ts 1)
      | .neg => -(stalkRelativizeTerm (ts 0))

/-- Relativize a bounded ring formula in `Fin k` free variables to the corner ring `eR`, where the
extra free variable `Fin.last k` stands for the idempotent `e`. -/
def stalkRelativizeBoundedFormula {k : ℕ} :
    ∀ {n : ℕ}, Language.ring.BoundedFormula (Fin k) n →
      Language.ring.BoundedFormula (Fin (k + 1)) n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (stalkRelativizeTerm t₁).bdEqual (stalkRelativizeTerm t₂)
  | _, .rel r _ => r.elim
  | _, .imp φ₁ φ₂ => (stalkRelativizeBoundedFormula φ₁).imp (stalkRelativizeBoundedFormula φ₂)
  | n, .all φ =>
      ∀' (((.var (.inl (Fin.last k)) * .var (.inr (Fin.last n))) =' .var (.inr (Fin.last n))) ⟹
        stalkRelativizeBoundedFormula φ)

/-- Relativization of a `k`-ary ring formula to the stalk `Stalk R e` parameterized by the extra
free variable `Fin.last k`. -/
def stalkRelativizeFormula {k : ℕ} (θ : Language.ring.Formula (Fin k)) :
    Language.ring.Formula (Fin (k + 1)) :=
  stalkRelativizeBoundedFormula θ

private def allMany {L : Language} {α : Type*} : ∀ {m : ℕ}, L.BoundedFormula α m → L.Formula α
  | 0, ψ => ψ
  | _ + 1, ψ => allMany (∀' ψ)

private def exManyLocal {L : Language} {α : Type*} : ∀ {m : ℕ}, L.BoundedFormula α m → L.Formula α
  | 0, ψ => ψ
  | _ + 1, ψ => exManyLocal (∃' ψ)

private def closeForall {k : ℕ} (φ : Language.ring.Formula (Fin k)) : Language.ring.Sentence :=
  allMany (BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) φ)

/-- First-order ring formula in `Fin (k + 1)` expressing that the last variable is the Boolean
truth value of `θ` on the first `k` variables. -/
def hasBoolValFormula {k : ℕ} (θ : Language.ring.Formula (Fin k)) :
    Language.ring.Formula (Fin (k + 1)) :=
  isIdemFormula (.var (.inl (Fin.last k))) ⊓
    ∀' (isAtomFormula (.var (.inr 0)) ⟹
      (BoundedFormula.relabel
          (Fin.lastCases (motive := fun _ ↦ Fin (k + 1) ⊕ Fin 1) (Sum.inr 0)
            (fun i ↦ Sum.inl i.castSucc)) (stalkRelativizeFormula θ) ⇔
        ((.var (.inr 0) * .var (.inl (Fin.last k))) =' .var (.inr 0))))

/-- First-order ring formula evaluating a Boolean algebra formula `ψ` on the Boolean truth values
of a tuple of ring formulas `ξs`. -/
def evalOnBoolVals {r m : ℕ} (ψ : Language.booleanAlgebra.Formula (Fin m))
    (ξs : Fin m → Language.ring.Formula (Fin r)) : Language.ring.Formula (Fin r) :=
  exManyLocal
    (finConjBounded (fun j : Fin m ↦
      BoundedFormula.relabel
        (Fin.lastCases (motive := fun _ ↦ Fin r ⊕ Fin m) (Sum.inr j) Sum.inl)
        (hasBoolValFormula (ξs j))) ⊓
      BoundedFormula.relabel (Sum.inr : Fin m → Fin r ⊕ Fin m) (translateBoolFormula ψ))

/-- First-order ring sentence expressing Axiom 1 (`IdemBool R` is atomic). -/
def axiom1Sentence : Language.ring.Sentence :=
  closeForall (k := 1)
    (isIdemFormula (.var (.inl 0)) ⟹ ∼((.var (.inl 0) : Language.ring.Term _) =' 0) ⟹
      ∃' (isAtomFormula (.var (.inr 0)) ⊓
        ((.var (.inr 0) * .var (.inl 0)) =' .var (.inr 0))))

/-- First-order ring sentence expressing Axiom 2 for a fixed ring formula `θ`. -/
def axiom2Sentence {k : ℕ} (θ : Language.ring.Formula (Fin k)) : Language.ring.Sentence :=
  closeForall
    (∃' (BoundedFormula.relabel
          (Fin.lastCases (motive := fun _ ↦ Fin k ⊕ Fin 1) (Sum.inr 0) Sum.inl)
          (hasBoolValFormula θ) ⊓
      ∀' (BoundedFormula.relabel
            (Fin.lastCases (motive := fun _ ↦ Fin k ⊕ Fin 2) (Sum.inr 1) Sum.inl)
            (hasBoolValFormula θ) ⟹
          ((.var (.inr 1) : Language.ring.Term (Fin k ⊕ Fin 2)) =' .var (.inr 0)))))

/-- First-order ring sentence expressing Axiom 3 for a fixed `(k + 1)`-ary ring formula `θ`. -/
def axiom3Sentence {k : ℕ} (θ : Language.ring.Formula (Fin (k + 1))) : Language.ring.Sentence :=
  closeForall (existsLastFormula (evalOnBoolVals
    (FirstOrder.BooleanAlgebra.leFormula (.var (.inl 0)) (.var (.inl 1)))
    ![(existsLastFormula θ).relabel Fin.castSucc, θ]))

/-- First-order ring sentence expressing Axiom 4 for a fixed `k`-ary ring formula `θ`. -/
def axiom4Sentence {k : ℕ} (θ : Language.ring.Formula (Fin k)) : Language.ring.Sentence :=
  closeForall (θ ⇔ evalOnBoolVals
    ((.var (.inl 0) : Language.booleanAlgebra.Term (Fin 1 ⊕ Fin 0)).bdEqual
      FirstOrder.BooleanAlgebra.topTerm)
    (fun _ ↦ θ))

/-- First-order ring sentence expressing that `θs` is a partition sequence on the ring. -/
def isPartitionSentence {k m : ℕ} (θs : Fin m → Language.ring.Formula (Fin k)) :
    Language.ring.Sentence :=
  closeForall (evalOnBoolVals (partFormula m) θs)

/-- First-order ring sentence expressing Axiom 5 for a Boolean formula `φ` and tuple `θs`. -/
def axiom5Sentence {k m : ℕ} (φ : Language.booleanAlgebra.Formula (Fin m))
    (θs : Fin m → Language.ring.Formula (Fin (k + 1))) : Language.ring.Sentence :=
  isPartitionSentence θs ⟹
    closeForall
      (existsLastFormula (evalOnBoolVals (starFormula φ) θs) ⇔
        evalOnBoolVals (starFormula φ) (fun j ↦ existsLastFormula (θs j)))

private theorem realize_allMany {L : Language} {M : Type*} [L.Structure M] {α : Type*} :
    ∀ {m : ℕ} (ψ : L.BoundedFormula α m) (v : α → M),
      (allMany ψ).Realize v ↔ ∀ ws : Fin m → M, ψ.Realize v ws
  | 0, _, _ => by simp only [allMany, Formula.Realize]; exact
      ⟨fun h ws ↦ by rwa [Subsingleton.elim ws default], fun h ↦ h default⟩
  | m + 1, ψ, v => by
      simp only [allMany, realize_allMany (m := m), BoundedFormula.realize_all]
      exact ⟨fun h ws ↦ by
          have := h (Fin.init ws) (ws (Fin.last m))
          rwa [Fin.snoc_init_self] at this,
        fun h ws w ↦ h (Fin.snoc ws w)⟩

private theorem realize_exManyLocal {L : Language} {M : Type*} [L.Structure M] {α : Type*} :
    ∀ {m : ℕ} (ψ : L.BoundedFormula α m) (v : α → M),
      (exManyLocal ψ).Realize v ↔ ∃ ws : Fin m → M, ψ.Realize v ws
  | 0, _, _ => by simp only [exManyLocal, Formula.Realize]; exact
      ⟨fun h ↦ ⟨default, h⟩, fun ⟨ws, h⟩ ↦ by rwa [Subsingleton.elim default ws]⟩
  | m + 1, ψ, v => by
      simp only [exManyLocal, realize_exManyLocal (m := m), BoundedFormula.realize_ex]
      exact ⟨fun ⟨ws, w, h⟩ ↦ ⟨Fin.snoc ws w, h⟩,
        fun ⟨ws, h⟩ ↦ ⟨Fin.init ws, ws (Fin.last m), by rwa [Fin.snoc_init_self]⟩⟩

private theorem realize_relabel_lastCases {M : Type*} [Language.ring.Structure M]
    {k m : ℕ} (φ : Language.ring.Formula (Fin (k + 1))) (j : Fin m)
    (f : Fin k → M) (ws : Fin m → M) :
    (BoundedFormula.relabel
      (Fin.lastCases (motive := fun _ ↦ Fin k ⊕ Fin m) (Sum.inr j) Sum.inl) φ).Realize f ws ↔
      φ.Realize (Fin.snoc f (ws j)) := by
  rw [BoundedFormula.realize_relabel,
    show (Sum.elim f (ws ∘ Fin.castAdd 0) ∘
      Fin.lastCases (motive := fun _ ↦ Fin k ⊕ Fin m) (Sum.inr j) Sum.inl) =
      Fin.snoc f (ws j) from funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i,
    Subsingleton.elim (ws ∘ (Fin.natAdd m : Fin 0 → Fin m)) default]; rfl

private theorem snoc_default_zero {R : Type*} (x : R) :
    Fin.snoc (α := fun _ ↦ R) (default : Fin 0 → R) x 0 = x := by
  simpa using Fin.snoc_last (α := fun _ ↦ R) x (default : Fin 0 → R)

section FirstOrderDefinability

variable {R : Type*} [CommRing R]

/-- Realization of `stalkRelativizeTerm` in `R` agrees with coercion from `CornerStalk R e`. -/
theorem realize_stalkRelativizeTerm {k n : ℕ}
    (t : Language.ring.Term (Fin k ⊕ Fin n)) (e : IdemBool R)
    (f : Fin k → R) (xs : Fin n → CornerStalk R e) :
    (stalkRelativizeTerm t).realize (Sum.elim (Fin.snoc f (e : R)) (fun j ↦ (xs j).1)) =
      (t.realize (Sum.elim (fun i ↦ ⟨(e : R) * f i, mul_mem_cornerStalk e (f i)⟩) xs)).1 := by
  induction t with
  | var x => cases x with
    | inl i =>
        simp [stalkRelativizeTerm, FirstOrder.Ring.realize_mul, Fin.snoc_last, Fin.snoc_castSucc]
        rfl
    | inr _ => rfl
  | func fn ts ih =>
      rw [Term.realize_func]
      let v : Fin k ⊕ Fin n → CornerStalk R e :=
        Sum.elim (fun i ↦ ⟨(e : R) * f i, mul_mem_cornerStalk e (f i)⟩) xs
      cases fn with
      | zero =>
          simp only [stalkRelativizeTerm, FirstOrder.Ring.realize_zero]
          have h0 : Language.Structure.funMap (M := CornerStalk R e) FirstOrder.Ring.zeroFunc
              (fun i ↦ (ts i).realize v) = (0 : CornerStalk R e) :=
            FirstOrder.Ring.CompatibleRing.funMap_zero (R := CornerStalk R e) _
          exact ((congrArg Subtype.val h0).trans IsIdempotentElem.Corner.val_zero).symm
      | one =>
          simp only [stalkRelativizeTerm, Term.realize_var, Sum.elim_inl, Fin.snoc_last]
          have h1 : Language.Structure.funMap (M := CornerStalk R e) FirstOrder.Ring.oneFunc
              (fun i ↦ (ts i).realize v) = (1 : CornerStalk R e) :=
            FirstOrder.Ring.CompatibleRing.funMap_one (R := CornerStalk R e) _
          exact ((congrArg Subtype.val h1).trans IsIdempotentElem.Corner.val_one).symm
      | add =>
          simp only [stalkRelativizeTerm, FirstOrder.Ring.realize_add, ih 0, ih 1]
          have ha : Language.Structure.funMap (M := CornerStalk R e) FirstOrder.Ring.addFunc
              (fun i ↦ (ts i).realize v) = (ts 0).realize v + (ts 1).realize v :=
            FirstOrder.Ring.CompatibleRing.funMap_add (R := CornerStalk R e) _
          exact ((congrArg Subtype.val ha).trans (IsIdempotentElem.Corner.val_add _ _)).symm
      | mul =>
          simp only [stalkRelativizeTerm, FirstOrder.Ring.realize_mul, ih 0, ih 1]
          have hm : Language.Structure.funMap (M := CornerStalk R e) FirstOrder.Ring.mulFunc
              (fun i ↦ (ts i).realize v) = (ts 0).realize v * (ts 1).realize v :=
            FirstOrder.Ring.CompatibleRing.funMap_mul (R := CornerStalk R e) _
          exact ((congrArg Subtype.val hm).trans (IsIdempotentElem.Corner.val_mul _ _)).symm
      | neg =>
          simp only [stalkRelativizeTerm, FirstOrder.Ring.realize_neg, ih 0]
          have hn : Language.Structure.funMap (M := CornerStalk R e) FirstOrder.Ring.negFunc
              (fun i ↦ (ts i).realize v) = -((ts 0).realize v) :=
            FirstOrder.Ring.CompatibleRing.funMap_neg (R := CornerStalk R e) _
          exact ((congrArg Subtype.val hn).trans (IsIdempotentElem.Corner.val_neg _)).symm

/-- Realization of `stalkRelativizeBoundedFormula` in `R` agrees with `CornerStalk R e`. -/
theorem realize_stalkRelativizeBoundedFormula {k : ℕ} :
    ∀ {n : ℕ} (φ : Language.ring.BoundedFormula (Fin k) n) (e : IdemBool R)
      (f : Fin k → R) (xs : Fin n → CornerStalk R e),
      (stalkRelativizeBoundedFormula φ).Realize (Fin.snoc f (e : R)) (fun j ↦ (xs j).1) ↔
        φ.Realize (fun i ↦ ⟨(e : R) * f i, mul_mem_cornerStalk e (f i)⟩) xs
  | _, .falsum, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, e, f, xs => by
      simp only [stalkRelativizeBoundedFormula, BoundedFormula.realize_bdEqual,
        realize_stalkRelativizeTerm]; exact Subtype.ext_iff.symm
  | _, .rel r _, _, _, _ => r.elim
  | _, .imp φ₁ φ₂, e, f, xs =>
      imp_congr (realize_stalkRelativizeBoundedFormula φ₁ e f xs)
        (realize_stalkRelativizeBoundedFormula φ₂ e f xs)
  | n, .all φ, e, f, xs => by
      simp only [stalkRelativizeBoundedFormula, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_mul,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
      have hsnoc : ∀ y : CornerStalk R e, Fin.snoc (fun j ↦ (xs j).1) y.1 =
          fun j ↦ (Fin.snoc (α := fun _ ↦ CornerStalk R e) xs y j).1 := fun y ↦ funext fun j ↦
        Fin.lastCases (by rw [Fin.snoc_last, Fin.snoc_last]) (fun _ ↦ by simp) j
      refine ⟨fun h y ↦ ?_, fun h r hr ↦ ?_⟩
      · have h' := h y.1 (by rw [mul_comm]; exact IsIdempotentElem.corner_val_mul _ y)
        rw [hsnoc y] at h'
        exact (realize_stalkRelativizeBoundedFormula φ e f (Fin.snoc xs y)).mp h'
      · let y : CornerStalk R e := ⟨r, hr ▸ mul_mem_cornerStalk e r⟩
        rw [show r = y.1 from rfl, hsnoc y]
        exact (realize_stalkRelativizeBoundedFormula φ e f (Fin.snoc xs y)).mpr (h y)

/-- Evaluating `stalkRelativizeFormula θ` at `(f, e)` in `R` is equivalent to evaluating `θ` on
`stalkTuple f e` in `Stalk R e`. -/
theorem realize_stalkRelativizeFormula {k : ℕ}
    (θ : Language.ring.Formula (Fin k)) (e : IdemBool R) (f : Fin k → R) :
    (stalkRelativizeFormula θ).Realize (Fin.snoc f (e : R)) ↔
      θ.Realize (stalkTuple f e) := by
  have h0 := realize_stalkRelativizeBoundedFormula θ e f default
  rw [Subsingleton.elim (fun j : Fin 0 ↦ ((default : Fin 0 → CornerStalk R e) j).1) default] at h0
  change (stalkRelativizeBoundedFormula θ).Realize (Fin.snoc f (e : R)) default ↔ _
  rw [h0]
  let σ := FirstOrder.Ring.languageEquivEquivRingEquiv.symm (cornerStalkEquivStalk e)
  have hmap := FirstOrder.Language.StrongHomClass.realize_formula σ θ
    (v := fun i ↦ ⟨(e : R) * f i, mul_mem_cornerStalk e (f i)⟩)
  rw [show σ ∘ (fun i ↦ (⟨(e : R) * f i, mul_mem_cornerStalk e (f i)⟩ : CornerStalk R e)) =
      stalkTuple f e from funext fun i ↦ by
        simp only [stalkTuple_apply]; exact cornerStalkEquivStalk_mk_mul e (f i) _] at hmap
  exact hmap.symm

private theorem realize_closeForall {k : ℕ} (φ : Language.ring.Formula (Fin k)) :
    (closeForall φ).Realize R ↔ ∀ f : Fin k → R, φ.Realize f := by
  change (allMany (BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) φ)).Realize
    (default : Empty → R) ↔ _
  rw [realize_allMany]; refine forall_congr' fun f ↦ ?_
  have hcast : (f ∘ Fin.castAdd 0) = f := funext fun _ ↦ rfl
  simp only [BoundedFormula.realize_relabel, Sum.elim_comp_inr, hcast,
    Subsingleton.elim (f ∘ (Fin.natAdd k : Fin 0 → Fin k)) default]; rfl

/-- Realization of `hasBoolValFormula θ` at `(f, b)` characterizes `HasBooleanValue R θ f b`. -/
theorem realize_hasBoolValFormula {k : ℕ}
    (θ : Language.ring.Formula (Fin k)) (f : Fin k → R) (b : R) :
    (hasBoolValFormula θ).Realize (Fin.snoc f b) ↔
      ∃ hb : b ∈ IdemBool R, HasBooleanValue R θ f ⟨b, hb⟩ := by
  simp only [hasBoolValFormula, Formula.Realize, BoundedFormula.realize_inf,
    realize_isIdemFormula, Term.realize_var, Sum.elim_inl, Fin.snoc_last,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
    BoundedFormula.realize_relabel, BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_mul,
    realize_isAtomFormula, Sum.elim_inr]
  have harg : ∀ e : R, (Sum.elim (Fin.snoc f b) (Fin.snoc default e ∘ Fin.castAdd 0) ∘
      Fin.lastCases (motive := fun _ ↦ Fin (k + 1) ⊕ Fin 1) (Sum.inr 0)
        (fun i ↦ Sum.inl i.castSucc)) = Fin.snoc f e := fun e ↦ funext fun i ↦
    Fin.lastCases (by simp [snoc_default_zero]) (fun _ ↦ by simp) i
  have hnat : ∀ e : R, (Fin.snoc (default : Fin 0 → R) e ∘ (Fin.natAdd 1 : Fin 0 → Fin 1)) =
      default := fun _ ↦ Subsingleton.elim _ _
  simp only [harg, hnat, snoc_default_zero]
  refine ⟨fun ⟨hidem, hall⟩ ↦ ⟨mem_idemBool_iff.mpr hidem, fun e ↦ ?_⟩,
    fun ⟨hb, hbv⟩ ↦ ⟨mem_idemBool_iff.mp hb, fun r ⟨hr, hatom⟩ ↦ ?_⟩⟩
  · rw [← realize_stalkRelativizeFormula θ e.1 f]
    exact (hall (e.1 : R) ⟨e.1.2, e.2⟩).trans
      (TauCeti.centralIdempotents_le_iff e.1 ⟨b, mem_idemBool_iff.mpr hidem⟩).symm
  · let e : AtomIdem R := ⟨⟨r, hr⟩, hatom⟩
    exact (realize_stalkRelativizeFormula θ e.1 f).trans
      ((hbv e).trans (TauCeti.centralIdempotents_le_iff e.1 ⟨b, hb⟩))

/-- Under Axiom 2, `evalOnBoolVals ψ ξs` realizes `ψ` applied to the Boolean values of `ξs`. -/
theorem realize_evalOnBoolVals (h2 : HasAxiom2 R) {r m : ℕ}
    (ψ : Language.booleanAlgebra.Formula (Fin m))
    (ξs : Fin m → Language.ring.Formula (Fin r)) (f : Fin r → R) :
    (evalOnBoolVals ψ ξs).Realize f ↔ ψ.Realize (fun j ↦ boolVal h2 (ξs j) f) := by
  rw [evalOnBoolVals, realize_exManyLocal]; simp only [BoundedFormula.realize_inf]
  have hcast : ∀ ws : Fin m → R, (ws ∘ Fin.castAdd 0) = ws := fun _ ↦ funext fun _ ↦ rfl
  have hnat : ∀ ws : Fin m → R, (ws ∘ (Fin.natAdd m : Fin 0 → Fin m)) = default := fun _ ↦
    Subsingleton.elim _ _
  constructor
  · rintro ⟨ws, hconj, hψ⟩; rw [realize_finConjBounded] at hconj
    have hws : ws = fun j ↦ (boolVal h2 (ξs j) f : R) := funext fun j ↦ by
      rcases (realize_hasBoolValFormula (ξs j) f (ws j)).mp
        ((realize_relabel_lastCases (hasBoolValFormula (ξs j)) j f ws).mp (hconj j)) with ⟨_, hbv⟩
      exact congrArg Subtype.val (boolVal_eq_of_hasBooleanValue h2 hbv).symm
    rw [BoundedFormula.realize_relabel, Sum.elim_comp_inr, hcast, hnat, hws] at hψ
    exact (realize_translateBoolFormula₀ ψ (fun j ↦ boolVal h2 (ξs j) f)).mp hψ
  · intro hψ; refine ⟨fun j ↦ (boolVal h2 (ξs j) f : R), ?_, ?_⟩
    · rw [realize_finConjBounded]; intro j; rw [realize_relabel_lastCases]
      exact (realize_hasBoolValFormula (ξs j) f _).mpr ⟨_, boolVal_spec h2 (ξs j) f⟩
    · rw [BoundedFormula.realize_relabel, Sum.elim_comp_inr, hcast, hnat]
      exact (realize_translateBoolFormula₀ ψ (fun j ↦ boolVal h2 (ξs j) f)).mpr hψ

/-- `axiom1Sentence` holds in a commutative ring `R` if and only if `HasAxiom1 R`. -/
theorem realize_axiom1Sentence : axiom1Sentence.Realize R ↔ HasAxiom1 R := by
  rw [axiom1Sentence, realize_closeForall, hasAxiom1_iff]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    realize_isIdemFormula, realize_isAtomFormula, FirstOrder.Ring.realize_mul,
    FirstOrder.Ring.realize_zero, Term.realize_var, Sum.elim_inl, Sum.elim_inr, snoc_default_zero]
  refine ⟨fun h ↦ ⟨fun b ↦ ?_⟩, fun h f hidem hne ↦ ?_⟩
  · by_cases hb : b = ⊥
    · exact Or.inl hb
    · right
      have hne : (b : R) ≠ 0 := fun heq ↦
        hb (Subtype.ext (by simpa [TauCeti.coe_centralIdempotents_bot] using heq))
      rcases h (fun _ ↦ (b : R)) (isIdempotentElem_coe b) hne with ⟨a, ⟨ha, hatom⟩, hmul⟩
      exact ⟨⟨a, ha⟩, hatom, (TauCeti.centralIdempotents_le_iff ⟨a, ha⟩ b).mpr hmul⟩
  · let b : IdemBool R := mkIdem (f 0) hidem
    have hb : b ≠ ⊥ := fun hbot ↦ hne (by
      simpa [b, coe_mkIdem, TauCeti.coe_centralIdempotents_bot] using congrArg Subtype.val hbot)
    rcases (h.eq_bot_or_exists_atom_le b).resolve_left hb with ⟨a, hatom, hle⟩
    exact ⟨(a : R), ⟨a.2, hatom⟩,
      by simpa [b, coe_mkIdem] using (TauCeti.centralIdempotents_le_iff a b).mp hle⟩

/-- `axiom2Sentence θ` expresses existence and uniqueness of Boolean values for `θ`. -/
theorem realize_axiom2Sentence {k : ℕ} (θ : Language.ring.Formula (Fin k)) :
    (axiom2Sentence θ).Realize R ↔
      ∀ f : Fin k → R, ∃! b : IdemBool R, HasBooleanValue R θ f b := by
  rw [axiom2Sentence, realize_closeForall]; refine forall_congr' fun f ↦ ?_
  simp only [Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_relabel_lastCases,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
  have h1 : ∀ b b' : R, Fin.snoc (α := fun _ ↦ R)
      (Fin.snoc (α := fun _ ↦ R) (default : Fin 0 → R) b) b' 1 = b' := fun b b' ↦ by
    simpa using Fin.snoc_last (α := fun _ ↦ R) b' (Fin.snoc (default : Fin 0 → R) b)
  have h2 : ∀ b b' : R, Fin.snoc (α := fun _ ↦ R)
      (Fin.snoc (α := fun _ ↦ R) (default : Fin 0 → R) b) b' 0 = b := fun _ _ ↦ by
    simp [snoc_default_zero]
  simp only [snoc_default_zero, h1, h2]
  refine ⟨fun ⟨b, hb, huniq⟩ ↦ ?_, fun ⟨b, hb, huniq⟩ ↦ ?_⟩
  · rcases (realize_hasBoolValFormula θ f b).mp hb with ⟨hbmem, hbv⟩
    exact ⟨⟨b, hbmem⟩, hbv, fun b' hb' ↦
      Subtype.ext (huniq (b' : R) ((realize_hasBoolValFormula θ f (b' : R)).mpr ⟨b'.2, hb'⟩))⟩
  · refine ⟨(b : R), (realize_hasBoolValFormula θ f (b : R)).mpr ⟨b.2, hb⟩, fun b' hb' ↦ ?_⟩
    rcases (realize_hasBoolValFormula θ f b').mp hb' with ⟨hb'mem, hb'v⟩
    exact congrArg Subtype.val (huniq ⟨b', hb'mem⟩ hb'v)

/-- Under Axiom 2, `axiom3Sentence θ` expresses Axiom 3 for `θ`. -/
theorem realize_axiom3Sentence (h2 : HasAxiom2 R) {k : ℕ}
    (θ : Language.ring.Formula (Fin (k + 1))) :
    (axiom3Sentence θ).Realize R ↔
      ∀ f : Fin k → R,
        ∃ g : R, boolVal h2 (existsLastFormula θ) f ≤ boolVal h2 θ (Fin.snoc f g) := by
  rw [axiom3Sentence, realize_closeForall]; refine forall_congr' fun f ↦ ?_
  rw [realize_existsLastFormula]; refine exists_congr fun g ↦ ?_
  rw [realize_evalOnBoolVals h2]
  simp only [Formula.Realize, FirstOrder.BooleanAlgebra.realize_leFormula, Term.realize_var,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [boolVal_eq_of_hasBooleanValue h2 (b := boolVal h2 (existsLastFormula θ) f) fun e ↦ by
    rw [Formula.realize_relabel,
      show stalkTuple (Fin.snoc f g) e.1 ∘ Fin.castSucc = stalkTuple f e.1 from funext fun _ ↦
        by simp]
    exact boolVal_spec h2 (existsLastFormula θ) f e]

/-- Under Axiom 2, `axiom4Sentence θ` expresses Axiom 4 for `θ`. -/
theorem realize_axiom4Sentence (h2 : HasAxiom2 R) {k : ℕ} (θ : Language.ring.Formula (Fin k)) :
    (axiom4Sentence θ).Realize R ↔ ∀ f : Fin k → R, θ.Realize f ↔ boolVal h2 θ f = ⊤ := by
  rw [axiom4Sentence, realize_closeForall]; refine forall_congr' fun f ↦ ?_
  rw [Formula.Realize, BoundedFormula.realize_iff]; refine iff_congr Iff.rfl ?_
  change (evalOnBoolVals _ (fun _ ↦ θ)).Realize f ↔ _
  rw [realize_evalOnBoolVals h2]; simp [Formula.Realize]

/-- Under Axiom 2, `isPartitionSentence θs` holds in `R` iff `IsPartitionOnRing h2 θs`. -/
theorem realize_isPartitionSentence (h2 : HasAxiom2 R) {k m : ℕ}
    (θs : Fin m → Language.ring.Formula (Fin k)) :
    (isPartitionSentence θs).Realize R ↔ IsPartitionOnRing h2 θs := by
  rw [isPartitionSentence, realize_closeForall, isPartitionOnRing_iff]
  exact forall_congr' fun f ↦ (realize_evalOnBoolVals h2 _ _ _).trans (realize_partFormula _)

/-- Under Axiom 2, `axiom5Sentence φ θs` expresses the corresponding instance of Axiom 5. -/
theorem realize_axiom5Sentence (h2 : HasAxiom2 R) {k m : ℕ}
    (φ : Language.booleanAlgebra.Formula (Fin m))
    (θs : Fin m → Language.ring.Formula (Fin (k + 1))) :
    (axiom5Sentence φ θs).Realize R ↔
      (IsPartitionOnRing h2 θs →
        ∀ f : Fin k → R,
          (∃ g : R, (starFormula φ).Realize (fun j ↦ boolVal h2 (θs j) (Fin.snoc f g))) ↔
            (starFormula φ).Realize (fun j ↦ boolVal h2 (existsLastFormula (θs j)) f)) := by
  rw [axiom5Sentence]
  change (isPartitionSentence θs).Realize R → (closeForall _).Realize R ↔ _
  rw [realize_isPartitionSentence h2, realize_closeForall]
  refine imp_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  rw [Formula.Realize, BoundedFormula.realize_iff]
  have hL : (existsLastFormula (evalOnBoolVals (starFormula φ) θs)).Realize f ↔
      ∃ g : R, (starFormula φ).Realize (fun j ↦ boolVal h2 (θs j) (Fin.snoc f g)) := by
    rw [realize_existsLastFormula]; exact exists_congr fun g ↦ realize_evalOnBoolVals h2 _ _ _
  exact iff_congr hL (realize_evalOnBoolVals h2 _ _ _)

end FirstOrderDefinability

/-- Satisfaction of the five Feferman–Vaught axioms is invariant under elementary equivalence in
the language of rings. -/
theorem satisfiesFefermanVaughtAxioms_of_elementarilyEquivalent {R S : Type*}
    [CommRing R] [CommRing S] (hEq : Language.ring.ElementarilyEquivalent R S)
    (hR : SatisfiesFefermanVaughtAxioms R) : SatisfiesFefermanVaughtAxioms S := by
  have tr : ∀ φ : Language.ring.Sentence, φ.Realize R → φ.Realize S :=
    fun φ h ↦ (hEq.realize_sentence φ).mp h
  have h1S : HasAxiom1 S := realize_axiom1Sentence.mp (tr _ (realize_axiom1Sentence.mpr hR.axiom1))
  have h2S : HasAxiom2 S := fun k θ ↦
    (realize_axiom2Sentence θ).mp (tr _ ((realize_axiom2Sentence θ).mpr (hR.axiom2 k θ)))
  exact ⟨h1S, h2S,
    fun k θ ↦ (realize_axiom3Sentence h2S θ).mp
      (tr _ ((realize_axiom3Sentence hR.axiom2 θ).mpr (hR.axiom3 k θ))),
    fun k θ hθ ↦ (realize_axiom4Sentence h2S θ).mp
      (tr _ ((realize_axiom4Sentence hR.axiom2 θ).mpr (hR.axiom4 k θ hθ))),
    fun k m φ θs ↦ (realize_axiom5Sentence h2S φ θs).mp
      (tr _ ((realize_axiom5Sentence hR.axiom2 φ θs).mpr (hR.axiom5 k m φ θs)))⟩

end Papers.arxiv_2307_10465
