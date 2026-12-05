module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Variations of
   rigidity", arXiv:2307.13228, https://arxiv.org/abs/2307.13228v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13228/README.md.
-/

public import Papers.arxiv_2307_13228.IndexOfRigidity
public import PaperLib.ModelTheory.Fraisse.RamseyTransfer
public import Mathlib.ModelTheory.Graph

/-!
# Variations of Rigidity: Disjoint Unions of Structures

Countable and binary disjoint unions of relational languages, structures, and theories, product
decomposition of automorphism groups, Feferman-Vaught formula decomposition for binary disjoint
unions, definable/algebraic closures, semantic/syntactic rigidity, complete `1`-types, `∃`- and
`∀`-rigidity degrees (with counterexamples), unary-predicate `deg4` tetrads, and relative rigidity
indexes, formalizing Section 4 (`main.tex:794-960`) of S. V. Sudoplatov, *Variations of rigidity*,
`arXiv:2307.13228v1`, under standard Lean axioms.

## Formalization Notes
- Theorem 4.1, Item 3 (`main.tex:834-843`): when `d₂ = 0 < d₁`, unguarded `max (|M₁|+d₂) (|M₂|+d₁)`
  overcounts for `|M₁| > |M₂| + d₁` (`th_dis_item3_finite_counterexample`,
  `th_dis_item3_infinite_counterexample`), and unguarded `∨` in finiteness fails on `ℤ ⊕ Fin 2`
  (`th_dis_item3_or_finiteness_counterexample`); guarded `c₁, c₂` give `th_dis_forallQ_eq`.
-/

public section
namespace Papers.arxiv_2307_13228
open Set FirstOrder FirstOrder.Language Cardinal
open scoped PaperLib.FirstOrder.Language.AutGroup

/-! ### 1. Countable and Binary Disjoint Unions of Languages, Structures, and Theories -/
section DisjointUnionDefs
universe u v u₁ v₁ u₂ v₂ w w₁ w₂
/-- Countable disjoint union language for `L : ℕ → Language.{u, v}`, adding unary domain predicates
`P_n` (`.inr n`) to the disjoint union of the relation symbols of `L n`. -/
@[expose] def omegaDisjointUnionLang (L : ℕ → Language.{u, v}) : Language.{0, v} where
  Functions _ := Empty
  Relations | 1 => (Σ n : ℕ, (L n).Relations 1) ⊕ ℕ | k => Σ n : ℕ, (L n).Relations k
instance instIsRelationalOmegaDisjointUnionLang (L : ℕ → Language.{u, v}) :
    (omegaDisjointUnionLang L).IsRelational := fun _ ↦ inferInstanceAs (IsEmpty Empty)
/-- Embedding of an arity-`k` relation symbol of `L n` into `omegaDisjointUnionLang L`. -/
@[expose] def omegaInRel {L : ℕ → Language.{u, v}} (n : ℕ) :
    ∀ {k : ℕ}, (L n).Relations k → (omegaDisjointUnionLang L).Relations k
  | 1, R => .inl ⟨n, R⟩ | 0, R => ⟨n, R⟩ | _ + 2, R => ⟨n, R⟩
/-- The `n`-th unary domain predicate symbol of `omegaDisjointUnionLang L`. -/
@[expose] def omegaDomPred (L : ℕ → Language.{u, v}) (n : ℕ) :
    (omegaDisjointUnionLang L).Relations 1 := .inr n
/-- Countable disjoint union structure on `Σ n : ℕ, M n` over `omegaDisjointUnionLang L`. -/
instance omegaDisjointUnionStructure {L : ℕ → Language.{u, v}} (M : ℕ → Type w)
    [∀ n, (L n).Structure (M n)] : (omegaDisjointUnionLang L).Structure (Σ n : ℕ, M n) where
  funMap fn := Empty.elim fn
  RelMap {k} r u := match k, r with
    | 1, .inl ⟨n, R⟩ => ∃ uₙ : Fin 1 → M n, u = Sigma.mk n ∘ uₙ ∧ Structure.RelMap R uₙ
    | 1, .inr n => (u 0).1 = n
    | 0, ⟨n, R⟩ => ∃ uₙ : Fin 0 → M n, u = Sigma.mk n ∘ uₙ ∧ Structure.RelMap R uₙ
    | _ + 2, ⟨n, R⟩ => ∃ uₙ : Fin _ → M n, u = Sigma.mk n ∘ uₙ ∧ Structure.RelMap R uₙ
@[simp] theorem omegaDisjointUnionStructure_relMap_domPred {L : ℕ → Language.{u, v}}
    {M : ℕ → Type w} [∀ n, (L n).Structure (M n)] (n : ℕ) (u : Fin 1 → Σ m : ℕ, M m) :
    Structure.RelMap (L := omegaDisjointUnionLang L) (omegaDomPred L n) u ↔ (u 0).1 = n := Iff.rfl
@[simp] theorem omegaDisjointUnionStructure_relMap_omegaInRel {L : ℕ → Language.{u, v}}
    {M : ℕ → Type w} [∀ n, (L n).Structure (M n)] {k : ℕ} (n : ℕ) (R : (L n).Relations k)
    (u : Fin k → Σ m : ℕ, M m) :
    Structure.RelMap (L := omegaDisjointUnionLang L) (omegaInRel n R) u ↔
      ∃ uₙ : Fin k → M n, u = Sigma.mk n ∘ uₙ ∧ Structure.RelMap R uₙ := by
  rcases k with _ | _ | k <;> rfl
theorem omegaDisjointUnionStructure_relMap_sigmaMk {L : ℕ → Language.{u, v}}
    {M : ℕ → Type w} [∀ n, (L n).Structure (M n)] {k : ℕ} (n : ℕ) (R : (L n).Relations k)
    (uₙ : Fin k → M n) :
    Structure.RelMap (L := omegaDisjointUnionLang L) (omegaInRel n R) (Sigma.mk n ∘ uₙ) ↔
      Structure.RelMap R uₙ := by
  rw [omegaDisjointUnionStructure_relMap_omegaInRel]
  exact ⟨fun ⟨v, hv, hr⟩ ↦
    (funext fun i ↦ eq_of_heq (Sigma.mk.inj_iff.mp (congr_fun hv i)).2 : uₙ = v) ▸ hr,
    fun hr ↦ ⟨uₙ, rfl, hr⟩⟩
/-- Countable disjoint union of theories `T n` via models `M n ⊨ T n` on `Σ n : ℕ, M n`. -/
def omegaDisjointUnionTheory {L : ℕ → Language.{u, v}} (T : ∀ n, (L n).Theory)
    (M : ∀ n, Theory.ModelType.{u, v, w} (T n)) : (omegaDisjointUnionLang L).Theory :=
  (omegaDisjointUnionLang L).completeTheory (Σ n : ℕ, M n)
theorem omegaDisjointUnionTheory_def {L : ℕ → Language.{u, v}} (T : ∀ n, (L n).Theory)
    (M : ∀ n, Theory.ModelType.{u, v, w} (T n)) :
    omegaDisjointUnionTheory T M =
      (omegaDisjointUnionLang L).completeTheory (Σ n : ℕ, M n) := by rfl
@[simp] theorem mem_omegaDisjointUnionTheory_iff {L : ℕ → Language.{u, v}}
    {T : ∀ n, (L n).Theory} {M : ∀ n, Theory.ModelType.{u, v, w} (T n)}
    {φ : (omegaDisjointUnionLang L).Sentence} :
    φ ∈ omegaDisjointUnionTheory T M ↔ (Σ n : ℕ, M n) ⊨ φ := mem_completeTheory
theorem isComplete_omegaDisjointUnionTheory {L : ℕ → Language.{u, v}} (T : ∀ n, (L n).Theory)
    (M : ∀ n, Theory.ModelType.{u, v, w} (T n)) :
    (omegaDisjointUnionTheory T M).IsComplete := by
  have : Nonempty (Σ n : ℕ, M n) := ⟨⟨0, Classical.arbitrary (M 0)⟩⟩
  rw [omegaDisjointUnionTheory_def]
  exact completeTheory.isComplete (L := omegaDisjointUnionLang L) (M := Σ n : ℕ, M n)
/-- Binary disjoint union language for `L₁` and `L₂`, with unary domain predicates
`.inr (.inr false)` (`P₁`) and `.inr (.inr true)` (`P₂`). -/
@[expose] def binaryDisjointUnionLang (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) :
    Language.{0, max v₁ v₂} where
  Functions _ := Empty
  Relations | 1 => L₁.Relations 1 ⊕ L₂.Relations 1 ⊕ Bool | k => L₁.Relations k ⊕ L₂.Relations k
instance instIsRelationalBinaryDisjointUnionLang (L₁ : Language.{u₁, v₁})
    (L₂ : Language.{u₂, v₂}) : (binaryDisjointUnionLang L₁ L₂).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)
/-- Left-component relation symbol embedding into `binaryDisjointUnionLang L₁ L₂`. -/
@[expose] def inlRel {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} :
    ∀ {k : ℕ}, L₁.Relations k → (binaryDisjointUnionLang L₁ L₂).Relations k
  | 1, R₁ => .inl R₁ | 0, R₁ => .inl R₁ | _ + 2, R₁ => .inl R₁
/-- Right-component relation symbol embedding into `binaryDisjointUnionLang L₁ L₂`. -/
@[expose] def inrRel {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} :
    ∀ {k : ℕ}, L₂.Relations k → (binaryDisjointUnionLang L₁ L₂).Relations k
  | 1, R₂ => .inr (.inl R₂) | 0, R₂ => .inr R₂ | _ + 2, R₂ => .inr R₂
/-- Unary domain predicate symbol (`false` for `M₁`, `true` for `M₂`). -/
@[expose] def domPred (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) (b : Bool) :
    (binaryDisjointUnionLang L₁ L₂).Relations 1 := .inr (.inr b)
/-- Binary disjoint union structure on `M₁ ⊕ M₂` over `binaryDisjointUnionLang L₁ L₂`. -/
instance binaryDisjointUnionStructure {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (M₁ : Type w₁) (M₂ : Type w₂) [L₁.Structure M₁] [L₂.Structure M₂] :
    (binaryDisjointUnionLang L₁ L₂).Structure (M₁ ⊕ M₂) where
  funMap fn := Empty.elim fn
  RelMap {k} r u := match k, r with
    | 1, .inl R₁ => ∃ u₁ : Fin 1 → M₁, u = Sum.inl ∘ u₁ ∧ Structure.RelMap R₁ u₁
    | 1, .inr (.inl R₂) => ∃ u₂ : Fin 1 → M₂, u = Sum.inr ∘ u₂ ∧ Structure.RelMap R₂ u₂
    | 1, .inr (.inr false) => (u 0).isLeft = true
    | 1, .inr (.inr true) => (u 0).isRight = true
    | 0, .inl R₁ => ∃ u₁ : Fin 0 → M₁, u = Sum.inl ∘ u₁ ∧ Structure.RelMap R₁ u₁
    | 0, .inr R₂ => ∃ u₂ : Fin 0 → M₂, u = Sum.inr ∘ u₂ ∧ Structure.RelMap R₂ u₂
    | _ + 2, .inl R₁ => ∃ u₁ : Fin _ → M₁, u = Sum.inl ∘ u₁ ∧ Structure.RelMap R₁ u₁
    | _ + 2, .inr R₂ => ∃ u₂ : Fin _ → M₂, u = Sum.inr ∘ u₂ ∧ Structure.RelMap R₂ u₂
@[simp] theorem binaryDisjointUnionStructure_relMap_inlRel {L₁ : Language.{u₁, v₁}}
    {L₂ : Language.{u₂, v₂}} {M₁ : Type w₁} {M₂ : Type w₂} [L₁.Structure M₁] [L₂.Structure M₂]
    {k : ℕ} (R₁ : L₁.Relations k) (u : Fin k → M₁ ⊕ M₂) :
    Structure.RelMap (L := binaryDisjointUnionLang L₁ L₂) (inlRel R₁) u ↔
      ∃ u₁ : Fin k → M₁, u = Sum.inl ∘ u₁ ∧ Structure.RelMap R₁ u₁ := by
  rcases k with _ | _ | k <;> rfl
@[simp] theorem binaryDisjointUnionStructure_relMap_inrRel {L₁ : Language.{u₁, v₁}}
    {L₂ : Language.{u₂, v₂}} {M₁ : Type w₁} {M₂ : Type w₂} [L₁.Structure M₁] [L₂.Structure M₂]
    {k : ℕ} (R₂ : L₂.Relations k) (u : Fin k → M₁ ⊕ M₂) :
    Structure.RelMap (L := binaryDisjointUnionLang L₁ L₂) (inrRel R₂) u ↔
      ∃ u₂ : Fin k → M₂, u = Sum.inr ∘ u₂ ∧ Structure.RelMap R₂ u₂ := by
  rcases k with _ | _ | k <;> rfl
@[simp] theorem binaryDisjointUnionStructure_relMap_domPred_false {L₁ : Language.{u₁, v₁}}
    {L₂ : Language.{u₂, v₂}} {M₁ : Type w₁} {M₂ : Type w₂} [L₁.Structure M₁] [L₂.Structure M₂]
    (u : Fin 1 → M₁ ⊕ M₂) :
    Structure.RelMap (L := binaryDisjointUnionLang L₁ L₂) (domPred L₁ L₂ false) u ↔
      (u 0).isLeft = true := Iff.rfl
@[simp] theorem binaryDisjointUnionStructure_relMap_domPred_true {L₁ : Language.{u₁, v₁}}
    {L₂ : Language.{u₂, v₂}} {M₁ : Type w₁} {M₂ : Type w₂} [L₁.Structure M₁] [L₂.Structure M₂]
    (u : Fin 1 → M₁ ⊕ M₂) :
    Structure.RelMap (L := binaryDisjointUnionLang L₁ L₂) (domPred L₁ L₂ true) u ↔
      (u 0).isRight = true := Iff.rfl
private lemma relMap_inlRel_comp_inl {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {M₁ : Type w₁} (M₂ : Type w₂) [L₁.Structure M₁] [L₂.Structure M₂]
    {k : ℕ} (R₁ : L₁.Relations k) (u₁ : Fin k → M₁) :
    Structure.RelMap (L := binaryDisjointUnionLang L₁ L₂) (M := M₁ ⊕ M₂)
        (inlRel R₁) (Sum.inl ∘ u₁) ↔ Structure.RelMap R₁ u₁ := by
  rw [binaryDisjointUnionStructure_relMap_inlRel]
  exact ⟨fun ⟨v₁, hv, hr⟩ ↦ (funext fun i ↦ Sum.inl_injective (congr_fun hv i)) ▸ hr,
    fun hr ↦ ⟨u₁, rfl, hr⟩⟩
private lemma relMap_inrRel_comp_inr {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (M₁ : Type w₁) {M₂ : Type w₂} [L₁.Structure M₁] [L₂.Structure M₂]
    {k : ℕ} (R₂ : L₂.Relations k) (u₂ : Fin k → M₂) :
    Structure.RelMap (L := binaryDisjointUnionLang L₁ L₂) (M := M₁ ⊕ M₂)
        (inrRel R₂) (Sum.inr ∘ u₂) ↔ Structure.RelMap R₂ u₂ := by
  rw [binaryDisjointUnionStructure_relMap_inrRel]
  exact ⟨fun ⟨v₂, hv, hr⟩ ↦ (funext fun i ↦ Sum.inr_injective (congr_fun hv i)) ▸ hr,
    fun hr ↦ ⟨u₂, rfl, hr⟩⟩
end DisjointUnionDefs

/-! ### 2. Automorphisms, Formula Decomposition, Closures, and `1`-Types on `M₁ ⊕ M₂` -/

section AutAndDecomposition
universe u₁ v₁ u₂ v₂ w₁ w₂
variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {M₁ : Type w₁} {M₂ : Type w₂}

section Automorphisms
private def projLeft : ∀ z : M₁ ⊕ M₂, z.isLeft = true → M₁
  | .inl x₁, _ => x₁ | .inr _, h => Bool.noConfusion h
private def projRight : ∀ z : M₁ ⊕ M₂, z.isRight = true → M₂
  | .inl _, h => Bool.noConfusion h | .inr x₂, _ => x₂
private lemma inl_projLeft (z : M₁ ⊕ M₂) (hz : z.isLeft = true) :
    (Sum.inl (projLeft z hz) : M₁ ⊕ M₂) = z := by
  cases z with | inl _ => rfl | inr _ => exact Bool.noConfusion hz
private lemma inr_projRight (z : M₁ ⊕ M₂) (hz : z.isRight = true) :
    (Sum.inr (projRight z hz) : M₁ ⊕ M₂) = z := by
  cases z with | inl _ => exact Bool.noConfusion hz | inr _ => rfl
variable [L₁.Structure M₁] [L₂.Structure M₂]
private lemma aut_inl_isLeft (f : (M₁ ⊕ M₂) ≃[binaryDisjointUnionLang L₁ L₂] (M₁ ⊕ M₂))
    (x₁ : M₁) : (f (.inl x₁)).isLeft = true :=
  (f.map_rel (domPred L₁ L₂ false) ![.inl x₁]).mpr rfl
private lemma aut_inr_isRight (f : (M₁ ⊕ M₂) ≃[binaryDisjointUnionLang L₁ L₂] (M₁ ⊕ M₂))
    (x₂ : M₂) : (f (.inr x₂)).isRight = true :=
  (f.map_rel (domPred L₁ L₂ true) ![.inr x₂]).mpr rfl
private lemma autOfProd_rel_inl (p : (M₁ ≃[L₁] M₁) × (M₂ ≃[L₂] M₂))
    {k : ℕ} (R₁ : L₁.Relations k) (u : Fin k → M₁ ⊕ M₂) :
    Structure.RelMap (L := binaryDisjointUnionLang L₁ L₂) (inlRel R₁)
        (_root_.Equiv.sumCongr p.1.toEquiv p.2.toEquiv ∘ u) ↔
      Structure.RelMap (L := binaryDisjointUnionLang L₁ L₂) (inlRel R₁) u := by
  simp only [binaryDisjointUnionStructure_relMap_inlRel]
  refine ⟨fun ⟨v₁, hv, hr⟩ ↦ ⟨p.1.symm ∘ v₁, funext fun i ↦ ?_, (p.1.symm.map_rel R₁ v₁).mpr hr⟩,
    fun ⟨u₁, hu, hr⟩ ↦ ⟨p.1 ∘ u₁, funext fun i ↦ by rw [hu]; rfl, (p.1.map_rel R₁ u₁).mpr hr⟩⟩
  have hi := congr_fun hv i; cases h : u i with
  | inl x₁ =>
    have hx : p.1.toEquiv x₁ = v₁ i := Sum.inl_injective (β := M₂) (by simpa [h] using hi)
    change p.1 x₁ = v₁ i at hx; simp [← hx]
  | inr _ => simp [h] at hi
private lemma autOfProd_rel_inr (p : (M₁ ≃[L₁] M₁) × (M₂ ≃[L₂] M₂))
    {k : ℕ} (R₂ : L₂.Relations k) (u : Fin k → M₁ ⊕ M₂) :
    Structure.RelMap (L := binaryDisjointUnionLang L₁ L₂) (inrRel R₂)
        (_root_.Equiv.sumCongr p.1.toEquiv p.2.toEquiv ∘ u) ↔
      Structure.RelMap (L := binaryDisjointUnionLang L₁ L₂) (inrRel R₂) u := by
  simp only [binaryDisjointUnionStructure_relMap_inrRel]
  refine ⟨fun ⟨v₂, hv, hr⟩ ↦ ⟨p.2.symm ∘ v₂, funext fun i ↦ ?_, (p.2.symm.map_rel R₂ v₂).mpr hr⟩,
    fun ⟨u₂, hu, hr⟩ ↦ ⟨p.2 ∘ u₂, funext fun i ↦ by rw [hu]; rfl, (p.2.map_rel R₂ u₂).mpr hr⟩⟩
  have hi := congr_fun hv i; cases h : u i with
  | inl _ => simp [h] at hi
  | inr x₂ =>
    have hx : p.2.toEquiv x₂ = v₂ i := Sum.inr_injective (α := M₁) (by simpa [h] using hi)
    change p.2 x₂ = v₂ i at hx; simp [← hx]
private def autOfProd (p : (M₁ ≃[L₁] M₁) × (M₂ ≃[L₂] M₂)) :
    (M₁ ⊕ M₂) ≃[binaryDisjointUnionLang L₁ L₂] (M₁ ⊕ M₂) where
  toEquiv := _root_.Equiv.sumCongr p.1.toEquiv p.2.toEquiv
  map_fun' fn := Empty.elim fn
  map_rel' {k} r u := match k, r with
    | 1, .inl R₁ => autOfProd_rel_inl p R₁ u | 1, .inr (.inl R₂) => autOfProd_rel_inr p R₂ u
    | 1, .inr (.inr false) => by
      change ((_root_.Equiv.sumCongr p.1.toEquiv p.2.toEquiv) (u 0)).isLeft = true ↔
        (u 0).isLeft = true; cases u 0 <;> rfl
    | 1, .inr (.inr true) => by
      change ((_root_.Equiv.sumCongr p.1.toEquiv p.2.toEquiv) (u 0)).isRight = true ↔
        (u 0).isRight = true; cases u 0 <;> rfl
    | 0, .inl R₁ => autOfProd_rel_inl p R₁ u | 0, .inr R₂ => autOfProd_rel_inr p R₂ u
    | _ + 2, .inl R₁ => autOfProd_rel_inl p R₁ u | _ + 2, .inr R₂ => autOfProd_rel_inr p R₂ u
variable [L₁.IsRelational] [L₂.IsRelational]
private def autLeft (f : (M₁ ⊕ M₂) ≃[binaryDisjointUnionLang L₁ L₂] (M₁ ⊕ M₂)) : M₁ ≃[L₁] M₁ where
  toFun x₁ := projLeft (f (.inl x₁)) (aut_inl_isLeft f x₁)
  invFun x₁ := projLeft (f.symm (.inl x₁)) (aut_inl_isLeft f.symm x₁)
  left_inv x₁ := Sum.inl_injective <| by rw [inl_projLeft, inl_projLeft, f.symm_apply_apply]
  right_inv x₁ := Sum.inl_injective <| by rw [inl_projLeft, inl_projLeft, f.apply_symm_apply]
  map_fun' fn := isEmptyElim fn
  map_rel' {k} R₁ u₁ := by
    have h := f.map_rel (inlRel (L₂ := L₂) R₁) (Sum.inl ∘ u₁)
    have hcomp : f ∘ (Sum.inl ∘ u₁) =
        Sum.inl ∘ ((fun x₁ ↦ projLeft (f (.inl x₁)) (aut_inl_isLeft f x₁)) ∘ u₁) :=
      funext fun _ ↦ (inl_projLeft _ _).symm
    rwa [hcomp, relMap_inlRel_comp_inl M₂, relMap_inlRel_comp_inl M₂] at h
private def autRight (f : (M₁ ⊕ M₂) ≃[binaryDisjointUnionLang L₁ L₂] (M₁ ⊕ M₂)) : M₂ ≃[L₂] M₂ where
  toFun x₂ := projRight (f (.inr x₂)) (aut_inr_isRight f x₂)
  invFun x₂ := projRight (f.symm (.inr x₂)) (aut_inr_isRight f.symm x₂)
  left_inv x₂ := Sum.inr_injective <| by rw [inr_projRight, inr_projRight, f.symm_apply_apply]
  right_inv x₂ := Sum.inr_injective <| by rw [inr_projRight, inr_projRight, f.apply_symm_apply]
  map_fun' fn := isEmptyElim fn
  map_rel' {k} R₂ u₂ := by
    have h := f.map_rel (inrRel (L₁ := L₁) R₂) (Sum.inr ∘ u₂)
    have hcomp : f ∘ (Sum.inr ∘ u₂) =
        Sum.inr ∘ ((fun x₂ ↦ projRight (f (.inr x₂)) (aut_inr_isRight f x₂)) ∘ u₂) :=
      funext fun _ ↦ (inr_projRight _ _).symm
    rwa [hcomp, relMap_inrRel_comp_inr M₁, relMap_inrRel_comp_inr M₁] at h

/-- Canonical group isomorphism between the automorphism group of `M₁ ⊕ M₂` and
`(M₁ ≃[L₁] M₁) × (M₂ ≃[L₂] M₂)`. -/
def disjointUnionAutEquiv :
    ((M₁ ⊕ M₂) ≃[binaryDisjointUnionLang L₁ L₂] (M₁ ⊕ M₂)) ≃* (M₁ ≃[L₁] M₁) × (M₂ ≃[L₂] M₂) where
  toFun f := (autLeft f, autRight f)
  invFun := autOfProd
  left_inv f := by
    ext (x₁ | x₂)
    · exact inl_projLeft (f (.inl x₁)) (aut_inl_isLeft f x₁)
    · exact inr_projRight (f (.inr x₂)) (aut_inr_isRight f x₂)
  right_inv _ := by ext x <;> rfl
  map_mul' f g := Prod.ext
    (FirstOrder.Language.Equiv.ext fun x₁ ↦ Sum.inl_injective (α := M₁) (β := M₂) <|
      (inl_projLeft _ _).trans ((PaperLib.FirstOrder.Language.Equiv.mul_apply f g (.inl x₁)).trans
        ((congrArg f (inl_projLeft _ _).symm).trans (inl_projLeft _ _).symm)))
    (FirstOrder.Language.Equiv.ext fun x₂ ↦ Sum.inr_injective (α := M₁) (β := M₂) <|
      (inr_projRight _ _).trans ((PaperLib.FirstOrder.Language.Equiv.mul_apply f g (.inr x₂)).trans
        ((congrArg f (inr_projRight _ _).symm).trans (inr_projRight _ _).symm)))
@[simp] theorem disjointUnionAutEquiv_symm_apply_inl (p : (M₁ ≃[L₁] M₁) × (M₂ ≃[L₂] M₂)) (x₁ : M₁) :
    (disjointUnionAutEquiv.symm p : M₁ ⊕ M₂ → M₁ ⊕ M₂) (.inl x₁) = .inl (p.1 x₁) := by rfl
@[simp] theorem disjointUnionAutEquiv_symm_apply_inr (p : (M₁ ≃[L₁] M₁) × (M₂ ≃[L₂] M₂)) (x₂ : M₂) :
    (disjointUnionAutEquiv.symm p : M₁ ⊕ M₂ → M₁ ⊕ M₂) (.inr x₂) = .inr (p.2 x₂) := by rfl
@[simp] theorem inl_disjointUnionAutEquiv_fst_apply
    (f : (M₁ ⊕ M₂) ≃[binaryDisjointUnionLang L₁ L₂] (M₁ ⊕ M₂)) (x₁ : M₁) :
    (Sum.inl ((disjointUnionAutEquiv f).1 x₁) : M₁ ⊕ M₂) = f (.inl x₁) :=
  inl_projLeft (f (.inl x₁)) (aut_inl_isLeft f x₁)
@[simp] theorem inr_disjointUnionAutEquiv_snd_apply
    (f : (M₁ ⊕ M₂) ≃[binaryDisjointUnionLang L₁ L₂] (M₁ ⊕ M₂)) (x₂ : M₂) :
    (Sum.inr ((disjointUnionAutEquiv f).2 x₂) : M₁ ⊕ M₂) = f (.inr x₂) :=
  inr_projRight (f (.inr x₂)) (aut_inr_isRight f x₂)

/-- Semantic rigidity of `M₁ ⊕ M₂` over `S` decomposes componentwise. -/
theorem isSemanticallyRigidOver_disjointUnion_iff (S : Set (M₁ ⊕ M₂)) :
    IsSemanticallyRigidOver (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) S ↔
      IsSemanticallyRigidOver L₁ M₁ (Sum.inl ⁻¹' S) ∧
        IsSemanticallyRigidOver L₂ M₂ (Sum.inr ⁻¹' S) := by
  rw [isSemanticallyRigidOver_iff, isSemanticallyRigidOver_iff, isSemanticallyRigidOver_iff]
  refine ⟨fun h ↦ ⟨fun f₁ hf₁ x₁ ↦ ?_, fun f₂ hf₂ x₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ f hf z ↦ ?_⟩
  · exact Sum.inl_injective <|
      h (disjointUnionAutEquiv.symm (f₁, FirstOrder.Language.Equiv.refl L₂ M₂))
        (fun z hz ↦ by cases z with | inl a₁ => exact congrArg Sum.inl (hf₁ a₁ hz) | inr _ => rfl)
        (.inl x₁)
  · exact Sum.inr_injective <|
      h (disjointUnionAutEquiv.symm (FirstOrder.Language.Equiv.refl L₁ M₁, f₂))
        (fun z hz ↦ by cases z with | inl _ => rfl | inr a₂ => exact congrArg Sum.inr (hf₂ a₂ hz))
        (.inr x₂)
  · cases z with
    | inl x₁ =>
      have hf₁ := h₁ (disjointUnionAutEquiv f).1 (fun a₁ ha₁ ↦ Sum.inl_injective
        ((inl_disjointUnionAutEquiv_fst_apply f a₁).trans (hf (.inl a₁) ha₁))) x₁
      exact (inl_disjointUnionAutEquiv_fst_apply f x₁).symm.trans (congrArg Sum.inl hf₁)
    | inr x₂ =>
      have hf₂ := h₂ (disjointUnionAutEquiv f).2 (fun a₂ ha₂ ↦ Sum.inr_injective
        ((inr_disjointUnionAutEquiv_snd_apply f a₂).trans (hf (.inr a₂) ha₂))) x₂
      exact (inr_disjointUnionAutEquiv_snd_apply f x₂).symm.trans (congrArg Sum.inr hf₂)
end Automorphisms

section FormulaDecomposition
private def relTermVar {L' : Language.{u₁, v₁}} [L'.IsRelational] {β : Type*} : L'.Term β → β
  | .var x => x | .func fn _ => isEmptyElim fn
private lemma relTerm_eq_var {L' : Language.{u₁, v₁}} [L'.IsRelational] {β : Type*}
    (t : L'.Term β) : t = Term.var (relTermVar t) := by
  cases t with | var _ => rfl | func fn _ => exact isEmptyElim fn
private lemma comp_snoc_eq {α β : Type*} {n : ℕ} (f : α → β) (xs : Fin n → α) (x : α) :
    f ∘ Fin.snoc xs x = Fin.snoc (f ∘ xs) (f x) := by
  ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
private lemma sumElim_comp_eq {α β γ δ : Type*} (h : γ → δ) (v : α → γ) (xs : β → γ)
    (x : α ⊕ β) : Sum.elim (h ∘ v) (h ∘ xs) x = h (Sum.elim v xs x) := by cases x <;> rfl
private def swapRel {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} :
    ∀ {k : ℕ}, (binaryDisjointUnionLang L₁ L₂).Relations k →
      (binaryDisjointUnionLang L₂ L₁).Relations k
  | 1, .inl R₁ => .inr (.inl R₁) | 1, .inr (.inl R₂) => .inl R₂
  | 1, .inr (.inr b) => .inr (.inr !b) | 0, .inl R₁ => .inr R₁ | 0, .inr R₂ => .inl R₂
  | _ + 2, .inl R₁ => .inr R₁ | _ + 2, .inr R₂ => .inl R₂
private lemma relMap_swapRel [L₁.Structure M₁] [L₂.Structure M₂] :
    ∀ {k : ℕ} (r : (binaryDisjointUnionLang L₁ L₂).Relations k) (u : Fin k → M₁ ⊕ M₂),
      Structure.RelMap (L := binaryDisjointUnionLang L₂ L₁) (swapRel r) (Sum.swap ∘ u) ↔
        Structure.RelMap (L := binaryDisjointUnionLang L₁ L₂) r u := by
  have h1 {k : ℕ} (R₁ : L₁.Relations k) (u : Fin k → M₁ ⊕ M₂) :
      (∃ u₁ : Fin k → M₁, Sum.swap ∘ u = Sum.inr ∘ u₁ ∧ Structure.RelMap R₁ u₁) ↔
        ∃ u₁ : Fin k → M₁, u = Sum.inl ∘ u₁ ∧ Structure.RelMap R₁ u₁ :=
    exists_congr fun _ ↦ and_congr_left fun _ ↦ ⟨fun h ↦ funext fun i ↦ by
      have hi := congr_fun h i; cases h' : u i with
      | inl _ => exact congrArg Sum.inl (by simpa [h'] using hi) | inr _ => simp [h'] at hi,
      fun h ↦ funext fun i ↦ by rw [h]; rfl⟩
  have h2 {k : ℕ} (R₂ : L₂.Relations k) (u : Fin k → M₁ ⊕ M₂) :
      (∃ u₂ : Fin k → M₂, Sum.swap ∘ u = Sum.inl ∘ u₂ ∧ Structure.RelMap R₂ u₂) ↔
        ∃ u₂ : Fin k → M₂, u = Sum.inr ∘ u₂ ∧ Structure.RelMap R₂ u₂ :=
    exists_congr fun _ ↦ and_congr_left fun _ ↦ ⟨fun h ↦ funext fun i ↦ by
      have hi := congr_fun h i; cases h' : u i with
      | inl _ => simp [h'] at hi | inr _ => exact congrArg Sum.inr (by simpa [h'] using hi),
      fun h ↦ funext fun i ↦ by rw [h]; rfl⟩
  intro k r u; match k, r with
  | 1, .inl R₁ => exact h1 R₁ u | 1, .inr (.inl R₂) => exact h2 R₂ u
  | 1, .inr (.inr false) =>
    change (u 0).swap.isRight = true ↔ (u 0).isLeft = true; cases u 0 <;> rfl
  | 1, .inr (.inr true) =>
    change (u 0).swap.isLeft = true ↔ (u 0).isRight = true; cases u 0 <;> rfl
  | 0, .inl R₁ => exact h1 R₁ u | 0, .inr R₂ => exact h2 R₂ u
  | _ + 2, .inl R₁ => exact h1 R₁ u | _ + 2, .inr R₂ => exact h2 R₂ u
private def swapBoundedFormula {α : Type*} :
    ∀ {n : ℕ}, (binaryDisjointUnionLang L₁ L₂).BoundedFormula α n →
      (binaryDisjointUnionLang L₂ L₁).BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (Term.var (relTermVar t₁)).bdEqual (Term.var (relTermVar t₂))
  | _, .rel r ts => (swapRel r).boundedFormula (fun i ↦ Term.var (relTermVar (ts i)))
  | _, .imp φ₁ φ₂ => (swapBoundedFormula φ₁).imp (swapBoundedFormula φ₂)
  | _, .all φ => (swapBoundedFormula φ).all
private lemma realize_swapBoundedFormula [L₁.Structure M₁] [L₂.Structure M₂] {α : Type*} {n : ℕ}
    (φ : (binaryDisjointUnionLang L₁ L₂).BoundedFormula α n)
    (v : α → M₁ ⊕ M₂) (xs : Fin n → M₁ ⊕ M₂) :
    (swapBoundedFormula φ).Realize (Sum.swap ∘ v) (Sum.swap ∘ xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => simp [swapBoundedFormula, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    conv_rhs => rw [relTerm_eq_var t₁, relTerm_eq_var t₂]
    simp only [swapBoundedFormula, BoundedFormula.realize_bdEqual, BoundedFormula.Realize,
      Term.realize_var, sumElim_comp_eq]
    cases Sum.elim v xs (relTermVar t₁) <;> cases Sum.elim v xs (relTermVar t₂) <;> simp
  | rel r ts =>
    dsimp only [swapBoundedFormula]; rw [BoundedFormula.realize_rel]
    have hts : (fun i ↦ (Term.var (L := binaryDisjointUnionLang L₂ L₁) (relTermVar (ts i))).realize
        (Sum.elim (Sum.swap ∘ v) (Sum.swap ∘ xs))) =
        Sum.swap ∘ fun i ↦ (ts i).realize (Sum.elim v xs) := by
      funext i; conv_rhs => rw [Function.comp_apply, relTerm_eq_var (ts i)]
      simp [sumElim_comp_eq]
    rw [hts, relMap_swapRel]; rfl
  | imp _ _ ih₁ ih₂ => simp [swapBoundedFormula, ih₁ xs, ih₂ xs]
  | all φ ih =>
    simp only [swapBoundedFormula, BoundedFormula.realize_all]
    exact ⟨fun h z ↦ by
        have hz := h z.swap; rw [← comp_snoc_eq Sum.swap xs z, ih] at hz; exact hz,
      fun h w ↦ by
        have hw := h w.swap
        rw [← ih (Fin.snoc xs w.swap), comp_snoc_eq Sum.swap xs w.swap, Sum.swap_swap] at hw
        exact hw⟩
private def liftInlBoundedFormula [L₁.IsRelational] (L₂ : Language.{u₂, v₂}) {α : Type*} :
    ∀ {n : ℕ}, L₁.BoundedFormula α n → (binaryDisjointUnionLang L₁ L₂).BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (Term.var (relTermVar t₁)).bdEqual (Term.var (relTermVar t₂))
  | _, .rel R₁ ts => (inlRel R₁).boundedFormula (fun i ↦ Term.var (relTermVar (ts i)))
  | _, .imp φ₁ φ₂ => (liftInlBoundedFormula L₂ φ₁).imp (liftInlBoundedFormula L₂ φ₂)
  | n, .all φ => (((domPred L₁ L₂ false).boundedFormula ![Term.var (Sum.inr (Fin.last n))]).imp
      (liftInlBoundedFormula L₂ φ)).all
private lemma realize_liftInlBoundedFormula [L₁.IsRelational] [L₁.Structure M₁] [L₂.Structure M₂]
    {α : Type*} {n : ℕ} (φ : L₁.BoundedFormula α n) (v₁ : α → M₁) (xs₁ : Fin n → M₁) :
    (liftInlBoundedFormula L₂ φ).Realize (Sum.inl ∘ v₁ : α → M₁ ⊕ M₂) (Sum.inl ∘ xs₁) ↔
      φ.Realize v₁ xs₁ := by
  induction φ with
  | falsum => simp [liftInlBoundedFormula, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    conv_rhs => rw [relTerm_eq_var t₁, relTerm_eq_var t₂]
    simp [liftInlBoundedFormula, BoundedFormula.Realize, sumElim_comp_eq]
  | rel R₁ ts =>
    dsimp only [liftInlBoundedFormula]; rw [BoundedFormula.realize_rel]
    have hts : (fun i ↦ (Term.var (L := binaryDisjointUnionLang L₁ L₂) (relTermVar (ts i))).realize
        (Sum.elim (Sum.inl ∘ v₁ : α → M₁ ⊕ M₂) (Sum.inl ∘ xs₁))) =
        Sum.inl ∘ fun i ↦ (ts i).realize (Sum.elim v₁ xs₁) := by
      funext i; conv_rhs => rw [Function.comp_apply, relTerm_eq_var (ts i)]
      simp [sumElim_comp_eq]
    rw [hts, relMap_inlRel_comp_inl M₂, BoundedFormula.Realize]
  | imp _ _ ih₁ ih₂ => simp [liftInlBoundedFormula, ih₁ xs₁, ih₂ xs₁]
  | all φ ih =>
    dsimp only [liftInlBoundedFormula]
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_rel,
      Matrix.cons_val_fin_one, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
      binaryDisjointUnionStructure_relMap_domPred_false]
    refine ⟨fun h a₁ ↦ ?_, fun h z hz ↦ ?_⟩
    · have ha := h (.inl a₁) rfl; rwa [← comp_snoc_eq Sum.inl xs₁ a₁, ih (Fin.snoc xs₁ a₁)] at ha
    · cases z with
      | inl a₁ => rw [← comp_snoc_eq Sum.inl xs₁ a₁, ih (Fin.snoc xs₁ a₁)]; exact h a₁
      | inr _ => exact Bool.noConfusion hz
private structure DisjointDecomp (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂})
    {α : Type*} {n : ℕ} (side : α ⊕ Fin n → Bool) where
  m : ℕ
  ψ : Fin m → L₁.Formula {x : α ⊕ Fin n // side x = false}
  θ : Fin m → L₂.Formula {x : α ⊕ Fin n // side x = true}
private def combAssign {α : Type*} {n : ℕ} (side : α ⊕ Fin n → Bool)
    (v₁ : {x : α ⊕ Fin n // side x = false} → M₁)
    (v₂ : {x : α ⊕ Fin n // side x = true} → M₂) (x : α ⊕ Fin n) : M₁ ⊕ M₂ :=
  match hs : side x with | false => .inl (v₁ ⟨x, hs⟩) | true => .inr (v₂ ⟨x, hs⟩)
private lemma combAssign_eq_inl {α : Type*} {n : ℕ} {side : α ⊕ Fin n → Bool}
    (v₁ : {x : α ⊕ Fin n // side x = false} → M₁) (v₂ : {x : α ⊕ Fin n // side x = true} → M₂)
    {x : α ⊕ Fin n} (hx : side x = false) : combAssign side v₁ v₂ x = .inl (v₁ ⟨x, hx⟩) := by
  dsimp [combAssign]; split
  · rfl
  · next hs => exact Bool.noConfusion (hx.symm.trans hs)
private lemma combAssign_eq_inr {α : Type*} {n : ℕ} {side : α ⊕ Fin n → Bool}
    (v₁ : {x : α ⊕ Fin n // side x = false} → M₁) (v₂ : {x : α ⊕ Fin n // side x = true} → M₂)
    {x : α ⊕ Fin n} (hx : side x = true) : combAssign side v₁ v₂ x = .inr (v₂ ⟨x, hx⟩) := by
  dsimp [combAssign]; split
  · next hs => exact Bool.noConfusion (hx.symm.trans hs)
  · rfl
private lemma sumElim_combAssign {α : Type*} {n : ℕ} {side : α ⊕ Fin n → Bool}
    (v₁ : {x : α ⊕ Fin n // side x = false} → M₁) (v₂ : {x : α ⊕ Fin n // side x = true} → M₂)
    (x : α ⊕ Fin n) :
    Sum.elim (combAssign side v₁ v₂ ∘ Sum.inl) (combAssign side v₁ v₂ ∘ Sum.inr) x =
      combAssign side v₁ v₂ x := by cases x <;> rfl
private def DisjointDecomp.Sound [L₁.Structure M₁] [L₂.Structure M₂]
    {α : Type*} {n : ℕ} {side : α ⊕ Fin n → Bool} (d : DisjointDecomp L₁ L₂ side)
    (φ : (binaryDisjointUnionLang L₁ L₂).BoundedFormula α n) : Prop :=
  ∀ (v₁ : {x : α ⊕ Fin n // side x = false} → M₁) (v₂ : {x : α ⊕ Fin n // side x = true} → M₂),
    φ.Realize (combAssign side v₁ v₂ ∘ Sum.inl) (combAssign side v₁ v₂ ∘ Sum.inr) ↔
      ∃ k : Fin d.m, (d.ψ k).Realize v₁ ∧ (d.θ k).Realize v₂
private noncomputable def DisjointDecomp.ofFintype {α : Type*} {n : ℕ}
    {side : α ⊕ Fin n → Bool} {ι : Type*} [Fintype ι]
    (ψ : ι → L₁.Formula {x : α ⊕ Fin n // side x = false})
    (θ : ι → L₂.Formula {x : α ⊕ Fin n // side x = true}) : DisjointDecomp L₁ L₂ side where
  m := Fintype.card ι
  ψ := ψ ∘ (Fintype.equivFin ι).symm
  θ := θ ∘ (Fintype.equivFin ι).symm
private lemma DisjointDecomp.ofFintype_sound [L₁.Structure M₁] [L₂.Structure M₂]
    {α : Type*} {n : ℕ} {side : α ⊕ Fin n → Bool} {ι : Type*} [Fintype ι]
    (ψ : ι → L₁.Formula {x : α ⊕ Fin n // side x = false})
    (θ : ι → L₂.Formula {x : α ⊕ Fin n // side x = true})
    (φ : (binaryDisjointUnionLang L₁ L₂).BoundedFormula α n)
    (h : ∀ (v₁ : {x : α ⊕ Fin n // side x = false} → M₁)
      (v₂ : {x : α ⊕ Fin n // side x = true} → M₂),
      φ.Realize (combAssign side v₁ v₂ ∘ Sum.inl) (combAssign side v₁ v₂ ∘ Sum.inr) ↔
        ∃ i : ι, (ψ i).Realize v₁ ∧ (θ i).Realize v₂) :
    (DisjointDecomp.ofFintype ψ θ).Sound (M₁ := M₁) (M₂ := M₂) φ := fun v₁ v₂ ↦
  (h v₁ v₂).trans ⟨fun ⟨i, hi⟩ ↦
      ⟨Fintype.equivFin ι i, by simpa [DisjointDecomp.ofFintype] using hi⟩,
    fun ⟨k, hk⟩ ↦ ⟨(Fintype.equivFin ι).symm k, hk⟩⟩
private def snocSide {α : Type*} {n : ℕ} (side : α ⊕ Fin n → Bool) (b : Bool) :
    α ⊕ Fin (n + 1) → Bool
  | .inl a => side (.inl a)
  | .inr j => if hj : j = Fin.last n then b else side (.inr (j.castPred hj))
private def toExtSame {α : Type*} {n : ℕ} (side : α ⊕ Fin n → Bool) (b : Bool) :
    {y : α ⊕ Fin (n + 1) // snocSide side b y = b} → {x : α ⊕ Fin n // side x = b} ⊕ Unit
  | ⟨.inl a, hy⟩ => .inl ⟨.inl a, hy⟩
  | ⟨.inr j, hy⟩ => if hj : j = Fin.last n then .inr ()
    else .inl ⟨.inr (j.castPred hj), by simpa [snocSide, hj] using hy⟩
private def toExtDiff {α : Type*} {n : ℕ} (side : α ⊕ Fin n → Bool) (b : Bool) :
    {y : α ⊕ Fin (n + 1) // snocSide side b y = !b} → {x : α ⊕ Fin n // side x = !b}
  | ⟨.inl a, hy⟩ => ⟨.inl a, hy⟩
  | ⟨.inr j, hy⟩ => if hj : j = Fin.last n then by simp [snocSide, hj] at hy
    else ⟨.inr (j.castPred hj), by simpa [snocSide, hj] using hy⟩
private lemma combAssign_snoc_inl {α : Type*} {n : ℕ} (side : α ⊕ Fin n → Bool)
    (v₁ : {x : α ⊕ Fin n // side x = false} → M₁)
    (v₂ : {x : α ⊕ Fin n // side x = true} → M₂) (z₁ : M₁) :
    Sum.elim (combAssign side v₁ v₂ ∘ Sum.inl)
        (Fin.snoc (combAssign side v₁ v₂ ∘ Sum.inr) (.inl z₁)) =
      combAssign (snocSide side false) (Sum.elim v₁ (fun _ : Unit ↦ z₁) ∘ toExtSame side false)
        (v₂ ∘ toExtDiff side false) := by
  ext (a | j)
  · simp only [Sum.elim_inl, Function.comp_apply]; cases hs : side (.inl a)
    · have hs' : snocSide side false (.inl a) = false := hs
      rw [combAssign_eq_inl _ _ hs, combAssign_eq_inl _ _ hs']; rfl
    · have hs' : snocSide side false (.inl a) = true := hs
      rw [combAssign_eq_inr _ _ hs, combAssign_eq_inr _ _ hs']; rfl
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hs' : snocSide side false (.inr (Fin.last n)) = false := by simp [snocSide]
      rw [Sum.elim_inr, Fin.snoc_last, combAssign_eq_inl _ _ hs']; simp [toExtSame]
    · have hne := Fin.castSucc_ne_last i
      have hs_eq : snocSide side false (.inr i.castSucc) = side (.inr i) := by simp [snocSide, hne]
      cases hs : side (.inr i)
      · simp [combAssign_eq_inl _ _ hs, combAssign_eq_inl _ _ (hs_eq.trans hs), toExtSame, hne]
      · simp [combAssign_eq_inr _ _ hs, combAssign_eq_inr _ _ (hs_eq.trans hs), toExtDiff, hne]
private lemma combAssign_snoc_inr {α : Type*} {n : ℕ} (side : α ⊕ Fin n → Bool)
    (v₁ : {x : α ⊕ Fin n // side x = false} → M₁)
    (v₂ : {x : α ⊕ Fin n // side x = true} → M₂) (z₂ : M₂) :
    Sum.elim (combAssign side v₁ v₂ ∘ Sum.inl)
        (Fin.snoc (combAssign side v₁ v₂ ∘ Sum.inr) (.inr z₂)) =
      combAssign (snocSide side true) (v₁ ∘ toExtDiff side true)
        (Sum.elim v₂ (fun _ : Unit ↦ z₂) ∘ toExtSame side true) := by
  ext (a | j)
  · simp only [Sum.elim_inl, Function.comp_apply]; cases hs : side (.inl a)
    · have hs' : snocSide side true (.inl a) = false := hs
      rw [combAssign_eq_inl _ _ hs, combAssign_eq_inl _ _ hs']; rfl
    · have hs' : snocSide side true (.inl a) = true := hs
      rw [combAssign_eq_inr _ _ hs, combAssign_eq_inr _ _ hs']; rfl
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have ht' : snocSide side true (.inr (Fin.last n)) = true := by simp [snocSide]
      rw [Sum.elim_inr, Fin.snoc_last, combAssign_eq_inr _ _ ht']; simp [toExtSame]
    · have hne := Fin.castSucc_ne_last i
      have hs_eq : snocSide side true (.inr i.castSucc) = side (.inr i) := by simp [snocSide, hne]
      cases hs : side (.inr i)
      · simp [combAssign_eq_inl _ _ hs, combAssign_eq_inl _ _ (hs_eq.trans hs), toExtDiff, hne]
      · simp [combAssign_eq_inr _ _ hs, combAssign_eq_inr _ _ (hs_eq.trans hs), toExtSame, hne]
private lemma forall_exists_and_iff_exists_finset {ι : Type*} [Finite ι] {W : Type*}
    (P : ι → Prop) (Q : ι → W → Prop) :
    (∀ w : W, ∃ i : ι, P i ∧ Q i w) ↔ ∃ J : Finset ι, (∀ i ∈ J, P i) ∧ ∀ w : W, ∃ i ∈ J, Q i w := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨fun h ↦ ⟨Finset.univ.filter P, fun i hi ↦ (Finset.mem_filter.mp hi).2, fun w ↦ ?_⟩,
    fun ⟨J, hP, hQ⟩ w ↦ let ⟨i, hiJ, hQi⟩ := hQ w; ⟨i, hP i hiJ, hQi⟩⟩
  obtain ⟨i, hPi, hQi⟩ := h w; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hPi⟩, hQi⟩
private lemma forall_not_and_iff_exists_bool {ι : Type*} (P Q : ι → Prop) :
    (∀ i : ι, ¬ (P i ∧ Q i)) ↔
      ∃ c : ι → Bool, (∀ i, c i = false → ¬ P i) ∧ (∀ i, c i = true → ¬ Q i) := by
  classical
  refine ⟨fun h ↦ ⟨fun i ↦ decide (P i), fun i hi hPi ↦ by simp [hPi] at hi,
    fun i hi hQi ↦ h i ⟨of_decide_eq_true hi, hQi⟩⟩, fun ⟨c, hc0, hc1⟩ i ⟨hPi, hQi⟩ ↦ ?_⟩
  cases hci : c i with | false => exact hc0 i hci hPi | true => exact hc1 i hci hQi
private noncomputable def decompRelLeft {α : Type*} {n k : ℕ} (side : α ⊕ Fin n → Bool)
    (R₁ : L₁.Relations k) (ts : Fin k → (binaryDisjointUnionLang L₁ L₂).Term (α ⊕ Fin n)) :
    DisjointDecomp L₁ L₂ side := by
  classical
  exact if h : ∀ i, side (relTermVar (ts i)) = false then
    { m := 1, ψ := fun _ ↦ R₁.formula (fun i ↦ Term.var ⟨relTermVar (ts i), h i⟩), θ := fun _ ↦ ⊤ }
  else { m := 0, ψ := Fin.elim0, θ := Fin.elim0 }
private noncomputable def decompRelRight {α : Type*} {n k : ℕ} (side : α ⊕ Fin n → Bool)
    (R₂ : L₂.Relations k) (ts : Fin k → (binaryDisjointUnionLang L₁ L₂).Term (α ⊕ Fin n)) :
    DisjointDecomp L₁ L₂ side := by
  classical
  exact if h : ∀ i, side (relTermVar (ts i)) = true then
    { m := 1, ψ := fun _ ↦ ⊤, θ := fun _ ↦ R₂.formula (fun i ↦ Term.var ⟨relTermVar (ts i), h i⟩) }
  else { m := 0, ψ := Fin.elim0, θ := Fin.elim0 }
private def decompDom {α : Type*} {n : ℕ} (side : α ⊕ Fin n → Bool) (b : Bool)
    (ts : Fin 1 → (binaryDisjointUnionLang L₁ L₂).Term (α ⊕ Fin n)) :
    DisjointDecomp L₁ L₂ side :=
  if side (relTermVar (ts 0)) = b then { m := 1, ψ := fun _ ↦ ⊤, θ := fun _ ↦ ⊤ }
  else { m := 0, ψ := Fin.elim0, θ := Fin.elim0 }
private noncomputable def decompAtom {α : Type*} {n : ℕ} (side : α ⊕ Fin n → Bool) :
    ∀ {k : ℕ} (_r : (binaryDisjointUnionLang L₁ L₂).Relations k)
      (_ts : Fin k → (binaryDisjointUnionLang L₁ L₂).Term (α ⊕ Fin n)), DisjointDecomp L₁ L₂ side
  | 1, .inl R₁, ts => decompRelLeft side R₁ ts | 1, .inr (.inl R₂), ts => decompRelRight side R₂ ts
  | 1, .inr (.inr b), ts => decompDom side b ts | 0, .inl R₁, ts => decompRelLeft side R₁ ts
  | 0, .inr R₂, ts => decompRelRight side R₂ ts | _ + 2, .inl R₁, ts => decompRelLeft side R₁ ts
  | _ + 2, .inr R₂, ts => decompRelRight side R₂ ts
private lemma decompRelLeft_sound [L₁.Structure M₁] [L₂.Structure M₂]
    {α : Type*} {n k : ℕ} (side : α ⊕ Fin n → Bool) (R₁ : L₁.Relations k)
    (ts : Fin k → (binaryDisjointUnionLang L₁ L₂).Term (α ⊕ Fin n)) :
    (decompRelLeft (L₂ := L₂) side R₁ ts).Sound (M₁ := M₁) (M₂ := M₂) (.rel (inlRel R₁) ts) := by
  classical
  dsimp only [decompRelLeft]; split_ifs with hall <;> intro v₁ v₂
  · dsimp only [BoundedFormula.Realize]
    have hts : (fun i ↦ (ts i).realize
        (Sum.elim (combAssign side v₁ v₂ ∘ Sum.inl) (combAssign side v₁ v₂ ∘ Sum.inr))) =
        Sum.inl ∘ fun i ↦ v₁ ⟨relTermVar (ts i), hall i⟩ := funext fun i ↦ by
      rw [relTerm_eq_var (ts i), Term.realize_var, sumElim_combAssign,
        combAssign_eq_inl _ _ (hall i)]; rfl
    rw [hts, relMap_inlRel_comp_inl M₂]; simp [Formula.realize_rel]
  · simp only [BoundedFormula.Realize, IsEmpty.exists_iff, iff_false]
    rw [binaryDisjointUnionStructure_relMap_inlRel]; rintro ⟨u₁, hu₁, _⟩
    push Not at hall; obtain ⟨i, hi⟩ := hall
    have hcon := congr_fun hu₁ i; rw [relTerm_eq_var (ts i), Term.realize_var, sumElim_combAssign,
      combAssign_eq_inr _ _ (Bool.eq_true_of_not_eq_false hi)] at hcon; simp at hcon
private lemma decompRelRight_sound [L₁.Structure M₁] [L₂.Structure M₂]
    {α : Type*} {n k : ℕ} (side : α ⊕ Fin n → Bool) (R₂ : L₂.Relations k)
    (ts : Fin k → (binaryDisjointUnionLang L₁ L₂).Term (α ⊕ Fin n)) :
    (decompRelRight (L₁ := L₁) side R₂ ts).Sound (M₁ := M₁) (M₂ := M₂) (.rel (inrRel R₂) ts) := by
  classical
  dsimp only [decompRelRight]; split_ifs with hall <;> intro v₁ v₂
  · dsimp only [BoundedFormula.Realize]
    have hts : (fun i ↦ (ts i).realize
        (Sum.elim (combAssign side v₁ v₂ ∘ Sum.inl) (combAssign side v₁ v₂ ∘ Sum.inr))) =
        Sum.inr ∘ fun i ↦ v₂ ⟨relTermVar (ts i), hall i⟩ := funext fun i ↦ by
      rw [relTerm_eq_var (ts i), Term.realize_var, sumElim_combAssign,
        combAssign_eq_inr _ _ (hall i)]; rfl
    rw [hts, relMap_inrRel_comp_inr M₁]; simp [Formula.realize_rel]
  · simp only [BoundedFormula.Realize, IsEmpty.exists_iff, iff_false]
    rw [binaryDisjointUnionStructure_relMap_inrRel]; rintro ⟨u₂, hu₂, _⟩
    push Not at hall; obtain ⟨i, hi⟩ := hall
    have hcon := congr_fun hu₂ i; rw [relTerm_eq_var (ts i), Term.realize_var, sumElim_combAssign,
      combAssign_eq_inl _ _ (Bool.eq_false_iff.mpr hi)] at hcon; simp at hcon
private lemma decompDom_sound [L₁.Structure M₁] [L₂.Structure M₂]
    {α : Type*} {n : ℕ} (side : α ⊕ Fin n → Bool) (b : Bool)
    (ts : Fin 1 → (binaryDisjointUnionLang L₁ L₂).Term (α ⊕ Fin n)) :
    (decompDom side b ts).Sound (M₁ := M₁) (M₂ := M₂) (.rel (domPred L₁ L₂ b) ts) := by
  cases b <;> dsimp only [decompDom] <;> split_ifs with hs <;> intro v₁ v₂ <;>
    have ht0 := congrArg (Term.realize (combAssign side v₁ v₂)) (relTerm_eq_var (ts 0))
  · simp [BoundedFormula.Realize, ht0, combAssign_eq_inl _ _ hs]
  · simp [BoundedFormula.Realize, ht0, combAssign_eq_inr _ _ (Bool.eq_true_of_not_eq_false hs)]
  · simp [BoundedFormula.Realize, ht0, combAssign_eq_inr _ _ hs]
  · simp [BoundedFormula.Realize, ht0, combAssign_eq_inl _ _ (Bool.eq_false_iff.mpr hs)]
private lemma decompAtom_sound [L₁.Structure M₁] [L₂.Structure M₂]
    {α : Type*} {n : ℕ} (side : α ⊕ Fin n → Bool) :
    ∀ {k : ℕ} (r : (binaryDisjointUnionLang L₁ L₂).Relations k)
      (ts : Fin k → (binaryDisjointUnionLang L₁ L₂).Term (α ⊕ Fin n)),
      (decompAtom side r ts).Sound (M₁ := M₁) (M₂ := M₂) (.rel r ts)
  | 1, .inl R₁, ts => decompRelLeft_sound side R₁ ts
  | 1, .inr (.inl R₂), ts => decompRelRight_sound side R₂ ts
  | 1, .inr (.inr b), ts => decompDom_sound side b ts
  | 0, .inl R₁, ts => decompRelLeft_sound side R₁ ts
  | 0, .inr R₂, ts => decompRelRight_sound side R₂ ts
  | _ + 2, .inl R₁, ts => decompRelLeft_sound side R₁ ts
  | _ + 2, .inr R₂, ts => decompRelRight_sound side R₂ ts
private noncomputable def disjointDecomp {α : Type*} :
    ∀ {n : ℕ} (_φ : (binaryDisjointUnionLang L₁ L₂).BoundedFormula α n)
      (side : α ⊕ Fin n → Bool), DisjointDecomp L₁ L₂ side
  | _, .falsum, _ => { m := 0, ψ := Fin.elim0, θ := Fin.elim0 }
  | _, .equal t₁ t₂, side =>
    let x₁ := relTermVar t₁; let x₂ := relTermVar t₂
    if hx₁ : side x₁ = false then
      if hx₂ : side x₂ = false then
        { m := 1, ψ := fun _ ↦ (Term.var ⟨x₁, hx₁⟩).equal (Term.var ⟨x₂, hx₂⟩), θ := fun _ ↦ ⊤ }
      else { m := 0, ψ := Fin.elim0, θ := Fin.elim0 }
    else if hx₂ : side x₂ = true then
      have hx₁' : side x₁ = true := Bool.eq_true_of_not_eq_false hx₁
      { m := 1, ψ := fun _ ↦ ⊤, θ := fun _ ↦ (Term.var ⟨x₁, hx₁'⟩).equal (Term.var ⟨x₂, hx₂⟩) }
    else { m := 0, ψ := Fin.elim0, θ := Fin.elim0 }
  | _, .rel r ts, side => decompAtom side r ts
  | _, .imp φ₁ φ₂, side =>
    let d₁ := disjointDecomp φ₁ side; let d₂ := disjointDecomp φ₂ side
    DisjointDecomp.ofFintype (ι := (Fin d₁.m → Bool) ⊕ Fin d₂.m)
      (fun | .inl c => Formula.iInf fun k₁ : Fin d₁.m ↦ if c k₁ = false then (d₁.ψ k₁).not else ⊤
           | .inr k₂ => d₂.ψ k₂)
      (fun | .inl c => Formula.iInf fun k₁ : Fin d₁.m ↦ if c k₁ = true then (d₁.θ k₁).not else ⊤
           | .inr k₂ => d₂.θ k₂)
  | _, .all φ, side =>
    let dL := disjointDecomp φ (snocSide side false)
    let dR := disjointDecomp φ (snocSide side true)
    DisjointDecomp.ofFintype (ι := Finset (Fin dL.m) × Finset (Fin dR.m))
      (fun ⟨J₁, J₂⟩ ↦ Formula.iAlls Unit
          (Formula.iSup fun k₁ : J₁ ↦ (dL.ψ k₁.1).relabel (toExtSame side false)) ⊓
        Formula.iInf fun k₂ : J₂ ↦ (dR.ψ k₂.1).relabel (toExtDiff side true))
      (fun ⟨J₁, J₂⟩ ↦ (Formula.iInf fun k₁ : J₁ ↦ (dL.θ k₁.1).relabel (toExtDiff side false)) ⊓
        Formula.iAlls Unit (Formula.iSup fun k₂ : J₂ ↦ (dR.θ k₂.1).relabel (toExtSame side true)))
private lemma disjointDecomp_sound [L₁.Structure M₁] [L₂.Structure M₂] {α : Type*} :
    ∀ {n : ℕ} (φ : (binaryDisjointUnionLang L₁ L₂).BoundedFormula α n)
      (side : α ⊕ Fin n → Bool), (disjointDecomp φ side).Sound (M₁ := M₁) (M₂ := M₂) φ
  | _, .falsum, _ => fun _ _ ↦ by simp [disjointDecomp, BoundedFormula.Realize]
  | _, .equal t₁ t₂, side => by
    dsimp only [disjointDecomp]; split_ifs with hx₁ hx₂ hx₂ <;> intro v₁ v₂ <;>
      (conv_lhs => rw [relTerm_eq_var t₁, relTerm_eq_var t₂]) <;>
      simp only [BoundedFormula.Realize, Term.realize_var, sumElim_combAssign]
    · simp [combAssign_eq_inl _ _ hx₁, combAssign_eq_inl _ _ hx₂]
    · simp [combAssign_eq_inl _ _ hx₁, combAssign_eq_inr _ _ (Bool.eq_true_of_not_eq_false hx₂)]
    · simp [combAssign_eq_inr _ _ (Bool.eq_true_of_not_eq_false hx₁), combAssign_eq_inr _ _ hx₂]
    · simp [combAssign_eq_inr _ _ (Bool.eq_true_of_not_eq_false hx₁),
        combAssign_eq_inl _ _ (Bool.eq_false_iff.mpr hx₂)]
  | _, .rel r ts, side => decompAtom_sound side r ts
  | _, .imp φ₁ φ₂, side => by
    have ih₁ := disjointDecomp_sound φ₁ side; have ih₂ := disjointDecomp_sound φ₂ side
    refine DisjointDecomp.ofFintype_sound _ _ _ fun v₁ v₂ ↦ ?_
    rw [BoundedFormula.realize_imp, ih₁ v₁ v₂, ih₂ v₁ v₂, imp_iff_not_or, not_exists,
      forall_not_and_iff_exists_bool, Sum.exists]
    refine or_congr (exists_congr fun c ↦ ?_) (exists_congr fun _ ↦ Iff.rfl)
    simp only [Formula.realize_iInf]
    refine and_congr (forall_congr' fun k₁ ↦ ?_) (forall_congr' fun k₁ ↦ ?_) <;>
      cases c k₁ <;> simp
  | _, .all φ, side => by
    have ihL := disjointDecomp_sound φ (snocSide side false)
    have ihR := disjointDecomp_sound φ (snocSide side true)
    refine DisjointDecomp.ofFintype_sound _ _ _ fun v₁ v₂ ↦ ?_
    rw [BoundedFormula.realize_all]
    have hsplit : (∀ z : M₁ ⊕ M₂, φ.Realize (combAssign side v₁ v₂ ∘ Sum.inl)
          (Fin.snoc (combAssign side v₁ v₂ ∘ Sum.inr) z)) ↔
        (∀ z₁ : M₁, φ.Realize (combAssign side v₁ v₂ ∘ Sum.inl)
          (Fin.snoc (combAssign side v₁ v₂ ∘ Sum.inr) (.inl z₁))) ∧
        (∀ z₂ : M₂, φ.Realize (combAssign side v₁ v₂ ∘ Sum.inl)
          (Fin.snoc (combAssign side v₁ v₂ ∘ Sum.inr) (.inr z₂))) :=
      ⟨fun h ↦ ⟨fun z₁ ↦ h (.inl z₁), fun z₂ ↦ h (.inr z₂)⟩,
        fun ⟨h₁, h₂⟩ z ↦ by cases z with | inl z₁ => exact h₁ z₁ | inr z₂ => exact h₂ z₂⟩
    have hL (z₁ : M₁) : φ.Realize (combAssign side v₁ v₂ ∘ Sum.inl)
        (Fin.snoc (combAssign side v₁ v₂ ∘ Sum.inr) (.inl z₁)) ↔
        ∃ k₁, ((disjointDecomp φ (snocSide side false)).θ k₁).Realize (v₂ ∘ toExtDiff side false) ∧
          ((disjointDecomp φ (snocSide side false)).ψ k₁).Realize
            (Sum.elim v₁ (fun _ : Unit ↦ z₁) ∘ toExtSame side false) := by
      have heq := combAssign_snoc_inl side v₁ v₂ z₁
      have h1 : combAssign side v₁ v₂ ∘ Sum.inl =
          combAssign (snocSide side false) (Sum.elim v₁ (fun _ : Unit ↦ z₁) ∘ toExtSame side false)
            (v₂ ∘ toExtDiff side false) ∘ Sum.inl := funext fun a ↦ congr_fun heq (.inl a)
      have h2 : Fin.snoc (combAssign side v₁ v₂ ∘ Sum.inr) (.inl z₁) =
          combAssign (snocSide side false) (Sum.elim v₁ (fun _ : Unit ↦ z₁) ∘ toExtSame side false)
            (v₂ ∘ toExtDiff side false) ∘ Sum.inr := funext fun j ↦ congr_fun heq (.inr j)
      rw [h1, h2, ihL]; exact exists_congr fun _ ↦ and_comm
    have hR (z₂ : M₂) : φ.Realize (combAssign side v₁ v₂ ∘ Sum.inl)
        (Fin.snoc (combAssign side v₁ v₂ ∘ Sum.inr) (.inr z₂)) ↔
        ∃ k₂, ((disjointDecomp φ (snocSide side true)).ψ k₂).Realize (v₁ ∘ toExtDiff side true) ∧
          ((disjointDecomp φ (snocSide side true)).θ k₂).Realize
            (Sum.elim v₂ (fun _ : Unit ↦ z₂) ∘ toExtSame side true) := by
      have heq := combAssign_snoc_inr side v₁ v₂ z₂
      have h1 : combAssign side v₁ v₂ ∘ Sum.inl =
          combAssign (snocSide side true) (v₁ ∘ toExtDiff side true)
            (Sum.elim v₂ (fun _ : Unit ↦ z₂) ∘ toExtSame side true) ∘ Sum.inl :=
        funext fun a ↦ congr_fun heq (.inl a)
      have h2 : Fin.snoc (combAssign side v₁ v₂ ∘ Sum.inr) (.inr z₂) =
          combAssign (snocSide side true) (v₁ ∘ toExtDiff side true)
            (Sum.elim v₂ (fun _ : Unit ↦ z₂) ∘ toExtSame side true) ∘ Sum.inr :=
        funext fun j ↦ congr_fun heq (.inr j)
      rw [h1, h2, ihR]
    rw [hsplit]; simp_rw [hL, hR]
    rw [forall_exists_and_iff_exists_finset, forall_exists_and_iff_exists_finset, Prod.exists]
    simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iSup,
      Formula.realize_iInf, Formula.realize_relabel, Subtype.exists, Subtype.forall]
    refine ⟨fun ⟨⟨J₁, hθ₁, hψ₁⟩, ⟨J₂, hψ₂, hθ₂⟩⟩ ↦
        ⟨J₁, J₂, ⟨⟨fun i ↦ ?_, hψ₂⟩, ⟨hθ₁, fun i ↦ ?_⟩⟩⟩,
      fun ⟨J₁, J₂, ⟨⟨hψ₁, hψ₂⟩, ⟨hθ₁, hθ₂⟩⟩⟩ ↦
        ⟨⟨J₁, hθ₁, fun z₁ ↦ ?_⟩, ⟨J₂, hψ₂, fun z₂ ↦ ?_⟩⟩⟩
    · obtain ⟨k₁, hk₁, hreal⟩ := hψ₁ (i ())
      have hi : (fun a ↦ Sum.elim v₁ i a) = Sum.elim v₁ (fun _ : Unit ↦ i ()) :=
        funext fun a ↦ by cases a with | inl _ => rfl | inr u => cases u; rfl
      exact ⟨k₁, hk₁, hi.symm ▸ hreal⟩
    · obtain ⟨k₂, hk₂, hreal⟩ := hθ₂ (i ())
      have hi : (fun a ↦ Sum.elim v₂ i a) = Sum.elim v₂ (fun _ : Unit ↦ i ()) :=
        funext fun a ↦ by cases a with | inl _ => rfl | inr u => cases u; rfl
      exact ⟨k₂, hk₂, hi.symm ▸ hreal⟩
    · obtain ⟨k₁, hk₁, hreal⟩ := hψ₁ (fun _ ↦ z₁); exact ⟨k₁, hk₁, hreal⟩
    · obtain ⟨k₂, hk₂, hreal⟩ := hθ₂ (fun _ ↦ z₂); exact ⟨k₂, hk₂, hreal⟩
/-- Syntactic Feferman-Vaught formula decomposition for binary disjoint unions: every formula in
`binaryDisjointUnionLang L₁ L₂` over partitioned free variables `α₁ ⊕ α₂` is uniformly equivalent
to a finite disjunction `∃ k : Fin m, (ψ k).Realize v₁ ∧ (θ k).Realize v₂`. -/
theorem exists_formula_decomp_disjointUnion {α₁ α₂ : Type*}
    (φ : (binaryDisjointUnionLang L₁ L₂).Formula (α₁ ⊕ α₂)) :
    ∃ (m : ℕ) (ψ : Fin m → L₁.Formula α₁) (θ : Fin m → L₂.Formula α₂),
      ∀ (N₁ : Type w₁) (N₂ : Type w₂) [L₁.Structure N₁] [L₂.Structure N₂]
        (v₁ : α₁ → N₁) (v₂ : α₂ → N₂),
        φ.Realize (Sum.elim (Sum.inl ∘ v₁) (Sum.inr ∘ v₂)) ↔
          ∃ k : Fin m, (ψ k).Realize v₁ ∧ (θ k).Realize v₂ := by
  let side : (α₁ ⊕ α₂) ⊕ Fin 0 → Bool
    | .inl (.inl _) => false | .inl (.inr _) => true | .inr j => j.elim0
  let d := disjointDecomp φ side
  let g₁ : {x : (α₁ ⊕ α₂) ⊕ Fin 0 // side x = false} → α₁
    | ⟨.inl (.inl a₁), _⟩ => a₁ | ⟨.inl (.inr _), h⟩ => Bool.noConfusion h | ⟨.inr j, _⟩ => j.elim0
  let g₂ : {x : (α₁ ⊕ α₂) ⊕ Fin 0 // side x = true} → α₂
    | ⟨.inl (.inl _), h⟩ => Bool.noConfusion h | ⟨.inl (.inr a₂), _⟩ => a₂ | ⟨.inr j, _⟩ => j.elim0
  refine ⟨d.m, fun k ↦ (d.ψ k).relabel g₁, fun k ↦ (d.θ k).relabel g₂, fun N₁ N₂ _ _ v₁ v₂ ↦ ?_⟩
  have hsound := disjointDecomp_sound (M₁ := N₁) (M₂ := N₂) φ side (v₁ ∘ g₁) (v₂ ∘ g₂)
  have hcomb1 : combAssign side (v₁ ∘ g₁) (v₂ ∘ g₂) ∘ Sum.inl =
      Sum.elim (Sum.inl ∘ v₁) (Sum.inr ∘ v₂) := by ext (a₁ | a₂) <;> rfl
  have hcomb2 : combAssign side (v₁ ∘ g₁) (v₂ ∘ g₂) ∘ Sum.inr = default := funext fun j ↦ j.elim0
  rw [hcomb1, hcomb2] at hsound
  refine hsound.trans (exists_congr fun k ↦ ?_)
  rw [Formula.realize_relabel, Formula.realize_relabel]
end FormulaDecomposition

section ClosuresAndTypes
private lemma definable₁_swap_of_definable₁ {N₁ : Type w₁} {N₂ : Type w₂}
    {L₁' : Language.{u₁, v₁}} {L₂' : Language.{u₂, v₂}} [L₁'.Structure N₁] [L₂'.Structure N₂]
    {S D : Set (N₁ ⊕ N₂)} (hD : S.Definable₁ (binaryDisjointUnionLang L₁' L₂') D) :
    (Sum.swap ⁻¹' S).Definable₁ (binaryDisjointUnionLang L₂' L₁') (Sum.swap ⁻¹' D) := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hD ⊢; obtain ⟨φ, hφ⟩ := hD
  let e : ↥S ⊕ Fin 1 → ↥(Sum.swap ⁻¹' S) ⊕ Fin 1 := Sum.map (fun a ↦ ⟨a.1.swap, by simp [a.2]⟩) id
  refine ⟨Formula.relabel e (swapBoundedFormula φ), Set.ext fun v ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
  have hmem := Set.ext_iff.mp hφ (Sum.swap ∘ v)
  simp only [Set.mem_ofPred_eq, Function.comp_apply] at hmem
  have hcomp : Sum.elim (Subtype.val : ↥(Sum.swap ⁻¹' S) → N₂ ⊕ N₁) v ∘ e =
      Sum.swap ∘ Sum.elim (Subtype.val : ↥S → N₁ ⊕ N₂) (Sum.swap ∘ v) := by
    ext (_ | _) <;> simp [e]
  have hin : (Sum.swap ∘ (default : Fin 0 → N₁ ⊕ N₂)) = default := funext fun j ↦ j.elim0
  rw [hcomp, Formula.Realize, ← hin, realize_swapBoundedFormula]; exact hmem
private lemma definable₁_image_inl_of_definable₁ {N₁ : Type w₁} {N₂ : Type w₂}
    {L₁' : Language.{u₁, v₁}} {L₂' : Language.{u₂, v₂}}
    [L₁'.IsRelational] [L₁'.Structure N₁] [L₂'.Structure N₂]
    {S : Set (N₁ ⊕ N₂)} {D₁ : Set N₁} (hD₁ : (Sum.inl ⁻¹' S).Definable₁ L₁' D₁) :
    S.Definable₁ (binaryDisjointUnionLang L₁' L₂') (Sum.inl '' D₁) := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hD₁ ⊢; obtain ⟨ψ, hψ⟩ := hD₁
  let inc : ↥(Sum.inl ⁻¹' S) → ↥S := fun a₁ ↦ ⟨.inl a₁.1, a₁.2⟩
  refine ⟨(domPred L₁' L₂' false).formula ![Term.var (Sum.inr 0)] ⊓
      Formula.relabel (Sum.map inc id) (liftInlBoundedFormula L₂' ψ), Set.ext fun v ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Formula.realize_inf, Formula.realize_rel, Matrix.cons_val_fin_one,
    Term.realize_var, Sum.elim_inr, binaryDisjointUnionStructure_relMap_domPred_false,
    Formula.realize_relabel]
  cases hv0 : v 0 with
  | inl x₁ =>
    have hcomp : Sum.elim (Subtype.val : ↥S → N₁ ⊕ N₂) v ∘ Sum.map inc id =
        Sum.inl ∘ Sum.elim (Subtype.val : ↥(Sum.inl ⁻¹' S) → N₁) ![x₁] := by
      ext (a₁ | i); · rfl
      · simp [Subsingleton.elim i 0, hv0]
    have hinl : ((Sum.inl : N₁ → N₁ ⊕ N₂) ∘ (default : Fin 0 → N₁)) = default :=
      funext fun j ↦ j.elim0
    rw [hcomp, Sum.inl_injective.mem_set_image, Formula.Realize, ← hinl,
      realize_liftInlBoundedFormula]
    have hx := Set.ext_iff.mp hψ ![x₁]
    simp only [Set.mem_ofPred_eq, Matrix.cons_val_fin_one] at hx
    exact ⟨fun hx₁ ↦ ⟨rfl, hx.mp hx₁⟩, fun ⟨_, h⟩ ↦ hx.mpr h⟩
  | inr _ => simp
private lemma definable₁_image_inr_of_definable₁ [L₂.IsRelational]
    [L₁.Structure M₁] [L₂.Structure M₂] {S : Set (M₁ ⊕ M₂)} {D₂ : Set M₂}
    (hD₂ : (Sum.inr ⁻¹' S).Definable₁ L₂ D₂) :
    S.Definable₁ (binaryDisjointUnionLang L₁ L₂) (Sum.inr '' D₂) := by
  have h2 := definable₁_swap_of_definable₁
    (definable₁_image_inl_of_definable₁ (L₂' := L₁) (S := Sum.swap ⁻¹' S) hD₂)
  rwa [show Sum.swap ⁻¹' (Sum.swap ⁻¹' S) = S by ext (_ | _) <;> simp,
    show Sum.swap ⁻¹' (Sum.inl '' D₂ : Set (M₂ ⊕ M₁)) = Sum.inr '' D₂ by ext (_ | _) <;> simp]
    at h2
/-- Elements in distinct components of `M₁ ⊕ M₂` never realize the same `1`-type over `S`. -/
theorem not_sameTypeOver_disjointUnion_inl_inr [L₁.IsRelational]
    [L₁.Structure M₁] [L₂.Structure M₂] (S : Set (M₁ ⊕ M₂)) (a₁ : M₁) (b₂ : M₂) :
    ¬ (binaryDisjointUnionLang L₁ L₂).SameTypeOver S (.inl a₁) (.inr b₂) := by
  rw [sameTypeOver_iff_forall_definable₁]; intro h
  rcases (h _ (definable₁_image_inl_of_definable₁ (D₁ := Set.univ) Set.definable_univ)).mp
      ⟨a₁, trivial, rfl⟩ with ⟨_, _, hcon⟩
  simp at hcon
/-- Elements in distinct components (`inr` vs `inl`) never realize the same `1`-type over `S`. -/
theorem not_sameTypeOver_disjointUnion_inr_inl [L₁.IsRelational]
    [L₁.Structure M₁] [L₂.Structure M₂] (S : Set (M₁ ⊕ M₂)) (a₂ : M₂) (b₁ : M₁) :
    ¬ (binaryDisjointUnionLang L₁ L₂).SameTypeOver S (.inr a₂) (.inl b₁) :=
  fun h ↦ not_sameTypeOver_disjointUnion_inl_inr S b₁ a₂ h.symm
variable [L₁.Structure M₁] [L₂.Structure M₂]
private lemma definable₁_preimage_inl_of_definable₁ {N₁ : Type w₁} {N₂ : Type w₂}
    {L₁' : Language.{u₁, v₁}} {L₂' : Language.{u₂, v₂}} [L₁'.Structure N₁] [L₂'.Structure N₂]
    {S D : Set (N₁ ⊕ N₂)} (hD : S.Definable₁ (binaryDisjointUnionLang L₁' L₂') D) :
    (Sum.inl ⁻¹' S).Definable₁ L₁' (Sum.inl ⁻¹' D) := by
  classical
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hD ⊢; obtain ⟨φ, hφ⟩ := hD
  let g : ↥S ⊕ Fin 1 → (↥(Sum.inl ⁻¹' S) ⊕ Fin 1) ⊕ ↥(Sum.inr ⁻¹' S)
    | .inl ⟨.inl a₁, ha₁⟩ => .inl (.inl ⟨a₁, ha₁⟩)
    | .inl ⟨.inr a₂, ha₂⟩ => .inr ⟨a₂, ha₂⟩
    | .inr i => .inl (.inr i)
  obtain ⟨m, ψ, θ, hdecomp⟩ := exists_formula_decomp_disjointUnion (φ.relabel g)
  refine ⟨Formula.iSup fun k : {k : Fin m // (θ k).Realize Subtype.val} ↦ ψ k.1,
    Set.ext fun v₁ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Formula.realize_iSup, Subtype.exists]
  have hmem := Set.ext_iff.mp hφ (Sum.inl ∘ v₁); simp only [Set.mem_ofPred_eq] at hmem
  have hcomp : Sum.elim (Sum.inl ∘ Sum.elim (Subtype.val : ↥(Sum.inl ⁻¹' S) → N₁) v₁)
      (Sum.inr ∘ (Subtype.val : ↥(Sum.inr ⁻¹' S) → N₂)) ∘ g =
      Sum.elim (Subtype.val : ↥S → N₁ ⊕ N₂) (Sum.inl ∘ v₁) := by ext (⟨_ | _, _⟩ | _) <;> rfl
  have hd := hdecomp N₁ N₂ (Sum.elim Subtype.val v₁) Subtype.val
  rw [Formula.realize_relabel, hcomp] at hd
  exact hmem.trans (hd.trans ⟨fun ⟨k, hψk, hθk⟩ ↦ ⟨k, hθk, hψk⟩,
    fun ⟨k, hθk, hψk⟩ ↦ ⟨k, hψk, hθk⟩⟩)
private lemma definable₁_preimage_inr_of_definable₁ {S D : Set (M₁ ⊕ M₂)}
    (hD : S.Definable₁ (binaryDisjointUnionLang L₁ L₂) D) :
    (Sum.inr ⁻¹' S).Definable₁ L₂ (Sum.inr ⁻¹' D) :=
  definable₁_preimage_inl_of_definable₁ (definable₁_swap_of_definable₁ hD)
/-- Definable closure membership of `Sum.inl a₁` in `M₁ ⊕ M₂` reduces to `L₁.dcl M₁`. -/
theorem mem_dcl_disjointUnion_inl_iff [L₁.IsRelational] (S : Set (M₁ ⊕ M₂)) (a₁ : M₁) :
    Sum.inl a₁ ∈ (binaryDisjointUnionLang L₁ L₂).dcl (M₁ ⊕ M₂) S ↔
      a₁ ∈ L₁.dcl M₁ (Sum.inl ⁻¹' S) := by
  rw [mem_dcl_iff, mem_dcl_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    simpa [Set.image_singleton] using definable₁_image_inl_of_definable₁ (L₂' := L₂) (S := S) h⟩
  have hpre := definable₁_preimage_inl_of_definable₁ h
  rwa [show Sum.inl ⁻¹' ({Sum.inl a₁} : Set (M₁ ⊕ M₂)) = {a₁} by ext; simp] at hpre
/-- Definable closure membership of `Sum.inr a₂` in `M₁ ⊕ M₂` reduces to `L₂.dcl M₂`. -/
theorem mem_dcl_disjointUnion_inr_iff [L₂.IsRelational] (S : Set (M₁ ⊕ M₂)) (a₂ : M₂) :
    Sum.inr a₂ ∈ (binaryDisjointUnionLang L₁ L₂).dcl (M₁ ⊕ M₂) S ↔
      a₂ ∈ L₂.dcl M₂ (Sum.inr ⁻¹' S) := by
  rw [mem_dcl_iff, mem_dcl_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    simpa [Set.image_singleton] using
      definable₁_image_inr_of_definable₁ (L₁ := L₁) (M₁ := M₁) (S := S) h⟩
  have hpre := definable₁_preimage_inr_of_definable₁ h
  rwa [show Sum.inr ⁻¹' ({Sum.inr a₂} : Set (M₁ ⊕ M₂)) = {a₂} by ext; simp] at hpre
/-- Syntactic rigidity of `M₁ ⊕ M₂` over `S` decomposes componentwise. -/
theorem isSyntacticallyRigidOver_disjointUnion_iff [L₁.IsRelational] [L₂.IsRelational]
    (S : Set (M₁ ⊕ M₂)) :
    IsSyntacticallyRigidOver (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) S ↔
      IsSyntacticallyRigidOver L₁ M₁ (Sum.inl ⁻¹' S) ∧
        IsSyntacticallyRigidOver L₂ M₂ (Sum.inr ⁻¹' S) := by
  simp only [isSyntacticallyRigidOver_iff, Set.eq_univ_iff_forall]
  exact ⟨fun h ↦ ⟨fun a₁ ↦ (mem_dcl_disjointUnion_inl_iff S a₁).mp (h (.inl a₁)),
      fun a₂ ↦ (mem_dcl_disjointUnion_inr_iff S a₂).mp (h (.inr a₂))⟩,
    fun ⟨h₁, h₂⟩ z ↦ by cases z with
      | inl a₁ => exact (mem_dcl_disjointUnion_inl_iff S a₁).mpr (h₁ a₁)
      | inr a₂ => exact (mem_dcl_disjointUnion_inr_iff S a₂).mpr (h₂ a₂)⟩
/-- `s`-rigidity of `M₁ ⊕ M₂` over `S` decomposes componentwise. -/
theorem isRigidOver_disjointUnion_iff [L₁.IsRelational] [L₂.IsRelational]
    (s : RigidityMode) (S : Set (M₁ ⊕ M₂)) :
    IsRigidOver (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) s S ↔
      IsRigidOver L₁ M₁ s (Sum.inl ⁻¹' S) ∧ IsRigidOver L₂ M₂ s (Sum.inr ⁻¹' S) := by
  cases s
  · simp only [isRigidOver_sem]; exact isSemanticallyRigidOver_disjointUnion_iff S
  · simp only [isRigidOver_synt]; exact isSyntacticallyRigidOver_disjointUnion_iff S
/-- Absolute `s`-rigidity of `M₁ ⊕ M₂` holds if and only if both `M₁` and `M₂` are `s`-rigid. -/
theorem isRigid_disjointUnion_iff [L₁.IsRelational] [L₂.IsRelational] (s : RigidityMode) :
    IsRigid (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) s ↔
      IsRigid L₁ M₁ s ∧ IsRigid L₂ M₂ s := by
  simpa [isRigid_iff] using isRigidOver_disjointUnion_iff s (∅ : Set (M₁ ⊕ M₂))
/-- Complete `1`-type equality of `Sum.inl a₁` and `Sum.inl b₁` over `S` in `M₁ ⊕ M₂`. -/
theorem sameTypeOver_disjointUnion_inl_iff [L₁.IsRelational] (S : Set (M₁ ⊕ M₂)) (a₁ b₁ : M₁) :
    (binaryDisjointUnionLang L₁ L₂).SameTypeOver S (.inl a₁) (.inl b₁) ↔
      L₁.SameTypeOver (Sum.inl ⁻¹' S) a₁ b₁ := by
  rw [sameTypeOver_iff_forall_definable₁, sameTypeOver_iff_forall_definable₁]
  refine ⟨fun h D₁ hD₁ ↦ ?_,
    fun h D hD ↦ h (Sum.inl ⁻¹' D) (definable₁_preimage_inl_of_definable₁ hD)⟩
  simpa [Sum.inl_injective.mem_set_image] using
    h (Sum.inl '' D₁) (definable₁_image_inl_of_definable₁ hD₁)
/-- Complete `1`-type equality of `Sum.inr a₂` and `Sum.inr b₂` over `S` in `M₁ ⊕ M₂`. -/
theorem sameTypeOver_disjointUnion_inr_iff [L₂.IsRelational] (S : Set (M₁ ⊕ M₂)) (a₂ b₂ : M₂) :
    (binaryDisjointUnionLang L₁ L₂).SameTypeOver S (.inr a₂) (.inr b₂) ↔
      L₂.SameTypeOver (Sum.inr ⁻¹' S) a₂ b₂ := by
  rw [sameTypeOver_iff_forall_definable₁, sameTypeOver_iff_forall_definable₁]
  refine ⟨fun h D₂ hD₂ ↦ ?_,
    fun h D hD ↦ h (Sum.inr ⁻¹' D) (definable₁_preimage_inr_of_definable₁ hD)⟩
  simpa [Sum.inr_injective.mem_set_image] using
    h (Sum.inr '' D₂) (definable₁_image_inr_of_definable₁ hD₂)
/-- Algebraic closure membership of `Sum.inl a₁` in `M₁ ⊕ M₂` reduces to `L₁.acl M₁`. -/
theorem mem_acl_disjointUnion_inl_iff [L₁.IsRelational] (S : Set (M₁ ⊕ M₂)) (a₁ : M₁) :
    Sum.inl a₁ ∈ (binaryDisjointUnionLang L₁ L₂).acl (M₁ ⊕ M₂) S ↔
      a₁ ∈ L₁.acl M₁ (Sum.inl ⁻¹' S) := by
  rw [mem_acl_iff, mem_acl_iff]
  exact ⟨fun ⟨D, hD, hfin, ha⟩ ↦ ⟨Sum.inl ⁻¹' D, definable₁_preimage_inl_of_definable₁ hD,
      hfin.preimage Sum.inl_injective.injOn, ha⟩,
    fun ⟨D₁, hD₁, hfin₁, ha₁⟩ ↦ ⟨Sum.inl '' D₁, definable₁_image_inl_of_definable₁ hD₁,
      hfin₁.image Sum.inl, ⟨a₁, ha₁, rfl⟩⟩⟩
/-- Algebraic closure membership of `Sum.inr a₂` in `M₁ ⊕ M₂` reduces to `L₂.acl M₂`. -/
theorem mem_acl_disjointUnion_inr_iff [L₂.IsRelational] (S : Set (M₁ ⊕ M₂)) (a₂ : M₂) :
    Sum.inr a₂ ∈ (binaryDisjointUnionLang L₁ L₂).acl (M₁ ⊕ M₂) S ↔
      a₂ ∈ L₂.acl M₂ (Sum.inr ⁻¹' S) := by
  rw [mem_acl_iff, mem_acl_iff]
  exact ⟨fun ⟨D, hD, hfin, ha⟩ ↦ ⟨Sum.inr ⁻¹' D, definable₁_preimage_inr_of_definable₁ hD,
      hfin.preimage Sum.inr_injective.injOn, ha⟩,
    fun ⟨D₂, hD₂, hfin₂, ha₂⟩ ↦ ⟨Sum.inr '' D₂, definable₁_image_inr_of_definable₁ hD₂,
      hfin₂.image Sum.inr, ⟨a₂, ha₂, rfl⟩⟩⟩
end ClosuresAndTypes
end AutAndDecomposition

/-! ### 3. Theorem 4.1: Rigidity Degrees of Binary Disjoint Unions and Erratum Counterexamples -/

section Theorem41
universe u₁ v₁ u₂ v₂ w₁ w₂

section GeneralFormulas
variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {M₁ : Type w₁} {M₂ : Type w₂}
  [L₁.IsRelational] [L₂.IsRelational] [L₁.Structure M₁] [L₂.Structure M₂]
private lemma encard_image_inl_union_image_inr {N₁ : Type w₁} {N₂ : Type w₂}
    (A₁ : Set N₁) (A₂ : Set N₂) :
    ((Sum.inl '' A₁ : Set (N₁ ⊕ N₂)) ∪ Sum.inr '' A₂).encard = A₁.encard + A₂.encard := by
  have hdisj : Disjoint (Sum.inl '' A₁ : Set (N₁ ⊕ N₂)) (Sum.inr '' A₂) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; simp at h
  rw [Set.encard_union_eq hdisj, Sum.inl_injective.encard_image, Sum.inr_injective.encard_image]
private lemma encard_disjointUnion_eq {N₁ : Type w₁} {N₂ : Type w₂} (S : Set (N₁ ⊕ N₂)) :
    S.encard = (Sum.inl ⁻¹' S).encard + (Sum.inr ⁻¹' S).encard := by
  conv_lhs => rw [show S = (Sum.inl '' (Sum.inl ⁻¹' S)) ∪ (Sum.inr '' (Sum.inr ⁻¹' S)) by
    ext (_ | _) <;> simp]
  exact encard_image_inl_union_image_inr _ _
private lemma preimage_inl_union {N₁ : Type w₁} {N₂ : Type w₂} (A₁ : Set N₁) (A₂ : Set N₂) :
    Sum.inl ⁻¹' ((Sum.inl '' A₁ : Set (N₁ ⊕ N₂)) ∪ Sum.inr '' A₂) = A₁ := by ext x₁; simp
private lemma preimage_inr_union {N₁ : Type w₁} {N₂ : Type w₂} (A₁ : Set N₁) (A₂ : Set N₂) :
    Sum.inr ⁻¹' ((Sum.inl '' A₁ : Set (N₁ ⊕ N₂)) ∪ Sum.inr '' A₂) = A₂ := by ext x₂; simp
private lemma rigidityDeg_disjointUnion_swap (q : RigidityQuantifier) (s : RigidityMode) :
    rigidityDeg (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) q s =
      rigidityDeg (binaryDisjointUnionLang L₂ L₁) (M₂ ⊕ M₁) q s := by
  have hiff (n : ℕ) : IsNRigid (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) q s n ↔
      IsNRigid (binaryDisjointUnionLang L₂ L₁) (M₂ ⊕ M₁) q s n := by
    have hset (S : Set (M₁ ⊕ M₂)) :
        IsRigidOver (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) s S ↔
          IsRigidOver (binaryDisjointUnionLang L₂ L₁) (M₂ ⊕ M₁) s (Sum.swap ⁻¹' S) := by
      rw [isRigidOver_disjointUnion_iff, isRigidOver_disjointUnion_iff, and_comm]; rfl
    have henc₁ (S : Set (M₁ ⊕ M₂)) : (Sum.swap ⁻¹' S).encard = S.encard := by
      rw [← (_root_.Equiv.sumComm M₂ M₁).injective.encard_image (Sum.swap ⁻¹' S)]
      congr 1; ext (_ | _) <;> simp
    have henc₂ (T : Set (M₂ ⊕ M₁)) : (Sum.swap ⁻¹' T).encard = T.encard := by
      rw [← (_root_.Equiv.sumComm M₁ M₂).injective.encard_image (Sum.swap ⁻¹' T)]
      congr 1; ext (_ | _) <;> simp
    cases q
    · simp only [isNRigid_forallQ]
      exact ⟨fun h T hT ↦ by
          simpa [Set.preimage_preimage] using (hset _).mp (h _ ((henc₂ T).trans hT)),
        fun h S hS ↦ (hset S).mpr (h _ ((henc₁ S).trans hS))⟩
    · simp only [isNRigid_existsQ]
      exact ⟨fun ⟨S, hS, hr⟩ ↦ ⟨Sum.swap ⁻¹' S, (henc₁ S).trans hS, (hset S).mp hr⟩,
        fun ⟨T, hT, hr⟩ ↦ ⟨Sum.swap ⁻¹' T, (henc₂ T).trans hT,
          (hset _).mpr (by simpa [Set.preimage_preimage] using hr)⟩⟩
  simp only [rigidityDeg_def, hiff]

/-- Additive law for existential rigidity degrees of a binary disjoint union. -/
theorem th_dis_existsQ (s : RigidityMode) :
    rigidityDeg (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) .existsQ s =
      rigidityDeg L₁ M₁ .existsQ s + rigidityDeg L₂ M₂ .existsQ s := by
  refine le_antisymm ?_ ?_
  · by_cases h₁ : rigidityDeg L₁ M₁ .existsQ s = ⊤
    · rw [h₁, top_add]; exact le_top
    · by_cases h₂ : rigidityDeg L₂ M₂ .existsQ s = ⊤
      · rw [h₂, add_top]; exact le_top
      · obtain ⟨n₁, hn₁⟩ := ENat.ne_top_iff_exists.mp h₁
        obtain ⟨n₂, hn₂⟩ := ENat.ne_top_iff_exists.mp h₂
        obtain ⟨A₁, hA₁, hr₁⟩ :=
          (isNRigid_existsQ s n₁).mp (isNRigid_of_rigidityDeg_eq_nat hn₁.symm)
        obtain ⟨A₂, hA₂, hr₂⟩ :=
          (isNRigid_existsQ s n₂).mp (isNRigid_of_rigidityDeg_eq_nat hn₂.symm)
        rw [← hn₁, ← hn₂, ← Nat.cast_add]
        refine rigidityDeg_le_of_isNRigid ((isNRigid_existsQ s (n₁ + n₂)).mpr
          ⟨(Sum.inl '' A₁) ∪ (Sum.inr '' A₂), ?_, ?_⟩)
        · rw [encard_image_inl_union_image_inr, hA₁, hA₂, Nat.cast_add]
        · rw [isRigidOver_disjointUnion_iff, preimage_inl_union, preimage_inr_union]
          exact ⟨hr₁, hr₂⟩
  · by_cases h : rigidityDeg (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) .existsQ s = ⊤
    · rw [h]; exact le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
      obtain ⟨S, hS, hr⟩ := (isNRigid_existsQ s n).mp (isNRigid_of_rigidityDeg_eq_nat hn.symm)
      obtain ⟨hr₁, hr₂⟩ := (isRigidOver_disjointUnion_iff s S).mp hr
      have hsum := (encard_disjointUnion_eq S).symm.trans hS
      obtain ⟨n₁, hn₁⟩ := ENat.ne_top_iff_exists.mp
        (fun ht ↦ ENat.natCast_ne_top n (by rw [← hsum, ht, top_add]) : (Sum.inl ⁻¹' S).encard ≠ ⊤)
      obtain ⟨n₂, hn₂⟩ := ENat.ne_top_iff_exists.mp
        (fun ht ↦ ENat.natCast_ne_top n (by rw [← hsum, ht, add_top]) : (Sum.inr ⁻¹' S).encard ≠ ⊤)
      have hd₁ := rigidityDeg_le_of_isNRigid ((isNRigid_existsQ s n₁).mpr ⟨_, hn₁.symm, hr₁⟩)
      have hd₂ := rigidityDeg_le_of_isNRigid ((isNRigid_existsQ s n₂).mpr ⟨_, hn₂.symm, hr₂⟩)
      rw [← hn]; exact (add_le_add hd₁ hd₂).trans_eq (by rw [hn₁, hn₂, ← hsum])
/-- Finiteness characterization for existential rigidity degrees of `M₁ ⊕ M₂`. -/
theorem th_dis_existsQ_lt_top_iff (s : RigidityMode) :
    rigidityDeg (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) .existsQ s < ⊤ ↔
      rigidityDeg L₁ M₁ .existsQ s < ⊤ ∧ rigidityDeg L₂ M₂ .existsQ s < ⊤ := by
  simp only [th_dis_existsQ, lt_top_iff_ne_top, ne_eq, ENat.add_eq_top, not_or]
/-- Universal `s`-rigidity degree `0` characterization for `M₁ ⊕ M₂`. -/
theorem th_dis_forallQ_eq_zero_iff (s : RigidityMode) :
    rigidityDeg (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) .forallQ s = 0 ↔
      rigidityDeg L₁ M₁ .forallQ s = 0 ∧ rigidityDeg L₂ M₂ .forallQ s = 0 := by
  rw [rigidityDeg_eq_zero_iff, rigidityDeg_eq_zero_iff, rigidityDeg_eq_zero_iff,
    isRigid_disjointUnion_iff]
private lemma isRigidOver_of_branch_le {L' : Language.{u₁, v₁}} {N : Type w₁} (Y : Type w₂)
    [L'.Structure N] (s : RigidityMode) {K n₁ n₂ : ℕ}
    {A₁ : Set N} {A₂ : Set Y} (hn₁ : (n₁ : ℕ∞) = A₁.encard) (hn₂ : (n₂ : ℕ∞) = A₂.encard)
    (hsum : n₁ + n₂ = K)
    (hc : (if rigidityDeg L' N .forallQ s = 0 then 0
      else (Set.univ : Set Y).encard + rigidityDeg L' N .forallQ s) ≤ K) :
    IsRigidOver L' N s A₁ := by
  set d := rigidityDeg L' N .forallQ s
  by_cases hd : d = 0
  · exact ((isRigid_iff s).mp (rigidityDeg_eq_zero_iff.mp hd)).mono (Set.empty_subset _)
  · have hc' : (Set.univ : Set Y).encard + d ≤ K := by simpa [hd] using hc
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (fun ht ↦
      ENat.natCast_ne_top K (top_unique (by rw [← top_add (a := d), ← ht]; exact hc')) :
      (Set.univ : Set Y).encard ≠ ⊤)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (fun ht ↦
      ENat.natCast_ne_top K (top_unique (by rw [← add_top (a := _), ← ht]; exact hc')) : d ≠ ⊤)
    have hle_sum : m + k ≤ K :=
      (Nat.cast_le (α := ℕ∞)).mp (by rw [Nat.cast_add, hm, hk]; exact hc')
    have hn₂_le : n₂ ≤ m :=
      (Nat.cast_le (α := ℕ∞)).mp (by rw [hn₂, hm]; exact Set.encard_le_encard (Set.subset_univ _))
    exact (isNRigid_forallQ s n₁).mp
      ((isNRigid_of_rigidityDeg_eq_nat hk.symm).mono_forallQ (by omega)) _ hn₁.symm

private lemma forallQ_branch_le {L₁' : Language.{u₁, v₁}} {L₂' : Language.{u₂, v₂}}
    {N₁ : Type w₁} {N₂ : Type w₂}
    [L₁'.IsRelational] [L₂'.IsRelational] [L₁'.Structure N₁] [L₂'.Structure N₂]
    (s : RigidityMode) :
    (if rigidityDeg L₁' N₁ .forallQ s = 0 then 0
      else (Set.univ : Set N₂).encard + rigidityDeg L₁' N₁ .forallQ s) ≤
      rigidityDeg (binaryDisjointUnionLang L₁' L₂') (N₁ ⊕ N₂) .forallQ s := by
  set d₁ := rigidityDeg L₁' N₁ .forallQ s
  by_cases hd₁ : d₁ = 0
  · simp [hd₁]
  · simp only [hd₁, ↓reduceIte]
    by_cases htop : rigidityDeg (binaryDisjointUnionLang L₁' L₂') (N₁ ⊕ N₂) .forallQ s = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      have hrig_n := isNRigid_of_rigidityDeg_eq_nat hn.symm
      rw [← hn]; by_contra! hlt
      by_cases hm₂ : (n : ℕ∞) ≤ (Set.univ : Set N₂).encard
      · obtain ⟨A₂, _, hA₂⟩ := Set.exists_subset_encard_eq hm₂
        have hS : (Sum.inr '' A₂ : Set (N₁ ⊕ N₂)).encard = n :=
          (Sum.inr_injective.encard_image A₂).trans hA₂
        have hr := (isRigidOver_disjointUnion_iff s _).mp ((isNRigid_forallQ s n).mp hrig_n _ hS)
        rw [show Sum.inl ⁻¹' (Sum.inr '' A₂ : Set (N₁ ⊕ N₂)) = ∅ by ext; simp] at hr
        exact hd₁ (rigidityDeg_eq_zero_iff.mpr ((isRigid_iff s).mpr hr.1))
      · push Not at hm₂; obtain ⟨m₂, hm₂_eq⟩ := ENat.ne_top_iff_exists.mp hm₂.ne_top
        have hm₂_lt : m₂ < n := (Nat.cast_lt (α := ℕ∞)).mp (hm₂_eq ▸ hm₂)
        let k := n - m₂
        have hnk : (n : ℕ∞) = (m₂ : ℕ∞) + (k : ℕ∞) := by norm_cast; omega
        have hk_lt : (k : ℕ∞) < d₁ := by
          by_contra! hle; exact not_le_of_gt hlt (hnk ▸ hm₂_eq ▸ add_le_add_right hle _)
        have hnot_k : ¬ IsNRigid L₁' N₁ .forallQ s k :=
          fun hk ↦ not_le_of_gt hk_lt (rigidityDeg_le_of_isNRigid hk)
        rw [isNRigid_forallQ] at hnot_k; push Not at hnot_k; obtain ⟨A₁, hA₁, hnr₁⟩ := hnot_k
        let S : Set (N₁ ⊕ N₂) := (Sum.inl '' A₁) ∪ (Sum.inr '' (Set.univ : Set N₂))
        have hS : S.encard = n := by
          rw [encard_image_inl_union_image_inr, hA₁, ← hm₂_eq, add_comm, ← hnk]
        have hr := (isRigidOver_disjointUnion_iff s S).mp ((isNRigid_forallQ s n).mp hrig_n S hS)
        rw [preimage_inl_union] at hr; exact hnr₁ hr.1
/-- Exact universal `s`-rigidity degree formula for `M₁ ⊕ M₂`, guarding zero-degree components. -/
theorem th_dis_forallQ_eq (s : RigidityMode) :
    let d₁ := rigidityDeg L₁ M₁ .forallQ s; let d₂ := rigidityDeg L₂ M₂ .forallQ s
    let c₁ := if d₁ = 0 then 0 else (Set.univ : Set M₂).encard + d₁
    let c₂ := if d₂ = 0 then 0 else (Set.univ : Set M₁).encard + d₂
    rigidityDeg (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) .forallQ s = max c₁ c₂ := by
  dsimp only
  set c₁ : ℕ∞ := if rigidityDeg L₁ M₁ .forallQ s = 0 then 0
    else (Set.univ : Set M₂).encard + rigidityDeg L₁ M₁ .forallQ s
  set c₂ : ℕ∞ := if rigidityDeg L₂ M₂ .forallQ s = 0 then 0
    else (Set.univ : Set M₁).encard + rigidityDeg L₂ M₂ .forallQ s
  refine le_antisymm ?_ (max_le (forallQ_branch_le s)
    (rigidityDeg_disjointUnion_swap (L₁ := L₁) (L₂ := L₂) (M₁ := M₁) (M₂ := M₂) .forallQ s ▸
      forallQ_branch_le s))
  by_cases htop : max c₁ c₂ = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.mp htop; rw [← hK]
    refine rigidityDeg_le_of_isNRigid ((isNRigid_forallQ s K).mpr fun S hS ↦ ?_)
    have hsum := (encard_disjointUnion_eq S).symm.trans hS
    obtain ⟨n₁, hn₁⟩ := ENat.ne_top_iff_exists.mp
      (fun ht ↦ ENat.natCast_ne_top K (by rw [← hsum, ht, top_add]) : (Sum.inl ⁻¹' S).encard ≠ ⊤)
    obtain ⟨n₂, hn₂⟩ := ENat.ne_top_iff_exists.mp
      (fun ht ↦ ENat.natCast_ne_top K (by rw [← hsum, ht, add_top]) : (Sum.inr ⁻¹' S).encard ≠ ⊤)
    have hn_eq : n₁ + n₂ = K := (Nat.cast_inj (R := ℕ∞)).mp (by rw [Nat.cast_add, hn₁, hn₂, hsum])
    exact (isRigidOver_disjointUnion_iff s S).mpr
      ⟨isRigidOver_of_branch_le M₂ s hn₁ hn₂ hn_eq (hK ▸ le_max_left c₁ c₂),
       isRigidOver_of_branch_le M₁ s hn₂ hn₁ (add_comm n₂ n₁ ▸ hn_eq) (hK ▸ le_max_right c₁ c₂)⟩
private lemma branch_lt_top_iff {X : Type*} (d : ℕ∞) :
    (if d = 0 then 0 else (Set.univ : Set X).encard + d) < ⊤ ↔ 0 < d → d < ⊤ ∧ Finite X := by
  by_cases hd : d = 0
  · simp [hd]
  · have hpos : 0 < d := pos_iff_ne_zero.mpr hd; simp only [hd, ↓reduceIte]
    rw [lt_top_iff_ne_top, ne_eq, ENat.add_eq_top, not_or, ← ne_eq, ← ne_eq,
      ← lt_top_iff_ne_top, ← lt_top_iff_ne_top, Set.encard_lt_top_iff, Set.finite_univ_iff]
    exact ⟨fun ⟨hX, hd'⟩ _ ↦ ⟨hd', hX⟩, fun h ↦ ⟨(h hpos).2, (h hpos).1⟩⟩
/-- Necessary and sufficient condition for `rigidityDeg (M₁ ⊕ M₂) .forallQ s < ⊤`. -/
theorem th_dis_forallQ_lt_top_iff (s : RigidityMode) :
    rigidityDeg (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) .forallQ s < ⊤ ↔
      (0 < rigidityDeg L₁ M₁ .forallQ s → rigidityDeg L₁ M₁ .forallQ s < ⊤ ∧ Finite M₂) ∧
      (0 < rigidityDeg L₂ M₂ .forallQ s → rigidityDeg L₂ M₂ .forallQ s < ⊤ ∧ Finite M₁) := by
  rw [th_dis_forallQ_eq s, max_lt_iff]
  exact and_congr (branch_lt_top_iff (X := M₂) _) (branch_lt_top_iff (X := M₁) _)
/-- Repaired finiteness criterion when `0 < rigidityDeg (M₁ ⊕ M₂) .forallQ s`. -/
theorem th_dis_forallQ_lt_top_iff_of_pos (s : RigidityMode)
    (hpos : 0 < rigidityDeg (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) .forallQ s) :
    let d₁ := rigidityDeg L₁ M₁ .forallQ s; let d₂ := rigidityDeg L₂ M₂ .forallQ s
    rigidityDeg (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) .forallQ s < ⊤ ↔
      (0 < d₁ ∧ d₁ < ⊤ ∧ Finite M₂ ∧ (d₂ = 0 ∨ (d₂ < ⊤ ∧ Finite M₁))) ∨
        (0 < d₂ ∧ d₂ < ⊤ ∧ Finite M₁ ∧ (d₁ = 0 ∨ (d₁ < ⊤ ∧ Finite M₂))) := by
  dsimp only
  have hne : ¬ (rigidityDeg L₁ M₁ .forallQ s = 0 ∧ rigidityDeg L₂ M₂ .forallQ s = 0) :=
    fun h0 ↦ hpos.ne' ((th_dis_forallQ_eq_zero_iff s).mpr h0)
  rw [th_dis_forallQ_lt_top_iff]
  set d₁ := rigidityDeg L₁ M₁ .forallQ s; set d₂ := rigidityDeg L₂ M₂ .forallQ s
  by_cases hd₁ : d₁ = 0
  · simp [hd₁, pos_iff_ne_zero.mpr fun h2 ↦ hne ⟨hd₁, h2⟩]
  · have hd₁_pos : 0 < d₁ := pos_iff_ne_zero.mpr hd₁
    by_cases hd₂ : d₂ = 0
    · simp [hd₁_pos, hd₂]
    · have hd₂_pos : 0 < d₂ := pos_iff_ne_zero.mpr hd₂
      simp only [hd₁_pos, hd₂_pos, hd₁, hd₂, true_imp_iff, false_or, true_and]; tauto
end GeneralFormulas

section Counterexamples
/-- Binary relational structure in `Language.graph` interpreting `Language.adj` as `y = x + 1`. -/
@[expose, instance_reducible]
def succRelStructure (X : Type*) [Add X] [One X] : Language.graph.Structure X where
  RelMap | .adj, u => u 1 = u 0 + 1
private lemma aut_succRel_map_add_one {X : Type*} [Add X] [One X]
    (f : @FirstOrder.Language.Equiv Language.graph X X (succRelStructure X) (succRelStructure X))
    (x : X) : f (x + 1) = f x + 1 := by
  let _ : Language.graph.Structure X := succRelStructure X
  exact (f.map_rel (L := Language.graph) (n := 2) Language.adj ![x, x + 1]).mpr rfl
private lemma degForallSem_fin3_succ :
    let _ : Language.graph.Structure (Fin 3) := succRelStructure (Fin 3)
    degForallSem Language.graph (Fin 3) = 1 := by
  intro _; rw [degForallSem_eq]
  have hle : rigidityDeg Language.graph (Fin 3) .forallQ .sem ≤ 1 := by
    refine rigidityDeg_le_of_isNRigid ((isNRigid_forallQ .sem 1).mpr fun A hA ↦ ?_)
    obtain ⟨a, rfl⟩ := Set.encard_eq_one.mp hA
    rw [isRigidOver_sem, isSemanticallyRigidOver_iff]; intro f hf x
    have hfa : f a = a := hf a rfl
    have hf1 : f (a + 1) = a + 1 := by rw [aut_succRel_map_add_one f a, hfa]
    have hf2 : f (a + 1 + 1) = a + 1 + 1 := by rw [aut_succRel_map_add_one f (a + 1), hf1]
    have hx : x = a ∨ x = a + 1 ∨ x = a + 1 + 1 := by
      rcases a with ⟨_ | _ | _ | _, _⟩ <;> rcases x with ⟨_ | _ | _ | _, _⟩ <;> omega
    rcases hx with rfl | rfl | rfl <;> assumption
  have hne0 : rigidityDeg Language.graph (Fin 3) .forallQ .sem ≠ 0 := by
    rw [ne_eq, rigidityDeg_eq_zero_iff, isRigid_iff, isRigidOver_sem, ← isSemanticallyRigid_iff,
      isSemanticallyRigid_iff_forall]; intro hall
    let rot : Fin 3 ≃[Language.graph] Fin 3 :=
      { toFun := (· + 1), invFun := (· - 1)
        left_inv := fun x ↦ add_sub_cancel_right x 1, right_inv := fun x ↦ sub_add_cancel x 1
        map_fun' := fun fn _ ↦ Empty.elim fn
        map_rel' := fun {k} r _ ↦ match k, r with
          | 2, .adj => ⟨fun h ↦ add_right_cancel h, fun h ↦ congrArg (· + 1) h⟩ }
    have h0 : (0 : Fin 3) + 1 = 0 := hall rot 0; revert h0; decide
  exact le_antisymm hle (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0))
private lemma degForallSem_int_succ :
    let _ : Language.graph.Structure ℤ := succRelStructure ℤ
    degForallSem Language.graph ℤ = 1 := by
  intro _; rw [degForallSem_eq]
  have hle : rigidityDeg Language.graph ℤ .forallQ .sem ≤ 1 := by
    refine rigidityDeg_le_of_isNRigid ((isNRigid_forallQ .sem 1).mpr fun A hA ↦ ?_)
    obtain ⟨a, rfl⟩ := Set.encard_eq_one.mp hA
    rw [isRigidOver_sem, isSemanticallyRigidOver_iff]; intro f hf x
    have hfa : f a = a := hf a rfl
    have hsucc : ∀ z : ℤ, f (z + 1) = f z + 1 := aut_succRel_map_add_one f
    have hpred : ∀ z : ℤ, f (z - 1) = f z - 1 := fun z ↦
      eq_sub_of_add_eq (by rw [← hsucc (z - 1), sub_add_cancel])
    have hn : ∀ n : ℕ, f (a + n) = a + n ∧ f (a - n) = a - n := fun n ↦ by
      induction n with
      | zero => simp [hfa]
      | succ n ih => exact ⟨by rw [show a + ↑(n + 1) = (a + ↑n) + 1 by omega, hsucc, ih.1],
          by rw [show a - ↑(n + 1) = (a - ↑n) - 1 by omega, hpred, ih.2]⟩
    by_cases hx : a ≤ x
    · rw [show x = a + (x - a).toNat by omega]; exact (hn _).1
    · rw [show x = a - (a - x).toNat by omega]; exact (hn _).2
  have hne0 : rigidityDeg Language.graph ℤ .forallQ .sem ≠ 0 := by
    rw [ne_eq, rigidityDeg_eq_zero_iff, isRigid_iff, isRigidOver_sem, ← isSemanticallyRigid_iff,
      isSemanticallyRigid_iff_forall]; intro hall
    let sh : ℤ ≃[Language.graph] ℤ :=
      { toFun := (· + 1), invFun := (· - 1)
        left_inv := fun x ↦ add_sub_cancel_right x 1, right_inv := fun x ↦ sub_add_cancel x 1
        map_fun' := fun fn _ ↦ Empty.elim fn
        map_rel' := fun {k} r u ↦ match k, r with
          | 2, .adj => by change u 1 + 1 = (u 0 + 1) + 1 ↔ u 1 = u 0 + 1; omega }
    have h0 : (0 : ℤ) + 1 = 0 := hall sh 0; omega
  exact le_antisymm hle (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0))
private lemma degForallSem_fin1_empty :
    let _ : Language.empty.Structure (Fin 1) := Language.emptyStructure
    degForallSem Language.empty (Fin 1) = 0 := by
  intro _; rw [degForallSem_eq, rigidityDeg_eq_zero_iff, isRigid_iff, isRigidOver_sem,
    isSemanticallyRigidOver_iff]
  exact fun f _ x ↦ Subsingleton.elim (f x) x
/-- Finite counterexample refuting unguarded `max (|M₁| + d₂) (|M₂| + d₁)` on `Fin 3 ⊕ Fin 1`. -/
theorem th_dis_item3_finite_counterexample :
    let _ : Language.graph.Structure (Fin 3) := succRelStructure (Fin 3)
    let _ : Language.empty.Structure (Fin 1) := Language.emptyStructure
    let d₁ := degForallSem Language.graph (Fin 3); let d₂ := degForallSem Language.empty (Fin 1)
    d₁ = 1 ∧ d₂ = 0 ∧
      degForallSem (binaryDisjointUnionLang Language.graph Language.empty) (Fin 3 ⊕ Fin 1) = 2 ∧
      max ((Set.univ : Set (Fin 3)).encard + d₂) ((Set.univ : Set (Fin 1)).encard + d₁) = 3 ∧
      degForallSem (binaryDisjointUnionLang Language.graph Language.empty) (Fin 3 ⊕ Fin 1) ≠
        max ((Set.univ : Set (Fin 3)).encard + d₂) ((Set.univ : Set (Fin 1)).encard + d₁) := by
  intro _ _; have hd₁ := degForallSem_fin3_succ; have hd₂ := degForallSem_fin1_empty
  have hc3 : (Set.univ : Set (Fin 3)).encard = 3 := by simp
  have hc1 : (Set.univ : Set (Fin 1)).encard = 1 := by simp
  have hdis : degForallSem (binaryDisjointUnionLang Language.graph Language.empty)
      (Fin 3 ⊕ Fin 1) = 2 := by
    rw [degForallSem_eq, th_dis_forallQ_eq .sem, ← degForallSem_eq, ← degForallSem_eq,
      hd₁, hd₂, hc1]; decide
  have hmax : max ((Set.univ : Set (Fin 3)).encard + degForallSem Language.empty (Fin 1))
      ((Set.univ : Set (Fin 1)).encard + degForallSem Language.graph (Fin 3)) = 3 := by
    rw [hc3, hc1, hd₁, hd₂]; decide
  exact ⟨hd₁, hd₂, hdis, hmax, by rw [hdis, hmax]; decide⟩
/-- Infinite counterexample refuting unguarded `max (|M₁| + d₂) (|M₂| + d₁)` on `ℤ ⊕ Fin 1`. -/
theorem th_dis_item3_infinite_counterexample :
    let _ : Language.graph.Structure ℤ := succRelStructure ℤ
    let _ : Language.empty.Structure (Fin 1) := Language.emptyStructure
    let d₁ := degForallSem Language.graph ℤ; let d₂ := degForallSem Language.empty (Fin 1)
    d₁ = 1 ∧ d₂ = 0 ∧
      degForallSem (binaryDisjointUnionLang Language.graph Language.empty) (ℤ ⊕ Fin 1) = 2 ∧
      max ((Set.univ : Set ℤ).encard + d₂) ((Set.univ : Set (Fin 1)).encard + d₁) = ⊤ ∧
      degForallSem (binaryDisjointUnionLang Language.graph Language.empty) (ℤ ⊕ Fin 1) <
        max ((Set.univ : Set ℤ).encard + d₂) ((Set.univ : Set (Fin 1)).encard + d₁) := by
  intro _ _; have hd₁ := degForallSem_int_succ; have hd₂ := degForallSem_fin1_empty
  have hcZ : (Set.univ : Set ℤ).encard = ⊤ := Set.infinite_univ.encard_eq
  have hc1 : (Set.univ : Set (Fin 1)).encard = 1 := by simp
  have hdis : degForallSem (binaryDisjointUnionLang Language.graph Language.empty)
      (ℤ ⊕ Fin 1) = 2 := by
    rw [degForallSem_eq, th_dis_forallQ_eq .sem, ← degForallSem_eq, ← degForallSem_eq,
      hd₁, hd₂, hc1]; decide
  have hmax : max ((Set.univ : Set ℤ).encard + degForallSem Language.empty (Fin 1))
      ((Set.univ : Set (Fin 1)).encard + degForallSem Language.graph ℤ) = ⊤ := by
    rw [hcZ, hc1, hd₁, hd₂, top_add, max_eq_left le_top]
  exact ⟨hd₁, hd₂, hdis, hmax, by rw [hdis, hmax]; exact ENat.natCast_lt_top 2⟩
/-- Counterexample refuting the unguarded disjunctive finiteness criterion on `ℤ ⊕ Fin 2`. -/
theorem th_dis_item3_or_finiteness_counterexample :
    let _ : Language.graph.Structure ℤ := succRelStructure ℤ
    let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
    let d₁ := degForallSem Language.graph ℤ
    (0 < d₁ ∧ d₁ < ⊤ ∧ Finite (Fin 2)) ∧
      degForallSem (binaryDisjointUnionLang Language.graph Language.empty) (ℤ ⊕ Fin 2) = ⊤ := by
  intro _ _; have hd₁ := degForallSem_int_succ
  have hd₂_ne0 : rigidityDeg Language.empty (Fin 2) .forallQ .sem ≠ 0 := by
    rw [ne_eq, rigidityDeg_eq_zero_iff, isRigid_iff, isRigidOver_sem,
      ← isSemanticallyRigid_iff, isSemanticallyRigid_iff_forall]; intro hall
    let sw : Fin 2 ≃[Language.empty] Fin 2 :=
      { toEquiv := _root_.Equiv.swap 0 1
        map_fun' := fun fn _ ↦ Empty.elim fn, map_rel' := fun r _ ↦ Empty.elim r }
    have h0 : sw 0 = 0 := hall sw 0
    change _root_.Equiv.swap (0 : Fin 2) 1 0 = 0 at h0; revert h0; decide
  refine ⟨⟨by rw [hd₁]; decide, by rw [hd₁]; exact ENat.natCast_lt_top 1, inferInstance⟩, ?_⟩
  rw [degForallSem_eq, th_dis_forallQ_eq .sem]; simp [hd₂_ne0, Set.infinite_univ.encard_eq]
end Counterexamples
end Theorem41

/-! ### 4. Corollary 4.2: Tetrads of Unary-Predicate Binary Disjoint Unions -/

section Corollary42
universe u₁ v₁ u₂ v₂ w₁ w₂
variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {M₁ : Type w₁} {M₂ : Type w₂}

/-- The binary disjoint union of two unary-predicate languages is a unary-predicate language. -/
theorem isUnaryPredicate_binaryDisjointUnionLang
    (hL₁ : IsUnaryPredicate L₁) (hL₂ : IsUnaryPredicate L₂) :
    IsUnaryPredicate (binaryDisjointUnionLang L₁ L₂) := by
  rw [isUnaryPredicate_iff] at hL₁ hL₂ ⊢
  refine ⟨inferInstance, fun k hk ↦ ?_⟩; rcases k with _ | _ | k
  · have := hL₁.2 0 hk; have := hL₂.2 0 hk
    exact inferInstanceAs (IsEmpty (L₁.Relations 0 ⊕ L₂.Relations 0))
  · exact absurd rfl hk
  · have := hL₁.2 (k + 2) hk; have := hL₂.2 (k + 2) hk
    exact inferInstanceAs (IsEmpty (L₁.Relations (k + 2) ⊕ L₂.Relations (k + 2)))
/-- Classification of the rigidity tetrad `deg4 (M₁ ⊕ M₂)` for nonempty unary-predicate structures
`M₁` and `M₂`. -/
theorem cor_sem_synt1_dis [L₁.Structure M₁] [L₂.Structure M₂] [Nonempty M₁] [Nonempty M₂]
    (hL₁ : IsUnaryPredicate L₁) (hL₂ : IsUnaryPredicate L₂) :
    let L := binaryDisjointUnionLang L₁ L₂
    (deg4 L (M₁ ⊕ M₂) = (0, 0, 0, 0) ∧
      IsSemanticallyRigid L₁ M₁ ∧ IsSyntacticallyRigid L₁ M₁ ∧
      IsSemanticallyRigid L₂ M₂ ∧ IsSyntacticallyRigid L₂ M₂) ∨
    (∃ m m₁ m₂ n : ℕ, Finite M₁ ∧ Finite M₂ ∧ Nat.card (M₁ ⊕ M₂) = n + 1 ∧
      ((¬ IsSemanticallyRigid L₁ M₁ ∧ ¬ IsSyntacticallyRigid L₁ M₁) ∨
        (¬ IsSemanticallyRigid L₂ M₂ ∧ ¬ IsSyntacticallyRigid L₂ M₂)) ∧
      degExistsSynt L₁ M₁ = m₁ ∧ degExistsSynt L₂ M₂ = m₂ ∧
      (∃ A₁ : Set M₁, A₁.encard = m₁ ∧ L₁.dcl M₁ A₁ = Set.univ) ∧
      (∃ A₂ : Set M₂, A₂.encard = m₂ ∧ L₂.dcl M₂ A₂ = Set.univ) ∧
      1 ≤ m ∧ m = m₁ + m₂ ∧ m ≤ n - 1 ∧
      deg4 L (M₁ ⊕ M₂) = ((m : ℕ∞), (m : ℕ∞), (n : ℕ∞), (n : ℕ∞))) ∨
    (∃ ν : ℕ∞, Infinite (M₁ ⊕ M₂) ∧
      IsSemanticallyRigid L₁ M₁ ∧ IsSemanticallyRigid L₂ M₂ ∧
      (¬ IsSyntacticallyRigid L₁ M₁ ∨ ¬ IsSyntacticallyRigid L₂ M₂) ∧
      1 ≤ ν ∧ ν = degExistsSynt L₁ M₁ + degExistsSynt L₂ M₂ ∧
      deg4 L (M₁ ⊕ M₂) = (0, ν, 0, ⊤)) ∨
    (∃ μ ν : ℕ∞, Infinite (M₁ ⊕ M₂) ∧
      (¬ IsSemanticallyRigid L₁ M₁ ∨ ¬ IsSemanticallyRigid L₂ M₂) ∧
      (¬ IsSyntacticallyRigid L₁ M₁ ∨ ¬ IsSyntacticallyRigid L₂ M₂) ∧
      1 ≤ μ ∧ μ ≤ ν ∧ μ = degExistsSem L₁ M₁ + degExistsSem L₂ M₂ ∧
      ν = degExistsSynt L₁ M₁ + degExistsSynt L₂ M₂ ∧ deg4 L (M₁ ⊕ M₂) = (μ, ν, ⊤, ⊤)) := by
  have : L₁.IsRelational := (isUnaryPredicate_iff.mp hL₁).1
  have : L₂.IsRelational := (isUnaryPredicate_iff.mp hL₂).1
  set L := binaryDisjointUnionLang L₁ L₂
  have hsem_iff : IsSemanticallyRigid L (M₁ ⊕ M₂) ↔
      IsSemanticallyRigid L₁ M₁ ∧ IsSemanticallyRigid L₂ M₂ := by
    simpa [isSemanticallyRigid_iff] using
      isSemanticallyRigidOver_disjointUnion_iff (L₁ := L₁) (L₂ := L₂) (∅ : Set (M₁ ⊕ M₂))
  have hsynt_iff : IsSyntacticallyRigid L (M₁ ⊕ M₂) ↔
      IsSyntacticallyRigid L₁ M₁ ∧ IsSyntacticallyRigid L₂ M₂ := by
    simpa [isSyntacticallyRigid_iff] using
      isSyntacticallyRigidOver_disjointUnion_iff (L₁ := L₁) (L₂ := L₂) (∅ : Set (M₁ ⊕ M₂))
  have hex_sem : degExistsSem L (M₁ ⊕ M₂) = degExistsSem L₁ M₁ + degExistsSem L₂ M₂ := by
    simpa [degExistsSem_eq] using th_dis_existsQ (L₁ := L₁) (L₂ := L₂) (M₁ := M₁) (M₂ := M₂) .sem
  have hex_synt : degExistsSynt L (M₁ ⊕ M₂) = degExistsSynt L₁ M₁ + degExistsSynt L₂ M₂ := by
    simpa [degExistsSynt_eq] using th_dis_existsQ (L₁ := L₁) (L₂ := L₂) (M₁ := M₁) (M₂ := M₂) .synt
  rcases cor_sem_synt1 (L := L) (M := M₁ ⊕ M₂)
      (isUnaryPredicate_binaryDisjointUnionLang hL₁ hL₂) with
    ⟨hd4, hsem, hsynt⟩ | ⟨m, n, hfin, hcard, hm1, _, hnsem, _, hd4, _⟩ |
    ⟨ν, hinf, hsem, hnsynt, hν1, hd4⟩ | ⟨μ, ν, hinf, hnsem, hnsynt, hμ1, hμν, hd4⟩
  · obtain ⟨hsem₁, hsem₂⟩ := hsem_iff.mp hsem; obtain ⟨hsynt₁, hsynt₂⟩ := hsynt_iff.mp hsynt
    exact Or.inl ⟨hd4, hsem₁, hsynt₁, hsem₂, hsynt₂⟩
  · have : Finite M₁ := @Finite.of_injective _ _ hfin Sum.inl Sum.inl_injective
    have : Finite M₂ := @Finite.of_injective _ _ hfin Sum.inr Sum.inr_injective
    have hpair : (¬ IsSemanticallyRigid L₁ M₁ ∧ ¬ IsSyntacticallyRigid L₁ M₁) ∨
        (¬ IsSemanticallyRigid L₂ M₂ ∧ ¬ IsSyntacticallyRigid L₂ M₂) :=
      (not_and_or.mp (hsem_iff.not.mp hnsem)).imp
        (fun h1 ↦ ⟨h1, fun hs1 ↦ h1 hs1.isSemanticallyRigid⟩)
        (fun h2 ↦ ⟨h2, fun hs2 ↦ h2 hs2.isSemanticallyRigid⟩)
    have hle₁ : degExistsSynt L₁ M₁ ≤ ((Nat.card M₁ - 1 : ℕ) : ℕ∞) := by
      rw [degExistsSynt_eq]; exact rigidityDeg_le_card_sub_one .existsQ .synt
    have hle₂ : degExistsSynt L₂ M₂ ≤ ((Nat.card M₂ - 1 : ℕ) : ℕ∞) := by
      rw [degExistsSynt_eq]; exact rigidityDeg_le_card_sub_one .existsQ .synt
    obtain ⟨m₁, hm₁_eq⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle₁)
    obtain ⟨m₂, hm₂_eq⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle₂)
    have hm₁_le : m₁ ≤ Nat.card M₁ - 1 := (Nat.cast_le (α := ℕ∞)).mp (hm₁_eq ▸ hle₁)
    have hm₂_le : m₂ ≤ Nat.card M₂ - 1 := (Nat.cast_le (α := ℕ∞)).mp (hm₂_eq ▸ hle₂)
    obtain ⟨A₁, hA₁c, hA₁r⟩ := (isNRigid_existsQ .synt m₁).mp
      (isNRigid_of_rigidityDeg_eq_nat (degExistsSynt_eq.symm.trans hm₁_eq.symm))
    obtain ⟨A₂, hA₂c, hA₂r⟩ := (isNRigid_existsQ .synt m₂).mp
      (isNRigid_of_rigidityDeg_eq_nat (degExistsSynt_eq.symm.trans hm₂_eq.symm))
    have hm_synt : degExistsSynt L (M₁ ⊕ M₂) = (m : ℕ∞) := by
      simpa [deg4_def] using congrArg (fun t ↦ t.2.1) hd4
    have hm_add : m = m₁ + m₂ := (Nat.cast_inj (R := ℕ∞)).mp <| by
      rw [← hm_synt, hex_synt, ← hm₁_eq, ← hm₂_eq, Nat.cast_add]
    have hcard_sum : Nat.card (M₁ ⊕ M₂) = Nat.card M₁ + Nat.card M₂ := by
      let _ := Fintype.ofFinite M₁; let _ := Fintype.ofFinite M₂; simp [Nat.card_eq_fintype_card]
    have hc₁_pos : 1 ≤ Nat.card M₁ := Nat.card_pos
    have hc₂_pos : 1 ≤ Nat.card M₂ := Nat.card_pos
    exact Or.inr (Or.inl ⟨m, m₁, m₂, n, ‹Finite M₁›, ‹Finite M₂›, hcard, hpair,
      hm₁_eq.symm, hm₂_eq.symm,
      ⟨A₁, hA₁c, isSyntacticallyRigidOver_iff.mp ((isRigidOver_synt A₁).mp hA₁r)⟩,
      ⟨A₂, hA₂c, isSyntacticallyRigidOver_iff.mp ((isRigidOver_synt A₂).mp hA₂r)⟩,
      hm1, hm_add, by omega, hd4⟩)
  · obtain ⟨hsem₁, hsem₂⟩ := hsem_iff.mp hsem
    have hν_eq : ν = degExistsSynt L₁ M₁ + degExistsSynt L₂ M₂ := by
      have hproj := congrArg (fun t ↦ t.2.1) hd4
      simp only [deg4_def] at hproj; exact hproj.symm.trans hex_synt
    exact Or.inr (Or.inr (Or.inl
      ⟨ν, hinf, hsem₁, hsem₂, not_and_or.mp (hsynt_iff.not.mp hnsynt), hν1, hν_eq, hd4⟩))
  · have hμ_eq : μ = degExistsSem L₁ M₁ + degExistsSem L₂ M₂ := by
      have hproj := congrArg Prod.fst hd4
      simp only [deg4_def] at hproj; exact hproj.symm.trans hex_sem
    have hν_eq : ν = degExistsSynt L₁ M₁ + degExistsSynt L₂ M₂ := by
      have hproj := congrArg (fun t ↦ t.2.1) hd4
      simp only [deg4_def] at hproj; exact hproj.symm.trans hex_synt
    exact Or.inr (Or.inr (Or.inr ⟨μ, ν, hinf, not_and_or.mp (hsem_iff.not.mp hnsem),
      not_and_or.mp (hsynt_iff.not.mp hnsynt), hμ1, hμν, hμ_eq, hν_eq, hd4⟩))
end Corollary42

/-! ### 5. Theorem 4.3: Relative Rigidity Index of a Binary Disjoint Union -/

section Theorem43
universe u₁ v₁ u₂ v₂ w₁ w₂
variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {M₁ : Type w₁} {M₂ : Type w₂}
  [L₁.IsRelational] [L₂.IsRelational] [L₁.Structure M₁] [L₂.Structure M₂]

/-- The relative index of rigidity of `M₁ ⊕ M₂` over `A` equals the maximum of the relative
indexes of rigidity of `M₁` over `Sum.inl ⁻¹' A` and `M₂` over `Sum.inr ⁻¹' A`. -/
theorem th_dis_ind (A : Set (M₁ ⊕ M₂)) :
    rigidityIndexOver (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) A =
      max (rigidityIndexOver L₁ M₁ (Sum.inl ⁻¹' A))
        (rigidityIndexOver L₂ M₂ (Sum.inr ⁻¹' A)) := by
  have htp_inl (a₁ : M₁) :
      {z : M₁ ⊕ M₂ | (binaryDisjointUnionLang L₁ L₂).SameTypeOver A (.inl a₁) z}.encard =
        {b₁ : M₁ | L₁.SameTypeOver (Sum.inl ⁻¹' A) a₁ b₁}.encard := by
    rw [show {z : M₁ ⊕ M₂ | (binaryDisjointUnionLang L₁ L₂).SameTypeOver A (.inl a₁) z} =
        Sum.inl '' {b₁ : M₁ | L₁.SameTypeOver (Sum.inl ⁻¹' A) a₁ b₁} by
      ext (b₁ | b₂); · simp [sameTypeOver_disjointUnion_inl_iff]
      · simp [not_sameTypeOver_disjointUnion_inl_inr], Sum.inl_injective.encard_image]
  have htp_inr (a₂ : M₂) :
      {z : M₁ ⊕ M₂ | (binaryDisjointUnionLang L₁ L₂).SameTypeOver A (.inr a₂) z}.encard =
        {b₂ : M₂ | L₂.SameTypeOver (Sum.inr ⁻¹' A) a₂ b₂}.encard := by
    rw [show {z : M₁ ⊕ M₂ | (binaryDisjointUnionLang L₁ L₂).SameTypeOver A (.inr a₂) z} =
        Sum.inr '' {b₂ : M₂ | L₂.SameTypeOver (Sum.inr ⁻¹' A) a₂ b₂} by
      ext (b₁ | b₂); · simp [not_sameTypeOver_disjointUnion_inr_inl]
      · simp [sameTypeOver_disjointUnion_inr_iff], Sum.inr_injective.encard_image]
  rw [rigidityIndexOver_def, rigidityIndexOver_def, rigidityIndexOver_def]
  have himg : ((fun z ↦ {w : M₁ ⊕ M₂ |
        (binaryDisjointUnionLang L₁ L₂).SameTypeOver A z w}.encard) ''
        (binaryDisjointUnionLang L₁ L₂).acl (M₁ ⊕ M₂) A) =
      ((fun a₁ ↦ {b₁ : M₁ | L₁.SameTypeOver (Sum.inl ⁻¹' A) a₁ b₁}.encard) ''
        L₁.acl M₁ (Sum.inl ⁻¹' A)) ∪
      ((fun a₂ ↦ {b₂ : M₂ | L₂.SameTypeOver (Sum.inr ⁻¹' A) a₂ b₂}.encard) ''
        L₂.acl M₂ (Sum.inr ⁻¹' A)) := by
    ext k; simp only [Set.mem_image, Set.mem_union, Sum.exists, mem_acl_disjointUnion_inl_iff,
      mem_acl_disjointUnion_inr_iff, htp_inl, htp_inr]
  rw [himg, sSup_union]
/-- Absolute rigidity index of `M₁ ⊕ M₂`. -/
theorem rigidityIndex_disjointUnion_eq :
    rigidityIndex (binaryDisjointUnionLang L₁ L₂) (M₁ ⊕ M₂) =
      max (rigidityIndex L₁ M₁) (rigidityIndex L₂ M₂) := by
  simpa [rigidityIndex_eq] using th_dis_ind (L₁ := L₁) (L₂ := L₂) (M₁ := M₁) (M₂ := M₂) ∅
end Theorem43
end Papers.arxiv_2307_13228
