module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balder ten Cate, Maurice Funk, Jean
   Christoph Jung, Carsten Lutz, "Extremal Fitting CQs do not Generalize", arXiv:2312.03407,
   https://arxiv.org/abs/2312.03407. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03407.ExtremalFittings
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Size Relativized Homomorphism Dualities for Path Examples

Formalization of Lemma 1 (`lem:path-dual`) of Section 3 of Balder ten Cate, Maurice Funk, Jean
Christoph Jung, and Carsten Lutz, *"Extremal Fitting CQs do not Generalize"*
(`arXiv:2312.03407`).

## Main definitions

- `unaryFact`, `binaryFact`: constructors for unary and binary relational facts.
- `PathPresentation`, `PathPresentation.toInstance`, `PathPresentation.toExample`,
  `IsPathExample`: path instances and path examples `(I, a₀)`.
- `DualTag`, `DualTag.dualInstance`, `DualTag.pathDualCoreExample`: the polynomial-size
  relativized dual construction `(D, d)` of Lemma 1 (with size `|D| ≤ |J| · (|I| + 1)²` and
  level-preserving projection to `J`).

## Main results

- `path_hom_iff`: exact characterization of homomorphisms between path examples.
- `DualTag.dualInstance_size_le`, `DualTag.pathDualCoreExample_isHomDuality`,
  `DualTag.pathDualCoreExample_hom_target`: size bound, duality, and projection homomorphism
  of the core construction.
- `exists_path_hom_duality` (Lemma 1, `lem:path-dual`): for any two path examples `(I, a₀)`
  and `(J, b₀)`, there exists a data example `(D, d)` with `|D| ≤ |J| · (|I| + 1)²` such that
  `({(I, a₀)}, {(D, d)})` is a homomorphism duality relative to `(J, b₀)`.
-/

public section

namespace Papers.arxiv_2312_03407

universe u v w z

section UnaryBinaryFacts

variable {S : Schema.{u}} {V : Type v} {W : Type w}

/-- Extract equality of `n`-th arguments from equality of two relational facts. -/
theorem fact_args_congr_eq {f g : Fact S V} (heq : f = g) (n : ℕ)
    (hf : n < S.arity f.rel) (hg : n < S.arity g.rel) :
    f.args ⟨n, hf⟩ = g.args ⟨n, hg⟩ := by
  subst heq
  rfl

/-- Construct a unary relational fact `P(a)` for a unary relation symbol `P`. -/
@[expose]
def unaryFact (P : S.Rel) (_hP : S.arity P = 1) (a : V) : Fact S V :=
  ⟨P, fun _ ↦ a⟩

/-- Construct a binary relational fact `R(a, b)` for a binary relation symbol `R`. -/
@[expose]
def binaryFact (R : S.Rel) (_hR : S.arity R = 2) (a b : V) : Fact S V :=
  ⟨R, fun i ↦ if i.val = 0 then a else b⟩

theorem unaryFact_rel (P : S.Rel) (hP : S.arity P = 1) (a : V) :
    (unaryFact P hP a).rel = P := rfl

theorem unaryFact_args (P : S.Rel) (hP : S.arity P = 1) (a : V)
    (i : Fin (S.arity (unaryFact P hP a).rel)) :
    (unaryFact P hP a).args i = a := rfl

theorem binaryFact_rel (R : S.Rel) (hR : S.arity R = 2) (a b : V) :
    (binaryFact R hR a b).rel = R := rfl

theorem binaryFact_args (R : S.Rel) (hR : S.arity R = 2) (a b : V)
    (i : Fin (S.arity (binaryFact R hR a b).rel)) :
    (binaryFact R hR a b).args i = if i.val = 0 then a else b := rfl

theorem unaryFact_congr {P₁ P₂ : S.Rel} {hP₁ : S.arity P₁ = 1} {hP₂ : S.arity P₂ = 1}
    {a₁ a₂ : V} (hP : P₁ = P₂) (ha : a₁ = a₂) :
    unaryFact P₁ hP₁ a₁ = unaryFact P₂ hP₂ a₂ := by subst hP; subst ha; rfl

theorem binaryFact_congr {R₁ R₂ : S.Rel} {hR₁ : S.arity R₁ = 2} {hR₂ : S.arity R₂ = 2}
    {a₁ b₁ a₂ b₂ : V} (hR : R₁ = R₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    binaryFact R₁ hR₁ a₁ b₁ = binaryFact R₂ hR₂ a₂ b₂ := by subst hR; subst ha; subst hb; rfl

theorem unaryFact_map (φ : V → W) (P : S.Rel) (hP : S.arity P = 1) (a : V) :
    (unaryFact P hP a).map φ = unaryFact P hP (φ a) := rfl

theorem binaryFact_map (φ : V → W) (R : S.Rel) (hR : S.arity R = 2) (a b : V) :
    (binaryFact R hR a b).map φ = binaryFact R hR (φ a) (φ b) := by
  refine Fact.ext_same_rel (funext fun i ↦ ?_)
  change φ (if i.val = 0 then a else b) = if i.val = 0 then φ a else φ b
  split_ifs <;> rfl

theorem unaryFact_ne_binaryFact (P R : S.Rel) (hP : S.arity P = 1) (hR : S.arity R = 2)
    (a b c : V) : unaryFact P hP a ≠ binaryFact R hR b c := by
  intro heq
  have hrel : P = R := congrArg Fact.rel heq
  subst hrel
  omega

theorem unaryFact_inj {P₁ P₂ : S.Rel} {hP₁ : S.arity P₁ = 1} {hP₂ : S.arity P₂ = 1}
    {a₁ a₂ : V} (h : unaryFact P₁ hP₁ a₁ = unaryFact P₂ hP₂ a₂) :
    P₁ = P₂ ∧ a₁ = a₂ := by
  have hrel : P₁ = P₂ := congrArg Fact.rel h
  have h0 := fact_args_congr_eq h 0 (by dsimp [unaryFact]; omega) (by dsimp [unaryFact]; omega)
  exact ⟨hrel, h0⟩

theorem binaryFact_inj {R₁ R₂ : S.Rel} {hR₁ : S.arity R₁ = 2} {hR₂ : S.arity R₂ = 2}
    {a₁ b₁ a₂ b₂ : V} (h : binaryFact R₁ hR₁ a₁ b₁ = binaryFact R₂ hR₂ a₂ b₂) :
    R₁ = R₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hrel : R₁ = R₂ := congrArg Fact.rel h
  have h0 := fact_args_congr_eq h 0 (by dsimp [binaryFact]; omega) (by dsimp [binaryFact]; omega)
  have h1 := fact_args_congr_eq h 1 (by dsimp [binaryFact]; omega) (by dsimp [binaryFact]; omega)
  dsimp only [binaryFact] at h0 h1
  simp only [↓reduceIte, one_ne_zero] at h0 h1
  exact ⟨hrel, h0, h1⟩

theorem unaryFact_mem_adom {I : DatabaseInstance S V} {P : S.Rel} {hP : S.arity P = 1} {a : V}
    (hf : unaryFact P hP a ∈ I.facts) : a ∈ I.adom :=
  I.arg_mem_adom hf ⟨0, by dsimp [unaryFact]; omega⟩

theorem binaryFact_fst_mem_adom {I : DatabaseInstance S V} {R : S.Rel} {hR : S.arity R = 2}
    {a b : V} (hf : binaryFact R hR a b ∈ I.facts) : a ∈ I.adom := by
  have h := I.arg_mem_adom hf ⟨0, by dsimp [binaryFact]; omega⟩
  simpa only [binaryFact, ↓reduceIte] using h

theorem binaryFact_snd_mem_adom {I : DatabaseInstance S V} {R : S.Rel} {hR : S.arity R = 2}
    {a b : V} (hf : binaryFact R hR a b ∈ I.facts) : b ∈ I.adom := by
  have h := I.arg_mem_adom hf ⟨1, by dsimp [binaryFact]; omega⟩
  simpa only [binaryFact, one_ne_zero, ↓reduceIte] using h

theorem fact_eq_unaryFact {f : Fact S V} (hf : S.arity f.rel = 1) :
    f = unaryFact f.rel hf (f.args ⟨0, by omega⟩) := by
  cases f with
  | mk r a =>
    dsimp only at hf
    refine Fact.ext_same_rel (funext fun i ↦ ?_)
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
    rw [hi]

theorem fact_eq_binaryFact {f : Fact S V} (hf : S.arity f.rel = 2) :
    f = binaryFact f.rel hf (f.args ⟨0, by omega⟩) (f.args ⟨1, by omega⟩) := by
  cases f with
  | mk r a =>
    dsimp only at hf
    refine Fact.ext_same_rel (funext fun i ↦ ?_)
    dsimp only [binaryFact]
    split_ifs with h0
    · congr 1
      exact Fin.ext h0
    · congr 1
      exact Fin.ext (by change i.val = 1; have := i.isLt; omega)

end UnaryBinaryFacts

section PathInstances

/-- A concrete presentation of a path instance of length `len ≥ 1` with distinct vertices
`a₀, ..., a_len`, binary facts `R_{i+1}(a_i, a_{i+1})`, and unary facts `P(a_{i+1})`
(only on strictly positive indices `i + 1 > 0`). -/
structure PathPresentation (S : Schema.{u}) (V : Type v) where
  /-- Number of binary edges along the path (`n ≥ 1`). -/
  len : ℕ
  /-- The path has at least one edge (required for `a₀ ∈ adom(I)`). -/
  len_pos : 0 < len
  /-- Distinct vertices `a₀, ..., a_len`. -/
  verts : Fin (len + 1) → V
  /-- Vertices along the path are pairwise distinct. -/
  verts_injective : Function.Injective verts
  /-- Binary relation symbol `R_{i+1}` for edge `(a_i, a_{i+1})`. -/
  edgeRel : Fin len → S.Rel
  /-- Each edge relation symbol is binary. -/
  edgeRel_arity : ∀ i : Fin len, S.arity (edgeRel i) = 2
  /-- Unary relation symbols at vertex `a_{i+1}` (`i : Fin len`, so index `i + 1 > 0`). -/
  unaryPreds : Fin len → Finset S.Rel
  /-- Each unary predicate symbol has arity `1`. -/
  unaryPreds_arity : ∀ i : Fin len, ∀ P ∈ unaryPreds i, S.arity P = 1

namespace PathPresentation

variable {S : Schema.{u}} {V : Type v} {W : Type w}

/-- The binary edge facts of a path presentation. -/
noncomputable def edgeFacts (p : PathPresentation S V) : Finset (Fact S V) := by
  classical
  exact Finset.univ.image fun i : Fin p.len ↦
    binaryFact (p.edgeRel i) (p.edgeRel_arity i) (p.verts i.castSucc) (p.verts i.succ)

/-- The unary vertex facts of a path presentation (only at vertices `a_{i+1}`, `i + 1 > 0`). -/
noncomputable def unaryFacts (p : PathPresentation S V) : Finset (Fact S V) := by
  classical
  exact Finset.univ.biUnion fun i : Fin p.len ↦
    (p.unaryPreds i).attach.image fun P ↦
      unaryFact P.1 (p.unaryPreds_arity i P.1 P.2) (p.verts i.succ)

/-- The database instance of a path presentation. -/
noncomputable def toInstance (p : PathPresentation S V) : DatabaseInstance S V := by
  classical
  exact ⟨p.edgeFacts ∪ p.unaryFacts⟩

theorem mem_toInstance_facts_iff (p : PathPresentation S V) {f : Fact S V} :
    f ∈ p.toInstance.facts ↔
      (∃ i : Fin p.len,
        f = binaryFact (p.edgeRel i) (p.edgeRel_arity i)
          (p.verts i.castSucc) (p.verts i.succ)) ∨
      (∃ i : Fin p.len, ∃ (P : S.Rel) (hP : P ∈ p.unaryPreds i),
        f = unaryFact P (p.unaryPreds_arity i P hP) (p.verts i.succ)) := by
  classical
  simp only [toInstance, edgeFacts, unaryFacts, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_attach, Subtype.exists]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, P, hP, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, P, hP, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, P, hP, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, P, hP, rfl⟩

theorem edge_mem_toInstance (p : PathPresentation S V) (i : Fin p.len) :
    binaryFact (p.edgeRel i) (p.edgeRel_arity i)
      (p.verts i.castSucc) (p.verts i.succ) ∈ p.toInstance.facts :=
  (p.mem_toInstance_facts_iff).2 (Or.inl ⟨i, rfl⟩)

theorem unary_mem_toInstance (p : PathPresentation S V) (i : Fin p.len) {P : S.Rel}
    (hP : P ∈ p.unaryPreds i) :
    unaryFact P (p.unaryPreds_arity i P hP) (p.verts i.succ) ∈ p.toInstance.facts :=
  (p.mem_toInstance_facts_iff).2 (Or.inr ⟨i, P, hP, rfl⟩)

theorem vert_mem_adom (p : PathPresentation S V) (j : Fin (p.len + 1)) :
    p.verts j ∈ p.toInstance.adom := by
  by_cases hj : j.val < p.len
  · let i : Fin p.len := ⟨j.val, hj⟩
    have hEq : i.castSucc = j := Fin.ext rfl
    rw [← hEq]
    exact binaryFact_fst_mem_adom (p.edge_mem_toInstance i)
  · have hlen := p.len_pos
    have hjlt := j.isLt
    let i : Fin p.len := ⟨j.val - 1, by omega⟩
    have hEq : i.succ = j := Fin.ext (by simp only [Fin.val_succ, i]; omega)
    rw [← hEq]
    exact binaryFact_snd_mem_adom (p.edge_mem_toInstance i)

theorem mem_adom_iff (p : PathPresentation S V) {a : V} :
    a ∈ p.toInstance.adom ↔ ∃ j : Fin (p.len + 1), p.verts j = a := by
  constructor
  · intro ha
    obtain ⟨f, hf, pos, rfl⟩ := DatabaseInstance.mem_adom_iff.1 ha
    rcases p.mem_toInstance_facts_iff.1 hf with ⟨i, rfl⟩ | ⟨i, P, hP, rfl⟩
    · dsimp only [binaryFact]
      split_ifs
      · exact ⟨i.castSucc, rfl⟩
      · exact ⟨i.succ, rfl⟩
    · exact ⟨i.succ, rfl⟩
  · rintro ⟨j, rfl⟩
    exact p.vert_mem_adom j

/-- Exact size formula `|I| = n + ∑ i, |unaryPreds i|`. -/
theorem size_eq (p : PathPresentation S V) :
    p.toInstance.size = p.len + ∑ i : Fin p.len, (p.unaryPreds i).card := by
  classical
  have hdisj : Disjoint p.edgeFacts p.unaryFacts := by
    rw [Finset.disjoint_left]
    intro f hfe hfu
    simp only [edgeFacts, Finset.mem_image, Finset.mem_univ, true_and] at hfe
    simp only [unaryFacts, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists] at hfu
    obtain ⟨i, rfl⟩ := hfe
    obtain ⟨j, P, hP, heq⟩ := hfu
    exact unaryFact_ne_binaryFact P (p.edgeRel i) (p.unaryPreds_arity j P hP)
      (p.edgeRel_arity i) _ _ _ heq
  have hedgeCard : p.edgeFacts.card = p.len := by
    unfold edgeFacts
    rw [Finset.card_image_of_injective]
    · exact Fintype.card_fin p.len
    · intro i j heq
      have h := (binaryFact_inj heq).2.1
      exact Fin.castSucc_inj.1 (p.verts_injective h)
  have hunaryCard : p.unaryFacts.card = ∑ i : Fin p.len, (p.unaryPreds i).card := by
    unfold unaryFacts
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ heq
        exact Subtype.ext (unaryFact_inj heq).1
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hfi hfj
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hfi hfj
      obtain ⟨P₁, hP₁, rfl⟩ := hfi
      obtain ⟨P₂, hP₂, heq⟩ := hfj
      have hv := (unaryFact_inj heq).2
      have hfin := p.verts_injective hv
      exact hij (Fin.succ_inj.1 hfin.symm)
  rw [DatabaseInstance.size_eq_card]
  change (p.edgeFacts ∪ p.unaryFacts).card = _
  rw [Finset.card_union_of_disjoint hdisj, hedgeCard, hunaryCard]

theorem len_le_size (p : PathPresentation S V) : p.len ≤ p.toInstance.size := by
  rw [p.size_eq]
  exact Nat.le_add_right _ _

theorem unary_card_le_size_sub_len (p : PathPresentation S V) (i : Fin p.len) :
    (p.unaryPreds i).card + p.len ≤ p.toInstance.size := by
  rw [p.size_eq, Nat.add_comm]
  exact Nat.add_le_add_left
    (Finset.single_le_sum (f := fun j : Fin p.len ↦ (p.unaryPreds j).card)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) p.len

/-- The unary path example `(I, a₀)` associated to a path presentation. -/
noncomputable def toExample (p : PathPresentation S V) : DataExample S V 1 where
  inst := p.toInstance
  tuple _ := p.verts 0
  tuple_mem_adom _ := p.vert_mem_adom 0

@[simp]
theorem toExample_inst (p : PathPresentation S V) : p.toExample.inst = p.toInstance := by rfl

@[simp]
theorem toExample_tuple (p : PathPresentation S V) (i : Fin 1) :
    p.toExample.tuple i = p.verts 0 := by rfl

end PathPresentation

/-- A unary data example `(I, a)` is a *path example* if it arises from a path presentation
with distinguished root `a = a₀`. -/
def IsPathExample {S : Schema.{u}} {V : Type v} (e : DataExample S V 1) : Prop :=
  ∃ p : PathPresentation S V, p.toExample = e

theorem IsPathExample.of_presentation {S : Schema.{u}} {V : Type v} (p : PathPresentation S V) :
    IsPathExample p.toExample :=
  ⟨p, rfl⟩

/-- Exact characterization of homomorphisms between two path examples:
`(I, a₀) → (J, b₀)` iff `n ≤ m`, every edge relation `R_i` matches for `1 ≤ i ≤ n`, and every
unary predicate at `a_i` also holds at `b_i`. -/
theorem path_hom_iff {S : Schema.{u}} {V : Type v} {W : Type w}
    (pI : PathPresentation S V) (pJ : PathPresentation S W) :
    pI.toExample.Hom pJ.toExample ↔
      ∃ hnm : pI.len ≤ pJ.len,
        (∀ i : Fin pI.len, pI.edgeRel i = pJ.edgeRel ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩) ∧
        (∀ i : Fin pI.len, pI.unaryPreds i ⊆ pJ.unaryPreds ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩) := by
  constructor
  · intro hhom
    obtain ⟨h⟩ := hhom.nonempty
    have hstep : ∀ k : ℕ, (hk : k ≤ pI.len) →
        ∃ hkJ : k ≤ pJ.len,
          (h.toFun ⟨pI.verts ⟨k, Nat.lt_succ_of_le hk⟩, pI.vert_mem_adom _⟩).1 =
            pJ.verts ⟨k, Nat.lt_succ_of_le hkJ⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨Nat.zero_le _, h.map_tuple 0⟩
      | succ k ih =>
        intro hk
        obtain ⟨hkJ, hval⟩ := ih (Nat.le_of_succ_le hk)
        let i : Fin pI.len := ⟨k, hk⟩
        have hedge := pI.edge_mem_toInstance i
        have hmap := h.map_fact _ hedge
        rcases pJ.mem_toInstance_facts_iff.1 hmap with ⟨j, hj⟩ | ⟨j, P, hP, hj⟩
        · have h0 := fact_args_congr_eq hj 0
            (by dsimp [binaryFact]; rw [pI.edgeRel_arity i]; omega)
            (by dsimp [binaryFact]; rw [pJ.edgeRel_arity j]; omega)
          have h1 := fact_args_congr_eq hj 1
            (by dsimp [binaryFact]; rw [pI.edgeRel_arity i]; omega)
            (by dsimp [binaryFact]; rw [pJ.edgeRel_arity j]; omega)
          dsimp only [binaryFact] at h0 h1
          simp only [↓reduceIte, one_ne_zero] at h0 h1
          have hsub0 : (⟨pI.verts ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩,
              pI.vert_mem_adom _⟩ : pI.toExample.inst.adom) =
              ⟨pI.verts i.castSucc, pI.vert_mem_adom i.castSucc⟩ := Subtype.ext rfl
          have h0' : (h.toFun ⟨pI.verts ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩,
              pI.vert_mem_adom _⟩).1 = pJ.verts j.castSucc := by
            rw [hsub0]; exact h0
          rw [hval] at h0'
          have hjk : j.val = k := congrArg Fin.val (pJ.verts_injective h0').symm
          have hsuccJ : k + 1 ≤ pJ.len := by omega
          refine ⟨hsuccJ, ?_⟩
          have hjEq : j.succ = ⟨k + 1, Nat.lt_succ_of_le hsuccJ⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          have hsub1 : (⟨pI.verts ⟨k + 1, Nat.lt_succ_of_le hk⟩,
              pI.vert_mem_adom _⟩ : pI.toExample.inst.adom) =
              ⟨pI.verts i.succ, pI.vert_mem_adom i.succ⟩ := Subtype.ext rfl
          rw [← hjEq, hsub1]; exact h1
        · exfalso
          have hrel : pI.edgeRel i = P := congrArg Fact.rel hj
          have ha1 := pI.edgeRel_arity i
          have ha2 := pJ.unaryPreds_arity j P hP
          rw [hrel] at ha1
          omega
    obtain ⟨hnm, _⟩ := hstep pI.len le_rfl
    have hverts : ∀ j : Fin (pI.len + 1),
        (h.toFun ⟨pI.verts j, pI.vert_mem_adom j⟩).1 =
          pJ.verts ⟨j.val, by omega⟩ := fun j ↦ (hstep j.val (Nat.lt_succ_iff.1 j.isLt)).2
    refine ⟨hnm, fun i ↦ ?_, fun i P hP ↦ ?_⟩
    · have hedge := pI.edge_mem_toInstance i
      have hmap := h.map_fact _ hedge
      rcases pJ.mem_toInstance_facts_iff.1 hmap with ⟨j, hj⟩ | ⟨j, P, hP, hj⟩
      · have hrel : pI.edgeRel i = pJ.edgeRel j := congrArg Fact.rel hj
        have h0 := fact_args_congr_eq hj 0
          (by dsimp [binaryFact]; rw [pI.edgeRel_arity i]; omega)
          (by dsimp [binaryFact]; rw [pJ.edgeRel_arity j]; omega)
        dsimp only [binaryFact] at h0
        simp only [↓reduceIte] at h0
        have hv0 := hverts i.castSucc
        have h0' : pJ.verts ⟨i.castSucc.val, by omega⟩ = pJ.verts j.castSucc :=
          hv0.symm.trans h0
        have hji : j = ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩ := Fin.ext (by
          have hval := congrArg Fin.val (pJ.verts_injective h0')
          simp only [Fin.val_castSucc] at hval
          exact hval.symm)
        rwa [← hji]
      · exfalso
        have hrel : pI.edgeRel i = P := congrArg Fact.rel hj
        have ha1 := pI.edgeRel_arity i
        have ha2 := pJ.unaryPreds_arity j P hP
        rw [hrel] at ha1
        omega
    · have hun := pI.unary_mem_toInstance i hP
      have hmap := h.map_fact _ hun
      rcases pJ.mem_toInstance_facts_iff.1 hmap with ⟨j, hj⟩ | ⟨j, P', hP', hj⟩
      · exfalso
        have hrel : P = pJ.edgeRel j := congrArg Fact.rel hj
        have ha1 := pI.unaryPreds_arity i P hP
        have ha2 := pJ.edgeRel_arity j
        rw [hrel] at ha1
        omega
      · have hrel : P = P' := congrArg Fact.rel hj
        have h0 := fact_args_congr_eq hj 0
          (by dsimp [unaryFact]; rw [pI.unaryPreds_arity i P hP]; omega)
          (by dsimp [unaryFact]; rw [pJ.unaryPreds_arity j P' hP']; omega)
        dsimp only [unaryFact] at h0
        have hv := hverts i.succ
        have h0' : pJ.verts ⟨i.succ.val, by omega⟩ = pJ.verts j.succ := hv.symm.trans h0
        have hji : j = ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩ := Fin.ext (by
          have hval := congrArg Fin.val (pJ.verts_injective h0')
          simp only [Fin.val_succ] at hval
          change j.val = i.val
          omega)
        subst hrel
        rwa [← hji]
  · rintro ⟨hnm, hedge, hunary⟩
    classical
    let φ : V → W := fun a ↦
      if ha : ∃ j : Fin (pI.len + 1), pI.verts j = a then
        pJ.verts ⟨ha.choose.val, by omega⟩
      else
        pJ.verts 0
    have hφ_vert : ∀ j : Fin (pI.len + 1), φ (pI.verts j) = pJ.verts ⟨j.val, by omega⟩ := by
      intro j
      have hex : ∃ j' : Fin (pI.len + 1), pI.verts j' = pI.verts j := ⟨j, rfl⟩
      dsimp only [φ]
      rw [dite_eq_left hex]
      have hEq : hex.choose = j := pI.verts_injective hex.choose_spec
      exact congrArg pJ.verts (Fin.ext (congrArg (Fin.val (n := pI.len + 1)) hEq))
    refine DataExample.Hom.of_hom (ExampleHom.ofFun φ (fun f hf ↦ ?_) (fun _ ↦ hφ_vert 0))
    rcases pI.mem_toInstance_facts_iff.1 hf with ⟨i, rfl⟩ | ⟨i, P, hP, rfl⟩
    · rw [binaryFact_map, hφ_vert i.castSucc, hφ_vert i.succ]
      let j : Fin pJ.len := ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩
      have hfact : binaryFact (pI.edgeRel i) (pI.edgeRel_arity i)
          (pJ.verts ⟨i.castSucc.val, by omega⟩) (pJ.verts ⟨i.succ.val, by omega⟩) =
          binaryFact (pJ.edgeRel j) (pJ.edgeRel_arity j)
            (pJ.verts j.castSucc) (pJ.verts j.succ) :=
        binaryFact_congr (hedge i) rfl rfl
      rw [hfact]
      exact pJ.edge_mem_toInstance j
    · rw [unaryFact_map, hφ_vert i.succ]
      let j : Fin pJ.len := ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩
      exact pJ.unary_mem_toInstance j (hunary i hP)

end PathInstances

section TailHomTheory

variable {S : Schema.{u}} {V : Type v} {W : Type w}

/-- Tail-homomorphism predicate `(I_k, a_k) → (J', x)` for the suffix of path presentation `pI`
starting at vertex index `k ≤ pI.len`. -/
def TailHom (pI : PathPresentation S V) (k : ℕ) (hk : k ≤ pI.len)
    (J' : DatabaseInstance S W) (x : W) : Prop :=
  ∃ φ : (j : Fin (pI.len + 1)) → k ≤ j.val → W,
    φ ⟨k, Nat.lt_succ_of_le hk⟩ le_rfl = x ∧
    (∀ (i : Fin pI.len) (hi : k ≤ i.val),
      binaryFact (pI.edgeRel i) (pI.edgeRel_arity i)
        (φ i.castSucc hi) (φ i.succ (Nat.le_succ_of_le hi)) ∈ J'.facts) ∧
    (∀ (i : Fin pI.len) (hi : k ≤ i.val + 1) (P : S.Rel) (hP : P ∈ pI.unaryPreds i),
      unaryFact P (pI.unaryPreds_arity i P hP) (φ i.succ hi) ∈ J'.facts)

theorem tailHom_zero_iff_hom (pI : PathPresentation S V) (e' : DataExample S W 1) :
    TailHom pI 0 (Nat.zero_le _) e'.inst (e'.tuple 0) ↔ pI.toExample.Hom e' := by
  constructor
  · rintro ⟨φ, hφ0, hedge, hunary⟩
    classical
    let ψ : V → W := fun a ↦
      if ha : ∃ j : Fin (pI.len + 1), pI.verts j = a then
        φ ha.choose (Nat.zero_le _)
      else
        e'.tuple 0
    have hψ_vert : ∀ j : Fin (pI.len + 1), ψ (pI.verts j) = φ j (Nat.zero_le _) := by
      intro j
      have hex : ∃ j' : Fin (pI.len + 1), pI.verts j' = pI.verts j := ⟨j, rfl⟩
      dsimp only [ψ]
      rw [dite_eq_left hex]
      have hEq : hex.choose = j := pI.verts_injective hex.choose_spec
      rw [hEq]
    refine DataExample.Hom.of_hom (ExampleHom.ofFun ψ (fun f hf ↦ ?_) (fun i ↦ ?_))
    · rcases pI.mem_toInstance_facts_iff.1 hf with ⟨i, rfl⟩ | ⟨i, P, hP, rfl⟩
      · rw [binaryFact_map, hψ_vert i.castSucc, hψ_vert i.succ]
        exact hedge i (Nat.zero_le _)
      · rw [unaryFact_map, hψ_vert i.succ]
        exact hunary i (Nat.zero_le _) P hP
    · have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      exact (hψ_vert 0).trans hφ0
  · intro hhom
    obtain ⟨h⟩ := hhom.nonempty
    refine ⟨fun j _ ↦ (h.toFun ⟨pI.verts j, pI.vert_mem_adom j⟩).1, h.map_tuple 0,
      fun i _ ↦ ?_, fun i _ P hP ↦ ?_⟩
    · have hf := pI.edge_mem_toInstance i
      have hmap := h.map_fact _ hf
      have hEq : (⟨pI.edgeRel i, fun l ↦
          (h.toFun ⟨(binaryFact (pI.edgeRel i) (pI.edgeRel_arity i)
            (pI.verts i.castSucc) (pI.verts i.succ)).args l,
            pI.toInstance.arg_mem_adom hf l⟩).1⟩ : Fact S W) =
          binaryFact (pI.edgeRel i) (pI.edgeRel_arity i)
            (h.toFun ⟨pI.verts i.castSucc, pI.vert_mem_adom i.castSucc⟩).1
            (h.toFun ⟨pI.verts i.succ, pI.vert_mem_adom i.succ⟩).1 := by
        refine Fact.ext_same_rel (funext fun l ↦ ?_)
        dsimp only [binaryFact]
        split_ifs <;> rfl
      rwa [← hEq]
    · have hf := pI.unary_mem_toInstance i hP
      exact h.map_fact _ hf

theorem tailHom_len_iff (pI : PathPresentation S V) (J' : DatabaseInstance S W) (x : W) :
    TailHom pI pI.len le_rfl J' x ↔
      ∀ (P : S.Rel) (hP : P ∈ pI.unaryPreds ⟨pI.len - 1, Nat.sub_lt pI.len_pos Nat.one_pos⟩),
        unaryFact P (pI.unaryPreds_arity _ P hP) x ∈ J'.facts := by
  constructor
  · rintro ⟨φ, hφ, _, hunary⟩ P hP
    let i : Fin pI.len := ⟨pI.len - 1, Nat.sub_lt pI.len_pos Nat.one_pos⟩
    have hi : pI.len ≤ i.val + 1 := by
      dsimp only [i]
      have := pI.len_pos
      omega
    have hu := hunary i hi P hP
    have hEq : i.succ = ⟨pI.len, Nat.lt_succ_self pI.len⟩ := Fin.ext (by
      simp only [Fin.val_succ, i]
      have := pI.len_pos
      omega)
    have hφEq : φ i.succ hi = x := by
      rw [← hφ]
      congr 1
    rwa [hφEq] at hu
  · intro hall
    refine ⟨fun _ _ ↦ x, rfl, fun i hi ↦ (Nat.not_le_of_gt i.isLt hi).elim, fun i hi P hP ↦ ?_⟩
    have hiEq : i = ⟨pI.len - 1, Nat.sub_lt pI.len_pos Nat.one_pos⟩ := Fin.ext (by
      change i.val = pI.len - 1
      have := i.isLt
      omega)
    subst hiEq
    exact hall P hP

theorem tailHom_zero_step_iff (pI : PathPresentation S V) (J' : DatabaseInstance S W) (x : W) :
    TailHom pI 0 (Nat.zero_le _) J' x ↔
      ∃ y : W,
        binaryFact (pI.edgeRel ⟨0, pI.len_pos⟩) (pI.edgeRel_arity ⟨0, pI.len_pos⟩) x y ∈ J'.facts ∧
        TailHom pI 1 pI.len_pos J' y := by
  constructor
  · rintro ⟨φ, hφ0, hedge, hunary⟩
    refine ⟨φ ⟨1, Nat.succ_lt_succ pI.len_pos⟩ (Nat.zero_le _), ?_,
      fun j _ ↦ φ j (Nat.zero_le _), rfl, fun i _ ↦ hedge i (Nat.zero_le _),
      fun i _ P hP ↦ hunary i (Nat.zero_le _) P hP⟩
    have he := hedge ⟨0, pI.len_pos⟩ le_rfl
    have h0 : φ (⟨0, pI.len_pos⟩ : Fin pI.len).castSucc le_rfl = x := hφ0
    rw [h0] at he
    exact he
  · rintro ⟨y, hxy, φ, hφ1, hedge, hunary⟩
    let ψ : (j : Fin (pI.len + 1)) → 0 ≤ j.val → W := fun j _ ↦
      if hj : j.val = 0 then x else φ j (Nat.pos_of_ne_zero hj)
    refine ⟨ψ, by simp [ψ], fun i _ ↦ ?_, fun i _ P hP ↦ ?_⟩
    · by_cases hi : i.val = 0
      · have hiEq : i = ⟨0, pI.len_pos⟩ := Fin.ext hi
        subst hiEq
        have h1 : ψ (⟨0, pI.len_pos⟩ : Fin pI.len).castSucc (Nat.zero_le _) = x := by simp [ψ]
        have h2 : ψ (⟨0, pI.len_pos⟩ : Fin pI.len).succ (Nat.zero_le _) = y := by
          simp only [ψ, Fin.val_succ, Nat.zero_add, one_ne_zero, ↓reduceDIte]
          exact hφ1
        rw [h1, h2]
        exact hxy
      · have h1 : ψ i.castSucc (Nat.zero_le _) = φ i.castSucc (Nat.pos_of_ne_zero hi) := by
          dsimp only [ψ]
          rw [dite_eq_right (by simpa [Fin.val_castSucc] using hi)]
        have h2 : ψ i.succ (Nat.zero_le _) = φ i.succ (Nat.succ_pos i.val) := by
          dsimp only [ψ]
          rw [dite_eq_right (by simp)]
        rw [h1, h2]
        exact hedge i (Nat.pos_of_ne_zero hi)
    · have h2 : ψ i.succ (Nat.zero_le _) = φ i.succ (Nat.succ_pos i.val) := by
        dsimp only [ψ]
        rw [dite_eq_right (by simp)]
      rw [h2]
      exact hunary i (Nat.succ_pos i.val) P hP

theorem tailHom_pos_step_iff (pI : PathPresentation S V) {k : ℕ} (hk0 : 1 ≤ k)
    (hk : k < pI.len) (J' : DatabaseInstance S W) (x : W) :
    TailHom pI k hk.le J' x ↔
      (∀ (P : S.Rel) (hP : P ∈ pI.unaryPreds ⟨k - 1, by omega⟩),
        unaryFact P (pI.unaryPreds_arity _ P hP) x ∈ J'.facts) ∧
      ∃ y : W,
        binaryFact (pI.edgeRel ⟨k, hk⟩) (pI.edgeRel_arity ⟨k, hk⟩) x y ∈ J'.facts ∧
        TailHom pI (k + 1) (Nat.succ_le_of_lt hk) J' y := by
  constructor
  · rintro ⟨φ, hφk, hedge, hunary⟩
    refine ⟨fun P hP ↦ ?_, φ ⟨k + 1, Nat.succ_lt_succ hk⟩ (Nat.le_succ k), ?_,
      fun j hj ↦ φ j (Nat.le_of_succ_le hj), rfl,
      fun i hi ↦ hedge i (Nat.le_of_succ_le hi),
      fun i hi P hP ↦ hunary i (Nat.le_of_succ_le hi) P hP⟩
    · let i : Fin pI.len := ⟨k - 1, by omega⟩
      have hi : k ≤ i.val + 1 := by dsimp only [i]; omega
      have hu := hunary i hi P hP
      have hEq : i.succ = ⟨k, Nat.lt_succ_of_le hk.le⟩ := Fin.ext (by
        simp only [Fin.val_succ, i]; omega)
      have hφEq : φ i.succ hi = x := by
        rw [← hφk]
        congr 1
      rwa [hφEq] at hu
    · have he := hedge ⟨k, hk⟩ le_rfl
      have hkEq : φ (⟨k, hk⟩ : Fin pI.len).castSucc le_rfl = x := hφk
      rw [hkEq] at he
      exact he
  · rintro ⟨hU, y, hxy, φ, hφk1, hedge, hunary⟩
    let ψ : (j : Fin (pI.len + 1)) → k ≤ j.val → W := fun j hj ↦
      if hjeq : j.val = k then x else φ j (by omega)
    refine ⟨ψ, by simp [ψ], fun i hi ↦ ?_, fun i hi P hP ↦ ?_⟩
    · by_cases hieq : i.val = k
      · have hiEq : i = ⟨k, hk⟩ := Fin.ext hieq
        subst hiEq
        have h1 : ψ (⟨k, hk⟩ : Fin pI.len).castSucc hi = x := by simp [ψ]
        have h2 : ψ (⟨k, hk⟩ : Fin pI.len).succ (Nat.le_succ_of_le hi) = y := by
          simp only [ψ, Fin.val_succ, Nat.succ_ne_self, ↓reduceDIte]
          exact hφk1
        rw [h1, h2]
        exact hxy
      · have h1 : ψ i.castSucc hi = φ i.castSucc (by simp only [Fin.val_castSucc]; omega) := by
          dsimp only [ψ]
          rw [dite_eq_right (by simpa [Fin.val_castSucc] using hieq)]
        have h2 : ψ i.succ (Nat.le_succ_of_le hi) =
            φ i.succ (by simp only [Fin.val_succ]; omega) := by
          dsimp only [ψ]
          rw [dite_eq_right (by simp only [Fin.val_succ]; omega)]
        rw [h1, h2]
        exact hedge i (by omega)
    · by_cases hieq : i.val + 1 = k
      · have hval : ψ i.succ hi = x := by
          dsimp only [ψ]
          rw [dite_eq_left (by simp only [Fin.val_succ]; omega)]
        rw [hval]
        have hiEq : i = ⟨k - 1, by omega⟩ := Fin.ext (by change i.val = k - 1; omega)
        have hP' : P ∈ pI.unaryPreds ⟨k - 1, by omega⟩ := hiEq ▸ hP
        exact hU P hP'
      · have h1 : ψ i.succ hi = φ i.succ (by simp only [Fin.val_succ]; omega) := by
          dsimp only [ψ]
          rw [dite_eq_right (by simp only [Fin.val_succ]; omega)]
        rw [h1]
        exact hunary i (by omega) P hP

end TailHomTheory

section DualConstruction

/-- Tags labeling the vertices `⟨b_j, f⟩` of the polynomial-size dual instance `D` in Lemma 1:
- `dummy` represents the dummy fact `∘` (`j = 0` or `n < j ≤ m`);
- `prevEdge j` represents `R_j(a_{j-1}, a_j)` (`1 ≤ j ≤ n`);
- `nextEdge j` represents `R_{j+1}(a_j, a_{j+1})` (`0 ≤ j ≤ n - 1`);
- `unary j P` represents `P(a_j)` (`1 ≤ j ≤ n` and `P(a_j) ∈ I`). -/
inductive DualTag (S : Schema.{u}) : Type u
  /-- The dummy label `∘`. -/
  | dummy : DualTag S
  /-- The incoming edge label `R_j(a_{j-1}, a_j)`. -/
  | prevEdge (j : ℕ) : DualTag S
  /-- The outgoing edge label `R_{j+1}(a_j, a_{j+1})`. -/
  | nextEdge (j : ℕ) : DualTag S
  /-- The unary fact label `P(a_j)`. -/
  | unary (j : ℕ) (P : S.Rel) : DualTag S

namespace DualTag

variable {S : Schema.{u}} {V : Type v} {W : Type w} {Z : Type z}

/-- The finite set of tags attached to level `j` of `J` in the construction of `D`. -/
noncomputable def validTags (pI : PathPresentation S V) (j : ℕ) : Finset (DualTag S) := by
  classical
  exact
    if j = 0 then
      {.dummy, .nextEdge 0}
    else if hj : j < pI.len then
      {.prevEdge j, .nextEdge j} ∪ (pI.unaryPreds ⟨j - 1, by omega⟩).image (DualTag.unary j)
    else if hj2 : j = pI.len then
      {.prevEdge j} ∪
        (pI.unaryPreds ⟨j - 1, by have := pI.len_pos; omega⟩).image (DualTag.unary j)
    else
      {.dummy}

theorem mem_validTags_zero_iff (pI : PathPresentation S V) {t : DualTag S} :
    t ∈ validTags pI 0 ↔ t = .dummy ∨ t = .nextEdge 0 := by
  classical
  simp only [validTags, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]

theorem mem_validTags_mid_iff (pI : PathPresentation S V) {j : ℕ} (hj0 : 1 ≤ j)
    (hj : j < pI.len) {t : DualTag S} :
    t ∈ validTags pI j ↔
      t = .prevEdge j ∨ t = .nextEdge j ∨
        ∃ P ∈ pI.unaryPreds ⟨j - 1, by omega⟩, t = .unary j P := by
  classical
  have hne0 : j ≠ 0 := by omega
  simp only [validTags, hne0, ↓reduceIte, hj, ↓reduceDIte, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ((rfl | rfl) | ⟨P, hP, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨P, hP, rfl⟩)
  · rintro (rfl | rfl | ⟨P, hP, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨P, hP, rfl⟩

theorem mem_validTags_len_iff (pI : PathPresentation S V) {t : DualTag S} :
    t ∈ validTags pI pI.len ↔
      t = .prevEdge pI.len ∨
        ∃ P ∈ pI.unaryPreds ⟨pI.len - 1, Nat.sub_lt pI.len_pos Nat.one_pos⟩,
          t = .unary pI.len P := by
  classical
  have hne0 : pI.len ≠ 0 := pI.len_pos.ne'
  simp only [validTags, hne0, ↓reduceIte, lt_irrefl, ↓reduceDIte, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨P, hP, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨P, hP, rfl⟩
  · rintro (rfl | ⟨P, hP, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨P, hP, rfl⟩

theorem mem_validTags_gt_iff (pI : PathPresentation S V) {j : ℕ} (hj : pI.len < j)
    {t : DualTag S} :
    t ∈ validTags pI j ↔ t = .dummy := by
  classical
  have hne0 : j ≠ 0 := by omega
  have hnotlt : ¬ j < pI.len := by omega
  have hne : j ≠ pI.len := by omega
  simp only [validTags, hne0, ↓reduceIte, hnotlt, hne, ↓reduceDIte, Finset.mem_singleton]

theorem card_validTags_le (pI : PathPresentation S V) (j : ℕ) :
    (validTags pI j).card ≤ pI.toInstance.size + 1 := by
  classical
  have hlen := pI.len_le_size
  have hpos := pI.len_pos
  by_cases h0 : j = 0
  · subst h0
    unfold validTags
    simp only [↓reduceIte]
    have hcard : ({DualTag.dummy, DualTag.nextEdge 0} : Finset (DualTag S)).card ≤ 2 :=
      Finset.card_le_two
    omega
  · by_cases hlt : j < pI.len
    · unfold validTags
      simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
      have hu := pI.unary_card_le_size_sub_len ⟨j - 1, by omega⟩
      have hlen2 : 2 ≤ pI.len := by omega
      calc
        (({DualTag.prevEdge j, DualTag.nextEdge j} : Finset (DualTag S)) ∪
            (pI.unaryPreds ⟨j - 1, by omega⟩).image (DualTag.unary j)).card
            ≤ ({DualTag.prevEdge j, DualTag.nextEdge j} : Finset (DualTag S)).card +
              ((pI.unaryPreds ⟨j - 1, by omega⟩).image (DualTag.unary j)).card :=
              Finset.card_union_le _ _
        _ ≤ 2 + (pI.unaryPreds ⟨j - 1, by omega⟩).card :=
            Nat.add_le_add Finset.card_le_two Finset.card_image_le
        _ ≤ pI.toInstance.size + 1 := by omega
    · by_cases heq : j = pI.len
      · subst heq
        unfold validTags
        simp only [h0, ↓reduceIte, lt_irrefl, ↓reduceDIte]
        have hu := pI.unary_card_le_size_sub_len ⟨pI.len - 1, by omega⟩
        calc
          (({DualTag.prevEdge pI.len} : Finset (DualTag S)) ∪
              (pI.unaryPreds ⟨pI.len - 1, by omega⟩).image (DualTag.unary pI.len)).card
              ≤ ({DualTag.prevEdge pI.len} : Finset (DualTag S)).card +
                ((pI.unaryPreds ⟨pI.len - 1, by omega⟩).image (DualTag.unary pI.len)).card :=
                Finset.card_union_le _ _
          _ ≤ 1 + (pI.unaryPreds ⟨pI.len - 1, by omega⟩).card :=
              Nat.add_le_add (by simp) Finset.card_image_le
          _ ≤ pI.toInstance.size + 1 := by omega
      · unfold validTags
        simp only [h0, ↓reduceIte, hlt, heq, ↓reduceDIte, Finset.card_singleton]
        omega

/-- Binary facts of the dual instance `D` for a path pair `(pI, pJ)`. -/
noncomputable def dualEdgeFacts (pI : PathPresentation S V) (pJ : PathPresentation S W) :
    Finset (Fact S (Fin (pJ.len + 1) × DualTag S)) := by
  classical
  exact Finset.univ.biUnion fun i : Fin pJ.len ↦
    ((validTags pI i.val ×ˢ validTags pI (i.val + 1)).filter fun p ↦
      ¬ (i.val < pI.len ∧ p.1 = .nextEdge i.val ∧ p.2 = .prevEdge (i.val + 1))).image fun p ↦
        binaryFact (pJ.edgeRel i) (pJ.edgeRel_arity i) (i.castSucc, p.1) (i.succ, p.2)

/-- Unary facts of the dual instance `D` for a path pair `(pI, pJ)`. -/
noncomputable def dualUnaryFacts (pI : PathPresentation S V) (pJ : PathPresentation S W) :
    Finset (Fact S (Fin (pJ.len + 1) × DualTag S)) := by
  classical
  exact Finset.univ.biUnion fun i : Fin pJ.len ↦
    (pJ.unaryPreds i).attach.biUnion fun P ↦
      ((validTags pI (i.val + 1)).filter fun t' ↦
        ¬ (i.val < pI.len ∧ t' = .unary (i.val + 1) P.1)).image fun t' ↦
          unaryFact P.1 (pJ.unaryPreds_arity i P.1 P.2) (i.succ, t')

/-- The polynomial-size dual database instance `D` constructed in the proof of Lemma 1. -/
noncomputable def dualInstance (pI : PathPresentation S V) (pJ : PathPresentation S W) :
    DatabaseInstance S (Fin (pJ.len + 1) × DualTag S) := by
  classical
  exact ⟨dualEdgeFacts pI pJ ∪ dualUnaryFacts pI pJ⟩

theorem mem_dualInstance_facts_iff (pI : PathPresentation S V) (pJ : PathPresentation S W)
    {f : Fact S (Fin (pJ.len + 1) × DualTag S)} :
    f ∈ (dualInstance pI pJ).facts ↔
      (∃ (i : Fin pJ.len) (t t' : DualTag S),
        t ∈ validTags pI i.val ∧ t' ∈ validTags pI (i.val + 1) ∧
        ¬ (i.val < pI.len ∧ t = .nextEdge i.val ∧ t' = .prevEdge (i.val + 1)) ∧
        f = binaryFact (pJ.edgeRel i) (pJ.edgeRel_arity i) (i.castSucc, t) (i.succ, t')) ∨
      (∃ (i : Fin pJ.len) (P : S.Rel) (hP : P ∈ pJ.unaryPreds i) (t' : DualTag S),
        t' ∈ validTags pI (i.val + 1) ∧
        ¬ (i.val < pI.len ∧ t' = .unary (i.val + 1) P) ∧
        f = unaryFact P (pJ.unaryPreds_arity i P hP) (i.succ, t')) := by
  classical
  simp only [dualInstance, dualEdgeFacts, dualUnaryFacts, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_attach, Subtype.exists, Prod.exists]
  constructor
  · rintro (⟨i, t, t', ⟨⟨ht, ht'⟩, hok⟩, rfl⟩ | ⟨i, P, hP, t', ⟨ht', hok⟩, rfl⟩)
    · exact Or.inl ⟨i, t, t', ht, ht', hok, rfl⟩
    · exact Or.inr ⟨i, P, hP, t', ht', hok, rfl⟩
  · rintro (⟨i, t, t', ht, ht', hok, rfl⟩ | ⟨i, P, hP, t', ht', hok, rfl⟩)
    · exact Or.inl ⟨i, t, t', ⟨⟨ht, ht'⟩, hok⟩, rfl⟩
    · exact Or.inr ⟨i, P, hP, t', ⟨ht', hok⟩, rfl⟩

/-- Size bound `|D| ≤ |J| · (|I| + 1)²` (Lemma 1). -/
theorem dualInstance_size_le (pI : PathPresentation S V) (pJ : PathPresentation S W) :
    (dualInstance pI pJ).size ≤ pJ.toInstance.size * (pI.toInstance.size + 1) ^ 2 := by
  classical
  have hedge : (dualEdgeFacts pI pJ).card ≤ pJ.len * (pI.toInstance.size + 1) ^ 2 := by
    unfold dualEdgeFacts
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ i : Fin pJ.len, (((validTags pI i.val ×ˢ validTags pI (i.val + 1)).filter fun p ↦
            ¬ (i.val < pI.len ∧ p.1 = .nextEdge i.val ∧ p.2 = .prevEdge (i.val + 1))).image
            fun p ↦ binaryFact (pJ.edgeRel i) (pJ.edgeRel_arity i)
              (i.castSucc, p.1) (i.succ, p.2)).card
          ≤ ∑ _i : Fin pJ.len, (pI.toInstance.size + 1) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
        rw [Finset.card_product, sq]
        exact Nat.mul_le_mul (card_validTags_le pI i.val) (card_validTags_le pI (i.val + 1))
      _ = pJ.len * (pI.toInstance.size + 1) ^ 2 := by
        simp [Fintype.card_fin]
  have hunary : (dualUnaryFacts pI pJ).card ≤
      (∑ i : Fin pJ.len, (pJ.unaryPreds i).card) * (pI.toInstance.size + 1) ^ 2 := by
    unfold dualUnaryFacts
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ i : Fin pJ.len, ((pJ.unaryPreds i).attach.biUnion fun P ↦
          ((validTags pI (i.val + 1)).filter fun t' ↦
            ¬ (i.val < pI.len ∧ t' = .unary (i.val + 1) P.1)).image fun t' ↦
              unaryFact P.1 (pJ.unaryPreds_arity i P.1 P.2) (i.succ, t')).card
          ≤ ∑ i : Fin pJ.len, (pJ.unaryPreds i).card * (pI.toInstance.size + 1) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.card_biUnion_le.trans ?_
        calc
          ∑ P ∈ (pJ.unaryPreds i).attach,
              (((validTags pI (i.val + 1)).filter fun t' ↦
                ¬ (i.val < pI.len ∧ t' = .unary (i.val + 1) P.1)).image fun t' ↦
                  unaryFact P.1 (pJ.unaryPreds_arity i P.1 P.2) (i.succ, t')).card
              ≤ ∑ _P ∈ (pJ.unaryPreds i).attach, (pI.toInstance.size + 1) ^ 2 := by
            refine Finset.sum_le_sum fun P _ ↦ ?_
            refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
            have hc := card_validTags_le pI (i.val + 1)
            have h1 : 1 ≤ pI.toInstance.size + 1 := Nat.succ_le_succ (Nat.zero_le _)
            calc
              (validTags pI (i.val + 1)).card ≤ pI.toInstance.size + 1 := hc
              _ = (pI.toInstance.size + 1) * 1 := (Nat.mul_one _).symm
              _ ≤ (pI.toInstance.size + 1) * (pI.toInstance.size + 1) :=
                  Nat.mul_le_mul_left _ h1
              _ = (pI.toInstance.size + 1) ^ 2 := (sq _).symm
          _ = (pJ.unaryPreds i).card * (pI.toInstance.size + 1) ^ 2 := by
            rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_attach]
      _ = (∑ i : Fin pJ.len, (pJ.unaryPreds i).card) * (pI.toInstance.size + 1) ^ 2 :=
        (Finset.sum_mul _ _ _).symm
  rw [DatabaseInstance.size_eq_card]
  change (dualEdgeFacts pI pJ ∪ dualUnaryFacts pI pJ).card ≤ _
  calc
    (dualEdgeFacts pI pJ ∪ dualUnaryFacts pI pJ).card
        ≤ (dualEdgeFacts pI pJ).card + (dualUnaryFacts pI pJ).card := Finset.card_union_le _ _
    _ ≤ pJ.len * (pI.toInstance.size + 1) ^ 2 +
          (∑ i : Fin pJ.len, (pJ.unaryPreds i).card) * (pI.toInstance.size + 1) ^ 2 :=
        Nat.add_le_add hedge hunary
    _ = (pJ.len + ∑ i : Fin pJ.len, (pJ.unaryPreds i).card) * (pI.toInstance.size + 1) ^ 2 := by
        ring
    _ = pJ.toInstance.size * (pI.toInstance.size + 1) ^ 2 := by rw [pJ.size_eq]

/-- The distinguished root `d = ⟨b₀, R₁(a₀, a₁)⟩` lies in `adom(D)` whenever `n ≥ 2` or
`I` has at least one unary fact at `a₁`. -/
theorem dualRoot_mem_adom (pI : PathPresentation S V) (pJ : PathPresentation S W)
    (hne : 1 < pI.len ∨ (pI.unaryPreds ⟨0, pI.len_pos⟩).Nonempty) :
    ((0 : Fin (pJ.len + 1)), DualTag.nextEdge 0) ∈ (dualInstance pI pJ).adom := by
  have h0tag : DualTag.nextEdge 0 ∈ validTags pI 0 :=
    (mem_validTags_zero_iff pI).2 (Or.inr rfl)
  have hcast0 : (⟨0, pJ.len_pos⟩ : Fin pJ.len).castSucc = (0 : Fin (pJ.len + 1)) := Fin.ext rfl
  rcases hne with hgt | ⟨P, hP⟩
  · have h1tag : DualTag.nextEdge 1 ∈ validTags pI 1 :=
      (mem_validTags_mid_iff pI le_rfl hgt).2 (Or.inr (Or.inl rfl))
    have hf : binaryFact (pJ.edgeRel ⟨0, pJ.len_pos⟩) (pJ.edgeRel_arity ⟨0, pJ.len_pos⟩)
        ((0 : Fin (pJ.len + 1)), DualTag.nextEdge 0)
        ((⟨0, pJ.len_pos⟩ : Fin pJ.len).succ, DualTag.nextEdge 1) ∈
        (dualInstance pI pJ).facts := by
      rw [← hcast0]
      refine (mem_dualInstance_facts_iff pI pJ).2 (Or.inl ⟨⟨0, pJ.len_pos⟩,
        .nextEdge 0, .nextEdge 1, h0tag, h1tag, ?_, rfl⟩)
      rintro ⟨_, _, hcontra⟩
      cases hcontra
    exact binaryFact_fst_mem_adom hf
  · have h1tag : DualTag.unary 1 P ∈ validTags pI 1 := by
      by_cases hgt : 1 < pI.len
      · exact (mem_validTags_mid_iff pI le_rfl hgt).2 (Or.inr (Or.inr ⟨P, hP, rfl⟩))
      · have hlen1 : pI.len = 1 := by have := pI.len_pos; omega
        rw [← hlen1]
        refine (mem_validTags_len_iff pI).2 (Or.inr ⟨P, ?_, by rw [hlen1]⟩)
        have hidx : (⟨pI.len - 1, Nat.sub_lt pI.len_pos Nat.one_pos⟩ : Fin pI.len) =
            ⟨0, pI.len_pos⟩ := Fin.ext (by change pI.len - 1 = 0; omega)
        rwa [hidx]
    have hf : binaryFact (pJ.edgeRel ⟨0, pJ.len_pos⟩) (pJ.edgeRel_arity ⟨0, pJ.len_pos⟩)
        ((0 : Fin (pJ.len + 1)), DualTag.nextEdge 0)
        ((⟨0, pJ.len_pos⟩ : Fin pJ.len).succ, DualTag.unary 1 P) ∈
        (dualInstance pI pJ).facts := by
      rw [← hcast0]
      refine (mem_dualInstance_facts_iff pI pJ).2 (Or.inl ⟨⟨0, pJ.len_pos⟩,
        .nextEdge 0, .unary 1 P, h0tag, h1tag, ?_, rfl⟩)
      rintro ⟨_, _, hcontra⟩
      cases hcontra
    exact binaryFact_fst_mem_adom hf

/-- The core polynomial-size dual data example `(D, d)` of Lemma 1 (when `(I, a₀) → (J, b₀)`
and `I` has either length `≥ 2` or a unary fact at `a₁`). -/
noncomputable def pathDualCoreExample (pI : PathPresentation S V) (pJ : PathPresentation S W)
    (hne : 1 < pI.len ∨ (pI.unaryPreds ⟨0, pI.len_pos⟩).Nonempty) :
    DataExample S (Fin (pJ.len + 1) × DualTag S) 1 where
  inst := dualInstance pI pJ
  tuple _ := (0, .nextEdge 0)
  tuple_mem_adom _ := dualRoot_mem_adom pI pJ hne

@[simp]
theorem pathDualCoreExample_inst (pI : PathPresentation S V) (pJ : PathPresentation S W)
    (hne : 1 < pI.len ∨ (pI.unaryPreds ⟨0, pI.len_pos⟩).Nonempty) :
    (pathDualCoreExample pI pJ hne).inst = dualInstance pI pJ := by rfl

@[simp]
theorem pathDualCoreExample_tuple (pI : PathPresentation S V) (pJ : PathPresentation S W)
    (hne : 1 < pI.len ∨ (pI.unaryPreds ⟨0, pI.len_pos⟩).Nonempty) (i : Fin 1) :
    (pathDualCoreExample pI pJ hne).tuple i = (0, .nextEdge 0) := by rfl

/-- First projection is a homomorphism `(D, d) → (J, b₀)`. -/
theorem pathDualCoreExample_hom_target (pI : PathPresentation S V) (pJ : PathPresentation S W)
    (hne : 1 < pI.len ∨ (pI.unaryPreds ⟨0, pI.len_pos⟩).Nonempty) :
    (pathDualCoreExample pI pJ hne).Hom pJ.toExample := by
  refine DataExample.Hom.of_hom
    (ExampleHom.ofFun (fun x ↦ pJ.verts x.1) (fun f hf ↦ ?_) (fun _ ↦ rfl))
  rcases (mem_dualInstance_facts_iff pI pJ).1 hf with
    ⟨i, t, t', _, _, _, rfl⟩ | ⟨i, P, hP, t', _, _, rfl⟩
  · rw [binaryFact_map]
    exact pJ.edge_mem_toInstance i
  · rw [unaryFact_map]
    exact pJ.unary_mem_toInstance i hP

/-- Claim `(*)` in the proof of Lemma 1: for all `1 ≤ i ≤ n` and `t ∈ validTags pI i`,
`(I_i, a_i) → (D, (i, t))` implies `t = prevEdge i`. -/
private theorem tailHom_dualInstance_imp_prevEdge (pI : PathPresentation S V)
    (pJ : PathPresentation S W) (hhom : pI.toExample.Hom pJ.toExample) :
    ∀ d : ℕ, ∀ i : ℕ, (hi1 : 1 ≤ i) → (hi : i ≤ pI.len) → (hd : pI.len - i = d) →
      ∀ t ∈ validTags pI i,
        TailHom pI i hi (dualInstance pI pJ) (⟨i, by
          obtain ⟨hnm, _, _⟩ := (path_hom_iff pI pJ).1 hhom
          omega⟩, t) →
        t = .prevEdge i := by
  obtain ⟨hnm, hedgeEq, _⟩ := (path_hom_iff pI pJ).1 hhom
  intro d
  induction d with
  | zero =>
    intro i hi1 hi hd t ht htail
    have hin : i = pI.len := by omega
    subst hin
    rcases (mem_validTags_len_iff pI).1 ht with rfl | ⟨P, hP, rfl⟩
    · rfl
    · exfalso
      have hu := (tailHom_len_iff pI (dualInstance pI pJ) _).1 htail P hP
      rcases (mem_dualInstance_facts_iff pI pJ).1 hu with
        ⟨j, _, _, _, _, _, heq⟩ | ⟨j, P', hP', t', _, hok, heq⟩
      · exact unaryFact_ne_binaryFact P (pJ.edgeRel j) (pI.unaryPreds_arity _ P hP)
          (pJ.edgeRel_arity j) _ _ _ heq
      · obtain ⟨hPP', hpair⟩ := unaryFact_inj heq
        subst hPP'
        have hjval : j.val + 1 = pI.len := congrArg (fun x ↦ x.1.val) hpair.symm
        have htEq : t' = .unary pI.len P := congrArg Prod.snd hpair.symm
        apply hok
        refine ⟨by omega, ?_⟩
        rw [htEq, hjval]
  | succ d ih =>
    intro i hi1 hi hd t ht htail
    have hilt : i < pI.len := by omega
    obtain ⟨hU, y, hxy, htailNext⟩ :=
      (tailHom_pos_step_iff pI hi1 hilt (dualInstance pI pJ) _).1 htail
    rcases (mem_validTags_mid_iff pI hi1 hilt).1 ht with rfl | rfl | ⟨P, hP, rfl⟩
    · rfl
    · exfalso
      rcases (mem_dualInstance_facts_iff pI pJ).1 hxy with
        ⟨j, t₁, t₂, _, ht₂, hok, heq⟩ | ⟨j, P, hP, _, _, _, heq⟩
      · obtain ⟨_, hfst, hsnd⟩ := binaryFact_inj heq
        have hjval : j.val = i := congrArg (fun x ↦ x.1.val) hfst.symm
        have ht₁Eq : t₁ = .nextEdge i := congrArg Prod.snd hfst.symm
        have hyEq : y = (⟨i + 1, by omega⟩, t₂) := by
          rw [hsnd]
          exact Prod.ext (Fin.ext (by simp only [Fin.val_succ]; omega)) rfl
        rw [hyEq] at htailNext
        have ht₂' : t₂ ∈ validTags pI (i + 1) := by rwa [← hjval]
        have hprev : t₂ = .prevEdge (i + 1) :=
          ih (i + 1) (by omega) (Nat.succ_le_of_lt hilt) (by omega) t₂ ht₂' htailNext
        apply hok
        refine ⟨by omega, ?_, ?_⟩
        · rw [ht₁Eq, hjval]
        · rw [hprev, hjval]
      · exact (unaryFact_ne_binaryFact P (pI.edgeRel ⟨i, hilt⟩)
          (pJ.unaryPreds_arity j P hP) (pI.edgeRel_arity ⟨i, hilt⟩) _ _ _ heq.symm).elim
    · exfalso
      have hu := hU P hP
      rcases (mem_dualInstance_facts_iff pI pJ).1 hu with
        ⟨j, _, _, _, _, _, heq⟩ | ⟨j, P', hP', t', _, hok, heq⟩
      · exact unaryFact_ne_binaryFact P (pJ.edgeRel j) (pI.unaryPreds_arity _ P hP)
          (pJ.edgeRel_arity j) _ _ _ heq
      · obtain ⟨hPP', hpair⟩ := unaryFact_inj heq
        subst hPP'
        have hjval : j.val + 1 = i := congrArg (fun x ↦ x.1.val) hpair.symm
        have htEq : t' = .unary i P := congrArg Prod.snd hpair.symm
        apply hok
        refine ⟨by omega, ?_⟩
        rw [htEq, hjval]

/-- Direction 1 of Lemma 1: `(I, a₀) ⇸ (D, d)`. -/
theorem not_hom_pathDualCoreExample (pI : PathPresentation S V) (pJ : PathPresentation S W)
    (hhom : pI.toExample.Hom pJ.toExample)
    (hne : 1 < pI.len ∨ (pI.unaryPreds ⟨0, pI.len_pos⟩).Nonempty) :
    ¬ pI.toExample.Hom (pathDualCoreExample pI pJ hne) := by
  intro hItoD
  have htail0 := (tailHom_zero_iff_hom pI (pathDualCoreExample pI pJ hne)).2 hItoD
  obtain ⟨y, hxy, htail1⟩ := (tailHom_zero_step_iff pI (dualInstance pI pJ) _).1 htail0
  rcases (mem_dualInstance_facts_iff pI pJ).1 hxy with
    ⟨j, t₁, t₂, _, ht₂, hok, heq⟩ | ⟨j, P, hP, _, _, _, heq⟩
  · obtain ⟨_, hfst, hsnd⟩ := binaryFact_inj heq
    have hjval : j.val = 0 := congrArg (fun x ↦ x.1.val) hfst.symm
    have ht₁Eq : t₁ = .nextEdge 0 := congrArg Prod.snd hfst.symm
    obtain ⟨hnm, _, _⟩ := (path_hom_iff pI pJ).1 hhom
    have hposI := pI.len_pos
    have hyEq : y = (⟨1, by omega⟩, t₂) := by
      rw [hsnd]
      exact Prod.ext (Fin.ext (by simp only [Fin.val_succ]; omega)) rfl
    rw [hyEq] at htail1
    have ht₂' : t₂ ∈ validTags pI 1 := by
      have h01 : j.val + 1 = 1 := by omega
      rwa [← h01]
    have hprev : t₂ = .prevEdge 1 :=
      tailHom_dualInstance_imp_prevEdge pI pJ hhom (pI.len - 1) 1 le_rfl pI.len_pos rfl
        t₂ ht₂' htail1
    apply hok
    refine ⟨by omega, ?_, ?_⟩
    · rw [ht₁Eq, hjval]
    · rw [hprev, hjval]
  · exact unaryFact_ne_binaryFact P (pI.edgeRel ⟨0, pI.len_pos⟩)
      (pJ.unaryPreds_arity j P hP) (pI.edgeRel_arity ⟨0, pI.len_pos⟩) _ _ _ heq.symm

/-- Tag assigned by the Direction-2 homomorphism `g : J' → D` to an element `x` at level `i`. -/
private noncomputable def tagFor (pI : PathPresentation S V) (J' : DatabaseInstance S Z)
    (i : ℕ) (x : Z) : DualTag S := by
  classical
  exact
    if h0 : i = 0 then
      if TailHom pI 0 (Nat.zero_le _) J' x then .dummy else .nextEdge 0
    else if hle : i ≤ pI.len then
      if TailHom pI i hle J' x then
        .prevEdge i
      else if hu : ∃ (P : S.Rel) (hP : P ∈ pI.unaryPreds ⟨i - 1, by omega⟩),
          unaryFact P (pI.unaryPreds_arity _ P hP) x ∉ J'.facts then
        .unary i hu.choose
      else
        .nextEdge i
    else
      .dummy

private theorem tagFor_mem_validTags (pI : PathPresentation S V) (J' : DatabaseInstance S Z)
    (i : ℕ) (x : Z) : tagFor pI J' i x ∈ validTags pI i := by
  classical
  dsimp only [tagFor]
  by_cases h0 : i = 0
  · subst h0
    rw [dite_eq_left rfl]
    split_ifs
    · exact (mem_validTags_zero_iff pI).2 (Or.inl rfl)
    · exact (mem_validTags_zero_iff pI).2 (Or.inr rfl)
  · rw [dite_eq_right h0]
    by_cases hle : i ≤ pI.len
    · rw [dite_eq_left hle]
      by_cases ht : TailHom pI i hle J' x
      · rw [ite_eq_left ht]
        by_cases hlt : i < pI.len
        · exact (mem_validTags_mid_iff pI (by omega) hlt).2 (Or.inl rfl)
        · have heq : i = pI.len := by omega
          subst heq
          exact (mem_validTags_len_iff pI).2 (Or.inl rfl)
      · rw [ite_eq_right ht]
        by_cases hu : ∃ (P : S.Rel) (hP : P ∈ pI.unaryPreds ⟨i - 1, by omega⟩),
            unaryFact P (pI.unaryPreds_arity _ P hP) x ∉ J'.facts
        · rw [dite_eq_left hu]
          have hP := hu.choose_spec.1
          by_cases hlt : i < pI.len
          · exact (mem_validTags_mid_iff pI (by omega) hlt).2
              (Or.inr (Or.inr ⟨hu.choose, hP, rfl⟩))
          · have heq : i = pI.len := by omega
            subst heq
            exact (mem_validTags_len_iff pI).2 (Or.inr ⟨hu.choose, hP, rfl⟩)
        · rw [dite_eq_right hu]
          have hlt : i < pI.len := by
            by_contra hnotlt
            have heq : i = pI.len := by omega
            subst heq
            apply ht
            refine (tailHom_len_iff pI J' x).2 fun P hP ↦ ?_
            by_contra hnotmem
            exact hu ⟨P, hP, hnotmem⟩
          exact (mem_validTags_mid_iff pI (by omega) hlt).2 (Or.inr (Or.inl rfl))
    · rw [dite_eq_right hle]
      exact (mem_validTags_gt_iff pI (by omega)).2 rfl

private theorem tailHom_of_tagFor_eq_prevEdge {pI : PathPresentation S V}
    {J' : DatabaseInstance S Z} {i : ℕ} (hi1 : 1 ≤ i) (hle : i ≤ pI.len) {x : Z}
    (htag : tagFor pI J' i x = .prevEdge i) : TailHom pI i hle J' x := by
  classical
  dsimp only [tagFor] at htag
  rw [dite_eq_right (by omega), dite_eq_left hle] at htag
  by_contra hnot
  rw [ite_eq_right hnot] at htag
  by_cases hu : ∃ (P : S.Rel) (hP : P ∈ pI.unaryPreds ⟨i - 1, by omega⟩),
      unaryFact P (pI.unaryPreds_arity _ P hP) x ∉ J'.facts
  · rw [dite_eq_left hu] at htag; cases htag
  · rw [dite_eq_right hu] at htag; cases htag

private theorem not_mem_of_tagFor_eq_unary {pI : PathPresentation S V}
    {J' : DatabaseInstance S Z} {i : ℕ} (hi1 : 1 ≤ i) (hle : i ≤ pI.len) {P : S.Rel} {x : Z}
    (htag : tagFor pI J' i x = .unary i P) :
    ∃ hP : P ∈ pI.unaryPreds ⟨i - 1, by omega⟩,
      unaryFact P (pI.unaryPreds_arity _ P hP) x ∉ J'.facts := by
  classical
  dsimp only [tagFor] at htag
  rw [dite_eq_right (by omega), dite_eq_left hle] at htag
  by_cases ht : TailHom pI i hle J' x
  · rw [ite_eq_left ht] at htag
    cases htag
  · rw [ite_eq_right ht] at htag
    by_cases hu : ∃ (P' : S.Rel) (hP' : P' ∈ pI.unaryPreds ⟨i - 1, by omega⟩),
        unaryFact P' (pI.unaryPreds_arity _ P' hP') x ∉ J'.facts
    · rw [dite_eq_left hu] at htag
      have hPEq : hu.choose = P := by cases htag; rfl
      subst hPEq
      exact hu.choose_spec
    · rw [dite_eq_right hu] at htag
      cases htag

private theorem tagFor_eq_nextEdge_spec {pI : PathPresentation S V}
    {J' : DatabaseInstance S Z} {i : ℕ} (hilt : i < pI.len) {x : Z}
    (htag : tagFor pI J' i x = .nextEdge i) :
    ¬ TailHom pI i hilt.le J' x ∧
      (∀ (hi1 : 1 ≤ i) (P : S.Rel) (hP : P ∈ pI.unaryPreds ⟨i - 1, by omega⟩),
        unaryFact P (pI.unaryPreds_arity _ P hP) x ∈ J'.facts) := by
  classical
  dsimp only [tagFor] at htag
  by_cases h0 : i = 0
  · subst h0
    rw [dite_eq_left rfl] at htag
    refine ⟨?_, fun hi1 ↦ by omega⟩
    intro ht0
    rw [ite_eq_left ht0] at htag
    cases htag
  · rw [dite_eq_right h0, dite_eq_left hilt.le] at htag
    by_cases hti : TailHom pI i hilt.le J' x
    · rw [ite_eq_left hti] at htag
      cases htag
    · rw [ite_eq_right hti] at htag
      by_cases hu : ∃ (P : S.Rel) (hP : P ∈ pI.unaryPreds ⟨i - 1, by omega⟩),
          unaryFact P (pI.unaryPreds_arity _ P hP) x ∉ J'.facts
      · rw [dite_eq_left hu] at htag
        cases htag
      · refine ⟨hti, fun _ P hP ↦ ?_⟩
        by_contra hnotmem
        exact hu ⟨P, hP, hnotmem⟩

/-- Direction 2 of Lemma 1: for every `(J', b') → (J, b₀)` with `(I, a₀) ⇸ (J', b')`,
there is a homomorphism `(J', b') → (D, d)`. -/
theorem hom_pathDualCoreExample_of_not_hom (pI : PathPresentation S V)
    (pJ : PathPresentation S W) (hhom : pI.toExample.Hom pJ.toExample)
    (hne : 1 < pI.len ∨ (pI.unaryPreds ⟨0, pI.len_pos⟩).Nonempty)
    {e' : DataExample S Z 1} (he'J : e'.Hom pJ.toExample) (hno : ¬ pI.toExample.Hom e') :
    e'.Hom (pathDualCoreExample pI pJ hne) := by
  classical
  obtain ⟨hnm, hedgeEq, _⟩ := (path_hom_iff pI pJ).1 hhom
  obtain ⟨h⟩ := he'J.nonempty
  have hidx_ex : ∀ a : e'.inst.adom, ∃ j : Fin (pJ.len + 1), pJ.verts j = (h.toFun a).1 :=
    fun a ↦ pJ.mem_adom_iff.1 (h.toFun a).2
  let idx : e'.inst.adom → Fin (pJ.len + 1) := fun a ↦ (hidx_ex a).choose
  have hidx_spec : ∀ a : e'.inst.adom, pJ.verts (idx a) = (h.toFun a).1 :=
    fun a ↦ (hidx_ex a).choose_spec
  let gFun : e'.inst.adom → Fin (pJ.len + 1) × DualTag S :=
    fun a ↦ (idx a, tagFor pI e'.inst (idx a).val a.1)
  have hg_fact : ∀ f (hf : f ∈ e'.inst.facts),
      (⟨f.rel, fun l ↦ gFun ⟨f.args l, e'.inst.arg_mem_adom hf l⟩⟩ :
        Fact S (Fin (pJ.len + 1) × DualTag S)) ∈ (dualInstance pI pJ).facts := by
    intro f hf
    have hmap := h.map_fact f hf
    rcases pJ.mem_toInstance_facts_iff.1 hmap with ⟨i, hi⟩ | ⟨i, P, hP, hi⟩
    · -- Binary fact in `e'` mapping to edge `i` of `pJ`
      have hrel : f.rel = pJ.edgeRel i := congrArg Fact.rel hi
      have harity : S.arity f.rel = 2 := hrel ▸ pJ.edgeRel_arity i
      let a : e'.inst.adom := ⟨f.args ⟨0, by omega⟩, e'.inst.arg_mem_adom hf ⟨0, by omega⟩⟩
      let a' : e'.inst.adom := ⟨f.args ⟨1, by omega⟩, e'.inst.arg_mem_adom hf ⟨1, by omega⟩⟩
      have h0 := fact_args_congr_eq hi 0 (by dsimp; omega)
        (by dsimp [binaryFact]; rw [pJ.edgeRel_arity i]; omega)
      have h1 := fact_args_congr_eq hi 1 (by dsimp; omega)
        (by dsimp [binaryFact]; rw [pJ.edgeRel_arity i]; omega)
      dsimp only [binaryFact] at h0 h1
      simp only [↓reduceIte, one_ne_zero] at h0 h1
      have hidx_a : idx a = i.castSucc := pJ.verts_injective ((hidx_spec a).trans h0)
      have hidx_a' : idx a' = i.succ := pJ.verts_injective ((hidx_spec a').trans h1)
      have hfact_eq : (⟨f.rel, fun l ↦ gFun ⟨f.args l, e'.inst.arg_mem_adom hf l⟩⟩ :
          Fact S (Fin (pJ.len + 1) × DualTag S)) =
          binaryFact (pJ.edgeRel i) (pJ.edgeRel_arity i)
            (i.castSucc, tagFor pI e'.inst i.val a.1)
            (i.succ, tagFor pI e'.inst (i.val + 1) a'.1) := by
        rw [fact_eq_binaryFact (f := ⟨f.rel, fun l ↦ gFun ⟨f.args l, e'.inst.arg_mem_adom hf l⟩⟩)
          harity]
        exact binaryFact_congr hrel
          (Prod.ext hidx_a (by dsimp only [gFun]; rw [hidx_a]; rfl))
          (Prod.ext hidx_a' (by dsimp only [gFun]; rw [hidx_a']; rfl))
      rw [hfact_eq]
      refine (mem_dualInstance_facts_iff pI pJ).2 (Or.inl ⟨i,
        tagFor pI e'.inst i.val a.1, tagFor pI e'.inst (i.val + 1) a'.1,
        tagFor_mem_validTags pI e'.inst i.val a.1,
        tagFor_mem_validTags pI e'.inst (i.val + 1) a'.1, ?_, rfl⟩)
      rintro ⟨hilt, hta, hta'⟩
      have hrelI : pI.edgeRel ⟨i.val, hilt⟩ = pJ.edgeRel i := hedgeEq ⟨i.val, hilt⟩
      have hbin_in : binaryFact (pI.edgeRel ⟨i.val, hilt⟩) (pI.edgeRel_arity ⟨i.val, hilt⟩)
          a.1 a'.1 ∈ e'.inst.facts := by
        have hbinEq : binaryFact (pI.edgeRel ⟨i.val, hilt⟩) (pI.edgeRel_arity ⟨i.val, hilt⟩)
            a.1 a'.1 = f := by
          rw [fact_eq_binaryFact harity]
          exact binaryFact_congr (hrelI.trans hrel.symm) rfl rfl
        rwa [hbinEq]
      have htail_a' : TailHom pI (i.val + 1) (Nat.succ_le_of_lt hilt) e'.inst a'.1 :=
        tailHom_of_tagFor_eq_prevEdge (Nat.succ_pos i.val) (Nat.succ_le_of_lt hilt) hta'
      obtain ⟨hnotTail, hU⟩ := tagFor_eq_nextEdge_spec hilt hta
      apply hnotTail
      by_cases hi0 : i.val = 0
      · have hstep0 : TailHom pI 0 (Nat.zero_le _) e'.inst a.1 := by
          refine (tailHom_zero_step_iff pI e'.inst a.1).2 ⟨a'.1, ?_, ?_⟩
          · have hiEq : (⟨i.val, hilt⟩ : Fin pI.len) = ⟨0, pI.len_pos⟩ := Fin.ext hi0
            rw [← hiEq]; exact hbin_in
          · convert htail_a' using 1; omega
        convert hstep0
      · exact (tailHom_pos_step_iff pI (by omega) hilt e'.inst a.1).2
          ⟨hU (by omega), a'.1, hbin_in, htail_a'⟩
    · -- Unary fact in `e'` mapping to `P(b_{i+1})` in `pJ`
      have hrel : f.rel = P := congrArg Fact.rel hi
      have harity : S.arity f.rel = 1 := hrel ▸ pJ.unaryPreds_arity i P hP
      let a : e'.inst.adom := ⟨f.args ⟨0, by omega⟩, e'.inst.arg_mem_adom hf ⟨0, by omega⟩⟩
      have h0 := fact_args_congr_eq hi 0 (by dsimp; omega)
        (by dsimp [unaryFact]; rw [pJ.unaryPreds_arity i P hP]; omega)
      dsimp only [unaryFact] at h0
      have hidx_a : idx a = i.succ := pJ.verts_injective ((hidx_spec a).trans h0)
      have hfact_eq : (⟨f.rel, fun l ↦ gFun ⟨f.args l, e'.inst.arg_mem_adom hf l⟩⟩ :
          Fact S (Fin (pJ.len + 1) × DualTag S)) =
          unaryFact P (pJ.unaryPreds_arity i P hP)
            (i.succ, tagFor pI e'.inst (i.val + 1) a.1) := by
        rw [fact_eq_unaryFact (f := ⟨f.rel, fun l ↦ gFun ⟨f.args l, e'.inst.arg_mem_adom hf l⟩⟩)
          harity]
        exact unaryFact_congr hrel (Prod.ext hidx_a (by dsimp only [gFun]; rw [hidx_a]; rfl))
      rw [hfact_eq]
      refine (mem_dualInstance_facts_iff pI pJ).2 (Or.inr ⟨i, P, hP,
        tagFor pI e'.inst (i.val + 1) a.1,
        tagFor_mem_validTags pI e'.inst (i.val + 1) a.1, ?_, rfl⟩)
      rintro ⟨hilt, hta⟩
      obtain ⟨hPI, hnotmem⟩ :=
        not_mem_of_tagFor_eq_unary (Nat.succ_pos i.val) (Nat.succ_le_of_lt hilt) hta
      apply hnotmem
      have hfEq := fact_eq_unaryFact harity
      have hunEq : unaryFact P (pI.unaryPreds_arity _ P hPI) a.1 = f := by
        rw [hfEq]
        exact unaryFact_congr hrel.symm rfl
      rwa [hunEq]
  refine DataExample.Hom.of_hom ⟨⟨fun a ↦ ⟨gFun a, ?_⟩, hg_fact⟩, ?_⟩
  · obtain ⟨f, hf, l, hfl⟩ := DatabaseInstance.mem_adom_iff.1 a.2
    have hsub : (⟨f.args l, e'.inst.arg_mem_adom hf l⟩ : e'.inst.adom) = a := Subtype.ext hfl
    rw [← hsub]
    exact (dualInstance pI pJ).arg_mem_adom (hg_fact f hf) l
  · intro l
    have hl0 : l = 0 := Subsingleton.elim l 0
    subst hl0
    let a0 : e'.inst.adom := ⟨e'.tuple 0, e'.tuple_mem_adom 0⟩
    have hidx0 : idx a0 = 0 := pJ.verts_injective ((hidx_spec a0).trans (h.map_tuple 0))
    have hno0 : ¬ TailHom pI 0 (Nat.zero_le _) e'.inst a0.1 :=
      fun ht ↦ hno ((tailHom_zero_iff_hom pI e').1 ht)
    change (idx a0, tagFor pI e'.inst (idx a0).val a0.1) = (0, .nextEdge 0)
    refine Prod.ext hidx0 ?_
    rw [hidx0]
    dsimp only [tagFor, Fin.val_zero]
    rw [dite_eq_left rfl, ite_eq_right hno0]

/-- Core duality theorem for the polynomial-size construction `(D, d)` of Lemma 1. -/
theorem pathDualCoreExample_isHomDuality (pI : PathPresentation S V)
    (pJ : PathPresentation S W) (hhom : pI.toExample.Hom pJ.toExample)
    (hne : 1 < pI.len ∨ (pI.unaryPreds ⟨0, pI.len_pos⟩).Nonempty) :
    IsHomDualityRelativeTo pJ.toExample {pI.toExample} {pathDualCoreExample pI pJ hne} := by
  refine IsHomDualityRelativeTo.mk fun e' he'J ↦ ?_
  constructor
  · rintro ⟨f, hf, hfe'⟩ d hd he'd
    rw [Finset.mem_singleton.1 hf] at hfe'
    rw [Finset.mem_singleton.1 hd] at he'd
    exact not_hom_pathDualCoreExample pI pJ hhom hne (hfe'.trans he'd)
  · intro hno
    refine ⟨pI.toExample, Finset.mem_singleton_self _, ?_⟩
    by_contra hnot
    exact hno (pathDualCoreExample pI pJ hne) (Finset.mem_singleton_self _)
      (hom_pathDualCoreExample_of_not_hom pI pJ hhom hne he'J hnot)

end DualTag

/-- **Lemma 1** (`lem:path-dual`): For all path examples `(I, a₀)` and `(J, b₀)`, there exists a
data example `(D, d)` of size at most `|J| · (|I| + 1)²` such that `({(I, a₀)}, {(D, d)})` is a
homomorphism duality relative to `(J, b₀)`. -/
theorem exists_path_hom_duality {S : Schema.{u}} {V : Type v} {W : Type w}
    {eI : DataExample S V 1} {eJ : DataExample S W 1}
    (hI : IsPathExample eI) (hJ : IsPathExample eJ) :
    ∃ eD : DataExample S ℕ 1,
      eD.inst.size ≤ eJ.inst.size * (eI.inst.size + 1) ^ 2 ∧
      IsHomDualityRelativeTo eJ {eI} {eD} := by
  obtain ⟨pI, rfl⟩ := hI
  obtain ⟨pJ, rfl⟩ := hJ
  by_cases hhom : pI.toExample.Hom pJ.toExample
  · by_cases hne : 1 < pI.len ∨ (pI.unaryPreds ⟨0, pI.len_pos⟩).Nonempty
    · -- Main case: polynomial-size dual construction `(D, d)`
      let eD0 := DualTag.pathDualCoreExample pI pJ hne
      obtain ⟨eD, hsizeEq, hIso⟩ := eD0.exists_iso_nat
      refine ⟨eD, hsizeEq.le.trans (DualTag.dualInstance_size_le pI pJ), ?_⟩
      refine IsHomDualityRelativeTo.mk fun e' he'J ↦ ?_
      have hcore := (DualTag.pathDualCoreExample_isHomDuality pI pJ hhom hne).iff_of_hom he'J
      refine hcore.trans ⟨fun hno d hd he'd ↦ ?_, fun hno d hd he'd ↦ ?_⟩
      · rw [Finset.mem_singleton.1 hd] at he'd
        exact hno eD0 (Finset.mem_singleton_self _) (he'd.trans hIso.mpr)
      · rw [Finset.mem_singleton.1 hd] at he'd
        exact hno eD (Finset.mem_singleton_self _) (he'd.trans hIso.mp)
    · -- Edge case `I = {R₁(a₀, a₁)}` (`n = 1` and no unary predicates at `a₁`)
      push Not at hne
      have hlen1 : pI.len = 1 := by have := pI.len_pos; omega
      have huEmpty : pI.unaryPreds ⟨0, pI.len_pos⟩ = ∅ := hne.2
      let R₁ : S.Rel := pI.edgeRel ⟨0, pI.len_pos⟩
      have hR₁ : S.arity R₁ = 2 := pI.edgeRel_arity ⟨0, pI.len_pos⟩
      let fD : Fact S ℕ := binaryFact R₁ hR₁ 1 0
      let instD : DatabaseInstance S ℕ := ⟨{fD}⟩
      have h0adom : (0 : ℕ) ∈ instD.adom :=
        binaryFact_snd_mem_adom (Finset.mem_singleton_self fD)
      let eD : DataExample S ℕ 1 := ⟨instD, fun _ ↦ 0, fun _ ↦ h0adom⟩
      have hsizeD : eD.inst.size ≤ pJ.toInstance.size * (pI.toInstance.size + 1) ^ 2 := by
        have hJpos : 1 ≤ pJ.toInstance.size := pJ.len_pos.trans_le pJ.len_le_size
        have h1 : 1 ≤ (pI.toInstance.size + 1) ^ 2 :=
          Nat.one_le_pow 2 _ (Nat.succ_le_succ (Nat.zero_le _))
        rw [DatabaseInstance.size_eq_card]
        change ({fD} : Finset (Fact S ℕ)).card ≤ _
        rw [Finset.card_singleton]
        exact (Nat.mul_one 1).symm.le.trans (Nat.mul_le_mul hJpos h1)
      refine ⟨eD, hsizeD, IsHomDualityRelativeTo.mk fun e' he'J ↦ ?_⟩
      obtain ⟨hnm, hedgeEq, _⟩ := (path_hom_iff pI pJ).1 hhom
      obtain ⟨h⟩ := he'J.nonempty
      have hItoe' : pI.toExample.Hom e' := by
        obtain ⟨f, hf, l, hfl⟩ := DatabaseInstance.mem_adom_iff.1 (e'.tuple_mem_adom 0)
        have hmap := h.map_fact f hf
        rcases pJ.mem_toInstance_facts_iff.1 hmap with ⟨j, hj⟩ | ⟨j, P, hP, hj⟩
        · have hrel : f.rel = pJ.edgeRel j := congrArg Fact.rel hj
          have harity : S.arity f.rel = 2 := hrel ▸ pJ.edgeRel_arity j
          have hlEq := fact_args_congr_eq hj l.val l.isLt
            (by dsimp [binaryFact]; rw [pJ.edgeRel_arity j]; have := l.isLt; omega)
          have hsub : (⟨f.args l, e'.inst.arg_mem_adom hf l⟩ : e'.inst.adom) =
              ⟨e'.tuple 0, e'.tuple_mem_adom 0⟩ := Subtype.ext hfl
          have hval : (h.toFun ⟨f.args l, e'.inst.arg_mem_adom hf l⟩).1 = pJ.verts 0 := by
            rw [hsub]
            exact h.map_tuple 0
          dsimp only [binaryFact] at hlEq
          rw [hval] at hlEq
          split_ifs at hlEq with hl0
          · have hj0 : j.val = 0 := congrArg Fin.val (pJ.verts_injective hlEq).symm
            have hR1j : R₁ = pJ.edgeRel j := by
              have hjEq : j = ⟨0, lt_of_lt_of_le pI.len_pos hnm⟩ := Fin.ext hj0
              rw [hjEq]; exact hedgeEq ⟨0, pI.len_pos⟩
            have harg0 : f.args ⟨0, by omega⟩ = e'.tuple 0 := by
              have hl' : l = ⟨0, by omega⟩ := Fin.ext hl0
              rwa [← hl']
            have hbin : binaryFact R₁ hR₁ (e'.tuple 0) (f.args ⟨1, by omega⟩) ∈ e'.inst.facts := by
              have hbinEq : binaryFact R₁ hR₁ (e'.tuple 0) (f.args ⟨1, by omega⟩) =
                  binaryFact f.rel harity (f.args ⟨0, by omega⟩) (f.args ⟨1, by omega⟩) :=
                binaryFact_congr (hR1j.trans hrel.symm) harg0.symm rfl
              rw [hbinEq, ← fact_eq_binaryFact harity]; exact hf
            refine (tailHom_zero_iff_hom pI e').1
              ((tailHom_zero_step_iff pI e'.inst (e'.tuple 0)).2 ⟨f.args ⟨1, by omega⟩, hbin, ?_⟩)
            have htail1 : TailHom pI pI.len le_rfl e'.inst (f.args ⟨1, by omega⟩) := by
              rw [tailHom_len_iff]; intro P hP
              have hidxEq : (⟨pI.len - 1, Nat.sub_lt pI.len_pos Nat.one_pos⟩ : Fin pI.len) =
                  ⟨0, pI.len_pos⟩ := Fin.ext (by change pI.len - 1 = 0; omega)
              rw [hidxEq, huEmpty] at hP; exact (Finset.notMem_empty P hP).elim
            have h1len : (1 : ℕ) = pI.len := hlen1.symm; convert htail1
          · exfalso
            have hfin := congrArg Fin.val (pJ.verts_injective hlEq)
            simp only [Fin.val_zero, Fin.val_succ] at hfin; omega
        · exfalso
          have hrel : f.rel = P := congrArg Fact.rel hj
          have harity : S.arity f.rel = 1 := hrel ▸ pJ.unaryPreds_arity j P hP
          have hlEq := fact_args_congr_eq hj l.val l.isLt
            (by dsimp [unaryFact]; rw [pJ.unaryPreds_arity j P hP]; have := l.isLt; omega)
          have hsub : (⟨f.args l, e'.inst.arg_mem_adom hf l⟩ : e'.inst.adom) =
              ⟨e'.tuple 0, e'.tuple_mem_adom 0⟩ := Subtype.ext hfl
          have hval : (h.toFun ⟨f.args l, e'.inst.arg_mem_adom hf l⟩).1 = pJ.verts 0 := by
            rw [hsub]; exact h.map_tuple 0
          dsimp only [unaryFact] at hlEq; rw [hval] at hlEq
          have hfin := congrArg Fin.val (pJ.verts_injective hlEq)
          simp only [Fin.val_zero, Fin.val_succ] at hfin; omega
      have hnot_to_D : ¬ e'.Hom eD := by
        intro he'D
        obtain ⟨g⟩ := (hItoe'.trans he'D).nonempty
        have hf := pI.edge_mem_toInstance ⟨0, pI.len_pos⟩
        have hmem : (⟨R₁, fun l ↦ (g.toFun ⟨(binaryFact R₁ hR₁ (pI.verts 0)
            (pI.verts ⟨1, Nat.succ_lt_succ pI.len_pos⟩)).args l,
            pI.toInstance.arg_mem_adom hf l⟩).1⟩ : Fact S ℕ) = fD :=
          Finset.mem_singleton.1 (g.map_fact _ hf)
        have h0 := fact_args_congr_eq hmem 0 (by rw [hR₁]; omega)
          (by dsimp [fD, binaryFact]; omega)
        dsimp only [fD, binaryFact] at h0; simp only [↓reduceIte] at h0
        have h0' : (0 : ℕ) = 1 := (g.map_tuple 0).symm.trans h0; omega
      exact ⟨fun _ d hd he'd ↦ by rw [Finset.mem_singleton.1 hd] at he'd; exact hnot_to_D he'd,
        fun _ ↦ ⟨pI.toExample, Finset.mem_singleton_self _, hItoe'⟩⟩
  · -- Case `(I, a₀) ⇸ (J, b₀)`: take `(D, d) := (J, b₀)` reindexed into `ℕ`
    obtain ⟨eD, hsizeEq, hIso⟩ := pJ.toExample.exists_iso_nat
    have hsize : eD.inst.size ≤ pJ.toInstance.size * (pI.toInstance.size + 1) ^ 2 := by
      rw [hsizeEq]
      have h1 : 1 ≤ (pI.toInstance.size + 1) ^ 2 :=
        Nat.one_le_pow 2 _ (Nat.succ_le_succ (Nat.zero_le _))
      exact (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ h1)
    refine ⟨eD, hsize, IsHomDualityRelativeTo.mk fun e' he'J ↦ ?_⟩
    constructor
    · rintro ⟨f, hf, hfe'⟩
      rw [Finset.mem_singleton.1 hf] at hfe'
      exact (hhom (hfe'.trans he'J)).elim
    · intro hno
      exact (hno eD (Finset.mem_singleton_self _) (he'J.trans hIso.mp)).elim

end DualConstruction

end Papers.arxiv_2312_03407
