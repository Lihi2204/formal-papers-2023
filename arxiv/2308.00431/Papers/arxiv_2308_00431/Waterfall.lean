module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Coward, Emiliano Morini, Bryan Tan,
   Theo Drane, George Constantinides, "Datapath Verification via Word-Level E-Graph Rewriting",
   arXiv:2308.00431, https://arxiv.org/abs/2308.00431. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.List.IsChainFromTo
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Logic.Relation
public import Papers.arxiv_2308_00431.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivalence Checking, Waterfall Soundness, and E-Graph Semantics (`arXiv:2308.00431`)

This module formalizes combinational equivalence checking, the verification waterfall and
Assume-Guarantee soundness theorems (`main.tex:168-211, 447-451`), abstract e-graph
representation and semantic soundness (`main.tex:218-234, 337, 372, 375`), constructive rewrite
and e-class merge preservation, phase-ordering independence, and the integer e-graph rewriting
example of Figure 3 (`main.tex:222-232`).

## Main results

- `Papers.arxiv_2308_00431.equivalence_equivOn`: combinational equivalence under input
  constraints `P` is an equivalence relation and a congruence on `RTLExpr`.
- `Papers.arxiv_2308_00431.waterfall_sound`: soundness of a multi-step equivalence waterfall
  (`main.tex:184, 208`, Fig. 2), using `Cslib.Foundations.Data.List.IsChainFromTo`.
- `Papers.arxiv_2308_00431.assumeGuarantee_waterfall_sound`,
  `Papers.arxiv_2308_00431.assumeGuarantee_same_extracted`: two-sided e-graph Assume-Guarantee
  waterfall soundness (`main.tex:447-451`, Fig. 6).
- `Papers.arxiv_2308_00431.EGraph.represents_equiv_of_same_eclass`,
  `Papers.arxiv_2308_00431.EGraph.addNode_semanticallySound`,
  `Papers.arxiv_2308_00431.EGraph.mergePair_semanticallySound`: semantic soundness and
  monotonicity of constructive e-graph rewriting and e-class merging (`main.tex:220, 372`).
- `Papers.arxiv_2308_00431.fig3_integer_rewrite_equiv`,
  `Papers.arxiv_2308_00431.fig3_egraph_stage2_sound`: the integer e-graph rewriting example
  of Figure 3 (`main.tex:222-232`).
-/

public section

namespace Papers.arxiv_2308_00431

section EquivalenceChecking

variable {Var : Type*} {widthOf : Var → ℕ} {P Q : RTLEnv widthOf → Prop}

private theorem extBitVec_cast (s : Signage) (wOut : ℕ) {w₁ w₂ : ℕ} (h : w₁ = w₂)
    (x : BitVec w₁) :
    extBitVec s wOut (x.cast h) = extBitVec s wOut x := by
  subst h
  rfl

/-- Reflexivity of combinational equivalence checking under constraints `P`. -/
theorem equivOn_refl (e : RTLExpr widthOf) : EquivOn P e e := by
  rw [equivOn_iff]
  exact ⟨rfl, fun _ _ ↦ rfl⟩

/-- Symmetry of combinational equivalence checking under constraints `P`. -/
theorem equivOn_symm {e₁ e₂ : RTLExpr widthOf} (h : EquivOn P e₁ e₂) : EquivOn P e₂ e₁ := by
  rw [equivOn_iff] at h ⊢
  rcases h with ⟨hw, hev⟩
  refine ⟨hw.symm, fun ρ hρ ↦ ?_⟩
  have hρ' := hev ρ hρ
  rw [← hρ']
  simp

/-- Transitivity of combinational equivalence checking under constraints `P`. -/
theorem equivOn_trans {e₁ e₂ e₃ : RTLExpr widthOf}
    (h₁₂ : EquivOn P e₁ e₂) (h₂₃ : EquivOn P e₂ e₃) : EquivOn P e₁ e₃ := by
  rw [equivOn_iff] at h₁₂ h₂₃ ⊢
  rcases h₁₂ with ⟨hw₁₂, hev₁₂⟩
  rcases h₂₃ with ⟨hw₂₃, hev₂₃⟩
  refine ⟨hw₁₂.trans hw₂₃, fun ρ hρ ↦ ?_⟩
  have h1 := hev₁₂ ρ hρ
  have h2 := hev₂₃ ρ hρ
  calc
    (e₁.eval ρ).cast (hw₁₂.trans hw₂₃) = ((e₁.eval ρ).cast hw₁₂).cast hw₂₃ := by simp
    _ = (e₂.eval ρ).cast hw₂₃ := by rw [h1]
    _ = e₃.eval ρ := h2

/-- Combinational equivalence under input constraints `P` is an `Equivalence` relation
(`main.tex:168`). -/
theorem equivalence_equivOn : Equivalence (EquivOn (widthOf := widthOf) P) :=
  ⟨equivOn_refl, equivOn_symm, equivOn_trans⟩

/-- Equivalence under weaker input constraints `Q` implies equivalence under stronger constraints
`P`. -/
theorem equivOn_of_imp (hPQ : ∀ ρ, P ρ → Q ρ) {e₁ e₂ : RTLExpr widthOf}
    (h : EquivOn Q e₁ e₂) : EquivOn P e₁ e₂ := by
  rw [equivOn_iff] at h ⊢
  rcases h with ⟨hw, hev⟩
  exact ⟨hw, fun ρ hρ ↦ hev ρ (hPQ ρ hρ)⟩

/-- Congruence of `EquivOn` under binary RTL operators. -/
theorem equivOn_binOp (op : BinOp) (wOut : ℕ) (sOut sL sR : Signage)
    {l₁ l₂ r₁ r₂ : RTLExpr widthOf}
    (hl : EquivOn P l₁ l₂) (hr : EquivOn P r₁ r₂) :
    EquivOn P (.binOp op wOut sOut sL l₁ sR r₁) (.binOp op wOut sOut sL l₂ sR r₂) := by
  rw [equivOn_iff] at hl hr ⊢
  rcases hl with ⟨hwl, hevl⟩
  rcases hr with ⟨hwr, hevr⟩
  refine ⟨rfl, fun ρ hρ ↦ ?_⟩
  have hl' := hevl ρ hρ
  have hr' := hevr ρ hρ
  simp only [RTLExpr.eval_binOp]
  cases op with
  | add =>
      simp only [evalBinOp_add, ← hl', ← hr', extBitVec_cast]
      rfl
  | mul =>
      simp only [evalBinOp_mul, ← hl', ← hr', extBitVec_cast]
      rfl
  | shl =>
      simp only [evalBinOp_shl, ← hl', ← hr', extBitVec_cast, BitVec.toNat_cast]
      rfl
  | lshr =>
      simp only [evalBinOp_lshr, ← hl', ← hr', extBitVec_cast, BitVec.toNat_cast]
      rfl
  | ashr =>
      simp only [evalBinOp_ashr, ← hl', ← hr', extBitVec_cast, BitVec.toNat_cast]
      rfl

/-- Congruence of `EquivOn` under multiplexer (`SEL`) nodes. -/
theorem equivOn_mux (wOut : ℕ) (sOut sT sF : Signage)
    {c₁ c₂ t₁ t₂ f₁ f₂ : RTLExpr widthOf}
    (hc : EquivOn P c₁ c₂) (ht : EquivOn P t₁ t₂) (hf : EquivOn P f₁ f₂) :
    EquivOn P (.mux wOut sOut c₁ sT t₁ sF f₁) (.mux wOut sOut c₂ sT t₂ sF f₂) := by
  rw [equivOn_iff] at hc ht hf ⊢
  rcases hc with ⟨hwc, hevc⟩
  rcases ht with ⟨hwt, hevt⟩
  rcases hf with ⟨hwf, hevf⟩
  refine ⟨rfl, fun ρ hρ ↦ ?_⟩
  have hc' := hevc ρ hρ
  have ht' := hevt ρ hρ
  have hf' := hevf ρ hρ
  simp only [RTLExpr.eval_mux, ← hc', ← ht', ← hf', BitVec.toNat_cast, extBitVec_cast]
  rfl

/-- Congruence of `EquivOn` under explicit bitwidth/signage casts. -/
theorem equivOn_cast (wOut : ℕ) (sOut sIn : Signage) {e₁ e₂ : RTLExpr widthOf}
    (he : EquivOn P e₁ e₂) :
    EquivOn P (.cast wOut sOut sIn e₁) (.cast wOut sOut sIn e₂) := by
  rw [equivOn_iff] at he ⊢
  rcases he with ⟨hwe, heve⟩
  refine ⟨rfl, fun ρ hρ ↦ ?_⟩
  have he' := heve ρ hρ
  simp only [RTLExpr.eval_cast, ← he', extBitVec_cast]
  rfl

/-- Reflexive-transitive closure of `EquivOn P` collapses to `EquivOn P`. -/
theorem equivOn_of_reflTransGen {e₁ e₂ : RTLExpr widthOf}
    (h : Relation.ReflTransGen (EquivOn P) e₁ e₂) : EquivOn P e₁ e₂ := by
  induction h with
  | refl => exact equivOn_refl _
  | tail _ hstep ih => exact equivOn_trans ih hstep

/-- Equivalence closure of `EquivOn P` collapses to `EquivOn P`. -/
theorem equivOn_of_eqvGen {e₁ e₂ : RTLExpr widthOf}
    (h : Relation.EqvGen (EquivOn P) e₁ e₂) : EquivOn P e₁ e₂ := by
  induction h with
  | rel _ _ hrel => exact hrel
  | refl _ => exact equivOn_refl _
  | symm _ _ _ ih => exact equivOn_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact equivOn_trans ih₁ ih₂

/-- **Waterfall Soundness Theorem** (`main.tex:184, 208`, Fig. 2): if a sequence of intermediate
designs `chain = [spec, w₁, ..., wₙ, impl]` satisfies pairwise combinational equivalence under
constraints `P`, then `spec` and `impl` are equivalent under `P`. -/
theorem waterfall_sound {chain : List (RTLExpr widthOf)} {spec impl : RTLExpr widthOf}
    (hchain : chain.IsChainFromTo (EquivOn P) spec impl) :
    EquivOn P spec impl :=
  equivOn_of_reflTransGen hchain.reflTransGen

/-- Step-indexed waterfall soundness using `Cslib.Foundations.Relation.RelatesInSteps`. -/
theorem waterfall_sound_of_relatesInSteps {spec impl : RTLExpr widthOf} {n : ℕ}
    (h : Relation.RelatesInSteps (EquivOn P) spec impl n) :
    EquivOn P spec impl :=
  equivOn_of_reflTransGen h.reflTransGen

/-- **Two-Sided E-Graph Assume-Guarantee Soundness Theorem** (`main.tex:447-451`, Fig. 6):
given intermediate equivalence chains `S ≅ S₁ ≅ ... ≅ Sₙ ≅ S*` and `I ≅ I₁ ≅ ... ≅ Iₘ ≅ I*`
together with the central equivalence check `S* ≅ I*`, specification `S` and implementation `I`
are equivalent under `P`. -/
theorem assumeGuarantee_waterfall_sound
    {specChain implChain : List (RTLExpr widthOf)}
    {spec specStar impl implStar : RTLExpr widthOf}
    (hSpec : specChain.IsChainFromTo (EquivOn P) spec specStar)
    (hImpl : implChain.IsChainFromTo (EquivOn P) impl implStar)
    (hCentral : EquivOn P specStar implStar) :
    EquivOn P spec impl :=
  equivOn_trans (waterfall_sound hSpec)
    (equivOn_trans hCentral (equivOn_symm (waterfall_sound hImpl)))

/-- **Merged E-Class Waterfall Corollary** (`main.tex:375, 447-451, 489`): when the e-graph
merges specification `S` and implementation `I` into the same e-class so that identical
extracted designs `S* = I* = common` are produced, the two intermediate proof chains alone
establish `S ≅ I` with no residual central check. -/
theorem assumeGuarantee_same_extracted
    {specChain implChain : List (RTLExpr widthOf)}
    {spec impl common : RTLExpr widthOf}
    (hSpec : specChain.IsChainFromTo (EquivOn P) spec common)
    (hImpl : implChain.IsChainFromTo (EquivOn P) impl common) :
    EquivOn P spec impl :=
  assumeGuarantee_waterfall_sound hSpec hImpl (equivOn_refl common)

end EquivalenceChecking

section EGraphSemantics

variable {Op C N Val : Type*}

/-- Structural induction principle for `EGraph.Represents` (which is a nested inductive via
`List.Forall₂`). -/
theorem EGraph.Represents.recOn_term {G : EGraph Op C N}
    {motive : C → Term Op → Prop}
    (hstep : ∀ (n : N) (ts : List (Term Op)),
      List.Forall₂ G.Represents (G.children n) ts →
      List.Forall₂ motive (G.children n) ts →
      motive (G.eclass n) (.node (G.op n) ts)) :
    ∀ {c : C} {t : Term Op}, G.Represents c t → motive c t
  | _, .node _ _, .node n ts hchildren =>
      hstep n ts hchildren (aux hchildren)
where
  aux : ∀ {cs : List C} {ts : List (Term Op)},
      List.Forall₂ G.Represents cs ts → List.Forall₂ motive cs ts
    | [], [], .nil => .nil
    | _ :: _, _ :: _, .cons hhd htl =>
        .cons (EGraph.Represents.recOn_term hstep hhd) (aux htl)

/-- Every expression `t` represented by e-class `c` in a semantically sound e-graph evaluates
to `sem c` (`main.tex:218-221, 375`). -/
theorem EGraph.represents_eval_eq {G : EGraph Op C N}
    {interp : Op → List Val → Val} {sem : C → Val}
    (hsound : G.SemanticallySound interp sem)
    {c : C} {t : Term Op} (hrep : G.Represents c t) :
    t.eval interp = sem c := by
  rw [EGraph.semanticallySound_iff] at hsound
  refine EGraph.Represents.recOn_term (motive := fun c t ↦ t.eval interp = sem c) ?_ hrep
  intro n ts _ ih
  have hmap : ∀ {cs : List C} {us : List (Term Op)},
      List.Forall₂ (fun c t ↦ t.eval interp = sem c) cs us →
      us.map (Term.eval interp) = cs.map sem := by
    intro cs us h
    induction h with
    | nil => rfl
    | cons hHead _ ihList => simp [hHead, ihList]
  rw [Term.eval_node, hmap ih, hsound n]

/-- **Same E-Class Semantic Equivalence** (`main.tex:218, 375, 489`): in a semantically sound
e-graph, any two expressions represented by the same e-class evaluate to identical values. -/
theorem EGraph.represents_equiv_of_same_eclass {G : EGraph Op C N}
    {interp : Op → List Val → Val} {sem : C → Val}
    (hsound : G.SemanticallySound interp sem)
    {c : C} {t₁ t₂ : Term Op}
    (h₁ : G.Represents c t₁) (h₂ : G.Represents c t₂) :
    t₁.eval interp = t₂.eval interp := by
  rw [G.represents_eval_eq hsound h₁, G.represents_eval_eq hsound h₂]

/-- Constructively add a new e-node `(opNew, csNew)` into existing e-class `c` without removing
any existing e-nodes (`main.tex:220, 372`). -/
@[expose] def EGraph.addNode (G : EGraph Op C N) (c : C) (opNew : Op) (csNew : List C) :
    EGraph Op C (Option N) where
  eclass
    | none => c
    | some n => G.eclass n
  op
    | none => opNew
    | some n => G.op n
  children
    | none => csNew
    | some n => G.children n

/-- Constructive node addition is monotone: every previously represented expression remains
represented in the same e-class (`main.tex:220`). -/
theorem EGraph.addNode_represents_mono (G : EGraph Op C N) (c : C) (opNew : Op) (csNew : List C)
    {c' : C} {t : Term Op} (hrep : G.Represents c' t) :
    (G.addNode c opNew csNew).Represents c' t := by
  refine EGraph.Represents.recOn_term
    (motive := (G.addNode c opNew csNew).Represents) ?_ hrep
  intro n ts _ ih
  exact EGraph.Represents.node (G := G.addNode c opNew csNew) (some n) ts ih

/-- After constructively adding `(opNew, csNew)` to e-class `c`, the new expression is
represented by `c`. -/
theorem EGraph.addNode_represents_new (G : EGraph Op C N) (c : C) (opNew : Op) (csNew : List C)
    {ts : List (Term Op)} (hchildren : List.Forall₂ G.Represents csNew ts) :
    (G.addNode c opNew csNew).Represents c (.node opNew ts) := by
  have hmono : List.Forall₂ (G.addNode c opNew csNew).Represents csNew ts :=
    hchildren.imp fun _ _ h ↦ G.addNode_represents_mono c opNew csNew h
  exact EGraph.Represents.node (G := G.addNode c opNew csNew) none ts hmono

/-- Constructively adding a semantically valid e-node preserves e-graph semantic soundness
(`main.tex:220, 372`). -/
theorem EGraph.addNode_semanticallySound (G : EGraph Op C N)
    {interp : Op → List Val → Val} {sem : C → Val}
    (hsound : G.SemanticallySound interp sem)
    {c : C} {opNew : Op} {csNew : List C}
    (hnew : interp opNew (csNew.map sem) = sem c) :
    (G.addNode c opNew csNew).SemanticallySound interp sem := by
  rw [EGraph.semanticallySound_iff] at hsound ⊢
  intro n
  cases n with
  | none => exact hnew
  | some n => exact hsound n

/-- Quotient / relabel the e-classes of `G` along a class-merging map `q : C → C'`
(`main.tex:220, 372, 489`). -/
@[expose] def EGraph.mapClasses {C' : Type*} (G : EGraph Op C N) (q : C → C') :
    EGraph Op C' N where
  eclass n := q (G.eclass n)
  op := G.op
  children n := (G.children n).map q

/-- Class merging monotonically preserves all represented expressions under the quotient map `q`. -/
theorem EGraph.mapClasses_represents_mono {C' : Type*} (G : EGraph Op C N) (q : C → C')
    {c : C} {t : Term Op} (hrep : G.Represents c t) :
    (G.mapClasses q).Represents (q c) t := by
  refine EGraph.Represents.recOn_term
    (motive := fun c t ↦ (G.mapClasses q).Represents (q c) t) ?_ hrep
  intro n ts _ ih
  have hmap : List.Forall₂ (G.mapClasses q).Represents ((G.children n).map q) ts :=
    List.forall₂_map_left_iff.mpr ih
  exact EGraph.Represents.node (G := G.mapClasses q) n ts hmap

/-- Merging e-classes that share identical semantic values preserves semantic soundness. -/
theorem EGraph.mapClasses_semanticallySound {C' : Type*} (G : EGraph Op C N) (q : C → C')
    {interp : Op → List Val → Val} {sem : C → Val} {sem' : C' → Val}
    (hsound : G.SemanticallySound interp sem) (hcompat : ∀ c, sem' (q c) = sem c) :
    (G.mapClasses q).SemanticallySound interp sem' := by
  rw [EGraph.semanticallySound_iff] at hsound ⊢
  intro n
  change interp (G.op n) (((G.children n).map q).map sem') = sem' (q (G.eclass n))
  rw [List.map_map]
  have hcomp : sem' ∘ q = sem := funext hcompat
  rw [hcomp, hcompat (G.eclass n)]
  exact hsound n

/-- Merge two e-classes `c₁` and `c₂` into `c₁` (`main.tex:220, 489`). -/
@[expose] def EGraph.mergePair [DecidableEq C] (G : EGraph Op C N) (c₁ c₂ : C) :
    EGraph Op C N :=
  G.mapClasses fun c ↦ if c = c₂ then c₁ else c

/-- Merging two semantically equal e-classes `c₁, c₂` preserves semantic soundness. -/
theorem EGraph.mergePair_semanticallySound [DecidableEq C] (G : EGraph Op C N)
    {interp : Op → List Val → Val} {sem : C → Val}
    (hsound : G.SemanticallySound interp sem) {c₁ c₂ : C} (heq : sem c₁ = sem c₂) :
    (G.mergePair c₁ c₂).SemanticallySound interp sem := by
  refine G.mapClasses_semanticallySound (fun c ↦ if c = c₂ then c₁ else c) hsound fun c ↦ ?_
  by_cases hc : c = c₂
  · subst hc
    simp [heq]
  · simp [hc]

/-- After merging `c₁` and `c₂`, every term originally represented by `c₂` is represented by
`c₁`. -/
theorem EGraph.mergePair_represents_right [DecidableEq C] (G : EGraph Op C N)
    {c₁ c₂ : C} {t : Term Op} (h : G.Represents c₂ t) :
    (G.mergePair c₁ c₂).Represents c₁ t := by
  have hrep := G.mapClasses_represents_mono (fun c ↦ if c = c₂ then c₁ else c) h
  simpa [EGraph.mergePair] using hrep

/-- Disjoint union of two e-graphs `G₁` and `G₂` for dual-root initialization with specification
`S` and implementation `I` (`main.tex:337-346`). -/
@[expose] def EGraph.disjointUnion {C₁ C₂ N₁ N₂ : Type*}
    (G₁ : EGraph Op C₁ N₁) (G₂ : EGraph Op C₂ N₂) :
    EGraph Op (C₁ ⊕ C₂) (N₁ ⊕ N₂) where
  eclass
    | .inl n => .inl (G₁.eclass n)
    | .inr n => .inr (G₂.eclass n)
  op
    | .inl n => G₁.op n
    | .inr n => G₂.op n
  children
    | .inl n => (G₁.children n).map Sum.inl
    | .inr n => (G₂.children n).map Sum.inr

/-- Dual-root initialization preserves representation of all specification expressions from `G₁`. -/
theorem EGraph.disjointUnion_represents_left {C₁ C₂ N₁ N₂ : Type*}
    (G₁ : EGraph Op C₁ N₁) (G₂ : EGraph Op C₂ N₂)
    {c : C₁} {t : Term Op} (hrep : G₁.Represents c t) :
    (G₁.disjointUnion G₂).Represents (.inl c) t := by
  refine EGraph.Represents.recOn_term
    (motive := fun c t ↦ (G₁.disjointUnion G₂).Represents (.inl c) t) ?_ hrep
  intro n ts _ ih
  have hmap : List.Forall₂ (G₁.disjointUnion G₂).Represents
      ((G₁.children n).map Sum.inl) ts :=
    List.forall₂_map_left_iff.mpr ih
  exact EGraph.Represents.node (G := G₁.disjointUnion G₂) (.inl n) ts hmap

/-- Dual-root initialization preserves representation of all implementation expressions from
`G₂`. -/
theorem EGraph.disjointUnion_represents_right {C₁ C₂ N₁ N₂ : Type*}
    (G₁ : EGraph Op C₁ N₁) (G₂ : EGraph Op C₂ N₂)
    {c : C₂} {t : Term Op} (hrep : G₂.Represents c t) :
    (G₁.disjointUnion G₂).Represents (.inr c) t := by
  refine EGraph.Represents.recOn_term
    (motive := fun c t ↦ (G₁.disjointUnion G₂).Represents (.inr c) t) ?_ hrep
  intro n ts _ ih
  have hmap : List.Forall₂ (G₁.disjointUnion G₂).Represents
      ((G₂.children n).map Sum.inr) ts :=
    List.forall₂_map_left_iff.mpr ih
  exact EGraph.Represents.node (G := G₁.disjointUnion G₂) (.inr n) ts hmap

/-- Dual-root initialization preserves semantic soundness of both e-graphs (`main.tex:337`). -/
theorem EGraph.disjointUnion_semanticallySound {C₁ C₂ N₁ N₂ : Type*}
    (G₁ : EGraph Op C₁ N₁) (G₂ : EGraph Op C₂ N₂)
    {interp : Op → List Val → Val} {sem₁ : C₁ → Val} {sem₂ : C₂ → Val}
    (h₁ : G₁.SemanticallySound interp sem₁) (h₂ : G₂.SemanticallySound interp sem₂) :
    (G₁.disjointUnion G₂).SemanticallySound interp (Sum.elim sem₁ sem₂) := by
  rw [EGraph.semanticallySound_iff] at h₁ h₂ ⊢
  intro n
  cases n with
  | inl n₁ =>
      change interp (G₁.op n₁) (((G₁.children n₁).map Sum.inl).map (Sum.elim sem₁ sem₂)) =
        sem₁ (G₁.eclass n₁)
      rw [List.map_map]
      exact h₁ n₁
  | inr n₂ =>
      change interp (G₂.op n₂) (((G₂.children n₂).map Sum.inr).map (Sum.elim sem₁ sem₂)) =
        sem₂ (G₂.eclass n₂)
      rw [List.map_map]
      exact h₂ n₂

/-- **Equational Saturation Soundness** (`main.tex:220`): if every local rewrite rule in `R`
preserves term semantics, then every pair of terms connected by `Relation.EqvGen R` is
semantically equivalent. -/
theorem eqvGen_eval_eq {R : Term Op → Term Op → Prop} {interp : Op → List Val → Val}
    (hsound : ∀ t₁ t₂, R t₁ t₂ → t₁.eval interp = t₂.eval interp)
    {t₁ t₂ : Term Op} (h : Relation.EqvGen R t₁ t₂) :
    t₁.eval interp = t₂.eval interp := by
  induction h with
  | rel _ _ hrel => exact hsound _ _ hrel
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Phase-Ordering Independence** (`main.tex:220`): the equivalence closure generated by the
union of two rewrite rule sets `R₁` and `R₂` is independent of rule ordering. -/
theorem eqvGen_sup_comm {α : Type*} (R₁ R₂ : α → α → Prop) (a b : α) :
    Relation.EqvGen (fun x y ↦ R₁ x y ∨ R₂ x y) a b ↔
      Relation.EqvGen (fun x y ↦ R₂ x y ∨ R₁ x y) a b := by
  constructor <;>
  · intro h
    induction h with
    | rel x y hxy => exact Relation.EqvGen.rel x y hxy.symm
    | refl x => exact Relation.EqvGen.refl x
    | symm x y _ ih => exact Relation.EqvGen.symm x y ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans x y z ih₁ ih₂

end EGraphSemantics

section Figure3Example

/-- Operator alphabet for the integer e-graph rewriting example of Figure 3
(`main.tex:222-232`). -/
inductive Fig3Op : Type
  /-- Variable `x`. -/
  | varX
  /-- Integer constant `c`. -/
  | const (c : ℤ)
  /-- Integer multiplication `×`. -/
  | mul
  /-- Integer left shift `≪` by a nonnegative shift amount (`x * 2 ^ s.toNat`). -/
  | shl
  /-- Integer arithmetic right shift `≫` by a nonnegative shift amount (`x / 2 ^ s.toNat`). -/
  | shr
  deriving DecidableEq, Repr

/-- Semantics of `Fig3Op` over the integers `ℤ` given the value of variable `x`
(`main.tex:222-232`). -/
@[expose] def evalFig3Op (xVal : ℤ) : Fig3Op → List ℤ → ℤ
  | .varX, _ => xVal
  | .const c, _ => c
  | .mul, [a, b] => a * b
  | .shl, [a, s] => a * (2 : ℤ) ^ s.toNat
  | .shr, [a, s] => a / (2 : ℤ) ^ s.toNat
  | _, _ => 0

/-- Step 1 rewrite in Figure 3 (`main.tex:226`): over `ℤ`, `x × 2` and `x ≪ 1` evaluate identically
under `evalFig3Op`. -/
theorem fig3_mul_two_eq_shl_one (x : ℤ) :
    Term.eval (evalFig3Op x) (.node .mul [.node .varX [], .node (.const 2) []]) =
      Term.eval (evalFig3Op x) (.node .shl [.node .varX [], .node (.const 1) []]) := by
  simp only [Term.eval_node, List.map_cons, List.map_nil, evalFig3Op]
  change x * 2 = x * (2 : ℤ) ^ (1 : ℕ)
  ring

/-- Step 2 rewrite in Figure 3 (`main.tex:228`): over `ℤ`, `(x ≪ s) ≫ s` evaluates to `x` for
every nonnegative shift `s : ℕ`. -/
theorem fig3_shl_shr_cancel (x : ℤ) (s : ℕ) :
    Term.eval (evalFig3Op x)
      (.node .shr [.node .shl [.node .varX [], .node (.const (s : ℤ)) []],
        .node (.const (s : ℤ)) []]) =
      Term.eval (evalFig3Op x) (.node .varX []) := by
  simp only [Term.eval_node, List.map_cons, List.map_nil, evalFig3Op, Int.toNat_natCast]
  exact Int.mul_ediv_cancel x (pow_ne_zero s (by norm_num))

/-- End-to-end integer equivalence of Figure 3 (`main.tex:222-232`): `(2 × x) ≫ 1` evaluates to
`x` under `evalFig3Op`. -/
theorem fig3_integer_rewrite_equiv (x : ℤ) :
    Term.eval (evalFig3Op x)
      (.node .shr [.node .mul [.node (.const 2) [], .node .varX []],
        .node (.const 1) []]) =
      Term.eval (evalFig3Op x) (.node .varX []) := by
  simp only [Term.eval_node, List.map_cons, List.map_nil, evalFig3Op]
  have h1 : 2 * x = x * (2 : ℤ) ^ (1 : ℕ) := by ring
  rw [h1]
  exact Int.mul_ediv_cancel x (pow_ne_zero 1 (by norm_num))

/-- Semantic value map for the five e-classes of the Figure 3 e-graph (`0 ↦ x`, `1 ↦ 2`,
`2 ↦ 1`, `3 ↦ 2 * x`, `4 ↦ x`). -/
def fig3Sem (xVal : ℤ) : Fin 5 → ℤ
  | ⟨0, _⟩ => xVal
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2 * xVal
  | ⟨4, _⟩ => xVal

/-- Stage 0 e-graph of Figure 3 (`main.tex:224`), containing `(2 × x) ≫ 1`. -/
def fig3EGraphStage0 : EGraph Fig3Op (Fin 5) (Fin 5) where
  eclass i := i
  op
    | ⟨0, _⟩ => .varX
    | ⟨1, _⟩ => .const 2
    | ⟨2, _⟩ => .const 1
    | ⟨3, _⟩ => .mul
    | ⟨4, _⟩ => .shr
  children
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => []
    | ⟨2, _⟩ => []
    | ⟨3, _⟩ => [1, 0]
    | ⟨4, _⟩ => [3, 2]

/-- Stage 1 e-graph of Figure 3 (`main.tex:226`): apply `x × 2 → x ≪ 1` constructively into
e-class `3`. -/
def fig3EGraphStage1 : EGraph Fig3Op (Fin 5) (Option (Fin 5)) :=
  fig3EGraphStage0.addNode 3 .shl [0, 2]

/-- Stage 2 e-graph of Figure 3 (`main.tex:228`): apply `(x ≪ s) ≫ s → x` constructively into
the root e-class `4`. -/
def fig3EGraphStage2 : EGraph Fig3Op (Fin 5) (Option (Option (Fin 5))) :=
  fig3EGraphStage1.addNode 4 .varX []

/-- Stage 0 of Figure 3 is semantically sound for every integer `xVal`. -/
theorem fig3_egraph_stage0_sound (xVal : ℤ) :
    fig3EGraphStage0.SemanticallySound (evalFig3Op xVal) (fig3Sem xVal) := by
  rw [EGraph.semanticallySound_iff]
  intro n
  fin_cases n <;> simp [fig3EGraphStage0, evalFig3Op, fig3Sem]

/-- Stage 2 of Figure 3 is semantically sound for every integer `xVal`, and its root e-class `4`
simultaneously represents both `(2 × x) ≫ 1` and `x` (`main.tex:222-232`). -/
theorem fig3_egraph_stage2_sound (xVal : ℤ) :
    fig3EGraphStage2.SemanticallySound (evalFig3Op xVal) (fig3Sem xVal) ∧
    fig3EGraphStage2.Represents 4
      (.node .shr [.node .mul [.node (.const 2) [], .node .varX []], .node (.const 1) []]) ∧
    fig3EGraphStage2.Represents 4 (.node .varX []) := by
  have hs0 : fig3EGraphStage0.SemanticallySound (evalFig3Op xVal) (fig3Sem xVal) :=
    fig3_egraph_stage0_sound xVal
  have hs1 : fig3EGraphStage1.SemanticallySound (evalFig3Op xVal) (fig3Sem xVal) := by
    refine fig3EGraphStage0.addNode_semanticallySound hs0 ?_
    simp [evalFig3Op, fig3Sem]
    ring
  have hs2 : fig3EGraphStage2.SemanticallySound (evalFig3Op xVal) (fig3Sem xVal) := by
    refine fig3EGraphStage1.addNode_semanticallySound hs1 ?_
    simp [evalFig3Op, fig3Sem]
  have hrep0_x : fig3EGraphStage0.Represents 0 (.node .varX []) :=
    EGraph.Represents.node (G := fig3EGraphStage0) 0 [] List.Forall₂.nil
  have hrep0_2 : fig3EGraphStage0.Represents 1 (.node (.const 2) []) :=
    EGraph.Represents.node (G := fig3EGraphStage0) 1 [] List.Forall₂.nil
  have hrep0_1 : fig3EGraphStage0.Represents 2 (.node (.const 1) []) :=
    EGraph.Represents.node (G := fig3EGraphStage0) 2 [] List.Forall₂.nil
  have hrep0_mul : fig3EGraphStage0.Represents 3
      (.node .mul [.node (.const 2) [], .node .varX []]) :=
    EGraph.Represents.node (G := fig3EGraphStage0) 3 _
      (List.Forall₂.cons hrep0_2 (List.Forall₂.cons hrep0_x List.Forall₂.nil))
  have hrep0_root : fig3EGraphStage0.Represents 4
      (.node .shr [.node .mul [.node (.const 2) [], .node .varX []], .node (.const 1) []]) :=
    EGraph.Represents.node (G := fig3EGraphStage0) 4 _
      (List.Forall₂.cons hrep0_mul (List.Forall₂.cons hrep0_1 List.Forall₂.nil))
  have hrep1_root := fig3EGraphStage0.addNode_represents_mono 3 .shl [0, 2] hrep0_root
  have hrep2_root := fig3EGraphStage1.addNode_represents_mono 4 .varX [] hrep1_root
  have hrep2_x : fig3EGraphStage2.Represents 4 (.node .varX []) :=
    fig3EGraphStage1.addNode_represents_new 4 .varX [] List.Forall₂.nil
  exact ⟨hs2, hrep2_root, hrep2_x⟩

end Figure3Example

end Papers.arxiv_2308_00431
