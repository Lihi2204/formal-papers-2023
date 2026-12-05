module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takahiro Yamada, "Wright's Strict
   Finitistic Logic in the Classical Metatheory: The Propositional Case", arXiv:2301.12070 (v1),
   https://arxiv.org/abs/2301.12070, DOI: https://doi.org/10.1007/s10992-022-09698-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12070.Syntax
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Fin

import Mathlib.Data.Finset.Max

/-!
# Strict Finitistic Models of Arithmetic

Formalization of Section 2.2 of Yamada (2023): the tree-like arithmetic structure $S_\infty$
(`SInftyNode`), actual verification forcing (`SInftyNode.Forces`), semantic notions (validity,
assertibility, prevalence, consequence), persistence, prevalence, assertibility and validity
calculations, failures of LEM and MP, stability of $\mathrm{ClST}$, finite models of arithmetic
$\mathcal{S}_{\mathrm{fin}}$ (`SFinModel`) with a concrete 2-node witness
(`SFinModel.twoNodeZeroEqZero`), full prevalence, and model contraction $S_\infty \vert t$.

## Main declarations

- `Papers.arxiv_2301_12070.SInftyStep`, `Papers.arxiv_2301_12070.SInftyState`,
  `Papers.arxiv_2301_12070.SInftyNode`: transition steps, term/equation states, and
  prefix-ordered histories forming $S_\infty$.
- `Papers.arxiv_2301_12070.SInftyNode.extendToNDE`,
  `Papers.arxiv_2301_12070.SInftyNode.extendToArithEq`,
  `Papers.arxiv_2301_12070.SInftyNode.mem_eSet_holds`: constructive term and equation extensions.
- `Papers.arxiv_2301_12070.SInftyNode.Forces`, `Papers.arxiv_2301_12070.SInftyNode.Valid`,
  `Papers.arxiv_2301_12070.SInftyNode.Assertible`,
  `Papers.arxiv_2301_12070.SInftyNode.Prevalent`, `Papers.arxiv_2301_12070.SInftyNode.Conseq`,
  `Papers.arxiv_2301_12070.SInftyNode.IsStable`: forcing and semantic notions on $S_\infty$.
- `Papers.arxiv_2301_12070.SFinModel`, `Papers.arxiv_2301_12070.SFinModel.twoNodeZeroEqZero`:
  finite initial submodels satisfying atomic prevalence, with a concrete 2-node countermodel.
- `Papers.arxiv_2301_12070.SInftyNode.contract`,
  `Papers.arxiv_2301_12070.SInftyNode.IsContractionNode`,
  `Papers.arxiv_2301_12070.SInftyNode.valid_in_S_iff_valid_in_SFin`: model contraction
  $S_\infty \vert t$.

## Source correspondence

- `SF_Prop_26Dec2022.tex`:
  - $S_\infty$ and forcing: `SInftyStep`, `SInftyState`, `SInftyNode`, `SInftyNode.Forces`,
    `SInftyNode.Forces.mono`.
  - `\label{definition: Validity, assertibility, prevalence}`: `SInftyNode.Valid`,
    `SInftyNode.Assertible`, `SInftyNode.PrevalentNDE`, `SInftyNode.Prevalent`,
    `SInftyNode.Conseq`.
  - `\label{proposition: Prevalence property}`: `SInftyNode.prevalent_nde`,
    `SInftyNode.prevalent_of_assertible`.
  - `\label{proposition: Assertibility and validity calculations}`: `SInftyNode.assertible_and_iff`,
    `SInftyNode.assertible_or_iff`, `SInftyNode.assertible_imp_iff`, `SInftyNode.not_valid_var`,
    `SInftyNode.valid_and_iff`, `SInftyNode.valid_or_iff`, `SInftyNode.valid_imp_iff_assertible`,
    `SInftyNode.valid_neg_or_neg_neg`, `SInftyNode.valid_dne`, `SInftyNode.valid_peirce`.
  - `\label{proposition: Failure of LEM and MP}`: `SInftyNode.not_valid_em_zeroEqZero`,
    `SInftyNode.mp_counterexample_zeroEqZero`, `SInftyNode.assertible_of_valid_imp`.
  - `\label{proposition: Stability of ClST}`: `SInftyNode.IsStable`, `SInftyNode.isStable_of_isST`.
  - `\label{proposition: Full prevalence property}`: `SFinModel`,
    `SFinModel.prevalent_of_assertible`, `SFinModel.twoNodeZeroEqZero`,
    `SFinModel.exists_sFin_not_valid_em`, `SFinModel.exists_sFin_not_valid_mp`.
  - `\label{proposition: Model contraction in S}`: `SInftyNode.contract`,
    `SInftyNode.IsContractionNode`, `SInftyNode.assertible_iff_forces_contract`,
    `SInftyNode.valid_iff_bot_forces_contract`, `SInftyNode.valid_in_S_iff_valid_in_SFin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12070

/-! ### The Structure $S_\infty$ -/

/-- One construction or verification transition step in $S_\infty$. -/
inductive SInftyStep : Type where
  /-- Construct $S(x)$ from $x \in M(t)$. -/
  | succ (x : NDE) : SInftyStep
  /-- Construct $x + y$ from $x, y \in M(t)$. -/
  | add (x y : NDE) : SInftyStep
  /-- Construct $x \cdot y$ from $x, y \in M(t)$. -/
  | mul (x y : NDE) : SInftyStep
  /-- Verify $x = y$ when $x, y \in M(t)$ and $\llbracket x \rrbracket = \llbracket y \rrbracket$.
  -/
  | eq (x y : NDE) : SInftyStep
  deriving DecidableEq

/-- State at a node of $S_\infty$: constructed `NDE`s (`mSet`) and verified equations (`eSet`). -/
@[ext] structure SInftyState : Type where
  /-- Finite set of `NDE` terms constructed by this stage. -/
  mSet : Finset NDE
  /-- Finite set of closed equations verified by this stage. -/
  eSet : Finset ArithEq
  deriving DecidableEq

namespace SInftyState

/-- Initial root state $M(t_0) = \{\overline{0}\}$, $E(t_0) = \emptyset$. -/
def init : SInftyState := ⟨{NDE.zero}, ∅⟩

@[simp, grind =] lemma init_mSet : init.mSet = {NDE.zero} := rfl
@[simp, grind =] lemma init_eSet : init.eSet = ∅ := rfl

end SInftyState

namespace SInftyStep

/-- Admissibility condition for applying a transition `step` at `state`. -/
def Valid (state : SInftyState) : SInftyStep → Prop
  | .succ x => x ∈ state.mSet ∧ NDE.succ x ∉ state.mSet
  | .add x y => x ∈ state.mSet ∧ y ∈ state.mSet ∧ NDE.add x y ∉ state.mSet
  | .mul x y => x ∈ state.mSet ∧ y ∈ state.mSet ∧ NDE.mul x y ∉ state.mSet
  | .eq x y =>
    x ∈ state.mSet ∧ y ∈ state.mSet ∧ x.denote = y.denote ∧ ArithEq.mk x y ∉ state.eSet

@[simp, grind =] lemma valid_succ (s : SInftyState) (x : NDE) :
    Valid s (.succ x) ↔ x ∈ s.mSet ∧ NDE.succ x ∉ s.mSet := Iff.rfl
@[simp, grind =] lemma valid_add (s : SInftyState) (x y : NDE) :
    Valid s (.add x y) ↔ x ∈ s.mSet ∧ y ∈ s.mSet ∧ NDE.add x y ∉ s.mSet := Iff.rfl
@[simp, grind =] lemma valid_mul (s : SInftyState) (x y : NDE) :
    Valid s (.mul x y) ↔ x ∈ s.mSet ∧ y ∈ s.mSet ∧ NDE.mul x y ∉ s.mSet := Iff.rfl
@[simp, grind =] lemma valid_eq (s : SInftyState) (x y : NDE) :
    Valid s (.eq x y) ↔
      x ∈ s.mSet ∧ y ∈ s.mSet ∧ x.denote = y.denote ∧ ArithEq.mk x y ∉ s.eSet := Iff.rfl

/-- Decidability of step validity at any state. -/
instance instDecidableValid (s : SInftyState) (step : SInftyStep) : Decidable (Valid s step) :=
  match step with
  | .succ x => inferInstanceAs (Decidable (x ∈ s.mSet ∧ NDE.succ x ∉ s.mSet))
  | .add x y => inferInstanceAs (Decidable (x ∈ s.mSet ∧ y ∈ s.mSet ∧ NDE.add x y ∉ s.mSet))
  | .mul x y => inferInstanceAs (Decidable (x ∈ s.mSet ∧ y ∈ s.mSet ∧ NDE.mul x y ∉ s.mSet))
  | .eq x y => inferInstanceAs
      (Decidable (x ∈ s.mSet ∧ y ∈ s.mSet ∧ x.denote = y.denote ∧ ArithEq.mk x y ∉ s.eSet))

/-- State obtained by executing one transition `step` on `state`. -/
def apply (state : SInftyState) : SInftyStep → SInftyState
  | .succ x => ⟨insert (.succ x) state.mSet, state.eSet⟩
  | .add x y => ⟨insert (.add x y) state.mSet, state.eSet⟩
  | .mul x y => ⟨insert (.mul x y) state.mSet, state.eSet⟩
  | .eq x y => ⟨state.mSet, insert ⟨x, y⟩ state.eSet⟩

@[simp, grind =] lemma apply_succ_mSet (s : SInftyState) (x : NDE) :
    (apply s (.succ x)).mSet = insert (.succ x) s.mSet := rfl
@[simp, grind =] lemma apply_succ_eSet (s : SInftyState) (x : NDE) :
    (apply s (.succ x)).eSet = s.eSet := rfl
@[simp, grind =] lemma apply_add_mSet (s : SInftyState) (x y : NDE) :
    (apply s (.add x y)).mSet = insert (.add x y) s.mSet := rfl
@[simp, grind =] lemma apply_add_eSet (s : SInftyState) (x y : NDE) :
    (apply s (.add x y)).eSet = s.eSet := rfl
@[simp, grind =] lemma apply_mul_mSet (s : SInftyState) (x y : NDE) :
    (apply s (.mul x y)).mSet = insert (.mul x y) s.mSet := rfl
@[simp, grind =] lemma apply_mul_eSet (s : SInftyState) (x y : NDE) :
    (apply s (.mul x y)).eSet = s.eSet := rfl
@[simp, grind =] lemma apply_eq_mSet (s : SInftyState) (x y : NDE) :
    (apply s (.eq x y)).mSet = s.mSet := rfl
@[simp, grind =] lemma apply_eq_eSet (s : SInftyState) (x y : NDE) :
    (apply s (.eq x y)).eSet = insert ⟨x, y⟩ s.eSet := rfl

private lemma mSet_subset_apply (s : SInftyState) (step : SInftyStep) :
    s.mSet ⊆ (apply s step).mSet := by cases step <;> simp [Finset.subset_insert]

private lemma eSet_subset_apply (s : SInftyState) (step : SInftyStep) :
    s.eSet ⊆ (apply s step).eSet := by cases step <;> simp [Finset.subset_insert]

end SInftyStep

namespace SInftyState

/-- Execute a finite list of steps starting from `state`. -/
def run (state : SInftyState) : List SInftyStep → SInftyState
  | [] => state
  | step :: rest => (step.apply state).run rest

@[simp, grind =] lemma run_nil (s : SInftyState) : s.run [] = s := rfl
@[simp, grind =] lemma run_cons (s : SInftyState) (step : SInftyStep) (rest : List SInftyStep) :
    s.run (step :: rest) = (step.apply s).run rest := rfl

@[simp, grind =] theorem run_append (s : SInftyState) (l₁ l₂ : List SInftyStep) :
    s.run (l₁ ++ l₂) = (s.run l₁).run l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons step rest ih => exact ih (step.apply s)

private lemma mSet_subset_run (s : SInftyState) (l : List SInftyStep) :
    s.mSet ⊆ (s.run l).mSet := by
  induction l generalizing s with
  | nil => exact Finset.Subset.rfl
  | cons step rest ih => exact (SInftyStep.mSet_subset_apply s step).trans (ih _)

private lemma eSet_subset_run (s : SInftyState) (l : List SInftyStep) :
    s.eSet ⊆ (s.run l).eSet := by
  induction l generalizing s with
  | nil => exact Finset.Subset.rfl
  | cons step rest ih => exact (SInftyStep.eSet_subset_apply s step).trans (ih _)

end SInftyState

namespace SInftyStep

/-- Step-by-step admissibility of a list of transitions starting from `state`. -/
def ValidPathFrom (state : SInftyState) : List SInftyStep → Prop
  | [] => True
  | step :: rest => step.Valid state ∧ ValidPathFrom (step.apply state) rest

@[simp, grind =] lemma validPathFrom_nil (s : SInftyState) : ValidPathFrom s [] ↔ True := Iff.rfl
@[simp, grind =] lemma validPathFrom_cons (s : SInftyState) (step : SInftyStep)
    (rest : List SInftyStep) :
    ValidPathFrom s (step :: rest) ↔ step.Valid s ∧ ValidPathFrom (step.apply s) rest := Iff.rfl

@[simp, grind =] theorem validPathFrom_append (s : SInftyState) (l₁ l₂ : List SInftyStep) :
    ValidPathFrom s (l₁ ++ l₂) ↔ ValidPathFrom s l₁ ∧ ValidPathFrom (s.run l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => simp
  | cons step rest ih => simp [ih, and_assoc]

/-- Admissibility of a finite transition history from the initial root state `SInftyState.init`. -/
def ValidPath (steps : List SInftyStep) : Prop := ValidPathFrom SInftyState.init steps

/-- Definitional unfolding of `SInftyStep.ValidPath`. -/
lemma validPath_def (steps : List SInftyStep) :
    ValidPath steps = ValidPathFrom SInftyState.init steps := rfl

@[simp] lemma validPath_nil : ValidPath [] := trivial

/-- A concatenated history is a valid path iff the prefix is valid and the suffix is valid from
the intermediate state. -/
lemma validPath_append {l₁ l₂ : List SInftyStep} :
    ValidPath (l₁ ++ l₂) ↔ ValidPath l₁ ∧ ValidPathFrom (SInftyState.init.run l₁) l₂ :=
  validPathFrom_append SInftyState.init l₁ l₂

end SInftyStep

/-- A node of $S_\infty$: a valid finite transition history from the root. -/
@[ext] structure SInftyNode : Type where
  /-- Sequence of transition steps leading from the root to this node. -/
  steps : List SInftyStep
  /-- Validity of every transition step along `steps`. -/
  valid : SInftyStep.ValidPath steps

namespace SInftyNode

/-- Decidable equality on nodes of $S_\infty$, induced by equality of step histories. -/
instance instDecidableEq : DecidableEq SInftyNode :=
  fun t u ↦ decidable_of_iff (t.steps = u.steps) SInftyNode.ext_iff.symm

/-- Prefix partial order on $S_\infty$: $t \le_T u$ iff `t.steps` is a prefix of `u.steps`. -/
instance instPartialOrder : PartialOrder SInftyNode where
  le t u := t.steps <+: u.steps
  le_refl t := List.prefix_refl t.steps
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := SInftyNode.ext (h₁.eq_of_length_le h₂.length_le)

/-- Definitional unfolding of the prefix partial order on `SInftyNode`. -/
lemma le_def (t u : SInftyNode) : (t ≤ u) = (t.steps <+: u.steps) := rfl
theorem le_iff {t u : SInftyNode} : t ≤ u ↔ t.steps <+: u.steps := Iff.rfl

/-- Root node $t_0$ of $S_\infty$ (empty history `[]`). -/
def root : SInftyNode := ⟨[], SInftyStep.validPath_nil⟩

/-- Bounded-below order on $S_\infty$ with bottom element `root`. -/
instance instOrderBot : OrderBot SInftyNode where
  bot := root
  bot_le _ := List.nil_prefix

@[simp, grind =] lemma root_eq_bot : root = (⊥ : SInftyNode) := rfl
@[simp, grind =] lemma bot_steps : (⊥ : SInftyNode).steps = [] := rfl

/-- State `(M(t), E(t))` reached at node `t : SInftyNode`. -/
def state (t : SInftyNode) : SInftyState := SInftyState.init.run t.steps

@[simp, grind =] lemma bot_state : (⊥ : SInftyNode).state = SInftyState.init := rfl

/-- Set $M(t)$ of `NDE` terms constructed at `t : SInftyNode`. -/
def mSet (t : SInftyNode) : Finset NDE := t.state.mSet

/-- Set $E(t)$ of equations verified at `t : SInftyNode`. -/
def eSet (t : SInftyNode) : Finset ArithEq := t.state.eSet

@[simp, grind =] lemma bot_mSet : (⊥ : SInftyNode).mSet = {NDE.zero} := rfl
@[simp, grind =] lemma bot_eSet : (⊥ : SInftyNode).eSet = ∅ := rfl

/-- The numeral $\overline{0}$ belongs to $M(t)$ at every node $t \in S_\infty$. -/
theorem zero_mem_mSet (t : SInftyNode) : NDE.zero ∈ t.mSet :=
  SInftyState.mSet_subset_run SInftyState.init t.steps (Finset.mem_singleton_self NDE.zero)

/-- Monotonicity of constructed term sets $M(t) \subseteq M(u)$ for $t \le_T u$. -/
theorem mSet_mono {t u : SInftyNode} (h : t ≤ u) : t.mSet ⊆ u.mSet := by
  rcases h with ⟨tail, htail⟩
  change t.state.mSet ⊆ (SInftyState.init.run u.steps).mSet
  rw [← htail, SInftyState.run_append]
  exact SInftyState.mSet_subset_run t.state tail

/-- Monotonicity of verified equation sets $E(t) \subseteq E(u)$ for $t \le_T u$. -/
theorem eSet_mono {t u : SInftyNode} (h : t ≤ u) : t.eSet ⊆ u.eSet := by
  rcases h with ⟨tail, htail⟩
  change t.state.eSet ⊆ (SInftyState.init.run u.steps).eSet
  rw [← htail, SInftyState.run_append]
  exact SInftyState.eSet_subset_run t.state tail

private lemma mem_eSet_holds_aux {s : SInftyState} {l : List SInftyStep}
    (hs : ∀ p ∈ s.eSet, p.Holds) (hl : SInftyStep.ValidPathFrom s l) :
    ∀ p ∈ (s.run l).eSet, p.Holds := by
  induction l generalizing s with
  | nil => exact hs
  | cons step rest ih =>
    rcases hl with ⟨hstep, hrest⟩
    refine ih (fun p hp ↦ ?_) hrest
    cases step with
    | succ _ | add _ _ | mul _ _ => exact hs p (by simpa using hp)
    | eq x y =>
      rcases Finset.mem_insert.mp (by simpa using hp) with rfl | hp'
      · exact ((SInftyStep.valid_eq s x y).mp hstep).2.2.1
      · exact hs p hp'

/-- Every equation in $E(t)$ is true in $\mathbb{N}$. -/
theorem mem_eSet_holds {t : SInftyNode} {p : ArithEq} (hp : p ∈ t.eSet) : p.Holds :=
  mem_eSet_holds_aux (fun _ h ↦ (Finset.notMem_empty _ h).elim) t.valid p hp

/-- Extend a node `t` by one admissible transition step. -/
def snoc (t : SInftyNode) (step : SInftyStep) (h : step.Valid t.state) : SInftyNode where
  steps := t.steps ++ [step]
  valid := SInftyStep.validPath_append.mpr ⟨t.valid, h, trivial⟩

@[simp, grind =] lemma snoc_steps (t : SInftyNode) (step : SInftyStep)
    (h : step.Valid t.state) : (t.snoc step h).steps = t.steps ++ [step] := rfl
@[simp, grind =] lemma snoc_state (t : SInftyNode) (step : SInftyStep)
    (h : step.Valid t.state) : (t.snoc step h).state = step.apply t.state := by simp [state]
@[simp, grind =] lemma snoc_mSet_succ (t : SInftyNode) (x : NDE)
    (h : (SInftyStep.succ x).Valid t.state) :
    (t.snoc (.succ x) h).mSet = insert (.succ x) t.mSet := by simp [mSet]
@[simp, grind =] lemma snoc_eSet_succ (t : SInftyNode) (x : NDE)
    (h : (SInftyStep.succ x).Valid t.state) :
    (t.snoc (.succ x) h).eSet = t.eSet := by simp [eSet]
@[simp, grind =] lemma snoc_mSet_add (t : SInftyNode) (x y : NDE)
    (h : (SInftyStep.add x y).Valid t.state) :
    (t.snoc (.add x y) h).mSet = insert (.add x y) t.mSet := by simp [mSet]
@[simp, grind =] lemma snoc_eSet_add (t : SInftyNode) (x y : NDE)
    (h : (SInftyStep.add x y).Valid t.state) :
    (t.snoc (.add x y) h).eSet = t.eSet := by simp [eSet]
@[simp, grind =] lemma snoc_mSet_mul (t : SInftyNode) (x y : NDE)
    (h : (SInftyStep.mul x y).Valid t.state) :
    (t.snoc (.mul x y) h).mSet = insert (.mul x y) t.mSet := by simp [mSet]
@[simp, grind =] lemma snoc_eSet_mul (t : SInftyNode) (x y : NDE)
    (h : (SInftyStep.mul x y).Valid t.state) :
    (t.snoc (.mul x y) h).eSet = t.eSet := by simp [eSet]
@[simp, grind =] lemma snoc_mSet_eq (t : SInftyNode) (x y : NDE)
    (h : (SInftyStep.eq x y).Valid t.state) :
    (t.snoc (.eq x y) h).mSet = t.mSet := by simp [mSet]
@[simp, grind =] lemma snoc_eSet_eq (t : SInftyNode) (x y : NDE)
    (h : (SInftyStep.eq x y).Valid t.state) :
    (t.snoc (.eq x y) h).eSet = insert ⟨x, y⟩ t.eSet := by simp [eSet]

@[simp] theorem le_snoc (t : SInftyNode) (step : SInftyStep) (h : step.Valid t.state) :
    t ≤ t.snoc step h := List.prefix_append t.steps [step]

@[simp] theorem lt_snoc (t : SInftyNode) (step : SInftyStep) (h : step.Valid t.state) :
    t < t.snoc step h := by
  refine lt_of_le_of_ne (le_snoc t step h) fun heq ↦ ?_
  have hlen := congrArg (fun u : SInftyNode ↦ u.steps.length) heq
  simp at hlen

/-- Every single-step extension `t.snoc step h` is a direct successor (`CovBy`) of `t`. -/
theorem covBy_snoc (t : SInftyNode) (step : SInftyStep) (h : step.Valid t.state) :
    CovBy t (t.snoc step h) := by
  refine ⟨lt_snoc t step h, fun z htz hzu ↦ ?_⟩
  have htz_len : t.steps.length < z.steps.length := by
    by_contra hle; exact htz.ne (SInftyNode.ext (htz.1.eq_of_length_le (Nat.le_of_not_lt hle)))
  have hzu_len : z.steps.length < (t.snoc step h).steps.length := by
    by_contra hle; exact hzu.ne (SInftyNode.ext (hzu.1.eq_of_length_le (Nat.le_of_not_lt hle)))
  simp only [snoc_steps, List.length_append, List.length_cons, List.length_nil] at hzu_len
  omega

/-- Direct successors in $S_\infty$ are precisely single-step extensions `t.snoc step h`. -/
theorem covBy_iff {t u : SInftyNode} : CovBy t u ↔ ∃ step h, u = t.snoc step h := by
  refine ⟨fun hcov ↦ ?_, by rintro ⟨step, h, rfl⟩; exact covBy_snoc t step h⟩
  rcases hcov with ⟨hlt, hcov'⟩
  have hlen : t.steps.length < u.steps.length := by
    by_contra hle; exact hlt.ne (SInftyNode.ext (hlt.1.eq_of_length_le (Nat.le_of_not_lt hle)))
  have hsplit := List.prefix_iff_eq_append.mp hlt.1
  cases hdrop : u.steps.drop t.steps.length with
  | nil => rw [hdrop, List.append_nil] at hsplit; rw [hsplit] at hlen; exact (lt_irrefl _ hlen).elim
  | cons step rest =>
    rw [hdrop] at hsplit
    have hstep : step.Valid t.state :=
      ((SInftyStep.validPathFrom_cons t.state step rest).mp
        (SInftyStep.validPath_append.mp (hsplit ▸ u.valid)).2).1
    have hzu : t.snoc step hstep ≤ u := ⟨rest, by simpa [List.append_assoc] using hsplit⟩
    exact ⟨step, hstep, (hzu.eq_or_lt.resolve_right
      (fun hlt' ↦ hcov' (lt_snoc t step hstep) hlt')).symm⟩

/-- Finite candidate pool of transition steps available from `t : SInftyNode`. -/
def branchSteps (t : SInftyNode) : Finset SInftyStep :=
  (t.mSet.image SInftyStep.succ) ∪
    ((t.mSet ×ˢ t.mSet).image fun p ↦ SInftyStep.add p.1 p.2) ∪
    ((t.mSet ×ˢ t.mSet).image fun p ↦ SInftyStep.mul p.1 p.2) ∪
    ((t.mSet ×ˢ t.mSet).image fun p ↦ SInftyStep.eq p.1 p.2)

private lemma valid_mem_branchSteps {t : SInftyNode} {step : SInftyStep}
    (h : step.Valid t.state) : step ∈ t.branchSteps := by
  cases step <;> simp_all [branchSteps, mSet]

/-- $S_\infty$ is finitely branching at every node `t`. -/
instance instFiniteCovBy (t : SInftyNode) : Finite {t' : SInftyNode // CovBy t t'} := by
  classical
  refine Finite.of_injective (fun u : {t' : SInftyNode // CovBy t t'} ↦
    (⟨(covBy_iff.mp u.2).choose,
      valid_mem_branchSteps (covBy_iff.mp u.2).choose_spec.choose⟩ : t.branchSteps)) ?_
  intro u₁ u₂ heq
  have h₁ := (covBy_iff.mp u₁.2).choose_spec.choose_spec
  have h₂ := (covBy_iff.mp u₂.2).choose_spec.choose_spec
  have hstep : (covBy_iff.mp u₁.2).choose = (covBy_iff.mp u₂.2).choose :=
    congrArg Subtype.val heq
  apply Subtype.ext; apply SInftyNode.ext
  rw [h₁, h₂, snoc_steps, snoc_steps, hstep]

/-- Prefix of length `min k t.steps.length` of `t : SInftyNode`. -/
def takePrefix (t : SInftyNode) (k : ℕ) : SInftyNode where
  steps := t.steps.take k
  valid :=
    (SInftyStep.validPath_append (l₁ := t.steps.take k) (l₂ := t.steps.drop k)).mp
      (by simpa [List.take_append_drop k t.steps] using t.valid) |>.1

@[simp, grind =] lemma takePrefix_steps (t : SInftyNode) (k : ℕ) :
    (t.takePrefix k).steps = t.steps.take k := rfl

/-- Finite set of all ancestors `{ u | u ≤ t }` of `t : SInftyNode`. -/
def prefixes (t : SInftyNode) : Finset SInftyNode :=
  (Finset.univ : Finset (Fin (t.steps.length + 1))).image fun k ↦ t.takePrefix k.1

@[simp, grind =] theorem mem_prefixes_iff {t u : SInftyNode} : u ∈ t.prefixes ↔ u ≤ t := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩; exact List.take_prefix k.1 t.steps
  · refine Finset.mem_image.mpr ⟨⟨u.steps.length, Nat.lt_succ_of_le hu.length_le⟩,
      Finset.mem_univ _, SInftyNode.ext (List.prefix_iff_eq_take.mp hu).symm⟩

/-- Every down-set `Set.Iic t` in $S_\infty$ is finite. -/
instance instFiniteIic (t : SInftyNode) : Finite (Set.Iic t) :=
  Finite.of_injective (fun u : Set.Iic t ↦ (⟨u.1, mem_prefixes_iff.mpr u.2⟩ : t.prefixes))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : t.prefixes → SInftyNode) h)

/-- Every down-set `Set.Iic t` in $S_\infty$ is a chain. -/
theorem isChain_Iic (t : SInftyNode) : IsChain (· ≤ ·) (Set.Iic t : Set SInftyNode) := by
  intro u hu v hv _
  rw [Set.mem_Iic] at hu hv
  rcases Nat.le_total u.steps.length v.steps.length with hlen | hlen
  · left
    have hsub := List.take_prefix u.steps.length (t.steps.take v.steps.length)
    rw [List.take_take, Nat.min_eq_left hlen] at hsub
    change u ≤ v
    rw [le_iff, List.prefix_iff_eq_take.mp hu, List.prefix_iff_eq_take.mp hv]
    exact hsub
  · right
    have hsub := List.take_prefix v.steps.length (t.steps.take u.steps.length)
    rw [List.take_take, Nat.min_eq_left hlen] at hsub
    change v ≤ u
    rw [le_iff, List.prefix_iff_eq_take.mp hv, List.prefix_iff_eq_take.mp hu]
    exact hsub

/-- Every node `t` has at least one direct successor in $S_\infty$. -/
theorem exists_covBy (t : SInftyNode) : ∃ t', CovBy t t' := by
  obtain ⟨x, hx, hmax⟩ := t.mSet.exists_max_image NDE.size ⟨.zero, t.zero_mem_mSet⟩
  have hnot : NDE.succ x ∉ t.mSet := fun hmem ↦ by
    have := hmax _ hmem; simp only [NDE.size_succ] at this; omega
  exact ⟨t.snoc (.succ x) ⟨hx, hnot⟩, covBy_snoc _ _ _⟩

/-- Every node `t` has a strict descendant in $S_\infty$ (non-terminating branches). -/
theorem exists_gt (t : SInftyNode) : ∃ t', t < t' :=
  let ⟨t', ht'⟩ := t.exists_covBy; ⟨t', ht'.lt⟩

/-- Conditionally append `step` to `t` when `step.Valid t.state` holds. -/
def snocIf (t : SInftyNode) (step : SInftyStep) : SInftyNode :=
  if h : step.Valid t.state then t.snoc step h else t

/-- Appending a conditional step `step` via `snocIf` yields a node above `t`. -/
lemma le_snocIf (t : SInftyNode) (step : SInftyStep) : t ≤ t.snocIf step := by
  by_cases h : step.Valid t.state <;> simp [snocIf, h]

/-- Definitional reduction of `snocIf` to `snoc` when `step.Valid t.state` holds. -/
lemma snocIf_eq_snoc {t : SInftyNode} {step : SInftyStep} (h : step.Valid t.state) :
    t.snocIf step = t.snoc step h := by simp [snocIf, h]

/-- Constructive extension of `t : SInftyNode` to a node containing `x : NDE` in `mSet`. -/
def extendToNDE (t : SInftyNode) : NDE → SInftyNode
  | .zero => t
  | .succ x => (t.extendToNDE x).snocIf (.succ x)
  | .add x y => ((t.extendToNDE x).extendToNDE y).snocIf (.add x y)
  | .mul x y => ((t.extendToNDE x).extendToNDE y).snocIf (.mul x y)

/-- `t.extendToNDE x` extends `t`. -/
theorem le_extendToNDE (t : SInftyNode) (x : NDE) : t ≤ t.extendToNDE x := by
  induction x generalizing t with
  | zero => exact le_rfl
  | succ x ih => exact (ih t).trans (le_snocIf _ _)
  | add x y ihx ihy | mul x y ihx ihy =>
    exact (ihx t).trans ((ihy (t.extendToNDE x)).trans (le_snocIf _ _))

/-- `x` belongs to `(t.extendToNDE x).mSet`. -/
theorem mem_mSet_extendToNDE (t : SInftyNode) (x : NDE) : x ∈ (t.extendToNDE x).mSet := by
  induction x generalizing t with
  | zero => exact t.zero_mem_mSet
  | succ x ih =>
    let t₁ := t.extendToNDE x; have hx := ih t
    change NDE.succ x ∈ (t₁.snocIf (.succ x)).mSet
    by_cases hv : (SInftyStep.succ x).Valid t₁.state
    · rw [snocIf_eq_snoc hv, snoc_mSet_succ]; exact Finset.mem_insert_self _ _
    · have hmem : NDE.succ x ∈ t₁.mSet := by
        by_contra hnot; exact hv ((SInftyStep.valid_succ _ _).mpr ⟨hx, hnot⟩)
      simpa [snocIf, hv] using hmem
  | add x y ihx ihy =>
    let t₁ := t.extendToNDE x; let t₂ := t₁.extendToNDE y
    have hx := mSet_mono (le_extendToNDE t₁ y) (ihx t); have hy := ihy t₁
    change NDE.add x y ∈ (t₂.snocIf (.add x y)).mSet
    by_cases hv : (SInftyStep.add x y).Valid t₂.state
    · rw [snocIf_eq_snoc hv, snoc_mSet_add]; exact Finset.mem_insert_self _ _
    · have hmem : NDE.add x y ∈ t₂.mSet := by
        by_contra hnot; exact hv ((SInftyStep.valid_add _ _ _).mpr ⟨hx, hy, hnot⟩)
      simpa [snocIf, hv] using hmem
  | mul x y ihx ihy =>
    let t₁ := t.extendToNDE x; let t₂ := t₁.extendToNDE y
    have hx := mSet_mono (le_extendToNDE t₁ y) (ihx t); have hy := ihy t₁
    change NDE.mul x y ∈ (t₂.snocIf (.mul x y)).mSet
    by_cases hv : (SInftyStep.mul x y).Valid t₂.state
    · rw [snocIf_eq_snoc hv, snoc_mSet_mul]; exact Finset.mem_insert_self _ _
    · have hmem : NDE.mul x y ∈ t₂.mSet := by
        by_contra hnot; exact hv ((SInftyStep.valid_mul _ _ _).mpr ⟨hx, hy, hnot⟩)
      simpa [snocIf, hv] using hmem

/-- Constructive extension of `t : SInftyNode` to construct `p.lhs`, `p.rhs`, and verify `p`
whenever `p.Holds`. -/
def extendToArithEq (t : SInftyNode) (p : ArithEq) : SInftyNode :=
  ((t.extendToNDE p.lhs).extendToNDE p.rhs).snocIf (.eq p.lhs p.rhs)

/-- `t.extendToArithEq p` extends `t`. -/
theorem le_extendToArithEq (t : SInftyNode) (p : ArithEq) : t ≤ t.extendToArithEq p :=
  (le_extendToNDE t p.lhs).trans ((le_extendToNDE _ p.rhs).trans (le_snocIf _ _))

/-- If `p : ArithEq` holds in $\mathbb{N}$, then `p ∈ (t.extendToArithEq p).eSet`. -/
theorem mem_eSet_extendToArithEq (t : SInftyNode) {p : ArithEq} (hp : p.Holds) :
    p ∈ (t.extendToArithEq p).eSet := by
  rcases p with ⟨lhs, rhs⟩
  let t₁ := t.extendToNDE lhs; let t₂ := t₁.extendToNDE rhs
  have hlhs := mSet_mono (le_extendToNDE t₁ rhs) (mem_mSet_extendToNDE t lhs)
  have hrhs := mem_mSet_extendToNDE t₁ rhs
  have hden : lhs.denote = rhs.denote := ArithEq.holds_iff.mp hp
  change ArithEq.mk lhs rhs ∈ (t₂.snocIf (.eq lhs rhs)).eSet
  by_cases hv : (SInftyStep.eq lhs rhs).Valid t₂.state
  · rw [snocIf_eq_snoc hv, snoc_eSet_eq]; exact Finset.mem_insert_self _ _
  · have hmem : ArithEq.mk lhs rhs ∈ t₂.eSet := by
      by_contra hnot; exact hv ((SInftyStep.valid_eq _ _ _).mpr ⟨hlhs, hrhs, hden, hnot⟩)
    simpa [snocIf, hv] using hmem

/-! ### Actual Verification Forcing and Semantic Notions in $S_\infty$ -/

/-- Actual verification forcing relation $t \models_{S_\infty} A$ on $S_\infty$. -/
def Forces (t : SInftyNode) : ClForm → Prop
  | .var p => p ∈ t.eSet
  | .bot => False
  | .and A B => t.Forces A ∧ t.Forces B
  | .or A B => t.Forces A ∨ t.Forces B
  | .imp A B => ∀ t' ≥ t, t'.Forces A → ∃ t'' ≥ t', t''.Forces B

/-- Definitional unfolding of `SInftyNode.Forces`. -/
lemma forces_def (t : SInftyNode) (A : ClForm) :
    t.Forces A = match A with
      | .var p => p ∈ t.eSet | .bot => False | .and B C => t.Forces B ∧ t.Forces C
      | .or B C => t.Forces B ∨ t.Forces C
      | .imp B C => ∀ t' ≥ t, t'.Forces B → ∃ t'' ≥ t', t''.Forces C := by cases A <;> rfl

@[simp, grind =] lemma forces_var (t : SInftyNode) (p : ArithEq) :
    t.Forces (.var p) ↔ p ∈ t.eSet := Iff.rfl
@[simp, grind =] lemma forces_bot (t : SInftyNode) : t.Forces .bot ↔ False := Iff.rfl
@[simp, grind =] lemma forces_and (t : SInftyNode) (A B : ClForm) :
    t.Forces (A.and B) ↔ t.Forces A ∧ t.Forces B := Iff.rfl
@[simp, grind =] lemma forces_or (t : SInftyNode) (A B : ClForm) :
    t.Forces (A.or B) ↔ t.Forces A ∨ t.Forces B := Iff.rfl
@[simp, grind =] lemma forces_imp (t : SInftyNode) (A B : ClForm) :
    t.Forces (A.imp B) ↔ ∀ t' ≥ t, t'.Forces A → ∃ t'' ≥ t', t''.Forces B := Iff.rfl
@[simp] theorem forces_top (t : SInftyNode) : t.Forces .top := by simp [IntFormula.top_def]

/-- Wright's intuitionistic characterization of negation forcing in $S_\infty$. -/
theorem forces_neg_iff (t : SInftyNode) (A : ClForm) :
    t.Forces A.neg ↔ ∀ t' ≥ t, ¬ t'.Forces A := by simp [IntFormula.neg_def]

/-- Persistence of forcing along $t \le_T u$ in $S_\infty$. -/
theorem Forces.mono {t u : SInftyNode} {A : ClForm} (h : t.Forces A) (hle : t ≤ u) :
    u.Forces A := by
  induction A with
  | var p => exact eSet_mono hle h
  | bot => simp at h
  | and _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | or _ _ ihA ihB => exact h.elim (Or.inl ∘ ihA) (Or.inr ∘ ihB)
  | imp A B => exact fun t' ht' hA ↦ h t' (hle.trans ht') hA

/-- Validity in $S_\infty$: $\models_{S_\infty}^V A$. -/
def Valid (A : ClForm) : Prop := ∀ t : SInftyNode, t.Forces A
/-- Definitional unfolding of `SInftyNode.Valid`. -/
lemma valid_def (A : ClForm) : Valid A = ∀ t : SInftyNode, t.Forces A := rfl
lemma valid_iff {A : ClForm} : Valid A ↔ ∀ t : SInftyNode, t.Forces A := Iff.rfl

/-- Validity in $S_\infty$ coincides with forcing at the root `⊥`. -/
theorem valid_iff_bot_forces {A : ClForm} : Valid A ↔ (⊥ : SInftyNode).Forces A :=
  ⟨fun h ↦ h ⊥, fun h _ ↦ h.mono bot_le⟩

/-- Assertibility in $S_\infty$: $\models_{S_\infty}^A A$. -/
def Assertible (A : ClForm) : Prop := ∃ t : SInftyNode, t.Forces A
/-- Definitional unfolding of `SInftyNode.Assertible`. -/
lemma assertible_def (A : ClForm) : Assertible A = ∃ t : SInftyNode, t.Forces A := rfl
lemma assertible_iff {A : ClForm} : Assertible A ↔ ∃ t : SInftyNode, t.Forces A := Iff.rfl
/-- Every valid sentence is assertible in $S_\infty$ (witnessed at `⊥`). -/
theorem Valid.assertible {A : ClForm} (h : Valid A) : Assertible A := ⟨⊥, h ⊥⟩

/-- Prevalence of an `NDE` in $S_\infty$: every node extends to one constructing `x`. -/
def PrevalentNDE (x : NDE) : Prop := ∀ t : SInftyNode, ∃ t' ≥ t, x ∈ t'.mSet
/-- Definitional unfolding of `SInftyNode.PrevalentNDE`. -/
lemma prevalentNDE_def (x : NDE) : PrevalentNDE x = ∀ t : SInftyNode, ∃ t' ≥ t, x ∈ t'.mSet := rfl

/-- Prevalence of a sentence in $S_\infty$: $\models_{S_\infty}^P A$. -/
def Prevalent (A : ClForm) : Prop := ∀ t : SInftyNode, ∃ t' ≥ t, t'.Forces A
/-- Definitional unfolding of `SInftyNode.Prevalent`. -/
lemma prevalent_def (A : ClForm) : Prevalent A = ∀ t : SInftyNode, ∃ t' ≥ t, t'.Forces A := rfl
/-- Every prevalent sentence is assertible in $S_\infty$. -/
theorem Prevalent.assertible {A : ClForm} (h : Prevalent A) : Assertible A :=
  let ⟨t', _, ht'⟩ := h ⊥; ⟨t', ht'⟩

/-- Finite semantic consequence $\Gamma \models_{S_\infty}^V \Delta$ in $S_\infty$. -/
def Conseq (Γ Δ : Finset ClForm) : Prop :=
  ∀ t : SInftyNode, (∀ A ∈ Γ, t.Forces A) → ∃ B ∈ Δ, t.Forces B
/-- Definitional unfolding of `SInftyNode.Conseq`. -/
lemma conseq_def (Γ Δ : Finset ClForm) :
    Conseq Γ Δ = ∀ t : SInftyNode, (∀ A ∈ Γ, t.Forces A) → ∃ B ∈ Δ, t.Forces B := rfl
lemma conseq_iff {Γ Δ : Finset ClForm} :
    Conseq Γ Δ ↔ ∀ t : SInftyNode, (∀ A ∈ Γ, t.Forces A) → ∃ B ∈ Δ, t.Forces B := Iff.rfl

theorem valid_iff_empty_conseq_singleton {A : ClForm} : Valid A ↔ Conseq ∅ {A} := by
  simp [Valid, Conseq]

/-! ### Prevalence, Global Negation, and Validity Calculations in $S_\infty$ -/

/-- Prevalence property (i): every `NDE` term is prevalent in $S_\infty$. -/
theorem prevalent_nde (x : NDE) : PrevalentNDE x :=
  fun t ↦ ⟨t.extendToNDE x, t.le_extendToNDE x, t.mem_mSet_extendToNDE x⟩

/-- Prevalence property (ii): every assertible sentence is prevalent in $S_\infty$. -/
theorem prevalent_of_assertible {A : ClForm} (h : Assertible A) : Prevalent A := by
  induction A with
  | var p =>
    rcases h with ⟨s, hs⟩
    exact fun t ↦ ⟨t.extendToArithEq p, t.le_extendToArithEq p,
      t.mem_eSet_extendToArithEq (mem_eSet_holds hs)⟩
  | bot => rcases h with ⟨_, hbot⟩; simp at hbot
  | and A B ihA ihB =>
    rcases h with ⟨s, hsA, hsB⟩
    intro t
    obtain ⟨t₁, ht₁, hAt₁⟩ := ihA ⟨s, hsA⟩ t
    obtain ⟨t₂, ht₂, hBt₂⟩ := ihB ⟨s, hsB⟩ t₁
    exact ⟨t₂, ht₁.trans ht₂, hAt₁.mono ht₂, hBt₂⟩
  | or A B ihA ihB =>
    rcases h with ⟨s, hs | hs⟩
    · intro t; obtain ⟨t', ht', hAt'⟩ := ihA ⟨s, hs⟩ t; exact ⟨t', ht', Or.inl hAt'⟩
    · intro t; obtain ⟨t', ht', hBt'⟩ := ihB ⟨s, hs⟩ t; exact ⟨t', ht', Or.inr hBt'⟩
  | imp A B ihA ihB =>
    rcases h with ⟨s, hs⟩
    by_cases hAssA : Assertible A
    · obtain ⟨s', hs', hAs'⟩ := ihA hAssA s
      obtain ⟨s'', _, hBs''⟩ := hs s' hs' hAs'
      exact fun t ↦ ⟨t, le_rfl, fun t' _ _ ↦ ihB ⟨s'', hBs''⟩ t'⟩
    · exact fun t ↦ ⟨t, le_rfl, fun t' _ hAt' ↦ (hAssA ⟨t', hAt'⟩).elim⟩

theorem prevalent_iff_assertible {A : ClForm} : Prevalent A ↔ Assertible A :=
  ⟨Prevalent.assertible, prevalent_of_assertible⟩

/-- Global behavior of negation in $S_\infty$: $t \models \neg A$ iff $\not\models^A A$. -/
theorem forces_neg_iff_not_assertible {t : SInftyNode} {A : ClForm} :
    t.Forces A.neg ↔ ¬ Assertible A := by
  rw [forces_neg_iff]
  refine ⟨fun h ⟨s, hs⟩ ↦ ?_, fun h t' _ hAt' ↦ h ⟨t', hAt'⟩⟩
  obtain ⟨t', ht', hAt'⟩ := prevalent_of_assertible ⟨s, hs⟩ t
  exact h t' ht' hAt'

theorem valid_neg_iff_not_assertible {A : ClForm} : Valid A.neg ↔ ¬ Assertible A :=
  valid_iff_bot_forces.trans forces_neg_iff_not_assertible

theorem assertible_neg_iff_not_assertible {A : ClForm} : Assertible A.neg ↔ ¬ Assertible A :=
  ⟨fun ⟨_, h⟩ ↦ forces_neg_iff_not_assertible.mp h,
    fun h ↦ ⟨⊥, forces_neg_iff_not_assertible.mpr h⟩⟩

theorem forces_neg_neg_iff_assertible {t : SInftyNode} {A : ClForm} :
    t.Forces A.neg.neg ↔ Assertible A := by
  rw [forces_neg_iff_not_assertible, assertible_neg_iff_not_assertible, not_not]

/-- Double-negation validity characterizes assertibility: $\models^V \neg\neg A \iff \models^A A$.
-/
theorem valid_neg_neg_iff_assertible {A : ClForm} : Valid A.neg.neg ↔ Assertible A :=
  valid_iff_bot_forces.trans forces_neg_neg_iff_assertible

/-- Strict finitistic implication reduces to $\neg A \lor \neg\neg B$ at every node. -/
theorem forces_imp_iff_neg_or_neg_neg {t : SInftyNode} {A B : ClForm} :
    t.Forces (A.imp B) ↔ t.Forces (A.neg.or B.neg.neg) := by
  rw [forces_or, forces_neg_iff_not_assertible, forces_neg_neg_iff_assertible, forces_imp]
  refine ⟨fun h ↦ ?_, fun h t' ht' hAt' ↦ ?_⟩
  · by_cases hA : Assertible A
    · obtain ⟨t', ht', hAt'⟩ := prevalent_of_assertible hA t
      obtain ⟨t'', _, hBt''⟩ := h t' ht' hAt'
      exact Or.inr ⟨t'', hBt''⟩
    · exact Or.inl hA
  · rcases h with hNA | hAB
    · exact (hNA ⟨t', hAt'⟩).elim
    · exact prevalent_of_assertible hAB t'

theorem assertible_var_iff {p : ArithEq} : Assertible (.var p) ↔ p.Holds :=
  ⟨fun ⟨_, h⟩ ↦ mem_eSet_holds h,
    fun hp ↦ ⟨(⊥ : SInftyNode).extendToArithEq p, (⊥ : SInftyNode).mem_eSet_extendToArithEq hp⟩⟩

/-- Falsum `⊥` is never assertible in $S_\infty$. -/
theorem not_assertible_bot : ¬ Assertible .bot := fun ⟨_, h⟩ ↦ h

/-- Assertibility calculation (i, a): $\models^A A \land B \iff \models^A A \land \models^A B$. -/
theorem assertible_and_iff {A B : ClForm} :
    Assertible (A.and B) ↔ Assertible A ∧ Assertible B := by
  refine ⟨fun ⟨t, hA, hB⟩ ↦ ⟨⟨t, hA⟩, ⟨t, hB⟩⟩, fun ⟨hA, hB⟩ ↦ ?_⟩
  obtain ⟨t₁, _, hAt₁⟩ := prevalent_of_assertible hA ⊥
  obtain ⟨t₂, ht₂, hBt₂⟩ := prevalent_of_assertible hB t₁
  exact ⟨t₂, hAt₁.mono ht₂, hBt₂⟩

/-- Assertibility calculation (i, b): $\models^A A \lor B \iff \models^A A \lor \models^A B$. -/
theorem assertible_or_iff {A B : ClForm} :
    Assertible (A.or B) ↔ Assertible A ∨ Assertible B :=
  ⟨fun ⟨t, h⟩ ↦ h.elim (fun hA ↦ Or.inl ⟨t, hA⟩) (fun hB ↦ Or.inr ⟨t, hB⟩),
    fun h ↦ h.elim (fun ⟨t, hA⟩ ↦ ⟨t, Or.inl hA⟩) (fun ⟨t, hB⟩ ↦ ⟨t, Or.inr hB⟩)⟩

/-- Assertibility calculation (i, c): $\models^A A \to B \iff \not\models^A A \lor \models^A B$. -/
theorem assertible_imp_iff {A B : ClForm} :
    Assertible (A.imp B) ↔ ¬ Assertible A ∨ Assertible B := by
  refine ⟨fun ⟨t, h⟩ ↦ ?_, fun h ↦ ⟨⊥, ?_⟩⟩
  · have h' := forces_imp_iff_neg_or_neg_neg.mp h
    rw [forces_or, forces_neg_iff_not_assertible, forces_neg_neg_iff_assertible] at h'
    exact h'
  · rw [forces_imp_iff_neg_or_neg_neg, forces_or, forces_neg_iff_not_assertible,
      forces_neg_neg_iff_assertible]
    exact h

/-- Validity calculation (ii, a): no atomic equation is valid in $S_\infty$. -/
theorem not_valid_var (p : ArithEq) : ¬ Valid (.var p) := fun h ↦ by
  have := h ⊥; simp at this

/-- Falsum `⊥` is never valid in $S_\infty$. -/
theorem not_valid_bot : ¬ Valid .bot := fun h ↦ h ⊥

/-- Validity calculation (ii, b): $\models^V A \land B \iff \models^V A \land \models^V B$. -/
theorem valid_and_iff {A B : ClForm} : Valid (A.and B) ↔ Valid A ∧ Valid B :=
  ⟨fun h ↦ ⟨fun t ↦ (h t).1, fun t ↦ (h t).2⟩, fun ⟨hA, hB⟩ t ↦ ⟨hA t, hB t⟩⟩

/-- Validity calculation (ii, c): $\models^V A \lor B \iff \models^V A \lor \models^V B$. -/
theorem valid_or_iff {A B : ClForm} : Valid (A.or B) ↔ Valid A ∨ Valid B := by
  simp [valid_iff_bot_forces]

/-- Validity calculation (ii, d): $\models^V A \to B \iff \models^A A \to B$. -/
theorem valid_imp_iff_assertible {A B : ClForm} : Valid (A.imp B) ↔ Assertible (A.imp B) := by
  refine ⟨Valid.assertible, fun ⟨s, hs⟩ t ↦ ?_⟩
  rw [forces_imp_iff_neg_or_neg_neg] at hs ⊢
  simpa [forces_neg_iff_not_assertible, forces_neg_neg_iff_assertible] using hs

theorem valid_imp_iff {A B : ClForm} : Valid (A.imp B) ↔ ¬ Assertible A ∨ Assertible B :=
  valid_imp_iff_assertible.trans assertible_imp_iff

private lemma bool_inf_eq_true {a b : Bool} : (a ⊓ b = true) ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private lemma bool_sup_eq_true {a b : Bool} : (a ⊔ b = true) ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

private lemma bool_himp_eq_true {a b : Bool} : (a ⇨ b = true) ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

/-- Classical Boolean evaluation under `ArithEq.Holds` characterizes assertibility in $S_\infty$.
-/
theorem eval_holds_iff_assertible (A : ClForm) :
    A.eval (fun p : ArithEq ↦ decide p.Holds) = true ↔ Assertible A := by
  induction A with
  | var p => simp [assertible_var_iff]
  | bot =>
    change false = true ↔ Assertible .bot
    simp [not_assertible_bot]
  | and B C ihB ihC =>
    rw [IntFormula.eval_and, bool_inf_eq_true, assertible_and_iff, ihB, ihC]
  | or B C ihB ihC =>
    rw [IntFormula.eval_or, bool_sup_eq_true, assertible_or_iff, ihB, ihC]
  | imp B C ihB ihC =>
    rw [IntFormula.eval_imp, bool_himp_eq_true, assertible_imp_iff, ihB, ihC, imp_iff_not_or]

/-- An implication $A \to B$ is valid in $S_\infty$ iff it evaluates to `true` under
`ArithEq.Holds`. -/
theorem valid_imp_iff_eval_holds (A B : ClForm) :
    Valid (A.imp B) ↔ (A.imp B).eval (fun p : ArithEq ↦ decide p.Holds) = true :=
  valid_imp_iff_assertible.trans (eval_holds_iff_assertible (A.imp B)).symm

/-- Weak excluded middle $\neg A \lor \neg\neg A$ is valid in $S_\infty$. -/
theorem valid_neg_or_neg_neg (A : ClForm) : Valid (A.neg.or A.neg.neg) := by
  rw [valid_or_iff, valid_neg_iff_not_assertible, valid_neg_neg_iff_assertible]
  exact (Classical.em (Assertible A)).symm

/-- Double-negation elimination $\neg\neg A \to A$ is valid in $S_\infty$. -/
theorem valid_dne (A : ClForm) : Valid (A.neg.neg.imp A) := by
  rw [valid_imp_iff, assertible_neg_iff_not_assertible, assertible_neg_iff_not_assertible, not_not]
  exact (Classical.em (Assertible A)).symm

/-- Peirce's law $((A \to B) \to A) \to A$ is valid in $S_\infty$. -/
theorem valid_peirce (A B : ClForm) : Valid (((A.imp B).imp A).imp A) := by
  rw [valid_imp_iff, assertible_imp_iff, assertible_imp_iff]; tauto

/-! ### Failure of LEM and MP, and Stability of $\mathrm{ClST}$ in $S_\infty$ -/

/-- Counterexample witnessing failure of LEM in $S_\infty$: $\overline{0} = \overline{0}$. -/
theorem not_valid_em_zeroEqZero :
    ¬ Valid ((IntFormula.var (ArithEq.mk .zero .zero)).or
      (IntFormula.var (ArithEq.mk .zero .zero)).neg) := by
  rw [valid_or_iff, valid_neg_iff_not_assertible]
  rintro (hv | hna)
  · exact not_valid_var ⟨.zero, .zero⟩ hv
  · exact hna (assertible_var_iff.mpr ArithEq.holds_zero_zero)

/-- Failure of the law of excluded middle for validity in $S_\infty$. -/
theorem exists_not_valid_em : ∃ A : ClForm, ¬ Valid (A.or A.neg) :=
  ⟨.var ⟨.zero, .zero⟩, not_valid_em_zeroEqZero⟩

/-- Explicit counterexample to Modus Ponens in $S_\infty$ with $A := (\overline{0} = \overline{0})$
and $B := A \to A$. -/
theorem mp_counterexample_zeroEqZero :
    let A : ClForm := .var ⟨.zero, .zero⟩
    let B : ClForm := A.imp A
    Valid (B.imp A) ∧ Valid B ∧ ¬ Valid A := by
  intro A B
  refine ⟨?_, ?_, not_valid_var ⟨.zero, .zero⟩⟩
  · rw [valid_imp_iff]; exact Or.inr (assertible_var_iff.mpr ArithEq.holds_zero_zero)
  · rw [valid_imp_iff]; exact (Classical.em (Assertible A)).symm

/-- Failure of Modus Ponens for validity in $S_\infty$. -/
theorem exists_not_valid_mp :
    ∃ A B : ClForm, Valid (B.imp A) ∧ Valid B ∧ ¬ Valid A :=
  ⟨(.var ⟨.zero, .zero⟩ : ClForm),
    IntFormula.imp (.var ⟨.zero, .zero⟩) (.var ⟨.zero, .zero⟩),
    mp_counterexample_zeroEqZero⟩

/-- Weakened Modus Ponens in $S_\infty$: valid $B \to A$ and valid $B$ imply assertible $A$. -/
theorem assertible_of_valid_imp {A B : ClForm} (hBA : Valid (B.imp A)) (hB : Valid B) :
    Assertible A :=
  (valid_imp_iff.mp hBA).elim (fun hNB ↦ (hNB hB.assertible).elim) id

/-- Stability of a formula in $S_\infty$: $\neg\neg A \models_{S_\infty}^V A$. -/
def IsStable (A : ClForm) : Prop := Conseq {A.neg.neg} {A}
/-- Definitional unfolding of `SInftyNode.IsStable`. -/
lemma isStable_def (A : ClForm) : IsStable A = Conseq {A.neg.neg} {A} := rfl

theorem isStable_iff {A : ClForm} :
    IsStable A ↔ ∀ t : SInftyNode, t.Forces A.neg.neg → t.Forces A := by simp [IsStable, Conseq]

theorem isStable_iff_assertible_imp_valid {A : ClForm} :
    IsStable A ↔ (Assertible A → Valid A) := by
  simp only [isStable_iff, forces_neg_neg_iff_assertible, Valid]
  exact ⟨fun h hA t ↦ h t hA, fun h t hA ↦ h hA t⟩

/-- Stability in $S_\infty$ is equivalent to validity of excluded middle $A \lor \neg A$. -/
theorem isStable_iff_valid_em {A : ClForm} : IsStable A ↔ Valid (A.or A.neg) := by
  rw [isStable_iff_assertible_imp_valid, valid_or_iff, valid_neg_iff_not_assertible, imp_iff_not_or,
    or_comm]

/-- Modus Ponens holds in $S_\infty$ when the conclusion is stable. -/
theorem valid_of_valid_imp_of_isStable {A B : ClForm} (hS : IsStable A)
    (hBA : Valid (B.imp A)) (hB : Valid B) : Valid A :=
  isStable_iff_assertible_imp_valid.mp hS (assertible_of_valid_imp hBA hB)

/-- Every formula in $\mathrm{ClST}$ is stable in $S_\infty$. -/
theorem isStable_of_isST {A : ClForm} (h : IsST A) : IsStable A := by
  rw [isStable_iff_assertible_imp_valid]
  induction h with
  | bot => intro hbot; exact (not_assertible_bot hbot).elim
  | imp B C => exact valid_imp_iff_assertible.mpr
  | @and B C _ _ ihB ihC =>
    intro hBC; obtain ⟨hB, hC⟩ := assertible_and_iff.mp hBC
    exact valid_and_iff.mpr ⟨ihB hB, ihC hC⟩
  | @or B C _ _ ihB ihC =>
    intro hBC; rcases assertible_or_iff.mp hBC with hB | hC
    · exact valid_or_iff.mpr (Or.inl (ihB hB))
    · exact valid_or_iff.mpr (Or.inr (ihC hC))

end SInftyNode

/-! ### Finite Models of Arithmetic $\mathcal{S}_{\mathrm{fin}}$ -/

/-- A finite model of strict finitistic arithmetic ($S \in \mathcal{S}_{\mathrm{fin}}$): a finite
interval-closed rooted sub-tree of $S_\infty$ satisfying the atomic prevalence condition. -/
@[ext] structure SFinModel : Type where
  /-- Finite set of nodes from $S_\infty$. -/
  nodes : Finset SInftyNode
  /-- Root node $t'_0$ of this model. -/
  root : SInftyNode
  /-- The root belongs to `nodes`. -/
  root_mem : root ∈ nodes
  /-- Every node lies above `root`. -/
  root_le : ∀ t ∈ nodes, root ≤ t
  /-- Every branch has no gaps in $S_\infty$ between `root` and any node in `nodes`. -/
  interval_closed : ∀ t ∈ nodes, ∀ u, root ≤ u → u ≤ t → u ∈ nodes
  /-- Atomic prevalence: any equation verified somewhere is eventually verified above any node. -/
  atomic_prevalent :
    ∀ p : ArithEq, (∃ t ∈ nodes, p ∈ t.eSet) → ∀ s ∈ nodes, ∃ s' ∈ nodes, s ≤ s' ∧ p ∈ s'.eSet

namespace SFinModel

/-- Forcing relation $t \models_S A$ in a finite model of arithmetic `S : SFinModel`. -/
def Forces (S : SFinModel) (t : SInftyNode) : ClForm → Prop
  | .var p => p ∈ t.eSet
  | .bot => False
  | .and A B => S.Forces t A ∧ S.Forces t B
  | .or A B => S.Forces t A ∨ S.Forces t B
  | .imp A B =>
    ∀ t' ∈ S.nodes, t ≤ t' → S.Forces t' A → ∃ t'' ∈ S.nodes, t' ≤ t'' ∧ S.Forces t'' B

@[simp, grind =] lemma forces_var (S : SFinModel) (t : SInftyNode) (p : ArithEq) :
    S.Forces t (.var p) ↔ p ∈ t.eSet := Iff.rfl
@[simp, grind =] lemma forces_bot (S : SFinModel) (t : SInftyNode) : S.Forces t .bot ↔ False :=
  Iff.rfl
@[simp, grind =] lemma forces_and (S : SFinModel) (t : SInftyNode) (A B : ClForm) :
    S.Forces t (A.and B) ↔ S.Forces t A ∧ S.Forces t B := Iff.rfl
@[simp, grind =] lemma forces_or (S : SFinModel) (t : SInftyNode) (A B : ClForm) :
    S.Forces t (A.or B) ↔ S.Forces t A ∨ S.Forces t B := Iff.rfl
@[simp, grind =] lemma forces_imp (S : SFinModel) (t : SInftyNode) (A B : ClForm) :
    S.Forces t (A.imp B) ↔
      ∀ t' ∈ S.nodes, t ≤ t' → S.Forces t' A → ∃ t'' ∈ S.nodes, t' ≤ t'' ∧ S.Forces t'' B :=
  Iff.rfl
@[simp] theorem forces_top (S : SFinModel) (t : SInftyNode) : S.Forces t .top := by
  simp [IntFormula.top_def]

theorem forces_neg_iff (S : SFinModel) (t : SInftyNode) (A : ClForm) :
    S.Forces t A.neg ↔ ∀ t' ∈ S.nodes, t ≤ t' → ¬ S.Forces t' A := by simp [IntFormula.neg_def]

/-- Persistence of forcing along $t \le u$ in any `SFinModel`. -/
theorem Forces.mono {S : SFinModel} {t u : SInftyNode} {A : ClForm}
    (h : S.Forces t A) (hle : t ≤ u) : S.Forces u A := by
  induction A with
  | var p => exact SInftyNode.eSet_mono hle h
  | bot => simp at h
  | and _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | or _ _ ihA ihB => exact h.elim (Or.inl ∘ ihA) (Or.inr ∘ ihB)
  | imp A B => exact fun t' ht' hut' hA ↦ h t' ht' (hle.trans hut') hA

/-- Validity $\models_S^V A$ in `S : SFinModel`. -/
def Valid (S : SFinModel) (A : ClForm) : Prop := ∀ t ∈ S.nodes, S.Forces t A
/-- Definitional unfolding of `SFinModel.Valid`. -/
lemma valid_def (S : SFinModel) (A : ClForm) :
    S.Valid A = ∀ t ∈ S.nodes, S.Forces t A := rfl
@[simp, grind =] lemma valid_iff {S : SFinModel} {A : ClForm} :
    S.Valid A ↔ ∀ t ∈ S.nodes, S.Forces t A := Iff.rfl

theorem valid_iff_root_forces (S : SFinModel) {A : ClForm} : S.Valid A ↔ S.Forces S.root A :=
  ⟨fun h ↦ h S.root S.root_mem, fun h t ht ↦ h.mono (S.root_le t ht)⟩

/-- Assertibility $\models_S^A A$ in `S : SFinModel`. -/
def Assertible (S : SFinModel) (A : ClForm) : Prop := ∃ t ∈ S.nodes, S.Forces t A
/-- Definitional unfolding of `SFinModel.Assertible`. -/
lemma assertible_def (S : SFinModel) (A : ClForm) :
    S.Assertible A = ∃ t ∈ S.nodes, S.Forces t A := rfl
@[simp, grind =] lemma assertible_iff {S : SFinModel} {A : ClForm} :
    S.Assertible A ↔ ∃ t ∈ S.nodes, S.Forces t A := Iff.rfl

/-- Every valid sentence is assertible in `S : SFinModel` (witnessed at `S.root`). -/
theorem Valid.assertible {S : SFinModel} {A : ClForm} (h : S.Valid A) : S.Assertible A :=
  ⟨S.root, S.root_mem, h S.root S.root_mem⟩

/-- Prevalence $\models_S^P A$ in `S : SFinModel`. -/
def Prevalent (S : SFinModel) (A : ClForm) : Prop :=
  ∀ t ∈ S.nodes, ∃ t' ∈ S.nodes, t ≤ t' ∧ S.Forces t' A
/-- Definitional unfolding of `SFinModel.Prevalent`. -/
lemma prevalent_def (S : SFinModel) (A : ClForm) :
    S.Prevalent A = ∀ t ∈ S.nodes, ∃ t' ∈ S.nodes, t ≤ t' ∧ S.Forces t' A := rfl
@[simp, grind =] lemma prevalent_iff {S : SFinModel} {A : ClForm} :
    S.Prevalent A ↔ ∀ t ∈ S.nodes, ∃ t' ∈ S.nodes, t ≤ t' ∧ S.Forces t' A := Iff.rfl

/-- Every prevalent sentence is assertible in `S : SFinModel`. -/
theorem Prevalent.assertible {S : SFinModel} {A : ClForm} (h : S.Prevalent A) : S.Assertible A :=
  let ⟨t', ht', _, hAt'⟩ := h S.root S.root_mem; ⟨t', ht', hAt'⟩

/-- Finite semantic consequence $\Gamma \models_S^V \Delta$ in `S : SFinModel`. -/
def Conseq (S : SFinModel) (Γ Δ : Finset ClForm) : Prop :=
  ∀ t ∈ S.nodes, (∀ A ∈ Γ, S.Forces t A) → ∃ B ∈ Δ, S.Forces t B
/-- Definitional unfolding of `SFinModel.Conseq`. -/
lemma conseq_def (S : SFinModel) (Γ Δ : Finset ClForm) :
    S.Conseq Γ Δ = ∀ t ∈ S.nodes, (∀ A ∈ Γ, S.Forces t A) → ∃ B ∈ Δ, S.Forces t B := rfl
@[simp, grind =] lemma conseq_iff {S : SFinModel} {Γ Δ : Finset ClForm} :
    S.Conseq Γ Δ ↔ ∀ t ∈ S.nodes, (∀ A ∈ Γ, S.Forces t A) → ∃ B ∈ Δ, S.Forces t B := Iff.rfl
theorem valid_iff_empty_conseq_singleton {S : SFinModel} {A : ClForm} :
    S.Valid A ↔ S.Conseq ∅ {A} := by simp

/-- Stability in `S : SFinModel`: $\neg\neg A \models_S^V A$. -/
def IsStable (S : SFinModel) (A : ClForm) : Prop := S.Conseq {A.neg.neg} {A}
/-- Definitional unfolding of `SFinModel.IsStable`. -/
lemma isStable_def (S : SFinModel) (A : ClForm) :
    S.IsStable A = S.Conseq {A.neg.neg} {A} := rfl
@[simp, grind =] theorem isStable_iff {S : SFinModel} {A : ClForm} :
    S.IsStable A ↔ ∀ t ∈ S.nodes, S.Forces t A.neg.neg → S.Forces t A := by
  simp [IsStable]

/-- Full prevalence property in $\mathcal{S}_{\mathrm{fin}}$: assertibility implies prevalence. -/
theorem prevalent_of_assertible {S : SFinModel} {A : ClForm} (h : S.Assertible A) :
    S.Prevalent A := by
  induction A with
  | var p => exact S.atomic_prevalent p h
  | bot => rcases h with ⟨_, _, hbot⟩; simp at hbot
  | and A B ihA ihB =>
    rcases h with ⟨t, ht, hAt, hBt⟩; intro s hs
    obtain ⟨s₁, hs₁, hss₁, hAs₁⟩ := ihA ⟨t, ht, hAt⟩ s hs
    obtain ⟨s₂, hs₂, hs₁s₂, hBs₂⟩ := ihB ⟨t, ht, hBt⟩ s₁ hs₁
    exact ⟨s₂, hs₂, hss₁.trans hs₁s₂, hAs₁.mono hs₁s₂, hBs₂⟩
  | or A B ihA ihB =>
    rcases h with ⟨t, ht, h | h⟩
    · intro s hs
      obtain ⟨s', hs', hss', hAs'⟩ := ihA ⟨t, ht, h⟩ s hs; exact ⟨s', hs', hss', Or.inl hAs'⟩
    · intro s hs
      obtain ⟨s', hs', hss', hBs'⟩ := ihB ⟨t, ht, h⟩ s hs; exact ⟨s', hs', hss', Or.inr hBs'⟩
  | imp A B ihA ihB =>
    rcases h with ⟨t, ht, hAB⟩
    by_cases hAssA : S.Assertible A
    · obtain ⟨t', ht', htt', hAt'⟩ := ihA hAssA t ht
      obtain ⟨t'', ht'', _, hBt''⟩ := hAB t' ht' htt' hAt'
      exact fun s hs ↦ ⟨s, hs, le_rfl, fun s' hs' _ _ ↦ ihB ⟨t'', ht'', hBt''⟩ s' hs'⟩
    · exact fun s hs ↦ ⟨s, hs, le_rfl, fun s' hs' _ hAs' ↦ (hAssA ⟨s', hs', hAs'⟩).elim⟩

theorem prevalent_iff_assertible {S : SFinModel} {A : ClForm} : S.Prevalent A ↔ S.Assertible A :=
  ⟨Prevalent.assertible, prevalent_of_assertible⟩

theorem forces_neg_iff_not_assertible {S : SFinModel} {t : SInftyNode} (ht : t ∈ S.nodes)
    {A : ClForm} : S.Forces t A.neg ↔ ¬ S.Assertible A := by
  rw [forces_neg_iff]
  refine ⟨fun h ⟨s, hs, hAs⟩ ↦ ?_, fun h t' ht' _ hAt' ↦ h ⟨t', ht', hAt'⟩⟩
  obtain ⟨t', ht', htt', hAt'⟩ := prevalent_of_assertible ⟨s, hs, hAs⟩ t ht
  exact h t' ht' htt' hAt'

theorem valid_neg_iff_not_assertible {S : SFinModel} {A : ClForm} :
    S.Valid A.neg ↔ ¬ S.Assertible A :=
  (valid_iff_root_forces S).trans (forces_neg_iff_not_assertible S.root_mem)

theorem assertible_neg_iff_not_assertible {S : SFinModel} {A : ClForm} :
    S.Assertible A.neg ↔ ¬ S.Assertible A :=
  ⟨fun ⟨_, ht, h⟩ ↦ (forces_neg_iff_not_assertible ht).mp h,
    fun h ↦ ⟨S.root, S.root_mem, (forces_neg_iff_not_assertible S.root_mem).mpr h⟩⟩

theorem forces_neg_neg_iff_assertible {S : SFinModel} {t : SInftyNode} (ht : t ∈ S.nodes)
    {A : ClForm} : S.Forces t A.neg.neg ↔ S.Assertible A := by
  rw [forces_neg_iff_not_assertible ht, assertible_neg_iff_not_assertible, not_not]

theorem valid_neg_neg_iff_assertible {S : SFinModel} {A : ClForm} :
    S.Valid A.neg.neg ↔ S.Assertible A :=
  (valid_iff_root_forces S).trans (forces_neg_neg_iff_assertible S.root_mem)

theorem forces_imp_iff_neg_or_neg_neg {S : SFinModel} {t : SInftyNode} (ht : t ∈ S.nodes)
    {A B : ClForm} : S.Forces t (A.imp B) ↔ S.Forces t (A.neg.or B.neg.neg) := by
  rw [forces_or, forces_neg_iff_not_assertible ht, forces_neg_neg_iff_assertible ht, forces_imp]
  refine ⟨fun h ↦ ?_, fun h t' ht' _ hAt' ↦ ?_⟩
  · by_cases hA : S.Assertible A
    · obtain ⟨t', ht', htt', hAt'⟩ := prevalent_of_assertible hA t ht
      obtain ⟨t'', ht'', _, hBt''⟩ := h t' ht' htt' hAt'
      exact Or.inr ⟨t'', ht'', hBt''⟩
    · exact Or.inl hA
  · rcases h with hNA | hAB
    · exact (hNA ⟨t', ht', hAt'⟩).elim
    · exact prevalent_of_assertible hAB t' ht'

/-- Assertibility calculation for conjunction in `S : SFinModel`. -/
theorem assertible_and_iff {S : SFinModel} {A B : ClForm} :
    S.Assertible (A.and B) ↔ S.Assertible A ∧ S.Assertible B := by
  refine ⟨fun ⟨t, ht, hA, hB⟩ ↦ ⟨⟨t, ht, hA⟩, ⟨t, ht, hB⟩⟩, fun ⟨hA, hB⟩ ↦ ?_⟩
  obtain ⟨t₁, ht₁, _, hAt₁⟩ := prevalent_of_assertible hA S.root S.root_mem
  obtain ⟨t₂, ht₂, ht₁t₂, hBt₂⟩ := prevalent_of_assertible hB t₁ ht₁
  exact ⟨t₂, ht₂, hAt₁.mono ht₁t₂, hBt₂⟩

/-- Assertibility calculation for disjunction in `S : SFinModel`. -/
theorem assertible_or_iff {S : SFinModel} {A B : ClForm} :
    S.Assertible (A.or B) ↔ S.Assertible A ∨ S.Assertible B :=
  ⟨fun ⟨t, ht, h⟩ ↦ h.elim (fun hA ↦ Or.inl ⟨t, ht, hA⟩) (fun hB ↦ Or.inr ⟨t, ht, hB⟩),
    fun h ↦ h.elim (fun ⟨t, ht, hA⟩ ↦ ⟨t, ht, Or.inl hA⟩) (fun ⟨t, ht, hB⟩ ↦ ⟨t, ht, Or.inr hB⟩)⟩

/-- Assertibility calculation for implication in `S : SFinModel`. -/
theorem assertible_imp_iff {S : SFinModel} {A B : ClForm} :
    S.Assertible (A.imp B) ↔ ¬ S.Assertible A ∨ S.Assertible B := by
  refine ⟨fun ⟨t, ht, h⟩ ↦ ?_, fun h ↦ ⟨S.root, S.root_mem, ?_⟩⟩
  · have h' := (forces_imp_iff_neg_or_neg_neg ht).mp h
    rw [forces_or, forces_neg_iff_not_assertible ht, forces_neg_neg_iff_assertible ht] at h'
    exact h'
  · rw [forces_imp_iff_neg_or_neg_neg S.root_mem, forces_or,
      forces_neg_iff_not_assertible S.root_mem, forces_neg_neg_iff_assertible S.root_mem]
    exact h

/-- An atomic equation is valid in `S : SFinModel` iff it is verified at `S.root`. -/
theorem valid_var_iff_root_forces (S : SFinModel) (p : ArithEq) :
    S.Valid (.var p) ↔ S.Forces S.root (.var p) := valid_iff_root_forces S

/-- Falsum `⊥` is never valid in `S : SFinModel`. -/
theorem not_valid_bot (S : SFinModel) : ¬ S.Valid .bot := fun h ↦ h S.root S.root_mem

/-- Validity calculation for conjunction in `S : SFinModel`. -/
theorem valid_and_iff {S : SFinModel} {A B : ClForm} : S.Valid (A.and B) ↔ S.Valid A ∧ S.Valid B :=
  ⟨fun h ↦ ⟨fun t ht ↦ (h t ht).1, fun t ht ↦ (h t ht).2⟩, fun ⟨hA, hB⟩ t ht ↦ ⟨hA t ht, hB t ht⟩⟩

/-- Validity calculation for disjunction in `S : SFinModel`. -/
theorem valid_or_iff {S : SFinModel} {A B : ClForm} : S.Valid (A.or B) ↔ S.Valid A ∨ S.Valid B := by
  simp only [valid_iff_root_forces, forces_or]

/-- Implication validity coincides with implication assertibility in `S : SFinModel`. -/
theorem valid_imp_iff_assertible {S : SFinModel} {A B : ClForm} :
    S.Valid (A.imp B) ↔ S.Assertible (A.imp B) := by
  refine ⟨Valid.assertible, fun ⟨s, hs, hAB⟩ t ht ↦ ?_⟩
  rw [forces_imp_iff_neg_or_neg_neg hs, forces_or, forces_neg_iff_not_assertible hs,
    forces_neg_neg_iff_assertible hs] at hAB
  rw [forces_imp_iff_neg_or_neg_neg ht, forces_or, forces_neg_iff_not_assertible ht,
    forces_neg_neg_iff_assertible ht]
  exact hAB

theorem valid_imp_iff {S : SFinModel} {A B : ClForm} :
    S.Valid (A.imp B) ↔ ¬ S.Assertible A ∨ S.Assertible B :=
  valid_imp_iff_assertible.trans assertible_imp_iff

/-- Weak excluded middle $\neg A \lor \neg\neg A$ is valid in every `S : SFinModel`. -/
theorem valid_neg_or_neg_neg (S : SFinModel) (A : ClForm) : S.Valid (A.neg.or A.neg.neg) := by
  rw [valid_or_iff, valid_neg_iff_not_assertible, valid_neg_neg_iff_assertible]
  exact (Classical.em (S.Assertible A)).symm

/-- Double-negation elimination $\neg\neg A \to A$ is valid in every `S : SFinModel`. -/
theorem valid_dne (S : SFinModel) (A : ClForm) : S.Valid (A.neg.neg.imp A) := by
  rw [valid_imp_iff, assertible_neg_iff_not_assertible, assertible_neg_iff_not_assertible, not_not]
  exact (Classical.em (S.Assertible A)).symm

/-- Peirce's law $((A \to B) \to A) \to A$ is valid in every `S : SFinModel`. -/
theorem valid_peirce (S : SFinModel) (A B : ClForm) : S.Valid (((A.imp B).imp A).imp A) := by
  rw [valid_imp_iff, assertible_imp_iff, assertible_imp_iff]; tauto

theorem isStable_iff_assertible_imp_valid {S : SFinModel} {A : ClForm} :
    S.IsStable A ↔ (S.Assertible A → S.Valid A) := by
  refine ⟨fun h hA t ht ↦ ?_, fun h t ht hnn ↦ ⟨A, Finset.mem_singleton_self A,
    h ((forces_neg_neg_iff_assertible ht).mp (hnn _ (Finset.mem_singleton_self _))) t ht⟩⟩
  have hnn : S.Forces t A.neg.neg := (forces_neg_neg_iff_assertible ht).mpr hA
  obtain ⟨B, hB, hFB⟩ := h t ht (fun _ hmem ↦ by rw [Finset.mem_singleton.mp hmem]; exact hnn)
  rw [Finset.mem_singleton.mp hB] at hFB
  exact hFB

theorem isStable_iff_valid_em {S : SFinModel} {A : ClForm} :
    S.IsStable A ↔ S.Valid (A.or A.neg) := by
  rw [isStable_iff_assertible_imp_valid, valid_or_iff, valid_neg_iff_not_assertible, imp_iff_not_or,
    or_comm]

/-- Weakened Modus Ponens in `S : SFinModel`: valid `B → A` and valid `B` yield assertible `A`.
-/
theorem assertible_of_valid_imp {S : SFinModel} {A B : ClForm}
    (hBA : S.Valid (B.imp A)) (hB : S.Valid B) : S.Assertible A :=
  (valid_imp_iff.mp hBA).elim (fun hNB ↦ (hNB hB.assertible).elim) id

/-- Modus Ponens holds in `S : SFinModel` when the conclusion `A` is stable. -/
theorem valid_of_valid_imp_of_isStable {S : SFinModel} {A B : ClForm} (hS : S.IsStable A)
    (hBA : S.Valid (B.imp A)) (hB : S.Valid B) : S.Valid A :=
  isStable_iff_assertible_imp_valid.mp hS (assertible_of_valid_imp hBA hB)

/-- Every formula in $\mathrm{ClST}$ is stable in every finite model `S : SFinModel`. -/
theorem isStable_of_isST {S : SFinModel} {A : ClForm} (h : IsST A) : S.IsStable A := by
  rw [isStable_iff_assertible_imp_valid]
  induction h with
  | bot => intro hbot; rcases hbot with ⟨_, _, hf⟩; simp at hf
  | imp B C => exact valid_imp_iff_assertible.mpr
  | @and B C _ _ ihB ihC =>
    intro hBC; obtain ⟨hB, hC⟩ := assertible_and_iff.mp hBC
    exact valid_and_iff.mpr ⟨ihB hB, ihC hC⟩
  | @or B C _ _ ihB ihC =>
    intro hBC; rcases assertible_or_iff.mp hBC with hB | hC
    · exact valid_or_iff.mpr (Or.inl (ihB hB))
    · exact valid_or_iff.mpr (Or.inr (ihC hC))

/-- Verifying $\overline{0} = \overline{0}$ is a valid initial transition from `⊥` in $S_\infty$. -/
lemma valid_step_zeroEqZero :
    SInftyStep.Valid (⊥ : SInftyNode).state (.eq .zero .zero) := by simp

/-- Direct child of `⊥` verifying $\overline{0} = \overline{0}$. -/
def twoNodeChild : SInftyNode :=
  (⊥ : SInftyNode).snoc (.eq .zero .zero) valid_step_zeroEqZero

/-- The root `⊥` and `twoNodeChild` are distinct nodes of $S_\infty$. -/
theorem bot_ne_twoNodeChild : (⊥ : SInftyNode) ≠ twoNodeChild :=
  (SInftyNode.lt_snoc (⊥ : SInftyNode) (.eq .zero .zero) valid_step_zeroEqZero).ne

/-- Concrete non-degenerate 2-node finite model of arithmetic with `root = ⊥`
($E(\bot) = \emptyset$) and direct child `twoNodeChild` verifying $\overline{0} = \overline{0}$. -/
def twoNodeZeroEqZero : SFinModel where
  nodes := {⊥, twoNodeChild}
  root := ⊥
  root_mem := Finset.mem_insert_self _ _
  root_le _ _ := bot_le
  interval_closed t ht u _ hut := by
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · have hu_bot : u = ⊥ := le_antisymm hut bot_le; simp [hu_bot]
    · rw [Finset.mem_singleton] at ht'; subst ht'
      cases hlen : u.steps with
      | nil => simp [SInftyNode.ext_iff, hlen]
      | cons step rest =>
        cases rest with
        | nil =>
          have hsub : u.steps.length = twoNodeChild.steps.length := by simp [hlen, twoNodeChild]
          have heq : u = twoNodeChild := SInftyNode.ext (hut.eq_of_length_le hsub.symm.le)
          simp [heq]
        | cons _ _ => have hle := hut.length_le; simp [hlen, twoNodeChild] at hle
  atomic_prevalent p h s hs := by
    rcases h with ⟨t, ht, hpt⟩
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · simp at hpt
    · rw [Finset.mem_singleton] at ht'; subst ht'
      refine ⟨twoNodeChild, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_, hpt⟩
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact bot_le
      · rw [Finset.mem_singleton] at hs'; subst hs'; exact le_rfl

@[simp] lemma twoNodeZeroEqZero_root : twoNodeZeroEqZero.root = ⊥ := rfl

/-- `twoNodeZeroEqZero` has exactly `2` nodes. -/
theorem twoNodeZeroEqZero_card : twoNodeZeroEqZero.nodes.card = 2 :=
  Finset.card_pair bot_ne_twoNodeChild

/-- Excluded middle fails in `twoNodeZeroEqZero` for $\overline{0} = \overline{0}$. -/
theorem not_valid_em_twoNodeZeroEqZero :
    ¬ twoNodeZeroEqZero.Valid ((IntFormula.var (ArithEq.mk .zero .zero)).or
      (IntFormula.var (ArithEq.mk .zero .zero)).neg) := by
  rw [valid_or_iff, valid_neg_iff_not_assertible, valid_var_iff_root_forces]
  rintro (hr | hna)
  · simp at hr
  · exact hna ⟨twoNodeChild, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by
      simp [twoNodeChild]⟩

/-- Failure of LEM in $\mathcal{S}_{\mathrm{fin}}$, witnessed by `twoNodeZeroEqZero`. -/
theorem exists_sFin_not_valid_em : ∃ (S : SFinModel) (A : ClForm), ¬ S.Valid (A.or A.neg) :=
  ⟨twoNodeZeroEqZero, (.var ⟨.zero, .zero⟩ : ClForm), not_valid_em_twoNodeZeroEqZero⟩

/-- Explicit counterexample to Modus Ponens in `twoNodeZeroEqZero` with
$A := (\overline{0} = \overline{0})$ and $B := A \to A$. -/
theorem mp_counterexample_twoNodeZeroEqZero :
    let A : ClForm := .var ⟨.zero, .zero⟩
    let B : ClForm := A.imp A
    twoNodeZeroEqZero.Valid (B.imp A) ∧ twoNodeZeroEqZero.Valid B ∧
      ¬ twoNodeZeroEqZero.Valid A := by
  intro A B; refine ⟨?_, ?_, ?_⟩
  · rw [valid_imp_iff]
    exact Or.inr ⟨twoNodeChild, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      by simp [A, twoNodeChild]⟩
  · rw [valid_imp_iff]; exact (Classical.em (twoNodeZeroEqZero.Assertible A)).symm
  · rw [valid_var_iff_root_forces]; simp

/-- Failure of Modus Ponens in $\mathcal{S}_{\mathrm{fin}}$, witnessed by `twoNodeZeroEqZero`. -/
theorem exists_sFin_not_valid_mp :
    ∃ (S : SFinModel) (A B : ClForm), S.Valid (B.imp A) ∧ S.Valid B ∧ ¬ S.Valid A :=
  ⟨twoNodeZeroEqZero, (.var ⟨.zero, .zero⟩ : ClForm),
    IntFormula.imp (.var ⟨.zero, .zero⟩) (.var ⟨.zero, .zero⟩),
    mp_counterexample_twoNodeZeroEqZero⟩

end SFinModel

/-! ### Model Contraction $S_\infty \vert t$ and $\mathcal{S}$ -/

namespace SInftyNode

/-- Contraction model $S_\infty \vert t \in \mathcal{S}_{\mathrm{fin}}$ whose nodes are
`{ u | u ≤ t }` with root `⊥`. -/
def contract (t : SInftyNode) : SFinModel where
  nodes := t.prefixes
  root := ⊥
  root_mem := mem_prefixes_iff.mpr bot_le
  root_le _ _ := bot_le
  interval_closed u hu v _ hvu := mem_prefixes_iff.mpr (hvu.trans (mem_prefixes_iff.mp hu))
  atomic_prevalent p hp s hs := by
    rcases hp with ⟨u, hu, hpu⟩
    exact ⟨t, mem_prefixes_iff.mpr le_rfl, mem_prefixes_iff.mp hs,
      eSet_mono (mem_prefixes_iff.mp hu) hpu⟩

@[simp, grind =] lemma contract_nodes (t : SInftyNode) : t.contract.nodes = t.prefixes := rfl
@[simp, grind =] lemma contract_root (t : SInftyNode) : t.contract.root = ⊥ := rfl

theorem mem_contract_iff {t u : SInftyNode} : u ∈ t.contract.nodes ↔ u ≤ t := mem_prefixes_iff

/-- A node `t : SInftyNode` is a contraction node for `A : ClForm` ($t \in T_A$) if every
assertible equation occurring in `A` is already verified at `t`. -/
def IsContractionNode (A : ClForm) (t : SInftyNode) : Prop :=
  ∀ p ∈ varFinset A, Assertible (.var p) → p ∈ t.eSet

/-- Definitional unfolding of `SInftyNode.IsContractionNode`. -/
lemma isContractionNode_def (A : ClForm) (t : SInftyNode) :
    IsContractionNode A t = ∀ p ∈ varFinset A, Assertible (.var p) → p ∈ t.eSet := rfl

theorem isContractionNode_iff {A : ClForm} {t : SInftyNode} :
    t.IsContractionNode A ↔ ∀ p ∈ varFinset A, Assertible (.var p) → p ∈ t.eSet := Iff.rfl

/-- Upward persistence of `t.IsContractionNode A` along prefix extensions `t ≤ u`. -/
theorem IsContractionNode.mono {A : ClForm} {t u : SInftyNode} (ht : t.IsContractionNode A)
    (hle : t ≤ u) : u.IsContractionNode A := fun p hp hA ↦ eSet_mono hle (ht p hp hA)

/-- Any contraction node for `A.and B` is a contraction node for `A`. -/
theorem IsContractionNode.and_left {A B : ClForm} {t : SInftyNode}
    (h : t.IsContractionNode (A.and B)) : t.IsContractionNode A :=
  fun p hp hA ↦ h p (Finset.mem_union_left _ hp) hA

/-- Any contraction node for `A.and B` is a contraction node for `B`. -/
theorem IsContractionNode.and_right {A B : ClForm} {t : SInftyNode}
    (h : t.IsContractionNode (A.and B)) : t.IsContractionNode B :=
  fun p hp hA ↦ h p (Finset.mem_union_right _ hp) hA

/-- Any contraction node for `A.or B` is a contraction node for `A`. -/
theorem IsContractionNode.or_left {A B : ClForm} {t : SInftyNode}
    (h : t.IsContractionNode (A.or B)) : t.IsContractionNode A :=
  fun p hp hA ↦ h p (Finset.mem_union_left _ hp) hA

/-- Any contraction node for `A.or B` is a contraction node for `B`. -/
theorem IsContractionNode.or_right {A B : ClForm} {t : SInftyNode}
    (h : t.IsContractionNode (A.or B)) : t.IsContractionNode B :=
  fun p hp hA ↦ h p (Finset.mem_union_right _ hp) hA

/-- Any contraction node for `A.imp B` is a contraction node for `A`. -/
theorem IsContractionNode.imp_left {A B : ClForm} {t : SInftyNode}
    (h : t.IsContractionNode (A.imp B)) : t.IsContractionNode A :=
  fun p hp hA ↦ h p (Finset.mem_union_left _ hp) hA

/-- Any contraction node for `A.imp B` is a contraction node for `B`. -/
theorem IsContractionNode.imp_right {A B : ClForm} {t : SInftyNode}
    (h : t.IsContractionNode (A.imp B)) : t.IsContractionNode B :=
  fun p hp hA ↦ h p (Finset.mem_union_right _ hp) hA

private lemma exists_finset_contractionNode (F : Finset ArithEq) (t : SInftyNode) :
    ∃ t' ≥ t, ∀ p ∈ F, Assertible (.var p) → p ∈ t'.eSet := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨t, le_rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert p s hp ih =>
    obtain ⟨t₁, ht₁, hs₁⟩ := ih
    refine ⟨t₁.extendToArithEq p, ht₁.trans (t₁.le_extendToArithEq p), fun q hq hAq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact t₁.mem_eSet_extendToArithEq (assertible_var_iff.mp hAq)
    · exact eSet_mono (t₁.le_extendToArithEq p) (hs₁ q hqs hAq)

/-- Above every node `t : SInftyNode`, there exists a contraction node for `A : ClForm`. -/
theorem exists_contractionNode (A : ClForm) (t : SInftyNode) :
    ∃ t' ≥ t, t'.IsContractionNode A := exists_finset_contractionNode (varFinset A) t

/-- Model contraction (i): for `t ∈ T_A`, `Assertible A ↔ t.contract.Forces t A`. -/
theorem assertible_iff_forces_contract {A : ClForm} {t : SInftyNode}
    (ht : t.IsContractionNode A) : Assertible A ↔ t.contract.Forces t A := by
  induction A with
  | var p => exact ⟨fun hA ↦ ht p (by simp) hA, fun hp ↦ ⟨t, hp⟩⟩
  | bot => simp [not_assertible_bot]
  | and A B ihA ihB =>
    rw [assertible_and_iff, SFinModel.forces_and, ihA ht.and_left, ihB ht.and_right]
  | or A B ihA ihB =>
    rw [assertible_or_iff, SFinModel.forces_or, ihA ht.or_left, ihB ht.or_right]
  | imp A B ihA ihB =>
    rw [assertible_imp_iff, SFinModel.forces_imp]
    refine ⟨fun h t' ht' htt' hAt' ↦ ?_, fun h ↦ ?_⟩
    · have hteq : t' = t := le_antisymm (mem_contract_iff.mp ht') htt'
      subst t'
      rcases h with hNA | hB
      · exact (hNA ((ihA ht.imp_left).mpr hAt')).elim
      · exact ⟨t, mem_contract_iff.mpr le_rfl, le_rfl, (ihB ht.imp_right).mp hB⟩
    · by_cases hA : Assertible A
      · obtain ⟨t'', ht''_mem, ht''_le, hBt''⟩ :=
          h t (mem_contract_iff.mpr le_rfl) le_rfl ((ihA ht.imp_left).mp hA)
        have hteq : t'' = t := le_antisymm (mem_contract_iff.mp ht''_mem) ht''_le
        subst t''
        exact Or.inr ((ihB ht.imp_right).mpr hBt'')
      · exact Or.inl hA

/-- Model contraction (ii): for `t ∈ T_A`, `Valid A ↔ t.contract.Forces ⊥ A`. -/
theorem valid_iff_bot_forces_contract {A : ClForm} {t : SInftyNode}
    (ht : t.IsContractionNode A) : Valid A ↔ t.contract.Forces ⊥ A := by
  induction A with
  | var p => exact ⟨fun hv ↦ (not_valid_var p hv).elim, fun hp ↦ by simp at hp⟩
  | bot => simp [not_valid_bot]
  | and A B ihA ihB =>
    rw [valid_and_iff, SFinModel.forces_and, ihA ht.and_left, ihB ht.and_right]
  | or A B ihA ihB =>
    rw [valid_or_iff, SFinModel.forces_or, ihA ht.or_left, ihB ht.or_right]
  | imp A B _ _ =>
    rw [valid_imp_iff_assertible, assertible_iff_forces_contract ht, SFinModel.forces_imp,
      SFinModel.forces_imp]
    refine ⟨fun h t' ht' _ hAt' ↦ ?_, fun h t' ht' _ hAt' ↦ h t' ht' bot_le hAt'⟩
    obtain ⟨t'', ht''_mem, ht''_le, hBt''⟩ :=
      h t (mem_contract_iff.mpr le_rfl) le_rfl (hAt'.mono (mem_contract_iff.mp ht'))
    have hteq : t'' = t := le_antisymm (mem_contract_iff.mp ht''_mem) ht''_le
    subst t''
    exact ⟨t, mem_contract_iff.mpr le_rfl, mem_contract_iff.mp ht', hBt''⟩

/-- If `A` is valid in every finite model $S \in \mathcal{S}_{\mathrm{fin}}$, then `A` is valid
in $S_\infty$. -/
theorem valid_of_forall_sFin_valid {A : ClForm} (h : ∀ S : SFinModel, S.Valid A) : Valid A := by
  obtain ⟨t, _, ht⟩ := exists_contractionNode A ⊥
  exact (valid_iff_bot_forces_contract ht).mpr (h t.contract ⊥ (mem_contract_iff.mpr bot_le))

/-- Model contraction (iii): validity in $\mathcal{S} = \mathcal{S}_{\mathrm{fin}} \cup
\{S_\infty\}$ coincides with validity in $\mathcal{S}_{\mathrm{fin}}$. -/
theorem valid_in_S_iff_valid_in_SFin {A : ClForm} :
    (Valid A ∧ ∀ S : SFinModel, S.Valid A) ↔ ∀ S : SFinModel, S.Valid A :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨valid_of_forall_sFin_valid h, h⟩⟩

end SInftyNode

end Papers.arxiv_2301_12070
