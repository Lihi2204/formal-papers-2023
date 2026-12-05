module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Bargmann, Heike Wehrheim, "Lifting the
   Reasoning Level in Generic Weak Memory Verification (Extended Version)", arXiv:2309.01433,
   https://arxiv.org/abs/2309.01433. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2309_01433.Syntax
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# Transition Systems, View-Based Assertions, and Generic Memory-Model Axioms

Formalizes Section 3.1 of Lara Bargmann and Heike Wehrheim, *"Lifting the Reasoning Level in
Generic Weak Memory Verification (Extended Version)"* (`arXiv:2309.01433`):

## Main definitions

- `WeakMemoryTS`: generic transition system `TS = (Act_ext, Σ, I, T)` built on `Cslib.LTS`,
  together with view-maximality predicates `vmax`, interference over-approximations `interf`, and
  local register projection `regVal`.
- `WeakMemoryTS.IsViewPreservingSim`, `WeakMemoryTS.beta`: view-preserving simulation `β`
  (Definition 1, `def:beta`).
- `WeakMemoryTS.impossibleVal`, `definiteVal`, `maxView`, `maxVal`, `syncCondObs`, `condObs`:
  the six atomic view-based global assertions (Definition 2, `def:assertions`).
- `GlobalAssertion`, `Assertion`: inductive global (`𝒢`) and combined (`𝒜`) assertion languages
  with semantic interpretations `evalGlobal` and `evalAssertion`, and register footprint
  `Assertion.regs`.
- `WeakMemoryTS.IsBetaStable`: `β`-stability (Definition 3).
- `AxiomC1`–`AxiomC4` (Figure 3, `fig:core-axioms`), `AxiomSV1`–`AxiomSV2`,
  `AxiomRW1`–`AxiomRW7` (Figure 4, `fig:sv-axioms`), `AxiomFNC`, `AxiomMP`.
- `HasLocalSemantics`: memory-model-independent local register semantics laws (Section 2).

## Main results

- `WeakMemoryTS.isViewPreservingSim_beta`, `WeakMemoryTS.subset_beta_of_isViewPreservingSim`:
  `β` is indeed the weakest (greatest) view-preserving simulation, and is reflexive and transitive.
- `WeakMemoryTS.evalGlobal_isBetaStable`: every global assertion in `𝒢` is `β`-stable.
- `WeakMemoryTS.fence_stable` (Lemma 1, `lem:fencestable`): under `C3`, `SV1`, `SV2`, every
  global assertion in `𝒢` is stable under `T(t, fence)`.
- `WeakMemoryTS.read_stable` (Lemma 2, `lem:readstable`): under `C3`, `SV1`, `SV2`, `RW2`, `RW3`,
  every global assertion in `𝒢` is stable under `T(t, a_r)` for all `a_r ∈ Rd`.
-/

public section

namespace Papers.arxiv_2309_01433

universe u v w z s

/-- A generic weak-memory transition system `TS = (Act_ext, Σ, I, T)` built on `Cslib.LTS`,
equipped with view-maximality predicates `vmax`, interference relations `interf`, and local
register valuation projection `regVal`. -/
@[ext]
structure WeakMemoryTS (Tid : Type z) (VarG : Type u) (VarL : Type v) (Val : Type w)
    (State : Type s) where
  /-- The underlying labelled transition system over `(Tid × ExtAct)` labels. -/
  lts : Cslib.LTS State (Tid × ExtAct VarG VarL Val)
  /-- Initial state set `I ⊆ State`. -/
  init : Set State
  /-- View-maximality predicate `vmax(t, a) ⊆ State`. -/
  vmax : Tid → Act VarG VarL Val → Set State
  /-- Interference over-approximation relation `interf(t, a) ⊆ State × State`. -/
  interf : Tid → Act VarG VarL Val → SetRel State State
  /-- Local register valuation of each state. -/
  regVal : State → VarL → Val

namespace WeakMemoryTS

variable {Tid : Type z} {VarG : Type u} {VarL : Type v} {Val : Type w} {State : Type s}
variable (TS : WeakMemoryTS Tid VarG VarL Val State)

/-- Extended transition relation `T(t, e)` as a `SetRel State State`. -/
def transExt (t : Tid) (e : ExtAct VarG VarL Val) : SetRel State State :=
  { p | TS.lts.Tr p.1 (t, e) p.2 }

/-- Shared-memory transition relation `T(t, a)` for `a ∈ Act`. -/
def trans (t : Tid) (a : Act VarG VarL Val) : SetRel State State :=
  TS.transExt t (.mem a)

/-- Transition relation `T(t, A) = ⋃_{a ∈ A} T(t, a)` lifted to a set of actions `A ⊆ Act`. -/
def transSet (t : Tid) (A : Set (Act VarG VarL Val)) : SetRel State State :=
  ⋃ a ∈ A, TS.trans t a

@[simp]
theorem mem_transExt {t : Tid} {e : ExtAct VarG VarL Val} {σ σ' : State} :
    (σ, σ') ∈ TS.transExt t e ↔ TS.lts.Tr σ (t, e) σ' := by
  rfl

@[simp]
theorem mem_trans {t : Tid} {a : Act VarG VarL Val} {σ σ' : State} :
    (σ, σ') ∈ TS.trans t a ↔ TS.lts.Tr σ (t, .mem a) σ' := by
  rfl

/-- Membership characterization for `transSet`. -/
theorem mem_transSet_iff {t : Tid} {A : Set (Act VarG VarL Val)} {σ σ' : State} :
    (σ, σ') ∈ TS.transSet t A ↔ ∃ a ∈ A, (σ, σ') ∈ TS.trans t a := by
  simp [transSet]

/-- Any single action `a ∈ A` induces a subrelation of `T(t, A)`. -/
theorem trans_subset_transSet {t : Tid} {a : Act VarG VarL Val} {A : Set (Act VarG VarL Val)}
    (ha : a ∈ A) :
    TS.trans t a ⊆ TS.transSet t A :=
  Set.subset_biUnion_of_mem ha

/-- `wlp` over a set of actions `T(t, A)` distributes as an intersection over `a ∈ A`. -/
theorem wlp_transSet (t : Tid) (A : Set (Act VarG VarL Val)) (P : Set State) :
    wlp (TS.transSet t A) P = ⋂ a ∈ A, wlp (TS.trans t a) P := by
  ext σ
  simp only [mem_wlp_iff, mem_transSet_iff, Set.mem_iInter]
  exact ⟨fun h a ha σ' htr ↦ h ⟨a, ha, htr⟩, fun h σ' ⟨a, ha, htr⟩ ↦ h a ha htr⟩

/-! ### Definition 1: View-preserving simulation `β` (`def:beta`) -/

/-- A relation `R ⊆ State × State` satisfies the two defining conditions of a view-preserving
simulation (Definition 1, equations `eqn:vps1` and `eqn:vps2`):
1. Semi-commutation: `∀ t a, R ; T(t, a) ⊆ T(t, a) ; R`.
2. View maximality: `∀ t a, vmax(t, a) ⊆ wlp(R, vmax(t, a))`. -/
def IsViewPreservingSim (R : SetRel State State) : Prop :=
  (∀ t a, SetRel.comp R (TS.trans t a) ⊆ SetRel.comp (TS.trans t a) R) ∧
  (∀ t a, TS.vmax t a ⊆ wlp R (TS.vmax t a))

/-- Characterization of `IsViewPreservingSim`. -/
theorem isViewPreservingSim_iff {R : SetRel State State} :
    TS.IsViewPreservingSim R ↔
      (∀ t a, SetRel.comp R (TS.trans t a) ⊆ SetRel.comp (TS.trans t a) R) ∧
      (∀ t a, TS.vmax t a ⊆ wlp R (TS.vmax t a)) :=
  Iff.rfl

/-- **Definition 1 (`def:beta`)**: the view-preserving simulation `β` is the weakest (greatest
under `⊆`) relation `R` satisfying semi-commutation and view-maximality preservation. -/
def beta : SetRel State State :=
  ⋃₀ { R | TS.IsViewPreservingSim R }

/-- `β` itself satisfies both defining conditions of a view-preserving simulation. -/
theorem isViewPreservingSim_beta : TS.IsViewPreservingSim TS.beta := by
  constructor
  · intro t a p hp
    rcases hp with ⟨σ₁, ⟨R, hR, h₁⟩, h₂⟩
    rcases hR.1 t a ⟨σ₁, h₁, h₂⟩ with ⟨σ₂, htr, hR₂⟩
    exact ⟨σ₂, htr, ⟨R, hR, hR₂⟩⟩
  · intro t a σ hσ σ' ⟨R, hR, hR'⟩
    exact hR.2 t a hσ hR'

/-- Every view-preserving simulation `R` is contained in `β`. -/
theorem subset_beta_of_isViewPreservingSim {R : SetRel State State}
    (hR : TS.IsViewPreservingSim R) :
    R ⊆ TS.beta :=
  Set.subset_sUnion_of_mem hR

/-- Semi-commutation property (`eqn:vps1`) for `β`. -/
theorem beta_semi_comm (t : Tid) (a : Act VarG VarL Val) :
    SetRel.comp TS.beta (TS.trans t a) ⊆ SetRel.comp (TS.trans t a) TS.beta :=
  TS.isViewPreservingSim_beta.1 t a

/-- View-maximality preservation (`eqn:vps2`) for `β`. -/
theorem beta_preserves_vmax (t : Tid) (a : Act VarG VarL Val) :
    TS.vmax t a ⊆ wlp TS.beta (TS.vmax t a) :=
  TS.isViewPreservingSim_beta.2 t a

/-- The identity relation is always a view-preserving simulation. -/
theorem isViewPreservingSim_id : TS.IsViewPreservingSim SetRel.id := by
  refine ⟨fun t a ↦ ?_, fun t a ↦ ?_⟩
  · simp [SetRel.id_comp, SetRel.comp_id]
  · rw [wlp_id]

/-- `β` is reflexive (`SetRel.id ⊆ β`). -/
theorem id_subset_beta : SetRel.id ⊆ TS.beta :=
  TS.subset_beta_of_isViewPreservingSim TS.isViewPreservingSim_id

/-- The relational composition of two view-preserving simulations is a view-preserving
simulation. -/
theorem isViewPreservingSim_comp {R₁ R₂ : SetRel State State}
    (h₁ : TS.IsViewPreservingSim R₁) (h₂ : TS.IsViewPreservingSim R₂) :
    TS.IsViewPreservingSim (SetRel.comp R₁ R₂) := by
  constructor
  · intro t a
    calc
      SetRel.comp (SetRel.comp R₁ R₂) (TS.trans t a)
        = SetRel.comp R₁ (SetRel.comp R₂ (TS.trans t a)) := SetRel.comp_assoc R₁ R₂ _
      _ ⊆ SetRel.comp R₁ (SetRel.comp (TS.trans t a) R₂) :=
          SetRel.comp_subset_comp_right (h₂.1 t a)
      _ = SetRel.comp (SetRel.comp R₁ (TS.trans t a)) R₂ := (SetRel.comp_assoc R₁ _ R₂).symm
      _ ⊆ SetRel.comp (SetRel.comp (TS.trans t a) R₁) R₂ :=
          SetRel.comp_subset_comp_left (h₁.1 t a)
      _ = SetRel.comp (TS.trans t a) (SetRel.comp R₁ R₂) := SetRel.comp_assoc _ R₁ R₂
  · intro t a
    rw [← wlp_comp]
    exact (h₁.2 t a).trans (wlp_mono Set.Subset.rfl (h₂.2 t a))

/-- `β` is transitive (`β ; β ⊆ β`). -/
theorem beta_comp_beta_subset : SetRel.comp TS.beta TS.beta ⊆ TS.beta :=
  TS.subset_beta_of_isViewPreservingSim
    (TS.isViewPreservingSim_comp TS.isViewPreservingSim_beta TS.isViewPreservingSim_beta)

/-! ### Definition 2: View-based assertions (`def:assertions`) -/

/-- Impossible value `[x ≉ v]_t := dis(T(t, Rd_{|x}[v]))` (Definition 2). -/
def impossibleVal (x : VarG) (v : Val) (t : Tid) : Set State :=
  dis (TS.transSet t (Act.RdOnVal x v))

/-- Definite value `[x ≡ v]_t := ⋂_{u ≠ v} [x ≉ u]_t` (Definition 2). -/
def definiteVal (x : VarG) (v : Val) (t : Tid) : Set State :=
  ⋂ (u : Val) (_ : u ≠ v), TS.impossibleVal x u t

/-- Maximal view `x_{↑t} := ⋂_{a ∈ Act_{|x}} vmax(t, a)` (Definition 2). -/
def maxView (x : VarG) (t : Tid) : Set State :=
  ⋂ a ∈ Act.ActOn x, TS.vmax t a

/-- Maximal value `[x = v]_t := [x ≡ v]_t ∩ x_{↑t}` (Definition 2). -/
def maxVal (x : VarG) (v : Val) (t : Tid) : Set State :=
  TS.definiteVal x v t ∩ TS.maxView x t

/-- Synced conditional observation `⟨y = u⟩^S [x = v]_t := wlp(T(t, rd^RS(y, ·, u)), [x = v]_t)`
(Definition 2), where `rd^RS(y, ·, u)` ranges over all registers `r ∈ VarL`. -/
def syncCondObs (y : VarG) (u : Val) (x : VarG) (v : Val) (t : Tid) : Set State :=
  wlp (TS.transSet t { a | ∃ r : VarL, a = .rdRS y r u }) (TS.maxVal x v t)

/-- Conditional observation `⟨x = v⟩ [x = v]_t := wlp(T(t, rd(x, ·, v)), [x = v]_t)`
(Definition 2), where `rd(x, ·, v)` ranges over all registers `r ∈ VarL`. -/
def condObs (x : VarG) (v : Val) (t : Tid) : Set State :=
  wlp (TS.transSet t { a | ∃ r : VarL, a = .rd x r v }) (TS.maxVal x v t)

/-- Equation lemma `[x ≉ v]_t = dis(T(t, Rd_{|x}[v]))`. -/
theorem impossibleVal_eq_dis (x : VarG) (v : Val) (t : Tid) :
    TS.impossibleVal x v t = dis (TS.transSet t (Act.RdOnVal x v)) := by
  rfl

/-- Equation lemma `[x ≡ v]_t = ⋂_{u ≠ v} [x ≉ u]_t`. -/
theorem definiteVal_eq_iInter (x : VarG) (v : Val) (t : Tid) :
    TS.definiteVal x v t = ⋂ (u : Val) (_ : u ≠ v), TS.impossibleVal x u t := by
  rfl

/-- Equation lemma `x_{↑t} = ⋂_{a ∈ Act_{|x}} vmax(t, a)`. -/
theorem maxView_eq_iInter (x : VarG) (t : Tid) :
    TS.maxView x t = ⋂ a ∈ Act.ActOn x, TS.vmax t a := by
  rfl

/-- Equation lemma `[x = v]_t = [x ≡ v]_t ∩ x_{↑t}`. -/
theorem maxVal_eq_inter (x : VarG) (v : Val) (t : Tid) :
    TS.maxVal x v t = TS.definiteVal x v t ∩ TS.maxView x t := by
  rfl

/-- Membership characterization for `[x ≉ v]_t`. -/
theorem mem_impossibleVal_iff {x : VarG} {v : Val} {t : Tid} {σ : State} :
    σ ∈ TS.impossibleVal x v t ↔ ∀ a ∈ Act.RdOnVal x v, ∀ ⦃σ'⦄, (σ, σ') ∉ TS.trans t a := by
  rw [impossibleVal_eq_dis, mem_dis_iff]
  simp only [mem_transSet_iff]
  exact ⟨fun h a ha σ' htr ↦ h ⟨a, ha, htr⟩, fun h σ' ⟨a, ha, htr⟩ ↦ h a ha htr⟩

/-- Membership characterization for `[x ≡ v]_t`. -/
theorem mem_definiteVal_iff {x : VarG} {v : Val} {t : Tid} {σ : State} :
    σ ∈ TS.definiteVal x v t ↔ ∀ u ≠ v, σ ∈ TS.impossibleVal x u t := by
  simp [definiteVal]

/-- Membership characterization for `x_{↑t}`. -/
theorem mem_maxView_iff {x : VarG} {t : Tid} {σ : State} :
    σ ∈ TS.maxView x t ↔ ∀ a ∈ Act.ActOn x, σ ∈ TS.vmax t a := by
  simp [maxView]

/-- Membership characterization for `[x = v]_t`. -/
theorem mem_maxVal_iff {x : VarG} {v : Val} {t : Tid} {σ : State} :
    σ ∈ TS.maxVal x v t ↔ σ ∈ TS.definiteVal x v t ∧ σ ∈ TS.maxView x t := by
  rfl

/-- Membership characterization for `⟨y = u⟩^S [x = v]_t`. -/
theorem mem_syncCondObs_iff {y : VarG} {u : Val} {x : VarG} {v : Val} {t : Tid} {σ : State} :
    σ ∈ TS.syncCondObs y u x v t ↔
      ∀ r : VarL, σ ∈ wlp (TS.trans t (.rdRS y r u)) (TS.maxVal x v t) := by
  simp only [syncCondObs, wlp_transSet, Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun h r ↦ h (.rdRS y r u) ⟨r, rfl⟩, fun h a ⟨r, hr⟩ ↦ hr ▸ h r⟩

/-- Membership characterization for `⟨x = v⟩ [x = v]_t`. -/
theorem mem_condObs_iff {x : VarG} {v : Val} {t : Tid} {σ : State} :
    σ ∈ TS.condObs x v t ↔
      ∀ r : VarL, σ ∈ wlp (TS.trans t (.rd x r v)) (TS.maxVal x v t) := by
  simp only [condObs, wlp_transSet, Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun h r ↦ h (.rd x r v) ⟨r, rfl⟩, fun h a ⟨r, hr⟩ ↦ hr ▸ h r⟩

/-- Maximal value implies definite value (`[x = v]_t ⊆ [x ≡ v]_t`). -/
theorem maxVal_subset_definiteVal (x : VarG) (v : Val) (t : Tid) :
    TS.maxVal x v t ⊆ TS.definiteVal x v t :=
  Set.inter_subset_left

/-- Maximal value implies maximal view (`[x = v]_t ⊆ x_{↑t}`). -/
theorem maxVal_subset_maxView (x : VarG) (v : Val) (t : Tid) :
    TS.maxVal x v t ⊆ TS.maxView x t :=
  Set.inter_subset_right

/-- Definite value `[x ≡ v]_t` implies impossibility of any distinct value `u ≠ v`. -/
theorem definiteVal_subset_impossibleVal {x : VarG} {u v : Val} {t : Tid} (hne : u ≠ v) :
    TS.definiteVal x v t ⊆ TS.impossibleVal x u t :=
  fun _ hσ ↦ (TS.mem_definiteVal_iff.mp hσ) u hne

/-- Impossibility `[y ≉ u]_t` vacuously implies synced conditional observation
`⟨y = u⟩^S [x = v]_t`. -/
theorem impossibleVal_subset_syncCondObs (y : VarG) (u : Val) (x : VarG) (v : Val) (t : Tid) :
    TS.impossibleVal y u t ⊆ TS.syncCondObs y u x v t := by
  intro σ hσ
  rw [mem_syncCondObs_iff]
  intro r σ' htr
  exfalso
  exact (TS.mem_impossibleVal_iff.mp hσ) (.rdRS y r u) (Act.rdRS_mem_RdOnVal y r u) htr

/-- Impossibility `[x ≉ v]_t` vacuously implies conditional observation `⟨x = v⟩ [x = v]_t`. -/
theorem impossibleVal_subset_condObs (x : VarG) (v : Val) (t : Tid) :
    TS.impossibleVal x v t ⊆ TS.condObs x v t := by
  intro σ hσ
  rw [mem_condObs_iff]
  intro r σ' htr
  exfalso
  exact (TS.mem_impossibleVal_iff.mp hσ) (.rd x r v) (Act.rd_mem_RdOnVal x r v) htr

/-! ### Definition 3: `β`-stability -/

/-- **Definition 3**: A predicate `P ⊆ State` is `β`-stable iff `P ⊆ wlp(β, P)`. -/
def IsBetaStable (P : Set State) : Prop :=
  P ⊆ wlp TS.beta P

/-- Characterization of `β`-stability. -/
theorem isBetaStable_iff {P : Set State} :
    TS.IsBetaStable P ↔ P ⊆ wlp TS.beta P :=
  Iff.rfl

/-- Eliminate `β`-stability to the `wlp` inclusion `P ⊆ wlp(β, P)`. -/
theorem IsBetaStable.subset_wlp {P : Set State} (h : TS.IsBetaStable P) :
    P ⊆ wlp TS.beta P :=
  h

/-! ### Core axioms (Figure 3, `fig:core-axioms`) -/

/-- **Axiom C1** (Figure 3): `∀ t ∈ Tid, a ∈ Act, I ⊆ vmax(t, a)`. -/
def AxiomC1 : Prop :=
  ∀ t a, TS.init ⊆ TS.vmax t a

/-- Characterization of Axiom **C1**. -/
theorem axiomC1_iff : TS.AxiomC1 ↔ ∀ t a, TS.init ⊆ TS.vmax t a := Iff.rfl

/-- **Axiom C2** (Figure 3): view-maximal thread independence up to `β`. -/
def AxiomC2 : Prop :=
  ∀ σ σ' t t' a, σ ∈ TS.vmax t a → (σ, σ') ∈ TS.trans t a →
    ∃ τ, (σ', τ) ∈ TS.beta ∧ (σ, τ) ∈ SetRel.comp (TS.trans t' a) TS.beta

/-- Characterization of Axiom **C2**. -/
theorem axiomC2_iff :
    TS.AxiomC2 ↔
      ∀ σ σ' t t' a, σ ∈ TS.vmax t a → (σ, σ') ∈ TS.trans t a →
        ∃ τ, (σ', τ) ∈ TS.beta ∧ (σ, τ) ∈ SetRel.comp (TS.trans t' a) TS.beta :=
  Iff.rfl

/-- **Axiom C3** (Figure 3): `∀ t ∈ Tid, a ∈ Act, T(t, a) ⊆ β ; interf(t, a) ; β`. -/
def AxiomC3 : Prop :=
  ∀ t a, TS.trans t a ⊆ SetRel.comp TS.beta (SetRel.comp (TS.interf t a) TS.beta)

/-- Characterization of Axiom **C3**. -/
theorem axiomC3_iff :
    TS.AxiomC3 ↔
      ∀ t a, TS.trans t a ⊆ SetRel.comp TS.beta (SetRel.comp (TS.interf t a) TS.beta) :=
  Iff.rfl

/-- **Axiom C4** (Figure 3): `∀ t ∈ Tid, a, b ∈ Act, vmax(t, a) ⊆ wlp(interf(t, b), vmax(t, a))`. -/
def AxiomC4 : Prop :=
  ∀ t a b, TS.vmax t a ⊆ wlp (TS.interf t b) (TS.vmax t a)

/-- Characterization of Axiom **C4**. -/
theorem axiomC4_iff :
    TS.AxiomC4 ↔ ∀ t a b, TS.vmax t a ⊆ wlp (TS.interf t b) (TS.vmax t a) :=
  Iff.rfl

/-! ### Shared-variable axioms (Figure 4, `fig:sv-axioms`) -/

/-- **Axiom SV1** (Figure 4): interference on a different variable semi-commutes with `T(t, a)`. -/
def AxiomSV1 : Prop :=
  ∀ a b t t', a.var ≠ b.var →
    SetRel.comp (TS.interf t' b) (TS.trans t a) ⊆ SetRel.comp (TS.trans t a) (TS.interf t' b)

/-- Characterization of Axiom **SV1**. -/
theorem axiomSV1_iff :
    TS.AxiomSV1 ↔
      ∀ a b t t', a.var ≠ b.var →
        SetRel.comp (TS.interf t' b) (TS.trans t a) ⊆
          SetRel.comp (TS.trans t a) (TS.interf t' b) :=
  Iff.rfl

/-- **Axiom SV2** (Figure 4): interference on a different variable preserves `vmax(t, a)`. -/
def AxiomSV2 : Prop :=
  ∀ a b t t', a.var ≠ b.var →
    TS.vmax t a ⊆ wlp (TS.interf t' b) (TS.vmax t a)

/-- Characterization of Axiom **SV2**. -/
theorem axiomSV2_iff :
    TS.AxiomSV2 ↔
      ∀ a b t t', a.var ≠ b.var → TS.vmax t a ⊆ wlp (TS.interf t' b) (TS.vmax t a) :=
  Iff.rfl

/-- **Axiom RW1** (Figure 4): writes of a different value semi-commute with reads of `x`. -/
def AxiomRW1 : Prop :=
  ∀ t t' x a_r a_w, a_r ∈ Act.RdOn x → a_w ∈ Act.WrOn x → a_r.rdval ≠ a_w.wrval →
    SetRel.comp (TS.interf t' a_w) (TS.trans t a_r) ⊆
      SetRel.comp (TS.trans t a_r) (TS.interf t' a_w)

/-- Characterization of Axiom **RW1**. -/
theorem axiomRW1_iff :
    TS.AxiomRW1 ↔
      ∀ t t' x a_r a_w, a_r ∈ Act.RdOn x → a_w ∈ Act.WrOn x → a_r.rdval ≠ a_w.wrval →
        SetRel.comp (TS.interf t' a_w) (TS.trans t a_r) ⊆
          SetRel.comp (TS.trans t a_r) (TS.interf t' a_w) :=
  Iff.rfl

/-- **Axiom RW2** (Figure 4): read interference on `var(a)` semi-commutes with `T(t, a)`. -/
def AxiomRW2 : Prop :=
  ∀ a t t' x a_r, a.var = some x → a_r ∈ Act.RdOn x →
    SetRel.comp (TS.interf t' a_r) (TS.trans t a) ⊆ SetRel.comp (TS.trans t a) (TS.interf t' a_r)

/-- Characterization of Axiom **RW2**. -/
theorem axiomRW2_iff :
    TS.AxiomRW2 ↔
      ∀ a t t' x a_r, a.var = some x → a_r ∈ Act.RdOn x →
        SetRel.comp (TS.interf t' a_r) (TS.trans t a) ⊆
          SetRel.comp (TS.trans t a) (TS.interf t' a_r) :=
  Iff.rfl

/-- **Axiom RW3** (Figure 4): read interference on `var(a)` preserves `vmax(t, a)`. -/
def AxiomRW3 : Prop :=
  ∀ a t t' x a_r, a.var = some x → a_r ∈ Act.RdOn x →
    TS.vmax t a ⊆ wlp (TS.interf t' a_r) (TS.vmax t a)

/-- Characterization of Axiom **RW3**. -/
theorem axiomRW3_iff :
    TS.AxiomRW3 ↔
      ∀ a t t' x a_r, a.var = some x → a_r ∈ Act.RdOn x →
        TS.vmax t a ⊆ wlp (TS.interf t' a_r) (TS.vmax t a) :=
  Iff.rfl

/-- **Axiom RW4** (Figure 4): every thread can always read some value of `x`. -/
def AxiomRW4 : Prop :=
  ∀ x t, Set.univ ⊆ SetRel.dom (TS.transSet t (Act.RdOn x))

/-- Characterization of Axiom **RW4**. -/
theorem axiomRW4_iff :
    TS.AxiomRW4 ↔ ∀ x t, Set.univ ⊆ SetRel.dom (TS.transSet t (Act.RdOn x)) :=
  Iff.rfl

/-- **Axiom RW5** (Figure 4): after writing `v` to `x`, the writing thread can read `v` from `x`. -/
def AxiomRW5 : Prop :=
  ∀ x t a_w v, a_w ∈ Act.WrOnVal x v →
    Set.univ ⊆ wlp (TS.trans t a_w) (SetRel.dom (TS.transSet t (Act.RdOnVal x v)))

/-- Characterization of Axiom **RW5**. -/
theorem axiomRW5_iff :
    TS.AxiomRW5 ↔
      ∀ x t a_w v, a_w ∈ Act.WrOnVal x v →
        Set.univ ⊆ wlp (TS.trans t a_w) (SetRel.dom (TS.transSet t (Act.RdOnVal x v))) :=
  Iff.rfl

/-- **Axiom RW6** (Figure 4): a view-maximal thread on `x` observes a definite value for `x`. -/
def AxiomRW6 : Prop :=
  ∀ x t, TS.maxView x t ⊆ ⋃ v : Val, TS.definiteVal x v t

/-- Characterization of Axiom **RW6**. -/
theorem axiomRW6_iff :
    TS.AxiomRW6 ↔ ∀ x t, TS.maxView x t ⊆ ⋃ v : Val, TS.definiteVal x v t :=
  Iff.rfl

/-- **Axiom RW7** (Figure 4): reading a freshly written value that was previously disabled makes
the reading thread view-maximal on `x`. -/
def AxiomRW7 : Prop :=
  ∀ x a_w a_r a t t', a_w ∈ Act.WrOn x → a_r ∈ Act.RdOn x → a ∈ Act.ActOn x →
    a_w.wrval = a_r.rdval → t ≠ t' →
    TS.vmax t a_w ∩ dis (TS.trans t' a_r) ⊆
      wlp (TS.trans t a_w) (wlp (TS.trans t' a_r) (TS.vmax t' a))

/-- Characterization of Axiom **RW7**. -/
theorem axiomRW7_iff :
    TS.AxiomRW7 ↔
      ∀ x a_w a_r a t t', a_w ∈ Act.WrOn x → a_r ∈ Act.RdOn x → a ∈ Act.ActOn x →
        a_w.wrval = a_r.rdval → t ≠ t' →
        TS.vmax t a_w ∩ dis (TS.trans t' a_r) ⊆
          wlp (TS.trans t a_w) (wlp (TS.trans t' a_r) (TS.vmax t' a)) :=
  Iff.rfl

/-! ### Fence and Message-Passing axioms (Section 3.1) -/

/-- **Axiom FNC** (Section 3.1): a fence executed by a thread view-maximal on `a` propagates
view-maximality on `a` to every thread `t'`. -/
def AxiomFNC : Prop :=
  ∀ a t t', TS.vmax t a ⊆ wlp (TS.trans t .fence) (TS.vmax t' a)

/-- Characterization of Axiom **FNC**. -/
theorem axiomFNC_iff :
    TS.AxiomFNC ↔ ∀ a t t', TS.vmax t a ⊆ wlp (TS.trans t .fence) (TS.vmax t' a) :=
  Iff.rfl

/-- **Axiom MP** (Section 3.1): synchronized write-read pairs pass view-maximality on other
variables `b` (`var(b) ≠ var(a_w)`) between distinct threads `t ≠ t'`. -/
def AxiomMP : Prop :=
  ∀ a_w a_r b t t', Act.IsSyncPair a_w a_r → a_w.var = a_r.var →
    a_w.wrval = a_r.rdval → b.var ≠ a_w.var → t ≠ t' →
    TS.vmax t b ∩ wlp (TS.trans t' a_r) (TS.vmax t' b) ⊆
      wlp (TS.trans t a_w) (wlp (TS.trans t' a_r) (TS.vmax t' b))

/-- Characterization of Axiom **MP**. -/
theorem axiomMP_iff :
    TS.AxiomMP ↔
      ∀ a_w a_r b t t', Act.IsSyncPair a_w a_r → a_w.var = a_r.var →
        a_w.wrval = a_r.rdval → b.var ≠ a_w.var → t ≠ t' →
        TS.vmax t b ∩ wlp (TS.trans t' a_r) (TS.vmax t' b) ⊆
          wlp (TS.trans t a_w) (wlp (TS.trans t' a_r) (TS.vmax t' b)) :=
  Iff.rfl

/-! ### Local register semantics laws (Section 2) -/

/-- Memory-model-independent local register semantics (Section 2 & Section 3.2):
- Reads (`rd`, `rdRS`) update only the target register `r` to the read value `v`.
- Writes (`wr`, `wrWS`) do not modify local registers.
- Local assignments (`r := v`) update only `r` to `v` and leave the memory state view-unchanged
  (`T_ext(t, r := v) ⊆ β`). -/
structure HasLocalSemantics [DecidableEq VarL] : Prop where
  /-- Unsynchronized read updates register `r` to `v`. -/
  read_reg : ∀ t x r v σ σ', (σ, σ') ∈ TS.trans t (.rd x r v) →
    TS.regVal σ' = Function.update (TS.regVal σ) r v
  /-- Synchronized read updates register `r` to `v`. -/
  readSync_reg : ∀ t x r v σ σ', (σ, σ') ∈ TS.trans t (.rdRS x r v) →
    TS.regVal σ' = Function.update (TS.regVal σ) r v
  /-- Unsynchronized write leaves all local registers unchanged. -/
  write_reg : ∀ t x v σ σ', (σ, σ') ∈ TS.trans t (.wr x v) →
    TS.regVal σ' = TS.regVal σ
  /-- Synchronized write leaves all local registers unchanged. -/
  writeSync_reg : ∀ t x v σ σ', (σ, σ') ∈ TS.trans t (.wrWS x v) →
    TS.regVal σ' = TS.regVal σ
  /-- Local assignment updates register `r` to `v`. -/
  locAssign_reg : ∀ t r v σ σ', (σ, σ') ∈ TS.transExt t (.locAssign r v) →
    TS.regVal σ' = Function.update (TS.regVal σ) r v
  /-- Local assignment does not disturb memory views (`T_ext(t, r := v) ⊆ β`). -/
  locAssign_sub_beta : ∀ t r v, TS.transExt t (.locAssign r v) ⊆ TS.beta

end WeakMemoryTS

/-! ### Global assertion language `𝒢` and full assertion language `𝒜` (Section 3.1) -/

/-- Positive logical combinations of the six atomic view-based global assertions (`𝒢` in
Section 3.1). -/
inductive GlobalAssertion (Tid : Type z) (VarG : Type u) (Val : Type w) : Type (max z u w) where
  /-- Impossible value `[x ≉ v]_t`. -/
  | impossible (x : VarG) (v : Val) (t : Tid)
  /-- Definite value `[x ≡ v]_t`. -/
  | definite (x : VarG) (v : Val) (t : Tid)
  /-- Maximal view `x_{↑t}`. -/
  | maxView (x : VarG) (t : Tid)
  /-- Maximal value `[x = v]_t`. -/
  | maxVal (x : VarG) (v : Val) (t : Tid)
  /-- Synced conditional observation `⟨y = u⟩^S [x = v]_t`. -/
  | syncCond (y : VarG) (u : Val) (x : VarG) (v : Val) (t : Tid)
  /-- Conditional observation `⟨x = v⟩ [x = v]_t`. -/
  | cond (x : VarG) (v : Val) (t : Tid)
  /-- Logical truth `true` (`Σ`). -/
  | top
  /-- Logical falsity `false` (`∅`). -/
  | bot
  /-- Conjunction `P ∩ Q`. -/
  | and (P Q : GlobalAssertion Tid VarG Val)
  /-- Disjunction `P ∪ Q`. -/
  | or (P Q : GlobalAssertion Tid VarG Val)

/-- Combined assertion language `𝒜` formed from global assertions `𝒢` and local assertions `ℒ`
(Section 3.1). -/
inductive Assertion (Tid : Type z) (VarG : Type u) (VarL : Type v) (Val : Type w) :
    Type (max z u v w) where
  /-- Global assertion `G ∈ 𝒢`. -/
  | global (G : GlobalAssertion Tid VarG Val)
  /-- Local register assertion `L ∈ ℒ`. -/
  | localPred (L : LocalPred VarL Val)
  /-- Logical truth `true` (`Σ`). -/
  | top
  /-- Logical falsity `false` (`∅`). -/
  | bot
  /-- Conjunction `P ∩ Q`. -/
  | and (P Q : Assertion Tid VarG VarL Val)
  /-- Disjunction `P ∪ Q`. -/
  | or (P Q : Assertion Tid VarG VarL Val)

namespace Assertion

variable {Tid : Type z} {VarG : Type u} {VarL : Type v} {Val : Type w}

/-- Set of local registers `reg(P)` occurring in an assertion `P ∈ 𝒜` (Figure 7). -/
def regs [DecidableEq VarL] : Assertion Tid VarG VarL Val → Set VarL
  | global _ => ∅
  | localPred L => L.regs
  | top => ∅
  | bot => ∅
  | and P Q => P.regs ∪ Q.regs
  | or P Q => P.regs ∪ Q.regs

@[simp]
theorem regs_global [DecidableEq VarL] (G : GlobalAssertion Tid VarG Val) :
    (Assertion.global G : Assertion Tid VarG VarL Val).regs = ∅ := by rfl

@[simp]
theorem regs_localPred [DecidableEq VarL] (L : LocalPred VarL Val) :
    (Assertion.localPred L : Assertion Tid VarG VarL Val).regs = L.regs := by rfl

@[simp]
theorem regs_top [DecidableEq VarL] :
    (Assertion.top : Assertion Tid VarG VarL Val).regs = ∅ := by rfl

@[simp]
theorem regs_bot [DecidableEq VarL] :
    (Assertion.bot : Assertion Tid VarG VarL Val).regs = ∅ := by rfl

@[simp]
theorem regs_and [DecidableEq VarL] (P Q : Assertion Tid VarG VarL Val) :
    (Assertion.and P Q).regs = P.regs ∪ Q.regs := by rfl

@[simp]
theorem regs_or [DecidableEq VarL] (P Q : Assertion Tid VarG VarL Val) :
    (Assertion.or P Q).regs = P.regs ∪ Q.regs := by rfl

end Assertion

namespace WeakMemoryTS

variable {Tid : Type z} {VarG : Type u} {VarL : Type v} {Val : Type w} {State : Type s}
variable (TS : WeakMemoryTS Tid VarG VarL Val State)

/-- Semantic interpretation of a global assertion `G ∈ 𝒢` as a set of states `⊆ State`. -/
def evalGlobal : GlobalAssertion Tid VarG Val → Set State
  | .impossible x v t => TS.impossibleVal x v t
  | .definite x v t => TS.definiteVal x v t
  | .maxView x t => TS.maxView x t
  | .maxVal x v t => TS.maxVal x v t
  | .syncCond y u x v t => TS.syncCondObs y u x v t
  | .cond x v t => TS.condObs x v t
  | .top => Set.univ
  | .bot => ∅
  | .and P Q => evalGlobal P ∩ evalGlobal Q
  | .or P Q => evalGlobal P ∪ evalGlobal Q

/-- Semantic interpretation of a local assertion `L ∈ ℒ` as a set of states `⊆ State`. -/
def evalLocal (L : LocalPred VarL Val) : Set State :=
  { σ | TS.regVal σ ∈ L }

/-- Semantic interpretation of an assertion `P ∈ 𝒜` as a set of states `⊆ State`. -/
def evalAssertion : Assertion Tid VarG VarL Val → Set State
  | .global G => TS.evalGlobal G
  | .localPred L => TS.evalLocal L
  | .top => Set.univ
  | .bot => ∅
  | .and P Q => evalAssertion P ∩ evalAssertion Q
  | .or P Q => evalAssertion P ∪ evalAssertion Q

@[simp]
theorem evalGlobal_impossible (x : VarG) (v : Val) (t : Tid) :
    TS.evalGlobal (.impossible x v t) = TS.impossibleVal x v t := by rfl

@[simp]
theorem evalGlobal_definite (x : VarG) (v : Val) (t : Tid) :
    TS.evalGlobal (.definite x v t) = TS.definiteVal x v t := by rfl

@[simp]
theorem evalGlobal_maxView (x : VarG) (t : Tid) :
    TS.evalGlobal (.maxView x t) = TS.maxView x t := by rfl

@[simp]
theorem evalGlobal_maxVal (x : VarG) (v : Val) (t : Tid) :
    TS.evalGlobal (.maxVal x v t) = TS.maxVal x v t := by rfl

@[simp]
theorem evalGlobal_syncCond (y : VarG) (u : Val) (x : VarG) (v : Val) (t : Tid) :
    TS.evalGlobal (.syncCond y u x v t) = TS.syncCondObs y u x v t := by rfl

@[simp]
theorem evalGlobal_cond (x : VarG) (v : Val) (t : Tid) :
    TS.evalGlobal (.cond x v t) = TS.condObs x v t := by rfl

@[simp]
theorem evalGlobal_top : TS.evalGlobal .top = Set.univ := by rfl

@[simp]
theorem evalGlobal_bot : TS.evalGlobal .bot = ∅ := by rfl

@[simp]
theorem evalGlobal_and (P Q : GlobalAssertion Tid VarG Val) :
    TS.evalGlobal (.and P Q) = TS.evalGlobal P ∩ TS.evalGlobal Q := by rfl

@[simp]
theorem evalGlobal_or (P Q : GlobalAssertion Tid VarG Val) :
    TS.evalGlobal (.or P Q) = TS.evalGlobal P ∪ TS.evalGlobal Q := by rfl

@[simp]
theorem mem_evalLocal {L : LocalPred VarL Val} {σ : State} :
    σ ∈ TS.evalLocal L ↔ TS.regVal σ ∈ L := by rfl

@[simp]
theorem evalAssertion_global (G : GlobalAssertion Tid VarG Val) :
    TS.evalAssertion (.global G) = TS.evalGlobal G := by rfl

@[simp]
theorem evalAssertion_localPred (L : LocalPred VarL Val) :
    TS.evalAssertion (.localPred L) = TS.evalLocal L := by rfl

@[simp]
theorem evalAssertion_top : TS.evalAssertion .top = Set.univ := by rfl

@[simp]
theorem evalAssertion_bot : TS.evalAssertion .bot = ∅ := by rfl

@[simp]
theorem evalAssertion_and (P Q : Assertion Tid VarG VarL Val) :
    TS.evalAssertion (.and P Q) = TS.evalAssertion P ∩ TS.evalAssertion Q := by rfl

@[simp]
theorem evalAssertion_or (P Q : Assertion Tid VarG VarL Val) :
    TS.evalAssertion (.or P Q) = TS.evalAssertion P ∪ TS.evalAssertion Q := by rfl

/-! ### Stability meta-theorem, `β`-stability, Lemma 1, and Lemma 2 -/

/-- General stability lemma: if a relation `R` semi-commutes with every shared-variable transition
`T(t', a)` (`a.var ≠ none`) and preserves `vmax(t', a)`, then `R` preserves every global assertion
`P ∈ 𝒢`. -/
theorem evalGlobal_subset_wlp_of_comm_vmax {R : SetRel State State}
    (hcomm : ∀ t' a, a.var ≠ none →
      SetRel.comp R (TS.trans t' a) ⊆ SetRel.comp (TS.trans t' a) R)
    (hvmax : ∀ t' a, a.var ≠ none → TS.vmax t' a ⊆ wlp R (TS.vmax t' a))
    (P : GlobalAssertion Tid VarG Val) :
    TS.evalGlobal P ⊆ wlp R (TS.evalGlobal P) := by
  have wlp_step : ∀ {t' a} {Q : Set State}, a.var ≠ none → Q ⊆ wlp R Q →
      wlp (TS.trans t' a) Q ⊆ wlp R (wlp (TS.trans t' a) Q) := by
    intro t' a Q hvar hQ
    calc
      wlp (TS.trans t' a) Q
        ⊆ wlp (TS.trans t' a) (wlp R Q) := wlp_mono Set.Subset.rfl hQ
      _ = wlp (SetRel.comp (TS.trans t' a) R) Q := wlp_comp _ _ _
      _ ⊆ wlp (SetRel.comp R (TS.trans t' a)) Q := wlp_mono (hcomm t' a hvar) Set.Subset.rfl
      _ = wlp R (wlp (TS.trans t' a) Q) := (wlp_comp _ _ _).symm
  have imp_stable : ∀ x v t', TS.impossibleVal x v t' ⊆ wlp R (TS.impossibleVal x v t') := by
    intro x v t'
    simp only [impossibleVal, dis_eq_wlp_empty, wlp_transSet]
    rw [← wlp_iInter]
    refine Set.iInter_mono fun a ↦ ?_
    rw [← wlp_iInter]
    refine Set.iInter_mono fun ha ↦ ?_
    have hvar : a.var ≠ none := by
      have hv := (Act.mem_RdOnVal_iff.mp ha).2.2
      simp [hv]
    exact wlp_step hvar (Set.empty_subset _)
  have def_stable : ∀ x v t', TS.definiteVal x v t' ⊆ wlp R (TS.definiteVal x v t') := by
    intro x v t'
    simp only [definiteVal]
    rw [← wlp_iInter]
    refine Set.iInter_mono fun u ↦ ?_
    rw [← wlp_iInter]
    refine Set.iInter_mono fun _ ↦ imp_stable x u t'
  have mv_stable : ∀ x t', TS.maxView x t' ⊆ wlp R (TS.maxView x t') := by
    intro x t'
    simp only [maxView]
    rw [← wlp_iInter]
    refine Set.iInter_mono fun a ↦ ?_
    rw [← wlp_iInter]
    refine Set.iInter_mono fun ha ↦ hvmax t' a (by simp [Act.mem_ActOn.mp ha])
  have mval_stable : ∀ x v t', TS.maxVal x v t' ⊆ wlp R (TS.maxVal x v t') := by
    intro x v t'
    rw [maxVal, ← wlp_inter]
    exact Set.inter_subset_inter (def_stable x v t') (mv_stable x t')
  induction P with
  | impossible x v t' => exact imp_stable x v t'
  | definite x v t' => exact def_stable x v t'
  | maxView x t' => exact mv_stable x t'
  | maxVal x v t' => exact mval_stable x v t'
  | syncCond y u x v t' =>
      simp only [evalGlobal, syncCondObs, wlp_transSet]
      rw [← wlp_iInter]
      refine Set.iInter_mono fun a ↦ ?_
      rw [← wlp_iInter]
      refine Set.iInter_mono fun ha ↦ ?_
      rcases ha with ⟨r, rfl⟩
      exact wlp_step (by simp) (mval_stable x v t')
  | cond x v t' =>
      simp only [evalGlobal, condObs, wlp_transSet]
      rw [← wlp_iInter]
      refine Set.iInter_mono fun a ↦ ?_
      rw [← wlp_iInter]
      refine Set.iInter_mono fun ha ↦ ?_
      rcases ha with ⟨r, rfl⟩
      exact wlp_step (by simp) (mval_stable x v t')
  | top =>
      rw [evalGlobal_top, ← wlp_univ R]
  | bot => exact Set.empty_subset _
  | and P Q ihP ihQ =>
      simp only [evalGlobal]
      rw [← wlp_inter]
      exact Set.inter_subset_inter ihP ihQ
  | or P Q ihP ihQ =>
      simp only [evalGlobal]
      exact (Set.union_subset_union ihP ihQ).trans (wlp_union_subset R _ _)

/-- Every global assertion `P ∈ 𝒢` is `β`-stable (Section 3.1). -/
theorem evalGlobal_isBetaStable (P : GlobalAssertion Tid VarG Val) :
    TS.IsBetaStable (TS.evalGlobal P) :=
  TS.evalGlobal_subset_wlp_of_comm_vmax
    (fun t' a _ ↦ TS.beta_semi_comm t' a)
    (fun t' a _ ↦ TS.beta_preserves_vmax t' a)
    P

/-- Lifting stability from `interf(t, a)` to `T(t, a)` via `β`-stability and **C3**. -/
theorem subset_wlp_trans_of_interf {P : Set State} {t : Tid} {a : Act VarG VarL Val}
    (hC3 : TS.AxiomC3) (hbeta : TS.IsBetaStable P) (hinterf : P ⊆ wlp (TS.interf t a) P) :
    P ⊆ wlp (TS.trans t a) P := by
  calc
    P ⊆ wlp TS.beta P := hbeta
    _ ⊆ wlp TS.beta (wlp (TS.interf t a) P) := wlp_mono Set.Subset.rfl hinterf
    _ ⊆ wlp TS.beta (wlp (TS.interf t a) (wlp TS.beta P)) :=
        wlp_mono Set.Subset.rfl (wlp_mono Set.Subset.rfl hbeta)
    _ = wlp (SetRel.comp TS.beta (SetRel.comp (TS.interf t a) TS.beta)) P := by
        rw [wlp_comp, wlp_comp, SetRel.comp_assoc]
    _ ⊆ wlp (TS.trans t a) P := wlp_mono (hC3 t a) Set.Subset.rfl

/-- **Lemma 1 (`lem:fencestable`)**: Assume axioms **C3**, **SV1**, and **SV2** hold. Then for
every global assertion `P ∈ 𝒢` and every thread `t`, `P ⊆ wlp(T(t, fence), P)`. -/
theorem fence_stable (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (P : GlobalAssertion Tid VarG Val) (t : Tid) :
    TS.evalGlobal P ⊆ wlp (TS.trans t .fence) (TS.evalGlobal P) := by
  refine TS.subset_wlp_trans_of_interf hC3 (TS.evalGlobal_isBetaStable P) ?_
  exact TS.evalGlobal_subset_wlp_of_comm_vmax
    (fun t' a ha ↦ hSV1 a .fence t' t (by simpa using ha))
    (fun t' a ha ↦ hSV2 a .fence t' t (by simpa using ha))
    P

/-- **Lemma 2 (`lem:readstable`)**: Assume axioms **C3**, **SV1**, **SV2**, **RW2**, and **RW3**
hold. Then for every global assertion `P ∈ 𝒢`, thread `t`, and read action `a_r ∈ Rd`,
`P ⊆ wlp(T(t, a_r), P)`. -/
theorem read_stable (hC3 : TS.AxiomC3) (hSV1 : TS.AxiomSV1) (hSV2 : TS.AxiomSV2)
    (hRW2 : TS.AxiomRW2) (hRW3 : TS.AxiomRW3)
    (P : GlobalAssertion Tid VarG Val) (t : Tid) {a_r : Act VarG VarL Val} (hr : a_r ∈ Act.Rd) :
    TS.evalGlobal P ⊆ wlp (TS.trans t a_r) (TS.evalGlobal P) := by
  refine TS.subset_wlp_trans_of_interf hC3 (TS.evalGlobal_isBetaStable P) ?_
  refine TS.evalGlobal_subset_wlp_of_comm_vmax ?_ ?_ P
  · intro t' a ha
    by_cases hvar : a.var = a_r.var
    · cases hx : a.var with
      | none => exact absurd hx ha
      | some x =>
          have hxr : a_r ∈ Act.RdOn x := Act.mem_RdOn_iff.mpr ⟨hr, hvar.symm.trans hx⟩
          exact hRW2 a t' t x a_r hx hxr
    · exact hSV1 a a_r t' t hvar
  · intro t' a ha
    by_cases hvar : a.var = a_r.var
    · cases hx : a.var with
      | none => exact absurd hx ha
      | some x =>
          have hxr : a_r ∈ Act.RdOn x := Act.mem_RdOn_iff.mpr ⟨hr, hvar.symm.trans hx⟩
          exact hRW3 a t' t x a_r hx hxr
    · exact hSV2 a a_r t' t hvar

/-- Key view-transfer lemma from **C2**: if thread `t` holds `[x = v]_t` and thread `t'` is
view-maximal on `x` (`x_{↑t'}`), then thread `t'` also holds `[x = v]_{t'}`.
Used in the proofs of `Fence3`, `ConWrite1`, and `ConWrite2`. -/
theorem maxVal_inter_maxView_subset (hC2 : TS.AxiomC2) (x : VarG) (v : Val) (t t' : Tid) :
    TS.maxVal x v t ∩ TS.maxView x t' ⊆ TS.maxVal x v t' := by
  rintro σ ⟨⟨hdef, _⟩, hmv'⟩
  refine ⟨?_, hmv'⟩
  rw [mem_definiteVal_iff]
  intro u hu
  rw [mem_impossibleVal_iff]
  intro a ha σ' htr
  have hact : a ∈ Act.ActOn x := Act.mem_ActOn.mpr (Act.mem_RdOnVal_iff.mp ha).2.2
  have hvmax' : σ ∈ TS.vmax t' a := (TS.mem_maxView_iff.mp hmv') a hact
  obtain ⟨τ, _, σ'', htr_t, _⟩ := hC2 σ σ' t' t a hvmax' htr
  exact (TS.mem_impossibleVal_iff.mp ((TS.mem_definiteVal_iff.mp hdef) u hu)) a ha htr_t

end WeakMemoryTS

end Papers.arxiv_2309_01433
