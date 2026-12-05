module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meilin Jiang, Seonjoo Lee, James O'Malley,
   Yaakov Stern, Zhigang Li, "A Novel Causal Mediation Analysis Approach for Zero-Inflated
   Mediators", arXiv:2301.10064 (v1), https://arxiv.org/abs/2301.10064. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Conditional
public import PaperLib.Combinatorics.Digraph.Acyclic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Causal Mediation Framework for Zero-Inflated Mediators

Formalizes the potential-outcomes mediation framework of Jiang, Lee, O'Malley, Stern, and Li
(`arXiv:2301.10064 (v1)`, Sections 3.1, 3.2, 3.8, Figure 2) under standard Lean axioms:
1. Causal DAG (Figure 2, `\label{fig_MediatPath}`), acyclicity, and exact enumeration of the
   `4` directed paths from `exposure` to `outcome` (`1` direct, `2` for `NIE₁`, `1` for `NIE₂`).
2. Mediator indicator `mediatorPos` (`1_{(m > 0)}`) and linear predictor `outcomeLinearPredictor`.
3. Effects `TE`, `NIE`, `NDE`, `CDE`, `NIE₁`, `NIE₂`, decompositions, and eq. (5) `CDE`.
4. `SequentialIgnorability` (eqs. (21)–(24)) `↔ MediatorIgnorability` and Steen et al. (a)–(b).
5. Nontrivial Gaussian product witness with `SequentialIgnorability` and nonzero effects.
-/

public section

namespace Papers.arxiv_2301_10064

open MeasureTheory ProbabilityTheory

/-! ### 1. Causal Mediation DAG (Figure 2) -/

/-- Causal variables in Figure 2: exposure `X`, mediator `M`, indicator `1_{(M > 0)}`, and `Y`. -/
inductive CausalNode : Type
  | exposure | mediator | indicator | outcome
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on the four causal nodes of Figure 2. -/
instance instFintypeCausalNode : Fintype CausalNode where
  elems := {.exposure, .mediator, .indicator, .outcome}
  complete x := by cases x <;> simp

/-- `CausalNode` has cardinality `4`. -/
theorem card_causalNode : Fintype.card CausalNode = 4 := by decide

/-- Directed acyclic graph of Figure 2 (`\label{fig_MediatPath}`). -/
def mediationDigraph : Digraph CausalNode where
  Adj u v := (u = .exposure ∧ v = .mediator) ∨ (u = .exposure ∧ v = .indicator) ∨
    (u = .mediator ∧ v = .indicator) ∨ (u = .mediator ∧ v = .outcome) ∨
    (u = .indicator ∧ v = .outcome) ∨ (u = .exposure ∧ v = .outcome)

/-- Definitional unfolding of `mediationDigraph`. -/
theorem mediationDigraph_def : mediationDigraph =
    ⟨fun u v ↦ (u = .exposure ∧ v = .mediator) ∨ (u = .exposure ∧ v = .indicator) ∨
      (u = .mediator ∧ v = .indicator) ∨ (u = .mediator ∧ v = .outcome) ∨
      (u = .indicator ∧ v = .outcome) ∨ (u = .exposure ∧ v = .outcome)⟩ := by rfl

/-- Adjacency characterization for `mediationDigraph`. -/
@[simp] theorem mediationDigraph_adj (u v : CausalNode) : mediationDigraph.Adj u v ↔
    (u = .exposure ∧ v = .mediator) ∨ (u = .exposure ∧ v = .indicator) ∨
    (u = .mediator ∧ v = .indicator) ∨ (u = .mediator ∧ v = .outcome) ∨
    (u = .indicator ∧ v = .outcome) ∨ (u = .exposure ∧ v = .outcome) := by rfl

/-- The causal mediation digraph of Figure 2 is directed acyclic. -/
theorem mediationDigraph_isAcyclic : mediationDigraph.IsAcyclic := by
  let rank : CausalNode ≃ Fin 4 :=
    { toFun := fun | .exposure => 0 | .mediator => 1 | .indicator => 2 | .outcome => 3
      invFun := fun | ⟨0, _⟩ => .exposure | ⟨1, _⟩ => .mediator
                    | ⟨2, _⟩ => .indicator | ⟨3, _⟩ => .outcome
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine Digraph.isAcyclic_iff_exists_equiv_fin.mpr
    ⟨rank.trans (Fin.castOrderIso card_causalNode).toEquiv, fun u v h ↦ ?_⟩
  change (rank u).1 < (rank v).1; simp only [mediationDigraph_adj] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

/-- Every directed walk in `mediationDigraph` is a simple directed path. -/
theorem causalPath_isPath {u v : CausalNode}
    (p : TauCeti.ArrowWalk mediationDigraph.AdjHom u v) : p.IsPath :=
  mediationDigraph_isAcyclic.isPath_arrowWalk p

private def edge (u v : CausalNode) (h : mediationDigraph.Adj u v := by simp) :
    mediationDigraph.AdjHom u v := ⟨h⟩

/-- Direct causal pathway `X → Y`. -/
def directCausalPath : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome :=
  (TauCeti.ArrowWalk.nil CausalNode.exposure).cons (edge .exposure .outcome)

/-- Indirect causal pathway `X → M → Y` through `mediator` only. -/
def mediatorOutcomePath : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome :=
  ((TauCeti.ArrowWalk.nil CausalNode.exposure).cons (edge .exposure .mediator)).cons
    (edge .mediator .outcome)

/-- Indirect causal pathway `X → M → 1_{(M > 0)} → Y` through `mediator` and `indicator`. -/
def mediatorIndicatorOutcomePath :
    TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome :=
  (((TauCeti.ArrowWalk.nil CausalNode.exposure).cons (edge .exposure .mediator)).cons
    (edge .mediator .indicator)).cons (edge .indicator .outcome)

/-- Indirect causal pathway `X → 1_{(M > 0)} → Y` through `indicator` only. -/
def indicatorOutcomePath : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome :=
  ((TauCeti.ArrowWalk.nil CausalNode.exposure).cons (edge .exposure .indicator)).cons
    (edge .indicator .outcome)

/-- Vertex list of `directCausalPath`. -/
@[simp] theorem directCausalPath_vertices :
    directCausalPath.vertices = [.exposure, .outcome] := by rfl

/-- Vertex list of `mediatorOutcomePath`. -/
@[simp] theorem mediatorOutcomePath_vertices :
    mediatorOutcomePath.vertices = [.exposure, .mediator, .outcome] := by rfl

/-- Vertex list of `mediatorIndicatorOutcomePath`. -/
@[simp] theorem mediatorIndicatorOutcomePath_vertices :
    mediatorIndicatorOutcomePath.vertices =
      [.exposure, .mediator, .indicator, .outcome] := by rfl

/-- Vertex list of `indicatorOutcomePath`. -/
@[simp] theorem indicatorOutcomePath_vertices :
    indicatorOutcomePath.vertices = [.exposure, .indicator, .outcome] := by rfl

/-- Length of `directCausalPath`. -/
@[simp] theorem directCausalPath_length : directCausalPath.length = 1 := by rfl

/-- Length of `mediatorOutcomePath`. -/
@[simp] theorem mediatorOutcomePath_length : mediatorOutcomePath.length = 2 := by rfl

/-- Length of `mediatorIndicatorOutcomePath`. -/
@[simp] theorem mediatorIndicatorOutcomePath_length :
    mediatorIndicatorOutcomePath.length = 3 := by rfl

/-- Length of `indicatorOutcomePath`. -/
@[simp] theorem indicatorOutcomePath_length : indicatorOutcomePath.length = 2 := by rfl

private lemma walk_exposure_exposure_eq_nil
    (p : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .exposure) :
    p = TauCeti.ArrowWalk.nil CausalNode.exposure := by
  cases p with | nil => rfl | @cons u _ _ e => have h := e.down; cases u <;> simp at h

private lemma walk_exposure_mediator_eq
    (p : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .mediator) :
    p = (TauCeti.ArrowWalk.nil CausalNode.exposure).cons (edge .exposure .mediator) := by
  cases p with | @cons u _ q e =>
    have h := e.down; cases u with
    | exposure => rcases e with ⟨_⟩; rw [walk_exposure_exposure_eq_nil q]
    | _ => simp at h

private lemma walk_exposure_indicator_eq_or
    (p : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .indicator) :
    p = (TauCeti.ArrowWalk.nil CausalNode.exposure).cons (edge .exposure .indicator) ∨
      p = ((TauCeti.ArrowWalk.nil CausalNode.exposure).cons (edge .exposure .mediator)).cons
        (edge .mediator .indicator) := by
  cases p with | @cons u _ q e =>
    have h := e.down; cases u with
    | exposure => left; rcases e with ⟨_⟩; rw [walk_exposure_exposure_eq_nil q]
    | mediator => right; rcases e with ⟨_⟩; rw [walk_exposure_mediator_eq q]
    | _ => simp at h

/-- Exact classification of all directed paths from `exposure` to `outcome` in Figure 2. -/
theorem causalPath_exposure_outcome_eq_or
    (p : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome) :
    p = directCausalPath ∨ p = mediatorOutcomePath ∨
      p = mediatorIndicatorOutcomePath ∨ p = indicatorOutcomePath := by
  cases p with | @cons u _ q e =>
    have h := e.down; cases u with
    | exposure => left; rcases e with ⟨_⟩; rw [walk_exposure_exposure_eq_nil q]; rfl
    | mediator => right; left; rcases e with ⟨_⟩; rw [walk_exposure_mediator_eq q]; rfl
    | indicator =>
      rcases e with ⟨_⟩
      rcases walk_exposure_indicator_eq_or q with rfl | rfl
      · right; right; right; rfl
      · right; right; left; rfl
    | outcome => simp at h

private lemma causalPath_ne_of_vertices
    {p q : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome}
    (h : p.vertices ≠ q.vertices) : p ≠ q :=
  fun hpq ↦ h (congrArg TauCeti.ArrowWalk.vertices hpq)

/-- Bijection between directed paths from `exposure` to `outcome` in Figure 2 and `Fin 4`. -/
def exposureOutcomePathEquivFin :
    TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome ≃ Fin 4 where
  toFun p := match p.vertices with
    | [.exposure, .outcome] => 0 | [.exposure, .mediator, .outcome] => 1
    | [.exposure, .mediator, .indicator, .outcome] => 2 | _ => 3
  invFun := ![directCausalPath, mediatorOutcomePath,
    mediatorIndicatorOutcomePath, indicatorOutcomePath]
  left_inv p := by rcases causalPath_exposure_outcome_eq_or p with rfl | rfl | rfl | rfl <;> simp
  right_inv k := by fin_cases k <;> simp

/-- Explicit `Fintype` instance on directed walks from `exposure` to `outcome`. -/
instance instFintypeExposureOutcomeArrowWalk :
    Fintype (TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome) :=
  Fintype.ofEquiv (Fin 4) exposureOutcomePathEquivFin.symm

/-- There are exactly 4 directed paths from `exposure` to `outcome` in Figure 2. -/
theorem card_causalPath_exposure_outcome :
    Fintype.card (TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome) = 4 := by
  rw [Fintype.card_congr exposureOutcomePathEquivFin, Fintype.card_fin]

/-- Characterization of indirect causal paths (`2 ≤ p.length`). -/
theorem indirectCausalPath_iff
    (p : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome) : 2 ≤ p.length ↔
      p = mediatorOutcomePath ∨ p = mediatorIndicatorOutcomePath ∨ p = indicatorOutcomePath := by
  rcases causalPath_exposure_outcome_eq_or p with rfl | rfl | rfl | rfl <;>
    simp [causalPath_ne_of_vertices]

/-- A directed path from `exposure` to `outcome` has length `≥ 2` iff it is not direct. -/
theorem indirectCausalPath_iff_ne_direct
    (p : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome) :
    2 ≤ p.length ↔ p ≠ directCausalPath := by
  rcases causalPath_exposure_outcome_eq_or p with rfl | rfl | rfl | rfl <;>
    simp [causalPath_ne_of_vertices]

/-- There are exactly 3 indirect directed paths from `exposure` to `outcome`. -/
theorem card_indirectCausalPath : Fintype.card
    {p : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome // 2 ≤ p.length} = 3 := by
  let e : {p : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome // 2 ≤ p.length} ≃
      Fin 3 :=
    { toFun := fun p ↦ match p.1.vertices with
        | [_, .mediator, .outcome] => 0 | [_, .mediator, .indicator, _] => 1 | _ => 2
      invFun := ![⟨mediatorOutcomePath, by simp⟩, ⟨mediatorIndicatorOutcomePath, by simp⟩,
        ⟨indicatorOutcomePath, by simp⟩]
      left_inv := fun ⟨p, hp⟩ ↦ by
        rcases (indirectCausalPath_iff p).mp hp with rfl | rfl | rfl <;> simp
      right_inv := fun k ↦ by fin_cases k <;> simp }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Characterization of the 2 indirect paths through `mediator` (`NIE₁` pathways). -/
theorem indirectCausalPath_through_mediator_iff
    (p : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome) :
    CausalNode.mediator ∈ p.vertices ↔
      p = mediatorOutcomePath ∨ p = mediatorIndicatorOutcomePath := by
  rcases causalPath_exposure_outcome_eq_or p with rfl | rfl | rfl | rfl <;>
    simp [causalPath_ne_of_vertices]

/-- Characterization of the 1 indirect path through `indicator` only (`NIE₂` pathway). -/
theorem indirectCausalPath_indicator_only_iff
    (p : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome) :
    (CausalNode.indicator ∈ p.vertices ∧ CausalNode.mediator ∉ p.vertices) ↔
      p = indicatorOutcomePath := by
  rcases causalPath_exposure_outcome_eq_or p with rfl | rfl | rfl | rfl <;>
    simp [causalPath_ne_of_vertices]

/-- Exact counts: 2 paths via `mediator` (`NIE₁`) and 1 via `indicator` only (`NIE₂`). -/
theorem card_indirectCausalPath_through_mediator_and_indicator_only :
    Fintype.card {p : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome //
        CausalNode.mediator ∈ p.vertices} = 2 ∧
      Fintype.card {p : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome //
        CausalNode.indicator ∈ p.vertices ∧ CausalNode.mediator ∉ p.vertices} = 1 := by
  refine ⟨?_, Fintype.card_eq_one_iff.mpr ⟨⟨indicatorOutcomePath, by simp⟩, fun ⟨p, hp⟩ ↦
    Subtype.ext ((indirectCausalPath_indicator_only_iff p).mp hp)⟩⟩
  let e : {p : TauCeti.ArrowWalk mediationDigraph.AdjHom .exposure .outcome //
      CausalNode.mediator ∈ p.vertices} ≃ Fin 2 :=
    { toFun := fun p ↦ if p.1.vertices.length = 3 then 0 else 1
      invFun := ![⟨mediatorOutcomePath, by simp⟩, ⟨mediatorIndicatorOutcomePath, by simp⟩]
      left_inv := fun ⟨p, hp⟩ ↦ by
        rcases (indirectCausalPath_through_mediator_iff p).mp hp with rfl | rfl <;> simp
      right_inv := fun k ↦ by fin_cases k <;> simp }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-! ### 2. Indicator and Outcome Linear Predictor (Section 3, Section 3.2 eq. (5)) -/

/-- Binary mediator indicator `1_{(m > 0)}`. -/
noncomputable def mediatorPos (m : ℝ) : ℝ := if 0 < m then 1 else 0

/-- Definitional unfolding of `mediatorPos`. -/
theorem mediatorPos_def : mediatorPos = fun m ↦ if 0 < m then (1 : ℝ) else 0 := by rfl

/-- Evaluation of `mediatorPos` on positive reals. -/
@[simp] theorem mediatorPos_of_pos {m : ℝ} (hm : 0 < m) : mediatorPos m = 1 := by
  simp [mediatorPos, hm]

/-- Evaluation of `mediatorPos` on nonpositive reals. -/
@[simp] theorem mediatorPos_of_nonpos {m : ℝ} (hm : m ≤ 0) : mediatorPos m = 0 := by
  simp [mediatorPos, not_lt_of_ge hm]

/-- Indicator-function representation of `mediatorPos`. -/
theorem mediatorPos_eq_indicator :
    mediatorPos = Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  ext m; simp [mediatorPos_def, Set.indicator_apply, Set.mem_Ioi]

/-- `mediatorPos` is Borel measurable. -/
theorem measurable_mediatorPos : Measurable mediatorPos := by
  rw [mediatorPos_eq_indicator]; exact measurable_const.indicator measurableSet_Ioi

/-- `mediatorPos` is everywhere nonnegative. -/
theorem mediatorPos_nonneg (m : ℝ) : 0 ≤ mediatorPos m := by
  by_cases hm : 0 < m <;> simp [hm, le_of_not_gt]

/-- `mediatorPos` is bounded above by `1`. -/
theorem mediatorPos_le_one (m : ℝ) : mediatorPos m ≤ 1 := by
  by_cases hm : 0 < m <;> simp [hm, le_of_not_gt]

/-- `mediatorPos` is monotone on `ℝ`. -/
theorem mediatorPos_mono : Monotone mediatorPos := fun a b hab ↦ by
  by_cases ha : 0 < a
  · simp [ha, lt_of_lt_of_le ha hab]
  · simp [le_of_not_gt ha, mediatorPos_nonneg]

/-- Linear regression predictor of `Y_{x, m, d}` with exposure–mediator interactions. -/
def outcomeLinearPredictor (β₀ β₁ β₂ β₃ β₄ β₅ x m d : ℝ) : ℝ :=
  β₀ + β₁ * m + β₂ * d + β₃ * x + β₄ * x * d + β₅ * x * m

/-- Definitional unfolding of `outcomeLinearPredictor`. -/
theorem outcomeLinearPredictor_def : outcomeLinearPredictor = fun β₀ β₁ β₂ β₃ β₄ β₅ x m d ↦
    β₀ + β₁ * m + β₂ * d + β₃ * x + β₄ * x * d + β₅ * x * m := by rfl

/-- Pointwise evaluation of `outcomeLinearPredictor`. -/
@[simp] theorem outcomeLinearPredictor_apply (β₀ β₁ β₂ β₃ β₄ β₅ x m d : ℝ) :
    outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d =
      β₀ + β₁ * m + β₂ * d + β₃ * x + β₄ * x * d + β₅ * x * m := by rfl

/-! ### 3. Mediation Effects and Decompositions (Section 3.1, eqs. (1)–(4)) -/

section MediationEffects
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Total causal effect `TE` for exposure change from `x₁` to `x₂`. -/
noncomputable def totalEffect (P : Measure Ω) (Y : ℝ → ℝ → ℝ → Ω → ℝ) (M : ℝ → Ω → ℝ)
    (x₁ x₂ : ℝ) : ℝ :=
  ∫ ω, (Y x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω - Y x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) ∂P

/-- Natural indirect effect `NIE` for exposure change from `x₁` to `x₂`. -/
noncomputable def naturalIndirectEffect (P : Measure Ω) (Y : ℝ → ℝ → ℝ → Ω → ℝ) (M : ℝ → Ω → ℝ)
    (x₁ x₂ : ℝ) : ℝ :=
  ∫ ω, (Y x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω - Y x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) ∂P

/-- Natural direct effect `NDE` for exposure change from `x₁` to `x₂`. -/
noncomputable def naturalDirectEffect (P : Measure Ω) (Y : ℝ → ℝ → ℝ → Ω → ℝ) (M : ℝ → Ω → ℝ)
    (x₁ x₂ : ℝ) : ℝ :=
  ∫ ω, (Y x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω - Y x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) ∂P

/-- Controlled direct effect `CDE` at fixed mediator value `m`. -/
noncomputable def controlledDirectEffect (P : Measure Ω) (Y : ℝ → ℝ → ℝ → Ω → ℝ)
    (x₁ x₂ m : ℝ) : ℝ :=
  ∫ ω, (Y x₂ m (mediatorPos m) ω - Y x₁ m (mediatorPos m) ω) ∂P

/-- Numerical component `NIE₁` of the natural indirect effect. -/
noncomputable def naturalIndirectEffectNum (P : Measure Ω) (Y : ℝ → ℝ → ℝ → Ω → ℝ)
    (M : ℝ → Ω → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  ∫ ω, (Y x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω - Y x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) ∂P

/-- Binary component `NIE₂` of the natural indirect effect. -/
noncomputable def naturalIndirectEffectBin (P : Measure Ω) (Y : ℝ → ℝ → ℝ → Ω → ℝ)
    (M : ℝ → Ω → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  ∫ ω, (Y x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω - Y x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) ∂P

/-- Definitional unfolding of `totalEffect`. -/
theorem totalEffect_def : @totalEffect Ω mΩ = fun P Y M x₁ x₂ ↦ ∫ ω,
    (Y x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω - Y x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) ∂P := by
  rfl

/-- Evaluation of `totalEffect`. -/
@[simp] theorem totalEffect_apply (P : Measure Ω) (Y : ℝ → ℝ → ℝ → Ω → ℝ) (M : ℝ → Ω → ℝ)
    (x₁ x₂ : ℝ) : totalEffect P Y M x₁ x₂ = ∫ ω,
    (Y x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω - Y x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) ∂P := by
  rfl

/-- Definitional unfolding of `naturalIndirectEffect`. -/
theorem naturalIndirectEffect_def : @naturalIndirectEffect Ω mΩ = fun P Y M x₁ x₂ ↦ ∫ ω,
    (Y x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω - Y x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) ∂P := by
  rfl

/-- Evaluation of `naturalIndirectEffect`. -/
@[simp] theorem naturalIndirectEffect_apply (P : Measure Ω) (Y : ℝ → ℝ → ℝ → Ω → ℝ)
    (M : ℝ → Ω → ℝ) (x₁ x₂ : ℝ) : naturalIndirectEffect P Y M x₁ x₂ = ∫ ω,
    (Y x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω - Y x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) ∂P := by
  rfl

/-- Definitional unfolding of `naturalDirectEffect`. -/
theorem naturalDirectEffect_def : @naturalDirectEffect Ω mΩ = fun P Y M x₁ x₂ ↦ ∫ ω,
    (Y x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω - Y x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) ∂P := by
  rfl

/-- Evaluation of `naturalDirectEffect`. -/
@[simp] theorem naturalDirectEffect_apply (P : Measure Ω) (Y : ℝ → ℝ → ℝ → Ω → ℝ)
    (M : ℝ → Ω → ℝ) (x₁ x₂ : ℝ) : naturalDirectEffect P Y M x₁ x₂ = ∫ ω,
    (Y x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω - Y x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) ∂P := by
  rfl

/-- Definitional unfolding of `controlledDirectEffect`. -/
theorem controlledDirectEffect_def : @controlledDirectEffect Ω mΩ = fun P Y x₁ x₂ m ↦
    ∫ ω, (Y x₂ m (mediatorPos m) ω - Y x₁ m (mediatorPos m) ω) ∂P := by rfl

/-- Evaluation of `controlledDirectEffect`. -/
@[simp] theorem controlledDirectEffect_apply (P : Measure Ω) (Y : ℝ → ℝ → ℝ → Ω → ℝ)
    (x₁ x₂ m : ℝ) : controlledDirectEffect P Y x₁ x₂ m =
    ∫ ω, (Y x₂ m (mediatorPos m) ω - Y x₁ m (mediatorPos m) ω) ∂P := by rfl

/-- Definitional unfolding of `naturalIndirectEffectNum`. -/
theorem naturalIndirectEffectNum_def : @naturalIndirectEffectNum Ω mΩ = fun P Y M x₁ x₂ ↦ ∫ ω,
    (Y x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω - Y x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) ∂P := by
  rfl

/-- Evaluation of `naturalIndirectEffectNum`. -/
@[simp] theorem naturalIndirectEffectNum_apply (P : Measure Ω) (Y : ℝ → ℝ → ℝ → Ω → ℝ)
    (M : ℝ → Ω → ℝ) (x₁ x₂ : ℝ) : naturalIndirectEffectNum P Y M x₁ x₂ = ∫ ω,
    (Y x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω - Y x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) ∂P := by
  rfl

/-- Definitional unfolding of `naturalIndirectEffectBin`. -/
theorem naturalIndirectEffectBin_def : @naturalIndirectEffectBin Ω mΩ = fun P Y M x₁ x₂ ↦ ∫ ω,
    (Y x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω - Y x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) ∂P := by
  rfl

/-- Evaluation of `naturalIndirectEffectBin`. -/
@[simp] theorem naturalIndirectEffectBin_apply (P : Measure Ω) (Y : ℝ → ℝ → ℝ → Ω → ℝ)
    (M : ℝ → Ω → ℝ) (x₁ x₂ : ℝ) : naturalIndirectEffectBin P Y M x₁ x₂ = ∫ ω,
    (Y x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω - Y x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) ∂P := by
  rfl

/-- Total effect equals `NIE + NDE` (Section 3.1). -/
theorem totalEffect_eq_nie_add_nde {P : Measure Ω} {Y : ℝ → ℝ → ℝ → Ω → ℝ} {M : ℝ → Ω → ℝ}
    {x₁ x₂ : ℝ}
    (h₂₂ : Integrable (fun ω ↦ Y x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω) P)
    (h₂₁ : Integrable (fun ω ↦ Y x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (h₁₁ : Integrable (fun ω ↦ Y x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P) :
    totalEffect P Y M x₁ x₂ =
      naturalIndirectEffect P Y M x₁ x₂ + naturalDirectEffect P Y M x₁ x₂ := by
  have heq := integral_add (h₂₂.sub h₂₁) (h₂₁.sub h₁₁); simp only [Pi.sub_apply] at heq
  rw [totalEffect_apply, naturalIndirectEffect_apply, naturalDirectEffect_apply, ← heq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)

/-- Natural indirect effect decomposes as `NIE₁ + NIE₂`. -/
theorem naturalIndirectEffect_eq_add {P : Measure Ω} {Y : ℝ → ℝ → ℝ → Ω → ℝ} {M : ℝ → Ω → ℝ}
    {x₁ x₂ : ℝ}
    (h₂₂ : Integrable (fun ω ↦ Y x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω) P)
    (h₂₁₂ : Integrable (fun ω ↦ Y x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (h₂₁₁ : Integrable (fun ω ↦ Y x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P) :
    naturalIndirectEffect P Y M x₁ x₂ =
      naturalIndirectEffectNum P Y M x₁ x₂ + naturalIndirectEffectBin P Y M x₁ x₂ := by
  have heq := integral_add (h₂₂.sub h₂₁₂) (h₂₁₂.sub h₂₁₁); simp only [Pi.sub_apply] at heq
  rw [naturalIndirectEffect_apply, naturalIndirectEffectNum_apply,
    naturalIndirectEffectBin_apply, ← heq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)

/-- Combined decomposition `TE = NIE₁ + NIE₂ + NDE`. -/
theorem totalEffect_eq_nie₁_add_nie₂_add_nde {P : Measure Ω} {Y : ℝ → ℝ → ℝ → Ω → ℝ}
    {M : ℝ → Ω → ℝ} {x₁ x₂ : ℝ}
    (h₂₂ : Integrable (fun ω ↦ Y x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω) P)
    (h₂₁₂ : Integrable (fun ω ↦ Y x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (h₂₁₁ : Integrable (fun ω ↦ Y x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (h₁₁₁ : Integrable (fun ω ↦ Y x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P) :
    totalEffect P Y M x₁ x₂ = naturalIndirectEffectNum P Y M x₁ x₂ +
      naturalIndirectEffectBin P Y M x₁ x₂ + naturalDirectEffect P Y M x₁ x₂ := by
  rw [totalEffect_eq_nie_add_nde h₂₂ h₂₁₁ h₁₁₁, naturalIndirectEffect_eq_add h₂₂ h₂₁₂ h₂₁₁]

/-- Controlled direct effect under the linear-interaction outcome model equals
`(x₂ - x₁) * (β₃ + β₄ * 1_{(m > 0)} + β₅ * m)`. -/
theorem controlledDirectEffect_outcomeLinearPredictor (P : Measure Ω) [IsProbabilityMeasure P]
    (β₀ β₁ β₂ β₃ β₄ β₅ x₁ x₂ m : ℝ) (ε : Ω → ℝ) :
    controlledDirectEffect P
        (fun x m' d ω ↦ outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m' d + ε ω) x₁ x₂ m =
      (x₂ - x₁) * (β₃ + β₄ * mediatorPos m + β₅ * m) := by
  have hconst : (fun ω ↦
      (outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x₂ m (mediatorPos m) + ε ω) -
      (outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x₁ m (mediatorPos m) + ε ω)) =
      fun _ ↦ (x₂ - x₁) * (β₃ + β₄ * mediatorPos m + β₅ * m) := by
    ext ω; simp only [outcomeLinearPredictor_apply]; ring
  rw [controlledDirectEffect_apply, hconst, integral_const, smul_eq_mul, probReal_univ, one_mul]

end MediationEffects

/-! ### 4. Sequential Ignorability and Deterministic Reduction (Section 3.8, eqs. (21)–(24)) -/

section SequentialIgnorability

/-- General `CondIndepFun` measurable-pair reduction on the right. -/
theorem condIndepFun_pair_iff_right {Ω α β γ : Type*}
    {m' mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (hm' : m' ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {U : Ω → α} {V : Ω → β} {φ : β → γ} (hφ : Measurable φ) :
    CondIndepFun m' hm' U (fun ω ↦ (V ω, φ (V ω))) (μ := P) ↔
      CondIndepFun m' hm' U V (μ := P) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Function.comp_def, id_eq] using h.comp measurable_id measurable_fst
  · simpa only [Function.comp_def, id_eq] using h.comp measurable_id (measurable_id.prodMk hφ)

/-- General `CondIndepFun` measurable-pair reduction on the left. -/
theorem condIndepFun_pair_iff_left {Ω α β γ : Type*}
    {m' mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (hm' : m' ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {U : Ω → β} {V : Ω → α} {φ : β → γ} (hφ : Measurable φ) :
    CondIndepFun m' hm' (fun ω ↦ (U ω, φ (U ω))) V (μ := P) ↔
      CondIndepFun m' hm' U V (μ := P) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Function.comp_def, id_eq] using h.comp measurable_fst measurable_id
  · simpa only [Function.comp_def, id_eq] using h.comp (measurable_id.prodMk hφ) measurable_id

section
variable {Ω 𝒵 : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {m𝒵 : MeasurableSpace 𝒵}
  (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (Z : Ω → 𝒵)
  (hX : Measurable X) (hZ : Measurable Z) (Y : ℝ → ℝ → ℝ → Ω → ℝ) (M : ℝ → Ω → ℝ)

/-- Sequential ignorability assumptions for counterfactual outcomes and `(M_x, 1_{(M_x > 0)})`. -/
def SequentialIgnorability : Prop :=
  (∀ x' m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[Z, hZ; P] X) ∧
  (∀ x' x m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[fun ω ↦ (X ω, Z ω), hX.prodMk hZ; P]
    (fun ω ↦ (M x ω, mediatorPos (M x ω)))) ∧
  (∀ x, (fun ω ↦ (M x ω, mediatorPos (M x ω))) ⟂ᵢ[Z, hZ; P] X) ∧
  (∀ x' x m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[Z, hZ; P]
    (fun ω ↦ (M x ω, mediatorPos (M x ω))))

/-- Reduced sequential ignorability for `M_x` alone. -/
def MediatorIgnorability : Prop :=
  (∀ x' m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[Z, hZ; P] X) ∧
  (∀ x' x m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[fun ω ↦ (X ω, Z ω), hX.prodMk hZ; P]
    M x) ∧
  (∀ x, M x ⟂ᵢ[Z, hZ; P] X) ∧
  (∀ x' x m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[Z, hZ; P] M x)

/-- Characterization of `SequentialIgnorability`. -/
@[simp] theorem sequentialIgnorability_iff : SequentialIgnorability P X Z hX hZ Y M ↔
    (∀ x' m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[Z, hZ; P] X) ∧
    (∀ x' x m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[fun ω ↦ (X ω, Z ω), hX.prodMk hZ; P]
      (fun ω ↦ (M x ω, mediatorPos (M x ω)))) ∧
    (∀ x, (fun ω ↦ (M x ω, mediatorPos (M x ω))) ⟂ᵢ[Z, hZ; P] X) ∧
    (∀ x' x m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[Z, hZ; P]
      (fun ω ↦ (M x ω, mediatorPos (M x ω)))) := by rfl

/-- Characterization of `MediatorIgnorability`. -/
@[simp] theorem mediatorIgnorability_iff : MediatorIgnorability P X Z hX hZ Y M ↔
    (∀ x' m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[Z, hZ; P] X) ∧
    (∀ x' x m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[fun ω ↦ (X ω, Z ω), hX.prodMk hZ; P]
      M x) ∧
    (∀ x, M x ⟂ᵢ[Z, hZ; P] X) ∧
    (∀ x' x m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[Z, hZ; P] M x) := by rfl

/-- Exact equivalence between `SequentialIgnorability` and `MediatorIgnorability` for `M_x` alone.
-/
theorem sequentialIgnorability_iff_mediatorIgnorability :
    SequentialIgnorability P X Z hX hZ Y M ↔ MediatorIgnorability P X Z hX hZ Y M := by
  simp only [sequentialIgnorability_iff, mediatorIgnorability_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
  · exact forall₃_congr fun _ _ _ ↦
      condIndepFun_pair_iff_right (hX.prodMk hZ).comap_le measurable_mediatorPos
  · exact forall_congr' fun _ ↦ condIndepFun_pair_iff_left hZ.comap_le measurable_mediatorPos
  · exact forall₃_congr fun _ _ _ ↦ condIndepFun_pair_iff_right hZ.comap_le measurable_mediatorPos

end

/-- Definitional unfolding of `SequentialIgnorability`. -/
theorem sequentialIgnorability_def {Ω 𝒵 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒵] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → ℝ) (Z : Ω → 𝒵) (hX : Measurable X) (hZ : Measurable Z)
    (Y : ℝ → ℝ → ℝ → Ω → ℝ) (M : ℝ → Ω → ℝ) :
    SequentialIgnorability P X Z hX hZ Y M =
      ((∀ x' m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[Z, hZ; P] X) ∧
       (∀ x' x m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[fun ω ↦ (X ω, Z ω), hX.prodMk hZ; P]
         (fun ω ↦ (M x ω, mediatorPos (M x ω)))) ∧
       (∀ x, (fun ω ↦ (M x ω, mediatorPos (M x ω))) ⟂ᵢ[Z, hZ; P] X) ∧
       (∀ x' x m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[Z, hZ; P]
         (fun ω ↦ (M x ω, mediatorPos (M x ω))))) := by rfl

/-- Definitional unfolding of `MediatorIgnorability`. -/
theorem mediatorIgnorability_def {Ω 𝒵 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒵] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → ℝ) (Z : Ω → 𝒵) (hX : Measurable X) (hZ : Measurable Z)
    (Y : ℝ → ℝ → ℝ → Ω → ℝ) (M : ℝ → Ω → ℝ) :
    MediatorIgnorability P X Z hX hZ Y M =
      ((∀ x' m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[Z, hZ; P] X) ∧
       (∀ x' x m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[fun ω ↦ (X ω, Z ω), hX.prodMk hZ; P]
         M x) ∧
       (∀ x, M x ⟂ᵢ[Z, hZ; P] X) ∧
       (∀ x' x m, (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[Z, hZ; P] M x)) := by rfl

/-- Conditioned-measure `{ω | X ω = x}` variant of the outcome–mediator conditional independence
reduction. -/
theorem condIndepFun_outcome_mediator_pair_cond_eq_iff {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒵]
    (P : Measure Ω) (X : Ω → ℝ) (Z : Ω → 𝒵) (hZ : Measurable Z)
    (Y : ℝ → ℝ → ℝ → Ω → ℝ) (M : ℝ → Ω → ℝ) (x' x m : ℝ) :
    (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[Z, hZ; P[| {ω | X ω = x}]]
        (fun ω ↦ (M x ω, mediatorPos (M x ω))) ↔
      (fun ω ↦ Y x' m (mediatorPos m) ω) ⟂ᵢ[Z, hZ; P[| {ω | X ω = x}]] M x :=
  condIndepFun_pair_iff_right hZ.comap_le measurable_mediatorPos

/-- Steen et al.'s sequential assumption (a)-(b) for `1_{(M_x > 0)}`. -/
theorem deterministic_indicator_condIndep_given_mediator {Ω 𝒵 𝒰 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    (P : Measure Ω) [IsFiniteMeasure P] (M : ℝ → Ω → ℝ) (X : Ω → ℝ) (Z : Ω → 𝒵)
    (U : Ω → 𝒰) (x : ℝ) (hM : Measurable (M x)) (hX : Measurable X) (hZ : Measurable Z)
    (hU : Measurable U) :
    (fun ω ↦ mediatorPos (M x ω)) ⟂ᵢ[fun ω ↦ (M x ω, X ω, Z ω), hM.prodMk (hX.prodMk hZ); P]
      U :=
  condIndepFun_of_measurable_left ((measurable_mediatorPos.comp measurable_fst).comp
    (comap_measurable (fun ω ↦ (M x ω, X ω, Z ω)))) hU

/-- Fixed-value conditional independence for `1_{(m > 0)}` given any measurable `W`. -/
theorem deterministic_indicator_const_condIndep {Ω 𝒲 𝒰 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒰]
    (P : Measure Ω) [IsFiniteMeasure P] (W : Ω → 𝒲) (hW : Measurable W) (U : Ω → 𝒰) (m : ℝ) :
    (fun _ : Ω ↦ mediatorPos m) ⟂ᵢ[W, hW; P] U :=
  condIndepFun_const_left (mediatorPos m) U

end SequentialIgnorability

/-! ### 5. Non-Vacuous Joint Witness -/

section Witness

private lemma condIndepFun_of_indepFun_prod {Ω α β γ : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α} {g : Ω → β} {Z : Ω → γ}
    (hf : Measurable f) (hg : Measurable g) (hZ : Measurable Z)
    (hind : f ⟂ᵢ[P] (fun ω ↦ (g ω, Z ω))) : f ⟂ᵢ[Z, hZ; P] g := by
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hf hg]; intro s t hs ht
  let mZ : MeasurableSpace Ω := MeasurableSpace.comap Z inferInstance
  have hmZ : mZ ≤ mΩ := hZ.comap_le
  have hf_ind : P⟦f ⁻¹' s | mZ⟧ =ᵐ[P] fun _ ↦ P.real (f ⁻¹' s) := by
    have hce := condExp_indep_eq hf.comap_le hmZ
      (stronglyMeasurable_const (b := (1 : ℝ)).indicator ⟨s, hs, rfl⟩)
      (hind.comp measurable_id measurable_snd)
    refine hce.trans (Filter.Eventually.of_forall fun _ ↦ ?_)
    rw [integral_indicator (hf hs), setIntegral_const, smul_eq_mul, mul_one]
  have hgt_int : Integrable ((g ⁻¹' t).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_indicator_iff (hg ht)).mpr integrableOn_const
  have hprod :
      (fun ω ↦ P.real (f ⁻¹' s) * (P⟦g ⁻¹' t | mZ⟧) ω) =ᵐ[P] P⟦f ⁻¹' s ∩ g ⁻¹' t | mZ⟧ := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hmZ
      ((integrable_indicator_iff ((hf hs).inter (hg ht))).mpr integrableOn_const)
      (fun _ _ _ ↦ (integrable_condExp.const_mul (P.real (f ⁻¹' s))).integrableOn)
      (fun A ⟨u, hu, hAu⟩ _ ↦ ?_)
      ((stronglyMeasurable_const.mul stronglyMeasurable_condExp).aestronglyMeasurable)
    subst hAu
    rw [integral_const_mul, setIntegral_condExp hmZ hgt_int ⟨u, hu, rfl⟩,
      setIntegral_indicator (hg ht), setIntegral_const, smul_eq_mul, mul_one,
      setIntegral_indicator ((hf hs).inter (hg ht)), setIntegral_const, smul_eq_mul, mul_one]
    have h1 : Z ⁻¹' u ∩ (f ⁻¹' s ∩ g ⁻¹' t) = f ⁻¹' s ∩ (fun ω ↦ (g ω, Z ω)) ⁻¹' (t ×ˢ u) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]; tauto
    have h2 : Z ⁻¹' u ∩ g ⁻¹' t = (fun ω ↦ (g ω, Z ω)) ⁻¹' (t ×ˢ u) := by
      ext ω; simp [Set.mem_prod, and_comm]
    rw [h1, h2, measureReal_def, measureReal_def, measureReal_def,
      hind.measure_inter_preimage_eq_mul s (t ×ˢ u) hs (ht.prod hu), ENNReal.toReal_mul]
  filter_upwards [hf_ind, hprod] with ω h1 h2; rw [← h2, h1]

private lemma integrable_eval_gaussianPi {n : ℕ} (i : Fin n) :
    Integrable (fun ω : Fin n → ℝ ↦ ω i) (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) :=
  (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
    (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))

/-- Nontrivial joint witness on `Fin 4 → ℝ` with standard Gaussian coordinates satisfying
`SequentialIgnorability`, integrability of all counterfactuals, and non-vanishing effects. -/
theorem exists_nontrivial_sequentialIgnorability_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ) (Z : Ω → ℝ) (hX : Measurable X) (hZ : Measurable Z)
      (Y : ℝ → ℝ → ℝ → Ω → ℝ) (M : ℝ → Ω → ℝ) (x₁ x₂ : ℝ),
      SequentialIgnorability P X Z hX hZ Y M ∧
      (∀ x' m, Integrable (fun ω ↦ Y x' m (mediatorPos m) ω) P) ∧
      (∀ x' x, Integrable (fun ω ↦ Y x' (M x ω) (mediatorPos (M x ω)) ω) P) ∧
      (∀ x₁' x₂' x, Integrable (fun ω ↦ Y x₁' (M x₂' ω) (mediatorPos (M x ω)) ω) P) ∧
      totalEffect P Y M x₁ x₂ ≠ 0 ∧ naturalIndirectEffect P Y M x₁ x₂ ≠ 0 ∧
      naturalIndirectEffectNum P Y M x₁ x₂ ≠ 0 ∧ naturalIndirectEffectBin P Y M x₁ x₂ ≠ 0 ∧
      naturalDirectEffect P Y M x₁ x₂ ≠ 0 := by
  let P : Measure (Fin 4 → ℝ) := Measure.pi (fun _ : Fin 4 ↦ gaussianReal 0 1)
  let Z : (Fin 4 → ℝ) → ℝ := fun ω ↦ ω 0
  let X : (Fin 4 → ℝ) → ℝ := fun ω ↦ ω 0 + ω 1
  let M : ℝ → (Fin 4 → ℝ) → ℝ := fun x ω ↦ x + ω 2
  let Y : ℝ → ℝ → ℝ → (Fin 4 → ℝ) → ℝ :=
    fun x m d ω ↦ outcomeLinearPredictor 0 1 1 1 0 0 x m d + ω 3
  have hZ : Measurable Z := measurable_pi_apply 0
  have hX : Measurable X := (measurable_pi_apply 0).add (measurable_pi_apply 1)
  have hcoord : ∀ i : Fin 4, Measurable (fun ω : Fin 4 → ℝ ↦ ω i) := measurable_pi_apply
  have hindPi : iIndepFun (fun (i : Fin 4) (ω : Fin 4 → ℝ) ↦ ω i) P :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hind3_01 : (fun ω : Fin 4 → ℝ ↦ ω 3) ⟂ᵢ[P] (fun ω : Fin 4 → ℝ ↦ (ω 0, ω 1)) :=
    (hindPi.indepFun_prodMk hcoord 0 1 3 (by decide) (by decide)).symm
  have hind2_01 : (fun ω : Fin 4 → ℝ ↦ ω 2) ⟂ᵢ[P] (fun ω : Fin 4 → ℝ ↦ (ω 0, ω 1)) :=
    (hindPi.indepFun_prodMk hcoord 0 1 2 (by decide) (by decide)).symm
  have hind3_012 : (fun ω : Fin 4 → ℝ ↦ ω 3) ⟂ᵢ[P] (fun ω : Fin 4 → ℝ ↦ ((ω 0, ω 1), ω 2)) := by
    have hset := hindPi.indepFun_finset {3} {0, 1, 2} (by decide) hcoord
    exact hset.comp (measurable_pi_apply (⟨3, by simp⟩ : ({3} : Finset (Fin 4))))
      (((measurable_pi_apply (⟨0, by simp⟩ : ({0, 1, 2} : Finset (Fin 4)))).prodMk
        (measurable_pi_apply (⟨1, by simp⟩ : ({0, 1, 2} : Finset (Fin 4))))).prodMk
        (measurable_pi_apply (⟨2, by simp⟩ : ({0, 1, 2} : Finset (Fin 4)))))
  have hpos_int : ∀ x : ℝ, Integrable (fun ω ↦ mediatorPos (M x ω)) P := fun x ↦
    Integrable.of_bound
      (measurable_mediatorPos.comp (measurable_const.add (hcoord 2))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mediatorPos_nonneg _)]; exact mediatorPos_le_one _)
  have hpos_diff_nonneg : ∀ ω : Fin 4 → ℝ, 0 ≤ mediatorPos (1 + ω 2) - mediatorPos (0 + ω 2) :=
    fun ω ↦ sub_nonneg.mpr (mediatorPos_mono (by linarith))
  have hpos_diff_int : Integrable (fun ω ↦ mediatorPos (1 + ω 2) - mediatorPos (0 + ω 2)) P :=
    (hpos_int 1).sub (hpos_int 0)
  let S : Set (Fin 4 → ℝ) := (fun ω ↦ ω 2) ⁻¹' Set.Ioo (-1 : ℝ) 0
  have hS_meas : MeasurableSet S := measurableSet_Ioo.preimage (hcoord 2)
  have hS_pos : 0 < P S := by
    rw [(measurePreserving_eval (fun _ : Fin 4 ↦ gaussianReal 0 1) 2).measure_preimage
      measurableSet_Ioo.nullMeasurableSet]
    by_contra hle
    have hvol : 0 < volume (Set.Ioo (-1 : ℝ) 0) := by simp [Real.volume_Ioo]
    exact hvol.ne' ((gaussianReal_absolutelyContinuous' 0 (by norm_num))
      (nonpos_iff_eq_zero.mp (not_lt.mp hle)))
  have hbin_pos : 0 < ∫ ω : Fin 4 → ℝ, (mediatorPos (1 + ω 2) - mediatorPos (0 + ω 2)) ∂P := by
    have hS_int : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_indicator_iff hS_meas).mpr integrableOn_const
    have hmono := integral_mono hS_int hpos_diff_int fun ω ↦ by
      by_cases hω : ω ∈ S
      · have : -1 < ω 2 ∧ ω 2 < 0 := hω
        rw [Set.indicator_of_mem hω, mediatorPos_of_pos (by linarith),
          mediatorPos_of_nonpos (by linarith)]; norm_num
      · rw [Set.indicator_of_notMem hω]; exact hpos_diff_nonneg ω
    rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def] at hmono
    exact lt_of_lt_of_le (ENNReal.toReal_pos hS_pos.ne' (measure_ne_top P S)) hmono
  have hY_int : ∀ a b c : ℝ, Integrable (fun ω ↦ Y a (M b ω) (mediatorPos (M c ω)) ω) P :=
    fun a b c ↦ by
      have hYeq : (fun ω ↦ Y a (M b ω) (mediatorPos (M c ω)) ω) =
          fun ω ↦ ((b + ω 2 + mediatorPos (M c ω)) + a) + ω 3 := by
        ext ω; simp [Y, M, outcomeLinearPredictor_apply]
      rw [hYeq]
      exact ((((integrable_const b).add (integrable_eval_gaussianPi 2)).add (hpos_int c)).add
        (integrable_const a)).add (integrable_eval_gaussianPi 3)
  refine ⟨Fin 4 → ℝ, inferInstance, inferInstance, P, inferInstance, X, Z, hX, hZ, Y, M, 0, 1,
    ?_, fun _ _ ↦ (integrable_const _).add (integrable_eval_gaussianPi 3),
    fun x' x ↦ hY_int x' x x, hY_int, ?_, ?_, ?_, ?_, ?_⟩
  · refine (sequentialIgnorability_iff_mediatorIgnorability P X Z hX hZ Y M).mpr ⟨?_, ?_, ?_, ?_⟩
    · exact fun x' m ↦ condIndepFun_of_indepFun_prod
        ((measurable_const.add measurable_id).comp (hcoord 3)) hX hZ
        (hind3_01.comp (measurable_const.add measurable_id)
          ((measurable_fst.add measurable_snd).prodMk measurable_fst))
    · exact fun x' x m ↦ condIndepFun_of_indepFun_prod
        ((measurable_const.add measurable_id).comp (hcoord 3))
        (measurable_const.add (hcoord 2)) (hX.prodMk hZ)
        (hind3_012.comp (measurable_const.add measurable_id)
          ((measurable_const.add measurable_snd).prodMk
            (((measurable_fst.comp measurable_fst).add
              (measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp measurable_fst))))
    · exact fun x ↦ condIndepFun_of_indepFun_prod
        ((measurable_const.add measurable_id).comp (hcoord 2)) hX hZ
        (hind2_01.comp (measurable_const.add measurable_id)
          ((measurable_fst.add measurable_snd).prodMk measurable_fst))
    · exact fun x' x m ↦ condIndepFun_of_indepFun_prod
        ((measurable_const.add measurable_id).comp (hcoord 3))
        (measurable_const.add (hcoord 2)) hZ
        (hind3_012.comp (measurable_const.add measurable_id)
          ((measurable_const.add measurable_snd).prodMk (measurable_fst.comp measurable_fst)))
  · have hdiff : (fun ω ↦ Y 1 (M 1 ω) (mediatorPos (M 1 ω)) ω -
        Y 0 (M 0 ω) (mediatorPos (M 0 ω)) ω) =
        fun ω ↦ 2 + (mediatorPos (1 + ω 2) - mediatorPos (0 + ω 2)) := by
      ext ω; simp [Y, M, outcomeLinearPredictor_apply]; ring
    rw [totalEffect_apply, hdiff, integral_add (integrable_const _) hpos_diff_int,
      integral_const, smul_eq_mul, probReal_univ, one_mul]; linarith
  · have hdiff : (fun ω ↦ Y 1 (M 1 ω) (mediatorPos (M 1 ω)) ω -
        Y 1 (M 0 ω) (mediatorPos (M 0 ω)) ω) =
        fun ω ↦ 1 + (mediatorPos (1 + ω 2) - mediatorPos (0 + ω 2)) := by
      ext ω; simp [Y, M, outcomeLinearPredictor_apply]; ring
    rw [naturalIndirectEffect_apply, hdiff, integral_add (integrable_const _) hpos_diff_int,
      integral_const, smul_eq_mul, probReal_univ, one_mul]; linarith
  · have hdiff : (fun ω ↦ Y 1 (M 1 ω) (mediatorPos (M 1 ω)) ω -
        Y 1 (M 0 ω) (mediatorPos (M 1 ω)) ω) = fun _ ↦ (1 : ℝ) := by
      ext ω; simp [Y, M, outcomeLinearPredictor_apply]
    rw [naturalIndirectEffectNum_apply, hdiff, integral_const, smul_eq_mul, probReal_univ,
      one_mul]; norm_num
  · have hdiff : (fun ω ↦ Y 1 (M 0 ω) (mediatorPos (M 1 ω)) ω -
        Y 1 (M 0 ω) (mediatorPos (M 0 ω)) ω) =
        fun ω ↦ mediatorPos (1 + ω 2) - mediatorPos (0 + ω 2) := by
      ext ω; simp [Y, M, outcomeLinearPredictor_apply]
    rw [naturalIndirectEffectBin_apply, hdiff]; exact hbin_pos.ne'
  · have hdiff : (fun ω ↦ Y 1 (M 0 ω) (mediatorPos (M 0 ω)) ω -
        Y 0 (M 0 ω) (mediatorPos (M 0 ω)) ω) = fun _ ↦ (1 : ℝ) := by
      ext ω; simp [Y, M, outcomeLinearPredictor_apply]
    rw [naturalDirectEffect_apply, hdiff, integral_const, smul_eq_mul, probReal_univ, one_mul]
    norm_num

end Witness

end Papers.arxiv_2301_10064
