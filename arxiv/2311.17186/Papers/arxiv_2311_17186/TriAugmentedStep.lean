module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17186.CascadeStability
public import Papers.arxiv_2311_17186.FirstExample
public import Papers.arxiv_2311_17186.PuiseuxAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Three-Node Augmented Hypernetwork Step and Order-of-Asynchrony Increment

Formalizes the three-node augmented hypernetwork step (`Hypernetwork.triAugmented`), its type
consistency, admissible vector fields, and decoupled fiber cascade stability equivalence, together
with the implicit-function-theorem slope-propagation and $p \mapsto p + 2$ order-of-asynchrony
increment mechanism under standard Lean axioms from Section 5 (Remark 6) of Sören von der Gracht,
Eddie Nijholt, and Bob Rink, *Higher order interactions lead to "reluctant" synchrony breaking*
(`arXiv:2311.17186v2`).

## Main declarations

- **Three-node augmented hypernetwork step**:
  `Hypernetwork.TriAugNode`, `Hypernetwork.TriAugEdge`, `Hypernetwork.triAugPairIdx`,
  `Hypernetwork.triAugmented`, `Hypernetwork.maxOrder_triAugmented`, `Hypernetwork.triAugVRel`,
  `Hypernetwork.triAugHRel`, `Hypernetwork.isTypeConsistent_triAugmented`,
  `Hypernetwork.triAugStateEquiv`, `Hypernetwork.triAugParamResponse`,
  `Hypernetwork.triAugParamScalarField`,
  `Hypernetwork.isAdmissibleParamScalarField_triAugParamScalarField`,
  `Hypernetwork.triAugParamScalarField_components`,
  `Hypernetwork.isAsympStableEquilibrium_triAugParamScalarField_iff`.
- **General IFT slope-propagation and asynchrony-order increment**:
  `Hypernetwork.triAuxSlopeZero`, `Hypernetwork.triAuxSlopeTwo`,
  `Hypernetwork.triAuxSlopeZero_ne_triAuxSlopeTwo`,
  `Hypernetwork.exists_triAuxBranch_of_a_ne_zero`,
  `Hypernetwork.hasAsymptoticPower_one_of_sub_linear_isBigO_sq`,
  `Hypernetwork.asynchronyOrder_eq_add_two_of_reluctantTriple`,
  `Hypernetwork.exists_nextTriAuxBranch_step`.

## Source correspondence

- Section 5 Remark `\label{remk:secondclosing}` (`main.tex`,
  lines 1048–1111):
  - Three-node coupling step (`\label{y2eeq--2}`, lines 1072–1098):
    `Hypernetwork.triAugmented`, `Hypernetwork.isTypeConsistent_triAugmented`,
    `Hypernetwork.triAugParamScalarField`, `Hypernetwork.triAugParamScalarField_components`.
  - Linear Taylor expansion and slope propagation (`\label{expressionsforFnnfG--2}`, and
    Equations (5.15), (5.17)–(5.18), lines 1057–1110):
    `Hypernetwork.exists_triAuxBranch_of_a_ne_zero`,
    `Hypernetwork.asynchronyOrder_eq_add_two_of_reluctantTriple`,
    `Hypernetwork.exists_nextTriAuxBranch_step`.

## Formalization Notes

None.
-/

public section

open Filter Finset Asymptotics Set Metric
open scoped ContDiff Topology BigOperators

namespace Papers.arxiv_2311_17186.Hypernetwork

/-! ### 1. Three-Node Augmented Hypernetwork Step (`triAugmented`) -/

section TriAugmented

variable {V H : Type*}

/-- Vertex carrier `V ⊕ Fin 3` adjoining three same-type auxiliary nodes $z_0, z_1, z_2$ to `V`. -/
abbrev TriAugNode (V : Type*) : Type _ := V ⊕ Fin 3

/-- Hyperedge carrier `H ⊕ Fin 3 ⊕ (Fin 3 × Fin 3)` adjoining three self-loops on `Sum.inr s` and
nine order-$2$ hyperedges indexed by `(s, c) : Fin 3 × Fin 3` targeting `Sum.inr s`. -/
abbrev TriAugEdge (H : Type*) : Type _ := H ⊕ Fin 3 ⊕ (Fin 3 × Fin 3)

/-- Source-slot index selector `(s, c, j) ↦ i ∈ Fin 3` specifying the three ordered source pairs
coupled to each auxiliary node `Sum.inr s` (`s : Fin 3`):
`((0, 1), (1, 2), (2, 0))` at `s = 0`, `((0, 2), (1, 0), (2, 1))` at `s = 1`, and
`((0, 1), (1, 0), (0, 0))` at `s = 2`. -/
@[expose]
def triAugPairIdx : Fin 3 → Fin 3 → Fin 2 → Fin 3
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 2 | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ => 0

/-- Three-node augmented hypernetwork adjoining three auxiliary vertices `Sum.inr s` (`s : Fin 3`)
with self-loops and order-$2$ hyperedges sourced at three designated vertices `ι : Fin 3 → V`. -/
@[expose]
def triAugmented (N : Hypernetwork V H) (ι : Fin 3 → V) :
    Hypernetwork (TriAugNode V) (TriAugEdge H) where
  order
    | Sum.inl h => N.order h
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr _) => 2
  order_pos
    | Sum.inl h => N.order_pos h
    | Sum.inr (Sum.inl _) => Nat.zero_lt_one
    | Sum.inr (Sum.inr _) => Nat.zero_lt_two
  source
    | Sum.inl h => fun i ↦ Sum.inl (N.source h i)
    | Sum.inr (Sum.inl s) => fun _ ↦ Sum.inr s
    | Sum.inr (Sum.inr p) => fun j ↦ Sum.inl (ι (triAugPairIdx p.1 p.2 j))
  target
    | Sum.inl h => Sum.inl (N.target h)
    | Sum.inr (Sum.inl s) => Sum.inr s
    | Sum.inr (Sum.inr p) => Sum.inr p.1

/-- Core hyperedge order in `N.triAugmented ι`. -/
@[simp, grind =] theorem triAugmented_order_inl (N : Hypernetwork V H) (ι : Fin 3 → V) (h : H) :
    (N.triAugmented ι).order (Sum.inl h) = N.order h := by rfl

/-- Auxiliary self-loop hyperedge order in `N.triAugmented ι`. -/
@[simp, grind =] theorem triAugmented_order_loop (N : Hypernetwork V H) (ι : Fin 3 → V)
    (s : Fin 3) : (N.triAugmented ι).order (Sum.inr (Sum.inl s)) = 1 := by rfl

/-- Auxiliary pair hyperedge order in `N.triAugmented ι`. -/
@[simp, grind =] theorem triAugmented_order_pair (N : Hypernetwork V H) (ι : Fin 3 → V)
    (p : Fin 3 × Fin 3) : (N.triAugmented ι).order (Sum.inr (Sum.inr p)) = 2 := by rfl

/-- Core hyperedge source map in `N.triAugmented ι`. -/
@[simp, grind =] theorem triAugmented_source_inl (N : Hypernetwork V H) (ι : Fin 3 → V) (h : H)
    (i : Fin (N.order h)) :
    (N.triAugmented ι).source (Sum.inl h) i = Sum.inl (N.source h i) := by rfl

/-- Auxiliary self-loop source map in `N.triAugmented ι`. -/
@[simp, grind =] theorem triAugmented_source_loop (N : Hypernetwork V H) (ι : Fin 3 → V)
    (s : Fin 3) (i : Fin 1) :
    (N.triAugmented ι).source (Sum.inr (Sum.inl s)) i = Sum.inr s := by rfl

/-- Auxiliary pair hyperedge source map in `N.triAugmented ι`. -/
@[simp, grind =] theorem triAugmented_source_pair (N : Hypernetwork V H) (ι : Fin 3 → V)
    (p : Fin 3 × Fin 3) (j : Fin 2) :
    (N.triAugmented ι).source (Sum.inr (Sum.inr p)) j =
      Sum.inl (ι (triAugPairIdx p.1 p.2 j)) := by rfl

/-- Core hyperedge target in `N.triAugmented ι`. -/
@[simp, grind =] theorem triAugmented_target_inl (N : Hypernetwork V H) (ι : Fin 3 → V) (h : H) :
    (N.triAugmented ι).target (Sum.inl h) = Sum.inl (N.target h) := by rfl

/-- Auxiliary self-loop target in `N.triAugmented ι`. -/
@[simp, grind =] theorem triAugmented_target_loop (N : Hypernetwork V H) (ι : Fin 3 → V)
    (s : Fin 3) : (N.triAugmented ι).target (Sum.inr (Sum.inl s)) = Sum.inr s := by rfl

/-- Auxiliary pair hyperedge target in `N.triAugmented ι`. -/
@[simp, grind =] theorem triAugmented_target_pair (N : Hypernetwork V H) (ι : Fin 3 → V)
    (p : Fin 3 × Fin 3) : (N.triAugmented ι).target (Sum.inr (Sum.inr p)) = Sum.inr p.1 := by rfl

/-- Maximum hyperedge order of `N.triAugmented ι` equals `max N.maxOrder 2`. -/
theorem maxOrder_triAugmented [Fintype H] (N : Hypernetwork V H) (ι : Fin 3 → V) :
    (N.triAugmented ι).maxOrder = max N.maxOrder 2 := by
  refine le_antisymm ?_
    (max_le ?_ ((N.triAugmented ι).order_le_maxOrder (Sum.inr (Sum.inr (0, 0)))))
  · rw [maxOrder_def]; refine Finset.sup_le fun e _ ↦ ?_
    rcases e with h | (s | p)
    · exact (N.order_le_maxOrder h).trans (le_max_left _ _)
    · exact (Nat.le_succ 1).trans (le_max_right _ _)
    · exact le_max_right _ _
  · rw [maxOrder_def]
    exact Finset.sup_le fun h _ ↦ (N.triAugmented ι).order_le_maxOrder (Sum.inl h)

/-- Bijection between incoming hyperedges of `v` in `N` and of `Sum.inl v` in `N.triAugmented ι`. -/
def triAugCoreIncomingEquiv (N : Hypernetwork V H) (ι : Fin 3 → V) (v : V) :
    N.IncomingEdge v ≃ (N.triAugmented ι).IncomingEdge (Sum.inl v) where
  toFun h := ⟨Sum.inl h.1, congr_arg Sum.inl h.2⟩
  invFun
    | ⟨Sum.inl h, hh⟩ => ⟨h, Sum.inl.inj hh⟩
    | ⟨Sum.inr (Sum.inl _), hh⟩ => nomatch hh
    | ⟨Sum.inr (Sum.inr _), hh⟩ => nomatch hh
  left_inv _ := by ext1; rfl
  right_inv
    | ⟨Sum.inl _, _⟩ => by ext1; rfl
    | ⟨Sum.inr (Sum.inl _), hh⟩ => nomatch hh
    | ⟨Sum.inr (Sum.inr _), hh⟩ => nomatch hh

/-- Bijection identifying `Unit ⊕ Fin 3` (self-loop plus three order-$2$ hyperedges) with the
incoming hyperedges of auxiliary vertex `Sum.inr s` in `N.triAugmented ι`. -/
def triAugAuxIncomingEquiv (N : Hypernetwork V H) (ι : Fin 3 → V) (s : Fin 3) :
    Unit ⊕ Fin 3 ≃ (N.triAugmented ι).IncomingEdge (Sum.inr s) where
  toFun
    | Sum.inl () => ⟨Sum.inr (Sum.inl s), rfl⟩
    | Sum.inr c => ⟨Sum.inr (Sum.inr (s, c)), rfl⟩
  invFun
    | ⟨Sum.inl _, hh⟩ => nomatch hh
    | ⟨Sum.inr (Sum.inl _), _⟩ => Sum.inl ()
    | ⟨Sum.inr (Sum.inr p), _⟩ => Sum.inr p.2
  left_inv | Sum.inl () => rfl | Sum.inr _ => rfl
  right_inv
    | ⟨Sum.inl _, hh⟩ => nomatch hh
    | ⟨Sum.inr (Sum.inl s'), hh⟩ => by obtain rfl : s' = s := Sum.inr.inj hh; rfl
    | ⟨Sum.inr (Sum.inr ⟨s', _⟩), hh⟩ => by obtain rfl : s' = s := Sum.inr.inj hh; rfl

private theorem triAugAuxIncomingEquiv_inl (N : Hypernetwork V H) (ι : Fin 3 → V) (s : Fin 3) :
    triAugAuxIncomingEquiv N ι s (Sum.inl ()) = ⟨Sum.inr (Sum.inl s), rfl⟩ := rfl

private theorem triAugAuxIncomingEquiv_symm_inl (N : Hypernetwork V H) (ι : Fin 3 → V)
    (s : Fin 3) : (triAugAuxIncomingEquiv N ι s).symm ⟨Sum.inr (Sum.inl s), rfl⟩ = Sum.inl () := rfl

private def triSumSetoid {α β : Type*} (r₁ : Setoid α) (r₂ : Setoid β) : Setoid (α ⊕ β) where
  r | Sum.inl a₀, Sum.inl a₁ => r₁ a₀ a₁ | Sum.inr b₀, Sum.inr b₁ => r₂ b₀ b₁
    | Sum.inl _, Sum.inr _ => False | Sum.inr _, Sum.inl _ => False
  iseqv := {
    refl := by rintro (a | b) <;> [exact r₁.refl' a; exact r₂.refl' b]
    symm := by rintro (a₀ | b₀) (a₁ | b₁) h <;>
      first | exact r₁.symm' h | exact r₂.symm' h | exact False.elim h
    trans := by rintro (a₀ | b₀) (a₁ | b₁) (a₂ | b₂) h₀₁ h₁₂ <;>
      first | exact r₁.trans' h₀₁ h₁₂ | exact r₂.trans' h₀₁ h₁₂ |
        exact False.elim h₀₁ | exact False.elim h₁₂ }

/-- Vertex-type equivalence relation on `TriAugNode V`: `vRel` on `V`, one shared vertex type on
`Fin 3`, and disjoint between `V` and `Fin 3`. -/
def triAugVRel (vRel : Setoid V) : Setoid (TriAugNode V) := triSumSetoid vRel ⊤

/-- Core vertex-type relation in `triAugVRel`. -/
@[simp, grind =] theorem triAugVRel_inl_inl {vRel : Setoid V} {v₀ v₁ : V} :
    triAugVRel vRel (Sum.inl v₀) (Sum.inl v₁) ↔ vRel v₀ v₁ := by rfl

/-- Auxiliary vertices share a common vertex type in `triAugVRel`. -/
@[simp] theorem triAugVRel_inr_inr (vRel : Setoid V) (s₀ s₁ : Fin 3) :
    triAugVRel vRel (Sum.inr s₀) (Sum.inr s₁) := by trivial

/-- Disjointness of core and auxiliary vertex types in `triAugVRel`. -/
@[simp] theorem not_triAugVRel_inl_inr (vRel : Setoid V) (v : V) (s : Fin 3) :
    ¬ triAugVRel vRel (Sum.inl v) (Sum.inr s) := by exact id

/-- Disjointness of auxiliary and core vertex types in `triAugVRel`. -/
@[simp] theorem not_triAugVRel_inr_inl (vRel : Setoid V) (s : Fin 3) (v : V) :
    ¬ triAugVRel vRel (Sum.inr s) (Sum.inl v) := by exact id

/-- Hyperedge-type equivalence relation on `TriAugEdge H`: `hRel` on core hyperedges `H`, one new
type for the three self-loops, and one new type for all nine order-$2$ hyperedges. -/
def triAugHRel (hRel : Setoid H) : Setoid (TriAugEdge H) :=
  triSumSetoid hRel (triSumSetoid ⊤ ⊤)

/-- Core hyperedge-type relation in `triAugHRel`. -/
@[simp, grind =] theorem triAugHRel_inl_inl {hRel : Setoid H} {h₀ h₁ : H} :
    triAugHRel hRel (Sum.inl h₀) (Sum.inl h₁) ↔ hRel h₀ h₁ := by rfl

/-- Auxiliary self-loops share a common hyperedge type in `triAugHRel`. -/
@[simp] theorem triAugHRel_loop_loop (hRel : Setoid H) (s₀ s₁ : Fin 3) :
    triAugHRel hRel (Sum.inr (Sum.inl s₀)) (Sum.inr (Sum.inl s₁)) := by trivial

/-- Auxiliary pair hyperedges share a common hyperedge type in `triAugHRel`. -/
@[simp] theorem triAugHRel_pair_pair (hRel : Setoid H) (p₀ p₁ : Fin 3 × Fin 3) :
    triAugHRel hRel (Sum.inr (Sum.inr p₀)) (Sum.inr (Sum.inr p₁)) := by trivial

/-- Type consistency of `N.triAugmented ι` whenever `(N, vRel, hRel)` is type-consistent and the
three designated core vertices `ι 0, ι 1, ι 2` share a common vertex type. -/
theorem isTypeConsistent_triAugmented {N : Hypernetwork V H} {vRel : Setoid V} {hRel : Setoid H}
    (hcons : N.IsTypeConsistent vRel hRel) {ι : Fin 3 → V}
    (hι : ∀ i j : Fin 3, vRel (ι i) (ι j)) :
    (N.triAugmented ι).IsTypeConsistent (triAugVRel vRel) (triAugHRel hRel) where
  incoming_equiv := by
    rintro (v₀ | s₀) (v₁ | s₁) huv
    · rcases hcons.incoming_equiv huv with ⟨α, hα⟩
      refine ⟨(triAugCoreIncomingEquiv N ι v₀).symm.trans
        (α.trans (triAugCoreIncomingEquiv N ι v₁)), fun e ↦ ?_⟩
      obtain ⟨h, rfl⟩ := (triAugCoreIncomingEquiv N ι v₀).surjective e; exact hα h
    · exact False.elim huv
    · exact False.elim huv
    · refine ⟨(triAugAuxIncomingEquiv N ι s₀).symm.trans (triAugAuxIncomingEquiv N ι s₁),
        fun e ↦ ?_⟩
      obtain ⟨u | c, rfl⟩ := (triAugAuxIncomingEquiv N ι s₀).surjective e
      · cases u; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        exact triAugHRel_loop_loop hRel s₀ s₁
      · simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        exact triAugHRel_pair_pair hRel (s₀, c) (s₁, c)
  order_eq := by
    rintro (h₀ | (s₀ | p₀)) (h₁ | (s₁ | p₁)) hh <;>
      first | exact hcons.order_eq hh | rfl | exact False.elim hh
  source_rel := by
    rintro (h₀ | (s₀ | p₀)) (h₁ | (s₁ | p₁)) hh i <;>
      first | exact hcons.source_rel hh i | exact hι _ _ | trivial

/-- Continuous linear equivalence splitting `TriAugNode V → ℝ` into `(V → ℝ) × (Fin 3 → ℝ)`. -/
def triAugStateEquiv (V : Type*) : (TriAugNode V → ℝ) ≃L[ℝ] ((V → ℝ) × (Fin 3 → ℝ)) :=
  ContinuousLinearEquiv.sumPiEquivProdPi ℝ V (Fin 3) (fun _ ↦ ℝ)

/-- Evaluation of `triAugStateEquiv`. -/
@[simp, grind =] theorem triAugStateEquiv_apply (w : TriAugNode V → ℝ) :
    triAugStateEquiv V w = (fun v ↦ w (Sum.inl v), fun s ↦ w (Sum.inr s)) := by rfl

/-- Evaluation of `(triAugStateEquiv V).symm`. -/
@[simp, grind =] theorem triAugStateEquiv_symm_apply (p : (V → ℝ) × (Fin 3 → ℝ)) :
    (triAugStateEquiv V).symm p = Sum.elim p.1 p.2 := by ext (v | s) <;> rfl

/-- Type of parametric three-pair auxiliary scalar response maps
$F : \mathbb{R} \times ((\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times \mathbb{R}) \times
(\mathbb{R} \times \mathbb{R})) \times \mathbb{R} \to \mathbb{R}$. -/
abbrev TriAuxFn : Type := ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ

private def triExtractCoreInput (N : Hypernetwork V H) (ι : Fin 3 → V) (v : V)
    (U : (N.triAugmented ι).ScalarInput (Sum.inl v)) : N.ScalarInput v :=
  fun h i ↦ U (triAugCoreIncomingEquiv N ι v h) i

private def triExtractAuxLoop (N : Hypernetwork V H) (ι : Fin 3 → V) (s : Fin 3)
    (U : (N.triAugmented ι).ScalarInput (Sum.inr s)) : ℝ :=
  U ⟨Sum.inr (Sum.inl s), rfl⟩ ⟨0, Nat.zero_lt_one⟩

private def triExtractAuxPairs (N : Hypernetwork V H) (ι : Fin 3 → V) (s : Fin 3)
    (U : (N.triAugmented ι).ScalarInput (Sum.inr s)) : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  let j0 : Fin 2 := ⟨0, Nat.zero_lt_two⟩
  let j1 : Fin 2 := ⟨1, Nat.one_lt_two⟩
  ((U ⟨Sum.inr (Sum.inr (s, 0)), rfl⟩ j0, U ⟨Sum.inr (Sum.inr (s, 0)), rfl⟩ j1),
   (U ⟨Sum.inr (Sum.inr (s, 1)), rfl⟩ j0, U ⟨Sum.inr (Sum.inr (s, 1)), rfl⟩ j1),
   (U ⟨Sum.inr (Sum.inr (s, 2)), rfl⟩ j0, U ⟨Sum.inr (Sum.inr (s, 2)), rfl⟩ j1))

/-- Parametric scalar response family on `N.triAugmented ι` combining core response `G` on `N` with
a three-pair auxiliary response `F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ` on `Fin 3`. -/
def triAugParamResponse (N : Hypernetwork V H) (ι : Fin 3 → V) (G : N.ScalarParamResponseFamily)
    (F : TriAuxFn) : (N.triAugmented ι).ScalarParamResponseFamily
  | Sum.inl v => fun p ↦ G v (triExtractCoreInput N ι v p.1, p.2)
  | Sum.inr s => fun p ↦ F (triExtractAuxLoop N ι s p.1, triExtractAuxPairs N ι s p.1, p.2)

/-- Parametric scalar vector field on `TriAugNode V → ℝ` induced by `triAugParamResponse`. -/
def triAugParamScalarField (N : Hypernetwork V H) (ι : Fin 3 → V)
    (G : N.ScalarParamResponseFamily) (F : TriAuxFn)
    (w : TriAugNode V → ℝ) (lam : ℝ) : TriAugNode V → ℝ :=
  (N.triAugmented ι).paramScalarField (triAugParamResponse N ι G F) w lam

/-- Definitional equality for `triAugParamScalarField`. -/
theorem triAugParamScalarField_def (N : Hypernetwork V H) (ι : Fin 3 → V)
    (G : N.ScalarParamResponseFamily) (F : TriAuxFn) :
    triAugParamScalarField N ι G F =
      (N.triAugmented ι).paramScalarField (triAugParamResponse N ι G F) := by rfl

private theorem triAug_edgeState_loop (N : Hypernetwork V H) (ι : Fin 3 → V)
    (x : V → ℝ) (z : Fin 3 → ℝ) (s : Fin 3) :
    (N.triAugmented ι).scalarEdgeState (Sum.elim x z) (Sum.inr (Sum.inl s))
      ⟨0, Nat.zero_lt_one⟩ = z s :=
  (N.triAugmented ι).scalarEdgeState_apply (Sum.elim x z) (Sum.inr (Sum.inl s))
    ⟨0, Nat.zero_lt_one⟩

private theorem triAug_edgeState_pair (N : Hypernetwork V H) (ι : Fin 3 → V)
    (x : V → ℝ) (z : Fin 3 → ℝ) (s c : Fin 3) (j : Fin 2) :
    (N.triAugmented ι).scalarEdgeState (Sum.elim x z) (Sum.inr (Sum.inr (s, c))) j =
      x (ι (triAugPairIdx s c j)) :=
  (N.triAugmented ι).scalarEdgeState_apply (Sum.elim x z) (Sum.inr (Sum.inr (s, c))) j

/-- Core component of `triAugParamScalarField` on `Sum.elim x z`. -/
@[simp, grind =] theorem triAugParamScalarField_inl (N : Hypernetwork V H) (ι : Fin 3 → V)
    (G : N.ScalarParamResponseFamily) (F : TriAuxFn) (x : V → ℝ) (z : Fin 3 → ℝ) (lam : ℝ)
    (v : V) :
    triAugParamScalarField N ι G F (Sum.elim x z) lam (Sum.inl v) =
      N.paramScalarField G x lam v := by rfl

/-- First auxiliary component (`Sum.inr 0`) of `triAugParamScalarField` on `Sum.elim x z`. -/
@[simp, grind =] theorem triAugParamScalarField_inr_zero (N : Hypernetwork V H) (ι : Fin 3 → V)
    (G : N.ScalarParamResponseFamily) (F : TriAuxFn) (x : V → ℝ) (z : Fin 3 → ℝ) (lam : ℝ) :
    triAugParamScalarField N ι G F (Sum.elim x z) lam (Sum.inr 0) =
      F (z 0, ((x (ι 0), x (ι 1)), (x (ι 1), x (ι 2)), (x (ι 2), x (ι 0))), lam) := by
  rw [triAugParamScalarField_def, paramScalarField_apply]
  dsimp only [triAugParamResponse, triExtractAuxLoop, triExtractAuxPairs]
  simp only [triAug_edgeState_loop, triAug_edgeState_pair]; rfl

/-- Second auxiliary component (`Sum.inr 1`) of `triAugParamScalarField` on `Sum.elim x z`. -/
@[simp, grind =] theorem triAugParamScalarField_inr_one (N : Hypernetwork V H) (ι : Fin 3 → V)
    (G : N.ScalarParamResponseFamily) (F : TriAuxFn) (x : V → ℝ) (z : Fin 3 → ℝ) (lam : ℝ) :
    triAugParamScalarField N ι G F (Sum.elim x z) lam (Sum.inr 1) =
      F (z 1, ((x (ι 0), x (ι 2)), (x (ι 1), x (ι 0)), (x (ι 2), x (ι 1))), lam) := by
  rw [triAugParamScalarField_def, paramScalarField_apply]
  dsimp only [triAugParamResponse, triExtractAuxLoop, triExtractAuxPairs]
  simp only [triAug_edgeState_loop, triAug_edgeState_pair]; rfl

/-- Third auxiliary component (`Sum.inr 2`) of `triAugParamScalarField` on `Sum.elim x z`. -/
@[simp, grind =] theorem triAugParamScalarField_inr_two (N : Hypernetwork V H) (ι : Fin 3 → V)
    (G : N.ScalarParamResponseFamily) (F : TriAuxFn) (x : V → ℝ) (z : Fin 3 → ℝ) (lam : ℝ) :
    triAugParamScalarField N ι G F (Sum.elim x z) lam (Sum.inr 2) =
      F (z 2, ((x (ι 0), x (ι 1)), (x (ι 1), x (ι 0)), (x (ι 0), x (ι 0))), lam) := by
  rw [triAugParamScalarField_def, paramScalarField_apply]
  dsimp only [triAugParamResponse, triExtractAuxLoop, triExtractAuxPairs]
  simp only [triAug_edgeState_loop, triAug_edgeState_pair]; rfl

/-- Exact component decomposition of `triAugParamScalarField N ι G F` on `Sum.elim x z`. -/
theorem triAugParamScalarField_components (N : Hypernetwork V H) (ι : Fin 3 → V)
    (G : N.ScalarParamResponseFamily) (F : TriAuxFn) (x : V → ℝ) (z : Fin 3 → ℝ) (lam : ℝ) :
    (∀ v : V, triAugParamScalarField N ι G F (Sum.elim x z) lam (Sum.inl v) =
      N.paramScalarField G x lam v) ∧
    triAugParamScalarField N ι G F (Sum.elim x z) lam (Sum.inr 0) =
      F (z 0, ((x (ι 0), x (ι 1)), (x (ι 1), x (ι 2)), (x (ι 2), x (ι 0))), lam) ∧
    triAugParamScalarField N ι G F (Sum.elim x z) lam (Sum.inr 1) =
      F (z 1, ((x (ι 0), x (ι 2)), (x (ι 1), x (ι 0)), (x (ι 2), x (ι 1))), lam) ∧
    triAugParamScalarField N ι G F (Sum.elim x z) lam (Sum.inr 2) =
      F (z 2, ((x (ι 0), x (ι 1)), (x (ι 1), x (ι 0)), (x (ι 0), x (ι 0))), lam) := by
  exact ⟨triAugParamScalarField_inl N ι G F x z lam,
    triAugParamScalarField_inr_zero N ι G F x z lam,
    triAugParamScalarField_inr_one N ι G F x z lam,
    triAugParamScalarField_inr_two N ι G F x z lam⟩

private theorem triApply_cast_of_eq {V' H' : Type*} {N' : Hypernetwork V' H'} {w : V'}
    (U : N'.ScalarInput w) {e₁ e₂ : N'.IncomingEdge w} (heq : e₁ = e₂)
    {m : ℕ} (hm₁ : m = N'.order e₁.1) (hm₂ : m = N'.order e₂.1) (j : Fin m) :
    U e₁ (j.cast hm₁) = U e₂ (j.cast hm₂) := by subst heq; rfl

private def triUnInr {B : Type*} : ∀ x : Unit ⊕ B, x ≠ Sum.inl () → B
  | Sum.inr b, _ => b | Sum.inl (), h => False.elim (h rfl)

private theorem tri_sum_inr_unInr {B : Type*} : ∀ (x : Unit ⊕ B) (hx : x ≠ Sum.inl ()),
    Sum.inr (triUnInr x hx) = x
  | Sum.inl (), hx => False.elim (hx rfl) | Sum.inr _, _ => rfl

private def triRestrictPermEquiv (β : Unit ⊕ Fin 3 ≃ Unit ⊕ Fin 3)
    (hloop : β (Sum.inl ()) = Sum.inl ()) : Equiv.Perm (Fin 3) where
  toFun a := triUnInr (β (Sum.inr a)) fun h ↦ nomatch β.injective (h.trans hloop.symm)
  invFun b := triUnInr (β.symm (Sum.inr b)) fun h ↦ by
    have hsymm : β.symm (Sum.inl ()) = Sum.inl () := β.symm_apply_eq.mpr hloop.symm
    nomatch β.symm.injective (h.trans hsymm.symm)
  left_inv a := Sum.inr.inj <| by rw [tri_sum_inr_unInr, tri_sum_inr_unInr, β.symm_apply_apply]
  right_inv b := Sum.inr.inj <| by rw [tri_sum_inr_unInr, tri_sum_inr_unInr, β.apply_symm_apply]

private theorem pairSymmetric_perm_three {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ}
    (hF : IsFirstExPairSymmetric F) (Y : ℝ) (P : Fin 3 → ℝ × ℝ) (τ : Equiv.Perm (Fin 3)) :
    F (Y, (P (τ 0), P (τ 1), P (τ 2))) = F (Y, (P 0, P 1, P 2)) := by
  have h12 := fun a b c ↦ (isFirstExPairSymmetric_iff.mp hF Y a b c).1
  have h23 := fun a b c ↦ (isFirstExPairSymmetric_iff.mp hF Y a b c).2
  have h13 : ∀ a b c, F (Y, (c, b, a)) = F (Y, (a, b, c)) := fun a b c ↦
    (h12 b c a).trans ((h23 b a c).trans (h12 a b c))
  have h_vals : (τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 2) ∨ (τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 2) ∨
      (τ 0 = 2 ∧ τ 1 = 1 ∧ τ 2 = 0) ∨ (τ 0 = 0 ∧ τ 1 = 2 ∧ τ 2 = 1) ∨
      (τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0) ∨ (τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1) := by fin_cases τ <;> decide
  rcases h_vals with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · rw [h0, h1, h2]
  · rw [h0, h1, h2]; exact h12 (P 0) (P 1) (P 2)
  · rw [h0, h1, h2]; exact h13 (P 0) (P 1) (P 2)
  · rw [h0, h1, h2]; exact h23 (P 0) (P 1) (P 2)
  · rw [h0, h1, h2]; exact (h23 (P 1) (P 0) (P 2)).trans (h12 (P 0) (P 1) (P 2))
  · rw [h0, h1, h2]; exact (h12 (P 0) (P 2) (P 1)).trans (h23 (P 0) (P 1) (P 2))

/-- Bijection symmetry of `triAugParamResponse N ι G F` whenever `G` is symmetric on `N` and `F` is
pair-symmetric at every parameter `lam : ℝ`. -/
theorem isParamScalarSymmetricResponse_triAugParamResponse
    {N : Hypernetwork V H} {vRel : Setoid V} {hRel : Setoid H}
    (hcons : N.IsTypeConsistent vRel hRel) {ι : Fin 3 → V} (hι : ∀ i j : Fin 3, vRel (ι i) (ι j))
    {G : N.ScalarParamResponseFamily} (hG : N.IsParamScalarSymmetricResponse vRel hRel hcons G)
    {F : TriAuxFn} (hF : ∀ lam : ℝ, IsFirstExPairSymmetric (fun p ↦ F (p.1, p.2, lam))) :
    (N.triAugmented ι).IsParamScalarSymmetricResponse (triAugVRel vRel) (triAugHRel hRel)
      (isTypeConsistent_triAugmented hcons hι) (triAugParamResponse N ι G F) := by
  let hcons' := isTypeConsistent_triAugmented hcons hι
  rw [isParamScalarSymmetricResponse_iff]; rintro (v | s) (w | s') huv
  · intro α hα U lam
    let α₀ : N.IncomingEdge v ≃ N.IncomingEdge w :=
      (triAugCoreIncomingEquiv N ι v).trans (α.trans (triAugCoreIncomingEquiv N ι w).symm)
    have hα₀_apply : ∀ h,
        α (triAugCoreIncomingEquiv N ι v h) = triAugCoreIncomingEquiv N ι w (α₀ h) :=
      fun h ↦ by simp [α₀]
    have hα₀ : ∀ h : N.IncomingEdge v, hRel h.1 (α₀ h).1 := fun h ↦ by
      have hrel := hα (triAugCoreIncomingEquiv N ι v h); rwa [hα₀_apply h] at hrel
    have hpull : triExtractCoreInput N ι v (pullbackScalarInput hcons' α hα U) =
        pullbackScalarInput hcons α₀ hα₀ (triExtractCoreInput N ι w U) :=
      funext fun h ↦ funext fun i ↦
        triApply_cast_of_eq U (hα₀_apply h) (hcons'.order_eq (hα _)) (hcons.order_eq (hα₀ h)) i
    change G w (triExtractCoreInput N ι w U, lam) =
      G v (triExtractCoreInput N ι v (pullbackScalarInput hcons' α hα U), lam)
    rw [hpull]
    exact isParamScalarSymmetricResponse_iff.mp hG huv α₀ hα₀ (triExtractCoreInput N ι w U) lam
  · exact False.elim huv
  · exact False.elim huv
  · intro α hα U lam
    have hl : α ⟨Sum.inr (Sum.inl s), rfl⟩ = ⟨Sum.inr (Sum.inl s'), rfl⟩ := by
      have hrel := hα ⟨Sum.inr (Sum.inl s), rfl⟩
      rcases htarget : α ⟨Sum.inr (Sum.inl s), rfl⟩ with ⟨h | (t | p), ht⟩
      · rw [htarget] at hrel; exact False.elim hrel
      · obtain rfl : t = s' := Sum.inr.inj ht; rfl
      · rw [htarget] at hrel; exact False.elim hrel
    let β : Unit ⊕ Fin 3 ≃ Unit ⊕ Fin 3 :=
      (triAugAuxIncomingEquiv N ι s).trans (α.trans (triAugAuxIncomingEquiv N ι s').symm)
    have hβ_loop : β (Sum.inl ()) = Sum.inl () := by
      change (triAugAuxIncomingEquiv N ι s').symm (α (triAugAuxIncomingEquiv N ι s (Sum.inl ()))) =
        Sum.inl ()
      rw [triAugAuxIncomingEquiv_inl, hl, triAugAuxIncomingEquiv_symm_inl]
    let τ : Equiv.Perm (Fin 3) := triRestrictPermEquiv β hβ_loop
    have hτ_edge : ∀ c : Fin 3,
        α ⟨Sum.inr (Sum.inr (s, c)), rfl⟩ = ⟨Sum.inr (Sum.inr (s', τ c)), rfl⟩ := fun c ↦ by
      have hr : Sum.inr (τ c) = β (Sum.inr c) := tri_sum_inr_unInr _ _
      have heq : (triAugAuxIncomingEquiv N ι s').symm (α ⟨Sum.inr (Sum.inr (s, c)), rfl⟩) =
          (triAugAuxIncomingEquiv N ι s').symm ⟨Sum.inr (Sum.inr (s', τ c)), rfl⟩ := hr.symm
      exact (triAugAuxIncomingEquiv N ι s').symm.injective heq
    have hloop_eq : triExtractAuxLoop N ι s (pullbackScalarInput hcons' α hα U) =
        triExtractAuxLoop N ι s' U :=
      triApply_cast_of_eq U hl (hcons'.order_eq (hα _)) rfl ⟨0, Nat.zero_lt_one⟩
    let j0 : Fin 2 := ⟨0, Nat.zero_lt_two⟩
    let j1 : Fin 2 := ⟨1, Nat.one_lt_two⟩
    let P : Fin 3 → ℝ × ℝ := fun c ↦
      (U ⟨Sum.inr (Sum.inr (s', c)), rfl⟩ j0, U ⟨Sum.inr (Sum.inr (s', c)), rfl⟩ j1)
    have hpair_c : ∀ (c : Fin 3) (j : Fin 2),
        (pullbackScalarInput hcons' α hα U) ⟨Sum.inr (Sum.inr (s, c)), rfl⟩ j =
          U ⟨Sum.inr (Sum.inr (s', τ c)), rfl⟩ j := fun c j ↦
      triApply_cast_of_eq U (hτ_edge c) (hcons'.order_eq (hα _)) rfl j
    have hpairs_eq : triExtractAuxPairs N ι s (pullbackScalarInput hcons' α hα U) =
        (P (τ 0), P (τ 1), P (τ 2)) := by
      dsimp only [triExtractAuxPairs, P, j0, j1]; simp only [hpair_c]
    change F (triExtractAuxLoop N ι s' U, (P 0, P 1, P 2), lam) =
      F (triExtractAuxLoop N ι s (pullbackScalarInput hcons' α hα U),
        triExtractAuxPairs N ι s (pullbackScalarInput hcons' α hα U), lam)
    rw [hloop_eq, hpairs_eq]
    exact (pairSymmetric_perm_three (hF lam) (triExtractAuxLoop N ι s' U) P τ).symm

/-- Joint `ContDiff ℝ ∞` smoothness of `triAugParamResponse N ι G F` from smooth `G` and `F`. -/
theorem isSmoothParamScalarResponse_triAugParamResponse [Fintype H]
    {N : Hypernetwork V H} (ι : Fin 3 → V)
    {G : N.ScalarParamResponseFamily} (hG : N.IsSmoothParamScalarResponse G)
    {F : TriAuxFn} (hF : ContDiff ℝ ∞ F) :
    (N.triAugmented ι).IsSmoothParamScalarResponse (triAugParamResponse N ι G F) := by
  classical
  rw [isSmoothParamScalarResponse_iff]; rintro (v | s)
  · refine (hG.contDiff v).comp (ContDiff.prodMk
      (contDiff_pi.mpr fun h ↦ contDiff_pi.mpr fun i ↦
        (contDiff_apply ℝ (fun _ : Fin _ ↦ ℝ) i).comp ?_) contDiff_snd)
    exact (contDiff_apply ℝ (fun e : (N.triAugmented ι).IncomingEdge (Sum.inl v) ↦
      Fin ((N.triAugmented ι).order e.1) → ℝ) (triAugCoreIncomingEquiv N ι v h)).comp contDiff_fst
  · have hloop : ContDiff ℝ ∞
        (fun p : (N.triAugmented ι).ScalarInput (Sum.inr s) × ℝ ↦ triExtractAuxLoop N ι s p.1) :=
      (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) ⟨0, Nat.zero_lt_one⟩).comp
        ((contDiff_apply ℝ (fun e : (N.triAugmented ι).IncomingEdge (Sum.inr s) ↦
          Fin ((N.triAugmented ι).order e.1) → ℝ) ⟨Sum.inr (Sum.inl s), rfl⟩).comp contDiff_fst)
    have hslot : ∀ (c : Fin 3) (j : Fin 2), ContDiff ℝ ∞
        (fun p : (N.triAugmented ι).ScalarInput (Sum.inr s) × ℝ ↦
          p.1 ⟨Sum.inr (Sum.inr (s, c)), rfl⟩ j) := fun c j ↦
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) j).comp
        ((contDiff_apply ℝ (fun e : (N.triAugmented ι).IncomingEdge (Sum.inr s) ↦
          Fin ((N.triAugmented ι).order e.1) → ℝ) ⟨Sum.inr (Sum.inr (s, c)), rfl⟩).comp
          contDiff_fst)
    let j0 : Fin 2 := ⟨0, Nat.zero_lt_two⟩
    let j1 : Fin 2 := ⟨1, Nat.one_lt_two⟩
    have hpairs : ContDiff ℝ ∞
        (fun p : (N.triAugmented ι).ScalarInput (Sum.inr s) × ℝ ↦ triExtractAuxPairs N ι s p.1) :=
      ((hslot 0 j0).prodMk (hslot 0 j1)).prodMk
        (((hslot 1 j0).prodMk (hslot 1 j1)).prodMk ((hslot 2 j0).prodMk (hslot 2 j1)))
    exact hF.comp (hloop.prodMk (hpairs.prodMk contDiff_snd))

/-- Parametric admissibility of `triAugParamScalarField N ι G F` on `N.triAugmented ι`. -/
theorem isAdmissibleParamScalarField_triAugParamScalarField [Fintype H]
    {N : Hypernetwork V H} {vRel : Setoid V} {hRel : Setoid H}
    (hcons : N.IsTypeConsistent vRel hRel) {ι : Fin 3 → V} (hι : ∀ i j : Fin 3, vRel (ι i) (ι j))
    {G : N.ScalarParamResponseFamily} (hG_sym : N.IsParamScalarSymmetricResponse vRel hRel hcons G)
    (hG_smooth : N.IsSmoothParamScalarResponse G)
    {F : TriAuxFn} (hF_sym : ∀ lam : ℝ, IsFirstExPairSymmetric (fun p ↦ F (p.1, p.2, lam)))
    (hF_smooth : ContDiff ℝ ∞ F) :
    (N.triAugmented ι).IsAdmissibleParamScalarField (triAugVRel vRel) (triAugHRel hRel)
      (isTypeConsistent_triAugmented hcons hι) (triAugParamScalarField N ι G F) := by
  exact ⟨triAugParamResponse N ι G F,
    isParamScalarSymmetricResponse_triAugParamResponse hcons hι hG_sym hF_sym,
    isSmoothParamScalarResponse_triAugParamResponse ι hG_smooth hF_smooth, rfl⟩

/-- Auxiliary fiber response map `Fin 3 → (V → ℝ) × ℝ → ℝ` describing the three decoupled auxiliary
ODEs of `triAugParamScalarField N ι G F` at fixed parameter `lam : ℝ`. -/
def triAugFiberMap (ι : Fin 3 → V) (F : TriAuxFn) (lam : ℝ) (s : Fin 3) (q : (V → ℝ) × ℝ) : ℝ :=
  F (q.2,
    ((q.1 (ι (triAugPairIdx s 0 0)), q.1 (ι (triAugPairIdx s 0 1))),
     (q.1 (ι (triAugPairIdx s 1 0)), q.1 (ι (triAugPairIdx s 1 1))),
     (q.1 (ι (triAugPairIdx s 2 0)), q.1 (ι (triAugPairIdx s 2 1)))), lam)

/-- Evaluation of `triAugFiberMap` at a general index `s : Fin 3`. -/
theorem triAugFiberMap_apply (ι : Fin 3 → V) (F : TriAuxFn) (lam : ℝ)
    (s : Fin 3) (x : V → ℝ) (y : ℝ) :
    triAugFiberMap ι F lam s (x, y) =
      F (y,
        ((x (ι (triAugPairIdx s 0 0)), x (ι (triAugPairIdx s 0 1))),
         (x (ι (triAugPairIdx s 1 0)), x (ι (triAugPairIdx s 1 1))),
         (x (ι (triAugPairIdx s 2 0)), x (ι (triAugPairIdx s 2 1)))), lam) := by rfl

/-- Evaluation of `triAugFiberMap` at `s = 0`. -/
@[simp, grind =] theorem triAugFiberMap_zero (ι : Fin 3 → V) (F : TriAuxFn) (lam : ℝ)
    (x : V → ℝ) (y : ℝ) :
    triAugFiberMap ι F lam 0 (x, y) =
      F (y, ((x (ι 0), x (ι 1)), (x (ι 1), x (ι 2)), (x (ι 2), x (ι 0))), lam) := by rfl

/-- Evaluation of `triAugFiberMap` at `s = 1`. -/
@[simp, grind =] theorem triAugFiberMap_one (ι : Fin 3 → V) (F : TriAuxFn) (lam : ℝ)
    (x : V → ℝ) (y : ℝ) :
    triAugFiberMap ι F lam 1 (x, y) =
      F (y, ((x (ι 0), x (ι 2)), (x (ι 1), x (ι 0)), (x (ι 2), x (ι 1))), lam) := by rfl

/-- Evaluation of `triAugFiberMap` at `s = 2`. -/
@[simp, grind =] theorem triAugFiberMap_two (ι : Fin 3 → V) (F : TriAuxFn) (lam : ℝ)
    (x : V → ℝ) (y : ℝ) :
    triAugFiberMap ι F lam 2 (x, y) =
      F (y, ((x (ι 0), x (ι 1)), (x (ι 1), x (ι 0)), (x (ι 0), x (ι 0))), lam) := by rfl

/-- Decoupled fiber cascade equivalence for `triAugParamScalarField`: on a finite hypernetwork `N`,
an equilibrium `Sum.elim xStar zStar` with nonzero vertical fiber derivatives is locally
asymptotically stable if and only if `xStar` is locally asymptotically stable on `N` and all three
vertical fiber derivatives are strictly negative. -/
theorem isAsympStableEquilibrium_triAugParamScalarField_iff [Fintype V] [Fintype H]
    {N : Hypernetwork V H} {ι : Fin 3 → V} {G : N.ScalarParamResponseFamily} {F : TriAuxFn}
    {xStar : V → ℝ} {zStar : Fin 3 → ℝ} {lam : ℝ}
    (hG_smooth : N.IsSmoothParamScalarResponse G) (hF_smooth : ContDiff ℝ ∞ F)
    (hx0 : N.paramScalarField G xStar lam = 0)
    (hz0 : ∀ s : Fin 3, triAugFiberMap ι F lam s (xStar, zStar s) = 0)
    (hderiv : ∀ s : Fin 3, deriv (fun y ↦ triAugFiberMap ι F lam s (xStar, y)) (zStar s) ≠ 0) :
    ODE.IsAsympStableEquilibrium (fun w ↦ triAugParamScalarField N ι G F w lam)
        (Sum.elim xStar zStar) ↔
      ODE.IsAsympStableEquilibrium (fun x ↦ N.paramScalarField G x lam) xStar ∧
        ∀ s : Fin 3, deriv (fun y ↦ triAugFiberMap ι F lam s (xStar, y)) (zStar s) < 0 := by
  let e := triAugStateEquiv V
  have hconj_fun : (fun q ↦ e (triAugParamScalarField N ι G F (e.symm q) lam)) =
      ODE.decoupledCascade (fun x ↦ N.paramScalarField G x lam) (triAugFiberMap ι F lam) := by
    ext q : 1; ext1
    · ext v; simp [e]
    · ext s
      fin_cases s
      · change (e (triAugParamScalarField N ι G F (e.symm q) lam)).2 0 =
          (ODE.decoupledCascade _ (triAugFiberMap ι F lam) q).2 0
        simp [e]
      · change (e (triAugParamScalarField N ι G F (e.symm q) lam)).2 1 =
          (ODE.decoupledCascade _ (triAugFiberMap ι F lam) q).2 1
        simp [e]
      · change (e (triAugParamScalarField N ι G F (e.symm q) lam)).2 2 =
          (ODE.decoupledCascade _ (triAugFiberMap ι F lam) q).2 2
        simp [e]
  have hpt : e (Sum.elim xStar zStar) = (xStar, zStar) := by simp [e]
  rw [← ODE.isAsympStableEquilibrium_conj_iff e, hconj_fun, hpt]
  have hg_c1 : ContDiff ℝ 1 (fun x ↦ N.paramScalarField G x lam) :=
    ((hG_smooth.slice lam).contDiff_scalarField).of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  have hh_c1 : ∀ s : Fin 3, ContDiff ℝ 1 (triAugFiberMap ι F lam s) := fun s ↦ by
    have hval : ∀ i : Fin 3, ContDiff ℝ ∞ (fun q : (V → ℝ) × ℝ ↦ q.1 (ι i)) := fun i ↦
      (contDiff_apply ℝ (fun _ : V ↦ ℝ) (ι i)).comp contDiff_fst
    have hp : ContDiff ℝ ∞ (fun q : (V → ℝ) × ℝ ↦
        ((q.1 (ι (triAugPairIdx s 0 0)), q.1 (ι (triAugPairIdx s 0 1))),
         (q.1 (ι (triAugPairIdx s 1 0)), q.1 (ι (triAugPairIdx s 1 1))),
         (q.1 (ι (triAugPairIdx s 2 0)), q.1 (ι (triAugPairIdx s 2 1))))) :=
      ((hval (triAugPairIdx s 0 0)).prodMk (hval (triAugPairIdx s 0 1))).prodMk
        (((hval (triAugPairIdx s 1 0)).prodMk (hval (triAugPairIdx s 1 1))).prodMk
          ((hval (triAugPairIdx s 2 0)).prodMk (hval (triAugPairIdx s 2 1))))
    have hsm : ContDiff ℝ ∞ (triAugFiberMap ι F lam s) :=
      hF_smooth.comp (contDiff_snd.prodMk (hp.prodMk contDiff_const))
    exact hsm.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  exact ODE.isAsympStableEquilibrium_decoupledCascade_iff hg_c1 hh_c1 hx0 hz0 hderiv

end TriAugmented

/-! ### 2. General IFT Slope-Propagation & Asynchrony-Order Increment -/

section SlopePropagationAndOrderIncrement

/-- First-order slope $\frac{-(b + c)(D_0 + D_1 + D_2) - d}{a}$ of the reluctant auxiliary pair
$(z_0(\lambda), z_1(\lambda))$. -/
noncomputable def triAuxSlopeZero (a b c d D₀ D₁ D₂ : ℝ) : ℝ :=
  (-(b + c) * (D₀ + D₁ + D₂) - d) / a

/-- Definitional equality for `triAuxSlopeZero`. -/
theorem triAuxSlopeZero_def (a b c d D₀ D₁ D₂ : ℝ) :
    triAuxSlopeZero a b c d D₀ D₁ D₂ = (-(b + c) * (D₀ + D₁ + D₂) - d) / a := by rfl

/-- First-order slope $\frac{-(b + c)(2 D_0 + D_1) - d}{a}$ of the third auxiliary node
$z_2(\lambda)$. -/
noncomputable def triAuxSlopeTwo (a b c d D₀ D₁ : ℝ) : ℝ :=
  (-(b + c) * (2 * D₀ + D₁) - d) / a

/-- Definitional equality for `triAuxSlopeTwo`. -/
theorem triAuxSlopeTwo_def (a b c d D₀ D₁ : ℝ) :
    triAuxSlopeTwo a b c d D₀ D₁ = (-(b + c) * (2 * D₀ + D₁) - d) / a := by rfl

/-- When $a \neq 0$, $b + c \neq 0$, and $D_0 \neq D_2$, the auxiliary slopes
`triAuxSlopeZero a b c d D₀ D₁ D₂` and `triAuxSlopeTwo a b c d D₀ D₁` are strictly distinct. -/
theorem triAuxSlopeZero_ne_triAuxSlopeTwo {a b c d D₀ D₁ D₂ : ℝ}
    (ha : a ≠ 0) (hbc : b + c ≠ 0) (hD : D₀ ≠ D₂) :
    triAuxSlopeZero a b c d D₀ D₁ D₂ ≠ triAuxSlopeTwo a b c d D₀ D₁ := by
  intro heq
  have hdiff : triAuxSlopeZero a b c d D₀ D₁ D₂ - triAuxSlopeTwo a b c d D₀ D₁ = 0 :=
    sub_eq_zero.mpr heq
  rw [triAuxSlopeZero_def, triAuxSlopeTwo_def] at hdiff
  have hnum : -(b + c) * (D₂ - D₀) = 0 := by
    have hmul := congr_arg (· * a) hdiff
    rw [sub_mul, div_mul_cancel₀ _ ha, div_mul_cancel₀ _ ha] at hmul; linarith
  rcases mul_eq_zero.mp hnum with hbc0 | hD0
  · exact hbc (neg_eq_zero.mp hbc0)
  · exact hD (sub_eq_zero.mp hD0).symm

/-- **Three-node implicit-function-theorem slope-propagation theorem**:
for any smooth pair-symmetric auxiliary response `F` with `F(0, 0, 0) = 0`, linear Taylor
coefficients `(a, b, c, d)` satisfying `a ≠ 0` and `b + c ≠ 0`, and any smooth three-node branch
`x : ℝ → Fin 3 → ℝ` (`x 0 = 0`) with derivatives `(D₀, D₁, D₂)` at `0` satisfying `D₀ ≠ D₂`, there
exists a locally smooth three-node auxiliary branch `y : ℝ → Fin 3 → ℝ` solving all three auxiliary
steady-state equations near `0` whose first two coordinates share slope
`E₀ = triAuxSlopeZero a b c d D₀ D₁ D₂`, whose third coordinate has slope
`E₂ = triAuxSlopeTwo a b c d D₀ D₁`, and for which `E₀ ≠ E₂`. -/
theorem exists_triAuxBranch_of_a_ne_zero
    {F : TriAuxFn} {a b c d D₀ D₁ D₂ : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hF_smooth : ContDiff ℝ ∞ F) (hF0 : F (0, ((0, 0), (0, 0), (0, 0)), 0) = 0)
    (hF_sym : ∀ lam : ℝ, IsFirstExPairSymmetric (fun p ↦ F (p.1, p.2, lam)))
    (hF_lin : HasFirstExAuxLinearPart F a b c d) (ha : a ≠ 0) (hbc : b + c ≠ 0)
    (hx0 : x 0 = 0) (hx_sm : ContDiff ℝ ∞ x)
    (hx₀_d : HasDerivAt (fun lam ↦ x lam 0) D₀ 0)
    (hx₁_d : HasDerivAt (fun lam ↦ x lam 1) D₁ 0)
    (hx₂_d : HasDerivAt (fun lam ↦ x lam 2) D₂ 0) (hD : D₀ ≠ D₂) :
    triAuxSlopeZero a b c d D₀ D₁ D₂ ≠ triAuxSlopeTwo a b c d D₀ D₁ ∧
      ∃ y : ℝ → Fin 3 → ℝ, y 0 = 0 ∧
        (∀ s : Fin 3, ContDiffAt ℝ ∞ (fun lam ↦ y lam s) 0) ∧
        (∀ᶠ lam in 𝓝 0,
          F (y lam 0, ((x lam 0, x lam 1), (x lam 1, x lam 2), (x lam 2, x lam 0)), lam) = 0 ∧
          F (y lam 1, ((x lam 0, x lam 2), (x lam 1, x lam 0), (x lam 2, x lam 1)), lam) = 0 ∧
          F (y lam 2, ((x lam 0, x lam 1), (x lam 1, x lam 0), (x lam 0, x lam 0)), lam) = 0) ∧
        ((fun lam ↦ y lam 0 - triAuxSlopeZero a b c d D₀ D₁ D₂ * lam) =O[𝓝 0]
          fun lam ↦ lam ^ 2) ∧
        ((fun lam ↦ y lam 1 - triAuxSlopeZero a b c d D₀ D₁ D₂ * lam) =O[𝓝 0]
          fun lam ↦ lam ^ 2) ∧
        ((fun lam ↦ y lam 2 - triAuxSlopeTwo a b c d D₀ D₁ * lam) =O[𝓝 0]
          fun lam ↦ lam ^ 2) := by
  have hxi : ∀ i : Fin 3, ContDiff ℝ ∞ (fun lam ↦ x lam i) := fun i ↦
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp hx_sm
  obtain ⟨y₀, y₁, hy₀0, hy₁0, hy₀_sm, hy₁_sm, hev01, hy₀_O, hy₁_O, _⟩ :=
    exists_auxReluctantBranch_of_a_ne_zero hF_smooth hF0 hF_sym hF_lin ha
      (hxi 0) (hxi 1) (hxi 2) (congr_fun hx0 0) (congr_fun hx0 1) (congr_fun hx0 2)
      hx₀_d hx₁_d hx₂_d
  obtain ⟨y₂, _, hy₂0, _, hy₂_sm, _, hev2, hy₂_O, _, _⟩ :=
    exists_auxReluctantBranch_of_a_ne_zero hF_smooth hF0 hF_sym hF_lin ha
      (hxi 0) (hxi 1) (hxi 0) (congr_fun hx0 0) (congr_fun hx0 1) (congr_fun hx0 0)
      hx₀_d hx₁_d hx₀_d
  let y : ℝ → Fin 3 → ℝ := fun lam ↦ ![y₀ lam, y₁ lam, y₂ lam]
  refine ⟨triAuxSlopeZero_ne_triAuxSlopeTwo ha hbc hD, y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext s; fin_cases s <;> simp [y, hy₀0, hy₁0, hy₂0]
  · intro s; fin_cases s <;> simpa [y]
  · filter_upwards [hev01, hev2] with lam h01 h2
    exact ⟨h01.1, h01.2, h2.1⟩
  · exact hy₀_O.congr' (Eventually.of_forall fun lam ↦ by dsimp [y, triAuxSlopeZero])
      EventuallyEq.rfl
  · exact hy₁_O.congr' (Eventually.of_forall fun lam ↦ by dsimp [y, triAuxSlopeZero])
      EventuallyEq.rfl
  · exact hy₂_O.congr' (Eventually.of_forall fun lam ↦ by dsimp [y, triAuxSlopeTwo]; ring)
      EventuallyEq.rfl

private theorem hasDerivAt_zero_of_sub_linear_isBigO_sq {u : ℝ → ℝ} {D : ℝ}
    (hu0 : u 0 = 0) (hO : (fun lam ↦ u lam - D * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) :
    HasDerivAt u D 0 := by
  rw [hasDerivAt_iff_isLittleO]
  have hsq_o : (fun lam : ℝ ↦ lam ^ 2) =o[𝓝 0] (fun lam : ℝ ↦ lam - 0) := by
    refine isLittleO_iff_tendsto'
      (Eventually.of_forall fun _ h0 ↦ by simp [sub_eq_zero.mp h0]) |>.mpr ?_
    exact tendsto_id.congr' (Eventually.of_forall fun lam ↦ by
      by_cases h0 : lam = 0 <;> simp [h0, sq, mul_div_cancel_right₀])
  exact (hO.trans_isLittleO hsq_o).congr'
    (Eventually.of_forall fun lam ↦ by simp [hu0, smul_eq_mul, mul_comm]) EventuallyEq.rfl

/-- Any function $w : \mathbb{R} \to \mathbb{R}$ with $w(\lambda) - C \lambda = O(\lambda^2)$ near
$0$ and nonzero linear coefficient $C \neq 0$ has leading asymptotic power $w(\lambda) \sim \lambda$
(`HasAsymptoticPower w 1`) as $\lambda \to 0^+$. -/
theorem hasAsymptoticPower_one_of_sub_linear_isBigO_sq {w : ℝ → ℝ} {C : ℝ}
    (hC : C ≠ 0) (hO : (fun lam ↦ w lam - C * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) :
    HasAsymptoticPower w 1 := by
  have hO' : (fun lam ↦ w lam - C * lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ 2) :=
    hO.mono nhdsWithin_le_nhds
  have hsq_o : (fun lam : ℝ ↦ lam ^ 2) =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ (1 : ℝ)) := by
    refine isLittleO_of_tendsto'
      (eventually_mem_nhdsWithin.mono fun lam (hlam : 0 < lam) h0 ↦
        absurd h0 (Real.rpow_pos_of_pos hlam 1).ne') ?_
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
      (eventually_mem_nhdsWithin.mono fun lam (hlam : 0 < lam) ↦ by
        simp only [id_eq, Real.rpow_one, sq, mul_div_cancel_right₀ _ hlam.ne'])
  refine ⟨C, hC, (hO'.trans_isLittleO hsq_o).congr' ?_ EventuallyEq.rfl⟩
  exact eventually_mem_nhdsWithin.mono fun lam (_ : 0 < lam) ↦ by dsimp only; rw [Real.rpow_one]

/-- **Asynchrony-order increment for a reluctant three-node branch**:
if `u : ℝ → Fin 3 → ℝ` satisfies `u_0(λ) = E₀ λ + O(λ^2)`, `u_1(λ) = E₀ λ + O(λ^2)`, and
`u_2(λ) = E₂ λ + O(λ^2)` with `E₀ ≠ E₂`, while `u_0(λ) - u_1(λ) ~ λ^p` with `1 < p`, then `u` is
fully synchrony-breaking with `pairOrder u 1 0 = p`, `pairOrder u 2 0 = 1`, `pairOrder u 2 1 = 1`,
and `asynchronyOrder u = p + 2`. -/
theorem asynchronyOrder_eq_add_two_of_reluctantTriple
    {u : ℝ → Fin 3 → ℝ} {E₀ E₂ p : ℝ}
    (hu₀ : (fun lam ↦ u lam 0 - E₀ * lam) =O[𝓝 0] fun lam ↦ lam ^ 2)
    (hu₁ : (fun lam ↦ u lam 1 - E₀ * lam) =O[𝓝 0] fun lam ↦ lam ^ 2)
    (hu₂ : (fun lam ↦ u lam 2 - E₂ * lam) =O[𝓝 0] fun lam ↦ lam ^ 2)
    (hE : E₀ ≠ E₂) (hp : 1 < p)
    (h01 : HasAsymptoticPower (fun lam ↦ u lam 0 - u lam 1) p) :
    IsFullySyncBreaking u ∧
      pairOrder u 1 0 = p ∧ pairOrder u 2 0 = 1 ∧ pairOrder u 2 1 = 1 ∧
      asynchronyOrder u = p + 2 ∧
      HasAsymptoticPower
        (fun lam ↦ (u lam 1 - u lam 0) * (u lam 2 - u lam 0) * (u lam 2 - u lam 1)) (p + 2) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h10_pow : HasAsymptoticPower (fun lam ↦ u lam 1 - u lam 0) p := by
    simpa only [neg_sub] using h01.neg
  have hE_sub : E₂ - E₀ ≠ 0 := sub_ne_zero.mpr hE.symm
  have h20_pow : HasAsymptoticPower (fun lam ↦ u lam 2 - u lam 0) 1 :=
    hasAsymptoticPower_one_of_sub_linear_isBigO_sq hE_sub
      ((hu₂.sub hu₀).congr' (Eventually.of_forall fun lam ↦ by ring) EventuallyEq.rfl)
  have h21_pow : HasAsymptoticPower (fun lam ↦ u lam 2 - u lam 1) 1 :=
    hasAsymptoticPower_one_of_sub_linear_isBigO_sq hE_sub
      ((hu₂.sub hu₁).congr' (Eventually.of_forall fun lam ↦ by ring) EventuallyEq.rfl)
  have hsync : IsFullySyncBreaking u := by
    rw [isFullySyncBreaking_iff]; intro i j hji
    fin_cases i <;> fin_cases j <;>
      first | exact ⟨p, hp_pos, h10_pow⟩ | exact ⟨1, zero_lt_one, h20_pow⟩ |
        exact ⟨1, zero_lt_one, h21_pow⟩ | exact absurd hji (by decide)
  have hp10 : pairOrder u 1 0 = p := pairOrder_eq_of_hasAsymptoticPower hp_pos h10_pow
  have hp20 : pairOrder u 2 0 = 1 := pairOrder_eq_of_hasAsymptoticPower zero_lt_one h20_pow
  have hp21 : pairOrder u 2 1 = 1 := pairOrder_eq_of_hasAsymptoticPower zero_lt_one h21_pow
  have hasync : asynchronyOrder u = p + 2 := by
    rw [asynchronyOrder_def, Fin.sum_univ_three]
    have hI0 : Finset.Iio (0 : Fin 3) = ∅ := by decide
    have hI1 : Finset.Iio (1 : Fin 3) = {0} := by decide
    have hI2 : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
    rw [hI0, hI1, hI2, Finset.sum_empty, Finset.sum_singleton,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), hp10, hp20, hp21]; ring
  have hvand : HasAsymptoticPower
      (fun lam ↦ (u lam 1 - u lam 0) * (u lam 2 - u lam 0) * (u lam 2 - u lam 1)) (p + 2) := by
    simpa [show p + 1 + 1 = p + 2 by ring] using (h10_pow.mul h20_pow).mul h21_pow
  exact ⟨hsync, hp10, hp20, hp21, hasync, hvand⟩

/-- **Inductive IFT and order-increment step**:
if a smooth three-node branch `u : ℝ → Fin 3 → ℝ` (`u 0 = 0`) has slopes `(E₀, E₀, E₂)` with
`E₀ ≠ E₂` and `u_0 - u_1 ~ λ^p` (`1 < p`), then `u` is fully synchrony-breaking of asynchrony
order `p + 2`, and for any smooth pair-symmetric `F` with `F(0, 0, 0) = 0`,
`HasFirstExAuxLinearPart F a b c d`, `a ≠ 0`, and `b + c ≠ 0`, the next-layer auxiliary system
admits a locally smooth solution `z : ℝ → Fin 3 → ℝ` (`z 0 = 0`) with slopes `(E'₀, E'₀, E'₂)`
satisfying `E'₀ ≠ E'₂`. -/
theorem exists_nextTriAuxBranch_step
    {F : TriAuxFn} {a b c d E₀ E₂ p : ℝ} {u : ℝ → Fin 3 → ℝ}
    (hF_smooth : ContDiff ℝ ∞ F) (hF0 : F (0, ((0, 0), (0, 0), (0, 0)), 0) = 0)
    (hF_sym : ∀ lam : ℝ, IsFirstExPairSymmetric (fun p ↦ F (p.1, p.2, lam)))
    (hF_lin : HasFirstExAuxLinearPart F a b c d) (ha : a ≠ 0) (hbc : b + c ≠ 0)
    (hu0 : u 0 = 0) (hu_sm : ContDiff ℝ ∞ u)
    (hu₀ : (fun lam ↦ u lam 0 - E₀ * lam) =O[𝓝 0] fun lam ↦ lam ^ 2)
    (hu₁ : (fun lam ↦ u lam 1 - E₀ * lam) =O[𝓝 0] fun lam ↦ lam ^ 2)
    (hu₂ : (fun lam ↦ u lam 2 - E₂ * lam) =O[𝓝 0] fun lam ↦ lam ^ 2)
    (hE : E₀ ≠ E₂) (hp : 1 < p)
    (h01 : HasAsymptoticPower (fun lam ↦ u lam 0 - u lam 1) p) :
    let E'₀ := triAuxSlopeZero a b c d E₀ E₀ E₂
    let E'₂ := triAuxSlopeTwo a b c d E₀ E₀
    IsFullySyncBreaking u ∧
      pairOrder u 1 0 = p ∧ pairOrder u 2 0 = 1 ∧ pairOrder u 2 1 = 1 ∧
      asynchronyOrder u = p + 2 ∧ E'₀ ≠ E'₂ ∧
      ∃ z : ℝ → Fin 3 → ℝ, z 0 = 0 ∧
        (∀ s : Fin 3, ContDiffAt ℝ ∞ (fun lam ↦ z lam s) 0) ∧
        (∀ᶠ lam in 𝓝 0,
          F (z lam 0, ((u lam 0, u lam 1), (u lam 1, u lam 2), (u lam 2, u lam 0)), lam) = 0 ∧
          F (z lam 1, ((u lam 0, u lam 2), (u lam 1, u lam 0), (u lam 2, u lam 1)), lam) = 0 ∧
          F (z lam 2, ((u lam 0, u lam 1), (u lam 1, u lam 0), (u lam 0, u lam 0)), lam) = 0) ∧
        ((fun lam ↦ z lam 0 - E'₀ * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) ∧
        ((fun lam ↦ z lam 1 - E'₀ * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) ∧
        ((fun lam ↦ z lam 2 - E'₂ * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) := by
  rcases asynchronyOrder_eq_add_two_of_reluctantTriple hu₀ hu₁ hu₂ hE hp h01 with
    ⟨hsync, hp10, hp20, hp21, hasync, _⟩
  have du₀ := hasDerivAt_zero_of_sub_linear_isBigO_sq (congr_fun hu0 0) hu₀
  have du₁ := hasDerivAt_zero_of_sub_linear_isBigO_sq (congr_fun hu0 1) hu₁
  have du₂ := hasDerivAt_zero_of_sub_linear_isBigO_sq (congr_fun hu0 2) hu₂
  rcases exists_triAuxBranch_of_a_ne_zero hF_smooth hF0 hF_sym hF_lin ha hbc hu0 hu_sm
      du₀ du₁ du₂ hE with ⟨hE', z, hz⟩
  exact ⟨hsync, hp10, hp20, hp21, hasync, hE', z, hz⟩

end SlopePropagationAndOrderIncrement

end Papers.arxiv_2311_17186.Hypernetwork
