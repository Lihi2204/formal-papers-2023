module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, "Model Theory of
   Ultrafinitism II: Deconstructing the Term Model (First Draft)", arXiv:2311.17931 (v1),
   https://arxiv.org/abs/2311.17931v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17931.Frames

/-!
# Cut-Free Sequent Calculus and Refutations of Soundness and Completeness

Formalizes the cut-free intuitionistic sequent calculus (`LJDeriv`), proof depth and size,
$k$-consistency (`KConsistent`, `KConsistentSize`), and standard-axiom refutations of the paper's
claimed Soundness, Completeness, and depth-accumulation claims over Esenin-Volpin frames in
`arXiv:2311.17931v1`.

## Main declarations

- `liftSentence`: embeds closed sentences into open formulas with `ℕ` free variables.
- `LJDeriv`, `LJDeriv.depth`, `LJDeriv.size`: cut-free G3i intuitionistic sequent calculus with
  explicit depth and size measures.
- `KConsistent`, `KConsistentSize`, `kConsistent_mono`, `kConsistent_empty`: $k$-consistency of an
  intuitionistic first-order theory.
- `toyProp3Lang`, `sCombinatorFormula`, `ljDeriv_sCombinator`, `soundnessCounterFrame`,
  `not_kForces_sCombinator`, `soundness_refutation`, `soundness_depth_refutation`,
  `soundness_size_refutation`: countermodel showing that the S-combinator has a constant-size
  cut-free derivation yet fails $k$-forcing in linear Volpin frames of arbitrary depth `k ≥ 2`,
  refuting soundness for every proof-complexity measure.
- `toyProp1Lang`, `chainImp`, `forces_chainImp_succ`, `ljDeriv_chainImp_depth_ge`,
  `completeness_kForces_refutation`: arbitrarily deep implicational chains valid in all Volpin
  frames yet requiring cut-free derivation depth and size at least `k + 2`.
- `leftNestedAnd`, `forces_leftNestedAnd_depth_ge`, `evalBool`, `ljDeriv_sound_bool`,
  `completeness_boundedDepth_refutation`: negated left-nested conjunctions forced at every
  world of every Volpin frame of maximal depth `≤ k`, yet classically falsifiable and hence
  unprovable in `LJDeriv` at any depth or size.

## Source correspondence

- `main.tex:66` (cut-free normalized LJ): `LJDeriv`.
- `main.tex:201-204` (Definition: k-consistency): `KConsistent`, `KConsistentSize`,
  `kConsistent_mono`, `kConsistent_empty`.
- `main.tex:212-214` (Lemma: Soundness): refuted by `soundness_refutation`,
  `soundness_depth_refutation`, and `soundness_size_refutation`.
- `main.tex:356-358` (Theorem: Completeness): refuted under both $k$-validity and bounded-depth
  validity by `completeness_kForces_refutation` and `completeness_boundedDepth_refutation`.
- `main.tex:376-393` (From axioms to theorems: going deeper): refuted by `going_deeper_refutation`
  via `not_forces_sCombinator_world`.

## Formalization Notes

- `main.tex:212-214` (`Lemma (Soundness)`): false under any proof-complexity measure `cost`.
  In Esenin-Volpin forcing, `w ⊨ φ → ψ` quantifies over extensions `w₁ ≥ w` possessing a strict
  predecessor `w₂ < w₁` forcing `φ`, introducing a one-step lag and breaking structural
  contraction / implication rules on finite-depth frames. The intuitionistic tautology
  `sCombinatorFormula` has a cut-free derivation of depth `7` and size `10`, yet fails at every
  world (and in particular at depth `k`) of `soundnessCounterFrame k hk` for every `k ≥ 2`.
- `main.tex:356-358` (`Theorem (Completeness)`): false on both readings of universal truth up to
  depth `k`. Under $k$-validity in frames of depth `≥ k`, `chainImp (.rel0 ()) (k + 1)` is forced
  at every world of every Volpin frame (by monotonicity), yet every cut-free derivation requires
  depth and size at least `k + 2`. Under universal forcing across all Volpin frames of maximal
  depth `≤ k`, `(leftNestedAnd (.rel0 ()) (k + 1)).neg` holds at every world of every such frame,
  yet is classically false and admits no `LJDeriv` derivation of any depth or size.
- `main.tex:376-393` (`From axioms to theorems: going deeper`): the claimed depth bound `k₁ + k₂`
  for theorems derived in `k₂` steps from axioms verified at depth `k₁` fails for the same reason
  as Soundness: `sCombinatorFormula` is derivable in `7` steps from `.top` (which holds at depth
  `0`), yet is not forced at any world of `soundnessCounterFrame k hk` for `k ≥ 7`.
-/

public section

namespace Papers.arxiv_2311_17931

open FirstOrder FirstOrder.Language

universe u v w u'

/-! ### 1. Cut-Free Gentzen Intuitionistic Sequent Calculus (`LJDeriv`) -/

/-- Embeds a closed intuitionistic sentence into an open formula with `ℕ` free variables. -/
def liftSentence {L : FirstOrder.Language.{u, v}} (φ : IntSentence L) : IntFormula L ℕ :=
  φ.relabel Empty.elim

lemma liftSentence_def {L : FirstOrder.Language.{u, v}} (φ : IntSentence L) :
    liftSentence φ = φ.relabel Empty.elim := by rfl

@[simp] lemma liftSentence_falsum {L : FirstOrder.Language.{u, v}} :
    liftSentence (.falsum : IntSentence L) = .falsum := by
  rw [liftSentence_def, IntBoundedFormula.relabel_falsum]

@[simp] lemma liftSentence_equal {L : FirstOrder.Language.{u, v}}
    (t₁ t₂ : L.Term (Empty ⊕ Fin 0)) :
    liftSentence (.equal t₁ t₂ : IntSentence L) =
      .equal (t₁.relabel (Sum.map Empty.elim id)) (t₂.relabel (Sum.map Empty.elim id)) := by
  rw [liftSentence_def, IntBoundedFormula.relabel_equal]

@[simp] lemma liftSentence_rel {L : FirstOrder.Language.{u, v}} {l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin 0)) :
    liftSentence (.rel R ts : IntSentence L) =
      .rel R fun i ↦ (ts i).relabel (Sum.map Empty.elim id) := by
  rw [liftSentence_def, IntBoundedFormula.relabel_rel]

@[simp] lemma liftSentence_rel0 {L : FirstOrder.Language.{u, v}} (R : L.Relations 0) :
    liftSentence (.rel0 R : IntSentence L) = .rel0 R := by
  rw [liftSentence_def, IntBoundedFormula.rel0_def, IntBoundedFormula.relabel_rel,
    IntBoundedFormula.rel0_def]
  congr 1
  funext i
  exact Fin.elim0 i

@[simp] lemma liftSentence_and {L : FirstOrder.Language.{u, v}} (φ ψ : IntSentence L) :
    liftSentence (.and φ ψ) = .and (liftSentence φ) (liftSentence ψ) := by
  rw [liftSentence_def, IntBoundedFormula.relabel_and, liftSentence_def, liftSentence_def]

@[simp] lemma liftSentence_or {L : FirstOrder.Language.{u, v}} (φ ψ : IntSentence L) :
    liftSentence (.or φ ψ) = .or (liftSentence φ) (liftSentence ψ) := by
  rw [liftSentence_def, IntBoundedFormula.relabel_or, liftSentence_def, liftSentence_def]

@[simp] lemma liftSentence_imp {L : FirstOrder.Language.{u, v}} (φ ψ : IntSentence L) :
    liftSentence (.imp φ ψ) = .imp (liftSentence φ) (liftSentence ψ) := by
  rw [liftSentence_def, IntBoundedFormula.relabel_imp, liftSentence_def, liftSentence_def]

@[simp] lemma liftSentence_top {L : FirstOrder.Language.{u, v}} :
    liftSentence (.top : IntSentence L) = .top := by
  rw [IntBoundedFormula.top_def, liftSentence_imp, liftSentence_falsum, IntBoundedFormula.top_def]

@[simp] lemma liftSentence_neg {L : FirstOrder.Language.{u, v}} (φ : IntSentence L) :
    liftSentence φ.neg = (liftSentence φ).neg := by
  rw [IntBoundedFormula.neg_def, liftSentence_imp, liftSentence_falsum,
    IntBoundedFormula.neg_def]

/-- Cut-free G3i intuitionistic sequent calculus over `IntFormula L ℕ`. -/
inductive LJDeriv {L : FirstOrder.Language.{u, v}} :
    List (IntFormula L ℕ) → IntFormula L ℕ → Type (max u v) where
  /-- Initial axiom rule. -/
  | ax {Γ : List (IntFormula L ℕ)} {φ : IntFormula L ℕ} (hmem : φ ∈ Γ) : LJDeriv Γ φ
  /-- Falsum left rule (`⊥L`). -/
  | botL {Γ : List (IntFormula L ℕ)} {φ : IntFormula L ℕ} (hmem : .falsum ∈ Γ) : LJDeriv Γ φ
  /-- Conjunction left rule (`∧L`). -/
  | andL {Γ : List (IntFormula L ℕ)} {φ ψ χ : IntFormula L ℕ}
      (hmem : .and φ ψ ∈ Γ) (d : LJDeriv (φ :: ψ :: Γ) χ) : LJDeriv Γ χ
  /-- Conjunction right rule (`∧R`). -/
  | andR {Γ : List (IntFormula L ℕ)} {φ ψ : IntFormula L ℕ}
      (d₁ : LJDeriv Γ φ) (d₂ : LJDeriv Γ ψ) : LJDeriv Γ (.and φ ψ)
  /-- Disjunction left rule (`∨L`). -/
  | orL {Γ : List (IntFormula L ℕ)} {φ ψ χ : IntFormula L ℕ}
      (hmem : .or φ ψ ∈ Γ) (d₁ : LJDeriv (φ :: Γ) χ) (d₂ : LJDeriv (ψ :: Γ) χ) : LJDeriv Γ χ
  /-- First disjunction right rule (`∨R₁`). -/
  | orR₁ {Γ : List (IntFormula L ℕ)} {φ ψ : IntFormula L ℕ}
      (d : LJDeriv Γ φ) : LJDeriv Γ (.or φ ψ)
  /-- Second disjunction right rule (`∨R₂`). -/
  | orR₂ {Γ : List (IntFormula L ℕ)} {φ ψ : IntFormula L ℕ}
      (d : LJDeriv Γ ψ) : LJDeriv Γ (.or φ ψ)
  /-- Implication left rule (`→L`). -/
  | impL {Γ : List (IntFormula L ℕ)} {φ ψ χ : IntFormula L ℕ}
      (hmem : .imp φ ψ ∈ Γ) (d₁ : LJDeriv Γ φ) (d₂ : LJDeriv (ψ :: Γ) χ) : LJDeriv Γ χ
  /-- Implication right rule (`→R`). -/
  | impR {Γ : List (IntFormula L ℕ)} {φ ψ : IntFormula L ℕ}
      (d : LJDeriv (φ :: Γ) ψ) : LJDeriv Γ (.imp φ ψ)
  /-- Universal quantifier left rule (`∀L`). -/
  | allL {Γ : List (IntFormula L ℕ)} {φ : IntBoundedFormula L ℕ 1} {χ : IntFormula L ℕ}
      (hmem : .all φ ∈ Γ) (t : L.Term ℕ) (d : LJDeriv (φ.inst0 t :: Γ) χ) : LJDeriv Γ χ
  /-- Universal quantifier right rule (`∀R`), with eigenvariable freshness condition. -/
  | allR {Γ : List (IntFormula L ℕ)} {φ : IntBoundedFormula L ℕ 1} (x : ℕ)
      (hΓ : ∀ γ ∈ Γ, x ∉ γ.freeVars) (hφ : x ∉ φ.freeVars)
      (d : LJDeriv Γ (φ.inst0 (.var x))) : LJDeriv Γ (.all φ)
  /-- Existential quantifier left rule (`∃L`), with eigenvariable freshness condition. -/
  | exL {Γ : List (IntFormula L ℕ)} {φ : IntBoundedFormula L ℕ 1} {χ : IntFormula L ℕ}
      (hmem : .ex φ ∈ Γ) (x : ℕ) (hΓ : ∀ γ ∈ Γ, x ∉ γ.freeVars)
      (hφ : x ∉ φ.freeVars) (hχ : x ∉ χ.freeVars)
      (d : LJDeriv (φ.inst0 (.var x) :: Γ) χ) : LJDeriv Γ χ
  /-- Existential quantifier right rule (`∃R`). -/
  | exR {Γ : List (IntFormula L ℕ)} {φ : IntBoundedFormula L ℕ 1} (t : L.Term ℕ)
      (d : LJDeriv Γ (φ.inst0 t)) : LJDeriv Γ (.ex φ)

namespace LJDeriv

variable {L : FirstOrder.Language.{u, v}}

/-- Tree depth (height) of a cut-free `LJDeriv` derivation (`1` at leaves). -/
def depth : ∀ {Γ : List (IntFormula L ℕ)} {φ : IntFormula L ℕ}, LJDeriv Γ φ → ℕ
  | _, _, .ax _ => 1
  | _, _, .botL _ => 1
  | _, _, .andL _ d => d.depth + 1
  | _, _, .andR d₁ d₂ => max d₁.depth d₂.depth + 1
  | _, _, .orL _ d₁ d₂ => max d₁.depth d₂.depth + 1
  | _, _, .orR₁ d => d.depth + 1
  | _, _, .orR₂ d => d.depth + 1
  | _, _, .impL _ d₁ d₂ => max d₁.depth d₂.depth + 1
  | _, _, .impR d => d.depth + 1
  | _, _, .allL _ _ d => d.depth + 1
  | _, _, .allR _ _ _ d => d.depth + 1
  | _, _, .exL _ _ _ _ _ d => d.depth + 1
  | _, _, .exR _ d => d.depth + 1

@[simp] lemma depth_ax {Γ : List (IntFormula L ℕ)} {φ : IntFormula L ℕ} (hmem : φ ∈ Γ) :
    (ax hmem).depth = 1 := by rfl

@[simp] lemma depth_botL {Γ : List (IntFormula L ℕ)} {φ : IntFormula L ℕ}
    (hmem : .falsum ∈ Γ) : (botL hmem : LJDeriv Γ φ).depth = 1 := by rfl

@[simp] lemma depth_andL {Γ : List (IntFormula L ℕ)} {φ ψ χ : IntFormula L ℕ}
    (hmem : .and φ ψ ∈ Γ) (d : LJDeriv (φ :: ψ :: Γ) χ) :
    (andL hmem d).depth = d.depth + 1 := by rfl

@[simp] lemma depth_andR {Γ : List (IntFormula L ℕ)} {φ ψ : IntFormula L ℕ}
    (d₁ : LJDeriv Γ φ) (d₂ : LJDeriv Γ ψ) :
    (andR d₁ d₂).depth = max d₁.depth d₂.depth + 1 := by rfl

@[simp] lemma depth_orL {Γ : List (IntFormula L ℕ)} {φ ψ χ : IntFormula L ℕ}
    (hmem : .or φ ψ ∈ Γ) (d₁ : LJDeriv (φ :: Γ) χ) (d₂ : LJDeriv (ψ :: Γ) χ) :
    (orL hmem d₁ d₂).depth = max d₁.depth d₂.depth + 1 := by rfl

@[simp] lemma depth_orR₁ {Γ : List (IntFormula L ℕ)} {φ ψ : IntFormula L ℕ}
    (d : LJDeriv Γ φ) : (orR₁ d : LJDeriv Γ (.or φ ψ)).depth = d.depth + 1 := by rfl

@[simp] lemma depth_orR₂ {Γ : List (IntFormula L ℕ)} {φ ψ : IntFormula L ℕ}
    (d : LJDeriv Γ ψ) : (orR₂ d : LJDeriv Γ (.or φ ψ)).depth = d.depth + 1 := by rfl

@[simp] lemma depth_impL {Γ : List (IntFormula L ℕ)} {φ ψ χ : IntFormula L ℕ}
    (hmem : .imp φ ψ ∈ Γ) (d₁ : LJDeriv Γ φ) (d₂ : LJDeriv (ψ :: Γ) χ) :
    (impL hmem d₁ d₂).depth = max d₁.depth d₂.depth + 1 := by rfl

@[simp] lemma depth_impR {Γ : List (IntFormula L ℕ)} {φ ψ : IntFormula L ℕ}
    (d : LJDeriv (φ :: Γ) ψ) : (impR d).depth = d.depth + 1 := by rfl

@[simp] lemma depth_allL {Γ : List (IntFormula L ℕ)} {φ : IntBoundedFormula L ℕ 1}
    {χ : IntFormula L ℕ} (hmem : .all φ ∈ Γ) (t : L.Term ℕ)
    (d : LJDeriv (φ.inst0 t :: Γ) χ) : (allL hmem t d).depth = d.depth + 1 := by rfl

@[simp] lemma depth_allR {Γ : List (IntFormula L ℕ)} {φ : IntBoundedFormula L ℕ 1} (x : ℕ)
    (hΓ : ∀ γ ∈ Γ, x ∉ γ.freeVars) (hφ : x ∉ φ.freeVars)
    (d : LJDeriv Γ (φ.inst0 (.var x))) : (allR x hΓ hφ d).depth = d.depth + 1 := by rfl

@[simp] lemma depth_exL {Γ : List (IntFormula L ℕ)} {φ : IntBoundedFormula L ℕ 1}
    {χ : IntFormula L ℕ} (hmem : .ex φ ∈ Γ) (x : ℕ)
    (hΓ : ∀ γ ∈ Γ, x ∉ γ.freeVars) (hφ : x ∉ φ.freeVars) (hχ : x ∉ χ.freeVars)
    (d : LJDeriv (φ.inst0 (.var x) :: Γ) χ) :
    (exL hmem x hΓ hφ hχ d).depth = d.depth + 1 := by rfl

@[simp] lemma depth_exR {Γ : List (IntFormula L ℕ)} {φ : IntBoundedFormula L ℕ 1}
    (t : L.Term ℕ) (d : LJDeriv Γ (φ.inst0 t)) : (exR t d).depth = d.depth + 1 := by rfl

/-- Every derivation has depth at least `1`. -/
lemma one_le_depth {Γ : List (IntFormula L ℕ)} {φ : IntFormula L ℕ} (d : LJDeriv Γ φ) :
    1 ≤ d.depth := by
  cases d <;> simp

/-- Total number of rule nodes in a cut-free `LJDeriv` derivation (`1` at leaves). -/
def size : ∀ {Γ : List (IntFormula L ℕ)} {φ : IntFormula L ℕ}, LJDeriv Γ φ → ℕ
  | _, _, .ax _ => 1
  | _, _, .botL _ => 1
  | _, _, .andL _ d => d.size + 1
  | _, _, .andR d₁ d₂ => d₁.size + d₂.size + 1
  | _, _, .orL _ d₁ d₂ => d₁.size + d₂.size + 1
  | _, _, .orR₁ d => d.size + 1
  | _, _, .orR₂ d => d.size + 1
  | _, _, .impL _ d₁ d₂ => d₁.size + d₂.size + 1
  | _, _, .impR d => d.size + 1
  | _, _, .allL _ _ d => d.size + 1
  | _, _, .allR _ _ _ d => d.size + 1
  | _, _, .exL _ _ _ _ _ d => d.size + 1
  | _, _, .exR _ d => d.size + 1

@[simp] lemma size_ax {Γ : List (IntFormula L ℕ)} {φ : IntFormula L ℕ} (hmem : φ ∈ Γ) :
    (ax hmem).size = 1 := by rfl

@[simp] lemma size_botL {Γ : List (IntFormula L ℕ)} {φ : IntFormula L ℕ}
    (hmem : .falsum ∈ Γ) : (botL hmem : LJDeriv Γ φ).size = 1 := by rfl

@[simp] lemma size_andL {Γ : List (IntFormula L ℕ)} {φ ψ χ : IntFormula L ℕ}
    (hmem : .and φ ψ ∈ Γ) (d : LJDeriv (φ :: ψ :: Γ) χ) :
    (andL hmem d).size = d.size + 1 := by rfl

@[simp] lemma size_andR {Γ : List (IntFormula L ℕ)} {φ ψ : IntFormula L ℕ}
    (d₁ : LJDeriv Γ φ) (d₂ : LJDeriv Γ ψ) :
    (andR d₁ d₂).size = d₁.size + d₂.size + 1 := by rfl

@[simp] lemma size_orL {Γ : List (IntFormula L ℕ)} {φ ψ χ : IntFormula L ℕ}
    (hmem : .or φ ψ ∈ Γ) (d₁ : LJDeriv (φ :: Γ) χ) (d₂ : LJDeriv (ψ :: Γ) χ) :
    (orL hmem d₁ d₂).size = d₁.size + d₂.size + 1 := by rfl

@[simp] lemma size_orR₁ {Γ : List (IntFormula L ℕ)} {φ ψ : IntFormula L ℕ}
    (d : LJDeriv Γ φ) : (orR₁ d : LJDeriv Γ (.or φ ψ)).size = d.size + 1 := by rfl

@[simp] lemma size_orR₂ {Γ : List (IntFormula L ℕ)} {φ ψ : IntFormula L ℕ}
    (d : LJDeriv Γ ψ) : (orR₂ d : LJDeriv Γ (.or φ ψ)).size = d.size + 1 := by rfl

@[simp] lemma size_impL {Γ : List (IntFormula L ℕ)} {φ ψ χ : IntFormula L ℕ}
    (hmem : .imp φ ψ ∈ Γ) (d₁ : LJDeriv Γ φ) (d₂ : LJDeriv (ψ :: Γ) χ) :
    (impL hmem d₁ d₂).size = d₁.size + d₂.size + 1 := by rfl

@[simp] lemma size_impR {Γ : List (IntFormula L ℕ)} {φ ψ : IntFormula L ℕ}
    (d : LJDeriv (φ :: Γ) ψ) : (impR d).size = d.size + 1 := by rfl

@[simp] lemma size_allL {Γ : List (IntFormula L ℕ)} {φ : IntBoundedFormula L ℕ 1}
    {χ : IntFormula L ℕ} (hmem : .all φ ∈ Γ) (t : L.Term ℕ)
    (d : LJDeriv (φ.inst0 t :: Γ) χ) : (allL hmem t d).size = d.size + 1 := by rfl

@[simp] lemma size_allR {Γ : List (IntFormula L ℕ)} {φ : IntBoundedFormula L ℕ 1} (x : ℕ)
    (hΓ : ∀ γ ∈ Γ, x ∉ γ.freeVars) (hφ : x ∉ φ.freeVars)
    (d : LJDeriv Γ (φ.inst0 (.var x))) : (allR x hΓ hφ d).size = d.size + 1 := by rfl

@[simp] lemma size_exL {Γ : List (IntFormula L ℕ)} {φ : IntBoundedFormula L ℕ 1}
    {χ : IntFormula L ℕ} (hmem : .ex φ ∈ Γ) (x : ℕ)
    (hΓ : ∀ γ ∈ Γ, x ∉ γ.freeVars) (hφ : x ∉ φ.freeVars) (hχ : x ∉ χ.freeVars)
    (d : LJDeriv (φ.inst0 (.var x) :: Γ) χ) :
    (exL hmem x hΓ hφ hχ d).size = d.size + 1 := by rfl

@[simp] lemma size_exR {Γ : List (IntFormula L ℕ)} {φ : IntBoundedFormula L ℕ 1}
    (t : L.Term ℕ) (d : LJDeriv Γ (φ.inst0 t)) : (exR t d).size = d.size + 1 := by rfl

/-- Every derivation has size at least `1`. -/
lemma one_le_size {Γ : List (IntFormula L ℕ)} {φ : IntFormula L ℕ} (d : LJDeriv Γ φ) :
    1 ≤ d.size := by
  cases d <;> simp

/-- Transports a derivation across an equality of succedents without changing depth or size. -/
def castSuccedent {Γ : List (IntFormula L ℕ)} {φ ψ : IntFormula L ℕ}
    (h : φ = ψ) (d : LJDeriv Γ φ) : LJDeriv Γ ψ :=
  h ▸ d

@[simp] lemma depth_castSuccedent {Γ : List (IntFormula L ℕ)} {φ ψ : IntFormula L ℕ}
    (h : φ = ψ) (d : LJDeriv Γ φ) : (d.castSuccedent h).depth = d.depth := by
  subst h; rfl

@[simp] lemma size_castSuccedent {Γ : List (IntFormula L ℕ)} {φ ψ : IntFormula L ℕ}
    (h : φ = ψ) (d : LJDeriv Γ φ) : (d.castSuccedent h).size = d.size := by
  subst h; rfl

end LJDeriv

/-! ### 2. Classical One-Element Soundness and $k$-Consistency -/

/-- Quantifier-free predicate on bounded formulas (no `.all` or `.ex` subformulas). -/
def NoQuant {L : FirstOrder.Language.{u, v}} {α : Type u'} :
    ∀ {n : ℕ}, IntBoundedFormula L α n → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .and φ ψ => NoQuant φ ∧ NoQuant ψ
  | _, .or φ ψ => NoQuant φ ∧ NoQuant ψ
  | _, .imp φ ψ => NoQuant φ ∧ NoQuant ψ
  | _, .all _ => False
  | _, .ex _ => False

@[simp] lemma noQuant_falsum {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ} :
    NoQuant (.falsum : IntBoundedFormula L α n) := trivial

@[simp] lemma noQuant_equal {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    NoQuant (.equal t₁ t₂ : IntBoundedFormula L α n) := trivial

@[simp] lemma noQuant_rel {L : FirstOrder.Language.{u, v}} {α : Type u'} {n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    NoQuant (.rel R ts : IntBoundedFormula L α n) := trivial

@[simp] lemma noQuant_rel0 {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (R : L.Relations 0) :
    NoQuant (.rel0 R : IntBoundedFormula L α n) := by
  rw [IntBoundedFormula.rel0_def]
  exact trivial

@[simp] lemma noQuant_and {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ ψ : IntBoundedFormula L α n) :
    NoQuant (.and φ ψ) ↔ NoQuant φ ∧ NoQuant ψ := Iff.rfl

@[simp] lemma noQuant_or {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ ψ : IntBoundedFormula L α n) :
    NoQuant (.or φ ψ) ↔ NoQuant φ ∧ NoQuant ψ := Iff.rfl

@[simp] lemma noQuant_imp {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ ψ : IntBoundedFormula L α n) :
    NoQuant (.imp φ ψ) ↔ NoQuant φ ∧ NoQuant ψ := Iff.rfl

@[simp] lemma noQuant_all {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : IntBoundedFormula L α (n + 1)) :
    NoQuant (.all φ) ↔ False := Iff.rfl

@[simp] lemma noQuant_ex {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : IntBoundedFormula L α (n + 1)) :
    NoQuant (.ex φ) ↔ False := Iff.rfl

@[simp] lemma noQuant_neg {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : IntBoundedFormula L α n) :
    NoQuant φ.neg ↔ NoQuant φ := by
  rw [IntBoundedFormula.neg_def, noQuant_imp, and_iff_left noQuant_falsum]

lemma noQuant_relabel {L : FirstOrder.Language.{u, v}} {α β : Type u'} (g : α → β) :
    ∀ {n : ℕ} (φ : IntBoundedFormula L α n), NoQuant (φ.relabel g) ↔ NoQuant φ := by
  intro n φ
  induction φ <;> simp [*]

/-- Classical Boolean evaluation of a bounded formula in a one-element structure (`Unit`) whose
relations are interpreted by `relVal`. -/
def evalBool {L : FirstOrder.Language.{u, v}} {α : Type u'}
    (relVal : ∀ {l : ℕ}, L.Relations l → Bool) :
    ∀ {n : ℕ}, IntBoundedFormula L α n → Bool
  | _, .falsum => false
  | _, .equal _ _ => true
  | _, .rel R _ => relVal R
  | _, .and φ ψ => evalBool relVal φ && evalBool relVal ψ
  | _, .or φ ψ => evalBool relVal φ || evalBool relVal ψ
  | _, .imp φ ψ => !(evalBool relVal φ) || evalBool relVal ψ
  | _, .all φ => evalBool relVal φ
  | _, .ex φ => evalBool relVal φ

@[simp] lemma evalBool_falsum {L : FirstOrder.Language.{u, v}} {α : Type u'}
    (relVal : ∀ {l : ℕ}, L.Relations l → Bool) {n : ℕ} :
    evalBool relVal (.falsum : IntBoundedFormula L α n) = false := by rfl

@[simp] lemma evalBool_equal {L : FirstOrder.Language.{u, v}} {α : Type u'}
    (relVal : ∀ {l : ℕ}, L.Relations l → Bool) {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    evalBool relVal (.equal t₁ t₂ : IntBoundedFormula L α n) = true := by rfl

@[simp] lemma evalBool_rel {L : FirstOrder.Language.{u, v}} {α : Type u'}
    (relVal : ∀ {l : ℕ}, L.Relations l → Bool) {n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    evalBool relVal (.rel R ts : IntBoundedFormula L α n) = relVal R := by rfl

@[simp] lemma evalBool_rel0 {L : FirstOrder.Language.{u, v}} {α : Type u'}
    (relVal : ∀ {l : ℕ}, L.Relations l → Bool) {n : ℕ} (R : L.Relations 0) :
    evalBool relVal (.rel0 R : IntBoundedFormula L α n) = relVal R := by
  rw [IntBoundedFormula.rel0_def, evalBool_rel]

@[simp] lemma evalBool_and {L : FirstOrder.Language.{u, v}} {α : Type u'}
    (relVal : ∀ {l : ℕ}, L.Relations l → Bool) {n : ℕ}
    (φ ψ : IntBoundedFormula L α n) :
    evalBool relVal (.and φ ψ) = (evalBool relVal φ && evalBool relVal ψ) := by rfl

@[simp] lemma evalBool_or {L : FirstOrder.Language.{u, v}} {α : Type u'}
    (relVal : ∀ {l : ℕ}, L.Relations l → Bool) {n : ℕ}
    (φ ψ : IntBoundedFormula L α n) :
    evalBool relVal (.or φ ψ) = (evalBool relVal φ || evalBool relVal ψ) := by rfl

@[simp] lemma evalBool_imp {L : FirstOrder.Language.{u, v}} {α : Type u'}
    (relVal : ∀ {l : ℕ}, L.Relations l → Bool) {n : ℕ}
    (φ ψ : IntBoundedFormula L α n) :
    evalBool relVal (.imp φ ψ) = (!(evalBool relVal φ) || evalBool relVal ψ) := by rfl

@[simp] lemma evalBool_neg {L : FirstOrder.Language.{u, v}} {α : Type u'}
    (relVal : ∀ {l : ℕ}, L.Relations l → Bool) {n : ℕ} (φ : IntBoundedFormula L α n) :
    evalBool relVal φ.neg = !(evalBool relVal φ) := by
  rw [IntBoundedFormula.neg_def, evalBool_imp, evalBool_falsum, Bool.or_false]

/-- Soundness of cut-free quantifier-free `LJDeriv` derivations into classical Boolean truth. -/
theorem ljDeriv_sound_bool {L : FirstOrder.Language.{u, v}}
    (relVal : ∀ {l : ℕ}, L.Relations l → Bool) :
    ∀ {Γ : List (IntFormula L ℕ)} {φ : IntFormula L ℕ},
      (∀ γ ∈ Γ, NoQuant γ) → NoQuant φ →
      LJDeriv Γ φ → (∀ γ ∈ Γ, evalBool relVal γ = true) →
      evalBool relVal φ = true
  | _, _, _, _, .ax hmem, hΓ => hΓ _ hmem
  | _, _, _, _, .botL hmem, hΓ => by
    have h := hΓ .falsum hmem
    simp at h
  | _, _, hΓnq, hφnq, .andL hmem d, hΓ => by
    have hnq := hΓnq _ hmem
    rw [noQuant_and] at hnq
    have hval := hΓ _ hmem
    simp only [evalBool_and, Bool.and_eq_true] at hval
    refine ljDeriv_sound_bool relVal ?_ hφnq d ?_
    · intro γ hmem'
      simp only [List.mem_cons] at hmem'
      rcases hmem' with rfl | rfl | h
      · exact hnq.1
      · exact hnq.2
      · exact hΓnq γ h
    · intro γ hmem'
      simp only [List.mem_cons] at hmem'
      rcases hmem' with rfl | rfl | h
      · exact hval.1
      · exact hval.2
      · exact hΓ γ h
  | _, _, hΓnq, hφnq, .andR d₁ d₂, hΓ => by
    rw [noQuant_and] at hφnq
    simp only [evalBool_and, Bool.and_eq_true]
    exact ⟨ljDeriv_sound_bool relVal hΓnq hφnq.1 d₁ hΓ,
      ljDeriv_sound_bool relVal hΓnq hφnq.2 d₂ hΓ⟩
  | _, _, hΓnq, hφnq, .orL hmem d₁ d₂, hΓ => by
    have hnq := hΓnq _ hmem
    rw [noQuant_or] at hnq
    have hval := hΓ _ hmem
    simp only [evalBool_or, Bool.or_eq_true] at hval
    rcases hval with h₁ | h₂
    · refine ljDeriv_sound_bool relVal ?_ hφnq d₁ ?_
      · intro γ hmem'
        rcases List.mem_cons.mp hmem' with rfl | h
        · exact hnq.1
        · exact hΓnq γ h
      · intro γ hmem'
        rcases List.mem_cons.mp hmem' with rfl | h
        · exact h₁
        · exact hΓ γ h
    · refine ljDeriv_sound_bool relVal ?_ hφnq d₂ ?_
      · intro γ hmem'
        rcases List.mem_cons.mp hmem' with rfl | h
        · exact hnq.2
        · exact hΓnq γ h
      · intro γ hmem'
        rcases List.mem_cons.mp hmem' with rfl | h
        · exact h₂
        · exact hΓ γ h
  | _, _, hΓnq, hφnq, .orR₁ d, hΓ => by
    rw [noQuant_or] at hφnq
    simp only [evalBool_or, Bool.or_eq_true]
    exact Or.inl (ljDeriv_sound_bool relVal hΓnq hφnq.1 d hΓ)
  | _, _, hΓnq, hφnq, .orR₂ d, hΓ => by
    rw [noQuant_or] at hφnq
    simp only [evalBool_or, Bool.or_eq_true]
    exact Or.inr (ljDeriv_sound_bool relVal hΓnq hφnq.2 d hΓ)
  | _, _, hΓnq, hφnq, .impL hmem d₁ d₂, hΓ => by
    have hnq := hΓnq _ hmem
    rw [noQuant_imp] at hnq
    have hφtrue := ljDeriv_sound_bool relVal hΓnq hnq.1 d₁ hΓ
    have hval := hΓ _ hmem
    simp only [evalBool_imp, hφtrue, Bool.not_true, Bool.false_or] at hval
    refine ljDeriv_sound_bool relVal ?_ hφnq d₂ ?_
    · intro γ hmem'
      rcases List.mem_cons.mp hmem' with rfl | h
      · exact hnq.2
      · exact hΓnq γ h
    · intro γ hmem'
      rcases List.mem_cons.mp hmem' with rfl | h
      · exact hval
      · exact hΓ γ h
  | _, .imp φ _, hΓnq, hφnq, .impR d, hΓ => by
    rw [noQuant_imp] at hφnq
    simp only [evalBool_imp, Bool.or_eq_true, Bool.not_eq_true']
    by_cases h : evalBool relVal φ = true
    · right
      refine ljDeriv_sound_bool relVal ?_ hφnq.2 d ?_
      · intro γ hmem'
        rcases List.mem_cons.mp hmem' with rfl | hmem''
        · exact hφnq.1
        · exact hΓnq γ hmem''
      · intro γ hmem'
        rcases List.mem_cons.mp hmem' with rfl | hmem''
        · exact h
        · exact hΓ γ hmem''
    · left
      cases hval : evalBool relVal φ
      · rfl
      · exact absurd hval h
  | _, _, hΓnq, _, .allL hmem _ _, _ => False.elim (hΓnq _ hmem)
  | _, _, _, hφnq, .allR _ _ _ _, _ => False.elim hφnq
  | _, _, hΓnq, _, .exL hmem _ _ _ _ _, _ => False.elim (hΓnq _ hmem)
  | _, _, _, hφnq, .exR _ _, _ => False.elim hφnq

/-- A theory `T` is `k`-consistent (by proof depth) if no finite conjunction of sentences in `T`
admits a cut-free `LJDeriv` derivation of falsum of depth `≤ k`. -/
def KConsistent {L : FirstOrder.Language.{u, v}} (T : IntTheory L) (k : ℕ) : Prop :=
  ¬ ∃ (Γ₀ : List (IntSentence L)) (d : LJDeriv (Γ₀.map liftSentence) .falsum),
      (∀ φ ∈ Γ₀, φ ∈ T) ∧ d.depth ≤ k

lemma kConsistent_def {L : FirstOrder.Language.{u, v}} (T : IntTheory L) (k : ℕ) :
    KConsistent T k =
      ¬ ∃ (Γ₀ : List (IntSentence L)) (d : LJDeriv (Γ₀.map liftSentence) .falsum),
          (∀ φ ∈ Γ₀, φ ∈ T) ∧ d.depth ≤ k := by rfl

/-- Size-indexed variant of `k`-consistency: no finite list of sentences in `T` proves falsum
with a cut-free derivation of size `≤ k`. -/
def KConsistentSize {L : FirstOrder.Language.{u, v}} (T : IntTheory L) (k : ℕ) : Prop :=
  ¬ ∃ (Γ₀ : List (IntSentence L)) (d : LJDeriv (Γ₀.map liftSentence) .falsum),
      (∀ φ ∈ Γ₀, φ ∈ T) ∧ d.size ≤ k

lemma kConsistentSize_def {L : FirstOrder.Language.{u, v}} (T : IntTheory L) (k : ℕ) :
    KConsistentSize T k =
      ¬ ∃ (Γ₀ : List (IntSentence L)) (d : LJDeriv (Γ₀.map liftSentence) .falsum),
          (∀ φ ∈ Γ₀, φ ∈ T) ∧ d.size ≤ k := by rfl

/-- Depth-indexed `k`-consistency is antitone in `k`. -/
theorem kConsistent_mono {L : FirstOrder.Language.{u, v}} {T : IntTheory L} {k' k : ℕ}
    (hk : k' ≤ k) (h : KConsistent T k) : KConsistent T k' := by
  rintro ⟨Γ₀, d, hT, hd⟩
  exact h ⟨Γ₀, d, hT, le_trans hd hk⟩

/-- Size-indexed `k`-consistency is antitone in `k`. -/
theorem kConsistentSize_mono {L : FirstOrder.Language.{u, v}} {T : IntTheory L} {k' k : ℕ}
    (hk : k' ≤ k) (h : KConsistentSize T k) : KConsistentSize T k' := by
  rintro ⟨Γ₀, d, hT, hd⟩
  exact h ⟨Γ₀, d, hT, le_trans hd hk⟩

/-- The empty theory is `k`-consistent for all `k` (by proof depth). -/
theorem kConsistent_empty {L : FirstOrder.Language.{u, v}} (k : ℕ) :
    KConsistent (∅ : IntTheory L) k := by
  rintro ⟨Γ₀, d, hT, _⟩
  have hnil : Γ₀ = [] := by
    cases Γ₀ with
    | nil => rfl
    | cons φ _ => exact False.elim (hT φ (by simp))
  subst hnil
  have hbot := ljDeriv_sound_bool (fun _ ↦ true) (fun _ h ↦ by simp at h)
    noQuant_falsum d (fun _ h ↦ by simp at h)
  simp at hbot

/-- The empty theory is `k`-consistent for all `k` (by proof size). -/
theorem kConsistentSize_empty {L : FirstOrder.Language.{u, v}} (k : ℕ) :
    KConsistentSize (∅ : IntTheory L) k := by
  rintro ⟨Γ₀, d, hT, _⟩
  have hnil : Γ₀ = [] := by
    cases Γ₀ with
    | nil => rfl
    | cons φ _ => exact False.elim (hT φ (by simp))
  subst hnil
  have hbot := ljDeriv_sound_bool (fun _ ↦ true) (fun _ h ↦ by simp at h)
    noQuant_falsum d (fun _ h ↦ by simp at h)
  simp at hbot

/-! ### 3. Refutation of Soundness and Depth Accumulation -/

/-- Purely propositional language with three nullary predicates and no functions. -/
abbrev toyProp3Lang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations n := Nat.casesOn n (Fin 3) (fun _ ↦ Empty)

/-- First nullary propositional atom in `toyProp3Lang`. -/
def p0 : IntSentence toyProp3Lang := .rel0 (0 : Fin 3)

/-- Second nullary propositional atom in `toyProp3Lang`. -/
def p1 : IntSentence toyProp3Lang := .rel0 (1 : Fin 3)

/-- Third nullary propositional atom in `toyProp3Lang`. -/
def p2 : IntSentence toyProp3Lang := .rel0 (2 : Fin 3)

lemma p0_def : p0 = .rel0 (0 : Fin 3) := by rfl
lemma p1_def : p1 = .rel0 (1 : Fin 3) := by rfl
lemma p2_def : p2 = .rel0 (2 : Fin 3) := by rfl

/-- The S-combinator implicational tautology `(p0 → (p1 → p2)) → ((p0 → p1) → (p0 → p2))`. -/
def sCombinatorFormula : IntSentence toyProp3Lang :=
  (p0.imp (p1.imp p2)).imp ((p0.imp p1).imp (p0.imp p2))

lemma sCombinatorFormula_def :
    sCombinatorFormula = (p0.imp (p1.imp p2)).imp ((p0.imp p1).imp (p0.imp p2)) := by rfl

/-- Generic cut-free derivation of the S-combinator in `LJDeriv` under an arbitrary context. -/
def sCombinatorDerivIn {L : FirstOrder.Language.{u, v}} (Γ₀ : List (IntFormula L ℕ))
    (A B C : IntFormula L ℕ) :
    LJDeriv Γ₀ ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))) :=
  .impR (Γ := Γ₀) <| .impR <| .impR <|
    .impL (φ := A) (ψ := B.imp C) (by simp)
      (.ax (by simp))
      (.impL (φ := B) (ψ := C) (by simp)
        (.impL (φ := A) (ψ := B) (by simp)
          (.ax (by simp))
          (.ax (by simp)))
        (.ax (by simp)))

/-- Generic cut-free derivation of the S-combinator in `LJDeriv` from the empty context. -/
def sCombinatorDeriv {L : FirstOrder.Language.{u, v}} (A B C : IntFormula L ℕ) :
    LJDeriv [] ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))) :=
  sCombinatorDerivIn [] A B C

/-- Explicit cut-free derivation of `sCombinatorFormula` in `LJDeriv`. -/
def ljDeriv_sCombinator : LJDeriv [] (liftSentence sCombinatorFormula) :=
  (sCombinatorDeriv (.rel0 (0 : Fin 3)) (.rel0 (1 : Fin 3))
    (.rel0 (2 : Fin 3))).castSuccedent (by
    rw [sCombinatorFormula_def, p0_def, p1_def, p2_def]
    simp only [liftSentence_imp, liftSentence_rel0])

/-- Exact depth of `ljDeriv_sCombinator` is `7`. -/
theorem ljDeriv_sCombinator_depth : ljDeriv_sCombinator.depth = 7 := by
  simp [ljDeriv_sCombinator, sCombinatorDeriv, sCombinatorDerivIn]

/-- Depth bound `ljDeriv_sCombinator.depth ≤ 7`. -/
theorem ljDeriv_sCombinator_depth_le : ljDeriv_sCombinator.depth ≤ 7 := by
  rw [ljDeriv_sCombinator_depth]

/-- Exact size of `ljDeriv_sCombinator` is `10`. -/
theorem ljDeriv_sCombinator_size : ljDeriv_sCombinator.size = 10 := by
  simp [ljDeriv_sCombinator, sCombinatorDeriv, sCombinatorDerivIn]

/-- Size bound `ljDeriv_sCombinator.size ≤ 11`. -/
theorem ljDeriv_sCombinator_size_le : ljDeriv_sCombinator.size ≤ 11 := by
  rw [ljDeriv_sCombinator_size]
  decide

/-- Linear-chain Esenin-Volpin frame of depth `k` over `toyProp3Lang` refuting Soundness for the
S-combinator: `p0` holds from depth `k - 1` upward, `p1` at depth `k`, and `p2` nowhere. -/
def soundnessCounterFrame (k : ℕ) (_hk : 2 ≤ k) :
    VolpinFrame toyProp3Lang (Fin (k + 1)) Unit where
  tree_pred_linear _ u₁ u₂ _ _ := le_total u₁ u₂
  dom _ := {()}
  dom_finite _ := Set.finite_singleton ()
  dom_nonempty _ := ⟨(), Set.mem_singleton ()⟩
  dom_mono _ := Set.Subset.rfl
  delta _ := {()}
  delta_subset _ := Set.Subset.rfl
  relInterp {n} R w _ :=
    match n with
    | 0 =>
      match R.val with
      | 0 => decide (k - 1 ≤ w.val)
      | 1 => decide (k ≤ w.val)
      | _ => false
    | _ + 1 => Empty.elim R
  rel_mono {n} R {w w'} _ hww' h := by
    cases n with
    | zero =>
      change Fin.val w ≤ Fin.val w' at hww'
      rcases R with ⟨r, hr⟩
      match r with
      | 0 =>
        simp only [decide_eq_true_eq] at h ⊢
        omega
      | 1 =>
        simp only [decide_eq_true_eq] at h ⊢
        omega
      | _ + 2 => simp at h
    | succ _ => exact Empty.elim R
  funInterp {n} f _ _ := Empty.elim f
  fun_mem_dom {n} f := Empty.elim f
  fun_mono {n} f := Empty.elim f
  fun_oneStep {n} f := Empty.elim f

/-- Maximal depth of `soundnessCounterFrame k hk` equals `k`. -/
lemma soundnessCounterFrame_maxDepth (k : ℕ) (hk : 2 ≤ k) :
    maxDepth (soundnessCounterFrame k hk) = k := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_worldDepth_eq_maxDepth (soundnessCounterFrame k hk)
    rw [← hw, worldDepth_fin]
    omega
  · have hle := worldDepth_le_maxDepth (soundnessCounterFrame k hk) (Fin.last k)
    simpa [worldDepth_fin] using hle

/-- World `w` forces `p0` in `soundnessCounterFrame k hk` iff `k - 1 ≤ w.val`. -/
lemma forces_soundnessCounterFrame_p0 (k : ℕ) (hk : 2 ≤ k) (w : Fin (k + 1)) :
    Forces (soundnessCounterFrame k hk) p0 Fin.elim0 w ↔ k - 1 ≤ w.val := by
  rw [p0_def, forces_rel0]
  simp [soundnessCounterFrame]

/-- World `w` forces `p1` in `soundnessCounterFrame k hk` iff `k ≤ w.val`. -/
lemma forces_soundnessCounterFrame_p1 (k : ℕ) (hk : 2 ≤ k) (w : Fin (k + 1)) :
    Forces (soundnessCounterFrame k hk) p1 Fin.elim0 w ↔ k ≤ w.val := by
  rw [p1_def, forces_rel0]
  simp [soundnessCounterFrame]

/-- No world forces `p2` in `soundnessCounterFrame k hk`. -/
lemma forces_soundnessCounterFrame_p2 (k : ℕ) (hk : 2 ≤ k) (w : Fin (k + 1)) :
    ¬ Forces (soundnessCounterFrame k hk) p2 Fin.elim0 w := by
  rw [p2_def, forces_rel0]
  simp [soundnessCounterFrame]

/-- At the top world `Fin.last k` of `soundnessCounterFrame k hk`, `sCombinatorFormula` fails. -/
theorem not_kForces_sCombinator (k : ℕ) (hk : 2 ≤ k) :
    ¬ KForces (soundnessCounterFrame k hk) k sCombinatorFormula := by
  rw [kForces_fin_last_iff, forcesSentence_def, sCombinatorFormula_def, forces_imp]
  intro hS
  let M := soundnessCounterFrame k hk
  let w₂ : Fin (k + 1) := ⟨k - 1, by omega⟩
  have hw₂_lt : w₂ < Fin.last k := by
    change k - 1 < k
    omega
  have hw₂_forces : Forces M (p0.imp (p1.imp p2)) Fin.elim0 w₂ := by
    rw [forces_imp]
    intro u₁ hu₁ ⟨u₂, hu₂_lt, hu₂_p0⟩
    rw [forces_soundnessCounterFrame_p0] at hu₂_p0
    change w₂.val ≤ u₁.val at hu₁
    change u₂.val < u₁.val at hu₂_lt
    have hu₁_eq : u₁.val = k := by omega
    rw [forces_imp]
    intro v₁ hv₁ ⟨v₂, hv₂_lt, hv₂_p1⟩
    rw [forces_soundnessCounterFrame_p1] at hv₂_p1
    change u₁.val ≤ v₁.val at hv₁
    change v₂.val < v₁.val at hv₂_lt
    omega
  have hstep := hS (Fin.last k) le_rfl ⟨w₂, hw₂_lt, hw₂_forces⟩
  rw [forces_imp] at hstep
  let w₂' : Fin (k + 1) := ⟨k - 2, by omega⟩
  have hw₂'_lt : w₂' < Fin.last k := by
    change k - 2 < k
    omega
  have hw₂'_forces : Forces M (p0.imp p1) Fin.elim0 w₂' := by
    rw [forces_imp]
    intro u₁ _ ⟨u₂, hu₂_lt, hu₂_p0⟩
    rw [forces_soundnessCounterFrame_p0] at hu₂_p0
    rw [forces_soundnessCounterFrame_p1]
    change u₂.val < u₁.val at hu₂_lt
    omega
  have hstep2 := hstep (Fin.last k) le_rfl ⟨w₂', hw₂'_lt, hw₂'_forces⟩
  rw [forces_imp] at hstep2
  have hw₂_p0 : Forces M p0 Fin.elim0 w₂ :=
    (forces_soundnessCounterFrame_p0 k hk w₂).mpr (by dsimp [w₂]; omega)
  have hp2 := hstep2 (Fin.last k) le_rfl ⟨w₂, hw₂_lt, hw₂_p0⟩
  exact forces_soundnessCounterFrame_p2 k hk (Fin.last k) hp2

/-- In fact, `sCombinatorFormula` is forced at no world of `soundnessCounterFrame k hk`. -/
theorem not_forces_sCombinator_world (k : ℕ) (hk : 2 ≤ k) (w : Fin (k + 1)) :
    ¬ Forces (soundnessCounterFrame k hk) sCombinatorFormula Fin.elim0 w := by
  intro hw
  have hlast : ForcesSentence (soundnessCounterFrame k hk) (Fin.last k) sCombinatorFormula := by
    rw [forcesSentence_def]
    exact forces_mono (Fin.le_last w) hw
  exact not_kForces_sCombinator k hk ((kForces_fin_last_iff _ _).mpr hlast)

/-- Universal refutation of Soundness across every complexity measure `cost` on `LJDeriv`. -/
theorem soundness_refutation :
    ∀ (cost : ∀ {Γ φ}, @LJDeriv toyProp3Lang Γ φ → ℕ),
      ∃ (k : ℕ) (φ : IntSentence toyProp3Lang) (d : LJDeriv [] (liftSentence φ))
        (W U : Type) (_ : Finite W) (_ : PartialOrder W) (_ : OrderBot W)
        (M : VolpinFrame toyProp3Lang W U),
        2 ≤ k ∧ cost d < k ∧ k ≤ maxDepth M ∧ ¬ KForces M k φ := by
  intro cost
  let k := max 2 (cost ljDeriv_sCombinator + 1)
  have hk2 : 2 ≤ k := le_max_left 2 _
  refine ⟨k, sCombinatorFormula, ljDeriv_sCombinator, Fin (k + 1), Unit,
    inferInstance, inferInstance, inferInstance, soundnessCounterFrame k hk2,
    hk2, ?_, ?_, not_kForces_sCombinator k hk2⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right 2 _)
  · have hle := worldDepth_le_maxDepth (soundnessCounterFrame k hk2) (Fin.last k)
    simpa [worldDepth_fin] using hle

/-- Refutation of Soundness specialized to proof depth. -/
theorem soundness_depth_refutation :
    ¬ (∀ (L : FirstOrder.Language.{0, 0}) (k : ℕ) (φ : IntSentence L),
        (∃ d : LJDeriv [] (liftSentence φ), d.depth < k) →
        ∀ (W U : Type) [Finite W] [PartialOrder W] [OrderBot W]
          (M : VolpinFrame L W U), k ≤ maxDepth M → KForces M k φ) := by
  intro h
  obtain ⟨k, φ, d, W, U, _, _, _, M, _, hlt, hmax, hnot⟩ := soundness_refutation LJDeriv.depth
  exact hnot (h toyProp3Lang k φ ⟨d, hlt⟩ W U M hmax)

/-- Refutation of Soundness specialized to proof size. -/
theorem soundness_size_refutation :
    ¬ (∀ (L : FirstOrder.Language.{0, 0}) (k : ℕ) (φ : IntSentence L),
        (∃ d : LJDeriv [] (liftSentence φ), d.size < k) →
        ∀ (W U : Type) [Finite W] [PartialOrder W] [OrderBot W]
          (M : VolpinFrame L W U), k ≤ maxDepth M → KForces M k φ) := by
  intro h
  obtain ⟨k, φ, d, W, U, _, _, _, M, _, hlt, hmax, hnot⟩ := soundness_refutation LJDeriv.size
  exact hnot (h toyProp3Lang k φ ⟨d, hlt⟩ W U M hmax)

/-- Refutation of the depth-accumulation claim (`k₁ + k₂` depth from axioms forced at depth `k₁`):
even with axiom `.top` forced at depth `0` and a `7`-step derivation from `.top` to
`sCombinatorFormula`, `sCombinatorFormula` is not forced at depth `0 + 7 = 7`. -/
theorem going_deeper_refutation :
    ∃ (k₁ k₂ : ℕ) (φ ψ : IntSentence toyProp3Lang)
      (d : LJDeriv [liftSentence φ] (liftSentence ψ))
      (W U : Type) (_ : Finite W) (_ : PartialOrder W) (_ : OrderBot W)
      (M : VolpinFrame toyProp3Lang W U),
      d.depth = k₂ ∧ KForces M k₁ φ ∧ k₁ + k₂ ≤ maxDepth M ∧ ¬ KForces M (k₁ + k₂) ψ := by
  let d : LJDeriv [liftSentence (.top : IntSentence toyProp3Lang)]
      (liftSentence sCombinatorFormula) :=
    (sCombinatorDerivIn [liftSentence (.top : IntSentence toyProp3Lang)]
      (.rel0 (0 : Fin 3)) (.rel0 (1 : Fin 3)) (.rel0 (2 : Fin 3))).castSuccedent (by
      rw [sCombinatorFormula_def, p0_def, p1_def, p2_def]
      simp only [liftSentence_imp, liftSentence_rel0])
  have hd : d.depth = 7 := by
    simp [d, sCombinatorDerivIn]
  let M := soundnessCounterFrame 7 (by decide)
  have hmax : 7 ≤ maxDepth M := by
    have hle := worldDepth_le_maxDepth M (Fin.last 7)
    simpa [worldDepth_fin] using hle
  have htop : KForces M 0 (.top : IntSentence toyProp3Lang) := by
    rw [kForces_def]
    refine ⟨Nat.zero_le _, fun w _ ↦ ?_⟩
    rw [forcesSentence_def, forces_top]
    trivial
  refine ⟨0, 7, .top, sCombinatorFormula, d, Fin 8, Unit, inferInstance, inferInstance,
    inferInstance, M, hd, htop, hmax, ?_⟩
  simpa using not_kForces_sCombinator 7 (by decide)

/-! ### 4. Refutations of Completeness -/

/-- Purely propositional language with one nullary predicate and no functions. -/
abbrev toyProp1Lang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations n := Nat.casesOn n Unit (fun _ ↦ Empty)

/-- Right-nested implicational chain `P → (P → ... → P)` with `m` implications. -/
def chainImp {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (P : IntBoundedFormula L α n) : ℕ → IntBoundedFormula L α n
  | 0 => P
  | m + 1 => P.imp (chainImp P m)

@[simp] lemma chainImp_zero {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (P : IntBoundedFormula L α n) : chainImp P 0 = P := by rfl

@[simp] lemma chainImp_succ {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (P : IntBoundedFormula L α n) (m : ℕ) :
    chainImp P (m + 1) = P.imp (chainImp P m) := by rfl

lemma liftSentence_chainImp_rel0 {L : FirstOrder.Language.{u, v}} (R : L.Relations 0) :
    ∀ m : ℕ, liftSentence (chainImp (.rel0 R : IntSentence L) m) =
      chainImp (.rel0 R : IntFormula L ℕ) m
  | 0 => by simp
  | m + 1 => by simp [liftSentence_chainImp_rel0 R m]

/-- Every non-zero implicational chain `chainImp P (m + 1)` is forced at every world of every
Esenin-Volpin frame. -/
theorem forces_chainImp_succ {L : FirstOrder.Language.{u, v}} {W : Type w} {U : Type u'}
    [Finite W] [PartialOrder W] [OrderBot W] (M : VolpinFrame L W U)
    {n : ℕ} (P : IntBoundedFormula L Empty n) (ρ : Fin n → U) :
    ∀ (m : ℕ) (w : W), Forces M (chainImp P (m + 1)) ρ w := by
  intro m
  induction m with
  | zero =>
    intro w
    rw [chainImp_succ, chainImp_zero, forces_imp]
    rintro w₁ _ ⟨w₂, hw₂, hP⟩
    exact forces_mono_lt hw₂ hP
  | succ m ih =>
    intro w
    rw [chainImp_succ, forces_imp]
    intro w₁ _ _
    exact ih w₁

/-- Every non-zero implicational chain `chainImp P (m + 1)` is `k`-forced in every Volpin frame
of depth at least `k`. -/
theorem kForces_chainImp_succ {L : FirstOrder.Language.{u, v}} {W : Type w} {U : Type u'}
    [Finite W] [PartialOrder W] [OrderBot W] (M : VolpinFrame L W U)
    {k : ℕ} (hk : k ≤ maxDepth M) (P : IntSentence L) (m : ℕ) :
    KForces M k (chainImp P (m + 1)) := by
  rw [kForces_def]
  exact ⟨hk, fun w _ ↦ by rw [forcesSentence_def]; exact forces_chainImp_succ M P Fin.elim0 m w⟩

private theorem ljDeriv_chainImp_lower_bound {L : FirstOrder.Language.{u, v}}
    (R : L.Relations 0) :
    ∀ (n : ℕ) (Γ : List (IntFormula L ℕ)) (φ : IntFormula L ℕ),
      (∀ γ ∈ Γ, γ = .rel0 R) → φ = chainImp (.rel0 R) n →
      ∀ d : LJDeriv Γ φ, n + 1 ≤ d.depth ∧ n + 1 ≤ d.size
  | 0, _, _, _, _, d => ⟨d.one_le_depth, d.one_le_size⟩
  | m + 1, Γ, φ, hΓ, hφ, d => by
    rw [chainImp_succ] at hφ
    cases d with
    | ax hmem =>
      have heq := hΓ _ hmem
      rw [hφ, IntBoundedFormula.rel0_def] at heq
      cases heq
    | botL hmem | andL hmem _ | orL hmem _ _ | impL hmem _ _ | allL hmem _ _
    | exL hmem _ _ _ _ _ =>
      have heq := hΓ _ hmem
      rw [IntBoundedFormula.rel0_def] at heq
      cases heq
    | andR _ _ | orR₁ _ | orR₂ _ | allR _ _ _ _ | exR _ _ =>
      cases hφ
    | impR d' =>
      cases hφ
      have ih := ljDeriv_chainImp_lower_bound R m ((.rel0 R) :: Γ)
        (chainImp (.rel0 R) m) (by
          intro γ hmem'
          rcases List.mem_cons.mp hmem' with heq | h
          · exact heq
          · exact hΓ γ h) rfl d'
      simp only [LJDeriv.depth_impR, LJDeriv.size_impR]
      omega

/-- Every cut-free `LJDeriv` derivation of `chainImp (.rel0 R) (m + 1)` has depth at least
`m + 2`. -/
theorem ljDeriv_chainImp_depth_ge {L : FirstOrder.Language.{u, v}} (R : L.Relations 0)
    (m : ℕ) (d : LJDeriv [] (liftSentence (chainImp (.rel0 R : IntSentence L) (m + 1)))) :
    m + 2 ≤ d.depth := by
  have hd := (ljDeriv_chainImp_lower_bound R (m + 1) [] _
    (fun _ h ↦ by simp at h) (liftSentence_chainImp_rel0 R (m + 1)) d).1
  omega

/-- Every cut-free `LJDeriv` derivation of `chainImp (.rel0 R) (m + 1)` has size at least
`m + 2`. -/
theorem ljDeriv_chainImp_size_ge {L : FirstOrder.Language.{u, v}} (R : L.Relations 0)
    (m : ℕ) (d : LJDeriv [] (liftSentence (chainImp (.rel0 R : IntSentence L) (m + 1)))) :
    m + 2 ≤ d.size := by
  have hs := (ljDeriv_chainImp_lower_bound R (m + 1) [] _
    (fun _ h ↦ by simp at h) (liftSentence_chainImp_rel0 R (m + 1)) d).2
  omega

/-- Refutation of Completeness under `k`-validity (`KForces`): for every `k`, `chainImp P (k + 1)`
is `k`-forced in all Volpin frames of depth `≥ k`, yet has no cut-free `LJDeriv` derivation of
depth `≤ k` or size `≤ k`. -/
theorem completeness_kForces_refutation (k : ℕ) :
    ∃ φ : IntSentence toyProp1Lang,
      (∀ (W : Type w) (U : Type u') [Finite W] [PartialOrder W] [OrderBot W]
        (M : VolpinFrame toyProp1Lang W U), k ≤ maxDepth M → KForces M k φ) ∧
      (¬ ∃ d : LJDeriv [] (liftSentence φ), d.depth ≤ k) ∧
      (¬ ∃ d : LJDeriv [] (liftSentence φ), d.size ≤ k) := by
  refine ⟨chainImp (.rel0 ()) (k + 1),
    fun W U _ _ _ M hk ↦ kForces_chainImp_succ M hk (.rel0 ()) k, ?_, ?_⟩
  · rintro ⟨d, hd⟩
    have hge := ljDeriv_chainImp_depth_ge (L := toyProp1Lang) () k d
    omega
  · rintro ⟨d, hd⟩
    have hge := ljDeriv_chainImp_size_ge (L := toyProp1Lang) () k d
    omega

/-- Left-nested conjunction `((P ∧ P) ∧ ... ) ∧ P` with `m` conjunctions. -/
def leftNestedAnd {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (P : IntBoundedFormula L α n) : ℕ → IntBoundedFormula L α n
  | 0 => P
  | m + 1 => (leftNestedAnd P m).and P

@[simp] lemma leftNestedAnd_zero {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (P : IntBoundedFormula L α n) : leftNestedAnd P 0 = P := by rfl

@[simp] lemma leftNestedAnd_succ {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (P : IntBoundedFormula L α n) (m : ℕ) :
    leftNestedAnd P (m + 1) = (leftNestedAnd P m).and P := by rfl

lemma liftSentence_leftNestedAnd_rel0 {L : FirstOrder.Language.{u, v}} (R : L.Relations 0) :
    ∀ m : ℕ, liftSentence (leftNestedAnd (.rel0 R : IntSentence L) m) =
      leftNestedAnd (.rel0 R : IntFormula L ℕ) m
  | 0 => by simp
  | m + 1 => by simp [liftSentence_leftNestedAnd_rel0 R m]

lemma noQuant_leftNestedAnd_rel0 {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (R : L.Relations 0) :
    ∀ m : ℕ, NoQuant (leftNestedAnd (.rel0 R : IntBoundedFormula L α n) m)
  | 0 => by simp
  | m + 1 => by simp [noQuant_leftNestedAnd_rel0 R m]

lemma evalBool_leftNestedAnd_rel0_true {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (R : L.Relations 0) :
    ∀ m : ℕ, evalBool (fun _ ↦ true) (leftNestedAnd (.rel0 R : IntBoundedFormula L α n) m) = true
  | 0 => by simp
  | m + 1 => by simp [evalBool_leftNestedAnd_rel0_true R m]

/-- Forcing a left-nested `n`-fold conjunction `leftNestedAnd P n` at world `w` requires `w` to
have tree depth at least `n`. -/
theorem forces_leftNestedAnd_depth_ge {L : FirstOrder.Language.{u, v}} {W : Type w} {U : Type u'}
    [Finite W] [PartialOrder W] [OrderBot W] (M : VolpinFrame L W U)
    {m : ℕ} (P : IntBoundedFormula L Empty m) (ρ : Fin m → U) :
    ∀ (n : ℕ) (w : W), Forces M (leftNestedAnd P n) ρ w → n ≤ worldDepth w := by
  intro n
  induction n with
  | zero =>
    intro _ _
    exact Nat.zero_le _
  | succ n ih =>
    intro w hw
    rw [leftNestedAnd_succ, forces_and] at hw
    rcases hw with ⟨w₁, _, hw₁w, _, h₁, _⟩
    have hle := ih w₁ h₁
    have hlt := worldDepth_lt_of_lt hw₁w
    omega

/-- In any Volpin frame of maximal depth `≤ k`, `(leftNestedAnd P (k + 1)).neg` is forced at
every world. -/
theorem forces_leftNestedAnd_neg_of_maxDepth_le {L : FirstOrder.Language.{u, v}}
    {W : Type w} {U : Type u'} [Finite W] [PartialOrder W] [OrderBot W]
    (M : VolpinFrame L W U) {k : ℕ} (hM : maxDepth M ≤ k)
    {m : ℕ} (P : IntBoundedFormula L Empty m) (ρ : Fin m → U) (w : W) :
    Forces M (leftNestedAnd P (k + 1)).neg ρ w := by
  rw [forces_neg]
  rintro w₁ _ ⟨w₂, _, hw₂⟩
  have hge := forces_leftNestedAnd_depth_ge M P ρ (k + 1) w₂ hw₂
  have hle := worldDepth_le_maxDepth M w₂
  omega

/-- Refutation of Completeness under bounded-depth validity (`maxDepth M ≤ k`): for every `k`,
`(leftNestedAnd (.rel0 ()) (k + 1)).neg` is forced at every world of every Volpin frame of
maximal depth `≤ k`, yet has no cut-free `LJDeriv` derivation of any depth or size. -/
theorem completeness_boundedDepth_refutation (k : ℕ) :
    ∃ φ : IntSentence toyProp1Lang,
      (∀ (W : Type w) (U : Type u') [Finite W] [PartialOrder W] [OrderBot W]
        (M : VolpinFrame toyProp1Lang W U),
        maxDepth M ≤ k →
          (∀ w : W, ForcesSentence M w φ) ∧
          (∀ m : ℕ, m ≤ maxDepth M → KForces M m φ)) ∧
      ¬ Nonempty (LJDeriv [] (liftSentence φ)) := by
  let φ : IntSentence toyProp1Lang := (leftNestedAnd (.rel0 ()) (k + 1)).neg
  refine ⟨φ, ?_, ?_⟩
  · intro W U _ _ _ M hM
    have hforce : ∀ w : W, ForcesSentence M w φ := fun w ↦ by
      rw [forcesSentence_def]
      exact forces_leftNestedAnd_neg_of_maxDepth_le M hM (.rel0 ()) Fin.elim0 w
    exact ⟨hforce, fun m hm ↦ (kForces_def _ _ _).mpr ⟨hm, fun w _ ↦ hforce w⟩⟩
  · rintro ⟨d⟩
    have hnq : NoQuant (liftSentence φ) := by
      simp only [φ, liftSentence_neg, noQuant_neg,
        liftSentence_leftNestedAnd_rel0 (L := toyProp1Lang)]
      exact noQuant_leftNestedAnd_rel0 (L := toyProp1Lang) () (k + 1)
    have hbool := ljDeriv_sound_bool (fun _ ↦ true) (fun _ h ↦ by simp at h)
      hnq d (fun _ h ↦ by simp at h)
    simp only [φ, liftSentence_neg, evalBool_neg,
      liftSentence_leftNestedAnd_rel0 (L := toyProp1Lang),
      evalBool_leftNestedAnd_rel0_true (L := toyProp1Lang)] at hbool
    simp at hbool

end Papers.arxiv_2311_17931
