module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Aymeric Dieuleveut,
   Adrien Taylor, "On Fundamental Proof Structures in First-Order Optimization",
   arXiv:2310.02015, https://arxiv.org/abs/2310.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Black-Box Oracle Equivalence and Interpolation Conditions for Smooth Strongly Convex Functions

Formalization of Section 1 (Eq. `(OPT)`, black-box oracle model) and
Section 2.2 (implicit function classes, `\sim_{(P)}` quotient reduction, `F_{μ,L}`
equivalence, and Eq. `(IC)` necessity & sufficiency)
of Baptiste Goujaud, Aymeric Dieuleveut, and Adrien Taylor, *On Fundamental Proof Structures in
First-Order Optimization* (`arXiv:2310.02015`, `arxiv_version.tex`).

## Main declarations

* `Papers.arxiv_2310_02015.blackBoxIter`, `Papers.arxiv_2310_02015.blackBoxRun`,
  `Papers.arxiv_2310_02015.blackBoxRunFromOracle`, `Papers.arxiv_2310_02015.worstCaseValOn`,
  `Papers.arxiv_2310_02015.worstCaseVal`:
  black-box oracle trajectories `(x_t)_{t ≤ T}` and the worst-case optimization problem
  Eq. `(P)` (maximizing over dimensions `d ≥ 1` with `X = EuclideanSpace ℝ (Fin d)`)
  over global minimizers `IsMinOn f Set.univ xStar`.
* `Papers.arxiv_2310_02015.OracleEquiv`, `Papers.arxiv_2310_02015.oracleEquiv_equivalence`,
  `Papers.arxiv_2310_02015.oracleSetoid`, `Papers.arxiv_2310_02015.OracleEquiv.blackBoxRun_eq`,
  `Papers.arxiv_2310_02015.OracleEquiv.perf_eq`,
  `Papers.arxiv_2310_02015.ReachableOracleTuple`,
  `Papers.arxiv_2310_02015.worstCaseValOn_eq_iSup_reachable`,
  `Papers.arxiv_2310_02015.worstCaseVal_eq_iSup_reachable`:
  trajectory oracle equivalence `\sim_{(P)}`, invariance of black-box runs and oracle-dependent
  performance metrics, quotient injection, and reduction of `worstCaseVal` to reachable oracle
  tuples.
* `Papers.arxiv_2310_02015.IsSmoothStrongConvex`,
  `Papers.arxiv_2310_02015.isSmoothStrongConvex_iff_ineqs`:
  `L`-smooth `μ`-strongly convex functions (`0 ≤ μ ≤ L`) on real inner product spaces and
  equivalence with the two quadratic inequalities (169)–(170).
* `Papers.arxiv_2310_02015.icMuL`, `Papers.arxiv_2310_02015.SatisfiesICMuL`,
  `Papers.arxiv_2310_02015.satisfiesICMuL_of_isSmoothStrongConvex`,
  `Papers.arxiv_2310_02015.exists_isSmoothStrongConvex_interpolant_of_satisfiesICMuL`,
  `Papers.arxiv_2310_02015.exists_isSmoothStrongConvex_interpolant`:
  interpolation conditions Eq. `(IC)` for `F_{μ,L}`, necessity for `0 ≤ μ ≤ L`, and
  constructive sufficiency on real Hilbert spaces for `0 < μ ≤ L` (Taylor–Hendrickx–Glineur 2017,
  Theorem 4) via Moreau–Yosida envelopes.
* `Papers.arxiv_2310_02015.isSmoothStrongConvex_witness2`,
  `Papers.arxiv_2310_02015.satisfiesICMuL_witness2`,
  `Papers.arxiv_2310_02015.witnessOracleEquiv_blackBoxRun`:
  non-scalar anisotropic witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2310.02015`):

* Section 1, lines 29–69: `blackBoxIter`, `blackBoxRun`,
  `worstCaseVal`.
* Section 2.2, lines 151–162: `OracleEquiv`,
  `oracleEquiv_equivalence`, `oracleSetoid`, `OracleEquiv.blackBoxRun_eq`,
  `OracleEquiv.perf_eq`, `oracleTupleOfQuot`, `oracleTupleOfQuot_injective`,
  `ReachableOracleTuple`, `worstCaseVal_eq_iSup_reachable`.
* Example 2.2, lines 164–199, and Eq. `(IC)` (lines 177–178), citing
  Taylor–Hendrickx–Glineur (2017, Theorem 4): `IsSmoothStrongConvex`,
  `isSmoothStrongConvex_iff_ineqs`, `icMuL`, `SatisfiesICMuL`,
  `satisfiesICMuL_of_isSmoothStrongConvex`,
  `exists_isSmoothStrongConvex_interpolant_of_satisfiesICMuL`,
  `exists_isSmoothStrongConvex_interpolant`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2310_02015

/-! ### Section 1: Black-box oracle model and worst-case optimization problem -/

section BlackBoxModel

variable {X Ω : Type*}

/-- Recursive black-box oracle trajectory `(x_t)_{t ∈ ℕ}` starting at `x₀`, where at step `t + 1`
the algorithm applies `update t` to the history `((x_s, O f x_s))_{s ≤ t}`. -/
@[nolint defsWithUnderscore]
def blackBoxIter (O : (X → ℝ) → X → Ω)
    (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X)
    (f : X → ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | t + 1 =>
    update t fun s : Fin (t + 1) ↦
      (blackBoxIter O update f x₀ s.1, O f (blackBoxIter O update f x₀ s.1))

/-- Base step `t = 0` of `blackBoxIter`. -/
@[simp]
theorem blackBoxIter_zero (O : (X → ℝ) → X → Ω)
    (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X) (f : X → ℝ) (x₀ : X) :
    blackBoxIter O update f x₀ 0 = x₀ := by
  conv_lhs => unfold blackBoxIter

/-- Recursive step `t + 1` of `blackBoxIter`. -/
@[simp]
theorem blackBoxIter_succ (O : (X → ℝ) → X → Ω)
    (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X) (f : X → ℝ) (x₀ : X) (t : ℕ) :
    blackBoxIter O update f x₀ (t + 1) =
      update t fun s : Fin (t + 1) ↦
        (blackBoxIter O update f x₀ s.1, O f (blackBoxIter O update f x₀ s.1)) := by
  conv_lhs => unfold blackBoxIter

/-- Finite-horizon black-box oracle trajectory `(x_t)_{t ≤ T}` generated by `(O, update)` on `f`
from `x₀`. -/
@[nolint defsWithUnderscore]
def blackBoxRun (O : (X → ℝ) → X → Ω)
    (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X)
    (f : X → ℝ) (T : ℕ) (x₀ : X) : Fin (T + 1) → X :=
  fun t ↦ blackBoxIter O update f x₀ t.1

/-- Definitional formula for `blackBoxRun`. -/
theorem blackBoxRun_def (O : (X → ℝ) → X → Ω)
    (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X)
    (f : X → ℝ) (T : ℕ) (x₀ : X) :
    blackBoxRun O update f T x₀ = fun t ↦ blackBoxIter O update f x₀ t.1 := by
  unfold blackBoxRun
  rfl

/-- Pointwise evaluation of `blackBoxRun`. -/
@[simp]
theorem blackBoxRun_apply (O : (X → ℝ) → X → Ω)
    (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X)
    (f : X → ℝ) (T : ℕ) (x₀ : X) (t : Fin (T + 1)) :
    blackBoxRun O update f T x₀ t = blackBoxIter O update f x₀ t.1 := by
  unfold blackBoxRun
  rfl

/-- Recursive trajectory computed directly from a prescribed sequence of oracle outputs
`o : Fin (T + 1) → Ω` up to horizon `T`. -/
@[nolint defsWithUnderscore]
def blackBoxIterFromOracle {T : ℕ}
    (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X)
    (o : Fin (T + 1) → Ω) (x₀ : X) : (t : ℕ) → t ≤ T → X
  | 0, _ => x₀
  | t + 1, ht =>
    update t fun s : Fin (t + 1) ↦
      have hs : s.1 ≤ T := by omega
      (blackBoxIterFromOracle update o x₀ s.1 hs, o ⟨s.1, Nat.lt_succ_of_le hs⟩)

/-- Base step `t = 0` of `blackBoxIterFromOracle`. -/
@[simp]
theorem blackBoxIterFromOracle_zero {T : ℕ}
    (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X)
    (o : Fin (T + 1) → Ω) (x₀ : X) (h0 : 0 ≤ T) :
    blackBoxIterFromOracle update o x₀ 0 h0 = x₀ := by
  conv_lhs => unfold blackBoxIterFromOracle

/-- Recursive step `t + 1` of `blackBoxIterFromOracle`. -/
@[simp]
theorem blackBoxIterFromOracle_succ {T : ℕ}
    (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X)
    (o : Fin (T + 1) → Ω) (x₀ : X) (t : ℕ) (ht : t + 1 ≤ T) :
    blackBoxIterFromOracle update o x₀ (t + 1) ht =
      update t fun s : Fin (t + 1) ↦
        have hs : s.1 ≤ T := by omega
        (blackBoxIterFromOracle update o x₀ s.1 hs, o ⟨s.1, Nat.lt_succ_of_le hs⟩) := by
  conv_lhs => unfold blackBoxIterFromOracle

/-- Finite-horizon trajectory `(x_t)_{t ≤ T}` determined directly by an oracle tuple
`o : Fin (T + 1) → Ω`. -/
@[nolint defsWithUnderscore]
def blackBoxRunFromOracle
    (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X)
    {T : ℕ} (o : Fin (T + 1) → Ω) (x₀ : X) : Fin (T + 1) → X :=
  fun t ↦ blackBoxIterFromOracle update o x₀ t.1 (Nat.le_of_lt_succ t.2)

/-- Pointwise evaluation of `blackBoxRunFromOracle`. -/
@[simp]
theorem blackBoxRunFromOracle_apply
    (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X)
    {T : ℕ} (o : Fin (T + 1) → Ω) (x₀ : X) (t : Fin (T + 1)) :
    blackBoxRunFromOracle update o x₀ t =
      blackBoxIterFromOracle update o x₀ t.1 (Nat.le_of_lt_succ t.2) := by
  unfold blackBoxRunFromOracle
  rfl

private lemma blackBoxIter_eq_blackBoxIterFromOracle {T : ℕ}
    (O : (X → ℝ) → X → Ω) (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X)
    (f : X → ℝ) (x₀ : X) (o : Fin (T + 1) → Ω)
    (ho : ∀ t : Fin (T + 1), O f (blackBoxIter O update f x₀ t.1) = o t) :
    ∀ (t : ℕ) (ht : t ≤ T),
      blackBoxIter O update f x₀ t = blackBoxIterFromOracle update o x₀ t ht
  | 0, _ => by simp
  | t + 1, ht => by
    simp only [blackBoxIter_succ, blackBoxIterFromOracle_succ]
    congr 1
    funext s
    have hs : s.1 ≤ T := by omega
    have hrec := blackBoxIter_eq_blackBoxIterFromOracle O update f x₀ o ho s.1 hs
    have ho_s := ho ⟨s.1, Nat.lt_succ_of_le hs⟩
    exact Prod.ext hrec ho_s

/-- If `o t = O f (x_t)` for all `t ≤ T`, then `blackBoxRun O update f T x₀` coincides with
`blackBoxRunFromOracle update o x₀`. -/
theorem blackBoxRun_eq_blackBoxRunFromOracle {T : ℕ}
    (O : (X → ℝ) → X → Ω) (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X)
    (f : X → ℝ) (x₀ : X) (o : Fin (T + 1) → Ω)
    (ho : ∀ t : Fin (T + 1), O f (blackBoxRun O update f T x₀ t) = o t) :
    blackBoxRun O update f T x₀ = blackBoxRunFromOracle update o x₀ := by
  funext t
  exact blackBoxIter_eq_blackBoxIterFromOracle O update f x₀ o ho t.1 (Nat.le_of_lt_succ t.2)

/-- Worst-case optimization value in `EReal` on a fixed ambient domain `X` of a performance
metric `P f xStar (x_t)_{t ≤ T}` over functions `f ∈ F`, global minimizers
`IsMinOn f Set.univ xStar`, and initial iterates `x₀ ∈ N xStar`. -/
@[nolint defsWithUnderscore]
def worstCaseValOn (F : Set (X → ℝ)) (O : (X → ℝ) → X → Ω)
    (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X)
    (N : X → Set X) (T : ℕ) (P : (X → ℝ) → X → (Fin (T + 1) → X) → ℝ) : EReal :=
  ⨆ (f : X → ℝ) (_ : f ∈ F) (xStar : X) (_ : IsMinOn f Set.univ xStar)
    (x₀ : X) (_ : x₀ ∈ N xStar),
    (P f xStar (blackBoxRun O update f T x₀) : EReal)

/-- Definitional formula for `worstCaseValOn`. -/
theorem worstCaseValOn_def (F : Set (X → ℝ)) (O : (X → ℝ) → X → Ω)
    (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X)
    (N : X → Set X) (T : ℕ) (P : (X → ℝ) → X → (Fin (T + 1) → X) → ℝ) :
    worstCaseValOn F O update N T P =
      ⨆ (f : X → ℝ) (_ : f ∈ F) (xStar : X) (_ : IsMinOn f Set.univ xStar)
        (x₀ : X) (_ : x₀ ∈ N xStar),
        (P f xStar (blackBoxRun O update f T x₀) : EReal) := by
  unfold worstCaseValOn
  rfl

end BlackBoxModel

section DimFreeWorstCase

universe u

/-- Worst-case optimization value Eq. `(P)` (Section 1, line 51) in `EReal`,
maximizing over all dimensions `d ≥ 1` with `X = EuclideanSpace ℝ (Fin d)`, functions `f ∈ F d`,
global minimizers `IsMinOn f Set.univ xStar`, and initial iterates `x₀ ∈ N d xStar`. -/
@[nolint defsWithUnderscore]
def worstCaseVal {Ω : ℕ → Type u}
    (F : (d : ℕ) → Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (O : (d : ℕ) → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → Ω d)
    (update : (d : ℕ) → (t : ℕ) →
      (Fin (t + 1) → EuclideanSpace ℝ (Fin d) × Ω d) → EuclideanSpace ℝ (Fin d))
    (N : (d : ℕ) → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (T : ℕ)
    (P : (d : ℕ) → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) →
      (Fin (T + 1) → EuclideanSpace ℝ (Fin d)) → ℝ) : EReal :=
  ⨆ (d : ℕ) (_ : 1 ≤ d), worstCaseValOn (F d) (O d) (update d) (N d) T (P d)

/-- Definitional formula for `worstCaseVal`. -/
theorem worstCaseVal_def {Ω : ℕ → Type u}
    (F : (d : ℕ) → Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (O : (d : ℕ) → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → Ω d)
    (update : (d : ℕ) → (t : ℕ) →
      (Fin (t + 1) → EuclideanSpace ℝ (Fin d) × Ω d) → EuclideanSpace ℝ (Fin d))
    (N : (d : ℕ) → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (T : ℕ)
    (P : (d : ℕ) → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) →
      (Fin (T + 1) → EuclideanSpace ℝ (Fin d)) → ℝ) :
    worstCaseVal F O update N T P =
      ⨆ (d : ℕ) (_ : 1 ≤ d)
        (f : EuclideanSpace ℝ (Fin d) → ℝ) (_ : f ∈ F d)
        (xStar : EuclideanSpace ℝ (Fin d)) (_ : IsMinOn f Set.univ xStar)
        (x₀ : EuclideanSpace ℝ (Fin d)) (_ : x₀ ∈ N d xStar),
        (P d f xStar (blackBoxRun (O d) (update d) f T x₀) : EReal) := by
  rfl

end DimFreeWorstCase

/-! ### Section 2.2: Trajectory oracle equivalence and quotient reduction -/

section OracleQuotient

variable {X Ω : Type*}

/-- Trajectory oracle equivalence `\sim_{(P)}` (Section 2.2, line 156): `f₁` and `f₂` produce
identical oracle outputs on every iterate `x t` (`t ≤ T`) and at the optimizer `xStar`. -/
@[nolint defsWithUnderscore]
def OracleEquiv {T : ℕ} (O : (X → ℝ) → X → Ω) (x : Fin (T + 1) → X) (xStar : X)
    (f₁ f₂ : X → ℝ) : Prop :=
  (∀ t : Fin (T + 1), O f₁ (x t) = O f₂ (x t)) ∧ O f₁ xStar = O f₂ xStar

/-- Definitional formula for `OracleEquiv`. -/
theorem oracleEquiv_def {T : ℕ} (O : (X → ℝ) → X → Ω) (x : Fin (T + 1) → X) (xStar : X)
    (f₁ f₂ : X → ℝ) :
    OracleEquiv O x xStar f₁ f₂ =
      ((∀ t : Fin (T + 1), O f₁ (x t) = O f₂ (x t)) ∧ O f₁ xStar = O f₂ xStar) := by
  unfold OracleEquiv
  rfl

/-- Characterization of `OracleEquiv`. -/
theorem oracleEquiv_iff {T : ℕ} {O : (X → ℝ) → X → Ω} {x : Fin (T + 1) → X} {xStar : X}
    {f₁ f₂ : X → ℝ} :
    OracleEquiv O x xStar f₁ f₂ ↔
      (∀ t : Fin (T + 1), O f₁ (x t) = O f₂ (x t)) ∧ O f₁ xStar = O f₂ xStar := by
  unfold OracleEquiv
  rfl

/-- `OracleEquiv O x xStar` is an equivalence relation on `X → ℝ`. -/
theorem oracleEquiv_equivalence {T : ℕ} (O : (X → ℝ) → X → Ω) (x : Fin (T + 1) → X) (xStar : X) :
    Equivalence (OracleEquiv O x xStar) where
  refl _ := ⟨fun _ ↦ rfl, rfl⟩
  symm h := ⟨fun t ↦ (h.1 t).symm, h.2.symm⟩
  trans h₁₂ h₂₃ := ⟨fun t ↦ (h₁₂.1 t).trans (h₂₃.1 t), h₁₂.2.trans h₂₃.2⟩

/-- The `Setoid` on `X → ℝ` induced by `OracleEquiv O x xStar`. -/
@[nolint defsWithUnderscore]
def oracleSetoid {T : ℕ} (O : (X → ℝ) → X → Ω) (x : Fin (T + 1) → X) (xStar : X) :
    Setoid (X → ℝ) where
  r := OracleEquiv O x xStar
  iseqv := oracleEquiv_equivalence O x xStar

private lemma blackBoxIter_eq_of_forall_oracle_eq {T : ℕ}
    (O : (X → ℝ) → X → Ω) (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X)
    (f₁ f₂ : X → ℝ) (x₀ : X)
    (h : ∀ t : Fin (T + 1), O f₁ (blackBoxIter O update f₁ x₀ t.1) =
      O f₂ (blackBoxIter O update f₁ x₀ t.1)) :
    ∀ (t : ℕ) (_ht : t ≤ T),
      blackBoxIter O update f₁ x₀ t = blackBoxIter O update f₂ x₀ t
  | 0, _ => by simp
  | t + 1, ht => by
    simp only [blackBoxIter_succ]
    congr 1
    funext s
    have hs : s.1 ≤ T := by omega
    have hrec := blackBoxIter_eq_of_forall_oracle_eq O update f₁ f₂ x₀ h s.1 hs
    have ho := h ⟨s.1, Nat.lt_succ_of_le hs⟩
    exact Prod.ext hrec (by rw [← hrec]; exact ho)

/-- If `f₁` and `f₂` are `OracleEquiv` along `blackBoxRun O update f₁ T x₀`, then they generate the
exact same finite-horizon black-box trajectory. -/
theorem OracleEquiv.blackBoxRun_eq {T : ℕ}
    {O : (X → ℝ) → X → Ω} {update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X}
    {f₁ f₂ : X → ℝ} {x₀ : X} {xStar : X}
    (heq : OracleEquiv O (blackBoxRun O update f₁ T x₀) xStar f₁ f₂) :
    blackBoxRun O update f₁ T x₀ = blackBoxRun O update f₂ T x₀ := by
  funext t
  exact blackBoxIter_eq_of_forall_oracle_eq O update f₁ f₂ x₀ heq.1 t.1 (Nat.le_of_lt_succ t.2)

/-- Any performance metric depending on `f` solely through `(O f (x t))_{t ≤ T}` and `O f xStar` is
invariant under `OracleEquiv`. -/
theorem OracleEquiv.perf_eq {T : ℕ}
    {O : (X → ℝ) → X → Ω} {x : Fin (T + 1) → X} {xStar : X} {f₁ f₂ : X → ℝ}
    (P : (Fin (T + 1) → X) → X → (Fin (T + 1) → Ω) → Ω → ℝ)
    (heq : OracleEquiv O x xStar f₁ f₂) :
    P x xStar (fun t ↦ O f₁ (x t)) (O f₁ xStar) =
      P x xStar (fun t ↦ O f₂ (x t)) (O f₂ xStar) := by
  have h1 : (fun t ↦ O f₁ (x t)) = (fun t ↦ O f₂ (x t)) := funext heq.1
  rw [h1, heq.2]

/-- The oracle-tuple map `f ↦ ((O f (x t))_{t ≤ T}, O f xStar)` descends to the quotient
`Quotient (oracleSetoid O x xStar)`. -/
@[nolint defsWithUnderscore]
def oracleTupleOfQuot {T : ℕ} (O : (X → ℝ) → X → Ω) (x : Fin (T + 1) → X) (xStar : X) :
    Quotient (oracleSetoid O x xStar) → (Fin (T + 1) → Ω) × Ω :=
  Quotient.lift (fun f ↦ (fun t ↦ O f (x t), O f xStar)) fun _ _ h ↦
    Prod.ext (funext h.1) h.2

/-- The descended map `oracleTupleOfQuot` on `Quotient (oracleSetoid O x xStar)` is injective. -/
theorem oracleTupleOfQuot_injective {T : ℕ} (O : (X → ℝ) → X → Ω) (x : Fin (T + 1) → X)
    (xStar : X) :
    Function.Injective (oracleTupleOfQuot O x xStar) := by
  intro q₁ q₂ h
  induction q₁ using Quotient.inductionOn with
  | h f₁ =>
    induction q₂ using Quotient.inductionOn with
    | h f₂ =>
      apply Quotient.sound
      exact ⟨fun t ↦ congr_fun (congr_arg Prod.fst h) t, congr_arg Prod.snd h⟩

/-- Set of oracle tuples `((O_t)_{t ≤ T}, O_⋆)` reachable by some function `f ∈ F` admitting
`xStar` as a global minimizer (Section 2.2, line 155). -/
@[nolint defsWithUnderscore]
def ReachableOracleTuple {T : ℕ} (F : Set (X → ℝ)) (O : (X → ℝ) → X → Ω)
    (x : Fin (T + 1) → X) (xStar : X) : Set ((Fin (T + 1) → Ω) × Ω) :=
  {p | ∃ f ∈ F, IsMinOn f Set.univ xStar ∧
    (∀ t : Fin (T + 1), O f (x t) = p.1 t) ∧ O f xStar = p.2}

/-- Definitional formula for `ReachableOracleTuple`. -/
theorem reachableOracleTuple_def {T : ℕ} (F : Set (X → ℝ)) (O : (X → ℝ) → X → Ω)
    (x : Fin (T + 1) → X) (xStar : X) :
    ReachableOracleTuple F O x xStar =
      {p | ∃ f ∈ F, IsMinOn f Set.univ xStar ∧
        (∀ t : Fin (T + 1), O f (x t) = p.1 t) ∧ O f xStar = p.2} := by
  unfold ReachableOracleTuple
  rfl

/-- Characterization of membership in `ReachableOracleTuple`. -/
theorem reachableOracleTuple_iff {T : ℕ} {F : Set (X → ℝ)} {O : (X → ℝ) → X → Ω}
    {x : Fin (T + 1) → X} {xStar : X} {p : (Fin (T + 1) → Ω) × Ω} :
    p ∈ ReachableOracleTuple F O x xStar ↔
      ∃ f ∈ F, IsMinOn f Set.univ xStar ∧
        (∀ t : Fin (T + 1), O f (x t) = p.1 t) ∧ O f xStar = p.2 := by
  unfold ReachableOracleTuple
  rfl

/-- Fixed-domain quotient reduction (Section 2.2, line 160): for any oracle-dependent
performance metric `P`, `worstCaseValOn` equals the supremum over reachable oracle tuples
`p ∈ ReachableOracleTuple F O (blackBoxRunFromOracle update p.1 x₀) xStar`. -/
theorem worstCaseValOn_eq_iSup_reachable
    (F : Set (X → ℝ)) (O : (X → ℝ) → X → Ω)
    (update : (t : ℕ) → (Fin (t + 1) → X × Ω) → X)
    (N : X → Set X) (T : ℕ)
    (P : (Fin (T + 1) → X) → X → (Fin (T + 1) → Ω) → Ω → ℝ) :
    worstCaseValOn F O update N T
        (fun f xStar x ↦ P x xStar (fun t ↦ O f (x t)) (O f xStar)) =
      ⨆ (xStar : X) (x₀ : X) (_ : x₀ ∈ N xStar)
        (p : (Fin (T + 1) → Ω) × Ω)
        (_ : p ∈ ReachableOracleTuple F O
          (blackBoxRunFromOracle update p.1 x₀) xStar),
        (P (blackBoxRunFromOracle update p.1 x₀) xStar p.1 p.2 : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun xStar ↦ iSup_le fun hmin ↦
      iSup_le fun x₀ ↦ iSup_le fun hx₀ ↦ ?_
    set x := blackBoxRun O update f T x₀
    set p : (Fin (T + 1) → Ω) × Ω := (fun t ↦ O f (x t), O f xStar)
    have hx_eq : x = blackBoxRunFromOracle update p.1 x₀ :=
      blackBoxRun_eq_blackBoxRunFromOracle O update f x₀ p.1 fun _ ↦ rfl
    have hp_reach : p ∈ ReachableOracleTuple F O
        (blackBoxRunFromOracle update p.1 x₀) xStar :=
      ⟨f, hf, hmin, fun t ↦ by rw [← hx_eq], rfl⟩
    have hval : P x xStar (fun t ↦ O f (x t)) (O f xStar) =
        P (blackBoxRunFromOracle update p.1 x₀) xStar p.1 p.2 := by
      rw [← hx_eq]
    dsimp only
    rw [hval]
    exact le_iSup_of_le xStar (le_iSup_of_le x₀ (le_iSup_of_le hx₀
      (le_iSup_of_le p (le_iSup_of_le hp_reach le_rfl))))
  · refine iSup_le fun xStar ↦ iSup_le fun x₀ ↦ iSup_le fun hx₀ ↦ iSup_le fun p ↦
      iSup_le fun hp ↦ ?_
    rcases hp with ⟨f, hf, hmin, hp1, hp2⟩
    set x := blackBoxRunFromOracle update p.1 x₀
    have hiter : ∀ (t : ℕ) (ht : t ≤ T),
        blackBoxIter O update f x₀ t = blackBoxIterFromOracle update p.1 x₀ t ht := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        cases t with
        | zero => simp
        | succ t =>
          simp only [blackBoxIter_succ, blackBoxIterFromOracle_succ]
          congr 1
          funext s
          have hs : s.1 ≤ T := by omega
          have hrec := ih s.1 s.2 hs
          have ho_s : O f (blackBoxIterFromOracle update p.1 x₀ s.1 hs) =
              p.1 ⟨s.1, Nat.lt_succ_of_le hs⟩ := hp1 ⟨s.1, Nat.lt_succ_of_le hs⟩
          exact Prod.ext hrec (by rw [hrec]; exact ho_s)
    have hx_run : blackBoxRun O update f T x₀ = x := by
      funext t
      exact hiter t.1 (Nat.le_of_lt_succ t.2)
    have hval : (P x xStar p.1 p.2 : EReal) =
        (P (blackBoxRun O update f T x₀) xStar
          (fun t ↦ O f (blackBoxRun O update f T x₀ t)) (O f xStar) : EReal) := by
      rw [hx_run, hp2]
      congr 2
      funext t
      exact (hp1 t).symm
    rw [hval]
    exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le xStar (le_iSup_of_le hmin
      (le_iSup_of_le x₀ (le_iSup_of_le hx₀ le_rfl)))))

end OracleQuotient

section DimFreeQuotient

/-- Quotient reduction of Eq. `(P)` (Section 2.2, lines 160, 185): for any
dimension-indexed oracle-dependent performance metric `P`, `worstCaseVal` equals the supremum
over dimensions `d ≥ 1` and reachable oracle tuples
`p ∈ ReachableOracleTuple (F d) (O d) (blackBoxRunFromOracle (update d) p.1 x₀) xStar`. -/
theorem worstCaseVal_eq_iSup_reachable
    {Ω : ℕ → Type*}
    (F : (d : ℕ) → Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (O : (d : ℕ) → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → Ω d)
    (update : (d : ℕ) → (t : ℕ) →
      (Fin (t + 1) → EuclideanSpace ℝ (Fin d) × Ω d) → EuclideanSpace ℝ (Fin d))
    (N : (d : ℕ) → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (T : ℕ)
    (P : (d : ℕ) → (Fin (T + 1) → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → (Fin (T + 1) → Ω d) → Ω d → ℝ) :
    worstCaseVal F O update N T
        (fun d f xStar x ↦ P d x xStar (fun t ↦ O d f (x t)) (O d f xStar)) =
      ⨆ (d : ℕ) (_ : 1 ≤ d)
        (xStar : EuclideanSpace ℝ (Fin d))
        (x₀ : EuclideanSpace ℝ (Fin d)) (_ : x₀ ∈ N d xStar)
        (p : (Fin (T + 1) → Ω d) × Ω d)
        (_ : p ∈ ReachableOracleTuple (F d) (O d)
          (blackBoxRunFromOracle (update d) p.1 x₀) xStar),
        (P d (blackBoxRunFromOracle (update d) p.1 x₀) xStar p.1 p.2 : EReal) := by
  simp only [worstCaseVal, worstCaseValOn_eq_iSup_reachable]

end DimFreeQuotient

/-! ### Section 2.2: Smooth strongly convex functions -/

section SmoothStrongConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The class `F_{μ,L}` of `L`-smooth and `μ`-strongly convex functions (`0 ≤ μ ≤ L`) with
gradient field `g` on a real Hilbert space `E`. -/
@[nolint defsWithUnderscore]
def IsSmoothStrongConvex (L μ : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  0 ≤ μ ∧ μ ≤ L ∧ Differentiable ℝ f ∧ StrongConvexOn Set.univ μ f ∧
    TauCeti.HasLipschitzGrad L f g ∧ ∀ x, HasGradientAt f (g x) x

/-- Definitional formula for `IsSmoothStrongConvex`. -/
theorem isSmoothStrongConvex_def (L μ : ℝ) (f : E → ℝ) (g : E → E) :
    IsSmoothStrongConvex L μ f g =
      (0 ≤ μ ∧ μ ≤ L ∧ Differentiable ℝ f ∧ StrongConvexOn Set.univ μ f ∧
        TauCeti.HasLipschitzGrad L f g ∧ ∀ x, HasGradientAt f (g x) x) := by
  unfold IsSmoothStrongConvex
  rfl

/-- Characterization of `IsSmoothStrongConvex`. -/
theorem isSmoothStrongConvex_iff {L μ : ℝ} {f : E → ℝ} {g : E → E} :
    IsSmoothStrongConvex L μ f g ↔
      0 ≤ μ ∧ μ ≤ L ∧ Differentiable ℝ f ∧ StrongConvexOn Set.univ μ f ∧
        TauCeti.HasLipschitzGrad L f g ∧ ∀ x, HasGradientAt f (g x) x := by
  unfold IsSmoothStrongConvex
  rfl

private lemma hasGradientAt_half_mul_norm_sq (c : ℝ) (z : E) :
    HasGradientAt (fun w : E ↦ c / 2 * ‖w‖ ^ 2) (c • z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_smul (c / 2)) using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

private lemma hasGradientAt_add_fun {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun w ↦ f₁ w + f₂ w) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.1 h₁).add (hasGradientAt_iff_hasFDerivAt.1 h₂)

private lemma hasGradientAt_sub_fun {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun w ↦ f₁ w - f₂ w) (g₁ - g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact (hasGradientAt_iff_hasFDerivAt.1 h₁).sub (hasGradientAt_iff_hasFDerivAt.1 h₂)

private lemma hasGradientAt_const_add_fun (c : ℝ) {f : E → ℝ} {g x : E}
    (h : HasGradientAt f g x) :
    HasGradientAt (fun w ↦ c + f w) g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hasGradientAt_iff_hasFDerivAt.1 h).const_add c

private lemma hasGradientAt_comp_sub_const_fun {f : E → ℝ} {g : E} (x c : E)
    (h : HasGradientAt f g (x - c)) :
    HasGradientAt (fun w ↦ f (w - c)) g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun w : E ↦ w - c) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const c
  exact (hasGradientAt_iff_hasFDerivAt.1 h).comp x hsub

private lemma hasLipschitzGrad_of_quad_sandwich {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 ≤ L) (hgrad : ∀ x, HasGradientAt f (g x) x)
    (hupper : ∀ x y : E, f x ≤ f y + ⟪g y, x - y⟫ + L / 2 * ‖x - y‖ ^ 2)
    (hconv : ∀ x y : E, f y + ⟪g y, x - y⟫ ≤ f x) :
    TauCeti.HasLipschitzGrad L f g := by
  refine ⟨hL, fun x ↦ hasGradientAt_iff_hasFDerivAt.1 (hgrad x), fun x y ↦ ?_⟩
  rcases hL.eq_or_lt with rfl | hLpos
  · have h1 := hupper (x + (g x - g y)) x
    have h2 := hconv (x + (g x - g y)) y
    have h3 := hupper x y
    simp only [add_sub_cancel_left, zero_div, zero_mul, add_zero] at h1 h3
    have hsub : (x + (g x - g y)) - y = (x - y) + (g x - g y) := by abel
    rw [hsub, inner_add_right, ← add_assoc] at h2
    have h4 : ⟪g y, g x - g y⟫ ≤ ⟪g x, g x - g y⟫ := by
      have h12 : f y + ⟪g y, x - y⟫ + ⟪g y, g x - g y⟫ ≤ f x + ⟪g x, g x - g y⟫ := h2.trans h1
      have h3' : f x + ⟪g y, g x - g y⟫ ≤ f y + ⟪g y, x - y⟫ + ⟪g y, g x - g y⟫ :=
        add_le_add_left h3 _
      exact le_of_add_le_add_left (h3'.trans h12)
    have h5 : 0 ≤ ⟪g x - g y, g x - g y⟫ := by
      rw [inner_sub_left]; exact sub_nonneg.2 h4
    have h6 : ⟪g x - g y, g x - g y⟫ ≤ 0 := by
      have h1' := hupper (x - (g x - g y)) x
      have h2' := hconv (x - (g x - g y)) y
      simp only [sub_sub_cancel_left, inner_neg_right, zero_div, zero_mul, add_zero] at h1'
      have hsub' : (x - (g x - g y)) - y = (x - y) - (g x - g y) := by abel
      rw [hsub', inner_sub_right, ← add_sub_assoc] at h2'
      have h12' : f y + ⟪g y, x - y⟫ - ⟪g y, g x - g y⟫ ≤ f x - ⟪g x, g x - g y⟫ :=
        h2'.trans (by simpa only [sub_eq_add_neg] using h1')
      have h3'' : f x - ⟪g y, g x - g y⟫ ≤ f y + ⟪g y, x - y⟫ - ⟪g y, g x - g y⟫ :=
        sub_le_sub_right h3 _
      have hle' : ⟪g x, g x - g y⟫ ≤ ⟪g y, g x - g y⟫ :=
        (sub_le_sub_iff_left _).1 (h3''.trans h12')
      rw [inner_sub_left]; exact sub_nonpos.2 hle'
    have hnorm0 : ‖g x - g y‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]; linarith
    have hgx : g x - g y = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0)
    simp [hgx]
  · have hstep (u v : E) :
        f u - f v + ⟪g u, v - u⟫ + (2 * L)⁻¹ * ‖g u - g v‖ ^ 2 ≤ 0 := by
      set z := v - L⁻¹ • (g v - g u)
      have hu := hupper z v
      have hl := hconv z u
      have hzv : z - v = -(L⁻¹ • (g v - g u)) := by simp [z, sub_eq_add_neg]
      have hzu : z - u = (v - u) - L⁻¹ • (g v - g u) := by simp [z]; abel
      rw [hzv, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hLpos.le), mul_pow, norm_sub_rev (g v) (g u)] at hu
      rw [hzu, inner_sub_right, real_inner_smul_right] at hl
      have hinner : ⟪g u, g v - g u⟫ - ⟪g v, g v - g u⟫ = -‖g u - g v‖ ^ 2 := by
        rw [← inner_sub_left, ← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, real_inner_comm (g v) (g u)]
        ring
      have hstep1 : f u + ⟪g u, v - u⟫ ≤
          f v + (L⁻¹ * (⟪g u, g v - g u⟫ - ⟪g v, g v - g u⟫) +
            L / 2 * (L⁻¹ ^ 2 * ‖g u - g v‖ ^ 2)) := by linarith [hu, hl]
      rw [hinner] at hstep1
      have hstep2 : L⁻¹ * -‖g u - g v‖ ^ 2 + L / 2 * (L⁻¹ ^ 2 * ‖g u - g v‖ ^ 2) =
          -((2 * L)⁻¹ * ‖g u - g v‖ ^ 2) := by
        field_simp; ring
      rw [hstep2, ← sub_eq_add_neg, le_sub_iff_add_le] at hstep1
      have hstep3 := sub_nonpos.2 hstep1
      calc f u - f v + ⟪g u, v - u⟫ + (2 * L)⁻¹ * ‖g u - g v‖ ^ 2
          = f u + ⟪g u, v - u⟫ + (2 * L)⁻¹ * ‖g u - g v‖ ^ 2 - f v := by ring
        _ ≤ 0 := hstep3
    have hxy := hstep x y
    have hyx := hstep y x
    rw [norm_sub_rev (g y) (g x)] at hyx
    have hinner_sum : ⟪g x, y - x⟫ + ⟪g y, x - y⟫ = -⟪g x - g y, x - y⟫ := by
      rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]
      ring
    have h2L : L⁻¹ * ‖g x - g y‖ ^ 2 =
        (2 * L)⁻¹ * ‖g x - g y‖ ^ 2 + (2 * L)⁻¹ * ‖g x - g y‖ ^ 2 := by
      field_simp; ring
    have hcs : ⟪g x - g y, x - y⟫ ≤ ‖g x - g y‖ * ‖x - y‖ := real_inner_le_norm _ _
    have hsum0 := add_nonpos hxy hyx
    have hsum : (2 * L)⁻¹ * ‖g x - g y‖ ^ 2 + (2 * L)⁻¹ * ‖g x - g y‖ ^ 2 ≤
        -(⟪g x, y - x⟫ + ⟪g y, x - y⟫) := by
      have heq : (f x - f y + ⟪g x, y - x⟫ + (2 * L)⁻¹ * ‖g x - g y‖ ^ 2) +
          (f y - f x + ⟪g y, x - y⟫ + (2 * L)⁻¹ * ‖g x - g y‖ ^ 2) =
          (⟪g x, y - x⟫ + ⟪g y, x - y⟫) +
            ((2 * L)⁻¹ * ‖g x - g y‖ ^ 2 + (2 * L)⁻¹ * ‖g x - g y‖ ^ 2) := by ring
      rw [heq] at hsum0
      linarith only [hsum0]
    rw [← h2L, hinner_sum, neg_neg] at hsum
    have hsq_le : L⁻¹ * ‖g x - g y‖ ^ 2 ≤ ‖g x - g y‖ * ‖x - y‖ := hsum.trans hcs
    have hmul := mul_le_mul_of_nonneg_left hsq_le hLpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at hmul
    rcases (norm_nonneg (g x - g y)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg hLpos.le (norm_nonneg _)
    · nlinarith

/-- Equivalence of `IsSmoothStrongConvex L μ f g` with differentiability and the two quadratic
inequalities (169)–(170) of Example 2.2. -/
theorem isSmoothStrongConvex_iff_ineqs {L μ : ℝ} {f : E → ℝ} {g : E → E} :
    IsSmoothStrongConvex L μ f g ↔
      0 ≤ μ ∧ μ ≤ L ∧ (∀ x, HasGradientAt f (g x) x) ∧
        (∀ x y : E, f x ≤ f y + ⟪g y, x - y⟫ + L / 2 * ‖x - y‖ ^ 2) ∧
        (∀ x y : E, f y + ⟪g y, x - y⟫ + μ / 2 * ‖x - y‖ ^ 2 ≤ f x) := by
  constructor
  · rintro ⟨hμ, hμL, _, hsc, hsm, hgrad⟩
    refine ⟨hμ, hμL, hgrad, ?_, ?_⟩
    · intro x y
      exact hsm.apply_le_add_inner_add_div_norm_sq y x
    · intro x y
      exact hsc.add_inner_add_half_le_of_hasFDerivAt (hsm.hasFDerivAt y) x
  · rintro ⟨hμ, hμL, hgrad, hupper, hlower⟩
    refine ⟨hμ, hμL, fun x ↦ (hgrad x).differentiableAt, ?_, ?_, hgrad⟩
    · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      set z := a • x + b • y
      have hx := hlower x z
      have hy := hlower y z
      have hcomb : a • (x - z) + b • (y - z) = 0 := by
        simp only [z]
        calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
            = (a • x + b • y) - (a + b) • (a • x + b • y) := by module
          _ = 0 := by rw [hab, one_smul, sub_self]
      have hinner : a * ⟪g z, x - z⟫ + b * ⟪g z, y - z⟫ = 0 := by
        rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
          inner_zero_right]
      have hxz : x - z = b • (x - y) := by
        simp only [z]
        calc x - (a • x + b • y) = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
          _ = b • (x - y) := by module
      have hyz : y - z = (-a) • (x - y) := by
        simp only [z]
        calc y - (a • x + b • y) = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
          _ = (-a) • (x - y) := by module
      have hnorm_sum :
          a * (μ / 2 * ‖x - z‖ ^ 2) + b * (μ / 2 * ‖y - z‖ ^ 2) =
            a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
        rw [hxz, hyz, norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg ha]
        calc a * (μ / 2 * (b * ‖x - y‖) ^ 2) + b * (μ / 2 * (a * ‖x - y‖) ^ 2)
            = a * b * (a + b) * (μ / 2 * ‖x - y‖ ^ 2) := by ring
          _ = a * b * (μ / 2 * ‖x - y‖ ^ 2) := by rw [hab, mul_one]
      have hfz : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_nonneg ha (sub_nonneg.2 hx), mul_nonneg hb (sub_nonneg.2 hy)]
    · refine hasLipschitzGrad_of_quad_sandwich (hμ.trans hμL) hgrad hupper fun x y ↦ ?_
      have hlow := hlower x y
      have hquad : 0 ≤ μ / 2 * ‖x - y‖ ^ 2 := by positivity
      linarith

end SmoothStrongConvex

/-! ### Section 2.2: `F_{μ,L}` interpolation conditions -/

section InterpolationConditions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The `F_{μ,L}` interpolation lower bound (Eq. `(IC)`, lines 177–178) on `f_i` from
`(x_j, g_j, f_j)`. -/
@[nolint defsWithUnderscore]
def icMuL (L μ : ℝ) (xᵢ gᵢ : E) (_fᵢ : ℝ) (xⱼ gⱼ : E) (fⱼ : ℝ) : ℝ :=
  fⱼ + ⟪gⱼ, xᵢ - xⱼ⟫ + 1 / (2 * L) * ‖gᵢ - gⱼ‖ ^ 2 +
    μ / (2 * (1 - μ / L)) * ‖(xᵢ - (1 / L) • gᵢ) - (xⱼ - (1 / L) • gⱼ)‖ ^ 2

/-- Definitional formula for `icMuL`. -/
theorem icMuL_def (L μ : ℝ) (xᵢ gᵢ : E) (fᵢ : ℝ) (xⱼ gⱼ : E) (fⱼ : ℝ) :
    icMuL L μ xᵢ gᵢ fᵢ xⱼ gⱼ fⱼ =
      fⱼ + ⟪gⱼ, xᵢ - xⱼ⟫ + 1 / (2 * L) * ‖gᵢ - gⱼ‖ ^ 2 +
        μ / (2 * (1 - μ / L)) * ‖(xᵢ - (1 / L) • gᵢ) - (xⱼ - (1 / L) • gⱼ)‖ ^ 2 := by
  unfold icMuL
  rfl

/-- Algebraic identity equating `icMuL` for `0 ≤ μ < L` to the `(L - μ)`-smooth convex
co-coercivity bound after shifting by `(μ / 2) * ‖x‖ ^ 2`. -/
theorem icMuL_eq_shifted_cocoercive {L μ : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L)
    (xᵢ gᵢ : E) (fᵢ : ℝ) (xⱼ gⱼ : E) (fⱼ : ℝ) :
    icMuL L μ xᵢ gᵢ fᵢ xⱼ gⱼ fⱼ =
      (fⱼ - μ / 2 * ‖xⱼ‖ ^ 2) + ⟪gⱼ - μ • xⱼ, xᵢ - xⱼ⟫ +
        1 / (2 * (L - μ)) * ‖(gᵢ - μ • xᵢ) - (gⱼ - μ • xⱼ)‖ ^ 2 +
        μ / 2 * ‖xᵢ‖ ^ 2 := by
  have hL : 0 < L := lt_of_le_of_lt hμ hμL
  have hLμ : 0 < L - μ := sub_pos.2 hμL
  have h1μL : 1 - μ / L ≠ 0 := by
    rw [one_sub_div hL.ne']
    exact div_ne_zero hLμ.ne' hL.ne'
  set dx := xᵢ - xⱼ
  set dg := gᵢ - gⱼ
  have hx_norm : ‖xᵢ‖ ^ 2 = ‖xⱼ‖ ^ 2 + 2 * ⟪xⱼ, dx⟫ + ‖dx‖ ^ 2 := by
    rw [show xᵢ = xⱼ + dx by simp [dx], norm_add_sq_real]
  have hshift_g : (gᵢ - μ • xᵢ) - (gⱼ - μ • xⱼ) = dg - μ • dx := by
    simp only [dx, dg]; module
  have hn1 : ‖dg - μ • dx‖ ^ 2 = ‖dg‖ ^ 2 - 2 * μ * ⟪dg, dx⟫ + μ ^ 2 * ‖dx‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hμ]
    ring
  have hshift_x : (xᵢ - (1 / L) • gᵢ) - (xⱼ - (1 / L) • gⱼ) = dx - (1 / L) • dg := by
    simp only [dx, dg]; module
  have hn2 : ‖dx - (1 / L) • dg‖ ^ 2 =
      ‖dx‖ ^ 2 - 2 * (1 / L) * ⟪dx, dg⟫ + (1 / L) ^ 2 * ‖dg‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / L)]
    ring
  rw [icMuL_def, hshift_x, hshift_g, hn1, hn2, hx_norm, real_inner_comm dx dg]
  simp only [inner_sub_left, real_inner_smul_left]
  dsimp only [dx, dg]
  field_simp [hL.ne', hLμ.ne', h1μL]
  ring

/-- Interpolation predicate Eq. `(IC)` for a family `(x_i, g_i, f_i)_{i ∈ ι}` with respect
to `F_{μ,L}` (`0 ≤ μ ≤ L`), including the `μ = L` affine-gradient rigidity
`g_i - g_j = L • (x_i - x_j)` where `1 - μ / L = 0`. -/
@[nolint defsWithUnderscore]
def SatisfiesICMuL {ι : Type*} (L μ : ℝ) (x g : ι → E) (f : ι → ℝ) : Prop :=
  (∀ i j, icMuL L μ (x i) (g i) (f i) (x j) (g j) (f j) ≤ f i) ∧
    (μ = L → ∀ i j, g i - g j = L • (x i - x j))

/-- Definitional formula for `SatisfiesICMuL`. -/
theorem satisfiesICMuL_def {ι : Type*} (L μ : ℝ) (x g : ι → E) (f : ι → ℝ) :
    SatisfiesICMuL L μ x g f =
      ((∀ i j, icMuL L μ (x i) (g i) (f i) (x j) (g j) (f j) ≤ f i) ∧
        (μ = L → ∀ i j, g i - g j = L • (x i - x j))) := by
  unfold SatisfiesICMuL
  rfl

/-- Characterization of `SatisfiesICMuL`. -/
theorem satisfiesICMuL_iff {ι : Type*} {L μ : ℝ} {x g : ι → E} {f : ι → ℝ} :
    SatisfiesICMuL L μ x g f ↔
      (∀ i j, icMuL L μ (x i) (g i) (f i) (x j) (g j) (f j) ≤ f i) ∧
        (μ = L → ∀ i j, g i - g j = L • (x i - x j)) := by
  unfold SatisfiesICMuL
  rfl

/-- Necessity of Eq. `(IC)` (`SatisfiesICMuL`): every function in `F_{μ,L}` (`0 ≤ μ ≤ L`)
satisfies the interpolation conditions at any family of points `(x_i)_{i ∈ ι}`. -/
theorem satisfiesICMuL_of_isSmoothStrongConvex [CompleteSpace E] {ι : Type*} {L μ : ℝ}
    {f : E → ℝ} {g : E → E} (hf : IsSmoothStrongConvex L μ f g) (x : ι → E) :
    SatisfiesICMuL L μ x (fun i ↦ g (x i)) (fun i ↦ f (x i)) := by
  rcases hf with ⟨hμ, hμL, _, hsc, hsm, hgrad⟩
  rcases hμL.eq_or_lt with rfl | hμL_lt
  · have hrig : ∀ u v : E, g u - g v = μ • (u - v) := by
      intro u v
      have hup1 := hsm.apply_le_add_inner_add_div_norm_sq v u
      have hlo1 := hsc.add_inner_add_half_le_of_hasFDerivAt (hsm.hasFDerivAt v) u
      have hup2 := hsm.apply_le_add_inner_add_div_norm_sq u v
      have hlo2 := hsc.add_inner_add_half_le_of_hasFDerivAt (hsm.hasFDerivAt u) v
      have heq1 : f u - f v = ⟪g v, u - v⟫ + μ / 2 * ‖u - v‖ ^ 2 := by linarith
      have heq2 : f v - f u = ⟪g u, v - u⟫ + μ / 2 * ‖v - u‖ ^ 2 := by linarith
      rw [norm_sub_rev v u, show v - u = -(u - v) by abel, inner_neg_right] at heq2
      have hinner : ⟪g u - g v, u - v⟫ = μ * ‖u - v‖ ^ 2 := by
        rw [inner_sub_left]; linarith
      have hsq : ‖(g u - g v) - μ • (u - v)‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hμ, hinner]
        have hlip := hsm.lipschitz u v
        have hlip_sq : ‖g u - g v‖ ^ 2 ≤ (μ * ‖u - v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlip 2
        nlinarith
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
        (le_antisymm hsq (sq_nonneg _))))
    refine ⟨fun i j ↦ ?_, fun _ i j ↦ hrig (x i) (x j)⟩
    have hlo := hsc.add_inner_add_half_le_of_hasFDerivAt (hsm.hasFDerivAt (x j)) (x i)
    rcases hμ.eq_or_lt with rfl | hμpos
    · simp only [icMuL_def, mul_zero, div_zero, zero_mul, zero_div, add_zero] at hlo ⊢
      exact hlo
    · rw [icMuL_def, div_self hμpos.ne', sub_self, mul_zero, div_zero, zero_mul, add_zero,
        hrig (x i) (x j), norm_smul, Real.norm_of_nonneg hμ]
      have hcoeff : 1 / (2 * μ) * (μ * ‖x i - x j‖) ^ 2 = μ / 2 * ‖x i - x j‖ ^ 2 := by
        field_simp
      rw [hcoeff]
      exact hlo
  · refine ⟨fun i j ↦ ?_, fun hEq ↦ absurd hEq hμL_lt.ne⟩
    rw [icMuL_eq_shifted_cocoercive hμ hμL_lt]
    set L' := L - μ
    have hL' : 0 < L' := sub_pos.2 hμL_lt
    set h : E → ℝ := fun z ↦ f z - μ / 2 * ‖z‖ ^ 2
    set gh : E → E := fun z ↦ g z - μ • z
    have hh_conv : ConvexOn ℝ Set.univ h := strongConvexOn_iff_convex.1 hsc
    have hh_grad : ∀ z, HasGradientAt h (gh z) z := fun z ↦
      hasGradientAt_sub_fun (hgrad z) (hasGradientAt_half_mul_norm_sq μ z)
    have hh_upper : ∀ u v : E, h u ≤ h v + ⟪gh v, u - v⟫ + L' / 2 * ‖u - v‖ ^ 2 := by
      intro u v
      have hup := hsm.apply_le_add_inner_add_div_norm_sq v u
      have hunorm : ‖u‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, u - v⟫ + ‖u - v‖ ^ 2 := by
        calc ‖u‖ ^ 2 = ‖v + (u - v)‖ ^ 2 := by rw [add_sub_cancel]
          _ = ‖v‖ ^ 2 + 2 * ⟪v, u - v⟫ + ‖u - v‖ ^ 2 := norm_add_sq_real v (u - v)
      dsimp only [h, gh, L']
      rw [hunorm, inner_sub_left, real_inner_smul_left]
      linarith
    have hh_lower : ∀ u v : E, h v + ⟪gh v, u - v⟫ ≤ h u := fun u v ↦
      hh_conv.add_inner_le_of_hasFDerivAt (hasGradientAt_iff_hasFDerivAt.1 (hh_grad v)) u
    set z := x i - (1 / L') • (gh (x i) - gh (x j))
    have hz_lo := hh_lower z (x j)
    have hz_up := hh_upper z (x i)
    have hzi : z - x i = -((1 / L') • (gh (x i) - gh (x j))) := by simp [z, sub_eq_add_neg]
    have hzj : z - x j = (x i - x j) - (1 / L') • (gh (x i) - gh (x j)) := by simp [z]; abel
    rw [hzi, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / L'), mul_pow] at hz_up
    rw [hzj, inner_sub_right, real_inner_smul_right] at hz_lo
    have hinner : ⟪gh (x j), gh (x i) - gh (x j)⟫ - ⟪gh (x i), gh (x i) - gh (x j)⟫ =
        -‖gh (x i) - gh (x j)‖ ^ 2 := by
      rw [← inner_sub_left, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm (gh (x j)) (gh (x i))]
      ring
    have halg : L' / 2 * ((1 / L') ^ 2 * ‖gh (x i) - gh (x j)‖ ^ 2) -
        1 / L' * ‖gh (x i) - gh (x j)‖ ^ 2 =
        -(1 / (2 * L') * ‖gh (x i) - gh (x j)‖ ^ 2) := by
      field_simp; ring
    have hcoco : h (x j) + ⟪gh (x j), x i - x j⟫ +
        1 / (2 * L') * ‖gh (x i) - gh (x j)‖ ^ 2 ≤ h (x i) := by
      nlinarith [show 0 < 1 / L' by positivity]
    simp only [h, gh, L'] at hcoco
    linarith

section HilbertSufficiency

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def interpPiece {ι : Type*} (L μ : ℝ) (x g : ι → H) (f : ι → ℝ) (j : ι) (z : H) : ℝ :=
  let L' := L - μ
  let gHat := g j - μ • x j
  let v := f j - μ / 2 * ‖x j‖ ^ 2 - 1 / (2 * L') * ‖gHat‖ ^ 2
  let zHat := x j - (1 / L') • gHat
  v + ⟪gHat, z - zHat⟫

private def interpSup {ι : Type*} [Fintype ι] [Nonempty ι]
    (L μ : ℝ) (x g : ι → H) (f : ι → ℝ) (z : H) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ interpPiece L μ x g f j z

private lemma convexOn_interpSup {ι : Type*} [Fintype ι] [Nonempty ι]
    (L μ : ℝ) (x g : ι → H) (f : ι → ℝ) :
    ConvexOn ℝ Set.univ (interpSup L μ x g f) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [interpSup, smul_eq_mul, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
  intro j
  have haff : interpPiece L μ x g f j (a • u + b • v) =
      a * interpPiece L μ x g f j u + b * interpPiece L μ x g f j v := by
    simp only [interpPiece]
    set gHat := g j - μ • x j
    set zHat := x j - (1 / (L - μ)) • gHat
    have hlin : (a • u + b • v) - zHat = a • (u - zHat) + b • (v - zHat) := by
      calc (a • u + b • v) - zHat = (a • u + b • v) - (a + b) • zHat := by rw [hab, one_smul]
        _ = a • (u - zHat) + b • (v - zHat) := by module
    rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    set c := f j - μ / 2 * ‖x j‖ ^ 2 - 1 / (2 * (L - μ)) * ‖gHat‖ ^ 2
    calc c + (a * ⟪gHat, u - zHat⟫ + b * ⟪gHat, v - zHat⟫)
        = (a + b) * c + a * ⟪gHat, u - zHat⟫ + b * ⟪gHat, v - zHat⟫ := by rw [hab, one_mul]; ring
      _ = a * (c + ⟪gHat, u - zHat⟫) + b * (c + ⟪gHat, v - zHat⟫) := by ring
  rw [haff]
  have hu := Finset.le_sup' (fun k ↦ interpPiece L μ x g f k u) (Finset.mem_univ j)
  have hv := Finset.le_sup' (fun k ↦ interpPiece L μ x g f k v) (Finset.mem_univ j)
  exact add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)

private lemma continuous_interpSup {ι : Type*} [Fintype ι] [Nonempty ι]
    (L μ : ℝ) (x g : ι → H) (f : ι → ℝ) :
    Continuous (interpSup L μ x g f) := by
  classical
  have hpiece (j : ι) : Continuous (interpPiece L μ x g f j) := by
    unfold interpPiece
    dsimp only
    fun_prop
  have hfinset : ∀ (s : Finset ι) (hs : s.Nonempty),
      Continuous fun z ↦ s.sup' hs fun j ↦ interpPiece L μ x g f j z := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simpa using hpiece a
      · have heq : (fun z ↦ (insert a s).sup' (Finset.insert_nonempty a s)
            fun j ↦ interpPiece L μ x g f j z) =
            fun z ↦ max (interpPiece L μ x g f a z)
              (s.sup' hs fun j ↦ interpPiece L μ x g f j z) := by
          funext z
          exact Finset.sup'_insert hs _
        rw [heq]
        exact (hpiece a).max (ih hs)
  exact hfinset Finset.univ Finset.univ_nonempty

private lemma interpSup_at_zHat {ι : Type*} [Fintype ι] [Nonempty ι]
    {L μ : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L) {x g : ι → H} {f : ι → ℝ}
    (hic : SatisfiesICMuL L μ x g f) (i : ι) :
    let L' := L - μ
    let gHat := g i - μ • x i
    let zHat := x i - (1 / L') • gHat
    interpSup L μ x g f zHat =
      f i - μ / 2 * ‖x i‖ ^ 2 - 1 / (2 * L') * ‖gHat‖ ^ 2 := by
  dsimp only
  set L' := L - μ
  have hL' : 0 < L' := sub_pos.2 hμL
  set gHat_i := g i - μ • x i
  set zHat_i := x i - (1 / L') • gHat_i
  have hi_eq : interpPiece L μ x g f i zHat_i =
      f i - μ / 2 * ‖x i‖ ^ 2 - 1 / (2 * L') * ‖gHat_i‖ ^ 2 := by
    simp [interpPiece, gHat_i, zHat_i, L']
  refine le_antisymm ?_ ?_
  · simp only [interpSup, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
    intro j
    have hic_ij := hic.1 i j
    rw [icMuL_eq_shifted_cocoercive hμ hμL] at hic_ij
    set gHat_j := g j - μ • x j
    have hdiff : zHat_i - (x j - (1 / L') • gHat_j) =
        (x i - x j) - (1 / L') • gHat_i + (1 / L') • gHat_j := by
      simp only [zHat_i]; abel
    have hpiece_j : interpPiece L μ x g f j zHat_i =
        (f j - μ / 2 * ‖x j‖ ^ 2) + ⟪gHat_j, x i - x j⟫ +
          1 / (2 * L') * ‖gHat_j‖ ^ 2 - (1 / L') * ⟪gHat_j, gHat_i⟫ := by
      simp only [interpPiece, gHat_j, L']
      rw [hdiff, inner_add_right, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp; ring
    have hnorm_sq : ‖gHat_i - gHat_j‖ ^ 2 =
        ‖gHat_i‖ ^ 2 - 2 * ⟪gHat_j, gHat_i⟫ + ‖gHat_j‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm gHat_i gHat_j]
    rw [hpiece_j]
    have hbound : (f j - μ / 2 * ‖x j‖ ^ 2) + ⟪gHat_j, x i - x j⟫ ≤
        (f i - μ / 2 * ‖x i‖ ^ 2) - 1 / (2 * L') * ‖gHat_i - gHat_j‖ ^ 2 := by
      dsimp only [gHat_i, gHat_j, L']
      linarith
    rw [hnorm_sq] at hbound
    have halg : -(1 / (2 * L') * (‖gHat_i‖ ^ 2 - 2 * ⟪gHat_j, gHat_i⟫ + ‖gHat_j‖ ^ 2)) +
        1 / (2 * L') * ‖gHat_j‖ ^ 2 - 1 / L' * ⟪gHat_j, gHat_i⟫ =
        -(1 / (2 * L') * ‖gHat_i‖ ^ 2) := by
      field_simp; ring
    linarith
  · rw [← hi_eq]
    exact Finset.le_sup' (fun j ↦ interpPiece L μ x g f j zHat_i) (Finset.mem_univ i)

/-- **Taylor–Hendrickx–Glineur (2017, Theorem 4) sufficiency for `0 < μ < L`.**
Any finite nonempty family `(x_i, g_i, f_i)_{i ∈ ι}` in a real Hilbert space `H` satisfying
`SatisfiesICMuL L μ x g f` admits an `L`-smooth `μ`-strongly convex interpolant `(f̂, ĝ)`
constructed via the Moreau–Yosida envelope of the convex piecewise-affine model `interpSup`. -/
theorem exists_isSmoothStrongConvex_interpolant_of_satisfiesICMuL [CompleteSpace H]
    {ι : Type*} [Finite ι] [Nonempty ι] {L μ : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    {x g : ι → H} {f : ι → ℝ} (hic : SatisfiesICMuL L μ x g f) :
    ∃ (fInterp : H → ℝ) (gInterp : H → H),
      IsSmoothStrongConvex L μ fInterp gInterp ∧
        (∀ i : ι, fInterp (x i) = f i) ∧
        (∀ i : ι, gInterp (x i) = g i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  set L' := L - μ
  have hL' : 0 < L' := sub_pos.2 hμL
  set τ : ℝ≥0 := ⟨(L')⁻¹, inv_nonneg.2 hL'.le⟩
  have hτ : 0 < τ := inv_pos.2 hL'
  have hτ_coe : (τ : ℝ) = (L')⁻¹ := rfl
  have hτ_inv : (τ : ℝ)⁻¹ = L' := inv_inv L'
  set ψ : H → ℝ := interpSup L μ x g f
  set φ : H → EReal := fun z ↦ (ψ z : EReal)
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe ψ
  have hconv_ψ : ConvexOn ℝ Set.univ ψ := convexOn_interpSup L μ x g f
  have hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} := by
    refine fun p hp q hq a b ha hb hab ↦ ?_
    simp only [mem_ofPred_eq, φ, EReal.coe_le_coe_iff] at hp hq ⊢
    exact (hconv_ψ.2 (mem_univ p.1) (mem_univ q.1) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb))
  have hlsc : LowerSemicontinuous φ :=
    (EReal.continuous_coe_iff.2 (continuous_interpSup L μ x g f)).lowerSemicontinuous
  set hEnv : H → ℝ := TauCeti.moreauEnvelope φ τ
  set ghEnv : H → H := fun z ↦ (τ : ℝ)⁻¹ • (z - TauCeti.proximalMap φ τ z)
  have hEnv_conv : ConvexOn ℝ Set.univ hEnv := TauCeti.convexOn_moreauEnvelope hφ hconv hlsc hτ
  have hEnv_grad : ∀ z, HasGradientAt hEnv (ghEnv z) z :=
    TauCeti.hasGradientAt_moreauEnvelope hφ hconv hlsc hτ
  have hEnv_lip : LipschitzWith τ⁻¹ ghEnv :=
    TauCeti.lipschitzWith_smul_sub_proximalMap hφ hconv hlsc hτ
  have hquad_grad : ∀ z, HasGradientAt (fun w : H ↦ μ / 2 * ‖w‖ ^ 2) (μ • z) z :=
    hasGradientAt_half_mul_norm_sq μ
  refine ⟨fun z ↦ hEnv z + μ / 2 * ‖z‖ ^ 2, fun z ↦ ghEnv z + μ • z, ?_, ?_, ?_⟩
  · refine ⟨hμ.le, hμL.le, ?_, ?_, ?_, ?_⟩
    · intro z
      exact (hasGradientAt_add_fun (hEnv_grad z) (hquad_grad z)).differentiableAt
    · rw [strongConvexOn_iff_convex]
      simpa only [add_sub_cancel_right] using hEnv_conv
    · refine ⟨hμ.le.trans hμL.le, fun z ↦ hasGradientAt_iff_hasFDerivAt.1
        (hasGradientAt_add_fun (hEnv_grad z) (hquad_grad z)), fun u w ↦ ?_⟩
      have h1 := hEnv_lip.dist_le_mul u w
      simp only [NNReal.coe_inv, hτ_coe, inv_inv, dist_eq_norm] at h1
      calc ‖(ghEnv u + μ • u) - (ghEnv w + μ • w)‖
          = ‖(ghEnv u - ghEnv w) + μ • (u - w)‖ := by congr 1; module
        _ ≤ ‖ghEnv u - ghEnv w‖ + ‖μ • (u - w)‖ := norm_add_le _ _
        _ ≤ L' * ‖u - w‖ + μ * ‖u - w‖ := by
            rw [norm_smul, Real.norm_of_nonneg hμ.le]
            exact add_le_add_left h1 _
        _ = L * ‖u - w‖ := by simp only [L']; ring
    · intro z
      exact hasGradientAt_add_fun (hEnv_grad z) (hquad_grad z)
  · intro i
    set gHat_i := g i - μ • x i
    set zHat_i := x i - (1 / L') • gHat_i
    have hsub_mem : ((τ : ℝ)⁻¹ • (x i - zHat_i)) ∈
        TauCeti.subdifferential (innerₗ H) φ zHat_i := by
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro z
      rw [innerₗ_apply_apply, real_inner_comm]
      have hstep : (τ : ℝ)⁻¹ • (x i - zHat_i) = gHat_i := by
        rw [hτ_inv]
        simp only [zHat_i, sub_sub_cancel, one_div]
        exact smul_inv_smul₀ hL'.ne' gHat_i
      rw [hstep]
      have hψ_zHat := interpSup_at_zHat hμ.le hμL hic i
      dsimp only at hψ_zHat
      have hpiece_le : interpPiece L μ x g f i z ≤ ψ z :=
        Finset.le_sup' (fun j ↦ interpPiece L μ x g f j z) (Finset.mem_univ i)
      have hpiece_eq : interpPiece L μ x g f i z =
          (f i - μ / 2 * ‖x i‖ ^ 2 - 1 / (2 * L') * ‖gHat_i‖ ^ 2) +
            ⟪gHat_i, z - zHat_i⟫ := rfl
      linarith
    have hres_mem : zHat_i ∈ TauCeti.moreauYosidaResolvent φ τ (x i) :=
      (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hτ).2 hsub_mem
    have hprox_eq : TauCeti.proximalMap φ τ (x i) = zHat_i :=
      TauCeti.subsingleton_moreauYosidaResolvent hφ hconv hτ (x i)
        (TauCeti.proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc hτ (x i)) hres_mem
    have henv_eq := TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ (x i)
    rw [hprox_eq] at henv_eq
    have hψ_zHat : ψ zHat_i =
        f i - μ / 2 * ‖x i‖ ^ 2 - 1 / (2 * L') * ‖gHat_i‖ ^ 2 := by
      simpa only [ψ, L', gHat_i, zHat_i] using interpSup_at_zHat hμ.le hμL hic i
    have hdiff_norm : ‖x i - zHat_i‖ ^ 2 / (2 * (τ : ℝ)) = 1 / (2 * L') * ‖gHat_i‖ ^ 2 := by
      have hdiff : x i - zHat_i = (L')⁻¹ • gHat_i := by simp [zHat_i, one_div]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL'.le), hτ_coe]
      field_simp
    have henv_val : hEnv (x i) = f i - μ / 2 * ‖x i‖ ^ 2 := by
      dsimp only [hEnv, φ, EReal.toReal_coe] at henv_eq ⊢
      rw [henv_eq, hψ_zHat, hdiff_norm]
      ring
    linarith
  · intro i
    set gHat_i := g i - μ • x i
    set zHat_i := x i - (1 / L') • gHat_i
    have hsub_mem : ((τ : ℝ)⁻¹ • (x i - zHat_i)) ∈
        TauCeti.subdifferential (innerₗ H) φ zHat_i := by
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro z
      rw [innerₗ_apply_apply, real_inner_comm]
      have hstep : (τ : ℝ)⁻¹ • (x i - zHat_i) = gHat_i := by
        rw [hτ_inv]
        simp only [zHat_i, sub_sub_cancel, one_div]
        exact smul_inv_smul₀ hL'.ne' gHat_i
      rw [hstep]
      have hψ_zHat := interpSup_at_zHat hμ.le hμL hic i
      dsimp only at hψ_zHat
      have hpiece_le : interpPiece L μ x g f i z ≤ ψ z :=
        Finset.le_sup' (fun j ↦ interpPiece L μ x g f j z) (Finset.mem_univ i)
      have hpiece_eq : interpPiece L μ x g f i z =
          (f i - μ / 2 * ‖x i‖ ^ 2 - 1 / (2 * L') * ‖gHat_i‖ ^ 2) +
            ⟪gHat_i, z - zHat_i⟫ := rfl
      linarith
    have hres_mem : zHat_i ∈ TauCeti.moreauYosidaResolvent φ τ (x i) :=
      (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hτ).2 hsub_mem
    have hprox_eq : TauCeti.proximalMap φ τ (x i) = zHat_i :=
      TauCeti.subsingleton_moreauYosidaResolvent hφ hconv hτ (x i)
        (TauCeti.proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc hτ (x i)) hres_mem
    have hgh_val : ghEnv (x i) = gHat_i := by
      dsimp only [ghEnv]
      rw [hprox_eq, hτ_inv]
      simp only [zHat_i, sub_sub_cancel, one_div]
      exact smul_inv_smul₀ hL'.ne' gHat_i
    dsimp only
    rw [hgh_val]
    simp only [gHat_i, sub_add_cancel]

/-- Exact quadratic interpolation in the boundary case `μ = L > 0`. -/
theorem exists_isSmoothStrongConvex_interpolant_of_satisfiesICMuL_eq [CompleteSpace H]
    {ι : Type*} [Nonempty ι] {L : ℝ} (hL : 0 < L)
    {x g : ι → H} {f : ι → ℝ} (hic : SatisfiesICMuL L L x g f) :
    ∃ (fInterp : H → ℝ) (gInterp : H → H),
      IsSmoothStrongConvex L L fInterp gInterp ∧
        (∀ i : ι, fInterp (x i) = f i) ∧
        (∀ i : ι, gInterp (x i) = g i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set xStar : H := x i₀ - (1 / L) • g i₀
  set fStar : ℝ := f i₀ - 1 / (2 * L) * ‖g i₀‖ ^ 2
  set fInterp : H → ℝ := fun z ↦ fStar + L / 2 * ‖z - xStar‖ ^ 2
  set gInterp : H → H := fun z ↦ L • (z - xStar)
  have hgrad : ∀ z, HasGradientAt fInterp (gInterp z) z := fun z ↦
    hasGradientAt_const_add_fun fStar
      (hasGradientAt_comp_sub_const_fun z xStar (hasGradientAt_half_mul_norm_sq L (z - xStar)))
  refine ⟨fInterp, gInterp, ?_, ?_, ?_⟩
  · rw [isSmoothStrongConvex_iff_ineqs]
    refine ⟨hL.le, le_rfl, hgrad, ?_, ?_⟩
    · intro u v
      have hn : ‖u - xStar‖ ^ 2 =
          ‖v - xStar‖ ^ 2 + 2 * ⟪v - xStar, u - v⟫ + ‖u - v‖ ^ 2 := by
        rw [show u - xStar = (v - xStar) + (u - v) by abel, norm_add_sq_real]
      dsimp only [fInterp, gInterp]
      rw [hn, real_inner_smul_left]
      exact le_of_eq (by ring)
    · intro u v
      have hn : ‖u - xStar‖ ^ 2 =
          ‖v - xStar‖ ^ 2 + 2 * ⟪v - xStar, u - v⟫ + ‖u - v‖ ^ 2 := by
        rw [show u - xStar = (v - xStar) + (u - v) by abel, norm_add_sq_real]
      dsimp only [fInterp, gInterp]
      rw [hn, real_inner_smul_left]
      exact le_of_eq (by ring)
  · intro i
    have hrig := hic.2 rfl i i₀
    have h1 := hic.1 i i₀
    have h2 := hic.1 i₀ i
    rw [icMuL_def, div_self hL.ne', sub_self, mul_zero, div_zero, zero_mul, add_zero] at h1 h2
    have hsym : ⟪g i, x i₀ - x i⟫ = -⟪g i₀, x i - x i₀⟫ - L * ‖x i - x i₀‖ ^ 2 := by
      have hg_i : g i = L • (x i - x i₀) + g i₀ := eq_add_of_sub_eq hrig
      rw [hg_i, show x i₀ - x i = -(x i - x i₀) by abel, inner_neg_right, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    have hgnorm : ‖g i - g i₀‖ ^ 2 = L ^ 2 * ‖x i - x i₀‖ ^ 2 := by
      rw [hrig, norm_smul, Real.norm_of_nonneg hL.le]; ring
    rw [norm_sub_rev (g i₀) (g i), hgnorm, hsym] at h2
    have halg : 1 / (2 * L) * (L ^ 2 * ‖x i - x i₀‖ ^ 2) = L / 2 * ‖x i - x i₀‖ ^ 2 := by
      field_simp
    rw [hgnorm, halg] at h1
    rw [halg] at h2
    have hfi : f i = f i₀ + ⟪g i₀, x i - x i₀⟫ + L / 2 * ‖x i - x i₀‖ ^ 2 := by linarith
    have hdiff : x i - xStar = (x i - x i₀) + (1 / L) • g i₀ := by simp only [xStar]; abel
    have hnorm_star : ‖x i - xStar‖ ^ 2 =
        ‖x i - x i₀‖ ^ 2 + 2 * (1 / L) * ⟪x i - x i₀, g i₀⟫ + (1 / L) ^ 2 * ‖g i₀‖ ^ 2 := by
      rw [hdiff, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 / L)]
      ring
    dsimp only [fInterp, fStar]
    rw [hnorm_star, real_inner_comm (g i₀) (x i - x i₀), hfi]
    field_simp [hL.ne']
    ring
  · intro i
    have hrig := hic.2 rfl i i₀
    simp only [gInterp, xStar]
    have hdiff : x i - (x i₀ - (1 / L) • g i₀) = (x i - x i₀) + (1 / L) • g i₀ := by abel
    rw [hdiff, smul_add, smul_smul, mul_one_div_cancel hL.ne', one_smul]
    exact (eq_add_of_sub_eq hrig).symm

/-- Combined sufficiency theorem: for all `0 < μ ≤ L` on a real Hilbert space
`H` and any finite nonempty index set `ι`, `SatisfiesICMuL L μ x g f` guarantees the existence of
an `L`-smooth `μ`-strongly convex interpolant. -/
theorem exists_isSmoothStrongConvex_interpolant [CompleteSpace H]
    {ι : Type*} [Finite ι] [Nonempty ι] {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {x g : ι → H} {f : ι → ℝ} (hic : SatisfiesICMuL L μ x g f) :
    ∃ (fInterp : H → ℝ) (gInterp : H → H),
      IsSmoothStrongConvex L μ fInterp gInterp ∧
        (∀ i : ι, fInterp (x i) = f i) ∧
        (∀ i : ι, gInterp (x i) = g i) := by
  rcases hμL.eq_or_lt with rfl | hlt
  · exact exists_isSmoothStrongConvex_interpolant_of_satisfiesICMuL_eq hμ hic
  · exact exists_isSmoothStrongConvex_interpolant_of_satisfiesICMuL hμ hlt hic

end HilbertSufficiency

end InterpolationConditions

/-! ### Concrete non-scalar witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Anisotropic quadratic objective `(1 / 2) * x₀² + 2 * x₁²` on `EuclideanSpace ℝ (Fin 2)`
with `μ = 1` and `L = 4`. -/
@[nolint defsWithUnderscore]
def witnessObj2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 * (x.ofLp 0) ^ 2 + 2 * (x.ofLp 1) ^ 2

/-- Gradient field `(x₀, 4 * x₁)` of `witnessObj2` on `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
def witnessGrad2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 0, 4 * x.ofLp 1]

private lemma witnessObj2_expand (x y : EuclideanSpace ℝ (Fin 2)) :
    witnessObj2 x - witnessObj2 y - ⟪witnessGrad2 y, x - y⟫ =
      1 / 2 * (x.ofLp 0 - y.ofLp 0) ^ 2 + 2 * (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  simp only [witnessObj2, witnessGrad2, EuclideanSpace.inner_eq_star_dotProduct,
    WithLp.ofLp_sub, star_trivial]
  rw [dotProduct, Fin.sum_univ_two]
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma witness_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- `witnessObj2` with gradient `witnessGrad2` belongs to `F_{1, 4}`
(`IsSmoothStrongConvex 4 1`). -/
theorem isSmoothStrongConvex_witness2 :
    IsSmoothStrongConvex 4 1 witnessObj2 witnessGrad2 := by
  rw [isSmoothStrongConvex_iff_ineqs]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro x
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
      Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (half_pos hc)] with h hh
    have hh_le : ‖h‖ ≤ c / 2 := (mem_ball_zero_iff.1 hh).le
    have hrem : witnessObj2 (x + h) - witnessObj2 x -
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (witnessGrad2 x) h =
        1 / 2 * (h.ofLp 0) ^ 2 + 2 * (h.ofLp 1) ^ 2 := by
      have hexp := witnessObj2_expand (x + h) x
      have hxh : (x + h) - x = h := add_sub_cancel_left x h
      have hxh0 : (x + h).ofLp 0 - x.ofLp 0 = h.ofLp 0 := by simp
      have hxh1 : (x + h).ofLp 1 - x.ofLp 1 = h.ofLp 1 := by simp
      simp only [InnerProductSpace.toDual_apply_apply]
      rwa [hxh, hxh0, hxh1] at hexp
    rw [hrem, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnorm := witness_norm_sq h
    calc 1 / 2 * (h.ofLp 0) ^ 2 + 2 * (h.ofLp 1) ^ 2
        ≤ 2 * ‖h‖ ^ 2 := by nlinarith [sq_nonneg (h.ofLp 0)]
      _ = (2 * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := by nlinarith [norm_nonneg h]
  · intro x y
    have hexp := witnessObj2_expand x y
    have hnorm := witness_norm_sq (x - y : EuclideanSpace ℝ (Fin 2))
    have h0 : (x - y).ofLp 0 = x.ofLp 0 - y.ofLp 0 := rfl
    have h1 : (x - y).ofLp 1 = x.ofLp 1 - y.ofLp 1 := rfl
    rw [h0, h1] at hnorm
    nlinarith [sq_nonneg (x.ofLp 0 - y.ofLp 0)]
  · intro x y
    have hexp := witnessObj2_expand x y
    have hnorm := witness_norm_sq (x - y : EuclideanSpace ℝ (Fin 2))
    have h0 : (x - y).ofLp 0 = x.ofLp 0 - y.ofLp 0 := rfl
    have h1 : (x - y).ofLp 1 = x.ofLp 1 - y.ofLp 1 := rfl
    rw [h0, h1] at hnorm
    nlinarith [sq_nonneg (x.ofLp 1 - y.ofLp 1)]

/-- Non-collinear sample points `{(1, 0), (0, 1)}` in `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
def witnessPts2 : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]

/-- Gradient values `{(1, 0), (0, 4)}` at `witnessPts2`. -/
@[nolint defsWithUnderscore]
def witnessGrads2 : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 4]

/-- Function values `{1 / 2, 2}` at `witnessPts2`. -/
@[nolint defsWithUnderscore]
def witnessVals2 : Fin 2 → ℝ
  | 0 => 1 / 2
  | 1 => 2

/-- The two-point anisotropic dataset `(witnessPts2, witnessGrads2, witnessVals2)` satisfies
`SatisfiesICMuL 4 1` and is interpolated exactly by `(witnessObj2, witnessGrad2)`. -/
theorem satisfiesICMuL_witness2 :
    SatisfiesICMuL 4 1 witnessPts2 witnessGrads2 witnessVals2 ∧
      (∀ i : Fin 2, witnessObj2 (witnessPts2 i) = witnessVals2 i) ∧
      (∀ i : Fin 2, witnessGrad2 (witnessPts2 i) = witnessGrads2 i) := by
  have hval : ∀ i : Fin 2, witnessObj2 (witnessPts2 i) = witnessVals2 i := by
    intro i
    fin_cases i <;> simp [witnessObj2, witnessPts2, witnessVals2]
  have hgrad : ∀ i : Fin 2, witnessGrad2 (witnessPts2 i) = witnessGrads2 i := by
    intro i
    fin_cases i
    · apply WithLp.ofLp_injective 2
      ext j
      fin_cases j <;> simp [witnessGrad2, witnessPts2, witnessGrads2]
    · apply WithLp.ofLp_injective 2
      ext j
      fin_cases j <;> simp [witnessGrad2, witnessPts2, witnessGrads2]
  have hic := satisfiesICMuL_of_isSmoothStrongConvex isSmoothStrongConvex_witness2 witnessPts2
  have hgrad_fun : (fun i ↦ witnessGrad2 (witnessPts2 i)) = witnessGrads2 := funext hgrad
  have hval_fun : (fun i ↦ witnessObj2 (witnessPts2 i)) = witnessVals2 := funext hval
  rw [hgrad_fun, hval_fun] at hic
  exact ⟨hic, hval, hgrad⟩

/-- Concrete 1-step gradient descent witness on `EuclideanSpace ℝ (Fin 2)` showing `OracleEquiv`
and trajectory invariance `blackBoxRun` between two distinct functions agreeing at `x₀`, `x₁`,
and `0`. -/
theorem witnessOracleEquiv_blackBoxRun :
    let O : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) × ℝ := fun f x ↦ (witnessGrad2 x, f x)
    let gdStep : (t : ℕ) →
        (Fin (t + 1) → EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) × ℝ)) →
        EuclideanSpace ℝ (Fin 2) :=
      fun t hist ↦
        (hist ⟨t, Nat.lt_succ_self t⟩).1 - (1 / 4 : ℝ) • (hist ⟨t, Nat.lt_succ_self t⟩).2.1
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ witnessObj2 x + ((x.ofLp 0 - 1) * x.ofLp 0 * (x.ofLp 0 - 3 / 4))
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    OracleEquiv O (blackBoxRun O gdStep witnessObj2 1 x₀) 0 witnessObj2 f₂ ∧
      blackBoxRun O gdStep witnessObj2 1 x₀ = blackBoxRun O gdStep f₂ 1 x₀ := by
  intro O gdStep f₂ x₀
  have hrun0 : blackBoxRun O gdStep witnessObj2 1 x₀ 0 = x₀ := by
    simp [blackBoxRun]
  have hrun1 : blackBoxRun O gdStep witnessObj2 1 x₀ 1 = WithLp.toLp 2 ![3 / 4, 0] := by
    apply WithLp.ofLp_injective 2
    ext j
    fin_cases j
    · simp only [blackBoxRun_apply, Fin.val_one, blackBoxIter_succ, blackBoxIter_zero, gdStep, O,
        witnessGrad2, x₀, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.sub_apply,
        Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
      norm_num
    · simp only [blackBoxRun_apply, Fin.val_one, blackBoxIter_succ, blackBoxIter_zero, gdStep, O,
        witnessGrad2, x₀, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.sub_apply,
        Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      norm_num
  have heq : OracleEquiv O (blackBoxRun O gdStep witnessObj2 1 x₀) 0 witnessObj2 f₂ := by
    refine ⟨fun t ↦ ?_, ?_⟩
    · fin_cases t
      · simp only [Fin.zero_eta]
        rw [hrun0]
        simp [O, f₂, x₀]
      · simp only [Fin.mk_one]
        rw [hrun1]
        simp [O, f₂]
    · simp [O, f₂]
  exact ⟨heq, heq.blackBoxRun_eq⟩

end Witnesses

end Papers.arxiv_2310_02015
