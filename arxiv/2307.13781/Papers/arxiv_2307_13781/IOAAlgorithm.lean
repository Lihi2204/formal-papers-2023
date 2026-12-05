module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Das, Ankur Sinha, Sachin Jayaswal, "An
   Exact Algorithm for Optimization Problems with Inverse S-shaped Function", arXiv:2307.13781,
   https://arxiv.org/abs/2307.13781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2307_13781.BigMReformulation
public import Papers.arxiv_2307_13781.InnerApproxKKT

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bilevel Inner Approximation, Single-Level `Mod-S^c`, CMIP Convexity, and the IOA Algorithm

Formalizes the lower-bound relaxations, single-level KKT reformulation, complementary-slackness
linearization, CMIP convexity, and the Inner-Outer Approximation (IOA) algorithm from Section 2.1
and Appendix A (Theorems 2 and 3) of Arka Das, Ankur Sinha, and Sachin Jayaswal, *An Exact
Algorithm for Optimization Problems with Inverse S-shaped Function* (`arXiv:2307.13781`), under
standard Lean axioms:

1. **Sample-set admissibility**: `InverseSProblem.CoversBounds` and `CoversBounds.insert_point`.
2. **Bilevel lower-bound program (`eq:origObj4`–`eq:origConst14`)**: `BilevelPoint`,
   `InverseSProblem.bilevelFeasible`, `InverseSProblem.bilevelObj`, and `IsBilevelOptimal`.
3. **Single-level KKT formulation `Mod-S^c` (`eq:origObj5`–`eq:origConst22`)**: `ModSCPoint`,
   `InverseSProblem.modSCFeasible`, `InverseSProblem.modSCObj`, `IsModSCOptimal`, and exact
   equivalence of feasible objective images with the bilevel program.
4. **CS-linearized CMIP (`eq:lin1`–`eq:lin3`)**: `ModSCLinPoint`, `modSCLinFeasible`,
   `modSCLinObj`, uniform finite `M₂` equivalence with `M₃ = 1`, and convexity of both the
   continuous feasible slice and the objective for fixed integer/binary decisions `(y, l₀, l₁, u)`.
5. **Relaxation bounds and grid exactness**: lower/upper bounds between `Mod-S^c` and the
   original non-convex problem, monotonicity under enlarging `S₁ ⊆ S₂`, and zero optimality gap
   whenever every `z_j ∈ S_j`.
6. **IOA algorithm (`Algorithm 1`) and Appendix A Theorems 2–3**: `ioaGridSeq`, `IsIOASequence`,
   `ioaLB`, `ioaUB`, Theorem 2 (`th:equal`), unconditional lower-bound monotonicity, strict
   improvement under unique optimal `z`-projection (and `(x, y, z)`-projection), and a concrete
   inverse S-shaped counterexample showing strict improvement fails without uniqueness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.13781`):
- `\label{eq:origObj4}`–`\label{eq:origConst14}` (Section 2.1): `BilevelPoint`, `bilevelFeasible`,
  `bilevelObj`, `IsBilevelOptimal`.
- `\label{eq:origObj5}`–`\label{eq:origConst22}` (Section 2.1): `ModSCPoint`, `modSCFeasible`,
  `modSCObj`, `IsModSCOptimal`, and bilevel equivalence.
- `\label{eq:lin1}`–`\label{eq:lin3}` (Section 2.1): `ModSCLinPoint`, `modSCLinFeasible`,
  `exists_uniform_bigM2_modSCLin`, `modSCLinSlice_convex`, `modSCLinObj_convexOn_slice`.
- `\label{IOAalgo}` (Section 2.1, Algorithm 1): `ioaGridSeq`, `IsIOASequence`, `ioaLB`, `ioaUB`.
- `\label{th:equal}` (Appendix A, Theorem 2): `theorem_2_optimal_of_same_z`,
  `theorem_2_equal_consecutive_solutions`.
- Appendix A, Theorem 3 (unlabelled): `theorem_3_lower_bound_nondecreasing`,
  `theorem_3_lower_bound_monotone`, `theorem_3_lower_bound_strict_of_unique_opt`,
  `theorem_3_lower_bound_strict_of_unique_orig`, and `theorem_3_strict_counterexample`.
-/

public section

namespace Papers.arxiv_2307_13781

variable {ιI ιJ ιM ιN : Type*}

private lemma phiCap_concaveOn (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j)) :
    ConcaveOn ℝ (Set.Icc (P.e j) (P.K j)) (P.phiCap j) := by
  have heq : P.phiCap j = concaveExt (P.φ j) (P.z₀ j) (P.dMinus j) := funext (P.phiCap_def j)
  rw [heq]; exact hφ.concaveOn_concaveExt

private lemma phiCup_convexOn (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j)) :
    ConvexOn ℝ (Set.Icc (P.e j) (P.K j)) (P.phiCup j) := by
  have heq : P.phiCup j = convexExt (P.φ j) (P.z₀ j) (P.dPlus j) := funext (P.phiCup_def j)
  rw [heq]; exact hφ.convexOn_convexExt

private lemma binaryFeasible_z_mem_Icc {P : InverseSProblem ιI ιJ ιM ιN}
    {p : BinaryPoint ιI ιJ ιN} (hp : p ∈ P.binaryFeasible) (j : ιJ) :
    p.z j ∈ Set.Icc (P.e j) (P.K j) := by
  have h := (P.mem_origFeasible_iff.mp (P.mem_binaryFeasible_iff.mp hp).1).2 j
  simpa only [BinaryPoint.toOrig_snd_snd] using h

/-! ### 1. Sample-set admissibility -/

section SampleSet

/-- Admissibility of a family of finite approximation grids `S`: each `S j` contains both
endpoints `e_j, K_j` and lies inside `[e_j, K_j]`. -/
def InverseSProblem.CoversBounds (P : InverseSProblem ιI ιJ ιM ιN) (S : ιJ → Finset ℝ) : Prop :=
  ∀ j, P.e j ∈ S j ∧ P.K j ∈ S j ∧ (S j : Set ℝ) ⊆ Set.Icc (P.e j) (P.K j)

lemma InverseSProblem.coversBounds_def (P : InverseSProblem ιI ιJ ιM ιN) (S : ιJ → Finset ℝ) :
    P.CoversBounds S =
      ∀ j, P.e j ∈ S j ∧ P.K j ∈ S j ∧ (S j : Set ℝ) ⊆ Set.Icc (P.e j) (P.K j) := by rfl

@[simp]
lemma InverseSProblem.coversBounds_iff (P : InverseSProblem ιI ιJ ιM ιN) (S : ιJ → Finset ℝ) :
    P.CoversBounds S ↔
      ∀ j, P.e j ∈ S j ∧ P.K j ∈ S j ∧ (S j : Set ℝ) ⊆ Set.Icc (P.e j) (P.K j) := by rfl

/-- Inserting a point in `[e_j, K_j]` into every grid `S j` preserves `CoversBounds`. -/
theorem InverseSProblem.CoversBounds.insert_point [DecidableEq ℝ]
    {P : InverseSProblem ιI ιJ ιM ιN} {S : ιJ → Finset ℝ} {q : ιJ → ℝ}
    (hS : P.CoversBounds S) (hq : ∀ j, q j ∈ Set.Icc (P.e j) (P.K j)) :
    P.CoversBounds (fun j ↦ insert (q j) (S j)) := by
  intro j
  refine ⟨Finset.mem_insert_of_mem (hS j).1, Finset.mem_insert_of_mem (hS j).2.1, fun r hr ↦ ?_⟩
  simp only [Finset.coe_insert, Set.mem_insert_iff] at hr
  exact hr.elim (fun h ↦ h ▸ hq j) (fun h ↦ (hS j).2.2 h)

end SampleSet

/-! ### 2. Bilevel lower-bound program -/

section BilevelProgram

/-- Decision point `(x, y, z, l₀, l₁, w, p, ζ)` of the bilevel inner-approximation lower-bound
program, augmenting `BigMPoint` with inner-approximation value variables `ζ`. -/
@[ext]
structure BilevelPoint (ιI ιJ ιN : Type*) where
  /-- Continuous matrix decision variable `x`. -/
  x : Matrix ιI ιJ ℝ
  /-- Integer decision vector `y`. -/
  y : ιN → ℤ
  /-- Continuous separable argument vector `z`. -/
  z : ιJ → ℝ
  /-- Binary indicator vector `l₀` for the concave region. -/
  l₀ : ιJ → ℝ
  /-- Binary indicator vector `l₁` for the convex region. -/
  l₁ : ιJ → ℝ
  /-- Big-$M$ epigraph variable `w` for `l₀ · ζ`. -/
  w : ιJ → ℝ
  /-- Big-$M$ epigraph variable `p` for `l₁ · φ^∪(z)`. -/
  p : ιJ → ℝ
  /-- Lower-level inner-approximation value vector `ζ`. -/
  ζ : ιJ → ℝ

/-- Projection of a bilevel decision point onto its underlying binary-indicator point. -/
def BilevelPoint.toBinary (q : BilevelPoint ιI ιJ ιN) : BinaryPoint ιI ιJ ιN :=
  ⟨q.x, q.y, q.z, q.l₀, q.l₁⟩

/-- Projection of a bilevel decision point onto the original decision variables `(x, y, z)`. -/
def BilevelPoint.toOrig (q : BilevelPoint ιI ιJ ιN) :
    Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ) :=
  (q.x, q.y, q.z)

/-- Projection of a bilevel decision point onto its Big-$M$ variables `(x, y, z, l₀, l₁, w, p)`. -/
def BilevelPoint.toBigM (q : BilevelPoint ιI ιJ ιN) : BigMPoint ιI ιJ ιN :=
  ⟨q.x, q.y, q.z, q.l₀, q.l₁, q.w, q.p⟩

lemma BilevelPoint.toBinary_def (q : BilevelPoint ιI ιJ ιN) :
    q.toBinary = ⟨q.x, q.y, q.z, q.l₀, q.l₁⟩ := by rfl

lemma BilevelPoint.toOrig_def (q : BilevelPoint ιI ιJ ιN) :
    q.toOrig = (q.x, q.y, q.z) := by rfl

lemma BilevelPoint.toBigM_def (q : BilevelPoint ιI ιJ ιN) :
    q.toBigM = ⟨q.x, q.y, q.z, q.l₀, q.l₁, q.w, q.p⟩ := by rfl

@[simp] lemma BilevelPoint.toBinary_x (q : BilevelPoint ιI ιJ ιN) : q.toBinary.x = q.x := by rfl
@[simp] lemma BilevelPoint.toBinary_y (q : BilevelPoint ιI ιJ ιN) : q.toBinary.y = q.y := by rfl
@[simp] lemma BilevelPoint.toBinary_z (q : BilevelPoint ιI ιJ ιN) : q.toBinary.z = q.z := by rfl
@[simp] lemma BilevelPoint.toBinary_l₀ (q : BilevelPoint ιI ιJ ιN) : q.toBinary.l₀ = q.l₀ := by rfl
@[simp] lemma BilevelPoint.toBinary_l₁ (q : BilevelPoint ιI ιJ ιN) : q.toBinary.l₁ = q.l₁ := by rfl
@[simp] lemma BilevelPoint.toOrig_fst (q : BilevelPoint ιI ιJ ιN) : q.toOrig.1 = q.x := by rfl
@[simp] lemma BilevelPoint.toOrig_snd_fst (q : BilevelPoint ιI ιJ ιN) :
    q.toOrig.2.1 = q.y := by rfl
@[simp] lemma BilevelPoint.toOrig_snd_snd (q : BilevelPoint ιI ιJ ιN) :
    q.toOrig.2.2 = q.z := by rfl

@[simp] lemma BilevelPoint.toBinary_toOrig (q : BilevelPoint ιI ιJ ιN) :
    q.toBinary.toOrig = q.toOrig := by
  rw [BilevelPoint.toBinary_def, BinaryPoint.toOrig_def, BilevelPoint.toOrig_def]

@[simp] lemma BilevelPoint.toBigM_toBinary (q : BilevelPoint ιI ιJ ιN) :
    q.toBigM.toBinary = q.toBinary := by
  rw [BilevelPoint.toBigM_def, BigMPoint.toBinary_def, BilevelPoint.toBinary_def]

@[simp] lemma BilevelPoint.toBigM_toOrig (q : BilevelPoint ιI ιJ ιN) :
    q.toBigM.toOrig = q.toOrig := by
  rw [BilevelPoint.toBigM_def, BigMPoint.toOrig_def, BilevelPoint.toOrig_def]

/-- Feasible set of the bilevel lower-bound formulation over sample grid `S` with Big-$M$
constants `M0` and `M1`. -/
def InverseSProblem.bilevelFeasible (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 : ιJ → ℝ) : Set (BilevelPoint ιI ιJ ιN) :=
  {q | q.toBinary ∈ P.binaryFeasible ∧
    (∀ j, BigMProdFeasible (M0 j) (q.l₀ j) (q.ζ j) (q.w j) ∧
      BigMProdFeasible (M1 j) (q.l₁ j) (P.phiCup j (q.z j)) (q.p j)) ∧
    ∀ j, q.ζ j = innerApproxVal (P.phiCap j) (S j) (q.z j)}

lemma InverseSProblem.bilevelFeasible_def (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 : ιJ → ℝ) :
    P.bilevelFeasible S M0 M1 =
      {q | q.toBinary ∈ P.binaryFeasible ∧
        (∀ j, BigMProdFeasible (M0 j) (q.l₀ j) (q.ζ j) (q.w j) ∧
          BigMProdFeasible (M1 j) (q.l₁ j) (P.phiCup j (q.z j)) (q.p j)) ∧
        ∀ j, q.ζ j = innerApproxVal (P.phiCap j) (S j) (q.z j)} := by rfl

@[simp]
lemma InverseSProblem.mem_bilevelFeasible_iff (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 : ιJ → ℝ) {q : BilevelPoint ιI ιJ ιN} :
    q ∈ P.bilevelFeasible S M0 M1 ↔
      q.toBinary ∈ P.binaryFeasible ∧
      (∀ j, BigMProdFeasible (M0 j) (q.l₀ j) (q.ζ j) (q.w j) ∧
        BigMProdFeasible (M1 j) (q.l₁ j) (P.phiCup j (q.z j)) (q.p j)) ∧
      ∀ j, q.ζ j = innerApproxVal (P.phiCap j) (S j) (q.z j) := by rfl

/-- Objective function `f(x, y) + ∑_j w_j + ∑_j p_j` of the bilevel lower-bound formulation. -/
def InverseSProblem.bilevelObj [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : BilevelPoint ιI ιJ ιN) : ℝ :=
  P.f (q.x, intVecCast q.y) + ∑ j : ιJ, q.w j + ∑ j : ιJ, q.p j

lemma InverseSProblem.bilevelObj_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : BilevelPoint ιI ιJ ιN) :
    P.bilevelObj q = P.f (q.x, intVecCast q.y) + ∑ j : ιJ, q.w j + ∑ j : ιJ, q.p j := by rfl

/-- Global optimality for the bilevel lower-bound formulation. -/
def InverseSProblem.IsBilevelOptimal [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 : ιJ → ℝ) (q : BilevelPoint ιI ιJ ιN) : Prop :=
  q ∈ P.bilevelFeasible S M0 M1 ∧ IsMinOn P.bilevelObj (P.bilevelFeasible S M0 M1) q

lemma InverseSProblem.isBilevelOptimal_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 : ιJ → ℝ) (q : BilevelPoint ιI ιJ ιN) :
    P.IsBilevelOptimal S M0 M1 q =
      (q ∈ P.bilevelFeasible S M0 M1 ∧ IsMinOn P.bilevelObj (P.bilevelFeasible S M0 M1) q) := by
  rfl

@[simp]
lemma InverseSProblem.isBilevelOptimal_iff [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 : ιJ → ℝ) (q : BilevelPoint ιI ιJ ιN) :
    P.IsBilevelOptimal S M0 M1 q ↔
      q ∈ P.bilevelFeasible S M0 M1 ∧
      ∀ q' ∈ P.bilevelFeasible S M0 M1, P.bilevelObj q ≤ P.bilevelObj q' := by rfl

end BilevelProgram

/-! ### 3. Single-level KKT formulation `Mod-S^c` and bilevel equivalence -/

section ModSCFormulation

/-- Decision point `(x, y, z, l₀, l₁, w, p, ζ, α, β, γ, μ)` of the single-level KKT formulation
`Mod-S^c`, augmenting `BilevelPoint` with primal weights `μ` and dual KKT multipliers `(α, β, γ)`.
-/
@[ext]
structure ModSCPoint (ιI ιJ ιN : Type*) where
  /-- Continuous matrix decision variable `x`. -/
  x : Matrix ιI ιJ ℝ
  /-- Integer decision vector `y`. -/
  y : ιN → ℤ
  /-- Continuous separable argument vector `z`. -/
  z : ιJ → ℝ
  /-- Binary indicator vector `l₀` for the concave region. -/
  l₀ : ιJ → ℝ
  /-- Binary indicator vector `l₁` for the convex region. -/
  l₁ : ιJ → ℝ
  /-- Big-$M$ epigraph variable `w` for `l₀ · ζ`. -/
  w : ιJ → ℝ
  /-- Big-$M$ epigraph variable `p` for `l₁ · φ^∪(z)`. -/
  p : ιJ → ℝ
  /-- Epigraph variable `ζ` upper-bounding the inner approximation. -/
  ζ : ιJ → ℝ
  /-- Dual multiplier vector `α` for the unit-sum constraint. -/
  α : ιJ → ℝ
  /-- Dual multiplier vector `β` for the barycenter constraint. -/
  β : ιJ → ℝ
  /-- Dual multiplier family `γ` for weight nonnegativity. -/
  γ : ιJ → ℝ → ℝ
  /-- Primal convex-combination weights `μ` on the sample grid. -/
  μ : ιJ → ℝ → ℝ

/-- Projection of a `Mod-S^c` point onto its underlying binary-indicator point. -/
def ModSCPoint.toBinary (q : ModSCPoint ιI ιJ ιN) : BinaryPoint ιI ιJ ιN :=
  ⟨q.x, q.y, q.z, q.l₀, q.l₁⟩

/-- Projection of a `Mod-S^c` point onto the original decision variables `(x, y, z)`. -/
def ModSCPoint.toOrig (q : ModSCPoint ιI ιJ ιN) :
    Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ) :=
  (q.x, q.y, q.z)

/-- Projection of a `Mod-S^c` point onto its bilevel variables `(x, y, z, l₀, l₁, w, p, ζ)`. -/
def ModSCPoint.toBilevel (q : ModSCPoint ιI ιJ ιN) : BilevelPoint ιI ιJ ιN :=
  ⟨q.x, q.y, q.z, q.l₀, q.l₁, q.w, q.p, q.ζ⟩

lemma ModSCPoint.toBinary_def (q : ModSCPoint ιI ιJ ιN) :
    q.toBinary = ⟨q.x, q.y, q.z, q.l₀, q.l₁⟩ := by rfl

lemma ModSCPoint.toOrig_def (q : ModSCPoint ιI ιJ ιN) :
    q.toOrig = (q.x, q.y, q.z) := by rfl

lemma ModSCPoint.toBilevel_def (q : ModSCPoint ιI ιJ ιN) :
    q.toBilevel = ⟨q.x, q.y, q.z, q.l₀, q.l₁, q.w, q.p, q.ζ⟩ := by rfl

@[simp] lemma ModSCPoint.toBinary_x (q : ModSCPoint ιI ιJ ιN) : q.toBinary.x = q.x := by rfl
@[simp] lemma ModSCPoint.toBinary_y (q : ModSCPoint ιI ιJ ιN) : q.toBinary.y = q.y := by rfl
@[simp] lemma ModSCPoint.toBinary_z (q : ModSCPoint ιI ιJ ιN) : q.toBinary.z = q.z := by rfl
@[simp] lemma ModSCPoint.toBinary_l₀ (q : ModSCPoint ιI ιJ ιN) : q.toBinary.l₀ = q.l₀ := by rfl
@[simp] lemma ModSCPoint.toBinary_l₁ (q : ModSCPoint ιI ιJ ιN) : q.toBinary.l₁ = q.l₁ := by rfl
@[simp] lemma ModSCPoint.toOrig_fst (q : ModSCPoint ιI ιJ ιN) : q.toOrig.1 = q.x := by rfl
@[simp] lemma ModSCPoint.toOrig_snd_fst (q : ModSCPoint ιI ιJ ιN) : q.toOrig.2.1 = q.y := by rfl
@[simp] lemma ModSCPoint.toOrig_snd_snd (q : ModSCPoint ιI ιJ ιN) : q.toOrig.2.2 = q.z := by rfl
@[simp] lemma ModSCPoint.toBilevel_toBinary (q : ModSCPoint ιI ιJ ιN) :
    q.toBilevel.toBinary = q.toBinary := by rfl
@[simp] lemma ModSCPoint.toBilevel_toOrig (q : ModSCPoint ιI ιJ ιN) :
    q.toBilevel.toOrig = q.toOrig := by rfl

@[simp] lemma ModSCPoint.toBinary_toOrig (q : ModSCPoint ιI ιJ ιN) :
    q.toBinary.toOrig = q.toOrig := by
  rw [ModSCPoint.toBinary_def, BinaryPoint.toOrig_def, ModSCPoint.toOrig_def]

/-- Feasible set of the single-level KKT formulation `Mod-S^c` over sample grid `S` with Big-$M$
constants `M0` and `M1`. -/
def InverseSProblem.modSCFeasible (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 : ιJ → ℝ) : Set (ModSCPoint ιI ιJ ιN) :=
  {q | q.toBinary ∈ P.binaryFeasible ∧
    (∀ j, BigMProdFeasible (M0 j) (q.l₀ j) (q.ζ j) (q.w j) ∧
      BigMProdFeasible (M1 j) (q.l₁ j) (P.phiCup j (q.z j)) (q.p j)) ∧
    (∀ j, innerApproxObj (P.phiCap j) (S j) (q.μ j) ≤ q.ζ j) ∧
    ∀ j, IsInnerApproxKKT (P.phiCap j) (S j) (q.z j) (q.μ j) (q.α j) (q.β j) (q.γ j)}

lemma InverseSProblem.modSCFeasible_def (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 : ιJ → ℝ) :
    P.modSCFeasible S M0 M1 =
      {q | q.toBinary ∈ P.binaryFeasible ∧
        (∀ j, BigMProdFeasible (M0 j) (q.l₀ j) (q.ζ j) (q.w j) ∧
          BigMProdFeasible (M1 j) (q.l₁ j) (P.phiCup j (q.z j)) (q.p j)) ∧
        (∀ j, innerApproxObj (P.phiCap j) (S j) (q.μ j) ≤ q.ζ j) ∧
        ∀ j, IsInnerApproxKKT (P.phiCap j) (S j) (q.z j) (q.μ j) (q.α j) (q.β j) (q.γ j)} := by
  rfl

@[simp]
lemma InverseSProblem.mem_modSCFeasible_iff (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 : ιJ → ℝ) {q : ModSCPoint ιI ιJ ιN} :
    q ∈ P.modSCFeasible S M0 M1 ↔
      q.toBinary ∈ P.binaryFeasible ∧
      (∀ j, BigMProdFeasible (M0 j) (q.l₀ j) (q.ζ j) (q.w j) ∧
        BigMProdFeasible (M1 j) (q.l₁ j) (P.phiCup j (q.z j)) (q.p j)) ∧
      (∀ j, innerApproxObj (P.phiCap j) (S j) (q.μ j) ≤ q.ζ j) ∧
      ∀ j, IsInnerApproxKKT (P.phiCap j) (S j) (q.z j) (q.μ j) (q.α j) (q.β j) (q.γ j) := by rfl

/-- Objective function `f(x, y) + ∑_j w_j + ∑_j p_j` of `Mod-S^c`. -/
def InverseSProblem.modSCObj [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : ModSCPoint ιI ιJ ιN) : ℝ :=
  P.f (q.x, intVecCast q.y) + ∑ j : ιJ, q.w j + ∑ j : ιJ, q.p j

lemma InverseSProblem.modSCObj_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : ModSCPoint ιI ιJ ιN) :
    P.modSCObj q = P.f (q.x, intVecCast q.y) + ∑ j : ιJ, q.w j + ∑ j : ιJ, q.p j := by rfl

/-- Global optimality for the single-level KKT formulation `Mod-S^c`. -/
def InverseSProblem.IsModSCOptimal [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 : ιJ → ℝ) (q : ModSCPoint ιI ιJ ιN) : Prop :=
  q ∈ P.modSCFeasible S M0 M1 ∧ IsMinOn P.modSCObj (P.modSCFeasible S M0 M1) q

lemma InverseSProblem.isModSCOptimal_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 : ιJ → ℝ) (q : ModSCPoint ιI ιJ ιN) :
    P.IsModSCOptimal S M0 M1 q =
      (q ∈ P.modSCFeasible S M0 M1 ∧ IsMinOn P.modSCObj (P.modSCFeasible S M0 M1) q) := by rfl

@[simp]
lemma InverseSProblem.isModSCOptimal_iff [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 : ιJ → ℝ) (q : ModSCPoint ιI ιJ ιN) :
    P.IsModSCOptimal S M0 M1 q ↔
      q ∈ P.modSCFeasible S M0 M1 ∧
      ∀ q' ∈ P.modSCFeasible S M0 M1, P.modSCObj q ≤ P.modSCObj q' := by rfl

/-- At every feasible point of `Mod-S^c`, `ζ_j` dominates
`innerApproxVal (P.phiCap j) (S j) (q.z j)`. -/
theorem InverseSProblem.modSC_innerApprox_le_zeta (P : InverseSProblem ιI ιJ ιM ιN)
    {S : ιJ → Finset ℝ} {M0 M1 : ιJ → ℝ} {q : ModSCPoint ιI ιJ ιN}
    (hq : q ∈ P.modSCFeasible S M0 M1) (j : ιJ) :
    innerApproxVal (P.phiCap j) (S j) (q.z j) ≤ q.ζ j := by
  have hmem := (P.mem_modSCFeasible_iff S M0 M1).mp hq
  rw [← (hmem.2.2.2 j).obj_eq_innerApproxVal]
  exact hmem.2.2.1 j

private lemma exists_modSC_of_bilevel_aux (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) {M0 M1 : ιJ → ℝ}
    {b : BilevelPoint ιI ιJ ιN} (hb : b ∈ P.bilevelFeasible S M0 M1) :
    ∃ q ∈ P.modSCFeasible S M0 M1, q.toBilevel = b := by
  have hmem := (P.mem_bilevelFeasible_iff S M0 M1).mp hb
  have hex : ∀ j, ∃ μ α β γ, IsInnerApproxKKT (P.phiCap j) (S j) (b.z j) μ α β γ := fun j ↦
    exists_isInnerApproxKKT (phiCap_concaveOn P j (hφ j)) (hS j).1 (hS j).2.1 (hS j).2.2
      (binaryFeasible_z_mem_Icc hmem.1 j)
  choose μ α β γ hKKT using hex
  let q : ModSCPoint ιI ιJ ιN := ⟨b.x, b.y, b.z, b.l₀, b.l₁, b.w, b.p, b.ζ, α, β, γ, μ⟩
  have hproj : q.toBilevel = b := by rw [ModSCPoint.toBilevel_def]
  refine ⟨q, ?_, hproj⟩
  rw [P.mem_modSCFeasible_iff]
  refine ⟨by rw [← ModSCPoint.toBilevel_toBinary, hproj]; exact hmem.1, hmem.2.1, fun j ↦ ?_, hKKT⟩
  change innerApproxObj (P.phiCap j) (S j) (μ j) ≤ b.ζ j
  rw [(hKKT j).obj_eq_innerApproxVal, hmem.2.2 j]

/-- Every feasible point of the bilevel lower-bound formulation lifts to a feasible point of
`Mod-S^c` with the same `(x, y, z, l₀, l₁, w, p, ζ)` projection and identical objective value. -/
theorem InverseSProblem.exists_modSC_of_bilevel [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) {M0 M1 : ιJ → ℝ}
    {b : BilevelPoint ιI ιJ ιN} (hb : b ∈ P.bilevelFeasible S M0 M1) :
    ∃ q ∈ P.modSCFeasible S M0 M1, q.toBilevel = b ∧ P.modSCObj q = P.bilevelObj b := by
  obtain ⟨q, hq, hproj⟩ := exists_modSC_of_bilevel_aux P hφ hS hb
  refine ⟨q, hq, hproj, ?_⟩
  have hx : q.x = b.x := congrArg BilevelPoint.x hproj
  have hy : q.y = b.y := congrArg BilevelPoint.y hproj
  have hw : q.w = b.w := congrArg BilevelPoint.w hproj
  have hp : q.p = b.p := congrArg BilevelPoint.p hproj
  rw [P.modSCObj_def, P.bilevelObj_def, hx, hy, hw, hp]

/-- Every feasible point of `Mod-S^c` projects (tightening `ζ_j` to `innerApproxVal`) to a
feasible point of the bilevel lower-bound formulation with identical `(x, y, z, l₀, l₁, w, p)`
and identical objective value. -/
theorem InverseSProblem.exists_bilevel_of_modSC [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    {S : ιJ → Finset ℝ} {M0 M1 : ιJ → ℝ} {q : ModSCPoint ιI ιJ ιN}
    (hq : q ∈ P.modSCFeasible S M0 M1) :
    ∃ b ∈ P.bilevelFeasible S M0 M1,
      b.toBigM = q.toBilevel.toBigM ∧ P.bilevelObj b = P.modSCObj q := by
  have hmem := (P.mem_modSCFeasible_iff S M0 M1).mp hq
  let b : BilevelPoint ιI ιJ ιN :=
    ⟨q.x, q.y, q.z, q.l₀, q.l₁, q.w, q.p, fun j ↦ innerApproxVal (P.phiCap j) (S j) (q.z j)⟩
  refine ⟨b, ?_, by rw [BilevelPoint.toBigM_def, ModSCPoint.toBilevel_def, BilevelPoint.toBigM_def],
    by rw [P.bilevelObj_def, P.modSCObj_def]⟩
  rw [P.mem_bilevelFeasible_iff]
  refine ⟨hmem.1, fun j ↦ ⟨?_, (hmem.2.1 j).2⟩, fun _ ↦ rfl⟩
  have hζ := P.modSC_innerApprox_le_zeta hq j
  have hw := (bigMProdFeasible_iff _ _ _ _).mp (hmem.2.1 j).1
  rw [bigMProdFeasible_iff]
  exact ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩

/-- Exact equivalence of feasible objective images between the bilevel lower-bound formulation and
the single-level KKT formulation `Mod-S^c`. -/
theorem InverseSProblem.bilevelObj_image_eq_modSCObj_image [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) (M0 M1 : ιJ → ℝ) :
    P.bilevelObj '' P.bilevelFeasible S M0 M1 = P.modSCObj '' P.modSCFeasible S M0 M1 := by
  ext v
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨q, hq, _, hobj⟩ := P.exists_modSC_of_bilevel hφ hS hb
    exact ⟨q, hq, hobj⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨b, hb, _, hobj⟩ := P.exists_bilevel_of_modSC hq
    exact ⟨b, hb, hobj⟩

end ModSCFormulation

/-! ### 4. Complementary-slackness linearized CMIP and convexity -/

section ModSCLinearized

/-- Decision point of the complementary-slackness linearized CMIP, pairing `ModSCPoint` with
binary switch variables `u` linearizing `μ · γ = 0`. -/
@[ext]
structure ModSCLinPoint (ιI ιJ ιN : Type*) where
  /-- Underlying `Mod-S^c` decision point. -/
  toModSC : ModSCPoint ιI ιJ ιN
  /-- Binary variables `u` linearizing complementary slackness `μ · γ = 0`. -/
  u : ιJ → ℝ → ℝ

/-- Feasible set of the complementary-slackness linearized CMIP with Big-$M$ constants
`M0, M1, M2, M3`. -/
def InverseSProblem.modSCLinFeasible (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) : Set (ModSCLinPoint ιI ιJ ιN) :=
  {q | q.toModSC.toBinary ∈ P.binaryFeasible ∧
    (∀ j, BigMProdFeasible (M0 j) (q.toModSC.l₀ j) (q.toModSC.ζ j) (q.toModSC.w j) ∧
      BigMProdFeasible (M1 j) (q.toModSC.l₁ j) (P.phiCup j (q.toModSC.z j)) (q.toModSC.p j)) ∧
    (∀ j, innerApproxObj (P.phiCap j) (S j) (q.toModSC.μ j) ≤ q.toModSC.ζ j) ∧
    ∀ j, innerApproxFeasible (S j) (q.toModSC.z j) (q.toModSC.μ j) ∧
      (∀ r ∈ S j, P.phiCap j r - q.toModSC.α j - q.toModSC.β j * r + q.toModSC.γ j r = 0) ∧
      IsCompSlackLinearized (S j) (M2 j) (M3 j) (q.toModSC.μ j) (q.toModSC.γ j) (q.u j)}

lemma InverseSProblem.modSCLinFeasible_def (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) :
    P.modSCLinFeasible S M0 M1 M2 M3 =
      {q | q.toModSC.toBinary ∈ P.binaryFeasible ∧
        (∀ j, BigMProdFeasible (M0 j) (q.toModSC.l₀ j) (q.toModSC.ζ j) (q.toModSC.w j) ∧
          BigMProdFeasible (M1 j) (q.toModSC.l₁ j) (P.phiCup j (q.toModSC.z j))
            (q.toModSC.p j)) ∧
        (∀ j, innerApproxObj (P.phiCap j) (S j) (q.toModSC.μ j) ≤ q.toModSC.ζ j) ∧
        ∀ j, innerApproxFeasible (S j) (q.toModSC.z j) (q.toModSC.μ j) ∧
          (∀ r ∈ S j, P.phiCap j r - q.toModSC.α j - q.toModSC.β j * r + q.toModSC.γ j r = 0) ∧
          IsCompSlackLinearized (S j) (M2 j) (M3 j) (q.toModSC.μ j) (q.toModSC.γ j) (q.u j)} := by
  rfl

@[simp]
lemma InverseSProblem.mem_modSCLinFeasible_iff (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) {q : ModSCLinPoint ιI ιJ ιN} :
    q ∈ P.modSCLinFeasible S M0 M1 M2 M3 ↔
      q.toModSC.toBinary ∈ P.binaryFeasible ∧
      (∀ j, BigMProdFeasible (M0 j) (q.toModSC.l₀ j) (q.toModSC.ζ j) (q.toModSC.w j) ∧
        BigMProdFeasible (M1 j) (q.toModSC.l₁ j) (P.phiCup j (q.toModSC.z j)) (q.toModSC.p j)) ∧
      (∀ j, innerApproxObj (P.phiCap j) (S j) (q.toModSC.μ j) ≤ q.toModSC.ζ j) ∧
      ∀ j, innerApproxFeasible (S j) (q.toModSC.z j) (q.toModSC.μ j) ∧
        (∀ r ∈ S j, P.phiCap j r - q.toModSC.α j - q.toModSC.β j * r + q.toModSC.γ j r = 0) ∧
        IsCompSlackLinearized (S j) (M2 j) (M3 j) (q.toModSC.μ j) (q.toModSC.γ j) (q.u j) := by
  rfl

/-- Objective function of the complementary-slackness linearized CMIP. -/
def InverseSProblem.modSCLinObj [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : ModSCLinPoint ιI ιJ ιN) : ℝ :=
  P.modSCObj q.toModSC

lemma InverseSProblem.modSCLinObj_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : ModSCLinPoint ιI ιJ ιN) :
    P.modSCLinObj q = P.modSCObj q.toModSC := by rfl

/-- Every feasible point of the linearized CMIP projects to a feasible point of `Mod-S^c`. -/
theorem InverseSProblem.toModSC_mem_modSCFeasible (P : InverseSProblem ιI ιJ ιM ιN)
    {S : ιJ → Finset ℝ} {M0 M1 M2 M3 : ιJ → ℝ} {q : ModSCLinPoint ιI ιJ ιN}
    (hq : q ∈ P.modSCLinFeasible S M0 M1 M2 M3) :
    q.toModSC ∈ P.modSCFeasible S M0 M1 := by
  have hmem := (P.mem_modSCLinFeasible_iff S M0 M1 M2 M3).mp hq
  rw [P.mem_modSCFeasible_iff]
  exact ⟨hmem.1, hmem.2.1, hmem.2.2.1, fun j ↦
    isInnerApproxKKT_of_compSlackLinearized (hmem.2.2.2 j).1 (hmem.2.2.2 j).2.1 (hmem.2.2.2 j).2.2⟩

/-- Existence of uniform nonnegative Big-$M$ constants `M2` (valid with `M3 = 1`) lifting every
`Mod-S^c` feasible point to the linearized CMIP with identical `(x, y, z, l₀, l₁, w, p, ζ)` and
identical objective value. -/
theorem InverseSProblem.exists_uniform_bigM2_modSCLin [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) :
    ∃ M2 : ιJ → ℝ, (∀ j, 0 ≤ M2 j) ∧
      ∀ (M0 M1 : ιJ → ℝ) (q : ModSCPoint ιI ιJ ιN), q ∈ P.modSCFeasible S M0 M1 →
        ∃ qLin ∈ P.modSCLinFeasible S M0 M1 M2 (fun _ ↦ 1),
          qLin.toModSC.toBilevel = q.toBilevel ∧ P.modSCLinObj qLin = P.modSCObj q := by
  have hexM2 : ∀ j, ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ z ∈ Set.Icc (P.e j) (P.K j),
      ∃ μ α β γ u, IsInnerApproxKKT (P.phiCap j) (S j) z μ α β γ ∧
        IsCompSlackLinearized (S j) M₂ 1 μ γ u := fun j ↦
    exists_uniform_bigM2 (phiCap_concaveOn P j (hφ j)) (hS j).1 (hS j).2.1 (hS j).2.2
  choose M2 hM2_nn hM2 using hexM2
  refine ⟨M2, hM2_nn, fun M0 M1 q hq ↦ ?_⟩
  have hmem := (P.mem_modSCFeasible_iff S M0 M1).mp hq
  have hex : ∀ j, ∃ μ α β γ u,
      IsInnerApproxKKT (P.phiCap j) (S j) (q.z j) μ α β γ ∧
      IsCompSlackLinearized (S j) (M2 j) 1 μ γ u := fun j ↦
    hM2 j (q.z j) (binaryFeasible_z_mem_Icc hmem.1 j)
  choose μ α β γ u hKKT hlin using hex
  let qLin : ModSCLinPoint ιI ιJ ιN :=
    ⟨⟨q.x, q.y, q.z, q.l₀, q.l₁, q.w, q.p, q.ζ, α, β, γ, μ⟩, u⟩
  refine ⟨qLin, ?_, by rw [ModSCPoint.toBilevel_def, ModSCPoint.toBilevel_def],
    by rw [P.modSCLinObj_def, P.modSCObj_def, P.modSCObj_def]⟩
  rw [P.mem_modSCLinFeasible_iff]
  refine ⟨hmem.1, hmem.2.1, fun j ↦ ?_, fun j ↦ ?_⟩
  · change innerApproxObj (P.phiCap j) (S j) (μ j) ≤ q.ζ j
    rw [(hKKT j).obj_eq_innerApproxVal]
    exact P.modSC_innerApprox_le_zeta hq j
  · have hk := (isInnerApproxKKT_iff _ _ _ _ _ _ _).mp (hKKT j)
    exact ⟨hk.1, hk.2.1, hlin j⟩

/-- Continuous variable space `(x, z, w, p, ζ, α, β, γ, μ)` of the linearized CMIP for fixed
discrete variables `(y, l₀, l₁, u)`. -/
abbrev ModSCLinCont (ιI ιJ : Type*) :=
  Matrix ιI ιJ ℝ × (ιJ → ℝ) × (ιJ → ℝ) × (ιJ → ℝ) × (ιJ → ℝ) ×
    (ιJ → ℝ) × (ιJ → ℝ) × (ιJ → ℝ → ℝ) × (ιJ → ℝ → ℝ)

/-- Assemble a `ModSCLinPoint` from fixed discrete tuple `(y, l₀, l₁, u)` and continuous
coordinates `v : ModSCLinCont ιI ιJ`. -/
def ModSCLinPoint.ofSlice (y : ιN → ℤ) (l₀ l₁ : ιJ → ℝ) (u : ιJ → ℝ → ℝ)
    (v : ModSCLinCont ιI ιJ) : ModSCLinPoint ιI ιJ ιN :=
  ⟨⟨v.1, y, v.2.1, l₀, l₁, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1,
    v.2.2.2.2.2.1, v.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.2⟩, u⟩

lemma ModSCLinPoint.ofSlice_def (y : ιN → ℤ) (l₀ l₁ : ιJ → ℝ) (u : ιJ → ℝ → ℝ)
    (v : ModSCLinCont ιI ιJ) :
    ModSCLinPoint.ofSlice y l₀ l₁ u v =
      ⟨⟨v.1, y, v.2.1, l₀, l₁, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1,
        v.2.2.2.2.2.1, v.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.2⟩, u⟩ := by rfl

/-- Continuous feasible slice of the linearized CMIP for fixed `(y, l₀, l₁, u)`. -/
def InverseSProblem.modSCLinSlice (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ)
    (y : ιN → ℤ) (l₀ l₁ : ιJ → ℝ) (u : ιJ → ℝ → ℝ) : Set (ModSCLinCont ιI ιJ) :=
  {v | ModSCLinPoint.ofSlice y l₀ l₁ u v ∈ P.modSCLinFeasible S M0 M1 M2 M3}

lemma InverseSProblem.modSCLinSlice_def (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ)
    (y : ιN → ℤ) (l₀ l₁ : ιJ → ℝ) (u : ιJ → ℝ → ℝ) :
    P.modSCLinSlice S M0 M1 M2 M3 y l₀ l₁ u =
      {v | ModSCLinPoint.ofSlice y l₀ l₁ u v ∈ P.modSCLinFeasible S M0 M1 M2 M3} := by rfl

@[simp]
lemma InverseSProblem.mem_modSCLinSlice_iff (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ)
    (y : ιN → ℤ) (l₀ l₁ : ιJ → ℝ) (u : ιJ → ℝ → ℝ) {v : ModSCLinCont ιI ιJ} :
    v ∈ P.modSCLinSlice S M0 M1 M2 M3 y l₀ l₁ u ↔
      ModSCLinPoint.ofSlice y l₀ l₁ u v ∈ P.modSCLinFeasible S M0 M1 M2 M3 := by rfl

/-- Convexity of the continuous feasible slice of the linearized CMIP for any fixed discrete tuple
`(y, l₀, l₁, u)`. -/
theorem InverseSProblem.modSCLinSlice_convex (P : InverseSProblem ιI ιJ ιM ιN)
    (hg : ∀ m, ConvexOn ℝ Set.univ (P.g m))
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ)
    (y : ιN → ℤ) (l₀ l₁ : ιJ → ℝ) (u : ιJ → ℝ → ℝ) :
    Convex ℝ (P.modSCLinSlice S M0 M1 M2 M3 y l₀ l₁ u) := by
  rintro ⟨x₁, z₁, w₁, p₁, ζ₁, α₁, β₁, γ₁, μ₁⟩ hv₁ ⟨x₂, z₂, w₂, p₂, ζ₂, α₂, β₂, γ₂, μ₂⟩ hv₂
    a b ha hb hab
  simp only [P.mem_modSCLinSlice_iff, P.mem_modSCLinFeasible_iff, ModSCLinPoint.ofSlice_def,
    Prod.smul_mk, Prod.mk_add_mk] at hv₁ hv₂ ⊢
  have hbin1 := P.mem_binaryFeasible_iff.mp hv₁.1
  have hbin2 := P.mem_binaryFeasible_iff.mp hv₂.1
  have horig1 := P.mem_origFeasible_iff.mp hbin1.1
  have horig2 := P.mem_origFeasible_iff.mp hbin2.1
  simp only [ModSCPoint.toBinary_toOrig, ModSCPoint.toOrig_fst, ModSCPoint.toOrig_snd_fst,
    ModSCPoint.toOrig_snd_snd, ModSCPoint.toBinary_z, ModSCPoint.toBinary_l₀,
    ModSCPoint.toBinary_l₁] at hbin1 hbin2 horig1 horig2
  have hlin : ∀ t : ℝ, t = a * t + b * t := fun t ↦ by rw [← add_mul, hab, one_mul]
  refine ⟨?_, fun j ↦ ⟨?_, ?_⟩, fun j ↦ ?_, fun j ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [P.mem_binaryFeasible_iff]
    refine ⟨?_, hbin1.2.1, hbin1.2.2.1, fun j ↦ ?_⟩
    · rw [P.mem_origFeasible_iff]
      simp only [ModSCPoint.toBinary_toOrig, ModSCPoint.toOrig_fst, ModSCPoint.toOrig_snd_fst,
        ModSCPoint.toOrig_snd_snd]
      refine ⟨fun m ↦ ?_, fun j ↦ convex_Icc (P.e j) (P.K j) (horig1.2 j) (horig2.2 j) ha hb hab⟩
      have hpt : (a • x₁ + b • x₂, intVecCast y, a • z₁ + b • z₂) =
          a • (x₁, intVecCast y, z₁) + b • (x₂, intVecCast y, z₂) := by
        ext <;> simp [← add_mul, hab]
      have hconv := (hg m).2 (Set.mem_univ (x₁, intVecCast y, z₁))
        (Set.mem_univ (x₂, intVecCast y, z₂)) ha hb hab
      simp only [smul_eq_mul] at hconv
      rw [hpt]; nlinarith [horig1.1 m, horig2.1 m]
    · simp only [ModSCPoint.toBinary_z, ModSCPoint.toBinary_l₀, ModSCPoint.toBinary_l₁,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [hlin (P.z₀ j * l₁ j), (hbin1.2.2.2 j).1, (hbin2.2.2.2 j).1],
        by nlinarith [hlin (P.K j * l₁ j + P.z₀ j * l₀ j), (hbin1.2.2.2 j).2, (hbin2.2.2.2 j).2]⟩
  · have hw1 := (bigMProdFeasible_iff _ _ _ _).mp (hv₁.2.1 j).1
    have hw2 := (bigMProdFeasible_iff _ _ _ _).mp (hv₂.2.1 j).1
    rw [bigMProdFeasible_iff]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith [hlin (M0 j * l₀ j)],
      by nlinarith [hlin (M0 j * l₀ j), hlin (M0 j)]⟩
  · have hp1 := (bigMProdFeasible_iff _ _ _ _).mp (hv₁.2.1 j).2
    have hp2 := (bigMProdFeasible_iff _ _ _ _).mp (hv₂.2.1 j).2
    have hcup := (phiCup_convexOn P j (hφ j)).2 (horig1.2 j) (horig2.2 j) ha hb hab
    rw [bigMProdFeasible_iff]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcup ⊢
    exact ⟨by nlinarith, by nlinarith [hlin (M1 j * l₁ j)],
      by nlinarith [hlin (M1 j * l₁ j), hlin (M1 j)]⟩
  · rw [innerApproxObj_def]
    have hsum : ∑ r ∈ S j, (a • μ₁ + b • μ₂) j r * P.phiCap j r =
        a * innerApproxObj (P.phiCap j) (S j) (μ₁ j) +
        b * innerApproxObj (P.phiCap j) (S j) (μ₂ j) := by
      rw [innerApproxObj_def, innerApproxObj_def, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum ⊢
    rw [hsum]; nlinarith [hv₁.2.2.1 j, hv₂.2.2.1 j]
  · have hf1 := (innerApproxFeasible_iff _ _ _).mp (hv₁.2.2.2 j).1
    have hf2 := (innerApproxFeasible_iff _ _ _).mp (hv₂.2.2.2 j).1
    rw [innerApproxFeasible_iff]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨fun r hr ↦ by nlinarith [hf1.1 r hr, hf2.1 r hr], ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf1.2.1, hf2.2.1]; linarith
    · have hlin' : ∀ r, (a * μ₁ j r + b * μ₂ j r) * r = a * (μ₁ j r * r) + b * (μ₂ j r * r) :=
        fun _ ↦ by ring
      simp only [hlin', Finset.sum_add_distrib, ← Finset.mul_sum, hf1.2.2, hf2.2.2]
  · intro r hr
    have hs1 := (hv₁.2.2.2 j).2.1 r hr
    have hs2 := (hv₂.2.2.2 j).2.1 r hr
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hcomb : P.phiCap j r - (a * α₁ j + b * α₂ j) - (a * β₁ j + b * β₂ j) * r +
        (a * γ₁ j r + b * γ₂ j r) =
        a * (P.phiCap j r - α₁ j - β₁ j * r + γ₁ j r) +
        b * (P.phiCap j r - α₂ j - β₂ j * r + γ₂ j r) +
        (1 - (a + b)) * P.phiCap j r := by ring
    rw [hcomb, hs1, hs2, hab]; ring
  · rw [isCompSlackLinearized_iff]
    intro r hr
    have hc1 := (isCompSlackLinearized_iff _ _ _ _ _ _).mp (hv₁.2.2.2 j).2.2 r hr
    have hc2 := (isCompSlackLinearized_iff _ _ _ _ _ _).mp (hv₂.2.2.2 j).2.2 r hr
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, hc1.2.2.1,
      by nlinarith [hlin (M2 j * u j r)], by nlinarith [hlin (M3 j * (1 - u j r))]⟩

/-- Convexity of the linearized CMIP objective over the continuous feasible slice for any fixed
discrete tuple `(y, l₀, l₁, u)`. -/
theorem InverseSProblem.modSCLinObj_convexOn_slice [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hf : ConvexOn ℝ Set.univ P.f)
    (hg : ∀ m, ConvexOn ℝ Set.univ (P.g m))
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ)
    (y : ιN → ℤ) (l₀ l₁ : ιJ → ℝ) (u : ιJ → ℝ → ℝ) :
    ConvexOn ℝ (P.modSCLinSlice S M0 M1 M2 M3 y l₀ l₁ u)
      (fun v ↦ P.modSCLinObj (ModSCLinPoint.ofSlice y l₀ l₁ u v)) := by
  refine ⟨P.modSCLinSlice_convex hg hφ S M0 M1 M2 M3 y l₀ l₁ u, ?_⟩
  rintro ⟨x₁, z₁, w₁, p₁, ζ₁, α₁, β₁, γ₁, μ₁⟩ _ ⟨x₂, z₂, w₂, p₂, ζ₂, α₂, β₂, γ₂, μ₂⟩ _
    a b ha hb hab
  simp only [smul_eq_mul, P.modSCLinObj_def, P.modSCObj_def, ModSCLinPoint.ofSlice_def]
  have hpt : (a • x₁ + b • x₂, intVecCast y) =
      a • (x₁, intVecCast y) + b • (x₂, intVecCast y) := by
    ext <;> simp [← add_mul, hab]
  have hconv := hf.2 (Set.mem_univ (x₁, intVecCast y)) (Set.mem_univ (x₂, intVecCast y))
    ha hb hab
  simp only [smul_eq_mul] at hconv
  simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hpt]; linarith

end ModSCLinearized

/-! ### 5. Relaxation bounds, grid monotonicity, and exactness on grid points -/

section RelaxationBounds

/-- Every feasible point of `Mod-S^c` projects to a feasible point of the original problem. -/
theorem InverseSProblem.toOrig_mem_origFeasible_of_modSC (P : InverseSProblem ιI ιJ ιM ιN)
    {S : ιJ → Finset ℝ} {M0 M1 : ιJ → ℝ} {q : ModSCPoint ιI ιJ ιN}
    (hq : q ∈ P.modSCFeasible S M0 M1) :
    q.toOrig ∈ P.origFeasible := by
  rw [← ModSCPoint.toBinary_toOrig]
  exact (P.mem_binaryFeasible_iff.mp ((P.mem_modSCFeasible_iff S M0 M1).mp hq).1).1

/-- Pointwise epigraph lower bounds at any feasible point of `Mod-S^c`:
`l_{j0} · innerApproxVal ≤ w_j` and `l_{j1} · φ_j^∪(z_j) ≤ p_j`. -/
theorem InverseSProblem.modSC_epigraph_lower_bounds (P : InverseSProblem ιI ιJ ιM ιN)
    {S : ιJ → Finset ℝ} {M0 M1 : ιJ → ℝ} {q : ModSCPoint ιI ιJ ιN}
    (hq : q ∈ P.modSCFeasible S M0 M1) (j : ιJ) :
    q.l₀ j * innerApproxVal (P.phiCap j) (S j) (q.z j) ≤ q.w j ∧
    q.l₁ j * P.phiCup j (q.z j) ≤ q.p j := by
  have hmem := (P.mem_modSCFeasible_iff S M0 M1).mp hq
  have hbin := P.mem_binaryFeasible_iff.mp hmem.1
  have hw0 := mul_le_mul_of_nonneg_left (P.modSC_innerApprox_le_zeta hq j) (hbin.2.1 j).1.nonneg
  exact ⟨hw0.trans (bigMProdFeasible_ge_mul (hbin.2.1 j).1 (hmem.2.1 j).1),
    bigMProdFeasible_ge_mul (hbin.2.1 j).2 (hmem.2.1 j).2⟩

/-- Every binary-feasible point lifts to a feasible point of `Mod-S^c` with tight constants
`P.bigM0, P.bigM1` and exact epigraph values `w_j = l_{j0} · innerApproxVal` and
`p_j = l_{j1} · φ_j^∪(z_j)`. -/
theorem InverseSProblem.exists_modSCFeasible_lift_of_binary (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) {bin : BinaryPoint ιI ιJ ιN}
    (hbin : bin ∈ P.binaryFeasible) :
    ∃ q ∈ P.modSCFeasible S P.bigM0 P.bigM1,
      q.toBinary = bin ∧
      (∀ j, q.w j = bin.l₀ j * innerApproxVal (P.phiCap j) (S j) (bin.z j)) ∧
      (∀ j, q.p j = bin.l₁ j * P.phiCup j (bin.z j)) := by
  have hbm := P.mem_binaryFeasible_iff.mp hbin
  let ζ : ιJ → ℝ := fun j ↦ innerApproxVal (P.phiCap j) (S j) (bin.z j)
  let b : BilevelPoint ιI ιJ ιN :=
    ⟨bin.x, bin.y, bin.z, bin.l₀, bin.l₁,
      fun j ↦ bin.l₀ j * ζ j, fun j ↦ bin.l₁ j * P.phiCup j (bin.z j), ζ⟩
  have hb : b ∈ P.bilevelFeasible S P.bigM0 P.bigM1 := by
    rw [P.mem_bilevelFeasible_iff]
    refine ⟨hbin, fun j ↦ ⟨?_, ?_⟩, fun _ ↦ rfl⟩
    · have hz := binaryFeasible_z_mem_Icc hbin j
      have hle : ζ j ≤ P.bigM0 j :=
        (innerApproxVal_le (phiCap_concaveOn P j (hφ j)) (hS j).1 (hS j).2.1 (hS j).2.2 hz).trans
          (P.phiCap_le_bigM0 j (hφ j) hz)
      have hnn : 0 ≤ ζ j := innerApproxVal_nonneg (hS j).1 (hS j).2.1 hz
        fun r hr ↦ by rw [P.phiCap_def]; exact (hφ j).concaveExt_nonneg ((hS j).2.2 hr)
      exact bigMProdFeasible_mul_self (hbm.2.1 j).1 hle (fun _ ↦ hnn)
    · exact (P.theorem_1_bigM1_acceptable j (hφ j)).2.2.1 (bin.l₁ j) (bin.z j) (hbm.2.1 j).2
        (binaryFeasible_z_mem_Icc hbin j)
        (fun h1 ↦ by have hbnd := (hbm.2.2.2 j).1; rw [h1, mul_one] at hbnd; exact hbnd)
  obtain ⟨q, hq, hproj⟩ := exists_modSC_of_bilevel_aux P hφ hS hb
  exact ⟨q, hq, by rw [← ModSCPoint.toBilevel_toBinary, hproj]; rfl,
    fun j ↦ congrArg (fun t : BilevelPoint ιI ιJ ιN ↦ t.w j) hproj,
    fun j ↦ congrArg (fun t : BilevelPoint ιI ιJ ιN ↦ t.p j) hproj⟩

/-- Every feasible point of the original problem lifts to a feasible point of `Mod-S^c` with the
same `(x, y, z)` projection and objective value at most `P.origObj r`. -/
theorem InverseSProblem.exists_modSCFeasible_lift_of_orig [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S)
    {r : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)} (hr : r ∈ P.origFeasible) :
    ∃ q ∈ P.modSCFeasible S P.bigM0 P.bigM1, q.toOrig = r ∧ P.modSCObj q ≤ P.origObj r := by
  obtain ⟨bin, hbin, hbin_orig, hbin_obj⟩ := P.exists_binaryFeasible_lift hφ hr
  obtain ⟨q, hq, hq_bin, hqw, hqp⟩ := P.exists_modSCFeasible_lift_of_binary hφ hS hbin
  refine ⟨q, hq, by rw [← ModSCPoint.toBinary_toOrig, hq_bin, hbin_orig], ?_⟩
  have hbm := P.mem_binaryFeasible_iff.mp hbin
  have hx : q.x = bin.x := congrArg BinaryPoint.x hq_bin
  have hy : q.y = bin.y := congrArg BinaryPoint.y hq_bin
  rw [← hbin_obj, P.modSCObj_def, P.binaryObj_def, hx, hy]
  have hsum_w : ∑ j : ιJ, q.w j ≤ ∑ j : ιJ, bin.l₀ j * P.phiCap j (bin.z j) :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [hqw j]
      exact mul_le_mul_of_nonneg_left
        (innerApproxVal_le (phiCap_concaveOn P j (hφ j)) (hS j).1 (hS j).2.1 (hS j).2.2
          (binaryFeasible_z_mem_Icc hbin j)) (hbm.2.1 j).1.nonneg
  have hsum_p : ∑ j : ιJ, q.p j = ∑ j : ιJ, bin.l₁ j * P.phiCup j (bin.z j) :=
    Finset.sum_congr rfl fun j _ ↦ hqp j
  linarith

/-- Lower-bound property of `Mod-S^c`: the optimal value of `Mod-S^c` bounds the original
objective from below over the entire original feasible set. -/
theorem InverseSProblem.modSC_lower_bound [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) {q : ModSCPoint ιI ιJ ιN}
    (hq : P.IsModSCOptimal S P.bigM0 P.bigM1 q)
    {r : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)} (hr : r ∈ P.origFeasible) :
    P.modSCObj q ≤ P.origObj r := by
  obtain ⟨q', hq', _, hobj⟩ := P.exists_modSCFeasible_lift_of_orig hφ hS hr
  exact (((P.isModSCOptimal_iff S P.bigM0 P.bigM1 q).mp hq).2 q' hq').trans hobj

/-- Upper-bound property of `Mod-S^c`: any optimal solution of `Mod-S^c` projects to an original
feasible point whose original objective dominates the `Mod-S^c` lower bound. -/
theorem InverseSProblem.modSC_upper_bound [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) {q : ModSCPoint ιI ιJ ιN}
    (hq : P.IsModSCOptimal S P.bigM0 P.bigM1 q) :
    q.toOrig ∈ P.origFeasible ∧ P.modSCObj q ≤ P.origObj q.toOrig := by
  have horig := P.toOrig_mem_origFeasible_of_modSC ((P.isModSCOptimal_iff _ _ _ _).mp hq).1
  exact ⟨horig, P.modSC_lower_bound hφ hS hq horig⟩

/-- Relaxation monotonicity in the sample grid: enlarging `S₁ ⊆ S₂` tightens the relaxation, so
every feasible point of `Mod-S₂` lifts to a feasible point of `Mod-S₁` with identical `(x, y, z)`
projection and objective value no larger. -/
theorem InverseSProblem.modSC_mono_sampleSet [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S₁ S₂ : ιJ → Finset ℝ} (hS₁ : P.CoversBounds S₁) (hsub : ∀ j, S₁ j ⊆ S₂ j)
    {M0 M1 : ιJ → ℝ} {q₂ : ModSCPoint ιI ιJ ιN} (hq₂ : q₂ ∈ P.modSCFeasible S₂ M0 M1) :
    ∃ q₁ ∈ P.modSCFeasible S₁ M0 M1, q₁.toOrig = q₂.toOrig ∧ P.modSCObj q₁ ≤ P.modSCObj q₂ := by
  have hmem := (P.mem_modSCFeasible_iff S₂ M0 M1).mp hq₂
  let b₁ : BilevelPoint ιI ιJ ιN :=
    ⟨q₂.x, q₂.y, q₂.z, q₂.l₀, q₂.l₁, q₂.w, q₂.p,
      fun j ↦ innerApproxVal (P.phiCap j) (S₁ j) (q₂.z j)⟩
  have hb₁ : b₁ ∈ P.bilevelFeasible S₁ M0 M1 := by
    rw [P.mem_bilevelFeasible_iff]
    refine ⟨hmem.1, fun j ↦ ⟨?_, (hmem.2.1 j).2⟩, fun _ ↦ rfl⟩
    have hmono : innerApproxVal (P.phiCap j) (S₁ j) (q₂.z j) ≤
        innerApproxVal (P.phiCap j) (S₂ j) (q₂.z j) :=
      innerApproxVal_mono (hS₁ j).1 (hS₁ j).2.1 (binaryFeasible_z_mem_Icc hmem.1 j) (hsub j)
    have hle : innerApproxVal (P.phiCap j) (S₁ j) (q₂.z j) ≤ q₂.ζ j :=
      hmono.trans (P.modSC_innerApprox_le_zeta hq₂ j)
    have hw := (bigMProdFeasible_iff _ _ _ _).mp (hmem.2.1 j).1
    rw [bigMProdFeasible_iff]
    exact ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩
  obtain ⟨q₁, hq₁, hproj, hobj⟩ := P.exists_modSC_of_bilevel hφ hS₁ hb₁
  exact ⟨q₁, hq₁, by rw [← ModSCPoint.toBilevel_toOrig, hproj]; rfl,
    by rw [hobj, P.bilevelObj_def, P.modSCObj_def]⟩

/-- Exactness at grid points: if every component `q.z j` lies in `S j`, then `P.origObj q.toOrig ≤
P.modSCObj q`. -/
theorem InverseSProblem.origObj_le_modSCObj_of_mem [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) {M0 M1 : ιJ → ℝ}
    {q : ModSCPoint ιI ιJ ιN} (hq : q ∈ P.modSCFeasible S M0 M1)
    (hzS : ∀ j, q.z j ∈ S j) :
    P.origObj q.toOrig ≤ P.modSCObj q := by
  have hbin := ((P.mem_modSCFeasible_iff S M0 M1).mp hq).1
  rw [← ModSCPoint.toBinary_toOrig, ← P.binaryObj_eq_origObj hφ hbin, P.binaryObj_def,
    P.modSCObj_def, ModSCPoint.toBinary_x, ModSCPoint.toBinary_y]
  have hw : ∑ j : ιJ, q.toBinary.l₀ j * P.phiCap j (q.toBinary.z j) ≤ ∑ j : ιJ, q.w j :=
    Finset.sum_le_sum fun j _ ↦ by
      simp only [ModSCPoint.toBinary_l₀, ModSCPoint.toBinary_z]
      rw [← innerApproxVal_eq_of_mem (phiCap_concaveOn P j (hφ j)) (hS j).2.2 (hzS j)]
      exact (P.modSC_epigraph_lower_bounds hq j).1
  have hp : ∑ j : ιJ, q.toBinary.l₁ j * P.phiCup j (q.toBinary.z j) ≤ ∑ j : ιJ, q.p j :=
    Finset.sum_le_sum fun j _ ↦ by
      simp only [ModSCPoint.toBinary_l₁, ModSCPoint.toBinary_z]
      exact (P.modSC_epigraph_lower_bounds hq j).2
  linarith

/-- Global optimality certificate at grid points: if an optimal solution `q` of `Mod-S^c` satisfies
`q.z j ∈ S j` for all `j`, then the optimality gap vanishes and `q.toOrig` is globally optimal. -/
theorem InverseSProblem.isOrigOptimal_of_modSCOptimal_of_mem [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) {q : ModSCPoint ιI ιJ ιN}
    (hq : P.IsModSCOptimal S P.bigM0 P.bigM1 q) (hzS : ∀ j, q.z j ∈ S j) :
    P.modSCObj q = P.origObj q.toOrig ∧ P.IsOrigOptimal q.toOrig := by
  have hub := P.modSC_upper_bound hφ hS hq
  have hle := P.origObj_le_modSCObj_of_mem hφ hS ((P.isModSCOptimal_iff _ _ _ _).mp hq).1 hzS
  have heq : P.modSCObj q = P.origObj q.toOrig := le_antisymm hub.2 hle
  refine ⟨heq, ?_⟩
  rw [P.isOrigOptimal_iff]
  exact ⟨hub.1, fun r hr ↦ by rw [← heq]; exact P.modSC_lower_bound hφ hS hq hr⟩

end RelaxationBounds

/-! ### 6. IOA algorithm sequence and convergence theorems -/

section IOAAlgorithm

/-- Sequence of approximation grids `S^c` generated by the IOA algorithm: starts at `S₀` and at
each iteration inserts the iterate's `z`-coordinate into every component grid. -/
noncomputable def ioaGridSeq (S₀ : ιJ → Finset ℝ) (q : ℕ → ModSCPoint ιI ιJ ιN) :
    ℕ → ιJ → Finset ℝ
  | 0 => S₀
  | c + 1 => fun j ↦
      let _ := Classical.decEq ℝ
      insert ((q c).z j) (ioaGridSeq S₀ q c j)

@[simp]
lemma ioaGridSeq_zero (S₀ : ιJ → Finset ℝ) (q : ℕ → ModSCPoint ιI ιJ ιN) :
    ioaGridSeq S₀ q 0 = S₀ := by rfl

@[simp]
lemma mem_ioaGridSeq_succ_iff (S₀ : ιJ → Finset ℝ) (q : ℕ → ModSCPoint ιI ιJ ιN)
    (c : ℕ) (j : ιJ) (r : ℝ) :
    r ∈ ioaGridSeq S₀ q (c + 1) j ↔ r = (q c).z j ∨ r ∈ ioaGridSeq S₀ q c j := by
  dsimp [ioaGridSeq]
  exact Finset.mem_insert

/-- Expressing the recursive grid update via any `DecidableEq ℝ` instance. -/
lemma ioaGridSeq_succ_eq_insert [DecidableEq ℝ] (S₀ : ιJ → Finset ℝ)
    (q : ℕ → ModSCPoint ιI ιJ ιN) (c : ℕ) (j : ιJ) :
    ioaGridSeq S₀ q (c + 1) j = insert ((q c).z j) (ioaGridSeq S₀ q c j) := by
  ext r; simp [mem_ioaGridSeq_succ_iff]

/-- Every IOA grid is contained in the next iteration's grid. -/
lemma ioaGridSeq_subset_succ (S₀ : ιJ → Finset ℝ) (q : ℕ → ModSCPoint ιI ιJ ιN)
    (c : ℕ) (j : ιJ) :
    ioaGridSeq S₀ q c j ⊆ ioaGridSeq S₀ q (c + 1) j :=
  fun r hr ↦ (mem_ioaGridSeq_succ_iff S₀ q c j r).mpr (Or.inr hr)

/-- The `z`-coordinate of iterate `c` lies in the approximation grid at iteration `c + 1`. -/
lemma mem_ioaGridSeq_succ_self (S₀ : ιJ → Finset ℝ) (q : ℕ → ModSCPoint ιI ιJ ιN)
    (c : ℕ) (j : ιJ) :
    (q c).z j ∈ ioaGridSeq S₀ q (c + 1) j :=
  (mem_ioaGridSeq_succ_iff S₀ q c j _).mpr (Or.inl rfl)

/-- An IOA iterate sequence starts from an admissible grid `S₀` and solves `Mod-S^c` globally at
every iteration `c`. -/
def InverseSProblem.IsIOASequence [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (S₀ : ιJ → Finset ℝ) (q : ℕ → ModSCPoint ιI ιJ ιN) : Prop :=
  P.CoversBounds S₀ ∧ ∀ c, P.IsModSCOptimal (ioaGridSeq S₀ q c) P.bigM0 P.bigM1 (q c)

lemma InverseSProblem.isIOASequence_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (S₀ : ιJ → Finset ℝ) (q : ℕ → ModSCPoint ιI ιJ ιN) :
    P.IsIOASequence S₀ q =
      (P.CoversBounds S₀ ∧ ∀ c, P.IsModSCOptimal (ioaGridSeq S₀ q c) P.bigM0 P.bigM1 (q c)) := by
  rfl

@[simp]
lemma InverseSProblem.isIOASequence_iff [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (S₀ : ιJ → Finset ℝ) (q : ℕ → ModSCPoint ιI ιJ ιN) :
    P.IsIOASequence S₀ q ↔
      P.CoversBounds S₀ ∧ ∀ c, P.IsModSCOptimal (ioaGridSeq S₀ q c) P.bigM0 P.bigM1 (q c) := by
  rfl

/-- Lower bound `LB_c = modSCObj (q c)` generated at iteration `c` of the IOA algorithm. -/
def InverseSProblem.ioaLB [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : ℕ → ModSCPoint ιI ιJ ιN) (c : ℕ) : ℝ :=
  P.modSCObj (q c)

/-- Upper bound `UB_c = origObj (q c).toOrig` generated at iteration `c` of the IOA algorithm. -/
def InverseSProblem.ioaUB [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : ℕ → ModSCPoint ιI ιJ ιN) (c : ℕ) : ℝ :=
  P.origObj (q c).toOrig

lemma InverseSProblem.ioaLB_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : ℕ → ModSCPoint ιI ιJ ιN) (c : ℕ) :
    P.ioaLB q c = P.modSCObj (q c) := by rfl

lemma InverseSProblem.ioaUB_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : ℕ → ModSCPoint ιI ιJ ιN) (c : ℕ) :
    P.ioaUB q c = P.origObj (q c).toOrig := by rfl

/-- Every approximation grid along an IOA sequence remains admissible (`CoversBounds`). -/
theorem InverseSProblem.IsIOASequence.coversBounds [Fintype ιJ]
    {P : InverseSProblem ιI ιJ ιM ιN} {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN}
    (hseq : P.IsIOASequence S₀ q) :
    ∀ c, P.CoversBounds (ioaGridSeq S₀ q c) := by
  classical
  intro c
  induction c with
  | zero => exact hseq.1
  | succ c ih =>
    have hq_feas := ((P.isModSCOptimal_iff _ _ _ _).mp (hseq.2 c)).1
    have horig := P.mem_origFeasible_iff.mp (P.toOrig_mem_origFeasible_of_modSC hq_feas)
    have hfun : ioaGridSeq S₀ q (c + 1) = fun j ↦ insert ((q c).z j) (ioaGridSeq S₀ q c j) :=
      funext fun j ↦ ioaGridSeq_succ_eq_insert S₀ q c j
    rw [hfun]
    exact ih.insert_point horig.2

/-- Every IOA lower bound `ioaLB q c` bounds the original objective from below over all feasible
solutions. -/
theorem InverseSProblem.IsIOASequence.lb_le_origObj [Fintype ιJ]
    {P : InverseSProblem ιI ιJ ιM ιN}
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q)
    (c : ℕ) {r : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)} (hr : r ∈ P.origFeasible) :
    P.ioaLB q c ≤ P.origObj r :=
  P.modSC_lower_bound hφ (hseq.coversBounds c) (hseq.2 c) hr

/-- At every IOA iteration, the lower bound does not exceed the upper bound. -/
theorem InverseSProblem.IsIOASequence.lb_le_ub [Fintype ιJ]
    {P : InverseSProblem ιI ιJ ιM ιN}
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q) (c : ℕ) :
    P.ioaLB q c ≤ P.ioaUB q c :=
  (P.modSC_upper_bound hφ (hseq.coversBounds c) (hseq.2 c)).2

/-- Optimality under repeated `z`-coordinates: if two consecutive IOA iterates share the same
`z`-vector, the optimality gap closes at iteration `c + 1` and `(q (c + 1)).toOrig` is globally
optimal for the original problem. -/
theorem InverseSProblem.theorem_2_optimal_of_same_z [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q) {c : ℕ}
    (hz : (q (c + 1)).z = (q c).z) :
    P.ioaLB q (c + 1) = P.ioaUB q (c + 1) ∧ P.IsOrigOptimal (q (c + 1)).toOrig :=
  P.isOrigOptimal_of_modSCOptimal_of_mem hφ (hseq.coversBounds (c + 1)) (hseq.2 (c + 1))
    fun j ↦ by rw [hz]; exact mem_ioaGridSeq_succ_self S₀ q c j

/-- Whenever two consecutive IOA iterates share the same `z`-vector, the earlier iterate
`(q c).toOrig` is also globally optimal for the original problem. -/
theorem InverseSProblem.theorem_2_prev_optimal_of_same_z [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q) {c : ℕ}
    (hz : (q (c + 1)).z = (q c).z) :
    P.IsOrigOptimal (q c).toOrig := by
  have hopt_next := (P.theorem_2_optimal_of_same_z hφ hseq hz).2
  have hfeas_c := ((P.isModSCOptimal_iff _ _ _ _).mp (hseq.2 c)).1
  have hfeas_n := ((P.isModSCOptimal_iff _ _ _ _).mp (hseq.2 (c + 1))).1
  have hbin_c := P.mem_binaryFeasible_iff.mp ((P.mem_modSCFeasible_iff _ _ _).mp hfeas_c).1
  let bin' : BinaryPoint ιI ιJ ιN := ⟨(q (c + 1)).x, (q (c + 1)).y, (q c).z, (q c).l₀, (q c).l₁⟩
  have hbin' : bin' ∈ P.binaryFeasible := by
    rw [P.mem_binaryFeasible_iff]
    have horig_eq : bin'.toOrig = (q (c + 1)).toOrig := by
      dsimp only [bin']; rw [BinaryPoint.toOrig_def, ModSCPoint.toOrig_def, hz]
    exact ⟨horig_eq ▸ P.toOrig_mem_origFeasible_of_modSC hfeas_n,
      hbin_c.2.1, hbin_c.2.2.1, hbin_c.2.2.2⟩
  obtain ⟨q', hq', hq'_bin, hq'w, hq'p⟩ :=
    P.exists_modSCFeasible_lift_of_binary hφ (hseq.coversBounds c) hbin'
  have hle_opt := ((P.isModSCOptimal_iff _ _ _ _).mp (hseq.2 c)).2 q' hq'
  have hsum_w : ∑ j : ιJ, q'.w j ≤ ∑ j : ιJ, (q c).w j :=
    Finset.sum_le_sum fun j _ ↦ by rw [hq'w j]; exact (P.modSC_epigraph_lower_bounds hfeas_c j).1
  have hsum_p : ∑ j : ιJ, q'.p j ≤ ∑ j : ιJ, (q c).p j :=
    Finset.sum_le_sum fun j _ ↦ by rw [hq'p j]; exact (P.modSC_epigraph_lower_bounds hfeas_c j).2
  have hx' : q'.x = (q (c + 1)).x := congrArg BinaryPoint.x hq'_bin
  have hy' : q'.y = (q (c + 1)).y := congrArg BinaryPoint.y hq'_bin
  have hf_le : P.f ((q c).x, intVecCast (q c).y) ≤
      P.f ((q (c + 1)).x, intVecCast (q (c + 1)).y) := by
    rw [P.modSCObj_def, P.modSCObj_def, hx', hy'] at hle_opt
    linarith
  have horig_le : P.origObj (q c).toOrig ≤ P.origObj (q (c + 1)).toOrig := by
    rw [P.origObj_def, P.origObj_def, ModSCPoint.toOrig_fst, ModSCPoint.toOrig_snd_fst,
      ModSCPoint.toOrig_snd_snd, ModSCPoint.toOrig_fst, ModSCPoint.toOrig_snd_fst,
      ModSCPoint.toOrig_snd_snd, hz]
    linarith
  rw [P.isOrigOptimal_iff] at hopt_next ⊢
  exact ⟨P.toOrig_mem_origFeasible_of_modSC hfeas_c, fun r hr ↦ horig_le.trans (hopt_next.2 r hr)⟩

/-- Exact termination when two consecutive IOA iterations produce the same `(x, y, z, w, p)`
solution: the optimality gap vanishes at both iterations and `(q c).toOrig` is globally optimal. -/
theorem InverseSProblem.theorem_2_equal_consecutive_solutions [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q) {c : ℕ}
    (heq : (q (c + 1)).x = (q c).x ∧ (q (c + 1)).y = (q c).y ∧ (q (c + 1)).z = (q c).z ∧
      (q (c + 1)).w = (q c).w ∧ (q (c + 1)).p = (q c).p) :
    P.ioaLB q (c + 1) = P.ioaUB q (c + 1) ∧ P.ioaLB q c = P.ioaUB q c ∧
      P.IsOrigOptimal (q c).toOrig := by
  have hnext := P.theorem_2_optimal_of_same_z hφ hseq heq.2.2.1
  have horig_eq : (q (c + 1)).toOrig = (q c).toOrig := by
    rw [ModSCPoint.toOrig_def, ModSCPoint.toOrig_def, heq.1, heq.2.1, heq.2.2.1]
  have hlb_eq : P.ioaLB q (c + 1) = P.ioaLB q c := by
    rw [P.ioaLB_def, P.ioaLB_def, P.modSCObj_def, P.modSCObj_def, heq.1, heq.2.1, heq.2.2.2.1,
      heq.2.2.2.2]
  have hub_eq : P.ioaUB q (c + 1) = P.ioaUB q c := by rw [P.ioaUB_def, P.ioaUB_def, horig_eq]
  exact ⟨hnext.1, hlb_eq.symm.trans (hnext.1.trans hub_eq), horig_eq ▸ hnext.2⟩

/-- Unconditional lower-bound monotonicity: along any IOA sequence, `ioaLB q c ≤ ioaLB q (c + 1)`.
-/
theorem InverseSProblem.theorem_3_lower_bound_nondecreasing [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q) (c : ℕ) :
    P.ioaLB q c ≤ P.ioaLB q (c + 1) := by
  have hfeas_n := ((P.isModSCOptimal_iff _ _ _ _).mp (hseq.2 (c + 1))).1
  obtain ⟨q₁, hq₁, _, hobj⟩ := P.modSC_mono_sampleSet hφ (hseq.coversBounds c)
    (ioaGridSeq_subset_succ S₀ q c) hfeas_n
  exact (((P.isModSCOptimal_iff _ _ _ _).mp (hseq.2 c)).2 q₁ hq₁).trans hobj

/-- The sequence of IOA lower bounds `ioaLB q` is monotonically nondecreasing. -/
theorem InverseSProblem.theorem_3_lower_bound_monotone [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q) :
    Monotone (P.ioaLB q) :=
  monotone_nat_of_le_succ (P.theorem_3_lower_bound_nondecreasing hφ hseq)

/-- Strict lower-bound improvement under unique optimal `z`-projection of `Mod-S^c`. -/
theorem InverseSProblem.theorem_3_lower_bound_strict_of_unique_opt [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q) {c : ℕ}
    (hnotopt : ¬ P.IsOrigOptimal (q c).toOrig)
    (huniq : ∀ q' ∈ P.modSCFeasible (ioaGridSeq S₀ q c) P.bigM0 P.bigM1,
      P.modSCObj q' ≤ P.modSCObj (q c) → q'.z = (q c).z) :
    P.ioaLB q c < P.ioaLB q (c + 1) := by
  by_contra hnotlt
  have hle : P.modSCObj (q (c + 1)) ≤ P.modSCObj (q c) := not_lt.mp hnotlt
  have hfeas_n := ((P.isModSCOptimal_iff _ _ _ _).mp (hseq.2 (c + 1))).1
  obtain ⟨q₁, hq₁, horig₁, hobj₁⟩ := P.modSC_mono_sampleSet hφ (hseq.coversBounds c)
    (ioaGridSeq_subset_succ S₀ q c) hfeas_n
  have hq₁z : q₁.z = (q (c + 1)).z := congrArg (fun t ↦ t.2.2) horig₁
  have hz_eq : (q (c + 1)).z = (q c).z := by
    rw [← hq₁z]
    exact huniq q₁ hq₁ (hobj₁.trans hle)
  exact hnotopt (P.theorem_2_prev_optimal_of_same_z hφ hseq hz_eq)

/-- Strict lower-bound improvement under unique optimal `(x, y, z)`-projection of `Mod-S^c`. -/
theorem InverseSProblem.theorem_3_lower_bound_strict_of_unique_orig [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q) {c : ℕ}
    (hnotopt : ¬ P.IsOrigOptimal (q c).toOrig)
    (huniq : ∀ q' ∈ P.modSCFeasible (ioaGridSeq S₀ q c) P.bigM0 P.bigM1,
      P.modSCObj q' ≤ P.modSCObj (q c) → q'.toOrig = (q c).toOrig) :
    P.ioaLB q c < P.ioaLB q (c + 1) :=
  P.theorem_3_lower_bound_strict_of_unique_opt hφ hseq hnotopt fun q' hq' hle ↦
    congrArg (fun t ↦ t.2.2) (huniq q' hq' hle)

end IOAAlgorithm

/-! ### 7. Counterexample to strict lower-bound improvement without uniqueness -/

section StrictImprovementCounterexample

private def cePhi (z : ℝ) : ℝ := (z - 1) ^ 3 + 1

private lemma cePhi_cubic_diff {u v a b : ℝ} (hab : a + b = 1) :
    a * cePhi u + b * cePhi v - cePhi (a * u + b * v) =
      a * b * (u - v) ^ 2 * ((2 * a + b) * (u - 1) + (a + 2 * b) * (v - 1)) := by
  have h1 : a = a * (a + b) ^ 2 := by rw [hab]; ring
  have h2 : b = b * (a + b) ^ 2 := by rw [hab]; ring
  have hlin : a * u + b * v - 1 = a * (u - 1) + b * (v - 1) := by nlinarith
  dsimp [cePhi]; rw [hlin]
  calc a * ((u - 1) ^ 3 + 1) + b * ((v - 1) ^ 3 + 1) - ((a * (u - 1) + b * (v - 1)) ^ 3 + 1)
      = a * (a + b) ^ 2 * (u - 1) ^ 3 + b * (a + b) ^ 2 * (v - 1) ^ 3 -
          (a * (u - 1) + b * (v - 1)) ^ 3 := by rw [← h1, ← h2]; linarith
    _ = a * b * (u - v) ^ 2 * ((2 * a + b) * (u - 1) + (a + 2 * b) * (v - 1)) := by ring

private lemma isInverseSShaped_cePhi : IsInverseSShaped cePhi 0 1 2 0 0 := by
  have hderiv : HasDerivAt cePhi 0 1 := by
    have h := (((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 3).add_const 1
    have h0 : ((3 : ℕ) : ℝ) * (id (1 : ℝ) - 1) ^ (3 - 1) * 1 = 0 := by norm_num
    rw [h0] at h
    exact h
  refine ⟨le_rfl, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_,
    hderiv.hasDerivWithinAt, hderiv.hasDerivWithinAt, le_rfl, le_rfl⟩
  · refine ⟨convex_Icc 0 1, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hdiff := cePhi_cubic_diff (u := u) (v := v) hab
    have hpos : 0 < a * b * (u - v) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
    have hneg : (2 * a + b) * (u - 1) + (a + 2 * b) * (v - 1) < 0 := by
      rcases lt_or_eq_of_le hu.2 with hlt | heq
      · nlinarith [hv.2]
      · have hvlt : v < 1 := lt_of_le_of_ne hv.2 (fun h ↦ huv (heq.trans h.symm))
        nlinarith [heq]
    nlinarith [mul_neg_of_pos_of_neg hpos hneg]
  · refine ⟨convex_Icc 1 2, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hdiff := cePhi_cubic_diff (u := u) (v := v) hab
    have hpos : 0 < a * b * (u - v) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
    have hlin : 0 < (2 * a + b) * (u - 1) + (a + 2 * b) * (v - 1) := by
      rcases lt_or_eq_of_le hu.1 with hlt | heq
      · nlinarith [hv.1]
      · have hvgt : 1 < v := lt_of_le_of_ne hv.1 (fun h ↦ huv (heq.symm.trans h))
        nlinarith [heq]
    nlinarith [mul_pos hpos hlin]
  · exact (((continuous_id.sub continuous_const).pow 3).add continuous_const).continuousOn
  · intro u _ v _ huv
    have hdiff : cePhi v - cePhi u =
        (v - u) * ((v - 1 + (u - 1) / 2) ^ 2 + 3 / 4 * (u - 1) ^ 2) := by dsimp [cePhi]; ring
    nlinarith [sq_nonneg (v - 1 + (u - 1) / 2), sq_nonneg (u - 1)]
  · intro z hz
    have hfac : cePhi z = z * ((z - 3 / 2) ^ 2 + 3 / 4) := by dsimp [cePhi]; ring
    nlinarith [hz.1, sq_nonneg (z - 3 / 2)]
  · intro _; dsimp [cePhi]; norm_num

private noncomputable def ceProblem : InverseSProblem (Fin 1) (Fin 1) (Fin 1) (Fin 0) where
  f := fun p ↦ -(1 / 2 : ℝ) * p.1 0 0
  g := fun _ p ↦ p.1 0 0 - p.2.2 0
  φ := fun _ ↦ cePhi
  e := fun _ ↦ 0
  z₀ := fun _ ↦ 1
  K := fun _ ↦ 2
  dMinus := fun _ ↦ 0
  dPlus := fun _ ↦ 0

/-- Counterexample showing strict lower-bound improvement fails when `Mod-S^c` admits multiple
optimal solutions: on a genuine inverse S-shaped problem with linear objective and constraint,
there is an IOA sequence whose iterate `0` is strictly suboptimal (`origObj = 5/8 > 0`), yet
`ioaLB q 0 = ioaLB q 1 = 0`. -/
theorem theorem_3_strict_counterexample :
    ∃ (P : InverseSProblem (Fin 1) (Fin 1) (Fin 1) (Fin 0))
      (S₀ : Fin 1 → Finset ℝ) (q : ℕ → ModSCPoint (Fin 1) (Fin 1) (Fin 0)),
      ConvexOn ℝ Set.univ P.f ∧
      (∀ m, ConvexOn ℝ Set.univ (P.g m)) ∧
      (∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j)) ∧
      P.IsIOASequence S₀ q ∧
      ¬ P.IsOrigOptimal (q 0).toOrig ∧
      P.ioaLB q 0 = P.ioaLB q 1 := by
  classical
  let S₀ : Fin 1 → Finset ℝ := fun _ ↦ ({0, 2} : Finset ℝ)
  have hφ : ∀ j : Fin 1, IsInverseSShaped (ceProblem.φ j) (ceProblem.e j) (ceProblem.z₀ j)
      (ceProblem.K j) (ceProblem.dMinus j) (ceProblem.dPlus j) := fun _ ↦ isInverseSShaped_cePhi
  have hS₀ : ceProblem.CoversBounds S₀ := fun _ ↦ by
    refine ⟨by simp [S₀, ceProblem], by simp [S₀, ceProblem], fun r hr ↦ ?_⟩
    simp only [S₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl <;> simp [ceProblem]
  have hcap0 : ceProblem.phiCap 0 0 = 0 := by
    rw [ceProblem.phiCap_def]; dsimp only [ceProblem]
    rw [concaveExt_of_le _ _ _ (by norm_num : (0 : ℝ) ≤ 1)]; dsimp [cePhi]; norm_num
  have hcap2 : ceProblem.phiCap 0 2 = 1 := by
    rw [ceProblem.phiCap_def]; dsimp only [ceProblem]
    rw [concaveExt_of_ge _ _ _ (by norm_num : (1 : ℝ) ≤ 2)]; dsimp [cePhi]; norm_num
  have hinterp : ∀ z ∈ Set.Icc (0 : ℝ) 2,
      innerApproxVal (ceProblem.phiCap 0) (S₀ 0) z = z / 2 := fun z hz ↦ by
    have hgap : ∀ r ∈ S₀ 0, r ≤ (0 : ℝ) ∨ (2 : ℝ) ≤ r := fun r hr ↦ by
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> [exact Or.inl le_rfl; exact Or.inr le_rfl]
    rw [innerApproxVal_eq_linear_interp (phiCap_concaveOn ceProblem 0 (hφ 0)) (hS₀ 0).2.2
      (by simp [S₀]) (by simp [S₀]) (by norm_num) hgap hz, hcap0, hcap2]; ring
  have hlb0 : ∀ r ∈ ceProblem.modSCFeasible S₀ ceProblem.bigM0 ceProblem.bigM1,
      0 ≤ ceProblem.modSCObj r := fun r hr ↦ by
    have hmem := (ceProblem.mem_modSCFeasible_iff S₀ _ _).mp hr
    have hbin := ceProblem.mem_binaryFeasible_iff.mp hmem.1
    have horig := ceProblem.mem_origFeasible_iff.mp hbin.1
    simp only [ModSCPoint.toBinary_toOrig, ModSCPoint.toOrig_fst, ModSCPoint.toOrig_snd_snd,
      ModSCPoint.toBinary_z, ModSCPoint.toBinary_l₀, ModSCPoint.toBinary_l₁] at hbin horig
    have hx_le : r.x 0 0 ≤ r.z 0 := by
      have hg0 := horig.1 0; dsimp [ceProblem] at hg0; linarith
    have hzI : r.z 0 ∈ Set.Icc (0 : ℝ) 2 := horig.2 0
    have hepi := ceProblem.modSC_epigraph_lower_bounds hr 0
    have hobj : ceProblem.modSCObj r = -(1 / 2 : ℝ) * r.x 0 0 + r.w 0 + r.p 0 := by
      rw [ceProblem.modSCObj_def]; simp [ceProblem]
    rw [hobj]
    rcases (Optimization.isBinary_iff (r.l₀ 0)).mp (hbin.2.1 0).1 with hl0 | hl0 <;>
    rcases (Optimization.isBinary_iff (r.l₁ 0)).mp (hbin.2.1 0).2 with hl1 | hl1
    · have hz0 : r.z 0 ≤ 0 := by have hb := (hbin.2.2.2 0).2; dsimp [ceProblem] at hb; linarith
      linarith [((bigMProdFeasible_iff _ _ _ _).mp (hmem.2.1 0).1).1,
        ((bigMProdFeasible_iff _ _ _ _).mp (hmem.2.1 0).2).1]
    · have hz1 : 1 ≤ r.z 0 := by have hb := (hbin.2.2.2 0).1; dsimp [ceProblem] at hb; linarith
      have hcup : ceProblem.phiCup 0 (r.z 0) = (r.z 0 - 1) ^ 3 + 1 := by
        rw [ceProblem.phiCup_def]; dsimp only [ceProblem]
        rw [convexExt_of_ge _ _ _ hz1]; rfl
      have hp1 : (r.z 0 - 1) ^ 3 + 1 ≤ r.p 0 := by
        have h := hepi.2; rw [hl1, one_mul, hcup] at h; exact h
      linarith [((bigMProdFeasible_iff _ _ _ _).mp (hmem.2.1 0).1).1,
        pow_nonneg (show 0 ≤ r.z 0 - 1 by linarith) 3, hzI.2]
    · have hw1 : r.z 0 / 2 ≤ r.w 0 := by
        have h := hepi.1; rw [hl0, one_mul, hinterp (r.z 0) hzI] at h; exact h
      linarith [((bigMProdFeasible_iff _ _ _ _).mp (hmem.2.1 0).2).1]
    · linarith [hbin.2.2.1 0]
  let binHalf : BinaryPoint (Fin 1) (Fin 1) (Fin 0) :=
    ⟨Matrix.of fun _ _ ↦ (1 / 2 : ℝ), Fin.elim0, fun _ ↦ 1 / 2, fun _ ↦ 1, fun _ ↦ 0⟩
  have hbinHalf : binHalf ∈ ceProblem.binaryFeasible := by
    rw [ceProblem.mem_binaryFeasible_iff, ceProblem.mem_origFeasible_iff]
    refine ⟨⟨fun _ ↦ by simp [binHalf, ceProblem], fun _ ↦ by simp [binHalf, ceProblem]; norm_num⟩,
      fun _ ↦ ⟨Optimization.isBinary_one, Optimization.isBinary_zero⟩,
      fun _ ↦ by simp [binHalf], fun _ ↦ by simp [binHalf, ceProblem]; norm_num⟩
  obtain ⟨q₀, hq₀_feas, hq₀_bin, hq₀_w, hq₀_p⟩ :=
    ceProblem.exists_modSCFeasible_lift_of_binary hφ hS₀ hbinHalf
  have hq₀_obj : ceProblem.modSCObj q₀ = 0 := by
    have hx : q₀.x = binHalf.x := congrArg BinaryPoint.x hq₀_bin
    rw [ceProblem.modSCObj_def, hx]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hq₀_w 0, hq₀_p 0,
      binHalf, one_mul, zero_mul, add_zero]
    rw [hinterp (1 / 2) (by norm_num)]
    change -(1 / 2 : ℝ) * (1 / 2) + (1 / 2) / 2 = 0; norm_num
  let S₁ : Fin 1 → Finset ℝ := fun _ ↦ ({0, 1 / 2, 2} : Finset ℝ)
  have hS₁ : ceProblem.CoversBounds S₁ := fun _ ↦ by
    refine ⟨by simp [S₁, ceProblem], by simp [S₁, ceProblem], fun r hr ↦ ?_⟩
    simp only [S₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl <;> simp only [ceProblem, Set.mem_Icc] <;> norm_num
  let binZero : BinaryPoint (Fin 1) (Fin 1) (Fin 0) :=
    ⟨Matrix.of fun _ _ ↦ (0 : ℝ), Fin.elim0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0⟩
  have hbinZero : binZero ∈ ceProblem.binaryFeasible := by
    rw [ceProblem.mem_binaryFeasible_iff, ceProblem.mem_origFeasible_iff]
    refine ⟨⟨fun _ ↦ by simp [binZero, ceProblem], fun _ ↦ by simp [binZero, ceProblem]⟩,
      fun _ ↦ ⟨Optimization.isBinary_one, Optimization.isBinary_zero⟩,
      fun _ ↦ by simp [binZero], fun _ ↦ by simp [binZero, ceProblem]⟩
  obtain ⟨q₁, hq₁_feas, hq₁_bin, hq₁_w, hq₁_p⟩ :=
    ceProblem.exists_modSCFeasible_lift_of_binary hφ hS₁ hbinZero
  have hq₁_obj : ceProblem.modSCObj q₁ = 0 := by
    have hx : q₁.x = binZero.x := congrArg BinaryPoint.x hq₁_bin
    rw [ceProblem.modSCObj_def, hx]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hq₁_w 0, hq₁_p 0,
      binZero, one_mul, zero_mul, add_zero]
    rw [innerApproxVal_eq_of_mem (phiCap_concaveOn ceProblem 0 (hφ 0)) (hS₁ 0).2.2 (by simp [S₁]),
      hcap0]
    change -(1 / 2 : ℝ) * 0 + 0 = 0; norm_num
  let q : ℕ → ModSCPoint (Fin 1) (Fin 1) (Fin 0) := fun c ↦ if c = 0 then q₀ else q₁
  have hq0_z : q₀.z 0 = 1 / 2 := congrArg (fun t : BinaryPoint _ _ _ ↦ t.z 0) hq₀_bin
  have hq1_z : q₁.z 0 = 0 := congrArg (fun t : BinaryPoint _ _ _ ↦ t.z 0) hq₁_bin
  have hgrid : ∀ c, ioaGridSeq S₀ q (c + 1) = S₁ := by
    intro c; induction c with
    | zero =>
      funext j; obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [ioaGridSeq_succ_eq_insert, ioaGridSeq_zero]
      ext r; simp only [q, ↓reduceIte, hq0_z, S₀, S₁, Finset.mem_insert, Finset.mem_singleton]
      tauto
    | succ c ih =>
      funext j; obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [ioaGridSeq_succ_eq_insert, ih]
      ext r
      simp only [q, Nat.succ_ne_zero, ↓reduceIte, hq1_z, S₁, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
  refine ⟨ceProblem, S₀, q, ?_, ?_, hφ, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun p₁ _ p₂ _ a b _ _ _ ↦ ?_⟩
    simp only [ceProblem, smul_eq_mul, Prod.fst_add, Prod.smul_fst, Matrix.add_apply,
      Matrix.smul_apply]; linarith
  · intro _; refine ⟨convex_univ, fun p₁ _ p₂ _ a b _ _ _ ↦ ?_⟩
    simp only [ceProblem, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply]; linarith
  · refine ⟨hS₀, fun c ↦ ?_⟩
    cases c with
    | zero =>
      rw [ceProblem.isModSCOptimal_iff, ioaGridSeq_zero]
      refine ⟨hq₀_feas, fun r hr ↦ ?_⟩
      change ceProblem.modSCObj q₀ ≤ ceProblem.modSCObj r
      rw [hq₀_obj]; exact hlb0 r hr
    | succ c =>
      rw [ceProblem.isModSCOptimal_iff, hgrid c]
      refine ⟨hq₁_feas, fun r hr ↦ ?_⟩
      have hsub : ∀ j, S₀ j ⊆ S₁ j := fun j x hx ↦ by
        simp only [S₀, S₁, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      obtain ⟨r₀, hr₀, _, hrobj⟩ := ceProblem.modSC_mono_sampleSet hφ hS₀ hsub hr
      change ceProblem.modSCObj q₁ ≤ ceProblem.modSCObj r
      rw [hq₁_obj]; exact (hlb0 r₀ hr₀).trans hrobj
  · intro hopt
    have horig0 : binZero.toOrig ∈ ceProblem.origFeasible :=
      (ceProblem.mem_binaryFeasible_iff.mp hbinZero).1
    have hle := ((ceProblem.isOrigOptimal_iff _).mp hopt).2 binZero.toOrig horig0
    have hq0_orig : (q 0).toOrig = binHalf.toOrig := by
      simp only [q, ↓reduceIte, ← ModSCPoint.toBinary_toOrig, hq₀_bin]
    rw [hq0_orig, ceProblem.origObj_def, ceProblem.origObj_def] at hle
    simp only [binHalf, binZero, ceProblem, cePhi, BinaryPoint.toOrig_fst,
      BinaryPoint.toOrig_snd_snd, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at hle
    norm_num at hle
  · simp [ceProblem.ioaLB_def, q, hq₀_obj, hq₁_obj]

end StrictImprovementCounterexample

end Papers.arxiv_2307_13781

end
