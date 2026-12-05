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
public import Papers.arxiv_2307_13781.InverseSShaped

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary-Indicator and Big-$M$ Reformulations of Inverse S-Shaped Optimization

Formalizes the two-stage mixed-integer reformulation from Section 2 and Appendix A (Theorem 1) of
Arka Das, Ankur Sinha, and Sachin Jayaswal, *An Exact Algorithm for Optimization Problems with
Inverse S-shaped Function* (`arXiv:2307.13781`), under standard Lean axioms:

1. **Binary-indicator reformulation (`eq:origObj2`–`eq:origConst8`)**: introduces binary region
   indicators `l₀, l₁ ∈ {0, 1}` with `l₀ + l₁ ≤ 1` and `z₀ · l₁ ≤ z ≤ K · l₁ + z₀ · l₀` so that
   `l₀ · φ^∩(z) + l₁ · φ^∪(z) = φ(z)` pointwise on feasible points, giving an exact correspondence
   of feasible lifts, objective values, and global optima with the base problem
   (`eq:origObj`–`eq:origConst5`).
2. **Scalar Big-$M$ linearization and Theorem 1 (`th:bigM`)**: defines `BigMProdFeasible M l v w`
   capturing `0 ≤ w`, `w ≤ M · l`, and `M · l + v - M ≤ w`, establishes exact lower-bound and
   attainment properties for binary `l`, and proves that `M_j^0 = φ_j^∩(K_j)` and
   `M_j^1 = φ_j^∪(K_j)` are acceptable and sharp (no strictly smaller constant remains feasible
   across `[e_j, K_j]`).
3. **Full Big-$M$ mixed-integer formulation (`eq:origObj3`–`eq:origConst12`)**: defines
   `BigMPoint`, `InverseSProblem.bigMFeasible`, `InverseSProblem.bigMObj`, and
   `InverseSProblem.IsBigMOptimal`, proving exact equivalence of global optima with both the
   binary-indicator formulation and the original non-convex model.

## Main declarations

- **Binary reformulation**: `BinaryPoint`, `InverseSProblem.binaryFeasible`,
  `InverseSProblem.binaryObj`, `InverseSProblem.IsBinaryOptimal`,
  `InverseSProblem.binary_term_eq_phi`, `InverseSProblem.binaryObj_eq_origObj`,
  `InverseSProblem.exists_binaryFeasible_lift`, `InverseSProblem.isBinaryOptimal_iff_origOptimal`,
  `InverseSProblem.isOrigOptimal_iff_exists_binaryOptimal`.
- **Scalar Big-$M$ & Theorem 1**: `BigMProdFeasible`, `bigMProdFeasible_zero_iff`,
  `bigMProdFeasible_one_iff`, `bigMProdFeasible_ge_mul`, `bigMProdFeasible_mul_self`,
  `not_bigMProdFeasible_zero_of_lt`, `not_bigMProdFeasible_one_of_lt`,
  `InverseSProblem.theorem_1_bigM0_acceptable`, `InverseSProblem.theorem_1_bigM1_acceptable`,
  `InverseSProblem.theorem_1_bigM0_tight`, `InverseSProblem.theorem_1_bigM1_tight`.
- **Full Big-$M$ reformulation**: `BigMPoint`, `InverseSProblem.bigMFeasible`,
  `InverseSProblem.bigMObj`, `InverseSProblem.IsBigMOptimal`,
  `InverseSProblem.binaryObj_le_bigMObj`, `InverseSProblem.origObj_le_bigMObj`,
  `InverseSProblem.exists_bigMFeasible_lift`, `InverseSProblem.isBigMOptimal_iff_isOrigOptimal`,
  `InverseSProblem.isOrigOptimal_of_isBigMOptimal`,
  `InverseSProblem.isOrigOptimal_iff_exists_bigMOptimal`, `InverseSProblem.isBigMOptimal_eq_mul`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.13781`):
- `\label{eq:origObj2}`–`\label{eq:origConst8}` (Section 2): `BinaryPoint`, `binaryFeasible`,
  `binaryObj`, `IsBinaryOptimal`, and exact equivalence with `origFeasible`/`origObj`.
- `\label{eq:origObj3}`–`\label{eq:origConst12}` (Section 2): `BigMPoint`, `BigMProdFeasible`,
  `bigMFeasible`, `bigMObj`, `IsBigMOptimal`, and exact equivalence with the base problem.
- `\label{th:bigM}` (Appendix A, Theorem 1): `theorem_1_bigM0_acceptable`,
  `theorem_1_bigM1_acceptable`, `theorem_1_bigM0_tight`, `theorem_1_bigM1_tight`.
-/

public section

namespace Papers.arxiv_2307_13781

/-! ### 1. Binary-indicator reformulation -/

section BinaryReformulation

/-- Decision point `(x, y, z, l₀, l₁)` of the binary-indicator reformulation, augmenting the
continuous matrix `x`, integer vector `y`, and flow vector `z` with binary region indicators `l₀`
(concave side) and `l₁` (convex side). -/
@[ext]
structure BinaryPoint (ιI ιJ ιN : Type*) where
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

variable {ιI ιJ ιM ιN : Type*}

/-- Projection of a binary-indicator decision point onto the original variables `(x, y, z)`. -/
def BinaryPoint.toOrig (p : BinaryPoint ιI ιJ ιN) :
    Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ) :=
  (p.x, p.y, p.z)

lemma BinaryPoint.toOrig_def (p : BinaryPoint ιI ιJ ιN) :
    p.toOrig = (p.x, p.y, p.z) := by rfl

@[simp]
lemma BinaryPoint.toOrig_fst (p : BinaryPoint ιI ιJ ιN) : p.toOrig.1 = p.x := by rfl

@[simp]
lemma BinaryPoint.toOrig_snd_fst (p : BinaryPoint ιI ιJ ιN) : p.toOrig.2.1 = p.y := by rfl

@[simp]
lemma BinaryPoint.toOrig_snd_snd (p : BinaryPoint ιI ιJ ιN) : p.toOrig.2.2 = p.z := by rfl

/-- Feasible set of the binary-indicator reformulation: the original constraints together with
binary region indicators `l₀, l₁ ∈ {0, 1}`, mutual exclusion `l₀ + l₁ ≤ 1`, and the region
linking bounds `z₀ · l₁ ≤ z ≤ K · l₁ + z₀ · l₀`. -/
def InverseSProblem.binaryFeasible (P : InverseSProblem ιI ιJ ιM ιN) :
    Set (BinaryPoint ιI ιJ ιN) :=
  {p | p.toOrig ∈ P.origFeasible ∧
    (∀ j, Optimization.IsBinary (p.l₀ j) ∧ Optimization.IsBinary (p.l₁ j)) ∧
    (∀ j, p.l₀ j + p.l₁ j ≤ 1) ∧
    (∀ j, P.z₀ j * p.l₁ j ≤ p.z j ∧ p.z j ≤ P.K j * p.l₁ j + P.z₀ j * p.l₀ j)}

lemma InverseSProblem.binaryFeasible_def (P : InverseSProblem ιI ιJ ιM ιN) :
    P.binaryFeasible =
      {p | p.toOrig ∈ P.origFeasible ∧
        (∀ j, Optimization.IsBinary (p.l₀ j) ∧ Optimization.IsBinary (p.l₁ j)) ∧
        (∀ j, p.l₀ j + p.l₁ j ≤ 1) ∧
        (∀ j, P.z₀ j * p.l₁ j ≤ p.z j ∧ p.z j ≤ P.K j * p.l₁ j + P.z₀ j * p.l₀ j)} := by rfl

@[simp]
lemma InverseSProblem.mem_binaryFeasible_iff (P : InverseSProblem ιI ιJ ιM ιN)
    {p : BinaryPoint ιI ιJ ιN} :
    p ∈ P.binaryFeasible ↔
      p.toOrig ∈ P.origFeasible ∧
      (∀ j, Optimization.IsBinary (p.l₀ j) ∧ Optimization.IsBinary (p.l₁ j)) ∧
      (∀ j, p.l₀ j + p.l₁ j ≤ 1) ∧
      (∀ j, P.z₀ j * p.l₁ j ≤ p.z j ∧ p.z j ≤ P.K j * p.l₁ j + P.z₀ j * p.l₀ j) := by rfl

/-- Objective function of the binary-indicator reformulation:
`f(x, y) + ∑_j l_{j0} · φ_j^∩(z_j) + ∑_j l_{j1} · φ_j^∪(z_j)`. -/
noncomputable def InverseSProblem.binaryObj [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (p : BinaryPoint ιI ιJ ιN) : ℝ :=
  P.f (p.x, intVecCast p.y) +
    ∑ j : ιJ, p.l₀ j * P.phiCap j (p.z j) +
    ∑ j : ιJ, p.l₁ j * P.phiCup j (p.z j)

lemma InverseSProblem.binaryObj_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (p : BinaryPoint ιI ιJ ιN) :
    P.binaryObj p =
      P.f (p.x, intVecCast p.y) +
        ∑ j : ιJ, p.l₀ j * P.phiCap j (p.z j) +
        ∑ j : ιJ, p.l₁ j * P.phiCup j (p.z j) := by rfl

/-- Global optimality for the binary-indicator reformulation. -/
def InverseSProblem.IsBinaryOptimal [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (p : BinaryPoint ιI ιJ ιN) : Prop :=
  p ∈ P.binaryFeasible ∧ IsMinOn P.binaryObj P.binaryFeasible p

lemma InverseSProblem.isBinaryOptimal_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (p : BinaryPoint ιI ιJ ιN) :
    P.IsBinaryOptimal p = (p ∈ P.binaryFeasible ∧ IsMinOn P.binaryObj P.binaryFeasible p) := by
  rfl

@[simp]
lemma InverseSProblem.isBinaryOptimal_iff [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (p : BinaryPoint ιI ιJ ιN) :
    P.IsBinaryOptimal p ↔
      p ∈ P.binaryFeasible ∧ ∀ q ∈ P.binaryFeasible, P.binaryObj p ≤ P.binaryObj q := by rfl

/-- Pointwise exactness of the binary-indicator decomposition: on any `z ∈ [e_j, K_j]` with
indicator-feasible binary `l₀, l₁`, `l₀ · φ_j^∩(z) + l₁ · φ_j^∪(z) = φ_j(z)`. -/
theorem InverseSProblem.binary_term_eq_phi (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {z l₀ l₁ : ℝ} (hz : z ∈ Set.Icc (P.e j) (P.K j))
    (hl₀ : Optimization.IsBinary l₀) (hl₁ : Optimization.IsBinary l₁)
    (hsum : l₀ + l₁ ≤ 1)
    (hbounds : P.z₀ j * l₁ ≤ z ∧ z ≤ P.K j * l₁ + P.z₀ j * l₀) :
    l₀ * P.phiCap j z + l₁ * P.phiCup j z = P.φ j z := by
  rcases (Optimization.isBinary_iff l₀).mp hl₀ with rfl | rfl <;>
  rcases (Optimization.isBinary_iff l₁).mp hl₁ with rfl | rfl
  · have hz0 : z = 0 := le_antisymm (by linarith [hbounds.2]) (hφ.e_nonneg.trans hz.1)
    have he0 : P.e j = 0 := le_antisymm (by linarith [hz.1, hz0]) hφ.e_nonneg
    rw [hz0, hφ.zero_of_e_eq_zero he0]
    ring
  · have hzge : P.z₀ j ≤ z := by linarith [hbounds.1]
    rw [P.phiCup_def, convexExt_of_ge (P.φ j) (P.z₀ j) (P.dPlus j) hzge]
    ring
  · have hzle : z ≤ P.z₀ j := by linarith [hbounds.2]
    rw [P.phiCap_def, concaveExt_of_le (P.φ j) (P.z₀ j) (P.dMinus j) hzle]
    ring
  · linarith

/-- On every feasible point of the binary-indicator reformulation, the reformulated objective
agrees identically with the original objective at the projected point `(x, y, z)`. -/
theorem InverseSProblem.binaryObj_eq_origObj [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {p : BinaryPoint ιI ιJ ιN} (hp : p ∈ P.binaryFeasible) :
    P.binaryObj p = P.origObj p.toOrig := by
  rw [P.binaryObj_def, P.origObj_def, BinaryPoint.toOrig_fst, BinaryPoint.toOrig_snd_fst,
    BinaryPoint.toOrig_snd_snd, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmem := (P.mem_binaryFeasible_iff.mp hp)
  have horig := (P.mem_origFeasible_iff.mp hmem.1)
  exact P.binary_term_eq_phi j (hφ j) (horig.2 j)
    (hmem.2.1 j).1 (hmem.2.1 j).2 (hmem.2.2.1 j) (hmem.2.2.2 j)

/-- Every feasible point of the original problem lifts to a feasible point of the binary-indicator
reformulation with identical `(x, y, z)` projection and identical objective value. -/
theorem InverseSProblem.exists_binaryFeasible_lift [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {q : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)} (hq : q ∈ P.origFeasible) :
    ∃ p ∈ P.binaryFeasible, p.toOrig = q ∧ P.binaryObj p = P.origObj q := by
  classical
  let l₀ : ιJ → ℝ := fun j ↦ if q.2.2 j ≤ P.z₀ j then 1 else 0
  let l₁ : ιJ → ℝ := fun j ↦ if q.2.2 j ≤ P.z₀ j then 0 else 1
  let p : BinaryPoint ιI ιJ ιN := ⟨q.1, q.2.1, q.2.2, l₀, l₁⟩
  have hp_orig : p.toOrig = q := by
    rw [BinaryPoint.toOrig_def]
  have hp_feas : p ∈ P.binaryFeasible := by
    rw [P.mem_binaryFeasible_iff]
    refine ⟨by rwa [hp_orig], fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · constructor
      · exact Optimization.isBinary_ite _
      · by_cases h : q.2.2 j ≤ P.z₀ j <;> simp [p, l₁, h]
    · by_cases h : q.2.2 j ≤ P.z₀ j <;> simp [p, l₀, l₁, h]
    · have hz := (P.mem_origFeasible_iff.mp hq).2 j
      by_cases h : q.2.2 j ≤ P.z₀ j
      · simp only [p, l₀, l₁, h, ↓reduceIte, mul_zero, mul_one, zero_add]
        exact ⟨(hφ j).e_nonneg.trans hz.1, trivial⟩
      · simp only [p, l₀, l₁, h, ↓reduceIte, mul_one, mul_zero, add_zero]
        exact ⟨le_of_not_ge h, hz.2⟩
  refine ⟨p, hp_feas, hp_orig, ?_⟩
  rw [P.binaryObj_eq_origObj hφ hp_feas, hp_orig]

/-- The feasible objective image of the binary-indicator reformulation equals that of the original
problem. -/
theorem InverseSProblem.binaryObj_image_eq_origObj_image [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j)) :
    P.binaryObj '' P.binaryFeasible = P.origObj '' P.origFeasible := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.toOrig, (P.mem_binaryFeasible_iff.mp hp).1, (P.binaryObj_eq_origObj hφ hp).symm⟩
  · rintro ⟨q, hq, rfl⟩
    rcases P.exists_binaryFeasible_lift hφ hq with ⟨p, hp, _, hobj⟩
    exact ⟨p, hp, hobj⟩

/-- A point is optimal for the binary-indicator reformulation if and only if it is binary-feasible
and its `(x, y, z)` projection is optimal for the original problem. -/
theorem InverseSProblem.isBinaryOptimal_iff_origOptimal [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (p : BinaryPoint ιI ιJ ιN) :
    P.IsBinaryOptimal p ↔ p ∈ P.binaryFeasible ∧ P.IsOrigOptimal p.toOrig := by
  rw [P.isBinaryOptimal_iff, P.isOrigOptimal_iff]
  constructor
  · rintro ⟨hp, hmin⟩
    refine ⟨hp, (P.mem_binaryFeasible_iff.mp hp).1, fun q hq ↦ ?_⟩
    rcases P.exists_binaryFeasible_lift hφ hq with ⟨p', hp', _, hobj'⟩
    calc P.origObj p.toOrig = P.binaryObj p := (P.binaryObj_eq_origObj hφ hp).symm
      _ ≤ P.binaryObj p' := hmin p' hp'
      _ = P.origObj q := hobj'
  · rintro ⟨hp, _, hmin⟩
    refine ⟨hp, fun p' hp' ↦ ?_⟩
    rw [P.binaryObj_eq_origObj hφ hp, P.binaryObj_eq_origObj hφ hp']
    exact hmin p'.toOrig (P.mem_binaryFeasible_iff.mp hp').1

/-- Exact correspondence of global optima between the original problem and the binary-indicator
reformulation. -/
theorem InverseSProblem.isOrigOptimal_iff_exists_binaryOptimal [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (q : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)) :
    P.IsOrigOptimal q ↔ ∃ p : BinaryPoint ιI ιJ ιN, P.IsBinaryOptimal p ∧ p.toOrig = q := by
  constructor
  · intro hq
    rcases P.exists_binaryFeasible_lift hφ (P.isOrigOptimal_iff q |>.mp hq).1 with
      ⟨p, hp, hproj, _⟩
    refine ⟨p, ?_, hproj⟩
    rw [P.isBinaryOptimal_iff_origOptimal hφ p]
    exact ⟨hp, hproj.symm ▸ hq⟩
  · rintro ⟨p, hp, rfl⟩
    exact ((P.isBinaryOptimal_iff_origOptimal hφ p).mp hp).2

end BinaryReformulation

/-! ### 2. Scalar Big-$M$ linearization and tight Big-$M$ constants -/

section ScalarBigM

/-- Scalar Big-$M$ linearization constraints linking a nonnegative epigraph variable `w` to the
product `l · v` of a binary variable `l` and value `v` using upper bound constant `M`:
`0 ≤ w`, `w ≤ M · l`, and `M · l + v - M ≤ w`. -/
def BigMProdFeasible (M l v w : ℝ) : Prop :=
  0 ≤ w ∧ w ≤ M * l ∧ M * l + v - M ≤ w

lemma bigMProdFeasible_def (M l v w : ℝ) :
    BigMProdFeasible M l v w = (0 ≤ w ∧ w ≤ M * l ∧ M * l + v - M ≤ w) := by rfl

@[simp]
lemma bigMProdFeasible_iff (M l v w : ℝ) :
    BigMProdFeasible M l v w ↔ 0 ≤ w ∧ w ≤ M * l ∧ M * l + v - M ≤ w := by rfl

/-- Monotonicity of scalar Big-$M$ feasibility in the constant `M` for binary `l`. -/
theorem BigMProdFeasible.mono_const {M M' l v w : ℝ} (hl : Optimization.IsBinary l)
    (hMM' : M ≤ M') (h : BigMProdFeasible M l v w) : BigMProdFeasible M' l v w := by
  rcases (Optimization.isBinary_iff l).mp hl with rfl | rfl
  · rw [bigMProdFeasible_iff] at h ⊢
    exact ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
  · rw [bigMProdFeasible_iff] at h ⊢
    exact ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩

/-- When `l = 0` and `v ≤ M`, the Big-$M$ linearization forces `w = 0`. -/
theorem bigMProdFeasible_zero_iff {M v w : ℝ} (hv : v ≤ M) :
    BigMProdFeasible M 0 v w ↔ w = 0 := by
  rw [bigMProdFeasible_iff]
  constructor
  · rintro ⟨h0, h1, _⟩
    linarith
  · rintro rfl
    exact ⟨le_rfl, by simp, by linarith⟩

/-- When `l = 1` and `0 ≤ v`, the Big-$M$ linearization is equivalent to `v ≤ w ≤ M`. -/
theorem bigMProdFeasible_one_iff {M v w : ℝ} (hv : 0 ≤ v) :
    BigMProdFeasible M 1 v w ↔ v ≤ w ∧ w ≤ M := by
  rw [bigMProdFeasible_iff]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Every feasible scalar Big-$M$ variable `w` dominates the bilinear product `l · v`. -/
theorem bigMProdFeasible_ge_mul {M l v w : ℝ} (hl : Optimization.IsBinary l)
    (h : BigMProdFeasible M l v w) : l * v ≤ w := by
  rw [bigMProdFeasible_iff] at h
  rcases (Optimization.isBinary_iff l).mp hl with rfl | rfl
  · simpa using h.1
  · linarith [h.2.2]

/-- The exact bilinear product `l · v` is Big-$M$ feasible whenever `v ≤ M` and `l = 1 → 0 ≤ v`. -/
theorem bigMProdFeasible_mul_self {M l v : ℝ} (hl : Optimization.IsBinary l)
    (hvM : v ≤ M) (hv0 : l = 1 → 0 ≤ v) : BigMProdFeasible M l v (l * v) := by
  rcases (Optimization.isBinary_iff l).mp hl with rfl | rfl
  · rw [zero_mul, bigMProdFeasible_zero_iff hvM]
  · rw [one_mul, bigMProdFeasible_one_iff (hv0 rfl)]
    exact ⟨le_rfl, hvM⟩

/-- Sharpness at `l = 0`: if `M < v`, no real `w` satisfies the Big-$M$ linearization. -/
theorem not_bigMProdFeasible_zero_of_lt {M v : ℝ} (hM : M < v) :
    ¬ ∃ w, BigMProdFeasible M 0 v w := by
  rintro ⟨w, _, h1, h2⟩
  linarith

/-- Sharpness at `l = 1`: if `M < v`, no real `w` satisfies the Big-$M$ linearization. -/
theorem not_bigMProdFeasible_one_of_lt {M v : ℝ} (hM : M < v) :
    ¬ ∃ w, BigMProdFeasible M 1 v w := by
  rintro ⟨w, _, h1, h2⟩
  linarith

/-- Sharpness for any binary `l`: if `M < v`, no real `w` satisfies the Big-$M$ linearization. -/
theorem not_bigMProdFeasible_of_lt {M l v : ℝ} (hl : Optimization.IsBinary l) (hM : M < v) :
    ¬ ∃ w, BigMProdFeasible M l v w := by
  rcases (Optimization.isBinary_iff l).mp hl with rfl | rfl
  · exact not_bigMProdFeasible_zero_of_lt hM
  · exact not_bigMProdFeasible_one_of_lt hM

variable {ιI ιJ ιM ιN : Type*}

/-- Upper bound `φ_j^∩(z) ≤ M_j^0` on `[e_j, K_j]`. -/
theorem InverseSProblem.phiCap_le_bigM0 (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {z : ℝ} (hz : z ∈ Set.Icc (P.e j) (P.K j)) :
    P.phiCap j z ≤ P.bigM0 j := by
  rw [P.bigM0_def, P.phiCap_def, P.phiCap_def]
  exact hφ.concaveExt_le_right hz

/-- Upper bound `φ_j^∪(z) ≤ M_j^1` on `[e_j, K_j]`. -/
theorem InverseSProblem.phiCup_le_bigM1 (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {z : ℝ} (hz : z ∈ Set.Icc (P.e j) (P.K j)) :
    P.phiCup j z ≤ P.bigM1 j := by
  rw [P.bigM1_def, P.phiCup_def, P.phiCup_def]
  exact hφ.convexExt_le_right hz

/-- `M_j^0 = φ_j^∩(K_j)` is the greatest value of `φ_j^∩` on `[e_j, K_j]`. -/
theorem InverseSProblem.isGreatest_phiCap_bigM0 (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j)) :
    IsGreatest (P.phiCap j '' Set.Icc (P.e j) (P.K j)) (P.bigM0 j) := by
  refine ⟨⟨P.K j, ⟨hφ.e_le_K, le_rfl⟩, (P.bigM0_def j).symm⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact P.phiCap_le_bigM0 j hφ hz

/-- `M_j^1 = φ_j^∪(K_j)` is the greatest value of `φ_j^∪` on `[e_j, K_j]`. -/
theorem InverseSProblem.isGreatest_phiCup_bigM1 (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j)) :
    IsGreatest (P.phiCup j '' Set.Icc (P.e j) (P.K j)) (P.bigM1 j) := by
  refine ⟨⟨P.K j, ⟨hφ.e_le_K, le_rfl⟩, (P.bigM1_def j).symm⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact P.phiCup_le_bigM1 j hφ hz

/-- Acceptability of `M_j^0 = φ_j^∩(K_j)`: it attains the maximum of `φ_j^∩` over `[e_j, K_j]`,
admits the exact bilinear product `l₀ · φ_j^∩(z)` for every binary `l₀` and `z ∈ [e_j, K_j]`,
and enforces `l₀ · φ_j^∩(z) ≤ w` for every feasible `w`. -/
theorem InverseSProblem.theorem_1_bigM0_acceptable (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j)) :
    (∀ z ∈ Set.Icc (P.e j) (P.K j), P.phiCap j z ≤ P.bigM0 j) ∧
    IsGreatest (P.phiCap j '' Set.Icc (P.e j) (P.K j)) (P.bigM0 j) ∧
    (∀ l₀ z, Optimization.IsBinary l₀ → z ∈ Set.Icc (P.e j) (P.K j) →
      BigMProdFeasible (P.bigM0 j) l₀ (P.phiCap j z) (l₀ * P.phiCap j z)) ∧
    (∀ l₀ z w, Optimization.IsBinary l₀ →
      BigMProdFeasible (P.bigM0 j) l₀ (P.phiCap j z) w →
      l₀ * P.phiCap j z ≤ w) := by
  refine ⟨fun _ hz ↦ P.phiCap_le_bigM0 j hφ hz, P.isGreatest_phiCap_bigM0 j hφ, ?_, ?_⟩
  · intro l₀ z hl₀ hz
    exact bigMProdFeasible_mul_self hl₀ (P.phiCap_le_bigM0 j hφ hz)
      (fun _ ↦ by rw [P.phiCap_def]; exact hφ.concaveExt_nonneg hz)
  · intro l₀ z w hl₀ hfeas
    exact bigMProdFeasible_ge_mul hl₀ hfeas

/-- Acceptability of `M_j^1 = φ_j^∪(K_j)`: it attains the maximum of `φ_j^∪` over `[e_j, K_j]`,
admits the exact bilinear product `l₁ · φ_j^∪(z)` for every binary `l₁` and `z ∈ [e_j, K_j]`
satisfying `l₁ = 1 → z_j^0 ≤ z`, and enforces `l₁ · φ_j^∪(z) ≤ p` for every feasible `p`. -/
theorem InverseSProblem.theorem_1_bigM1_acceptable (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j)) :
    (∀ z ∈ Set.Icc (P.e j) (P.K j), P.phiCup j z ≤ P.bigM1 j) ∧
    IsGreatest (P.phiCup j '' Set.Icc (P.e j) (P.K j)) (P.bigM1 j) ∧
    (∀ l₁ z, Optimization.IsBinary l₁ → z ∈ Set.Icc (P.e j) (P.K j) →
      (l₁ = 1 → P.z₀ j ≤ z) →
      BigMProdFeasible (P.bigM1 j) l₁ (P.phiCup j z) (l₁ * P.phiCup j z)) ∧
    (∀ l₁ z w, Optimization.IsBinary l₁ →
      BigMProdFeasible (P.bigM1 j) l₁ (P.phiCup j z) w →
      l₁ * P.phiCup j z ≤ w) := by
  refine ⟨fun _ hz ↦ P.phiCup_le_bigM1 j hφ hz, P.isGreatest_phiCup_bigM1 j hφ, ?_, ?_⟩
  · intro l₁ z hl₁ hz hz₀
    refine bigMProdFeasible_mul_self hl₁ (P.phiCup_le_bigM1 j hφ hz) (fun h1 ↦ ?_)
    rw [P.phiCup_def]
    exact hφ.convexExt_nonneg_of_ge ⟨hz₀ h1, hz.2⟩
  · intro l₁ z w hl₁ hfeas
    exact bigMProdFeasible_ge_mul hl₁ hfeas

/-- Tightness of `M_j^0 = φ_j^∩(K_j)`: for any `M < M_j^0`, the upper endpoint `z = K_j` (which
lies in `[z_j^0, K_j] ⊆ [e_j, K_j]`, hence is indicator-feasible with `l₀ = 0, l₁ = 1`) admits no
feasible linearization value `w` for any binary `l₀`. -/
theorem InverseSProblem.theorem_1_bigM0_tight (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {M : ℝ} (hM : M < P.bigM0 j) :
    ∃ z ∈ Set.Icc (P.e j) (P.K j),
      P.z₀ j ≤ z ∧
      ∀ l₀, Optimization.IsBinary l₀ → ¬ ∃ w, BigMProdFeasible M l₀ (P.phiCap j z) w := by
  refine ⟨P.K j, ⟨hφ.e_le_K, le_rfl⟩, hφ.z₀_le_K, fun l₀ hl₀ ↦ ?_⟩
  rw [← P.bigM0_def j]
  exact not_bigMProdFeasible_of_lt hl₀ hM

/-- Tightness of `M_j^1 = φ_j^∪(K_j)`: for any `M < M_j^1`, the upper endpoint `z = K_j` (which
lies in `[z_j^0, K_j] ⊆ [e_j, K_j]`, hence is indicator-feasible with `l₀ = 0, l₁ = 1`) admits no
feasible linearization value `p` for any binary `l₁`. -/
theorem InverseSProblem.theorem_1_bigM1_tight (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {M : ℝ} (hM : M < P.bigM1 j) :
    ∃ z ∈ Set.Icc (P.e j) (P.K j),
      P.z₀ j ≤ z ∧
      ∀ l₁, Optimization.IsBinary l₁ → ¬ ∃ p, BigMProdFeasible M l₁ (P.phiCup j z) p := by
  refine ⟨P.K j, ⟨hφ.e_le_K, le_rfl⟩, hφ.z₀_le_K, fun l₁ hl₁ ↦ ?_⟩
  rw [← P.bigM1_def j]
  exact not_bigMProdFeasible_of_lt hl₁ hM

end ScalarBigM

/-! ### 3. Full Big-$M$ mixed-integer reformulation -/

section FullBigM

/-- Decision point `(x, y, z, l₀, l₁, w, p)` of the Big-$M$ linearized formulation, augmenting
`(x, y, z, l₀, l₁)` with nonnegative epigraph variables `w` (for `l₀ · φ^∩(z)`) and `p`
(for `l₁ · φ^∪(z)`). -/
@[ext]
structure BigMPoint (ιI ιJ ιN : Type*) where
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
  /-- Big-$M$ linearization variable `w` for `l₀ · φ^∩(z)`. -/
  w : ιJ → ℝ
  /-- Big-$M$ linearization variable `p` for `l₁ · φ^∪(z)`. -/
  p : ιJ → ℝ

variable {ιI ιJ ιM ιN : Type*}

/-- Projection of a Big-$M$ decision point onto its underlying binary-indicator point. -/
def BigMPoint.toBinary (q : BigMPoint ιI ιJ ιN) : BinaryPoint ιI ιJ ιN :=
  ⟨q.x, q.y, q.z, q.l₀, q.l₁⟩

/-- Projection of a Big-$M$ decision point onto the original decision variables `(x, y, z)`. -/
def BigMPoint.toOrig (q : BigMPoint ιI ιJ ιN) :
    Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ) :=
  (q.x, q.y, q.z)

lemma BigMPoint.toBinary_def (q : BigMPoint ιI ιJ ιN) :
    q.toBinary = ⟨q.x, q.y, q.z, q.l₀, q.l₁⟩ := by rfl

lemma BigMPoint.toOrig_def (q : BigMPoint ιI ιJ ιN) :
    q.toOrig = (q.x, q.y, q.z) := by rfl

@[simp]
lemma BigMPoint.toBinary_x (q : BigMPoint ιI ιJ ιN) : q.toBinary.x = q.x := by rfl

@[simp]
lemma BigMPoint.toBinary_y (q : BigMPoint ιI ιJ ιN) : q.toBinary.y = q.y := by rfl

@[simp]
lemma BigMPoint.toBinary_z (q : BigMPoint ιI ιJ ιN) : q.toBinary.z = q.z := by rfl

@[simp]
lemma BigMPoint.toBinary_l₀ (q : BigMPoint ιI ιJ ιN) : q.toBinary.l₀ = q.l₀ := by rfl

@[simp]
lemma BigMPoint.toBinary_l₁ (q : BigMPoint ιI ιJ ιN) : q.toBinary.l₁ = q.l₁ := by rfl

@[simp]
lemma BigMPoint.toBinary_toOrig (q : BigMPoint ιI ιJ ιN) : q.toBinary.toOrig = q.toOrig := by rfl

@[simp]
lemma BigMPoint.toOrig_fst (q : BigMPoint ιI ιJ ιN) : q.toOrig.1 = q.x := by rfl

@[simp]
lemma BigMPoint.toOrig_snd_fst (q : BigMPoint ιI ιJ ιN) : q.toOrig.2.1 = q.y := by rfl

@[simp]
lemma BigMPoint.toOrig_snd_snd (q : BigMPoint ιI ιJ ιN) : q.toOrig.2.2 = q.z := by rfl

/-- Feasible set of the Big-$M$ linearized formulation with constants `M0` and `M1`. -/
def InverseSProblem.bigMFeasible (P : InverseSProblem ιI ιJ ιM ιN) (M0 M1 : ιJ → ℝ) :
    Set (BigMPoint ιI ιJ ιN) :=
  {q | q.toBinary ∈ P.binaryFeasible ∧
    ∀ j, BigMProdFeasible (M0 j) (q.l₀ j) (P.phiCap j (q.z j)) (q.w j) ∧
      BigMProdFeasible (M1 j) (q.l₁ j) (P.phiCup j (q.z j)) (q.p j)}

lemma InverseSProblem.bigMFeasible_def (P : InverseSProblem ιI ιJ ιM ιN) (M0 M1 : ιJ → ℝ) :
    P.bigMFeasible M0 M1 =
      {q | q.toBinary ∈ P.binaryFeasible ∧
        ∀ j, BigMProdFeasible (M0 j) (q.l₀ j) (P.phiCap j (q.z j)) (q.w j) ∧
          BigMProdFeasible (M1 j) (q.l₁ j) (P.phiCup j (q.z j)) (q.p j)} := by rfl

@[simp]
lemma InverseSProblem.mem_bigMFeasible_iff (P : InverseSProblem ιI ιJ ιM ιN) (M0 M1 : ιJ → ℝ)
    {q : BigMPoint ιI ιJ ιN} :
    q ∈ P.bigMFeasible M0 M1 ↔
      q.toBinary ∈ P.binaryFeasible ∧
      ∀ j, BigMProdFeasible (M0 j) (q.l₀ j) (P.phiCap j (q.z j)) (q.w j) ∧
        BigMProdFeasible (M1 j) (q.l₁ j) (P.phiCup j (q.z j)) (q.p j) := by rfl

/-- Objective function of the Big-$M$ linearized formulation:
`f(x, y) + ∑_j w_j + ∑_j p_j`. -/
def InverseSProblem.bigMObj [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : BigMPoint ιI ιJ ιN) : ℝ :=
  P.f (q.x, intVecCast q.y) + ∑ j : ιJ, q.w j + ∑ j : ιJ, q.p j

lemma InverseSProblem.bigMObj_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : BigMPoint ιI ιJ ιN) :
    P.bigMObj q = P.f (q.x, intVecCast q.y) + ∑ j : ιJ, q.w j + ∑ j : ιJ, q.p j := by rfl

/-- Global optimality for the Big-$M$ linearized formulation with constants `M0` and `M1`. -/
def InverseSProblem.IsBigMOptimal [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (M0 M1 : ιJ → ℝ) (q : BigMPoint ιI ιJ ιN) : Prop :=
  q ∈ P.bigMFeasible M0 M1 ∧ IsMinOn P.bigMObj (P.bigMFeasible M0 M1) q

lemma InverseSProblem.isBigMOptimal_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (M0 M1 : ιJ → ℝ) (q : BigMPoint ιI ιJ ιN) :
    P.IsBigMOptimal M0 M1 q =
      (q ∈ P.bigMFeasible M0 M1 ∧ IsMinOn P.bigMObj (P.bigMFeasible M0 M1) q) := by rfl

@[simp]
lemma InverseSProblem.isBigMOptimal_iff [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (M0 M1 : ιJ → ℝ) (q : BigMPoint ιI ιJ ιN) :
    P.IsBigMOptimal M0 M1 q ↔
      q ∈ P.bigMFeasible M0 M1 ∧
      ∀ q' ∈ P.bigMFeasible M0 M1, P.bigMObj q ≤ P.bigMObj q' := by rfl

/-- For any Big-$M$ feasible point, the Big-$M$ objective dominates the binary-indicator
objective at the projected binary point. -/
theorem InverseSProblem.binaryObj_le_bigMObj [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    {M0 M1 : ιJ → ℝ} {q : BigMPoint ιI ιJ ιN} (hq : q ∈ P.bigMFeasible M0 M1) :
    P.binaryObj q.toBinary ≤ P.bigMObj q := by
  have hmem := P.mem_bigMFeasible_iff M0 M1 |>.mp hq
  have hbin := P.mem_binaryFeasible_iff.mp hmem.1
  rw [P.binaryObj_def, P.bigMObj_def, BigMPoint.toBinary_x, BigMPoint.toBinary_y]
  have hw : ∑ j : ιJ, q.toBinary.l₀ j * P.phiCap j (q.toBinary.z j) ≤ ∑ j : ιJ, q.w j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [BigMPoint.toBinary_l₀, BigMPoint.toBinary_z]
    exact bigMProdFeasible_ge_mul (hbin.2.1 j).1 (hmem.2 j).1
  have hp : ∑ j : ιJ, q.toBinary.l₁ j * P.phiCup j (q.toBinary.z j) ≤ ∑ j : ιJ, q.p j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [BigMPoint.toBinary_l₁, BigMPoint.toBinary_z]
    exact bigMProdFeasible_ge_mul (hbin.2.1 j).2 (hmem.2 j).2
  linarith

/-- For any Big-$M$ feasible point of an inverse S-shaped problem, the Big-$M$ objective
dominates the original objective at the projected point `(x, y, z)`. -/
theorem InverseSProblem.origObj_le_bigMObj [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {M0 M1 : ιJ → ℝ} {q : BigMPoint ιI ιJ ιN} (hq : q ∈ P.bigMFeasible M0 M1) :
    P.origObj q.toOrig ≤ P.bigMObj q := by
  have hbin : q.toBinary ∈ P.binaryFeasible := (P.mem_bigMFeasible_iff M0 M1 |>.mp hq).1
  rw [← BigMPoint.toBinary_toOrig, ← P.binaryObj_eq_origObj hφ hbin]
  exact P.binaryObj_le_bigMObj hq

/-- Every binary-feasible point lifts to a Big-$M$ feasible point with identical binary projection
and identical objective value for any constants `M0 ≥ bigM0`, `M1 ≥ bigM1`. -/
theorem InverseSProblem.exists_bigMFeasible_lift_of_binary [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {M0 M1 : ιJ → ℝ} (hM0 : ∀ j, P.bigM0 j ≤ M0 j) (hM1 : ∀ j, P.bigM1 j ≤ M1 j)
    {p : BinaryPoint ιI ιJ ιN} (hp : p ∈ P.binaryFeasible) :
    ∃ q ∈ P.bigMFeasible M0 M1, q.toBinary = p ∧ P.bigMObj q = P.binaryObj p := by
  let q : BigMPoint ιI ιJ ιN :=
    ⟨p.x, p.y, p.z, p.l₀, p.l₁,
      fun j ↦ p.l₀ j * P.phiCap j (p.z j),
      fun j ↦ p.l₁ j * P.phiCup j (p.z j)⟩
  have htoBin : q.toBinary = p := by
    rw [BigMPoint.toBinary_def]
  have hmem := P.mem_binaryFeasible_iff.mp hp
  have horig := P.mem_origFeasible_iff.mp hmem.1
  have hq_feas : q ∈ P.bigMFeasible M0 M1 := by
    rw [P.mem_bigMFeasible_iff]
    refine ⟨by rwa [htoBin], fun j ↦ ⟨?_, ?_⟩⟩
    · have h0 := (P.theorem_1_bigM0_acceptable j (hφ j)).2.2.1
        (p.l₀ j) (p.z j) (hmem.2.1 j).1 (horig.2 j)
      exact h0.mono_const (hmem.2.1 j).1 (hM0 j)
    · have h1 := (P.theorem_1_bigM1_acceptable j (hφ j)).2.2.1
        (p.l₁ j) (p.z j) (hmem.2.1 j).2 (horig.2 j)
        (fun h1 ↦ by have hb := (hmem.2.2.2 j).1; rw [h1, mul_one] at hb; exact hb)
      exact h1.mono_const (hmem.2.1 j).2 (hM1 j)
  refine ⟨q, hq_feas, htoBin, ?_⟩
  rw [P.bigMObj_def, P.binaryObj_def]

/-- Every feasible point of the original problem lifts to a Big-$M$ feasible point with constants
`M0 ≥ bigM0`, `M1 ≥ bigM1`, identical `(x, y, z)` projection, and identical objective value. -/
theorem InverseSProblem.exists_bigMFeasible_lift_of_ge [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {M0 M1 : ιJ → ℝ} (hM0 : ∀ j, P.bigM0 j ≤ M0 j) (hM1 : ∀ j, P.bigM1 j ≤ M1 j)
    {r : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)} (hr : r ∈ P.origFeasible) :
    ∃ q ∈ P.bigMFeasible M0 M1, q.toOrig = r ∧ P.bigMObj q = P.origObj r := by
  rcases P.exists_binaryFeasible_lift hφ hr with ⟨p, hp, hproj, hobj⟩
  rcases P.exists_bigMFeasible_lift_of_binary hφ hM0 hM1 hp with ⟨q, hq, hbin, hobj'⟩
  refine ⟨q, hq, ?_, ?_⟩
  · rw [← BigMPoint.toBinary_toOrig, hbin, hproj]
  · rw [hobj', hobj]

/-- Every feasible point of the original problem lifts to a Big-$M$ feasible point using the tight
constants `P.bigM0` and `P.bigM1`, preserving `(x, y, z)` and the objective value. -/
theorem InverseSProblem.exists_bigMFeasible_lift [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {r : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)} (hr : r ∈ P.origFeasible) :
    ∃ q ∈ P.bigMFeasible P.bigM0 P.bigM1, q.toOrig = r ∧ P.bigMObj q = P.origObj r :=
  P.exists_bigMFeasible_lift_of_ge hφ (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hr

/-- Characterization of Big-$M$ global optimality for any acceptable constants `M0 ≥ bigM0`,
`M1 ≥ bigM1`: `q` is Big-$M$ optimal if and only if it is Big-$M$ feasible, its `(x, y, z)`
projection is optimal for the original problem, and the epigraph gap vanishes. -/
theorem InverseSProblem.isBigMOptimal_iff_isOrigOptimal_of_ge [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {M0 M1 : ιJ → ℝ} (hM0 : ∀ j, P.bigM0 j ≤ M0 j) (hM1 : ∀ j, P.bigM1 j ≤ M1 j)
    (q : BigMPoint ιI ιJ ιN) :
    P.IsBigMOptimal M0 M1 q ↔
      q ∈ P.bigMFeasible M0 M1 ∧ P.IsOrigOptimal q.toOrig ∧ P.bigMObj q = P.origObj q.toOrig := by
  rw [P.isBigMOptimal_iff, P.isOrigOptimal_iff]
  constructor
  · rintro ⟨hq, hmin⟩
    have hbin : q.toBinary ∈ P.binaryFeasible := (P.mem_bigMFeasible_iff M0 M1 |>.mp hq).1
    have horig : q.toOrig ∈ P.origFeasible := by
      rw [← BigMPoint.toBinary_toOrig]
      exact (P.mem_binaryFeasible_iff.mp hbin).1
    rcases P.exists_bigMFeasible_lift_of_binary hφ hM0 hM1 hbin with ⟨q0, hq0, hq0_bin, hq0_obj⟩
    have hobj_eq : P.bigMObj q = P.origObj q.toOrig := by
      refine le_antisymm ?_ (P.origObj_le_bigMObj hφ hq)
      calc P.bigMObj q ≤ P.bigMObj q0 := hmin q0 hq0
        _ = P.binaryObj q.toBinary := hq0_obj
        _ = P.origObj q.toOrig := by
          rw [P.binaryObj_eq_origObj hφ hbin, BigMPoint.toBinary_toOrig]
    refine ⟨hq, ⟨horig, fun r hr ↦ ?_⟩, hobj_eq⟩
    rcases P.exists_bigMFeasible_lift_of_ge hφ hM0 hM1 hr with ⟨qr, hqr, _, hqr_obj⟩
    calc P.origObj q.toOrig = P.bigMObj q := hobj_eq.symm
      _ ≤ P.bigMObj qr := hmin qr hqr
      _ = P.origObj r := hqr_obj
  · rintro ⟨hq, ⟨_, hmin⟩, hobj⟩
    refine ⟨hq, fun q' hq' ↦ ?_⟩
    have hbin' : q'.toBinary ∈ P.binaryFeasible := (P.mem_bigMFeasible_iff M0 M1 |>.mp hq').1
    have horig' : q'.toOrig ∈ P.origFeasible := by
      rw [← BigMPoint.toBinary_toOrig]
      exact (P.mem_binaryFeasible_iff.mp hbin').1
    calc P.bigMObj q = P.origObj q.toOrig := hobj
      _ ≤ P.origObj q'.toOrig := hmin q'.toOrig horig'
      _ ≤ P.bigMObj q' := P.origObj_le_bigMObj hφ hq'

/-- Characterization of Big-$M$ global optimality under the tight constants `P.bigM0` and
`P.bigM1`. -/
theorem InverseSProblem.isBigMOptimal_iff_isOrigOptimal [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (q : BigMPoint ιI ιJ ιN) :
    P.IsBigMOptimal P.bigM0 P.bigM1 q ↔
      q ∈ P.bigMFeasible P.bigM0 P.bigM1 ∧
      P.IsOrigOptimal q.toOrig ∧
      P.bigMObj q = P.origObj q.toOrig :=
  P.isBigMOptimal_iff_isOrigOptimal_of_ge hφ (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) q

/-- Any global optimum of the Big-$M$ formulation with constants `P.bigM0, P.bigM1` projects to a
global optimum of the original problem. -/
theorem InverseSProblem.isOrigOptimal_of_isBigMOptimal [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {q : BigMPoint ιI ιJ ιN} (hq : P.IsBigMOptimal P.bigM0 P.bigM1 q) :
    P.IsOrigOptimal q.toOrig :=
  ((P.isBigMOptimal_iff_isOrigOptimal hφ q).mp hq).2.1

/-- Any global optimum of the Big-$M$ formulation with constants `P.bigM0, P.bigM1` projects to a
global optimum of the binary-indicator reformulation. -/
theorem InverseSProblem.isBinaryOptimal_of_isBigMOptimal [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {q : BigMPoint ιI ιJ ιN} (hq : P.IsBigMOptimal P.bigM0 P.bigM1 q) :
    P.IsBinaryOptimal q.toBinary := by
  have h := (P.isBigMOptimal_iff_isOrigOptimal hφ q).mp hq
  rw [P.isBinaryOptimal_iff_origOptimal hφ q.toBinary, BigMPoint.toBinary_toOrig]
  exact ⟨(P.mem_bigMFeasible_iff P.bigM0 P.bigM1 |>.mp h.1).1, h.2.1⟩

/-- At any Big-$M$ global optimum (with `M0 ≥ bigM0`, `M1 ≥ bigM1`), every epigraph variable attains
its exact bilinear product: `w_j = l_{j0} · φ_j^∩(z_j)` and `p_j = l_{j1} · φ_j^∪(z_j)`. -/
theorem InverseSProblem.isBigMOptimal_eq_mul [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {M0 M1 : ιJ → ℝ} (hM0 : ∀ j, P.bigM0 j ≤ M0 j) (hM1 : ∀ j, P.bigM1 j ≤ M1 j)
    {q : BigMPoint ιI ιJ ιN} (hq : P.IsBigMOptimal M0 M1 q) (j : ιJ) :
    q.w j = q.l₀ j * P.phiCap j (q.z j) ∧ q.p j = q.l₁ j * P.phiCup j (q.z j) := by
  have h := (P.isBigMOptimal_iff_isOrigOptimal_of_ge hφ hM0 hM1 q).mp hq
  have hmem := P.mem_bigMFeasible_iff M0 M1 |>.mp h.1
  have hbin := P.mem_binaryFeasible_iff.mp hmem.1
  have hobj_bin : P.bigMObj q = P.binaryObj q.toBinary := by
    rw [h.2.2, ← BigMPoint.toBinary_toOrig, P.binaryObj_eq_origObj hφ hmem.1]
  rw [P.bigMObj_def, P.binaryObj_def, BigMPoint.toBinary_x, BigMPoint.toBinary_y] at hobj_bin
  have hw_le : ∀ i : ιJ, q.l₀ i * P.phiCap i (q.z i) ≤ q.w i :=
    fun i ↦ bigMProdFeasible_ge_mul (hbin.2.1 i).1 (hmem.2 i).1
  have hp_le : ∀ i : ιJ, q.l₁ i * P.phiCup i (q.z i) ≤ q.p i :=
    fun i ↦ bigMProdFeasible_ge_mul (hbin.2.1 i).2 (hmem.2 i).2
  have hsum_w_le : ∑ i : ιJ, q.l₀ i * P.phiCap i (q.z i) ≤ ∑ i : ιJ, q.w i :=
    Finset.sum_le_sum fun i _ ↦ hw_le i
  have hsum_p_le : ∑ i : ιJ, q.l₁ i * P.phiCup i (q.z i) ≤ ∑ i : ιJ, q.p i :=
    Finset.sum_le_sum fun i _ ↦ hp_le i
  simp only [BigMPoint.toBinary_l₀, BigMPoint.toBinary_l₁, BigMPoint.toBinary_z] at hobj_bin
  have hsum_w_eq : ∑ i : ιJ, q.l₀ i * P.phiCap i (q.z i) = ∑ i : ιJ, q.w i := by linarith
  have hsum_p_eq : ∑ i : ιJ, q.l₁ i * P.phiCup i (q.z i) = ∑ i : ιJ, q.p i := by linarith
  have hw_eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ ↦ hw_le i)).mp hsum_w_eq j (Finset.mem_univ j)
  have hp_eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ ↦ hp_le i)).mp hsum_p_eq j (Finset.mem_univ j)
  exact ⟨hw_eq.symm, hp_eq.symm⟩

/-- Exact correspondence of global optima between the original non-convex problem and the Big-$M$
linearized formulation with tight constants `P.bigM0` and `P.bigM1`. -/
theorem InverseSProblem.isOrigOptimal_iff_exists_bigMOptimal [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (r : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)) :
    P.IsOrigOptimal r ↔
      ∃ q : BigMPoint ιI ιJ ιN, P.IsBigMOptimal P.bigM0 P.bigM1 q ∧ q.toOrig = r := by
  constructor
  · intro hr
    rcases P.exists_bigMFeasible_lift hφ (P.isOrigOptimal_iff r |>.mp hr).1 with
      ⟨q, hq, hproj, hobj⟩
    refine ⟨q, ?_, hproj⟩
    rw [P.isBigMOptimal_iff_isOrigOptimal hφ q]
    exact ⟨hq, hproj.symm ▸ hr, hproj.symm ▸ hobj⟩
  · rintro ⟨q, hq, rfl⟩
    exact P.isOrigOptimal_of_isBigMOptimal hφ hq

end FullBigM

end Papers.arxiv_2307_13781

end
