module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, Arsalan
   Hojjat Ansari, "C-class functions and fixed points for weakly contractive mappings in
   rectangular b-metric spaces", arXiv:2305.11925, https://arxiv.org/abs/2305.11925. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.RectangularBMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.RectangularBMetricSpace.ControlFunction

import Mathlib.Tactic

/-!
# Example 3.9 Space, Strict Metric Separations, Control Gauges, and Contraction Bounds

This module formalizes the benchmark space of Rossafi–Kari–Ansari (`arXiv:2305.11925`, Section 3,
Example 3.9) on `fourPointIntervalSet = {0, 1 / 5, 1 / 9, 1 / 16} ∪ [1 / 2, 1] ⊆ ℝ` in Lean with
standard axioms: completeness as a rectangular $b$-metric space ($s = 3$), strict separations from
metrics, $b$-metrics, and rectangular metrics, `fourPointStepMap` with unique fixed point
`fourPtZero`, lower semicontinuous potentials, control gauges, contraction bounds for Theorem 3.2,
and a non-monotone convex contraction witness on the same $s = 3$ carrier for Theorem 3.14.

## Main declarations

- Carrier & points: `fourPointDiscreteSet`, `fourPointIntervalSet`, `FourPointIntervalSpace`,
  `fourPtZero`, `fourPtFifth`, `fourPtNinth`, `fourPtSixteenth`, `fourPtHalf`, `fourPtOne`,
  `instNonemptyFourPointIntervalSpace`, `infinite_fourPointIntervalSpace`.
- Metric & separations: `fourPointIntervalDist`, `isRectangularBMetric_fourPointIntervalDist`,
  `tendsto_coe_of_convergesTo_fourPointIntervalDist`, `isComplete_fourPointIntervalDist`,
  `not_triangle_fourPointIntervalDist`, `not_isBMetric_one_fourPointIntervalDist`,
  `not_isBMetric_three_fourPointIntervalDist`, `not_forall_ne_rect_fourPointIntervalDist`,
  `not_isRectangularMetric_fourPointIntervalDist`.
- Map, gauges & bounds: `fourPointStepMap`, `not_injective_fourPointStepMap`,
  `fourPointStepMap_eq_self_iff`, `fourPointPotential`,
  `isSeqLowerSemicontinuous_fourPointPotential`, `piecewiseSixteenthGauge`,
  `lowerSemicontinuousOn_piecewiseSixteenthGauge`, `not_continuousAt_piecewiseSixteenthGauge_one`,
  `not_continuousOn_piecewiseSixteenthGauge`, `not_isAnsariControlFun_piecewiseSixteenthGauge`,
  `linearSixteenthGauge`, `isAnsariControlFun_linearSixteenthGauge`, `threeHalvesGauge`,
  `isAlteringDistanceFun_threeHalvesGauge`, `fourPointStepMap_contraction_piecewise`,
  `fourPointStepMap_contraction_linear`, `isSeqLowerSemicontinuous_fourPointScaledPotential`,
  `fourPointStepMap_convex_contraction_nonMonotone`.

## Source correspondence

- `main.tex`, lines 1053–1332 (Section 3, Example 3.9) and adaptation
  to the convex contraction framework of lines 1370–1397.

## Formalization Notes

- **Erratum 1 (Endpoint exclusion in Definition 2.1, `main.tex:105–116`)**: Definition 2.1 omits
  $u, v \notin \{x, y\}$. Without it, `fourPointIntervalDist` fails at $x = 1/5$, $y = 1/9$,
  $u = 1/16$, $v = 1/9$ ($1/2 > 9/20$, `not_forall_ne_rect_fourPointIntervalDist`), collapsing to
  a $b$-metric (`not_isBMetric_three_fourPointIntervalDist`). With $u, v \notin \{x, y\}$ restored
  (`BRectangularMetric.IsRectangularBMetric`), $s = 3$ holds.
- **Erratum 5 (Discontinuity of piecewise $\phi$ at $t = 1$, `main.tex:1094–1095`)**:
  `piecewiseSixteenthGauge` (misprinted as $\varphi$ at `main.tex:1094`) is lower semicontinuous on
  $[0, \infty)$ (`lowerSemicontinuousOn_piecewiseSixteenthGauge`) but jumps from $1/16$ to $1/8$ at
  $t = 1$ (`not_continuousAt_piecewiseSixteenthGauge_one`,
  `not_continuousOn_piecewiseSixteenthGauge`, `not_isAnsariControlFun_piecewiseSixteenthGauge`).
  Replacing it by `linearSixteenthGauge` ($t \mapsto t/16 \in \Phi_u$) gives
  `fourPointStepMap_contraction_linear`.
- Minor slips in `main.tex:1089–1332`: `main.tex:1116` omits `0` in $\varphi()$;
  `main.tex:1222,1228,1245` write `d(x-y)^2` / `d(x,y)^2` and drop parentheses in $y + 1/16$;
  `main.tex:1314` writes $x, y \in A$ in Case IV ($x, y \in B$ intended); the $M > 1$ branch of
  Case IV follows from $\frac{11}{8} M \le \psi(M) - \phi(M)$.
-/

public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_2305_11925

/-! ### Carrier Set and Distance Function -/

/-- The four-point discrete subset $\{0, 1/5, 1/9, 1/16\} \subset \mathbb{R}$. -/
@[expose] noncomputable def fourPointDiscreteSet : Set ℝ := {0, 1 / 5, 1 / 9, 1 / 16}

/-- Definitional unfolding of `fourPointDiscreteSet`. -/
lemma fourPointDiscreteSet_def :
    fourPointDiscreteSet = {0, 1 / 5, 1 / 9, 1 / 16} := rfl

/-- Membership characterization for `fourPointDiscreteSet`. -/
@[simp, grind =]
lemma mem_fourPointDiscreteSet_iff {x : ℝ} :
    x ∈ fourPointDiscreteSet ↔ x = 0 ∨ x = 1 / 5 ∨ x = 1 / 9 ∨ x = 1 / 16 := by
  simp [fourPointDiscreteSet_def]

/-- The union $\{0, 1/5, 1/9, 1/16\} \cup [1/2, 1] \subset \mathbb{R}$. -/
@[expose] noncomputable def fourPointIntervalSet : Set ℝ := fourPointDiscreteSet ∪ Set.Icc (1 / 2) 1

/-- Definitional unfolding of `fourPointIntervalSet`. -/
lemma fourPointIntervalSet_def :
    fourPointIntervalSet = fourPointDiscreteSet ∪ Set.Icc (1 / 2) 1 := rfl

/-- Membership characterization for `fourPointIntervalSet`. -/
@[simp, grind =]
lemma mem_fourPointIntervalSet_iff {x : ℝ} :
    x ∈ fourPointIntervalSet ↔
      x = 0 ∨ x = 1 / 5 ∨ x = 1 / 9 ∨ x = 1 / 16 ∨ (1 / 2 ≤ x ∧ x ≤ 1) := by
  simp [fourPointIntervalSet_def, Set.mem_Icc, or_assoc]

/-- The subtype carrier $\{0, 1/5, 1/9, 1/16\} \cup [1/2, 1] \subset \mathbb{R}$. -/
abbrev FourPointIntervalSpace : Type := ↥fourPointIntervalSet

/-- The point $0$ in `FourPointIntervalSpace`. -/
@[expose] noncomputable def fourPtZero : FourPointIntervalSpace := ⟨0, by simp⟩

/-- The point $1/5$ in `FourPointIntervalSpace`. -/
@[expose] noncomputable def fourPtFifth : FourPointIntervalSpace := ⟨1 / 5, by simp⟩

/-- The point $1/9$ in `FourPointIntervalSpace`. -/
@[expose] noncomputable def fourPtNinth : FourPointIntervalSpace := ⟨1 / 9, by simp⟩

/-- The point $1/16$ in `FourPointIntervalSpace`. -/
@[expose] noncomputable def fourPtSixteenth : FourPointIntervalSpace := ⟨1 / 16, by simp⟩

/-- The point $1/2$ in `FourPointIntervalSpace`. -/
@[expose] noncomputable def fourPtHalf : FourPointIntervalSpace := ⟨1 / 2, by simp; norm_num⟩

/-- The point $1$ in `FourPointIntervalSpace`. -/
@[expose] noncomputable def fourPtOne : FourPointIntervalSpace := ⟨1, by simp; norm_num⟩

/-- Coercion of `fourPtZero` to $\mathbb{R}$. -/
@[simp, grind =] lemma coe_fourPtZero : (fourPtZero : ℝ) = 0 := rfl

/-- Coercion of `fourPtFifth` to $\mathbb{R}$. -/
@[simp, grind =] lemma coe_fourPtFifth : (fourPtFifth : ℝ) = 1 / 5 := rfl

/-- Coercion of `fourPtNinth` to $\mathbb{R}$. -/
@[simp, grind =] lemma coe_fourPtNinth : (fourPtNinth : ℝ) = 1 / 9 := rfl

/-- Coercion of `fourPtSixteenth` to $\mathbb{R}$. -/
@[simp, grind =] lemma coe_fourPtSixteenth : (fourPtSixteenth : ℝ) = 1 / 16 := rfl

/-- Coercion of `fourPtHalf` to $\mathbb{R}$. -/
@[simp, grind =] lemma coe_fourPtHalf : (fourPtHalf : ℝ) = 1 / 2 := rfl

/-- Coercion of `fourPtOne` to $\mathbb{R}$. -/
@[simp, grind =] lemma coe_fourPtOne : (fourPtOne : ℝ) = 1 := rfl

/-- `FourPointIntervalSpace` is inhabited (witnessed by `fourPtZero`). -/
instance instNonemptyFourPointIntervalSpace : Nonempty FourPointIntervalSpace := ⟨fourPtZero⟩

/-- `FourPointIntervalSpace` is infinite (via the injective embedding
$n \mapsto \frac{1}{2} + \frac{1}{n + 2} \in [\frac{1}{2}, 1]$). -/
theorem infinite_fourPointIntervalSpace : Infinite FourPointIntervalSpace := by
  let f : ℕ → FourPointIntervalSpace := fun n ↦
    ⟨1 / 2 + 1 / ((n : ℝ) + 2), by
      refine mem_fourPointIntervalSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))))
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      · have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith⟩
  refine Infinite.of_injective f fun m n hmn ↦ ?_
  have hval : (1 / 2 : ℝ) + 1 / ((m : ℝ) + 2) = 1 / 2 + 1 / ((n : ℝ) + 2) :=
    congrArg Subtype.val hmn
  have hinv : 1 / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) := by linarith
  rw [one_div, one_div, inv_inj] at hinv
  exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))

/-- Every element of `FourPointIntervalSpace` lies in $[0, 1]$. -/
theorem coe_nonneg_fourPoint (x : FourPointIntervalSpace) : 0 ≤ (x : ℝ) := by
  rcases mem_fourPointIntervalSet_iff.mp x.2 with h | h | h | h | ⟨h1, _⟩ <;> linarith

/-- Every element of `FourPointIntervalSpace` is at most $1$. -/
theorem coe_le_one_fourPoint (x : FourPointIntervalSpace) : (x : ℝ) ≤ 1 := by
  rcases mem_fourPointIntervalSet_iff.mp x.2 with h | h | h | h | ⟨_, h2⟩ <;> linarith

/-- No element of `fourPointDiscreteSet` lies in $[\frac{1}{2}, 1]$. -/
lemma not_mem_Icc_of_mem_fourPointDiscreteSet {r : ℝ} (hr : r ∈ fourPointDiscreteSet) :
    r ∉ Set.Icc (1 / 2) 1 := by
  rcases mem_fourPointDiscreteSet_iff.mp hr with rfl | rfl | rfl | rfl <;>
    intro ⟨h1, _⟩ <;> linarith

private lemma mem_fourPointDiscreteSet_eq_cases {x : FourPointIntervalSpace}
    (hx : (x : ℝ) ∈ fourPointDiscreteSet) :
    x = fourPtZero ∨ x = fourPtFifth ∨ x = fourPtNinth ∨ x = fourPtSixteenth := by
  rcases mem_fourPointDiscreteSet_iff.mp hx with h | h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))

/-- Symmetric distance on `FourPointIntervalSpace` matching the piecewise prescription on the
four discrete points $\{0, 1/5, 1/9, 1/16\}$ and $(x - y)^2$ whenever at least one endpoint lies
in $[\frac{1}{2}, 1]$. -/
@[expose] noncomputable def fourPointIntervalDist (x y : FourPointIntervalSpace) : ℝ :=
  if x = y then 0
  else if ((x : ℝ) = 0 ∧ (y : ℝ) = 1 / 9) ∨ ((x : ℝ) = 1 / 9 ∧ (y : ℝ) = 0) ∨
      ((x : ℝ) = 1 / 5 ∧ (y : ℝ) = 1 / 16) ∨ ((x : ℝ) = 1 / 16 ∧ (y : ℝ) = 1 / 5) then 1 / 10
  else if ((x : ℝ) = 0 ∧ (y : ℝ) = 1 / 5) ∨ ((x : ℝ) = 1 / 5 ∧ (y : ℝ) = 0) ∨
      ((x : ℝ) = 1 / 5 ∧ (y : ℝ) = 1 / 9) ∨ ((x : ℝ) = 1 / 9 ∧ (y : ℝ) = 1 / 5) then 1 / 2
  else if ((x : ℝ) = 0 ∧ (y : ℝ) = 1 / 16) ∨ ((x : ℝ) = 1 / 16 ∧ (y : ℝ) = 0) ∨
      ((x : ℝ) = 1 / 9 ∧ (y : ℝ) = 1 / 16) ∨ ((x : ℝ) = 1 / 16 ∧ (y : ℝ) = 1 / 9) then 1 / 20
  else ((x : ℝ) - (y : ℝ)) ^ 2

/-- Definitional unfolding of `fourPointIntervalDist`. -/
lemma fourPointIntervalDist_def (x y : FourPointIntervalSpace) :
    fourPointIntervalDist x y =
      if x = y then 0
      else if ((x : ℝ) = 0 ∧ (y : ℝ) = 1 / 9) ∨ ((x : ℝ) = 1 / 9 ∧ (y : ℝ) = 0) ∨
          ((x : ℝ) = 1 / 5 ∧ (y : ℝ) = 1 / 16) ∨ ((x : ℝ) = 1 / 16 ∧ (y : ℝ) = 1 / 5) then
        1 / 10
      else if ((x : ℝ) = 0 ∧ (y : ℝ) = 1 / 5) ∨ ((x : ℝ) = 1 / 5 ∧ (y : ℝ) = 0) ∨
          ((x : ℝ) = 1 / 5 ∧ (y : ℝ) = 1 / 9) ∨ ((x : ℝ) = 1 / 9 ∧ (y : ℝ) = 1 / 5) then
        1 / 2
      else if ((x : ℝ) = 0 ∧ (y : ℝ) = 1 / 16) ∨ ((x : ℝ) = 1 / 16 ∧ (y : ℝ) = 0) ∨
          ((x : ℝ) = 1 / 9 ∧ (y : ℝ) = 1 / 16) ∨ ((x : ℝ) = 1 / 16 ∧ (y : ℝ) = 1 / 9) then
        1 / 20
      else ((x : ℝ) - (y : ℝ)) ^ 2 := rfl

/-- Self-distance vanishes for `fourPointIntervalDist`. -/
@[simp, grind =]
lemma fourPointIntervalDist_self (x : FourPointIntervalSpace) :
    fourPointIntervalDist x x = 0 := by
  simp [fourPointIntervalDist_def]

private lemma swap_pair4 (a b p₁ q₁ p₂ q₂ : ℝ) :
    (((a = p₁ ∧ b = q₁) ∨ (a = q₁ ∧ b = p₁) ∨ (a = p₂ ∧ b = q₂) ∨ (a = q₂ ∧ b = p₂)) ↔
      ((b = p₁ ∧ a = q₁) ∨ (b = q₁ ∧ a = p₁) ∨ (b = p₂ ∧ a = q₂) ∨ (b = q₂ ∧ a = p₂))) := by
  constructor <;> rintro (⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩)
  · exact Or.inr (Or.inl ⟨g, h⟩)
  · exact Or.inl ⟨g, h⟩
  · exact Or.inr (Or.inr (Or.inr ⟨g, h⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨g, h⟩))
  · exact Or.inr (Or.inl ⟨g, h⟩)
  · exact Or.inl ⟨g, h⟩
  · exact Or.inr (Or.inr (Or.inr ⟨g, h⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨g, h⟩))

/-- Symmetry of `fourPointIntervalDist`. -/
theorem fourPointIntervalDist_symm (x y : FourPointIntervalSpace) :
    fourPointIntervalDist x y = fourPointIntervalDist y x := by
  rw [fourPointIntervalDist_def, fourPointIntervalDist_def]
  refine ite_congr (propext eq_comm) (fun _ ↦ rfl) (fun _ ↦ ?_)
  refine ite_congr (propext (swap_pair4 (x : ℝ) (y : ℝ) 0 (1 / 9) (1 / 5) (1 / 16)))
    (fun _ ↦ rfl) (fun _ ↦ ?_)
  refine ite_congr (propext (swap_pair4 (x : ℝ) (y : ℝ) 0 (1 / 5) (1 / 5) (1 / 9)))
    (fun _ ↦ rfl) (fun _ ↦ ?_)
  refine ite_congr (propext (swap_pair4 (x : ℝ) (y : ℝ) 0 (1 / 16) (1 / 9) (1 / 16)))
    (fun _ ↦ rfl) (fun _ ↦ by ring)

/-- Distance between $0$ and $1/9$ equals $1/10$. -/
@[simp] lemma fourPointIntervalDist_fourPtZero_fourPtNinth :
    fourPointIntervalDist fourPtZero fourPtNinth = 1 / 10 := by
  rw [fourPointIntervalDist_def]; norm_num [Subtype.ext_iff]

/-- Distance between $1/9$ and $0$ equals $1/10$. -/
@[simp] lemma fourPointIntervalDist_fourPtNinth_fourPtZero :
    fourPointIntervalDist fourPtNinth fourPtZero = 1 / 10 := by
  rw [fourPointIntervalDist_symm]; simp

/-- Distance between $1/5$ and $1/16$ equals $1/10$. -/
@[simp] lemma fourPointIntervalDist_fourPtFifth_fourPtSixteenth :
    fourPointIntervalDist fourPtFifth fourPtSixteenth = 1 / 10 := by
  rw [fourPointIntervalDist_def]; norm_num [Subtype.ext_iff]

/-- Distance between $1/16$ and $1/5$ equals $1/10$. -/
@[simp] lemma fourPointIntervalDist_fourPtSixteenth_fourPtFifth :
    fourPointIntervalDist fourPtSixteenth fourPtFifth = 1 / 10 := by
  rw [fourPointIntervalDist_symm]; simp

/-- Distance between $0$ and $1/5$ equals $1/2$. -/
@[simp] lemma fourPointIntervalDist_fourPtZero_fourPtFifth :
    fourPointIntervalDist fourPtZero fourPtFifth = 1 / 2 := by
  rw [fourPointIntervalDist_def]; norm_num [Subtype.ext_iff]

/-- Distance between $1/5$ and $0$ equals $1/2$. -/
@[simp] lemma fourPointIntervalDist_fourPtFifth_fourPtZero :
    fourPointIntervalDist fourPtFifth fourPtZero = 1 / 2 := by
  rw [fourPointIntervalDist_symm]; simp

/-- Distance between $1/5$ and $1/9$ equals $1/2$. -/
@[simp] lemma fourPointIntervalDist_fourPtFifth_fourPtNinth :
    fourPointIntervalDist fourPtFifth fourPtNinth = 1 / 2 := by
  rw [fourPointIntervalDist_def]; norm_num [Subtype.ext_iff]

/-- Distance between $1/9$ and $1/5$ equals $1/2$. -/
@[simp] lemma fourPointIntervalDist_fourPtNinth_fourPtFifth :
    fourPointIntervalDist fourPtNinth fourPtFifth = 1 / 2 := by
  rw [fourPointIntervalDist_symm]; simp

/-- Distance between $0$ and $1/16$ equals $1/20$. -/
@[simp] lemma fourPointIntervalDist_fourPtZero_fourPtSixteenth :
    fourPointIntervalDist fourPtZero fourPtSixteenth = 1 / 20 := by
  rw [fourPointIntervalDist_def]; norm_num [Subtype.ext_iff]

/-- Distance between $1/16$ and $0$ equals $1/20$. -/
@[simp] lemma fourPointIntervalDist_fourPtSixteenth_fourPtZero :
    fourPointIntervalDist fourPtSixteenth fourPtZero = 1 / 20 := by
  rw [fourPointIntervalDist_symm]; simp

/-- Distance between $1/9$ and $1/16$ equals $1/20$. -/
@[simp] lemma fourPointIntervalDist_fourPtNinth_fourPtSixteenth :
    fourPointIntervalDist fourPtNinth fourPtSixteenth = 1 / 20 := by
  rw [fourPointIntervalDist_def]; norm_num [Subtype.ext_iff]

/-- Distance between $1/16$ and $1/9$ equals $1/20$. -/
@[simp] lemma fourPointIntervalDist_fourPtSixteenth_fourPtNinth :
    fourPointIntervalDist fourPtSixteenth fourPtNinth = 1 / 20 := by
  rw [fourPointIntervalDist_symm]; simp

/-- Whenever the left argument lies in $[\frac{1}{2}, 1]$, `fourPointIntervalDist x y` equals
$((x : \mathbb{R}) - (y : \mathbb{R}))^2$. -/
theorem fourPointIntervalDist_of_mem_Icc_left {x y : FourPointIntervalSpace}
    (hx : (x : ℝ) ∈ Set.Icc (1 / 2) 1) :
    fourPointIntervalDist x y = ((x : ℝ) - (y : ℝ)) ^ 2 := by
  have hx1 : (1 / 2 : ℝ) ≤ (x : ℝ) := hx.1
  rw [fourPointIntervalDist_def]
  split_ifs with hxy h1 h2 h3
  · subst hxy; ring
  · rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  · rcases h3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  · rfl

/-- Whenever the right argument lies in $[\frac{1}{2}, 1]$, `fourPointIntervalDist x y` equals
$((x : \mathbb{R}) - (y : \mathbb{R}))^2$. -/
theorem fourPointIntervalDist_of_mem_Icc_right {x y : FourPointIntervalSpace}
    (hy : (y : ℝ) ∈ Set.Icc (1 / 2) 1) :
    fourPointIntervalDist x y = ((x : ℝ) - (y : ℝ)) ^ 2 := by
  rw [fourPointIntervalDist_symm, fourPointIntervalDist_of_mem_Icc_left hy, sub_sq]; ring

/-- Distance from `fourPtHalf` to any point $y$ equals $(\frac{1}{2} - y)^2$. -/
@[simp] lemma fourPointIntervalDist_fourPtHalf_left (y : FourPointIntervalSpace) :
    fourPointIntervalDist fourPtHalf y = (1 / 2 - (y : ℝ)) ^ 2 :=
  fourPointIntervalDist_of_mem_Icc_left ⟨le_rfl, by norm_num⟩

/-- Distance from any point $x$ to `fourPtHalf` equals $(x - \frac{1}{2})^2$. -/
@[simp] lemma fourPointIntervalDist_fourPtHalf_right (x : FourPointIntervalSpace) :
    fourPointIntervalDist x fourPtHalf = ((x : ℝ) - 1 / 2) ^ 2 :=
  fourPointIntervalDist_of_mem_Icc_right ⟨le_rfl, by norm_num⟩

/-- Distance from `fourPtOne` to any point $y$ equals $(1 - y)^2$. -/
@[simp] lemma fourPointIntervalDist_fourPtOne_left (y : FourPointIntervalSpace) :
    fourPointIntervalDist fourPtOne y = (1 - (y : ℝ)) ^ 2 :=
  fourPointIntervalDist_of_mem_Icc_left ⟨by norm_num, le_rfl⟩

/-- Distance from any point $x$ to `fourPtOne` equals $(x - 1)^2$. -/
@[simp] lemma fourPointIntervalDist_fourPtOne_right (x : FourPointIntervalSpace) :
    fourPointIntervalDist x fourPtOne = ((x : ℝ) - 1) ^ 2 :=
  fourPointIntervalDist_of_mem_Icc_right ⟨by norm_num, le_rfl⟩

/-! ### Rectangular $b$-Metric ($s = 3$), Completeness, and Strict Hierarchy Separations -/

private lemma fourPointIntervalDist_nonneg (x y : FourPointIntervalSpace) :
    0 ≤ fourPointIntervalDist x y := by
  rw [fourPointIntervalDist_def]; split_ifs <;> positivity

private lemma fourPointIntervalDist_eq_zero_iff (x y : FourPointIntervalSpace) :
    fourPointIntervalDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ fourPointIntervalDist_self x⟩
  by_contra hne
  rw [fourPointIntervalDist_def] at h
  split_ifs at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact hne (Subtype.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h)))

private lemma fourPoint_discrete_le_half {x y : FourPointIntervalSpace}
    (hx : (x : ℝ) ∈ fourPointDiscreteSet) (hy : (y : ℝ) ∈ fourPointDiscreteSet) :
    fourPointIntervalDist x y ≤ 1 / 2 := by
  rcases mem_fourPointDiscreteSet_eq_cases hx with rfl | rfl | rfl | rfl <;>
    rcases mem_fourPointDiscreteSet_eq_cases hy with rfl | rfl | rfl | rfl <;> norm_num

private lemma nine_hundredths_le_dist_of_discrete_Icc {a b : FourPointIntervalSpace}
    (ha : (a : ℝ) ∈ fourPointDiscreteSet) (hb : (b : ℝ) ∈ Set.Icc (1 / 2) 1) :
    9 / 100 ≤ fourPointIntervalDist a b := by
  rw [fourPointIntervalDist_of_mem_Icc_right hb]
  have hale : (a : ℝ) ≤ 1 / 5 := by
    rcases mem_fourPointDiscreteSet_eq_cases ha with rfl | rfl | rfl | rfl <;> norm_num
  have hsub : 3 / 10 ≤ (b : ℝ) - (a : ℝ) := by linarith [hb.1]
  nlinarith

private lemma fourPoint_discrete_ge_twentieth {x y : FourPointIntervalSpace}
    (hx : (x : ℝ) ∈ fourPointDiscreteSet) (hxy : x ≠ y) :
    1 / 20 ≤ fourPointIntervalDist x y := by
  rcases y.2 with hy | hy
  · rcases mem_fourPointDiscreteSet_eq_cases hx with rfl | rfl | rfl | rfl <;>
      rcases mem_fourPointDiscreteSet_eq_cases hy with rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hxy | norm_num
  · linarith [nine_hundredths_le_dist_of_discrete_Icc hx hy]

/-- Squared Euclidean distance on $\mathbb{R}$ is everywhere bounded above by
`fourPointIntervalDist`. -/
theorem sq_sub_le_fourPointIntervalDist (x y : FourPointIntervalSpace) :
    ((x : ℝ) - (y : ℝ)) ^ 2 ≤ fourPointIntervalDist x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  rcases x.2 with hx | hx
  · rcases y.2 with hy | hy
    · have hxle : (x : ℝ) ≤ 1 / 5 := by
        rcases mem_fourPointDiscreteSet_eq_cases hx with rfl | rfl | rfl | rfl <;> norm_num
      have hyle : (y : ℝ) ≤ 1 / 5 := by
        rcases mem_fourPointDiscreteSet_eq_cases hy with rfl | rfl | rfl | rfl <;> norm_num
      have habs : |(x : ℝ) - (y : ℝ)| ≤ 1 / 5 :=
        abs_le.mpr ⟨by linarith [coe_nonneg_fourPoint x], by linarith [coe_nonneg_fourPoint y]⟩
      have hsq : ((x : ℝ) - (y : ℝ)) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith [fourPoint_discrete_ge_twentieth hx hxy]
    · rw [fourPointIntervalDist_of_mem_Icc_right hy]
  · rw [fourPointIntervalDist_of_mem_Icc_left hx]

private lemma fourPoint_discrete_rect_sum {x y u v : FourPointIntervalSpace}
    (hx : (x : ℝ) ∈ fourPointDiscreteSet) (hy : (y : ℝ) ∈ fourPointDiscreteSet)
    (hu : (u : ℝ) ∈ fourPointDiscreteSet) (hv : (v : ℝ) ∈ fourPointDiscreteSet)
    (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (huv : u ≠ v) :
    1 / 6 ≤ fourPointIntervalDist x u + fourPointIntervalDist u v + fourPointIntervalDist v y := by
  rcases mem_fourPointDiscreteSet_eq_cases hx with rfl | rfl | rfl | rfl
  all_goals rcases mem_fourPointDiscreteSet_eq_cases hy with rfl | rfl | rfl | rfl
  all_goals try exact absurd rfl hxy
  all_goals rcases mem_fourPointDiscreteSet_eq_cases hu with rfl | rfl | rfl | rfl
  all_goals try exact absurd rfl hux
  all_goals try exact absurd rfl huy
  all_goals rcases mem_fourPointDiscreteSet_eq_cases hv with rfl | rfl | rfl | rfl
  all_goals first | exact absurd rfl hvx | exact absurd rfl hvy | exact absurd rfl huv | norm_num

private lemma rect_three_of_sq_sub {x y u v : FourPointIntervalSpace}
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (huv : u ≠ v) :
    ((x : ℝ) - (y : ℝ)) ^ 2 ≤
      3 * (fourPointIntervalDist x u + fourPointIntervalDist u v + fourPointIntervalDist v y) := by
  have hsq := BRectangularMetric.isRectangularBMetric_three_sqDist.rect
    (x := (x : ℝ)) (y := (y : ℝ)) (u := (u : ℝ)) (v := (v : ℝ))
    (fun h ↦ hux (Subtype.ext h)) (fun h ↦ huy (Subtype.ext h))
    (fun h ↦ hvx (Subtype.ext h)) (fun h ↦ hvy (Subtype.ext h))
    (fun h ↦ huv (Subtype.ext h))
  simp only [BMetric.sqDist_apply] at hsq
  linarith [sq_sub_le_fourPointIntervalDist x u, sq_sub_le_fourPointIntervalDist u v,
    sq_sub_le_fourPointIntervalDist v y]

/-- `(FourPointIntervalSpace, fourPointIntervalDist)` is a rectangular $b$-metric space with
coefficient $s = 3$. -/
theorem isRectangularBMetric_fourPointIntervalDist :
    BRectangularMetric.IsRectangularBMetric 3 fourPointIntervalDist := by
  rw [BRectangularMetric.isRectangularBMetric_iff_pairwise_ne]
  refine ⟨by norm_num, fourPointIntervalDist_nonneg, fourPointIntervalDist_eq_zero_iff,
    fourPointIntervalDist_symm, fun x y u v hxy hux huy hvx hvy huv ↦ ?_⟩
  rcases x.2 with hx | hx
  · rcases y.2 with hy | hy
    · have hdxy : fourPointIntervalDist x y ≤ 1 / 2 := fourPoint_discrete_le_half hx hy
      rcases u.2 with hu | hu <;> rcases v.2 with hv | hv
      · linarith [fourPoint_discrete_rect_sum hx hy hu hv hxy hux huy hvx hvy huv]
      · have h1 := fourPoint_discrete_ge_twentieth hx hux.symm
        have h2 := nine_hundredths_le_dist_of_discrete_Icc hu hv
        have h3 : 9 / 100 ≤ fourPointIntervalDist v y := by
          rw [fourPointIntervalDist_symm]; exact nine_hundredths_le_dist_of_discrete_Icc hy hv
        linarith
      · have h1 := nine_hundredths_le_dist_of_discrete_Icc hx hu
        have h2 : 9 / 100 ≤ fourPointIntervalDist u v := by
          rw [fourPointIntervalDist_symm]; exact nine_hundredths_le_dist_of_discrete_Icc hv hu
        have h3 := fourPoint_discrete_ge_twentieth hy hvy.symm
        rw [fourPointIntervalDist_symm y v] at h3
        linarith
      · have h1 := nine_hundredths_le_dist_of_discrete_Icc hx hu
        have h3 : 9 / 100 ≤ fourPointIntervalDist v y := by
          rw [fourPointIntervalDist_symm]; exact nine_hundredths_le_dist_of_discrete_Icc hy hv
        rw [fourPointIntervalDist_of_mem_Icc_right hu] at h1
        rw [fourPointIntervalDist_of_mem_Icc_left hv] at h3
        rw [fourPointIntervalDist_of_mem_Icc_right hu, fourPointIntervalDist_of_mem_Icc_left hv]
        have h2 : 0 ≤ fourPointIntervalDist u v := fourPointIntervalDist_nonneg u v
        have hsq_le : ∀ {a b : FourPointIntervalSpace},
            (a : ℝ) ∈ fourPointDiscreteSet → a ≠ fourPtFifth → (b : ℝ) ∈ Set.Icc (1 / 2) 1 →
            49 / 324 ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := fun {a b} ha hne hb ↦ by
          have hale : (a : ℝ) ≤ 1 / 9 := by
            rcases mem_fourPointDiscreteSet_eq_cases ha with rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hne | norm_num
          have hsub : 7 / 18 ≤ (b : ℝ) - (a : ℝ) := by linarith [hb.1]
          nlinarith
        by_cases hx5 : x = fourPtFifth
        · have hy49 := hsq_le hy (fun h ↦ hxy (hx5.trans h.symm)) hv
          have : ((v : ℝ) - (y : ℝ)) ^ 2 = ((y : ℝ) - (v : ℝ)) ^ 2 := by ring
          linarith
        · have hx49 := hsq_le hx hx5 hu
          linarith
    · rw [fourPointIntervalDist_of_mem_Icc_right hy]
      exact rect_three_of_sq_sub hux huy hvx hvy huv
  · rw [fourPointIntervalDist_of_mem_Icc_left hx]
    exact rect_three_of_sq_sub hux huy hvx hvy huv

/-- Convergence with respect to `fourPointIntervalDist` implies Euclidean convergence of the
underlying real coordinates. -/
theorem tendsto_coe_of_convergesTo_fourPointIntervalDist {u : ℕ → FourPointIntervalSpace}
    {x : FourPointIntervalSpace}
    (hu : BRectangularMetric.ConvergesTo fourPointIntervalDist u x) :
    Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 (x : ℝ)) := by
  have hsq : Tendsto (fun n ↦ ((u n : ℝ) - (x : ℝ)) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ sq_sub_le_fourPointIntervalDist (u n) x) hu
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε
  rcases hsq (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
  rw [Real.dist_eq]
  exact (abs_of_pos hε) ▸ sq_lt_sq.mp hlt

private lemma eq_of_fourPointIntervalDist_lt_of_mem_discrete {a b : FourPointIntervalSpace}
    (ha : (a : ℝ) ∈ fourPointDiscreteSet) (hlt : fourPointIntervalDist a b < 1 / 25) :
    a = b := by
  by_contra hne
  linarith [fourPoint_discrete_ge_twentieth ha hne]

/-- `(FourPointIntervalSpace, fourPointIntervalDist)` is complete. -/
theorem isComplete_fourPointIntervalDist :
    BRectangularMetric.IsComplete fourPointIntervalDist := by
  intro u hu
  rcases hu (1 / 25) (by norm_num) with ⟨N, hN⟩
  by_cases hdisc : (u N : ℝ) ∈ fourPointDiscreteSet
  · refine ⟨u N, isRectangularBMetric_fourPointIntervalDist.convergesTo_of_eventually_eq ?_⟩
    exact eventually_atTop.mpr ⟨N, fun n hn ↦
      (eq_of_fourPointIntervalDist_lt_of_mem_discrete hdisc (hN N le_rfl n hn)).symm⟩
  · have hIcc : ∀ n ≥ N, (u n : ℝ) ∈ Set.Icc (1 / 2) 1 := fun n hn ↦ by
      rcases (u n).2 with hun | hun
      · exfalso
        have heq := eq_of_fourPointIntervalDist_lt_of_mem_discrete hun (hN n hn N le_rfl)
        exact hdisc (heq ▸ hun)
      · exact hun
    have hcauchy : CauchySeq (fun n ↦ (u n : ℝ)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases hu (ε ^ 2) (sq_pos_of_pos hε) with ⟨M, hM⟩
      refine ⟨M, fun m hm n hn ↦ ?_⟩
      have hsq : ((u m : ℝ) - (u n : ℝ)) ^ 2 < ε ^ 2 :=
        (sq_sub_le_fourPointIntervalDist (u m) (u n)).trans_lt (hM m hm n hn)
      rw [Real.dist_eq]
      exact (abs_of_pos hε) ▸ sq_lt_sq.mp hsq
    rcases cauchySeq_tendsto_of_complete hcauchy with ⟨L, hL⟩
    have hmem : L ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto hL (eventually_atTop.mpr ⟨N, hIcc⟩)
    refine ⟨⟨L, Or.inr hmem⟩, ?_⟩
    rw [BRectangularMetric.convergesTo_iff]
    have hsub : Tendsto (fun n ↦ ((u n : ℝ) - L) ^ 2) atTop (𝓝 0) := by
      simpa using (hL.sub_const L).pow 2
    exact hsub.congr fun n ↦ (fourPointIntervalDist_of_mem_Icc_right (x := u n)
      (y := ⟨L, Or.inr hmem⟩) hmem).symm

/-- Explicit triangle inequality gap $d(1/5, 1/16) + d(1/16, 1/9) = 3/20 < 1/2 = d(1/5, 1/9)$. -/
theorem fourPointIntervalDist_triangle_gap :
    fourPointIntervalDist fourPtFifth fourPtSixteenth +
        fourPointIntervalDist fourPtSixteenth fourPtNinth <
      fourPointIntervalDist fourPtFifth fourPtNinth := by
  simp; norm_num

/-- `fourPointIntervalDist` fails the ordinary three-point metric triangle inequality. -/
theorem not_triangle_fourPointIntervalDist :
    ¬ ∀ x y z : FourPointIntervalSpace,
      fourPointIntervalDist x y ≤ fourPointIntervalDist x z + fourPointIntervalDist z y :=
  fun h ↦ not_lt_of_ge (h fourPtFifth fourPtNinth fourPtSixteenth)
    fourPointIntervalDist_triangle_gap

/-- `(FourPointIntervalSpace, fourPointIntervalDist)` is not a metric space (i.e. fails
`BMetric.IsBMetric 1`). -/
theorem not_isBMetric_one_fourPointIntervalDist :
    ¬ BMetric.IsBMetric 1 fourPointIntervalDist := fun h ↦
  not_triangle_fourPointIntervalDist fun x y z ↦ by simpa using h.triangle x y z

/-- `(FourPointIntervalSpace, fourPointIntervalDist)` is not a $b$-metric space with constant
$s = 3$ (since $1/2 > 3 (1/10 + 1/20) = 9/20$). -/
theorem not_isBMetric_three_fourPointIntervalDist :
    ¬ BMetric.IsBMetric 3 fourPointIntervalDist := by
  intro h
  have htri := h.triangle fourPtFifth fourPtNinth fourPtSixteenth
  simp at htri
  norm_num at htri

/-- Without the endpoint exclusions $u, v \notin \{x, y\}$, the $s = 3$ rectangular inequality fails
at $x = 1/5$, $y = 1/9$, $u = 1/16$, $v = 1/9$ ($1/2 > 9/20$). -/
theorem not_forall_ne_rect_fourPointIntervalDist :
    ¬ ∀ x y u v : FourPointIntervalSpace, u ≠ v →
      fourPointIntervalDist x y ≤
        3 * (fourPointIntervalDist x u + fourPointIntervalDist u v +
          fourPointIntervalDist v y) := by
  intro h
  have hne : fourPtSixteenth ≠ fourPtNinth := by norm_num [Subtype.ext_iff]
  have hle := h fourPtFifth fourPtNinth fourPtSixteenth fourPtNinth hne
  simp at hle
  norm_num at hle

/-- `(FourPointIntervalSpace, fourPointIntervalDist)` is not a Branciari rectangular metric space
(since $d(1/5, 1/9) = 1/2 > 1/4 = d(1/5, 1/16) + d(1/16, 0) + d(0, 1/9)$). -/
theorem not_isRectangularMetric_fourPointIntervalDist :
    ¬ RectangularMetric.IsRectangularMetric fourPointIntervalDist := by
  intro h
  have hrect := h.rect (x := fourPtFifth) (y := fourPtNinth)
    (w := fourPtSixteenth) (z := fourPtZero)
    (by norm_num [Subtype.ext_iff]) (by norm_num [Subtype.ext_iff])
    (by norm_num [Subtype.ext_iff]) (by norm_num [Subtype.ext_iff]) (by norm_num [Subtype.ext_iff])
  simp at hrect
  norm_num at hrect

/-! ### Self-Mapping, Potentials, Control Gauges, and Contraction Bounds -/

/-- The step self-mapping sending $[\frac{1}{2}, 1]$ to $1/16$ and $\{0, 1/5, 1/9, 1/16\}$ to
$0$. -/
@[expose] noncomputable def fourPointStepMap
    (x : FourPointIntervalSpace) : FourPointIntervalSpace :=
  if (x : ℝ) ∈ Set.Icc (1 / 2) 1 then fourPtSixteenth else fourPtZero

/-- Definitional unfolding of `fourPointStepMap`. -/
lemma fourPointStepMap_def (x : FourPointIntervalSpace) :
    fourPointStepMap x =
      if (x : ℝ) ∈ Set.Icc (1 / 2) 1 then fourPtSixteenth else fourPtZero := rfl

/-- Evaluation of `fourPointStepMap` on $[\frac{1}{2}, 1]$. -/
@[grind =]
lemma fourPointStepMap_of_mem_Icc {x : FourPointIntervalSpace}
    (hx : (x : ℝ) ∈ Set.Icc (1 / 2) 1) :
    fourPointStepMap x = fourPtSixteenth := by
  rw [fourPointStepMap_def]
  split_ifs
  rfl

/-- Evaluation of `fourPointStepMap` on `{0, 1 / 5, 1 / 9, 1 / 16}`. -/
@[grind =]
lemma fourPointStepMap_of_mem_discrete {x : FourPointIntervalSpace}
    (hx : (x : ℝ) ∈ fourPointDiscreteSet) :
    fourPointStepMap x = fourPtZero := by
  rw [fourPointStepMap_def]
  split_ifs with h
  · exact absurd h (not_mem_Icc_of_mem_fourPointDiscreteSet hx)
  · rfl

/-- Evaluation of `fourPointStepMap` at `fourPtZero`. -/
@[simp] lemma fourPointStepMap_fourPtZero : fourPointStepMap fourPtZero = fourPtZero :=
  fourPointStepMap_of_mem_discrete (by simp)

/-- Evaluation of `fourPointStepMap` at `fourPtFifth`. -/
@[simp] lemma fourPointStepMap_fourPtFifth : fourPointStepMap fourPtFifth = fourPtZero :=
  fourPointStepMap_of_mem_discrete (by simp)

/-- Evaluation of `fourPointStepMap` at `fourPtNinth`. -/
@[simp] lemma fourPointStepMap_fourPtNinth : fourPointStepMap fourPtNinth = fourPtZero :=
  fourPointStepMap_of_mem_discrete (by simp)

/-- Evaluation of `fourPointStepMap` at `fourPtSixteenth`. -/
@[simp] lemma fourPointStepMap_fourPtSixteenth : fourPointStepMap fourPtSixteenth = fourPtZero :=
  fourPointStepMap_of_mem_discrete (by simp)

/-- Evaluation of `fourPointStepMap` at `fourPtHalf`. -/
@[simp] lemma fourPointStepMap_fourPtHalf : fourPointStepMap fourPtHalf = fourPtSixteenth :=
  fourPointStepMap_of_mem_Icc ⟨le_rfl, by norm_num⟩

/-- Evaluation of `fourPointStepMap` at `fourPtOne`. -/
@[simp] lemma fourPointStepMap_fourPtOne : fourPointStepMap fourPtOne = fourPtSixteenth :=
  fourPointStepMap_of_mem_Icc ⟨by norm_num, le_rfl⟩

/-- `fourPointStepMap` is not injective. -/
theorem not_injective_fourPointStepMap : ¬ Function.Injective fourPointStepMap := by
  intro hinj
  have heq : fourPointStepMap fourPtZero = fourPointStepMap fourPtFifth := by simp
  have hne : fourPtZero ≠ fourPtFifth := by norm_num [Subtype.ext_iff]
  exact hne (hinj heq)

/-- The unique fixed point of `fourPointStepMap` on `FourPointIntervalSpace` is `fourPtZero`. -/
theorem fourPointStepMap_eq_self_iff {x : FourPointIntervalSpace} :
    fourPointStepMap x = x ↔ x = fourPtZero := by
  constructor
  · intro h
    rcases x.2 with hx | hx
    · rw [fourPointStepMap_of_mem_discrete hx] at h; exact h.symm
    · rw [fourPointStepMap_of_mem_Icc hx] at h
      exfalso
      have hval : (1 / 16 : ℝ) = (x : ℝ) := congrArg Subtype.val h
      linarith [hx.1]
  · rintro rfl; simp

/-- The piecewise potential function $\varphi(t) = t$ for $t \le 1$ and $2t$ for $t > 1$,
evaluated on `FourPointIntervalSpace`. -/
@[expose] noncomputable def fourPointPotential (x : FourPointIntervalSpace) : ℝ :=
  if (x : ℝ) ≤ 1 then (x : ℝ) else 2 * (x : ℝ)

/-- Definitional unfolding of `fourPointPotential`. -/
lemma fourPointPotential_def (x : FourPointIntervalSpace) :
    fourPointPotential x = if (x : ℝ) ≤ 1 then (x : ℝ) else 2 * (x : ℝ) := rfl

/-- On `FourPointIntervalSpace`, `fourPointPotential x` coincides with the real coordinate
`(x : ℝ)`. -/
@[simp, grind =]
lemma fourPointPotential_eq_coe (x : FourPointIntervalSpace) :
    fourPointPotential x = (x : ℝ) := by
  rw [fourPointPotential_def]
  split_ifs with h
  · rfl
  · exact absurd (coe_le_one_fourPoint x) h

/-- `fourPointPotential` is nonnegative everywhere on `FourPointIntervalSpace`. -/
theorem fourPointPotential_nonneg (x : FourPointIntervalSpace) : 0 ≤ fourPointPotential x := by
  rw [fourPointPotential_eq_coe]
  exact coe_nonneg_fourPoint x

/-- `fourPointPotential` is sequentially lower semicontinuous with respect to
`fourPointIntervalDist`. -/
theorem isSeqLowerSemicontinuous_fourPointPotential :
    BRectangularMetric.IsSeqLowerSemicontinuous fourPointIntervalDist fourPointPotential := by
  refine ⟨fourPointPotential_nonneg, fun x u hu ↦ ?_⟩
  have hcoe : Tendsto (fun n ↦ (fourPointPotential (u n) : EReal)) atTop
      (𝓝 (fourPointPotential x : EReal)) := by
    simpa [fourPointPotential_eq_coe] using
      EReal.tendsto_coe.mpr (tendsto_coe_of_convergesTo_fourPointIntervalDist hu)
  rw [hcoe.liminf_eq]

/-- The scaled potential $x \mapsto 16 x$ is sequentially lower semicontinuous with respect to
`fourPointIntervalDist`. -/
theorem isSeqLowerSemicontinuous_fourPointScaledPotential :
    BRectangularMetric.IsSeqLowerSemicontinuous fourPointIntervalDist
      (fun x ↦ 16 * (x : ℝ)) := by
  refine ⟨fun x ↦ mul_nonneg (by norm_num) (coe_nonneg_fourPoint x), fun x u hu ↦ ?_⟩
  have hcoe : Tendsto (fun n ↦ ((16 * (u n : ℝ) : ℝ) : EReal)) atTop
      (𝓝 ((16 * (x : ℝ) : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr
      (tendsto_const_nhds.mul (tendsto_coe_of_convergesTo_fourPointIntervalDist hu))
  rw [hcoe.liminf_eq]

/-- Piecewise linear control gauge $\phi(t) = t / 16$ for $t \le 1$ and $t / 8$ for $t > 1$. -/
@[expose] noncomputable def piecewiseSixteenthGauge (t : ℝ) : ℝ :=
  if t ≤ 1 then t / 16 else t / 8

/-- Definitional unfolding of `piecewiseSixteenthGauge`. -/
lemma piecewiseSixteenthGauge_def (t : ℝ) :
    piecewiseSixteenthGauge t = if t ≤ 1 then t / 16 else t / 8 := rfl

/-- Evaluation of `piecewiseSixteenthGauge` for $t \le 1$. -/
lemma piecewiseSixteenthGauge_of_le_one {t : ℝ} (ht : t ≤ 1) :
    piecewiseSixteenthGauge t = t / 16 := by
  rw [piecewiseSixteenthGauge_def]
  split_ifs
  rfl

/-- Evaluation of `piecewiseSixteenthGauge` for $t > 1$. -/
lemma piecewiseSixteenthGauge_of_one_lt {t : ℝ} (ht : 1 < t) :
    piecewiseSixteenthGauge t = t / 8 := by
  rw [piecewiseSixteenthGauge_def]
  split_ifs with h
  · exact absurd ht (not_lt_of_ge h)
  · rfl

/-- Value of `piecewiseSixteenthGauge` at $0$. -/
@[simp] lemma piecewiseSixteenthGauge_zero : piecewiseSixteenthGauge 0 = 0 := by
  rw [piecewiseSixteenthGauge_of_le_one (by norm_num)]; norm_num

/-- Value of `piecewiseSixteenthGauge` at $1$. -/
@[simp] lemma piecewiseSixteenthGauge_one : piecewiseSixteenthGauge 1 = 1 / 16 := by
  rw [piecewiseSixteenthGauge_of_le_one le_rfl]

/-- `piecewiseSixteenthGauge` maps $[0, \infty)$ into $[0, \infty)$. -/
theorem mapsTo_piecewiseSixteenthGauge :
    Set.MapsTo piecewiseSixteenthGauge (Set.Ici 0) (Set.Ici 0) := by
  intro t (ht : 0 ≤ t)
  rw [Set.mem_Ici, piecewiseSixteenthGauge_def]
  split_ifs <;> linarith

/-- Zero characterization of `piecewiseSixteenthGauge` on $[0, \infty)$. -/
theorem piecewiseSixteenthGauge_eq_zero_iff {t : ℝ} (ht : 0 ≤ t) :
    piecewiseSixteenthGauge t = 0 ↔ t = 0 := by
  rw [piecewiseSixteenthGauge_def]
  split_ifs with h1 <;> constructor <;> intro h <;> linarith

/-- `piecewiseSixteenthGauge` is lower semicontinuous on $[0, \infty)$. -/
theorem lowerSemicontinuousOn_piecewiseSixteenthGauge :
    LowerSemicontinuousOn piecewiseSixteenthGauge (Set.Ici 0) := by
  intro x _ y hy
  rcases lt_trichotomy x 1 with hx | rfl | hx
  · rw [piecewiseSixteenthGauge_of_le_one hx.le] at hy
    have hmem : Set.Ioo (16 * y) 1 ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨by linarith, hx⟩
    filter_upwards [nhdsWithin_le_nhds hmem] with z ⟨_, hz2⟩
    rw [piecewiseSixteenthGauge_of_le_one hz2.le]; linarith
  · rw [piecewiseSixteenthGauge_one] at hy
    have hmem : Set.Ioi (16 * y) ∈ 𝓝 (1 : ℝ) :=
      isOpen_Ioi.mem_nhds (by linarith : 16 * y < 1)
    filter_upwards [nhdsWithin_le_nhds hmem] with z (hz : 16 * y < z)
    rcases le_or_gt z 1 with hz1 | hz1
    · rw [piecewiseSixteenthGauge_of_le_one hz1]; linarith
    · rw [piecewiseSixteenthGauge_of_one_lt hz1]; linarith
  · rw [piecewiseSixteenthGauge_of_one_lt hx] at hy
    have hmem : Set.Ioi (max 1 (8 * y)) ∈ 𝓝 x :=
      isOpen_Ioi.mem_nhds (max_lt hx (by linarith : 8 * y < x))
    filter_upwards [nhdsWithin_le_nhds hmem] with z hz
    have hz1 : 1 < z := (le_max_left 1 (8 * y)).trans_lt hz
    have hz2 : 8 * y < z := (le_max_right 1 (8 * y)).trans_lt hz
    rw [piecewiseSixteenthGauge_of_one_lt hz1]; linarith

/-- `piecewiseSixteenthGauge` is discontinuous at $t = 1$ (jumping from $1 / 16$ to $1 / 8$). -/
theorem not_continuousAt_piecewiseSixteenthGauge_one :
    ¬ ContinuousAt piecewiseSixteenthGauge 1 := by
  intro hcont
  let u : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have hu_tend : Tendsto u atTop (𝓝 1) := by
    simpa only [u, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hf_tend : Tendsto (fun n ↦ piecewiseSixteenthGauge (u n)) atTop
      (𝓝 (piecewiseSixteenthGauge 1)) := hcont.tendsto.comp hu_tend
  have hval : (fun n : ℕ ↦ piecewiseSixteenthGauge (u n)) = fun n ↦ u n / 8 := by
    ext n; exact piecewiseSixteenthGauge_of_one_lt (lt_add_of_pos_right 1 (by positivity))
  have hlim : Tendsto (fun n ↦ u n / 8) atTop (𝓝 (1 / 8)) := hu_tend.div_const 8
  rw [hval, piecewiseSixteenthGauge_one] at hf_tend
  have heq : (1 / 8 : ℝ) = 1 / 16 := tendsto_nhds_unique hlim hf_tend
  norm_num at heq

/-- `piecewiseSixteenthGauge` is not continuous on $[0, \infty)$. -/
theorem not_continuousOn_piecewiseSixteenthGauge :
    ¬ ContinuousOn piecewiseSixteenthGauge (Set.Ici 0) :=
  fun hcont ↦ not_continuousAt_piecewiseSixteenthGauge_one
    (hcont.continuousAt (Ici_mem_nhds zero_lt_one))

/-- Because of its discontinuity at $t = 1$, `piecewiseSixteenthGauge` is not an Ansari control
function in $\Phi_u$. -/
theorem not_isAnsariControlFun_piecewiseSixteenthGauge :
    ¬ IsAnsariControlFun piecewiseSixteenthGauge :=
  fun h ↦ not_continuousOn_piecewiseSixteenthGauge h.continuousOn

/-- Continuous linear control gauge $t \mapsto t / 16$. -/
@[expose] noncomputable def linearSixteenthGauge (t : ℝ) : ℝ := t / 16

/-- Definitional unfolding of `linearSixteenthGauge`. -/
lemma linearSixteenthGauge_def : linearSixteenthGauge = fun t : ℝ ↦ t / 16 := rfl

/-- Pointwise evaluation formula for `linearSixteenthGauge`. -/
@[simp, grind =]
lemma linearSixteenthGauge_apply (t : ℝ) : linearSixteenthGauge t = t / 16 := rfl

/-- `linearSixteenthGauge` is an altering distance function in $\Phi$. -/
theorem isAlteringDistanceFun_linearSixteenthGauge :
    IsAlteringDistanceFun linearSixteenthGauge :=
  (isAlteringDistanceFun_const_mul (by norm_num : (0 : ℝ) < 1 / 16)).congr fun t _ ↦ by
    dsimp only [linearSixteenthGauge_apply]; ring

/-- `linearSixteenthGauge` is an Ansari control function in $\Phi_u$. -/
theorem isAnsariControlFun_linearSixteenthGauge :
    IsAnsariControlFun linearSixteenthGauge :=
  isAlteringDistanceFun_linearSixteenthGauge.isAnsariControlFun

/-- `linearSixteenthGauge` is pointwise bounded above by `piecewiseSixteenthGauge` on
$[0, \infty)$. -/
theorem linearSixteenthGauge_le_piecewiseSixteenthGauge {t : ℝ} (_ht : 0 ≤ t) :
    linearSixteenthGauge t ≤ piecewiseSixteenthGauge t := by
  rw [linearSixteenthGauge_apply, piecewiseSixteenthGauge_def]
  split_ifs <;> linarith

/-- Altering distance gauge $t \mapsto 3 t / 2$. -/
@[expose] noncomputable def threeHalvesGauge (t : ℝ) : ℝ := 3 * t / 2

/-- Definitional unfolding of `threeHalvesGauge`. -/
lemma threeHalvesGauge_def : threeHalvesGauge = fun t : ℝ ↦ 3 * t / 2 := rfl

/-- Pointwise evaluation formula for `threeHalvesGauge`. -/
@[simp, grind =]
lemma threeHalvesGauge_apply (t : ℝ) : threeHalvesGauge t = 3 * t / 2 := rfl

/-- `threeHalvesGauge` is an altering distance function in $\Phi$. -/
theorem isAlteringDistanceFun_threeHalvesGauge : IsAlteringDistanceFun threeHalvesGauge :=
  (isAlteringDistanceFun_const_mul (by norm_num : (0 : ℝ) < 3 / 2)).congr fun t _ ↦ by
    dsimp only [threeHalvesGauge_apply]; ring

private lemma eleven_eighths_mul_le_sub_piecewise {M : ℝ} (hM : 0 ≤ M) :
    11 / 8 * M ≤ threeHalvesGauge M - piecewiseSixteenthGauge M := by
  rw [threeHalvesGauge_apply, piecewiseSixteenthGauge_def]
  split_ifs <;> linarith

private lemma self_step_lower_bound_of_mem_Icc {z : FourPointIntervalSpace}
    (hz : (z : ℝ) ∈ Set.Icc (1 / 2) 1) :
    193 / 256 ≤ fourPointIntervalDist z (fourPointStepMap z) +
      fourPointPotential z + fourPointPotential (fourPointStepMap z) := by
  rw [fourPointStepMap_of_mem_Icc hz, fourPointIntervalDist_of_mem_Icc_left hz,
    coe_fourPtSixteenth, fourPointPotential_eq_coe, fourPointPotential_eq_coe, coe_fourPtSixteenth]
  have h1 : 7 / 16 ≤ (z : ℝ) - 1 / 16 := by linarith [hz.1]
  nlinarith [hz.1]

/-- Pointwise weak-contraction bound for `fourPointStepMap` with `threeHalvesGauge`,
`piecewiseSixteenthGauge`, and `fourPointPotential` on `(FourPointIntervalSpace,
fourPointIntervalDist)` with coefficient $s = 3$. -/
theorem fourPointStepMap_contraction_piecewise (x y : FourPointIntervalSpace) :
    let M := max (fourPointIntervalDist x y + fourPointPotential x + fourPointPotential y)
      (max (fourPointIntervalDist x (fourPointStepMap x) +
          fourPointPotential x + fourPointPotential (fourPointStepMap x))
        (fourPointIntervalDist y (fourPointStepMap y) +
          fourPointPotential y + fourPointPotential (fourPointStepMap y)))
    threeHalvesGauge (3 ^ 2 * fourPointIntervalDist (fourPointStepMap x) (fourPointStepMap y) +
        fourPointPotential (fourPointStepMap x) + fourPointPotential (fourPointStepMap y)) ≤
      threeHalvesGauge M - piecewiseSixteenthGauge M := by
  intro M
  have hM0 : 0 ≤ M := (add_nonneg (add_nonneg (fourPointIntervalDist_nonneg x y)
    (fourPointPotential_nonneg x)) (fourPointPotential_nonneg y)).trans (le_max_left _ _)
  have hRHS := eleven_eighths_mul_le_sub_piecewise hM0
  rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
  · rw [fourPointStepMap_of_mem_discrete hx, fourPointStepMap_of_mem_discrete hy]
    simp only [fourPointIntervalDist_self, mul_zero, fourPointPotential_eq_coe, coe_fourPtZero,
      add_zero, threeHalvesGauge_apply]
    rw [threeHalvesGauge_apply] at hRHS
    have h0 : (0 : ℝ) ≤ 11 / 8 * M := by positivity
    linarith
  · have hM_ge : 193 / 256 ≤ M :=
      (self_step_lower_bound_of_mem_Icc hy).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [fourPointStepMap_of_mem_discrete hx, fourPointStepMap_of_mem_Icc hy,
      fourPointIntervalDist_fourPtZero_fourPtSixteenth, fourPointPotential_eq_coe,
      fourPointPotential_eq_coe, coe_fourPtZero, coe_fourPtSixteenth, threeHalvesGauge_apply]
    linarith
  · have hM_ge : 193 / 256 ≤ M :=
      (self_step_lower_bound_of_mem_Icc hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [fourPointStepMap_of_mem_Icc hx, fourPointStepMap_of_mem_discrete hy,
      fourPointIntervalDist_fourPtSixteenth_fourPtZero, fourPointPotential_eq_coe,
      fourPointPotential_eq_coe, coe_fourPtZero, coe_fourPtSixteenth, threeHalvesGauge_apply]
    linarith
  · have hM_ge : 193 / 256 ≤ M :=
      (self_step_lower_bound_of_mem_Icc hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [fourPointStepMap_of_mem_Icc hx, fourPointStepMap_of_mem_Icc hy,
      fourPointIntervalDist_self, fourPointPotential_eq_coe, coe_fourPtSixteenth,
      threeHalvesGauge_apply]
    linarith

/-- Pointwise weak-contraction bound for `fourPointStepMap` with the continuous Ansari control
function `linearSixteenthGauge` replacing the discontinuous `piecewiseSixteenthGauge`. -/
theorem fourPointStepMap_contraction_linear (x y : FourPointIntervalSpace) :
    let M := max (fourPointIntervalDist x y + fourPointPotential x + fourPointPotential y)
      (max (fourPointIntervalDist x (fourPointStepMap x) +
          fourPointPotential x + fourPointPotential (fourPointStepMap x))
        (fourPointIntervalDist y (fourPointStepMap y) +
          fourPointPotential y + fourPointPotential (fourPointStepMap y)))
    threeHalvesGauge (3 ^ 2 * fourPointIntervalDist (fourPointStepMap x) (fourPointStepMap y) +
        fourPointPotential (fourPointStepMap x) + fourPointPotential (fourPointStepMap y)) ≤
      threeHalvesGauge M - linearSixteenthGauge M := by
  intro M
  have hM0 : 0 ≤ M := (add_nonneg (add_nonneg (fourPointIntervalDist_nonneg x y)
    (fourPointPotential_nonneg x)) (fourPointPotential_nonneg y)).trans (le_max_left _ _)
  have hle := fourPointStepMap_contraction_piecewise x y
  dsimp only at hle
  linarith [linearSixteenthGauge_le_piecewiseSixteenthGauge hM0]

/-- Non-monotone convex contraction bound on `(FourPointIntervalSpace, fourPointIntervalDist)` for
`fourPointStepMap` with scaled potential $16 x$, equal weights $(1, 1, 1)$, Ansari's piecewise
altering distance gauge `ansariSqrtSqGauge`, Ansari control $t \mapsto t^2 / 2$, and $C$-class
function $(s, t) \mapsto s - t$. -/
theorem fourPointStepMap_convex_contraction_nonMonotone (x y : FourPointIntervalSpace) :
    let φ₀ : FourPointIntervalSpace → ℝ := fun z ↦ 16 * (z : ℝ)
    let M := (1 * (fourPointIntervalDist x y + φ₀ x + φ₀ y) +
        1 * (fourPointIntervalDist x (fourPointStepMap x) + φ₀ x + φ₀ (fourPointStepMap x)) +
        1 * (fourPointIntervalDist y (fourPointStepMap y) + φ₀ y + φ₀ (fourPointStepMap y))) /
      (1 + 1 + 1)
    ansariSqrtSqGauge (3 ^ 2 * fourPointIntervalDist (fourPointStepMap x) (fourPointStepMap y) +
        φ₀ (fourPointStepMap x) + φ₀ (fourPointStepMap y)) ≤
      ansariSqrtSqGauge M - M ^ 2 / 2 := by
  intro φ₀ M
  have hφ₀_nn : ∀ z : FourPointIntervalSpace, 0 ≤ φ₀ z :=
    fun z ↦ mul_nonneg (by norm_num) (coe_nonneg_fourPoint z)
  have hd1 := fourPointIntervalDist_nonneg x y
  have hd2 := fourPointIntervalDist_nonneg x (fourPointStepMap x)
  have hd3 := fourPointIntervalDist_nonneg y (fourPointStepMap y)
  have hp1 := hφ₀_nn x; have hp2 := hφ₀_nn y
  have hp3 := hφ₀_nn (fourPointStepMap x); have hp4 := hφ₀_nn (fourPointStepMap y)
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  by_cases hAB : (x : ℝ) ∈ Set.Icc (1 / 2) 1 ∨ (y : ℝ) ∈ Set.Icc (1 / 2) 1
  · have hstep_dist : fourPointIntervalDist (fourPointStepMap x) (fourPointStepMap y) ≤ 1 / 20 := by
      rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
      · rw [fourPointStepMap_of_mem_discrete hx, fourPointStepMap_of_mem_discrete hy]; norm_num
      · rw [fourPointStepMap_of_mem_discrete hx, fourPointStepMap_of_mem_Icc hy]; norm_num
      · rw [fourPointStepMap_of_mem_Icc hx, fourPointStepMap_of_mem_discrete hy]; norm_num
      · rw [fourPointStepMap_of_mem_Icc hx, fourPointStepMap_of_mem_Icc hy]; norm_num
    have hstep_pot : ∀ z : FourPointIntervalSpace, φ₀ (fourPointStepMap z) ≤ 1 := fun z ↦ by
      rcases z.2 with hz | hz
      · rw [fourPointStepMap_of_mem_discrete hz]; norm_num [φ₀]
      · rw [fourPointStepMap_of_mem_Icc hz]; norm_num [φ₀]
    have harg_nn : 0 ≤ 3 ^ 2 * fourPointIntervalDist (fourPointStepMap x) (fourPointStepMap y) +
        φ₀ (fourPointStepMap x) + φ₀ (fourPointStepMap y) := by
      have := fourPointIntervalDist_nonneg (fourPointStepMap x) (fourPointStepMap y); positivity
    have harg_le : 3 ^ 2 * fourPointIntervalDist (fourPointStepMap x) (fourPointStepMap y) +
        φ₀ (fourPointStepMap x) + φ₀ (fourPointStepMap y) ≤ 49 / 20 := by
      linarith [hstep_pot x, hstep_pot y]
    have hLHS_le : ansariSqrtSqGauge
        (3 ^ 2 * fourPointIntervalDist (fourPointStepMap x) (fourPointStepMap y) +
          φ₀ (fourPointStepMap x) + φ₀ (fourPointStepMap y)) ≤ (49 / 20 : ℝ) ^ 2 :=
      (isAlteringDistanceFun_ansariSqrtSqGauge.monotoneOn harg_nn (by norm_num) harg_le).trans_eq
        (ansariSqrtSqGauge_of_one_lt (by norm_num))
    have hM_ge : 16 / 3 ≤ M := by
      dsimp only [M]
      rcases hAB with hx | hy
      · have : 8 ≤ φ₀ x := by dsimp only [φ₀]; linarith [hx.1]
        linarith
      · have : 8 ≤ φ₀ y := by dsimp only [φ₀]; linarith [hy.1]
        linarith
    have hRHS_ge : (128 / 9 : ℝ) ≤ ansariSqrtSqGauge M - M ^ 2 / 2 := by
      rw [ansariSqrtSqGauge_of_one_lt (by linarith)]; nlinarith
    linarith
  · push Not at hAB
    have hx : (x : ℝ) ∈ fourPointDiscreteSet := x.2.resolve_right hAB.1
    have hy : (y : ℝ) ∈ fourPointDiscreteSet := y.2.resolve_right hAB.2
    rw [fourPointStepMap_of_mem_discrete hx, fourPointStepMap_of_mem_discrete hy]
    simp only [fourPointIntervalDist_self, mul_zero, φ₀, coe_fourPtZero, add_zero]
    rw [ansariSqrtSqGauge_of_le_one (by norm_num), Real.sqrt_zero]
    exact sub_nonneg.mpr (half_sq_le_ansariSqrtSqGauge hM0)

end Papers.arxiv_2305_11925
