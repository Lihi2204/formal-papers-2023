module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orestes Bueno, John Cotrina, Yboon García,
   "Existence and uniqueness of maximal elements for preference relations: Variational
   approach", arXiv:2301.12329 (v1), https://arxiv.org/abs/2301.12329v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_12329/README.md.
-/

public import Papers.arxiv_2301_12329.NormalCones
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# The Plastria-Like Normal Cone

This module formalizes Section 4.1 (`main.tex` lines 629–740, `arXiv:2301.12329v1`) of Orestes
Bueno, John Cotrina, and Yboon García, *"Existence and uniqueness of maximal elements for
preference relations: Variational approach"*. It introduces the Plastria-like normal cone
$N_f(x)$ associated with a binary relation $\succeq$ and a bifunction $f$, proves its closedness,
convexity, graph-closedness, zero-membership characterization, and relation to the strict
preference normal cone $N^*(x)$, and specializes these properties to utility-represented relations.

## Main declarations

- `plastriaNormalCone`: the Plastria-like normal cone
  $N_f(x) = \{x^* \in E \mid \forall y \in U_R^s(x),\, \langle x^*, y - x \rangle \le f(x, y)\}$,
  reducing to `prefNormalCone R x` when $f = 0$ (`plastriaNormalCone_zero`), equal to `Set.univ` at
  global maximal elements (`plastriaNormalCone_of_mem_prefMaximalSet_univ`), and closed and convex
  (`isClosed_plastriaNormalCone`, `convex_plastriaNormalCone`).
- `example41Rel`, `example41Func1`, `example41Func2`: explicit calculation of $N_{f_1}(x)$ and
  $N_{f_2}(x)$ on $\mathbb{R}$ showing that $N_f(x)$ need not be a cone
  (`not_cone_plastriaNormalCone_example41Rel_func1`,
  `not_cone_plastriaNormalCone_example41Rel_func2`).
- `IsUpperSemicontinuousRel.isClosedRelGraph_plastriaNormalCone`: closedness of the graph of
  $N_f$ when $R$ is upper semicontinuous and $f$ is upper semicontinuous on $E \times E$
  (Proposition 4.2).
- `zero_mem_plastriaNormalCone_iff`, `isUpperSemicontinuousRel_of_upperSemicontinuous_fst`,
  `zero_mem_plastriaNormalCone_of_mem_closure_graph`: characterization of maximal elements via
  $0 \in N_f(x)$, upper semicontinuity of $R$ from upper semicontinuity of $f(\cdot, y)$, and
  closedness of the zero-section of $\overline{\mathrm{gra}(N_f)}$ (Proposition 4.3).
- `scaled_mem_plastriaNormalCone_of_mem_strictPrefNormalCone`: normalization
  $(L / \|u^*\|) u^* \in N_f(x_0)$ for $u^* \in N^*(x_0)$ (Proposition 4.4), and its utility
  specialization `utilityRel`, `utilityDiffFunc`, `plastriaNormalCone_utilityRel` (Remark 4.5).

## Source correspondence

Formalizes Section 4.1 (`main.tex` lines 629–740, `arXiv:2301.12329v1`):
- Plastria-like normal cone $N_f(x)$ (lines 634–645): `plastriaNormalCone`,
  `plastriaNormalCone_def`, `mem_plastriaNormalCone_iff`,
  `plastriaNormalCone_of_strictUpperContourSet_eq_empty`,
  `plastriaNormalCone_of_mem_prefMaximalSet_univ`, `plastriaNormalCone_eq_ite`,
  `plastriaNormalCone_zero`, `plastriaNormalCone_zero_eq`, `isClosed_plastriaNormalCone`,
  `convex_plastriaNormalCone`.
- Example 4.1 (lines 646–661): `example41Rel`, `example41Func1`, `example41Func2`,
  `strictUpperContourSet_example41Rel`, `plastriaNormalCone_example41Rel_func1`,
  `plastriaNormalCone_example41Rel_func2`, `not_cone_plastriaNormalCone_example41Rel_func1`,
  `not_cone_plastriaNormalCone_example41Rel_func2`, `example41RawRel`,
  `plastriaNormalCone_example41RawRel_func1`, `plastriaNormalCone_example41RawRel_func2`.
- Proposition 4.2 (, lines 664–677):
  `IsUpperSemicontinuousRel.isClosedRelGraph_plastriaNormalCone`,
  `isClosedRelGraph_plastriaNormalCone_euclideanSpace`.
- Proposition 4.3 (, lines 680–706):
  - Item 1 (line 683): `zero_mem_plastriaNormalCone_iff`.
  - Item 2 (line 684): `isUpperSemicontinuousRel_of_upperSemicontinuous_fst`.
  - Item 3 (line 685): `zero_mem_plastriaNormalCone_of_mem_closure_graph`.
- Proposition 4.4 (, lines 708–730):
  `scaled_mem_plastriaNormalCone_of_mem_strictPrefNormalCone`,
  `scaled_mem_plastriaNormalCone_euclideanSpace`.
- Remark 4.5 (, lines 732–739): `utilityRel`, `utilityDiffFunc`,
  `plastriaNormalCone_utilityRel`, `utilityDiffFunc_lt_imp_strictPart_utilityRel`,
  `utilityDiffFunc_abs_le_iff_lipschitz`, `utilityDiffFunc_abs_le_iff_forall_abs_sub_le`.

## Formalization Notes

- In Example 4.1 (`arXiv:2301.12329v1`, line 647, referring back to Example 3.15 ,
  line 597), the binary relation on $\mathbb{R}$ is stated as
  $x \succeq y \iff (x, y) = (0, 0) \vee (x \ge y \wedge x \ne 0)$, omitting the conjunct $y \ne 0$
  in the second disjunct. Without $y \ne 0$, every $y > 0$ satisfies $y \succeq 0$ and
  $\neg(0 \succeq y)$, so $U^s(0) = (0, +\infty) \ne \emptyset$, giving
  $N_{f_1}(0) = (-\infty, 0] \ne \mathbb{R}$ and $N_{f_2}(0) = (-\infty, 1] \ne \mathbb{R}$
  (`plastriaNormalCone_example41RawRel_func1`, `plastriaNormalCone_example41RawRel_func2`).
  Adding $y \ne 0$ (`example41Rel`) isolates $0$ as intended in Example 3.15 so that
  $U^s(0) = \emptyset$, yielding the exact formulas stated in Example 4.1
  (`plastriaNormalCone_example41Rel_func1`, `plastriaNormalCone_example41Rel_func2`).
-/

@[expose] public section

namespace Papers.arxiv_2301_12329

open Order

open Filter Set Topology
open scoped InnerProductSpace

/-! ### The Plastria-like normal cone $N_f(x)$ -/

section PlastriaNormalCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Plastria-like normal cone
$N_f(x) = \{x^* \in E \mid \forall y \in U_R^s(x),\, \langle x^*, y - x \rangle \le f(x, y)\}$
associated with a binary relation $R$ and bifunction $f : E \to E \to \mathbb{R}$ (equal to
`Set.univ` when $x \in \mathscr{ME}_\succeq(E)$). -/
def plastriaNormalCone (R : E → E → Prop) (f : E → E → ℝ) (x : E) : Set E :=
  {xStar : E | ∀ y ∈ strictUpperContourSet R x, ⟪xStar, y - x⟫_ℝ ≤ f x y}

/-- Definitional equality expanding `plastriaNormalCone`. -/
lemma plastriaNormalCone_def (R : E → E → Prop) (f : E → E → ℝ) (x : E) :
    plastriaNormalCone R f x =
      {xStar : E | ∀ y ∈ strictUpperContourSet R x, ⟪xStar, y - x⟫_ℝ ≤ f x y} := rfl

@[simp, grind =]
lemma mem_plastriaNormalCone_iff {R : E → E → Prop} {f : E → E → ℝ} {x xStar : E} :
    xStar ∈ plastriaNormalCone R f x ↔
      ∀ y ∈ strictUpperContourSet R x, ⟪xStar, y - x⟫_ℝ ≤ f x y := Iff.rfl

/-- Whenever the strict upper contour set at $x$ is empty, $N_f(x) = E$. -/
theorem plastriaNormalCone_of_strictUpperContourSet_eq_empty {R : E → E → Prop}
    {f : E → E → ℝ} {x : E} (h : strictUpperContourSet R x = ∅) :
    plastriaNormalCone R f x = univ := by
  ext xStar
  simp only [mem_plastriaNormalCone_iff, h, mem_empty_iff_false, IsEmpty.forall_iff,
    implies_true, mem_univ]

/-- At any global maximal element $x \in \mathscr{ME}_\succeq(E)$, $N_f(x) = E$. -/
theorem plastriaNormalCone_of_mem_prefMaximalSet_univ {R : E → E → Prop} {f : E → E → ℝ}
    {x : E} (hx : x ∈ prefMaximalSet univ R) :
    plastriaNormalCone R f x = univ :=
  plastriaNormalCone_of_strictUpperContourSet_eq_empty (prefMaximalSet_univ_iff.mp hx)

/-- Piecewise representation of `plastriaNormalCone` separating
$x \notin \mathscr{ME}_\succeq(E)$ and $x \in \mathscr{ME}_\succeq(E)$. -/
theorem plastriaNormalCone_eq_ite (R : E → E → Prop) (f : E → E → ℝ) (x : E) :
    plastriaNormalCone R f x =
      by classical exact if x ∈ prefMaximalSet univ R then univ
        else {xStar : E | ∀ y ∈ strictUpperContourSet R x, ⟪xStar, y - x⟫_ℝ ≤ f x y} := by
  classical
  split_ifs with hx
  · exact plastriaNormalCone_of_mem_prefMaximalSet_univ hx
  · rfl

/-- When $f = 0$, the Plastria-like normal cone $N_0(x)$ reduces to the preference normal cone
$N(x)$. -/
@[simp]
theorem plastriaNormalCone_zero (R : E → E → Prop) (x : E) :
    plastriaNormalCone R (fun _ _ ↦ 0) x = prefNormalCone R x := rfl

/-- Pointwise-zero form of `plastriaNormalCone_zero`. -/
theorem plastriaNormalCone_zero_eq (R : E → E → Prop) (x : E) :
    plastriaNormalCone R 0 x = prefNormalCone R x := rfl

/-- For every $x \in E$, the Plastria-like normal cone $N_f(x)$ is closed in $E$. -/
theorem isClosed_plastriaNormalCone (R : E → E → Prop) (f : E → E → ℝ) (x : E) :
    IsClosed (plastriaNormalCone R f x) := by
  have heq : plastriaNormalCone R f x =
      ⋂ y ∈ strictUpperContourSet R x, {xStar : E | ⟪xStar, y - x⟫_ℝ ≤ f x y} := by
    ext xStar
    simp only [mem_plastriaNormalCone_iff, mem_iInter, mem_ofPred_eq]
  rw [heq]
  exact isClosed_biInter fun y _ ↦
    isClosed_le (Continuous.inner (𝕜 := ℝ) continuous_id' continuous_const) continuous_const

/-- For every $x \in E$, the Plastria-like normal cone $N_f(x)$ is convex over $\mathbb{R}$. -/
theorem convex_plastriaNormalCone (R : E → E → Prop) (f : E → E → ℝ) (x : E) :
    Convex ℝ (plastriaNormalCone R f x) := by
  intro xStar hx yStar hy a b ha hb hab
  refine mem_plastriaNormalCone_iff.mpr fun y hyU ↦ ?_
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc
    a * ⟪xStar, y - x⟫_ℝ + b * ⟪yStar, y - x⟫_ℝ
      ≤ a * f x y + b * f x y :=
        add_le_add (mul_le_mul_of_nonneg_left (mem_plastriaNormalCone_iff.mp hx y hyU) ha)
          (mul_le_mul_of_nonneg_left (mem_plastriaNormalCone_iff.mp hy y hyU) hb)
    _ = (a + b) * f x y := (add_mul a b (f x y)).symm
    _ = f x y := by rw [hab, one_mul]

end PlastriaNormalCone

/-! ### Example 4.1: $N_f(x)$ need not be a cone -/

section Example41

/-- The corrected binary relation on $\mathbb{R}$ from Example 3.15 and Example 4.1:
$x \succeq y \iff (x = 0 \wedge y = 0) \vee (x \ge y \wedge x \ne 0 \wedge y \ne 0)$. -/
def example41Rel (x y : ℝ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (y ≤ x ∧ x ≠ 0 ∧ y ≠ 0)

/-- Definitional equality expanding `example41Rel`. -/
lemma example41Rel_def (x y : ℝ) :
    example41Rel x y = ((x = 0 ∧ y = 0) ∨ (y ≤ x ∧ x ≠ 0 ∧ y ≠ 0)) := rfl

@[simp, grind =]
lemma example41Rel_iff {x y : ℝ} :
    example41Rel x y ↔ (x = 0 ∧ y = 0) ∨ (y ≤ x ∧ x ≠ 0 ∧ y ≠ 0) := Iff.rfl

/-- The first bifunction $f_1(x, y) = y^2 - x^2$ on $\mathbb{R} \times \mathbb{R}$ in
Example 4.1. -/
def example41Func1 (x y : ℝ) : ℝ := y ^ 2 - x ^ 2

/-- Definitional equality expanding `example41Func1`. -/
lemma example41Func1_def (x y : ℝ) : example41Func1 x y = y ^ 2 - x ^ 2 := rfl

@[simp, grind =]
lemma example41Func1_apply (x y : ℝ) : example41Func1 x y = y ^ 2 - x ^ 2 := rfl

/-- The second bifunction $f_2(x, y) = y - x$ on $\mathbb{R} \times \mathbb{R}$ in Example 4.1. -/
def example41Func2 (x y : ℝ) : ℝ := y - x

/-- Definitional equality expanding `example41Func2`. -/
lemma example41Func2_def (x y : ℝ) : example41Func2 x y = y - x := rfl

@[simp, grind =]
lemma example41Func2_apply (x y : ℝ) : example41Func2 x y = y - x := rfl

/-- For `example41Rel`, the strict upper contour set $U^s(x)$ is $\emptyset$ at $x = 0$ and
$(x, +\infty) \setminus \{0\}$ for $x \ne 0$. -/
theorem strictUpperContourSet_example41Rel (x : ℝ) :
    strictUpperContourSet example41Rel x = if x = 0 then ∅ else Ioi x \ {0} := by
  split_ifs with hx
  · subst hx
    ext y
    simp only [mem_strictUpperContourSet_iff, strictPart_iff, example41Rel_iff,
      mem_empty_iff_false, iff_false]
    rintro ⟨(⟨hy0, _⟩ | ⟨_, _, hy0⟩), hnot⟩
    · subst hy0
      exact hnot (Or.inl ⟨trivial, rfl⟩)
    · exact hy0 rfl
  · ext y
    simp only [mem_strictUpperContourSet_iff, strictPart_iff, example41Rel_iff, hx, and_false,
      false_or, Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨hxy, hy0, _⟩, hnot⟩ ↦
      ⟨lt_of_le_of_ne hxy fun h ↦ hnot (Or.inr ⟨h.ge, hx, hy0⟩), hy0⟩,
      fun ⟨hlt, hy0⟩ ↦ ⟨⟨hlt.le, hy0, hx⟩, fun h ↦ ?_⟩⟩
    rcases h with ⟨h0, _⟩ | ⟨hyx, _, _⟩
    · exact False.elim h0
    · exact (not_le_of_gt hlt) hyx

/-- Explicit formula for $N_{f_1}(x)$ in Example 4.1: $(-\infty, 2x]$ for $x \ne 0$ and $\mathbb{R}$
for $x = 0$. -/
theorem plastriaNormalCone_example41Rel_func1 (x : ℝ) :
    plastriaNormalCone example41Rel example41Func1 x = if x = 0 then univ else Iic (2 * x) := by
  rw [plastriaNormalCone_def, strictUpperContourSet_example41Rel]
  split_ifs with hx
  · subst hx
    ext xStar
    simp only [mem_ofPred_eq, mem_empty_iff_false, IsEmpty.forall_iff, implies_true, mem_univ]
  · ext xStar
    simp only [mem_ofPred_eq, Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff,
      example41Func1_apply, RCLike.inner_apply, conj_trivial, mem_Iic]
    refine ⟨fun h ↦ ?_, fun hle y ⟨hyx, _⟩ ↦ ?_⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hx_or : x < 0 ∨ 0 < x := lt_or_gt_of_ne hx
      let δ : ℝ := min (ε / 2) (|x| / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (abs_pos.mpr hx))
      have hδ_le_eps : δ ≤ ε := (min_le_left _ _).trans (by linarith)
      have hδ_lt_abs : δ < |x| := lt_of_le_of_lt (min_le_right _ _) (by linarith [abs_pos.mpr hx])
      have hy_ne0 : x + δ ≠ 0 := by
        rcases hx_or with hx_neg | hx_pos
        · rw [abs_of_neg hx_neg] at hδ_lt_abs
          linarith
        · linarith
      have hy_mem : x + δ ∈ Ioi x \ {0} := ⟨by simp [hδ_pos], hy_ne0⟩
      have htest : (x + δ - x) * xStar ≤ (x + δ) ^ 2 - x ^ 2 := h (x + δ) hy_mem
      have hcalc : xStar * δ ≤ (2 * x + δ) * δ := by
        calc
          xStar * δ = (x + δ - x) * xStar := by ring
          _ ≤ (x + δ) ^ 2 - x ^ 2 := htest
          _ = (2 * x + δ) * δ := by ring
      have hle' : xStar ≤ 2 * x + δ := le_of_mul_le_mul_right hcalc hδ_pos
      linarith
    · have hyx_pos : 0 < y - x := sub_pos.mpr hyx
      calc
        (y - x) * xStar = xStar * (y - x) := mul_comm _ _
        _ ≤ (2 * x) * (y - x) := mul_le_mul_of_nonneg_right hle hyx_pos.le
        _ ≤ y ^ 2 - x ^ 2 := by nlinarith

/-- Explicit formula for $N_{f_2}(x)$ in Example 4.1: $(-\infty, 1]$ for $x \ne 0$ and $\mathbb{R}$
for $x = 0$. -/
theorem plastriaNormalCone_example41Rel_func2 (x : ℝ) :
    plastriaNormalCone example41Rel example41Func2 x = if x = 0 then univ else Iic 1 := by
  rw [plastriaNormalCone_def, strictUpperContourSet_example41Rel]
  split_ifs with hx
  · subst hx
    ext xStar
    simp only [mem_ofPred_eq, mem_empty_iff_false, IsEmpty.forall_iff, implies_true, mem_univ]
  · ext xStar
    simp only [mem_ofPred_eq, Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff,
      example41Func2_apply, RCLike.inner_apply, conj_trivial, mem_Iic]
    refine ⟨fun h ↦ ?_, fun hle y ⟨hyx, _⟩ ↦ ?_⟩
    · let y₀ : ℝ := max (x + 1) 1
      have hy₀_gt : x < y₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hy₀_ne : y₀ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      have htest : (y₀ - x) * xStar ≤ y₀ - x := h y₀ ⟨hy₀_gt, hy₀_ne⟩
      have hpos : 0 < y₀ - x := sub_pos.mpr hy₀_gt
      have hmul : xStar * (y₀ - x) ≤ 1 * (y₀ - x) := by linarith
      exact le_of_mul_le_mul_right hmul hpos
    · have hyx_pos : 0 < y - x := sub_pos.mpr hyx
      calc
        (y - x) * xStar = xStar * (y - x) := mul_comm _ _
        _ ≤ 1 * (y - x) := mul_le_mul_of_nonneg_right hle hyx_pos.le
        _ = y - x := one_mul _

/-- $N_{f_1}(1) = (-\infty, 2]$ is not closed under non-negative scalar multiplication (hence is
not a cone): $1 \in N_{f_1}(1)$ and $3 \ge 0$, yet $3 \cdot 1 = 3 \notin N_{f_1}(1)$. -/
theorem not_cone_plastriaNormalCone_example41Rel_func1 :
    ¬ ∀ xStar ∈ plastriaNormalCone example41Rel example41Func1 1,
      ∀ c : ℝ, 0 ≤ c → c • xStar ∈ plastriaNormalCone example41Rel example41Func1 1 := by
  intro hcone
  have h1 : (1 : ℝ) ∈ plastriaNormalCone example41Rel example41Func1 1 := by
    rw [plastriaNormalCone_example41Rel_func1, ite_eq_right one_ne_zero, mem_Iic]
    norm_num
  have h3 := hcone 1 h1 3 (by norm_num)
  rw [plastriaNormalCone_example41Rel_func1, ite_eq_right one_ne_zero, mem_Iic] at h3
  norm_num at h3

/-- $N_{f_2}(1) = (-\infty, 1]$ is not closed under non-negative scalar multiplication (hence is
not a cone): $1 \in N_{f_2}(1)$ and $2 \ge 0$, yet $2 \cdot 1 = 2 \notin N_{f_2}(1)$. -/
theorem not_cone_plastriaNormalCone_example41Rel_func2 :
    ¬ ∀ xStar ∈ plastriaNormalCone example41Rel example41Func2 1,
      ∀ c : ℝ, 0 ≤ c → c • xStar ∈ plastriaNormalCone example41Rel example41Func2 1 := by
  intro hcone
  have h1 : (1 : ℝ) ∈ plastriaNormalCone example41Rel example41Func2 1 := by
    rw [plastriaNormalCone_example41Rel_func2, ite_eq_right one_ne_zero, mem_Iic]
  have h2 := hcone 1 h1 2 (by norm_num)
  rw [plastriaNormalCone_example41Rel_func2, ite_eq_right one_ne_zero, mem_Iic] at h2
  norm_num at h2

/-- The literal formula written in Example 3.15, omitting $y \ne 0$:
$x \succeq y \iff (x = 0 \wedge y = 0) \vee (x \ge y \wedge x \ne 0)$. -/
def example41RawRel (x y : ℝ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (y ≤ x ∧ x ≠ 0)

/-- Definitional equality expanding `example41RawRel`. -/
lemma example41RawRel_def (x y : ℝ) :
    example41RawRel x y = ((x = 0 ∧ y = 0) ∨ (y ≤ x ∧ x ≠ 0)) := rfl

@[simp, grind =]
lemma example41RawRel_iff {x y : ℝ} :
    example41RawRel x y ↔ (x = 0 ∧ y = 0) ∨ (y ≤ x ∧ x ≠ 0) := Iff.rfl

/-- Under `example41RawRel` (without $y \ne 0$), $N_{f_1}(x) = (-\infty, 2x]$ for *all*
$x \in \mathbb{R}$, so $N_{f_1}(0) = (-\infty, 0] \ne \mathbb{R}$. -/
theorem plastriaNormalCone_example41RawRel_func1 (x : ℝ) :
    plastriaNormalCone example41RawRel example41Func1 x = Iic (2 * x) := by
  ext xStar
  simp only [mem_plastriaNormalCone_iff, mem_strictUpperContourSet_iff, strictPart_iff,
    example41RawRel_iff, example41Func1_apply, RCLike.inner_apply, conj_trivial, mem_Iic]
  refine ⟨fun h ↦ ?_, fun hle y ⟨hyx, hnot⟩ ↦ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
    have hδ_le_eps : δ ≤ ε := (min_le_left _ _).trans (by linarith)
    by_cases hy0 : x + δ = 0
    · have hy2_ne : x + δ / 2 ≠ 0 := by linarith
      have hnot' : ¬ ((x = 0 ∧ x + δ / 2 = 0) ∨ (x + δ / 2 ≤ x ∧ x ≠ 0)) := by
        rintro (⟨_, h0⟩ | ⟨hle', _⟩) <;> linarith
      have htest : (x + δ / 2 - x) * xStar ≤ (x + δ / 2) ^ 2 - x ^ 2 :=
        h (x + δ / 2) ⟨Or.inr ⟨by linarith, hy2_ne⟩, hnot'⟩
      have hcalc : xStar * (δ / 2) ≤ (2 * x + δ / 2) * (δ / 2) := by
        calc
          xStar * (δ / 2) = (x + δ / 2 - x) * xStar := by ring
          _ ≤ (x + δ / 2) ^ 2 - x ^ 2 := htest
          _ = (2 * x + δ / 2) * (δ / 2) := by ring
      have hle' : xStar ≤ 2 * x + δ / 2 := le_of_mul_le_mul_right hcalc (half_pos hδ_pos)
      linarith
    · have hnot' : ¬ ((x = 0 ∧ x + δ = 0) ∨ (x + δ ≤ x ∧ x ≠ 0)) := by
        rintro (⟨_, h0⟩ | ⟨hle', _⟩) <;> linarith
      have htest : (x + δ - x) * xStar ≤ (x + δ) ^ 2 - x ^ 2 :=
        h (x + δ) ⟨Or.inr ⟨by linarith, hy0⟩, hnot'⟩
      have hcalc : xStar * δ ≤ (2 * x + δ) * δ := by
        calc
          xStar * δ = (x + δ - x) * xStar := by ring
          _ ≤ (x + δ) ^ 2 - x ^ 2 := htest
          _ = (2 * x + δ) * δ := by ring
      have hle' : xStar ≤ 2 * x + δ := le_of_mul_le_mul_right hcalc hδ_pos
      linarith
  · have hlt : x < y := by
      rcases hyx with ⟨rfl, rfl⟩ | ⟨hxy, hy0⟩
      · exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
      · refine lt_of_le_of_ne hxy fun h ↦ ?_
        subst h
        exact hnot (Or.inr ⟨le_rfl, hy0⟩)
    have hyx_pos : 0 < y - x := sub_pos.mpr hlt
    calc
      (y - x) * xStar = xStar * (y - x) := mul_comm _ _
      _ ≤ (2 * x) * (y - x) := mul_le_mul_of_nonneg_right hle hyx_pos.le
      _ ≤ y ^ 2 - x ^ 2 := by nlinarith

/-- Under `example41RawRel` (without $y \ne 0$), $N_{f_2}(x) = (-\infty, 1]$ for *all*
$x \in \mathbb{R}$, so $N_{f_2}(0) = (-\infty, 1] \ne \mathbb{R}$. -/
theorem plastriaNormalCone_example41RawRel_func2 (x : ℝ) :
    plastriaNormalCone example41RawRel example41Func2 x = Iic 1 := by
  ext xStar
  simp only [mem_plastriaNormalCone_iff, mem_strictUpperContourSet_iff, strictPart_iff,
    example41RawRel_iff, example41Func2_apply, RCLike.inner_apply, conj_trivial, mem_Iic]
  refine ⟨fun h ↦ ?_, fun hle y ⟨hyx, hnot⟩ ↦ ?_⟩
  · let y₀ : ℝ := max (x + 1) 1
    have hy₀_gt : x < y₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hy₀_ne : y₀ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    have hnot' : ¬ ((x = 0 ∧ y₀ = 0) ∨ (y₀ ≤ x ∧ x ≠ 0)) := by
      rintro (⟨_, hy0⟩ | ⟨hle', _⟩) <;> linarith
    have htest : (y₀ - x) * xStar ≤ y₀ - x := h y₀ ⟨Or.inr ⟨hy₀_gt.le, hy₀_ne⟩, hnot'⟩
    have hpos : 0 < y₀ - x := sub_pos.mpr hy₀_gt
    have hmul : xStar * (y₀ - x) ≤ 1 * (y₀ - x) := by linarith
    exact le_of_mul_le_mul_right hmul hpos
  · have hlt : x < y := by
      rcases hyx with ⟨rfl, rfl⟩ | ⟨hxy, hy0⟩
      · exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
      · refine lt_of_le_of_ne hxy fun h ↦ ?_
        subst h
        exact hnot (Or.inr ⟨le_rfl, hy0⟩)
    have hyx_pos : 0 < y - x := sub_pos.mpr hlt
    calc
      (y - x) * xStar = xStar * (y - x) := mul_comm _ _
      _ ≤ 1 * (y - x) := mul_le_mul_of_nonneg_right hle hyx_pos.le
      _ = y - x := one_mul _

end Example41

/-! ### Closed graph, zero-membership, normal-cone scaling, and utility representation -/

section PlastriaTopologicalRel

/-- **Proposition 4.3, Item 2**: If $f(x, y) < 0 \iff y \in U_R^s(x)$ for all $x, y \in E$ and
$f(\cdot, y)$ is upper semicontinuous for every $y \in E$, then $R$ is upper semicontinuous. -/
theorem isUpperSemicontinuousRel_of_upperSemicontinuous_fst {E : Type*} [TopologicalSpace E]
    {R : E → E → Prop} {f : E → E → ℝ}
    (hneg : ∀ x y : E, f x y < 0 ↔ y ∈ strictUpperContourSet R x)
    (hf : ∀ y : E, UpperSemicontinuous (fun x ↦ f x y)) :
    IsUpperSemicontinuousRel R := by
  rw [isUpperSemicontinuousRel_iff]
  intro y
  have heq : strictLowerContourSet R y = {x : E | f x y < 0} := by
    ext x
    simp only [mem_strictLowerContourSet_iff, mem_ofPred_eq, hneg x y,
      mem_strictUpperContourSet_iff]
  rw [heq]
  exact upperSemicontinuous_iff_isOpen_preimage.mp (hf y) 0

end PlastriaTopologicalRel

section PlastriaProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Proposition 4.2**: If $R$ is an upper semicontinuous binary relation on a real inner product
space $E$ and $f : E \times E \to \mathbb{R}$ is upper semicontinuous, then the Plastria-like
normal cone correspondence $N_f$ has closed graph in $E \times E$. -/
theorem IsUpperSemicontinuousRel.isClosedRelGraph_plastriaNormalCone
    {R : E → E → Prop} {f : E → E → ℝ} (hR : IsUpperSemicontinuousRel R)
    (hf : UpperSemicontinuous (Function.uncurry f)) :
    IsClosedRelGraph (plastriaNormalCone R f) := by
  rw [isClosedRelGraph_iff, ← isSeqClosed_iff_isClosed]
  intro p p₀ hp hlim
  rcases p₀ with ⟨x, xStar⟩
  have hx : Tendsto (fun k ↦ (p k).1) atTop (𝓝 x) := continuous_fst.continuousAt.tendsto.comp hlim
  have hxStar : Tendsto (fun k ↦ (p k).2) atTop (𝓝 xStar) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  refine mem_plastriaNormalCone_iff.mpr fun y hy ↦ ?_
  have hy_lower : x ∈ strictLowerContourSet R y :=
    mem_strictLowerContourSet_iff.mpr (mem_strictUpperContourSet_iff.mp hy)
  have hev_mem : ∀ᶠ k in atTop, y ∈ strictUpperContourSet R (p k).1 := by
    have hev_l : ∀ᶠ k in atTop, (p k).1 ∈ strictLowerContourSet R y :=
      hx ((isUpperSemicontinuousRel_iff.mp hR y).mem_nhds hy_lower)
    exact hev_l.mono fun k hk ↦
      mem_strictUpperContourSet_iff.mpr (mem_strictLowerContourSet_iff.mp hk)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let c : ℝ := f x y + ε
  have hc : Function.uncurry f (x, y) < c := by
    dsimp [c]
    linarith
  have hopen_c : IsOpen {q : E × E | Function.uncurry f q < c} :=
    upperSemicontinuous_iff_isOpen_preimage.mp hf c
  have hpair : Tendsto (fun k ↦ ((p k).1, y)) atTop (𝓝 (x, y)) :=
    hx.prodMk_nhds tendsto_const_nhds
  have hev_fc : ∀ᶠ k in atTop, f (p k).1 y < c := hpair (hopen_c.mem_nhds hc)
  have hev_le : ∀ᶠ k in atTop, ⟪(p k).2, y - (p k).1⟫_ℝ ≤ c := by
    filter_upwards [hev_mem, hev_fc] with k hky hkc
    exact (mem_plastriaNormalCone_iff.mp (hp k) y hky).trans hkc.le
  have hinner_lim : Tendsto (fun k ↦ ⟪(p k).2, y - (p k).1⟫_ℝ) atTop (𝓝 ⟪xStar, y - x⟫_ℝ) :=
    hxStar.inner (tendsto_const_nhds.sub hx)
  exact le_of_tendsto hinner_lim hev_le

/-- Specialization of `IsUpperSemicontinuousRel.isClosedRelGraph_plastriaNormalCone` to
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). -/
theorem isClosedRelGraph_plastriaNormalCone_euclideanSpace
    {n : ℕ} {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hR : IsUpperSemicontinuousRel R) (hf : UpperSemicontinuous (Function.uncurry f)) :
    IsClosedRelGraph (plastriaNormalCone R f) :=
  hR.isClosedRelGraph_plastriaNormalCone hf

/-- **Proposition 4.3, Item 1**: If $f(x, y) < 0 \iff y \in U_R^s(x)$ for all $x, y \in E$, then
$0 \in N_f(x)$ if and only if $x \in \mathscr{ME}_\succeq(E)$. -/
theorem zero_mem_plastriaNormalCone_iff {R : E → E → Prop} {f : E → E → ℝ}
    (hneg : ∀ x y : E, f x y < 0 ↔ y ∈ strictUpperContourSet R x) (x : E) :
    (0 : E) ∈ plastriaNormalCone R f x ↔ x ∈ prefMaximalSet univ R := by
  rw [mem_plastriaNormalCone_iff, prefMaximalSet_univ_iff, eq_empty_iff_forall_notMem]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ (h y hy).elim⟩
  have hle : 0 ≤ f x y := by simpa only [inner_zero_left] using h y hy
  exact not_lt_of_ge hle ((hneg x y).mpr hy)

/-- **Proposition 4.3, Item 3**: If $f(x, y) < 0 \iff y \in U_R^s(x)$ for all $x, y \in E$,
$f(\cdot, y)$ is upper semicontinuous for every $y \in E$, and
$(x_0, 0) \in \overline{\mathrm{gra}(N_f)}$, then $0 \in N_f(x_0)$. -/
theorem zero_mem_plastriaNormalCone_of_mem_closure_graph {R : E → E → Prop} {f : E → E → ℝ}
    (hneg : ∀ x y : E, f x y < 0 ↔ y ∈ strictUpperContourSet R x)
    (hf : ∀ y : E, UpperSemicontinuous (fun x ↦ f x y)) {x₀ : E}
    (hcl : (x₀, (0 : E)) ∈ closure {p : E × E | p.2 ∈ plastriaNormalCone R f p.1}) :
    (0 : E) ∈ plastriaNormalCone R f x₀ := by
  by_contra hnot
  have hx₀_not_max : x₀ ∉ prefMaximalSet univ R :=
    mt (zero_mem_plastriaNormalCone_iff hneg x₀).mpr hnot
  obtain ⟨xHat, hxHat⟩ :=
    nonempty_iff_ne_empty.mpr (mt (prefMaximalSet_univ_iff).mpr hx₀_not_max)
  have hf_neg : f x₀ xHat < 0 := (hneg x₀ xHat).mpr hxHat
  let U₁ : Set E := {x : E | f x xHat < f x₀ xHat / 2}
  let U₂ : Set (E × E) := {p : E × E | f x₀ xHat / 2 < ⟪p.2, xHat - p.1⟫_ℝ}
  have hU₁_open : IsOpen U₁ :=
    upperSemicontinuous_iff_isOpen_preimage.mp (hf xHat) (f x₀ xHat / 2)
  have hU₂_open : IsOpen U₂ :=
    isOpen_lt continuous_const
      (Continuous.inner (𝕜 := ℝ) continuous_snd (continuous_const.sub continuous_fst))
  have hmem_nhd : (x₀, (0 : E)) ∈ (U₁ ×ˢ univ) ∩ U₂ := by
    refine ⟨⟨?_, mem_univ _⟩, ?_⟩
    · simp only [U₁, mem_ofPred_eq]
      linarith
    · simp only [U₂, mem_ofPred_eq, inner_zero_left]
      linarith
  obtain ⟨p, ⟨⟨hp1, _⟩, hp2⟩, hp_gra⟩ :=
    mem_closure_iff.mp hcl ((U₁ ×ˢ univ) ∩ U₂) ((hU₁_open.prod isOpen_univ).inter hU₂_open) hmem_nhd
  simp only [U₁, U₂, mem_ofPred_eq] at hp1 hp2 hp_gra
  have hxHat_p1 : xHat ∈ strictUpperContourSet R p.1 :=
    (hneg p.1 xHat).mp (lt_trans hp1 (by linarith))
  have hle := mem_plastriaNormalCone_iff.mp hp_gra xHat hxHat_p1
  linarith

/-- **Proposition 4.4**: Suppose $f(y, z) < f(x, z) \implies x \succ_R y$ and
$|f(x, y)| \le L \|x - y\|$ with $L > 0$. Then for every $x_0 \in E$ and every
$u^* \in N^*(x_0)$, the normalized vector $x_0^* = \frac{L}{\|u^*\|} u^*$ belongs to
$N_f(x_0)$. -/
theorem scaled_mem_plastriaNormalCone_of_mem_strictPrefNormalCone
    {R : E → E → Prop} {f : E → E → ℝ} {L : ℝ}
    (h1 : ∀ x y z : E, f y z < f x z → StrictPart R x y)
    (hL : 0 < L) (h2 : ∀ x y : E, |f x y| ≤ L * ‖x - y‖)
    {x₀ uStar : E} (huStar : uStar ∈ strictPrefNormalCone R x₀) :
    (L / ‖uStar‖) • uStar ∈ plastriaNormalCone R f x₀ := by
  refine mem_plastriaNormalCone_iff.mpr fun x hx ↦ ?_
  have hinner_neg : ⟪uStar, x - x₀⟫_ℝ < 0 := mem_strictPrefNormalCone_iff.mp huStar x hx
  have hu0 : uStar ≠ 0 := by
    rintro rfl
    simp only [inner_zero_left, lt_irrefl] at hinner_neg
  have hnorm_pos : 0 < ‖uStar‖ := norm_pos_iff.mpr hu0
  have hnorm_ne : ‖uStar‖ ≠ 0 := hnorm_pos.ne'
  let t : ℝ := ⟪uStar, x - x₀⟫_ℝ / ‖uStar‖ ^ 2
  have ht_neg : t < 0 := div_neg_of_neg_of_pos hinner_neg (sq_pos_of_pos hnorm_pos)
  let x' : E := x - t • uStar
  have horth : ⟪uStar, x' - x₀⟫_ℝ = 0 := by
    have hdecomp : x' - x₀ = (x - x₀) - t • uStar := by
      dsimp [x']
      abel
    rw [hdecomp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp [t]
    field_simp
    ring
  have hx'_not_mem : x' ∉ strictUpperContourSet R x₀ := by
    intro hx'
    have hlt := mem_strictPrefNormalCone_iff.mp huStar x' hx'
    linarith
  have hfx'_le : f x' x ≤ f x₀ x := by
    by_contra hlt
    exact hx'_not_mem (mem_strictUpperContourSet_iff.mpr (h1 x' x₀ x (not_le.mp hlt)))
  have hnorm_diff : ‖x' - x‖ = - ⟪uStar, x - x₀⟫_ℝ / ‖uStar‖ := by
    have hsub : x' - x = (-t) • uStar := by
      dsimp [x']
      rw [neg_smul]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (neg_nonneg.mpr ht_neg.le)]
    dsimp [t]
    field_simp
  have hlow : - (L * ‖x' - x‖) ≤ f x' x := neg_le_of_abs_le (h2 x' x)
  have hlhs : ⟪(L / ‖uStar‖) • uStar, x - x₀⟫_ℝ = - (L * ‖x' - x‖) := by
    rw [real_inner_smul_left, hnorm_diff]
    field_simp
  linarith

/-- Specialization of `scaled_mem_plastriaNormalCone_of_mem_strictPrefNormalCone` to
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). -/
theorem scaled_mem_plastriaNormalCone_euclideanSpace
    {n : ℕ} {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (h1 : ∀ x y z : EuclideanSpace ℝ (Fin n), f y z < f x z → StrictPart R x y)
    (hL : 0 < L) (h2 : ∀ x y : EuclideanSpace ℝ (Fin n), |f x y| ≤ L * ‖x - y‖)
    {x₀ uStar : EuclideanSpace ℝ (Fin n)} (huStar : uStar ∈ strictPrefNormalCone R x₀) :
    (L / ‖uStar‖) • uStar ∈ plastriaNormalCone R f x₀ :=
  scaled_mem_plastriaNormalCone_of_mem_strictPrefNormalCone h1 hL h2 huStar

/-! #### Remark 4.5: Utility representation and Plastria lower subdifferential -/

/-- The preference relation $x \succeq_u y \iff u(y) \le u(x)$ represented by a utility function
$u : X \to \mathbb{R}$. -/
def utilityRel {X : Type*} (u : X → ℝ) (x y : X) : Prop := u y ≤ u x

/-- Definitional equality expanding `utilityRel`. -/
lemma utilityRel_def {X : Type*} (u : X → ℝ) (x y : X) : utilityRel u x y = (u y ≤ u x) := rfl

@[simp, grind =]
lemma utilityRel_iff {X : Type*} {u : X → ℝ} {x y : X} : utilityRel u x y ↔ u y ≤ u x := Iff.rfl

@[grind =]
lemma strictPart_utilityRel_iff {X : Type*} {u : X → ℝ} {x y : X} :
    StrictPart (utilityRel u) x y ↔ u y < u x := by
  simp only [strictPart_iff, utilityRel_iff, not_le]
  exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨hlt.le, hlt⟩⟩

@[simp, grind =]
lemma strictUpperContourSet_utilityRel {X : Type*} (u : X → ℝ) (x : X) :
    strictUpperContourSet (utilityRel u) x = {y : X | u x < u y} := by
  ext y
  simp only [mem_strictUpperContourSet_iff, strictPart_utilityRel_iff, mem_ofPred_eq]

/-- The utility-difference bifunction $f_u(x, y) := u(x) - u(y)$ associated with a utility function
$u : X \to \mathbb{R}$ (Remark 4.5). -/
def utilityDiffFunc {X : Type*} (u : X → ℝ) (x y : X) : ℝ := u x - u y

/-- Definitional equality expanding `utilityDiffFunc`. -/
lemma utilityDiffFunc_def {X : Type*} (u : X → ℝ) (x y : X) :
    utilityDiffFunc u x y = u x - u y := rfl

@[simp, grind =]
lemma utilityDiffFunc_apply {X : Type*} (u : X → ℝ) (x y : X) :
    utilityDiffFunc u x y = u x - u y := rfl

/-- **Remark 4.5 (Plastria lower subdifferential)**: For $R_u(x, y) \iff u(y) \le u(x)$ and
$f_u(x, y) = u(x) - u(y)$, the Plastria-like normal cone $N_{f_u}(x)$ coincides with the
Plastria lower subdifferential
$\{x^* \in E \mid \forall y \in E,\, u(x) < u(y) \implies \langle x^*, y - x \rangle \le u(x) -
  u(y)\}$. -/
theorem plastriaNormalCone_utilityRel (u : E → ℝ) (x : E) :
    plastriaNormalCone (utilityRel u) (utilityDiffFunc u) x =
      {xStar : E | ∀ y : E, u x < u y → ⟪xStar, y - x⟫_ℝ ≤ u x - u y} := by
  ext xStar
  simp only [mem_plastriaNormalCone_iff, strictUpperContourSet_utilityRel, mem_ofPred_eq,
    utilityDiffFunc_apply]

/-- **Remark 4.5 (Condition 1)**: For $f_u(x, y) = u(x) - u(y)$, $f_u(y, z) < f_u(x, z)$ implies
$x \succ_u y$ automatically. -/
theorem utilityDiffFunc_lt_imp_strictPart_utilityRel {X : Type*} (u : X → ℝ) (x y z : X)
    (h : utilityDiffFunc u y z < utilityDiffFunc u x z) :
    StrictPart (utilityRel u) x y := by
  rw [strictPart_utilityRel_iff]
  simp only [utilityDiffFunc_apply] at h
  linarith

/-- **Remark 4.5 (Condition 2, Lipschitz form)**: For $f_u(x, y) = u(x) - u(y)$ and $L > 0$,
$|f_u(x, y)| \le L \|x - y\|$ for all $x, y$ is equivalent to global $L$-Lipschitz continuity
`LipschitzWith ⟨L, hL.le⟩ u`. -/
theorem utilityDiffFunc_abs_le_iff_lipschitz {F : Type*} [SeminormedAddCommGroup F]
    (u : F → ℝ) {L : ℝ} (hL : 0 < L) :
    (∀ x y : F, |utilityDiffFunc u x y| ≤ L * ‖x - y‖) ↔ LipschitzWith ⟨L, hL.le⟩ u := by
  rw [lipschitzWith_iff_dist_le_mul (K := ⟨L, hL.le⟩)]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [Real.dist_eq, dist_eq_norm]
    exact h x y
  · have hxy := h x y
    rw [Real.dist_eq, dist_eq_norm] at hxy
    exact hxy

/-- **Remark 4.5 (Condition 2, pointwise inequality form)**: $|f_u(x, y)| \le L \|x - y\|$ is
equivalent to $|u(x) - u(y)| \le L \|x - y\|$. -/
lemma utilityDiffFunc_abs_le_iff_forall_abs_sub_le {F : Type*} [SeminormedAddCommGroup F]
    (u : F → ℝ) (L : ℝ) :
    (∀ x y : F, |utilityDiffFunc u x y| ≤ L * ‖x - y‖) ↔
      ∀ x y : F, |u x - u y| ≤ L * ‖x - y‖ := Iff.rfl

end PlastriaProperties

end Papers.arxiv_2301_12329
