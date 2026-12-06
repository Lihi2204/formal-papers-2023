module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Macías-Virgós, Reihaneh Mehrabi,
   "Relative De Rham cohomology in diffeological spaces", arXiv:2306.06478,
   https://arxiv.org/abs/2306.06478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06478.HorizontalForms

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Four-Dimensional Non-Hausdorff Diffeological Manifold Counterexample

This module constructs a concrete 4-dimensional non-Hausdorff diffeological manifold
`NonHausdorffManifold`, obtained by gluing two copies of $\mathbb{R}^4$ along three pairwise
disjoint open convex sectors (`nhW1`, `nhW2`, `nhW3`) via translations by $e_0$, $e_1$, and $0$.

The manifold is covered by a generating family `nhCharts` of two injective, contractible Euclidean
charts `nhChart₀`, `nhChart₁` whose positive-degree horizontal and full De Rham cohomology spaces
vanish (`Subsingleton`). Nevertheless, the coordinate $1$-forms $dx_0$ and $dx_1$ descend to
closed $1$-forms `nhForm₀` and `nhForm₁` on `NonHausdorffManifold` whose cup product
$[\text{nhForm}_0] \smile [\text{nhForm}_1] \in H^2_{\mathrm{dR}}(\text{NonHausdorffManifold})$
is nonzero (`cup_nhForm₀_nhForm₁_ne_zero`).

In particular, this shows that even when replacing Lusternik-Schnirelmann category by horizontal
cohomology category and restricting to injective Euclidean charts, the cup-length bound
$\mathrm{cupLength}(X) \le \mathrm{hcatHoriz}(X)$ fails ($\mathrm{cupLength} \ge 2 > 1$), and
no natural relative cup product satisfying the Spanier factorization lemma can exist without
Mayer-Vietoris surjectivity. All proofs use only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_06478.nhE0`, `Papers.arxiv_2306_06478.nhE1`,
  `Papers.arxiv_2306_06478.nhW1`, `Papers.arxiv_2306_06478.nhW2`,
  `Papers.arxiv_2306_06478.nhW3`, `Papers.arxiv_2306_06478.nhPlanePt`: basis vectors, three
  open convex sectors in $\mathbb{R}^4$, and their common boundary plane.
* `Papers.arxiv_2306_06478.nhRel`, `Papers.arxiv_2306_06478.nhSetoid`,
  `Papers.arxiv_2306_06478.NonHausdorffManifold`, `Papers.arxiv_2306_06478.nhQuotProj`,
  `Papers.arxiv_2306_06478.isSubduction_nhQuotProj`,
  `Papers.arxiv_2306_06478.not_t2Space_nonHausdorffManifold`: quotient gluing construction and
  failure of the Hausdorff property in the D-topology.
* `Papers.arxiv_2306_06478.nhChart₀`, `Papers.arxiv_2306_06478.nhChart₁`,
  `Papers.arxiv_2306_06478.nhOpenPlot₀`, `Papers.arxiv_2306_06478.nhOpenPlot₁`,
  `Papers.arxiv_2306_06478.nhCharts`, `Papers.arxiv_2306_06478.isGeneratingFamily_nhCharts`:
  two injective Euclidean charts forming a generating family with trivial positive-degree
  horizontal and full cohomology.
* `Papers.arxiv_2306_06478.nhCoordForm`, `Papers.arxiv_2306_06478.nhCoordFormOnManifold`,
  `Papers.arxiv_2306_06478.nhForm₀`, `Papers.arxiv_2306_06478.nhForm₁`,
  `Papers.arxiv_2306_06478.cup_nhForm₀_nhForm₁_ne_zero`,
  `Papers.arxiv_2306_06478.nhForm₀_cohom_ne_zero`,
  `Papers.arxiv_2306_06478.nhForm₁_cohom_ne_zero`: closed $1$-forms on `NonHausdorffManifold`
  with non-vanishing cup product in $H^2_{\mathrm{dR}}(\text{NonHausdorffManifold})$.

## Source correspondence

* `arXiv:2306.06478v1` (`main.tex`):
  Section 11 and Section 12.

## Formalization Notes

Provides the concrete 4-dimensional non-Hausdorff diffeological manifold showing that a natural
two-map relative cup product satisfying Spanier's identity and the horizontal LS-category bound
require Mayer-Vietoris surjectivity (`HasMayerVietorisSurj`); see
`Papers/arxiv_2306_06478/README.md` (`## Formalization Notes`, §3–§4).
-/

public section

noncomputable section

open Function Set Filter Diffeology TauCeti.Diffeology
open scoped ContDiff Topology Diffeology

namespace Papers.arxiv_2306_06478

/-! ### 1. The three open convex sectors in `𝔼⁴` -/

section Sectors

/-- First standard basis vector $e_0 = (1, 0, 0, 0) \in \mathbb{R}^4$. -/
@[expose] def nhE0 : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single (0 : Fin 4) (1 : ℝ)

/-- Second standard basis vector $e_1 = (0, 1, 0, 0) \in \mathbb{R}^4$. -/
@[expose] def nhE1 : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single (1 : Fin 4) (1 : ℝ)

/-- First open convex sector $W_1 = \{z \in \mathbb{R}^4 \mid z_2 > 0 \wedge z_3 > 0\}$. -/
@[expose] def nhW1 : Set (EuclideanSpace ℝ (Fin 4)) :=
  {z | 0 < z 2 ∧ 0 < z 3}

/-- Second open convex sector $W_2 = \{z \in \mathbb{R}^4 \mid z_2 < 0 \wedge z_3 > 0\}$. -/
@[expose] def nhW2 : Set (EuclideanSpace ℝ (Fin 4)) :=
  {z | z 2 < 0 ∧ 0 < z 3}

/-- Third open convex sector $W_3 = \{z \in \mathbb{R}^4 \mid z_3 < 0\}$. -/
@[expose] def nhW3 : Set (EuclideanSpace ℝ (Fin 4)) :=
  {z | z 3 < 0}

/-- Point $(x, y, 0, 0) \in \mathbb{R}^4$ lying in the common boundary of `nhW1`, `nhW2`, and
`nhW3`. -/
@[expose] def nhPlanePt (x y : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x, y, 0, 0]

/-- Membership characterization for `nhW1`. -/
@[simp, grind =]
theorem mem_nhW1_iff {z : EuclideanSpace ℝ (Fin 4)} : z ∈ nhW1 ↔ 0 < z 2 ∧ 0 < z 3 :=
  Iff.rfl

/-- Membership characterization for `nhW2`. -/
@[simp, grind =]
theorem mem_nhW2_iff {z : EuclideanSpace ℝ (Fin 4)} : z ∈ nhW2 ↔ z 2 < 0 ∧ 0 < z 3 :=
  Iff.rfl

/-- Membership characterization for `nhW3`. -/
@[simp, grind =]
theorem mem_nhW3_iff {z : EuclideanSpace ℝ (Fin 4)} : z ∈ nhW3 ↔ z 3 < 0 :=
  Iff.rfl

/-- Zeroth coordinate of `nhE0` is `1`. -/
@[simp] theorem nhE0_zero : nhE0 0 = 1 := by simp [nhE0]
/-- First coordinate of `nhE0` is `0`. -/
@[simp] theorem nhE0_one : nhE0 1 = 0 := by simp [nhE0]
/-- Second coordinate of `nhE0` is `0`. -/
@[simp] theorem nhE0_two : nhE0 2 = 0 := by simp [nhE0]
/-- Third coordinate of `nhE0` is `0`. -/
@[simp] theorem nhE0_three : nhE0 3 = 0 := by simp [nhE0]

/-- Zeroth coordinate of `nhE1` is `0`. -/
@[simp] theorem nhE1_zero : nhE1 0 = 0 := by simp [nhE1]
/-- First coordinate of `nhE1` is `1`. -/
@[simp] theorem nhE1_one : nhE1 1 = 1 := by simp [nhE1]
/-- Second coordinate of `nhE1` is `0`. -/
@[simp] theorem nhE1_two : nhE1 2 = 0 := by simp [nhE1]
/-- Third coordinate of `nhE1` is `0`. -/
@[simp] theorem nhE1_three : nhE1 3 = 0 := by simp [nhE1]

/-- Zeroth coordinate of `nhPlanePt x y` is `x`. -/
@[simp] theorem nhPlanePt_zero (x y : ℝ) : nhPlanePt x y 0 = x := rfl
/-- First coordinate of `nhPlanePt x y` is `y`. -/
@[simp] theorem nhPlanePt_one (x y : ℝ) : nhPlanePt x y 1 = y := rfl
/-- Second coordinate of `nhPlanePt x y` is `0`. -/
@[simp] theorem nhPlanePt_two (x y : ℝ) : nhPlanePt x y 2 = 0 := rfl
/-- Third coordinate of `nhPlanePt x y` is `0`. -/
@[simp] theorem nhPlanePt_three (x y : ℝ) : nhPlanePt x y 3 = 0 := rfl

/-- Translating `nhPlanePt x y` by `-nhE0` shifts the zeroth coordinate by `-1`. -/
theorem nhPlanePt_sub_nhE0 (x y : ℝ) : nhPlanePt x y - nhE0 = nhPlanePt (x - 1) y := by
  ext i; fin_cases i <;> simp [nhPlanePt, nhE0]

/-- Translating `nhPlanePt x y` by `-nhE1` shifts the first coordinate by `-1`. -/
theorem nhPlanePt_sub_nhE1 (x y : ℝ) : nhPlanePt x y - nhE1 = nhPlanePt x (y - 1) := by
  ext i; fin_cases i <;> simp [nhPlanePt, nhE1]

/-- The sector `nhW1` is open in $\mathbb{R}^4$. -/
theorem isOpen_nhW1 : IsOpen nhW1 :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous)

/-- The sector `nhW2` is open in $\mathbb{R}^4$. -/
theorem isOpen_nhW2 : IsOpen nhW2 :=
  (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous)

/-- The sector `nhW3` is open in $\mathbb{R}^4$. -/
theorem isOpen_nhW3 : IsOpen nhW3 :=
  isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous continuous_const

/-- The sector `nhW1` is convex in $\mathbb{R}^4$. -/
theorem convex_nhW1 : Convex ℝ nhW1 :=
  (convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).toLinearMap.isLinear 0).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).toLinearMap.isLinear 0)

/-- The sector `nhW2` is convex in $\mathbb{R}^4$. -/
theorem convex_nhW2 : Convex ℝ nhW2 :=
  (convex_halfSpace_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).toLinearMap.isLinear 0).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).toLinearMap.isLinear 0)

/-- The sector `nhW3` is convex in $\mathbb{R}^4$. -/
theorem convex_nhW3 : Convex ℝ nhW3 :=
  convex_halfSpace_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).toLinearMap.isLinear 0

/-- `nhW1` and `nhW2` are disjoint. -/
theorem disjoint_nhW1_nhW2 : Disjoint nhW1 nhW2 :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.1 h2.1

/-- `nhW1` and `nhW3` are disjoint. -/
theorem disjoint_nhW1_nhW3 : Disjoint nhW1 nhW3 :=
  Set.disjoint_left.mpr fun _ h1 h3 ↦ lt_asymm h1.2 h3

/-- `nhW2` and `nhW3` are disjoint. -/
theorem disjoint_nhW2_nhW3 : Disjoint nhW2 nhW3 :=
  Set.disjoint_left.mpr fun _ h2 h3 ↦ lt_asymm h2.2 h3

private lemma nhPlanePt_mem_closure_of_dir (x y : ℝ) (v : EuclideanSpace ℝ (Fin 4))
    {W : Set (EuclideanSpace ℝ (Fin 4))}
    (hv : ∀ t : ℝ, 0 < t → nhPlanePt x y + t • v ∈ W) :
    nhPlanePt x y ∈ closure W := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun n : ℕ ↦ nhPlanePt x y + (1 / ((n : ℝ) + 1)) • v) atTop
      (𝓝 (nhPlanePt x y)) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := nhPlanePt x y)).add (h0.smul_const v)
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ hv _ (by positivity))

/-- Every point $(x, y, 0, 0)$ lies in the closure of `nhW1`. -/
theorem nhPlanePt_mem_closure_nhW1 (x y : ℝ) : nhPlanePt x y ∈ closure nhW1 :=
  nhPlanePt_mem_closure_of_dir x y (WithLp.toLp 2 ![0, 0, 1, 1]) fun t ht ↦ by
    simp [mem_nhW1_iff, ht]

/-- Every point $(x, y, 0, 0)$ lies in the closure of `nhW2`. -/
theorem nhPlanePt_mem_closure_nhW2 (x y : ℝ) : nhPlanePt x y ∈ closure nhW2 :=
  nhPlanePt_mem_closure_of_dir x y (WithLp.toLp 2 ![0, 0, -1, 1]) fun t ht ↦ by
    simp [mem_nhW2_iff, ht]

/-- Every point $(x, y, 0, 0)$ lies in the closure of `nhW3`. -/
theorem nhPlanePt_mem_closure_nhW3 (x y : ℝ) : nhPlanePt x y ∈ closure nhW3 :=
  nhPlanePt_mem_closure_of_dir x y (WithLp.toLp 2 ![0, 0, 0, -1]) fun t ht ↦ by
    simp [mem_nhW3_iff, ht]

end Sectors

/-! ### 2. The gluing equivalence relation and `NonHausdorffManifold` -/

section Gluing

/-- Gluing relation on $\mathbb{R}^4 \sqcup \mathbb{R}^4$: identifies `inl z` with `inr w` when
`z ∈ nhW1` and `w = z - nhE0`, or `z ∈ nhW2` and `w = z - nhE1`, or `z ∈ nhW3` and `w = z`. -/
@[expose] def nhRel : (EuclideanSpace ℝ (Fin 4) ⊕ EuclideanSpace ℝ (Fin 4)) →
    (EuclideanSpace ℝ (Fin 4) ⊕ EuclideanSpace ℝ (Fin 4)) → Prop
  | Sum.inl z, Sum.inl w => z = w
  | Sum.inr z, Sum.inr w => z = w
  | Sum.inl z, Sum.inr w =>
      (z ∈ nhW1 ∧ w = z - nhE0) ∨ (z ∈ nhW2 ∧ w = z - nhE1) ∨ (z ∈ nhW3 ∧ w = z)
  | Sum.inr w, Sum.inl z =>
      (z ∈ nhW1 ∧ w = z - nhE0) ∨ (z ∈ nhW2 ∧ w = z - nhE1) ∨ (z ∈ nhW3 ∧ w = z)

/-- `nhRel` is an equivalence relation on $\mathbb{R}^4 \sqcup \mathbb{R}^4$. -/
theorem nhRel_equivalence : Equivalence nhRel where
  refl x := by cases x <;> rfl
  symm {x y} h := by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  trans {x y z} hxy hyz := by
    cases x with
    | inl x =>
      cases y with
      | inl y => subst hxy; exact hyz
      | inr y =>
        cases z with
        | inr z => subst hyz; exact hxy
        | inl z =>
          have hxy23 : y 2 = x 2 ∧ y 3 = x 3 := by
            rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
          have hzy23 : y 2 = z 2 ∧ y 3 = z 3 := by
            rcases hyz with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
          rcases hxy with ⟨hx1, hyx⟩ | ⟨hx2, hyx⟩ | ⟨hx3, hyx⟩ <;>
            rcases hyz with ⟨hz1, hyz'⟩ | ⟨hz2, hyz'⟩ | ⟨hz3, hyz'⟩ <;>
            simp only [mem_nhW1_iff, mem_nhW2_iff, mem_nhW3_iff] at * <;>
            first | exact sub_left_inj.mp (hyx.symm.trans hyz') | exact hyx.symm.trans hyz' |
              linarith
    | inr x =>
      cases y with
      | inr y => subst hxy; exact hyz
      | inl y =>
        cases z with
        | inl z => subst hyz; exact hxy
        | inr z =>
          rcases hxy with ⟨hy1, hx⟩ | ⟨hy2, hx⟩ | ⟨hy3, hx⟩ <;>
            rcases hyz with ⟨hz1, hz⟩ | ⟨hz2, hz⟩ | ⟨hz3, hz⟩ <;>
            simp only [mem_nhW1_iff, mem_nhW2_iff, mem_nhW3_iff] at * <;>
            first | exact hx.trans hz.symm | linarith

/-- Setoid on $\mathbb{R}^4 \sqcup \mathbb{R}^4$ associated with `nhRel`. -/
@[expose] def nhSetoid : Setoid (EuclideanSpace ℝ (Fin 4) ⊕ EuclideanSpace ℝ (Fin 4)) where
  r := nhRel
  iseqv := nhRel_equivalence

/-- Four-dimensional non-Hausdorff diffeological manifold obtained by gluing two copies of
$\mathbb{R}^4$ along `nhW1`, `nhW2`, and `nhW3`. -/
@[expose] def NonHausdorffManifold : Type :=
  Quotient nhSetoid

/-- Quotient diffeology on `NonHausdorffManifold` coinduced by the projection from
$\mathbb{R}^4 \sqcup \mathbb{R}^4$. -/
instance instDiffeologicalSpaceNonHausdorffManifold :
    DiffeologicalSpace NonHausdorffManifold :=
  TauCeti.Diffeology.instDiffeologicalSpaceQuotient nhSetoid

/-- Canonical quotient projection from $\mathbb{R}^4 \sqcup \mathbb{R}^4$ to
`NonHausdorffManifold`. -/
@[expose] def nhQuotProj :
    EuclideanSpace ℝ (Fin 4) ⊕ EuclideanSpace ℝ (Fin 4) → NonHausdorffManifold :=
  Quotient.mk nhSetoid

/-- The quotient projection `nhQuotProj` is a subduction. -/
theorem isSubduction_nhQuotProj : IsSubduction nhQuotProj :=
  isSubduction_quotient_mk nhSetoid

/-- The quotient projection `nhQuotProj` is smooth. -/
@[fun_prop]
theorem dSmooth_nhQuotProj : DSmooth nhQuotProj :=
  dSmooth_quotient_mk nhSetoid

end Gluing

/-! ### 3. The two injective Euclidean charts and their horizontal cohomology -/

section Charts

/-- First injective Euclidean chart $\mathbb{R}^4 \to$ `NonHausdorffManifold`. -/
@[expose] def nhChart₀ : EuclideanSpace ℝ (Fin 4) → NonHausdorffManifold :=
  nhQuotProj ∘ Sum.inl

/-- Second injective Euclidean chart $\mathbb{R}^4 \to$ `NonHausdorffManifold`. -/
@[expose] def nhChart₁ : EuclideanSpace ℝ (Fin 4) → NonHausdorffManifold :=
  nhQuotProj ∘ Sum.inr

/-- The first chart `nhChart₀` is smooth. -/
@[fun_prop]
theorem dSmooth_nhChart₀ : DSmooth nhChart₀ :=
  dSmooth_nhQuotProj.comp dSmooth_inl

/-- The second chart `nhChart₁` is smooth. -/
@[fun_prop]
theorem dSmooth_nhChart₁ : DSmooth nhChart₁ :=
  dSmooth_nhQuotProj.comp dSmooth_inr

/-- The first chart `nhChart₀` is injective. -/
theorem nhChart₀_injective : Function.Injective nhChart₀ :=
  fun _ _ h ↦ Quotient.exact h

/-- The second chart `nhChart₁` is injective. -/
theorem nhChart₁_injective : Function.Injective nhChart₁ :=
  fun _ _ h ↦ Quotient.exact h

/-- Characterization of when `nhChart₀ z = nhChart₁ w`. -/
theorem nhChart₀_eq_nhChart₁_iff {z w : EuclideanSpace ℝ (Fin 4)} :
    nhChart₀ z = nhChart₁ w ↔
      (z ∈ nhW1 ∧ w = z - nhE0) ∨ (z ∈ nhW2 ∧ w = z - nhE1) ∨ (z ∈ nhW3 ∧ w = z) :=
  Quotient.eq (r := nhSetoid)

/-- Gluing identity on `nhW1`: `nhChart₀ z = nhChart₁ (z - nhE0)`. -/
theorem nhChart₀_eq_nhChart₁_of_mem_nhW1 {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ nhW1) :
    nhChart₀ z = nhChart₁ (z - nhE0) :=
  nhChart₀_eq_nhChart₁_iff.mpr (Or.inl ⟨hz, rfl⟩)

/-- Gluing identity on `nhW2`: `nhChart₀ z = nhChart₁ (z - nhE1)`. -/
theorem nhChart₀_eq_nhChart₁_of_mem_nhW2 {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ nhW2) :
    nhChart₀ z = nhChart₁ (z - nhE1) :=
  nhChart₀_eq_nhChart₁_iff.mpr (Or.inr (Or.inl ⟨hz, rfl⟩))

/-- Gluing identity on `nhW3`: `nhChart₀ z = nhChart₁ z`. -/
theorem nhChart₀_eq_nhChart₁_of_mem_nhW3 {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ nhW3) :
    nhChart₀ z = nhChart₁ z :=
  nhChart₀_eq_nhChart₁_iff.mpr (Or.inr (Or.inr ⟨hz, rfl⟩))

/-- `NonHausdorffManifold` is genuinely non-Hausdorff in its D-topology: the points
`nhChart₀ (0,0,0,0)` and `nhChart₁ (0,0,0,0)` are distinct yet admit no disjoint D-open
neighborhoods. -/
theorem not_t2Space_nonHausdorffManifold :
    ¬ @T2Space NonHausdorffManifold dTopology := by
  intro hT2
  have hne : nhChart₀ (nhPlanePt 0 0) ≠ nhChart₁ (nhPlanePt 0 0) := by
    rw [ne_eq, nhChart₀_eq_nhChart₁_iff]
    simp [mem_nhW1_iff, mem_nhW2_iff, mem_nhW3_iff]
  obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := @t2_separation _ dTopology hT2 _ _ hne
  have hU_open : IsOpen (nhChart₀ ⁻¹' U) :=
    isOpen_iff_preimages_plots.mp hU 4 nhChart₀ (dSmooth_nhChart₀ 4 id isPlot_id)
  have hV_open : IsOpen (nhChart₁ ⁻¹' V) :=
    isOpen_iff_preimages_plots.mp hV 4 nhChart₁ (dSmooth_nhChart₁ 4 id isPlot_id)
  obtain ⟨z, ⟨hzU, hzV⟩, hz3⟩ :=
    mem_closure_iff.mp (nhPlanePt_mem_closure_nhW3 0 0)
      (nhChart₀ ⁻¹' U ∩ nhChart₁ ⁻¹' V) (hU_open.inter hV_open) ⟨hxU, hxV⟩
  exact Set.disjoint_left.mp hUV hzU (nhChart₀_eq_nhChart₁_of_mem_nhW3 hz3 ▸ hzV)

/-- First chart packaged as an `OpenPlot` on `⊤ ⊆ ℝ⁴`. -/
@[expose] def nhOpenPlot₀ : OpenPlot NonHausdorffManifold :=
  OpenPlot.ofPlot nhChart₀ (dSmooth_nhChart₀ 4 id isPlot_id)

/-- Second chart packaged as an `OpenPlot` on `⊤ ⊆ ℝ⁴`. -/
@[expose] def nhOpenPlot₁ : OpenPlot NonHausdorffManifold :=
  OpenPlot.ofPlot nhChart₁ (dSmooth_nhChart₁ 4 id isPlot_id)

/-- Two-chart generating family `![nhOpenPlot₀, nhOpenPlot₁]` for `NonHausdorffManifold`. -/
@[expose] def nhCharts : Fin 2 → OpenPlot NonHausdorffManifold :=
  ![nhOpenPlot₀, nhOpenPlot₁]

/-- Index `0` of `nhCharts` is `nhOpenPlot₀`. -/
@[simp] theorem nhCharts_zero : nhCharts 0 = nhOpenPlot₀ := rfl

/-- Index `1` of `nhCharts` is `nhOpenPlot₁`. -/
@[simp] theorem nhCharts_one : nhCharts 1 = nhOpenPlot₁ := rfl

/-- Underlying map of `nhOpenPlot₀` is injective. -/
theorem nhOpenPlot₀_toFun_injective : Function.Injective nhOpenPlot₀.toFun :=
  fun _ _ h ↦ Subtype.ext (nhChart₀_injective h)

/-- Underlying map of `nhOpenPlot₁` is injective. -/
theorem nhOpenPlot₁_toFun_injective : Function.Injective nhOpenPlot₁.toFun :=
  fun _ _ h ↦ Subtype.ext (nhChart₁_injective h)

/-- Every chart in `nhCharts` has an injective underlying map. -/
theorem nhCharts_toFun_injective (i : Fin 2) : Function.Injective (nhCharts i).toFun := by
  fin_cases i
  · exact nhOpenPlot₀_toFun_injective
  · exact nhOpenPlot₁_toFun_injective

/-- The two-chart family `nhCharts` generates the diffeology of `NonHausdorffManifold`. -/
theorem isGeneratingFamily_nhCharts : IsGeneratingFamily nhCharts := by
  refine isGeneratingFamily_of_locallyLifts_sum nhCharts fun {m} p hp ↦ ?_
  let e : (EuclideanSpace ℝ (Fin 4) ⊕ EuclideanSpace ℝ (Fin 4)) →
      (nhCharts 0).domain ⊕ (nhCharts 1).domain :=
    Sum.elim (Sum.inl ∘ fun x ↦ ⟨x, trivial⟩) (Sum.inr ∘ fun x ↦ ⟨x, trivial⟩)
  have he : DSmooth e :=
    dSmooth_sumElim_iff.mpr
      ⟨dSmooth_inl.comp (dSmooth_id.subtype_mk fun _ ↦ trivial),
       dSmooth_inr.comp (dSmooth_id.subtype_mk fun _ ↦ trivial)⟩
  refine locallyLifts_iff.mpr fun z _ ↦ ?_
  obtain ⟨v, hv, hzv, -, lift, hlift, hEq⟩ :=
    locallyLifts_iff.mp (isSubduction_nhQuotProj.locallyLifts hp) z (mem_univ z)
  refine ⟨v, hv, hzv, subset_univ v, e ∘ lift, hlift.dSmooth_comp he, fun y hy ↦ ?_⟩
  have hcomp : Sum.elim (nhCharts 0).toFun (nhCharts 1).toFun (e (lift y)) =
      nhQuotProj (lift y) := by
    cases lift y <;> rfl
  exact hcomp.trans (hEq hy)

/-- Positive-degree horizontal cohomology of `nhChart₀` is trivial (`Subsingleton`). -/
theorem subsingleton_horizCohomology_nhChart₀ (k : ℕ) :
    Subsingleton (HorizCohomology (k + 1) nhChart₀) := by
  have := DeRhamCohomology.subsingleton_euclidean 4 k ℝ
  exact (horizCohomEquivOfInjective (k + 1) nhChart₀_injective).toEquiv.subsingleton

/-- Positive-degree horizontal cohomology of `nhChart₁` is trivial (`Subsingleton`). -/
theorem subsingleton_horizCohomology_nhChart₁ (k : ℕ) :
    Subsingleton (HorizCohomology (k + 1) nhChart₁) := by
  have := DeRhamCohomology.subsingleton_euclidean 4 k ℝ
  exact (horizCohomEquivOfInjective (k + 1) nhChart₁_injective).toEquiv.subsingleton

/-- Positive-degree horizontal cohomology of `nhOpenPlot₀.toFun` is trivial (`Subsingleton`). -/
theorem subsingleton_horizCohomology_nhOpenPlot₀ (k : ℕ) :
    Subsingleton (HorizCohomology (k + 1) nhOpenPlot₀.toFun) := by
  have : Subsingleton (RealDeRhamCohomology (k + 1) nhOpenPlot₀.domain) :=
    DeRhamCohomology.subsingleton_of_starConvex isOpen_univ (starConvex_univ 0)
  exact (horizCohomEquivOfInjective (k + 1) nhOpenPlot₀_toFun_injective).toEquiv.subsingleton

/-- Positive-degree horizontal cohomology of `nhOpenPlot₁.toFun` is trivial (`Subsingleton`). -/
theorem subsingleton_horizCohomology_nhOpenPlot₁ (k : ℕ) :
    Subsingleton (HorizCohomology (k + 1) nhOpenPlot₁.toFun) := by
  have : Subsingleton (RealDeRhamCohomology (k + 1) nhOpenPlot₁.domain) :=
    DeRhamCohomology.subsingleton_of_starConvex isOpen_univ (starConvex_univ 0)
  exact (horizCohomEquivOfInjective (k + 1) nhOpenPlot₁_toFun_injective).toEquiv.subsingleton

/-- Positive-degree horizontal cohomology of each chart in `nhCharts` is trivial. -/
theorem subsingleton_horizCohomology_nhCharts (i : Fin 2) (k : ℕ) :
    Subsingleton (HorizCohomology (k + 1) (nhCharts i).toFun) := by
  fin_cases i
  · exact subsingleton_horizCohomology_nhOpenPlot₀ k
  · exact subsingleton_horizCohomology_nhOpenPlot₁ k

/-- Pullback in horizontal cohomology along `nhChart₀` vanishes in all positive degrees. -/
theorem horizPullbackCohom_nhChart₀_eq_zero (k : ℕ) :
    horizPullbackCohom (k + 1) nhChart₀ dSmooth_nhChart₀ = 0 :=
  have := subsingleton_horizCohomology_nhChart₀ k; Subsingleton.elim _ _

/-- Pullback in horizontal cohomology along `nhChart₁` vanishes in all positive degrees. -/
theorem horizPullbackCohom_nhChart₁_eq_zero (k : ℕ) :
    horizPullbackCohom (k + 1) nhChart₁ dSmooth_nhChart₁ = 0 :=
  have := subsingleton_horizCohomology_nhChart₁ k; Subsingleton.elim _ _

/-- Pullback in horizontal cohomology along `nhOpenPlot₀.toFun` vanishes in positive degrees. -/
theorem horizPullbackCohom_nhOpenPlot₀_eq_zero (k : ℕ) :
    horizPullbackCohom (k + 1) nhOpenPlot₀.toFun nhOpenPlot₀.dSmooth_toFun = 0 :=
  have := subsingleton_horizCohomology_nhOpenPlot₀ k; Subsingleton.elim _ _

/-- Pullback in horizontal cohomology along `nhOpenPlot₁.toFun` vanishes in positive degrees. -/
theorem horizPullbackCohom_nhOpenPlot₁_eq_zero (k : ℕ) :
    horizPullbackCohom (k + 1) nhOpenPlot₁.toFun nhOpenPlot₁.dSmooth_toFun = 0 :=
  have := subsingleton_horizCohomology_nhOpenPlot₁ k; Subsingleton.elim _ _

/-- Pullback in horizontal cohomology along each chart in `nhCharts` vanishes in positive
degrees. -/
theorem horizPullbackCohom_nhCharts_eq_zero (i : Fin 2) (k : ℕ) :
    horizPullbackCohom (k + 1) (nhCharts i).toFun (nhCharts i).dSmooth_toFun = 0 :=
  have := subsingleton_horizCohomology_nhCharts i k; Subsingleton.elim _ _

/-- Full De Rham cohomology pullback along `nhChart₀` vanishes in all positive degrees. -/
theorem deRhamCohomology_map_nhChart₀_eq_zero (k : ℕ) :
    DeRhamCohomology.map (k := k + 1) (V := ℝ) dSmooth_nhChart₀ = 0 :=
  have := DeRhamCohomology.subsingleton_euclidean 4 k ℝ; Subsingleton.elim _ _

/-- Full De Rham cohomology pullback along `nhChart₁` vanishes in all positive degrees. -/
theorem deRhamCohomology_map_nhChart₁_eq_zero (k : ℕ) :
    DeRhamCohomology.map (k := k + 1) (V := ℝ) dSmooth_nhChart₁ = 0 :=
  have := DeRhamCohomology.subsingleton_euclidean 4 k ℝ; Subsingleton.elim _ _

/-- Full De Rham cohomology pullback along `nhOpenPlot₀.toFun` vanishes in positive degrees. -/
theorem deRhamCohomology_map_nhOpenPlot₀_eq_zero (k : ℕ) :
    DeRhamCohomology.map (k := k + 1) (V := ℝ) nhOpenPlot₀.dSmooth_toFun = 0 :=
  have : Subsingleton (RealDeRhamCohomology (k + 1) nhOpenPlot₀.domain) :=
    DeRhamCohomology.subsingleton_of_starConvex isOpen_univ (starConvex_univ 0)
  Subsingleton.elim _ _

/-- Full De Rham cohomology pullback along `nhOpenPlot₁.toFun` vanishes in positive degrees. -/
theorem deRhamCohomology_map_nhOpenPlot₁_eq_zero (k : ℕ) :
    DeRhamCohomology.map (k := k + 1) (V := ℝ) nhOpenPlot₁.dSmooth_toFun = 0 :=
  have : Subsingleton (RealDeRhamCohomology (k + 1) nhOpenPlot₁.domain) :=
    DeRhamCohomology.subsingleton_of_starConvex isOpen_univ (starConvex_univ 0)
  Subsingleton.elim _ _

/-- Full De Rham cohomology pullback along each chart in `nhCharts` vanishes in positive
degrees. -/
theorem deRhamCohomology_map_nhCharts_eq_zero (i : Fin 2) (k : ℕ) :
    DeRhamCohomology.map (k := k + 1) (V := ℝ) (nhCharts i).dSmooth_toFun = 0 := by
  fin_cases i
  · exact deRhamCohomology_map_nhOpenPlot₀_eq_zero k
  · exact deRhamCohomology_map_nhOpenPlot₁_eq_zero k

end Charts

/-! ### 4. The two closed `1`-forms `nhForm₀` and `nhForm₁` -/

section ClosedOneForms

/-- Coordinate differential `1`-form $dx_i \in \Omega^1(\mathbb{R}^4)$ for `i : Fin 4`. -/
@[expose] def nhCoordForm (i : Fin 4) : RealDifferentialForm 1 (EuclideanSpace ℝ (Fin 4)) :=
  DifferentialForm.pullback (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.dSmooth DifferentialForm.dx

private def nhProjDSmooth (i : Fin 4) : DSmoothMap (EuclideanSpace ℝ (Fin 4)) ℝ :=
  ⟨EuclideanSpace.proj (𝕜 := ℝ) i, (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.dSmooth⟩

private lemma extDeriv_ofDSmoothMap_nhProjDSmooth (i : Fin 4) :
    DifferentialForm.extDeriv (DifferentialForm.ofDSmoothMap (nhProjDSmooth i)) =
      nhCoordForm i := by
  have h0 : DifferentialForm.pullback (nhProjDSmooth i).dSmooth
      ((DifferentialForm.zeroFormLinearEquiv ℝ ℝ).symm (DSmoothMap.id ℝ)) =
      DifferentialForm.ofDSmoothMap (nhProjDSmooth i) := by
    ext m p hp z v; rfl
  rw [← h0, ← DifferentialForm.pullback_extDeriv,
    DifferentialForm.extDeriv_zeroFormLinearEquiv_symm_id]
  rfl

/-- Every coordinate `1`-form `nhCoordForm i` on $\mathbb{R}^4$ is closed. -/
@[simp]
theorem extDeriv_nhCoordForm (i : Fin 4) :
    DifferentialForm.extDeriv (nhCoordForm i) = 0 := by
  rw [← extDeriv_ofDSmoothMap_nhProjDSmooth i, DifferentialForm.extDeriv_extDeriv]

private lemma nhCoordForm_evalPlot_eq_of_chart_eq (i : Fin 4) {m : ℕ}
    {H H' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 4)}
    (hH : IsPlot H) (hH' : IsPlot H') (heq : nhChart₀ ∘ H = nhChart₁ ∘ H') :
    (nhCoordForm i).evalPlot H hH = (nhCoordForm i).evalPlot H' hH' := by
  ext z v
  have hz : nhChart₀ (H z) = nhChart₁ (H' z) := congrFun heq z
  have hH_cont : Continuous H := hH.contDiff.continuous
  have hloc : ∃ c : EuclideanSpace ℝ (Fin 4), H' =ᶠ[𝓝 z] fun y ↦ H y - c := by
    rcases nhChart₀_eq_nhChart₁_iff.mp hz with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨h3, -⟩
    · refine ⟨nhE0, ?_⟩
      filter_upwards [(isOpen_nhW1.preimage hH_cont).mem_nhds h1] with y hy
      rcases nhChart₀_eq_nhChart₁_iff.mp (congrFun heq y) with ⟨-, h⟩ | ⟨hy2, -⟩ | ⟨hy3, -⟩
      · exact h
      · exact False.elim (Set.disjoint_left.mp disjoint_nhW1_nhW2 hy hy2)
      · exact False.elim (Set.disjoint_left.mp disjoint_nhW1_nhW3 hy hy3)
    · refine ⟨nhE1, ?_⟩
      filter_upwards [(isOpen_nhW2.preimage hH_cont).mem_nhds h2] with y hy
      rcases nhChart₀_eq_nhChart₁_iff.mp (congrFun heq y) with ⟨hy1, -⟩ | ⟨-, h⟩ | ⟨hy3, -⟩
      · exact False.elim (Set.disjoint_left.mp disjoint_nhW1_nhW2 hy1 hy)
      · exact h
      · exact False.elim (Set.disjoint_left.mp disjoint_nhW2_nhW3 hy hy3)
    · refine ⟨0, ?_⟩
      filter_upwards [(isOpen_nhW3.preimage hH_cont).mem_nhds h3] with y hy
      rcases nhChart₀_eq_nhChart₁_iff.mp (congrFun heq y) with ⟨hy1, -⟩ | ⟨hy2, -⟩ | ⟨-, h⟩
      · exact False.elim (Set.disjoint_left.mp disjoint_nhW1_nhW3 hy1 hy)
      · exact False.elim (Set.disjoint_left.mp disjoint_nhW2_nhW3 hy2 hy)
      · simp [h]
  obtain ⟨c, hc⟩ := hloc
  have hproj : ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ H') =ᶠ[𝓝 z]
      (fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (H y) - c i) := by
    filter_upwards [hc] with y hy
    simp [hy]
  have hfderiv : fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ H') z =
      fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ H) z := by
    rw [hproj.fderiv_eq]
    exact fderiv_sub_const (c i)
  change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ H) z (v 0) =
    fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ H') z (v 0)
  rw [hfderiv]

/-- The pair `(nhCoordForm i, nhCoordForm i)` on $\mathbb{R}^4 \sqcup \mathbb{R}^4$ is
`nhQuotProj`-horizontal for every coordinate `i : Fin 4`. -/
theorem isHorizontalForm_nhQuotProj_coord (i : Fin 4) :
    (sumFormLinearEquiv 1 (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))).symm
      (nhCoordForm i, nhCoordForm i) ∈ horizForms 1 nhQuotProj := by
  let θ := (sumFormLinearEquiv 1 (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))).symm
    (nhCoordForm i, nhCoordForm i)
  have hInl : ∀ {m} (H : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 4)) (hH : IsPlot H),
      θ.evalPlot (Sum.inl ∘ H) (hH.dSmooth_comp dSmooth_inl) = (nhCoordForm i).evalPlot H hH :=
    fun H hH ↦ congrArg (fun η : RealDifferentialForm 1 _ ↦ η.evalPlot H hH)
      (sumFormLinearEquiv_symm_inl 1 _ _ (nhCoordForm i) (nhCoordForm i))
  have hInr : ∀ {m} (H : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 4)) (hH : IsPlot H),
      θ.evalPlot (Sum.inr ∘ H) (hH.dSmooth_comp dSmooth_inr) = (nhCoordForm i).evalPlot H hH :=
    fun H hH ↦ congrArg (fun η : RealDifferentialForm 1 _ ↦ η.evalPlot H hH)
      (sumFormLinearEquiv_symm_inr 1 _ _ (nhCoordForm i) (nhCoordForm i))
  intro m h h' hh hh' heq
  rcases isPlot_sum_iff.mp hh with ⟨H, hH, rfl⟩ | ⟨H, hH, rfl⟩ <;>
    rcases isPlot_sum_iff.mp hh' with ⟨H', hH', rfl⟩ | ⟨H', hH', rfl⟩
  · rw [hInl H hH, hInl H' hH']
    exact (nhCoordForm i).evalPlot_congr
      (funext fun z ↦ nhChart₀_injective (congrFun heq z))
  · rw [hInl H hH, hInr H' hH']
    exact nhCoordForm_evalPlot_eq_of_chart_eq i hH hH' heq
  · rw [hInr H hH, hInl H' hH']
    exact (nhCoordForm_evalPlot_eq_of_chart_eq i hH' hH heq.symm).symm
  · rw [hInr H hH, hInr H' hH']
    exact (nhCoordForm i).evalPlot_congr
      (funext fun z ↦ nhChart₁_injective (congrFun heq z))

/-- Global coordinate `1`-form on `NonHausdorffManifold` descending from `(dx_i, dx_i)`. -/
def nhCoordFormOnManifold (i : Fin 4) :
    RealDifferentialForm 1 NonHausdorffManifold :=
  (subductionHorizLinearEquiv 1 isSubduction_nhQuotProj).symm
    ⟨(sumFormLinearEquiv 1 (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))).symm
        (nhCoordForm i, nhCoordForm i),
      isHorizontalForm_nhQuotProj_coord i⟩

private lemma pullback_nhQuotProj_nhCoordFormOnManifold (i : Fin 4) :
    DifferentialForm.pullback dSmooth_nhQuotProj (nhCoordFormOnManifold i) =
      (sumFormLinearEquiv 1 (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))).symm
        (nhCoordForm i, nhCoordForm i) :=
  congrArg Subtype.val ((subductionHorizLinearEquiv 1 isSubduction_nhQuotProj).apply_symm_apply _)

/-- Pullback of `nhCoordFormOnManifold i` along `nhChart₀` is `nhCoordForm i`. -/
@[simp]
theorem pullback_nhChart₀_nhCoordFormOnManifold (i : Fin 4) :
    DifferentialForm.pullback dSmooth_nhChart₀ (nhCoordFormOnManifold i) = nhCoordForm i := by
  change DifferentialForm.pullback dSmooth_inl
    (DifferentialForm.pullback dSmooth_nhQuotProj (nhCoordFormOnManifold i)) = nhCoordForm i
  rw [pullback_nhQuotProj_nhCoordFormOnManifold i, sumFormLinearEquiv_symm_inl]

/-- Pullback of `nhCoordFormOnManifold i` along `nhChart₁` is `nhCoordForm i`. -/
@[simp]
theorem pullback_nhChart₁_nhCoordFormOnManifold (i : Fin 4) :
    DifferentialForm.pullback dSmooth_nhChart₁ (nhCoordFormOnManifold i) = nhCoordForm i := by
  change DifferentialForm.pullback dSmooth_inr
    (DifferentialForm.pullback dSmooth_nhQuotProj (nhCoordFormOnManifold i)) = nhCoordForm i
  rw [pullback_nhQuotProj_nhCoordFormOnManifold i, sumFormLinearEquiv_symm_inr]

/-- Every global coordinate `1`-form `nhCoordFormOnManifold i` is closed. -/
theorem nhCoordFormOnManifold_mem_closedForms (i : Fin 4) :
    nhCoordFormOnManifold i ∈ DifferentialForm.closedForms 1 NonHausdorffManifold ℝ := by
  rw [DifferentialForm.mem_closedForms_iff]
  apply DifferentialForm.pullback_injective_of_isSubduction isSubduction_nhQuotProj
  apply (sumFormLinearEquiv 2 (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))).injective
  rw [map_zero, map_zero, sumFormLinearEquiv_apply]
  apply Prod.ext
  · change DifferentialForm.pullback dSmooth_nhChart₀
      (DifferentialForm.extDeriv (nhCoordFormOnManifold i)) = 0
    rw [DifferentialForm.pullback_extDeriv, pullback_nhChart₀_nhCoordFormOnManifold i,
      extDeriv_nhCoordForm i]
  · change DifferentialForm.pullback dSmooth_nhChart₁
      (DifferentialForm.extDeriv (nhCoordFormOnManifold i)) = 0
    rw [DifferentialForm.pullback_extDeriv, pullback_nhChart₁_nhCoordFormOnManifold i,
      extDeriv_nhCoordForm i]

/-- First closed `1`-form on `NonHausdorffManifold`, pulling back to $dx_0$ on both charts. -/
def nhForm₀ : RealDifferentialForm 1 NonHausdorffManifold :=
  nhCoordFormOnManifold 0

/-- Second closed `1`-form on `NonHausdorffManifold`, pulling back to $dx_1$ on both charts. -/
def nhForm₁ : RealDifferentialForm 1 NonHausdorffManifold :=
  nhCoordFormOnManifold 1

/-- Pullback of `nhForm₀` along `nhChart₀` is `nhCoordForm 0`. -/
@[simp]
theorem pullback_nhChart₀_nhForm₀ :
    DifferentialForm.pullback dSmooth_nhChart₀ nhForm₀ = nhCoordForm 0 :=
  pullback_nhChart₀_nhCoordFormOnManifold 0

/-- Pullback of `nhForm₀` along `nhChart₁` is `nhCoordForm 0`. -/
@[simp]
theorem pullback_nhChart₁_nhForm₀ :
    DifferentialForm.pullback dSmooth_nhChart₁ nhForm₀ = nhCoordForm 0 :=
  pullback_nhChart₁_nhCoordFormOnManifold 0

/-- Pullback of `nhForm₁` along `nhChart₀` is `nhCoordForm 1`. -/
@[simp]
theorem pullback_nhChart₀_nhForm₁ :
    DifferentialForm.pullback dSmooth_nhChart₀ nhForm₁ = nhCoordForm 1 :=
  pullback_nhChart₀_nhCoordFormOnManifold 1

/-- Pullback of `nhForm₁` along `nhChart₁` is `nhCoordForm 1`. -/
@[simp]
theorem pullback_nhChart₁_nhForm₁ :
    DifferentialForm.pullback dSmooth_nhChart₁ nhForm₁ = nhCoordForm 1 :=
  pullback_nhChart₁_nhCoordFormOnManifold 1

/-- The `1`-form `nhForm₀` is closed. -/
theorem nhForm₀_mem_closedForms :
    nhForm₀ ∈ DifferentialForm.closedForms 1 NonHausdorffManifold ℝ :=
  nhCoordFormOnManifold_mem_closedForms 0

/-- The `1`-form `nhForm₁` is closed. -/
theorem nhForm₁_mem_closedForms :
    nhForm₁ ∈ DifferentialForm.closedForms 1 NonHausdorffManifold ℝ :=
  nhCoordFormOnManifold_mem_closedForms 1

end ClosedOneForms

/-! ### 5. Non-exactness of `nhForm₀ ∧ nhForm₁` and non-vanishing cup product -/

section NonVanishingCup

private def nhBeta : RealDifferentialForm 1 (EuclideanSpace ℝ (Fin 4)) :=
  DifferentialForm.wedge (DifferentialForm.ofDSmoothMap (nhProjDSmooth 0)) (nhCoordForm 1)

private lemma extDeriv_nhBeta :
    DifferentialForm.extDeriv nhBeta =
      DifferentialForm.wedge (nhCoordForm 0) (nhCoordForm 1) := by
  change DifferentialForm.extDeriv
      (DifferentialForm.wedge (DifferentialForm.ofDSmoothMap (nhProjDSmooth 0))
        (nhCoordForm 1)) = _
  rw [DifferentialForm.extDeriv_wedge, extDeriv_nhCoordForm 1, map_zero, map_zero,
    smul_zero, add_zero, extDeriv_ofDSmoothMap_nhProjDSmooth 0]
  rfl

private lemma pullback_sub_const_ofDSmoothMap_nhProjDSmooth
    (c : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    DifferentialForm.pullback (contDiff_id.sub contDiff_const :
        ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z - c)).dSmooth
      (DifferentialForm.ofDSmoothMap (nhProjDSmooth i)) =
      DifferentialForm.ofDSmoothMap (nhProjDSmooth i) -
        (c i) • DifferentialForm.one (EuclideanSpace ℝ (Fin 4)) := by
  ext m p hp z v
  simp [DifferentialForm.pullback_evalPlot, DifferentialForm.ofDSmoothMap_evalPlot,
    DifferentialForm.sub_evalPlot, DifferentialForm.smul_evalPlot,
    DifferentialForm.one_evalPlot, nhProjDSmooth]

private lemma pullback_sub_const_nhCoordForm (c : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    DifferentialForm.pullback (contDiff_id.sub contDiff_const :
        ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z - c)).dSmooth
      (nhCoordForm i) = nhCoordForm i := by
  rw [← extDeriv_ofDSmoothMap_nhProjDSmooth i, DifferentialForm.pullback_extDeriv,
    pullback_sub_const_ofDSmoothMap_nhProjDSmooth c i, map_sub, map_smul,
    DifferentialForm.extDeriv_one, smul_zero, sub_zero]

private lemma pullback_sub_const_nhBeta (c : EuclideanSpace ℝ (Fin 4)) :
    DifferentialForm.pullback (contDiff_id.sub contDiff_const :
        ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z - c)).dSmooth nhBeta =
      nhBeta - (c 0) • nhCoordForm 1 := by
  change DifferentialForm.pullback _
      (DifferentialForm.wedge (DifferentialForm.ofDSmoothMap (nhProjDSmooth 0))
        (nhCoordForm 1)) = _
  rw [DifferentialForm.pullback_wedge, pullback_sub_const_ofDSmoothMap_nhProjDSmooth c 0,
    pullback_sub_const_nhCoordForm c 1, map_sub, LinearMap.sub_apply,
    map_smul, LinearMap.smul_apply, DifferentialForm.wedge_one_left]
  rfl

private lemma exists_primitive_of_extDeriv_eq_wedge_coord
    {α : RealDifferentialForm 1 (EuclideanSpace ℝ (Fin 4))}
    (hα : DifferentialForm.extDeriv α =
      DifferentialForm.wedge (nhCoordForm 0) (nhCoordForm 1)) :
    ∃ h : DSmoothMap (EuclideanSpace ℝ (Fin 4)) ℝ,
      α = nhBeta + DifferentialForm.extDeriv (DifferentialForm.ofDSmoothMap h) := by
  have hclosed : α - nhBeta ∈ DifferentialForm.closedForms 1 (EuclideanSpace ℝ (Fin 4)) ℝ := by
    rw [DifferentialForm.mem_closedForms_iff, map_sub, hα, extDeriv_nhBeta, sub_self]
  have := DeRhamCohomology.subsingleton_euclidean 4 0 ℝ
  have hzero : DeRhamCohomology.mk ⟨α - nhBeta, hclosed⟩ = 0 := Subsingleton.elim _ _
  rw [DeRhamCohomology.mk_eq_zero_iff, DifferentialForm.mem_exactForms_succ_iff] at hzero
  obtain ⟨φ, hφ⟩ := hzero
  let h : DSmoothMap (EuclideanSpace ℝ (Fin 4)) ℝ :=
    DifferentialForm.zeroFormLinearEquiv (EuclideanSpace ℝ (Fin 4)) ℝ φ
  have hof : DifferentialForm.ofDSmoothMap h = φ :=
    (DifferentialForm.zeroFormLinearEquiv (EuclideanSpace ℝ (Fin 4)) ℝ).symm_apply_apply φ
  refine ⟨h, ?_⟩
  rw [hof, hφ, add_sub_cancel]

private lemma exists_const_on_closure_of_gluing
    {η : RealDifferentialForm 1 NonHausdorffManifold}
    {h₀ h₁ : DSmoothMap (EuclideanSpace ℝ (Fin 4)) ℝ}
    (hη₀ : DifferentialForm.pullback dSmooth_nhChart₀ η =
      nhBeta + DifferentialForm.extDeriv (DifferentialForm.ofDSmoothMap h₀))
    (hη₁ : DifferentialForm.pullback dSmooth_nhChart₁ η =
      nhBeta + DifferentialForm.extDeriv (DifferentialForm.ofDSmoothMap h₁))
    {W : Set (EuclideanSpace ℝ (Fin 4))} (hW_open : IsOpen W) (hW_conv : Convex ℝ W)
    (c : EuclideanSpace ℝ (Fin 4))
    (hglue : ∀ z ∈ W, nhChart₀ z = nhChart₁ (z - c)) :
    ∃ a : ℝ, ∀ z ∈ closure W, h₀ z - h₁ (z - c) + c 0 * z 1 = a := by
  let T : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun z ↦ z - c
  have hT_cd : ContDiff ℝ ∞ T := contDiff_id.sub contDiff_const
  have hT : DSmooth T := hT_cd.dSmooth
  let gFun : EuclideanSpace ℝ (Fin 4) → ℝ := fun z ↦ h₀ z - h₁ (T z) + c 0 * z 1
  have hg_cd : ContDiff ℝ ∞ gFun :=
    (h₀.dSmooth.contDiff.sub (h₁.dSmooth.contDiff.comp hT_cd)).add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)
  let g : DSmoothMap (EuclideanSpace ℝ (Fin 4)) ℝ := ⟨gFun, hg_cd.dSmooth⟩
  have hof_g : DifferentialForm.ofDSmoothMap g =
      DifferentialForm.ofDSmoothMap h₀ -
        DifferentialForm.pullback hT (DifferentialForm.ofDSmoothMap h₁) +
        (c 0) • DifferentialForm.ofDSmoothMap (nhProjDSmooth 1) := by
    ext m p hp z v
    simp [DifferentialForm.ofDSmoothMap_evalPlot, DifferentialForm.pullback_evalPlot,
      DifferentialForm.add_evalPlot, DifferentialForm.sub_evalPlot,
      DifferentialForm.smul_evalPlot, g, gFun, T, nhProjDSmooth]
  have hd_g : DifferentialForm.extDeriv (DifferentialForm.ofDSmoothMap g) =
      DifferentialForm.pullback dSmooth_nhChart₀ η -
        DifferentialForm.pullback hT (DifferentialForm.pullback dSmooth_nhChart₁ η) := by
    rw [hof_g, map_add, map_sub, map_smul, ← DifferentialForm.pullback_extDeriv,
      extDeriv_ofDSmoothMap_nhProjDSmooth 1, hη₀, hη₁, map_add,
      pullback_sub_const_nhBeta c]
    abel
  have hfderiv_zero : W.EqOn (fderiv ℝ gFun) 0 := by
    intro z hz
    have heq_plots : EqOn nhChart₀ (nhChart₁ ∘ T) W := fun y hy ↦ hglue y hy
    have heval : (DifferentialForm.pullback dSmooth_nhChart₀ η).evalPlot id isPlot_id z =
        (DifferentialForm.pullback hT
          (DifferentialForm.pullback dSmooth_nhChart₁ η)).evalPlot id isPlot_id z := by
      change η.evalPlot nhChart₀ (dSmooth_nhChart₀ 4 id isPlot_id) z =
        η.evalPlot (nhChart₁ ∘ T)
          (isPlot_reparam (dSmooth_nhChart₁ 4 id isPlot_id) hT_cd) z
      exact η.evalPlot_eq_of_eqOn _ _ hW_open hz heq_plots
    have hdg_zero : (DifferentialForm.extDeriv (DifferentialForm.ofDSmoothMap g)).evalPlot
        id isPlot_id z = 0 := by
      rw [hd_g, DifferentialForm.sub_evalPlot, Pi.sub_apply, heval, sub_self]
    ext v
    have hv := DFunLike.congr_fun hdg_zero (fun _ ↦ v)
    have hcomp : (DifferentialForm.ofDSmoothMap g).evalPlot id isPlot_id =
        fun w ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 0)
          (gFun w) := rfl
    rw [DifferentialForm.extDeriv_evalPlot, hcomp, _root_.extDeriv_constOfIsEmpty gFun z] at hv
    exact hv
  obtain ⟨a, ha⟩ := hW_open.exists_is_const_of_fderiv_eq_zero hW_conv.isPreconnected
    (hg_cd.differentiable (by simp)).differentiableOn hfderiv_zero
  exact ⟨a, fun z hz ↦
    closure_minimal (fun w hw ↦ ha w hw) (isClosed_singleton.preimage hg_cd.continuous) hz⟩

/-- **Main non-exactness theorem**: the cup product
`[nhForm₀] ∪ [nhForm₁] ∈ H²(NonHausdorffManifold)` is nonzero. -/
theorem cup_nhForm₀_nhForm₁_ne_zero :
    DeRhamCohomology.cup
      (DeRhamCohomology.mk ⟨nhForm₀, nhForm₀_mem_closedForms⟩)
      (DeRhamCohomology.mk ⟨nhForm₁, nhForm₁_mem_closedForms⟩) ≠ 0 := by
  intro hzero
  rw [DeRhamCohomology.cup_mk, DeRhamCohomology.mk_eq_zero_iff,
    DifferentialForm.mem_exactForms_succ_iff] at hzero
  obtain ⟨η, hη⟩ := hzero
  have hdη₀ : DifferentialForm.extDeriv (DifferentialForm.pullback dSmooth_nhChart₀ η) =
      DifferentialForm.wedge (nhCoordForm 0) (nhCoordForm 1) := by
    rw [← DifferentialForm.pullback_extDeriv, hη, DifferentialForm.pullback_wedge,
      pullback_nhChart₀_nhForm₀, pullback_nhChart₀_nhForm₁]
  have hdη₁ : DifferentialForm.extDeriv (DifferentialForm.pullback dSmooth_nhChart₁ η) =
      DifferentialForm.wedge (nhCoordForm 0) (nhCoordForm 1) := by
    rw [← DifferentialForm.pullback_extDeriv, hη, DifferentialForm.pullback_wedge,
      pullback_nhChart₁_nhForm₀, pullback_nhChart₁_nhForm₁]
  obtain ⟨h₀, hh₀⟩ := exists_primitive_of_extDeriv_eq_wedge_coord hdη₀
  obtain ⟨h₁, hh₁⟩ := exists_primitive_of_extDeriv_eq_wedge_coord hdη₁
  obtain ⟨c₁, hc₁⟩ := exists_const_on_closure_of_gluing hh₀ hh₁ isOpen_nhW1 convex_nhW1 nhE0
    fun _ hz ↦ nhChart₀_eq_nhChart₁_of_mem_nhW1 hz
  obtain ⟨c₂, hc₂⟩ := exists_const_on_closure_of_gluing hh₀ hh₁ isOpen_nhW2 convex_nhW2 nhE1
    fun _ hz ↦ nhChart₀_eq_nhChart₁_of_mem_nhW2 hz
  obtain ⟨c₃, hc₃⟩ := exists_const_on_closure_of_gluing hh₀ hh₁ isOpen_nhW3 convex_nhW3 0
    fun z hz ↦ by simpa only [sub_zero] using nhChart₀_eq_nhChart₁_of_mem_nhW3 hz
  let a : ℝ → ℝ → ℝ := fun x y ↦ h₀ (nhPlanePt x y)
  let b : ℝ → ℝ → ℝ := fun x y ↦ h₁ (nhPlanePt x y)
  have heq₁ : ∀ x y : ℝ, a x y - b (x - 1) y + y = c₁ := fun x y ↦ by
    simpa only [a, b, nhPlanePt_sub_nhE0, nhPlanePt_one, nhE0_zero, one_mul] using
      hc₁ _ (nhPlanePt_mem_closure_nhW1 x y)
  have heq₂ : ∀ x y : ℝ, a x y - b x (y - 1) = c₂ := fun x y ↦ by
    simpa only [a, b, nhPlanePt_sub_nhE1, nhE1_zero, zero_mul, add_zero] using
      hc₂ _ (nhPlanePt_mem_closure_nhW2 x y)
  have heq₃ : ∀ x y : ℝ, a x y - b x y = c₃ := fun x y ↦ by
    simpa only [a, b, sub_zero, PiLp.zero_apply, zero_mul, add_zero] using
      hc₃ _ (nhPlanePt_mem_closure_nhW3 x y)
  have h10 := heq₁ 1 0
  have h11 := heq₁ 1 1
  have h210 := heq₂ 1 1
  have h201 := heq₂ 0 1
  have h300 := heq₃ 0 0
  have h310 := heq₃ 1 0
  have h301 := heq₃ 0 1
  norm_num at h10 h11 h210 h201
  linarith

/-- The cohomology class `[nhForm₀] ∈ H¹(NonHausdorffManifold)` is nonzero. -/
theorem nhForm₀_cohom_ne_zero :
    DeRhamCohomology.mk ⟨nhForm₀, nhForm₀_mem_closedForms⟩ ≠ 0 := by
  intro h
  apply cup_nhForm₀_nhForm₁_ne_zero
  rw [h, map_zero, LinearMap.zero_apply]

/-- The cohomology class `[nhForm₁] ∈ H¹(NonHausdorffManifold)` is nonzero. -/
theorem nhForm₁_cohom_ne_zero :
    DeRhamCohomology.mk ⟨nhForm₁, nhForm₁_mem_closedForms⟩ ≠ 0 := by
  intro h
  apply cup_nhForm₀_nhForm₁_ne_zero
  rw [h, map_zero]

end NonVanishingCup

end Papers.arxiv_2306_06478
