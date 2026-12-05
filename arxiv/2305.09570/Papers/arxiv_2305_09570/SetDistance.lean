module

/- Source paper attribution (adapted work):
   Adapted from: Talat Nazir and Sergei Silvestrov, "Common end points of multivalued mappings
   in ordered metric spaces", arXiv:2305.09570 (v1), https://arxiv.org/abs/2305.09570v1.
   Copyright (c) 2023 Talat Nazir and Sergei Silvestrov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Topology.FixedPoint.BoundedHyperspace
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Set Distances, Multivalued End Points, Iterates, and Partial Domination

Section 1 preliminaries,
`\label{CorollaryNazSe:1}` iterate setup, and `\label{CorollaryNazSe:6}` pair-correspondence setup
for `main.tex` (`arXiv:2305.09570v1`), reusing
`Metric.IsBoundedNonempty`, `Metric.BoundedNonemptys` (recalled as `BoundedNonempties`),
`Metric.IsBoundedNonemptyValued`, `Metric.subsetSupDist`, `Metric.subsetInfDist`,
`Function.multivaluedComp`, and `Function.IsMultivaluedFixedPt`. All results use standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2305_09570

/-! ### Bounded Nonempty Sets and Correspondences -/

section BoundedNonemptyBridge

/-- The class $B(X)$ of nonempty bounded subsets of a pseudometric space $X$, recalling
`Metric.BoundedNonemptys`. -/
abbrev BoundedNonempties (X : Type*) [PseudoMetricSpace X] := Metric.BoundedNonemptys X

/-- Every unordered pair $\{x, y\}$ in a pseudometric space is bounded and nonempty. -/
theorem isBoundedNonempty_pair {X : Type*} [PseudoMetricSpace X] (x y : X) :
    Metric.IsBoundedNonempty ({x, y} : Set X) :=
  Metric.isBoundedNonempty_iff.mpr
    ⟨Set.insert_nonempty x {y}, (Metric.isBoundedNonempty_singleton y).isBounded.insert x⟩

/-- Every affine line segment $[u, v]$ in a real seminormed space is bounded and nonempty. -/
theorem isBoundedNonempty_segment {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) : Metric.IsBoundedNonempty (segment ℝ u v) := by
  refine Metric.isBoundedNonempty_iff.mpr
    ⟨⟨u, left_mem_segment ℝ u v⟩, (Metric.isBounded_closedBall (x := u) (r := dist v u)).subset ?_⟩
  rintro _ ⟨a, b, _, hb, hab, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm,
    show a • u + b • v - u = b • (v - u) by
      calc a • u + b • v - u = a • u + b • v - (a + b) • u := by rw [hab, one_smul]
        _ = b • (v - u) := by rw [add_smul, smul_sub]; abel,
    norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  exact mul_le_of_le_one_left dist_nonneg (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Preimage under `OrderDual.ofDual` preserves `Metric.IsBoundedNonempty` on $X^{\mathrm{od}}$. -/
@[simp]
theorem isBoundedNonempty_orderDual_iff {X : Type*} [PseudoMetricSpace X] {s : Set X} :
    Metric.IsBoundedNonempty (OrderDual.ofDual ⁻¹' s) ↔ Metric.IsBoundedNonempty s := by
  simp only [Metric.isBoundedNonempty_iff, Metric.isBounded_iff]
  exact and_congr
    ⟨fun ⟨x, hx⟩ ↦ ⟨OrderDual.ofDual x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨OrderDual.toDual x, hx⟩⟩
    (exists_congr fun _ ↦
      ⟨fun h x hx y hy ↦ h (x := OrderDual.toDual x) hx (y := OrderDual.toDual y) hy,
       fun h x hx y hy ↦ h (x := OrderDual.ofDual x) hx (y := OrderDual.ofDual y) hy⟩)

/-- Every pair-valued mapping $x \mapsto \{f(x), g(x)\}$ is bounded-nonempty valued. -/
theorem isBoundedNonemptyValued_pair {X : Type*} [PseudoMetricSpace X] (f g : X → X) :
    Metric.IsBoundedNonemptyValued (fun x ↦ ({f x, g x} : Set X)) :=
  Metric.isBoundedNonemptyValued_iff.mpr fun x ↦ isBoundedNonempty_pair (f x) (g x)

/-- Equivalence of `Metric.IsBoundedNonemptyValued` under `OrderDual` conjugation. -/
theorem isBoundedNonemptyValued_orderDual_iff {X : Type*} [PseudoMetricSpace X]
    {T : X → Set X} :
    Metric.IsBoundedNonemptyValued
        (fun x : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' T (OrderDual.ofDual x)) ↔
      Metric.IsBoundedNonemptyValued T := by
  simp only [Metric.isBoundedNonemptyValued_iff, isBoundedNonempty_orderDual_iff]
  exact ⟨fun h x ↦ h (OrderDual.toDual x), fun h x ↦ h (OrderDual.ofDual x)⟩

end BoundedNonemptyBridge

/-! ### Diameter-Type Set Distances $\delta(A, B)$ and $D(A, B)$ -/

section SetDistanceBridge

/-- Triangle inequality $\delta(A, C) \le \delta(A, B) + \delta(B, C)$ on bounded nonempty sets. -/
theorem subsetSupDist_triangle {X : Type*} [PseudoMetricSpace X] {A B C : Set X}
    (hA : Metric.IsBoundedNonempty A) (hB : Metric.IsBoundedNonempty B)
    (hC : Metric.IsBoundedNonempty C) :
    Metric.subsetSupDist A C ≤ Metric.subsetSupDist A B + Metric.subsetSupDist B C := by
  obtain ⟨b, hb⟩ := hB.nonempty
  have hnn : 0 ≤ Metric.subsetSupDist A B + Metric.subsetSupDist B C :=
    add_nonneg Metric.subsetSupDist_nonneg Metric.subsetSupDist_nonneg
  exact (Metric.subsetSupDist_le_iff hA.isBounded hC.isBounded hnn).mpr fun a ha c hc ↦
    (dist_triangle a b c).trans (add_le_add
      (Metric.dist_le_subsetSupDist_of_mem hA.isBounded hB.isBounded ha hb)
      (Metric.dist_le_subsetSupDist_of_mem hB.isBounded hC.isBounded hb hc))

/-- Self-diameter bound $\delta(A, A) \le 2 \delta(A, B)$ for bounded nonempty sets $A, B$. -/
theorem subsetSupDist_self_le_two_mul {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA : Metric.IsBoundedNonempty A) (hB : Metric.IsBoundedNonempty B) :
    Metric.subsetSupDist A A ≤ 2 * Metric.subsetSupDist A B := by
  calc Metric.subsetSupDist A A
      ≤ Metric.subsetSupDist A B + Metric.subsetSupDist B A := subsetSupDist_triangle hA hB hA
    _ = 2 * Metric.subsetSupDist A B := by rw [Metric.subsetSupDist_comm B A, two_mul]

/-- Reverse triangle inequality $|\delta(A, B) - \delta(A, C)| \le \delta(B, C)$ on $B(X)$. -/
theorem abs_subsetSupDist_sub_le {X : Type*} [PseudoMetricSpace X] {A B C : Set X}
    (hA : Metric.IsBoundedNonempty A) (hB : Metric.IsBoundedNonempty B)
    (hC : Metric.IsBoundedNonempty C) :
    |Metric.subsetSupDist A B - Metric.subsetSupDist A C| ≤ Metric.subsetSupDist B C := by
  have h1 := subsetSupDist_triangle hA hC hB
  have h2 := subsetSupDist_triangle hA hB hC
  rw [Metric.subsetSupDist_comm C B] at h1
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Sandwich bound $\delta(A, B) \le D(A, B) + \delta(A, A) + \delta(B, B)$ on $B(X)$. -/
theorem subsetSupDist_le_subsetInfDist_add_diam {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA : Metric.IsBoundedNonempty A) (hB : Metric.IsBoundedNonempty B) :
    Metric.subsetSupDist A B ≤
      Metric.subsetInfDist A B + Metric.subsetSupDist A A + Metric.subsetSupDist B B := by
  suffices h : Metric.subsetSupDist A B - Metric.subsetSupDist A A - Metric.subsetSupDist B B ≤
      Metric.subsetInfDist A B by linarith
  refine (Metric.le_subsetInfDist hA.nonempty hB.nonempty).mpr fun a' ha' b' hb' ↦ ?_
  have hr : 0 ≤ dist a' b' + Metric.subsetSupDist A A + Metric.subsetSupDist B B := by
    linarith [dist_nonneg (x := a') (y := b'), Metric.subsetSupDist_nonneg (s := A) (t := A),
      Metric.subsetSupDist_nonneg (s := B) (t := B)]
  have hle := (Metric.subsetSupDist_le_iff hA.isBounded hB.isBounded hr).mpr fun a ha b hb ↦ by
    linarith [Metric.dist_le_subsetSupDist_of_mem hA.isBounded hA.isBounded ha ha',
      Metric.dist_le_subsetSupDist_of_mem hB.isBounded hB.isBounded hb' hb,
      dist_triangle4 a a' b' b]
  linarith

/-- Invariance of `Metric.subsetSupDist` under `OrderDual.ofDual` preimages. -/
@[simp]
theorem subsetSupDist_orderDual {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    Metric.subsetSupDist (OrderDual.ofDual ⁻¹' A) (OrderDual.ofDual ⁻¹' B) =
      Metric.subsetSupDist A B := by
  rw [Metric.subsetSupDist_def, Metric.subsetSupDist_def]; congr 1

/-- Invariance of `Metric.subsetInfDist` under `OrderDual.ofDual` preimages. -/
@[simp]
theorem subsetInfDist_orderDual {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    Metric.subsetInfDist (OrderDual.ofDual ⁻¹' A) (OrderDual.ofDual ⁻¹' B) =
      Metric.subsetInfDist A B := by
  rw [Metric.subsetInfDist_def, Metric.subsetInfDist_def]; congr 1

/-- Explicit four-distance maximum formula for $\delta(\{x_1, x_2\}, \{y_1, y_2\})$. -/
theorem subsetSupDist_pair_pair {X : Type*} [PseudoMetricSpace X] (x₁ x₂ y₁ y₂ : X) :
    Metric.subsetSupDist {x₁, x₂} {y₁, y₂} =
      max (max (dist x₁ y₁) (dist x₁ y₂)) (max (dist x₂ y₁) (dist x₂ y₂)) := by
  have hL := isBoundedNonempty_pair x₁ x₂; have hR := isBoundedNonempty_pair y₁ y₂
  have hnn : 0 ≤ max (max (dist x₁ y₁) (dist x₁ y₂)) (max (dist x₂ y₁) (dist x₂ y₂)) :=
    le_max_of_le_left (le_max_of_le_left dist_nonneg)
  refine le_antisymm ((Metric.subsetSupDist_le_iff hL.isBounded hR.isBounded hnn).mpr
    (by rintro a (rfl | rfl) b (rfl | rfl) <;> simp [le_max_of_le_left, le_max_of_le_right]))
    (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  all_goals exact Metric.dist_le_subsetSupDist_of_mem hL.isBounded hR.isBounded (by simp) (by simp)

private lemma dist_eq_zero_of_subsetSupDist_zero {X : Type*} [MetricSpace X] {A B : Set X}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hzero : Metric.subsetSupDist A B = 0) {a b : X} (ha : a ∈ A) (hb : b ∈ B) : a = b :=
  dist_eq_zero.mp (le_antisymm
    ((Metric.dist_le_subsetSupDist_of_mem hA hB ha hb).trans_eq hzero) dist_nonneg)

/-- On a metric space, $\delta(\{x\}, B) = 0$ for bounded nonempty $B$ iff $B = \{x\}$. -/
theorem subsetSupDist_singleton_left_eq_zero_iff {X : Type*} [MetricSpace X]
    {B : Set X} (hB : Metric.IsBoundedNonempty B) {x : X} :
    Metric.subsetSupDist {x} B = 0 ↔ B = {x} := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨y, hy⟩ := hB.nonempty
  have hxy := dist_eq_zero_of_subsetSupDist_zero Bornology.isBounded_singleton hB.isBounded
    hzero rfl hy
  exact Metric.eq_singleton_of_mem_of_subsetSupDist_singleton_zero hB (hxy ▸ hy) hzero

/-- On a metric space, $\delta(A, \{x\}) = 0$ for bounded nonempty $A$ iff $A = \{x\}$. -/
theorem subsetSupDist_singleton_right_eq_zero_iff {X : Type*} [MetricSpace X]
    {A : Set X} (hA : Metric.IsBoundedNonempty A) {x : X} :
    Metric.subsetSupDist A {x} = 0 ↔ A = {x} := by
  rw [Metric.subsetSupDist_comm, subsetSupDist_singleton_left_eq_zero_iff hA]

/-- On a metric space, $\delta(A, B) = 0$ for bounded nonempty $A, B$ iff $A = B = \{x\}$. -/
theorem subsetSupDist_eq_zero_iff {X : Type*} [MetricSpace X] {A B : Set X}
    (hA : Metric.IsBoundedNonempty A) (hB : Metric.IsBoundedNonempty B) :
    Metric.subsetSupDist A B = 0 ↔ ∃ x : X, A = {x} ∧ B = {x} := by
  refine ⟨fun hzero ↦ ?_, by rintro ⟨x, rfl, rfl⟩; simp⟩
  obtain ⟨x, hx⟩ := hA.nonempty
  obtain ⟨y, hy⟩ := hB.nonempty
  have hmem : ∀ b ∈ B, b = x := fun b hb ↦
    (dist_eq_zero_of_subsetSupDist_zero hA.isBounded hB.isBounded hzero hx hb).symm
  have hB_eq : B = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hmem y hy ▸ hy, hmem⟩
  rw [hB_eq, subsetSupDist_singleton_right_eq_zero_iff hA] at hzero
  exact ⟨x, hzero, hB_eq⟩

end SetDistanceBridge

/-! ### Multivalued Fixed Points and End Points -/

section FixedAndEndPoints

/-- The fixed-point set $F_T = \{x \in X : x \in T(x)\}$ of $T : X \to \mathcal{P}(X)$. -/
def multivaluedFixedPoints {X : Type*} (T : X → Set X) : Set X :=
  {x | Function.IsMultivaluedFixedPt T x}

/-- Definitional unfolding of `multivaluedFixedPoints`. -/
lemma multivaluedFixedPoints_def {X : Type*} (T : X → Set X) :
    multivaluedFixedPoints T = {x | Function.IsMultivaluedFixedPt T x} := by rfl

/-- Membership characterization for `multivaluedFixedPoints`. -/
@[simp, grind =]
lemma mem_multivaluedFixedPoints_iff {X : Type*} {T : X → Set X} {x : X} :
    x ∈ multivaluedFixedPoints T ↔ x ∈ T x := by
  rw [multivaluedFixedPoints_def, Set.mem_ofPred_eq, Function.isMultivaluedFixedPt_iff]

/-- The common fixed-point set $F_{S, T} = \{x \in X : x \in S(x) \text{ and } x \in T(x)\}$. -/
def commonMultivaluedFixedPoints {X : Type*} (S T : X → Set X) : Set X :=
  {x | Function.IsMultivaluedFixedPt S x ∧ Function.IsMultivaluedFixedPt T x}

/-- Definitional unfolding of `commonMultivaluedFixedPoints`. -/
lemma commonMultivaluedFixedPoints_def {X : Type*} (S T : X → Set X) :
    commonMultivaluedFixedPoints S T =
      {x | Function.IsMultivaluedFixedPt S x ∧ Function.IsMultivaluedFixedPt T x} := by rfl

/-- Membership characterization for `commonMultivaluedFixedPoints`. -/
@[simp, grind =]
lemma mem_commonMultivaluedFixedPoints_iff {X : Type*} {S T : X → Set X} {x : X} :
    x ∈ commonMultivaluedFixedPoints S T ↔ x ∈ S x ∧ x ∈ T x := by
  rw [commonMultivaluedFixedPoints_def, Set.mem_ofPred_eq, Function.isMultivaluedFixedPt_iff,
    Function.isMultivaluedFixedPt_iff]

/-- A point $x \in X$ is an *end point* of $T : X \to \mathcal{P}(X)$ if $T(x) = \{x\}$. -/
def IsMultivaluedEndPt {X : Type*} (T : X → Set X) (x : X) : Prop := T x = {x}

/-- Definitional unfolding of `IsMultivaluedEndPt`. -/
lemma isMultivaluedEndPt_def {X : Type*} (T : X → Set X) (x : X) :
    IsMultivaluedEndPt T x = (T x = {x}) := by rfl

/-- Unfolding characterization of `IsMultivaluedEndPt`. -/
@[grind =]
lemma isMultivaluedEndPt_iff {X : Type*} {T : X → Set X} {x : X} :
    IsMultivaluedEndPt T x ↔ T x = {x} := by rw [isMultivaluedEndPt_def]

/-- Every end point of $T$ is a multivalued fixed point of $T$. -/
lemma IsMultivaluedEndPt.isMultivaluedFixedPt {X : Type*} {T : X → Set X} {x : X}
    (h : IsMultivaluedEndPt T x) : Function.IsMultivaluedFixedPt T x := by
  rw [Function.isMultivaluedFixedPt_iff, isMultivaluedEndPt_iff.mp h]
  exact Set.mem_singleton x

/-- A point $x \in X$ is a *common end point* of $S, T$ if $S(x) = \{x\}$ and $T(x) = \{x\}$. -/
def IsCommonEndPt {X : Type*} (S T : X → Set X) (x : X) : Prop := S x = {x} ∧ T x = {x}

/-- Definitional unfolding of `IsCommonEndPt`. -/
lemma isCommonEndPt_def {X : Type*} (S T : X → Set X) (x : X) :
    IsCommonEndPt S T x = (S x = {x} ∧ T x = {x}) := by rfl

/-- Unfolding characterization of `IsCommonEndPt`. -/
@[grind =]
lemma isCommonEndPt_iff {X : Type*} {S T : X → Set X} {x : X} :
    IsCommonEndPt S T x ↔ S x = {x} ∧ T x = {x} := by rw [isCommonEndPt_def]

/-- Equivalence between `IsCommonEndPt` and the conjunction of `IsMultivaluedEndPt`. -/
lemma isCommonEndPt_iff_isMultivaluedEndPt {X : Type*} {S T : X → Set X} {x : X} :
    IsCommonEndPt S T x ↔ IsMultivaluedEndPt S x ∧ IsMultivaluedEndPt T x := Iff.rfl

/-- Left projection of `IsCommonEndPt`. -/
lemma IsCommonEndPt.left {X : Type*} {S T : X → Set X} {x : X} (h : IsCommonEndPt S T x) :
    IsMultivaluedEndPt S x := isMultivaluedEndPt_iff.mpr (isCommonEndPt_iff.mp h).1

/-- Right projection of `IsCommonEndPt`. -/
lemma IsCommonEndPt.right {X : Type*} {S T : X → Set X} {x : X} (h : IsCommonEndPt S T x) :
    IsMultivaluedEndPt T x := isMultivaluedEndPt_iff.mpr (isCommonEndPt_iff.mp h).2

/-- For $y \mapsto \{f(y)\}$, end points coincide with fixed points of $f$. -/
@[simp]
lemma isMultivaluedEndPt_singleton_iff {X : Type*} {f : X → X} {x : X} :
    IsMultivaluedEndPt (fun y ↦ ({f y} : Set X)) x ↔ f x = x := by
  simp [isMultivaluedEndPt_iff]

/-- A point $x$ is an end point of $y \mapsto \{f(y), g(y)\}$ iff $f(x) = x$ and $g(x) = x$. -/
theorem isMultivaluedEndPt_pair_iff {X : Type*} {f g : X → X} {x : X} :
    IsMultivaluedEndPt (fun y ↦ ({f y, g y} : Set X)) x ↔ f x = x ∧ g x = x := by
  rw [isMultivaluedEndPt_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hf, hg⟩ ↦ by rw [hf, hg, Set.pair_eq_singleton]⟩
  have hf : f x ∈ ({x} : Set X) := h ▸ Set.mem_insert (f x) {g x}
  have hg : g x ∈ ({x} : Set X) := h ▸ Set.mem_insert_of_mem (f x) (Set.mem_singleton (g x))
  exact ⟨Set.mem_singleton_iff.mp hf, Set.mem_singleton_iff.mp hg⟩

/-- `OrderDual` transfer for `IsMultivaluedEndPt` at $u \in X^{\mathrm{od}}$. -/
@[simp]
theorem isMultivaluedEndPt_orderDual_iff {X : Type*} {T : X → Set X} {u : Xᵒᵈ} :
    IsMultivaluedEndPt (fun x : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' T (OrderDual.ofDual x)) u ↔
      IsMultivaluedEndPt T (OrderDual.ofDual u) := by
  simp only [isMultivaluedEndPt_iff, Set.ext_iff, Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun h y ↦ h (OrderDual.toDual y), fun h y ↦ h (OrderDual.ofDual y)⟩

/-- `OrderDual` transfer for `IsMultivaluedEndPt` at `OrderDual.toDual u`. -/
theorem isMultivaluedEndPt_toDual_iff {X : Type*} {T : X → Set X} {u : X} :
    IsMultivaluedEndPt (fun x : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' T (OrderDual.ofDual x))
      (OrderDual.toDual u) ↔ IsMultivaluedEndPt T u := isMultivaluedEndPt_orderDual_iff

/-- `OrderDual` transfer for `IsCommonEndPt` at $u \in X^{\mathrm{od}}$. -/
@[simp]
theorem isCommonEndPt_orderDual_iff {X : Type*} {S T : X → Set X} {u : Xᵒᵈ} :
    IsCommonEndPt (fun x : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' S (OrderDual.ofDual x))
      (fun x : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' T (OrderDual.ofDual x)) u ↔
      IsCommonEndPt S T (OrderDual.ofDual u) := by
  rw [isCommonEndPt_iff, isCommonEndPt_iff]
  exact and_congr isMultivaluedEndPt_orderDual_iff isMultivaluedEndPt_orderDual_iff

/-- `OrderDual` transfer for `IsCommonEndPt` at `OrderDual.toDual u`. -/
theorem isCommonEndPt_toDual_iff {X : Type*} {S T : X → Set X} {u : X} :
    IsCommonEndPt (fun x : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' S (OrderDual.ofDual x))
      (fun x : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' T (OrderDual.ofDual x)) (OrderDual.toDual u) ↔
      IsCommonEndPt S T u := isCommonEndPt_orderDual_iff

end FixedAndEndPoints

/-! ### Multivalued Iterates $T^k$ -/

section MultivaluedIter

/-- The $k$-fold multivalued iterate $T^k$ defined via `Function.multivaluedComp`. -/
def multivaluedIter {X : Type*} (T : X → Set X) : ℕ → X → Set X
  | 0 => fun x ↦ {x}
  | k + 1 => Function.multivaluedComp T (multivaluedIter T k)

/-- Zero-th multivalued iterate $T^0(x) = \{x\}$. -/
@[simp]
theorem multivaluedIter_zero {X : Type*} (T : X → Set X) (x : X) :
    multivaluedIter T 0 x = {x} := by rfl

/-- Step recurrence $T^{k + 1}(x) = \bigcup_{y \in T^k(x)} T(y)$ for `multivaluedIter`. -/
theorem multivaluedIter_succ {X : Type*} (T : X → Set X) (k : ℕ) (x : X) :
    multivaluedIter T (k + 1) x = ⋃ y ∈ multivaluedIter T k x, T y :=
  Function.multivaluedComp_apply T (multivaluedIter T k) x

/-- Membership characterization for successor multivalued iterates $T^{k + 1}(x)$. -/
@[simp]
theorem mem_multivaluedIter_succ_iff {X : Type*} {T : X → Set X} {k : ℕ} {x z : X} :
    z ∈ multivaluedIter T (k + 1) x ↔ ∃ y ∈ multivaluedIter T k x, z ∈ T y :=
  Function.mem_multivaluedComp_iff

/-- First multivalued iterate $T^1 = T$. -/
@[simp]
theorem multivaluedIter_one {X : Type*} (T : X → Set X) : multivaluedIter T 1 = T := by
  ext x z; simp

/-- Addition law $T^{m + n}(x) = \bigcup_{y \in T^m(x)} T^n(y)$ for multivalued iterates. -/
theorem multivaluedIter_add {X : Type*} (T : X → Set X) (m n : ℕ) (x : X) :
    multivaluedIter T (m + n) x = ⋃ y ∈ multivaluedIter T m x, multivaluedIter T n y := by
  induction n with
  | zero => simp
  | succ _ ih =>
    ext z; simp only [Nat.add_succ, multivaluedIter_succ, ih, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨w, ⟨y, hy, hw⟩, hz⟩ ↦ ⟨y, hy, w, hw, hz⟩,
      fun ⟨y, hy, w, hw, hz⟩ ↦ ⟨w, ⟨y, hy, hw⟩, hz⟩⟩

/-- Inner-first step recurrence $T^{k + 1}(x) = \bigcup_{y \in T(x)} T^k(y)$. -/
theorem multivaluedIter_succ' {X : Type*} (T : X → Set X) (k : ℕ) (x : X) :
    multivaluedIter T (k + 1) x = ⋃ y ∈ T x, multivaluedIter T k y := by
  rw [Nat.add_comm, multivaluedIter_add, multivaluedIter_one]

/-- Compatibility of `multivaluedIter` with `OrderDual` conjugation. -/
theorem multivaluedIter_orderDual {X : Type*} (T : X → Set X) (k : ℕ) (x : Xᵒᵈ) :
    multivaluedIter (fun y : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' T (OrderDual.ofDual y)) k x =
      OrderDual.ofDual ⁻¹' multivaluedIter T k (OrderDual.ofDual x) := by
  induction k generalizing x with
  | zero => ext y; simp [OrderDual.ofDual.injective.eq_iff]
  | succ _ ih =>
    ext y; simp only [multivaluedIter_succ, ih, Set.mem_iUnion, Set.mem_preimage, exists_prop]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ ⟨OrderDual.ofDual z, hz, hy⟩,
      fun ⟨z, hz, hy⟩ ↦ ⟨OrderDual.toDual z, hz, hy⟩⟩

/-- If every value $T(x)$ is nonempty, then every iterate value $T^k(x)$ is nonempty. -/
theorem nonempty_multivaluedIter {X : Type*} {T : X → Set X}
    (hT : ∀ x : X, (T x).Nonempty) (k : ℕ) (x : X) : (multivaluedIter T k x).Nonempty := by
  induction k with
  | zero => exact Set.singleton_nonempty x
  | succ _ ih => exact Function.nonempty_multivaluedComp ih fun y _ ↦ hT y

/-- Every multivalued fixed point of $T$ remains a multivalued fixed point of $T^k$. -/
theorem isMultivaluedFixedPt_multivaluedIter {X : Type*} {T : X → Set X} {u : X}
    (hu : Function.IsMultivaluedFixedPt T u) (k : ℕ) :
    Function.IsMultivaluedFixedPt (multivaluedIter T k) u := by
  induction k with
  | zero => simp [Function.isMultivaluedFixedPt_iff]
  | succ _ ih =>
    rw [Function.isMultivaluedFixedPt_iff, multivaluedIter_succ]; exact Set.mem_biUnion ih hu

/-- Every end point of $T$ remains an end point of $T^k$ for all $k \in \mathbb{N}$. -/
theorem IsMultivaluedEndPt.multivaluedIter {X : Type*} {T : X → Set X} {u : X}
    (hu : IsMultivaluedEndPt T u) (k : ℕ) :
    IsMultivaluedEndPt (Papers.arxiv_2305_09570.multivaluedIter T k) u := by
  induction k with
  | zero => simp [isMultivaluedEndPt_iff]
  | succ _ ih =>
    rw [isMultivaluedEndPt_iff, Papers.arxiv_2305_09570.multivaluedIter_succ,
      isMultivaluedEndPt_iff.mp ih, Set.biUnion_singleton, isMultivaluedEndPt_iff.mp hu]

end MultivaluedIter

/-! ### Partial Domination and Iterate End-Point Descent -/

section PartialDomination

/-- A correspondence $T$ is *partially dominating* if $\forall y, \exists x \in T y, y \le x$. -/
def IsPartiallyDominating {X : Type*} [LE X] (T : X → Set X) : Prop :=
  ∀ y : X, ∃ x ∈ T y, y ≤ x

/-- Definitional unfolding of `IsPartiallyDominating`. -/
lemma isPartiallyDominating_def {X : Type*} [LE X] (T : X → Set X) :
    IsPartiallyDominating T = (∀ y : X, ∃ x ∈ T y, y ≤ x) := by rfl

/-- Unfolding characterization of `IsPartiallyDominating`. -/
@[grind =]
lemma isPartiallyDominating_iff {X : Type*} [LE X] {T : X → Set X} :
    IsPartiallyDominating T ↔ ∀ y : X, ∃ x ∈ T y, y ≤ x := by rw [isPartiallyDominating_def]

/-- Every value of a partially dominating multivalued mapping is nonempty. -/
lemma IsPartiallyDominating.nonempty {X : Type*} [LE X] {T : X → Set X}
    (hT : IsPartiallyDominating T) (y : X) : (T y).Nonempty :=
  let ⟨x, hx, _⟩ := (isPartiallyDominating_iff.mp hT) y; ⟨x, hx⟩

/-- A correspondence $T$ is *partially dominated* if $\forall y, \exists x \in T y, x \le y$. -/
def IsPartiallyDominated {X : Type*} [LE X] (T : X → Set X) : Prop := ∀ y : X, ∃ x ∈ T y, x ≤ y

/-- Definitional unfolding of `IsPartiallyDominated`. -/
lemma isPartiallyDominated_def {X : Type*} [LE X] (T : X → Set X) :
    IsPartiallyDominated T = (∀ y : X, ∃ x ∈ T y, x ≤ y) := by rfl

/-- Unfolding characterization of `IsPartiallyDominated`. -/
@[grind =]
lemma isPartiallyDominated_iff {X : Type*} [LE X] {T : X → Set X} :
    IsPartiallyDominated T ↔ ∀ y : X, ∃ x ∈ T y, x ≤ y := by rw [isPartiallyDominated_def]

/-- Every value of a partially dominated multivalued mapping is nonempty. -/
lemma IsPartiallyDominated.nonempty {X : Type*} [LE X] {T : X → Set X}
    (hT : IsPartiallyDominated T) (y : X) : (T y).Nonempty :=
  let ⟨x, hx, _⟩ := (isPartiallyDominated_iff.mp hT) y; ⟨x, hx⟩

/-- A single-valued self-map $f : X \to X$ is a *dominated map* if $f(x) \le x$ for all $x$. -/
def IsDominatedMap {X : Type*} [LE X] (f : X → X) : Prop := ∀ x : X, f x ≤ x

/-- Definitional unfolding of `IsDominatedMap`. -/
lemma isDominatedMap_def {X : Type*} [LE X] (f : X → X) :
    IsDominatedMap f = (∀ x : X, f x ≤ x) := by rfl

/-- Unfolding characterization of `IsDominatedMap`. -/
@[grind =]
lemma isDominatedMap_iff {X : Type*} [LE X] {f : X → X} :
    IsDominatedMap f ↔ ∀ x : X, f x ≤ x := by rw [isDominatedMap_def]

/-- A singleton correspondence $y \mapsto \{f(y)\}$ is partially dominated iff $f$ is dominated. -/
@[simp]
theorem isPartiallyDominated_singleton_iff {X : Type*} [LE X] {f : X → X} :
    IsPartiallyDominated (fun y ↦ ({f y} : Set X)) ↔ IsDominatedMap f := by
  simp [isPartiallyDominated_iff, isDominatedMap_iff]

/-- Every dominated map $f$ induces a partially dominated singleton correspondence. -/
theorem IsDominatedMap.isPartiallyDominated_singleton {X : Type*} [LE X] {f : X → X}
    (hf : IsDominatedMap f) : IsPartiallyDominated (fun y ↦ ({f y} : Set X)) :=
  isPartiallyDominated_singleton_iff.mpr hf

/-- If $f$ is a dominated map, then $y \mapsto \{f(y), g(y)\}$ is partially dominated. -/
theorem IsDominatedMap.isPartiallyDominated_pair {X : Type*} [LE X] {f g : X → X}
    (hf : IsDominatedMap f) : IsPartiallyDominated (fun y ↦ ({f y, g y} : Set X)) :=
  isPartiallyDominated_iff.mpr fun y ↦ ⟨f y, Set.mem_insert (f y) {g y}, isDominatedMap_iff.mp hf y⟩

/-- `OrderDual` duality between `IsPartiallyDominating` and `IsPartiallyDominated`. -/
theorem isPartiallyDominating_iff_orderDual {X : Type*} [LE X] {T : X → Set X} :
    IsPartiallyDominating T ↔
      IsPartiallyDominated (fun x : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' T (OrderDual.ofDual x)) := by
  simp only [isPartiallyDominating_iff, isPartiallyDominated_iff, Set.mem_preimage]
  exact ⟨fun h y ↦ let ⟨x, hx, hle⟩ := h (OrderDual.ofDual y); ⟨OrderDual.toDual x, hx, hle⟩,
    fun h y ↦ let ⟨x, hx, hle⟩ := h (OrderDual.toDual y); ⟨OrderDual.ofDual x, hx, hle⟩⟩

/-- `OrderDual` duality between `IsPartiallyDominated` and `IsPartiallyDominating`. -/
theorem isPartiallyDominated_iff_orderDual {X : Type*} [LE X] {T : X → Set X} :
    IsPartiallyDominated T ↔
      IsPartiallyDominating (fun x : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' T (OrderDual.ofDual x)) :=
  (@isPartiallyDominating_iff_orderDual Xᵒᵈ _
    (fun x : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' T (OrderDual.ofDual x))).symm

/-- Forward `OrderDual` transfer from `IsPartiallyDominating` to `IsPartiallyDominated`. -/
lemma IsPartiallyDominating.isPartiallyDominated_orderDual {X : Type*} [LE X] {T : X → Set X}
    (hT : IsPartiallyDominating T) :
    IsPartiallyDominated (fun x : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' T (OrderDual.ofDual x)) :=
  isPartiallyDominating_iff_orderDual.mp hT

/-- Forward `OrderDual` transfer from `IsPartiallyDominated` to `IsPartiallyDominating`. -/
lemma IsPartiallyDominated.isPartiallyDominating_orderDual {X : Type*} [LE X] {T : X → Set X}
    (hT : IsPartiallyDominated T) :
    IsPartiallyDominating (fun x : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' T (OrderDual.ofDual x)) :=
  isPartiallyDominated_iff_orderDual.mp hT

/-- On a preordered set, every iterate $T^k$ of a partially dominated map $T$ is partially
dominated. -/
theorem IsPartiallyDominated.multivaluedIter {X : Type*} [Preorder X] {T : X → Set X}
    (hT : IsPartiallyDominated T) (k : ℕ) :
    IsPartiallyDominated (Papers.arxiv_2305_09570.multivaluedIter T k) := by
  rw [isPartiallyDominated_iff] at hT ⊢
  induction k with
  | zero => exact fun y ↦ ⟨y, Set.mem_singleton y, le_rfl⟩
  | succ _ ih =>
    intro y; obtain ⟨w, hw, hwy⟩ := ih y; obtain ⟨x, hx, hxw⟩ := hT w
    exact ⟨x, mem_multivaluedIter_succ_iff.mpr ⟨w, hw, hx⟩, hxw.trans hwy⟩

/-- On a preordered set, every iterate $T^k$ of a partially dominating map $T$ is partially
dominating. -/
theorem IsPartiallyDominating.multivaluedIter {X : Type*} [Preorder X] {T : X → Set X}
    (hT : IsPartiallyDominating T) (k : ℕ) :
    IsPartiallyDominating (Papers.arxiv_2305_09570.multivaluedIter T k) := by
  rw [isPartiallyDominating_iff] at hT ⊢
  induction k with
  | zero => exact fun y ↦ ⟨y, Set.mem_singleton y, le_rfl⟩
  | succ _ ih =>
    intro y; obtain ⟨w, hw, hyw⟩ := ih y; obtain ⟨x, hx, hwx⟩ := hT w
    exact ⟨x, mem_multivaluedIter_succ_iff.mpr ⟨w, hw, hx⟩, hyw.trans hwx⟩

/-- Iterate end-point descent (partially dominated case): on a poset, an end point of $T^k$
($k \ge 1$) for a partially dominated $T$ is an end point of $T$. -/
theorem IsPartiallyDominated.isMultivaluedEndPt_of_multivaluedIter {X : Type*} [PartialOrder X]
    {T : X → Set X} (hT : IsPartiallyDominated T) {k : ℕ} (hk : 1 ≤ k) {u : X}
    (hu : IsMultivaluedEndPt (Papers.arxiv_2305_09570.multivaluedIter T k) u) :
    IsMultivaluedEndPt T u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨x₁, hx₁, hx₁_le⟩ := (isPartiallyDominated_iff.mp hT) u
  obtain ⟨z, hz, hz_le⟩ := (isPartiallyDominated_iff.mp (hT.multivaluedIter m)) x₁
  have hz_mem : z ∈ Papers.arxiv_2305_09570.multivaluedIter T (m + 1) u :=
    (Papers.arxiv_2305_09570.multivaluedIter_succ' T m u).symm ▸ Set.mem_biUnion hx₁ hz
  rw [isMultivaluedEndPt_iff.mp hu, Set.mem_singleton_iff] at hz_mem
  have hu_mem : Function.IsMultivaluedFixedPt T u :=
    Function.isMultivaluedFixedPt_iff.mpr (le_antisymm hx₁_le (hz_mem ▸ hz_le) ▸ hx₁)
  have hu_iter : u ∈ Papers.arxiv_2305_09570.multivaluedIter T m u :=
    Function.isMultivaluedFixedPt_iff.mp (isMultivaluedFixedPt_multivaluedIter hu_mem m)
  exact isMultivaluedEndPt_iff.mpr (Set.Subset.antisymm
    (fun w hw ↦ (isMultivaluedEndPt_iff.mp hu).subset
      (mem_multivaluedIter_succ_iff.mpr ⟨u, hu_iter, hw⟩))
    (Set.singleton_subset_iff.mpr hu_mem))

/-- Iterate end-point descent (partially dominating case): on a poset, an end point of $T^k$
($k \ge 1$) for a partially dominating $T$ is an end point of $T$. -/
theorem IsPartiallyDominating.isMultivaluedEndPt_of_multivaluedIter {X : Type*} [PartialOrder X]
    {T : X → Set X} (hT : IsPartiallyDominating T) {k : ℕ} (hk : 1 ≤ k) {u : X}
    (hu : IsMultivaluedEndPt (Papers.arxiv_2305_09570.multivaluedIter T k) u) :
    IsMultivaluedEndPt T u := by
  rw [← isMultivaluedEndPt_toDual_iff]
  refine hT.isPartiallyDominated_orderDual.isMultivaluedEndPt_of_multivaluedIter hk ?_
  rw [isMultivaluedEndPt_iff]; ext y
  rw [Papers.arxiv_2305_09570.multivaluedIter_orderDual, OrderDual.ofDual_toDual,
    Set.mem_preimage, isMultivaluedEndPt_iff.mp hu, Set.mem_singleton_iff, Set.mem_singleton_iff]
  exact OrderDual.ofDual.injective.eq_iff

end PartialDomination

/-! ### Planar Segment Examples Separating Partial Domination Directions -/

section PlanarExamples

/-- Planar segment correspondence $S(x, y) = [(x + 1, y), (x + 2, y)]$ on $\mathbb{R}^2$. -/
noncomputable def planarDomSegmentS (p : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (WithLp.toLp 2 ![p 0 + 1, p 1]) (WithLp.toLp 2 ![p 0 + 2, p 1])

/-- Definitional unfolding of `planarDomSegmentS`. -/
lemma planarDomSegmentS_def : planarDomSegmentS = fun p : EuclideanSpace ℝ (Fin 2) ↦
    segment ℝ (WithLp.toLp 2 ![p 0 + 1, p 1]) (WithLp.toLp 2 ![p 0 + 2, p 1]) := by rfl

/-- Pointwise evaluation of `planarDomSegmentS`. -/
@[simp] lemma planarDomSegmentS_apply (p : EuclideanSpace ℝ (Fin 2)) : planarDomSegmentS p =
    segment ℝ (WithLp.toLp 2 ![p 0 + 1, p 1]) (WithLp.toLp 2 ![p 0 + 2, p 1]) := by rfl

/-- Planar segment correspondence $T(x, y) = [(x - 2, y), (x - 1, y)]$ on $\mathbb{R}^2$. -/
noncomputable def planarDomSegmentT (p : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (WithLp.toLp 2 ![p 0 - 2, p 1]) (WithLp.toLp 2 ![p 0 - 1, p 1])

/-- Definitional unfolding of `planarDomSegmentT`. -/
lemma planarDomSegmentT_def : planarDomSegmentT = fun p : EuclideanSpace ℝ (Fin 2) ↦
    segment ℝ (WithLp.toLp 2 ![p 0 - 2, p 1]) (WithLp.toLp 2 ![p 0 - 1, p 1]) := by rfl

/-- Pointwise evaluation of `planarDomSegmentT`. -/
@[simp] lemma planarDomSegmentT_apply (p : EuclideanSpace ℝ (Fin 2)) : planarDomSegmentT p =
    segment ℝ (WithLp.toLp 2 ![p 0 - 2, p 1]) (WithLp.toLp 2 ![p 0 - 1, p 1]) := by rfl

/-- Planar segment correspondence $F(x, y) = [(x - 1, y), (x + 1, y)]$ on $\mathbb{R}^2$. -/
noncomputable def planarDomSegmentF (p : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (WithLp.toLp 2 ![p 0 - 1, p 1]) (WithLp.toLp 2 ![p 0 + 1, p 1])

/-- Definitional unfolding of `planarDomSegmentF`. -/
lemma planarDomSegmentF_def : planarDomSegmentF = fun p : EuclideanSpace ℝ (Fin 2) ↦
    segment ℝ (WithLp.toLp 2 ![p 0 - 1, p 1]) (WithLp.toLp 2 ![p 0 + 1, p 1]) := by rfl

/-- Pointwise evaluation of `planarDomSegmentF`. -/
@[simp] lemma planarDomSegmentF_apply (p : EuclideanSpace ℝ (Fin 2)) : planarDomSegmentF p =
    segment ℝ (WithLp.toLp 2 ![p 0 - 1, p 1]) (WithLp.toLp 2 ![p 0 + 1, p 1]) := by rfl

/-- `planarDomSegmentS` is bounded-nonempty valued on $\mathbb{R}^2$. -/
theorem isBoundedNonemptyValued_planarDomSegmentS :
    Metric.IsBoundedNonemptyValued planarDomSegmentS :=
  Metric.isBoundedNonemptyValued_iff.mpr fun _ ↦ isBoundedNonempty_segment _ _

/-- `planarDomSegmentT` is bounded-nonempty valued on $\mathbb{R}^2$. -/
theorem isBoundedNonemptyValued_planarDomSegmentT :
    Metric.IsBoundedNonemptyValued planarDomSegmentT :=
  Metric.isBoundedNonemptyValued_iff.mpr fun _ ↦ isBoundedNonempty_segment _ _

/-- `planarDomSegmentF` is bounded-nonempty valued on $\mathbb{R}^2$. -/
theorem isBoundedNonemptyValued_planarDomSegmentF :
    Metric.IsBoundedNonemptyValued planarDomSegmentF :=
  Metric.isBoundedNonemptyValued_iff.mpr fun _ ↦ isBoundedNonempty_segment _ _

/-- $S(x, y) = [(x + 1, y), (x + 2, y)]$ is partially dominating on $\mathbb{R}^2$. -/
theorem isPartiallyDominating_planarDomSegmentS : IsPartiallyDominating planarDomSegmentS :=
  isPartiallyDominating_iff.mpr fun p ↦ ⟨WithLp.toLp 2 ![p 0 + 1, p 1], left_mem_segment ℝ _ _,
    Fin.forall_fin_two.mpr ⟨by simp, le_rfl⟩⟩

/-- $S(x, y) = [(x + 1, y), (x + 2, y)]$ is not partially dominated on $\mathbb{R}^2$. -/
theorem not_isPartiallyDominated_planarDomSegmentS : ¬ IsPartiallyDominated planarDomSegmentS := by
  rintro h; obtain ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, hle⟩ := (isPartiallyDominated_iff.mp h) 0
  linarith [show a * (0 + 1) + b * (0 + 2) ≤ 0 by simpa using hle 0]

/-- $T(x, y) = [(x - 2, y), (x - 1, y)]$ is partially dominated on $\mathbb{R}^2$. -/
theorem isPartiallyDominated_planarDomSegmentT : IsPartiallyDominated planarDomSegmentT :=
  isPartiallyDominated_iff.mpr fun p ↦ ⟨WithLp.toLp 2 ![p 0 - 1, p 1], right_mem_segment ℝ _ _,
    Fin.forall_fin_two.mpr ⟨by simp, le_rfl⟩⟩

/-- $T(x, y) = [(x - 2, y), (x - 1, y)]$ is not partially dominating on $\mathbb{R}^2$. -/
theorem not_isPartiallyDominating_planarDomSegmentT :
    ¬ IsPartiallyDominating planarDomSegmentT := by
  rintro h; obtain ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, hle⟩ := (isPartiallyDominating_iff.mp h) 0
  linarith [show 0 ≤ a * (0 - 2) + b * (0 - 1) by simpa using hle 0]

/-- $F(x, y) = [(x - 1, y), (x + 1, y)]$ is partially dominating on $\mathbb{R}^2$. -/
theorem isPartiallyDominating_planarDomSegmentF : IsPartiallyDominating planarDomSegmentF :=
  isPartiallyDominating_iff.mpr fun p ↦ ⟨WithLp.toLp 2 ![p 0 + 1, p 1], right_mem_segment ℝ _ _,
    Fin.forall_fin_two.mpr ⟨by simp, le_rfl⟩⟩

/-- $F(x, y) = [(x - 1, y), (x + 1, y)]$ is partially dominated on $\mathbb{R}^2$. -/
theorem isPartiallyDominated_planarDomSegmentF : IsPartiallyDominated planarDomSegmentF :=
  isPartiallyDominated_iff.mpr fun p ↦ ⟨WithLp.toLp 2 ![p 0 - 1, p 1], left_mem_segment ℝ _ _,
    Fin.forall_fin_two.mpr ⟨by simp, le_rfl⟩⟩

/-- $F(x, y) = [(x - 1, y), (x + 1, y)]$ is both partially dominating and partially dominated. -/
theorem isPartiallyDominating_and_isPartiallyDominated_planarDomSegmentF :
    IsPartiallyDominating planarDomSegmentF ∧ IsPartiallyDominated planarDomSegmentF :=
  ⟨isPartiallyDominating_planarDomSegmentF, isPartiallyDominated_planarDomSegmentF⟩

end PlanarExamples

end Papers.arxiv_2305_09570
