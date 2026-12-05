module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bin Chen and Yu Han, "Contractibility of the solution sets for set optimization problems",
arXiv:2311.15185 (v1), https://arxiv.org/abs/2311.15185v1. Original paper copyright (c) 2023
Bin Chen and Yu Han, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Papers.arxiv_2311_15185.LowerContractibility
public import Papers.arxiv_2311_15185.ParametricScalarization
public import Papers.arxiv_2311_15185.UpperContractibility

/-!
# Vector Optimization Solution Set Contractibility and 2D Multi-Criteria Witnesses

This module applies the lower set-optimization contractibility theory to single-valued vector
optimization problems (`min_{x ∈ K} f(x)` with respect to a proper convex cone `C ⊆ Y`), and
constructs non-degenerate two-dimensional multi-criteria benchmarks in `EuclideanSpace ℝ (Fin 2)`
ordered by `ProperCone.nonnegOrthant (Fin 2)` that jointly witness the hypotheses and conclusions
of the contractibility theorems for `l`-, `u`-, and `p`-minimal set optimization as well as vector
optimization, on both convex and non-convex starshaped domains.

## Main declarations

- **Vector optimization solution sets and singleton reductions**:
  `Papers.arxiv_2311_15185.vecWeakEfficientSolSet`,
  `Papers.arxiv_2311_15185.vecEfficientSolSet`,
  `Papers.arxiv_2311_15185.lMinimalSolSet_singleton_eq_vecEfficientSolSet`,
  `Papers.arxiv_2311_15185.lWeakMinimalSolSet_singleton_eq_vecWeakEfficientSolSet`.
- **Vector cone-continuity and strict quasi cone-convexlikeness**:
  `Papers.arxiv_2311_15185.IsVecConeContinuousWithinAt`,
  `Papers.arxiv_2311_15185.IsVecConeContinuousAt`,
  `Papers.arxiv_2311_15185.IsVecConeContinuousOn`,
  `Papers.arxiv_2311_15185.isConeContinuousAt_singleton_iff`,
  `Papers.arxiv_2311_15185.IsConeisVecConeContinuousAt_of_continuousAt`,
  `Papers.arxiv_2311_15185.IsConeisVecConeContinuousAt_of_continuousAt_neg`,
  `Papers.arxiv_2311_15185.isConeContinuousOn_singleton_iff`,
  `isVecConeContinuousAt_of_continuousAt`,
  `isVecConeContinuousOn_of_continuousOn`,
  `Papers.arxiv_2311_15185.IsStrictlyQuasiVecConeConvexlikeOn`,
  `Papers.arxiv_2311_15185.isStrictlyQuasiLConeConvexlikeOn_singleton_iff`.
- **Contractibility of weakly efficient and efficient solution sets**:
  `Papers.arxiv_2311_15185.vecWeakEfficientSolSet_eq_vecEfficientSolSet`,
  `Papers.arxiv_2311_15185.isContractibleSet_vecWeakEfficientSolSet`,
  `Papers.arxiv_2311_15185.isContractibleSet_vecEfficientSolSet`.
- **Two-dimensional box-valued bi-objective benchmark and joint non-vacuity**:
  `Papers.arxiv_2311_15185.unitBox2D`, `Papers.arxiv_2311_15185.biQuadVecObj`,
  `Papers.arxiv_2311_15185.biQuadBoxObj`,
  `Papers.arxiv_2311_15185.vecEfficientSolSet_biQuadVecObj_eq`,
  `Papers.arxiv_2311_15185.lMinimalSolSet_biQuadBoxObj_eq`,
  `Papers.arxiv_2311_15185.isContractibleSet_lMinimalSolSet_biQuadBoxObj`,
  `Papers.arxiv_2311_15185.isContractibleSet_uMinimalSolSet_biQuadBoxObj`,
  `Papers.arxiv_2311_15185.isContractibleSet_pMinimalSolSet_biQuadBoxObj`,
  `Papers.arxiv_2311_15185.isContractibleSet_vecEfficientSolSet_biQuadVecObj`.
- **Non-convex starshaped feasible-set benchmark in `ℝ²`**:
  `Papers.arxiv_2311_15185.lShapedDomain2D`,
  `Papers.arxiv_2311_15185.not_convex_lShapedDomain2D`,
  `Papers.arxiv_2311_15185.radialQuadBoxObj`,
  `Papers.arxiv_2311_15185.isContractibleSet_lMinimalSolSet_lShapedDomain2D`.

## Source correspondence

Corresponds to Section 6 of `main.tex` (`arXiv:2311.15185v1`,
lines 609–652):
- Lines 616–620: `Papers.arxiv_2311_15185.vecWeakEfficientSolSet`,
  `Papers.arxiv_2311_15185.vecWeakEfficientSolSet_def`,
  `Papers.arxiv_2311_15185.mem_vecWeakEfficientSolSet_iff`,
  `Papers.arxiv_2311_15185.vecEfficientSolSet`,
  `Papers.arxiv_2311_15185.vecEfficientSolSet_def`,
  `Papers.arxiv_2311_15185.mem_vecEfficientSolSet_iff`.
-  (lines 621–622):
  `Papers.arxiv_2311_15185.lMinimalSolSet_singleton_eq_vecEfficientSolSet`,
  `Papers.arxiv_2311_15185.lWeakMinimalSolSet_singleton_eq_vecWeakEfficientSolSet`.
- Lines 625–632: `Papers.arxiv_2311_15185.IsVecConeContinuousWithinAt`,
  `Papers.arxiv_2311_15185.isVecConeContinuousWithinAt_iff`,
  `Papers.arxiv_2311_15185.IsVecConeContinuousAt`,
  `Papers.arxiv_2311_15185.isVecConeContinuousAt_iff`,
  `Papers.arxiv_2311_15185.IsVecConeContinuousOn`,
  `Papers.arxiv_2311_15185.isVecConeContinuousOn_iff`.
-  (lines 634–636): `Papers.arxiv_2311_15185.isConeContinuousAt_singleton_iff`,
  `Papers.arxiv_2311_15185.IsConeisVecConeContinuousAt_of_continuousAt`,
  `Papers.arxiv_2311_15185.IsConeisVecConeContinuousAt_of_continuousAt_neg`,
  `Papers.arxiv_2311_15185.isConeContinuousOn_singleton_iff`.
-  (lines 638–639): `isVecConeContinuousAt_of_continuousAt`,
  `isVecConeContinuousOn_of_continuousOn`.
-  (lines 641–643): `Papers.arxiv_2311_15185.IsStrictlyQuasiVecConeConvexlikeOn`,
  `Papers.arxiv_2311_15185.isStrictlyQuasiVecConeConvexlikeOn_iff`,
  `Papers.arxiv_2311_15185.isStrictlyQuasiLConeConvexlikeOn_singleton_iff`.
-  (lines 647–648):
  `Papers.arxiv_2311_15185.vecWeakEfficientSolSet_eq_vecEfficientSolSet`,
  `Papers.arxiv_2311_15185.isContractibleSet_vecWeakEfficientSolSet`,
  `Papers.arxiv_2311_15185.isContractibleSet_vecEfficientSolSet`.

## Formalization Notes

None.-/

@[expose] public section

open scoped Pointwise Topology

namespace Papers.arxiv_2311_15185

/-! ### Weakly efficient and efficient solution sets for vector optimization -/

section GroupHelper
variable {Y : Type*} [AddCommGroup Y]

private lemma singleton_subset_singleton_add_iff {a b : Y} {S : Set Y} :
    ({b} : Set Y) ⊆ {a} + S ↔ b - a ∈ S := by
  rw [Set.singleton_subset_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Set.mem_add.mpr ⟨a, rfl, b - a, h, add_sub_cancel a b⟩⟩
  rcases Set.mem_add.mp h with ⟨u, hu, s, hs, rfl⟩
  rw [Set.mem_singleton_iff.mp hu, add_sub_cancel_left]
  exact hs
end GroupHelper

section SolutionSets
variable {X Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]

/-- The weakly efficient solution set `W(f, K) = {x ∈ K | ∀ y ∈ K, f y - f x ∉ -interior C}` of the
vector optimization problem `min_{x ∈ K} f(x)` with respect to `C`. -/
def vecWeakEfficientSolSet (C : ProperCone ℝ Y) (f : X → Y) (K : Set X) : Set X :=
  {x ∈ K | ∀ y ∈ K, f y - f x ∉ -interior (C : Set Y)}

lemma vecWeakEfficientSolSet_def (C : ProperCone ℝ Y) (f : X → Y) (K : Set X) :
    vecWeakEfficientSolSet C f K = {x ∈ K | ∀ y ∈ K, f y - f x ∉ -interior (C : Set Y)} := rfl

@[simp, grind =] lemma mem_vecWeakEfficientSolSet_iff {C : ProperCone ℝ Y} {f : X → Y}
    {K : Set X} {x : X} :
    x ∈ vecWeakEfficientSolSet C f K ↔ x ∈ K ∧ ∀ y ∈ K, f y - f x ∉ -interior (C : Set Y) := .rfl

/-- The efficient solution set `E(f, K) = {x ∈ K | ∀ y ∈ K, f y - f x ∉ -C \ {0}}` of the vector
optimization problem `min_{x ∈ K} f(x)` with respect to `C`. -/
def vecEfficientSolSet (C : ProperCone ℝ Y) (f : X → Y) (K : Set X) : Set X :=
  {x ∈ K | ∀ y ∈ K, f y - f x ∉ -(C : Set Y) \ {0}}

lemma vecEfficientSolSet_def (C : ProperCone ℝ Y) (f : X → Y) (K : Set X) :
    vecEfficientSolSet C f K = {x ∈ K | ∀ y ∈ K, f y - f x ∉ -(C : Set Y) \ {0}} := rfl

@[simp, grind =] lemma mem_vecEfficientSolSet_iff {C : ProperCone ℝ Y} {f : X → Y}
    {K : Set X} {x : X} :
    x ∈ vecEfficientSolSet C f K ↔ x ∈ K ∧ ∀ y ∈ K, f y - f x ∉ -(C : Set Y) \ {0} := .rfl

private lemma isConeCompact_singleton_aux (C : ProperCone ℝ Y) (y : Y) : IsConeCompact C {y} := by
  rw [isConeCompact_iff]
  intro s _ hcov
  rcases Set.mem_iUnion₂.mp (hcov (Set.mem_singleton y)) with ⟨U, hUs, hyU⟩
  exact ⟨{U}, Finset.singleton_subset_set_iff.mpr hUs,
    Set.singleton_subset_iff.mpr (Set.mem_iUnion₂.mpr ⟨U, Finset.mem_singleton_self U, hyU⟩)⟩

/-- For a salient proper cone `C`, the `l`-minimal solution set of the singleton-valued map
`x ↦ {f x}` on `K` equals the efficient solution set `vecEfficientSolSet C f K`. -/
theorem lMinimalSolSet_singleton_eq_vecEfficientSolSet {C : ProperCone ℝ Y}
    (hC : C.IsSalient) (f : X → Y) (K : Set X) :
    lMinimalSolSet C (fun x ↦ {f x}) K = vecEfficientSolSet C f K := by
  ext x
  simp only [mem_lMinimalSolSet, mem_vecEfficientSolSet_iff, setLeL_iff,
    singleton_subset_singleton_add_iff, Set.mem_sdiff, Set.mem_neg, Set.mem_singleton_iff, not_and,
    not_not]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [neg_sub]
  exact ⟨fun h hxy ↦ ProperCone.isSalient_iff.mp hC (h hxy) (by simpa [neg_sub] using hxy),
    fun h hxy ↦ by rw [h hxy]; exact C.zero_mem⟩

end SolutionSets

section WeakSingletonReduction
variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- In a nontrivial real normed space, for a salient proper cone `C`, the weak `l`-minimal solution
set of the singleton-valued map `x ↦ {f x}` on `K` equals `vecWeakEfficientSolSet C f K`. -/
theorem lWeakMinimalSolSet_singleton_eq_vecWeakEfficientSolSet [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsSalient) (f : X → Y) (K : Set X) :
    lWeakMinimalSolSet C (fun x ↦ {f x}) K = vecWeakEfficientSolSet C f K := by
  ext x
  by_cases hx : x ∈ K
  · rw [mem_lWeakMinimalSolSet_iff (F := fun z ↦ {f z}) hC hx (Set.singleton_nonempty (f x))
      (isConeCompact_singleton_aux C (f x)), mem_vecWeakEfficientSolSet_iff]
    simp only [hx, true_and, setLtL_iff, singleton_subset_singleton_add_iff, Set.mem_neg,
      neg_sub, not_exists, not_and]
  · simp [hx]

end WeakSingletonReduction

/-! ### Vector cone-continuity and singleton characterizations -/

section VecConeContinuity
variable {X Y : Type*} [TopologicalSpace X] [AddCommMonoid Y] [TopologicalSpace Y] [Module ℝ Y]

/-- A single-valued map `ϕ : X → Y` is `C`-continuous within `T` at `x₀` if for every neighborhood
`V` of `ϕ x₀`, `ϕ x ∈ V + C` holds eventually for `x ∈ 𝓝[T] x₀`. -/
def IsVecConeContinuousWithinAt (C : ProperCone ℝ Y) (ϕ : X → Y) (T : Set X) (x₀ : X) : Prop :=
  ∀ V ∈ 𝓝 (ϕ x₀), ∀ᶠ x in 𝓝[T] x₀, ϕ x ∈ V + (C : Set Y)
lemma isVecConeContinuousWithinAt_def (C : ProperCone ℝ Y) (ϕ : X → Y) (T : Set X) (x₀ : X) :
    IsVecConeContinuousWithinAt C ϕ T x₀ =
      ∀ V ∈ 𝓝 (ϕ x₀), ∀ᶠ x in 𝓝[T] x₀, ϕ x ∈ V + (C : Set Y) := rfl
lemma isVecConeContinuousWithinAt_iff {C : ProperCone ℝ Y} {ϕ : X → Y} {T : Set X} {x₀ : X} :
    IsVecConeContinuousWithinAt C ϕ T x₀ ↔
      ∀ V ∈ 𝓝 (ϕ x₀), ∀ᶠ x in 𝓝[T] x₀, ϕ x ∈ V + (C : Set Y) := .rfl

/-- A single-valued map `ϕ : X → Y` is `C`-continuous at `x₀` if for every neighborhood `V` of
`ϕ x₀`, `ϕ x ∈ V + C` holds eventually for `x ∈ 𝓝 x₀`. -/
def IsVecConeContinuousAt (C : ProperCone ℝ Y) (ϕ : X → Y) (x₀ : X) : Prop :=
  ∀ V ∈ 𝓝 (ϕ x₀), ∀ᶠ x in 𝓝 x₀, ϕ x ∈ V + (C : Set Y)
lemma isVecConeContinuousAt_def (C : ProperCone ℝ Y) (ϕ : X → Y) (x₀ : X) :
    IsVecConeContinuousAt C ϕ x₀ = ∀ V ∈ 𝓝 (ϕ x₀), ∀ᶠ x in 𝓝 x₀, ϕ x ∈ V + (C : Set Y) := rfl
lemma isVecConeContinuousAt_iff {C : ProperCone ℝ Y} {ϕ : X → Y} {x₀ : X} :
    IsVecConeContinuousAt C ϕ x₀ ↔ ∀ V ∈ 𝓝 (ϕ x₀), ∀ᶠ x in 𝓝 x₀, ϕ x ∈ V + (C : Set Y) := .rfl

/-- A single-valued map `ϕ : X → Y` is `C`-continuous on `T ⊆ X` if it is `C`-continuous within `T`
at every point `x₀ ∈ T`. -/
def IsVecConeContinuousOn (C : ProperCone ℝ Y) (ϕ : X → Y) (T : Set X) : Prop :=
  ∀ x₀ ∈ T, IsVecConeContinuousWithinAt C ϕ T x₀
lemma isVecConeContinuousOn_def (C : ProperCone ℝ Y) (ϕ : X → Y) (T : Set X) :
    IsVecConeContinuousOn C ϕ T = ∀ x₀ ∈ T, IsVecConeContinuousWithinAt C ϕ T x₀ := rfl
lemma isVecConeContinuousOn_iff {C : ProperCone ℝ Y} {ϕ : X → Y} {T : Set X} :
    IsVecConeContinuousOn C ϕ T ↔ ∀ x₀ ∈ T, IsVecConeContinuousWithinAt C ϕ T x₀ := .rfl

/-- Every map `ϕ : X → Y` continuous at `x₀` is `C`-continuous at `x₀` for any proper cone `C`. -/
theorem isVecConeContinuousAt_of_continuousAt {C : ProperCone ℝ Y} {ϕ : X → Y} {x₀ : X}
    (h : ContinuousAt ϕ x₀) : IsVecConeContinuousAt C ϕ x₀ :=
  fun _ hV ↦ (Filter.Tendsto.eventually h hV).mono fun x hx ↦
    Set.mem_add.mpr ⟨ϕ x, hx, 0, C.zero_mem, add_zero (ϕ x)⟩

/-- Every map `ϕ : X → Y` continuous on `K` is `C`-continuous on `K` for any proper cone `C`. -/
theorem isVecConeContinuousOn_of_continuousOn {C : ProperCone ℝ Y} {ϕ : X → Y} {K : Set X}
    (h : ContinuousOn ϕ K) : IsVecConeContinuousOn C ϕ K :=
  fun x₀ hx₀ _ hV ↦ (Filter.Tendsto.eventually (h x₀ hx₀) hV).mono fun x hx ↦
    Set.mem_add.mpr ⟨ϕ x, hx, 0, C.zero_mem, add_zero (ϕ x)⟩

end VecConeContinuity

section SingletonConeContinuity
variable {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [Module ℝ Y]

private lemma isConeLSCWithinAt_singleton_iff {C : ProperCone ℝ Y} {ϕ : X → Y} {T : Set X}
    {x₀ : X} :
    IsConeLSCWithinAt C (fun x ↦ {ϕ x}) T x₀ ↔ IsVecConeContinuousWithinAt (negCone C) ϕ T x₀ := by
  simp only [isConeLSCWithinAt_iff, isVecConeContinuousWithinAt_iff, Set.mem_singleton_iff,
    forall_eq, Set.singleton_inter_nonempty, coe_negCone C, ← sub_eq_add_neg]

/-- Set-valued `C`-continuity of `x ↦ {ϕ x}` at `x₀` is equivalent to `ϕ` being both `C`-continuous
and `negCone C`-continuous at `x₀`. -/
theorem isConeContinuousAt_singleton_iff {C : ProperCone ℝ Y} {ϕ : X → Y} {x₀ : X} :
    IsConeContinuousAt C (fun x ↦ {ϕ x}) x₀ ↔
      IsVecConeContinuousAt C ϕ x₀ ∧ IsVecConeContinuousAt (negCone C) ϕ x₀ := by
  simp only [isConeContinuousAt_iff, isConeUSCAt_iff, isConeLSCAt_iff, isVecConeContinuousAt_iff,
    nhdsSet_singleton, Set.singleton_subset_iff, Set.mem_singleton_iff, forall_eq,
    Set.singleton_inter_nonempty, coe_negCone C, ← sub_eq_add_neg]

/-- If `x ↦ {ϕ x}` is set-valued `C`-continuous at `x₀`, then `ϕ` is `C`-continuous at `x₀`. -/
theorem IsConeisVecConeContinuousAt_of_continuousAt {C : ProperCone ℝ Y} {ϕ : X → Y} {x₀ : X}
    (h : IsConeContinuousAt C (fun x ↦ {ϕ x}) x₀) : IsVecConeContinuousAt C ϕ x₀ :=
  (isConeContinuousAt_singleton_iff.mp h).1

/-- If `x ↦ {ϕ x}` is set-valued `C`-continuous at `x₀`, then `ϕ` is `negCone C`-continuous at `x₀`.
-/
theorem IsConeisVecConeContinuousAt_of_continuousAt_neg {C : ProperCone ℝ Y} {ϕ : X → Y} {x₀ : X}
    (h : IsConeContinuousAt C (fun x ↦ {ϕ x}) x₀) : IsVecConeContinuousAt (negCone C) ϕ x₀ :=
  (isConeContinuousAt_singleton_iff.mp h).2

/-- Set-valued `C`-continuity of `x ↦ {ϕ x}` on `K` is equivalent to `ϕ` being both `C`-continuous
and `negCone C`-continuous on `K`. -/
theorem isConeContinuousOn_singleton_iff {C : ProperCone ℝ Y} {ϕ : X → Y} {K : Set X} :
    IsConeContinuousOn C (fun x ↦ {ϕ x}) K ↔
      IsVecConeContinuousOn C ϕ K ∧ IsVecConeContinuousOn (negCone C) ϕ K := by
  simp only [isConeContinuousOn_iff, isConeUSCOn_iff, isConeLSCOn_iff, isVecConeContinuousOn_iff,
    isConeUSCWithinAt_iff, isVecConeContinuousWithinAt_iff, nhdsSet_singleton,
    Set.singleton_subset_iff, isConeLSCWithinAt_singleton_iff]

end SingletonConeContinuity

/-! ### Strict quasi cone-convexlikeness and contractibility for vector optimization -/

section VecConvexlike
variable {X Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]

/-- A single-valued map `ϕ : X → Y` is strictly quasi `C`-convexlike on `D ⊆ X` if for any distinct
`x₁, x₂ ∈ D`, there exist `x₃ ∈ D` and `t ∈ [0, 1]` such that
`t • ϕ x₁ + (1 - t) • ϕ x₂ - ϕ x₃ ∈ interior C`. -/
def IsStrictlyQuasiVecConeConvexlikeOn (C : ProperCone ℝ Y) (ϕ : X → Y) (D : Set X) : Prop :=
  ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ → ∃ x₃ ∈ D, ∃ t ∈ Set.Icc (0 : ℝ) 1,
    t • ϕ x₁ + (1 - t) • ϕ x₂ - ϕ x₃ ∈ interior (C : Set Y)
lemma isStrictlyQuasiVecConeConvexlikeOn_def (C : ProperCone ℝ Y) (ϕ : X → Y) (D : Set X) :
    IsStrictlyQuasiVecConeConvexlikeOn C ϕ D =
      ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ → ∃ x₃ ∈ D, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        t • ϕ x₁ + (1 - t) • ϕ x₂ - ϕ x₃ ∈ interior (C : Set Y) := rfl
lemma isStrictlyQuasiVecConeConvexlikeOn_iff {C : ProperCone ℝ Y} {ϕ : X → Y} {D : Set X} :
    IsStrictlyQuasiVecConeConvexlikeOn C ϕ D ↔
      ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ → ∃ x₃ ∈ D, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        t • ϕ x₁ + (1 - t) • ϕ x₂ - ϕ x₃ ∈ interior (C : Set Y) := .rfl

/-- Strict quasi `l`-`C`-convexlikeness of the singleton-valued map `x ↦ {ϕ x}` on `D` is equivalent
to strict quasi `C`-convexlikeness of `ϕ` on `D`. -/
theorem isStrictlyQuasiLConeConvexlikeOn_singleton_iff {C : ProperCone ℝ Y} {ϕ : X → Y}
    {D : Set X} :
    IsStrictlyQuasiLConeConvexlikeOn C (fun x ↦ {ϕ x}) D ↔
      IsStrictlyQuasiVecConeConvexlikeOn C ϕ D := by
  simp only [isStrictlyQuasiLConeConvexlikeOn_iff, isStrictlyQuasiVecConeConvexlikeOn_iff,
    setLtL_iff, Set.smul_set_singleton, Set.singleton_add_singleton,
    singleton_subset_singleton_add_iff]

end VecConvexlike

section VecWeakEqEfficient
variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- In a nontrivial real normed space, if `C` is salient and `f : X → Y` is strictly quasi
`C`-convexlike on `K`, then the weakly efficient solution set `vecWeakEfficientSolSet C f K`
coincides with the efficient solution set `vecEfficientSolSet C f K`. -/
theorem vecWeakEfficientSolSet_eq_vecEfficientSolSet [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsSalient) {f : X → Y} {K : Set X}
    (hconv : IsStrictlyQuasiVecConeConvexlikeOn C f K) :
    vecWeakEfficientSolSet C f K = vecEfficientSolSet C f K := by
  rw [← lWeakMinimalSolSet_singleton_eq_vecWeakEfficientSolSet hC,
    ← lMinimalSolSet_singleton_eq_vecEfficientSolSet hC]
  exact lWeakMinimalSolSet_eq_lMinimalSolSet hC
    (isStrictlyQuasiLConeConvexlikeOn_singleton_iff.mpr hconv)
    (fun x _ ↦ Set.singleton_nonempty (f x)) (fun x _ ↦ isConeCompact_singleton_aux C (f x))
end VecWeakEqEfficient

section VecContractibility
variable {X Y : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
  [ContinuousAdd X] [ContinuousSMul ℝ X] [T2Space X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If `K ⊆ X` is nonempty, compact, and starshaped, `C ⊆ Y` is a regular proper cone in a
nontrivial real normed space, and `f : X → Y` is `C`-continuous, `negCone C`-continuous, and
strictly
quasi `C`-convexlike on `K`, then `vecWeakEfficientSolSet C f K` is contractible. -/
theorem isContractibleSet_vecWeakEfficientSolSet [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsRegular) {f : X → Y} {K : Set X} (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hKstar : IsStarshaped K) (hcont : IsVecConeContinuousOn C f K)
    (hcont_neg : IsVecConeContinuousOn (negCone C) f K)
    (hconv : IsStrictlyQuasiVecConeConvexlikeOn C f K) :
    IsContractibleSet (vecWeakEfficientSolSet C f K) := by
  rw [← lWeakMinimalSolSet_singleton_eq_vecWeakEfficientSolSet hC.isSalient]
  exact isContractibleSet_lWeakMinimalSolSet hC hKne hKcomp hKstar
    (isConeContinuousOn_singleton_iff.mpr ⟨hcont, hcont_neg⟩)
    (isStrictlyQuasiLConeConvexlikeOn_singleton_iff.mpr hconv)
    (fun x _ ↦ Set.singleton_nonempty (f x)) (fun x _ ↦ isConeCompact_singleton_aux C (f x))

/-- If `K ⊆ X` is nonempty, compact, and starshaped, `C ⊆ Y` is a regular proper cone in a
nontrivial real normed space, and `f : X → Y` is `C`-continuous, `negCone C`-continuous, and
strictly
quasi `C`-convexlike on `K`, then `vecEfficientSolSet C f K` is contractible. -/
theorem isContractibleSet_vecEfficientSolSet [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsRegular) {f : X → Y} {K : Set X} (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hKstar : IsStarshaped K) (hcont : IsVecConeContinuousOn C f K)
    (hcont_neg : IsVecConeContinuousOn (negCone C) f K)
    (hconv : IsStrictlyQuasiVecConeConvexlikeOn C f K) :
    IsContractibleSet (vecEfficientSolSet C f K) := by
  rw [← lMinimalSolSet_singleton_eq_vecEfficientSolSet hC.isSalient]
  exact isContractibleSet_lMinimalSolSet hC hKne hKcomp hKstar
    (isConeContinuousOn_singleton_iff.mpr ⟨hcont, hcont_neg⟩)
    (isStrictlyQuasiLConeConvexlikeOn_singleton_iff.mpr hconv)
    (fun x _ ↦ Set.singleton_nonempty (f x)) (fun x _ ↦ isConeCompact_singleton_aux C (f x))

end VecContractibility

/-! ### Reusable compactness and continuity helpers for Minkowski-sum objectives -/

section MinkowskiConeHelpers
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma isConeCompact_of_isCompact {A : Set Y} (hA : IsCompact A) (C : ProperCone ℝ Y) :
    IsConeCompact C A := by
  rw [isConeCompact_iff]
  intro s hs hcov
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    hA.elim_finite_subcover_image (fun U hU ↦ (hs U hU).add_right) hcov
  exact ⟨ht_fin.toFinset, by simpa using ht_sub, by simpa using ht_cov⟩

private lemma isConeConvex_of_convex {A : Set Y} (hA : Convex ℝ A) (C : ProperCone ℝ Y) :
    IsConeConvex C A :=
  isConeConvex_iff.mpr (hA.add C.convex)
end MinkowskiConeHelpers

section MinkowskiContinuityHelpers
variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]

private lemma isSetContinuousOn_singleton_add_of_isCompact {g : X → Y} {B : Set Y} {T : Set X}
    (hg : ContinuousOn g T) (hB : IsCompact B) :
    IsSetContinuousOn (fun x ↦ {g x} + B) T := by
  rw [isSetContinuousOn_iff, isSetUSCOn_iff, isSetLSCOn_iff]
  refine ⟨fun x₀ hx₀ ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
  · rw [isSetUSCWithinAt_iff]
    intro V hV
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · filter_upwards with x; simp
    · obtain ⟨U, hUo, hsubU, hUV⟩ := mem_nhdsSet_iff_exists.mp hV
      have hex : ∀ b : ↥B, ∃ r > (0 : ℝ), Metric.ball (g x₀ + b.1) (2 * r) ⊆ U := fun b ↦ by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo (g x₀ + b.1)
          (hsubU (Set.mem_add.mpr ⟨g x₀, rfl, b.1, b.2, rfl⟩))
        refine ⟨δ / 2, half_pos hδ, fun y hy ↦ hball ?_⟩
        simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hy
      choose rad hrad_pos hrad_sub using hex
      obtain ⟨s, hs_cov⟩ := hB.elim_finite_subcover (fun b : ↥B ↦ Metric.ball b.1 (rad b))
        (fun _ ↦ Metric.isOpen_ball) fun b hb ↦
          Set.mem_iUnion.mpr ⟨⟨b, hb⟩, Metric.mem_ball_self (hrad_pos ⟨b, hb⟩)⟩
      have hO : (⋂ b ∈ s, Metric.ball (g x₀) (rad b)) ∈ 𝓝 (g x₀) :=
        (isOpen_biInter_finset fun b _ ↦ Metric.isOpen_ball).mem_nhds
          (Set.mem_iInter₂.mpr fun b _ ↦ Metric.mem_ball_self (hrad_pos b))
      filter_upwards [hg x₀ hx₀ hO] with x hx y hy
      rcases Set.mem_add.mp hy with ⟨_, rfl, b', hb', rfl⟩
      rcases Set.mem_iUnion₂.mp (hs_cov hb') with ⟨b, hbs, hb_ball⟩
      have hxg : g x ∈ Metric.ball (g x₀) (rad b) := Set.mem_iInter₂.mp hx b hbs
      apply hUV (hrad_sub b _)
      rw [Metric.mem_ball, dist_eq_norm] at hxg hb_ball ⊢
      rw [show g x + b' - (g x₀ + b.1) = (g x - g x₀) + (b' - b.1) by abel]
      linarith [norm_add_le (g x - g x₀) (b' - b.1)]
  · rw [isSetLSCWithinAt_iff]
    intro y hy V hV
    rcases Set.mem_add.mp hy with ⟨_, rfl, b, hb, rfl⟩
    have hpre : (fun z : Y ↦ z + b) ⁻¹' V ∈ 𝓝 (g x₀) :=
      (continuous_id.add continuous_const).continuousAt hV
    filter_upwards [hg x₀ hx₀ hpre] with x hx
    exact ⟨g x + b, Set.mem_add.mpr ⟨g x, rfl, b, hb, rfl⟩, hx⟩
end MinkowskiContinuityHelpers

/-! ### Two-dimensional box-valued bi-objective benchmark on `[0, 1]² ⊆ ℝ²` -/

section BiObjectiveBenchmark2D

/-- The closed unit square `[0, 1]² = {x | x 0 ∈ [0, 1] ∧ x 1 ∈ [0, 1]}` in
`EuclideanSpace ℝ (Fin 2)`. -/
def unitBox2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}
lemma unitBox2D_def :
    unitBox2D = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1} := rfl
@[simp, grind =] lemma mem_unitBox2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitBox2D ↔ x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1 := .rfl

/-- The unit square `unitBox2D` is nonempty. -/
theorem nonempty_unitBox2D : unitBox2D.Nonempty :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩

/-- `0 ∈ unitBox2D` and `unitBox2D` is not a subsingleton. -/
theorem zero_mem_and_not_subsingleton_unitBox2D :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitBox2D ∧ ¬ unitBox2D.Subsingleton := by
  refine ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, fun hsub ↦ ?_⟩
  let ones : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have h1 : ones ∈ unitBox2D := ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  have heq : (0 : EuclideanSpace ℝ (Fin 2)) 0 = ones 0 :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (hsub ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩ h1)
  norm_num [ones] at heq

/-- The unit square `unitBox2D` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_unitBox2D : IsCompact unitBox2D := by
  have heq : unitBox2D =
      (WithLp.toLp 2) '' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [mem_unitBox2D_iff, Set.mem_image, Set.mem_univ_pi, Fin.forall_fin_two]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- The unit square `unitBox2D` is convex over `ℝ`. -/
theorem convex_unitBox2D : Convex ℝ unitBox2D :=
  fun _ hx _ hy _ _ ha hb hab ↦
    ⟨convex_Icc 0 1 hx.1 hy.1 ha hb hab, convex_Icc 0 1 hx.2 hy.2 ha hb hab⟩

/-- The unit square `unitBox2D` is starshaped. -/
theorem isStarshaped_unitBox2D : IsStarshaped unitBox2D :=
  isStarshaped_of_convex convex_unitBox2D nonempty_unitBox2D

/-- `unitBox2D` is `C`-compact for every proper cone `C` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isConeCompact_unitBox2D (C : ProperCone ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsConeCompact C unitBox2D :=
  isConeCompact_of_isCompact isCompact_unitBox2D C

/-- `unitBox2D` is `C`-convex for every proper cone `C` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isConeConvex_unitBox2D (C : ProperCone ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsConeConvex C unitBox2D :=
  isConeConvex_of_convex convex_unitBox2D C

/-- Bi-objective quadratic vector objective
`x ↦ ((x 0)^2 + (x 1)^2, (1 - x 0)^2 + (x 1)^2)` on `EuclideanSpace ℝ (Fin 2)`. -/
def biQuadVecObj (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then (x 0) ^ 2 + (x 1) ^ 2 else (1 - x 0) ^ 2 + (x 1) ^ 2)
lemma biQuadVecObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    biQuadVecObj x = WithLp.toLp 2 (fun i : Fin 2 ↦
      if i = 0 then (x 0) ^ 2 + (x 1) ^ 2 else (1 - x 0) ^ 2 + (x 1) ^ 2) := rfl
@[simp, grind =] lemma biQuadVecObj_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    biQuadVecObj x 0 = (x 0) ^ 2 + (x 1) ^ 2 := by simp [biQuadVecObj]
@[simp, grind =] lemma biQuadVecObj_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    biQuadVecObj x 1 = (1 - x 0) ^ 2 + (x 1) ^ 2 := by simp [biQuadVecObj]

/-- Box-valued bi-objective map `x ↦ {biQuadVecObj x} + unitBox2D` on
`EuclideanSpace ℝ (Fin 2)`. -/
def biQuadBoxObj (x : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {biQuadVecObj x} + unitBox2D
lemma biQuadBoxObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    biQuadBoxObj x = {biQuadVecObj x} + unitBox2D := rfl
@[simp, grind =] lemma mem_biQuadBoxObj_iff {x y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ biQuadBoxObj x ↔ y - biQuadVecObj x ∈ unitBox2D := by
  rw [biQuadBoxObj_def]
  refine ⟨fun h ↦ ?_, fun h ↦
    Set.mem_add.mpr ⟨biQuadVecObj x, rfl, y - biQuadVecObj x, h, add_sub_cancel _ y⟩⟩
  rcases Set.mem_add.mp h with ⟨u, hu, b, hb, rfl⟩
  rw [Set.mem_singleton_iff.mp hu, add_sub_cancel_left]; exact hb

/-- `biQuadVecObj` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_biQuadVecObj : Continuous biQuadVecObj := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · dsimp; exact ((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)
  · dsimp; exact ((continuous_const.sub (PiLp.continuous_apply 2 _ 0)).pow 2).add
      ((PiLp.continuous_apply 2 _ 1).pow 2)

/-- `biQuadVecObj` is `C`-continuous on `unitBox2D` for every proper cone `C` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isVecConeContinuousOn_biQuadVecObj (C : ProperCone ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsVecConeContinuousOn C biQuadVecObj unitBox2D :=
  isVecConeContinuousOn_of_continuousOn continuous_biQuadVecObj.continuousOn

/-- `biQuadBoxObj` is set-continuous on `unitBox2D`. -/
theorem isSetContinuousOn_biQuadBoxObj : IsSetContinuousOn biQuadBoxObj unitBox2D :=
  isSetContinuousOn_singleton_add_of_isCompact continuous_biQuadVecObj.continuousOn
    isCompact_unitBox2D

/-- `biQuadBoxObj` is `C`-continuous on `unitBox2D` for every proper cone `C` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isConeContinuousOn_biQuadBoxObj (C : ProperCone ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsConeContinuousOn C biQuadBoxObj unitBox2D :=
  isSetContinuousOn_biQuadBoxObj.isConeContinuousOn C

/-- `biQuadBoxObj` is `negCone (ProperCone.nonnegOrthant (Fin 2))`-lower semicontinuous on
`unitBox2D`. -/
theorem isConeLSCOn_neg_biQuadBoxObj :
    IsConeLSCOn (negCone (ProperCone.nonnegOrthant (Fin 2))) biQuadBoxObj unitBox2D :=
  (isConeContinuousOn_iff.mp
    (isConeContinuousOn_biQuadBoxObj (negCone (ProperCone.nonnegOrthant (Fin 2))))).2

/-- Every value `biQuadBoxObj x` is nonempty. -/
theorem nonempty_biQuadBoxObj (x : EuclideanSpace ℝ (Fin 2)) : (biQuadBoxObj x).Nonempty :=
  (Set.singleton_nonempty (biQuadVecObj x)).add nonempty_unitBox2D

/-- Every value `biQuadBoxObj x` is `C`-compact for any proper cone `C`. -/
theorem isConeCompact_biQuadBoxObj (C : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : IsConeCompact C (biQuadBoxObj x) :=
  isConeCompact_of_isCompact (isCompact_singleton.add isCompact_unitBox2D) C

/-- Every value `biQuadBoxObj x` is `C`-convex for any proper cone `C`. -/
theorem isConeConvex_biQuadBoxObj (C : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : IsConeConvex C (biQuadBoxObj x) :=
  isConeConvex_of_convex ((convex_singleton (biQuadVecObj x)).add convex_unitBox2D) C

private lemma biQuadVecObj_Jensen_mem_interior {x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (hne : x₁ ≠ x₂) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    t • biQuadVecObj x₁ + (1 - t) • biQuadVecObj x₂ -
      biQuadVecObj (t • x₁ + (1 - t) • x₂) ∈
        interior (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hsq_pos : 0 < (x₁ 0 - x₂ 0) ^ 2 + (x₁ 1 - x₂ 1) ^ 2 := by
    by_contra! hle
    have h0 : x₁ 0 = x₂ 0 := by nlinarith [sq_nonneg (x₁ 0 - x₂ 0), sq_nonneg (x₁ 1 - x₂ 1)]
    have h1 : x₁ 1 = x₂ 1 := by nlinarith [sq_nonneg (x₁ 0 - x₂ 0), sq_nonneg (x₁ 1 - x₂ 1)]
    exact hne (PiLp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
  have ht_pos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  rw [ProperCone.mem_interior_nonnegOrthant_iff, Fin.forall_fin_two]
  constructor
  · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      biQuadVecObj_apply_zero]
    have hid : t * ((x₁ 0) ^ 2 + (x₁ 1) ^ 2) + (1 - t) * ((x₂ 0) ^ 2 + (x₂ 1) ^ 2) -
        ((t * x₁ 0 + (1 - t) * x₂ 0) ^ 2 + (t * x₁ 1 + (1 - t) * x₂ 1) ^ 2) =
        t * (1 - t) * ((x₁ 0 - x₂ 0) ^ 2 + (x₁ 1 - x₂ 1) ^ 2) := by ring
    rw [hid]; exact mul_pos ht_pos hsq_pos
  · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      biQuadVecObj_apply_one]
    have hid : t * ((1 - x₁ 0) ^ 2 + (x₁ 1) ^ 2) + (1 - t) * ((1 - x₂ 0) ^ 2 + (x₂ 1) ^ 2) -
        ((1 - (t * x₁ 0 + (1 - t) * x₂ 0)) ^ 2 + (t * x₁ 1 + (1 - t) * x₂ 1) ^ 2) =
        t * (1 - t) * ((x₁ 0 - x₂ 0) ^ 2 + (x₁ 1 - x₂ 1) ^ 2) := by ring
    rw [hid]; exact mul_pos ht_pos hsq_pos

/-- `biQuadVecObj` is strictly quasi `ProperCone.nonnegOrthant (Fin 2)`-convexlike on
`unitBox2D`. -/
theorem isStrictlyQuasiVecConeConvexlikeOn_biQuadVecObj :
    IsStrictlyQuasiVecConeConvexlikeOn (ProperCone.nonnegOrthant (Fin 2))
      biQuadVecObj unitBox2D := by
  rw [isStrictlyQuasiVecConeConvexlikeOn_iff]
  intro x₁ hx₁ x₂ hx₂ hne
  exact ⟨(1 / 2 : ℝ) • x₁ + (1 - 1 / 2 : ℝ) • x₂,
    convex_unitBox2D hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num),
    1 / 2, ⟨by norm_num, by norm_num⟩,
    biQuadVecObj_Jensen_mem_interior hne ⟨by norm_num, by norm_num⟩⟩

/-- `biQuadBoxObj` is strictly `l`-`ProperCone.nonnegOrthant (Fin 2)`-convexlike on `unitBox2D`. -/
theorem isStrictlyLConeConvexlikeOn_biQuadBoxObj :
    IsStrictlyLConeConvexlikeOn (ProperCone.nonnegOrthant (Fin 2)) biQuadBoxObj unitBox2D := by
  rw [isStrictlyLConeConvexlikeOn_iff]
  intro x₁ hx₁ x₂ hx₂ hne t ht
  let x₃ := t • x₁ + (1 - t) • x₂
  refine ⟨x₃, convex_unitBox2D hx₁ hx₂ ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1),
    setLtL_iff.mpr fun z hz ↦ ?_⟩
  rcases Set.mem_add.mp hz with ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
  have hb₁ : y₁ - biQuadVecObj x₁ ∈ unitBox2D := mem_biQuadBoxObj_iff.mp hy₁
  have hb₂ : y₂ - biQuadVecObj x₂ ∈ unitBox2D := mem_biQuadBoxObj_iff.mp hy₂
  let b₃ := t • (y₁ - biQuadVecObj x₁) + (1 - t) • (y₂ - biQuadVecObj x₂)
  have hb₃ : b₃ ∈ unitBox2D :=
    convex_unitBox2D hb₁ hb₂ ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)
  refine Set.mem_add.mpr ⟨biQuadVecObj x₃ + b₃,
    mem_biQuadBoxObj_iff.mpr (by simpa using hb₃),
    t • biQuadVecObj x₁ + (1 - t) • biQuadVecObj x₂ - biQuadVecObj x₃,
    biQuadVecObj_Jensen_mem_interior hne ht, ?_⟩
  dsimp [b₃]; module

/-- `biQuadBoxObj` is strictly quasi `l`-`ProperCone.nonnegOrthant (Fin 2)`-convexlike on
`unitBox2D`. -/
theorem isStrictlyQuasiLConeConvexlikeOn_biQuadBoxObj :
    IsStrictlyQuasiLConeConvexlikeOn (ProperCone.nonnegOrthant (Fin 2)) biQuadBoxObj unitBox2D := by
  rw [isStrictlyQuasiLConeConvexlikeOn_iff]
  intro x₁ hx₁ x₂ hx₂ hne
  obtain ⟨x₃, hx₃, hlt⟩ := isStrictlyLConeConvexlikeOn_iff.mp
    isStrictlyLConeConvexlikeOn_biQuadBoxObj x₁ hx₁ x₂ hx₂ hne (1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨x₃, hx₃, 1 / 2, ⟨by norm_num, by norm_num⟩, hlt⟩

/-- `biQuadBoxObj` is strictly `u`-`ProperCone.nonnegOrthant (Fin 2)`-convexlike on `unitBox2D`. -/
theorem isStrictlyUConeConvexlikeOn_biQuadBoxObj :
    IsStrictlyUConeConvexlikeOn (ProperCone.nonnegOrthant (Fin 2)) biQuadBoxObj unitBox2D := by
  rw [isStrictlyUConeConvexlikeOn_iff]
  intro x₁ hx₁ x₂ hx₂ hne t ht
  let x₃ := t • x₁ + (1 - t) • x₂
  refine ⟨x₃, convex_unitBox2D hx₁ hx₂ ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1),
    setLtU_iff.mpr fun z hz ↦ ?_⟩
  have hb : z - biQuadVecObj x₃ ∈ unitBox2D := mem_biQuadBoxObj_iff.mp hz
  let b := z - biQuadVecObj x₃
  refine Set.mem_sub.mpr ⟨t • (biQuadVecObj x₁ + b) + (1 - t) • (biQuadVecObj x₂ + b),
    Set.add_mem_add
      (Set.smul_mem_smul_set (mem_biQuadBoxObj_iff.mpr (by simpa [b] using hb)))
      (Set.smul_mem_smul_set (mem_biQuadBoxObj_iff.mpr (by simpa [b] using hb))),
    t • biQuadVecObj x₁ + (1 - t) • biQuadVecObj x₂ - biQuadVecObj x₃,
    biQuadVecObj_Jensen_mem_interior hne ht, ?_⟩
  dsimp [b]; module

/-- `biQuadBoxObj` is strictly quasi `u`-`ProperCone.nonnegOrthant (Fin 2)`-convexlike on
`unitBox2D`. -/
theorem isStrictlyQuasiUConeConvexlikeOn_biQuadBoxObj :
    IsStrictlyQuasiUConeConvexlikeOn (ProperCone.nonnegOrthant (Fin 2)) biQuadBoxObj unitBox2D := by
  rw [isStrictlyQuasiUConeConvexlikeOn_iff]
  intro x₁ hx₁ x₂ hx₂ hne
  obtain ⟨x₃, hx₃, hlt⟩ := isStrictlyUConeConvexlikeOn_iff.mp
    isStrictlyUConeConvexlikeOn_biQuadBoxObj x₁ hx₁ x₂ hx₂ hne (1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨x₃, hx₃, 1 / 2, ⟨by norm_num, by norm_num⟩, hlt⟩

/-- `biQuadBoxObj` is strictly `p`-`ProperCone.nonnegOrthant (Fin 2)`-convexlike on `unitBox2D`. -/
theorem isStrictlyPConeConvexlikeOn_biQuadBoxObj :
    IsStrictlyPConeConvexlikeOn (ProperCone.nonnegOrthant (Fin 2)) biQuadBoxObj unitBox2D := by
  rw [isStrictlyPConeConvexlikeOn_iff]
  intro x₁ hx₁ x₂ hx₂ hne t ht
  let x₃ := t • x₁ + (1 - t) • x₂
  let ones : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hones : ones ∈ unitBox2D := ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  have hsec : biQuadVecObj x₃ + ones ∈
      coneUpperSection (ProperCone.nonnegOrthant (Fin 2)) (biQuadBoxObj x₃) := by
    rw [mem_coneUpperSection_iff]
    intro a ha
    obtain ⟨hab0, hab1⟩ := mem_unitBox2D_iff.mp (mem_biQuadBoxObj_iff.mp ha)
    have hle0 : a 0 - biQuadVecObj x₃ 0 ≤ 1 := by simpa using hab0.2
    have hle1 : a 1 - biQuadVecObj x₃ 1 ≤ 1 := by simpa using hab1.2
    rw [ProperCone.mem_nonnegOrthant_iff, Fin.forall_fin_two]
    constructor
    · simp only [PiLp.sub_apply, PiLp.add_apply, ones]; linarith
    · simp only [PiLp.sub_apply, PiLp.add_apply, ones]; linarith
  refine ⟨x₃, convex_unitBox2D hx₁ hx₂ ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1),
    setLtP_iff.mpr ⟨t • (biQuadVecObj x₁ + ones) + (1 - t) • (biQuadVecObj x₂ + ones), ?_,
      Set.add_mem_add
        (Set.smul_mem_smul_set (mem_biQuadBoxObj_iff.mpr (by simpa using hones)))
        (Set.smul_mem_smul_set (mem_biQuadBoxObj_iff.mpr (by simpa using hones)))⟩⟩
  refine Set.mem_add.mpr ⟨biQuadVecObj x₃ + ones, hsec,
    t • biQuadVecObj x₁ + (1 - t) • biQuadVecObj x₂ - biQuadVecObj x₃,
    biQuadVecObj_Jensen_mem_interior hne ht, ?_⟩
  module

/-- `biQuadBoxObj` is strictly quasi `p`-`ProperCone.nonnegOrthant (Fin 2)`-convexlike on
`unitBox2D`. -/
theorem isStrictlyQuasiPConeConvexlikeOn_biQuadBoxObj :
    IsStrictlyQuasiPConeConvexlikeOn (ProperCone.nonnegOrthant (Fin 2)) biQuadBoxObj unitBox2D :=
  isStrictlyPConeConvexlikeOn_biQuadBoxObj.isStrictlyQuasiPConeConvexlikeOn

/-- Exact efficient solution set of `biQuadVecObj` on `unitBox2D`: the horizontal segment
`[0, 1] × {0}`. -/
theorem vecEfficientSolSet_biQuadVecObj_eq :
    vecEfficientSolSet (ProperCone.nonnegOrthant (Fin 2)) biQuadVecObj unitBox2D =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 1 ∧ x 1 = 0} := by
  ext x
  simp only [mem_vecEfficientSolSet_iff, mem_unitBox2D_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨hx0, hx1⟩, heff⟩ ↦ ⟨hx0, ?_⟩,
    fun ⟨hx0, hx1⟩ ↦ ⟨⟨hx0, by rw [hx1]; exact ⟨le_rfl, zero_le_one⟩⟩,
      fun y ⟨hy0, hy1⟩ hmem ↦ ?_⟩⟩
  · by_contra hx1_ne
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else 0)
    have hy : y 0 ∈ Set.Icc 0 1 ∧ y 1 ∈ Set.Icc 0 1 := by
      simp only [y, Fin.isValue, ↓reduceIte, one_ne_zero]
      exact ⟨hx0, le_rfl, zero_le_one⟩
    refine heff y hy ⟨?_, ?_⟩
    · rw [Set.mem_neg, neg_sub, SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff,
        Fin.forall_fin_two]
      exact ⟨by simpa [y] using sq_nonneg (x 1), by simpa [y] using sq_nonneg (x 1)⟩
    · rw [Set.mem_singleton_iff]
      intro h0
      have hcoord : (biQuadVecObj y - biQuadVecObj x) 0 = 0 := by rw [h0]; simp
      exact hx1_ne (by simpa [y] using hcoord)
  · rcases hmem with ⟨hnegC, hne0⟩
    rw [Set.mem_neg, neg_sub, SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff,
      Fin.forall_fin_two] at hnegC
    have hc0 : 0 ≤ (biQuadVecObj x - biQuadVecObj y) 0 := hnegC.1
    have hc1 : 0 ≤ (biQuadVecObj x - biQuadVecObj y) 1 := hnegC.2
    simp only [PiLp.sub_apply, biQuadVecObj_apply_zero, biQuadVecObj_apply_one, hx1] at hc0 hc1
    have hy0_eq : y 0 = x 0 := le_antisymm
      (by nlinarith [hx0.1, hy0.1, sq_nonneg (y 1)])
      (by nlinarith [hx0.2, hy0.2, sq_nonneg (y 1)])
    have hy1_sq : (y 1) ^ 2 ≤ 0 := by rw [hy0_eq] at hc0; linarith
    have hy1_eq : y 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hy1_sq (sq_nonneg (y 1)))
    have hxy : y = x := PiLp.ext (Fin.forall_fin_two.mpr ⟨hy0_eq, hy1_eq.trans hx1.symm⟩)
    exact hne0 (by simp [hxy])

/-- The efficient solution set of `biQuadVecObj` on `unitBox2D` is neither a subsingleton nor equal
to all of `unitBox2D`. -/
theorem not_subsingleton_and_ne_unitBox2D_vecEfficientSolSet_biQuadVecObj :
    ¬ (vecEfficientSolSet (ProperCone.nonnegOrthant (Fin 2)) biQuadVecObj unitBox2D).Subsingleton ∧
      vecEfficientSolSet (ProperCone.nonnegOrthant (Fin 2)) biQuadVecObj unitBox2D ≠ unitBox2D := by
  rw [vecEfficientSolSet_biQuadVecObj_eq]
  refine ⟨fun hsub ↦ ?_, fun heq ↦ ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 1 ∧ x 1 = 0} :=
      ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
    have he₀ : e₀ ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 1 ∧ x 1 = 0} :=
      ⟨by simp [e₀], by simp [e₀]⟩
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (hsub h0 he₀)
    norm_num [e₀] at hcoord
  · let ones : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    have hmem : ones ∈ unitBox2D := ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
    rw [← heq, Set.mem_ofPred_eq] at hmem
    have h1 : (1 : ℝ) = 0 := hmem.2
    norm_num at h1

/-- Exact `l`-minimal solution set of `biQuadBoxObj` on `unitBox2D`: the horizontal segment
`[0, 1] × {0}`. -/
theorem lMinimalSolSet_biQuadBoxObj_eq :
    lMinimalSolSet (ProperCone.nonnegOrthant (Fin 2)) biQuadBoxObj unitBox2D =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 1 ∧ x 1 = 0} := by
  rw [← vecEfficientSolSet_biQuadVecObj_eq,
    ← lMinimalSolSet_singleton_eq_vecEfficientSolSet
      (ProperCone.isRegular_nonnegOrthant (Fin 2)).isSalient]
  have hrel : ∀ a b : EuclideanSpace ℝ (Fin 2),
      SetLeL (ProperCone.nonnegOrthant (Fin 2)) (biQuadBoxObj a) (biQuadBoxObj b) ↔
        SetLeL (ProperCone.nonnegOrthant (Fin 2)) {biQuadVecObj a} {biQuadVecObj b} := by
    intro a b
    rw [setLeL_iff, setLeL_iff, singleton_subset_singleton_add_iff]
    refine ⟨fun h ↦ ?_, fun h z hz ↦ ?_⟩
    · have hb_mem : biQuadVecObj b ∈ biQuadBoxObj b :=
        mem_biQuadBoxObj_iff.mpr (by simp [zero_mem_and_not_subsingleton_unitBox2D.1])
      rcases Set.mem_add.mp (h hb_mem) with ⟨u, hu, c, hc, huc⟩
      have hub : u - biQuadVecObj a ∈ ProperCone.nonnegOrthant (Fin 2) := by
        have hub_box := mem_biQuadBoxObj_iff.mp hu
        rw [ProperCone.mem_nonnegOrthant_iff, Fin.forall_fin_two]
        exact ⟨hub_box.1.1, hub_box.2.1⟩
      rw [show biQuadVecObj b - biQuadVecObj a = (u - biQuadVecObj a) + c by rw [← huc]; abel]
      exact (ProperCone.nonnegOrthant (Fin 2)).add_mem hub hc
    · have hzb : z - biQuadVecObj b ∈ unitBox2D := mem_biQuadBoxObj_iff.mp hz
      refine Set.mem_add.mpr ⟨biQuadVecObj a + (z - biQuadVecObj b),
        mem_biQuadBoxObj_iff.mpr (by simpa using hzb), biQuadVecObj b - biQuadVecObj a, h, ?_⟩
      abel
  ext x
  simp only [mem_lMinimalSolSet, hrel]

/-- Concrete instantiation: `lWeakMinimalSolSet` of `biQuadBoxObj` on `unitBox2D` is
contractible. -/
theorem isContractibleSet_lWeakMinimalSolSet_biQuadBoxObj :
    IsContractibleSet
      (lWeakMinimalSolSet (ProperCone.nonnegOrthant (Fin 2)) biQuadBoxObj unitBox2D) :=
  isContractibleSet_lWeakMinimalSolSet (ProperCone.isRegular_nonnegOrthant (Fin 2))
    nonempty_unitBox2D isCompact_unitBox2D isStarshaped_unitBox2D
    (isConeContinuousOn_biQuadBoxObj _) isStrictlyQuasiLConeConvexlikeOn_biQuadBoxObj
    (fun x _ ↦ nonempty_biQuadBoxObj x) (fun x _ ↦ isConeCompact_biQuadBoxObj _ x)

/-- Concrete instantiation: `lMinimalSolSet` of `biQuadBoxObj` on `unitBox2D` is contractible. -/
theorem isContractibleSet_lMinimalSolSet_biQuadBoxObj :
    IsContractibleSet
      (lMinimalSolSet (ProperCone.nonnegOrthant (Fin 2)) biQuadBoxObj unitBox2D) :=
  isContractibleSet_lMinimalSolSet (ProperCone.isRegular_nonnegOrthant (Fin 2))
    nonempty_unitBox2D isCompact_unitBox2D isStarshaped_unitBox2D
    (isConeContinuousOn_biQuadBoxObj _) isStrictlyQuasiLConeConvexlikeOn_biQuadBoxObj
    (fun x _ ↦ nonempty_biQuadBoxObj x) (fun x _ ↦ isConeCompact_biQuadBoxObj _ x)

/-- Concrete instantiation: `uWeakMinimalSolSet` of `biQuadBoxObj` on `unitBox2D` is
contractible. -/
theorem isContractibleSet_uWeakMinimalSolSet_biQuadBoxObj :
    IsContractibleSet
      (uWeakMinimalSolSet (ProperCone.nonnegOrthant (Fin 2)) biQuadBoxObj unitBox2D) :=
  isContractibleSet_uWeakMinimalSolSet (ProperCone.isRegular_nonnegOrthant (Fin 2))
    nonempty_unitBox2D isCompact_unitBox2D isStarshaped_unitBox2D
    (isConeContinuousOn_biQuadBoxObj _) isStrictlyQuasiUConeConvexlikeOn_biQuadBoxObj
    (fun x _ ↦ nonempty_biQuadBoxObj x) (fun x _ ↦ isConeConvex_biQuadBoxObj _ x)
    (fun x _ ↦ isConeCompact_biQuadBoxObj _ x)

/-- Concrete instantiation: `uMinimalSolSet` of `biQuadBoxObj` on `unitBox2D` is contractible. -/
theorem isContractibleSet_uMinimalSolSet_biQuadBoxObj :
    IsContractibleSet
      (uMinimalSolSet (ProperCone.nonnegOrthant (Fin 2)) biQuadBoxObj unitBox2D) :=
  isContractibleSet_uMinimalSolSet (ProperCone.isRegular_nonnegOrthant (Fin 2))
    nonempty_unitBox2D isCompact_unitBox2D isStarshaped_unitBox2D
    (isConeContinuousOn_biQuadBoxObj _) isStrictlyQuasiUConeConvexlikeOn_biQuadBoxObj
    (fun x _ ↦ nonempty_biQuadBoxObj x) (fun x _ ↦ isConeConvex_biQuadBoxObj _ x)
    (fun x _ ↦ isConeCompact_biQuadBoxObj _ x)

/-- Concrete instantiation: `pWeakMinimalSolSet` of `biQuadBoxObj` on `unitBox2D` is arcwise
connected. -/
theorem isArcwiseConnectedSet_pWeakMinimalSolSet_biQuadBoxObj :
    IsArcwiseConnectedSet
      (pWeakMinimalSolSet (ProperCone.nonnegOrthant (Fin 2)) biQuadBoxObj unitBox2D) :=
  isArcwiseConnectedSet_pWeakMinimalSolSet (ProperCone.isRegular_nonnegOrthant (Fin 2))
    nonempty_unitBox2D isCompact_unitBox2D isConeLSCOn_neg_biQuadBoxObj
    isStrictlyPConeConvexlikeOn_biQuadBoxObj (fun x _ ↦ nonempty_biQuadBoxObj x)
    (fun x _ ↦ isConeConvex_biQuadBoxObj _ x) (fun x _ ↦ isConeCompact_biQuadBoxObj _ x)

/-- Concrete instantiation: `pWeakMinimalSolSet` of `biQuadBoxObj` on `unitBox2D` is
contractible. -/
theorem isContractibleSet_pWeakMinimalSolSet_biQuadBoxObj :
    IsContractibleSet
      (pWeakMinimalSolSet (ProperCone.nonnegOrthant (Fin 2)) biQuadBoxObj unitBox2D) :=
  isContractibleSet_pWeakMinimalSolSet (ProperCone.isRegular_nonnegOrthant (Fin 2))
    nonempty_unitBox2D isCompact_unitBox2D isConeLSCOn_neg_biQuadBoxObj
    isStrictlyPConeConvexlikeOn_biQuadBoxObj (fun x _ ↦ nonempty_biQuadBoxObj x)
    (fun x _ ↦ isConeConvex_biQuadBoxObj _ x) (fun x _ ↦ isConeCompact_biQuadBoxObj _ x)

/-- Concrete instantiation: `pMinimalSolSet` of `biQuadBoxObj` on `unitBox2D` is contractible. -/
theorem isContractibleSet_pMinimalSolSet_biQuadBoxObj :
    IsContractibleSet
      (pMinimalSolSet (ProperCone.nonnegOrthant (Fin 2)) biQuadBoxObj unitBox2D) :=
  isContractibleSet_pMinimalSolSet (ProperCone.isRegular_nonnegOrthant (Fin 2))
    nonempty_unitBox2D isCompact_unitBox2D isConeLSCOn_neg_biQuadBoxObj
    isStrictlyPConeConvexlikeOn_biQuadBoxObj (fun x _ ↦ nonempty_biQuadBoxObj x)
    (fun x _ ↦ isConeConvex_biQuadBoxObj _ x) (fun x _ ↦ isConeCompact_biQuadBoxObj _ x)

/-- Concrete instantiation: `vecWeakEfficientSolSet` of `biQuadVecObj` on `unitBox2D` is
contractible. -/
theorem isContractibleSet_vecWeakEfficientSolSet_biQuadVecObj :
    IsContractibleSet
      (vecWeakEfficientSolSet (ProperCone.nonnegOrthant (Fin 2)) biQuadVecObj unitBox2D) :=
  isContractibleSet_vecWeakEfficientSolSet (ProperCone.isRegular_nonnegOrthant (Fin 2))
    nonempty_unitBox2D isCompact_unitBox2D isStarshaped_unitBox2D
    (isVecConeContinuousOn_biQuadVecObj _) (isVecConeContinuousOn_biQuadVecObj _)
    isStrictlyQuasiVecConeConvexlikeOn_biQuadVecObj

/-- Concrete instantiation: `vecEfficientSolSet` of `biQuadVecObj` on `unitBox2D` is
contractible. -/
theorem isContractibleSet_vecEfficientSolSet_biQuadVecObj :
    IsContractibleSet
      (vecEfficientSolSet (ProperCone.nonnegOrthant (Fin 2)) biQuadVecObj unitBox2D) :=
  isContractibleSet_vecEfficientSolSet (ProperCone.isRegular_nonnegOrthant (Fin 2))
    nonempty_unitBox2D isCompact_unitBox2D isStarshaped_unitBox2D
    (isVecConeContinuousOn_biQuadVecObj _) (isVecConeContinuousOn_biQuadVecObj _)
    isStrictlyQuasiVecConeConvexlikeOn_biQuadVecObj

end BiObjectiveBenchmark2D

/-! ### Non-convex starshaped feasible-set witness in `ℝ²` -/

section NonConvexStarshaped2D

/-- The L-shaped union `({0} × [0, 1]) ∪ ([0, 1] × {0})` in `EuclideanSpace ℝ (Fin 2)`, a compact
starshaped set that is not convex. -/
def lShapedDomain2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0 = 0 ∧ x 1 ∈ Set.Icc 0 1) ∨ (x 1 = 0 ∧ x 0 ∈ Set.Icc 0 1)}
lemma lShapedDomain2D_def :
    lShapedDomain2D =
      {x : EuclideanSpace ℝ (Fin 2) |
        (x 0 = 0 ∧ x 1 ∈ Set.Icc 0 1) ∨ (x 1 = 0 ∧ x 0 ∈ Set.Icc 0 1)} := rfl
@[simp, grind =] lemma mem_lShapedDomain2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lShapedDomain2D ↔
      (x 0 = 0 ∧ x 1 ∈ Set.Icc 0 1) ∨ (x 1 = 0 ∧ x 0 ∈ Set.Icc 0 1) := .rfl

/-- `lShapedDomain2D` is nonempty. -/
theorem nonempty_lShapedDomain2D : lShapedDomain2D.Nonempty :=
  ⟨0, Or.inl ⟨rfl, le_rfl, zero_le_one⟩⟩

/-- `lShapedDomain2D` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_lShapedDomain2D : IsCompact lShapedDomain2D := by
  have heq : lShapedDomain2D =
      unitBox2D ∩ ({x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} ∪
        {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0}) := by
    ext x
    simp only [mem_lShapedDomain2D_iff, Set.mem_inter_iff, mem_unitBox2D_iff, Set.mem_union,
      Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro (⟨h0, h1⟩ | ⟨h1, h0⟩)
      · exact ⟨⟨by rw [h0]; exact ⟨le_rfl, zero_le_one⟩, h1⟩, Or.inl h0⟩
      · exact ⟨⟨h0, by rw [h1]; exact ⟨le_rfl, zero_le_one⟩⟩, Or.inr h1⟩
    · rintro ⟨⟨hx0, hx1⟩, h0 | h1⟩
      · exact Or.inl ⟨h0, hx1⟩
      · exact Or.inr ⟨h1, hx0⟩
  rw [heq]
  exact isCompact_unitBox2D.inter_right
    ((isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).union
      (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const))

/-- `lShapedDomain2D` is starshaped (with `0` in its star kernel). -/
theorem isStarshaped_lShapedDomain2D : IsStarshaped lShapedDomain2D := by
  rw [isStarshaped_iff]
  refine ⟨0, mem_starKernel_iff.mpr ⟨Or.inl ⟨rfl, le_rfl, zero_le_one⟩, fun t ht y hy ↦ ?_⟩⟩
  rw [smul_zero, zero_add, mem_lShapedDomain2D_iff]
  simp only [PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  have ht' : 0 ≤ 1 - t ∧ 1 - t ≤ 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  rcases mem_lShapedDomain2D_iff.mp hy with ⟨hy0, hy1⟩ | ⟨hy1, hy0⟩
  · exact Or.inl ⟨by simp [hy0], mul_nonneg ht'.1 hy1.1, by nlinarith [ht'.2, hy1.2]⟩
  · exact Or.inr ⟨by simp [hy1], mul_nonneg ht'.1 hy0.1, by nlinarith [ht'.2, hy0.2]⟩

/-- `lShapedDomain2D` is not convex over `ℝ`. -/
theorem not_convex_lShapedDomain2D : ¬ Convex ℝ lShapedDomain2D := by
  intro hconv
  let e₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  let e₁ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1)
  have he₀ : e₀ ∈ lShapedDomain2D := Or.inr ⟨by simp [e₀], by simp [e₀]⟩
  have he₁ : e₁ ∈ lShapedDomain2D := Or.inl ⟨by simp [e₁], by simp [e₁]⟩
  have hmid : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁ ∈ lShapedDomain2D :=
    hconv he₀ he₁ (by norm_num) (by norm_num) (by norm_num)
  rcases mem_lShapedDomain2D_iff.mp hmid with ⟨hm0, _⟩ | ⟨hm1, _⟩
  · simp [e₀, e₁] at hm0
  · simp [e₀, e₁] at hm1

/-- Radial quadratic box-valued objective
`x ↦ {((x 0)^2 + (x 1)^2, (x 0)^2 + (x 1)^2)} + unitBox2D` on `EuclideanSpace ℝ (Fin 2)`. -/
def radialQuadBoxObj (x : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 (fun _ : Fin 2 ↦ (x 0) ^ 2 + (x 1) ^ 2)} + unitBox2D
lemma radialQuadBoxObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    radialQuadBoxObj x = {WithLp.toLp 2 (fun _ : Fin 2 ↦ (x 0) ^ 2 + (x 1) ^ 2)} + unitBox2D :=
  rfl
@[simp, grind =] lemma mem_radialQuadBoxObj_iff {x y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ radialQuadBoxObj x ↔
      y - WithLp.toLp 2 (fun _ : Fin 2 ↦ (x 0) ^ 2 + (x 1) ^ 2) ∈ unitBox2D := by
  rw [radialQuadBoxObj_def]
  refine ⟨fun h ↦ ?_, fun h ↦ Set.mem_add.mpr ⟨_, rfl, _, h, add_sub_cancel _ y⟩⟩
  rcases Set.mem_add.mp h with ⟨u, hu, b, hb, rfl⟩
  rw [Set.mem_singleton_iff.mp hu, add_sub_cancel_left]; exact hb

/-- `radialQuadBoxObj` is `C`-continuous on `lShapedDomain2D` for every proper cone `C` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isConeContinuousOn_radialQuadBoxObj (C : ProperCone ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsConeContinuousOn C radialQuadBoxObj lShapedDomain2D := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 (fun _ : Fin 2 ↦ (x 0) ^ 2 + (x 1) ^ 2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
      ((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2))
  exact (isSetContinuousOn_singleton_add_of_isCompact hcont.continuousOn
    isCompact_unitBox2D).isConeContinuousOn C

/-- `radialQuadBoxObj` is strictly quasi `l`-`ProperCone.nonnegOrthant (Fin 2)`-convexlike on the
non-convex starshaped domain `lShapedDomain2D` (witnessed at `x₃ = 0` and `t = 1 / 2`). -/
theorem isStrictlyQuasiLConeConvexlikeOn_radialQuadBoxObj :
    IsStrictlyQuasiLConeConvexlikeOn (ProperCone.nonnegOrthant (Fin 2))
      radialQuadBoxObj lShapedDomain2D := by
  rw [isStrictlyQuasiLConeConvexlikeOn_iff]
  intro x₁ hx₁ x₂ hx₂ hne
  refine ⟨0, Or.inl ⟨rfl, le_rfl, zero_le_one⟩, 1 / 2, ⟨by norm_num, by norm_num⟩,
    setLtL_iff.mpr fun z hz ↦ ?_⟩
  rcases Set.mem_add.mp hz with ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (x₁ 0) ^ 2 + (x₁ 1) ^ 2)
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (x₂ 0) ^ 2 + (x₂ 1) ^ 2)
  have hb₁ : y₁ - v₁ ∈ unitBox2D := mem_radialQuadBoxObj_iff.mp hy₁
  have hb₂ : y₂ - v₂ ∈ unitBox2D := mem_radialQuadBoxObj_iff.mp hy₂
  let b₃ := (1 / 2 : ℝ) • (y₁ - v₁) + (1 - 1 / 2 : ℝ) • (y₂ - v₂)
  have hb₃_mem : b₃ ∈ radialQuadBoxObj 0 := by
    rw [mem_radialQuadBoxObj_iff]
    have h0 : WithLp.toLp 2 (fun _ : Fin 2 ↦ ((0 : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
        ((0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2) = 0 := by ext i; simp
    rw [h0, sub_zero]
    exact convex_unitBox2D hb₁ hb₂ (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < (1 / 2 : ℝ) * ((x₁ 0) ^ 2 + (x₁ 1) ^ 2) +
      (1 - 1 / 2 : ℝ) * ((x₂ 0) ^ 2 + (x₂ 1) ^ 2) := by
    by_contra! hle
    have hx₁0 : x₁ 0 = 0 := by
      nlinarith [sq_nonneg (x₁ 0), sq_nonneg (x₁ 1), sq_nonneg (x₂ 0), sq_nonneg (x₂ 1)]
    have hx₁1 : x₁ 1 = 0 := by
      nlinarith [sq_nonneg (x₁ 0), sq_nonneg (x₁ 1), sq_nonneg (x₂ 0), sq_nonneg (x₂ 1)]
    have hx₂0 : x₂ 0 = 0 := by
      nlinarith [sq_nonneg (x₁ 0), sq_nonneg (x₁ 1), sq_nonneg (x₂ 0), sq_nonneg (x₂ 1)]
    have hx₂1 : x₂ 1 = 0 := by
      nlinarith [sq_nonneg (x₁ 0), sq_nonneg (x₁ 1), sq_nonneg (x₂ 0), sq_nonneg (x₂ 1)]
    exact hne (PiLp.ext (Fin.forall_fin_two.mpr ⟨hx₁0.trans hx₂0.symm, hx₁1.trans hx₂1.symm⟩))
  have hint : (1 / 2 : ℝ) • v₁ + (1 - 1 / 2 : ℝ) • v₂ ∈
      interior (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [ProperCone.mem_interior_nonnegOrthant_iff, Fin.forall_fin_two]
    exact ⟨by simpa [v₁, v₂] using hpos, by simpa [v₁, v₂] using hpos⟩
  refine Set.mem_add.mpr ⟨b₃, hb₃_mem, (1 / 2 : ℝ) • v₁ + (1 - 1 / 2 : ℝ) • v₂, hint, ?_⟩
  dsimp [b₃]; module

/-- Non-vacuity instantiation on a non-convex starshaped feasible set: `lMinimalSolSet` of
`radialQuadBoxObj` on `lShapedDomain2D` is contractible. -/
theorem isContractibleSet_lMinimalSolSet_lShapedDomain2D :
    IsContractibleSet
      (lMinimalSolSet (ProperCone.nonnegOrthant (Fin 2)) radialQuadBoxObj lShapedDomain2D) :=
  isContractibleSet_lMinimalSolSet (ProperCone.isRegular_nonnegOrthant (Fin 2))
    nonempty_lShapedDomain2D isCompact_lShapedDomain2D isStarshaped_lShapedDomain2D
    (isConeContinuousOn_radialQuadBoxObj _) isStrictlyQuasiLConeConvexlikeOn_radialQuadBoxObj
    (fun _ _ ↦ (Set.singleton_nonempty _).add nonempty_unitBox2D)
    (fun _ _ ↦ isConeCompact_of_isCompact (isCompact_singleton.add isCompact_unitBox2D) _)

end NonConvexStarshaped2D

end Papers.arxiv_2311_15185
