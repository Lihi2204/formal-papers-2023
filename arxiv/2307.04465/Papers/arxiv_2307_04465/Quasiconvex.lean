module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Comăneci, "Tropical convexity in
   location problems", arXiv:2307.04465, https://arxiv.org/abs/2307.04465, DOI:
   https://doi.org/10.1007/s00186-024-00869-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04465.StarConvex

/-!
# Tropically Quasiconvex Functions, Monotone Boundary Extensions, and Sublevel Characterizations

Formalization of Section 4 of Andrei Comăneci,
*Tropical convexity in location problems* (`arXiv:2307.04465v1`), building on
`Papers.arxiv_2307_04465.StarConvex`:
(1) canonical lifts `canonLift` on `ProjTorus ι` and (strictly) `△`-star-quasiconvex functions;
(2) `△`-star-quasiconvexity of simplex gauges, `asymDist`, tropical $L^p$ gauges, and `symmDist`;
(3) monotone, strictly monotone, and continuous extensions from `orthantBoundary ι`;
(4) sublevel-set characterizations of (strict) `△`-star-quasiconvexity and sharpness witnesses; and
(5) Euclidean (strict) convexity of `canonLift γ` for monotone (strictly) convex `γ`.

## Main declarations

* `Papers.arxiv_2307_04465.canonLift`, `Papers.arxiv_2307_04465.canonLift_zero`,
  `Papers.arxiv_2307_04465.canonLift_projTorusMk_of_mem_orthantBoundary`,
  `Papers.arxiv_2307_04465.IsTriangStarQuasiconvex`,
  `Papers.arxiv_2307_04465.IsStrictTriangStarQuasiconvex`,
  `Papers.arxiv_2307_04465.IsStrictTriangStarQuasiconvex.isTriangStarQuasiconvex`,
  `Papers.arxiv_2307_04465.IsTriangStarQuasiconvex.kernel_le`,
  `Papers.arxiv_2307_04465.IsStrictTriangStarQuasiconvex.kernel_lt_of_ne`,
  `Papers.arxiv_2307_04465.IsTriangStarQuasiconvex.le_of_mem_geodesicSeg`,
  `Papers.arxiv_2307_04465.IsStrictTriangStarQuasiconvex.lt_of_mem_geodesicSeg_of_ne`,
  `Papers.arxiv_2307_04465.isTriangStarQuasiconvex_iff_subtype`,
  `Papers.arxiv_2307_04465.isStrictTriangStarQuasiconvex_iff_subtype`.
* `Papers.arxiv_2307_04465.isTriangStarQuasiconvex_simplexGauge`,
  `Papers.arxiv_2307_04465.isStrictTriangStarQuasiconvex_simplexGauge`,
  `Papers.arxiv_2307_04465.isStrictTriangStarQuasiconvex_asymDist`,
  `Papers.arxiv_2307_04465.isTriangStarQuasiconvex_lpGauge`,
  `Papers.arxiv_2307_04465.isStrictTriangStarQuasiconvex_lpGauge`,
  `Papers.arxiv_2307_04465.isTriangStarQuasiconvex_symmDist`,
  `Papers.arxiv_2307_04465.not_isStrictTriangStarQuasiconvex_lpGauge_top_fin_three`.
* `Papers.arxiv_2307_04465.exists_monotone_extension_orthantBoundary`,
  `Papers.arxiv_2307_04465.exists_strictMono_extension_orthantBoundary`,
  `Papers.arxiv_2307_04465.exists_continuous_monotone_extension_orthantBoundary`,
  `Papers.arxiv_2307_04465.exists_continuous_strictMono_extension_orthantBoundary`,
  `Papers.arxiv_2307_04465.exists_monotoneOn_extension_orthantBoundary`,
  `Papers.arxiv_2307_04465.exists_strictMonoOn_extension_orthantBoundary`,
  `Papers.arxiv_2307_04465.exists_continuousOn_monotoneOn_extension_orthantBoundary`,
  `Papers.arxiv_2307_04465.exists_continuousOn_strictMonoOn_extension_orthantBoundary`,
  `Papers.arxiv_2307_04465.isTriangStarQuasiconvex_iff_orthantBoundary`,
  `Papers.arxiv_2307_04465.isStrictTriangStarQuasiconvex_iff_orthantBoundary`.
* `Papers.arxiv_2307_04465.isTriangStarQuasiconvex_iff_sublevel`,
  `Papers.arxiv_2307_04465.exists_isTriangStarQuasiconvex_iff_sublevel`,
  `Papers.arxiv_2307_04465.IsStrictTriangStarQuasiconvex.isStrictTriangStarConvex_sublevel`,
  `Papers.arxiv_2307_04465.IsStrictTriangStarQuasiconvex.interior_sublevel_eq`,
  `Papers.arxiv_2307_04465.IsStrictTriangStarQuasiconvex.interior_sublevel_eq_of_ne`,
  `Papers.arxiv_2307_04465.isStrictTriangStarQuasiconvex_iff_sublevel`,
  `Papers.arxiv_2307_04465.isStrictTriangStarQuasiconvex_iff_sublevel_of_nontrivial`,
  `Papers.arxiv_2307_04465.exists_isStrictTriangStarQuasiconvex_iff_sublevel`,
  `Papers.arxiv_2307_04465.exists_isStrictTriangStarQuasiconvex_iff_sublevel_of_nontrivial`,
  `exists_continuous_strictTriangStarConvex_sublevel_not_strictQuasiconvex`,
  `exists_strictTriangStarQuasiconvex_not_strictTriangStarConvex_sublevel`.
* `Papers.arxiv_2307_04465.convexOn_canonLift`,
  `Papers.arxiv_2307_04465.strictConvexOn_canonLift`,
  `Papers.arxiv_2307_04465.convexOn_canonLift_sub`,
  `Papers.arxiv_2307_04465.strictConvexOn_canonLift_sub`,
  `Papers.arxiv_2307_04465.isGauge_canonLift`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2307.04465v1`, Section 4
`\label{sec:tropQuasiconv}`, lines 649–814):
* Definition 13 (`\label{def:tropqconvfunc}`, lines 663–669): `Papers.arxiv_2307_04465.canonLift`,
  `Papers.arxiv_2307_04465.IsTriangStarQuasiconvex`,
  `Papers.arxiv_2307_04465.IsStrictTriangStarQuasiconvex`.
* Example 14 (`\label{eg:tropicalLp}`, lines 674–698): simplex, `asymDist`, `lpGauge`, and
  `symmDist` `△`-star-quasiconvexity theorems and the $p = \infty$ counterexample.
* Remark 15 and Lemma 16 (`\label{lem:extension}`, lines 700–725): monotone, strictly monotone,
  and continuous extensions from `orthantBoundary ι` to `orthantNonneg ι`.
* Theorem 17 (`\label{th:starQuasiConv}`, lines 752–782) and Remark 18 (lines 784–788): sublevel
  characterizations and plateau / discontinuity sharpness counterexamples.
* Lemma 19 (`\label{lem:convexGammaHat}`, lines 793–813):
  `Papers.arxiv_2307_04465.convexOn_canonLift`,
  `Papers.arxiv_2307_04465.strictConvexOn_canonLift`, and translated-kernel corollaries.

## Formalization Notes

* **Statement discrepancy in Theorem 17 (`\label{th:starQuasiConv}`, `arXiv:2307.04465v1`,
  lines 752–782)**: The strict converse claims that if `f : ProjTorus ι → ℝ` is continuous and all
  nonempty sublevel sets are strictly `△`-star-convex with a common kernel, then `f` is strictly
  `△`-star-quasiconvex. At line 780, the proof identifies `interior {x | f x ≤ f y}` with
  `{x | f x < f y}` via continuity alone, which fails when `f` has a radial plateau. On
  `ProjTorus (Fin 3)`, composing `lpGauge 2` with the continuous radial profile equal to `1` on
  `[1, 2]` gives a continuous, nonnegative, coercive function whose nonempty sublevel sets are
  compact and strictly `△`-star-convex at `0`, yet is not strictly `△`-star-quasiconvex for any
  kernel (`exists_continuous_strictTriangStarConvex_sublevel_not_strictQuasiconvex`). Adding
  `∀ y ≠ v, interior {x | f x ≤ f y} = {x | f x < f y}` yields the sharp equivalence
  `Papers.arxiv_2307_04465.isStrictTriangStarQuasiconvex_iff_sublevel`.
* **Formalization note on Remark 18 (`arXiv:2307.04465v1`, lines 784–788)**: The non-strict
  sublevel characterization holds unconditionally without continuity
  (`Papers.arxiv_2307_04465.isTriangStarQuasiconvex_iff_sublevel`), whereas discontinuity also
  breaks the strict forward direction
  (`exists_strictTriangStarQuasiconvex_not_strictTriangStarConvex_sublevel`).
-/

public section

namespace Papers.arxiv_2307_04465

open PaperLib.Tropical

open scoped ENNReal NNReal

private lemma canonCoord_fin3 {x : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ x i) {i₀ : Fin 3} (hi₀ : x i₀ = 0) :
    canonCoord (projTorusMk x) = x :=
  canonCoord_projTorusMk_eq_self (mem_orthantBoundary_iff.mpr ⟨h0, i₀, hi₀⟩)

private lemma tendsto_inv_nat_add_one :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma not_mem_interior_of_tendsto_compl {α : Type*} [TopologicalSpace α]
    {S : Set α} {a : α} {u : ℕ → α} (hu_not : ∀ n, u n ∉ S)
    (hu_lim : Filter.Tendsto u Filter.atTop (nhds a)) : a ∉ interior S := by
  have hcl : a ∈ closure Sᶜ := mem_closure_of_tendsto hu_lim (Filter.Eventually.of_forall hu_not)
  rwa [closure_compl] at hcl

private def supZeroOrthant {ι : Type*} (x : ι → ℝ) : orthantNonneg ι :=
  ⟨x ⊔ 0, mem_orthantNonneg_iff.mpr fun i ↦ le_max_right (x i) 0⟩

private lemma supZeroOrthant_eq_of_mem {ι : Type*} {x : ι → ℝ} (hx : x ∈ orthantNonneg ι) :
    supZeroOrthant x = ⟨x, hx⟩ :=
  Subtype.ext (funext fun i ↦ max_eq_left (mem_orthantNonneg_iff.mp hx i))

private lemma supZeroOrthant_mono {ι : Type*} : Monotone (supZeroOrthant (ι := ι)) :=
  fun _ _ hab i ↦ max_le_max_right 0 (hab i)

private lemma continuous_supZeroOrthant {ι : Type*} : Continuous (supZeroOrthant (ι := ι)) :=
  (continuous_pi fun i ↦ (continuous_apply i).max continuous_const).subtype_mk _

private lemma exists_lt_of_lt_pi {ι : Type*} {a b : ι → ℝ} (hab : a < b) :
    (∀ i, a i ≤ b i) ∧ ∃ j : ι, a j < b j := by
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp hab
  refine ⟨hle, ?_⟩; by_contra hall; push Not at hall
  exact hne (funext fun i ↦ le_antisymm (hle i) (hall i))

/-! ### 1. Canonical Lift and $\triangle$-Star-Quasiconvex Functions -/

section CanonLiftAndDefs

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The canonical lift `canonLift γ : ProjTorus ι → ℝ` evaluating `γ` on `canonCoord x`. -/
noncomputable def canonLift (γ : (ι → ℝ) → ℝ) (x : ProjTorus ι) : ℝ := γ (canonCoord x)
/-- Definitional expansion of `Papers.arxiv_2307_04465.canonLift`. -/
theorem canonLift_def (γ : (ι → ℝ) → ℝ) (x : ProjTorus ι) :
    canonLift γ x = γ (canonCoord x) := by rfl
@[simp, grind =] theorem canonLift_zero (γ : (ι → ℝ) → ℝ) :
    canonLift γ (0 : ProjTorus ι) = γ 0 := by rw [canonLift_def, canonCoord_zero]

/-- On `orthantBoundary ι`, `canonLift γ` composed with `projTorusMk` recovers `γ`. -/
theorem canonLift_projTorusMk_of_mem_orthantBoundary (γ : (ι → ℝ) → ℝ) {x : ι → ℝ}
    (hx : x ∈ orthantBoundary ι) : canonLift γ (projTorusMk x) = γ x := by
  rw [canonLift_def, canonCoord_projTorusMk_eq_self hx]

/-- Two functions agreeing on `orthantBoundary ι` induce the same `canonLift` on `ProjTorus ι`. -/
theorem canonLift_eq_of_eqOn_orthantBoundary {γ₁ γ₂ : (ι → ℝ) → ℝ}
    (h : Set.EqOn γ₁ γ₂ (orthantBoundary ι)) (x : ProjTorus ι) :
    canonLift γ₁ x = canonLift γ₂ x := h (canonCoord_mem_orthantBoundary x)

/-- Continuity of `canonLift γ` from continuity of `γ` on `orthantBoundary ι`. -/
theorem continuous_canonLift_of_continuousOn {γ : (ι → ℝ) → ℝ}
    (hγ : ContinuousOn γ (orthantBoundary ι)) : Continuous (canonLift γ) :=
  hγ.comp_continuous continuous_canonCoord canonCoord_mem_orthantBoundary

/-- Continuity of `canonLift γ` when `γ` is continuous on `ι → ℝ`. -/
@[continuity, fun_prop] theorem continuous_canonLift {γ : (ι → ℝ) → ℝ} (hγ : Continuous γ) :
    Continuous (canonLift γ) := hγ.comp continuous_canonCoord

/-- Monotonicity of `x ↦ canonLift γ (x - v)` along `geodesicSeg v w` for monotone `γ`. -/
theorem canonLift_mono_of_mem_geodesicSeg {γ : (ι → ℝ) → ℝ}
    (hγ : MonotoneOn γ (orthantNonneg ι)) {v u w : ProjTorus ι} (hu : u ∈ geodesicSeg v w) :
    canonLift γ (u - v) ≤ canonLift γ (w - v) := by
  rw [canonLift_def, canonLift_def]
  exact hγ (canonCoord_mem_orthantNonneg _) (canonCoord_mem_orthantNonneg _)
    (mem_geodesicSeg_iff_canonCoord_le.mp hu)

/-- Strict monotonicity of `x ↦ canonLift γ (x - v)` along `geodesicSeg v w` for strictly
monotone `γ`. -/
theorem canonLift_lt_of_mem_geodesicSeg_of_ne {γ : (ι → ℝ) → ℝ}
    (hγ : StrictMonoOn γ (orthantNonneg ι)) {v u w : ProjTorus ι}
    (hu : u ∈ geodesicSeg v w) (hne : u ≠ w) :
    canonLift γ (u - v) < canonLift γ (w - v) := by
  rw [canonLift_def, canonLift_def]
  refine hγ (canonCoord_mem_orthantNonneg _) (canonCoord_mem_orthantNonneg _)
    (lt_of_le_of_ne (mem_geodesicSeg_iff_canonCoord_le.mp hu) fun h ↦ ?_)
  exact hne (sub_left_inj.mp (canonCoord_injective h))

/-- A function `f : ProjTorus ι → ℝ` is `△`-star-quasiconvex with kernel `v` if
`f x = canonLift γ (x - v)` for some `γ : (ι → ℝ) → ℝ` monotone on `orthantNonneg ι`. -/
def IsTriangStarQuasiconvex (v : ProjTorus ι) (f : ProjTorus ι → ℝ) : Prop :=
  ∃ γ : (ι → ℝ) → ℝ, MonotoneOn γ (orthantNonneg ι) ∧ ∀ x, f x = canonLift γ (x - v)
/-- Definitional expansion of `Papers.arxiv_2307_04465.IsTriangStarQuasiconvex`. -/
theorem isTriangStarQuasiconvex_def (v : ProjTorus ι) (f : ProjTorus ι → ℝ) :
    IsTriangStarQuasiconvex v f =
      (∃ γ : (ι → ℝ) → ℝ, MonotoneOn γ (orthantNonneg ι) ∧ ∀ x, f x = canonLift γ (x - v)) := by
  rfl
@[simp, grind =] theorem isTriangStarQuasiconvex_iff {v : ProjTorus ι} {f : ProjTorus ι → ℝ} :
    IsTriangStarQuasiconvex v f ↔
      ∃ γ : (ι → ℝ) → ℝ, MonotoneOn γ (orthantNonneg ι) ∧ ∀ x, f x = canonLift γ (x - v) :=
  Iff.rfl

/-- A function `f : ProjTorus ι → ℝ` is strictly `△`-star-quasiconvex with kernel `v` if
`f x = canonLift γ (x - v)` for some `γ : (ι → ℝ) → ℝ` strictly monotone on `orthantNonneg ι`. -/
def IsStrictTriangStarQuasiconvex (v : ProjTorus ι) (f : ProjTorus ι → ℝ) : Prop :=
  ∃ γ : (ι → ℝ) → ℝ, StrictMonoOn γ (orthantNonneg ι) ∧ ∀ x, f x = canonLift γ (x - v)
/-- Definitional expansion of `Papers.arxiv_2307_04465.IsStrictTriangStarQuasiconvex`. -/
theorem isStrictTriangStarQuasiconvex_def (v : ProjTorus ι) (f : ProjTorus ι → ℝ) :
    IsStrictTriangStarQuasiconvex v f =
      (∃ γ : (ι → ℝ) → ℝ, StrictMonoOn γ (orthantNonneg ι) ∧ ∀ x, f x = canonLift γ (x - v)) := by
  rfl
@[simp, grind =] theorem isStrictTriangStarQuasiconvex_iff {v : ProjTorus ι}
    {f : ProjTorus ι → ℝ} :
    IsStrictTriangStarQuasiconvex v f ↔
      ∃ γ : (ι → ℝ) → ℝ, StrictMonoOn γ (orthantNonneg ι) ∧ ∀ x, f x = canonLift γ (x - v) :=
  Iff.rfl

/-- Direct constructor of `IsTriangStarQuasiconvex v` for `x ↦ canonLift γ (x - v)`. -/
theorem isTriangStarQuasiconvex_canonLift_sub {γ : (ι → ℝ) → ℝ}
    (hγ : MonotoneOn γ (orthantNonneg ι)) (v : ProjTorus ι) :
    IsTriangStarQuasiconvex v (fun x ↦ canonLift γ (x - v)) := ⟨γ, hγ, fun _ ↦ rfl⟩

/-- Direct constructor of `IsStrictTriangStarQuasiconvex v` for `x ↦ canonLift γ (x - v)`. -/
theorem isStrictTriangStarQuasiconvex_canonLift_sub {γ : (ι → ℝ) → ℝ}
    (hγ : StrictMonoOn γ (orthantNonneg ι)) (v : ProjTorus ι) :
    IsStrictTriangStarQuasiconvex v (fun x ↦ canonLift γ (x - v)) := ⟨γ, hγ, fun _ ↦ rfl⟩

/-- Every strictly `△`-star-quasiconvex function is `△`-star-quasiconvex with the same kernel. -/
theorem IsStrictTriangStarQuasiconvex.isTriangStarQuasiconvex {v : ProjTorus ι}
    {f : ProjTorus ι → ℝ} (hf : IsStrictTriangStarQuasiconvex v f) :
    IsTriangStarQuasiconvex v f := let ⟨γ, hγ, hfγ⟩ := hf; ⟨γ, hγ.monotoneOn, hfγ⟩

/-- Every `△`-star-quasiconvex function attains its global minimum at its kernel. -/
theorem IsTriangStarQuasiconvex.kernel_le {v : ProjTorus ι} {f : ProjTorus ι → ℝ}
    (hf : IsTriangStarQuasiconvex v f) (x : ProjTorus ι) : f v ≤ f x := by
  obtain ⟨γ, hγ, hfγ⟩ := hf; rw [hfγ v, hfγ x, sub_self, canonLift_zero, canonLift_def]
  exact hγ (mem_orthantNonneg_iff.mpr fun _ ↦ le_rfl) (canonCoord_mem_orthantNonneg _)
    (canonCoord_nonneg _)

/-- Every strictly `△`-star-quasiconvex function attains a strict global minimum at its kernel. -/
theorem IsStrictTriangStarQuasiconvex.kernel_lt_of_ne {v : ProjTorus ι} {f : ProjTorus ι → ℝ}
    (hf : IsStrictTriangStarQuasiconvex v f) {x : ProjTorus ι} (hx : x ≠ v) : f v < f x := by
  obtain ⟨γ, hγ, hfγ⟩ := hf; rw [hfγ v, hfγ x, sub_self, canonLift_zero, canonLift_def]
  refine hγ (mem_orthantNonneg_iff.mpr fun _ ↦ le_rfl) (canonCoord_mem_orthantNonneg _)
    (lt_of_le_of_ne (canonCoord_nonneg _) fun h ↦ ?_)
  exact hx (sub_eq_zero.mp (canonCoord_eq_zero_iff.mp h.symm))

/-- A `△`-star-quasiconvex function with kernel `v` is nondecreasing along `geodesicSeg v w`. -/
theorem IsTriangStarQuasiconvex.le_of_mem_geodesicSeg {v : ProjTorus ι} {f : ProjTorus ι → ℝ}
    (hf : IsTriangStarQuasiconvex v f) {u w : ProjTorus ι} (hu : u ∈ geodesicSeg v w) :
    f u ≤ f w := by
  obtain ⟨γ, hγ, hfγ⟩ := hf; rw [hfγ u, hfγ w]; exact canonLift_mono_of_mem_geodesicSeg hγ hu

/-- A strictly `△`-star-quasiconvex function with kernel `v` is strictly increasing along
`geodesicSeg v w`. -/
theorem IsStrictTriangStarQuasiconvex.lt_of_mem_geodesicSeg_of_ne {v : ProjTorus ι}
    {f : ProjTorus ι → ℝ} (hf : IsStrictTriangStarQuasiconvex v f) {u w : ProjTorus ι}
    (hu : u ∈ geodesicSeg v w) (hne : u ≠ w) : f u < f w := by
  obtain ⟨γ, hγ, hfγ⟩ := hf; rw [hfγ u, hfγ w]
  exact canonLift_lt_of_mem_geodesicSeg_of_ne hγ hu hne

/-- Subtype-carrier characterization of `IsTriangStarQuasiconvex` on `orthantNonneg ι`. -/
@[grind =] theorem isTriangStarQuasiconvex_iff_subtype {v : ProjTorus ι} {f : ProjTorus ι → ℝ} :
    IsTriangStarQuasiconvex v f ↔
      ∃ γ₀ : orthantNonneg ι → ℝ, Monotone γ₀ ∧
        ∀ x, f x = γ₀ ⟨canonCoord (x - v), canonCoord_mem_orthantNonneg (x - v)⟩ := by
  refine ⟨fun ⟨γ, hγ, hfγ⟩ ↦ ⟨fun x ↦ γ x.1, fun a b hab ↦ hγ a.2 b.2 hab, fun x ↦ hfγ x⟩,
    fun ⟨γ₀, hγ₀, hfγ₀⟩ ↦ ⟨fun x ↦ γ₀ (supZeroOrthant x),
      fun _ _ _ _ hab ↦ hγ₀ (supZeroOrthant_mono hab), fun x ↦ ?_⟩⟩
  rw [hfγ₀ x, canonLift_def, supZeroOrthant_eq_of_mem (canonCoord_mem_orthantNonneg (x - v))]

/-- Subtype-carrier characterization of `IsStrictTriangStarQuasiconvex` on `orthantNonneg ι`. -/
@[grind =] theorem isStrictTriangStarQuasiconvex_iff_subtype {v : ProjTorus ι}
    {f : ProjTorus ι → ℝ} :
    IsStrictTriangStarQuasiconvex v f ↔
      ∃ γ₀ : orthantNonneg ι → ℝ, StrictMono γ₀ ∧
        ∀ x, f x = γ₀ ⟨canonCoord (x - v), canonCoord_mem_orthantNonneg (x - v)⟩ := by
  refine ⟨fun ⟨γ, hγ, hfγ⟩ ↦ ⟨fun x ↦ γ x.1, fun a b hab ↦ hγ a.2 b.2 hab, fun x ↦ hfγ x⟩,
    fun ⟨γ₀, hγ₀, hfγ₀⟩ ↦ ⟨fun x ↦ γ₀ (supZeroOrthant x), fun a ha b hb hab ↦ ?_, fun x ↦ ?_⟩⟩
  · dsimp only; rw [supZeroOrthant_eq_of_mem ha, supZeroOrthant_eq_of_mem hb]; exact hγ₀ hab
  · rw [hfγ₀ x, canonLift_def, supZeroOrthant_eq_of_mem (canonCoord_mem_orthantNonneg (x - v))]

end CanonLiftAndDefs

/-! ### 2. Simplex Gauges, Asymmetric Tropical Distance, and Tropical $L^p$ Gauges -/

section TropicalGaugesQuasiconvex

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- For nonnegative weights `w`, `x ↦ simplexGauge w (x - v)` is `△`-star-quasiconvex at `v`. -/
theorem isTriangStarQuasiconvex_simplexGauge {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ProjTorus ι) :
    IsTriangStarQuasiconvex v (fun x ↦ simplexGauge w (x - v)) := by
  refine ⟨fun y ↦ ∑ i, w i * y i, fun a _ b _ hab ↦
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hab i) (hw i), fun x ↦ ?_⟩
  dsimp only; rw [simplexGauge_def, canonLift_def]

/-- For positive weights `w`, `x ↦ simplexGauge w (x - v)` is strictly `△`-star-quasiconvex. -/
theorem isStrictTriangStarQuasiconvex_simplexGauge {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (v : ProjTorus ι) : IsStrictTriangStarQuasiconvex v (fun x ↦ simplexGauge w (x - v)) := by
  refine ⟨fun y ↦ ∑ i, w i * y i, fun a _ b _ hab ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hle, j, hj⟩ := exists_lt_of_lt_pi hab
    exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hw i).le)
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj (hw j)⟩
  · dsimp only; rw [simplexGauge_def, canonLift_def]

/-- The asymmetric tropical distance `asymDist v` is strictly `△`-star-quasiconvex at `v`. -/
theorem isStrictTriangStarQuasiconvex_asymDist (v : ProjTorus ι) :
    IsStrictTriangStarQuasiconvex v (asymDist v) := by
  rw [funext (asymDist_def v)]
  exact isStrictTriangStarQuasiconvex_simplexGauge (fun _ ↦ zero_lt_one) v

/-- The asymmetric tropical distance `asymDist v` is `△`-star-quasiconvex at `v`. -/
theorem isTriangStarQuasiconvex_asymDist (v : ProjTorus ι) :
    IsTriangStarQuasiconvex v (asymDist v) :=
  (isStrictTriangStarQuasiconvex_asymDist v).isTriangStarQuasiconvex

/-- For `1 ≤ p`, `x ↦ lpGauge p (x - v)` is `△`-star-quasiconvex with kernel `v`. -/
theorem isTriangStarQuasiconvex_lpGauge {p : ℝ≥0∞} (hp : 1 ≤ p) (v : ProjTorus ι) :
    IsTriangStarQuasiconvex v (fun x ↦ lpGauge p (x - v)) := by
  refine ⟨fun y ↦ ‖WithLp.toLp p y‖, fun a ha b hb hab ↦ ?_, fun x ↦ ?_⟩
  · dsimp only; have ha0 := mem_orthantNonneg_iff.mp ha; have hb0 := mem_orthantNonneg_iff.mp hb
    rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
      refine ciSup_mono (Finite.bddAbove_range _) fun i ↦ ?_
      rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.norm_of_nonneg (ha0 i),
        Real.norm_of_nonneg (hb0 i)]; exact hab i
    · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
      rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le) (by positivity)
      rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.norm_of_nonneg (ha0 i),
        Real.norm_of_nonneg (hb0 i)]; exact hab i
  · dsimp only; rw [lpGauge_def, canonLift_def]

/-- For `1 ≤ p < ⊤`, `x ↦ lpGauge p (x - v)` is strictly `△`-star-quasiconvex with kernel `v`. -/
theorem isStrictTriangStarQuasiconvex_lpGauge {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (v : ProjTorus ι) : IsStrictTriangStarQuasiconvex v (fun x ↦ lpGauge p (x - v)) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hpt
  refine ⟨fun y ↦ ‖WithLp.toLp p y‖, fun a ha b hb hab ↦ ?_, fun x ↦ ?_⟩
  · dsimp only; have ha0 := mem_orthantNonneg_iff.mp ha; have hb0 := mem_orthantNonneg_iff.mp hb
    obtain ⟨hle, j, hj⟩ := exists_lt_of_lt_pi hab
    rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    refine Real.rpow_lt_rpow
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_ (by positivity)
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.norm_of_nonneg (ha0 i),
        Real.norm_of_nonneg (hb0 i)]; exact Real.rpow_le_rpow (ha0 i) (hle i) hp0.le
    · rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.norm_of_nonneg (ha0 j),
        Real.norm_of_nonneg (hb0 j)]; exact Real.rpow_lt_rpow (ha0 j) hj hp0
  · dsimp only; rw [lpGauge_def, canonLift_def]

/-- The symmetric tropical distance `symmDist v` is `△`-star-quasiconvex with kernel `v`. -/
theorem isTriangStarQuasiconvex_symmDist (v : ProjTorus ι) :
    IsTriangStarQuasiconvex v (symmDist v) := by
  rw [funext (symmDist_def v)]; exact isTriangStarQuasiconvex_lpGauge le_top v

end TropicalGaugesQuasiconvex

section LpTopCounterexample

/-- On `ProjTorus (Fin 3)`, `lpGauge ⊤` is not strictly `△`-star-quasiconvex at `0`. -/
theorem not_isStrictTriangStarQuasiconvex_lpGauge_top_fin_three :
    ¬IsStrictTriangStarQuasiconvex 0 (lpGauge (ι := Fin 3) ⊤) := fun hstrict ↦ by
  set u : ProjTorus (Fin 3) := projTorusMk ![0, 1, 0]
  set w : ProjTorus (Fin 3) := projTorusMk ![0, 1, 1]
  have hu_coord : canonCoord u = ![0, 1, 0] :=
    canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  have hw_coord : canonCoord w = ![0, 1, 1] :=
    canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  have hu_seg : u ∈ geodesicSeg 0 w := by
    rw [mem_geodesicSeg_iff_canonCoord_le, sub_zero, sub_zero, hu_coord, hw_coord]
    intro i; fin_cases i <;> norm_num
  have huw : u ≠ w := fun h ↦ by
    have h2 := congrFun (congrArg canonCoord h) 2; simp [hu_coord, hw_coord] at h2
  have hlt := hstrict.lt_of_mem_geodesicSeg_of_ne hu_seg huw
  have hu_top : lpGauge ⊤ u = 1 := by
    rw [lpGauge_top_eq_sup', hu_coord]
    exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> norm_num)
      (Finset.le_sup' (f := (![0, 1, 0] : Fin 3 → ℝ)) (Finset.mem_univ 1))
  have hw_top : lpGauge ⊤ w = 1 := by
    rw [lpGauge_top_eq_sup', hw_coord]
    exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> norm_num)
      (Finset.le_sup' (f := (![0, 1, 1] : Fin 3 → ℝ)) (Finset.mem_univ 1))
  linarith

end LpTopCounterexample

/-! ### 3. Monotone and Continuous Extensions from the Orthant Boundary -/

section BoundaryExtensionHelpers

private noncomputable def coordZeroProj {ι : Type*} (i : ι) (x : orthantNonneg ι) :
    orthantBoundary ι :=
  ⟨by classical exact Function.update x.1 i 0, by
    classical
    refine mem_orthantBoundary_iff.mpr ⟨fun j ↦ ?_, i, Function.update_self i 0 x.1⟩
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact mem_orthantNonneg_iff.mp x.2 j⟩

private lemma coordZeroProj_le_of_le {ι : Type*} (i : ι) {x y : orthantNonneg ι} (hxy : x ≤ y) :
    coordZeroProj i x ≤ coordZeroProj i y := fun j ↦ by
  classical
  change Function.update x.1 i 0 j ≤ Function.update y.1 i 0 j
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact hxy j

private lemma continuous_coordZeroProj {ι : Type*} (i : ι) :
    Continuous (coordZeroProj (ι := ι) i) := by
  classical
  refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
  by_cases hj : j = i
  · subst hj; simpa [Function.update_self] using continuous_const
  · have hproj : Continuous fun a : orthantNonneg ι ↦ a.1 j :=
      (continuous_apply j).comp continuous_subtype_val
    simpa [Function.update_of_ne hj] using hproj

private lemma continuous_finset_prod_real {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {F : α → X → ℝ} (hF : ∀ i ∈ s, Continuous (F i)) : Continuous fun x ↦ ∏ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    have hEq : (fun x ↦ ∏ i ∈ insert a t, F i x) = fun x ↦ F a x * ∏ i ∈ t, F i x :=
      funext fun x ↦ Finset.prod_insert hat
    rw [hEq]; exact (hF a (Finset.mem_insert_self a t)).mul
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

private lemma finset_prod_le_prod_real {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    exact mul_le_mul hag
      (ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
        fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb)) ht0 (ha0.trans hag)

end BoundaryExtensionHelpers

section BoundaryExtensionFintype

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private noncomputable def boundaryExt (γ : orthantBoundary ι → ℝ) (x : orthantNonneg ι) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun i ↦ γ (coordZeroProj i x)) + ∏ i, x.1 i

private lemma boundaryExt_eq_on_boundary {γ : orthantBoundary ι → ℝ} (hγ : Monotone γ)
    (x : orthantBoundary ι) :
    boundaryExt γ ⟨x.1, orthantBoundary_subset_orthantNonneg ι x.2⟩ = γ x := by
  obtain ⟨hx0, i₀, hi₀⟩ := mem_orthantBoundary_iff.mp x.2
  set x' : orthantNonneg ι := ⟨x.1, orthantBoundary_subset_orthantNonneg ι x.2⟩
  have hprod : ∏ i, x'.1 i = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ γ (coordZeroProj i x')) = γ x := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hγ fun j ↦ ?_) ?_
    · classical
      change Function.update x.1 i 0 j ≤ x.1 j
      by_cases hj : j = i
      · subst hj; simpa using hx0 j
      · rw [Function.update_of_ne hj]
    · have hi₀_eq : coordZeroProj i₀ x' = x := Subtype.ext (funext fun j ↦ by
        classical
        change Function.update x.1 i₀ 0 j = x.1 j
        by_cases hj : j = i₀
        · subst hj; simp [hi₀]
        · rw [Function.update_of_ne hj])
      exact hi₀_eq ▸ Finset.le_sup' (f := fun i ↦ γ (coordZeroProj i x')) (Finset.mem_univ i₀)
  rw [boundaryExt, hsup, hprod, add_zero]

private lemma monotone_boundaryExt {γ : orthantBoundary ι → ℝ} (hγ : Monotone γ) :
    Monotone (boundaryExt γ) := fun x y hxy ↦
  add_le_add
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      (hγ (coordZeroProj_le_of_le i hxy)).trans
        (Finset.le_sup' (f := fun j ↦ γ (coordZeroProj j y)) (Finset.mem_univ i)))
    (finset_prod_le_prod_real Finset.univ (fun i _ ↦ mem_orthantNonneg_iff.mp x.2 i)
      fun i _ ↦ hxy i)

private lemma strictMono_boundaryExt {γ : orthantBoundary ι → ℝ} (hγ : StrictMono γ) :
    StrictMono (boundaryExt γ) := by
  intro x y hxy; obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp hxy
  have hx0 := mem_orthantNonneg_iff.mp x.2; have hy0 := mem_orthantNonneg_iff.mp y.2
  by_cases hy_ob : ∃ i, y.1 i = 0
  · obtain ⟨i₀, hi₀⟩ := hy_ob
    have hx_i₀ : x.1 i₀ = 0 := le_antisymm ((hle i₀).trans_eq hi₀) (hx0 i₀)
    let xb : orthantBoundary ι := ⟨x.1, mem_orthantBoundary_iff.mpr ⟨hx0, i₀, hx_i₀⟩⟩
    let yb : orthantBoundary ι := ⟨y.1, mem_orthantBoundary_iff.mpr ⟨hy0, i₀, hi₀⟩⟩
    have hx_eq : x = ⟨xb.1, orthantBoundary_subset_orthantNonneg ι xb.2⟩ := rfl
    have hy_eq : y = ⟨yb.1, orthantBoundary_subset_orthantNonneg ι yb.2⟩ := rfl
    rw [hx_eq, hy_eq, boundaryExt_eq_on_boundary hγ.monotone xb,
      boundaryExt_eq_on_boundary hγ.monotone yb]
    exact hγ (lt_of_le_of_ne hle fun h ↦
      hne (Subtype.ext (congrArg (Subtype.val : orthantBoundary ι → ι → ℝ) h)))
  · push Not at hy_ob
    have hy_pos : ∀ i, 0 < y.1 i := fun i ↦ (hy0 i).lt_of_ne' (hy_ob i)
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ γ (coordZeroProj i x)) ≤
        Finset.univ.sup' Finset.univ_nonempty fun i ↦ γ (coordZeroProj i y) :=
      Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
        (hγ.monotone (coordZeroProj_le_of_le i hle)).trans
          (Finset.le_sup' (f := fun j ↦ γ (coordZeroProj j y)) (Finset.mem_univ i))
    have hprod_lt : ∏ i, x.1 i < ∏ i, y.1 i := by
      by_cases hx_zero : ∃ i, x.1 i = 0
      · obtain ⟨i₀, hi₀⟩ := hx_zero
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀]; exact Finset.prod_pos fun i _ ↦ hy_pos i
      · push Not at hx_zero
        have hx_pos : ∀ i, 0 < x.1 i := fun i ↦ (hx0 i).lt_of_ne' (hx_zero i)
        obtain ⟨_, j₀, hj₀⟩ := exists_lt_of_lt_pi (lt_of_le_of_ne hle fun h ↦ hne (Subtype.ext h))
        classical
        rw [← Finset.mul_prod_erase Finset.univ x.1 (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ y.1 (Finset.mem_univ j₀)]
        have herase_pos : 0 < ∏ i ∈ Finset.univ.erase j₀, x.1 i :=
          Finset.prod_pos fun i _ ↦ hx_pos i
        have herase_le : ∏ i ∈ Finset.univ.erase j₀, x.1 i ≤
            ∏ i ∈ Finset.univ.erase j₀, y.1 i :=
          finset_prod_le_prod_real (Finset.univ.erase j₀) (fun i _ ↦ hx0 i) fun i _ ↦ hle i
        exact (mul_lt_mul_of_pos_right hj₀ herase_pos).trans_le
          (mul_le_mul_of_nonneg_left herase_le (hy0 j₀))
    exact add_lt_add_of_le_of_lt hsup_le hprod_lt

private lemma continuous_boundaryExt {γ : orthantBoundary ι → ℝ} (hcont : Continuous γ) :
    Continuous (boundaryExt γ) :=
  (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
    hcont.comp (continuous_coordZeroProj i)).add
    (continuous_finset_prod_real Finset.univ fun i _ ↦
      (continuous_apply i).comp continuous_subtype_val)

private noncomputable def ambientBoundaryExt (γ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  boundaryExt (fun y ↦ γ y.1) (supZeroOrthant x)

private lemma ambientBoundaryExt_eqOn {γ : (ι → ℝ) → ℝ}
    (hγ : MonotoneOn γ (orthantBoundary ι)) :
    Set.EqOn (ambientBoundaryExt γ) γ (orthantBoundary ι) := fun x hx ↦ by
  dsimp only [ambientBoundaryExt]
  rw [supZeroOrthant_eq_of_mem (orthantBoundary_subset_orthantNonneg ι hx)]
  exact boundaryExt_eq_on_boundary (fun a b hab ↦ hγ a.2 b.2 hab) ⟨x, hx⟩

end BoundaryExtensionFintype

section BoundaryExtension

variable {ι : Type*} [Finite ι] [Nonempty ι]

/-- Every monotone `γ : orthantBoundary ι → ℝ` extends to a monotone function on
`orthantNonneg ι` via `γ'(x) = max_i γ(update x i 0) + ∏ i, x i`. -/
theorem exists_monotone_extension_orthantBoundary {γ : orthantBoundary ι → ℝ} (hγ : Monotone γ) :
    ∃ γ' : orthantNonneg ι → ℝ, Monotone γ' ∧
      ∀ x : orthantBoundary ι, γ' ⟨x.1, orthantBoundary_subset_orthantNonneg ι x.2⟩ = γ x := by
  cases nonempty_fintype ι
  exact ⟨boundaryExt γ, monotone_boundaryExt hγ, boundaryExt_eq_on_boundary hγ⟩

/-- Every strictly monotone `γ : orthantBoundary ι → ℝ` extends to a strictly monotone function on
`orthantNonneg ι`. -/
theorem exists_strictMono_extension_orthantBoundary {γ : orthantBoundary ι → ℝ}
    (hγ : StrictMono γ) :
    ∃ γ' : orthantNonneg ι → ℝ, StrictMono γ' ∧
      ∀ x : orthantBoundary ι, γ' ⟨x.1, orthantBoundary_subset_orthantNonneg ι x.2⟩ = γ x := by
  cases nonempty_fintype ι
  exact ⟨boundaryExt γ, strictMono_boundaryExt hγ, boundaryExt_eq_on_boundary hγ.monotone⟩

/-- Every continuous monotone `γ : orthantBoundary ι → ℝ` extends to a continuous monotone
function on `orthantNonneg ι`. -/
theorem exists_continuous_monotone_extension_orthantBoundary {γ : orthantBoundary ι → ℝ}
    (hγ : Monotone γ) (hcont : Continuous γ) :
    ∃ γ' : orthantNonneg ι → ℝ, Monotone γ' ∧ Continuous γ' ∧
      ∀ x : orthantBoundary ι, γ' ⟨x.1, orthantBoundary_subset_orthantNonneg ι x.2⟩ = γ x := by
  cases nonempty_fintype ι
  exact ⟨boundaryExt γ, monotone_boundaryExt hγ, continuous_boundaryExt hcont,
    boundaryExt_eq_on_boundary hγ⟩

/-- Every continuous strictly monotone `γ : orthantBoundary ι → ℝ` extends to a continuous
strictly monotone function on `orthantNonneg ι`. -/
theorem exists_continuous_strictMono_extension_orthantBoundary {γ : orthantBoundary ι → ℝ}
    (hγ : StrictMono γ) (hcont : Continuous γ) :
    ∃ γ' : orthantNonneg ι → ℝ, StrictMono γ' ∧ Continuous γ' ∧
      ∀ x : orthantBoundary ι, γ' ⟨x.1, orthantBoundary_subset_orthantNonneg ι x.2⟩ = γ x := by
  cases nonempty_fintype ι
  exact ⟨boundaryExt γ, strictMono_boundaryExt hγ, continuous_boundaryExt hcont,
    boundaryExt_eq_on_boundary hγ.monotone⟩

/-- Ambient-space `Set.EqOn` version of `exists_monotone_extension_orthantBoundary`. -/
theorem exists_monotoneOn_extension_orthantBoundary {γ : (ι → ℝ) → ℝ}
    (hγ : MonotoneOn γ (orthantBoundary ι)) :
    ∃ γ' : (ι → ℝ) → ℝ, MonotoneOn γ' (orthantNonneg ι) ∧ Set.EqOn γ' γ (orthantBoundary ι) := by
  cases nonempty_fintype ι
  exact ⟨ambientBoundaryExt γ,
    fun _ _ _ _ hab ↦ monotone_boundaryExt (fun a b h ↦ hγ a.2 b.2 h) (supZeroOrthant_mono hab),
    ambientBoundaryExt_eqOn hγ⟩

/-- Ambient-space `Set.EqOn` version of `exists_strictMono_extension_orthantBoundary`. -/
theorem exists_strictMonoOn_extension_orthantBoundary {γ : (ι → ℝ) → ℝ}
    (hγ : StrictMonoOn γ (orthantBoundary ι)) :
    ∃ γ' : (ι → ℝ) → ℝ, StrictMonoOn γ' (orthantNonneg ι) ∧ Set.EqOn γ' γ (orthantBoundary ι) := by
  cases nonempty_fintype ι
  refine ⟨ambientBoundaryExt γ, fun a ha b hb hab ↦ ?_, ambientBoundaryExt_eqOn hγ.monotoneOn⟩
  dsimp only [ambientBoundaryExt]; rw [supZeroOrthant_eq_of_mem ha, supZeroOrthant_eq_of_mem hb]
  exact strictMono_boundaryExt (fun x y h ↦ hγ x.2 y.2 h) hab

/-- Ambient-space `Set.EqOn` version of `exists_continuous_monotone_extension_orthantBoundary`. -/
theorem exists_continuousOn_monotoneOn_extension_orthantBoundary {γ : (ι → ℝ) → ℝ}
    (hγ : MonotoneOn γ (orthantBoundary ι)) (hcont : ContinuousOn γ (orthantBoundary ι)) :
    ∃ γ' : (ι → ℝ) → ℝ, MonotoneOn γ' (orthantNonneg ι) ∧ ContinuousOn γ' (orthantNonneg ι) ∧
      Set.EqOn γ' γ (orthantBoundary ι) := by
  cases nonempty_fintype ι
  exact ⟨ambientBoundaryExt γ,
    fun _ _ _ _ hab ↦ monotone_boundaryExt (fun a b h ↦ hγ a.2 b.2 h) (supZeroOrthant_mono hab),
    ((continuous_boundaryExt hcont.domRestrict).comp continuous_supZeroOrthant).continuousOn,
    ambientBoundaryExt_eqOn hγ⟩

/-- Ambient-space `Set.EqOn` version of
`exists_continuous_strictMono_extension_orthantBoundary`. -/
theorem exists_continuousOn_strictMonoOn_extension_orthantBoundary {γ : (ι → ℝ) → ℝ}
    (hγ : StrictMonoOn γ (orthantBoundary ι)) (hcont : ContinuousOn γ (orthantBoundary ι)) :
    ∃ γ' : (ι → ℝ) → ℝ, StrictMonoOn γ' (orthantNonneg ι) ∧ ContinuousOn γ' (orthantNonneg ι) ∧
      Set.EqOn γ' γ (orthantBoundary ι) := by
  cases nonempty_fintype ι
  refine ⟨ambientBoundaryExt γ, fun a ha b hb hab ↦ ?_,
    ((continuous_boundaryExt hcont.domRestrict).comp continuous_supZeroOrthant).continuousOn,
    ambientBoundaryExt_eqOn hγ.monotoneOn⟩
  dsimp only [ambientBoundaryExt]; rw [supZeroOrthant_eq_of_mem ha, supZeroOrthant_eq_of_mem hb]
  exact strictMono_boundaryExt (fun x y h ↦ hγ x.2 y.2 h) hab

end BoundaryExtension

section OrthantBoundaryQuasiconvexIff

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Characterization of `IsTriangStarQuasiconvex` via monotonicity on `orthantBoundary ι`. -/
theorem isTriangStarQuasiconvex_iff_orthantBoundary {v : ProjTorus ι} {f : ProjTorus ι → ℝ} :
    IsTriangStarQuasiconvex v f ↔
      ∃ γ : (ι → ℝ) → ℝ, MonotoneOn γ (orthantBoundary ι) ∧ ∀ x, f x = canonLift γ (x - v) := by
  refine ⟨fun ⟨γ, hγ, hfγ⟩ ↦ ⟨γ, hγ.mono (orthantBoundary_subset_orthantNonneg ι), hfγ⟩, ?_⟩
  rintro ⟨γ, hγ, hfγ⟩; obtain ⟨γ', hγ', heq⟩ := exists_monotoneOn_extension_orthantBoundary hγ
  exact ⟨γ', hγ', fun x ↦ (hfγ x).trans (canonLift_eq_of_eqOn_orthantBoundary heq.symm (x - v))⟩

/-- Characterization of `IsStrictTriangStarQuasiconvex` via strict monotonicity on
`orthantBoundary ι`. -/
theorem isStrictTriangStarQuasiconvex_iff_orthantBoundary {v : ProjTorus ι}
    {f : ProjTorus ι → ℝ} :
    IsStrictTriangStarQuasiconvex v f ↔
      ∃ γ : (ι → ℝ) → ℝ, StrictMonoOn γ (orthantBoundary ι) ∧ ∀ x, f x = canonLift γ (x - v) := by
  refine ⟨fun ⟨γ, hγ, hfγ⟩ ↦ ⟨γ, hγ.mono (orthantBoundary_subset_orthantNonneg ι), hfγ⟩, ?_⟩
  rintro ⟨γ, hγ, hfγ⟩; obtain ⟨γ', hγ', heq⟩ := exists_strictMonoOn_extension_orthantBoundary hγ
  exact ⟨γ', hγ', fun x ↦ (hfγ x).trans (canonLift_eq_of_eqOn_orthantBoundary heq.symm (x - v))⟩

end OrthantBoundaryQuasiconvexIff

/-! ### 4. Sublevel-Set Characterizations and Sharpness Counterexamples -/

section SublevelCharacterization

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Geometric sublevel characterization of `△`-star-quasiconvexity (unconditional, without
continuity): `f` is `△`-star-quasiconvex with kernel `v` iff every nonempty sublevel set
`{x | f x ≤ α}` is `△`-star-convex with kernel `v`. -/
theorem isTriangStarQuasiconvex_iff_sublevel {v : ProjTorus ι} {f : ProjTorus ι → ℝ} :
    IsTriangStarQuasiconvex v f ↔
      ∀ α : ℝ, {x | f x ≤ α}.Nonempty → IsTriangStarConvex v {x | f x ≤ α} := by
  refine ⟨fun hf α hne ↦ isTriangStarConvex_iff.mpr ⟨hne, fun w hw u hu ↦
    Set.mem_ofPred_eq.mpr ((hf.le_of_mem_geodesicSeg hu).trans (Set.mem_ofPred_eq.mp hw))⟩,
    fun hsub ↦ ?_⟩
  rw [isTriangStarQuasiconvex_iff_orthantBoundary]
  refine ⟨fun x ↦ f (projTorusMk x + v), fun x hx y hy hxy ↦ ?_, fun u ↦ ?_⟩
  · set u : ProjTorus ι := projTorusMk x + v; set w : ProjTorus ι := projTorusMk y + v
    have hw_mem : w ∈ {z | f z ≤ f w} := Set.mem_ofPred_eq.mpr le_rfl
    have hu_seg : u ∈ geodesicSeg v w := by
      rw [mem_geodesicSeg_iff_canonCoord_le, add_sub_cancel_right, add_sub_cancel_right,
        canonCoord_projTorusMk_eq_self hx, canonCoord_projTorusMk_eq_self hy]; exact hxy
    exact Set.mem_ofPred_eq.mp ((isTriangStarConvex_iff.mp (hsub (f w) ⟨w, hw_mem⟩)).2
      hw_mem hu_seg)
  · rw [canonLift_def, projTorusMk_canonCoord, sub_add_cancel]

/-- Existential-kernel sublevel characterization of `△`-star-quasiconvexity. -/
theorem exists_isTriangStarQuasiconvex_iff_sublevel {f : ProjTorus ι → ℝ} :
    (∃ v, IsTriangStarQuasiconvex v f) ↔
      ∃ v, ∀ α : ℝ, {x | f x ≤ α}.Nonempty → IsTriangStarConvex v {x | f x ≤ α} :=
  exists_congr fun _ ↦ isTriangStarQuasiconvex_iff_sublevel

/-- Every nonempty sublevel set `{x | f x ≤ α}` of a continuous strictly `△`-star-quasiconvex
function with kernel `v` is strictly `△`-star-convex with kernel `v`. -/
theorem IsStrictTriangStarQuasiconvex.isStrictTriangStarConvex_sublevel {v : ProjTorus ι}
    {f : ProjTorus ι → ℝ} (hf : IsStrictTriangStarQuasiconvex v f) (hcont : Continuous f)
    {α : ℝ} (hne : {x | f x ≤ α}.Nonempty) :
    IsStrictTriangStarConvex v {x | f x ≤ α} := by
  refine isStrictTriangStarConvex_iff.mpr ⟨hne, fun w hw u ⟨hu_seg, huw⟩ ↦ ?_⟩
  have hlt : u ∈ {z | f z < α} := Set.mem_ofPred_eq.mpr
    ((hf.lt_of_mem_geodesicSeg_of_ne hu_seg huw).trans_le (Set.mem_ofPred_eq.mp hw))
  exact interior_maximal (fun z hz ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hz)))
    (isOpen_lt hcont continuous_const) hlt

/-- When `ι` has at least two elements, every sublevel set of a continuous strictly
`△`-star-quasiconvex function satisfies `interior {x | f x ≤ α} = {x | f x < α}`. -/
theorem IsStrictTriangStarQuasiconvex.interior_sublevel_eq [Nontrivial ι] {v : ProjTorus ι}
    {f : ProjTorus ι → ℝ} (hf : IsStrictTriangStarQuasiconvex v f) (hcont : Continuous f)
    {α : ℝ} : interior {x | f x ≤ α} = {x | f x < α} := by
  refine Set.Subset.antisymm (fun u hu_int ↦ Set.mem_ofPred_eq.mpr ?_)
    (interior_maximal (fun z hz ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hz)))
      (isOpen_lt hcont continuous_const))
  have hu_mem : u ∈ {x | f x ≤ α} := interior_subset hu_int
  refine (Set.mem_ofPred_eq.mp hu_mem).lt_of_ne fun hfu ↦ ?_
  obtain ⟨i₀, hi₀⟩ := exists_canonCoord_eq_zero (u - v); obtain ⟨j, hj⟩ := exists_ne i₀
  classical
  let seq : ℕ → ProjTorus ι := fun n ↦
    projTorusMk (canonCoord (u - v) + Pi.single j ((n : ℝ) + 1)⁻¹) + v
  have hseq_not : ∀ n : ℕ, seq n ∉ {x | f x ≤ α} := fun n hmem ↦ by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    set z : ι → ℝ := canonCoord (u - v) + Pi.single j ((n : ℝ) + 1)⁻¹
    have hz_ob : z ∈ orthantBoundary ι := mem_orthantBoundary_iff.mpr
      ⟨fun k ↦ by
        by_cases hk : k = j
        · subst hk; simp [z]; linarith [canonCoord_nonneg (u - v) k]
        · simp [z, hk, canonCoord_nonneg],
       i₀, by simp [z, hi₀, hj.symm]⟩
    have hseq_coord : canonCoord (seq n - v) = z := by
      simpa only [seq, add_sub_cancel_right] using canonCoord_projTorusMk_eq_self hz_ob
    have hu_seg : u ∈ geodesicSeg v (seq n) := by
      rw [mem_geodesicSeg_iff_canonCoord_le, hseq_coord]
      intro k; by_cases hk : k = j <;> simp [z, hk, hpos.le]
    have hu_ne : u ≠ seq n := fun heq ↦ by
      have hkj := congrFun (congrArg (fun p ↦ canonCoord (p - v)) heq) j
      rw [hseq_coord] at hkj; simp [z] at hkj; linarith
    linarith [hf.lt_of_mem_geodesicSeg_of_ne hu_seg hu_ne, Set.mem_ofPred_eq.mp hmem]
  have hlim_vec : Filter.Tendsto (fun n : ℕ ↦ canonCoord (u - v) + Pi.single j ((n : ℝ) + 1)⁻¹)
      Filter.atTop (nhds (canonCoord (u - v))) := tendsto_pi_nhds.mpr fun k ↦ by
    by_cases hk : k = j
    · subst hk; simpa using tendsto_const_nhds.add tendsto_inv_nat_add_one
    · simp [hk]
  have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds u) := by
    have hproj := ((continuous_projTorusMk.tendsto (canonCoord (u - v))).comp hlim_vec).add
      (tendsto_const_nhds (x := v))
    simpa only [seq, Function.comp_def, projTorusMk_canonCoord, sub_add_cancel] using hproj
  exact not_mem_interior_of_tendsto_compl hseq_not hseq_lim hu_int

/-- For any `y ≠ v`, a continuous strictly `△`-star-quasiconvex function `f` with kernel `v`
satisfies `interior {x | f x ≤ f y} = {x | f x < f y}`. -/
theorem IsStrictTriangStarQuasiconvex.interior_sublevel_eq_of_ne {v : ProjTorus ι}
    {f : ProjTorus ι → ℝ} (hf : IsStrictTriangStarQuasiconvex v f) (hcont : Continuous f)
    {y : ProjTorus ι} (hy : y ≠ v) : interior {x | f x ≤ f y} = {x | f x < f y} := by
  rcases subsingleton_or_nontrivial ι with hsub | hnt
  · exact False.elim (hy (Subsingleton.elim y v))
  · exact hf.interior_sublevel_eq hcont

/-- Repaired sublevel characterization of strict `△`-star-quasiconvexity for continuous functions:
`f` is strictly `△`-star-quasiconvex with kernel `v` iff every nonempty sublevel set is strictly
`△`-star-convex with kernel `v` and `interior {x | f x ≤ f y} = {x | f x < f y}` for `y ≠ v`. -/
theorem isStrictTriangStarQuasiconvex_iff_sublevel {v : ProjTorus ι} {f : ProjTorus ι → ℝ}
    (hcont : Continuous f) :
    IsStrictTriangStarQuasiconvex v f ↔
      (∀ α : ℝ, {x | f x ≤ α}.Nonempty → IsStrictTriangStarConvex v {x | f x ≤ α}) ∧
        ∀ y : ProjTorus ι, y ≠ v → interior {x | f x ≤ f y} = {x | f x < f y} := by
  refine ⟨fun hf ↦ ⟨fun _ hne ↦ hf.isStrictTriangStarConvex_sublevel hcont hne,
    fun _ hy ↦ hf.interior_sublevel_eq_of_ne hcont hy⟩, fun ⟨hsub, hint⟩ ↦ ?_⟩
  rw [isStrictTriangStarQuasiconvex_iff_orthantBoundary]
  refine ⟨fun x ↦ f (projTorusMk x + v), fun x hx y hy hxy ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp hxy
    set u : ProjTorus ι := projTorusMk x + v; set w : ProjTorus ι := projTorusMk y + v
    have hu_coord : canonCoord (u - v) = x := by
      simpa only [u, add_sub_cancel_right] using canonCoord_projTorusMk_eq_self hx
    have hw_coord : canonCoord (w - v) = y := by
      simpa only [w, add_sub_cancel_right] using canonCoord_projTorusMk_eq_self hy
    have hu_seg : u ∈ geodesicSeg v w := by
      rw [mem_geodesicSeg_iff_canonCoord_le, hu_coord, hw_coord]; exact hle
    have huw : u ≠ w := fun heq ↦
      hne (hu_coord.symm.trans ((congrArg (fun p ↦ canonCoord (p - v)) heq).trans hw_coord))
    have hwv : w ≠ v := fun heq ↦ by
      have hy0 : y = 0 := hw_coord.symm.trans (by simp [heq])
      have hx0 : x = 0 := funext fun i ↦
        le_antisymm ((hle i).trans_eq (congrFun hy0 i)) ((mem_orthantBoundary_iff.mp hx).1 i)
      exact hne (hx0.trans hy0.symm)
    have hw_mem : w ∈ {z | f z ≤ f w} := Set.mem_ofPred_eq.mpr le_rfl
    have hu_int : u ∈ interior {z | f z ≤ f w} :=
      (isStrictTriangStarConvex_iff.mp (hsub (f w) ⟨w, hw_mem⟩)).2 hw_mem ⟨hu_seg, huw⟩
    rw [hint w hwv] at hu_int; exact Set.mem_ofPred_eq.mp hu_int
  · rw [canonLift_def, projTorusMk_canonCoord, sub_add_cancel]

/-- Nontrivial-index form of `isStrictTriangStarQuasiconvex_iff_sublevel` with uniform sublevel
interior equality `∀ α, interior {x | f x ≤ α} = {x | f x < α}`. -/
theorem isStrictTriangStarQuasiconvex_iff_sublevel_of_nontrivial [Nontrivial ι]
    {v : ProjTorus ι} {f : ProjTorus ι → ℝ} (hcont : Continuous f) :
    IsStrictTriangStarQuasiconvex v f ↔
      (∀ α : ℝ, {x | f x ≤ α}.Nonempty → IsStrictTriangStarConvex v {x | f x ≤ α}) ∧
        ∀ α : ℝ, interior {x | f x ≤ α} = {x | f x < α} := by
  refine ⟨fun hf ↦ ⟨fun _ hne ↦ hf.isStrictTriangStarConvex_sublevel hcont hne,
    fun _ ↦ hf.interior_sublevel_eq hcont⟩, fun ⟨hsub, hint⟩ ↦ ?_⟩
  exact (isStrictTriangStarQuasiconvex_iff_sublevel hcont).mpr ⟨hsub, fun y _ ↦ hint (f y)⟩

/-- Existential-kernel sublevel characterization of strict `△`-star-quasiconvexity. -/
theorem exists_isStrictTriangStarQuasiconvex_iff_sublevel {f : ProjTorus ι → ℝ}
    (hcont : Continuous f) :
    (∃ v, IsStrictTriangStarQuasiconvex v f) ↔
      ∃ v, (∀ α : ℝ, {x | f x ≤ α}.Nonempty → IsStrictTriangStarConvex v {x | f x ≤ α}) ∧
        ∀ y : ProjTorus ι, y ≠ v → interior {x | f x ≤ f y} = {x | f x < f y} :=
  exists_congr fun _ ↦ isStrictTriangStarQuasiconvex_iff_sublevel hcont

/-- Nontrivial-index existential-kernel characterization of strict `△`-star-quasiconvexity. -/
theorem exists_isStrictTriangStarQuasiconvex_iff_sublevel_of_nontrivial [Nontrivial ι]
    {f : ProjTorus ι → ℝ} (hcont : Continuous f) :
    (∃ v, IsStrictTriangStarQuasiconvex v f) ↔
      (∃ v, ∀ α : ℝ, {x | f x ≤ α}.Nonempty → IsStrictTriangStarConvex v {x | f x ≤ α}) ∧
        ∀ α : ℝ, interior {x | f x ≤ α} = {x | f x < α} := by
  simp_rw [isStrictTriangStarQuasiconvex_iff_sublevel_of_nontrivial hcont, exists_and_right]

end SublevelCharacterization

section SublevelCounterexamples

private noncomputable def radialPlateau (t : ℝ) : ℝ :=
  if t ≤ 1 then t else if t ≤ 2 then 1 else t - 1

private lemma radialPlateau_eq_min_add_max (t : ℝ) :
    radialPlateau t = min t 1 + max (t - 2) 0 := by
  unfold radialPlateau; split_ifs <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

private lemma continuous_radialPlateau : Continuous radialPlateau := by
  rw [funext radialPlateau_eq_min_add_max]
  exact (continuous_id.min continuous_const).add
    ((continuous_id.sub continuous_const).max continuous_const)

private lemma isCompact_lpGauge_two_sublevel (R : ℝ) :
    IsCompact {u : ProjTorus (Fin 3) | lpGauge 2 u ≤ R} := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hclosed : IsClosed {u : ProjTorus (Fin 3) | lpGauge 2 u ≤ R} :=
    isClosed_le (continuous_lpGauge (p := 2)) continuous_const
  by_cases hR : R < 0
  · have hemp : {u : ProjTorus (Fin 3) | lpGauge 2 u ≤ R} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      linarith [lpGauge_nonneg 2 u]
    rw [hemp]; exact isCompact_empty
  · push Not at hR
    have hK : IsCompact (projTorusMk '' Metric.closedBall (0 : Fin 3 → ℝ) R) :=
      (isCompact_closedBall (0 : Fin 3 → ℝ) R).image continuous_projTorusMk
    refine hK.of_isClosed_subset hclosed fun u hu ↦ ⟨canonCoord u, ?_, projTorusMk_canonCoord u⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro i; rw [Real.norm_of_nonneg (canonCoord_nonneg u i)]
    have htop : canonCoord u i ≤ lpGauge ⊤ u := by
      rw [lpGauge_top_eq_sup']; exact Finset.le_sup' (canonCoord u) (Finset.mem_univ i)
    exact htop.trans ((lpGauge_antitone (by norm_num) le_top u).trans (Set.mem_ofPred_eq.mp hu))

private lemma isStrictTriangStarConvex_lpGauge_two_sublevel {R : ℝ} (hR : 0 < R) :
    IsStrictTriangStarConvex 0 {u : ProjTorus (Fin 3) | lpGauge 2 u ≤ R} := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine isStrictTriangStarConvex_iff.mpr
    ⟨⟨0, Set.mem_ofPred_eq.mpr (by simp [hR.le])⟩, fun w hw u ⟨hu_seg, huw⟩ ↦ ?_⟩
  have hle : canonCoord u ≤ canonCoord w := by
    simpa using mem_geodesicSeg_iff_canonCoord_le.mp hu_seg
  have hlt : u ∈ {z : ProjTorus (Fin 3) | lpGauge 2 z < R} := Set.mem_ofPred_eq.mpr
    ((lpGauge_lt_of_canonCoord_le_of_ne (by norm_num) (by simp) hle huw).trans_le
      (Set.mem_ofPred_eq.mp hw))
  exact interior_maximal (fun z hz ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hz)))
    (isOpen_lt (continuous_lpGauge (p := 2)) continuous_const) hlt

/-- Counterexample on `ProjTorus (Fin 3)` to the unguarded strict converse of the sublevel
characterization: `u ↦ radialPlateau (lpGauge 2 u)` is continuous, nonnegative, and coercive,
with every sublevel set compact and every nonempty sublevel set strictly `△`-star-convex at `0`,
yet equals `1` on `{u | 1 ≤ lpGauge 2 u ∧ lpGauge 2 u ≤ 2}` and is not strictly
`△`-star-quasiconvex for any kernel. -/
theorem exists_continuous_strictTriangStarConvex_sublevel_not_strictQuasiconvex :
    ∃ f : ProjTorus (Fin 3) → ℝ,
      f 0 = 0 ∧ (∀ u, 0 ≤ f u) ∧ Continuous f ∧
      Filter.Tendsto f (Bornology.cobounded (ProjTorus (Fin 3))) Filter.atTop ∧
      (∀ α : ℝ, IsCompact {x | f x ≤ α}) ∧
      (∀ α : ℝ, {x | f x ≤ α}.Nonempty → IsStrictTriangStarConvex 0 {x | f x ≤ α}) ∧
      (∀ u, 1 ≤ lpGauge 2 u → lpGauge 2 u ≤ 2 → f u = 1) ∧
      ¬∃ v, IsStrictTriangStarQuasiconvex v f := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  set f : ProjTorus (Fin 3) → ℝ := fun u ↦ radialPlateau (lpGauge 2 u)
  have hf_cont : Continuous f := continuous_radialPlateau.comp (continuous_lpGauge (p := 2))
  have hf0 : f 0 = 0 := by simp [f, radialPlateau]
  have hf_nonneg : ∀ u, 0 ≤ f u := fun u ↦ by
    dsimp [f]; rw [radialPlateau_eq_min_add_max]
    exact add_nonneg (le_min (lpGauge_nonneg 2 u) zero_le_one) (le_max_right _ 0)
  have hsub_eq : ∀ α : ℝ, 0 ≤ α → {x : ProjTorus (Fin 3) | f x ≤ α} =
      {x | lpGauge 2 x ≤ if α < 1 then α else α + 1} := fun α hα ↦ by
    ext u; have ht : 0 ≤ lpGauge 2 u := lpGauge_nonneg 2 u
    simp only [f, Set.mem_ofPred_eq, radialPlateau]
    split_ifs <;> constructor <;> intro h <;> linarith
  have hcomp : ∀ α : ℝ, IsCompact {x : ProjTorus (Fin 3) | f x ≤ α} := fun α ↦ by
    by_cases hα : α < 0
    · have hemp : {x : ProjTorus (Fin 3) | f x ≤ α} = ∅ := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        linarith [hf_nonneg u]
      rw [hemp]; exact isCompact_empty
    · push Not at hα; rw [hsub_eq α hα]; exact isCompact_lpGauge_two_sublevel _
  have hcoercive : Filter.Tendsto f (Bornology.cobounded (ProjTorus (Fin 3))) Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b ↦
      Filter.mem_of_superset (Bornology.isBounded_def.mp (hcomp b).isBounded) fun u hu ↦
        le_of_lt (not_le.mp fun hle ↦ hu (Set.mem_ofPred_eq.mpr hle))
  have hstar : ∀ α : ℝ, {x : ProjTorus (Fin 3) | f x ≤ α}.Nonempty →
      IsStrictTriangStarConvex 0 {x | f x ≤ α} := fun α ⟨u₀, hu₀⟩ ↦ by
    have hα : 0 ≤ α := (hf_nonneg u₀).trans (Set.mem_ofPred_eq.mp hu₀)
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hzero : {x : ProjTorus (Fin 3) | f x ≤ 0} = {0} := by
        ext y; rw [hsub_eq 0 le_rfl]
        simp only [Set.mem_ofPred_eq, zero_lt_one, ↓reduceIte, Set.mem_singleton_iff]
        exact ⟨fun h ↦ (lpGauge_eq_zero_iff (p := 2) (by norm_num)).mp
          (le_antisymm h (lpGauge_nonneg 2 y)), fun h ↦ by simp [h]⟩
      rw [hzero]; exact isStrictTriangStarConvex_singleton 0
    · rw [hsub_eq α hα]; refine isStrictTriangStarConvex_lpGauge_two_sublevel ?_
      split_ifs <;> linarith
  have hplat : ∀ u, 1 ≤ lpGauge 2 u → lpGauge 2 u ≤ 2 → f u = 1 := fun u h1 h2 ↦ by
    dsimp [f, radialPlateau]; split_ifs <;> linarith
  have hnot_qconv : ¬∃ v, IsStrictTriangStarQuasiconvex v f := by
    rintro ⟨v, hv⟩; set p : ProjTorus (Fin 3) := projTorusMk ![0, 3 / 2, 0]
    have hp_coord : canonCoord p = ![0, 3 / 2, 0] :=
      canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
    have hp_l2 : lpGauge 2 p = 3 / 2 := by
      rw [lpGauge_of_lt_top (by norm_num) (by simp), hp_coord, Fin.sum_univ_three]; norm_num
    have hp_f : f p = 1 := hplat p (by linarith) (by linarith)
    have hp_int : p ∈ interior {x | f x ≤ 1} := by
      refine interior_maximal (fun z hz ↦ Set.mem_ofPred_eq.mpr ?_)
        (isOpen_lt (continuous_lpGauge (p := 2)) continuous_const)
        (Set.mem_ofPred_eq.mpr (by linarith : lpGauge 2 p < 2))
      have hz' : lpGauge 2 z < 2 := Set.mem_ofPred_eq.mp hz
      dsimp [f, radialPlateau]; split_ifs <;> linarith
    rw [hv.interior_sublevel_eq hf_cont] at hp_int; linarith [Set.mem_ofPred_eq.mp hp_int]
  exact ⟨f, hf0, hf_nonneg, hf_cont, hcoercive, hcomp, hstar, hplat, hnot_qconv⟩

/-- Sharpness of continuity in the forward strict sublevel theorem: on `ProjTorus (Fin 3)` there
exists a discontinuous strictly `△`-star-quasiconvex function with kernel `0` and a nonempty
sublevel set `{x | f x ≤ 2}` that is not strictly `△`-star-convex for any kernel. -/
theorem exists_strictTriangStarQuasiconvex_not_strictTriangStarConvex_sublevel :
    ∃ f : ProjTorus (Fin 3) → ℝ,
      IsStrictTriangStarQuasiconvex 0 f ∧ ¬Continuous f ∧
      ∃ α : ℝ, {x | f x ≤ α}.Nonempty ∧ ∀ v, ¬IsStrictTriangStarConvex v {x | f x ≤ α} := by
  set g : ℝ → ℝ := fun t ↦ if t ≤ 1 then t else t + 2
  have hg_strict : StrictMono g := fun a b hab ↦ by dsimp [g]; split_ifs <;> linarith
  set γ : (Fin 3 → ℝ) → ℝ := fun x ↦ x 0 + g (x 1) + x 2
  have hγ_strict : StrictMonoOn γ (orthantNonneg (Fin 3)) := fun x _ y _ hxy ↦ by
    obtain ⟨hle, i, hi⟩ := exists_lt_of_lt_pi hxy
    have h0 : x 0 ≤ y 0 := hle 0; have h1 : g (x 1) ≤ g (y 1) := hg_strict.monotone (hle 1)
    have h2 : x 2 ≤ y 2 := hle 2
    fin_cases i
    · dsimp at hi; dsimp [γ]; linarith
    · dsimp at hi; have h1' : g (x 1) < g (y 1) := hg_strict hi; dsimp [γ]; linarith
    · dsimp at hi; dsimp [γ]; linarith
  set f : ProjTorus (Fin 3) → ℝ := canonLift γ
  have hf_strict : IsStrictTriangStarQuasiconvex 0 f := ⟨γ, hγ_strict, fun x ↦ by simp [f]⟩
  set a : ProjTorus (Fin 3) := projTorusMk ![1, 1, 0]
  set b : ProjTorus (Fin 3) := projTorusMk ![0, 1, 1]
  set u : ProjTorus (Fin 3) := projTorusMk ![0, 1, 0]
  have ha_coord : canonCoord a = ![1, 1, 0] :=
    canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 2) rfl
  have hb_coord : canonCoord b = ![0, 1, 1] :=
    canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  have hu_coord : canonCoord u = ![0, 1, 0] :=
    canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  have ha_mem : a ∈ {x | f x ≤ 2} := Set.mem_ofPred_eq.mpr (by
    rw [show f a = γ (canonCoord a) from rfl, ha_coord]; dsimp [γ, g]; norm_num)
  have hb_mem : b ∈ {x | f x ≤ 2} := Set.mem_ofPred_eq.mpr (by
    rw [show f b = γ (canonCoord b) from rfl, hb_coord]; dsimp [γ, g]; norm_num)
  have hab_ne : a ≠ b := fun h ↦ by
    have h0 := congrFun (congrArg canonCoord h) 0; simp [ha_coord, hb_coord] at h0
  have hu_not_int : u ∉ interior {x | f x ≤ 2} := by
    let seq : ℕ → ProjTorus (Fin 3) := fun n ↦ projTorusMk ![0, 1 + ((n : ℝ) + 1)⁻¹, 0]
    have hseq_not : ∀ n : ℕ, seq n ∉ {x | f x ≤ 2} := fun n hmem ↦ by
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hcoord : canonCoord (seq n) = ![0, 1 + ((n : ℝ) + 1)⁻¹, 0] :=
        canonCoord_fin3 (fun i ↦ by fin_cases i <;> dsimp <;> linarith) (i₀ := 0) rfl
      have hnot_le : ¬1 + ((n : ℝ) + 1)⁻¹ ≤ 1 := by linarith
      have hg_val : g (1 + ((n : ℝ) + 1)⁻¹) = 3 + ((n : ℝ) + 1)⁻¹ := by
        simp only [g, hnot_le, ↓reduceIte]; ring
      have hmem' : f (seq n) ≤ 2 := Set.mem_ofPred_eq.mp hmem
      rw [show f (seq n) = γ (canonCoord (seq n)) from rfl, hcoord] at hmem'
      dsimp [γ] at hmem'; rw [hg_val] at hmem'; linarith
    have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds u) := by
      refine (continuous_projTorusMk.tendsto ![0, 1, 0]).comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
      fin_cases i
      · exact tendsto_const_nhds
      · simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_nat_add_one
      · exact tendsto_const_nhds
    exact not_mem_interior_of_tendsto_compl hseq_not hseq_lim
  have hnot_star : ∀ v, ¬IsStrictTriangStarConvex v {x | f x ≤ 2} := fun v hv ↦ by
    have hne_sing : ({x : ProjTorus (Fin 3) | f x ≤ 2} : Set (ProjTorus (Fin 3))) ≠ {v} :=
      fun hEq ↦ by
        have ha' : a ∈ ({v} : Set (ProjTorus (Fin 3))) := hEq ▸ ha_mem
        have hb' : b ∈ ({v} : Set (ProjTorus (Fin 3))) := hEq ▸ hb_mem
        exact hab_ne ((Set.mem_singleton_iff.mp ha').trans (Set.mem_singleton_iff.mp hb').symm)
    have hmin_strict : IsStrictMinTropConvex {x | f x ≤ 2} :=
      ((isStrictTriangStarConvex_iff_isStrictMinTropConvex_and_mem_interior
        hv.isTriangStarConvex hne_sing).mp hv).1
    have hu_seg : u ∈ openMinTropSeg a b := by
      rw [openMinTropSeg_def, Set.mem_sdiff]
      refine ⟨mem_minTropSeg_projTorusMk_iff.mpr ⟨0, 0,
        congrArg projTorusMk (funext fun i ↦ by fin_cases i <;> norm_num)⟩, ?_⟩
      rintro (hua | hub)
      · have h0 := congrFun (congrArg canonCoord (Set.mem_singleton_iff.mp hua)) 0
        simp [hu_coord, ha_coord] at h0
      · have h2 := congrFun (congrArg canonCoord (Set.mem_singleton_iff.mp hub)) 2
        simp [hu_coord, hb_coord] at h2
    exact hu_not_int
      ((isStrictMinTropConvex_iff_openMinTropSeg_subset_interior.mp hmin_strict).2
        ha_mem hb_mem hab_ne hu_seg)
  have hnot_cont : ¬Continuous f := fun hcont ↦
    hnot_star 0 (hf_strict.isStrictTriangStarConvex_sublevel hcont ⟨a, ha_mem⟩)
  exact ⟨f, hf_strict, hnot_cont, 2, ⟨a, ha_mem⟩, hnot_star⟩

end SublevelCounterexamples

/-! ### 5. Euclidean Convexity and Strict Convexity of Canonical Lifts -/

private lemma combo_sub_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {a b : ℝ} (hab : a + b = 1)
    (x y v : E) : (a • x + b • y) - v = a • (x - v) + b • (y - v) := by
  calc
    (a • x + b • y) - v = (a • x + b • y) - (a + b) • v := by rw [hab, one_smul]
    _ = a • (x - v) + b • (y - v) := by rw [add_smul, smul_sub, smul_sub]; abel

section ConvexityOfCanonLift

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- If `γ : (ι → ℝ) → ℝ` is monotone and convex on `orthantNonneg ι`, then `canonLift γ` is convex
on `ProjTorus ι`. -/
theorem convexOn_canonLift {γ : (ι → ℝ) → ℝ} (hmono : MonotoneOn γ (orthantNonneg ι))
    (hconv : ConvexOn ℝ (orthantNonneg ι) γ) : ConvexOn ℝ Set.univ (canonLift γ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [canonLift_def, canonLift_def, canonLift_def]
  have hcomb_mem : a • canonCoord x + b • canonCoord y ∈ orthantNonneg ι :=
    hconv.1 (canonCoord_mem_orthantNonneg x) (canonCoord_mem_orthantNonneg y) ha hb hab
  exact (hmono (canonCoord_mem_orthantNonneg _) hcomb_mem (canonCoord_combo_le ha hb)).trans
    (hconv.2 (canonCoord_mem_orthantNonneg x) (canonCoord_mem_orthantNonneg y) ha hb hab)

/-- If `γ : (ι → ℝ) → ℝ` is monotone and strictly convex on `orthantNonneg ι`, then `canonLift γ`
is strictly convex on `ProjTorus ι`. -/
theorem strictConvexOn_canonLift {γ : (ι → ℝ) → ℝ} (hmono : MonotoneOn γ (orthantNonneg ι))
    (hconv : StrictConvexOn ℝ (orthantNonneg ι) γ) : StrictConvexOn ℝ Set.univ (canonLift γ) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  rw [canonLift_def, canonLift_def, canonLift_def]
  have hcomb_mem : a • canonCoord x + b • canonCoord y ∈ orthantNonneg ι :=
    hconv.1 (canonCoord_mem_orthantNonneg x) (canonCoord_mem_orthantNonneg y) ha.le hb.le hab
  have hle := hmono (canonCoord_mem_orthantNonneg _) hcomb_mem (canonCoord_combo_le ha.le hb.le)
  exact hle.trans_lt (hconv.2 (canonCoord_mem_orthantNonneg x) (canonCoord_mem_orthantNonneg y)
    (canonCoord_injective.ne hxy) ha hb hab)

/-- Translated-kernel corollary: if `γ` is monotone and convex on `orthantNonneg ι`, then
`x ↦ canonLift γ (x - v)` is convex on `ProjTorus ι`. -/
theorem convexOn_canonLift_sub {γ : (ι → ℝ) → ℝ} (hmono : MonotoneOn γ (orthantNonneg ι))
    (hconv : ConvexOn ℝ (orthantNonneg ι) γ) (v : ProjTorus ι) :
    ConvexOn ℝ Set.univ (fun x ↦ canonLift γ (x - v)) := by
  have h := convexOn_canonLift hmono hconv
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only; rw [combo_sub_eq hab x y v]
  exact h.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Translated-kernel corollary: if `γ` is monotone and strictly convex on `orthantNonneg ι`, then
`x ↦ canonLift γ (x - v)` is strictly convex on `ProjTorus ι`. -/
theorem strictConvexOn_canonLift_sub {γ : (ι → ℝ) → ℝ} (hmono : MonotoneOn γ (orthantNonneg ι))
    (hconv : StrictConvexOn ℝ (orthantNonneg ι) γ) (v : ProjTorus ι) :
    StrictConvexOn ℝ Set.univ (fun x ↦ canonLift γ (x - v)) := by
  have h := strictConvexOn_canonLift hmono hconv
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  dsimp only; rw [combo_sub_eq hab x y v]
  exact h.2 (Set.mem_univ _) (Set.mem_univ _) (sub_left_inj.not.mpr hxy) ha hb hab

/-- Any function `γ : (ι → ℝ) → ℝ` that is monotone, convex, nonnegative, and positively
homogeneous on `orthantNonneg ι` induces a convex gauge `canonLift γ` on `ProjTorus ι`. -/
theorem isGauge_canonLift {γ : (ι → ℝ) → ℝ} (hmono : MonotoneOn γ (orthantNonneg ι))
    (hconv : ConvexOn ℝ (orthantNonneg ι) γ)
    (hnonneg : ∀ ⦃x⦄, x ∈ orthantNonneg ι → 0 ≤ γ x)
    (hhom : ∀ ⦃x⦄, x ∈ orthantNonneg ι → ∀ {t : ℝ}, 0 ≤ t → γ (t • x) = t * γ x) :
    Convex.IsGauge (canonLift γ) := by
  refine Convex.isGauge_iff.mpr ⟨convexOn_canonLift hmono hconv,
    fun u ↦ hnonneg (canonCoord_mem_orthantNonneg u),
    Convex.isPositivelyHomogeneous_iff.mpr fun u t ht ↦ ?_⟩
  rw [canonLift_def, canonCoord_smul t ht u, hhom (canonCoord_mem_orthantNonneg u) ht,
    ← canonLift_def γ u]

end ConvexityOfCanonLift

end Papers.arxiv_2307_04465
