module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Autenrieb, Anuradha M. Annaswamy,
   "Safe and Stable Adaptive Control for a Class of Dynamic Systems", arXiv:2309.05533 (v1),
   https://arxiv.org/abs/2309.05533v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.GlobalRay
public import PaperLib.Analysis.ODE.LyapunovComparison
public import PaperLib.Analysis.ODE.NagumoViability
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Preliminaries: Safe Sets, Nagumo's Theorem, and Zeroing Control Barrier Functions

This module formalizes Section II.A (`Basics_Safe_Systems.tex`) of
Johannes Autenrieb and Anuradha M. Annaswamy, *Safe and Stable Adaptive Control for a Class of
Dynamic Systems* (`arXiv:2309.05533v1`), under standard Lean axioms:

1. **Zero-superlevel safe sets**: `zeroSuperlevelSet`, `safeSetBoundary`, and `safeSetInterior`,
   set-theoretic partition properties, topological interior and frontier identifications under
   nonvanishing Fréchet derivatives on `{h = 0}`, and `literal_safe_set_eqs_false` documenting
   the swapped symbols in Eqs. `(2)`–`(3)` of the source.
2. **Positive and weak positive invariance**: `IsAutonomousODESol`, `IsPositivelyInvariant`, and
   `IsWeaklyPositivelyInvariant`, and their equivalence for globally Lipschitz autonomous vector
   fields on complete normed spaces.
3. **Point-to-set distance and Bouligand tangent cones**: `pointSetDist` and
   `bouligandTangentCone`, sequential and right-filter characterizations, empty tangent cones
   outside closed sets, interior triviality, boundary reduction, and convex tangent-cone laws.
4. **Nagumo's viability theorem and global blowup sharpness**: `nagumo_necessity`,
   `nagumo_sufficiency`, `nagumo_iff_lipschitz`, `nagumo_weak_iff_lipschitz`, and the finite-time
   blowup counterexample `nagumo_global_blowup_counterexample` for $\dot{x} = x^2$ on $[1, \infty)$.
5. **Extended class $\mathcal{K}$ / $\mathcal{K}_\infty$ functions, ZBFs, and ZCBFs**:
   `IsExtendedClassKOn`, `IsExtendedClassK`, `IsExtendedClassKInf`, Lie derivatives (`lieDeriv`,
   `lieDerivControl`), Zeroing Barrier Functions (`IsZeroingBarrierFunction`,
   `IsConvexZeroingBarrierFunction`) with Nagumo and comparison invariance theorems, Zeroing
   Control Barrier Functions (`IsZeroingControlBarrierFunction`) with un-totalized affine-supremum
   equivalences (`sup_affine_ge_iff_exists`) and closed-loop ZBF synthesis, and a planar obstacle
   avoidance witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `zeroSuperlevelSet`, `safeSetBoundary`, `safeSetInterior`, `interior_zeroSuperlevelSet_eq`,
  `frontier_zeroSuperlevelSet_inter`, `frontier_zeroSuperlevelSet_univ`,
  `literal_safe_set_eqs_false`.
- `IsAutonomousODESol`, `IsPositivelyInvariant`, `IsWeaklyPositivelyInvariant`,
  `isPositivelyInvariant_iff_isWeaklyPositivelyInvariant`.
- `pointSetDist`, `bouligandTangentCone`, `tangentConeAt_eq_empty_of_isClosed_notMem`,
  `tangentConeAt_interior_eq_univ`, `convex_tangentConeAt`,
  `mem_tangentConeAt_iff_tendsto_infDist_of_convex`.
- `nagumo_necessity`, `nagumo_sufficiency`, `nagumo_iff_lipschitz`,
  `nagumo_global_blowup_counterexample`.
- `IsExtendedClassKOn`, `IsExtendedClassK`, `IsExtendedClassKInf`, `linear_isExtendedClassKInf`,
  `lieDeriv`, `lieDerivControl`, `IsZeroingBarrierFunction`, `IsConvexZeroingBarrierFunction`,
  `isPositivelyInvariant_of_zbf_regular`, `isPositivelyInvariant_of_convex_zbf`,
  `forward_invariant_of_linear_zbf`, `forward_invariant_of_lipschitz_zbf`,
  `sup_affine_ge_iff_exists`, `IsZeroingControlBarrierFunction`,
  `isZeroingBarrierFunction_closedLoop_of_zcbf`.
- `planarObstacleBarrier`, `planarObstacle_sets`, `planarObstacle_zbf_and_invariant`,
  `planarObstacle_zcbf`.

## Source correspondence

- `Basics_Safe_Systems.tex`:
  - Eq. `(1)`: `IsAutonomousODESol`.
  - Eqs. `(2)`–`(4)`: `zeroSuperlevelSet`,
    `safeSetBoundary`, `safeSetInterior`, `interior_zeroSuperlevelSet_eq`,
    `frontier_zeroSuperlevelSet_inter`, `frontier_zeroSuperlevelSet_univ`,
    `literal_safe_set_eqs_false`.
  - Definitions 1–2: `IsPositivelyInvariant`, `IsWeaklyPositivelyInvariant`.
  - Definition 3: `pointSetDist`.
  - Definition 4: `bouligandTangentCone`,
    `tangentConeAt_eq_empty_of_isClosed_notMem`, `tangentConeAt_interior_eq_univ`,
    `convex_tangentConeAt`, `mem_tangentConeAt_iff_tendsto_infDist_of_convex`.
  - Theorem 1: `nagumo_necessity`,
    `nagumo_sufficiency`, `nagumo_iff_lipschitz`, `nagumo_global_blowup_counterexample`.
  - Definition 5: `IsExtendedClassKOn`, `IsExtendedClassK`, `IsExtendedClassKInf`.
  - Definition 6: `IsZeroingBarrierFunction`,
    `IsConvexZeroingBarrierFunction`, `isPositivelyInvariant_of_zbf_regular`,
    `isPositivelyInvariant_of_convex_zbf`, `forward_invariant_of_linear_zbf`,
    `forward_invariant_of_lipschitz_zbf`.
  - Eqs. `(9)`–`(11)` and Definition 7:
    `lieDeriv`, `lieDerivControl`, `sup_affine_ge_iff_exists`,
    `IsZeroingControlBarrierFunction`, `isZeroingBarrierFunction_closedLoop_of_zcbf`.

## Formalization Notes

1. **Swapped safe-set and boundary symbols in Eqs. `(2)`–`(3)` of `Basics_Safe_Systems.tex`
   (`arXiv:2309.05533v1`)**: Immediately after defining $S$ in prose as the zero-superlevel set
   of $h$, the display equations write $S \triangleq \{x(t) \in \chi \mid h(x(t)) = 0\}$ and
   $\partial S \triangleq \{x(t) \in \chi \mid h(x(t)) \geq 0\}$ (with duplicated label
   `\label{Safe_set_1}`), whereas the remainder of the paper (Definitions 6–7 and Section V) uses
   $S = \{x \in \chi \mid h(x) \geq 0\}$ and $\partial S = \{x \in \chi \mid h(x) = 0\}$. This is
   recorded in `literal_safe_set_eqs_false`.
2. **Global existence hypothesis in Theorem 1 (`arXiv:2309.05533v1`)**: Theorem 1 states that a
   closed set $S \subset \mathbb{R}^n$ is weakly positively invariant for $\dot{x} = f(x)$ on
   $[0, \infty)$ if and only if $f(x) \in T_S(x)$ for all $x \in S$, without stating regularity or
   sublinear growth assumptions on $f$. Without a growth or Lipschitz condition, solutions
   satisfying $f(x) \in T_S(x)$ on $S$ can blow up in finite time rather than existing on
   $[0, \infty)$, as shown in `nagumo_global_blowup_counterexample` for $\dot{x} = x^2$ on
   $S = [1, \infty)$.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2309_05533

/-! ### 1. Zero-Superlevel Safe Sets -/

section SafeSets

/-- The zero-superlevel safe set `{x ∈ χ | 0 ≤ h x}` of `h : E → ℝ` on `χ`. -/
def zeroSuperlevelSet {E : Type*} (χ : Set E) (h : E → ℝ) : Set E := {x ∈ χ | 0 ≤ h x}

/-- The zero-level boundary set `{x ∈ χ | h x = 0}` of `h : E → ℝ` on `χ`. -/
def safeSetBoundary {E : Type*} (χ : Set E) (h : E → ℝ) : Set E := {x ∈ χ | h x = 0}

/-- The strict zero-superlevel interior set `{x ∈ χ | 0 < h x}` of `h : E → ℝ` on `χ`. -/
def safeSetInterior {E : Type*} (χ : Set E) (h : E → ℝ) : Set E := {x ∈ χ | 0 < h x}

/-- Definitional equality for `zeroSuperlevelSet`. -/
theorem zeroSuperlevelSet_def {E : Type*} (χ : Set E) (h : E → ℝ) :
    zeroSuperlevelSet χ h = {x ∈ χ | 0 ≤ h x} := rfl

/-- Definitional equality for `safeSetBoundary`. -/
theorem safeSetBoundary_def {E : Type*} (χ : Set E) (h : E → ℝ) :
    safeSetBoundary χ h = {x ∈ χ | h x = 0} := rfl

/-- Definitional equality for `safeSetInterior`. -/
theorem safeSetInterior_def {E : Type*} (χ : Set E) (h : E → ℝ) :
    safeSetInterior χ h = {x ∈ χ | 0 < h x} := rfl

/-- Membership characterization for `zeroSuperlevelSet`. -/
@[simp, grind =]
theorem mem_zeroSuperlevelSet_iff {E : Type*} {χ : Set E} {h : E → ℝ} {x : E} :
    x ∈ zeroSuperlevelSet χ h ↔ x ∈ χ ∧ 0 ≤ h x := Iff.rfl

/-- Membership characterization for `safeSetBoundary`. -/
@[simp, grind =]
theorem mem_safeSetBoundary_iff {E : Type*} {χ : Set E} {h : E → ℝ} {x : E} :
    x ∈ safeSetBoundary χ h ↔ x ∈ χ ∧ h x = 0 := Iff.rfl

/-- Membership characterization for `safeSetInterior`. -/
@[simp, grind =]
theorem mem_safeSetInterior_iff {E : Type*} {χ : Set E} {h : E → ℝ} {x : E} :
    x ∈ safeSetInterior χ h ↔ x ∈ χ ∧ 0 < h x := Iff.rfl

/-- `safeSetInterior χ h` is a subset of `zeroSuperlevelSet χ h`. -/
theorem safeSetInterior_subset_zeroSuperlevelSet {E : Type*} (χ : Set E) (h : E → ℝ) :
    safeSetInterior χ h ⊆ zeroSuperlevelSet χ h := fun _ hx ↦ ⟨hx.1, hx.2.le⟩

/-- `safeSetBoundary χ h` is a subset of `zeroSuperlevelSet χ h`. -/
theorem safeSetBoundary_subset_zeroSuperlevelSet {E : Type*} (χ : Set E) (h : E → ℝ) :
    safeSetBoundary χ h ⊆ zeroSuperlevelSet χ h := fun _ hx ↦ ⟨hx.1, hx.2.ge⟩

/-- `zeroSuperlevelSet χ h` partitions into `safeSetInterior χ h` and `safeSetBoundary χ h`. -/
theorem safeSetInterior_union_safeSetBoundary {E : Type*} (χ : Set E) (h : E → ℝ) :
    safeSetInterior χ h ∪ safeSetBoundary χ h = zeroSuperlevelSet χ h := by
  ext x
  simp only [mem_union, mem_safeSetInterior_iff, mem_safeSetBoundary_iff, mem_zeroSuperlevelSet_iff]
  exact ⟨fun hx ↦ hx.elim (fun h1 ↦ ⟨h1.1, h1.2.le⟩) (fun h2 ↦ ⟨h2.1, h2.2.ge⟩),
    fun ⟨hx, hnn⟩ ↦ (lt_or_eq_of_le hnn).elim (fun hp ↦ Or.inl ⟨hx, hp⟩)
      (fun he ↦ Or.inr ⟨hx, he.symm⟩)⟩

/-- `safeSetInterior χ h` and `safeSetBoundary χ h` are disjoint. -/
theorem disjoint_safeSetInterior_safeSetBoundary {E : Type*} (χ : Set E) (h : E → ℝ) :
    Disjoint (safeSetInterior χ h) (safeSetBoundary χ h) :=
  Set.disjoint_left.mpr fun _ hi hb ↦ by linarith [hi.2, hb.2]

/-- Removing `safeSetInterior χ h` from `zeroSuperlevelSet χ h` yields `safeSetBoundary χ h`. -/
theorem zeroSuperlevelSet_diff_safeSetInterior {E : Type*} (χ : Set E) (h : E → ℝ) :
    zeroSuperlevelSet χ h \ safeSetInterior χ h = safeSetBoundary χ h := by
  ext x
  simp only [Set.mem_sdiff, mem_zeroSuperlevelSet_iff, mem_safeSetInterior_iff,
    mem_safeSetBoundary_iff]
  exact ⟨fun ⟨⟨hx, hge⟩, hnot⟩ ↦ ⟨hx, le_antisymm (not_lt.mp fun hp ↦ hnot ⟨hx, hp⟩) hge⟩,
    fun ⟨hx, heq⟩ ↦ ⟨⟨hx, heq.ge⟩, fun hi ↦ by linarith [hi.2]⟩⟩

/-- When `h : E → ℝ` is continuous, `zeroSuperlevelSet Set.univ h` is closed. -/
theorem isClosed_zeroSuperlevelSet_univ {E : Type*} [TopologicalSpace E] {h : E → ℝ}
    (hh : Continuous h) : IsClosed (zeroSuperlevelSet Set.univ h) := by
  have heq : zeroSuperlevelSet Set.univ h = h ⁻¹' Set.Ici 0 := by ext x; simp
  rw [heq]; exact isClosed_Ici.preimage hh

/-- When `χ` is open and `h` is continuous on `χ`, `safeSetInterior χ h` is open. -/
theorem isOpen_safeSetInterior {E : Type*} [TopologicalSpace E] {χ : Set E} {h : E → ℝ}
    (hχ : IsOpen χ) (hh : ContinuousOn h χ) : IsOpen (safeSetInterior χ h) := by
  have heq : safeSetInterior χ h = χ ∩ h ⁻¹' Set.Ioi 0 := by ext x; simp
  rw [heq]; exact hh.isOpen_inter_preimage hχ isOpen_Ioi

/-- When `χ` is open, `h` is continuous on `χ`, and `fderiv ℝ h x ≠ 0` at every zero of `h` in `χ`,
the interior of `zeroSuperlevelSet χ h` equals `safeSetInterior χ h`. -/
theorem interior_zeroSuperlevelSet_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : Set E} {h : E → ℝ} (hχ : IsOpen χ) (hh : ContinuousOn h χ)
    (hreg : ∀ x ∈ χ, h x = 0 → DifferentiableAt ℝ h x ∧ fderiv ℝ h x ≠ 0) :
    interior (zeroSuperlevelSet χ h) = safeSetInterior χ h := by
  refine subset_antisymm ?_
    (interior_maximal (safeSetInterior_subset_zeroSuperlevelSet χ h) (isOpen_safeSetInterior hχ hh))
  intro x hx
  have hxS : x ∈ zeroSuperlevelSet χ h := interior_subset hx
  refine ⟨hxS.1, (lt_or_eq_of_le hxS.2).elim id fun heq ↦ False.elim ?_⟩
  obtain ⟨hdiff, hfd_ne⟩ := hreg x hxS.1 heq.symm
  obtain ⟨v, hv⟩ : ∃ v : E, fderiv ℝ h x v ≠ 0 := by
    by_contra hall; push Not at hall; exact hfd_ne (ContinuousLinearMap.ext hall)
  obtain ⟨w, hw⟩ : ∃ w : E, fderiv ℝ h x w < 0 := by
    rcases lt_trichotomy (fderiv ℝ h x v) 0 with hlt | heq0 | hgt
    · exact ⟨v, hlt⟩
    · exact absurd heq0 hv
    · exact ⟨-v, by rw [map_neg]; linarith⟩
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ h (x + t • w)) (fderiv ℝ h x w) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by simpa using hdiff.hasFDerivAt) hline
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * h (x + t • w)) (𝓝[>] 0) (𝓝 (fderiv ℝ h x w)) := by
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ (Set.mem_Ioi.mp ht).ne')
    refine h0.congr' (Eventually.of_forall fun t ↦ ?_)
    simp [slope, vsub_eq_sub, heq.symm, smul_eq_mul]
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • w ∈ zeroSuperlevelSet χ h := by
    have h0 : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝[>] 0) (𝓝 x) := by
      simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact h0 (mem_interior_iff_mem_nhds.mp hx)
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 : ℝ) < t := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, ht_neg, ht_mem⟩ :=
    (hev_pos.and ((hsl.eventually (Iio_mem_nhds hw)).and hev_mem)).exists
  have hht_neg : h (x + t • w) < 0 := by
    have hinv : 0 < t⁻¹ := inv_pos.mpr ht_pos; nlinarith
  linarith [ht_mem.2]

/-- When `χ` is open and `h` is continuous on `χ`, `closure (zeroSuperlevelSet χ h) ∩ χ` equals
`zeroSuperlevelSet χ h`. -/
theorem closure_zeroSuperlevelSet_inter {E : Type*} [TopologicalSpace E] {χ : Set E} {h : E → ℝ}
    (hχ : IsOpen χ) (hh : ContinuousOn h χ) :
    closure (zeroSuperlevelSet χ h) ∩ χ = zeroSuperlevelSet χ h := by
  refine subset_antisymm ?_ (fun _ hx ↦ ⟨subset_closure hx, hx.1⟩)
  rintro x ⟨hx_cl, hx_χ⟩
  refine ⟨hx_χ, ?_⟩
  have hcont : ContinuousAt h x := (hh x hx_χ).continuousAt (hχ.mem_nhds hx_χ)
  have hne_cl : NeBot (𝓝 x ⊓ 𝓟 (zeroSuperlevelSet χ h)) := mem_closure_iff_clusterPt.mp hx_cl
  have htend : Tendsto h (𝓝 x ⊓ 𝓟 (zeroSuperlevelSet χ h)) (𝓝 (h x)) :=
    hcont.tendsto.mono_left inf_le_left
  have hmem_f : ∀ᶠ y in 𝓝 x ⊓ 𝓟 (zeroSuperlevelSet χ h), h y ∈ Set.Ici (0 : ℝ) :=
    Filter.mem_inf_of_right (Filter.mem_principal.mpr fun _ hy ↦ hy.2)
  exact isClosed_Ici.mem_of_tendsto htend hmem_f

/-- Under the regular zero-level condition on open `χ`, `frontier (zeroSuperlevelSet χ h) ∩ χ`
equals `safeSetBoundary χ h`. -/
theorem frontier_zeroSuperlevelSet_inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : Set E} {h : E → ℝ} (hχ : IsOpen χ) (hh : ContinuousOn h χ)
    (hreg : ∀ x ∈ χ, h x = 0 → DifferentiableAt ℝ h x ∧ fderiv ℝ h x ≠ 0) :
    frontier (zeroSuperlevelSet χ h) ∩ χ = safeSetBoundary χ h := by
  rw [frontier, sdiff_eq, inter_right_comm, closure_zeroSuperlevelSet_inter hχ hh,
    ← sdiff_eq, interior_zeroSuperlevelSet_eq hχ hh hreg, zeroSuperlevelSet_diff_safeSetInterior]

/-- When `h : E → ℝ` is continuous and `fderiv ℝ h x ≠ 0` at every zero of `h`, the frontier of
`zeroSuperlevelSet Set.univ h` equals `safeSetBoundary Set.univ h`. -/
theorem frontier_zeroSuperlevelSet_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} (hh : Continuous h)
    (hreg : ∀ x : E, h x = 0 → DifferentiableAt ℝ h x ∧ fderiv ℝ h x ≠ 0) :
    frontier (zeroSuperlevelSet Set.univ h) = safeSetBoundary Set.univ h := by
  simpa only [inter_univ] using
    frontier_zeroSuperlevelSet_inter isOpen_univ hh.continuousOn (fun x _ hx ↦ hreg x hx)

/-- Counterexample on `ℝ` with `χ = Set.univ` and `h x = x` witnessing that the swapped symbol
identifications `S = {x | h x = 0}` and `∂S = {x | h x ≥ 0}` in the source text are false. -/
theorem literal_safe_set_eqs_false :
    let h : ℝ → ℝ := fun x ↦ x
    safeSetBoundary Set.univ h ≠ zeroSuperlevelSet Set.univ h ∧
      frontier (zeroSuperlevelSet Set.univ h) = {(0 : ℝ)} ∧
      frontier (zeroSuperlevelSet Set.univ h) ≠ zeroSuperlevelSet Set.univ h := by
  dsimp only
  have h1_mem : (1 : ℝ) ∈ zeroSuperlevelSet Set.univ (fun x : ℝ ↦ x) := ⟨trivial, zero_le_one⟩
  have hne : safeSetBoundary Set.univ (fun x : ℝ ↦ x) ≠
      zeroSuperlevelSet Set.univ (fun x : ℝ ↦ x) := fun heq ↦
    one_ne_zero (heq ▸ h1_mem).2
  have hfr : frontier (zeroSuperlevelSet Set.univ (fun x : ℝ ↦ x)) = {(0 : ℝ)} := by
    rw [frontier_zeroSuperlevelSet_univ (h := fun x : ℝ ↦ x) continuous_id]
    · ext x; simp
    · intro x _
      exact ⟨differentiableAt_id, fun h0 ↦ by simpa using DFunLike.congr_fun h0 (1 : ℝ)⟩
  refine ⟨hne, hfr, fun heq ↦ one_ne_zero (Set.mem_singleton_iff.mp (hfr ▸ heq ▸ h1_mem))⟩

end SafeSets

/-! ### 2. Autonomous ODE Solutions and Forward Invariance -/

section ForwardInvariance

/-- A global forward solution `x : ℝ → E` on `[0, ∞)` of $\dot{x} = f(x)$ starting at `x₀`. -/
def IsAutonomousODESol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x₀ : E) (x : ℝ → E) : Prop :=
  ODE.IsGlobalODESolutionIci (fun _ y ↦ f y) x₀ x

/-- Definitional equality for `IsAutonomousODESol`. -/
theorem isAutonomousODESol_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x₀ : E) (x : ℝ → E) :
    IsAutonomousODESol f x₀ x = ODE.IsGlobalODESolutionIci (fun _ y ↦ f y) x₀ x := rfl

/-- Characterization of `IsAutonomousODESol`. -/
@[grind =]
theorem isAutonomousODESol_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x₀ : E} {x : ℝ → E} :
    IsAutonomousODESol f x₀ x ↔
      ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧
        ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t := Iff.rfl

section AutonomousAPI
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {x₀ : E} {x : ℝ → E}

/-- A global autonomous ODE solution is continuous on `[0, ∞)`. -/
theorem IsAutonomousODESol.continuousOn (hx : IsAutonomousODESol f x₀ x) :
    ContinuousOn x (Set.Ici 0) := hx.1

/-- A global autonomous ODE solution satisfies `x 0 = x₀`. -/
theorem IsAutonomousODESol.apply_zero (hx : IsAutonomousODESol f x₀ x) : x 0 = x₀ := hx.2.1

/-- A global autonomous ODE solution has right-ray derivative `f (x t)` at every `t ≥ 0`. -/
theorem IsAutonomousODESol.hasDerivWithinAt (hx : IsAutonomousODESol f x₀ x)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) : HasDerivWithinAt x (f (x t)) (Set.Ici 0) t := hx.2.2 t ht

/-- At every `0 < t`, a global autonomous ODE solution has two-sided derivative `f (x t)`. -/
theorem IsAutonomousODESol.hasDerivAt (hx : IsAutonomousODESol f x₀ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (f (x t)) t := ODE.IsGlobalODESolutionIci.hasDerivAt hx ht

end AutonomousAPI

/-- A set `S : Set E` is **positively invariant** for $\dot{x} = f(x)$ if every global solution
on `[0, ∞)` originating in `S` remains in `S` for all `t ≥ 0`. -/
def IsPositivelyInvariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S : Set E) : Prop :=
  ∀ x₀ ∈ S, ∀ x : ℝ → E, IsAutonomousODESol f x₀ x → ∀ t : ℝ, 0 ≤ t → x t ∈ S

/-- A set `S : Set E` is **weakly positively invariant** for $\dot{x} = f(x)$ if from every
`x₀ ∈ S` there exists a global solution on `[0, ∞)` remaining in `S` for all `t ≥ 0`. -/
def IsWeaklyPositivelyInvariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S : Set E) : Prop :=
  ∀ x₀ ∈ S, ∃ x : ℝ → E, IsAutonomousODESol f x₀ x ∧ ∀ t : ℝ, 0 ≤ t → x t ∈ S

/-- Definitional equality for `IsPositivelyInvariant`. -/
theorem isPositivelyInvariant_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S : Set E) :
    IsPositivelyInvariant f S =
      (∀ x₀ ∈ S, ∀ x : ℝ → E, IsAutonomousODESol f x₀ x → ∀ t : ℝ, 0 ≤ t → x t ∈ S) := rfl

/-- Characterization of `IsPositivelyInvariant`. -/
@[grind =]
theorem isPositivelyInvariant_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {S : Set E} :
    IsPositivelyInvariant f S ↔
      ∀ x₀ ∈ S, ∀ x : ℝ → E, IsAutonomousODESol f x₀ x → ∀ t : ℝ, 0 ≤ t → x t ∈ S := Iff.rfl

/-- Definitional equality for `IsWeaklyPositivelyInvariant`. -/
theorem isWeaklyPositivelyInvariant_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S : Set E) :
    IsWeaklyPositivelyInvariant f S =
      (∀ x₀ ∈ S, ∃ x : ℝ → E, IsAutonomousODESol f x₀ x ∧ ∀ t : ℝ, 0 ≤ t → x t ∈ S) := rfl

/-- Characterization of `IsWeaklyPositivelyInvariant`. -/
@[grind =]
theorem isWeaklyPositivelyInvariant_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {S : Set E} :
    IsWeaklyPositivelyInvariant f S ↔
      ∀ x₀ ∈ S, ∃ x : ℝ → E, IsAutonomousODESol f x₀ x ∧ ∀ t : ℝ, 0 ≤ t → x t ∈ S := Iff.rfl

/-- Positive invariance implies weak positive invariance whenever global solutions exist from
every point of `S`. -/
theorem IsPositivelyInvariant.isWeaklyPositivelyInvariant_of_exists
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {S : Set E}
    (hinv : IsPositivelyInvariant f S) (hex : ∀ x₀ ∈ S, ∃ x : ℝ → E, IsAutonomousODESol f x₀ x) :
    IsWeaklyPositivelyInvariant f S := by
  intro x₀ hx₀
  obtain ⟨x, hx⟩ := hex x₀ hx₀
  exact ⟨x, hx, hinv x₀ hx₀ x hx⟩

/-- On a complete normed space, positive invariance implies weak positive invariance when `f` is
globally Lipschitz. -/
theorem IsPositivelyInvariant.isWeaklyPositivelyInvariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : ℝ≥0} {f : E → E} (hf : LipschitzWith L f) {S : Set E}
    (hinv : IsPositivelyInvariant f S) :
    IsWeaklyPositivelyInvariant f S := by
  refine hinv.isWeaklyPositivelyInvariant_of_exists fun x₀ _ ↦ ?_
  exact ODE.exists_isGlobalODESolutionIci (f := fun _ y ↦ f y) (L := fun _ ↦ (L : ℝ))
    continuousOn_const (fun _ ↦ continuousOn_const)
    (fun _ _ u v ↦ by simpa only [dist_eq_norm] using hf.dist_le_mul u v) x₀

/-- When `f` is globally Lipschitz, weak positive invariance implies positive invariance by
global forward uniqueness. -/
theorem IsWeaklyPositivelyInvariant.isPositivelyInvariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ≥0} {f : E → E} (hf : LipschitzWith L f) {S : Set E}
    (hweak : IsWeaklyPositivelyInvariant f S) :
    IsPositivelyInvariant f S := by
  intro x₀ hx₀ x hx t ht
  obtain ⟨y, hy, hyS⟩ := hweak x₀ hx₀
  have heq : EqOn x y (Set.Ici 0) :=
    ODE.eqOn_of_isGlobalODESolutionIci (f := fun _ y ↦ f y) (L := fun _ ↦ (L : ℝ))
      continuousOn_const
      (fun _ _ u v ↦ by simpa only [dist_eq_norm] using hf.dist_le_mul u v) hx hy
  rw [heq ht]; exact hyS t ht

/-- On a complete normed space, positive invariance and weak positive invariance coincide for
globally Lipschitz autonomous vector fields. -/
theorem isPositivelyInvariant_iff_isWeaklyPositivelyInvariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : ℝ≥0} {f : E → E} (hf : LipschitzWith L f) (S : Set E) :
    IsPositivelyInvariant f S ↔ IsWeaklyPositivelyInvariant f S :=
  ⟨fun h ↦ h.isWeaklyPositivelyInvariant hf, fun h ↦ h.isPositivelyInvariant hf⟩

end ForwardInvariance

/-! ### 3. Point-to-Set Distance and Bouligand Tangent Cone -/

section TangentCone

/-- The point-to-set distance `dist(y, S) = inf_{w ∈ S} ‖y - w‖` modeled by `Metric.infDist`. -/
noncomputable def pointSetDist {E : Type*} [PseudoMetricSpace E] (y : E) (S : Set E) : ℝ :=
  Metric.infDist y S

/-- Definitional equality for `pointSetDist`. -/
theorem pointSetDist_def {E : Type*} [PseudoMetricSpace E] (y : E) (S : Set E) :
    pointSetDist y S = Metric.infDist y S := rfl

/-- Evaluation of `pointSetDist` as `Metric.infDist`. -/
@[simp, grind =]
theorem pointSetDist_eq_infDist {E : Type*} [PseudoMetricSpace E] (y : E) (S : Set E) :
    pointSetDist y S = Metric.infDist y S := rfl

/-- The Bouligand contingent tangent cone `T_S(x)` modeled by `tangentConeAt ℝ≥0 S x`. -/
def bouligandTangentCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (x : E) : Set E :=
  tangentConeAt ℝ≥0 S x

/-- Definitional equality for `bouligandTangentCone`. -/
theorem bouligandTangentCone_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (x : E) :
    bouligandTangentCone S x = tangentConeAt ℝ≥0 S x := rfl

/-- Membership characterization for `bouligandTangentCone`. -/
@[simp, grind =]
theorem mem_bouligandTangentCone_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x v : E} :
    v ∈ bouligandTangentCone S x ↔ v ∈ tangentConeAt ℝ≥0 S x := Iff.rfl

section TangentConeAPI
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sequential distance-quotient characterization of `bouligandTangentCone S x` for nonempty
`S`. -/
theorem mem_bouligandTangentCone_iff_seq_pointSetDist {S : Set E} (hS : S.Nonempty) {x v : E} :
    v ∈ bouligandTangentCone S x ↔
      ∃ h : ℕ → ℝ, (∀ k, 0 < h k) ∧ Tendsto h atTop (𝓝 0) ∧
        Tendsto (fun k ↦ pointSetDist (x + h k • v) S / h k) atTop (𝓝 0) :=
  ODE.mem_tangentConeAt_nnreal_iff_infDist hS

/-- Right-filter lower-limit characterization of `bouligandTangentCone S x` for nonempty `S`:
`v ∈ bouligandTangentCone S x` if and only if `pointSetDist (x + τ • v) S / τ` visits `(−∞, ε)`
frequently as `τ → 0⁺` for every `ε > 0`. -/
theorem mem_bouligandTangentCone_iff_frequently_pointSetDist
    {S : Set E} (hS : S.Nonempty) {x v : E} :
    v ∈ bouligandTangentCone S x ↔
      ∀ ε > (0 : ℝ), ∃ᶠ τ in 𝓝[>] (0 : ℝ), pointSetDist (x + τ • v) S / τ < ε := by
  rw [mem_bouligandTangentCone_iff_seq_pointSetDist hS]
  constructor
  · rintro ⟨h, hh_pos, hh0, hlim⟩ ε hε
    rw [Filter.Frequently]
    intro hev
    have hh0_gt : Tendsto h atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h hh0 (.of_forall hh_pos)
    obtain ⟨k, hk_not, hk_lt⟩ :=
      ((hh0_gt.eventually hev).and (hlim.eventually (Iio_mem_nhds hε))).exists
    exact hk_not hk_lt
  · intro hfreq
    have hex : ∀ k : ℕ, ∃ τ : ℝ, 0 < τ ∧ τ < 1 / ((k : ℝ) + 1) ∧
        pointSetDist (x + τ • v) S / τ < 1 / ((k : ℝ) + 1) := fun k ↦ by
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hev_small : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ < 1 / ((k : ℝ) + 1) :=
        Filter.mem_of_superset (Ioo_mem_nhdsGT hk_pos) fun _ h ↦ h.2
      have hev_pos : ∀ᶠ τ : ℝ in 𝓝[>] 0, (0 : ℝ) < τ := self_mem_nhdsWithin
      obtain ⟨τ, hτ_dist, hτ_pos, hτ_lt⟩ := ((hfreq _ hk_pos).and_eventually
        (hev_pos.and hev_small)).exists
      exact ⟨τ, hτ_pos, hτ_lt, hτ_dist⟩
    choose h hh_pos hh_lt hh_dist using hex
    exact ⟨h, hh_pos,
      squeeze_zero (fun k ↦ (hh_pos k).le) (fun k ↦ (hh_lt k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat,
      squeeze_zero (fun k ↦ div_nonneg Metric.infDist_nonneg (hh_pos k).le)
        (fun k ↦ (hh_dist k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- If `S` is closed and `x ∉ S`, then `tangentConeAt ℝ≥0 S x = ∅`. -/
theorem tangentConeAt_eq_empty_of_isClosed_notMem {S : Set E} (hS : IsClosed S) {x : E}
    (hx : x ∉ S) : tangentConeAt ℝ≥0 S x = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  exact fun hv ↦ hx (hS.closure_eq ▸ mem_closure_of_nonempty_tangentConeAt ⟨v, hv⟩)

/-- If `S` is closed and `x ∉ S`, then `bouligandTangentCone S x = ∅`. -/
theorem bouligandTangentCone_eq_empty_of_isClosed_notMem {S : Set E} (hS : IsClosed S) {x : E}
    (hx : x ∉ S) : bouligandTangentCone S x = ∅ :=
  tangentConeAt_eq_empty_of_isClosed_notMem hS hx

/-- At an interior point `x ∈ interior S`, `tangentConeAt ℝ≥0 S x = Set.univ`. -/
theorem tangentConeAt_interior_eq_univ {S : Set E} {x : E} (hx : x ∈ interior S) :
    tangentConeAt ℝ≥0 S x = Set.univ := ODE.tangentConeAt_eq_univ_of_mem_interior hx

/-- At an interior point `x ∈ interior S`, `bouligandTangentCone S x = Set.univ`. -/
theorem bouligandTangentCone_interior_eq_univ {S : Set E} {x : E} (hx : x ∈ interior S) :
    bouligandTangentCone S x = Set.univ := ODE.tangentConeAt_eq_univ_of_mem_interior hx

/-- For a convex set `S` and `x ∈ S`, `tangentConeAt ℝ≥0 S x` is convex. -/
theorem convex_tangentConeAt {S : Set E} (hS : Convex ℝ S) {x : E} (hx : x ∈ S) :
    Convex ℝ (tangentConeAt ℝ≥0 S x) := ODE.convex_tangentConeAt_of_convex hS hx

/-- For a convex set `S` and `x ∈ S`, `bouligandTangentCone S x` is convex. -/
theorem convex_bouligandTangentCone {S : Set E} (hS : Convex ℝ S) {x : E} (hx : x ∈ S) :
    Convex ℝ (bouligandTangentCone S x) := ODE.convex_tangentConeAt_of_convex hS hx

/-- For a convex set `S` and `x ∈ S`, membership in `tangentConeAt ℝ≥0 S x` is equivalent to
`Metric.infDist (x + h • v) S / h → 0` as `h → 0⁺`. -/
theorem mem_tangentConeAt_iff_tendsto_infDist_of_convex {S : Set E} (hS : Convex ℝ S)
    {x : E} (hx : x ∈ S) {v : E} :
    v ∈ tangentConeAt ℝ≥0 S x ↔
      Tendsto (fun h : ℝ ↦ Metric.infDist (x + h • v) S / h) (𝓝[>] 0) (𝓝 0) :=
  ODE.mem_tangentConeAt_nnreal_iff_tendsto_infDist_of_convex hS hx

/-- For a convex set `S` and `x ∈ S`, membership in `bouligandTangentCone S x` is equivalent to
`pointSetDist (x + h • v) S / h → 0` as `h → 0⁺`. -/
theorem mem_bouligandTangentCone_iff_tendsto_pointSetDist_of_convex {S : Set E} (hS : Convex ℝ S)
    {x : E} (hx : x ∈ S) {v : E} :
    v ∈ bouligandTangentCone S x ↔
      Tendsto (fun h : ℝ ↦ pointSetDist (x + h • v) S / h) (𝓝[>] 0) (𝓝 0) :=
  ODE.mem_tangentConeAt_nnreal_iff_tendsto_infDist_of_convex hS hx

/-- For a closed set `S`, the tangent-cone condition holds on `S` if and only if it holds on
`frontier S`. -/
theorem forall_mem_bouligandTangentCone_iff_frontier {S : Set E} (hS : IsClosed S) (f : E → E) :
    (∀ x ∈ S, f x ∈ bouligandTangentCone S x) ↔
      ∀ x ∈ frontier S, f x ∈ bouligandTangentCone S x :=
  ODE.forall_mem_tangentConeAt_iff_frontier hS f

end TangentConeAPI

end TangentCone

/-! ### 4. Nagumo's Theorem and Global Blowup Sharpness -/

section NagumoTheorem

/-- **Nagumo necessity**: if `S` is weakly positively invariant for $\dot{x} = f(x)$, then
`f x ∈ tangentConeAt ℝ≥0 S x` for every `x ∈ S`. -/
theorem nagumo_necessity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {S : Set E} (hweak : IsWeaklyPositivelyInvariant f S) :
    ∀ x ∈ S, f x ∈ tangentConeAt ℝ≥0 S x := by
  intro x₀ hx₀
  obtain ⟨x, hx, hxS⟩ := hweak x₀ hx₀
  have hderiv : HasDerivWithinAt x (f x₀) (Set.Ici 0) 0 := by
    simpa only [hx.apply_zero] using hx.hasDerivWithinAt le_rfl
  exact ODE.hasDerivWithinAt_mem_tangentConeAt hx.apply_zero hderiv
    (eventually_nhdsWithin_of_forall fun t ht ↦ hxS t (Set.mem_Ici.mp ht))

/-- **Nagumo sufficiency**: on a proper real normed space `E`, if `S` is closed, `f` is globally
Lipschitz, and `f x ∈ tangentConeAt ℝ≥0 S x` for every `x ∈ S`, then `S` is positively
invariant for $\dot{x} = f(x)$. -/
theorem nagumo_sufficiency {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {L : ℝ≥0} {f : E → E} (hf : LipschitzWith L f) {S : Set E} (hS : IsClosed S)
    (htan : ∀ x ∈ S, f x ∈ tangentConeAt ℝ≥0 S x) :
    IsPositivelyInvariant f S := by
  intro x₀ hx₀ x hx t ht
  let y : ℝ → E := fun s ↦ if 0 ≤ s then x s else x₀ + s • f x₀
  have hy_eq : ∀ s : ℝ, 0 ≤ s → y s = x s := fun s hs ↦ by dsimp only [y]; split_ifs; rfl
  have hy0 : y 0 = x₀ := by rw [hy_eq 0 le_rfl, hx.apply_zero]
  have hy_deriv_Ici : HasDerivWithinAt y (f x₀) (Set.Ici 0) 0 := by
    have h0 : HasDerivWithinAt x (f x₀) (Set.Ici 0) 0 := by
      simpa only [hx.apply_zero] using hx.hasDerivWithinAt le_rfl
    exact h0.congr (fun s hs ↦ hy_eq s (Set.mem_Ici.mp hs)) (by rw [hy0, hx.apply_zero])
  have hy_deriv_Iic : HasDerivWithinAt y (f x₀) (Set.Iic 0) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + s • f x₀) (f x₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (f x₀)).const_add x₀
    refine hlin.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by rw [hy0]; simp)
    rcases eq_or_lt_of_le (Set.mem_Iic.mp hs) with rfl | hneg
    · rw [hy0]; simp
    · dsimp only [y]
      split_ifs with hge
      · exact absurd hneg (not_lt.mpr hge)
      · rfl
  have hy_deriv0 : HasDerivAt y (f (y 0)) 0 := by
    rw [hy0, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    exact hy_deriv_Iic.union hy_deriv_Ici
  have hy_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt y (f (y s)) s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact hy_deriv0
    · rw [hy_eq s hs.1]
      refine (hx.hasDerivAt hs_pos).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs_pos] with u hu
      exact hy_eq u (Set.mem_Ioi.mp hu).le
  have hy_mem : y t ∈ S :=
    ODE.nagumo_viability hS hf htan (hy0.symm ▸ hx₀) hy_deriv t ⟨ht, le_rfl⟩
  rwa [hy_eq t ht] at hy_mem

/-- **Nagumo's theorem (positive invariance form)**: on a proper real normed space `E`, for a
closed set `S` and globally Lipschitz `f`, the Bouligand tangent-cone condition on `S` is
equivalent to positive invariance of `S`. -/
theorem nagumo_iff_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {L : ℝ≥0} {f : E → E} (hf : LipschitzWith L f) {S : Set E} (hS : IsClosed S) :
    (∀ x ∈ S, f x ∈ tangentConeAt ℝ≥0 S x) ↔ IsPositivelyInvariant f S :=
  ⟨nagumo_sufficiency hf hS, fun h ↦ nagumo_necessity (h.isWeaklyPositivelyInvariant hf)⟩

/-- **Nagumo's theorem (weak positive invariance form)**: on a proper real normed space `E`, for
a closed set `S` and globally Lipschitz `f`, the Bouligand tangent-cone condition on `S` is
equivalent to weak positive invariance of `S`. -/
theorem nagumo_weak_iff_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {L : ℝ≥0} {f : E → E} (hf : LipschitzWith L f) {S : Set E} (hS : IsClosed S) :
    (∀ x ∈ S, f x ∈ tangentConeAt ℝ≥0 S x) ↔ IsWeaklyPositivelyInvariant f S :=
  (nagumo_iff_lipschitz hf hS).trans (isPositivelyInvariant_iff_isWeaklyPositivelyInvariant hf S)

/-- **Blowup sharpness counterexample**: for `f x = x ^ 2` on `S = Set.Ici (1 : ℝ)`, `S` is
closed and `f x ∈ tangentConeAt ℝ≥0 S x` holds for every `x ∈ S`, yet no global solution on
`[0, ∞)` exists from `x₀ = 1` (since `(1 - t)⁻¹` blows up at `t = 1`), so `S` is not weakly
positively invariant. -/
theorem nagumo_global_blowup_counterexample :
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let S : Set ℝ := Set.Ici (1 : ℝ)
    IsClosed S ∧ (∀ x ∈ S, f x ∈ tangentConeAt ℝ≥0 S x) ∧
      (¬ ∃ x : ℝ → ℝ, IsAutonomousODESol f 1 x) ∧ ¬ IsWeaklyPositivelyInvariant f S := by
  dsimp only
  have htan : ∀ x ∈ Set.Ici (1 : ℝ), x ^ 2 ∈ tangentConeAt ℝ≥0 (Set.Ici (1 : ℝ)) x := by
    intro x hx
    have hderiv : HasDerivWithinAt (fun t : ℝ ↦ x + t * x ^ 2) (x ^ 2) (Set.Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x ^ 2)).const_add x |>.hasDerivWithinAt
    refine ODE.hasDerivWithinAt_mem_tangentConeAt (by simp) hderiv ?_
    refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
    have hsq_nn : 0 ≤ t * x ^ 2 := mul_nonneg (Set.mem_Ici.mp ht) (sq_nonneg x)
    exact Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hx])
  have hno_sol : ¬ ∃ x : ℝ → ℝ, IsAutonomousODESol (fun x : ℝ ↦ x ^ 2) 1 x := by
    rintro ⟨x, hx⟩
    have hmono : MonotoneOn x (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦ (x s) ^ 2)
        (convex_Ici 0) hx.continuousOn ?_ (fun _ _ ↦ sq_nonneg _)
      intro s hs
      rw [interior_Ici] at hs
      exact (hx.hasDerivWithinAt (Set.Ioi_subset_Ici_self hs)).mono
        (by rw [interior_Ici]; exact Set.Ioi_subset_Ici_self)
    have hge1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ x t := by
      intro t ht
      have h0 := hmono le_rfl ht ht
      rwa [hx.apply_zero] at h0
    let g : ℝ → ℝ := fun t ↦ (x t)⁻¹ + t
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      ((hx.continuousOn.mono Set.Icc_subset_Ici_self).inv₀
        (fun t ht ↦ by linarith [hge1 t ht.1])).add continuousOn_id
    have hg_deriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
        HasDerivWithinAt g 0 (interior (Set.Icc 0 1)) t := by
      intro t ht
      rw [interior_Icc] at ht
      have hxt_ne : x t ≠ 0 := by linarith [hge1 t ht.1.le]
      have hd_add : HasDerivAt g (-((x t) ^ 2) / (x t) ^ 2 + 1) t :=
        ((hx.hasDerivAt ht.1).inv hxt_ne).add (hasDerivAt_id t)
      have hzero : -((x t) ^ 2) / (x t) ^ 2 + 1 = 0 := by
        have hsq_ne : (x t) ^ 2 ≠ 0 := pow_ne_zero 2 hxt_ne
        field_simp [hsq_ne]; ring
      rw [hzero] at hd_add
      exact hd_add.hasDerivWithinAt.mono interior_subset
    have hg_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hg_cont hg_deriv
      (fun _ _ ↦ le_rfl)
    have hg_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hg_cont hg_deriv
      (fun _ _ ↦ le_rfl)
    have hg_eq : g 1 = g 0 := le_antisymm
      (hg_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)
      (hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)
    have hg0 : g 0 = 1 := by simp [g, hx.apply_zero]
    have hg1 : g 1 = (x 1)⁻¹ + 1 := rfl
    have hinv_zero : (x 1)⁻¹ = 0 := by linarith
    have hpos : 0 < (x 1)⁻¹ := inv_pos.mpr (by linarith [hge1 1 zero_le_one])
    linarith
  refine ⟨isClosed_Ici, htan, hno_sol, fun hweak ↦ ?_⟩
  obtain ⟨x, hx, _⟩ := hweak 1 le_rfl
  exact hno_sol ⟨x, hx⟩

end NagumoTheorem

/-! ### 5. Extended Class K / K_inf Functions, ZBFs, and ZCBFs -/

section ExtendedClassK

/-- A function `α : ℝ → ℝ` is an **extended class $\mathcal{K}$ function on `(-b, a)`** if
`0 < b`, `0 < a`, `α` is continuous on `Set.Ioo (-b) a`, `α 0 = 0`, and `α` is strictly
monotonically increasing on `Set.Ioo (-b) a`. -/
def IsExtendedClassKOn (b a : ℝ) (α : ℝ → ℝ) : Prop :=
  0 < b ∧ 0 < a ∧ ContinuousOn α (Set.Ioo (-b) a) ∧ α 0 = 0 ∧ StrictMonoOn α (Set.Ioo (-b) a)

/-- Definitional equality for `IsExtendedClassKOn`. -/
theorem isExtendedClassKOn_def (b a : ℝ) (α : ℝ → ℝ) :
    IsExtendedClassKOn b a α =
      (0 < b ∧ 0 < a ∧ ContinuousOn α (Set.Ioo (-b) a) ∧ α 0 = 0 ∧
        StrictMonoOn α (Set.Ioo (-b) a)) := rfl

/-- Characterization of `IsExtendedClassKOn`. -/
@[simp, grind =]
theorem isExtendedClassKOn_iff {b a : ℝ} {α : ℝ → ℝ} :
    IsExtendedClassKOn b a α ↔
      0 < b ∧ 0 < a ∧ ContinuousOn α (Set.Ioo (-b) a) ∧ α 0 = 0 ∧
        StrictMonoOn α (Set.Ioo (-b) a) := Iff.rfl

/-- A global **extended class $\mathcal{K}$ function** `α : ℝ → ℝ` is continuous on `ℝ`, satisfies
`α 0 = 0`, and is strictly monotonically increasing on `ℝ`. -/
def IsExtendedClassK (α : ℝ → ℝ) : Prop := Continuous α ∧ α 0 = 0 ∧ StrictMono α

/-- Definitional equality for `IsExtendedClassK`. -/
theorem isExtendedClassK_def (α : ℝ → ℝ) :
    IsExtendedClassK α = (Continuous α ∧ α 0 = 0 ∧ StrictMono α) := rfl

/-- Characterization of `IsExtendedClassK`. -/
@[simp, grind =]
theorem isExtendedClassK_iff {α : ℝ → ℝ} :
    IsExtendedClassK α ↔ Continuous α ∧ α 0 = 0 ∧ StrictMono α := Iff.rfl

/-- An **extended class $\mathcal{K}_\infty$ function** `α : ℝ → ℝ` is a global extended class
$\mathcal{K}$ function satisfying `α r → +∞` as `r → +∞` and `α r → -∞` as `r → -∞`. -/
def IsExtendedClassKInf (α : ℝ → ℝ) : Prop :=
  IsExtendedClassK α ∧ Tendsto α atTop atTop ∧ Tendsto α atBot atBot

/-- Definitional equality for `IsExtendedClassKInf`. -/
theorem isExtendedClassKInf_def (α : ℝ → ℝ) :
    IsExtendedClassKInf α = (IsExtendedClassK α ∧ Tendsto α atTop atTop ∧ Tendsto α atBot atBot) :=
  rfl

/-- Characterization of `IsExtendedClassKInf`. -/
@[simp, grind =]
theorem isExtendedClassKInf_iff {α : ℝ → ℝ} :
    IsExtendedClassKInf α ↔
      (Continuous α ∧ α 0 = 0 ∧ StrictMono α) ∧ Tendsto α atTop atTop ∧ Tendsto α atBot atBot :=
  Iff.rfl

namespace IsExtendedClassKOn
variable {b a : ℝ} {α : ℝ → ℝ}

theorem zero_mem (h : IsExtendedClassKOn b a α) : (0 : ℝ) ∈ Set.Ioo (-b) a :=
  ⟨by linarith [h.1], h.2.1⟩
theorem map_zero (h : IsExtendedClassKOn b a α) : α 0 = 0 := h.2.2.2.1
theorem strictMonoOn (h : IsExtendedClassKOn b a α) : StrictMonoOn α (Set.Ioo (-b) a) := h.2.2.2.2
theorem pos (h : IsExtendedClassKOn b a α) {r : ℝ} (hr : r ∈ Set.Ioo (-b) a) (hr0 : 0 < r) :
    0 < α r := h.map_zero ▸ h.strictMonoOn h.zero_mem hr hr0
theorem nonneg (h : IsExtendedClassKOn b a α) {r : ℝ} (hr : r ∈ Set.Ioo (-b) a) (hr0 : 0 ≤ r) :
    0 ≤ α r := h.map_zero ▸ h.strictMonoOn.monotoneOn h.zero_mem hr hr0
theorem neg (h : IsExtendedClassKOn b a α) {r : ℝ} (hr : r ∈ Set.Ioo (-b) a) (hr0 : r < 0) :
    α r < 0 := h.map_zero ▸ h.strictMonoOn hr h.zero_mem hr0
theorem nonpos (h : IsExtendedClassKOn b a α) {r : ℝ} (hr : r ∈ Set.Ioo (-b) a) (hr0 : r ≤ 0) :
    α r ≤ 0 := h.map_zero ▸ h.strictMonoOn.monotoneOn hr h.zero_mem hr0

end IsExtendedClassKOn

namespace IsExtendedClassK
variable {α α₁ α₂ : ℝ → ℝ}

theorem continuous (h : IsExtendedClassK α) : Continuous α := h.1
theorem map_zero (h : IsExtendedClassK α) : α 0 = 0 := h.2.1
theorem strictMono (h : IsExtendedClassK α) : StrictMono α := h.2.2
theorem monotone (h : IsExtendedClassK α) : Monotone α := h.strictMono.monotone
theorem isExtendedClassKOn (h : IsExtendedClassK α) {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    IsExtendedClassKOn b a α :=
  ⟨hb, ha, h.continuous.continuousOn, h.map_zero, h.strictMono.strictMonoOn _⟩
theorem pos (h : IsExtendedClassK α) {r : ℝ} (hr : 0 < r) : 0 < α r := h.map_zero ▸ h.strictMono hr
theorem nonneg (h : IsExtendedClassK α) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ α r := h.map_zero ▸ h.monotone hr
theorem neg (h : IsExtendedClassK α) {r : ℝ} (hr : r < 0) : α r < 0 := h.map_zero ▸ h.strictMono hr
theorem nonpos (h : IsExtendedClassK α) {r : ℝ} (hr : r ≤ 0) : α r ≤ 0 := h.map_zero ▸ h.monotone hr

/-- Composition of two global extended class $\mathcal{K}$ functions is extended class
$\mathcal{K}$. -/
theorem comp (h₁ : IsExtendedClassK α₁) (h₂ : IsExtendedClassK α₂) : IsExtendedClassK (α₁ ∘ α₂) :=
  ⟨h₁.continuous.comp h₂.continuous, by simp [h₂.map_zero, h₁.map_zero],
    h₁.strictMono.comp h₂.strictMono⟩

/-- Positive scalar multiples of global extended class $\mathcal{K}$ functions are extended class
$\mathcal{K}$. -/
theorem const_mul (h : IsExtendedClassK α) {c : ℝ} (hc : 0 < c) :
    IsExtendedClassK (fun r ↦ c * α r) :=
  ⟨continuous_const.mul h.continuous, by simp [h.map_zero], h.strictMono.const_mul hc⟩

/-- Pointwise sums of global extended class $\mathcal{K}$ functions are extended class
$\mathcal{K}$. -/
theorem add (h₁ : IsExtendedClassK α₁) (h₂ : IsExtendedClassK α₂) :
    IsExtendedClassK (fun r ↦ α₁ r + α₂ r) :=
  ⟨h₁.continuous.add h₂.continuous, by simp [h₁.map_zero, h₂.map_zero],
    h₁.strictMono.add h₂.strictMono⟩

end IsExtendedClassK

namespace IsExtendedClassKInf
variable {α α₁ α₂ : ℝ → ℝ}

theorem isExtendedClassK (h : IsExtendedClassKInf α) : IsExtendedClassK α := h.1
theorem tendsto_atTop (h : IsExtendedClassKInf α) : Tendsto α atTop atTop := h.2.1
theorem tendsto_atBot (h : IsExtendedClassKInf α) : Tendsto α atBot atBot := h.2.2

/-- Composition of two extended class $\mathcal{K}_\infty$ functions is extended class
$\mathcal{K}_\infty$. -/
theorem comp (h₁ : IsExtendedClassKInf α₁) (h₂ : IsExtendedClassKInf α₂) :
    IsExtendedClassKInf (α₁ ∘ α₂) :=
  ⟨h₁.isExtendedClassK.comp h₂.isExtendedClassK, h₁.tendsto_atTop.comp h₂.tendsto_atTop,
    h₁.tendsto_atBot.comp h₂.tendsto_atBot⟩

/-- Positive scalar multiples of extended class $\mathcal{K}_\infty$ functions are extended class
$\mathcal{K}_\infty$. -/
theorem const_mul (h : IsExtendedClassKInf α) {c : ℝ} (hc : 0 < c) :
    IsExtendedClassKInf (fun r ↦ c * α r) :=
  ⟨h.isExtendedClassK.const_mul hc, Tendsto.const_mul_atTop hc h.tendsto_atTop,
    Tendsto.const_mul_atBot hc h.tendsto_atBot⟩

end IsExtendedClassKInf

/-- The identity map `id : ℝ → ℝ` belongs to extended class $\mathcal{K}_\infty$. -/
theorem id_isExtendedClassKInf : IsExtendedClassKInf (id : ℝ → ℝ) :=
  ⟨⟨continuous_id, rfl, strictMono_id⟩, tendsto_id, tendsto_id⟩

/-- Every positive linear gain `r ↦ γ * r` (`0 < γ`) belongs to extended class
$\mathcal{K}_\infty$. -/
theorem linear_isExtendedClassKInf {γ : ℝ} (hγ : 0 < γ) :
    IsExtendedClassKInf (fun r : ℝ ↦ γ * r) := by
  simpa only [Function.comp_def, id_eq] using id_isExtendedClassKInf.const_mul hγ

end ExtendedClassK

/-! ### 6. Zeroing Barrier Functions and Zeroing Control Barrier Functions -/

section BarrierFunctions

/-- The Lie derivative `L_f h(x) = D h(x)(f(x))` of `h : E → ℝ` along `f : E → E` at `x`. -/
noncomputable def lieDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) (f : E → E) (x : E) : ℝ := fderiv ℝ h x (f x)

/-- Definitional equality for `lieDeriv`. -/
theorem lieDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) (f : E → E) (x : E) : lieDeriv h f x = fderiv ℝ h x (f x) := rfl

/-- Evaluation of `lieDeriv`. -/
@[simp, grind =]
theorem lieDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) (f : E → E) (x : E) : lieDeriv h f x = fderiv ℝ h x (f x) := rfl

/-- The control Lie derivative covector `L_g h(x) = D h(x) ∘ g(x)` for a control-affine map
`g : E → (U →L[ℝ] E)`. -/
noncomputable def lieDerivControl {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (h : E → ℝ) (g : E → (U →L[ℝ] E)) (x : E) : U →L[ℝ] ℝ :=
  (fderiv ℝ h x).comp (g x)

/-- Definitional equality for `lieDerivControl`. -/
theorem lieDerivControl_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (h : E → ℝ) (g : E → (U →L[ℝ] E)) (x : E) :
    lieDerivControl h g x = (fderiv ℝ h x).comp (g x) := rfl

/-- Evaluation of `lieDerivControl`. -/
@[simp, grind =]
theorem lieDerivControl_apply {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (h : E → ℝ) (g : E → (U →L[ℝ] E)) (x : E) (u : U) :
    lieDerivControl h g x u = fderiv ℝ h x (g x u) := rfl

/-- Decomposition `D h(x)(f(x) + g(x) u) = L_f h(x) + L_g h(x) u` for control-affine dynamics. -/
theorem fderiv_apply_controlAffine {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (h : E → ℝ) (f : E → E) (g : E → (U →L[ℝ] E)) (x : E) (u : U) :
    fderiv ℝ h x (f x + g x u) = lieDeriv h f x + lieDerivControl h g x u := by
  simp [lieDeriv, lieDerivControl]

/-- Chain-rule derivative of `t ↦ h (x t)` along a control-affine trajectory
$\dot{x}(t) = f(x(t)) + g(x(t)) u(t)$. -/
theorem hasDerivWithinAt_comp_controlAffine {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {h : E → ℝ} {f : E → E} {g : E → (U →L[ℝ] E)} {x : ℝ → E} {u : ℝ → U} {s : Set ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h (x t))
    (hx : HasDerivWithinAt x (f (x t) + g (x t) (u t)) s t) :
    HasDerivWithinAt (fun τ ↦ h (x τ))
      (lieDeriv h f (x t) + lieDerivControl h g (x t) (u t)) s t := by
  rw [← fderiv_apply_controlAffine]
  exact hh.hasFDerivAt.comp_hasDerivWithinAt t hx

/-- A continuously differentiable function `h : E → ℝ` is a **Zeroing Barrier Function (ZBF)**
for `S` with respect to $\dot{x} = f(x)$ and extended class $\mathcal{K}$ function `α` if
`0 ≤ fderiv ℝ h x (f x) + α (h x)` for all `x ∈ S`. -/
def IsZeroingBarrierFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S : Set E) (h : E → ℝ) (α : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ IsExtendedClassK α ∧ ∀ x ∈ S, 0 ≤ fderiv ℝ h x (f x) + α (h x)

/-- Definitional equality for `IsZeroingBarrierFunction`. -/
theorem isZeroingBarrierFunction_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S : Set E) (h : E → ℝ) (α : ℝ → ℝ) :
    IsZeroingBarrierFunction f S h α =
      (ContDiff ℝ 1 h ∧ IsExtendedClassK α ∧ ∀ x ∈ S, 0 ≤ fderiv ℝ h x (f x) + α (h x)) := rfl

/-- Characterization of `IsZeroingBarrierFunction`. -/
@[grind =]
theorem isZeroingBarrierFunction_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {S : Set E} {h : E → ℝ} {α : ℝ → ℝ} :
    IsZeroingBarrierFunction f S h α ↔
      ContDiff ℝ 1 h ∧ IsExtendedClassK α ∧ ∀ x ∈ S, 0 ≤ fderiv ℝ h x (f x) + α (h x) := Iff.rfl

/-- A **convex Zeroing Barrier Function** is a Zeroing Barrier Function `h` that is convex on
`Set.univ`. -/
def IsConvexZeroingBarrierFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S : Set E) (h : E → ℝ) (α : ℝ → ℝ) : Prop :=
  ConvexOn ℝ Set.univ h ∧ IsZeroingBarrierFunction f S h α

/-- Definitional equality for `IsConvexZeroingBarrierFunction`. -/
theorem isConvexZeroingBarrierFunction_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S : Set E) (h : E → ℝ) (α : ℝ → ℝ) :
    IsConvexZeroingBarrierFunction f S h α =
      (ConvexOn ℝ Set.univ h ∧ IsZeroingBarrierFunction f S h α) := rfl

/-- Characterization of `IsConvexZeroingBarrierFunction`. -/
@[grind =]
theorem isConvexZeroingBarrierFunction_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {S : Set E} {h : E → ℝ} {α : ℝ → ℝ} :
    IsConvexZeroingBarrierFunction f S h α ↔
      ConvexOn ℝ Set.univ h ∧ IsZeroingBarrierFunction f S h α := Iff.rfl

/-- At a regular zero `x ∈ χ` of `h` (`h x = 0` and `fderiv ℝ h x ≠ 0`) with `χ` open, any
direction `v : E` with `0 ≤ fderiv ℝ h x v` lies in the tangent cone of `zeroSuperlevelSet χ h`. -/
theorem mem_tangentConeAt_zeroSuperlevelSet_of_nonneg_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : Set E} {h : E → ℝ} {x v : E}
    (hχ : IsOpen χ) (hx : x ∈ χ) (hdiff : DifferentiableAt ℝ h x)
    (hx0 : h x = 0) (hreg : fderiv ℝ h x ≠ 0) (hv : 0 ≤ fderiv ℝ h x v) :
    v ∈ tangentConeAt ℝ≥0 (zeroSuperlevelSet χ h) x := by
  have hxS : x ∈ zeroSuperlevelSet χ h := ⟨hx, hx0.ge⟩
  obtain ⟨w, hw_pos⟩ : ∃ w : E, 0 < fderiv ℝ h x w := by
    obtain ⟨u, hu⟩ : ∃ u : E, fderiv ℝ h x u ≠ 0 := by
      by_contra hall; push Not at hall; exact hreg (ContinuousLinearMap.ext hall)
    rcases lt_trichotomy (fderiv ℝ h x u) 0 with hlt | heq | hgt
    · exact ⟨-u, by rw [map_neg]; linarith⟩
    · exact absurd heq hu
    · exact ⟨u, hgt⟩
  have hstep : ∀ k : ℕ, ∃ τ : ℝ, 0 < τ ∧ τ < 1 / ((k : ℝ) + 1) ∧
      x + τ • (v + (1 / ((k : ℝ) + 1)) • w) ∈ zeroSuperlevelSet χ h := by
    intro k
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let d : E := v + ε • w
    have hd_pos : 0 < fderiv ℝ h x d := by
      rw [map_add, map_smul, smul_eq_mul]; linarith [mul_pos hε hw_pos]
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    have hcomp : HasDerivAt (fun τ : ℝ ↦ h (x + τ • d)) (fderiv ℝ h x d) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (by simpa using hdiff.hasFDerivAt) hline
    have hsl : Tendsto (fun τ : ℝ ↦ τ⁻¹ * h (x + τ • d)) (𝓝[>] 0) (𝓝 (fderiv ℝ h x d)) := by
      have h0 := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ (Set.mem_Ioi.mp ht).ne')
      refine h0.congr' (Eventually.of_forall fun τ ↦ ?_)
      simp [slope, vsub_eq_sub, hx0, smul_eq_mul]
    have hev_χ : ∀ᶠ τ : ℝ in 𝓝[>] 0, x + τ • d ∈ χ := by
      have h0 : Tendsto (fun τ : ℝ ↦ x + τ • d) (𝓝[>] 0) (𝓝 x) := by
        simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact h0 (hχ.mem_nhds hx)
    have hev_lt : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ < ε :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hε) fun _ h ↦ h.2
    have hev_pos : ∀ᶠ τ : ℝ in 𝓝[>] 0, (0 : ℝ) < τ := self_mem_nhdsWithin
    obtain ⟨τ, hτ_pos, hτ_lt, hτ_χ, hτ_sl⟩ :=
      (hev_pos.and (hev_lt.and (hev_χ.and (hsl.eventually (Ioi_mem_nhds hd_pos))))).exists
    exact ⟨τ, hτ_pos, hτ_lt, hτ_χ, (pos_of_mul_pos_right hτ_sl (inv_pos.mpr hτ_pos).le).le⟩
  choose τ hτ_pos hτ_lt hτ_mem using hstep
  rw [ODE.mem_tangentConeAt_nnreal_iff_infDist ⟨x, hxS⟩]
  refine ⟨τ, hτ_pos, squeeze_zero (fun k ↦ (hτ_pos k).le) (fun k ↦ (hτ_lt k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  refine squeeze_zero (fun k ↦ div_nonneg Metric.infDist_nonneg (hτ_pos k).le) (fun k ↦ ?_)
    (by simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖w‖)
  have hdist : Metric.infDist (x + τ k • v) (zeroSuperlevelSet χ h) ≤
      dist (x + τ k • v) (x + τ k • (v + (1 / ((k : ℝ) + 1)) • w)) :=
    Metric.infDist_le_dist_of_mem (hτ_mem k)
  have hsub : (x + τ k • v) - (x + τ k • (v + (1 / ((k : ℝ) + 1)) • w)) =
      -(τ k • ((1 / ((k : ℝ) + 1)) • w)) := by rw [smul_add]; abel
  have hnorm : dist (x + τ k • v) (x + τ k • (v + (1 / ((k : ℝ) + 1)) • w)) =
      τ k * ((1 / ((k : ℝ) + 1)) * ‖w‖) := by
    rw [dist_eq_norm, hsub, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (hτ_pos k), abs_of_pos (by positivity)]
  rw [hnorm] at hdist
  exact (div_le_div_of_nonneg_right hdist (hτ_pos k).le).trans_eq
    (mul_div_cancel_left₀ _ (hτ_pos k).ne')

/-- **ZBF positive invariance via Nagumo's theorem**: on a proper real normed space `E`, if `f`
is globally Lipschitz, `h` is a Zeroing Barrier Function on `S = zeroSuperlevelSet Set.univ h`,
and `fderiv ℝ h x ≠ 0` at every `x ∈ S` with `h x = 0`, then `S` is positively invariant for
$\dot{x} = f(x)$. -/
theorem isPositivelyInvariant_of_zbf_regular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {L : ℝ≥0} {f : E → E} (hf : LipschitzWith L f) {h : E → ℝ} {α : ℝ → ℝ}
    (hzbf : IsZeroingBarrierFunction f (zeroSuperlevelSet Set.univ h) h α)
    (hreg : ∀ x ∈ zeroSuperlevelSet Set.univ h, h x = 0 → fderiv ℝ h x ≠ 0) :
    IsPositivelyInvariant f (zeroSuperlevelSet Set.univ h) := by
  obtain ⟨hc1, hα, hineq⟩ := hzbf
  have hdiff : Differentiable ℝ h := hc1.differentiable one_ne_zero
  have hS_closed : IsClosed (zeroSuperlevelSet Set.univ h) :=
    isClosed_zeroSuperlevelSet_univ hdiff.continuous
  refine nagumo_sufficiency hf hS_closed ?_
  rw [ODE.forall_mem_tangentConeAt_iff_frontier hS_closed]
  intro x hx_fr
  have hxS : x ∈ zeroSuperlevelSet Set.univ h := hS_closed.frontier_subset hx_fr
  have hx_bnd : x ∈ safeSetBoundary Set.univ h := by
    have hfr_eq := frontier_zeroSuperlevelSet_univ hdiff.continuous
      (fun y hy ↦ ⟨hdiff y, hreg y ⟨trivial, hy.ge⟩ hy⟩)
    rwa [hfr_eq] at hx_fr
  have hfv : 0 ≤ fderiv ℝ h x (f x) := by
    have h1 := hineq x hxS
    rw [hx_bnd.2, hα.map_zero, add_zero] at h1
    exact h1
  exact mem_tangentConeAt_zeroSuperlevelSet_of_nonneg_fderiv isOpen_univ trivial (hdiff x)
    hx_bnd.2 (hreg x hxS hx_bnd.2) hfv

/-- **Convex ZBF positive invariance**: on a proper real normed space `E`, if `f` is globally
Lipschitz and `h` is a convex Zeroing Barrier Function on `S = zeroSuperlevelSet Set.univ h`,
then `S` is positively invariant for $\dot{x} = f(x)$. -/
theorem isPositivelyInvariant_of_convex_zbf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {L : ℝ≥0} {f : E → E} (hf : LipschitzWith L f) {h : E → ℝ} {α : ℝ → ℝ}
    (hzbf : IsConvexZeroingBarrierFunction f (zeroSuperlevelSet Set.univ h) h α) :
    IsPositivelyInvariant f (zeroSuperlevelSet Set.univ h) := by
  by_cases hall : ∀ x : E, 0 ≤ h x
  · exact fun _ _ x _ t _ ↦ ⟨trivial, hall (x t)⟩
  · push Not at hall
    obtain ⟨x₀, hx₀⟩ := hall
    obtain ⟨hconv, hz⟩ := hzbf
    have hdiff : Differentiable ℝ h := hz.1.differentiable one_ne_zero
    refine isPositivelyInvariant_of_zbf_regular hf hz fun x _ hx hfd0 ↦ ?_
    have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (h (x + t • (x₀ - x)) - h x))
        (𝓝[>] 0) (𝓝 (fderiv ℝ h x (x₀ - x))) := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • (x₀ - x)) (x₀ - x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x₀ - x)).const_add x
      have hcomp := HasFDerivAt.comp_hasDerivAt 0 (by simpa using (hdiff x).hasFDerivAt) hline
      have h0 := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ (Set.mem_Ioi.mp ht).ne')
      refine h0.congr' (Eventually.of_forall fun t ↦ ?_)
      simp [slope, vsub_eq_sub, smul_eq_mul]
    have hfd_eval : fderiv ℝ h x (x₀ - x) = 0 := by simp [hfd0]
    rw [hfd_eval] at hsl
    have hev_le : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (h (x + t • (x₀ - x)) - h x) ≤ h x₀ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hcomb : x + t • (x₀ - x) = (1 - t) • x + t • x₀ := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hcv := hconv.2 (x := x) (y := x₀) trivial trivial (sub_nonneg.mpr ht.2.le)
        ht.1.le (by ring)
      rw [← hcomb, hx, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hcv
      rw [hx, sub_zero]
      exact (mul_le_mul_of_nonneg_left hcv (inv_nonneg.mpr ht.1.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul])
    linarith [le_of_tendsto hsl hev_le]

/-- **Forward invariance for a linear-gain ZBF**: when `α r = γ * r` (`γ : ℝ`), positive
invariance of `zeroSuperlevelSet Set.univ h` follows directly from
`ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul`. -/
theorem forward_invariant_of_linear_zbf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {h : E → ℝ} {γ : ℝ}
    (hzbf : IsZeroingBarrierFunction f Set.univ h (fun r ↦ γ * r)) :
    IsPositivelyInvariant f (zeroSuperlevelSet Set.univ h) := by
  obtain ⟨hc1, _, hineq⟩ := hzbf
  have hdiff : Differentiable ℝ h := hc1.differentiable one_ne_zero
  intro x₀ hx₀ x hx t ht
  refine ⟨trivial, ?_⟩
  have hV_cont : ContinuousOn (fun s ↦ -h (x s)) (Set.Ici 0) :=
    (hdiff.continuous.comp_continuousOn hx.continuousOn).neg
  have hV_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ -h (x τ)) (-(fderiv ℝ h (x s) (f (x s)))) (Set.Ici s) s :=
    fun s hs ↦ ((hdiff (x s)).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt hs)).neg.mono (Set.Ici_subset_Ici.mpr hs)
  have hV_le : ∀ s ∈ Set.Ici (0 : ℝ), -(fderiv ℝ h (x s) (f (x s))) ≤ -γ * (-h (x s)) :=
    fun s _ ↦ by linarith [hineq (x s) trivial]
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_le ht
  have hx0_nn : 0 ≤ h (x 0) := by simpa [hx.apply_zero] using hx₀.2
  have hprod_np : -h (x 0) * Real.exp (-γ * (t - 0)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx0_nn) (Real.exp_pos _).le
  linarith

/-- **Forward invariance for a Lipschitz ZBF**: when `α` is globally Lipschitz, scalar comparison
(`ODE.ode_comparison_le_of_le`) against the zero solution of $\dot{y} = -\alpha(y)$ yields
positive invariance of `zeroSuperlevelSet Set.univ h`. -/
theorem forward_invariant_of_lipschitz_zbf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ≥0} {f : E → E} {h : E → ℝ} {α : ℝ → ℝ}
    (hα_lip : LipschitzWith K α)
    (hzbf : IsZeroingBarrierFunction f Set.univ h α) :
    IsPositivelyInvariant f (zeroSuperlevelSet Set.univ h) := by
  obtain ⟨hc1, hα, hineq⟩ := hzbf
  have hdiff : Differentiable ℝ h := hc1.differentiable one_ne_zero
  intro x₀ hx₀ x hx t ht
  refine ⟨trivial, ?_⟩
  have hcomp_cont : ContinuousOn (fun s ↦ h (x s)) (Set.Icc 0 t) :=
    hdiff.continuous.comp_continuousOn (hx.continuousOn.mono Set.Icc_subset_Ici_self)
  have hcomp_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt (fun τ ↦ h (x τ)) (fderiv ℝ h (x s) (f (x s))) s :=
    fun s hs ↦ (hdiff (x s)).hasFDerivAt.comp_hasDerivAt s (hx.hasDerivAt hs.1)
  have hF_lip : ∀ _ ∈ Set.Ioo (0 : ℝ) t, ∀ y₁ y₂ : ℝ,
      y₂ ≤ y₁ → (-α y₁) - (-α y₂) ≤ (K : ℝ) * (y₁ - y₂) := by
    intro _ _ y₁ y₂ hy
    have hdist : |α y₂ - α y₁| ≤ (K : ℝ) * |y₂ - y₁| := by
      simpa only [Real.dist_eq] using hα_lip.dist_le_mul y₂ y₁
    have habs_y : |y₂ - y₁| = y₁ - y₂ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hy)]; ring
    rw [habs_y] at hdist
    linarith [(abs_le.mp hdist).2]
  have hcmp := ODE.ode_comparison_le_of_le (K := (K : ℝ)) K.coe_nonneg
    continuousOn_const hcomp_cont (fun _ _ ↦ hasDerivAt_const _ (0 : ℝ)) hcomp_deriv
    hF_lip (fun _ _ ↦ by simp [hα.map_zero])
    (fun s _ ↦ by linarith [hineq (x s) trivial])
    (by simpa [hx.apply_zero] using hx₀.2) t ⟨ht, le_rfl⟩
  exact hcmp

/-- Un-totalized supremum equivalence for an affine functional `u ↦ a + L u` on a real normed
space `U`: `∃ u, c ≤ a + L u` holds if and only if `∀ ε > 0, ∃ u, c - ε ≤ a + L u`. -/
theorem sup_affine_ge_iff_exists {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : U →L[ℝ] ℝ) (a c : ℝ) :
    (∃ u : U, c ≤ a + L u) ↔ (∀ ε > (0 : ℝ), ∃ u : U, c - ε ≤ a + L u) := by
  constructor
  · rintro ⟨u, hu⟩ ε _
    exact ⟨u, by linarith⟩
  · intro happrox
    by_cases hL : L = 0
    · refine ⟨0, ?_⟩
      simp only [hL, zero_apply, add_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨u, hu⟩ := happrox ε hε
      simp only [hL, zero_apply, add_zero] at hu
      linarith
    · obtain ⟨w, hw⟩ : ∃ w : U, L w ≠ 0 := by
        by_contra hall; push Not at hall; exact hL (ContinuousLinearMap.ext hall)
      refine ⟨((c - a) / L w) • w, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
      linarith

/-- Algebraic characterization of `∃ u, c ≤ a + L u` for `L : U →L[ℝ] ℝ`: either `L ≠ 0` or
`c ≤ a`. -/
theorem sup_affine_ge_iff_ne_zero_or_ge {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : U →L[ℝ] ℝ) (a c : ℝ) :
    (∃ u : U, c ≤ a + L u) ↔ L ≠ 0 ∨ c ≤ a := by
  constructor
  · rintro ⟨u, hu⟩
    by_cases hL : L = 0
    · right; simp only [hL, zero_apply, add_zero] at hu; exact hu
    · exact Or.inl hL
  · rintro (hL | hca)
    · obtain ⟨w, hw⟩ : ∃ w : U, L w ≠ 0 := by
        by_contra hall; push Not at hall; exact hL (ContinuousLinearMap.ext hall)
      refine ⟨((c - a) / L w) • w, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
      linarith
    · exact ⟨0, by simp [hca]⟩

/-- Admissible control inputs `u ∈ EuclideanSpace ℝ (Fin m)` satisfying the ZCBF inequality
`-α (h x) ≤ fderiv ℝ h x (f x + g x u)` at `x : E`. -/
def zcbfAdmissibleControls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (f : E → E) (g : E → (EuclideanSpace ℝ (Fin m) →L[ℝ] E))
    (h : E → ℝ) (α : ℝ → ℝ) (x : E) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | -α (h x) ≤ fderiv ℝ h x (f x + g x u)}

/-- Definitional equality for `zcbfAdmissibleControls`. -/
theorem zcbfAdmissibleControls_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (f : E → E) (g : E → (EuclideanSpace ℝ (Fin m) →L[ℝ] E))
    (h : E → ℝ) (α : ℝ → ℝ) (x : E) :
    zcbfAdmissibleControls f g h α x = {u | -α (h x) ≤ fderiv ℝ h x (f x + g x u)} := rfl

/-- Membership characterization for `zcbfAdmissibleControls`. -/
@[simp, grind =]
theorem mem_zcbfAdmissibleControls_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → E} {g : E → (EuclideanSpace ℝ (Fin m) →L[ℝ] E)}
    {h : E → ℝ} {α : ℝ → ℝ} {x : E} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ zcbfAdmissibleControls f g h α x ↔ -α (h x) ≤ fderiv ℝ h x (f x + g x u) := Iff.rfl

/-- `zcbfAdmissibleControls f g h α x` is convex at every `x : E`. -/
theorem convex_zcbfAdmissibleControls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (f : E → E) (g : E → (EuclideanSpace ℝ (Fin m) →L[ℝ] E))
    (h : E → ℝ) (α : ℝ → ℝ) (x : E) :
    Convex ℝ (zcbfAdmissibleControls f g h α x) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_zcbfAdmissibleControls_iff, fderiv_apply_controlAffine] at hu₁ hu₂ ⊢
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hlin : (a + b) * lieDeriv h f x = a * lieDeriv h f x + b * lieDeriv h f x := add_mul a b _
  rw [hab, one_mul] at hlin
  have h1 := mul_le_mul_of_nonneg_left hu₁ ha
  have h2 := mul_le_mul_of_nonneg_left hu₂ hb
  have hrhs : a * (-α (h x)) + b * (-α (h x)) = -α (h x) := by rw [← add_mul, hab, one_mul]
  linarith

/-- A continuously differentiable function `h` on `χ` is a **Zeroing Control Barrier Function
(ZCBF)** for `S = zeroSuperlevelSet χ h` with respect to $\dot{x} = f(x) + g(x) u$ if there
exists an extended class $\mathcal{K}_\infty$ function `α` such that for every `x ∈ S`, some
control `u ∈ EuclideanSpace ℝ (Fin m)` satisfies `-α (h x) ≤ fderiv ℝ h x (f x + g x u)`. -/
def IsZeroingControlBarrierFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (f : E → E) (g : E → (EuclideanSpace ℝ (Fin m) →L[ℝ] E))
    (χ S : Set E) (h : E → ℝ) (α : ℝ → ℝ) : Prop :=
  S = zeroSuperlevelSet χ h ∧
    (∀ x ∈ χ, DifferentiableAt ℝ h x) ∧
    ContinuousOn (fderiv ℝ h) χ ∧
    IsExtendedClassKInf α ∧
    ∀ x ∈ S, ∃ u : EuclideanSpace ℝ (Fin m), -α (h x) ≤ fderiv ℝ h x (f x + g x u)

/-- Definitional equality for `IsZeroingControlBarrierFunction`. -/
theorem isZeroingControlBarrierFunction_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (f : E → E) (g : E → (EuclideanSpace ℝ (Fin m) →L[ℝ] E))
    (χ S : Set E) (h : E → ℝ) (α : ℝ → ℝ) :
    IsZeroingControlBarrierFunction f g χ S h α =
      (S = zeroSuperlevelSet χ h ∧
        (∀ x ∈ χ, DifferentiableAt ℝ h x) ∧
        ContinuousOn (fderiv ℝ h) χ ∧
        IsExtendedClassKInf α ∧
        ∀ x ∈ S, ∃ u : EuclideanSpace ℝ (Fin m), -α (h x) ≤ fderiv ℝ h x (f x + g x u)) := rfl

/-- Characterization of `IsZeroingControlBarrierFunction`. -/
@[grind =]
theorem isZeroingControlBarrierFunction_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → E} {g : E → (EuclideanSpace ℝ (Fin m) →L[ℝ] E)}
    {χ S : Set E} {h : E → ℝ} {α : ℝ → ℝ} :
    IsZeroingControlBarrierFunction f g χ S h α ↔
      S = zeroSuperlevelSet χ h ∧
        (∀ x ∈ χ, DifferentiableAt ℝ h x) ∧
        ContinuousOn (fderiv ℝ h) χ ∧
        IsExtendedClassKInf α ∧
        ∀ x ∈ S, ∃ u : EuclideanSpace ℝ (Fin m), -α (h x) ≤ fderiv ℝ h x (f x + g x u) := Iff.rfl

/-- Lie-derivative characterization of the ZCBF pointwise feasibility condition. -/
theorem zcbf_feasible_iff_lieDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (f : E → E) (g : E → (EuclideanSpace ℝ (Fin m) →L[ℝ] E))
    (h : E → ℝ) (α : ℝ → ℝ) (x : E) :
    (∃ u : EuclideanSpace ℝ (Fin m), -α (h x) ≤ fderiv ℝ h x (f x + g x u)) ↔
      (lieDerivControl h g x ≠ 0 ∨ -α (h x) ≤ lieDeriv h f x) := by
  simp_rw [fderiv_apply_controlAffine]
  exact sup_affine_ge_iff_ne_zero_or_ge (lieDerivControl h g x) (lieDeriv h f x) (-α (h x))

/-- Approximate-supremum characterization of the ZCBF pointwise feasibility condition, avoiding
unbounded supremum totalization. -/
theorem zcbf_feasible_iff_approx_sup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (f : E → E) (g : E → (EuclideanSpace ℝ (Fin m) →L[ℝ] E))
    (h : E → ℝ) (α : ℝ → ℝ) (x : E) :
    (∃ u : EuclideanSpace ℝ (Fin m), -α (h x) ≤ fderiv ℝ h x (f x + g x u)) ↔
      (∀ ε > (0 : ℝ), ∃ u : EuclideanSpace ℝ (Fin m),
        -α (h x) - ε ≤ fderiv ℝ h x (f x + g x u)) := by
  simp_rw [fderiv_apply_controlAffine]
  exact sup_affine_ge_iff_exists (lieDerivControl h g x) (lieDeriv h f x) (-α (h x))

/-- **Closed-loop ZCBF-to-ZBF synthesis**: if `h` is a ZCBF on `Set.univ` for `(f, g)` with
extended class $\mathcal{K}_\infty$ function `α`, then any feedback control law
`k : E → EuclideanSpace ℝ (Fin m)` selecting `k x ∈ zcbfAdmissibleControls f g h α x` on `S`
renders `h` a Zeroing Barrier Function for $\dot{x} = f(x) + g(x) k(x)$. -/
theorem isZeroingBarrierFunction_closedLoop_of_zcbf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {f : E → E} {g : E → (EuclideanSpace ℝ (Fin m) →L[ℝ] E)}
    {S : Set E} {h : E → ℝ} {α : ℝ → ℝ}
    (hzcbf : IsZeroingControlBarrierFunction f g Set.univ S h α)
    {k : E → EuclideanSpace ℝ (Fin m)}
    (hk : ∀ x ∈ S, k x ∈ zcbfAdmissibleControls f g h α x) :
    IsZeroingBarrierFunction (fun x ↦ f x + g x (k x)) S h α := by
  obtain ⟨_, hdiff, hcont_fd, hα, _⟩ := hzcbf
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x ↦ hdiff x trivial, continuousOn_univ.mp hcont_fd⟩,
    hα.isExtendedClassK, fun x hx ↦ ?_⟩
  have hkx := mem_zcbfAdmissibleControls_iff.mp (hk x hx)
  dsimp only
  linarith

end BarrierFunctions

/-! ### 7. Concrete Planar Benchmark Witness on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitness

/-- Planar circular obstacle barrier function $h_o(x) = \|x\|^2 - 1$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarObstacleBarrier (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖ ^ 2 - 1

/-- Definitional equality for `planarObstacleBarrier`. -/
theorem planarObstacleBarrier_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarObstacleBarrier x = ‖x‖ ^ 2 - 1 := rfl

/-- `planarObstacleBarrier` is $C^1$-smooth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_planarObstacleBarrier : ContDiff ℝ 1 planarObstacleBarrier :=
  (contDiff_norm_sq ℝ).sub contDiff_const

/-- `planarObstacleBarrier` is convex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_planarObstacleBarrier : ConvexOn ℝ Set.univ planarObstacleBarrier := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [planarObstacleBarrier_def, smul_eq_mul]
  have hnorm_conv : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_conv 2
  have hlin : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hdiff : (a * ‖x‖ + b * ‖y‖) ^ 2 - (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) =
        -(a * b * (‖x‖ - ‖y‖) ^ 2) := by
      calc (a * ‖x‖ + b * ‖y‖) ^ 2 - (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2)
          = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) -
              a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
        _ = -(a * b * (‖x‖ - ‖y‖) ^ 2) := by rw [hab, one_mul]; ring
    have hnn : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
    linarith
  have hconst : a * (1 : ℝ) + b * 1 = 1 := by linarith
  linarith

/-- Explicit Fréchet derivative of `planarObstacleBarrier` at `x`: `2 • innerSL ℝ x`. -/
theorem fderiv_planarObstacleBarrier (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ planarObstacleBarrier x = 2 • innerSL ℝ x :=
  ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1 : ℝ)).fderiv

/-- `fderiv ℝ planarObstacleBarrier x ≠ 0` whenever `planarObstacleBarrier x = 0` (`‖x‖ = 1`). -/
theorem fderiv_planarObstacleBarrier_ne_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : planarObstacleBarrier x = 0) :
    fderiv ℝ planarObstacleBarrier x ≠ 0 := by
  intro h0
  have hev := DFunLike.congr_fun h0 x
  rw [fderiv_planarObstacleBarrier, smul_apply, zero_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat] at hev
  have hnorm_sq : ‖x‖ ^ 2 = 1 := by linarith [show ‖x‖ ^ 2 - 1 = 0 from hx]
  linarith

/-- Safe set, interior, and frontier identities for `planarObstacleBarrier` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem planarObstacle_sets :
    zeroSuperlevelSet Set.univ planarObstacleBarrier =
        {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖x‖} ∧
      interior (zeroSuperlevelSet Set.univ planarObstacleBarrier) =
        safeSetInterior Set.univ planarObstacleBarrier ∧
      frontier (zeroSuperlevelSet Set.univ planarObstacleBarrier) =
        safeSetBoundary Set.univ planarObstacleBarrier := by
  have hset : zeroSuperlevelSet Set.univ planarObstacleBarrier =
      {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖x‖} := by
    ext x
    simp only [mem_zeroSuperlevelSet_iff, mem_univ, true_and, planarObstacleBarrier_def,
      sub_nonneg, mem_ofPred_eq]
    exact ⟨fun h1 ↦ by nlinarith [norm_nonneg x], fun h1 ↦ by nlinarith⟩
  have hdiff : Differentiable ℝ planarObstacleBarrier :=
    contDiff_planarObstacleBarrier.differentiable one_ne_zero
  exact ⟨hset,
    interior_zeroSuperlevelSet_eq isOpen_univ hdiff.continuous.continuousOn
      (fun x _ hx ↦ ⟨hdiff x, fderiv_planarObstacleBarrier_ne_zero hx⟩),
    frontier_zeroSuperlevelSet_univ hdiff.continuous
      (fun x hx ↦ ⟨hdiff x, fderiv_planarObstacleBarrier_ne_zero hx⟩)⟩

/-- Planar ZBF and positive-invariance witness: for `f x = x`, `planarObstacleBarrier` is a
convex ZBF on `S = zeroSuperlevelSet Set.univ planarObstacleBarrier` and `S` is positively
invariant. -/
theorem planarObstacle_zbf_and_invariant :
    let S := zeroSuperlevelSet Set.univ planarObstacleBarrier
    IsConvexZeroingBarrierFunction id S planarObstacleBarrier id ∧
      IsPositivelyInvariant id S := by
  dsimp only
  have hzbf : IsConvexZeroingBarrierFunction id
      (zeroSuperlevelSet Set.univ planarObstacleBarrier) planarObstacleBarrier id := by
    refine ⟨convexOn_planarObstacleBarrier, contDiff_planarObstacleBarrier,
      id_isExtendedClassKInf.isExtendedClassK, fun x hx ↦ ?_⟩
    rw [fderiv_planarObstacleBarrier, smul_apply, id_eq, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat, planarObstacleBarrier_def, id_eq]
    have h1 : 0 ≤ ‖x‖ ^ 2 - 1 := hx.2
    linarith [sq_nonneg ‖x‖]
  exact ⟨hzbf, isPositivelyInvariant_of_convex_zbf LipschitzWith.id hzbf⟩

/-- Planar ZCBF feasibility witness: for $\dot{x} = -2 x + 0.8 u$ and circular obstacle barrier
$h_o(x) = \|x\|^2 - 1$, `planarObstacleBarrier` is a ZCBF with `α = id`. -/
theorem planarObstacle_zcbf :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (-2 : ℝ) • x
    let g : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ (0.8 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let S := zeroSuperlevelSet Set.univ planarObstacleBarrier
    IsZeroingControlBarrierFunction f g Set.univ S planarObstacleBarrier id := by
  dsimp only
  have hdiff : Differentiable ℝ planarObstacleBarrier :=
    contDiff_planarObstacleBarrier.differentiable one_ne_zero
  refine ⟨rfl, fun x _ ↦ hdiff x,
    (contDiff_planarObstacleBarrier.continuous_fderiv one_ne_zero).continuousOn,
    id_isExtendedClassKInf, fun x hx ↦ ?_⟩
  refine ⟨(3 : ℝ) • x, ?_⟩
  rw [fderiv_planarObstacleBarrier, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat, id_eq, planarObstacleBarrier_def]
  have hvec : (-2 : ℝ) • x +
      ((0.8 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ((3 : ℝ) • x) =
      (0.4 : ℝ) • x := by
    rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← add_smul]
    norm_num
  rw [hvec, inner_smul_right, real_inner_self_eq_norm_sq]
  have h1 : 0 ≤ ‖x‖ ^ 2 - 1 := hx.2
  linarith [sq_nonneg ‖x‖]

end PlanarWitness

end Papers.arxiv_2309_05533
