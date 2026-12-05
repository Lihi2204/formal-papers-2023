module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlu Li, Li Cheng, Lishan Liu, Linsen Xie,
   "Directional Differentiability of the Metric Projection Operator in Hilbert Spaces and
   Hilbertian Bochner Spaces", arXiv:2310.16254v1, https://arxiv.org/abs/2310.16254v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Normed.Group.Basic

/-!
# Metric Projection and Gateaux Directional Differentiability: Core Definitions

Core definitions and fundamental properties for the formalization of
Jinlu Li, Li Cheng, Lishan Liu, and Linsen Xie,
*Directional Differentiability of the Metric Projection Operator in Hilbert Spaces and
Hilbertian Bochner Spaces* (`arXiv:2310.16254`, Sections 1–4):

* `Papers.«arxiv-2310.16254».metricProj`: metric projection `P_C : H → H` onto a nonempty closed
  convex subset `C` of a real Hilbert space `H`, together with Proposition 1.1 (`(1.4)`–`(1.8)`).
* `Papers.«arxiv-2310.16254».HasGateauxDirDerivAt`, `gateauxDirDeriv`,
  `IsGateauxDirDifferentiableAt`, `IsGateauxDirDifferentiableOn`: Gateaux directional
  differentiability (`Definition 3.1`, `(3.1)`–`(3.3)`).
* `Papers.«arxiv-2310.16254».internalPoints`, `cuticlePoints`, `IsConvexConeAt`, `dualConeAt`:
  internal and cuticle points (`Definition 2.1`) and convex cones and dual cones
  (`Definitions 2.2–2.3`).
* `Papers.«arxiv-2310.16254».outwardDirs`, `inwardDirs`: outward and inward direction sets
  `x_{(c,r)}^\uparrow` and `x_{(c,r)}^\downarrow` at a sphere point (`Section 4`).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2310_16254

section MetricProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The metric projection `P_C : H → H` onto a nonempty closed convex subset `C` of a real
Hilbert space `H`, selecting the unique nearest point in `C` via the Hilbert projection theorem
(`(1.4)`). -/
@[expose] noncomputable def metricProj (C : Set H) (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) (x : H) : H :=
  (exists_norm_eq_iInf_of_complete_convex hCne hCcl.isComplete hCcvx x).choose

lemma metricProj_def (C : Set H) (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) (x : H) :
    metricProj C hCne hCcl hCcvx x =
      (exists_norm_eq_iInf_of_complete_convex hCne hCcl.isComplete hCcvx x).choose :=
  rfl

/-- `P_C x` belongs to `C`. -/
@[simp]
theorem metricProj_mem {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) (x : H) :
    metricProj C hCne hCcl hCcvx x ∈ C :=
  (exists_norm_eq_iInf_of_complete_convex hCne hCcl.isComplete hCcvx x).choose_spec.1

/-- `P_C x` attains the infimum distance `⨅ z : C, ‖x - z‖`. -/
theorem norm_sub_metricProj_eq_iInf {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) (x : H) :
    ‖x - metricProj C hCne hCcl hCcvx x‖ = ⨅ z : C, ‖x - z.1‖ :=
  (exists_norm_eq_iInf_of_complete_convex hCne hCcl.isComplete hCcvx x).choose_spec.2

/-- Best approximation inequality (`(1.4)`): `‖x - P_C x‖ ≤ ‖x - z‖` for all `z ∈ C`. -/
theorem norm_sub_metricProj_le {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) (x : H) {z : H} (hz : z ∈ C) :
    ‖x - metricProj C hCne hCcl hCcvx x‖ ≤ ‖x - z‖ := by
  rw [norm_sub_metricProj_eq_iInf]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨z, hz⟩ : C)

/-- **Proposition 1.1(ii)** (Basic variational principle, `(1.5)`): for `x ∈ H` and `u ∈ C`,
`u = P_C x` if and only if `⟪x - u, u - z⟫_ℝ ≥ 0` for all `z ∈ C`. -/
theorem eq_metricProj_iff_inner_ge_zero {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {x u : H} (hu : u ∈ C) :
    u = metricProj C hCne hCcl hCcvx x ↔ ∀ z ∈ C, 0 ≤ ⟪x - u, u - z⟫_ℝ := by
  have h1 (v : H) (hv : v ∈ C) : (‖x - v‖ = ⨅ w : C, ‖x - w.1‖) ↔ ∀ z ∈ C, ⟪x - v, z - v⟫_ℝ ≤ 0 :=
    norm_eq_iInf_iff_real_inner_le_zero hCcvx hv
  have h2 (v : H) : (∀ z ∈ C, ⟪x - v, z - v⟫_ℝ ≤ 0) ↔ ∀ z ∈ C, 0 ≤ ⟪x - v, v - z⟫_ℝ := by
    refine forall₂_congr fun z _ => ?_
    have hneg : ⟪x - v, v - z⟫_ℝ = -⟪x - v, z - v⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [hneg]
    exact neg_nonneg.symm
  constructor
  · rintro rfl
    exact (h2 _).mp ((h1 _ hu).mp (norm_sub_metricProj_eq_iInf hCne hCcl hCcvx x))
  · intro hge
    set p := metricProj C hCne hCcl hCcvx x
    have hp : p ∈ C := metricProj_mem hCne hCcl hCcvx x
    have hp_ge : ∀ z ∈ C, 0 ≤ ⟪x - p, p - z⟫_ℝ := by
      rw [← h2, ← h1 p hp]
      exact norm_sub_metricProj_eq_iInf hCne hCcl hCcvx x
    have h_up : 0 ≤ ⟪x - u, u - p⟫_ℝ := hge p hp
    have h_pu : 0 ≤ ⟪x - p, p - u⟫_ℝ := hp_ge u hu
    have h_sq : ⟪u - p, u - p⟫_ℝ ≤ 0 := by
      have hid : ⟪x - u, u - p⟫_ℝ + ⟪x - p, p - u⟫_ℝ = -⟪u - p, u - p⟫_ℝ := by
        have hsub : p - u = -(u - p) := (neg_sub u p).symm
        rw [hsub, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
        have hx : x - u - (x - p) = p - u := by abel
        rw [hx, hsub, inner_neg_left]
      linarith
    exact sub_eq_zero.mp (real_inner_self_nonpos.mp h_sq)

/-- **Proposition 1.1(i)**: `C` is a Chebyshev set, i.e., `P_C x` is the unique point in `C`
minimizing the distance to `x`. -/
theorem metricProj_unique {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {x u : H} (hu : u ∈ C)
    (hmin : ∀ z ∈ C, ‖x - u‖ ≤ ‖x - z‖) :
    u = metricProj C hCne hCcl hCcvx x := by
  have : Nonempty C := hCne.to_subtype
  rw [eq_metricProj_iff_inner_ge_zero hCne hCcl hCcvx hu]
  have hinf : ‖x - u‖ = ⨅ w : C, ‖x - w.1‖ := by
    apply le_antisymm
    · exact le_ciInf fun w => hmin w.1 w.2
    · exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨u, hu⟩ : C)
  have hle := (norm_eq_iInf_iff_real_inner_le_zero hCcvx hu).mp hinf
  intro z hz
  have hneg : ⟪x - u, u - z⟫_ℝ = -⟪x - u, z - u⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [hneg]
  exact neg_nonneg.mpr (hle z hz)

/-- **Proposition 1.1(iii)** (repaired `(1.6)`): for `x ∈ H` and `u ∈ C`, `u = P_C x` if and only
if `⟪x - u, x - z⟫_ℝ ≥ ‖x - u‖ ^ 2` for all `z ∈ C`. -/
theorem eq_metricProj_iff_inner_ge_sq {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {x u : H} (hu : u ∈ C) :
    u = metricProj C hCne hCcl hCcvx x ↔ ∀ z ∈ C, ‖x - u‖ ^ 2 ≤ ⟪x - u, x - z⟫_ℝ := by
  rw [eq_metricProj_iff_inner_ge_zero hCne hCcl hCcvx hu]
  refine forall₂_congr fun z _ => ?_
  have hid : ⟪x - u, x - z⟫_ℝ = ‖x - u‖ ^ 2 + ⟪x - u, u - z⟫_ℝ := by
    have hsplit : x - z = (x - u) + (u - z) := by abel
    rw [hsplit, inner_add_right, real_inner_self_eq_norm_sq]
  rw [hid]
  exact (le_add_iff_nonneg_right (‖x - u‖ ^ 2)).symm

/-- Variational inequality applied at `P_C x`: `0 ≤ ⟪x - P_C x, P_C x - z⟫_ℝ` for all `z ∈ C`. -/
theorem inner_sub_metricProj_ge_zero {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) (x : H) {z : H} (hz : z ∈ C) :
    0 ≤ ⟪x - metricProj C hCne hCcl hCcvx x, metricProj C hCne hCcl hCcvx x - z⟫_ℝ :=
  (eq_metricProj_iff_inner_ge_zero hCne hCcl hCcvx (metricProj_mem hCne hCcl hCcvx x)).mp rfl z hz

/-- `P_C x = x` if and only if `x ∈ C`. -/
@[simp]
theorem metricProj_eq_self_iff {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {x : H} :
    metricProj C hCne hCcl hCcvx x = x ↔ x ∈ C := by
  refine ⟨fun h => h ▸ metricProj_mem hCne hCcl hCcvx x, fun hx => ?_⟩
  symm
  rw [eq_metricProj_iff_inner_ge_zero hCne hCcl hCcvx hx]
  intro z _
  simp

/-- If `x ∈ C`, then `P_C x = x`. -/
theorem metricProj_of_mem {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) {x : H} (hx : x ∈ C) :
    metricProj C hCne hCcl hCcvx x = x :=
  (metricProj_eq_self_iff hCne hCcl hCcvx).mpr hx

/-- **Proposition 1.1(iv)** (Strong monotonicity of `P_C`, `(1.7)`):
`‖P_C x - P_C y‖ ^ 2 ≤ ⟪P_C x - P_C y, x - y⟫_ℝ`. -/
theorem metricProj_strongly_monotone {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) (x y : H) :
    ‖metricProj C hCne hCcl hCcvx x - metricProj C hCne hCcl hCcvx y‖ ^ 2 ≤
      ⟪metricProj C hCne hCcl hCcvx x - metricProj C hCne hCcl hCcvx y, x - y⟫_ℝ := by
  set px := metricProj C hCne hCcl hCcvx x
  set py := metricProj C hCne hCcl hCcvx y
  have h1 : 0 ≤ ⟪x - px, px - py⟫_ℝ :=
    inner_sub_metricProj_ge_zero hCne hCcl hCcvx x (metricProj_mem hCne hCcl hCcvx y)
  have h2 : 0 ≤ ⟪y - py, py - px⟫_ℝ :=
    inner_sub_metricProj_ge_zero hCne hCcl hCcvx y (metricProj_mem hCne hCcl hCcvx x)
  have hsum : 0 ≤ ⟪x - px, px - py⟫_ℝ + ⟪y - py, py - px⟫_ℝ := add_nonneg h1 h2
  have hid : ⟪x - px, px - py⟫_ℝ + ⟪y - py, py - px⟫_ℝ =
      ⟪px - py, x - y⟫_ℝ - ‖px - py‖ ^ 2 := by
    have hsub : py - px = -(px - py) := (neg_sub px py).symm
    rw [hsub, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, real_inner_comm]
    have hsplit : (x - px) - (y - py) = (x - y) - (px - py) := by abel
    rw [hsplit, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- **Proposition 1.1(v)** (Nonexpansiveness of `P_C`, `(1.8)`):
`‖P_C x - P_C y‖ ≤ ‖x - y‖`. -/
theorem metricProj_nonexpansive {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) (x y : H) :
    ‖metricProj C hCne hCcl hCcvx x - metricProj C hCne hCcl hCcvx y‖ ≤ ‖x - y‖ := by
  set d := ‖metricProj C hCne hCcl hCcvx x - metricProj C hCne hCcl hCcvx y‖
  by_cases hd : d = 0
  · rw [hd]; exact norm_nonneg _
  · have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
    have hsm := metricProj_strongly_monotone hCne hCcl hCcvx x y
    have hcs : ⟪metricProj C hCne hCcl hCcvx x - metricProj C hCne hCcl hCcvx y, x - y⟫_ℝ ≤
        d * ‖x - y‖ := real_inner_le_norm _ _
    have hsq : d * d ≤ d * ‖x - y‖ := by
      calc d * d = d ^ 2 := (sq d).symm
        _ ≤ ⟪metricProj C hCne hCcl hCcvx x - metricProj C hCne hCcl hCcvx y, x - y⟫_ℝ := hsm
        _ ≤ d * ‖x - y‖ := hcs
    exact le_of_mul_le_mul_left hsq hd_pos

/-- **Proposition 1.1(v)** (Strict nonexpansiveness dichotomy):
for all `x, y ∈ H`, either `‖P_C x - P_C y‖ < ‖x - y‖` or `P_C x - P_C y = x - y`. -/
theorem metricProj_strict_nonexpansive {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) (x y : H) :
    ‖metricProj C hCne hCcl hCcvx x - metricProj C hCne hCcl hCcvx y‖ < ‖x - y‖ ∨
      metricProj C hCne hCcl hCcvx x - metricProj C hCne hCcl hCcvx y = x - y := by
  set px := metricProj C hCne hCcl hCcvx x
  set py := metricProj C hCne hCcl hCcvx y
  rcases lt_or_eq_of_le (metricProj_nonexpansive hCne hCcl hCcvx x y) with hlt | heq
  · exact Or.inl hlt
  · right
    have hsm := metricProj_strongly_monotone hCne hCcl hCcvx x y
    have hdiff_sq : ‖(x - y) - (px - py)‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, ← heq, real_inner_comm]
      linarith
    have hzero : (x - y) - (px - py) = 0 := by
      apply norm_le_zero_iff.mp
      nlinarith [norm_nonneg ((x - y) - (px - py))]
    exact (sub_eq_zero.mp hzero).symm

/-- Continuity of `P_C` (1-Lipschitz). -/
theorem continuous_metricProj {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) :
    Continuous (metricProj C hCne hCcl hCcvx) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  exact lt_of_le_of_lt (metricProj_nonexpansive hCne hCcl hCcvx y x) hy

/-- **Proposition 1.1(vi)**: the distance function `x ↦ ‖x - P_C x‖` is continuous on `H`. -/
theorem continuous_dist_metricProj {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) :
    Continuous fun x : H => ‖x - metricProj C hCne hCcl hCcvx x‖ :=
  (continuous_id.sub (continuous_metricProj hCne hCcl hCcvx)).norm

/-- Agreement of `metricProj (D : Set H)` with Mathlib's `Submodule.starProjection` on a
complete submodule `D : Submodule ℝ H`. -/
theorem metricProj_submodule_eq_starProjection (D : Submodule ℝ H) [CompleteSpace D]
    (hDcl : IsClosed (D : Set H)) (x : H) :
    metricProj (D : Set H) ⟨0, D.zero_mem⟩ hDcl D.convex x = D.starProjection x := by
  symm
  rw [eq_metricProj_iff_inner_ge_zero ⟨0, D.zero_mem⟩ hDcl D.convex (D.starProjection_apply_mem x)]
  intro z hz
  have horth : ⟪x - D.starProjection x, D.starProjection x - z⟫_ℝ = 0 :=
    D.starProjection_inner_eq_zero x (D.starProjection x - z)
      (D.sub_mem (D.starProjection_apply_mem x) hz)
  exact le_of_eq horth.symm

end MetricProjection

section Gateaux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Definition 3.1** (`(3.1)`–`(3.2)`): `f : H → H` has Gateaux directional derivative `w` at
`x` along direction `v`, meaning `lim_{t ↓ 0} t⁻¹ • (f (x + t • v) - f x) = w`. -/
@[expose] def HasGateauxDirDerivAt (f : H → H) (x v w : H) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • v) - f x)) (nhdsWithin 0 (Ioi 0)) (nhds w)

lemma HasGateauxDirDerivAt_def (f : H → H) (x v w : H) :
    HasGateauxDirDerivAt f x v w ↔
      Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • v) - f x)) (nhdsWithin 0 (Ioi 0)) (nhds w) :=
  Iff.rfl

/-- The Gateaux directional derivative `f'(x; v)` (`(3.2)`), defined as the limit along `t ↓ 0`. -/
@[expose] noncomputable def gateauxDirDeriv (f : H → H) (x v : H) : H :=
  limUnder (nhdsWithin (0 : ℝ) (Ioi 0)) (fun t : ℝ => t⁻¹ • (f (x + t • v) - f x))

lemma gateauxDirDeriv_def (f : H → H) (x v : H) :
    gateauxDirDeriv f x v =
      limUnder (nhdsWithin (0 : ℝ) (Ioi 0)) (fun t : ℝ => t⁻¹ • (f (x + t • v) - f x)) :=
  rfl

/-- **Definition 3.1** (`(3.3)`): `f : H → H` is Gateaux directionally differentiable at `x`
if a directional derivative exists along every nonzero direction `v ≠ 0`. -/
@[expose] def IsGateauxDirDifferentiableAt (f : H → H) (x : H) : Prop :=
  ∀ v : H, v ≠ 0 → ∃ w : H, HasGateauxDirDerivAt f x v w

lemma IsGateauxDirDifferentiableAt_def (f : H → H) (x : H) :
    IsGateauxDirDifferentiableAt f x ↔ ∀ v : H, v ≠ 0 → ∃ w : H, HasGateauxDirDerivAt f x v w :=
  Iff.rfl

/-- **Definition 3.1**: `f : H → H` is Gateaux directionally differentiable on `A ⊆ H`. -/
@[expose] def IsGateauxDirDifferentiableOn (f : H → H) (A : Set H) : Prop :=
  ∀ x ∈ A, IsGateauxDirDifferentiableAt f x

lemma IsGateauxDirDifferentiableOn_def (f : H → H) (A : Set H) :
    IsGateauxDirDifferentiableOn f A ↔ ∀ x ∈ A, IsGateauxDirDifferentiableAt f x :=
  Iff.rfl

theorem HasGateauxDirDerivAt.gateauxDirDeriv_eq {f : H → H} {x v w : H}
    (h : HasGateauxDirDerivAt f x v w) :
    gateauxDirDeriv f x v = w :=
  h.limUnder_eq

theorem HasGateauxDirDerivAt.unique {f : H → H} {x v w₁ w₂ : H}
    (h₁ : HasGateauxDirDerivAt f x v w₁) (h₂ : HasGateauxDirDerivAt f x v w₂) :
    w₁ = w₂ :=
  tendsto_nhds_unique h₁ h₂

theorem hasGateauxDirDerivAt_of_eventually_eq {f : H → H} {x v w : H}
    (h : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), f (x + t • v) - f x = t • w) :
    HasGateauxDirDerivAt f x v w := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
  have hne : t ≠ 0 := ne_of_gt ht0
  rw [ht, smul_smul, inv_mul_cancel₀ hne, one_smul]

theorem hasGateauxDirDerivAt_of_eventually_const {f : H → H} {x v : H}
    (h : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), f (x + t • v) = f x) :
    HasGateauxDirDerivAt f x v 0 := by
  apply hasGateauxDirDerivAt_of_eventually_eq
  filter_upwards [h] with t ht
  simp [ht]

theorem hasGateauxDirDerivAt_of_eventually_id {f : H → H} {x v : H} (hfx : f x = x)
    (h : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), f (x + t • v) = x + t • v) :
    HasGateauxDirDerivAt f x v v := by
  apply hasGateauxDirDerivAt_of_eventually_eq
  filter_upwards [h] with t ht
  rw [ht, hfx, add_sub_cancel_left]

end Gateaux

section ConesAndPoints

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Complete

variable [CompleteSpace H]

/-- **Definition 2.1(i)**: the set `𝕀(C)` of internal points of `C`, consisting of `y ∈ C`
whose metric projection fiber `P_C⁻¹(y)` is the singleton `{y}`. -/
@[expose] def internalPoints (C : Set H) (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) : Set H :=
  {y ∈ C | metricProj C hCne hCcl hCcvx ⁻¹' {y} = {y}}

lemma internalPoints_def (C : Set H) (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) :
    internalPoints C hCne hCcl hCcvx = {y ∈ C | metricProj C hCne hCcl hCcvx ⁻¹' {y} = {y}} :=
  rfl

/-- **Definition 2.1(ii)**: the set `ℂ(C)` of cuticle points of `C`, consisting of `y ∈ C`
whose metric projection fiber `P_C⁻¹(y)` properly contains `{y}`. -/
@[expose] def cuticlePoints (C : Set H) (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) : Set H :=
  {y ∈ C | metricProj C hCne hCcl hCcvx ⁻¹' {y} ≠ {y}}

lemma cuticlePoints_def (C : Set H) (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) :
    cuticlePoints C hCne hCcl hCcvx = {y ∈ C | metricProj C hCne hCcl hCcvx ⁻¹' {y} ≠ {y}} :=
  rfl

end Complete

/-- A subset `K ⊆ H` is a cone with vertex at `v ∈ H` if `v ∈ K` and `v + t • (z - v) ∈ K` for
all `z ∈ K` and `t ≥ 0`. -/
@[expose] def IsConeAt (v : H) (K : Set H) : Prop :=
  v ∈ K ∧ ∀ z ∈ K, ∀ t : ℝ, 0 ≤ t → v + t • (z - v) ∈ K

lemma IsConeAt_def (v : H) (K : Set H) :
    IsConeAt v K ↔ v ∈ K ∧ ∀ z ∈ K, ∀ t : ℝ, 0 ≤ t → v + t • (z - v) ∈ K :=
  Iff.rfl

/-- **Definition 2.3**: the dual cone `K^∧` of a cone `K` with vertex at `v`, defined by
`K^∧ = {x ∈ H : ∀ z ∈ K, 0 ≤ ⟪x - v, v - z⟫_ℝ}`. -/
@[expose] def dualConeAt (v : H) (K : Set H) : Set H :=
  {x : H | ∀ z ∈ K, 0 ≤ ⟪x - v, v - z⟫_ℝ}

lemma dualConeAt_def (v : H) (K : Set H) :
    dualConeAt v K = {x : H | ∀ z ∈ K, 0 ≤ ⟪x - v, v - z⟫_ℝ} :=
  rfl

/-- **Section 4**: outward direction set `x_{(c, r)}^\uparrow` at `x ∈ S(c, r)`, consisting of
nonzero `v` such that `‖(x + t • v) - c‖ ≥ r` for all sufficiently small `t > 0`. -/
@[expose] def outwardDirs (c : H) (r : ℝ) (x : H) : Set H :=
  {v : H | v ≠ 0 ∧ ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, r ≤ ‖(x + t • v) - c‖}

lemma outwardDirs_def (c : H) (r : ℝ) (x : H) :
    outwardDirs c r x = {v : H | v ≠ 0 ∧ ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, r ≤ ‖(x + t • v) - c‖} :=
  rfl

/-- **Section 4**: inward direction set `x_{(c, r)}^\downarrow` at `x ∈ S(c, r)`, consisting of
nonzero `v` such that `‖(x + t • v) - c‖ < r` for all sufficiently small `t > 0`. -/
@[expose] def inwardDirs (c : H) (r : ℝ) (x : H) : Set H :=
  {v : H | v ≠ 0 ∧ ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, ‖(x + t • v) - c‖ < r}

lemma inwardDirs_def (c : H) (r : ℝ) (x : H) :
    inwardDirs c r x = {v : H | v ≠ 0 ∧ ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, ‖(x + t • v) - c‖ < r} :=
  rfl

end ConesAndPoints

end Papers.arxiv_2310_16254
