module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Wilkinson, "Weyl Group Representation
   of Billiard Trajectories for One-dimensional Hard Sphere Dynamics", arXiv:2311.00446 (v1),
   https://arxiv.org/abs/2311.00446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
public import Papers.arxiv_2311_00446.InitialDataMeasure

/-!
# Billiard Trajectories and Billiard Flows (`arXiv:2311.00446v1`)

Formalizes Section 2.4 of Mark Wilkinson's preprint
*Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*
(`arXiv:2311.00446v1`), defining piecewise affine billiard trajectories on $\mathcal{Q}$,
$\mathcal{Q}_r$, and $\mathcal{P}_r$, left and right velocity maps, conservation of linear
momentum and kinetic energy, contact-local collisions, the two-particle semi-algebraic
uniqueness lemma (Eq. (28)), and billiard flows.

## Main declarations

* `IsPiecewiseAffine`: continuous functions $\mathbb{R} \to \mathbb{R}^N$ locally affine
  outside a finite breakpoint set, with interval-affinity and one-sided derivative lemmas.
* `hardSphereBoundary`, `orderedTableBoundary`: boundaries $\partial\mathcal{P}_r$ and
  $\partial\mathcal{Q}_r$.
* `IsBilliardTrajectory`, `orderedIsBilliardTrajectory`, `hardSphereIsBilliardTrajectory`:
  billiard trajectories on $\mathcal{Q}$, $\mathcal{Q}_r$, and $\mathcal{P}_r$.
* `velocityMap`, `rightVelocityMap`, `ConservesMomentumAndEnergy`, `IsLocalCollision`,
  `hardSphereIsLocalCollision`, `collisionTimes`, `hardSphereCollisionTimes`: velocity maps,
  conservation laws, contact locality, and collision-time sets.
* `twoParticle_collision_unique`, `twoParticle_collision_unique_reversed`: uniqueness of
  post-collisional (and sign-reversed) two-particle velocities under momentum and energy
  conservation.
* `IsBilliardFlow`, `IsHardSphereBilliardFlow`: momentum- and energy-conserving local billiard
  flows on $T\mathcal{Q}$ and $T\mathcal{P}_r$.

## Source correspondence

* Section 2.4.1, Eqs. (24)--(29): `IsPiecewiseAffine`, `IsBilliardTrajectory`,
  `velocityMap`, `ConservesMomentumAndEnergy`, `twoParticle_collision_unique`,
  `twoParticle_collision_unique_reversed`, `collisionTimes`.
* Section 2.4.2: `IsBilliardFlow`, `IsHardSphereBilliardFlow`.

## Formalization Notes

* For $N \ge 3$, global momentum and energy conservation alone permits non-colliding spheres to
  exchange velocity (`Papers/arxiv_2311_00446/Errata.lean`); `IsLocalCollision` /
  `hardSphereIsLocalCollision` capture the required contact locality.
* For flows on $T\mathcal{Q}$ and $T\mathcal{P}_r$, `IsBilliardFlow` / `IsHardSphereBilliardFlow`
  require the trajectory to match initial data on good initial data and the exceptional time
  set to lie inside `collisionTimes` (without which even a constant map or single-time
  collapse satisfies the literal prose definition).
-/

namespace Papers.arxiv_2311_00446

open scoped Topology

public section

/-- A function $X : \mathbb{R} \to \mathbb{R}^N$ is continuous piecewise affine if it is
continuous and locally affine outside a finite set of breakpoints. -/
def IsPiecewiseAffine {N : ℕ} (X : ℝ → ConfigSpace N) : Prop :=
  Continuous X ∧
    ∃ S : Finset ℝ, ∀ t ∉ S, ∃ ε > 0, ∃ x₀ v₀ : ConfigSpace N,
      ∀ s ∈ Set.Ioo (t - ε) (t + ε), X s = x₀ + s • v₀

theorem isPiecewiseAffine_def {N : ℕ} (X : ℝ → ConfigSpace N) :
    IsPiecewiseAffine X =
      (Continuous X ∧
        ∃ S : Finset ℝ, ∀ t ∉ S, ∃ ε > 0, ∃ x₀ v₀ : ConfigSpace N,
          ∀ s ∈ Set.Ioo (t - ε) (t + ε), X s = x₀ + s • v₀) := by
  rfl

private theorem mem_Ioo_of_sub_abs_lt {t u ε δ s : ℝ} (hδ : δ = ε - |u - t|)
    (hs : s ∈ Set.Ioo (u - δ) (u + δ)) : s ∈ Set.Ioo (t - ε) (t + ε) := by
  have h1 : -|u - t| ≤ u - t := neg_abs_le (u - t)
  have h2 : u - t ≤ |u - t| := le_abs_self (u - t)
  exact ⟨by linarith [hs.1, hδ], by linarith [hs.2, hδ]⟩

private theorem deriv_locally_const_on_open {N : ℕ} {X : ℝ → ConfigSpace N} {U : Set ℝ}
    (hU_pre : IsPreconnected U) (hU_ne : U.Nonempty)
    (hloc : ∀ t ∈ U, ∃ ε > 0, ∃ x₀ v₀ : ConfigSpace N,
      ∀ s ∈ Set.Ioo (t - ε) (t + ε), X s = x₀ + s • v₀) :
    ∃ v : ConfigSpace N, ∀ t ∈ U, HasDerivAt X v t := by
  obtain ⟨t₀, ht₀⟩ := hU_ne
  have hd_loc : ∀ t ∈ U, ∃ ε > 0, ∀ s ∈ Set.Ioo (t - ε) (t + ε), HasDerivAt X (deriv X t) s := by
    intro t ht
    obtain ⟨ε, hε, x₀, v₀, haff⟩ := hloc t ht
    have hderiv_s : ∀ s ∈ Set.Ioo (t - ε) (t + ε), HasDerivAt X v₀ s := by
      intro s hs
      have hlin : HasDerivAt (fun u : ℝ => x₀ + u • v₀) v₀ s := by
        simpa using (hasDerivAt_const s x₀).fun_add ((hasDerivAt_id s).smul_const v₀)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      exact haff u hu
    have ht_in : t ∈ Set.Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
    have hv₀ : deriv X t = v₀ := (hderiv_s t ht_in).deriv
    refine ⟨ε, hε, fun s hs => hv₀ ▸ hderiv_s s hs⟩
  let v := deriv X t₀
  let A : Set ℝ := {t : ℝ | ∃ ε > 0, ∀ s ∈ Set.Ioo (t - ε) (t + ε), HasDerivAt X v s}
  let B : Set ℝ := {t : ℝ | ∃ ε > 0, ∃ w : ConfigSpace N, w ≠ v ∧
    ∀ s ∈ Set.Ioo (t - ε) (t + ε), HasDerivAt X w s}
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro t ht
    obtain ⟨ε, hε, hs⟩ := ht
    refine ⟨ε, hε, fun u hu => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hu
    refine ⟨ε - |u - t|, sub_pos.mpr hu, fun s hs' =>
      hs s (mem_Ioo_of_sub_abs_lt rfl hs')⟩
  have hB_open : IsOpen B := by
    rw [Metric.isOpen_iff]
    intro t ht
    obtain ⟨ε, hε, w, hw, hs⟩ := ht
    refine ⟨ε, hε, fun u hu => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hu
    refine ⟨ε - |u - t|, sub_pos.mpr hu, w, hw, fun s hs' =>
      hs s (mem_Ioo_of_sub_abs_lt rfl hs')⟩
  have hU_sub : U ⊆ A ∪ B := by
    intro t ht
    obtain ⟨ε, hε, hs⟩ := hd_loc t ht
    by_cases heq : deriv X t = v
    · exact Or.inl ⟨ε, hε, heq ▸ hs⟩
    · exact Or.inr ⟨ε, hε, deriv X t, heq, hs⟩
  have hdisj : U ∩ (A ∩ B) = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ ⟨ε₁, hε₁, hs₁⟩ ⟨ε₂, hε₂, w, hw, hs₂⟩
    have h1 := hs₁ t ⟨by linarith, by linarith⟩
    have h2 := hs₂ t ⟨by linarith, by linarith⟩
    exact hw (h2.unique h1)
  have hU_sub_A : U ⊆ A := by
    have hnoB : U ∩ B = ∅ := by
      by_contra hne
      obtain ⟨t₁, ht₁U, ht₁B⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hsub_pre := hU_pre.subset_or_subset hA_open hB_open ?_ hU_sub
      · rcases hsub_pre with hUA | hUB
        · have : t₁ ∈ U ∩ (A ∩ B) := ⟨ht₁U, hUA ht₁U, ht₁B⟩
          rw [hdisj] at this
          exact this
        · obtain ⟨ε₀, hε₀, hs₀⟩ := hd_loc t₀ ht₀
          have ht₀A : t₀ ∈ A := ⟨ε₀, hε₀, hs₀⟩
          have : t₀ ∈ U ∩ (A ∩ B) := ⟨ht₀, ht₀A, hUB ht₀⟩
          rw [hdisj] at this
          exact this
      · rw [Set.disjoint_iff_inter_eq_empty]
        ext t
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro ⟨ε₁, hε₁, hs₁⟩ ⟨ε₂, hε₂, w, hw, hs₂⟩
        exact hw ((hs₂ t ⟨by linarith, by linarith⟩).unique
          (hs₁ t ⟨by linarith, by linarith⟩))
    intro t ht
    rcases hU_sub ht with hA | hB
    · exact hA
    · exfalso
      have : t ∈ U ∩ B := ⟨ht, hB⟩
      rw [hnoB] at this
      exact this
  refine ⟨v, fun t ht => ?_⟩
  obtain ⟨ε, hε, hs⟩ := hU_sub_A ht
  exact hs t ⟨by linarith, by linarith⟩

private theorem affine_on_open_convex {N : ℕ} {X : ℝ → ConfigSpace N} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_pre : IsPreconnected U) (hU_ne : U.Nonempty)
    (hloc : ∀ t ∈ U, ∃ ε > 0, ∃ x₀ v₀ : ConfigSpace N,
      ∀ s ∈ Set.Ioo (t - ε) (t + ε), X s = x₀ + s • v₀) :
    ∃ v : ConfigSpace N, ∀ s ∈ U, ∀ t ∈ U, X s = X t + (s - t) • v := by
  obtain ⟨v, hv⟩ := deriv_locally_const_on_open hU_pre hU_ne hloc
  let g : ℝ → ConfigSpace N := fun s => X s - s • v
  have hg_diff : DifferentiableOn ℝ g U := fun s hs =>
    ((hv s hs).differentiableAt.sub
      ((hasDerivAt_id s).smul_const v).differentiableAt).differentiableWithinAt
  have hg_zero : U.EqOn (fderiv ℝ g) 0 := by
    intro s hs
    have hgd : HasDerivAt g 0 s := by
      simpa using (hv s hs).fun_sub ((hasDerivAt_id s).smul_const v)
    simpa using hgd.hasFDerivAt.fderiv
  refine ⟨v, fun s hs t ht => ?_⟩
  have hconst : g s = g t :=
    IsOpen.is_const_of_fderiv_eq_zero hU_open hU_pre hg_diff hg_zero hs ht
  dsimp only [g] at hconst
  calc
    X s = (X s - s • v) + s • v := by abel
    _ = (X t - t • v) + s • v := by rw [hconst]
    _ = X t + (s - t) • v := by rw [sub_smul]; abel

private theorem affine_closure_on {N : ℕ} {X : ℝ → ConfigSpace N} {U s : Set ℝ}
    (hcont : Continuous X) (hU_open : IsOpen U) (hU_pre : IsPreconnected U) (hU_ne : U.Nonempty)
    {t₀ a : ℝ} (ht₀ : t₀ ∈ U) (ha : a ∈ s) (hs_sub : s ⊆ closure U)
    (hloc : ∀ t ∈ U, ∃ ε > 0, ∃ x₀ v₀ : ConfigSpace N,
      ∀ u ∈ Set.Ioo (t - ε) (t + ε), X u = x₀ + u • v₀) :
    ∃ v : ConfigSpace N, ∀ t ∈ s, X t = X a + (t - a) • v := by
  obtain ⟨v, haff⟩ := affine_on_open_convex hU_open hU_pre hU_ne hloc
  have hclosed : IsClosed {t : ℝ | X t = X t₀ + (t - t₀) • v} :=
    isClosed_eq hcont
      (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
  have hs_eq : s ⊆ {t : ℝ | X t = X t₀ + (t - t₀) • v} :=
    hs_sub.trans (hclosed.closure_subset_iff.mpr fun t ht => haff t ht t₀ ht₀)
  refine ⟨v, fun t ht => ?_⟩
  have ht' : X t = X t₀ + (t - t₀) • v := hs_eq ht
  have ha' : X a = X t₀ + (a - t₀) • v := hs_eq ha
  calc
    X t = X t₀ + (t - t₀) • v := ht'
    _ = (X t₀ + (a - t₀) • v) + ((t - a) • v) := by
        rw [add_assoc, ← add_smul]
        congr 2
        ring
    _ = X a + (t - a) • v := by rw [← ha']

/-- On any closed interval $[a, b]$ whose interior misses the breakpoint set $S$, a continuous
piecewise affine curve $X$ is affine. -/
theorem eq_affine_on_Icc_of_isPiecewiseAffine {N : ℕ} {X : ℝ → ConfigSpace N}
    (hcont : Continuous X) {S : Finset ℝ}
    (hloc : ∀ t ∉ S, ∃ ε > 0, ∃ x₀ v₀ : ConfigSpace N,
      ∀ s ∈ Set.Ioo (t - ε) (t + ε), X s = x₀ + s • v₀)
    {a b : ℝ} (hab : a < b) (hdisj : ∀ t ∈ Set.Ioo a b, t ∉ S) :
    ∃ v : ConfigSpace N, ∀ t ∈ Set.Icc a b, X t = X a + (t - a) • v :=
  affine_closure_on hcont isOpen_Ioo isPreconnected_Ioo (Set.nonempty_Ioo.mpr hab)
    (t₀ := (a + b) / 2) ⟨by linarith, by linarith⟩ (Set.left_mem_Icc.mpr (le_of_lt hab))
    (by rw [closure_Ioo (ne_of_lt hab)]) (fun t ht => hloc t (hdisj t ht))

/-- On any half-line $(-\infty, a]$ whose interior misses $S$, $X$ is affine. -/
theorem eq_affine_on_Iic_of_isPiecewiseAffine {N : ℕ} {X : ℝ → ConfigSpace N}
    (hcont : Continuous X) {S : Finset ℝ}
    (hloc : ∀ t ∉ S, ∃ ε > 0, ∃ x₀ v₀ : ConfigSpace N,
      ∀ s ∈ Set.Ioo (t - ε) (t + ε), X s = x₀ + s • v₀)
    {a : ℝ} (hdisj : ∀ t ∈ Set.Iio a, t ∉ S) :
    ∃ v : ConfigSpace N, ∀ t ∈ Set.Iic a, X t = X a + (t - a) • v :=
  affine_closure_on hcont isOpen_Iio isPreconnected_Iio ⟨a - 1, by simp⟩
    (t₀ := a - 1) (by simp) (Set.mem_Iic.mpr le_rfl) (by rw [closure_Iio])
    (fun t ht => hloc t (hdisj t ht))

/-- On any half-line $[a, \infty)$ whose interior misses $S$, $X$ is affine. -/
theorem eq_affine_on_Ici_of_isPiecewiseAffine {N : ℕ} {X : ℝ → ConfigSpace N}
    (hcont : Continuous X) {S : Finset ℝ}
    (hloc : ∀ t ∉ S, ∃ ε > 0, ∃ x₀ v₀ : ConfigSpace N,
      ∀ s ∈ Set.Ioo (t - ε) (t + ε), X s = x₀ + s • v₀)
    {a : ℝ} (hdisj : ∀ t ∈ Set.Ioi a, t ∉ S) :
    ∃ v : ConfigSpace N, ∀ t ∈ Set.Ici a, X t = X a + (t - a) • v :=
  affine_closure_on hcont isOpen_Ioi isPreconnected_Ioi ⟨a + 1, by simp⟩
    (t₀ := a + 1) (by simp) (Set.mem_Ici.mpr le_rfl) (by rw [closure_Ioi])
    (fun t ht => hloc t (hdisj t ht))

/-- The left velocity map $V(t) := \frac{d}{ds_-}\big|_{s=t} X(s)$ of a trajectory
$X : \mathbb{R} \to \mathbb{R}^N$. -/
noncomputable def velocityMap {N : ℕ} (X : ℝ → ConfigSpace N) (t : ℝ) : ConfigSpace N :=
  derivWithin X (Set.Iic t) t

/-- The right velocity map $V_+(t) := \frac{d}{ds_+}\big|_{s=t} X(s)$ of a trajectory
$X : \mathbb{R} \to \mathbb{R}^N$. -/
noncomputable def rightVelocityMap {N : ℕ} (X : ℝ → ConfigSpace N) (t : ℝ) : ConfigSpace N :=
  derivWithin X (Set.Ici t) t

theorem velocityMap_eq_of_hasDerivWithinAt {N : ℕ} {X : ℝ → ConfigSpace N}
    {v : ConfigSpace N} {t : ℝ} (h : HasDerivWithinAt X v (Set.Iic t) t) :
    velocityMap X t = v :=
  h.derivWithin (uniqueDiffWithinAt_Iic t)

theorem rightVelocityMap_eq_of_hasDerivWithinAt {N : ℕ} {X : ℝ → ConfigSpace N}
    {v : ConfigSpace N} {t : ℝ} (h : HasDerivWithinAt X v (Set.Ici t) t) :
    rightVelocityMap X t = v :=
  h.derivWithin (uniqueDiffWithinAt_Ici t)

theorem differentiableAt_of_left_eq_right {N : ℕ} {X : ℝ → ConfigSpace N} {t : ℝ}
    (hLR : IsLeftRightDiff X) (heq : velocityMap X t = rightVelocityMap X t) :
    DifferentiableAt ℝ X t := by
  rw [isLeftRightDiff_def] at hLR
  rcases hLR t with ⟨⟨vL, hvL⟩, ⟨vR, hvR⟩⟩
  have hL : vL = velocityMap X t := (velocityMap_eq_of_hasDerivWithinAt hvL).symm
  have hR : vR = rightVelocityMap X t := (rightVelocityMap_eq_of_hasDerivWithinAt hvR).symm
  have hv_eq : vR = vL := hR.trans (heq.symm.trans hL.symm)
  have hunion : HasDerivWithinAt X vL (Set.Iic t ∪ Set.Ici t) t :=
    hvL.union (hv_eq ▸ hvR)
  rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  exact hunion.differentiableAt

theorem velocityMap_eq_rightVelocityMap_of_differentiableAt {N : ℕ} {X : ℝ → ConfigSpace N}
    {t : ℝ} (hdiff : DifferentiableAt ℝ X t) :
    velocityMap X t = rightVelocityMap X t := by
  have hdL := hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iic t)
  have hdR := hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ici t)
  rw [velocityMap_eq_of_hasDerivWithinAt hdL, rightVelocityMap_eq_of_hasDerivWithinAt hdR]

theorem rightVelocityMap_congr_of_eventuallyEq {N : ℕ} {X Y : ℝ → ConfigSpace N} {t : ℝ}
    (hev : X =ᶠ[𝓝[Set.Ici t] t] Y) (ht : X t = Y t) :
    rightVelocityMap X t = rightVelocityMap Y t :=
  Filter.EventuallyEq.derivWithin_eq hev ht

/-- Topological boundary $\partial\mathcal{Q}_r := \mathcal{Q}_r \setminus \mathcal{Q}_r^\circ$
of the ordered hard sphere table. -/
def orderedTableBoundary (N : ℕ) (r : ℝ) : Set (ConfigSpace N) :=
  orderedHardSphereTable N r \ interior (orderedHardSphereTable N r)

@[simp]
theorem mem_orderedTableBoundary_iff {N : ℕ} {r : ℝ} {X : ConfigSpace N} :
    X ∈ orderedTableBoundary N r ↔
      X ∈ orderedHardSphereTable N r ∧ X ∉ interior (orderedHardSphereTable N r) := by
  rfl

/-- Contact boundary $\partial\mathcal{P}_r := \{X \in \mathcal{P}_r : \exists i \neq j,\,
|x_i - x_j| = 2r\}$ of the hard sphere table. -/
def hardSphereBoundary (N : ℕ) (r : ℝ) : Set (ConfigSpace N) :=
  {X ∈ hardSphereTable N r | ∃ i j : Fin N, i ≠ j ∧ |X i - X j| = 2 * r}

@[simp]
theorem mem_hardSphereBoundary_iff {N : ℕ} {r : ℝ} {X : ConfigSpace N} :
    X ∈ hardSphereBoundary N r ↔
      X ∈ hardSphereTable N r ∧ ∃ i j : Fin N, i ≠ j ∧ |X i - X j| = 2 * r := by
  rfl

/-- A billiard trajectory on $\mathcal{Q}$ is a continuous piecewise affine map
$X : \mathbb{R} \to \mathcal{Q}$ whose left and right derivatives exist everywhere and whose
points of non-differentiability lie in $\partial\mathcal{Q}$. -/
def IsBilliardTrajectory (N : ℕ) (X : ℝ → ConfigSpace N) : Prop :=
  IsPiecewiseAffine X ∧ IsLeftRightDiff X ∧
    (∀ t : ℝ, X t ∈ fundamentalTable N) ∧
    (∀ τ : ℝ, ¬ DifferentiableAt ℝ X τ → X τ ∈ tableBoundary N)

theorem isBilliardTrajectory_def (N : ℕ) (X : ℝ → ConfigSpace N) :
    IsBilliardTrajectory N X =
      (IsPiecewiseAffine X ∧ IsLeftRightDiff X ∧
        (∀ t : ℝ, X t ∈ fundamentalTable N) ∧
        (∀ τ : ℝ, ¬ DifferentiableAt ℝ X τ → X τ ∈ tableBoundary N)) := by
  rfl

/-- A billiard trajectory on $\mathcal{Q}_r$. -/
def orderedIsBilliardTrajectory (N : ℕ) (r : ℝ) (X : ℝ → ConfigSpace N) : Prop :=
  IsPiecewiseAffine X ∧ IsLeftRightDiff X ∧
    (∀ t : ℝ, X t ∈ orderedHardSphereTable N r) ∧
    (∀ τ : ℝ, ¬ DifferentiableAt ℝ X τ → X τ ∈ orderedTableBoundary N r)

theorem orderedIsBilliardTrajectory_def (N : ℕ) (r : ℝ) (X : ℝ → ConfigSpace N) :
    orderedIsBilliardTrajectory N r X =
      (IsPiecewiseAffine X ∧ IsLeftRightDiff X ∧
        (∀ t : ℝ, X t ∈ orderedHardSphereTable N r) ∧
        (∀ τ : ℝ, ¬ DifferentiableAt ℝ X τ → X τ ∈ orderedTableBoundary N r)) := by
  rfl

/-- A billiard trajectory on the full hard sphere table $\mathcal{P}_r$. -/
def hardSphereIsBilliardTrajectory (N : ℕ) (r : ℝ) (X : ℝ → ConfigSpace N) : Prop :=
  IsPiecewiseAffine X ∧ IsLeftRightDiff X ∧
    (∀ t : ℝ, X t ∈ hardSphereTable N r) ∧
    (∀ τ : ℝ, ¬ DifferentiableAt ℝ X τ → X τ ∈ hardSphereBoundary N r)

theorem hardSphereIsBilliardTrajectory_def (N : ℕ) (r : ℝ) (X : ℝ → ConfigSpace N) :
    hardSphereIsBilliardTrajectory N r X =
      (IsPiecewiseAffine X ∧ IsLeftRightDiff X ∧
        (∀ t : ℝ, X t ∈ hardSphereTable N r) ∧
        (∀ τ : ℝ, ¬ DifferentiableAt ℝ X τ → X τ ∈ hardSphereBoundary N r)) := by
  rfl

/-- Conservation of total linear momentum $V(t) \cdot \mathbf{1} = V(0) \cdot \mathbf{1}$ and
kinetic energy $|V(t)|^2 = |V(0)|^2$. -/
def ConservesMomentumAndEnergy {N : ℕ} (X : ℝ → ConfigSpace N) : Prop :=
  ∀ t : ℝ,
    inner ℝ (velocityMap X t) (onesVec N) = inner ℝ (velocityMap X 0) (onesVec N) ∧
      ‖velocityMap X t‖ ^ 2 = ‖velocityMap X 0‖ ^ 2

theorem conservesMomentumAndEnergy_def {N : ℕ} (X : ℝ → ConfigSpace N) :
    ConservesMomentumAndEnergy X =
      (∀ t : ℝ,
        inner ℝ (velocityMap X t) (onesVec N) = inner ℝ (velocityMap X 0) (onesVec N) ∧
          ‖velocityMap X t‖ ^ 2 = ‖velocityMap X 0‖ ^ 2) := by
  rfl

/-- Contact locality on $\mathcal{Q}$: any sphere not in contact with another at time $t$
cannot change velocity at time $t$. -/
def IsLocalCollision (N : ℕ) (X : ℝ → ConfigSpace N) : Prop :=
  ∀ t : ℝ, ∀ k : Fin N, (∀ j : Fin N, j ≠ k → X t j ≠ X t k) →
    rightVelocityMap X t k = velocityMap X t k

theorem isLocalCollision_def (N : ℕ) (X : ℝ → ConfigSpace N) :
    IsLocalCollision N X =
      (∀ t : ℝ, ∀ k : Fin N, (∀ j : Fin N, j ≠ k → X t j ≠ X t k) →
        rightVelocityMap X t k = velocityMap X t k) := by
  rfl

/-- Contact locality on $\mathcal{P}_r$: any sphere at distance strictly greater than $2r$ from
every other sphere at time $t$ cannot change velocity at time $t$. -/
def hardSphereIsLocalCollision (N : ℕ) (r : ℝ) (X : ℝ → ConfigSpace N) : Prop :=
  ∀ t : ℝ, ∀ k : Fin N, (∀ j : Fin N, j ≠ k → |X t j - X t k| ≠ 2 * r) →
    rightVelocityMap X t k = velocityMap X t k

theorem hardSphereIsLocalCollision_def (N : ℕ) (r : ℝ) (X : ℝ → ConfigSpace N) :
    hardSphereIsLocalCollision N r X =
      (∀ t : ℝ, ∀ k : Fin N, (∀ j : Fin N, j ≠ k → |X t j - X t k| ≠ 2 * r) →
        rightVelocityMap X t k = velocityMap X t k) := by
  rfl

/-- Collision times $\mathcal{T}(X) := \{s \in \mathbb{R} : X(s) \in \partial\mathcal{Q}\}$
on $\mathcal{Q}$. -/
def collisionTimes (N : ℕ) (X : ℝ → ConfigSpace N) : Set ℝ :=
  {s : ℝ | X s ∈ tableBoundary N}

@[simp]
theorem mem_collisionTimes_iff {N : ℕ} {X : ℝ → ConfigSpace N} {s : ℝ} :
    s ∈ collisionTimes N X ↔ X s ∈ tableBoundary N := by
  rfl

/-- Collision times $\mathcal{T}_{\mathcal{P}_r}(X) := \{s \in \mathbb{R} :
X(s) \in \partial\mathcal{P}_r\}$ on $\mathcal{P}_r$. -/
def hardSphereCollisionTimes (N : ℕ) (r : ℝ) (X : ℝ → ConfigSpace N) : Set ℝ :=
  {s : ℝ | X s ∈ hardSphereBoundary N r}

@[simp]
theorem mem_hardSphereCollisionTimes_iff {N : ℕ} {r : ℝ} {X : ℝ → ConfigSpace N} {s : ℝ} :
    s ∈ hardSphereCollisionTimes N r X ↔ X s ∈ hardSphereBoundary N r := by
  rfl

/-- Two-particle semi-algebraic uniqueness: momentum and energy conservation together with
post-collisional ordering $\xi_1 \le \xi_2$ and pre-collisional ordering $w_2 \le w_1$ uniquely
force $(\xi_1, \xi_2) = (w_2, w_1)$. -/
theorem twoParticle_collision_unique {w₁ w₂ ξ₁ ξ₂ : ℝ}
    (hmom : ξ₁ + ξ₂ = w₁ + w₂) (hen : ξ₁ ^ 2 + ξ₂ ^ 2 = w₁ ^ 2 + w₂ ^ 2)
    (hpost : ξ₁ ≤ ξ₂) (hpre : w₂ ≤ w₁) :
    ξ₁ = w₂ ∧ ξ₂ = w₁ := by
  have hprod : (ξ₁ - ξ₂) ^ 2 = (w₁ - w₂) ^ 2 := by
    have : (ξ₁ + ξ₂) ^ 2 = (w₁ + w₂) ^ 2 := by rw [hmom]
    linarith
  have hsq : (ξ₁ - ξ₂ - (w₂ - w₁)) * (ξ₁ - ξ₂ + (w₂ - w₁)) = 0 := by linarith
  rcases mul_eq_zero.mp hsq with h1 | h2
  · have hdiff : ξ₁ - ξ₂ = w₂ - w₁ := by linarith
    exact ⟨by linarith, by linarith⟩
  · have h1 : ξ₁ - ξ₂ ≤ 0 := by linarith
    have h3 : w₂ - w₁ ≤ 0 := by linarith
    have heq0 : ξ₁ - ξ₂ + (w₂ - w₁) = 0 := h2
    have h10 : ξ₁ - ξ₂ = 0 := by linarith
    have h30 : w₂ - w₁ = 0 := by linarith
    exact ⟨by linarith, by linarith⟩

/-- Sign-reversed two-particle semi-algebraic uniqueness: under $w_1 \le w_2$ and
$\xi_2 \le \xi_1$, momentum and energy conservation uniquely force $(\xi_1, \xi_2) = (w_2, w_1)$. -/
theorem twoParticle_collision_unique_reversed {w₁ w₂ ξ₁ ξ₂ : ℝ}
    (hmom : ξ₁ + ξ₂ = w₁ + w₂) (hen : ξ₁ ^ 2 + ξ₂ ^ 2 = w₁ ^ 2 + w₂ ^ 2)
    (hpost : ξ₂ ≤ ξ₁) (hpre : w₁ ≤ w₂) :
    ξ₁ = w₂ ∧ ξ₂ = w₁ := by
  have h := twoParticle_collision_unique (w₁ := w₂) (w₂ := w₁) (ξ₁ := ξ₂) (ξ₂ := ξ₁)
    (by linarith) (by linarith) hpost hpre
  exact ⟨h.2, h.1⟩

/-- A momentum- and energy-conserving local billiard flow $\{T^t\}_{t \in \mathbb{R}}$ on
$T\mathcal{Q}$, assigning to each initial state $Z_0 \in T\mathcal{Q}$ a billiard trajectory
agreeing with $T^t(Z_0)$ and its left velocity outside a finite set of collision times (and
matching the initial datum $(X_0, V_0)$ on $\mathcal{G}$). -/
def IsBilliardFlow (N : ℕ)
    (T : ℝ → ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N) : Prop :=
  (∀ t : ℝ, ∀ Z₀ ∈ tableTangentBundle N, T t Z₀ ∈ tableTangentBundle N) ∧
    ∀ Z₀ ∈ tableTangentBundle N, ∃ X : ℝ → ConfigSpace N,
      IsBilliardTrajectory N X ∧
        ConservesMomentumAndEnergy X ∧
        IsLocalCollision N X ∧
        (Z₀ ∈ goodInitialData N → X 0 = Z₀.1 ∧ velocityMap X 0 = Z₀.2) ∧
        ∃ F : Set ℝ, F.Finite ∧ F ⊆ collisionTimes N X ∧
          ∀ t ∉ F, T t Z₀ = (X t, velocityMap X t)

theorem isBilliardFlow_def (N : ℕ)
    (T : ℝ → ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N) :
    IsBilliardFlow N T =
      ((∀ t : ℝ, ∀ Z₀ ∈ tableTangentBundle N, T t Z₀ ∈ tableTangentBundle N) ∧
        ∀ Z₀ ∈ tableTangentBundle N, ∃ X : ℝ → ConfigSpace N,
          IsBilliardTrajectory N X ∧
            ConservesMomentumAndEnergy X ∧
            IsLocalCollision N X ∧
            (Z₀ ∈ goodInitialData N → X 0 = Z₀.1 ∧ velocityMap X 0 = Z₀.2) ∧
            ∃ F : Set ℝ, F.Finite ∧ F ⊆ collisionTimes N X ∧
              ∀ t ∉ F, T t Z₀ = (X t, velocityMap X t)) := by
  rfl

/-- A momentum- and energy-conserving local billiard flow $\{S^t\}_{t \in \mathbb{R}}$ on
$T\mathcal{P}_r$. -/
def IsHardSphereBilliardFlow (N : ℕ) (r : ℝ)
    (S : ℝ → ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N) : Prop :=
  (∀ t : ℝ, ∀ Z₀ ∈ hardSphereTangentBundle N r, S t Z₀ ∈ hardSphereTangentBundle N r) ∧
    ∀ Z₀ ∈ hardSphereTangentBundle N r, ∃ X : ℝ → ConfigSpace N,
      hardSphereIsBilliardTrajectory N r X ∧
        ConservesMomentumAndEnergy X ∧
        hardSphereIsLocalCollision N r X ∧
        (Z₀ ∈ hardSphereGoodInitialData N r → X 0 = Z₀.1 ∧ velocityMap X 0 = Z₀.2) ∧
        ∃ F : Set ℝ, F.Finite ∧ F ⊆ hardSphereCollisionTimes N r X ∧
          ∀ t ∉ F, S t Z₀ = (X t, velocityMap X t)

theorem isHardSphereBilliardFlow_def (N : ℕ) (r : ℝ)
    (S : ℝ → ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N) :
    IsHardSphereBilliardFlow N r S =
      ((∀ t : ℝ, ∀ Z₀ ∈ hardSphereTangentBundle N r, S t Z₀ ∈ hardSphereTangentBundle N r) ∧
        ∀ Z₀ ∈ hardSphereTangentBundle N r, ∃ X : ℝ → ConfigSpace N,
          hardSphereIsBilliardTrajectory N r X ∧
            ConservesMomentumAndEnergy X ∧
            hardSphereIsLocalCollision N r X ∧
            (Z₀ ∈ hardSphereGoodInitialData N r → X 0 = Z₀.1 ∧ velocityMap X 0 = Z₀.2) ∧
            ∃ F : Set ℝ, F.Finite ∧ F ⊆ hardSphereCollisionTimes N r X ∧
              ∀ t ∉ F, S t Z₀ = (X t, velocityMap X t)) := by
  rfl

end

end Papers.arxiv_2311_00446
