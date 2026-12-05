module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Guthrie, "A Differentiable Signed
   Distance Representation for Continuous Collision Avoidance in Optimization-Based Motion
   Planning", arXiv:2302.09704 (v1), https://arxiv.org/abs/2302.09704, DOI:
   https://doi.org/10.1109/CDC51059.2022.9992439. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09704.DiscreteCollisionAvoidance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Continuous Collision Avoidance via Swept-Volume Outer Approximations

This module formalizes the continuous-time dynamics, discrete-time transition model, trajectory
optimization problem, vehicle/obstacle swept volumes, linear-translation
swept-volume theorem, and sufficient continuous collision
avoidance conditions of James Guthrie,
"A Differentiable Signed Distance Representation for Continuous Collision Avoidance in
Optimization-Based Motion Planning" (`arXiv:2302.09704v1`, Section III and Section IV-C):

- `IsTrajectory`, `integral_eq_sub_of_isTrajectory`, `isTrajectory_iff_integral`,
  `IsDiscreteDynamics`, `vehSweptVolume`, `obsSweptVolume` (`sections/problem.tex`, Eqs. 6–10,
  13–14).
- `vehSweptVolume_eq_convexHull_of_linear_translation`.
- `VehSweptOuterApprox`, `ObsSweptOuterApprox`,
  `signedDist_sweptVolume_ge_of_outerApprox`, and
  `le_signedDist_sweptVolume_of_exists_cert`.
- `DiscreteTrajOptFeasible`, `TrajOptFeasible`, `trajOptFeasible_of_step_certs` and $\mathbb{R}^2$
  witnesses (`witness_lemma3_r2`, `witness_theorem2_r2`, `witness_trajOpt_r2`).

## Formalization notes

See `Papers/arxiv_2302_09704/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2302_09704

open Set Metric
open scoped Matrix Pointwise RealInnerProductSpace

/-! ### 1. Continuous-time trajectories, integral bridge, and discrete dynamics -/

section SweptVolume

/-- Continuous-time state trajectory $\phi$ on $[t_i, t_f]$ solving $\dot{x} = f(x, \bar{u})$
with initial state $\phi(t_i) = x_i$ (Eqs. 6–8). -/
def IsTrajectory {nx nu : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (xᵢ : EuclideanSpace ℝ (Fin nx)) (u₀ : EuclideanSpace ℝ (Fin nu))
    (tᵢ t₁ : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin nx)) : Prop :=
  φ tᵢ = xᵢ ∧ ∀ t ∈ Set.Icc tᵢ t₁, HasDerivWithinAt φ (f (φ t) u₀) (Set.Icc tᵢ t₁) t

/-- Definitional unfolding of `IsTrajectory`. -/
theorem isTrajectory_iff {nx nu : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (xᵢ : EuclideanSpace ℝ (Fin nx)) (u₀ : EuclideanSpace ℝ (Fin nu))
    (tᵢ t₁ : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin nx)) :
    IsTrajectory f xᵢ u₀ tᵢ t₁ φ ↔
      φ tᵢ = xᵢ ∧ ∀ t ∈ Set.Icc tᵢ t₁, HasDerivWithinAt φ (f (φ t) u₀) (Set.Icc tᵢ t₁) t :=
  Iff.rfl

/-- Integral-form solution identity (`sections/problem.tex:8`): any continuous-time trajectory
`φ` on `[tᵢ, t₁]` with continuous velocity `t ↦ f (φ t) u₀` satisfies
$\phi(t) = x_i + \int_{t_i}^{t} f(\phi(s), \bar{u})\,ds$ for all $t \in [t_i, t_1]$. -/
theorem integral_eq_sub_of_isTrajectory {nx nu : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)}
    {xᵢ : EuclideanSpace ℝ (Fin nx)} {u₀ : EuclideanSpace ℝ (Fin nu)}
    {tᵢ t₁ : ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin nx)}
    (htraj : IsTrajectory f xᵢ u₀ tᵢ t₁ φ)
    (hcont : ContinuousOn (fun t ↦ f (φ t) u₀) (Set.Icc tᵢ t₁)) :
    ∀ t ∈ Set.Icc tᵢ t₁, φ t = xᵢ + ∫ s in tᵢ..t, f (φ s) u₀ := by
  intro t ht_mem
  have hsub : Set.Icc tᵢ t ⊆ Set.Icc tᵢ t₁ := Set.Icc_subset_Icc_right ht_mem.2
  have hφ_cont : ContinuousOn φ (Set.Icc tᵢ t) := fun s hs ↦
    (htraj.2 s (hsub hs)).continuousWithinAt.mono hsub
  have hφ_deriv : ∀ s ∈ Set.Ioo tᵢ t, HasDerivAt φ (f (φ s) u₀) s := fun s hs ↦
    (htraj.2 s ⟨hs.1.le, hs.2.le.trans ht_mem.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht_mem.2))
  have hint : IntervalIntegrable (fun s ↦ f (φ s) u₀) MeasureTheory.volume tᵢ t :=
    (hcont.mono (by rw [Set.uIcc_of_le ht_mem.1]; exact hsub)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_mem.1 hφ_cont hφ_deriv hint,
    htraj.1, add_sub_cancel]

private lemma continuousOn_integral_hasDerivWithinAt_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} {a b : ℝ} (hg : ContinuousOn g (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, g s) (g t) (Set.Icc a b) t := by
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hg t ht) c hc
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds t hδ] with u hu huIcc
  have hsub : (∫ s in a..u, g s) - (∫ s in a..t, g s) - (u - t) • g t =
      ∫ s in t..u, (g s - g t) := by
    have hau : IntervalIntegrable g MeasureTheory.volume a u :=
      (hg.mono (by
        rw [Set.uIcc_of_le huIcc.1]; exact Set.Icc_subset_Icc_right huIcc.2)).intervalIntegrable
    have hat : IntervalIntegrable g MeasureTheory.volume a t :=
      (hg.mono (by
        rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals hat (hat.symm.trans hau)
    rw [sub_eq_iff_eq_add'.mpr hadd.symm,
      intervalIntegral.integral_sub (hat.symm.trans hau) intervalIntegrable_const,
      intervalIntegral.integral_const]
  rw [hsub]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c) fun s hs ↦ ?_).trans
    (by simp only [Real.norm_eq_abs, le_refl])
  have hsIcc : s ∈ Set.Icc a b := by
    rcases le_total t u with htu | hut
    · rw [Set.uIoc_of_le htu] at hs; exact ⟨ht.1.trans hs.1.le, hs.2.trans huIcc.2⟩
    · rw [Set.uIoc_comm, Set.uIoc_of_le hut] at hs; exact ⟨huIcc.1.trans hs.1.le, hs.2.trans ht.2⟩
  have hdist : dist s t < δ := by
    rw [Real.dist_eq]
    rcases le_total t u with htu | hut
    · rw [Set.uIoc_of_le htu] at hs
      exact (abs_of_pos (sub_pos.mpr hs.1) ▸ sub_le_sub_right hs.2 t).trans_lt
        (by simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu)] using hu)
    · rw [Set.uIoc_comm, Set.uIoc_of_le hut] at hs
      rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
      exact (sub_le_sub_left hs.1.le t).trans_lt (by
        have hu' : |u - t| < δ := by simpa [Real.dist_eq] using hu
        rwa [abs_of_nonpos (sub_nonpos.mpr hut), neg_sub] at hu')
  exact (dist_eq_norm (g s) (g t) ▸ hball hsIcc hdist).le

/-- Integral-form equivalence for continuous-time trajectories (`sections/problem.tex:8`):
when $t_i \le t_1$ and $t \mapsto f(\phi(t), \bar{u})$ is continuous on $[t_i, t_1]$,
`IsTrajectory f xᵢ u₀ tᵢ t₁ φ` holds if and only if
$\phi(t) = x_i + \int_{t_i}^{t} f(\phi(s), \bar{u})\,ds$ for all $t \in [t_i, t_1]$. -/
theorem isTrajectory_iff_integral {nx nu : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)}
    {xᵢ : EuclideanSpace ℝ (Fin nx)} {u₀ : EuclideanSpace ℝ (Fin nu)}
    {tᵢ t₁ : ℝ} (ht : tᵢ ≤ t₁) {φ : ℝ → EuclideanSpace ℝ (Fin nx)}
    (hcont : ContinuousOn (fun t ↦ f (φ t) u₀) (Set.Icc tᵢ t₁)) :
    IsTrajectory f xᵢ u₀ tᵢ t₁ φ ↔
      ∀ t ∈ Set.Icc tᵢ t₁, φ t = xᵢ + ∫ s in tᵢ..t, f (φ s) u₀ := by
  refine ⟨fun htraj ↦ integral_eq_sub_of_isTrajectory htraj hcont, fun hint ↦ ⟨?_, ?_⟩⟩
  · simpa [intervalIntegral.integral_same] using hint tᵢ ⟨le_rfl, ht⟩
  · intro t ht_mem
    have hderiv := (hasDerivWithinAt_const t (Set.Icc tᵢ t₁) xᵢ).add
      (continuousOn_integral_hasDerivWithinAt_Icc hcont ht_mem)
    rw [zero_add] at hderiv
    exact hderiv.congr hint (hint t ht_mem)

/-- Exact discrete-time dynamics model (`sections/problem.tex:10-16`, Eq. 7):
$f_{DT}(x, u) = \phi(x, u, k\Delta T, (k + 1)\Delta T)$ for every step index $k \in \mathbb{N}$,
state $x \in \mathbb{R}^{n_x}$, and constant input $u \in \mathbb{R}^{n_u}$. -/
def IsDiscreteDynamics {nx nu : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (ΔT : ℝ)
    (fDT : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)) :
    Prop :=
  ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu)),
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin nx),
      IsTrajectory f x u ((k : ℝ) * ΔT) (((k : ℝ) + 1) * ΔT) φ ∧
        φ (((k : ℝ) + 1) * ΔT) = fDT x u

/-- Definitional unfolding of `IsDiscreteDynamics`. -/
theorem isDiscreteDynamics_iff {nx nu : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (ΔT : ℝ)
    (fDT : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)) :
    IsDiscreteDynamics f ΔT fDT ↔
      ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu)),
        ∃ φ : ℝ → EuclideanSpace ℝ (Fin nx),
          IsTrajectory f x u ((k : ℝ) * ΔT) (((k : ℝ) + 1) * ΔT) φ ∧
            φ (((k : ℝ) + 1) * ΔT) = fDT x u :=
  Iff.rfl

/-- Vehicle swept volume $\mathrm{sv}_{\mathcal{V}, f}(x_i, \bar{u}, t_i, t_f) =
\bigcup_{t \in [t_i, t_f]} \mathcal{V}(\phi(t))$ (Eq. 10). -/
noncomputable def vehSweptVolume {nx n : ℕ}
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ → EuclideanSpace ℝ (Fin nx)) (tᵢ t₁ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ t ∈ Set.Icc tᵢ t₁, poseSet (R (φ t)) A (p (φ t))

/-- Definitional unfolding of `vehSweptVolume`. -/
theorem vehSweptVolume_def {nx n : ℕ}
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ → EuclideanSpace ℝ (Fin nx)) (tᵢ t₁ : ℝ) :
    vehSweptVolume R p A φ tᵢ t₁ = ⋃ t ∈ Set.Icc tᵢ t₁, poseSet (R (φ t)) A (p (φ t)) := rfl

/-- Obstacle swept volume $\mathrm{sv}_{\mathcal{O}}(t_i, t_f) =
\bigcup_{t \in [t_i, t_f]} \mathcal{O}(t)$ (Eq. 14). -/
noncomputable def obsSweptVolume {n : ℕ} (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin n)) (B : Set (EuclideanSpace ℝ (Fin n))) (tᵢ t₁ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ t ∈ Set.Icc tᵢ t₁, poseSet (S t) B (d t)

/-- Definitional unfolding of `obsSweptVolume`. -/
theorem obsSweptVolume_def {n : ℕ} (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin n)) (B : Set (EuclideanSpace ℝ (Fin n))) (tᵢ t₁ : ℝ) :
    obsSweptVolume S d B tᵢ t₁ = ⋃ t ∈ Set.Icc tᵢ t₁, poseSet (S t) B (d t) := rfl

/-- **Lemma 3**: If the vehicle undergoes constant
orientation $R(x(t)) = R(x_i)$ and linear translation
$p(x(t)) = (1 - \xi(t)) p(x_i) + \xi(t) p(x_f)$ along a continuous interpolation
$\xi : [t_i, t_f] \to [0, 1]$ with $\xi(t_i) = 0$ and $\xi(t_f) = 1$ ($t_i \le t_f$), and
$\mathcal{A}$ is convex, then
$$\mathrm{sv}_{\mathcal{V}, f}(x_i, \bar{u}, t_i, t_f) =
\mathrm{co}(\{\mathcal{V}(x_i), \mathcal{V}(x_f)\}).$$ -/
theorem vehSweptVolume_eq_convexHull_of_linear_translation {nx nu n : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)}
    {xᵢ : EuclideanSpace ℝ (Fin nx)} {u₀ : EuclideanSpace ℝ (Fin nu)}
    {tᵢ t₁ : ℝ} (ht : tᵢ ≤ t₁) {φ : ℝ → EuclideanSpace ℝ (Fin nx)}
    (htraj : IsTrajectory f xᵢ u₀ tᵢ t₁ φ)
    {R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAconv : Convex ℝ A)
    (hR_const : ∀ t ∈ Set.Icc tᵢ t₁, R (φ t) = R xᵢ)
    {ξ : ℝ → ℝ} (hξ_cont : ContinuousOn ξ (Set.Icc tᵢ t₁)) (hξ_i : ξ tᵢ = 0) (hξ_f : ξ t₁ = 1)
    (hξ_range : ∀ t ∈ Set.Icc tᵢ t₁, ξ t ∈ Set.Icc (0 : ℝ) 1)
    (hp_lin : ∀ t ∈ Set.Icc tᵢ t₁, p (φ t) = (1 - ξ t) • p xᵢ + ξ t • p (φ t₁)) :
    vehSweptVolume R p A φ tᵢ t₁ =
      convexHull ℝ (poseSet (R xᵢ) A (p xᵢ) ∪ poseSet (R (φ t₁)) A (p (φ t₁))) := by
  have hti_mem : tᵢ ∈ Set.Icc tᵢ t₁ := ⟨le_rfl, ht⟩
  have htf_mem : t₁ ∈ Set.Icc tᵢ t₁ := ⟨ht, le_rfl⟩
  have hR_tf : R (φ t₁) = R xᵢ := hR_const t₁ htf_mem
  refine Subset.antisymm ?_ ?_
  · rintro y hy
    simp only [vehSweptVolume, mem_iUnion, exists_prop] at hy
    obtain ⟨t, ht_mem, hy_pose⟩ := hy
    obtain ⟨a, haA, rfl⟩ := mem_poseSet_iff.mp hy_pose
    let yᵢ : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin (R xᵢ) a + p xᵢ
    let y₁ : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin (R (φ t₁)) a + p (φ t₁)
    have hcomb : Matrix.toEuclideanLin (R (φ t)) a + p (φ t) = (1 - ξ t) • yᵢ + ξ t • y₁ := by
      rw [hR_const t ht_mem, hp_lin t ht_mem]
      calc Matrix.toEuclideanLin (R xᵢ) a + ((1 - ξ t) • p xᵢ + ξ t • p (φ t₁))
          = ((1 - ξ t) + ξ t) • Matrix.toEuclideanLin (R xᵢ) a +
              ((1 - ξ t) • p xᵢ + ξ t • p (φ t₁)) := by rw [sub_add_cancel, one_smul]
        _ = (1 - ξ t) • yᵢ + ξ t • y₁ := by simp only [yᵢ, y₁, hR_tf, add_smul, smul_add]; abel
    rw [hcomb]
    exact (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (Or.inl (mem_poseSet_iff.mpr ⟨a, haA, rfl⟩)))
      (subset_convexHull ℝ _ (Or.inr (mem_poseSet_iff.mpr ⟨a, haA, rfl⟩)))
      (sub_nonneg.mpr (hξ_range t ht_mem).2) (hξ_range t ht_mem).1 (sub_add_cancel 1 (ξ t))
  · refine convexHull_min ?_ ?_
    · rintro y (hyᵢ | hy₁)
      · simp only [vehSweptVolume, mem_iUnion, exists_prop]
        exact ⟨tᵢ, hti_mem, by simpa [htraj.1] using hyᵢ⟩
      · simp only [vehSweptVolume, mem_iUnion, exists_prop]; exact ⟨t₁, htf_mem, hy₁⟩
    · intro y₁ hy₁ y₂ hy₂ u v hu hv huv
      simp only [vehSweptVolume, mem_iUnion, exists_prop] at hy₁ hy₂ ⊢
      obtain ⟨s₁, hs₁, hy₁_pose⟩ := hy₁
      obtain ⟨s₂, hs₂, hy₂_pose⟩ := hy₂
      obtain ⟨a₁, ha₁A, rfl⟩ := mem_poseSet_iff.mp hy₁_pose
      obtain ⟨a₂, ha₂A, rfl⟩ := mem_poseSet_iff.mp hy₂_pose
      let l₀ : ℝ := u * ξ s₁ + v * ξ s₂
      have hl₀_ge : 0 ≤ l₀ := by nlinarith [(hξ_range s₁ hs₁).1, (hξ_range s₂ hs₂).1]
      have hl₀_le : l₀ ≤ 1 := by
        have h1 := (hξ_range s₁ hs₁).2; have h2 := (hξ_range s₂ hs₂).2; nlinarith
      obtain ⟨s, hs, hξs⟩ := intermediate_value_Icc ht hξ_cont ⟨hξ_i ▸ hl₀_ge, hξ_f ▸ hl₀_le⟩
      refine ⟨s, hs, mem_poseSet_iff.mpr ⟨u • a₁ + v • a₂, hAconv ha₁A ha₂A hu hv huv, ?_⟩⟩
      rw [hR_const s hs, hR_const s₁ hs₁, hR_const s₂ hs₂,
        hp_lin s hs, hp_lin s₁ hs₁, hp_lin s₂ hs₂, hξs, map_add, map_smul, map_smul]
      simp only [smul_add, smul_smul]
      have hcoeff_i : (1 - l₀) = u * (1 - ξ s₁) + v * (1 - ξ s₂) := by
        dsimp [l₀]; linear_combination -huv
      rw [hcoeff_i, add_smul, add_smul]; abel

end SweptVolume

/-! ### 2. Swept-volume outer approximations and Theorem 2 -/

section ContinuousAvoidance

/-- **Assumption 1**: Outer approximation of the vehicle swept volume
over $[t_k, t_{k+1}]$ by $\mathrm{co}(\{\mathcal{V}(x_k), \mathcal{V}(x_{k+1})\}) \oplus
B_{r(x_k, u_k)}$. -/
def VehSweptOuterApprox {nx n : ℕ}
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ → EuclideanSpace ℝ (Fin nx))
    (tₖ tₖ₁ r : ℝ) : Prop :=
  0 ≤ r ∧ vehSweptVolume R p A φ tₖ tₖ₁ ⊆
    convexHull ℝ (poseSet (R (φ tₖ)) A (p (φ tₖ)) ∪ poseSet (R (φ tₖ₁)) A (p (φ tₖ₁))) +
      Metric.closedBall 0 r

/-- Definitional unfolding of `VehSweptOuterApprox`. -/
theorem vehSweptOuterApprox_def {nx n : ℕ}
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ → EuclideanSpace ℝ (Fin nx)) (tₖ tₖ₁ r : ℝ) :
    VehSweptOuterApprox R p A φ tₖ tₖ₁ r ↔
      0 ≤ r ∧ vehSweptVolume R p A φ tₖ tₖ₁ ⊆
        convexHull ℝ (poseSet (R (φ tₖ)) A (p (φ tₖ)) ∪ poseSet (R (φ tₖ₁)) A (p (φ tₖ₁))) +
          Metric.closedBall 0 r :=
  Iff.rfl

/-- **Assumption 2**: Outer approximation of the obstacle swept volume
over $[t_k, t_{k+1}]$ by $\mathrm{co}(\{\mathcal{O}_k, \mathcal{O}_{k+1}\}) \oplus B_{w_k}$. -/
def ObsSweptOuterApprox {n : ℕ} (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin n)) (B : Set (EuclideanSpace ℝ (Fin n)))
    (tₖ tₖ₁ w : ℝ) : Prop :=
  0 ≤ w ∧ obsSweptVolume S d B tₖ tₖ₁ ⊆
    convexHull ℝ (poseSet (S tₖ) B (d tₖ) ∪ poseSet (S tₖ₁) B (d tₖ₁)) + Metric.closedBall 0 w

/-- Definitional unfolding of `ObsSweptOuterApprox`. -/
theorem obsSweptOuterApprox_def {n : ℕ} (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin n)) (B : Set (EuclideanSpace ℝ (Fin n))) (tₖ tₖ₁ w : ℝ) :
    ObsSweptOuterApprox S d B tₖ tₖ₁ w ↔
      0 ≤ w ∧ obsSweptVolume S d B tₖ tₖ₁ ⊆
        convexHull ℝ (poseSet (S tₖ) B (d tₖ) ∪ poseSet (S tₖ₁) B (d tₖ₁)) +
          Metric.closedBall 0 w :=
  Iff.rfl

/-- **Equation (22)**: Under Assumptions 1 and 2, if
$\mathrm{sd}(\mathrm{co}(\{\mathcal{V}(x_k), \mathcal{V}(x_{k+1})\}),
\mathrm{co}(\{\mathcal{O}_k, \mathcal{O}_{k+1}\})) \ge \gamma + r + w$, then
$\mathrm{sd}(\mathrm{sv}_{\mathcal{V}, f}, \mathrm{sv}_{\mathcal{O}}) \ge \gamma$. -/
theorem signedDist_sweptVolume_ge_of_outerApprox {nx n : ℕ} [NeZero n]
    {R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAcpt : IsCompact A) (hAne : A.Nonempty)
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ → EuclideanSpace ℝ (Fin n)}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hBcpt : IsCompact B) (hBne : B.Nonempty)
    {φ : ℝ → EuclideanSpace ℝ (Fin nx)} {tₖ tₖ₁ r w γ : ℝ} (ht : tₖ ≤ tₖ₁)
    (hveh : VehSweptOuterApprox R p A φ tₖ tₖ₁ r) (hobs : ObsSweptOuterApprox S d B tₖ tₖ₁ w)
    (hreg : (interior (convexHull ℝ (poseSet (S tₖ) B (d tₖ) ∪
        poseSet (S tₖ₁) B (d tₖ₁)))).Nonempty ∨
      Disjoint
        (convexHull ℝ (poseSet (R (φ tₖ)) A (p (φ tₖ)) ∪
          poseSet (R (φ tₖ₁)) A (p (φ tₖ₁))) + Metric.closedBall 0 r)
        (convexHull ℝ (poseSet (S tₖ) B (d tₖ) ∪
          poseSet (S tₖ₁) B (d tₖ₁)) + Metric.closedBall 0 w))
    (hsd : γ + r + w ≤ signedDist
      (convexHull ℝ (poseSet (R (φ tₖ)) A (p (φ tₖ)) ∪ poseSet (R (φ tₖ₁)) A (p (φ tₖ₁))))
      (convexHull ℝ (poseSet (S tₖ) B (d tₖ) ∪ poseSet (S tₖ₁) B (d tₖ₁)))) :
    γ ≤ signedDist (vehSweptVolume R p A φ tₖ tₖ₁) (obsSweptVolume S d B tₖ tₖ₁) := by
  let CV := convexHull ℝ (poseSet (R (φ tₖ)) A (p (φ tₖ)) ∪ poseSet (R (φ tₖ₁)) A (p (φ tₖ₁)))
  let CO := convexHull ℝ (poseSet (S tₖ) B (d tₖ) ∪ poseSet (S tₖ₁) B (d tₖ₁))
  have hCVcpt : IsCompact CV :=
    ((isCompact_poseSet _ hAcpt _).union (isCompact_poseSet _ hAcpt _)).convexHull
  have hCOcpt : IsCompact CO :=
    ((isCompact_poseSet _ hBcpt _).union (isCompact_poseSet _ hBcpt _)).convexHull
  have hsvV_ne : (vehSweptVolume R p A φ tₖ tₖ₁).Nonempty := by
    simp only [vehSweptVolume, nonempty_iUnion, exists_prop]
    exact ⟨tₖ, ⟨le_rfl, ht⟩, nonempty_poseSet _ hAne _⟩
  have hsvO_ne : (obsSweptVolume S d B tₖ tₖ₁).Nonempty := by
    simp only [obsSweptVolume, nonempty_iUnion, exists_prop]
    exact ⟨tₖ, ⟨le_rfl, ht⟩, nonempty_poseSet _ hBne _⟩
  have hsep : (CO + Metric.closedBall 0 w) - (CV + Metric.closedBall 0 r) ≠ Set.univ :=
    Convex.ne_univ_of_isBounded (((hCOcpt.add (isCompact_closedBall 0 w)).isBounded).sub
      ((hCVcpt.add (isCompact_closedBall 0 r)).isBounded))
  have hanti := signedDist_antitone hsvV_ne hsvO_ne hveh.2 hobs.2 hsep
  have hball := signedDist_add_closedBall_of_isCompact hCVcpt
    ((nonempty_poseSet _ hAne _).inl).convexHull (convex_convexHull ℝ _) hCOcpt
    ((nonempty_poseSet _ hBne _).inl).convexHull (convex_convexHull ℝ _) hveh.1 hobs.1 hreg
  linarith

/-- **Theorem 2**: Under Assumptions 1 and 2 for
$\mathcal{A} = \mathrm{co}(\bigcup_{i \in [n_{\mathcal{A}}]} \mathcal{A}^{(i)})$ and
$\mathcal{B} = \mathrm{co}(\bigcup_{j \in [n_{\mathcal{B}}]} \mathcal{B}^{(j)})$, if there
exist $c \in \mathbb{R}^n$ ($\|c\| = 1$) and $\alpha, \beta \in \mathbb{R}$ satisfying the
joint start/end pose inequalities with margin $r(x_k, u_k) + w_k$, then
$\mathrm{sd}(\mathrm{sv}_{\mathcal{V}, f}, \mathrm{sv}_{\mathcal{O}}) \ge \gamma$. -/
theorem le_signedDist_sweptVolume_of_exists_cert {nx n nA nB : ℕ} [NeZero n] [NeZero nA] [NeZero nB]
    {R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)}
    {Asub : Fin nA → Set (EuclideanSpace ℝ (Fin n))}
    (hAcpt : ∀ i, IsCompact (Asub i)) (hAne : ∀ i, (Asub i).Nonempty)
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ → EuclideanSpace ℝ (Fin n)}
    {Bsub : Fin nB → Set (EuclideanSpace ℝ (Fin n))}
    (hBcpt : ∀ j, IsCompact (Bsub j)) (hBne : ∀ j, (Bsub j).Nonempty)
    {φ : ℝ → EuclideanSpace ℝ (Fin nx)} {tₖ tₖ₁ r w γ : ℝ} (ht : tₖ ≤ tₖ₁)
    (hveh : VehSweptOuterApprox R p (convexHull ℝ (⋃ i, Asub i)) φ tₖ tₖ₁ r)
    (hobs : ObsSweptOuterApprox S d (convexHull ℝ (⋃ j, Bsub j)) tₖ tₖ₁ w)
    (hex : ∃ (c : EuclideanSpace ℝ (Fin n)) (α β : ℝ), ‖c‖ = 1 ∧
      (∀ i, α ≤ costFun (Asub i) (Matrix.toEuclideanLin (R (φ tₖ))ᵀ c)) ∧
      (∀ i, α ≤ costFun (Asub i) (Matrix.toEuclideanLin (R (φ tₖ₁))ᵀ c) +
        inner ℝ c (p (φ tₖ₁) - p (φ tₖ))) ∧
      (∀ j, supportFun (Bsub j) (Matrix.toEuclideanLin (S tₖ)ᵀ c) ≤ β) ∧
      (∀ j, supportFun (Bsub j) (Matrix.toEuclideanLin (S tₖ₁)ᵀ c) +
        inner ℝ c (d tₖ₁ - d tₖ) ≤ β) ∧
      γ ≤ α - β + inner ℝ c (p (φ tₖ) - d tₖ) - r - w) :
    γ ≤ signedDist
      (vehSweptVolume R p (convexHull ℝ (⋃ i, Asub i)) φ tₖ tₖ₁)
      (obsSweptVolume S d (convexHull ℝ (⋃ j, Bsub j)) tₖ tₖ₁) := by
  let A := convexHull ℝ (⋃ i, Asub i)
  let B := convexHull ℝ (⋃ j, Bsub j)
  have hAne_A : A.Nonempty := (nonempty_iUnion.mpr ⟨0, hAne 0⟩).convexHull
  have hBne_B : B.Nonempty := (nonempty_iUnion.mpr ⟨0, hBne 0⟩).convexHull
  have hAcpt_A : IsCompact A := (isCompact_iUnion hAcpt).convexHull
  have hBcpt_B : IsCompact B := (isCompact_iUnion hBcpt).convexHull
  let CV := convexHull ℝ (poseSet (R (φ tₖ)) A (p (φ tₖ)) ∪ poseSet (R (φ tₖ₁)) A (p (φ tₖ₁)))
  let CO := convexHull ℝ (poseSet (S tₖ) B (d tₖ) ∪ poseSet (S tₖ₁) B (d tₖ₁))
  have hCVne : CV.Nonempty := ((nonempty_poseSet _ hAne_A _).inl).convexHull
  have hCOne : CO.Nonempty := ((nonempty_poseSet _ hBne_B _).inl).convexHull
  have hCVcpt : IsCompact CV :=
    ((isCompact_poseSet _ hAcpt_A _).union (isCompact_poseSet _ hAcpt_A _)).convexHull
  have hCOcpt : IsCompact CO :=
    ((isCompact_poseSet _ hBcpt_B _).union (isCompact_poseSet _ hBcpt_B _)).convexHull
  obtain ⟨c, α, β, hc, hα0, hα1, hβ0, hβ1, hγ⟩ := hex
  have hcostA : ∀ t, costFun (poseSet (R (φ t)) A (p (φ t))) c =
      costFun A (Matrix.toEuclideanLin (R (φ t))ᵀ c) + inner ℝ c (p (φ t)) := fun t ↦ by
    have hbdd := (hAcpt_A.image
      (Matrix.toEuclideanLin (R (φ t))).continuous_of_finiteDimensional).isBounded
    rw [poseSet_def, costFun_add_singleton (hAne_A.image _) hbdd, costFun_image_toEuclideanLin]
  have hsuppB : ∀ t, supportFun (poseSet (S t) B (d t)) c =
      supportFun B (Matrix.toEuclideanLin (S t)ᵀ c) + inner ℝ c (d t) := fun t ↦ by
    rw [poseSet_def, supportFun_add_singleton (hBne_B.image _)
        ((hBcpt_B.image (Matrix.toEuclideanLin (S t)).continuous_of_finiteDimensional).isBounded),
      supportFun_image_toEuclideanLin]
  have hα_CV : α + inner ℝ c (p (φ tₖ)) ≤ costFun CV c := by
    rw [costFun_convexHull_union
      (nonempty_poseSet _ hAne_A _) (isBounded_poseSet _ hAcpt_A.isBounded _)
      (nonempty_poseSet _ hAne_A _) (isBounded_poseSet _ hAcpt_A.isBounded _)]
    refine le_min ?_ ?_
    · rw [hcostA tₖ, costFun_convexHull_iUnion hAne (fun i ↦ (hAcpt i).isBounded)]
      have hle := Finset.le_inf' Finset.univ_nonempty
        (f := fun i ↦ costFun (Asub i) (Matrix.toEuclideanLin (R (φ tₖ))ᵀ c)) fun i _ ↦ hα0 i
      linarith
    · rw [hcostA tₖ₁, costFun_convexHull_iUnion hAne (fun i ↦ (hAcpt i).isBounded)]
      have hle := Finset.le_inf' Finset.univ_nonempty
        (f := fun i ↦ costFun (Asub i) (Matrix.toEuclideanLin (R (φ tₖ₁))ᵀ c))
        fun i _ ↦ sub_le_iff_le_add.mpr (hα1 i)
      have hdiff : inner ℝ c (p (φ tₖ₁) - p (φ tₖ)) =
          inner ℝ c (p (φ tₖ₁)) - inner ℝ c (p (φ tₖ)) := inner_sub_right c _ _
      linarith
  have hβ_CO : supportFun CO c ≤ β + inner ℝ c (d tₖ) := by
    rw [supportFun_convexHull_union
      (nonempty_poseSet _ hBne_B _) (isBounded_poseSet _ hBcpt_B.isBounded _)
      (nonempty_poseSet _ hBne_B _) (isBounded_poseSet _ hBcpt_B.isBounded _)]
    refine max_le ?_ ?_
    · rw [hsuppB tₖ, supportFun_convexHull_iUnion hBne (fun j ↦ (hBcpt j).isBounded)]
      have hle := Finset.sup'_le Finset.univ_nonempty
        (f := fun j ↦ supportFun (Bsub j) (Matrix.toEuclideanLin (S tₖ)ᵀ c)) fun j _ ↦ hβ0 j
      linarith
    · rw [hsuppB tₖ₁, supportFun_convexHull_iUnion hBne (fun j ↦ (hBcpt j).isBounded)]
      have hle := Finset.sup'_le Finset.univ_nonempty
        (f := fun j ↦ supportFun (Bsub j) (Matrix.toEuclideanLin (S tₖ₁)ᵀ c))
        fun j _ ↦ le_sub_iff_add_le.mpr (hβ1 j)
      have hdiff : inner ℝ c (d tₖ₁ - d tₖ) = inner ℝ c (d tₖ₁) - inner ℝ c (d tₖ) :=
        inner_sub_right c _ _
      linarith
  have hcost_infl : γ ≤
      costFun (CV + Metric.closedBall 0 r) c - supportFun (CO + Metric.closedBall 0 w) c := by
    rw [costFun_add hCVne hCVcpt.isBounded (Metric.nonempty_closedBall.mpr hveh.1)
        Metric.isBounded_closedBall,
      supportFun_add hCOne hCOcpt.isBounded (Metric.nonempty_closedBall.mpr hobs.1)
        Metric.isBounded_closedBall,
      costFun_closedBall_zero hveh.1, supportFun_closedBall_zero hobs.1, hc, mul_one, mul_one]
    have hsub_inner := inner_sub_right (𝕜 := ℝ) c (p (φ tₖ)) (d tₖ)
    linarith
  have hsd_infl : γ ≤ signedDist (CV + Metric.closedBall 0 r) (CO + Metric.closedBall 0 w) :=
    hcost_infl.trans (costFun_sub_supportFun_le_signedDist
      (hCVne.add (Metric.nonempty_closedBall.mpr hveh.1))
      (hCVcpt.isBounded.add Metric.isBounded_closedBall)
      (hCOne.add (Metric.nonempty_closedBall.mpr hobs.1))
      (hCOcpt.isBounded.add Metric.isBounded_closedBall) hc)
  have hsvV_ne : (vehSweptVolume R p A φ tₖ tₖ₁).Nonempty := by
    simp only [vehSweptVolume, nonempty_iUnion, exists_prop]
    exact ⟨tₖ, ⟨le_rfl, ht⟩, nonempty_poseSet _ hAne_A _⟩
  have hsvO_ne : (obsSweptVolume S d B tₖ tₖ₁).Nonempty := by
    simp only [obsSweptVolume, nonempty_iUnion, exists_prop]
    exact ⟨tₖ, ⟨le_rfl, ht⟩, nonempty_poseSet _ hBne_B _⟩
  have hsep : (CO + Metric.closedBall 0 w) - (CV + Metric.closedBall 0 r) ≠ Set.univ :=
    Convex.ne_univ_of_isBounded (((hCOcpt.add (isCompact_closedBall 0 w)).isBounded).sub
      ((hCVcpt.add (isCompact_closedBall 0 r)).isBounded))
  exact hsd_infl.trans (signedDist_antitone hsvV_ne hsvO_ne hveh.2 hobs.2 hsep)

end ContinuousAvoidance

/-! ### 3. Multi-step trajectory optimization feasibility -/

section TrajectoryOptimization

/-- Discrete-time feasibility of Optimization Problem 1 (`\label{opti:trajopt}`,
`sections/problem.tex:111-117`) enforcing the boundary states, discrete dynamics, element-wise
state-control constraints $h(X, U) \le 0$, and discrete-time signed distance constraints
$\mathrm{sd}(\mathcal{V}(x_k), \mathcal{O}(k\Delta T)) \ge \gamma$ at every knot
$k \in \{0, \dots, N\}$. -/
def DiscreteTrajOptFeasible {nx nu nh n N : ℕ} (ΔT : ℝ) (xS xF : EuclideanSpace ℝ (Fin nx))
    (fDT : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : (Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) → (Fin N → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nh))
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin n)) (B : Set (EuclideanSpace ℝ (Fin n))) (γ : ℝ)
    (X : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) (U : Fin N → EuclideanSpace ℝ (Fin nu)) : Prop :=
  X 0 = xS ∧ X ⟨N, Nat.lt_succ_self N⟩ = xF ∧
    (∀ k : Fin N, X k.succ = fDT (X k.castSucc) (U k)) ∧
    (∀ i : Fin nh, (h X U).ofLp i ≤ 0) ∧
    ∀ k : Fin (N + 1), γ ≤ signedDist (poseSet (R (X k)) A (p (X k)))
      (poseSet (S ((k.val : ℝ) * ΔT)) B (d ((k.val : ℝ) * ΔT)))

/-- Definitional unfolding of `DiscreteTrajOptFeasible`. -/
theorem discreteTrajOptFeasible_iff {nx nu nh n N : ℕ} (ΔT : ℝ) (xS xF : EuclideanSpace ℝ (Fin nx))
    (fDT : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : (Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) → (Fin N → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nh))
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin n)) (B : Set (EuclideanSpace ℝ (Fin n))) (γ : ℝ)
    (X : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) (U : Fin N → EuclideanSpace ℝ (Fin nu)) :
    DiscreteTrajOptFeasible ΔT xS xF fDT h R p A S d B γ X U ↔
      X 0 = xS ∧ X ⟨N, Nat.lt_succ_self N⟩ = xF ∧
        (∀ k : Fin N, X k.succ = fDT (X k.castSucc) (U k)) ∧
        (∀ i : Fin nh, (h X U).ofLp i ≤ 0) ∧
        ∀ k : Fin (N + 1), γ ≤ signedDist (poseSet (R (X k)) A (p (X k)))
          (poseSet (S ((k.val : ℝ) * ΔT)) B (d ((k.val : ℝ) * ΔT))) :=
  Iff.rfl

/-- Continuous-time feasibility of Optimization Problem 1 (`\label{opti:trajopt}`,
`sections/problem.tex:111-117`) over horizon $N$, enforcing the boundary states, discrete
dynamics, step-wise continuous trajectories $\phi_k$ on $[k\Delta T, (k + 1)\Delta T]$,
element-wise state-control constraints $h(X, U) \le 0$, and continuous swept-volume signed
distance constraints $\mathrm{sd}(\mathrm{sv}_{\mathcal{V}, f}, \mathrm{sv}_{\mathcal{O}}) \ge
\gamma$ on every step interval. -/
def TrajOptFeasible {nx nu nh n N : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (ΔT : ℝ) (xS xF : EuclideanSpace ℝ (Fin nx))
    (fDT : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : (Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) → (Fin N → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nh))
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin n)) (B : Set (EuclideanSpace ℝ (Fin n))) (γ : ℝ)
    (X : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) (U : Fin N → EuclideanSpace ℝ (Fin nu))
    (φ : Fin N → ℝ → EuclideanSpace ℝ (Fin nx)) : Prop :=
  X 0 = xS ∧ X ⟨N, Nat.lt_succ_self N⟩ = xF ∧
    (∀ k : Fin N, X k.succ = fDT (X k.castSucc) (U k)) ∧
    (∀ k : Fin N,
      IsTrajectory f (X k.castSucc) (U k) ((k.val : ℝ) * ΔT) (((k.val : ℝ) + 1) * ΔT) (φ k) ∧
        φ k (((k.val : ℝ) + 1) * ΔT) = X k.succ) ∧
    (∀ i : Fin nh, (h X U).ofLp i ≤ 0) ∧
    ∀ k : Fin N, γ ≤ signedDist
      (vehSweptVolume R p A (φ k) ((k.val : ℝ) * ΔT) (((k.val : ℝ) + 1) * ΔT))
      (obsSweptVolume S d B ((k.val : ℝ) * ΔT) (((k.val : ℝ) + 1) * ΔT))

/-- Definitional unfolding of `TrajOptFeasible`. -/
theorem trajOptFeasible_iff {nx nu nh n N : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (ΔT : ℝ) (xS xF : EuclideanSpace ℝ (Fin nx))
    (fDT : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (h : (Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) → (Fin N → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nh))
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin n)) (B : Set (EuclideanSpace ℝ (Fin n))) (γ : ℝ)
    (X : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) (U : Fin N → EuclideanSpace ℝ (Fin nu))
    (φ : Fin N → ℝ → EuclideanSpace ℝ (Fin nx)) :
    TrajOptFeasible f ΔT xS xF fDT h R p A S d B γ X U φ ↔
      X 0 = xS ∧ X ⟨N, Nat.lt_succ_self N⟩ = xF ∧
        (∀ k : Fin N, X k.succ = fDT (X k.castSucc) (U k)) ∧
        (∀ k : Fin N,
          IsTrajectory f (X k.castSucc) (U k) ((k.val : ℝ) * ΔT) (((k.val : ℝ) + 1) * ΔT) (φ k) ∧
            φ k (((k.val : ℝ) + 1) * ΔT) = X k.succ) ∧
        (∀ i : Fin nh, (h X U).ofLp i ≤ 0) ∧
        ∀ k : Fin N, γ ≤ signedDist
          (vehSweptVolume R p A (φ k) ((k.val : ℝ) * ΔT) (((k.val : ℝ) + 1) * ΔT))
          (obsSweptVolume S d B ((k.val : ℝ) * ΔT) (((k.val : ℝ) + 1) * ΔT)) :=
  Iff.rfl

/-- Multi-step certification of Optimization Problem 1: step-wise
Theorem 2 certificates across $k = 0, \dots, N - 1$ certify continuous
swept-volume feasibility `TrajOptFeasible`. -/
theorem trajOptFeasible_of_step_certs {nx nu nh n nA nB N : ℕ} [NeZero n] [NeZero nA] [NeZero nB]
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)}
    {ΔT : ℝ} (hΔT : 0 ≤ ΔT) {xS xF : EuclideanSpace ℝ (Fin nx)}
    {fDT : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)}
    {h : (Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) → (Fin N → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nh)}
    {R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)}
    {Asub : Fin nA → Set (EuclideanSpace ℝ (Fin n))}
    (hAcpt : ∀ i, IsCompact (Asub i)) (hAne : ∀ i, (Asub i).Nonempty)
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ → EuclideanSpace ℝ (Fin n)}
    {Bsub : Fin nB → Set (EuclideanSpace ℝ (Fin n))}
    (hBcpt : ∀ j, IsCompact (Bsub j)) (hBne : ∀ j, (Bsub j).Nonempty) {γ : ℝ}
    {X : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)} {U : Fin N → EuclideanSpace ℝ (Fin nu)}
    {φ : Fin N → ℝ → EuclideanSpace ℝ (Fin nx)}
    {r : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ} {w : Fin N → ℝ}
    (hstart : X 0 = xS) (hgoal : X ⟨N, Nat.lt_succ_self N⟩ = xF)
    (hdyn : ∀ k : Fin N, X k.succ = fDT (X k.castSucc) (U k))
    (hcont_traj : ∀ k : Fin N,
      IsTrajectory f (X k.castSucc) (U k) ((k.val : ℝ) * ΔT) (((k.val : ℝ) + 1) * ΔT) (φ k) ∧
        φ k (((k.val : ℝ) + 1) * ΔT) = X k.succ)
    (hcon : ∀ i : Fin nh, (h X U).ofLp i ≤ 0)
    (hveh : ∀ k : Fin N,
      VehSweptOuterApprox R p (convexHull ℝ (⋃ i, Asub i)) (φ k)
        ((k.val : ℝ) * ΔT) (((k.val : ℝ) + 1) * ΔT) (r (X k.castSucc) (U k)))
    (hobs : ∀ k : Fin N,
      ObsSweptOuterApprox S d (convexHull ℝ (⋃ j, Bsub j))
        ((k.val : ℝ) * ΔT) (((k.val : ℝ) + 1) * ΔT) (w k))
    (hcerts : ∀ k : Fin N,
      ∃ (c : EuclideanSpace ℝ (Fin n)) (α β : ℝ), ‖c‖ = 1 ∧
        (∀ i, α ≤ costFun (Asub i) (Matrix.toEuclideanLin (R (X k.castSucc))ᵀ c)) ∧
        (∀ i, α ≤ costFun (Asub i) (Matrix.toEuclideanLin (R (X k.succ))ᵀ c) +
          inner ℝ c (p (X k.succ) - p (X k.castSucc))) ∧
        (∀ j, supportFun (Bsub j) (Matrix.toEuclideanLin (S ((k.val : ℝ) * ΔT))ᵀ c) ≤ β) ∧
        (∀ j, supportFun (Bsub j) (Matrix.toEuclideanLin (S (((k.val : ℝ) + 1) * ΔT))ᵀ c) +
          inner ℝ c (d (((k.val : ℝ) + 1) * ΔT) - d ((k.val : ℝ) * ΔT)) ≤ β) ∧
        γ ≤ α - β + inner ℝ c (p (X k.castSucc) - d ((k.val : ℝ) * ΔT)) -
          r (X k.castSucc) (U k) - w k) :
    TrajOptFeasible f ΔT xS xF fDT h R p (convexHull ℝ (⋃ i, Asub i)) S d
      (convexHull ℝ (⋃ j, Bsub j)) γ X U φ := by
  refine ⟨hstart, hgoal, hdyn, hcont_traj, hcon, fun k ↦ ?_⟩
  have htk_le : (k.val : ℝ) * ΔT ≤ ((k.val : ℝ) + 1) * ΔT := by nlinarith
  have hφ0 : φ k ((k.val : ℝ) * ΔT) = X k.castSucc := (hcont_traj k).1.1
  have hφ1 : φ k (((k.val : ℝ) + 1) * ΔT) = X k.succ := (hcont_traj k).2
  obtain ⟨c, α, β, hc, hα0, hα1, hβ0, hβ1, hγ⟩ := hcerts k
  exact le_signedDist_sweptVolume_of_exists_cert hAcpt hAne hBcpt hBne htk_le (hveh k) (hobs k)
    ⟨c, α, β, hc, by simpa [hφ0] using hα0, by simpa [hφ0, hφ1] using hα1, hβ0, hβ1,
      by simpa [hφ0] using hγ⟩

end TrajectoryOptimization

/-! ### 4. Unconditional non-degenerate `ℝ²` witnesses -/

section Witnesses

/-- Unconditional non-degenerate `ℝ²` joint-hypothesis witness for Lemma 3
(`vehSweptVolume_eq_convexHull_of_linear_translation`) and the
integral-form trajectory bridge (`isTrajectory_iff_integral`). -/
theorem witness_lemma3_r2 :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ u ↦ u
    let xᵢ : EuclideanSpace ℝ (Fin 2) := 0
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • u₀
    let R : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    IsTrajectory f xᵢ u₀ 0 1 φ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, φ t = xᵢ + ∫ s in (0 : ℝ)..t, f (φ s) u₀) ∧
      Convex ℝ A ∧ (interior A).Nonempty ∧
      vehSweptVolume R p A φ 0 1 =
        convexHull ℝ (poseSet (R xᵢ) A (p xᵢ) ∪ poseSet (R (φ 1)) A (p (φ 1))) := by
  intro f xᵢ u₀ φ R p A
  have htraj : IsTrajectory f xᵢ u₀ 0 1 φ :=
    ⟨by simp [φ, xᵢ], fun t _ ↦ by
      simpa [φ, f] using ((hasDerivAt_id t).smul_const u₀).hasDerivWithinAt⟩
  have hAint : (interior A).Nonempty := ⟨0, by
    rw [interior_closedBall _ one_ne_zero]; exact mem_ball_self zero_lt_one⟩
  exact ⟨htraj, integral_eq_sub_of_isTrajectory htraj continuousOn_const, convex_closedBall 0 1,
    hAint, vehSweptVolume_eq_convexHull_of_linear_translation (zero_le_one : (0 : ℝ) ≤ 1)
      htraj (convex_closedBall 0 1) (fun _ _ ↦ rfl) continuousOn_id rfl rfl (fun _ ht ↦ ht)
      (fun t _ ↦ by simp [p, φ, xᵢ])⟩

/-- Unconditional non-degenerate `ℝ²` joint-hypothesis witness for Eq. (22)
(`signedDist_sweptVolume_ge_of_outerApprox`) and Theorem 2
(`le_signedDist_sweptVolume_of_exists_cert`), with a translating unit-disk
vehicle and a translating unit-disk obstacle separated by distance $4$ (inflated by $r = w = 1/2$
to margin $\gamma = 3$). -/
theorem witness_theorem2_r2 :
    let R : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let Asub : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ Metric.closedBall 0 1
    let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let d : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![2 * t, 6]
    let Bsub : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ Metric.closedBall 0 1
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • WithLp.toLp 2 ![2, 0]
    let A : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (⋃ i, Asub i)
    let B : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (⋃ j, Bsub j)
    VehSweptOuterApprox R p A φ 0 1 (1 / 2) ∧ ObsSweptOuterApprox S d B 0 1 (1 / 2) ∧
      (interior (convexHull ℝ (poseSet (S 0) B (d 0) ∪ poseSet (S 1) B (d 1)))).Nonempty ∧
      (3 : ℝ) + (1 / 2) + (1 / 2) ≤ signedDist
        (convexHull ℝ (poseSet (R (φ 0)) A (p (φ 0)) ∪ poseSet (R (φ 1)) A (p (φ 1))))
        (convexHull ℝ (poseSet (S 0) B (d 0) ∪ poseSet (S 1) B (d 1))) ∧
      (∃ (c : EuclideanSpace ℝ (Fin 2)) (α β : ℝ), ‖c‖ = 1 ∧
        (∀ i, α ≤ costFun (Asub i) (Matrix.toEuclideanLin (R (φ 0))ᵀ c)) ∧
        (∀ i, α ≤ costFun (Asub i) (Matrix.toEuclideanLin (R (φ 1))ᵀ c) +
          inner ℝ c (p (φ 1) - p (φ 0))) ∧
        (∀ j, supportFun (Bsub j) (Matrix.toEuclideanLin (S 0)ᵀ c) ≤ β) ∧
        (∀ j, supportFun (Bsub j) (Matrix.toEuclideanLin (S 1)ᵀ c) +
          inner ℝ c (d 1 - d 0) ≤ β) ∧
        (3 : ℝ) ≤ α - β + inner ℝ c (p (φ 0) - d 0) - (1 / 2) - (1 / 2)) ∧
      (3 : ℝ) ≤ signedDist (vehSweptVolume R p A φ 0 1) (obsSweptVolume S d B 0 1) := by
  intro R p Asub S d Bsub φ A B
  have hA_eq : A = Metric.closedBall 0 1 := by
    have hu : (⋃ _ : Fin 1, Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        Metric.closedBall 0 1 := by ext x; simp
    exact hu ▸ (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).convexHull_eq
  have hAcpt : IsCompact A := hA_eq ▸ isCompact_closedBall 0 1
  have hAne : A.Nonempty := hA_eq ▸ Metric.nonempty_closedBall.mpr zero_le_one
  have hveh : VehSweptOuterApprox R p A φ 0 1 (1 / 2) := by
    refine ⟨by norm_num, fun y hy ↦ ⟨y, ?_, 0, Metric.mem_closedBall_self (by norm_num),
      add_zero y⟩⟩
    have hvol : vehSweptVolume R p A φ 0 1 =
        convexHull ℝ (poseSet (R (φ 0)) A (p (φ 0)) ∪ poseSet (R (φ 1)) A (p (φ 1))) := by
      rw [hA_eq, show φ 0 = 0 from zero_smul ℝ _]; exact witness_lemma3_r2.2.2.2.2
    exact hvol ▸ hy
  have hobs : ObsSweptOuterApprox S d B 0 1 (1 / 2) := by
    refine ⟨by norm_num, fun y hy ↦ ?_⟩
    simp only [obsSweptVolume, mem_iUnion, exists_prop] at hy
    obtain ⟨t, ht, hy_pose⟩ := hy; obtain ⟨b, hbB, rfl⟩ := mem_poseSet_iff.mp hy_pose
    have hdt : d t = (1 - t) • d 0 + t • d 1 := by ext i; fin_cases i <;> simp [d] <;> ring
    have heq : Matrix.toEuclideanLin (S t) b + d t = (1 - t) • (b + d 0) + t • (b + d 1) := by
      rw [hdt]; simp only [S, one_toEuclideanLin_apply]
      calc b + ((1 - t) • d 0 + t • d 1)
          = ((1 - t) + t) • b + ((1 - t) • d 0 + t • d 1) := by rw [sub_add_cancel, one_smul]
        _ = (1 - t) • (b + d 0) + t • (b + d 1) := by simp only [add_smul, smul_add]; abel
    refine ⟨_, heq ▸ (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (Or.inl (mem_poseSet_iff.mpr ⟨b, hbB, by simp [S]⟩)))
      (subset_convexHull ℝ _ (Or.inr (mem_poseSet_iff.mpr ⟨b, hbB, by simp [S]⟩)))
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t),
      0, Metric.mem_closedBall_self (by norm_num), add_zero _⟩
  have hint_CO :
      (interior (convexHull ℝ (poseSet (S 0) B (d 0) ∪ poseSet (S 1) B (d 1)))).Nonempty := by
    have hsub : Metric.ball (d 0) 1 ⊆
        convexHull ℝ (poseSet (S 0) B (d 0) ∪ poseSet (S 1) B (d 1)) := fun x hx ↦
      subset_convexHull ℝ _ (Or.inl (mem_poseSet_iff.mpr ⟨x - d 0, by
        rw [show B = Metric.closedBall 0 1 from hA_eq, mem_closedBall_zero_iff, ← dist_eq_norm]
        exact (Metric.mem_ball.mp hx).le,
        by simp only [S, one_toEuclideanLin_apply, sub_add_cancel]⟩))
    refine ⟨d 0, interior_mono hsub ?_⟩
    rw [Metric.isOpen_ball.interior_eq]; exact mem_ball_self zero_lt_one
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  have hc_norm : ‖c‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [c, Fin.sum_univ_two]
  have hc_cost : costFun (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) c = -1 := by
    rw [costFun_closedBall_zero zero_le_one, hc_norm, mul_one]
  have hc_supp : supportFun (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) c = 1 := by
    rw [supportFun_closedBall_zero zero_le_one, hc_norm, mul_one]
  have hsd_hull : (3 : ℝ) + (1 / 2) + (1 / 2) ≤ signedDist
      (convexHull ℝ (poseSet (R (φ 0)) A (p (φ 0)) ∪ poseSet (R (φ 1)) A (p (φ 1))))
      (convexHull ℝ (poseSet (S 0) B (d 0) ∪ poseSet (S 1) B (d 1))) := by
    have h1c : Continuous (Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
      LinearMap.continuous_of_finiteDimensional _
    have hcost_p : ∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ c v = 0 →
        costFun (poseSet 1 A v) c = -1 := fun v hv ↦ by
      rw [poseSet_def, costFun_add_singleton (hAne.image _) (hAcpt.image h1c).isBounded,
        costFun_image_toEuclideanLin]; simp [hA_eq, hc_cost, hv]
    have hsupp_d : ∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ c v = -6 →
        supportFun (poseSet 1 B v) c = -5 := fun v hv ↦ by
      rw [poseSet_def, supportFun_add_singleton (hAne.image _) (hAcpt.image h1c).isBounded,
        supportFun_image_toEuclideanLin, hA_eq]
      simp only [Matrix.transpose_one, one_toEuclideanLin_apply, hc_supp, hv]; norm_num
    refine le_trans ?_ (costFun_sub_supportFun_le_signedDist
      ((nonempty_poseSet _ hAne _).inl).convexHull
      ((isCompact_poseSet _ hAcpt _).union (isCompact_poseSet _ hAcpt _)).convexHull.isBounded
      ((nonempty_poseSet _ hAne _).inl).convexHull
      ((isCompact_poseSet _ hAcpt _).union (isCompact_poseSet _ hAcpt _)).convexHull.isBounded
      hc_norm)
    rw [costFun_convexHull_union (nonempty_poseSet _ hAne _) (isBounded_poseSet _ hAcpt.isBounded _)
        (nonempty_poseSet _ hAne _) (isBounded_poseSet _ hAcpt.isBounded _),
      supportFun_convexHull_union (nonempty_poseSet _ hAne _)
        (isBounded_poseSet _ hAcpt.isBounded _)
        (nonempty_poseSet _ hAne _) (isBounded_poseSet _ hAcpt.isBounded _),
      hcost_p (p (φ 0)) (by simp [p, φ]),
      hcost_p (p (φ 1)) (by simp [PiLp.inner_apply, c, p, φ, Fin.sum_univ_two]),
      hsupp_d (d 0) (by simp [PiLp.inner_apply, c, d, Fin.sum_univ_two]),
      hsupp_d (d 1) (by simp [PiLp.inner_apply, c, d, Fin.sum_univ_two])]; norm_num
  refine ⟨hveh, hobs, hint_CO, hsd_hull,
    ⟨c, -1, 1, hc_norm, fun _ ↦ by simp [Asub, R, hc_cost],
      fun _ ↦ by simp [Asub, R, hc_cost, PiLp.inner_apply, c, p, φ, Fin.sum_univ_two],
      fun _ ↦ by simp [Bsub, S, hc_supp],
      fun _ ↦ by simp [Bsub, S, hc_supp, PiLp.inner_apply, c, d, Fin.sum_univ_two],
      by have : inner ℝ c (p (φ 0) - d 0) = 6 := by
           simp [PiLp.inner_apply, c, p, φ, d, Fin.sum_univ_two]
         linarith⟩,
    signedDist_sweptVolume_ge_of_outerApprox hAcpt hAne hAcpt hAne zero_le_one
      hveh hobs (Or.inl hint_CO) hsd_hull⟩

/-- Unconditional non-degenerate `ℝ²` witness for `IsDiscreteDynamics` and
`trajOptFeasible_of_step_certs`. -/
theorem witness_trajOpt_r2 :
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let A : Set (EuclideanSpace ℝ (Fin 2)) :=
      convexHull ℝ (⋃ _ : Fin 1, Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    IsDiscreteDynamics (nx := 2) (nu := 2) (fun _ u ↦ u) 1 (fun x u ↦ x + u) ∧
      TrajOptFeasible (fun _ u ↦ u) 1 0 u₀ (fun x u ↦ x + u)
        (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) (fun _ ↦ 1) (fun x ↦ x) A (fun _ ↦ 1)
        (fun t ↦ WithLp.toLp 2 ![2 * t, 6]) A 3 ![0, u₀] (fun _ ↦ u₀) (fun _ t ↦ t • u₀) := by
  intro u₀ A
  refine ⟨fun k x u ↦ ⟨fun t ↦ x + (t - (k : ℝ)) • u, ⟨by simp, fun t _ ↦ ?_⟩, by simp⟩, ?_⟩
  · simpa using (((hasDerivAt_id t).sub_const (k : ℝ)).smul_const u |>.const_add x).hasDerivWithinAt
  · refine trajOptFeasible_of_step_certs zero_le_one (fun _ ↦ isCompact_closedBall 0 1)
      (fun _ ↦ Metric.nonempty_closedBall.mpr zero_le_one) (fun _ ↦ isCompact_closedBall 0 1)
      (fun _ ↦ Metric.nonempty_closedBall.mpr zero_le_one) (r := fun _ _ ↦ 1 / 2)
      (w := fun _ ↦ 1 / 2) rfl rfl (fun k ↦ by fin_cases k; simp)
      (fun k ↦ by fin_cases k; exact ⟨by simpa using witness_lemma3_r2.1, by simp⟩)
      (fun _ ↦ le_rfl) (fun k ↦ by fin_cases k; simpa using witness_theorem2_r2.1)
      (fun k ↦ by fin_cases k; simpa using witness_theorem2_r2.2.1)
      (fun k ↦ by fin_cases k; simpa using witness_theorem2_r2.2.2.2.2.1)

end Witnesses

end Papers.arxiv_2302_09704
