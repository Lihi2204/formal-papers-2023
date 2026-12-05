module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import Papers.arxiv_2307_12044.LeaderTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Topological Ball Mass and Variational Interaction Radius (`arXiv:2307.12044`)

Formalization of the variational topological interaction radius from Section 3.1
(`\label{sec:kinetic_model_0}`, eq. `eq:radius`) of Giacomo Albi and Federica Ferrarese,
*Kinetic description of swarming dynamics with topological interaction and transient leaders*
(`AF_arxiv.tex`, `arXiv:2307.12044`):

- **Topological ball mass (`kineticBallMass`)**: decomposition across follower/leader labels,
  nonnegativity, radial monotonicity, total-mass bounds, equivalence between closed and open ball
  integrals for `1 ≤ d`, limit at infinity (`tendsto_kineticBallMass_atTop`), and right-continuity
  (`tendsto_kineticBallMass_nhdsWithin_Ici`).
- **Variational topological radius (`kineticTopologicalRadius`)**: nonnegativity, nonemptiness of
  admissible radii, attainment of the target mass threshold
  (`le_kineticBallMass_kineticTopologicalRadius`), strict positivity for `1 ≤ d` and `0 < ρStar`,
  minimality (`kineticBallMass_lt_of_lt_kineticTopologicalRadius`), and monotonicity in `ρStar`.
- **Concrete 2D witness (`uniformDiskDensity`)**: closed-form ball mass, explicit `Real.sqrt`
  formula on `(0, 1]`, and exact numerical witness at `ρStar = 1 / 4`.

## Source correspondence (`AF_arxiv.tex`, `arXiv:2307.12044`)

- Lines 282–288 (`eq:radius`): `kineticBallMass`, `kineticTopologicalRadius`, and attainment /
  minimality properties.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12044

open Filter MeasureTheory
open scoped Topology

/-! ### Topological ball mass and variational radius -/

section TopologicalRadius

variable {d : ℕ}

/-- Total phase-space mass contained in the topological ball `closedBall x r ×ˢ Set.univ`. -/
noncomputable def kineticBallMass
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  ∫ p in Metric.closedBall x r ×ˢ Set.univ, totalDensity f p

/-- Unfolding lemma for `kineticBallMass`. -/
theorem kineticBallMass_def
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    kineticBallMass f x r = ∫ p in Metric.closedBall x r ×ˢ Set.univ, totalDensity f p := by rfl

@[simp, grind =]
theorem kineticBallMass_zero_fun (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    kineticBallMass (fun (_ : Fin 2) (_ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (0 : ℝ)) x r = 0 := by
  simp [kineticBallMass_def]

/-- Decomposition of `kineticBallMass` into the sum of follower and leader ball masses. -/
theorem kineticBallMass_eq_sum
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf0 : Integrable (f 0)) (hf1 : Integrable (f 1))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    kineticBallMass f x r = ∑ lam : Fin 2,
      ∫ p in Metric.closedBall x r ×ˢ Set.univ, f lam p := by
  rw [kineticBallMass_def, Fin.sum_univ_two]
  simp_rw [totalDensity_def]
  exact integral_add hf0.integrableOn hf1.integrableOn

/-- A nonnegative density yields nonnegative `kineticBallMass`. -/
theorem kineticBallMass_nonneg
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ lam p, 0 ≤ f lam p) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    0 ≤ kineticBallMass f x r := by
  rw [kineticBallMass_def]
  exact setIntegral_nonneg (measurableSet_closedBall.prod MeasurableSet.univ)
    fun p _ ↦ by rw [totalDensity_apply]; exact add_nonneg (hf 0 p) (hf 1 p)

/-- Monotonicity of `kineticBallMass` in the radius `r`. -/
theorem kineticBallMass_mono
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ lam p, 0 ≤ f lam p) (hint : Integrable (totalDensity f))
    (x : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    kineticBallMass f x r₁ ≤ kineticBallMass f x r₂ := by
  rw [kineticBallMass_def, kineticBallMass_def]
  exact setIntegral_mono_set hint.integrableOn
    (ae_of_all _ fun p ↦ by rw [totalDensity_apply]; exact add_nonneg (hf 0 p) (hf 1 p))
    (LE.le.eventuallySubset (Set.prod_mono (Metric.closedBall_subset_closedBall hr) Set.Subset.rfl))

/-- Upper bound on `kineticBallMass` by the total phase-space integral. -/
theorem kineticBallMass_le_integral
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ lam p, 0 ≤ f lam p) (hint : Integrable (totalDensity f))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    kineticBallMass f x r ≤ ∫ p, totalDensity f p := by
  rw [kineticBallMass_def]
  exact setIntegral_le_integral hint
    (ae_of_all _ fun p ↦ by rw [totalDensity_apply]; exact add_nonneg (hf 0 p) (hf 1 p))

/-- Upper bound on `kineticBallMass` by `labelMass f 0 + labelMass f 1`. -/
theorem kineticBallMass_le_totalMass
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ lam p, 0 ≤ f lam p) (hf0 : Integrable (f 0)) (hf1 : Integrable (f 1))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    kineticBallMass f x r ≤ labelMass f 0 + labelMass f 1 := by
  have hint : Integrable (totalDensity f) := by
    rw [totalDensity_def]; exact hf0.add hf1
  exact (kineticBallMass_le_integral hf hint x r).trans_eq (integral_totalDensity hf0 hf1)

/-- For `1 ≤ d`, the closed-ball topological mass equals the open-ball integral. -/
theorem kineticBallMass_eq_ball (hd : 1 ≤ d)
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    kineticBallMass f x r = ∫ p in Metric.ball x r ×ˢ Set.univ, totalDensity f p := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdiff : (Metric.closedBall x r ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) \
      (Metric.ball x r ×ˢ Set.univ) = Metric.sphere x r ×ˢ Set.univ := by
    ext p
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_univ, and_true, Metric.mem_closedBall,
      Metric.mem_ball, Metric.mem_sphere, not_lt, le_antisymm_iff]
  have hvol : volume ((Metric.closedBall x r ×ˢ
      (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) \ (Metric.ball x r ×ˢ Set.univ)) = 0 := by
    rw [hdiff, Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_sphere volume x r,
      zero_mul]
  rw [kineticBallMass_def]
  exact setIntegral_congr_set <| ae_eq_set.2 ⟨hvol, by
    simp [Set.sdiff_eq_empty.mpr (Set.prod_mono Metric.ball_subset_closedBall Set.Subset.rfl)]⟩

/-- For `1 ≤ d`, the zero-radius topological ball mass vanishes. -/
@[simp]
theorem kineticBallMass_zero_eq_zero (hd : 1 ≤ d)
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : kineticBallMass f x 0 = 0 := by
  rw [kineticBallMass_eq_ball hd, Metric.ball_zero, Set.empty_prod, setIntegral_empty]

/-- By dominated convergence, `kineticBallMass f x r` tends to `∫ p, totalDensity f p` as
`r → +∞`. -/
theorem tendsto_kineticBallMass_atTop
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable (totalDensity f)) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (kineticBallMass f x) atTop (𝓝 (∫ p, totalDensity f p)) := by
  let F : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun r p ↦
    (Metric.closedBall x r ×ˢ Set.univ).indicator (totalDensity f) p
  have hEq : kineticBallMass f x = fun r ↦ ∫ p, F r p := by
    ext r
    rw [kineticBallMass_def,
      ← integral_indicator (measurableSet_closedBall.prod MeasurableSet.univ)]
  rw [hEq]
  refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖totalDensity f p‖) ?_ ?_
    hint.norm ?_
  · exact Eventually.of_forall fun r ↦
      hint.aestronglyMeasurable.indicator (measurableSet_closedBall.prod MeasurableSet.univ)
  · exact Eventually.of_forall fun r ↦ Eventually.of_forall fun p ↦
      norm_indicator_le_norm_self _ _
  · refine Eventually.of_forall fun p ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (dist p.1 x)] with r hr
    simp [F, Metric.mem_closedBall.mpr hr]

/-- By dominated convergence, `r ↦ kineticBallMass f x r` is right-continuous at every `r`. -/
theorem tendsto_kineticBallMass_nhdsWithin_Ici
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable (totalDensity f)) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Tendsto (kineticBallMass f x) (𝓝[Set.Ici r] r) (𝓝 (kineticBallMass f x r)) := by
  let F : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun s p ↦
    (Metric.closedBall x s ×ˢ Set.univ).indicator (totalDensity f) p
  have hEq : kineticBallMass f x = fun s ↦ ∫ p, F s p := by
    ext s
    rw [kineticBallMass_def,
      ← integral_indicator (measurableSet_closedBall.prod MeasurableSet.univ)]
  rw [hEq]
  refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖totalDensity f p‖) ?_ ?_
    hint.norm ?_
  · exact Eventually.of_forall fun s ↦
      hint.aestronglyMeasurable.indicator (measurableSet_closedBall.prod MeasurableSet.univ)
  · exact Eventually.of_forall fun s ↦ Eventually.of_forall fun p ↦
      norm_indicator_le_norm_self _ _
  · refine Eventually.of_forall fun p ↦ tendsto_const_nhds.congr' ?_
    by_cases hp : p.1 ∈ Metric.closedBall x r
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : p.1 ∈ Metric.closedBall x s := Metric.closedBall_subset_closedBall hs hp
      simp [F, hp, hs']
    · have hlt : r < dist p.1 x := not_le.mp (by simpa [Metric.mem_closedBall] using hp)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
      have hs' : p.1 ∉ Metric.closedBall x s := by
        simpa [Metric.mem_closedBall] using not_le_of_gt hs
      simp [F, hp, hs']

/-- Variational topological interaction radius `r^*(x)` capturing at least `ρStar` of the
phase-space mass. -/
noncomputable def kineticTopologicalRadius
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ρStar : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ρStar ≤ kineticBallMass f x r}

/-- Unfolding lemma for `kineticTopologicalRadius`. -/
theorem kineticTopologicalRadius_def
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ρStar : ℝ) :
    kineticTopologicalRadius f x ρStar =
      sInf {r : ℝ | 0 < r ∧ ρStar ≤ kineticBallMass f x r} := by rfl

/-- The admissible radius set in `kineticTopologicalRadius` is bounded below by `0`. -/
theorem kineticTopologicalRadius_bddBelow
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ρStar : ℝ) :
    BddBelow {r : ℝ | 0 < r ∧ ρStar ≤ kineticBallMass f x r} :=
  ⟨0, fun _ hr ↦ hr.1.le⟩

/-- Nonnegativity of `kineticTopologicalRadius`. -/
theorem kineticTopologicalRadius_nonneg
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ρStar : ℝ) :
    0 ≤ kineticTopologicalRadius f x ρStar :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- When `ρStar` is strictly below the total phase-space integral, the admissible radius set
is nonempty. -/
theorem kineticTopologicalRadius_set_nonempty
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable (totalDensity f)) (x : EuclideanSpace ℝ (Fin d)) {ρStar : ℝ}
    (hρ : ρStar < ∫ p, totalDensity f p) :
    {r : ℝ | 0 < r ∧ ρStar ≤ kineticBallMass f x r}.Nonempty := by
  have hev := (tendsto_kineticBallMass_atTop hint x).eventually (le_mem_nhds hρ)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev
  exact ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hR _ (le_max_left _ _)⟩

/-- Attainment of the target mass threshold at `kineticTopologicalRadius` by right-continuity. -/
theorem le_kineticBallMass_kineticTopologicalRadius
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable (totalDensity f)) (x : EuclideanSpace ℝ (Fin d)) {ρStar : ℝ}
    (hne : {r : ℝ | 0 < r ∧ ρStar ≤ kineticBallMass f x r}.Nonempty) :
    ρStar ≤ kineticBallMass f x (kineticTopologicalRadius f x ρStar) := by
  let S : Set ℝ := {r : ℝ | 0 < r ∧ ρStar ≤ kineticBallMass f x r}
  let rStar := kineticTopologicalRadius f x ρStar
  have hb : BddBelow S := kineticTopologicalRadius_bddBelow f x ρStar
  have hex : ∀ n : ℕ, ∃ r ∈ S, r < rStar + 1 / ((n : ℝ) + 1) := fun n ↦
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right rStar (by positivity))
  choose r hrMem hrLt using hex
  have hrLe : ∀ n : ℕ, rStar ≤ r n := fun n ↦ csInf_le hb (hrMem n)
  have htend0 : Tendsto (fun n : ℕ ↦ rStar + 1 / ((n : ℝ) + 1)) atTop (𝓝 rStar) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htendR : Tendsto r atTop (𝓝[Set.Ici rStar] rStar) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds htend0 hrLe fun n ↦ (hrLt n).le,
      Eventually.of_forall hrLe⟩
  exact ge_of_tendsto ((tendsto_kineticBallMass_nhdsWithin_Ici hint x rStar).comp htendR)
    (Eventually.of_forall fun n ↦ (hrMem n).2)

/-- Strict positivity of `kineticTopologicalRadius` when `1 ≤ d`, `0 < ρStar`, and the
admissible radius set is nonempty. -/
theorem kineticTopologicalRadius_pos (hd : 1 ≤ d)
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable (totalDensity f)) (x : EuclideanSpace ℝ (Fin d)) {ρStar : ℝ}
    (hρ : 0 < ρStar) (hne : {r : ℝ | 0 < r ∧ ρStar ≤ kineticBallMass f x r}.Nonempty) :
    0 < kineticTopologicalRadius f x ρStar := by
  refine lt_of_le_of_ne (kineticTopologicalRadius_nonneg f x ρStar) ?_
  intro h0
  have hle := le_kineticBallMass_kineticTopologicalRadius hint x hne
  rw [← h0, kineticBallMass_zero_eq_zero hd] at hle
  linarith

/-- Under `1 ≤ d` and `0 < ρStar`, `kineticTopologicalRadius` belongs to the admissible set
(it is an attained minimum). -/
theorem kineticTopologicalRadius_mem (hd : 1 ≤ d)
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable (totalDensity f)) (x : EuclideanSpace ℝ (Fin d)) {ρStar : ℝ}
    (hρ : 0 < ρStar) (hne : {r : ℝ | 0 < r ∧ ρStar ≤ kineticBallMass f x r}.Nonempty) :
    kineticTopologicalRadius f x ρStar ∈ {r : ℝ | 0 < r ∧ ρStar ≤ kineticBallMass f x r} :=
  ⟨kineticTopologicalRadius_pos hd hint x hρ hne,
    le_kineticBallMass_kineticTopologicalRadius hint x hne⟩

/-- Minimality of `kineticTopologicalRadius`: every `0 < r < r^*(x)` captures strictly less
mass than `ρStar`. -/
theorem kineticBallMass_lt_of_lt_kineticTopologicalRadius
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {ρStar r : ℝ} (hr0 : 0 < r)
    (hr : r < kineticTopologicalRadius f x ρStar) :
    kineticBallMass f x r < ρStar := by
  by_contra hge
  push Not at hge
  exact not_le_of_gt hr
    (csInf_le (kineticTopologicalRadius_bddBelow f x ρStar) ⟨hr0, hge⟩)

/-- Monotonicity of `kineticTopologicalRadius` in the target mass `ρStar`. -/
theorem kineticTopologicalRadius_mono
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (hne : {r : ℝ | 0 < r ∧ ρ₂ ≤ kineticBallMass f x r}.Nonempty) :
    kineticTopologicalRadius f x ρ₁ ≤ kineticTopologicalRadius f x ρ₂ :=
  csInf_le_csInf (kineticTopologicalRadius_bddBelow f x ρ₁) hne
    fun _ hr ↦ ⟨hr.1, hρ.trans hr.2⟩

/-- Concrete 2D uniform-disk phase-space probability density: equal follower and leader masses
(`1 / 2` each) supported uniformly on `closedBall 0 1 ×ˢ closedBall 0 1`. -/
noncomputable def uniformDiskDensity :
    Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦
  (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
    fun _ ↦ 1 / (2 * Real.pi ^ 2)

/-- Unfolding lemma for `uniformDiskDensity`. -/
theorem uniformDiskDensity_def (lam : Fin 2) :
    uniformDiskDensity lam =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
        fun _ ↦ 1 / (2 * Real.pi ^ 2) := by rfl

@[simp, grind =]
theorem uniformDiskDensity_apply (lam : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    uniformDiskDensity lam p =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
        (fun _ ↦ 1 / (2 * Real.pi ^ 2)) p := by rfl

/-- Nonnegativity of `uniformDiskDensity`. -/
theorem uniformDiskDensity_nonneg (lam : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    0 ≤ uniformDiskDensity lam p := by
  dsimp only [uniformDiskDensity]
  by_cases hp : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  · rw [Set.indicator_of_mem hp]; positivity
  · simp [Set.indicator_of_notMem hp]

/-- Total density of `uniformDiskDensity`. -/
theorem totalDensity_uniformDiskDensity :
    totalDensity uniformDiskDensity =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
        fun _ ↦ 1 / Real.pi ^ 2 := by
  ext p
  rw [totalDensity_apply]
  by_cases hp : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  · simp [uniformDiskDensity, hp]; ring
  · simp [uniformDiskDensity, hp]

private lemma volume_real_closedBall_fin_two (r : ℝ) (hr : 0 ≤ r) :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) = r ^ 2 * Real.pi := by
  rw [Measure.real_def, EuclideanSpace.volume_closedBall_fin_two,
    ← ENNReal.ofReal_pow hr 2, ← ENNReal.ofReal_mul (sq_nonneg r),
    ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg r) Real.pi_pos.le)]

/-- Exact ball mass of `uniformDiskDensity` around the origin. -/
theorem kineticBallMass_uniformDiskDensity (r : ℝ) :
    kineticBallMass uniformDiskDensity 0 r =
      if r ≤ 0 then 0 else if r ≤ 1 then r ^ 2 else 1 := by
  let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hB₁_vol : volume.real B₁ = Real.pi := by
    simpa [B₁] using volume_real_closedBall_fin_two 1 zero_le_one
  have hB₁_meas : MeasurableSet (B₁ ×ˢ B₁) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  rw [kineticBallMass_def, totalDensity_uniformDiskDensity,
    setIntegral_indicator hB₁_meas, setIntegral_const, smul_eq_mul,
    show (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ×ˢ Set.univ) ∩ (B₁ ×ˢ B₁) =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ B₁) ×ˢ B₁ by
      ext p; simp [Set.mem_inter_iff, and_assoc]]
  rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    ← Measure.real_def, ← Measure.real_def, hB₁_vol]
  split_ifs with hr0 hr1
  · have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ B₁ ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
      Set.inter_subset_left.trans (Metric.closedBall_subset_closedBall hr0)
    have h0 : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ B₁) = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      rw [Measure.real_def]
      calc (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ B₁)).toReal
          ≤ (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 0)).toReal :=
            ENNReal.toReal_mono (by simp) (measure_mono hsub)
        _ = 0 := by simp
    simp [h0]
  · have hr0' : 0 ≤ r := le_of_not_ge hr0
    rw [Set.inter_eq_left.mpr (Metric.closedBall_subset_closedBall hr1),
      volume_real_closedBall_fin_two r hr0']
    field_simp [Real.pi_pos.ne']
  · have h1r : 1 ≤ r := le_of_not_ge hr1
    rw [Set.inter_eq_right.mpr (Metric.closedBall_subset_closedBall h1r), hB₁_vol]
    field_simp [Real.pi_pos.ne']

/-- Explicit closed-form `kineticTopologicalRadius` for `uniformDiskDensity` on `(0, 1]`. -/
theorem kineticTopologicalRadius_uniformDiskDensity {ρStar : ℝ}
    (hρ0 : 0 < ρStar) (hρ1 : ρStar ≤ 1) :
    kineticTopologicalRadius uniformDiskDensity 0 ρStar = Real.sqrt ρStar := by
  have hS : {r : ℝ | 0 < r ∧ ρStar ≤ kineticBallMass uniformDiskDensity 0 r} =
      Set.Ici (Real.sqrt ρStar) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, kineticBallMass_uniformDiskDensity]
    constructor
    · rintro ⟨hr0, hr⟩
      have hnot : ¬r ≤ 0 := not_le_of_gt hr0
      simp only [hnot, ite_false] at hr
      split_ifs at hr with hr1
      · exact Real.sqrt_le_iff.mpr ⟨hr0.le, hr⟩
      · exact (Real.sqrt_le_one.mpr hρ1).trans (le_of_not_ge hr1)
    · intro hr
      have hr0 : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr hρ0) hr
      have hnot : ¬r ≤ 0 := not_le_of_gt hr0
      refine ⟨hr0, ?_⟩
      simp only [hnot, ite_false]
      split_ifs with hr1
      · rw [← Real.sqrt_le_left hr0.le]; exact hr
      · exact hρ1
  rw [kineticTopologicalRadius_def, hS, csInf_Ici]

/-- Concrete numerical witness for `kineticTopologicalRadius` at `ρStar = 1 / 4`. -/
theorem kineticTopologicalRadius_uniformDiskDensity_witness :
    kineticTopologicalRadius uniformDiskDensity 0 (1 / 4) = 1 / 2 ∧
      kineticBallMass uniformDiskDensity 0 (1 / 2) = 1 / 4 := by
  have hrad : kineticTopologicalRadius uniformDiskDensity 0 (1 / 4) = 1 / 2 := by
    rw [kineticTopologicalRadius_uniformDiskDensity (by norm_num) (by norm_num),
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hrad, ?_⟩
  rw [kineticBallMass_uniformDiskDensity]
  norm_num

end TopologicalRadius

end Papers.arxiv_2307_12044
