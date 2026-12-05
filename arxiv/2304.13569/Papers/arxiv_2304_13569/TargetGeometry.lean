module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Semiconcavity for the minimum time problem in presence of time delay effects",
   arXiv:2304.13569 (v2), https://arxiv.org/abs/2304.13569, DOI:
   https://doi.org/10.3934/mcrf.2024061. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13569.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Target-Collar Semiconcavity Geometry and Concrete Witness Systems

Geometric relationships between uniform collar midpoint semiconcavity (`HasCollarSemiconcaveDist`)
and exterior subset semiconcavity (`IsSemiconcaveOnSet (interior K)ᶜ (Metric.infDist · K)`),
together with concrete target and control-system witnesses in dimensions $1$ and $2$.

## Main declarations

- **Collar semiconcavity implies exterior subset semiconcavity**:
  - `Papers.arxiv_2304_13569.HasCollarSemiconcaveDist.isSemiconcaveOnSet_compl_interior`.
- **Accumulating-intervals target separating exterior and collar distance semiconcavity**:
  - `Papers.arxiv_2304_13569.accumulatingTarget`,
    `Papers.arxiv_2304_13569.accumulatingTarget_def`,
    `Papers.arxiv_2304_13569.mem_accumulatingTarget_iff`,
    `Papers.arxiv_2304_13569.accumulatingTarget_nonempty`,
    `Papers.arxiv_2304_13569.isCompact_accumulatingTarget`,
    `Papers.arxiv_2304_13569.zero_mem_frontier_accumulatingTarget`.
  - `Papers.arxiv_2304_13569.infDist_accumulatingTarget_of_mem_gap`,
    `Papers.arxiv_2304_13569.infDist_accumulatingTarget_gap_point`,
    `Papers.arxiv_2304_13569.notMem_accumulatingTarget_gap_point`,
    `Papers.arxiv_2304_13569.infDist_accumulatingTarget_two_mul_gap_point`.
  - `Papers.arxiv_2304_13569.isSemiconcaveOnSet_infDist_accumulatingTarget`,
    `Papers.arxiv_2304_13569.not_hasCollarSemiconcaveDist_accumulatingTarget`.
  - `Papers.arxiv_2304_13569.isBoundedLipschitzDynamics_snd_unitBall`,
    `Papers.arxiv_2304_13569.isUniformlyC11InState_snd_unitBall`,
    `Papers.arxiv_2304_13569.hasLocallyLipschitzFDerivInState_snd_unitBall`,
    `Papers.arxiv_2304_13569.hasPetrovCondition_snd_accumulatingTarget`.
- **Scalar-semiconcave kink dynamics separating $(H_3)$ formulations**:
  - `Papers.arxiv_2304_13569.kinkDrift`, `Papers.arxiv_2304_13569.kinkDrift_def`,
    `Papers.arxiv_2304_13569.kinkDrift_of_abs_le`,
    `Papers.arxiv_2304_13569.kinkDrift_of_lt_abs`,
    `Papers.arxiv_2304_13569.kinkDrift_zero`, `Papers.arxiv_2304_13569.kinkDrift_neg`,
    `Papers.arxiv_2304_13569.abs_kinkDrift_le`,
    `Papers.arxiv_2304_13569.kinkDrift_lipschitz`,
    `Papers.arxiv_2304_13569.kinkDrift_second_diff_le`.
  - `Papers.arxiv_2304_13569.kinkDynamics`, `Papers.arxiv_2304_13569.kinkDynamics_def`,
    `Papers.arxiv_2304_13569.kinkDynamics_apply_zero`,
    `Papers.arxiv_2304_13569.isBoundedLipschitzDynamics_kinkDynamics`,
    `Papers.arxiv_2304_13569.isUniformlyScalarSemiconcaveInState_kinkDynamics`,
    `Papers.arxiv_2304_13569.not_isUniformlyC11InState_kinkDynamics`,
    `Papers.arxiv_2304_13569.not_hasLocallyLipschitzFDerivInState_kinkDynamics`,
    `Papers.arxiv_2304_13569.hasPetrovCondition_kinkDynamics`.
- **Two-dimensional nonlinear state-dependent witness dynamics**:
  - `Papers.arxiv_2304_13569.dampedControlDynamics`,
    `Papers.arxiv_2304_13569.dampedControlDynamics_def`,
    `Papers.arxiv_2304_13569.dampedControlDynamics_zero_left`,
    `Papers.arxiv_2304_13569.dampedControlDynamics_apply`,
    `Papers.arxiv_2304_13569.isBoundedLipschitzDynamics_dampedControlDynamics`,
    `Papers.arxiv_2304_13569.isUniformlyC11InState_dampedControlDynamics`,
    `Papers.arxiv_2304_13569.hasLocallyLipschitzFDerivInState_dampedControlDynamics`,
    `Papers.arxiv_2304_13569.hasPetrovCondition_dampedControlDynamics`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2304.13569v2`):

- Section 2 and Section 4: comparison between
  semiconcavity of $d_{\mathcal{K}}$ on $\mathbb{R}^n \setminus \mathring{\mathcal{K}}$ and uniform
  midpoint semiconcavity on $\mathcal{K}_r \setminus \mathring{\mathcal{K}}$
  (`Papers.arxiv_2304_13569.HasCollarSemiconcaveDist.isSemiconcaveOnSet_compl_interior`,
  `Papers.arxiv_2304_13569.accumulatingTarget`,
  `Papers.arxiv_2304_13569.isSemiconcaveOnSet_infDist_accumulatingTarget`,
  `Papers.arxiv_2304_13569.not_hasCollarSemiconcaveDist_accumulatingTarget`).
- Section 2.1 (`\label{CS}`, `main.tex:141`) and Section 4: concrete realizations
  and separation of Hypotheses $(H_1)$–$(H_4)$ (`Papers.arxiv_2304_13569.kinkDynamics`,
  `Papers.arxiv_2304_13569.dampedControlDynamics`,
  `Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState`).

## Formalization Notes

In `arXiv:2304.13569v2` (`main.tex:576-591`), Section 4 infers
`\label{dk}` from semiconcavity of $d_{\mathcal{K}}$ on
$\mathbb{R}^n \setminus \mathring{\mathcal{K}}$ and compactness of
$\mathcal{K}$. While `\label{dk} \implies \label{neccond}` holds for every nonempty compact target
in a real inner product space
(`Papers.arxiv_2304_13569.HasCollarSemiconcaveDist.isSemiconcaveOnSet_compl_interior`),
`Papers.arxiv_2304_13569.accumulatingTarget` exhibits a nonempty compact subset of $\mathbb{R}^1$
satisfying `\label{neccond}` (and $(H_1)$–$(H_4)$ under unit-ball identity dynamics, including
`Papers.arxiv_2304_13569.hasLocallyLipschitzFDerivInState_snd_unitBall`) for which `\label{dk}`
fails near $0 \in \partial\mathcal{K}$. Regarding $(H_3)$, `arXiv:2304.13569v2`
(`main.tex:141`) updated $(H_3)$ to require existence and uniform
local Lipschitz continuity of the spatial derivative
(`Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState`). Both
`Papers.arxiv_2304_13569.dampedControlDynamics`
(`Papers.arxiv_2304_13569.hasLocallyLipschitzFDerivInState_dampedControlDynamics`,
`Papers.arxiv_2304_13569.isUniformlyC11InState_dampedControlDynamics`) and the unit-ball identity
dynamics satisfy this updated $(H_3)$ (together with $(H_1)$, $(H_2)$, $(H_4)$, and `\label{3t}`),
whereas `Papers.arxiv_2304_13569.kinkDynamics` satisfies $(H_1)$, $(H_2)$, $(H_4)$, and one-sided
scalar semiconcavity (`Papers.arxiv_2304_13569.IsUniformlyScalarSemiconcaveInState`) while
refuting both `Papers.arxiv_2304_13569.IsUniformlyC11InState` and
`Papers.arxiv_2304_13569.HasLocallyLipschitzFDerivInState`
(`Papers.arxiv_2304_13569.not_hasLocallyLipschitzFDerivInState_kinkDynamics`), showing why $(H_3)$
cannot be weakened back to one-sided scalar semiconcavity.
-/

@[expose] public section

namespace Papers.arxiv_2304_13569

/-! ### Collar Semiconcavity Implies Exterior Subset Semiconcavity -/

section CollarToExterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Helper criterion for `HasPetrovCondition` toward a nonempty compact target `K` whenever every
unit normal `ν` admits an inward-pointing control `u ∈ U` uniformly in `z`. -/
private lemma hasPetrovCondition_of_unit_normal {F : Type*} {f : E → F → E} {U : Set F}
    {K : Set E} {μ σ : ℝ} (hKne : K.Nonempty) (hKcomp : IsCompact K) (hμ : 0 < μ) (hσ : 0 < σ)
    (hctrl : ∀ z, ∀ ν : E, ‖ν‖ = 1 → ∃ u ∈ U, inner ℝ (f z u) ν ≤ -μ) :
    HasPetrovCondition f U K μ σ := by
  rw [hasPetrovCondition_iff]
  refine ⟨hμ, hσ, fun z hz ↦ ?_⟩
  obtain ⟨π, hπK, hπdist⟩ := hKcomp.exists_infDist_eq_dist hKne z
  rw [dist_eq_norm] at hπdist
  have hnorm_pos : 0 < ‖z - π‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hz.2 (h ▸ hπK))
  have hν_norm : ‖‖z - π‖⁻¹ • (z - π)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hnorm_pos.ne']
  obtain ⟨u, huU, hinner⟩ := hctrl z (‖z - π‖⁻¹ • (z - π)) hν_norm
  exact ⟨u, huU, π, hπK, hπdist, hinner⟩

/-- For any nonempty compact target `K` in a real inner product space, uniform midpoint
semiconcavity of `Metric.infDist · K` on a collar around `K` (`HasCollarSemiconcaveDist K`)
implies subset semiconcavity of `Metric.infDist · K` on the exterior `(interior K)ᶜ`. -/
theorem HasCollarSemiconcaveDist.isSemiconcaveOnSet_compl_interior {K : Set E}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hcol : HasCollarSemiconcaveDist K) :
    IsSemiconcaveOnSet (interior K)ᶜ (fun z ↦ Metric.infDist z K) := by
  rw [isSemiconcaveOnSet_iff]
  rw [hasCollarSemiconcaveDist_iff] at hcol
  obtain ⟨r, hr, c, hc, hcol⟩ := hcol
  refine ⟨(Metric.continuous_infDist_pt K).continuousOn, fun C _ _ hCsub ↦ ?_⟩
  let c₀ : ℝ := max (4 / r) (4 * c)
  refine ⟨c₀, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x h hx hxp hxm ↦ ?_⟩
  have hx_out : x ∉ interior K := hCsub (subset_closure hx)
  have hxp_out : x + h ∉ interior K := hCsub (subset_closure hxp)
  have hxm_out : x - h ∉ interior K := hCsub (subset_closure hxm)
  have hlip_p : Metric.infDist (x + h) K ≤ Metric.infDist x K + ‖h‖ := by
    simpa using Metric.infDist_le_infDist_add_dist (x := x + h) (y := x) (s := K)
  have hlip_m : Metric.infDist (x - h) K ≤ Metric.infDist x K + ‖h‖ := by
    simpa using Metric.infDist_le_infDist_add_dist (x := x - h) (y := x) (s := K)
  rcases le_or_gt (r / 2) ‖h‖ with hh | hh
  · have hsq : 2 * ‖h‖ ≤ (4 / r) * ‖h‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      nlinarith [norm_nonneg h]
    have hmax : (4 / r) * ‖h‖ ^ 2 ≤ c₀ * ‖h‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖h‖)
    linarith
  · rcases lt_or_ge (Metric.infDist x K) (r / 2) with hdx | hdx
    · have hxp_col : x + h ∈ targetCollar K r \ interior K :=
        ⟨mem_targetCollar_iff.mpr (by linarith), hxp_out⟩
      have hxm_col : x - h ∈ targetCollar K r \ interior K :=
        ⟨mem_targetCollar_iff.mpr (by linarith), hxm_out⟩
      have hmid : (1 / 2 : ℝ) • ((x + h) + (x - h)) = x := by module
      have hdiff : ‖(x + h) - (x - h)‖ = 2 * ‖h‖ := by
        rw [show (x + h) - (x - h) = (2 : ℝ) • h by module, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg two_pos.le]
      have hbound := hcol (x + h) hxp_col (x - h) hxm_col (hmid.symm ▸ hx_out)
      rw [hmid, hdiff] at hbound
      have hmax : (4 * c) * ‖h‖ ^ 2 ≤ c₀ * ‖h‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖h‖)
      linarith
    · obtain ⟨π, hπK, hπdist⟩ := hKcomp.exists_infDist_eq_dist hKne x
      let a : E := (x + h) - π
      let b : E := (x - h) - π
      have ha_le : Metric.infDist (x + h) K ≤ ‖a‖ := by
        simpa [a, dist_eq_norm] using Metric.infDist_le_dist_of_mem hπK
      have hb_le : Metric.infDist (x - h) K ≤ ‖b‖ := by
        simpa [b, dist_eq_norm] using Metric.infDist_le_dist_of_mem hπK
      have hnorm_add : ‖a + b‖ = 2 * Metric.infDist x K := by
        rw [show a + b = (2 : ℝ) • (x - π) by dsimp [a, b]; module, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg two_pos.le, hπdist, dist_eq_norm]
      have hnorm_sub : ‖a - b‖ = 2 * ‖h‖ := by
        rw [show a - b = (2 : ℝ) • h by dsimp [a, b]; module, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg two_pos.le]
      have hpar := parallelogram_law_with_norm_mul ℝ a b
      have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      have hquad : (2 * r) * (‖a‖ + ‖b‖ - ‖a + b‖) ≤ 4 * ‖h‖ ^ 2 := by
        have hprod : 0 ≤ (‖a‖ + ‖b‖ + ‖a + b‖ - 2 * r) * (‖a‖ + ‖b‖ - ‖a + b‖) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
      have hdiv : ‖a‖ + ‖b‖ - ‖a + b‖ ≤ (2 / r) * ‖h‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith
      have h24 : (2 / r) * ‖h‖ ^ 2 ≤ c₀ * ‖h‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          ((div_le_div_of_nonneg_right (by norm_num) hr.le).trans (le_max_left _ _))
          (sq_nonneg ‖h‖)
      linarith

end CollarToExterior

/-! ### Accumulating-Intervals Target Separating Exterior and Collar Semiconcavity -/

section AccumulatingTarget

private lemma euclidean1_eq_smul_single (z : EuclideanSpace ℝ (Fin 1)) :
    z = (z 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i; rw [Fin.eq_zero i]; simp

private lemma smul_single_one_apply (a : ℝ) :
    (a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = a := by simp

private lemma euclidean1_norm_single_one :
    ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0

private lemma euclidean1_norm_eq_abs (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  conv_lhs => rw [euclidean1_eq_smul_single z]
  rw [norm_smul, euclidean1_norm_single_one, Real.norm_eq_abs, mul_one]

private lemma euclidean1_dist_eq_abs (z w : EuclideanSpace ℝ (Fin 1)) :
    dist z w = |z 0 - w 0| := by
  rw [dist_eq_norm, euclidean1_norm_eq_abs]; rfl

private lemma continuous_coord0 : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous

/-- One-dimensional compact target in `EuclideanSpace ℝ (Fin 1)` consisting of `[-1, 0]` together
with the accumulating sequence of intervals `[(1 / 4) ^ m, (3 / 2) * (1 / 4) ^ m]` for `m ≥ 1`. -/
def accumulatingTarget : Set (EuclideanSpace ℝ (Fin 1)) :=
  {z | z 0 ∈ Set.Icc (-1 : ℝ) 0 ∨
    ∃ m : ℕ, 1 ≤ m ∧ z 0 ∈ Set.Icc ((1 / 4 : ℝ) ^ m) ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ m)}

theorem accumulatingTarget_def :
    accumulatingTarget =
      {z | z 0 ∈ Set.Icc (-1 : ℝ) 0 ∨
        ∃ m : ℕ, 1 ≤ m ∧ z 0 ∈ Set.Icc ((1 / 4 : ℝ) ^ m) ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ m)} :=
  rfl

@[simp, grind =]
theorem mem_accumulatingTarget_iff {z : EuclideanSpace ℝ (Fin 1)} :
    z ∈ accumulatingTarget ↔
      z 0 ∈ Set.Icc (-1 : ℝ) 0 ∨
        ∃ m : ℕ, 1 ≤ m ∧ z 0 ∈ Set.Icc ((1 / 4 : ℝ) ^ m) ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ m) :=
  Iff.rfl

private lemma zero_mem_accumulatingTarget : (0 : EuclideanSpace ℝ (Fin 1)) ∈ accumulatingTarget :=
  Or.inl ⟨by norm_num, le_rfl⟩

/-- The accumulating-intervals target `accumulatingTarget` is nonempty. -/
theorem accumulatingTarget_nonempty : accumulatingTarget.Nonempty :=
  ⟨0, zero_mem_accumulatingTarget⟩

private lemma coord_bounds_of_mem_accumulatingTarget {z : EuclideanSpace ℝ (Fin 1)}
    (hz : z ∈ accumulatingTarget) : -1 ≤ z 0 ∧ z 0 ≤ 3 / 8 := by
  rcases hz with ⟨hlo, hhi⟩ | ⟨m, hm, hlo, hhi⟩
  · exact ⟨hlo, hhi.trans (by norm_num)⟩
  · have hpow_nonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m := by positivity
    have hpow_le : (1 / 4 : ℝ) ^ m ≤ (1 / 4 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hm
    exact ⟨by linarith, by linarith⟩

private lemma isClosed_accumulatingTarget : IsClosed accumulatingTarget := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  rcases lt_trichotomy (z 0) 0 with hneg | hzero | hpos
  · let S₀ : Set (EuclideanSpace ℝ (Fin 1)) := {w | w 0 ∈ Set.Icc (-1 : ℝ) 0}
    have hmem_clos : z ∈ closure S₀ := by
      rw [Metric.mem_closure_iff] at hz ⊢
      intro ε hε
      obtain ⟨w, hwK, hzw⟩ := hz (min ε (-z 0)) (lt_min hε (neg_pos.mpr hneg))
      refine ⟨w, ?_, hzw.trans_le (min_le_left _ _)⟩
      rcases hwK with hw0 | ⟨m, _, hlo, _⟩
      · exact hw0
      · have hdist : |z 0 - w 0| < -z 0 :=
          (euclidean1_dist_eq_abs z w ▸ hzw).trans_le (min_le_right _ _)
        have hw_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ m := by positivity
        linarith [(abs_lt.mp hdist).1]
    have hclosed0 : IsClosed S₀ := isClosed_Icc.preimage continuous_coord0
    have hz_mem : z ∈ S₀ := by rwa [← hclosed0.closure_eq]
    exact Or.inl hz_mem
  · exact (by rw [euclidean1_eq_smul_single z, hzero, zero_smul] : z = 0) ▸
      zero_mem_accumulatingTarget
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hpos) (by norm_num : (1 / 4 : ℝ) < 1)
    let F : Set (EuclideanSpace ℝ (Fin 1)) :=
      ⋃ m ∈ Finset.Icc 1 (N + 1),
        {w | w 0 ∈ Set.Icc ((1 / 4 : ℝ) ^ m) ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ m)}
    have hF_closed : IsClosed F :=
      (Finset.Icc 1 (N + 1)).finite_toSet.isClosed_biUnion fun _ _ ↦
        isClosed_Icc.preimage continuous_coord0
    have hz_closF : z ∈ closure F := by
      rw [Metric.mem_closure_iff] at hz ⊢
      intro ε hε
      obtain ⟨w, hwK, hzw⟩ := hz (min ε (z 0 / 2)) (lt_min hε (half_pos hpos))
      have hw_gt : z 0 / 2 < w 0 := by
        have hdist : |z 0 - w 0| < z 0 / 2 :=
          (euclidean1_dist_eq_abs z w ▸ hzw).trans_le (min_le_right _ _)
        linarith [(abs_lt.mp hdist).2]
      refine ⟨w, ?_, hzw.trans_le (min_le_left _ _)⟩
      rcases hwK with ⟨_, hhi⟩ | ⟨m, hm, hlo, hhi⟩
      · linarith
      · refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm, ?_⟩, hlo, hhi⟩
        by_contra! hm_gt
        have hpow_le : (1 / 4 : ℝ) ^ m ≤ (1 / 4 : ℝ) ^ (N + 2) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hm_gt
        have hpow_N1 : (1 / 4 : ℝ) ^ (N + 1) ≤ (1 / 4 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N)
        have hpow_eq : (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ (N + 2) =
            (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ (N + 1) := by ring
        linarith
    obtain ⟨m, hmF, hw_mem⟩ := Set.mem_iUnion₂.mp (hF_closed.closure_eq ▸ hz_closF)
    exact Or.inr ⟨m, (Finset.mem_Icc.mp hmF).1, hw_mem⟩

/-- The accumulating-intervals target `accumulatingTarget` is compact. -/
theorem isCompact_accumulatingTarget : IsCompact accumulatingTarget := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_accumulatingTarget, ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, euclidean1_norm_eq_abs, abs_le]
  exact ⟨(coord_bounds_of_mem_accumulatingTarget hz).1,
    (coord_bounds_of_mem_accumulatingTarget hz).2.trans (by norm_num)⟩

private lemma gap_disjoint_accumulatingTarget {m : ℕ} {z : EuclideanSpace ℝ (Fin 1)}
    (hz : z ∈ accumulatingTarget) :
    z 0 ≤ (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ (m + 1) ∨ (1 / 4 : ℝ) ^ m ≤ z 0 := by
  rcases hz with ⟨_, hhi⟩ | ⟨k, _, hlo, hhi⟩
  · exact Or.inl (hhi.trans (by positivity))
  · rcases le_or_gt (m + 1) k with hmk | hkm
    · have hpow : (1 / 4 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ (m + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hmk
      exact Or.inl (by linarith)
    · have hpow : (1 / 4 : ℝ) ^ m ≤ (1 / 4 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.lt_succ_iff.mp hkm)
      exact Or.inr (by linarith)

/-- The origin `0` belongs to the topological frontier of `accumulatingTarget`. -/
theorem zero_mem_frontier_accumulatingTarget :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ frontier accumulatingTarget := by
  refine ⟨subset_closure zero_mem_accumulatingTarget, fun h_int ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h_int)
  obtain ⟨m, hm_lt⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 4 : ℝ) < 1)
  set a : ℝ := (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (m + 1) with ha_def
  have ha_pos : 0 < a := by positivity
  have hpow : (1 / 4 : ℝ) ^ (m + 1) ≤ (1 / 4 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ m)
  have hz_ball : a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, euclidean1_norm_eq_abs, smul_single_one_apply,
      abs_of_pos ha_pos]
    linarith [ha_def]
  have hgap := gap_disjoint_accumulatingTarget (m := m + 1) (hball hz_ball)
  rw [smul_single_one_apply, show (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ (m + 2) =
    (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ (m + 1) by rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]; ring]
    at hgap
  have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (m + 1) := by positivity
  rcases hgap with hle | hge <;> linarith [ha_def]

/-- Exact formula for `Metric.infDist z accumulatingTarget` whenever `z 0` lies in the `m`-th
closed gap `[(3 / 2) * (1 / 4) ^ (m + 1), (1 / 4) ^ m]` (`1 ≤ m`). -/
theorem infDist_accumulatingTarget_of_mem_gap {m : ℕ} (hm : 1 ≤ m)
    {z : EuclideanSpace ℝ (Fin 1)}
    (hz : z 0 ∈ Set.Icc ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ (m + 1)) ((1 / 4 : ℝ) ^ m)) :
    Metric.infDist z accumulatingTarget =
      min (z 0 - (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ (m + 1)) ((1 / 4 : ℝ) ^ m - z 0) := by
  set aL : ℝ := (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ (m + 1) with haL_def
  set aR : ℝ := (1 / 4 : ℝ) ^ m with haR_def
  have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ m := by positivity
  have hpow1_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (m + 1) := by positivity
  have hwL : aL • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ accumulatingTarget :=
    Or.inr ⟨m + 1, by omega, by rw [smul_single_one_apply, haL_def]; linarith,
      by rw [smul_single_one_apply, haL_def]⟩
  have hwR : aR • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ accumulatingTarget :=
    Or.inr ⟨m, hm, by rw [smul_single_one_apply, haR_def],
      by rw [smul_single_one_apply, haR_def]; linarith⟩
  apply le_antisymm
  · refine le_min ?_ ?_
    · simpa [euclidean1_dist_eq_abs, abs_of_nonneg (sub_nonneg.mpr hz.1)] using
        Metric.infDist_le_dist_of_mem (x := z) hwL
    · rw [← abs_of_nonneg (sub_nonneg.mpr hz.2), abs_sub_comm]
      simpa [euclidean1_dist_eq_abs] using Metric.infDist_le_dist_of_mem (x := z) hwR
  · refine (Metric.le_infDist accumulatingTarget_nonempty).mpr fun w hw ↦ ?_
    rw [euclidean1_dist_eq_abs]
    rcases gap_disjoint_accumulatingTarget (m := m) hw with hw_le | hw_ge
    · exact (min_le_left _ _).trans ((by linarith [haL_def] : z 0 - aL ≤ z 0 - w 0).trans
        (le_abs_self _))
    · rw [abs_sub_comm]
      exact (min_le_right _ _).trans ((by linarith [haR_def] : aR - z 0 ≤ w 0 - z 0).trans
        (le_abs_self _))

/-- Exact distance from the gap point `((15 / 16) * (1 / 4) ^ m) • single 0 1` (`m ≥ 2`) to
`accumulatingTarget`. -/
theorem infDist_accumulatingTarget_gap_point {m : ℕ} (hm : 2 ≤ m) :
    Metric.infDist (((15 / 16 : ℝ) * (1 / 4 : ℝ) ^ m) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) accumulatingTarget =
      (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ m := by
  set p : ℝ := (1 / 4 : ℝ) ^ m with hp_def
  have hp_pos : 0 < p := by positivity
  have hpow_succ : (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ (m + 1) = (3 / 8 : ℝ) * p := by
    rw [pow_succ, ← hp_def]; ring
  rw [infDist_accumulatingTarget_of_mem_gap (m := m) (by omega)]
  · rw [smul_single_one_apply, hpow_succ, ← hp_def, min_eq_right (by linarith)]; ring
  · rw [smul_single_one_apply, Set.mem_Icc, hpow_succ, ← hp_def]
    exact ⟨by linarith, by linarith⟩

/-- For every `m ≥ 2`, the gap witness `((15 / 16) * (1 / 4) ^ m) • single 0 1` lies strictly
outside `accumulatingTarget`. -/
theorem notMem_accumulatingTarget_gap_point {m : ℕ} (hm : 2 ≤ m) :
    (((15 / 16 : ℝ) * (1 / 4 : ℝ) ^ m) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∉ accumulatingTarget :=
  notMem_of_infDist_pos (by rw [infDist_accumulatingTarget_gap_point hm]; positivity)

/-- Exact distance from the doubled gap point `(2 * ((15 / 16) * (1 / 4) ^ m)) • single 0 1`
(`m ≥ 2`) to `accumulatingTarget`. -/
theorem infDist_accumulatingTarget_two_mul_gap_point {m : ℕ} (hm : 2 ≤ m) :
    Metric.infDist ((2 * ((15 / 16 : ℝ) * (1 / 4 : ℝ) ^ m)) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) accumulatingTarget =
      (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ m := by
  have hm_eq : m - 1 + 1 = m := by omega
  set p : ℝ := (1 / 4 : ℝ) ^ m with hp_def
  have hp_pos : 0 < p := by positivity
  have hpow_pred : (1 / 4 : ℝ) ^ (m - 1) = 4 * p := by
    rw [hp_def]; conv_rhs => rw [← hm_eq, pow_succ]
    ring
  rw [infDist_accumulatingTarget_of_mem_gap (m := m - 1) (by omega)]
  · rw [smul_single_one_apply, hm_eq, hpow_pred, ← hp_def, min_eq_left (by linarith)]; ring
  · rw [smul_single_one_apply, Set.mem_Icc, hm_eq, hpow_pred, ← hp_def]
    exact ⟨by linarith, by linarith⟩

private lemma infDist_accumulatingTarget_of_le_neg_one {z : EuclideanSpace ℝ (Fin 1)}
    (hz : z 0 ≤ -1) : Metric.infDist z accumulatingTarget = -1 - z 0 := by
  have hw₀ : (-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ accumulatingTarget :=
    Or.inl (by simp)
  apply le_antisymm
  · rw [← abs_of_nonneg (by linarith : 0 ≤ -1 - z 0), abs_sub_comm]
    simpa [euclidean1_dist_eq_abs] using Metric.infDist_le_dist_of_mem (x := z) hw₀
  · refine (Metric.le_infDist accumulatingTarget_nonempty).mpr fun w hw ↦ ?_
    rw [euclidean1_dist_eq_abs, abs_sub_comm]
    have hlo := (coord_bounds_of_mem_accumulatingTarget hw).1
    exact (by linarith : -1 - z 0 ≤ w 0 - z 0).trans (le_abs_self _)

private lemma infDist_accumulatingTarget_of_ge_three_eighths {z : EuclideanSpace ℝ (Fin 1)}
    (hz : 3 / 8 ≤ z 0) : Metric.infDist z accumulatingTarget = z 0 - 3 / 8 := by
  have hw₀ : (3 / 8 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ accumulatingTarget :=
    Or.inr ⟨1, le_rfl, by simp; norm_num⟩
  apply le_antisymm
  · simpa [euclidean1_dist_eq_abs, abs_of_nonneg (by linarith : 0 ≤ z 0 - 3 / 8)] using
      Metric.infDist_le_dist_of_mem (x := z) hw₀
  · refine (Metric.le_infDist accumulatingTarget_nonempty).mpr fun w hw ↦ ?_
    rw [euclidean1_dist_eq_abs]
    have hhi := (coord_bounds_of_mem_accumulatingTarget hw).2
    exact (by linarith : z 0 - 3 / 8 ≤ z 0 - w 0).trans (le_abs_self _)

private lemma mem_interior_accumulatingTarget_of_mem_Ioo_neg_one_zero
    {z : EuclideanSpace ℝ (Fin 1)} (hz : z 0 ∈ Set.Ioo (-1 : ℝ) 0) :
    z ∈ interior accumulatingTarget := by
  have hsub : {w : EuclideanSpace ℝ (Fin 1) | w 0 ∈ Set.Ioo (-1 : ℝ) 0} ⊆ accumulatingTarget :=
    fun _ hw ↦ Or.inl (Set.Ioo_subset_Icc_self hw)
  exact interior_maximal hsub (isOpen_Ioo.preimage continuous_coord0) hz

private lemma mem_interior_accumulatingTarget_of_mem_Ioo_piece {m : ℕ} (hm : 1 ≤ m)
    {z : EuclideanSpace ℝ (Fin 1)}
    (hz : z 0 ∈ Set.Ioo ((1 / 4 : ℝ) ^ m) ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ m)) :
    z ∈ interior accumulatingTarget := by
  have hsub : {w : EuclideanSpace ℝ (Fin 1) |
      w 0 ∈ Set.Ioo ((1 / 4 : ℝ) ^ m) ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ m)} ⊆ accumulatingTarget :=
    fun _ hw ↦ Or.inr ⟨m, hm, Set.Ioo_subset_Icc_self hw⟩
  exact interior_maximal hsub (isOpen_Ioo.preimage continuous_coord0) hz

private lemma Icc_upper_le_of_disjoint_Ioo {s d a b : ℝ} (hab : a < b)
    (hdisj : ∀ r ∈ Set.Icc (s - d) (s + d), r ∉ Set.Ioo a b) (hs : s ≤ a) :
    s + d ≤ a := by
  by_contra! hgt
  set r : ℝ := min ((a + b) / 2) ((a + (s + d)) / 2) with hr_def
  refine hdisj r ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [hr_def]; exact le_min (by linarith) (by linarith)
  · rw [hr_def]; exact (min_le_right ((a + b) / 2) ((a + (s + d)) / 2)).trans (by linarith)
  · rw [hr_def]; exact lt_min (by linarith) (by linarith)
  · rw [hr_def]; exact (min_le_left ((a + b) / 2) ((a + (s + d)) / 2)).trans_lt (by linarith)

private lemma Icc_lower_ge_of_disjoint_Ioo {s d a b : ℝ} (hab : a < b)
    (hdisj : ∀ r ∈ Set.Icc (s - d) (s + d), r ∉ Set.Ioo a b) (hs : b ≤ s) :
    b ≤ s - d := by
  by_contra! hlt
  set r : ℝ := max ((a + b) / 2) (((s - d) + b) / 2) with hr_def
  refine hdisj r ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [hr_def]; exact le_trans (by linarith) (le_max_right ((a + b) / 2) (((s - d) + b) / 2))
  · rw [hr_def]; exact max_le (by linarith) (by linarith)
  · rw [hr_def]; exact lt_of_lt_of_le (by linarith)
      (le_max_left ((a + b) / 2) (((s - d) + b) / 2))
  · rw [hr_def]; exact max_lt (by linarith) (by linarith)

private lemma segment_notMem_interior_accumulatingTarget {C : Set (EuclideanSpace ℝ (Fin 1))}
    (hCconv : Convex ℝ C) (hCsub : closure C ⊆ (interior accumulatingTarget)ᶜ)
    {x h : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ C) (hxp : x + h ∈ C) (hxm : x - h ∈ C)
    {r : ℝ} (hr : r ∈ Set.Icc (x 0 - |h 0|) (x 0 + |h 0|)) :
    (r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∉ interior accumulatingTarget := by
  let a : EuclideanSpace ℝ (Fin 1) := if 0 ≤ h 0 then x - h else x + h
  let b : EuclideanSpace ℝ (Fin 1) := if 0 ≤ h 0 then x + h else x - h
  have haC : a ∈ C := by dsimp [a]; split_ifs <;> assumption
  have hbC : b ∈ C := by dsimp [b]; split_ifs <;> assumption
  have ha0 : a 0 = x 0 - |h 0| := by
    dsimp [a]; split_ifs with hδ
    · simp [abs_of_nonneg hδ]
    · simp [abs_of_neg (lt_of_not_ge hδ), sub_neg_eq_add]
  have hb0 : b 0 = x 0 + |h 0| := by
    dsimp [b]; split_ifs with hδ
    · simp [abs_of_nonneg hδ]
    · simp [abs_of_neg (lt_of_not_ge hδ), sub_eq_add_neg]
  rcases eq_or_lt_of_le (abs_nonneg (h 0)) with hδ0 | hδ_pos
  · have hr_eq : r = x 0 := by linarith [hr.1, hr.2]
    rw [hr_eq, ← euclidean1_eq_smul_single x]
    exact hCsub (subset_closure hx)
  · let θ : ℝ := (r - (x 0 - |h 0|)) / (2 * |h 0|)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hr.1) (by positivity)
    have hθ1 : θ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [hr.2])
    have hwC : (1 - θ) • a + θ • b ∈ C :=
      hCconv haC hbC (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
    have hw0 : ((1 - θ) • a + θ • b) 0 = r := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha0, hb0]
      dsimp [θ]; field_simp [hδ_pos.ne']; ring
    rw [← hw0, ← euclidean1_eq_smul_single]
    exact hCsub (subset_closure hwC)

/-- The distance function `Metric.infDist · accumulatingTarget` is semiconcave on the exterior
`(interior accumulatingTarget)ᶜ`. -/
theorem isSemiconcaveOnSet_infDist_accumulatingTarget :
    IsSemiconcaveOnSet (interior accumulatingTarget)ᶜ
      (fun z ↦ Metric.infDist z accumulatingTarget) := by
  rw [isSemiconcaveOnSet_iff]
  refine ⟨(Metric.continuous_infDist_pt accumulatingTarget).continuousOn, fun C hCconv _ hCsub ↦ ?_⟩
  refine ⟨1, one_pos, fun x h hx hxp hxm ↦ ?_⟩
  set s : ℝ := x 0 with hs_def
  set δ : ℝ := h 0 with hδ_def
  have hseg : ∀ r ∈ Set.Icc (s - |δ|) (s + |δ|),
      (r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∉ interior accumulatingTarget :=
    fun r hr ↦ segment_notMem_interior_accumulatingTarget hCconv hCsub hx hxp hxm hr
  have hs_seg : s ∈ Set.Icc (s - |δ|) (s + |δ|) := ⟨by linarith [abs_nonneg δ],
    by linarith [abs_nonneg δ]⟩
  have hdisj0 : ∀ r ∈ Set.Icc (s - |δ|) (s + |δ|), r ∉ Set.Ioo (-1 : ℝ) 0 := fun r hr hioo ↦
    hseg r hr (mem_interior_accumulatingTarget_of_mem_Ioo_neg_one_zero (by simpa using hioo))
  have hdisj_piece : ∀ m ≥ 1, ∀ r ∈ Set.Icc (s - |δ|) (s + |δ|),
      r ∉ Set.Ioo ((1 / 4 : ℝ) ^ m) ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ m) := fun m hm r hr hioo ↦
    hseg r hr (mem_interior_accumulatingTarget_of_mem_Ioo_piece hm (by simpa using hioo))
  have hxp0 : (x + h) 0 = s + δ := by simp [hs_def, hδ_def]
  have hxm0 : (x - h) 0 = s - δ := by simp [hs_def, hδ_def]
  have hnonneg_rhs : 0 ≤ 1 * ‖h‖ ^ 2 := by positivity
  rcases le_or_gt s (-1) with hs_le_neg1 | hs_gt_neg1
  · have hmax_le := Icc_upper_le_of_disjoint_Ioo (by norm_num) hdisj0 hs_le_neg1
    rw [infDist_accumulatingTarget_of_le_neg_one (by rw [hxp0]; linarith [le_abs_self δ]),
      infDist_accumulatingTarget_of_le_neg_one (by rw [hxm0]; linarith [neg_le_abs δ]),
      infDist_accumulatingTarget_of_le_neg_one (hs_def ▸ hs_le_neg1), hxp0, hxm0, ← hs_def]
    linarith
  · rcases lt_trichotomy s 0 with hs_neg | hs_zero | hs_pos
    · exact False.elim (hdisj0 s hs_seg ⟨hs_gt_neg1, hs_neg⟩)
    · have hge0 := Icc_lower_ge_of_disjoint_Ioo (by norm_num) hdisj0 hs_zero.symm.le
      have hh0 : h 0 = 0 := by
        rw [← hδ_def]
        exact abs_eq_zero.mp
          (le_antisymm (by linarith [hs_zero, abs_nonneg δ]) (abs_nonneg δ))
      have hh_zero : h = 0 := by rw [euclidean1_eq_smul_single h, hh0, zero_smul]
      rw [hh_zero, add_zero, sub_zero, norm_zero]; linarith
    · rcases le_or_gt (3 / 8) s with hs_ge_38 | hs_lt_38
      · have hdisj1 : ∀ r ∈ Set.Icc (s - |δ|) (s + |δ|), r ∉ Set.Ioo (1 / 4 : ℝ) (3 / 8) :=
          fun r hr ⟨h1, h2⟩ ↦
            hdisj_piece 1 le_rfl r hr ⟨by norm_num; exact h1, by norm_num; exact h2⟩
        have hmin_ge := Icc_lower_ge_of_disjoint_Ioo (by norm_num) hdisj1 hs_ge_38
        rw [infDist_accumulatingTarget_of_ge_three_eighths (by rw [hxp0]; linarith [neg_le_abs δ]),
          infDist_accumulatingTarget_of_ge_three_eighths (by rw [hxm0]; linarith [le_abs_self δ]),
          infDist_accumulatingTarget_of_ge_three_eighths (hs_def ▸ hs_ge_38), hxp0, hxm0, ← hs_def]
        linarith
      · have hs_le_14 : s ≤ 1 / 4 := by
          by_contra! hgt
          exact hdisj_piece 1 le_rfl s hs_seg ⟨by norm_num; exact hgt, by norm_num; exact hs_lt_38⟩
        classical
        have hex : ∃ m : ℕ, 1 ≤ m ∧ (1 / 4 : ℝ) ^ (m + 1) < s := by
          obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hs_pos (by norm_num : (1 / 4 : ℝ) < 1)
          have hpow : (1 / 4 : ℝ) ^ (k + 2) ≤ (1 / 4 : ℝ) ^ k :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          exact ⟨k + 1, by omega, by linarith⟩
        set m : ℕ := Nat.find hex with hm_def
        have hm1 : 1 ≤ m := (Nat.find_spec hex).1
        have hm_lt_s : (1 / 4 : ℝ) ^ (m + 1) < s := (Nat.find_spec hex).2
        have hs_le_pow : s ≤ (1 / 4 : ℝ) ^ m := by
          rcases eq_or_lt_of_le hm1 with hm_eq1 | hm2
          · rw [← hm_eq1]; simpa using hs_le_14
          · have hnot := Nat.find_min hex (show m - 1 < Nat.find hex by omega)
            have hle : ¬ (1 / 4 : ℝ) ^ (m - 1 + 1) < s := fun hlt ↦ hnot ⟨by omega, hlt⟩
            rw [show m - 1 + 1 = m by omega] at hle
            exact not_lt.mp hle
        have hs_ge_left : (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ (m + 1) ≤ s := by
          by_contra! hlt
          exact hdisj_piece (m + 1) (by omega) s hs_seg ⟨hm_lt_s, hlt⟩
        set aL : ℝ := (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ (m + 1) with haL_def
        set aR : ℝ := (1 / 4 : ℝ) ^ m with haR_def
        have hp1_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (m + 1) := by positivity
        have haR_pos : 0 < aR := by positivity
        have hmin_ge_aL := Icc_lower_ge_of_disjoint_Ioo (by linarith [haL_def])
          (hdisj_piece (m + 1) (by omega)) hs_ge_left
        have hmax_le_aR := Icc_upper_le_of_disjoint_Ioo (by linarith [haR_def])
          (hdisj_piece m hm1) hs_le_pow
        have hxp_gap : (x + h) 0 ∈ Set.Icc aL aR := by
          rw [hxp0]; exact ⟨by linarith [neg_le_abs δ], by linarith [le_abs_self δ]⟩
        have hxm_gap : (x - h) 0 ∈ Set.Icc aL aR := by
          rw [hxm0]; exact ⟨by linarith [le_abs_self δ], by linarith [neg_le_abs δ]⟩
        have hx_gap : x 0 ∈ Set.Icc aL aR := ⟨hs_def ▸ hs_ge_left, hs_def ▸ hs_le_pow⟩
        rw [infDist_accumulatingTarget_of_mem_gap hm1 hxp_gap,
          infDist_accumulatingTarget_of_mem_gap hm1 hxm_gap,
          infDist_accumulatingTarget_of_mem_gap hm1 hx_gap, hxp0, hxm0, ← hs_def, ← haL_def,
          ← haR_def]
        rcases le_total (s - aL) (aR - s) with hmin_s | hmin_s
        · rw [min_eq_left hmin_s]
          linarith [min_le_left (s + δ - aL) (aR - (s + δ)),
            min_le_left (s - δ - aL) (aR - (s - δ))]
        · rw [min_eq_right hmin_s]
          linarith [min_le_right (s + δ - aL) (aR - (s + δ)),
            min_le_right (s - δ - aL) (aR - (s - δ))]

/-- The accumulating-intervals target `accumulatingTarget` does not satisfy uniform collar
midpoint semiconcavity (`HasCollarSemiconcaveDist`). -/
theorem not_hasCollarSemiconcaveDist_accumulatingTarget :
    ¬ HasCollarSemiconcaveDist accumulatingTarget := by
  rw [hasCollarSemiconcaveDist_iff]
  rintro ⟨r, hr, c, hc, hcol⟩
  let ε : ℝ := min r (1 / (16 * c))
  obtain ⟨k, hk_lt⟩ := exists_pow_lt_of_lt_one (lt_min hr (by positivity) : 0 < ε)
    (by norm_num : (1 / 4 : ℝ) < 1)
  let m : ℕ := k + 2
  have hm2 : 2 ≤ m := by omega
  have hpow_lt_ε : (1 / 4 : ℝ) ^ m < ε :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : k ≤ m)).trans_lt hk_lt
  have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ m := by positivity
  let a : ℝ := (15 / 16 : ℝ) * (1 / 4 : ℝ) ^ m
  let e1d : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let z₁ : EuclideanSpace ℝ (Fin 1) := (2 * a) • e1d
  have hd_z₁ : Metric.infDist z₁ accumulatingTarget = (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ m :=
    infDist_accumulatingTarget_two_mul_gap_point hm2
  have hz₁_col : z₁ ∈ targetCollar accumulatingTarget r \ interior accumulatingTarget :=
    ⟨mem_targetCollar_iff.mpr (by rw [hd_z₁]; linarith [min_le_left r (1 / (16 * c))]),
      fun h_int ↦ notMem_of_infDist_pos (hd_z₁ ▸ by positivity) (interior_subset h_int)⟩
  have hz₂_col : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      targetCollar accumulatingTarget r \ interior accumulatingTarget :=
    ⟨mem_targetCollar_iff.mpr
      (by simpa [Metric.infDist_zero_of_mem zero_mem_accumulatingTarget] using hr),
      zero_mem_frontier_accumulatingTarget.2⟩
  have hmid : (1 / 2 : ℝ) • (z₁ + 0) = a • e1d := by dsimp [z₁]; module
  have hmid_not_int : (1 / 2 : ℝ) • (z₁ + 0) ∉ interior accumulatingTarget := by
    rw [hmid]; exact fun h_int ↦ notMem_accumulatingTarget_gap_point hm2 (interior_subset h_int)
  have hbound := hcol z₁ hz₁_col 0 hz₂_col hmid_not_int
  rw [hd_z₁, Metric.infDist_zero_of_mem zero_mem_accumulatingTarget, hmid,
    infDist_accumulatingTarget_gap_point hm2] at hbound
  have hnorm_z₁ : ‖z₁ - 0‖ = (15 / 8 : ℝ) * (1 / 4 : ℝ) ^ m := by
    dsimp [z₁, a, e1d]
    rw [sub_zero, norm_smul, euclidean1_norm_single_one, Real.norm_eq_abs, mul_one,
      abs_of_nonneg (by positivity)]
    ring
  rw [hnorm_z₁] at hbound
  have hε_c : (1 / 4 : ℝ) ^ m < 1 / (16 * c) := hpow_lt_ε.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at hε_c
  nlinarith

/-- Control-only identity dynamics `(z, u) ↦ u` on `EuclideanSpace ℝ (Fin 1)` with unit closed-ball
control set satisfies `IsBoundedLipschitzDynamics` with constants `M = 1` and `L = 1`. -/
theorem isBoundedLipschitzDynamics_snd_unitBall :
    IsBoundedLipschitzDynamics (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
      (Metric.closedBall 0 1) 1 1 := by
  rw [isBoundedLipschitzDynamics_iff]
  refine ⟨one_pos, one_pos, continuous_snd.continuousOn, fun _ u hu ↦ ?_, fun _ _ _ _ ↦ ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hu
  · simp only [sub_self, norm_zero]; positivity

/-- Control-only identity dynamics `(z, u) ↦ u` on `EuclideanSpace ℝ (Fin 1)` satisfies
`IsUniformlyC11InState` on the unit closed ball. -/
theorem isUniformlyC11InState_snd_unitBall :
    IsUniformlyC11InState (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u) (Metric.closedBall 0 1) := by
  rw [isUniformlyC11InState_iff]
  refine fun _ _ ↦ ⟨1, one_pos, fun _ _ _ _ u _ ↦ ?_⟩
  rw [show u + u - 2 • u = 0 by module, norm_zero]; positivity

/-- Control-only identity dynamics `(z, u) ↦ u` on `EuclideanSpace ℝ (Fin 1)` satisfies
`HasLocallyLipschitzFDerivInState` on the unit closed ball. -/
theorem hasLocallyLipschitzFDerivInState_snd_unitBall :
    HasLocallyLipschitzFDerivInState (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
      (Metric.closedBall 0 1) :=
  hasLocallyLipschitzFDerivInState_of_const_in_state fun _ _ _ _ ↦ rfl

/-- Control-only identity dynamics `(z, u) ↦ u` on `EuclideanSpace ℝ (Fin 1)` with unit closed-ball
controls satisfies the Petrov condition `HasPetrovCondition` toward `accumulatingTarget` with
parameters `μ = 1` and `σ = 1`. -/
theorem hasPetrovCondition_snd_accumulatingTarget :
    HasPetrovCondition (fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ u)
      (Metric.closedBall 0 1) accumulatingTarget 1 1 :=
  hasPetrovCondition_of_unit_normal accumulatingTarget_nonempty isCompact_accumulatingTarget
    one_pos one_pos fun _ ν hν ↦
      ⟨-ν, by simp [Metric.mem_closedBall, dist_zero_right, hν],
        by rw [inner_neg_left, real_inner_self_eq_norm_sq, hν]; norm_num⟩

end AccumulatingTarget

/-! ### Scalar-Semiconcave Kink Dynamics Separating $(H_3)$ Formulations -/

section KinkDynamics

/-- Even piecewise-quadratic scalar drift with an inward V-kink at the origin:
`kinkDrift s = (1 / 20) * (s ^ 2 - 2 * |s|)` for `|s| ≤ 1` and `-(1 / 20)` for `|s| > 1`. -/
noncomputable def kinkDrift (s : ℝ) : ℝ :=
  if |s| ≤ 1 then (1 / 20 : ℝ) * (s ^ 2 - 2 * |s|) else -(1 / 20 : ℝ)

theorem kinkDrift_def (s : ℝ) :
    kinkDrift s = if |s| ≤ 1 then (1 / 20 : ℝ) * (s ^ 2 - 2 * |s|) else -(1 / 20 : ℝ) :=
  rfl

theorem kinkDrift_of_abs_le {s : ℝ} (hs : |s| ≤ 1) :
    kinkDrift s = (1 / 20 : ℝ) * (s ^ 2 - 2 * |s|) := by
  rw [kinkDrift_def]; split_ifs; rfl

theorem kinkDrift_of_lt_abs {s : ℝ} (hs : 1 < |s|) :
    kinkDrift s = -(1 / 20 : ℝ) := by
  rw [kinkDrift_def]; split_ifs with h
  · linarith
  · rfl

@[simp, grind =]
theorem kinkDrift_zero : kinkDrift 0 = 0 := by
  rw [kinkDrift_of_abs_le (by norm_num)]; norm_num

@[simp, grind =]
theorem kinkDrift_neg (s : ℝ) : kinkDrift (-s) = kinkDrift s := by
  rw [kinkDrift_def, kinkDrift_def, abs_neg, neg_sq]

private lemma kinkDrift_eq_sub_max_sq (s : ℝ) :
    kinkDrift s = (1 / 20 : ℝ) * (s ^ 2 - 2 * |s| - (max 0 (|s| - 1)) ^ 2) := by
  rw [kinkDrift_def]; split_ifs with hs
  · rw [max_eq_left (sub_nonpos.mpr hs)]; ring
  · rw [max_eq_right (by linarith [not_le.mp hs])]; nlinarith [sq_abs s]

/-- Uniform amplitude bound `|kinkDrift s| ≤ 1 / 20` on `ℝ`. -/
theorem abs_kinkDrift_le (s : ℝ) : |kinkDrift s| ≤ 1 / 20 := by
  rw [kinkDrift_def]; split_ifs with hs
  · rw [abs_le]
    have h0 : 0 ≤ |s| := abs_nonneg s
    have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
    exact ⟨by nlinarith [sq_nonneg (1 - |s|)], by nlinarith⟩
  · norm_num

private lemma kinkDrift_sub_le_of_nonneg_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    |kinkDrift r₁ - kinkDrift r₂| ≤ (1 / 10 : ℝ) * (r₂ - r₁) := by
  have hr₂ : 0 ≤ r₂ := hr₁.trans hle
  rcases le_or_gt r₂ 1 with hr₂_le | hr₂_gt
  · rw [kinkDrift_of_abs_le (by rw [abs_of_nonneg hr₁]; exact hle.trans hr₂_le),
      kinkDrift_of_abs_le (by rw [abs_of_nonneg hr₂]; exact hr₂_le),
      abs_of_nonneg hr₁, abs_of_nonneg hr₂, abs_of_nonneg (by nlinarith)]
    nlinarith
  · rcases le_or_gt r₁ 1 with hr₁_le | hr₁_gt
    · rw [kinkDrift_of_abs_le (by rw [abs_of_nonneg hr₁]; exact hr₁_le),
        kinkDrift_of_lt_abs (by rw [abs_of_nonneg hr₂]; exact hr₂_gt),
        abs_of_nonneg hr₁, abs_of_nonneg (by nlinarith [sq_nonneg (1 - r₁)])]
      nlinarith
    · rw [kinkDrift_of_lt_abs (by rw [abs_of_nonneg hr₁]; exact hr₁_gt),
        kinkDrift_of_lt_abs (by rw [abs_of_nonneg hr₂]; exact hr₂_gt), sub_self, abs_zero]
      linarith

/-- Global `(1 / 10)`-Lipschitz continuity of `kinkDrift` on `ℝ`. -/
theorem kinkDrift_lipschitz (s₁ s₂ : ℝ) :
    |kinkDrift s₁ - kinkDrift s₂| ≤ (1 / 10 : ℝ) * |s₁ - s₂| := by
  have heq : ∀ t : ℝ, kinkDrift |t| = kinkDrift t := fun t ↦ by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, kinkDrift_neg]
  rw [← heq s₁, ← heq s₂]
  have habs : |(|s₁| - |s₂|)| ≤ |s₁ - s₂| := abs_abs_sub_abs_le_abs_sub s₁ s₂
  rcases le_total |s₁| |s₂| with hle | hge
  · calc abs (kinkDrift |s₁| - kinkDrift |s₂|)
        ≤ (1 / 10 : ℝ) * (|s₂| - |s₁|) := kinkDrift_sub_le_of_nonneg_le (abs_nonneg s₁) hle
      _ = (1 / 10 : ℝ) * |(|s₁| - |s₂|)| := by
          rw [abs_sub_comm |s₁| |s₂|, abs_of_nonneg (sub_nonneg.mpr hle)]
      _ ≤ (1 / 10 : ℝ) * |s₁ - s₂| := by linarith
  · calc abs (kinkDrift |s₁| - kinkDrift |s₂|)
        = abs (kinkDrift |s₂| - kinkDrift |s₁|) := abs_sub_comm _ _
      _ ≤ (1 / 10 : ℝ) * (|s₁| - |s₂|) := kinkDrift_sub_le_of_nonneg_le (abs_nonneg s₂) hge
      _ = (1 / 10 : ℝ) * |(|s₁| - |s₂|)| := by rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      _ ≤ (1 / 10 : ℝ) * |s₁ - s₂| := by linarith

/-- Global one-sided second-difference semiconcavity bound for `kinkDrift` on `ℝ` with constant
`1 / 10`. -/
theorem kinkDrift_second_diff_le (s h : ℝ) :
    kinkDrift (s + h) + kinkDrift (s - h) - 2 * kinkDrift s ≤ (1 / 10 : ℝ) * h ^ 2 := by
  rw [kinkDrift_eq_sub_max_sq (s + h), kinkDrift_eq_sub_max_sq (s - h), kinkDrift_eq_sub_max_sq s]
  let q : ℝ → ℝ := fun t ↦ max 0 (|t| - 1)
  have habs_mid : 2 * |s| ≤ |s + h| + |s - h| := by
    calc 2 * |s| = |(s + h) + (s - h)| := by
          rw [show (s + h) + (s - h) = 2 * s by ring, abs_mul 2 s,
            abs_of_nonneg (two_pos.le : (0 : ℝ) ≤ 2)]
      _ ≤ |s + h| + |s - h| := abs_add_le (s + h) (s - h)
  have hq_nonneg : 0 ≤ q s := le_max_left 0 _
  have hq_sum_nonneg : 0 ≤ q (s + h) + q (s - h) :=
    add_nonneg (le_max_left 0 _) (le_max_left 0 _)
  have hq_mid : 2 * q s ≤ q (s + h) + q (s - h) := by
    dsimp [q]
    have hmax : 2 * max 0 (|s| - 1) = max 0 (2 * |s| - 2) := by
      rcases le_or_gt (|s| - 1) 0 with hs | hs
      · rw [max_eq_left hs, max_eq_left (by linarith), mul_zero]
      · rw [max_eq_right hs.le, max_eq_right (by linarith)]; ring
    rw [hmax]
    exact max_le hq_sum_nonneg
      (by linarith [le_max_right 0 (|s + h| - 1), le_max_right 0 (|s - h| - 1)])
  have hq_sq : 2 * (q s) ^ 2 ≤ (q (s + h)) ^ 2 + (q (s - h)) ^ 2 := by
    nlinarith [sq_nonneg (q (s + h) - q (s - h))]
  change (1 / 20 : ℝ) * ((s + h) ^ 2 - 2 * |s + h| - (q (s + h)) ^ 2) +
    (1 / 20 : ℝ) * ((s - h) ^ 2 - 2 * |s - h| - (q (s - h)) ^ 2) -
    2 * ((1 / 20 : ℝ) * (s ^ 2 - 2 * |s| - (q s) ^ 2)) ≤ (1 / 10 : ℝ) * h ^ 2
  nlinarith

/-- One-dimensional control dynamics `kinkDynamics z u = u + kinkDrift (z 0) • single 0 1` on
`EuclideanSpace ℝ (Fin 1)`, separating one-sided scalar semiconcavity in state from two-sided
local $C^{1,1}$ midpoint regularity. -/
noncomputable def kinkDynamics (z u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  u + kinkDrift (z 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem kinkDynamics_def (z u : EuclideanSpace ℝ (Fin 1)) :
    kinkDynamics z u = u + kinkDrift (z 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  rfl

@[simp, grind =]
theorem kinkDynamics_apply_zero (z u : EuclideanSpace ℝ (Fin 1)) :
    kinkDynamics z u 0 = u 0 + kinkDrift (z 0) := by simp [kinkDynamics_def]

private lemma continuous_kinkDrift : Continuous kinkDrift := by
  refine Metric.continuous_iff.mpr fun s ε hε ↦ ⟨10 * ε, by positivity, fun t hts ↦ ?_⟩
  rw [Real.dist_eq] at hts ⊢
  linarith [kinkDrift_lipschitz t s]

/-- On the control ball `Metric.closedBall 0 3`, `kinkDynamics` satisfies
`IsBoundedLipschitzDynamics` with amplitude bound `M = 4` and Lipschitz constant `L = 1 / 10`. -/
theorem isBoundedLipschitzDynamics_kinkDynamics :
    IsBoundedLipschitzDynamics kinkDynamics (Metric.closedBall 0 3) 4 (1 / 10) := by
  rw [isBoundedLipschitzDynamics_iff]
  have hcont : Continuous (Function.uncurry kinkDynamics) :=
    continuous_snd.add
      ((continuous_kinkDrift.comp (continuous_coord0.comp continuous_fst)).smul continuous_const)
  refine ⟨by norm_num, by norm_num, hcont.continuousOn, fun z u hu ↦ ?_, fun z y u _ ↦ ?_⟩
  · have hu_le : ‖u‖ ≤ 3 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    calc ‖kinkDynamics z u‖
        ≤ ‖u‖ + ‖kinkDrift (z 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ := norm_add_le _ _
      _ = ‖u‖ + |kinkDrift (z 0)| := by
          rw [norm_smul, euclidean1_norm_single_one, Real.norm_eq_abs, mul_one]
      _ ≤ 4 := by linarith [abs_kinkDrift_le (z 0)]
  · rw [show kinkDynamics z u - kinkDynamics y u =
        (kinkDrift (z 0) - kinkDrift (y 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) by
        rw [kinkDynamics_def, kinkDynamics_def]; module,
      norm_smul, euclidean1_norm_single_one, Real.norm_eq_abs, mul_one, euclidean1_norm_eq_abs]
    exact kinkDrift_lipschitz (z 0) (y 0)

/-- The scalar coordinate `(z, u) ↦ (kinkDynamics z u) 0` satisfies one-sided uniform scalar
semiconcavity in the state variable (`IsUniformlyScalarSemiconcaveInState`) over
`Metric.closedBall 0 3`. -/
theorem isUniformlyScalarSemiconcaveInState_kinkDynamics :
    IsUniformlyScalarSemiconcaveInState (fun z u ↦ (kinkDynamics z u) 0)
      (Metric.closedBall 0 3) := by
  rw [isUniformlyScalarSemiconcaveInState_iff]
  refine fun _ _ _ ↦ ⟨1 / 10, by norm_num, fun _ _ x h _ _ _ ↦ ?_⟩
  simp only [kinkDynamics_apply_zero, PiLp.add_apply, PiLp.sub_apply]
  rw [euclidean1_norm_eq_abs, sq_abs]
  linarith [kinkDrift_second_diff_le (x 0) (h 0)]

/-- The kink dynamics `kinkDynamics` fails the two-sided local $C^{1,1}$ midpoint bound
`IsUniformlyC11InState` on `Metric.closedBall 0 3` due to the non-differentiable V-kink at `0`. -/
theorem not_isUniformlyC11InState_kinkDynamics :
    ¬ IsUniformlyC11InState kinkDynamics (Metric.closedBall 0 3) := by
  intro hf
  obtain ⟨k₂, hk₂_pos, hk₂⟩ := hf.exists_bound (one_pos : (0 : ℝ) < 1)
  let δ : ℝ := min 1 (1 / (80 * k₂))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  let e1d : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let z₁ : EuclideanSpace ℝ (Fin 1) := δ • e1d
  let z₂ : EuclideanSpace ℝ (Fin 1) := (-δ) • e1d
  have hz₁_ball : z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [z₁, e1d]
    rw [norm_smul, euclidean1_norm_single_one, Real.norm_eq_abs, abs_of_pos hδ_pos, mul_one]
    exact hδ_le1
  have hz₂_ball : z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [z₂, e1d]
    rw [norm_smul, euclidean1_norm_single_one, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos,
      mul_one]
    exact hδ_le1
  have hbound := hk₂ z₁ hz₁_ball z₂ hz₂_ball 0 (by simp [Metric.mem_closedBall])
  have hmid : (1 / 2 : ℝ) • (z₁ + z₂) = 0 := by dsimp [z₁, z₂]; module
  have hdiff : ‖z₁ - z₂‖ = 2 * δ := by
    rw [show z₁ - z₂ = (2 * δ) • e1d by dsimp [z₁, z₂]; module, norm_smul,
      euclidean1_norm_single_one, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
  rw [hmid, hdiff] at hbound
  have hz₁0 : z₁ 0 = δ := smul_single_one_apply δ
  have hz₂0 : z₂ 0 = -δ := smul_single_one_apply (-δ)
  have hlhs_coord :
      (kinkDynamics z₁ 0 + kinkDynamics z₂ 0 - 2 • kinkDynamics 0 0) 0 = 2 * kinkDrift δ := by
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, kinkDynamics_apply_zero,
      PiLp.zero_apply, zero_add, kinkDrift_zero, smul_zero, sub_zero]
    rw [hz₁0, hz₂0, kinkDrift_neg]
    ring
  have hδ_abs_le : |δ| ≤ 1 := by rw [abs_of_pos hδ_pos]; exact hδ_le1
  have hlhs_norm :
      (1 / 10 : ℝ) * δ ≤ ‖kinkDynamics z₁ 0 + kinkDynamics z₂ 0 - 2 • kinkDynamics 0 0‖ := by
    rw [euclidean1_norm_eq_abs, hlhs_coord, kinkDrift_of_abs_le hδ_abs_le, abs_of_pos hδ_pos,
      abs_of_nonpos (by nlinarith)]
    nlinarith
  have hδ_k₂ : δ ≤ 1 / (80 * k₂) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hδ_k₂
  nlinarith

/-- The kink dynamics `kinkDynamics` fails `HasLocallyLipschitzFDerivInState` on
`Metric.closedBall 0 3` due to the non-differentiable V-kink at `0`. -/
theorem not_hasLocallyLipschitzFDerivInState_kinkDynamics :
    ¬ HasLocallyLipschitzFDerivInState kinkDynamics (Metric.closedBall 0 3) :=
  fun h ↦ not_isUniformlyC11InState_kinkDynamics h.isUniformlyC11InState

/-- On `Metric.closedBall 0 3`, `kinkDynamics` satisfies `HasPetrovCondition` toward the shifted
target `Metric.closedBall ((2 : ℝ) • single 0 1) 1` with parameters `μ = 2` and `σ = 1`. -/
theorem hasPetrovCondition_kinkDynamics :
    HasPetrovCondition kinkDynamics (Metric.closedBall 0 3)
      (Metric.closedBall ((2 : ℝ) • EuclideanSpace.single 0 1) 1) 2 1 := by
  refine hasPetrovCondition_of_unit_normal (Metric.nonempty_closedBall.mpr zero_le_one)
    (isCompact_closedBall _ 1) two_pos one_pos fun z ν hν ↦ ⟨(-3 : ℝ) • ν, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hν, Real.norm_eq_abs]; norm_num
  · rw [kinkDynamics_def, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hν,
      RCLike.conj_to_real]
    have hdrift : inner ℝ (kinkDrift (z 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ν ≤
        1 / 20 := by
      calc inner ℝ (kinkDrift (z 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ν
          ≤ |inner ℝ (kinkDrift (z 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ν| :=
            le_abs_self _
        _ ≤ ‖kinkDrift (z 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ * ‖ν‖ :=
            abs_real_inner_le_norm _ _
        _ = |kinkDrift (z 0)| := by
            rw [hν, mul_one, norm_smul, euclidean1_norm_single_one, Real.norm_eq_abs, mul_one]
        _ ≤ 1 / 20 := abs_kinkDrift_le (z 0)
    linarith

end KinkDynamics

/-! ### Two-Dimensional Nonlinear State-Dependent Witness Dynamics -/

section DampedControlDynamics

private noncomputable def dampedField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E) : E :=
  (1 + ‖z‖ ^ 2)⁻¹ • z

private lemma norm_dampedField_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E) : ‖dampedField z‖ ≤ 1 / 2 := by
  dsimp [dampedField]
  have hden : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden), inv_mul_eq_div, div_le_iff₀ hden]
  linarith [sq_nonneg (1 - ‖z‖)]

private noncomputable def dampedFieldDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : E) : E →L[ℝ] E :=
  (1 + ‖z‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E -
    (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ z)).smulRight z

private lemma dampedFieldDeriv_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z v : E) :
    dampedFieldDeriv z v =
      (1 + ‖z‖ ^ 2)⁻¹ • v - (2 * inner ℝ z v * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) • z := by
  change (1 + ‖z‖ ^ 2)⁻¹ • v - (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (2 • innerSL ℝ z v)) • z =
    (1 + ‖z‖ ^ 2)⁻¹ • v - (2 * inner ℝ z v * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) • z
  rw [innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  congr 2; ring

private lemma hasFDerivAt_dampedField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : E) :
    HasFDerivAt dampedField (dampedFieldDeriv z) z := by
  have hden_ne : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hnorm_sq : HasFDerivAt (fun w : E ↦ 1 + ‖w‖ ^ 2) (2 • innerSL ℝ z) z := by
    simpa using (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1
  have hinv : HasFDerivAt (fun w : E ↦ (1 + ‖w‖ ^ 2)⁻¹)
      ((-((1 + ‖z‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ z)) z :=
    (hasDerivAt_inv hden_ne).comp_hasFDerivAt z hnorm_sq
  have hprod := hinv.smul (hasFDerivAt_id z)
  have hclm : (1 + ‖z‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E +
      ((-((1 + ‖z‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ z)).smulRight (id z) = dampedFieldDeriv z := by
    ext v
    rw [dampedFieldDeriv_apply]
    change (1 + ‖z‖ ^ 2)⁻¹ • v + (-((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (2 • innerSL ℝ z v)) • z =
      (1 + ‖z‖ ^ 2)⁻¹ • v - (2 * inner ℝ z v * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) • z
    rw [innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, sub_eq_add_neg, ← neg_smul]
    congr 2; ring
  exact hclm ▸ hprod

private lemma norm_dampedFieldDeriv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : E) : ‖dampedFieldDeriv z‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ two_pos.le fun v ↦ ?_
  have hden : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hden2 : 0 < (1 + ‖z‖ ^ 2) ^ 2 := by positivity
  rw [dampedFieldDeriv_apply]
  have hmul : 2 * |inner ℝ z v| * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ‖z‖ ≤
      2 * ‖z‖ ^ 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ‖v‖ := by
    calc 2 * |inner ℝ z v| * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ‖z‖
        = (2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ‖z‖) * |inner ℝ z v| := by ring
      _ ≤ (2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ‖z‖) * (‖z‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z v) (by positivity)
      _ = 2 * ‖z‖ ^ 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ‖v‖ := by ring
  calc ‖(1 + ‖z‖ ^ 2)⁻¹ • v - (2 * inner ℝ z v * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) • z‖
      ≤ ‖(1 + ‖z‖ ^ 2)⁻¹ • v‖ + ‖(2 * inner ℝ z v * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) • z‖ :=
        norm_sub_le _ _
    _ = (1 + ‖z‖ ^ 2)⁻¹ * ‖v‖ + 2 * |inner ℝ z v| * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ‖z‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hden), abs_mul, abs_mul, abs_of_pos two_pos,
          abs_of_pos (inv_pos.mpr hden2)]
    _ ≤ ((1 + ‖z‖ ^ 2)⁻¹ + 2 * ‖z‖ ^ 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) * ‖v‖ := by linarith
    _ ≤ 2 * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
        rw [show (1 + ‖z‖ ^ 2)⁻¹ + 2 * ‖z‖ ^ 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ =
          (1 + 3 * ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ 2 by field_simp [hden.ne']; ring, div_le_iff₀ hden2]
        nlinarith [sq_nonneg ‖z‖]

private lemma norm_dampedField_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z₁ z₂ : E) :
    ‖dampedField z₁ - dampedField z₂‖ ≤ 2 * ‖z₁ - z₂‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hasFDerivAt_dampedField z).hasFDerivWithinAt)
    (fun z _ ↦ norm_dampedFieldDeriv_le z) (Set.mem_univ z₂) (Set.mem_univ z₁)

private lemma norm_dampedFieldDeriv_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z₁ z₂ : E) :
    ‖dampedFieldDeriv z₁ - dampedFieldDeriv z₂‖ ≤ 5 * ‖z₁ - z₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hrew : ∀ z : E, dampedFieldDeriv z v =
      (1 + ‖z‖ ^ 2)⁻¹ • v - (2 : ℝ) • (inner ℝ (dampedField z) v • dampedField z) := fun z ↦ by
    rw [dampedFieldDeriv_apply]; dsimp [dampedField]
    rw [inner_smul_left, RCLike.conj_to_real, smul_smul, smul_smul]
    have hden : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
    congr 2; field_simp [hden]
  change ‖dampedFieldDeriv z₁ v - dampedFieldDeriv z₂ v‖ ≤ 5 * ‖z₁ - z₂‖ * ‖v‖
  rw [hrew z₁, hrew z₂, show
    ((1 + ‖z₁‖ ^ 2)⁻¹ • v - (2 : ℝ) • (inner ℝ (dampedField z₁) v • dampedField z₁)) -
    ((1 + ‖z₂‖ ^ 2)⁻¹ • v - (2 : ℝ) • (inner ℝ (dampedField z₂) v • dampedField z₂)) =
    ((1 + ‖z₁‖ ^ 2)⁻¹ - (1 + ‖z₂‖ ^ 2)⁻¹) • v -
    (2 : ℝ) • (inner ℝ (dampedField z₁ - dampedField z₂) v • dampedField z₁ +
      inner ℝ (dampedField z₂) v • (dampedField z₁ - dampedField z₂)) by
    rw [inner_sub_left, sub_smul, smul_sub]; module]
  have hden₁ : 0 < 1 + ‖z₁‖ ^ 2 := by positivity
  have hden₂ : 0 < 1 + ‖z₂‖ ^ 2 := by positivity
  have hinv_lip : |(1 + ‖z₁‖ ^ 2)⁻¹ - (1 + ‖z₂‖ ^ 2)⁻¹| ≤ ‖z₁ - z₂‖ := by
    rw [show (1 + ‖z₁‖ ^ 2)⁻¹ - (1 + ‖z₂‖ ^ 2)⁻¹ =
      ((‖z₂‖ - ‖z₁‖) * (‖z₁‖ + ‖z₂‖)) / ((1 + ‖z₁‖ ^ 2) * (1 + ‖z₂‖ ^ 2)) by
      field_simp [hden₁.ne', hden₂.ne']; ring, abs_div, abs_mul,
      abs_of_pos (mul_pos hden₁ hden₂), div_le_iff₀ (mul_pos hden₁ hden₂),
      abs_of_nonneg (add_nonneg (norm_nonneg z₁) (norm_nonneg z₂)), abs_sub_comm]
    have hsum_le : ‖z₁‖ + ‖z₂‖ ≤ (1 + ‖z₁‖ ^ 2) * (1 + ‖z₂‖ ^ 2) := by
      nlinarith [sq_nonneg (1 - ‖z₁‖), sq_nonneg (1 - ‖z₂‖), sq_nonneg ‖z₁‖, sq_nonneg ‖z₂‖]
    exact (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le z₁ z₂) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _))
  have hbil₁ : ‖inner ℝ (dampedField z₁ - dampedField z₂) v • dampedField z₁‖ ≤
      ‖z₁ - z₂‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |inner ℝ (dampedField z₁ - dampedField z₂) v| * ‖dampedField z₁‖
        ≤ (‖dampedField z₁ - dampedField z₂‖ * ‖v‖) * ‖dampedField z₁‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ (2 * ‖z₁ - z₂‖ * ‖v‖) * (1 / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (norm_dampedField_sub_le z₁ z₂) (norm_nonneg v))
            (norm_dampedField_le z₁) (norm_nonneg _) (by positivity)
      _ = ‖z₁ - z₂‖ * ‖v‖ := by ring
  have hbil₂ : ‖inner ℝ (dampedField z₂) v • (dampedField z₁ - dampedField z₂)‖ ≤
      ‖z₁ - z₂‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |inner ℝ (dampedField z₂) v| * ‖dampedField z₁ - dampedField z₂‖
        ≤ (‖dampedField z₂‖ * ‖v‖) * ‖dampedField z₁ - dampedField z₂‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ ((1 / 2) * ‖v‖) * (2 * ‖z₁ - z₂‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (norm_dampedField_le z₂) (norm_nonneg v))
            (norm_dampedField_sub_le z₁ z₂) (norm_nonneg _) (by positivity)
      _ = ‖z₁ - z₂‖ * ‖v‖ := by ring
  have hterm1 : ‖((1 + ‖z₁‖ ^ 2)⁻¹ - (1 + ‖z₂‖ ^ 2)⁻¹) • v‖ =
      |(1 + ‖z₁‖ ^ 2)⁻¹ - (1 + ‖z₂‖ ^ 2)⁻¹| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hterm2 : ‖(2 : ℝ) • (inner ℝ (dampedField z₁ - dampedField z₂) v • dampedField z₁ +
      inner ℝ (dampedField z₂) v • (dampedField z₁ - dampedField z₂))‖ ≤
      2 * (‖inner ℝ (dampedField z₁ - dampedField z₂) v • dampedField z₁‖ +
        ‖inner ℝ (dampedField z₂) v • (dampedField z₁ - dampedField z₂)‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    gcongr; exact norm_add_le _ _
  calc ‖((1 + ‖z₁‖ ^ 2)⁻¹ - (1 + ‖z₂‖ ^ 2)⁻¹) • v -
        (2 : ℝ) • (inner ℝ (dampedField z₁ - dampedField z₂) v • dampedField z₁ +
          inner ℝ (dampedField z₂) v • (dampedField z₁ - dampedField z₂))‖
      ≤ ‖((1 + ‖z₁‖ ^ 2)⁻¹ - (1 + ‖z₂‖ ^ 2)⁻¹) • v‖ +
        ‖(2 : ℝ) • (inner ℝ (dampedField z₁ - dampedField z₂) v • dampedField z₁ +
          inner ℝ (dampedField z₂) v • (dampedField z₁ - dampedField z₂))‖ := norm_sub_le _ _
    _ ≤ |(1 + ‖z₁‖ ^ 2)⁻¹ - (1 + ‖z₂‖ ^ 2)⁻¹| * ‖v‖ +
        2 * (‖inner ℝ (dampedField z₁ - dampedField z₂) v • dampedField z₁‖ +
          ‖inner ℝ (dampedField z₂) v • (dampedField z₁ - dampedField z₂)‖) := by
        rw [hterm1]; linarith
    _ ≤ ‖z₁ - z₂‖ * ‖v‖ + 2 * (‖z₁ - z₂‖ * ‖v‖ + ‖z₁ - z₂‖ * ‖v‖) := by gcongr
    _ = 5 * ‖z₁ - z₂‖ * ‖v‖ := by ring

/-- Genuine two-dimensional nonlinear state-dependent control dynamics
`dampedControlDynamics z u = u - (1 / (4 * (1 + ‖z‖ ^ 2))) • z` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def dampedControlDynamics (z u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  u - (1 / (4 * (1 + ‖z‖ ^ 2))) • z

theorem dampedControlDynamics_def (z u : EuclideanSpace ℝ (Fin 2)) :
    dampedControlDynamics z u = u - (1 / (4 * (1 + ‖z‖ ^ 2))) • z :=
  rfl

@[simp, grind =]
theorem dampedControlDynamics_zero_left (u : EuclideanSpace ℝ (Fin 2)) :
    dampedControlDynamics 0 u = u := by simp [dampedControlDynamics_def]

@[simp, grind =]
theorem dampedControlDynamics_apply (z u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    dampedControlDynamics z u i = u i - (1 / (4 * (1 + ‖z‖ ^ 2))) * z i := by
  simp [dampedControlDynamics_def]

private lemma dampedControlDynamics_eq_sub_dampedField (z u : EuclideanSpace ℝ (Fin 2)) :
    dampedControlDynamics z u = u - (1 / 4 : ℝ) • dampedField z := by
  rw [dampedControlDynamics_def, dampedField, smul_smul]
  have hden : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
  congr 2; field_simp [hden]

/-- On the control ball `Metric.closedBall 0 2`, `dampedControlDynamics` satisfies
`IsBoundedLipschitzDynamics` with amplitude bound `M = 3` and Lipschitz constant `L = 1 / 2`. -/
theorem isBoundedLipschitzDynamics_dampedControlDynamics :
    IsBoundedLipschitzDynamics dampedControlDynamics (Metric.closedBall 0 2) 3 (1 / 2) := by
  rw [isBoundedLipschitzDynamics_iff]
  have hdiff_field : Differentiable ℝ (dampedField (E := EuclideanSpace ℝ (Fin 2))) :=
    fun z ↦ (hasFDerivAt_dampedField z).differentiableAt
  have hcont : Continuous (Function.uncurry dampedControlDynamics) := by
    rw [show Function.uncurry dampedControlDynamics =
      fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        p.2 - (1 / 4 : ℝ) • dampedField p.1 by
      ext p i; exact congrArg (· i) (dampedControlDynamics_eq_sub_dampedField p.1 p.2)]
    exact continuous_snd.sub ((hdiff_field.continuous.comp continuous_fst).const_smul (1 / 4 : ℝ))
  refine ⟨by norm_num, by norm_num, hcont.continuousOn, fun z u hu ↦ ?_, fun z y u _ ↦ ?_⟩
  · rw [dampedControlDynamics_eq_sub_dampedField]
    have hu_le : ‖u‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    calc ‖u - (1 / 4 : ℝ) • dampedField z‖
        ≤ ‖u‖ + ‖(1 / 4 : ℝ) • dampedField z‖ := norm_sub_le _ _
      _ = ‖u‖ + (1 / 4 : ℝ) * ‖dampedField z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ 3 := by linarith [norm_dampedField_le z]
  · rw [show dampedControlDynamics z u - dampedControlDynamics y u =
      -(1 / 4 : ℝ) • (dampedField z - dampedField y) by
      rw [dampedControlDynamics_eq_sub_dampedField, dampedControlDynamics_eq_sub_dampedField]
      module, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by norm_num), neg_neg]
    linarith [norm_dampedField_sub_le z y]

private lemma hasFDerivAt_dampedControlDynamics (u z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w ↦ dampedControlDynamics w u) (-(1 / 4 : ℝ) • dampedFieldDeriv z) z := by
  rw [funext fun w ↦ dampedControlDynamics_eq_sub_dampedField w u]
  simpa [neg_smul] using ((hasFDerivAt_dampedField z).const_smul (1 / 4 : ℝ)).const_sub u

private lemma fderiv_dampedControlDynamics_lip (u z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (fun w ↦ dampedControlDynamics w u) z₁ -
      fderiv ℝ (fun w ↦ dampedControlDynamics w u) z₂‖ ≤ (5 / 4 : ℝ) * ‖z₁ - z₂‖ := by
  rw [(hasFDerivAt_dampedControlDynamics u z₁).fderiv,
    (hasFDerivAt_dampedControlDynamics u z₂).fderiv, show
    -(1 / 4 : ℝ) • dampedFieldDeriv z₁ - -(1 / 4 : ℝ) • dampedFieldDeriv z₂ =
    -(1 / 4 : ℝ) • (dampedFieldDeriv z₁ - dampedFieldDeriv z₂) by module,
    norm_smul, Real.norm_eq_abs, abs_of_nonpos (by norm_num), neg_neg]
  linarith [norm_dampedFieldDeriv_sub_le z₁ z₂]

/-- On `Metric.closedBall 0 2`, `dampedControlDynamics` satisfies two-sided local $C^{1,1}$
midpoint regularity in the state variable (`IsUniformlyC11InState`). -/
theorem isUniformlyC11InState_dampedControlDynamics :
    IsUniformlyC11InState dampedControlDynamics (Metric.closedBall 0 2) :=
  isUniformlyC11InState_of_lipschitz_fderiv (K_f := 5 / 4) (by norm_num)
    (fun u _ z ↦ (hasFDerivAt_dampedControlDynamics u z).differentiableAt)
    (fun u _ z₁ z₂ ↦ fderiv_dampedControlDynamics_lip u z₁ z₂)

/-- On `Metric.closedBall 0 2`, `dampedControlDynamics` satisfies
`HasLocallyLipschitzFDerivInState`. -/
theorem hasLocallyLipschitzFDerivInState_dampedControlDynamics :
    HasLocallyLipschitzFDerivInState dampedControlDynamics (Metric.closedBall 0 2) :=
  hasLocallyLipschitzFDerivInState_of_lipschitz_fderiv (K_f := 5 / 4) (by norm_num)
    (fun u _ z ↦ (hasFDerivAt_dampedControlDynamics u z).differentiableAt)
    (fun u _ z₁ z₂ ↦ fderiv_dampedControlDynamics_lip u z₁ z₂)

/-- On `Metric.closedBall 0 2`, `dampedControlDynamics` satisfies the Petrov controllability
condition `HasPetrovCondition` toward the unit closed ball `Metric.closedBall 0 1` in
`EuclideanSpace ℝ (Fin 2)` with parameters `μ = 1` and `σ = 1`. -/
theorem hasPetrovCondition_dampedControlDynamics :
    HasPetrovCondition dampedControlDynamics (Metric.closedBall 0 2)
      (Metric.closedBall 0 1) 1 1 := by
  refine hasPetrovCondition_of_unit_normal (Metric.nonempty_closedBall.mpr zero_le_one)
    (isCompact_closedBall 0 1) one_pos one_pos fun z ν hν ↦ ⟨(-2 : ℝ) • ν, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hν, Real.norm_eq_abs]; norm_num
  · rw [dampedControlDynamics_eq_sub_dampedField, inner_sub_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hν, RCLike.conj_to_real, RCLike.conj_to_real]
    have hcs : |inner ℝ (dampedField z) ν| ≤ 1 / 2 := by
      calc |inner ℝ (dampedField z) ν| ≤ ‖dampedField z‖ * ‖ν‖ := abs_real_inner_le_norm _ _
        _ ≤ (1 / 2) * 1 := by rw [hν]; linarith [norm_dampedField_le z]
        _ = 1 / 2 := mul_one _
    linarith [(abs_le.mp hcs).1]

end DampedControlDynamics

end Papers.arxiv_2304_13569
