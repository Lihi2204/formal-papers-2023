module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Blanchard, Alexandra Carpentier,
   Oleksandr Zadorozhnyi, "Moment inequalities for sums of weakly dependent random fields",
   arXiv:2306.16403, https://arxiv.org/abs/2306.16403, DOI: https://doi.org/10.3150/23-bej1682.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16403.DyadicOrder
public import Papers.arxiv_2306_16403.WeakDependence
public import Papers.arxiv_2306_16403.MainResults
public import Papers.arxiv_2306_16403.SpecificRates
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shift-Stationary Moving-Average Lattice Witness

Constructs a shift-stationary, `1`-dependent moving-average random field on $\mathbb{Z}^d$ over an
infinite product Rademacher probability space under standard Lean axioms, providing an
intended-domain joint instantiation of all main hyperrectangle bounds (`MainResults`) and
hypercube rate corollaries (`SpecificRates`):

1. **Infinite product Rademacher lattice space**: `fairBoolMeasure`, `latticeMeasure`, and i.i.d.
   Rademacher innovations `latticeInnov` on `Fin d → ℤ`.
2. **Shift-stationary moving-average field**: `movingAvgLatticeField` and lattice translations
   `shiftConfig`, with shift-stationarity (`movingAvgLatticeField_stationary`), non-zero
   nearest-neighbor covariance `1 / 2` (`movingAvgLatticeField_cov_unitStep`), and strictly
   positive partial-sum $L^p$ norms (`movingAvgLatticeField_centeredSum_lpNorm_pos`).
3. **Projective weak dependence & joint instantiation**: `oneDepPhi`,
   `movingAvgLatticeField_isWeakDep` for all `1 ≤ p ≤ ⊤`, polynomial and stretched-exponential
   rate envelopes (`movingAvgLatticeField_isWeakDep_poly`,
   `movingAvgLatticeField_isWeakDep_stretchedExp`), and simultaneous instantiation of all main and
   specific-rate bounds (`movingAvgLatticeField_joint_instantiation`).

## Main declarations

* `Papers.arxiv_2306_16403.fairBoolMeasure`, `Papers.arxiv_2306_16403.latticeMeasure`,
  `Papers.arxiv_2306_16403.latticeInnov`
* `Papers.arxiv_2306_16403.movingAvgLatticeField`, `Papers.arxiv_2306_16403.shiftConfig`,
  `Papers.arxiv_2306_16403.movingAvgLatticeField_stationary`,
  `Papers.arxiv_2306_16403.movingAvgLatticeField_cov_unitStep`,
  `Papers.arxiv_2306_16403.movingAvgLatticeField_centeredSum_lpNorm_pos`
* `Papers.arxiv_2306_16403.oneDepPhi`,
  `Papers.arxiv_2306_16403.movingAvgLatticeField_isWeakDep`,
  `Papers.arxiv_2306_16403.movingAvgLatticeField_isWeakDep_poly`,
  `Papers.arxiv_2306_16403.movingAvgLatticeField_isWeakDep_stretchedExp`,
  `Papers.arxiv_2306_16403.movingAvgLatticeField_joint_instantiation`

## Source correspondence

Source: `rev_bernoulli_dependentspatialsprocesses.tex`
(`arXiv:2306.16403`):

* `\label{def:weak_spat_dep_new}`: `oneDepPhi`, `movingAvgLatticeField_isWeakDep`.
* `\label{thm:mres_rect2_new}` / `\label{cor:specific_rates}`:
  `movingAvgLatticeField_isWeakDep_poly`, `movingAvgLatticeField_isWeakDep_stretchedExp`,
  `movingAvgLatticeField_joint_instantiation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16403

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### Infinite product Rademacher probability space on `Fin d → ℤ` -/

section LatticeInnovations

/-- Fair uniform probability measure on `Bool` assigning mass `1 / 2` to `true` and `false`. -/
noncomputable def fairBoolMeasure : Measure Bool :=
  Measure.uniformOfFinset (Finset.univ : Finset Bool)

theorem fairBoolMeasure_def :
    fairBoolMeasure = Measure.uniformOfFinset (Finset.univ : Finset Bool) :=
  (rfl)

private lemma fairBoolMeasure_singleton (b : Bool) : fairBoolMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [fairBoolMeasure_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ b)]
  simp

private lemma fairBoolMeasure_real_singleton (b : Bool) : fairBoolMeasure.real {b} = 1 / 2 := by
  rw [measureReal_def, fairBoolMeasure_singleton]
  norm_num

/-- `fairBoolMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  refine ⟨?_⟩
  rw [fairBoolMeasure_def, Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self]

/-- Expectation with respect to `fairBoolMeasure` is the arithmetic mean over `true` and `false`. -/
@[simp]
theorem integral_fairBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairBoolMeasure = (f true + f false) / 2 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, smul_eq_mul, fairBoolMeasure_real_singleton]
  ring

/-- Infinite product measure of independent fair coin flips indexed by $\mathbb{Z}^d$. -/
noncomputable def latticeMeasure (d : ℕ) : Measure ((Fin d → ℤ) → Bool) :=
  Measure.infinitePi (fun _ : Fin d → ℤ ↦ fairBoolMeasure)

theorem latticeMeasure_def (d : ℕ) :
    latticeMeasure d = Measure.infinitePi (fun _ : Fin d → ℤ ↦ fairBoolMeasure) :=
  (rfl)

/-- `latticeMeasure d` is a probability measure on `(Fin d → ℤ) → Bool`. -/
instance instIsProbabilityMeasureLatticeMeasure (d : ℕ) :
    IsProbabilityMeasure (latticeMeasure d) := by
  rw [latticeMeasure_def]
  infer_instance

/-- Coordinate Rademacher innovation `ξ_u(ω) ∈ {-1, +1}` at lattice site `u ∈ ℤ^d`. -/
def latticeInnov {d : ℕ} (u : Fin d → ℤ) (ω : (Fin d → ℤ) → Bool) : ℝ :=
  if ω u then 1 else -1

theorem latticeInnov_def {d : ℕ} (u : Fin d → ℤ) :
    latticeInnov u = fun ω : (Fin d → ℤ) → Bool ↦ if ω u then 1 else -1 :=
  (rfl)

theorem latticeInnov_apply {d : ℕ} (u : Fin d → ℤ) (ω : (Fin d → ℤ) → Bool) :
    latticeInnov u ω = if ω u then 1 else -1 :=
  (rfl)

/-- Each lattice innovation `latticeInnov u` is measurable on the product space. -/
theorem measurable_latticeInnov {d : ℕ} (u : Fin d → ℤ) : Measurable (latticeInnov u) := by
  rw [latticeInnov_def]
  exact (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
    (measurable_pi_apply u)

/-- Every Rademacher innovation has unit absolute value. -/
@[simp]
theorem abs_latticeInnov {d : ℕ} (u : Fin d → ℤ) (ω : (Fin d → ℤ) → Bool) :
    |latticeInnov u ω| = 1 := by
  rw [latticeInnov_apply]
  cases ω u <;> norm_num

/-- Every Rademacher innovation squares to `1`. -/
@[simp]
theorem sq_latticeInnov {d : ℕ} (u : Fin d → ℤ) (ω : (Fin d → ℤ) → Bool) :
    (latticeInnov u ω) ^ 2 = 1 := by
  rw [latticeInnov_apply]
  cases ω u <;> norm_num

/-- Each `latticeInnov u` belongs to `L^p(latticeMeasure d)` for every `p : ℝ≥0∞`. -/
theorem memLp_latticeInnov {d : ℕ} (u : Fin d → ℤ) (p : ℝ≥0∞) :
    MemLp (latticeInnov u) p (latticeMeasure d) :=
  MemLp.of_bound (measurable_latticeInnov u).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs])

private lemma integrable_latticeInnov {d : ℕ} (u : Fin d → ℤ) :
    Integrable (latticeInnov u) (latticeMeasure d) :=
  memLp_one_iff_integrable.mp (memLp_latticeInnov u 1)

/-- Each coordinate Rademacher innovation has mean `0` under `latticeMeasure d`. -/
@[simp]
theorem integral_latticeInnov {d : ℕ} (u : Fin d → ℤ) :
    ∫ ω, latticeInnov u ω ∂latticeMeasure d = 0 := by
  let g : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hg : Measurable g := Measurable.of_discrete
  have hmap : (latticeMeasure d).map (fun ω ↦ ω u) = fairBoolMeasure := by
    rw [latticeMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : Fin d → ℤ ↦ fairBoolMeasure) u
  have hint : ∫ b, g b ∂(latticeMeasure d).map (fun ω ↦ ω u) =
      ∫ ω, g (ω u) ∂latticeMeasure d :=
    integral_map (measurable_pi_apply u).aemeasurable hg.aestronglyMeasurable
  rw [hmap] at hint
  exact hint.symm.trans (by simp [g])

/-- Each coordinate Rademacher innovation has second moment `1` under `latticeMeasure d`. -/
theorem integral_sq_latticeInnov {d : ℕ} (u : Fin d → ℤ) :
    ∫ ω, (latticeInnov u ω) ^ 2 ∂latticeMeasure d = 1 := by
  simp

/-- The family of coordinate Rademacher innovations is mutually independent under
`latticeMeasure d`. -/
theorem iIndepFun_latticeInnov (d : ℕ) :
    iIndepFun (latticeInnov (d := d)) (latticeMeasure d) := by
  rw [latticeMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : Fin d → ℤ ↦ fairBoolMeasure)
    (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1) (fun _ ↦ Measurable.of_discrete)

private lemma variance_latticeInnov {d : ℕ} (u : Fin d → ℤ) :
    Var[latticeInnov u; latticeMeasure d] = 1 := by
  rw [variance_of_integral_eq_zero (measurable_latticeInnov u).aemeasurable
    (integral_latticeInnov u), integral_sq_latticeInnov]

private lemma cov_latticeInnov {d : ℕ} (u v : Fin d → ℤ) :
    cov[latticeInnov u, latticeInnov v; latticeMeasure d] = if u = v then 1 else 0 := by
  split_ifs with huv
  · subst huv
    rw [covariance_self (measurable_latticeInnov u).aemeasurable, variance_latticeInnov]
  · exact ((iIndepFun_latticeInnov d).indepFun huv).covariance_eq_zero
      (memLp_latticeInnov u 2) (memLp_latticeInnov v 2)

private lemma indep_fieldSigma_latticeInnov {d : ℕ} {S T : Set (Fin d → ℤ)}
    (hST : Disjoint S T) :
    Indep (fieldSigma (latticeInnov (d := d)) S)
      (fieldSigma (latticeInnov (d := d)) T) (latticeMeasure d) := by
  rw [fieldSigma_def, fieldSigma_def]
  exact indep_iSup_of_disjoint (fun u ↦ (measurable_latticeInnov u).comap_le)
    (iIndepFun_latticeInnov d).iIndep hST

end LatticeInnovations

/-! ### Shift-stationary `1`-dependent moving-average random field on $\mathbb{Z}^d$ -/

section MovingAverageField

/-- Causal `1`-dependent moving-average random field
$X_t = \xi_t + \frac{1}{2} \sum_{j=1}^d \xi_{t - e_j}$ on $\mathbb{Z}^d$. -/
noncomputable def movingAvgLatticeField {d : ℕ} (t : Fin d → ℤ) (ω : (Fin d → ℤ) → Bool) : ℝ :=
  latticeInnov t ω + (1 / 2 : ℝ) * ∑ j : Fin d, latticeInnov (t - Pi.single j 1) ω

theorem movingAvgLatticeField_def {d : ℕ} (t : Fin d → ℤ) :
    movingAvgLatticeField t = fun ω : (Fin d → ℤ) → Bool ↦
      latticeInnov t ω + (1 / 2 : ℝ) * ∑ j : Fin d, latticeInnov (t - Pi.single j 1) ω :=
  (rfl)

@[simp]
theorem movingAvgLatticeField_apply {d : ℕ} (t : Fin d → ℤ) (ω : (Fin d → ℤ) → Bool) :
    movingAvgLatticeField t ω =
      latticeInnov t ω + (1 / 2 : ℝ) * ∑ j : Fin d, latticeInnov (t - Pi.single j 1) ω :=
  (rfl)

/-- `movingAvgLatticeField t` is measurable for every site `t ∈ ℤ^d`. -/
theorem measurable_movingAvgLatticeField {d : ℕ} (t : Fin d → ℤ) :
    Measurable (movingAvgLatticeField t) := by
  rw [movingAvgLatticeField_def]
  exact (measurable_latticeInnov t).add
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_latticeInnov _))

private lemma measurable_movingAvgLatticeField_fieldSigma {d : ℕ} {S : Set (Fin d → ℤ)}
    {t : Fin d → ℤ} (ht : t ∈ S) (hstep : ∀ j : Fin d, t - Pi.single j 1 ∈ S) :
    Measurable[fieldSigma (latticeInnov (d := d)) S] (movingAvgLatticeField t) := by
  rw [movingAvgLatticeField_def]
  exact (measurable_of_mem_fieldSigma latticeInnov ht).add
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_of_mem_fieldSigma latticeInnov (hstep j)))

/-- Uniform pointwise bound `|X_t(ω)| ≤ 1 + d / 2` on `movingAvgLatticeField`. -/
theorem abs_movingAvgLatticeField_le {d : ℕ} (t : Fin d → ℤ) (ω : (Fin d → ℤ) → Bool) :
    |movingAvgLatticeField t ω| ≤ 1 + (d : ℝ) / 2 := by
  rw [movingAvgLatticeField_apply]
  calc |latticeInnov t ω + (1 / 2 : ℝ) * ∑ j : Fin d, latticeInnov (t - Pi.single j 1) ω|
      ≤ |latticeInnov t ω| +
          |(1 / 2 : ℝ) * ∑ j : Fin d, latticeInnov (t - Pi.single j 1) ω| := abs_add_le _ _
    _ ≤ 1 + (1 / 2 : ℝ) * ∑ j : Fin d, |latticeInnov (t - Pi.single j 1) ω| := by
        rw [abs_latticeInnov, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ = 1 + (d : ℝ) / 2 := by
        simp [abs_latticeInnov]
        ring

/-- `movingAvgLatticeField t` belongs to `L^p(latticeMeasure d)` for all `p : ℝ≥0∞`. -/
theorem memLp_movingAvgLatticeField {d : ℕ} (t : Fin d → ℤ) (p : ℝ≥0∞) :
    MemLp (movingAvgLatticeField t) p (latticeMeasure d) :=
  MemLp.of_bound (measurable_movingAvgLatticeField t).aestronglyMeasurable (1 + (d : ℝ) / 2)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_movingAvgLatticeField_le t ω)

/-- `movingAvgLatticeField t` is centered (`𝔼[X_t] = 0`) at every lattice site `t`. -/
theorem integral_movingAvgLatticeField {d : ℕ} (t : Fin d → ℤ) :
    ∫ ω, movingAvgLatticeField t ω ∂latticeMeasure d = 0 := by
  simp_rw [movingAvgLatticeField_apply]
  have hsum_int : Integrable (fun ω ↦ ∑ j : Fin d, latticeInnov (t - Pi.single j 1) ω)
      (latticeMeasure d) :=
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_latticeInnov (d := d) (t - Pi.single j 1)
  have hsum_eq := integral_finsetSum (Finset.univ : Finset (Fin d))
    (f := fun j ↦ latticeInnov (d := d) (t - Pi.single j 1)) (fun _ _ ↦ integrable_latticeInnov _)
  rw [integral_add (integrable_latticeInnov t) (hsum_int.const_mul (1 / 2 : ℝ)),
    integral_const_mul, hsum_eq]
  simp

/-- Lattice configuration shift `(shiftConfig v ω) u = ω (u + v)` on `(Fin d → ℤ) → Bool`. -/
def shiftConfig {d : ℕ} (v : Fin d → ℤ) (ω : (Fin d → ℤ) → Bool) : (Fin d → ℤ) → Bool :=
  fun u ↦ ω (u + v)

theorem shiftConfig_def {d : ℕ} (v : Fin d → ℤ) :
    shiftConfig v = fun (ω : (Fin d → ℤ) → Bool) (u : Fin d → ℤ) ↦ ω (u + v) :=
  (rfl)

@[simp]
theorem shiftConfig_apply {d : ℕ} (v : Fin d → ℤ) (ω : (Fin d → ℤ) → Bool) (u : Fin d → ℤ) :
    shiftConfig v ω u = ω (u + v) :=
  (rfl)

/-- Lattice translations `shiftConfig v` preserve the product measure `latticeMeasure d`. -/
theorem measurePreserving_shiftConfig {d : ℕ} (v : Fin d → ℤ) :
    MeasurePreserving (shiftConfig v) (latticeMeasure d) (latticeMeasure d) := by
  refine ⟨measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (u + v), ?_⟩
  rw [latticeMeasure_def, shiftConfig_def]
  exact Measure.map_infinitePi_infinitePi_of_inj (add_left_injective v)

/-- `movingAvgLatticeField` is equivariant with respect to lattice configuration shifts. -/
theorem movingAvgLatticeField_add_eq_comp_shiftConfig {d : ℕ} (t v : Fin d → ℤ)
    (ω : (Fin d → ℤ) → Bool) :
    movingAvgLatticeField (t + v) ω = movingAvgLatticeField t (shiftConfig v ω) := by
  simp only [movingAvgLatticeField_apply, latticeInnov_apply, shiftConfig_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_sub_right_comm]

/-- Shift-stationarity of `movingAvgLatticeField`: `X_{t + v}` and `X_t` have identical laws under
`latticeMeasure d` for all `t, v ∈ ℤ^d`. -/
theorem movingAvgLatticeField_stationary {d : ℕ} (t v : Fin d → ℤ) :
    IdentDistrib (movingAvgLatticeField (t + v)) (movingAvgLatticeField t)
      (latticeMeasure d) (latticeMeasure d) := by
  have hcomp : movingAvgLatticeField (t + v) = movingAvgLatticeField t ∘ shiftConfig v :=
    funext (movingAvgLatticeField_add_eq_comp_shiftConfig t v)
  refine ⟨(measurable_movingAvgLatticeField (t + v)).aemeasurable,
    (measurable_movingAvgLatticeField t).aemeasurable, ?_⟩
  rw [hcomp, ← Measure.map_map (measurable_movingAvgLatticeField t)
    (measurePreserving_shiftConfig v).measurable, (measurePreserving_shiftConfig v).map_eq]

/-- Strict process-level shift-stationarity: the translated field `t ↦ X_{t + v}` has the same
joint distribution on `(Fin d → ℤ) → ℝ` as `t ↦ X_t`. -/
theorem movingAvgLatticeField_process_stationary {d : ℕ} (v : Fin d → ℤ) :
    IdentDistrib (fun ω t ↦ movingAvgLatticeField (t + v) ω)
      (fun ω t ↦ movingAvgLatticeField t ω) (latticeMeasure d) (latticeMeasure d) := by
  have hm1 : Measurable fun (ω : (Fin d → ℤ) → Bool) t ↦ movingAvgLatticeField (t + v) ω :=
    measurable_pi_iff.mpr fun t ↦ measurable_movingAvgLatticeField (t + v)
  have hm0 : Measurable fun (ω : (Fin d → ℤ) → Bool) t ↦ movingAvgLatticeField t ω :=
    measurable_pi_iff.mpr fun t ↦ measurable_movingAvgLatticeField t
  have hcomp : (fun ω t ↦ movingAvgLatticeField (t + v) ω) =
      (fun ω t ↦ movingAvgLatticeField t ω) ∘ shiftConfig v :=
    funext fun ω ↦ funext fun t ↦ movingAvgLatticeField_add_eq_comp_shiftConfig t v ω
  refine ⟨hm1.aemeasurable, hm0.aemeasurable, ?_⟩
  rw [hcomp, ← Measure.map_map hm0 (measurePreserving_shiftConfig v).measurable,
    (measurePreserving_shiftConfig v).map_eq]

/-- Non-trivial nearest-neighbor spatial dependence: for every lattice site `t` and coordinate
direction `i`, `cov[X_t, X_{t + e_i}] = 1 / 2`. -/
theorem movingAvgLatticeField_cov_unitStep {d : ℕ} (t : Fin d → ℤ) (i : Fin d) :
    cov[movingAvgLatticeField t, movingAvgLatticeField (t + Pi.single i 1);
      latticeMeasure d] = 1 / 2 := by
  let P := latticeMeasure d
  let s := t + Pi.single i 1
  let L : ((Fin d → ℤ) → Bool) → ℝ := fun ω ↦
    (1 / 2 : ℝ) * ∑ j : Fin d, latticeInnov (t - Pi.single j 1) ω
  let R : ((Fin d → ℤ) → Bool) → ℝ := fun ω ↦
    (1 / 2 : ℝ) * ∑ k : Fin d, latticeInnov (s - Pi.single k 1) ω
  have hL : MemLp L 2 P :=
    (memLp_finsetSum Finset.univ fun j _ ↦ memLp_latticeInnov (t - Pi.single j 1) 2).const_mul _
  have hR : MemLp R 2 P :=
    (memLp_finsetSum Finset.univ fun k _ ↦ memLp_latticeInnov (s - Pi.single k 1) 2).const_mul _
  have hne_ts : t ≠ s := fun h ↦ by
    have hi := congrFun h i
    simp [s] at hi
  have hts_sub : ∀ k : Fin d, (t = s - Pi.single k 1) ↔ k = i := fun k ↦ by
    constructor
    · intro h
      by_contra hki
      have hi := congrFun h i
      simp [s, Pi.single_eq_of_ne' hki] at hi
    · rintro rfl
      ext m
      simp [s]
  have hne_sub_s : ∀ j : Fin d, t - Pi.single j 1 ≠ s := fun j h ↦ by
    have hi := congrFun h i
    have hj_nn : (0 : ℤ) ≤ (Pi.single j 1 : Fin d → ℤ) i := by
      by_cases hji : i = j <;> simp [hji]
    simp only [s, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same] at hi
    omega
  have hne_sub_sub : ∀ j k : Fin d, t - Pi.single j 1 ≠ s - Pi.single k 1 := fun j k h ↦ by
    by_cases hji : j = i
    · subst hji
      have hj := congrFun h j
      have hk_le : (Pi.single k 1 : Fin d → ℤ) j ≤ 1 := by
        by_cases hkj : j = k <;> simp [hkj]
      simp only [s, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same] at hj
      omega
    · by_cases hkj : k = j
      · subst hkj
        have hi := congrFun h i
        simp [s, Pi.single_eq_of_ne (Ne.symm hji)] at hi
      · have hj := congrFun h j
        simp [s, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne (Ne.symm hkj)] at hj
  change cov[latticeInnov t + L, latticeInnov s + R; P] = 1 / 2
  rw [covariance_add_left (memLp_latticeInnov t 2) hL ((memLp_latticeInnov s 2).add hR),
    covariance_add_right (memLp_latticeInnov t 2) (memLp_latticeInnov s 2) hR,
    covariance_add_right hL (memLp_latticeInnov s 2) hR]
  have hc1 : cov[latticeInnov t, latticeInnov s; P] = 0 := by
    rw [cov_latticeInnov, ite_eq_right_iff.mpr fun h ↦ absurd h hne_ts]
  have hc2 : cov[latticeInnov t, R; P] = 1 / 2 := by
    dsimp only [R]
    rw [covariance_const_mul_right,
      covariance_fun_sum_right (fun k ↦ memLp_latticeInnov _ 2) (memLp_latticeInnov t 2)]
    have hsum : (∑ k : Fin d, cov[latticeInnov t, latticeInnov (s - Pi.single k 1); P]) = 1 := by
      dsimp only [P]
      simp_rw [cov_latticeInnov, hts_sub]
      simp
    rw [hsum, mul_one]
  have hc3 : cov[L, latticeInnov s; P] = 0 := by
    dsimp only [L]
    rw [covariance_const_mul_left,
      covariance_fun_sum_left (fun j ↦ memLp_latticeInnov _ 2) (memLp_latticeInnov s 2)]
    have hsum : (∑ j : Fin d, cov[latticeInnov (t - Pi.single j 1), latticeInnov s; P]) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [cov_latticeInnov, ite_eq_right_iff.mpr fun h ↦ absurd h (hne_sub_s j)]
    rw [hsum, mul_zero]
  have hc4 : cov[L, R; P] = 0 := by
    dsimp only [L, R]
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_fun_sum_fun_sum (fun j ↦ memLp_latticeInnov _ 2) (fun k ↦ memLp_latticeInnov _ 2)]
    have hsum : (∑ j : Fin d, ∑ k : Fin d,
        cov[latticeInnov (t - Pi.single j 1), latticeInnov (s - Pi.single k 1); P]) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [cov_latticeInnov, ite_eq_right_iff.mpr fun h ↦ absurd h (hne_sub_sub j k)]
    rw [hsum, mul_zero, mul_zero]
  rw [hc1, hc2, hc3, hc4]
  ring

/-- On every non-empty hypercube `rectOne (fun _ ↦ n)` (`n ≥ 1`), the centered partial sum of
`movingAvgLatticeField` has $L^p$ norm at least `1` for all `2 ≤ p`. -/
theorem movingAvgLatticeField_centeredSum_lpNorm_pos {d : ℕ} {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : (2 : ℝ) ≤ p) :
    1 ≤ lpNorm (centeredSum (rectOne (fun _ : Fin d ↦ n)) movingAvgLatticeField
      (latticeMeasure d)) (ENNReal.ofReal p) (latticeMeasure d) := by
  let P := latticeMeasure d
  let D := rectOne (fun _ : Fin d ↦ n)
  let S := centeredSum D movingAvgLatticeField P
  let tMax : Fin d → ℤ := fun _ ↦ (n : ℤ)
  have htMax : tMax ∈ D := mem_rectOne.mpr fun _ ↦ ⟨by dsimp only [tMax]; exact_mod_cast hn, le_rfl⟩
  let R : ((Fin d → ℤ) → Bool) → ℝ := fun ω ↦
    (1 / 2 : ℝ) * ∑ j : Fin d, latticeInnov (tMax - Pi.single j 1) ω +
      ∑ t ∈ D.erase tMax, movingAvgLatticeField t ω
  have hS_decomp : S = fun ω ↦ latticeInnov tMax ω + R ω := by
    ext ω
    dsimp only [S, P]
    simp only [centeredSum_def, integral_movingAvgLatticeField, sub_zero]
    rw [← Finset.add_sum_erase D _ htMax, movingAvgLatticeField_apply, add_assoc]
  have hR_memLp2 : MemLp R 2 P :=
    ((memLp_finsetSum Finset.univ fun j _ ↦
      memLp_latticeInnov (tMax - Pi.single j 1) 2).const_mul _).add
      (memLp_finsetSum (D.erase tMax) fun t _ ↦ memLp_movingAvgLatticeField t 2)
  let S1 : Set (Fin d → ℤ) := {tMax}
  let S2 : Set (Fin d → ℤ) := {u | u ≠ tMax}
  have hdisj : Disjoint S1 S2 :=
    Set.disjoint_left.mpr fun u hu1 hu2 ↦ hu2 (Set.mem_singleton_iff.mp hu1)
  have hm1 : Measurable[fieldSigma (latticeInnov (d := d)) S1] (latticeInnov tMax) :=
    measurable_of_mem_fieldSigma latticeInnov (Set.mem_singleton tMax)
  have htMax_sub : ∀ j : Fin d, tMax - Pi.single j 1 ∈ S2 := fun j h ↦ by
    have hj := congrFun h j
    simp [tMax] at hj
  have herase_sub : ∀ t ∈ D.erase tMax, ∀ j : Fin d, t - Pi.single j 1 ∈ S2 := fun t ht j h ↦ by
    have htD := (mem_rectOne.mp (Finset.mem_of_mem_erase ht) j).2
    have hj := congrFun h j
    simp only [tMax, Pi.sub_apply, Pi.single_eq_same] at hj
    omega
  have hm2 : Measurable[fieldSigma (latticeInnov (d := d)) S2] R := by
    refine (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_of_mem_fieldSigma latticeInnov (htMax_sub j))).add
      (Finset.measurable_sum (D.erase tMax) fun t ht ↦
        measurable_movingAvgLatticeField_fieldSigma (Finset.ne_of_mem_erase ht) (herase_sub t ht))
  have hindep : latticeInnov tMax ⟂ᵢ[P] R :=
    (IndepFun_iff_Indep (latticeInnov tMax) R P).mpr
      (indep_of_indep_of_le (indep_fieldSigma_latticeInnov hdisj) hm1.comap_le hm2.comap_le)
  have hvarS : 1 ≤ Var[S; P] := by
    have hveq : Var[S; P] = Var[latticeInnov tMax; P] + Var[R; P] := by
      rw [hS_decomp]
      exact hindep.variance_fun_add (memLp_latticeInnov tMax 2) hR_memLp2
    linarith [variance_latticeInnov (d := d) tMax, variance_nonneg R P]
  have hS_meas : Measurable S :=
    measurable_centeredSum D (fun t _ ↦ measurable_movingAvgLatticeField t) P
  have hS_int0 : ∫ ω, S ω ∂P = 0 :=
    integral_centeredSum_eq_zero D fun t _ ↦
      memLp_one_iff_integrable.mp (memLp_movingAvgLatticeField t 1)
  have hint_sq : 1 ≤ ∫ ω, ‖S ω‖ ^ (2 : ℝ) ∂P := by
    have hveq : Var[S; P] = ∫ ω, ‖S ω‖ ^ (2 : ℝ) ∂P := by
      rw [variance_of_integral_eq_zero hS_meas.aemeasurable hS_int0]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    linarith
  have hlp2 : 1 ≤ lpNorm S 2 P := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hS_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    exact Real.one_le_rpow hint_sq (by norm_num)
  have hS_memLp : MemLp S (ENNReal.ofReal p) P :=
    memLp_centeredSum D fun t _ ↦ memLp_movingAvgLatticeField t (ENNReal.ofReal p)
  have hexp_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_ofNat 2 ▸ ENNReal.ofReal_le_ofReal hp
  have hmono : lpNorm S 2 P ≤ lpNorm S (ENNReal.ofReal p) P := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hS_memLp.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hexp_le)
  exact hlp2.trans hmono

end MovingAverageField

/-! ### Projective weak dependence and simultaneous theorem instantiation -/

section WeakDepAndInstantiation

/-- `1`-dependent projective weak-dependence envelope `φ(r) = 1` for `r ≤ 1` and `0` for `r > 1`. -/
noncomputable def oneDepPhi (r : ℝ) : ℝ :=
  if r ≤ 1 then 1 else 0

theorem oneDepPhi_def : oneDepPhi = fun r : ℝ ↦ if r ≤ 1 then 1 else 0 :=
  (rfl)

@[simp]
theorem oneDepPhi_apply (r : ℝ) : oneDepPhi r = if r ≤ 1 then 1 else 0 :=
  (rfl)

/-- `oneDepPhi` equals `1` at `r = 0`. -/
theorem oneDepPhi_zero : oneDepPhi 0 = 1 := by
  simp

/-- `oneDepPhi` is antitone on `[0, ∞)`. -/
theorem antitoneOn_oneDepPhi : AntitoneOn oneDepPhi (Set.Ici 0) :=
  fun a _ b _ hab ↦ by
    simp only [oneDepPhi_apply]
    split_ifs <;> linarith

private lemma condExp_eq_integral_of_indep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) {f : Ω → ℝ}
    (hf : StronglyMeasurable[m₁] f) (hindep : Indep m₁ m₂ P) :
    P[f | m₂] =ᵐ[P] fun _ ↦ ∫ ω, f ω ∂P := by
  have hsf : SigmaFinite (P.trim hm₂) := (isFiniteMeasure_trim hm₂).toSigmaFinite
  exact @condExp_indep_eq Ω ℝ _ _ _ m₁ m₂ mΩ P f hm₁ hm₂ hsf hf hindep

/-- `movingAvgLatticeField` satisfies `IsWeakDep` on `latticeMeasure d` for every `1 ≤ p ≤ ⊤` with
marginal constant `1 + d / 2` and `1`-dependent profile `oneDepPhi`. -/
theorem movingAvgLatticeField_isWeakDep {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsWeakDep (movingAvgLatticeField (d := d)) (latticeMeasure d) p
      (1 + (d : ℝ) / 2) oneDepPhi := by
  let P := latticeMeasure d
  let X := movingAvgLatticeField (d := d)
  let M : ℝ := 1 + (d : ℝ) / 2
  refine ⟨measurable_movingAvgLatticeField, fun t ↦ memLp_movingAvgLatticeField t p,
    antitoneOn_oneDepPhi, oneDepPhi_zero, fun t r _ ↦ ?_⟩
  have hle_orth : orthantComplSigma X t r ≤ MeasurableSpace.pi :=
    orthantComplSigma_le (mΩ := MeasurableSpace.pi) measurable_movingAvgLatticeField t r
  by_cases hr1 : r ≤ 1
  · rw [oneDepPhi_apply, ite_eq_left_iff.mpr fun h ↦ absurd hr1 h, mul_one]
    have hcontr := lpNorm_condExp_sub_integral_le (P := P) hle_orth hp
      (memLp_movingAvgLatticeField t p)
    dsimp only [X, P] at hcontr ⊢
    simp only [integral_movingAvgLatticeField, sub_zero] at hcontr ⊢
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hM_nn : 0 ≤ M := by positivity
    calc lpNorm ((latticeMeasure d)[movingAvgLatticeField t |
          orthantComplSigma movingAvgLatticeField t r]) p (latticeMeasure d)
        ≤ lpNorm (movingAvgLatticeField t) p (latticeMeasure d) := hcontr
      _ ≤ lpNorm (fun _ ↦ M) p (latticeMeasure d) :=
          lpNorm_mono_real (memLp_const M) fun ω ↦ by
            rw [Real.norm_eq_abs]
            exact abs_movingAvgLatticeField_le t ω
      _ = M := by
          rw [lpNorm_const hp0 (IsProbabilityMeasure.ne_zero (latticeMeasure d)) M,
            Real.norm_of_nonneg hM_nn, probReal_univ, Real.one_rpow, mul_one]
  · rw [oneDepPhi_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr1, mul_zero]
    have hr_gt1 : 1 < r := lt_of_not_ge hr1
    let St : Set (Fin d → ℤ) := {v | ∀ k : Fin d, (t k : ℝ) - (v k : ℝ) ≤ 1}
    let Tt : Set (Fin d → ℤ) := {v | ∃ k : Fin d, r ≤ (t k : ℝ) - (v k : ℝ)}
    have hdisj : Disjoint St Tt :=
      Set.disjoint_left.mpr fun v hvS ⟨k, hvk⟩ ↦ by linarith [hvS k]
    have hle_St : fieldSigma (latticeInnov (d := d)) St ≤ MeasurableSpace.pi :=
      fieldSigma_le (mΩ := MeasurableSpace.pi) fun v _ ↦ measurable_latticeInnov v
    have ht_mem : t ∈ St := fun k ↦ by simp
    have hstep_St : ∀ j : Fin d, t - Pi.single j 1 ∈ St := fun j k ↦ by
      have hjk : (((Pi.single j 1 : Fin d → ℤ) k : ℤ) : ℝ) ≤ 1 := by
        by_cases hkj : k = j <;> simp [hkj]
      simp only [Pi.sub_apply, Int.cast_sub]
      linarith
    have hsm_Xt : StronglyMeasurable[fieldSigma (latticeInnov (d := d)) St] (X t) :=
      (measurable_movingAvgLatticeField_fieldSigma ht_mem hstep_St).stronglyMeasurable
    have horth_le_Tt : orthantComplSigma X t r ≤ fieldSigma (latticeInnov (d := d)) Tt := by
      rw [orthantComplSigma_def, fieldSigma_def]
      refine iSup₂_le fun u ⟨k, huk⟩ ↦ ?_
      have hu_mem : u ∈ Tt := ⟨k, huk⟩
      have hu_step : ∀ j : Fin d, u - Pi.single j 1 ∈ Tt := fun j ↦ by
        refine ⟨k, ?_⟩
        have hjk : (0 : ℝ) ≤ (((Pi.single j 1 : Fin d → ℤ) k : ℤ) : ℝ) := by
          by_cases hkj : k = j <;> simp [hkj]
        simp only [Pi.sub_apply, Int.cast_sub]
        linarith
      exact (measurable_movingAvgLatticeField_fieldSigma hu_mem hu_step).comap_le
    have hindep : Indep (fieldSigma (latticeInnov (d := d)) St) (orthantComplSigma X t r) P :=
      indep_of_indep_of_le_right (indep_fieldSigma_latticeInnov hdisj) horth_le_Tt
    have hce_ae : P[X t | orthantComplSigma X t r] =ᵐ[P] fun _ ↦ ∫ ω', X t ω' ∂P :=
      condExp_eq_integral_of_indep hle_St hle_orth hsm_Xt hindep
    have hsub_ae :
        (fun ω ↦ P[X t | orthantComplSigma X t r] ω - ∫ ω', X t ω' ∂P) =ᵐ[P] fun _ ↦ 0 := by
      filter_upwards [hce_ae] with ω hω
      rw [hω, sub_self]
    rw [lpNorm_congr_ae hsub_ae, lpNorm_fun_zero]

/-- Polynomial decay envelope `oneDepPhi r ≤ 1 * r ^ (-α)` (`r ≥ 1`) paired with `IsWeakDep` for
`movingAvgLatticeField`. -/
theorem movingAvgLatticeField_isWeakDep_poly {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ) :
    IsWeakDep (movingAvgLatticeField (d := d)) (latticeMeasure d) p
      (1 + (d : ℝ) / 2) oneDepPhi ∧
      ∀ r : ℝ, 1 ≤ r → oneDepPhi r ≤ 1 * r ^ (-α) := by
  refine ⟨movingAvgLatticeField_isWeakDep hp, fun r hr ↦ ?_⟩
  rcases hr.eq_or_lt with rfl | hr_gt1
  · simp
  · rw [oneDepPhi_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr_gt1)]
    have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
    positivity

/-- Stretched-exponential decay envelope
`oneDepPhi r ≤ Real.exp γ * Real.exp (-γ * r ^ η)` (`r ≥ 1`, `c = Real.exp γ ≥ 1`) paired with
`IsWeakDep` for `movingAvgLatticeField`. -/
theorem movingAvgLatticeField_isWeakDep_stretchedExp {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {γ : ℝ} (hγ : 0 ≤ γ) (η : ℝ) :
    IsWeakDep (movingAvgLatticeField (d := d)) (latticeMeasure d) p
      (1 + (d : ℝ) / 2) oneDepPhi ∧
      1 ≤ Real.exp γ ∧
      ∀ r : ℝ, 1 ≤ r → oneDepPhi r ≤ Real.exp γ * Real.exp (-γ * r ^ η) := by
  refine ⟨movingAvgLatticeField_isWeakDep hp, Real.one_le_exp hγ, fun r hr ↦ ?_⟩
  rcases hr.eq_or_lt with rfl | hr_gt1
  · rw [oneDepPhi_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Real.one_rpow, mul_one,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · rw [oneDepPhi_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr_gt1)]
    positivity

/-- Simultaneous intended-domain instantiation on `movingAvgLatticeField` over `latticeMeasure d`:
strictly positive nearest-neighbor covariance, strictly positive normalized cube $L^p$ norm, both
main hyperrectangle moment and sub-Gaussian bounds, and all six polynomial and
stretched-exponential hypercube rate corollaries hold jointly on the same random field. -/
theorem movingAvgLatticeField_joint_instantiation {d : ℕ} [NeZero d] {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : (2 : ℝ) ≤ p) {α : ℝ} (hα : 0 < α) (hne : α ≠ (d : ℝ) / 2)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    let P := latticeMeasure d
    let X := movingAvgLatticeField (d := d)
    let Dn := rectOne (fun _ : Fin d ↦ n)
    let N := Dn.card
    let M : ℝ := 1 + (d : ℝ) / 2
    cov[X 0, X (Pi.single 0 1); P] = 1 / 2 ∧
    0 < lpNorm (fun ω ↦ (N : ℝ)⁻¹ * centeredSum Dn X P ω) (ENNReal.ofReal p) P ∧
    lpNorm (centeredSum Dn X P) (ENNReal.ofReal p) P ≤
      4 * Real.sqrt p * psiFunc M oneDepPhi (fun _ ↦ 0) (fun _ : Fin d ↦ n) ∧
    (IsSubgaussian (centeredSum Dn X P) P ∧
      subgaussianNorm (centeredSum Dn X P) P ≤
        10 * psiFunc M oneDepPhi (fun _ ↦ 0) (fun _ : Fin d ↦ n)) ∧
    lpNorm (fun ω ↦ (N : ℝ)⁻¹ * centeredSum Dn X P ω) (ENNReal.ofReal p) P ≤
      1 * polyConst d α * Real.sqrt p * M * (N : ℝ) ^ (-min (1 / 2 : ℝ) (α / (d : ℝ))) ∧
    (IsSubgaussian (fun ω ↦ (N : ℝ)⁻¹ * centeredSum Dn X P ω) P ∧
      subgaussianNorm (fun ω ↦ (N : ℝ)⁻¹ * centeredSum Dn X P ω) P ≤
        2.5 * 1 * polyConst d α * M * (N : ℝ) ^ (-min (1 / 2 : ℝ) (α / (d : ℝ)))) ∧
    lpNorm (fun ω ↦ (N : ℝ)⁻¹ * centeredSum Dn X P ω) (ENNReal.ofReal p) P ≤
      1 * critPolyConst d * Real.sqrt p * M * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        (Real.logb 2 (N : ℝ)) ^ ((d : ℝ) / 2 + 1) ∧
    (IsSubgaussian (fun ω ↦ (N : ℝ)⁻¹ * centeredSum Dn X P ω) P ∧
      subgaussianNorm (fun ω ↦ (N : ℝ)⁻¹ * centeredSum Dn X P ω) P ≤
        2.5 * 1 * critPolyConst d * M * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.logb 2 (N : ℝ)) ^ ((d : ℝ) / 2 + 1)) ∧
    lpNorm (fun ω ↦ ((n ^ d : ℕ) : ℝ)⁻¹ * centeredSum Dn X P ω) (ENNReal.ofReal p) P ≤
      Real.exp γ * M * stretchedExpConst d γ η * Real.sqrt p *
        ((n ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    (IsSubgaussian (fun ω ↦ ((n ^ d : ℕ) : ℝ)⁻¹ * centeredSum Dn X P ω) P ∧
      subgaussianNorm (fun ω ↦ ((n ^ d : ℕ) : ℝ)⁻¹ * centeredSum Dn X P ω) P ≤
        Real.exp γ * M * stretchedExpConst d γ η * ((n ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  intro P X Dn N M
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨hWD_p, hφ_α⟩ := movingAvgLatticeField_isWeakDep_poly (d := d) hp1 α
  obtain ⟨hWD_top, _⟩ := movingAvgLatticeField_isWeakDep_poly (d := d) (p := ⊤) le_top α
  obtain ⟨_, hφ_crit⟩ := movingAvgLatticeField_isWeakDep_poly (d := d) hp1 ((d : ℝ) / 2)
  obtain ⟨_, hc_exp, hφ_exp⟩ := movingAvgLatticeField_isWeakDep_stretchedExp (d := d) hp1 hγ.le η
  have hcov : cov[X 0, X (Pi.single 0 1); P] = 1 / 2 := by
    simpa only [X, P, zero_add] using movingAvgLatticeField_cov_unitStep (d := d) 0 0
  have hpos : 0 < lpNorm (fun ω ↦ (N : ℝ)⁻¹ * centeredSum Dn X P ω) (ENNReal.ofReal p) P := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      dsimp only [N, Dn]
      rw [card_rectOne]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
      positivity
    have hsmul : (fun ω ↦ (N : ℝ)⁻¹ * centeredSum Dn X P ω) = (N : ℝ)⁻¹ • centeredSum Dn X P :=
      rfl
    rw [hsmul, lpNorm_const_smul, Real.nnNorm_of_nonneg (inv_nonneg.mpr hN_pos.le),
      NNReal.coe_mk]
    exact mul_pos (inv_pos.mpr hN_pos)
      ( zero_lt_one.trans_le
        (movingAvgLatticeField_centeredSum_lpNorm_pos (by omega : 1 ≤ n) hp) )
  have hδ_sum : ∑ k ∈ Finset.Icc 1 (rectMaxLog (fun _ : Fin d ↦ n)),
      ((0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / (4 * (d : ℝ) ^ 2) := by
    simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero]
    positivity
  refine ⟨hcov, hpos,
    thm_mres_rect2_new_lp rfl monotone_const hδ_sum hp hWD_p,
    thm_mres_rect2_new_subg rfl monotone_const hδ_sum hWD_top,
    cor_specific_rates_poly_lp_ne hn hα hne le_rfl hp hWD_p hφ_α,
    cor_specific_rates_poly_subg_ne hn hα hne le_rfl hWD_top hφ_α,
    cor_specific_rates_poly_lp_eq hn le_rfl hp hWD_p hφ_crit,
    cor_specific_rates_poly_subg_eq hn le_rfl hWD_top hφ_crit,
    cor_specific_rates_stretched_exp_lp hn hγ hη hc_exp hp hWD_p hφ_exp,
    cor_specific_rates_stretched_exp_subg hn hγ hη hc_exp hWD_top hφ_exp⟩

end WeakDepAndInstantiation

end Papers.arxiv_2306_16403
