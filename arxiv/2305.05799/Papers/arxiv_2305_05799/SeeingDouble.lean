module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Flynn, Vassilios A. Tsachouridis,
   Andreas Amann, "Seeing double with a multifunctional reservoir computer", arXiv:2305.05799,
   https://arxiv.org/abs/2305.05799. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.EchoState
public import PaperLib.Dynamics.Flow.MinimalSet
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2305_05799.OrbitGeometry
public import Papers.arxiv_2305_05799.RidgeAndRC

/-!
# Seeing Double Experiment, Multifunctionality, Basin Separation, and Dynamical Obstructions

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the seeing double benchmark experiment, attractor reconstruction and multifunctionality criteria,
open-loop separation necessity, global echo-state obstructions, hidden vs. self-excited attractor
dichotomies, and minimal periodic orbit properties from Flynn, Tsachouridis, and Amann,
*Seeing double with a multifunctional reservoir computer* (`arXiv:2305.05799`):

1. **Table II parameters and seeing double setup**: benchmark parameters (`rcNeurons`, ...,
   `rcEvalWindow`), driving inputs (`seeingDoubleInputA`, `seeingDoubleInputB`,
   `seeingDoubleInputBSameDir`), open-loop trajectories (`seeingDoubleOpenLoopA`,
   `seeingDoubleOpenLoopB`, `seeingDoubleOpenLoopBSameDir`), two-attractor ridge regression
   readouts (`seeingDoubleReadoutTwo`, `seeingDoubleReadoutSameDir`), and closed-loop projected
   flows (`closedLoopFlowPrediction`, `seeingDoubleProjectedFlow`).
2. **Attractor reconstruction and multifunctionality**: `IsAttractorReconstruction`,
   `IsMultifunctionalRC` (Definition 1, with pairwise disjointness of coexisting attractors),
   `IsSeeingDoubleSolution` (with disjoint coexisting attractors and opposite projected angular
   momenta), exact zero-tolerance equality (`proj_eq_of_zero`), quantitative roundness control for
   $\varepsilon < 5 / 8$, and forced projected separation when $5 < |x_{\mathrm{cen}}|$ and
   $\varepsilon < |x_{\mathrm{cen}}| - 5$.
3. **Open-loop separation necessity**: disjointness of basins of attraction for disjoint compact
   and closed targets (`disjoint_basinOfAttraction_of_isCompact_isClosed`), necessity of open-loop
   state separation even at input-overlap collisions ($|x_{\mathrm{cen}}| \le 5$), and
   impossibility of seeing-double reconstruction when open-loop states coincide.
4. **Global-ESP obstructions, hidden/self-excited attractors, periodic orbits, and linear
   contraction witness**: stationary origin characterization of `closedLoopFlow`, compact invariant
   subset restrictions, ambient `HasGlobalESP` obstructions, hidden vs. self-excited attractor
   criteria, minimal periodic orbits (`Flow.IsMinimalSet`) in `unitCube N`, and linear contraction
   witness ($\mathbf{M} = 0$). Concrete bistable and seeing-double limit-cycle witnesses live in
   `Witnesses.lean` and `SeeingDoubleWitness.lean`.

## Source correspondence (`MAIN_rev2_2.tex`)

* Appendix A, Table II, Sec. IV.A.1 (lines 367, 933–936): `rcNeurons`
  through `rcEvalWindow`.
* Sec. III.A, Eq. (15), Eqs. (13)–(14), Sec. IV.A.3 (lines 261–312, 436):
  `seeingDoubleInputA/B/BSameDir`, `seeingDoubleOpenLoopA/B/BSameDir`, `seeingDoubleSampleTimes`,
  `seeingDoubleReadoutTwo/SameDir`, `closedLoopFlowPrediction`, `seeingDoubleProjectedFlow`.
* Definition 1, Sec. IV.A.1 (lines 245, 367–401):
  `IsAttractorReconstruction`, `IsMultifunctionalRC`, `IsSeeingDoubleSolution`,
  `isSeeingDoubleSolution_of_isMultifunctionalRC`, `IsSeeingDoubleSolution.to_isMultifunctionalRC`.
* Sec. VI, Sec. III.B (lines 323–348, 879):
  `disjoint_basinOfAttraction_of_isCompact_isClosed`,
  `seeingDoubleOpenLoop_ne_of_disjoint_attractingSets`, `IsSeeingDoubleSolution.openLoop_ne`,
  `exists_time_seeingDoubleInputA_eq_seeingDoubleInputB`,
  `not_seeingDoubleSolution_of_openLoop_eq`, `IsMultifunctionalRC.openLoop_ne_of_ne`,
  `not_isMultifunctionalRC_of_openLoop_eq`.
* Sec. IV.D, Eq. (10) (lines 226, 534–556):
  `not_hasGlobalESP_restrict_closedLoopFlow_of_no_stationary`,
  `isHiddenAttractor_restrict_closedLoopFlow_of_no_stationary`,
  `not_hasGlobalESP_closedLoopFlow_of_isAttractingSet_zero_notMem`,
  `not_hasGlobalESP_closedLoopFlow_of_disjoint_attractingSets`,
  `IsSeeingDoubleSolution.not_hasGlobalESP`,
  `isSelfExcitedAttractor_closedLoopFlow_of_zero_mem_closure_basin`,
  `isHiddenAttractor_closedLoopFlow_of_field_ne_zero`,
  `hasGlobalESP_closedLoopFlow_zero_matrix`,
  `closedLoopFlow_mem_unitCube_of_pos_period`, `isMinimalSet_orbit_closedLoopFlow_of_pos_period`,
  `witness_linear_contraction_reconstruction`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_05799

open Filter Finset Function Set Topology
open scoped ContDiff ENNReal Matrix NNReal

/-! ### 1. Table II Parameters and Seeing Double Experiment Setup -/

section ExperimentParameters

/-- Number of reservoir neurons in the benchmark setup. -/
def rcNeurons : ℕ := 1000
/-- Reservoir adjacency matrix sparsity parameter. -/
def rcSparsity : ℝ := 0.04
/-- Lower endpoint of the benchmark spectral radius scan interval. -/
def rcSpectralRadiusMin : ℝ := 0.1
/-- Upper endpoint of the benchmark spectral radius scan interval. -/
def rcSpectralRadiusMax : ℝ := 2.5
/-- Input scaling strength parameter. -/
def rcInputStrength : ℝ := 0.2
/-- Reservoir decay-rate parameter. -/
def rcDecayRate : ℝ := 5
/-- Ridge regression regularization parameter. -/
def rcRegParam : ℝ := (1e-2 : ℝ)
/-- Listening-stage end time. -/
def rcListenTime : ℝ := 200
/-- Training-stage end time. -/
def rcTrainTime : ℝ := 400
/-- Prediction horizon end time. -/
def rcPredictTime : ℝ := 600
/-- Evaluation window length subtracted from the prediction horizon. -/
def rcEvalWindow : ℝ := 40

lemma rcNeurons_def : rcNeurons = 1000 := by rfl
lemma rcSparsity_def : rcSparsity = 0.04 := by rfl
lemma rcSpectralRadiusMin_def : rcSpectralRadiusMin = 0.1 := by rfl
lemma rcSpectralRadiusMax_def : rcSpectralRadiusMax = 2.5 := by rfl
lemma rcInputStrength_def : rcInputStrength = 0.2 := by rfl
lemma rcDecayRate_def : rcDecayRate = 5 := by rfl
lemma rcRegParam_def : rcRegParam = (1e-2 : ℝ) := by rfl
lemma rcListenTime_def : rcListenTime = 200 := by rfl
lemma rcTrainTime_def : rcTrainTime = 400 := by rfl
lemma rcPredictTime_def : rcPredictTime = 600 := by rfl
lemma rcEvalWindow_def : rcEvalWindow = 40 := by rfl

theorem rcNeurons_pos : 0 < rcNeurons := by norm_num [rcNeurons]
theorem rcSparsity_pos : 0 < rcSparsity := by norm_num [rcSparsity]
theorem rcSparsity_lt_one : rcSparsity < 1 := by norm_num [rcSparsity]
theorem rcSpectralRadiusMin_pos : 0 < rcSpectralRadiusMin := by norm_num [rcSpectralRadiusMin]
theorem rcSpectralRadiusMin_lt_max : rcSpectralRadiusMin < rcSpectralRadiusMax := by
  norm_num [rcSpectralRadiusMin, rcSpectralRadiusMax]
theorem rcInputStrength_pos : 0 < rcInputStrength := by norm_num [rcInputStrength]
theorem rcDecayRate_pos : 0 < rcDecayRate := by norm_num [rcDecayRate]
theorem rcRegParam_pos : 0 < rcRegParam := by norm_num [rcRegParam]
theorem rcListenTime_pos : 0 < rcListenTime := by norm_num [rcListenTime]
theorem rcListenTime_lt_rcTrainTime : rcListenTime < rcTrainTime := by
  norm_num [rcListenTime, rcTrainTime]
theorem rcTrainTime_lt_rcPredictTime : rcTrainTime < rcPredictTime := by
  norm_num [rcTrainTime, rcPredictTime]
theorem rcEvalWindow_pos : 0 < rcEvalWindow := by norm_num [rcEvalWindow]
theorem rcEvalWindow_lt_rcPredictTime : rcEvalWindow < rcPredictTime := by
  norm_num [rcEvalWindow, rcPredictTime]

end ExperimentParameters

section SeeingDoubleSetup

/-- Counterclockwise seeing-double driving trajectory on `orbitCA xcen`. -/
noncomputable def seeingDoubleInputA (xcen t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  seeingDoubleInput 5 5 xcen 0 t
/-- Clockwise seeing-double driving trajectory on `orbitCB xcen`. -/
noncomputable def seeingDoubleInputB (xcen t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  seeingDoubleInput (-5) 5 (-xcen) 0 t
/-- Same-direction comparison driving trajectory on `orbitCBSameDir xcen`. -/
noncomputable def seeingDoubleInputBSameDir (xcen t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  seeingDoubleInput 5 5 (-xcen) 0 t

lemma seeingDoubleInputA_def (xcen t : ℝ) :
    seeingDoubleInputA xcen t = seeingDoubleInput 5 5 xcen 0 t := by rfl
lemma seeingDoubleInputB_def (xcen t : ℝ) :
    seeingDoubleInputB xcen t = seeingDoubleInput (-5) 5 (-xcen) 0 t := by rfl
lemma seeingDoubleInputBSameDir_def (xcen t : ℝ) :
    seeingDoubleInputBSameDir xcen t = seeingDoubleInput 5 5 (-xcen) 0 t := by rfl
@[simp] lemma seeingDoubleInputA_zero (xcen t : ℝ) :
    seeingDoubleInputA xcen t 0 = 5 * Real.cos t + xcen := by simp [seeingDoubleInputA]
@[simp] lemma seeingDoubleInputA_one (xcen t : ℝ) :
    seeingDoubleInputA xcen t 1 = 5 * Real.sin t := by simp [seeingDoubleInputA]
@[simp] lemma seeingDoubleInputB_zero (xcen t : ℝ) :
    seeingDoubleInputB xcen t 0 = -5 * Real.cos t - xcen := by
  simp [seeingDoubleInputB, sub_eq_add_neg]
@[simp] lemma seeingDoubleInputB_one (xcen t : ℝ) :
    seeingDoubleInputB xcen t 1 = 5 * Real.sin t := by simp [seeingDoubleInputB]
@[simp] lemma seeingDoubleInputBSameDir_zero (xcen t : ℝ) :
    seeingDoubleInputBSameDir xcen t 0 = 5 * Real.cos t - xcen := by
  simp [seeingDoubleInputBSameDir, sub_eq_add_neg]
@[simp] lemma seeingDoubleInputBSameDir_one (xcen t : ℝ) :
    seeingDoubleInputBSameDir xcen t 1 = 5 * Real.sin t := by simp [seeingDoubleInputBSameDir]
theorem continuous_seeingDoubleInputA (xcen : ℝ) : Continuous (seeingDoubleInputA xcen) :=
  continuous_seeingDoubleInput 5 5 xcen 0
theorem continuous_seeingDoubleInputB (xcen : ℝ) : Continuous (seeingDoubleInputB xcen) :=
  continuous_seeingDoubleInput (-5) 5 (-xcen) 0
theorem continuous_seeingDoubleInputBSameDir (xcen : ℝ) :
    Continuous (seeingDoubleInputBSameDir xcen) := continuous_seeingDoubleInput 5 5 (-xcen) 0
theorem seeingDoubleInputA_mem_orbitCA (xcen t : ℝ) :
    seeingDoubleInputA xcen t ∈ orbitCA xcen := seeingDoubleInput_mem_orbitCA xcen t
theorem seeingDoubleInputB_mem_orbitCB (xcen t : ℝ) :
    seeingDoubleInputB xcen t ∈ orbitCB xcen := seeingDoubleInput_mem_orbitCB xcen t
theorem seeingDoubleInputBSameDir_mem_orbitCBSameDir (xcen t : ℝ) :
    seeingDoubleInputBSameDir xcen t ∈ orbitCBSameDir xcen :=
  seeingDoubleInput_mem_orbitCBSameDir xcen t
theorem periodic_seeingDoubleInputA (xcen : ℝ) :
    Function.Periodic (seeingDoubleInputA xcen) (2 * Real.pi) :=
  periodic_seeingDoubleInput 5 5 xcen 0
theorem periodic_seeingDoubleInputB (xcen : ℝ) :
    Function.Periodic (seeingDoubleInputB xcen) (2 * Real.pi) :=
  periodic_seeingDoubleInput (-5) 5 (-xcen) 0
theorem periodic_seeingDoubleInputBSameDir (xcen : ℝ) :
    Function.Periodic (seeingDoubleInputBSameDir xcen) (2 * Real.pi) :=
  periodic_seeingDoubleInput 5 5 (-xcen) 0
theorem seeingDoubleInputA_add_pi_zero (t : ℝ) :
    seeingDoubleInputA 0 (t + Real.pi) = -seeingDoubleInputA 0 t :=
  seeingDoubleInput_add_pi_zero 5 5 t
theorem seeingDoubleInputB_add_pi_zero (t : ℝ) :
    seeingDoubleInputB 0 (t + Real.pi) = -seeingDoubleInputB 0 t := by
  simpa [seeingDoubleInputB] using seeingDoubleInput_add_pi_zero (-5) 5 t
@[simp] theorem seeingDoubleInputBSameDir_zero_center (t : ℝ) :
    seeingDoubleInputBSameDir 0 t = seeingDoubleInputA 0 t := by
  simp [seeingDoubleInputBSameDir, seeingDoubleInputA]

section OpenLoopTrajectories
variable {N : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin 2) ℝ)

/-- Open-loop reservoir trajectory driven by `seeingDoubleInputA xcen` from `0`. -/
noncomputable def seeingDoubleOpenLoopA (xcen t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  openLoopTrajectory γ σ M Win (seeingDoubleInputA xcen) t
/-- Open-loop reservoir trajectory driven by `seeingDoubleInputB xcen` from `0`. -/
noncomputable def seeingDoubleOpenLoopB (xcen t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  openLoopTrajectory γ σ M Win (seeingDoubleInputB xcen) t
/-- Open-loop reservoir trajectory driven by `seeingDoubleInputBSameDir xcen` from `0`. -/
noncomputable def seeingDoubleOpenLoopBSameDir (xcen t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  openLoopTrajectory γ σ M Win (seeingDoubleInputBSameDir xcen) t

lemma seeingDoubleOpenLoopA_def (xcen t : ℝ) : seeingDoubleOpenLoopA γ σ M Win xcen t =
    openLoopTrajectory γ σ M Win (seeingDoubleInputA xcen) t := by rfl
lemma seeingDoubleOpenLoopB_def (xcen t : ℝ) : seeingDoubleOpenLoopB γ σ M Win xcen t =
    openLoopTrajectory γ σ M Win (seeingDoubleInputB xcen) t := by rfl
lemma seeingDoubleOpenLoopBSameDir_def (xcen t : ℝ) :
    seeingDoubleOpenLoopBSameDir γ σ M Win xcen t =
      openLoopTrajectory γ σ M Win (seeingDoubleInputBSameDir xcen) t := by rfl
@[simp] theorem seeingDoubleOpenLoopA_zero (xcen : ℝ) :
    seeingDoubleOpenLoopA γ σ M Win xcen 0 = 0 :=
  openLoopTrajectory_zero γ σ M Win (seeingDoubleInputA xcen)
@[simp] theorem seeingDoubleOpenLoopB_zero (xcen : ℝ) :
    seeingDoubleOpenLoopB γ σ M Win xcen 0 = 0 :=
  openLoopTrajectory_zero γ σ M Win (seeingDoubleInputB xcen)
@[simp] theorem seeingDoubleOpenLoopBSameDir_zero (xcen : ℝ) :
    seeingDoubleOpenLoopBSameDir γ σ M Win xcen 0 = 0 :=
  openLoopTrajectory_zero γ σ M Win (seeingDoubleInputBSameDir xcen)

theorem hasDerivAt_seeingDoubleOpenLoopA (xcen t : ℝ) :
    HasDerivAt (seeingDoubleOpenLoopA γ σ M Win xcen) (openLoopField γ σ M Win
      (seeingDoubleInputA xcen) t (seeingDoubleOpenLoopA γ σ M Win xcen t)) t :=
  hasDerivAt_openLoopTrajectory γ σ M Win (continuous_seeingDoubleInputA xcen) t
theorem hasDerivAt_seeingDoubleOpenLoopB (xcen t : ℝ) :
    HasDerivAt (seeingDoubleOpenLoopB γ σ M Win xcen) (openLoopField γ σ M Win
      (seeingDoubleInputB xcen) t (seeingDoubleOpenLoopB γ σ M Win xcen t)) t :=
  hasDerivAt_openLoopTrajectory γ σ M Win (continuous_seeingDoubleInputB xcen) t
theorem hasDerivAt_seeingDoubleOpenLoopBSameDir (xcen t : ℝ) :
    HasDerivAt (seeingDoubleOpenLoopBSameDir γ σ M Win xcen) (openLoopField γ σ M Win
      (seeingDoubleInputBSameDir xcen) t (seeingDoubleOpenLoopBSameDir γ σ M Win xcen t)) t :=
  hasDerivAt_openLoopTrajectory γ σ M Win (continuous_seeingDoubleInputBSameDir xcen) t

theorem continuous_seeingDoubleOpenLoopA (xcen : ℝ) :
    Continuous (seeingDoubleOpenLoopA γ σ M Win xcen) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_seeingDoubleOpenLoopA γ σ M Win xcen t).continuousAt
theorem continuous_seeingDoubleOpenLoopB (xcen : ℝ) :
    Continuous (seeingDoubleOpenLoopB γ σ M Win xcen) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_seeingDoubleOpenLoopB γ σ M Win xcen t).continuousAt
theorem continuous_seeingDoubleOpenLoopBSameDir (xcen : ℝ) :
    Continuous (seeingDoubleOpenLoopBSameDir γ σ M Win xcen) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_seeingDoubleOpenLoopBSameDir γ σ M Win xcen t).continuousAt

@[simp] theorem seeingDoubleOpenLoopBSameDir_zero_center (t : ℝ) :
    seeingDoubleOpenLoopBSameDir γ σ M Win 0 t = seeingDoubleOpenLoopA γ σ M Win 0 t := by
  have heq : seeingDoubleInputBSameDir 0 = seeingDoubleInputA 0 :=
    funext seeingDoubleInputBSameDir_zero_center
  rw [seeingDoubleOpenLoopBSameDir_def, seeingDoubleOpenLoopA_def, heq]

end OpenLoopTrajectories

section OpenLoopInvariance
variable {N : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
  (Win : Matrix (Fin N) (Fin 2) ℝ) (xcen : ℝ) {t : ℝ} (ht : 0 ≤ t)
include hγ ht

theorem seeingDoubleOpenLoopA_mem_openUnitCube :
    seeingDoubleOpenLoopA γ σ M Win xcen t ∈ openUnitCube N :=
  openLoopTrajectory_mem_openUnitCube hγ σ M Win (continuous_seeingDoubleInputA xcen) ht
theorem seeingDoubleOpenLoopB_mem_openUnitCube :
    seeingDoubleOpenLoopB γ σ M Win xcen t ∈ openUnitCube N :=
  openLoopTrajectory_mem_openUnitCube hγ σ M Win (continuous_seeingDoubleInputB xcen) ht
theorem seeingDoubleOpenLoopBSameDir_mem_openUnitCube :
    seeingDoubleOpenLoopBSameDir γ σ M Win xcen t ∈ openUnitCube N :=
  openLoopTrajectory_mem_openUnitCube hγ σ M Win (continuous_seeingDoubleInputBSameDir xcen) ht
theorem seeingDoubleOpenLoopA_mem_unitCube : seeingDoubleOpenLoopA γ σ M Win xcen t ∈ unitCube N :=
  openUnitCube_subset_unitCube (seeingDoubleOpenLoopA_mem_openUnitCube hγ σ M Win xcen ht)
theorem seeingDoubleOpenLoopB_mem_unitCube : seeingDoubleOpenLoopB γ σ M Win xcen t ∈ unitCube N :=
  openUnitCube_subset_unitCube (seeingDoubleOpenLoopB_mem_openUnitCube hγ σ M Win xcen ht)
theorem seeingDoubleOpenLoopBSameDir_mem_unitCube :
    seeingDoubleOpenLoopBSameDir γ σ M Win xcen t ∈ unitCube N :=
  openUnitCube_subset_unitCube
    (seeingDoubleOpenLoopBSameDir_mem_openUnitCube hγ σ M Win xcen ht)

end OpenLoopInvariance

/-- Discrete-time sampling schedule `k ↦ t₀ + k * τ` starting at `t₀` with step `τ`. -/
def seeingDoubleSampleTimes (t₀ τ : ℝ) (k : ℕ) : ℝ := t₀ + (k : ℝ) * τ
lemma seeingDoubleSampleTimes_def (t₀ τ : ℝ) (k : ℕ) :
    seeingDoubleSampleTimes t₀ τ k = t₀ + (k : ℝ) * τ := by rfl
@[simp] lemma seeingDoubleSampleTimes_zero (t₀ τ : ℝ) :
    seeingDoubleSampleTimes t₀ τ 0 = t₀ := by simp [seeingDoubleSampleTimes]
lemma seeingDoubleSampleTimes_succ (t₀ τ : ℝ) (k : ℕ) :
    seeingDoubleSampleTimes t₀ τ (k + 1) = seeingDoubleSampleTimes t₀ τ k + τ := by
  simp only [seeingDoubleSampleTimes, Nat.cast_add, Nat.cast_one]; ring
lemma seeingDoubleSampleTimes_nonneg {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (hτ : 0 ≤ τ) (k : ℕ) :
    0 ≤ seeingDoubleSampleTimes t₀ τ k :=
  add_nonneg ht₀ (mul_nonneg (Nat.cast_nonneg k) hτ)

section Readouts
variable {N : ℕ} (K1 K2 : ℕ)

/-- Two-attractor ridge regression readout matrix trained on `seeingDoubleOpenLoopA` and
`seeingDoubleOpenLoopB` sampled along `seeingDoubleSampleTimes t₀ τ`. -/
noncomputable def seeingDoubleReadoutTwo (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin 2) ℝ) (xcen t₀ τ β : ℝ) : Matrix (Fin 2) (Fin N ⊕ Fin N) ℝ :=
  rcRidgeSolution
    (Fin.append (fun k : Fin K1 ↦
      qFeature (seeingDoubleOpenLoopA γ σ M Win xcen (seeingDoubleSampleTimes t₀ τ k)))
      (fun k : Fin K2 ↦
        qFeature (seeingDoubleOpenLoopB γ σ M Win xcen (seeingDoubleSampleTimes t₀ τ k))))
    (Fin.append (fun k : Fin K1 ↦ seeingDoubleInputA xcen (seeingDoubleSampleTimes t₀ τ k))
      (fun k : Fin K2 ↦ seeingDoubleInputB xcen (seeingDoubleSampleTimes t₀ τ k))) β

lemma seeingDoubleReadoutTwo_def (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin 2) ℝ) (xcen t₀ τ β : ℝ) :
    seeingDoubleReadoutTwo K1 K2 γ σ M Win xcen t₀ τ β = rcRidgeSolution
      (Fin.append (fun k : Fin K1 ↦
        qFeature (seeingDoubleOpenLoopA γ σ M Win xcen (seeingDoubleSampleTimes t₀ τ k)))
        (fun k : Fin K2 ↦
          qFeature (seeingDoubleOpenLoopB γ σ M Win xcen (seeingDoubleSampleTimes t₀ τ k))))
      (Fin.append (fun k : Fin K1 ↦ seeingDoubleInputA xcen (seeingDoubleSampleTimes t₀ τ k))
        (fun k : Fin K2 ↦ seeingDoubleInputB xcen (seeingDoubleSampleTimes t₀ τ k))) β := by rfl

theorem isMinOn_seeingDoubleReadoutTwo_univ_iff {c : ℝ} (hc : 0 < c) (hK : 0 < K1 + K2)
    (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin 2) ℝ)
    (xcen t₀ τ : ℝ) {β : ℝ} (hβ : 0 < β) (W : Matrix (Fin 2) (Fin N ⊕ Fin N) ℝ) :
    IsMinOn (rcRidgeObjTwo c
      (fun k : Fin K1 ↦
        qFeature (seeingDoubleOpenLoopA γ σ M Win xcen (seeingDoubleSampleTimes t₀ τ k)))
      (fun k : Fin K1 ↦ seeingDoubleInputA xcen (seeingDoubleSampleTimes t₀ τ k))
      (fun k : Fin K2 ↦
        qFeature (seeingDoubleOpenLoopB γ σ M Win xcen (seeingDoubleSampleTimes t₀ τ k)))
      (fun k : Fin K2 ↦ seeingDoubleInputB xcen (seeingDoubleSampleTimes t₀ τ k)) β)
      Set.univ W ↔ W = seeingDoubleReadoutTwo K1 K2 γ σ M Win xcen t₀ τ β :=
  isMinOn_rcRidgeObjTwo_univ_iff hc hK _ _ _ _ hβ W

/-- Two-attractor ridge regression readout matrix trained on `seeingDoubleOpenLoopA` and
`seeingDoubleOpenLoopBSameDir`. -/
noncomputable def seeingDoubleReadoutSameDir (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin 2) ℝ) (xcen t₀ τ β : ℝ) : Matrix (Fin 2) (Fin N ⊕ Fin N) ℝ :=
  rcRidgeSolution
    (Fin.append (fun k : Fin K1 ↦
      qFeature (seeingDoubleOpenLoopA γ σ M Win xcen (seeingDoubleSampleTimes t₀ τ k)))
      (fun k : Fin K2 ↦ qFeature
        (seeingDoubleOpenLoopBSameDir γ σ M Win xcen (seeingDoubleSampleTimes t₀ τ k))))
    (Fin.append (fun k : Fin K1 ↦ seeingDoubleInputA xcen (seeingDoubleSampleTimes t₀ τ k))
      (fun k : Fin K2 ↦ seeingDoubleInputBSameDir xcen (seeingDoubleSampleTimes t₀ τ k))) β

lemma seeingDoubleReadoutSameDir_def (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin 2) ℝ) (xcen t₀ τ β : ℝ) :
    seeingDoubleReadoutSameDir K1 K2 γ σ M Win xcen t₀ τ β = rcRidgeSolution
      (Fin.append (fun k : Fin K1 ↦
        qFeature (seeingDoubleOpenLoopA γ σ M Win xcen (seeingDoubleSampleTimes t₀ τ k)))
        (fun k : Fin K2 ↦ qFeature
          (seeingDoubleOpenLoopBSameDir γ σ M Win xcen (seeingDoubleSampleTimes t₀ τ k))))
      (Fin.append (fun k : Fin K1 ↦ seeingDoubleInputA xcen (seeingDoubleSampleTimes t₀ τ k))
        (fun k : Fin K2 ↦ seeingDoubleInputBSameDir xcen (seeingDoubleSampleTimes t₀ τ k))) β := by
  rfl

theorem isMinOn_seeingDoubleReadoutSameDir_univ_iff {c : ℝ} (hc : 0 < c) (hK : 0 < K1 + K2)
    (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin 2) ℝ)
    (xcen t₀ τ : ℝ) {β : ℝ} (hβ : 0 < β) (W : Matrix (Fin 2) (Fin N ⊕ Fin N) ℝ) :
    IsMinOn (rcRidgeObjTwo c
      (fun k : Fin K1 ↦
        qFeature (seeingDoubleOpenLoopA γ σ M Win xcen (seeingDoubleSampleTimes t₀ τ k)))
      (fun k : Fin K1 ↦ seeingDoubleInputA xcen (seeingDoubleSampleTimes t₀ τ k))
      (fun k : Fin K2 ↦ qFeature
        (seeingDoubleOpenLoopBSameDir γ σ M Win xcen (seeingDoubleSampleTimes t₀ τ k)))
      (fun k : Fin K2 ↦ seeingDoubleInputBSameDir xcen (seeingDoubleSampleTimes t₀ τ k)) β)
      Set.univ W ↔ W = seeingDoubleReadoutSameDir K1 K2 γ σ M Win xcen t₀ τ β :=
  isMinOn_rcRidgeObjTwo_univ_iff hc hK _ _ _ _ hβ W

end Readouts

section ClosedLoopPrediction
variable {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
  (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)

/-- Closed-loop readout prediction along the global closed-loop flow `closedLoopFlow`. -/
noncomputable def closedLoopFlowPrediction (t : ℝ) (r₀ : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin D) := psiHat Wout (closedLoopFlow γ σ M Win Wout t r₀)
/-- Closed-loop projected flow for the seeing-double readout. -/
noncomputable def seeingDoubleProjectedFlow (t : ℝ) (r₀ : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin D) := closedLoopFlowPrediction γ σ M Win Wout t r₀

lemma closedLoopFlowPrediction_def (t : ℝ) (r₀ : EuclideanSpace ℝ (Fin N)) :
    closedLoopFlowPrediction γ σ M Win Wout t r₀ =
      psiHat Wout (closedLoopFlow γ σ M Win Wout t r₀) := by rfl
lemma seeingDoubleProjectedFlow_def (t : ℝ) (r₀ : EuclideanSpace ℝ (Fin N)) :
    seeingDoubleProjectedFlow γ σ M Win Wout t r₀ =
      psiHat Wout (closedLoopFlow γ σ M Win Wout t r₀) := by rfl
@[simp] lemma closedLoopFlowPrediction_zero_time (r₀ : EuclideanSpace ℝ (Fin N)) :
    closedLoopFlowPrediction γ σ M Win Wout 0 r₀ = psiHat Wout r₀ := by
  simp [closedLoopFlowPrediction]
@[simp] lemma seeingDoubleProjectedFlow_zero_time (r₀ : EuclideanSpace ℝ (Fin N)) :
    seeingDoubleProjectedFlow γ σ M Win Wout 0 r₀ = psiHat Wout r₀ :=
  closedLoopFlowPrediction_zero_time γ σ M Win Wout r₀
@[simp] theorem closedLoopFlowPrediction_zero_state (t : ℝ) :
    closedLoopFlowPrediction γ σ M Win Wout t 0 = 0 := by
  rw [closedLoopFlowPrediction_def, isStationaryPt_closedLoopFlow_zero γ σ M Win Wout t,
    psiHat_zero]
@[simp] theorem seeingDoubleProjectedFlow_zero_state (t : ℝ) :
    seeingDoubleProjectedFlow γ σ M Win Wout t 0 = 0 :=
  closedLoopFlowPrediction_zero_state γ σ M Win Wout t
theorem continuous_closedLoopFlowPrediction :
    Continuous (uncurry (closedLoopFlowPrediction γ σ M Win Wout)) :=
  (contDiff_psiHat Wout).continuous.comp
    ((closedLoopFlow γ σ M Win Wout).continuous continuous_fst continuous_snd)
theorem continuous_seeingDoubleProjectedFlow :
    Continuous (uncurry (seeingDoubleProjectedFlow γ σ M Win Wout)) :=
  continuous_closedLoopFlowPrediction γ σ M Win Wout

end ClosedLoopPrediction

theorem closedLoopFlowPrediction_eq_closedLoopPrediction {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {r₀ : EuclideanSpace ℝ (Fin N)}
    (hr₀ : r₀ ∈ unitCube N) {t : ℝ} (ht : 0 ≤ t) :
    closedLoopFlowPrediction γ σ M Win Wout t r₀ = closedLoopPrediction γ σ M Win Wout r₀ t := by
  rw [closedLoopFlowPrediction_def, closedLoopPrediction_def,
    closedLoopFlow_eq_closedLoopTrajectory hγ σ M Win Wout hr₀ ht]
theorem seeingDoubleProjectedFlow_eq_closedLoopPrediction {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {r₀ : EuclideanSpace ℝ (Fin N)}
    (hr₀ : r₀ ∈ unitCube N) {t : ℝ} (ht : 0 ≤ t) :
    seeingDoubleProjectedFlow γ σ M Win Wout t r₀ = closedLoopPrediction γ σ M Win Wout r₀ t :=
  closedLoopFlowPrediction_eq_closedLoopPrediction hγ σ M Win Wout hr₀ ht

end SeeingDoubleSetup

/-! ### 2. Attractor Reconstruction, Multifunctionality, and Seeing Double Criterion -/

section Multifunctionality

/-- A closed-loop reservoir computer reconstructs a nonempty bounded target set `A` within
Hausdorff tolerance `ε` via an attracting set `S ⊆ unitCube N` with initial state `rInit` in the
basin of attraction of `S`. -/
def IsAttractorReconstruction {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin D))) (S : Set (EuclideanSpace ℝ (Fin N)))
    (rInit : EuclideanSpace ℝ (Fin N)) (ε : ℝ) : Prop :=
  (closedLoopFlow γ σ M Win Wout).IsAttractingSet S ∧ S ⊆ unitCube N ∧
    rInit ∈ Dynamics.Semigroup.basinOfAttraction
      (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) S ∧
    A.Nonempty ∧ Bornology.IsBounded A ∧ Metric.hausdorffDist (psiHat Wout '' S) A ≤ ε

lemma isAttractorReconstruction_def {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin D))) (S : Set (EuclideanSpace ℝ (Fin N)))
    (rInit : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    IsAttractorReconstruction γ σ M Win Wout A S rInit ε =
      ((closedLoopFlow γ σ M Win Wout).IsAttractingSet S ∧ S ⊆ unitCube N ∧
        rInit ∈ Dynamics.Semigroup.basinOfAttraction
          (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) S ∧
        A.Nonempty ∧ Bornology.IsBounded A ∧
        Metric.hausdorffDist (psiHat Wout '' S) A ≤ ε) := by rfl

@[grind =]
lemma isAttractorReconstruction_iff {N D : ℕ} {γ σ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {Win : Matrix (Fin N) (Fin D) ℝ} {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ}
    {A : Set (EuclideanSpace ℝ (Fin D))} {S : Set (EuclideanSpace ℝ (Fin N))}
    {rInit : EuclideanSpace ℝ (Fin N)} {ε : ℝ} :
    IsAttractorReconstruction γ σ M Win Wout A S rInit ε ↔
      (closedLoopFlow γ σ M Win Wout).IsAttractingSet S ∧ S ⊆ unitCube N ∧
        rInit ∈ Dynamics.Semigroup.basinOfAttraction
          (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) S ∧
        A.Nonempty ∧ Bornology.IsBounded A ∧ Metric.hausdorffDist (psiHat Wout '' S) A ≤ ε := by
  exact Iff.rfl

section AttrRecAPI
variable {N D : ℕ} {γ σ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {Win : Matrix (Fin N) (Fin D) ℝ}
  {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ} {A : Set (EuclideanSpace ℝ (Fin D))}
  {S : Set (EuclideanSpace ℝ (Fin N))} {rInit : EuclideanSpace ℝ (Fin N)} {ε : ℝ}

theorem IsAttractorReconstruction.isAttractingSet (h : IsAttractorReconstruction γ σ M Win Wout
    A S rInit ε) : (closedLoopFlow γ σ M Win Wout).IsAttractingSet S := h.1
theorem IsAttractorReconstruction.subset_unitCube (h : IsAttractorReconstruction γ σ M Win Wout
    A S rInit ε) : S ⊆ unitCube N := h.2.1
theorem IsAttractorReconstruction.isCompact_state (h : IsAttractorReconstruction γ σ M Win Wout
    A S rInit ε) : IsCompact S :=
  isCompact_unitCube.of_isClosed_subset h.isAttractingSet.isClosed h.subset_unitCube
theorem IsAttractorReconstruction.isCompact_proj (h : IsAttractorReconstruction γ σ M Win Wout
    A S rInit ε) : IsCompact (psiHat Wout '' S) :=
  h.isCompact_state.image (contDiff_psiHat Wout).continuous
theorem IsAttractorReconstruction.nonempty_proj (h : IsAttractorReconstruction γ σ M Win Wout
    A S rInit ε) : (psiHat Wout '' S).Nonempty := h.isAttractingSet.nonempty.image _
theorem IsAttractorReconstruction.isBounded_proj (h : IsAttractorReconstruction γ σ M Win Wout
    A S rInit ε) : Bornology.IsBounded (psiHat Wout '' S) := h.isCompact_proj.isBounded
theorem IsAttractorReconstruction.mem_basin (h : IsAttractorReconstruction γ σ M Win Wout
    A S rInit ε) : rInit ∈ Dynamics.Semigroup.basinOfAttraction
      (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) S := h.2.2.1
theorem IsAttractorReconstruction.hausdorffEDist_ne_top (h : IsAttractorReconstruction γ σ M Win
    Wout A S rInit ε) : Metric.hausdorffEDist (psiHat Wout '' S) A ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded h.nonempty_proj h.2.2.2.1
    h.isBounded_proj h.2.2.2.2.1
theorem IsAttractorReconstruction.nonneg_tol (h : IsAttractorReconstruction γ σ M Win Wout
    A S rInit ε) : 0 ≤ ε := Metric.hausdorffDist_nonneg.trans h.2.2.2.2.2
theorem IsAttractorReconstruction.proj_eq_closure_of_zero (h : IsAttractorReconstruction γ σ M Win
    Wout A S rInit 0) : psiHat Wout '' S = closure A := by
  have hzero : Metric.hausdorffDist (psiHat Wout '' S) A = 0 :=
    le_antisymm h.2.2.2.2.2 Metric.hausdorffDist_nonneg
  have hcl := (Metric.hausdorffDist_zero_iff_closure_eq_closure h.hausdorffEDist_ne_top).mp hzero
  rwa [h.isCompact_proj.isClosed.closure_eq] at hcl
theorem IsAttractorReconstruction.proj_eq_of_zero (h : IsAttractorReconstruction γ σ M Win Wout
    A S rInit 0) (hA : IsClosed A) : psiHat Wout '' S = A := by
  rw [h.proj_eq_closure_of_zero, hA.closure_eq]

end AttrRecAPI

/-- A closed-loop reservoir computer achieves multifunctionality for `n` target attractors
`A : Fin n → Set (EuclideanSpace ℝ (Fin D))` if `S` consists of pairwise disjoint coexisting
attracting sets in `unitCube N` reconstructing each `A j` from `rInit j` under fixed `M, Win, Wout`.
-/
def IsMultifunctionalRC {N D n : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (A : Fin n → Set (EuclideanSpace ℝ (Fin D))) (S : Fin n → Set (EuclideanSpace ℝ (Fin N)))
    (rInit : Fin n → EuclideanSpace ℝ (Fin N)) (ε : ℝ) : Prop :=
  Pairwise (Function.onFun Disjoint S) ∧
    ∀ j : Fin n, IsAttractorReconstruction γ σ M Win Wout (A j) (S j) (rInit j) ε

lemma isMultifunctionalRC_def {N D n : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (A : Fin n → Set (EuclideanSpace ℝ (Fin D))) (S : Fin n → Set (EuclideanSpace ℝ (Fin N)))
    (rInit : Fin n → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    IsMultifunctionalRC γ σ M Win Wout A S rInit ε =
      (Pairwise (Function.onFun Disjoint S) ∧
        ∀ j : Fin n, IsAttractorReconstruction γ σ M Win Wout (A j) (S j) (rInit j) ε) := by rfl
@[grind =]
lemma isMultifunctionalRC_iff {N D n : ℕ} {γ σ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {Win : Matrix (Fin N) (Fin D) ℝ} {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ}
    {A : Fin n → Set (EuclideanSpace ℝ (Fin D))} {S : Fin n → Set (EuclideanSpace ℝ (Fin N))}
    {rInit : Fin n → EuclideanSpace ℝ (Fin N)} {ε : ℝ} :
    IsMultifunctionalRC γ σ M Win Wout A S rInit ε ↔
      Pairwise (Function.onFun Disjoint S) ∧
        ∀ j : Fin n, IsAttractorReconstruction γ σ M Win Wout (A j) (S j) (rInit j) ε := by
  exact Iff.rfl
theorem isMultifunctionalRC_fin_one_iff {N D : ℕ} {γ σ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {Win : Matrix (Fin N) (Fin D) ℝ} {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ}
    {A : Set (EuclideanSpace ℝ (Fin D))} {S : Set (EuclideanSpace ℝ (Fin N))}
    {rInit : EuclideanSpace ℝ (Fin N)} {ε : ℝ} :
    IsMultifunctionalRC γ σ M Win Wout ![A] ![S] ![rInit] ε ↔
      IsAttractorReconstruction γ σ M Win Wout A S rInit ε := by
  simp [isMultifunctionalRC_iff, Subsingleton.pairwise]
theorem isMultifunctionalRC_fin_two_iff {N D : ℕ} {γ σ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {Win : Matrix (Fin N) (Fin D) ℝ} {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ}
    {A₀ A₁ : Set (EuclideanSpace ℝ (Fin D))} {S₀ S₁ : Set (EuclideanSpace ℝ (Fin N))}
    {r₀ r₁ : EuclideanSpace ℝ (Fin N)} {ε : ℝ} :
    IsMultifunctionalRC γ σ M Win Wout ![A₀, A₁] ![S₀, S₁] ![r₀, r₁] ε ↔
      Disjoint S₀ S₁ ∧ IsAttractorReconstruction γ σ M Win Wout A₀ S₀ r₀ ε ∧
        IsAttractorReconstruction γ σ M Win Wout A₁ S₁ r₁ ε := by
  have hpw : Pairwise (Function.onFun Disjoint ![S₀, S₁]) ↔ Disjoint S₀ S₁ :=
    ⟨fun h ↦ h (by decide : (0 : Fin 2) ≠ 1), fun h i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | contradiction | exact h | exact h.symm⟩
  rw [isMultifunctionalRC_iff, hpw, Fin.forall_fin_two]; rfl

/-- Every point in a nonempty bounded set `X` within Hausdorff distance `ε` of a nonempty compact
subset `Y` of `Metric.sphere c r` satisfies `|dist p c - r| ≤ ε`. -/
theorem forall_abs_dist_sub_le_of_hausdorffDist_sphere_le {c : EuclideanSpace ℝ (Fin 2)} {r ε : ℝ}
    {X Y : Set (EuclideanSpace ℝ (Fin 2))} (hX_ne : X.Nonempty) (hX_bdd : Bornology.IsBounded X)
    (hY_ne : Y.Nonempty) (hY_cpt : IsCompact Y) (hY_sph : Y ⊆ Metric.sphere c r)
    (hdist : Metric.hausdorffDist X Y ≤ ε) : ∀ p ∈ X, |dist p c - r| ≤ ε := by
  have hfin :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hX_ne hY_ne hX_bdd hY_cpt.isBounded
  intro p hp
  have hinf := (Metric.infDist_le_hausdorffDist_of_mem hp hfin).trans hdist
  obtain ⟨q, hqY, hqp⟩ := hY_cpt.exists_infDist_eq_dist hY_ne p
  have hqc : dist q c = r := Metric.mem_sphere.mp (hY_sph hqY)
  have hdpq : dist p q ≤ ε := hqp ▸ hinf
  rw [abs_le]; refine ⟨?_, ?_⟩
  · have htri := dist_triangle q p c; rw [dist_comm q p] at htri; linarith
  · have htri := dist_triangle p q c; linarith
theorem relRoundness_le_of_hausdorffDist_le {b : ℝ} (hb : 0 < b)
    {c : EuclideanSpace ℝ (Fin 2)} {r ε : ℝ} {X Y : Set (EuclideanSpace ℝ (Fin 2))}
    (hX_ne : X.Nonempty) (hX_bdd : Bornology.IsBounded X) (hY_ne : Y.Nonempty)
    (hY_cpt : IsCompact Y) (hY_sph : Y ⊆ Metric.sphere c r)
    (hdist : Metric.hausdorffDist X Y ≤ ε) : relRoundness b c X ≤ 2 * ε / b :=
  relRoundness_le_of_forall_abs_dist_sub_le hb hX_ne
    (forall_abs_dist_sub_le_of_hausdorffDist_sphere_le hX_ne hX_bdd hY_ne hY_cpt hY_sph hdist)
theorem relRoundness_lt_roundnessThreshold_of_hausdorffDist_lt
    {c : EuclideanSpace ℝ (Fin 2)} {ε : ℝ} {X Y : Set (EuclideanSpace ℝ (Fin 2))}
    (hX_ne : X.Nonempty) (hX_bdd : Bornology.IsBounded X) (hY_ne : Y.Nonempty)
    (hY_cpt : IsCompact Y) (hY_sph : Y ⊆ Metric.sphere c 5)
    (hdist : Metric.hausdorffDist X Y ≤ ε) (hε : ε < 5 / 8) :
    relRoundness 5 c X < roundnessThreshold := by
  have hle := relRoundness_le_of_hausdorffDist_le (by norm_num : (0 : ℝ) < 5)
    hX_ne hX_bdd hY_ne hY_cpt hY_sph hdist
  have hlt : 2 * ε / 5 < roundnessThreshold := by rw [roundnessThreshold_def]; linarith
  exact lt_of_le_of_lt hle hlt
theorem maxRelRoundness_lt_roundnessThreshold_of_hausdorffDist_lt {N : ℕ}
    {Wout : Matrix (Fin 2) (Fin N ⊕ Fin N) ℝ} {xcen ε : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin N))} (hSA_ne : SA.Nonempty)
    (hSA_bdd : Bornology.IsBounded (psiHat Wout '' SA)) (hSB_ne : SB.Nonempty)
    (hSB_bdd : Bornology.IsBounded (psiHat Wout '' SB))
    (hdistA : Metric.hausdorffDist (psiHat Wout '' SA) (orbitCA xcen) ≤ ε)
    (hdistB : Metric.hausdorffDist (psiHat Wout '' SB) (orbitCB xcen) ≤ ε) (hε : ε < 5 / 8) :
    maxRelRoundness 5 (centerVec xcen 0) (psiHat Wout '' SA)
      (centerVec (-xcen) 0) (psiHat Wout '' SB) < roundnessThreshold := by
  rw [maxRelRoundness_lt_threshold_iff]
  exact ⟨relRoundness_lt_roundnessThreshold_of_hausdorffDist_lt (hSA_ne.image _) hSA_bdd
      (orbitCA_nonempty xcen) (by rw [orbitCA_def]; exact isCompact_orbitC 5 5 xcen 0)
      (by rw [orbitCA_eq_sphere]) hdistA hε,
    relRoundness_lt_roundnessThreshold_of_hausdorffDist_lt (hSB_ne.image _) hSB_bdd
      (orbitCB_nonempty xcen) (by rw [orbitCB_def]; exact isCompact_orbitC (-5) 5 (-xcen) 0)
      (by rw [orbitCB_eq_sphere]) hdistB hε⟩
theorem disjoint_of_hausdorffDist_le_of_separated {X : Type*} [PseudoMetricSpace X]
    {X₀ X₁ A₀ A₁ : Set X} {ε δ : ℝ} (hX₀_ne : X₀.Nonempty) (hX₀_bdd : Bornology.IsBounded X₀)
    (hX₁_ne : X₁.Nonempty) (hX₁_bdd : Bornology.IsBounded X₁) (hA₀_ne : A₀.Nonempty)
    (hA₀_bdd : Bornology.IsBounded A₀) (hA₁_ne : A₁.Nonempty) (hA₁_bdd : Bornology.IsBounded A₁)
    (h0 : Metric.hausdorffDist X₀ A₀ ≤ ε) (h1 : Metric.hausdorffDist X₁ A₁ ≤ ε)
    (hsep : ∀ a₀ ∈ A₀, ∀ a₁ ∈ A₁, δ ≤ dist a₀ a₁) (hδε : 2 * ε < δ) : Disjoint X₀ X₁ := by
  rw [Set.disjoint_left]; intro p hp0 hp1
  let η : ℝ := (δ - 2 * ε) / 4; have hη : 0 < η := by dsimp [η]; linarith
  have hfin0 := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hX₀_ne hA₀_ne hX₀_bdd hA₀_bdd
  have hfin1 := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hX₁_ne hA₁_ne hX₁_bdd hA₁_bdd
  obtain ⟨a₀, ha₀, hpa₀⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hp0
    (by linarith : Metric.hausdorffDist X₀ A₀ < ε + η) hfin0
  obtain ⟨a₁, ha₁, hpa₁⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hp1
    (by linarith : Metric.hausdorffDist X₁ A₁ < ε + η) hfin1
  have hle := hsep a₀ ha₀ a₁ ha₁
  have htri := dist_triangle a₀ p a₁; rw [dist_comm a₀ p] at htri
  have hlt : dist p a₀ + dist p a₁ < 2 * ε + 2 * η := by linarith
  have : 2 * ε + 2 * η = (δ + 2 * ε) / 2 := by dsimp [η]; ring
  linarith
theorem two_mul_abs_sub_five_le_dist_orbitCA_orbitCB {xcen : ℝ}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ orbitCA xcen) (hq : q ∈ orbitCB xcen) :
    2 * (|xcen| - 5) ≤ dist p q := by
  rw [mem_orbitCA_iff] at hp; rw [mem_orbitCB_iff] at hq
  have h1 := dist_triangle (centerVec xcen 0) p (centerVec (-xcen) 0)
  have h2 := dist_triangle p q (centerVec (-xcen) 0); rw [hq] at h2
  rw [dist_comm (centerVec xcen 0) p, hp, dist_centerVec_neg_horiz] at h1; linarith

/-- A seeing-double solution reconstructs both `orbitCA xcen` (counterclockwise) and `orbitCB xcen`
(clockwise) simultaneously for `0 < γ` via two disjoint coexisting attracting sets `SA, SB ⊆
unitCube N` with relative roundness strictly below `roundnessThreshold` and opposite projected
signed angular momenta. -/
def IsSeeingDoubleSolution {N : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin 2) ℝ) (Wout : Matrix (Fin 2) (Fin N ⊕ Fin N) ℝ)
    (xcen : ℝ) (SA SB : Set (EuclideanSpace ℝ (Fin N)))
    (rInitA rInitB : EuclideanSpace ℝ (Fin N)) (ε : ℝ) : Prop :=
  0 < γ ∧ Disjoint SA SB ∧
    IsAttractorReconstruction γ σ M Win Wout (orbitCA xcen) SA rInitA ε ∧
    IsAttractorReconstruction γ σ M Win Wout (orbitCB xcen) SB rInitB ε ∧
    maxRelRoundness 5 (centerVec xcen 0) (psiHat Wout '' SA)
      (centerVec (-xcen) 0) (psiHat Wout '' SB) < roundnessThreshold ∧
    (∀ r ∈ SA, 0 < signedAngularMomentum2D (centerVec xcen 0) (psiHat Wout r)
      (fderiv ℝ (psiHat Wout) r (closedLoopField γ σ M Win Wout r))) ∧
    (∀ r ∈ SB, signedAngularMomentum2D (centerVec (-xcen) 0) (psiHat Wout r)
      (fderiv ℝ (psiHat Wout) r (closedLoopField γ σ M Win Wout r)) < 0)

lemma isSeeingDoubleSolution_def {N : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin 2) ℝ) (Wout : Matrix (Fin 2) (Fin N ⊕ Fin N) ℝ)
    (xcen : ℝ) (SA SB : Set (EuclideanSpace ℝ (Fin N)))
    (rInitA rInitB : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    IsSeeingDoubleSolution γ σ M Win Wout xcen SA SB rInitA rInitB ε =
      (0 < γ ∧ Disjoint SA SB ∧
        IsAttractorReconstruction γ σ M Win Wout (orbitCA xcen) SA rInitA ε ∧
        IsAttractorReconstruction γ σ M Win Wout (orbitCB xcen) SB rInitB ε ∧
        maxRelRoundness 5 (centerVec xcen 0) (psiHat Wout '' SA)
          (centerVec (-xcen) 0) (psiHat Wout '' SB) < roundnessThreshold ∧
        (∀ r ∈ SA, 0 < signedAngularMomentum2D (centerVec xcen 0) (psiHat Wout r)
          (fderiv ℝ (psiHat Wout) r (closedLoopField γ σ M Win Wout r))) ∧
        (∀ r ∈ SB, signedAngularMomentum2D (centerVec (-xcen) 0) (psiHat Wout r)
          (fderiv ℝ (psiHat Wout) r (closedLoopField γ σ M Win Wout r)) < 0)) := by rfl

section SeeingDoubleAPI
variable {N : ℕ} {γ σ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {Win : Matrix (Fin N) (Fin 2) ℝ}
  {Wout : Matrix (Fin 2) (Fin N ⊕ Fin N) ℝ} {xcen : ℝ}
  {SA SB : Set (EuclideanSpace ℝ (Fin N))} {rInitA rInitB : EuclideanSpace ℝ (Fin N)} {ε : ℝ}

theorem isSeeingDoubleSolution_iff :
    IsSeeingDoubleSolution γ σ M Win Wout xcen SA SB rInitA rInitB ε ↔
      0 < γ ∧ Disjoint SA SB ∧
      (closedLoopFlow γ σ M Win Wout).IsAttractingSet SA ∧ SA ⊆ unitCube N ∧
      rInitA ∈ Dynamics.Semigroup.basinOfAttraction
        (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) SA ∧
      Metric.hausdorffDist (psiHat Wout '' SA) (orbitCA xcen) ≤ ε ∧
      (closedLoopFlow γ σ M Win Wout).IsAttractingSet SB ∧ SB ⊆ unitCube N ∧
      rInitB ∈ Dynamics.Semigroup.basinOfAttraction
        (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) SB ∧
      Metric.hausdorffDist (psiHat Wout '' SB) (orbitCB xcen) ≤ ε ∧
      maxRelRoundness 5 (centerVec xcen 0) (psiHat Wout '' SA)
        (centerVec (-xcen) 0) (psiHat Wout '' SB) < roundnessThreshold ∧
      (∀ r ∈ SA, 0 < signedAngularMomentum2D (centerVec xcen 0) (psiHat Wout r)
        (fderiv ℝ (psiHat Wout) r (closedLoopField γ σ M Win Wout r))) ∧
      (∀ r ∈ SB, signedAngularMomentum2D (centerVec (-xcen) 0) (psiHat Wout r)
        (fderiv ℝ (psiHat Wout) r (closedLoopField γ σ M Win Wout r)) < 0) := by
  have hbA : Bornology.IsBounded (orbitCA xcen) := by
    rw [orbitCA_def]; exact isBounded_orbitC 5 5 xcen 0
  have hbB : Bornology.IsBounded (orbitCB xcen) := by
    rw [orbitCB_def]; exact isBounded_orbitC (-5) 5 (-xcen) 0
  rw [isSeeingDoubleSolution_def, isAttractorReconstruction_def, isAttractorReconstruction_def]
  simp only [orbitCA_nonempty, orbitCB_nonempty, hbA, hbB, true_and]
  tauto
theorem IsSeeingDoubleSolution.disjoint_state
    (h : IsSeeingDoubleSolution γ σ M Win Wout xcen SA SB rInitA rInitB ε) : Disjoint SA SB :=
  h.2.1
theorem IsSeeingDoubleSolution.field_ne_zero_on_left
    (h : IsSeeingDoubleSolution γ σ M Win Wout xcen SA SB rInitA rInitB ε) {r : _} (hr : r ∈ SA) :
    closedLoopField γ σ M Win Wout r ≠ 0 := fun h0 ↦ by
  have hpos := h.2.2.2.2.2.1 r hr
  rw [h0, map_zero, signedAngularMomentum2D_def] at hpos; simp at hpos
theorem IsSeeingDoubleSolution.field_ne_zero_on_right
    (h : IsSeeingDoubleSolution γ σ M Win Wout xcen SA SB rInitA rInitB ε) {r : _} (hr : r ∈ SB) :
    closedLoopField γ σ M Win Wout r ≠ 0 := fun h0 ↦ by
  have hneg := h.2.2.2.2.2.2 r hr
  rw [h0, map_zero, signedAngularMomentum2D_def] at hneg; simp at hneg
theorem IsSeeingDoubleSolution.to_isMultifunctionalRC
    (h : IsSeeingDoubleSolution γ σ M Win Wout xcen SA SB rInitA rInitB ε) :
    IsMultifunctionalRC γ σ M Win Wout ![orbitCA xcen, orbitCB xcen] ![SA, SB]
      ![rInitA, rInitB] ε := isMultifunctionalRC_fin_two_iff.mpr ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
theorem isSeeingDoubleSolution_of_isMultifunctionalRC (hγ : 0 < γ)
    (h : IsMultifunctionalRC γ σ M Win Wout ![orbitCA xcen, orbitCB xcen] ![SA, SB]
      ![rInitA, rInitB] ε) (hε : ε < 5 / 8)
    (hrotA : ∀ r ∈ SA, 0 < signedAngularMomentum2D (centerVec xcen 0) (psiHat Wout r)
      (fderiv ℝ (psiHat Wout) r (closedLoopField γ σ M Win Wout r)))
    (hrotB : ∀ r ∈ SB, signedAngularMomentum2D (centerVec (-xcen) 0) (psiHat Wout r)
      (fderiv ℝ (psiHat Wout) r (closedLoopField γ σ M Win Wout r)) < 0) :
    IsSeeingDoubleSolution γ σ M Win Wout xcen SA SB rInitA rInitB ε := by
  obtain ⟨hdisj, hA, hB⟩ := isMultifunctionalRC_fin_two_iff.mp h
  exact ⟨hγ, hdisj, hA, hB, maxRelRoundness_lt_roundnessThreshold_of_hausdorffDist_lt
    hA.isAttractingSet.nonempty hA.isBounded_proj hB.isAttractingSet.nonempty hB.isBounded_proj
    hA.2.2.2.2.2 hB.2.2.2.2.2 hε, hrotA, hrotB⟩
theorem IsSeeingDoubleSolution.proj_eq_orbit_of_zero
    (h : IsSeeingDoubleSolution γ σ M Win Wout xcen SA SB rInitA rInitB 0) :
    psiHat Wout '' SA = orbitCA xcen ∧ psiHat Wout '' SB = orbitCB xcen :=
  ⟨h.2.2.1.proj_eq_of_zero (by rw [orbitCA_def]; exact isClosed_orbitC 5 5 xcen 0),
    h.2.2.2.1.proj_eq_of_zero (by rw [orbitCB_def]; exact isClosed_orbitC (-5) 5 (-xcen) 0)⟩
theorem IsSeeingDoubleSolution.disjoint_proj_of_abs_gt_five
    (h : IsSeeingDoubleSolution γ σ M Win Wout xcen SA SB rInitA rInitB ε)
    (hsep : ε < |xcen| - 5) : Disjoint (psiHat Wout '' SA) (psiHat Wout '' SB) :=
  disjoint_of_hausdorffDist_le_of_separated h.2.2.1.nonempty_proj h.2.2.1.isBounded_proj
    h.2.2.2.1.nonempty_proj h.2.2.2.1.isBounded_proj (orbitCA_nonempty xcen)
    (by rw [orbitCA_def]; exact isBounded_orbitC 5 5 xcen 0) (orbitCB_nonempty xcen)
    (by rw [orbitCB_def]; exact isBounded_orbitC (-5) 5 (-xcen) 0)
    h.2.2.1.2.2.2.2.2 h.2.2.2.1.2.2.2.2.2
    (fun _ hp _ hq ↦ two_mul_abs_sub_five_le_dist_orbitCA_orbitCB hp hq) (by linarith)

end SeeingDoubleAPI

end Multifunctionality

/-! ### 3. Open-Loop Separation Necessity -/

section BasinSeparation

section ClosedLoopEq
variable {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
  (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
theorem closedLoopFlow_eq_of_eq {rA rB : EuclideanSpace ℝ (Fin N)} (hr : rA = rB) (t : ℝ) :
    closedLoopFlow γ σ M Win Wout t rA = closedLoopFlow γ σ M Win Wout t rB := by rw [hr]
theorem closedLoopFlowPrediction_eq_of_eq {rA rB : EuclideanSpace ℝ (Fin N)} (hr : rA = rB)
    (t : ℝ) : closedLoopFlowPrediction γ σ M Win Wout t rA =
      closedLoopFlowPrediction γ σ M Win Wout t rB := by rw [hr]
theorem closedLoopPrediction_eq_of_eq {rA rB : EuclideanSpace ℝ (Fin N)} (hr : rA = rB) (t : ℝ) :
    closedLoopPrediction γ σ M Win Wout rA t = closedLoopPrediction γ σ M Win Wout rB t := by
  rw [hr]
end ClosedLoopEq

/-- Disjoint compact and closed target sets have disjoint basins of attraction under any
time-indexed map family `F`. -/
theorem disjoint_basinOfAttraction_of_isCompact_isClosed {X : Type*} [PseudoEMetricSpace X]
    (F : ℝ → X → X) {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsClosed K₂)
    (hdisj : Disjoint K₁ K₂) : Disjoint (Dynamics.Semigroup.basinOfAttraction F K₁)
      (Dynamics.Semigroup.basinOfAttraction F K₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨r, hr_pos, hr⟩ := Metric.exists_pos_forall_lt_edist hK₁ hK₂ hdisj
  have hr2_pos : (0 : ℝ≥0∞) < (r : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr hr_pos).ne'
  rw [Dynamics.Semigroup.mem_basinOfAttraction_iff] at hx₁ hx₂
  obtain ⟨t, ht1, ht2⟩ := ((hx₁.eventually (gt_mem_nhds hr2_pos)).and
    (hx₂.eventually (gt_mem_nhds hr2_pos))).exists
  obtain ⟨y₁, hy₁, hxy₁⟩ := Metric.infEDist_lt_iff.mp ht1
  obtain ⟨y₂, hy₂, hxy₂⟩ := Metric.infEDist_lt_iff.mp ht2
  have htri : edist y₁ y₂ ≤ edist (F t x) y₁ + edist (F t x) y₂ := by
    rw [edist_comm (F t x) y₁]; exact edist_triangle y₁ (F t x) y₂
  have hlt : edist y₁ y₂ < (r : ℝ≥0∞) := by
    calc edist y₁ y₂ ≤ edist (F t x) y₁ + edist (F t x) y₂ := htri
      _ < (r : ℝ≥0∞) / 2 + (r : ℝ≥0∞) / 2 := ENNReal.add_lt_add hxy₁ hxy₂
      _ = (r : ℝ≥0∞) := ENNReal.add_halves _
  exact not_lt_of_ge hlt.le (hr y₁ hy₁ y₂ hy₂)
theorem ne_of_mem_basinOfAttraction_of_disjoint {X : Type*} [PseudoEMetricSpace X]
    (F : ℝ → X → X) {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsClosed K₂)
    (hdisj : Disjoint K₁ K₂) {x₁ x₂ : X} (hx₁ : x₁ ∈ Dynamics.Semigroup.basinOfAttraction F K₁)
    (hx₂ : x₂ ∈ Dynamics.Semigroup.basinOfAttraction F K₂) : x₁ ≠ x₂ := fun heq ↦
  Set.disjoint_left.mp (disjoint_basinOfAttraction_of_isCompact_isClosed F hK₁ hK₂ hdisj)
    hx₁ (heq ▸ hx₂)
theorem disjoint_basinOfAttraction_closedLoopFlow {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {SA SB : Set (EuclideanSpace ℝ (Fin N))}
    (hSA : (closedLoopFlow γ σ M Win Wout).IsAttractingSet SA) (hSA_cube : SA ⊆ unitCube N)
    (hSB : (closedLoopFlow γ σ M Win Wout).IsAttractingSet SB) (hdisj : Disjoint SA SB) :
    Disjoint
      (Dynamics.Semigroup.basinOfAttraction (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) SA)
      (Dynamics.Semigroup.basinOfAttraction (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) SB) :=
  disjoint_basinOfAttraction_of_isCompact_isClosed _
    (isCompact_unitCube.of_isClosed_subset hSA.isClosed hSA_cube) hSB.isClosed hdisj

section OpenLoopSeparation
variable {N : ℕ} {γ σ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {Win : Matrix (Fin N) (Fin 2) ℝ}
  {Wout : Matrix (Fin 2) (Fin N ⊕ Fin N) ℝ} {xcen t₀ : ℝ}
  {SA SB : Set (EuclideanSpace ℝ (Fin N))}

theorem seeingDoubleOpenLoop_ne_of_disjoint_attractingSets
    (hSA : (closedLoopFlow γ σ M Win Wout).IsAttractingSet SA) (hSA_cube : SA ⊆ unitCube N)
    (hSB : (closedLoopFlow γ σ M Win Wout).IsAttractingSet SB) (hdisj : Disjoint SA SB)
    (hA : seeingDoubleOpenLoopA γ σ M Win xcen t₀ ∈
      Dynamics.Semigroup.basinOfAttraction (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) SA)
    (hB : seeingDoubleOpenLoopB γ σ M Win xcen t₀ ∈
      Dynamics.Semigroup.basinOfAttraction (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) SB) :
    seeingDoubleOpenLoopA γ σ M Win xcen t₀ ≠ seeingDoubleOpenLoopB γ σ M Win xcen t₀ :=
  fun heq ↦ Set.disjoint_left.mp
    (disjoint_basinOfAttraction_closedLoopFlow γ σ M Win Wout hSA hSA_cube hSB hdisj) hA
    (heq ▸ hB)
theorem IsSeeingDoubleSolution.openLoop_ne {ε : ℝ}
    (h : IsSeeingDoubleSolution γ σ M Win Wout xcen SA SB
      (seeingDoubleOpenLoopA γ σ M Win xcen t₀) (seeingDoubleOpenLoopB γ σ M Win xcen t₀) ε) :
    seeingDoubleOpenLoopA γ σ M Win xcen t₀ ≠ seeingDoubleOpenLoopB γ σ M Win xcen t₀ :=
  seeingDoubleOpenLoop_ne_of_disjoint_attractingSets h.2.2.1.isAttractingSet
    h.2.2.1.subset_unitCube h.2.2.2.1.isAttractingSet h.2.1 h.2.2.1.mem_basin h.2.2.2.1.mem_basin
theorem not_mem_basins_of_seeingDoubleOpenLoop_eq
    (hSA : (closedLoopFlow γ σ M Win Wout).IsAttractingSet SA) (hSA_cube : SA ⊆ unitCube N)
    (hSB : (closedLoopFlow γ σ M Win Wout).IsAttractingSet SB) (hdisj : Disjoint SA SB)
    (heq : seeingDoubleOpenLoopA γ σ M Win xcen t₀ = seeingDoubleOpenLoopB γ σ M Win xcen t₀) :
    ¬ (seeingDoubleOpenLoopA γ σ M Win xcen t₀ ∈
        Dynamics.Semigroup.basinOfAttraction (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) SA ∧
      seeingDoubleOpenLoopB γ σ M Win xcen t₀ ∈
        Dynamics.Semigroup.basinOfAttraction (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) SB) :=
  fun ⟨hA, hB⟩ ↦ seeingDoubleOpenLoop_ne_of_disjoint_attractingSets hSA hSA_cube hSB hdisj hA hB heq
theorem not_seeingDoubleSolution_of_openLoop_eq {ε : ℝ}
    (heq : seeingDoubleOpenLoopA γ σ M Win xcen t₀ = seeingDoubleOpenLoopB γ σ M Win xcen t₀) :
    ¬ IsSeeingDoubleSolution γ σ M Win Wout xcen SA SB (seeingDoubleOpenLoopA γ σ M Win xcen t₀)
      (seeingDoubleOpenLoopB γ σ M Win xcen t₀) ε := fun h ↦ h.openLoop_ne heq

end OpenLoopSeparation

/-- For any multifunctional reservoir computer reconstructing target attractors `A` from open-loop
trajectories `openLoopTrajectory γ σ M Win (u j) t₀`, distinct attractors `i ≠ j` require
distinct open-loop states `openLoopTrajectory γ σ M Win (u i) t₀ ≠ openLoopTrajectory γ σ M Win
(u j) t₀`. -/
theorem IsMultifunctionalRC.openLoop_ne_of_ne {N D n : ℕ} {γ σ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {Win : Matrix (Fin N) (Fin D) ℝ}
    {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ} {A : Fin n → Set (EuclideanSpace ℝ (Fin D))}
    {S : Fin n → Set (EuclideanSpace ℝ (Fin N))} {u : Fin n → ℝ → EuclideanSpace ℝ (Fin D)}
    {t₀ ε : ℝ} {i j : Fin n}
    (h : IsMultifunctionalRC γ σ M Win Wout A S
      (fun k ↦ openLoopTrajectory γ σ M Win (u k) t₀) ε)
    (hij : i ≠ j) :
    openLoopTrajectory γ σ M Win (u i) t₀ ≠ openLoopTrajectory γ σ M Win (u j) t₀ :=
  ne_of_mem_basinOfAttraction_of_disjoint
    (fun t r ↦ closedLoopFlow γ σ M Win Wout t r)
    (isCompact_unitCube.of_isClosed_subset (h.2 i).isAttractingSet.isClosed
      (h.2 i).subset_unitCube)
    (h.2 j).isAttractingSet.isClosed (h.1 hij) (h.2 i).mem_basin (h.2 j).mem_basin

/-- If two distinct driving inputs `u i` and `u j` (`i ≠ j`) produce the same open-loop reservoir
state at time `t₀`, no closed-loop readout `Wout` can reconstruct `n` target attractors with
disjoint coexisting attracting sets from those open-loop initial states. -/
theorem not_isMultifunctionalRC_of_openLoop_eq {N D n : ℕ} {γ σ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {Win : Matrix (Fin N) (Fin D) ℝ}
    {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ} {A : Fin n → Set (EuclideanSpace ℝ (Fin D))}
    {S : Fin n → Set (EuclideanSpace ℝ (Fin N))} {u : Fin n → ℝ → EuclideanSpace ℝ (Fin D)}
    {t₀ ε : ℝ} {i j : Fin n} (hij : i ≠ j)
    (heq : openLoopTrajectory γ σ M Win (u i) t₀ = openLoopTrajectory γ σ M Win (u j) t₀) :
    ¬ IsMultifunctionalRC γ σ M Win Wout A S
      (fun k ↦ openLoopTrajectory γ σ M Win (u k) t₀) ε :=
  fun h ↦ h.openLoop_ne_of_ne hij heq

/-- Whenever `|xcen| ≤ 5`, for every `T : ℝ` there exists a collision time `t₀ ≥ T` at which
`seeingDoubleInputA xcen t₀ = seeingDoubleInputB xcen t₀`. -/
theorem exists_time_seeingDoubleInputA_eq_seeingDoubleInputB {xcen : ℝ} (hle : |xcen| ≤ 5)
    (T : ℝ) : ∃ t₀ ≥ T, seeingDoubleInputA xcen t₀ = seeingDoubleInputB xcen t₀ := by
  let θ : ℝ := Real.arccos (-xcen / 5)
  have hmem : -xcen / 5 ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    exact (div_le_one (by norm_num : (0 : ℝ) < 5)).mpr hle
  have hcosθ : Real.cos θ = -xcen / 5 := Real.cos_arccos hmem.1 hmem.2
  let k : ℕ := Nat.ceil (max (T - θ) 0 / (2 * Real.pi))
  let t₀ : ℝ := θ + (k : ℝ) * (2 * Real.pi)
  have ht₀ : T ≤ t₀ := by
    have hmul := (div_le_iff₀ Real.two_pi_pos).mp (Nat.le_ceil (max (T - θ) 0 / (2 * Real.pi)))
    have := (le_max_left (T - θ) 0).trans hmul; dsimp [t₀]; linarith
  refine ⟨t₀, ht₀, ?_⟩
  have hcos : Real.cos t₀ = -xcen / 5 := by dsimp [t₀]; rw [Real.cos_add_nat_mul_two_pi, hcosθ]
  ext i; fin_cases i
  · simp [hcos]; ring
  · simp

end BasinSeparation

/-! ### 4. Reservoir Topology, ESP Obstructions, Hidden vs. Self-Excited Attractors, and Minimal
Periodic Orbits -/

section ReservoirTopology

theorem isCompact_of_isClosed_subset_unitCube {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK_closed : IsClosed K) (hK_sub : K ⊆ unitCube N) : IsCompact K :=
  isCompact_unitCube.of_isClosed_subset hK_closed hK_sub

theorem not_hasGlobalESP_of_disjoint_basins {X : Type*} [MetricSpace X] (φ : Flow ℝ X)
    {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsClosed K₂) (hdisj : Disjoint K₁ K₂)
    (hb₁ : (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) K₁).Nonempty)
    (hb₂ : (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) K₂).Nonempty) :
    ¬ φ.HasGlobalESP := by
  intro hESP; obtain ⟨x, hx₁⟩ := hb₁; obtain ⟨y, hx₂⟩ := hb₂
  have hxy : Tendsto (fun t : ℝ ↦ edist (φ t x) (φ t y)) atTop (𝓝 0) := by
    have hdist : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (dist (φ t x) (φ t y))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp (hESP x y)
    exact hdist.congr fun t ↦ (edist_dist (φ t x) (φ t y)).symm
  have hy2 := Dynamics.Semigroup.mem_basinOfAttraction_iff.mp hx₂
  have hx2 : Tendsto (fun t : ℝ ↦ Metric.infEDist (φ t x) K₂) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hxy.add hy2)
      (fun _ ↦ zero_le) (fun _ ↦ Metric.infEDist_le_edist_add_infEDist)
  exact Set.disjoint_left.mp
    (disjoint_basinOfAttraction_of_isCompact_isClosed (fun t z ↦ φ t z) hK₁ hK₂ hdisj) hx₁
    (Dynamics.Semigroup.mem_basinOfAttraction_iff.mpr hx2)

section ClosedLoopFlowProps
variable {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
  (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)

theorem zero_mem_stationarySet_closedLoopFlow :
    (0 : EuclideanSpace ℝ (Fin N)) ∈ (closedLoopFlow γ σ M Win Wout).stationarySet :=
  isStationaryPt_closedLoopFlow_zero γ σ M Win Wout
theorem stationarySet_restrict_closedLoopFlow_eq_empty_iff {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK_inv : IsInvariant (closedLoopFlow γ σ M Win Wout) K) :
    ((closedLoopFlow γ σ M Win Wout).restrict hK_inv).stationarySet = ∅ ↔
      ∀ e ∈ K, closedLoopField γ σ M Win Wout e ≠ 0 := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [Flow.mem_stationarySet_iff, Flow.isStationaryPt_restrict_iff, Subtype.forall]
  refine ⟨fun h e _ hfield ↦ h e ‹_›
    ((isStationaryPt_closedLoopFlow_iff _ _ _ _ _ e).mpr hfield),
    fun h e heK hstat ↦ h e heK
    ((isStationaryPt_closedLoopFlow_iff _ _ _ _ _ e).mp hstat)⟩
theorem not_hasGlobalESP_restrict_closedLoopFlow_of_no_stationary
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    (hK_sub : K ⊆ unitCube N) (hK_inv : IsInvariant (closedLoopFlow γ σ M Win Wout) K)
    (hno : ∀ e ∈ K, closedLoopField γ σ M Win Wout e ≠ 0) :
    ¬ ((closedLoopFlow γ σ M Win Wout).restrict hK_inv).HasGlobalESP := by
  have hcpt :=
    isCompact_iff_compactSpace.mp (isCompact_of_isClosed_subset_unitCube hK_closed hK_sub)
  have hne : Nonempty ↥K := hK_ne.to_subtype
  exact Flow.not_hasGlobalESP_of_stationarySet_eq_empty _
    ((stationarySet_restrict_closedLoopFlow_eq_empty_iff γ σ M Win Wout hK_inv).mpr hno)
theorem isHiddenAttractor_restrict_closedLoopFlow_of_no_stationary
    {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK_inv : IsInvariant (closedLoopFlow γ σ M Win Wout) K)
    (hno : ∀ e ∈ K, closedLoopField γ σ M Win Wout e ≠ 0) {S : Set ↥K}
    (hS : ((closedLoopFlow γ σ M Win Wout).restrict hK_inv).IsAttractingSet S) :
    ((closedLoopFlow γ σ M Win Wout).restrict hK_inv).IsHiddenAttractor S :=
  Flow.isHiddenAttractor_of_stationarySet_eq_empty hS
    ((stationarySet_restrict_closedLoopFlow_eq_empty_iff γ σ M Win Wout hK_inv).mpr hno)
theorem not_hasGlobalESP_closedLoopFlow_of_notMem_invariant
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    (hK_inv : IsInvariant (closedLoopFlow γ σ M Win Wout) K) (h0 : (0 : _) ∉ K) :
    ¬ (closedLoopFlow γ σ M Win Wout).HasGlobalESP := by
  intro hESP; obtain ⟨r₀, hr₀⟩ := hK_ne
  have hlim : Tendsto (fun t : ℝ ↦ closedLoopFlow γ σ M Win Wout t r₀) atTop (𝓝 0) :=
    Flow.tendsto_of_hasGlobalESP_of_isStationaryPt hESP
      (isStationaryPt_closedLoopFlow_zero γ σ M Win Wout) r₀
  exact h0 (hK_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun t ↦ hK_inv t hr₀))
theorem not_hasGlobalESP_closedLoopFlow_of_isAttractingSet_zero_notMem
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : (closedLoopFlow γ σ M Win Wout).IsAttractingSet S) (h0 : (0 : _) ∉ S) :
    ¬ (closedLoopFlow γ σ M Win Wout).HasGlobalESP :=
  not_hasGlobalESP_closedLoopFlow_of_notMem_invariant γ σ M Win Wout hS.isClosed hS.nonempty
    hS.isInvariant h0
theorem not_hasGlobalESP_closedLoopFlow_of_disjoint_attractingSets
    {SA SB : Set (EuclideanSpace ℝ (Fin N))}
    (hSA : (closedLoopFlow γ σ M Win Wout).IsAttractingSet SA) (hSA_cube : SA ⊆ unitCube N)
    (hSB : (closedLoopFlow γ σ M Win Wout).IsAttractingSet SB) (hdisj : Disjoint SA SB) :
    ¬ (closedLoopFlow γ σ M Win Wout).HasGlobalESP :=
  not_hasGlobalESP_of_disjoint_basins (closedLoopFlow γ σ M Win Wout)
    (isCompact_unitCube.of_isClosed_subset hSA.isClosed hSA_cube) hSB.isClosed hdisj
    (hSA.nonempty.mono hSA.subset_basinOfAttraction)
    (hSB.nonempty.mono hSB.subset_basinOfAttraction)
theorem isHiddenAttractor_or_isSelfExcitedAttractor_closedLoopFlow
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : (closedLoopFlow γ σ M Win Wout).IsAttractingSet S) :
    (closedLoopFlow γ σ M Win Wout).IsHiddenAttractor S ∨
      (closedLoopFlow γ σ M Win Wout).IsSelfExcitedAttractor S :=
  Flow.isHiddenAttractor_or_isSelfExcitedAttractor hS
theorem isSelfExcitedAttractor_closedLoopFlow_of_zero_mem_closure_basin
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : (closedLoopFlow γ σ M Win Wout).IsAttractingSet S)
    (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ closure (Dynamics.Semigroup.basinOfAttraction
      (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) S)) :
    (closedLoopFlow γ σ M Win Wout).IsSelfExcitedAttractor S :=
  ⟨hS, 0, isStationaryPt_closedLoopFlow_zero γ σ M Win Wout, h0⟩
theorem isSelfExcitedAttractor_closedLoopFlow_of_zero_mem
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : (closedLoopFlow γ σ M Win Wout).IsAttractingSet S)
    (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ S) :
    (closedLoopFlow γ σ M Win Wout).IsSelfExcitedAttractor S :=
  isSelfExcitedAttractor_closedLoopFlow_of_zero_mem_closure_basin γ σ M Win Wout hS
    (subset_closure (hS.subset_basinOfAttraction h0))
theorem isSelfExcitedAttractor_closedLoopFlow_of_field_eq_zero
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS : (closedLoopFlow γ σ M Win Wout).IsAttractingSet S)
    {e : EuclideanSpace ℝ (Fin N)}
    (he_zero : closedLoopField γ σ M Win Wout e = 0)
    (he_mem : e ∈ closure (Dynamics.Semigroup.basinOfAttraction
      (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) S)) :
    (closedLoopFlow γ σ M Win Wout).IsSelfExcitedAttractor S :=
  ⟨hS, e, (isStationaryPt_closedLoopFlow_iff _ _ _ _ _ e).mpr he_zero, he_mem⟩
theorem isHiddenAttractor_closedLoopFlow_of_field_ne_zero
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS : (closedLoopFlow γ σ M Win Wout).IsAttractingSet S)
    (hno : ∀ e ∈ closure (Dynamics.Semigroup.basinOfAttraction
      (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) S),
      closedLoopField γ σ M Win Wout e ≠ 0) :
    (closedLoopFlow γ σ M Win Wout).IsHiddenAttractor S :=
  ⟨hS, fun e he_stat he_mem ↦
    hno e he_mem ((isStationaryPt_closedLoopFlow_iff _ _ _ _ _ e).mp he_stat)⟩
theorem orbit_closedLoopFlow_eq_image_Icc {r₀ : EuclideanSpace ℝ (Fin N)} {T : ℝ} (hT : 0 < T)
    (hper : closedLoopFlow γ σ M Win Wout T r₀ = r₀) :
    (closedLoopFlow γ σ M Win Wout).orbit r₀ =
      (fun t : ℝ ↦ closedLoopFlow γ σ M Win Wout t r₀) '' Set.Icc 0 T :=
  Flow.orbit_eq_image_Icc_of_pos_period _ hT hper
theorem isCompact_orbit_closedLoopFlow_of_pos_period {r₀ : EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hT : 0 < T) (hper : closedLoopFlow γ σ M Win Wout T r₀ = r₀) :
    IsCompact ((closedLoopFlow γ σ M Win Wout).orbit r₀) :=
  Flow.isCompact_orbit_of_pos_period _ hT hper
theorem isClosed_orbit_closedLoopFlow_of_pos_period {r₀ : EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hT : 0 < T) (hper : closedLoopFlow γ σ M Win Wout T r₀ = r₀) :
    IsClosed ((closedLoopFlow γ σ M Win Wout).orbit r₀) :=
  Flow.isClosed_orbit_of_pos_period _ hT hper
theorem isMinimalSet_orbit_closedLoopFlow_of_pos_period {r₀ : EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hT : 0 < T) (hper : closedLoopFlow γ σ M Win Wout T r₀ = r₀) :
    (closedLoopFlow γ σ M Win Wout).IsMinimalSet ((closedLoopFlow γ σ M Win Wout).orbit r₀) :=
  Flow.isMinimalSet_orbit_of_pos_period _ hT hper
theorem periodic_closedLoopFlow_of_pos_period {r₀ : EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hper : closedLoopFlow γ σ M Win Wout T r₀ = r₀) :
    Function.Periodic (fun t : ℝ ↦ closedLoopFlow γ σ M Win Wout t r₀) T := by
  intro t; dsimp only; rw [Flow.map_add, hper]
theorem periodic_closedLoopFlowPrediction_of_pos_period {r₀ : EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hper : closedLoopFlow γ σ M Win Wout T r₀ = r₀) :
    Function.Periodic (fun t : ℝ ↦ closedLoopFlowPrediction γ σ M Win Wout t r₀) T := by
  intro t; simp only [closedLoopFlowPrediction_def,
    periodic_closedLoopFlow_of_pos_period γ σ M Win Wout hper t]
theorem isCompact_image_psiHat_orbit_of_pos_period {r₀ : EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hT : 0 < T) (hper : closedLoopFlow γ σ M Win Wout T r₀ = r₀) :
    IsCompact (psiHat Wout '' (closedLoopFlow γ σ M Win Wout).orbit r₀) :=
  (isCompact_orbit_closedLoopFlow_of_pos_period γ σ M Win Wout hT hper).image
    (contDiff_psiHat Wout).continuous
theorem disjoint_orbit_of_pos_period_ne {rA rB : EuclideanSpace ℝ (Fin N)} {TA TB : ℝ}
    (hTA : 0 < TA) (hperA : closedLoopFlow γ σ M Win Wout TA rA = rA) (hTB : 0 < TB)
    (hperB : closedLoopFlow γ σ M Win Wout TB rB = rB)
    (hne : (closedLoopFlow γ σ M Win Wout).orbit rA ≠
      (closedLoopFlow γ σ M Win Wout).orbit rB) :
    Disjoint ((closedLoopFlow γ σ M Win Wout).orbit rA)
      ((closedLoopFlow γ σ M Win Wout).orbit rB) :=
  ((isMinimalSet_orbit_closedLoopFlow_of_pos_period γ σ M Win Wout hTA hperA).eq_or_disjoint
    (isMinimalSet_orbit_closedLoopFlow_of_pos_period γ σ M Win Wout hTB hperB)).resolve_left hne
theorem not_hasGlobalESP_closedLoopFlow_of_pos_period_ne_zero {r₀ : EuclideanSpace ℝ (Fin N)}
    {T : ℝ} (hT : 0 < T) (hper : closedLoopFlow γ σ M Win Wout T r₀ = r₀) (hne : r₀ ≠ 0) :
    (0 : EuclideanSpace ℝ (Fin N)) ∉ (closedLoopFlow γ σ M Win Wout).orbit r₀ ∧
      ¬ (closedLoopFlow γ σ M Win Wout).HasGlobalESP := by
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin N)) ∉ (closedLoopFlow γ σ M Win Wout).orbit r₀ := by
    rintro ⟨t, ht⟩; change closedLoopFlow γ σ M Win Wout t r₀ = 0 at ht
    have hr0 : r₀ = 0 := by
      calc r₀ = closedLoopFlow γ σ M Win Wout (-t) (closedLoopFlow γ σ M Win Wout t r₀) := by
            rw [← Flow.map_add, neg_add_cancel, closedLoopFlow_zero]
        _ = closedLoopFlow γ σ M Win Wout (-t) 0 := by rw [ht]
        _ = 0 := isStationaryPt_closedLoopFlow_zero γ σ M Win Wout (-t)
    exact hne hr0
  exact ⟨h0_notMem, not_hasGlobalESP_closedLoopFlow_of_notMem_invariant γ σ M Win Wout
    (isClosed_orbit_closedLoopFlow_of_pos_period γ σ M Win Wout hT hper)
    ((closedLoopFlow γ σ M Win Wout).nonempty_orbit r₀)
    ((closedLoopFlow γ σ M Win Wout).isInvariant_orbit r₀) h0_notMem⟩

end ClosedLoopFlowProps

theorem mem_openUnitCube_of_closedLoopField_eq_zero {N D : ℕ} {γ : ℝ} (hγ : γ ≠ 0) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {e : EuclideanSpace ℝ (Fin N)}
    (he : closedLoopField γ σ M Win Wout e = 0) : e ∈ openUnitCube N := by
  rw [mem_openUnitCube]; intro i
  have hi : γ * (-e i + Real.tanh ((M.toEuclideanLin e) i +
      σ * (Win.toEuclideanLin (psiHat Wout e)) i)) = 0 := by
    simpa [closedLoopField_apply] using congrArg (fun v ↦ v i) he
  have hzero := (mul_eq_zero.mp hi).resolve_left hγ
  have hei : e i = Real.tanh ((M.toEuclideanLin e) i +
      σ * (Win.toEuclideanLin (psiHat Wout e)) i) := by linarith
  rw [hei]; exact abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

theorem IsSeeingDoubleSolution.not_hasGlobalESP {N : ℕ} {γ σ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {Win : Matrix (Fin N) (Fin 2) ℝ}
    {Wout : Matrix (Fin 2) (Fin N ⊕ Fin N) ℝ} {xcen : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin N))} {rInitA rInitB : EuclideanSpace ℝ (Fin N)} {ε : ℝ}
    (h : IsSeeingDoubleSolution γ σ M Win Wout xcen SA SB rInitA rInitB ε) :
    ¬ (closedLoopFlow γ σ M Win Wout).HasGlobalESP :=
  not_hasGlobalESP_closedLoopFlow_of_disjoint_attractingSets γ σ M Win Wout
    h.2.2.1.isAttractingSet h.2.2.1.subset_unitCube h.2.2.2.1.isAttractingSet h.2.1

theorem closedLoopFlow_mem_unitCube_of_pos_period {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {r₀ : EuclideanSpace ℝ (Fin N)}
    (hr₀ : r₀ ∈ unitCube N) {T : ℝ} (hT : 0 < T)
    (hper : closedLoopFlow γ σ M Win Wout T r₀ = r₀) (t : ℝ) :
    closedLoopFlow γ σ M Win Wout t r₀ ∈ unitCube N := by
  have hmem := Flow.mem_orbit (closedLoopFlow γ σ M Win Wout) r₀ t
  rw [orbit_closedLoopFlow_eq_image_Icc γ σ M Win Wout hT hper] at hmem
  rcases hmem with ⟨s, hs, hseq⟩; rw [← hseq]
  exact closedLoopFlow_mem_unitCube hγ σ M Win Wout hr₀ hs.1
theorem closedLoopFlow_mem_openUnitCube_of_pos_period {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {r₀ : EuclideanSpace ℝ (Fin N)}
    (hr₀ : r₀ ∈ openUnitCube N) {T : ℝ} (hT : 0 < T)
    (hper : closedLoopFlow γ σ M Win Wout T r₀ = r₀) (t : ℝ) :
    closedLoopFlow γ σ M Win Wout t r₀ ∈ openUnitCube N := by
  have hmem := Flow.mem_orbit (closedLoopFlow γ σ M Win Wout) r₀ t
  rw [orbit_closedLoopFlow_eq_image_Icc γ σ M Win Wout hT hper] at hmem
  rcases hmem with ⟨s, hs, hseq⟩; rw [← hseq]
  exact closedLoopFlow_mem_openUnitCube hγ σ M Win Wout hr₀ hs.1
theorem orbit_closedLoopFlow_subset_unitCube_of_pos_period {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {r₀ : EuclideanSpace ℝ (Fin N)}
    (hr₀ : r₀ ∈ unitCube N) {T : ℝ} (hT : 0 < T)
    (hper : closedLoopFlow γ σ M Win Wout T r₀ = r₀) :
    (closedLoopFlow γ σ M Win Wout).orbit r₀ ⊆ unitCube N := by
  rintro _ ⟨t, rfl⟩; exact closedLoopFlow_mem_unitCube_of_pos_period hγ σ M Win Wout hr₀ hT hper t

/-! ### 5. Concrete Reservoir Flow Witnesses -/

section ConcreteWitnesses

theorem closedLoopFlow_zero_matrix_eq_exp_smul {N D : ℕ} (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) (r₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    closedLoopFlow 1 0 (0 : Matrix (Fin N) (Fin N) ℝ) Win Wout t r₀ = Real.exp (-t) • r₀ := by
  let δ : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ Real.exp (-s) • r₀
  have hderiv : ∀ s : ℝ, HasDerivAt δ
      (closedLoopField 1 0 (0 : Matrix (Fin N) (Fin N) ℝ) Win Wout (δ s)) s := fun s ↦ by
    have hfield : closedLoopField 1 0 (0 : Matrix (Fin N) (Fin N) ℝ) Win Wout (δ s) = -(δ s) := by
      ext i; simp [closedLoopField_apply]
    rw [hfield]
    have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-s)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    simpa [δ, neg_smul] using hd.smul_const r₀
  have heq := eq_closedLoopFlow_of_hasDerivAt 1 0 (0 : Matrix (Fin N) (Fin N) ℝ) Win Wout hderiv t
  have hδ0 : δ 0 = r₀ := by simp [δ]
  rw [hδ0] at heq; exact heq.symm

/-- Non-vacuity witness for `Flow.HasGlobalESP` on the global un-cutoff `closedLoopFlow`: when
`γ = 1, σ = 0, M = 0`, `closedLoopFlow` is pure exponential contraction and satisfies
`Flow.HasGlobalESP` on all of $\mathbb{R}^N$. -/
theorem hasGlobalESP_closedLoopFlow_zero_matrix {N D : ℕ} (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    (closedLoopFlow 1 0 (0 : Matrix (Fin N) (Fin N) ℝ) Win Wout).HasGlobalESP := by
  rw [Flow.hasGlobalESP_iff]
  intro x y
  have heq : (fun t : ℝ ↦ dist (closedLoopFlow 1 0 (0 : Matrix (Fin N) (Fin N) ℝ) Win Wout t x)
      (closedLoopFlow 1 0 (0 : Matrix (Fin N) (Fin N) ℝ) Win Wout t y)) =
      fun t : ℝ ↦ ‖x - y‖ * Real.exp (-1 * t) := by
    ext t
    rw [closedLoopFlow_zero_matrix_eq_exp_smul, closedLoopFlow_zero_matrix_eq_exp_smul,
      dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    ring_nf
  rw [heq]
  simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul ‖x - y‖

theorem witness_linear_contraction_reconstruction {N D : ℕ} (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) (rInit : EuclideanSpace ℝ (Fin N)) :
    IsAttractorReconstruction 1 0 (0 : Matrix (Fin N) (Fin N) ℝ) Win Wout {0} {0} rInit 0 ∧
      (closedLoopFlow 1 0 (0 : Matrix (Fin N) (Fin N) ℝ) Win Wout).IsSelfExcitedAttractor {0} ∧
      (closedLoopFlow 1 0 (0 : Matrix (Fin N) (Fin N) ℝ) Win Wout).HasGlobalESP := by
  let φ := closedLoopFlow 1 0 (0 : Matrix (Fin N) (Fin N) ℝ) Win Wout
  have hbasin_univ : Dynamics.Semigroup.basinOfAttraction (fun t r ↦ φ t r) {0} = Set.univ := by
    ext r
    simp only [Set.mem_univ, iff_true]
    rw [Dynamics.Semigroup.mem_basinOfAttraction_iff_tendsto_infDist (Set.singleton_nonempty 0)]
    have heq : (fun t : ℝ ↦ Metric.infDist (φ t r) {0}) =
        fun t : ℝ ↦ ‖r‖ * Real.exp (-1 * t) := by
      ext t
      rw [Metric.infDist_singleton, dist_zero_right, closedLoopFlow_zero_matrix_eq_exp_smul,
        norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      ring_nf
    rw [heq]
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul ‖r‖
  have hS : φ.IsAttractingSet {0} := by
    refine ⟨Set.singleton_nonempty 0, isClosed_singleton, fun t r hr ↦ ?_, ?_⟩
    · rw [Set.mem_singleton_iff.mp hr, Set.mem_singleton_iff]
      exact isStationaryPt_closedLoopFlow_zero 1 0 0 Win Wout t
    · rw [hbasin_univ, interior_univ]; exact Set.subset_univ _
  refine ⟨⟨hS, Set.singleton_subset_iff.mpr zero_mem_unitCube, by rw [hbasin_univ]; trivial,
    Set.singleton_nonempty 0, Bornology.isBounded_singleton, by simp⟩,
    isSelfExcitedAttractor_closedLoopFlow_of_zero_mem 1 0 0 Win Wout hS (Set.mem_singleton 0),
    hasGlobalESP_closedLoopFlow_zero_matrix Win Wout⟩

end ConcreteWitnesses
end ReservoirTopology
end Papers.arxiv_2305_05799
