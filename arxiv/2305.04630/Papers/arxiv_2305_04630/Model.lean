module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halil Yigit Oksuz, Fabio Molinari, Henning
   Sprekeler, Jörg Raisch, "Federated Learning in Wireless Networks via Over-the-Air
   Computations", arXiv:2305.04630 (v1), https://arxiv.org/abs/2305.04630v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Optimization.GameTheory.VariationalInequality
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# FedCOTA Model, Channel Normalization, and Algorithm Dynamics

Formalization of the constrained federated learning problem, the wireless multiple access channel
(WMAC) normalization, the diminishing step-size schedule, and the Federated Constrained
Over-the-Air Learning (FedCOTA) iteration from Section II and Section III-A of
Halil Yigit Oksuz, Fabio Molinari, Henning Sprekeler, and Jörg Raisch,
*Federated Learning in Wireless Networks via Over-the-Air Computations* (`arXiv:2305.04630v1`).

## Main declarations

- `Papers.arxiv_2305_04630.empiricalLocalCost`: Empirical average local cost function
  `f_i(θ) = (1 / |D_i|) ∑_{n} L_i(d_i^n, θ)`.
- `Papers.arxiv_2305_04630.globalCost`: Global cost `L(θ) = (1 / N) ∑_{i=1}^N f_i(θ)`.
- `Papers.arxiv_2305_04630.optimalValue`, `Papers.arxiv_2305_04630.optimalSet`: Constrained
  minimum value `L* = inf_{θ ∈ Θ} L(θ)` and optimal solution set `Θ* = {θ ∈ Θ | L(θ) = L*}`.
- `Papers.arxiv_2305_04630.polyakStepSize`: Diminishing step size `η(k) = η_c / √(k + 1)`.
- `Papers.arxiv_2305_04630.normalizedChannel`: Normalized WMAC channel weights
  `h_i(k) = α_i(k) / ∑_{j=1}^N α_j(k)`.
- `Papers.arxiv_2305_04630.fedCotaLocalUpdate`, `Papers.arxiv_2305_04630.fedCotaLocalWeight`,
  `Papers.arxiv_2305_04630.fedCotaServerReceivedParam`,
  `Papers.arxiv_2305_04630.fedCotaServerReceivedWeight`, `Papers.arxiv_2305_04630.fedCotaStep`,
  `Papers.arxiv_2305_04630.fedCotaIterate`: Algorithm 1 (FedCOTA) local gradient updates, WMAC
  superposition reception, server projection step, and random iterate sequence `θ(k, ω)`.
- `Papers.arxiv_2305_04630.wmac_superposition_nonidentifiable`: Non-identifiability / privacy of
  individual agent updates from the superimposed WMAC server observations.

## Source correspondence

- : `empiricalLocalCost`, `empiricalLocalCost_def`.
- : `globalCost`, `globalCost_def`, `globalCost_apply`.
- : `optimalValue`, `optimalSet`, `mem_optimalSet_iff`,
  `exists_mem_optimalSet`.
- , : `polyakStepSize`, `polyakStepSize_def`,
  `polyakStepSize_pos`, `polyakStepSize_strictAnti`, `tendsto_polyakStepSize_zero`,
  `not_summable_polyakStepSize`, `tendsto_sum_polyakStepSize_atTop`.
- : `wmac_superposition_nonidentifiable`.
- , , ,
  , , ,
  : `normalizedChannel`, `sum_normalizedChannel_eq_one`,
  `fedCotaLocalUpdate`, `fedCotaLocalWeight`, `fedCotaServerReceivedParam`,
  `fedCotaServerReceivedWeight`, `fedCotaStep`, `fedCotaStep_eq_weighted_sum`,
  `fedCotaIterate`, `fedCotaIterate_mem`, `measurable_fedCotaIterate`,
  `fedCotaIterate_indep_normalizedChannel`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2305_04630

section CostFunctions

variable {m N : ℕ}

/-- Empirical local cost function `f_i(θ) = (1 / |D_i|) ∑_{n} L_i(d_i^n, θ)` of an agent holding
a finite local dataset `D : Fin nSamples → Data`. -/
noncomputable def empiricalLocalCost {Data : Type*} {nSamples : ℕ} (D : Fin nSamples → Data)
    (loss : Data → EuclideanSpace ℝ (Fin m) → ℝ) (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / (nSamples : ℝ)) * ∑ n : Fin nSamples, loss (D n) θ

/-- Definitional unfolding of `empiricalLocalCost`. -/
theorem empiricalLocalCost_def {Data : Type*} {nSamples : ℕ} (D : Fin nSamples → Data)
    (loss : Data → EuclideanSpace ℝ (Fin m) → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    empiricalLocalCost D loss θ = (1 / (nSamples : ℝ)) * ∑ n : Fin nSamples, loss (D n) θ :=
  rfl

/-- Global federated cost function `L(θ) = (1 / N) ∑_{i=1}^N f_i(θ)` averaging the local cost
functions `f_i` across `N` agents. -/
noncomputable def globalCost (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, f i θ

/-- Definitional equality for `globalCost`. -/
theorem globalCost_def (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) :
    globalCost f = fun θ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f i θ :=
  rfl

/-- Evaluation of `globalCost` at a parameter vector `θ`. -/
@[simp]
theorem globalCost_apply (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    globalCost f θ = (1 / (N : ℝ)) * ∑ i : Fin N, f i θ :=
  rfl

/-- Optimal objective value `L* = inf_{θ ∈ Θ} L(θ)` of the constrained federated problem. -/
noncomputable def optimalValue (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) : ℝ :=
  sInf (globalCost f '' Θ)

/-- Definitional unfolding of `optimalValue`. -/
theorem optimalValue_def (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) :
    optimalValue Θ f = sInf (globalCost f '' Θ) :=
  rfl

/-- Set of constrained optimal solutions `Θ* = {θ ∈ Θ | L(θ) = L*}`. -/
def optimalSet (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {θ ∈ Θ | globalCost f θ = optimalValue Θ f}

/-- Membership characterization for `optimalSet`. -/
@[simp]
theorem mem_optimalSet_iff {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} {θ : EuclideanSpace ℝ (Fin m)} :
    θ ∈ optimalSet Θ f ↔ θ ∈ Θ ∧ globalCost f θ = optimalValue Θ f :=
  Iff.rfl

/-- Every point in `optimalSet Θ f` belongs to the constraint set `Θ`. -/
theorem optimalSet_subset {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} :
    optimalSet Θ f ⊆ Θ :=
  fun _ hθ ↦ hθ.1

private theorem continuousOn_globalCost {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} (hcont : ∀ i : Fin N, ContinuousOn (f i) Θ) :
    ContinuousOn (globalCost f) Θ := by
  rw [globalCost_def]
  refine continuousOn_const.mul ?_
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s _ ih =>
      simp only [Finset.sum_insert ‹a ∉ s›]
      exact (hcont a).add ih

/-- For any `θ* ∈ optimalSet Θ f` and any feasible `θ ∈ Θ`, `L(θ*) ≤ L(θ)`. -/
theorem globalCost_le_of_mem_optimalSet {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} (hcomp : IsCompact Θ)
    (hcont : ∀ i : Fin N, ContinuousOn (f i) Θ) {θ_star θ : EuclideanSpace ℝ (Fin m)}
    (hstar : θ_star ∈ optimalSet Θ f) (hθ : θ ∈ Θ) :
    globalCost f θ_star ≤ globalCost f θ := by
  have hcontL := continuousOn_globalCost hcont
  have hbdd : BddBelow (globalCost f '' Θ) := (hcomp.image_of_continuousOn hcontL).bddBelow
  rw [hstar.2, optimalValue_def]
  exact csInf_le hbdd ⟨θ, hθ, rfl⟩

/-- Under compactness of nonempty `Θ` and continuity of the local cost functions, the constrained
optimal set `optimalSet Θ f` is nonempty. -/
theorem exists_mem_optimalSet {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} (hne : Θ.Nonempty) (hcomp : IsCompact Θ)
    (hcont : ∀ i : Fin N, ContinuousOn (f i) Θ) :
    ∃ θ_star, θ_star ∈ optimalSet Θ f := by
  have hcontL := continuousOn_globalCost hcont
  obtain ⟨θ_star, hmem, hmin⟩ := hcomp.exists_isMinOn hne hcontL
  refine ⟨θ_star, hmem, ?_⟩
  rw [optimalValue_def]
  apply le_antisymm
  · exact le_csInf (hne.image _) (by rintro _ ⟨θ, hθ, rfl⟩; exact hmin hθ)
  · exact csInf_le (hcomp.image_of_continuousOn hcontL).bddBelow ⟨θ_star, hmem, rfl⟩

end CostFunctions

section StepSize

/-- Diminishing step-size schedule `η(k) = η_c / √(k + 1)` from Assumption 3. -/
noncomputable def polyakStepSize (η_c : ℝ) (k : ℕ) : ℝ :=
  η_c / Real.sqrt ((k : ℝ) + 1)

/-- Definitional unfolding of `polyakStepSize`. -/
theorem polyakStepSize_def (η_c : ℝ) (k : ℕ) :
    polyakStepSize η_c k = η_c / Real.sqrt ((k : ℝ) + 1) :=
  rfl

/-- Positivity of `polyakStepSize η_c k` whenever `0 < η_c`. -/
theorem polyakStepSize_pos {η_c : ℝ} (hη : 0 < η_c) (k : ℕ) :
    0 < polyakStepSize η_c k := by
  rw [polyakStepSize_def]
  exact div_pos hη (Real.sqrt_pos.mpr (by positivity))

/-- Nonnegativity of `polyakStepSize η_c k` whenever `0 ≤ η_c`. -/
theorem polyakStepSize_nonneg {η_c : ℝ} (hη : 0 ≤ η_c) (k : ℕ) :
    0 ≤ polyakStepSize η_c k := by
  rw [polyakStepSize_def]
  exact div_nonneg hη (Real.sqrt_nonneg _)

/-- For `0 < η_c`, `polyakStepSize η_c` is strictly decreasing in `k`. -/
theorem polyakStepSize_strictAnti {η_c : ℝ} (hη : 0 < η_c) :
    StrictAnti (polyakStepSize η_c) := by
  intro a b hab
  simp only [polyakStepSize_def]
  refine div_lt_div_of_pos_left hη (Real.sqrt_pos.mpr (by positivity)) ?_
  exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hab)

/-- For `0 ≤ η_c`, `polyakStepSize η_c` is antitone in `k`. -/
theorem polyakStepSize_antitone {η_c : ℝ} (hη : 0 ≤ η_c) :
    Antitone (polyakStepSize η_c) := by
  rcases eq_or_lt_of_le hη with rfl | hpos
  · intro _ _ _; simp [polyakStepSize_def]
  · exact (polyakStepSize_strictAnti hpos).antitone

/-- `polyakStepSize η_c k` converges to `0` as `k → ∞` for every `η_c : ℝ`. -/
theorem tendsto_polyakStepSize_zero (η_c : ℝ) :
    Tendsto (polyakStepSize η_c) atTop (nhds 0) := by
  have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hinv : Tendsto (fun k : ℕ ↦ (Real.sqrt ((k : ℝ) + 1))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hmul : Tendsto (fun k : ℕ ↦ η_c * (Real.sqrt ((k : ℝ) + 1))⁻¹) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hinv
  have heq : polyakStepSize η_c = fun k : ℕ ↦ η_c * (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    ext k
    exact div_eq_mul_inv _ _
  rwa [heq]

private lemma inv_nat_add_one_le_inv_sqrt_add_one (k : ℕ) :
    ((k : ℝ) + 1)⁻¹ ≤ (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsq : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
    calc Real.sqrt ((k : ℝ) + 1)
        ≤ Real.sqrt (((k : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (k : ℝ) + 1 := Real.sqrt_sq (by positivity)
  exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsq

/-- For `0 < η_c`, the series `∑_{k=0}^∞ η(k)` is not summable. -/
theorem not_summable_polyakStepSize {η_c : ℝ} (hη : 0 < η_c) :
    ¬ Summable (polyakStepSize η_c) := by
  intro hsum
  have hshift : ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    rw [summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1]
    exact Real.not_summable_one_div_natCast
  have hharm : ¬ Summable (fun k : ℕ ↦ η_c * ((k : ℝ) + 1)⁻¹) := by
    rw [summable_mul_left_iff hη.ne']
    simpa [one_div, Nat.cast_add, Nat.cast_one] using hshift
  refine hharm (Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum)
  rw [polyakStepSize_def, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_nat_add_one_le_inv_sqrt_add_one k) hη.le

/-- For `0 < η_c`, the partial sums `∑_{t=0}^{k-1} η(t)` diverge to `+∞`. -/
theorem tendsto_sum_polyakStepSize_atTop {η_c : ℝ} (hη : 0 < η_c) :
    Tendsto (fun k : ℕ ↦ ∑ t ∈ Finset.range k, polyakStepSize η_c t) atTop atTop := by
  have hmono : Monotone (fun k : ℕ ↦ ∑ t ∈ Finset.range k, polyakStepSize η_c t) :=
    fun a b hab ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      fun t _ _ ↦ polyakStepSize_nonneg hη.le t
  refine tendsto_atTop_atTop_of_monotone hmono fun B ↦ ?_
  by_contra! hle
  exact not_summable_polyakStepSize hη
    (summable_of_sum_range_le (fun t ↦ polyakStepSize_nonneg hη.le t) fun n ↦ (hle n).le)

end StepSize

section ChannelAndFedCOTA

variable {m N : ℕ}

/-- Normalized wireless channel coefficient `h_i(k) = α_i(k) / ∑_{j=1}^N α_j(k)`. -/
noncomputable def normalizedChannel (α : Fin N → ℝ) (i : Fin N) : ℝ :=
  α i / ∑ j : Fin N, α j

/-- Definitional unfolding of `normalizedChannel`. -/
theorem normalizedChannel_def (α : Fin N → ℝ) (i : Fin N) :
    normalizedChannel α i = α i / ∑ j : Fin N, α j :=
  rfl

/-- Positivity of `normalizedChannel α i` when all channel gains `α j` are positive. -/
theorem normalizedChannel_pos {α : Fin N → ℝ} (hα : ∀ j : Fin N, 0 < α j) (i : Fin N) :
    0 < normalizedChannel α i := by
  have : Nonempty (Fin N) := ⟨i⟩
  rw [normalizedChannel_def]
  exact div_pos (hα i) (Finset.sum_pos (fun j _ ↦ hα j) Finset.univ_nonempty)

/-- Nonnegativity of `normalizedChannel α i` when all channel gains `α j` are positive. -/
theorem normalizedChannel_nonneg {α : Fin N → ℝ} (hα : ∀ j : Fin N, 0 < α j) (i : Fin N) :
    0 ≤ normalizedChannel α i :=
  (normalizedChannel_pos hα i).le

/-- The normalized channel coefficients sum to `1` across all `N` agents. -/
@[simp]
theorem sum_normalizedChannel_eq_one {α : Fin N → ℝ} (hα : ∀ j : Fin N, 0 < α j) [NeZero N] :
    ∑ i : Fin N, normalizedChannel α i = 1 := by
  have hsum_pos : 0 < ∑ j : Fin N, α j :=
    Finset.sum_pos (fun j _ ↦ hα j) Finset.univ_nonempty
  simp only [normalizedChannel_def, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

/-- Each normalized channel coefficient is at most `1`. -/
theorem normalizedChannel_le_one {α : Fin N → ℝ} (hα : ∀ j : Fin N, 0 < α j) (i : Fin N) :
    normalizedChannel α i ≤ 1 := by
  have : Nonempty (Fin N) := ⟨i⟩
  rw [normalizedChannel_def, div_le_one (Finset.sum_pos (fun j _ ↦ hα j) Finset.univ_nonempty)]
  exact Finset.single_le_sum (fun j _ ↦ (hα j).le) (Finset.mem_univ i)

/-- Measurability of the normalized channel map `ω ↦ normalizedChannel (fun j ↦ α j ω) i`. -/
theorem measurable_normalizedChannel {Ω : Type*} [MeasurableSpace Ω] {α : Fin N → Ω → ℝ}
    (hmeas : ∀ j : Fin N, Measurable (α j)) (i : Fin N) :
    Measurable (fun ω ↦ normalizedChannel (fun j ↦ α j ω) i) :=
  (hmeas i).div (Finset.measurable_sum _ fun j _ ↦ hmeas j)

/-- Local gradient step `θ_i(k) = θ(k) - η(k) ∇ f_i(θ(k))` performed by agent `i` at round `k`. -/
noncomputable def fedCotaLocalUpdate (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (η : ℝ) (θ : EuclideanSpace ℝ (Fin m)) (i : Fin N) : EuclideanSpace ℝ (Fin m) :=
  θ - η • gradient (f i) θ

/-- Definitional unfolding of `fedCotaLocalUpdate`. -/
theorem fedCotaLocalUpdate_def (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (η : ℝ) (θ : EuclideanSpace ℝ (Fin m)) (i : Fin N) :
    fedCotaLocalUpdate f η θ i = θ - η • gradient (f i) θ :=
  rfl

/-- Constant normalization pilot `ϱ_i(k) = 1` transmitted by each agent. -/
def fedCotaLocalWeight (_i : Fin N) : ℝ :=
  1

/-- Definitional unfolding of `fedCotaLocalWeight`. -/
@[simp]
theorem fedCotaLocalWeight_def (i : Fin N) :
    fedCotaLocalWeight i = 1 :=
  rfl

/-- Over-the-air superimposed parameter vector `θ^{rec}(k) = ∑_{i=1}^N α_i(k) θ_i(k)` received at
the server. -/
noncomputable def fedCotaServerReceivedParam (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (α : Fin N → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ∑ i : Fin N, α i • fedCotaLocalUpdate f η θ i

/-- Definitional unfolding of `fedCotaServerReceivedParam`. -/
theorem fedCotaServerReceivedParam_def (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (α : Fin N → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    fedCotaServerReceivedParam f α η θ = ∑ i : Fin N, α i • fedCotaLocalUpdate f η θ i :=
  rfl

/-- Over-the-air superimposed pilot weight `ϱ^{rec}(k) = ∑_{i=1}^N α_i(k) ϱ_i(k)` received at the
server. -/
def fedCotaServerReceivedWeight (α : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, α i * fedCotaLocalWeight i

/-- Definitional unfolding of `fedCotaServerReceivedWeight`. -/
@[simp]
theorem fedCotaServerReceivedWeight_def (α : Fin N → ℝ) :
    fedCotaServerReceivedWeight α = ∑ i : Fin N, α i := by
  simp [fedCotaServerReceivedWeight, fedCotaLocalWeight]

/-- Single communication round of FedCOTA:
`θ(k+1) = P_Θ(θ^{rec}(k) / ϱ^{rec}(k))`. -/
noncomputable def fedCotaStep (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (α : Fin N → ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  GameTheory.hilbertProjection Θ hne hcomp hconv
    ((fedCotaServerReceivedWeight α)⁻¹ • fedCotaServerReceivedParam f α η θ)

/-- Definitional unfolding of `fedCotaStep`. -/
theorem fedCotaStep_def (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (α : Fin N → ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    fedCotaStep Θ hne hcomp hconv f α η θ =
      GameTheory.hilbertProjection Θ hne hcomp hconv
        ((fedCotaServerReceivedWeight α)⁻¹ • fedCotaServerReceivedParam f α η θ) :=
  rfl

/-- Algebraic equivalence rewriting the server update in terms of the
normalized channel weights `h_i(k)`: `θ(k+1) = P_Θ(∑_{i=1}^N h_i(k) θ_i(k))`. -/
theorem fedCotaStep_eq_weighted_sum (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (α : Fin N → ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    fedCotaStep Θ hne hcomp hconv f α η θ =
      GameTheory.hilbertProjection Θ hne hcomp hconv
        (∑ i : Fin N, normalizedChannel α i • fedCotaLocalUpdate f η θ i) := by
  rw [fedCotaStep_def, fedCotaServerReceivedWeight_def, fedCotaServerReceivedParam_def,
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [normalizedChannel_def, div_eq_inv_mul, mul_smul]

/-- The output of `fedCotaStep` always lies in the constraint set `Θ`. -/
theorem fedCotaStep_mem (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (α : Fin N → ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    fedCotaStep Θ hne hcomp hconv f α η θ ∈ Θ :=
  GameTheory.hilbertProjection_mem Θ hne hcomp hconv _

/-- Random iterate sequence `θ(k, ω)` generated by Algorithm 1 (FedCOTA) starting from `θ_0 ∈ Θ`
with step-size constant `η_c` and time-varying wireless channel gains `α_i(k, ω)`. -/
noncomputable def fedCotaIterate (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (η_c : ℝ)
    {Ω : Type*} (α : ℕ → Fin N → Ω → ℝ) (θ_0 : EuclideanSpace ℝ (Fin m)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin m)
  | 0, _ => θ_0
  | k + 1, ω =>
      fedCotaStep Θ hne hcomp hconv f (fun i ↦ α k i ω) (polyakStepSize η_c k)
        (fedCotaIterate Θ hne hcomp hconv f η_c α θ_0 k ω)

/-- Initial iterate `θ(0, ω) = θ_0`. -/
@[simp]
theorem fedCotaIterate_zero (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (η_c : ℝ)
    {Ω : Type*} (α : ℕ → Fin N → Ω → ℝ) (θ_0 : EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    fedCotaIterate Θ hne hcomp hconv f η_c α θ_0 0 ω = θ_0 :=
  rfl

/-- Recursive step `θ(k+1, ω) = fedCotaStep ... (θ(k, ω))` of FedCOTA. -/
@[simp]
theorem fedCotaIterate_succ (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (η_c : ℝ)
    {Ω : Type*} (α : ℕ → Fin N → Ω → ℝ) (θ_0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) (ω : Ω) :
    fedCotaIterate Θ hne hcomp hconv f η_c α θ_0 (k + 1) ω =
      fedCotaStep Θ hne hcomp hconv f (fun i ↦ α k i ω) (polyakStepSize η_c k)
        (fedCotaIterate Θ hne hcomp hconv f η_c α θ_0 k ω) :=
  rfl

/-- Every iterate `θ(k, ω)` belongs to `Θ` whenever `θ_0 ∈ Θ`. -/
theorem fedCotaIterate_mem (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (η_c : ℝ)
    {Ω : Type*} (α : ℕ → Fin N → Ω → ℝ) {θ_0 : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ_0 ∈ Θ)
    (k : ℕ) (ω : Ω) :
    fedCotaIterate Θ hne hcomp hconv f η_c α θ_0 k ω ∈ Θ := by
  induction k with
  | zero => exact hθ₀
  | succ k _ => exact fedCotaStep_mem Θ hne hcomp hconv _ _ _ _

/-- Continuity of `gradient (f i)` when `f i` is `C^1`. -/
private theorem continuous_gradient_of_contDiff {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp
    (hf.continuous_fderiv one_ne_zero)

private theorem measurable_fedCotaStep_of_measurable
    [MeasurableSpace (EuclideanSpace ℝ (Fin m))] [BorelSpace (EuclideanSpace ℝ (Fin m))]
    (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} (hf : ∀ i : Fin N, ContDiff ℝ 1 (f i))
    (η : ℝ) {X : Type*} [MeasurableSpace X]
    {αx : Fin N → X → ℝ} (hα : ∀ i : Fin N, Measurable (αx i))
    {θx : X → EuclideanSpace ℝ (Fin m)} (hθ : Measurable θx) :
    Measurable (fun x ↦ fedCotaStep Θ hne hcomp hconv f (fun i ↦ αx i x) η (θx x)) := by
  have hproj : Measurable (GameTheory.hilbertProjection Θ hne hcomp hconv) :=
    (GameTheory.continuous_hilbertProjection Θ hne hcomp hconv).measurable
  have hnum : Measurable (fun x ↦
      fedCotaServerReceivedParam f (fun i ↦ αx i x) η (θx x)) := by
    simp only [fedCotaServerReceivedParam_def, fedCotaLocalUpdate_def]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    have hg : Measurable (fun x ↦ gradient (f i) (θx x)) :=
      (continuous_gradient_of_contDiff (hf i)).measurable.comp hθ
    exact (hα i).smul (hθ.sub (hg.const_smul η))
  have hden : Measurable (fun x ↦ (fedCotaServerReceivedWeight (fun i ↦ αx i x))⁻¹) := by
    simp only [fedCotaServerReceivedWeight_def]
    exact (Finset.measurable_sum _ fun i _ ↦ hα i).inv
  exact hproj.comp (hden.smul hnum)

/-- Measurability of `fedCotaIterate` at every step `k` when each `f i` is `C^1` and each
channel process `α t i` is measurable. -/
theorem measurable_fedCotaIterate
    [MeasurableSpace (EuclideanSpace ℝ (Fin m))] [BorelSpace (EuclideanSpace ℝ (Fin m))]
    (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} (hf : ∀ i : Fin N, ContDiff ℝ 1 (f i))
    (η_c : ℝ) {Ω : Type*} [MeasurableSpace Ω] {α : ℕ → Fin N → Ω → ℝ}
    (hmeas : ∀ t : ℕ, ∀ i : Fin N, Measurable (α t i)) (θ_0 : EuclideanSpace ℝ (Fin m))
    (k : ℕ) :
    Measurable (fedCotaIterate Θ hne hcomp hconv f η_c α θ_0 k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
      exact measurable_fedCotaStep_of_measurable Θ hne hcomp hconv hf (polyakStepSize η_c k)
        (fun i ↦ hmeas k i) ih

private noncomputable def fedCotaPastPrefix (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (η_c : ℝ) (θ_0 : EuclideanSpace ℝ (Fin m)) :
    (k : ℕ) → (Fin k × Fin N → ℝ) → EuclideanSpace ℝ (Fin m)
  | 0, _ => θ_0
  | k + 1, history =>
      fedCotaStep Θ hne hcomp hconv f (fun i ↦ history (Fin.last k, i)) (polyakStepSize η_c k)
        (fedCotaPastPrefix Θ hne hcomp hconv f η_c θ_0 k
          fun p ↦ history (p.1.castSucc, p.2))

private theorem measurable_fedCotaPastPrefix
    [MeasurableSpace (EuclideanSpace ℝ (Fin m))] [BorelSpace (EuclideanSpace ℝ (Fin m))]
    (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} (hf : ∀ i : Fin N, ContDiff ℝ 1 (f i))
    (η_c : ℝ) (θ_0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    Measurable (fedCotaPastPrefix Θ hne hcomp hconv f η_c θ_0 k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
      have hhist : Measurable (fun hist : Fin (k + 1) × Fin N → ℝ ↦
          fedCotaPastPrefix Θ hne hcomp hconv f η_c θ_0 k
            fun p ↦ hist (p.1.castSucc, p.2)) :=
        ih.comp (Measurable.of_eval fun p ↦ measurable_pi_apply (p.1.castSucc, p.2))
      exact measurable_fedCotaStep_of_measurable Θ hne hcomp hconv hf (polyakStepSize η_c k)
        (fun i ↦ measurable_pi_apply (Fin.last k, i)) hhist

private theorem fedCotaIterate_eq_pastPrefix (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    (f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (η_c : ℝ)
    {Ω : Type*} (α : ℕ → Fin N → Ω → ℝ) (θ_0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) (ω : Ω) :
    fedCotaIterate Θ hne hcomp hconv f η_c α θ_0 k ω =
      fedCotaPastPrefix Θ hne hcomp hconv f η_c θ_0 k
        (fun p : Fin k × Fin N ↦ α p.1.val p.2 ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [fedCotaIterate_succ, fedCotaPastPrefix, Fin.val_last, Fin.val_castSucc]
      rw [ih]

/-- At step `k`, the iterate `θ(k)` depends only on channel realizations `{α_j(t) | t < k}` and is
therefore statistically independent of the round-`k` normalized channel weight `h_i(k)`. -/
theorem fedCotaIterate_indep_normalizedChannel
    [MeasurableSpace (EuclideanSpace ℝ (Fin m))] [BorelSpace (EuclideanSpace ℝ (Fin m))]
    (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} (hf : ∀ i : Fin N, ContDiff ℝ 1 (f i))
    (η_c : ℝ) {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {α : ℕ → Fin N → Ω → ℝ}
    (hindep : iIndepFun (fun p : ℕ × Fin N ↦ α p.1 p.2) ℙ)
    (hmeas : ∀ t : ℕ, ∀ i : Fin N, Measurable (α t i))
    (θ_0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) (i : Fin N) :
    IndepFun (fedCotaIterate Θ hne hcomp hconv f η_c α θ_0 k)
      (fun ω ↦ normalizedChannel (fun j ↦ α k j ω) i) ℙ := by
  let S : Finset (ℕ × Fin N) := Finset.Iio k ×ˢ Finset.univ
  let T : Finset (ℕ × Fin N) := {k} ×ˢ Finset.univ
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    simp only [S, T, Finset.mem_product, Finset.mem_Iio, Finset.mem_singleton] at hpS hpT
    omega
  have hblock : IndepFun (fun ω (p : S) ↦ α p.1.1 p.1.2 ω)
      (fun ω (q : T) ↦ α q.1.1 q.1.2 ω) ℙ :=
    hindep.indepFun_finset S T hdisj (fun p ↦ hmeas p.1 p.2)
  let φ : (S → ℝ) → EuclideanSpace ℝ (Fin m) := fun g ↦
    fedCotaPastPrefix Θ hne hcomp hconv f η_c θ_0 k
      fun p : Fin k × Fin N ↦ g ⟨(p.1.val, p.2),
        Finset.mem_product.mpr ⟨Finset.mem_Iio.mpr p.1.isLt, Finset.mem_univ _⟩⟩
  let ψ : (T → ℝ) → ℝ := fun g ↦
    normalizedChannel (fun j : Fin N ↦ g ⟨(k, j),
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self k, Finset.mem_univ j⟩⟩) i
  have hφ : Measurable φ :=
    (measurable_fedCotaPastPrefix Θ hne hcomp hconv hf η_c θ_0 k).comp
      (Measurable.of_eval fun p ↦ measurable_pi_apply _)
  have hψ : Measurable ψ := by
    simp only [ψ, normalizedChannel_def]
    exact (measurable_pi_apply _).div (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply _)
  have hindep_comp := hblock.comp hφ hψ
  have heq₁ : (φ ∘ fun ω (p : S) ↦ α p.1.1 p.1.2 ω) =
      fedCotaIterate Θ hne hcomp hconv f η_c α θ_0 k := by
    funext ω
    exact (fedCotaIterate_eq_pastPrefix Θ hne hcomp hconv f η_c α θ_0 k ω).symm
  have heq₂ : (ψ ∘ fun ω (q : T) ↦ α q.1.1 q.1.2 ω) =
      fun ω ↦ normalizedChannel (fun j ↦ α k j ω) i := rfl
  rwa [heq₁, heq₂] at hindep_comp

/-- Non-identifiability / privacy of the unknown-weight WMAC superposition: when `2 ≤ N`, for
any positive channel gains `α`, any local updates
`s`, and any prescribed alternative vector `s₀'`, there exist positive channel gains `α'` and local
updates `s'` with `s' ⟨0, _⟩ = s₀'` that produce the exact same superimposed parameter vector
`∑ i, α'_i s'_i` and superimposed pilot weight `ϱ^{rec}` at the server. -/
theorem wmac_superposition_nonidentifiable (hN : 2 ≤ N)
    {α : Fin N → ℝ} (hα : ∀ i : Fin N, 0 < α i)
    (s : Fin N → EuclideanSpace ℝ (Fin m))
    (s₀' : EuclideanSpace ℝ (Fin m)) :
    ∃ (α' : Fin N → ℝ) (s' : Fin N → EuclideanSpace ℝ (Fin m)),
      (∀ i : Fin N, 0 < α' i) ∧
        s' ⟨0, by omega⟩ = s₀' ∧
        ∑ i : Fin N, α' i • s' i = ∑ i : Fin N, α i • s i ∧
        fedCotaServerReceivedWeight α' = fedCotaServerReceivedWeight α := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    simp [i₀, i₁, Fin.ext_iff]
  let s' : Fin N → EuclideanSpace ℝ (Fin m) :=
    Function.update (Function.update s i₀ s₀') i₁
      (s i₁ + (α i₀ / α i₁) • (s i₀ - s₀'))
  refine ⟨α, s', hα, ?_, ?_, rfl⟩
  · simp [s', i₀, hi01]
  · have hsum_s' :
        ∑ i : Fin N, α i • s' i =
          α i₀ • s' i₀ +
            (α i₁ • s' i₁ + ∑ i ∈ (Finset.univ.erase i₀).erase i₁, α i • s' i) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ α i • s' i) (Finset.mem_univ i₀)]
      congr 1
      exact (Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ α i • s' i)
        (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩)).symm
    have hsum_s :
        ∑ i : Fin N, α i • s i =
          α i₀ • s i₀ +
            (α i₁ • s i₁ + ∑ i ∈ (Finset.univ.erase i₀).erase i₁, α i • s i) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ α i • s i) (Finset.mem_univ i₀)]
      congr 1
      exact (Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ α i • s i)
        (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩)).symm
    have hrest :
        ∑ i ∈ (Finset.univ.erase i₀).erase i₁, α i • s' i =
          ∑ i ∈ (Finset.univ.erase i₀).erase i₁, α i • s i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [s', hi1, hi0]
    have hs'0 : s' i₀ = s₀' := by simp [s', hi01]
    have hs'1 : s' i₁ = s i₁ + (α i₀ / α i₁) • (s i₀ - s₀') := by simp [s']
    have hcancel : α i₁ * (α i₀ / α i₁) = α i₀ := mul_div_cancel₀ _ (hα i₁).ne'
    rw [hsum_s', hsum_s, hrest, hs'0, hs'1, smul_add, smul_smul, hcancel]
    module

end ChannelAndFedCOTA

end Papers.arxiv_2305_04630
