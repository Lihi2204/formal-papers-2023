module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Khodabandehlou, Christian Maes,
   Karel Netočný, "On the Poisson equation for nonreversible Markov jump processes",
   arXiv:2310.19219 (v1), https://arxiv.org/abs/2310.19219, DOI:
   https://doi.org/10.1063/5.0184909. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2310_19219.SetupAndGenerator
public import TauCeti.Probability.Renewal.Count

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Kernel.Matrix.Basic
import TauCeti.Probability.Process.MarkovChain
import TauCeti.Probability.Renewal.Basic
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Markov Jump Process, Stopping Time, Stopped Accumulation, and Boundary Poisson Equations

This module constructs the uniformized continuous-time Markov jump process associated with an
irreducible finite-state rate kernel `k : K → K → ℝ` on a concrete probability space, and proves
the semigroup expectation formula, survival identities and exponential tightness of the escape time
from `H ⊆ K`, the semigroup integral representation of the stopped accumulation, and unique
solvability of both the stopped and general boundary-value Poisson equations.

All results are proved under standard Lean axioms.

## Main declarations

- `JumpState`, `JumpSampleSpace`, `jumpProcessLaw`, `jumpProcess`, `ae_jumpProcess_zero`,
  `integral_jumpProcess_eq_generatorSemigroup`: uniformized jump process and semigroup expectation.
- `stoppedRates`, `stoppedGenerator`, `stoppedSemigroup`, `exists_exp_decay_stoppedSemigroup`:
  stopped rates, generator, semigroup, and uniform exponential decay.
- `escapeTime`, `escapeTimeReal`, `stoppedJumpProcess`, `prob_escapeTime_gt_eq_stoppedSemigroup`,
  `prob_escapeTime_gt_eq_prob_stoppedJumpProcess_mem`, `exists_exp_decay_prob_escapeTime_gt`,
  `ae_escapeTime_lt_top`: escape time, stopped process, survival identity, and tightness.
- `pathAccumulation`, `stoppedAccumulation`, `stoppedAccumulation_eq_integral_stoppedSemigroup`,
  `stoppedGenerator_mulVec_stoppedAccumulation`, `applyGenerator_stoppedAccumulation_add_eq_zero`,
  `eq_stoppedAccumulation_of_poisson`, `IsBoundaryPoissonSolution`,
  `existsUnique_isBoundaryPoissonSolution`: stopped accumulation and boundary Poisson equations.

## Source correspondence

`version1.tex` (`arXiv:2310.19219v1`):
- Section II, `\label{mar}`, `\eqref{Lsemi}` (lines 377–380): `jumpProcessLaw`, `jumpProcess`,
  `ae_jumpProcess_zero`, `integral_jumpProcess_eq_generatorSemigroup`.
- Section III, `\label{poisson}`, `\eqref{genp}` (lines 384–388): `IsBoundaryPoissonSolution`,
  `existsUnique_isBoundaryPoissonSolution`.
- Section III.B, `\label{sae}`, `\eqref{accum}`, `\eqref{tauH}`, `\eqref{rate-mod}` (lines 407–463):
  `escapeTime`, `escapeTimeReal`, `pathAccumulation`, `stoppedAccumulation`, `stoppedJumpProcess`,
  `stoppedRates`, `stoppedGenerator`, `stoppedSemigroup`, `prob_escapeTime_gt_eq_stoppedSemigroup`,
  `prob_escapeTime_gt_eq_prob_stoppedJumpProcess_mem`, `exists_exp_decay_prob_escapeTime_gt`,
  `stoppedAccumulation_eq_integral_stoppedSemigroup`, `eq_stoppedAccumulation_of_poisson`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2310_19219

/-! ### 1. State wrapper, sample space, and uniformized jump process -/

section JumpProcessSetup

/-- Discrete-measurable wrapper around a state space `K`. -/
structure JumpState (K : Type*) where
  /-- Constructor wrapping a state `x : K` into `JumpState K`. -/
  ofState ::
  /-- Underlying state in `K`. -/
  val : K
deriving DecidableEq

/-- Unapplied definitional expansion of `JumpState.val`. -/
theorem JumpState.val_def (K : Type*) :
    (JumpState.val : JumpState K → K) = fun s ↦ s.val := by rfl
/-- Evaluating `JumpState.val` on `JumpState.ofState x` recovers `x`. -/
@[simp] theorem JumpState.val_ofState {K : Type*} (x : K) :
    (JumpState.ofState x).val = x := by rfl
/-- Eta identity for `JumpState`. -/
@[simp] theorem JumpState.ofState_val {K : Type*} (s : JumpState K) :
    JumpState.ofState s.val = s := by cases s; rfl
/-- Extensionality for `JumpState`. -/
@[ext] theorem JumpState.ext {K : Type*} {s t : JumpState K} (h : s.val = t.val) : s = t := by
  cases s; cases t; simp_all

/-- Canonical equivalence between `JumpState K` and `K`. -/
def JumpState.equiv (K : Type*) : JumpState K ≃ K :=
  ⟨JumpState.val, JumpState.ofState, fun s ↦ by cases s; rfl, fun _ ↦ rfl⟩
/-- Definitional expansion of `JumpState.equiv`. -/
theorem JumpState.equiv_def (K : Type*) : JumpState.equiv K =
    ⟨JumpState.val, JumpState.ofState, fun s ↦ by cases s; rfl, fun _ ↦ rfl⟩ := by rfl
/-- Forward evaluation of `JumpState.equiv`. -/
@[simp, grind =] theorem JumpState.equiv_apply {K : Type*} (s : JumpState K) :
    JumpState.equiv K s = s.val := by rfl
/-- Inverse evaluation of `JumpState.equiv`. -/
@[simp, grind =] theorem JumpState.equiv_symm_apply {K : Type*} (x : K) :
    (JumpState.equiv K).symm x = JumpState.ofState x := by rfl

/-- Discrete `MeasurableSpace` instance `⊤` on `JumpState K`. -/
instance instMeasurableSpaceJumpState (K : Type*) : MeasurableSpace (JumpState K) := ⊤
/-- Every set in `JumpState K` is measurable. -/
instance instDiscreteMeasurableSpaceJumpState (K : Type*) :
    DiscreteMeasurableSpace (JumpState K) := ⟨fun _ ↦ trivial⟩
/-- `Fintype` instance transferred from `K` to `JumpState K`. -/
instance instFintypeJumpState (K : Type*) [Fintype K] : Fintype (JumpState K) :=
  Fintype.ofEquiv K (JumpState.equiv K).symm
/-- `Nonempty` instance transferred from `K` to `JumpState K`. -/
instance instNonemptyJumpState (K : Type*) [Nonempty K] : Nonempty (JumpState K) :=
  let ⟨x⟩ := ‹Nonempty K›; ⟨JumpState.ofState x⟩

/-- Sample space `(ℕ → JumpState K) × (ℕ → ℝ≥0)` of embedded chain paths and holding clocks. -/
abbrev JumpSampleSpace (K : Type*) : Type _ := (ℕ → JumpState K) × (ℕ → ℝ≥0)

variable {K : Type*}

private noncomputable def unifMatrix [Fintype K] (k : K → K → ℝ) : Matrix K K ℝ := by
  classical exact Matrix.uniformizedChain (backwardGenerator k) (ProbabilityTheory.unifClockRate k)

private lemma departureRate_backwardGenerator_lt_unifClockRate [Fintype K] [DecidableEq K]
    (k : K → K → ℝ) (x : K) :
    Matrix.departureRate (backwardGenerator k) x < ProbabilityTheory.unifClockRate k := by
  rw [Matrix.departureRate_def, ProbabilityTheory.unifClockRate_def]
  have h1 : ∑ j ∈ Finset.univ.erase x, backwardGenerator k x j = ∑ j ∈ Finset.univ.erase x, k x j :=
    Finset.sum_congr rfl fun j hj ↦ backwardGenerator_apply_of_ne (Finset.ne_of_mem_erase hj).symm
  have h2 := ((Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase x) ↦ le_abs_self (k x j)).trans
    (Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg (k x j))).trans
    (Finset.single_le_sum (f := fun i : K ↦ ∑ j : K, |k i j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x))
  linarith

private lemma isStochasticMatrix_unifMatrix [Fintype K] {k : K → K → ℝ}
    (hk : (backwardGenerator k).IsMarkovGenerator) :
    ProbabilityTheory.IsStochasticMatrix (unifMatrix k) := by
  classical
  exact Matrix.isStochasticMatrix_uniformizedChain hk (ProbabilityTheory.unifClockRate_pos k)
    fun x ↦ (departureRate_backwardGenerator_lt_unifClockRate k x).le

private noncomputable def safeUnifMatrix [Fintype K] (k : K → K → ℝ) : Matrix K K ℝ := by
  classical exact if (backwardGenerator k).IsMarkovGenerator then unifMatrix k else 1

private lemma isStochasticMatrix_safeUnifMatrix [Fintype K] (k : K → K → ℝ) :
    ProbabilityTheory.IsStochasticMatrix (safeUnifMatrix k) := by
  classical
  unfold safeUnifMatrix; split_ifs with h
  · exact isStochasticMatrix_unifMatrix h
  · exact ProbabilityTheory.isStochasticMatrix_one

private lemma safeUnifMatrix_eq_unifMatrix [Fintype K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) : safeUnifMatrix k = unifMatrix k := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd (isMarkovGenerator_backwardGenerator hk) h

private noncomputable def safeUnifRowStochastic [Fintype K] [DecidableEq K] (k : K → K → ℝ) :
    Matrix.rowStochastic ℝ≥0 (JumpState K) := by
  refine ⟨Matrix.of fun s t : JumpState K ↦ (safeUnifMatrix k s.val t.val).toNNReal, ?_⟩
  rw [← ProbabilityTheory.isStochasticMatrix_iff_mem_rowStochastic,
    ProbabilityTheory.isStochasticMatrix_iff]
  have hstoch := isStochasticMatrix_safeUnifMatrix k
  refine ⟨fun _ _ ↦ bot_le, fun s ↦ ?_⟩; ext; push_cast
  simpa using (Fintype.sum_equiv (JumpState.equiv K) _ (fun y : K ↦ safeUnifMatrix k s.val y)
    fun t ↦ Real.coe_toNNReal _ (hstoch.nonneg s.val t.val)).trans (hstoch.row_sum s.val)

private noncomputable def unifStepKernel [Fintype K] (k : K → K → ℝ) :
    Kernel (JumpState K) (JumpState K) := by
  classical exact Matrix.rowStochastic.toKernel (safeUnifRowStochastic k)

private instance instIsMarkovKernelUnifStepKernel [Fintype K] (k : K → K → ℝ) :
    IsMarkovKernel (unifStepKernel k) := by classical unfold unifStepKernel; infer_instance

private noncomputable def clockLaw [Fintype K] (k : K → K → ℝ) : Measure (ℕ → ℝ≥0) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure
    (ProbabilityTheory.unifClockRate k)

private instance instIsProbabilityMeasureClockStep [Fintype K] (k : K → K → ℝ) :
    IsProbabilityMeasure
      (TauCeti.Probability.nnrealExpMeasure (ProbabilityTheory.unifClockRate k)) :=
  TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (ProbabilityTheory.unifClockRate_pos k)

private instance instIsProbabilityMeasureClockLaw [Fintype K] (k : K → K → ℝ) :
    IsProbabilityMeasure (clockLaw k) := by unfold clockLaw; infer_instance

/-- Law of the uniformized continuous-time Markov jump process started from `x : K`. -/
noncomputable def jumpProcessLaw [Fintype K] (k : K → K → ℝ) (x : K) :
    Measure (JumpSampleSpace K) :=
  (TauCeti.Probability.markovChainLaw (Measure.dirac (JumpState.ofState x))
    (unifStepKernel k)).prod (clockLaw k)

/-- `jumpProcessLaw k x` is a genuine probability measure on `JumpSampleSpace K`. -/
instance instIsProbabilityMeasureJumpProcessLaw [Fintype K] (k : K → K → ℝ) (x : K) :
    IsProbabilityMeasure (jumpProcessLaw k x) := by
  have : Nonempty (JumpState K) := ⟨JumpState.ofState x⟩; unfold jumpProcessLaw; infer_instance

/-- Uniformized continuous-time Markov jump process evaluated at time `t` on `JumpSampleSpace K`. -/
noncomputable def jumpProcess (_k : K → K → ℝ) (t : ℝ) (ω : JumpSampleSpace K) : K :=
  (ω.1 (TauCeti.Probability.renewalCountNat (fun n (p : JumpSampleSpace K) ↦ p.2 n)
    t.toNNReal ω)).val

/-- Unapplied definitional expansion of `jumpProcess`. -/
theorem jumpProcess_def (k : K → K → ℝ) (t : ℝ) : jumpProcess k t = fun ω : JumpSampleSpace K ↦
    (ω.1 (TauCeti.Probability.renewalCountNat (fun n (p : JumpSampleSpace K) ↦ p.2 n)
      t.toNNReal ω)).val := by rfl

/-- Pointwise evaluation formula for `jumpProcess`. -/
@[simp, grind =] theorem jumpProcess_apply (k : K → K → ℝ) (t : ℝ) (ω : JumpSampleSpace K) :
    jumpProcess k t ω = (ω.1 (TauCeti.Probability.renewalCountNat
      (fun n (p : JumpSampleSpace K) ↦ p.2 n) t.toNNReal ω)).val := by rfl

private lemma iIndepFun_clockLaw [Fintype K] (k : K → K → ℝ) :
    iIndepFun (fun (n : ℕ) (τ : ℕ → ℝ≥0) ↦ τ n) (clockLaw k) := by
  simpa [clockLaw] using ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (ProbabilityTheory.unifClockRate k))
    (X := fun _ : ℕ ↦ (id : ℝ≥0 → ℝ≥0)) (fun _ ↦ measurable_id)

private lemma hasLaw_clockLaw_eval_expMeasure [Fintype K] (k : K → K → ℝ) (n : ℕ) :
    HasLaw (fun τ : ℕ → ℝ≥0 ↦ (τ n : ℝ))
      (ProbabilityTheory.expMeasure (ProbabilityTheory.unifClockRate k)) (clockLaw k) := by
  refine ⟨(measurable_coe_nnreal_real.comp (measurable_pi_apply n)).aemeasurable, ?_⟩
  rw [show (clockLaw k).map (fun τ : ℕ → ℝ≥0 ↦ (τ n : ℝ)) =
      ((clockLaw k).map (fun τ : ℕ → ℝ≥0 ↦ τ n)).map ((↑) : ℝ≥0 → ℝ) by
        rw [Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply n)]; rfl,
    clockLaw, Measure.infinitePi_map_eval _ n, TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hcongr : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[
      ProbabilityTheory.expMeasure (ProbabilityTheory.unifClockRate k)] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (ProbabilityTheory.unifClockRate k)]
      with x hx using Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hcongr, Measure.map_id]

private lemma ae_pos_clockLaw [Fintype K] (k : K → K → ℝ) :
    ∀ᵐ τ ∂(clockLaw k), ∀ n : ℕ, 0 < τ n := by
  rw [ae_all_iff]; intro n; filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
    (hasLaw_clockLaw_eval_expMeasure k n)] with τ hτ using by exact_mod_cast hτ

private lemma ae_tendsto_arrival_clockLaw [Fintype K] (k : K → K → ℝ) :
    ∀ᵐ τ ∂(clockLaw k), Tendsto
      (fun n ↦ TauCeti.Probability.arrival (fun m (τ : ℕ → ℝ≥0) ↦ τ m) n τ) atTop atTop :=
  TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
    (r := ⟨ProbabilityTheory.unifClockRate k, (ProbabilityTheory.unifClockRate_pos k).le⟩)
    (iIndepFun_clockLaw k) (hasLaw_clockLaw_eval_expMeasure k)

private def GoodClock {K : Type*} (ω : JumpSampleSpace K) : Prop :=
  (∀ n : ℕ, 0 < ω.2 n) ∧
    Tendsto (fun n ↦ TauCeti.Probability.arrival (fun m (p : ℕ → ℝ≥0) ↦ p m) n ω.2) atTop atTop

private lemma ae_goodClock [Fintype K] (k : K → K → ℝ) (x : K) :
    ∀ᵐ ω ∂(jumpProcessLaw k x), GoodClock ω := by
  have : Nonempty (JumpState K) := ⟨JumpState.ofState x⟩
  simpa [GoodClock, jumpProcessLaw] using MeasureTheory.QuasiMeasurePreserving.ae
    Measure.quasiMeasurePreserving_snd ((ae_pos_clockLaw k).and (ae_tendsto_arrival_clockLaw k))

private lemma renewalCountNat_zero_of_good {τ : ℕ → ℝ≥0} (hpos : ∀ n : ℕ, 0 < τ n)
    (htend : Tendsto (fun n ↦ TauCeti.Probability.arrival (fun m (p : ℕ → ℝ≥0) ↦ p m) n τ)
      atTop atTop) :
    TauCeti.Probability.renewalCountNat (fun n (p : ℕ → ℝ≥0) ↦ p n) 0 τ = 0 := by
  rw [TauCeti.Probability.renewalCountNat_eq_iff htend]
  simp [TauCeti.Probability.arrival_zero, TauCeti.Probability.arrival_succ, hpos 0]

/-- Almost surely under `jumpProcessLaw k x`, the jump process starts at `x` at time `0`. -/
theorem ae_jumpProcess_zero [Fintype K] (k : K → K → ℝ) (x : K) :
    ∀ᵐ ω ∂(jumpProcessLaw k x), jumpProcess k 0 ω = x := by
  have : Nonempty (JumpState K) := ⟨JumpState.ofState x⟩
  have h1 : ∀ᵐ ω ∂(jumpProcessLaw k x), ω.1 0 = JumpState.ofState x := by
    simpa [jumpProcessLaw] using MeasureTheory.QuasiMeasurePreserving.ae
      Measure.quasiMeasurePreserving_fst (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
        (unifStepKernel k) (JumpState.ofState x))
  filter_upwards [h1, ae_goodClock k x] with ω h0 ⟨hpos, htend⟩
  rw [jumpProcess_apply, Real.toNNReal_zero,
    TauCeti.Probability.renewalCountNat_comp (T := fun n (p : ℕ → ℝ≥0) ↦ p n) Prod.snd,
    renewalCountNat_zero_of_good hpos htend, h0, JumpState.val_ofState]

private lemma hasLaw_renewalCountNat_clockLaw [Fintype K] (k : K → K → ℝ) (t : ℝ≥0) :
    HasLaw (TauCeti.Probability.renewalCountNat (fun n (τ : ℕ → ℝ≥0) ↦ τ n) t)
      (ProbabilityTheory.poissonMeasure
        (⟨ProbabilityTheory.unifClockRate k, (ProbabilityTheory.unifClockRate_pos k).le⟩ * t))
      (clockLaw k) :=
  TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure
    (r := ⟨ProbabilityTheory.unifClockRate k, (ProbabilityTheory.unifClockRate_pos k).le⟩)
    (iIndepFun_clockLaw k) (hasLaw_clockLaw_eval_expMeasure k) t

end JumpProcessSetup

/-! ### 2. Modified stopped rates, stopped generator, stopped semigroup, and exponential decay -/

section StoppedSemigroup

variable {K : Type*}

/-- Modified transition rates freezing jumps outside `H`: `k x y` on `H` and `0` outside `H`. -/
noncomputable def stoppedRates (k : K → K → ℝ) (H : Set K) (x y : K) : ℝ := by
  classical exact if x ∈ H then k x y else 0

/-- Definitional expansion of `stoppedRates` under any `DecidablePred (· ∈ H)` instance. -/
theorem stoppedRates_def (k : K → K → ℝ) (H : Set K) [DecidablePred (· ∈ H)] :
    stoppedRates k H = fun x y ↦ if x ∈ H then k x y else 0 := by
  ext x y; simp only [stoppedRates]; congr 1

/-- Inside `H`, `stoppedRates k H x y` agrees with `k x y`. -/
@[simp, grind =] theorem stoppedRates_of_mem {k : K → K → ℝ} {H : Set K} {x : K} (hx : x ∈ H)
    (y : K) : stoppedRates k H x y = k x y := by classical simp [stoppedRates_def, hx]

/-- Outside `H`, `stoppedRates k H x y` vanishes. -/
@[simp, grind =] theorem stoppedRates_of_notMem {k : K → K → ℝ} {H : Set K} {x : K} (hx : x ∉ H)
    (y : K) : stoppedRates k H x y = 0 := by classical simp [stoppedRates_def, hx]

/-- Entrywise nonnegativity of `stoppedRates k H` for irreducible jump rates `k`. -/
theorem stoppedRates_nonneg {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (H : Set K)
    (x y : K) : 0 ≤ stoppedRates k H x y := by by_cases hx : x ∈ H <;> simp [hx, hk.nonneg x y]

/-- Diagonal vanishing of `stoppedRates k H` for irreducible jump rates `k`. -/
theorem stoppedRates_diag_zero {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (H : Set K)
    (x : K) : stoppedRates k H x x = 0 := by by_cases hx : x ∈ H <;> simp [hx, hk.diag_zero x]

variable [Fintype K]

/-- Backward Markov generator associated with `stoppedRates k H`. -/
noncomputable def stoppedGenerator (k : K → K → ℝ) (H : Set K) : Matrix K K ℝ :=
  backwardGenerator (stoppedRates k H)

/-- Definitional expansion of `stoppedGenerator`. -/
theorem stoppedGenerator_def (k : K → K → ℝ) (H : Set K) :
    stoppedGenerator k H = backwardGenerator (stoppedRates k H) := by rfl

/-- For irreducible jump rates `k`, `stoppedGenerator k H` is a conservative Markov generator. -/
theorem isMarkovGenerator_stoppedGenerator {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (H : Set K) : (stoppedGenerator k H).IsMarkovGenerator := by
  rw [stoppedGenerator_def, backwardGenerator_def, Matrix.isMarkovGenerator_jumpRateMatrix_iff]
  exact ProbabilityTheory.hasNonnegOffDiag_of_nonneg (stoppedRates_nonneg hk H)

/-- On rows `x ∈ H`, `stoppedGenerator k H` agrees entrywise with `backwardGenerator k`. -/
theorem stoppedGenerator_apply_of_mem {k : K → K → ℝ} {H : Set K} {x : K} (hx : x ∈ H) (y : K) :
    stoppedGenerator k H x y = backwardGenerator k x y := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp [stoppedGenerator_def, backwardGenerator_apply_diag_erase, hx]
  · simp [stoppedGenerator_def, backwardGenerator_apply_of_ne hxy, hx]

/-- On absorbing rows `x ∉ H`, `stoppedGenerator k H` vanishes identically. -/
theorem stoppedGenerator_apply_of_notMem {k : K → K → ℝ} {H : Set K} {x : K} (hx : x ∉ H)
    (y : K) : stoppedGenerator k H x y = 0 := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp [stoppedGenerator_def, backwardGenerator_apply_diag_erase, hx]
  · simp [stoppedGenerator_def, backwardGenerator_apply_of_ne hxy, hx]

/-- Inside `H`, `stoppedGenerator k H *ᵥ u` agrees with `applyGenerator k u`. -/
theorem stoppedGenerator_mulVec_of_mem {k : K → K → ℝ} {H : Set K} {u : K → ℝ} {x : K}
    (hx : x ∈ H) : (stoppedGenerator k H *ᵥ u) x = applyGenerator k u x := by
  rw [stoppedGenerator_def, backwardGenerator_mulVec_apply, applyGenerator_apply,
    applyGenerator_apply]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [stoppedRates_of_mem hx]

/-- Outside `H`, `stoppedGenerator k H *ᵥ u` vanishes. -/
theorem stoppedGenerator_mulVec_of_notMem {k : K → K → ℝ} {H : Set K} {u : K → ℝ} {x : K}
    (hx : x ∉ H) : (stoppedGenerator k H *ᵥ u) x = 0 := by
  rw [stoppedGenerator_def, backwardGenerator_mulVec_apply, applyGenerator_apply]; simp [hx]

/-- Operator identity `stoppedGenerator k H *ᵥ u = H.indicator (applyGenerator k u)`. -/
theorem stoppedGenerator_mulVec_eq_indicator (k : K → K → ℝ) (H : Set K) (u : K → ℝ) :
    stoppedGenerator k H *ᵥ u = H.indicator (applyGenerator k u) := by
  ext x; by_cases hx : x ∈ H
  · rw [stoppedGenerator_mulVec_of_mem hx, Set.indicator_of_mem hx]
  · rw [stoppedGenerator_mulVec_of_notMem hx, Set.indicator_of_notMem hx]

/-- Stopped matrix exponential semigroup generated by `stoppedGenerator k H`. -/
noncomputable def stoppedSemigroup (k : K → K → ℝ) (H : Set K) (t : ℝ) : Matrix K K ℝ :=
  generatorSemigroup (stoppedRates k H) t

/-- Definitional expansion of `stoppedSemigroup` as `NormedSpace.exp (t • stoppedGenerator k H)`. -/
theorem stoppedSemigroup_def [DecidableEq K] (k : K → K → ℝ) (H : Set K) (t : ℝ) :
    stoppedSemigroup k H t = NormedSpace.exp (t • stoppedGenerator k H) :=
  generatorSemigroup_def (stoppedRates k H) t

/-- At `t = 0`, `stoppedSemigroup k H 0` is the identity matrix. -/
@[simp] theorem stoppedSemigroup_zero [DecidableEq K] (k : K → K → ℝ) (H : Set K) :
    stoppedSemigroup k H 0 = 1 := generatorSemigroup_zero (stoppedRates k H)

/-- At `t = 0`, `stoppedSemigroup k H 0` acts as the identity on observables. -/
@[simp] theorem stoppedSemigroup_zero_mulVec (k : K → K → ℝ) (H : Set K) (u : K → ℝ) :
    stoppedSemigroup k H 0 *ᵥ u = u := generatorSemigroup_zero_mulVec (stoppedRates k H) u

/-- Semigroup addition law for `stoppedSemigroup`. -/
theorem stoppedSemigroup_add (k : K → K → ℝ) (H : Set K) (s t : ℝ) :
    stoppedSemigroup k H (s + t) = stoppedSemigroup k H s * stoppedSemigroup k H t :=
  generatorSemigroup_add (stoppedRates k H) s t

/-- Action form of the stopped semigroup addition law. -/
theorem stoppedSemigroup_add_mulVec (k : K → K → ℝ) (H : Set K) (s t : ℝ) (u : K → ℝ) :
    stoppedSemigroup k H (s + t) *ᵥ u =
      stoppedSemigroup k H s *ᵥ (stoppedSemigroup k H t *ᵥ u) :=
  generatorSemigroup_add_mulVec (stoppedRates k H) s t u

/-- For irreducible jump rates `k` and `0 ≤ t`, `stoppedSemigroup k H t` is row-stochastic. -/
theorem isStochasticMatrix_stoppedSemigroup {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (H : Set K) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsStochasticMatrix (stoppedSemigroup k H t) := by
  classical
  rw [stoppedSemigroup_def]
  exact Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_stoppedGenerator hk H) ht

/-- Continuity of `t ↦ (stoppedSemigroup k H t *ᵥ u) x`. -/
theorem continuous_stoppedSemigroup_mulVec_apply (k : K → K → ℝ) (H : Set K) (u : K → ℝ)
    (x : K) : Continuous (fun t : ℝ ↦ (stoppedSemigroup k H t *ᵥ u) x) :=
  continuous_generatorSemigroup_mulVec_apply (stoppedRates k H) u x

/-- Forward Kolmogorov derivative of `t ↦ (stoppedSemigroup k H t *ᵥ u) x`. -/
theorem hasDerivAt_stoppedSemigroup_mulVec_apply (k : K → K → ℝ) (H : Set K) (u : K → ℝ)
    (x : K) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (stoppedSemigroup k H s *ᵥ u) x)
      ((stoppedGenerator k H *ᵥ (stoppedSemigroup k H t *ᵥ u)) x) t := by
  rw [stoppedGenerator_def, backwardGenerator_mulVec_apply]
  exact hasDerivAt_generatorSemigroup_mulVec_apply (stoppedRates k H) u x t

/-- Backward Kolmogorov derivative of `t ↦ (stoppedSemigroup k H t *ᵥ u) x`. -/
theorem hasDerivAt_stoppedSemigroup_mulVec_apply_backward (k : K → K → ℝ) (H : Set K) (u : K → ℝ)
    (x : K) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (stoppedSemigroup k H s *ᵥ u) x)
      ((stoppedSemigroup k H t *ᵥ (stoppedGenerator k H *ᵥ u)) x) t := by
  rw [stoppedGenerator_def, backwardGenerator_mulVec]
  exact hasDerivAt_generatorSemigroup_mulVec_apply_backward (stoppedRates k H) u x t

/-- Outside `H`, the stopped semigroup leaves every observable fixed. -/
theorem stoppedSemigroup_mulVec_of_notMem {k : K → K → ℝ} {H : Set K} {x : K} (hx : x ∉ H)
    (t : ℝ) (u : K → ℝ) : (stoppedSemigroup k H t *ᵥ u) x = u x := by
  have hconst : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (stoppedSemigroup k H r *ᵥ u) x) 0 s := fun s ↦ by
    simpa [stoppedGenerator_mulVec_of_notMem hx] using
      hasDerivAt_stoppedSemigroup_mulVec_apply k H u x s
  simpa using is_const_of_deriv_eq_zero (fun s ↦ (hconst s).differentiableAt)
    (fun s ↦ (hconst s).deriv) t 0

private noncomputable def unifStoppedMatrix [DecidableEq K] (k : K → K → ℝ) (H : Set K) :
    Matrix K K ℝ :=
  Matrix.uniformizedChain (stoppedGenerator k H) (ProbabilityTheory.unifClockRate k)

private lemma departureRate_stoppedGenerator_lt_unifClockRate [DecidableEq K] (k : K → K → ℝ)
    (H : Set K) (x : K) :
    Matrix.departureRate (stoppedGenerator k H) x < ProbabilityTheory.unifClockRate k := by
  by_cases hx : x ∈ H
  · rw [show Matrix.departureRate (stoppedGenerator k H) x =
        Matrix.departureRate (backwardGenerator k) x from Finset.sum_congr rfl fun j _ ↦
        stoppedGenerator_apply_of_mem hx j]
    exact departureRate_backwardGenerator_lt_unifClockRate k x
  · simp [Matrix.departureRate_def, stoppedGenerator_apply_of_notMem hx,
      ProbabilityTheory.unifClockRate_pos k]

private lemma isStochasticMatrix_unifStoppedMatrix [DecidableEq K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (H : Set K) :
    ProbabilityTheory.IsStochasticMatrix (unifStoppedMatrix k H) :=
  Matrix.isStochasticMatrix_uniformizedChain (isMarkovGenerator_stoppedGenerator hk H)
    (ProbabilityTheory.unifClockRate_pos k) fun x ↦
      (departureRate_stoppedGenerator_lt_unifClockRate k H x).le

private lemma unifStoppedMatrix_apply_of_mem [DecidableEq K] (k : K → K → ℝ) {H : Set K} {x : K}
    (hx : x ∈ H) (y : K) : unifStoppedMatrix k H x y =
      Matrix.uniformizedChain (backwardGenerator k)
        (ProbabilityTheory.unifClockRate k) x y := by
  simp [unifStoppedMatrix, Matrix.uniformizedChain_apply, stoppedGenerator_apply_of_mem hx]

private lemma unifStoppedMatrix_apply_of_notMem [DecidableEq K] (k : K → K → ℝ) {H : Set K} {x : K}
    (hx : x ∉ H) (y : K) : unifStoppedMatrix k H x y = (1 : Matrix K K ℝ) x y := by
  simp [unifStoppedMatrix, Matrix.uniformizedChain_apply, stoppedGenerator_apply_of_notMem hx]

private lemma unifStoppedMatrix_pos_of_adj [DecidableEq K] (k : K → K → ℝ) {H : Set K} {x y : K}
    (hx : x ∈ H) (hadj : (supportDigraph k).Adj x y) : 0 < unifStoppedMatrix k H x y := by
  obtain ⟨hxy, hkxy⟩ := (supportDigraph_adj k x y).mp hadj
  rw [unifStoppedMatrix_apply_of_mem k hx y, Matrix.uniformizedChain_of_ne _ _ hxy,
    backwardGenerator_apply_of_ne hxy]
  exact mul_pos (inv_pos.mpr (ProbabilityTheory.unifClockRate_pos k)) hkxy

private lemma exists_unifStoppedMatrix_pow_pos_compl [DecidableEq K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {H : Set K} {z₀ : K} (hz₀ : z₀ ∈ Hᶜ) (x : K) :
    ∃ z ∈ Hᶜ, ∃ r : ℕ, 0 < (unifStoppedMatrix k H ^ r) x z := by
  have hstoch := isStochasticMatrix_unifStoppedMatrix hk H
  induction hk.stronglyConnected x z₀ using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨z₀, hz₀, 0, by simp⟩
  | @head a b hab _ ih =>
    by_cases ha : a ∈ H
    · obtain ⟨z, hz, r, hr⟩ := ih
      exact ⟨z, hz, r + 1, by
        rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_pos'
          (fun w _ ↦ mul_nonneg (hstoch.nonneg a w) ((hstoch.pow r).nonneg w z))
          ⟨b, Finset.mem_univ b, mul_pos (unifStoppedMatrix_pos_of_adj k ha hab) hr⟩⟩
    · exact ⟨a, ha, 0, by simp⟩

private lemma exists_stoppedSemigroup_one_pos_compl {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {H : Set K} (hHc : Hᶜ.Nonempty) (x : K) :
    ∃ z ∈ Hᶜ, 0 < stoppedSemigroup k H 1 x z := by
  classical
  obtain ⟨z₀, hz₀⟩ := hHc
  obtain ⟨z, hz, r, hr_pos⟩ := exists_unifStoppedMatrix_pow_pos_compl hk hz₀ x
  let Λ : ℝ := ProbabilityTheory.unifClockRate k
  have hΛ : 0 < Λ := ProbabilityTheory.unifClockRate_pos k
  have hstoch := isStochasticMatrix_unifStoppedMatrix hk H
  have hsum := Matrix.hasSum_exp_smul_uniformizedChain_apply (stoppedGenerator k H) hΛ.ne' 1 x z
  have hr_term : 0 < Real.exp (-(Λ * 1)) * ((Λ * 1) ^ r / (r.factorial : ℝ)) *
      (unifStoppedMatrix k H ^ r) x z := mul_pos (mul_pos (Real.exp_pos _)
    (div_pos (pow_pos (by linarith) r) (Nat.cast_pos.mpr (Nat.factorial_pos r)))) hr_pos
  refine ⟨z, hz, hr_term.trans_le ?_⟩; rw [stoppedSemigroup_def, ← hsum.tsum_eq]
  exact hsum.summable.le_tsum r fun n _ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (div_nonneg (pow_nonneg (by positivity) n) (Nat.cast_nonneg _))) ((hstoch.pow n).nonneg x z)

private lemma stoppedSemigroup_one_mulVec_indicator_lt_one {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {H : Set K} (hHc : Hᶜ.Nonempty) (x : K) :
    (stoppedSemigroup k H 1 *ᵥ H.indicator (fun _ ↦ (1 : ℝ))) x < 1 := by
  classical
  obtain ⟨z, hz, hz_pos⟩ := exists_stoppedSemigroup_one_pos_compl hk hHc x
  have hstoch := isStochasticMatrix_stoppedSemigroup hk H zero_le_one
  have hle : (stoppedSemigroup k H 1 *ᵥ H.indicator (fun _ ↦ (1 : ℝ))) x ≤
      ∑ y ∈ Finset.univ.erase z, stoppedSemigroup k H 1 x y := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ z),
      Set.indicator_of_notMem hz, mul_zero, zero_add]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hy1 : H.indicator (fun _ ↦ (1 : ℝ)) y ≤ 1 := by by_cases hy : y ∈ H <;> simp [hy]
    simpa using mul_le_mul_of_nonneg_left hy1 (hstoch.nonneg x y)
  have hsum : stoppedSemigroup k H 1 x z +
      ∑ y ∈ Finset.univ.erase z, stoppedSemigroup k H 1 x y = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ z)]; exact hstoch.row_sum x
  linarith

private lemma stoppedSemigroup_mulVec_mono {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (H : Set K) {t : ℝ} (ht : 0 ≤ t) {u v : K → ℝ} (huv : ∀ y : K, u y ≤ v y) (x : K) :
    (stoppedSemigroup k H t *ᵥ u) x ≤ (stoppedSemigroup k H t *ᵥ v) x :=
  Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left (huv y) ((isStochasticMatrix_stoppedSemigroup hk H ht).nonneg x y)

/-- Uniform exponential decay of `(stoppedSemigroup k H t *ᵥ H.indicator 1) x` for nonempty `Hᶜ`. -/
theorem exists_exp_decay_stoppedSemigroup {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {H : Set K} (hHc : Hᶜ.Nonempty) :
    ∃ C ≥ 0, ∃ c > 0, ∀ t : ℝ, 0 ≤ t → ∀ x : K,
      (stoppedSemigroup k H t *ᵥ H.indicator (fun _ ↦ (1 : ℝ))) x ≤
        C * Real.exp (-c * t) := by
  have : Nonempty K := ⟨hHc.some⟩
  let u₁ : K → ℝ := H.indicator (fun _ ↦ (1 : ℝ))
  let q : ℝ := Finset.univ.sup' Finset.univ_nonempty fun x : K ↦ (stoppedSemigroup k H 1 *ᵥ u₁) x
  let ρ : ℝ := max q (1 / 2)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right q (1 / 2))
  have hρ_lt : ρ < 1 := max_lt ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun x _ ↦
    stoppedSemigroup_one_mulVec_indicator_lt_one hk hHc x) (by norm_num)
  have hstep1 : ∀ x : K, (stoppedSemigroup k H 1 *ᵥ u₁) x ≤ (ρ • u₁) x := fun x ↦ by
    by_cases hx : x ∈ H
    · rw [Pi.smul_apply, smul_eq_mul, show u₁ x = 1 from Set.indicator_of_mem hx _, mul_one]
      exact (Finset.le_sup' (fun z : K ↦ (stoppedSemigroup k H 1 *ᵥ u₁) z)
        (Finset.mem_univ x)).trans (le_max_left q (1 / 2))
    · simp [u₁, hx, stoppedSemigroup_mulVec_of_notMem hx]
  have hnat : ∀ (n : ℕ) (x : K), (stoppedSemigroup k H (n : ℝ) *ᵥ u₁) x ≤ ρ ^ n * u₁ x := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring, stoppedSemigroup_add_mulVec]
      exact ((stoppedSemigroup_mulVec_mono hk H (Nat.cast_nonneg n) hstep1 x).trans_eq
        (by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul])).trans
        ((mul_le_mul_of_nonneg_left (ih x) hρ_pos.le).trans_eq (by rw [pow_succ']; ring))
  let c : ℝ := -Real.log ρ
  have hc_pos : 0 < c := neg_pos.mpr (Real.log_neg hρ_pos hρ_lt)
  refine ⟨Real.exp c, (Real.exp_pos c).le, c, hc_pos, fun t ht x ↦ ?_⟩
  let n : ℕ := ⌊t⌋₊
  have hle_pow : (stoppedSemigroup k H t *ᵥ u₁) x ≤ ρ ^ n := by
    rw [show t = (t - (n : ℝ)) + (n : ℝ) by ring, stoppedSemigroup_add_mulVec]
    exact (stoppedSemigroup_mulVec_mono hk H (sub_nonneg.mpr (Nat.floor_le ht))
      (fun y ↦ (hnat n y).trans (mul_le_of_le_one_right (pow_nonneg hρ_pos.le n)
        (by by_cases hy : y ∈ H <;> simp [u₁, hy]))) x).trans_eq
      (congr_fun (generatorSemigroup_mulVec_const (stoppedRates k H) _ (ρ ^ n)) x)
  have hmul_c : c * (t - 1) < c * (n : ℝ) :=
    mul_lt_mul_of_pos_left (sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one t)) hc_pos
  calc (stoppedSemigroup k H t *ᵥ u₁) x ≤ ρ ^ n := hle_pow
    _ = Real.exp (-c * (n : ℝ)) := by
        rw [show ρ = Real.exp (-c) by simp [c, Real.exp_log hρ_pos], ← Real.exp_nat_mul]
        congr 1; ring
    _ ≤ Real.exp c * Real.exp (-c * t) :=
        (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_add c (-c * t))

end StoppedSemigroup

/-! ### 3. Random escape time, stopped jump process, survival identity, and tightness -/

section EscapeTimeAndSurvival

variable {K : Type*}

/-- First escape time `inf { t ≥ 0 | jumpProcess k t ω ∉ H }` valued in `ℝ≥0∞`. -/
noncomputable def escapeTime (k : K → K → ℝ) (H : Set K) (ω : JumpSampleSpace K) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ s = ENNReal.ofReal t ∧ jumpProcess k t ω ∉ H}

/-- Unapplied definitional expansion of `escapeTime`. -/
theorem escapeTime_def (k : K → K → ℝ) (H : Set K) : escapeTime k H = fun ω : JumpSampleSpace K ↦
    sInf {s : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ s = ENNReal.ofReal t ∧ jumpProcess k t ω ∉ H} := by rfl

/-- Pointwise evaluation formula for `escapeTime`. -/
@[grind =] theorem escapeTime_apply (k : K → K → ℝ) (H : Set K) (ω : JumpSampleSpace K) :
    escapeTime k H ω =
      sInf {s : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ s = ENNReal.ofReal t ∧ jumpProcess k t ω ∉ H} := by rfl

/-- Real-valued escape time `(escapeTime k H ω).toReal`. -/
noncomputable def escapeTimeReal (k : K → K → ℝ) (H : Set K) (ω : JumpSampleSpace K) : ℝ :=
  (escapeTime k H ω).toReal

/-- Unapplied definitional expansion of `escapeTimeReal`. -/
theorem escapeTimeReal_def (k : K → K → ℝ) (H : Set K) :
    escapeTimeReal k H = fun ω : JumpSampleSpace K ↦ (escapeTime k H ω).toReal := by rfl

/-- Pointwise evaluation formula for `escapeTimeReal`. -/
@[simp, grind =] theorem escapeTimeReal_apply (k : K → K → ℝ) (H : Set K) (ω : JumpSampleSpace K) :
    escapeTimeReal k H ω = (escapeTime k H ω).toReal := by rfl

/-- Nonnegativity of `escapeTimeReal`. -/
theorem escapeTimeReal_nonneg (k : K → K → ℝ) (H : Set K) (ω : JumpSampleSpace K) :
    0 ≤ escapeTimeReal k H ω := ENNReal.toReal_nonneg

/-- If `jumpProcess k 0 ω ∉ H`, then `escapeTime k H ω = 0`. -/
theorem escapeTime_eq_zero_of_notMem {k : K → K → ℝ} {H : Set K} {ω : JumpSampleSpace K}
    (h0 : jumpProcess k 0 ω ∉ H) : escapeTime k H ω = 0 :=
  le_antisymm (sInf_le ⟨0, le_rfl, ENNReal.ofReal_zero.symm, h0⟩) bot_le

/-- Stopped jump process freezing at `escapeTimeReal k H ω` once `escapeTime k H ω` is exceeded. -/
noncomputable def stoppedJumpProcess (k : K → K → ℝ) (H : Set K) (t : ℝ)
    (ω : JumpSampleSpace K) : K := by
  classical exact if ENNReal.ofReal t ≤ escapeTime k H ω then jumpProcess k t ω
    else jumpProcess k (escapeTimeReal k H ω) ω

/-- Definitional expansion of `stoppedJumpProcess` under decidable `ofReal t ≤ escapeTime`. -/
theorem stoppedJumpProcess_def (k : K → K → ℝ) (H : Set K) (t : ℝ) (ω : JumpSampleSpace K)
    [Decidable (ENNReal.ofReal t ≤ escapeTime k H ω)] :
    stoppedJumpProcess k H t ω = if ENNReal.ofReal t ≤ escapeTime k H ω then jumpProcess k t ω
      else jumpProcess k (escapeTimeReal k H ω) ω := by simp only [stoppedJumpProcess]; congr 1

/-- Before or at `escapeTime k H ω`, `stoppedJumpProcess` coincides with `jumpProcess`. -/
theorem stoppedJumpProcess_of_le {k : K → K → ℝ} {H : Set K} {t : ℝ} {ω : JumpSampleSpace K}
    (ht : ENNReal.ofReal t ≤ escapeTime k H ω) :
    stoppedJumpProcess k H t ω = jumpProcess k t ω := by
  classical
  rw [stoppedJumpProcess_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Strictly after `escapeTime k H ω`, `stoppedJumpProcess` freezes at `escapeTimeReal k H ω`. -/
theorem stoppedJumpProcess_of_gt {k : K → K → ℝ} {H : Set K} {t : ℝ} {ω : JumpSampleSpace K}
    (ht : escapeTime k H ω < ENNReal.ofReal t) :
    stoppedJumpProcess k H t ω = jumpProcess k (escapeTimeReal k H ω) ω := by
  classical
  rw [stoppedJumpProcess_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

private lemma jumpProcess_arrival_of_goodClock (k : K → K → ℝ) {ω : JumpSampleSpace K}
    (hω : GoodClock ω) (m : ℕ) :
    jumpProcess k ((TauCeti.Probability.arrival (fun n (p : ℕ → ℝ≥0) ↦ p n) m ω.2 : ℝ≥0) : ℝ) ω =
      (ω.1 m).val := by
  rw [jumpProcess_apply, Real.toNNReal_coe,
    TauCeti.Probability.renewalCountNat_comp (T := fun n (p : ℕ → ℝ≥0) ↦ p n) Prod.snd,
    (TauCeti.Probability.renewalCountNat_eq_iff hω.2).mpr
      ⟨le_rfl, by rw [TauCeti.Probability.arrival_succ]; exact lt_add_of_pos_right _ (hω.1 m)⟩]

private lemma escapeTime_eq_top_of_forall_mem (k : K → K → ℝ) {H : Set K} {ω : JumpSampleSpace K}
    (hall : ∀ m : ℕ, (ω.1 m).val ∈ H) : escapeTime k H ω = ⊤ := by
  rw [escapeTime_apply, show {s : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ s = ENNReal.ofReal t ∧
      jumpProcess k t ω ∉ H} = ∅ by
    ext s; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
    rintro ⟨t, -, -, hnot⟩; exact hnot (hall _), sInf_empty]

private lemma escapeTime_eq_ofReal_arrival_of_goodClock (k : K → K → ℝ) {H : Set K}
    {ω : JumpSampleSpace K} [DecidablePred (· ∈ H)] (hω : GoodClock ω)
    (hex : ∃ m : ℕ, (ω.1 m).val ∉ H) :
    escapeTime k H ω = ENNReal.ofReal
      ((TauCeti.Probability.arrival (fun n (p : ℕ → ℝ≥0) ↦ p n) (Nat.find hex)
        ω.2 : ℝ≥0) : ℝ) := by
  let m₀ : ℕ := Nat.find hex
  let S₀ : ℝ := (TauCeti.Probability.arrival (fun n (p : ℕ → ℝ≥0) ↦ p n) m₀ ω.2 : ℝ≥0)
  refine le_antisymm (sInf_le ⟨S₀, NNReal.coe_nonneg _, rfl, ?_⟩) (le_sInf ?_)
  · rw [jumpProcess_arrival_of_goodClock k hω m₀]; exact Nat.find_spec hex
  · rintro s ⟨t, ht, rfl, hnot⟩
    let j : ℕ := TauCeti.Probability.renewalCountNat (fun n (p : ℕ → ℝ≥0) ↦ p n) t.toNNReal ω.2
    have hj_not : (ω.1 j).val ∉ H := by
      simpa [jumpProcess_apply, j,
        TauCeti.Probability.renewalCountNat_comp (T := fun n (p : ℕ → ℝ≥0) ↦ p n) Prod.snd]
        using hnot
    have harr_le := (TauCeti.Probability.le_renewalCountNat_iff hω.2).mp
      (not_lt.mp fun hlt ↦ hj_not (not_not.mp (Nat.find_min hex hlt)) : m₀ ≤ j)
    have h1 : S₀ ≤ (t.toNNReal : ℝ) := by exact_mod_cast harr_le
    rw [Real.coe_toNNReal t ht] at h1; exact ENNReal.ofReal_le_ofReal h1

private lemma escapeTime_eq_iInf_of_goodClock (k : K → K → ℝ) {H : Set K}
    {ω : JumpSampleSpace K} [DecidablePred (· ∈ H)] (hω : GoodClock ω) :
    escapeTime k H ω = ⨅ m : ℕ, if (ω.1 m).val ∉ H then
      ENNReal.ofReal ((TauCeti.Probability.arrival (fun n (p : ℕ → ℝ≥0) ↦ p n) m ω.2 : ℝ≥0) : ℝ)
      else ⊤ := by
  by_cases hex : ∃ m : ℕ, (ω.1 m).val ∉ H
  · rw [escapeTime_eq_ofReal_arrival_of_goodClock k hω hex]
    let m₀ : ℕ := Nat.find hex
    refine le_antisymm (le_iInf fun m ↦ ?_) ((iInf_le _ m₀).trans ?_)
    · by_cases hm : (ω.1 m).val ∈ H
      · rw [ite_eq_right_iff.mpr fun hnot ↦ absurd hm hnot]; exact le_top
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hm hnot]
        have hmono := TauCeti.Probability.monotone_arrival (fun n (p : ℕ → ℝ≥0) ↦ p n) ω.2
          (not_lt.mp fun hlt ↦ hm (not_not.mp (Nat.find_min hex hlt)) : m₀ ≤ m)
        exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hmono)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.find_spec hex) h]
  · push Not at hex; rw [escapeTime_eq_top_of_forall_mem k hex]
    exact (iInf_eq_top.mpr fun m ↦ ite_eq_right_iff.mpr fun hm ↦ absurd (hex m) hm).symm

private lemma ofReal_lt_escapeTime_iff_of_goodClock (k : K → K → ℝ) {H : Set K} {t : ℝ}
    (ht : 0 ≤ t) {ω : JumpSampleSpace K} (hω : GoodClock ω) :
    ENNReal.ofReal t < escapeTime k H ω ↔
      ∀ j ≤ TauCeti.Probability.renewalCountNat (fun n (p : ℕ → ℝ≥0) ↦ p n) t.toNNReal ω.2,
        (ω.1 j).val ∈ H := by
  classical
  by_cases hex : ∃ m : ℕ, (ω.1 m).val ∉ H
  · rw [escapeTime_eq_ofReal_arrival_of_goodClock k hω hex]
    let m₀ : ℕ := Nat.find hex
    let S₀ : ℝ≥0 := TauCeti.Probability.arrival (fun n (p : ℕ → ℝ≥0) ↦ p n) m₀ ω.2
    have hnn : t < (S₀ : ℝ) ↔ t.toNNReal < S₀ := by
      conv_lhs => rw [← Real.coe_toNNReal t ht]
      exact NNReal.coe_lt_coe
    rw [lt_iff_not_ge, ENNReal.ofReal_le_ofReal_iff ht, not_le, hnn, lt_iff_not_ge,
      ← TauCeti.Probability.le_renewalCountNat_iff hω.2, not_le]
    exact ⟨fun hlt j hj ↦ not_not.mp (Nat.find_min hex (lt_of_le_of_lt hj hlt)),
      fun hall ↦ not_le.mp fun hm₀ ↦ Nat.find_spec hex (hall m₀ hm₀)⟩
  · push Not at hex; simp [escapeTime_eq_top_of_forall_mem k hex, ENNReal.ofReal_lt_top, hex]

private lemma stoppedJumpProcess_mem_iff_of_goodClock (k : K → K → ℝ) {H : Set K} {t : ℝ}
    (ht : 0 ≤ t) {ω : JumpSampleSpace K} (hω : GoodClock ω) :
    stoppedJumpProcess k H t ω ∈ H ↔ ENNReal.ofReal t < escapeTime k H ω := by
  classical
  refine ⟨fun hmem ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hnotlt; have hle : escapeTime k H ω ≤ ENNReal.ofReal t := not_lt.mp hnotlt
    have hex : ∃ m : ℕ, (ω.1 m).val ∉ H := by
      by_contra hno; push Not at hno
      exact (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne (escapeTime_eq_top_of_forall_mem k hno)
    have hesc := escapeTime_eq_ofReal_arrival_of_goodClock k hω hex
    let m₀ : ℕ := Nat.find hex
    let S₀ : ℝ := (TauCeti.Probability.arrival (fun n (p : ℕ → ℝ≥0) ↦ p n) m₀ ω.2 : ℝ≥0)
    by_cases htle : ENNReal.ofReal t ≤ escapeTime k H ω
    · have hteq : t = S₀ := by
        have := congr_arg ENNReal.toReal (le_antisymm (htle.trans_eq hesc) (hesc ▸ hle))
        rwa [ENNReal.toReal_ofReal ht, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)] at this
      rw [stoppedJumpProcess_of_le htle, hteq, jumpProcess_arrival_of_goodClock k hω m₀] at hmem
      exact Nat.find_spec hex hmem
    · rw [stoppedJumpProcess_of_gt (not_le.mp htle), escapeTimeReal_apply, hesc,
        ENNReal.toReal_ofReal (NNReal.coe_nonneg _),
        jumpProcess_arrival_of_goodClock k hω m₀] at hmem
      exact Nat.find_spec hex hmem
  · rw [stoppedJumpProcess_of_le hlt.le, jumpProcess_apply,
      TauCeti.Probability.renewalCountNat_comp (T := fun n (p : ℕ → ℝ≥0) ↦ p n) Prod.snd]
    exact (ofReal_lt_escapeTime_iff_of_goodClock k ht hω).mp hlt _ le_rfl

variable [Fintype K]

/-- `escapeTime k H` is `AEMeasurable` under `jumpProcessLaw k x`. -/
theorem aemeasurable_escapeTime (k : K → K → ℝ) (H : Set K) (x : K) :
    AEMeasurable (escapeTime k H) (jumpProcessLaw k x) := by
  classical
  have hg_meas : Measurable (fun ω : JumpSampleSpace K ↦ ⨅ m : ℕ, if (ω.1 m).val ∉ H then
      ENNReal.ofReal ((TauCeti.Probability.arrival (fun n (p : ℕ → ℝ≥0) ↦ p n) m ω.2 : ℝ≥0) : ℝ)
      else ⊤) := Measurable.iInf fun m ↦ Measurable.ite
    (measurableSet_preimage (t := {s : JumpState K | s.val ∉ H})
      ((measurable_pi_apply m).comp measurable_fst)
      (DiscreteMeasurableSpace.forall_measurableSet _))
    (ENNReal.measurable_ofReal.comp (measurable_coe_nnreal_real.comp
      ((TauCeti.Probability.measurable_arrival (fun n ↦ measurable_pi_apply n) m).comp
        measurable_snd))) measurable_const
  refine hg_meas.aemeasurable.congr ?_
  filter_upwards [ae_goodClock k x] with ω hω using (escapeTime_eq_iInf_of_goodClock k hω).symm

/-- `escapeTimeReal k H` is `AEMeasurable` under `jumpProcessLaw k x`. -/
theorem aemeasurable_escapeTimeReal (k : K → K → ℝ) (H : Set K) (x : K) :
    AEMeasurable (escapeTimeReal k H) (jumpProcessLaw k x) :=
  ENNReal.measurable_toReal.comp_aemeasurable (aemeasurable_escapeTime k H x)

private lemma integral_markovChainLaw_stopped_prefix [inst : DecidableEq K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (H : Set K) [DecidablePred (· ∈ H)] (n : ℕ) (f : K → ℝ)
    (x : K) : ∫ y, (if ∀ j ≤ n, (y j).val ∈ H then f (y n).val else 0) ∂(
      TauCeti.Probability.markovChainLaw (Measure.dirac (JumpState.ofState x))
        (unifStepKernel k)) = ((unifStoppedMatrix k H ^ n) *ᵥ H.indicator f) x := by
  obtain rfl : inst = Classical.decEq K := Subsingleton.elim _ _; classical
  have hstoch := isStochasticMatrix_safeUnifMatrix k
  have hsafe := safeUnifMatrix_eq_unifMatrix hk
  induction n generalizing f with
  | zero =>
    have : Nonempty (JumpState K) := ⟨JumpState.ofState x⟩
    have hae : (fun y : ℕ → JumpState K ↦ if ∀ j ≤ 0, (y j).val ∈ H then f (y 0).val else 0) =ᵐ[
        TauCeti.Probability.markovChainLaw (Measure.dirac (JumpState.ofState x))
          (unifStepKernel k)] fun _ ↦ H.indicator f x := by
      filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (unifStepKernel k)
        (JumpState.ofState x)] with y hy0 using by simp [hy0, Set.indicator_apply]
    simpa using MeasureTheory.integral_congr_ae hae
  | succ n ih =>
    have : Nonempty (JumpState K) := ⟨JumpState.ofState x⟩
    have hπn_meas : Measurable (fun (y : ℕ → JumpState K) (i : Fin (n + 1)) ↦ y i.1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    let φ : (Fin (n + 1) → JumpState K) × JumpState K → ℝ := fun q ↦
      if (∀ i : Fin (n + 1), (q.1 i).val ∈ H) ∧ q.2.val ∈ H then f q.2.val else 0
    have hcomp : ∀ y : ℕ → JumpState K,
        (if ∀ j ≤ n + 1, (y j).val ∈ H then f (y (n + 1)).val else 0) =
          φ ((fun i : Fin (n + 1) ↦ y i.1), y (n + 1)) := fun y ↦ by
      simp only [φ]; congr 1
      exact propext ⟨fun h ↦ ⟨fun i ↦ h i.1 (Nat.le_succ_of_le (Nat.lt_succ_iff.mp i.2)),
        h (n + 1) le_rfl⟩, fun ⟨h1, h2⟩ j hj ↦
        (Nat.le_succ_iff.mp hj).elim (fun hle ↦ h1 ⟨j, Nat.lt_succ_of_le hle⟩) (· ▸ h2)⟩
    simp_rw [hcomp]; rw [← MeasureTheory.integral_map
      (φ := fun y : ℕ → JumpState K ↦ ((fun i : Fin (n + 1) ↦ y i.1), y (n + 1)))
      (hπn_meas.prodMk (measurable_pi_apply (n + 1))).aemeasurable
      (measurable_of_countable φ).aestronglyMeasurable,
      TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd
        (Measure.dirac (JumpState.ofState x)) (unifStepKernel k) n,
      Measure.integral_compProd (Integrable.of_finite),
      MeasureTheory.integral_map hπn_meas.aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    have hstep : ∀ y : ℕ → JumpState K,
        (∫ s, φ ((fun i : Fin (n + 1) ↦ y i.1), s) ∂(unifStepKernel k).comap
          (fun w : Fin (n + 1) → JumpState K ↦ w (Fin.last n)) (measurable_pi_apply (Fin.last n))
          (fun i : Fin (n + 1) ↦ y i.1)) =
        if ∀ j ≤ n, (y j).val ∈ H then (unifStoppedMatrix k H *ᵥ H.indicator f) (y n).val
        else 0 := fun y ↦ by
      have hfor : (∀ i : Fin (n + 1), (y i.1).val ∈ H) ↔ ∀ j ≤ n, (y j).val ∈ H :=
        ⟨fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩, fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2)⟩
      by_cases hy : ∀ j ≤ n, (y j).val ∈ H
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, Kernel.comap_apply,
          MeasureTheory.integral_fintype (Integrable.of_finite)]
        have hyn : (y n).val ∈ H := hy n le_rfl
        have hterm : ∀ s : JumpState K,
            (unifStepKernel k (y n)).real {s} • φ ((fun i : Fin (n + 1) ↦ y i.1), s) =
              unifStoppedMatrix k H (y n).val s.val * H.indicator f s.val := fun s ↦ by
          have hφ : φ ((fun i : Fin (n + 1) ↦ y i.1), s) = H.indicator f s.val := by
            simp only [φ, Set.indicator_apply]; congr 1
            exact propext ⟨And.right, fun hs ↦ ⟨hfor.mpr hy, hs⟩⟩
          rw [hφ, smul_eq_mul, Measure.real, unifStepKernel,
            Matrix.rowStochastic.toKernel_apply_singleton]
          simp only [safeUnifRowStochastic, Matrix.of_apply, ENNReal.coe_toReal]
          rw [Real.coe_toNNReal _ (hstoch.nonneg _ _), hsafe,
            show unifMatrix k (y n).val s.val = unifStoppedMatrix k H (y n).val s.val by
              simpa [unifMatrix] using (unifStoppedMatrix_apply_of_mem k hyn s.val).symm]
        simp_rw [Fin.val_last] at *
        exact (Finset.sum_congr rfl fun s _ ↦ hterm s).trans
          (Fintype.sum_equiv (JumpState.equiv K) _
            (fun z : K ↦ unifStoppedMatrix k H (y n).val z * H.indicator f z) fun _ ↦ rfl)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]; simp [φ, hfor, hy]
    simp_rw [hstep]
    have hg_ind : H.indicator (unifStoppedMatrix k H *ᵥ H.indicator f) =
        unifStoppedMatrix k H *ᵥ H.indicator f := by
      ext z; by_cases hz : z ∈ H
      · exact Set.indicator_of_mem hz _
      · rw [Set.indicator_of_notMem hz, Matrix.mulVec, dotProduct]
        simp [unifStoppedMatrix_apply_of_notMem k hz, Matrix.one_apply, Set.indicator_of_notMem hz]
    rw [ih (unifStoppedMatrix k H *ᵥ H.indicator f), hg_ind, Matrix.mulVec_mulVec, pow_succ]

/-- Expectation of `f (jumpProcess k t ω)` restricted to `{ω | ENNReal.ofReal t < escapeTime k H ω}`
under `jumpProcessLaw k x` equals `(stoppedSemigroup k H t *ᵥ H.indicator f) x`. -/
theorem integral_indicator_lt_escapeTime_eq_stoppedSemigroup {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (H : Set K) {t : ℝ} (ht : 0 ≤ t) (f : K → ℝ) (x : K) :
    ∫ ω, (by classical exact if ENNReal.ofReal t < escapeTime k H ω then f (jumpProcess k t ω)
      else 0) ∂(jumpProcessLaw k x) = (stoppedSemigroup k H t *ᵥ H.indicator f) x := by
  classical
  have : Nonempty K := ⟨x⟩
  let N : (ℕ → ℝ≥0) → ℕ :=
    TauCeti.Probability.renewalCountNat (fun n (τ : ℕ → ℝ≥0) ↦ τ n) t.toNNReal
  have hN_meas : Measurable N :=
    TauCeti.Probability.measurable_renewalCountNat (fun n ↦ measurable_pi_apply n) t.toNNReal
  let F : JumpSampleSpace K → ℝ := fun ω ↦
    if ∀ j ≤ N ω.2, (ω.1 j).val ∈ H then f (ω.1 (N ω.2)).val else 0
  have hF_meas : Measurable F := by
    have heval : Measurable (fun p : (ℕ → JumpState K) × ℕ ↦
        if ∀ j ≤ p.2, (p.1 j).val ∈ H then f (p.1 p.2).val else 0) := by
      refine measurable_from_prod_countable_left fun n ↦ Measurable.ite ?_
        ((measurable_of_countable (fun s : JumpState K ↦ f s.val)).comp (measurable_pi_apply n))
        measurable_const
      rw [show {y : ℕ → JumpState K | ∀ j ≤ n, (y j).val ∈ H} =
          ⋂ j ∈ Finset.range (n + 1), {y : ℕ → JumpState K | (y j).val ∈ H} by
        ext y; simp [Finset.mem_range]]
      exact Finset.measurableSet_biInter _ fun j _ ↦
        measurableSet_preimage (t := {s : JumpState K | s.val ∈ H}) (measurable_pi_apply j)
          (DiscreteMeasurableSpace.forall_measurableSet _)
    exact heval.comp (measurable_fst.prodMk (hN_meas.comp measurable_snd))
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun z : K ↦ |f z|)
  have hM0 : 0 ≤ M := (abs_nonneg (f x)).trans
    (Finset.le_sup' (fun z : K ↦ |f z|) (Finset.mem_univ x))
  have hF_int : Integrable F (jumpProcessLaw k x) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable M (Eventually.of_forall fun ω ↦ by
      simp only [F, Real.norm_eq_abs]; split_ifs
      · exact Finset.le_sup' (fun z : K ↦ |f z|) (Finset.mem_univ _)
      · rw [abs_zero]; exact hM0)
  have hae_eq : (fun ω : JumpSampleSpace K ↦
      if ENNReal.ofReal t < escapeTime k H ω then f (jumpProcess k t ω) else 0) =ᵐ[
      jumpProcessLaw k x] F := by
    filter_upwards [ae_goodClock k x] with ω hω using by
      simp only [F, N, jumpProcess_apply,
        TauCeti.Probability.renewalCountNat_comp (T := fun n (τ : ℕ → ℝ≥0) ↦ τ n) Prod.snd,
        ofReal_lt_escapeTime_iff_of_goodClock k ht hω]
  have hprod : ∫ ω, F ω ∂(jumpProcessLaw k x) = ∫ τ, (∫ y, F (y, τ) ∂(
      TauCeti.Probability.markovChainLaw (Measure.dirac (JumpState.ofState x))
        (unifStepKernel k))) ∂(clockLaw k) := MeasureTheory.integral_prod_symm _ hF_int
  rw [MeasureTheory.integral_congr_ae hae_eq, hprod, MeasureTheory.integral_congr_ae
    (Eventually.of_forall fun τ ↦ integral_markovChainLaw_stopped_prefix hk H (N τ) f x)]
  let r : ℝ≥0 := ⟨ProbabilityTheory.unifClockRate k, (ProbabilityTheory.unifClockRate_pos k).le⟩
  rw [show ∫ τ, ((unifStoppedMatrix k H ^ N τ) *ᵥ H.indicator f) x ∂(clockLaw k) =
      ∫ n, ((unifStoppedMatrix k H ^ n) *ᵥ H.indicator f) x ∂(
        ProbabilityTheory.poissonMeasure (r * t.toNNReal)) by
    rw [← (hasLaw_renewalCountNat_clockLaw k t.toNNReal).map_eq]
    exact (MeasureTheory.integral_map
      (f := fun n : ℕ ↦ ((unifStoppedMatrix k H ^ n) *ᵥ H.indicator f) x)
      hN_meas.aemeasurable (measurable_of_countable _).aestronglyMeasurable).symm,
    ProbabilityTheory.integral_poissonMeasure]
  simp only [show ((r * t.toNNReal : ℝ≥0) : ℝ) = ProbabilityTheory.unifClockRate k * t by
    rw [NNReal.coe_mul, Real.coe_toNNReal t ht]; rfl, smul_eq_mul]
  have hsum := hasSum_sum (s := (Finset.univ : Finset K)) fun y _ ↦ by
    have h0 := (Matrix.hasSum_exp_smul_uniformizedChain_apply (stoppedGenerator k H)
      (ProbabilityTheory.unifClockRate_ne_zero k) t x y).mul_right (H.indicator f y)
    rw [← stoppedSemigroup_def] at h0
    exact h0.congr_fun fun n ↦ (by simp only [unifStoppedMatrix]; ring :
      (Real.exp (-(ProbabilityTheory.unifClockRate k * t)) *
        (ProbabilityTheory.unifClockRate k * t) ^ n / (n.factorial : ℝ)) *
        ((unifStoppedMatrix k H ^ n) x y * H.indicator f y) = _)
  exact (hsum.congr_fun fun n ↦ by simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]).tsum_eq

/-- Semigroup expectation formula: for irreducible jump rates `k` and `t ≥ 0`, the expectation of
`h (jumpProcess k t ω)` under `jumpProcessLaw k x` equals `(generatorSemigroup k t *ᵥ h) x`. -/
theorem integral_jumpProcess_eq_generatorSemigroup {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {t : ℝ} (ht : 0 ≤ t) (h : K → ℝ) (x : K) :
    ∫ ω, h (jumpProcess k t ω) ∂(jumpProcessLaw k x) = (generatorSemigroup k t *ᵥ h) x := by
  have h0 := integral_indicator_lt_escapeTime_eq_stoppedSemigroup hk Set.univ ht h x
  rw [show stoppedSemigroup k Set.univ t = generatorSemigroup k t by
    rw [stoppedSemigroup, show stoppedRates k Set.univ = k by
      ext z y; exact stoppedRates_of_mem (Set.mem_univ z) y], Set.indicator_univ] at h0
  refine (MeasureTheory.integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans h0
  classical
  rw [escapeTime_eq_top_of_forall_mem k fun _ ↦ Set.mem_univ _,
    ite_eq_left_iff.mpr fun hnot ↦ absurd ENNReal.ofReal_lt_top hnot]

/-- Survival probability identity: for `t ≥ 0`, the probability under `jumpProcessLaw k x` that
`ENNReal.ofReal t < escapeTime k H ω` equals `(stoppedSemigroup k H t *ᵥ H.indicator 1) x`. -/
theorem prob_escapeTime_gt_eq_stoppedSemigroup {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (H : Set K) {t : ℝ} (ht : 0 ≤ t) (x : K) :
    (jumpProcessLaw k x).real {ω | ENNReal.ofReal t < escapeTime k H ω} =
      (stoppedSemigroup k H t *ᵥ H.indicator (fun _ ↦ (1 : ℝ))) x := by
  classical
  let N : (ℕ → ℝ≥0) → ℕ :=
    TauCeti.Probability.renewalCountNat (fun n (τ : ℕ → ℝ≥0) ↦ τ n) t.toNNReal
  have hN_meas : Measurable N :=
    TauCeti.Probability.measurable_renewalCountNat (fun n ↦ measurable_pi_apply n) t.toNNReal
  let S : Set (JumpSampleSpace K) := {ω | ∀ j ≤ N ω.2, (ω.1 j).val ∈ H}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋃ n : ℕ, ({ω : JumpSampleSpace K | N ω.2 = n} ∩
        ⋂ j ∈ Finset.range (n + 1), {ω : JumpSampleSpace K | (ω.1 j).val ∈ H}) by
      ext ω; simp only [S, Set.mem_ofPred, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun h ↦ ⟨N ω.2, rfl, h⟩, fun ⟨n, hn, h⟩ j hj ↦ h j (hn ▸ hj)⟩]
    exact MeasurableSet.iUnion fun n ↦ MeasurableSet.inter
      (measurableSet_preimage (hN_meas.comp measurable_snd) (measurableSet_singleton n))
      (Finset.measurableSet_biInter _ fun j _ ↦
        measurableSet_preimage (t := {s : JumpState K | s.val ∈ H})
          ((measurable_pi_apply j).comp measurable_fst)
          (DiscreteMeasurableSpace.forall_measurableSet _))
  have hae_set : ({ω : JumpSampleSpace K | ENNReal.ofReal t < escapeTime k H ω} :
      Set (JumpSampleSpace K)) =ᵐ[jumpProcessLaw k x] S := by
    filter_upwards [ae_goodClock k x] with ω hω
      using ofReal_lt_escapeTime_iff_of_goodClock k ht hω
  rw [measureReal_congr hae_set, ← MeasureTheory.integral_indicator_one hS_meas,
    ← integral_indicator_lt_escapeTime_eq_stoppedSemigroup hk H ht (fun _ ↦ (1 : ℝ)) x]
  refine MeasureTheory.integral_congr_ae ?_; filter_upwards [ae_goodClock k x] with ω hω using by
    simp only [S, N, Set.indicator, Pi.one_apply, Set.mem_ofPred,
      ofReal_lt_escapeTime_iff_of_goodClock k ht hω]

/-- Stopped-process survival identity: for `t ≥ 0`, the probability that `escapeTime k H` exceeds
`t` equals the probability that `stoppedJumpProcess k H t` remains in `H`. -/
theorem prob_escapeTime_gt_eq_prob_stoppedJumpProcess_mem (k : K → K → ℝ) (H : Set K) {t : ℝ}
    (ht : 0 ≤ t) (x : K) :
    (jumpProcessLaw k x).real {ω | ENNReal.ofReal t < escapeTime k H ω} =
      (jumpProcessLaw k x).real {ω | stoppedJumpProcess k H t ω ∈ H} := by
  refine measureReal_congr ?_; filter_upwards [ae_goodClock k x] with ω hω
    using (stoppedJumpProcess_mem_iff_of_goodClock k ht hω).symm

/-- Uniform exponential tightness of the escape time distribution when `Hᶜ` is nonempty. -/
theorem exists_exp_decay_prob_escapeTime_gt {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {H : Set K} (hHc : Hᶜ.Nonempty) :
    ∃ C ≥ 0, ∃ c > 0, ∀ t : ℝ, 0 ≤ t → ∀ x : K,
      (jumpProcessLaw k x).real {ω | ENNReal.ofReal t < escapeTime k H ω} ≤
        C * Real.exp (-c * t) := by
  obtain ⟨C, hC, c, hc, hdecay⟩ := exists_exp_decay_stoppedSemigroup hk hHc
  exact ⟨C, hC, c, hc, fun t ht x ↦
    (prob_escapeTime_gt_eq_stoppedSemigroup hk H ht x).trans_le (hdecay t ht x)⟩

/-- Almost-sure finiteness of `escapeTime k H` under `jumpProcessLaw k x` for nonempty `Hᶜ`. -/
theorem ae_escapeTime_lt_top {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {H : Set K} (hHc : Hᶜ.Nonempty) (x : K) :
    ∀ᵐ ω ∂(jumpProcessLaw k x), escapeTime k H ω < ⊤ := by
  obtain ⟨C, _, c, hc, hdecay⟩ := exists_exp_decay_prob_escapeTime_gt hk hHc
  rw [ae_iff]
  have hsub : ∀ n : ℕ, {ω : JumpSampleSpace K | ¬ escapeTime k H ω < ⊤} ⊆
      {ω : JumpSampleSpace K | ENNReal.ofReal (n : ℝ) < escapeTime k H ω} := fun n ω hω ↦ by
    simp only [Set.mem_ofPred, not_lt, top_le_iff] at hω ⊢; rw [hω]; exact ENNReal.ofReal_lt_top
  have hreal_le : ∀ n : ℕ, (jumpProcessLaw k x).real {ω | ¬ escapeTime k H ω < ⊤} ≤
      C * Real.exp (-c * (n : ℝ)) := fun n ↦
    (measureReal_mono (hsub n) (measure_lt_top _ _).ne).trans (hdecay (n : ℝ) (Nat.cast_nonneg n) x)
  have htend : Tendsto (fun n : ℕ ↦ C * Real.exp (-c * (n : ℝ))) atTop (nhds 0) := by
    simpa [mul_zero] using ((Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop)).const_mul
        C)
  exact (measureReal_eq_zero_iff (h := (measure_lt_top _ _).ne)).mp
    (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hreal_le) measureReal_nonneg)

end EscapeTimeAndSurvival

/-! ### 4. Stopped accumulation and unique solvability of boundary-value Poisson equations -/

section StoppedAccumulationAndPoisson

variable {K : Type*}

/-- Pathwise accumulated observable `∫ t in 0..escapeTimeReal k H ω, f (jumpProcess k t ω)`. -/
noncomputable def pathAccumulation (k : K → K → ℝ) (H : Set K) (f : K → ℝ)
    (ω : JumpSampleSpace K) : ℝ := ∫ t in (0 : ℝ)..(escapeTimeReal k H ω), f (jumpProcess k t ω)

/-- Unapplied definitional expansion of `pathAccumulation`. -/
theorem pathAccumulation_def (k : K → K → ℝ) (H : Set K) (f : K → ℝ) :
    pathAccumulation k H f = fun ω : JumpSampleSpace K ↦
      ∫ t in (0 : ℝ)..(escapeTimeReal k H ω), f (jumpProcess k t ω) := by rfl

/-- Pointwise evaluation formula for `pathAccumulation`. -/
@[grind =] theorem pathAccumulation_apply (k : K → K → ℝ) (H : Set K) (f : K → ℝ)
    (ω : JumpSampleSpace K) : pathAccumulation k H f ω =
      ∫ t in (0 : ℝ)..(escapeTimeReal k H ω), f (jumpProcess k t ω) := by rfl

/-- Pathwise accumulation of a constant observable `c` equals `c * escapeTimeReal k H ω`. -/
theorem pathAccumulation_const (k : K → K → ℝ) (H : Set K) (c : ℝ) (ω : JumpSampleSpace K) :
    pathAccumulation k H (fun _ ↦ c) ω = c * escapeTimeReal k H ω := by
  simp [pathAccumulation_apply, intervalIntegral.integral_const, mul_comm]

/-- Whenever `escapeTime k H ω < ⊤`, `pathAccumulation k H f ω` equals the `Set.Ioi 0` integral of
`f (jumpProcess k t ω)` truncated to `{t | ENNReal.ofReal t < escapeTime k H ω}`. -/
theorem pathAccumulation_eq_setIntegral_Ioi_of_lt_top (k : K → K → ℝ) {H : Set K} (f : K → ℝ)
    {ω : JumpSampleSpace K} (hfin : escapeTime k H ω < ⊤) :
    pathAccumulation k H f ω = ∫ t in Set.Ioi (0 : ℝ),
      (by classical exact if ENNReal.ofReal t < escapeTime k H ω then f (jumpProcess k t ω)
        else 0) := by
  classical
  let T : ℝ := escapeTimeReal k H ω
  have hofT : ENNReal.ofReal T = escapeTime k H ω := ENNReal.ofReal_toReal hfin.ne
  rw [pathAccumulation_apply, intervalIntegral.integral_of_le (escapeTimeReal_nonneg k H ω),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (if ENNReal.ofReal t < escapeTime k H ω then f (jumpProcess k t ω) else 0) =
        (Set.Iio T).indicator (fun s ↦ f (jumpProcess k s ω)) t := fun t ht ↦ by
    simp only [Set.indicator_apply, Set.mem_Iio, ← hofT,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt ht)]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]

/-- On trajectories with positive holding times, non-exploding arrivals, and exit `hex`,
`pathAccumulation k H f ω = ∑ j ∈ Finset.range (Nat.find hex), (ω.2 j : ℝ) * f (ω.1 j).val`. -/
theorem pathAccumulation_eq_sum_of_exit (k : K → K → ℝ) {H : Set K} [DecidablePred (· ∈ H)]
    (f : K → ℝ) {ω : JumpSampleSpace K} (hpos : ∀ n : ℕ, 0 < ω.2 n)
    (htend : Tendsto (fun n ↦ TauCeti.Probability.arrival (fun m (p : ℕ → ℝ≥0) ↦ p m) n ω.2)
      atTop atTop) (hex : ∃ m : ℕ, (ω.1 m).val ∉ H) : pathAccumulation k H f ω =
      ∑ j ∈ Finset.range (Nat.find hex), (ω.2 j : ℝ) * f (ω.1 j).val := by
  let S : ℕ → ℝ := fun j ↦
    ((TauCeti.Probability.arrival (fun n (p : ℕ → ℝ≥0) ↦ p n) j ω.2 : ℝ≥0) : ℝ)
  have hS0 : S 0 = 0 := by simp [S, TauCeti.Probability.arrival_zero]
  have hS_succ : ∀ j : ℕ, S (j + 1) = S j + (ω.2 j : ℝ) := fun j ↦ by
    simp [S, TauCeti.Probability.arrival_succ]
  have hesc : escapeTimeReal k H ω = S (Nat.find hex) := by
    rw [escapeTimeReal_apply, escapeTime_eq_ofReal_arrival_of_goodClock k ⟨hpos, htend⟩ hex,
      ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
  have hae_step : ∀ j : ℕ, (fun _ : ℝ ↦ f (ω.1 j).val) =ᵐ[
      volume.restrict (Set.uIoc (S j) (S (j + 1)))]
      (fun t : ℝ ↦ f (jumpProcess k t ω)) := fun j ↦ by
    have hle : S j ≤ S (j + 1) := by
      rw [hS_succ]; exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
    change ∀ᵐ t ∂volume.restrict (Set.uIoc (S j) (S (j + 1))),
      f (ω.1 j).val = f (jumpProcess k t ω)
    rw [ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ S (j + 1) := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht_ne ht_mem
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht_mem
    have ht_lt : t < S (j + 1) := lt_of_le_of_ne ht_mem.2 ht_ne
    have ht0 : 0 ≤ t := (NNReal.coe_nonneg _).trans ht_mem.1.le
    have hrc : TauCeti.Probability.renewalCountNat (fun n (p : ℕ → ℝ≥0) ↦ p n) t.toNNReal ω.2 =
        j := (TauCeti.Probability.renewalCountNat_eq_iff htend).mpr
      ⟨by exact_mod_cast (Real.coe_toNNReal t ht0).symm ▸ ht_mem.1.le,
        by exact_mod_cast (Real.coe_toNNReal t ht0).symm ▸ ht_lt⟩
    simp [jumpProcess_apply,
      TauCeti.Probability.renewalCountNat_comp (T := fun n (p : ℕ → ℝ≥0) ↦ p n) Prod.snd, hrc]
  rw [pathAccumulation_apply, hesc, ← hS0,
    ← intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦
      intervalIntegrable_const.congr_ae (hae_step j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mp (hae_step j).symm),
    intervalIntegral.integral_const, hS_succ, add_sub_cancel_left, smul_eq_mul]

private noncomputable def jointStoppedTerm (H : Set K) [DecidablePred (· ∈ H)] (f : K → ℝ)
    (n : ℕ) (p : ℝ × JumpSampleSpace K) : ℝ :=
  if (TauCeti.Probability.arrival (fun m (τ : ℕ → ℝ≥0) ↦ τ m) n p.2.2 ≤ p.1.toNNReal ∧
      p.1.toNNReal < TauCeti.Probability.arrival (fun m (τ : ℕ → ℝ≥0) ↦ τ m) (n + 1) p.2.2) ∧
      (∀ j ≤ n, (p.2.1 j).val ∈ H) then f (p.2.1 n).val else 0

private noncomputable def jointStoppedIntegrand (H : Set K) [DecidablePred (· ∈ H)] (f : K → ℝ)
    (p : ℝ × JumpSampleSpace K) : ℝ := ∑' n : ℕ, jointStoppedTerm H f n p

private lemma hasSum_jointStoppedTerm_and_bound (H : Set K) [DecidablePred (· ∈ H)] (f : K → ℝ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z : K, |f z| ≤ M) (p : ℝ × JumpSampleSpace K) :
    HasSum (fun n ↦ jointStoppedTerm H f n p) (jointStoppedIntegrand H f p) ∧
      |jointStoppedIntegrand H f p| ≤ M := by
  let I : ℕ → Prop := fun n ↦
    TauCeti.Probability.arrival (fun m (τ : ℕ → ℝ≥0) ↦ τ m) n p.2.2 ≤ p.1.toNNReal ∧
      p.1.toNNReal < TauCeti.Probability.arrival (fun m (τ : ℕ → ℝ≥0) ↦ τ m) (n + 1) p.2.2
  have hdisj : ∀ {n m : ℕ}, I n → I m → n = m := fun {n m} hn hm ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (lt_of_lt_of_le hn.2 ((TauCeti.Probability.monotone_arrival
        (fun r (τ : ℕ → ℝ≥0) ↦ τ r) p.2.2 (Nat.succ_le_of_lt hlt)).trans hm.1)).false
    · exact (lt_of_lt_of_le hm.2 ((TauCeti.Probability.monotone_arrival
        (fun r (τ : ℕ → ℝ≥0) ↦ τ r) p.2.2 (Nat.succ_le_of_lt hgt)).trans hn.1)).false
  by_cases hex : ∃ n : ℕ, I n
  · obtain ⟨n₀, hn₀⟩ := hex
    have hzero : ∀ n ≠ n₀, jointStoppedTerm H f n p = 0 := fun n hne ↦ by
      simp only [jointStoppedTerm]; exact ite_eq_right_iff.mpr fun h ↦ absurd (hdisj h.1 hn₀) hne
    have htsum : jointStoppedIntegrand H f p = jointStoppedTerm H f n₀ p := tsum_eq_single n₀ hzero
    refine ⟨htsum ▸ hasSum_single n₀ hzero, ?_⟩
    rw [htsum]; simp only [jointStoppedTerm]; split_ifs
    · exact hM _
    · rw [abs_zero]; exact hM0
  · push Not at hex
    have hzero : ∀ n : ℕ, jointStoppedTerm H f n p = 0 := fun n ↦ by
      simp only [jointStoppedTerm]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (hex n)
    have htsum : jointStoppedIntegrand H f p = 0 := by simp [jointStoppedIntegrand, hzero]
    rw [htsum, abs_zero]; exact ⟨by simp [hzero], hM0⟩

private lemma jointStoppedIntegrand_eq_of_goodClock (k : K → K → ℝ) (H : Set K)
    [DecidablePred (· ∈ H)] (f : K → ℝ) {t : ℝ} (ht : 0 ≤ t) {ω : JumpSampleSpace K}
    (hω : GoodClock ω) : jointStoppedIntegrand H f (t, ω) =
      if ENNReal.ofReal t < escapeTime k H ω then f (jumpProcess k t ω) else 0 := by
  let n₀ : ℕ := TauCeti.Probability.renewalCountNat (fun m (τ : ℕ → ℝ≥0) ↦ τ m) t.toNNReal ω.2
  have hn₀_iff : ∀ n : ℕ, (TauCeti.Probability.arrival (fun m (τ : ℕ → ℝ≥0) ↦ τ m) n ω.2 ≤
      t.toNNReal ∧ t.toNNReal <
      TauCeti.Probability.arrival (fun m (τ : ℕ → ℝ≥0) ↦ τ m) (n + 1) ω.2) ↔ n = n₀ := fun n ↦ by
    rw [← TauCeti.Probability.renewalCountNat_eq_iff hω.2, eq_comm]
  rw [jointStoppedIntegrand, tsum_eq_single n₀ fun n hne ↦ by simp [jointStoppedTerm, hn₀_iff, hne]]
  simp only [jointStoppedTerm, hn₀_iff, true_and, jumpProcess_apply,
    TauCeti.Probability.renewalCountNat_comp (T := fun m (τ : ℕ → ℝ≥0) ↦ τ m) Prod.snd,
    ofReal_lt_escapeTime_iff_of_goodClock k ht hω, n₀]

variable [Fintype K]

/-- Expected stopped accumulation `∫ ω, pathAccumulation k H f ω ∂(jumpProcessLaw k x)`. -/
noncomputable def stoppedAccumulation (k : K → K → ℝ) (H : Set K) (f : K → ℝ) (x : K) : ℝ :=
  ∫ ω, pathAccumulation k H f ω ∂(jumpProcessLaw k x)

/-- Unapplied definitional expansion of `stoppedAccumulation`. -/
theorem stoppedAccumulation_def (k : K → K → ℝ) (H : Set K) (f : K → ℝ) :
    stoppedAccumulation k H f =
      fun x : K ↦ ∫ ω, pathAccumulation k H f ω ∂(jumpProcessLaw k x) := by rfl

/-- Pointwise evaluation formula for `stoppedAccumulation`. -/
@[grind =] theorem stoppedAccumulation_apply (k : K → K → ℝ) (H : Set K) (f : K → ℝ) (x : K) :
    stoppedAccumulation k H f x = ∫ ω, pathAccumulation k H f ω ∂(jumpProcessLaw k x) := by rfl

/-- `stoppedAccumulation` maps the zero observable to zero. -/
@[simp] theorem stoppedAccumulation_zero (k : K → K → ℝ) (H : Set K) (x : K) :
    stoppedAccumulation k H 0 x = 0 := by simp [stoppedAccumulation_apply, pathAccumulation_apply]

/-- Scalar homogeneity of `stoppedAccumulation` in the observable argument. -/
theorem stoppedAccumulation_smul (k : K → K → ℝ) (H : Set K) (c : ℝ) (f : K → ℝ) (x : K) :
    stoppedAccumulation k H (c • f) x = c * stoppedAccumulation k H f x := by
  simp only [stoppedAccumulation_apply, pathAccumulation_apply, Pi.smul_apply, smul_eq_mul,
    intervalIntegral.integral_const_mul, MeasureTheory.integral_const_mul]

/-- Outside `H`, `stoppedAccumulation k H f x = 0`. -/
theorem stoppedAccumulation_of_notMem (k : K → K → ℝ) {H : Set K} (f : K → ℝ) {x : K}
    (hx : x ∉ H) : stoppedAccumulation k H f x = 0 := by
  rw [stoppedAccumulation_apply]
  have hae : pathAccumulation k H f =ᵐ[jumpProcessLaw k x] 0 := by
    filter_upwards [ae_jumpProcess_zero k x] with ω h0
    simp only [pathAccumulation_apply, escapeTimeReal_apply,
      escapeTime_eq_zero_of_notMem (h0.symm ▸ hx), ENNReal.toReal_zero,
      intervalIntegral.integral_same, Pi.zero_apply]
  rw [MeasureTheory.integral_congr_ae hae, Pi.zero_def, MeasureTheory.integral_zero]

private lemma norm_stoppedSemigroup_mulVec_indicator_le {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (H : Set K) {t : ℝ} (ht : 0 ≤ t) {f : K → ℝ} {M : ℝ}
    (hf : ∀ z ∈ H, |f z| ≤ M) (x : K) : |(stoppedSemigroup k H t *ᵥ H.indicator f) x| ≤
      M * (stoppedSemigroup k H t *ᵥ H.indicator (fun _ ↦ (1 : ℝ))) x := by
  have hstoch := isStochasticMatrix_stoppedSemigroup hk H ht
  calc |(stoppedSemigroup k H t *ᵥ H.indicator f) x|
      ≤ ∑ y : K, |stoppedSemigroup k H t x y * H.indicator f y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : K, stoppedSemigroup k H t x y * |H.indicator f y| :=
        Finset.sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_of_nonneg (hstoch.nonneg x y)]
    _ ≤ ∑ y : K, stoppedSemigroup k H t x y * (M * H.indicator (fun _ ↦ (1 : ℝ)) y) := by
        refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (hstoch.nonneg x y)
        by_cases hy : y ∈ H
        · simpa [Set.indicator_of_mem hy] using hf y hy
        · simp [Set.indicator_of_notMem hy]
    _ = M * (stoppedSemigroup k H t *ᵥ H.indicator (fun _ ↦ (1 : ℝ))) x := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; congr 1; ext y; ring

/-- Integrability of `t ↦ (stoppedSemigroup k H t *ᵥ H.indicator f) x` on `Set.Ioi 0` when `Hᶜ` is
nonempty. -/
theorem integrableOn_stoppedSemigroup_mulVec_indicator {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {H : Set K} (hHc : Hᶜ.Nonempty) (f : K → ℝ) (x : K) :
    IntegrableOn (fun t : ℝ ↦ (stoppedSemigroup k H t *ᵥ H.indicator f) x)
      (Set.Ioi 0) volume := by
  have : Nonempty K := ⟨x⟩
  obtain ⟨C, _, c, hc, hdecay⟩ := exists_exp_decay_stoppedSemigroup hk hHc
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun z : K ↦ |f z|)
  have hM0 : 0 ≤ M := (abs_nonneg (f x)).trans
    (Finset.le_sup' (fun z : K ↦ |f z|) (Finset.mem_univ x))
  have hM : ∀ z ∈ H, |f z| ≤ M := fun z _ ↦ Finset.le_sup' (fun w : K ↦ |f w|) (Finset.mem_univ z)
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul (M * C)).mono'
    (continuous_stoppedSemigroup_mulVec_apply k H (H.indicator f) x).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]; exact Eventually.of_forall fun t ht ↦ by
    rw [Real.norm_eq_abs, mul_assoc]
    exact (norm_stoppedSemigroup_mulVec_indicator_le hk H (le_of_lt ht) hM x).trans
      (mul_le_mul_of_nonneg_left (hdecay t (le_of_lt ht) x) hM0)

private lemma integrable_jointStoppedIntegrand {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {H : Set K} [DecidablePred (· ∈ H)] (hHc : Hᶜ.Nonempty) (f : K → ℝ) (x : K) :
    Integrable (jointStoppedIntegrand H f)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (jumpProcessLaw k x)) := by
  have : Nonempty K := ⟨x⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun z : K ↦ |f z|)
  have hM0 : 0 ≤ M := (abs_nonneg (f x)).trans
    (Finset.le_sup' (fun z : K ↦ |f z|) (Finset.mem_univ x))
  have hM : ∀ z : K, |f z| ≤ M := fun z ↦ Finset.le_sup' (fun w : K ↦ |f w|) (Finset.mem_univ z)
  have hterm_meas : ∀ n : ℕ, Measurable (jointStoppedTerm H f n) := fun n ↦ by
    have ha : ∀ r : ℕ, Measurable fun p : ℝ × JumpSampleSpace K ↦
        TauCeti.Probability.arrival (fun m (τ : ℕ → ℝ≥0) ↦ τ m) r p.2.2 := fun r ↦
      (TauCeti.Probability.measurable_arrival (fun m ↦ measurable_pi_apply m) r).comp
        (measurable_snd.comp measurable_snd)
    have hu : Measurable fun p : ℝ × JumpSampleSpace K ↦ p.1.toNNReal :=
      measurable_real_toNNReal.comp measurable_fst
    have hmem : MeasurableSet {p : ℝ × JumpSampleSpace K | ∀ j ≤ n, (p.2.1 j).val ∈ H} := by
      rw [show {p : ℝ × JumpSampleSpace K | ∀ j ≤ n, (p.2.1 j).val ∈ H} =
          ⋂ j ∈ Finset.range (n + 1), {p : ℝ × JumpSampleSpace K | (p.2.1 j).val ∈ H} by
        ext p; simp [Finset.mem_range]]
      exact Finset.measurableSet_biInter _ fun j _ ↦
        measurableSet_preimage (t := {s : JumpState K | s.val ∈ H})
          ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
          (DiscreteMeasurableSpace.forall_measurableSet _)
    exact Measurable.ite (((measurableSet_le (ha n) hu).inter
      (measurableSet_lt hu (ha (n + 1)))).inter hmem)
      ((measurable_of_countable (fun s : JumpState K ↦ f s.val)).comp
        ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))) measurable_const
  have hΨ_meas : Measurable (jointStoppedIntegrand H f) :=
    measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum _ fun n _ ↦ hterm_meas n)
      (tendsto_pi_nhds.mpr fun p ↦
        (hasSum_jointStoppedTerm_and_bound H f hM0 hM p).1.tendsto_sum_nat)
  rw [MeasureTheory.integrable_prod_iff hΨ_meas.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun t ↦ Integrable.of_bound
    (hΨ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (hasSum_jointStoppedTerm_and_bound H f hM0 hM (t, ω)).2), ?_⟩
  have hnorm_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫ ω, ‖jointStoppedIntegrand H f (t, ω)‖ ∂(jumpProcessLaw k x) =
        (stoppedSemigroup k H t *ᵥ H.indicator (fun z ↦ |f z|)) x := fun t ht ↦ by
    rw [← integral_indicator_lt_escapeTime_eq_stoppedSemigroup hk H (le_of_lt ht) (fun z ↦ |f z|) x]
    refine MeasureTheory.integral_congr_ae ?_; filter_upwards [ae_goodClock k x] with ω hω
    rw [Real.norm_eq_abs, jointStoppedIntegrand_eq_of_goodClock k H f (le_of_lt ht) hω]
    split_ifs <;> simp
  exact (integrableOn_stoppedSemigroup_mulVec_indicator hk hHc (fun z ↦ |f z|) x).congr_fun
    (fun t ht ↦ (hnorm_eq t ht).symm) measurableSet_Ioi

/-- When `Hᶜ` is nonempty, `pathAccumulation k H f` is integrable under `jumpProcessLaw k x`. -/
theorem integrable_pathAccumulation {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {H : Set K}
    (hHc : Hᶜ.Nonempty) (f : K → ℝ) (x : K) :
    Integrable (pathAccumulation k H f) (jumpProcessLaw k x) := by
  classical
  refine (integrable_jointStoppedIntegrand hk hHc f x).swap.integral_prod_left.congr ?_
  filter_upwards [ae_goodClock k x, ae_escapeTime_lt_top hk hHc x] with ω hω hfin
  rw [pathAccumulation_eq_setIntegral_Ioi_of_lt_top k f hfin]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
    jointStoppedIntegrand_eq_of_goodClock k H f (le_of_lt ht) hω

/-- Semigroup integral representation of the stopped accumulation: when `Hᶜ` is nonempty,
`stoppedAccumulation k H f x = ∫ t in Set.Ioi 0, (stoppedSemigroup k H t *ᵥ H.indicator f) x`. -/
theorem stoppedAccumulation_eq_integral_stoppedSemigroup {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {H : Set K} (hHc : Hᶜ.Nonempty) (f : K → ℝ) (x : K) :
    stoppedAccumulation k H f x =
      ∫ t in Set.Ioi (0 : ℝ), (stoppedSemigroup k H t *ᵥ H.indicator f) x := by
  classical
  have hjoint := integrable_jointStoppedIntegrand hk hHc f x
  have hlhs : stoppedAccumulation k H f x =
      ∫ ω, (∫ t in Set.Ioi (0 : ℝ), jointStoppedIntegrand H f (t, ω)) ∂(jumpProcessLaw k x) := by
    rw [stoppedAccumulation_apply]; refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_goodClock k x, ae_escapeTime_lt_top hk hHc x] with ω hω hfin
    rw [pathAccumulation_eq_setIntegral_Ioi_of_lt_top k f hfin]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      (jointStoppedIntegrand_eq_of_goodClock k H f (le_of_lt ht) hω).symm
  have hrhs : ∫ t in Set.Ioi (0 : ℝ),
      (∫ ω, jointStoppedIntegrand H f (t, ω) ∂(jumpProcessLaw k x)) =
      ∫ t in Set.Ioi (0 : ℝ), (stoppedSemigroup k H t *ᵥ H.indicator f) x :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [← integral_indicator_lt_escapeTime_eq_stoppedSemigroup hk H (le_of_lt ht) f x]
      refine MeasureTheory.integral_congr_ae ?_; filter_upwards [ae_goodClock k x] with ω hω
        using jointStoppedIntegrand_eq_of_goodClock k H f (le_of_lt ht) hω
  exact hlhs.trans ((MeasureTheory.integral_prod_symm _ hjoint).symm.trans
    ((MeasureTheory.integral_prod _ hjoint).trans hrhs))

/-- Additivity of `stoppedAccumulation` in the observable argument when `Hᶜ` is nonempty. -/
theorem stoppedAccumulation_add {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {H : Set K}
    (hHc : Hᶜ.Nonempty) (f₁ f₂ : K → ℝ) (x : K) : stoppedAccumulation k H (f₁ + f₂) x =
      stoppedAccumulation k H f₁ x + stoppedAccumulation k H f₂ x := by
  rw [stoppedAccumulation_eq_integral_stoppedSemigroup hk hHc,
    stoppedAccumulation_eq_integral_stoppedSemigroup hk hHc,
    stoppedAccumulation_eq_integral_stoppedSemigroup hk hHc,
    ← MeasureTheory.integral_add (integrableOn_stoppedSemigroup_mulVec_indicator hk hHc f₁ x)
      (integrableOn_stoppedSemigroup_mulVec_indicator hk hHc f₂ x)]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [Set.indicator_add', Matrix.mulVec_add, Pi.add_apply]

/-- Subtraction linearity of `stoppedAccumulation` in the observable when `Hᶜ` is nonempty. -/
theorem stoppedAccumulation_sub {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {H : Set K}
    (hHc : Hᶜ.Nonempty) (f₁ f₂ : K → ℝ) (x : K) : stoppedAccumulation k H (f₁ - f₂) x =
      stoppedAccumulation k H f₁ x - stoppedAccumulation k H f₂ x := by
  rw [show f₁ - f₂ = f₁ + (-1 : ℝ) • f₂ by ext z; simp [sub_eq_add_neg],
    stoppedAccumulation_add hk hHc, stoppedAccumulation_smul]; ring

/-- Nonnegativity of `stoppedAccumulation k H f x` when `Hᶜ` is nonempty and `0 ≤ f` on `H`. -/
theorem stoppedAccumulation_nonneg {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {H : Set K}
    (hHc : Hᶜ.Nonempty) {f : K → ℝ} (hf : ∀ z ∈ H, 0 ≤ f z) (x : K) :
    0 ≤ stoppedAccumulation k H f x := by
  rw [stoppedAccumulation_eq_integral_stoppedSemigroup hk hHc]
  refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
  rw [show (0 : ℝ) = (stoppedSemigroup k H t *ᵥ 0) x by simp]
  refine stoppedSemigroup_mulVec_mono hk H (le_of_lt ht) (fun z ↦ ?_) x
  by_cases hz : z ∈ H
  · simpa [Set.indicator_of_mem hz] using hf z hz
  · simp [Set.indicator_of_notMem hz]

/-- Supremum norm bound `|stoppedAccumulation k H f x| ≤ M * stoppedAccumulation k H 1 x` whenever
`Hᶜ` is nonempty and `|f z| ≤ M` for all `z ∈ H`. -/
theorem abs_stoppedAccumulation_le {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {H : Set K}
    (hHc : Hᶜ.Nonempty) {f : K → ℝ} {M : ℝ} (hf : ∀ z ∈ H, |f z| ≤ M) (x : K) :
    |stoppedAccumulation k H f x| ≤ M * stoppedAccumulation k H (fun _ ↦ 1) x := by
  by_cases hx : x ∈ H
  · rw [stoppedAccumulation_eq_integral_stoppedSemigroup hk hHc f x,
      stoppedAccumulation_eq_integral_stoppedSemigroup hk hHc (fun _ ↦ 1) x,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.abs_integral_le_integral_abs.trans (MeasureTheory.integral_mono_ae
      (integrableOn_stoppedSemigroup_mulVec_indicator hk hHc f x).abs
      ((integrableOn_stoppedSemigroup_mulVec_indicator hk hHc (fun _ ↦ 1) x).const_mul M) ?_)
    change ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), |(stoppedSemigroup k H t *ᵥ H.indicator f) x| ≤
      M * (stoppedSemigroup k H t *ᵥ H.indicator (fun _ ↦ (1 : ℝ))) x
    rw [ae_restrict_iff' measurableSet_Ioi]; exact Eventually.of_forall fun t ht ↦
      norm_stoppedSemigroup_mulVec_indicator_le hk H (le_of_lt ht) hf x
  · rw [stoppedAccumulation_of_notMem k _ hx, stoppedAccumulation_of_notMem k _ hx]; simp

/-- Operator form of the stopped Poisson equation: when `Hᶜ` is nonempty,
`stoppedGenerator k H *ᵥ stoppedAccumulation k H f = -H.indicator f`. -/
theorem stoppedGenerator_mulVec_stoppedAccumulation {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {H : Set K} (hHc : Hᶜ.Nonempty) (f : K → ℝ) :
    stoppedGenerator k H *ᵥ stoppedAccumulation k H f = -H.indicator f := by
  have : Nonempty K := ⟨hHc.some⟩
  obtain ⟨C, _, c, hc, hdecay⟩ := exists_exp_decay_stoppedSemigroup hk hHc
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun z : K ↦ |f z|)
  have hM0 : 0 ≤ M := (abs_nonneg (f hHc.some)).trans
    (Finset.le_sup' (fun z : K ↦ |f z|) (Finset.mem_univ hHc.some))
  have hM : ∀ z ∈ H, |f z| ≤ M := fun z _ ↦ Finset.le_sup' (fun w : K ↦ |f w|) (Finset.mem_univ z)
  ext x
  have hlhs : (stoppedGenerator k H *ᵥ stoppedAccumulation k H f) x = ∫ t in Set.Ioi (0 : ℝ),
      (stoppedGenerator k H *ᵥ (stoppedSemigroup k H t *ᵥ H.indicator f)) x := by
    conv_lhs => rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ y ∈ (Finset.univ : Finset K),
        stoppedGenerator k H x y * stoppedAccumulation k H f y = ∫ t in Set.Ioi (0 : ℝ),
          stoppedGenerator k H x y * (stoppedSemigroup k H t *ᵥ H.indicator f) y := fun y _ ↦ by
      rw [stoppedAccumulation_eq_integral_stoppedSemigroup hk hHc f y,
        MeasureTheory.integral_const_mul]
    rw [Finset.sum_congr rfl hterm, ← MeasureTheory.integral_finsetSum _ fun y _ ↦
      (integrableOn_stoppedSemigroup_mulVec_indicator hk hHc f y).const_mul _]; rfl
  have hg'_int : IntegrableOn
      (fun t : ℝ ↦ (stoppedGenerator k H *ᵥ (stoppedSemigroup k H t *ᵥ H.indicator f)) x)
      (Set.Ioi 0) volume := by
    change IntegrableOn
      (fun t : ℝ ↦ ∑ y : K, stoppedGenerator k H x y * (stoppedSemigroup k H t *ᵥ H.indicator f) y)
      (Set.Ioi 0) volume
    exact MeasureTheory.integrable_finsetSum _ fun y _ ↦
      (integrableOn_stoppedSemigroup_mulVec_indicator hk hHc f y).const_mul _
  have htend : Tendsto (fun t : ℝ ↦ (stoppedSemigroup k H t *ᵥ H.indicator f) x)
      atTop (nhds 0) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ (M * C) * Real.exp (-c * t)) atTop (nhds 0) := by
      simpa [mul_zero] using ((Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)).const_mul (M * C))
    refine squeeze_zero_norm' ?_ hexp0; filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, mul_assoc]
    exact (norm_stoppedSemigroup_mulVec_indicator_le hk H ht hM x).trans
      (mul_le_mul_of_nonneg_left (hdecay t ht x) hM0)
  rw [hlhs, MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_stoppedSemigroup_mulVec_apply k H (H.indicator f) x t) hg'_int htend,
    stoppedSemigroup_zero_mulVec, zero_sub, Pi.neg_apply]

/-- Inside `H`, `stoppedAccumulation k H f` solves `applyGenerator k V x + f x = 0` for nonempty
`Hᶜ`. -/
theorem applyGenerator_stoppedAccumulation_add_eq_zero {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {H : Set K} (hHc : Hᶜ.Nonempty) (f : K → ℝ) {x : K}
    (hx : x ∈ H) : applyGenerator k (stoppedAccumulation k H f) x + f x = 0 := by
  have h := congr_fun (stoppedGenerator_mulVec_stoppedAccumulation hk hHc f) x
  rw [stoppedGenerator_mulVec_of_mem hx, Pi.neg_apply, Set.indicator_of_mem hx] at h; linarith

/-- Uniqueness of the stopped Poisson equation: if `Hᶜ` is nonempty and `U : K → ℝ` satisfies
`applyGenerator k U x + f x = 0` on `H` and vanishes outside `H`, then
`U = stoppedAccumulation k H f`. -/
theorem eq_stoppedAccumulation_of_poisson {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {H : Set K} (hHc : Hᶜ.Nonempty) {f U : K → ℝ}
    (hH : ∀ x ∈ H, applyGenerator k U x + f x = 0) (hHc_zero : ∀ x ∉ H, U x = 0) :
    U = stoppedAccumulation k H f := by
  have : Nonempty K := ⟨hHc.some⟩
  let W : K → ℝ := U - stoppedAccumulation k H f
  have hW_ind : H.indicator W = W := by
    ext z; by_cases hz : z ∈ H
    · exact Set.indicator_of_mem hz W
    · simp [W, Set.indicator_of_notMem hz, hHc_zero z hz, stoppedAccumulation_of_notMem k f hz]
  have hLW : stoppedGenerator k H *ᵥ W = 0 := by
    ext z; by_cases hz : z ∈ H
    · rw [stoppedGenerator_mulVec_of_mem hz, applyGenerator_sub, Pi.sub_apply, Pi.zero_apply]
      linarith [hH z hz, applyGenerator_stoppedAccumulation_add_eq_zero hk hHc f hz]
    · rw [stoppedGenerator_mulVec_of_notMem hz, Pi.zero_apply]
  obtain ⟨C, _, c, hc, hdecay⟩ := exists_exp_decay_stoppedSemigroup hk hHc
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun z : K ↦ |W z|)
  have hM0 : 0 ≤ M := (abs_nonneg (W hHc.some)).trans
    (Finset.le_sup' (fun z : K ↦ |W z|) (Finset.mem_univ hHc.some))
  have hM : ∀ z ∈ H, |W z| ≤ M := fun z _ ↦ Finset.le_sup' (fun w : K ↦ |W w|) (Finset.mem_univ z)
  ext x
  have hconst : ∀ t : ℝ, (stoppedSemigroup k H t *ᵥ W) x = W x := fun t ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (stoppedSemigroup k H r *ᵥ W) x) 0 s := fun s ↦ by
      simpa [hLW] using hasDerivAt_stoppedSemigroup_mulVec_apply_backward k H W x s
    simpa using is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) t 0
  have habs_le : ∀ t : ℝ, 0 ≤ t → |W x| ≤ (M * C) * Real.exp (-c * t) := fun t ht ↦ by
    rw [← hconst t, ← hW_ind, mul_assoc]
    exact (norm_stoppedSemigroup_mulVec_indicator_le hk H ht hM x).trans
      (mul_le_mul_of_nonneg_left (hdecay t ht x) hM0)
  have htend : Tendsto (fun n : ℕ ↦ (M * C) * Real.exp (-c * (n : ℝ))) atTop (nhds 0) := by
    simpa [mul_zero] using ((Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop)).const_mul
        (M * C))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ habs_le (n : ℝ) (Nat.cast_nonneg n))
    (abs_nonneg _)))

/-- Predicate that `U : K → ℝ` solves `applyGenerator k U x + f x = 0` on `H` with boundary values
`U x = g x` outside `H`. -/
def IsBoundaryPoissonSolution (k : K → K → ℝ) (H : Set K) (f g U : K → ℝ) : Prop :=
  (∀ x ∈ H, applyGenerator k U x + f x = 0) ∧ (∀ x ∉ H, U x = g x)

/-- Definitional expansion of `IsBoundaryPoissonSolution`. -/
theorem isBoundaryPoissonSolution_def (k : K → K → ℝ) (H : Set K) (f g U : K → ℝ) :
    IsBoundaryPoissonSolution k H f g U =
      ((∀ x ∈ H, applyGenerator k U x + f x = 0) ∧ (∀ x ∉ H, U x = g x)) := by rfl

/-- Unfolding equivalence for `IsBoundaryPoissonSolution`. -/
@[simp, grind =] theorem isBoundaryPoissonSolution_iff {k : K → K → ℝ} {H : Set K}
    {f g U : K → ℝ} : IsBoundaryPoissonSolution k H f g U ↔
      (∀ x ∈ H, applyGenerator k U x + f x = 0) ∧ (∀ x ∉ H, U x = g x) := by rfl

/-- Unique solvability of the general boundary-value Poisson equation for nonempty `Hᶜ`. -/
theorem existsUnique_isBoundaryPoissonSolution {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {H : Set K} (hHc : Hᶜ.Nonempty) (f g : K → ℝ) :
    ∃! U : K → ℝ, IsBoundaryPoissonSolution k H f g U := by
  let g₀ : K → ℝ := Hᶜ.indicator g
  let U₀ : K → ℝ := g₀ + stoppedAccumulation k H (f + applyGenerator k g₀)
  refine ⟨U₀, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun U ⟨hUH, hUHc⟩ ↦ ?_⟩
  · have h := applyGenerator_stoppedAccumulation_add_eq_zero hk hHc (f + applyGenerator k g₀) hx
    rw [applyGenerator_add, Pi.add_apply]; simp only [Pi.add_apply] at h; linarith
  · simp [U₀, g₀, Set.indicator_of_mem (Set.mem_compl hx) g, stoppedAccumulation_of_notMem k _ hx]
  · have hdiff : U - g₀ = stoppedAccumulation k H (f + applyGenerator k g₀) :=
      eq_stoppedAccumulation_of_poisson hk hHc
        (fun x hx ↦ by rw [applyGenerator_sub, Pi.sub_apply, Pi.add_apply]; linarith [hUH x hx])
        (fun x hx ↦ by simp [g₀, hUHc x hx, Set.indicator_of_mem (Set.mem_compl hx) g])
    ext x; have hx_eq := congr_fun hdiff x; simp only [Pi.sub_apply] at hx_eq
    simp only [U₀, Pi.add_apply]; linarith

end StoppedAccumulationAndPoisson

end Papers.arxiv_2310_19219
