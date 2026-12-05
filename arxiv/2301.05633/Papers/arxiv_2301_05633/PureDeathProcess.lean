module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Experimenting with the Dym-Luks Ball and Cell Game (almost) Sixty Years Later",
   arXiv:2301.05633, https://arxiv.org/abs/2301.05633. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Probability.GeneratingFunction
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Pure-Death Markov Process and Longevity Moments

This module formalizes the general pure-death Markov process approximation of the Dym–Luks ball
and cell game, its decomposition into independent geometric sojourn times via the strong Markov
property, its probability generating function recurrence and product formula, its exact
expectation and variance formulas, and the explicit geometric specialization `a(r) = α^r`
(`0 < α < 1`) with limiting coefficient of variation `√((1 - α) / (1 + α))`.

All results are proved under standard Lean axioms.

## Main declarations

* `pureDeathStepPMF`, `pureDeathKernel`, `pureDeathChainLaw`, `pureDeathDuration`,
  `pureDeathDuration_renewal`, `pureDeathDuration_map_eq_geomSojourn_sum`, `pureDeathPGF`,
  `pureDeathMean_eq_sum`, `pureDeathVariance_eq_sum`, `geomPureDeathMean_eq`,
  `geomPureDeathVariance_eq`, `tendsto_geomPureDeathCoeffVar`.

## Source correspondence
`arXiv:2301.05633v1`, `main.tex` lines 234–277 (pure-death process and `a(r) = α^r`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_05633

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

private lemma Icc_one_succ (r : ℕ) :
    Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma ha_Icc_prev {P : ℕ → Prop} {r : ℕ} (ha : ∀ i ∈ Finset.Icc 1 (r + 1), P i) :
    ∀ i ∈ Finset.Icc 1 r, P i := fun i hi ↦
  ha i (Finset.Icc_subset_Icc_right (Nat.le_succ r) hi)

private lemma sum_fin_succ_eq_Icc {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → M) :
    (∑ i : Fin r, f (i.1 + 1)) = ∑ j ∈ Finset.Icc 1 r, f j := by
  refine Finset.sum_bij (fun (i : Fin r) _ ↦ i.1 + 1)
    (fun i _ ↦ by rw [Finset.mem_Icc]; omega)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
      by rw [Finset.mem_Icc] at hj; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private lemma prod_fin_succ_eq_Icc {M : Type*} [CommMonoid M] (r : ℕ) (f : ℕ → M) :
    (∏ i : Fin r, f (i.1 + 1)) = ∏ j ∈ Finset.Icc 1 r, f j := by
  refine Finset.prod_bij (fun (i : Fin r) _ ↦ i.1 + 1)
    (fun i _ ↦ by rw [Finset.mem_Icc]; omega) (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
      by rw [Finset.mem_Icc] at hj; dsimp; omega⟩) (fun _ _ ↦ rfl)

/-! ### 1. Pure-death transition PMF, kernel, and Markov chain law -/

/-- Clamps a real number `p` into the unit interval `[0, 1]`. -/
def geomExtraParam (p : ℝ) : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one p

theorem geomExtraParam_def :
    geomExtraParam = fun p ↦ Set.projIcc (0 : ℝ) 1 zero_le_one p := by rfl

theorem geomExtraParam_apply (p : ℝ) :
    geomExtraParam p = Set.projIcc (0 : ℝ) 1 zero_le_one p := by rfl

@[simp]
theorem coe_geomExtraParam_of_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (geomExtraParam p : ℝ) = p :=
  congrArg Subtype.val (Set.projIcc_val (h := zero_le_one) ⟨p, hp0, hp1⟩)

theorem geomExtraParam_ne_zero {p : ℝ} (hp0 : 0 < p) : geomExtraParam p ≠ 0 := by
  rw [geomExtraParam_apply, Ne, projIcc_eq_zero]; linarith

/-- One-step transition `PMF ℕ` of the pure-death chain with step-down probabilities `a : ℕ → ℝ`:
state `0` is absorbing (`0 - 1 = 0`), and for `r ≥ 1` the state jumps to `r - 1` with
probability `a r` (clamped to `[0, 1]`) and stays at `r` with probability `1 - a r`. -/
def pureDeathStepPMF (a : ℕ → ℝ) (r : ℕ) : PMF ℕ :=
  (bernoulliMeasure (r - 1) r (geomExtraParam (a r))).toPMF

theorem pureDeathStepPMF_def (a : ℕ → ℝ) :
    pureDeathStepPMF a =
      fun r ↦ (bernoulliMeasure (r - 1) r (geomExtraParam (a r))).toPMF := by rfl

@[simp]
theorem pureDeathStepPMF_toMeasure (a : ℕ → ℝ) (r : ℕ) :
    (pureDeathStepPMF a r).toMeasure = bernoulliMeasure (r - 1) r (geomExtraParam (a r)) :=
  Measure.toPMF_toMeasure (μ := bernoulliMeasure (r - 1) r (geomExtraParam (a r)))

@[simp]
theorem pureDeathStepPMF_zero (a : ℕ → ℝ) : pureDeathStepPMF a 0 = PMF.pure 0 := by
  ext y
  rw [pureDeathStepPMF, Measure.toPMF_apply, Nat.zero_sub, bernoulliMeasure_self_eq_dirac,
    Measure.dirac_apply' _ (measurableSet_singleton y), PMF.pure_apply]
  by_cases hy : y = 0 <;> simp [hy]

theorem pureDeathStepPMF_zero_apply (a : ℕ → ℝ) (y : ℕ) :
    pureDeathStepPMF a 0 y = if y = 0 then 1 else 0 := by
  rw [pureDeathStepPMF_zero, PMF.pure_apply]; split_ifs <;> rfl

theorem pureDeathStepPMF_apply_pred {a : ℕ → ℝ} {r : ℕ} (hr : 1 ≤ r)
    (ha0 : 0 ≤ a r) (ha1 : a r ≤ 1) :
    pureDeathStepPMF a r (r - 1) = ENNReal.ofReal (a r) := by
  have hne : r ∉ ({r - 1} : Set ℕ) := by simp; omega
  rw [pureDeathStepPMF, Measure.toPMF_apply,
    bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl hne]
  have hval : (unitInterval.toNNReal (geomExtraParam (a r)) : ℝ) = a r :=
    coe_geomExtraParam_of_mem ha0 ha1
  rw [← ENNReal.ofReal_coe_nnreal, hval]

theorem pureDeathStepPMF_apply_self {a : ℕ → ℝ} {r : ℕ} (hr : 1 ≤ r)
    (ha0 : 0 ≤ a r) (ha1 : a r ≤ 1) :
    pureDeathStepPMF a r r = ENNReal.ofReal (1 - a r) := by
  have hne : r - 1 ∉ ({r} : Set ℕ) := by simp; omega
  rw [pureDeathStepPMF, Measure.toPMF_apply,
    bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) hne rfl]
  have hval : (unitInterval.toNNReal (unitInterval.symm (geomExtraParam (a r))) : ℝ) =
      1 - a r := by
    change (unitInterval.symm (geomExtraParam (a r)) : ℝ) = 1 - a r
    rw [unitInterval.coe_symm_eq, coe_geomExtraParam_of_mem ha0 ha1]
  rw [← ENNReal.ofReal_coe_nnreal, hval]

theorem pureDeathStepPMF_apply_of_ne {a : ℕ → ℝ} {r y : ℕ}
    (hy1 : y ≠ r - 1) (hy2 : y ≠ r) : pureDeathStepPMF a r y = 0 := by
  rw [pureDeathStepPMF, Measure.toPMF_apply,
    bernoulliMeasure_apply_of_notMem_of_notMem _ (measurableSet_singleton _)
      (by simp [hy1.symm]) (by simp [hy2.symm])]

/-- Markov kernel on `ℕ` associated with `pureDeathStepPMF a`. -/
def pureDeathKernel (a : ℕ → ℝ) : Kernel ℕ ℕ := Kernel.ofPMF (pureDeathStepPMF a)

theorem pureDeathKernel_def (a : ℕ → ℝ) :
    pureDeathKernel a = Kernel.ofPMF (pureDeathStepPMF a) := by rfl

instance instIsMarkovKernelPureDeathKernel (a : ℕ → ℝ) :
    IsMarkovKernel (pureDeathKernel a) := by
  rw [pureDeathKernel_def]; infer_instance

@[simp]
theorem pureDeathKernel_apply (a : ℕ → ℝ) (r : ℕ) :
    pureDeathKernel a r = (pureDeathStepPMF a r).toMeasure :=
  Kernel.ofPMF_apply (pureDeathStepPMF a) r

theorem pureDeathKernel_apply_singleton (a : ℕ → ℝ) (r y : ℕ) :
    pureDeathKernel a r {y} = pureDeathStepPMF a r y :=
  Kernel.ofPMF_apply_singleton (pureDeathStepPMF a) r y

/-- Path-space probability measure of the pure-death Markov chain started at `r`. -/
def pureDeathChainLaw (a : ℕ → ℝ) (r : ℕ) : Measure (ℕ → ℕ) :=
  markovChainLaw (Measure.dirac r) (pureDeathKernel a)

theorem pureDeathChainLaw_def (a : ℕ → ℝ) (r : ℕ) :
    pureDeathChainLaw a r = markovChainLaw (Measure.dirac r) (pureDeathKernel a) := by rfl

instance instIsProbabilityMeasurePureDeathChainLaw (a : ℕ → ℝ) (r : ℕ) :
    IsProbabilityMeasure (pureDeathChainLaw a r) := by
  rw [pureDeathChainLaw_def]; infer_instance

/-- First visit stopping time (in `WithTop ℕ`) of the coordinate process on `ℕ → ℕ` to `s`. -/
def pureDeathFirstVisit (s : ℕ) (ω : ℕ → ℕ) : WithTop ℕ :=
  hittingAfter (fun n (x : ℕ → ℕ) ↦ x n) {s} 0 ω

theorem pureDeathFirstVisit_def (s : ℕ) :
    pureDeathFirstVisit s = hittingAfter (fun n (x : ℕ → ℕ) ↦ x n) {s} 0 := by rfl

@[simp]
theorem pureDeathFirstVisit_apply (s : ℕ) (ω : ℕ → ℕ) :
    pureDeathFirstVisit s ω = hittingAfter (fun n (x : ℕ → ℕ) ↦ x n) {s} 0 ω := by rfl

theorem isStoppingTime_pureDeathFirstVisit (s : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℕ)) (pureDeathFirstVisit s) := by
  rw [pureDeathFirstVisit_def]
  exact Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton s)

/-- `ℕ`-valued first visit time to state `s` (defaulting to `0` on `{⊤}`). -/
def pureDeathHitTime (s : ℕ) (ω : ℕ → ℕ) : ℕ := (pureDeathFirstVisit s ω).untopD 0

theorem pureDeathHitTime_def (s : ℕ) :
    pureDeathHitTime s = fun ω ↦ (pureDeathFirstVisit s ω).untopD 0 := by rfl

@[simp]
theorem pureDeathHitTime_apply (s : ℕ) (ω : ℕ → ℕ) :
    pureDeathHitTime s ω = (pureDeathFirstVisit s ω).untopD 0 := by rfl

theorem measurable_pureDeathHitTime (s : ℕ) : Measurable (pureDeathHitTime s) :=
  (measurable_of_countable fun x : WithTop ℕ ↦ x.untopD 0).comp
    (isStoppingTime_pureDeathFirstVisit s).measurable'

/-- Absorption time (duration / longevity) `D_r` to reach `0` on path space `ℕ → ℕ`. -/
def pureDeathDuration (ω : ℕ → ℕ) : ℕ := pureDeathHitTime 0 ω

theorem pureDeathDuration_def : pureDeathDuration = pureDeathHitTime 0 := by rfl

@[simp]
theorem pureDeathDuration_apply (ω : ℕ → ℕ) : pureDeathDuration ω = pureDeathHitTime 0 ω := by rfl

theorem measurable_pureDeathDuration : Measurable pureDeathDuration := by
  rw [pureDeathDuration_def]; exact measurable_pureDeathHitTime 0

private lemma pureDeathHitTime_of_firstVisit_coe {s m : ℕ} {ω : ℕ → ℕ}
    (h : pureDeathFirstVisit s ω = (m : WithTop ℕ)) : pureDeathHitTime s ω = m := by
  rw [pureDeathHitTime_apply, h]; rfl

private lemma pureDeathHitTime_eq_iff_firstVisit_coe {s m : ℕ} {ω : ℕ → ℕ}
    (hne : pureDeathFirstVisit s ω ≠ ⊤) :
    pureDeathHitTime s ω = m ↔ pureDeathFirstVisit s ω = (m : WithTop ℕ) := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← ht, pureDeathHitTime_of_firstVisit_coe ht.symm]; exact WithTop.coe_inj.symm

/-! ### Independent geometric sojourn model on `Fin r → ℕ` -/

/-- Product probability measure of extra failures `k : Fin r → ℕ` before each step down from
`i + 1` to `i` (`i : Fin r`). -/
def geomSojournExtraLaw (a : ℕ → ℝ) (r : ℕ) : Measure (Fin r → ℕ) :=
  Measure.pi fun i : Fin r ↦ geometricMeasure (geomExtraParam (a (i.1 + 1)))

theorem geomSojournExtraLaw_def (a : ℕ → ℝ) (r : ℕ) :
    geomSojournExtraLaw a r =
      Measure.pi fun i : Fin r ↦ geometricMeasure (geomExtraParam (a (i.1 + 1))) := by rfl

instance instIsProbabilityMeasureGeomSojournExtraLaw (a : ℕ → ℝ) (r : ℕ) :
    IsProbabilityMeasure (geomSojournExtraLaw a r) := by
  rw [geomSojournExtraLaw_def]; infer_instance

private lemma measurePreserving_eval_geomSojourn (a : ℕ → ℝ) (r : ℕ) (i : Fin r) :
    MeasurePreserving (Function.eval i) (geomSojournExtraLaw a r)
      (geometricMeasure (geomExtraParam (a (i.1 + 1)))) := by
  rw [geomSojournExtraLaw_def]
  exact measurePreserving_eval (μ := fun j : Fin r ↦
    geometricMeasure (geomExtraParam (a (j.1 + 1)))) i

/-- `PMF` on `Fin r → ℕ` corresponding to `geomSojournExtraLaw a r`. -/
def geomSojournExtraPMF (a : ℕ → ℝ) (r : ℕ) : PMF (Fin r → ℕ) := (geomSojournExtraLaw a r).toPMF

theorem geomSojournExtraPMF_def (a : ℕ → ℝ) (r : ℕ) :
    geomSojournExtraPMF a r = (geomSojournExtraLaw a r).toPMF := by rfl

@[simp]
theorem geomSojournExtraPMF_toMeasure (a : ℕ → ℝ) (r : ℕ) :
    (geomSojournExtraPMF a r).toMeasure = geomSojournExtraLaw a r := by
  rw [geomSojournExtraPMF_def]; exact Measure.toPMF_toMeasure (μ := geomSojournExtraLaw a r)

theorem geomSojournExtraLaw_singleton {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) (k : Fin r → ℕ) :
    geomSojournExtraLaw a r {k} =
      ∏ i : Fin r, ENNReal.ofReal ((1 - a (i.1 + 1)) ^ (k i) * a (i.1 + 1)) := by
  have hsing : ({k} : Set (Fin r → ℕ)) = Set.univ.pi fun i : Fin r ↦ {k i} := by
    ext x; simp [funext_iff]
  rw [geomSojournExtraLaw_def, hsing, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases ha (i.1 + 1) (by rw [Finset.mem_Icc]; omega) with ⟨hi0, hi1⟩
  rw [geometricMeasure_singleton (geomExtraParam_ne_zero hi0), coe_geomExtraParam_of_mem hi0.le hi1]

theorem geomSojournExtraPMF_apply {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) (k : Fin r → ℕ) :
    geomSojournExtraPMF a r k =
      ∏ i : Fin r, ENNReal.ofReal ((1 - a (i.1 + 1)) ^ (k i) * a (i.1 + 1)) := by
  rw [geomSojournExtraPMF_def, Measure.toPMF_apply, geomSojournExtraLaw_singleton ha k]

/-- Waiting time `G_{i+1} = k i + 1` on `{1, 2, ...}` indexed by `i : Fin r`. -/
def geomSojournFin (r : ℕ) (i : Fin r) (k : Fin r → ℕ) : ℕ := k i + 1

theorem geomSojournFin_def (r : ℕ) (i : Fin r) : geomSojournFin r i = fun k ↦ k i + 1 := by rfl

@[simp]
theorem geomSojournFin_apply (r : ℕ) (i : Fin r) (k : Fin r → ℕ) :
    geomSojournFin r i k = k i + 1 := by rfl

/-- Waiting time `G_i` (`1 ≤ i ≤ r`) on `{1, 2, ...}` indexed by `i : ℕ`. -/
def geomSojourn (r : ℕ) (i : ℕ) (k : Fin r → ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ r then k ⟨i - 1, by omega⟩ + 1 else 0

theorem geomSojourn_def (r : ℕ) (i : ℕ) :
    geomSojourn r i =
      fun k ↦ if h : 1 ≤ i ∧ i ≤ r then k ⟨i - 1, by omega⟩ + 1 else 0 := by rfl

@[simp]
theorem geomSojourn_apply_of_mem {r i : ℕ} (hi : i ∈ Finset.Icc 1 r) (k : Fin r → ℕ) :
    geomSojourn r i k = k ⟨i - 1, by rw [Finset.mem_Icc] at hi; omega⟩ + 1 := by
  rw [Finset.mem_Icc] at hi; simp [geomSojourn, hi]

theorem sum_geomSojourn_Icc_eq_sum_geomSojournFin (r : ℕ) (k : Fin r → ℕ) :
    ∑ i ∈ Finset.Icc 1 r, geomSojourn r i k = ∑ i : Fin r, geomSojournFin r i k := by
  rw [← sum_fin_succ_eq_Icc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 + 1 ∈ Finset.Icc 1 r := by rw [Finset.mem_Icc]; omega
  simp

theorem iIndepFun_geomSojournFin (a : ℕ → ℝ) (r : ℕ) :
    iIndepFun (geomSojournFin r) (geomSojournExtraLaw a r) := by
  rw [geomSojournExtraLaw_def]; exact iIndepFun_pi fun _ ↦ (measurable_id.add_const 1).aemeasurable

theorem geomSojourn_real_eq {a : ℕ → ℝ} {r i m : ℕ}
    (ha : ∀ j ∈ Finset.Icc 1 r, 0 < a j ∧ a j ≤ 1)
    (hi : i ∈ Finset.Icc 1 r) (hm : 1 ≤ m) :
    (geomSojournExtraLaw a r).real {k | geomSojourn r i k = m} =
      (1 - a i) ^ (m - 1) * a i := by
  have hi' := Finset.mem_Icc.mp hi
  let idx : Fin r := ⟨i - 1, by omega⟩
  have hidx : idx.1 + 1 = i := by dsimp [idx]; omega
  have hmp := measurePreserving_eval_geomSojourn a r idx
  have hset : {k : Fin r → ℕ | geomSojourn r i k = m} =
      (Function.eval idx) ⁻¹' ({m - 1} : Set ℕ) := by
    ext k; simp only [geomSojourn_apply_of_mem hi, Set.mem_preimage, Function.eval]
    change k idx + 1 = m ↔ k idx = m - 1; omega
  rw [hset, Measure.real_def, hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    ← Measure.real_def, hidx]
  rcases ha i hi with ⟨ha0, ha1⟩
  rw [geometricMeasure_real_singleton (geomExtraParam_ne_zero ha0),
    coe_geomExtraParam_of_mem ha0.le ha1]

/-! ### Path invariants, geometric waiting time, and Strong Markov renewal -/

private theorem ae_path_step_pureDeathChainLaw (a : ℕ → ℝ) (r : ℕ) :
    ∀ᵐ ω ∂pureDeathChainLaw a r,
      ω 0 = r ∧ ∀ n, ω (n + 1) = ω n ∨ ω (n + 1) = ω n - 1 := by
  have h0 : ∀ᵐ ω ∂pureDeathChainLaw a r, ω 0 = r := by
    rw [pureDeathChainLaw_def]
    exact markovChainLaw_dirac_ae_apply_zero (pureDeathKernel a) r
  have hstep : ∀ n, ∀ᵐ ω ∂pureDeathChainLaw a r,
      ω (n + 1) = ω n ∨ ω (n + 1) = ω n - 1 := by
    intro n
    have hpair : Measurable (fun ω : ℕ → ℕ ↦ (ω n, ω (n + 1))) := by fun_prop
    have hS : MeasurableSet {p : ℕ × ℕ | p.2 = p.1 ∨ p.2 = p.1 - 1} := by measurability
    rw [pureDeathChainLaw_def]
    refine (ae_map_iff hpair.aemeasurable hS).mp ?_
    rw [markovChainLaw_map_pair_succ]
    apply (Measure.ae_compProd_iff hS).2
    apply ae_of_all _ fun s ↦ ?_
    rw [ae_iff]
    have hcompl : {y : ℕ | ¬(y = s ∨ y = s - 1)} ⊆ ({s - 1, s} : Set ℕ)ᶜ := by
      intro y hy; change ¬(y = s ∨ y = s - 1) at hy; push Not at hy; simp [hy.1, hy.2]
    refine measure_mono_null hcompl ?_
    rw [pureDeathKernel_apply, pureDeathStepPMF_toMeasure,
      bernoulliMeasure_apply_of_notMem_of_notMem _ (MeasurableSet.compl (by measurability))
        (by simp) (by simp)]
  filter_upwards [h0, ae_all_iff.mpr hstep] with ω hω0 hωstep
  exact ⟨hω0, hωstep⟩

private theorem step_path_firstVisit_pred_iff {ω : ℕ → ℕ} {r m : ℕ}
    (hr : 1 ≤ r) (h0 : ω 0 = r)
    (hstep : ∀ n, ω (n + 1) = ω n ∨ ω (n + 1) = ω n - 1) :
    pureDeathFirstVisit (r - 1) ω = (m : WithTop ℕ) ↔
      (∀ k < m, ω k = r) ∧ ω m = r - 1 := by
  constructor
  · intro hvisit
    have hne_top : hittingAfter (fun n (x : ℕ → ℕ) ↦ x n) {r - 1} 0 ω ≠ ⊤ := by
      rw [← pureDeathFirstVisit_apply, hvisit]; exact WithTop.coe_ne_top
    have hmem : ω m = r - 1 := by
      have hm' := hittingAfter_mem_set_of_ne_top hne_top
      have huntop : (hittingAfter (fun n (x : ℕ → ℕ) ↦ x n) {r - 1} 0 ω).untopA = m := by
        rw [← pureDeathFirstVisit_apply, hvisit]; rfl
      simpa [huntop] using hm'
    refine ⟨fun k hk ↦ ?_, hmem⟩
    induction k with
    | zero => exact h0
    | succ k ih =>
      have ihk := ih (by omega)
      have hnot : ω (k + 1) ∉ ({r - 1} : Set ℕ) := by
        refine notMem_of_lt_hittingAfter (u := fun n (x : ℕ → ℕ) ↦ x n) (n := 0) ?_
          (Nat.zero_le (k + 1))
        rw [← pureDeathFirstVisit_apply, hvisit]; exact WithTop.coe_lt_coe.mpr hk
      rcases hstep k with h | h
      · exact h.trans ihk
      · exfalso; apply hnot; simp [h, ihk]
  · rintro ⟨hstay, hdrop⟩
    apply le_antisymm (hittingAfter_le_of_mem (Nat.zero_le m) (Set.mem_singleton_iff.mpr hdrop))
    by_contra hlt
    rw [not_le] at hlt
    rcases (hittingAfter_lt_iff.mp hlt) with ⟨j, hjIco, hjmem⟩
    have hjr := hstay j hjIco.2
    rw [Set.mem_singleton_iff] at hjmem
    omega

private theorem pureDeathChainLaw_firstVisit_pred_coe {a : ℕ → ℝ} {r m : ℕ}
    (hr : 1 ≤ r) (hm : 1 ≤ m) (ha0 : 0 ≤ a r) (ha1 : a r ≤ 1) :
    pureDeathChainLaw a r {ω | pureDeathFirstVisit (r - 1) ω = (m : WithTop ℕ)} =
      ENNReal.ofReal ((1 - a r) ^ (m - 1) * a r) := by
  let w : Fin (m + 1) → ℕ := fun i ↦ if i.1 < m then r else r - 1
  have hae : ({ω : ℕ → ℕ | pureDeathFirstVisit (r - 1) ω = (m : WithTop ℕ)} : Set (ℕ → ℕ))
      =ᵐ[pureDeathChainLaw a r] ((fun x (i : Fin (m + 1)) ↦ x i.1) ⁻¹' {w}) := by
    filter_upwards [ae_path_step_pureDeathChainLaw a r] with ω ⟨h0, hstep⟩
    change pureDeathFirstVisit (r - 1) ω = (m : WithTop ℕ) ↔ (fun i : Fin (m + 1) ↦ ω i.1) = w
    rw [step_path_firstVisit_pred_iff hr h0 hstep, funext_iff]
    refine ⟨fun ⟨hstay, hdrop⟩ i ↦ ?_, fun hw ↦ ⟨fun k hk ↦ ?_, ?_⟩⟩
    · dsimp [w]; split_ifs with hi
      · exact hstay i.1 hi
      · have him : i.1 = m := by omega
        simpa [him] using hdrop
    · simpa [w, hk] using hw ⟨k, by omega⟩
    · simpa [w] using hw ⟨m, by omega⟩
  have hmeas_proj : Measurable (fun x : ℕ → ℕ ↦ fun i : Fin (m + 1) ↦ x i.1) := by fun_prop
  rw [measure_congr hae, ← Measure.map_apply hmeas_proj (measurableSet_singleton w),
    pureDeathChainLaw_def, markovChainLaw_map_prefix_apply_singleton]
  have hm0 : 0 < m := hm
  have hw0 : w 0 = r := by simp [w, hm0]
  rw [hw0, Measure.dirac_apply' _ (measurableSet_singleton r), Set.indicator_of_mem rfl,
    Pi.one_apply, one_mul]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Fin.prod_univ_castSucc]
  have hinit : ∏ i : Fin k, pureDeathKernel a (w i.castSucc.castSucc) {w i.castSucc.succ} =
      (ENNReal.ofReal (1 - a r)) ^ k := by
    have hterm : ∀ i : Fin k, pureDeathKernel a (w i.castSucc.castSucc) {w i.castSucc.succ} =
        ENNReal.ofReal (1 - a r) := fun i ↦ by
      have hi1 : (i.castSucc.castSucc : Fin (k + 1 + 1)).1 < k + 1 := by simp
      have hi2 : (i.castSucc.succ : Fin (k + 1 + 1)).1 < k + 1 := by simp
      simp only [w, hi1, hi2, ↓reduceIte, pureDeathKernel_apply_singleton,
        pureDeathStepPMF_apply_self hr ha0 ha1]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlast : pureDeathKernel a (w (Fin.last k).castSucc) {w (Fin.last k).succ} =
      ENNReal.ofReal (a r) := by
    have hl1 : ((Fin.last k).castSucc : Fin (k + 1 + 1)).1 < k + 1 := by simp
    have hl2 : ¬((Fin.last k).succ : Fin (k + 1 + 1)).1 < k + 1 := by simp
    simp only [w, hl1, hl2, ↓reduceIte, pureDeathKernel_apply_singleton,
      pureDeathStepPMF_apply_pred hr ha0 ha1]
  rw [hinit, hlast, Nat.add_sub_cancel, ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _)]

private theorem ae_firstVisit_pred_ne_top {a : ℕ → ℝ} {r : ℕ}
    (hr : 1 ≤ r) (ha0 : 0 < a r) (ha1 : a r ≤ 1) :
    ∀ᵐ ω ∂pureDeathChainLaw a r, pureDeathFirstVisit (r - 1) ω ≠ ⊤ ∧
      1 ≤ pureDeathHitTime (r - 1) ω := by
  let E : ℕ → Set (ℕ → ℕ) :=
    fun k ↦ {ω | pureDeathFirstVisit (r - 1) ω = ((k + 1 : ℕ) : WithTop ℕ)}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    (measurableSet_singleton _).preimage (isStoppingTime_pureDeathFirstVisit (r - 1)).measurable'
  have hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω (hωi : pureDeathFirstVisit (r - 1) ω = _)
      (hωj : pureDeathFirstVisit (r - 1) ω = _) ↦
      hij (Nat.add_right_cancel (WithTop.coe_inj.mp (hωi.symm.trans hωj)))
  have hunion_prob : pureDeathChainLaw a r (⋃ k : ℕ, E k) = 1 := by
    rw [measure_iUnion hE_disj hE_meas]
    simp_rw [E, pureDeathChainLaw_firstVisit_pred_coe hr (Nat.le_add_left 1 _) ha0.le ha1,
      Nat.add_sub_cancel]
    have hsum := hasSum_one_geometricMeasure (geomExtraParam_ne_zero ha0)
    rw [coe_geomExtraParam_of_mem ha0.le ha1] at hsum
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (pow_nonneg (by linarith) _) ha0.le)
      hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]
  have hae_union : ∀ᵐ ω ∂pureDeathChainLaw a r, ω ∈ ⋃ k : ℕ, E k := by
    rw [ae_iff]
    have hcompl_eq : {ω : ℕ → ℕ | ω ∉ ⋃ k : ℕ, E k} = (⋃ k : ℕ, E k)ᶜ := rfl
    rw [hcompl_eq, measure_compl (MeasurableSet.iUnion hE_meas) (measure_ne_top _ _),
      measure_univ, hunion_prob, tsub_self]
  filter_upwards [hae_union] with ω hω
  rcases Set.mem_iUnion.mp hω with ⟨k, hk⟩
  change pureDeathFirstVisit (r - 1) ω = ((k + 1 : ℕ) : WithTop ℕ) at hk
  refine ⟨by rw [hk]; exact WithTop.coe_ne_top, ?_⟩
  rw [pureDeathHitTime_of_firstVisit_coe hk]; omega

/-- Exact geometric distribution of the waiting time to drop from `r` to `r - 1` (`r ≥ 1`). -/
theorem pureDeathChainLaw_step_waiting_eq {a : ℕ → ℝ} {r m : ℕ}
    (hr : 1 ≤ r) (ha0 : 0 < a r) (ha1 : a r ≤ 1) (hm : 1 ≤ m) :
    pureDeathChainLaw a r {ω | pureDeathHitTime (r - 1) ω = m} =
      ENNReal.ofReal ((1 - a r) ^ (m - 1) * a r) := by
  have hae : ({ω : ℕ → ℕ | pureDeathHitTime (r - 1) ω = m} : Set (ℕ → ℕ))
      =ᵐ[pureDeathChainLaw a r]
      {ω | pureDeathFirstVisit (r - 1) ω = (m : WithTop ℕ)} := by
    filter_upwards [ae_firstVisit_pred_ne_top hr ha0 ha1] with ω ⟨hne, _⟩
    exact pureDeathHitTime_eq_iff_firstVisit_coe hne
  rw [measure_congr hae, pureDeathChainLaw_firstVisit_pred_coe hr hm ha0.le ha1]

/-- Real-valued probability mass of the waiting time to drop from `r` to `r - 1` (`r ≥ 1`). -/
theorem pureDeathChainLaw_real_step_waiting_eq {a : ℕ → ℝ} {r m : ℕ}
    (hr : 1 ≤ r) (ha0 : 0 < a r) (ha1 : a r ≤ 1) (hm : 1 ≤ m) :
    (pureDeathChainLaw a r).real {ω | pureDeathHitTime (r - 1) ω = m} =
      (1 - a r) ^ (m - 1) * a r := by
  rw [Measure.real_def, pureDeathChainLaw_step_waiting_eq hr ha0 ha1 hm,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (by linarith) _) ha0.le)]

theorem pureDeathChainLaw_step_waiting_zero {a : ℕ → ℝ} {r : ℕ}
    (hr : 1 ≤ r) (ha0 : 0 < a r) (ha1 : a r ≤ 1) :
    pureDeathChainLaw a r {ω | pureDeathHitTime (r - 1) ω = 0} = 0 := by
  refine measure_mono_null (μ := pureDeathChainLaw a r)
    (s := {ω : ℕ → ℕ | pureDeathHitTime (r - 1) ω = 0})
    (t := {ω : ℕ → ℕ | ¬(1 ≤ pureDeathHitTime (r - 1) ω)}) (fun ω hω ↦ ?_) ?_
  · change pureDeathHitTime (r - 1) ω = 0 at hω
    change ¬(1 ≤ pureDeathHitTime (r - 1) ω); omega
  · rw [← ae_iff]
    filter_upwards [ae_firstVisit_pred_ne_top hr ha0 ha1] with ω ⟨_, hge⟩
    exact hge

private lemma withTop_nat_eq_of_le_iff {x y : WithTop ℕ}
    (h : ∀ n : ℕ, x ≤ (n : WithTop ℕ) ↔ y ≤ (n : WithTop ℕ)) : x = y := by
  cases x with
  | top =>
    cases y with
    | top => rfl
    | coe m => exact absurd ((h m).mpr le_rfl) (not_le_of_gt (WithTop.coe_lt_top m))
  | coe n =>
    cases y with
    | top => exact absurd ((h n).mp le_rfl) (not_le_of_gt (WithTop.coe_lt_top n))
    | coe m =>
      exact WithTop.coe_inj.mpr (le_antisymm (WithTop.coe_le_coe.mp ((h m).mpr le_rfl))
        (WithTop.coe_le_coe.mp ((h n).mp le_rfl)))

private lemma firstVisit_zero_of_zero {ω : ℕ → ℕ} (h0 : ω 0 = 0) :
    pureDeathFirstVisit 0 ω = (0 : WithTop ℕ) :=
  le_antisymm
    (hittingAfter_le_of_mem (u := fun n (x : ℕ → ℕ) ↦ x n) (n := 0) (i := 0)
      (le_refl 0) (Set.mem_singleton_iff.mpr h0))
    bot_le

private theorem step_path_firstVisit_zero_shift {ω : ℕ → ℕ} {r m : ℕ}
    (hr : 1 ≤ r) (h0 : ω 0 = r) (hstep : ∀ n, ω (n + 1) = ω n ∨ ω (n + 1) = ω n - 1)
    (hvisit : pureDeathFirstVisit (r - 1) ω = (m : WithTop ℕ)) :
    pureDeathFirstVisit 0 ω = (m : WithTop ℕ) +
      pureDeathFirstVisit 0
        (stoppedValue (fun n ↦ (shift ℕ)^[n]) (pureDeathFirstVisit (r - 1)) ω) := by
  have hstay := ((step_path_firstVisit_pred_iff hr h0 hstep).mp hvisit).1
  have hθ : stoppedValue (fun n ↦ (shift ℕ)^[n]) (pureDeathFirstVisit (r - 1)) ω =
      fun k ↦ ω (m + k) := by
    have huntop : (pureDeathFirstVisit (r - 1) ω).untopA = m := by rw [hvisit]; rfl
    dsimp [stoppedValue]; rw [huntop]; funext k; rw [shift_iterate_apply, Nat.add_comm]
  rw [hθ]
  refine withTop_nat_eq_of_le_iff fun N ↦ ?_
  have hlhs : pureDeathFirstVisit 0 ω ≤ (N : WithTop ℕ) ↔
      ∃ j ∈ Set.Icc 0 N, ω j ∈ ({0} : Set ℕ) :=
    hittingAfter_le_iff (u := fun n (x : ℕ → ℕ) ↦ x n) (s := {0}) (n := 0) (ω := ω) (i := N)
  have hrhs_hit : pureDeathFirstVisit 0 (fun k ↦ ω (m + k)) ≤ ((N - m : ℕ) : WithTop ℕ) ↔
      ∃ k ∈ Set.Icc 0 (N - m), ω (m + k) ∈ ({0} : Set ℕ) :=
    hittingAfter_le_iff (u := fun n (x : ℕ → ℕ) ↦ x n) (s := {0}) (n := 0)
      (ω := fun k ↦ ω (m + k)) (i := N - m)
  have hrhs : (m : WithTop ℕ) + pureDeathFirstVisit 0 (fun k ↦ ω (m + k)) ≤ (N : WithTop ℕ) ↔
      m ≤ N ∧ pureDeathFirstVisit 0 (fun k ↦ ω (m + k)) ≤ ((N - m : ℕ) : WithTop ℕ) := by
    cases hz : pureDeathFirstVisit 0 (fun k ↦ ω (m + k)) with
    | top => simp
    | coe k =>
      change ((m + k : ℕ) : WithTop ℕ) ≤ (N : WithTop ℕ) ↔
        m ≤ N ∧ (k : WithTop ℕ) ≤ ((N - m : ℕ) : WithTop ℕ)
      simp only [Nat.cast_le]; omega
  rw [hlhs, hrhs, hrhs_hit]
  constructor
  · rintro ⟨j, hjIcc, hj0⟩
    rw [Set.mem_Icc] at hjIcc; rw [Set.mem_singleton_iff] at hj0
    have hmj : m ≤ j := by
      by_contra hlt; have := hstay j (by omega); omega
    refine ⟨by omega, j - m, ⟨Nat.zero_le (j - m), by omega⟩, ?_⟩
    have heq : m + (j - m) = j := by omega
    simp [heq, hj0]
  · rintro ⟨hmN, k, hkIcc, hk0⟩
    rw [Set.mem_Icc] at hkIcc; exact ⟨m + k, ⟨Nat.zero_le (m + k), by omega⟩, hk0⟩

/-- Strong Markov restriction at a fixed waiting time `m ≥ 1` of first visit to `r - 1`. -/
private theorem pureDeathChainLaw_restrict_firstVisit_map_shift {a : ℕ → ℝ} {r m : ℕ} :
    ((pureDeathChainLaw a r).restrict
      {ω | pureDeathFirstVisit (r - 1) ω = (m : WithTop ℕ)}).map
      (stoppedValue (fun n ↦ (shift ℕ)^[n]) (pureDeathFirstVisit (r - 1))) =
      pureDeathChainLaw a r {ω | pureDeathFirstVisit (r - 1) ω = (m : WithTop ℕ)} •
        pureDeathChainLaw a (r - 1) := by
  have hτ := isStoppingTime_pureDeathFirstVisit (r - 1)
  have hA : MeasurableSet[hτ.measurableSpace]
      {ω | pureDeathFirstVisit (r - 1) ω = (m : WithTop ℕ)} :=
    hτ.measurableSet_eq_of_countable' m
  have hinter : ({ω | pureDeathFirstVisit (r - 1) ω = (m : WithTop ℕ)} ∩
      {ω | pureDeathFirstVisit (r - 1) ω ≠ ⊤}) =
      {ω | pureDeathFirstVisit (r - 1) ω = (m : WithTop ℕ)} := by
    ext ω; change (pureDeathFirstVisit (r - 1) ω = (m : WithTop ℕ) ∧
      pureDeathFirstVisit (r - 1) ω ≠ ⊤) ↔ pureDeathFirstVisit (r - 1) ω = (m : WithTop ℕ)
    exact ⟨And.left, fun h ↦ ⟨h, by rw [h]; exact WithTop.coe_ne_top⟩⟩
  have hy : ∀ ω ∈ {ω | pureDeathFirstVisit (r - 1) ω = (m : WithTop ℕ)} ∩
      {ω | pureDeathFirstVisit (r - 1) ω ≠ ⊤},
      stoppedValue (fun n x ↦ x n) (pureDeathFirstVisit (r - 1)) ω = r - 1 := fun ω hω ↦ by
    simpa [stoppedValue, pureDeathFirstVisit_apply] using hittingAfter_mem_set_of_ne_top hω.2
  have hsm := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
    (Measure.dirac r) (pureDeathKernel a) hτ hA hy
  simpa only [pureDeathChainLaw_def, hinter] using hsm

/-- Under positive step-down probabilities, `pureDeathFirstVisit 0` is almost surely finite. -/
theorem ae_pureDeathFirstVisit_zero_ne_top {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) :
    ∀ᵐ ω ∂pureDeathChainLaw a r, pureDeathFirstVisit 0 ω ≠ ⊤ := by
  induction r with
  | zero =>
    filter_upwards [ae_path_step_pureDeathChainLaw a 0] with ω ⟨h0, _⟩
    rw [firstVisit_zero_of_zero h0]; exact WithTop.coe_ne_top
  | succ r ih =>
    rcases ha (r + 1) (by simp) with ⟨hr0, hr1⟩
    have ih_null : pureDeathChainLaw a r {ω | pureDeathFirstVisit 0 ω = ⊤} = 0 := by
      have hae := ih (ha_Icc_prev ha); rw [ae_iff] at hae; simpa using hae
    let τ := pureDeathFirstVisit r
    let θ := stoppedValue (fun n ↦ (shift ℕ)^[n]) τ
    have hθ_meas : Measurable θ :=
      measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
        (isStoppingTime_pureDeathFirstVisit r).measurable'
    have htop_meas : MeasurableSet {ω : ℕ → ℕ | pureDeathFirstVisit 0 ω = ⊤} :=
      (measurableSet_singleton ⊤).preimage (isStoppingTime_pureDeathFirstVisit 0).measurable'
    have hae_ne : ∀ᵐ ω ∂pureDeathChainLaw a (r + 1), ¬(pureDeathFirstVisit 0 ω = ⊤) := by
      rw [ae_iff]; push Not
      have hsub : ({ω : ℕ → ℕ | pureDeathFirstVisit 0 ω = ⊤} : Set (ℕ → ℕ))
          =ᵐ[pureDeathChainLaw a (r + 1)]
          ⋃ k : ℕ, ({ω | τ ω = ((k + 1 : ℕ) : WithTop ℕ)} ∩
            θ ⁻¹' {ω' | pureDeathFirstVisit 0 ω' = ⊤}) := by
        filter_upwards [ae_path_step_pureDeathChainLaw a (r + 1),
          ae_firstVisit_pred_ne_top (Nat.le_add_left 1 r) hr0 hr1] with ω ⟨h0, hstep⟩ ⟨hne, hge⟩
        obtain ⟨m, hm_eq⟩ := WithTop.ne_top_iff_exists.mp hne
        rw [pureDeathHitTime_of_firstVisit_coe hm_eq.symm] at hge
        have hshift_eq :=
          step_path_firstVisit_zero_shift (Nat.le_add_left 1 r) h0 hstep hm_eq.symm
        simp only [Nat.add_sub_cancel] at hne hm_eq hshift_eq ⊢
        change pureDeathFirstVisit 0 ω = ⊤ ↔
          ω ∈ ⋃ k : ℕ, ({ω | τ ω = ((k + 1 : ℕ) : WithTop ℕ)} ∩
            θ ⁻¹' {ω' | pureDeathFirstVisit 0 ω' = ⊤})
        rw [Set.mem_iUnion, hshift_eq]
        refine ⟨fun htop ↦ ⟨m - 1, ?_, ?_⟩, fun ⟨_, _, hk2⟩ ↦ ?_⟩
        · change τ ω = (((m - 1) + 1 : ℕ) : WithTop ℕ)
          rw [Nat.sub_add_cancel hge]; exact hm_eq.symm
        · rcases WithTop.add_eq_top.mp htop with h | h
          · exact absurd h WithTop.coe_ne_top
          · exact h
        · change pureDeathFirstVisit 0 (θ ω) = ⊤ at hk2; rw [hk2, WithTop.add_top]
      rw [measure_congr hsub]; refine measure_iUnion_null fun k ↦ ?_
      have hmap := congrArg (fun μ ↦ μ {ω' | pureDeathFirstVisit 0 ω' = ⊤})
        (pureDeathChainLaw_restrict_firstVisit_map_shift (a := a) (r := r + 1) (m := k + 1))
      rw [Nat.add_sub_cancel, Measure.map_apply hθ_meas htop_meas,
        Measure.restrict_apply (htop_meas.preimage hθ_meas), smul_apply, smul_eq_mul,
        ih_null, mul_zero] at hmap
      rwa [Set.inter_comm]
    filter_upwards [hae_ne] with ω hω; exact hω

/-- Renewal decomposition at first visit to `r - 1`: `D_r = τ + D_{r - 1} ∘ θ_τ` almost surely,
with `τ` and `D_{r - 1} ∘ θ_τ` independent and `D_{r - 1} ∘ θ_τ` having the law of `D_{r - 1}`
started from `r - 1`. -/
theorem pureDeathDuration_renewal {a : ℕ → ℝ} {r : ℕ} (hr : 1 ≤ r)
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) :
    let τ := pureDeathFirstVisit (r - 1)
    let θ := stoppedValue (fun n ↦ (shift ℕ)^[n]) τ
    (∀ᵐ ω ∂pureDeathChainLaw a r,
      pureDeathDuration ω = pureDeathHitTime (r - 1) ω + pureDeathDuration (θ ω)) ∧
    HasLaw (pureDeathDuration ∘ θ)
      ((pureDeathChainLaw a (r - 1)).map pureDeathDuration) (pureDeathChainLaw a r) ∧
    IndepFun (pureDeathHitTime (r - 1)) (pureDeathDuration ∘ θ) (pureDeathChainLaw a r) := by
  intro τ θ
  rcases ha r (by rw [Finset.mem_Icc]; exact ⟨hr, le_rfl⟩) with ⟨hr0, hr1⟩
  have hθ_meas : Measurable θ :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
      (isStoppingTime_pureDeathFirstVisit (r - 1)).measurable'
  have hae_add : ∀ᵐ ω ∂pureDeathChainLaw a r,
      pureDeathDuration ω = pureDeathHitTime (r - 1) ω + pureDeathDuration (θ ω) := by
    filter_upwards [ae_path_step_pureDeathChainLaw a r,
      ae_firstVisit_pred_ne_top hr hr0 hr1,
      ae_pureDeathFirstVisit_zero_ne_top ha] with ω ⟨h0, hstep⟩ ⟨hne, hge⟩ h0_ne
    obtain ⟨m, hm_eq⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [pureDeathHitTime_of_firstVisit_coe hm_eq.symm] at hge
    have hshift_eq := step_path_firstVisit_zero_shift hr h0 hstep hm_eq.symm
    have hθ_ne : pureDeathFirstVisit 0 (θ ω) ≠ ⊤ := fun htop ↦
      h0_ne (by rw [hshift_eq, htop, WithTop.add_top])
    obtain ⟨d, hd_eq⟩ := WithTop.ne_top_iff_exists.mp hθ_ne
    have htot : pureDeathFirstVisit 0 ω = ((m + d : ℕ) : WithTop ℕ) := by
      rw [hshift_eq, ← hd_eq]; rfl
    rw [pureDeathDuration_apply, pureDeathDuration_apply,
      pureDeathHitTime_of_firstVisit_coe htot,
      pureDeathHitTime_of_firstVisit_coe hm_eq.symm,
      pureDeathHitTime_of_firstVisit_coe hd_eq.symm]
  have hjoint : ∀ m n : ℕ,
      pureDeathChainLaw a r
        {ω | pureDeathHitTime (r - 1) ω = m ∧ (pureDeathDuration ∘ θ) ω = n} =
      pureDeathChainLaw a r {ω | pureDeathHitTime (r - 1) ω = m} *
        ((pureDeathChainLaw a (r - 1)).map pureDeathDuration) {n} := by
    intro m n
    by_cases hm0 : m = 0
    · subst hm0
      have hnull := pureDeathChainLaw_step_waiting_zero hr hr0 hr1
      rw [hnull, zero_mul]
      exact measure_mono_null (μ := pureDeathChainLaw a r) (fun ω hω ↦ hω.1) hnull
    · have hae_m : ({ω : ℕ → ℕ | pureDeathHitTime (r - 1) ω = m} : Set (ℕ → ℕ))
          =ᵐ[pureDeathChainLaw a r] {ω | τ ω = (m : WithTop ℕ)} := by
        filter_upwards [ae_firstVisit_pred_ne_top hr hr0 hr1] with ω ⟨hne, _⟩
        exact pureDeathHitTime_eq_iff_firstVisit_coe hne
      have hae_inter :
          ({ω : ℕ → ℕ | pureDeathHitTime (r - 1) ω = m ∧ (pureDeathDuration ∘ θ) ω = n} :
            Set (ℕ → ℕ)) =ᵐ[pureDeathChainLaw a r]
          ({ω | τ ω = (m : WithTop ℕ)} ∩ θ ⁻¹' (pureDeathDuration ⁻¹' {n})) := by
        filter_upwards [hae_m] with ω hω
        exact and_congr_left' hω
      have hDn : MeasurableSet (pureDeathDuration ⁻¹' ({n} : Set ℕ)) :=
        (measurableSet_singleton n).preimage measurable_pureDeathDuration
      rw [measure_congr hae_inter, measure_congr hae_m, Set.inter_comm,
        ← Measure.restrict_apply (hDn.preimage hθ_meas),
        ← Measure.map_apply hθ_meas hDn, pureDeathChainLaw_restrict_firstVisit_map_shift,
        smul_apply, smul_eq_mul,
        Measure.map_apply measurable_pureDeathDuration (measurableSet_singleton n)]
  have hlaw : HasLaw (pureDeathDuration ∘ θ)
      ((pureDeathChainLaw a (r - 1)).map pureDeathDuration) (pureDeathChainLaw a r) := by
    refine ⟨(measurable_pureDeathDuration.comp hθ_meas).aemeasurable, ?_⟩
    rw [Measure.ext_iff_singleton]; intro n
    rw [Measure.map_apply (measurable_pureDeathDuration.comp hθ_meas) (measurableSet_singleton n)]
    have hpart : (pureDeathDuration ∘ θ) ⁻¹' ({n} : Set ℕ) =
        ⋃ m : ℕ, {ω | pureDeathHitTime (r - 1) ω = m ∧ (pureDeathDuration ∘ θ) ω = n} := by
      ext ω; simp
    have hdisj : Pairwise fun i j : ℕ ↦
        Disjoint {ω : ℕ → ℕ | pureDeathHitTime (r - 1) ω = i ∧ (pureDeathDuration ∘ θ) ω = n}
          {ω : ℕ → ℕ | pureDeathHitTime (r - 1) ω = j ∧ (pureDeathDuration ∘ θ) ω = n} :=
      fun _ _ hij ↦ Set.disjoint_left.mpr fun _ (hi : _ ∧ _) (hj : _ ∧ _) ↦
        hij (hi.1.symm.trans hj.1)
    have hmeas : ∀ m : ℕ, MeasurableSet
        {ω : ℕ → ℕ | pureDeathHitTime (r - 1) ω = m ∧ (pureDeathDuration ∘ θ) ω = n} := fun m ↦
      ((measurableSet_singleton m).preimage (measurable_pureDeathHitTime (r - 1))).inter
        ((measurableSet_singleton n).preimage (measurable_pureDeathDuration.comp hθ_meas))
    rw [hpart, measure_iUnion hdisj hmeas]; simp_rw [hjoint _ n, ENNReal.tsum_mul_right]
    have hsum1 : (∑' m : ℕ, pureDeathChainLaw a r {ω | pureDeathHitTime (r - 1) ω = m}) = 1 := by
      have hdisj' : Pairwise fun i j : ℕ ↦
          Disjoint {ω : ℕ → ℕ | pureDeathHitTime (r - 1) ω = i}
            {ω : ℕ → ℕ | pureDeathHitTime (r - 1) ω = j} := fun i j hij ↦
        Set.disjoint_left.mpr fun ω (hi : pureDeathHitTime (r - 1) ω = i)
          (hj : pureDeathHitTime (r - 1) ω = j) ↦ hij (hi.symm.trans hj)
      rw [← measure_iUnion hdisj' (fun m ↦
        (measurableSet_singleton m).preimage (measurable_pureDeathHitTime (r - 1)))]
      have huniv : (⋃ m : ℕ, {ω : ℕ → ℕ | pureDeathHitTime (r - 1) ω = m}) = Set.univ := by
        ext ω; simp
      rw [huniv, measure_univ]
    rw [hsum1, one_mul]
  have hindep : IndepFun (pureDeathHitTime (r - 1)) (pureDeathDuration ∘ θ)
      (pureDeathChainLaw a r) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pureDeathHitTime (r - 1)).aemeasurable
      (measurable_pureDeathDuration.comp hθ_meas).aemeasurable, Measure.ext_iff_singleton]
    rintro ⟨m, n⟩
    have hpair_meas : Measurable (fun ω ↦ (pureDeathHitTime (r - 1) ω,
        (pureDeathDuration ∘ θ) ω)) :=
      (measurable_pureDeathHitTime (r - 1)).prodMk (measurable_pureDeathDuration.comp hθ_meas)
    rw [Measure.map_apply hpair_meas (measurableSet_singleton (m, n)),
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.map_apply (measurable_pureDeathHitTime (r - 1)) (measurableSet_singleton m),
      hlaw.map_eq]
    exact hjoint m n
  exact ⟨hae_add, hlaw, hindep⟩

/-! ### 2. Probability generating function recurrence, product formula, and formal power series -/

/-- Closed-form probability generating function `F_r(x) = ∏_{i=1}^r (a(i) x) / (1 - x (1 - a(i)))`
of the pure-death process duration started at `r`. -/
def pureDeathPGF (a : ℕ → ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 r, (a i * x) / (1 - x * (1 - a i))

theorem pureDeathPGF_def (a : ℕ → ℝ) (r : ℕ) :
    pureDeathPGF a r = fun x ↦ ∏ i ∈ Finset.Icc 1 r, (a i * x) / (1 - x * (1 - a i)) := by rfl

@[simp]
theorem pureDeathPGF_apply (a : ℕ → ℝ) (r : ℕ) (x : ℝ) :
    pureDeathPGF a r x = ∏ i ∈ Finset.Icc 1 r, (a i * x) / (1 - x * (1 - a i)) := by rfl

theorem pureDeathPGF_zero (a : ℕ → ℝ) (x : ℝ) : pureDeathPGF a 0 x = 1 := by
  simp [pureDeathPGF_apply]

theorem pureDeathPGF_rec {a : ℕ → ℝ} {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    pureDeathPGF a r x = (a r * x) / (1 - x * (1 - a r)) * pureDeathPGF a (r - 1) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [pureDeathPGF_apply, pureDeathPGF_apply, Nat.add_sub_cancel, Icc_one_succ,
    Finset.prod_insert (by simp)]

theorem pureDeathPGF_mul_rec {a : ℕ → ℝ} {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : 1 - x * (1 - a r) ≠ 0) :
    (1 - x * (1 - a r)) * pureDeathPGF a r x = a r * x * pureDeathPGF a (r - 1) x := by
  rw [pureDeathPGF_rec hr x, ← mul_assoc, mul_div_cancel₀ _ hx]

theorem pureDeathPGF_fixed_point_rec {a : ℕ → ℝ} {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : 1 - x * (1 - a r) ≠ 0) :
    pureDeathPGF a r x =
      x * ((1 - a r) * pureDeathPGF a r x + a r * pureDeathPGF a (r - 1) x) := by
  have h := pureDeathPGF_mul_rec hr hx; linarith

/-- Single-factor formal power series `(p X) (∑_{k ≥ 0} (1 - p)^k X^k)` in `PowerSeries ℝ`. -/
def pureDeathFactorSeries (p : ℝ) : PowerSeries ℝ :=
  PowerSeries.C p * PowerSeries.X * PowerSeries.mk (fun k ↦ (1 - p) ^ k)

theorem pureDeathFactorSeries_def (p : ℝ) :
    pureDeathFactorSeries p =
      PowerSeries.C p * PowerSeries.X * PowerSeries.mk (fun k ↦ (1 - p) ^ k) := by rfl

/-- Formal power series `∏_{i=1}^r pureDeathFactorSeries (a i)` of the pure-death duration. -/
def pureDeathPGFSeries (a : ℕ → ℝ) (r : ℕ) : PowerSeries ℝ :=
  ∏ i ∈ Finset.Icc 1 r, pureDeathFactorSeries (a i)

theorem pureDeathPGFSeries_def (a : ℕ → ℝ) (r : ℕ) :
    pureDeathPGFSeries a r = ∏ i ∈ Finset.Icc 1 r, pureDeathFactorSeries (a i) := by rfl

@[simp]
theorem pureDeathPGFSeries_zero (a : ℕ → ℝ) : pureDeathPGFSeries a 0 = 1 := by
  simp [pureDeathPGFSeries_def]

theorem pureDeathPGFSeries_rec {a : ℕ → ℝ} {r : ℕ} (hr : 1 ≤ r) :
    pureDeathPGFSeries a r = pureDeathFactorSeries (a r) * pureDeathPGFSeries a (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [pureDeathPGFSeries_def, pureDeathPGFSeries_def, Nat.add_sub_cancel, Icc_one_succ,
    Finset.prod_insert (by simp)]

theorem pureDeathPGFSeries_fixed_point_rec {a : ℕ → ℝ} {r : ℕ} (hr : 1 ≤ r) :
    pureDeathPGFSeries a r =
      PowerSeries.X * (PowerSeries.C (1 - a r) * pureDeathPGFSeries a r +
        PowerSeries.C (a r) * pureDeathPGFSeries a (r - 1)) := by
  have hgeom : (1 - PowerSeries.C (1 - a r) * PowerSeries.X) *
      PowerSeries.mk (fun k ↦ (1 - a r) ^ k) = 1 := by
    ext n; cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_comm (PowerSeries.C _),
        mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mk, pow_succ', sub_self]
      simp
  have hfac : (1 - PowerSeries.C (1 - a r) * PowerSeries.X) * pureDeathFactorSeries (a r) =
      PowerSeries.C (a r) * PowerSeries.X := by
    calc (1 - PowerSeries.C (1 - a r) * PowerSeries.X) * pureDeathFactorSeries (a r)
        = PowerSeries.C (a r) * PowerSeries.X * ((1 - PowerSeries.C (1 - a r) * PowerSeries.X) *
            PowerSeries.mk (fun k ↦ (1 - a r) ^ k)) := by rw [pureDeathFactorSeries_def]; ring
      _ = PowerSeries.C (a r) * PowerSeries.X := by rw [hgeom, mul_one]
  have hmul : (1 - PowerSeries.C (1 - a r) * PowerSeries.X) * pureDeathPGFSeries a r =
      PowerSeries.C (a r) * PowerSeries.X * pureDeathPGFSeries a (r - 1) := by
    rw [pureDeathPGFSeries_rec hr, ← mul_assoc, hfac]
  calc pureDeathPGFSeries a r
      = (1 - PowerSeries.C (1 - a r) * PowerSeries.X) * pureDeathPGFSeries a r +
          PowerSeries.C (1 - a r) * PowerSeries.X * pureDeathPGFSeries a r := by ring
    _ = PowerSeries.C (a r) * PowerSeries.X * pureDeathPGFSeries a (r - 1) +
          PowerSeries.C (1 - a r) * PowerSeries.X * pureDeathPGFSeries a r := by rw [hmul]
    _ = PowerSeries.X * (PowerSeries.C (1 - a r) * pureDeathPGFSeries a r +
          PowerSeries.C (a r) * pureDeathPGFSeries a (r - 1)) := by ring

private theorem pgf_succ_geometricMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {x : ℝ} (hx : |x| < 1) :
    pgf (fun k : ℕ ↦ k + 1) (geometricMeasure (geomExtraParam p)) x =
      (p * x) / (1 - x * (1 - p)) := by
  have hmul_x : pgf (fun k : ℕ ↦ k + 1) (geometricMeasure (geomExtraParam p)) x =
      x * pgf id (geometricMeasure (geomExtraParam p)) x := by
    simp only [pgf_def, pow_succ', id_eq]; exact integral_const_mul x _
  have habs : |(1 - (geomExtraParam p : ℝ)) * x| < 1 := by
    rw [coe_geomExtraParam_of_mem hp0.le hp1, abs_mul, abs_of_nonneg (by linarith)]
    calc (1 - p) * |x| ≤ 1 * |x| := by gcongr; linarith
      _ = |x| := one_mul _
      _ < 1 := hx
  rw [hmul_x, pgf_geometricMeasure (geomExtraParam_ne_zero hp0) habs,
    coe_geomExtraParam_of_mem hp0.le hp1]
  ring

private theorem pgf_step_waiting_eq {a : ℕ → ℝ} {r : ℕ}
    (hr : 1 ≤ r) (ha0 : 0 < a r) (ha1 : a r ≤ 1) {x : ℝ} (hx : |x| < 1) :
    pgf (pureDeathHitTime (r - 1)) (pureDeathChainLaw a r) x =
      (a r * x) / (1 - x * (1 - a r)) := by
  let succNat : ℕ → ℕ := fun k ↦ k + 1
  have hsucc_meas : Measurable succNat := measurable_of_countable _
  have hmap : (pureDeathChainLaw a r).map (pureDeathHitTime (r - 1)) =
      (geometricMeasure (geomExtraParam (a r))).map succNat := by
    rw [Measure.ext_iff_singleton]
    intro m
    rw [Measure.map_apply (measurable_pureDeathHitTime (r - 1)) (measurableSet_singleton m),
      Measure.map_apply hsucc_meas (measurableSet_singleton m)]
    cases m with
    | zero =>
      have hemp : succNat ⁻¹' ({0} : Set ℕ) = ∅ := by ext k; simp [succNat]
      rw [hemp, measure_empty]; exact pureDeathChainLaw_step_waiting_zero hr ha0 ha1
    | succ k =>
      have hpre : succNat ⁻¹' ({k + 1} : Set ℕ) = {k} := by ext j; simp [succNat]
      rw [hpre, geometricMeasure_singleton (geomExtraParam_ne_zero ha0),
        coe_geomExtraParam_of_mem ha0.le ha1]
      exact pureDeathChainLaw_step_waiting_eq hr ha0 ha1 (Nat.le_add_left 1 k)
  rw [← pgf_map (measurable_pureDeathHitTime (r - 1)).aemeasurable x, hmap,
    pgf_map hsucc_meas.aemeasurable x]
  exact pgf_succ_geometricMeasure ha0 ha1 hx

/-- The PGF of `pureDeathDuration` under `pureDeathChainLaw a r` equals `pureDeathPGF a r x`
for all `|x| < 1`. -/
theorem pgf_pureDeathDuration_eq_pureDeathPGF {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) {x : ℝ} (hx : |x| < 1) :
    pgf pureDeathDuration (pureDeathChainLaw a r) x = pureDeathPGF a r x := by
  induction r with
  | zero =>
    have hae0 : pureDeathDuration =ᵐ[pureDeathChainLaw a 0] fun _ : ℕ → ℕ ↦ (0 : ℕ) := by
      filter_upwards [ae_path_step_pureDeathChainLaw a 0] with ω ⟨h0, _⟩
      exact (pureDeathDuration_apply ω).trans
        (pureDeathHitTime_of_firstVisit_coe (firstVisit_zero_of_zero h0))
    rw [pgf_congr_ae hae0, pgf_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      pow_zero, mul_one, pureDeathPGF_zero]
  | succ r ih =>
    rcases ha (r + 1) (by simp) with ⟨hr0, hr1⟩
    obtain ⟨hae_add, hlaw, hindep⟩ :=
      pureDeathDuration_renewal (a := a) (r := r + 1) (Nat.le_add_left 1 r) ha
    simp only [Nat.add_sub_cancel] at hae_add hlaw hindep
    rw [pgf_congr_ae hae_add]
    change pgf (pureDeathHitTime r +
      (pureDeathDuration ∘ stoppedValue (fun n ↦ (shift ℕ)^[n]) (pureDeathFirstVisit r)))
      (pureDeathChainLaw a (r + 1)) x = _
    have hstep_pgf := pgf_step_waiting_eq (a := a) (r := r + 1) (Nat.le_add_left 1 r) hr0 hr1 hx
    simp only [Nat.add_sub_cancel] at hstep_pgf
    rw [TauCeti.Probability.IndepFun.pgf_add_of_abs_le_one hindep
        (measurable_pureDeathHitTime r).aemeasurable hlaw.aemeasurable hx.le,
      hstep_pgf, TauCeti.Probability.HasLaw.pgf_eq hlaw x,
      pgf_map measurable_pureDeathDuration.aemeasurable x, ih (ha_Icc_prev ha),
      pureDeathPGF_rec (Nat.le_add_left 1 r) x, Nat.add_sub_cancel]

/-- The PGF of the sum of independent geometric sojourn times equals `pureDeathPGF a r x`
for all `|x| < 1`. -/
theorem pgf_geomSojourn_sum_eq_pureDeathPGF {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) {x : ℝ} (hx : |x| < 1) :
    pgf (fun k : Fin r → ℕ ↦ ∑ i ∈ Finset.Icc 1 r, geomSojourn r i k)
      (geomSojournExtraLaw a r) x = pureDeathPGF a r x := by
  have hfun : (fun k : Fin r → ℕ ↦ ∑ i ∈ Finset.Icc 1 r, geomSojourn r i k) =
      ∑ i ∈ Finset.univ, geomSojournFin r i := by
    ext k; rw [sum_geomSojourn_Icc_eq_sum_geomSojournFin, Finset.sum_apply]
  rw [hfun, TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one (iIndepFun_geomSojournFin a r)
    Finset.univ (fun i _ ↦ (measurable_pi_apply i |>.add_const 1).aemeasurable) hx.le]
  have hfactor : ∀ i : Fin r, pgf (geomSojournFin r i) (geomSojournExtraLaw a r) x =
      (a (i.1 + 1) * x) / (1 - x * (1 - a (i.1 + 1))) := fun i ↦ by
    rcases ha (i.1 + 1) (by rw [Finset.mem_Icc]; omega) with ⟨hi0, hi1⟩
    let succNat : ℕ → ℕ := fun k ↦ k + 1
    have hsucc_meas : Measurable succNat := measurable_of_countable _
    have hmp := measurePreserving_eval_geomSojourn a r i
    have hlaw : HasLaw (geomSojournFin r i)
        ((geometricMeasure (geomExtraParam (a (i.1 + 1)))).map succNat)
        (geomSojournExtraLaw a r) := ⟨(measurable_pi_apply i |>.add_const 1).aemeasurable, by
      change ((geomSojournExtraLaw a r).map (succNat ∘ Function.eval i)) = _
      rw [← Measure.map_map hsucc_meas (measurable_pi_apply i), hmp.map_eq]⟩
    rw [TauCeti.Probability.HasLaw.pgf_eq hlaw x, pgf_map hsucc_meas.aemeasurable x]
    exact pgf_succ_geometricMeasure hi0 hi1 hx
  simp_rw [hfactor]; rw [pureDeathPGF_apply]
  exact prod_fin_succ_eq_Icc r (fun j ↦ (a j * x) / (1 - x * (1 - a j)))

/-- **Law equivalence of pure-death duration and independent geometric sojourn sum**:
the hitting time `D_r` of `0` from `r` in `pureDeathChainLaw a r` has the exact same law as
`∑_{i=1}^r G_i` under `geomSojournExtraLaw a r`. -/
theorem pureDeathDuration_map_eq_geomSojourn_sum {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) :
    (pureDeathChainLaw a r).map pureDeathDuration =
      (geomSojournExtraLaw a r).map (fun k ↦ ∑ i ∈ Finset.Icc 1 r, geomSojourn r i k) := by
  have hmeas_sum : Measurable (fun k : Fin r → ℕ ↦ ∑ i ∈ Finset.Icc 1 r, geomSojourn r i k) :=
    measurable_of_countable _
  have : IsProbabilityMeasure ((pureDeathChainLaw a r).map pureDeathDuration) :=
    (Measure.isProbabilityMeasure_map_iff measurable_pureDeathDuration.aemeasurable).mpr
      inferInstance
  have : IsProbabilityMeasure
      ((geomSojournExtraLaw a r).map (fun k ↦ ∑ i ∈ Finset.Icc 1 r, geomSojourn r i k)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_sum.aemeasurable).mpr inferInstance
  apply measure_eq_of_pgf_eqOn; intro x hx; rw [Set.mem_Ioo, ← abs_lt] at hx
  rw [pgf_map measurable_pureDeathDuration.aemeasurable x, pgf_map hmeas_sum.aemeasurable x,
    pgf_pureDeathDuration_eq_pureDeathPGF ha hx, pgf_geomSojourn_sum_eq_pureDeathPGF ha hx]

/-- `HasLaw` formulation of `pureDeathDuration_map_eq_geomSojourn_sum`. -/
theorem hasLaw_pureDeathDuration_geomSojourn_sum {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) :
    HasLaw pureDeathDuration
      ((geomSojournExtraLaw a r).map (fun k ↦ ∑ i ∈ Finset.Icc 1 r, geomSojourn r i k))
      (pureDeathChainLaw a r) :=
  ⟨measurable_pureDeathDuration.aemeasurable, pureDeathDuration_map_eq_geomSojourn_sum ha⟩

/-- Power-series expansion of `pureDeathPGF a r x` in terms of `ℙ(D_r = m)` for `|x| < 1`. -/
theorem hasSum_pureDeathDuration_pmf_eq_pureDeathPGF {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦
        (pureDeathChainLaw a r).real {ω | pureDeathDuration ω = m} * x ^ m)
      (pureDeathPGF a r x) := by
  have : IsProbabilityMeasure ((pureDeathChainLaw a r).map pureDeathDuration) :=
    (Measure.isProbabilityMeasure_map_iff measurable_pureDeathDuration.aemeasurable).mpr
      inferInstance
  have hsum := hasSum_pgf ((pureDeathChainLaw a r).map pureDeathDuration) hx.le
  rw [pgf_map measurable_pureDeathDuration.aemeasurable x,
    pgf_pureDeathDuration_eq_pureDeathPGF ha hx] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [Measure.real_def, Measure.real_def,
    Measure.map_apply measurable_pureDeathDuration (measurableSet_singleton m)]; rfl

theorem tsum_pureDeathDuration_pmf_eq_pureDeathPGF {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) {x : ℝ} (hx : |x| < 1) :
    (∑' m : ℕ, (pureDeathChainLaw a r).real {ω | pureDeathDuration ω = m} * x ^ m) =
      pureDeathPGF a r x :=
  (hasSum_pureDeathDuration_pmf_eq_pureDeathPGF ha hx).tsum_eq

/-- Every coefficient of `pureDeathPGFSeries a r` equals `ℙ(D_r = m)`. -/
theorem coeff_pureDeathPGFSeries_eq_pmf {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) (m : ℕ) :
    PowerSeries.coeff m (pureDeathPGFSeries a r) =
      (pureDeathChainLaw a r).real {ω | pureDeathDuration ω = m} := by
  induction r generalizing m with
  | zero =>
    have hae0 : ({ω : ℕ → ℕ | pureDeathDuration ω = m} : Set (ℕ → ℕ))
        =ᵐ[pureDeathChainLaw a 0] if m = 0 then Set.univ else ∅ := by
      filter_upwards [ae_path_step_pureDeathChainLaw a 0] with ω ⟨h0, _⟩
      have hd : pureDeathDuration ω = 0 :=
        (pureDeathDuration_apply ω).trans
          (pureDeathHitTime_of_firstVisit_coe (firstVisit_zero_of_zero h0))
      rw [Set.mem_ofPred_eq, hd]
      by_cases hm : m = 0 <;> simp [hm, Ne.symm]
    rw [pureDeathPGFSeries_zero, Measure.real_def, measure_congr hae0]; cases m <;> simp
  | succ r ih =>
    rcases ha (r + 1) (by simp) with ⟨hr0, hr1⟩
    obtain ⟨hae_add, hlaw, hindep⟩ :=
      pureDeathDuration_renewal (a := a) (r := r + 1) (Nat.le_add_left 1 r) ha
    simp only [Nat.add_sub_cancel] at hae_add hlaw hindep
    rw [pureDeathPGFSeries_rec (Nat.le_add_left 1 r), Nat.add_sub_cancel, PowerSeries.coeff_mul]
    have hcoeff_fac : ∀ p : ℕ, PowerSeries.coeff p (pureDeathFactorSeries (a (r + 1))) =
        (pureDeathChainLaw a (r + 1)).real {ω | pureDeathHitTime r ω = p} := fun p ↦ by
      cases p with
      | zero =>
        rw [pureDeathFactorSeries_def, mul_assoc, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_zero_X_mul, mul_zero, Measure.real_def]
        have h0 := pureDeathChainLaw_step_waiting_zero (a := a) (r := r + 1)
          (Nat.le_add_left 1 r) hr0 hr1
        simp only [Nat.add_sub_cancel] at h0; rw [h0, ENNReal.toReal_zero]
      | succ k =>
        rw [pureDeathFactorSeries_def, mul_assoc, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
        have hpos := pureDeathChainLaw_real_step_waiting_eq (a := a) (r := r + 1) (m := k + 1)
          (Nat.le_add_left 1 r) hr0 hr1 (Nat.le_add_left 1 k)
        simp only [Nat.add_sub_cancel] at hpos; rw [hpos, mul_comm]
    let θ := stoppedValue (fun n ↦ (shift ℕ)^[n]) (pureDeathFirstVisit r)
    have hθ_meas : Measurable θ :=
      measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
        (isStoppingTime_pureDeathFirstVisit r).measurable'
    have hconv : (pureDeathChainLaw a (r + 1)).real {ω | pureDeathDuration ω = m} =
        ∑ pq ∈ Finset.antidiagonal m,
          (pureDeathChainLaw a (r + 1)).real {ω | pureDeathHitTime r ω = pq.1} *
            (pureDeathChainLaw a r).real {ω | pureDeathDuration ω = pq.2} := by
      have hae_m : ({ω : ℕ → ℕ | pureDeathDuration ω = m} : Set (ℕ → ℕ))
          =ᵐ[pureDeathChainLaw a (r + 1)]
          ⋃ pq ∈ Finset.antidiagonal m,
            {ω | pureDeathHitTime r ω = pq.1 ∧ (pureDeathDuration ∘ θ) ω = pq.2} := by
        filter_upwards [hae_add] with ω hω
        change pureDeathDuration ω = m ↔
          ω ∈ ⋃ pq ∈ Finset.antidiagonal m,
            {ω | pureDeathHitTime r ω = pq.1 ∧ (pureDeathDuration ∘ θ) ω = pq.2}
        rw [Set.mem_iUnion₂]
        refine ⟨fun hm_eq ↦ ⟨(pureDeathHitTime r ω, pureDeathDuration (θ ω)),
          Finset.mem_antidiagonal.mpr (hω.symm.trans hm_eq), rfl, rfl⟩, ?_⟩
        rintro ⟨⟨p, q⟩, hpq, hp, hq⟩
        change pureDeathHitTime r ω = p at hp; change pureDeathDuration (θ ω) = q at hq
        rw [hω, hp, hq, Finset.mem_antidiagonal.mp hpq]
      rw [Measure.real_def, measure_congr hae_m]
      have hdisj : Set.PairwiseDisjoint (↑(Finset.antidiagonal m) : Set (ℕ × ℕ))
          (fun pq ↦ {ω : ℕ → ℕ | pureDeathHitTime r ω = pq.1 ∧
            (pureDeathDuration ∘ θ) ω = pq.2}) := fun _ _ _ _ hne ↦
        Set.disjoint_left.mpr fun _ (h1 : _ ∧ _) (h2 : _ ∧ _) ↦
          hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
      have hmeas_piece : ∀ pq : ℕ × ℕ, MeasurableSet
          {ω : ℕ → ℕ | pureDeathHitTime r ω = pq.1 ∧ (pureDeathDuration ∘ θ) ω = pq.2} :=
        fun pq ↦ ((measurableSet_singleton pq.1).preimage (measurable_pureDeathHitTime r)).inter
          ((measurableSet_singleton pq.2).preimage (measurable_pureDeathDuration.comp hθ_meas))
      rw [measure_biUnion_finset hdisj (fun pq _ ↦ hmeas_piece pq),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      have hind := hindep.measure_inter_preimage_eq_mul ({pq.1} : Set ℕ) ({pq.2} : Set ℕ)
        (measurableSet_singleton pq.1) (measurableSet_singleton pq.2)
      have hset_eq : {ω : ℕ → ℕ | pureDeathHitTime r ω = pq.1 ∧ (pureDeathDuration ∘ θ) ω = pq.2} =
          pureDeathHitTime r ⁻¹' {pq.1} ∩ (pureDeathDuration ∘ θ) ⁻¹' {pq.2} := rfl
      rw [hset_eq, hind, ENNReal.toReal_mul]; congr 1
      have hmap_q := congrArg (fun μ ↦ (μ {pq.2}).toReal) hlaw.map_eq
      rwa [Measure.map_apply (measurable_pureDeathDuration.comp hθ_meas)
          (measurableSet_singleton pq.2),
        Measure.map_apply measurable_pureDeathDuration (measurableSet_singleton pq.2)] at hmap_q
    rw [hconv]
    exact Finset.sum_congr rfl fun pq _ ↦ by rw [hcoeff_fac pq.1, ih (ha_Icc_prev ha) pq.2]

theorem tsum_coeff_pureDeathPGFSeries_eq_pureDeathPGF {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) {x : ℝ} (hx : |x| < 1) :
    (∑' m : ℕ, PowerSeries.coeff m (pureDeathPGFSeries a r) * x ^ m) = pureDeathPGF a r x := by
  simp_rw [coeff_pureDeathPGFSeries_eq_pmf ha]
  exact tsum_pureDeathDuration_pmf_eq_pureDeathPGF ha hx

/-! ### 3. General expectation and variance formulas (PGF derivatives & process moments) -/

private lemma pureDeathPGF_zero_fun (a : ℕ → ℝ) : pureDeathPGF a 0 = fun _ ↦ 1 := by ext x; simp

private lemma pureDeathPGF_succ_fun (a : ℕ → ℝ) (r : ℕ) : pureDeathPGF a (r + 1) =
    (fun x ↦ (a (r + 1) * x) / (1 - x * (1 - a (r + 1)))) * pureDeathPGF a r := by
  ext x; simpa using pureDeathPGF_rec (a := a) (r := r + 1) (Nat.le_add_left 1 r) x

theorem pureDeathPGF_one {a : ℕ → ℝ} {r : ℕ} (ha : ∀ i ∈ Finset.Icc 1 r, a i ≠ 0) :
    pureDeathPGF a r 1 = 1 := by
  rw [pureDeathPGF_apply]; refine Finset.prod_eq_one fun i hi ↦ ?_
  have hden : 1 - 1 * (1 - a i) = a i := by ring
  rw [mul_one, hden, div_self (ha i hi)]

private theorem hasDerivAt_pureDeathFactor_one {p : ℝ} (hp : p ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (p * x) / (1 - x * (1 - p))) (1 / p) 1 := by
  have hnum : HasDerivAt (fun x : ℝ ↦ p * x) p 1 := by simpa using (hasDerivAt_id 1).const_mul p
  have hden : HasDerivAt (fun x : ℝ ↦ 1 - x * (1 - p)) (-(1 - p)) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).mul_const (1 - p)).const_sub 1
  have hsub : 1 - (1 : ℝ) * (1 - p) = p := by ring
  convert hnum.div hden (by rw [hsub]; exact hp) using 1; rw [hsub]; field_simp [hp]; ring

private theorem contDiffAt_two_pureDeathFactor_one {p : ℝ} (hp : p ≠ 0) :
    ContDiffAt ℝ 2 (fun x : ℝ ↦ (p * x) / (1 - x * (1 - p))) 1 := by
  have hsub : 1 - (1 : ℝ) * (1 - p) = p := by ring
  exact (contDiffAt_const.mul contDiffAt_id).div
    (contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)) (by rw [hsub]; exact hp)

/-- First derivative of `pureDeathPGF a r` at `x = 1` equals `∑_{i=1}^r 1 / a(i)`. -/
theorem hasDerivAt_pureDeathPGF_one {a : ℕ → ℝ} {r : ℕ} (ha : ∀ i ∈ Finset.Icc 1 r, a i ≠ 0) :
    HasDerivAt (pureDeathPGF a r) (∑ i ∈ Finset.Icc 1 r, 1 / a i) 1 := by
  induction r with
  | zero => rw [pureDeathPGF_zero_fun]; simpa using hasDerivAt_const (1 : ℝ) (1 : ℝ)
  | succ r ih =>
    have hr_ne : a (r + 1) ≠ 0 := ha (r + 1) (by simp)
    rw [pureDeathPGF_succ_fun, Icc_one_succ, Finset.sum_insert (by simp)]
    have h1 := (hasDerivAt_pureDeathFactor_one hr_ne).mul (ih (ha_Icc_prev ha))
    have hfac1 : (a (r + 1) * (1 : ℝ)) / (1 - (1 : ℝ) * (1 - a (r + 1))) = 1 := by
      have : 1 - (1 : ℝ) * (1 - a (r + 1)) = a (r + 1) := by ring
      rw [mul_one, this, div_self hr_ne]
    rwa [pureDeathPGF_one (ha_Icc_prev ha), hfac1, mul_one, one_mul] at h1

theorem deriv_pureDeathPGF_one {a : ℕ → ℝ} {r : ℕ} (ha : ∀ i ∈ Finset.Icc 1 r, a i ≠ 0) :
    deriv (pureDeathPGF a r) 1 = ∑ i ∈ Finset.Icc 1 r, 1 / a i :=
  (hasDerivAt_pureDeathPGF_one ha).deriv

private theorem contDiffAt_two_pureDeathPGF_one {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, a i ≠ 0) : ContDiffAt ℝ 2 (pureDeathPGF a r) 1 := by
  induction r with
  | zero => rw [pureDeathPGF_zero_fun]; exact contDiffAt_const
  | succ r ih =>
    rw [pureDeathPGF_succ_fun]
    exact (contDiffAt_two_pureDeathFactor_one (ha (r + 1) (by simp))).mul (ih (ha_Icc_prev ha))

private theorem iteratedDeriv_two_pureDeathFactor_one {p : ℝ} (hp : p ≠ 0) :
    iteratedDeriv 2 (fun x : ℝ ↦ (p * x) / (1 - x * (1 - p))) 1 = 2 * (1 - p) / p ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ (p * x) / (1 - x * (1 - p))
  have h1 : (1 : ℝ) - 1 * (1 - p) = p := by ring
  have h1_ne : (1 : ℝ) - 1 * (1 - p) ≠ 0 := by rw [h1]; exact hp
  have hden_ev : ∀ᶠ x in 𝓝 (1 : ℝ), 1 - x * (1 - p) ≠ 0 :=
    (by fun_prop : ContinuousAt (fun x : ℝ ↦ 1 - x * (1 - p)) 1).eventually_ne h1_ne
  have hderiv_ev : deriv g =ᶠ[𝓝 (1 : ℝ)] fun x ↦ p / (1 - x * (1 - p)) ^ 2 := by
    filter_upwards [hden_ev] with x hx
    have hnum : HasDerivAt (fun y : ℝ ↦ p * y) p x := by simpa using (hasDerivAt_id x).const_mul p
    have hden : HasDerivAt (fun y : ℝ ↦ 1 - y * (1 - p)) (-(1 - p)) x := by
      simpa using ((hasDerivAt_id x).mul_const (1 - p)).const_sub 1
    have hderiv_eq : deriv (fun y : ℝ ↦ (p * y) / (1 - y * (1 - p))) x = _ :=
      (HasDerivAt.div hnum hden hx).deriv
    change deriv (fun y : ℝ ↦ (p * y) / (1 - y * (1 - p))) x = _
    rw [hderiv_eq]; congr 1; ring
  change iteratedDeriv (1 + 1) g 1 = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hderiv_ev]
  have hden2 : HasDerivAt (fun x : ℝ ↦ (1 - x * (1 - p)) ^ 2) (-2 * p * (1 - p)) 1 := by
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - x * (1 - p)) (-(1 - p)) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).mul_const (1 - p)).const_sub 1
    convert hd.pow 2 using 1; ring
  have hderiv2_eq : deriv (fun x : ℝ ↦ p / (1 - x * (1 - p)) ^ 2) 1 = _ :=
    (HasDerivAt.div (hasDerivAt_const (1 : ℝ) p) hden2 (pow_ne_zero 2 h1_ne)).deriv
  change deriv (fun x : ℝ ↦ p / (1 - x * (1 - p)) ^ 2) 1 = _
  rw [hderiv2_eq, h1]; field_simp [hp]; ring

/-- Second-derivative variance identity `F''_r(1) + F'_r(1) - (F'_r(1))^2` for `pureDeathPGF`. -/
theorem pureDeathPGF_variance_deriv_one {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, a i ≠ 0) :
    iteratedDeriv 2 (pureDeathPGF a r) 1 + deriv (pureDeathPGF a r) 1 -
        (deriv (pureDeathPGF a r) 1) ^ 2 =
      (∑ i ∈ Finset.Icc 1 r, 1 / (a i) ^ 2) - (∑ i ∈ Finset.Icc 1 r, 1 / a i) := by
  induction r with
  | zero =>
    rw [pureDeathPGF_zero_fun]
    have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 = 0 := deriv_const 1 1
    have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) 1 = 0 := by
      change iteratedDeriv (1 + 1) (fun _ : ℝ ↦ (1 : ℝ)) 1 = 0
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun x ↦ deriv_const x 1
      rw [this, deriv_const]
    simp [hd1, hd2]
  | succ r ih =>
    have hr_ne : a (r + 1) ≠ 0 := ha (r + 1) (by simp)
    let g : ℝ → ℝ := fun x ↦ (a (r + 1) * x) / (1 - x * (1 - a (r + 1)))
    have hfn : pureDeathPGF a (r + 1) = g * pureDeathPGF a r := pureDeathPGF_succ_fun a r
    have hleib := iteratedDeriv_mul (contDiffAt_two_pureDeathFactor_one hr_ne)
      (contDiffAt_two_pureDeathPGF_one (ha_Icc_prev ha))
    have hg0 : g 1 = 1 := by
      dsimp [g]; have : 1 - (1 : ℝ) * (1 - a (r + 1)) = a (r + 1) := by ring
      rw [mul_one, this, div_self hr_ne]
    have hg1 : deriv g 1 = 1 / a (r + 1) := (hasDerivAt_pureDeathFactor_one hr_ne).deriv
    have hg2 : iteratedDeriv 2 g 1 = 2 * (1 - a (r + 1)) / (a (r + 1)) ^ 2 :=
      iteratedDeriv_two_pureDeathFactor_one hr_ne
    have hf0 : iteratedDeriv 0 (pureDeathPGF a r) 1 = 1 := by
      rw [iteratedDeriv_zero]; exact pureDeathPGF_one (ha_Icc_prev ha)
    have hsum3 : ∑ i ∈ Finset.range 3,
        (Nat.choose 2 i : ℝ) * iteratedDeriv i g 1 * iteratedDeriv (2 - i) (pureDeathPGF a r) 1 =
        iteratedDeriv 2 (pureDeathPGF a r) 1 +
          2 * deriv g 1 * deriv (pureDeathPGF a r) 1 + iteratedDeriv 2 g 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [iteratedDeriv_zero, iteratedDeriv_one, hg0, hf0]
    have hd_succ : deriv (g * pureDeathPGF a r) 1 = deriv g 1 + deriv (pureDeathPGF a r) 1 := by
      rw [← hfn, deriv_pureDeathPGF_one ha, deriv_pureDeathPGF_one (ha_Icc_prev ha), hg1,
        Icc_one_succ, Finset.sum_insert (by simp)]
    have hfac_var : iteratedDeriv 2 g 1 + deriv g 1 - (deriv g 1) ^ 2 =
        1 / (a (r + 1)) ^ 2 - 1 / a (r + 1) := by rw [hg2, hg1]; field_simp [hr_ne]; ring
    have hcomb : iteratedDeriv 2 (pureDeathPGF a (r + 1)) 1 + deriv (pureDeathPGF a (r + 1)) 1 -
          (deriv (pureDeathPGF a (r + 1)) 1) ^ 2 =
        (iteratedDeriv 2 g 1 + deriv g 1 - (deriv g 1) ^ 2) +
          (iteratedDeriv 2 (pureDeathPGF a r) 1 + deriv (pureDeathPGF a r) 1 -
            (deriv (pureDeathPGF a r) 1) ^ 2) := by
      rw [hfn, hleib, hsum3, hd_succ]; ring
    rw [hcomb, hfac_var, ih (ha_Icc_prev ha), Icc_one_succ, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)]; ring

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact Integrable.add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_fun s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma memLp_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem memLp_two_cast_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    MemLp (Nat.cast : ℕ → ℝ) 2 (geometricMeasure p) := by
  rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable,
    integrable_geometricMeasure_iff hp]
  have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun h ↦ hp (Subtype.ext h.symm))
  have hnorm : ‖1 - (p : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.2.2)]; linarith
  refine ((summable_pow_mul_geometric_of_norm_lt_one 2 hnorm).mul_left (p : ℝ)).congr fun n ↦ ?_
  simp; ring

private theorem memLp_two_geomSojourn_coord {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) (i : Fin r) :
    MemLp (fun k : Fin r → ℕ ↦ (k i : ℝ) + 1) 2 (geomSojournExtraLaw a r) := by
  rcases ha (i.1 + 1) (by rw [Finset.mem_Icc]; omega) with ⟨hi0, _⟩
  exact ((memLp_two_cast_geometricMeasure (geomExtraParam_ne_zero hi0)).add
    (memLp_const 1)).comp_measurePreserving (measurePreserving_eval_geomSojourn a r i)

private theorem map_cast_pureDeathDuration_eq {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) :
    (pureDeathChainLaw a r).map (fun ω ↦ (pureDeathDuration ω : ℝ)) =
      (geomSojournExtraLaw a r).map (fun k : Fin r → ℕ ↦ ∑ i : Fin r, ((k i : ℝ) + 1)) := by
  have hf1 : (fun ω : ℕ → ℕ ↦ (pureDeathDuration ω : ℝ)) =
      (Nat.cast : ℕ → ℝ) ∘ pureDeathDuration := rfl
  have hf2 : (fun k : Fin r → ℕ ↦ ∑ i : Fin r, ((k i : ℝ) + 1)) =
      (Nat.cast : ℕ → ℝ) ∘ (fun k : Fin r → ℕ ↦ ∑ i ∈ Finset.Icc 1 r, geomSojourn r i k) := by
    ext k; simp [sum_geomSojourn_Icc_eq_sum_geomSojournFin]
  rw [hf1, hf2, ← Measure.map_map (measurable_of_countable _) measurable_pureDeathDuration,
    ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    pureDeathDuration_map_eq_geomSojourn_sum ha]

/-- `pureDeathDuration` has finite second moment (`MemLp _ 2`) when all `a(i) > 0`. -/
theorem memLp_two_pureDeathDuration {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) :
    MemLp (fun ω ↦ (pureDeathDuration ω : ℝ)) 2 (pureDeathChainLaw a r) := by
  let S : (Fin r → ℕ) → ℝ := fun k ↦ ∑ i : Fin r, ((k i : ℝ) + 1)
  have hS_memLp : MemLp S 2 (geomSojournExtraLaw a r) :=
    memLp_finset_sum_fun Finset.univ fun i _ ↦ memLp_two_geomSojourn_coord ha i
  have hS_meas : Measurable S := measurable_of_countable _
  have hD_meas : Measurable (fun ω : ℕ → ℕ ↦ (pureDeathDuration ω : ℝ)) :=
    (measurable_of_countable _).comp measurable_pureDeathDuration
  have h1 := (memLp_map_measure_iff (p := 2) (μ := pureDeathChainLaw a r)
    stronglyMeasurable_id.aestronglyMeasurable hD_meas.aemeasurable).mp
  have h2 := (memLp_map_measure_iff (p := 2) (μ := geomSojournExtraLaw a r)
    stronglyMeasurable_id.aestronglyMeasurable hS_meas.aemeasurable).mpr hS_memLp
  rw [map_cast_pureDeathDuration_eq ha] at h1
  change MemLp (id ∘ fun ω ↦ (pureDeathDuration ω : ℝ)) 2 (pureDeathChainLaw a r)
  exact h1 h2

theorem integrable_pureDeathDuration {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) :
    Integrable (fun ω ↦ (pureDeathDuration ω : ℝ)) (pureDeathChainLaw a r) :=
  (memLp_two_pureDeathDuration ha).integrable one_le_two

/-- **General expectation formula for the pure-death longevity**:
`𝔼[D_r] = ∑_{i=1}^r 1 / a(i)`. -/
theorem pureDeathMean_eq_sum {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) :
    (∫ ω, (pureDeathDuration ω : ℝ) ∂pureDeathChainLaw a r) =
      ∑ i ∈ Finset.Icc 1 r, 1 / a i := by
  let S : (Fin r → ℕ) → ℝ := fun k ↦ ∑ i : Fin r, ((k i : ℝ) + 1)
  have hD_meas : Measurable (fun ω : ℕ → ℕ ↦ (pureDeathDuration ω : ℝ)) :=
    (measurable_of_countable _).comp measurable_pureDeathDuration
  have hS_meas : Measurable S := measurable_of_countable _
  have h1 := integral_map (μ := pureDeathChainLaw a r)
    hD_meas.aemeasurable stronglyMeasurable_id.aestronglyMeasurable
  have h2 := integral_map (μ := geomSojournExtraLaw a r)
    hS_meas.aemeasurable stronglyMeasurable_id.aestronglyMeasurable
  simp only [id_eq] at h1 h2
  rw [map_cast_pureDeathDuration_eq ha] at h1
  rw [h1.symm.trans h2, integral_finset_sum_fun Finset.univ fun i _ ↦
    (memLp_two_geomSojourn_coord ha i).integrable one_le_two]
  have hterm : ∀ i : Fin r,
      (∫ k : Fin r → ℕ, ((k i : ℝ) + 1) ∂geomSojournExtraLaw a r) = 1 / a (i.1 + 1) := fun i ↦ by
    rcases ha (i.1 + 1) (by rw [Finset.mem_Icc]; omega) with ⟨hi0, hi1⟩
    have hmp := measurePreserving_eval_geomSojourn a r i
    have hcast_int : Integrable (fun k : Fin r → ℕ ↦ (k i : ℝ)) (geomSojournExtraLaw a r) :=
      ((memLp_two_cast_geometricMeasure (geomExtraParam_ne_zero hi0)).comp_measurePreserving
        hmp).integrable one_le_two
    have hlaw_cast : HasLaw (fun k : Fin r → ℕ ↦ (k i : ℝ))
        ((geometricMeasure (geomExtraParam (a (i.1 + 1)))).map (Nat.cast : ℕ → ℝ))
        (geomSojournExtraLaw a r) := by
      refine ⟨((measurable_of_countable _).comp (measurable_pi_apply i)).aemeasurable, ?_⟩
      change (geomSojournExtraLaw a r).map ((Nat.cast : ℕ → ℝ) ∘ Function.eval i) = _
      rw [← Measure.map_map (measurable_of_countable (Nat.cast : ℕ → ℝ)) (measurable_pi_apply i),
        hmp.map_eq]
    rw [integral_add hcast_int (integrable_const 1),
      integral_of_hasLaw_map_cast_geometricMeasure hlaw_cast, integral_const, probReal_univ,
      smul_eq_mul, one_mul, coe_geomExtraParam_of_mem hi0.le hi1]
    have hne : a (i.1 + 1) ≠ 0 := ne_of_gt hi0
    field_simp [hne]; ring
  simp_rw [hterm]
  exact sum_fin_succ_eq_Icc r (fun j ↦ 1 / a j)

theorem pureDeathMean_eq_deriv_pureDeathPGF_one {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) :
    (∫ ω, (pureDeathDuration ω : ℝ) ∂pureDeathChainLaw a r) = deriv (pureDeathPGF a r) 1 := by
  rw [pureDeathMean_eq_sum ha, deriv_pureDeathPGF_one (fun i hi ↦ ne_of_gt (ha i hi).1)]

/-- **General variance formula for the pure-death longevity**:
`Var(D_r) = ∑_{i=1}^r 1 / a(i)^2 - ∑_{i=1}^r 1 / a(i)`. -/
theorem pureDeathVariance_eq_sum {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) :
    variance (fun ω ↦ (pureDeathDuration ω : ℝ)) (pureDeathChainLaw a r) =
      (∑ i ∈ Finset.Icc 1 r, 1 / (a i) ^ 2) - (∑ i ∈ Finset.Icc 1 r, 1 / a i) := by
  let X : Fin r → ℕ → ℝ := fun _ n ↦ (n : ℝ) + 1
  let S : (Fin r → ℕ) → ℝ := ∑ i : Fin r, fun k ↦ X i (k i)
  have hS_eq : (fun k : Fin r → ℕ ↦ ∑ i : Fin r, ((k i : ℝ) + 1)) = S := by
    ext k; simp [S, X, Finset.sum_apply]
  have hD_meas : Measurable (fun ω : ℕ → ℕ ↦ (pureDeathDuration ω : ℝ)) :=
    (measurable_of_countable _).comp measurable_pureDeathDuration
  have hS_meas : Measurable S := measurable_of_countable _
  rw [← variance_id_map hD_meas.aemeasurable, map_cast_pureDeathDuration_eq ha, hS_eq,
    variance_id_map hS_meas.aemeasurable, geomSojournExtraLaw_def]
  have hmemLp : ∀ i : Fin r,
      MemLp (X i) 2 (geometricMeasure (geomExtraParam (a (i.1 + 1)))) := fun i ↦ by
    rcases ha (i.1 + 1) (by rw [Finset.mem_Icc]; omega) with ⟨hi0, _⟩
    exact (memLp_two_cast_geometricMeasure (geomExtraParam_ne_zero hi0)).add (memLp_const 1)
  rw [variance_sum_pi hmemLp]
  have hterm : ∀ i : Fin r,
      variance (X i) (geometricMeasure (geomExtraParam (a (i.1 + 1)))) =
        1 / (a (i.1 + 1)) ^ 2 - 1 / a (i.1 + 1) := fun i ↦ by
    rcases ha (i.1 + 1) (by rw [Finset.mem_Icc]; omega) with ⟨hi0, hi1⟩
    dsimp [X]
    rw [variance_add_const (measurable_of_countable _).aestronglyMeasurable 1,
      ← variance_id_map (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable,
      variance_id_map_cast_geometricMeasure, coe_geomExtraParam_of_mem hi0.le hi1]
    have hne : a (i.1 + 1) ≠ 0 := ne_of_gt hi0
    field_simp [hne]
  simp_rw [hterm, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (sum_fin_succ_eq_Icc r (fun j ↦ 1 / (a j) ^ 2))
    (sum_fin_succ_eq_Icc r (fun j ↦ 1 / a j))

theorem pureDeathVariance_eq_deriv_pureDeathPGF_one {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) :
    variance (fun ω ↦ (pureDeathDuration ω : ℝ)) (pureDeathChainLaw a r) =
      iteratedDeriv 2 (pureDeathPGF a r) 1 + deriv (pureDeathPGF a r) 1 -
        (deriv (pureDeathPGF a r) 1) ^ 2 := by
  rw [pureDeathVariance_eq_sum ha,
    pureDeathPGF_variance_deriv_one (fun i hi ↦ ne_of_gt (ha i hi).1)]

/-! ### 4. Geometric specialization `a(r) = α^r` (`0 < α < 1`) and limiting CV -/

/-- Closed-form geometric sum `∑_{i=1}^r 1 / α^i = (1 - α^r) / ((1 - α) α^r)` for `0 < α < 1`. -/
theorem geomPureDeathMean_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ) :
    (∑ i ∈ Finset.Icc 1 r, 1 / α ^ i) = (1 - α ^ r) / ((1 - α) * α ^ r) := by
  have hne0 : α ≠ 0 := ne_of_gt hα0
  have hsub_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih]
    field_simp [hsub_ne, pow_ne_zero r hne0, pow_ne_zero (r + 1) hne0]; ring

theorem geomPureDeathMean_integral_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ) :
    (∫ ω, (pureDeathDuration ω : ℝ) ∂pureDeathChainLaw (fun i ↦ α ^ i) r) =
      (1 - α ^ r) / ((1 - α) * α ^ r) := by
  have ha : ∀ i ∈ Finset.Icc 1 r, 0 < α ^ i ∧ α ^ i ≤ 1 := fun i _ ↦
    ⟨pow_pos hα0 i, pow_le_one₀ hα0.le hα1.le⟩
  rw [pureDeathMean_eq_sum ha, geomPureDeathMean_eq hα0 hα1 r]

/-- Closed-form variance sum `∑_{i=1}^r 1 / α^{2i} - ∑_{i=1}^r 1 / α^i` for `0 < α < 1`. -/
theorem geomPureDeathVariance_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ) :
    (∑ i ∈ Finset.Icc 1 r, 1 / α ^ (2 * i)) - (∑ i ∈ Finset.Icc 1 r, 1 / α ^ i) =
      ((1 - α ^ r) * (1 - α ^ (r + 1))) / ((1 - α ^ 2) * α ^ (2 * r)) := by
  have hsum2 : (∑ i ∈ Finset.Icc 1 r, 1 / α ^ (2 * i)) =
      (1 - (α ^ 2) ^ r) / ((1 - α ^ 2) * (α ^ 2) ^ r) := by
    have hcongr : (∑ i ∈ Finset.Icc 1 r, 1 / α ^ (2 * i)) =
        ∑ i ∈ Finset.Icc 1 r, 1 / (α ^ 2) ^ i := Finset.sum_congr rfl fun _ _ ↦ by rw [← pow_mul]
    rw [hcongr, geomPureDeathMean_eq (sq_pos_of_pos hα0) (by nlinarith) r]
  rw [hsum2, geomPureDeathMean_eq hα0 hα1 r, ← pow_mul]
  have hne0 : α ≠ 0 := ne_of_gt hα0
  field_simp [show 1 - α ≠ 0 by linarith, show 1 - α ^ 2 ≠ 0 by nlinarith,
    pow_ne_zero r hne0, pow_ne_zero (2 * r) hne0]; ring

theorem geomPureDeathVariance_process_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ) :
    variance (fun ω ↦ (pureDeathDuration ω : ℝ)) (pureDeathChainLaw (fun i ↦ α ^ i) r) =
      ((1 - α ^ r) * (1 - α ^ (r + 1))) / ((1 - α ^ 2) * α ^ (2 * r)) := by
  have ha : ∀ i ∈ Finset.Icc 1 r, 0 < α ^ i ∧ α ^ i ≤ 1 := fun i _ ↦
    ⟨pow_pos hα0 i, pow_le_one₀ hα0.le hα1.le⟩
  rw [pureDeathVariance_eq_sum ha]
  have hsq_congr : (∑ i ∈ Finset.Icc 1 r, 1 / (α ^ i) ^ 2) =
      ∑ i ∈ Finset.Icc 1 r, 1 / α ^ (2 * i) := Finset.sum_congr rfl fun _ _ ↦ by rw [← pow_mul']
  rw [hsq_congr, geomPureDeathVariance_eq hα0 hα1 r]

/-- Coefficient of variation `√Var(D_r) / 𝔼[D_r]` of the geometric pure-death chain `a(i) = α^i`
started at `r`. -/
def geomPureDeathCoeffVar (α : ℝ) (r : ℕ) : ℝ :=
  Real.sqrt (variance (fun ω ↦ (pureDeathDuration ω : ℝ))
      (pureDeathChainLaw (fun i ↦ α ^ i) r)) /
    (∫ ω, (pureDeathDuration ω : ℝ) ∂pureDeathChainLaw (fun i ↦ α ^ i) r)

theorem geomPureDeathCoeffVar_def (α : ℝ) :
    geomPureDeathCoeffVar α = fun r ↦
      Real.sqrt (variance (fun ω ↦ (pureDeathDuration ω : ℝ))
          (pureDeathChainLaw (fun i ↦ α ^ i) r)) /
        (∫ ω, (pureDeathDuration ω : ℝ) ∂pureDeathChainLaw (fun i ↦ α ^ i) r) := by rfl

@[simp]
theorem geomPureDeathCoeffVar_apply (α : ℝ) (r : ℕ) :
    geomPureDeathCoeffVar α r =
      Real.sqrt (variance (fun ω ↦ (pureDeathDuration ω : ℝ))
          (pureDeathChainLaw (fun i ↦ α ^ i) r)) /
        (∫ ω, (pureDeathDuration ω : ℝ) ∂pureDeathChainLaw (fun i ↦ α ^ i) r) := by rfl

/-- **Limiting coefficient of variation for `a(r) = α^r` (`0 < α < 1`)**:
`lim_{r → ∞} √Var(D_r) / 𝔼[D_r] = √((1 - α) / (1 + α))`. -/
theorem tendsto_geomPureDeathCoeffVar {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (geomPureDeathCoeffVar α) Filter.atTop
      (𝓝 (Real.sqrt ((1 - α) / (1 + α)))) := by
  have hev : geomPureDeathCoeffVar α =ᶠ[Filter.atTop]
      fun r : ℕ ↦ Real.sqrt (((1 - α) * (1 - α ^ (r + 1))) / ((1 + α) * (1 - α ^ r))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    rw [geomPureDeathCoeffVar_apply, geomPureDeathVariance_process_eq hα0 hα1 r,
      geomPureDeathMean_integral_eq hα0 hα1 r]
    have hpow_lt : α ^ r < 1 := pow_lt_one₀ hα0.le hα1 (by omega)
    have hmean_pos : 0 < (1 - α ^ r) / ((1 - α) * α ^ r) :=
      div_pos (by linarith) (mul_pos (by linarith) (pow_pos hα0 r))
    have hvar_nonneg : 0 ≤ ((1 - α ^ r) * (1 - α ^ (r + 1))) / ((1 - α ^ 2) * α ^ (2 * r)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith [pow_le_one₀ hα0.le hα1.le (n := r + 1)]))
        (mul_nonneg (by nlinarith) (pow_nonneg hα0.le _))
    rw [← Real.sqrt_sq hmean_pos.le, ← Real.sqrt_div hvar_nonneg]
    congr 1
    have hne0 : α ≠ 0 := ne_of_gt hα0
    field_simp [show 1 - α ≠ 0 by linarith, show 1 + α ≠ 0 by linarith,
      show 1 - α ^ 2 ≠ 0 by nlinarith, show 1 - α ^ r ≠ 0 by linarith,
      pow_ne_zero r hne0, pow_ne_zero (2 * r) hne0]
    rw [pow_mul']; ring
  rw [Filter.tendsto_congr' hev]
  have hpow : Filter.Tendsto (fun r : ℕ ↦ α ^ r) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1
  have hnum : Filter.Tendsto (fun r : ℕ ↦ (1 - α) * (1 - α ^ (r + 1))) Filter.atTop
      (𝓝 ((1 - α) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (hpow.comp (Filter.tendsto_add_atTop_nat 1)))
  have hden : Filter.Tendsto (fun r : ℕ ↦ (1 + α) * (1 - α ^ r)) Filter.atTop
      (𝓝 ((1 + α) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow)
  have hquot := hnum.div hden (by linarith)
  simp only [sub_zero, mul_one] at hquot
  exact hquot.sqrt

end Papers.arxiv_2301_05633
