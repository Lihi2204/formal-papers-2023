module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Somayeh Shamsi, Mathieu
   Besançon, Pierre Le Bodic, "Probabilistic Lookahead Strong Branching via a Stochastic
   Abstract Branching Model", arXiv:2312.07041, https://arxiv.org/abs/2312.07041v4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2312_07041.DistributionFitting
public import Papers.arxiv_2312_07041.StrongBranching

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# End-to-End Integration of Pareto Fitting, MIP Strong Branching, and Pandora's MVB

This module integrates the distribution-fitting estimators (`DistributionFitting`), the MIP strong
branching formulation (`MixedIntegerMIP`), Pandora's Multi-Variable Branching model (`PandoraMVB`),
and Algorithm 1 (`StrongBranching`) under standard Lean axioms:

- **Maximum-likelihood zero-inflated Pareto fitting**: `fitMixedParetoParams` and
  `fitMixedParetoFromGains`, proving `IsProbabilityMeasure` for any observed gain list,
  `IsAdmissibleGainLaw` whenever at least one positive gain is observed, and exact specialization on
  singleton-positive samples padded with zeros (`fitMixedParetoFromGains_singleton_zeros`).
- **Genuine MIP early-stopping integration**: `exists_mip_plsb_early_stop` constructs a genuine
  9-variable mixed-integer linear program (`Fin 9 → ℝ` with `Fin 18` constraints) with LP optimum
  `xHat` and child LP optima constructed directly via `BranchingCandidate.ofMIP`, showing
  `runProbLookaheadSB` with SCIP/PL-SB defaults (`scipDefaultLookahead = 9`,
  `scipDefaultSBLPIterBudget = 10^6`, `plsbDefaultLookaheadFraction = 3/5`) and
  `fitMixedParetoFromGains` stops early with `.probLookahead` before evaluating candidate `8` or
  reaching `L^max`.
- **Mixed-Pareto continuation & adaptive PVB separation**:
  `exists_plsb_continues_under_mixedParetoLaw` verifies strong branching continues beyond
  `φ * L^max` when `ProbLookaheadStops` fails, and `exists_adaptive_isExpectedSolvablePVB_nonneg`
  builds a nonnegative-gain adaptive `PVBStrategy` using `sbStep` restarts over
  `(Measure.dirac 0).atomMixture 1 (1 / 2)` where every static SVB tree fails almost everywhere.

## Main declarations

- `fitMixedParetoParams`, `fitMixedParetoFromGains`, `fitMixedParetoParams_pos`,
  `isProbabilityMeasure_fitMixedParetoFromGains`, `isAdmissibleGainLaw_fitMixedParetoFromGains`,
  `fitMixedParetoFromGains_singleton_zeros`
- `exists_mip_plsb_early_stop`, `exists_plsb_continues_under_mixedParetoLaw`,
  `exists_adaptive_isExpectedSolvablePVB_nonneg`

## Source correspondence

Corresponds to `arXiv:2312.07041v4` (`dynamiclookahead.tex`):
- Sections 5 & 6 (fitting mixed Pareto on observed nonzero dual gains inside Algorithm 1):
  `fitMixedParetoParams`, `fitMixedParetoFromGains`, `exists_mip_plsb_early_stop`,
  `exists_plsb_continues_under_mixedParetoLaw`.
- Section 3.2 (adaptive restart advantage in Pandora's MVB):
  `exists_adaptive_isExpectedSolvablePVB_nonneg`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_07041

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

/-! ### Empirical Fitting of Zero-Inflated Pareto Dual Gain Distributions -/

section ParetoFitting

/-- Computes fitted mixed-Pareto parameters `(t, r, p₀)` from an empirical list `gains` of shifted
dual gains, using `zeroMassMLE`, `paretoMLEThreshold`, and `paretoMLEShape` on the strictly
positive gains (with positive fallback `1` when zero or one distinct positive value is observed).
-/
def fitMixedParetoParams (gains : List ℝ) : ℝ × ℝ × unitInterval := by
  classical
  let n₀ := (gains.filter fun g ↦ decide (g ≤ 0)).length
  let posList := gains.filter fun g ↦ decide (0 < g)
  let p₀ : unitInterval :=
    ⟨zeroMassMLE n₀ posList.length, zeroMassMLE_nonneg n₀ posList.length,
      zeroMassMLE_le_one n₀ posList.length⟩
  exact
    if hpos : posList = [] then (1, 1, p₀)
    else
      let _ : Nonempty (Fin posList.length) := ⟨⟨0, List.length_pos_iff.mpr hpos⟩⟩
      let y : Fin posList.length → ℝ := fun k ↦ posList[k]
      let rRaw := paretoMLEShape y
      (paretoMLEThreshold y, if 0 < rRaw then rRaw else 1, p₀)

/-- Fitted zero-inflated Pareto dual gain law `mixedParetoLaw t r p₀` constructed from observed
dual gains `gains`. -/
def fitMixedParetoFromGains (gains : List ℝ) : Measure ℝ :=
  let params := fitMixedParetoParams gains
  mixedParetoLaw params.1 params.2.1 params.2.2

/-- Definitional unfolding of `fitMixedParetoFromGains`. -/
theorem fitMixedParetoFromGains_def (gains : List ℝ) :
    fitMixedParetoFromGains gains =
      mixedParetoLaw (fitMixedParetoParams gains).1 (fitMixedParetoParams gains).2.1
        (fitMixedParetoParams gains).2.2 := by rfl

/-- The fitted threshold `t` and shape `r` returned by `fitMixedParetoParams` are always strictly
positive. -/
theorem fitMixedParetoParams_pos (gains : List ℝ) :
    0 < (fitMixedParetoParams gains).1 ∧ 0 < (fitMixedParetoParams gains).2.1 := by
  classical
  dsimp only [fitMixedParetoParams]
  by_cases hpos : (gains.filter fun g ↦ decide (0 < g)) = []
  · rw [dite_eq_left hpos]; exact ⟨zero_lt_one, zero_lt_one⟩
  · rw [dite_eq_right hpos]
    have _ : Nonempty (Fin (gains.filter fun g ↦ decide (0 < g)).length) :=
      ⟨⟨0, List.length_pos_iff.mpr hpos⟩⟩
    have hy : ∀ k : Fin (gains.filter fun g ↦ decide (0 < g)).length,
        0 < (gains.filter fun g ↦ decide (0 < g))[k] := fun k ↦ by
      have hmem := List.getElem_mem k.isLt
      simp only [List.mem_filter, decide_eq_true_eq] at hmem
      exact hmem.2
    refine ⟨paretoMLEThreshold_pos hy, ?_⟩
    split_ifs <;> linarith

/-- Whenever `gains` contains at least one strictly positive gain, the fitted zero-atom weight `p₀`
is strictly less than `1`. -/
theorem fitMixedParetoParams_p0_lt_one {gains : List ℝ} (hpos : ∃ g ∈ gains, 0 < g) :
    ((fitMixedParetoParams gains).2.2 : ℝ) < 1 := by
  classical
  obtain ⟨g, hgmem, hgpos⟩ := hpos
  dsimp only [fitMixedParetoParams]
  have hmem : g ∈ gains.filter fun x ↦ decide (0 < x) := by
    simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨hgmem, hgpos⟩
  have hlen : 0 < (gains.filter fun x ↦ decide (0 < x)).length := List.length_pos_of_mem hmem
  have hne : (gains.filter fun x ↦ decide (0 < x)) ≠ [] := List.length_pos_iff.mp hlen
  rw [dite_eq_right hne]
  exact zeroMassMLE_lt_one _ hlen

/-- `fitMixedParetoFromGains gains` is unconditionally a probability measure for every list
`gains`. -/
theorem isProbabilityMeasure_fitMixedParetoFromGains (gains : List ℝ) :
    IsProbabilityMeasure (fitMixedParetoFromGains gains) := by
  have hpos := fitMixedParetoParams_pos gains
  rw [fitMixedParetoFromGains_def]
  exact isProbabilityMeasure_mixedParetoLaw hpos.1 hpos.2 _

/-- Whenever `gains` contains at least one strictly positive observation,
`fitMixedParetoFromGains gains` satisfies `IsAdmissibleGainLaw` at every threshold `gMax`. -/
theorem isAdmissibleGainLaw_fitMixedParetoFromGains {gains : List ℝ} (hpos : ∃ g ∈ gains, 0 < g)
    (gMax : ℝ) : IsAdmissibleGainLaw (fitMixedParetoFromGains gains) gMax := by
  have hpar := fitMixedParetoParams_pos gains
  have hp0 := fitMixedParetoParams_p0_lt_one hpos
  rw [fitMixedParetoFromGains_def]
  exact isAdmissibleGainLaw_mixedParetoLaw hpar.1 hpar.2 hp0 gMax

/-- Exact evaluation of `fitMixedParetoFromGains` on `a :: List.replicate n 0` for `0 < a`:
returns `mixedParetoLaw a 1 ⟨zeroMassMLE n 1, ...⟩`. -/
theorem fitMixedParetoFromGains_singleton_zeros {a : ℝ} (ha : 0 < a) (n : ℕ) :
    fitMixedParetoFromGains (a :: List.replicate n 0) =
      mixedParetoLaw a 1 ⟨zeroMassMLE n 1, zeroMassMLE_nonneg n 1, zeroMassMLE_le_one n 1⟩ := by
  classical
  have hfilter_pos : (a :: List.replicate n 0).filter (fun g ↦ decide (0 < g)) = [a] := by
    have hrep : (List.replicate n (0 : ℝ)).filter (fun g ↦ decide (0 < g)) = [] := by
      induction n with | zero => simp | succ _ ihm => simp [List.replicate_succ, ihm]
    simp [ha, hrep]
  have hfilter_nonpos :
      (a :: List.replicate n 0).filter (fun g ↦ decide (g ≤ 0)) = List.replicate n 0 := by
    have hrep : (List.replicate n (0 : ℝ)).filter (fun g ↦ decide (g ≤ 0)) =
        List.replicate n 0 := by
      induction n with | zero => simp | succ _ _ => simp [List.replicate_succ]
    simp [not_le.mpr ha, hrep]
  rw [fitMixedParetoFromGains_def]; dsimp only [fitMixedParetoParams]
  set posL := (a :: List.replicate n 0).filter fun g ↦ decide (0 < g)
  set negL := (a :: List.replicate n 0).filter fun g ↦ decide (g ≤ 0)
  have hne : posL ≠ [] := by simp [posL, hfilter_pos]
  rw [dite_eq_right hne]
  have _ : Nonempty (Fin posL.length) := ⟨⟨0, by simp [posL, hfilter_pos]⟩⟩
  have hget : ∀ k : Fin posL.length, posL[k] = a := by
    rintro ⟨kv, hklt⟩; have hk0 : kv = 0 := by simp [posL, hfilter_pos] at hklt; omega
    subst hk0; simp [posL, hfilter_pos]
  have ht : paretoMLEThreshold (fun k : Fin posL.length ↦ posL[k]) = a := by
    rw [paretoMLEThreshold_def]
    refine le_antisymm ((Finset.inf'_le (fun k : Fin posL.length ↦ posL[k])
        (Finset.mem_univ (⟨0, by simp [posL, hfilter_pos]⟩ : Fin posL.length))).trans
      (hget _).le) (by rw [Finset.le_inf'_iff]; exact fun k _ ↦ (hget k).ge)
  have hr_raw : paretoMLEShape (fun k : Fin posL.length ↦ posL[k]) = 0 := by
    rw [paretoMLEShape_def, ht]
    have hsum : (∑ k : Fin posL.length, Real.log (posL[k] / a)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hget k, div_self ha.ne', Real.log_one]
    rw [hsum, zero_div, inv_zero]
  have hp0_eq : (⟨zeroMassMLE negL.length posL.length, zeroMassMLE_nonneg _ _,
        zeroMassMLE_le_one _ _⟩ : unitInterval) =
      ⟨zeroMassMLE n 1, zeroMassMLE_nonneg n 1, zeroMassMLE_le_one n 1⟩ := by
    ext; simp [posL, negL, hfilter_pos, hfilter_nonpos]
  rw [ht, hr_raw, ite_eq_right (lt_irrefl (0 : ℝ)), hp0_eq]

end ParetoFitting

/-! ### Genuine MIP Early Stopping, Continuation, and Adaptive PVB Separation -/

section EndToEndWitnesses

private lemma sum_fin9_eq_add {f : Fin 9 → ℝ} (hf : ∀ j : Fin 9, j ≠ 0 → j ≠ 1 → f j = 0) :
    (∑ j : Fin 9, f j) = f 0 + f 1 := by
  have hsplit : (∑ j : Fin 9, f j) = ∑ j ∈ ({0, 1} : Finset (Fin 9)), f j := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hf j hj.1 hj.2
  rw [hsplit, Finset.sum_pair (by decide : (0 : Fin 9) ≠ 1)]

private lemma sum_fin9_eq_single {f : Fin 9 → ℝ} {k : Fin 9} (hf : ∀ j : Fin 9, j ≠ k → f j = 0) :
    (∑ j : Fin 9, f j) = f k :=
  Finset.sum_eq_single k (fun j _ hjk ↦ hf j hjk) (fun hk ↦ absurd (Finset.mem_univ k) hk)

private lemma foldl_zeroCand_continues {V : Type*} [DecidableEq V] (Lmax : ℝ) (γMax : ℕ)
    (φ : ℝ) (minNonzero : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    (cs : List (BranchingCandidate V))
    (hcs : ∀ c ∈ cs, c.downGain = 0 ∧ c.upGain = 0 ∧ c.auxScore = 0)
    (acc : StrongBranchingOutcome V) (hnot : acc.stopReason = none)
    (hbv : acc.bestVar.isSome) (hbs : 0 < acc.bestScore)
    (hL_bound : ((acc.noImprove + cs.length : ℕ) : ℝ) < φ * Lmax)
    (hnoL : ((acc.noImprove + cs.length : ℕ) : ℝ) < Lmax)
    (hlp_bound : acc.lpItersTotal + (cs.map (·.lpIters)).sum ≤ γMax) :
    let out := cs.foldl (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw) acc
    out.stopReason = none ∧ out.bestVar = acc.bestVar ∧ out.bestScore = acc.bestScore ∧
      out.bestGain = acc.bestGain ∧ out.noImprove = acc.noImprove + cs.length ∧
      out.iters = acc.iters + cs.length ∧
      out.gains = acc.gains ++ List.replicate cs.length 0 ∧
      out.nonzeroCount = acc.nonzeroCount ∧
      out.lpItersTotal = acc.lpItersTotal + (cs.map (·.lpIters)).sum := by
  induction cs generalizing acc with
  | nil => simp [hnot]
  | cons c cs ih =>
    have hc := hcs c (by simp)
    have hgain0 : shiftedDualGain ε c.downGain c.upGain = 0 := by
      rw [hc.1, hc.2.1, shiftedDualGain_self (by linarith)]
    have hscore0 : branchScore wGain (shiftedDualGain ε c.downGain c.upGain) c.auxScore = 0 := by
      rw [hgain0, hc.2.2, branchScore_apply]; ring
    have hnoimp : ¬ (acc.bestVar.isNone ∨
        acc.bestScore < branchScore wGain (shiftedDualGain ε c.downGain c.upGain) c.auxScore) := by
      rw [hscore0]; push Not; refine ⟨?_, hbs.le⟩
      cases hbv_eq : acc.bestVar with
      | none => simp [hbv_eq] at hbv
      | some _ => simp
    have hstep := strongBranchingStep_of_not_improved Lmax γMax φ minNonzero ε wGain G fitLaw
      hnot c hnoimp
    have hlen1 : ((acc.noImprove + 1 : ℕ) : ℝ) ≤
        ((acc.noImprove + (c :: cs).length : ℕ) : ℝ) := by
      exact_mod_cast (by dsimp; omega : acc.noImprove + 1 ≤ acc.noImprove + (c :: cs).length)
    have hcont : (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc c).stopReason =
        none := by
      refine strongBranchingStep_continues Lmax γMax φ minNonzero ε wGain G fitLaw acc c hnot
        ?_ ?_ ?_
      · rw [ite_eq_right hnoimp]; exact hlen1.trans_lt hnoL
      · have h1 : acc.lpItersTotal + c.lpIters ≤
            acc.lpItersTotal + ((c :: cs).map (·.lpIters)).sum := by
          simp only [List.map_cons, List.sum_cons]; omega
        exact h1.trans hlp_bound
      · rw [ite_eq_right hnoimp]; intro hconj; linarith [hconj.1, hlen1, hL_bound]
    have hnz : (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc c).nonzeroCount =
        acc.nonzeroCount := by
      rw [strongBranchingStep_nonzeroCount_of_none _ _ _ _ _ _ _ _ hnot, hgain0,
        ite_eq_right (lt_irrefl (0 : ℝ))]
    have hlp_step :
        (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc c).lpItersTotal =
          acc.lpItersTotal + c.lpIters :=
      strongBranchingStep_lpItersTotal_of_none _ _ _ _ _ _ _ _ hnot c
    have hlen_eq : acc.noImprove + 1 + cs.length = acc.noImprove + (c :: cs).length := by
      simp only [List.length_cons]; omega
    have hih := ih (fun x hx ↦ hcs x (by simp [hx]))
      (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw acc c) hcont
      (by rw [hstep.1]; exact hbv) (by rw [hstep.2.1]; exact hbs)
      (by rw [hstep.2.2.2, hlen_eq]; exact hL_bound)
      (by rw [hstep.2.2.2, hlen_eq]; exact hnoL)
      (by rw [hlp_step]; simp only [List.map_cons, List.sum_cons] at hlp_bound; omega)
    dsimp only at hih ⊢
    rw [List.foldl_cons, hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
      hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2, hstep.1, hstep.2.1, hstep.2.2.1,
      hstep.2.2.2, strongBranchingStep_iters_of_none _ _ _ _ _ _ _ _ hnot,
      strongBranchingStep_gains_of_none _ _ _ _ _ _ _ _ hnot, hgain0, hnz, hlp_step,
      List.length_cons, List.replicate_succ, List.map_cons, List.sum_cons]
    refine ⟨rfl, rfl, rfl, rfl, by omega, by omega, by simp [List.append_assoc], rfl, by omega⟩

private lemma foldl_pos_then_zeros {V : Type*} [DecidableEq V] (Lmax : ℝ) (γMax : ℕ)
    (φ : ℝ) (minNonzero : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (wGain G : ℝ) (fitLaw : List ℝ → Measure ℝ)
    (γSBInit : ℕ) (initPseudo : V → ℝ × ℝ) (initCounts : V → ℕ)
    (c0 : BranchingCandidate V) (mid : List (BranchingCandidate V))
    (hmid : ∀ c ∈ mid, c.downGain = 0 ∧ c.upGain = 0 ∧ c.auxScore = 0)
    (hg0 : 0 < shiftedDualGain ε c0.downGain c0.upGain)
    (hs0 : 0 < branchScore wGain (shiftedDualGain ε c0.downGain c0.upGain) c0.auxScore)
    (hL1 : (0 : ℝ) < Lmax) (hφL : 0 < φ * Lmax)
    (hL_mid : (mid.length : ℝ) < φ * Lmax) (hnoL_mid : (mid.length : ℝ) < Lmax)
    (hlp : γSBInit + c0.lpIters + (mid.map (·.lpIters)).sum ≤ γMax) :
    let out := (c0 :: mid).foldl (strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw)
      (strongBranchingInit γSBInit initPseudo initCounts)
    out.stopReason = none ∧ out.bestVar = some c0.var ∧
      out.bestScore = branchScore wGain (shiftedDualGain ε c0.downGain c0.upGain) c0.auxScore ∧
      out.bestGain = shiftedDualGain ε c0.downGain c0.upGain ∧
      out.noImprove = mid.length ∧ out.iters = 1 + mid.length ∧
      out.gains = shiftedDualGain ε c0.downGain c0.upGain :: List.replicate mid.length 0 ∧
      out.nonzeroCount = 1 ∧
      out.lpItersTotal = γSBInit + c0.lpIters + (mid.map (·.lpIters)).sum := by
  let init0 := strongBranchingInit γSBInit initPseudo initCounts
  let acc1 := strongBranchingStep Lmax γMax φ minNonzero ε wGain G fitLaw init0 c0
  have himp : init0.bestVar.isNone ∨
      init0.bestScore < branchScore wGain (shiftedDualGain ε c0.downGain c0.upGain) c0.auxScore :=
    Or.inl (by simp [init0])
  have hnone := strongBranchingInit_stopReason (V := V) γSBInit initPseudo initCounts
  have hf := strongBranchingStep_of_improved Lmax γMax φ minNonzero ε wGain G fitLaw
    hnone c0 himp
  have hcont : acc1.stopReason = none := by
    refine strongBranchingStep_continues Lmax γMax φ minNonzero ε wGain G fitLaw init0 c0
      hnone ?_ ?_ ?_
    · rw [ite_eq_left himp]; simpa using hL1
    · rw [strongBranchingInit_lpItersTotal]; exact Nat.le_trans (Nat.le_add_right _ _) hlp
    · rw [ite_eq_left himp]; intro hc; exact not_le_of_gt hφL (by simpa using hc.1)
  have hlp1 : acc1.lpItersTotal = γSBInit + c0.lpIters := by
    rw [strongBranchingStep_lpItersTotal_of_none _ _ _ _ _ _ _ _ hnone,
      strongBranchingInit_lpItersTotal]
  have hit1 : acc1.iters = 1 := by
    rw [strongBranchingStep_iters_of_none _ _ _ _ _ _ _ _ hnone, strongBranchingInit_iters]
  have hg1 : acc1.gains = [shiftedDualGain ε c0.downGain c0.upGain] := by
    rw [strongBranchingStep_gains_of_none _ _ _ _ _ _ _ _ hnone, strongBranchingInit_gains]; rfl
  have hnz1 : acc1.nonzeroCount = 1 := by
    rw [strongBranchingStep_nonzeroCount_of_none _ _ _ _ _ _ _ _ hnone,
      strongBranchingInit_nonzeroCount, ite_eq_left hg0]
  have hno1 : acc1.noImprove = 0 := hf.2.2.2
  have hm := foldl_zeroCand_continues Lmax γMax φ minNonzero ε hε wGain G fitLaw mid hmid acc1
    hcont (by rw [hf.1]; rfl) (by rw [hf.2.1]; exact hs0)
    (by rw [hno1, zero_add]; exact hL_mid) (by rw [hno1, zero_add]; exact hnoL_mid) (by omega)
  dsimp only
  rw [List.foldl_cons, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2, hf.1, hf.2.1, hf.2.2.1,
    hno1, hit1, hlp1, hg1, hnz1]
  exact ⟨rfl, rfl, rfl, rfl, Nat.zero_add _, rfl, rfl, rfl, rfl⟩

/-- **Genuine MIP early stopping via Probabilistic Lookahead**:
on a 9-variable mixed-integer linear program (`Fin 9 → ℝ` with `Fin 18` linear inequalities and
fractional LP relaxation optimum `xHat = fun _ ↦ 1/2`), evaluating candidates constructed via
`BranchingCandidate.ofMIP` with proven LP and subproblem LP optimality (`IsLPOptimal`,
`IsSubproblemLPOptimal`), running `runProbLookaheadSB` with SCIP/PL-SB defaults
(`scipDefaultLookahead = 9`, `scipDefaultSBLPIterBudget = 10^6`,
`plsbDefaultLookaheadFraction = 3/5`) and `fitMixedParetoFromGains` stops early at `iters = 7`
with `.probLookahead` strictly before evaluating candidate `8` and strictly before static
`scipDefaultLookahead`. -/
theorem exists_mip_plsb_early_stop :
    ∃ (A : Matrix (Fin 18) (Fin 9) ℝ) (b : Fin 18 → ℝ) (c xHat : Fin 9 → ℝ)
      (cands : List (BranchingCandidate (Fin 9))),
      IsLPOptimal A b c xHat ∧
      xHat ∉ mixedIntPoints (Set.univ : Set (Fin 9)) ∧
      (∀ cand ∈ cands, cand.var ∈ branchingCandidates (Set.univ : Set (Fin 9)) xHat) ∧
      (∀ cand ∈ cands, 0 ≤ cand.downGain ∧ 0 ≤ cand.upGain) ∧
      (∀ cand ∈ cands, ∃ xL xR : Fin 9 → ℝ,
        IsSubproblemLPOptimal (leftBranchSet (A.halfspacePolyhedron b) xHat cand.var) c xL ∧
        IsSubproblemLPOptimal (rightBranchSet (A.halfspacePolyhedron b) xHat cand.var) c xR ∧
        cand.downGain = downGain c xHat xL ∧ cand.upGain = upGain c xHat xR) ∧
      let out := runProbLookaheadSB cands 8 scipDefaultLookahead 0 9 1
        scipDefaultSBLPIterBudget plsbDefaultLookaheadFraction 1 (1 / 100) 1 2
        fitMixedParetoFromGains (fun _ ↦ (0, 0)) (fun _ ↦ 0)
      out.stopReason = some .probLookahead ∧ out.iters = 7 ∧ out.iters < cands.length ∧
        (out.noImprove : ℝ) < scipDefaultLookahead ∧ out.bestVar = some 0 := by
  let A : Matrix (Fin 18) (Fin 9) ℝ := fun i j ↦
    if i = 0 then (if j = 0 ∨ j = 1 then 1 else 0)
    else if i = 1 then (if j = 0 then -1 else if j = 1 then 1 else 0)
    else if i = 2 then (if j = 0 then -1 else 0)
    else if i = 3 then (if j = 1 then -1 else 0)
    else
      let idx := (i.val - 4) / 2 + 2
      if j.val = idx then (if i.val % 2 = 0 then -1 else 1) else 0
  let b : Fin 18 → ℝ := fun i ↦
    if i = 0 then 1 else if i.val < 4 then 0 else if i.val % 2 = 0 then 0 else 1
  let c : Fin 9 → ℝ := fun j ↦ if j = 1 then -2 else 0
  let xHat : Fin 9 → ℝ := fun _ ↦ 1 / 2
  have hrow0_sum : ∀ y : Fin 9 → ℝ, (∑ j : Fin 9, A 0 j * y j) = y 0 + y 1 := fun y ↦ by
    have hs := sum_fin9_eq_add (f := fun j ↦ A 0 j * y j) fun j hj0 hj1 ↦ by simp [A, hj0, hj1]
    rw [hs]; simp [A]
  have hrow1_sum : ∀ y : Fin 9 → ℝ, (∑ j : Fin 9, A 1 j * y j) = -y 0 + y 1 := fun y ↦ by
    have hs := sum_fin9_eq_add (f := fun j ↦ A 1 j * y j) fun j hj0 hj1 ↦ by simp [A, hj0, hj1]
    rw [hs]; simp [A]
  have hpoly : ∀ (x : Fin 9 → ℝ), x 0 + x 1 ≤ 1 → -x 0 + x 1 ≤ 0 → 0 ≤ x 0 → 0 ≤ x 1 →
      (∀ j : Fin 9, 2 ≤ j.val → 0 ≤ x j ∧ x j ≤ 1) → x ∈ A.halfspacePolyhedron b := by
    intro x h0 h1 hx0 hx1 hbox i
    change dotProduct (A i) x ≤ b i; rw [dotProduct]
    by_cases hi0 : i = 0
    · subst hi0; rw [hrow0_sum x]; simpa [b] using h0
    · by_cases hi1 : i = 1
      · subst hi1; rw [hrow1_sum x]; simpa [b] using h1
      · by_cases hi2 : i = 2
        · subst hi2
          have hsum : (∑ j : Fin 9, A 2 j * x j) = -x 0 := by
            rw [sum_fin9_eq_single (k := (0 : Fin 9)) (f := fun j ↦ A 2 j * x j)
              fun j hj0 ↦ by simp [A, hj0]]
            simp [A]
          simpa [b, hsum] using hx0
        · by_cases hi3 : i = 3
          · subst hi3
            have hsum : (∑ j : Fin 9, A 3 j * x j) = -x 1 := by
              rw [sum_fin9_eq_single (k := (1 : Fin 9)) (f := fun j ↦ A 3 j * x j)
                fun j hj1 ↦ by simp [A, hj1]]
              simp [A]
            simpa [b, hsum] using hx1
          · have hi4 : 4 ≤ i.val := by
              rcases i with ⟨iv, hiv⟩
              have hne : iv ≠ 0 ∧ iv ≠ 1 ∧ iv ≠ 2 ∧ iv ≠ 3 :=
                ⟨fun h ↦ hi0 (Fin.ext h), fun h ↦ hi1 (Fin.ext h),
                  fun h ↦ hi2 (Fin.ext h), fun h ↦ hi3 (Fin.ext h)⟩
              omega
            let idx : ℕ := (i.val - 4) / 2 + 2
            let k : Fin 9 := ⟨idx, by dsimp [idx]; omega⟩
            have hs := sum_fin9_eq_single (k := k) (f := fun j ↦ A i j * x j) fun j hjk ↦ by
              have hne : j.val ≠ idx := fun hv ↦ hjk (Fin.ext hv)
              simp [A, hi0, hi1, hi2, hi3, idx, hne]
            have hsum : (∑ j : Fin 9, A i j * x j) =
                (if i.val % 2 = 0 then -1 else 1) * x k := by
              simpa [A, hi0, hi1, hi2, hi3, k, idx] using hs
            have hxk := hbox k (by dsimp [k, idx]; omega)
            rw [hsum]; have hnotlt : ¬ i.val < 4 := by omega
            simp only [b, hi0, hnotlt, ↓reduceIte]; split_ifs <;> linarith [hxk.1, hxk.2]
  have hdot : ∀ x : Fin 9 → ℝ, c ⬝ᵥ x = -2 * x 1 := fun x ↦ by
    have hs := sum_fin9_eq_single (k := (1 : Fin 9)) (f := fun j ↦ c j * x j)
      fun j hj1 ↦ by simp [c, hj1]
    rw [dotProduct, hs]; simp [c]
  have hrow0 : ∀ y ∈ A.halfspacePolyhedron b, y 0 + y 1 ≤ 1 := fun y hy ↦ by
    have hy0 := hy 0; change dotProduct (A 0) y ≤ b 0 at hy0
    rw [dotProduct, hrow0_sum y] at hy0; simpa [b] using hy0
  have hrow1 : ∀ y ∈ A.halfspacePolyhedron b, -y 0 + y 1 ≤ 0 := fun y hy ↦ by
    have hy1 := hy 1; change dotProduct (A 1) y ≤ b 1 at hy1
    rw [dotProduct, hrow1_sum y] at hy1; simpa [b] using hy1
  have hlower : ∀ y ∈ A.halfspacePolyhedron b, -1 ≤ c ⬝ᵥ y := fun y hy ↦ by
    rw [hdot y]; linarith [hrow0 y hy, hrow1 y hy]
  have hxHat_feas : xHat ∈ A.halfspacePolyhedron b :=
    hpoly xHat (by norm_num [xHat]) (by norm_num [xHat]) (by norm_num [xHat])
      (by norm_num [xHat]) (fun _ _ ↦ by norm_num [xHat])
  have hxHat_opt : IsLPOptimal A b c xHat := isLPOptimal_iff.mpr ⟨hxHat_feas, fun y hy ↦ by
    have hcx : c ⬝ᵥ xHat = -1 := by rw [hdot]; norm_num [xHat]
    linarith [hlower y hy]⟩
  have hfract : ∀ j : Fin 9, Int.fract (xHat j) ≠ 0 := fun j ↦ by
    have hx : xHat j = 1 / 2 := rfl
    rw [hx, ne_eq, Int.fract_eq_zero_iff]; rintro ⟨z, hz⟩
    have : 2 * z = 1 :=
      Int.cast_injective (by push_cast; linarith : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ))
    omega
  have hfloor : ∀ j : Fin 9, (⌊xHat j⌋ : ℝ) = 0 := fun j ↦ by
    have hx : xHat j = 1 / 2 := rfl; rw [hx]; exact_mod_cast Int.floor_eq_iff.mpr (by norm_num)
  have hceil : ∀ j : Fin 9, (⌈xHat j⌉ : ℝ) = 1 := fun j ↦ by
    have hx : xHat j = 1 / 2 := rfl; rw [hx]; exact_mod_cast Int.ceil_eq_iff.mpr (by norm_num)
  let xL0 : Fin 9 → ℝ := fun j ↦ if j = 0 ∨ j = 1 then 0 else 1 / 2
  let xR0 : Fin 9 → ℝ := fun j ↦ if j = 0 then 1 else if j = 1 then 0 else 1 / 2
  have hxL0_opt : IsSubproblemLPOptimal (leftBranchSet (A.halfspacePolyhedron b) xHat 0) c xL0 :=
    isSubproblemLPOptimal_iff.mpr ⟨mem_leftBranchSet_iff.mpr ⟨hpoly xL0 (by norm_num [xL0])
        (by norm_num [xL0]) (by norm_num [xL0]) (by norm_num [xL0])
        (fun j _ ↦ by dsimp [xL0]; split_ifs <;> norm_num), by simp [xL0, hfloor 0]⟩,
      fun y hy ↦ by
        rw [mem_leftBranchSet_iff] at hy
        have hy0 : y 0 ≤ 0 := by simpa [hfloor 0] using hy.2
        have hcx : c ⬝ᵥ xL0 = 0 := by rw [hdot]; simp [xL0]
        rw [hcx, hdot]; linarith [hrow1 y hy.1]⟩
  have hxR0_opt :
      IsSubproblemLPOptimal (rightBranchSet (A.halfspacePolyhedron b) xHat 0) c xR0 :=
    isSubproblemLPOptimal_iff.mpr ⟨mem_rightBranchSet_iff.mpr ⟨hpoly xR0 (by norm_num [xR0])
        (by norm_num [xR0]) (by norm_num [xR0]) (by norm_num [xR0])
        (fun j _ ↦ by dsimp [xR0]; split_ifs <;> norm_num), by simp [xR0, hceil 0]⟩,
      fun y hy ↦ by
        rw [mem_rightBranchSet_iff] at hy
        have hy0 : 1 ≤ y 0 := by simpa [hceil 0] using hy.2
        have hcx : c ⬝ᵥ xR0 = 0 := by rw [hdot]; simp [xR0]
        rw [hcx, hdot]; linarith [hrow0 y hy.1]⟩
  let xLk : Fin 9 → Fin 9 → ℝ := fun k j ↦ if j = k then 0 else 1 / 2
  let xRk : Fin 9 → Fin 9 → ℝ := fun k j ↦ if j = k then 1 else 1 / 2
  have hxk_opt : ∀ k : Fin 9, 2 ≤ k.val →
      IsSubproblemLPOptimal (leftBranchSet (A.halfspacePolyhedron b) xHat k) c (xLk k) ∧
      IsSubproblemLPOptimal (rightBranchSet (A.halfspacePolyhedron b) xHat k) c (xRk k) ∧
      downGain c xHat (xLk k) = 0 ∧ upGain c xHat (xRk k) = 0 := by
    intro k hk
    have hk0 : (0 : Fin 9) ≠ k := fun h ↦ by rw [← h] at hk; simp at hk
    have hk1 : (1 : Fin 9) ≠ k := fun h ↦ by rw [← h] at hk; simp at hk
    have hxL_feas : xLk k ∈ leftBranchSet (A.halfspacePolyhedron b) xHat k :=
      mem_leftBranchSet_iff.mpr ⟨hpoly (xLk k) (by simp [xLk, hk0, hk1]; norm_num)
        (by simp [xLk, hk0, hk1]) (by simp [xLk, hk0]) (by simp [xLk, hk1])
        (fun j _ ↦ by dsimp [xLk]; split_ifs <;> norm_num), by simp [xLk, hfloor k]⟩
    have hxR_feas : xRk k ∈ rightBranchSet (A.halfspacePolyhedron b) xHat k :=
      mem_rightBranchSet_iff.mpr ⟨hpoly (xRk k) (by simp [xRk, hk0, hk1]; norm_num)
        (by simp [xRk, hk0, hk1]) (by simp [xRk, hk0]) (by simp [xRk, hk1])
        (fun j _ ↦ by dsimp [xRk]; split_ifs <;> norm_num), by simp [xRk, hceil k]⟩
    have hcxL : c ⬝ᵥ xLk k = -1 := by rw [hdot]; simp [xLk, hk1]
    have hcxR : c ⬝ᵥ xRk k = -1 := by rw [hdot]; simp [xRk, hk1]
    have hcxH : c ⬝ᵥ xHat = -1 := by rw [hdot]; norm_num [xHat]
    refine ⟨isSubproblemLPOptimal_iff.mpr
        ⟨hxL_feas, fun y hy ↦ by linarith [hlower y (mem_leftBranchSet_iff.mp hy).1]⟩,
      isSubproblemLPOptimal_iff.mpr
        ⟨hxR_feas, fun y hy ↦ by linarith [hlower y (mem_rightBranchSet_iff.mp hy).1]⟩,
      by rw [downGain_apply, hcxL, hcxH]; ring, by rw [upGain_apply, hcxR, hcxH]; ring⟩
  let cand0 : BranchingCandidate (Fin 9) := BranchingCandidate.ofMIP 0 c xHat xL0 xR0 2 0
  let mkZeroCand : Fin 9 → BranchingCandidate (Fin 9) := fun k ↦
    BranchingCandidate.ofMIP k c xHat (xLk k) (xRk k) 1 0
  let midCands : List (BranchingCandidate (Fin 9)) := [2, 3, 4, 5, 6].map mkZeroCand
  let cand7 : BranchingCandidate (Fin 9) := mkZeroCand 7
  let cand8 : BranchingCandidate (Fin 9) := mkZeroCand 8
  let zeroCands : List (BranchingCandidate (Fin 9)) := [2, 3, 4, 5, 6, 7, 8].map mkZeroCand
  let cands : List (BranchingCandidate (Fin 9)) := cand0 :: zeroCands
  have hzero_ge : ∀ k ∈ ([2, 3, 4, 5, 6, 7, 8] : List (Fin 9)), 2 ≤ k.val := by decide
  have hmid_ge : ∀ k ∈ ([2, 3, 4, 5, 6] : List (Fin 9)), 2 ≤ k.val := by decide
  have hcand_spec : ∀ cand ∈ cands, (0 ≤ cand.downGain ∧ 0 ≤ cand.upGain) ∧ ∃ xL xR : Fin 9 → ℝ,
      IsSubproblemLPOptimal (leftBranchSet (A.halfspacePolyhedron b) xHat cand.var) c xL ∧
      IsSubproblemLPOptimal (rightBranchSet (A.halfspacePolyhedron b) xHat cand.var) c xR ∧
      cand.downGain = downGain c xHat xL ∧ cand.upGain = upGain c xHat xR := by
    intro cand hcand
    rcases List.mem_cons.mp hcand with rfl | hz
    · exact ⟨BranchingCandidate.ofMIP_gains_nonneg hxHat_opt
          (isSubproblemLPOptimal_iff.mp hxL0_opt).1 (isSubproblemLPOptimal_iff.mp hxR0_opt).1 2 0,
        xL0, xR0, by simpa [cand0] using hxL0_opt, by simpa [cand0] using hxR0_opt,
        by simp [cand0], by simp [cand0]⟩
    · simp only [zeroCands, List.mem_map] at hz
      obtain ⟨k, hk, rfl⟩ := hz
      have hkopt := hxk_opt k (hzero_ge k hk)
      exact ⟨BranchingCandidate.ofMIP_gains_nonneg hxHat_opt
          (isSubproblemLPOptimal_iff.mp hkopt.1).1 (isSubproblemLPOptimal_iff.mp hkopt.2.1).1 1 0,
        xLk k, xRk k, by simpa [mkZeroCand] using hkopt.1, by simpa [mkZeroCand] using hkopt.2.1,
        by simp [mkZeroCand], by simp [mkZeroCand]⟩
  refine ⟨A, b, c, xHat, cands, hxHat_opt,
    fun h ↦ hfract 0 (mem_mixedIntPoints_iff_forall_fract_eq_zero.mp h 0 (Set.mem_univ 0)),
    fun cand _ ↦ mem_branchingCandidates_iff.mpr ⟨Set.mem_univ cand.var, hfract cand.var⟩,
    fun cand h ↦ (hcand_spec cand h).1, fun cand h ↦ (hcand_spec cand h).2, ?_⟩
  dsimp only
  rw [runProbLookaheadSB_def, List.take_of_length_le (by simp [cands, zeroCands])]
  have hLmax : maxLookahead scipDefaultLookahead 0 9 = 9 := by
    rw [maxLookahead_zero_uninit, scipDefaultLookahead_def]
  have hγMax : maxSBLPIters 1 scipDefaultSBLPIterBudget = 1000001 := by
    rw [maxSBLPIters_apply, scipDefaultSBLPIterBudget_def]
  have hc0_gains : cand0.downGain = 1 ∧ cand0.upGain = 1 :=
    ⟨by simp [cand0, downGain_apply, hdot, xL0, xHat],
     by simp [cand0, upGain_apply, hdot, xR0, xHat]⟩
  have hg0 : shiftedDualGain (1 / 100) cand0.downGain cand0.upGain = 1 := by
    rw [hc0_gains.1, hc0_gains.2, shiftedDualGain_self (by norm_num)]
  have hmid_zero : ∀ u ∈ midCands, u.downGain = 0 ∧ u.upGain = 0 ∧ u.auxScore = 0 := by
    intro u hu
    simp only [midCands, List.mem_map] at hu
    obtain ⟨k, hk, rfl⟩ := hu
    have hkopt := hxk_opt k (hmid_ge k hk)
    exact ⟨by rw [BranchingCandidate.ofMIP_downGain]; exact hkopt.2.2.1,
      by rw [BranchingCandidate.ofMIP_upGain]; exact hkopt.2.2.2, by simp [mkZeroCand]⟩
  let stepFn := strongBranchingStep (V := Fin 9) (maxLookahead scipDefaultLookahead 0 9)
    (maxSBLPIters 1 scipDefaultSBLPIterBudget) plsbDefaultLookaheadFraction 1 (1 / 100) 1 2
    fitMixedParetoFromGains
  have hpre := foldl_pos_then_zeros (maxLookahead scipDefaultLookahead 0 9)
    (maxSBLPIters 1 scipDefaultSBLPIterBudget) plsbDefaultLookaheadFraction 1 (1 / 100)
    (by norm_num) 1 2 fitMixedParetoFromGains 0 (fun _ ↦ (0, 0)) (fun _ ↦ 0) cand0 midCands
    hmid_zero (by rw [hg0]; exact zero_lt_one) (by rw [hg0, branchScore_apply]; simp [cand0])
    (by rw [hLmax]; norm_num) (by rw [hLmax, plsbDefaultLookaheadFraction_def]; norm_num)
    (by rw [hLmax, plsbDefaultLookaheadFraction_def]; norm_num [midCands])
    (by rw [hLmax]; norm_num [midCands]) (by rw [hγMax]; simp [cand0, midCands, mkZeroCand])
  let acc6 := (cand0 :: midCands).foldl stepFn (strongBranchingInit 0 (fun _ ↦ (0, 0)) (fun _ ↦ 0))
  have hacc6_len : midCands.length = 5 := by simp [midCands]
  have hacc6_bv : acc6.bestVar = some 0 := by
    rw [← BranchingCandidate.ofMIP_var 0 c xHat xL0 xR0 2 0]; exact hpre.2.1
  have hacc6_bs : acc6.bestScore = 1 := by rw [hpre.2.2.1, hg0, branchScore_apply]; simp [cand0]
  have hacc6_bg : acc6.bestGain = 1 := hpre.2.2.2.1.trans hg0
  have hacc6_no : acc6.noImprove = 5 := hpre.2.2.2.2.1.trans hacc6_len
  have hacc6_gains : acc6.gains = 1 :: List.replicate 5 0 := by
    rw [hpre.2.2.2.2.2.2.1, hg0, hacc6_len]
  have hacc6_lp : acc6.lpItersTotal = 7 := by
    rw [hpre.2.2.2.2.2.2.2.2]; simp [cand0, midCands, mkZeroCand]
  have hc7_gains : cand7.downGain = 0 ∧ cand7.upGain = 0 := by
    have hkopt := hxk_opt 7 (by norm_num)
    exact ⟨by rw [BranchingCandidate.ofMIP_downGain]; exact hkopt.2.2.1,
      by rw [BranchingCandidate.ofMIP_upGain]; exact hkopt.2.2.2⟩
  have hg7 : shiftedDualGain (1 / 100) cand7.downGain cand7.upGain = 0 := by
    rw [hc7_gains.1, hc7_gains.2, shiftedDualGain_self (by norm_num)]
  have hc7_noimp : ¬ (acc6.bestVar.isNone ∨
      acc6.bestScore < branchScore 1 (shiftedDualGain (1 / 100) cand7.downGain cand7.upGain)
        cand7.auxScore) := by
    rw [hacc6_bv, hacc6_bs, hg7, branchScore_apply]; simp [cand7, mkZeroCand]
  have hd_eq : svbDepthNat 2 acc6.bestGain = 2 := by rw [hacc6_bg, svbDepthNat_def]; norm_num
  let p6 : unitInterval := ⟨zeroMassMLE 6 1, zeroMassMLE_nonneg 6 1, zeroMassMLE_le_one 6 1⟩
  have hfit7 : fitMixedParetoFromGains
      (acc6.gains ++ [shiftedDualGain (1 / 100) cand7.downGain cand7.upGain]) =
      mixedParetoLaw 1 1 p6 := by
    rw [hacc6_gains, hg7, List.cons_append, ← List.replicate_succ']
    exact fitMixedParetoFromGains_singleton_zeros zero_lt_one 6
  have hstop7 : ProbLookaheadStops (fitMixedParetoFromGains
        (acc6.gains ++ [shiftedDualGain (1 / 100) cand7.downGain cand7.upGain]))
      2 (svbDepthNat 2 acc6.bestGain) (acc6.iters + 1) := by
    rw [hfit7, hd_eq]
    have _ := isProbabilityMeasure_mixedParetoLaw zero_lt_one zero_lt_one p6
    have _ := isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
    rw [probLookaheadStops_iff_expected_saving_le_two _ (by norm_num) (by omega)]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton,
      depthProbLaw_mixedParetoLaw_one zero_lt_one zero_lt_one p6 (by norm_num) (by omega),
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one 2]
    have hp6_val : (p6 : ℝ) = 6 / 7 := by simp [p6, zeroMassMLE_def]
    rw [hp6_val, ite_eq_right (by norm_num : ¬ (2 : ℝ) < 1)]; norm_num
  have hstep7_early := strongBranchingStep_probLookahead_early_stop
    (Lmax := maxLookahead scipDefaultLookahead 0 9)
    (γMax := maxSBLPIters 1 scipDefaultSBLPIterBudget) (φ := plsbDefaultLookaheadFraction) 1
    (1 / 100) 1 2 fitMixedParetoFromGains acc6 cand7
    hpre.1 hc7_noimp (by rw [hγMax, hacc6_lp]; simp [cand7, mkZeroCand])
    (by rw [hLmax, hacc6_no, plsbDefaultLookaheadFraction_def]; norm_num)
    (by rw [hLmax, hacc6_no]; norm_num)
    (by rw [hg7, ite_eq_right (lt_irrefl (0 : ℝ)), hpre.2.2.2.2.2.2.2.1])
    (by rw [hacc6_bg]; exact zero_lt_one) hstop7
  have hstep7_notimp := strongBranchingStep_of_not_improved
    (maxLookahead scipDefaultLookahead 0 9) (maxSBLPIters 1 scipDefaultSBLPIterBudget)
    plsbDefaultLookaheadFraction 1 (1 / 100) 1 2 fitMixedParetoFromGains hpre.1 cand7 hc7_noimp
  let acc7 := stepFn acc6 cand7
  have hacc7_isSome : acc7.bestVar = some 0 := hstep7_notimp.1.trans hacc6_bv
  have hacc7_stop_isSome : acc7.stopReason.isSome := by
    dsimp [acc7, stepFn]; rw [hstep7_early.1]; rfl
  have hacc7_iters : acc7.iters = 7 := by
    dsimp only [acc7, stepFn]
    rw [strongBranchingStep_iters_of_none _ _ _ _ _ _ _ _ hpre.1, hpre.2.2.2.2.2.1, hacc6_len]
  have hfold_eq : cands.foldl stepFn (strongBranchingInit 0 (fun _ ↦ (0, 0)) (fun _ ↦ 0)) =
      acc7 := by
    have hlist : cands = (cand0 :: midCands) ++ [cand7, cand8] := rfl
    rw [hlist, List.foldl_append]
    exact strongBranchingStep_of_isSome _ _ _ _ _ _ _ _ hacc7_stop_isSome cand8
  change (cands.foldl stepFn (strongBranchingInit 0 (fun _ ↦ (0, 0)) (fun _ ↦ 0))).stopReason =
    _ ∧ _
  rw [hfold_eq]; refine ⟨hstep7_early.1, hacc7_iters, ?_, ?_, hacc7_isSome⟩
  · rw [hacc7_iters]; simp [cands, zeroCands]
  · rw [scipDefaultLookahead_def]; dsimp only [acc7, stepFn]; rw [← hLmax]; exact hstep7_early.2

/-- **Continuation witness under `mixedParetoLaw`**: with SCIP/PL-SB defaults (`L = 9`, `φ = 3/5`,
`K = 10^6`) and a heavy-tailed `mixedParetoLaw 1 1 (1 / 2)` gain distribution (`G = 4`, `d* = 4`),
`runProbLookaheadSB` reaches iteration `7` with `1 ≤ nonzeroCount`, `0 < bestGain`, and
`φ * L^max ≤ noImprove < L^max`, while still keeping `stopReason = none` because
`ProbLookaheadStops` is false. -/
theorem exists_plsb_continues_under_mixedParetoLaw :
    ∃ (p₀ : unitInterval) (cands : List (BranchingCandidate (Fin 7))),
      0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1 ∧
      let out := runProbLookaheadSB cands 7 scipDefaultLookahead 0 7 1
        scipDefaultSBLPIterBudget plsbDefaultLookaheadFraction 1 (1 / 100) 1 4
        (fun _ ↦ mixedParetoLaw 1 1 p₀) (fun _ ↦ (0, 0)) (fun _ ↦ 0)
      out.stopReason = none ∧
        out.iters = 7 ∧ 1 ≤ out.nonzeroCount ∧ 0 < out.bestGain ∧
        plsbDefaultLookaheadFraction * scipDefaultLookahead ≤ (out.noImprove : ℝ) ∧
        (out.noImprove : ℝ) < scipDefaultLookahead := by
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let cand0 : BranchingCandidate (Fin 7) := ⟨0, 1, 1, 2, 0⟩
  let mkZero : Fin 7 → BranchingCandidate (Fin 7) := fun k ↦ ⟨k, 0, 0, 1, 0⟩
  let midCands : List (BranchingCandidate (Fin 7)) := [1, 2, 3, 4, 5].map mkZero
  let cand6 : BranchingCandidate (Fin 7) := mkZero 6
  let cands : List (BranchingCandidate (Fin 7)) := cand0 :: midCands ++ [cand6]
  refine ⟨p₀, cands, by norm_num [p₀], by norm_num [p₀], ?_⟩
  dsimp only
  rw [runProbLookaheadSB_def, List.take_of_length_le (by simp [cands, midCands])]
  have hLmax : maxLookahead scipDefaultLookahead 0 7 = 9 := by
    rw [maxLookahead_zero_uninit, scipDefaultLookahead_def]
  have hγMax : maxSBLPIters 1 scipDefaultSBLPIterBudget = 1000001 := by
    rw [maxSBLPIters_apply, scipDefaultSBLPIterBudget_def]
  have hg0 : shiftedDualGain (1 / 100) cand0.downGain cand0.upGain = 1 :=
    shiftedDualGain_self (by norm_num)
  let fit : List ℝ → Measure ℝ := fun _ ↦ mixedParetoLaw 1 1 p₀
  let stepFn := strongBranchingStep (V := Fin 7) (maxLookahead scipDefaultLookahead 0 7)
    (maxSBLPIters 1 scipDefaultSBLPIterBudget) plsbDefaultLookaheadFraction 1 (1 / 100) 1 4 fit
  have hmid_zero : ∀ u ∈ midCands, u.downGain = 0 ∧ u.upGain = 0 ∧ u.auxScore = 0 := by
    intro u hu; simp only [midCands, List.mem_map] at hu; obtain ⟨_, _, rfl⟩ := hu
    exact ⟨rfl, rfl, rfl⟩
  have hpre := foldl_pos_then_zeros (maxLookahead scipDefaultLookahead 0 7)
    (maxSBLPIters 1 scipDefaultSBLPIterBudget) plsbDefaultLookaheadFraction 1 (1 / 100)
    (by norm_num) 1 4 fit 0 (fun _ ↦ (0, 0)) (fun _ ↦ 0) cand0 midCands hmid_zero
    (by rw [hg0]; exact zero_lt_one) (by rw [hg0, branchScore_apply]; simp [cand0])
    (by rw [hLmax]; norm_num) (by rw [hLmax, plsbDefaultLookaheadFraction_def]; norm_num)
    (by rw [hLmax, plsbDefaultLookaheadFraction_def]; norm_num [midCands])
    (by rw [hLmax]; norm_num [midCands]) (by rw [hγMax]; simp [cand0, midCands, mkZero])
  let acc6 := (cand0 :: midCands).foldl stepFn (strongBranchingInit 0 (fun _ ↦ (0, 0)) (fun _ ↦ 0))
  have hacc6_len : midCands.length = 5 := by simp [midCands]
  have hacc6_bv : acc6.bestVar = some 0 := hpre.2.1
  have hacc6_bs : acc6.bestScore = 1 := by rw [hpre.2.2.1, hg0, branchScore_apply]; simp [cand0]
  have hacc6_bg : acc6.bestGain = 1 := hpre.2.2.2.1.trans hg0
  have hacc6_no : acc6.noImprove = 5 := hpre.2.2.2.2.1.trans hacc6_len
  have hacc6_lp : acc6.lpItersTotal = 7 := by
    rw [hpre.2.2.2.2.2.2.2.2]; simp [cand0, midCands, mkZero]
  have hg6 : shiftedDualGain (1 / 100) cand6.downGain cand6.upGain = 0 :=
    shiftedDualGain_self (by norm_num)
  have hc6_noimp : ¬ (acc6.bestVar.isNone ∨
      acc6.bestScore < branchScore 1 (shiftedDualGain (1 / 100) cand6.downGain cand6.upGain)
        cand6.auxScore) := by
    rw [hacc6_bv, hacc6_bs, hg6, branchScore_apply]; dsimp [cand6, mkZero]; norm_num
  have hnot_stop : ¬ ProbLookaheadStops (mixedParetoLaw 1 1 p₀) 4 (svbDepthNat 4 acc6.bestGain)
      (acc6.iters + 1) := by
    have hd4 : svbDepthNat 4 acc6.bestGain = 4 := by rw [hacc6_bg, svbDepthNat_def]; norm_num
    rw [hd4]
    have _ := isProbabilityMeasure_mixedParetoLaw zero_lt_one zero_lt_one p₀
    have _ := isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
    have hp1 : depthProbLaw (mixedParetoLaw 1 1 p₀) 4 4 1 = 1 / 8 := by
      rw [depthProbLaw_mixedParetoLaw_one zero_lt_one zero_lt_one p₀ (by norm_num) (by omega),
        TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one 4]
      have hp₀v : (p₀ : ℝ) = 1 / 2 := rfl
      rw [hp₀v, ite_eq_right (by norm_num : ¬ (4 : ℝ) < 1)]; norm_num
    have hsingle := Finset.single_le_sum
      (f := fun d ↦ ((2 ^ (4 + 1) - 2 ^ (d + 1) : ℕ) : ℝ) *
        depthProbLaw (mixedParetoLaw 1 1 p₀) 4 4 d)
      (fun d _ ↦ mul_nonneg (Nat.cast_nonneg _) (depthProbLaw_nonneg _ _ _ _))
      (by simp : (1 : ℕ) ∈ Finset.Ico 1 4)
    have heval : ((2 ^ (4 + 1) - 2 ^ (1 + 1) : ℕ) : ℝ) *
        depthProbLaw (mixedParetoLaw 1 1 p₀) 4 4 1 = 7 / 2 := by rw [hp1]; norm_num
    rw [probLookaheadStops_iff_expected_saving_le_two _ (by norm_num) (by omega)]
    intro hle; linarith [heval.symm.le.trans (hsingle.trans hle)]
  have hstep6_cont : (stepFn acc6 cand6).stopReason = none := by
    refine strongBranchingStep_continues _ _ _ _ _ _ _ _ acc6 cand6 hpre.1 ?_ ?_ ?_
    · rw [ite_eq_right hc6_noimp, hLmax, hacc6_no]; norm_num
    · rw [hγMax, hacc6_lp]; dsimp [cand6, mkZero]; norm_num
    · rw [ite_eq_right hc6_noimp, ite_eq_right hc6_noimp]; dsimp only [fit]
      intro hconj; exact hnot_stop hconj.2.2.2
  have hstep6_noimp := strongBranchingStep_of_not_improved
    (maxLookahead scipDefaultLookahead 0 7) (maxSBLPIters 1 scipDefaultSBLPIterBudget)
    plsbDefaultLookaheadFraction 1 (1 / 100) 1 4 fit hpre.1 cand6 hc6_noimp
  have hfold_eq : cands.foldl stepFn (strongBranchingInit 0 (fun _ ↦ (0, 0)) (fun _ ↦ 0)) =
      stepFn acc6 cand6 := by
    have hlist : cands = (cand0 :: midCands) ++ [cand6] := rfl
    rw [hlist, List.foldl_append]; rfl
  change (cands.foldl stepFn (strongBranchingInit 0 (fun _ ↦ (0, 0)) (fun _ ↦ 0))).stopReason =
    _ ∧ _
  rw [hfold_eq]
  refine ⟨hstep6_cont, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [stepFn]
    rw [strongBranchingStep_iters_of_none _ _ _ _ _ _ _ _ hpre.1, hpre.2.2.2.2.2.1, hacc6_len]
  · dsimp only [stepFn]
    rw [strongBranchingStep_nonzeroCount_of_none _ _ _ _ _ _ _ _ hpre.1,
      hpre.2.2.2.2.2.2.2.1]
    split_ifs <;> omega
  · rw [hstep6_noimp.2.2.1, hacc6_bg]; exact zero_lt_one
  · rw [hstep6_noimp.2.2.2, hacc6_no, plsbDefaultLookaheadFraction_def, scipDefaultLookahead_def]
    norm_num
  · rw [hstep6_noimp.2.2.2, hacc6_no, scipDefaultLookahead_def]; norm_num

/-- **Adaptive PVB restart separation over zero-inflated dual gains**: on
`P = (Measure.dirac 0).atomMixture 1 (1 / 2)` with nonnegative dual gains `L, R : Fin 2 → ℝ → ℝ`,
an adaptive restart strategy `PVBStrategy.sbStep` achieves both `IsAESolvablePVB L R P 1 5` and
`IsExpectedSolvablePVB L R P 1 5`, whereas every static single-variable branching tree fails to
close gap `1` almost everywhere. -/
theorem exists_adaptive_isExpectedSolvablePVB_nonneg :
    ∃ (L R : Fin 2 → ℝ → ℝ) (P : Measure ℝ),
      IsProbabilityMeasure P ∧
      (∀ j ω, 0 ≤ L j ω ∧ 0 ≤ R j ω) ∧
      IsAESolvablePVB L R P 1 5 ∧
      IsExpectedSolvablePVB L R P 1 5 ∧
      (∀ j : Fin 2, ∀ T : BranchingTree (Fin 2), T.IsSVBTree j →
        ¬ ∀ᵐ ω ∂P, T.ClosesGap (fun i ↦ L i ω) (fun i ↦ R i ω) 1) := by
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure ℝ := (Measure.dirac 0).atomMixture 1 p₀
  have hP : IsProbabilityMeasure P := inferInstance
  let L : Fin 2 → ℝ → ℝ := fun j ω ↦
    if j = 0 then (if ω = 1 then 1 else 0) else (if ω = 1 then 0 else 1)
  let R : Fin 2 → ℝ → ℝ := L
  have hnonneg : ∀ j ω, 0 ≤ L j ω ∧ 0 ≤ R j ω := fun j ω ↦ by
    refine ⟨?_, ?_⟩ <;> (dsimp [L, R]; split_ifs <;> norm_num)
  let π : PVBStrategy (Fin 2) :=
    PVBStrategy.sbStep 0 fun (l0, _) ↦
      if 1 ≤ l0 then PVBStrategy.ofTree (.branch 0 .leaf .leaf)
      else PVBStrategy.ofTree (.branch 1 .leaf .leaf)
  have hrun : ∀ ω : ℝ,
      (π.finalTree (fun j ↦ L j ω) (fun j ↦ R j ω)).ClosesGap (fun j ↦ L j ω) (fun j ↦ R j ω) 1 ∧
      π.nodesUsed (fun j ↦ L j ω) (fun j ↦ R j ω) = 5 := fun ω ↦ by
    dsimp [π]
    rw [PVBStrategy.finalTree_def, PVBStrategy.nodesUsed_def, PVBStrategy.run_def,
      PVBStrategy.runFrom_sbStep]
    by_cases hω : ω = 1
    · have h0 : L 0 ω = 1 := by simp [L, hω]
      rw [h0, ite_eq_left le_rfl, PVBStrategy.runFrom_ofTree]
      refine ⟨?_, by simp⟩; simp [R, h0]
    · have h0 : L 0 ω = 0 := by simp [L, hω]
      have h1 : L 1 ω = 1 := by simp [L, hω]
      rw [h0, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0), PVBStrategy.runFrom_ofTree]
      refine ⟨?_, by simp⟩; simp [R, h1]
  have hfun : (fun ω ↦ (π.nodesUsed (fun j ↦ L j ω) (fun j ↦ R j ω) : ℝ)) = fun _ ↦ 5 := by
    ext ω; rw [(hrun ω).2]; norm_num
  have hAE : IsAESolvablePVB L R P 1 5 :=
    isAESolvablePVB_iff.mpr ⟨π, ae_of_all P fun ω ↦
      PVBStrategy.closesWithin_iff.mpr ⟨(hrun ω).1, (hrun ω).2.le⟩⟩
  have hExp : IsExpectedSolvablePVB L R P 1 5 := by
    refine isExpectedSolvablePVB_iff.mpr ⟨π, ae_of_all P fun ω ↦ (hrun ω).1, ?_, ?_⟩
    · rw [hfun]; exact integrable_const 5
    · rw [hfun, integral_const, probReal_univ, smul_eq_mul, one_mul]; norm_num
  have hP0 : P {0} ≠ 0 := by
    rw [Measure.atomMixture_singleton_of_ne (Measure.dirac 0) (by norm_num : (1 : ℝ) ≠ 0) p₀]
    simp [p₀]; norm_num
  have hP1 : P {1} ≠ 0 := by
    rw [Measure.atomMixture_singleton (Measure.dirac 0) 1 p₀]; simp [p₀]
  have hStatic : ∀ j : Fin 2, ∀ T : BranchingTree (Fin 2), T.IsSVBTree j →
      ¬ ∀ᵐ ω ∂P, T.ClosesGap (fun i ↦ L i ω) (fun i ↦ R i ω) 1 := by
    intro j T hT hAEclose
    have hfail_pt : ∀ (ω₀ : ℝ), P {ω₀} ≠ 0 → L j ω₀ = 0 → R j ω₀ = 0 → False := by
      intro ω₀ hPω hL0 hR0
      have hnot_sub : ¬ ({ω₀} ⊆ {ω : ℝ | ¬ T.ClosesGap (fun i ↦ L i ω) (fun i ↦ R i ω) 1}) :=
        fun hsub ↦ hPω (measure_mono_null hsub (ae_iff.mp hAEclose))
      simp only [Set.singleton_subset_iff, Set.mem_ofPred_eq, not_not] at hnot_sub
      obtain ⟨p, hp⟩ := exists_isLeaf T
      have hle : T.nodeGap (fun i ↦ L i ω₀) (fun i ↦ R i ω₀) p ≤ (p.length : ℝ) * 0 :=
        nodeGap_le_length_mul_of_forall_branchVars
          (fun i hi ↦ by obtain rfl : i = j := isSVBTree_iff.mp hT hi; exact hL0.le)
          (fun i hi ↦ by obtain rfl : i = j := isSVBTree_iff.mp hT hi; exact hR0.le) hp.isNode
      linarith [closesGap_iff.mp hnot_sub p hp]
    fin_cases j
    · exact hfail_pt 0 hP0 (by simp [L]) (by simp [R, L])
    · exact hfail_pt 1 hP1 (by simp [L]) (by simp [R, L])
  exact ⟨L, R, P, hP, hnonneg, hAE, hExp, hStatic⟩

end EndToEndWitnesses

end Papers.arxiv_2312_07041
