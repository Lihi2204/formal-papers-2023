module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Puguang An, Peng Yang, Xianbin Cao, Kun Guo,
Yue Gao, and Tony Q. S. Quek, "Energy-Efficient URLLC Service Provision via a Near-Space
Information Network", arXiv:2304.04163 (v1), https://arxiv.org/abs/2304.04163. Original paper
copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_04163.BsLayerOptimization
public import Papers.arxiv_2304_04163.OffGridAscent
public import Papers.arxiv_2304_04163.PhaseAlignment
public import Papers.arxiv_2304_04163.ResourceOptimization
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Joint PTPB Optimization Algorithm and Complexity (Section IV.C & Appendix F)

This module formalizes Section IV.C and Appendix F of *Energy-Efficient URLLC Service Provision via
a Near-Space Information Network* (`arXiv:2304.04163v1`), composing the preceding subproblem
solvers inside `namespace Papers.arxiv_2304_04163`:

1. **Joint PTPB optimization algorithm** (Section IV.C, Algorithm 3, lines
   1077–1119): sequential execution `ptpbRun` of R-OAMP channel estimation (`roampOuterLoop`,
   `roampEstimatedChannel`), MRT beamforming (`mrtPrecoder`), sparse-iterate multipath extraction
   (`roampActiveSupport`, `roampActiveGains`, `roampActiveAngles`, proved equal to
   `offGridChannelVec` by `hapUavChannel_roampActiveGains_angles`) fed directly into RIS LP phase
   alignment (`roampRisLpOptimalAngle`, `risLpOptimalAngle`, `feasibleAlignedPhaseShift`),
   `iMax ≥ 2` BS-layer alternating steps (`bsAlternatingStep` with stationarity
   `bsAlternatingStep_iterate_eq_two` and default cap `ptpbDefaultMaxI = 10`), and `cMax` outer
   UAV-layer iterations (`ptpbUavLoop`, default cap `ptpbDefaultMaxC = 100`) combining
   `uavDinkelbachRun` Dinkelbach power updates (default tolerance `uavDinkelbachDefaultTol` and cap
   `uavDinkelbachDefaultMaxIter = 50`) with parallel exhaustive UAV blocklength search
   (`bsLayerArgmax` over `uavFeasibleBlocklengths`), together with monotonicity
   `monotone_ptpbUavLoop`, joint optimality `ptpb_bsFeasible_and_uavBlocklengthOptimal`, and
   Section V.A benchmark witness `exists_ptpb_benchmark_optimal`.
2. **Worst-case PTPB computational complexity** (Section IV.C & Appendix F, line 1121 & lines
   1659–1672): per-module and total arithmetic complexity formulas `rOampComplexity`,
   `risLpComplexity`, `bsLayerComplexity`, `uavLayerComplexity`, and `ptpbTotalComplexity`.

## Source correspondence

* Section IV.C, Algorithm 3 (lines 1084–1119):
  `Papers.arxiv_2304_04163.risLpOptimalAngle`,
  `Papers.arxiv_2304_04163.risLpOptimalAngle_spec`,
  `Papers.arxiv_2304_04163.roampActiveSupport`,
  `Papers.arxiv_2304_04163.roampActivePathCount`,
  `Papers.arxiv_2304_04163.roampActiveGains`,
  `Papers.arxiv_2304_04163.roampActiveAngles`,
  `Papers.arxiv_2304_04163.hapUavChannel_roampActiveGains_angles`,
  `Papers.arxiv_2304_04163.roampRisLpOptimalAngle`,
  `Papers.arxiv_2304_04163.roampRisLpOptimalAngle_spec`,
  `Papers.arxiv_2304_04163.ptpbDefaultMaxC`,
  `Papers.arxiv_2304_04163.ptpbDefaultMaxI`,
  `Papers.arxiv_2304_04163.bsAlternatingStep_iterate_eq_two`,
  `Papers.arxiv_2304_04163.ptpbUavStep`,
  `Papers.arxiv_2304_04163.ptpbUavStep_def`,
  `Papers.arxiv_2304_04163.ptpbUavLoop`,
  `Papers.arxiv_2304_04163.ptpbUavLoop_zero`,
  `Papers.arxiv_2304_04163.ptpbUavLoop_succ`,
  `Papers.arxiv_2304_04163.monotone_ptpbUavLoop`,
  `Papers.arxiv_2304_04163.ptpbRun`,
  `Papers.arxiv_2304_04163.ptpbRun_def`,
  `Papers.arxiv_2304_04163.ptpb_bsFeasible_and_uavBlocklengthOptimal`,
  `Papers.arxiv_2304_04163.exists_ptpb_benchmark_optimal`.
* Section IV.C (line 1121) and Appendix F (lines 1659–1672):
  `Papers.arxiv_2304_04163.rOampComplexity`,
  `Papers.arxiv_2304_04163.risLpComplexity`,
  `Papers.arxiv_2304_04163.bsLayerComplexity`,
  `Papers.arxiv_2304_04163.uavLayerComplexity`,
  `Papers.arxiv_2304_04163.ptpbTotalComplexity`. (Note: Section IV.C line 1121 swaps the
  subscript pairs $(B^{\max} - B^{\min})$ and $(B_u^{\max} - B_u^{\min})$ relative to Appendix F
  lines 1669–1670; we follow Appendix F's consistent layer assignment.)

## Formalization Notes

* In Algorithm 3 line 9 (line 1096), the BS blocklength search instructs "Given
  $P_b(b_u^{(i)})^{(i+1)}$, and any non-zero $P_U$ and $\{b_k\}$", printing the UAV maximum power
  budget $P_U$ instead of the UAV transmit power decision variable $P_u$.
-/

public section

namespace Papers.arxiv_2304_04163

/-! ### Section IV.C: Joint PTPB Optimization Algorithm (Algorithm 3) -/

/-- Optimal RIS alignment reference angle $\omega_{l_0}^\star$ minimizing the LP objective
`risLpObjective` in Eq. (29), obtained via `exists_isMinOn_risLpObjective`. -/
@[nolint defsWithUnderscore]
noncomputable def risLpOptimalAngle {L : ℕ} (hL : 0 < L) (β : Fin L → ℂ) (ω : Fin L → ℝ) : ℝ :=
  (exists_isMinOn_risLpObjective hL β ω).choose

/-- Optimality and feasibility specification of `risLpOptimalAngle`. -/
theorem risLpOptimalAngle_spec {L : ℕ} (hL : 0 < L) (β : Fin L → ℂ) (ω : Fin L → ℝ) :
    IsRisLpFeasible ω (risLpOptimalAngle hL β ω) (fun l ↦ |ω l - risLpOptimalAngle hL β ω|) ∧
      ∀ (ωl0 : ℝ) (ζ : Fin L → ℝ), IsRisLpFeasible ω ωl0 ζ →
        risLpObjective β ω (fun l ↦ |ω l - risLpOptimalAngle hL β ω|) ≤ risLpObjective β ω ζ :=
  (exists_isMinOn_risLpObjective hL β ω).choose_spec

/-- Active angular support $\{n : \hat{x}_n \neq 0\}$ of the R-OAMP sparse iterate `xHat`. -/
@[nolint defsWithUnderscore]
noncomputable def roampActiveSupport {N : ℕ} (xHat : Fin N → ℂ) : Finset (Fin N) :=
  @Finset.filter (Fin N) (fun n ↦ xHat n ≠ 0) (Classical.decPred _) Finset.univ

/-- Number of active estimated multipath components $|\mathrm{supp}(\hat{\bm{x}})|$. -/
@[nolint defsWithUnderscore]
noncomputable def roampActivePathCount {N : ℕ} (xHat : Fin N → ℂ) : ℕ :=
  (roampActiveSupport xHat).card

/-- Extracted multipath complex gains $\beta_l = \hat{x}_{n_l}$ on `roampActiveSupport xHat`
(Algorithm 3 lines 3–4). -/
@[nolint defsWithUnderscore]
noncomputable def roampActiveGains {N : ℕ} (xHat : Fin N → ℂ) :
    Fin (roampActivePathCount xHat) → ℂ :=
  fun l ↦ xHat (((roampActiveSupport xHat).orderIsoOfFin rfl l).1)

/-- Extracted off-grid angles $\omega_l = \widehat{\omega}_{n_l} + \Delta\phi_{n_l}$ on
`roampActiveSupport xHat` (Algorithm 3 lines 3–4). -/
@[nolint defsWithUnderscore]
noncomputable def roampActiveAngles {N : ℕ} (ωGrid Δφ : Fin N → ℝ) (xHat : Fin N → ℂ) :
    Fin (roampActivePathCount xHat) → ℝ :=
  fun l ↦
    let idx := ((roampActiveSupport xHat).orderIsoOfFin rfl l).1
    ωGrid idx + Δφ idx

/-- The multipath channel reconstructed from
`(roampActiveGains xHat, roampActiveAngles ωGrid Δφ xHat)` equals
`offGridChannelVec dBarRis ωGrid Δφ xHat`. -/
theorem hapUavChannel_roampActiveGains_angles {N : ℕ} (dBarRis : ℝ)
    (ωGrid Δφ : Fin N → ℝ) (xHat : Fin N → ℂ) :
    hapUavChannel (roampActiveGains xHat) dBarRis (roampActiveAngles ωGrid Δφ xHat) =
      offGridChannelVec dBarRis ωGrid Δφ xHat := by
  ext m
  rw [hapUavChannel_apply, offGridChannelVec_apply]
  let e := (roampActiveSupport xHat).orderIsoOfFin rfl
  have h1 :
      ∑ l : Fin (roampActivePathCount xHat), roampActiveGains xHat l *
        ulaSteeringVec N dBarRis (roampActiveAngles ωGrid Δφ xHat l) m =
      ∑ n : roampActiveSupport xHat, xHat n.1 * ulaSteeringVec N dBarRis (ωGrid n.1 + Δφ n.1) m :=
    Equiv.sum_comp e.toEquiv (fun n : roampActiveSupport xHat ↦
      xHat n.1 * ulaSteeringVec N dBarRis (ωGrid n.1 + Δφ n.1) m)
  have hcoe : (∑ n : roampActiveSupport xHat,
        xHat n.1 * ulaSteeringVec N dBarRis (ωGrid n.1 + Δφ n.1) m) =
      ∑ n ∈ roampActiveSupport xHat, xHat n * ulaSteeringVec N dBarRis (ωGrid n + Δφ n) m :=
    Finset.sum_coe_sort (roampActiveSupport xHat)
      (fun n ↦ xHat n * ulaSteeringVec N dBarRis (ωGrid n + Δφ n) m)
  rw [h1, hcoe]
  have h2 : ∑ n ∈ roampActiveSupport xHat,
      xHat n * ulaSteeringVec N dBarRis (ωGrid n + Δφ n) m =
      ∑ n : Fin N, xHat n * ulaSteeringVec N dBarRis (ωGrid n + Δφ n) m := by
    refine Finset.sum_subset (@Finset.filter_subset _ _ (Classical.decPred _) Finset.univ)
      (fun n _ hn ↦ ?_)
    have hx0 : xHat n = 0 := by
      by_contra hne; exact hn (by simp [roampActiveSupport, hne])
    rw [hx0, zero_mul]
  rw [h2]; exact Finset.sum_congr rfl (fun n _ ↦ mul_comm _ _)

/-- Eq. (29) RIS alignment reference angle computed from the R-OAMP sparse iterate `(Δφ, xHat)`
(Algorithm 3 lines 3–4); defaults to `0` when `xHat = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def roampRisLpOptimalAngle {N : ℕ} (ωGrid Δφ : Fin N → ℝ) (xHat : Fin N → ℂ) : ℝ :=
  if hL : 0 < roampActivePathCount xHat then
    risLpOptimalAngle hL (roampActiveGains xHat) (roampActiveAngles ωGrid Δφ xHat)
  else 0

/-- Optimality and feasibility of `roampRisLpOptimalAngle` when `0 < roampActivePathCount xHat`. -/
theorem roampRisLpOptimalAngle_spec {N : ℕ} (ωGrid Δφ : Fin N → ℝ) (xHat : Fin N → ℂ)
    (hL : 0 < roampActivePathCount xHat) :
    IsRisLpFeasible (roampActiveAngles ωGrid Δφ xHat) (roampRisLpOptimalAngle ωGrid Δφ xHat)
        (fun l ↦ |roampActiveAngles ωGrid Δφ xHat l - roampRisLpOptimalAngle ωGrid Δφ xHat|) ∧
      ∀ (ωl0 : ℝ) (ζ : Fin (roampActivePathCount xHat) → ℝ),
        IsRisLpFeasible (roampActiveAngles ωGrid Δφ xHat) ωl0 ζ →
          risLpObjective (roampActiveGains xHat) (roampActiveAngles ωGrid Δφ xHat)
              (fun l ↦ |roampActiveAngles ωGrid Δφ xHat l - roampRisLpOptimalAngle ωGrid Δφ xHat|) ≤
            risLpObjective (roampActiveGains xHat) (roampActiveAngles ωGrid Δφ xHat) ζ := by
  rw [roampRisLpOptimalAngle, dite_eq_left hL]
  exact risLpOptimalAngle_spec hL (roampActiveGains xHat) (roampActiveAngles ωGrid Δφ xHat)

/-- Default Algorithm 3 outer UAV-layer iteration cap $c_{\max} = 100$ from Section V.A. -/
@[nolint defsWithUnderscore]
def ptpbDefaultMaxC : ℕ := 100

/-- Definitional unfolding of `ptpbDefaultMaxC`. -/
theorem ptpbDefaultMaxC_def : ptpbDefaultMaxC = 100 := by rfl

/-- Default Algorithm 3 BS-layer alternating iteration cap $I_{\max} = 10$ from Section V.A. -/
@[nolint defsWithUnderscore]
def ptpbDefaultMaxI : ℕ := 10

/-- Definitional unfolding of `ptpbDefaultMaxI`. -/
theorem ptpbDefaultMaxI_def : ptpbDefaultMaxI = 10 := by rfl

/-- Stationarity after two iterations of `bsAlternatingStep`: for every `iMax ≥ 2`, iterating
`bsAlternatingStep` `iMax` times from `(bu0, Pb0)` produces the exact same `(bu, Pb)` pair as two
iterations. -/
theorem bsAlternatingStep_iterate_eq_two {K : Type*} [Fintype K] [Nonempty K]
    {N M : ℕ} (BuMin BuMax : ℕ) (FB PB Pu PU εuTh G σ0Sq : ℝ)
    (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin M → ℂ) (Rk εk εkTh : K → ℝ)
    (bu0 : ℕ) (Pb0 : ℝ) {iMax : ℕ} (hiMax : 2 ≤ iMax) :
    (bsAlternatingStep BuMin BuMax FB PB Pu PU εuTh G σ0Sq h Θ H v Rk εk εkTh)^[iMax]
        (bu0, Pb0) =
      (bsAlternatingStep BuMin BuMax FB PB Pu PU εuTh G σ0Sq h Θ H v Rk εk εkTh)^[2]
        (bu0, Pb0) := by
  let step := bsAlternatingStep BuMin BuMax FB PB Pu PU εuTh G σ0Sq h Θ H v Rk εk εkTh
  have hstep2 : ∀ x : ℕ × ℝ, step (step x) = step (step (bu0, Pb0)) := fun x ↦ by
    dsimp only [step]
    rw [bsAlternatingStep_def, bsAlternatingStep_def, bsAlternatingStep_def,
      bsAlternatingStep_def]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hiMax
  clear hiMax
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply']
    change step (step^[d + 2] (bu0, Pb0)) = step^[2] (bu0, Pb0)
    rw [ih]
    exact hstep2 (step (bu0, Pb0))

private lemma uavDinkelbachRun_feasible {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ)
    (PuInit ηInit tol : ℝ) (rMax : ℕ)
    (hγ : ∀ k, 0 < γ k) (hσ : ∀ k, 0 < σkSq k) (hg : ∀ k, 0 < gkLSq k)
    (hTh : ∀ k, 0 < εkTh k) (hPU : 0 < PU)
    (hFeasInit : IsFeasiblePower PU PuInit ∧
      ∀ k, highSnrExpectedDep (γ k) (PuInit * gkLSq k / σkSq k) ≤ εkTh k) :
    let dink := uavDinkelbachRun Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh
      PuInit ηInit tol rMax
    IsFeasiblePower PU dink.1 ∧
      ∀ k, highSnrExpectedDep (γ k) (dink.1 * gkLSq k / σkSq k) ≤ εkTh k := by
  intro dink
  have hIter : ∀ r : ℕ,
      let st := uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit r
      IsFeasiblePower PU st.1 ∧
        ∀ k, highSnrExpectedDep (γ k) (st.1 * gkLSq k / σkSq k) ≤ εkTh k := by
    intro r
    cases r with
    | zero => rw [uavDinkelbachIter_zero]; exact hFeasInit
    | succ r =>
      rw [uavDinkelbachIter_succ]
      have hsp := uavDinkelbachExactStep_spec Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh
        (uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit r).2.1
        hγ hσ hg hTh hPU ⟨PuInit, hFeasInit⟩
      exact ⟨hsp.1, hsp.2.1⟩
  cases rMax with
  | zero =>
    dsimp only [dink]
    rw [uavDinkelbachRun_zero]
    exact hIter 0
  | succ r' =>
    rcases uavDinkelbachRun_eq_iter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh
      PuInit ηInit tol (Nat.succ_pos r') with ⟨k, _, _, hk⟩
    dsimp only [dink]
    rw [hk]
    exact hIter k

/-- One outer UAV-layer cycle (Algorithm 3 lines 12–17) for fixed BS-layer variables `(bu, Pb)`:
runs `uavDinkelbachRun` (up to `rMax` iterations with tolerance `tol`) to update `Pu`, then
exhaustively optimizes each robot's blocklength `bk` in parallel via `bsLayerArgmax` over
`uavFeasibleBlocklengths`, and evaluates the resulting `sysEnergyEfficiency`. -/
@[nolint defsWithUnderscore]
noncomputable def ptpbUavStep {K : Type*} [Fintype K] [Nonempty K]
    (Bmin Bmax : ℕ) (Ru εu εuTh Pb PB PU : ℝ) (Fk σkSq gkLSq εkTh : K → ℝ)
    (tol : ℝ) (rMax : ℕ) (st : ℝ × ℝ × (K → ℕ)) :
    ℝ × ℝ × (K → ℕ) :=
  let PuCurr := st.1
  let ηCurr := st.2.1
  let bkCurr := st.2.2
  let RkCurr : K → ℝ := fun k ↦ codingRate (Fk k) (bkCurr k)
  let γCurr : K → ℝ := fun k ↦ shannonThreshold (RkCurr k)
  let dink := uavDinkelbachRun Ru εu εuTh Pb PB PU RkCurr γCurr σkSq gkLSq εkTh
    PuCurr ηCurr tol rMax
  let PuNext := dink.1
  let bkNext : K → ℕ := fun k ↦
    bsLayerArgmax (uavBlocklengthRobotObj (Fk k) (σkSq k) (gkLSq k) PuNext (εkTh k))
      (uavFeasibleBlocklengths Bmin Bmax (Fk k) (σkSq k) (gkLSq k) PuNext (εkTh k))
  let RkNext : K → ℝ := fun k ↦ codingRate (Fk k) (bkNext k)
  let γNext : K → ℝ := fun k ↦ shannonThreshold (RkNext k)
  let ηNext := sysEnergyEfficiency Ru RkNext εu εuTh
    (fun k ↦ highSnrExpectedDep (γNext k) (PuNext * gkLSq k / σkSq k)) εkTh Pb PB PuNext PU
  (PuNext, ηNext, bkNext)

/-- Definitional unfolding of `ptpbUavStep`. -/
theorem ptpbUavStep_def {K : Type*} [Fintype K] [Nonempty K]
    (Bmin Bmax : ℕ) (Ru εu εuTh Pb PB PU : ℝ) (Fk σkSq gkLSq εkTh : K → ℝ)
    (tol : ℝ) (rMax : ℕ) (st : ℝ × ℝ × (K → ℕ)) :
    ptpbUavStep Bmin Bmax Ru εu εuTh Pb PB PU Fk σkSq gkLSq εkTh tol rMax st =
      (let RkCurr : K → ℝ := fun k ↦ codingRate (Fk k) (st.2.2 k)
       let γCurr : K → ℝ := fun k ↦ shannonThreshold (RkCurr k)
       let PuNext := (uavDinkelbachRun Ru εu εuTh Pb PB PU RkCurr γCurr σkSq gkLSq εkTh
         st.1 st.2.1 tol rMax).1
       let bkNext : K → ℕ := fun k ↦
         bsLayerArgmax (uavBlocklengthRobotObj (Fk k) (σkSq k) (gkLSq k) PuNext (εkTh k))
           (uavFeasibleBlocklengths Bmin Bmax (Fk k) (σkSq k) (gkLSq k) PuNext (εkTh k))
       let RkNext : K → ℝ := fun k ↦ codingRate (Fk k) (bkNext k)
       let γNext : K → ℝ := fun k ↦ shannonThreshold (RkNext k)
       (PuNext, sysEnergyEfficiency Ru RkNext εu εuTh
         (fun k ↦ highSnrExpectedDep (γNext k) (PuNext * gkLSq k / σkSq k)) εkTh Pb PB PuNext PU,
        bkNext)) := by
  rfl

/-- Iterated Algorithm 3 UAV-layer outer loop (`cMax` steps). -/
@[nolint defsWithUnderscore]
noncomputable def ptpbUavLoop {K : Type*} [Fintype K] [Nonempty K]
    (Bmin Bmax : ℕ) (Ru εu εuTh Pb PB PU : ℝ) (Fk σkSq gkLSq εkTh : K → ℝ)
    (tol : ℝ) (rMax : ℕ) (PuInit ηInit : ℝ) (bkInit : K → ℕ) :
    ℕ → ℝ × ℝ × (K → ℕ)
  | 0 => (PuInit, ηInit, bkInit)
  | c + 1 => ptpbUavStep Bmin Bmax Ru εu εuTh Pb PB PU Fk σkSq gkLSq εkTh tol rMax
      (ptpbUavLoop Bmin Bmax Ru εu εuTh Pb PB PU Fk σkSq gkLSq εkTh tol rMax
        PuInit ηInit bkInit c)

/-- Base equation (`c = 0`) for `ptpbUavLoop`. -/
theorem ptpbUavLoop_zero {K : Type*} [Fintype K] [Nonempty K]
    (Bmin Bmax : ℕ) (Ru εu εuTh Pb PB PU : ℝ) (Fk σkSq gkLSq εkTh : K → ℝ)
    (tol : ℝ) (rMax : ℕ) (PuInit ηInit : ℝ) (bkInit : K → ℕ) :
    ptpbUavLoop Bmin Bmax Ru εu εuTh Pb PB PU Fk σkSq gkLSq εkTh tol rMax
        PuInit ηInit bkInit 0 =
      (PuInit, ηInit, bkInit) := by
  rfl

/-- Successor step identity for `ptpbUavLoop`. -/
theorem ptpbUavLoop_succ {K : Type*} [Fintype K] [Nonempty K]
    (Bmin Bmax : ℕ) (Ru εu εuTh Pb PB PU : ℝ) (Fk σkSq gkLSq εkTh : K → ℝ)
    (tol : ℝ) (rMax : ℕ) (PuInit ηInit : ℝ) (bkInit : K → ℕ) (c : ℕ) :
    ptpbUavLoop Bmin Bmax Ru εu εuTh Pb PB PU Fk σkSq gkLSq εkTh tol rMax
        PuInit ηInit bkInit (c + 1) =
      ptpbUavStep Bmin Bmax Ru εu εuTh Pb PB PU Fk σkSq gkLSq εkTh tol rMax
        (ptpbUavLoop Bmin Bmax Ru εu εuTh Pb PB PU Fk σkSq gkLSq εkTh tol rMax
          PuInit ηInit bkInit c) := by
  rfl

/-- Monotonicity and feasibility invariance of the Algorithm 3 UAV-layer outer loop `ptpbUavLoop`:
when `0 < Fk k`, `0 < σkSq k`, `0 < gkLSq k`, `0 < εkTh k`, `0 ≤ Pb`, `0 < PB`, `0 < PU`, and the
initial state `(PuInit, bkInit)` is feasible with `ηInit ≤ sysEnergyEfficiency(PuInit, bkInit)`,
every iterate remains jointly feasible under the constructive `uavDinkelbachRun` updates and the
outer energy-efficiency sequence `c ↦ (ptpbUavLoop ... c).2.1` is monotone non-decreasing. -/
theorem monotone_ptpbUavLoop {K : Type*} [Fintype K] [Nonempty K]
    (Bmin Bmax : ℕ) {Ru εu εuTh Pb PB PU : ℝ} (Fk σkSq gkLSq εkTh : K → ℝ)
    (tol : ℝ) (rMax : ℕ) (PuInit ηInit : ℝ) (bkInit : K → ℕ)
    (hFk : ∀ k, 0 < Fk k) (hσ : ∀ k, 0 < σkSq k) (hg : ∀ k, 0 < gkLSq k)
    (hTh : ∀ k, 0 < εkTh k) (hPb : 0 ≤ Pb) (hPB : 0 < PB) (hPU : 0 < PU)
    (hFeasInit : IsFeasiblePower PU PuInit ∧
      (∀ k, IsFeasibleBlocklength Bmin Bmax (bkInit k)) ∧
      (∀ k, highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bkInit k)))
        (PuInit * gkLSq k / σkSq k) ≤ εkTh k))
    (hηInit : ηInit ≤ sysEnergyEfficiency Ru (fun k ↦ codingRate (Fk k) (bkInit k)) εu εuTh
      (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bkInit k)))
        (PuInit * gkLSq k / σkSq k)) εkTh Pb PB PuInit PU) :
    let loop := ptpbUavLoop Bmin Bmax Ru εu εuTh Pb PB PU Fk σkSq gkLSq εkTh
      tol rMax PuInit ηInit bkInit
    (∀ c : ℕ,
      IsFeasiblePower PU (loop c).1 ∧
      (∀ k, IsFeasibleBlocklength Bmin Bmax ((loop c).2.2 k)) ∧
      (∀ k, highSnrExpectedDep (shannonThreshold (codingRate (Fk k) ((loop c).2.2 k)))
        ((loop c).1 * gkLSq k / σkSq k) ≤ εkTh k) ∧
      (loop c).2.1 ≤ sysEnergyEfficiency Ru (fun k ↦ codingRate (Fk k) ((loop c).2.2 k)) εu εuTh
        (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) ((loop c).2.2 k)))
          ((loop c).1 * gkLSq k / σkSq k)) εkTh Pb PB (loop c).1 PU ∧
      (loop c).2.1 ≤ (loop (c + 1)).2.1) ∧
    Monotone (fun c ↦ (loop c).2.1) := by
  intro loop
  have hMain : ∀ c : ℕ,
      IsFeasiblePower PU (loop c).1 ∧
      (∀ k, IsFeasibleBlocklength Bmin Bmax ((loop c).2.2 k)) ∧
      (∀ k, highSnrExpectedDep (shannonThreshold (codingRate (Fk k) ((loop c).2.2 k)))
        ((loop c).1 * gkLSq k / σkSq k) ≤ εkTh k) ∧
      (loop c).2.1 ≤ sysEnergyEfficiency Ru (fun k ↦ codingRate (Fk k) ((loop c).2.2 k)) εu εuTh
        (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) ((loop c).2.2 k)))
          ((loop c).1 * gkLSq k / σkSq k)) εkTh Pb PB (loop c).1 PU := by
    intro c
    induction c with
    | zero =>
      exact ⟨hFeasInit.1, hFeasInit.2.1, hFeasInit.2.2, hηInit⟩
    | succ c ih =>
      rcases ih with ⟨hPuC, hbkC, hDepC, hηC⟩
      let bkC := (loop c).2.2
      let RkC : K → ℝ := fun k ↦ codingRate (Fk k) (bkC k)
      let γC : K → ℝ := fun k ↦ shannonThreshold (RkC k)
      have hRkC : ∀ k, 0 < RkC k := fun k ↦
        codingRate_pos (hFk k) (Nat.cast_pos.mpr ((isFeasibleBlocklength_iff _ _ _).mp (hbkC k)).1)
      have hγC : ∀ k, 0 < γC k := fun k ↦ shannonThreshold_pos (hRkC k)
      have hDink := monotone_uavDinkelbachIter RkC γC σkSq gkLSq εkTh
        (loop c).1 (loop c).2.1 hRkC hγC hσ hg hTh hPb hPB hPU ⟨hPuC, hDepC⟩ hηC
      let dink := uavDinkelbachRun Ru εu εuTh Pb PB PU RkC γC σkSq gkLSq εkTh
        (loop c).1 (loop c).2.1 tol rMax
      have hdink_ex : ∃ k : ℕ, dink =
          uavDinkelbachIter Ru εu εuTh Pb PB PU RkC γC σkSq gkLSq εkTh
            (loop c).1 (loop c).2.1 k := by
        cases rMax with
        | zero => exact ⟨0, uavDinkelbachRun_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
        | succ r' =>
          rcases uavDinkelbachRun_eq_iter Ru εu εuTh Pb PB PU RkC γC σkSq gkLSq εkTh
            (loop c).1 (loop c).2.1 tol (Nat.succ_pos r') with ⟨k, _, _, hk⟩
          exact ⟨k, hk⟩
      rcases hdink_ex with ⟨kD, hkD⟩
      have hPuNext : IsFeasiblePower PU dink.1 := by rw [hkD]; exact (hDink.1 kD).1.1
      have hDepNextC : ∀ k, highSnrExpectedDep (γC k) (dink.1 * gkLSq k / σkSq k) ≤ εkTh k := by
        rw [hkD]; exact (hDink.1 kD).1.2
      have hFeasSet : ∀ k, (uavFeasibleBlocklengths Bmin Bmax (Fk k) (σkSq k) (gkLSq k)
          dink.1 (εkTh k)).Nonempty :=
        fun k ↦ ⟨bkC k, mem_uavFeasibleBlocklengths_iff.mpr ⟨hbkC k, hDepNextC k⟩⟩
      let bkNext : K → ℕ := fun k ↦
        bsLayerArgmax (uavBlocklengthRobotObj (Fk k) (σkSq k) (gkLSq k) dink.1 (εkTh k))
          (uavFeasibleBlocklengths Bmin Bmax (Fk k) (σkSq k) (gkLSq k) dink.1 (εkTh k))
      have hbkNext : ∀ k, IsFeasibleBlocklength Bmin Bmax (bkNext k) ∧
          highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bkNext k)))
            (dink.1 * gkLSq k / σkSq k) ≤ εkTh k :=
        fun k ↦ mem_uavFeasibleBlocklengths_iff.mp (bsLayerArgmax_mem _ (hFeasSet k))
      change IsFeasiblePower PU dink.1 ∧
        (∀ k, IsFeasibleBlocklength Bmin Bmax (bkNext k)) ∧
        (∀ k, highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bkNext k)))
          (dink.1 * gkLSq k / σkSq k) ≤ εkTh k) ∧
        sysEnergyEfficiency Ru (fun k ↦ codingRate (Fk k) (bkNext k)) εu εuTh
          (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bkNext k)))
            (dink.1 * gkLSq k / σkSq k)) εkTh Pb PB dink.1 PU ≤
          sysEnergyEfficiency Ru (fun k ↦ codingRate (Fk k) (bkNext k)) εu εuTh
          (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bkNext k)))
            (dink.1 * gkLSq k / σkSq k)) εkTh Pb PB dink.1 PU
      exact ⟨hPuNext, fun k ↦ (hbkNext k).1, fun k ↦ (hbkNext k).2, le_rfl⟩
  have hStep : ∀ c : ℕ, (loop c).2.1 ≤ (loop (c + 1)).2.1 := by
    intro c
    rcases hMain c with ⟨hPuC, hbkC, hDepC, hηC⟩
    let bkC := (loop c).2.2
    let RkC : K → ℝ := fun k ↦ codingRate (Fk k) (bkC k)
    let γC : K → ℝ := fun k ↦ shannonThreshold (RkC k)
    have hRkC : ∀ k, 0 < RkC k := fun k ↦
      codingRate_pos (hFk k) (Nat.cast_pos.mpr ((isFeasibleBlocklength_iff _ _ _).mp (hbkC k)).1)
    have hγC : ∀ k, 0 < γC k := fun k ↦ shannonThreshold_pos (hRkC k)
    have hDink := monotone_uavDinkelbachIter RkC γC σkSq gkLSq εkTh
      (loop c).1 (loop c).2.1 hRkC hγC hσ hg hTh hPb hPB hPU ⟨hPuC, hDepC⟩ hηC
    let dink := uavDinkelbachRun Ru εu εuTh Pb PB PU RkC γC σkSq gkLSq εkTh
      (loop c).1 (loop c).2.1 tol rMax
    have hdink_ex : ∃ k : ℕ, dink =
        uavDinkelbachIter Ru εu εuTh Pb PB PU RkC γC σkSq gkLSq εkTh
          (loop c).1 (loop c).2.1 k := by
      cases rMax with
      | zero => exact ⟨0, uavDinkelbachRun_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
      | succ r' =>
        rcases uavDinkelbachRun_eq_iter Ru εu εuTh Pb PB PU RkC γC σkSq gkLSq εkTh
          (loop c).1 (loop c).2.1 tol (Nat.succ_pos r') with ⟨k, _, _, hk⟩
        exact ⟨k, hk⟩
    rcases hdink_ex with ⟨kD, hkD⟩
    have hc_le_dink : (loop c).2.1 ≤ dink.2.1 := by
      dsimp only [dink] at hkD ⊢
      rw [hkD]
      simpa only [uavDinkelbachIter_zero] using hDink.2 (Nat.zero_le kD)
    have hdink_le_obj : dink.2.1 ≤ sysEnergyEfficiency Ru RkC εu εuTh
        (fun k ↦ highSnrExpectedDep (γC k) (dink.1 * gkLSq k / σkSq k)) εkTh Pb PB dink.1 PU := by
      dsimp only [dink] at hkD ⊢
      rw [hkD]
      exact (hDink.1 kD).2.1
    have hdink_feas : IsFeasiblePower PU dink.1 ∧
        ∀ k, highSnrExpectedDep (γC k) (dink.1 * gkLSq k / σkSq k) ≤ εkTh k := by
      dsimp only [dink] at hkD ⊢
      rw [hkD]
      exact (hDink.1 kD).1
    have hPuNext_pos : 0 < dink.1 := ((isFeasiblePower_iff PU dink.1).mp hdink_feas.1).1
    have hden : 0 < normPower Pb PB + normPower dink.1 PU := by
      rw [normPower_def, normPower_def]
      exact add_pos_of_nonneg_of_pos (div_nonneg hPb hPB.le) (div_pos hPuNext_pos hPU)
    let bkNext : K → ℕ := fun k ↦
      bsLayerArgmax (uavBlocklengthRobotObj (Fk k) (σkSq k) (gkLSq k) dink.1 (εkTh k))
        (uavFeasibleBlocklengths Bmin Bmax (Fk k) (σkSq k) (gkLSq k) dink.1 (εkTh k))
    have hinf_le : Finset.univ.inf' Finset.univ_nonempty
          (fun k ↦ uavBlocklengthRobotObj (Fk k) (σkSq k) (gkLSq k) dink.1 (εkTh k) (bkC k)) ≤
        Finset.univ.inf' Finset.univ_nonempty
          (fun k ↦ uavBlocklengthRobotObj (Fk k) (σkSq k) (gkLSq k)
            dink.1 (εkTh k) (bkNext k)) := by
      refine Finset.le_inf' Finset.univ_nonempty _ (fun k hk ↦ ?_)
      refine le_trans (Finset.inf'_le _ hk) ?_
      exact le_bsLayerArgmax _ (mem_uavFeasibleBlocklengths_iff.mpr ⟨hbkC k, hdink_feas.2 k⟩)
    have hobj_le : sysEnergyEfficiency Ru RkC εu εuTh
          (fun k ↦ highSnrExpectedDep (γC k) (dink.1 * gkLSq k / σkSq k)) εkTh Pb PB dink.1 PU ≤
        (loop (c + 1)).2.1 := by
      change sysEnergyEfficiency Ru (fun k ↦ codingRate (Fk k) (bkC k)) εu εuTh
          (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bkC k)))
            (dink.1 * gkLSq k / σkSq k)) εkTh Pb PB dink.1 PU ≤
        sysEnergyEfficiency Ru (fun k ↦ codingRate (Fk k) (bkNext k)) εu εuTh
          (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bkNext k)))
            (dink.1 * gkLSq k / σkSq k)) εkTh Pb PB dink.1 PU
      rw [sysEnergyEfficiency_eq_add_inf_uavBlocklengthRobotObj _ _ _ _ _ _ _ _ _ _ _ _ hden,
        sysEnergyEfficiency_eq_add_inf_uavBlocklengthRobotObj _ _ _ _ _ _ _ _ _ _ _ _ hden]
      exact div_le_div_of_nonneg_right (add_le_add le_rfl hinf_le) hden.le
    exact le_trans hc_le_dink (le_trans hdink_le_obj hobj_le)
  exact ⟨fun c ↦ ⟨(hMain c).1, (hMain c).2.1, (hMain c).2.2.1, (hMain c).2.2.2, hStep c⟩,
    monotone_nat_of_le_succ hStep⟩

/-- End-to-end joint PTPB optimization routine (Algorithm 3):
1. Runs R-OAMP (`roampOuterLoop`) to obtain the sparse angular iterate `(Δφ, xHat)` and forms
   `hEst := offGridChannelVec dBarRis ωGrid Δφ xHat` (`= roampEstimatedChannel`).
2. Computes MRT precoder `v := mrtPrecoder M dBarBs υAoD`, extracts active multipath gains/angles
   `(roampActiveGains xHat, roampActiveAngles ωGrid Δφ xHat)` from `(Δφ, xHat)`, solves Eq. (29)
   for `ωl0 := roampRisLpOptimalAngle ωGrid Δφ xHat`, and forms RIS phase shifts `θ`.
3. Runs `iMax` alternating BS-layer steps (`bsAlternatingStep`) to compute `(buStar, PbStar)`.
4. Runs `cMax` UAV-layer outer iterations (`ptpbUavLoop`), each executing `uavDinkelbachRun` (up to
   `rMax` steps with tolerance `tol`) and parallel `bsLayerArgmax` over `uavFeasibleBlocklengths`,
   returning `(hEst, v, ωl0, θ, (buStar, PbStar), (PuStar, ηStar, bkStar))`. -/
@[nolint defsWithUnderscore]
noncomputable def ptpbRun {K : Type*} [Fintype K] [Nonempty K] {P N M : ℕ}
    (nOuter nInner : ℕ) (lam σeSq ρ : ℝ) (ζ : ℂ) (W : Matrix (Fin N) (Fin P) ℂ)
    (y : Fin P → ℂ) (ωGrid : Fin N → ℝ) (αSteps : ℕ → ℝ)
    (dBarRis dBarBs θ0 υAoA υAoD : ℝ) (H : Matrix (Fin N) (Fin M) ℂ) (G σ0Sq : ℝ)
    (BuMin BuMax Bmin Bmax : ℕ) (FB PB PU εuTh : ℝ) (Fk σkSq gkLSq εkTh : K → ℝ)
    (bu0 : ℕ) (Pb0 Pu0 η0 : ℝ) (bk0 : K → ℕ) (tol : ℝ) (iMax cMax rMax : ℕ) :
    (Fin N → ℂ) × (Fin M → ℂ) × ℝ × (Fin N → ℝ) × (ℕ × ℝ) × (ℝ × ℝ × (K → ℕ)) :=
  let roampSt := roampOuterLoop lam σeSq ρ ζ W y dBarRis ωGrid nInner αSteps nOuter
  let hEst := offGridChannelVec dBarRis ωGrid roampSt.2.2.1 roampSt.2.2.2
  let v := mrtPrecoder M dBarBs υAoD
  let ωl0 := roampRisLpOptimalAngle ωGrid roampSt.2.2.1 roampSt.2.2.2
  let θ := fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis ωl0 υAoA n
  let Θ := risPhaseMatrix θ
  let Rk0 : K → ℝ := fun k ↦ codingRate (Fk k) (bk0 k)
  let εk0 : K → ℝ := fun k ↦
    highSnrExpectedDep (shannonThreshold (Rk0 k)) (Pu0 * gkLSq k / σkSq k)
  let bsStar :=
    (bsAlternatingStep BuMin BuMax FB PB Pu0 PU εuTh G σ0Sq hEst Θ H v Rk0 εk0 εkTh)^[iMax]
      (bu0, Pb0)
  let RuStar := codingRate FB bsStar.1
  let εuStar := omegaDepApprox (shannonThreshold RuStar) (depSlopeParam bsStar.1 RuStar)
    (uavSnr bsStar.2 G σ0Sq hEst Θ H v)
  let uav := ptpbUavLoop Bmin Bmax RuStar εuStar εuTh bsStar.2 PB PU Fk σkSq gkLSq εkTh
    tol rMax Pu0 η0 bk0 cMax
  (hEst, v, ωl0, θ, bsStar, uav)

/-- Definitional unfolding of `ptpbRun`. -/
theorem ptpbRun_def {K : Type*} [Fintype K] [Nonempty K] {P N M : ℕ}
    (nOuter nInner : ℕ) (lam σeSq ρ : ℝ) (ζ : ℂ) (W : Matrix (Fin N) (Fin P) ℂ)
    (y : Fin P → ℂ) (ωGrid : Fin N → ℝ) (αSteps : ℕ → ℝ)
    (dBarRis dBarBs θ0 υAoA υAoD : ℝ) (H : Matrix (Fin N) (Fin M) ℂ) (G σ0Sq : ℝ)
    (BuMin BuMax Bmin Bmax : ℕ) (FB PB PU εuTh : ℝ) (Fk σkSq gkLSq εkTh : K → ℝ)
    (bu0 : ℕ) (Pb0 Pu0 η0 : ℝ) (bk0 : K → ℕ) (tol : ℝ) (iMax cMax rMax : ℕ) :
    ptpbRun nOuter nInner lam σeSq ρ ζ W y ωGrid αSteps dBarRis dBarBs θ0 υAoA υAoD H G
        σ0Sq BuMin BuMax Bmin Bmax FB PB PU εuTh Fk σkSq gkLSq εkTh bu0 Pb0 Pu0 η0 bk0 tol iMax
        cMax rMax =
      (let roampSt := roampOuterLoop lam σeSq ρ ζ W y dBarRis ωGrid nInner αSteps nOuter
       let hEst := offGridChannelVec dBarRis ωGrid roampSt.2.2.1 roampSt.2.2.2
       let v := mrtPrecoder M dBarBs υAoD
       let ωl0 := roampRisLpOptimalAngle ωGrid roampSt.2.2.1 roampSt.2.2.2
       let θ := fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis ωl0 υAoA n
       let Θ := risPhaseMatrix θ
       let Rk0 : K → ℝ := fun k ↦ codingRate (Fk k) (bk0 k)
       let εk0 : K → ℝ := fun k ↦
         highSnrExpectedDep (shannonThreshold (Rk0 k)) (Pu0 * gkLSq k / σkSq k)
       let bsStar :=
         (bsAlternatingStep BuMin BuMax FB PB Pu0 PU εuTh G σ0Sq hEst Θ H v Rk0 εk0 εkTh)^[iMax]
           (bu0, Pb0)
       let RuStar := codingRate FB bsStar.1
       let εuStar := omegaDepApprox (shannonThreshold RuStar) (depSlopeParam bsStar.1 RuStar)
         (uavSnr bsStar.2 G σ0Sq hEst Θ H v)
       (hEst, v, ωl0, θ, bsStar,
        ptpbUavLoop Bmin Bmax RuStar εuStar εuTh bsStar.2 PB PU Fk σkSq gkLSq εkTh tol rMax
          Pu0 η0 bk0 cMax)) := by
  rfl

/-- Joint RIS, BS-layer, and UAV-layer optimality of Algorithm 3 (`ptpbRun`): when `2 ≤ iMax` and
`0 < cMax`, under Lemma 2 conditions for `(hEst, Θ, H, v)`, positive robot parameters, and initial
feasibility of `(bk0, Pu0)`, `ptpbRun` simultaneously satisfies:
1. $[0, 2\pi)$ RIS phase feasibility (`IsFeasibleRisPhase`) and global Eq. (29) LP optimality on the
   sparse-iterate gains `roampActiveGains` and angles `roampActiveAngles` (with active support
   nonemptiness deduced directly from `hΔ`);
2. BS-layer stationarity, Eq. (34b) feasibility, `bsLayerPowerPolicy`, and global `bsLayerObj`
   optimality;
3. UAV power feasibility `IsFeasiblePower PU PuStar`, exact `ηStar = sysEnergyEfficiency`,
   Eq. (41b) blocklength feasibility, and global Eq. (41a) + `sysEnergyEfficiency` optimality over
   all feasible robot blocklengths at `(buStar, PbStar, PuStar)`. -/
theorem ptpb_bsFeasible_and_uavBlocklengthOptimal {K : Type*} [Fintype K] [Nonempty K]
    {P N M : ℕ} (nOuter nInner : ℕ) (lam σeSq ρ : ℝ) (ζ : ℂ) (W : Matrix (Fin N) (Fin P) ℂ)
    (y : Fin P → ℂ) (ωGrid : Fin N → ℝ) (αSteps : ℕ → ℝ)
    (dBarRis dBarBs θ0 υAoA υAoD : ℝ) (H : Matrix (Fin N) (Fin M) ℂ) (G σ0Sq : ℝ)
    (BuMin BuMax Bmin Bmax : ℕ) (FB PB PU εuTh : ℝ) (Fk σkSq gkLSq εkTh : K → ℝ)
    (bu0 : ℕ) (Pb0 Pu0 η0 : ℝ) (bk0 : K → ℕ) (tol : ℝ) (iMax cMax rMax : ℕ)
    (hiMax : 2 ≤ iMax) (hcMax : 0 < cMax)
    (hFk : ∀ k, 0 < Fk k) (hσ : ∀ k, 0 < σkSq k) (hg : ∀ k, 0 < gkLSq k)
    (hTh : ∀ k, 0 < εkTh k)
    (hDom :
      let st := roampOuterLoop lam σeSq ρ ζ W y dBarRis ωGrid nInner αSteps nOuter
      let hEst := offGridChannelVec dBarRis ωGrid st.2.2.1 st.2.2.2
      let v := mrtPrecoder M dBarBs υAoD
      let θ := fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis
        (roampRisLpOptimalAngle ωGrid st.2.2.1 st.2.2.2) υAoA n
      ∀ bu : ℕ, IsFeasibleBlocklength BuMin BuMax bu → ∀ k : K,
        case2ConstTerm (codingRate FB bu) (shannonThreshold (codingRate FB bu))
            (depSlopeParam bu (codingRate FB bu)) εuTh (codingRate (Fk k) (bk0 k))
            (normDep (highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bk0 k)))
              (Pu0 * gkLSq k / σkSq k)) (εkTh k)) ≤
          case2SlopeTerm (codingRate FB bu) (depSlopeParam bu (codingRate FB bu))
            (channelGainFactor G σ0Sq hEst (risPhaseMatrix θ) H v) εuTh * PB * normPower Pu0 PU)
    (hNum : ∀ bu : ℕ, IsFeasibleBlocklength BuMin BuMax bu → ∀ k : K,
      0 ≤ codingRate FB bu + codingRate (Fk k) (bk0 k) *
        (1 - normDep (highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bk0 k)))
          (Pu0 * gkLSq k / σkSq k)) (εkTh k)))
    (hFB : 0 < FB) (hεuPos : 0 < εuTh) (hεuLt : εuTh < 1)
    (hΔ :
      let st := roampOuterLoop lam σeSq ρ ζ W y dBarRis ωGrid nInner αSteps nOuter
      let hEst := offGridChannelVec dBarRis ωGrid st.2.2.1 st.2.2.2
      let v := mrtPrecoder M dBarBs υAoD
      let θ := fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis
        (roampRisLpOptimalAngle ωGrid st.2.2.1 st.2.2.2) υAoA n
      0 < channelGainFactor G σ0Sq hEst (risPhaseMatrix θ) H v)
    (hPB : 0 < PB) (hPu0_pos : 0 < Pu0) (hPU : 0 < PU)
    (hInit :
      let st := roampOuterLoop lam σeSq ρ ζ W y dBarRis ωGrid nInner αSteps nOuter
      let hEst := offGridChannelVec dBarRis ωGrid st.2.2.1 st.2.2.2
      let v := mrtPrecoder M dBarBs υAoD
      let θ := fun n : Fin N ↦ feasibleAlignedPhaseShift θ0 dBarRis
        (roampRisLpOptimalAngle ωGrid st.2.2.1 st.2.2.2) υAoA n
      ∃ buInit PbInit,
        IsFeasibleBlocklength BuMin BuMax buInit ∧ IsFeasiblePower PB PbInit ∧
        omegaDepApprox (shannonThreshold (codingRate FB buInit))
          (depSlopeParam buInit (codingRate FB buInit))
          (uavSnr PbInit G σ0Sq hEst (risPhaseMatrix θ) H v) ≤ εuTh)
    (hbk0 : ∀ k, IsFeasibleBlocklength Bmin Bmax (bk0 k))
    (hPu0Feas : IsFeasiblePower PU Pu0 ∧ ∀ k,
      highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bk0 k)))
        (Pu0 * gkLSq k / σkSq k) ≤ εkTh k) :
    let roampSt := roampOuterLoop lam σeSq ρ ζ W y dBarRis ωGrid nInner αSteps nOuter
    let out := ptpbRun nOuter nInner lam σeSq ρ ζ W y ωGrid αSteps dBarRis dBarBs θ0 υAoA υAoD
      H G σ0Sq BuMin BuMax Bmin Bmax FB PB PU εuTh Fk σkSq gkLSq εkTh
      bu0 Pb0 Pu0 η0 bk0 tol iMax cMax rMax
    let hEst := out.1
    let v := out.2.1
    let ωl0 := out.2.2.1
    let θ := out.2.2.2.1
    let Θ := risPhaseMatrix θ
    let buStar := out.2.2.2.2.1.1
    let PbStar := out.2.2.2.2.1.2
    let PuStar := out.2.2.2.2.2.1
    let ηStar := out.2.2.2.2.2.2.1
    let bkStar := out.2.2.2.2.2.2.2
    let Rk0 : K → ℝ := fun k ↦ codingRate (Fk k) (bk0 k)
    let εk0 : K → ℝ := fun k ↦
      highSnrExpectedDep (shannonThreshold (Rk0 k)) (Pu0 * gkLSq k / σkSq k)
    let RuStar := codingRate FB buStar
    let εuStar := omegaDepApprox (shannonThreshold RuStar) (depSlopeParam buStar RuStar)
      (uavSnr PbStar G σ0Sq hEst Θ H v)
    let uavObj : K → ℕ → ℝ :=
      fun k ↦ uavBlocklengthRobotObj (Fk k) (σkSq k) (gkLSq k) PuStar (εkTh k)
    let βHat := roampActiveGains roampSt.2.2.2
    let ωHat := roampActiveAngles ωGrid roampSt.2.2.1 roampSt.2.2.2
    IsFeasibleRisPhase θ ∧
    (IsRisLpFeasible ωHat ωl0 (fun l ↦ |ωHat l - ωl0|) ∧
      ∀ (ωl0' : ℝ) (ζ' : Fin (roampActivePathCount roampSt.2.2.2) → ℝ),
        IsRisLpFeasible ωHat ωl0' ζ' →
          risLpObjective βHat ωHat (fun l ↦ |ωHat l - ωl0|) ≤ risLpObjective βHat ωHat ζ') ∧
    (bsAlternatingStep BuMin BuMax FB PB Pu0 PU εuTh G σ0Sq hEst Θ H v Rk0 εk0 εkTh
        (buStar, PbStar) = (buStar, PbStar) ∧
      IsFeasibleBlocklength BuMin BuMax buStar ∧
      PbStar = bsLayerPowerPolicy FB PB (channelGainFactor G σ0Sq hEst Θ H v) buStar ∧
      IsFeasiblePower PB PbStar ∧
      omegaDepApprox (shannonThreshold (codingRate FB buStar))
        (depSlopeParam buStar (codingRate FB buStar))
        (uavSnr PbStar G σ0Sq hEst Θ H v) ≤ εuTh ∧
      ∀ bu Pb, IsFeasibleBlocklength BuMin BuMax bu → IsFeasiblePower PB Pb →
        omegaDepApprox (shannonThreshold (codingRate FB bu))
          (depSlopeParam bu (codingRate FB bu))
          (uavSnr Pb G σ0Sq hEst Θ H v) ≤ εuTh →
        bsLayerObj G σ0Sq hEst Θ H v FB PB Pu0 PU εuTh Rk0 εk0 εkTh bu Pb ≤
          bsLayerObj G σ0Sq hEst Θ H v FB PB Pu0 PU εuTh Rk0 εk0 εkTh buStar PbStar) ∧
    IsFeasiblePower PU PuStar ∧
    ηStar = sysEnergyEfficiency RuStar (fun k ↦ codingRate (Fk k) (bkStar k)) εuStar εuTh
      (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bkStar k)))
        (PuStar * gkLSq k / σkSq k)) εkTh PbStar PB PuStar PU ∧
    (∀ k, IsFeasibleBlocklength Bmin Bmax (bkStar k) ∧
      highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bkStar k)))
        (PuStar * gkLSq k / σkSq k) ≤ εkTh k) ∧
    (∀ b : K → ℕ,
      (∀ k, IsFeasibleBlocklength Bmin Bmax (b k) ∧
        highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (b k)))
          (PuStar * gkLSq k / σkSq k) ≤ εkTh k) →
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ uavObj k (b k)) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ uavObj k (bkStar k)) ∧
      sysEnergyEfficiency RuStar (fun k ↦ codingRate (Fk k) (b k)) εuStar εuTh
          (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (b k)))
            (PuStar * gkLSq k / σkSq k)) εkTh PbStar PB PuStar PU ≤
        sysEnergyEfficiency RuStar (fun k ↦ codingRate (Fk k) (bkStar k)) εuStar εuTh
          (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bkStar k)))
            (PuStar * gkLSq k / σkSq k)) εkTh PbStar PB PuStar PU) := by
  intro roampSt out hEst v ωl0 θ Θ buStar PbStar PuStar ηStar bkStar Rk0 εk0 RuStar εuStar
    uavObj βHat ωHat
  have hL : 0 < roampActivePathCount roampSt.2.2.2 := by
    by_contra h0
    have hsupp : roampActiveSupport roampSt.2.2.2 = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    have hx0 : ∀ n : Fin N, roampSt.2.2.2 n = 0 := fun n ↦ by
      by_contra hne
      have hmem : n ∈ roampActiveSupport roampSt.2.2.2 := by simp [roampActiveSupport, hne]
      rw [hsupp] at hmem; exact Finset.notMem_empty n hmem
    have hh0 : hEst = 0 := by
      ext m; dsimp only [hEst, out]; rw [ptpbRun_def]; dsimp only
      rw [offGridChannelVec_apply]
      exact Finset.sum_eq_zero (fun n _ ↦ by rw [hx0 n, mul_zero])
    have hcg0 : cascadedGain hEst Θ H v = 0 := by rw [hh0, cascadedGain_def]; simp [dotProduct]
    have hΔ' : 0 < channelGainFactor G σ0Sq hEst Θ H v := hΔ
    rw [channelGainFactor_def, hcg0, norm_zero] at hΔ'; norm_num at hΔ'
  have hRis : IsFeasibleRisPhase θ :=
    isFeasibleRisPhase_feasibleAlignedPhaseShift N θ0 dBarRis ωl0 υAoA
  have hLp := roampRisLpOptimalAngle_spec ωGrid roampSt.2.2.1 roampSt.2.2.2 hL
  let step := bsAlternatingStep BuMin BuMax FB PB Pu0 PU εuTh G σ0Sq hEst Θ H v Rk0 εk0 εkTh
  let s2 := step (step (bu0, Pb0))
  have hBs := bsAlternating_two_iterations_optimal BuMin BuMax FB PB Pu0 PU εuTh G σ0Sq
      hEst Θ H v Rk0 εk0 εkTh hDom hNum hFB hεuPos hεuLt hΔ hPB hPu0_pos hPU hInit bu0 Pb0
  have hBsIter : (buStar, PbStar) = s2 := by
    change (out.2.2.2.2.1.1, out.2.2.2.2.1.2) = step^[2] (bu0, Pb0)
    rw [Prod.mk.eta]; dsimp only [out]; rw [ptpbRun_def]
    exact bsAlternatingStep_iterate_eq_two BuMin BuMax FB PB Pu0 PU εuTh G σ0Sq hEst Θ H v
      Rk0 εk0 εkTh bu0 Pb0 hiMax
  have hbuEq : buStar = s2.1 := congrArg Prod.fst hBsIter
  have hPbEq' : PbStar = s2.2 := congrArg Prod.snd hBsIter
  have hPbEq : s2.2 = bsLayerPowerPolicy FB PB (channelGainFactor G σ0Sq hEst Θ H v) s2.1 := by
    have h2 := hBs.2.1
    exact (congrArg Prod.snd h2).trans
      (congrArg (bsLayerPowerPolicy _ _ _) (congrArg Prod.fst h2).symm)
  have hBsFull :
      step (buStar, PbStar) = (buStar, PbStar) ∧ IsFeasibleBlocklength BuMin BuMax buStar ∧
        PbStar = bsLayerPowerPolicy FB PB (channelGainFactor G σ0Sq hEst Θ H v) buStar ∧
        IsFeasiblePower PB PbStar ∧
        omegaDepApprox (shannonThreshold (codingRate FB buStar))
          (depSlopeParam buStar (codingRate FB buStar))
          (uavSnr PbStar G σ0Sq hEst Θ H v) ≤ εuTh ∧
        ∀ bu Pb, IsFeasibleBlocklength BuMin BuMax bu → IsFeasiblePower PB Pb →
          omegaDepApprox (shannonThreshold (codingRate FB bu))
            (depSlopeParam bu (codingRate FB bu))
            (uavSnr Pb G σ0Sq hEst Θ H v) ≤ εuTh →
          bsLayerObj G σ0Sq hEst Θ H v FB PB Pu0 PU εuTh Rk0 εk0 εkTh bu Pb ≤
            bsLayerObj G σ0Sq hEst Θ H v FB PB Pu0 PU εuTh Rk0 εk0 εkTh buStar PbStar := by
    rw [hbuEq, hPbEq']
    refine ⟨?_, hBs.2.2.2.1, hPbEq, hBs.2.2.2.2.1, hBs.2.2.2.2.2.1, hBs.2.2.2.2.2.2⟩
    simpa only [Prod.mk.eta] using hBs.2.2.1
  have hLoopInv : ∀ c : ℕ,
      let st := ptpbUavLoop Bmin Bmax RuStar εuStar εuTh PbStar PB PU Fk σkSq gkLSq εkTh
        tol rMax Pu0 η0 bk0 c
      IsFeasiblePower PU st.1 ∧ (∀ k, IsFeasibleBlocklength Bmin Bmax (st.2.2 k)) ∧
      (∀ k, highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (st.2.2 k)))
        (st.1 * gkLSq k / σkSq k) ≤ εkTh k) := by
    intro c
    induction c with
    | zero => exact ⟨hPu0Feas.1, hbk0, hPu0Feas.2⟩
    | succ c ih =>
      rcases ih with ⟨hPuC, hbkC, hDepC⟩
      let stC := ptpbUavLoop Bmin Bmax RuStar εuStar εuTh PbStar PB PU Fk σkSq gkLSq εkTh
        tol rMax Pu0 η0 bk0 c
      let RkC : K → ℝ := fun k ↦ codingRate (Fk k) (stC.2.2 k)
      let γC : K → ℝ := fun k ↦ shannonThreshold (RkC k)
      have hRkC : ∀ k, 0 < RkC k := fun k ↦
        codingRate_pos (hFk k) (Nat.cast_pos.mpr ((isFeasibleBlocklength_iff _ _ _).mp (hbkC k)).1)
      have hγC : ∀ k, 0 < γC k := fun k ↦ shannonThreshold_pos (hRkC k)
      let dink := uavDinkelbachRun RuStar εuStar εuTh PbStar PB PU RkC γC σkSq gkLSq εkTh
        stC.1 stC.2.1 tol rMax
      have hDinkFeas : IsFeasiblePower PU dink.1 ∧
          ∀ k, highSnrExpectedDep (γC k) (dink.1 * gkLSq k / σkSq k) ≤ εkTh k :=
        uavDinkelbachRun_feasible RuStar εuStar εuTh PbStar PB PU RkC γC σkSq gkLSq εkTh
          stC.1 stC.2.1 tol rMax hγC hσ hg hTh hPU ⟨hPuC, hDepC⟩
      have hFeasSet : ∀ k, (uavFeasibleBlocklengths Bmin Bmax (Fk k) (σkSq k) (gkLSq k)
          dink.1 (εkTh k)).Nonempty :=
        fun k ↦ ⟨stC.2.2 k, mem_uavFeasibleBlocklengths_iff.mpr ⟨hbkC k, hDinkFeas.2 k⟩⟩
      change IsFeasiblePower PU dink.1 ∧
        (∀ k, IsFeasibleBlocklength Bmin Bmax
          (bsLayerArgmax (uavBlocklengthRobotObj (Fk k) (σkSq k) (gkLSq k) dink.1 (εkTh k))
            (uavFeasibleBlocklengths Bmin Bmax (Fk k) (σkSq k) (gkLSq k) dink.1 (εkTh k)))) ∧
        (∀ k, highSnrExpectedDep (shannonThreshold (codingRate (Fk k)
          (bsLayerArgmax (uavBlocklengthRobotObj (Fk k) (σkSq k) (gkLSq k) dink.1 (εkTh k))
            (uavFeasibleBlocklengths Bmin Bmax (Fk k) (σkSq k) (gkLSq k) dink.1 (εkTh k)))))
          (dink.1 * gkLSq k / σkSq k) ≤ εkTh k)
      exact ⟨hDinkFeas.1,
        fun k ↦ (mem_uavFeasibleBlocklengths_iff.mp (bsLayerArgmax_mem _ (hFeasSet k))).1,
        fun k ↦ (mem_uavFeasibleBlocklengths_iff.mp (bsLayerArgmax_mem _ (hFeasSet k))).2⟩
  obtain ⟨c', hc'⟩ := Nat.exists_eq_succ_of_ne_zero hcMax.ne'
  have hInvCur := hLoopInv cMax
  have hPuStarFeas : IsFeasiblePower PU PuStar := hInvCur.1
  have hbkStarFeas : ∀ k, IsFeasibleBlocklength Bmin Bmax (bkStar k) ∧
      highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bkStar k)))
        (PuStar * gkLSq k / σkSq k) ≤ εkTh k := fun k ↦ ⟨hInvCur.2.1 k, hInvCur.2.2 k⟩
  have hbkStar_eq : ∀ k : K, bkStar k = bsLayerArgmax (uavObj k)
      (uavFeasibleBlocklengths Bmin Bmax (Fk k) (σkSq k) (gkLSq k) PuStar (εkTh k)) := by
    intro k; dsimp only [bkStar, uavObj, PuStar, out]; rw [ptpbRun_def, hc', Nat.succ_eq_add_one]
    dsimp only; rw [ptpbUavLoop_succ, ptpbUavStep_def]
  have hηStar_eq : ηStar = sysEnergyEfficiency RuStar (fun k ↦ codingRate (Fk k) (bkStar k))
      εuStar εuTh (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bkStar k)))
        (PuStar * gkLSq k / σkSq k)) εkTh PbStar PB PuStar PU := by
    dsimp only [ηStar, PuStar, bkStar, RuStar, εuStar, PbStar, buStar, hEst, Θ, θ, ωl0, v, out]
    rw [ptpbRun_def, hc', Nat.succ_eq_add_one]; dsimp only; rw [ptpbUavLoop_succ, ptpbUavStep_def]
  have hden : 0 < normPower PbStar PB + normPower PuStar PU := by
    rw [normPower_def, normPower_def]
    exact add_pos (div_pos ((isFeasiblePower_iff PB PbStar).mp hBsFull.2.2.2.1).1 hPB)
      (div_pos ((isFeasiblePower_iff PU PuStar).mp hPuStarFeas).1 hPU)
  have hUavOpt : ∀ b : K → ℕ,
      (∀ k, IsFeasibleBlocklength Bmin Bmax (b k) ∧
        highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (b k)))
          (PuStar * gkLSq k / σkSq k) ≤ εkTh k) →
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ uavObj k (b k)) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ uavObj k (bkStar k)) ∧
      sysEnergyEfficiency RuStar (fun k ↦ codingRate (Fk k) (b k)) εuStar εuTh
          (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (b k)))
            (PuStar * gkLSq k / σkSq k)) εkTh PbStar PB PuStar PU ≤
        sysEnergyEfficiency RuStar (fun k ↦ codingRate (Fk k) (bkStar k)) εuStar εuTh
          (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bkStar k)))
            (PuStar * gkLSq k / σkSq k)) εkTh PbStar PB PuStar PU := by
    intro b hb
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun k ↦ uavObj k (b k)) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ uavObj k (bkStar k)) := by
      refine Finset.le_inf' Finset.univ_nonempty _ (fun k hk ↦ ?_)
      refine le_trans (Finset.inf'_le (fun j ↦ uavObj j (b j)) hk) ?_
      rw [hbkStar_eq k]
      exact le_bsLayerArgmax (uavObj k) (mem_uavFeasibleBlocklengths_iff.mpr (hb k))
    refine ⟨hinf, ?_⟩
    rw [sysEnergyEfficiency_eq_add_inf_uavBlocklengthRobotObj _ _ _ _ _ _ _ _ _ _ _ _ hden,
      sysEnergyEfficiency_eq_add_inf_uavBlocklengthRobotObj _ _ _ _ _ _ _ _ _ _ _ _ hden]
    exact div_le_div_of_nonneg_right (add_le_add le_rfl hinf) hden.le
  exact ⟨hRis, hLp, hBsFull, hPuStarFeas, hηStar_eq, hbkStarFeas, hUavOpt⟩

/-- Joint Section V.A benchmark witness and optimality for Algorithm 3 (`ptpbRun` and
`ptpb_bsFeasible_and_uavBlocklengthOptimal`) with $N = P = 128$, $M = 32$, $K = 10$,
$P_B = 120$, $P_U = 0.5$, $\alpha = 10^{-5}$, $G = 10^{0.4}$, $\sigma_0^2 = 10^{-16.4}$,
$|g_k^L|^2 = 10^{-10}$, $\sigma_k^2 = 10^{-17.3}$, $F_B = F_k = 80$,
$B_u^{\min} = B^{\min} = 100$, $B_u^{\max} = B^{\max} = 1000$, $n_{\mathrm{outer}} = 1$,
$n_{\mathrm{inner}} = 1$, and default iteration caps (`ptpbDefaultMaxI = 10`,
`ptpbDefaultMaxC = 100`, `uavDinkelbachDefaultMaxIter = 50`, `uavDinkelbachDefaultTol = 1e-3`):
verifies all hypotheses of `ptpb_bsFeasible_and_uavBlocklengthOptimal` simultaneously and proves
strictly positive energy efficiency `0 < ηStar`. -/
theorem exists_ptpb_benchmark_optimal :
    let W : Matrix (Fin 128) (Fin 128) ℂ :=
      ((1 / 128 : ℝ) : ℂ) • (1 : Matrix (Fin 128) (Fin 128) ℂ)
    let y : Fin 128 → ℂ := fun _ ↦ (128 : ℂ)
    let ωGrid : Fin 128 → ℝ := fun _ ↦ 0
    let αSteps : ℕ → ℝ := fun _ ↦ 1 / 10
    let H : Matrix (Fin 128) (Fin 32) ℂ :=
      bsHapChannel ((1 / 100000 : ℝ) : ℂ) (1 / 2) (1 / 2) 0 0
    let G : ℝ := (10 : ℝ) ^ (4 / 10 : ℝ)
    let σ0Sq : ℝ := (10 : ℝ) ^ (-(164 / 10 : ℝ))
    let Fk : Fin 10 → ℝ := fun _ ↦ 80
    let σkSq : Fin 10 → ℝ := fun _ ↦ (10 : ℝ) ^ (-(173 / 10 : ℝ))
    let gkLSq : Fin 10 → ℝ := fun _ ↦ (1 / 100000 : ℝ) ^ 2
    let εkTh : Fin 10 → ℝ := fun _ ↦ 5 / 100000
    let out := ptpbRun 1 1 (1 / 2) 1 1 0 W y ωGrid αSteps (1 / 2) (1 / 2) 0 0 0
      H G σ0Sq 100 1000 100 1000 80 120 (1 / 2) (5 / 100000) Fk σkSq gkLSq εkTh
      100 120 (1 / 2) 0 (fun _ ↦ 100)
      uavDinkelbachDefaultTol ptpbDefaultMaxI ptpbDefaultMaxC uavDinkelbachDefaultMaxIter
    let hEst := out.1
    let v := out.2.1
    let θ := out.2.2.2.1
    let Θ := risPhaseMatrix θ
    let buStar := out.2.2.2.2.1.1
    let PbStar := out.2.2.2.2.1.2
    let PuStar := out.2.2.2.2.2.1
    let ηStar := out.2.2.2.2.2.2.1
    let bkStar := out.2.2.2.2.2.2.2
    IsFeasibleRisPhase θ ∧
    IsFeasibleBlocklength 100 1000 buStar ∧
    IsFeasiblePower 120 PbStar ∧
    omegaDepApprox (shannonThreshold (codingRate 80 buStar))
      (depSlopeParam buStar (codingRate 80 buStar)) (uavSnr PbStar G σ0Sq hEst Θ H v) ≤
      5 / 100000 ∧
    IsFeasiblePower (1 / 2) PuStar ∧
    (∀ k, IsFeasibleBlocklength 100 1000 (bkStar k) ∧
      highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bkStar k)))
        (PuStar * gkLSq k / σkSq k) ≤ εkTh k) ∧
    0 < ηStar := by
  intro W y ωGrid αSteps H G σ0Sq Fk σkSq gkLSq εkTh
    out hEst v θ Θ buStar PbStar PuStar ηStar bkStar
  have hA0 : offGridSteeringMatrix (1 / 2) ωGrid 0 = Matrix.of (fun _ _ ↦ (1 : ℂ)) := by
    ext m j; simp [offGridSteeringMatrix_apply, ωGrid, ulaSteeringVec_apply]
  let F0 : Matrix (Fin 128) (Fin 128) ℂ :=
    W.conjTranspose * offGridSteeringMatrix (1 / 2) ωGrid 0
  have hF0 : F0 = ((1 / 128 : ℝ) : ℂ) • Matrix.of (fun _ _ : Fin 128 ↦ (1 : ℂ)) := by
    dsimp only [F0, W]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.one_mul, hA0]
  have hF0_mul : ∀ c : ℂ, F0.mulVec (fun _ ↦ c) = fun _ ↦ c := fun c ↦ by
    ext p
    simp only [hF0, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hF0H_mul : ∀ d : ℂ, F0.conjTranspose.mulVec (fun _ ↦ d) = fun _ ↦ d := fun d ↦ by
    ext n
    simp only [hF0, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hmodB_const : ∀ (a : ℂ) {vPri : ℝ}, 0 < vPri →
      roampModuleBState (1 / 2) 1 1 0 F0 y (fun _ ↦ a) vPri =
        (bgPostMean (1 / 2) (fun _ : Fin 128 ↦ (128 : ℂ)) 0 1 1,
          bgPostVar (1 / 2) (fun _ : Fin 128 ↦ (128 : ℂ)) 0 1 1) := by
    intro a vPri hv
    rw [roampModuleBState_def]
    have hvsum : vPri + 1 ≠ 0 := by linarith
    have hvPost : lmmsePostVar 128 128 vPri 1 = vPri / (vPri + 1) := by
      rw [lmmsePostVar_def]; field_simp [hvsum]; ring
    have hvPriB : extrinsicVar (vPri / (vPri + 1)) vPri = 1 := by
      rw [hvPost.symm, extrinsicVar_lmmsePostVar (by decide) (by decide) hv one_pos]; norm_num
    have hxPriB :
        extrinsicMean (lmmsePostMean (fun _ ↦ a) vPri 1 F0 y) (fun _ ↦ a)
            (vPri / (vPri + 1)) vPri = fun _ ↦ (128 : ℂ) := by
      ext n
      rw [extrinsicMean_apply, lmmsePostMean_def, hF0_mul a]
      have hySub : y - (fun _ : Fin 128 ↦ a) = fun _ ↦ (128 : ℂ) - a := rfl
      rw [hySub, hF0H_mul, hvPriB]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul]
      have hv_c : (vPri : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
      have hvs_c : (vPri : ℂ) + 1 ≠ 0 := by exact_mod_cast hvsum
      push_cast; field_simp [hv_c, hvs_c]; ring
    dsimp only; rw [hvPost, hvPriB, hxPriB]
  let piAct : ℝ := bgActiveProb (1 / 2) (128 : ℂ) 0 1 1
  have hpi_mem : piAct ∈ Set.Ioo 0 1 :=
    bgActiveProb_mem_Ioo (by norm_num) (by norm_num) one_pos one_pos (128 : ℂ) 0
  have hpi_bounds : 1 / 2 < piAct ∧ 1 - piAct < 1 / 8192 := by
    dsimp only [piAct]; rw [bgActiveProb_def, bgPosteriorNorm_def]
    have hnorm : ‖(0 : ℂ) - 128‖ ^ 2 = (128 : ℝ) ^ 2 := by
      rw [zero_sub, norm_neg, show (128 : ℂ) = ((128 : ℝ) : ℂ) by norm_cast, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    have hexp_ge : 16386 * Real.exp (-(128 : ℝ) ^ 2) ≤ Real.exp (-(128 : ℝ) ^ 2 / 2) := by
      have hexp1 : (4097 : ℝ) ≤ Real.exp ((128 : ℝ) ^ 2 / 4) := by
        linarith [Real.add_one_le_exp ((128 : ℝ) ^ 2 / 4)]
      have hle : (16386 : ℝ) ≤ Real.exp ((128 : ℝ) ^ 2 / 2) := by
        rw [show (128 : ℝ) ^ 2 / 2 = (128 : ℝ) ^ 2 / 4 + (128 : ℝ) ^ 2 / 4 by ring, Real.exp_add]
        nlinarith
      calc 16386 * Real.exp (-(128 : ℝ) ^ 2)
          ≤ Real.exp ((128 : ℝ) ^ 2 / 2) * Real.exp (-(128 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = Real.exp (-(128 : ℝ) ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
    have hg1_pos : 0 < complexGaussianPdf 0 (128 : ℂ) 1 :=
      complexGaussianPdf_pos 0 128 (by norm_num)
    have hg_le : 8193 * complexGaussianPdf 0 (128 : ℂ) 1 ≤ complexGaussianPdf 0 (128 : ℂ) 2 := by
      rw [complexGaussianPdf_def, complexGaussianPdf_def, hnorm]
      calc 8193 * (1 / (Real.pi * 1) * Real.exp (-(128 : ℝ) ^ 2 / 1))
          = 1 / (Real.pi * 2) * (16386 * Real.exp (-(128 : ℝ) ^ 2)) := by field_simp; ring
        _ ≤ 1 / (Real.pi * 2) * Real.exp (-(128 : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    have hg2_pos : 0 < complexGaussianPdf 0 (128 : ℂ) 2 := by linarith
    have hden_pos : 0 < (1 - 1 / 2 : ℝ) * complexGaussianPdf 0 (128 : ℂ) 1 +
        1 / 2 * complexGaussianPdf 0 (128 : ℂ) 2 := by positivity
    rw [show (128 : ℂ) - 0 = 128 by norm_num, show (1 + 1 : ℝ) = 2 by norm_num]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hden_pos]; nlinarith
    · rw [one_sub_div hden_pos.ne', div_lt_div_iff₀ hden_pos (by norm_num)]; nlinarith
  have hpi_gt : 1 / 2 < piAct := hpi_bounds.1
  have hvPostB_pos : 0 < bgPostVar (1 / 2) (fun _ : Fin 128 ↦ (128 : ℂ)) 0 1 1 :=
    bgPostVar_pos (by decide) (by norm_num) (by norm_num) one_pos one_pos _ 0
  have hvPostB_lt : bgPostVar (1 / 2) (fun _ : Fin 128 ↦ (128 : ℂ)) 0 1 1 < 1 := by
    rw [bgPostVar_def]
    have hact : bgActiveMean (128 : ℂ) 0 1 1 = ((64 : ℝ) : ℂ) := by
      rw [bgActiveMean_def]; push_cast; ring
    have hnorm64 : ‖bgActiveMean (128 : ℂ) 0 1 1‖ ^ 2 = 4096 := by
      rw [hact, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
    simp_rw [show bgActiveProb (1 / 2) (128 : ℂ) 0 1 1 = piAct from rfl, hnorm64,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Nat.cast_ofNat]
    have heq : (1 / (128 : ℝ)) * (128 * (piAct * (1 * 1 / (1 + 1) + (1 - piAct) * 4096))) =
        piAct * (1 / 2 + (1 - piAct) * 4096) := by ring
    rw [heq]; nlinarith [hpi_mem.1, hpi_mem.2, hpi_bounds.2]
  have hInner1 :
      let inn := roampInnerLoop (1 / 2) 1 1 0 F0 y 1
        (roampInitXPriA 128) (roampInitVPriA (1 / 2) 1)
      (∃ cIn : ℂ, inn.1 = fun _ ↦ cIn) ∧ 0 < inn.2 := by
    rw [roampInnerLoop_succ, roampInnerLoop_zero, roampInnerStep_def,
      roampInitXPriA_def, roampInitVPriA_def]
    have hv0 : (1 / 2 : ℝ) * 1 = 1 / 2 := mul_one _
    rw [hv0]
    have hvPost0 : lmmsePostVar 128 128 (1 / 2) 1 = 1 / 3 := by rw [lmmsePostVar_def]; norm_num
    have hvPriB0 : extrinsicVar (1 / 3) (1 / 2) = 1 := by rw [extrinsicVar_def]; norm_num
    have hxPriB0 : extrinsicMean (lmmsePostMean 0 (1 / 2) 1 F0 y) 0 (1 / 3) (1 / 2) =
        fun _ ↦ (128 : ℂ) := by
      ext n
      rw [extrinsicMean_apply, lmmsePostMean_def,
        show (0 : Fin 128 → ℂ) = fun _ ↦ 0 from rfl, hF0_mul 0]
      have hySub : y - (fun _ : Fin 128 ↦ (0 : ℂ)) = fun _ ↦ (128 : ℂ) := by ext _; simp [y]
      rw [hySub, hF0H_mul, hvPriB0]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add]; push_cast; ring
    dsimp only; rw [hvPost0, hvPriB0, hxPriB0]
    refine ⟨⟨_, by ext n; simp only [extrinsicMean_apply, bgPostMean_def]; rfl⟩,
      extrinsicVar_pos hvPostB_pos hvPostB_lt⟩
  let cEst : ℝ := 128 * (piAct * 64)
  have hcEst_gt : 4096 < cEst := by dsimp only [cEst]; linarith
  have hbg128 : bgPostMean (1 / 2) (fun _ : Fin 128 ↦ (128 : ℂ)) 0 1 1 =
      fun _ ↦ ((piAct * 64 : ℝ) : ℂ) := by
    ext n; rw [bgPostMean_def, bgActiveMean_def]; dsimp only
    rw [show bgActiveProb (1 / 2) (128 : ℂ) 0 1 1 = piAct from rfl]; push_cast; ring
  let inn := roampInnerLoop (1 / 2) 1 1 0 F0 y 1
    (roampInitXPriA 128) (roampInitVPriA (1 / 2) 1)
  let modB := roampModuleBState (1 / 2) 1 1 0 F0 y inn.1 inn.2
  have hmodB_eq : modB = (fun _ ↦ ((piAct * 64 : ℝ) : ℂ),
      bgPostVar (1 / 2) (fun _ : Fin 128 ↦ (128 : ℂ)) 0 1 1) := by
    rcases hInner1 with ⟨⟨cIn, hcIn⟩, hv1_pos⟩
    dsimp only [modB, inn]; rw [hcIn, hmodB_const cIn hv1_pos, hbg128]
  have hψ0 : offGridGradVec 1 y W (1 / 2) ωGrid 0 modB.1 modB.2 = 0 := by
    ext n
    rw [offGridGradVec_def, hmodB_eq]; dsimp only
    have hω0 : ωGrid n + (0 : Fin 128 → ℝ) n = 0 := by simp [ωGrid]
    rw [hω0]
    have ha_eq : ulaSteeringVec 128 (1 / 2) 0 = fun _ ↦ (1 : ℂ) := by
      ext j; simp [ulaSteeringVec_apply]
    have haD_re : ∀ j : Fin 128, (ulaSteeringDeriv 128 (1 / 2) 0 j).re = 0 := fun j ↦ by
      simp [ulaSteeringDeriv_apply, ulaSteeringVec_apply]
    have hW_mul : ∀ z : Fin 128 → ℂ, W.mulVec z = fun j ↦ ((1 / 128 : ℝ) : ℂ) * z j := fun z ↦ by
      dsimp only [W]; rw [Matrix.smul_mulVec, Matrix.one_mulVec]; ext j; simp
    have hWH : W.conjTranspose = W := by
      dsimp only [W]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal]
    have hWH_mul : ∀ z : Fin 128 → ℂ,
        W.conjTranspose.mulVec z = fun j ↦ ((1 / 128 : ℝ) : ℂ) * z j := fun z ↦ by
      rw [hWH, hW_mul]
    have hWW_mul : W * W.conjTranspose =
        (((1 / 128 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 128) (Fin 128) ℂ) := by
      rw [hWH]; dsimp only [W]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, ← smul_assoc, smul_eq_mul]
      congr 1; push_cast; ring
    have hWW_im : ∀ j : Fin 128,
        ((W * W.conjTranspose).mulVec (ulaSteeringVec 128 (1 / 2) 0) j).im = 0 := fun j ↦ by
      rw [hWW_mul, Matrix.smul_mulVec, Matrix.one_mulVec, ha_eq]
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, Complex.ofReal_im]
    have hφ2_im : ∀ j : Fin 128,
        (W.mulVec (offGridGradPhi2 1 ((piAct * 64 : ℝ) : ℂ)
          (offGridResidualVec y W (1 / 2) ωGrid 0
            (fun _ ↦ ((piAct * 64 : ℝ) : ℂ)) n)) j).im = 0 := fun j ↦ by
      rw [hW_mul, offGridGradPhi2_def]
      have hres_im : (offGridResidualVec y W (1 / 2) ωGrid 0
          (fun _ ↦ ((piAct * 64 : ℝ) : ℂ)) n j).im = 0 := by
        rw [offGridResidualVec_def, hWH_mul, Pi.sub_apply]
        have him_sum :
            ((∑ i ∈ Finset.univ.erase n, ((piAct * 64 : ℝ) : ℂ) •
              ulaSteeringVec 128 (1 / 2) (ωGrid i + (0 : Fin 128 → ℝ) i)) j).im = 0 := by
          rw [Finset.sum_apply, Complex.im_sum]
          exact Finset.sum_eq_zero fun i _ ↦ by
            simp only [ωGrid, Pi.zero_apply, add_zero, ha_eq, Pi.smul_apply, smul_eq_mul,
              mul_one, Complex.ofReal_im]
        have hy_im : (y j).im = 0 := by dsimp only [y]; norm_num
        rw [Complex.sub_im, hy_im, Complex.mul_im, Complex.ofReal_im, him_sum]; ring
      simp only [Pi.smul_apply, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      rw [Complex.mul_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_im, hres_im]; ring
    have hdot_zero : ∀ z : Fin 128 → ℂ, (∀ j, (z j).im = 0) →
        (dotProduct (star (ulaSteeringDeriv 128 (1 / 2) 0)) z).re = 0 := fun z hz ↦ by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [haD_re j, hz j]; ring
    rw [hdot_zero _ hWW_im, hdot_zero _ hφ2_im]; simp
  let xBm : Fin 128 → ℂ := fun _ ↦ ((piAct * 64 : ℝ) : ℂ)
  have hroamp_st : roampOuterLoop (1 / 2) 1 1 0 W y (1 / 2) ωGrid 1 αSteps 1 =
      (inn.1, inn.2, 0, xBm) := by
    rw [roampOuterLoop_succ, roampOuterLoop_zero, roampOuterStep_def, roampInitΔφ_def]
    dsimp only
    change (inn.1, inn.2, offGridGradAscentUpdate 0 (αSteps 0)
      (offGridGradVec 1 y W (1 / 2) ωGrid 0 modB.1 modB.2), modB.1) = (inn.1, inn.2, 0, xBm)
    rw [hψ0, show offGridGradAscentUpdate (0 : Fin 128 → ℝ) (αSteps 0) 0 = 0 by
      ext j; simp [offGridGradAscentUpdate_apply], hmodB_eq]
  have hωl0 : roampRisLpOptimalAngle ωGrid 0 xBm = 0 := by
    have hxBm_ne : ∀ n : Fin 128, xBm n ≠ 0 := fun _ ↦ by
      simp only [xBm, ne_eq, Complex.ofReal_eq_zero]; linarith
    have hsupp : roampActiveSupport xBm = Finset.univ := by
      ext n; simp [roampActiveSupport, hxBm_ne n]
    have hL : 0 < roampActivePathCount xBm := by
      rw [roampActivePathCount, hsupp, Finset.card_univ, Fintype.card_fin]; decide
    have hω_zero : roampActiveAngles ωGrid 0 xBm = 0 := by ext l; simp [roampActiveAngles, ωGrid]
    have hopt := (roampRisLpOptimalAngle_spec ωGrid 0 xBm hL).2 0 0 (by
      rw [isRisLpFeasible_iff]; intro _; simp [hω_zero])
    rw [hω_zero, risLpObjective_def, risLpObjective_def] at hopt
    simp only [Pi.zero_apply, Real.cos_zero, Complex.ofReal_one, mul_one, mul_zero,
      Finset.sum_const_zero] at hopt
    have hterm := Finset.single_le_sum (f := fun l : Fin (roampActivePathCount xBm) ↦
      ‖roampActiveGains xBm l‖ * |0 - roampRisLpOptimalAngle ωGrid 0 xBm|)
      (fun _ _ ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _)) (Finset.mem_univ ⟨0, hL⟩)
    have hle0 : ‖roampActiveGains xBm ⟨0, hL⟩‖ * |0 - roampRisLpOptimalAngle ωGrid 0 xBm| ≤ 0 :=
      le_trans hterm hopt
    have hnorm_pos : 0 < ‖roampActiveGains xBm ⟨0, hL⟩‖ :=
      norm_pos_iff.mpr (hxBm_ne ((roampActiveSupport xBm).orderIsoOfFin rfl ⟨0, hL⟩).1)
    have habs0 : |0 - roampRisLpOptimalAngle ωGrid 0 xBm| ≤ 0 :=
      nonpos_of_mul_nonpos_right hle0 hnorm_pos
    simpa [abs_nonpos_iff, sub_eq_zero] using habs0
  have hhEst : ∀ m : Fin 128, hEst m = (cEst : ℂ) := fun m ↦ by
    dsimp only [hEst, out]; rw [ptpbRun_def, hroamp_st]; dsimp only
    simp only [offGridChannelVec_apply, ωGrid, Pi.zero_apply, add_zero, ulaSteeringVec_apply,
      Real.sin_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul, xBm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [cEst]; push_cast; ring
  have hθ0 : θ = 0 := by
    ext n; dsimp only [θ, out]; rw [ptpbRun_def, hroamp_st]; dsimp only; rw [hωl0]
    simp [feasibleAlignedPhaseShift_def, alignedPhaseShift_def, wrapPhaseTwoPi_def]
  have hΘ1 : Θ = 1 := by dsimp only [Θ]; rw [hθ0, risPhaseMatrix_def]; simp
  have hgain : cascadedGain hEst Θ H v = ((128 * cEst * Real.sqrt 32 / 100000 : ℝ) : ℂ) := by
    rw [cascadedGain_def, hΘ1, Matrix.one_mulVec, dotProduct]
    have hv_val : ∀ m : Fin 32, v m = ((Real.sqrt 32)⁻¹ : ℂ) := fun m ↦ by
      dsimp only [v, out]; rw [ptpbRun_def, mrtPrecoder_def]; simp [ulaSteeringVec_apply]
    have hHv : ∀ n : Fin 128, H.mulVec v n = ((Real.sqrt 32 / 100000 : ℝ) : ℂ) := fun n ↦ by
      rw [Matrix.mulVec, dotProduct]
      simp_rw [H, bsHapChannel_apply, ulaSteeringVec_apply, hv_val]
      simp only [Real.sin_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
        mul_one, star_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hne : (Real.sqrt 32 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq : ((32 : ℕ) : ℂ) = (Real.sqrt 32 : ℂ) * (Real.sqrt 32 : ℂ) := by
        exact_mod_cast (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 32)).symm
      rw [hsq]; field_simp [hne]; push_cast; ring
    simp only [hHv, hhEst, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hgain_sq : ‖cascadedGain hEst Θ H v‖ ^ 2 = (128 * cEst / 100000 : ℝ) ^ 2 * 32 := by
    rw [hgain, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show 128 * cEst * Real.sqrt 32 / 100000 = (128 * cEst / 100000) * Real.sqrt 32 by ring,
      mul_pow, Real.sq_sqrt (by norm_num)]
  have hG_ge : (1 : ℝ) ≤ G := by
    dsimp only [G]
    simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) ≤ 4 / 10)
  have hσ0_pos : 0 < σ0Sq := by dsimp only [σ0Sq]; positivity
  have hσ0_le : σ0Sq ≤ (10 : ℝ) ^ (-16 : ℝ) := by
    dsimp only [σ0Sq]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hΔ : 0 < channelGainFactor G σ0Sq hEst Θ H v := by
    rw [channelGainFactor_def, hgain_sq]; positivity
  have hsnr15 : 15 ≤ uavSnr 120 G σ0Sq hEst Θ H v := by
    rw [uavSnr_def, hgain_sq]
    have hc_big : (8 / 100000 : ℝ) ^ 2 ≤ cEst ^ 2 := by nlinarith
    have hlow : (15 : ℝ) ≤ 120 * 1 * ((128 * (8 / 100000) / 100000 : ℝ) ^ 2 * 32) /
        (10 : ℝ) ^ (-16 : ℝ) := by
      rw [show (10 : ℝ) ^ (-16 : ℝ) = (10 : ℝ) ^ (-16 : ℤ) by norm_cast]; norm_num
    have hstep1 : 120 * 1 * ((128 * (8 / 100000) / 100000 : ℝ) ^ 2 * 32) / (10 : ℝ) ^ (-16 : ℝ) ≤
        120 * G * ((128 * cEst / 100000 : ℝ) ^ 2 * 32) / (10 : ℝ) ^ (-16 : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsq_le : (128 * (8 / 100000) / 100000 : ℝ) ^ 2 * 32 ≤
          (128 * cEst / 100000 : ℝ) ^ 2 * 32 := by nlinarith
      nlinarith
    have hstep2 : 120 * G * ((128 * cEst / 100000 : ℝ) ^ 2 * 32) / (10 : ℝ) ^ (-16 : ℝ) ≤
        120 * G * ((128 * cEst / 100000 : ℝ) ^ 2 * 32) / σ0Sq :=
      div_le_div_of_nonneg_left (by positivity) hσ0_pos hσ0_le
    linarith
  have h100_uav : omegaDepApprox (shannonThreshold (codingRate 80 ((100 : ℕ) : ℝ)))
      (depSlopeParam ((100 : ℕ) : ℝ) (codingRate 80 ((100 : ℕ) : ℝ)))
      (uavSnr 120 G σ0Sq hEst Θ H v) ≤ 5 / 100000 := by
    have hRu : codingRate 80 100 = 4 / 5 := by rw [codingRate_def]; norm_num
    have hγ_lt : shannonThreshold (codingRate 80 100) < 1 := by
      rw [hRu, shannonThreshold_def]
      have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (4 / 5 : ℝ) < 1)
      rw [Real.rpow_one] at hlt; linarith
    have hχ_gt : 1 < depSlopeParam 100 (codingRate 80 100) := by
      rw [hRu, depSlopeParam_def]
      have hpi : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
      have hdiv9 : 9 < (100 : ℝ) / (2 * Real.pi) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
      have hsqrt3 : 3 < Real.sqrt (100 / (2 * Real.pi)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), show (3 : ℝ) ^ 2 = 9 by norm_num]
        exact Real.sqrt_lt_sqrt (by norm_num) hdiv9
      have h2gt : (1 : ℝ) < (2 : ℝ) ^ (2 * (4 / 5 : ℝ)) :=
        Real.one_lt_rpow (by norm_num) (by norm_num)
      have h2lt : (2 : ℝ) ^ (2 * (4 / 5 : ℝ)) < 4 := by
        have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          (by norm_num : 2 * (4 / 5 : ℝ) < 2)
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hlt; linarith
      have hsub_pos : 0 < (2 : ℝ) ^ (2 * (4 / 5 : ℝ)) - 1 := by linarith
      have hsqrt_lt3 : Real.sqrt ((2 : ℝ) ^ (2 * (4 / 5 : ℝ)) - 1) < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith
      have hinv_gt : (1 / 3 : ℝ) < ((2 : ℝ) ^ (2 * (4 / 5 : ℝ)) - 1) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hsub_pos.le, ← Real.sqrt_eq_rpow, ← one_div]
        exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hsub_pos) hsqrt_lt3
      nlinarith
    have hχ_pos : 0 < depSlopeParam 100 (codingRate 80 100) := by linarith
    have hup : snrUp (shannonThreshold (codingRate 80 100))
        (depSlopeParam 100 (codingRate 80 100)) < 2 := by
      rw [snrUp_def]
      have h1 : 1 / depSlopeParam 100 (codingRate 80 100) < 1 := div_lt_one hχ_pos |>.mpr hχ_gt
      linarith
    have homega0 : omegaDepApprox (shannonThreshold (codingRate 80 100))
        (depSlopeParam 100 (codingRate 80 100)) (uavSnr 120 G σ0Sq hEst Θ H v) = 0 :=
      omegaDepApprox_of_snrUp_le hχ_pos (by linarith)
    simpa only [Nat.cast_ofNat, homega0] using (by norm_num : (0 : ℝ) ≤ 5 / 100000)
  have h100_feas : IsFeasibleBlocklength 100 1000 100 := by rw [isFeasibleBlocklength_iff]; decide
  have hPb120 : IsFeasiblePower 120 120 := by rw [isFeasiblePower_iff]; norm_num
  have hPu05 : IsFeasiblePower (1 / 2) (1 / 2) := by rw [isFeasiblePower_iff]; norm_num
  have hDep100 : ∀ k : Fin 10,
      highSnrExpectedDep (shannonThreshold (codingRate (Fk k) 100))
        ((1 / 2 : ℝ) * gkLSq k / σkSq k) ≤ εkTh k := fun k ↦ by
    simpa only [Fk, gkLSq, σkSq, εkTh, Nat.cast_ofNat] using
      benchmark_highSnrDep_lt.le.trans (by norm_num)
  have hDom : ∀ bu : ℕ, IsFeasibleBlocklength 100 1000 bu → ∀ k : Fin 10,
      case2ConstTerm (codingRate 80 bu) (shannonThreshold (codingRate 80 bu))
          (depSlopeParam bu (codingRate 80 bu)) (5 / 100000) (codingRate (Fk k) 100)
          (normDep (highSnrExpectedDep (shannonThreshold (codingRate (Fk k) 100))
            ((1 / 2 : ℝ) * gkLSq k / σkSq k)) (εkTh k)) ≤
        case2SlopeTerm (codingRate 80 bu) (depSlopeParam bu (codingRate 80 bu))
          (channelGainFactor G σ0Sq hEst Θ H v) (5 / 100000) * 120 * normPower (1 / 2) (1 / 2) := by
    intro bu hbu k
    have hbu0 : (0 : ℝ) < (bu : ℝ) :=
      Nat.cast_pos.mpr ((isFeasibleBlocklength_iff _ _ _).mp hbu).1
    have hRu : 0 < codingRate 80 bu := codingRate_pos (by norm_num) hbu0
    have hχ : 0 < depSlopeParam bu (codingRate 80 bu) := depSlopeParam_pos hbu0 hRu
    have hneg : case2ConstTerm (codingRate 80 bu) (shannonThreshold (codingRate 80 bu))
        (depSlopeParam bu (codingRate 80 bu)) (5 / 100000) (codingRate 80 100)
        (normDep (highSnrExpectedDep (shannonThreshold (codingRate (Fk k) 100))
          ((1 / 2 : ℝ) * gkLSq k / σkSq k)) (εkTh k)) < 0 := by
      refine benchmark_case2ConstTerm_neg hbu h100_feas ?_ (by dsimp only [εkTh]; norm_num)
      rw [highSnrExpectedDep_def]
      have hσk : 0 < σkSq k := by dsimp only [σkSq]; positivity
      have hgk : 0 ≤ gkLSq k := by dsimp only [gkLSq]; positivity
      have hγk : 0 ≤ shannonThreshold (codingRate (Fk k) 100) :=
        (shannonThreshold_pos (codingRate_pos (by dsimp only [Fk]; norm_num) (by norm_num))).le
      positivity
    have hrhs : 0 ≤ case2SlopeTerm (codingRate 80 bu) (depSlopeParam bu (codingRate 80 bu))
        (channelGainFactor G σ0Sq hEst Θ H v) (5 / 100000) * 120 *
        normPower (1 / 2) (1 / 2) := by rw [case2SlopeTerm_def, normPower_def]; positivity
    exact le_trans (by simpa [Fk, Nat.cast_ofNat] using hneg.le) hrhs
  have hNum : ∀ bu : ℕ, IsFeasibleBlocklength 100 1000 bu → ∀ k : Fin 10,
      0 ≤ codingRate 80 bu + codingRate (Fk k) 100 *
        (1 - normDep (highSnrExpectedDep (shannonThreshold (codingRate (Fk k) 100))
          ((1 / 2 : ℝ) * gkLSq k / σkSq k)) (εkTh k)) := by
    intro bu hbu k
    have hbuPos : (0 : ℝ) < (bu : ℝ) :=
      Nat.cast_pos.mpr ((isFeasibleBlocklength_iff _ _ _).mp hbu).1
    have hR : 0 ≤ codingRate 80 bu := (codingRate_pos (by norm_num) hbuPos).le
    have hRk : 0 ≤ codingRate (Fk k) ((100 : ℕ) : ℝ) := by
      dsimp only [Fk]; rw [codingRate_def]; norm_num
    have hnd : normDep (highSnrExpectedDep (shannonThreshold (codingRate (Fk k) ((100 : ℕ) : ℝ)))
        ((1 / 2 : ℝ) * gkLSq k / σkSq k)) (εkTh k) ≤ 1 := by
      rw [normDep_def, div_le_one (by dsimp only [εkTh]; norm_num)]
      simpa only [Nat.cast_ofNat] using hDep100 k
    have hsub : 0 ≤ 1 - normDep (highSnrExpectedDep
        (shannonThreshold (codingRate (Fk k) ((100 : ℕ) : ℝ)))
        ((1 / 2 : ℝ) * gkLSq k / σkSq k)) (εkTh k) := sub_nonneg.mpr hnd
    linarith [mul_nonneg hRk hsub]
  have hFk_pos : ∀ k : Fin 10, 0 < Fk k := fun _ ↦ by dsimp only [Fk]; norm_num
  have hσ_pos : ∀ k : Fin 10, 0 < σkSq k := fun _ ↦ by dsimp only [σkSq]; positivity
  have hg_pos : ∀ k : Fin 10, 0 < gkLSq k := fun _ ↦ by dsimp only [gkLSq]; positivity
  have hTh_pos : ∀ k : Fin 10, 0 < εkTh k := fun _ ↦ by dsimp only [εkTh]; norm_num
  rcases ptpb_bsFeasible_and_uavBlocklengthOptimal 1 1 (1 / 2) 1 1 0 W y ωGrid αSteps
      (1 / 2) (1 / 2) 0 0 0 H G σ0Sq 100 1000 100 1000 80 120 (1 / 2) (5 / 100000)
      Fk σkSq gkLSq εkTh 100 120 (1 / 2) 0 (fun _ ↦ 100)
      uavDinkelbachDefaultTol ptpbDefaultMaxI ptpbDefaultMaxC uavDinkelbachDefaultMaxIter
      (by rw [ptpbDefaultMaxI_def]; decide) (by rw [ptpbDefaultMaxC_def]; decide)
      hFk_pos hσ_pos hg_pos hTh_pos hDom hNum (by norm_num) (by norm_num) (by norm_num) hΔ
      (by norm_num) (by norm_num) (by norm_num) ⟨100, 120, h100_feas, hPb120, h100_uav⟩
      (fun _ ↦ h100_feas) ⟨hPu05, hDep100⟩ with
    ⟨hRis, _, ⟨_, hBuFeas, _, hPbFeas, hBsDep, _⟩, hPuFeas, _, hbkFeas, _⟩
  have hηPos : 0 < ηStar := by
    let RuStar := codingRate 80 buStar
    let εuStar := omegaDepApprox (shannonThreshold RuStar) (depSlopeParam buStar RuStar)
      (uavSnr PbStar G σ0Sq hEst Θ H v)
    let Rk0 : Fin 10 → ℝ := fun k ↦ codingRate (Fk k) 100
    let γ0 : Fin 10 → ℝ := fun k ↦ shannonThreshold (Rk0 k)
    have hRk0_pos : ∀ k, 0 < Rk0 k := fun k ↦ by dsimp only [Rk0, Fk]; rw [codingRate_def]; norm_num
    have hγ0_pos : ∀ k, 0 < γ0 k := fun k ↦ shannonThreshold_pos (hRk0_pos k)
    have hPbStar_pos : 0 < PbStar := ((isFeasiblePower_iff 120 PbStar).mp hPbFeas).1
    have hEE0_pos : 0 < sysEnergyEfficiency RuStar Rk0 εuStar (5 / 100000)
        (fun k ↦ highSnrExpectedDep (γ0 k) ((1 / 2 : ℝ) * gkLSq k / σkSq k))
        εkTh PbStar 120 (1 / 2) (1 / 2) := by
      rw [sysEnergyEfficiency_def, Finset.lt_inf'_iff]
      intro k _
      rw [robotEnergyEfficiency_def, normDep_def, normDep_def, normPower_def, normPower_def]
      have hbuPos : (0 : ℝ) < (buStar : ℝ) :=
        Nat.cast_pos.mpr ((isFeasibleBlocklength_iff _ _ _).mp hBuFeas).1
      have hTerm1 : 0 ≤ RuStar * (1 - εuStar / (5 / 100000)) :=
        mul_nonneg (codingRate_pos (by norm_num) hbuPos).le
          (sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hBsDep))
      have hnd_k :
          highSnrExpectedDep (γ0 k) ((1 / 2 : ℝ) * gkLSq k / σkSq k) / εkTh k < 1 / 125 := by
        rw [div_lt_iff₀ (hTh_pos k)]
        simpa only [Rk0, γ0, Fk, gkLSq, σkSq, εkTh, Nat.cast_ofNat] using benchmark_highSnrDep_lt
      have hRk0_val : Rk0 k = 4 / 5 := by dsimp only [Rk0, Fk]; rw [codingRate_def]; norm_num
      have hTerm2 : 0 < Rk0 k * (1 - highSnrExpectedDep (γ0 k)
          ((1 / 2 : ℝ) * gkLSq k / σkSq k) / εkTh k) := by rw [hRk0_val]; nlinarith
      exact div_pos (by linarith) (by positivity)
    let loop := ptpbUavLoop 100 1000 RuStar εuStar (5 / 100000) PbStar 120 (1 / 2)
      Fk σkSq gkLSq εkTh uavDinkelbachDefaultTol uavDinkelbachDefaultMaxIter
      (1 / 2) 0 (fun _ ↦ 100)
    have hLoopMono := monotone_ptpbUavLoop 100 1000 Fk σkSq gkLSq εkTh
      uavDinkelbachDefaultTol uavDinkelbachDefaultMaxIter (1 / 2) 0 (fun _ ↦ 100)
      hFk_pos hσ_pos hg_pos hTh_pos hPbStar_pos.le (by norm_num) (by norm_num)
      ⟨hPu05, fun _ ↦ h100_feas, hDep100⟩ hEE0_pos.le
    have hDinkMono := monotone_uavDinkelbachIter Rk0 γ0 σkSq gkLSq εkTh (1 / 2) 0
      hRk0_pos hγ0_pos hσ_pos hg_pos hTh_pos hPbStar_pos.le (by norm_num) (by norm_num)
      ⟨hPu05, hDep100⟩ hEE0_pos.le
    have hGt1 := uavDinkelbachIter_one_gt_of_lt Rk0 γ0 σkSq gkLSq εkTh (1 / 2) 0
      hγ0_pos hσ_pos hg_pos hTh_pos hPbStar_pos.le (by norm_num) (by norm_num)
      ⟨hPu05, hDep100⟩ hEE0_pos
    rcases uavDinkelbachRun_eq_iter RuStar εuStar (5 / 100000) PbStar 120 (1 / 2)
        Rk0 γ0 σkSq gkLSq εkTh (1 / 2) 0 uavDinkelbachDefaultTol
        (by rw [uavDinkelbachDefaultMaxIter_def]; decide : 0 < uavDinkelbachDefaultMaxIter)
        with ⟨kD, hkD1, _, hkD⟩
    let dink := uavDinkelbachRun RuStar εuStar (5 / 100000) PbStar 120 (1 / 2)
      Rk0 γ0 σkSq gkLSq εkTh (1 / 2) 0 uavDinkelbachDefaultTol uavDinkelbachDefaultMaxIter
    have hdink_pos : 0 < dink.2.1 := by
      dsimp only [dink]; rw [hkD]; exact lt_of_lt_of_le hGt1 (hDinkMono.2 hkD1)
    have hdink_le_obj : dink.2.1 ≤ sysEnergyEfficiency RuStar Rk0 εuStar (5 / 100000)
        (fun k ↦ highSnrExpectedDep (γ0 k) (dink.1 * gkLSq k / σkSq k))
        εkTh PbStar 120 dink.1 (1 / 2) := by dsimp only [dink]; rw [hkD]; exact (hDinkMono.1 kD).2.1
    have hdink_feas : IsFeasiblePower (1 / 2) dink.1 ∧
        ∀ k, highSnrExpectedDep (γ0 k) (dink.1 * gkLSq k / σkSq k) ≤ εkTh k := by
      dsimp only [dink]; rw [hkD]; exact (hDinkMono.1 kD).1
    have hden1 : 0 < normPower PbStar 120 + normPower dink.1 (1 / 2) := by
      rw [normPower_def, normPower_def]
      exact add_pos (div_pos hPbStar_pos (by norm_num))
        (div_pos ((isFeasiblePower_iff (1 / 2) dink.1).mp hdink_feas.1).1 (by norm_num))
    let bk1 : Fin 10 → ℕ := fun k ↦
      bsLayerArgmax (uavBlocklengthRobotObj (Fk k) (σkSq k) (gkLSq k) dink.1 (εkTh k))
        (uavFeasibleBlocklengths 100 1000 (Fk k) (σkSq k) (gkLSq k) dink.1 (εkTh k))
    have hinf_le : Finset.univ.inf' Finset.univ_nonempty
          (fun k ↦ uavBlocklengthRobotObj (Fk k) (σkSq k) (gkLSq k) dink.1 (εkTh k) 100) ≤
        Finset.univ.inf' Finset.univ_nonempty
          (fun k ↦ uavBlocklengthRobotObj (Fk k) (σkSq k) (gkLSq k) dink.1 (εkTh k) (bk1 k)) := by
      refine Finset.le_inf' Finset.univ_nonempty _ (fun k hk ↦ ?_)
      exact le_trans (Finset.inf'_le _ hk)
        (le_bsLayerArgmax _ (mem_uavFeasibleBlocklengths_iff.mpr ⟨h100_feas, hdink_feas.2 k⟩))
    have hobj_le_loop1 : sysEnergyEfficiency RuStar Rk0 εuStar (5 / 100000)
          (fun k ↦ highSnrExpectedDep (γ0 k) (dink.1 * gkLSq k / σkSq k))
          εkTh PbStar 120 dink.1 (1 / 2) ≤ (loop 1).2.1 := by
      change sysEnergyEfficiency RuStar (fun k ↦ codingRate (Fk k) ((100 : ℕ) : ℝ))
          εuStar (5 / 100000)
          (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) ((100 : ℕ) : ℝ)))
            (dink.1 * gkLSq k / σkSq k)) εkTh PbStar 120 dink.1 (1 / 2) ≤
        sysEnergyEfficiency RuStar (fun k ↦ codingRate (Fk k) (bk1 k)) εuStar (5 / 100000)
          (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bk1 k)))
            (dink.1 * gkLSq k / σkSq k)) εkTh PbStar 120 dink.1 (1 / 2)
      rw [sysEnergyEfficiency_eq_add_inf_uavBlocklengthRobotObj _ _ _ _ _ _ _ _ _ _ _ _ hden1,
        sysEnergyEfficiency_eq_add_inf_uavBlocklengthRobotObj _ _ _ _ _ _ _ _ _ _ _ _ hden1]
      exact div_le_div_of_nonneg_right (add_le_add le_rfl hinf_le) hden1.le
    have hloop1_pos : 0 < (loop 1).2.1 :=
      lt_of_lt_of_le hdink_pos (le_trans hdink_le_obj hobj_le_loop1)
    have hloop_le : (loop 1).2.1 ≤ (loop ptpbDefaultMaxC).2.1 :=
      hLoopMono.2 (by rw [ptpbDefaultMaxC_def]; decide)
    have hη_eq : (loop ptpbDefaultMaxC).2.1 = ηStar := by
      dsimp only [loop, RuStar, εuStar, ηStar, PbStar, buStar, hEst, Θ, θ, v, out]; rw [ptpbRun_def]
    exact hη_eq ▸ lt_of_lt_of_le hloop1_pos hloop_le
  exact ⟨hRis, hBuFeas, hPbFeas, hBsDep, hPuFeas, hbkFeas, hηPos⟩

/-! ### Section IV.C & Appendix F: Algorithm Computational Complexity -/

/-- Worst-case per-run arithmetic complexity count $I_c^{\max}(P N^2 + P N + N)$ of the R-OAMP
channel estimation module. -/
@[nolint defsWithUnderscore]
def rOampComplexity (IcMax P N : ℕ) : ℕ := IcMax * (P * N ^ 2 + P * N + N)

/-- Definitional unfolding of `rOampComplexity`. -/
theorem rOampComplexity_def (IcMax P N : ℕ) :
    rOampComplexity IcMax P N = IcMax * (P * N ^ 2 + P * N + N) := by rfl

/-- For positive iteration cap $I_c^{\max} > 0$ and positive RIS size $N > 0$, `rOampComplexity` is
strictly positive. -/
theorem rOampComplexity_pos {IcMax P N : ℕ} (hIc : 0 < IcMax) (hN : 0 < N) :
    0 < rOampComplexity IcMax P N := by
  rw [rOampComplexity_def]; exact Nat.mul_pos hIc (by omega)

/-- `rOampComplexity` is monotone in all three parameters $(I_c^{\max}, P, N)$. -/
theorem rOampComplexity_mono {Ic1 Ic2 P1 P2 N1 N2 : ℕ}
    (hIc : Ic1 ≤ Ic2) (hP : P1 ≤ P2) (hN : N1 ≤ N2) :
    rOampComplexity Ic1 P1 N1 ≤ rOampComplexity Ic2 P2 N2 := by
  rw [rOampComplexity_def, rOampComplexity_def]
  exact Nat.mul_le_mul hIc (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul hP (Nat.pow_le_pow_left hN 2)) (Nat.mul_le_mul hP hN)) hN)

/-- Interior-point complexity term $(1 + L)^{3.5}$ of the RIS phase shift linear programming
relaxation for $L$ multipath components. -/
@[nolint defsWithUnderscore]
noncomputable def risLpComplexity (L : ℝ) : ℝ := (1 + L) ^ (3.5 : ℝ)

/-- Definitional unfolding of `risLpComplexity`. -/
theorem risLpComplexity_def (L : ℝ) : risLpComplexity L = (1 + L) ^ (3.5 : ℝ) := by rfl

/-- For $L \ge 0$, `risLpComplexity L` is strictly positive. -/
theorem risLpComplexity_pos {L : ℝ} (hL : 0 ≤ L) : 0 < risLpComplexity L := by
  rw [risLpComplexity_def]; exact Real.rpow_pos_of_pos (by linarith) _

/-- `risLpComplexity` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_risLpComplexity : StrictMonoOn risLpComplexity (Set.Ici 0) := by
  intro L1 h1 L2 _h2 h12
  rw [Set.mem_Ici] at h1; rw [risLpComplexity_def, risLpComplexity_def]
  exact Real.rpow_lt_rpow (by linarith) (by linarith) (by norm_num)

/-- Worst-case complexity count
$I_{\max}((B_u^{\max} - B_u^{\min}) S_1 + \lfloor \log_2(B_u^{\max} - B_u^{\min}) \rfloor)$
of the BS-layer optimization module. -/
@[nolint defsWithUnderscore]
def bsLayerComplexity (Imax BuMin BuMax S1 : ℕ) : ℕ :=
  Imax * ((BuMax - BuMin) * S1 + Nat.log2 (BuMax - BuMin))

/-- Definitional unfolding of `bsLayerComplexity`. -/
theorem bsLayerComplexity_def (Imax BuMin BuMax S1 : ℕ) :
    bsLayerComplexity Imax BuMin BuMax S1 =
      Imax * ((BuMax - BuMin) * S1 + Nat.log2 (BuMax - BuMin)) := by rfl

/-- When $I_{\max} > 0$, $B_u^{\min} < B_u^{\max}$, and $S_1 > 0$, `bsLayerComplexity` is strictly
positive. -/
theorem bsLayerComplexity_pos {Imax BuMin BuMax S1 : ℕ}
    (hI : 0 < Imax) (hB : BuMin < BuMax) (hS : 0 < S1) :
    0 < bsLayerComplexity Imax BuMin BuMax S1 := by
  rw [bsLayerComplexity_def]
  exact Nat.mul_pos hI (Nat.add_pos_left (Nat.mul_pos (Nat.sub_pos_of_lt hB) hS) _)

/-- `bsLayerComplexity` is monotone in the iteration cap $I_{\max}$ and evaluation cost $S_1$. -/
theorem bsLayerComplexity_mono {I1 I2 BuMin BuMax S1 S2 : ℕ} (hI : I1 ≤ I2) (hS : S1 ≤ S2) :
    bsLayerComplexity I1 BuMin BuMax S1 ≤ bsLayerComplexity I2 BuMin BuMax S2 := by
  rw [bsLayerComplexity_def, bsLayerComplexity_def]
  exact Nat.mul_le_mul hI (Nat.add_le_add_right (Nat.mul_le_mul_left _ hS) _)

/-- Worst-case complexity expression
$c_{\max}(r_{\max} 2^{3.5} + (B^{\max} - B^{\min}) S_2 +
\lfloor \log_2(B^{\max} - B^{\min}) \rfloor)$ of the UAV-layer optimization module. -/
@[nolint defsWithUnderscore]
noncomputable def uavLayerComplexity (cMax rMax Bmin Bmax S2 : ℕ) : ℝ :=
  (cMax : ℝ) * ((rMax : ℝ) * (2 : ℝ) ^ (3.5 : ℝ) +
    ((Bmax - Bmin) * S2 + Nat.log2 (Bmax - Bmin) : ℕ))

/-- Definitional unfolding of `uavLayerComplexity`. -/
theorem uavLayerComplexity_def (cMax rMax Bmin Bmax S2 : ℕ) :
    uavLayerComplexity cMax rMax Bmin Bmax S2 = (cMax : ℝ) * ((rMax : ℝ) * (2 : ℝ) ^ (3.5 : ℝ) +
      ((Bmax - Bmin) * S2 + Nat.log2 (Bmax - Bmin) : ℕ)) := by rfl

/-- For positive outer iteration limit $c_{\max} > 0$ and inner Dinkelbach iteration limit
$r_{\max} > 0$, `uavLayerComplexity` is strictly positive. -/
theorem uavLayerComplexity_pos {cMax rMax Bmin Bmax S2 : ℕ} (hc : 0 < cMax) (hr : 0 < rMax) :
    0 < uavLayerComplexity cMax rMax Bmin Bmax S2 := by
  rw [uavLayerComplexity_def]
  have hc' : (0 : ℝ) < (cMax : ℝ) := Nat.cast_pos.mpr hc
  have hr' : (0 : ℝ) < (rMax : ℝ) := Nat.cast_pos.mpr hr
  positivity

/-- Total worst-case complexity expression $f_1 + (1 + L)^{3.5} + I_{\max} f_2 + f_3$ of the joint
PTPB resource optimization algorithm. -/
@[nolint defsWithUnderscore]
noncomputable def ptpbTotalComplexity
    (IcMax P N : ℕ) (L : ℝ) (Imax BuMin BuMax S1 cMax rMax Bmin Bmax S2 : ℕ) : ℝ :=
  (rOampComplexity IcMax P N : ℝ) + risLpComplexity L +
    (bsLayerComplexity Imax BuMin BuMax S1 : ℝ) + uavLayerComplexity cMax rMax Bmin Bmax S2

/-- Definitional unfolding of `ptpbTotalComplexity`. -/
theorem ptpbTotalComplexity_def
    (IcMax P N : ℕ) (L : ℝ) (Imax BuMin BuMax S1 cMax rMax Bmin Bmax S2 : ℕ) :
    ptpbTotalComplexity IcMax P N L Imax BuMin BuMax S1 cMax rMax Bmin Bmax S2 =
      (rOampComplexity IcMax P N : ℝ) + risLpComplexity L +
        (bsLayerComplexity Imax BuMin BuMax S1 : ℝ) +
        uavLayerComplexity cMax rMax Bmin Bmax S2 := by rfl

/-- For $L \ge 0$, the total worst-case complexity `ptpbTotalComplexity` is strictly positive. -/
theorem ptpbTotalComplexity_pos (IcMax P N : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (Imax BuMin BuMax S1 cMax rMax Bmin Bmax S2 : ℕ) :
    0 < ptpbTotalComplexity IcMax P N L Imax BuMin BuMax S1 cMax rMax Bmin Bmax S2 := by
  rw [ptpbTotalComplexity_def]
  have hris : 0 < risLpComplexity L := risLpComplexity_pos hL
  have huav : 0 ≤ uavLayerComplexity cMax rMax Bmin Bmax S2 := by
    rw [uavLayerComplexity_def]; positivity
  positivity

end Papers.arxiv_2304_04163
end
