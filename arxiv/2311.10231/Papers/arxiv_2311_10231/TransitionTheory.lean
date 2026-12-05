module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Reyk Börner, Ryan Deeley, Raphael Römer,
Tobias Grafke, Valerio Lucarini, and Ulrike Feudel, "Saddle avoidance of noise-induced
transitions in multiscale systems", arXiv:2311.10231 (v2), https://arxiv.org/abs/2311.10231v2
(DOI: 10.1103/PhysRevResearch.6.L042053). Original paper copyright (c) 2023-2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.LargeDeviations.ActionFunctional.Quasipotential
public import Papers.arxiv_2311_10231.CompetingSpecies
public import Papers.arxiv_2311_10231.FitzHughNagumo
public import TauCeti.Probability.Distributions.Weibull.Basic

/-!
# Noise-Induced Transition Paths, Quasipotential Minima, Danger Zones, and Exit Laws

Transition-theoretic results on `EuclideanSpace ℝ (Fin d)` and concrete realizations for the
FitzHugh–Nagumo (`FHN`) and competing-species (`COMP`) models from Reyk Börner, Ryan Deeley,
Raphael Römer, Tobias Grafke, Valerio Lucarini, and Ulrike Feudel, *"Saddle avoidance of
noise-induced transitions in multiscale systems"* (`arXiv:2311.10231v2`).

## Main declarations

- **Reactive transition paths, basin-boundary gateway, and rarity ratio**:
  `Dynamics.IsReactiveTransitionPath`, `Dynamics.IsReactiveTransitionPath.duration_pos`,
  `Dynamics.exists_isReactiveTransitionPath`, `Dynamics.exists_isReactiveTransitionPath_fhnBalls`,
  `Dynamics.exists_frontier_basinOfAttraction_crossing`, `Dynamics.transitionRarityRatio`,
  `Dynamics.one_lt_transitionRarityRatio_iff`.
- **FHN quasipotential, unique global minimum, and competing local minimum**:
  `Dynamics.fhnQuasipotential`, `Dynamics.fwQuasipotential_fhnPaperDrift_neg`,
  `Dynamics.fwQuasipotential_fhnPaperDrift_fhnLeftEq_fhnRightEq`,
  `Dynamics.fhnQuasipotential_eq_zero_iff`, `Dynamics.isMinOn_univ_fhnQuasipotential_iff`,
  `Dynamics.isMinOn_basinOfAttraction_fhnQuasipotential_iff`,
  `Dynamics.fhnQuasipotential_fhnLeftEq_pos`, `Dynamics.isLocalMin_fhnQuasipotential_fhnLeftEq`,
  `Dynamics.exists_other_localMin_fhnQuasipotential`,
  `Dynamics.not_forall_isLocalMin_fhnQuasipotential_eq_fhnRightEq`,
  `Dynamics.csInf_frontier_basinOfAttraction_le_fhnQuasipotential_fhnLeftEq`.
- **Finite-noise danger zone $\mathcal{Z}(\sigma)$ and Kramers barrier-perturbation scaling**:
  `Dynamics.dangerZone`, `Dynamics.mem_dangerZone_self`, `Dynamics.dangerZone_mono`,
  `Dynamics.iInter_dangerZone_pos`, `Dynamics.iInter_dangerZone_eq_minSet_of_isMinOn`,
  `Dynamics.kramers_exp_bounds_of_mem_dangerZone`,
  `Dynamics.tendsto_kramers_log_rate_of_mem_dangerZone`,
  `Dynamics.tendsto_kramers_log_meanExitTime_of_mem_dangerZone`.
- **Maier–Stein Weibull exit-location distribution and extended $\mathcal{O}(\sigma^\mu)$ scale**:
  `Dynamics.maierSteinWeibullShape`, `Dynamics.maierSteinWeibullScale`,
  `Dynamics.maierSteinExitMeasure`, `Dynamics.maierSteinExitPDF`,
  `Dynamics.maierSteinWeibullMode`, `Dynamics.isProbabilityMeasure_maierSteinExitMeasure`,
  `Dynamics.isProbabilityMeasure_maierSteinExitMeasure_fhnBenchmark`,
  `Dynamics.maierSteinExitPDF_of_pos_eq`, `Dynamics.cdf_maierSteinExitMeasure_of_pos`,
  `Dynamics.maierSteinWeibullMode_pos`, `Dynamics.maierSteinExitPDF_lt_mode`,
  `Dynamics.maierSteinWeibullMode_div_rpow`,
  `Dynamics.tendsto_maierSteinWeibullMode_div_sigma_atTop`,
  `Dynamics.tendsto_maierSteinWeibullMode_nhds_zero`,
  `Dynamics.tendsto_maierSteinWeibullMode_mu_zero`.
- **COMP Freidlin–Wentzell action pullback to unit-covariance Lamperti coordinates**:
  `Dynamics.fwActionC1_compPaperDrift_eq_transformed`,
  `Dynamics.fwActionC1_compPaperDrift_eq_euclidean_integral`.

## Source correspondence

Source: `saddle-avoidance_main_prr.tex` (`arXiv:2311.10231v2`):
- Reactive transition paths $\bm\phi_t^{RL}$, basin-boundary crossing, and rarity ratio
  $r_\sigma^{RL} = \langle \tau_\sigma^{RL} \rangle / \langle t_\sigma^{RL} \rangle$ (lines
  125–128): `IsReactiveTransitionPath`, `IsReactiveTransitionPath.duration_pos`,
  `exists_isReactiveTransitionPath`, `exists_frontier_basinOfAttraction_crossing`,
  `transitionRarityRatio`, `one_lt_transitionRarityRatio_iff`.
- Freidlin–Wentzell quasipotential $V_R(\bm x_F)$ on the FHN system (`\eqref{eq:fw-quasipotential}`,
  lines 120–126, 138–144): `fhnQuasipotential`, `fwQuasipotential_fhnPaperDrift_neg`,
  `fhnQuasipotential_eq_zero_iff`, `isMinOn_univ_fhnQuasipotential_iff`,
  `isLocalMin_fhnQuasipotential_fhnLeftEq`, `exists_other_localMin_fhnQuasipotential`,
  `csInf_frontier_basinOfAttraction_le_fhnQuasipotential_fhnLeftEq`.
- Finite-noise danger zone $\mathcal{Z}(\sigma) = \{\bm z \in \partial\mathcal{B} :
  V_R(\bm z) \le V_R(\bm x^*) + \sigma^2\}$ and preservation of Kramers' exponential scaling at
  $V_R(\bm x_c) \le V_R(\bm x_M) + \sigma^2$ (lines 162–168): `dangerZone`, `mem_dangerZone_self`,
  `dangerZone_mono`, `iInter_dangerZone_pos`, `iInter_dangerZone_eq_minSet_of_isMinOn`,
  `kramers_exp_bounds_of_mem_dangerZone`, `tendsto_kramers_log_rate_of_mem_dangerZone`.
- Maier–Stein one-sided Weibull exit distribution, unique mode on the extended scale
  $\mathcal{O}(\sigma^\mu)$, and benchmark $(\varepsilon, A, \sigma) = (0.1, 1.23, 0.119)$
  (lines 157, 187–189): `maierSteinWeibullShape`, `maierSteinWeibullScale`,
  `maierSteinExitMeasure`, `maierSteinExitPDF`, `maierSteinWeibullMode`,
  `isProbabilityMeasure_maierSteinExitMeasure`,
  `isProbabilityMeasure_maierSteinExitMeasure_fhnBenchmark`, `maierSteinExitPDF_lt_mode`,
  `tendsto_maierSteinWeibullMode_div_sigma_atTop`, `tendsto_maierSteinWeibullMode_nhds_zero`,
  `tendsto_maierSteinWeibullMode_mu_zero`.
- Coordinate transformation $(x, y) \mapsto (2\sqrt{x}, 2\sqrt{y})$ reducing the COMP
  multiplicative-noise Freidlin–Wentzell action to unit-covariance form (line 213):
  `fwActionC1_compPaperDrift_eq_transformed`, `fwActionC1_compPaperDrift_eq_euclidean_integral`.

## Formalization Notes

Line 123 of `arXiv:2311.10231v2` states after `\eqref{eq:fw-quasipotential}` that *"By definition,
$V_R(\bm x_R)=0$ is the only local and thus global minimum."* On global state space $\mathbb{R}^2$
for the paper's bistable FitzHugh–Nagumo system (`\eqref{eq:b-fhn}`, $\beta = 3$, $\bm Q = \bm I_2$,
any $\varepsilon > 0$, including $\varepsilon = 0.1$), $\bm x_R$ is indeed the unique global
minimizer and unique zero of $V_R$ (`fhnQuasipotential_eq_zero_iff`,
`isMinOn_univ_fhnQuasipotential_iff`), whereas the competing stable equilibrium $\bm x_L$ is a
second local minimum of $V_R$ with strictly positive value $V_R(\bm x_L) > 0$ because $V_R$ cannot
decrease along deterministic trajectories inside the open basin $\mathcal{B}_L$
(`isLocalMin_fhnQuasipotential_fhnLeftEq`, `fhnQuasipotential_fhnLeftEq_pos`,
`exists_other_localMin_fhnQuasipotential`; see `README.md#formalization-notes`).
-/

public section

open Filter Matrix MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2311_10231

/-! ### 1. Reactive Transition Paths, Basin-Boundary Gateway, and Transition Rarity Ratio -/

section ReactiveTransitionPaths

/-- `IsReactiveTransitionPath R L tExit tEnter φ` means `0 ≤ tExit < tEnter`, `φ` exits `R` at
`φ tExit ∈ frontier R`, enters `L` at `φ tEnter ∈ frontier L`, and avoids both `R` and `L` at all
intermediate times `t ∈ (tExit, tEnter)`. -/
def IsReactiveTransitionPath {d : ℕ} (R L : Set (EuclideanSpace ℝ (Fin d)))
    (tExit tEnter : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ tExit ∧ tExit < tEnter ∧ φ tExit ∈ frontier R ∧ φ tEnter ∈ frontier L ∧
    ∀ t ∈ Set.Ioo tExit tEnter, φ t ∉ R ∧ φ t ∉ L

theorem isReactiveTransitionPath_def {d : ℕ} (R L : Set (EuclideanSpace ℝ (Fin d)))
    (tExit tEnter : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsReactiveTransitionPath R L tExit tEnter φ =
      (0 ≤ tExit ∧ tExit < tEnter ∧ φ tExit ∈ frontier R ∧ φ tEnter ∈ frontier L ∧
        ∀ t ∈ Set.Ioo tExit tEnter, φ t ∉ R ∧ φ t ∉ L) := by rfl

@[simp, grind =]
theorem isReactiveTransitionPath_iff {d : ℕ} (R L : Set (EuclideanSpace ℝ (Fin d)))
    (tExit tEnter : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsReactiveTransitionPath R L tExit tEnter φ ↔
      0 ≤ tExit ∧ tExit < tEnter ∧ φ tExit ∈ frontier R ∧ φ tEnter ∈ frontier L ∧
        ∀ t ∈ Set.Ioo tExit tEnter, φ t ∉ R ∧ φ t ∉ L := by rfl

/-- Every reactive transition path has strictly positive travel duration `0 < tEnter - tExit`. -/
theorem IsReactiveTransitionPath.duration_pos {d : ℕ} {R L : Set (EuclideanSpace ℝ (Fin d))}
    {tExit tEnter : ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsReactiveTransitionPath R L tExit tEnter φ) : 0 < tEnter - tExit :=
  sub_pos.mpr h.2.1

/-- **Last-exit-to-first-entrance reactive trajectory decomposition**: if `R` and `L` are open sets
with disjoint closures and `φ` is continuous on `[0, T]` (`0 < T`) with `φ 0 ∈ R` and `φ T ∈ L`,
then there exist `tExit, tEnter ∈ [0, T]` (`tExit < tEnter`) such that
`IsReactiveTransitionPath R L tExit tEnter φ`. -/
theorem exists_isReactiveTransitionPath {d : ℕ} {R L : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin d)} (hR : IsOpen R) (hL : IsOpen L)
    (hdisj : Disjoint (closure R) (closure L)) (hφ : ContinuousOn φ (Set.Icc 0 T))
    (hT : 0 < T) (h0 : φ 0 ∈ R) (hTf : φ T ∈ L) :
    ∃ tExit ∈ Set.Icc 0 T, ∃ tEnter ∈ Set.Icc 0 T,
      IsReactiveTransitionPath R L tExit tEnter φ := by
  let SL : Set ℝ := Set.Icc 0 T ∩ φ ⁻¹' closure L
  have hSL_closed : IsClosed SL :=
    hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
  have hSL_bdd : BddBelow SL := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hT_mem : T ∈ SL := ⟨⟨hT.le, le_rfl⟩, subset_closure hTf⟩
  let tEnter : ℝ := sInf SL
  have htEnter_mem : tEnter ∈ SL := hSL_closed.csInf_mem ⟨T, hT_mem⟩ hSL_bdd
  have htEnter_Icc : tEnter ∈ Set.Icc 0 T := htEnter_mem.1
  have htEnter_pos : 0 < tEnter := htEnter_Icc.1.lt_of_ne' fun hEq ↦
    Set.disjoint_left.mp hdisj (subset_closure h0) (hEq ▸ htEnter_mem.2)
  have hbefore_L : ∀ s ∈ Set.Ico 0 tEnter, φ s ∉ closure L := fun s hs hsL ↦
    hs.2.not_ge (csInf_le hSL_bdd ⟨⟨hs.1, hs.2.le.trans htEnter_Icc.2⟩, hsL⟩)
  have htEnter_notL : φ tEnter ∉ L := by
    intro hinL
    have hev := (hφ tEnter htEnter_Icc).eventually (hL.mem_nhds hinL)
    obtain ⟨U, hUopen, htEnterU, hUsub⟩ := mem_nhdsWithin.mp hev
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUopen tEnter htEnterU
    let s : ℝ := tEnter - min (tEnter / 2) (δ / 2)
    have hs_Ico : s ∈ Set.Ico 0 tEnter :=
      ⟨by linarith [min_le_left (tEnter / 2) (δ / 2)],
        by linarith [lt_min (half_pos htEnter_pos) (half_pos hδ)]⟩
    have hs_ball : s ∈ Metric.ball tEnter δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [min_le_right (tEnter / 2) (δ / 2)],
        by linarith [lt_min (half_pos htEnter_pos) (half_pos hδ)]⟩
    exact hbefore_L s hs_Ico (subset_closure
      (hUsub ⟨hball hs_ball, ⟨hs_Ico.1, hs_Ico.2.le.trans htEnter_Icc.2⟩⟩))
  have htEnter_front : φ tEnter ∈ frontier L := by
    rw [frontier, hL.interior_eq]; exact ⟨htEnter_mem.2, htEnter_notL⟩
  have hφ_sub : ContinuousOn φ (Set.Icc 0 tEnter) :=
    hφ.mono (Set.Icc_subset_Icc_right htEnter_Icc.2)
  let SR : Set ℝ := Set.Icc 0 tEnter ∩ φ ⁻¹' closure R
  have hSR_closed : IsClosed SR :=
    hφ_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
  have hSR_bdd : BddAbove SR := ⟨tEnter, fun _ ht ↦ ht.1.2⟩
  have h0_mem : (0 : ℝ) ∈ SR := ⟨⟨le_rfl, htEnter_pos.le⟩, subset_closure h0⟩
  let tExit : ℝ := sSup SR
  have htExit_mem : tExit ∈ SR := hSR_closed.csSup_mem ⟨0, h0_mem⟩ hSR_bdd
  have htExit_Icc_sub : tExit ∈ Set.Icc 0 tEnter := htExit_mem.1
  have htExit_lt : tExit < tEnter := htExit_Icc_sub.2.lt_of_ne fun hEq ↦
    Set.disjoint_left.mp hdisj (hEq ▸ htExit_mem.2) htEnter_mem.2
  have hafter_R : ∀ s ∈ Set.Ioo tExit tEnter, φ s ∉ closure R := fun s hs hsR ↦
    hs.1.not_ge (le_csSup hSR_bdd ⟨⟨htExit_Icc_sub.1.trans hs.1.le, hs.2.le⟩, hsR⟩)
  have htExit_notR : φ tExit ∉ R := by
    intro hinR
    have hev := (hφ_sub tExit htExit_Icc_sub).eventually (hR.mem_nhds hinR)
    obtain ⟨U, hUopen, htExitU, hUsub⟩ := mem_nhdsWithin.mp hev
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUopen tExit htExitU
    let s : ℝ := tExit + min ((tEnter - tExit) / 2) (δ / 2)
    have hs_pos : 0 < min ((tEnter - tExit) / 2) (δ / 2) :=
      lt_min (half_pos (sub_pos.mpr htExit_lt)) (half_pos hδ)
    have hs_Ioo : s ∈ Set.Ioo tExit tEnter :=
      ⟨by linarith, by linarith [min_le_left ((tEnter - tExit) / 2) (δ / 2)]⟩
    have hs_ball : s ∈ Metric.ball tExit δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [min_le_right ((tEnter - tExit) / 2) (δ / 2)]⟩
    exact hafter_R s hs_Ioo (subset_closure
      (hUsub ⟨hball hs_ball, ⟨htExit_Icc_sub.1.trans hs_Ioo.1.le, hs_Ioo.2.le⟩⟩))
  have htExit_front : φ tExit ∈ frontier R := by
    rw [frontier, hR.interior_eq]; exact ⟨htExit_mem.2, htExit_notR⟩
  refine ⟨tExit, ⟨htExit_Icc_sub.1, htExit_Icc_sub.2.trans htEnter_Icc.2⟩, tEnter, htEnter_Icc,
    htExit_Icc_sub.1, htExit_lt, htExit_front, htEnter_front, fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact fun hRt ↦ hafter_R t ht (subset_closure hRt)
  · exact fun hLt ↦ hbefore_L t ⟨htExit_Icc_sub.1.trans ht.1.le, ht.2⟩ (subset_closure hLt)

/-- **Basin-boundary first-exit gateway**: if `basinOfAttraction b xR` is open and a continuous
path `φ` on `[0, T]` (`0 < T`) starts inside `basinOfAttraction b xR` and ends outside it, then
there is a first exit time `tCross ∈ (0, T]` at which `φ tCross ∈ frontier (basinOfAttraction b xR)`
with `φ s ∈ basinOfAttraction b xR` for all `s ∈ [0, tCross)`. -/
theorem exists_frontier_basinOfAttraction_crossing {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xR : EuclideanSpace ℝ (Fin d)} {T : ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hopen : IsOpen (basinOfAttraction b xR)) (hφ : ContinuousOn φ (Set.Icc 0 T))
    (hT : 0 < T) (h0 : φ 0 ∈ basinOfAttraction b xR) (hTf : φ T ∉ basinOfAttraction b xR) :
    ∃ tCross ∈ Set.Ioc 0 T, φ tCross ∈ frontier (basinOfAttraction b xR) ∧
      ∀ s ∈ Set.Ico 0 tCross, φ s ∈ basinOfAttraction b xR := by
  let B := basinOfAttraction b xR
  let S : Set ℝ := Set.Icc 0 T ∩ φ ⁻¹' Bᶜ
  have hSclosed : IsClosed S :=
    hφ.preimage_isClosed_of_isClosed isClosed_Icc hopen.isClosed_compl
  have hSbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hTS : T ∈ S := ⟨⟨hT.le, le_rfl⟩, hTf⟩
  let tCross : ℝ := sInf S
  have htCross_mem : tCross ∈ S := hSclosed.csInf_mem ⟨T, hTS⟩ hSbdd
  have htCross_pos : 0 < tCross := htCross_mem.1.1.lt_of_ne' fun hEq ↦ htCross_mem.2 (hEq ▸ h0)
  have hbefore : ∀ s ∈ Set.Ico 0 tCross, φ s ∈ B := fun s hs ↦
    by_contra fun hnot ↦ hs.2.not_ge (csInf_le hSbdd ⟨⟨hs.1, hs.2.le.trans htCross_mem.1.2⟩, hnot⟩)
  have hneBot : Filter.NeBot (nhdsWithin tCross (Set.Ioo 0 tCross)) :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo htCross_pos.ne]; exact ⟨htCross_pos.le, le_rfl⟩)
  have hclos : φ tCross ∈ closure B := mem_closure_of_tendsto
    ((hφ tCross htCross_mem.1).mono
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right htCross_mem.1.2)))
    ((Filter.eventually_mem_set.mpr self_mem_nhdsWithin).mono fun s hs ↦
      hbefore s ⟨hs.1.le, hs.2⟩)
  refine ⟨tCross, ⟨htCross_pos, htCross_mem.1.2⟩, ?_, hbefore⟩
  rw [frontier, hopen.interior_eq]; exact ⟨hclos, htCross_mem.2⟩

/-- The transition rarity ratio `r_σ^{RL} = ⟨τ_σ^{RL}⟩ / ⟨t_σ^{RL}⟩` comparing the mean first-exit
waiting time `meanExitTime` to the mean reactive transition duration `meanTransTime`. -/
noncomputable def transitionRarityRatio (meanExitTime meanTransTime : ℝ) : ℝ :=
  meanExitTime / meanTransTime

theorem transitionRarityRatio_def :
    transitionRarityRatio = fun meanExitTime meanTransTime ↦ meanExitTime / meanTransTime := by
  rfl

@[simp, grind =]
theorem transitionRarityRatio_apply (meanExitTime meanTransTime : ℝ) :
    transitionRarityRatio meanExitTime meanTransTime = meanExitTime / meanTransTime := by rfl

/-- For `0 < meanTransTime`, `1 < transitionRarityRatio meanExitTime meanTransTime` holds if and
only if `meanTransTime < meanExitTime`. -/
theorem one_lt_transitionRarityRatio_iff {meanExitTime meanTransTime : ℝ}
    (hTrans : 0 < meanTransTime) :
    1 < transitionRarityRatio meanExitTime meanTransTime ↔ meanTransTime < meanExitTime := by
  rw [transitionRarityRatio_apply, one_lt_div hTrans]

/-- Strict positivity of `transitionRarityRatio` when both timescales are strictly positive. -/
theorem transitionRarityRatio_pos {meanExitTime meanTransTime : ℝ}
    (hExit : 0 < meanExitTime) (hTrans : 0 < meanTransTime) :
    0 < transitionRarityRatio meanExitTime meanTransTime :=
  div_pos hExit hTrans

/-- Concrete instantiation of `exists_isReactiveTransitionPath` for radius-`1/2` neighborhoods of
the FHN equilibria `fhnRightEq` and `fhnLeftEq`. -/
theorem exists_isReactiveTransitionPath_fhnBalls {T : ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ : ContinuousOn φ (Set.Icc 0 T)) (hT : 0 < T)
    (h0 : φ 0 ∈ Metric.ball fhnRightEq (1 / 2)) (hTf : φ T ∈ Metric.ball fhnLeftEq (1 / 2)) :
    ∃ tExit ∈ Set.Icc 0 T, ∃ tEnter ∈ Set.Icc 0 T,
      IsReactiveTransitionPath (Metric.ball fhnRightEq (1 / 2))
        (Metric.ball fhnLeftEq (1 / 2)) tExit tEnter φ := by
  refine exists_isReactiveTransitionPath Metric.isOpen_ball Metric.isOpen_ball ?_ hφ hT h0 hTf
  refine Set.disjoint_left.mpr fun z hzR hzL ↦ ?_
  have hdR : dist z fhnRightEq ≤ 1 / 2 :=
    Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hzR)
  have hdL : dist z fhnLeftEq ≤ 1 / 2 :=
    Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hzL)
  have htri : dist fhnRightEq fhnLeftEq ≤ 1 := by
    linarith [dist_triangle_left fhnRightEq fhnLeftEq z]
  have hsq : (1 : ℝ) < dist fhnRightEq fhnLeftEq ^ 2 := by
    rw [dist_eq_norm, ← planarVec_eta (fhnRightEq - fhnLeftEq), norm_planarVec_sq]
    have h0 : (fhnRightEq - fhnLeftEq) 0 = 2 * fhnRightEq 0 := by
      rw [PiLp.sub_apply, fhnLeftEq_fst, fhnRightEq_fst]; ring
    have h0sq : (2 * fhnRightEq 0) ^ 2 = 8 / 3 := by linear_combination 4 * fhnRightEq_fst_sq
    rw [h0, h0sq]; linarith [sq_nonneg ((fhnRightEq - fhnLeftEq) 1)]
  nlinarith [dist_nonneg (x := fhnRightEq) (y := fhnLeftEq)]

end ReactiveTransitionPaths

/-! ### 2. FHN Quasipotential, Unique Global Minimum, and Competing Local Minimum -/

section FHNQuasipotential

/-- The Freidlin–Wentzell quasipotential `V_R(x)` on `ℝ²` with respect to the right equilibrium
`fhnRightEq` of the paper's FitzHugh–Nagumo system (`β = 3`) under additive isotropic noise
(`Q ≡ I_2`). -/
noncomputable def fhnQuasipotential (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fwQuasipotential (fhnPaperDrift ε) (fun _ ↦ 1) fhnRightEq x

theorem fhnQuasipotential_def (ε : ℝ) :
    fhnQuasipotential ε = fwQuasipotential (fhnPaperDrift ε) (fun _ ↦ 1) fhnRightEq := by rfl

@[grind =]
theorem fhnQuasipotential_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fhnQuasipotential ε x = fwQuasipotential (fhnPaperDrift ε) (fun _ ↦ 1) fhnRightEq x := by rfl

private lemma contDiffOn_affine_seg_euc2 (x y : EuclideanSpace ℝ (Fin 2)) {s : Set ℝ} :
    ContDiffOn ℝ 1 (fun t : ℝ ↦ x + t • (y - x)) s := by
  have hd : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ x + r • (y - x)) (y - x) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  exact (contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hd t).differentiableAt,
    continuous_const.congr fun t ↦ ((hd t).deriv).symm⟩).contDiffOn

private lemma fwActionC1_fhnPaperDrift_neg (ε : ℝ) {T : ℝ} (φ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    fwActionC1 T (fhnPaperDrift ε) (fun _ ↦ 1) (fun t ↦ -φ t) =
      fwActionC1 T (fhnPaperDrift ε) (fun _ ↦ 1) φ := by
  rw [fwActionC1_const_one, fwActionC1_const_one]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hd : derivWithin (fun s ↦ -φ s) (Set.Icc 0 T) t = -derivWithin φ (Set.Icc 0 T) t :=
    derivWithin.neg
  rw [hd, fhnPaperDrift_neg,
    show -derivWithin φ (Set.Icc 0 T) t - -fhnPaperDrift ε (φ t) =
      -(derivWithin φ (Set.Icc 0 T) t - fhnPaperDrift ε (φ t)) by abel,
    norm_neg]

private lemma posDef_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [← diffusionCovariance_const_one (x := (0 : EuclideanSpace ℝ (Fin 2))),
    posDef_diffusionCovariance_iff]
  simp

private lemma fwQuasipotential_fhnPaperDrift_neg_le (ε : ℝ)
    (xR xF : EuclideanSpace ℝ (Fin 2)) :
    fwQuasipotential (fhnPaperDrift ε) (fun _ ↦ 1) (-xR) (-xF) ≤
      fwQuasipotential (fhnPaperDrift ε) (fun _ ↦ 1) xR xF := by
  have hb : Continuous (fhnPaperDrift ε) := (contDiff_fhnPaperDrift ε).continuous
  have hQ : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    continuous_const
  have hQpos : ∀ _ : EuclideanSpace ℝ (Fin 2), (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    fun _ ↦ posDef_one_fin2
  rw [fwQuasipotential_eq_iInf_c1 hb hQ hQpos (-xR) (-xF),
    fwQuasipotential_eq_iInf_c1 hb hQ hQpos xR xF]
  let PNeg := {p : ℝ × (ℝ → EuclideanSpace ℝ (Fin 2)) //
    0 < p.1 ∧ ContDiffOn ℝ 1 p.2 (Set.Icc 0 p.1) ∧ p.2 0 = -xR ∧ p.2 p.1 = -xF}
  let PPos := {p : ℝ × (ℝ → EuclideanSpace ℝ (Fin 2)) //
    0 < p.1 ∧ ContDiffOn ℝ 1 p.2 (Set.Icc 0 p.1) ∧ p.2 0 = xR ∧ p.2 p.1 = xF}
  have : Nonempty PPos := ⟨⟨(1, fun t ↦ xR + t • (xF - xR)), one_pos,
    contDiffOn_affine_seg_euc2 xR xF, by simp, by simp⟩⟩
  have hbdd : BddBelow (Set.range fun p : PNeg ↦
      fwActionC1 p.1.1 (fhnPaperDrift ε) (fun _ ↦ 1) p.1.2) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact fwActionC1_nonneg _ p.1.2 p.2.1.le hQpos⟩
  refine le_ciInf fun p ↦ ?_
  let q : PNeg := ⟨(p.1.1, fun t ↦ -p.1.2 t), p.2.1, p.2.2.1.neg,
    by simp [p.2.2.2.1], by simp [p.2.2.2.2]⟩
  exact (ciInf_le hbdd q).trans_eq (fwActionC1_fhnPaperDrift_neg ε p.1.2)

/-- **Odd-reflection invariance of the FHN quasipotential**: `V_{-xR}(-xF) = V_{xR}(xF)` for all
`ε : ℝ` and endpoints `xR, xF ∈ ℝ²`. -/
theorem fwQuasipotential_fhnPaperDrift_neg (ε : ℝ) (xR xF : EuclideanSpace ℝ (Fin 2)) :
    fwQuasipotential (fhnPaperDrift ε) (fun _ ↦ 1) (-xR) (-xF) =
      fwQuasipotential (fhnPaperDrift ε) (fun _ ↦ 1) xR xF :=
  le_antisymm (fwQuasipotential_fhnPaperDrift_neg_le ε xR xF)
    (by simpa only [neg_neg] using fwQuasipotential_fhnPaperDrift_neg_le ε (-xR) (-xF))

/-- Symmetry of the left-to-right and right-to-left FHN inter-well quasipotentials:
`V_L(x_R) = V_R(x_L)`. -/
theorem fwQuasipotential_fhnPaperDrift_fhnLeftEq_fhnRightEq (ε : ℝ) :
    fwQuasipotential (fhnPaperDrift ε) (fun _ ↦ 1) fhnLeftEq fhnRightEq =
      fhnQuasipotential ε fhnLeftEq := by
  calc fwQuasipotential (fhnPaperDrift ε) (fun _ ↦ 1) fhnLeftEq fhnRightEq
      = fwQuasipotential (fhnPaperDrift ε) (fun _ ↦ 1) (-fhnRightEq) (-fhnLeftEq) := by
        rw [neg_fhnRightEq, neg_fhnLeftEq]
    _ = fwQuasipotential (fhnPaperDrift ε) (fun _ ↦ 1) fhnRightEq fhnLeftEq :=
        fwQuasipotential_fhnPaperDrift_neg ε fhnRightEq fhnLeftEq
    _ = fhnQuasipotential ε fhnLeftEq := (fhnQuasipotential_apply ε fhnLeftEq).symm

/-- Continuity of `fhnQuasipotential ε` on `ℝ²`. -/
theorem continuous_fhnQuasipotential (ε : ℝ) : Continuous (fhnQuasipotential ε) := by
  rw [fhnQuasipotential_def]
  exact continuous_fwQuasipotential (contDiff_fhnPaperDrift ε).continuous continuous_const
    (fun _ ↦ posDef_one_fin2) fhnRightEq

/-- Nonnegativity `0 ≤ fhnQuasipotential ε x` for all `ε : ℝ` and `x ∈ ℝ²`. -/
theorem fhnQuasipotential_nonneg (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ fhnQuasipotential ε x :=
  fwQuasipotential_nonneg (fhnPaperDrift ε) (fun _ ↦ 1) fhnRightEq x

/-- Vanishing self-quasipotential `V_R(x_R) = 0`. -/
@[simp, grind =]
theorem fhnQuasipotential_fhnRightEq (ε : ℝ) : fhnQuasipotential ε fhnRightEq = 0 := by
  rw [fhnQuasipotential_apply, fwQuasipotential_self]

private lemma fhnRightLyapunov_hjb_unit {ε : ℝ} (hε : 0 < ε) (y : EuclideanSpace ℝ (Fin 2))
    (hy : fhnRightLyapunov ε y ≤ ε / 48) :
    ⟪gradient (fhnRightLyapunov ε) y, fhnPaperDrift ε y⟫_ℝ +
      (min ((ε ^ 2)⁻¹) 6 / 2) *
        ⟪gradient (fhnRightLyapunov ε) y,
          Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)
            (gradient (fhnRightLyapunov ε) y)⟫_ℝ ≤ 0 := by
  rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact inner_gradient_fhnRightLyapunov_add_norm_sq_le_zero hε le_rfl hy

/-- **Unique zero of the FHN quasipotential (`0 < ε`)**: `fhnQuasipotential ε x = 0` if and only
if `x = fhnRightEq`. -/
theorem fhnQuasipotential_eq_zero_iff {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin 2)} :
    fhnQuasipotential ε x = 0 ↔ x = fhnRightEq := by
  rw [fhnQuasipotential_apply]
  exact fwQuasipotential_eq_zero_iff_of_lyapunov
    (contDiff_fhnPaperDrift ε).continuous continuous_const (fun _ ↦ posDef_one_fin2)
    ((contDiff_fhnRightLyapunov ε).of_le le_top) (fhnRightLyapunov_fhnRightEq ε)
    (fun _ hy ↦ fhnRightLyapunov_pos_of_ne hε hy) (by positivity : 0 < ε / 48)
    (lt_min (inv_pos.mpr (sq_pos_of_pos hε)) (by norm_num))
    (fhnRightLyapunov_hjb_unit hε)

/-- Strict positivity characterization `0 < fhnQuasipotential ε x ↔ x ≠ fhnRightEq` for `0 < ε`. -/
theorem fhnQuasipotential_pos_iff {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin 2)} :
    0 < fhnQuasipotential ε x ↔ x ≠ fhnRightEq := by
  refine ⟨fun h heq ↦ by simp [heq] at h, fun hne ↦ ?_⟩
  exact (fhnQuasipotential_nonneg ε x).lt_of_ne'
    (fun h0 ↦ hne ((fhnQuasipotential_eq_zero_iff hε).mp h0))

/-- **Sharp repaired global-minimum characterization (`0 < ε`)**: `fhnRightEq` is the unique
global minimum of `fhnQuasipotential ε` on `ℝ²`. -/
theorem isMinOn_univ_fhnQuasipotential_iff {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 2)} :
    IsMinOn (fhnQuasipotential ε) Set.univ x ↔ x = fhnRightEq := by
  refine ⟨fun hmin ↦ ?_, fun hx ↦ hx ▸ isMinOn_iff.mpr fun y _ ↦ ?_⟩
  · have hle : fhnQuasipotential ε x ≤ 0 := by
      simpa using isMinOn_iff.mp hmin fhnRightEq (Set.mem_univ _)
    exact (fhnQuasipotential_eq_zero_iff hε).mp
      (le_antisymm hle (fhnQuasipotential_nonneg ε x))
  · rw [fhnQuasipotential_fhnRightEq]; exact fhnQuasipotential_nonneg ε y

/-- Basin-localized minimum characterization (`0 < ε`): `fhnRightEq` is the unique minimizer of
`fhnQuasipotential ε` relative to `basinOfAttraction (fhnPaperDrift ε) fhnRightEq`. -/
theorem isMinOn_basinOfAttraction_fhnQuasipotential_iff {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 2)} :
    IsMinOn (fhnQuasipotential ε) (basinOfAttraction (fhnPaperDrift ε) fhnRightEq) x ↔
      x = fhnRightEq := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle : fhnQuasipotential ε x ≤ 0 := by
      simpa using isMinOn_iff.mp hmin fhnRightEq
        (self_mem_basinOfAttraction_of_eq_zero (fhnPaperDrift_fhnRightEq ε))
    exact (fhnQuasipotential_eq_zero_iff hε).mp
      (le_antisymm hle (fhnQuasipotential_nonneg ε x))
  · rintro rfl
    refine isMinOn_iff.mpr fun y _ ↦ ?_
    rw [fhnQuasipotential_fhnRightEq]; exact fhnQuasipotential_nonneg ε y

private lemma fhnLeftEq_localMin_and_pos {ε : ℝ} (hε : 0 < ε) :
    0 < fhnQuasipotential ε fhnLeftEq ∧ IsLocalMin (fhnQuasipotential ε) fhnLeftEq := by
  rw [fhnQuasipotential_def]
  exact isLocalMin_fwQuasipotential_of_competing_equilibrium
    (contDiff_fhnPaperDrift ε).continuous continuous_const (fun _ ↦ posDef_one_fin2)
    ((contDiff_fhnRightLyapunov ε).of_le le_top) (fhnRightLyapunov_fhnRightEq ε)
    (fun _ hy ↦ fhnRightLyapunov_pos_of_ne hε hy) (by positivity : 0 < ε / 48)
    (lt_min (inv_pos.mpr (sq_pos_of_pos hε)) (by norm_num))
    (fhnRightLyapunov_hjb_unit hε) fhnRightEq_ne_fhnLeftEq.symm
    ((isOpen_basinOfAttraction_fhnLeftEq hε).mem_nhds
      (self_mem_basinOfAttraction_of_eq_zero (fhnPaperDrift_fhnLeftEq ε)))

/-- For every `0 < ε`, the competing left equilibrium satisfies
`0 < fhnQuasipotential ε fhnLeftEq`. -/
theorem fhnQuasipotential_fhnLeftEq_pos {ε : ℝ} (hε : 0 < ε) :
    0 < fhnQuasipotential ε fhnLeftEq :=
  (fhnLeftEq_localMin_and_pos hε).1

/-- For every `0 < ε`, the competing left equilibrium `fhnLeftEq` is a local minimum of
`fhnQuasipotential ε` on `ℝ²`. -/
theorem isLocalMin_fhnQuasipotential_fhnLeftEq {ε : ℝ} (hε : 0 < ε) :
    IsLocalMin (fhnQuasipotential ε) fhnLeftEq :=
  (fhnLeftEq_localMin_and_pos hε).2

/-- **Existence of a second positive local minimum (`0 < ε`)**: `fhnLeftEq ≠ fhnRightEq` is a
local minimum of `fhnQuasipotential ε` with `0 < fhnQuasipotential ε fhnLeftEq`. -/
theorem exists_other_localMin_fhnQuasipotential {ε : ℝ} (hε : 0 < ε) :
    ∃ x ≠ fhnRightEq, IsLocalMin (fhnQuasipotential ε) x ∧ 0 < fhnQuasipotential ε x :=
  ⟨fhnLeftEq, fhnRightEq_ne_fhnLeftEq.symm, isLocalMin_fhnQuasipotential_fhnLeftEq hε,
    fhnQuasipotential_fhnLeftEq_pos hε⟩

/-- **Refutation of global uniqueness of local minima (`0 < ε`)**: not every local minimum of
`fhnQuasipotential ε` on `ℝ²` equals `fhnRightEq`. -/
theorem not_forall_isLocalMin_fhnQuasipotential_eq_fhnRightEq {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ x : EuclideanSpace ℝ (Fin 2), IsLocalMin (fhnQuasipotential ε) x → x = fhnRightEq :=
  fun h ↦ fhnRightEq_ne_fhnLeftEq.symm (h fhnLeftEq (isLocalMin_fhnQuasipotential_fhnLeftEq hε))

/-- Concrete instantiation at the paper's multiscale parameter `ε = 0.1`: `fhnLeftEq` is a local
minimum of `fhnQuasipotential 0.1` with strictly positive quasipotential value. -/
theorem isLocalMin_fhnQuasipotential_zero_point_one_fhnLeftEq :
    IsLocalMin (fhnQuasipotential 0.1) fhnLeftEq ∧ 0 < fhnQuasipotential 0.1 fhnLeftEq :=
  ⟨isLocalMin_fhnQuasipotential_fhnLeftEq (by norm_num),
    fhnQuasipotential_fhnLeftEq_pos (by norm_num)⟩

/-- Concrete instantiation at `ε = 0.1` showing that `fhnRightEq` is not the sole local minimum of
`fhnQuasipotential 0.1`. -/
theorem not_forall_isLocalMin_fhnQuasipotential_zero_point_one_eq_fhnRightEq :
    ¬ ∀ x : EuclideanSpace ℝ (Fin 2), IsLocalMin (fhnQuasipotential 0.1) x → x = fhnRightEq :=
  not_forall_isLocalMin_fhnQuasipotential_eq_fhnRightEq (by norm_num)

/-- Nonemptiness of the FHN right basin boundary `∂B_R` for all `ε : ℝ`. -/
theorem frontier_basinOfAttraction_fhnRightEq_nonempty (ε : ℝ) :
    (frontier (basinOfAttraction (fhnPaperDrift ε) fhnRightEq)).Nonempty :=
  frontier_basinOfAttraction_nonempty
    (self_mem_basinOfAttraction_of_eq_zero (fhnPaperDrift_fhnRightEq ε))
    (Set.disjoint_right.mp (disjoint_basinOfAttraction_fhnRightEq_fhnLeftEq ε)
      (self_mem_basinOfAttraction_of_eq_zero (fhnPaperDrift_fhnLeftEq ε)))

/-- Lower boundedness of `fhnQuasipotential ε` on the right basin boundary `∂B_R`. -/
theorem bddBelow_image_fhnQuasipotential_frontier_basinOfAttraction (ε : ℝ) :
    BddBelow (fhnQuasipotential ε '' frontier (basinOfAttraction (fhnPaperDrift ε) fhnRightEq)) :=
  ⟨0, by rintro _ ⟨z, _, rfl⟩; exact fhnQuasipotential_nonneg ε z⟩

/-- **Basin-boundary barrier lower bound on FHN (`0 < ε`)**: the quasipotential `V_R(x_L)` at the
competing left equilibrium is bounded below by the infimum of `V_R` across `∂B_R`. -/
theorem csInf_frontier_basinOfAttraction_le_fhnQuasipotential_fhnLeftEq {ε : ℝ} (hε : 0 < ε) :
    sInf (fhnQuasipotential ε '' frontier (basinOfAttraction (fhnPaperDrift ε) fhnRightEq)) ≤
      fhnQuasipotential ε fhnLeftEq := by
  rw [fhnQuasipotential_def]
  exact csInf_frontier_le_fwQuasipotential
    (contDiff_fhnPaperDrift ε).continuous continuous_const (fun _ ↦ posDef_one_fin2)
    (isOpen_basinOfAttraction_fhnRightEq hε)
    (self_mem_basinOfAttraction_of_eq_zero (fhnPaperDrift_fhnRightEq ε))
    (Set.disjoint_right.mp (disjoint_basinOfAttraction_fhnRightEq_fhnLeftEq ε)
      (self_mem_basinOfAttraction_of_eq_zero (fhnPaperDrift_fhnLeftEq ε)))

end FHNQuasipotential

/-! ### 3. Danger Zone $\mathcal{Z}(\sigma)$ and Kramers Barrier-Perturbation Scaling -/

section DangerZone

/-- The finite-noise basin-boundary danger zone
`Z(σ) = {z ∈ boundary | V_{xR}(z) ≤ V_{xR}(xStar) + σ²}`. -/
def dangerZone {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xR : EuclideanSpace ℝ (Fin d)) (boundary : Set (EuclideanSpace ℝ (Fin d)))
    (xStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z ∈ boundary | fwQuasipotential b Q xR z ≤ fwQuasipotential b Q xR xStar + σ ^ 2}

theorem dangerZone_def {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xR : EuclideanSpace ℝ (Fin d)) (boundary : Set (EuclideanSpace ℝ (Fin d)))
    (xStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    dangerZone b Q xR boundary xStar σ =
      {z ∈ boundary | fwQuasipotential b Q xR z ≤ fwQuasipotential b Q xR xStar + σ ^ 2} := by rfl

@[simp, grind =]
theorem mem_dangerZone_iff {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xR : EuclideanSpace ℝ (Fin d)) (boundary : Set (EuclideanSpace ℝ (Fin d)))
    (xStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ dangerZone b Q xR boundary xStar σ ↔
      z ∈ boundary ∧ fwQuasipotential b Q xR z ≤ fwQuasipotential b Q xR xStar + σ ^ 2 := by rfl

/-- Every point of `dangerZone b Q xR boundary xStar σ` lies in `boundary`. -/
theorem dangerZone_subset {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xR : EuclideanSpace ℝ (Fin d)) (boundary : Set (EuclideanSpace ℝ (Fin d)))
    (xStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    dangerZone b Q xR boundary xStar σ ⊆ boundary :=
  fun _ hz ↦ hz.1

/-- Whenever `xStar ∈ boundary`, `xStar` belongs to `dangerZone b Q xR boundary xStar σ` for every
noise amplitude `σ : ℝ`. -/
theorem mem_dangerZone_self {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xR : EuclideanSpace ℝ (Fin d)) {boundary : Set (EuclideanSpace ℝ (Fin d))}
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ boundary) (σ : ℝ) :
    xStar ∈ dangerZone b Q xR boundary xStar σ :=
  ⟨hxStar, le_add_of_nonneg_right (sq_nonneg σ)⟩

/-- Monotonicity of `dangerZone` in the noise amplitude `0 ≤ σ₁ ≤ σ₂`. -/
theorem dangerZone_mono {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xR : EuclideanSpace ℝ (Fin d)) (boundary : Set (EuclideanSpace ℝ (Fin d)))
    (xStar : EuclideanSpace ℝ (Fin d)) {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) :
    dangerZone b Q xR boundary xStar σ₁ ⊆ dangerZone b Q xR boundary xStar σ₂ :=
  fun _ hz ↦ ⟨hz.1, by linarith [hz.2, pow_le_pow_left₀ hσ₁ hσ 2]⟩

/-- Intersection of `dangerZone` over all `σ > 0` recovers the sublevel set
`{z ∈ boundary | V_{xR}(z) ≤ V_{xR}(xStar)}`. -/
theorem iInter_dangerZone_pos {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xR : EuclideanSpace ℝ (Fin d)) (boundary : Set (EuclideanSpace ℝ (Fin d)))
    (xStar : EuclideanSpace ℝ (Fin d)) :
    (⋂ (σ : ℝ) (_ : 0 < σ), dangerZone b Q xR boundary xStar σ) =
      {z ∈ boundary | fwQuasipotential b Q xR z ≤ fwQuasipotential b Q xR xStar} := by
  ext z; simp only [Set.mem_iInter, mem_dangerZone_iff, Set.mem_sep_iff]
  refine ⟨fun h ↦ ⟨(h 1 one_pos).1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩,
    fun ⟨hz, hle⟩ σ _ ↦ ⟨hz, hle.trans (le_add_of_nonneg_right (sq_nonneg σ))⟩⟩
  have hsq := (h (Real.sqrt ε) (Real.sqrt_pos.mpr hε)).2
  rwa [Real.sq_sqrt hε.le] at hsq

/-- When `xStar` minimizes `V_{xR}` along `boundary`, the vanishing-noise intersection
`⋂_{σ > 0} Z(σ)` equals the exact minimizer locus `{z ∈ boundary | V_{xR}(z) = V_{xR}(xStar)}`. -/
theorem iInter_dangerZone_eq_minSet_of_isMinOn {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xR : EuclideanSpace ℝ (Fin d)} {boundary : Set (EuclideanSpace ℝ (Fin d))}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (fwQuasipotential b Q xR) boundary xStar) :
    (⋂ (σ : ℝ) (_ : 0 < σ), dangerZone b Q xR boundary xStar σ) =
      {z ∈ boundary | fwQuasipotential b Q xR z = fwQuasipotential b Q xR xStar} := by
  rw [iInter_dangerZone_pos]
  ext z; simp only [Set.mem_sep_iff]
  exact ⟨fun ⟨hz, hle⟩ ↦ ⟨hz, le_antisymm hle (isMinOn_iff.mp hmin z hz)⟩,
    fun ⟨hz, heq⟩ ↦ ⟨hz, heq.le⟩⟩

/-- **Kramers exponential factor bounds across the danger zone**: if `xM` minimizes `V_{xR}` along
`boundary` and `xc σ ∈ Z(σ)` for all `σ > 0`, then `exp(σ⁻² V_{xR}(xc σ))` is sandwiched within a
constant factor `[1, e]` of the saddle Kramers factor `exp(σ⁻² V_{xR}(xM))`. -/
theorem kramers_exp_bounds_of_mem_dangerZone {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xR : EuclideanSpace ℝ (Fin d)} {boundary : Set (EuclideanSpace ℝ (Fin d))}
    {xM : EuclideanSpace ℝ (Fin d)} {xc : ℝ → EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (fwQuasipotential b Q xR) boundary xM)
    (hxc : ∀ σ > 0, xc σ ∈ dangerZone b Q xR boundary xM σ) {σ : ℝ} (hσ : 0 < σ) :
    Real.exp (σ⁻¹ ^ 2 * fwQuasipotential b Q xR xM) ≤
        Real.exp (σ⁻¹ ^ 2 * fwQuasipotential b Q xR (xc σ)) ∧
      Real.exp (σ⁻¹ ^ 2 * fwQuasipotential b Q xR (xc σ)) ≤
        Real.exp 1 * Real.exp (σ⁻¹ ^ 2 * fwQuasipotential b Q xR xM) := by
  obtain ⟨hmem, hupper⟩ := hxc σ hσ
  have hlower : fwQuasipotential b Q xR xM ≤ fwQuasipotential b Q xR (xc σ) :=
    isMinOn_iff.mp hmin (xc σ) hmem
  refine ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlower (sq_nonneg _)), ?_⟩
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmul : σ⁻¹ ^ 2 * (fwQuasipotential b Q xR xM + σ ^ 2) =
      1 + σ⁻¹ ^ 2 * fwQuasipotential b Q xR xM := by field_simp [hσ.ne']; ring
  linarith [mul_le_mul_of_nonneg_left hupper (sq_nonneg σ⁻¹)]

/-- **Preservation of Kramers' logarithmic asymptotic rate (`σ → 0⁺`)**: if `xM` minimizes `V_{xR}`
along `boundary` and `xc σ ∈ Z(σ)` for all `σ > 0`, then
`σ² log(exp(σ⁻² V_{xR}(xc σ))) → V_{xR}(xM)` as `σ → 0⁺`, even when `xc σ` avoids `xM`. -/
theorem tendsto_kramers_log_rate_of_mem_dangerZone {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xR : EuclideanSpace ℝ (Fin d)} {boundary : Set (EuclideanSpace ℝ (Fin d))}
    {xM : EuclideanSpace ℝ (Fin d)} {xc : ℝ → EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (fwQuasipotential b Q xR) boundary xM)
    (hxc : ∀ σ > 0, xc σ ∈ dangerZone b Q xR boundary xM σ) :
    Filter.Tendsto (fun σ ↦ σ ^ 2 * Real.log (Real.exp (σ⁻¹ ^ 2 * fwQuasipotential b Q xR (xc σ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fwQuasipotential b Q xR xM)) := by
  have hupper_lim : Filter.Tendsto (fun σ : ℝ ↦ fwQuasipotential b Q xR xM + σ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fwQuasipotential b Q xR xM)) := by
    have hc : Continuous (fun σ : ℝ ↦ fwQuasipotential b Q xR xM + σ ^ 2) :=
      continuous_const.add (continuous_pow 2)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    rw [Real.log_exp, show σ ^ 2 * (σ⁻¹ ^ 2 * fwQuasipotential b Q xR (xc σ)) =
      fwQuasipotential b Q xR (xc σ) by field_simp [hσ.ne']]
    exact isMinOn_iff.mp hmin (xc σ) (hxc σ hσ).1
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    rw [Real.log_exp, show σ ^ 2 * (σ⁻¹ ^ 2 * fwQuasipotential b Q xR (xc σ)) =
      fwQuasipotential b Q xR (xc σ) by field_simp [hσ.ne']]
    exact (hxc σ hσ).2

/-- **Prefactor-insensitive Kramers scaling across the danger zone (`σ → 0⁺`)**: if `meanExitTime`
is bounded between constant positive multiples `c₁, c₂ > 0` of `exp(σ⁻² V_{xR}(xc σ))` with
`xc σ ∈ Z(σ)`, then `σ² log(meanExitTime σ) → V_{xR}(xM)` as `σ → 0⁺`. -/
theorem tendsto_kramers_log_meanExitTime_of_mem_dangerZone {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xR : EuclideanSpace ℝ (Fin d)} {boundary : Set (EuclideanSpace ℝ (Fin d))}
    {xM : EuclideanSpace ℝ (Fin d)} {xc : ℝ → EuclideanSpace ℝ (Fin d)}
    {meanExitTime : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hmin : IsMinOn (fwQuasipotential b Q xR) boundary xM)
    (hxc : ∀ σ > 0, xc σ ∈ dangerZone b Q xR boundary xM σ)
    (hlo : ∀ σ > 0, c₁ * Real.exp (σ⁻¹ ^ 2 * fwQuasipotential b Q xR (xc σ)) ≤ meanExitTime σ)
    (hhi : ∀ σ > 0, meanExitTime σ ≤ c₂ * Real.exp (σ⁻¹ ^ 2 * fwQuasipotential b Q xR (xc σ))) :
    Filter.Tendsto (fun σ ↦ σ ^ 2 * Real.log (meanExitTime σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fwQuasipotential b Q xR xM)) := by
  have hlim_lo : Filter.Tendsto
      (fun σ : ℝ ↦ σ ^ 2 * Real.log c₁ + fwQuasipotential b Q xR xM)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fwQuasipotential b Q xR xM)) := by
    have hc : Continuous (fun σ : ℝ ↦ σ ^ 2 * Real.log c₁ + fwQuasipotential b Q xR xM) :=
      ((continuous_pow 2).mul continuous_const).add continuous_const
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_hi : Filter.Tendsto
      (fun σ : ℝ ↦ σ ^ 2 * Real.log c₂ + fwQuasipotential b Q xR xM + σ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fwQuasipotential b Q xR xM)) := by
    have hc : Continuous
        (fun σ : ℝ ↦ σ ^ 2 * Real.log c₂ + fwQuasipotential b Q xR xM + σ ^ 2) :=
      (((continuous_pow 2).mul continuous_const).add continuous_const).add (continuous_pow 2)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hexp_pos : 0 < Real.exp (σ⁻¹ ^ 2 * fwQuasipotential b Q xR (xc σ)) := Real.exp_pos _
    have hlog := Real.log_le_log (mul_pos hc₁ hexp_pos) (hlo σ hσ)
    rw [Real.log_mul hc₁.ne' hexp_pos.ne', Real.log_exp] at hlog
    have h1 := mul_le_mul_of_nonneg_left hlog (sq_nonneg σ)
    have h2 : σ ^ 2 * (σ⁻¹ ^ 2 * fwQuasipotential b Q xR (xc σ)) =
        fwQuasipotential b Q xR (xc σ) := by field_simp [hσ.ne']
    linarith [isMinOn_iff.mp hmin (xc σ) (hxc σ hσ).1]
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hexp_pos : 0 < Real.exp (σ⁻¹ ^ 2 * fwQuasipotential b Q xR (xc σ)) := Real.exp_pos _
    have htau_pos : 0 < meanExitTime σ := (mul_pos hc₁ hexp_pos).trans_le (hlo σ hσ)
    have hlog := Real.log_le_log htau_pos (hhi σ hσ)
    rw [Real.log_mul hc₂.ne' hexp_pos.ne', Real.log_exp] at hlog
    have h1 := mul_le_mul_of_nonneg_left hlog (sq_nonneg σ)
    have h2 : σ ^ 2 * (σ⁻¹ ^ 2 * fwQuasipotential b Q xR (xc σ)) =
        fwQuasipotential b Q xR (xc σ) := by field_simp [hσ.ne']
    linarith [(hxc σ hσ).2]

end DangerZone

/-! ### 4. Maier–Stein Weibull Exit Law and Extended $\mathcal{O}(\sigma^\mu)$ Scale -/

section MaierSteinWeibull

/-- Shape parameter `k(μ) = 2 / μ` of the Maier–Stein one-sided Weibull exit distribution. -/
noncomputable def maierSteinWeibullShape (μ : ℝ) : ℝ := 2 / μ

/-- Scale parameter `λ(μ, A, σ) = A^(-μ / 2) * σ^μ` of the Maier–Stein Weibull exit law. -/
noncomputable def maierSteinWeibullScale (μ A σ : ℝ) : ℝ := A ^ (-μ / 2) * σ ^ μ

/-- Probability law on `ℝ` of the basin-boundary first-exit distance in the saddle-avoidance regime
`0 < μ < 1`, constructed from `TauCeti.Probability.weibullMeasure`. -/
noncomputable def maierSteinExitMeasure (μ A σ : ℝ) : Measure ℝ :=
  TauCeti.Probability.weibullMeasure (maierSteinWeibullShape μ) (maierSteinWeibullScale μ A σ)

/-- Real-valued probability density `ρ(y; μ, A, σ)` of the Maier–Stein Weibull exit law. -/
noncomputable def maierSteinExitPDF (μ A σ y : ℝ) : ℝ :=
  TauCeti.Probability.weibullPDFReal (maierSteinWeibullShape μ) (maierSteinWeibullScale μ A σ) y

/-- Unique mode `y_mode(μ, A, σ) = A^(-μ / 2) * (1 - μ / 2)^(μ / 2) * σ^μ` of the Maier–Stein
Weibull exit density in the saddle-avoidance regime `0 < μ < 1`. -/
noncomputable def maierSteinWeibullMode (μ A σ : ℝ) : ℝ :=
  A ^ (-μ / 2) * (1 - μ / 2) ^ (μ / 2) * σ ^ μ

theorem maierSteinWeibullShape_def : maierSteinWeibullShape = fun μ ↦ 2 / μ := by rfl
@[simp, grind =]
theorem maierSteinWeibullShape_apply (μ : ℝ) : maierSteinWeibullShape μ = 2 / μ := by rfl

theorem maierSteinWeibullScale_def :
    maierSteinWeibullScale = fun μ A σ ↦ A ^ (-μ / 2) * σ ^ μ := by rfl
@[simp, grind =]
theorem maierSteinWeibullScale_apply (μ A σ : ℝ) :
    maierSteinWeibullScale μ A σ = A ^ (-μ / 2) * σ ^ μ := by rfl

theorem maierSteinExitMeasure_def : maierSteinExitMeasure = fun μ A σ ↦
    TauCeti.Probability.weibullMeasure (maierSteinWeibullShape μ)
      (maierSteinWeibullScale μ A σ) := by rfl
@[grind =]
theorem maierSteinExitMeasure_apply (μ A σ : ℝ) :
    maierSteinExitMeasure μ A σ =
      TauCeti.Probability.weibullMeasure (maierSteinWeibullShape μ)
        (maierSteinWeibullScale μ A σ) := by rfl

theorem maierSteinExitPDF_def : maierSteinExitPDF = fun μ A σ y ↦
    TauCeti.Probability.weibullPDFReal (maierSteinWeibullShape μ)
      (maierSteinWeibullScale μ A σ) y := by rfl
@[grind =]
theorem maierSteinExitPDF_apply (μ A σ y : ℝ) :
    maierSteinExitPDF μ A σ y =
      TauCeti.Probability.weibullPDFReal (maierSteinWeibullShape μ)
        (maierSteinWeibullScale μ A σ) y := by rfl

theorem maierSteinWeibullMode_def :
    maierSteinWeibullMode = fun μ A σ ↦ A ^ (-μ / 2) * (1 - μ / 2) ^ (μ / 2) * σ ^ μ := by rfl
@[grind =]
theorem maierSteinWeibullMode_apply (μ A σ : ℝ) :
    maierSteinWeibullMode μ A σ = A ^ (-μ / 2) * (1 - μ / 2) ^ (μ / 2) * σ ^ μ := by rfl

/-- For `0 < μ`, the Weibull shape parameter `2 / μ` is strictly positive. -/
theorem maierSteinWeibullShape_pos {μ : ℝ} (hμ : 0 < μ) : 0 < maierSteinWeibullShape μ :=
  div_pos two_pos hμ

/-- In the saddle-avoidance regime `0 < μ < 1`, the Weibull shape satisfies `2 < 2 / μ`. -/
theorem two_lt_maierSteinWeibullShape {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    2 < maierSteinWeibullShape μ := by
  rw [maierSteinWeibullShape_apply, lt_div_iff₀ hμ0]; linarith

/-- For `0 < A` and `0 < σ`, the Weibull scale `A^(-μ / 2) * σ^μ` is strictly positive. -/
theorem maierSteinWeibullScale_pos (μ : ℝ) {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    0 < maierSteinWeibullScale μ A σ :=
  mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hσ _)

/-- For `0 < μ`, `0 < A`, and `0 < σ`, `maierSteinExitMeasure μ A σ` is a genuine probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_maierSteinExitMeasure {μ A σ : ℝ} (hμ : 0 < μ) (hA : 0 < A)
    (hσ : 0 < σ) : IsProbabilityMeasure (maierSteinExitMeasure μ A σ) := by
  rw [maierSteinExitMeasure_apply]
  exact TauCeti.Probability.isProbabilityMeasure_weibullMeasure
    (maierSteinWeibullShape_pos hμ) (maierSteinWeibullScale_pos μ hA hσ)

/-- Concrete instantiation at the paper's FHN benchmark `ε = 0.1`, `β = 3`, `A = 1.23`,
`σ = 0.119`: `maierSteinExitMeasure (fhnMu 0.1 3) 1.23 0.119` is a probability measure. -/
theorem isProbabilityMeasure_maierSteinExitMeasure_fhnBenchmark :
    IsProbabilityMeasure (maierSteinExitMeasure (fhnMu 0.1 3) 1.23 0.119) :=
  isProbabilityMeasure_maierSteinExitMeasure (fhnMu_pos (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

/-- The Maier–Stein Weibull exit density vanishes at the saddle `y = 0` (repulsion from `x_M`). -/
@[simp, grind =]
theorem maierSteinExitPDF_zero (μ A σ : ℝ) : maierSteinExitPDF μ A σ 0 = 0 := by
  rw [maierSteinExitPDF_apply, TauCeti.Probability.weibullPDFReal_of_nonpos le_rfl]

/-- The one-sided Maier–Stein Weibull exit density vanishes on `(-∞, 0]`. -/
theorem maierSteinExitPDF_of_nonpos {y : ℝ} (hy : y ≤ 0) (μ A σ : ℝ) :
    maierSteinExitPDF μ A σ y = 0 := by
  rw [maierSteinExitPDF_apply, TauCeti.Probability.weibullPDFReal_of_nonpos hy]

private lemma maierSteinWeibullScale_rpow_shape {μ A σ : ℝ} (hμ : 0 < μ) (hA : 0 < A)
    (hσ : 0 < σ) :
    maierSteinWeibullScale μ A σ ^ maierSteinWeibullShape μ = σ ^ 2 / A := by
  rw [maierSteinWeibullScale_apply, maierSteinWeibullShape_apply,
    Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hσ.le _),
    ← Real.rpow_mul hA.le, ← Real.rpow_mul hσ.le,
    show -μ / 2 * (2 / μ) = -1 by field_simp [hμ.ne'],
    show μ * (2 / μ) = 2 by field_simp [hμ.ne'],
    Real.rpow_neg_one, Real.rpow_two, inv_mul_eq_div]

/-- Explicit Maier–Stein density formula `(2 A / (μ σ²)) y^(2 / μ - 1) exp(-A y^(2 / μ) / σ²)` on
`(0, ∞)` for `0 < μ`, `0 < A`, `0 < σ`. -/
theorem maierSteinExitPDF_of_pos_eq {μ A σ y : ℝ} (hμ : 0 < μ) (hA : 0 < A) (hσ : 0 < σ)
    (hy : 0 < y) :
    maierSteinExitPDF μ A σ y =
      (2 * A / (μ * σ ^ 2)) * y ^ (2 / μ - 1) * Real.exp (-A * y ^ (2 / μ) / σ ^ 2) := by
  have hk : 0 < maierSteinWeibullShape μ := maierSteinWeibullShape_pos hμ
  have hlam : 0 < maierSteinWeibullScale μ A σ := maierSteinWeibullScale_pos μ hA hσ
  have hlam_pow := maierSteinWeibullScale_rpow_shape hμ hA hσ
  rw [maierSteinExitPDF_apply, TauCeti.Probability.weibullPDFReal_of_pos hk hlam hy,
    Real.div_rpow hy.le hlam.le, Real.div_rpow hy.le hlam.le, Real.rpow_sub_one hlam.ne',
    hlam_pow]
  rw [maierSteinWeibullShape_apply]
  have hexp : -(y ^ (2 / μ) / (σ ^ 2 / A)) = -A * y ^ (2 / μ) / σ ^ 2 := by
    field_simp [hA.ne', hσ.ne']
  rw [hexp]; field_simp [hμ.ne', hA.ne', hσ.ne', hlam.ne']

/-- Explicit cumulative distribution function `1 - exp(-A y^(2 / μ) / σ²)` of
`maierSteinExitMeasure μ A σ` on `(0, ∞)`. -/
theorem cdf_maierSteinExitMeasure_of_pos {μ A σ y : ℝ} (hμ : 0 < μ) (hA : 0 < A) (hσ : 0 < σ)
    (hy : 0 < y) :
    ProbabilityTheory.cdf (maierSteinExitMeasure μ A σ) y =
      1 - Real.exp (-A * y ^ (2 / μ) / σ ^ 2) := by
  have hk : 0 < maierSteinWeibullShape μ := maierSteinWeibullShape_pos hμ
  have hlam : 0 < maierSteinWeibullScale μ A σ := maierSteinWeibullScale_pos μ hA hσ
  rw [maierSteinExitMeasure_apply, TauCeti.Probability.cdf_weibullMeasure_eq hk hlam y,
    ite_eq_right_iff.mpr fun hle ↦ False.elim (hy.not_ge hle), Real.div_rpow hy.le hlam.le,
    maierSteinWeibullScale_rpow_shape hμ hA hσ, maierSteinWeibullShape_apply]
  congr 2; field_simp [hA.ne', hσ.ne']

/-- Expressing `maierSteinWeibullMode` in terms of `maierSteinWeibullScale`. -/
theorem maierSteinWeibullMode_eq_scale_mul (μ A σ : ℝ) :
    maierSteinWeibullMode μ A σ = maierSteinWeibullScale μ A σ * (1 - μ / 2) ^ (μ / 2) := by
  rw [maierSteinWeibullMode_apply, maierSteinWeibullScale_apply]; ring

/-- In the saddle-avoidance regime `μ < 1` with `0 < A` and `0 < σ`, the exit mode is strictly
positive (`0 < maierSteinWeibullMode μ A σ`). -/
theorem maierSteinWeibullMode_pos {μ A σ : ℝ} (hμ1 : μ < 1) (hA : 0 < A) (hσ : 0 < σ) :
    0 < maierSteinWeibullMode μ A σ := by
  rw [maierSteinWeibullMode_eq_scale_mul]
  exact mul_pos (maierSteinWeibullScale_pos μ hA hσ) (Real.rpow_pos_of_pos (by linarith) _)

/-- Strict positivity of the exit mode at the paper's FHN benchmark `(fhnMu 0.1 3, 1.23, 0.119)`. -/
theorem maierSteinWeibullMode_fhnBenchmark_pos :
    0 < maierSteinWeibullMode (fhnMu 0.1 3) 1.23 0.119 :=
  maierSteinWeibullMode_pos fhnMu_zero_point_one_lt_one (by norm_num) (by norm_num)

private lemma rpow_mul_exp_neg_lt_self {u u₀ : ℝ} (hu : 0 < u) (hu₀ : 0 < u₀) (hne : u ≠ u₀) :
    u ^ u₀ * Real.exp (-u) < u₀ ^ u₀ * Real.exp (-u₀) := by
  have hsub_ne : u / u₀ - 1 ≠ 0 :=
    fun h0 ↦ hne ((div_eq_one_iff_eq hu₀.ne').mp (sub_eq_zero.mp h0))
  have hexp_lt : u / u₀ < Real.exp (u / u₀ - 1) := by
    simpa using Real.add_one_lt_exp hsub_ne
  have hrpow_lt : (u / u₀) ^ u₀ < (Real.exp (u / u₀ - 1)) ^ u₀ :=
    Real.rpow_lt_rpow (div_pos hu hu₀).le hexp_lt hu₀
  rw [Real.div_rpow hu.le hu₀.le, ← Real.exp_mul,
    show (u / u₀ - 1) * u₀ = u - u₀ by field_simp [hu₀.ne']] at hrpow_lt
  have hfac_pos : 0 < u₀ ^ u₀ * Real.exp (-u) :=
    mul_pos (Real.rpow_pos_of_pos hu₀ u₀) (Real.exp_pos _)
  have hmul := mul_lt_mul_of_pos_right hrpow_lt hfac_pos
  have hlhs : u ^ u₀ / u₀ ^ u₀ * (u₀ ^ u₀ * Real.exp (-u)) = u ^ u₀ * Real.exp (-u) := by
    field_simp [(Real.rpow_pos_of_pos hu₀ u₀).ne']
  have hrhs : Real.exp (u - u₀) * (u₀ ^ u₀ * Real.exp (-u)) = u₀ ^ u₀ * Real.exp (-u₀) := by
    rw [mul_comm (u₀ ^ u₀), ← mul_assoc, ← Real.exp_add,
      show u - u₀ + -u = -u₀ by ring, mul_comm]
  rwa [hlhs, hrhs] at hmul

/-- **Unique strict global mode of the Maier–Stein Weibull exit density**: for `0 < μ < 1`, `0 < A`,
and `0 < σ`, `maierSteinExitPDF μ A σ` achieves its unique strict global maximum over `ℝ` at
`maierSteinWeibullMode μ A σ`. -/
theorem maierSteinExitPDF_lt_mode {μ A σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hA : 0 < A)
    (hσ : 0 < σ) {y : ℝ} (hy : y ≠ maierSteinWeibullMode μ A σ) :
    maierSteinExitPDF μ A σ y < maierSteinExitPDF μ A σ (maierSteinWeibullMode μ A σ) := by
  let k : ℝ := maierSteinWeibullShape μ
  let lam : ℝ := maierSteinWeibullScale μ A σ
  let m : ℝ := maierSteinWeibullMode μ A σ
  have hk : 0 < k := maierSteinWeibullShape_pos hμ0
  have hlam : 0 < lam := maierSteinWeibullScale_pos μ hA hσ
  have hm : 0 < m := maierSteinWeibullMode_pos hμ1 hA hσ
  rcases le_or_gt y 0 with hy_le | hy_pos
  · rw [maierSteinExitPDF_of_nonpos hy_le, maierSteinExitPDF_apply]
    exact (TauCeti.Probability.weibullPDFReal_pos_iff hk hlam).mpr hm
  · let u₀ : ℝ := 1 - μ / 2
    have hu₀ : 0 < u₀ := by dsimp [u₀]; linarith
    have hk_rel : (k - 1) / k = u₀ := by
      dsimp [k, u₀]; rw [maierSteinWeibullShape_apply]; field_simp [hμ0.ne']
    have hm_div : m / lam = u₀ ^ (μ / 2) := by
      dsimp [m, lam, u₀]; rw [maierSteinWeibullMode_eq_scale_mul]
      exact mul_div_cancel_left₀ _ hlam.ne'
    have hm_rpow : (m / lam) ^ k = u₀ := by
      rw [hm_div, ← Real.rpow_mul hu₀.le]
      dsimp [k]; rw [maierSteinWeibullShape_apply,
        show μ / 2 * (2 / μ) = 1 by field_simp [hμ0.ne'], Real.rpow_one]
    let u : ℝ := (y / lam) ^ k
    have hu : 0 < u := Real.rpow_pos_of_pos (div_pos hy_pos hlam) k
    have hu_ne : u ≠ u₀ := by
      intro heq
      have h1 : ((y / lam) ^ k) ^ (1 / k) = ((m / lam) ^ k) ^ (1 / k) := by
        dsimp [u] at heq; rw [heq, hm_rpow]
      rw [← Real.rpow_mul (div_pos hy_pos hlam).le, ← Real.rpow_mul (div_pos hm hlam).le,
        mul_one_div_cancel hk.ne', Real.rpow_one, Real.rpow_one] at h1
      exact hy ((div_left_inj₀ hlam.ne').mp h1)
    have hpdf_eq (z : ℝ) (hz : 0 < z) :
        maierSteinExitPDF μ A σ z =
          (k / lam) * (((z / lam) ^ k) ^ u₀ * Real.exp (-((z / lam) ^ k))) := by
      rw [maierSteinExitPDF_apply]
      change TauCeti.Probability.weibullPDFReal k lam z = _
      rw [TauCeti.Probability.weibullPDFReal_of_pos hk hlam hz,
        ← Real.rpow_mul (div_pos hz hlam).le, ← hk_rel,
        mul_div_cancel₀ _ hk.ne', mul_assoc]
    rw [hpdf_eq y hy_pos, hpdf_eq m hm, hm_rpow]
    exact mul_lt_mul_of_pos_left (rpow_mul_exp_neg_lt_self hu hu₀ hu_ne) (div_pos hk hlam)

/-- Concrete instantiation of the strict global mode theorem at the paper's FHN benchmark
`(fhnMu 0.1 3, 1.23, 0.119)`. -/
theorem maierSteinExitPDF_fhnBenchmark_lt_mode {y : ℝ}
    (hy : y ≠ maierSteinWeibullMode (fhnMu 0.1 3) 1.23 0.119) :
    maierSteinExitPDF (fhnMu 0.1 3) 1.23 0.119 y <
      maierSteinExitPDF (fhnMu 0.1 3) 1.23 0.119
        (maierSteinWeibullMode (fhnMu 0.1 3) 1.23 0.119) :=
  maierSteinExitPDF_lt_mode (fhnMu_pos (by norm_num) (by norm_num)) fhnMu_zero_point_one_lt_one
    (by norm_num) (by norm_num) hy

/-- **Exact `O(σ^μ)` scaling law of the exit mode**: dividing `maierSteinWeibullMode μ A σ` by
`σ^μ` (`0 < σ`) yields the `σ`-independent prefactor `A^(-μ / 2) * (1 - μ / 2)^(μ / 2)`. -/
theorem maierSteinWeibullMode_div_rpow (μ A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    maierSteinWeibullMode μ A σ / σ ^ μ = A ^ (-μ / 2) * (1 - μ / 2) ^ (μ / 2) := by
  rw [maierSteinWeibullMode_apply]
  exact mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hσ μ).ne'

/-- **Extended lengthscale separation (`y_mode(σ) / σ → +∞` as `σ → 0⁺`)**: for `μ < 1` and
`0 < A`, the exit mode `maierSteinWeibullMode μ A σ` dominates the classical `O(σ)` lengthscale as
`σ → 0⁺`. -/
theorem tendsto_maierSteinWeibullMode_div_sigma_atTop {μ A : ℝ} (hμ1 : μ < 1) (hA : 0 < A) :
    Filter.Tendsto (fun σ ↦ maierSteinWeibullMode μ A σ / σ)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  let C : ℝ := A ^ (-μ / 2) * (1 - μ / 2) ^ (μ / 2)
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos (by linarith) _)
  refine (Filter.Tendsto.const_mul_atTop hC
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : μ - 1 < 0))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  rw [maierSteinWeibullMode_apply, mul_div_assoc, ← Real.rpow_sub_one hσ.ne']

/-- **Vanishing-noise saddle convergence (`y_mode(σ) → 0` as `σ → 0⁺`)**: for `0 < μ`, the exit
mode still converges to `0` (at rate `σ^μ`) as `σ → 0⁺`. -/
theorem tendsto_maierSteinWeibullMode_nhds_zero {μ : ℝ} (hμ0 : 0 < μ) (A : ℝ) :
    Filter.Tendsto (fun σ ↦ maierSteinWeibullMode μ A σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hrpow : Filter.Tendsto (fun σ : ℝ ↦ σ ^ μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hμ0
  simpa [maierSteinWeibullMode_apply] using
    hrpow.const_mul (A ^ (-μ / 2) * (1 - μ / 2) ^ (μ / 2))

/-- **Singular fast-slow limit (`μ → 0⁺` at fixed `0 < σ`)**: for fixed `0 < A` and `0 < σ`, as
`μ → 0⁺` (`ε → 0⁺`), `maierSteinWeibullMode μ A σ → 1`, demonstrating non-commutativity of the
limits `σ → 0⁺` and `μ → 0⁺`. -/
theorem tendsto_maierSteinWeibullMode_mu_zero {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    Filter.Tendsto (fun μ ↦ maierSteinWeibullMode μ A σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h1 : ContinuousAt (fun μ : ℝ ↦ A ^ (-μ / 2)) 0 :=
    ((Real.continuous_const_rpow hA.ne').comp (continuous_id.neg.div_const 2)).continuousAt
  have h2 : ContinuousAt (fun μ : ℝ ↦ (1 - μ / 2) ^ (μ / 2)) 0 :=
    (continuousAt_const.sub (continuousAt_id.div_const 2)).rpow
      (continuousAt_id.div_const 2) (Or.inl (by norm_num))
  have h3 : ContinuousAt (fun μ : ℝ ↦ σ ^ μ) 0 :=
    (Real.continuous_const_rpow hσ.ne').continuousAt
  have hprod : ContinuousAt (fun μ : ℝ ↦ maierSteinWeibullMode μ A σ) 0 := by
    simp_rw [maierSteinWeibullMode_apply]; exact (h1.mul h2).mul h3
  have hval : maierSteinWeibullMode 0 A σ = 1 := by simp [maierSteinWeibullMode_apply]
  exact (hval ▸ hprod.tendsto).mono_left nhdsWithin_le_nhds

end MaierSteinWeibull

/-! ### 5. COMP Freidlin–Wentzell Action Pullback Under $(2\sqrt{x}, 2\sqrt{y})$ -/

section CompActionPullback

/-- **Freidlin–Wentzell action covariance invariance for the COMP system**: for every `0 < T`,
`ε : ℝ`, and `C¹` trajectory `φ : [0, T] → ℝ²` remaining in the positive coexistence quadrant
`compPosQuadrant`, the multiplicative-noise action
`fwActionC1 T (compPaperDrift ε) compCovariance φ` equals the unit-covariance additive-noise action
of `compSqrtMap ∘ φ` under `compTransformedItoDrift ε 0`. -/
theorem fwActionC1_compPaperDrift_eq_transformed {T : ℝ} (hT : 0 < T) (ε : ℝ)
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffOn ℝ 1 φ (Set.Icc 0 T))
    (hφPos : φ '' Set.Icc 0 T ⊆ compPosQuadrant) :
    fwActionC1 T (compPaperDrift ε) compCovariance φ =
      fwActionC1 T (compTransformedItoDrift ε 0) (fun _ ↦ 1) (compSqrtMap ∘ φ) := by
  symm
  refine fwActionC1_comp_on (U := compPosQuadrant) hT hφ hφPos
    (fun z hz ↦ ((contDiffOn_compSqrtMap (n := 1)).contDiffAt
      (isOpen_compPosQuadrant.mem_nhds hz)).differentiableAt one_ne_zero)
    (fun t ht ↦ ?_)
    (fun t ht ↦ compSqrtMap_covariance_flattening (hφPos ⟨t, ht, rfl⟩))
    (fun t ht ↦ ?_)
  · have hz : φ t ∈ compPosQuadrant := hφPos ⟨t, ht, rfl⟩
    rw [compTransformedItoDrift_zero_sigma_eq_fderiv ε (mapsTo_compSqrtMap_compPosQuadrant hz),
      compSqInv_compSqrtMap (compPosQuadrant_subset_compNonnegQuadrant hz)]
  · have hz : φ t ∈ compPosQuadrant := hφPos ⟨t, ht, rfl⟩
    obtain ⟨hz0, hz1⟩ := (mem_compPosQuadrant_iff (φ t)).mp hz
    rw [jacobianMatrix_compSqrtMap hz, Matrix.det_diagonal]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, isUnit_iff_ne_zero]
    exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr hz0).ne')
      (inv_ne_zero (Real.sqrt_pos.mpr hz1).ne')

/-- Explicit Euclidean-norm integral representation of the COMP Freidlin–Wentzell action in
Lamperti coordinates `(2 √x, 2 √y)` along interior `C¹` trajectories. -/
theorem fwActionC1_compPaperDrift_eq_euclidean_integral {T : ℝ} (hT : 0 < T) (ε : ℝ)
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffOn ℝ 1 φ (Set.Icc 0 T))
    (hφPos : φ '' Set.Icc 0 T ⊆ compPosQuadrant) :
    fwActionC1 T (compPaperDrift ε) compCovariance φ =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
        ‖derivWithin (compSqrtMap ∘ φ) (Set.Icc 0 T) t -
          compTransformedItoDrift ε 0 (compSqrtMap (φ t))‖ ^ 2 := by
  rw [fwActionC1_compPaperDrift_eq_transformed hT ε hφ hφPos, fwActionC1_const_one]
  rfl

end CompActionPullback

end Papers.arxiv_2311_10231
