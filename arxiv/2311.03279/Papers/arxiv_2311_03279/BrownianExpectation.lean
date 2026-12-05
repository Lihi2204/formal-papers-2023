module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Lin He, Lisa Wang, "A
   representation for the Expected Signature of Brownian motion up to the first exit time of the
   planar unit disc", arXiv:2311.03279v1, https://arxiv.org/abs/2311.03279v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03279.BrownianSignature
public import Papers.arxiv_2311_03279.LeadingOrder

import PaperLib.Probability.Martingale.Semimartingale.PredictableVanishing
import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.StochasticInterval

/-!
# Stopped Brownian Expectation Identity, Equivariance, and Spectral Representation

Establishes $L^1$ running-maximum domination and integrability of the stopped planar Brownian
Stratonovich signature $S(A[B^z])_{0,\tau_{\mathbb{D}}}$ up to the first exit time
$\tau_{\mathbb{D}}$ of `unitDisc`, proves the Lyons–Ni expectation identity
$\mathbb{E}[S(B^z)_{0,\tau_{\mathbb{D}}}] = \Phi_{\mathbb{D}}(z)$ (Section 2 Lyons–Ni PDE and
boundary condition),
and deduces the full paper theorems directly on genuine `IsIndepBrownian` signatures:

- Lemma 2.1: `expectedStoppedLinearBrownianSig_eq_tensorExtend`,
  `expectedStoppedLinearBrownianSig_eq_tensorExtend_expectedSigDisc`.
- Lemma 3.1 and Corollary 3.2:
  `expectedStoppedBrownianSig_orthRotatedProcess`,
  `expectedStoppedLinearBrownianSig_rotEuclidean`, `expectedStoppedBrownianSig_rotEuclidean`,
  `expectedStoppedBrownianSig_polarPoint`.
- Lemma 3.8: `expectedStoppedBrownianSig_neg`,
  `expectedStoppedBrownianSig_neg_eq_linear`, `isParitySymmetricSeq_radialCoeff`.
- Theorem 3.14, Corollary 3.15, and Example 3.16:
  `expectedStoppedBrownianSig_polarPoint_eq_series`, `expectedStoppedBrownianSig_eq_series`,
  `expectedStoppedBrownianSig_polarPoint_eq_tsum`, `expectedStoppedBrownianSig_eq_tsum`,
  `homogeneousProj_expectedStoppedBrownianSig_polarPoint`,
  `exampleE44Cartesian_eq_stoppedBrownianSig_homogeneousComponent`, and the interior open-disc
  $1/2^n$ discrepancy `unscaled_mainTheorem_formula_ne_expectedStoppedBrownianSig`.

## Main declarations

- `Papers.arxiv_2311_03279.integrable_coeff_stoppedBrownianSig`,
  `Papers.arxiv_2311_03279.integrable_coeff_stoppedLinearBrownianSig`,
  `Papers.arxiv_2311_03279.expectedStoppedBrownianSig_eq_expectedSigDisc`.
- `Papers.arxiv_2311_03279.expectedStoppedLinearBrownianSig_eq_tensorExtend`,
  `Papers.arxiv_2311_03279.expectedStoppedLinearBrownianSig_eq_tensorExtend_expectedSigDisc`,
  `Papers.arxiv_2311_03279.expectedStoppedBrownianSig_orthRotatedProcess`,
  `Papers.arxiv_2311_03279.expectedStoppedLinearBrownianSig_rotEuclidean`,
  `Papers.arxiv_2311_03279.expectedStoppedBrownianSig_rotEuclidean`,
  `Papers.arxiv_2311_03279.expectedStoppedBrownianSig_polarPoint`,
  `Papers.arxiv_2311_03279.expectedStoppedBrownianSig_neg`,
  `Papers.arxiv_2311_03279.expectedStoppedBrownianSig_neg_eq_linear`,
  `Papers.arxiv_2311_03279.isParitySymmetricSeq_radialCoeff`.
- `Papers.arxiv_2311_03279.expectedStoppedBrownianSig_polarPoint_eq_series`,
  `Papers.arxiv_2311_03279.expectedStoppedBrownianSig_eq_series`,
  `Papers.arxiv_2311_03279.expectedStoppedBrownianSig_polarPoint_eq_tsum`,
  `Papers.arxiv_2311_03279.expectedStoppedBrownianSig_eq_tsum`,
  `Papers.arxiv_2311_03279.homogeneousProj_expectedStoppedBrownianSig_polarPoint`,
  `Papers.arxiv_2311_03279.exampleE44Cartesian_eq_stoppedBrownianSig_homogeneousComponent`,
  `Papers.arxiv_2311_03279.unscaled_mainTheorem_formula_ne_expectedStoppedBrownianSig`.

## Source correspondence

- `main.tex` (`arXiv:2311.03279v1`, Sections 2–3):
  - Section 2 (Lyons–Ni PDE and boundary condition):
    `expectedStoppedBrownianSig_eq_expectedSigDisc`.
  - Lemma 2.1: `expectedStoppedLinearBrownianSig_eq_tensorExtend`,
    `expectedStoppedLinearBrownianSig_eq_tensorExtend_expectedSigDisc`.
  - Lemma 3.1, Corollary 3.2: `expectedStoppedBrownianSig_rotEuclidean`,
    `expectedStoppedBrownianSig_polarPoint`.
  - Lemma 3.8: `expectedStoppedBrownianSig_neg`,
    `expectedStoppedBrownianSig_neg_eq_linear`, `isParitySymmetricSeq_radialCoeff`.
  - Theorem 3.14: `expectedStoppedBrownianSig_polarPoint_eq_series`,
    `expectedStoppedBrownianSig_eq_series`, `expectedStoppedBrownianSig_polarPoint_eq_tsum`,
    `expectedStoppedBrownianSig_eq_tsum`,
    `unscaled_mainTheorem_formula_ne_expectedStoppedBrownianSig`.
  - Corollary 3.15, Example 3.16:
    `homogeneousProj_expectedStoppedBrownianSig_polarPoint`,
    `exampleE44Cartesian_eq_stoppedBrownianSig_homogeneousComponent`.

## Formalization notes

- The displayed formula of Theorem 3.14 in `arXiv:2311.03279v1` omits the $1 / 2^n$ scaling
  factor from Lemma 3.9; see `expectedStoppedBrownianSig_polarPoint_eq_series` (repaired) and
  `unscaled_mainTheorem_formula_ne_expectedStoppedBrownianSig` (counterexample on
  `expectedStoppedBrownianSig` at $z = (1/2, 0)^T \in \mathbb{D}$), as well as `README.md`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2311_03279

/-! ### 1. L² / L¹ Running-Maximum Domination for Stopped Brownian Signatures -/

private def canDisp' (z : EuclideanSpace ℝ (Fin 2)) :
    ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  euclideanDisplacedProcess z (multiWienerCoord (κ := Fin 2))

private def canExit' (z : EuclideanSpace ℝ (Fin 2)) :
    MultiWienerSpace (Fin 2) → WithTop ℝ≥0 :=
  firstExitTime (canDisp' z) unitDisc

private lemma isIndepBrownian_can :
    IsIndepBrownian (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2)) := by
  have heqW : (multiWienerCoord (κ := Fin 2)) = piGluedWienerProcess (Fin 2) := by
    ext k t ω; rfl
  have heqP : multiWienerMeasure (Fin 2) = piGluedWienerMeasure (Fin 2) := rfl
  rw [heqW, heqP]; exact isIndepBrownian_piGluedWienerProcess (Fin 2)

private lemma isStoppingTime_canExit' (z : EuclideanSpace ℝ (Fin 2)) :
    IsStoppingTime (multiWienerFiltration (Fin 2)) (canExit' z) :=
  (adapted_euclideanDisplacedProcess z adapted_multiWienerCoord).isStoppingTime_firstExitTime
    (fun ω ↦ continuous_euclideanDisplacedProcess z fun i ↦ continuous_multiWienerCoord i ω)
    Metric.isOpen_ball

private lemma ae_canExit'_lt_top (z : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), canExit' z ω < ⊤ :=
  isIndepBrownian_can.ae_firstExitTime_lt_top_of_isBounded z Metric.isBounded_ball

private lemma canDisp'_mem_closedUnitDisc_of_le {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ closedUnitDisc) {s : ℝ≥0} {ω : MultiWienerSpace (Fin 2)}
    (hs : (s : WithTop ℝ≥0) ≤ canExit' z ω) :
    canDisp' z s ω ∈ closedUnitDisc := by
  have h0 : canDisp' z 0 ω ∈ closure unitDisc := by
    rw [unitDisc_def, closure_ball 0 one_ne_zero, ← closedUnitDisc_def]
    have hz0 := euclideanDisplacedProcess_zero_of_eq_zero z
      (W := multiWienerCoord (κ := Fin 2)) (ω := ω) fun i ↦ multiWienerCoord_zero i ω
    simpa [canDisp', hz0] using hz
  have hcont := continuous_euclideanDisplacedProcess z fun i ↦ continuous_multiWienerCoord i ω
  have hc := mem_closure_of_le_firstExitTime hcont h0 hs
  rwa [unitDisc_def, closure_ball 0 one_ne_zero, ← closedUnitDisc_def] at hc

private lemma ae_canDisp'_at_exit_mem_unitCircle {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ unitDisc) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)),
      canDisp' z ((canExit' z ω).untopD 0) ω ∈ unitCircle := by
  filter_upwards [ae_canExit'_lt_top z] with ω hτ
  have hc : Continuous (fun t ↦ canDisp' z t ω) :=
    continuous_euclideanDisplacedProcess z fun i ↦ continuous_multiWienerCoord i ω
  have h0 : canDisp' z 0 ω ∈ unitDisc := by
    simpa [canDisp', euclideanDisplacedProcess_zero_of_eq_zero z
      fun i ↦ multiWienerCoord_zero i ω] using hz
  have hf := mem_frontier_of_firstExitTime_lt_top
    (by rw [unitDisc_def]; exact Metric.isOpen_ball) hc h0 hτ
  rwa [unitDisc_def, frontier_ball (0 : _) one_ne_zero, ← unitCircle_def] at hf

private lemma locallyBrownianIntegrable_of_isMultiLocalIto {κ : Type*} [Fintype κ]
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) :
    LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) X := by
  refine locallyBrownianIntegrable_iff_nat.mpr ⟨hX.isStronglyPredictable_X, fun n ↦ ?_⟩
  filter_upwards [hX.ae_continuous_X] with ω hc
  rw [← NNReal.coe_natCast n, NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hfin : IsFiniteMeasure (nnvolume.restrict (Ioc 0 (n : ℝ≥0))) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t : ℝ≥0 ↦ X t ω) hc.continuousOn (s := Icc 0 (n : ℝ≥0))
  exact MemLp.of_bound hc.measurable.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hC t ⟨zero_le, ht.2⟩)

private lemma brownianIntegrable_stopped_wienerStrat {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ closedUnitDisc) (l : List (Fin 2)) :
    BrownianIntegrable (multiWienerFiltration (Fin 2)) (multiWienerMeasure (Fin 2))
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ canExit' z ω then
        wienerStratIterated 1 l t ω else 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ≥0,
      ∫ p, (if (p.1 : WithTop ℝ≥0) ≤ canExit' z p.2 then
        wienerStratIterated 1 l p.1 p.2 else 0) ^ 2
        ∂((timeMeasure T).prod (multiWienerMeasure (Fin 2))) ≤ C := by
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  have hτ := isStoppingTime_canExit' z
  let H : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
    fun t ω ↦ if (t : WithTop ℝ≥0) ≤ canExit' z ω then wienerStratIterated 1 l t ω else 0
  have hpred : IsStronglyPredictable ℱ H :=
    (isMultiLocalItoProcess_wienerStratIterated 1 l).isStronglyPredictable_X.ite_le hτ
  obtain ⟨C, hC_nn, hC⟩ := exists_lintegral_stopped_sq_le hz l
  have hmem : ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) ∧
      ∫ p, (Function.uncurry H p) ^ 2 ∂((timeMeasure T).prod P) ≤ C := fun T ↦ by
    have hsm : StronglyMeasurable (Function.uncurry H) :=
      hpred.mono ℱ.predictable_le_prod
    have htime_eq : (timeMeasure T : Measure ℝ≥0) = nnvolume.restrict (Ioc 0 T) := by
      rw [timeMeasure_def, nnvolume_def]
    have hsq_eq : (fun p : ℝ≥0 × MultiWienerSpace (Fin 2) ↦
        ENNReal.ofReal ((Function.uncurry H p) ^ 2)) =
        fun p ↦ ENNReal.ofReal (if (p.1 : WithTop ℝ≥0) ≤ canExit' z p.2 then
          (wienerStratIterated 1 l p.1 p.2) ^ 2 else 0) := by
      ext ⟨s, ω⟩; dsimp only [Function.uncurry, H]
      split_ifs <;> simp
    have hlint : ∫⁻ p, ENNReal.ofReal ((Function.uncurry H p) ^ 2) ∂((timeMeasure T).prod P) ≤
        ENNReal.ofReal C := by
      have hae_sq : AEMeasurable
          (fun p : ℝ≥0 × MultiWienerSpace (Fin 2) ↦ ENNReal.ofReal
            (if (p.1 : WithTop ℝ≥0) ≤ canExit' z p.2 then
              (wienerStratIterated 1 l p.1 p.2) ^ 2 else 0))
          ((timeMeasure T).prod P) := by
        rw [← hsq_eq]
        exact (ENNReal.measurable_ofReal.comp (hsm.pow 2).measurable).aemeasurable
      rw [hsq_eq, lintegral_prod_symm _ hae_sq, htime_eq]
      exact hC T
    have hint_sq : Integrable (fun p ↦ (Function.uncurry H p) ^ 2) ((timeMeasure T).prod P) :=
      ⟨(hsm.aestronglyMeasurable.pow 2),
        (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
          (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
    have hmlp : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) :=
      (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr hint_sq
    refine ⟨hmlp, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hC_nn,
      ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact hlint
  refine ⟨⟨hpred, fun T ↦ ?_⟩, C, hC_nn, fun T ↦ (hmem T).2⟩
  simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using (hmem T).1

private lemma integrable_sup_nat_of_memLp_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (f : ℕ → Ω → ℝ)
    (hmlp : ∀ n, MemLp (f n) 2 P) (hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ f n ω)
    (hnn : ∀ n ω, 0 ≤ f n ω) {C : ℝ} (hbd : ∀ n, ∫ ω, (f n ω) ^ 2 ∂P ≤ C) :
    ∃ G : Ω → ℝ, Integrable G P ∧ ∀ᵐ ω ∂P, ∀ n, f n ω ≤ G ω := by
  let g (ω : Ω) : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal (f n ω)
  have hg_aem : AEMeasurable g P :=
    AEMeasurable.iSup fun n ↦ (hmlp n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hsq_mono_ae : ∀ᵐ ω ∂P, Monotone fun n ↦ ENNReal.ofReal ((f n ω) ^ 2) :=
    hmono.mono fun ω hm i j hij ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hnn i ω) (hm hij) 2)
  have hg_sq : (fun ω ↦ (g ω) ^ 2) =ᵐ[P]
      fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal ((f n ω) ^ 2) := by
    filter_upwards [hmono, hsq_mono_ae] with ω hm1 hm2
    have hlim1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (f n ω)) atTop (𝓝 (g ω)) :=
      tendsto_atTop_iSup fun _ _ hij ↦ ENNReal.ofReal_le_ofReal (hm1 hij)
    have hlim2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((f n ω) ^ 2)) atTop (𝓝 ((g ω) ^ 2)) := by
      have hsq := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp hlim1
      exact hsq.congr fun n ↦ (ENNReal.ofReal_pow (hnn n ω) 2).symm
    exact tendsto_nhds_unique hlim2 (tendsto_atTop_iSup hm2)
  have hlint_sq : ∫⁻ ω, (g ω) ^ 2 ∂P ≤ ENNReal.ofReal C := by
    rw [lintegral_congr_ae hg_sq]
    have hswap := lintegral_iSup' (f := fun n ω ↦ ENNReal.ofReal ((f n ω) ^ 2))
      (fun n ↦ ((hmlp n).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal) hsq_mono_ae
    rw [hswap]
    refine iSup_le fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hmlp n).integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hbd n)
  have h_ae_lt : ∀ᵐ ω ∂P, g ω < ⊤ := by
    have hlt_sq : ∫⁻ ω, (g ω) ^ 2 ∂P < ⊤ := hlint_sq.trans_lt ENNReal.ofReal_lt_top
    have hae_sq : ∀ᵐ ω ∂P, (g ω) ^ 2 < ⊤ := ae_lt_top' (hg_aem.pow_const 2) hlt_sq.ne
    exact hae_sq.mono fun ω hω ↦ by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      simp [htop] at hω
  have hlint_g : ∫⁻ ω, g ω ∂P < ⊤ := by
    have hmono_pt : ∀ ω, g ω ≤ 1 + (g ω) ^ 2 := fun ω ↦ by
      cases hg : g ω with
      | top => simp
      | coe r =>
        norm_cast; by_cases hr : r ≤ 1
        · exact hr.trans (le_add_of_nonneg_right (sq_nonneg r))
        · push Not at hr
          have hr' : r ≤ r * r := le_mul_of_one_le_left zero_le hr.le
          simpa [sq] using hr'.trans (le_add_of_nonneg_left zero_le_one)
    calc ∫⁻ ω, g ω ∂P
        ≤ ∫⁻ ω, (1 + (g ω) ^ 2) ∂P := lintegral_mono hmono_pt
      _ = ∫⁻ ω, (1 : ℝ≥0∞) ∂P + ∫⁻ ω, (g ω) ^ 2 ∂P :=
          lintegral_add_left' measurable_const.aemeasurable _
      _ ≤ 1 + ENNReal.ofReal C := by
          gcongr; simp [measure_univ]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩
  let G (ω : Ω) : ℝ := (g ω).toReal
  have hG_int : Integrable G P := by
    refine ⟨hg_aem.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    calc ∫⁻ ω, ENNReal.ofReal ‖G ω‖ ∂P
        ≤ ∫⁻ ω, g ω ∂P := lintegral_mono fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le
      _ < ⊤ := hlint_g
  refine ⟨G, hG_int, h_ae_lt.mono fun ω hlt n ↦ ?_⟩
  exact ENNReal.ofReal_le_iff_le_toReal hlt.ne |>.mp (le_iSup (fun k ↦ ENNReal.ofReal (f k ω)) n)

private lemma exists_integrable_dom_stopped_wienerStrat {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ closedUnitDisc) (l : List (Fin 2)) :
    ∃ G : MultiWienerSpace (Fin 2) → ℝ, Integrable G (multiWienerMeasure (Fin 2)) ∧
      ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), ∀ t : ℝ≥0,
        |stoppedProcess (wienerStratIterated 1 l) (canExit' z) t ω| ≤ G ω := by
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  have hτ := isStoppingTime_canExit' z
  cases l with
  | nil =>
    refine ⟨fun _ ↦ 1, integrable_const 1, .of_forall fun ω t ↦ ?_⟩
    by_cases hle : (t : WithTop ℝ≥0) ≤ canExit' z ω
    · simp [stoppedProcess_eq_of_le hle]
    · simp [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
  | cons i rest =>
    have hrest_bi := brownianIntegrable_stopped_wienerStrat hz rest
    have hloc_rest := locallyBrownianIntegrable_of_isMultiLocalIto
      (isMultiLocalItoProcess_wienerStratIterated 1 rest)
    have hWi := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) i
    have hci : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord i t ω) :=
      .of_forall (continuous_multiWienerCoord i)
    let Hi : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
      fun t ω ↦ if (t : WithTop ℝ≥0) ≤ canExit' z ω then wienerStratIterated 1 rest t ω else 0
    have hHi_bi : BrownianIntegrable ℱ P Hi := hrest_bi.1
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := hrest_bi.2
    have hI_indist : stoppedProcess (multiWienerLocalItoIntegral
        (wienerStratDiff 1 (i :: rest))) (canExit' z) ≡ᵐ[P] hWi.itoIntegral Hi := by
      have hk_zero : ∀ k, k ≠ i →
          ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
            (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) k).localItoIntegral
              (wienerStratDiff 1 (i :: rest) k) t ω = 0 := fun k hki ↦ by
        have heq0 : wienerStratDiff 1 (i :: rest) k = 0 := by
          ext s ω
          rw [wienerStratDiff_cons, Matrix.one_apply_ne (Ne.symm hki), zero_mul, Pi.zero_apply,
            Pi.zero_apply]
        rw [heq0]
        exact (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral_zero_indist
          (.of_forall (continuous_multiWienerCoord k))
      have hi_diff : wienerStratDiff 1 (i :: rest) i = wienerStratIterated 1 rest := by
        ext s ω; rw [wienerStratDiff_cons, Matrix.one_apply_eq, one_mul]
      have hi_eq := hWi.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hci hloc_rest hτ
        hHi_bi
      have hother : ∀ᵐ ω ∂P, ∀ k : Fin 2, k ≠ i → ∀ t : ℝ≥0,
          (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) k).localItoIntegral
            (wienerStratDiff 1 (i :: rest) k) t ω = 0 :=
        ae_all_iff.mpr fun k ↦ by
          by_cases hki : k = i
          · exact .of_forall fun _ hne ↦ absurd hki hne
          · exact (hk_zero k hki).mono fun ω hω _ ↦ hω
      filter_upwards [hi_eq, hother] with ω hI hkω t
      have hstop_sum : stoppedProcess (multiWienerLocalItoIntegral
          (wienerStratDiff 1 (i :: rest))) (canExit' z) t ω =
          stoppedProcess (hWi.localItoIntegral (wienerStratIterated 1 rest)) (canExit' z) t ω := by
        by_cases hle : (t : WithTop ℝ≥0) ≤ canExit' z ω
        · rw [stoppedProcess_eq_of_le hle, stoppedProcess_eq_of_le hle,
            multiWienerLocalItoIntegral_apply]
          rw [Finset.sum_eq_single i]
          · rw [hi_diff]
          · intro k _ hki; exact hkω k hki t
          · simp
        · have hge := (lt_of_not_ge hle).le
          rw [stoppedProcess_eq_of_ge hge, stoppedProcess_eq_of_ge hge,
            multiWienerLocalItoIntegral_apply]
          rw [Finset.sum_eq_single i]
          · rw [hi_diff]
          · intro k _ hki; exact hkω k hki (canExit' z ω).untopA
          · simp
      rw [hstop_sum]; exact hI t
    let Msup (N : ℕ) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
      sSup ((fun t : ℝ≥0 ↦ |hWi.itoIntegral Hi t ω|) '' Icc 0 (N : ℝ≥0))
    have hMsup_mem (N : ℕ) : MemLp (Msup N) 2 P :=
      hWi.memLp_sSup_abs_itoIntegral hci hHi_bi (N : ℝ≥0)
    have hMsup_le (N : ℕ) : ∫ ω, (Msup N ω) ^ 2 ∂P ≤ 4 * C₁ :=
      (hWi.integral_sq_sSup_abs_itoIntegral_le hci hHi_bi (N : ℝ≥0)).trans
        (mul_le_mul_of_nonneg_left (hC₁ N) (by norm_num))
    have hMsup_nn (N : ℕ) (ω : MultiWienerSpace (Fin 2)) : 0 ≤ Msup N ω :=
      Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
    have hMsup_mono : ∀ᵐ ω ∂P, Monotone fun N : ℕ ↦ Msup N ω := by
      filter_upwards [hWi.ae_continuous_itoIntegral hci hHi_bi] with ω hc
      refine monotone_nat_of_le_succ fun N ↦ ?_
      have hbdd :
          BddAbove ((fun t : ℝ≥0 ↦ |hWi.itoIntegral Hi t ω|) '' Icc 0 ((N + 1 : ℕ) : ℝ≥0)) :=
        (isCompact_Icc.image hc.abs).bddAbove
      refine csSup_le_csSup hbdd ⟨|hWi.itoIntegral Hi 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, ⟨ht.1, ht.2.trans (by exact_mod_cast Nat.le_succ N)⟩, rfl⟩
    obtain ⟨G_I, hGI_int, hGI_dom⟩ :=
      integrable_sup_nat_of_memLp_sq_le Msup hMsup_mem hMsup_mono hMsup_nn hMsup_le
    have hI_dom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        |stoppedProcess (multiWienerLocalItoIntegral (wienerStratDiff 1 (i :: rest)))
          (canExit' z) t ω| ≤ G_I ω := by
      filter_upwards [hI_indist, hWi.ae_continuous_itoIntegral hci hHi_bi, hGI_dom]
        with ω hI hc hG t
      obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
      have htN : t ≤ (N : ℝ≥0) := by exact_mod_cast hN
      have hle_sup : |hWi.itoIntegral Hi t ω| ≤ Msup N ω :=
        le_csSup (isCompact_Icc.image hc.abs).bddAbove ⟨t, ⟨zero_le, htN⟩, rfl⟩
      rw [hI t]; exact hle_sup.trans (hG N)
    cases rest with
    | nil =>
      refine ⟨G_I, hGI_int, ?_⟩
      filter_upwards [hI_dom] with ω hI t
      have heq_proc : stoppedProcess (wienerStratIterated 1 [i]) (canExit' z) t ω =
          stoppedProcess (multiWienerLocalItoIntegral (wienerStratDiff 1 [i]))
            (canExit' z) t ω := by
        have hfn : wienerStratIterated 1 [i] =
            multiWienerLocalItoIntegral (wienerStratDiff 1 [i]) := by
          ext s ω'
          rw [wienerStratIterated_singleton]
          congr 1; ext k s' ω''
          rw [wienerStratDiff_cons]
        rw [hfn]
      rw [heq_proc]; exact hI t
    | cons j rest₂ =>
      obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_lintegral_stopped_sq_le hz []
      obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_lintegral_stopped_sq_le hz rest₂
      let g_aux (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
        if (s : WithTop ℝ≥0) ≤ canExit' z ω then
          (1 + (wienerStratIterated 1 rest₂ s ω) ^ 2) / 2 else 0
      have hg_aux_nn (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : 0 ≤ g_aux s ω := by
        dsimp only [g_aux]; split_ifs <;> positivity
      have hg_aux_pred : IsStronglyPredictable ℱ g_aux := by
        have hsq : IsStronglyPredictable ℱ (fun s ω ↦ (wienerStratIterated 1 rest₂ s ω) ^ 2) :=
          ((isMultiLocalItoProcess_wienerStratIterated 1 rest₂).isStronglyPredictable_X).pow 2
        have h1 : IsStronglyPredictable ℱ
            (fun s ω ↦ (1 + (wienerStratIterated 1 rest₂ s ω) ^ 2) / 2) := by
          have hadd := ((IsMultiLocalItoProcess.const (κ := Fin 2) (ξ := fun _ ↦ (1 : ℝ))
            stronglyMeasurable_const).isStronglyPredictable_X.add hsq).const_mul (1 / 2 : ℝ)
          convert hadd using 1; ext s ω; ring
        exact h1.ite_le hτ
      have hg_aux_meas : Measurable (Function.uncurry g_aux) :=
        (hg_aux_pred.mono ℱ.predictable_le_prod).measurable
      let D_N (N : ℕ) (ω : MultiWienerSpace (Fin 2)) : ℝ≥0∞ :=
        ∫⁻ s in Ioc 0 (N : ℝ≥0), ENNReal.ofReal (g_aux s ω) ∂nnvolume
      let D (ω : MultiWienerSpace (Fin 2)) : ℝ≥0∞ := ⨆ N : ℕ, D_N N ω
      have hDN_meas (N : ℕ) : Measurable (D_N N) := by
        have hfin : IsFiniteMeasure (nnvolume.restrict (Ioc 0 (N : ℝ≥0))) := ⟨by
          rw [Measure.restrict_apply_univ, nnvolume_Ioc]; simp⟩
        exact (ENNReal.measurable_ofReal.comp hg_aux_meas).lintegral_prod_left'
          (μ := nnvolume.restrict (Ioc 0 (N : ℝ≥0)))
      have hDN_mono : Monotone D_N := fun m n hmn ω ↦
        lintegral_mono_set (Ioc_subset_Ioc_right (by exact_mod_cast hmn))
      have hDN_lint (N : ℕ) : ∫⁻ ω, D_N N ω ∂P ≤ ENNReal.ofReal ((C₀ + C₂) / 2) := by
        let g₀_sq (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
          if (s : WithTop ℝ≥0) ≤ canExit' z ω then
            (wienerStratIterated 1 [] s ω) ^ 2 else 0
        let g₂_sq (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
          if (s : WithTop ℝ≥0) ≤ canExit' z ω then
            (wienerStratIterated 1 rest₂ s ω) ^ 2 else 0
        have hg₀_pred : IsStronglyPredictable ℱ g₀_sq :=
          (show IsStronglyPredictable ℱ (fun s ω ↦ (wienerStratIterated 1 [] s ω) ^ 2) from
            (isMultiLocalItoProcess_wienerStratIterated 1 []).isStronglyPredictable_X.pow 2
          ).ite_le hτ
        have hg₂_pred : IsStronglyPredictable ℱ g₂_sq :=
          (show IsStronglyPredictable ℱ (fun s ω ↦ (wienerStratIterated 1 rest₂ s ω) ^ 2) from
            (isMultiLocalItoProcess_wienerStratIterated 1 rest₂).isStronglyPredictable_X.pow 2
          ).ite_le hτ
        have hg₀_meas : Measurable (Function.uncurry fun s ω ↦ ENNReal.ofReal (g₀_sq s ω)) :=
          ENNReal.measurable_ofReal.comp (hg₀_pred.mono ℱ.predictable_le_prod).measurable
        have hg₂_meas : Measurable (Function.uncurry fun s ω ↦ ENNReal.ofReal (g₂_sq s ω)) :=
          ENNReal.measurable_ofReal.comp (hg₂_pred.mono ℱ.predictable_le_prod).measurable
        have hsplit : ∀ ω, D_N N ω ≤
            ENNReal.ofReal (1 / 2 : ℝ) *
              ((∫⁻ s in Ioc 0 (N : ℝ≥0), ENNReal.ofReal (g₀_sq s ω) ∂nnvolume) +
                (∫⁻ s in Ioc 0 (N : ℝ≥0), ENNReal.ofReal (g₂_sq s ω) ∂nnvolume)) := fun ω ↦ by
          have hg₀_s : Measurable fun s ↦ ENNReal.ofReal (g₀_sq s ω) :=
            hg₀_meas.comp (measurable_id.prodMk measurable_const)
          have hg₂_s : Measurable fun s ↦ ENNReal.ofReal (g₂_sq s ω) :=
            hg₂_meas.comp (measurable_id.prodMk measurable_const)
          calc D_N N ω
              ≤ ∫⁻ s in Ioc 0 (N : ℝ≥0), ENNReal.ofReal (1 / 2 : ℝ) *
                  (ENNReal.ofReal (g₀_sq s ω) + ENNReal.ofReal (g₂_sq s ω)) ∂nnvolume := by
                refine setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ?_
                dsimp only [g_aux, g₀_sq, g₂_sq]
                rw [← ENNReal.ofReal_add (by split_ifs <;> positivity)
                    (by split_ifs <;> positivity), ← ENNReal.ofReal_mul (by norm_num)]
                refine ENNReal.ofReal_le_ofReal ?_
                simp only [wienerStratIterated_nil, one_pow]
                split_ifs <;> linarith
            _ = ENNReal.ofReal (1 / 2 : ℝ) *
                  ((∫⁻ s in Ioc 0 (N : ℝ≥0), ENNReal.ofReal (g₀_sq s ω) ∂nnvolume) +
                    (∫⁻ s in Ioc 0 (N : ℝ≥0), ENNReal.ofReal (g₂_sq s ω) ∂nnvolume)) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hg₀_s]
        have hfinN : IsFiniteMeasure (nnvolume.restrict (Ioc 0 (N : ℝ≥0))) := ⟨by
          rw [Measure.restrict_apply_univ, nnvolume_Ioc]; simp⟩
        have hI₀_meas : Measurable fun ω ↦
            ∫⁻ s in Ioc 0 (N : ℝ≥0), ENNReal.ofReal (g₀_sq s ω) ∂nnvolume :=
          hg₀_meas.lintegral_prod_left' (μ := nnvolume.restrict (Ioc 0 (N : ℝ≥0)))
        calc (∫⁻ ω, D_N N ω ∂P)
            ≤ ∫⁻ ω, ENNReal.ofReal (1 / 2 : ℝ) *
                ((∫⁻ s in Ioc 0 (N : ℝ≥0), ENNReal.ofReal (g₀_sq s ω) ∂nnvolume) +
                  (∫⁻ s in Ioc 0 (N : ℝ≥0), ENNReal.ofReal (g₂_sq s ω) ∂nnvolume)) ∂P :=
                lintegral_mono hsplit
          _ = ENNReal.ofReal (1 / 2 : ℝ) *
                ((∫⁻ ω, ∫⁻ s in Ioc 0 (N : ℝ≥0), ENNReal.ofReal (g₀_sq s ω) ∂nnvolume ∂P) +
                  ∫⁻ ω, ∫⁻ s in Ioc 0 (N : ℝ≥0), ENNReal.ofReal (g₂_sq s ω) ∂nnvolume ∂P) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hI₀_meas]
          _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal C₀ + ENNReal.ofReal C₂) := by
                gcongr
                · exact hC₀ N
                · exact hC₂ N
          _ = ENNReal.ofReal ((C₀ + C₂) / 2) := by
                rw [← ENNReal.ofReal_add hC₀_nn hC₂_nn, ← ENNReal.ofReal_mul (by norm_num)]
                congr 1; ring
      have hD_lint : ∫⁻ ω, D ω ∂P ≤ ENNReal.ofReal ((C₀ + C₂) / 2) := by
        rw [lintegral_iSup hDN_meas hDN_mono]
        exact iSup_le hDN_lint
      have hD_ae_lt : ∀ᵐ ω ∂P, D ω < ⊤ :=
        ae_lt_top (Measurable.iSup hDN_meas) (hD_lint.trans_lt ENNReal.ofReal_lt_top).ne
      let G_D (ω : MultiWienerSpace (Fin 2)) : ℝ := (D ω).toReal
      have hGD_int : Integrable G_D P := by
        refine ⟨(Measurable.iSup hDN_meas).ennreal_toReal.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_norm]
        calc ∫⁻ ω, ENNReal.ofReal ‖G_D ω‖ ∂P
            ≤ ∫⁻ ω, D ω ∂P := lintegral_mono fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
              exact ENNReal.ofReal_toReal_le
          _ < ⊤ := hD_lint.trans_lt ENNReal.ofReal_lt_top
      have hloc₂ := locallyBrownianIntegrable_of_isMultiLocalIto
        (isMultiLocalItoProcess_wienerStratIterated 1 rest₂)
      refine ⟨G_I + G_D, hGI_int.add hGD_int, ?_⟩
      filter_upwards [hI_dom, hloc₂.ae_integrableOn_sq, hD_ae_lt] with ω hI hint₂_sq hDlt t
      have heq_proc : stoppedProcess (wienerStratIterated 1 (i :: j :: rest₂)) (canExit' z) t ω =
          stoppedProcess (multiWienerLocalItoIntegral (wienerStratDiff 1 (i :: j :: rest₂)))
            (canExit' z) t ω +
          (1 / 2 : ℝ) * (∑ k : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i k *
            (1 : Matrix (Fin 2) (Fin 2) ℝ) j k) *
            stoppedProcess (fun u ω' ↦ ∫ s in Ioc 0 u, wienerStratIterated 1 rest₂ s ω' ∂nnvolume)
              (canExit' z) t ω := by
        by_cases hle : (t : WithTop ℝ≥0) ≤ canExit' z ω
        · rw [stoppedProcess_eq_of_le hle, stoppedProcess_eq_of_le hle,
            stoppedProcess_eq_of_le hle, wienerStratIterated_cons_cons]
          congr 2; ext k s ω'; rw [wienerStratDiff_cons]
        · have hge := (lt_of_not_ge hle).le
          rw [stoppedProcess_eq_of_ge hge, stoppedProcess_eq_of_ge hge,
            stoppedProcess_eq_of_ge hge, wienerStratIterated_cons_cons]
          congr 2; ext k s ω'; rw [wienerStratDiff_cons]
      have hcoeff_le : |(1 / 2 : ℝ) * ∑ k : Fin 2,
          (1 : Matrix (Fin 2) (Fin 2) ℝ) i k * (1 : Matrix (Fin 2) (Fin 2) ℝ) j k| ≤ 1 := by
        fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> norm_num
      let u : ℝ≥0 := if (t : WithTop ℝ≥0) ≤ canExit' z ω then t else (canExit' z ω).untopA
      have hu_le : (u : WithTop ℝ≥0) ≤ canExit' z ω := by
        dsimp only [u]; split_ifs with hle
        · exact hle
        · cases hτw : canExit' z ω with
          | top => exact absurd (hτw ▸ le_top) hle
          | coe v => exact le_rfl
      have hstop_int_eq : stoppedProcess
          (fun v ω' ↦ ∫ s in Ioc 0 v, wienerStratIterated 1 rest₂ s ω' ∂nnvolume)
          (canExit' z) t ω = ∫ s in Ioc 0 u, wienerStratIterated 1 rest₂ s ω ∂nnvolume := by
        dsimp only [u]; split_ifs with hle
        · exact stoppedProcess_eq_of_le hle
        · exact stoppedProcess_eq_of_ge (lt_of_not_ge hle).le
      obtain ⟨N, hN⟩ := exists_nat_ge (u : ℝ)
      have huN : u ≤ (N : ℝ≥0) := by exact_mod_cast hN
      have hI_le : |∫ s in Ioc 0 u, wienerStratIterated 1 rest₂ s ω ∂nnvolume| ≤ G_D ω := by
        have hdom_on : IntegrableOn (fun s ↦ g_aux s ω) (Ioc 0 u) nnvolume := by
          have hs_eq : Set.EqOn (fun s ↦ (1 + (wienerStratIterated 1 rest₂ s ω) ^ 2) / 2)
              (fun s ↦ g_aux s ω) (Ioc 0 u) := fun s hs ↦
            (ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hu_le)).symm
          have hfin : nnvolume (Ioc 0 u) ≠ ⊤ := by rw [nnvolume_Ioc]; simp
          have h12 : IntegrableOn (fun s ↦ (1 + (wienerStratIterated 1 rest₂ s ω) ^ 2) / 2)
              (Ioc 0 u) nnvolume := by
            have hadd := (integrableOn_const (C := (1 : ℝ)) hfin).add (hint₂_sq u)
            exact hadd.div_const 2
          exact h12.congr_fun hs_eq measurableSet_Ioc
        have hsm_s : AEStronglyMeasurable (fun s ↦ wienerStratIterated 1 rest₂ s ω)
            (nnvolume.restrict (Ioc 0 u)) :=
          ((isMultiLocalItoProcess_wienerStratIterated 1 rest₂).isStronglyPredictable_X.mono
            ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
            |>.aestronglyMeasurable
        have hw_on : IntegrableOn (fun s ↦ wienerStratIterated 1 rest₂ s ω) (Ioc 0 u) nnvolume :=
          hdom_on.mono' hsm_s ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            rw [Real.norm_eq_abs]
            dsimp only [g_aux]
            rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hu_le)]
            nlinarith [sq_nonneg (|wienerStratIterated 1 rest₂ s ω| - 1),
              sq_abs (wienerStratIterated 1 rest₂ s ω)])
        calc |∫ s in Ioc 0 u, wienerStratIterated 1 rest₂ s ω ∂nnvolume|
            ≤ ∫ s in Ioc 0 u, |wienerStratIterated 1 rest₂ s ω| ∂nnvolume := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun s ↦ wienerStratIterated 1 rest₂ s ω)
          _ ≤ ∫ s in Ioc 0 u, g_aux s ω ∂nnvolume := by
              refine setIntegral_mono_on hw_on.norm hdom_on measurableSet_Ioc fun s hs ↦ ?_
              dsimp only [g_aux]
              rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hu_le)]
              nlinarith [sq_nonneg (|wienerStratIterated 1 rest₂ s ω| - 1),
                sq_abs (wienerStratIterated 1 rest₂ s ω)]
          _ ≤ G_D ω := by
              have hlint_eq : ENNReal.ofReal (∫ s in Ioc 0 u, g_aux s ω ∂nnvolume) =
                  ∫⁻ s in Ioc 0 u, ENNReal.ofReal (g_aux s ω) ∂nnvolume :=
                ofReal_integral_eq_lintegral_ofReal hdom_on (.of_forall fun s ↦ hg_aux_nn s ω)
              refine (ENNReal.ofReal_le_iff_le_toReal hDlt.ne).mp ?_
              rw [hlint_eq]
              exact (lintegral_mono_set (Ioc_subset_Ioc_right huN)).trans
                (le_iSup (fun k ↦ D_N k ω) N)
      rw [heq_proc]
      refine (abs_add_le _ _).trans (add_le_add (hI t) ?_)
      rw [abs_mul, hstop_int_eq]
      exact (mul_le_of_le_one_left (abs_nonneg _) hcoeff_le).trans hI_le

private lemma ae_stopped_canExit_tendsto_at_exit {X : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ}
    (z : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)),
      Tendsto (fun n : ℕ ↦ stoppedProcess X (canExit' z) (n : ℝ≥0) ω) atTop
        (𝓝 (X ((canExit' z ω).untopD 0) ω)) := by
  filter_upwards [ae_canExit'_lt_top z] with ω hτ
  obtain ⟨u, hu⟩ := WithTop.lt_top_iff_ne_top.mp hτ |> WithTop.ne_top_iff_exists.mp
  obtain ⟨N, hN⟩ := exists_nat_ge (u : ℝ)
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hun : u ≤ (n : ℝ≥0) := (by exact_mod_cast hN : u ≤ (N : ℝ≥0)).trans (by exact_mod_cast hn)
  have hge : canExit' z ω ≤ (n : WithTop ℝ≥0) := by rw [← hu]; exact WithTop.coe_le_coe.mpr hun
  change X ((canExit' z ω).untopD 0) ω = stoppedProcess X (canExit' z) (n : ℝ≥0) ω
  rw [stoppedProcess_eq_of_ge hge, ← hu]; rfl

private lemma aestronglyMeasurable_stopped_at_canExit
    {X : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ} {X₀ : MultiWienerSpace (Fin 2) → ℝ}
    {a : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ} {b : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b)
    (z : EuclideanSpace ℝ (Fin 2)) :
    AEStronglyMeasurable (fun ω ↦ X ((canExit' z ω).untopD 0) ω)
      (multiWienerMeasure (Fin 2)) := by
  let ℱ := multiWienerFiltration (Fin 2)
  let seq (n : ℕ) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
    stoppedProcess X (canExit' z) (n : ℝ≥0) ω
  have hseq_sm (n : ℕ) : StronglyMeasurable (seq n) :=
    (((hX.stoppedProcess (isStoppingTime_canExit' z)).isStronglyPredictable_X).stronglyAdapted
      (n : ℝ≥0)).mono (ℱ.le (n : ℝ≥0))
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hseq_sm n).aestronglyMeasurable)
    (ae_stopped_canExit_tendsto_at_exit z)

private lemma integrable_wienerStratIterated_at_canExit {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ closedUnitDisc) (l : List (Fin 2)) :
    Integrable (fun ω ↦ wienerStratIterated 1 l ((canExit' z ω).untopD 0) ω)
      (multiWienerMeasure (Fin 2)) := by
  obtain ⟨G, hG_int, hG_dom⟩ := exists_integrable_dom_stopped_wienerStrat hz l
  refine hG_int.mono' (aestronglyMeasurable_stopped_at_canExit
    (isMultiLocalItoProcess_wienerStratIterated 1 l) z) ?_
  filter_upwards [hG_dom, ae_canExit'_lt_top z] with ω hG hτ
  obtain ⟨u, hu⟩ := WithTop.lt_top_iff_ne_top.mp hτ |> WithTop.ne_top_iff_exists.mp
  have hle : (u : WithTop ℝ≥0) ≤ canExit' z ω := by rw [← hu]
  have hstop := hG u
  rw [stoppedProcess_eq_of_le hle] at hstop
  rw [Real.norm_eq_abs, ← hu]; exact hstop

/-- Coordinatewise $L^1(P)$-integrability of `stoppedBrownianSig z W` for every
`IsIndepBrownian W P` and `z ∈ closedUnitDisc`. -/
theorem integrable_coeff_stoppedBrownianSig {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedUnitDisc) (w : FreeMonoid (Fin 2)) :
    Integrable (fun ω ↦ WordSeries.coeff w (stoppedBrownianSig z W ω)) P := by
  obtain ⟨haem, hmap⟩ := aemeasurable_and_map_planarWienerMap hW
  have hcan := integrable_wienerStratIterated_at_canExit hz w.toList.reverse
  rw [← hmap] at hcan
  simpa only [Function.comp_def, coeff_stoppedBrownianSig, canExit', canDisp'] using
    hcan.comp_aemeasurable haem

/-- Coordinatewise $L^1(P)$-integrability of `stoppedLinearBrownianSig A z W` for every linear map
`A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)`, `IsIndepBrownian W P`, and
`z ∈ closedUnitDisc`. -/
theorem integrable_coeff_stoppedLinearBrownianSig {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedUnitDisc) (w : FreeMonoid (Fin 2)) :
    Integrable (fun ω ↦ WordSeries.coeff w (stoppedLinearBrownianSig A z W ω)) P := by
  have hint_sum : Integrable (fun ω ↦ ∑ f : Fin w.toList.length → Fin 2,
      (∏ k : Fin w.toList.length, planarLinMatrix A (w.toList[k]) (f k)) *
        WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) (stoppedBrownianSig z W ω)) P :=
    integrable_finsetSum Finset.univ fun _ _ ↦
      (integrable_coeff_stoppedBrownianSig hW hz _).const_mul _
  refine hint_sum.congr ?_
  filter_upwards [ae_stoppedLinearBrownianSig_eq hW A z] with ω hω
  rw [hω, coeff_tensorExtend]

private lemma integral_stopped_canExit_eq_const_of_zero_drift
    {Y : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ} {c : ℝ}
    {b : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ}
    (hY : IsMultiLocalItoProcess Y (fun _ ↦ c) 0 b) (z : EuclideanSpace ℝ (Fin 2))
    {G : MultiWienerSpace (Fin 2) → ℝ} (hG_int : Integrable G (multiWienerMeasure (Fin 2)))
    (hG_dom : ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), ∀ t : ℝ≥0,
      |stoppedProcess Y (canExit' z) t ω| ≤ G ω) :
    ∫ ω, Y ((canExit' z ω).untopD 0) ω ∂(multiWienerMeasure (Fin 2)) = c := by
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  have hτ := isStoppingTime_canExit' z
  have hY_stop : IsMultiLocalItoProcess (stoppedProcess Y (canExit' z)) (fun _ ↦ c) 0
      (fun k t ω ↦ if (t : WithTop ℝ≥0) ≤ canExit' z ω then b k t ω else 0) := by
    convert hY.stoppedProcess hτ using 1
    ext t ω; split_ifs <;> rfl
  have hW (k : Fin 2) := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) k
  have hcW (k : Fin 2) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  obtain ⟨τ0, hτ0_loc, -, -, hτ0_bi⟩ :=
    (hY_stop.locallyBrownianIntegrable_diff 0).exists_isLocalizingSequence_brownianIntegrable
  obtain ⟨τ1, hτ1_loc, -, -, hτ1_bi⟩ :=
    (hY_stop.locallyBrownianIntegrable_diff 1).exists_isLocalizingSequence_brownianIntegrable
  let σ : ℕ → MultiWienerSpace (Fin 2) → WithTop ℝ≥0 := min τ0 τ1
  have hσ_loc : IsLocalizingSequence ℱ σ P := hτ0_loc.min hτ1_loc
  have hσ_bi (n : ℕ) (k : Fin 2) : BrownianIntegrable ℱ P
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then
        (if (t : WithTop ℝ≥0) ≤ canExit' z ω then b k t ω else 0) else 0) := by
    have hmin (n : ℕ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
        (t : WithTop ℝ≥0) ≤ σ n ω ↔
          (t : WithTop ℝ≥0) ≤ τ0 n ω ∧ (t : WithTop ℝ≥0) ≤ τ1 n ω := le_min_iff
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · have heq : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then
          (if (t : WithTop ℝ≥0) ≤ canExit' z ω then b 0 t ω else 0) else 0) =
          fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ1 n ω then
            (if (t : WithTop ℝ≥0) ≤ τ0 n ω then
              (if (t : WithTop ℝ≥0) ≤ canExit' z ω then b 0 t ω else 0) else 0) else 0 := by
        ext t ω
        by_cases h1 : (t : WithTop ℝ≥0) ≤ τ1 n ω <;> by_cases h0 : (t : WithTop ℝ≥0) ≤ τ0 n ω
        · rw [ite_eq_left ((hmin n t ω).mpr ⟨h0, h1⟩), ite_eq_left h1, ite_eq_left h0]
        · rw [ite_eq_right (fun hm ↦ h0 ((hmin n t ω).mp hm).1), ite_eq_left h1, ite_eq_right h0]
        · rw [ite_eq_right (fun hm ↦ h1 ((hmin n t ω).mp hm).2), ite_eq_right h1]
        · rw [ite_eq_right (fun hm ↦ h1 ((hmin n t ω).mp hm).2), ite_eq_right h1]
      rw [heq]; exact (hτ0_bi n).ite_le (hτ1_loc.isStoppingTime n)
    · have heq : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then
          (if (t : WithTop ℝ≥0) ≤ canExit' z ω then b 1 t ω else 0) else 0) =
          fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ0 n ω then
            (if (t : WithTop ℝ≥0) ≤ τ1 n ω then
              (if (t : WithTop ℝ≥0) ≤ canExit' z ω then b 1 t ω else 0) else 0) else 0 := by
        ext t ω
        by_cases h1 : (t : WithTop ℝ≥0) ≤ τ1 n ω <;> by_cases h0 : (t : WithTop ℝ≥0) ≤ τ0 n ω
        · rw [ite_eq_left ((hmin n t ω).mpr ⟨h0, h1⟩), ite_eq_left h0, ite_eq_left h1]
        · rw [ite_eq_right (fun hm ↦ h0 ((hmin n t ω).mp hm).1), ite_eq_right h0]
        · rw [ite_eq_right (fun hm ↦ h1 ((hmin n t ω).mp hm).2), ite_eq_left h0, ite_eq_right h1]
        · rw [ite_eq_right (fun hm ↦ h0 ((hmin n t ω).mp hm).1), ite_eq_right h0]
      rw [heq]; exact (hτ1_bi n).ite_le (hτ0_loc.isStoppingTime n)
  have hfixed : ∀ T : ℝ≥0, ∫ ω, stoppedProcess Y (canExit' z) T ω ∂P = c := fun T ↦ by
    let Ys := stoppedProcess Y (canExit' z)
    have hstop_sm (n : ℕ) : AEStronglyMeasurable (stoppedProcess Ys (σ n) T) P :=
      ((((hY_stop.stoppedProcess (hσ_loc.isStoppingTime n)).isStronglyPredictable_X).stronglyAdapted
        T).mono (ℱ.le T)).aestronglyMeasurable
    have hstop_dom (n : ℕ) : ∀ᵐ ω ∂P, ‖stoppedProcess Ys (σ n) T ω‖ ≤ G ω := by
      filter_upwards [hG_dom] with ω hG
      rw [Real.norm_eq_abs]
      by_cases hle : (T : WithTop ℝ≥0) ≤ σ n ω
      · rw [stoppedProcess_eq_of_le hle]; exact hG T
      · have hlt : σ n ω < (T : WithTop ℝ≥0) := lt_of_not_ge hle
        rw [stoppedProcess_eq_of_ge hlt.le]
        exact hG (σ n ω).untopA
    have hstop_int (n : ℕ) : Integrable (stoppedProcess Ys (σ n) T) P :=
      hG_int.mono' (hstop_sm n) (hstop_dom n)
    have hstep (n : ℕ) : ∫ ω, stoppedProcess Ys (σ n) T ω ∂P = c := by
      have hYn := hY_stop.stoppedProcess (hσ_loc.isStoppingTime n)
      let bn (k : Fin 2) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
        if (t : WithTop ℝ≥0) ≤ σ n ω then
          (if (t : WithTop ℝ≥0) ≤ canExit' z ω then b k t ω else 0) else 0
      have hmi_int : Integrable (multiItoIntegral bn T) P :=
        integrable_finsetSum Finset.univ fun k _ ↦
          ((hW k).memLp_itoIntegral (hcW k) (hσ_bi n k) T).integrable one_le_two
      have hmi_zero : ∫ ω, multiItoIntegral bn T ω ∂P = 0 := by
        simp only [multiItoIntegral_apply]
        rw [integral_finsetSum Finset.univ fun k _ ↦
          ((hW k).memLp_itoIntegral (hcW k) (hσ_bi n k) T).integrable one_le_two]
        exact Finset.sum_eq_zero fun k _ ↦ (hW k).integral_itoIntegral_eq_zero (hcW k) (hσ_bi n k) T
      have hae_rep : stoppedProcess Ys (σ n) T =ᵐ[P] fun ω ↦ c + multiItoIntegral bn T ω := by
        filter_upwards [hYn.eq_indist.ae_eq_eval T,
          (multiWienerLocalItoIntegral_eq_multiItoIntegral (hσ_bi n)).ae_eq_eval T] with ω h1 h2
        have hdr_zero : (∫ s in Ioc 0 T,
            (if (s : WithTop ℝ≥0) ≤ σ n ω then
              (0 : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ) s ω else 0) ∂nnvolume) = 0 := by
          simp only [Pi.zero_apply, ite_self, integral_zero]
        dsimp only [Ys, bn]
        rw [h1, hdr_zero, add_zero, h2]
      rw [integral_congr_ae hae_rep, integral_add (integrable_const c) hmi_int, hmi_zero,
        add_zero]
      simp
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ stoppedProcess Ys (σ n) T ω) atTop
        (𝓝 (Ys T ω)) := by
      filter_upwards [hσ_loc.tendsto_top] with ω htop
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))] with n hn
      exact (stoppedProcess_eq_of_le hn.le).symm
    have htend := tendsto_integral_of_dominated_convergence G hstop_sm hG_int hstop_dom hlim
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (.of_forall fun n ↦ (hstep n).symm))
  have hseq_sm (n : ℕ) : AEStronglyMeasurable (stoppedProcess Y (canExit' z) (n : ℝ≥0)) P :=
    ((hY_stop.isStronglyPredictable_X.stronglyAdapted (n : ℝ≥0)).mono
      (ℱ.le (n : ℝ≥0))).aestronglyMeasurable
  have hseq_dom (n : ℕ) : ∀ᵐ ω ∂P, ‖stoppedProcess Y (canExit' z) (n : ℝ≥0) ω‖ ≤ G ω :=
    hG_dom.mono fun ω hG ↦ by rw [Real.norm_eq_abs]; exact hG (n : ℝ≥0)
  have htend := tendsto_integral_of_dominated_convergence G hseq_sm hG_int hseq_dom
    (ae_stopped_canExit_tendsto_at_exit z)
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (.of_forall fun n ↦ (hfixed n).symm))

/-! ### 2. Lyons–Ni Polynomial Expected-Signature Identity for Stopped Brownian Motion -/

private lemma isMultiLocalItoProcess_canDisp'_coord (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    IsMultiLocalItoProcess (fun t ω ↦ canDisp' z t ω i) (fun _ ↦ z i) (fun _ _ ↦ 0)
      (fun k _ _ ↦ if k = i then 1 else 0) := by
  have hadd := (IsMultiLocalItoProcess.const (κ := Fin 2) (ξ := fun _ ↦ z i)
    stronglyMeasurable_const).add (IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 2) i)
  convert hadd using 1 <;> [ext t ω; ext ω; ext t ω; ext k t ω] <;> simp [canDisp']

private lemma isMultiLocalItoProcess_mvPolynomial_eval' (z : EuclideanSpace ℝ (Fin 2))
    (p : MvPolynomial (Fin 2) ℝ) :
    IsMultiLocalItoProcess (fun t ω ↦ MvPolynomial.eval (canDisp' z t ω) p)
      (fun _ ↦ MvPolynomial.eval z p)
      (fun t ω ↦ (1 / 2 : ℝ) * MvPolynomial.eval (canDisp' z t ω) (MvPolynomial.laplacian p))
      (fun k t ω ↦ MvPolynomial.eval (canDisp' z t ω) (MvPolynomial.pderiv k p)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa [MvPolynomial.laplacian_C] using
      (IsMultiLocalItoProcess.const (κ := Fin 2) (ξ := fun _ ↦ c) stronglyMeasurable_const)
  | add p q hp hq =>
    convert hp.add hq using 1 <;> [ext t ω; ext ω; ext t ω; ext k t ω] <;>
      simp [Pi.add_apply, mul_add]
  | mul_X p i hp =>
    have hmul := isMultiLocalItoProcess_mul hp (isMultiLocalItoProcess_canDisp'_coord z i)
    convert hmul using 1
    · ext t ω; simp
    · ext ω; simp
    · ext t ω
      rw [MvPolynomial.laplacian_mul, MvPolynomial.laplacian_X]
      simp only [mul_zero, add_zero, map_add, map_mul, map_ofNat, map_sum, MvPolynomial.eval_X,
        MvPolynomial.pderiv_X, Pi.single_apply]
      have hsum1 : (∑ x : Fin 2, MvPolynomial.eval (canDisp' z t ω) ((MvPolynomial.pderiv x) p) *
          MvPolynomial.eval (canDisp' z t ω) (if i = x then 1 else 0)) =
          MvPolynomial.eval (canDisp' z t ω) ((MvPolynomial.pderiv i) p) := by
        rw [Finset.sum_eq_single i]; · simp
        · intro k _ hk; simp [Ne.symm hk]
        · simp
      have hsum2 : (∑ k : Fin 2, MvPolynomial.eval (canDisp' z t ω) ((MvPolynomial.pderiv k) p) *
          (if k = i then (1 : ℝ) else 0)) =
          MvPolynomial.eval (canDisp' z t ω) ((MvPolynomial.pderiv i) p) := by
        rw [Finset.sum_eq_single i]; · simp
        · intro k _ hk; simp [hk]
        · simp
      rw [hsum1, hsum2]; ring
    · ext k t ω
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [mul_comm]

private lemma continuous_eval_mvPolynomial (p : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous

private lemma ae_canDisp'_at_exit_mem_unitCircle_of_mem_closedUnitDisc
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedUnitDisc) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)),
      canDisp' z ((canExit' z ω).untopD 0) ω ∈ unitCircle := by
  by_cases hdz : z ∈ unitDisc
  · exact ae_canDisp'_at_exit_mem_unitCircle hdz
  · have hzc : z ∈ unitCircle := by
      rw [mem_unitCircle_iff]; rw [mem_closedUnitDisc_iff] at hz
      rw [mem_unitDisc_iff, not_lt] at hdz; exact le_antisymm hz hdz
    refine .of_forall fun ω ↦ ?_
    have h0 : canDisp' z 0 ω = z :=
      euclideanDisplacedProcess_zero_of_eq_zero z fun i ↦ multiWienerCoord_zero i ω
    have hex0 : canExit' z ω = 0 :=
      firstExitTime_eq_zero_of_notMem (by rw [h0]; exact hdz)
    rw [hex0]; simpa [h0] using hzc

private lemma coeff_X_mul_cons (c i : Fin 2) (l : List (Fin 2)) (a : RealTensorSeries) :
    WordSeries.coeff (FreeMonoid.ofList (i :: l)) (WordSeries.X c * a) =
      if c = i then WordSeries.coeff (FreeMonoid.ofList l) a else 0 := by
  by_cases hci : c = i
  · subst hci
    have hx : (WordSeries.X c : RealTensorSeries) = WordSeries.monomial (FreeMonoid.of c) 1 := by
      simpa using WordSeries.list_prod_X (R := ℝ) [c]
    have heq : FreeMonoid.ofList (c :: l) = FreeMonoid.of c * FreeMonoid.ofList l := rfl
    rw [ite_eq_left rfl, heq, hx, WordSeries.coeff_monomial_mul, one_mul]
  · rw [ite_eq_right hci, WordSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp' := congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.mp hp)
    rw [WordSeries.coeff_X, ite_eq_right (fun hu ↦ hci ?_), zero_mul]
    rw [hu] at hp'
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.cons.injEq] at hp'
    exact hp'.1

private lemma laplacian_eval_expectedSigDiscPoly_cons_cons (i j : Fin 2)
    (rest : List (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval y (MvPolynomial.laplacian
        (expectedSigDiscPoly (FreeMonoid.ofList (i :: j :: rest)))) =
      (if i = j then -MvPolynomial.eval y (expectedSigDiscPoly (FreeMonoid.ofList rest))
        else 0) -
        2 * MvPolynomial.eval y
          (MvPolynomial.pderiv i (expectedSigDiscPoly (FreeMonoid.ofList (j :: rest)))) := by
  have hpde := congrArg (WordSeries.coeff (FreeMonoid.ofList (i :: j :: rest)))
    (laplacianSeries_expectedSigDisc y)
  have hfn (u) : (fun z : EuclideanSpace ℝ (Fin 2) ↦ WordSeries.coeff u (expectedSigDisc z)) =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval z (expectedSigDiscPoly u) :=
    funext fun z ↦ coeff_expectedSigDisc u z
  have hL : WordSeries.coeff (FreeMonoid.ofList (i :: j :: rest))
      (laplacianSeries expectedSigDisc y) = MvPolynomial.eval y (MvPolynomial.laplacian
        (expectedSigDiscPoly (FreeMonoid.ofList (i :: j :: rest)))) := by
    rw [coeff_laplacianSeries, hfn, congrFun (MvPolynomial.laplacian_eval_euclidean _) y]
  rw [hL] at hpde; rw [hpde, sub_eq_add_neg, WordSeries.coeff_add, WordSeries.coeff_neg, neg_mul,
    WordSeries.coeff_neg, WordSeries.coeff_smul, smul_eq_mul, WordSeries.coeff_add, isoTensorR_def,
    add_mul, mul_assoc, mul_assoc, WordSeries.coeff_add, e1R_def, e2R_def, coeff_X_mul_cons,
    coeff_X_mul_cons, coeff_X_mul_cons, coeff_X_mul_cons, coeff_X_mul_cons, coeff_X_mul_cons]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp [coeff_expectedSigDisc] <;> ring

private lemma integral_wienerStratIterated_at_canExit {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ closedUnitDisc) (w : FreeMonoid (Fin 2)) :
    ∫ ω, wienerStratIterated 1 w.toList.reverse ((canExit' z ω).untopD 0) ω
      ∂(multiWienerMeasure (Fin 2)) =
      WordSeries.coeff w (expectedSigDisc z) := by
  let P := multiWienerMeasure (Fin 2)
  let L := w.toList
  let N := L.length
  let u (k : ℕ) : FreeMonoid (Fin 2) := FreeMonoid.ofList (L.take k)
  let v (k : ℕ) : FreeMonoid (Fin 2) := FreeMonoid.ofList (L.drop k)
  let X (k : ℕ) : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
    wienerStratIterated 1 (u k).toList.reverse
  let Q (k : ℕ) : MvPolynomial (Fin 2) ℝ := expectedSigDiscPoly (v k)
  let Φ (k : ℕ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
    MvPolynomial.eval (canDisp' z t ω) (Q k)
  let Y (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
    ∑ k ∈ Finset.range (N + 1), X k t ω * Φ k t ω
  have hu_nil : ∀ k ∈ Finset.range (N + 1), (u k).toList.reverse = [] ↔ k = 0 := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    rw [FreeMonoid.toList_ofList, List.reverse_eq_nil_iff, List.take_eq_nil_iff]
    constructor
    · rintro (rfl | hL)
      · rfl
      · have : N = 0 := by simp [N, hL]
        omega
    · intro hk0; left; exact hk0
  have hu_succ : ∀ m (hm : m < N),
      (u (m + 1)).toList.reverse = L[m] :: (u m).toList.reverse := fun m hm ↦ by
    simp only [u, List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some,
      List.reverse_append, List.reverse_singleton, List.singleton_append]
  have hu_succ₂ : ∀ m (hm : m + 1 < N),
      (u (m + 2)).toList.reverse = L[m + 1] :: L[m] :: (u m).toList.reverse := fun m hm ↦ by
    rw [hu_succ (m + 1) hm, hu_succ m (by omega)]
  have hv_N : v N = 1 := by
    simp [v, List.drop_of_length_le (show L.length ≤ N from le_rfl)]
  have hQ_N : Q N = 1 := by simp [Q, hv_N]
  have hv_cons : ∀ m (hm : m < N),
      v m = FreeMonoid.ofList (L[m] :: (v (m + 1)).toList) := fun m hm ↦ by
    simp only [v, List.cons_getElem_drop_succ (h := hm)]
  have hQ_lap : ∀ m (hm : m < N) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)),
      X m t ω * ((1 / 2 : ℝ) * MvPolynomial.eval (canDisp' z t ω) (MvPolynomial.laplacian (Q m))) =
        -(if hm2 : m + 1 < N then
            (if L[m] = L[m + 1] then (1 / 2 : ℝ) * X m t ω * Φ (m + 2) t ω else 0) else 0) -
          X m t ω * MvPolynomial.eval (canDisp' z t ω) (MvPolynomial.pderiv (L[m]) (Q (m + 1))) :=
    fun m hm t ω ↦ by
      by_cases hm2 : m + 1 < N
      · have hvm' : v m = FreeMonoid.ofList (L[m] :: L[m + 1] :: L.drop (m + 2)) := by
          rw [hv_cons m hm]; simp only [v, List.cons_getElem_drop_succ (h := hm2)]
        have hvm1' : v (m + 1) = FreeMonoid.ofList (L[m + 1] :: L.drop (m + 2)) := by
          simp only [v, List.cons_getElem_drop_succ (h := hm2)]
        have hlap := laplacian_eval_expectedSigDiscPoly_cons_cons L[m] L[m + 1]
          (L.drop (m + 2)) (canDisp' z t ω)
        rw [dite_eq_left hm2]; dsimp only [Φ, Q]; rw [hvm', hlap, hvm1']; dsimp only [v]
        split_ifs <;> ring
      · have hdrop1 : L.drop (m + 1) = [] :=
          List.drop_of_length_le (by dsimp only [N] at hm2; omega)
        have hvm : v m = FreeMonoid.of L[m] := by
          rw [hv_cons m hm]; dsimp only [v]; rw [hdrop1]; rfl
        have hQm : Q m = 0 := by dsimp only [Q]; rw [hvm, expectedSigDiscPoly_of]
        have hQm1 : Q (m + 1) = 1 := by
          have : m + 1 = N := by omega
          rw [this, hQ_N]
        rw [dite_eq_right hm2, hQm, hQm1, map_zero, map_zero, Derivation.map_one_eq_zero,
          map_zero]
        ring
  have hP_ito (k : ℕ) : IsMultiLocalItoProcess (fun t ω ↦ X k t ω * Φ k t ω)
      (fun ω ↦ (by classical exact if (u k).toList.reverse = [] then 1 else 0) *
        MvPolynomial.eval z (Q k))
      (fun t ω ↦ X k t ω * ((1 / 2 : ℝ) *
          MvPolynomial.eval (canDisp' z t ω) (MvPolynomial.laplacian (Q k))) +
        Φ k t ω * wienerStratDrift 1 (u k).toList.reverse t ω +
        ∑ c : Fin 2, wienerStratDiff 1 (u k).toList.reverse c t ω *
          MvPolynomial.eval (canDisp' z t ω) (MvPolynomial.pderiv c (Q k)))
      (fun c t ω ↦ X k t ω * MvPolynomial.eval (canDisp' z t ω) (MvPolynomial.pderiv c (Q k)) +
        Φ k t ω * wienerStratDiff 1 (u k).toList.reverse c t ω) :=
    isMultiLocalItoProcess_mul (isMultiLocalItoProcess_wienerStratIterated 1 (u k).toList.reverse)
      (isMultiLocalItoProcess_mvPolynomial_eval' z (Q k))
  have hY_sum := isMultiLocalItoProcess_finsetSum (Finset.range (N + 1)) fun k _ ↦ hP_ito k
  have hinit : (fun _ : MultiWienerSpace (Fin 2) ↦ ∑ k ∈ Finset.range (N + 1),
      (by classical exact if (u k).toList.reverse = [] then (1 : ℝ) else 0) *
        MvPolynomial.eval z (Q k)) =
      fun _ ↦ WordSeries.coeff w (expectedSigDisc z) := by
    ext ω
    rw [Finset.sum_eq_single 0]
    · have hu0 : (u 0).toList.reverse = [] := (hu_nil 0 (Finset.mem_range.mpr (by omega))).mpr rfl
      rw [ite_eq_left hu0, one_mul]
      dsimp only [Q, v]; simp [L, coeff_expectedSigDisc]
    · intro k hk hne
      rw [ite_eq_right ((hu_nil k hk).not.mpr hne), zero_mul]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  have hdrift : (fun t ω ↦ ∑ k ∈ Finset.range (N + 1),
      (X k t ω * ((1 / 2 : ℝ) * MvPolynomial.eval (canDisp' z t ω) (MvPolynomial.laplacian (Q k))) +
        Φ k t ω * wienerStratDrift 1 (u k).toList.reverse t ω +
        ∑ c : Fin 2, wienerStratDiff 1 (u k).toList.reverse c t ω *
          MvPolynomial.eval (canDisp' z t ω) (MvPolynomial.pderiv c (Q k)))) = 0 := by
    ext t ω; dsimp only [Pi.zero_apply]
    simp_rw [Finset.sum_add_distrib]
    have hT1 : ∑ k ∈ Finset.range (N + 1), X k t ω * ((1 / 2 : ℝ) *
        MvPolynomial.eval (canDisp' z t ω) (MvPolynomial.laplacian (Q k))) =
        ∑ m ∈ Finset.range N, if hm : m < N then (-(if hm2 : m + 1 < N then
            (if L[m] = L[m + 1] then (1 / 2 : ℝ) * X m t ω * Φ (m + 2) t ω else 0) else 0) -
          X m t ω * MvPolynomial.eval (canDisp' z t ω) (MvPolynomial.pderiv (L[m]) (Q (m + 1))))
        else 0 := by
      have hL1 : MvPolynomial.laplacian (1 : MvPolynomial (Fin 2) ℝ) = 0 := by
        simpa only [map_one] using MvPolynomial.laplacian_C (σ := Fin 2) (1 : ℝ)
      rw [Finset.sum_range_succ, hQ_N, hL1, map_zero, mul_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmN : m < N := Finset.mem_range.mp hm
      rw [dite_eq_left hmN]
      exact hQ_lap m hmN t ω
    have hT2 : ∑ k ∈ Finset.range (N + 1), Φ k t ω * wienerStratDrift 1 (u k).toList.reverse t ω =
        ∑ m ∈ Finset.range N, (if hm2 : m + 1 < N then
          (if L[m] = L[m + 1] then (1 / 2 : ℝ) * X m t ω * Φ (m + 2) t ω else 0) else 0) := by
      by_cases hN0 : N = 0
      · refine (Finset.sum_eq_zero fun k hk ↦ ?_).trans (Finset.sum_eq_zero fun m hm ↦ ?_).symm
        · have hk0 : k = 0 := by rw [Finset.mem_range] at hk; omega
          have huk : (u k).toList.reverse = [] := by simp [u, hk0]
          rw [huk, wienerStratDrift_nil]; simp
        · rw [Finset.mem_range] at hm; omega
      · by_cases hN1 : N = 1
        · refine (Finset.sum_eq_zero fun k hk ↦ ?_).trans (Finset.sum_eq_zero fun m hm ↦ ?_).symm
          · rw [Finset.mem_range] at hk
            rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
            · simp [u, wienerStratDrift_nil]
            · have hu1 : (u 1).toList.reverse = [L[0]'(by omega)] := by
                rw [hu_succ 0 (by omega)]; simp [u]
              rw [hu1, wienerStratDrift_singleton]; simp
          · rw [Finset.mem_range] at hm
            rw [dite_eq_right (by omega)]
        · have hN2 : 2 ≤ N := by omega
          conv_lhs =>
            rw [show N + 1 = (N - 1) + 1 + 1 by omega,
              Finset.sum_range_succ', Finset.sum_range_succ']
          have hu0 : (u 0).toList.reverse = [] := by simp [u]
          have hu1 : (u 1).toList.reverse = [L[0]'(by omega)] := by
            rw [hu_succ 0 (by omega), hu0]
          rw [hu0, hu1, wienerStratDrift_nil, wienerStratDrift_singleton]
          simp only [mul_zero, add_zero, zero_add]
          have hdrop : ∑ m ∈ Finset.range N, (if hm2 : m + 1 < N then
                (if L[m] = L[m + 1] then (1 / 2 : ℝ) * X m t ω * Φ (m + 2) t ω else 0) else 0) =
              ∑ m ∈ Finset.range (N - 1),
                (if h : m + 1 < N then
                  if L[m] = L[m + 1] then (1 / 2 : ℝ) * X m t ω * Φ (m + 2) t ω else 0
                else 0) := by
            rw [show Finset.range N = Finset.range ((N - 1) + 1) by congr 1; omega,
              Finset.sum_range_succ]
            simp [show ¬ (N - 1) + 1 < N by omega]
          rw [hdrop]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmN : m + 1 < N := by rw [Finset.mem_range] at hm; omega
          rw [dite_eq_left hmN, hu_succ₂ m hmN, wienerStratDrift_cons_cons]
          have h1 : (∑ k : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) L[m + 1] k *
                (1 : Matrix (Fin 2) (Fin 2) ℝ) L[m] k) =
              if L[m] = L[m + 1] then 1 else 0 := by
            rcases (by omega : L[m] = 0 ∨ L[m] = 1) with h0 | h0 <;>
              rcases (by omega : L[m + 1] = 0 ∨ L[m + 1] = 1) with h1 | h1 <;>
              simp [h0, h1, Matrix.one_apply]
          rw [h1]; dsimp only [X]; split_ifs <;> ring
    have hT3 : ∑ k ∈ Finset.range (N + 1), ∑ c : Fin 2,
          wienerStratDiff 1 (u k).toList.reverse c t ω *
            MvPolynomial.eval (canDisp' z t ω) (MvPolynomial.pderiv c (Q k)) =
        ∑ m ∈ Finset.range N, if hm : m < N then X m t ω *
          MvPolynomial.eval (canDisp' z t ω) (MvPolynomial.pderiv (L[m]) (Q (m + 1)))
        else 0 := by
      rw [Finset.sum_range_succ']
      have hu0 : (u 0).toList.reverse = [] := by simp [u]
      rw [hu0]; simp only [wienerStratDiff_nil, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmN : m < N := Finset.mem_range.mp hm
      rw [dite_eq_left hmN, hu_succ m hmN]
      simp only [wienerStratDiff_cons]
      rw [Finset.sum_eq_single L[m]]
      · rw [Matrix.one_apply_eq, one_mul]
      · intro c _ hne; rw [Matrix.one_apply_ne (Ne.symm hne), zero_mul, zero_mul]
      · simp
    rw [hT1, hT2, hT3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmN : m < N := Finset.mem_range.mp hm
    rw [dite_eq_left hmN, dite_eq_left hmN]
    ring
  rw [hinit, hdrift] at hY_sum
  have hdom_k : ∀ k : ℕ,
      ∃ G_k : MultiWienerSpace (Fin 2) → ℝ, Integrable G_k P ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |stoppedProcess (fun s ω' ↦ X k s ω' * Φ k s ω')
          (canExit' z) t ω| ≤ G_k ω := fun k ↦ by
    obtain ⟨Gk, hGk_int, hGk_dom⟩ :=
      exists_integrable_dom_stopped_wienerStrat hz (u k).toList.reverse
    obtain ⟨Mk, hMk⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      |>.exists_bound_of_continuousOn (continuous_eval_mvPolynomial (Q k)).continuousOn
    let M : ℝ := max Mk 0
    have hM_nn : 0 ≤ M := le_max_right Mk 0
    refine ⟨fun ω ↦ M * Gk ω, hGk_int.const_mul M, hGk_dom.mono fun ω hG t ↦ ?_⟩
    have hst : stoppedProcess (fun s ω' ↦ X k s ω' * Φ k s ω') (canExit' z) t ω =
        stoppedProcess (X k) (canExit' z) t ω * stoppedProcess (Φ k) (canExit' z) t ω := by
      by_cases hle : (t : WithTop ℝ≥0) ≤ canExit' z ω
      · simp [stoppedProcess_eq_of_le hle]
      · simp [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
    have hΦ_bd : |stoppedProcess (Φ k) (canExit' z) t ω| ≤ M := by
      let s : ℝ≥0 := if (t : WithTop ℝ≥0) ≤ canExit' z ω then t else (canExit' z ω).untopA
      have hs_le : (s : WithTop ℝ≥0) ≤ canExit' z ω := by
        dsimp only [s]; split_ifs with hle
        · exact hle
        · cases hτw : canExit' z ω with
          | top => exact absurd (hτw ▸ le_top) hle
          | coe v => exact le_rfl
      have hs_eq : stoppedProcess (Φ k) (canExit' z) t ω = Φ k s ω := by
        dsimp only [s]; split_ifs with hle
        · exact stoppedProcess_eq_of_le hle
        · exact stoppedProcess_eq_of_ge (lt_of_not_ge hle).le
      rw [hs_eq]
      have hmem := canDisp'_mem_closedUnitDisc_of_le hz hs_le
      rw [closedUnitDisc_def] at hmem
      exact ((Real.norm_eq_abs _).symm.trans_le (hMk _ hmem)).trans (le_max_left Mk 0)
    rw [hst, abs_mul]
    calc |stoppedProcess (X k) (canExit' z) t ω| * |stoppedProcess (Φ k) (canExit' z) t ω|
        ≤ M * |stoppedProcess (X k) (canExit' z) t ω| := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hΦ_bd (abs_nonneg _)
      _ ≤ M * Gk ω := mul_le_mul_of_nonneg_left (hG t) hM_nn
  choose Gf hGf_int hGf_dom using hdom_k
  let G (ω : MultiWienerSpace (Fin 2)) : ℝ := ∑ k ∈ Finset.range (N + 1), Gf k ω
  have hG_int : Integrable G P := integrable_finsetSum (Finset.range (N + 1)) fun k _ ↦ hGf_int k
  have hG_dom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |stoppedProcess Y (canExit' z) t ω| ≤ G ω := by
    filter_upwards [ae_all_iff.mpr hGf_dom] with ω hω t
    have hstopY : stoppedProcess Y (canExit' z) t ω = ∑ k ∈ Finset.range (N + 1),
        stoppedProcess (fun s ω' ↦ X k s ω' * Φ k s ω') (canExit' z) t ω := by
      by_cases hle : (t : WithTop ℝ≥0) ≤ canExit' z ω
      · simp [Y, stoppedProcess_eq_of_le hle]
      · simp [Y, stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
    rw [hstopY]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hω k t)
  have hexp := integral_stopped_canExit_eq_const_of_zero_drift hY_sum z hG_int hG_dom
  have hae_exit : (fun ω ↦ Y ((canExit' z ω).untopD 0) ω) =ᵐ[P]
      fun ω ↦ wienerStratIterated 1 w.toList.reverse ((canExit' z ω).untopD 0) ω := by
    filter_upwards [ae_canDisp'_at_exit_mem_unitCircle_of_mem_closedUnitDisc hz] with ω hcirc
    dsimp only [Y]
    rw [Finset.sum_eq_single N]
    · have hΦN : Φ N ((canExit' z ω).untopD 0) ω = 1 := by simp [Φ, hQ_N]
      have huN : u N = w := by
        dsimp only [u, N, L]; simp [List.take_length]
      rw [hΦN, mul_one]; dsimp only [X]; rw [huN]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      have hv_ne1 : v k ≠ 1 := fun hv1 ↦ by
        have hlen := congrArg (fun q : FreeMonoid (Fin 2) ↦ q.toList.length) hv1
        simp only [v, List.length_drop, FreeMonoid.toList_one, List.length_nil] at hlen
        dsimp only [N] at hk hne; omega
      have hΦk : Φ k ((canExit' z ω).untopD 0) ω = 0 := by
        dsimp only [Φ, Q]
        rw [← coeff_expectedSigDisc, expectedSigDisc_eq_one_of_mem_unitCircle hcirc,
          WordSeries.coeff_one, ite_eq_right hv_ne1]
      rw [hΦk, mul_zero]
    · intro hN; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hN
  rwa [integral_congr_ae hae_exit] at hexp

/-- **Lyons–Ni polynomial expectation identity**: for every `IsIndepBrownian W P` and
`z ∈ closedUnitDisc`, the coordinatewise expected stopped Brownian Stratonovich signature
coincides with the Lyons–Ni polynomial series `expectedSigDisc z`. -/
theorem expectedStoppedBrownianSig_eq_expectedSigDisc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedUnitDisc) :
    expectedStoppedBrownianSig z W P = expectedSigDisc z := by
  ext w
  rw [coeff_expectedStoppedBrownianSig]
  obtain ⟨haem, hmap⟩ := aemeasurable_and_map_planarWienerMap hW
  have hasm : AEStronglyMeasurable (fun ξ ↦ wienerStratIterated 1 w.toList.reverse
      ((canExit' z ξ).untopD 0) ξ) (multiWienerMeasure (Fin 2)) :=
    aestronglyMeasurable_stopped_at_canExit
      (isMultiLocalItoProcess_wienerStratIterated 1 w.toList.reverse) z
  have him := integral_map haem (hmap.symm ▸ hasm)
  rw [hmap, integral_wienerStratIterated_at_canExit hz w] at him
  simpa only [coeff_stoppedBrownianSig, canExit', canDisp'] using him.symm

/-! ### 3. Equivariance, Parity Symmetry, and Main Theorems on Brownian Signatures -/

/-- **Linear equivariance of expected stopped Brownian signatures**: for every linear map
`A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)`, `IsIndepBrownian W P`, and
`z ∈ closedUnitDisc`,
$\mathbb{E}[S(A[B^z])_{0, \tau_{\mathbb{D}}}] =
\mathbf{A}[\mathbb{E}[S(B^z)_{0, \tau_{\mathbb{D}}}]]$. -/
theorem expectedStoppedLinearBrownianSig_eq_tensorExtend
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P)
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedUnitDisc) :
    expectedStoppedLinearBrownianSig A z W P =
      tensorExtend (planarLinMatrix A) (expectedStoppedBrownianSig z W P) := by
  ext w
  rw [coeff_expectedStoppedLinearBrownianSig, coeff_tensorExtend]
  have hae := ae_stoppedLinearBrownianSig_eq hW A z
  rw [integral_congr_ae (hae.mono fun ω hω ↦ by rw [hω, coeff_tensorExtend]),
    integral_finsetSum Finset.univ fun _ _ ↦
      (integrable_coeff_stoppedBrownianSig hW hz _).const_mul _]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [integral_const_mul, coeff_expectedStoppedBrownianSig]

/-- **Linear equivariance against $\Phi_{\mathbb{D}}(z)$**:
$\mathbb{E}[S(A[B^z])_{0, \tau_{\mathbb{D}}}] = \mathbf{A}[\Phi_{\mathbb{D}}(z)]$. -/
theorem expectedStoppedLinearBrownianSig_eq_tensorExtend_expectedSigDisc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P)
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedUnitDisc) :
    expectedStoppedLinearBrownianSig A z W P =
      tensorExtend (planarLinMatrix A) (expectedSigDisc z) := by
  rw [expectedStoppedLinearBrownianSig_eq_tensorExtend hW A hz,
    expectedStoppedBrownianSig_eq_expectedSigDisc hW hz]

/-- **Distributional invariance of expected stopped Brownian signatures under orthogonal
isometries**: rotating the driving Brownian motion by `U` leaves the expected stopped signature
from `U z` unchanged. -/
theorem expectedStoppedBrownianSig_orthRotatedProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P)
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedUnitDisc) :
    expectedStoppedBrownianSig (U z) (orthRotatedProcess U.toLinearIsometry W) P =
      expectedStoppedBrownianSig (U z) W P := by
  have hzU : U z ∈ closedUnitDisc := by
    rw [mem_closedUnitDisc_iff, U.norm_map]; exact mem_closedUnitDisc_iff.mp hz
  rw [expectedStoppedBrownianSig_eq_expectedSigDisc (hW.orthRotatedProcess U.toLinearIsometry) hzU,
    expectedStoppedBrownianSig_eq_expectedSigDisc hW hzU]

private lemma planarLinMatrix_rotEuclidean (θ : ℝ) :
    planarLinMatrix (rotEuclidean θ).toLinearMap = rotMatrix θ := by
  ext i j
  rw [planarLinMatrix_def, LinearMap.toMatrix_apply]
  have hb : ∀ k : Fin 2, ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis k) =
      EuclideanSpace.single k 1 := fun k ↦ by
    simp [EuclideanSpace.basisFun_apply]
  rw [hb j, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp [rotEuclidean_def, rotMatrix_def]

/-- Linearly rotating the driving Brownian motion multiplies its expected stopped signature by
$\mathbf{R}(\theta)$. -/
theorem expectedStoppedLinearBrownianSig_rotEuclidean
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) (θ : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ closedUnitDisc) :
    expectedStoppedLinearBrownianSig (rotEuclidean θ).toLinearMap z W P =
      rotSeries θ (expectedStoppedBrownianSig z W P) := by
  rw [expectedStoppedLinearBrownianSig_eq_tensorExtend hW _ hz, planarLinMatrix_rotEuclidean,
    rotSeries_def]

/-- **Rotational invariance of expected stopped Brownian signatures**: for every
`IsIndepBrownian W P`, `θ : ℝ`, and `z ∈ closedUnitDisc`,
$\mathbb{E}[S(B^{R(\theta)z})_{0, \tau_{\mathbb{D}}}] =
\mathbf{R}(\theta)[\mathbb{E}[S(B^z)_{0, \tau_{\mathbb{D}}}]]$. -/
theorem expectedStoppedBrownianSig_rotEuclidean
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) (θ : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ closedUnitDisc) :
    expectedStoppedBrownianSig (rotEuclidean θ z) W P =
      rotSeries θ (expectedStoppedBrownianSig z W P) := by
  have hz' : rotEuclidean θ z ∈ closedUnitDisc := by
    rw [mem_closedUnitDisc_iff, (rotEuclidean θ).norm_map]
    exact mem_closedUnitDisc_iff.mp hz
  rw [expectedStoppedBrownianSig_eq_expectedSigDisc hW hz', expectedSigDisc_rotEuclidean,
    ← expectedStoppedBrownianSig_eq_expectedSigDisc hW hz]

/-- **Polar separation of variables for expected stopped Brownian signatures**: for `|r| ≤ 1` and
`θ : ℝ`, $\mathbb{E}[S(B^{(r\cos\theta, r\sin\theta)})_{0, \tau_{\mathbb{D}}}] =
\mathbf{R}(\theta)[\mathbb{E}[S(B^{(r, 0)})_{0, \tau_{\mathbb{D}}}]]$. -/
theorem expectedStoppedBrownianSig_polarPoint
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) {r : ℝ} (hr : |r| ≤ 1) (θ : ℝ) :
    expectedStoppedBrownianSig (polarPoint r θ) W P =
      rotSeries θ (expectedStoppedBrownianSig (polarPoint r 0) W P) := by
  rw [← rotEuclidean_radial,
    expectedStoppedBrownianSig_rotEuclidean hW θ (polarPoint_mem_closedUnitDisc_iff.mpr (by simpa))]

/-- **Central-inversion parity symmetry of expected stopped Brownian signatures**:
$\mathbb{E}[S(B^{-z})_{0, \tau_{\mathbb{D}}}] =
\mathbf{(-I_2)}[\mathbb{E}[S(B^z)_{0, \tau_{\mathbb{D}}}]]$. -/
theorem expectedStoppedBrownianSig_neg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedUnitDisc) :
    expectedStoppedBrownianSig (-z) W P =
      tensorExtend (-1) (expectedStoppedBrownianSig z W P) := by
  have hz' : -z ∈ closedUnitDisc := by
    rw [mem_closedUnitDisc_iff, norm_neg]; exact mem_closedUnitDisc_iff.mp hz
  rw [expectedStoppedBrownianSig_eq_expectedSigDisc hW hz', expectedSigDisc_neg,
    ← expectedStoppedBrownianSig_eq_expectedSigDisc hW hz]

/-- Distributional negation identity for expected stopped Brownian signatures:
$\mathbb{E}[S((-B)^{-z})_{0, \tau_{\mathbb{D}}}] =
\mathbb{E}[S((-I_2)[B^z])_{0, \tau_{\mathbb{D}}}]$. -/
theorem expectedStoppedBrownianSig_neg_eq_linear
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedUnitDisc) :
    expectedStoppedBrownianSig (-z) (fun i t ω ↦ -W i t ω) P =
      expectedStoppedLinearBrownianSig (-LinearMap.id) z W P := by
  have hz' : -z ∈ closedUnitDisc := by
    rw [mem_closedUnitDisc_iff, norm_neg]; exact mem_closedUnitDisc_iff.mp hz
  have hmat : planarLinMatrix (-LinearMap.id :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = -1 := by
    rw [planarLinMatrix_def, map_neg, LinearMap.toMatrix_id]
  rw [expectedStoppedBrownianSig_eq_expectedSigDisc hW.neg hz', expectedSigDisc_neg,
    ← expectedStoppedBrownianSig_eq_expectedSigDisc hW hz,
    expectedStoppedLinearBrownianSig_eq_tensorExtend hW (-LinearMap.id) hz, hmat]

/-- **Central-inversion parity symmetry of the radial power-series coefficients**, deduced from
central-inversion invariance of stopped planar Brownian motion `expectedStoppedBrownianSig_neg`:
`IsParitySymmetricSeq radialCoeff`. -/
theorem isParitySymmetricSeq_radialCoeff : IsParitySymmetricSeq radialCoeff := by
  intro n
  ext w
  rw [tensorExtend_neg_one_coeff, WordSeries.coeff_smul, smul_eq_mul]
  let P := polyAtRadial (expectedSigDiscPoly w)
  let Q : Polynomial ℝ := ∑ k ∈ Finset.range (P.natDegree + 1),
    Polynomial.C ((-1 : ℝ) ^ k * P.coeff k) * Polynomial.X ^ k
  have hev : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, P.eval (-r) = Q.eval r := fun r _ ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
    dsimp only [Q]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [neg_pow r k]; ring
  have hinf : ∀ r ∈ Set.Ioo (-1 : ℝ) 1,
      Q.eval r = (Polynomial.C ((-1 : ℝ) ^ w.toList.length) * P).eval r := fun r hr ↦ by
    have hrad : |r| ≤ 1 := abs_le.mpr ⟨hr.1.le, hr.2.le⟩
    have hzr : polarPoint r 0 ∈ closedUnitDisc := polarPoint_mem_closedUnitDisc_iff.mpr hrad
    have hneg := expectedStoppedBrownianSig_neg (isIndepBrownian_can) hzr
    have hw := congrArg (WordSeries.coeff w) hneg
    rw [expectedStoppedBrownianSig_eq_expectedSigDisc isIndepBrownian_can
        (by rw [mem_closedUnitDisc_iff, norm_neg]; exact mem_closedUnitDisc_iff.mp hzr),
      expectedStoppedBrownianSig_eq_expectedSigDisc isIndepBrownian_can hzr,
      show -polarPoint r 0 = polarPoint (-r) 0 by
        ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [polarPoint_def],
      tensorExtend_neg_one_coeff, coeff_expectedSigDisc, coeff_expectedSigDisc,
      ← eval_polyAtRadial, ← eval_polyAtRadial] at hw
    rw [← hev r hr, hw]
    simp [P]
  have hpoly : Q = Polynomial.C ((-1 : ℝ) ^ w.toList.length) * P :=
    Polynomial.eq_of_infinite_eval_eq Q _
      ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono hinf)
  have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff n) hpoly
  rw [Polynomial.coeff_C_mul] at hc
  by_cases hn : n < P.natDegree + 1
  · have hQc : Q.coeff n = (-1 : ℝ) ^ n * P.coeff n := by
      dsimp only [Q]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hk; rw [ite_eq_right (Ne.symm hk)]
      · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
    rw [hQc] at hc
    simpa only [coeff_radialCoeff, P, mul_comm] using hc.symm
  · have hP0 : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_radialCoeff, show polyAtRadial (expectedSigDiscPoly w) = P from rfl, hP0,
      mul_zero, mul_zero]

/-- **Polar rotated spectral series representation for stopped Brownian motion** (with the
$1 / 2^n$ Bessel–eigenbasis normalization): for every `IsIndepBrownian W P`, `|r| ≤ 1`,
`θ : ℝ`, and word `w : FreeMonoid (Fin 2)`. -/
theorem expectedStoppedBrownianSig_polarPoint_eq_series
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) {r : ℝ} (hr : |r| ≤ 1) (θ : ℝ) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (ofRealSeries (expectedStoppedBrownianSig (polarPoint r θ) W P)) =
      WordSeries.coeff w
        (rotSeriesC θ
          (WordSeries.mk fun u ↦
            ∑ β ∈ Finset.Icc (-(u.toList.length : ℤ)) u.toList.length,
              ∑ n ∈ Finset.Icc β.natAbs u.toList.length,
                ((((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
                    (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                      ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) *
                  (1 / (2 : ℂ) ^ n)) * (r : ℂ) ^ n) *
                  WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β))) := by
  rw [expectedStoppedBrownianSig_eq_expectedSigDisc hW (polarPoint_mem_closedUnitDisc_iff.mpr hr)]
  exact expectedSigDisc_polarPoint_eq_series r θ w

/-- **Cartesian rotated spectral series representation for stopped Brownian motion** (with the
$1 / 2^n$ normalization) for every `IsIndepBrownian W P` and `z ∈ closedUnitDisc`. -/
theorem expectedStoppedBrownianSig_eq_series
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedUnitDisc) :
    ∃ r ≥ 0, ∃ θ : ℝ, z = polarPoint r θ ∧ ∀ w : FreeMonoid (Fin 2),
      WordSeries.coeff w (ofRealSeries (expectedStoppedBrownianSig z W P)) =
        WordSeries.coeff w
          (rotSeriesC θ
            (WordSeries.mk fun u ↦
              ∑ β ∈ Finset.Icc (-(u.toList.length : ℤ)) u.toList.length,
                ∑ n ∈ Finset.Icc β.natAbs u.toList.length,
                  ((((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
                      (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                        ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) *
                    (1 / (2 : ℂ) ^ n)) * (r : ℂ) ^ n) *
                    WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β))) := by
  rw [expectedStoppedBrownianSig_eq_expectedSigDisc hW hz]
  exact expectedSigDisc_eq_series z

/-- **Polar infinite-`tsum` spectral series representation for stopped Brownian motion** (with
$1 / 2^n$ normalization). -/
theorem expectedStoppedBrownianSig_polarPoint_eq_tsum
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) {r : ℝ} (hr : |r| ≤ 1) (θ : ℝ) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (ofRealSeries (expectedStoppedBrownianSig (polarPoint r θ) W P)) =
      WordSeries.coeff w
        (rotSeriesC θ
          (WordSeries.mk fun u ↦
            ∑' β : ℤ, ∑' n : ℕ,
              ((((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
                  (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                    ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) *
                (1 / (2 : ℂ) ^ n)) * (r : ℂ) ^ n) *
                WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β))) := by
  rw [expectedStoppedBrownianSig_eq_expectedSigDisc hW (polarPoint_mem_closedUnitDisc_iff.mpr hr)]
  exact expectedSigDisc_polarPoint_eq_tsum r θ w

/-- **Cartesian infinite-`tsum` spectral series representation for stopped Brownian motion** (with
$1 / 2^n$ normalization) for every `IsIndepBrownian W P` and `z ∈ closedUnitDisc`. -/
theorem expectedStoppedBrownianSig_eq_tsum
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedUnitDisc) :
    ∃ r ≥ 0, ∃ θ : ℝ, z = polarPoint r θ ∧ ∀ w : FreeMonoid (Fin 2),
      WordSeries.coeff w (ofRealSeries (expectedStoppedBrownianSig z W P)) =
        WordSeries.coeff w
          (rotSeriesC θ
            (WordSeries.mk fun u ↦
              ∑' β : ℤ, ∑' n : ℕ,
                ((((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
                    (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                      ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) *
                  (1 / (2 : ℂ) ^ n)) * (r : ℂ) ^ n) *
                  WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β))) := by
  rw [expectedStoppedBrownianSig_eq_expectedSigDisc hW hz]
  exact expectedSigDisc_eq_tsum z

/-- **Leading-order degree-$i$ expansion for stopped Brownian motion**: for `|r| ≤ 1`,
$\rho_i[\mathbb{E}[S(B^{(r\cos\theta, r\sin\theta)})_{0, \tau_{\mathbb{D}}}]] =
\sum_{n=0}^i r^n \mathbf{R}(\theta)[\rho_i(a_n)]$ with $\rho_n(a_n)$ explicitly given by
`homogeneousProj_radialCoeff_eq`. -/
theorem homogeneousProj_expectedStoppedBrownianSig_polarPoint
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) {r : ℝ} (hr : |r| ≤ 1) (θ : ℝ) (i : ℕ) :
    WordSeries.homogeneousProj ℝ (Fin 2) i (expectedStoppedBrownianSig (polarPoint r θ) W P) =
      ∑ n ∈ Finset.range (i + 1),
        (r ^ n) • rotSeries θ (WordSeries.homogeneousProj ℝ (Fin 2) i (radialCoeff n)) := by
  rw [expectedStoppedBrownianSig_eq_expectedSigDisc hW (polarPoint_mem_closedUnitDisc_iff.mpr hr)]
  exact homogeneousProj_expectedSigDisc_polarPoint r θ i

/-- **Degree-$4$ homogeneous polynomial component $E_{4,4}$ on genuine stopped Brownian motion**:
for every `IsIndepBrownian W P` and `z ∈ closedUnitDisc`, the degree-$4$ homogeneous polynomial
component of the level-$4$ expected stopped Brownian signature agrees with
`exampleE44Cartesian z`. -/
theorem exampleE44Cartesian_eq_stoppedBrownianSig_homogeneousComponent
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedUnitDisc)
    {w : FreeMonoid (Fin 2)} (hw : w.toList.length = 4) :
    WordSeries.coeff w (exampleE44Cartesian z) =
      MvPolynomial.eval z (MvPolynomial.homogeneousComponent 4
        (expectedSigDiscPoly w)) ∧
    WordSeries.coeff w (expectedStoppedBrownianSig z W P) =
      MvPolynomial.eval z (expectedSigDiscPoly w) :=
  ⟨coeff_exampleE44Cartesian_eq_homogeneousComponent z hw, by
    rw [expectedStoppedBrownianSig_eq_expectedSigDisc hW hz, coeff_expectedSigDisc]⟩

/-- **Disproof of the un-scaled spectral formula directly on `expectedStoppedBrownianSig`**: for
every `IsIndepBrownian W P`, evaluating the rotated spectral formula without the $1 / 2^n$ factor at
the interior point $z = (1/2, 0)^T \in \mathbb{D}$ on $e_1 \otimes e_1$ yields $0 \neq 3 / 16 =
\rho_{e_1 \otimes e_1}(\mathbb{E}[S(B^{(1/2,0)})_{0, \tau_{\mathbb{D}}}])$. -/
theorem unscaled_mainTheorem_formula_ne_expectedStoppedBrownianSig
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) :
    let w : FreeMonoid (Fin 2) := FreeMonoid.of 0 * FreeMonoid.of 0
    polarPoint (1 / 2) 0 ∈ unitDisc ∧
      WordSeries.coeff w
          (rotSeriesC 0
            (WordSeries.mk fun u ↦
              ∑ β ∈ Finset.Icc (-(u.toList.length : ℤ)) u.toList.length,
                ∑ n ∈ Finset.Icc β.natAbs u.toList.length,
                  (((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
                      (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                        ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) * (1 / 2 : ℂ) ^ n) *
                    WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β))) ≠
        WordSeries.coeff w
          (ofRealSeries (expectedStoppedBrownianSig (polarPoint (1 / 2) 0) W P)) := by
  have hmem := unscaled_mainTheorem_formula_ne_expectedSigDisc.1
  rw [expectedStoppedBrownianSig_eq_expectedSigDisc hW (Metric.ball_subset_closedBall hmem)]
  exact unscaled_mainTheorem_formula_ne_expectedSigDisc

end Papers.arxiv_2311_03279
