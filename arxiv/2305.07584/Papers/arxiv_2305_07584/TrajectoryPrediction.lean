module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biqian Feng, Chenyuan Feng, Daquan Feng,
   Yongpeng Wu, Xiang-Gen Xia, "Proactive Content Caching Scheme in Urban Vehicular Networks",
   arXiv:2305.07584 (v1), https://arxiv.org/abs/2305.07584. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.Recurrent

/-!
# Three-Stage LSTM Trajectory Prediction Scheme

This module formalizes the vehicle trajectory prediction architecture and training loss from
`arXiv:2305.07584v1` (Section 4, Equations (10)–(14), Figure 3):

1. **Zero-padded RSU embedding layer (`rsuEmbedSequence`)**: maps discrete trajectories in
   `Fin (R + 1)` with padding symbol `0` into `Fin N → ℝ^{dRsu}`.
2. **Three-stage LSTM pipeline (`dailyFeature`, `fuseFeatures`, `predictResidenceTimeEmb`,
   `predictResidenceTime`)**: daily trajectory feature extraction via `LSTM_1`, periodic feature
   fusion across `L` historical days via `LSTM_2`, and intraday residence-time prediction via
   `LSTM_3` followed by `ReLU(h̄ W + b)` (nonnegative everywhere and continuous in both
   continuous embeddings and discrete-lookup embedding weights).
3. **Training objective (`trajectoryMseLoss`)**: mean squared error loss
   `∑ v, (1 / 2) ‖o^v - ô^v‖²`, nonnegativity, and zero-loss characterization.

## Source correspondence

- `FINAL_VERSION.tex`: Section 4
  (`\label{Trajectory Prediction Scheme}`, Equations (10)–(14), Figure 3).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_07584

public section

noncomputable section

section TrajectoryPrediction

/-- Zero-padded RSU embedding lookup mapping a trajectory in `Fin (R + 1)` to `Fin N → ℝ^{dRsu}`,
enforcing zero output at padding index `0`. -/
def rsuEmbedSequence {R dRsu N : ℕ} (rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ)
    (traj : Fin N → Fin (R + 1)) : Fin N → Fin dRsu → ℝ :=
  fun i ↦ if traj i = 0 then 0 else rsuEmbed (traj i)

theorem rsuEmbedSequence_def {R dRsu N : ℕ} (rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ)
    (traj : Fin N → Fin (R + 1)) :
    rsuEmbedSequence rsuEmbed traj =
      fun i ↦ if traj i = 0 then 0 else rsuEmbed (traj i) := by
  unfold rsuEmbedSequence; rfl

@[simp]
theorem rsuEmbedSequence_apply {R dRsu N : ℕ} (rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ)
    (traj : Fin N → Fin (R + 1)) (i : Fin N) :
    rsuEmbedSequence rsuEmbed traj i = if traj i = 0 then 0 else rsuEmbed (traj i) := by
  unfold rsuEmbedSequence; rfl

/-- Padding index `0` in `traj` always maps to the zero embedding vector. -/
theorem rsuEmbedSequence_pad {R dRsu N : ℕ} (rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ)
    (traj : Fin N → Fin (R + 1)) {i : Fin N} (hi : traj i = 0) :
    rsuEmbedSequence rsuEmbed traj i = 0 := by
  rw [rsuEmbedSequence_apply, ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]

/-- When `rsuEmbed 0 = 0`, `rsuEmbedSequence` coincides pointwise with `rsuEmbed (traj i)`. -/
theorem rsuEmbedSequence_eq_of_zero_pad {R dRsu N : ℕ}
    {rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ} (h0 : rsuEmbed 0 = 0)
    (traj : Fin N → Fin (R + 1)) (i : Fin N) :
    rsuEmbedSequence rsuEmbed traj i = rsuEmbed (traj i) := by
  by_cases hi : traj i = 0
  · rw [rsuEmbedSequence_pad rsuEmbed traj hi, hi, h0]
  · rw [rsuEmbedSequence_apply, ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]

/-- Continuity of `rsuEmbedSequence · traj` in the RSU embedding matrix `rsuEmbed`. -/
theorem continuous_rsuEmbedSequence {R dRsu N : ℕ} (traj : Fin N → Fin (R + 1)) :
    Continuous (fun rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ ↦
      rsuEmbedSequence rsuEmbed traj) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : traj i = 0
  · have hfun : (fun rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ ↦
        rsuEmbedSequence rsuEmbed traj i) = fun _ ↦ 0 := by
      ext rsuEmbed j; rw [rsuEmbedSequence_pad rsuEmbed traj hi]
    rw [hfun]; exact continuous_const
  · have hfun : (fun rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ ↦
        rsuEmbedSequence rsuEmbed traj i) = fun rsuEmbed ↦ rsuEmbed (traj i) := by
      ext rsuEmbed j; rw [rsuEmbedSequence_apply, ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
    rw [hfun]; exact continuous_apply (traj i)

/-- Daily feature extraction applying `lstm1` over an embedded daily trajectory from `(0, 0)`. -/
def dailyFeature {dRsu dDaily N : ℕ} (lstm1 : NeuralNetwork.LstmCell dRsu dDaily)
    (embDay : Fin N → Fin dRsu → ℝ) : (Fin dDaily → ℝ) × (Fin dDaily → ℝ) :=
  lstm1.evalForwardPairs (0, 0) embDay (Fin.last N)

theorem dailyFeature_def {dRsu dDaily N : ℕ} (lstm1 : NeuralNetwork.LstmCell dRsu dDaily)
    (embDay : Fin N → Fin dRsu → ℝ) :
    dailyFeature lstm1 embDay = lstm1.evalForwardPairs (0, 0) embDay (Fin.last N) := by
  unfold dailyFeature; rfl

/-- Historical feature fusion applying `lstm2` over concatenated daily state pairs `(h_ℓ, c_ℓ)`.
-/
def fuseFeatures {dDaily dHid L : ℕ} (lstm2 : NeuralNetwork.LstmCell (dDaily + dDaily) dHid)
    (dailyStates : Fin L → (Fin dDaily → ℝ) × (Fin dDaily → ℝ)) :
    (Fin dHid → ℝ) × (Fin dHid → ℝ) :=
  lstm2.evalForwardPairs (0, 0) (fun ℓ ↦ Fin.append (dailyStates ℓ).1 (dailyStates ℓ).2)
    (Fin.last L)

theorem fuseFeatures_def {dDaily dHid L : ℕ}
    (lstm2 : NeuralNetwork.LstmCell (dDaily + dDaily) dHid)
    (dailyStates : Fin L → (Fin dDaily → ℝ) × (Fin dDaily → ℝ)) :
    fuseFeatures lstm2 dailyStates =
      lstm2.evalForwardPairs (0, 0) (fun ℓ ↦ Fin.append (dailyStates ℓ).1 (dailyStates ℓ).2)
        (Fin.last L) := by
  unfold fuseFeatures; rfl

/-- Predicted RSU residence time from continuous embedded historical and intraday trajectories. -/
def predictResidenceTimeEmb {R dRsu dDaily dHid L N : ℕ}
    (lstm1 : NeuralNetwork.LstmCell dRsu dDaily)
    (lstm2 : NeuralNetwork.LstmCell (dDaily + dDaily) dHid)
    (lstm3 : NeuralNetwork.LstmCell dRsu dHid) (outLayer : NeuralNetwork.AffineLayer dHid R)
    (embHist : Fin L → Fin N → Fin dRsu → ℝ) (embIntra : Fin N → Fin dRsu → ℝ) : Fin R → ℝ :=
  let his := fuseFeatures lstm2 (fun ℓ ↦ dailyFeature lstm1 (embHist ℓ))
  let bar := lstm3.evalForwardPairs his embIntra (Fin.last N)
  NeuralNetwork.multidimAct NeuralNetwork.relu (outLayer.eval bar.1)

/-- Predicted RSU residence time from discrete historical and intraday RSU trajectories. -/
def predictResidenceTime {R dRsu dDaily dHid L N : ℕ}
    (rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ) (lstm1 : NeuralNetwork.LstmCell dRsu dDaily)
    (lstm2 : NeuralNetwork.LstmCell (dDaily + dDaily) dHid)
    (lstm3 : NeuralNetwork.LstmCell dRsu dHid) (outLayer : NeuralNetwork.AffineLayer dHid R)
    (zHist : Fin L → Fin N → Fin (R + 1)) (zIntra : Fin N → Fin (R + 1)) : Fin R → ℝ :=
  predictResidenceTimeEmb lstm1 lstm2 lstm3 outLayer
    (fun ℓ ↦ rsuEmbedSequence rsuEmbed (zHist ℓ)) (rsuEmbedSequence rsuEmbed zIntra)

theorem predictResidenceTimeEmb_def {R dRsu dDaily dHid L N : ℕ}
    (lstm1 : NeuralNetwork.LstmCell dRsu dDaily)
    (lstm2 : NeuralNetwork.LstmCell (dDaily + dDaily) dHid)
    (lstm3 : NeuralNetwork.LstmCell dRsu dHid) (outLayer : NeuralNetwork.AffineLayer dHid R)
    (embHist : Fin L → Fin N → Fin dRsu → ℝ) (embIntra : Fin N → Fin dRsu → ℝ) :
    predictResidenceTimeEmb lstm1 lstm2 lstm3 outLayer embHist embIntra =
      NeuralNetwork.multidimAct NeuralNetwork.relu (outLayer.eval (lstm3.evalForwardPairs
        (fuseFeatures lstm2 (fun ℓ ↦ dailyFeature lstm1 (embHist ℓ)))
        embIntra (Fin.last N)).1) := by
  unfold predictResidenceTimeEmb; rfl

theorem predictResidenceTime_def {R dRsu dDaily dHid L N : ℕ}
    (rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ) (lstm1 : NeuralNetwork.LstmCell dRsu dDaily)
    (lstm2 : NeuralNetwork.LstmCell (dDaily + dDaily) dHid)
    (lstm3 : NeuralNetwork.LstmCell dRsu dHid) (outLayer : NeuralNetwork.AffineLayer dHid R)
    (zHist : Fin L → Fin N → Fin (R + 1)) (zIntra : Fin N → Fin (R + 1)) :
    predictResidenceTime rsuEmbed lstm1 lstm2 lstm3 outLayer zHist zIntra =
      predictResidenceTimeEmb lstm1 lstm2 lstm3 outLayer
        (fun ℓ ↦ rsuEmbedSequence rsuEmbed (zHist ℓ)) (rsuEmbedSequence rsuEmbed zIntra) := by
  unfold predictResidenceTime; rfl

/-- Every predicted residence time is nonnegative due to the final `ReLU` activation. -/
theorem predictResidenceTime_nonneg {R dRsu dDaily dHid L N : ℕ}
    (rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ) (lstm1 : NeuralNetwork.LstmCell dRsu dDaily)
    (lstm2 : NeuralNetwork.LstmCell (dDaily + dDaily) dHid)
    (lstm3 : NeuralNetwork.LstmCell dRsu dHid) (outLayer : NeuralNetwork.AffineLayer dHid R)
    (zHist : Fin L → Fin N → Fin (R + 1)) (zIntra : Fin N → Fin (R + 1)) (r : Fin R) :
    0 ≤ predictResidenceTime rsuEmbed lstm1 lstm2 lstm3 outLayer zHist zIntra r := by
  rw [predictResidenceTime_def, predictResidenceTimeEmb_def, NeuralNetwork.multidimAct_apply]
  exact NeuralNetwork.relu_nonneg _

private lemma contDiff_finAppend_joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {k : WithTop ℕ∞} {f : E → Fin m → ℝ} {g : E → Fin n → ℝ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x ↦ Fin.append (f x) (g x)) := by
  refine contDiff_pi.mpr fun j ↦ Fin.addCases (motive := fun j ↦
      ContDiff ℝ k fun x ↦ Fin.append (f x) (g x) j) (fun i ↦ ?_) (fun i ↦ ?_) j
  · have h : (fun x ↦ Fin.append (f x) (g x) (Fin.castAdd n i)) = fun x ↦ f x i :=
      funext fun x ↦ Fin.append_left (f x) (g x) i
    rw [h]; exact (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp hf
  · have h : (fun x ↦ Fin.append (f x) (g x) (Fin.natAdd m i)) = fun x ↦ g x i :=
      funext fun x ↦ Fin.append_right (f x) (g x) i
    rw [h]; exact (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp hg

private lemma contDiff_evalForwardPairs_joint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {inDim hidDim seqLen : ℕ} (cell : NeuralNetwork.LstmCell inDim hidDim)
    {k : WithTop ℕ∞} {init : E → (Fin hidDim → ℝ) × (Fin hidDim → ℝ)}
    {x : E → Fin seqLen → Fin inDim → ℝ} (hinit : ContDiff ℝ k init) (hx : ContDiff ℝ k x) :
    ContDiff ℝ k (fun u ↦ cell.evalForwardPairs (init u) (x u)) := by
  refine contDiff_pi.mpr fun t ↦ Fin.induction (motive := fun s ↦
      ContDiff ℝ k fun u ↦ cell.evalForwardPairs (init u) (x u) s) ?_ (fun s ih ↦ ?_) t
  · simpa only [NeuralNetwork.LstmCell.evalForwardPairs_zero] using hinit
  · simp_rw [NeuralNetwork.LstmCell.evalForwardPairs_succ]
    exact cell.contDiff_step_uncurry.comp₂ ((contDiff_apply ℝ _ s).comp hx) ih

/-- Predicted residence time from continuous embedded trajectories is jointly continuous in
`(embHist, embIntra)`. -/
theorem continuous_predictResidenceTimeEmb {R dRsu dDaily dHid L N : ℕ}
    (lstm1 : NeuralNetwork.LstmCell dRsu dDaily)
    (lstm2 : NeuralNetwork.LstmCell (dDaily + dDaily) dHid)
    (lstm3 : NeuralNetwork.LstmCell dRsu dHid) (outLayer : NeuralNetwork.AffineLayer dHid R) :
    Continuous (fun p : (Fin L → Fin N → Fin dRsu → ℝ) × (Fin N → Fin dRsu → ℝ) ↦
      predictResidenceTimeEmb lstm1 lstm2 lstm3 outLayer p.1 p.2) := by
  have hfuse : ContDiff ℝ (0 : ℕ∞)
      (fun p : (Fin L → Fin N → Fin dRsu → ℝ) × (Fin N → Fin dRsu → ℝ) ↦
        fuseFeatures lstm2 (fun ℓ ↦ dailyFeature lstm1 (p.1 ℓ))) := by
    have hdaily_cd : ∀ ℓ : Fin L, ContDiff ℝ (0 : ℕ∞)
        (fun p : (Fin L → Fin N → Fin dRsu → ℝ) × (Fin N → Fin dRsu → ℝ) ↦
          dailyFeature lstm1 (p.1 ℓ)) := fun ℓ ↦ by
      have hfun : (fun p : (Fin L → Fin N → Fin dRsu → ℝ) × (Fin N → Fin dRsu → ℝ) ↦
            dailyFeature lstm1 (p.1 ℓ)) =
          fun p ↦ lstm1.evalForwardPairs (0, 0) (p.1 ℓ) (Fin.last N) :=
        funext fun p ↦ dailyFeature_def lstm1 (p.1 ℓ)
      rw [hfun]
      exact (contDiff_apply ℝ _ (Fin.last N)).comp
        ((lstm1.contDiff_evalForwardPairs (0, 0)).comp
          ((contDiff_apply ℝ (fun _ : Fin L ↦ Fin N → Fin dRsu → ℝ) ℓ).comp contDiff_fst))
    have hfun : (fun p : (Fin L → Fin N → Fin dRsu → ℝ) × (Fin N → Fin dRsu → ℝ) ↦
          fuseFeatures lstm2 (fun ℓ ↦ dailyFeature lstm1 (p.1 ℓ))) =
        fun p ↦ lstm2.evalForwardPairs (0, 0)
          (fun ℓ ↦ Fin.append (dailyFeature lstm1 (p.1 ℓ)).1 (dailyFeature lstm1 (p.1 ℓ)).2)
          (Fin.last L) :=
      funext fun p ↦ fuseFeatures_def lstm2 _
    rw [hfun]
    refine (contDiff_apply ℝ _ (Fin.last L)).comp
      ((lstm2.contDiff_evalForwardPairs (0, 0)).comp (contDiff_pi.mpr fun ℓ ↦ ?_))
    exact contDiff_finAppend_joint (contDiff_fst.comp (hdaily_cd ℓ))
      (contDiff_snd.comp (hdaily_cd ℓ))
  have hbar : Continuous
      (fun p : (Fin L → Fin N → Fin dRsu → ℝ) × (Fin N → Fin dRsu → ℝ) ↦
        (lstm3.evalForwardPairs (fuseFeatures lstm2 (fun ℓ ↦ dailyFeature lstm1 (p.1 ℓ)))
          p.2 (Fin.last N)).1) :=
    continuous_fst.comp ((continuous_apply (Fin.last N)).comp
      (contDiff_evalForwardPairs_joint lstm3 hfuse contDiff_snd).continuous)
  have hfun : (fun p : (Fin L → Fin N → Fin dRsu → ℝ) × (Fin N → Fin dRsu → ℝ) ↦
        predictResidenceTimeEmb lstm1 lstm2 lstm3 outLayer p.1 p.2) =
      fun p ↦ NeuralNetwork.multidimAct NeuralNetwork.relu (outLayer.eval
        (lstm3.evalForwardPairs (fuseFeatures lstm2 (fun ℓ ↦ dailyFeature lstm1 (p.1 ℓ)))
          p.2 (Fin.last N)).1) :=
    funext fun p ↦ predictResidenceTimeEmb_def lstm1 lstm2 lstm3 outLayer p.1 p.2
  rw [hfun]
  exact (NeuralNetwork.continuous_multidimAct NeuralNetwork.continuous_relu).comp
    (outLayer.continuous_eval.comp hbar)

/-- For fixed discrete trajectories `zHist, zIntra` and network weights, predicted residence time
is continuous in the RSU embedding matrix `rsuEmbed`. -/
theorem continuous_predictResidenceTime {R dRsu dDaily dHid L N : ℕ}
    (lstm1 : NeuralNetwork.LstmCell dRsu dDaily)
    (lstm2 : NeuralNetwork.LstmCell (dDaily + dDaily) dHid)
    (lstm3 : NeuralNetwork.LstmCell dRsu dHid) (outLayer : NeuralNetwork.AffineLayer dHid R)
    (zHist : Fin L → Fin N → Fin (R + 1)) (zIntra : Fin N → Fin (R + 1)) :
    Continuous (fun rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ ↦
      predictResidenceTime rsuEmbed lstm1 lstm2 lstm3 outLayer zHist zIntra) := by
  have h1 : Continuous (fun rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ ↦
      fun ℓ : Fin L ↦ rsuEmbedSequence rsuEmbed (zHist ℓ)) :=
    continuous_pi fun ℓ ↦ continuous_rsuEmbedSequence (zHist ℓ)
  have h2 : Continuous (fun rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ ↦
      rsuEmbedSequence rsuEmbed zIntra) :=
    continuous_rsuEmbedSequence zIntra
  have hcomp : Continuous
      ((fun p : (Fin L → Fin N → Fin dRsu → ℝ) × (Fin N → Fin dRsu → ℝ) ↦
          predictResidenceTimeEmb lstm1 lstm2 lstm3 outLayer p.1 p.2) ∘
        fun rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ ↦
          (fun ℓ ↦ rsuEmbedSequence rsuEmbed (zHist ℓ),
            rsuEmbedSequence rsuEmbed zIntra)) :=
    (continuous_predictResidenceTimeEmb (L := L) (N := N) lstm1 lstm2 lstm3 outLayer).comp
      (h1.prodMk h2)
  have heq : (fun rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ ↦
        predictResidenceTime rsuEmbed lstm1 lstm2 lstm3 outLayer zHist zIntra) =
      (fun p : (Fin L → Fin N → Fin dRsu → ℝ) × (Fin N → Fin dRsu → ℝ) ↦
          predictResidenceTimeEmb lstm1 lstm2 lstm3 outLayer p.1 p.2) ∘
        fun rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ ↦
          (fun ℓ ↦ rsuEmbedSequence rsuEmbed (zHist ℓ), rsuEmbedSequence rsuEmbed zIntra) := by
    ext rsuEmbed r; dsimp only [Function.comp_def]
    exact congrFun (predictResidenceTime_def rsuEmbed lstm1 lstm2 lstm3 outLayer zHist zIntra) r
  rw [heq]; exact hcomp

/-- Mean squared error training objective `∑ v, (1/2) ‖o^v - ô^v‖²` across vehicles and RSUs.
-/
def trajectoryMseLoss {V R : ℕ} (target pred : Fin V → Fin R → ℝ) : ℝ :=
  ∑ v : Fin V, (1 / 2 : ℝ) * ∑ r : Fin R, (target v r - pred v r) ^ 2

theorem trajectoryMseLoss_def {V R : ℕ} (target pred : Fin V → Fin R → ℝ) :
    trajectoryMseLoss target pred =
      ∑ v : Fin V, (1 / 2 : ℝ) * ∑ r : Fin R, (target v r - pred v r) ^ 2 := by
  unfold trajectoryMseLoss; rfl

/-- `trajectoryMseLoss` is always nonnegative. -/
theorem trajectoryMseLoss_nonneg {V R : ℕ} (target pred : Fin V → Fin R → ℝ) :
    0 ≤ trajectoryMseLoss target pred := by
  rw [trajectoryMseLoss_def]
  exact Finset.sum_nonneg fun v _ ↦
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)

/-- `trajectoryMseLoss target pred = 0` holds if and only if `pred = target`. -/
theorem trajectoryMseLoss_eq_zero_iff {V R : ℕ} (target pred : Fin V → Fin R → ℝ) :
    trajectoryMseLoss target pred = 0 ↔ pred = target := by
  rw [trajectoryMseLoss_def, Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦ sq_nonneg _))]
  refine ⟨fun h ↦ ?_, by rintro rfl v _; simp⟩
  ext v r
  rcases mul_eq_zero.mp (h v (Finset.mem_univ v)) with hhalf | hsum
  · norm_num at hhalf
  · rw [Finset.sum_eq_zero_iff_of_nonneg (fun r' _ ↦ sq_nonneg _)] at hsum
    have hr := hsum r (Finset.mem_univ r)
    rw [sq_eq_zero_iff, sub_eq_zero] at hr; exact hr.symm

end TrajectoryPrediction

end

end

end Papers.arxiv_2305_07584
