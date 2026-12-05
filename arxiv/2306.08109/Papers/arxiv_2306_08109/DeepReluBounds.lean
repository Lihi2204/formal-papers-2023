module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Anastasios Kyrillidis,
   "Provable Accelerated Convergence of Nesterov's Momentum for Deep ReLU Neural Networks",
   arXiv:2306.08109 (v1), https://arxiv.org/abs/2306.08109. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08109.DeepReluAssumptions
public import Papers.arxiv_2306_08109.DeepReluRotation
public import Papers.arxiv_2306_08109.NesterovConvergence

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Initialization Law, Deterministic Nesterov Convergence, and Appendix E.2 Bounds

Joint Gaussian initialization measure, subspace and full-space unconstrained Nesterov convergence
theorems, Appendix E.2 parameter envelopes and width threshold `dnnWidthConst`, and deterministic
verification lemmas for requirements `R₁`–`R₄` of `arXiv:2306.08109v1` under standard Lean axioms.

## Main declarations

* `dnnInitMeasure`, `dnnInitMeasure_def`, `isProbabilityMeasure_dnnInitMeasure`: joint Gaussian
  initialization measure with variance `d_{ℓ-1}^{-1}` on hidden weights and `d_{Λ-1}^{-3/2}` on
  the output layer.
* `dnnSubspaceNesterovHidden`, `dnnSubspaceNesterovOut`, `dnnLoss_dnnSubspaceNesterov`,
  `dnnSubspace_nesterov_convergence`: Nesterov trajectory on the initial feature subspace and
  deterministic accelerated convergence.
* `nesterovIterWithG2_eq_nesterovGenIter`, `dnnRot_nesterov_convergence`: deterministic accelerated
  convergence and parameter-ball invariance for unconstrained Nesterov's momentum
  (`dnnNesterovHidden`, `dnnNesterovOut`) on the full parameter space via orthogonal output
  rotation.
* `dnnTailU`, `dnnLam`, `dnnLamMin`, `dnnLamOut`, `dnnWidthConst`, `one_le_dnnWidthConst`,
  `goodEvent_R1`, `goodEvent_R2`, `goodEvent_R3`, `goodEvent_R4_lamOut_half`, `goodEvent_R4`:
  Appendix E.2 tail envelopes, width multiplier, and deterministic `R₁`–`R₄` verification bounds.
-/

public section

namespace Papers.arxiv_2306_08109

open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Joint Gaussian Initialization Measure and Subspace/Rotated Nesterov Trajectories -/

/-- Joint Gaussian initialization measure on deep ReLU network weights: independent hidden layers
with entrywise standard deviation `(√(dims l.castSucc))⁻¹` and linear output layer with entrywise
standard deviation `(dims (Fin.last L) : ℝ) ^ (-(3 / 4 : ℝ))` (variance `d_{Λ-1}^{-3/2}`). -/
noncomputable def dnnInitMeasure {L dOut : ℕ} (dims : Fin (L + 1) → ℕ) :
    Measure (((l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) ×
      Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ) :=
  (ProbabilityTheory.reluHiddenChainMeasure dims (fun l ↦ (Real.sqrt (dims l.castSucc))⁻¹)).prod
    (TauCeti.Probability.scaledGaussianMatrix (dims (Fin.last L)) dOut
      ((dims (Fin.last L) : ℝ) ^ (-(3 / 4 : ℝ))))

/-- Definitional expansion of `dnnInitMeasure`. -/
theorem dnnInitMeasure_def {L dOut : ℕ} (dims : Fin (L + 1) → ℕ) :
    dnnInitMeasure (dOut := dOut) dims =
      (ProbabilityTheory.reluHiddenChainMeasure dims
        (fun l ↦ (Real.sqrt (dims l.castSucc))⁻¹)).prod
        (TauCeti.Probability.scaledGaussianMatrix (dims (Fin.last L)) dOut
          ((dims (Fin.last L) : ℝ) ^ (-(3 / 4 : ℝ)))) := by rfl

/-- The joint Gaussian initialization measure `dnnInitMeasure` is a probability measure. -/
noncomputable instance isProbabilityMeasure_dnnInitMeasure {L dOut : ℕ} (dims : Fin (L + 1) → ℕ) :
    IsProbabilityMeasure (dnnInitMeasure (dOut := dOut) dims) := by
  rw [dnnInitMeasure_def]; infer_instance

section SubspaceNesterov

variable {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ} (hnp : n ≤ dims (Fin.last L))
  (X : Matrix (Fin n) (Fin (dims 0)) ℝ) (Y : Matrix (Fin n) (Fin dOut) ℝ)
  (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
  (WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ)

/-- Hidden-layer weight tuple at step `k` of Nesterov's momentum on `dnnSubspaceObj` initialized
at `(0, hiddenWeightsEquiv dims W₀)`. -/
noncomputable def dnnSubspaceNesterovHidden (η β : ℝ) (k : ℕ) :
    (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ :=
  (hiddenWeightsEquiv dims).symm
    (nesterovU (dnnSubspaceObj hnp X Y W₀ WOut₀) η β 0 (hiddenWeightsEquiv dims W₀) k)

/-- Definitional expansion of `dnnSubspaceNesterovHidden`. -/
theorem dnnSubspaceNesterovHidden_def (η β : ℝ) (k : ℕ) :
    dnnSubspaceNesterovHidden hnp X Y W₀ WOut₀ η β k =
      (hiddenWeightsEquiv dims).symm
        (nesterovU (dnnSubspaceObj hnp X Y W₀ WOut₀) η β 0 (hiddenWeightsEquiv dims W₀) k) := by
  rfl

@[simp, grind =]
theorem dnnSubspaceNesterovHidden_zero (η β : ℝ) :
    dnnSubspaceNesterovHidden hnp X Y W₀ WOut₀ η β 0 = W₀ := by
  rw [dnnSubspaceNesterovHidden_def, nesterovU_zero, LinearEquiv.symm_apply_apply]

/-- Output-layer matrix at step `k` of Nesterov's momentum on `dnnSubspaceObj` along the
initial feature row-space parameterization `WOut₀ + U₀ * ΔWOut(k)`. -/
noncomputable def dnnSubspaceNesterovOut (η β : ℝ) (k : ℕ) :
    Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ :=
  WOut₀ + initialFeatureBasis hnp X W₀ * (vecMatrixEquiv n dOut).symm
    (nesterovX (dnnSubspaceObj hnp X Y W₀ WOut₀) η β 0 (hiddenWeightsEquiv dims W₀) k)

/-- Definitional expansion of `dnnSubspaceNesterovOut`. -/
theorem dnnSubspaceNesterovOut_def (η β : ℝ) (k : ℕ) :
    dnnSubspaceNesterovOut hnp X Y W₀ WOut₀ η β k =
      WOut₀ + initialFeatureBasis hnp X W₀ * (vecMatrixEquiv n dOut).symm
        (nesterovX (dnnSubspaceObj hnp X Y W₀ WOut₀) η β 0 (hiddenWeightsEquiv dims W₀) k) := by
  rfl

@[simp, grind =]
theorem dnnSubspaceNesterovOut_zero (η β : ℝ) :
    dnnSubspaceNesterovOut hnp X Y W₀ WOut₀ η β 0 = WOut₀ := by
  rw [dnnSubspaceNesterovOut_def, nesterovX_zero, map_zero, Matrix.mul_zero, add_zero]

/-- Exact loss correspondence between the reconstructed subspace Nesterov weights and the
partitioned subspace objective `dnnSubspaceObj`. -/
theorem dnnLoss_dnnSubspaceNesterov (η β : ℝ) (k : ℕ) :
    dnnLoss X Y (dnnSubspaceNesterovHidden hnp X Y W₀ WOut₀ η β k)
        (dnnSubspaceNesterovOut hnp X Y W₀ WOut₀ η β k) =
      dnnSubspaceObj hnp X Y W₀ WOut₀
        (nesterovX (dnnSubspaceObj hnp X Y W₀ WOut₀) η β 0 (hiddenWeightsEquiv dims W₀) k,
         nesterovU (dnnSubspaceObj hnp X Y W₀ WOut₀) η β 0 (hiddenWeightsEquiv dims W₀) k) := by
  rw [dnnSubspaceNesterovHidden_def, dnnSubspaceNesterovOut_def, dnnSubspaceObj_eq_dnnLoss]

end SubspaceNesterov

/-- Deterministic accelerated convergence and parameter-ball invariance for Nesterov's momentum on
the initial feature subspace, assuming the four coupling and radius
conditions from the general convergence theorem. -/
theorem dnnSubspace_nesterov_convergence {L n dOut : ℕ} (hdOut : 1 ≤ dOut)
    {dims : Fin (L + 1) → ℕ} (hnp : n ≤ dims (Fin.last L))
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ) (Y : Matrix (Fin n) (Fin dOut) ℝ)
    (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ)
    {lam : Fin L → ℝ} {lamMin lamOut : ℝ}
    (hlamMin : 0 < lamMin) (hlamOut : 0 < lamOut) (hlam : ∀ l, lamMin ≤ lam l)
    (hW₀ : ∀ l, (W₀ l).spectralNorm ≤ lam l / 2) (hWOut₀ : WOut₀.spectralNorm ≤ lamOut / 2)
    (hα₀ : 0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)) :
    let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)
    let μ := α₀ ^ 2 / 2
    let L₁ := ‖X‖ ^ 2 * (∏ l, lam l) ^ 2
    let G₁ := Real.sqrt (L + 1 : ℕ) * ‖X‖ * ((∏ l, lam l) * lamOut) / lamMin
    let G₂ := (2 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖) *
      (Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin)
    let κ := conditionNumber L₁ μ
    let η := nesterovConstC / L₁; let β := nesterovBeta κ nesterovConstC
    let Rx := ENNReal.ofReal (lamOut / 2); let Ru := ENNReal.ofReal (
      lamMin / 2 * min 1 (α₀ / (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l)))
    let f := dnnSubspaceObj hnp X Y W₀ WOut₀; let u₀ := hiddenWeightsEquiv dims W₀
    G₁ ^ 4 ≤ nesterovConstC₁ * μ ^ 2 / (1 * (1 + 1) ^ 2) * ((1 - β) / (1 + β)) ^ 3 →
    G₁ ^ 2 * G₂ ^ 2 ≤
      nesterovConstC₂ * μ ^ 3 / (1 * (1 + 1) * Real.sqrt κ) * ((1 - β) / (1 + β)) ^ 2 →
    ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ * Real.sqrt (η * (1 + 1) / (1 - β)) *
      Real.sqrt (dnnLoss X Y W₀ WOut₀)) ≤ Rx →
    ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ *
      Real.sqrt (η * G₁ ^ 2 * 1 * (1 + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3)) *
      Real.sqrt (dnnLoss X Y W₀ WOut₀)) ≤ Ru →
    ∀ k : ℕ,
      nesterovX f η β 0 u₀ k ∈ paramBall 0 Rx ∧ nesterovY f η β 0 u₀ k ∈ paramBall 0 Rx ∧
      nesterovU f η β 0 u₀ k ∈ paramBall u₀ Ru ∧ nesterovV f η β 0 u₀ k ∈ paramBall u₀ Ru ∧
      dnnLoss X Y (dnnSubspaceNesterovHidden hnp X Y W₀ WOut₀ η β k)
        (dnnSubspaceNesterovOut hnp X Y W₀ WOut₀ η β k) ≤
        2 * (1 - nesterovConstC / (4 * Real.sqrt κ)) ^ k * dnnLoss X Y W₀ WOut₀ := by
  intro α₀ μ L₁ G₁ G₂ κ η β Rx Ru f u₀ hG₁ hG₁₂ hRx hRu_req k
  obtain ⟨hn1, _, hX_pos⟩ := pos_and_le_width_of_singularValue_reluFeatureLayer_pos hα₀
  have hd₁ : 0 < n * dOut := Nat.mul_pos hn1 hdOut
  have hprod_pos : 0 < ∏ l, lam l := Finset.prod_pos fun l _ ↦ hlamMin.trans_le (hlam l)
  have hRu_pos : 0 < Ru := ENNReal.ofReal_pos.mpr <|
    mul_pos (by positivity) (lt_min zero_lt_one (div_pos hα₀ (by positivity)))
  obtain ⟨hStrong, hSmooth, hLoss, hLip, hGradLip, hUniv⟩ :=
    dnnSubspace_satisfies_assumptions hnp X Y W₀ WOut₀ hlamMin hlamOut hlam hW₀ hWOut₀ hα₀
      le_rfl le_rfl
  have hconv := nesterov_accelerated_convergence_explicit hd₁ hStrong hSmooth hLoss hLip hGradLip
    hUniv (Or.inl hRu_pos)
  have hinit : f (0, u₀) - 0 = dnnLoss X Y W₀ WOut₀ := by
    rw [sub_zero]; exact dnnSubspaceObj_zero_init hnp X Y W₀ WOut₀
  rw [hinit] at hconv
  obtain ⟨hx, hy, hu, hv, hloss⟩ := hconv hG₁ hG₁₂ hRx hRu_req k
  refine ⟨hx, hy, hu, hv, ?_⟩
  rw [dnnLoss_dnnSubspaceNesterov]
  simpa using hloss

private lemma rot_pair_mem_ball {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ}
    (hnp : n ≤ dims (Fin.last L)) (X : Matrix (Fin n) (Fin (dims 0)) ℝ)
    (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ)
    {lamOut : ℝ} {Ru : ℝ≥0∞} (hlamOut : 0 < lamOut) (hRu : Ru ≤ ENNReal.ofReal (lamOut / 2))
    {x : Euc (n * dOut)} {u : Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut)}
    (hx : x ∈ paramBall (vecMatrixEquiv n dOut ((initialFeatureBasis hnp X W₀)ᵀ * WOut₀))
      (ENNReal.ofReal (lamOut / 2)))
    (hu : u ∈ paramBall (hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (hiddenWeightsEquiv dims W₀,
      vecMatrixEquiv (dims (Fin.last L) - n) dOut
        ((initialFeatureOrthBasis hnp X W₀)ᵀ * WOut₀)))) Ru) :
    rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x, ((hiddenPerpEquiv dims n dOut).symm u).snd)) ∈
        paramBall (vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀) (ENNReal.ofReal lamOut) ∧
      ((hiddenPerpEquiv dims n dOut).symm u).fst ∈
        paramBall (hiddenWeightsEquiv dims W₀) Ru := by
  set x₀ := vecMatrixEquiv n dOut ((initialFeatureBasis hnp X W₀)ᵀ * WOut₀)
  set xPerp₀ := vecMatrixEquiv (dims (Fin.last L) - n) dOut
    ((initialFeatureOrthBasis hnp X W₀)ᵀ * WOut₀)
  set uH₀ := hiddenWeightsEquiv dims W₀
  set u₀ := hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (uH₀, xPerp₀))
  set xPerp := ((hiddenPerpEquiv dims n dOut).symm u).snd
  set uH := ((hiddenPerpEquiv dims n dOut).symm u).fst
  have hu₀_symm : (hiddenPerpEquiv dims n dOut).symm u₀ = WithLp.toLp 2 (uH₀, xPerp₀) :=
    LinearIsometryEquiv.symm_apply_apply _ _
  have hnorm_sq : ‖uH - uH₀‖ ^ 2 + ‖xPerp - xPerp₀‖ ^ 2 = ‖u - u₀‖ ^ 2 := by
    rw [← (hiddenPerpEquiv dims n dOut).symm.norm_map (u - u₀), map_sub, hu₀_symm,
      WithLp.prod_norm_sq_eq_of_L2]; rfl
  have huH_le : ‖uH - uH₀‖ ≤ ‖u - u₀‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖xPerp - xPerp₀‖])
  have hxP_le : ‖xPerp - xPerp₀‖ ≤ ‖u - u₀‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖uH - uH₀‖])
  have hu_le : ‖u - u₀‖ ≤ lamOut / 2 :=
    (mem_paramBall_ofReal_iff (by positivity)).mp (paramBall_mono hRu hu)
  have hx_le : ‖x - x₀‖ ≤ lamOut / 2 := (mem_paramBall_ofReal_iff (by positivity)).mp hx
  have hw₀_eq : vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀ =
      rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x₀, xPerp₀)) := by
    conv_lhs => rw [← (rotOutEquiv hnp X W₀ dOut).apply_symm_apply
      (vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀), rotOutEquiv_symm_apply]
    simp only [x₀, xPerp₀, LinearIsometryEquiv.symm_apply_apply]
  have hw_norm : ‖rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x, xPerp)) -
      vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀‖ ≤ lamOut :=
    (sq_le_sq₀ (norm_nonneg _) hlamOut.le).mp <| by
      rw [hw₀_eq, ← map_sub, (rotOutEquiv hnp X W₀ dOut).norm_map,
        show WithLp.toLp 2 (x, xPerp) - WithLp.toLp 2 (x₀, xPerp₀) =
          WithLp.toLp 2 (x - x₀, xPerp - xPerp₀) from rfl, WithLp.prod_norm_sq_eq_of_L2]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hx_le 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hxP_le.trans hu_le) 2
      change ‖x - x₀‖ ^ 2 + ‖xPerp - xPerp₀‖ ^ 2 ≤ lamOut ^ 2; nlinarith [sq_nonneg lamOut]
  exact ⟨(mem_paramBall_ofReal_iff hlamOut.le).mpr hw_norm,
    (ENNReal.ofReal_le_ofReal huH_le).trans hu⟩

/-- Definitional identification between `nesterovIterWithG2` (`DeepReluRotation`) and
`nesterovGenIter` (`NesterovBounds`) at every step `k`. -/
theorem nesterovIterWithG2_eq_nesterovGenIter {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ)
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) (η β : ℝ) (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    nesterovIterWithG2 f g₂ η β x₀ u₀ k = nesterovGenIter f g₂ η β x₀ u₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nesterovIterWithG2_succ, ih]; rfl

/-- Deterministic accelerated convergence and full-space parameter-ball invariance for
**unconstrained** Nesterov's momentum (`dnnNesterovHidden` / `dnnNesterovOut`, equivalently
`nesterovIter (dnnObj X Y)`), derived from `dnnRot_satisfies_assumptions`, `dnnRotG2_norm_sq_le`,
`nesterovGen_accelerated_convergence_explicit`, `dnnRot_nesterovIter_eq`, and
`dnnLoss_dnnNesterov`. -/
theorem dnnRot_nesterov_convergence {L n dOut : ℕ} (hdOut : 1 ≤ dOut)
    {dims : Fin (L + 1) → ℕ} (hnp : n ≤ dims (Fin.last L))
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ) (Y : Matrix (Fin n) (Fin dOut) ℝ)
    (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ)
    {lam : Fin L → ℝ} {lamMin lamOut : ℝ}
    (hlamMin : 0 < lamMin) (hlamOut : 0 < lamOut) (hlam : ∀ l, lamMin ≤ lam l)
    (hW₀ : ∀ l, (W₀ l).spectralNorm ≤ lam l / 2) (hWOut₀ : WOut₀.spectralNorm ≤ lamOut / 2)
    (hα₀ : 0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)) :
    let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)
    let μ := α₀ ^ 2 / 2
    let L₁ := ‖X‖ ^ 2 * (∏ l, lam l) ^ 2
    let B_F := Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin
    let G₁ := 3 * B_F * lamOut
    let G₂ := 2 * (4 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖) * B_F
    let κ := conditionNumber L₁ μ
    let η := nesterovConstC / L₁; let β := nesterovBeta κ nesterovConstC
    let Rx := ENNReal.ofReal (lamOut / 2)
    let Ru := ENNReal.ofReal (min (lamOut / 2) (lamMin / 2 * min 1
      (α₀ / (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l))))
    let f := dnnRotObj hnp X Y W₀; let g₂ := dnnRotG2 hnp X Y W₀
    let x₀ := vecMatrixEquiv n dOut ((initialFeatureBasis hnp X W₀)ᵀ * WOut₀)
    let u₀ := hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (hiddenWeightsEquiv dims W₀,
      vecMatrixEquiv (dims (Fin.last L) - n) dOut
        ((initialFeatureOrthBasis hnp X W₀)ᵀ * WOut₀)))
    let w₀ := vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀
    let uH₀ := hiddenWeightsEquiv dims W₀
    G₁ ^ 4 ≤ nesterovConstC₁ * μ ^ 2 / (1 * (1 + 1) ^ 2) * ((1 - β) / (1 + β)) ^ 3 →
    G₁ ^ 2 * G₂ ^ 2 ≤
      nesterovConstC₂ * μ ^ 3 / (1 * (1 + 1) * Real.sqrt κ) * ((1 - β) / (1 + β)) ^ 2 →
    ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ * Real.sqrt (η * (1 + 1) / (1 - β)) *
      Real.sqrt (dnnLoss X Y W₀ WOut₀)) ≤ Rx →
    ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ *
      Real.sqrt (η * G₁ ^ 2 * 1 * (1 + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3)) *
      Real.sqrt (dnnLoss X Y W₀ WOut₀)) ≤ Ru →
    ∀ k : ℕ,
      nesterovGenX f g₂ η β x₀ u₀ k ∈ paramBall x₀ Rx ∧
      nesterovGenY f g₂ η β x₀ u₀ k ∈ paramBall x₀ Rx ∧
      nesterovGenU f g₂ η β x₀ u₀ k ∈ paramBall u₀ Ru ∧
      nesterovGenV f g₂ η β x₀ u₀ k ∈ paramBall u₀ Ru ∧
      nesterovX (dnnObj X Y) η β w₀ uH₀ k ∈ paramBall w₀ (ENNReal.ofReal lamOut) ∧
      nesterovY (dnnObj X Y) η β w₀ uH₀ k ∈ paramBall w₀ (ENNReal.ofReal lamOut) ∧
      nesterovU (dnnObj X Y) η β w₀ uH₀ k ∈ paramBall uH₀ Ru ∧
      nesterovV (dnnObj X Y) η β w₀ uH₀ k ∈ paramBall uH₀ Ru ∧
      vecMatrixEquiv (dims (Fin.last L)) dOut (dnnNesterovOut X Y W₀ WOut₀ η β k) ∈
        paramBall w₀ (ENNReal.ofReal lamOut) ∧
      hiddenWeightsEquiv dims (dnnNesterovHidden X Y W₀ WOut₀ η β k) ∈ paramBall uH₀ Ru ∧
      dnnLoss X Y (dnnNesterovHidden X Y W₀ WOut₀ η β k)
        (dnnNesterovOut X Y W₀ WOut₀ η β k) ≤
        2 * (1 - nesterovConstC / (4 * Real.sqrt κ)) ^ k * dnnLoss X Y W₀ WOut₀ := by
  intro α₀ μ L₁ B_F G₁ G₂ κ η β Rx Ru f g₂ x₀ u₀ w₀ uH₀ hG₁ hG₁₂ hRx hRu_req k
  obtain ⟨hn1, _, _⟩ := pos_and_le_width_of_singularValue_reluFeatureLayer_pos hα₀
  have hd₁ : 0 < n * dOut := Nat.mul_pos hn1 hdOut
  obtain ⟨hStrong, hSmooth, hLoss, hLip, hGradLip, hUniv⟩ :=
    dnnRot_satisfies_assumptions hnp X Y W₀ WOut₀ hlamMin hlamOut hlam hW₀ hWOut₀ hα₀ le_rfl le_rfl
  have hg₂ : ∀ x ∈ paramBall x₀ Rx, ∀ u ∈ paramBall u₀ Ru,
      ‖g₂ x u‖ ^ 2 ≤ 2 * G₁ ^ 2 * 1 * (f (x, u) - 0) := fun x hx u hu ↦ by
    have hbd := dnnRotG2_norm_sq_le hnp X Y W₀ WOut₀ hlamMin hlamOut hlam hW₀ hWOut₀ hα₀ le_rfl
      le_rfl hx hu
    rwa [show 3 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ((∏ l, lam l) * lamOut) / lamMin = G₁ by
      dsimp only [G₁, B_F]; ring] at hbd
  have hconv := nesterovGen_accelerated_convergence_explicit hd₁ g₂ hStrong hSmooth hLoss hLip
    hGradLip hUniv hg₂
  have hinit : f (x₀, u₀) - 0 = dnnLoss X Y W₀ WOut₀ := by
    rw [sub_zero]
    simpa only [nesterovIterWithG2_zero, dnnNesterovHidden_zero, dnnNesterovOut_zero] using
      (dnnLoss_dnnNesterov X Y W₀ WOut₀ η β hnp 0).symm
  rw [hinit] at hconv
  obtain ⟨hx, hy, hu, hv, hloss⟩ := hconv hG₁ hG₁₂ hRx hRu_req k
  have heq := dnnRot_nesterovIter_eq X Y W₀ WOut₀ η β hnp k; dsimp only at heq
  rw [nesterovIterWithG2_eq_nesterovGenIter] at heq
  have hRu_le : Ru ≤ ENNReal.ofReal (lamOut / 2) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  obtain ⟨hw_mem, huH_mem⟩ := rot_pair_mem_ball hnp X W₀ WOut₀ hlamOut hRu_le hx hu
  obtain ⟨hz_mem, hvH_mem⟩ := rot_pair_mem_ball hnp X W₀ WOut₀ hlamOut hRu_le hy hv
  have hx_mem : nesterovX (dnnObj X Y) η β w₀ uH₀ k ∈ paramBall w₀ (ENNReal.ofReal lamOut) := by
    rw [nesterovX_def, heq.1]; exact hw_mem
  have hu_mem : nesterovU (dnnObj X Y) η β w₀ uH₀ k ∈ paramBall uH₀ Ru := by
    rw [nesterovU_def, heq.2.1]; exact huH_mem
  have hy_mem : nesterovY (dnnObj X Y) η β w₀ uH₀ k ∈ paramBall w₀ (ENNReal.ofReal lamOut) := by
    rw [nesterovY_def, heq.2.2.1]; exact hz_mem
  have hv_mem : nesterovV (dnnObj X Y) η β w₀ uH₀ k ∈ paramBall uH₀ Ru := by
    rw [nesterovV_def, heq.2.2.2]; exact hvH_mem
  refine ⟨hx, hy, hu, hv, hx_mem, hy_mem, hu_mem, hv_mem, ?_, ?_, ?_⟩
  · rwa [dnnNesterovOut_def, LinearIsometryEquiv.apply_symm_apply]
  · rwa [dnnNesterovHidden_def, LinearEquiv.apply_symm_apply]
  · rw [dnnLoss_dnnNesterov, nesterovIterWithG2_eq_nesterovGenIter]
    simpa only [sub_zero, nesterovGenX_def, nesterovGenU_def] using hloss

/-! ### 2. Appendix E.2 Width Threshold, Tail Parameters, and Deterministic R₁–R₄ Verification -/

/-- Logarithmic Gaussian spectral tail parameter `√(2 * log (4 * (L + 1) / δ))`. -/
noncomputable def dnnTailU (L : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (4 * (L + 1 : ℝ) / δ))

/-- Definitional expansion of `dnnTailU`. -/
theorem dnnTailU_def (L : ℕ) (δ : ℝ) :
    dnnTailU L δ = Real.sqrt (2 * Real.log (4 * (L + 1 : ℝ) / δ)) := by rfl

/-- Layerwise spectral-norm envelope `λ_ℓ` for the Gaussian initialization union bound. -/
noncomputable def dnnLam {L : ℕ} (dims : Fin (L + 1) → ℕ) (m : ℕ) (cM δ : ℝ) : Fin L → ℝ :=
  let u := dnnTailU L δ
  if L ≤ 1 then fun (_ : Fin L) ↦ 2 * (2 + u) * Real.sqrt ((dims (Fin.last L) : ℝ) / dims 0)
  else fun l ↦
    if (l : ℕ) = 0 then 2 * (2 + u) * Real.sqrt (cM * (m : ℝ) / dims 0)
    else if (l : ℕ) + 1 = L then 2 * (2 + u) * Real.sqrt ((dims (Fin.last L) : ℝ) / m)
    else 2 * (2 + u) * Real.sqrt cM

/-- Definitional expansion of `dnnLam`. -/
theorem dnnLam_def {L : ℕ} (dims : Fin (L + 1) → ℕ) (m : ℕ) (cM δ : ℝ) :
    dnnLam dims m cM δ =
      let u := dnnTailU L δ
      if L ≤ 1 then fun (_ : Fin L) ↦ 2 * (2 + u) * Real.sqrt ((dims (Fin.last L) : ℝ) / dims 0)
      else fun l ↦
        if (l : ℕ) = 0 then 2 * (2 + u) * Real.sqrt (cM * (m : ℝ) / dims 0)
        else if (l : ℕ) + 1 = L then 2 * (2 + u) * Real.sqrt ((dims (Fin.last L) : ℝ) / m)
        else 2 * (2 + u) * Real.sqrt cM := by rfl

/-- Uniform lower bound `lamMin` for `dnnLam dims m cM δ`. -/
noncomputable def dnnLamMin (L : ℕ) (cM δ : ℝ) : ℝ :=
  let u := dnnTailU L δ
  if L ≤ 1 then 2 * (2 + u) else 2 * (2 + u) * Real.sqrt cM

/-- Definitional expansion of `dnnLamMin`. -/
theorem dnnLamMin_def (L : ℕ) (cM δ : ℝ) :
    dnnLamMin L cM δ =
      let u := dnnTailU L δ
      if L ≤ 1 then 2 * (2 + u) else 2 * (2 + u) * Real.sqrt cM := by rfl

/-- Output-layer spectral-norm envelope `λ_Λ = 2 * (2 + u) * d_{Λ-1}^{-1/4}`. -/
noncomputable def dnnLamOut {L : ℕ} (dims : Fin (L + 1) → ℕ) (δ : ℝ) : ℝ :=
  2 * (2 + dnnTailU L δ) * ((dims (Fin.last L) : ℝ) ^ (-(1 / 4 : ℝ)))

/-- Definitional expansion of `dnnLamOut`. -/
theorem dnnLamOut_def {L : ℕ} (dims : Fin (L + 1) → ℕ) (δ : ℝ) :
    dnnLamOut dims δ =
      2 * (2 + dnnTailU L δ) * ((dims (Fin.last L) : ℝ) ^ (-(1 / 4 : ℝ))) := by rfl

/-- Explicit Appendix E.2 width multiplier `C_w(L, cMax, cY, cM, δ) ≥ 1` ensuring all four
coupling and radius requirements (`R₁`–`R₄`) hold for the rotated full-space Nesterov trajectory
whenever `C_w * (max cAlpha⁻¹ 1) ^ 9 * n ^ (9 / 2) * m ^ 2 ≤ dims (Fin.last L)`. -/
noncomputable def dnnWidthConst (L : ℕ) (cMax cY cM δ : ℝ) : ℝ :=
  let u := dnnTailU L δ; let K := 2 * (2 + u) * Real.sqrt cM
  let cK := 2 * cMax ^ 2 * K ^ (2 * L); let cLoss := 4 / δ * cMax ^ 2 + cY ^ 2
  let b1 := 3 * Real.sqrt (L + 1 : ℕ) * cMax * K ^ L
  let b2 := 2 * (8 * cMax * K ^ L * (2 + u) + cY) * (Real.sqrt (L + 1 : ℕ) * cMax * K ^ L)
  let c := nesterovConstC
  let cw1 := 16 * 500 ^ 3 * cK * Real.sqrt cK * b1 ^ 4 / nesterovConstC₁
  let cw2 := 16 * 500 ^ 2 * cK * Real.sqrt cK * b1 ^ 2 * b2 ^ 2 / nesterovConstC₂
  let m3 := (36 / c) ^ 2 * 1000 * c * Real.sqrt cK * cLoss
  let m4 := (36 / c) ^ 2 * c * 128 * 250 ^ 3 * cK * Real.sqrt cK * b1 ^ 2 * cLoss
  max 1 (max cw1 (max cw2 (max ((m3 / 4) ^ 2) (max (m4 / 4) (m4 * b1 ^ 2)))))

/-- Definitional expansion of `dnnWidthConst`. -/
theorem dnnWidthConst_def (L : ℕ) (cMax cY cM δ : ℝ) :
    dnnWidthConst L cMax cY cM δ =
      let u := dnnTailU L δ; let K := 2 * (2 + u) * Real.sqrt cM
      let cK := 2 * cMax ^ 2 * K ^ (2 * L); let cLoss := 4 / δ * cMax ^ 2 + cY ^ 2
      let b1 := 3 * Real.sqrt (L + 1 : ℕ) * cMax * K ^ L
      let b2 := 2 * (8 * cMax * K ^ L * (2 + u) + cY) * (Real.sqrt (L + 1 : ℕ) * cMax * K ^ L)
      let c := nesterovConstC
      let cw1 := 16 * 500 ^ 3 * cK * Real.sqrt cK * b1 ^ 4 / nesterovConstC₁
      let cw2 := 16 * 500 ^ 2 * cK * Real.sqrt cK * b1 ^ 2 * b2 ^ 2 / nesterovConstC₂
      let m3 := (36 / c) ^ 2 * 1000 * c * Real.sqrt cK * cLoss
      let m4 := (36 / c) ^ 2 * c * 128 * 250 ^ 3 * cK * Real.sqrt cK * b1 ^ 2 * cLoss
      max 1 (max cw1 (max cw2 (max ((m3 / 4) ^ 2) (max (m4 / 4) (m4 * b1 ^ 2))))) := by rfl

/-- `dnnWidthConst` is at least `1`. -/
theorem one_le_dnnWidthConst (L : ℕ) (cMax cY cM δ : ℝ) :
    1 ≤ dnnWidthConst L cMax cY cM δ := by
  rw [dnnWidthConst_def]; exact le_max_left _ _

/-- Entrywise sum-of-squares formula for the squared Frobenius norm of a real matrix. -/
theorem frobenius_norm_sq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  norm_num [Real.norm_eq_abs, sq_abs]

private lemma one_lt_four_L_div {L : ℕ} {δ : ℝ} (hL : 1 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 < 4 * (L + 1 : ℝ) / δ :=
  (one_lt_div hδ0).mpr (by have hL' : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr hL; linarith)

/-- Strict positivity of `dnnTailU L δ` when `1 ≤ L` and `δ ∈ (0, 1)`. -/
theorem dnnTailU_pos {L : ℕ} {δ : ℝ} (hL : 1 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < dnnTailU L δ := by
  rw [dnnTailU_def, Real.sqrt_pos]
  exact mul_pos two_pos (Real.log_pos (one_lt_four_L_div hL hδ0 hδ1))

/-- Gaussian tail value `exp(-(dnnTailU L δ)^2 / 2) = δ / (4 * (L + 1))`. -/
theorem exp_neg_half_dnnTailU_sq {L : ℕ} {δ : ℝ} (hL : 1 ≤ L) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : Real.exp (-(dnnTailU L δ) ^ 2 / 2) = δ / (4 * (L + 1 : ℝ)) := by
  have h1 := one_lt_four_L_div hL hδ0 hδ1
  rw [dnnTailU_def, Real.sq_sqrt (mul_pos two_pos (Real.log_pos h1)).le,
    show -(2 * Real.log (4 * (L + 1 : ℝ) / δ)) / 2 = -Real.log (4 * (L + 1 : ℝ) / δ) by ring,
    Real.exp_neg, Real.exp_log (zero_lt_one.trans h1), inv_div]

private lemma one_le_dims_castSucc {L dOut m : ℕ} {dims : Fin (L + 1) → ℕ} {cM : ℝ}
    (hd0 : 1 ≤ dims 0) (hm : max (dims 0) dOut ≤ m)
    (hMid : ∀ l : Fin L, l.succ ≠ Fin.last L → m ≤ dims l.succ ∧ (dims l.succ : ℝ) ≤ cM * m)
    (l : Fin L) : 1 ≤ dims l.castSucc := by
  rcases Nat.eq_zero_or_pos (l : ℕ) with hl0 | hlpos
  · have hcs : l.castSucc = 0 := Fin.ext hl0
    simpa [hcs] using hd0
  · let l' : Fin L := ⟨(l : ℕ) - 1, by omega⟩
    have hl' : l'.succ = l.castSucc := Fin.ext (by simp [l']; omega)
    have hne : l'.succ ≠ Fin.last L := fun h ↦ by
      have := congrArg Fin.val h; simp [l', Fin.last] at this; omega
    have := (hMid l' hne).1; have : dims 0 ≤ m := (le_max_left _ _).trans hm; rw [← hl']; omega

/-- Lower bounds `2 * (2 + dnnTailU L δ) ≤ dnnLamMin L cM δ` and `4 ≤ dnnLamMin L cM δ`. -/
theorem dnnLamMin_bounds {L : ℕ} {cM δ : ℝ} (hL : 1 ≤ L) (hcM : 1 ≤ cM) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : 2 * (2 + dnnTailU L δ) ≤ dnnLamMin L cM δ ∧ 4 ≤ dnnLamMin L cM δ := by
  have hu := (dnnTailU_pos hL hδ0 hδ1).le; have hrt := Real.one_le_sqrt.mpr hcM
  rw [dnnLamMin_def]; split_ifs
  · exact ⟨le_rfl, by linarith⟩
  · exact ⟨le_mul_of_one_le_right (by positivity) hrt, by nlinarith only [hu, hrt]⟩

/-- Layerwise domination `dnnLamMin L cM δ ≤ dnnLam dims m cM δ l`. -/
theorem dnnLamMin_le_dnnLam {L dOut m : ℕ} {dims : Fin (L + 1) → ℕ} {cM δ : ℝ}
    (hL : 1 ≤ L) (hd0 : 1 ≤ dims 0) (hm : max (dims 0) dOut ≤ m) (hcM : 1 ≤ cM)
    (hLast : cM * m ≤ dims (Fin.last L)) (hδ0 : 0 < δ) (hδ1 : δ < 1) (l : Fin L) :
    dnnLamMin L cM δ ≤ dnnLam dims m cM δ l := by
  have hu := (dnnTailU_pos hL hδ0 hδ1).le; have h2u : 0 ≤ 2 * (2 + dnnTailU L δ) := by positivity
  have hd0_pos : (0 : ℝ) < dims 0 := Nat.cast_pos.mpr hd0
  have hd0m : (dims 0 : ℝ) ≤ m := by exact_mod_cast (le_max_left (dims 0) dOut).trans hm
  have hm_pos : (0 : ℝ) < m := hd0_pos.trans_le hd0m
  rw [dnnLamMin_def, dnnLam_def]; dsimp only
  by_cases hL1 : L ≤ 1
  · simp only [hL1, ↓reduceIte]
    exact le_mul_of_one_le_right h2u (Real.one_le_sqrt.mpr ((one_le_div hd0_pos).mpr
      (hd0m.trans ((le_mul_of_one_le_left hm_pos.le hcM).trans hLast))))
  · simp only [hL1, ↓reduceIte]
    by_cases hl0 : (l : ℕ) = 0
    · simp only [hl0, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((le_div_iff₀ hd0_pos).mpr
        (mul_le_mul_of_nonneg_left hd0m (by positivity)))) h2u
    · by_cases hlLast : (l : ℕ) + 1 = L
      · simp only [hl0, hlLast, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((le_div_iff₀ hm_pos).mpr hLast)) h2u
      · simp only [hl0, hlLast, ↓reduceIte, le_rfl]

/-- Telescoping upper bound on `∏ l, dnnLam dims m cM δ l`. -/
theorem prod_dnnLam_le {L dOut m : ℕ} {dims : Fin (L + 1) → ℕ} {cM δ : ℝ}
    (hL : 1 ≤ L) (hd0 : 1 ≤ dims 0) (hm : max (dims 0) dOut ≤ m) (hcM : 1 ≤ cM)
    (hLast : cM * m ≤ dims (Fin.last L)) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∏ l : Fin L, dnnLam dims m cM δ l ≤ (2 * (2 + dnnTailU L δ) * Real.sqrt cM) ^ L *
      Real.sqrt ((dims (Fin.last L) : ℝ) / dims 0) := by
  have hu := (dnnTailU_pos hL hδ0 hδ1).le; have hcM_rt := Real.one_le_sqrt.mpr hcM
  have hd0_pos : (0 : ℝ) < dims 0 := Nat.cast_pos.mpr hd0
  have hd0m : (dims 0 : ℝ) ≤ m := by exact_mod_cast (le_max_left (dims 0) dOut).trans hm
  have hm_pos : (0 : ℝ) < m := hd0_pos.trans_le hd0m
  set K := 2 * (2 + dnnTailU L δ) * Real.sqrt cM; have hK_nn : 0 ≤ K := by positivity
  by_cases hL1 : L ≤ 1
  · rcases (by omega : L = 1) with rfl
    rw [Fin.prod_univ_one, dnnLam_def]; simp only [le_refl, ↓reduceIte, pow_one]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hcM_rt)
      (Real.sqrt_nonneg _)
  · let l0 : Fin L := ⟨0, by omega⟩; let lLast : Fin L := ⟨L - 1, by omega⟩
    have hne : lLast ≠ l0 := fun h ↦ by
      have := congrArg Fin.val h; simp [l0, lLast] at this; omega
    have hlLast_mem : lLast ∈ Finset.univ.erase l0 := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ (dnnLam dims m cM δ) (Finset.mem_univ l0),
      ← Finset.mul_prod_erase (Finset.univ.erase l0) (dnnLam dims m cM δ) hlLast_mem]
    have hmid : ∀ l ∈ (Finset.univ.erase l0).erase lLast, dnnLam dims m cM δ l = K := fun l hl ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hl
      have h0 : (l : ℕ) ≠ 0 := fun h ↦ hl.2.1 (Fin.ext h)
      have h1 : (l : ℕ) + 1 ≠ L := fun h ↦ hl.1 (Fin.ext (by simp [lLast]; omega))
      rw [dnnLam_def]; simp [hL1, h0, h1, K]
    rw [Finset.prod_congr rfl hmid, Finset.prod_const, Finset.card_erase_of_mem hlLast_mem,
      Finset.card_erase_of_mem (Finset.mem_univ l0), Finset.card_fin]
    have hl0 : dnnLam dims m cM δ l0 = K * Real.sqrt ((m : ℝ) / dims 0) := by
      rw [dnnLam_def]; simp only [hL1, ↓reduceIte, l0, K]
      rw [show cM * (m : ℝ) / dims 0 = cM * ((m : ℝ) / dims 0) by ring,
        Real.sqrt_mul (by positivity)]; ring
    have hlLast : dnnLam dims m cM δ lLast ≤ K * Real.sqrt ((dims (Fin.last L) : ℝ) / m) := by
      rw [dnnLam_def]; simp only [hL1, ↓reduceIte, show (lLast : ℕ) ≠ 0 by simp [lLast]; omega,
        show (lLast : ℕ) + 1 = L by simp [lLast]; omega, K]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hcM_rt)
        (Real.sqrt_nonneg _)
    have hrt : Real.sqrt ((m : ℝ) / dims 0) * Real.sqrt ((dims (Fin.last L) : ℝ) / m) =
        Real.sqrt ((dims (Fin.last L) : ℝ) / dims 0) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hm_pos.ne', hd0_pos.ne']
    have hpow : K * (K * K ^ (L - 1 - 1)) = K ^ L :=
      (by ring : K * (K * K ^ (L - 1 - 1)) = K ^ 2 * K ^ (L - 1 - 1)).trans <|
        (pow_add K _ _).symm.trans (by rw [show 2 + (L - 1 - 1) = L by omega])
    calc dnnLam dims m cM δ l0 * (dnnLam dims m cM δ lLast * K ^ (L - 1 - 1))
        ≤ (K * Real.sqrt ((m : ℝ) / dims 0)) *
            (K * Real.sqrt ((dims (Fin.last L) : ℝ) / m) * K ^ (L - 1 - 1)) := by
          rw [hl0]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlLast (pow_nonneg hK_nn _)) (by positivity)
      _ = K ^ L * Real.sqrt ((dims (Fin.last L) : ℝ) / dims 0) := by rw [← hrt, ← hpow]; ring

private lemma half_dnnLam_bound {u x y : ℝ} (hu : 0 ≤ u) (hxy : x ≤ y) (hy1 : 1 ≤ y) :
    1 + u + x ≤ 2 * (2 + u) * y / 2 := by nlinarith only [hu, hxy, hy1]

/-- Hidden-layer spectral norm bound `(W₀ l).spectralNorm ≤ dnnLam dims m cM δ l / 2` from the
Gaussian spectral tail event. -/
theorem spectralNorm_le_dnnLam_half {L dOut m : ℕ} {dims : Fin (L + 1) → ℕ}
    {cM δ : ℝ} (hL : 1 ≤ L) (hd0 : 1 ≤ dims 0) (hm : max (dims 0) dOut ≤ m) (hcM : 1 ≤ cM)
    (hMid : ∀ l : Fin L, l.succ ≠ Fin.last L → m ≤ dims l.succ ∧ (dims l.succ : ℝ) ≤ cM * m)
    (hLast : cM * m ≤ dims (Fin.last L)) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ}
    (hspec : ∀ l : Fin L, (W₀ l).spectralNorm ≤ (Real.sqrt (dims l.castSucc))⁻¹ *
      (Real.sqrt (dims l.castSucc) + Real.sqrt (dims l.succ) + dnnTailU L δ))
    (l : Fin L) : (W₀ l).spectralNorm ≤ dnnLam dims m cM δ l / 2 := by
  have hu := (dnnTailU_pos hL hδ0 hδ1).le; have hcast := one_le_dims_castSucc hd0 hm hMid l
  have hcast_pos : (0 : ℝ) < dims l.castSucc := Nat.cast_pos.mpr hcast
  have hrt_ge1 := Real.one_le_sqrt.mpr (by exact_mod_cast hcast : (1 : ℝ) ≤ dims l.castSucc)
  have hd0_pos : (0 : ℝ) < dims 0 := Nat.cast_pos.mpr hd0
  have hd0m : (dims 0 : ℝ) ≤ m := by exact_mod_cast (le_max_left (dims 0) dOut).trans hm
  have hm_pos : (0 : ℝ) < m := hd0_pos.trans_le hd0m
  have hbase : (Real.sqrt (dims l.castSucc))⁻¹ *
      (Real.sqrt (dims l.castSucc) + Real.sqrt (dims l.succ) + dnnTailU L δ) ≤
      1 + dnnTailU L δ + Real.sqrt ((dims l.succ : ℝ) / dims l.castSucc) := by
    have h1 : (Real.sqrt (dims l.castSucc))⁻¹ * Real.sqrt (dims l.castSucc) = 1 :=
      inv_mul_cancel₀ (by positivity)
    have h2 : (Real.sqrt (dims l.castSucc))⁻¹ * Real.sqrt (dims l.succ) =
        Real.sqrt ((dims l.succ : ℝ) / dims l.castSucc) := by
      rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_inv_mul]
    have h3 := mul_le_of_le_one_left hu (inv_le_one_of_one_le₀ hrt_ge1)
    nlinarith only [h1, h2, h3]
  refine (hspec l).trans (hbase.trans ?_); rw [dnnLam_def]; dsimp only
  by_cases hL1 : L ≤ 1
  · rcases (by omega : L = 1) with rfl; rw [Subsingleton.elim l 0]
    simp only [le_refl, ↓reduceIte, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.last]
    exact half_dnnLam_bound hu le_rfl (Real.one_le_sqrt.mpr ((one_le_div hd0_pos).mpr
      (hd0m.trans ((le_mul_of_one_le_left hm_pos.le hcM).trans hLast))))
  · simp only [hL1, ↓reduceIte]; by_cases hl0 : (l : ℕ) = 0
    · simp only [hl0, ↓reduceIte]
      have hne : l.succ ≠ Fin.last L := fun h ↦ by
        have := congrArg Fin.val h; simp [Fin.last] at this; omega
      exact half_dnnLam_bound hu (Real.sqrt_le_sqrt (by
        rw [show l.castSucc = 0 from Fin.ext hl0]
        exact div_le_div_of_nonneg_right (hMid l hne).2 hd0_pos.le))
        (Real.one_le_sqrt.mpr ((one_le_div hd0_pos).mpr
          (hd0m.trans (le_mul_of_one_le_left hm_pos.le hcM))))
    · let l' : Fin L := ⟨(l : ℕ) - 1, by omega⟩
      have hl' : l'.succ = l.castSucc := Fin.ext (by simp [l']; omega)
      have hne' : l'.succ ≠ Fin.last L := fun h ↦ by
        have := congrArg Fin.val h; simp [l', Fin.last] at this; omega
      have hcast_m : (m : ℝ) ≤ dims l.castSucc := by rw [← hl']; exact_mod_cast (hMid l' hne').1
      by_cases hlLast : (l : ℕ) + 1 = L
      · simp only [hl0, hlLast, ↓reduceIte]
        have hsuc : l.succ = Fin.last L := Fin.ext (by simp [Fin.last]; omega)
        exact half_dnnLam_bound hu (Real.sqrt_le_sqrt (by
          rw [hsuc]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm_pos hcast_m))
          (Real.one_le_sqrt.mpr ((one_le_div hm_pos).mpr
            ((le_mul_of_one_le_left hm_pos.le hcM).trans hLast)))
      · simp only [hl0, hlLast, ↓reduceIte]
        have hne : l.succ ≠ Fin.last L := fun h ↦ by
          have := congrArg Fin.val h; simp [Fin.last] at this; omega
        have hratio : (dims l.succ : ℝ) / dims l.castSucc ≤ cM :=
          (div_le_div_of_nonneg_right (hMid l hne).2 hcast_pos.le).trans
            ((div_le_div_of_nonneg_left (by positivity) hm_pos hcast_m).trans_eq
              (by field_simp [hm_pos.ne']))
        exact half_dnnLam_bound hu (Real.sqrt_le_sqrt hratio) (Real.one_le_sqrt.mpr hcM)

/-- Output-layer spectral norm bound `WOut₀.spectralNorm ≤ dnnLamOut dims δ / 2` from the Gaussian
spectral tail event. -/
theorem spectralNorm_le_dnnLamOut_half {L dOut m : ℕ} {dims : Fin (L + 1) → ℕ}
    {cM δ : ℝ} (hL : 1 ≤ L) (hd0 : 1 ≤ dims 0) (hm : max (dims 0) dOut ≤ m)
    (hcM : 1 ≤ cM) (hLast : cM * m ≤ dims (Fin.last L)) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ}
    (hspec : WOut₀.spectralNorm ≤ (dims (Fin.last L) : ℝ) ^ (-(3 / 4 : ℝ)) *
      (Real.sqrt (dims (Fin.last L)) + Real.sqrt dOut + dnnTailU L δ)) :
    WOut₀.spectralNorm ≤ dnnLamOut dims δ / 2 := by
  have hu := (dnnTailU_pos hL hδ0 hδ1).le; have hm_pos : 1 ≤ m :=
    le_trans hd0 ((le_max_left _ _).trans hm)
  have hD_ge1 : (1 : ℝ) ≤ dims (Fin.last L) :=
    ((show (1 : ℝ) ≤ m by exact_mod_cast hm_pos).trans
      (le_mul_of_one_le_left (by positivity) hcM)).trans hLast
  have hD_pos : (0 : ℝ) < dims (Fin.last L) := by linarith only [hD_ge1]
  have hdOut_D : (dOut : ℝ) ≤ dims (Fin.last L) :=
    ((show (dOut : ℝ) ≤ m by exact_mod_cast (le_max_right _ _).trans hm).trans
      (le_mul_of_one_le_left (by positivity) hcM)).trans hLast
  have hsum : Real.sqrt (dims (Fin.last L)) + Real.sqrt dOut + dnnTailU L δ ≤
      (2 + dnnTailU L δ) * Real.sqrt (dims (Fin.last L)) := by
    nlinarith only [hu, Real.sqrt_le_sqrt hdOut_D, Real.one_le_sqrt.mpr hD_ge1]
  have hrpow : (dims (Fin.last L) : ℝ) ^ (-(3 / 4 : ℝ)) * Real.sqrt (dims (Fin.last L)) =
      (dims (Fin.last L) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hD_pos]; congr 1; norm_num
  rw [dnnLamOut_def]
  exact (hspec.trans (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hD_pos.le _))).trans_eq
    (by rw [← hrpow]; ring)

/-- Frobenius norm upper bound `‖X‖ ≤ cMax * √n * √d₀` from `HasNonDegenerateDataRows`. -/
theorem frobenius_norm_le_of_nonDegenerateDataRows {n d₀ : ℕ} {cMin cMax δX : ℝ}
    {X : Matrix (Fin n) (Fin d₀) ℝ}
    (hX : ProbabilityTheory.HasNonDegenerateDataRows cMin cMax δX X) :
    ‖X‖ ≤ cMax * Real.sqrt n * Real.sqrt d₀ := by
  have hcMax_pos : 0 < cMax :=
    (hasNonDegenerateDataRows_iff.mp hX).1.1.trans_le (hasNonDegenerateDataRows_iff.mp hX).1.2.1
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hrows := (hasNonDegenerateDataRows_iff.mp hX).2.1
  calc ‖X‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin d₀, (X i j) ^ 2 := frobenius_norm_sq_eq_sum_sq X
    _ = ∑ i : Fin n, ‖WithLp.toLp 2 (X i)‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
        rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq_abs]
    _ ≤ ∑ _ : Fin n, (cMax * Real.sqrt d₀) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrows i).2 2
    _ = (cMax * Real.sqrt n * Real.sqrt d₀) ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg d₀)]; ring

/-- Verification of coupling requirement `R₁` under the Appendix E.2 width threshold. -/
theorem goodEvent_R1 {G₁ μ κ β cK b1 A n D m : ℝ}
    (hκ_pos : 0 < Real.sqrt κ) (hcK_pos : 0 < cK)
    (hA_ge1 : 1 ≤ A) (hn_ge1 : 1 ≤ n) (hm_ge1 : 1 ≤ m) (hD_pos : 0 < D)
    (hG₁_sq : G₁ ^ 2 ≤ b1 ^ 2 * n * Real.sqrt D) (hμ_ge : A⁻¹ ^ 2 / 2 * D ≤ μ)
    (hsκ_le : Real.sqrt κ ≤ Real.sqrt cK * A * Real.sqrt n)
    (hrat_ge : 1 / (500 * Real.sqrt κ) ≤ (1 - β) / (1 + β))
    (hcw1 : 16 * 500 ^ 3 * cK * Real.sqrt cK * b1 ^ 4 / nesterovConstC₁ *
      A ^ 9 * n ^ 4 * Real.sqrt n * m ^ 2 ≤ D) :
    G₁ ^ 4 ≤ nesterovConstC₁ * μ ^ 2 / (1 * (1 + 1) ^ 2) * ((1 - β) / (1 + β)) ^ 3 := by
  have hC₁_pos := nesterovConstC₁_pos
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hsK_pos : 0 < Real.sqrt cK := Real.sqrt_pos.mpr hcK_pos
  have hc1_sub : 16 * 500 ^ 3 * cK * Real.sqrt cK * b1 ^ 4 / nesterovConstC₁ *
      A ^ 7 * n ^ 3 * Real.sqrt n ≤ D := by
    have hA79 : A ^ 7 ≤ A ^ 9 := pow_le_pow_right₀ hA_ge1 (by norm_num)
    have hn34 : n ^ 3 ≤ n ^ 4 := pow_le_pow_right₀ hn_ge1 (by norm_num)
    have hm1 : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ hm_ge1
    exact ((mul_one _).symm.trans_le (by gcongr)).trans hcw1
  have hLHS : G₁ ^ 4 ≤ b1 ^ 4 * n ^ 2 * D :=
    (show G₁ ^ 4 = (G₁ ^ 2) ^ 2 by ring).trans_le <|
      (pow_le_pow_left₀ (by positivity) hG₁_sq 2).trans_eq
        (by rw [mul_pow, mul_pow, Real.sq_sqrt hD_pos.le]; ring)
  have hμ2 : A⁻¹ ^ 4 / 4 * D ^ 2 ≤ μ ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hμ_ge 2).trans_eq' (by ring)
  have hrat3 : (500 * Real.sqrt cK * A * Real.sqrt n)⁻¹ ^ 3 ≤ ((1 - β) / (1 + β)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) ((inv_anti₀ (by positivity)
      (show 500 * Real.sqrt κ ≤ 500 * Real.sqrt cK * A * Real.sqrt n by
        nlinarith only [hsκ_le])).trans (by rwa [one_div] at hrat_ge)) 3
  have hmid : b1 ^ 4 * n ^ 2 * D ≤ nesterovConstC₁ * (A⁻¹ ^ 4 / 4 * D ^ 2) / 4 *
      (500 * Real.sqrt cK * A * Real.sqrt n)⁻¹ ^ 3 :=
    calc b1 ^ 4 * n ^ 2 * D
        = (16 * 500 ^ 3 * cK * Real.sqrt cK * b1 ^ 4 / nesterovConstC₁ * A ^ 7 * n ^ 3 *
            Real.sqrt n) * (nesterovConstC₁ / (16 * 500 ^ 3 * cK * Real.sqrt cK) *
            A⁻¹ ^ 7 * (n * Real.sqrt n)⁻¹ * D) := by
          field_simp [hC₁_pos.ne', (by positivity : A ≠ 0), hsn_pos.ne', hsK_pos.ne', hcK_pos.ne',
            (by positivity : n ≠ 0)]
      _ ≤ D * _ := mul_le_mul_of_nonneg_right hc1_sub (by positivity)
      _ = _ := by
          field_simp [hsK_pos.ne', (by positivity : A ≠ 0), hsn_pos.ne', (by positivity : n ≠ 0)]
          rw [Real.sq_sqrt hcK_pos.le, Real.sq_sqrt (by positivity)]; ring
  refine hLHS.trans (hmid.trans ?_)
  rw [show (1 * (1 + 1 : ℝ) ^ 2) = 4 by norm_num]
  exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ2 hC₁_pos.le)
    (by norm_num)) hrat3 (by positivity) (by positivity)

/-- Verification of coupling requirement `R₂` under the Appendix E.2 width threshold. -/
theorem goodEvent_R2 {G₁ G₂ μ κ β cK b1 b2 A n D m : ℝ}
    (hκ_pos : 0 < Real.sqrt κ) (hcK_pos : 0 < cK)
    (hm_ge1 : 1 ≤ m) (hD_pos : 0 < D) (hA_pos : 0 < A) (hn_pos : 0 < n)
    (hG₁_sq : G₁ ^ 2 ≤ b1 ^ 2 * n * Real.sqrt D)
    (hG₂_sq : G₂ ^ 2 ≤ b2 ^ 2 * n ^ 2 * (D * Real.sqrt D)) (hμ_ge : A⁻¹ ^ 2 / 2 * D ≤ μ)
    (hsκ_le : Real.sqrt κ ≤ Real.sqrt cK * A * Real.sqrt n)
    (hrat_ge : 1 / (500 * Real.sqrt κ) ≤ (1 - β) / (1 + β))
    (hcw2 : 16 * 500 ^ 2 * cK * Real.sqrt cK * b1 ^ 2 * b2 ^ 2 / nesterovConstC₂ *
      A ^ 9 * n ^ 4 * Real.sqrt n * m ^ 2 ≤ D) :
    G₁ ^ 2 * G₂ ^ 2 ≤
      nesterovConstC₂ * μ ^ 3 / (1 * (1 + 1) * Real.sqrt κ) * ((1 - β) / (1 + β)) ^ 2 := by
  have hC₂_pos := nesterovConstC₂_pos; have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsK_pos : 0 < Real.sqrt cK := Real.sqrt_pos.mpr hcK_pos
  have hμ_nn : 0 ≤ μ := le_trans (by positivity) hμ_ge
  have hcw2' : 16 * 500 ^ 2 * cK * Real.sqrt cK * b1 ^ 2 * b2 ^ 2 / nesterovConstC₂ *
      A ^ 9 * n ^ 4 * Real.sqrt n ≤ D :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm_ge1)).trans <| by
      simpa [mul_assoc] using hcw2
  have hLHS : G₁ ^ 2 * G₂ ^ 2 ≤ b1 ^ 2 * b2 ^ 2 * n ^ 3 * D ^ 2 :=
    (mul_le_mul hG₁_sq hG₂_sq (by positivity) (by positivity)).trans_eq <| by
      rw [show (b1 ^ 2 * n * Real.sqrt D) * (b2 ^ 2 * n ^ 2 * (D * Real.sqrt D)) =
        b1 ^ 2 * b2 ^ 2 * n ^ 3 * (D * Real.sqrt D ^ 2) by ring, Real.sq_sqrt hD_pos.le]; ring
  have hμ3 : A⁻¹ ^ 6 / 8 * D ^ 3 ≤ μ ^ 3 :=
    (pow_le_pow_left₀ (by positivity) hμ_ge 3).trans_eq' (by ring)
  have hrat2 : (500 ^ 2 * (Real.sqrt cK * A * Real.sqrt n) ^ 3)⁻¹ ≤
      (Real.sqrt κ)⁻¹ * ((1 - β) / (1 + β)) ^ 2 :=
    ((by ring : _ = (Real.sqrt cK * A * Real.sqrt n)⁻¹ *
      (500 * (Real.sqrt cK * A * Real.sqrt n))⁻¹ ^ 2).trans_le <| mul_le_mul
      (inv_anti₀ hκ_pos hsκ_le) (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_left hsκ_le (by norm_num))) 2) (by positivity) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by simpa [one_div] using hrat_ge) 2) (by positivity))
  have hmid : b1 ^ 2 * b2 ^ 2 * n ^ 3 * D ^ 2 ≤ nesterovConstC₂ * (A⁻¹ ^ 6 / 8 * D ^ 3) / 2 *
      (500 ^ 2 * (Real.sqrt cK * A * Real.sqrt n) ^ 3)⁻¹ :=
    calc b1 ^ 2 * b2 ^ 2 * n ^ 3 * D ^ 2
        = (16 * 500 ^ 2 * cK * Real.sqrt cK * b1 ^ 2 * b2 ^ 2 / nesterovConstC₂ *
            A ^ 9 * n ^ 4 * Real.sqrt n) * (nesterovConstC₂ / (16 * 500 ^ 2 * cK *
            Real.sqrt cK) * A⁻¹ ^ 9 * (n * Real.sqrt n)⁻¹ * D ^ 2) := by
          field_simp [hC₂_pos.ne', hA_pos.ne', hsn_pos.ne', hsK_pos.ne', hcK_pos.ne', hn_pos.ne']
      _ ≤ D * _ := mul_le_mul_of_nonneg_right hcw2' (by positivity)
      _ = _ := by
          field_simp [hsK_pos.ne', hA_pos.ne', hsn_pos.ne', hn_pos.ne']
          rw [Real.sq_sqrt hcK_pos.le, Real.sq_sqrt hn_pos.le]; ring
  exact (hLHS.trans hmid).trans <| (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hμ3 hC₂_pos.le) zero_le_two) hrat2 (by positivity)
    (by positivity)).trans_eq (by ring)

/-- Verification of output-ball radius requirement `R₃` under the Appendix E.2 width threshold. -/
theorem goodEvent_R3 {μ L₁ κ η β lamOut cK cLoss loss₀ A n D m : ℝ}
    (hL₁_pos : 0 < L₁) (hμ_pos : 0 < μ) (hκ_ge1 : 1 ≤ κ) (h1mβ_pos : 0 < 1 - β)
    (hlamOut_nn : 0 ≤ lamOut) (hcK_pos : 0 < cK) (hcLoss_pos : 0 < cLoss) (hloss_nn : 0 ≤ loss₀)
    (hA_ge1 : 1 ≤ A) (hn_ge1 : 1 ≤ n) (hm_ge1 : 1 ≤ m) (hD_pos : 0 < D)
    (hκ_eq : κ = conditionNumber L₁ μ) (hη_eq : η = nesterovConstC / L₁)
    (hloss_le : loss₀ ≤ cLoss * n * m) (hμ_ge : A⁻¹ ^ 2 / 2 * D ≤ μ)
    (h1mβ_inv : (1 - β)⁻¹ ≤ 250 * Real.sqrt cK * A * Real.sqrt n)
    (hlamOut_lb : 4 * (Real.sqrt D)⁻¹ ≤ (lamOut / 2) ^ 2)
    (hcw3 : ((36 / nesterovConstC) ^ 2 * 1000 * nesterovConstC * Real.sqrt cK * cLoss / 4) ^ 2 *
      A ^ 9 * n ^ 4 * Real.sqrt n * m ^ 2 ≤ D) :
    ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ * Real.sqrt (η * (1 + 1) / (1 - β)) *
      Real.sqrt loss₀) ≤ ENNReal.ofReal (lamOut / 2) := by
  have hc_pos := nesterovConstC_pos; have hsD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hη_nn : 0 ≤ η := by rw [hη_eq]; positivity
  refine ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (by positivity) (by positivity)).mp ?_)
  set m3 := (36 / nesterovConstC) ^ 2 * 1000 * nesterovConstC * Real.sqrt cK * cLoss
  have hκ_η : κ * η = nesterovConstC / μ := by
    rw [hκ_eq, hη_eq, conditionNumber_def]; field_simp [hL₁_pos.ne', hμ_pos.ne']
  have hm_le : (m3 / 4) ^ 2 * A ^ 6 * n ^ 3 * m ^ 2 ≤ D := by
    have hA69 : A ^ 6 ≤ A ^ 9 := pow_le_pow_right₀ hA_ge1 (by norm_num)
    have hn34 : n ^ 3 ≤ n ^ 4 * Real.sqrt n := by
      have hn' := pow_le_pow_right₀ hn_ge1 (by norm_num : 3 ≤ 4)
      nlinarith only [hn', Real.one_le_sqrt.mpr hn_ge1, pow_nonneg (zero_le_one.trans hn_ge1) 4]
    exact ((by gcongr : (m3 / 4) ^ 2 * A ^ 6 * n ^ 3 * m ^ 2 ≤
      (m3 / 4) ^ 2 * A ^ 9 * (n ^ 4 * Real.sqrt n) * m ^ 2).trans_eq (by ring)).trans hcw3
  have hcw3' : m3 * A ^ 3 * n * Real.sqrt n * m ≤ 4 * Real.sqrt D :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
      simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n), Real.sq_sqrt hD_pos.le]
      nlinarith only [hm_le]
  have hμ_inv : μ⁻¹ ≤ 2 * A ^ 2 * D⁻¹ :=
    (inv_anti₀ (by positivity) hμ_ge).trans_eq (by field_simp [(by positivity : A ≠ 0), hD_pos.ne'])
  have hLHS_sq : (36 / nesterovConstC * Real.sqrt κ * Real.sqrt (η * (1 + 1) / (1 - β)) *
      Real.sqrt loss₀) ^ 2 ≤ m3 * A ^ 3 * n * Real.sqrt n * m * D⁻¹ := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hκ_ge1),
      Real.sq_sqrt (by positivity), Real.sq_sqrt hloss_nn]
    calc _ = (36 / nesterovConstC) ^ 2 * (2 * nesterovConstC) * μ⁻¹ * (1 - β)⁻¹ * loss₀ := by
          rw [show (36 / nesterovConstC) ^ 2 * κ * (η * (1 + 1) / (1 - β)) * loss₀ =
            (36 / nesterovConstC) ^ 2 * (2 * (κ * η)) * (1 - β)⁻¹ * loss₀ by ring, hκ_η]; ring
      _ ≤ (36 / nesterovConstC) ^ 2 * (2 * nesterovConstC) * (2 * A ^ 2 * D⁻¹) *
            (250 * Real.sqrt cK * A * Real.sqrt n) * (cLoss * n * m) := by gcongr
      _ = m3 * A ^ 3 * n * Real.sqrt n * m * D⁻¹ := by dsimp [m3]; ring
  refine hLHS_sq.trans ((mul_le_mul_of_nonneg_right hcw3' (by positivity)).trans ?_)
  refine le_trans (le_of_eq ?_) hlamOut_lb
  conv_lhs => rhs; rhs; rw [show D = Real.sqrt D ^ 2 from (Real.sq_sqrt hD_pos.le).symm]
  field_simp [hsD_pos.ne']

private lemma goodEvent_R4_lhs_sq {G₁ μ L₁ κ η β cK cLoss b1 loss₀ A n D m : ℝ}
    (hL₁_pos : 0 < L₁) (hμ_pos : 0 < μ) (hκ_ge1 : 1 ≤ κ) (hβ_ge : 1 / 2 ≤ β) (hβ_lt : β < 1)
    (hcK_pos : 0 < cK) (hcLoss_pos : 0 < cLoss) (hb1_pos : 0 < b1) (hloss_nn : 0 ≤ loss₀)
    (hA_ge1 : 1 ≤ A) (hn_ge1 : 1 ≤ n) (hD_ge1 : 1 ≤ D)
    (hκ_eq : κ = conditionNumber L₁ μ) (hη_eq : η = nesterovConstC / L₁)
    (hG₁_sq : G₁ ^ 2 ≤ b1 ^ 2 * n * Real.sqrt D) (hloss_le : loss₀ ≤ cLoss * n * m)
    (hμ_ge : A⁻¹ ^ 2 / 2 * D ≤ μ) (h1mβ_inv : (1 - β)⁻¹ ≤ 250 * Real.sqrt cK * A * Real.sqrt n) :
    (36 / nesterovConstC * Real.sqrt κ *
      Real.sqrt (η * G₁ ^ 2 * 1 * (1 + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3)) *
      Real.sqrt loss₀) ^ 2 ≤
    ((36 / nesterovConstC) ^ 2 * nesterovConstC * 128 * 250 ^ 3 * cK * Real.sqrt cK *
      b1 ^ 2 * cLoss) * A ^ 7 * n ^ 3 * Real.sqrt n * m * (D * Real.sqrt D)⁻¹ := by
  have hc_pos := nesterovConstC_pos; have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge1
  have hsD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hA_ne : A ≠ 0 := (zero_lt_one.trans_le hA_ge1).ne'
  have hβ_pos : 0 < β := by linarith only [hβ_ge]
  have h1mβ_pos : 0 < 1 - β := by linarith only [hβ_lt]
  have hη_nn : 0 ≤ η := by rw [hη_eq]; positivity
  set m4 := (36 / nesterovConstC) ^ 2 * nesterovConstC * 128 * 250 ^ 3 * cK * Real.sqrt cK *
    b1 ^ 2 * cLoss
  have hκ_η : κ * η = nesterovConstC / μ := by
    rw [hκ_eq, hη_eq, conditionNumber_def]; field_simp [hL₁_pos.ne', hμ_pos.ne']
  have hβ_fac : (1 + β) ^ 3 / β ≤ 16 := (div_le_iff₀ hβ_pos).mpr <| by
    have h1 : (1 + β) ^ 3 ≤ 2 ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hβ_ge]) (by linarith only [hβ_lt]) 3
    nlinarith only [h1, hβ_ge]
  have h1mβ3 : (1 - β)⁻¹ ^ 3 ≤ (250 * Real.sqrt cK * A * Real.sqrt n) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1mβ_inv 3
  have hμ_inv : μ⁻¹ ≤ 2 * A ^ 2 * D⁻¹ :=
    (inv_anti₀ (by positivity) hμ_ge).trans_eq (by field_simp [hA_ne, hD_pos.ne'])
  have hμ2 : μ⁻¹ ^ 2 ≤ 4 * A ^ 4 * D⁻¹ ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hμ_inv 2).trans_eq (by rw [mul_pow, mul_pow]; ring)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hκ_ge1),
    Real.sq_sqrt (by positivity), Real.sq_sqrt hloss_nn]
  calc _ = (36 / nesterovConstC) ^ 2 * 2 * (κ * η) * G₁ ^ 2 * ((1 + β) ^ 3 / β) *
          (1 - β)⁻¹ ^ 3 * μ⁻¹ * loss₀ := by
        field_simp [hμ_pos.ne', hβ_pos.ne', h1mβ_pos.ne']; ring
    _ = (36 / nesterovConstC) ^ 2 * 2 * nesterovConstC * G₁ ^ 2 * ((1 + β) ^ 3 / β) *
          (1 - β)⁻¹ ^ 3 * μ⁻¹ ^ 2 * loss₀ := by
        rw [hκ_η]; field_simp [hμ_pos.ne', hβ_pos.ne', h1mβ_pos.ne']
    _ ≤ (36 / nesterovConstC) ^ 2 * 2 * nesterovConstC * (b1 ^ 2 * n * Real.sqrt D) *
          16 * (250 * Real.sqrt cK * A * Real.sqrt n) ^ 3 * (4 * A ^ 4 * D⁻¹ ^ 2) *
          (cLoss * n * m) := by gcongr
    _ = m4 * A ^ 7 * n ^ 3 * Real.sqrt n * m * (D * Real.sqrt D)⁻¹ := by
        dsimp [m4]; field_simp [hc_pos.ne', hD_pos.ne', hsD_pos.ne']
        simp only [Real.sq_sqrt hD_pos.le, Real.sq_sqrt (by positivity : 0 ≤ n),
          Real.sq_sqrt hcK_pos.le]; ring

/-- Verification of the `lamOut / 2` branch of the rotated hidden-ball radius requirement `R₄`
from the `m4 / 4` term in `dnnWidthConst`. -/
theorem goodEvent_R4_lamOut_half {G₁ μ L₁ κ η β lamOut cK cLoss b1 loss₀ A n D m : ℝ}
    (hL₁_pos : 0 < L₁) (hμ_pos : 0 < μ) (hκ_ge1 : 1 ≤ κ) (hβ_ge : 1 / 2 ≤ β) (hβ_lt : β < 1)
    (hcK_pos : 0 < cK) (hcLoss_pos : 0 < cLoss) (hb1_pos : 0 < b1) (hloss_nn : 0 ≤ loss₀)
    (hlamOut_nn : 0 ≤ lamOut)
    (hA_ge1 : 1 ≤ A) (hn_ge1 : 1 ≤ n) (hm_ge1 : 1 ≤ m) (hD_ge1 : 1 ≤ D)
    (hκ_eq : κ = conditionNumber L₁ μ) (hη_eq : η = nesterovConstC / L₁)
    (hG₁_sq : G₁ ^ 2 ≤ b1 ^ 2 * n * Real.sqrt D) (hloss_le : loss₀ ≤ cLoss * n * m)
    (hμ_ge : A⁻¹ ^ 2 / 2 * D ≤ μ) (h1mβ_inv : (1 - β)⁻¹ ≤ 250 * Real.sqrt cK * A * Real.sqrt n)
    (hlamOut_lb : 4 * (Real.sqrt D)⁻¹ ≤ (lamOut / 2) ^ 2)
    (hcw4_1 : (36 / nesterovConstC) ^ 2 * nesterovConstC * 128 * 250 ^ 3 * cK * Real.sqrt cK *
        b1 ^ 2 * cLoss / 4 * A ^ 9 * n ^ 4 * Real.sqrt n * m ^ 2 ≤ D) :
    ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ *
      Real.sqrt (η * G₁ ^ 2 * 1 * (1 + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3)) *
      Real.sqrt loss₀) ≤ ENNReal.ofReal (lamOut / 2) := by
  have hc_pos := nesterovConstC_pos; have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge1
  have hsD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hβ_pos : 0 < β := by linarith only [hβ_ge]
  have h1mβ_pos : 0 < 1 - β := by linarith only [hβ_lt]
  have hη_nn : 0 ≤ η := by rw [hη_eq]; positivity
  refine ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (by positivity) (by positivity)).mp ?_)
  have hLHS_sq := goodEvent_R4_lhs_sq hL₁_pos hμ_pos hκ_ge1 hβ_ge hβ_lt hcK_pos hcLoss_pos hb1_pos
    hloss_nn hA_ge1 hn_ge1 hD_ge1 hκ_eq hη_eq hG₁_sq hloss_le hμ_ge h1mβ_inv
  set m4 := (36 / nesterovConstC) ^ 2 * nesterovConstC * 128 * 250 ^ 3 * cK * Real.sqrt cK *
    b1 ^ 2 * cLoss
  have hm4_nn : 0 ≤ m4 := by dsimp [m4]; positivity
  have hA79 : A ^ 7 ≤ A ^ 9 := pow_le_pow_right₀ hA_ge1 (by norm_num)
  have hn34 : n ^ 3 ≤ n ^ 4 := pow_le_pow_right₀ hn_ge1 (by norm_num)
  have hm12 : m ≤ m ^ 2 := by nlinarith only [hm_ge1]
  have h1 : m4 / 4 * A ^ 7 * n ^ 3 * Real.sqrt n * m ≤ D := le_trans (by gcongr) hcw4_1
  have hle_1 : m4 * A ^ 7 * n ^ 3 * Real.sqrt n * m ≤ 4 * D := by linarith only [h1]
  exact hLHS_sq.trans <| ((mul_le_mul_of_nonneg_right hle_1 (by positivity)).trans_eq
    (by field_simp [hD_pos.ne', hsD_pos.ne'])).trans hlamOut_lb

/-- Verification of hidden-ball radius requirement `R₄` under the Appendix E.2 width threshold. -/
theorem goodEvent_R4 {G₁ μ L₁ κ η β lamMin cK cLoss b1 loss₀ prodDen A n D m : ℝ}
    (hL₁_pos : 0 < L₁) (hμ_pos : 0 < μ) (hκ_ge1 : 1 ≤ κ) (hβ_ge : 1 / 2 ≤ β) (hβ_lt : β < 1)
    (hcK_pos : 0 < cK) (hcLoss_pos : 0 < cLoss) (hb1_pos : 0 < b1) (hloss_nn : 0 ≤ loss₀)
    (hA_ge1 : 1 ≤ A) (hn_ge1 : 1 ≤ n) (hm_ge1 : 1 ≤ m) (hD_ge1 : 1 ≤ D)
    (hlamMin_ge : 4 ≤ lamMin) (hprodDen_pos : 0 < prodDen)
    (hκ_eq : κ = conditionNumber L₁ μ) (hη_eq : η = nesterovConstC / L₁)
    (hG₁_sq : G₁ ^ 2 ≤ b1 ^ 2 * n * Real.sqrt D) (hloss_le : loss₀ ≤ cLoss * n * m)
    (hμ_ge : A⁻¹ ^ 2 / 2 * D ≤ μ) (h1mβ_inv : (1 - β)⁻¹ ≤ 250 * Real.sqrt cK * A * Real.sqrt n)
    (hden_le : prodDen ≤ 2 * b1 * Real.sqrt n * Real.sqrt D)
    (hnum_ge : A⁻¹ * Real.sqrt D ≤ Real.sqrt (2 * μ))
    (hcw4 : max ((36 / nesterovConstC) ^ 2 * nesterovConstC * 128 * 250 ^ 3 * cK *
        Real.sqrt cK * b1 ^ 2 * cLoss / 4)
      ((36 / nesterovConstC) ^ 2 * nesterovConstC * 128 * 250 ^ 3 * cK * Real.sqrt cK *
        b1 ^ 2 * cLoss * b1 ^ 2) * A ^ 9 * n ^ 4 * Real.sqrt n * m ^ 2 ≤ D) :
    ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ *
      Real.sqrt (η * G₁ ^ 2 * 1 * (1 + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3)) *
      Real.sqrt loss₀) ≤ ENNReal.ofReal (lamMin / 2 * min 1 (Real.sqrt (2 * μ) / prodDen)) := by
  have hc_pos := nesterovConstC_pos; have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge1
  have hsD_ge1 : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr hD_ge1
  have hsD_pos : 0 < Real.sqrt D := zero_lt_one.trans_le hsD_ge1
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hA_ne : A ≠ 0 := (zero_lt_one.trans_le hA_ge1).ne'
  have hβ_pos : 0 < β := by linarith only [hβ_ge]
  have h1mβ_pos : 0 < 1 - β := by linarith only [hβ_lt]
  have hη_nn : 0 ≤ η := by rw [hη_eq]; positivity
  refine ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (by positivity) (by positivity)).mp ?_)
  have hLHS_sq := goodEvent_R4_lhs_sq hL₁_pos hμ_pos hκ_ge1 hβ_ge hβ_lt hcK_pos hcLoss_pos hb1_pos
    hloss_nn hA_ge1 hn_ge1 hD_ge1 hκ_eq hη_eq hG₁_sq hloss_le hμ_ge h1mβ_inv
  set m4 := (36 / nesterovConstC) ^ 2 * nesterovConstC * 128 * 250 ^ 3 * cK * Real.sqrt cK *
    b1 ^ 2 * cLoss
  have hm4_nn : 0 ≤ m4 := by dsimp [m4]; positivity
  have hcw4_1 : m4 / 4 * A ^ 9 * n ^ 4 * Real.sqrt n * m ^ 2 ≤ D :=
    le_trans (by gcongr; exact le_max_left _ _) hcw4
  have hcw4_2 : m4 * b1 ^ 2 * A ^ 9 * n ^ 4 * Real.sqrt n * m ^ 2 ≤ D :=
    le_trans (by gcongr; exact le_max_right _ _) hcw4
  have hm12 : m ≤ m ^ 2 := by nlinarith only [hm_ge1]
  refine hLHS_sq.trans ?_
  rcases le_total 1 (Real.sqrt (2 * μ) / prodDen) with hmin | hmin
  · rw [min_eq_left hmin, mul_one]
    have hA79 : A ^ 7 ≤ A ^ 9 := pow_le_pow_right₀ hA_ge1 (by norm_num)
    have hn34 : n ^ 3 ≤ n ^ 4 := pow_le_pow_right₀ hn_ge1 (by norm_num)
    have h1 : m4 / 4 * A ^ 7 * n ^ 3 * Real.sqrt n * m ≤ D := le_trans (by gcongr) hcw4_1
    have hle_1 : m4 * A ^ 7 * n ^ 3 * Real.sqrt n * m ≤ 4 * (D * Real.sqrt D) := by
      nlinarith only [h1, le_mul_of_one_le_right hD_pos.le hsD_ge1]
    exact ((mul_le_mul_of_nonneg_right hle_1 (by positivity)).trans_eq
      (by field_simp [hD_pos.ne', hsD_pos.ne'])).trans (by nlinarith only [hlamMin_ge])
  · rw [min_eq_right hmin]
    have hfrac_lb : (2 * b1 * Real.sqrt n * Real.sqrt D)⁻¹ * (A⁻¹ * Real.sqrt D) ≤
        Real.sqrt (2 * μ) / prodDen :=
      (div_eq_inv_mul (Real.sqrt (2 * μ)) prodDen).symm ▸
        mul_le_mul (inv_anti₀ hprodDen_pos hden_le) hnum_ge (by positivity) (by positivity)
    have h1 : (b1 * A * Real.sqrt n)⁻¹ ≤ lamMin / 2 * (Real.sqrt (2 * μ) / prodDen) :=
      (by field_simp [hb1_pos.ne', hA_ne, hsn_pos.ne', hsD_pos.ne'] :
        (b1 * A * Real.sqrt n)⁻¹ =
          2 * ((2 * b1 * Real.sqrt n * Real.sqrt D)⁻¹ * (A⁻¹ * Real.sqrt D))).trans_le
        (mul_le_mul (by linarith only [hlamMin_ge]) hfrac_lb (by positivity) (by positivity))
    have hlam_frac_lb : (b1 ^ 2 * A ^ 2 * n)⁻¹ ≤
        (lamMin / 2 * (Real.sqrt (2 * μ) / prodDen)) ^ 2 :=
      ((by rw [inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] :
        (b1 ^ 2 * A ^ 2 * n)⁻¹ = (b1 * A * Real.sqrt n)⁻¹ ^ 2).trans_le
        (pow_le_pow_left₀ (by positivity) h1 2))
    have hle_2 : m4 * b1 ^ 2 * A ^ 9 * n ^ 4 * Real.sqrt n * m ≤ D * Real.sqrt D :=
      ((mul_le_mul_of_nonneg_left hm12 (by positivity)).trans hcw4_2).trans
        (le_mul_of_one_le_right hD_pos.le hsD_ge1)
    refine le_trans ?_ hlam_frac_lb
    rw [← one_div (b1 ^ 2 * A ^ 2 * n), le_div_iff₀ (by positivity)]
    exact ((by ring : _ = (m4 * b1 ^ 2 * A ^ 9 * n ^ 4 * Real.sqrt n * m) *
        (D * Real.sqrt D)⁻¹).trans_le (mul_le_mul_of_nonneg_right hle_2 (by positivity))).trans_eq
      (mul_inv_cancel₀ (mul_pos hD_pos hsD_pos).ne')

end Papers.arxiv_2306_08109
