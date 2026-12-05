module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, and Michail Matthaiou, "Network-Assisted
Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies", arXiv:2304.07161 (v1),
https://arxiv.org/abs/2304.07161. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2304_07161.SpectralEfficiency

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Efficiency Penalty Duality (Proposition 1)

Formalizes compactness of `IsFeasibleSERelaxCompact`, Proposition 1's sharp compact-domain strong
penalty duality repair, and lossless equivalence under active uplink QoS constraints (`0 < sUL l`)
from Mohammadi, Vu, Ngo, and Matthaiou (`arXiv:2304.07161v1`). See `SpectralEfficiencyGaps.lean`
for genuine counterexamples to the unregularized and finite-`λ` claims of Proposition 1.
-/

public section

namespace Papers.arxiv_2304_07161

open Filter Optimization Topology

noncomputable section

section CompactnessAndDuality
variable {d : CellFreeDimensions}

/-- Continuity of `sePenaltyLagrangian` on `ιSE d → ℝ`. -/
theorem continuous_sePenaltyLagrangian (lam : ℝ) :
    Continuous (fun v : ιSE d → ℝ ↦ sePenaltyLagrangian d lam (fromSEVec v)) := by
  simp only [sePenaltyLagrangian_def, fromSEVec_qUL, fromSEVec_qDL]
  exact (((continuous_finsetSum _ fun l _ ↦ continuous_apply (Sum.inr (Sum.inl l))).neg.sub
    (continuous_finsetSum _ fun k _ ↦ continuous_apply (Sum.inr (Sum.inr (Sum.inl k))))).add
    (continuous_const.mul contDiff_modePenalty.continuous))

private lemma continuousAt_logb_ratio {f g : (ιSE d → ℝ) → ℝ} {v : ιSE d → ℝ}
    (hf : ContinuousAt f v) (hg : ContinuousAt g v) (hg_pos : 0 < g v) :
    ContinuousAt (fun w ↦ prelogFactor d * Real.logb 2 (1 + (f w) ^ 2 / g w)) v := by
  have h1 : ContinuousAt (fun w ↦ 1 + (f w) ^ 2 / g w) v :=
    continuousAt_const.add ((hf.pow 2).div hg hg_pos.ne')
  have hpos : 0 < 1 + (f v) ^ 2 / g v := by positivity
  simp only [Real.logb]
  exact continuousAt_const.mul ((ContinuousAt.comp (g := Real.log)
    (f := fun w ↦ 1 + (f w) ^ 2 / g w) (Real.continuousAt_log hpos.ne') h1).div_const _)

private lemma isClosed_and {p q : (ιSE d → ℝ) → Prop}
    (hp : IsClosed {v | p v}) (hq : IsClosed {v | q v}) :
    IsClosed {v | p v ∧ q v} := hp.inter hq

private lemma isClosed_forall {α : Type*} {p : α → (ιSE d → ℝ) → Prop}
    (h : ∀ a, IsClosed {v | p a v}) : IsClosed {v | ∀ a, p a v} := by
  rw [show {v | ∀ a, p a v} = ⋂ a, {v | p a v} by ext; simp]
  exact isClosed_iInter h

private lemma isClosed_fromSEVec_iff {c : ChannelStatistics d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} (δ R : ℝ) :
    IsClosed {v : ιSE d → ℝ |
      IsFeasibleRelaxedBase c (fromSEVec v).x ∧ IsNonnegAux (fromSEVec v).aux ∧
      IsUplinkAuxFeasible (fromSEVec v).x (fromSEVec v).aux ∧
      (∀ l, sUL l ≤ (fromSEVec v).qUL l) ∧ (∀ k, sDL k ≤ (fromSEVec v).qDL k) ∧
      (∀ l, δ ≤ ulSurrogateDenom c (fromSEVec v).aux l) ∧
      IsCompactAuxBox R (fromSEVec v)} := by
  simp only [isFeasibleRelaxedBase_iff, isRelaxedMode_iff, isNonnegAux_iff,
    isUplinkAuxFeasible_iff, isCompactAuxBox_iff, fromSEVec_a, fromSEVec_b, fromSEVec_theta,
    fromSEVec_varsigma, fromSEVec_alpha, fromSEVec_qUL, fromSEVec_qDL, fromSEVec_omega,
    fromSEVec_omegaBar, fromSEVec_omegaTilde, fromSEVec_omegaHat, fromSEVec_alphaTilde,
    fromSEVec_alphaHat, fromSEVec_etaBar, fromSEVec_etaHat]
  repeat' (first | refine isClosed_and ?_ ?_ | refine isClosed_forall fun _ ↦ ?_)
  all_goals first
    | exact isClosed_le continuous_const (contDiff_ulSurrogateDenom c _).continuous
    | exact isClosed_le (continuous_finsetSum _ fun _ _ ↦ by fun_prop) continuous_const
    | exact isClosed_le (by fun_prop) (by fun_prop)
    | exact isClosed_eq (by fun_prop) (by fun_prop)

private lemma logb_two_one_add_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.logb 2 (1 + x) ≤ Real.logb 2 (1 + y) :=
  Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

private lemma logb_two_one_add_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ prelogFactor d * Real.logb 2 (1 + x) :=
  mul_nonneg (prelogFactor_pos d).le (Real.logb_nonneg (by norm_num) (by linarith))

private lemma ulInterferencePlusNoise_nonneg_of (c : ChannelStatistics d) {x : NAFDVariables d}
    (hb : ∀ m, 0 ≤ x.b m) (hv : ∀ q, 0 ≤ x.varsigma q) (l : Fin d.numULUsers) :
    0 ≤ ulInterferencePlusNoise c x l := by
  rw [ulInterferencePlusNoise_def]
  exact add_nonneg (add_nonneg (mul_nonneg c.ulMaxPower_pos.le (Finset.sum_nonneg fun m _ ↦
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hb m) (hv q))
      (sq_nonneg _)) (c.betaUL_nonneg m q)) (gammaUL_nonneg c m l)))
    (mul_nonneg (mul_nonneg c.dlMaxPower_pos.le (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hb m) (sq_nonneg _))
          (sq_nonneg _)) (gammaUL_nonneg c m l)) (c.betaAP_nonneg m i))
          (gammaDL_nonneg c i k))))
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (hb m) (sq_nonneg _))
      (gammaUL_nonneg c m l))

private lemma ulSurrogateDenom_nonneg_of (c : ChannelStatistics d) {aux : UplinkAuxVariables d}
    (hnn : IsNonnegAux aux) (l : Fin d.numULUsers) : 0 ≤ ulSurrogateDenom c aux l := by
  rw [isNonnegAux_iff] at hnn; rw [ulSurrogateDenom_def]
  exact add_nonneg (add_nonneg (mul_nonneg c.ulMaxPower_pos.le (Finset.sum_nonneg fun m _ ↦
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (c.betaUL_nonneg m q))
      (gammaUL_nonneg c m l)))
    (mul_nonneg (mul_nonneg c.dlMaxPower_pos.le (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (hnn.2.2.2.2.2.2.2 m i l k) (c.betaAP_nonneg m i))
          (gammaUL_nonneg c m l)) (gammaDL_nonneg c i k))))
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hnn.2.2.2.2.2.1 m l) (gammaUL_nonneg c m l))

/-- Compactness of `{v : ιSE d → ℝ | IsFeasibleSERelaxCompact d c sUL sDL δ R (fromSEVec v)}`
for `δ > 0`. -/
theorem isCompact_isFeasibleSERelaxCompact (c : ChannelStatistics d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) {δ R : ℝ} (hδ : 0 < δ) :
    IsCompact {v : ιSE d → ℝ | IsFeasibleSERelaxCompact d c sUL sDL δ R (fromSEVec v)} := by
  let U_DL : Fin d.numDLUsers → ℝ := fun k ↦ prelogFactor d * Real.logb 2
    (1 + ((d.numAntennas : ℝ) * Real.sqrt c.dlMaxPower * ∑ m, |R| * gammaDL c m k) ^ 2)
  let U_UL : Fin d.numULUsers → ℝ := fun l ↦ prelogFactor d * Real.logb 2
    (1 + (Real.sqrt ((d.numAntennas : ℝ) * c.ulMaxPower) * ∑ m, gammaUL c m l) ^ 2 / δ)
  let lo : ιSE d → ℝ := fun idx ↦ match idx with
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => -1
    | Sum.inr (Sum.inl l) => sUL l | Sum.inr (Sum.inr (Sum.inl k)) => sDL k | _ => 0
  let hi : ιSE d → ℝ := fun idx ↦ match idx with
    | Sum.inl (Sum.inl _) | Sum.inl (Sum.inr (Sum.inl _)) => 1
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl _))) => |R|
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => 1
    | Sum.inr (Sum.inl l) => U_UL l | Sum.inr (Sum.inr (Sum.inl k)) => U_DL k | _ => |R|
  refine (isCompact_univ_pi fun i ↦ isCompact_Icc (a := lo i) (b := hi i)).of_isClosed_subset
    ?_ ?_
  · let S0 := {v : ιSE d → ℝ |
      IsFeasibleRelaxedBase c (fromSEVec v).x ∧ IsNonnegAux (fromSEVec v).aux ∧
      IsUplinkAuxFeasible (fromSEVec v).x (fromSEVec v).aux ∧
      (∀ l, sUL l ≤ (fromSEVec v).qUL l) ∧ (∀ k, sDL k ≤ (fromSEVec v).qDL k) ∧
      (∀ l, δ ≤ ulSurrogateDenom c (fromSEVec v).aux l) ∧ IsCompactAuxBox R (fromSEVec v)}
    let S := {v ∈ S0 | (∀ l, (fromSEVec v).qUL l ≤ ulSurrogateSE d c (fromSEVec v).aux l) ∧
      (∀ k, (fromSEVec v).qDL k ≤ dlSE d c (fromSEVec v).x k)}
    have hEq : {v : ιSE d → ℝ | IsFeasibleSERelaxCompact d c sUL sDL δ R (fromSEVec v)} = S := by
      ext v; simp only [Set.mem_ofPred_eq, isFeasibleSERelaxCompact_iff,
        isFeasibleSERelax_iff, S, S0]; tauto
    rw [hEq, isClosed_iff_clusterPt]; intro v hv
    have hvS0 : v ∈ S0 := isClosed_iff_clusterPt.mp (isClosed_fromSEVec_iff δ R) v
      (hv.mono (Filter.principal_mono.mpr (Set.sep_subset _ _)))
    have := hv.neBot; have hvS0' := hvS0; simp only [S0, Set.mem_ofPred_eq] at hvS0'
    refine ⟨hvS0, fun l ↦ ?_, fun k ↦ ?_⟩
    · have hcont : ContinuousAt (fun w : ιSE d → ℝ ↦
          (fromSEVec w).qUL l - ulSurrogateSE d c (fromSEVec w).aux l) v := by
        simp only [ulSurrogateSE_def, fromSEVec_qUL]
        exact (continuous_apply _).continuousAt.sub <| continuousAt_logb_ratio
          (contDiff_ulSurrogateNum c l).continuous.continuousAt
          (contDiff_ulSurrogateDenom c l).continuous.continuousAt
          (lt_of_lt_of_le hδ (hvS0'.2.2.2.2.2.1 l))
      exact sub_nonpos.mp (le_of_tendsto (hcont.tendsto.mono_left inf_le_left)
        (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ hw ↦ by
          have hw' : _ ∈ S := hw; dsimp only [S] at hw'; exact sub_nonpos.mpr (hw'.2.1 l))))
    · have hvRel := (isFeasibleRelaxedBase_iff c (fromSEVec v).x).mp hvS0'.1
      have hcont : ContinuousAt
          (fun w : ιSE d → ℝ ↦ (fromSEVec w).qDL k - dlSE d c (fromSEVec w).x k) v := by
        simp only [dlSE_def, dlSINR_def, fromSEVec_qDL]
        exact (continuous_apply _).continuousAt.sub <| continuousAt_logb_ratio
          (contDiff_dlSignalStrength c k).continuous.continuousAt
          (contDiff_dlInterferencePlusNoise c k).continuous.continuousAt
          (dlInterferencePlusNoise_pos c (fromSEVec v).x (fun l ↦ (hvRel.2.2.2.2.2.1 l).1) k)
      exact sub_nonpos.mp (le_of_tendsto (hcont.tendsto.mono_left inf_le_left)
        (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ hw ↦ by
          have hw' : _ ∈ S := hw; dsimp only [S] at hw'; exact sub_nonpos.mpr (hw'.2.2 k))))
  · intro v hv idx _
    obtain ⟨hSER, hDen, hBox⟩ := (isFeasibleSERelaxCompact_iff d c sUL sDL δ R _).mp hv
    obtain ⟨hBase, hNn, hAux, hqU_le, hqU_ge, hqD_le, hqD_ge⟩ :=
      (isFeasibleSERelax_iff d c sUL sDL _).mp hSER
    obtain ⟨hMode, _, hTh_nn, _, _, hVar, hAl_sq⟩ := (isFeasibleRelaxedBase_iff c _).mp hBase
    rw [isRelaxedMode_iff] at hMode; rw [isNonnegAux_iff] at hNn
    rw [isUplinkAuxFeasible_iff] at hAux; rw [isCompactAuxBox_iff] at hBox
    have hAl_abs : ∀ m l, |(fromSEVec v).x.alpha m l| ≤ 1 := fun m l ↦ by
      nlinarith [hAl_sq m l, abs_nonneg ((fromSEVec v).x.alpha m l)]
    have hOm_le : ∀ m l, (fromSEVec v).aux.omega m l ≤ 1 := fun m l ↦ by
      have h1 : ((fromSEVec v).aux.omega m l) ^ 2 ≤ 1 :=
        (hAux.1 m l).trans (by nlinarith [hMode m, hVar l])
      nlinarith [hNn.1 m l]
    have hOmT_le : ∀ m l, (fromSEVec v).aux.omegaTilde m l ≤ 1 := fun m l ↦
      (hAux.2.2.1 m l).trans (by
        nlinarith [hNn.1 m l, hOm_le m l, le_abs_self ((fromSEVec v).x.alpha m l), hAl_abs m l])
    rcases idx with (m | m | ⟨m, k⟩ | l | ⟨m, l⟩) | l | k |
      (⟨m, l⟩ | ⟨m, q⟩ | ⟨m, l⟩ | ⟨m, l, q⟩ | ⟨m, l⟩ | ⟨m, l⟩ | ⟨i, k⟩ | ⟨m, i, l, k⟩)
    · simpa only [Set.mem_Icc, lo, hi, fromSEVec_a] using (hMode m).1
    · simpa only [Set.mem_Icc, lo, hi, fromSEVec_b] using (hMode m).2
    · exact ⟨by simpa only [lo, fromSEVec_theta] using hTh_nn m k,
        by simpa only [hi, fromSEVec_theta] using (hBox.1 m k).trans (le_abs_self R)⟩
    · simpa only [Set.mem_Icc, lo, hi, fromSEVec_varsigma] using hVar l
    · simpa only [Set.mem_Icc, lo, hi, fromSEVec_alpha] using abs_le.mp (hAl_abs m l)
    · dsimp only [Set.mem_Icc, lo, hi, U_UL]
      have hle : v (Sum.inr (Sum.inl l)) ≤ ulSurrogateSE d c (fromSEVec v).aux l := by
        simpa only [fromSEVec_qUL] using hqU_le l
      refine ⟨by simpa only [fromSEVec_qUL] using hqU_ge l, hle.trans ?_⟩
      rw [ulSurrogateSE_def]
      refine mul_le_mul_of_nonneg_left (logb_two_one_add_le
        (div_nonneg (sq_nonneg _) (hδ.trans_le (hDen l)).le) ?_) (prelogFactor_pos d).le
      have hN_nn : 0 ≤ ulSurrogateNum c (fromSEVec v).aux l := by
        rw [ulSurrogateNum_def]; exact mul_nonneg (Real.sqrt_nonneg _)
          (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hNn.2.2.1 m l) (gammaUL_nonneg c m l))
      have hN_le : ulSurrogateNum c (fromSEVec v).aux l ≤
          Real.sqrt ((d.numAntennas : ℝ) * c.ulMaxPower) * ∑ m, gammaUL c m l := by
        rw [ulSurrogateNum_def]; exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun m _ ↦ mul_le_of_le_one_left (gammaUL_nonneg c m l) (hOmT_le m l))
          (Real.sqrt_nonneg _)
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hN_nn hN_le 2) hδ (hDen l)
    · dsimp only [Set.mem_Icc, lo, hi, U_DL]
      have hle : v (Sum.inr (Sum.inr (Sum.inl k))) ≤ dlSE d c (fromSEVec v).x k := by
        simpa only [fromSEVec_qDL] using hqD_le k
      refine ⟨by simpa only [fromSEVec_qDL] using hqD_ge k, hle.trans ?_⟩
      rw [dlSE_def, dlSINR_def]
      refine mul_le_mul_of_nonneg_left (logb_two_one_add_le (div_nonneg (sq_nonneg _)
        (dlInterferencePlusNoise_pos c (fromSEVec v).x (fun l ↦ (hVar l).1) k).le) ?_)
        (prelogFactor_pos d).le
      have hden1 : 1 ≤ dlInterferencePlusNoise c (fromSEVec v).x k := by
        rw [dlInterferencePlusNoise_def]
        have ha : 0 ≤ c.dlMaxPower * (d.numAntennas : ℝ) * ∑ k', ∑ m,
            ((fromSEVec v).x.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k' :=
          mul_nonneg (mul_nonneg c.dlMaxPower_pos.le (Nat.cast_nonneg _)) (Finset.sum_nonneg
            fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
              (c.betaDL_nonneg _ _)) (gammaDL_nonneg c _ _))
        have hb : 0 ≤ c.ulMaxPower * ∑ l, (fromSEVec v).x.varsigma l * c.betaDU k l :=
          mul_nonneg c.ulMaxPower_pos.le (Finset.sum_nonneg fun l _ ↦
            mul_nonneg (hVar l).1 (c.betaDU_nonneg k l))
        linarith
      refine (div_le_self (sq_nonneg _) hden1).trans (pow_le_pow_left₀ (by
        rw [dlSignalStrength_def]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Real.sqrt_nonneg _)) (Finset.sum_nonneg fun m _ ↦
            mul_nonneg (hTh_nn m k) (gammaDL_nonneg c m k))) (by
        rw [dlSignalStrength_def]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_right ((hBox.1 m k).trans (le_abs_self R))
            (gammaDL_nonneg c m k)) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))) 2)
    · exact ⟨by simpa only [lo, fromSEVec_omega] using hNn.1 m l,
        by simpa only [hi, fromSEVec_omega] using hOm_le m l⟩
    · exact ⟨by simpa only [lo, fromSEVec_omegaBar] using hNn.2.1 m q,
        by simpa only [hi, fromSEVec_omegaBar] using (hBox.2.1 m q).trans (le_abs_self R)⟩
    · exact ⟨by simpa only [lo, fromSEVec_omegaTilde] using hNn.2.2.1 m l,
        by simpa only [hi, fromSEVec_omegaTilde] using hOmT_le m l⟩
    · exact ⟨by simpa only [lo, fromSEVec_omegaHat] using hNn.2.2.2.1 m l q,
        by simpa only [hi, fromSEVec_omegaHat] using (hBox.2.2.1 m l q).trans (le_abs_self R)⟩
    · exact ⟨by simpa only [lo, fromSEVec_alphaTilde] using hNn.2.2.2.2.1 m l,
        by simpa only [hi, fromSEVec_alphaTilde] using (hBox.2.2.2.1 m l).trans (le_abs_self R)⟩
    · exact ⟨by simpa only [lo, fromSEVec_alphaHat] using hNn.2.2.2.2.2.1 m l,
        by simpa only [hi, fromSEVec_alphaHat] using (hBox.2.2.2.2.1 m l).trans (le_abs_self R)⟩
    · exact ⟨by simpa only [lo, fromSEVec_etaBar] using hNn.2.2.2.2.2.2.1 i k,
        by simpa only [hi, fromSEVec_etaBar] using (hBox.2.2.2.2.2.1 i k).trans (le_abs_self R)⟩
    · exact ⟨by simpa only [lo, fromSEVec_etaHat] using hNn.2.2.2.2.2.2.2 m i l k,
        by simpa only [hi, fromSEVec_etaHat] using
          (hBox.2.2.2.2.2.2 m i l k).trans (le_abs_self R)⟩

private lemma image_fromSEVec_eq {α : Type*} (g : SEPenaltyPoint d → α)
    (P : SEPenaltyPoint d → Prop) :
    (fun v : ιSE d → ℝ ↦ g (fromSEVec v)) '' {v | P (fromSEVec v)} = g '' {p | P p} := by
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨v, hv, hy⟩ ↦ ⟨fromSEVec v, hv, hy⟩,
    fun ⟨p, hp, hy⟩ ↦ ⟨toSEVec p, by simpa [fromSEVec_toSEVec] using hp,
      by simpa [fromSEVec_toSEVec] using hy⟩⟩

private lemma toSEVec_mem_fromSEVec {P : SEPenaltyPoint d → Prop} {p : SEPenaltyPoint d}
    (hp : P p) : toSEVec p ∈ {v : ιSE d → ℝ | P (fromSEVec v)} := by
  simpa only [Set.mem_ofPred_eq, fromSEVec_toSEVec] using hp

private lemma isMinOn_toSEVec {P : SEPenaltyPoint d → Prop} {g : SEPenaltyPoint d → ℝ}
    {p : SEPenaltyPoint d} (h : IsMinOn g {q | P q} p) :
    IsMinOn (fun v : ιSE d → ℝ ↦ g (fromSEVec v)) {v | P (fromSEVec v)} (toSEVec p) :=
  fun v hv ↦ by
    change g (fromSEVec (toSEVec p)) ≤ g (fromSEVec v)
    rw [fromSEVec_toSEVec]; exact h hv

private lemma continuous_modePenalty_fromSEVec :
    Continuous (fun v : ιSE d → ℝ ↦ modePenalty (fromSEVec v).x) :=
  contDiff_modePenalty.continuous

private lemma continuous_seObj_fromSEVec :
    Continuous (fun v : ιSE d → ℝ ↦
      -(∑ l, (fromSEVec v).qUL l) - ∑ k, (fromSEVec v).qDL k) := by
  simp only [fromSEVec_qUL, fromSEVec_qDL]
  exact (continuous_finsetSum _ fun l _ ↦ continuous_apply (Sum.inr (Sum.inl l))).neg.sub
    (continuous_finsetSum _ fun k _ ↦ continuous_apply (Sum.inr (Sum.inr (Sum.inl k))))

/-- Repaired Proposition 1 (compactified domain `\mathcal{F}_{\delta, R}`): asymptotic zero
penalty violation along minimizers, asymptotic strong duality `λ → ∞`, sup-min strong duality
over `λ ≥ 0`, and existence of relaxed minimizers for every `λ`. -/
theorem proposition1_compact_strong_duality {c : ChannelStatistics d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} {δ R : ℝ}
    (hδ : 0 < δ) (hFeas : ∃ p, IsFeasibleSEBinaryCompact d c sUL sDL δ R p) :
    Filter.Tendsto
        (fun lam ↦ sInf ((sePenaltyLagrangian d lam) ''
          {p | IsFeasibleSERelaxCompact d c sUL sDL δ R p}))
        Filter.atTop
        (nhds (sInf ((fun p : SEPenaltyPoint d ↦ -(∑ l, p.qUL l) - (∑ k, p.qDL k)) ''
          {p | IsFeasibleSEBinaryCompact d c sUL sDL δ R p}))) ∧
      sSup ((fun lam : ℝ ↦ sInf ((sePenaltyLagrangian d lam) ''
          {p | IsFeasibleSERelaxCompact d c sUL sDL δ R p})) '' Set.Ici 0) =
        sInf ((fun p : SEPenaltyPoint d ↦ -(∑ l, p.qUL l) - (∑ k, p.qDL k)) ''
          {p | IsFeasibleSEBinaryCompact d c sUL sDL δ R p}) ∧
      (∀ lam : ℝ, ∃ pMin ∈ {p | IsFeasibleSERelaxCompact d c sUL sDL δ R p},
        IsMinOn (sePenaltyLagrangian d lam) {p | IsFeasibleSERelaxCompact d c sUL sDL δ R p}
          pMin) ∧
      (∀ pMin : ℝ → SEPenaltyPoint d,
        (∀ lam ≥ 0,
          IsFeasibleSERelaxCompact d c sUL sDL δ R (pMin lam) ∧
            IsMinOn (sePenaltyLagrangian d lam)
              {p | IsFeasibleSERelaxCompact d c sUL sDL δ R p} (pMin lam)) →
        Filter.Tendsto (fun lam ↦ modePenalty (pMin lam).x) Filter.atTop (nhds 0)) := by
  let S : Set (ιSE d → ℝ) := {v | IsFeasibleSERelaxCompact d c sUL sDL δ R (fromSEVec v)}
  let f : (ιSE d → ℝ) → ℝ := fun v ↦ -(∑ l, (fromSEVec v).qUL l) - ∑ k, (fromSEVec v).qDL k
  let C : (ιSE d → ℝ) → ℝ := fun v ↦ modePenalty (fromSEVec v).x
  have hS : IsCompact S := isCompact_isFeasibleSERelaxCompact c sUL sDL hδ
  have hf : ContinuousOn f S := continuous_seObj_fromSEVec.continuousOn
  have hC : ContinuousOn C S := continuous_modePenalty_fromSEVec.continuousOn
  have hC_nn : ∀ v ∈ S, 0 ≤ C v := fun _ hv ↦ by
    rw [Set.mem_ofPred_eq, isFeasibleSERelaxCompact_iff, isFeasibleSERelax_iff,
      isFeasibleRelaxedBase_iff] at hv
    exact modePenalty_nonneg_of_isRelaxedMode hv.1.1.1
  obtain ⟨p₀, hp₀⟩ := hFeas
  have hp₀' := (isFeasibleSEBinaryCompact_iff d c sUL sDL δ R p₀).mp hp₀
  have hFeasS : {v ∈ S | C v ≤ 0}.Nonempty :=
    ⟨toSEVec p₀, toSEVec_mem_fromSEVec hp₀'.1, by simpa only [C, fromSEVec_toSEVec] using hp₀'.2⟩
  have hImgBin : f '' {v ∈ S | C v ≤ 0} =
      (fun p : SEPenaltyPoint d ↦ -(∑ l, p.qUL l) - (∑ k, p.qDL k)) ''
        {p | IsFeasibleSEBinaryCompact d c sUL sDL δ R p} := by
    rw [show {v ∈ S | C v ≤ 0} = {v | IsFeasibleSEBinaryCompact d c sUL sDL δ R (fromSEVec v)}
      by ext v; simp [isFeasibleSEBinaryCompact_iff, S, C]]
    exact image_fromSEVec_eq (fun p ↦ -(∑ l, p.qUL l) - ∑ k, p.qDL k) _
  have hImgRel : ∀ lam : ℝ, (fun v ↦ f v + lam * C v) '' S =
      (sePenaltyLagrangian d lam) '' {p | IsFeasibleSERelaxCompact d c sUL sDL δ R p} :=
    fun lam ↦ by
      rw [show (fun v ↦ f v + lam * C v) = fun v ↦ sePenaltyLagrangian d lam (fromSEVec v)
        by ext; simp [f, C, sePenaltyLagrangian_def]]
      exact image_fromSEVec_eq (sePenaltyLagrangian d lam) _
  have hTend := Optimization.sInf_penaltyRelax_tendsto hS hf hC hC_nn hFeasS
  have hSup := Optimization.sSup_sInf_penaltyRelax_eq hS hf hC hC_nn hFeasS
  simp_rw [hImgRel, hImgBin] at hTend hSup
  refine ⟨hTend, hSup, fun lam ↦ ?_, fun pMin hpMin ↦ ?_⟩
  · obtain ⟨vMin, hvMin, hvIsMin⟩ :=
      Optimization.exists_isMinOn_penaltyRelax hS hf hC (hFeasS.mono (Set.sep_subset _ _)) lam
    exact ⟨fromSEVec vMin, hvMin, fun p hp ↦ by
      have h1 : f vMin + lam * C vMin ≤ f (toSEVec p) + lam * C (toSEVec p) :=
        hvIsMin (toSEVec_mem_fromSEVec hp)
      change sePenaltyLagrangian d lam (fromSEVec vMin) ≤ sePenaltyLagrangian d lam p
      rw [sePenaltyLagrangian_def, sePenaltyLagrangian_def]
      simpa only [f, C, fromSEVec_toSEVec] using h1⟩
  · have hvMin : ∀ lam ≥ 0, toSEVec (pMin lam) ∈ S ∧
        IsMinOn (fun v ↦ f v + lam * C v) S (toSEVec (pMin lam)) := fun lam hlam ↦
      ⟨toSEVec_mem_fromSEVec (hpMin lam hlam).1, by
        simpa only [f, C, sePenaltyLagrangian_def] using isMinOn_toSEVec (hpMin lam hlam).2⟩
    simpa only [C, fromSEVec_toSEVec] using
      Optimization.penalty_tendsto_zero_of_minimizers hS hf hC_nn hFeasS hvMin

private lemma dlSE_eq_of_theta {c : ChannelStatistics d} {x y : NAFDVariables d}
    (hv : y.varsigma = x.varsigma)
    (hmul : ∀ m k, y.theta m k * gammaDL c m k = x.theta m k * gammaDL c m k)
    (hsq : ∀ m k, (y.theta m k) ^ 2 * gammaDL c m k = (x.theta m k) ^ 2 * gammaDL c m k) :
    ∀ k, dlSE d c y k = dlSE d c x k := fun k ↦ by
  rw [dlSE_def, dlSE_def, dlSINR_def, dlSINR_def, dlSignalStrength_def, dlSignalStrength_def,
    dlInterferencePlusNoise_def, dlInterferencePlusNoise_def]
  have h1 : (∑ m, y.theta m k * gammaDL c m k) = ∑ m, x.theta m k * gammaDL c m k :=
    Finset.sum_congr rfl fun m _ ↦ hmul m k
  have h2 : (∑ k', ∑ m, (y.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k') =
      ∑ k', ∑ m, (x.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k' :=
    Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      have h := hsq m k'
      calc (y.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k'
          = c.betaDL m k * ((y.theta m k') ^ 2 * gammaDL c m k') := by ring
        _ = c.betaDL m k * ((x.theta m k') ^ 2 * gammaDL c m k') := by rw [h]
        _ = (x.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k' := by ring
  rw [h1, h2, hv]

private lemma ulSE_eq_of_terms {c : ChannelStatistics d} {x y : NAFDVariables d}
    (hv : y.varsigma = x.varsigma)
    (h1 : ∀ m l, Real.sqrt (y.b m * y.varsigma l) * y.alpha m l * gammaUL c m l =
      Real.sqrt (x.b m * x.varsigma l) * x.alpha m l * gammaUL c m l)
    (h2 : ∀ m l, y.b m * (y.alpha m l) ^ 2 * gammaUL c m l =
      x.b m * (x.alpha m l) ^ 2 * gammaUL c m l)
    (h3 : ∀ i k, (y.theta i k) ^ 2 * gammaDL c i k = (x.theta i k) ^ 2 * gammaDL c i k) :
    ∀ l, ulSE d c y l = ulSE d c x l := fun l ↦ by
  rw [ulSE_def, ulSE_def, ulSINR_def, ulSINR_def, ulSignalNum_def, ulSignalNum_def,
    ulInterferencePlusNoise_def, ulInterferencePlusNoise_def]
  have hs : (∑ m, Real.sqrt (y.b m * y.varsigma l) * y.alpha m l * gammaUL c m l) =
      ∑ m, Real.sqrt (x.b m * x.varsigma l) * x.alpha m l * gammaUL c m l :=
    Finset.sum_congr rfl fun m _ ↦ h1 m l
  have ha : (∑ m, ∑ q, y.b m * y.varsigma q * (y.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l) =
      ∑ m, ∑ q, x.b m * x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      have := h2 m l; rw [hv]; linear_combination x.varsigma q * c.betaUL m q * this
  have hb : (∑ m, ∑ i, ∑ k, y.b m * (y.theta i k) ^ 2 * (y.alpha m l) ^ 2 *
        gammaUL c m l * c.betaAP m i * gammaDL c i k) =
      ∑ m, ∑ i, ∑ k, x.b m * (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 *
        gammaUL c m l * c.betaAP m i * gammaDL c i k :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
      by linear_combination c.betaAP m i * (y.theta i k ^ 2 * gammaDL c i k) * h2 m l +
        c.betaAP m i * (x.b m * x.alpha m l ^ 2 * gammaUL c m l) * h3 i k
  rw [hs, ha, hb, Finset.sum_congr rfl (fun m _ ↦ h2 m l)]

private lemma scale_ulSINR_eq (c : ChannelStatistics d) (x : NAFDVariables d)
    {l : Fin d.numULUsers} {M : ℝ} (hM : M ≠ 0) :
    let x' : NAFDVariables d :=
      { x with alpha := fun m j ↦ if j = l then x.alpha m l / M else x.alpha m j }
    ulSINR c x' l = ulSINR c x l := by
  intro x'; have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have hnum : ulSignalNum c x' l = ulSignalNum c x l / M ^ 2 := by
    rw [ulSignalNum_def, ulSignalNum_def]
    have hs : (∑ m, Real.sqrt (x'.b m * x'.varsigma l) * x'.alpha m l * gammaUL c m l) =
        (∑ m, Real.sqrt (x.b m * x.varsigma l) * x.alpha m l * gammaUL c m l) / M := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp [x']; simp; ring
    rw [hs, div_pow]; ring
  have hden : ulInterferencePlusNoise c x' l = ulInterferencePlusNoise c x l / M ^ 2 := by
    rw [ulInterferencePlusNoise_def, ulInterferencePlusNoise_def]
    have hs1 : (∑ m, ∑ q, x'.b m * x'.varsigma q * (x'.alpha m l) ^ 2 * c.betaUL m q *
          gammaUL c m l) = (∑ m, ∑ q, x.b m * x.varsigma q * (x.alpha m l) ^ 2 *
          c.betaUL m q * gammaUL c m l) / M ^ 2 := by
      simp_rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl
        fun q _ ↦ by dsimp [x']; simp [div_pow]; ring
    have hs2 : (∑ m, ∑ i, ∑ k, x'.b m * (x'.theta i k) ^ 2 * (x'.alpha m l) ^ 2 *
          gammaUL c m l * c.betaAP m i * gammaDL c i k) = (∑ m, ∑ i, ∑ k, x.b m *
          (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 * gammaUL c m l * c.betaAP m i *
          gammaDL c i k) / M ^ 2 := by
      simp_rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl
        fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by dsimp [x']; simp [div_pow]; ring
    have hs3 : (∑ m, x'.b m * (x'.alpha m l) ^ 2 * gammaUL c m l) =
        (∑ m, x.b m * (x.alpha m l) ^ 2 * gammaUL c m l) / M ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [x']; simp [div_pow]; ring
    rw [hs1, hs2, hs3]; ring
  rw [ulSINR_def, ulSINR_def, hnum, hden, div_div_div_cancel_right₀ hM2]

private lemma ulSurrogateSE_canonical_eq {c : ChannelStatistics d} {x : NAFDVariables d}
    (hx_b : ∀ m, 0 ≤ x.b m) (hx_v : ∀ q, 0 ≤ x.varsigma q) :
    ∀ l, ulSurrogateSE d c (canonicalUplinkAux x) l = ulSE d c x l := fun l ↦ by
  have hcUL : 0 ≤ (d.numAntennas : ℝ) * c.ulMaxPower :=
    mul_nonneg (Nat.cast_nonneg _) c.ulMaxPower_pos.le
  rw [ulSurrogateSE_def, ulSE_def, ulSINR_def]
  have hn : (ulSurrogateNum c (canonicalUplinkAux x) l) ^ 2 = ulSignalNum c x l := by
    simp only [ulSurrogateNum_def, canonicalUplinkAux_omegaTilde, ulSignalNum_def, mul_pow,
      Real.sq_sqrt hcUL]
  have hd : ulSurrogateDenom c (canonicalUplinkAux x) l = ulInterferencePlusNoise c x l := by
    simp only [ulSurrogateDenom_def, canonicalUplinkAux_omegaHat, canonicalUplinkAux_etaHat,
      canonicalUplinkAux_alphaHat, ulInterferencePlusNoise_def]
    have hs1 : (∑ m, ∑ q, (Real.sqrt (x.b m * x.varsigma q) * x.alpha m l) ^ 2 *
          c.betaUL m q * gammaUL c m l) =
        ∑ m, ∑ q, x.b m * x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l :=
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (hx_b m) (hx_v q))]
    have hs2 : (∑ m, ∑ i, ∑ k, x.b m * (x.alpha m l) ^ 2 * (x.theta i k) ^ 2 *
          c.betaAP m i * gammaUL c m l * gammaDL c i k) =
        ∑ m, ∑ i, ∑ k, x.b m * (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 *
          gammaUL c m l * c.betaAP m i * gammaDL c i k :=
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hs1, hs2]
  rw [hn, hd]

private lemma ulSE_le_abs_alpha {c : ChannelStatistics d} {x : NAFDVariables d}
    (hx_b : ∀ m, 0 ≤ x.b m) (hx_v : ∀ q, 0 ≤ x.varsigma q) (l : Fin d.numULUsers) :
    let xAbs : NAFDVariables d := { x with alpha := fun m l ↦ |x.alpha m l| }
    ulSE d c x l ≤ ulSE d c xAbs l := by
  intro xAbs
  have hcUL : 0 ≤ (d.numAntennas : ℝ) * c.ulMaxPower :=
    mul_nonneg (Nat.cast_nonneg _) c.ulMaxPower_pos.le
  have hden_eq : ulInterferencePlusNoise c xAbs l = ulInterferencePlusNoise c x l := by
    simp only [ulInterferencePlusNoise_def, xAbs, sq_abs]
  have hden_nn := ulInterferencePlusNoise_nonneg_of c (x := xAbs) hx_b hx_v l
  rw [ulSE_def, ulSE_def]; refine mul_le_mul_of_nonneg_left (logb_two_one_add_le
    (by rw [ulSINR_def, ← hden_eq, ulSignalNum_def]; exact div_nonneg (mul_nonneg hcUL
      (sq_nonneg _)) hden_nn) ?_) (prelogFactor_pos d).le
  rw [ulSINR_def, ulSINR_def, ulSignalNum_def, ulSignalNum_def, ← hden_eq]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hcUL) hden_nn
  have habs : |∑ m, Real.sqrt (x.b m * x.varsigma l) * x.alpha m l * gammaUL c m l| ≤
      ∑ m, Real.sqrt (xAbs.b m * xAbs.varsigma l) * xAbs.alpha m l * gammaUL c m l :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun m _ ↦ by
      dsimp [xAbs]; rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (gammaUL_nonneg c m l)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs] at hsq

private lemma canonical_aux_feas_of_nonneg {c : ChannelStatistics d} {x : NAFDVariables d}
    (hb : ∀ m, 0 ≤ x.b m) (hv : ∀ q, 0 ≤ x.varsigma q) (ha : ∀ m l, 0 ≤ x.alpha m l) :
    IsNonnegAux (canonicalUplinkAux x) ∧ IsUplinkAuxFeasible x (canonicalUplinkAux x) ∧
      ∀ l, ulSurrogateSE d c (canonicalUplinkAux x) l = ulSE d c x l :=
  ⟨(isNonnegAux_iff _).mpr ⟨fun _ _ ↦ by simp [Real.sqrt_nonneg],
    fun _ _ ↦ by simp [Real.sqrt_nonneg],
    fun m l ↦ by simp [mul_nonneg (Real.sqrt_nonneg _) (ha m l)],
    fun m l _ ↦ by simp [mul_nonneg (Real.sqrt_nonneg _) (ha m l)],
    fun _ _ ↦ by simp [sq_nonneg],
    fun m _ ↦ by simp [mul_nonneg (hb m) (sq_nonneg _)],
    fun _ _ ↦ by simp [sq_nonneg],
    fun m _ _ _ ↦ by simp [mul_nonneg (mul_nonneg (hb m) (sq_nonneg _)) (sq_nonneg _)]⟩,
   (isUplinkAuxFeasible_iff _ _).mpr
    ⟨fun m l ↦ by simp [(Real.sq_sqrt (mul_nonneg (hb m) (hv l))).le],
     fun m q ↦ by simp [(Real.sq_sqrt (mul_nonneg (hb m) (hv q))).ge],
     fun _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
     fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩,
   ulSurrogateSE_canonical_eq hb hv⟩

private lemma bddBelow_seBinary_obj (c : ChannelStatistics d) (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) :
    BddBelow ((fun p : SEPenaltyPoint d ↦ -(∑ l, p.qUL l) - (∑ k, p.qDL k)) ''
      {p | IsFeasibleSEBinary d c sUL sDL p}) := by
  obtain ⟨B, hB⟩ := bddBelow_sePenaltyLagrangian_isFeasibleSERelax
    (d := d) (c := c) (sUL := sUL) (sDL := sDL) (lam := 0) le_rfl
  refine ⟨B, ?_⟩; rintro _ ⟨p, hp, rfl⟩
  have h1 := hB ⟨p, ((isFeasibleSEBinary_iff _ _ _ _ _).mp hp).1, rfl⟩
  rwa [sePenaltyLagrangian_def, zero_mul, add_zero] at h1

/-- Exact equivalence between `\eqref{P:SE}` and the compactified active-noise binary program
`IsFeasibleSEBinaryCompact` under active uplink QoS constraints `∀ l, 0 < sUL l`. -/
theorem optimalValue_seBinaryCompact_eq {c : ChannelStatistics d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ}
    (hsUL : ∀ l, 0 < sUL l) (hFeas : ∃ x, IsFeasibleSE d c sUL sDL x) :
    ∃ δ₀ > 0, ∃ R₀ ≥ 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ R ≥ R₀,
      sInf ((fun p : SEPenaltyPoint d ↦ -(∑ l, p.qUL l) - (∑ k, p.qDL k)) ''
        {p | IsFeasibleSEBinaryCompact d c sUL sDL δ R p}) =
        -sSup ((sumSE d c) '' {x | IsFeasibleSE d c sUL sDL x}) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hFeas
  let nzUL : Finset (Fin d.numAPs × Fin d.numULUsers) :=
    Finset.univ.filter fun p ↦ 0 < gammaUL c p.1 p.2
  have hnzUL : nzUL.Nonempty := by
    by_contra hEmpty; rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hg0 : ∀ m l, gammaUL c m l = 0 := fun m l ↦ by
      have hm : (m, l) ∉ nzUL := by rw [hEmpty]; simp
      simp only [nzUL, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
      exact le_antisymm hm (gammaUL_nonneg c m l)
    let l₀ : Fin d.numULUsers := ⟨0, d.numULUsers_pos⟩
    have hle := ((isFeasibleSE_iff _ _ _ _ _).mp hx₀).2.2.1 l₀
    have hul0 : ulSE d c x₀ l₀ = 0 := by
      simp [ulSE_def, ulSINR_def, ulSignalNum_def, hg0, Real.logb_one]
    linarith [hsUL l₀]
  obtain ⟨pMin, hpMin, hpMin_le⟩ := Finset.exists_min_image nzUL (fun p ↦ gammaUL c p.1 p.2) hnzUL
  let δ₀ : ℝ := gammaUL c pMin.1 pMin.2
  have hδ₀ : 0 < δ₀ := (Finset.mem_filter.mp hpMin).2
  let Mtheta : ℝ := Finset.univ.sup' ⟨(⟨0, d.numAPs_pos⟩, ⟨0, d.numDLUsers_pos⟩),
    Finset.mem_univ _⟩ (fun p : Fin d.numAPs × Fin d.numDLUsers ↦
      if gammaDL c p.1 p.2 = 0 then 0
      else Real.sqrt (1 / ((d.numAntennas : ℝ) * gammaDL c p.1 p.2)))
  let R₀ : ℝ := max 1 (max Mtheta (Mtheta ^ 2))
  have hNpos : (0 : ℝ) < (d.numAntennas : ℝ) := Nat.cast_pos.mpr d.numAntennas_pos
  have hBddBin := bddBelow_seBinary_obj c sUL sDL
  refine ⟨δ₀, hδ₀, R₀, le_trans zero_le_one (le_max_left _ _), fun δ hδ R hR ↦ ?_⟩
  have hCompactLift : ∀ x, IsFeasibleSE d c sUL sDL x →
      ∃ p : SEPenaltyPoint d, IsFeasibleSEBinaryCompact d c sUL sDL δ R p ∧
        -(∑ l, p.qUL l) - (∑ k, p.qDL k) ≤ -sumSE d c x := by
    intro x hx; obtain ⟨hbin0, hbase0, hqU0, hqD0⟩ := (isFeasibleSE_iff _ _ _ _ _).mp hx
    rw [isFeasibleBase_iff] at hbase0; rw [isBinaryMode_iff] at hbin0
    let xT : NAFDVariables d :=
      { x with
        theta := fun m k ↦ if gammaDL c m k = 0 then 0 else x.theta m k
        alpha := fun m l ↦ if x.b m = 0 ∨ gammaUL c m l = 0 then 0 else x.alpha m l }
    have hxT_theta_le_M : ∀ m k, xT.theta m k ≤ Mtheta := fun m k ↦ by
      refine le_trans ?_ (Finset.le_sup' (f := fun p : Fin d.numAPs × Fin d.numDLUsers ↦
        if gammaDL c p.1 p.2 = 0 then 0
        else Real.sqrt (1 / ((d.numAntennas : ℝ) * gammaDL c p.1 p.2))) (Finset.mem_univ (m, k)))
      dsimp [xT]; split_ifs with hg
      · exact le_rfl
      · have hg_pos : 0 < gammaDL c m k := lt_of_le_of_ne (gammaDL_nonneg c m k) (Ne.symm hg)
        have hsum_le := (Finset.single_le_sum (fun k' _ ↦ mul_nonneg (gammaDL_nonneg c m k')
          (sq_nonneg (x.theta m k'))) (Finset.mem_univ k)).trans (hbase0.2.2.2.1 m)
        have hsq : (x.theta m k) ^ 2 ≤ 1 / ((d.numAntennas : ℝ) * gammaDL c m k) := by
          rw [le_div_iff₀ (mul_pos hNpos hg_pos)]
          have hmul := mul_le_mul_of_nonneg_left hsum_le hNpos.le
          rw [mul_one_div_cancel hNpos.ne'] at hmul; linarith
        exact Real.le_sqrt_of_sq_le hsq
    have hxT_theta_nn : ∀ m k, 0 ≤ xT.theta m k := fun m k ↦ by
      dsimp [xT]; split_ifs <;> [exact le_rfl; exact hbase0.2.1 m k]
    have hxT_dl : ∀ k, dlSE d c xT k = dlSE d c x k := dlSE_eq_of_theta rfl
      (fun m k ↦ by dsimp [xT]; split_ifs with hg <;> simp [hg])
      (fun m k ↦ by dsimp [xT]; split_ifs with hg <;> simp [hg])
    have hxT_ul : ∀ l, ulSE d c xT l = ulSE d c x l := ulSE_eq_of_terms rfl
      (fun m l ↦ by dsimp [xT]; split_ifs with h0 <;> [rcases h0 with h | h <;> simp [h]; rfl])
      (fun m l ↦ by dsimp [xT]; split_ifs with h0 <;> [rcases h0 with h | h <;> simp [h]; rfl])
      (fun i k ↦ by dsimp [xT]; split_ifs with hg <;> simp [hg])
    have hxT_sig_pos : ∀ l, ∃ m, xT.alpha m l ≠ 0 := fun l ↦ by
      by_contra hAll; push Not at hAll
      have hul0 : ulSE d c xT l = 0 := by
        simp [ulSE_def, ulSINR_def, ulSignalNum_def, hAll, Real.logb_one]
      have hle := hqU0 l; rw [← hxT_ul l, hul0] at hle; linarith [hsUL l]
    let maxIdx : Fin d.numULUsers → Fin d.numAPs := fun l ↦
      (Finset.exists_max_image (Finset.univ.filter fun m ↦ xT.alpha m l ≠ 0)
        (fun m ↦ |xT.alpha m l|) (let ⟨m, hm⟩ := hxT_sig_pos l
          ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩)).choose
    have hmaxSpec : ∀ l, xT.alpha (maxIdx l) l ≠ 0 ∧
        ∀ m, xT.alpha m l ≠ 0 → |xT.alpha m l| ≤ |xT.alpha (maxIdx l) l| := fun l ↦ by
      have hsp := (Finset.exists_max_image (Finset.univ.filter fun m ↦ xT.alpha m l ≠ 0)
        (fun m ↦ |xT.alpha m l|) (let ⟨m, hm⟩ := hxT_sig_pos l
          ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩)).choose_spec
      exact ⟨(Finset.mem_filter.mp hsp.1).2,
        fun m hm ↦ hsp.2 m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)⟩
    let Mscale : Fin d.numULUsers → ℝ := fun l ↦ |xT.alpha (maxIdx l) l|
    have hM_pos : ∀ l, 0 < Mscale l := fun l ↦ abs_pos.mpr (hmaxSpec l).1
    let xS : NAFDVariables d := { xT with alpha := fun m l ↦ xT.alpha m l / Mscale l }
    have hxS_alpha_le : ∀ m l, |xS.alpha m l| ≤ 1 := fun m l ↦ by
      dsimp [xS, Mscale]; by_cases ha0 : xT.alpha m l = 0
      · simp [ha0]
      · rw [abs_div, abs_abs, div_le_one (hM_pos l)]; exact (hmaxSpec l).2 m ha0
    have hxS_dl : ∀ k, dlSE d c xS k = dlSE d c x k := fun k ↦
      (dlSE_eq_of_theta (x := xT) (y := xS) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) k).trans (hxT_dl k)
    have hxS_ul : ∀ l, ulSE d c xS l = ulSE d c x l := fun l ↦ by
      have hstep : ulSINR c xS l = ulSINR c xT l := by
        let x1 : NAFDVariables d :=
          { xT with alpha := fun m j ↦ if j = l then xT.alpha m l / Mscale l else xT.alpha m j }
        exact (by simp only [ulSINR_def, ulSignalNum_def, ulInterferencePlusNoise_def, xS, x1,
          ↓reduceIte] : ulSINR c xS l = ulSINR c x1 l).trans
          (scale_ulSINR_eq c xT (hM_pos l).ne')
      rw [ulSE_def, hstep, ← ulSE_def, hxT_ul l]
    let xAbs : NAFDVariables d := { xS with alpha := fun m l ↦ |xS.alpha m l| }
    have hbinAbs : IsBinaryMode xAbs := (isBinaryMode_iff _).mpr hbin0
    have hbaseAbs : IsFeasibleBase c xAbs := (isFeasibleBase_iff c xAbs).mpr
      ⟨hbase0.1, hxT_theta_nn,
        fun m ha0 k ↦ by dsimp [xAbs, xS, xT]; split_ifs <;> [rfl; exact hbase0.2.2.1 m ha0 k],
        fun m ↦ le_trans (Finset.sum_le_sum fun k _ ↦ by
          dsimp [xAbs, xS, xT]; split_ifs
          · rw [sq, zero_mul, mul_zero]; exact mul_nonneg (gammaDL_nonneg c m k) (sq_nonneg _)
          · exact le_rfl) (hbase0.2.2.2.1 m),
        hbase0.2.2.2.2.1, fun m l ↦ by
          have h1 : |xAbs.alpha m l| ≤ 1 := by simpa [xAbs] using hxS_alpha_le m l
          nlinarith [abs_nonneg (xAbs.alpha m l)]⟩
    have hrelAbs := isBinaryMode_isRelaxedMode hbinAbs
    have hbm_abs : ∀ m, 0 ≤ xAbs.b m := fun m ↦ ((isRelaxedMode_iff xAbs).mp hrelAbs m).2.1
    have hvar_abs : ∀ q, 0 ≤ xAbs.varsigma q := fun q ↦
      (((isFeasibleBase_iff _ _).mp hbaseAbs).2.2.2.2.1 q).1
    have hul_le : ∀ l, ulSE d c xS l ≤ ulSE d c xAbs l := fun l ↦
      ulSE_le_abs_alpha (x := xS) hbm_abs hvar_abs l
    obtain ⟨haux_nn, haux_feas, hsurr_eq⟩ :=
      canonical_aux_feas_of_nonneg (c := c) hbm_abs hvar_abs (fun _ _ ↦ abs_nonneg _)
    have hdl_eq : ∀ k, dlSE d c xAbs k = dlSE d c x k := fun k ↦
      (dlSE_eq_of_theta (x := xS) (y := xAbs) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) k).trans
        (hxS_dl k)
    let p : SEPenaltyPoint d := ⟨xAbs, ulSE d c xAbs, dlSE d c xAbs, canonicalUplinkAux xAbs⟩
    have hpSer : IsFeasibleSERelax d c sUL sDL p := (isFeasibleSERelax_iff _ _ _ _ _).mpr
      ⟨isFeasibleBase_to_isFeasibleRelaxedBase hbinAbs hbaseAbs, haux_nn, haux_feas,
        fun l ↦ (hsurr_eq l).ge, fun l ↦ (hqU0 l).trans ((hxS_ul l).symm.le.trans (hul_le l)),
        fun _ ↦ le_rfl, fun k ↦ (hqD0 k).trans_eq (hdl_eq k).symm⟩
    have hpDen : ∀ l, δ ≤ ulSurrogateDenom c p.aux l := fun l ↦ by
      let m₀ := maxIdx l; have hnz : xT.alpha m₀ l ≠ 0 := (hmaxSpec l).1
      have hnot0 : ¬ (x.b m₀ = 0 ∨ gammaUL c m₀ l = 0) :=
        fun h ↦ hnz (by dsimp [xT]; simp only [h, ↓reduceIte])
      push Not at hnot0
      have hb1 : xAbs.b m₀ = 1 := (hbin0 m₀).2.resolve_left hnot0.1
      have hal1 : xAbs.alpha m₀ l = 1 := by
        dsimp [xAbs, xS, Mscale]; rw [abs_div, abs_abs, div_self (abs_pos.mpr hnz).ne']
      have hg_pos : 0 < gammaUL c m₀ l :=
        lt_of_le_of_ne (gammaUL_nonneg c m₀ l) (Ne.symm hnot0.2)
      have hδ_le : δ ≤ gammaUL c m₀ l :=
        hδ.2.le.trans (hpMin_le (m₀, l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_pos⟩))
      refine hδ_le.trans (le_trans (le_of_eq (by rw [hb1, hal1]; ring))
        ((Finset.single_le_sum (f := fun m ↦ xAbs.b m * (xAbs.alpha m l) ^ 2 * gammaUL c m l)
          (fun m _ ↦ mul_nonneg (mul_nonneg (hbm_abs m) (sq_nonneg _)) (gammaUL_nonneg c m l))
          (Finset.mem_univ m₀)).trans ?_))
      dsimp [p]; simp only [ulSurrogateDenom_def, canonicalUplinkAux_omegaHat,
        canonicalUplinkAux_etaHat, canonicalUplinkAux_alphaHat]
      have ha1 : 0 ≤ c.ulMaxPower * ∑ m, ∑ q,
          (Real.sqrt (xAbs.b m * xAbs.varsigma q) * xAbs.alpha m l) ^ 2 *
            c.betaUL m q * gammaUL c m l := mul_nonneg c.ulMaxPower_pos.le (Finset.sum_nonneg
        fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
          (c.betaUL_nonneg _ _)) (gammaUL_nonneg c _ l))
      have ha2 : 0 ≤ c.dlMaxPower * (d.numAntennas : ℝ) * ∑ m, ∑ i, ∑ k,
          xAbs.b m * (xAbs.alpha m l) ^ 2 * (xAbs.theta i k) ^ 2 *
            c.betaAP m i * gammaUL c m l * gammaDL c i k :=
        mul_nonneg (mul_nonneg c.dlMaxPower_pos.le hNpos.le) (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (hbm_abs _) (sq_nonneg _)) (sq_nonneg _))
              (c.betaAP_nonneg _ _)) (gammaUL_nonneg c _ l)) (gammaDL_nonneg c _ _))
      exact le_add_of_nonneg_left (add_nonneg ha1 ha2)
    have hR1 : 1 ≤ R := (le_max_left 1 _).trans hR
    have hpBox : IsCompactAuxBox R p := (isCompactAuxBox_iff R p).mpr <| by
      have hthR : ∀ m k, xAbs.theta m k ≤ R := fun m k ↦
        (hxT_theta_le_M m k).trans ((le_max_left _ _).trans ((le_max_right 1 _).trans hR))
      have hb1 : ∀ m, xAbs.b m ≤ 1 := fun m ↦ ((isRelaxedMode_iff _).mp hrelAbs m).2.2
      have hv1 : ∀ q, xAbs.varsigma q ≤ 1 := fun q ↦
        (((isFeasibleBase_iff _ _).mp hbaseAbs).2.2.2.2.1 q).2
      have hal_nn : ∀ m l, 0 ≤ xAbs.alpha m l := fun _ _ ↦ abs_nonneg _
      have hal_le1 : ∀ m l, xAbs.alpha m l ≤ 1 := fun m l ↦ by
        have h := hxS_alpha_le m l; dsimp [xAbs]; exact h
      have hom1 : ∀ m q, Real.sqrt (xAbs.b m * xAbs.varsigma q) ≤ 1 := fun m q ↦
        Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [hbm_abs m, hvar_abs q, hb1 m, hv1 q]⟩
      have hsq_al : ∀ m l, (xAbs.alpha m l) ^ 2 ≤ 1 := fun m l ↦ by
        nlinarith [hal_nn m l, hal_le1 m l]
      have hth_sq_le : ∀ m k, (xAbs.theta m k) ^ 2 ≤ R := fun m k ↦
        (pow_le_pow_left₀ (hxT_theta_nn m k) (hxT_theta_le_M m k) 2).trans
          ((le_max_right _ _).trans ((le_max_right 1 _).trans hR))
      exact ⟨hthR,
        fun m q ↦ by simp only [p, canonicalUplinkAux_omegaBar]; exact (hom1 m q).trans hR1,
        fun m l q ↦ by
          simp only [p, canonicalUplinkAux_omegaHat]
          exact ((mul_le_mul (hom1 m q) (hal_le1 m l) (hal_nn m l) zero_le_one).trans_eq
            (one_mul 1)).trans hR1,
        fun m l ↦ by simp only [p, canonicalUplinkAux_alphaTilde]; exact (hsq_al m l).trans hR1,
        fun m l ↦ by
          simp only [p, canonicalUplinkAux_alphaHat]
          exact ((mul_le_mul (hb1 m) (hsq_al m l) (sq_nonneg _) zero_le_one).trans_eq
            (one_mul 1)).trans hR1,
        fun i k ↦ by simp only [p, canonicalUplinkAux_etaBar]; exact hth_sq_le i k,
        fun m i l k ↦ by
          simp only [p, canonicalUplinkAux_etaHat]
          exact (mul_le_of_le_one_left (sq_nonneg _) ((mul_le_mul (hb1 m) (hsq_al m l)
            (sq_nonneg _) zero_le_one).trans_eq (one_mul 1))).trans (hth_sq_le i k)⟩
    refine ⟨p, (isFeasibleSEBinaryCompact_iff _ _ _ _ _ _ _).mpr
      ⟨(isFeasibleSERelaxCompact_iff _ _ _ _ _ _ _).mpr ⟨hpSer, hpDen, hpBox⟩,
        (modePenalty_nonpos_iff_isBinaryMode hrelAbs).mpr hbinAbs⟩, ?_⟩
    have hsDL : ∑ k, dlSE d c xAbs k = ∑ k, dlSE d c x k :=
      Finset.sum_congr rfl fun k _ ↦ hdl_eq k
    have hsUL : ∑ l, ulSE d c x l ≤ ∑ l, ulSE d c xAbs l := Finset.sum_le_sum fun l _ ↦
      (hxS_ul l).symm.le.trans (hul_le l)
    dsimp [p]; rw [sumSE_def]; linarith
  obtain ⟨p₀, hp₀, _⟩ := hCompactLift x₀ hx₀
  have hp₀' := (isFeasibleSEBinaryCompact_iff _ _ _ _ _ _ _).mp hp₀
  have hp₀'' := (isFeasibleSERelaxCompact_iff _ _ _ _ _ _ _).mp hp₀'.1
  have hBddBinC : BddBelow ((fun p : SEPenaltyPoint d ↦ -(∑ l, p.qUL l) - (∑ k, p.qDL k)) ''
      {p | IsFeasibleSEBinaryCompact d c sUL sDL δ R p}) :=
    hBddBin.mono (Set.image_mono fun _ hp ↦
      let h := (isFeasibleSEBinaryCompact_iff _ _ _ _ _ _ _).mp hp
      (isFeasibleSEBinary_iff _ _ _ _ _).mpr
        ⟨((isFeasibleSERelaxCompact_iff _ _ _ _ _ _ _).mp h.1).1, h.2⟩)
  have hEqBin : sInf ((fun p : SEPenaltyPoint d ↦ -(∑ l, p.qUL l) - (∑ k, p.qDL k)) ''
      {p | IsFeasibleSEBinaryCompact d c sUL sDL δ R p}) =
      sInf ((fun p : SEPenaltyPoint d ↦ -(∑ l, p.qUL l) - (∑ k, p.qDL k)) ''
        {p | IsFeasibleSEBinary d c sUL sDL p}) := by
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨p₀, hp₀, rfl⟩⟩ fun _ ⟨p, hp, hy⟩ ↦ by
      have hp' := (isFeasibleSEBinaryCompact_iff _ _ _ _ _ _ _).mp hp
      have hp'' := (isFeasibleSERelaxCompact_iff _ _ _ _ _ _ _).mp hp'.1
      exact hy ▸ csInf_le hBddBin
        ⟨p, (isFeasibleSEBinary_iff _ _ _ _ _).mpr ⟨hp''.1, hp'.2⟩, rfl⟩)
    refine le_csInf ⟨_, ⟨p₀, (isFeasibleSEBinary_iff _ _ _ _ _).mpr
      ⟨hp₀''.1, hp₀'.2⟩, rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩; have hpB := (isFeasibleSEBinary_iff _ _ _ _ _).mp hp
    have hpR := (isFeasibleSERelax_iff _ _ _ _ _).mp hpB.1
    obtain ⟨xPos, hxPos, _, _, hpen_eq, _, hdl_eq, hul_le⟩ :=
      exists_nonneg_alpha_lift_of_isFeasibleSERelax hpB.1
    have hxPos' := (isFeasibleRelaxedBase_iff _ _).mp hxPos
    have hbinPos := (modePenalty_nonpos_iff_isBinaryMode hxPos'.1).mp (hpen_eq.trans_le hpB.2)
    let xClean : NAFDVariables d :=
      { xPos with theta := fun m k ↦ if xPos.a m = 0 then 0 else xPos.theta m k }
    have hth_eq0 : ∀ m k, xPos.a m = 0 → gammaDL c m k * (xPos.theta m k) ^ 2 = 0 :=
      fun m k ha0 ↦ by
        have hle := hxPos'.2.2.2.1 m k; rw [ha0] at hle
        nlinarith [mul_nonneg (gammaDL_nonneg c m k) (sq_nonneg (xPos.theta m k))]
    have hth_mul : ∀ m k, xClean.theta m k * gammaDL c m k = xPos.theta m k * gammaDL c m k :=
      fun m k ↦ by
        dsimp [xClean]; split_ifs with ha0
        · rcases mul_eq_zero.mp (hth_eq0 m k ha0) with hg | hs
          · simp [hg]
          · simp [sq_eq_zero_iff.mp hs]
        · rfl
    have hth_sq : ∀ m k, (xClean.theta m k) ^ 2 * gammaDL c m k =
        (xPos.theta m k) ^ 2 * gammaDL c m k := fun m k ↦ by
      dsimp [xClean]; split_ifs with ha0
      · rw [sq, zero_mul, zero_mul, mul_comm, hth_eq0 m k ha0]
      · rfl
    have hdlC : ∀ k, dlSE d c xClean k = dlSE d c xPos k := dlSE_eq_of_theta rfl hth_mul hth_sq
    have hulC : ∀ l, ulSE d c xClean l = ulSE d c xPos l :=
      ulSE_eq_of_terms rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hth_sq
    have hbinClean : IsBinaryMode xClean :=
      (isBinaryMode_iff _).mpr fun m ↦ ((isBinaryMode_iff _).mp hbinPos m)
    have hbaseClean : IsFeasibleBase c xClean := (isFeasibleBase_iff c xClean).mpr
      ⟨hxPos'.2.1,
        fun m k ↦ by dsimp [xClean]; split_ifs <;> [exact le_rfl; exact hxPos'.2.2.1 m k],
        fun m ha0 k ↦ by have ha0' : xPos.a m = 0 := ha0; simp only [xClean, ha0', ↓reduceIte],
        fun m ↦ le_trans (Finset.sum_le_sum fun k _ ↦ by
          dsimp [xClean]; split_ifs
          · rw [sq, zero_mul, mul_zero]; exact mul_nonneg (gammaDL_nonneg c m k) (sq_nonneg _)
          · exact le_rfl) (hxPos'.2.2.2.2.1 m), hxPos'.2.2.2.2.2.1, hxPos'.2.2.2.2.2.2⟩
    have hxClean : IsFeasibleSE d c sUL sDL xClean := (isFeasibleSE_iff _ _ _ _ _).mpr
      ⟨hbinClean, hbaseClean,
        fun l ↦ (hpR.2.2.2.2.1 l).trans ((hpR.2.2.2.1 l).trans ((hul_le l).trans_eq
          (hulC l).symm)),
        fun k ↦ (hpR.2.2.2.2.2.2 k).trans ((hpR.2.2.2.2.2.1 k).trans_eq
          ((hdl_eq k).symm.trans (hdlC k).symm))⟩
    obtain ⟨pC, hpC, hpC_le⟩ := hCompactLift xClean hxClean
    have hp_le_clean : -sumSE d c xClean ≤ -(∑ l, p.qUL l) - ∑ k, p.qDL k := by
      rw [sumSE_def]
      have hsUL : ∑ l, p.qUL l ≤ ∑ l, ulSE d c xClean l := Finset.sum_le_sum fun l _ ↦
        (hpR.2.2.2.1 l).trans ((hul_le l).trans_eq (hulC l).symm)
      have hsDL : ∑ k, p.qDL k ≤ ∑ k, dlSE d c xClean k := Finset.sum_le_sum fun k _ ↦
        (hpR.2.2.2.2.2.1 k).trans_eq ((hdl_eq k).symm.trans (hdlC k).symm)
      linarith
    exact (csInf_le hBddBinC ⟨pC, hpC, rfl⟩).trans (hpC_le.trans hp_le_clean)
  exact hEqBin.trans (optimalValue_equivalence_SE ⟨x₀, hx₀⟩).2

end CompactnessAndDuality

end

end Papers.arxiv_2304_07161

