module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, and Michail Matthaiou, "Network-Assisted
Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies", arXiv:2304.07161 (v1),
https://arxiv.org/abs/2304.07161. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2304_07161.EnergyEfficiency
public import Papers.arxiv_2304_07161.SpectralEfficiencySCA

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy Efficiency SCA Minorants, Algorithm 2, and Remark 2

Formalizes Section IV-B2 of Mohammadi, Vu, Ngo, and Matthaiou (`arXiv:2304.07161v1`,
`ArXiv.tex`): `\eqref{tphat:convex}` discrepancy and repaired
majorant, SCA feasibility, convexity, Algorithm 2 descent and convergence, Fritz-John
stationarity, Remark 2 QoS-slack initialization, and exact constraint counts.
-/

public section

namespace Papers.arxiv_2304_07161

open Filter Optimization Topology

noncomputable section

/-! ### 1. `\eqref{tphat:convex}` Discrepancy and Repaired Majorant -/

section TphatDiscrepancy

/-- Self-consistency of `repairedTphatConvex` at the anchor point. -/
theorem repairedTphatConvex_self {d : CellFreeDimensions} (p0 : EEPenaltyPoint d) :
    repairedTphatConvex d p0 p0 ↔
      p0.t * p0.pHat ≤ d.bandwidth * (∑ l, p0.se.qUL l) + d.bandwidth * (∑ k, p0.se.qDL k) := by
  rw [repairedTphatConvex_iff, quadProdMajorant_self]

/-- `repairedTphatConvex` implies the bilinear constraint `\eqref{tphat}` at `p`. -/
theorem repairedTphatConvex_imp_tphat {d : CellFreeDimensions} {p0 p : EEPenaltyPoint d}
    (h : repairedTphatConvex d p0 p) :
    p.t * p.pHat ≤ d.bandwidth * (∑ l, p.se.qUL l) + d.bandwidth * (∑ k, p.se.qDL k) := by
  rw [repairedTphatConvex_iff] at h
  exact (mul_le_quadProdMajorant p0.t p0.pHat p.t p.pHat).trans h

/-- Counterexample showing printed `\eqref{tphat:convex}` (omitting `B` before `\sum_k q_{\dl,k}`)
rejects a genuine interior binary feasible point with `d.bandwidth = 2`. -/
theorem exists_printedTphatConvex_failure :
    ∃ (d : CellFreeDimensions) (c : ChannelStatistics d) (cp : CircuitPowerRates d)
      (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) (p0 : EEPenaltyPoint d),
      d.bandwidth = 2 ∧ 0 < effectiveCircuitPowerFloor d cp ∧
        IsFeasibleEEBinary d c cp sUL sDL p0 ∧
        repairedTphatConvex d p0 p0 ∧ ¬ printedTphatConvex d p0 p0 := by
  let d : CellFreeDimensions := ⟨2, 1, 1, 1, 4, 2, 2, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let c : ChannelStatistics d := ⟨1, 1, 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1,
    fun m i ↦ if m = i then 0 else 1, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ zero_le_one, fun _ _ ↦ zero_le_one, fun _ _ ↦ zero_le_one,
    fun m i ↦ by split_ifs <;> norm_num, fun m ↦ by simp⟩
  let cp : CircuitPowerRates d := ⟨fun _ ↦ 1, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ ↦ le_rfl, zero_lt_one, le_rfl,
    fun _ ↦ zero_le_one, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one,
    fun _ ↦ zero_le_one, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one⟩
  let x0 : NAFDVariables d :=
    { a := fun m ↦ if m = 0 then 1 else 0, b := fun m ↦ if m = 0 then 0 else 1
      theta := fun m _ ↦ if m = 0 then 1 / 2 else 0, varsigma := fun _ ↦ 1 / 2
      alpha := fun m _ ↦ if m = 1 then 1 / 2 else 0 }
  let sUL := fun l ↦ ulSE d c x0 l / 2; let sDL := fun k ↦ dlSE d c x0 k / 2
  let p0 := canonicalEEPenaltyPoint d c cp x0
  have hFloor : 0 < effectiveCircuitPowerFloor d cp := by
    simp only [effectiveCircuitPowerFloor_def, fixedUEPower_def, cp, d, Fin.sum_univ_one,
      Fin.sum_univ_two]; norm_num
  have hbase : IsFeasibleBase c x0 := (isFeasibleBase_iff c x0).mpr
    ⟨fun m ↦ by fin_cases m <;> norm_num [x0], fun m _ ↦ by fin_cases m <;> norm_num [x0],
      fun m ha _ ↦ by fin_cases m <;> simp_all [x0], fun m ↦ by
        have hg := (gammaDL_le_betaDL c m 0).trans_eq rfl; have hg_nn := gammaDL_nonneg c m 0
        simp only [Fin.sum_univ_one, x0, d, Nat.cast_one, one_div, inv_one]
        split_ifs <;> nlinarith,
      fun _ ↦ ⟨by norm_num [x0], by norm_num [x0]⟩, fun m _ ↦ by fin_cases m <;> norm_num [x0]⟩
  have hv0 : ∀ l, 0 ≤ x0.varsigma l := fun _ ↦ by norm_num [x0]
  have hee : IsFeasibleEE d c sUL sDL x0 := (isFeasibleEE_iff d c sUL sDL x0).mpr
    ((isFeasibleSE_iff d c sUL sDL x0).mpr ⟨(isBinaryMode_iff x0).mpr fun m ↦ by
        fin_cases m <;> simp [x0], hbase,
      fun l ↦ by
        dsimp [sUL]; linarith [ulSE_nonneg c (fun m ↦ by fin_cases m <;> norm_num [x0]) hv0 l],
      fun k ↦ by dsimp [sDL]; linarith [dlSE_nonneg c hv0 k]⟩)
  have hp0_bin := (canonicalEEPenaltyPoint_isFeasibleEEBinary cp hee hFloor).1
  have hp0_rel := (isFeasibleEERelax_iff d c cp sUL sDL p0).mp
    ((isFeasibleEEBinary_iff d c cp sUL sDL p0).mp hp0_bin).1
  have hdl_pos : 0 < p0.se.qDL 0 := by
    simp only [p0, canonicalEEPenaltyPoint_se, dlSE_def, dlSINR_def]
    have hg0 : 0 < gammaDL c 0 0 := gammaDL_pos_of_pos c 0 0 (by simp [c])
    let xA : NAFDVariables d := { x0 with alpha := fun m l ↦ |x0.alpha m l| }
    have hsig : 0 < dlSignalStrength c xA 0 := by
      rw [dlSignalStrength_def, Fin.sum_univ_two]
      have h10 : (1 : Fin d.numAPs) ≠ 0 := by decide
      simp only [xA, d, c, x0, Nat.cast_one, Real.sqrt_one, one_mul, ↓reduceIte, h10, zero_mul,
        add_zero]; positivity
    exact mul_pos (prelogFactor_pos d) (Real.logb_pos (by norm_num) (by
      linarith [div_pos (sq_pos_of_pos hsig) (dlInterferencePlusNoise_pos c xA hv0 0)]))
  refine ⟨d, c, cp, sUL, sDL, p0, rfl, hFloor, hp0_bin,
    (repairedTphatConvex_self p0).mpr (by simpa only [Finset.mul_sum] using hp0_rel.2.1), ?_⟩
  rw [printedTphatConvex_iff, quadProdMajorant_self]
  have hp_ne :
      effectiveCircuitAndTxPower d c cp { x0 with alpha := fun m l ↦ |x0.alpha m l| } ≠ 0 := by
    simpa only [p0, canonicalEEPenaltyPoint_se] using (lt_of_lt_of_le hFloor
      (effectiveCircuitAndTxPower_ge_floor cp
        ((isFeasibleSERelax_iff d c sUL sDL p0.se).mp hp0_rel.1).1)).ne'
  have hprod_eq :
      p0.t * p0.pHat = d.bandwidth * (∑ l, p0.se.qUL l) + d.bandwidth * (∑ k, p0.se.qDL k) := by
    simp only [p0, canonicalEEPenaltyPoint_t, canonicalEEPenaltyPoint_pHat,
      canonicalEEPenaltyPoint_se, sumSE_def, mul_add, div_mul_cancel₀ _ hp_ne]
  rw [hprod_eq, show d.bandwidth = 2 from rfl, show ∑ k, p0.se.qDL k = p0.se.qDL 0 from by
    dsimp [d]; exact Fin.sum_univ_one _]; linarith

end TphatDiscrepancy

/-! ### 2. Coordinate Projections, Convexity, and Algorithm 2 Convergence -/

section ConvexityAndConvergence
variable {d : CellFreeDimensions}

private abbrev iA (m : Fin d.numAPs) : ιSE d := Sum.inl (Sum.inl m)
private abbrev iB (m : Fin d.numAPs) : ιSE d := Sum.inl (Sum.inr (Sum.inl m))
private abbrev iTh m k := (Sum.inl (.inr (.inr (.inl (m, k)))) : ιSE d)
private abbrev iVs l := (Sum.inl (.inr (.inr (.inr (.inl l)))) : ιSE d)
private abbrev iAl m l := (Sum.inl (.inr (.inr (.inr (.inr (m, l))))) : ιSE d)
private abbrev iQU (l : Fin d.numULUsers) : ιSE d := Sum.inr (Sum.inl l)
private abbrev iQD (k : Fin d.numDLUsers) : ιSE d := Sum.inr (Sum.inr (Sum.inl k))
private abbrev iAx (j : ιUplinkAux d) : ιSE d := Sum.inr (Sum.inr (Sum.inr j))
private abbrev iOm m l := iAx (d := d) (Sum.inl (m, l))
private abbrev iOB m q := iAx (d := d) (Sum.inr (Sum.inl (m, q)))
private abbrev iOT m l := iAx (d := d) (Sum.inr (Sum.inr (Sum.inl (m, l))))
private abbrev iOH m l q := iAx (d := d) (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l, q)))))
private abbrev iAT m l := iAx (d := d) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l))))))
private abbrev iAH m l := iAx (d := d) (.inr (.inr (.inr (.inr (.inr (.inl (m, l)))))))
private abbrev iEB i k := iAx (d := d) (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, k))))))))
private abbrev iEH m i l k := iAx (d := d)
  (.inr (.inr (.inr (.inr (.inr (.inr (.inr (m, i, l, k))))))))
private abbrev iT : ιEE d := Sum.inr (Sum.inl ())
private abbrev iPHat : ιEE d := Sum.inr (Sum.inr ())

private def piSE_clm (d : CellFreeDimensions) : (ιEE d → ℝ) →L[ℝ] (ιSE d → ℝ) where
  toFun v i := v (Sum.inl i); map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (Sum.inl i)
private abbrev piSE (d : CellFreeDimensions) := (piSE_clm d).toLinearMap
private abbrev piE (idx : ιEE d) := LinearMap.proj (R := ℝ) (φ := fun _ : ιEE d ↦ ℝ) idx
private abbrev cLM (idx : ιSE d) := LinearMap.proj (R := ℝ) (φ := fun _ : ιSE d ↦ ℝ) idx
private lemma cvx_set {E : Type*} [AddCommMonoid E] [Module ℝ E] {P : E → Prop} (S : Set E)
    (hS : Convex ℝ S) (h : ∀ v, P v ↔ v ∈ S) : Convex ℝ {v | P v} := (Set.ext h).symm ▸ hS

private lemma cvxOn_fsum {E ι : Type*} [AddCommMonoid E] [Module ℝ E] (s : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun v ↦ ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a s' ha ih =>
    exact ((hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      (fun v _ ↦ by simp [Finset.sum_insert ha])

/-- Global convexity of `v ↦ effectiveCircuitAndTxPower d c cp (fromSEVec v).x` on `ιSE d → ℝ`. -/
theorem convexOn_effectiveCircuitAndTxPower (c : ChannelStatistics d) (cp : CircuitPowerRates d) :
    ConvexOn ℝ Set.univ
      (fun v : ιSE d → ℝ ↦ effectiveCircuitAndTxPower d c cp (fromSEVec v).x) := by
  let L_lin : (ιSE d → ℝ) →ₗ[ℝ] ℝ :=
    (∑ l, (c.ulMaxPower * d.noiseVar / cp.paEffUE) • cLM (iVs l)) +
      (∑ m, ((d.numAntennas : ℝ) * cp.circuitDL m + cp.backhaulFixedDL m) • cLM (iA m)) +
      (∑ m, ((d.numAntennas : ℝ) * cp.circuitUL m + cp.backhaulFixedUL m) • cLM (iB m))
  have hq : ConvexOn ℝ Set.univ (fun v : ιSE d → ℝ ↦ ∑ m, ∑ k,
      (((d.numAntennas : ℝ) * c.dlMaxPower * d.noiseVar / cp.paEffAP m) * gammaDL c m k) *
        (v (iTh m k)) ^ 2) :=
    cvxOn_fsum Finset.univ fun m _ ↦ cvxOn_fsum Finset.univ fun k _ ↦
      ((((Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).comp_linearMap
        (cLM (iTh m k))).smul (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg
          (Nat.cast_nonneg _) c.dlMaxPower_pos.le) d.noiseVar_pos.le) (cp.paEffAP_pos m).le)
          (gammaDL_nonneg c m k))).congr (fun _ _ ↦ rfl))
  refine ((hq.add (L_lin.convexOn convex_univ)).add
    (convexOn_const (fixedUEPower cp) convex_univ)).congr (fun v _ ↦ ?_)
  simp only [Pi.add_apply, effectiveCircuitAndTxPower_def, fromSEVec_theta, fromSEVec_varsigma,
    fromSEVec_a, fromSEVec_b, L_lin, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply, Finset.mul_sum]
  have h1 (m k) : (d.numAntennas : ℝ) * c.dlMaxPower * d.noiseVar / cp.paEffAP m *
      gammaDL c m k * v (iTh m k) ^ 2 = (d.numAntennas : ℝ) * c.dlMaxPower * d.noiseVar /
      cp.paEffAP m * (gammaDL c m k * v (iTh m k) ^ 2) := by ring
  simp_rw [h1, mul_comm (v (iA _)), mul_comm (v (iB _))]; linarith

/-- Any `IsFeasibleEERelax` point with positive `ulSurrogateDenom` lies in
`IsFeasibleEEApprox`. -/
theorem self_isFeasibleEEApprox {c : ChannelStatistics d} {cp : CircuitPowerRates d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} {p0 : EEPenaltyPoint d}
    (hp0 : IsFeasibleEERelax d c cp sUL sDL p0)
    (hden : ∀ l, 0 < ulSurrogateDenom c p0.se.aux l) :
    IsFeasibleEEApprox d c cp sUL sDL p0 p0 := by
  rw [isFeasibleEERelax_iff] at hp0; exact (isFeasibleEEApprox_iff d c cp sUL sDL p0 p0).mpr
    ⟨self_isFeasibleSEApprox hp0.1 hden,
      (repairedTphatConvex_self p0).mpr (by simpa only [Finset.mul_sum] using hp0.2.1), hp0.2.2⟩

/-- Inner approximation soundness: `IsFeasibleEEApprox ⊆ IsFeasibleEERelax`. -/
theorem isFeasibleEEApprox_imp_isFeasibleEERelax {c : ChannelStatistics d}
    {cp : CircuitPowerRates d} {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ}
    {p0 p : EEPenaltyPoint d} (hx0 : IsFeasibleRelaxedBase c p0.se.x)
    (hden0 : ∀ l, 0 < ulSurrogateDenom c p0.se.aux l)
    (hp : IsFeasibleEEApprox d c cp sUL sDL p0 p) : IsFeasibleEERelax d c cp sUL sDL p := by
  rw [isFeasibleEEApprox_iff] at hp; exact (isFeasibleEERelax_iff d c cp sUL sDL p).mpr
    ⟨isFeasibleSEApprox_imp_isFeasibleSERelax hx0 hden0 hp.1,
      by simpa only [Finset.mul_sum] using repairedTphatConvex_imp_tphat hp.2.1, hp.2.2⟩

/-- Global convexity of `v ↦ eeApproxLagrangian d lam p0 (fromEEVec v)` when `0 ≤ lam`. -/
theorem convexOn_eeApproxLagrangian {lam : ℝ} (hlam : 0 ≤ lam) (p0 : EEPenaltyPoint d) :
    ConvexOn ℝ Set.univ (fun v : ιEE d → ℝ ↦ eeApproxLagrangian d lam p0 (fromEEVec v)) :=
  (((-piE (d := d) iT).convexOn convex_univ).add (((convexOn_modePenaltyMajorant
    p0.se.x).comp_linearMap (piSE d)).smul hlam)).congr (fun v _ ↦ by
      simp only [Pi.add_apply, LinearMap.neg_apply, LinearMap.proj_apply, Function.comp_apply,
        smul_eq_mul, eeApproxLagrangian_def, fromEEVec_t, fromEEVec_se]; rfl)

private lemma convex_repairedTphat (p0 : EEPenaltyPoint d) :
    Convex ℝ {v : ιEE d → ℝ | repairedTphatConvex d p0 (fromEEVec v)} := by
  let L_bw := (d.bandwidth • ∑ l, cLM (iQU l) + d.bandwidth • ∑ k, cLM (iQD k)).comp (piSE d)
  refine cvx_set _ ((((convexOn_quadProdMajorant p0.t p0.pHat).comp_linearMap
    ((piE iT).prod (piE iPHat))).sub (L_bw.concaveOn convex_univ)).convex_le 0) fun v ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ, true_and, Pi.sub_apply,
      Function.comp_apply, LinearMap.prod_apply, Function.prod_apply, LinearMap.proj_apply, L_bw,
      LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      smul_eq_mul, sub_nonpos, repairedTphatConvex_iff, fromEEVec_t, fromEEVec_pHat, fromEEVec_se,
      fromSEVec_qUL, fromSEVec_qDL]; rfl

private lemma convex_phat_ge (c : ChannelStatistics d) (cp : CircuitPowerRates d) :
    Convex ℝ {v : ιEE d → ℝ |
      effectiveCircuitAndTxPower d c cp (fromEEVec v).se.x ≤ (fromEEVec v).pHat} :=
  cvx_set _ ((((convexOn_effectiveCircuitAndTxPower c cp).comp_linearMap (piSE d)).sub
    ((piE iPHat).concaveOn convex_univ)).convex_le 0) fun v ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ, true_and, Pi.sub_apply,
      Function.comp_apply, LinearMap.proj_apply, sub_nonpos, fromEEVec_se, fromEEVec_pHat]; rfl

/-- Convexity of the SCA subproblem feasible set `IsFeasibleEEApprox` in `ιEE d → ℝ`. -/
theorem convex_isFeasibleEEApprox {c : ChannelStatistics d} {cp : CircuitPowerRates d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} {p0 : EEPenaltyPoint d}
    (hx0 : IsFeasibleRelaxedBase c p0.se.x) (hden0 : ∀ l, 0 < ulSurrogateDenom c p0.se.aux l) :
    Convex ℝ {v : ιEE d → ℝ | IsFeasibleEEApprox d c cp sUL sDL p0 (fromEEVec v)} := by
  have cSE : Convex ℝ {v : ιEE d → ℝ | IsFeasibleSEApprox d c sUL sDL p0.se (fromEEVec v).se} :=
    cvx_set _ ((convex_isFeasibleSEApprox (sUL := sUL) (sDL := sDL) hx0 hden0).linear_preimage
      (piSE d)) fun v ↦ by simp only [Set.mem_preimage, Set.mem_ofPred_eq, fromEEVec_se]; rfl
  refine cvx_set _ ((cSE.inter (convex_repairedTphat p0)).inter (convex_phat_ge c cp)) fun v ↦ by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isFeasibleEEApprox_iff, ge_iff_le, and_assoc]

/-- Algorithm 2 feasibility invariance, monotone descent, and convergence of
`eePenaltyLagrangian`. -/
theorem algorithm2_sca_descent_and_convergence {c : ChannelStatistics d}
    {cp : CircuitPowerRates d} {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ}
    {lam : ℝ} (hFloor : 0 < effectiveCircuitPowerFloor d cp) (hsUL : ∀ l, 0 < sUL l)
    (hlam : 0 ≤ lam) {p0 : EEPenaltyPoint d} (hp0 : IsFeasibleEERelax d c cp sUL sDL p0)
    {seq : ℕ → EEPenaltyPoint d} (h0 : seq 0 = p0)
    (hStep : ∀ n, IsFeasibleEEApprox d c cp sUL sDL (seq n) (seq (n + 1)) ∧
      IsMinOn (eeApproxLagrangian d lam (seq n))
        {p | IsFeasibleEEApprox d c cp sUL sDL (seq n) p} (seq (n + 1))) :
    (∀ n, IsFeasibleEERelax d c cp sUL sDL (seq n)) ∧
      Antitone (fun n ↦ eePenaltyLagrangian d lam (seq n)) ∧
      Filter.Tendsto (fun n ↦ eePenaltyLagrangian d lam (seq n)) Filter.atTop
        (nhds (sInf (Set.range (fun n ↦ eePenaltyLagrangian d lam (seq n))))) := by
  let F : Set (EEPenaltyPoint d) := {p | IsFeasibleEERelax d c cp sUL sDL p}
  let FHat (p : EEPenaltyPoint d) : Set (EEPenaltyPoint d) :=
    {q | IsFeasibleEEApprox d c cp sUL sDL p q}
  have hSub : ∀ p ∈ F, FHat p ⊆ F := fun p hp _ hq ↦ by
    have hp' := (isFeasibleEERelax_iff d c cp sUL sDL p).mp hp
    exact isFeasibleEEApprox_imp_isFeasibleEERelax ((isFeasibleSERelax_iff d c sUL sDL p.se).mp
      hp'.1).1 (ulSurrogateDenom_pos_of_isFeasibleSERelax hsUL hp'.1) hq
  have hSelf : ∀ p ∈ F, p ∈ FHat p := fun p hp ↦ self_isFeasibleEEApprox hp
    (ulSurrogateDenom_pos_of_isFeasibleSERelax hsUL
      ((isFeasibleEERelax_iff d c cp sUL sDL p).mp hp).1)
  have hMaj : ∀ p ∈ F, ∀ q ∈ FHat p, eePenaltyLagrangian d lam q ≤ eeApproxLagrangian d lam p q :=
    fun p _ q _ ↦ by
      rw [eePenaltyLagrangian_def, eeApproxLagrangian_def]
      linarith [mul_le_mul_of_nonneg_left (modePenalty_le_modePenaltyMajorant p.se.x q.se.x) hlam]
  have hEq : ∀ p ∈ F, eeApproxLagrangian d lam p p = eePenaltyLagrangian d lam p := fun p _ ↦ by
    rw [eeApproxLagrangian_def, eePenaltyLagrangian_def, modePenaltyMajorant_self]
  have hmem0 : seq 0 ∈ F := by simpa [F, h0] using hp0
  have hRes := Optimization.sca_iterate_mem_and_antitone hSub hSelf hMaj hEq hmem0 hStep
  exact ⟨hRes.1, hRes.2, Optimization.sca_tendsto_of_bddBelow hSub hSelf hMaj hEq hmem0 hStep
    (bddBelow_eePenaltyLagrangian_isFeasibleEERelax cp hFloor hlam)⟩

end ConvexityAndConvergence

/-! ### 3. Fritz-John Optimality of Algorithm 2 Fixed Points -/

section FritzJohn
variable {d : CellFreeDimensions}

/-- Convex quadratic/nonlinear inequality index type for `\eqref{P:EE:equi:relax:approx}`. -/
abbrev ιEEQuadIneq (d : CellFreeDimensions) : Type := ιSEQuadIneq d ⊕ Unit ⊕ Unit

/-- Combined inequality constraint index type for `eePenaltyNLP` and `eeApproxNLP`. -/
abbrev ιEEIneq (d : CellFreeDimensions) : Type := ιSELinIneq d ⊕ ιEEQuadIneq d

private def eeSELinCon (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) :
    ιSELinIneq d → (ιSE d → ℝ) → ℝ :=
  Sum.elim (Sum.elim (Sum.elim (fun m v ↦ v (iA m)) (Sum.elim (fun m v ↦ 1 - v (iA m))
    (Sum.elim (fun m v ↦ v (iB m)) (fun m v ↦ 1 - v (iB m))))) <|
    Sum.elim (fun p v ↦ v (iTh p.1 p.2)) <|
    Sum.elim (Sum.elim (fun l v ↦ v (iVs l)) (fun l v ↦ 1 - v (iVs l))) <|
    Sum.elim (Sum.elim (fun l v ↦ v (iQU l) - sUL l) (fun k v ↦ v (iQD k) - sDL k)) <|
    Sum.elim (fun p v ↦ 1 - v (iAl p.1 p.2)) (fun p v ↦ v (iAl p.1 p.2) + 1))
    (fun i v ↦ v (iAx i))

private def eeSEQuadFixedCon (c : ChannelStatistics d) : ιSEQuadFixed d → (ιSE d → ℝ) → ℝ :=
  Sum.elim (fun m v ↦ 1 / (d.numAntennas : ℝ) - ∑ k, gammaDL c m k * (v (iTh m k)) ^ 2) <|
  Sum.elim (fun p v ↦ v (iA p.1) - (d.numAntennas : ℝ) * gammaDL c p.1 p.2 *
    (v (iTh p.1 p.2)) ^ 2) <|
  Sum.elim (fun p v ↦ v (iAT p.1 p.2) - (v (iAl p.1 p.2)) ^ 2)
    (fun p v ↦ v (iEB p.1 p.2) - (v (iTh p.1 p.2)) ^ 2)

private def eeSEQuadPenaltyCon (c : ChannelStatistics d) : ιSEQuadApprox d → (ιSE d → ℝ) → ℝ :=
  Sum.elim (fun l v ↦ ulSurrogateSE d c (fromSEVec v).aux l - v (iQU l)) <|
  Sum.elim (fun k v ↦ dlSE d c (fromSEVec v).x k - v (iQD k)) <|
  Sum.elim (fun p v ↦ v (iB p.1) * v (iVs p.2) - (v (iOm p.1 p.2)) ^ 2) <|
  Sum.elim (fun p v ↦ (v (iOB p.1 p.2)) ^ 2 - v (iB p.1) * v (iVs p.2)) <|
  Sum.elim (fun p v ↦ v (iOm p.1 p.2) * v (iAl p.1 p.2) - v (iOT p.1 p.2)) <|
  Sum.elim (fun p v ↦ v (iAH p.1 p.2) - v (iB p.1) * v (iAT p.1 p.2)) <|
  Sum.elim (fun p v ↦ v (iOH p.1 p.2.1 p.2.2) - v (iOB p.1 p.2.2) * v (iAl p.1 p.2.1))
    (fun p v ↦ v (iEH p.1 p.2.1 p.2.2.1 p.2.2.2) - v (iAH p.1 p.2.2.1) * v (iEB p.2.1 p.2.2.2))

private def eeSEQuadApproxCon (c : ChannelStatistics d) (p0 : SEPenaltyPoint d) :
    ιSEQuadApprox d → (ιSE d → ℝ) → ℝ :=
  Sum.elim (fun l v ↦ ulSEMinorant d c p0.aux (fromSEVec v).aux l - v (iQU l)) <|
  Sum.elim (fun k v ↦ dlSEMinorant d c p0.x (fromSEVec v).x k - v (iQD k)) <|
  Sum.elim (fun p v ↦ -((v (iOm p.1 p.2)) ^ 2 +
    negQuadProdMajorant (p0.x.b p.1) (p0.x.varsigma p.2) (v (iB p.1)) (v (iVs p.2)))) <|
  Sum.elim (fun p v ↦ -(quadProdMajorant (p0.x.b p.1) (p0.x.varsigma p.2)
    (v (iB p.1)) (v (iVs p.2)) - 2 * p0.aux.omegaBar p.1 p.2 * v (iOB p.1 p.2) +
    (p0.aux.omegaBar p.1 p.2) ^ 2)) <|
  Sum.elim (fun p v ↦ -(v (iOT p.1 p.2) + negQuadProdMajorant (p0.aux.omega p.1 p.2)
    (p0.x.alpha p.1 p.2) (v (iOm p.1 p.2)) (v (iAl p.1 p.2)))) <|
  Sum.elim (fun p v ↦ v (iAH p.1 p.2) -
    quadProdMajorant (p0.x.b p.1) (p0.aux.alphaTilde p.1 p.2) (v (iB p.1)) (v (iAT p.1 p.2))) <|
  Sum.elim (fun p v ↦ v (iOH p.1 p.2.1 p.2.2) - quadProdMajorant (p0.aux.omegaBar p.1 p.2.2)
    (p0.x.alpha p.1 p.2.1) (v (iOB p.1 p.2.2)) (v (iAl p.1 p.2.1)))
    (fun p v ↦ v (iEH p.1 p.2.1 p.2.2.1 p.2.2.2) - quadProdMajorant (p0.aux.alphaHat p.1 p.2.2.1)
      (p0.aux.etaBar p.2.1 p.2.2.2) (v (iAH p.1 p.2.2.1)) (v (iEB p.2.1 p.2.2.2)))

private def mkEENLP (c : ChannelStatistics d) (cp : CircuitPowerRates d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) (obj : (ιEE d → ℝ) → ℝ)
    (qCon : ιSEQuadApprox d → (ιSE d → ℝ) → ℝ) (tCon : (ιEE d → ℝ) → ℝ) :
    NonlinearProgram (ιEE d → ℝ) (Fin d.numAPs) (ιEEIneq d) where
  obj := obj; eqCon m v := (fromEEVec v).se.x.a m + (fromEEVec v).se.x.b m - 1
  ineqCon := Sum.elim (fun jl v ↦ eeSELinCon sUL sDL jl (piSE_clm d v))
    (Sum.elim (fun jq v ↦ Sum.elim (eeSEQuadFixedCon c) qCon jq (piSE_clm d v))
      (Sum.elim (fun _ v ↦ tCon v)
        (fun _ v ↦ (fromEEVec v).pHat - effectiveCircuitAndTxPower d c cp (fromEEVec v).se.x)))

/-- Nonlinear program representation of `\eqref{P:EE:fullbh:3:relax}` on `ιEE d → ℝ`. -/
def eePenaltyNLP (d : CellFreeDimensions) (c : ChannelStatistics d) (cp : CircuitPowerRates d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) (lam : ℝ) :
    NonlinearProgram (ιEE d → ℝ) (Fin d.numAPs) (ιEEIneq d) :=
  mkEENLP c cp sUL sDL (fun v ↦ eePenaltyLagrangian d lam (fromEEVec v)) (eeSEQuadPenaltyCon c)
    (fun v ↦ d.bandwidth * (∑ l, (fromEEVec v).se.qUL l) +
      d.bandwidth * (∑ k, (fromEEVec v).se.qDL k) - (fromEEVec v).t * (fromEEVec v).pHat)

/-- Nonlinear program for `\eqref{P:EE:equi:relax:approx}` at `p0` on `ιEE d → ℝ`. -/
def eeApproxNLP (d : CellFreeDimensions) (c : ChannelStatistics d) (cp : CircuitPowerRates d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) (lam : ℝ) (p0 : EEPenaltyPoint d) :
    NonlinearProgram (ιEE d → ℝ) (Fin d.numAPs) (ιEEIneq d) :=
  mkEENLP c cp sUL sDL (fun v ↦ eeApproxLagrangian d lam p0 (fromEEVec v))
    (eeSEQuadApproxCon c p0.se) (fun v ↦ d.bandwidth * (∑ l, (fromEEVec v).se.qUL l) +
      d.bandwidth * (∑ k, (fromEEVec v).se.qDL k) -
      quadProdMajorant p0.t p0.pHat (fromEEVec v).t (fromEEVec v).pHat)

private lemma sq_abs_le_one_iff {t : ℝ} : |t| ^ 2 ≤ 1 ↔ 0 ≤ 1 - t ∧ 0 ≤ t + 1 := by
  rw [sq_abs]; exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩

private lemma sum4_nonneg {α β E : Type*} (f1 : α → E → ℝ) (f2 : β → E → ℝ)
    (f3 f4 : Unit → E → ℝ) (v : E) :
    (∀ j : α ⊕ β ⊕ Unit ⊕ Unit, 0 ≤ Sum.elim f1 (Sum.elim f2 (Sum.elim f3 f4)) j v) ↔
      (∀ a, 0 ≤ f1 a v) ∧ (∀ b, 0 ≤ f2 b v) ∧ 0 ≤ f3 () v ∧ 0 ≤ f4 () v :=
  ⟨fun h ↦ ⟨fun a ↦ h (.inl a), fun b ↦ h (.inr (.inl b)), h (.inr (.inr (.inl ()))),
    h (.inr (.inr (.inr ())))⟩, fun ⟨h1, h2, h3, h4⟩ j ↦ by
      rcases j with a | b | ⟨⟩ | ⟨⟩ <;> [exact h1 a; exact h2 b; exact h3; exact h4]⟩

private lemma eeNLP_feas_iff (c : ChannelStatistics d) (cp : CircuitPowerRates d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) (obj : (ιEE d → ℝ) → ℝ)
    (qCon : ιSEQuadApprox d → (ιSE d → ℝ) → ℝ) (tCon : (ιEE d → ℝ) → ℝ) (v : ιEE d → ℝ) :
    v ∈ (mkEENLP c cp sUL sDL obj qCon tCon).feasibleSet ↔
      IsFeasibleRelaxedBase c (fromEEVec v).se.x ∧ IsNonnegAux (fromEEVec v).se.aux ∧
        (∀ l, (fromEEVec v).se.qUL l ≥ sUL l) ∧ (∀ k, (fromEEVec v).se.qDL k ≥ sDL k) ∧
        (∀ m l, ((fromEEVec v).se.x.alpha m l) ^ 2 ≤ (fromEEVec v).se.aux.alphaTilde m l) ∧
        (∀ i k, ((fromEEVec v).se.x.theta i k) ^ 2 ≤ (fromEEVec v).se.aux.etaBar i k) ∧
        (∀ j, 0 ≤ qCon j (piSE_clm d v)) ∧ 0 ≤ tCon v ∧
        (fromEEVec v).pHat ≥ effectiveCircuitAndTxPower d c cp (fromEEVec v).se.x := by
  rw [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff]
  dsimp only [mkEENLP]
  rw [sum4_nonneg,
    Sum.forall (p := fun jq ↦ 0 ≤ Sum.elim (eeSEQuadFixedCon c) qCon jq (piSE_clm d v)),
    isFeasibleRelaxedBase_iff, isRelaxedMode_iff, isNonnegAux_iff]
  simp only [eeSELinCon, eeSEQuadFixedCon, piSE_clm, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall,
    sub_eq_zero, sub_nonneg, ge_iff_le, sq_abs_le_one_iff, fromEEVec_se, fromSEVec_a,
    fromSEVec_b, fromSEVec_theta, fromSEVec_varsigma, fromSEVec_alpha, fromSEVec_qUL,
    fromSEVec_qDL, fromSEVec_omega, fromSEVec_omegaBar, fromSEVec_omegaTilde, fromSEVec_omegaHat,
    fromSEVec_alphaTilde, fromSEVec_alphaHat, fromSEVec_etaBar, fromSEVec_etaHat, forall_and]
  tauto

/-- Exact feasible-set match between `eePenaltyNLP` and `IsFeasibleEERelax`. -/
theorem mem_feasibleSet_eePenaltyNLP_iff (c : ChannelStatistics d) (cp : CircuitPowerRates d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) (lam : ℝ) (v : ιEE d → ℝ) :
    v ∈ (eePenaltyNLP d c cp sUL sDL lam).feasibleSet ↔
      IsFeasibleEERelax d c cp sUL sDL (fromEEVec v) := by
  rw [eePenaltyNLP, eeNLP_feas_iff, isFeasibleEERelax_iff, isFeasibleSERelax_iff,
    isUplinkAuxFeasible_iff]
  simp only [eeSEQuadPenaltyCon, piSE_clm, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, sub_nonneg, ge_iff_le,
    fromEEVec_se, fromSEVec_qUL, fromSEVec_qDL, fromSEVec_b, fromSEVec_varsigma, fromSEVec_omega,
    fromSEVec_omegaBar, fromSEVec_alpha, fromSEVec_omegaTilde, fromSEVec_alphaHat,
    fromSEVec_alphaTilde, fromSEVec_omegaHat, fromSEVec_etaHat, fromSEVec_etaBar,
    ← Finset.mul_sum]; tauto

/-- Exact feasible-set match between `eeApproxNLP` and `IsFeasibleEEApprox`. -/
theorem mem_feasibleSet_eeApproxNLP_iff (c : ChannelStatistics d) (cp : CircuitPowerRates d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) (lam : ℝ)
    (p0 : EEPenaltyPoint d) (v : ιEE d → ℝ) :
    v ∈ (eeApproxNLP d c cp sUL sDL lam p0).feasibleSet ↔
      IsFeasibleEEApprox d c cp sUL sDL p0 (fromEEVec v) := by
  rw [eeApproxNLP, eeNLP_feas_iff, isFeasibleEEApprox_iff, isFeasibleSEApprox_iff,
    isFeasibleSEApproxBase_iff, isUplinkAuxApproxFeasible_iff, repairedEtahatConvex_iff,
    repairedTphatConvex_iff]
  simp only [eeSEQuadApproxCon, piSE_clm, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, neg_nonneg, sub_nonneg,
    sub_nonpos, ge_iff_le, fromEEVec_se, fromSEVec_qUL, fromSEVec_qDL, fromSEVec_omega,
    fromSEVec_b, fromSEVec_varsigma, fromSEVec_omegaBar, fromSEVec_omegaTilde, fromSEVec_alpha,
    fromSEVec_alphaHat, fromSEVec_alphaTilde, fromSEVec_omegaHat, fromSEVec_etaHat,
    fromSEVec_etaBar]; tauto

private abbrev IsTangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v₀ : E) (fA fP : E → ℝ) : Prop :=
  ContDiff ℝ ⊤ fA ∧ DifferentiableAt ℝ fP v₀ ∧ fA v₀ = fP v₀ ∧
    fderiv ℝ fA v₀ = fderiv ℝ fP v₀
private lemma cdProj {ι : Type*} [Fintype ι] (idx : ι) : ContDiff ℝ ⊤ (fun v : ι → ℝ ↦ v idx) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) idx).contDiff
private lemma cdQP {ι : Type*} [Fintype ι] (x0 y0 : ℝ) (i j : ι) :
    ContDiff ℝ ⊤ (fun v : ι → ℝ ↦ quadProdMajorant x0 y0 (v i) (v j)) := by
  simp only [quadProdMajorant_def]
  exact contDiff_const.mul (((((cdProj i).add (cdProj j)).pow 2).sub
    (contDiff_const.mul ((cdProj i).sub (cdProj j)))).add contDiff_const)
private lemma cdNQP (x0 y0 : ℝ) (i j : ιSE d) :
    ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦ negQuadProdMajorant x0 y0 (v i) (v j)) := by
  simp only [negQuadProdMajorant_def]
  exact contDiff_const.mul (((((cdProj i).sub (cdProj j)).pow 2).sub
    (contDiff_const.mul ((cdProj i).add (cdProj j)))).add contDiff_const)
private lemma fderiv_eq_of_le_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x₀ : E} (hf : DifferentiableAt ℝ f x₀) (hg : DifferentiableAt ℝ g x₀)
    (hfg : g ≤ᶠ[𝓝 x₀] f) (heq : g x₀ = f x₀) : fderiv ℝ g x₀ = fderiv ℝ f x₀ := by
  have hmin : IsLocalMin (fun x ↦ f x - g x) x₀ :=
    hfg.mono fun x hx ↦ by change f x₀ - g x₀ ≤ f x - g x; rw [heq, sub_self]; linarith
  have h0 := hmin.fderiv_eq_zero; rw [fderiv_fun_sub hf hg, sub_eq_zero] at h0; exact h0.symm
private lemma tan_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v₀ : E} {fA fP : E → ℝ} (hA : ContDiff ℝ ⊤ fA) (hP : ContDiff ℝ ⊤ fP)
    (hle : ∀ v, fA v ≤ fP v) (heq : fA v₀ = fP v₀) : IsTangent v₀ fA fP :=
  ⟨hA, hP.differentiable (by simp) v₀, heq, fderiv_eq_of_le_nhds (hP.differentiable (by simp) v₀)
    (hA.differentiable (by simp) v₀) (Eventually.of_forall hle) heq⟩
private lemma tan_refl {v₀ : ιSE d → ℝ} {f : (ιSE d → ℝ) → ℝ} (hcd : ContDiff ℝ ⊤ f) :
    IsTangent v₀ f f := ⟨hcd, hcd.differentiable (by simp) v₀, rfl, rfl⟩
private lemma tan_qp {v₀ : ιSE d → ℝ} {x0 y0 : ℝ} {i j k : ιSE d}
    (hx0 : v₀ i = x0) (hy0 : v₀ j = y0) : IsTangent v₀
      (fun v ↦ v k - quadProdMajorant x0 y0 (v i) (v j)) (fun v ↦ v k - v i * v j) :=
  tan_pair ((cdProj k).sub (cdQP x0 y0 i j)) ((cdProj k).sub ((cdProj i).mul (cdProj j)))
    (fun v ↦ by linarith [mul_le_quadProdMajorant x0 y0 (v i) (v j)])
    (by rw [hx0, hy0, quadProdMajorant_self])
private lemma tan_nqp {v₀ : ιSE d → ℝ} {x0 y0 : ℝ} {i j : ιSE d} {g : (ιSE d → ℝ) → ℝ}
    (hg : ContDiff ℝ ⊤ g) (hxi : v₀ i = x0) (hyj : v₀ j = y0) : IsTangent v₀
      (fun v ↦ -(g v + negQuadProdMajorant x0 y0 (v i) (v j))) (fun v ↦ v i * v j - g v) :=
  tan_pair (hg.add (cdNQP x0 y0 i j)).neg (((cdProj i).mul (cdProj j)).sub hg)
    (fun v ↦ by have := neg_mul_le_negQuadProdMajorant x0 y0 (v i) (v j); linarith)
    (by rw [hxi, hyj, negQuadProdMajorant_self]; ring)

private lemma tan_lr {num den : (ιSE d → ℝ) → ℝ} {v₀ : ιSE d → ℝ}
    (idx : ιSE d) (hnum : ContDiff ℝ ⊤ num) (hden : ContDiff ℝ ⊤ den) (hpos0 : 0 < den v₀) :
    IsTangent v₀
      (fun v ↦ (prelogFactor d / Real.log 2) *
        logRatioMinorant (num v₀) (den v₀) (num v) (den v) - v idx)
      (fun v ↦ prelogFactor d * Real.logb 2 (1 + num v ^ 2 / den v) - v idx) := by
  have hcdLR : ContDiff ℝ ⊤ (fun v ↦ logRatioMinorant (num v₀) (den v₀) (num v) (den v)) := by
    rw [show (fun v ↦ logRatioMinorant (num v₀) (den v₀) (num v) (den v)) = fun v ↦
        (Real.log (1 + num v₀ ^ 2 / den v₀) - num v₀ ^ 2 / den v₀) + (2 * (num v₀ / den v₀)) *
        num v - (num v₀ ^ 2 / (den v₀ * (num v₀ ^ 2 + den v₀))) * (num v ^ 2 + den v) by
      ext v; rw [logRatioMinorant_def]; ring]
    exact (contDiff_const.add (contDiff_const.mul hnum)).sub
      (contDiff_const.mul ((hnum.pow 2).add hden))
  have hcd : ContDiff ℝ ⊤ (fun v ↦ (prelogFactor d / Real.log 2) *
      logRatioMinorant (num v₀) (den v₀) (num v) (den v) - v idx) :=
    (contDiff_const.mul hcdLR).sub (cdProj idx)
  have hdiv : DifferentiableAt ℝ (fun v ↦ num v ^ 2 / den v) v₀ := by
    simpa only [div_eq_mul_inv] using ((hnum.differentiable (by simp) v₀).fun_pow 2).fun_mul
      ((hden.differentiable (by simp) v₀).fun_inv hpos0.ne')
  have hdiff : DifferentiableAt ℝ
      (fun v ↦ prelogFactor d * Real.logb 2 (1 + num v ^ 2 / den v) - v idx) v₀ := by
    simpa only [Real.logb, div_eq_mul_inv] using
      ((differentiableAt_const (prelogFactor d)).fun_mul
        ((((differentiableAt_const (1 : ℝ)).fun_add hdiv).log (by positivity :
          0 < 1 + num v₀ ^ 2 / den v₀).ne').fun_mul (differentiableAt_const _))).fun_sub
        ((cdProj idx).differentiable (by simp) v₀)
  have heq0 : (prelogFactor d / Real.log 2) * logRatioMinorant (num v₀) (den v₀) (num v₀)
      (den v₀) - v₀ idx = prelogFactor d * Real.logb 2 (1 + num v₀ ^ 2 / den v₀) - v₀ idx := by
    simp only [logRatioMinorant_self hpos0, Real.logb]; ring
  refine ⟨hcd, hdiff, heq0, fderiv_eq_of_le_nhds hdiff (hcd.differentiable (by simp) v₀)
    ((hden.continuous.continuousAt.eventually (Ioi_mem_nhds hpos0)).mono fun v hv ↦ ?_) heq0⟩
  simp only [sub_le_sub_iff_right, Real.logb]
  exact (mul_le_mul_of_nonneg_left (logRatioMinorant_le_log hpos0 hv)
    (div_nonneg (prelogFactor_pos d).le (Real.log_pos (by norm_num)).le)).trans_eq (by ring)

private lemma eeSEQuadTangent {c : ChannelStatistics d} {p0 : SEPenaltyPoint d}
    (hx0 : IsFeasibleRelaxedBase c p0.x) (hden0 : ∀ l, 0 < ulSurrogateDenom c p0.aux l)
    (jq : ιSEQuadIneq d) : IsTangent (toSEVec p0)
      (Sum.elim (eeSEQuadFixedCon c) (eeSEQuadApproxCon c p0) jq)
      (Sum.elim (eeSEQuadFixedCon c) (eeSEQuadPenaltyCon c) jq) := by
  let v₀ := toSEVec p0; have hp0v : fromSEVec v₀ = p0 := fromSEVec_toSEVec p0
  rcases jq with (m | ⟨m, k⟩ | ⟨m, l⟩ | ⟨i, k⟩) |
      (l | k | ⟨m, l⟩ | ⟨m, q⟩ | ⟨m, l⟩ | ⟨m, l⟩ | ⟨m, l, q⟩ | ⟨m, i, l, k⟩) <;>
    dsimp only [Sum.elim_inl, Sum.elim_inr, eeSEQuadFixedCon, eeSEQuadApproxCon,
      eeSEQuadPenaltyCon]
  · exact tan_refl
      (contDiff_const.sub (ContDiff.sum fun _ _ ↦ contDiff_const.mul ((cdProj _).pow 2)))
  · exact tan_refl ((cdProj (iA m)).sub (contDiff_const.mul ((cdProj (iTh m k)).pow 2)))
  · exact tan_refl ((cdProj (iAT m l)).sub ((cdProj (iAl m l)).pow 2))
  · exact tan_refl ((cdProj (iEB i k)).sub ((cdProj (iTh i k)).pow 2))
  · simpa only [ulSEMinorant_def, ulSurrogateSE_def, hp0v] using tan_lr (v₀ := v₀) (iQU l)
      (contDiff_ulSurrogateNum c l) (contDiff_ulSurrogateDenom c l) (by rw [hp0v]; exact hden0 l)
  · simpa only [dlSEMinorant_def, dlSE_def, dlSINR_def, hp0v] using tan_lr (v₀ := v₀) (iQD k)
      (contDiff_dlSignalStrength c k) (contDiff_dlInterferencePlusNoise c k) (by
        rw [hp0v]; exact dlInterferencePlusNoise_pos c p0.x
          (fun l ↦ (((isFeasibleRelaxedBase_iff c p0.x).mp hx0).2.2.2.2.2.1 l).1) k)
  · exact tan_nqp (v₀ := v₀) ((cdProj (iOm m l)).pow 2)
      (by rw [← fromSEVec_b v₀ m, hp0v]) (by rw [← fromSEVec_varsigma v₀ l, hp0v])
  · refine tan_pair (v₀ := v₀) ((((cdQP (p0.x.b m) (p0.x.varsigma q) (iB m) (iVs q)).sub
        (contDiff_const.mul (cdProj (iOB m q)))).add contDiff_const).neg)
      (((cdProj (iOB m q)).pow 2).sub ((cdProj (iB m)).mul (cdProj (iVs q)))) (fun v ↦ by
        linarith [sq_nonneg (v (iOB m q) - p0.aux.omegaBar m q),
          mul_le_quadProdMajorant (p0.x.b m) (p0.x.varsigma q) (v (iB m)) (v (iVs q))]) (by
        rw [← fromSEVec_b v₀ m, ← fromSEVec_varsigma v₀ q, ← fromSEVec_omegaBar v₀ m q, hp0v,
          quadProdMajorant_self]; ring)
  · exact tan_nqp (v₀ := v₀) (cdProj (iOT m l))
      (by rw [← fromSEVec_omega v₀ m l, hp0v]) (by rw [← fromSEVec_alpha v₀ m l, hp0v])
  · exact tan_qp (v₀ := v₀) (by rw [← fromSEVec_b v₀ m, hp0v])
      (by rw [← fromSEVec_alphaTilde v₀ m l, hp0v])
  · exact tan_qp (v₀ := v₀) (by rw [← fromSEVec_omegaBar v₀ m q, hp0v])
      (by rw [← fromSEVec_alpha v₀ m l, hp0v])
  · exact tan_qp (v₀ := v₀) (by rw [← fromSEVec_alphaHat v₀ m l, hp0v])
      (by rw [← fromSEVec_etaBar v₀ i k, hp0v])

private lemma piSE_toEEVec (p0 : EEPenaltyPoint d) : piSE_clm d (toEEVec p0) = toSEVec p0.se := by
  rw [← toSEVec_fromSEVec (piSE_clm d (toEEVec p0))]
  exact congrArg toSEVec
    ((fromEEVec_se (toEEVec p0)).symm.trans (congrArg EEPenaltyPoint.se (fromEEVec_toEEVec p0)))

private lemma fderiv_comp_piSE {f : (ιSE d → ℝ) → ℝ} {v₀ : ιEE d → ℝ}
    (hf : DifferentiableAt ℝ f (piSE_clm d v₀)) :
    fderiv ℝ (fun v ↦ f (piSE_clm d v)) v₀ = (fderiv ℝ f (piSE_clm d v₀)).comp (piSE_clm d) :=
  (hf.hasFDerivAt.comp v₀ (piSE_clm d).hasFDerivAt).fderiv

private lemma tphat_tangent (p0 : EEPenaltyPoint d) :
    let fA : (ιEE d → ℝ) → ℝ := fun v ↦ d.bandwidth * (∑ l, (fromEEVec v).se.qUL l) +
      d.bandwidth * (∑ k, (fromEEVec v).se.qDL k) -
      quadProdMajorant p0.t p0.pHat (fromEEVec v).t (fromEEVec v).pHat
    let fP : (ιEE d → ℝ) → ℝ := fun v ↦ d.bandwidth * (∑ l, (fromEEVec v).se.qUL l) +
      d.bandwidth * (∑ k, (fromEEVec v).se.qDL k) - (fromEEVec v).t * (fromEEVec v).pHat
    DifferentiableAt ℝ fA (toEEVec p0) ∧ fA (toEEVec p0) = fP (toEEVec p0) ∧
      fderiv ℝ fA (toEEVec p0) = fderiv ℝ fP (toEEVec p0) := by
  intro fA fP
  have hlin : ContDiff ℝ ⊤ (fun v : ιEE d → ℝ ↦ d.bandwidth * (∑ l, (fromEEVec v).se.qUL l) +
      d.bandwidth * (∑ k, (fromEEVec v).se.qDL k)) := by
    simp only [fromEEVec_se, fromSEVec_qUL, fromSEVec_qDL]
    exact (contDiff_const.mul (ContDiff.sum fun _ _ ↦ cdProj _)).add
      (contDiff_const.mul (ContDiff.sum fun _ _ ↦ cdProj _))
  have hcdA : ContDiff ℝ ⊤ fA := by
    change ContDiff ℝ ⊤ (fun v : ιEE d → ℝ ↦ _ - quadProdMajorant _ _ _ _)
    simp only [fromEEVec_t, fromEEVec_pHat]; exact hlin.sub (cdQP p0.t p0.pHat iT iPHat)
  have hcdP : ContDiff ℝ ⊤ fP := by
    change ContDiff ℝ ⊤ (fun v : ιEE d → ℝ ↦ _ - (fromEEVec v).t * (fromEEVec v).pHat)
    simp only [fromEEVec_t, fromEEVec_pHat]; exact hlin.sub ((cdProj iT).mul (cdProj iPHat))
  have ht := tan_pair (v₀ := toEEVec p0) hcdA hcdP (fun v ↦ by
    have := mul_le_quadProdMajorant p0.t p0.pHat (fromEEVec v).t (fromEEVec v).pHat
    dsimp [fA, fP]; linarith) (by dsimp [fA, fP]; rw [fromEEVec_toEEVec, quadProdMajorant_self])
  exact ⟨ht.1.differentiable (by simp) _, ht.2.2.1, ht.2.2.2⟩

/-- Algorithm 2 Fritz-John stationarity: any fixed point `p0` locally minimizing `eeApproxNLP`
is a Fritz-John point of `eePenaltyNLP`. -/
theorem algorithm2_fixedPoint_isFritzJohnPoint {c : ChannelStatistics d}
    {cp : CircuitPowerRates d} {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ}
    {lam : ℝ} {p0 : EEPenaltyPoint d} (hp0 : IsFeasibleEERelax d c cp sUL sDL p0)
    (hden0 : ∀ l, 0 < ulSurrogateDenom c p0.se.aux l)
    (hmin : IsLocalMinOn (fun v ↦ eeApproxLagrangian d lam p0 (fromEEVec v))
      (eeApproxNLP d c cp sUL sDL lam p0).feasibleSet (toEEVec p0)) :
    ∃ (yObj : ℝ) (yEq : Fin d.numAPs → ℝ) (yIneq : ιEEIneq d → ℝ),
      (eePenaltyNLP d c cp sUL sDL lam).IsFritzJohnPoint (toEEVec p0) yObj yEq yIneq := by
  let P := eePenaltyNLP d c cp sUL sDL lam; let P' := eeApproxNLP d c cp sUL sDL lam p0
  let v₀ : ιEE d → ℝ := toEEVec p0
  have hrel0 := ((isFeasibleSERelax_iff d c sUL sDL p0.se).mp
    ((isFeasibleEERelax_iff d c cp sUL sDL p0).mp hp0).1).1
  have hx' : P'.IsFeasible v₀ := (mem_feasibleSet_eeApproxNLP_iff c cp sUL sDL lam p0 v₀).mpr
    (by simpa [v₀] using self_isFeasibleEEApprox hp0 hden0)
  have hpi : piSE_clm d v₀ = toSEVec p0.se := piSE_toEEVec p0
  have hObj_cd : ContDiff ℝ ⊤ P'.obj := by
    simp only [P', eeApproxNLP, mkEENLP, eeApproxLagrangian_def, fromEEVec_t, fromEEVec_se]
    exact (cdProj iT).neg.add (contDiff_const.mul
      ((contDiff_modePenaltyMajorant p0.se.x).comp (piSE_clm d).contDiff))
  have hEq' : ∀ m, HasStrictFDerivAt (P'.eqCon m) (fderiv ℝ (P'.eqCon m) v₀) v₀ := fun m ↦ by
    have hcd : ContDiff ℝ ⊤ (P'.eqCon m) := by
      simp only [P', eeApproxNLP, mkEENLP, fromEEVec_se, fromSEVec_a, fromSEVec_b]
      exact ((cdProj (Sum.inl (iA m))).add (cdProj (Sum.inl (iB m)))).sub contDiff_const
    exact (hcd.contDiffAt (x := v₀)).hasStrictFDerivAt_fderiv (by simp)
  have hObjDeriv : fderiv ℝ P'.obj v₀ = fderiv ℝ P.obj v₀ := by
    have hdiffT := (cdProj iT).neg.differentiable (by simp) v₀
    have hA_d := hpi ▸ (contDiff_modePenaltyMajorant p0.se.x).differentiable (by simp)
      (toSEVec p0.se)
    have hP_d := hpi ▸ contDiff_modePenalty.differentiable (by simp) (toSEVec p0.se)
    have hA_c : DifferentiableAt ℝ
        (fun v ↦ modePenaltyMajorant p0.se.x (fromSEVec (piSE_clm d v)).x) v₀ :=
      hA_d.comp v₀ (piSE_clm d).differentiableAt
    have hP_c : DifferentiableAt ℝ (fun v ↦ modePenalty (fromSEVec (piSE_clm d v)).x) v₀ :=
      hP_d.comp v₀ (piSE_clm d).differentiableAt
    have heqP' : P'.obj = fun v ↦
        -v iT + lam * modePenaltyMajorant p0.se.x (fromSEVec (piSE_clm d v)).x := by
      ext v; simp only [P', eeApproxNLP, mkEENLP, eeApproxLagrangian_def, fromEEVec_t,
        fromEEVec_se]; rfl
    have heqP : P.obj = fun v ↦ -v iT + lam * modePenalty (fromSEVec (piSE_clm d v)).x := by
      ext v; simp only [P, eePenaltyNLP, mkEENLP, eePenaltyLagrangian_def, fromEEVec_t,
        fromEEVec_se]; rfl
    rw [heqP', heqP, fderiv_fun_add hdiffT (hA_c.const_mul lam),
      fderiv_fun_add hdiffT (hP_c.const_mul lam), fderiv_const_mul hA_c lam,
      fderiv_const_mul hP_c lam, fderiv_comp_piSE hA_d, fderiv_comp_piSE hP_d, hpi,
      fderiv_modePenaltyMajorant_self p0.se]
  have hIneq : ∀ j : ιEEIneq d, DifferentiableAt ℝ (P'.ineqCon j) v₀ ∧
      P'.ineqCon j v₀ = P.ineqCon j v₀ ∧ fderiv ℝ (P'.ineqCon j) v₀ = fderiv ℝ (P.ineqCon j) v₀ :=
    fun j ↦ by
      rcases j with jl | jq | ⟨⟩ | ⟨⟩
      · have hcdL : ContDiff ℝ ⊤ (eeSELinCon sUL sDL jl) := by
          rcases jl with
            ((m | m | m | m) | ⟨m, k⟩ | (l | l) | (l | k) | (⟨m, l⟩ | ⟨m, l⟩)) | i <;>
            simp only [eeSELinCon, Sum.elim_inl, Sum.elim_inr] <;>
            first | exact cdProj _ | exact contDiff_const.sub (cdProj _) |
              exact (cdProj _).sub contDiff_const | exact (cdProj _).add contDiff_const
        exact ⟨(hcdL.comp (piSE_clm d).contDiff).differentiable (by simp) v₀, rfl, rfl⟩
      · obtain ⟨hcdQ, hdP, hvQ, hfQ⟩ := eeSEQuadTangent hrel0 hden0 jq
        have hdA := hpi ▸ hcdQ.differentiable (by simp) (toSEVec p0.se); have hdP' := hpi ▸ hdP
        refine ⟨(hdA.hasFDerivAt.comp v₀ (piSE_clm d).hasFDerivAt).differentiableAt, ?_, ?_⟩
        · dsimp only [P', P, eeApproxNLP, eePenaltyNLP, mkEENLP, Sum.elim_inl, Sum.elim_inr]
          rw [hpi, hvQ]
        · dsimp only [P', P, eeApproxNLP, eePenaltyNLP, mkEENLP, Sum.elim_inl, Sum.elim_inr]
          rw [fderiv_comp_piSE hdA, fderiv_comp_piSE hdP', hpi, hfQ]
      · exact tphat_tangent p0
      · have hcd : ContDiff ℝ ⊤ (P'.ineqCon (Sum.inr (Sum.inr (Sum.inr ())))) := by
          simp only [P', eeApproxNLP, mkEENLP, Sum.elim_inr, fromEEVec_pHat, fromEEVec_se]
          exact (cdProj iPHat).sub
            ((contDiff_effectiveCircuitAndTxPower c cp).comp (piSE_clm d).contDiff)
        exact ⟨hcd.differentiable (by simp) v₀, rfl, rfl⟩
  exact Optimization.NonlinearProgram.exists_isFritzJohnPoint_of_tangent_surrogate_min
    hx' hmin (hObj_cd.differentiable (by simp) v₀) hEq' (fun j ↦ (hIneq j).1) (fun _ ↦ rfl)
    (fun j ↦ (hIneq j).2.1) hObjDeriv (fun _ ↦ rfl) (fun j ↦ (hIneq j).2.2)

end FritzJohn

/-! ### 4. Remark 2 (`remark:EEfeasible`) and Constraint Counts -/

section Remark2AndCounts
variable {d : CellFreeDimensions}

/-- Existence of a starting feasible point for `\eqref{P:EE:equi:relax:approx:s}` regardless of
how large `sUL, sDL` are (Remark 2). -/
theorem exists_qosSlack_isFeasibleEESlackApprox {c : ChannelStatistics d}
    (cp : CircuitPowerRates d) (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    {p0 : EEPenaltyPoint d} (hx0 : IsFeasibleRelaxedBase c p0.se.x)
    (hnn0 : IsNonnegAux p0.se.aux) (haux0 : IsUplinkAuxFeasible p0.se.x p0.se.aux)
    (hden0 : ∀ l, 0 < ulSurrogateDenom c p0.se.aux l)
    (ht0 : p0.t * p0.pHat ≤
      d.bandwidth * ((∑ l, ulSurrogateSE d c p0.se.aux l) + (∑ k, dlSE d c p0.se.x k)))
    (hp0 : p0.pHat ≥ effectiveCircuitAndTxPower d c cp p0.se.x) :
    ∃ (qUL : Fin d.numULUsers → ℝ) (qDL : Fin d.numDLUsers → ℝ) (z : QoSSlackExtension d),
      let p : EEPenaltyPoint d := { p0 with se := { p0.se with qUL := qUL, qDL := qDL } }
      IsFeasibleEESlackApprox d c cp sUL sDL p0 p z ∧
        IsFeasibleEESlackApprox d c cp sUL sDL p p z := by
  let qUL := ulSurrogateSE d c p0.se.aux; let qDL := dlSE d c p0.se.x
  let pSE : SEPenaltyPoint d := { p0.se with qUL := qUL, qDL := qDL }
  let p : EEPenaltyPoint d := { p0 with se := pSE }
  let z : QoSSlackExtension d :=
    { zUL := fun l ↦ max 0 (sUL l - pSE.qUL l), zDL := fun k ↦ max 0 (sDL k - pSE.qDL k) }
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩ := (isUplinkAuxFeasible_iff _ _).mp haux0
  have hauxA : IsUplinkAuxApproxFeasible p0.se.x p0.se.x p0.se.aux p0.se.aux := by
    rw [isUplinkAuxApproxFeasible_iff, repairedEtahatConvex_iff]
    exact ⟨ha5, ha7, fun m l ↦ by rw [negQuadProdMajorant_self]; linarith [ha1 m l],
      fun m q ↦ by rw [quadProdMajorant_self]; linarith [ha2 m q],
      fun m l ↦ by rw [negQuadProdMajorant_self]; linarith [ha3 m l],
      fun m l q ↦ by rw [quadProdMajorant_self]; linarith [ha4 m l q],
      fun m l ↦ by rw [quadProdMajorant_self]; linarith [ha6 m l],
      fun m i l k ↦ by rw [quadProdMajorant_self]; linarith [ha8 m i l k]⟩
  have hbase : IsFeasibleSEApproxBase d c p0.se pSE :=
    (isFeasibleSEApproxBase_iff d c p0.se pSE).mpr ⟨hx0, hnn0, hauxA, fun k ↦ by
        rw [dlSEMinorant_self d c p0.se.x
          (fun l ↦ (((isFeasibleRelaxedBase_iff c p0.se.x).mp hx0).2.2.2.2.2.1 l).1) k],
      fun l ↦ by rw [ulSEMinorant_self d c p0.se.aux hden0 l]⟩
  have hqU l : pSE.qUL l + z.zUL l ≥ sUL l := by
    dsimp [z]; linarith [le_max_right (0 : ℝ) (sUL l - pSE.qUL l)]
  have hqD k : pSE.qDL k + z.zDL k ≥ sDL k := by
    dsimp [z]; linarith [le_max_right (0 : ℝ) (sDL k - pSE.qDL k)]
  refine ⟨qUL, qDL, z,
    (isFeasibleEESlackApprox_iff d c cp sUL sDL p0 p z).mpr ⟨(isFeasibleSESlackApprox_iff d c sUL
      sDL p0.se pSE z).mpr ⟨hbase, hqU, hqD, fun _ ↦ le_max_left _ _, fun _ ↦ le_max_left _ _⟩,
      by rw [repairedTphatConvex_iff, quadProdMajorant_self]; simpa [p, pSE, mul_add] using ht0,
      hp0⟩,
    (isFeasibleEESlackApprox_iff d c cp sUL sDL p p z).mpr ⟨(isFeasibleSESlackApprox_iff d c sUL
      sDL pSE pSE z).mpr ⟨(isFeasibleSEApproxBase_iff d c pSE pSE).mpr
        ((isFeasibleSEApproxBase_iff d c p0.se pSE).mp hbase), hqU, hqD,
        fun _ ↦ le_max_left _ _, fun _ ↦ le_max_left _ _⟩,
      by rw [repairedTphatConvex_self]; simpa [p, pSE, mul_add] using ht0, hp0⟩⟩

/-- Canonical zero-`t` QoS-slack starting point from ANY relaxed base point `(x0, aux0)` with
positive `ulSurrogateDenom` (setting `t = 0` and `\hat{p} = \widetilde{P}(x0)`). -/
theorem canonical_isFeasibleEESlackApprox {c : ChannelStatistics d} (cp : CircuitPowerRates d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    {x0 : NAFDVariables d} {aux0 : UplinkAuxVariables d}
    (hx0 : IsFeasibleRelaxedBase c x0) (hnn0 : IsNonnegAux aux0)
    (haux0 : IsUplinkAuxFeasible x0 aux0) (hden0 : ∀ l, 0 < ulSurrogateDenom c aux0 l) :
    ∃ (p : EEPenaltyPoint d) (z : QoSSlackExtension d),
      p.se.x = x0 ∧ p.se.aux = aux0 ∧ p.t = 0 ∧
        p.pHat = effectiveCircuitAndTxPower d c cp x0 ∧
        IsFeasibleEESlackApprox d c cp sUL sDL p p z := by
  let p0 : EEPenaltyPoint d :=
    { se := ⟨x0, ulSurrogateSE d c aux0, dlSE d c x0, aux0⟩
      t := 0, pHat := effectiveCircuitAndTxPower d c cp x0 }
  have ht0 : p0.t * p0.pHat ≤
      d.bandwidth * ((∑ l, ulSurrogateSE d c aux0 l) + (∑ k, dlSE d c x0 k)) := by
    rw [show p0.t * p0.pHat = 0 from zero_mul _]
    exact mul_nonneg d.bandwidth_pos.le (add_nonneg (Finset.sum_nonneg fun l _ ↦ by
      rw [ulSurrogateSE_def]; exact mul_nonneg (prelogFactor_pos d).le (Real.logb_nonneg
        (by norm_num) (by
          linarith [div_nonneg (sq_nonneg (ulSurrogateNum c aux0 l)) (hden0 l).le])))
      (Finset.sum_nonneg fun k _ ↦ dlSE_nonneg c
        (fun l ↦ (((isFeasibleRelaxedBase_iff c x0).mp hx0).2.2.2.2.2.1 l).1) k))
  obtain ⟨qUL, qDL, z, _, hself⟩ :=
    exists_qosSlack_isFeasibleEESlackApprox cp sUL sDL hx0 hnn0 haux0 hden0 ht0 le_rfl
  exact ⟨{ p0 with se := { p0.se with qUL := qUL, qDL := qDL } }, z, rfl, rfl, rfl, rfl, hself⟩

/-- Convexity of the QoS-slack EE SCA feasible set `\widehat{\mathcal{H}}_s` in Remark 2. -/
theorem convex_isFeasibleEESlackApprox {c : ChannelStatistics d} (cp : CircuitPowerRates d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) {p0 : EEPenaltyPoint d}
    (hx0 : IsFeasibleRelaxedBase c p0.se.x) (hden0 : ∀ l, 0 < ulSurrogateDenom c p0.se.aux l) :
    Convex ℝ {w : (ιEE d → ℝ) × (Fin d.numULUsers → ℝ) × (Fin d.numDLUsers → ℝ) |
      IsFeasibleEESlackApprox d c cp sUL sDL p0 (fromEEVec w.1) ⟨w.2.1, w.2.2⟩} := by
  let pV : (ιEE d → ℝ) × (Fin d.numULUsers → ℝ) × (Fin d.numDLUsers → ℝ) →ₗ[ℝ] (ιEE d → ℝ) :=
    LinearMap.fst ℝ _ _
  let pSEW := ((piSE d).comp pV).prod (LinearMap.snd ℝ _ _)
  refine cvx_set _ ((((convex_isFeasibleSESlackApprox sUL sDL hx0 hden0).linear_preimage
      pSEW).inter ((convex_repairedTphat p0).linear_preimage pV)).inter
    ((convex_phat_ge c cp).linear_preimage pV)) fun w ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, isFeasibleEESlackApprox_iff,
    LinearMap.prod_apply, pSEW, pV, fromEEVec_se, ge_iff_le, and_assoc]; rfl

/-- Zero-slack equivalence: `IsFeasibleEESlackApprox ... ⟨0, 0⟩ ↔ IsFeasibleEEApprox`. -/
theorem isFeasibleEESlackApprox_zero_iff {c : ChannelStatistics d} (cp : CircuitPowerRates d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) (p0 p : EEPenaltyPoint d) :
    IsFeasibleEESlackApprox d c cp sUL sDL p0 p ⟨0, 0⟩ ↔
      IsFeasibleEEApprox d c cp sUL sDL p0 p := by
  rw [isFeasibleEESlackApprox_iff, isFeasibleEEApprox_iff, isFeasibleSESlackApprox_zero_iff]

/-- Exact variable, linear, and quadratic/nonlinear constraint counts of `eeApproxNLP` for
`K_u = K_d = K`: `A_v = A_v^{SE} + 2`, `A_l = A_l^{SE}`, `A_q = A_q^{SE} + 2`.
Printed `ArXiv.tex:1485` lists `9MK+2`, `A_l^{SE}+1`, `A_q^{SE}+1` (`8MK`-vs-`9MK` offset
and substituting `\bar{\eta}_{mk} \ge \theta_{mk}^2` into `\eqref{phat}`). -/
theorem algorithm2_constraint_counts (d : CellFreeDimensions) {K : ℕ}
    (hKu : d.numULUsers = K) (hKd : d.numDLUsers = K) :
    Fintype.card (ιEE d) = 2 * d.numAPs + 3 * K + 8 * d.numAPs * K + d.numAPs * K ^ 2 +
        d.numAPs ^ 2 * K ^ 2 + 2 ∧
      Fintype.card (Fin d.numAPs ⊕ ιSELinIneq d) = 5 * d.numAPs + 4 * K + 9 * d.numAPs * K +
        d.numAPs * K ^ 2 + d.numAPs ^ 2 * K ^ 2 ∧
      Fintype.card (ιEEQuadIneq d) = d.numAPs + 2 * K + 7 * d.numAPs * K + d.numAPs * K ^ 2 +
        d.numAPs ^ 2 * K ^ 2 + 2 := by
  refine ⟨card_ιEE hKu hKd, card_ιSELinIneq hKu hKd, ?_⟩
  simp only [ιEEQuadIneq, Fintype.card_sum, Fintype.card_punit, card_ιSEQuadIneq hKu hKd]

end Remark2AndCounts

end

end Papers.arxiv_2304_07161
