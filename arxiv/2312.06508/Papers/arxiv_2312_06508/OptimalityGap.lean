module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, Changxin Liu, Sindri Magnusson,
   Mikael Johansson, "Asynchronous Distributed Optimization with Delay-free Parameters",
   arXiv:2312.06508 (v2), https://arxiv.org/abs/2312.06508. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06508.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Synchronous Prox-DGD Fixed Points, Optimality Gaps, and Least-Squares Existence

Formalizes the synchronous Prox-DGD fixed-point characterization, optimality gap Lemmas 1 and 2
(`lemma:DGDoptimalitygap`, `lemma:stronggap`), and Appendix A least-squares minimizer existence
(`append:qpoptsolexist`) for `arXiv:2312.06508v2` (`arxiv.tex`, Sections II.B–II.C, Appendices A–C).
All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

`leastSquares_normalEq_mem_range` proves the normal-equation membership with factor `2` on the
right-hand side (`2 • M.adjoint b`, matching `(2A^T A + (I - W)/α)x = 2A^T b` in `arxiv.tex`),
while `leastSquares_normalEq_mem_range_rhs` states `\label{eq:Atbinrange}` (`A^T b ∈ Range(...)`).
-/

public section

namespace Papers.arxiv_2312_06508

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace NNReal Matrix

/-! ### Fixed-Point Characterization and Continuity of Synchronous Prox-DGD -/

section FixedPoints
variable {n d : ℕ}

/-- Fixed-point optimality equivalence (`arxiv.tex:435`): fixed points of `proxDgdOp`
match stationary points of `penalizedSmooth + netReg` and minimizers of `penalizedObj`. -/
theorem proxDgdOp_eq_self_tfae {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {α : ℝ} (hα : 0 < α)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ}
    (hp : AsmProb f h L) (xStar : NetState n d) :
    List.TFAE [
      proxDgdOp W α f h xStar = xStar,
      -(penalizedSmoothGrad W α f xStar) ∈
        TauCeti.subdifferential (innerₗ (NetState n d)) (netReg h) xStar,
      IsMinOn (penalizedObj W α f h) Set.univ xStar] := by
  have htfae := TauCeti.proxGradStep_fixedPoint_tfae hp.netReg_proper hp.netReg_lsc
    hp.netReg_convex (Real.toNNReal_pos.mpr hα) (convexOn_penalizedSmooth hW hα hp.f_convex)
    (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_penalizedSmooth hW.isSymm hα.ne' hp.f_diff z)) xStar
  tfae_have 1 ↔ 2 := by rw [proxDgdOp_eq_proxGradStep W hα f h xStar]; exact htfae.out 1 3
  tfae_have 2 ↔ 3 := (htfae.out 3 4).trans (by simp [isMinOn_univ_iff, penalizedObj_def])
  tfae_finish

/-- Fixed points of `proxDgdOp W α f h` are global minimizers of `penalizedObj W α f h`. -/
theorem proxDgdOp_eq_self_iff_isMinOn {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {α : ℝ} (hα : 0 < α)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ}
    (hp : AsmProb f h L) (xStar : NetState n d) :
    proxDgdOp W α f h xStar = xStar ↔ IsMinOn (penalizedObj W α f h) Set.univ xStar :=
  (proxDgdOp_eq_self_tfae hW hα hp xStar).out 1 3

private lemma continuous_netGrad {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ} (hp : AsmProb f h L) :
    Continuous (netGrad f) := by
  rw [show netGrad f = fun x : NetState n d ↦ WithLp.toLp 2 fun i ↦ gradient (f i) (x i) from
    funext fun x ↦ netGrad_def f x]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (hp.lipschitzWith_grad i).continuous.comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))

/-- Continuity of the synchronous Prox-DGD operator `proxDgdOp W α f h`. -/
theorem continuous_proxDgdOp (W : Matrix (Fin n) (Fin n) ℝ) {α : ℝ} (hα : 0 < α)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ}
    (hp : AsmProb f h L) : Continuous (proxDgdOp W α f h) := by
  rw [show proxDgdOp W α f h = fun x ↦ TauCeti.proximalMap (netReg h) (Real.toNNReal α)
      (mixOp W x - α • netGrad f x) from funext fun x ↦ proxDgdOp_def W α f h x]
  exact (TauCeti.lipschitzWith_proximalMap hp.netReg_proper hp.netReg_convex hp.netReg_lsc
    (Real.toNNReal_pos.mpr hα)).continuous.comp
    ((mixOp W).continuous.sub ((continuous_netGrad hp).const_smul α))

/-- The fixed-point set `Function.fixedPoints (proxDgdOp W α f h)` is closed in `NetState n d`. -/
theorem isClosed_fixedPoints_proxDgdOp (W : Matrix (Fin n) (Fin n) ℝ) {α : ℝ} (hα : 0 < α)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ}
    (hp : AsmProb f h L) : IsClosed (Function.fixedPoints (proxDgdOp W α f h)) :=
  isClosed_eq (continuous_proxDgdOp W hα hp) continuous_id

end FixedPoints

/-! ### Lemma 1: General Optimality Gap of Synchronous Prox-DGD -/

section Lemma1
variable {n d : ℕ}

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ((∑ i ∈ s, a i : ℝ) : EReal) = ∑ i ∈ s, (a i : EReal) := by
  classical induction s using Finset.induction <;> simp [Finset.sum_insert, *]

private lemma penalizedObj_eq_add (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal) (x : NetState n d) :
    penalizedObj W α f h x =
      netObj f h x + (((1 / (2 * α)) * ⟪x, x - mixOp W x⟫_ℝ : ℝ) : EReal) := by
  rw [penalizedObj_def, TauCeti.erealCompositeObj_def, penalizedSmooth_def, EReal.coe_add,
    netObj_def, TauCeti.erealCompositeObj_def, add_right_comm]

private lemma penalizedObj_consensusVec {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) (α : ℝ) (f : Fin n → LocalSpace d → ℝ)
    (h : Fin n → LocalSpace d → EReal) (z : LocalSpace d) :
    penalizedObj W α f h (consensusVec n z) = consensusObj f h z := by
  rw [penalizedObj_eq_add, mixOp_consensusVec hW.row_sum z, sub_self, inner_zero_right, mul_zero,
    EReal.coe_zero, add_zero, consensusObj_def]

/-- At any fixed point `xStar`, `penalizedObj W α f h xStar ≤ consensusObj f h z`. -/
theorem penalizedObj_le_consensusObj_of_proxDgdOp_eq_self {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {α : ℝ} (hα : 0 < α)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ}
    (hp : AsmProb f h L) {xStar : NetState n d} (hxStar : proxDgdOp W α f h xStar = xStar)
    (z : LocalSpace d) : penalizedObj W α f h xStar ≤ consensusObj f h z := by
  have hmin : penalizedObj W α f h xStar ≤ penalizedObj W α f h (consensusVec n z) :=
    (proxDgdOp_eq_self_iff_isMinOn hW hα hp xStar).mp hxStar (mem_univ (consensusVec n z))
  rwa [penalizedObj_consensusVec hW α f h z] at hmin

/-- At any fixed point `xStar`, `netObj f h xStar ≤ consensusObj f h z`. -/
theorem netObj_le_consensusObj_of_proxDgdOp_eq_self {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {α : ℝ} (hα : 0 < α)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ}
    (hp : AsmProb f h L) {xStar : NetState n d} (hxStar : proxDgdOp W α f h xStar = xStar)
    (z : LocalSpace d) : netObj f h xStar ≤ consensusObj f h z := by
  have hle : netObj f h xStar ≤ penalizedObj W α f h xStar := by
    rw [penalizedObj_eq_add]
    exact le_add_of_nonneg_right
      (EReal.coe_nonneg.mpr (mul_nonneg (by positivity) (inner_sub_mixOp_nonneg hW xStar)))
  exact hle.trans (penalizedObj_le_consensusObj_of_proxDgdOp_eq_self hW hα hp hxStar z)

/-- Lemma 1, objective bound (`lemma:DGDoptimalitygap`): `netObj f h xStar ≤ optVal f h zOpt`. -/
theorem netObj_le_optVal_of_proxDgdOp_eq_self {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {α : ℝ} (hα : 0 < α)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ}
    (hp : AsmProb f h L) {zOpt : LocalSpace d} (hzOpt : IsMinOn (consensusObj f h) Set.univ zOpt)
    {xStar : NetState n d} (hxStar : proxDgdOp W α f h xStar = xStar) :
    netObj f h xStar ≤ (optVal f h zOpt : EReal) := by
  obtain ⟨z₀, hz₀_top, _⟩ := hp.opt_nonempty
  rw [coe_optVal hp (ne_top_of_le_ne_top hz₀_top (hzOpt (mem_univ z₀)))]
  exact netObj_le_consensusObj_of_proxDgdOp_eq_self hW hα hp hxStar zOpt

/-- Lemma 1, explicit consensus-error bound (`lemma:DGDoptimalitygap`, `eq:errorDGD`). -/
theorem proxDgd_fixedPoint_consensus_error_sqrt (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ}
    (hp : AsmProb f h L) (c : Fin n → ℝ)
    (hc : ∀ i x, (c i : EReal) ≤ (f i x : EReal) + h i x)
    {zOpt : LocalSpace d} (hzOpt : IsMinOn (consensusObj f h) Set.univ zOpt)
    {α : ℝ} (hα : 0 < α) {xStar : NetState n d} (hxStar : proxDgdOp W α f h xStar = xStar) :
    netObj f h xStar ≤ (optVal f h zOpt : EReal) ∧
      ∀ i, ‖xStar i - avgNode xStar‖ ≤
        Real.sqrt (2 * α * (optVal f h zOpt - ∑ j, c j) /
          (1 - mixingBeta W hW.isHermitian hn)) := by
  refine ⟨netObj_le_optVal_of_proxDgdOp_eq_self hW hα hp hzOpt hxStar, fun i ↦ ?_⟩
  obtain ⟨z₀, hz₀_top, _⟩ := hp.opt_nonempty
  have hreal : ∑ j : Fin n, c j + (1 / (2 * α)) * ⟪xStar, xStar - mixOp W xStar⟫_ℝ ≤
      optVal f h zOpt := EReal.coe_le_coe_iff.mp (by
    have hpen := penalizedObj_le_consensusObj_of_proxDgdOp_eq_self hW hα hp hxStar zOpt
    rw [← coe_optVal hp (ne_top_of_le_ne_top hz₀_top (hzOpt (mem_univ z₀))),
      penalizedObj_eq_add] at hpen
    rw [EReal.coe_add, ereal_coe_sum]
    exact (add_le_add (by rw [netObj_eq_sum]; exact Finset.sum_le_sum fun j _ ↦ hc j (xStar j))
      le_rfl).trans hpen)
  have hinner_le : ⟪xStar, xStar - mixOp W xStar⟫_ℝ ≤ 2 * α * (optVal f h zOpt - ∑ j, c j) := by
    have hmul := mul_le_mul_of_nonneg_left (show (1 / (2 * α)) * ⟪xStar, xStar - mixOp W xStar⟫_ℝ ≤
      optVal f h zOpt - ∑ j, c j by linarith) (by positivity : 0 ≤ 2 * α)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hmul
  refine (norm_node_sub_avgNode_le xStar i).trans
    ((Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt ?_))
  exact (le_div_iff₀ (sub_pos.mpr (mixingBeta_lt_one hn hG hW))).mpr (by
    rw [mul_comm]; exact (one_sub_mixingBeta_mul_norm_sq_le_inner hn hG hW xStar).trans hinner_le)

/-- Lemma 1, asymptotic order form (`eq:errorDGD`):
`‖x_i^* - \bar{x}^*‖ ≤ C * sqrt(α / (1 - β))` with `C` independent of `α` and `W`. -/
theorem proxDgd_fixedPoint_consensus_error_order (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : ℝ), 0 < α → ∀ (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsAveragingMatrix G W),
        ∀ xStar : NetState n d, proxDgdOp W α f h xStar = xStar →
          ∀ i, ‖xStar i - avgNode xStar‖ ≤
            C * Real.sqrt (α / (1 - mixingBeta W hW.isHermitian hn)) := by
  obtain ⟨zOpt, hzOpt_top, hzOpt_min⟩ := hp.opt_nonempty
  choose c hc using hp.bdd_below
  refine ⟨Real.sqrt (2 * (optVal f h zOpt - ∑ j : Fin n, c j)), Real.sqrt_nonneg _,
    fun α hα W hW xStar hxStar i ↦ ?_⟩
  have hdiff_nn : 0 ≤ 2 * (optVal f h zOpt - ∑ j : Fin n, c j) := by
    linarith [EReal.coe_le_coe_iff.mp (show ((∑ j : Fin n, c j : ℝ) : EReal) ≤
      (optVal f h zOpt : EReal) from by
        rw [ereal_coe_sum, coe_optVal hp hzOpt_top, consensusObj_def, netObj_eq_sum]
        exact Finset.sum_le_sum fun j _ ↦ by simpa using hc j zOpt)]
  have hsqrt := (proxDgd_fixedPoint_consensus_error_sqrt hn hG hW hp c hc hzOpt_min hα
    hxStar).2 i
  rwa [show 2 * α * (optVal f h zOpt - ∑ j, c j) / (1 - mixingBeta W hW.isHermitian hn) =
    (2 * (optVal f h zOpt - ∑ j, c j)) * (α / (1 - mixingBeta W hW.isHermitian hn)) by ring,
    Real.sqrt_mul hdiff_nn] at hsqrt

end Lemma1

/-! ### Lemma 2: Improved Consensus Error and Objective Bounds Under Stronger Conditions -/

section Lemma2
variable {n d : ℕ}

private lemma isLowerSemicontinuous_netObj {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ} (hp : AsmProb f h L) :
    LowerSemicontinuous (netObj f h) := by
  rw [show netObj f h = fun x ↦ (netCost f x : EReal) + netReg h x from
    funext fun x ↦ by rw [netObj_def, TauCeti.erealCompositeObj_def]]
  exact (EReal.continuous_coe_iff.mpr (continuous_iff_continuousAt.mpr fun x ↦
    (hasGradientAt_netCost hp.f_hasGradientAt x).continuousAt)).lowerSemicontinuous
    |>.add' hp.netReg_lsc fun x ↦ EReal.continuousAt_add
      (Or.inr (hp.netReg_proper.ne_bot x)) (Or.inl (EReal.coe_ne_bot _))

private lemma isCompact_sublevel_netObj {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ} (hp : AsmProb f h L)
    (hcoer : ∀ i, Filter.Tendsto (fun x ↦ (f i x : EReal) + h i x)
      (Filter.cocompact (LocalSpace d)) (nhds (⊤ : EReal))) (B : ℝ) :
    IsCompact {x : NetState n d | netObj f h x ≤ (B : EReal)} := by
  let S : Set (NetState n d) := {x : NetState n d | netObj f h x ≤ (B : EReal)}
  have hS_closed : IsClosed S :=
    (lowerSemicontinuous_iff_isClosed_preimage.mp (isLowerSemicontinuous_netObj hp)) (B : EReal)
  choose c hc using hp.bdd_below
  have hcoord_bdd : ∀ i : Fin n, ∃ Rᵢ : ℝ, 0 ≤ Rᵢ ∧ ∀ x ∈ S, ‖x i‖ ≤ Rᵢ := fun i ↦ by
    let Bᵢ : ℝ := B - ∑ j ∈ Finset.univ.erase i, c j
    obtain ⟨Kᵢ, hKᵢ_comp, hKᵢ_sub⟩ := Filter.mem_cocompact.mp
      ((hcoer i).eventually (Ioi_mem_nhds (EReal.coe_lt_top (Bᵢ + 1))))
    obtain ⟨Rᵢ, hRᵢ_ball⟩ := hKᵢ_comp.isBounded.subset_closedBall (0 : LocalSpace d)
    refine ⟨max Rᵢ 0, le_max_right _ _, fun x hx ↦ ?_⟩
    have hxi_mem : x i ∈ Kᵢ := by
      by_contra hnot
      have h1 : ((Bᵢ + 1 : ℝ) : EReal) + ∑ j ∈ Finset.univ.erase i, (c j : EReal) ≤
          (f i (x i) : EReal) + h i (x i) +
          ∑ j ∈ Finset.univ.erase i, ((f j (x j) : EReal) + h j (x j)) :=
        add_le_add (le_of_lt (hKᵢ_sub hnot)) (Finset.sum_le_sum fun j _ ↦ hc j (x j))
      rw [← ereal_coe_sum, ← EReal.coe_add, show Bᵢ + 1 + ∑ j ∈ Finset.univ.erase i, c j =
        B + 1 by dsimp only [Bᵢ]; ring, Finset.add_sum_erase Finset.univ
        (fun j ↦ (f j (x j) : EReal) + h j (x j)) (Finset.mem_univ i), ← netObj_eq_sum x] at h1
      linarith [EReal.coe_le_coe_iff.mp (h1.trans hx)]
    exact (by simpa only [Metric.mem_closedBall, dist_zero_right] using
      hRᵢ_ball hxi_mem : ‖x i‖ ≤ Rᵢ).trans (le_max_left _ _)
  choose R _ hR_bd using hcoord_bdd
  refine (isCompact_closedBall (0 : NetState n d)
    (Real.sqrt (∑ i : Fin n, (R i) ^ 2))).of_isClosed_subset hS_closed fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x),
    PiLp.norm_sq_eq_of_L2]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (hR_bd i x hx) 2)

private lemma subgradient_netObjReal_of_proxDgdOp_eq_self {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {α : ℝ} (hα : 0 < α)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ}
    (hp : AsmProb f h L) (hdom : ∀ i y, h i y ≠ ⊤)
    {xStar : NetState n d} (hxStar : proxDgdOp W α f h xStar = xStar) (y : NetState n d) :
    ⟪-(α⁻¹ • (xStar - mixOp W xStar)), y - xStar⟫_ℝ ≤
      netObjReal f h y - netObjReal f h xStar := by
  have hreg_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (NetState n d))
    (((proxDgdOp_eq_self_tfae hW hα hp xStar).out 1 2).mp hxStar)
    ((netReg_ne_top_iff hp.h_ne_bot y).mpr fun i ↦ hdom i _)
  rw [innerₗ_apply_apply, penalizedSmoothGrad_def, neg_add, inner_add_right,
    inner_neg_right, inner_neg_right] at hreg_le
  have hf_le := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    fun z _ ↦ hasGradientAt_netCost hp.f_hasGradientAt z).mp
    (convexOn_netCost hp.f_convex) xStar (mem_univ _) y (mem_univ _)
  rw [netObjReal_def, netObjReal_def, TauCeti.compositeObj_def, TauCeti.compositeObj_def,
    show ⟪-(α⁻¹ • (xStar - mixOp W xStar)), y - xStar⟫_ℝ =
      -⟪y - xStar, α⁻¹ • (xStar - mixOp W xStar)⟫_ℝ by rw [inner_neg_left, real_inner_comm]]
  rw [← netGrad_def, real_inner_comm] at hf_le
  linarith

private lemma consensus_error_le_of_local_lipschitz_netObjReal (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hG : G.Connected) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {α : ℝ} (hα : 0 < α)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ}
    (hp : AsmProb f h L) (hdom : ∀ i y, h i y ≠ ⊤)
    {xStar : NetState n d} (hxStar : proxDgdOp W α f h xStar = xStar)
    {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ y ∈ Metric.closedBall xStar 1,
      |netObjReal f h y - netObjReal f h xStar| ≤ M * ‖y - xStar‖) (i : Fin n) :
    ‖xStar i - avgNode xStar‖ ≤ M * α / (1 - mixingBeta W hW.isHermitian hn) := by
  let v : NetState n d := -(α⁻¹ • (xStar - mixOp W xStar))
  have hv_le : ‖v‖ ≤ M := by
    by_cases hv0 : v = 0
    · rw [hv0, norm_zero]; exact hM
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let y : NetState n d := xStar + (‖v‖⁻¹) • v
      have hy_norm : ‖y - xStar‖ = 1 := by
        simp [y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), hv_pos.ne']
      have hinner : ⟪v, y - xStar⟫_ℝ = ‖v‖ := by
        rw [show y - xStar = (‖v‖⁻¹) • v by simp [y], real_inner_smul_right,
          real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hv_pos.ne', one_mul]
      have hlip_y := (le_abs_self _).trans (hlip y (by
        rw [Metric.mem_closedBall, dist_eq_norm, hy_norm]))
      rw [hy_norm, mul_one] at hlip_y
      exact hinner.symm.trans_le
        ((subgradient_netObjReal_of_proxDgdOp_eq_self hW hα hp hdom hxStar y).trans hlip_y)
  have hdiff : ‖xStar - mixOp W xStar‖ ≤ M * α := by
    rw [show ‖v‖ = α⁻¹ * ‖xStar - mixOp W xStar‖ by
      simp [v, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]] at hv_le
    rw [mul_comm]; exact (inv_mul_le_iff₀ hα).mp hv_le
  exact (norm_node_sub_avgNode_le xStar i).trans
    ((le_div_iff₀ (sub_pos.mpr (mixingBeta_lt_one hn hG hW))).mpr (by
      rw [mul_comm]
      exact (one_sub_mixingBeta_mul_norm_le_norm_sub_mixOp hn hG hW xStar).trans hdiff))

/-- Lemma 2, Part 1 (`lemma:stronggap`, `eq:betaDGD`): under `AsmProb` and `AsmStrongerCond`,
every fixed point `xStar` satisfies `‖xStar i - avgNode xStar‖ ≤ C * α / (1 - β)`. -/
theorem proxDgd_fixedPoint_strongGap_nonidentical (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) (hsc : AsmStrongerCond f h) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsAveragingMatrix G W) (α : ℝ), 0 < α →
        ∀ xStar : NetState n d, proxDgdOp W α f h xStar = xStar →
          ∀ i, ‖xStar i - avgNode xStar‖ ≤ C * α / (1 - mixingBeta W hW.isHermitian hn) := by
  rw [asmStrongerCond_def] at hsc
  rcases hsc with ⟨hdom, G₀, hG₀, hLip⟩ | ⟨hdom, hcoer⟩
  · refine ⟨Real.sqrt n * G₀, by positivity, fun W hW α hα xStar hxStar i ↦ ?_⟩
    refine consensus_error_le_of_local_lipschitz_netObjReal hn hG hW hα hp hdom hxStar
      (by positivity) (fun y _ ↦ ?_) i
    rw [netObjReal_eq_sum hp.h_ne_bot (fun j ↦ hdom j _),
      netObjReal_eq_sum hp.h_ne_bot (fun j ↦ hdom j _), ← Finset.sum_sub_distrib]
    have hcs : ∑ j : Fin n, ‖y j - xStar j‖ ≤ Real.sqrt n * ‖y - xStar‖ := by
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun _ : Fin n ↦ (1 : ℝ)) (fun j : Fin n ↦ ‖y j - xStar j‖)
      simpa [show ∑ j : Fin n, ‖y j - xStar j‖ ^ 2 = ‖y - xStar‖ ^ 2 by
        rw [PiLp.norm_sq_eq_of_L2]; simp, Real.sqrt_sq (norm_nonneg _)] using h1
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hLip j (y j) (xStar j)).trans ?_)
    rw [← Finset.mul_sum]; nlinarith
  · obtain ⟨zOpt, _, hzOpt_min⟩ := hp.opt_nonempty
    obtain ⟨R, hR_ball⟩ := (isCompact_sublevel_netObj hp hcoer (optVal f h zOpt)).isBounded
      |>.subset_closedBall (0 : NetState n d)
    let R' : ℝ := max R 0
    have hcvx : ConvexOn ℝ Set.univ (netObjReal f h) := by
      have hcv := TauCeti.convexOn_compositeObj (convexOn_netCost hp.f_convex)
        hp.netReg_convex hp.netReg_proper.ne_bot
      rwa [show {x : NetState n d | netReg h x ≠ ⊤} = Set.univ from
        Set.eq_univ_of_forall fun x ↦ (netReg_ne_top_iff hp.h_ne_bot x).mpr fun i ↦ hdom i _,
        show TauCeti.compositeObj (netCost f) (netReg h) = netObjReal f h from
          funext fun x ↦ (netObjReal_def f h x).symm] at hcv
    obtain ⟨M, hM_pos, hM_lip⟩ := exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact
      hcvx.locallyLipschitz (isCompact_closedBall (0 : NetState n d) (R' + 1))
    refine ⟨(M : ℝ), hM_pos.le, fun W hW α hα xStar hxStar i ↦ ?_⟩
    have hxStar_ball : xStar ∈ Metric.closedBall (0 : NetState n d) R' :=
      Metric.closedBall_subset_closedBall (le_max_left R 0)
        (hR_ball (netObj_le_optVal_of_proxDgdOp_eq_self hW hα hp hzOpt_min hxStar))
    refine consensus_error_le_of_local_lipschitz_netObjReal hn hG hW hα hp hdom hxStar hM_pos.le
      (fun y hy ↦ ?_) i
    have hy_big : y ∈ Metric.closedBall (0 : NetState n d) (R' + 1) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      rw [Metric.mem_closedBall, dist_zero_right] at hxStar_ball ⊢
      linarith [show ‖y‖ ≤ ‖y - xStar‖ + ‖xStar‖ by
        simpa only [sub_add_cancel] using norm_add_le (y - xStar) xStar]
    simpa [Real.dist_eq, dist_eq_norm] using hM_lip.dist_le_mul y hy_big xStar
      (Metric.closedBall_subset_closedBall (by linarith) hxStar_ball)

/-- Jensen inequality on `EReal` for identical proper convex regularizers `h i = h₀`:
`netReg h (consensusProj x) ≤ netReg h x`. -/
theorem netReg_consensusProj_le [NeZero n] {h : Fin n → LocalSpace d → EReal}
    {h₀ : LocalSpace d → EReal} (hid : ∀ i, h i = h₀)
    (hprop : TauCeti.IsProper h₀) (hconv : Convex ℝ {p : LocalSpace d × ℝ | h₀ p.1 ≤ p.2})
    (x : NetState n d) : netReg h (consensusProj x) ≤ netReg h x := by
  by_cases htop : netReg h x = ⊤
  · rw [htop]; exact le_top
  have hx_top : ∀ i : Fin n, h₀ (x i) ≠ ⊤ := fun i ↦ by
    have hne := (netReg_ne_top_iff (fun j z ↦ by rw [hid j]; exact hprop.ne_bot z) x).mp htop i
    rwa [hid i] at hne
  let r : Fin n → ℝ := fun i ↦ (h₀ (x i)).toReal
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hmem_epi : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (x i, r i) ∈ {p : LocalSpace d × ℝ | h₀ p.1 ≤ p.2} := fun i _ ↦ by
    simp only [Set.mem_ofPred_eq, r, EReal.coe_toReal (hx_top i) (hprop.ne_bot _), le_rfl]
  have hsum_epi := hconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
    (by simp [Finset.sum_const]) hmem_epi
  simp only [Set.mem_ofPred_eq, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_eq_mul] at hsum_epi
  rw [show (∑ i : Fin n, (n : ℝ)⁻¹ • x i) = avgNode x by rw [← Finset.smul_sum, avgNode_def],
    ← Finset.mul_sum] at hsum_epi
  calc netReg h (consensusProj x)
      = ∑ _i : Fin n, h₀ (avgNode x) := by simp [netReg_def, hid]
    _ ≤ ∑ _i : Fin n, (((n : ℝ)⁻¹ * ∑ j : Fin n, r j : ℝ) : EReal) :=
        Finset.sum_le_sum fun _ _ ↦ hsum_epi
    _ = ∑ j : Fin n, h₀ (x j) := by
        rw [← ereal_coe_sum, show ∑ _i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin n, r j = ∑ j : Fin n, r j
          by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
             rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul], ereal_coe_sum]
        exact Finset.sum_congr rfl fun j _ ↦ EReal.coe_toReal (hx_top j) (hprop.ne_bot _)
    _ = netReg h x := by simp [netReg_def, hid]

private lemma strongGap_identical_of_grad_bound (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) {h₀ : LocalSpace d → EReal} (hid : ∀ i, h i = h₀)
    {zOpt : LocalSpace d} (hzOpt : IsMinOn (consensusObj f h) Set.univ zOpt)
    {C : ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ (W : Matrix (Fin n) (Fin n) ℝ), IsAveragingMatrix G W → ∀ α : ℝ, 0 < α →
      ∀ xStar : NetState n d, proxDgdOp W α f h xStar = xStar → ‖netGrad f xStar‖ ≤ C) :
    ∀ (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsAveragingMatrix G W) (α : ℝ), 0 < α →
      ∀ xStar : NetState n d, proxDgdOp W α f h xStar = xStar →
        let β := mixingBeta W hW.isHermitian hn
        let Lmax := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ L
        (∀ i, ‖xStar i - avgNode xStar‖ ≤ C * α / (1 - β)) ∧
          netObj f h (consensusProj xStar) ≤ (optVal f h zOpt : EReal) +
            (((α / (1 - β) + Lmax * α ^ 2 / (2 * (1 - β) ^ 2)) * C ^ 2 : ℝ) : EReal) := by
  have _ : NeZero n := ⟨by omega⟩
  intro W hW α hα xStar hxStar; dsimp only
  set β := mixingBeta W hW.isHermitian hn
  set Lmax := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ L
  have h1β : 0 < 1 - β := sub_pos.mpr (mixingBeta_lt_one hn hG hW)
  have hg_le : ‖netGrad f xStar‖ ≤ C := hgrad W hW α hα xStar hxStar
  have hcons_norm : ‖xStar - consensusProj xStar‖ ≤ α * C / (1 - β) := by
    let γ : ℝ≥0 := Real.toNNReal α
    have hγ : 0 < γ := Real.toNNReal_pos.mpr hα
    let yStar : NetState n d := TauCeti.proximalMap (netReg h) γ (consensusProj xStar)
    have hyStar_eq : yStar = consensusVec n (TauCeti.proximalMap h₀ γ (avgNode xStar)) :=
      PiLp.ext fun i ↦ by
        dsimp only [yStar]
        rw [proximalMap_netReg_apply hp.h_proper hp.h_lsc hp.h_convex hγ, consensusProj_apply,
          hid i, consensusVec_apply]
    have htri : ‖xStar - consensusProj xStar‖ ≤
        β * ‖xStar - consensusProj xStar‖ + α * ‖netGrad f xStar‖ := by
      have hx_eq : xStar =
          TauCeti.proximalMap (netReg h) γ (mixOp W xStar - α • netGrad f xStar) :=
        hxStar.symm.trans (proxDgdOp_def W α f h xStar)
      have harg : (mixOp W xStar - α • netGrad f xStar) - consensusProj xStar =
          mixOp W (xStar - consensusProj xStar) - α • netGrad f xStar := by
        rw [map_sub, mixOp_consensusProj hW xStar]; abel
      have hlip : ‖xStar - yStar‖ ≤
          ‖mixOp W (xStar - consensusProj xStar) - α • netGrad f xStar‖ := by
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← hx_eq, harg] using
          (TauCeti.lipschitzWith_proximalMap hp.netReg_proper hp.netReg_convex hp.netReg_lsc
            hγ).dist_le_mul (mixOp W xStar - α • netGrad f xStar) (consensusProj xStar)
      refine (by rw [hyStar_eq]; exact norm_sub_consensusProj_le_norm_sub_consensusVec xStar _ :
        ‖xStar - consensusProj xStar‖ ≤ ‖xStar - yStar‖).trans (hlip.trans ?_)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hα.le]
      exact add_le_add (norm_mixOp_sub_consensusProj_le hn hG hW xStar) le_rfl
    exact (le_div_iff₀ h1β).mpr (by nlinarith)
  refine ⟨fun i ↦ (norm_node_sub_avgNode_le xStar i).trans (hcons_norm.trans_eq (by ring)), ?_⟩
  let Mmax : ℝ≥0 := ⟨Lmax, (hp.smooth_pos ⟨0, by omega⟩).le.trans
    (Finset.le_sup' L (Finset.mem_univ _))⟩
  have hL_net : LipschitzWith Mmax (netGrad f) := by
    rw [show netGrad f = fun x : NetState n d ↦ WithLp.toLp 2 fun i ↦ gradient (f i) (x i) from
      funext fun x ↦ netGrad_def f x]
    exact lipschitzWith_netGrad (fun i ↦ hp.lipschitzWith_grad i) fun i ↦
      NNReal.coe_le_coe.mp (Finset.le_sup' L (Finset.mem_univ i))
  have hsmooth := TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq
    ⟨Mmax.coe_nonneg,
      fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (by simpa only [← netGrad_def] using hasGradientAt_netCost hp.f_hasGradientAt z),
      fun u v ↦ by simpa [dist_eq_norm] using hL_net.dist_le_mul u v⟩
    xStar (consensusProj xStar)
  have hinner_le : ⟪netGrad f xStar, consensusProj xStar - xStar⟫_ℝ ≤ α / (1 - β) * C ^ 2 :=
    ((norm_sub_rev xStar (consensusProj xStar) ▸
      real_inner_le_norm (netGrad f xStar) (consensusProj xStar - xStar)).trans
      (mul_le_mul hg_le hcons_norm (norm_nonneg _) hC)).trans_eq (by ring)
  have hquad_le : (Mmax : ℝ) / 2 * ‖consensusProj xStar - xStar‖ ^ 2 ≤
      Lmax * α ^ 2 / (2 * (1 - β) ^ 2) * C ^ 2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg _) (norm_sub_rev xStar _ ▸ hcons_norm) 2) (by positivity)).trans_eq (by
      rw [show (Mmax : ℝ) = Lmax from rfl]; field_simp)
  let D : ℝ := (α / (1 - β) + Lmax * α ^ 2 / (2 * (1 - β) ^ 2)) * C ^ 2
  calc netObj f h (consensusProj xStar)
      = (netCost f (consensusProj xStar) : EReal) +
          netReg h (consensusProj xStar) := by rw [netObj_def, TauCeti.erealCompositeObj_def]
    _ ≤ ((netCost f xStar + D : ℝ) : EReal) + netReg h xStar :=
        add_le_add (EReal.coe_le_coe_iff.mpr (by dsimp only [D]; linarith))
          (netReg_consensusProj_le hid (by rw [← hid 0]; exact hp.h_proper 0)
            (by rw [← hid 0]; exact hp.h_convex 0) xStar)
    _ = netObj f h xStar + (D : EReal) := by
        rw [EReal.coe_add, add_right_comm, netObj_def, TauCeti.erealCompositeObj_def]
    _ ≤ (optVal f h zOpt : EReal) + (D : EReal) :=
        add_le_add (netObj_le_optVal_of_proxDgdOp_eq_self hW hα hp hzOpt hxStar) le_rfl

private lemma norm_gradient_le_of_lipschitz {f : LocalSpace d → ℝ}
    (hf : Differentiable ℝ f) {G₀ : ℝ} (hG₀ : 0 ≤ G₀) (hlip : ∀ x y, |f x - f y| ≤ G₀ * ‖x - y‖)
    (x : LocalSpace d) : ‖gradient f x‖ ≤ G₀ := by
  set g : LocalSpace d := gradient f x
  by_cases hg0 : g = 0
  · rw [hg0, norm_zero]; exact hG₀
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • g)) ⟪g, g⟫_ℝ 0 := by
    have hfd : HasFDerivAt f (innerSL ℝ g) (x + (0 : ℝ) • g) := by
      simpa using hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf x).hasGradientAt
    have hl : HasDerivAt (fun t : ℝ ↦ x + t • g) g 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add x
    simpa [Function.comp_def, innerSL_apply_apply] using hfd.comp_hasDerivAt (0 : ℝ) hl
  have hlim : Filter.Tendsto (slope (fun t : ℝ ↦ f (x + t • g)) 0) (𝓝[>] 0) (𝓝 (‖g‖ ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq]
    exact (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  have hbd : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (fun s : ℝ ↦ f (x + s • g)) 0 t ≤ G₀ * ‖g‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    rw [slope_def_field, zero_smul, add_zero, sub_zero, div_le_iff₀ ht_pos]
    have h1 := (le_abs_self _).trans (hlip (x + t • g) x)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at h1; linarith
  exact le_of_mul_le_mul_right (by nlinarith [le_of_tendsto hlim hbd]) hg_pos

/-- Lemma 2, Part 2 (`lemma:stronggap`, `eq:betaDGD`, `eq:funcave`): under `AsmProb` and
`AsmIdenticalStrongCond`, both `O(α / (1 - β))` consensus error and averaged-state objective gap
hold with `C` independent of `α` and `W`. -/
theorem proxDgd_fixedPoint_strongGap_identical (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) (hid : AsmIdenticalStrongCond f h)
    {zOpt : LocalSpace d} (hzOpt : IsMinOn (consensusObj f h) Set.univ zOpt) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsAveragingMatrix G W) (α : ℝ), 0 < α →
        ∀ xStar : NetState n d, proxDgdOp W α f h xStar = xStar →
          let β := mixingBeta W hW.isHermitian hn
          let Lmax := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ L
          (∀ i, ‖xStar i - avgNode xStar‖ ≤ C * α / (1 - β)) ∧
            netObj f h (consensusProj xStar) ≤ (optVal f h zOpt : EReal) +
              (((α / (1 - β) + Lmax * α ^ 2 / (2 * (1 - β) ^ 2)) * C ^ 2 : ℝ) : EReal) := by
  rw [asmIdenticalStrongCond_def] at hid; rcases hid with ⟨⟨h₀, hid_h⟩, hcases⟩
  have _ : NeZero n := ⟨by omega⟩
  rcases hcases with ⟨fLow, hLow, hbdd⟩ | ⟨G₀, hG₀, hLip⟩ | hcoer
  · let Lmax : ℝ := Finset.univ.sup' Finset.univ_nonempty L
    have hLmax_pos : 0 < Lmax := (hp.smooth_pos 0).trans_le (Finset.le_sup' L (Finset.mem_univ 0))
    refine ⟨Real.sqrt (2 * Lmax * (optVal f h zOpt - (n : ℝ) * (fLow + hLow))), Real.sqrt_nonneg _,
      strongGap_identical_of_grad_bound hn hG hp hid_h hzOpt (Real.sqrt_nonneg _)
        fun W hW α hα xStar hxStar ↦ ?_⟩
    have hcoord : ∀ i : Fin n, ‖gradient (f i) (xStar i)‖ ^ 2 ≤ 2 * Lmax * (f i (xStar i) - fLow) :=
      fun i ↦ by
        have hLi := hp.smooth_pos i
        have hsm := TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq
          ⟨hLi.le, fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hp.f_hasGradientAt i z),
            hp.f_smooth i⟩ (xStar i) (xStar i - (L i)⁻¹ • gradient (f i) (xStar i))
        simp only [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, norm_neg, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hLi.le), mul_pow] at hsm
        have h1 : -(L i)⁻¹ * ‖gradient (f i) (xStar i)‖ ^ 2 +
            L i / 2 * ((L i)⁻¹ ^ 2 * ‖gradient (f i) (xStar i)‖ ^ 2) =
            -((2 * L i)⁻¹ * ‖gradient (f i) (xStar i)‖ ^ 2) := by field_simp; ring
        have hmul : ‖gradient (f i) (xStar i)‖ ^ 2 ≤ 2 * L i * (f i (xStar i) - fLow) := by
          nlinarith [(hbdd i (xStar i - (L i)⁻¹ • gradient (f i) (xStar i))).1,
            mul_inv_cancel₀ (show 2 * L i ≠ 0 by positivity)]
        exact hmul.trans (mul_le_mul_of_nonneg_right
          (by linarith [Finset.le_sup' L (Finset.mem_univ i)]) (by linarith [(hbdd i (xStar i)).1]))
    have hnet_sq : ‖netGrad f xStar‖ ^ 2 ≤
        2 * Lmax * (netCost f xStar - (n : ℝ) * fLow) := by
      rw [PiLp.norm_sq_eq_of_L2]; simp only [netGrad_apply]
      exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by
        rw [← Finset.mul_sum]; simp [netCost_def, Finset.sum_sub_distrib])
    have hcost_le : netCost f xStar ≤ optVal f h zOpt - (n : ℝ) * hLow := by
      have hreg : (((n : ℝ) * hLow : ℝ) : EReal) ≤ netReg h xStar := by
        rw [show ((n : ℝ) * hLow : ℝ) = ∑ _ : Fin n, hLow by simp, ereal_coe_sum, netReg_def]
        exact Finset.sum_le_sum fun i _ ↦ (hbdd i (xStar i)).2
      linarith [EReal.coe_le_coe_iff.mp (show
          ((netCost f xStar + (n : ℝ) * hLow : ℝ) : EReal) ≤
            (optVal f h zOpt : EReal) from by
        rw [EReal.coe_add]
        exact (add_le_add le_rfl hreg).trans (by
          rw [← TauCeti.erealCompositeObj_def, ← netObj_def]
          exact netObj_le_optVal_of_proxDgdOp_eq_self hW hα hp hzOpt hxStar))]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt
      (hnet_sq.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))))
  · let C : ℝ := Real.sqrt n * G₀
    refine ⟨C, by positivity, strongGap_identical_of_grad_bound hn hG hp hid_h hzOpt
      (by positivity) fun W hW α hα xStar hxStar ↦ ?_⟩
    refine (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
      ((Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity)))
    rw [PiLp.norm_sq_eq_of_L2]; simp only [netGrad_apply]
    exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradient_le_of_lipschitz (hp.f_diff i) hG₀ (hLip i) (xStar i)) 2).trans_eq
      (by simp [C, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)])
  · obtain ⟨z₀, hz₀_top, _⟩ := hp.opt_nonempty
    obtain ⟨xMax, _, hxMax⟩ := (isCompact_sublevel_netObj hp hcoer (optVal f h zOpt)).exists_isMaxOn
      ⟨consensusVec n zOpt, by
        rw [Set.mem_ofPred_eq, ← consensusObj_def,
          coe_optVal hp (ne_top_of_le_ne_top hz₀_top (hzOpt (mem_univ z₀)))]⟩
      (continuous_netGrad hp).norm.continuousOn
    exact ⟨‖netGrad f xMax‖, norm_nonneg _, strongGap_identical_of_grad_bound hn hG hp hid_h hzOpt
      (norm_nonneg _) fun W hW α hα xStar hxStar ↦
        hxMax (netObj_le_optVal_of_proxDgdOp_eq_self hW hα hp hzOpt hxStar)⟩

end Lemma2

/-! ### Appendix A: Existence of Penalized Minimizers for Least-Squares Objectives -/

section LeastSquares
variable {n d : ℕ}

/-- Local least-squares objective $f_i(x) = \|A_i x - b_i\|^2$ (`append:qpoptsolexist`). -/
noncomputable def leastSquaresSmooth (m : Fin n → ℕ)
    (A : ∀ i, Matrix (Fin (m i)) (Fin d) ℝ) (b : ∀ i, LocalSpace (m i))
    (i : Fin n) (x : LocalSpace d) : ℝ :=
  ‖WithLp.toLp 2 (A i *ᵥ x.ofLp) - b i‖ ^ 2

theorem leastSquaresSmooth_def (m : Fin n → ℕ)
    (A : ∀ i, Matrix (Fin (m i)) (Fin d) ℝ) (b : ∀ i, LocalSpace (m i))
    (i : Fin n) (x : LocalSpace d) :
    leastSquaresSmooth m A b i x = ‖WithLp.toLp 2 (A i *ᵥ x.ofLp) - b i‖ ^ 2 := by
  unfold leastSquaresSmooth; rfl

/-- Block-diagonal linear operator $A = \mathrm{diag}(A_1, \dots, A_n)$ on `NetState n d`. -/
noncomputable def leastSquaresOp (m : Fin n → ℕ) (A : ∀ i, Matrix (Fin (m i)) (Fin d) ℝ) :
    NetState n d →L[ℝ] PiLp 2 (fun i : Fin n ↦ LocalSpace (m i)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ Matrix.toEuclideanLin (A i) (x i)
      map_add' := fun x y ↦ PiLp.ext fun i ↦ by simp
      map_smul' := fun c x ↦ PiLp.ext fun i ↦ by simp }

theorem leastSquaresOp_def (m : Fin n → ℕ) (A : ∀ i, Matrix (Fin (m i)) (Fin d) ℝ) :
    leastSquaresOp m A = LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ Matrix.toEuclideanLin (A i) (x i)
        map_add' := fun x y ↦ PiLp.ext fun i ↦ by simp
        map_smul' := fun c x ↦ PiLp.ext fun i ↦ by simp } := by unfold leastSquaresOp; rfl

@[simp] theorem leastSquaresOp_apply (m : Fin n → ℕ) (A : ∀ i, Matrix (Fin (m i)) (Fin d) ℝ)
    (x : NetState n d) (i : Fin n) :
    leastSquaresOp m A x i = Matrix.toEuclideanLin (A i) (x i) := by rw [leastSquaresOp_def]; rfl

private lemma adjoint_eq_self_of_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) :
    ContinuousLinearMap.adjoint T = T := ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦
  by rw [ContinuousLinearMap.adjoint_inner_right, hT]

private lemma range_eq_ker_orthogonal_of_selfAdjoint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →L[ℝ] E} (hT : ContinuousLinearMap.adjoint T = T) :
    LinearMap.range (T : E →ₗ[ℝ] E) = (LinearMap.ker (T : E →ₗ[ℝ] E))ᗮ := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro y ⟨u, rfl⟩; rw [Submodule.mem_orthogonal]; intro z hz; change ⟪z, T u⟫_ℝ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, hT,
      show T z = 0 from LinearMap.mem_ker.mp hz, inner_zero_left]
  · linarith [LinearMap.finrank_range_add_finrank_ker (T : E →ₗ[ℝ] E),
      Submodule.finrank_add_finrank_orthogonal (LinearMap.ker (T : E →ₗ[ℝ] E))]

/-- Exact normal-equation range membership `\label{eq:Atbinrange}` (`append:qpoptsolexist`,
`arxiv.tex:1296`): `A^T b ∈ Range(2 A^T A + (I - W)/α)`. -/
theorem leastSquares_normalEq_mem_range_rhs {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {α : ℝ} (hα : 0 < α)
    (m : Fin n → ℕ) (A : ∀ i, Matrix (Fin (m i)) (Fin d) ℝ) (b : ∀ i, LocalSpace (m i)) :
    (leastSquaresOp m A).adjoint (WithLp.toLp 2 b) ∈
      LinearMap.range (((2 : ℝ) • ((leastSquaresOp m A).adjoint ∘L leastSquaresOp m A) +
        α⁻¹ • (ContinuousLinearMap.id ℝ (NetState n d) - mixOp W) :
        NetState n d →L[ℝ] NetState n d) : NetState n d →ₗ[ℝ] NetState n d) := by
  let M := leastSquaresOp m A
  let P : NetState n d →L[ℝ] NetState n d := M.adjoint ∘L M
  let L : NetState n d →L[ℝ] NetState n d := ContinuousLinearMap.id ℝ (NetState n d) - mixOp W
  let Q : NetState n d →L[ℝ] NetState n d := (2 : ℝ) • P + α⁻¹ • L
  have hP_symm : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := fun x y ↦ by
    simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
  have hL_symm : ∀ x y, ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ := fun x y ↦ by
    simp only [L, sub_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right,
      mixOp_symm_inner hW.isSymm]
  have hQ_adj := @adjoint_eq_self_of_symm _ _ _ _ Q fun x y ↦ by
    simp only [Q, add_apply, smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hP_symm, hL_symm]
  have hker : LinearMap.ker (Q : NetState n d →ₗ[ℝ] NetState n d) ≤
      LinearMap.ker (P : NetState n d →ₗ[ℝ] NetState n d) := fun x hx ↦ by
    have h0 : ⟪x, Q x⟫_ℝ = 0 := by rw [show Q x = 0 from LinearMap.mem_ker.mp hx, inner_zero_right]
    have hsplit : ⟪x, Q x⟫_ℝ = 2 * ‖M x‖ ^ 2 + α⁻¹ * ⟪x, L x⟫_ℝ := by
      simp only [Q, P, add_apply, smul_apply, inner_add_right, real_inner_smul_right,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    have hLx : 0 ≤ ⟪x, L x⟫_ℝ := inner_sub_mixOp_nonneg hW x
    have hMx : M x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg ‖M x‖, mul_nonneg (inv_nonneg.mpr hα.le) hLx]))
    change P x = 0; rw [show P x = M.adjoint (M x) from rfl, hMx, map_zero]
  rw [range_eq_ker_orthogonal_of_selfAdjoint hQ_adj]
  refine Submodule.orthogonal_le hker ((Submodule.mem_orthogonal _ _).mpr fun z hz ↦ ?_)
  have hMz : M z = 0 := by
    simpa only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] using
      (by rw [show P z = 0 from LinearMap.mem_ker.mp hz, inner_zero_right] : ⟪z, P z⟫_ℝ = 0)
  rw [ContinuousLinearMap.adjoint_inner_right, hMz, inner_zero_left]

/-- Normal-equation range membership (`append:qpoptsolexist`, `arxiv.tex:1294`) for the right-hand
side `2 A^T b`. -/
theorem leastSquares_normalEq_mem_range {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {α : ℝ} (hα : 0 < α)
    (m : Fin n → ℕ) (A : ∀ i, Matrix (Fin (m i)) (Fin d) ℝ) (b : ∀ i, LocalSpace (m i)) :
    (2 : ℝ) • ((leastSquaresOp m A).adjoint (WithLp.toLp 2 b)) ∈
      LinearMap.range (((2 : ℝ) • ((leastSquaresOp m A).adjoint ∘L leastSquaresOp m A) +
        α⁻¹ • (ContinuousLinearMap.id ℝ (NetState n d) - mixOp W) :
        NetState n d →L[ℝ] NetState n d) : NetState n d →ₗ[ℝ] NetState n d) :=
  Submodule.smul_mem _ (2 : ℝ) (leastSquares_normalEq_mem_range_rhs hW hα m A b)

private lemma hasGradientAt_norm_sub_sq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) (c : F) (x : E) :
    HasGradientAt (fun z ↦ ‖T z - c‖ ^ 2) ((2 : ℝ) • T.adjoint (T x - c)) x := by
  have hT : HasFDerivAt (fun z ↦ T z - c) T x := T.hasFDerivAt.sub_const c
  have hfd : HasFDerivAt (fun z ↦ ⟪T z - c, T z - c⟫_ℝ) (innerSL ℝ ((2 : ℝ) • T.adjoint (T x - c)))
      x := by
    refine (hT.inner ℝ hT).congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      innerSL_apply_apply, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    rw [real_inner_comm (T x - c) (T v), two_mul]
  simp_rw [real_inner_self_eq_norm_sq] at hfd
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfd

private lemma convexOn_norm_sub_sq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (c : F) : ConvexOn ℝ Set.univ (fun z ↦ ‖T z - c‖ ^ 2) :=
  (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    fun z _ ↦ hasGradientAt_norm_sub_sq T c z).mpr fun x _ y _ ↦ by
    rw [← smul_sub, ← map_sub, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      show (T y - c) - (T x - c) = T (y - x) by rw [map_sub]; abel, real_inner_self_eq_norm_sq]
    positivity

/-- Appendix A (`append:qpoptsolexist`): for any averaging matrix `W`, `leastSquaresSmooth m A b`
with `h ≡ 0` satisfies `AsmOptSolExist W (leastSquaresSmooth m A b) (fun _ _ ↦ 0)`. -/
theorem asmOptSolExist_of_leastSquares {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    (m : Fin n → ℕ) (A : ∀ i, Matrix (Fin (m i)) (Fin d) ℝ) (b : ∀ i, LocalSpace (m i)) :
    AsmOptSolExist W (leastSquaresSmooth m A b) (fun _ _ ↦ 0) := by
  rw [asmOptSolExist_iff]; intro α hα
  let M := leastSquaresOp m A
  let bv : PiLp 2 (fun i : Fin n ↦ LocalSpace (m i)) := WithLp.toLp 2 b
  let Q : NetState n d →L[ℝ] NetState n d :=
    (2 : ℝ) • (M.adjoint ∘L M) + α⁻¹ • (ContinuousLinearMap.id ℝ (NetState n d) - mixOp W)
  obtain ⟨xStar, hxStar⟩ := leastSquares_normalEq_mem_range hW hα m A b
  have hcost_eq : netCost (leastSquaresSmooth m A b) = fun x ↦ ‖M x - bv‖ ^ 2 :=
    funext fun x ↦ by
      rw [netCost_def, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [leastSquaresSmooth_def, PiLp.sub_apply, leastSquaresOp_apply, Matrix.toLpLin_apply]
  have hf_eq : ∀ i, leastSquaresSmooth m A b i =
      fun z ↦ ‖(Matrix.toEuclideanLin (A i)).toContinuousLinearMap z - b i‖ ^ 2 := fun i ↦
    funext fun z ↦ by
      rw [leastSquaresSmooth_def, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
  have hf_diff : ∀ i, Differentiable ℝ (leastSquaresSmooth m A b i) := fun i x ↦ by
    rw [hf_eq i]; exact (hasGradientAt_norm_sub_sq _ (b i) x).differentiableAt
  have hf_cvx : ∀ i, ConvexOn ℝ Set.univ (leastSquaresSmooth m A b i) := fun i ↦ by
    rw [hf_eq i]; exact convexOn_norm_sub_sq _ (b i)
  have hnet_eq : netGrad (leastSquaresSmooth m A b) xStar = (2 : ℝ) • M.adjoint (M xStar - bv) := by
    have h1 := hasGradientAt_netCost (fun i z ↦ (hf_diff i z).hasGradientAt) xStar
    rw [← netGrad_def] at h1
    exact h1.unique (by rw [hcost_eq]; exact hasGradientAt_norm_sub_sq M bv xStar)
  have hpen_grad0 : penalizedSmoothGrad W α (leastSquaresSmooth m A b) xStar = 0 := by
    rw [penalizedSmoothGrad_def, hnet_eq, map_sub, smul_sub,
      show ((2 : ℝ) • M.adjoint (M xStar) - (2 : ℝ) • M.adjoint bv) +
          α⁻¹ • (xStar - mixOp W xStar) = Q xStar - (2 : ℝ) • M.adjoint bv from by
        simp only [Q, add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply]; abel,
      show Q xStar = (2 : ℝ) • M.adjoint bv from hxStar, sub_self]
  refine ⟨xStar, fun y hy ↦ ?_⟩
  simp only [penalizedObj_def, show netReg (fun (_ : Fin n) (_ : LocalSpace d) ↦ (0 : EReal)) = 0
    from funext fun z ↦ by simp [netReg_def], TauCeti.erealCompositeObj_zero_right]
  exact EReal.coe_le_coe_iff.mpr ((isMinOn_iff_gradient_eq_zero_of_convexOn
    (convexOn_penalizedSmooth hW hα hf_cvx)
    (hasGradientAt_penalizedSmooth hW.isSymm hα.ne' hf_diff) xStar).mpr hpen_grad0 hy)

end LeastSquares

end Papers.arxiv_2312_06508
