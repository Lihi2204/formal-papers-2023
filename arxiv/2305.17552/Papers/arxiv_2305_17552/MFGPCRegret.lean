module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Arushi Gupta, Wenhan Xia, Karan
   Singh, Elad Hazan, "Online Nonstochastic Model-Free Reinforcement Learning", arXiv:2305.17552
   (v1), https://arxiv.org/abs/2305.17552. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Disturbance.Basic
public import Papers.arxiv_2305_17552.BanditGPC
public import Papers.arxiv_2305_17552.BanditGPCProb
public import Papers.arxiv_2305_17552.BanditGPCTunedConsts
public import Papers.arxiv_2305_17552.BanditGPCUntunedRegret
public import Papers.arxiv_2305_17552.ErrataCounterexamples
public import Papers.arxiv_2305_17552.MFGPCReduction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Papers.arxiv_2305_17552.BanditGPCRegret
import Papers.arxiv_2305_17552.BanditGPCSmoothness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model-Free GPC Regret Bounds (`thm`, `thm:main_appendix`)

Formalization of the end-to-end Model-Free Gradient Perturbation Controller (`MF-GPC`) regret
bounds under invertible pseudo-disturbance transformations `wHat_t = Tmat w_t` from Ghai, Gupta,
Xia, Singh, and Hazan (*Online Nonstochastic Model-Free Reinforcement Learning*,
arXiv:2305.17552v1), verified under standard Lean axioms. Specializations to PD Class II and
PD Class III and a joint `Fin 2` witness live in `Papers.arxiv_2305_17552.MFGPCSpecializations`.

## Main declarations

- `Papers.arxiv_2305_17552.mfgpcExpectedCost`,
  `Papers.arxiv_2305_17552.mfgpcExpectedCost_def`: expected cumulative MF-GPC stage cost over
  `Finset.range T`.
- `Papers.arxiv_2305_17552.mfgpc_regret_convex_unrescaled`,
  `Papers.arxiv_2305_17552.mfgpc_regret_smooth_unrescaled`: MF-GPC expected regret bounds at
  the exact unrescaled step size `η` and exploration radius `δ` stated in `thm:main_appendix`
  (`proofs.tex:8`), with explicit polynomial dependence on `max (max ‖Tmat‖ ‖Tmat⁻¹‖) 1`.
- `Papers.arxiv_2305_17552.mfgpc_regret_convex`,
  `Papers.arxiv_2305_17552.mfgpc_regret_smooth`: MF-GPC expected regret bounds with step size
  rescaled by `‖Tmat‖⁻²`, whose polynomial prefactor depends solely on `condMat Tmat`
  (`thm` / `thm:main_appendix`).

## Source correspondence

- `algorithm.tex`: `\label{algo:generic}` and `\label{thm}`
  (lines 13--49).
- `proofs.tex`: `\label{thm:main_appendix}` and its proof
  (lines 7--20).

## Formalization notes

See `Papers/arxiv_2305_17552/README.md` (`## Formalization Notes`, Item 1 on comparator-set and
step-size scaling in
`\label{thm:main_appendix}` and Item 3 on the two-sided stage-cost bound).
-/

public section

namespace Papers.arxiv_2305_17552

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator RealInnerProductSpace Topology

/-! ### 1. Expected MF-GPC Cost Shorthand and Master Similarity Regret Bounds -/

section SimilarityMaster

/-- Expected cumulative stage cost incurred by MF-GPC over `Finset.range T`. -/
@[expose] noncomputable def mfgpcExpectedCost (T dx du h : ℕ)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ) : ℝ :=
  ∫ ω, (∑ t ∈ Finset.range T,
      c t (mfgpcState T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω)
        (mfgpcControl T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω))
    ∂banditMeasure T h du

/-- Definitional unfolding of `mfgpcExpectedCost`. -/
theorem mfgpcExpectedCost_def (T dx du h : ℕ)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ) :
    mfgpcExpectedCost T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ =
      ∫ ω, (∑ t ∈ Finset.range T,
          c t (mfgpcState T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω)
            (mfgpcControl T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω))
        ∂banditMeasure T h du := rfl

private lemma stateEnvelope_mono_R {κ α W δ R₁ R₂ : ℝ}
    (hκ : 0 ≤ κ) (hα : 0 < α) (hW : 0 ≤ W) (hR : R₁ ≤ R₂) :
    stateEnvelope κ α W δ R₁ ≤ stateEnvelope κ α W δ R₂ := by
  rw [stateEnvelope_def, stateEnvelope_def, controlEnvelope_def, controlEnvelope_def]
  exact max_le_max_right 1 (by gcongr)

private lemma mfgpc_integral_cost_eq_banditGpc_chk {T dx du h : ℕ} [NeZero dx]
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    {Tmat : Matrix (Fin dx) (Fin dx) ℝ} (hTmat : IsUnit Tmat)
    (hwHat : ∀ k : ℤ, wHat k = Optimization.matMulVecEuc Tmat (w k)) (κ α R : ℝ)
    (hKne : (frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R).Nonempty)
    (hKc : IsClosed (frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R))
    (hKconv : Convex ℝ (frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R))
    (hKne_chk : (frobEquiv h du dx '' dacComparatorSetScaled h dx du (√(condMat Tmat) * κ) α
      (‖Tmat‖ * R / (condMat Tmat) ^ 2)).Nonempty)
    (hKc_chk : IsClosed (frobEquiv h du dx '' dacComparatorSetScaled h dx du
      (√(condMat Tmat) * κ) α (‖Tmat‖ * R / (condMat Tmat) ^ 2)))
    (hKconv_chk : Convex ℝ (frobEquiv h du dx '' dacComparatorSetScaled h dx du
      (√(condMat Tmat) * κ) α (‖Tmat‖ * R / (condMat Tmat) ^ 2)))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ) :
    let s := ‖Tmat‖; let S := s⁻¹ • Tmat; let Sinv := s • Tmat⁻¹
    let plant_chk := similarityPlant S Sinv plant; let c_chk := similarityCost Sinv c
    let w_chk := fun k : ℤ ↦ Optimization.matMulVecEuc S (w k)
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    let K_chk := frobEquiv h du dx '' dacComparatorSetScaled h dx du (√(condMat Tmat) * κ) α
      (s * R / (condMat Tmat) ^ 2)
    mfgpcExpectedCost T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ =
      banditGpcExpectedCost T dx du h plant_chk c_chk w_chk K_chk hKne_chk hKc_chk hKconv_chk
        (s • M₀) (η * s ^ 2) δ := by
  intro s S Sinv plant_chk c_chk w_chk K K_chk
  rw [mfgpcExpectedCost_def, banditGpcExpectedCost_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ Finset.sum_congr rfl fun t _ ↦ ?_)
  exact (mfgpc_eq_similarity_banditGpc T dx du h plant c w wHat hTmat hwHat κ α R
    hKne hKc hKconv hKne_chk hKc_chk hKconv_chk M₀ η δ t ω).2.2.2.1.symm

private lemma sInf_similarityCost_le_unscaled {T dx du h : ℕ} [NeZero dx]
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {Tmat : Matrix (Fin dx) (Fin dx) ℝ} (hTmat : IsUnit Tmat)
    {κ α W R C D_xu : ℝ} (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hTinv : ‖Tmat⁻¹‖ ≤ R)
    (hXD0 : stateEnvelope (√(condMat Tmat) * κ) α W 0 (‖Tmat‖ * R / (condMat Tmat) ^ 2) ≤ D_xu)
    (hc_bound : ∀ t x u, ‖x‖ ≤ condMat Tmat * D_xu → ‖u‖ ≤ condMat Tmat * D_xu →
      |c t x u| ≤ C * max ((condMat Tmat * D_xu) ^ 2) 1) :
    let S := ‖Tmat‖⁻¹ • Tmat
    let Sinv := ‖Tmat‖ • Tmat⁻¹
    let plant_chk := similarityPlant S Sinv plant
    let c_chk := similarityCost Sinv c
    let w_chk := fun k : ℤ ↦ Optimization.matMulVecEuc S (w k)
    let κ_chk := √(condMat Tmat) * κ
    let R_chk := ‖Tmat‖ * R / (condMat Tmat) ^ 2
    dacComparatorInfCost T dx du h plant_chk c_chk w_chk
        (dacComparatorSetScaled h dx du κ_chk α R_chk) ≤
      dacComparatorInfCost T dx du h plant c w (Optimization.dacComparatorSet h dx du κ α) := by
  intro S Sinv plant_chk c_chk w_chk κ_chk R_chk
  rw [dacComparatorInfCost_def, dacComparatorInfCost_def]
  have hcond1 : 1 ≤ condMat Tmat := one_le_condMat hTmat
  have hκ_chk_one : 1 ≤ κ_chk := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hcond1) hκ_one
  have hκ_nn : 0 ≤ κ := by linarith
  have hR_nn : 0 ≤ R := (norm_nonneg Tmat⁻¹).trans hTinv
  have hs_pos : 0 < ‖Tmat‖ := opNorm_pos_of_isUnit hTmat
  have hR_chk_nn : 0 ≤ R_chk := by dsimp only [R_chk]; positivity
  obtain ⟨hA_chk, hB_chk⟩ := isStronglyStable_similarityPlant plant hTmat hA hκ_nn hB
  have hw_chk : ∀ k : ℤ, ‖w_chk k‖ ≤ W := fun k ↦ by
    refine (Optimization.norm_matMulVecEuc_le S (w k)).trans ?_
    rw [(norm_similarity_le hTmat).1, one_mul]; exact hw k
  have hD1 : 1 ≤ D_xu :=
    (le_max_right _ 1).trans ((stateEnvelope_def κ_chk α W 0 R_chk).symm ▸ hXD0)
  have hCD1 : 1 ≤ condMat Tmat * D_xu := one_le_mul_of_one_le_of_one_le hcond1 hD1
  have hCD_sq : 1 ≤ (condMat Tmat * D_xu) ^ 2 := one_le_pow₀ hCD1
  have hc_bound_chk : ∀ t x u, ‖x‖ ≤ D_xu → ‖u‖ ≤ D_xu →
      |c_chk t x u| ≤ (C * (condMat Tmat) ^ 2) * D_xu ^ 2 := fun t x u hx hu ↦ by
    have hx' : ‖Optimization.matMulVecEuc Sinv x‖ ≤ condMat Tmat * D_xu := by
      refine (Optimization.norm_matMulVecEuc_le Sinv x).trans ?_
      rw [(norm_similarity_le hTmat).2]
      exact mul_le_mul_of_nonneg_left hx (by linarith)
    have hu' : ‖u‖ ≤ condMat Tmat * D_xu :=
      hu.trans (le_mul_of_one_le_left (zero_le_one.trans hD1) hcond1)
    have hval := hc_bound t (Optimization.matMulVecEuc Sinv x) u hx' hu'
    rw [max_eq_left hCD_sq] at hval
    dsimp only [c_chk]; rw [similarityCost_apply]
    exact hval.trans_eq (by ring)
  have hBdd := (bddBelow_sum_dacTraj_cost (T := T) (h := h) plant_chk c_chk w_chk hA_chk hα_pos
    hα_le hκ_chk_one hB_chk hw_chk hR_chk_nn hXD0 hc_bound_chk).2
  have hne : ((fun M ↦ ∑ t ∈ Finset.range T,
      c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t)) ''
      Optimization.dacComparatorSet h dx du κ α).Nonempty :=
    ⟨_, ⟨0, Optimization.zero_mem_dacComparatorSet hκ_nn (sub_nonneg.mpr hα_le), rfl⟩⟩
  refine csInf_le_csInf hBdd hne ?_
  rintro y ⟨M, hM, rfl⟩
  refine ⟨transformDacPolicy Sinv M,
    transformDacPolicy_similarity_mem_scaled hTmat hM hTinv (sub_nonneg.mpr hα_le), ?_⟩
  exact Finset.sum_congr rfl fun t _ ↦ (dacTraj_similarityPlant_cost_eq plant c hTmat M w t).2

private lemma mfgpc_similarity_regret_convex_of_params {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_cd : ∀ s, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    {Tmat : Matrix (Fin dx) (Fin dx) ℝ} (hTmat : IsUnit Tmat)
    (hwHat : ∀ k : ℤ, wHat k = Optimization.matMulVecEuc Tmat (w k))
    {κ α W δ R C G D_xu η : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 < δ) (hTinv : ‖Tmat⁻¹‖ ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope (√(condMat Tmat) * κ) α W δ (‖Tmat‖ * R / (condMat Tmat) ^ 2) ≤ D_xu)
    (hc_val : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D → |c s x v| ≤ C * max (D ^ 2) 1)
    (hc_grad : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D →
      ‖gradient (fun y ↦ c s y v) x‖ ≤ G * max D 1 ∧
        ‖gradient (fun u ↦ c s x u) v‖ ≤ G * max D 1)
    (hexp : 2 * (√(condMat Tmat) * κ) ^ 3 * (T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (hη : 0 < η)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) :
    let hR : 0 ≤ R := (norm_nonneg Tmat⁻¹).trans hTinv
    let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    let κ_chk := √(condMat Tmat) * κ
    let R_chk := ‖Tmat‖ * R / (condMat Tmat) ^ 2
    let C_chk := C * (condMat Tmat) ^ 2
    let G_chk := G * (condMat Tmat) ^ 2
    let η_chk := η * ‖Tmat‖ ^ 2
    let Ghat : ℝ := banditGradBound du h W C_chk D_xu δ
    let ε : ℝ := banditGpcBiasBound T du h W C_chk G_chk D_xu κ_chk η_chk δ
    let Rf : ℝ := frobRadius h du dx R_chk κ_chk
    mfgpcExpectedCost T dx du h plant c w wHat K hK.1 hK.2.1 hK.2.2 M₀ η δ -
      dacComparatorInfCost T dx du h plant c w (Optimization.dacComparatorSet h dx du κ α) ≤
      (2 * ((h - 1 : ℕ) : ℝ) * (C_chk * D_xu ^ 2) + 2 * ((h - 1 : ℕ) : ℝ) * Rf * Ghat) +
        (2 * G_chk * D_xu ^ 2 +
          η_chk * G_chk * D_xu * W * κ_chk ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) +
          3 * δ * (h : ℝ) * G_chk * D_xu * κ_chk ^ 3 * (T : ℝ)) +
        (2 * ε * Rf * (T : ℝ) + 2 * Rf ^ 2 / η_chk +
          η_chk * ((h : ℝ) + 1 / 2) * Ghat ^ 2 * (T : ℝ)) := by
  intro hR hK K κ_chk R_chk C_chk G_chk η_chk Ghat ε Rf
  set s := ‖Tmat‖; set S := s⁻¹ • Tmat; set Sinv := s • Tmat⁻¹
  set plant_chk := similarityPlant S Sinv plant; set c_chk := similarityCost Sinv c
  set w_chk := fun k : ℤ ↦ Optimization.matMulVecEuc S (w k)
  have hs_pos : 0 < s := opNorm_pos_of_isUnit hTmat
  have hcond1 : 1 ≤ condMat Tmat := one_le_condMat hTmat
  have hκ_chk_one : 1 ≤ κ_chk := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hcond1) hκ_one
  have hκ_nn : 0 ≤ κ := by linarith
  have hR_chk_nn : 0 ≤ R_chk := by dsimp only [R_chk]; positivity
  have hC_chk_nn : 0 ≤ C_chk := by dsimp only [C_chk]; positivity
  have hG_chk_nn : 0 ≤ G_chk := by dsimp only [G_chk]; positivity
  have hη_chk : 0 < η_chk := by dsimp only [η_chk]; positivity
  obtain ⟨hA_chk, hB_chk⟩ := isStronglyStable_similarityPlant plant hTmat hA hκ_nn hB
  have hw_chk : ∀ k : ℤ, ‖w_chk k‖ ≤ W := fun k ↦ by
    refine (Optimization.norm_matMulVecEuc_le S (w k)).trans ?_
    rw [(norm_similarity_le hTmat).1, one_mul]; exact hw k
  have hc_conv_chk : ∀ t, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c_chk t p.1 p.2) :=
    fun t ↦ convexOn_similarityCost Sinv c t (hc_conv t)
  have hc_cd_chk : ∀ t, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c_chk t p.1 p.2) :=
    fun t ↦ contDiff_similarityCost Sinv c t (hc_cd t)
  have hD1 : 1 ≤ D_xu :=
    (le_max_right _ 1).trans ((stateEnvelope_def κ_chk α W δ R_chk).symm ▸ hXD)
  have hD_nn : 0 ≤ D_xu := zero_le_one.trans hD1
  have hD_sq : 1 ≤ D_xu ^ 2 := one_le_pow₀ hD1
  have hCD_nn : 0 ≤ condMat Tmat * D_xu := mul_nonneg (by linarith) hD_nn
  have hsim_chk : ∀ t x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c_chk t x v| ≤ C_chk * max (D_xu ^ 2) 1 ∧
        ‖gradient (fun y ↦ c_chk t y v) x‖ ≤ G_chk * max D_xu 1 ∧
        ‖gradient (fun w ↦ c_chk t x w) v‖ ≤ G_chk * max D_xu 1 := fun t x v hx hu ↦
    similarityCost_growth_and_grad_le hTmat c t
      (fun y w hy hw ↦ hc_val (condMat Tmat * D_xu) hCD_nn t y w hy hw)
      (fun y w hy hw ↦ hc_grad (condMat Tmat * D_xu) hCD_nn t y w hy hw) hx hu
  have hc_bound_chk : ∀ t x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c_chk t x v| ≤ C_chk * D_xu ^ 2 :=
    fun t x v hx hu ↦ (hsim_chk t x v hx hu).1.trans_eq (by rw [max_eq_left hD_sq])
  have hlip_chk := fun t ↦ lipschitz_on_ball_of_gradient_bound (hc_cd_chk t) hD1
    (fun x v hx hu ↦ (hsim_chk t x v hx hu).2)
  have hK_chk := frobEquiv_dacComparatorSet_props h du dx hκ_chk_one hα_le hR_chk_nn
  have hM₀_chk : s • M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ_chk α R_chk := by
    rw [← dacComparatorSetScaled_smul hTmat hs_pos κ α R]
    exact ⟨M₀, hM₀, rfl⟩
  have hmaster := banditGpc_regret_convex_of_params hT hh hhT plant_chk c_chk hc_conv_chk
    hc_cd_chk w_chk hA_chk hα_pos hα_le hκ_chk_one hB_chk hw_chk hδ hR_chk_nn hC_chk_nn hG_chk_nn
    hXD hc_bound_chk (fun t ↦ (hlip_chk t).1) (fun t ↦ (hlip_chk t).2) hexp hη_chk
    (s • M₀) hM₀_chk
  have hint_eq := mfgpc_integral_cost_eq_banditGpc_chk (T := T) plant c w wHat hTmat hwHat
    κ α R hK.1 hK.2.1 hK.2.2 hK_chk.1 hK_chk.2.1 hK_chk.2.2 M₀ η δ
  have hXD0 : stateEnvelope κ_chk α W 0 R_chk ≤ D_xu :=
    (stateEnvelope_mono_delta (by positivity) hα_pos hδ.le).trans hXD
  have hsInf_le := sInf_similarityCost_le_unscaled (T := T) (h := h) plant c w hTmat hA
    hα_pos hα_le hκ_one hB hw hTinv hXD0 (hc_val (condMat Tmat * D_xu) hCD_nn)
  dsimp only at hmaster hint_eq hsInf_le
  rw [← banditGpcExpectedCost_def, ← dacComparatorInfCost_def] at hmaster
  linarith

private lemma mfgpc_similarity_regret_smooth_of_params {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    {Tmat : Matrix (Fin dx) (Fin dx) ℝ} (hTmat : IsUnit Tmat)
    (hwHat : ∀ k : ℤ, wHat k = Optimization.matMulVecEuc Tmat (w k))
    {κ α W δ R C G L D_xu η : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 < δ) (hTinv : ‖Tmat⁻¹‖ ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope (√(condMat Tmat) * κ) α W δ (‖Tmat‖ * R / (condMat Tmat) ^ 2) ≤ D_xu)
    (hc_val : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D → |c s x v| ≤ C * max (D ^ 2) 1)
    (hc_grad : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D →
      ‖gradient (fun y ↦ c s y v) x‖ ≤ G * max D 1 ∧
        ‖gradient (fun u ↦ c s x u) v‖ ≤ G * max D 1)
    (hc_diff : ∀ s, Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_lip : ∀ s, ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z ↦ c s z.1 z.2) p - fderiv ℝ (fun z ↦ c s z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (hexp : 2 * (√(condMat Tmat) * κ) ^ 3 * (T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (hη : 0 < η)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) :
    let hR : 0 ≤ R := (norm_nonneg Tmat⁻¹).trans hTinv
    let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    let κ_chk := √(condMat Tmat) * κ
    let R_chk := ‖Tmat‖ * R / (condMat Tmat) ^ 2
    let C_chk := C * (condMat Tmat) ^ 2
    let G_chk := G * (condMat Tmat) ^ 2
    let L_chk := L * (condMat Tmat) ^ 2
    let η_chk := η * ‖Tmat‖ ^ 2
    let Ghat : ℝ := banditGradBound du h W C_chk D_xu δ
    let ε : ℝ := banditGpcBiasBound T du h W C_chk G_chk D_xu κ_chk η_chk δ
    let Rf : ℝ := frobRadius h du dx R_chk κ_chk
    mfgpcExpectedCost T dx du h plant c w wHat K hK.1 hK.2.1 hK.2.2 M₀ η δ -
      dacComparatorInfCost T dx du h plant c w (Optimization.dacComparatorSet h dx du κ α) ≤
      (2 * ((h - 1 : ℕ) : ℝ) * (C_chk * D_xu ^ 2) + 2 * ((h - 1 : ℕ) : ℝ) * Rf * Ghat) +
        (2 * G_chk * D_xu ^ 2 +
          η_chk * G_chk * D_xu * W * κ_chk ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) +
          3 * L_chk * κ_chk ^ 6 * (h : ℝ) * δ ^ 2 * (T : ℝ) / α) +
        (2 * ε * Rf * (T : ℝ) + 2 * Rf ^ 2 / η_chk +
          η_chk * ((h : ℝ) + 1 / 2) * Ghat ^ 2 * (T : ℝ)) := by
  intro hR hK K κ_chk R_chk C_chk G_chk L_chk η_chk Ghat ε Rf
  set s := ‖Tmat‖; set S := s⁻¹ • Tmat; set Sinv := s • Tmat⁻¹
  set plant_chk := similarityPlant S Sinv plant; set c_chk := similarityCost Sinv c
  set w_chk := fun k : ℤ ↦ Optimization.matMulVecEuc S (w k)
  have hs_pos : 0 < s := opNorm_pos_of_isUnit hTmat
  have hcond1 : 1 ≤ condMat Tmat := one_le_condMat hTmat
  have hκ_chk_one : 1 ≤ κ_chk := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hcond1) hκ_one
  have hκ_nn : 0 ≤ κ := by linarith
  have hR_chk_nn : 0 ≤ R_chk := by dsimp only [R_chk]; positivity
  have hC_chk_nn : 0 ≤ C_chk := by dsimp only [C_chk]; positivity
  have hG_chk_nn : 0 ≤ G_chk := by dsimp only [G_chk]; positivity
  have hη_chk : 0 < η_chk := by dsimp only [η_chk]; positivity
  obtain ⟨hA_chk, hB_chk⟩ := isStronglyStable_similarityPlant plant hTmat hA hκ_nn hB
  have hw_chk : ∀ k : ℤ, ‖w_chk k‖ ≤ W := fun k ↦ by
    refine (Optimization.norm_matMulVecEuc_le S (w k)).trans ?_
    rw [(norm_similarity_le hTmat).1, one_mul]; exact hw k
  have hc_conv_chk : ∀ t, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c_chk t p.1 p.2) :=
    fun t ↦ convexOn_similarityCost Sinv c t (hc_conv t)
  have hc_diff_chk : ∀ t, Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c_chk t p.1 p.2) :=
    fun t ↦ differentiable_similarityCost Sinv c t (hc_diff t)
  have hc_lip_chk : ∀ t, ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z ↦ c_chk t z.1 z.2) p - fderiv ℝ (fun z ↦ c_chk t z.1 z.2) q) d| ≤
        L_chk * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2) :=
    fun t p q d ↦ l2_grad_lipschitz_similarityCost hTmat c t (hc_lip t) p q d
  have hc_cd_chk : ∀ t, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c_chk t p.1 p.2) :=
    fun t ↦ contDiff_one_of_l2_grad_lipschitz (hc_diff_chk t) (hc_lip_chk t)
  have hD1 : 1 ≤ D_xu :=
    (le_max_right _ 1).trans ((stateEnvelope_def κ_chk α W δ R_chk).symm ▸ hXD)
  have hD_nn : 0 ≤ D_xu := zero_le_one.trans hD1
  have hD_sq : 1 ≤ D_xu ^ 2 := one_le_pow₀ hD1
  have hCD_nn : 0 ≤ condMat Tmat * D_xu := mul_nonneg (by linarith) hD_nn
  have hsim_chk : ∀ t x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c_chk t x v| ≤ C_chk * max (D_xu ^ 2) 1 ∧
        ‖gradient (fun y ↦ c_chk t y v) x‖ ≤ G_chk * max D_xu 1 ∧
        ‖gradient (fun w ↦ c_chk t x w) v‖ ≤ G_chk * max D_xu 1 := fun t x v hx hu ↦
    similarityCost_growth_and_grad_le hTmat c t
      (fun y w hy hw ↦ hc_val (condMat Tmat * D_xu) hCD_nn t y w hy hw)
      (fun y w hy hw ↦ hc_grad (condMat Tmat * D_xu) hCD_nn t y w hy hw) hx hu
  have hc_bound_chk : ∀ t x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c_chk t x v| ≤ C_chk * D_xu ^ 2 :=
    fun t x v hx hu ↦ (hsim_chk t x v hx hu).1.trans_eq (by rw [max_eq_left hD_sq])
  have hcx_chk : ∀ t x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c_chk t x v - c_chk t y v| ≤ G_chk * D_xu * ‖x - y‖ :=
    fun t ↦ (lipschitz_on_ball_of_gradient_bound (hc_cd_chk t) hD1
      (fun x v hx hu ↦ (hsim_chk t x v hx hu).2)).1
  have hK_chk := frobEquiv_dacComparatorSet_props h du dx hκ_chk_one hα_le hR_chk_nn
  have hM₀_chk : s • M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ_chk α R_chk := by
    rw [← dacComparatorSetScaled_smul hTmat hs_pos κ α R]
    exact ⟨M₀, hM₀, rfl⟩
  have hmaster := banditGpc_regret_smooth_of_params hT hh hhT plant_chk c_chk hc_conv_chk
    w_chk hA_chk hα_pos hα_le hκ_chk_one hB_chk hw_chk hδ hR_chk_nn hC_chk_nn hG_chk_nn
    hXD hc_bound_chk hcx_chk hc_diff_chk hc_lip_chk hexp hη_chk (s • M₀) hM₀_chk
  have hint_eq := mfgpc_integral_cost_eq_banditGpc_chk (T := T) plant c w wHat hTmat hwHat
    κ α R hK.1 hK.2.1 hK.2.2 hK_chk.1 hK_chk.2.1 hK_chk.2.2 M₀ η δ
  have hXD0 : stateEnvelope κ_chk α W 0 R_chk ≤ D_xu :=
    (stateEnvelope_mono_delta (by positivity) hα_pos hδ.le).trans hXD
  have hsInf_le := sInf_similarityCost_le_unscaled (T := T) (h := h) plant c w hTmat hA
    hα_pos hα_le hκ_one hB hw hTinv hXD0 (hc_val (condMat Tmat * D_xu) hCD_nn)
  dsimp only at hmaster hint_eq hsInf_le
  rw [← banditGpcExpectedCost_def, ← dacComparatorInfCost_def] at hmaster
  linarith

end SimilarityMaster

/-! ### 2. Unrescaled and Rescaled Tuned MF-GPC Regret Bounds (`thm`, `thm:main_appendix`) -/

section TunedMFGPCRegret

private lemma eta_convex_pos' {dx du T : ℕ} [NeZero dx] [NeZero du] (hT : 1 ≤ T) :
    0 < √((min dx du : ℕ) : ℝ) / √(du : ℝ) * (T : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hdmin : 0 < min dx du := Nat.lt_min.mpr ⟨NeZero.pos dx, NeZero.pos du⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hdu_pos : (0 : ℝ) < (du : ℝ) := by exact_mod_cast NeZero.pos du
  have hdmin_pos : (0 : ℝ) < ((min dx du : ℕ) : ℝ) := by exact_mod_cast hdmin
  positivity

private lemma delta_convex_pos' {dx du T : ℕ} [NeZero dx] [NeZero du] (hT : 1 ≤ T) :
    0 < √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hdmin : 0 < min dx du := Nat.lt_min.mpr ⟨NeZero.pos dx, NeZero.pos du⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hdu_pos : (0 : ℝ) < (du : ℝ) := by exact_mod_cast NeZero.pos du
  have hdmin_pos : (0 : ℝ) < ((min dx du : ℕ) : ℝ) := by exact_mod_cast hdmin
  positivity

private lemma eta_smooth_pos' {dx du T : ℕ} [NeZero dx] [NeZero du] (hT : 1 ≤ T) :
    0 < ((min dx du : ℕ) : ℝ) ^ (1 / 3 : ℝ) /
      ((du : ℝ) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ)) := by
  have hdmin : 0 < min dx du := Nat.lt_min.mpr ⟨NeZero.pos dx, NeZero.pos du⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hdu_pos : (0 : ℝ) < (du : ℝ) := by exact_mod_cast NeZero.pos du
  have hdmin_pos : (0 : ℝ) < ((min dx du : ℕ) : ℝ) := by exact_mod_cast hdmin
  positivity

private lemma delta_smooth_pos' {dx du T : ℕ} [NeZero dx] [NeZero du] (hT : 1 ≤ T) :
    0 < ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-(1 / 6 : ℝ)) := by
  have hdmin : 0 < min dx du := Nat.lt_min.mpr ⟨NeZero.pos dx, NeZero.pos du⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hdu_pos : (0 : ℝ) < (du : ℝ) := by exact_mod_cast NeZero.pos du
  have hdmin_pos : (0 : ℝ) < ((min dx du : ℕ) : ℝ) := by exact_mod_cast hdmin
  positivity

private lemma max_sq_step_le_max_norm_sq {dx : ℕ} [NeZero dx] {Tmat : Matrix (Fin dx) (Fin dx) ℝ}
    (hTmat : IsUnit Tmat) :
    max (max (‖Tmat‖ ^ 2) (‖Tmat‖ ^ 2)⁻¹) 1 ≤ (max (max ‖Tmat‖ ‖Tmat⁻¹‖) 1) ^ 2 := by
  set M := max (max ‖Tmat‖ ‖Tmat⁻¹‖) 1
  have hM1 : 1 ≤ M := le_max_right _ 1
  have hM_sq1 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
  have hnorm_le : ‖Tmat‖ ≤ M := (le_max_left _ _).trans (le_max_left _ 1)
  have hnorm_inv_le : ‖Tmat‖⁻¹ ≤ M := by
    have hs_pos : 0 < ‖Tmat‖ := opNorm_pos_of_isUnit hTmat
    have hinv_le : ‖Tmat‖⁻¹ ≤ ‖Tmat⁻¹‖ :=
      (inv_le_iff_one_le_mul₀ hs_pos).mpr
        (by rw [mul_comm, ← condMat_def]; exact one_le_condMat hTmat)
    exact hinv_le.trans ((le_max_right _ _).trans (le_max_left _ 1))
  refine max_le (max_le (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) ?_) hM_sq1
  rw [← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hnorm_inv_le 2

private lemma l2_opNorm_nonneg_of_lip {dx du : ℕ} [NeZero du]
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ) {L : ℝ}
    (hc_lip : ∀ s, ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z ↦ c s z.1 z.2) p - fderiv ℝ (fun z ↦ c s z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2)) :
    0 ≤ L := by
  let e : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
    (0, EuclideanSpace.single ⟨0, NeZero.pos du⟩ (1 : ℝ))
  have he1 : ‖e.1 - (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)).1‖ ^ 2 +
      ‖e.2 - (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)).2‖ ^ 2 = 1 := by
    simp [e]
  have he2 : ‖e.1‖ ^ 2 + ‖e.2‖ ^ 2 = 1 := by simp [e]
  have htest := hc_lip 0 e 0 e
  rw [he1, he2, Real.sqrt_one, mul_one, mul_one] at htest
  exact (abs_nonneg _).trans htest

private lemma banditGpcConvexPrefactor_nonneg (h : ℕ) (hh : 1 ≤ h)
    {κ α W R C G D_xu : ℝ} (hκ : 0 ≤ κ) (hW : 0 ≤ W) (hR : 0 ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hD : 0 ≤ D_xu) :
    0 ≤ banditGpcConvexPrefactor h κ α W R C G D_xu := by
  have hterms := convex_tuned_terms_le (T := 1) (dx := 1) (du := 1) (h := h) (α := α)
    le_rfl hh hκ hW hR hC hG hD zero_lt_one
  have hpref := banditGpcConvexConstScaled_le_prefactor 1 1 h (α := α) hκ hW hR hC hG hD
  dsimp only at hterms
  simp only [min_self, Nat.cast_one, Real.one_rpow, Real.sqrt_one, inv_one, max_self, one_mul,
    mul_one, div_one] at hterms hpref
  have hlhs_nn : 0 ≤
      (2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) +
          2 * ((h - 1 : ℕ) : ℝ) * frobRadius h 1 1 R κ * banditGradBound 1 h W C D_xu 1) +
        (2 * G * D_xu ^ 2 +
          G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * banditGradBound 1 h W C D_xu 1 +
          3 * (h : ℝ) * G * D_xu * κ ^ 3) +
        (2 * banditGpcBiasBound 1 1 h W C G D_xu κ 1 1 * frobRadius h 1 1 R κ +
          2 * (frobRadius h 1 1 R κ) ^ 2 +
          ((h : ℝ) + 1 / 2) * (banditGradBound 1 h W C D_xu 1) ^ 2) := by
    rw [banditGpcBiasBound_def, banditGradBound_def, frobRadius_def]
    positivity
  exact hlhs_nn.trans (hterms.trans hpref)

private lemma banditGpcSmoothPrefactor_nonneg (h : ℕ) (hh : 1 ≤ h)
    {κ α W R C G L D_xu : ℝ} (hκ : 0 ≤ κ) (hα : 0 < α) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hL : 0 ≤ L) (hD : 0 ≤ D_xu) :
    0 ≤ banditGpcSmoothPrefactor h κ α W R C G L D_xu := by
  have hterms := smooth_tuned_terms_le (T := 1) (dx := 1) (du := 1) (h := h)
    le_rfl hh hκ hα hW hR hC hG hL hD zero_lt_one
  have hpref := banditGpcSmoothConstScaled_le_prefactor 1 1 h hκ hα hW hR hC hG hL hD
  dsimp only at hterms
  simp only [min_self, Nat.cast_one, Real.one_rpow, inv_one, max_self, one_mul, mul_one,
    div_one, one_pow] at hterms hpref
  have hlhs_nn : 0 ≤
      (2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) +
          2 * ((h - 1 : ℕ) : ℝ) * frobRadius h 1 1 R κ * banditGradBound 1 h W C D_xu 1) +
        (2 * G * D_xu ^ 2 +
          G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * banditGradBound 1 h W C D_xu 1 +
          3 * L * κ ^ 6 * (h : ℝ) / α) +
        (2 * banditGpcBiasBound 1 1 h W C G D_xu κ 1 1 * frobRadius h 1 1 R κ +
          2 * (frobRadius h 1 1 R κ) ^ 2 +
          ((h : ℝ) + 1 / 2) * (banditGradBound 1 h W C D_xu 1) ^ 2) := by
    rw [banditGpcBiasBound_def, banditGradBound_def, frobRadius_def]
    positivity
  exact hlhs_nn.trans (hterms.trans hpref)

/-- **Unrescaled Convex MF-GPC Expected Regret Bound**: for an invertible pseudo-disturbance
operator `Tmat` (`wHat_k = Tmat w_k`), projecting onto `dacComparatorSetScaled` (`R ≥ ‖Tmat⁻¹‖`)
with unrescaled step size `η = √(dmin / du) T ^ (-3/4)` and `δ = √(du * dmin) T ^ (-1/4)` yields
regret bounded by
`(max (max ‖Tmat‖ ‖Tmat⁻¹‖) 1) ^ 2 * banditGpcConvexPrefactor * √(du dmin) T^(3/4)`. -/
theorem mfgpc_regret_convex_unrescaled {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_cd : ∀ s, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    {Tmat : Matrix (Fin dx) (Fin dx) ℝ} (hTmat : IsUnit Tmat)
    (hwHat : ∀ k : ℤ, wHat k = Optimization.matMulVecEuc Tmat (w k))
    {κ α W R C G D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hTinv : ‖Tmat⁻¹‖ ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope (√(condMat Tmat) * κ) α W
      (√((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ)))
      (‖Tmat‖ * R / (condMat Tmat) ^ 2) ≤ D_xu)
    (hc_val : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D → |c s x v| ≤ C * max (D ^ 2) 1)
    (hc_grad : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D →
      ‖gradient (fun y ↦ c s y v) x‖ ≤ G * max D 1 ∧
        ‖gradient (fun u ↦ c s x u) v‖ ≤ G * max D 1)
    (hexp : 2 * (√(condMat Tmat) * κ) ^ 3 * (T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) :
    let η : ℝ := √((min dx du : ℕ) : ℝ) / √(du : ℝ) * (T : ℝ) ^ (-(3 / 4 : ℝ))
    let δ : ℝ := √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))
    let hR : 0 ≤ R := (norm_nonneg Tmat⁻¹).trans hTinv
    let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    mfgpcExpectedCost T dx du h plant c w wHat K hK.1 hK.2.1 hK.2.2 M₀ η δ -
      dacComparatorInfCost T dx du h plant c w (Optimization.dacComparatorSet h dx du κ α) ≤
      (max (max ‖Tmat‖ ‖Tmat⁻¹‖) 1) ^ 2 *
        banditGpcConvexPrefactor h (√(condMat Tmat) * κ) α W
          (‖Tmat‖ * R / (condMat Tmat) ^ 2)
          (C * (condMat Tmat) ^ 2) (G * (condMat Tmat) ^ 2) D_xu *
        √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (3 / 4 : ℝ) := by
  intro η δ hR hK K
  have hη : 0 < η := eta_convex_pos' hT
  have hδ : 0 < δ := delta_convex_pos' hT
  have hs_pos : 0 < ‖Tmat‖ := opNorm_pos_of_isUnit hTmat
  have hs2_pos : 0 < ‖Tmat‖ ^ 2 := sq_pos_of_pos hs_pos
  have hmaster := mfgpc_similarity_regret_convex_of_params hT hh hhT plant c hc_conv hc_cd w wHat
    hTmat hwHat hA hα_pos hα_le hκ_one hB hw hδ hTinv hC hG hXD hc_val hc_grad hexp hη M₀ hM₀
  set κ_chk := √(condMat Tmat) * κ
  set R_chk := ‖Tmat‖ * R / (condMat Tmat) ^ 2
  set C_chk := C * (condMat Tmat) ^ 2
  set G_chk := G * (condMat Tmat) ^ 2
  have hcond_nn : 0 ≤ condMat Tmat := by linarith [one_le_condMat hTmat]
  have hκ_chk : 0 ≤ κ_chk := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hR_chk : 0 ≤ R_chk := by dsimp only [R_chk]; positivity
  have hC_chk : 0 ≤ C_chk := by dsimp only [C_chk]; positivity
  have hG_chk : 0 ≤ G_chk := by dsimp only [G_chk]; positivity
  have hD : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ_chk α W δ R_chk).symm ▸ hXD))
  have hterms := convex_tuned_terms_le (T := T) (dx := dx) (du := du) (h := h) (α := α)
    hT hh hκ_chk hW hR_chk hC_chk hG_chk hD hs2_pos
  have hη_comm : ‖Tmat‖ ^ 2 * η = η * ‖Tmat‖ ^ 2 := mul_comm _ _
  dsimp only at hmaster hterms
  rw [hη_comm] at hterms
  have hpref := banditGpcConvexConstScaled_le_prefactor dx du h (α := α) hκ_chk hW hR_chk hC_chk
    hG_chk hD
  have hpref_nn := banditGpcConvexPrefactor_nonneg (α := α) h hh hκ_chk hW hR_chk hC_chk hG_chk hD
  have hstep := max_sq_step_le_max_norm_sq hTmat
  have hT_nn : 0 ≤ (T : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hs_nn : 0 ≤ √((du : ℝ) * ((min dx du : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have hstep1 : max (max (‖Tmat‖ ^ 2) (‖Tmat‖ ^ 2)⁻¹) 1 *
      banditGpcConvexConstScaled dx du h κ_chk α W R_chk C_chk G_chk D_xu ≤
      max (max (‖Tmat‖ ^ 2) (‖Tmat‖ ^ 2)⁻¹) 1 *
        (banditGpcConvexPrefactor h κ_chk α W R_chk C_chk G_chk D_xu *
          √((du : ℝ) * ((min dx du : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_left hpref (by positivity)
  have hstep2 : max (max (‖Tmat‖ ^ 2) (‖Tmat‖ ^ 2)⁻¹) 1 *
      (banditGpcConvexPrefactor h κ_chk α W R_chk C_chk G_chk D_xu *
        √((du : ℝ) * ((min dx du : ℕ) : ℝ))) ≤
      (max (max ‖Tmat‖ ‖Tmat⁻¹‖) 1) ^ 2 *
        (banditGpcConvexPrefactor h κ_chk α W R_chk C_chk G_chk D_xu *
          √((du : ℝ) * ((min dx du : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_right hstep (mul_nonneg hpref_nn hs_nn)
  calc _ ≤ max (max (‖Tmat‖ ^ 2) (‖Tmat‖ ^ 2)⁻¹) 1 *
          banditGpcConvexConstScaled dx du h κ_chk α W R_chk C_chk G_chk D_xu *
          (T : ℝ) ^ (3 / 4 : ℝ) := hmaster.trans hterms
    _ ≤ (max (max ‖Tmat‖ ‖Tmat⁻¹‖) 1) ^ 2 *
          (banditGpcConvexPrefactor h κ_chk α W R_chk C_chk G_chk D_xu *
            √((du : ℝ) * ((min dx du : ℕ) : ℝ))) * (T : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (hstep1.trans hstep2) hT_nn
    _ = _ := by ring

/-- **Unrescaled `L`-Smooth MF-GPC Expected Regret Bound**: for an invertible pseudo-disturbance
operator `Tmat` (`wHat_k = Tmat w_k`), projecting onto `dacComparatorSetScaled` (`R ≥ ‖Tmat⁻¹‖`)
with unrescaled step size `η = dmin^(1/3) / (du^(2/3) T^(2/3))` and
`δ = (du * dmin)^(1/3) T^(-1/6)` yields regret bounded by
`(max (max ‖Tmat‖ ‖Tmat⁻¹‖) 1) ^ 2 * banditGpcSmoothPrefactor * (du dmin T)^(2/3)`. -/
theorem mfgpc_regret_smooth_unrescaled {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    {Tmat : Matrix (Fin dx) (Fin dx) ℝ} (hTmat : IsUnit Tmat)
    (hwHat : ∀ k : ℤ, wHat k = Optimization.matMulVecEuc Tmat (w k))
    {κ α W R C G L D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hTinv : ‖Tmat⁻¹‖ ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope (√(condMat Tmat) * κ) α W
      (((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-(1 / 6 : ℝ)))
      (‖Tmat‖ * R / (condMat Tmat) ^ 2) ≤ D_xu)
    (hc_val : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D → |c s x v| ≤ C * max (D ^ 2) 1)
    (hc_grad : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D →
      ‖gradient (fun y ↦ c s y v) x‖ ≤ G * max D 1 ∧
        ‖gradient (fun u ↦ c s x u) v‖ ≤ G * max D 1)
    (hc_diff : ∀ s, Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_lip : ∀ s, ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z ↦ c s z.1 z.2) p - fderiv ℝ (fun z ↦ c s z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (hexp : 2 * (√(condMat Tmat) * κ) ^ 3 * (T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) :
    let η : ℝ := ((min dx du : ℕ) : ℝ) ^ (1 / 3 : ℝ) /
      ((du : ℝ) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ))
    let δ : ℝ := ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-(1 / 6 : ℝ))
    let hR : 0 ≤ R := (norm_nonneg Tmat⁻¹).trans hTinv
    let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    mfgpcExpectedCost T dx du h plant c w wHat K hK.1 hK.2.1 hK.2.2 M₀ η δ -
      dacComparatorInfCost T dx du h plant c w (Optimization.dacComparatorSet h dx du κ α) ≤
      (max (max ‖Tmat‖ ‖Tmat⁻¹‖) 1) ^ 2 *
        banditGpcSmoothPrefactor h (√(condMat Tmat) * κ) α W
          (‖Tmat‖ * R / (condMat Tmat) ^ 2)
          (C * (condMat Tmat) ^ 2) (G * (condMat Tmat) ^ 2) (L * (condMat Tmat) ^ 2) D_xu *
        ((du : ℝ) * ((min dx du : ℕ) : ℝ) * (T : ℝ)) ^ (2 / 3 : ℝ) := by
  intro η δ hR hK K
  have hη : 0 < η := eta_smooth_pos' hT
  have hδ : 0 < δ := delta_smooth_pos' hT
  have hs_pos : 0 < ‖Tmat‖ := opNorm_pos_of_isUnit hTmat
  have hs2_pos : 0 < ‖Tmat‖ ^ 2 := sq_pos_of_pos hs_pos
  have hmaster := mfgpc_similarity_regret_smooth_of_params hT hh hhT plant c hc_conv w wHat
    hTmat hwHat hA hα_pos hα_le hκ_one hB hw hδ hTinv hC hG hXD hc_val hc_grad hc_diff hc_lip
    hexp hη M₀ hM₀
  set κ_chk := √(condMat Tmat) * κ
  set R_chk := ‖Tmat‖ * R / (condMat Tmat) ^ 2
  set C_chk := C * (condMat Tmat) ^ 2
  set G_chk := G * (condMat Tmat) ^ 2
  set L_chk := L * (condMat Tmat) ^ 2
  have hcond_nn : 0 ≤ condMat Tmat := by linarith [one_le_condMat hTmat]
  have hκ_chk : 0 ≤ κ_chk := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hR_chk : 0 ≤ R_chk := by dsimp only [R_chk]; positivity
  have hC_chk : 0 ≤ C_chk := by dsimp only [C_chk]; positivity
  have hG_chk : 0 ≤ G_chk := by dsimp only [G_chk]; positivity
  have hL_nn : 0 ≤ L := l2_opNorm_nonneg_of_lip c hc_lip
  have hL_chk : 0 ≤ L_chk := by dsimp only [L_chk]; positivity
  have hD : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ_chk α W δ R_chk).symm ▸ hXD))
  have hterms := smooth_tuned_terms_le (T := T) (dx := dx) (du := du) (h := h)
    hT hh hκ_chk hα_pos hW hR_chk hC_chk hG_chk hL_chk hD hs2_pos
  have hη_comm : ‖Tmat‖ ^ 2 * η = η * ‖Tmat‖ ^ 2 := mul_comm _ _
  dsimp only at hmaster hterms
  rw [hη_comm] at hterms
  have hpref := banditGpcSmoothConstScaled_le_prefactor dx du h hκ_chk hα_pos hW hR_chk
    hC_chk hG_chk hL_chk hD
  have hpref_nn := banditGpcSmoothPrefactor_nonneg h hh hκ_chk hα_pos hW hR_chk
    hC_chk hG_chk hL_chk hD
  have hstep := max_sq_step_le_max_norm_sq hTmat
  have hd_nn : 0 ≤ ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by positivity
  have hT_nn : 0 ≤ (T : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have hstep1 : max (max (‖Tmat‖ ^ 2) (‖Tmat‖ ^ 2)⁻¹) 1 *
      banditGpcSmoothConstScaled dx du h κ_chk α W R_chk C_chk G_chk L_chk D_xu ≤
      max (max (‖Tmat‖ ^ 2) (‖Tmat‖ ^ 2)⁻¹) 1 *
        (banditGpcSmoothPrefactor h κ_chk α W R_chk C_chk G_chk L_chk D_xu *
          ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left hpref (by positivity)
  have hstep2 : max (max (‖Tmat‖ ^ 2) (‖Tmat‖ ^ 2)⁻¹) 1 *
      (banditGpcSmoothPrefactor h κ_chk α W R_chk C_chk G_chk L_chk D_xu *
        ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) ≤
      (max (max ‖Tmat‖ ‖Tmat⁻¹‖) 1) ^ 2 *
        (banditGpcSmoothPrefactor h κ_chk α W R_chk C_chk G_chk L_chk D_xu *
          ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right hstep (mul_nonneg hpref_nn hd_nn)
  have hrpow : ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ) =
      ((du : ℝ) * ((min dx du : ℕ) : ℝ) * (T : ℝ)) ^ (2 / 3 : ℝ) :=
    (Real.mul_rpow (by positivity) (by positivity)).symm
  calc _ ≤ max (max (‖Tmat‖ ^ 2) (‖Tmat‖ ^ 2)⁻¹) 1 *
          banditGpcSmoothConstScaled dx du h κ_chk α W R_chk C_chk G_chk L_chk D_xu *
          (T : ℝ) ^ (2 / 3 : ℝ) := hmaster.trans hterms
    _ ≤ (max (max ‖Tmat‖ ‖Tmat⁻¹‖) 1) ^ 2 *
          (banditGpcSmoothPrefactor h κ_chk α W R_chk C_chk G_chk L_chk D_xu *
            ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) * (T : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (hstep1.trans hstep2) hT_nn
    _ = _ := by rw [← hrpow]; ring

/-- **Rescaled Convex MF-GPC Expected Regret Bound (`thm` / `thm:main_appendix`)**: projecting
onto `dacComparatorSetScaled` at radius `‖Tmat⁻¹‖` with step size rescaled by `(‖Tmat‖ ^ 2)⁻¹`
yields regret bounded by `banditGpcConvexPrefactor * √(du * dmin) * T^(3/4)` with polynomial
prefactor depending solely on `condMat Tmat` (no separate dependence on `‖Tmat‖` or `‖Tmat⁻¹‖`).
-/
theorem mfgpc_regret_convex {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_cd : ∀ s, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    {Tmat : Matrix (Fin dx) (Fin dx) ℝ} (hTmat : IsUnit Tmat)
    (hwHat : ∀ k : ℤ, wHat k = Optimization.matMulVecEuc Tmat (w k))
    {κ α W C G D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope (√(condMat Tmat) * κ) α W
      (√((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))) 1 ≤ D_xu)
    (hc_val : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D → |c s x v| ≤ C * max (D ^ 2) 1)
    (hc_grad : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D →
      ‖gradient (fun y ↦ c s y v) x‖ ≤ G * max D 1 ∧
        ‖gradient (fun u ↦ c s x u) v‖ ≤ G * max D 1)
    (hexp : 2 * (√(condMat Tmat) * κ) ^ 3 * (T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α ‖Tmat⁻¹‖) :
    let η : ℝ := (‖Tmat‖ ^ 2)⁻¹ *
      (√((min dx du : ℕ) : ℝ) / √(du : ℝ) * (T : ℝ) ^ (-(3 / 4 : ℝ)))
    let δ : ℝ := √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))
    let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le (norm_nonneg Tmat⁻¹)
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α ‖Tmat⁻¹‖
    (∫ ω, (∑ t ∈ Finset.range T,
        c t (mfgpcState T dx du h plant c w wHat K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)
          (mfgpcControl T dx du h plant c w wHat K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω))
        ∂banditMeasure T h du) -
      sInf ((fun M ↦ ∑ t ∈ Finset.range T,
        c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t)) ''
        Optimization.dacComparatorSet h dx du κ α) ≤
      banditGpcConvexPrefactor h (√(condMat Tmat) * κ) α W 1
          (C * (condMat Tmat) ^ 2) (G * (condMat Tmat) ^ 2) D_xu *
        √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (3 / 4 : ℝ) := by
  intro η δ hK K
  set κ_chk := √(condMat Tmat) * κ
  set R_chk := ‖Tmat‖ * ‖Tmat⁻¹‖ / (condMat Tmat) ^ 2
  set C_chk := C * (condMat Tmat) ^ 2
  set G_chk := G * (condMat Tmat) ^ 2
  have hcond1 : 1 ≤ condMat Tmat := one_le_condMat hTmat
  have hcond_pos : 0 < condMat Tmat := lt_of_lt_of_le zero_lt_one hcond1
  have hR_chk_le : R_chk ≤ 1 := by
    dsimp only [R_chk]; rw [← condMat_def]
    calc condMat Tmat / (condMat Tmat) ^ 2
        = (condMat Tmat)⁻¹ := by rw [sq, div_mul_cancel_left₀ hcond_pos.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ hcond1
  have hκ_chk : 0 ≤ κ_chk := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hXD' : stateEnvelope κ_chk α W δ R_chk ≤ D_xu :=
    (stateEnvelope_mono_R hκ_chk hα_pos hW hR_chk_le).trans hXD
  have hs_pos : 0 < ‖Tmat‖ := opNorm_pos_of_isUnit hTmat
  have hs2_ne : ‖Tmat‖ ^ 2 ≠ 0 := pow_ne_zero 2 hs_pos.ne'
  have hη_raw : 0 < √((min dx du : ℕ) : ℝ) / √(du : ℝ) * (T : ℝ) ^ (-(3 / 4 : ℝ)) :=
    eta_convex_pos' hT
  have hη : 0 < η := mul_pos (inv_pos.mpr (sq_pos_of_pos hs_pos)) hη_raw
  have hδ : 0 < δ := delta_convex_pos' hT
  have hmaster := mfgpc_similarity_regret_convex_of_params hT hh hhT plant c hc_conv hc_cd w wHat
    hTmat hwHat hA hα_pos hα_le hκ_one hB hw hδ le_rfl hC hG hXD' hc_val hc_grad hexp hη M₀ hM₀
  have hR_chk : 0 ≤ R_chk := by dsimp only [R_chk]; positivity
  have hC_chk : 0 ≤ C_chk := by dsimp only [C_chk]; positivity
  have hG_chk : 0 ≤ G_chk := by dsimp only [G_chk]; positivity
  have hD : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ_chk α W δ 1).symm ▸ hXD))
  have hterms := convex_tuned_terms_le (T := T) (dx := dx) (du := du) (h := h) (α := α)
    hT hh hκ_chk hW hR_chk hC_chk hG_chk hD zero_lt_one
  have hη_chk_eq : η * ‖Tmat‖ ^ 2 =
      √((min dx du : ℕ) : ℝ) / √(du : ℝ) * (T : ℝ) ^ (-(3 / 4 : ℝ)) := by
    dsimp only [η]; rw [mul_comm (‖Tmat‖ ^ 2)⁻¹ _, mul_assoc, inv_mul_cancel₀ hs2_ne, mul_one]
  dsimp only at hmaster hterms
  rw [hη_chk_eq] at hmaster
  simp only [max_self, one_mul, inv_one] at hterms
  have hpref := banditGpcConvexConstScaled_le_prefactor dx du h (α := α) hκ_chk hW hR_chk hC_chk
    hG_chk hD
  have hmono := banditGpcConvexPrefactor_mono (h := h) (α := α) hκ_chk le_rfl hW le_rfl
    hR_chk hR_chk_le hC_chk le_rfl hG_chk le_rfl hD le_rfl
  rw [← mfgpcExpectedCost_def, ← dacComparatorInfCost_def]
  calc _ ≤ banditGpcConvexConstScaled dx du h κ_chk α W R_chk C_chk G_chk D_xu *
          (T : ℝ) ^ (3 / 4 : ℝ) := hmaster.trans hterms
    _ ≤ (banditGpcConvexPrefactor h κ_chk α W R_chk C_chk G_chk D_xu *
          √((du : ℝ) * ((min dx du : ℕ) : ℝ))) * (T : ℝ) ^ (3 / 4 : ℝ) := by gcongr
    _ ≤ (banditGpcConvexPrefactor h κ_chk α W 1 C_chk G_chk D_xu *
          √((du : ℝ) * ((min dx du : ℕ) : ℝ))) * (T : ℝ) ^ (3 / 4 : ℝ) := by gcongr

/-- **Rescaled `L`-Smooth MF-GPC Expected Regret Bound (`thm` / `thm:main_appendix`)**: projecting
onto `dacComparatorSetScaled` at radius `‖Tmat⁻¹‖` with step size rescaled by `(‖Tmat‖ ^ 2)⁻¹`
yields regret bounded by `banditGpcSmoothPrefactor * (du dmin T)^(2/3)` with polynomial prefactor
depending solely on `condMat Tmat`. -/
theorem mfgpc_regret_smooth {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    {Tmat : Matrix (Fin dx) (Fin dx) ℝ} (hTmat : IsUnit Tmat)
    (hwHat : ∀ k : ℤ, wHat k = Optimization.matMulVecEuc Tmat (w k))
    {κ α W C G L D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope (√(condMat Tmat) * κ) α W
      (((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-(1 / 6 : ℝ))) 1 ≤ D_xu)
    (hc_val : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D → |c s x v| ≤ C * max (D ^ 2) 1)
    (hc_grad : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D →
      ‖gradient (fun y ↦ c s y v) x‖ ≤ G * max D 1 ∧
        ‖gradient (fun u ↦ c s x u) v‖ ≤ G * max D 1)
    (hc_diff : ∀ s, Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_lip : ∀ s, ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z ↦ c s z.1 z.2) p - fderiv ℝ (fun z ↦ c s z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (hexp : 2 * (√(condMat Tmat) * κ) ^ 3 * (T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α ‖Tmat⁻¹‖) :
    let η : ℝ := (‖Tmat‖ ^ 2)⁻¹ *
      (((min dx du : ℕ) : ℝ) ^ (1 / 3 : ℝ) / ((du : ℝ) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ)))
    let δ : ℝ := ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-(1 / 6 : ℝ))
    let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le (norm_nonneg Tmat⁻¹)
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α ‖Tmat⁻¹‖
    (∫ ω, (∑ t ∈ Finset.range T,
        c t (mfgpcState T dx du h plant c w wHat K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)
          (mfgpcControl T dx du h plant c w wHat K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω))
        ∂banditMeasure T h du) -
      sInf ((fun M ↦ ∑ t ∈ Finset.range T,
        c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t)) ''
        Optimization.dacComparatorSet h dx du κ α) ≤
      banditGpcSmoothPrefactor h (√(condMat Tmat) * κ) α W 1
          (C * (condMat Tmat) ^ 2) (G * (condMat Tmat) ^ 2) (L * (condMat Tmat) ^ 2) D_xu *
        ((du : ℝ) * ((min dx du : ℕ) : ℝ) * (T : ℝ)) ^ (2 / 3 : ℝ) := by
  intro η δ hK K
  set κ_chk := √(condMat Tmat) * κ
  set R_chk := ‖Tmat‖ * ‖Tmat⁻¹‖ / (condMat Tmat) ^ 2
  set C_chk := C * (condMat Tmat) ^ 2
  set G_chk := G * (condMat Tmat) ^ 2
  set L_chk := L * (condMat Tmat) ^ 2
  have hcond1 : 1 ≤ condMat Tmat := one_le_condMat hTmat
  have hcond_pos : 0 < condMat Tmat := lt_of_lt_of_le zero_lt_one hcond1
  have hR_chk_le : R_chk ≤ 1 := by
    dsimp only [R_chk]; rw [← condMat_def]
    calc condMat Tmat / (condMat Tmat) ^ 2
        = (condMat Tmat)⁻¹ := by rw [sq, div_mul_cancel_left₀ hcond_pos.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ hcond1
  have hκ_chk : 0 ≤ κ_chk := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hXD' : stateEnvelope κ_chk α W δ R_chk ≤ D_xu :=
    (stateEnvelope_mono_R hκ_chk hα_pos hW hR_chk_le).trans hXD
  have hs_pos : 0 < ‖Tmat‖ := opNorm_pos_of_isUnit hTmat
  have hs2_ne : ‖Tmat‖ ^ 2 ≠ 0 := pow_ne_zero 2 hs_pos.ne'
  have hη_raw : 0 < ((min dx du : ℕ) : ℝ) ^ (1 / 3 : ℝ) /
      ((du : ℝ) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ)) := eta_smooth_pos' hT
  have hη : 0 < η := mul_pos (inv_pos.mpr (sq_pos_of_pos hs_pos)) hη_raw
  have hδ : 0 < δ := delta_smooth_pos' hT
  have hmaster := mfgpc_similarity_regret_smooth_of_params hT hh hhT plant c hc_conv w wHat
    hTmat hwHat hA hα_pos hα_le hκ_one hB hw hδ le_rfl hC hG hXD' hc_val hc_grad hc_diff hc_lip
    hexp hη M₀ hM₀
  have hR_chk : 0 ≤ R_chk := by dsimp only [R_chk]; positivity
  have hC_chk : 0 ≤ C_chk := by dsimp only [C_chk]; positivity
  have hG_chk : 0 ≤ G_chk := by dsimp only [G_chk]; positivity
  have hL_nn : 0 ≤ L := l2_opNorm_nonneg_of_lip c hc_lip
  have hL_chk : 0 ≤ L_chk := by dsimp only [L_chk]; positivity
  have hD : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ_chk α W δ 1).symm ▸ hXD))
  have hterms := smooth_tuned_terms_le (T := T) (dx := dx) (du := du) (h := h)
    hT hh hκ_chk hα_pos hW hR_chk hC_chk hG_chk hL_chk hD zero_lt_one
  have hη_chk_eq : η * ‖Tmat‖ ^ 2 = ((min dx du : ℕ) : ℝ) ^ (1 / 3 : ℝ) /
      ((du : ℝ) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ)) := by
    dsimp only [η]; rw [mul_comm (‖Tmat‖ ^ 2)⁻¹ _, mul_assoc, inv_mul_cancel₀ hs2_ne, mul_one]
  dsimp only at hmaster hterms
  rw [hη_chk_eq] at hmaster
  simp only [max_self, one_mul, inv_one] at hterms
  have hpref := banditGpcSmoothConstScaled_le_prefactor dx du h hκ_chk hα_pos hW hR_chk
    hC_chk hG_chk hL_chk hD
  have hmono := banditGpcSmoothPrefactor_mono (h := h) hα_pos hκ_chk le_rfl hW le_rfl
    hR_chk hR_chk_le hC_chk le_rfl hG_chk le_rfl hL_chk le_rfl hD le_rfl
  have hrpow : ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ) =
      ((du : ℝ) * ((min dx du : ℕ) : ℝ) * (T : ℝ)) ^ (2 / 3 : ℝ) :=
    (Real.mul_rpow (by positivity) (by positivity)).symm
  rw [← mfgpcExpectedCost_def, ← dacComparatorInfCost_def]
  calc _ ≤ banditGpcSmoothConstScaled dx du h κ_chk α W R_chk C_chk G_chk L_chk D_xu *
          (T : ℝ) ^ (2 / 3 : ℝ) := hmaster.trans hterms
    _ ≤ (banditGpcSmoothPrefactor h κ_chk α W R_chk C_chk G_chk L_chk D_xu *
          ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) * (T : ℝ) ^ (2 / 3 : ℝ) := by gcongr
    _ ≤ (banditGpcSmoothPrefactor h κ_chk α W 1 C_chk G_chk L_chk D_xu *
          ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) * (T : ℝ) ^ (2 / 3 : ℝ) := by gcongr
    _ = _ := by rw [mul_assoc, hrpow]

end TunedMFGPCRegret

end Papers.arxiv_2305_17552
