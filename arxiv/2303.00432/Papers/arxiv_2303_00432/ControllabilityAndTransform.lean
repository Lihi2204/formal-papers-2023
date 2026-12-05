module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naqi Fan, Lijun Zhang, "Realization of the
   transient dynamics of dimension-varying control systems", arXiv:2303.00432,
   https://arxiv.org/abs/2303.00432. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00432.QuotientActions
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Controllable Subspace and Coordinate Transformation on Quotient Space

Formalizes Section 3 (Lemma 1, Definition 10, Lemma 2, and Lemma 3) of Naqi Fan and Lijun Zhang,
*Realization of the transient dynamics of dimension-varying control systems* (`arXiv:2303.00432`).

## Main declarations

* Continuous-time controllability & Gramian range characterization:
  `Papers.«arxiv-2303.00432».exp_smul_mulVec_mem_controllabilitySubspace`,
  `Papers.«arxiv-2303.00432».range_unitControllabilityGramian_eq`,
  `Papers.«arxiv-2303.00432».isQuotientSteerable_iff`,
  `Papers.«arxiv-2303.00432».isQuotientSteerable_zero_iff`.
* **Lemma 1** (`\label{L1}`, `Manuscript.tex:284-349`):
  `Papers.«arxiv-2303.00432».projectedControllabilitySubspace`,
  `Papers.«arxiv-2303.00432».projectedControllabilitySubspace_eq_span`,
  `Papers.«arxiv-2303.00432».lemma1_controllable_subspace_quotient`,
  `Papers.«arxiv-2303.00432».lemma1_steering_equiv`.
* **Definition 10** (`Manuscript.tex:357-363`):
  `Papers.«arxiv-2303.00432».leftSemiTensorAct`,
  `Papers.«arxiv-2303.00432».pseudoCoordSet`,
  `Papers.«arxiv-2303.00432».pseudoCoordTransform`.
* **Lemma 2** (`\label{L2}`, `Manuscript.tex:367-384`):
  `Papers.«arxiv-2303.00432».lemma2_leftSemiTensorAct_equiv`,
  `Papers.«arxiv-2303.00432».lemma2_pseudoCoord_isUnit`,
  `Papers.«arxiv-2303.00432».lemma2_pseudoCoordTransform_embed`.
* **Lemma 3** (`\label{L3}`, `Manuscript.tex:392-405`):
  `Papers.«arxiv-2303.00432».lemma3_sysTrajectory_conj`,
  `Papers.«arxiv-2303.00432».lemma3_projectingTrajectory_conj`,
  `Papers.«arxiv-2303.00432».lemma3_controllabilitySubspace_conj`.
-/

public section

namespace Papers.arxiv_2303_00432

open Matrix CrossDimensional MeasureTheory
open scoped Matrix.Norms.L2Operator

/-! ### 1. Exponential invariance and continuous-time Gramian range on $\mathcal{C}$ -/

/-- The controllable subspace $\mathcal{C}(A, B)$ is $A$-invariant. -/
theorem mulVec_mem_controllabilitySubspace {r m : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) {v : Fin r → ℝ} (hv : v ∈ controllabilitySubspace A B) :
    A *ᵥ v ∈ controllabilitySubspace A B := by
  rw [controllabilitySubspace_eq_reachableSubmodule] at hv ⊢
  exact map_mulVecLin_reachableSubmodule_le A B ⟨v, hv, rfl⟩

/-- The controllable subspace $\mathcal{C}(A, B)$ is $A^k$-invariant for every $k$. -/
theorem pow_mulVec_mem_controllabilitySubspace {r m : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (k : ℕ) {v : Fin r → ℝ}
    (hv : v ∈ controllabilitySubspace A B) :
    (A ^ k) *ᵥ v ∈ controllabilitySubspace A B := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact mulVec_mem_controllabilitySubspace A B ih

/-- Every vector $B u$ belongs to the controllable subspace $\mathcal{C}(A, B)$. -/
theorem mulVec_B_mem_controllabilitySubspace {r m : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (u : Fin m → ℝ) :
    B *ᵥ u ∈ controllabilitySubspace A B := by
  rw [controllabilitySubspace_eq_reachableSubmodule, reachableSubmodule_def]
  have h0 : B *ᵥ u ∈ LinearMap.range ((A ^ 0 * B).mulVecLin) := ⟨u, by simp⟩
  exact le_iSup (fun k : ℕ ↦ LinearMap.range ((A ^ k * B).mulVecLin)) 0 h0

/-- The controllable subspace $\mathcal{C}(A, B)$ is $e^{t A}$-invariant for every $t$. -/
theorem exp_smul_mulVec_mem_controllabilitySubspace {r m : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t : ℝ) {v : Fin r → ℝ}
    (hv : v ∈ controllabilitySubspace A B) :
    NormedSpace.exp (t • A) *ᵥ v ∈ controllabilitySubspace A B := by
  let e : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) := (EuclideanSpace.equiv (Fin r) ℝ).symm
  let WE : Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
    Submodule.map e.toLinearMap (controllabilitySubspace A B)
  have hclosed : IsClosed (WE : Set (EuclideanSpace ℝ (Fin r))) :=
    Submodule.isClosed_of_finiteDimensional _
  have hhasSum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
  let evLin : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    { toFun := fun M ↦ Matrix.toEuclideanLin M (e v)
      map_add' := fun M N ↦ by simp
      map_smul' := fun c M ↦ by simp }
  let ev : Matrix (Fin r) (Fin r) ℝ →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    evLin.mkContinuous ‖e v‖ fun M ↦ by
      have h1 : Matrix.toEuclideanLin M (e v) =
          ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin r) (n := Fin r)).trans
            LinearMap.toContinuousLinearMap M) (e v) := rfl
      change ‖Matrix.toEuclideanLin M (e v)‖ ≤ ‖e v‖ * ‖M‖
      rw [h1, mul_comm, Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.le_opNorm _ (e v)
  have hsum_v := hhasSum.map ev.toAddMonoidHom ev.continuous
  have hmem : ev (NormedSpace.exp (t • A)) ∈ WE := by
    refine hclosed.mem_of_tendsto hsum_v (Filter.Eventually.of_forall fun s ↦ ?_)
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    have hterm : ev ((Nat.factorial k : ℝ)⁻¹ • ((t • A) ^ k)) =
        e (((Nat.factorial k : ℝ)⁻¹ * t ^ k) • ((A ^ k) *ᵥ v)) := by
      ext i
      change ((((Nat.factorial k : ℝ)⁻¹ • ((t • A) ^ k)) *ᵥ v) i) = _
      rw [smul_pow, ← smul_assoc, smul_mulVec]
      rfl
    change ev ((Nat.factorial k : ℝ)⁻¹ • ((t • A) ^ k)) ∈ WE
    rw [hterm]
    exact ⟨_, Submodule.smul_mem _ _ (pow_mulVec_mem_controllabilitySubspace A B k hv), rfl⟩
  rcases hmem with ⟨w, hw, hwe⟩
  have heq : w = NormedSpace.exp (t • A) *ᵥ v := by
    ext i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin r) ↦ z.ofLp i) hwe
  rwa [← heq]

private theorem exp_transpose_eq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (t : ℝ) :
    (NormedSpace.exp (t • A))ᵀ = NormedSpace.exp (t • Aᵀ) := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul]

/-- Orthogonal complement under standard `dotProduct` on `Fin r → ℝ`. -/
private def dotOrth {r : ℕ} (W : Submodule ℝ (Fin r → ℝ)) : Submodule ℝ (Fin r → ℝ) where
  carrier := {x : Fin r → ℝ | ∀ w ∈ W, x ⬝ᵥ w = 0}
  zero_mem' w _ := zero_dotProduct w
  add_mem' hx hy w hw := by rw [add_dotProduct, hx w hw, hy w hw, add_zero]
  smul_mem' c x hx w hw := by rw [smul_dotProduct, hx w hw, smul_zero]

private theorem mem_of_forall_dotOrth {r : ℕ} (W : Submodule ℝ (Fin r → ℝ))
    {v : Fin r → ℝ} (hv : ∀ x ∈ dotOrth W, x ⬝ᵥ v = 0) : v ∈ W := by
  let e : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) := (EuclideanSpace.equiv (Fin r) ℝ).symm
  let WE : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := Submodule.map e.toLinearMap W
  have hmem : e v ∈ WEᗮᗮ := by
    intro y hy
    have hx : y.ofLp ∈ dotOrth W := by
      intro w hw
      have hinner := hy (e w) ⟨w, hw, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      simpa [e] using hinner
    have hdot := hv y.ofLp hx
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change v ⬝ᵥ y.ofLp = 0
    rwa [dotProduct_comm]
  rw [Submodule.orthogonal_orthogonal] at hmem
  rcases hmem with ⟨w, hw, hwe⟩
  have heq : w = v := e.injective hwe
  rwa [← heq]

private theorem finrank_add_finrank_dotOrth {r : ℕ} (W : Submodule ℝ (Fin r → ℝ)) :
    Module.finrank ℝ W + Module.finrank ℝ (dotOrth W) = r := by
  let e : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) := (EuclideanSpace.equiv (Fin r) ℝ).symm
  let WE : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := Submodule.map e.toLinearMap W
  have hW : Module.finrank ℝ W = Module.finrank ℝ WE :=
    (e.submoduleMap W).finrank_eq
  have hO_eq : Submodule.map e.toLinearMap (dotOrth W) = WEᗮ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ z hz
      rcases hz with ⟨w, hw, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa [e, dotProduct_comm] using hx w hw
    · intro hy
      refine ⟨y.ofLp, fun w hw ↦ ?_, rfl⟩
      have hinner := hy (e w) ⟨w, hw, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      simpa [e] using hinner
  have hO : Module.finrank ℝ (dotOrth W) = Module.finrank ℝ (WEᗮ) := by
    rw [← hO_eq]
    exact (e.submoduleMap (dotOrth W)).finrank_eq
  rw [hW, hO, Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]

/-- For any continuous control $u$, the forced integral
$\int_{t_0}^{t_e} e^{(t_e - s) A} B u(s)\,ds$ lies in $\mathcal{C}(A, B)$. -/
theorem forcedIntegral_mem_controllabilitySubspace {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ tₑ : ℝ) {u : ℝ → Fin m → ℝ} (hu : Continuous u) :
    (∫ s in t₀..tₑ, NormedSpace.exp ((tₑ - s) • A) *ᵥ (B *ᵥ u s)) ∈
      controllabilitySubspace A B := by
  refine mem_of_forall_dotOrth (controllabilitySubspace A B) fun x hx ↦ ?_
  let L : (Fin r → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ x ⬝ᵥ v
        map_add' := fun u₁ u₂ ↦ dotProduct_add x u₁ u₂
        map_smul' := fun c u₁ ↦ by simp [dotProduct_smul] }
  have hExp : Continuous (fun s : ℝ ↦ NormedSpace.exp ((tₑ - s) • A)) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt).comp
      (continuous_const.sub continuous_id)
  have hBu : Continuous (fun s : ℝ ↦ B *ᵥ u s) :=
    (B.mulVecLin.continuous_of_finiteDimensional).comp hu
  have hint : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((tₑ - s) • A) *ᵥ (B *ᵥ u s)) volume t₀ tₑ := by
    refine Continuous.intervalIntegrable ?_ t₀ tₑ
    refine continuous_pi fun i ↦ ?_
    change Continuous fun s ↦ ∑ j : Fin r, NormedSpace.exp ((tₑ - s) • A) i j * (B *ᵥ u s) j
    fun_prop
  change L (∫ s in t₀..tₑ, NormedSpace.exp ((tₑ - s) • A) *ᵥ (B *ᵥ u s)) = 0
  rw [← L.intervalIntegral_comp_comm hint]
  have hzero : ∀ s ∈ Set.uIcc t₀ tₑ, L (NormedSpace.exp ((tₑ - s) • A) *ᵥ (B *ᵥ u s)) = 0 :=
    fun s _ ↦ hx _ (exp_smul_mulVec_mem_controllabilitySubspace A B (tₑ - s)
      (mulVec_B_mem_controllabilitySubspace A B (u s)))
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

/-- **Exact range of the continuous-time controllability Gramian**: for $t_0 < t_e$, the range of
the unweighted controllability Gramian $W = \int_{t_0}^{t_e} e^{-s A} B B^T e^{-s A^T}\,ds$
equals the Kalman controllable subspace $\mathcal{C}(A, B)$. -/
theorem range_unitControllabilityGramian_eq {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) {t₀ tₑ : ℝ} (hlt : t₀ < tₑ) :
    LinearMap.range (weightedControllabilityGramian A B (fun _ ↦ 1) t₀ tₑ).mulVecLin =
      controllabilitySubspace A B := by
  let W := weightedControllabilityGramian A B (fun _ ↦ 1) t₀ tₑ
  have hrange_le : LinearMap.range W.mulVecLin ≤ controllabilitySubspace A B := by
    rintro v ⟨η, rfl⟩
    refine mem_of_forall_dotOrth (controllabilitySubspace A B) fun x hx ↦ ?_
    let f : ℝ → Matrix (Fin r) (Fin r) ℝ := fun s ↦
      (1 : ℝ) • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ))
    have hExpA : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • A)) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt).comp
        continuous_neg
    have hExpAt : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • Aᵀ)) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const Aᵀ t).continuousAt).comp
        continuous_neg
    have hf_cont : Continuous f := by
      dsimp only [f]
      have h1 : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • A) * B :=
        continuous_matrix fun i j ↦ by
          change Continuous fun s ↦ ∑ k : Fin r, NormedSpace.exp ((-s) • A) i k * B k j
          fun_prop
      have h2 : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • A) * B * Bᵀ :=
        continuous_matrix fun i j ↦ by
          change Continuous fun s ↦ ∑ k : Fin m, (NormedSpace.exp ((-s) • A) * B) i k * Bᵀ k j
          fun_prop
      have h3 : Continuous fun s : ℝ ↦
          NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ) :=
        continuous_matrix fun i j ↦ by
          change Continuous fun s ↦
            ∑ k : Fin r, (NormedSpace.exp ((-s) • A) * B * Bᵀ) i k *
              NormedSpace.exp ((-s) • Aᵀ) k j
          fun_prop
      simpa using h3
    let L : Matrix (Fin r) (Fin r) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ x ⬝ᵥ (M *ᵥ η)
          map_add' := fun M N ↦ by rw [add_mulVec, dotProduct_add]
          map_smul' := fun c M ↦ by simp [smul_mulVec, dotProduct_smul] }
    have hW_eq : W = ∫ s in t₀..tₑ, f s := weightedControllabilityGramian_def A B (fun _ ↦ 1) t₀ tₑ
    change L W = 0
    rw [hW_eq, ← L.intervalIntegral_comp_comm (hf_cont.intervalIntegrable t₀ tₑ)]
    have hzero : ∀ s ∈ Set.uIcc t₀ tₑ, L (f s) = 0 := fun s _ ↦ by
      dsimp only [L, f]
      simp only [one_smul, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      exact hx _ (exp_smul_mulVec_mem_controllabilitySubspace A B (-s)
        (mulVec_B_mem_controllabilitySubspace A B _))
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hker_le : LinearMap.ker W.mulVecLin ≤ dotOrth (controllabilitySubspace A B) := by
    intro x hxker
    have hWx : W *ᵥ x = 0 := hxker
    have hdot0 : x ⬝ᵥ (W *ᵥ x) = 0 := by rw [hWx, dotProduct_zero]
    rw [dotProduct_weightedControllabilityGramian_mulVec A B hlt.le continuousOn_const x] at hdot0
    set g : ℝ → ℝ := fun s ↦
      (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x)) ⬝ᵥ
        (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x))
    have hExpAt : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • Aᵀ)) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const Aᵀ t).continuousAt).comp
        continuous_neg
    have hv_cont : Continuous fun s : ℝ ↦ Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x) := by
      refine Bᵀ.mulVecLin.toContinuousLinearMap.continuous.comp ?_
      refine continuous_pi fun i ↦ ?_
      change Continuous fun s ↦ ∑ j : Fin r, NormedSpace.exp ((-s) • Aᵀ) i j * x j
      fun_prop
    have hg_cont : Continuous g := by
      dsimp only [g]
      change Continuous fun s ↦
        ∑ j : Fin m, (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x)) j *
          (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x)) j
      fun_prop
    have hg_nonneg : ∀ s, 0 ≤ g s := fun s ↦
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
    have hint0 : ∫ s in t₀..tₑ, g s = 0 := by simpa [g] using hdot0
    have hg_zero : ∀ s ∈ Set.Ioo t₀ tₑ, g s = 0 := by
      intro s hs
      by_contra hne
      have hpos : 0 < g s := lt_of_le_of_ne (hg_nonneg s) (Ne.symm hne)
      have hev : ∀ᶠ r' in nhds s, 0 < g r' ∧ r' ∈ Set.Ioo t₀ tₑ :=
        (hg_cont.continuousAt.eventually (Ioi_mem_nhds hpos)).and (Ioo_mem_nhds hs.1 hs.2)
      obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
      have hsub : Set.Ioo (s - δ) (s + δ) ⊆ Function.support g ∩ Set.Ioc t₀ tₑ := by
        intro r' hr'
        have hdist : dist r' s < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
        obtain ⟨hgr', hr'Ioo⟩ := hδ hdist
        exact ⟨Function.mem_support.mpr hgr'.ne', Set.Ioo_subset_Ioc_self hr'Ioo⟩
      have h0ae : 0 ≤ᵐ[volume.restrict (Set.uIoc t₀ tₑ)] g :=
        Filter.Eventually.of_forall fun r' ↦ hg_nonneg r'
      have hmeas_pos : 0 < volume (Function.support g ∩ Set.Ioc t₀ tₑ) := by
        have hIoo_pos : 0 < volume (Set.Ioo (s - δ) (s + δ)) := by
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_pos.mpr (by linarith)
        exact hIoo_pos.trans_le (measure_mono hsub)
      have hpos_int : 0 < ∫ r' in t₀..tₑ, g r' :=
        (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' h0ae
          (hg_cont.intervalIntegrable t₀ tₑ)).mpr ⟨hlt, hmeas_pos⟩
      linarith
    have hiter : ∀ k : ℕ, ∀ s ∈ Set.Ioo t₀ tₑ,
        (Bᵀ * Aᵀ ^ k) *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x) = 0 := by
      intro k
      induction k with
      | zero =>
        intro s hs
        simpa using dotProduct_self_eq_zero.mp (hg_zero s hs)
      | succ k ih =>
        intro s hs
        have hderiv0 : HasDerivAt
            (fun r' : ℝ ↦ (Bᵀ * Aᵀ ^ k) *ᵥ (NormedSpace.exp ((-r') • Aᵀ) *ᵥ x)) 0 s := by
          refine (hasDerivAt_const s (0 : Fin m → ℝ)).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r' hr'
          exact ih r' hr'
        have hderiv1 : HasDerivAt
            (fun r' : ℝ ↦ (Bᵀ * Aᵀ ^ k) *ᵥ (NormedSpace.exp ((-r') • Aᵀ) *ᵥ x))
            (-((Bᵀ * Aᵀ ^ (k + 1)) *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x))) s := by
          have hexp := (hasDerivAt_exp_smul_mulVec Aᵀ x (-s)).scomp s (hasDerivAt_neg s)
          have hlin := (Bᵀ * Aᵀ ^ k).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
            s hexp
          refine hlin.congr_deriv ?_
          change (Bᵀ * Aᵀ ^ k) *ᵥ ((-1 : ℝ) • ((Aᵀ * NormedSpace.exp ((-s) • Aᵀ)) *ᵥ x)) = _
          rw [neg_one_smul, mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
            Matrix.mul_assoc Bᵀ, ← pow_succ]
        exact neg_eq_zero.mp (hderiv1.unique hderiv0)
    set s₀ : ℝ := (t₀ + tₑ) / 2 with hs₀_def
    have hs₀ : s₀ ∈ Set.Ioo t₀ tₑ := ⟨by rw [hs₀_def]; linarith, by rw [hs₀_def]; linarith⟩
    have hy_orth : NormedSpace.exp ((-s₀) • Aᵀ) *ᵥ x ∈ dotOrth (controllabilitySubspace A B) := by
      let y := NormedSpace.exp ((-s₀) • Aᵀ) *ᵥ x
      let K : Submodule ℝ (Fin r → ℝ) :=
        { carrier := {w : Fin r → ℝ | y ⬝ᵥ w = 0}
          zero_mem' := dotProduct_zero y
          add_mem' := fun ha hb ↦ by change y ⬝ᵥ _ = 0; rw [dotProduct_add, ha, hb, add_zero]
          smul_mem' := fun c _ ha ↦ by change y ⬝ᵥ _ = 0; rw [dotProduct_smul, ha, smul_zero] }
      have hle : controllabilitySubspace A B ≤ K := by
        rw [controllabilitySubspace_eq_reachableSubmodule, reachableSubmodule_def]
        refine iSup_le fun k ↦ ?_
        rintro _ ⟨u, rfl⟩
        change y ⬝ᵥ ((A ^ k * B) *ᵥ u) = 0
        have htr : (A ^ k * B)ᵀ = Bᵀ * Aᵀ ^ k := by
          rw [transpose_mul, transpose_pow]
        rw [dotProduct_mulVec, ← mulVec_transpose, htr, hiter k s₀ hs₀, zero_dotProduct]
      exact fun w hw ↦ hle hw
    intro w hw
    have hw' : NormedSpace.exp (s₀ • A) *ᵥ w ∈ controllabilitySubspace A B :=
      exp_smul_mulVec_mem_controllabilitySubspace A B s₀ hw
    have h0 := hy_orth _ hw'
    have hcalc : (NormedSpace.exp ((-s₀) • Aᵀ) *ᵥ x) ⬝ᵥ (NormedSpace.exp (s₀ • A) *ᵥ w) =
        x ⬝ᵥ w := by
      rw [← exp_transpose_eq A (-s₀), mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
        ← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero, one_mulVec]
    rwa [hcalc] at h0
  have hdim_range : Module.finrank ℝ (LinearMap.range W.mulVecLin) ≤
      Module.finrank ℝ (controllabilitySubspace A B) := Submodule.finrank_mono hrange_le
  have hdim_ker : Module.finrank ℝ (LinearMap.ker W.mulVecLin) ≤
      Module.finrank ℝ (dotOrth (controllabilitySubspace A B)) := Submodule.finrank_mono hker_le
  have hrn : Module.finrank ℝ (LinearMap.range W.mulVecLin) +
      Module.finrank ℝ (LinearMap.ker W.mulVecLin) = r := by
    have h := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
    simpa [Module.finrank_fin_fun] using h
  have hcd := finrank_add_finrank_dotOrth (controllabilitySubspace A B)
  have hdim_eq : Module.finrank ℝ (LinearMap.range W.mulVecLin) =
      Module.finrank ℝ (controllabilitySubspace A B) := by omega
  exact Submodule.eq_of_le_of_finrank_eq hrange_le hdim_eq

/-- Every vector $v \in \mathcal{C}(A, B)$ is reachable in time $t_e - t_0 > 0$ via a continuous
control $u : \mathbb{R} \to \mathbb{R}^m$. -/
theorem exists_continuous_control_forcedIntegral_eq {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) {t₀ tₑ : ℝ} (hlt : t₀ < tₑ) {v : Fin r → ℝ}
    (hv : v ∈ controllabilitySubspace A B) :
    ∃ u : ℝ → Fin m → ℝ, Continuous u ∧
      (∫ s in t₀..tₑ, NormedSpace.exp ((tₑ - s) • A) *ᵥ (B *ᵥ u s)) = v := by
  have hv' : NormedSpace.exp ((-tₑ) • A) *ᵥ v ∈ controllabilitySubspace A B :=
    exp_smul_mulVec_mem_controllabilitySubspace A B (-tₑ) hv
  rw [← range_unitControllabilityGramian_eq A B hlt] at hv'
  rcases hv' with ⟨η, hη⟩
  let u : ℝ → Fin m → ℝ := fun s ↦ Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η)
  have hu : Continuous u := by
    refine Bᵀ.mulVecLin.toContinuousLinearMap.continuous.comp ?_
    have hExpAt : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • Aᵀ)) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const Aᵀ t).continuousAt).comp
        continuous_neg
    refine continuous_pi fun i ↦ ?_
    change Continuous fun s ↦ ∑ j : Fin r, NormedSpace.exp ((-s) • Aᵀ) i j * η j
    fun_prop
  refine ⟨u, hu, ?_⟩
  let f : ℝ → Matrix (Fin r) (Fin r) ℝ := fun s ↦
    (1 : ℝ) • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ))
  have hf_cont : Continuous f := by
    have hExpA : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • A)) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt).comp
        continuous_neg
    have hExpAt : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • Aᵀ)) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const Aᵀ t).continuousAt).comp
        continuous_neg
    have h1 : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • A) * B :=
      continuous_matrix fun i j ↦ by
        change Continuous fun s ↦ ∑ k : Fin r, NormedSpace.exp ((-s) • A) i k * B k j
        fun_prop
    have h2 : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • A) * B * Bᵀ :=
      continuous_matrix fun i j ↦ by
        change Continuous fun s ↦ ∑ k : Fin m, (NormedSpace.exp ((-s) • A) * B) i k * Bᵀ k j
        fun_prop
    have h3 : Continuous fun s : ℝ ↦
        NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ) :=
      continuous_matrix fun i j ↦ by
        change Continuous fun s ↦
          ∑ k : Fin r, (NormedSpace.exp ((-s) • A) * B * Bᵀ) i k *
            NormedSpace.exp ((-s) • Aᵀ) k j
        fun_prop
    simpa [f] using h3
  let E : Matrix (Fin r) (Fin r) ℝ →L[ℝ] (Fin r → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ NormedSpace.exp (tₑ • A) *ᵥ (M *ᵥ η)
        map_add' := fun M N ↦ by rw [add_mulVec, mulVec_add]
        map_smul' := fun c M ↦ by simp [smul_mulVec, mulVec_smul] }
  have hcomm := E.intervalIntegral_comp_comm (hf_cont.intervalIntegrable (μ := volume) t₀ tₑ)
  have hLHS : (∫ s in t₀..tₑ, NormedSpace.exp ((tₑ - s) • A) *ᵥ (B *ᵥ u s)) =
      ∫ s in t₀..tₑ, E (f s) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [E, f, u]
    simp only [one_smul, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
    congr 1
    simp only [← Matrix.mul_assoc]
    congr 3
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
      ← add_smul, sub_eq_add_neg]
  rw [hLHS, hcomm]
  have hW : (∫ s in t₀..tₑ, f s) = weightedControllabilityGramian A B (fun _ ↦ 1) t₀ tₑ :=
    (weightedControllabilityGramian_def A B (fun _ ↦ 1) t₀ tₑ).symm
  change NormedSpace.exp (tₑ • A) *ᵥ ((∫ s in t₀..tₑ, f s) *ᵥ η) = v
  rw [hW]
  change NormedSpace.exp (tₑ • A) *ᵥ
      ((weightedControllabilityGramian A B (fun _ ↦ 1) t₀ tₑ).mulVecLin η) = v
  rw [hη, mulVec_mulVec,
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_mulVec]

/-- **Exact continuous-time steerability characterization**: for $t_0 < t_e$, $\bar{x}_0$ can be
steered to $\bar{x}_e$ on $[t_0, t_e]$ in the projecting system $(\hat{A}, \bar{B})$ if and only
if $x_e - e^{(t_e - t_0) A} x_0 \in \mathcal{C}(A, B)$. -/
theorem isQuotientSteerable_iff {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) {t₀ tₑ : ℝ} (hlt : t₀ < tₑ) (x₀ xₑ : Fin r → ℝ) :
    IsQuotientSteerable A B t₀ tₑ x₀ xₑ ↔
      xₑ - NormedSpace.exp ((tₑ - t₀) • A) *ᵥ x₀ ∈ controllabilitySubspace A B := by
  rw [isQuotientSteerable_iff_exists]
  constructor
  · rintro ⟨u, hu, htraj⟩
    rw [projectingTrajectory_def] at htraj
    have hEq : sysTrajectory A B t₀ x₀ u tₑ = xₑ := embed_injective r htraj
    rw [sysTrajectory_def] at hEq
    have hdiff : xₑ - NormedSpace.exp ((tₑ - t₀) • A) *ᵥ x₀ =
        ∫ s in t₀..tₑ, NormedSpace.exp ((tₑ - s) • A) *ᵥ (B *ᵥ u s) := by
      rw [← hEq, add_sub_cancel_left]
    rw [hdiff]
    exact forcedIntegral_mem_controllabilitySubspace A B t₀ tₑ hu
  · intro hv
    obtain ⟨u, hu, hint⟩ := exists_continuous_control_forcedIntegral_eq A B hlt hv
    refine ⟨u, hu, ?_⟩
    rw [projectingTrajectory_def, sysTrajectory_def, hint, add_sub_cancel]

/-- **Steering to the origin**: for $t_0 < t_e$, $\bar{x}_0$ can be driven to the origin
$\mathbf{0} \in \Omega$ on $[t_0, t_e]$ if and only if $x_0 \in \mathcal{C}(A, B)$. -/
theorem isQuotientSteerable_zero_iff {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) {t₀ tₑ : ℝ} (hlt : t₀ < tₑ) (x₀ : Fin r → ℝ) :
    IsQuotientSteerable A B t₀ tₑ x₀ 0 ↔ x₀ ∈ controllabilitySubspace A B := by
  rw [isQuotientSteerable_iff A B hlt, zero_sub, Submodule.neg_mem_iff]
  constructor
  · intro h
    have h' := exp_smul_mulVec_mem_controllabilitySubspace A B (-(tₑ - t₀)) h
    rw [mulVec_mulVec,
      ← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero, one_mulVec] at h'
    exact h'
  · intro h
    exact exp_smul_mulVec_mem_controllabilitySubspace A B (tₑ - t₀) h

/-! ### 2. Lemma 1: Controllable subspace of the projecting system on $\Omega$ -/

/-- Projected controllable subspace $\bar{\mathcal{C}} = \{\bar{x} \mid x \in \mathcal{C}\} \le
\Omega$ of the projecting system `\eqref{projecting}` (`Manuscript.tex:284-290`). -/
noncomputable def projectedControllabilitySubspace {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) : Submodule ℝ CrossDimQuotient :=
  Submodule.map (embedLinearMap r) (controllabilitySubspace A B)

/-- Membership in `projectedControllabilitySubspace A B`. -/
@[simp, grind =]
theorem mem_projectedControllabilitySubspace_iff {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (z : CrossDimQuotient) :
    z ∈ projectedControllabilitySubspace A B ↔
      ∃ x ∈ controllabilitySubspace A B, embed r x = z := Iff.rfl

/-- An embedded vector $\bar{x} \in \bar{\mathbb{R}}^r$ lies in $\bar{\mathcal{C}}$ if and only
if $x \in \mathcal{C}$. -/
theorem embed_mem_projectedControllabilitySubspace_iff {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (x : Fin r → ℝ) :
    embed r x ∈ projectedControllabilitySubspace A B ↔ x ∈ controllabilitySubspace A B := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    rwa [← embed_injective r hyx]
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- **Lemma 1 span formula** (`\label{L1}`, `Manuscript.tex:284-290`):
$\bar{\mathcal{C}} = \mathrm{span}\{\overline{(A^j B)_{\cdot, c}} \mid 0 \le j < r,\; c \in
\mathrm{Fin}\, m\}$. -/
theorem projectedControllabilitySubspace_eq_span {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) :
    projectedControllabilitySubspace A B =
      Submodule.span ℝ
        (Set.range fun p : Fin r × Fin m ↦
          embed r (fun i : Fin r ↦ (A ^ (p.1 : ℕ) * B) i p.2)) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ controllabilitySubspace A B := hx
    rw [mem_controllabilitySubspace_iff] at hx'
    rcases hx' with ⟨u, rfl⟩
    have hdecomp : controllabilityMatrix A B *ᵥ u =
        ∑ p : Fin (Fintype.card (Fin r)) × Fin m,
          u p • fun i : Fin r ↦ (A ^ (p.1 : ℕ) * B) i p.2 := by
      ext i
      simp [mulVec, dotProduct, controllabilityMatrix_apply, mul_comm]
    rw [embedLinearMap_apply, hdecomp, ← embedLinearMap_apply, map_sum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨⟨Fin.cast (Fintype.card_fin r) p.1, p.2⟩, ?_⟩
    simp
  · rw [Submodule.span_le]
    rintro _ ⟨⟨j, c⟩, rfl⟩
    refine ⟨fun i : Fin r ↦ (A ^ (j : ℕ) * B) i c, ?_, rfl⟩
    change (fun i : Fin r ↦ (A ^ (j : ℕ) * B) i c) ∈ controllabilitySubspace A B
    rw [mem_controllabilitySubspace_iff]
    refine ⟨Pi.single (Fin.cast (Fintype.card_fin r).symm j, c) 1, ?_⟩
    ext i
    simp [mulVec, dotProduct, controllabilityMatrix_apply, Pi.single_apply]

/-- **Lemma 1** (`\label{L1}`, `Manuscript.tex:284-344`):
For any $t_0 < t_e$, the set of states $\bar{x}_0 \in \bar{\mathbb{R}}^r$ drivable to the origin
$\mathbf{0}$ on $[t_0, t_e]$ under the projecting system $\dot{\bar{x}} = \hat{A} \vec{\circ}
\bar{x} + \bar{B} u$ is precisely the projected controllable subspace
$\bar{\mathcal{C}} = \mathrm{span}\{\bar{B}, \overline{AB}, \dots, \overline{A^{r-1} B}\}$. -/
theorem lemma1_controllable_subspace_quotient {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) {t₀ tₑ : ℝ} (hlt : t₀ < tₑ) (x₀ : Fin r → ℝ) :
    IsQuotientSteerable A B t₀ tₑ x₀ 0 ↔
      embed r x₀ ∈ projectedControllabilitySubspace A B := by
  rw [isQuotientSteerable_zero_iff A B hlt, embed_mem_projectedControllabilitySubspace_iff]

/-- **Lemma 1 trajectory-steering equivalence** (`Manuscript.tex:346-349`):
$x(t_0)$ can be steered to $x(t_e)$ in the lifting system `\eqref{lifting}` if and only if
$\bar{x}(t_0)$ can be steered to $\bar{x}(t_e)$ in the projecting system `\eqref{projecting}`. -/
theorem lemma1_steering_equiv {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ tₑ : ℝ) (x₀ xₑ : Fin r → ℝ) :
    (∃ u : ℝ → Fin m → ℝ, Continuous u ∧ sysTrajectory A B t₀ x₀ u tₑ = xₑ) ↔
      IsQuotientSteerable A B t₀ tₑ x₀ xₑ := by
  rw [isQuotientSteerable_iff_exists]
  constructor
  · rintro ⟨u, hu, htraj⟩
    exact ⟨u, hu, by rw [projectingTrajectory_def, htraj]⟩
  · rintro ⟨u, hu, htraj⟩
    rw [projectingTrajectory_def] at htraj
    exact ⟨u, hu, embed_injective r htraj⟩

/-! ### 3. Definition 10, Lemma 2, and Lemma 3: Left STP and coordinate transformations -/

/-- **Definition 10** (`Manuscript.tex:357-363`):
Left semi-tensor product action $A \overrightarrow{\ltimes} x := (A \otimes I_{t/n})(x \otimes
\mathbf{1}_{t/r})$ for $A \in \mathcal{M}_{m \times n}$ and $x \in \mathcal{V}_r$ with
$t = \mathrm{lcm}(n, r)$. -/
@[expose]
def leftSemiTensorAct (A : CrossDimMat) (x : CrossDimVec) : CrossDimVec where
  dim := A.rows * pnatLcmDivLeft A.cols x.dim
  vec :=
    kroneckerReindex A.mat (1 : Matrix (Fin (pnatLcmDivLeft A.cols x.dim))
      (Fin (pnatLcmDivLeft A.cols x.dim)) ℝ) *ᵥ
      (fun k : Fin ((A.cols : ℕ) * (pnatLcmDivLeft A.cols x.dim : ℕ)) ↦
        (liftVecOnes x (pnatLcmDivRight A.cols x.dim)).vec
          (Fin.cast (by
            change (A.cols : ℕ) * (pnatLcmDivLeft A.cols x.dim : ℕ) =
              (x.dim : ℕ) * (pnatLcmDivRight A.cols x.dim : ℕ)
            rw [pnat_mul_lcmDivLeft, pnat_mul_lcmDivRight]) k))

/-- Pseudo-coordinate transformation family
$\langle T_\Lambda \rangle = \{T_\Lambda \otimes I_\alpha \mid \alpha \in \mathbb{N}^+\}$
(`Manuscript.tex:370`). -/
def pseudoCoordSet {d : ℕ+} (T : Matrix (Fin d) (Fin d) ℝ) : Set CrossDimMat :=
  {M : CrossDimMat | ∃ α : ℕ+, M = ⟨d * α, d * α,
    kroneckerReindex T (1 : Matrix (Fin α) (Fin α) ℝ)⟩}

/-- Action of $T_\Lambda \overrightarrow{\ltimes} (y \otimes \mathbf{1}_\alpha)$ equals
$(T_\Lambda y) \otimes \mathbf{1}_\alpha$ (`\eqref{Pseudo_coord_trans}`,
`Manuscript.tex:377-380`). -/
theorem leftSemiTensorAct_liftVecOnes {d : ℕ+} (T : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin d → ℝ) (α : ℕ+) :
    leftSemiTensorAct ⟨d, d, T⟩ (liftVecOnes ⟨d, y⟩ α) = liftVecOnes ⟨d, T *ᵥ y⟩ α := by
  have hlcm : Nat.lcm (d : ℕ) ((d * α : ℕ+) : ℕ) = (d : ℕ) * α := by
    change Nat.lcm (d : ℕ) ((d : ℕ) * α) = (d : ℕ) * α
    exact Nat.lcm_eq_right (dvd_mul_right _ _)
  have hL : pnatLcmDivLeft d (d * α) = α := PNat.eq <| by
    change Nat.lcm (d : ℕ) ((d * α : ℕ+) : ℕ) / (d : ℕ) = α
    rw [hlcm, Nat.mul_div_cancel_left _ d.pos]
  have hR : pnatLcmDivRight d (d * α) = 1 := PNat.eq <| by
    change Nat.lcm (d : ℕ) ((d * α : ℕ+) : ℕ) / ((d * α : ℕ+) : ℕ) = 1
    rw [hlcm, PNat.mul_coe, Nat.div_self (mul_pos d.pos α.pos)]
  have hdim : d * pnatLcmDivLeft d (d * α) = d * α := by rw [hL]
  have hLval : (pnatLcmDivLeft d (d * α) : ℕ) = α := congrArg PNat.val hL
  have hRval : (pnatLcmDivRight d (d * α) : ℕ) = 1 := congrArg PNat.val hR
  refine crossDimVec_eq hdim fun i ↦ ?_
  have hi_lt : (i : ℕ) < (d : ℕ) * α := by
    have h0 : (i : ℕ) < (d : ℕ) * (pnatLcmDivLeft d (d * α) : ℕ) := i.isLt
    rwa [hLval] at h0
  have hkv := kroneckerReindex_mulVec_vecKronecker T
    (1 : Matrix (Fin α) (Fin α) ℝ) y (onesVec α)
  rw [one_mulVec] at hkv
  have hi := congrFun hkv ⟨i, hi_lt⟩
  refine Eq.trans ?_ hi
  change ∑ k : Fin ((d : ℕ) * (pnatLcmDivLeft d (d * α) : ℕ)),
      kroneckerReindex T (1 : Matrix (Fin (pnatLcmDivLeft d (d * α)))
        (Fin (pnatLcmDivLeft d (d * α))) ℝ) ⟨i, i.isLt⟩ k *
        (liftVecOnes (liftVecOnes ⟨d, y⟩ α) (pnatLcmDivRight d (d * α))).vec _ =
    ∑ k : Fin ((d : ℕ) * α),
      kroneckerReindex T (1 : Matrix (Fin α) (Fin α) ℝ) ⟨i, hi_lt⟩ k *
        vecKronecker y (onesVec α) k
  refine Fintype.sum_equiv (finCongr (by rw [hLval])) _ _ fun k ↦ ?_
  congr 1
  · rw [kroneckerReindex_apply, kroneckerReindex_apply]
    congr 1
    · congr 1
      · ext; change (i : ℕ) / (pnatLcmDivLeft d (d * α) : ℕ) = (i : ℕ) / α; rw [hLval]
      · ext; change (k : ℕ) / (pnatLcmDivLeft d (d * α) : ℕ) = (k : ℕ) / α
        generalize (k : ℕ) = kv; rw [hLval]
    · simp only [Matrix.one_apply]
      congr 1
      refine propext ?_
      rw [Fin.ext_iff, Fin.ext_iff]
      change ((i : ℕ) % (pnatLcmDivLeft d (d * α) : ℕ) =
          (k : ℕ) % (pnatLcmDivLeft d (d * α) : ℕ)) ↔
        ((i : ℕ) % (α : ℕ) = (k : ℕ) % (α : ℕ))
      generalize (k : ℕ) = kv
      rw [hLval]
  · have hmul : (d : ℕ) * (pnatLcmDivLeft d (d * α) : ℕ) =
        ((d * α : ℕ+) : ℕ) * (pnatLcmDivRight d (d * α) : ℕ) :=
      (pnat_mul_lcmDivLeft d (d * α)).trans (pnat_mul_lcmDivRight d (d * α)).symm
    have hk_lt : (k : ℕ) < ((d * α : ℕ+) : ℕ) * (pnatLcmDivRight d (d * α) : ℕ) :=
      hmul ▸ k.isLt
    have h1 := liftVecOnes_vec_apply (liftVecOnes ⟨d, y⟩ α) (pnatLcmDivRight d (d * α)) ⟨k, hk_lt⟩
    change (liftVecOnes (liftVecOnes ⟨d, y⟩ α) (pnatLcmDivRight d (d * α))).vec ⟨k, hk_lt⟩ = _
    rw [h1, liftVecOnes_vec_apply, vecKronecker_apply, onesVec_apply, mul_one]
    congr 1; ext
    change (k : ℕ) / (pnatLcmDivRight d (d * α) : ℕ) / (α : ℕ) = (k : ℕ) / (α : ℕ)
    generalize (k : ℕ) = kv
    rw [hRval, Nat.div_one]

/-- **Lemma 2(1)** (`\label{L2}`, `Manuscript.tex:367-382`):
If $y, y_\pi \in \mathbb{R}^d$ are irreducible representatives with $y_\pi = T_\Lambda y$, then
for every $\xi \in \bar{y}$ we have $T_\Lambda \overrightarrow{\ltimes} \xi \in \bar{y}_\pi$. -/
theorem lemma2_leftSemiTensorAct_equiv {d : ℕ+} (T : Matrix (Fin d) (Fin d) ℝ)
    {y y_pi : Fin d → ℝ} (hy_irr : IsIrreducibleVec ⟨d, y⟩) (hT : y_pi = T *ᵥ y)
    {ξ : CrossDimVec} (hξ : ξ ∈ equivClassVec ⟨d, y⟩) :
    leftSemiTensorAct ⟨d, d, T⟩ ξ ∈ equivClassVec ⟨d, y_pi⟩ := by
  have hmin : minimalRep ⟨d, y⟩ = ⟨d, y⟩ := by
    have hu := existsUnique_irreducible_in_equivClassVec ⟨d, y⟩
    have h1 : minimalRep ⟨d, y⟩ ∈ equivClassVec ⟨d, y⟩ ∧ IsIrreducibleVec (minimalRep ⟨d, y⟩) :=
      ⟨(mem_equivClassVec_iff _ _).mpr (crossDimEquiv_symm (crossDimEquiv_minimalRep ⟨d, y⟩)),
        isIrreducibleVec_minimalRep ⟨d, y⟩⟩
    have h2 : (⟨d, y⟩ : CrossDimVec) ∈ equivClassVec ⟨d, y⟩ ∧ IsIrreducibleVec ⟨d, y⟩ :=
      ⟨(mem_equivClassVec_iff _ _).mpr (crossDimEquiv_refl _), hy_irr⟩
    exact hu.unique h1 h2
  obtain ⟨α, rfl⟩ := (mem_equivClassVec_iff_exists_liftVecOnes ⟨d, y⟩ ξ).mp hξ
  rw [hmin, leftSemiTensorAct_liftVecOnes, ← hT, mem_equivClassVec_iff]
  exact crossDimEquiv_symm (crossDimEquiv_liftVecOnes ⟨d, y_pi⟩ α)

/-- **Lemma 2(2)** (`\label{L2}`, `Manuscript.tex:383-384`):
If $T_\Lambda$ is nonsingular (`IsUnit T`), then every member $T_\Lambda \otimes I_\alpha \in
\langle T_\Lambda \rangle$ is nonsingular. -/
theorem lemma2_pseudoCoord_isUnit {d : ℕ+} {T : Matrix (Fin d) (Fin d) ℝ} (hT : IsUnit T)
    (α : ℕ+) :
    IsUnit (kroneckerReindex T (1 : Matrix (Fin α) (Fin α) ℝ)) :=
  isUnit_kroneckerReindex hT isUnit_one

/-- Induced linear isomorphism $\langle T \rangle \overrightarrow{\ltimes} (\cdot)$ on
$\bar{\mathbb{R}}^d \le \Omega$ for an invertible coordinate transformation matrix
$T \in GL_d(\mathbb{R})$ (`Manuscript.tex:370-387`). -/
noncomputable def pseudoCoordTransform {d : ℕ+} (T : Matrix (Fin d) (Fin d) ℝ)
    (hT : IsUnit T) : omegaSubmodule d ≃ₗ[ℝ] omegaSubmodule d :=
  let eT : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' T) (Matrix.toLin' T⁻¹)
      (LinearMap.ext fun x ↦ by
        change T *ᵥ (T⁻¹ *ᵥ x) = x
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv T (Matrix.isUnit_iff_isUnit_det _ |>.mp hT),
          one_mulVec])
      (LinearMap.ext fun x ↦ by
        change T⁻¹ *ᵥ (T *ᵥ x) = x
        rw [mulVec_mulVec, Matrix.nonsing_inv_mul T (Matrix.isUnit_iff_isUnit_det _ |>.mp hT),
          one_mulVec])
  (embedLinearEquiv d).symm.trans (eT.trans (embedLinearEquiv d))

/-- **Lemma 2 action on $\Omega$** (`\label{L2}`, `Manuscript.tex:369-371`):
$\langle T_\Lambda \rangle \overrightarrow{\ltimes} \bar{y} = \overline{T_\Lambda y}$. -/
@[simp]
theorem lemma2_pseudoCoordTransform_embed {d : ℕ+} (T : Matrix (Fin d) (Fin d) ℝ)
    (hT : IsUnit T) (y : Fin d → ℝ) :
    ((pseudoCoordTransform T hT (embedSubCLM d y) : omegaSubmodule d) : CrossDimQuotient) =
      embed d (T *ᵥ y) := by
  have heq : embedSubCLM d y = embedLinearEquiv d y := by
    apply Subtype.ext
    rw [embedSubCLM_val, embedLinearEquiv_apply_val]
  rw [heq, pseudoCoordTransform]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, embedLinearEquiv_apply_val]
  rfl

/-- Conjugation of the matrix exponential: $T e^{s A} T^{-1} = e^{s (T A T^{-1})}$. -/
private lemma mul_exp_smul_mul_inv {r : ℕ+} {T : Matrix (Fin r) (Fin r) ℝ} (hT : IsUnit T)
    (A : Matrix (Fin r) (Fin r) ℝ) (s : ℝ) :
    T * NormedSpace.exp (s • A) * T⁻¹ = NormedSpace.exp (s • (T * A * T⁻¹)) := by
  rw [← Matrix.exp_conj T (s • A) hT, Matrix.mul_smul, Matrix.smul_mul]

/-- **Lemma 3 (lifting trajectory)** (`\label{L3}`, `Manuscript.tex:392-398`):
Under the coordinate transformation $x_\pi = T x$ ($T \in GL_r(\mathbb{R})$), the trajectory of
$\dot{x} = A x + B u$ transforms to the trajectory of $\dot{x}_\pi = A_\pi x_\pi + B_\pi u$
with $A_\pi = T A T^{-1}$ and $B_\pi = T B$. -/
theorem lemma3_sysTrajectory_conj {r m : ℕ+} {T : Matrix (Fin r) (Fin r) ℝ} (hT : IsUnit T)
    (A : Matrix (Fin r) (Fin r) ℝ) (B : Matrix (Fin r) (Fin m) ℝ)
    (t₀ : ℝ) (x₀ : Fin r → ℝ) {u : ℝ → Fin m → ℝ} (hu : Continuous u) (t : ℝ) :
    T *ᵥ sysTrajectory A B t₀ x₀ u t =
      sysTrajectory (T * A * T⁻¹) (T * B) t₀ (T *ᵥ x₀) u t := by
  have hinvT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T (Matrix.isUnit_iff_isUnit_det _ |>.mp hT)
  have hExp_eq : ∀ s (v : Fin r → ℝ),
      T *ᵥ (NormedSpace.exp (s • A) *ᵥ v) =
        NormedSpace.exp (s • (T * A * T⁻¹)) *ᵥ (T *ᵥ v) := fun s v ↦ by
    rw [← mul_exp_smul_mul_inv hT A s, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc (T * NormedSpace.exp (s • A)), hinvT, Matrix.mul_one]
  have hExpA : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A)) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const A s).continuousAt).comp
      (continuous_const.sub continuous_id)
  have hBu : Continuous (fun s : ℝ ↦ B *ᵥ u s) :=
    (B.mulVecLin.continuous_of_finiteDimensional).comp hu
  have hint : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u s)) volume t₀ t := by
    refine Continuous.intervalIntegrable ?_ t₀ t
    refine continuous_pi fun i ↦ ?_
    change Continuous fun s ↦ ∑ j : Fin r, NormedSpace.exp ((t - s) • A) i j * (B *ᵥ u s) j
    fun_prop
  rw [sysTrajectory_def, sysTrajectory_def, mulVec_add, hExp_eq (t - t₀) x₀]
  congr 1
  change T.mulVecLin.toContinuousLinearMap
      (∫ s in t₀..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u s)) = _
  rw [← T.mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change T *ᵥ (NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u s)) = _
  rw [hExp_eq (t - s) (B *ᵥ u s), ← mulVec_mulVec]

/-- **Lemma 3 (projecting system on $\Omega$)** (`\label{L3}`, `Manuscript.tex:399-405`):
Under the pseudo-coordinate transformation $\bar{x}_\pi = \langle T \rangle \overrightarrow{\ltimes}
\bar{x}$, the projected trajectory of $\dot{\bar{x}} = \hat{A} \vec{\circ} \bar{x} + \bar{B} u$
is transformed into the projected trajectory of
$\dot{\bar{x}}_\pi = \hat{A}_\pi \vec{\circ} \bar{x}_\pi + \bar{B}_\pi u$, where
$A_\pi = T A T^{-1}$ and $B_\pi = T B$. -/
theorem lemma3_projectingTrajectory_conj {r m : ℕ+} {T : Matrix (Fin r) (Fin r) ℝ} (hT : IsUnit T)
    (A : Matrix (Fin r) (Fin r) ℝ) (B : Matrix (Fin r) (Fin m) ℝ)
    (t₀ : ℝ) (x₀ : Fin r → ℝ) {u : ℝ → Fin m → ℝ} (hu : Continuous u) (t : ℝ) :
    ((pseudoCoordTransform T hT (projectingTrajectorySub A B t₀ x₀ u t) : omegaSubmodule r) :
      CrossDimQuotient) =
      projectingTrajectory (T * A * T⁻¹) (T * B) t₀ (T *ᵥ x₀) u t := by
  rw [projectingTrajectorySub_def, lemma2_pseudoCoordTransform_embed,
    lemma3_sysTrajectory_conj hT A B t₀ x₀ hu t, projectingTrajectory_def]

/-- **Lemma 3 (controllable subspace covariance)**:
The controllable subspace transforms as $\mathcal{C}(T A T^{-1}, T B) = T \cdot \mathcal{C}(A, B)$
and $\bar{\mathcal{C}}(T A T^{-1}, T B) =
\langle T \rangle \overrightarrow{\ltimes} \bar{\mathcal{C}}(A, B)$. -/
theorem lemma3_controllabilitySubspace_conj {r m : ℕ+} {T : Matrix (Fin r) (Fin r) ℝ}
    (hT : IsUnit T) (A : Matrix (Fin r) (Fin r) ℝ) (B : Matrix (Fin r) (Fin m) ℝ) :
    controllabilitySubspace (T * A * T⁻¹) (T * B) =
      Submodule.map T.mulVecLin (controllabilitySubspace A B) := by
  have hinvT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T (Matrix.isUnit_iff_isUnit_det _ |>.mp hT)
  have hpow : ∀ k : ℕ, (T * A * T⁻¹) ^ k * (T * B) = T * (A ^ k * B) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, pow_succ']
      calc
        T * A * T⁻¹ * (T * (A ^ k * B)) = T * A * (T⁻¹ * T) * (A ^ k * B) := by
          simp only [Matrix.mul_assoc]
        _ = T * (A * A ^ k * B) := by
          rw [hinvT, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [controllabilitySubspace_eq_reachableSubmodule, controllabilitySubspace_eq_reachableSubmodule,
    reachableSubmodule_def, reachableSubmodule_def]
  apply le_antisymm
  · refine iSup_le fun k ↦ ?_
    rintro _ ⟨u, rfl⟩
    change ((T * A * T⁻¹) ^ k * (T * B)) *ᵥ u ∈ _
    rw [hpow k, ← mulVec_mulVec]
    exact ⟨(A ^ k * B) *ᵥ u, le_iSup (fun j : ℕ ↦ LinearMap.range ((A ^ j * B).mulVecLin)) k
      ⟨u, rfl⟩, rfl⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨u, rfl⟩
    rw [Submodule.mem_comap]
    change T *ᵥ ((A ^ k * B) *ᵥ u) ∈
      ⨆ j : ℕ, LinearMap.range (((T * A * T⁻¹) ^ j * (T * B)).mulVecLin)
    rw [mulVec_mulVec, ← hpow k]
    exact le_iSup (fun j : ℕ ↦ LinearMap.range (((T * A * T⁻¹) ^ j * (T * B)).mulVecLin)) k
      ⟨u, rfl⟩

end Papers.arxiv_2303_00432
