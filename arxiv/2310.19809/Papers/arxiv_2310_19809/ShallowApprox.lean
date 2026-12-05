module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juncai He, Xinliang Liu, Jinchao Xu, "MgNO:
   Efficient Parameterization of Linear Operators via Multigrid", arXiv:2310.19809 (v1),
   https://arxiv.org/abs/2310.19809v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2310_19809.Defs

import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Universal Approximation of Shallow Neural Operators and Local Linear Bias (`arXiv:2310.19809v1`)

This module formalizes the universal approximation theorem for shallow neural operators between
Sobolev spaces `H^s(Ω) = W^{s,2}(Ω)` and `H^{s'}(Ω) = W^{s',2}(Ω)` without lifting or projection
layers, together with the five-step proof in the appendix and the local linear bias
parameterization of GNO/FNO hidden layers inside deep neural operators, under standard Lean axioms.

## Main declarations

- **Equivalent Hilbert structure and finite coordinate projections on `W^{s,2}(Ω)`**:
  `Papers.arxiv_2310_19809.WkpHilbert`,
  `Papers.arxiv_2310_19809.wkpHilbertEquiv`,
  `Papers.arxiv_2310_19809.exists_countable_hilbertBasis_wkpHilbert`,
  `Papers.arxiv_2310_19809.exists_wkp_compact_finite_proj_approx`.
- **Five-step proof of shallow neural operator universal approximation**:
  `Papers.arxiv_2310_19809.step1_piecewise_rank_approx`,
  `Papers.arxiv_2310_19809.euclidCube`,
  `Papers.arxiv_2310_19809.coordVec`,
  `Papers.arxiv_2310_19809.step2_finite_dim_discretization`,
  `Papers.arxiv_2310_19809.step3_shallow_nn_cube_approx`,
  `Papers.arxiv_2310_19809.step4_shallow_neural_op_realization`,
  `Papers.arxiv_2310_19809.ShallowNeuralOp.concat`,
  `Papers.arxiv_2310_19809.ValidShallowNeuralOp`,
  `Papers.arxiv_2310_19809.thm_snn_approx`,
  `Papers.arxiv_2310_19809.thm_snn_approx_ennreal_inf`,
  `Papers.arxiv_2310_19809.thm_snn_approx_inf`,
  `Papers.arxiv_2310_19809.thm_snn_approx_gelu`,
  `Papers.arxiv_2310_19809.thm_snn_approx_gelu_inf`.
- **Local linear bias parameterization for GNO and FNO hidden layers**:
  `Papers.arxiv_2310_19809.localLinearBias`,
  `Papers.arxiv_2310_19809.localLinearBias_mem_span`,
  `Papers.arxiv_2310_19809.localLinearOp`,
  `Papers.arxiv_2310_19809.gnoHiddenLayer_eval_eq`.
- **Intended-domain planar `H¹` non-vacuity witness**:
  `Papers.arxiv_2310_19809.planarUnitBall`,
  `Papers.arxiv_2310_19809.planarNormConstOp`,
  `Papers.arxiv_2310_19809.exists_planar_h1_gelu_shallow_approx`.

## Source correspondence

- `NOwNeuron.tex`.
- `Appendix_Approx.tex`.
- Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2310_19809

open MeasureTheory Filter Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Real

/-! ### 1. Equivalent Hilbert Structure and Finite Coordinate Projections on `W^{s,2}(Ω)` -/

section WkpHilbertStructure

private noncomputable def iteratedGradEuclidEquiv (d j : ℕ) :
    TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) j ≃L[ℝ]
      EuclideanSpace ℝ
        (Fin (Module.finrank ℝ (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) j))) :=
  ((Module.finBasis ℝ (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) j)).equivFun.trans
    (WithLp.linearEquiv 2 ℝ
      (Fin (Module.finrank ℝ (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) j)) → ℝ)).symm
  ).toContinuousLinearEquiv

/-- Euclideanized `L²(Ω)` space for weak derivatives of order `j`. -/
abbrev WkpGradSpace {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (j : ℕ) : Type :=
  Lp (EuclideanSpace ℝ
      (Fin (Module.finrank ℝ (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) j)))) 2
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Ambient `L²` product Hilbert space into which `TauCeti.Wkp volume Ω 2 s` embeds boundedly
below. -/
abbrev WkpTotalHilbert {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) : Type :=
  WithLp 2
    (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (Ω : Set (EuclideanSpace ℝ (Fin d)))) ×
      PiLp 2 (fun j : Fin s ↦ WkpGradSpace Ω j.1))

private noncomputable def wkpGradAt {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ∀ (s : ℕ) (j : Fin s),
      TauCeti.Wkp volume Ω 2 s →L[ℝ]
        Lp (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) j.1) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
            (Ω : Set (EuclideanSpace ℝ (Fin d))))
  | 0, j => Fin.elim0 j
  | s + 1, j =>
      Fin.lastCases (TauCeti.Wkp.iteratedGradientL s)
        (fun i ↦ (wkpGradAt Ω s i).comp (TauCeti.Wkp.lowerOrderL s)) j

private theorem wkp_norm_sq_eq_value_add_sum {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ∀ (s : ℕ) (u : TauCeti.Wkp volume Ω 2 s),
      ‖u‖ ^ 2 = ‖TauCeti.Wkp.value s u‖ ^ 2 + ∑ j : Fin s, ‖wkpGradAt Ω s j u‖ ^ 2
  | 0, u => by simp [TauCeti.Wkp.value_zero]
  | s + 1, u => by
      rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq s u,
        wkp_norm_sq_eq_value_add_sum Ω s (TauCeti.Wkp.lowerOrder s u),
        TauCeti.Wkp.value_succ, Fin.sum_univ_castSucc]
      have hcast (i : Fin s) :
          wkpGradAt Ω (s + 1) i.castSucc u = wkpGradAt Ω s i (TauCeti.Wkp.lowerOrder s u) := by
        simp only [wkpGradAt, Fin.lastCases_castSucc, ContinuousLinearMap.comp_apply]
        rw [TauCeti.Wkp.lowerOrderL_apply]
      have hlast :
          wkpGradAt Ω (s + 1) (Fin.last s) u = TauCeti.Wkp.iteratedGradient s u := by
        simp only [wkpGradAt, Fin.lastCases_last]
        exact TauCeti.Wkp.iteratedGradientL_apply s u
      simp only [hcast, hlast]
      ring

private noncomputable def wkpToTotalHilbert {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    TauCeti.Wkp volume Ω 2 s →L[ℝ] WkpTotalHilbert Ω s :=
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let gradComp (j : Fin s) : TauCeti.Wkp volume Ω 2 s →L[ℝ] WkpGradSpace Ω j.1 :=
    ((iteratedGradEuclidEquiv d j.1).toContinuousLinearMap.compLpL 2 μ).comp (wkpGradAt Ω s j)
  let ePi := PiLp.continuousLinearEquiv 2 ℝ (fun j : Fin s ↦ WkpGradSpace Ω j.1)
  let gradPi : TauCeti.Wkp volume Ω 2 s →L[ℝ] PiLp 2 (fun j : Fin s ↦ WkpGradSpace Ω j.1) :=
    ePi.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi gradComp)
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((TauCeti.Wkp.valueL s).prod gradPi)

private theorem norm_le_compLpL_equiv {α F G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F ≃L[ℝ] G) (f : Lp F 2 μ) :
    ‖f‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap.compLpL 2 μ f‖ := by
  have hcomp :
      e.symm.toContinuousLinearMap.compLpL 2 μ (e.toContinuousLinearMap.compLpL 2 μ f) = f := by
    refine Lp.ext ?_
    filter_upwards [e.symm.toContinuousLinearMap.coeFn_compLpL
        (e.toContinuousLinearMap.compLpL 2 μ f),
      e.toContinuousLinearMap.coeFn_compLpL f] with x hx1 hx2
    rw [hx1, hx2]
    exact e.symm_apply_apply (f x)
  calc
    ‖f‖ = ‖e.symm.toContinuousLinearMap.compLpL 2 μ (e.toContinuousLinearMap.compLpL 2 μ f)‖ := by
          rw [hcomp]
    _ ≤ ‖e.symm.toContinuousLinearMap.compLpL 2 μ‖ * ‖e.toContinuousLinearMap.compLpL 2 μ f‖ :=
          (e.symm.toContinuousLinearMap.compLpL 2 μ).le_opNorm _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap.compLpL 2 μ f‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le _) (norm_nonneg _)

private theorem wkpToTotalHilbert_coercive {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    ∃ c > 0, ∀ u : TauCeti.Wkp volume Ω 2 s, c * ‖u‖ ≤ ‖wkpToTotalHilbert Ω s u‖ := by
  let M : ℝ := 1 + ∑ j : Fin s, ‖(iteratedGradEuclidEquiv d j.1).symm.toContinuousLinearMap‖ ^ 2
  have hsum_nn :
      0 ≤ ∑ j : Fin s, ‖(iteratedGradEuclidEquiv d j.1).symm.toContinuousLinearMap‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM_ge_one : 1 ≤ M := by linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  refine ⟨(Real.sqrt M)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hM_pos), fun u ↦ ?_⟩
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hnorm_sq :
      ‖wkpToTotalHilbert Ω s u‖ ^ 2 =
        ‖TauCeti.Wkp.value s u‖ ^ 2 +
          ∑ j : Fin s,
            ‖(iteratedGradEuclidEquiv d j.1).toContinuousLinearMap.compLpL 2 μ
              (wkpGradAt Ω s j u)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [wkpToTotalHilbert, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, PiLp.continuousLinearEquiv_symm_apply,
      PiLp.norm_sq_eq_of_L2, ContinuousLinearMap.pi_apply, TauCeti.Wkp.valueL_apply]
    rfl
  have hbd_sq : ‖u‖ ^ 2 ≤ M * ‖wkpToTotalHilbert Ω s u‖ ^ 2 := by
    rw [wkp_norm_sq_eq_value_add_sum Ω s u, hnorm_sq, mul_add, Finset.mul_sum]
    refine add_le_add (le_mul_of_one_le_left (sq_nonneg _) hM_ge_one)
      (Finset.sum_le_sum fun j _ ↦ ?_)
    have h1 := norm_le_compLpL_equiv (iteratedGradEuclidEquiv d j.1) (wkpGradAt Ω s j u)
    have h2 : ‖wkpGradAt Ω s j u‖ ^ 2 ≤
        ‖(iteratedGradEuclidEquiv d j.1).symm.toContinuousLinearMap‖ ^ 2 *
          ‖(iteratedGradEuclidEquiv d j.1).toContinuousLinearMap.compLpL 2 μ
            (wkpGradAt Ω s j u)‖ ^ 2 := by
      calc
        ‖wkpGradAt Ω s j u‖ ^ 2
            ≤ (‖(iteratedGradEuclidEquiv d j.1).symm.toContinuousLinearMap‖ *
                ‖(iteratedGradEuclidEquiv d j.1).toContinuousLinearMap.compLpL 2 μ
                  (wkpGradAt Ω s j u)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = _ := mul_pow _ _ 2
    have hMj : ‖(iteratedGradEuclidEquiv d j.1).symm.toContinuousLinearMap‖ ^ 2 ≤ M := by
      have hle := Finset.single_le_sum
        (f := fun i : Fin s ↦ ‖(iteratedGradEuclidEquiv d i.1).symm.toContinuousLinearMap‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right hMj (sq_nonneg _))
  have hsq_le : ((Real.sqrt M)⁻¹ * ‖u‖) ^ 2 ≤ ‖wkpToTotalHilbert Ω s u‖ ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hM_pos.le]
    have hmul := mul_le_mul_of_nonneg_left hbd_sq (inv_nonneg.mpr hM_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul] at hmul
  exact le_of_sq_le_sq hsq_le (norm_nonneg _)

/-- Hilbert-renormed copy of the Sobolev space `TauCeti.Wkp volume Ω 2 s` (`H^s(Ω)`), equipped
with an equivalent real Hilbert-space inner product induced by `L²` Euclideanized weak
derivatives up to order `s`. -/
@[ext]
structure WkpHilbert {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) where
  /-- Underlying element of `TauCeti.Wkp volume Ω 2 s`. -/
  val : TauCeti.Wkp volume Ω 2 s

/-- Additive commutative group structure on `WkpHilbert Ω s` transported from `Wkp`. -/
noncomputable instance instAddCommGroupWkpHilbert {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    AddCommGroup (WkpHilbert Ω s) :=
  Equiv.addCommGroup
    { toFun := WkpHilbert.val, invFun := WkpHilbert.mk,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Real module structure on `WkpHilbert Ω s` transported from `Wkp`. -/
noncomputable instance instModuleRealWkpHilbert {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    Module ℝ (WkpHilbert Ω s) :=
  AddEquiv.module ℝ
    { toFun := WkpHilbert.val, invFun := WkpHilbert.mk,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Linear embedding of `WkpHilbert Ω s` into `WkpTotalHilbert Ω s`. -/
noncomputable def wkpHilbertToTotalLinear {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    WkpHilbert Ω s →ₗ[ℝ] WkpTotalHilbert Ω s where
  toFun u := wkpToTotalHilbert Ω s u.val
  map_add' u v := map_add (wkpToTotalHilbert Ω s) u.val v.val
  map_smul' c u := map_smul (wkpToTotalHilbert Ω s) c u.val

/-- Injectivity of `wkpHilbertToTotalLinear Ω s`. -/
theorem wkpHilbertToTotalLinear_injective {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    Function.Injective (wkpHilbertToTotalLinear Ω s) := by
  intro u v huv
  obtain ⟨c, _, hle⟩ := wkpToTotalHilbert_coercive Ω s
  have h1 := hle (u.val - v.val)
  have hsub : wkpToTotalHilbert Ω s (u.val - v.val) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr huv
  rw [hsub, norm_zero] at h1
  have h0 : u.val - v.val = 0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg (u.val - v.val)])
  exact WkpHilbert.ext (sub_eq_zero.mp h0)

/-- Normed additive commutative group structure on `WkpHilbert Ω s` pulled back from the ambient
`L²` product Hilbert space. -/
noncomputable instance instNormedAddCommGroupWkpHilbert {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    NormedAddCommGroup (WkpHilbert Ω s) :=
  NormedAddCommGroup.induced (WkpHilbert Ω s) (WkpTotalHilbert Ω s)
    (wkpHilbertToTotalLinear Ω s) (wkpHilbertToTotalLinear_injective Ω s)

/-- Real inner product space structure on `WkpHilbert Ω s`. -/
noncomputable instance instInnerProductSpaceWkpHilbert {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    InnerProductSpace ℝ (WkpHilbert Ω s) :=
  InnerProductSpace.induced (wkpHilbertToTotalLinear Ω s)

/-- Canonical continuous linear equivalence between `TauCeti.Wkp volume Ω 2 s` and its Hilbert
model `WkpHilbert Ω s`. -/
noncomputable def wkpHilbertEquiv {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    TauCeti.Wkp volume Ω 2 s ≃L[ℝ] WkpHilbert Ω s where
  toFun x := ⟨x⟩
  invFun u := u.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    (({ toFun := fun x ↦ ⟨x⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      TauCeti.Wkp volume Ω 2 s →ₗ[ℝ] WkpHilbert Ω s).mkContinuous ‖wkpToTotalHilbert Ω s‖
        fun x ↦ (wkpToTotalHilbert Ω s).le_opNorm x).continuous
  continuous_invFun :=
    have ⟨c, hc, hle⟩ := wkpToTotalHilbert_coercive Ω s
    (({ toFun := fun u : WkpHilbert Ω s ↦ u.val,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      WkpHilbert Ω s →ₗ[ℝ] TauCeti.Wkp volume Ω 2 s).mkContinuous c⁻¹
        fun u ↦ (le_inv_mul_iff₀ hc).mpr (hle u.val)).continuous

@[simp]
theorem wkpHilbertEquiv_apply_val {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) (u : TauCeti.Wkp volume Ω 2 s) :
    (wkpHilbertEquiv Ω s u).val = u := by
  unfold wkpHilbertEquiv
  rfl

@[simp]
theorem wkpHilbertEquiv_symm_apply {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) (u : WkpHilbert Ω s) :
    (wkpHilbertEquiv Ω s).symm u = u.val := by
  unfold wkpHilbertEquiv
  rfl

/-- Completeness of `WkpHilbert Ω s`, making it a real Hilbert space. -/
instance instCompleteSpaceWkpHilbert {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    CompleteSpace (WkpHilbert Ω s) :=
  ({ toEquiv := (wkpHilbertEquiv Ω s).toEquiv
     uniformContinuous_toFun := (wkpHilbertEquiv Ω s).toContinuousLinearMap.uniformContinuous
     uniformContinuous_invFun :=
       (wkpHilbertEquiv Ω s).symm.toContinuousLinearMap.uniformContinuous } :
    TauCeti.Wkp volume Ω 2 s ≃ᵤ WkpHilbert Ω s).completeSpace_iff.mp inferInstance

/-- Second-countable topology on `WkpHilbert Ω s`, inherited isometrically from the `L²` product
ambient space. -/
instance instSecondCountableTopologyWkpHilbert {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    SecondCountableTopology (WkpHilbert Ω s) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let _ : SecondCountableTopology (PiLp 2 (fun j : Fin s ↦ WkpGradSpace Ω j.1)) :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun j : Fin s ↦ WkpGradSpace Ω j.1)).toHomeomorph.secondCountableTopology
  let _ : SecondCountableTopology (WkpTotalHilbert Ω s) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toHomeomorph.secondCountableTopology
  have hiso : Isometry (fun u : WkpHilbert Ω s ↦ wkpToTotalHilbert Ω s u.val) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  exact hiso.isEmbedding.isInducing.secondCountableTopology

/-- Separability of `WkpHilbert Ω s`. -/
instance instSeparableSpaceWkpHilbert {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    SeparableSpace (WkpHilbert Ω s) :=
  inferInstance

/-- `WkpHilbert Ω s` admits a countable Hilbert basis (complete orthonormal system). -/
theorem exists_countable_hilbertBasis_wkpHilbert {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    ∃ (w : Set (WkpHilbert Ω s)) (b : HilbertBasis w ℝ (WkpHilbert Ω s)),
      Countable w ∧ ⇑b = ((↑) : w → WkpHilbert Ω s) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ (WkpHilbert Ω s)
  have hortho : Orthonormal ℝ ((↑) : w → WkpHilbert Ω s) := hb ▸ b.orthonormal
  have _ : DiscreteTopology w := by
    rw [discreteTopology_iff_forall_isOpen]
    intro S
    rw [isOpen_iff_mem_nhds]
    intro x hx
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x zero_lt_one) fun y hy ↦ ?_
    by_contra hy_not
    have hne : y ≠ x := fun h ↦ hy_not (h ▸ hx)
    have hdist : dist (y : WkpHilbert Ω s) (x : WkpHilbert Ω s) < 1 := hy
    rw [dist_eq_norm] at hdist
    have hsq : ‖(y : WkpHilbert Ω s) - (x : WkpHilbert Ω s)‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hortho.1 y, hortho.1 x, hortho.2 hne]
      ring
    have hlt1 : ‖(y : WkpHilbert Ω s) - (x : WkpHilbert Ω s)‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg ((y : WkpHilbert Ω s) - (x : WkpHilbert Ω s))]
    linarith
  exact ⟨w, b, separableSpace_iff_countable.mp inferInstance, hb⟩

/-- Orthogonal remainder bound for any finite orthonormal sum in a real inner product space:
`‖x - ∑ i ∈ F, ⟪b i, x⟫_ℝ • b i‖ ≤ ‖x‖`. -/
private theorem norm_sub_finset_orthoProj_le {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b : ι → H} (hb : Orthonormal ℝ b) (F : Finset ι) (x : H) :
    ‖x - ∑ i ∈ F, ⟪b i, x⟫_ℝ • b i‖ ≤ ‖x‖ := by
  classical
  let p : H := ∑ i ∈ F, ⟪b i, x⟫_ℝ • b i
  have hinner_b : ∀ j ∈ F, ⟪x - p, b j⟫_ℝ = 0 := by
    intro j hj
    rw [inner_sub_left, sum_inner]
    have hsum : ∑ i ∈ F, ⟪⟪b i, x⟫_ℝ • b i, b j⟫_ℝ = ⟪b j, x⟫_ℝ := by
      have hterm : ∀ i ∈ F,
          ⟪⟪b i, x⟫_ℝ • b i, b j⟫_ℝ = if i = j then ⟪b j, x⟫_ℝ else 0 := by
        intro i _
        rw [real_inner_smul_left, orthonormal_iff_ite.mp hb i j]
        split_ifs with hij
        · subst hij; ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' F j]
      simp [hj]
    rw [hsum, real_inner_comm]
    ring
  have hortho : ⟪x - p, p⟫_ℝ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [real_inner_smul_right, hinner_b j hj, mul_zero]
  have hpyth : ‖x‖ ^ 2 = ‖x - p‖ ^ 2 + ‖p‖ ^ 2 := by
    have hadd : (x - p) + p = x := sub_add_cancel x p
    calc
      ‖x‖ ^ 2 = ‖(x - p) + p‖ ^ 2 := by rw [hadd]
      _ = ‖x - p‖ ^ 2 + 2 * ⟪x - p, p⟫_ℝ + ‖p‖ ^ 2 := norm_add_sq_real (x - p) p
      _ = ‖x - p‖ ^ 2 + ‖p‖ ^ 2 := by rw [hortho]; ring
  have hsq : ‖x - p‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖p‖]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- Uniform finite-rank Hilbert-basis approximation on compact subsets of any real Hilbert space.
-/
private theorem exists_hilbert_compact_finset_approx {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set H} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (w : Set H) (b : HilbertBasis w ℝ H) (F : Finset w),
      ∀ x ∈ K, ‖x - ∑ i ∈ F, ⟪b i, x⟫_ℝ • b i‖ ≤ δ := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  refine ⟨w, b, ?_⟩
  have hδ3 : 0 < δ / 3 := by positivity
  have hpointwise : ∀ y : H, ∃ Fy : Finset w, ∀ F : Finset w,
      Fy ⊆ F → ‖y - ∑ i ∈ F, ⟪b i, y⟫_ℝ • b i‖ < δ / 3 := by
    intro y
    have hsum : HasSum (fun i : w ↦ ⟪b i, y⟫_ℝ • b i) y := by
      simpa only [b.repr_apply_apply] using b.hasSum_repr y
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hsum
    obtain ⟨Fy, hFy⟩ := hsum (δ / 3) hδ3
    refine ⟨Fy, fun F hF ↦ ?_⟩
    have hd := hFy F hF
    rwa [dist_eq_norm, norm_sub_rev] at hd
  choose F_of hF_of using hpointwise
  obtain ⟨t, hcov⟩ :=
    hK.elim_finite_subcover (fun y : H ↦ Metric.ball y (δ / 3)) (fun _ ↦ Metric.isOpen_ball)
      (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ3⟩)
  let F : Finset w := t.biUnion F_of
  refine ⟨F, fun x hx ↦ ?_⟩
  have hx_cov := hcov hx
  simp only [mem_iUnion, Metric.mem_ball, dist_eq_norm] at hx_cov
  obtain ⟨y, hyt, hxy⟩ := hx_cov
  have hyF : ‖y - ∑ i ∈ F, ⟪b i, y⟫_ℝ • b i‖ < δ / 3 :=
    hF_of y F (Finset.subset_biUnion_of_mem F_of hyt)
  have hdecomp :
      x - ∑ i ∈ F, ⟪b i, x⟫_ℝ • b i =
        ((x - y) - ∑ i ∈ F, ⟪b i, x - y⟫_ℝ • b i) + (y - ∑ i ∈ F, ⟪b i, y⟫_ℝ • b i) := by
    have hsub_sum :
        (∑ i ∈ F, ⟪b i, x - y⟫_ℝ • b i) =
          (∑ i ∈ F, ⟪b i, x⟫_ℝ • b i) - ∑ i ∈ F, ⟪b i, y⟫_ℝ • b i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sub_right, sub_smul]
    rw [hsub_sum]
    abel
  have hxy_proj : ‖(x - y) - ∑ i ∈ F, ⟪b i, x - y⟫_ℝ • b i‖ ≤ ‖x - y‖ :=
    norm_sub_finset_orthoProj_le b.orthonormal F (x - y)
  calc
    ‖x - ∑ i ∈ F, ⟪b i, x⟫_ℝ • b i‖
        ≤ ‖(x - y) - ∑ i ∈ F, ⟪b i, x - y⟫_ℝ • b i‖ + ‖y - ∑ i ∈ F, ⟪b i, y⟫_ℝ • b i‖ := by
          rw [hdecomp]; exact norm_add_le _ _
    _ ≤ ‖x - y‖ + δ / 3 := add_le_add hxy_proj hyF.le
    _ ≤ δ / 3 + δ / 3 := add_le_add hxy.le le_rfl
    _ ≤ δ := by linarith

/-- On any compact set `C ⊆ TauCeti.Wkp volume Ω 2 s` and `δ > 0`, there exist `k : ℕ`, basis
elements `φ : Fin k → TauCeti.Wkp volume Ω 2 s`, and continuous linear coordinate functionals
`coord : Fin k → (TauCeti.Wkp volume Ω 2 s →L[ℝ] ℝ)` induced by an orthonormal basis of
`WkpHilbert Ω s` such that `coord i (φ j) = if i = j then 1 else 0` and
`‖u - ∑ j : Fin k, coord j u • φ j‖ ≤ δ` uniformly for all `u ∈ C`. -/
theorem exists_wkp_compact_finite_proj_approx {d s : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {C : Set (TauCeti.Wkp volume Ω 2 s)} (hC : IsCompact C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (φ : Fin k → TauCeti.Wkp volume Ω 2 s)
      (coord : Fin k → TauCeti.Wkp volume Ω 2 s →L[ℝ] ℝ),
      (∀ i j : Fin k, coord i (φ j) = if i = j then 1 else 0) ∧
      ∀ u ∈ C, ‖u - ∑ j : Fin k, coord j u • φ j‖ ≤ δ := by
  classical
  let e := wkpHilbertEquiv Ω s
  let L : ℝ := max ‖e.symm.toContinuousLinearMap‖ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨w, b, F, hF⟩ :=
    exists_hilbert_compact_finset_approx (hC.image e.continuous) (div_pos hδ hL_pos)
  let eFin : Fin F.card ≃ F := F.equivFin.symm
  let φ : Fin F.card → TauCeti.Wkp volume Ω 2 s := fun j ↦ e.symm (b (eFin j).1)
  let coord : Fin F.card → TauCeti.Wkp volume Ω 2 s →L[ℝ] ℝ :=
    fun j ↦ (innerSL ℝ (b (eFin j).1)).comp e.toContinuousLinearMap
  refine ⟨F.card, φ, coord, ?_, ?_⟩
  · intro i j
    simp only [coord, φ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e.apply_symm_apply, innerSL_apply_apply, orthonormal_iff_ite.mp b.orthonormal]
    have hinj : (eFin i).1 = (eFin j).1 ↔ i = j := by
      constructor
      · intro h; exact eFin.injective (Subtype.ext h)
      · intro h; subst h; rfl
    simp [hinj]
  · intro u hu
    have hsum_eq :
        ∑ j : Fin F.card, coord j u • φ j =
          e.symm (∑ x ∈ F, ⟪b x, e u⟫_ℝ • b x) := by
      rw [map_sum]
      have hattach :
          (∑ x ∈ F, e.symm (⟪b x, e u⟫_ℝ • b x)) =
            ∑ x ∈ F.attach, e.symm (⟪b x.1, e u⟫_ℝ • b x.1) := (Finset.sum_attach F _).symm
      rw [hattach]
      refine Fintype.sum_equiv eFin _ _ fun j ↦ ?_
      simp [coord, φ]
    have hdiff :
        u - ∑ j : Fin F.card, coord j u • φ j =
          e.symm (e u - ∑ x ∈ F, ⟪b x, e u⟫_ℝ • b x) := by
      rw [hsum_eq, map_sub, e.symm_apply_apply]
    rw [hdiff]
    calc
      ‖e.symm.toContinuousLinearMap (e u - ∑ x ∈ F, ⟪b x, e u⟫_ℝ • b x)‖
          ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e u - ∑ x ∈ F, ⟪b x, e u⟫_ℝ • b x‖ :=
            e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ L * (δ / L) :=
            mul_le_mul (le_max_left _ _) (hF (e u) ⟨u, hu, rfl⟩) (norm_nonneg _) hL_pos.le
      _ = δ := mul_div_cancel₀ δ hL_pos.ne'

end WkpHilbertStructure

/-! ### 2. Five-Step Proof of Shallow Neural Operator Universal Approximation -/

section ShallowUniversalApprox

private theorem continuous_sum_fin {X Y : Type*} [TopologicalSpace X]
    [AddCommMonoid Y] [TopologicalSpace Y] [ContinuousAdd Y] {n : ℕ}
    {g : Fin n → X → Y} (hg : ∀ i : Fin n, Continuous (g i)) :
    Continuous fun x ↦ ∑ i : Fin n, g i x := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    have heq : (fun x ↦ ∑ i : Fin (n + 1), g i x) =
        fun x ↦ g 0 x + ∑ i : Fin n, g i.succ x := by
      ext x
      exact Fin.sum_univ_succ _
    rw [heq]
    exact (hg 0).add (ih fun i ↦ hg i.succ)

/-- Finite-rank continuous functional approximation of a continuous operator `Ostar` on a compact
subset `C ⊆ TauCeti.Wkp volume Ω 2 s` via a tent-function partition of unity. -/
theorem step1_piecewise_rank_approx {d s s' : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {C : Set (TauCeti.Wkp volume Ω 2 s)} (hC : IsCompact C)
    {Ostar : TauCeti.Wkp volume Ω 2 s → TauCeti.Wkp volume Ω 2 s'}
    (hOstar : ContinuousOn Ostar C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (f : Fin m → TauCeti.Wkp volume Ω 2 s → ℝ)
      (φ_out : Fin m → TauCeti.Wkp volume Ω 2 s'),
      (∀ i : Fin m, Continuous (f i)) ∧
      ∀ u ∈ C, ‖Ostar u - ∑ i : Fin m, f i u • φ_out i‖ ≤ ε / 3 := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun _ hu ↦ False.elim hu⟩
  have hε3 : 0 < ε / 3 := by positivity
  have hloc : ∀ y : C, ∃ r > 0, ∀ u ∈ C, dist u y.1 < r → ‖Ostar u - Ostar y.1‖ ≤ ε / 3 := by
    intro y
    have hcont := Metric.continuousWithinAt_iff.mp (hOstar y.1 y.2) (ε / 3) hε3
    obtain ⟨r, hr_pos, hr⟩ := hcont
    refine ⟨r, hr_pos, fun u hu hdist ↦ ?_⟩
    rw [← dist_eq_norm]
    exact (hr hu hdist).le
  choose r hr_pos hr_bd using hloc
  obtain ⟨t, hcov⟩ :=
    hC.elim_finite_subcover (fun y : C ↦ Metric.ball y.1 (r y)) (fun _ ↦ Metric.isOpen_ball)
      (fun u hu ↦ mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr_pos ⟨u, hu⟩)⟩)
  let m : ℕ := t.card
  let eFin : Fin m ≃ t := t.equivFin.symm
  let center : Fin m → C := fun i ↦ (eFin i).1
  let rad : Fin m → ℝ := fun i ↦ r (center i)
  let g : Fin m → TauCeti.Wkp volume Ω 2 s → ℝ :=
    fun i u ↦ max 0 (rad i - dist u (center i).1)
  have hg_cont : ∀ i : Fin m, Continuous (g i) := fun i ↦
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hg_nonneg : ∀ (i : Fin m) u, 0 ≤ g i u := fun _ _ ↦ le_max_left 0 _
  let G : TauCeti.Wkp volume Ω 2 s → ℝ := fun u ↦ ∑ i : Fin m, g i u
  have hG_cont : Continuous G := continuous_sum_fin hg_cont
  have hG_pos_on_C : ∀ u ∈ C, 0 < G u := by
    intro u hu
    have hu_cov := hcov hu
    simp only [mem_iUnion, Metric.mem_ball] at hu_cov
    obtain ⟨y, hyt, hdist⟩ := hu_cov
    let i₀ : Fin m := eFin.symm ⟨y, hyt⟩
    have hi₀_eq : center i₀ = y := by simp [center, i₀]
    have hgi₀_pos : 0 < g i₀ u := by
      simp only [g, rad, hi₀_eq, lt_max_iff]
      exact Or.inr (sub_pos.mpr hdist)
    exact lt_of_lt_of_le hgi₀_pos
      (Finset.single_le_sum (fun i _ ↦ hg_nonneg i u) (Finset.mem_univ i₀))
  obtain ⟨u_min, hu_min_mem, hu_min⟩ := hC.exists_isMinOn hCne hG_cont.continuousOn
  let δ₀ : ℝ := G u_min
  have hδ₀_pos : 0 < δ₀ := hG_pos_on_C u_min hu_min_mem
  let denom : TauCeti.Wkp volume Ω 2 s → ℝ := fun u ↦ max δ₀ (G u)
  have hdenom_cont : Continuous denom := continuous_const.max hG_cont
  have hdenom_pos : ∀ u, 0 < denom u := fun u ↦ lt_of_lt_of_le hδ₀_pos (le_max_left _ _)
  let f : Fin m → TauCeti.Wkp volume Ω 2 s → ℝ := fun i u ↦ g i u / denom u
  let φ_out : Fin m → TauCeti.Wkp volume Ω 2 s' := fun i ↦ Ostar (center i).1
  refine ⟨m, f, φ_out, fun i ↦ (hg_cont i).div hdenom_cont (fun u ↦ (hdenom_pos u).ne'), ?_⟩
  intro u hu
  have hGu_ge : δ₀ ≤ G u := isMinOn_iff.mp hu_min u hu
  have hdenom_eq : denom u = G u := max_eq_right hGu_ge
  have hGu_pos : 0 < G u := hG_pos_on_C u hu
  have hf_nonneg : ∀ i : Fin m, 0 ≤ f i u := fun i ↦
    div_nonneg (hg_nonneg i u) (hdenom_pos u).le
  have hf_sum : ∑ i : Fin m, f i u = 1 := by
    simp only [f, hdenom_eq, ← Finset.sum_div]
    exact div_self hGu_pos.ne'
  have hterm_bd : ∀ i : Fin m, f i u * ‖Ostar u - φ_out i‖ ≤ f i u * (ε / 3) := by
    intro i
    by_cases hgi : g i u = 0
    · have hfi : f i u = 0 := by simp [f, hgi]
      simp [hfi]
    · have hgi_pos : 0 < g i u := lt_of_le_of_ne (hg_nonneg i u) (Ne.symm hgi)
      have hdist : dist u (center i).1 < rad i := by
        simp only [g, lt_max_iff, lt_irrefl, false_or, sub_pos] at hgi_pos
        exact hgi_pos
      exact mul_le_mul_of_nonneg_left (hr_bd (center i) u hu hdist) (hf_nonneg i)
  have hdecomp :
      Ostar u - ∑ i : Fin m, f i u • φ_out i =
        ∑ i : Fin m, f i u • (Ostar u - φ_out i) := by
    calc
      Ostar u - ∑ i : Fin m, f i u • φ_out i
          = (∑ i : Fin m, f i u) • Ostar u - ∑ i : Fin m, f i u • φ_out i := by
            rw [hf_sum, one_smul]
      _ = (∑ i : Fin m, f i u • Ostar u) - ∑ i : Fin m, f i u • φ_out i := by
            rw [Finset.sum_smul]
      _ = ∑ i : Fin m, f i u • (Ostar u - φ_out i) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ (smul_sub (f i u) (Ostar u) (φ_out i)).symm
  rw [hdecomp]
  calc
    ‖∑ i : Fin m, f i u • (Ostar u - φ_out i)‖
        ≤ ∑ i : Fin m, ‖f i u • (Ostar u - φ_out i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin m, f i u * ‖Ostar u - φ_out i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hf_nonneg i)]
    _ ≤ ∑ i : Fin m, f i u * (ε / 3) := Finset.sum_le_sum fun i _ ↦ hterm_bd i
    _ = (∑ i : Fin m, f i u) * (ε / 3) := (Finset.sum_mul _ _ _).symm
    _ = ε / 3 := by rw [hf_sum, one_mul]

/-- Closed hypercube `[-M, M]^k` in `EuclideanSpace ℝ (Fin k)`. -/
def euclidCube (k : ℕ) (M : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∀ j : Fin k, x.ofLp j ∈ Set.Icc (-M) M}

@[simp]
theorem mem_euclidCube_iff {k : ℕ} {M : ℝ} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ euclidCube k M ↔ ∀ j : Fin k, x.ofLp j ∈ Set.Icc (-M) M := by
  unfold euclidCube
  rfl

/-- Compactness of the closed Euclidean hypercube `euclidCube k M`. -/
theorem isCompact_euclidCube (k : ℕ) (M : ℝ) : IsCompact (euclidCube k M) := by
  have heq :
      euclidCube k M =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm ''
          Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (-M) M) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofLp, fun j _ ↦ hx j, rfl⟩
    · rintro ⟨y, hy, rfl⟩ j
      exact hy j (Set.mem_univ j)
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.continuous

/-- Euclidean coordinate vector `u ↦ (coord_1 u, ..., coord_k u)` associated to `k` continuous
linear functionals on `TauCeti.Wkp volume Ω 2 s`. -/
noncomputable def coordVec {d s k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (coord : Fin k → TauCeti.Wkp volume Ω 2 s →L[ℝ] ℝ)
    (u : TauCeti.Wkp volume Ω 2 s) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j : Fin k ↦ coord j u

@[simp]
theorem coordVec_ofLp {d s k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (coord : Fin k → TauCeti.Wkp volume Ω 2 s →L[ℝ] ℝ)
    (u : TauCeti.Wkp volume Ω 2 s) (j : Fin k) :
    (coordVec coord u).ofLp j = coord j u := by
  unfold coordVec
  rfl

/-- Uniform continuity along a compact subset: if `C ⊆ X` is compact and `g : X → ℝ` is globally
continuous, then for every `η > 0` there exists `δ > 0` such that `‖u - v‖ ≤ δ → |g u - g v| ≤ η`
whenever `u ∈ C` and `v : X`. -/
private theorem exists_pos_forall_mem_compact_sub_le {X : Type*} [SeminormedAddCommGroup X]
    {C : Set X} (hC : IsCompact C) {g : X → ℝ} (hg : Continuous g) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ u ∈ C, ∀ v : X, ‖u - v‖ ≤ δ → |g u - g v| ≤ η := by
  classical
  have hη2 : 0 < η / 2 := by positivity
  have hloc : ∀ y : X, ∃ r > 0, ∀ z : X, dist z y < r → |g z - g y| < η / 2 := by
    intro y
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hg.continuousAt (η / 2) hη2
    exact ⟨r, hr_pos, fun z hz ↦ by simpa [Real.dist_eq] using hr hz⟩
  choose r hr_pos hr_bd using hloc
  obtain ⟨t, hcov⟩ :=
    hC.elim_finite_subcover (fun y : X ↦ Metric.ball y (r y / 2)) (fun _ ↦ Metric.isOpen_ball)
      (fun u _ ↦ mem_iUnion.mpr ⟨u, Metric.mem_ball_self (half_pos (hr_pos u))⟩)
  have hex_min : ∀ s : Finset X, ∃ δ > 0, ∀ y ∈ s, δ < r y / 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨δ', hδ'_pos, hδ'⟩ := ih
      have hra4 : 0 < r a / 4 := by linarith [hr_pos a]
      let δ := min (r a / 4) δ'
      have hδ_pos : 0 < δ := lt_min hra4 hδ'_pos
      refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hr_pos y])
      · exact lt_of_le_of_lt (min_le_right _ _) (hδ' y hys)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hex_min t
  refine ⟨δ, hδ_pos, fun u hu v huv ↦ ?_⟩
  have hu_cov := hcov hu
  simp only [mem_iUnion, Metric.mem_ball] at hu_cov
  obtain ⟨y, hyt, huy⟩ := hu_cov
  have huy_full : dist u y < r y := lt_trans huy (by linarith [hr_pos y])
  have hvy : dist v y < r y := by
    calc
      dist v y ≤ dist v u + dist u y := dist_triangle v u y
      _ = ‖u - v‖ + dist u y := by rw [dist_comm v u, dist_eq_norm]
      _ < r y / 2 + r y / 2 := add_lt_add (lt_of_le_of_lt huv (hδ_lt y hyt)) huy
      _ = r y := add_halves (r y)
  calc
    |g u - g v| = |(g u - g y) - (g v - g y)| := by ring_nf
    _ ≤ |g u - g y| + |g v - g y| := abs_sub _ _
    _ ≤ η / 2 + η / 2 := add_le_add (hr_bd y u huy_full).le (hr_bd y v hvy).le
    _ = η := add_halves η

/-- Finite-dimensional Sobolev discretization of continuous functionals `f_i : H^s(Ω) → ℝ`:
for any compact `C ⊆ TauCeti.Wkp volume Ω 2 s`, continuous functionals `f_i`, output elements
`φ_out i`, and `ε > 0`, there exist `k : ℕ`, basis elements `φ`, continuous linear coordinate
functionals `coord`, and a cube radius `M ≥ 0` such that `coordVec coord u ∈ euclidCube k M` and
`‖f i u • φ_out i - f i (∑ j, coord j u • φ j) • φ_out i‖ ≤ ε / (3 * m)` for all `u ∈ C` and
`i : Fin m`. -/
theorem step2_finite_dim_discretization {d s s' m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {C : Set (TauCeti.Wkp volume Ω 2 s)} (hC : IsCompact C)
    {f : Fin m → TauCeti.Wkp volume Ω 2 s → ℝ} (hf : ∀ i : Fin m, Continuous (f i))
    (φ_out : Fin m → TauCeti.Wkp volume Ω 2 s') {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (φ : Fin k → TauCeti.Wkp volume Ω 2 s)
      (coord : Fin k → TauCeti.Wkp volume Ω 2 s →L[ℝ] ℝ) (M : ℝ),
      0 ≤ M ∧
      (∀ i j : Fin k, coord i (φ j) = if i = j then 1 else 0) ∧
      (∀ u ∈ C, coordVec coord u ∈ euclidCube k M) ∧
      ∀ (i : Fin m),
        Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦ f i (∑ j : Fin k, x.ofLp j • φ j)) ∧
        ∀ u ∈ C,
          ‖f i u • φ_out i -
              f i (∑ j : Fin k, (coordVec coord u).ofLp j • φ j) • φ_out i‖ ≤
            ε / (3 * (m : ℝ)) := by
  classical
  have hex_i : ∀ i : Fin m, ∃ δi > 0, ∀ u ∈ C, ∀ v : TauCeti.Wkp volume Ω 2 s,
      ‖u - v‖ ≤ δi → ‖f i u • φ_out i - f i v • φ_out i‖ ≤ ε / (3 * (m : ℝ)) := by
    intro i
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr i.pos
    let denom : ℝ := 3 * (m : ℝ) * max ‖φ_out i‖ 1
    have hdenom_pos : 0 < denom := by positivity
    obtain ⟨δi, hδi_pos, hδi⟩ :=
      exists_pos_forall_mem_compact_sub_le hC (hf i) (div_pos hε hdenom_pos)
    refine ⟨δi, hδi_pos, fun u hu v huv ↦ ?_⟩
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc
      |f i u - f i v| * ‖φ_out i‖
          ≤ (ε / denom) * max ‖φ_out i‖ 1 :=
            mul_le_mul (hδi u hu v huv) (le_max_left _ _) (norm_nonneg _) (by positivity)
      _ = ε / (3 * (m : ℝ)) := by
            have hmax_pos : (0 : ℝ) < max ‖φ_out i‖ 1 :=
              lt_of_lt_of_le zero_lt_one (le_max_right _ _)
            have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
            have hmax_ne : max ‖φ_out i‖ 1 ≠ 0 := hmax_pos.ne'
            simp only [denom]
            field_simp [hm_ne, hmax_ne]
  choose δ_fn hδ_pos hδ_bd using hex_i
  have hex_δ : ∀ s_fin : Finset (Fin m), ∃ δ > 0, ∀ i ∈ s_fin, δ ≤ δ_fn i := by
    intro s_fin
    induction s_fin using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s_fin ha ih =>
      obtain ⟨δ', hδ'_pos, hδ'⟩ := ih
      refine ⟨min (δ_fn a) δ', lt_min (hδ_pos a) hδ'_pos, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (hδ' i his)
  obtain ⟨δ, hδ, hδ_le⟩ := hex_δ Finset.univ
  obtain ⟨k, φ, coord, hortho, hproj⟩ := exists_wkp_compact_finite_proj_approx hC hδ
  have hex_M_j : ∀ j : Fin k, ∃ Mj ≥ 0, ∀ u ∈ C, |coord j u| ≤ Mj := by
    intro j
    obtain ⟨Mj, hMj⟩ := (hC.image (coord j).continuous).isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max Mj 0, le_max_right _ _, fun u hu ↦ ?_⟩
    have hmem := hMj ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact hmem.trans (le_max_left _ _)
  choose M_fn hM_nn hM_bd using hex_M_j
  let M : ℝ := ∑ j : Fin k, M_fn j
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ hM_nn j
  refine ⟨k, φ, coord, M, hM_nonneg, hortho, ?_, ?_⟩
  · intro u hu j
    rw [coordVec_ofLp, Set.mem_Icc, ← abs_le]
    exact (hM_bd j u hu).trans
      (Finset.single_le_sum (fun r _ ↦ hM_nn r) (Finset.mem_univ j))
  · intro i
    refine ⟨?_, ?_⟩
    · refine (hf i).comp (continuous_sum_fin fun j ↦ ?_)
      exact (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j).smul continuous_const
    · intro u hu
      exact hδ_bd i u hu _ ((hproj u hu).trans (hδ_le i (Finset.mem_univ i)))

/-- Shallow Euclidean neural-network approximation of a continuous discretized functional
`F_in : EuclideanSpace ℝ (Fin k) → ℝ` on the hypercube `euclidCube k M` for non-polynomial
continuous activation `σ : ℝ → ℝ`, scaled by an output Sobolev element `φ_i`. -/
theorem step3_shallow_nn_cube_approx {d s' k m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    (M : ℝ) {F_in : EuclideanSpace ℝ (Fin k) → ℝ}
    (hF : ContinuousOn F_in (euclidCube k M))
    (φ_i : TauCeti.Wkp volume Ω 2 s') (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n_i : ℕ) (w : Fin n_i → Fin k → ℝ) (b a : Fin n_i → ℝ),
      (φ_i ≠ 0 → ∀ x ∈ euclidCube k M,
        |F_in x - ∑ j : Fin n_i, a j * σ ((∑ r : Fin k, w j r * x.ofLp r) + b j)| ≤
          ε / (3 * (m : ℝ) * ‖φ_i‖)) ∧
      ∀ x ∈ euclidCube k M,
        ‖F_in x • φ_i -
            (∑ j : Fin n_i, a j * σ ((∑ r : Fin k, w j r * x.ofLp r) + b j)) • φ_i‖ ≤
          ε / (3 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hφ : φ_i = 0
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun hne ↦ absurd hφ hne, fun x _ ↦ ?_⟩
    subst hφ
    simp only [smul_zero, sub_self, norm_zero]
    positivity
  · have hφ_pos : 0 < ‖φ_i‖ := norm_pos_iff.mpr hφ
    have hη : 0 < ε / (3 * (m : ℝ) * ‖φ_i‖) := by positivity
    obtain ⟨n_i, W₁, b₁, w₂, happrox⟩ :=
      NeuralNetwork.exists_singleHiddenLayerZeroBias_approx_compact_of_not_polynomial
        hσ hnotpoly (isCompact_euclidCube k M) hF hη
    refine ⟨n_i, fun j r ↦ W₁ j r, b₁, w₂, ?_, ?_⟩
    · intro _ x hx
      have hlt := happrox x hx
      rw [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayerZeroBias] at hlt
      have hsum_eq :
          (∑ j : Fin n_i, w₂ j * σ ((W₁.mulVec x.ofLp) j + b₁ j)) =
            ∑ j : Fin n_i, w₂ j * σ ((∑ r : Fin k, W₁ j r * x.ofLp r) + b₁ j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Matrix.mulVec, dotProduct]
      rw [hsum_eq, abs_sub_comm] at hlt
      exact hlt.le
    · intro x hx
      have hlt := happrox x hx
      rw [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayerZeroBias] at hlt
      have hsum_eq :
          (∑ j : Fin n_i, w₂ j * σ ((W₁.mulVec x.ofLp) j + b₁ j)) =
            ∑ j : Fin n_i, w₂ j * σ ((∑ r : Fin k, W₁ j r * x.ofLp r) + b₁ j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Matrix.mulVec, dotProduct]
      rw [hsum_eq, abs_sub_comm] at hlt
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hφ_ne : ‖φ_i‖ ≠ 0 := hφ_pos.ne'
      calc
        |F_in x - ∑ j : Fin n_i, w₂ j * σ ((∑ r : Fin k, W₁ j r * x.ofLp r) + b₁ j)| * ‖φ_i‖
            ≤ (ε / (3 * (m : ℝ) * ‖φ_i‖)) * ‖φ_i‖ :=
              mul_le_mul_of_nonneg_right hlt.le hφ_pos.le
        _ = ε / (3 * (m : ℝ)) := by field_simp [hm_ne, hφ_ne]

/-- Constructive rank-one shallow neural operator realizing a scalar shallow network on the
constant Sobolev subspace `ℝ · 1_Ω ⊆ W^{s',2}(Ω)` and projecting onto `φ_i` via the normalized
`L²(Ω)` inner product against `1_Ω`. -/
noncomputable def buildRankOneShallowOp {d s s' k n_i : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (coord : Fin k → TauCeti.Wkp volume Ω 2 s →L[ℝ] ℝ)
    (φ_i : TauCeti.Wkp volume Ω 2 s')
    (w : Fin n_i → Fin k → ℝ) (b a : Fin n_i → ℝ) :
    ShallowNeuralOp Ω s s' n_i :=
  let oneVal := TauCeti.Wkp.value s' (constWkp hΩ s' 1)
  let avgOneL : TauCeti.Wkp volume Ω 2 s' →L[ℝ] ℝ :=
    (‖oneVal‖ ^ 2)⁻¹ • (innerSL ℝ oneVal).comp (TauCeti.Wkp.valueL s')
  { inOp := fun j ↦ (∑ r : Fin k, w j r • coord r).smulRight (constWkp hΩ s' 1)
    bias := fun j ↦ constWkp hΩ s' (b j)
    outOp := fun j ↦ (a j • avgOneL).smulRight φ_i }

/-- Exact Sobolev admissibility and evaluation formula for `buildRankOneShallowOp` on any
nonempty bounded open domain `Ω`. -/
theorem step4_shallow_neural_op_realization {d s s' k n_i : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (coord : Fin k → TauCeti.Wkp volume Ω 2 s →L[ℝ] ℝ)
    (φ_i : TauCeti.Wkp volume Ω 2 s')
    (w : Fin n_i → Fin k → ℝ) (b a : Fin n_i → ℝ) (σ : ℝ → ℝ) :
    (buildRankOneShallowOp hΩ coord φ_i w b a).AdmissibleOn σ Set.univ ∧
    (∀ u : TauCeti.Wkp volume Ω 2 s,
      (buildRankOneShallowOp hΩ coord φ_i w b a).eval σ u =
        (∑ j : Fin n_i, a j * σ ((∑ r : Fin k, w j r * coord r u) + b j)) • φ_i) := by
  let O_i := buildRankOneShallowOp hΩ coord φ_i w b a
  have hin_add_bias : ∀ (u : TauCeti.Wkp volume Ω 2 s) (j : Fin n_i),
      O_i.inOp j u + O_i.bias j =
        constWkp hΩ s' ((∑ r : Fin k, w j r * coord r u) + b j) := by
    intro u j
    simp only [O_i, buildRankOneShallowOp, ContinuousLinearMap.smulRight_apply,
      sum_apply, smul_apply, smul_eq_mul, smul_constWkp_one]
    exact (constWkp_add hΩ s' _ _).symm
  have hout_const : ∀ (j : Fin n_i) (c : ℝ),
      O_i.outOp j (constWkp hΩ s' c) = (a j * c) • φ_i := by
    intro j c
    let oneVal := TauCeti.Wkp.value s' (constWkp hΩ s' 1)
    have hone_pos : 0 < ‖oneVal‖ := constWkp_one_value_norm_pos hne hΩ s'
    have hone_sq_ne : ‖oneVal‖ ^ 2 ≠ 0 := pow_ne_zero 2 hone_pos.ne'
    have hval_c : TauCeti.Wkp.value s' (constWkp hΩ s' c) = c • oneVal := by
      rw [← smul_constWkp_one hΩ s' c, ← TauCeti.Wkp.valueL_apply, map_smul,
        TauCeti.Wkp.valueL_apply]
    dsimp only [O_i, buildRankOneShallowOp]
    rw [ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply,
      ContinuousLinearMap.comp_apply, TauCeti.Wkp.valueL_apply, innerSL_apply_apply,
      hval_c, real_inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul, smul_eq_mul]
    congr 1
    change a j * ((‖oneVal‖ ^ 2)⁻¹ * (c * ‖oneVal‖ ^ 2)) = a j * c
    field_simp [hone_sq_ne]
  refine ⟨?_, ?_⟩
  · rw [ShallowNeuralOp.admissibleOn_iff]
    intro u _ j
    rw [hin_add_bias u j]
    exact ⟨constWkp hΩ s' (σ ((∑ r : Fin k, w j r * coord r u) + b j)),
      isSobolevActValue_constWkp hΩ s' σ _⟩
  · intro u
    rw [ShallowNeuralOp.eval_def, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hin_add_bias u j, applySobolevAct_constWkp, hout_const j]

/-- Global continuity of `(buildRankOneShallowOp hΩ coord φ_i w b a).eval σ` whenever `σ` is
continuous. -/
theorem continuous_eval_buildRankOneShallowOp {d s s' k n_i : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (coord : Fin k → TauCeti.Wkp volume Ω 2 s →L[ℝ] ℝ)
    (φ_i : TauCeti.Wkp volume Ω 2 s')
    (w : Fin n_i → Fin k → ℝ) (b a : Fin n_i → ℝ) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous ((buildRankOneShallowOp hΩ coord φ_i w b a).eval σ) := by
  have heq : (buildRankOneShallowOp hΩ coord φ_i w b a).eval σ =
      fun u ↦ (∑ j : Fin n_i, a j * σ ((∑ r : Fin k, w j r * coord r u) + b j)) • φ_i :=
    funext (step4_shallow_neural_op_realization hne hΩ coord φ_i w b a σ).2
  rw [heq]
  refine (continuous_sum_fin fun j ↦ ?_).smul continuous_const
  refine continuous_const.mul (hσ.comp ?_)
  exact (continuous_sum_fin fun r ↦ continuous_const.mul (coord r).continuous).add
    continuous_const

namespace ShallowNeuralOp

private def castWidth {d s s' n₁ n₂ : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (h : n₁ = n₂) (O : ShallowNeuralOp Ω s s' n₁) : ShallowNeuralOp Ω s s' n₂ :=
  h ▸ O

private theorem eval_castWidth {d s s' n₁ n₂ : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (h : n₁ = n₂) (O : ShallowNeuralOp Ω s s' n₁) (σ : ℝ → ℝ)
    (u : TauCeti.Wkp volume Ω 2 s) :
    (castWidth h O).eval σ u = O.eval σ u := by
  cases h; rfl

private theorem admissibleOn_castWidth {d s s' n₁ n₂ : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (h : n₁ = n₂) {O : ShallowNeuralOp Ω s s' n₁} {σ : ℝ → ℝ}
    {C : Set (TauCeti.Wkp volume Ω 2 s)} (hO : O.AdmissibleOn σ C) :
    (castWidth h O).AdmissibleOn σ C := by
  cases h; exact hO

/-- Indexed concatenation of `m` shallow neural operators `O i : ShallowNeuralOp Ω s s' (n i)`
into a single shallow neural operator of total neuron width `∑ i : Fin m, n i`. -/
noncomputable def concat {d s s' : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    ∀ {m : ℕ} {n : Fin m → ℕ},
      (∀ i : Fin m, ShallowNeuralOp Ω s s' (n i)) →
        ShallowNeuralOp Ω s s' (∑ i : Fin m, n i)
  | 0, n, _ => castWidth (by simp : 0 = ∑ i : Fin 0, n i) ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  | m + 1, n, O =>
      castWidth (Fin.sum_univ_succ n).symm ((O 0).append (concat fun i ↦ O i.succ))

@[simp]
theorem eval_concat {d s s' : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    ∀ {m : ℕ} {n : Fin m → ℕ} (O : ∀ i : Fin m, ShallowNeuralOp Ω s s' (n i))
      (σ : ℝ → ℝ) (u : TauCeti.Wkp volume Ω 2 s),
      (concat O).eval σ u = ∑ i : Fin m, (O i).eval σ u
  | 0, _, _, σ, u => by simp [concat, eval_castWidth]
  | m + 1, _, O, σ, u => by
      rw [concat, eval_castWidth, eval_append, eval_concat (fun i ↦ O i.succ) σ u,
        Fin.sum_univ_succ]

/-- Indexed concatenation preserves `AdmissibleOn`. -/
theorem admissibleOn_concat {d s s' : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    ∀ {m : ℕ} {n : Fin m → ℕ} {O : ∀ i : Fin m, ShallowNeuralOp Ω s s' (n i)}
      {σ : ℝ → ℝ} {C : Set (TauCeti.Wkp volume Ω 2 s)},
      (∀ i : Fin m, (O i).AdmissibleOn σ C) → (concat O).AdmissibleOn σ C
  | 0, _, _, _, _, _ => by
      refine admissibleOn_castWidth _ ?_
      rw [admissibleOn_iff]
      intro _ _ i
      exact i.elim0
  | m + 1, _, _, _, _, h =>
      admissibleOn_castWidth _ (admissibleOn_append (h 0) (admissibleOn_concat fun i ↦ h i.succ))

/-- Indexed concatenation preserves global continuity of `eval σ`. -/
theorem continuous_eval_concat {d s s' m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {n : Fin m → ℕ} {O : ∀ i : Fin m, ShallowNeuralOp Ω s s' (n i)} {σ : ℝ → ℝ}
    (hcont : ∀ i : Fin m, Continuous ((O i).eval σ)) :
    Continuous ((concat O).eval σ) := by
  have heq : (concat O).eval σ = fun u ↦ ∑ i : Fin m, (O i).eval σ u :=
    funext (eval_concat O σ)
  rw [heq]
  exact continuous_sum_fin hcont

end ShallowNeuralOp

/-- Class `Ξ_n` of globally Sobolev-admissible, continuous shallow neural operators of width `n`
from `W^{s,2}(Ω)` to `W^{s',2}(Ω)` under activation `σ`. -/
abbrev ValidShallowNeuralOp {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s s' n : ℕ)
    (σ : ℝ → ℝ) : Type _ :=
  {O : ShallowNeuralOp Ω s s' n // O.AdmissibleOn σ Set.univ ∧ Continuous (O.eval σ)}

/-- **Universal Approximation Theorem for Shallow Neural Operators**: for any nonempty bounded
open set `Ω ⊆ EuclideanSpace ℝ (Fin d)`, any Sobolev orders `s, s' : ℕ`, any continuous
non-polynomial activation `σ : ℝ → ℝ`, any compact set `C ⊆ TauCeti.Wkp volume Ω 2 s`, any
operator `Ostar : TauCeti.Wkp volume Ω 2 s → TauCeti.Wkp volume Ω 2 s'` continuous on `C`, and
any `ε > 0`, there exist a neuron width `n : ℕ` and a globally Sobolev-admissible, continuous
shallow neural operator `O : ShallowNeuralOp Ω s s' n` such that `‖Ostar u - O.eval σ u‖ ≤ ε` for
all `u ∈ C`. -/
theorem thm_snn_approx {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (s s' : ℕ) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hnotpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {Ostar : TauCeti.Wkp volume Ω 2 s → TauCeti.Wkp volume Ω 2 s'}
    {C : Set (TauCeti.Wkp volume Ω 2 s)} (hC : IsCompact C)
    (hOstar : ContinuousOn Ostar C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (O : ShallowNeuralOp Ω s s' n),
      O.AdmissibleOn σ Set.univ ∧ Continuous (O.eval σ) ∧
      ∀ u ∈ C, ‖Ostar u - O.eval σ u‖ ≤ ε := by
  classical
  obtain ⟨m, f, φ_out, hf_cont, hstep1⟩ := step1_piecewise_rank_approx hC hOstar hε
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · let O₀ : ShallowNeuralOp Ω s s' 0 := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
    have hadm₀ : O₀.AdmissibleOn σ Set.univ := by
      rw [ShallowNeuralOp.admissibleOn_iff]
      intro _ _ i
      exact i.elim0
    have hcont₀ : Continuous (O₀.eval σ) := by
      have heq : O₀.eval σ = fun _ ↦ 0 := funext (O₀.eval_zero_neurons σ)
      rw [heq]
      exact continuous_const
    refine ⟨0, O₀, hadm₀, hcont₀, fun u hu ↦ ?_⟩
    rw [ShallowNeuralOp.eval_zero_neurons, sub_zero]
    have h1 := hstep1 u hu
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h1
    linarith
  · obtain ⟨k, φ, coord, M, -, -, hu_cube, hstep2⟩ :=
      step2_finite_dim_discretization hC hf_cont φ_out hε
    let F_fn : Fin m → EuclideanSpace ℝ (Fin k) → ℝ :=
      fun i x ↦ f i (∑ j : Fin k, x.ofLp j • φ j)
    have hstep3_all : ∀ i : Fin m,
        ∃ (n_i : ℕ) (w : Fin n_i → Fin k → ℝ) (b a : Fin n_i → ℝ),
          ∀ x ∈ euclidCube k M,
            ‖F_fn i x • φ_out i -
                (∑ j : Fin n_i, a j * σ ((∑ r : Fin k, w j r * x.ofLp r) + b j)) • φ_out i‖ ≤
              ε / (3 * (m : ℝ)) := by
      intro i
      obtain ⟨n_i, w, b, a, -, hbd⟩ :=
        step3_shallow_nn_cube_approx hσ hnotpoly M (hstep2 i).1.continuousOn (φ_out i) hm hε
      exact ⟨n_i, w, b, a, hbd⟩
    choose n_fn w_fn b_fn a_fn hstep3 using hstep3_all
    let O_fn : ∀ i : Fin m, ShallowNeuralOp Ω s s' (n_fn i) :=
      fun i ↦ buildRankOneShallowOp hΩ coord (φ_out i) (w_fn i) (b_fn i) (a_fn i)
    let O : ShallowNeuralOp Ω s s' (∑ i : Fin m, n_fn i) := ShallowNeuralOp.concat O_fn
    have hadm_i : ∀ i : Fin m, (O_fn i).AdmissibleOn σ Set.univ := fun i ↦
      (step4_shallow_neural_op_realization hne hΩ coord (φ_out i)
        (w_fn i) (b_fn i) (a_fn i) σ).1
    have hcont_i : ∀ i : Fin m, Continuous ((O_fn i).eval σ) := fun i ↦
      continuous_eval_buildRankOneShallowOp hne hΩ coord (φ_out i)
        (w_fn i) (b_fn i) (a_fn i) hσ
    refine ⟨∑ i : Fin m, n_fn i, O, ShallowNeuralOp.admissibleOn_concat hadm_i,
      ShallowNeuralOp.continuous_eval_concat hcont_i, fun u hu ↦ ?_⟩
    rw [ShallowNeuralOp.eval_concat]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hterm_i : ∀ i : Fin m,
        ‖f i u • φ_out i - (O_fn i).eval σ u‖ ≤ 2 * ε / (3 * (m : ℝ)) := by
      intro i
      have heval_i := (step4_shallow_neural_op_realization hne hΩ coord (φ_out i)
        (w_fn i) (b_fn i) (a_fn i) σ).2 u
      rw [heval_i]
      have h2 := (hstep2 i).2 u hu
      have h3 := hstep3 i (coordVec coord u) (hu_cube u hu)
      simp only [coordVec_ofLp] at h3
      calc
        ‖f i u • φ_out i -
            (∑ j : Fin (n_fn i), a_fn i j * σ ((∑ r : Fin k, w_fn i j r * coord r u) + b_fn i j)) •
              φ_out i‖
            ≤ ‖f i u • φ_out i - F_fn i (coordVec coord u) • φ_out i‖ +
                ‖F_fn i (coordVec coord u) • φ_out i -
                  (∑ j : Fin (n_fn i),
                    a_fn i j * σ ((∑ r : Fin k, w_fn i j r * coord r u) + b_fn i j)) •
                    φ_out i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε / (3 * (m : ℝ)) + ε / (3 * (m : ℝ)) := add_le_add h2 h3
        _ = 2 * ε / (3 * (m : ℝ)) := by ring
    calc
      ‖Ostar u - ∑ i : Fin m, (O_fn i).eval σ u‖
          ≤ ‖Ostar u - ∑ i : Fin m, f i u • φ_out i‖ +
              ‖(∑ i : Fin m, f i u • φ_out i) - ∑ i : Fin m, (O_fn i).eval σ u‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 3 + ∑ i : Fin m, ‖f i u • φ_out i - (O_fn i).eval σ u‖ := by
            refine add_le_add (hstep1 u hu) ?_
            rw [← Finset.sum_sub_distrib]
            exact norm_sum_le _ _
      _ ≤ ε / 3 + ∑ _i : Fin m, (2 * ε / (3 * (m : ℝ))) :=
            add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hterm_i i)
      _ = ε / 3 + (m : ℝ) * (2 * ε / (3 * (m : ℝ))) := by simp
      _ = ε := by field_simp [hm_ne]; ring

/-- For **every** `O : ValidShallowNeuralOp Ω s s' n σ`, compact `C`, and `ContinuousOn Ostar C`,
the error image `(fun u ↦ ‖Ostar u - O.1.eval σ u‖) '' C` is bounded above in `ℝ`. -/
theorem bddAbove_image_shallowErr_valid {d s s' n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {σ : ℝ → ℝ}
    {Ostar : TauCeti.Wkp volume Ω 2 s → TauCeti.Wkp volume Ω 2 s'}
    {C : Set (TauCeti.Wkp volume Ω 2 s)} (hC : IsCompact C)
    (hOstar : ContinuousOn Ostar C) (O : ValidShallowNeuralOp Ω s s' n σ) :
    BddAbove ((fun u ↦ ‖Ostar u - O.1.eval σ u‖) '' C) :=
  (hC.image_of_continuousOn (hOstar.sub O.2.2.continuousOn).norm).bddAbove

/-- Nonnegativity and lower-boundedness of the `sSup` approximation error over `C` across
`ValidShallowNeuralOp Ω s s' n σ`. -/
theorem bddBelow_range_sSup_shallowErr_valid {d s s' n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (σ : ℝ → ℝ)
    (Ostar : TauCeti.Wkp volume Ω 2 s → TauCeti.Wkp volume Ω 2 s')
    (C : Set (TauCeti.Wkp volume Ω 2 s)) :
    BddBelow
      (Set.range fun O : ValidShallowNeuralOp Ω s s' n σ ↦
        sSup ((fun u ↦ ‖Ostar u - O.1.eval σ u‖) '' C)) :=
  ⟨0, by rintro _ ⟨O, rfl⟩; exact Real.sSup_nonneg (by rintro _ ⟨u, _, rfl⟩; exact norm_nonneg _)⟩

/-- Complete-lattice `ℝ≥0∞` infimum-supremum universal approximation over all globally admissible
shallow neural operators `{O : ShallowNeuralOp Ω s s' n // O.AdmissibleOn σ Set.univ}`: free of
conditional-lattice `sSup`/`sInf` truncation for arbitrary `C` (empty or nonempty). -/
theorem thm_snn_approx_ennreal_inf {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (s s' : ℕ) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hnotpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {Ostar : TauCeti.Wkp volume Ω 2 s → TauCeti.Wkp volume Ω 2 s'}
    {C : Set (TauCeti.Wkp volume Ω 2 s)} (hC : IsCompact C)
    (hOstar : ContinuousOn Ostar C) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ,
      (⨅ O : {O : ShallowNeuralOp Ω s s' n // O.AdmissibleOn σ Set.univ},
        ⨆ u ∈ C, (‖Ostar u - O.1.eval σ u‖₊ : ℝ≥0∞)) ≤ ENNReal.ofReal ε := by
  obtain ⟨n, O₀, hadm₀, -, hO₀⟩ := thm_snn_approx hne hΩ s s' hσ hnotpoly hC hOstar hε
  refine ⟨n, (iInf_le _ ⟨O₀, hadm₀⟩).trans ?_⟩
  refine iSup₂_le fun u hu ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal (hO₀ u hu)

/-- Real-valued `sInf`-`sSup` formulation of universal approximation on any nonempty compact set
`C ⊆ TauCeti.Wkp volume Ω 2 s` over `ValidShallowNeuralOp Ω s s' n σ`, where every `O` in the
infimum satisfies `BddAbove ((fun u ↦ ‖Ostar u - O.1.eval σ u‖) '' C)`
(`bddAbove_image_shallowErr_valid`). -/
theorem thm_snn_approx_inf {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (s s' : ℕ) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hnotpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {Ostar : TauCeti.Wkp volume Ω 2 s → TauCeti.Wkp volume Ω 2 s'}
    {C : Set (TauCeti.Wkp volume Ω 2 s)} (hCne : C.Nonempty) (hC : IsCompact C)
    (hOstar : ContinuousOn Ostar C) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ,
      (⨅ O : ValidShallowNeuralOp Ω s s' n σ,
        sSup ((fun u ↦ ‖Ostar u - O.1.eval σ u‖) '' C)) ≤ ε := by
  obtain ⟨n, O₀, hadm₀, hcont₀, hO₀⟩ := thm_snn_approx hne hΩ s s' hσ hnotpoly hC hOstar hε
  let V₀ : ValidShallowNeuralOp Ω s s' n σ := ⟨O₀, hadm₀, hcont₀⟩
  refine ⟨n, (ciInf_le (bddBelow_range_sSup_shallowErr_valid σ Ostar C) V₀).trans ?_⟩
  refine csSup_le (hCne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hO₀ u hu

/-- Universal approximation of continuous operators between Sobolev spaces by shallow neural
operators with GELU activation. -/
theorem thm_snn_approx_gelu {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (s s' : ℕ)
    {Ostar : TauCeti.Wkp volume Ω 2 s → TauCeti.Wkp volume Ω 2 s'}
    {C : Set (TauCeti.Wkp volume Ω 2 s)} (hC : IsCompact C)
    (hOstar : ContinuousOn Ostar C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (O : ShallowNeuralOp Ω s s' n),
      O.AdmissibleOn gelu Set.univ ∧ Continuous (O.eval gelu) ∧
      ∀ u ∈ C, ‖Ostar u - O.eval gelu u‖ ≤ ε :=
  thm_snn_approx hne hΩ s s' continuous_gelu not_isPolynomialFun_gelu hC hOstar hε

/-- Real-valued `sInf`-`sSup` universal approximation on nonempty compact sets for shallow neural
operators with GELU activation over `ValidShallowNeuralOp`. -/
theorem thm_snn_approx_gelu_inf {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (s s' : ℕ)
    {Ostar : TauCeti.Wkp volume Ω 2 s → TauCeti.Wkp volume Ω 2 s'}
    {C : Set (TauCeti.Wkp volume Ω 2 s)} (hCne : C.Nonempty) (hC : IsCompact C)
    (hOstar : ContinuousOn Ostar C) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ,
      (⨅ O : ValidShallowNeuralOp Ω s s' n gelu,
        sSup ((fun u ↦ ‖Ostar u - O.1.eval gelu u‖) '' C)) ≤ ε :=
  thm_snn_approx_inf hne hΩ s s' continuous_gelu not_isPolynomialFun_gelu hCne hC hOstar hε

end ShallowUniversalApprox

/-! ### 3. Local Linear Bias Parameterization for GNO and FNO Hidden Layers -/

section LocalLinearBias

/-- Local linear bias `B^ℓ h^{ℓ-1} + b^ℓ` in `WkpProd Ω s' n` parameterized by a channel mixing
matrix `Bmat : Matrix (Fin n) (Fin n) ℝ` and scalar bias vector `bvec : Fin n → ℝ`, with `i`-th
component `(∑ j, Bmat i j • hprev j) + bvec i • constWkp hΩ s' 1`. -/
noncomputable def localLinearBias {d s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Bmat : Matrix (Fin n) (Fin n) ℝ) (bvec : Fin n → ℝ)
    (hprev : WkpProd Ω s' n) : WkpProd Ω s' n :=
  WithLp.toLp 2 fun i : Fin n ↦
    (∑ j : Fin n, Bmat i j • hprev j) + bvec i • constWkp hΩ s' 1

/-- Definitional equation for `localLinearBias`. -/
theorem localLinearBias_def {d s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Bmat : Matrix (Fin n) (Fin n) ℝ) (bvec : Fin n → ℝ)
    (hprev : WkpProd Ω s' n) :
    localLinearBias hΩ Bmat bvec hprev =
      WithLp.toLp 2 fun i : Fin n ↦
        (∑ j : Fin n, Bmat i j • hprev j) + bvec i • constWkp hΩ s' 1 := by
  unfold localLinearBias
  rfl

@[simp]
theorem localLinearBias_apply {d s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Bmat : Matrix (Fin n) (Fin n) ℝ) (bvec : Fin n → ℝ)
    (hprev : WkpProd Ω s' n) (i : Fin n) :
    localLinearBias hΩ Bmat bvec hprev i =
      (∑ j : Fin n, Bmat i j • hprev j) + bvec i • constWkp hΩ s' 1 := by
  unfold localLinearBias
  rfl

/-- Componentwise expansion `[localLinearBias hΩ Bmat bvec hprev]_i =
(∑ j, Bmat i j • hprev j) + constWkp hΩ s' (bvec i)`. -/
theorem localLinearBias_apply_constWkp {d s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Bmat : Matrix (Fin n) (Fin n) ℝ) (bvec : Fin n → ℝ)
    (hprev : WkpProd Ω s' n) (i : Fin n) :
    localLinearBias hΩ Bmat bvec hprev i =
      (∑ j : Fin n, Bmat i j • hprev j) + constWkp hΩ s' (bvec i) := by
  rw [localLinearBias_apply, smul_constWkp_one]

/-- Every channel component `[localLinearBias hΩ Bmat bvec hprev]_i` lies in the real linear span
of `{hprev_1, ..., hprev_n, 1_Ω}` inside `TauCeti.Wkp volume Ω 2 s'`. -/
theorem localLinearBias_mem_span {d s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Bmat : Matrix (Fin n) (Fin n) ℝ) (bvec : Fin n → ℝ)
    (hprev : WkpProd Ω s' n) (i : Fin n) :
    localLinearBias hΩ Bmat bvec hprev i ∈
      Submodule.span ℝ (Set.range hprev ∪ {constWkp hΩ s' 1}) := by
  rw [localLinearBias_apply]
  refine add_mem (sum_mem fun j _ ↦ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨j, rfl⟩))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))

/-- Continuous linear block operator on `WkpProd Ω s' n` induced by a scalar channel-mixing
matrix `Bmat : Matrix (Fin n) (Fin n) ℝ` (`[localLinearOp Bmat h]_i = ∑ j, Bmat i j • h j`). -/
noncomputable def localLinearOp {d s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (Bmat : Matrix (Fin n) (Fin n) ℝ) :
    WkpProd Ω s' n →L[ℝ] WkpProd Ω s' n :=
  blockLinearOp fun i j ↦
    Bmat i j • ContinuousLinearMap.id ℝ (TauCeti.Wkp volume Ω 2 s')

@[simp]
theorem localLinearOp_apply {d s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (Bmat : Matrix (Fin n) (Fin n) ℝ) (hprev : WkpProd Ω s' n) (i : Fin n) :
    localLinearOp Bmat hprev i = ∑ j : Fin n, Bmat i j • hprev j := by
  unfold localLinearOp
  simp [blockLinearOp_apply]

/-- Constant channel bias vector `(constWkp hΩ s' (bvec 0), ..., constWkp hΩ s' (bvec (n-1)))`
in `WkpProd Ω s' n`. -/
noncomputable def constBiasProd {d s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (bvec : Fin n → ℝ) : WkpProd Ω s' n :=
  WithLp.toLp 2 fun i : Fin n ↦ constWkp hΩ s' (bvec i)

@[simp]
theorem constBiasProd_apply {d s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (bvec : Fin n → ℝ) (i : Fin n) :
    constBiasProd hΩ bvec i = constWkp hΩ s' (bvec i) := by
  unfold constBiasProd
  rfl

/-- Vector decomposition `localLinearBias hΩ Bmat bvec hprev =
localLinearOp Bmat hprev + constBiasProd hΩ bvec`. -/
theorem localLinearBias_eq_localLinearOp_add {d s' n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Bmat : Matrix (Fin n) (Fin n) ℝ) (bvec : Fin n → ℝ)
    (hprev : WkpProd Ω s' n) :
    localLinearBias hΩ Bmat bvec hprev =
      localLinearOp Bmat hprev + constBiasProd hΩ bvec := by
  ext i
  rw [localLinearBias_apply_constWkp, PiLp.add_apply, localLinearOp_apply, constBiasProd_apply]

/-- A GNO/FNO hidden layer `σ(W h^{ℓ-1} + B h^{ℓ-1} + b)` is realized both as a
`DeepHiddenLayer` with state-parameterized bias `localLinearBias hΩ Bmat bvec hprev` and as a
fixed `DeepHiddenLayer` with combined linear operator `W + localLinearOp Bmat` and constant bias
`constBiasProd hΩ bvec`. -/
theorem gnoHiddenLayer_eval_eq {d s' n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (σ : ℝ → ℝ) (W : WkpProd Ω s' n →L[ℝ] WkpProd Ω s' n)
    (Bmat : Matrix (Fin n) (Fin n) ℝ) (bvec : Fin n → ℝ)
    (hprev : WkpProd Ω s' n) :
    let layerBias : DeepHiddenLayer Ω s' n := ⟨W, localLinearBias hΩ Bmat bvec hprev⟩
    let layerAbsorbed : DeepHiddenLayer Ω s' n :=
      ⟨W + localLinearOp Bmat, constBiasProd hΩ bvec⟩
    DeepNeuralOp.actProd σ (layerBias.linOp hprev + layerBias.bias) =
      DeepNeuralOp.actProd σ
        (W hprev + localLinearOp Bmat hprev + constBiasProd hΩ bvec) ∧
    DeepNeuralOp.actProd σ (layerAbsorbed.linOp hprev + layerAbsorbed.bias) =
      DeepNeuralOp.actProd σ (W hprev + localLinearBias hΩ Bmat bvec hprev) := by
  dsimp only
  rw [localLinearBias_eq_localLinearOp_add, add_apply]
  refine ⟨?_, ?_⟩ <;> congr 1 <;> abel

end LocalLinearBias

/-! ### 4. Intended-Domain Non-Vacuity Witness on `H¹` of the Planar Unit Disk -/

section NonVacuityWitness

/-- Open unit disk `B(0, 1) ⊆ ℝ²` as an `Opens (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def planarUnitBall : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The planar unit disk is nonempty (`0 ∈ B(0, 1)`). -/
theorem planarUnitBall_nonempty :
    (planarUnitBall : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

/-- The planar unit disk is bounded. -/
theorem planarUnitBall_isBounded :
    Bornology.IsBounded (planarUnitBall : Set (EuclideanSpace ℝ (Fin 2))) :=
  Metric.isBounded_ball

/-- Concrete nonlinear continuous operator `u ↦ ‖u‖_{H¹} · 1_Ω` on `H¹(B(0, 1))`. -/
noncomputable def planarNormConstOp
    (u : TauCeti.Wkp volume planarUnitBall 2 1) :
    TauCeti.Wkp volume planarUnitBall 2 1 :=
  ‖u‖ • constWkp planarUnitBall_isBounded 1 1

/-- Continuity of `planarNormConstOp` on `H¹(B(0, 1))`. -/
theorem continuous_planarNormConstOp : Continuous planarNormConstOp :=
  continuous_norm.smul continuous_const

/-- `planarNormConstOp` is genuinely nonlinear: `O*(-1_Ω) ≠ - O*(1_Ω)`. -/
theorem planarNormConstOp_nonlinear :
    planarNormConstOp (-constWkp planarUnitBall_isBounded 1 1) ≠
      -planarNormConstOp (constWkp planarUnitBall_isBounded 1 1) := by
  intro heq
  unfold planarNormConstOp at heq
  rw [norm_neg] at heq
  have hpos : 0 < ‖constWkp planarUnitBall_isBounded 1 1‖ :=
    constWkp_one_norm_pos planarUnitBall_nonempty planarUnitBall_isBounded 1
  let v := ‖constWkp planarUnitBall_isBounded 1 1‖ • constWkp planarUnitBall_isBounded 1 1
  have hv_eq : v = -v := heq
  have hsum : v + v = 0 := by
    nth_rw 1 [hv_eq]
    exact neg_add_cancel v
  have hsmul : (2 * ‖constWkp planarUnitBall_isBounded 1 1‖) •
      constWkp planarUnitBall_isBounded 1 1 = 0 := by
    rw [two_mul, add_smul]
    exact hsum
  rcases smul_eq_zero.mp hsmul with hscalar | hvec
  · linarith
  · exact constWkp_one_ne_zero planarUnitBall_nonempty planarUnitBall_isBounded 1 hvec

/-- Concrete intended-domain instantiation of `thm_snn_approx_gelu` and `thm_snn_approx_gelu_inf`
on `H¹(B(0, 1))` (`d = 2`, `s = s' = 1`) for the nonlinear operator `planarNormConstOp` on the
two-element compact set `{0, 1_Ω}` at tolerance `ε = 1 / 10`. -/
theorem exists_planar_h1_gelu_shallow_approx :
    let C : Set (TauCeti.Wkp volume planarUnitBall 2 1) :=
      {0, constWkp planarUnitBall_isBounded 1 1}
    (∃ (n : ℕ) (O : ShallowNeuralOp planarUnitBall 1 1 n),
      O.AdmissibleOn gelu Set.univ ∧ Continuous (O.eval gelu) ∧
      ∀ u ∈ C, ‖planarNormConstOp u - O.eval gelu u‖ ≤ (1 : ℝ) / 10) ∧
    (∃ n : ℕ,
      (⨅ O : ValidShallowNeuralOp planarUnitBall 1 1 n gelu,
        sSup ((fun u ↦ ‖planarNormConstOp u - O.1.eval gelu u‖) '' C)) ≤ (1 : ℝ) / 10) := by
  intro C
  have hCne : C.Nonempty := ⟨0, Set.mem_insert 0 _⟩
  have hC : IsCompact C :=
    (Set.finite_singleton (constWkp planarUnitBall_isBounded 1 1) |>.insert 0).isCompact
  exact ⟨thm_snn_approx_gelu planarUnitBall_nonempty planarUnitBall_isBounded 1 1
      hC continuous_planarNormConstOp.continuousOn (by norm_num),
    thm_snn_approx_gelu_inf planarUnitBall_nonempty planarUnitBall_isBounded 1 1
      hCne hC continuous_planarNormConstOp.continuousOn (by norm_num)⟩

end NonVacuityWitness

end Papers.arxiv_2310_19809
