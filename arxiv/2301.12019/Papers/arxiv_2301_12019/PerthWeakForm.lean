module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Aretz, Peng Chen, Denise Degen,
   Karen Veroy, "A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian
   Inverse Problems", arXiv:2301.12019, https://arxiv.org/abs/2301.12019. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Papers.arxiv_2301_12019.Observability
public import Papers.arxiv_2301_12019.PerthDomain
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev

import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Mixed-Dirichlet Sobolev State Space and Weak Elliptic PDE Formulation for the Perth Basin

This module formalizes the infinite-dimensional variational formulation of the Perth Basin
heat-conduction PDE (`\eqref{eq:Bayes:PerthBasinPDE}` in Section 5.1 of
*A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian Inverse Problems*,
`arXiv:2301.12019`):

1. **Mixed-Dirichlet Sobolev subspace `H¹(Ω, Γ_Dir)` and Poincaré inequality**:
   `PerthW12 := TauCeti.W1p volume perthPolyOpens 2`, polyhedral facet trace operators
   `perthSurfaceTrace` (on `Γ_Dir`) and `perthBasalTrace` (on `Γ_In`), the closed subspace
   `perthH1DirSubmodule := perthSurfaceTrace.ker`, and `exists_poincare_perthH1Dir` via
   Rellich--Kondrachov compactness and Peetre's compact-error estimate.
2. **Hilbert state space `PerthH1State` with gradient inner product**:
   `PerthH1State` equipped with the paper's Dirichlet-gradient inner product
   `⟪u, v⟫_X = ∫_Ω ∇u · ∇v dx` (`perthH1State_inner_eq_setIntegral`), completeness
   `CompleteSpace PerthH1State`, and continuous embeddings `perthH1StateToW1pL` and
   `perthBasalTraceStateL`.
3. **Coercive energy bilinear form and basal Neumann load**:
   `perthBilinForm θ u v = ∫_Ω κ_θ ∇u · ∇v dx`, proved symmetric, bounded by `1.360`, and
   coercive with uniform constant `0.360` (`perthBilinForm_isCoercive`) on `perthParamDomain`,
   together with the $L^2(\Gamma_{\mathrm{In}})$ basal heat-flux load `perthBasalLoad`.
4. **Continuous Lax--Milgram forward operator and smooth polynomial liftings**:
   `perthContinuousStateMap θ`, weak PDE satisfaction (`perthContinuousStateMap_weak_form`),
   uniform forward boundedness (`perthContinuous_isUniformlyBoundedForward`), smooth boundary-fitted
   polynomial lifting functions `perthFEFun` / `perthFEBasis` dual to `perthBasalModeFunctional`,
   and a strictly positive uniform sensitivity floor `perthContinuous_stateSensitivityMin_pos`.

## Main declarations

* `Papers.arxiv_2301_12019.PerthW12`, `Papers.arxiv_2301_12019.perthSurfaceTrace`,
  `Papers.arxiv_2301_12019.perthBasalTrace`, `Papers.arxiv_2301_12019.perthH1DirSubmodule`,
  `Papers.arxiv_2301_12019.exists_poincare_perthH1Dir`
* `Papers.arxiv_2301_12019.PerthH1State`,
  `Papers.arxiv_2301_12019.perthH1State_inner_eq_setIntegral`,
  `Papers.arxiv_2301_12019.perthH1StateToW1pL`,
  `Papers.arxiv_2301_12019.perthBasalTraceStateL`
* `Papers.arxiv_2301_12019.perthBilinForm`, `Papers.arxiv_2301_12019.perthBilinForm_symm`,
  `Papers.arxiv_2301_12019.norm_perthBilinForm_le`,
  `Papers.arxiv_2301_12019.perthBilinForm_isCoercive`,
  `Papers.arxiv_2301_12019.perthBasalModeFunctional`,
  `Papers.arxiv_2301_12019.perthBasalLoad`
* `Papers.arxiv_2301_12019.perthContinuousStateMap`,
  `Papers.arxiv_2301_12019.perthContinuousStateMap_weak_form`,
  `Papers.arxiv_2301_12019.perthFEFun`, `Papers.arxiv_2301_12019.perthFEBasis`,
  `Papers.arxiv_2301_12019.perthContinuous_isUniformlyBoundedForward`,
  `Papers.arxiv_2301_12019.perthContinuous_stateSensitivityMin_pos`

## Source correspondence

* Section 5.1, weak formulation of
  `\eqref{eq:Bayes:PerthBasinPDE}` on `X = H^1(Ω, Γ_Dir)` with inner product
  `⟨x, φ⟩_X := ∫_Ω ∇x · ∇φ dΩ`.

## Formalization Notes

None in the weak formulation formalized in this file.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2301_12019

/-! ### 1. Mixed-Dirichlet Sobolev Subspace and Poincaré Inequality -/

section MixedDirichletSobolev

/-- First-order $L^2$ Sobolev space $W^{1,2}(\Omega)$ on the Perth Basin polyhedral box. -/
abbrev PerthW12 : Type :=
  TauCeti.W1p MeasureTheory.volume perthPolyOpens 2

/-- Surface Dirichlet facet trace operator `W^{1,2}(Ω) →L[ℝ] L^2(Γ_Dir, μHE[n - 1])`. -/
def perthSurfaceTrace :
    PerthW12 →L[ℝ]
      MeasureTheory.Lp ℝ 2
        ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] :
            Measure (EuclideanSpace ℝ (Fin 3))).restrict
          (TauCeti.polyhedronFacet perthNu perthC (Sum.inl 0))) :=
  TauCeti.W1p.polyhedronFacetTrace (p := 2) (by norm_num)
    isBounded_openPolyhedron_perth (Sum.inl 0)

/-- Basal inflow facet trace operator `W^{1,2}(Ω) →L[ℝ] L^2(Γ_In, μHE[n - 1])`. -/
def perthBasalTrace :
    PerthW12 →L[ℝ]
      MeasureTheory.Lp ℝ 2
        ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] :
            Measure (EuclideanSpace ℝ (Fin 3))).restrict
          (TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0))) :=
  TauCeti.W1p.polyhedronFacetTrace (p := 2) (by norm_num)
    isBounded_openPolyhedron_perth (Sum.inr 0)

/-- Closed Sobolev subspace `H¹(Ω, Γ_Dir)` of `W^{1,2}(Ω)` functions with vanishing trace on
`Γ_Dir`. -/
def perthH1DirSubmodule : Submodule ℝ PerthW12 :=
  perthSurfaceTrace.ker

theorem mem_perthH1DirSubmodule_iff (u : PerthW12) :
    u ∈ perthH1DirSubmodule ↔ perthSurfaceTrace u = 0 :=
  Iff.rfl

theorem isClosed_perthH1DirSubmodule : IsClosed (perthH1DirSubmodule : Set PerthW12) :=
  perthSurfaceTrace.isClosed_ker

instance completeSpace_perthH1DirSubmodule : CompleteSpace perthH1DirSubmodule :=
  isClosed_perthH1DirSubmodule.completeSpace_coe

private theorem disjoint_ker_gradientL_perthH1Dir :
    Disjoint
      (TauCeti.W1p.gradientL (mu := MeasureTheory.volume) (Omega := perthPolyOpens) (p := 2)).ker
      perthH1DirSubmodule := by
  rw [Submodule.disjoint_def]
  intro u hu_grad hu_dir
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, TauCeti.W1p.gradientL_apply] at hu_grad
  obtain ⟨c, hc⟩ :=
    TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero isPreconnected_openPolyhedron_perth
      hu_grad
  set μS := (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] :
      Measure (EuclideanSpace ℝ (Fin 3))).restrict
    (TauCeti.polyhedronFacet perthNu perthC (Sum.inl 0))
  have htr : (perthSurfaceTrace u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[μS] fun _ ↦ c :=
    TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) (by norm_num)
      isBounded_openPolyhedron_perth (Sum.inl 0) continuousOn_const hc
  have hzero : (perthSurfaceTrace u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[μS] 0 := by
    rw [(mem_perthH1DirSubmodule_iff u).mp hu_dir]
    exact MeasureTheory.Lp.coeFn_zero ℝ 2 μS
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by simp
  have hne : (MeasureTheory.ae μS).NeBot :=
    MeasureTheory.ae_neBot.mpr (by
      rw [ne_eq, MeasureTheory.Measure.restrict_eq_zero]
      simp only [hdim]
      exact euclideanHausdorffMeasure_perthSurfaceFacet_pos.ne')
  have hc_ae : ∀ᵐ _x ∂μS, c = 0 := by
    filter_upwards [htr, hzero] with x hx1 hx2
    rw [← hx1, hx2, Pi.zero_apply]
  have hc0 : c = 0 := hc_ae.exists.choose_spec
  refine TauCeti.W1p.ext_value ?_
  rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, map_zero, TauCeti.W1p.valueL_apply]
  refine MeasureTheory.Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [hc] with x hx
  rw [hx, hc0]
  rfl

/-- **Mixed-Dirichlet Poincaré inequality on the Perth Basin**: there exists `C > 0` such that
`C * ‖u‖_{W^{1,2}}^2 ≤ ‖∇u‖_{L^2}^2` for every `u ∈ H¹(Ω, Γ_Dir)`. -/
theorem exists_poincare_perthH1Dir :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ perthH1DirSubmodule, C * ‖u‖ ^ 2 ≤ ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  have hK : IsCompactOperator
      (TauCeti.W1p.valueL (mu := MeasureTheory.volume) (Omega := perthPolyOpens) (p := 2)) :=
    TauCeti.W1p.isCompactOperator_valueL_openPolyhedron isBounded_openPolyhedron_perth
  have hbound : ∀ u : PerthW12,
      ‖u‖ ≤ 1 * ‖TauCeti.W1p.gradientL (mu := MeasureTheory.volume)
          (Omega := perthPolyOpens) (p := 2) u‖ +
        ‖TauCeti.W1p.valueL (mu := MeasureTheory.volume)
          (Omega := perthPolyOpens) (p := 2) u‖ := fun u ↦ by
    rw [one_mul, add_comm, TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]
    exact TauCeti.W1p.norm_le_norm_value_add_norm_gradient u
  obtain ⟨c, hc, hlin⟩ := ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate
    (TauCeti.W1p.gradientL (mu := MeasureTheory.volume) (Omega := perthPolyOpens) (p := 2))
    hK hbound isClosed_perthH1DirSubmodule disjoint_ker_gradientL_perthH1Dir
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun u hu ↦ ?_⟩
  have h1 : c * ‖u‖ ≤ ‖TauCeti.W1p.gradient u‖ := by
    simpa only [TauCeti.W1p.gradientL_apply] using hlin u hu
  have h2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg u)) h1 2
  rwa [mul_pow] at h2

end MixedDirichletSobolev

/-! ### 2. Hilbert State Space `PerthH1State` with Gradient Inner Product -/

section PerthHilbertState

/-- Mixed-Dirichlet Sobolev state space `X = H¹(Ω, Γ_Dir)` equipped with the gradient inner
product `⟪u, v⟫_X := ∫_Ω ∇u · ∇v dx`. -/
structure PerthH1State where
  /-- Underlying `H¹(Ω, Γ_Dir)` Sobolev element. -/
  toW1p : perthH1DirSubmodule

@[ext]
theorem PerthH1State.ext {u v : PerthH1State} (h : u.toW1p = v.toW1p) : u = v := by
  cases u; cases v; congr

instance : Zero PerthH1State := ⟨⟨0⟩⟩
instance : Add PerthH1State := ⟨fun u v ↦ ⟨u.toW1p + v.toW1p⟩⟩
instance : Neg PerthH1State := ⟨fun u ↦ ⟨-u.toW1p⟩⟩
instance : Sub PerthH1State := ⟨fun u v ↦ ⟨u.toW1p - v.toW1p⟩⟩
instance : SMul ℕ PerthH1State := ⟨fun n u ↦ ⟨n • u.toW1p⟩⟩
instance : SMul ℤ PerthH1State := ⟨fun z u ↦ ⟨z • u.toW1p⟩⟩
instance : SMul ℝ PerthH1State := ⟨fun r u ↦ ⟨r • u.toW1p⟩⟩

@[simp] theorem PerthH1State.zero_toW1p : (0 : PerthH1State).toW1p = 0 := rfl
@[simp] theorem PerthH1State.add_toW1p (u v : PerthH1State) :
    (u + v).toW1p = u.toW1p + v.toW1p := rfl
@[simp] theorem PerthH1State.neg_toW1p (u : PerthH1State) : (-u).toW1p = -u.toW1p := rfl
@[simp] theorem PerthH1State.sub_toW1p (u v : PerthH1State) :
    (u - v).toW1p = u.toW1p - v.toW1p := rfl
@[simp] theorem PerthH1State.smul_toW1p (r : ℝ) (u : PerthH1State) :
    (r • u).toW1p = r • u.toW1p := rfl

instance : AddCommGroup PerthH1State where
  add_assoc _ _ _ := PerthH1State.ext (add_assoc _ _ _)
  zero_add _ := PerthH1State.ext (zero_add _)
  add_zero _ := PerthH1State.ext (add_zero _)
  nsmul n a := n • a
  nsmul_zero _ := PerthH1State.ext (zero_nsmul _)
  nsmul_succ _ _ := PerthH1State.ext (succ_nsmul _ _)
  neg_add_cancel _ := PerthH1State.ext (neg_add_cancel _)
  add_comm _ _ := PerthH1State.ext (add_comm _ _)
  zsmul z a := z • a
  zsmul_zero' _ := PerthH1State.ext (zero_zsmul _)
  zsmul_succ' n a := PerthH1State.ext (Subtype.ext (by
    change ((n.succ : ℤ) • a.toW1p.1 : PerthW12) = (n : ℤ) • a.toW1p.1 + a.toW1p.1
    push_cast
    rw [add_smul, one_smul]))
  zsmul_neg' n a := PerthH1State.ext (Subtype.ext (by
    change (Int.negSucc n • a.toW1p.1 : PerthW12) = -(((n + 1 : ℕ) : ℤ) • a.toW1p.1)
    rw [negSucc_zsmul, natCast_zsmul]))
  sub_eq_add_neg _ _ := PerthH1State.ext (sub_eq_add_neg _ _)

instance : Module ℝ PerthH1State where
  one_smul _ := PerthH1State.ext (one_smul _ _)
  mul_smul _ _ _ := PerthH1State.ext (mul_smul _ _ _)
  smul_zero _ := PerthH1State.ext (smul_zero _)
  smul_add _ _ _ := PerthH1State.ext (smul_add _ _ _)
  add_smul _ _ _ := PerthH1State.ext (add_smul _ _ _)
  zero_smul _ := PerthH1State.ext (zero_smul _ _)

/-- Gradient inner product core on `PerthH1State`. -/
@[expose, instance_reducible]
def perthH1StateCore : InnerProductSpace.Core ℝ PerthH1State where
  inner u v := ⟪TauCeti.W1p.gradient u.toW1p.1, TauCeti.W1p.gradient v.toW1p.1⟫_ℝ
  conj_inner_symm u v := by simp [real_inner_comm]
  re_inner_nonneg _ := by simp
  add_left u v w := by
    change ⟪TauCeti.W1p.gradient (u.toW1p.1 + v.toW1p.1), TauCeti.W1p.gradient w.toW1p.1⟫_ℝ = _
    rw [TauCeti.W1p.gradient_add, inner_add_left]
  smul_left u v r := by
    change ⟪TauCeti.W1p.gradient (r • u.toW1p.1), TauCeti.W1p.gradient v.toW1p.1⟫_ℝ = _
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply, inner_smul_left]
  definite u hu := by
    have hg : TauCeti.W1p.gradient u.toW1p.1 = 0 := inner_self_eq_zero.mp hu
    obtain ⟨C, hC, hpoinc⟩ := exists_poincare_perthH1Dir
    have hle : C * ‖u.toW1p.1‖ ^ 2 ≤ 0 := by simpa [hg] using hpoinc u.toW1p.1 u.toW1p.2
    have hsq0 : ‖u.toW1p.1‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hC
    have hnorm0 : ‖u.toW1p.1‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact PerthH1State.ext (Subtype.ext (norm_eq_zero.mp hnorm0))

instance : NormedAddCommGroup PerthH1State :=
  perthH1StateCore.toNormedAddCommGroup

instance : InnerProductSpace ℝ PerthH1State :=
  InnerProductSpace.ofCore perthH1StateCore.toCore

theorem perthH1State_inner_def (u v : PerthH1State) :
    ⟪u, v⟫_ℝ = ⟪TauCeti.W1p.gradient u.toW1p.1, TauCeti.W1p.gradient v.toW1p.1⟫_ℝ := by
  change perthH1StateCore.toCore.inner u v = _
  rfl

/-- Integral representation `⟪u, v⟫_X = ∫_Ω ∇u(x) · ∇v(x) dx` of the state inner product. -/
theorem perthH1State_inner_eq_setIntegral (u v : PerthH1State) :
    ⟪u, v⟫_ℝ =
      ∫ x in TauCeti.openPolyhedron perthNu perthC,
        ⟪TauCeti.W1p.gradient u.toW1p.1 x, TauCeti.W1p.gradient v.toW1p.1 x⟫_ℝ := by
  rw [perthH1State_inner_def, MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)

theorem perthH1State_norm_sq (u : PerthH1State) :
    ‖u‖ ^ 2 = ‖TauCeti.W1p.gradient u.toW1p.1‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, perthH1State_inner_def, real_inner_self_eq_norm_sq]

theorem perthH1State_norm_eq (u : PerthH1State) :
    ‖u‖ = ‖TauCeti.W1p.gradient u.toW1p.1‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (perthH1State_norm_sq u)

theorem exists_poincare_perthH1State :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PerthH1State, C * ‖u.toW1p.1‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  obtain ⟨C, hC, hpoinc⟩ := exists_poincare_perthH1Dir
  refine ⟨C, hC, fun u ↦ ?_⟩
  rw [perthH1State_norm_sq]
  exact hpoinc u.toW1p.1 u.toW1p.2

/-- Completeness of `PerthH1State` under the gradient norm, transferred from `perthH1DirSubmodule`
via the mixed-Dirichlet Poincaré inequality. -/
instance : CompleteSpace PerthH1State := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨C, hC, hpoinc⟩ := exists_poincare_perthH1State
  have hcauchy_sub : CauchySeq (fun n ↦ (u n).toW1p) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (Real.sqrt C * ε) (mul_pos (Real.sqrt_pos.mpr hC) hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist := hN m hm n hn
    rw [dist_eq_norm] at hdist ⊢
    have hsq : C * ‖(u m).toW1p - (u n).toW1p‖ ^ 2 ≤ ‖u m - u n‖ ^ 2 := by
      simpa using hpoinc (u m - u n)
    have hlin : Real.sqrt C * ‖(u m).toW1p - (u n).toW1p‖ ≤ ‖u m - u n‖ := by
      have hsq' : (Real.sqrt C * ‖(u m).toW1p - (u n).toW1p‖) ^ 2 ≤ ‖u m - u n‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC.le]; exact hsq
      exact le_of_sq_le_sq hsq' (norm_nonneg _)
    have hmul : Real.sqrt C * ‖(u m).toW1p - (u n).toW1p‖ < Real.sqrt C * ε :=
      lt_of_le_of_lt hlin hdist
    exact lt_of_mul_lt_mul_left hmul (Real.sqrt_nonneg C)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy_sub
  refine ⟨⟨w⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hw ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hw
  rw [perthH1State_norm_eq]
  exact TauCeti.W1p.norm_gradient_le ((u n).toW1p.1 - w.1)

private def perthH1StateToW1pLinear : PerthH1State →ₗ[ℝ] PerthW12 where
  toFun u := u.toW1p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Continuous linear inclusion `PerthH1State →L[ℝ] W^{1,2}(Ω)` bounded via Poincaré. -/
def perthH1StateToW1pL : PerthH1State →L[ℝ] PerthW12 :=
  let h := exists_poincare_perthH1State
  LinearMap.mkContinuous perthH1StateToW1pLinear (1 / Real.sqrt h.choose) fun u ↦ by
    have hC : 0 < h.choose := h.choose_spec.1
    have hpoinc := h.choose_spec.2 u
    have hsq : (Real.sqrt h.choose * ‖u.toW1p.1‖) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC.le]; exact hpoinc
    have hlin : Real.sqrt h.choose * ‖u.toW1p.1‖ ≤ ‖u‖ := le_of_sq_le_sq hsq (norm_nonneg _)
    change ‖u.toW1p.1‖ ≤ (1 / Real.sqrt h.choose) * ‖u‖
    rw [one_div, inv_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.mpr hC)]
    exact hlin

theorem perthH1StateToW1pL_apply (u : PerthH1State) :
    perthH1StateToW1pL u = u.toW1p.1 := by
  rw [perthH1StateToW1pL, LinearMap.mkContinuous_apply]; rfl

/-- Continuous linear basal trace operator `PerthH1State →L[ℝ] L^2(Γ_In, μHE[n - 1])`. -/
def perthBasalTraceStateL :
    PerthH1State →L[ℝ]
      MeasureTheory.Lp ℝ 2
        ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] :
            Measure (EuclideanSpace ℝ (Fin 3))).restrict
          (TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0))) :=
  perthBasalTrace.comp perthH1StateToW1pL

theorem perthBasalTraceStateL_apply (u : PerthH1State) :
    perthBasalTraceStateL u = perthBasalTrace u.toW1p.1 := by
  rw [perthBasalTraceStateL, ContinuousLinearMap.comp_apply, perthH1StateToW1pL_apply]

end PerthHilbertState

/-! ### 3. Coercive Energy Bilinear Form and Basal Neumann Load -/

section EnergyFormAndLoad

/-- Isotropic thermal conductivity matrix `κ_θ(x) I₃`. -/
def perthConductivityMat (θ : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  perthConductivity θ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)

private lemma aestronglyMeasurable_perthConductivityMat (θ : Fin 3 → ℝ) :
    MeasureTheory.AEStronglyMeasurable (perthConductivityMat θ)
      (MeasureTheory.volume.restrict perthPolyOpens) :=
  ((measurable_perthConductivity θ).aestronglyMeasurable).smul aestronglyMeasurable_const

private lemma memLp_perthConductivityMat (θ : Fin 3 → ℝ) :
    MeasureTheory.MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (perthConductivityMat θ x) 0 0) ⊤
      (MeasureTheory.volume.restrict perthPolyOpens) := by
  refine TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0)
    (by positivity) (aestronglyMeasurable_perthConductivityMat θ)
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x _ η ξ ↦ TauCeti.PDE.abs_dotProduct_smul_one_mulVec_le_of_abs_le
      (abs_perthConductivity_le θ x) η ξ)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Continuous symmetric energy bilinear form `a_θ(u, v) = ∫_Ω κ_θ ∇u · ∇v dx` on
`PerthH1State`. -/
def perthBilinForm (θ : Fin 3 → ℝ) :
    PerthH1State →L[ℝ] PerthH1State →L[ℝ] ℝ :=
  (TauCeti.PDE.energyFormH1L (memLp_perthConductivityMat θ)).bilinearComp
    perthH1StateToW1pL perthH1StateToW1pL

theorem perthBilinForm_apply (θ : Fin 3 → ℝ) (u v : PerthH1State) :
    perthBilinForm θ u v =
      TauCeti.PDE.energyFormH1 (perthConductivityMat θ) 0 0 u.toW1p.1 v.toW1p.1 := by
  rw [perthBilinForm, ContinuousLinearMap.bilinearComp_apply, TauCeti.PDE.energyFormH1L_apply,
    perthH1StateToW1pL_apply, perthH1StateToW1pL_apply]
  rfl

theorem perthBilinForm_eq_setIntegral (θ : Fin 3 → ℝ) (u v : PerthH1State) :
    perthBilinForm θ u v =
      ∫ x in (perthPolyOpens : Set (EuclideanSpace ℝ (Fin 3))),
        perthConductivity θ x *
          ⟪TauCeti.W1p.gradient u.toW1p.1 x, TauCeti.W1p.gradient v.toW1p.1 x⟫_ℝ := by
  rw [perthBilinForm_apply, TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  refine MeasureTheory.setIntegral_congr_fun perthPolyOpens.isOpen.measurableSet fun x _ ↦ ?_
  simp only [perthConductivityMat, TauCeti.PDE.matrixBilinearForm_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem perthBilinForm_symm (θ : Fin 3 → ℝ) (u v : PerthH1State) :
    perthBilinForm θ u v = perthBilinForm θ v u := by
  rw [perthBilinForm_apply, perthBilinForm_apply]
  refine TauCeti.PDE.energyFormH1_comm_of_isSymm_ae (Filter.Eventually.of_forall fun x ↦ ?_) _ _
  simp [perthConductivityMat, Matrix.IsSymm]

theorem norm_perthBilinForm_le {θ : Fin 3 → ℝ} (hθ : θ ∈ perthParamDomain)
    (u v : PerthH1State) :
    ‖perthBilinForm θ u v‖ ≤ 1.360 * ‖u‖ * ‖v‖ := by
  rw [Real.norm_eq_abs, perthBilinForm_eq_setIntegral]
  set μ := MeasureTheory.volume.restrict (perthPolyOpens : Set (EuclideanSpace ℝ (Fin 3)))
  have hu_lp : MeasureTheory.MemLp (TauCeti.W1p.gradient u.toW1p.1) (ENNReal.ofReal 2) μ := by
    simpa [μ] using MeasureTheory.Lp.memLp (TauCeti.W1p.gradient u.toW1p.1)
  have hv_lp : MeasureTheory.MemLp (TauCeti.W1p.gradient v.toW1p.1) (ENNReal.ofReal 2) μ := by
    simpa [μ] using MeasureTheory.Lp.memLp (TauCeti.W1p.gradient v.toW1p.1)
  have hint_norm : MeasureTheory.Integrable
      (fun x ↦ ‖TauCeti.W1p.gradient u.toW1p.1 x‖ * ‖TauCeti.W1p.gradient v.toW1p.1 x‖) μ :=
    (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient u.toW1p.1)).norm.integrable_mul
      (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient v.toW1p.1)).norm
  have hholder :
      ∫ x, ‖TauCeti.W1p.gradient u.toW1p.1 x‖ * ‖TauCeti.W1p.gradient v.toW1p.1 x‖ ∂μ ≤
        ‖u‖ * ‖v‖ := by
    have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
      Real.HolderConjugate.two_two hu_lp hv_lp
    have h1 : √(∫ x, ‖TauCeti.W1p.gradient u.toW1p.1 x‖ ^ 2 ∂μ) = ‖u‖ := by
      rw [TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
        Real.sqrt_sq (norm_nonneg _), ← perthH1State_norm_eq]
    have h2 : √(∫ x, ‖TauCeti.W1p.gradient v.toW1p.1 x‖ ^ 2 ∂μ) = ‖v‖ := by
      rw [TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
        Real.sqrt_sq (norm_nonneg _), ← perthH1State_norm_eq]
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, h1, h2] using hcs
  calc |∫ x, perthConductivity θ x *
          ⟪TauCeti.W1p.gradient u.toW1p.1 x, TauCeti.W1p.gradient v.toW1p.1 x⟫_ℝ ∂μ|
      ≤ ∫ x, |perthConductivity θ x *
          ⟪TauCeti.W1p.gradient u.toW1p.1 x, TauCeti.W1p.gradient v.toW1p.1 x⟫_ℝ| ∂μ :=
          MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ x, 1.360 *
          (‖TauCeti.W1p.gradient u.toW1p.1 x‖ * ‖TauCeti.W1p.gradient v.toW1p.1 x‖) ∂μ := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hint_norm.const_mul 1.360) (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [abs_mul, abs_of_pos (perthConductivity_pos hθ x)]
          exact mul_le_mul (perthConductivity_bounds hθ x).2
            (abs_real_inner_le_norm _ _) (abs_nonneg _) (by norm_num)
    _ = 1.360 * ∫ x,
          ‖TauCeti.W1p.gradient u.toW1p.1 x‖ * ‖TauCeti.W1p.gradient v.toW1p.1 x‖ ∂μ :=
          MeasureTheory.integral_const_mul _ _
    _ ≤ 1.360 * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left hholder (by norm_num)
    _ = 1.360 * ‖u‖ * ‖v‖ := by ring

/-- **Uniform coercivity bound** `0.360 * ‖u‖ * ‖u‖ ≤ a_θ(u, u)` for every `θ ∈ P` and
`u ∈ PerthH1State`. -/
theorem perthBilinForm_coercive_bound {θ : Fin 3 → ℝ} (hθ : θ ∈ perthParamDomain)
    (u : PerthH1State) :
    0.360 * ‖u‖ * ‖u‖ ≤ perthBilinForm θ u u := by
  have hell : TauCeti.PDE.UniformlyEllipticOn
      (perthPolyOpens : Set (EuclideanSpace ℝ (Fin 3)))
      (perthConductivityMat θ) 0.360 1.360 :=
    TauCeti.PDE.uniformlyEllipticOn_smul_one _ (perthConductivity θ)
      (by norm_num) (by norm_num) fun x _ ↦ perthConductivity_bounds hθ x
  have hgrad := hell.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift
    (aestronglyMeasurable_perthConductivityMat θ) aestronglyMeasurable_const
    (fun _ _ ↦ rfl) (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) u.toW1p.1
  rw [perthBilinForm_apply, mul_assoc, ← sq, perthH1State_norm_sq]
  exact hgrad

/-- **Uniform coercivity of `perthBilinForm θ`** with coercivity constant `0.360 > 0` for every
`θ ∈ P`. -/
theorem perthBilinForm_isCoercive {θ : Fin 3 → ℝ} (hθ : θ ∈ perthParamDomain) :
    IsCoercive (perthBilinForm θ) :=
  ⟨0.360, by norm_num, perthBilinForm_coercive_bound hθ⟩

private def perthBasalModeFun (j : Fin 5) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  perthFluxBasis j (x 1, x 2)

private lemma continuous_perthBasalModeFun (j : Fin 5) : Continuous (perthBasalModeFun j) :=
  (continuous_perthFluxBasis j).comp
    ((PiLp.continuous_apply 2 _ 1).prodMk (PiLp.continuous_apply 2 _ 2))

private lemma memLp_perthBasalModeFun (j : Fin 5) :
    MeasureTheory.MemLp (perthBasalModeFun j) 2
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] :
          Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0))) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by simp
  have hfin : MeasureTheory.IsFiniteMeasure
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] :
          Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0))) :=
    ⟨by
      rw [MeasureTheory.Measure.restrict_apply_univ, hdim,
        euclideanHausdorffMeasure_perthBasalFacet]
      exact ENNReal.ofReal_lt_top⟩
  have hcpt : IsCompact (TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0)) :=
    isBounded_openPolyhedron_perth.isCompact_closure.of_isClosed_subset
      (TauCeti.isClosed_polyhedronFacet perthNu perthC (Sum.inr 0))
      (fun _ hx ↦ frontier_subset_closure hx.1)
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (continuous_perthBasalModeFun j).continuousOn
  exact MeasureTheory.MemLp.of_bound (continuous_perthBasalModeFun j).aestronglyMeasurable C
    (MeasureTheory.ae_restrict_of_forall_mem
      (TauCeti.measurableSet_polyhedronFacet perthNu perthC (Sum.inr 0)) hC)

private def perthBasalModeLp (j : Fin 5) :
    MeasureTheory.Lp ℝ 2
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] :
          Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0))) :=
  (memLp_perthBasalModeFun j).toLp (perthBasalModeFun j)

/-- Continuous linear basal boundary functional `v ↦ ∫_{Γ_In} p_j · (T_{Γ_In} v) dμHE[2]` on
`PerthH1State`. -/
def perthBasalModeFunctional (j : Fin 5) : StrongDual ℝ PerthH1State :=
  (_root_.innerSL ℝ (perthBasalModeLp j)).comp perthBasalTraceStateL

theorem perthBasalModeFunctional_apply (j : Fin 5) (v : PerthH1State) :
    perthBasalModeFunctional j v =
      ∫ x in TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0),
        perthFluxBasis j (x 1, x 2) * perthBasalTraceStateL v x ∂μHE[2] := by
  rw [perthBasalModeFunctional, ContinuousLinearMap.comp_apply,
    _root_.innerSL_apply_apply, MeasureTheory.L2.inner_def]
  have hint :
      ∫ x in TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0),
          ⟪perthBasalModeLp j x, perthBasalTraceStateL v x⟫_ℝ ∂
            (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] :
              Measure (EuclideanSpace ℝ (Fin 3))) =
        ∫ x in TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0),
          perthFluxBasis j (x 1, x 2) * perthBasalTraceStateL v x ∂
            (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] :
              Measure (EuclideanSpace ℝ (Fin 3))) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [(memLp_perthBasalModeFun j).coeFn_toLp] with x hx
    change ⟪(memLp_perthBasalModeFun j).toLp (perthBasalModeFun j) x,
      perthBasalTraceStateL v x⟫_ℝ = _
    rw [hx]
    dsimp [perthBasalModeFun]
    simp [mul_comm]
  refine hint.trans (congrArg (fun d ↦
    ∫ x in TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0),
      perthFluxBasis j (x 1, x 2) * perthBasalTraceStateL v x ∂μHE[d]) (by simp))

private def perthBasalLoadLinear :
    (Fin 5 → ℝ) →ₗ[ℝ] StrongDual ℝ PerthH1State where
  toFun u := ∑ j : Fin 5, u j • perthBasalModeFunctional j
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [mul_smul, Finset.smul_sum]

/-- Continuous linear basal Neumann load operator mapping flux coefficients `u ∈ ℝ^5` to the
boundary load functional `v ↦ ∑ j, u_j ∫_{Γ_In} p_j (T_{Γ_In} v) dμHE[2]`. -/
def perthBasalLoad : (Fin 5 → ℝ) →L[ℝ] StrongDual ℝ PerthH1State :=
  LinearMap.mkContinuous perthBasalLoadLinear
    (∑ j : Fin 5, ‖perthBasalModeFunctional j‖) fun u ↦ by
      dsimp [perthBasalLoadLinear]
      calc ‖∑ j : Fin 5, u j • perthBasalModeFunctional j‖
          ≤ ∑ j : Fin 5, ‖u j • perthBasalModeFunctional j‖ := norm_sum_le _ _
        _ = ∑ j : Fin 5, ‖u j‖ * ‖perthBasalModeFunctional j‖ := by
              simp_rw [norm_smul]
        _ ≤ ∑ j : Fin 5, ‖u‖ * ‖perthBasalModeFunctional j‖ :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right (norm_le_pi_norm u j) (norm_nonneg _)
        _ = ‖u‖ * ∑ j : Fin 5, ‖perthBasalModeFunctional j‖ := (Finset.mul_sum _ _ _).symm
        _ = (∑ j : Fin 5, ‖perthBasalModeFunctional j‖) * ‖u‖ := mul_comm _ _

theorem perthBasalLoad_apply (u : Fin 5 → ℝ) (v : PerthH1State) :
    perthBasalLoad u v = ∑ j : Fin 5, u j * perthBasalModeFunctional j v := by
  rw [perthBasalLoad, LinearMap.mkContinuous_apply]
  dsimp [perthBasalLoadLinear]
  simp [sum_apply, smul_eq_mul]

end EnergyFormAndLoad

/-! ### 4. Continuous Lax--Milgram PDE Forward Operator and Smooth Polynomial Liftings -/

section ContinuousForwardOperator

/-- Continuous Lax--Milgram forward PDE operator `θ ↦ (u ↦ x_θ(u))` mapping basal heat-flux
coefficients `u ∈ ℝ^5` to the weak solution `x_θ(u) ∈ PerthH1State`. -/
def perthContinuousStateMap (θ : Fin 3 → ℝ) :
    (Fin 5 → ℝ) →L[ℝ] PerthH1State :=
  if hθ : (0.453 ≤ θ 0 ∧ θ 0 ≤ 1.360) ∧ (0.448 ≤ θ 1 ∧ θ 1 ≤ 1.343) ∧
      (0.360 ≤ θ 2 ∧ θ 2 ≤ 1.081) then
    ((perthBilinForm_isCoercive ((mem_perthParamDomain_iff θ).mpr hθ)).solutionOfFunctional).comp
      perthBasalLoad
  else
    0

theorem perthContinuousStateMap_eq_of_mem {θ : Fin 3 → ℝ} (hθ : θ ∈ perthParamDomain) :
    perthContinuousStateMap θ =
      ((perthBilinForm_isCoercive hθ).solutionOfFunctional).comp perthBasalLoad := by
  simp only [perthContinuousStateMap, (mem_perthParamDomain_iff θ).mp hθ, and_self, ↓reduceDIte]

/-- Weak variational PDE identity `a_θ(x_θ(u), v) = ⟨f_In(u), v⟩` for all `v ∈ H¹(Ω, Γ_Dir)`. -/
theorem perthContinuousStateMap_weak_form {θ : Fin 3 → ℝ} (hθ : θ ∈ perthParamDomain)
    (u : Fin 5 → ℝ) (v : PerthH1State) :
    perthBilinForm θ (perthContinuousStateMap θ u) v = perthBasalLoad u v := by
  rw [perthContinuousStateMap_eq_of_mem hθ, ContinuousLinearMap.comp_apply]
  exact (perthBilinForm_isCoercive hθ).apply_solutionOfFunctional_eq (perthBasalLoad u) v

theorem norm_perthContinuousStateMap_le {θ : Fin 3 → ℝ} (hθ : θ ∈ perthParamDomain)
    (u : Fin 5 → ℝ) :
    ‖perthContinuousStateMap θ u‖ ≤ (1 / 0.360) * ‖perthBasalLoad u‖ := by
  rcases eq_or_ne (perthContinuousStateMap θ u) 0 with hx | hx
  · rw [hx, norm_zero]; exact mul_nonneg (by norm_num) (norm_nonneg _)
  · have hxpos : 0 < ‖perthContinuousStateMap θ u‖ := norm_pos_iff.mpr hx
    have hcoer := perthBilinForm_coercive_bound hθ (perthContinuousStateMap θ u)
    rw [perthContinuousStateMap_weak_form hθ u (perthContinuousStateMap θ u)] at hcoer
    have hdual : perthBasalLoad u (perthContinuousStateMap θ u) ≤
        ‖perthBasalLoad u‖ * ‖perthContinuousStateMap θ u‖ :=
      (Real.le_norm_self _).trans ((perthBasalLoad u).le_opNorm _)
    have hmul : 0.360 * ‖perthContinuousStateMap θ u‖ ≤ ‖perthBasalLoad u‖ := by nlinarith
    linarith

theorem le_norm_perthContinuousStateMap {θ : Fin 3 → ℝ} (hθ : θ ∈ perthParamDomain)
    (u : Fin 5 → ℝ) :
    (1 / 1.360) * ‖perthBasalLoad u‖ ≤ ‖perthContinuousStateMap θ u‖ := by
  rcases eq_or_ne (perthBasalLoad u) 0 with hf | hf
  · rw [hf, norm_zero, mul_zero]; exact norm_nonneg _
  · have hfpos : 0 < ‖perthBasalLoad u‖ := norm_pos_iff.mpr hf
    let v : PerthH1State := (InnerProductSpace.toDual ℝ PerthH1State).symm (perthBasalLoad u)
    have hv_norm : ‖v‖ = ‖perthBasalLoad u‖ :=
      (InnerProductSpace.toDual ℝ PerthH1State).symm.norm_map _
    have hv_eval : perthBasalLoad u v = ‖perthBasalLoad u‖ ^ 2 := by
      have h1 : ⟪v, v⟫_ℝ = perthBasalLoad u v :=
        InnerProductSpace.toDual_symm_apply (E := PerthH1State)
      rw [← h1, real_inner_self_eq_norm_sq, hv_norm]
    have hweak := perthContinuousStateMap_weak_form hθ u v
    have hbdd : perthBilinForm θ (perthContinuousStateMap θ u) v ≤
        1.360 * ‖perthContinuousStateMap θ u‖ * ‖perthBasalLoad u‖ := by
      calc perthBilinForm θ (perthContinuousStateMap θ u) v
          ≤ ‖perthBilinForm θ (perthContinuousStateMap θ u) v‖ := Real.le_norm_self _
        _ ≤ 1.360 * ‖perthContinuousStateMap θ u‖ * ‖v‖ :=
              norm_perthBilinForm_le hθ _ _
        _ = 1.360 * ‖perthContinuousStateMap θ u‖ * ‖perthBasalLoad u‖ := by rw [hv_norm]
    have hmul : ‖perthBasalLoad u‖ ≤ 1.360 * ‖perthContinuousStateMap θ u‖ := by nlinarith
    linarith

/-- Smooth boundary-fitted polynomial lifting functions
`φ_j(x₀, x₁, x₂) = ((0.2714 - x₀) / 0.2714) * p_j(x₁, x₂)` vanishing identically on `Γ_Dir` and
agreeing with `p_j` on `Γ_In`. -/
@[expose]
def perthFEFun (j : Fin 5) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((0.2714 - x 0) / 0.2714) * perthFluxBasis j (x 1, x 2)

theorem perthFEFun_def (j : Fin 5) (x : EuclideanSpace ℝ (Fin 3)) :
    perthFEFun j x = ((0.2714 - x 0) / 0.2714) * perthFluxBasis j (x 1, x 2) := rfl

theorem contDiff_perthFEFun (j : Fin 5) : ContDiff ℝ 1 (perthFEFun j) := by
  have h0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hlin : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ (0.2714 - x 0) / 0.2714) :=
    (contDiff_const.sub h0).div_const 0.2714
  have hflux : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ perthFluxBasis j (x 1, x 2)) := by
    fin_cases j
    · exact contDiff_const
    · change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (2 * Real.sqrt 30 / 3) * (x 2 - 1 / 2))
      exact contDiff_const.mul (h2.sub contDiff_const)
    · change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (2 * Real.sqrt 30 / 3) * ((10 / 9) * x 1 - 1 / 2))
      exact contDiff_const.mul ((contDiff_const.mul h1).sub contDiff_const)
    · change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (10 * Real.sqrt 2) * (x 2 ^ 2 - x 2 + 1 / 6))
      exact contDiff_const.mul (((h2.pow 2).sub h2).add contDiff_const)
    · change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (10 * Real.sqrt 2) * (((10 / 9) * x 1) ^ 2 - (10 / 9) * x 1 + 1 / 6))
      exact contDiff_const.mul
        ((((contDiff_const.mul h1).pow 2).sub (contDiff_const.mul h1)).add contDiff_const)
  exact hlin.mul hflux

private lemma exists_perthFEW12 (j : Fin 5) :
    ∃ v : PerthW12,
      TauCeti.W1p.value v =ᵐ[MeasureTheory.volume.restrict
        (TauCeti.openPolyhedron perthNu perthC)] perthFEFun j := by
  obtain ⟨v, hv, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := MeasureTheory.volume) (Omega := perthPolyOpens) (p := 2)
    isOpen_univ (contDiff_perthFEFun j).contDiffOn
    isBounded_openPolyhedron_perth.isCompact_closure subset_closure (Set.subset_univ _)
  exact ⟨v, hv⟩

/-- Five boundary-fitted polynomial lifting functions in `PerthH1State` whose basal traces on
`Γ_In` recover the five $L^2(\Gamma_{\mathrm{In}})$-orthonormal heat-flux modes `perthFluxBasis`.
-/
def perthFEBasis (j : Fin 5) : PerthH1State where
  toW1p :=
    ⟨(exists_perthFEW12 j).choose, by
      rw [mem_perthH1DirSubmodule_iff]
      refine MeasureTheory.Lp.eq_zero_iff_ae_eq_zero.mpr ?_
      have htr := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) (by norm_num)
        isBounded_openPolyhedron_perth (Sum.inl 0)
        (contDiff_perthFEFun j).continuous.continuousOn (exists_perthFEW12 j).choose_spec
      filter_upwards [htr, MeasureTheory.ae_restrict_mem
        (TauCeti.measurableSet_polyhedronFacet perthNu perthC (Sum.inl 0))] with x hx hmem
      rw [perthSurfaceFacet_eq] at hmem
      have hx0 : x 0 = 0.2714 := hmem.1
      simp only [Pi.zero_apply]
      exact hx.trans (by simp [perthFEFun, hx0])⟩

theorem perthBasalTrace_perthFEBasis_ae (j : Fin 5) :
    (perthBasalTraceStateL (perthFEBasis j) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] :
          Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0))]
      fun x ↦ perthFluxBasis j (x 1, x 2) := by
  have htr := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) (by norm_num)
    isBounded_openPolyhedron_perth (Sum.inr 0)
    (contDiff_perthFEFun j).continuous.continuousOn (exists_perthFEW12 j).choose_spec
  filter_upwards [htr, MeasureTheory.ae_restrict_mem
    (TauCeti.measurableSet_polyhedronFacet perthNu perthC (Sum.inr 0))] with x hx hmem
  rw [perthBasalFacet_eq] at hmem
  have hx0 : x 0 = 0 := hmem.1
  rw [perthBasalTraceStateL_apply]
  change TauCeti.W1p.polyhedronFacetTrace (p := 2) (by norm_num) isBounded_openPolyhedron_perth
    (Sum.inr 0) (exists_perthFEW12 j).choose x = _
  rw [hx]
  norm_num [perthFEFun, hx0]

/-- Dual biorthogonality `perthBasalModeFunctional j (perthFEBasis i) = δ_{j,i}`. -/
theorem perthBasalModeFunctional_perthFEBasis (j i : Fin 5) :
    perthBasalModeFunctional j (perthFEBasis i) = if j = i then 1 else 0 := by
  rw [perthBasalModeFunctional_apply, ← congrArg (fun d ↦
    ∫ x in TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0),
      perthFluxBasis j (x 1, x 2) * perthBasalTraceStateL (perthFEBasis i) x ∂μHE[d])
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2)]
  have hint :
      ∫ x in TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0),
          perthFluxBasis j (x 1, x 2) * perthBasalTraceStateL (perthFEBasis i) x ∂
            (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] :
              Measure (EuclideanSpace ℝ (Fin 3))) =
        ∫ x in TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0),
          perthFluxBasis j (x 1, x 2) * perthFluxBasis i (x 1, x 2) ∂
            (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] :
              Measure (EuclideanSpace ℝ (Fin 3))) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [perthBasalTrace_perthFEBasis_ae i] with x hx
    rw [hx]
  have hint2 :
      ∫ x in TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0),
          perthFluxBasis j (x 1, x 2) * perthFluxBasis i (x 1, x 2) ∂
            (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] :
              Measure (EuclideanSpace ℝ (Fin 3))) =
        ∫ x in TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0),
          perthFluxBasis j (x 1, x 2) * perthFluxBasis i (x 1, x 2) ∂μHE[2] :=
    congrArg (fun d ↦
      ∫ x in TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0),
        perthFluxBasis j (x 1, x 2) * perthFluxBasis i (x 1, x 2) ∂μHE[d]) (by simp)
  exact (hint.trans hint2).trans (setIntegral_perthBasalFacet_perthFluxBasis j i)

theorem perthBasalLoad_injective : Function.Injective perthBasalLoad := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  ext i
  have h0 : perthBasalLoad u (perthFEBasis i) = 0 := by rw [hu]; rfl
  rw [perthBasalLoad_apply] at h0
  simpa [perthBasalModeFunctional_perthFEBasis] using h0

private lemma exists_basalLoad_priorNorm_bounds :
    ∃ cLow cHigh : ℝ, 0 < cLow ∧ 0 < cHigh ∧
      (∀ u : Fin 5 → ℝ, cLow * priorNorm perthPriorCov u ≤ ‖perthBasalLoad u‖) ∧
      (∀ u : Fin 5 → ℝ, ‖perthBasalLoad u‖ ≤ cHigh * priorNorm perthPriorCov u) := by
  have hcont_pr : Continuous (fun u : Fin 5 → ℝ ↦ priorNorm perthPriorCov u) := by
    simp only [priorNorm_def, weightedNorm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_five]
    fun_prop
  let S : Set (Fin 5 → ℝ) := Metric.sphere 0 1
  let u₀ : Fin 5 → ℝ := Pi.single 0 1
  have hS_ne : S.Nonempty := ⟨u₀, by simp [S, u₀, Pi.norm_single]⟩
  let f : (Fin 5 → ℝ) → ℝ := fun u ↦ ‖perthBasalLoad u‖ / priorNorm perthPriorCov u
  have hf_cont : ContinuousOn f S :=
    (continuous_norm.comp perthBasalLoad.continuous).continuousOn.div hcont_pr.continuousOn
      fun u hu ↦
        (priorNorm_pos perthPriorCov_posDef (ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩)).ne'
  obtain ⟨vMin, hvMin_mem, hvMin⟩ := (isCompact_sphere 0 1).exists_isMinOn hS_ne hf_cont
  obtain ⟨vMax, _, hvMax⟩ := (isCompact_sphere 0 1).exists_isMaxOn hS_ne hf_cont
  have hvMin_ne : vMin ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨vMin, hvMin_mem⟩
  have hloadMin_ne : perthBasalLoad vMin ≠ 0 := fun h0 ↦
    hvMin_ne (perthBasalLoad_injective (by simpa using h0))
  have hcLow_pos : 0 < f vMin :=
    div_pos (norm_pos_iff.mpr hloadMin_ne) (priorNorm_pos perthPriorCov_posDef hvMin_ne)
  have hscale : ∀ u : Fin 5 → ℝ, u ≠ 0 → f (‖u‖⁻¹ • u) = f u := fun u hu ↦ by
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hnum : ‖perthBasalLoad (‖u‖⁻¹ • u)‖ = ‖u‖⁻¹ * ‖perthBasalLoad u‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hunorm)]
    have hden : priorNorm perthPriorCov (‖u‖⁻¹ • u) = ‖u‖⁻¹ * priorNorm perthPriorCov u := by
      rw [priorNorm_smul perthPriorCov, abs_of_pos (inv_pos.mpr hunorm)]
    simp only [f, hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hunorm.ne')]
  have hmem_sphere : ∀ u : Fin 5 → ℝ, u ≠ 0 → ‖u‖⁻¹ • u ∈ S := fun u hu ↦ by
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    simp [S, norm_smul, inv_mul_cancel₀ hunorm.ne']
  refine ⟨f vMin, f vMax, hcLow_pos, lt_of_lt_of_le hcLow_pos (hvMax hvMin_mem),
    fun u ↦ ?_, fun u ↦ ?_⟩
  · rcases eq_or_ne u 0 with rfl | hu
    · simp
    · rw [← le_div_iff₀ (priorNorm_pos perthPriorCov_posDef hu)]
      change f vMin ≤ f u; rw [← hscale u hu]; exact hvMin (hmem_sphere u hu)
  · rcases eq_or_ne u 0 with rfl | hu
    · simp
    · rw [← div_le_iff₀ (priorNorm_pos perthPriorCov_posDef hu)]
      change f u ≤ f vMax; rw [← hscale u hu]; exact hvMax (hmem_sphere u hu)

/-- Uniform boundedness `IsUniformlyBoundedForward` (`\overline{\eta} < \infty`) of the
infinite-dimensional Lax--Milgram forward PDE operator `perthContinuousStateMap` over `P`. -/
theorem perthContinuous_isUniformlyBoundedForward :
    IsUniformlyBoundedForward perthPriorCov perthContinuousStateMap perthParamDomain := by
  obtain ⟨_, cHigh, _, hcHigh_pos, _, hupper⟩ := exists_basalLoad_priorNorm_bounds
  refine ⟨cHigh / 0.360 + 1, by positivity, fun θ hθ ↦ ?_⟩
  have hle : stateBound perthPriorCov perthContinuousStateMap θ ≤ cHigh / 0.360 := by
    rw [stateBound_def]
    refine Real.sSup_le (fun r ⟨u, hu, hr⟩ ↦ ?_) (by positivity)
    rw [hr, div_le_iff₀ (priorNorm_pos perthPriorCov_posDef hu)]
    calc ‖perthContinuousStateMap θ u‖
        ≤ (1 / 0.360) * ‖perthBasalLoad u‖ := norm_perthContinuousStateMap_le hθ u
      _ ≤ (1 / 0.360) * (cHigh * priorNorm perthPriorCov u) :=
            mul_le_mul_of_nonneg_left (hupper u) (by norm_num)
      _ = (cHigh / 0.360) * priorNorm perthPriorCov u := by ring
  linarith

/-- Uniform positive parameter-to-state sensitivity floor `0 < ηMin ≤ \underline{\eta}(θ)` for
the infinite-dimensional Lax--Milgram forward PDE operator across `P`. -/
theorem perthContinuous_stateSensitivityMin_pos :
    ∃ ηMin > 0, ∀ θ ∈ perthParamDomain,
      ηMin ≤ stateSensitivityMin perthPriorCov perthContinuousStateMap θ := by
  obtain ⟨cLow, _, hcLow_pos, _, hlower, _⟩ := exists_basalLoad_priorNorm_bounds
  refine ⟨cLow / 1.360, div_pos hcLow_pos (by norm_num), fun θ hθ ↦ ?_⟩
  rw [stateSensitivityMin_def]
  have hne : {r : ℝ | ∃ u : Fin 5 → ℝ, u ≠ 0 ∧
      r = ‖perthContinuousStateMap θ u‖ / priorNorm perthPriorCov u}.Nonempty :=
    ⟨‖perthContinuousStateMap θ (Pi.single 0 1)‖ / priorNorm perthPriorCov (Pi.single 0 1),
      ⟨Pi.single 0 1, by simp, rfl⟩⟩
  refine le_csInf hne fun r ⟨u, hu, hr⟩ ↦ ?_
  rw [hr, le_div_iff₀ (priorNorm_pos perthPriorCov_posDef hu)]
  calc (cLow / 1.360) * priorNorm perthPriorCov u
      = (1 / 1.360) * (cLow * priorNorm perthPriorCov u) := by ring
    _ ≤ (1 / 1.360) * ‖perthBasalLoad u‖ :=
          mul_le_mul_of_nonneg_left (hlower u) (by norm_num)
    _ ≤ ‖perthContinuousStateMap θ u‖ := le_norm_perthContinuousStateMap hθ u

end ContinuousForwardOperator

end Papers.arxiv_2301_12019
