module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian J. Eckhardt, Patrick Kappl, Anna
   Kauch, Karsten Held, "A functional-analysis derivation of the parquet equation",
   arXiv:2305.16050 (v1), https://arxiv.org/abs/2305.16050, DOI:
   https://doi.org/10.21468/SciPostPhys.15.5.203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16050.Defs
public import Papers.arxiv_2305_16050.SecondLegendre
public import Papers.arxiv_2305_16050.GaussianModel
public import TauCeti.Analysis.Calculus.JointImplicitFunction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2305_16050.CoupledSmoothness
import Papers.arxiv_2305_16050.Phi4Integral
import Papers.arxiv_2305_16050.PerturbativeW
import Papers.arxiv_2305_16050.PerturbativeGreens
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Coupled Legendre Transform, Envelope Theorem, and Regularity

Coupled gradient map `coupledGradMap`, local strict convexity of `phi4CoupledFreeEnergy` around
`ε = 0`, implicit-function inversion (`coupledInvParamGrad` / `coupledInvHatGrad`) anchored at the
Gaussian model via `HasStrictFDerivAt.jointImplicitFunctionOfProdDomain`, the coupled second
Legendre transform `Lambda2Coupled` / `hatLambda2Coupled` / `Lambda2IntCoupled`, the Envelope
Theorem upgrading `Lambda2IntCoupled` from `C^(k-1)` to `C^k` regularity, and matching slice
identities with `invHatGrad` and `Lambda2Int` on a symmetric ball around `V₁ = 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_16050.coupledGradMap`,
  `Papers.arxiv_2305_16050.coupledGradMap_zero`,
  `Papers.arxiv_2305_16050.contDiffOn_coupledGradMap`,
  `Papers.arxiv_2305_16050.phi4CoupledFreeEnergy_v1_neg`,
  `Papers.arxiv_2305_16050.coupledGradMap_v1_neg`.
* `Papers.arxiv_2305_16050.exists_ball_strictConvex_coupled`: local strict convexity around
  `(0, z₀)` via compactness of the unit sphere and the tube lemma.
* `Papers.arxiv_2305_16050.coupledInvParamGrad`,
  `Papers.arxiv_2305_16050.coupledInvHatGrad`,
  `Papers.arxiv_2305_16050.Lambda2Coupled`,
  `Papers.arxiv_2305_16050.hatLambda2Coupled`,
  `Papers.arxiv_2305_16050.Lambda2IntCoupled`.
* `Papers.arxiv_2305_16050.exists_open_nhd_Lambda2Coupled`,
  `Papers.arxiv_2305_16050.exists_open_nhd_Lambda2IntCoupled`,
  `Papers.arxiv_2305_16050.contDiffAt_Lambda2IntCoupled_zero`,
  `Papers.arxiv_2305_16050.eventuallyEq_deriv_coupling_Lambda2IntCoupled`,
  `Papers.arxiv_2305_16050.exists_ball_and_nhd_Lambda2IntCoupled_eq`.

## Source correspondence

Rigorous justification for differentiating the Luttinger–Ward functional `Λ₂^{int}` jointly in the
coupling `ε` and `(G₁, G₂)` in Appendix C (`sec:appendix_concreteExample`) of
`Paper.tex` (arXiv:2305.16050v1).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2305_16050

/-! ### 1. Basic Properties of `coupledGradMap` -/

section CoupledGradMapProps

variable {p : ℕ}

/-- Parameter-space gradient `(∂W_k/∂V₁, ∂W_k/∂V₂)` of the coupled free energy `W_k(ε, ·)`. -/
def coupledGradMap (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (u : ℝ × ParamSpace p) : ParamSpace p :=
  paramGrad (fun w ↦ phi4CoupledFreeEnergy k N V₄ (u.1, w)) u.2

theorem coupledGradMap_def (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (u : ℝ × ParamSpace p) :
    coupledGradMap k N V₄ u =
      paramGrad (fun w ↦ phi4CoupledFreeEnergy k N V₄ (u.1, w)) u.2 := by rfl

theorem coupledGradMap_zero (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (z : ParamSpace p) :
    coupledGradMap k N V₄ (0, z) = paramGrad (phi4FreeEnergy N 0) z := by
  rw [coupledGradMap_def, show (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (0, w)) =
    phi4FreeEnergy N 0 from funext fun w ↦ phi4CoupledFreeEnergy_zero_coupling k N V₄ w]

theorem contDiffOn_coupledGradMap {k : ℕ} (hk : 1 ≤ k) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) (coupledGradMap k N V₄) (coupledPosDomain k N V₄) := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  subst hm
  rw [Nat.add_sub_cancel, show coupledGradMap (m + 1) N V₄ = fun u : ℝ × ParamSpace p ↦
      (∑ a : Fin p, partial1 (fun w ↦ phi4CoupledFreeEnergy (m + 1) N V₄ (u.1, w)) a u.2 •
          eVec a,
        ∑ a : Fin p, ∑ b : Fin p,
          partial2 (fun w ↦ phi4CoupledFreeEnergy (m + 1) N V₄ (u.1, w)) a b u.2 •
            symBasisMat a b) from by ext u <;> simp [coupledGradMap_def, paramGrad_def]]
  have hD := isOpen_coupledPosDomain (m + 1) N V₄
  have hW : ContDiffOn ℝ (m + 1 : ℕ) (phi4CoupledFreeEnergy (m + 1) N V₄)
      (coupledPosDomain (m + 1) N V₄) := by
    simpa using contDiffOn_phi4CoupledFreeEnergy (m + 1) N V₄
  exact (ContDiffOn.sum fun a _ ↦
      (contDiffOn_slice_partial1 hD hW a).smul contDiffOn_const).prodMk
    (ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦
      (contDiffOn_slice_partial2 hD hW a b).smul contDiffOn_const)

private lemma phi4CoupledPartition_v1_neg (k : ℕ) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (ε : ℝ) (w : ParamSpace p) :
    phi4CoupledPartition k N V₄ (ε, (-w.1, w.2)) = phi4CoupledPartition k N V₄ (ε, w) := by
  rw [phi4CoupledPartition_def, phi4CoupledPartition_def]; congr 1
  rw [← MeasureTheory.integral_neg_eq_self (fun x : FieldSpace p ↦
    Real.exp (⟪w.1, x⟫ + phi4Quadratic w.2 x) * taylorExpCut k (ε * phi4Quartic V₄ x))]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp [inner_neg_left, inner_neg_right, phi4Quadratic_neg_right, phi4Quartic_neg])

theorem phi4CoupledFreeEnergy_v1_neg (k : ℕ) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (ε : ℝ) (w : ParamSpace p) :
    phi4CoupledFreeEnergy k N V₄ (ε, (-w.1, w.2)) = phi4CoupledFreeEnergy k N V₄ (ε, w) := by
  rw [phi4CoupledFreeEnergy_def, phi4CoupledPartition_v1_neg, phi4CoupledFreeEnergy_def]

theorem coupledGradMap_v1_neg {k : ℕ} (hk : 1 ≤ k) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {ε : ℝ} {w : ParamSpace p}
    (hw : (ε, w) ∈ coupledPosDomain k N V₄) :
    (ε, (-w.1, w.2)) ∈ coupledPosDomain k N V₄ ∧
      coupledGradMap k N V₄ (ε, (-w.1, w.2)) =
        (-(coupledGradMap k N V₄ (ε, w)).1, (coupledGradMap k N V₄ (ε, w)).2) := by
  obtain ⟨hw1, hw2⟩ := (mem_coupledPosDomain_iff k N V₄ (ε, w)).mp hw
  have hw_neg : (ε, (-w.1, w.2)) ∈ coupledPosDomain k N V₄ :=
    (mem_coupledPosDomain_iff k N V₄ (ε, (-w.1, w.2))).mpr
      ⟨by simpa [mem_posDefNegDomain_iff] using hw1, by rwa [phi4CoupledPartition_v1_neg]⟩
  refine ⟨hw_neg, ?_⟩
  let F : ParamSpace p → ℝ := fun u ↦ phi4CoupledFreeEnergy k N V₄ (ε, u)
  let S : ParamSpace p →L[ℝ] ParamSpace p :=
    (-ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p)).prod
      (ContinuousLinearMap.snd ℝ (FieldSpace p) (SymMat p))
  have hF_diff {u} (hu : (ε, u) ∈ coupledPosDomain k N V₄) : DifferentiableAt ℝ F u :=
    (((contDiffOn_phi4CoupledFreeEnergy k N V₄).contDiffAt
      ((isOpen_coupledPosDomain k N V₄).mem_nhds hu)).differentiableAt
        (by exact_mod_cast Nat.ne_of_gt hk)).comp u
      ((hasFDerivAt_const ε u).prodMk (hasFDerivAt_id u)).differentiableAt
  have hfd : fderiv ℝ F w = (fderiv ℝ F (-w.1, w.2)).comp S :=
    (((hF_diff hw_neg).hasFDerivAt.comp w S.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦
        (phi4CoupledFreeEnergy_v1_neg k N V₄ ε u).symm)).fderiv
  have hp1 (a : Fin p) : partial1 F a (-w.1, w.2) = -partial1 F a w := by
    have hSe : S (eVec a, (0 : SymMat p)) = -(eVec a, (0 : SymMat p)) := by ext <;> simp [S]
    rw [partial1_def, partial1_def, DFunLike.congr_fun hfd (eVec a, (0 : SymMat p)),
      ContinuousLinearMap.comp_apply, hSe, map_neg, neg_neg]
  have hp2 (a b : Fin p) : partial2 F a b (-w.1, w.2) = partial2 F a b w := by
    have hSe : S ((0 : FieldSpace p), symBasisMat a b) =
        ((0 : FieldSpace p), symBasisMat a b) := by ext <;> simp [S]
    rw [partial2_def, partial2_def, DFunLike.congr_fun hfd ((0 : FieldSpace p), symBasisMat a b),
      ContinuousLinearMap.comp_apply, hSe]
  simp only [coupledGradMap_def, paramGrad_def]
  refine Prod.ext ?_ ?_
  · change ∑ a : Fin p, partial1 F a (-w.1, w.2) • eVec a =
        -(∑ a : Fin p, partial1 F a w • eVec a)
    simp only [hp1, neg_smul, Finset.sum_neg_distrib]
  · change ∑ a : Fin p, ∑ b : Fin p, partial2 F a b (-w.1, w.2) • symBasisMat a b =
        ∑ a : Fin p, ∑ b : Fin p, partial2 F a b w • symBasisMat a b
    simp only [hp2]

end CoupledGradMapProps

/-! ### 2. Local Strict Convexity Around `(0, z₀)` -/

section LocalStrictConvexity

variable {p : ℕ}

theorem exists_ball_strictConvex_coupled {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {z₀ : ParamSpace p}
    (hz₀ : z₀ ∈ posDefNegDomain p) :
    ∃ δ > 0, ∃ r > 0,
      Ioo (-δ) δ ×ˢ Metric.ball z₀ r ⊆ coupledPosDomain k N V₄ ∧
      ∀ ε ∈ Ioo (-δ) δ, ∀ z ∈ Metric.ball z₀ r, ∀ h ≠ 0,
        0 < fderiv ℝ (fun y ↦
          fderiv ℝ (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) y h) z h := by
  let D : Set (ℝ × ParamSpace p) := coupledPosDomain k N V₄
  have hD_open : IsOpen D := isOpen_coupledPosDomain k N V₄
  have hz₀_mem : ((0 : ℝ), z₀) ∈ D := zero_prod_subset_coupledPosDomain k hN V₄ ⟨rfl, hz₀⟩
  by_cases hp : p = 0
  · subst hp
    obtain ⟨s₁, hs₁, s₂, hs₂, hsub⟩ := mem_nhds_prod_iff.mp (hD_open.mem_nhds hz₀_mem)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hs₁
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hs₂
    exact ⟨δ, hδ, r, hr, fun q hq ↦ hsub ⟨hδ_sub (by simpa [abs_lt] using hq.1), hr_sub hq.2⟩,
      fun _ _ _ _ h hh ↦ absurd (Subsingleton.elim h 0) hh⟩
  · let W : ℝ × ParamSpace p → ℝ := phi4CoupledFreeEnergy k N V₄
    have hW_cd : ContDiffOn ℝ 2 W D :=
      (contDiffOn_phi4CoupledFreeEnergy k N V₄).of_le (by exact_mod_cast hk)
    let H : (ℝ × ParamSpace p) × ParamSpace p → ℝ :=
      fun q ↦ fderiv ℝ (fderiv ℝ W) q.1 (0, q.2) (0, q.2)
    have hH_cont : ContinuousOn H (D ×ˢ Set.univ) := fun q hq ↦ by
      have hfd2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ W)) q.1 :=
        ((hW_cd.contDiffAt (hD_open.mem_nhds hq.1)).fderiv_right (m := 1)
          (by norm_num)).fderiv_right (m := 0) (by norm_num)
      have hv : ContinuousAt (fun r : (ℝ × ParamSpace p) × ParamSpace p ↦ ((0 : ℝ), r.2)) q :=
        continuousAt_const.prodMk continuousAt_snd
      exact (((hfd2.continuousAt.comp continuousAt_fst).clm_apply hv).clm_apply
        hv).continuousWithinAt
    have hU_open : IsOpen ((D ×ˢ Set.univ) ∩ H ⁻¹' Ioi 0) :=
      hH_cont.isOpen_inter_preimage (hD_open.prod isOpen_univ) isOpen_Ioi
    have hH_slice (ε : ℝ) (z h : ParamSpace p) (hmem : (ε, z) ∈ D) :
        fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ W (ε, w)) y h) z h = H ((ε, z), h) := by
      have h1 : HasFDerivAt (fun x ↦ fderiv ℝ W x (0, h))
          ((fderiv ℝ (fderiv ℝ W) (ε, z)).flip (0, h)) (ε, z) := by
        simpa using (((hW_cd.contDiffAt (hD_open.mem_nhds hmem)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
          (hasFDerivAt_const ((0 : ℝ), h) (ε, z))
      let ι : ParamSpace p → ℝ × ParamSpace p := fun w ↦ (ε, w)
      have hι (y) : HasFDerivAt ι (ContinuousLinearMap.inr ℝ ℝ (ParamSpace p)) y :=
        (hasFDerivAt_const ε y).prodMk (hasFDerivAt_id y)
      have hev : (fun y ↦ fderiv ℝ (fun w ↦ W (ε, w)) y h) =ᶠ[𝓝 z]
          (fun x ↦ fderiv ℝ W x (0, h)) ∘ ι := by
        filter_upwards [(hD_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds
          hmem] with y hy
        have hW_diff := (hW_cd.contDiffAt (hD_open.mem_nhds hy)).differentiableAt (by norm_num)
        change fderiv ℝ (W ∘ ι) y h = _; rw [(hW_diff.hasFDerivAt.comp y (hι y)).fderiv]; rfl
      rw [hev.fderiv_eq]
      change fderiv ℝ ((fun x ↦ fderiv ℝ W x (0, h)) ∘ ι) z h = _
      rw [(h1.comp z (hι z)).fderiv]; rfl
    have hst : {((0 : ℝ), z₀)} ×ˢ Metric.sphere (0 : ParamSpace p) 1 ⊆
        (D ×ˢ Set.univ) ∩ H ⁻¹' Ioi 0 := by
      rintro ⟨u, h⟩ ⟨hu, hh⟩
      rw [Set.mem_singleton_iff] at hu; subst hu
      refine ⟨⟨hz₀_mem, Set.mem_univ _⟩, ?_⟩
      change 0 < H ((0, z₀), h)
      rw [← hH_slice 0 z₀ h hz₀_mem, show (fun w : ParamSpace p ↦ W (0, w)) = phi4FreeEnergy N 0
        from funext fun w ↦ phi4CoupledFreeEnergy_zero_coupling k N V₄ w]
      exact fderiv_snd_phi4FreeEnergy_pos hN isRepulsive4Tensor_zero hz₀
        fun h0 ↦ by simp [h0] at hh
    obtain ⟨u, v, hu_open, _, hsu, htv, huv⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_sphere (0 : ParamSpace p) 1) hU_open hst
    obtain ⟨s₁, hs₁, s₂, hs₂, hsub⟩ :=
      mem_nhds_prod_iff.mp (hu_open.mem_nhds (hsu (Set.mem_singleton _)))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hs₁
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hs₂
    have hh₁ : ((eVec ⟨0, Nat.pos_of_ne_zero hp⟩, (0 : SymMat p)) : ParamSpace p) ∈
        Metric.sphere 0 1 := by simp [Prod.norm_def, eVec_def, PiLp.norm_single]
    refine ⟨δ, hδ, r, hr, fun q hq ↦ (huv (Set.mk_mem_prod
        (hsub ⟨hδ_sub (by simpa [abs_lt] using hq.1), hr_sub hq.2⟩) (htv hh₁))).1.1,
      fun ε hε z hz h hh ↦ ?_⟩
    have hqu : (ε, z) ∈ u := hsub ⟨hδ_sub (by simpa [abs_lt] using hε), hr_sub hz⟩
    have hmem : (ε, z) ∈ D := (huv (Set.mk_mem_prod hqu (htv hh₁))).1.1
    let c : ℝ := ‖h‖⁻¹
    have hH_pos : 0 < H ((ε, z), c • h) :=
      (huv (Set.mk_mem_prod hqu (htv (by
        simp [norm_smul, c, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)])))).2
    rw [← hH_slice ε z (c • h) hmem] at hH_pos
    have hg_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun w ↦ W (ε, w)) y h) z :=
      ((((hW_cd.contDiffAt (hD_open.mem_nhds hmem)).comp z
        ((contDiffAt_const (c := ε)).prodMk contDiffAt_id)).fderiv_right (m := 1)
        (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
    rw [show (fun y ↦ fderiv ℝ (fun w ↦ W (ε, w)) y (c • h)) =
        fun y ↦ c * fderiv ℝ (fun w ↦ W (ε, w)) y h from funext fun y ↦ by simp [smul_eq_mul],
      fderiv_const_mul hg_diff c] at hH_pos
    simp only [smul_apply, smul_eq_mul, map_smul] at hH_pos
    rw [show c * (c * fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ W (ε, w)) y h) z h) =
      c ^ 2 * fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ W (ε, w)) y h) z h by ring] at hH_pos
    exact pos_of_mul_pos_right hH_pos (sq_nonneg c)

end LocalStrictConvexity

/-! ### 3. Implicit-Function Inverse and Coupled Legendre Transform -/

section CoupledImplicitDef

variable {p : ℕ}

private lemma anchor_mem_and_eq {N : ℝ} (hN : 0 < N) {y₀ : ParamSpace p}
    (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y₀ ∈ posDefNegDomain p ∧
      paramHatGrad (phi4FreeEnergy N 0)
        (invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y₀) = y₀ :=
  (paramHatGrad_diffeo (isOpen_posDefNegDomain p) (convex_posDefNegDomain p) (n := 2) (by norm_num)
    ((contDiffOn_phi4FreeEnergy hN isRepulsive4Tensor_zero).of_le (by simp))
    (fun w hw _ hh ↦ fderiv_snd_phi4FreeEnergy_pos hN isRepulsive4Tensor_zero hw hh)
    (hasSchwinger2Rel_phi4FreeEnergy hN isRepulsive4Tensor_zero)).2.2.2.1 y₀
    (paramHatGrad_gaussian_surj hN y₀.1 y₀.2 hy₀).1

theorem hasStrictFDerivAt_coupledGradMap_anchor {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {y₀ : ParamSpace p}
    (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    HasStrictFDerivAt (coupledGradMap k N V₄)
      (fderiv ℝ (coupledGradMap k N V₄)
        ((0 : ℝ), invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y₀))
      ((0 : ℝ), invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y₀) := by
  let z₀ : ParamSpace p := invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y₀
  have hcd : ContDiffAt ℝ ((k - 1 : ℕ) : ℕ∞ω) (coupledGradMap k N V₄) ((0 : ℝ), z₀) :=
    (contDiffOn_coupledGradMap (by omega : 1 ≤ k) N V₄).contDiffAt
      ((isOpen_coupledPosDomain k N V₄).mem_nhds
        (zero_prod_subset_coupledPosDomain k hN V₄ ⟨rfl, (anchor_mem_and_eq hN hy₀).1⟩))
  have hn0 : ((k - 1 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : k - 1 ≠ 0)
  exact hcd.hasStrictFDerivAt (hcd.differentiableAt hn0).hasFDerivAt hn0

theorem isInvertible_coupledGradMap_anchor {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {y₀ : ParamSpace p}
    (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    (fderiv ℝ (coupledGradMap k N V₄)
        ((0 : ℝ), invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y₀) ∘SL
      ContinuousLinearMap.inr ℝ ℝ (ParamSpace p)).IsInvertible := by
  let z₀ : ParamSpace p := invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y₀
  have hι : HasFDerivAt (fun w : ParamSpace p ↦ ((0 : ℝ), w))
      (ContinuousLinearMap.inr ℝ ℝ (ParamSpace p)) z₀ :=
    (hasFDerivAt_const (0 : ℝ) z₀).prodMk (hasFDerivAt_id z₀)
  have hderiv_eq : fderiv ℝ (coupledGradMap k N V₄) (0, z₀) ∘SL
      ContinuousLinearMap.inr ℝ ℝ (ParamSpace p) =
      fderiv ℝ (paramGrad (phi4FreeEnergy N 0)) z₀ := by
    rw [← ((hasStrictFDerivAt_coupledGradMap_anchor hk hN V₄ hy₀).hasFDerivAt.comp z₀ hι).fderiv,
      show (coupledGradMap k N V₄) ∘ (fun w : ParamSpace p ↦ (0, w)) =
        paramGrad (phi4FreeEnergy N 0) from funext fun w ↦ coupledGradMap_zero k N V₄ w]
  have hdiffeo := paramGrad_diffeo (isOpen_posDefNegDomain p) (convex_posDefNegDomain p)
    (n := 1) le_rfl ((contDiffOn_phi4FreeEnergy hN isRepulsive4Tensor_zero).of_le (by simp))
    (fun w hw _ hh ↦ fderiv_snd_phi4FreeEnergy_pos hN isRepulsive4Tensor_zero hw hh)
  obtain ⟨_, h1, h2⟩ := hdiffeo.2.2.2.2.2 z₀ (anchor_mem_and_eq hN hy₀).1
  rw [hderiv_eq]
  exact ContinuousLinearMap.IsInvertible.of_inverse h1 h2

/-- Coupled parameter-space inverse `(ε, X) ↦ (V₁, V₂)` solving `coupledGradMap(ε, V) = X` near
`(0, alphaOfBeta y₀)`. -/
def coupledInvParamGrad (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (y₀ : ParamSpace p) (q : ℝ × ParamSpace p) : ParamSpace p :=
  @dite (ParamSpace p) (2 ≤ k ∧ 0 < N ∧ (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef)
    (Classical.propDecidable _)
    (fun h ↦ (hasStrictFDerivAt_coupledGradMap_anchor h.1 h.2.1 V₄
      h.2.2).jointImplicitFunctionOfProdDomain
        (isInvertible_coupledGradMap_anchor h.1 h.2.1 V₄ h.2.2) q)
    (fun _ ↦ 0)

theorem coupledInvParamGrad_def (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (y₀ : ParamSpace p) (q : ℝ × ParamSpace p) :
    coupledInvParamGrad k N V₄ y₀ q =
      @dite (ParamSpace p) (2 ≤ k ∧ 0 < N ∧ (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef)
        (Classical.propDecidable _)
        (fun h ↦ (hasStrictFDerivAt_coupledGradMap_anchor h.1 h.2.1 V₄
          h.2.2).jointImplicitFunctionOfProdDomain
            (isInvertible_coupledGradMap_anchor h.1 h.2.1 V₄ h.2.2) q)
        (fun _ ↦ 0) := by rfl

/-- Coupled inverse map `(ε, (G₁, G₂)) ↦ (V₁, V₂)` in the `(G₁, G₂)` coordinates. -/
def coupledInvHatGrad (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (y₀ : ParamSpace p) (q : ℝ × ParamSpace p) : ParamSpace p :=
  coupledInvParamGrad k N V₄ y₀ (q.1, alphaOfBeta q.2)

theorem coupledInvHatGrad_def (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (y₀ : ParamSpace p) (q : ℝ × ParamSpace p) :
    coupledInvHatGrad k N V₄ y₀ q =
      coupledInvParamGrad k N V₄ y₀ (q.1, alphaOfBeta q.2) := by rfl

/-- Coupled second Legendre transform `Λ₂(ε, X)` near `(0, alphaOfBeta y₀)`. -/
def Lambda2Coupled (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (y₀ : ParamSpace p) (q : ℝ × ParamSpace p) : ℝ :=
  phi4CoupledFreeEnergy k N V₄ (q.1, coupledInvParamGrad k N V₄ y₀ q) -
    paramInnerCLM p (coupledInvParamGrad k N V₄ y₀ q) q.2

theorem Lambda2Coupled_def (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (y₀ : ParamSpace p) (q : ℝ × ParamSpace p) :
    Lambda2Coupled k N V₄ y₀ q =
      phi4CoupledFreeEnergy k N V₄ (q.1, coupledInvParamGrad k N V₄ y₀ q) -
        paramInnerCLM p (coupledInvParamGrad k N V₄ y₀ q) q.2 := by rfl

/-- Substituted coupled second Legendre transform `\hat{Λ}₂(ε, (G₁, G₂))`. -/
def hatLambda2Coupled (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (y₀ : ParamSpace p) (q : ℝ × ParamSpace p) : ℝ :=
  Lambda2Coupled k N V₄ y₀ (q.1, alphaOfBeta q.2)

theorem hatLambda2Coupled_def (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (y₀ : ParamSpace p) (q : ℝ × ParamSpace p) :
    hatLambda2Coupled k N V₄ y₀ q = Lambda2Coupled k N V₄ y₀ (q.1, alphaOfBeta q.2) := by rfl

/-- Coupled Luttinger–Ward functional `Λ₂^{int}(ε, (G₁, G₂)) = \hat{Λ}₂ - (1/2) ln det G₂`. -/
def Lambda2IntCoupled (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (y₀ : ParamSpace p) (q : ℝ × ParamSpace p) : ℝ :=
  hatLambda2Coupled k N V₄ y₀ q - halfLogDet q.2

theorem Lambda2IntCoupled_def (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (y₀ : ParamSpace p) (q : ℝ × ParamSpace p) :
    Lambda2IntCoupled k N V₄ y₀ q = hatLambda2Coupled k N V₄ y₀ q - halfLogDet q.2 := by rfl

private lemma coupledGradMap_anchor_eq {k : ℕ} {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {y₀ : ParamSpace p}
    (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    coupledGradMap k N V₄ ((0 : ℝ), invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y₀) =
      alphaOfBeta y₀ := by
  obtain ⟨hz₀_mem, hhat_eq⟩ := anchor_mem_and_eq hN hy₀
  have hα := alphaOfBeta_paramHatGrad (hasSchwinger2Rel_phi4FreeEnergy hN isRepulsive4Tensor_zero)
    hz₀_mem (((contDiffOn_phi4FreeEnergy hN isRepulsive4Tensor_zero).of_le
      (by simp)).contDiffAt ((isOpen_posDefNegDomain p).mem_nhds hz₀_mem))
  rw [hhat_eq] at hα; rw [coupledGradMap_zero, hα]

theorem coupledInvParamGrad_apply_self {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {y₀ : ParamSpace p}
    (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    coupledInvParamGrad k N V₄ y₀ ((0 : ℝ), alphaOfBeta y₀) =
      invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y₀ := by
  rw [coupledInvParamGrad_def, dite_eq_left ⟨hk, hN, hy₀⟩, ← coupledGradMap_anchor_eq hN V₄ hy₀]
  exact (hasStrictFDerivAt_coupledGradMap_anchor hk hN V₄
    hy₀).jointImplicitFunctionOfProdDomain_apply_self
    (isInvertible_coupledGradMap_anchor hk hN V₄ hy₀)

theorem coupledInvHatGrad_apply_self {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {y₀ : ParamSpace p}
    (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    coupledInvHatGrad k N V₄ y₀ (0, y₀) =
      invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y₀ := by
  rw [coupledInvHatGrad_def]; exact coupledInvParamGrad_apply_self hk hN V₄ hy₀

theorem Lambda2IntCoupled_apply_self {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {y₀ : ParamSpace p}
    (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    Lambda2IntCoupled k N V₄ y₀ (0, y₀) =
      Lambda2Int (phi4FreeEnergy N 0) (posDefNegDomain p) y₀ := by
  rw [Lambda2IntCoupled_def, hatLambda2Coupled_def, Lambda2Coupled_def,
    coupledInvParamGrad_apply_self hk hN V₄ hy₀, phi4CoupledFreeEnergy_zero_coupling,
    Lambda2Int_def, hatLambda2_def, Lambda2_def, invHatGrad_apply]

end CoupledImplicitDef

/-! ### 4. Envelope Theorem, `C^k` Regularity Upgrade, and Slice Identities -/

section EnvelopeAndRegularity

variable {p : ℕ}

theorem exists_open_nhd_Lambda2Coupled {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {y₀ : ParamSpace p}
    (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    ∃ U' : Set (ℝ × ParamSpace p),
      IsOpen U' ∧
      ((0 : ℝ), alphaOfBeta y₀) ∈ U' ∧
      (∀ q ∈ U', (q.1, coupledInvParamGrad k N V₄ y₀ q) ∈ coupledPosDomain k N V₄) ∧
      (∀ q ∈ U', coupledGradMap k N V₄ (q.1, coupledInvParamGrad k N V₄ y₀ q) = q.2) ∧
      ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) (coupledInvParamGrad k N V₄ y₀) U' ∧
      (∀ q ∈ U', HasFDerivAt (Lambda2Coupled k N V₄ y₀)
        ((fderiv ℝ (phi4CoupledFreeEnergy k N V₄)
            (q.1, coupledInvParamGrad k N V₄ y₀ q) ((1 : ℝ), (0 : ParamSpace p))) •
            ContinuousLinearMap.fst ℝ ℝ (ParamSpace p) -
          (paramInnerCLM p (coupledInvParamGrad k N V₄ y₀ q)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ParamSpace p))) q) ∧
      ContDiffOn ℝ (k : ℕ) (Lambda2Coupled k N V₄ y₀) U' := by
  let dfu := hasStrictFDerivAt_coupledGradMap_anchor hk hN V₄ hy₀
  let if₂u := isInvertible_coupledGradMap_anchor hk hN V₄ hy₀
  let ψ := coupledInvParamGrad k N V₄ y₀
  have hψ_eq : ψ = dfu.jointImplicitFunctionOfProdDomain if₂u := by
    funext q; dsimp only [ψ]; rw [coupledInvParamGrad_def, dite_eq_left ⟨hk, hN, hy₀⟩]
  have hu₀_mem : ((0 : ℝ), invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y₀) ∈
      coupledPosDomain k N V₄ :=
    zero_prod_subset_coupledPosDomain k hN V₄ ⟨rfl, (anchor_mem_and_eq hN hy₀).1⟩
  have hψ_cd_at : ContDiffAt ℝ ((k - 1 : ℕ) : ℕ∞ω) ψ ((0 : ℝ), alphaOfBeta y₀) := by
    rw [hψ_eq, ← coupledGradMap_anchor_eq (k := k) hN V₄ hy₀]
    exact dfu.contDiffAt_jointImplicitFunctionOfProdDomain if₂u
      ((contDiffOn_coupledGradMap (by omega : 1 ≤ k) N V₄).contDiffAt
        ((isOpen_coupledPosDomain k N V₄).mem_nhds hu₀_mem))
  have hψ_ev_sol : ∀ᶠ q in 𝓝 ((0 : ℝ), alphaOfBeta y₀),
      coupledGradMap k N V₄ (q.1, ψ q) = q.2 := by
    rw [hψ_eq, ← coupledGradMap_anchor_eq (k := k) hN V₄ hy₀]
    exact dfu.eventually_apply_jointImplicitFunctionOfProdDomain if₂u
  have hψ_ev_dom : ∀ᶠ q in 𝓝 ((0 : ℝ), alphaOfBeta y₀),
      (q.1, ψ q) ∈ coupledPosDomain k N V₄ :=
    (continuousAt_fst.prodMk hψ_cd_at.continuousAt).eventually
      ((isOpen_coupledPosDomain k N V₄).mem_nhds
        (by simpa [ψ, coupledInvParamGrad_apply_self hk hN V₄ hy₀] using hu₀_mem))
  obtain ⟨U', hU'_sub, hU'_open, hU'_mem⟩ :=
    _root_.mem_nhds_iff.mp (hψ_ev_dom.and (hψ_ev_sol.and (hψ_cd_at.eventually (by simp))))
  have hU'_dom : ∀ q ∈ U', (q.1, ψ q) ∈ coupledPosDomain k N V₄ := fun q hq ↦ (hU'_sub hq).1
  have hU'_sol : ∀ q ∈ U', coupledGradMap k N V₄ (q.1, ψ q) = q.2 := fun q hq ↦ (hU'_sub hq).2.1
  have hU'_cd : ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) ψ U' :=
    fun q hq ↦ (hU'_sub hq).2.2.contDiffWithinAt
  have hEnv : ∀ q ∈ U', HasFDerivAt (Lambda2Coupled k N V₄ y₀)
      ((fderiv ℝ (phi4CoupledFreeEnergy k N V₄) (q.1, ψ q) ((1 : ℝ), (0 : ParamSpace p))) •
          ContinuousLinearMap.fst ℝ ℝ (ParamSpace p) -
        (paramInnerCLM p (ψ q)).comp (ContinuousLinearMap.snd ℝ ℝ (ParamSpace p))) q := by
    intro q hq
    let W := phi4CoupledFreeEnergy k N V₄
    have hW_diff : DifferentiableAt ℝ W (q.1, ψ q) :=
      ((contDiffOn_phi4CoupledFreeEnergy k N V₄).contDiffAt
        ((isOpen_coupledPosDomain k N V₄).mem_nhds (hU'_dom q hq))).differentiableAt
        (by exact_mod_cast (by omega : k ≠ 0))
    have hψ_diff : DifferentiableAt ℝ ψ q :=
      (hU'_cd.contDiffAt (hU'_open.mem_nhds hq)).differentiableAt
        (by exact_mod_cast (by omega : k - 1 ≠ 0))
    have hpair_left : HasFDerivAt (fun x : ℝ × ParamSpace p ↦ paramInnerCLM p (ψ x))
        ((paramInnerCLM p).comp (fderiv ℝ ψ q)) q :=
      (paramInnerCLM p).hasFDerivAt.comp q hψ_diff.hasFDerivAt
    have hsub := ((hW_diff.hasFDerivAt.comp q
        ((ContinuousLinearMap.fst ℝ ℝ (ParamSpace p)).hasFDerivAt.prodMk
          hψ_diff.hasFDerivAt)).sub
      (hpair_left.clm_apply
        (ContinuousLinearMap.snd ℝ ℝ (ParamSpace p)).hasFDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (Lambda2Coupled_def k N V₄ y₀ x).symm)
    refine hsub.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hslice : fderiv ℝ W (q.1, ψ q) ((0 : ℝ), fderiv ℝ ψ q v) =
        paramInnerCLM p q.2 (fderiv ℝ ψ q v) := by
      have hι : HasFDerivAt (fun w : ParamSpace p ↦ (q.1, w))
          (ContinuousLinearMap.inr ℝ ℝ (ParamSpace p)) (ψ q) :=
        (hasFDerivAt_const q.1 (ψ q)).prodMk (hasFDerivAt_id (ψ q))
      have hc := (hW_diff.hasFDerivAt.comp (ψ q) hι).fderiv
      change fderiv ℝ W (q.1, ψ q)
        (ContinuousLinearMap.inr ℝ ℝ (ParamSpace p) (fderiv ℝ ψ q v)) = _
      rw [← ContinuousLinearMap.comp_apply, ← hc, ← paramInnerCLM_paramGrad_eq_fderiv,
        show paramGrad (W ∘ Prod.mk q.1) (ψ q) = q.2 from hU'_sol q hq]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
      ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul]
    rw [show (v.1, fderiv ℝ ψ q v) =
        v.1 • ((1 : ℝ), (0 : ParamSpace p)) + ((0 : ℝ), fderiv ℝ ψ q v) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, hslice, paramInnerCLM_symm p (fderiv ℝ ψ q v) q.2]
    dsimp only [W]; ring
  have hLambda_cd : ContDiffOn ℝ (k : ℕ) (Lambda2Coupled k N V₄ y₀) U' := by
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    subst hm
    have hψ_m : ContDiffOn ℝ (m : ℕ) ψ U' := by simpa only [Nat.add_sub_cancel] using hU'_cd
    rw [show ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen hU'_open]
    refine ⟨fun q hq ↦ (hEnv q hq).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
    have hdir : ContDiffOn ℝ (m : ℕ)
        (fun u ↦ fderiv ℝ (phi4CoupledFreeEnergy (m + 1) N V₄) u ((1 : ℝ), (0 : ParamSpace p)))
        (coupledPosDomain (m + 1) N V₄) :=
      contDiffOn_fderiv_dir (isOpen_coupledPosDomain (m + 1) N V₄)
        (by simpa using contDiffOn_phi4CoupledFreeEnergy (m + 1) N V₄) ((1 : ℝ), 0)
    let Lcomp : ParamSpace p →L[ℝ] ((ℝ × ParamSpace p) →L[ℝ] ℝ) :=
      ((ContinuousLinearMap.compL ℝ (ℝ × ParamSpace p) (ParamSpace p) ℝ).flip
        (ContinuousLinearMap.snd ℝ ℝ (ParamSpace p))).comp (paramInnerCLM p)
    exact (((hdir.comp (contDiffOn_fst.prodMk hψ_m) hU'_dom).smul contDiffOn_const).sub
      (Lcomp.contDiff.comp_contDiffOn hψ_m)).congr fun q hq ↦ (hEnv q hq).fderiv
  exact ⟨U', hU'_open, hU'_mem, hU'_dom, hU'_sol, hU'_cd, hEnv, hLambda_cd⟩

theorem exists_open_nhd_Lambda2IntCoupled {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {y₀ : ParamSpace p}
    (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    ∃ V' : Set (ℝ × ParamSpace p),
      IsOpen V' ∧
      ((0 : ℝ), y₀) ∈ V' ∧
      (∀ q ∈ V', (q.1, coupledInvHatGrad k N V₄ y₀ q) ∈ coupledPosDomain k N V₄) ∧
      (∀ q ∈ V', coupledGradMap k N V₄ (q.1, coupledInvHatGrad k N V₄ y₀ q) = alphaOfBeta q.2) ∧
      (∀ q ∈ V', (q.2.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) ∧
      ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) (coupledInvHatGrad k N V₄ y₀) V' ∧
      ContDiffOn ℝ (k : ℕ) (Lambda2IntCoupled k N V₄ y₀) V' ∧
      (∀ q ∈ V', deriv (fun t : ℝ ↦ Lambda2IntCoupled k N V₄ y₀ (t, q.2)) q.1 =
        fderiv ℝ (phi4CoupledFreeEnergy k N V₄)
          (q.1, coupledInvHatGrad k N V₄ y₀ q) ((1 : ℝ), (0 : ParamSpace p))) ∧
      (∀ {y : ParamSpace p}, ((0 : ℝ), y) ∈ V' →
        coupledInvHatGrad k N V₄ y₀ ((0 : ℝ), y) =
          invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y ∧
        Lambda2IntCoupled k N V₄ y₀ ((0 : ℝ), y) =
          Lambda2Int (phi4FreeEnergy N 0) (posDefNegDomain p) y) := by
  obtain ⟨U', hU'_open, hU'_mem, hU'_dom, hU'_sol, hψ_cd, hEnv, hL_cd⟩ :=
    exists_open_nhd_Lambda2Coupled hk hN V₄ hy₀
  let fα : ℝ × ParamSpace p → ℝ × ParamSpace p := fun q ↦ (q.1, alphaOfBeta q.2)
  have hfα_cd {r : ℕ∞ω} : ContDiff ℝ r fα :=
    contDiff_fst.prodMk ((contDiff_alphaOfBeta (p := p)).comp contDiff_snd)
  let V' : Set (ℝ × ParamSpace p) :=
    fα ⁻¹' U' ∩ {q : ℝ × ParamSpace p | (q.2.2 : Matrix (Fin p) (Fin p) ℝ).PosDef}
  have hV'_open : IsOpen V' :=
    (hU'_open.preimage (hfα_cd (r := 0)).continuous).inter
      ((TauCeti.isOpen_posDefMatrix p).preimage (continuous_snd.comp continuous_snd))
  have hV'_dom : ∀ q ∈ V', (q.1, coupledInvHatGrad k N V₄ y₀ q) ∈ coupledPosDomain k N V₄ :=
    fun q hq ↦ hU'_dom (fα q) hq.1
  have hV'_sol : ∀ q ∈ V',
      coupledGradMap k N V₄ (q.1, coupledInvHatGrad k N V₄ y₀ q) = alphaOfBeta q.2 :=
    fun q hq ↦ hU'_sol (fα q) hq.1
  have hinv_cd : ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) (coupledInvHatGrad k N V₄ y₀) V' := by
    rw [show coupledInvHatGrad k N V₄ y₀ = coupledInvParamGrad k N V₄ y₀ ∘ fα from
      funext (coupledInvHatGrad_def k N V₄ y₀)]
    exact hψ_cd.comp (hfα_cd (r := ((k - 1 : ℕ) : ℕ∞ω))).contDiffOn fun _ hq ↦ hq.1
  have hint_cd : ContDiffOn ℝ (k : ℕ) (Lambda2IntCoupled k N V₄ y₀) V' := by
    rw [show Lambda2IntCoupled k N V₄ y₀ =
        fun q ↦ (Lambda2Coupled k N V₄ y₀ ∘ fα) q - (halfLogDet (p := p) ∘ Prod.snd) q by
      ext q; simp [Lambda2IntCoupled_def, hatLambda2Coupled_def, fα]]
    have hlog : ContDiffOn ℝ (k : ℕ) (halfLogDet (p := p) ∘ Prod.snd) V' :=
      contDiffOn_halfLogDet.comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2
    exact (hL_cd.comp ((hfα_cd (r := (k : ℕ))).contDiffOn (s := V')) fun _ hq ↦ hq.1).sub hlog
  have hderiv : ∀ q ∈ V', deriv (fun t : ℝ ↦ Lambda2IntCoupled k N V₄ y₀ (t, q.2)) q.1 =
      fderiv ℝ (phi4CoupledFreeEnergy k N V₄) (q.1, coupledInvHatGrad k N V₄ y₀ q)
        ((1 : ℝ), (0 : ParamSpace p)) := fun q hq ↦ by
    have hpath : HasDerivAt (fun t : ℝ ↦ (t, alphaOfBeta q.2))
        ((1 : ℝ), (0 : ParamSpace p)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 (alphaOfBeta q.2))
    simpa [coupledInvHatGrad_def, Lambda2IntCoupled_def, hatLambda2Coupled_def, fα] using
      (((hEnv (fα q) hq.1).comp_hasDerivAt q.1 hpath).sub_const (halfLogDet q.2)).deriv
  have hzero : ∀ {y : ParamSpace p}, ((0 : ℝ), y) ∈ V' →
      coupledInvHatGrad k N V₄ y₀ ((0 : ℝ), y) =
        invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y ∧
      Lambda2IntCoupled k N V₄ y₀ ((0 : ℝ), y) =
        Lambda2Int (phi4FreeEnergy N 0) (posDefNegDomain p) y := by
    intro y hy
    let w := coupledInvHatGrad k N V₄ y₀ (0, y)
    have hw_dom : w ∈ posDefNegDomain p :=
      ((mem_coupledPosDomain_iff k N V₄ (0, w)).mp (hV'_dom (0, y) hy)).1
    have hw_eq : w = invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y := by
      rw [invHatGrad_apply, ← show paramGrad (phi4FreeEnergy N 0) w = alphaOfBeta y by
        rw [← coupledGradMap_zero k N V₄ w]; exact hV'_sol (0, y) hy]
      exact ((paramGrad_diffeo (isOpen_posDefNegDomain p) (convex_posDefNegDomain p) (n := 1) le_rfl
        ((contDiffOn_phi4FreeEnergy hN isRepulsive4Tensor_zero).of_le (by simp))
        (fun z hz _ hh ↦ fderiv_snd_phi4FreeEnergy_pos hN isRepulsive4Tensor_zero hz
          hh)).2.2.2.2.1 w hw_dom).symm
    refine ⟨hw_eq, ?_⟩
    rw [Lambda2IntCoupled_def, hatLambda2Coupled_def, Lambda2Coupled_def, ← coupledInvHatGrad_def,
      show coupledInvHatGrad k N V₄ y₀ (0, y) = w from rfl, hw_eq,
      phi4CoupledFreeEnergy_zero_coupling, Lambda2Int_def, hatLambda2_def, Lambda2_def,
      invHatGrad_apply]
  exact ⟨V', hV'_open, ⟨hU'_mem, hy₀⟩, hV'_dom, hV'_sol, fun _ hq ↦ hq.2, hinv_cd, hint_cd,
    hderiv, hzero⟩

theorem contDiffAt_Lambda2IntCoupled_zero {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {y₀ : ParamSpace p}
    (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    ContDiffAt ℝ (k : ℕ) (Lambda2IntCoupled k N V₄ y₀) (0, y₀) := by
  obtain ⟨V', hV'_open, hV'_mem, _, _, _, _, hint_cd, _, _⟩ :=
    exists_open_nhd_Lambda2IntCoupled hk hN V₄ hy₀
  exact hint_cd.contDiffAt (hV'_open.mem_nhds hV'_mem)

theorem eventuallyEq_deriv_coupling_Lambda2IntCoupled {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {y₀ : ParamSpace p}
    (hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    ∀ᶠ y in 𝓝 y₀,
      deriv (fun t : ℝ ↦ Lambda2IntCoupled k N V₄ y₀ (t, y)) 0 =
        phi4Expect 0 (invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y)
          (phi4Quartic V₄) := by
  obtain ⟨V', hV'_open, hV'_mem, hV'_dom, _, _, _, _, hderiv, hzero⟩ :=
    exists_open_nhd_Lambda2IntCoupled hk hN V₄ hy₀
  have hev : ∀ᶠ y in 𝓝 y₀, ((0 : ℝ), y) ∈ V' :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (hV'_open.mem_nhds hV'_mem)
  filter_upwards [hev] with y hy
  have hw_eq := (hzero hy).1
  have hw_dom : (0, invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y) ∈
      coupledPosDomain k N V₄ := by rw [← hw_eq]; exact hV'_dom (0, y) hy
  have hW_diff : DifferentiableAt ℝ (phi4CoupledFreeEnergy k N V₄)
      (0, invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y) :=
    ((contDiffOn_phi4CoupledFreeEnergy k N V₄).contDiffAt
      ((isOpen_coupledPosDomain k N V₄).mem_nhds hw_dom)).differentiableAt
      (by exact_mod_cast (by omega : k ≠ 0))
  rw [hderiv (0, y) hy, hw_eq, ← deriv_slice_eq_fderiv hW_diff,
    deriv_coupling_phi4CoupledFreeEnergy_zero (by omega : 1 ≤ k) hN V₄
      ((mem_coupledPosDomain_iff k N V₄ _).mp hw_dom).1]

theorem exists_ball_and_nhd_Lambda2IntCoupled_eq {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {G₂ : SymMat p}
    (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    let y₀ : ParamSpace p := ((0 : FieldSpace p), G₂)
    let z₀ : ParamSpace p := invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y₀
    ∃ δ > 0, ∃ r > 0, ∃ W' : Set (ℝ × ParamSpace p),
      IsOpen W' ∧
      ((0 : ℝ), y₀) ∈ W' ∧
      Ioo (-δ) δ ×ˢ Metric.ball z₀ r ⊆ coupledPosDomain k N V₄ ∧
      (∀ ε ∈ Ioo (-δ) δ, ∀ z ∈ Metric.ball z₀ r, ∀ h ≠ 0,
        0 < fderiv ℝ (fun y ↦
          fderiv ℝ (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) y h) z h) ∧
      (∀ w ∈ Metric.ball z₀ r, (-w.1, w.2) ∈ Metric.ball z₀ r) ∧
      ContDiffOn ℝ (k : ℕ) (Lambda2IntCoupled k N V₄ y₀) W' ∧
      ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) (coupledInvHatGrad k N V₄ y₀) W' ∧
      (∀ q ∈ W', q.1 ∈ Ioo (-δ) δ ∧
        coupledInvHatGrad k N V₄ y₀ q ∈ Metric.ball z₀ r ∧
        (q.2.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) ∧
      (∀ q ∈ W', coupledInvHatGrad k N V₄ y₀ q =
        invHatGrad (fun w ↦ phi4CoupledFreeEnergy k N V₄ (q.1, w)) (Metric.ball z₀ r) q.2) ∧
      (∀ q ∈ W', Lambda2IntCoupled k N V₄ y₀ q =
        Lambda2Int (fun w ↦ phi4CoupledFreeEnergy k N V₄ (q.1, w)) (Metric.ball z₀ r) q.2) ∧
      (∀ q ∈ W', q.2.1 = 0 → (coupledInvHatGrad k N V₄ y₀ q).1 = 0) := by
  intro y₀ z₀
  have hy₀ : (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef := hG₂
  have hz₀_fst : z₀.1 = 0 := by
    have heq := (paramHatGrad_gaussian_surj hN y₀.1 y₀.2 hy₀).2
    change z₀ = _ at heq; rw [heq]; ext a; simp [y₀]
  obtain ⟨δ, hδ, r, hr, hsub, hconv⟩ :=
    exists_ball_strictConvex_coupled hk hN V₄ (anchor_mem_and_eq hN hy₀).1
  obtain ⟨V', hV'_open, hV'_mem, _, hV'_sol, hV'_pd, hinv_cd, hint_cd, _, _⟩ :=
    exists_open_nhd_Lambda2IntCoupled hk hN V₄ hy₀
  let W₀ := V' ∩ Prod.fst ⁻¹' Ioo (-δ) δ
  let W' := W₀ ∩ (coupledInvHatGrad k N V₄ y₀) ⁻¹' Metric.ball z₀ r
  have hW'_open : IsOpen W' :=
    ((hinv_cd.continuousOn).mono Set.inter_subset_left).isOpen_inter_preimage
      (hV'_open.inter (isOpen_Ioo.preimage continuous_fst)) Metric.isOpen_ball
  have hW'_sub_V' : W' ⊆ V' := Set.inter_subset_left.trans Set.inter_subset_left
  have hW'_mem : ((0 : ℝ), y₀) ∈ W' :=
    ⟨⟨hV'_mem, ⟨neg_lt_zero.mpr hδ, hδ⟩⟩, by
      rw [Set.mem_preimage, coupledInvHatGrad_apply_self hk hN V₄ hy₀]
      exact Metric.mem_ball_self hr⟩
  have hball_symm : ∀ w ∈ Metric.ball z₀ r, (-w.1, w.2) ∈ Metric.ball z₀ r := fun w hw ↦ by
    simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def, hz₀_fst, norm_neg] using hw
  have hW'_bounds : ∀ q ∈ W', q.1 ∈ Ioo (-δ) δ ∧
      coupledInvHatGrad k N V₄ y₀ q ∈ Metric.ball z₀ r ∧
      (q.2.2 : Matrix (Fin p) (Fin p) ℝ).PosDef := fun q hq ↦
    ⟨hq.1.2, hq.2, hV'_pd q (hW'_sub_V' hq)⟩
  have hW'_diffeo (ε : ℝ) (hε : ε ∈ Ioo (-δ) δ) :=
    paramGrad_diffeo Metric.isOpen_ball (convex_ball z₀ r) (n := 1) le_rfl
      (((contDiffOn_phi4CoupledFreeEnergy k N V₄).of_le (by exact_mod_cast hk)).comp
        ((contDiff_const (c := ε)).prodMk contDiff_id).contDiffOn fun _ hw ↦ hsub ⟨hε, hw⟩)
      (hconv ε hε)
  have hW'_inv : ∀ q ∈ W', coupledInvHatGrad k N V₄ y₀ q =
      invHatGrad (fun w ↦ phi4CoupledFreeEnergy k N V₄ (q.1, w)) (Metric.ball z₀ r) q.2 := by
    intro q hq
    rw [invHatGrad_apply, ← show paramGrad (fun w ↦ phi4CoupledFreeEnergy k N V₄ (q.1, w))
      (coupledInvHatGrad k N V₄ y₀ q) = alphaOfBeta q.2 from hV'_sol q (hW'_sub_V' hq)]
    exact ((hW'_diffeo q.1 hq.1.2).2.2.2.2.1 _ hq.2).symm
  have hW'_int : ∀ q ∈ W', Lambda2IntCoupled k N V₄ y₀ q =
      Lambda2Int (fun w ↦ phi4CoupledFreeEnergy k N V₄ (q.1, w)) (Metric.ball z₀ r) q.2 := by
    intro q hq
    rw [Lambda2IntCoupled_def, hatLambda2Coupled_def, Lambda2Coupled_def, ← coupledInvHatGrad_def,
      hW'_inv q hq, Lambda2Int_def, hatLambda2_def, Lambda2_def, invHatGrad_apply]
  have hW'_v1 : ∀ q ∈ W', q.2.1 = 0 → (coupledInvHatGrad k N V₄ y₀ q).1 = 0 := by
    intro q hq hq1
    let w := coupledInvHatGrad k N V₄ y₀ q
    have hgrad_neg : paramGrad (fun u ↦ phi4CoupledFreeEnergy k N V₄ (q.1, u)) (-w.1, w.2) =
        paramGrad (fun u ↦ phi4CoupledFreeEnergy k N V₄ (q.1, u)) w := by
      change coupledGradMap k N V₄ (q.1, (-w.1, w.2)) = coupledGradMap k N V₄ (q.1, w)
      rw [(coupledGradMap_v1_neg (by omega : 1 ≤ k) N V₄
        (hsub (Set.mk_mem_prod hq.1.2 hq.2))).2, hV'_sol q (hW'_sub_V' hq)]
      exact Prod.ext (by simp [hq1]) rfl
    have hfst : -w.1 = w.1 :=
      congrArg Prod.fst ((hW'_diffeo q.1 hq.1.2).1 (hball_symm w hq.2) hq.2 hgrad_neg)
    have h2 : (2 : ℝ) • w.1 = 0 := by
      rw [two_smul]; exact (congrArg (· + w.1) hfst.symm).trans (neg_add_cancel w.1)
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ⟨δ, hδ, r, hr, W', hW'_open, hW'_mem, hsub, hconv, hball_symm,
    hint_cd.mono hW'_sub_V', hinv_cd.mono hW'_sub_V', hW'_bounds, hW'_inv, hW'_int, hW'_v1⟩

end EnvelopeAndRegularity

end Papers.arxiv_2305_16050
