module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen H. Fukuda, Kosuke Okabe, "A
   second-order sequential optimality condition for nonlinear second-order cone programming
   problems", arXiv:2310.01971, https://arxiv.org/abs/2310.01971, DOI:
   https://doi.org/10.1007/s10589-025-00649-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.LorentzJordan
public import Papers.arxiv_2310_01971.LojasiewiczAndInequality
public import Papers.arxiv_2310_01971.PenaltyAndOptimality
public import Papers.arxiv_2310_01971.Problem
public import Papers.arxiv_2310_01971.SequentialOptimality

import PaperLib.Optimization.VariationalAnalysis.GeneralizedHessian
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Second-Order Necessity (Theorem 4.9) and WSONC Strength

Formalization of Sections 4.1–4.2 (`main.tex:1013-1156`) of Fukuda and Okabe (`arXiv:2310.01971`):

1. **Second-order necessity (Theorem 4.9, `main.tex:1013-1088`)**: every local minimizer of
   a $C^2$ SOCP satisfies CAKKT2 and AKKT2 unconditionally via Schur-complement parameters
   (`IsLocalMin.isCAKKT2`, `IsLocalMin.isAKKT2`), and with the paper's explicit
   `paperBoundaryGamma` and `paperBoundaryPhi` parameters under Assumption 4.6
   (`IsLocalMin.isCAKKT2_of_assumption`, `IsLocalMin.isAKKT2_of_assumption`).
2. **Strength under Robinson CQ and WCR (`main.tex:1094-1156`)**: AKKT2 and CAKKT2 imply WSONC
   under Robinson CQ and WCR (`IsAKKT2.isWSONC_of_hasRobinsonCQ_hasWCR`,
   `IsCAKKT2.isWSONC_of_hasRobinsonCQ_hasWCR`).

## Main declarations

In `Papers.arxiv_2310_01971.SocpProblem`:
- `IsLocalMin.isCAKKT2`, `IsLocalMin.isAKKT2`, `IsLocalMin.isCAKKT2_of_assumption`,
  `IsLocalMin.isAKKT2_of_assumption`.
- `IsAKKT2.isWSONC_of_hasRobinsonCQ_hasWCR`, `IsCAKKT2.isWSONC_of_hasRobinsonCQ_hasWCR`.

## Source correspondence

Anchored to `main.tex`:
- Section 4.1 (Theorem 4.9, lines 1013–1088): `IsLocalMin.isCAKKT2`, `IsLocalMin.isAKKT2`,
  `IsLocalMin.isCAKKT2_of_assumption`, `IsLocalMin.isAKKT2_of_assumption`.
- Section 4.2 (lines 1094–1156): `IsAKKT2.isWSONC_of_hasRobinsonCQ_hasWCR`,
  `IsCAKKT2.isWSONC_of_hasRobinsonCQ_hasWCR`.

## Formalization notes

None (`IsLocalMin.isCAKKT2` and `IsLocalMin.isAKKT2` establish Theorem 4.9 unconditionally
via Schur-complement parameters; `IsLocalMin.isCAKKT2_of_assumption` and
`IsLocalMin.isAKKT2_of_assumption` establish the exact paper-parameter version under
Assumption 4.6).
-/

public section

namespace Papers.arxiv_2310_01971

open Filter Set Matrix Optimization ProperCone VariationalAnalysis
open scoped Topology BigOperators InnerProductSpace Gradient Pointwise

namespace SocpProblem

private abbrev Vec (m : ℕ) := EuclideanSpace ℝ (Fin m)

private abbrev tailLp {m : ℕ} (v : Vec (m + 1)) : Vec m :=
  WithLp.toLp 2 (socTail v.ofLp)

private lemma tailLp_neg {m : ℕ} (v : Vec (m + 1)) : tailLp (-v) = -tailLp v := by ext j; rfl

private lemma continuous_tailLp {m : ℕ} : Continuous (tailLp (m := m)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ j.succ)

private lemma norm_tailLp_sq {m : ℕ} (v : Vec (m + 1)) :
    ‖tailLp v‖ ^ 2 = socTail v.ofLp ⬝ᵥ socTail v.ofLp := norm_toLp_socTail_sq v.ofLp

/-! ### 5. Second-Order Necessity (Theorem 4.9, `main.tex:1013-1088`) -/

section SecondOrderNecessity

variable {n p r : ℕ} {d : Fin r → ℕ}

private lemma unitTail_dot_self {m : ℕ} {g : Vec (m + 1)} (hr : ‖tailLp g‖ ≠ 0) :
    (‖tailLp g‖⁻¹ • socTail g.ofLp) ⬝ᵥ (‖tailLp g‖⁻¹ • socTail g.ofLp) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← norm_tailLp_sq g]
  field_simp [hr]

private lemma socTail_dot_eq_mul_unitTail {m : ℕ} {g u : Vec (m + 1)} (hr : ‖tailLp g‖ ≠ 0) :
    socTail g.ofLp ⬝ᵥ socTail u.ofLp =
      ‖tailLp g‖ * ((‖tailLp g‖⁻¹ • socTail g.ofLp) ⬝ᵥ socTail u.ofLp) := by
  have hg : socTail g.ofLp = ‖tailLp g‖ • (‖tailLp g‖⁻¹ • socTail g.ofLp) := by
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  conv_lhs => rw [hg, smul_dotProduct, smul_eq_mul]

private lemma hasStrictFDerivAt_clm_apply_sub_zero {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : E → (W →L[ℝ] E)} {G : E → W} {x₀ : E}
    (hA : ContDiffAt ℝ 1 A x₀) (hG : LocallyLipschitzAt G x₀) :
    HasStrictFDerivAt (fun x ↦ (A x - A x₀) (G x - G x₀)) (0 : E →L[ℝ] E) x₀ := by
  obtain ⟨KA, rA, hrA, hlipA⟩ := hA.locallyLipschitzAt.exists_ball_lipschitzOnWith
  obtain ⟨KG, rG, hrG, hlipG⟩ := hG.exists_ball_lipschitzOnWith
  let rad : ℝ := min rA rG; have hrad : 0 < rad := lt_min hrA hrG
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  let C : ℝ := 2 * ((KA : ℝ) + 1) * ((KG : ℝ) + 1); have hC : 0 < C := by positivity
  let δ : ℝ := min rad (c / C); have hδ : 0 < δ := lt_min hrad (div_pos hc hC)
  rw [Metric.eventually_nhds_iff]; refine ⟨δ, hδ, fun p hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hp
  have hp1_r : p.1 ∈ Metric.ball x₀ rad := Metric.mem_ball.mpr (hp.1.trans_le (min_le_left _ _))
  have hp2_r : p.2 ∈ Metric.ball x₀ rad := Metric.mem_ball.mpr (hp.2.trans_le (min_le_left _ _))
  have hsplit : (A p.1 - A x₀) (G p.1 - G x₀) - (A p.2 - A x₀) (G p.2 - G x₀) -
      (0 : E →L[ℝ] E) (p.1 - p.2) =
      (A p.1 - A p.2) (G p.1 - G x₀) + (A p.2 - A x₀) (G p.1 - G p.2) := by
    simp only [zero_apply, sub_zero, sub_apply, map_sub]; abel
  rw [hsplit]
  have hA12 : ‖A p.1 - A p.2‖ ≤ (KA : ℝ) * dist p.1 p.2 := by
    rw [← dist_eq_norm]
    exact hlipA.dist_le_mul p.1 (Metric.ball_subset_ball (min_le_left _ _) hp1_r) p.2
      (Metric.ball_subset_ball (min_le_left _ _) hp2_r)
  have hG1 : ‖G p.1 - G x₀‖ ≤ (KG : ℝ) * δ := by
    rw [← dist_eq_norm]
    exact (hlipG.dist_le_mul p.1 (Metric.ball_subset_ball (min_le_right _ _) hp1_r) x₀
      (Metric.mem_ball_self hrG)).trans (mul_le_mul_of_nonneg_left hp.1.le KG.coe_nonneg)
  have hA2 : ‖A p.2 - A x₀‖ ≤ (KA : ℝ) * δ := by
    rw [← dist_eq_norm]
    exact (hlipA.dist_le_mul p.2 (Metric.ball_subset_ball (min_le_left _ _) hp2_r) x₀
      (Metric.mem_ball_self hrA)).trans (mul_le_mul_of_nonneg_left hp.2.le KA.coe_nonneg)
  have hG12 : ‖G p.1 - G p.2‖ ≤ (KG : ℝ) * dist p.1 p.2 := by
    rw [← dist_eq_norm]
    exact hlipG.dist_le_mul p.1 (Metric.ball_subset_ball (min_le_right _ _) hp1_r) p.2
      (Metric.ball_subset_ball (min_le_right _ _) hp2_r)
  have hb1 : ‖(A p.1 - A p.2) (G p.1 - G x₀)‖ ≤ ((KA : ℝ) * dist p.1 p.2) * ((KG : ℝ) * δ) :=
    ((A p.1 - A p.2).le_opNorm _).trans (mul_le_mul hA12 hG1 (norm_nonneg _) (by positivity))
  have hb2 : ‖(A p.2 - A x₀) (G p.1 - G p.2)‖ ≤ ((KA : ℝ) * δ) * ((KG : ℝ) * dist p.1 p.2) :=
    ((A p.2 - A x₀).le_opNorm _).trans (mul_le_mul hA2 hG12 (norm_nonneg _) (by positivity))
  have hmul : (2 * (KA : ℝ) * (KG : ℝ)) * δ ≤ c :=
    (mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [KA.coe_nonneg, KG.coe_nonneg])
      hδ.le).trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq
        (mul_div_cancel₀ c hC.ne'))
  have hsum : ((KA : ℝ) * dist p.1 p.2) * ((KG : ℝ) * δ) +
      ((KA : ℝ) * δ) * ((KG : ℝ) * dist p.1 p.2) ≤ c * ‖p.1 - p.2‖ := by
    rw [dist_eq_norm]
    calc ((KA : ℝ) * ‖p.1 - p.2‖) * ((KG : ℝ) * δ) +
          ((KA : ℝ) * δ) * ((KG : ℝ) * ‖p.1 - p.2‖)
        = ((2 * (KA : ℝ) * (KG : ℝ)) * δ) * ‖p.1 - p.2‖ := by ring
      _ ≤ c * ‖p.1 - p.2‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans hsum)

private lemma clarkeJacobian_clm_apply_comp_subset {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E → (W →L[ℝ] E)} {Y : E → W} {H : W → W} {x₀ : E}
    (hA : ContDiffAt ℝ 1 A x₀) (hY : ContDiffAt ℝ 1 Y x₀) (hH : LipschitzWith 1 H) :
    LocallyLipschitzAt (fun x ↦ A x (H (Y x))) x₀ ∧
      clarkeJacobian (fun x ↦ A x (H (Y x))) x₀ ⊆
        {fderiv ℝ (fun z ↦ A z (H (Y x₀))) x₀ + (A x₀).comp (V.comp (fderiv ℝ Y x₀)) |
          V ∈ clarkeJacobian H (Y x₀)} := by
  let w₀ : W := H (Y x₀)
  have hHY : LocallyLipschitzAt (H ∘ Y) x₀ :=
    (hH.locallyLipschitzAt (Y x₀)).comp hY.locallyLipschitzAt
  let L : E → E := fun x ↦ A x₀ (H (Y x)) + (A x w₀ - A x₀ w₀)
  let R : E → E := fun x ↦ (A x - A x₀) (H (Y x) - w₀)
  have hdecomp : (fun x ↦ A x (H (Y x))) = fun x ↦ L x + R x := by
    funext x; dsimp only [L, R, w₀]; simp only [sub_apply, map_sub]; abel
  have hR : HasStrictFDerivAt R (0 : E →L[ℝ] E) x₀ := hasStrictFDerivAt_clm_apply_sub_zero hA hHY
  have hAw₀ : ContDiffAt ℝ 1 (fun z ↦ A z w₀ - A x₀ w₀) x₀ :=
    (((ContinuousLinearMap.apply ℝ E w₀).contDiff.contDiffAt).comp x₀ hA).sub contDiffAt_const
  have hL1 : LocallyLipschitzAt (fun x ↦ A x₀ (H (Y x))) x₀ :=
    ((A x₀).lipschitzWith.locallyLipschitzAt ((H ∘ Y) x₀)).comp hHY
  have hL : LocallyLipschitzAt L x₀ := hL1.add hAw₀.locallyLipschitzAt
  refine ⟨hdecomp ▸ hL.add hR.locallyLipschitzAt, ?_⟩
  rw [hdecomp, hR.clarkeJacobian_add_right hL]; rintro _ ⟨M, hM, rfl⟩; dsimp only; rw [add_zero]
  have hM' : M ∈ clarkeJacobian (fun x ↦ A x₀ (H (Y x)) + (A x w₀ - A x₀ w₀)) x₀ := hM
  rw [hAw₀.clarkeJacobian_add_right hL1] at hM'; obtain ⟨M₁, hM₁, rfl⟩ := hM'
  have hM₁' : M₁ ∈ clarkeJacobian ((A x₀) ∘ (H ∘ Y)) x₀ := hM₁
  rw [(A x₀).hasStrictFDerivAt.clarkeJacobian_comp hHY] at hM₁'; obtain ⟨B, hB, rfl⟩ := hM₁'
  obtain ⟨V, hV, rfl⟩ := hY.clarkeJacobian_comp_left (hH.locallyLipschitzAt (Y x₀)) hB
  refine ⟨V, hV, ?_⟩
  rw [show fderiv ℝ (fun z ↦ A z w₀ - A x₀ w₀) x₀ = fderiv ℝ (fun z ↦ A z w₀) x₀ from
    fderiv_sub_const _, add_comm]

private lemma fderiv_adjoint_apply_eq_hessian {m : ℕ} {G : Vec n → Vec m} (hG : ContDiff ℝ 2 G)
    (x₀ : Vec n) (w₀ : Vec m) :
    euclideanCLMToMatrix n n (fderiv ℝ (fun z ↦ (fderiv ℝ G z).adjoint w₀) x₀) =
      ∑ ℓ : Fin m, w₀ ℓ • Optimization.hessianMatrix (fun z ↦ G z ℓ) x₀ := by
  let ψ : Vec n → ℝ := fun z ↦ ⟪G z, w₀⟫_ℝ
  have hψ_comp : ψ = (innerSL ℝ w₀) ∘ G := by funext z; simp [ψ, real_inner_comm]
  have hψ_c2 : ContDiff ℝ 2 ψ := hψ_comp ▸ (innerSL ℝ w₀).contDiff.comp hG
  have hgrad_eq : (fun z ↦ (fderiv ℝ G z).adjoint w₀) = gradient ψ := by
    funext z; refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hψ_comp,
      ((innerSL ℝ w₀).hasFDerivAt.comp z (hG.differentiable (by decide) z).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hgrad_eq, euclideanCLMToMatrix_fderiv_gradient_eq_hessianMatrix
    (Eventually.of_forall fun z ↦ hψ_c2.differentiable (by decide) z)
    ((hψ_c2.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  have hψ_sum : ψ = fun z ↦ ∑ ℓ : Fin m, w₀ ℓ * G z ℓ := by
    funext z; simp [ψ, PiLp.inner_apply]
  have hGℓ : ∀ ℓ : Fin m, ContDiff ℝ 2 (fun z ↦ G z ℓ) := fun ℓ ↦ by
    have hc : (fun z ↦ G z ℓ) = (innerSL ℝ (EuclideanSpace.single ℓ (1 : ℝ))) ∘ G := by
      funext z; simp [real_inner_comm, EuclideanSpace.inner_single_right]
    rw [hc]; exact (innerSL ℝ (EuclideanSpace.single ℓ (1 : ℝ))).contDiff.comp hG
  have hfd1 : fderiv ℝ ψ = fun z ↦ ∑ ℓ : Fin m, w₀ ℓ • fderiv ℝ (fun y ↦ G y ℓ) z := by
    funext z; rw [hψ_sum]; exact (HasFDerivAt.fun_sum (u := Finset.univ) fun ℓ _ ↦
      ((hGℓ ℓ).differentiable (by decide) z).hasFDerivAt.const_mul (w₀ ℓ)).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ ψ) x₀ =
      ∑ ℓ : Fin m, w₀ ℓ • fderiv ℝ (fderiv ℝ (fun y ↦ G y ℓ)) x₀ := by
    rw [hfd1]; exact (HasFDerivAt.fun_sum (u := Finset.univ) fun ℓ _ ↦
      (((hGℓ ℓ).contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt.const_smul (w₀ ℓ)).fderiv
  ext a b; simp only [Optimization.hessianMatrix_apply, hfd2, sum_apply, smul_apply,
    Matrix.sum_apply, Matrix.smul_apply]

private lemma contDiff_adjoint_fderiv {m : ℕ} {G : Vec n → Vec m} (hG : ContDiff ℝ 2 G) :
    ContDiff ℝ 1 (fun z ↦ (fderiv ℝ G z).adjoint) :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Vec n)
    (F := Vec m)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (hG.fderiv_right (m := 1) (by norm_num))

private lemma fderiv_smoothPart_penalty_bound (P : SocpProblem n p r d) (hP : P.IsC2)
    (xStar x₀ : Vec n) (ρ : ℝ) :
    let G₀ : Vec n → Vec n := fun x ↦
      gradient P.obj x + ρ • (fderiv ℝ P.eqCon x).adjoint (P.eqCon x) +
        ‖x - xStar‖ ^ 2 • (x - xStar)
    ContDiff ℝ 1 G₀ ∧ ∀ dVec : Vec n,
      ⟪dVec, fderiv ℝ G₀ x₀ dVec⟫_ℝ ≤
        dVec.ofLp ⬝ᵥ ((Optimization.hessianMatrix P.obj x₀ +
          ∑ j : Fin p, (ρ • P.eqCon x₀) j •
            Optimization.hessianMatrix (fun z ↦ P.eqCon z j) x₀) *ᵥ dVec.ofLp) +
        3 * ‖x₀ - xStar‖ ^ 2 * ‖dVec‖ ^ 2 +
        ∑ j : Fin p, ρ * ((fderiv ℝ P.eqCon x₀ dVec).ofLp j) ^ 2 := by
  intro G₀
  let toDualInv : StrongDual ℝ (Vec n) →L[ℝ] Vec n :=
    (InnerProductSpace.toDual ℝ (Vec n)).symm.toLinearIsometry.toContinuousLinearMap
  have hgradObj_c1 : ContDiff ℝ 1 (gradient P.obj) :=
    (show gradient P.obj = toDualInv ∘ fderiv ℝ P.obj from funext fun _ ↦ rfl) ▸
      toDualInv.contDiff.comp (hP.1.fderiv_right (m := 1) (by norm_num))
  let A_eq : Vec n → (Vec p →L[ℝ] Vec n) := fun x ↦ (fderiv ℝ P.eqCon x).adjoint
  have hA_eq_c1 : ContDiff ℝ 1 A_eq := contDiff_adjoint_fderiv hP.2.1
  have hEqTerm_c1 : ContDiff ℝ 1 (fun x ↦ ρ • A_eq x (P.eqCon x)) :=
    (ContinuousLinearMap.lsmul ℝ ℝ ρ).contDiff.comp ((isBoundedBilinearMap_apply (𝕜 := ℝ)
      (E := Vec p) (F := Vec n)).contDiff.comp (hA_eq_c1.prodMk (hP.2.1.of_le (by norm_num))))
  let Q₄ : Vec n → Vec n := fun x ↦ ‖x - xStar‖ ^ 2 • (x - xStar)
  have hQ₄_eq : Q₄ = fun x ↦ ⟪x - xStar, x - xStar⟫_ℝ • (x - xStar) := by funext x; simp [Q₄]
  have hsub_c1 : ContDiff ℝ 1 (fun x : Vec n ↦ x - xStar) := contDiff_id.sub contDiff_const
  have hQ₄_c1 : ContDiff ℝ 1 Q₄ := hQ₄_eq ▸ (hsub_c1.inner ℝ hsub_c1).smul hsub_c1
  refine ⟨(hgradObj_c1.add hEqTerm_c1).add hQ₄_c1, fun dVec ↦ ?_⟩
  have hfd_obj : HasFDerivAt (gradient P.obj) (fderiv ℝ (gradient P.obj) x₀) x₀ :=
    (hgradObj_c1.differentiable one_ne_zero x₀).hasFDerivAt
  have hfd_eq_prod := ((hA_eq_c1.differentiable one_ne_zero x₀).hasFDerivAt).clm_apply
    ((hP.2.1.differentiable (by decide) x₀).hasFDerivAt)
  have hfd_q4 : HasFDerivAt Q₄
      ((2 • innerSL ℝ (x₀ - xStar)).smulRight (x₀ - xStar) +
        ‖x₀ - xStar‖ ^ 2 • ContinuousLinearMap.id ℝ (Vec n)) x₀ := by
    rw [hQ₄_eq]
    have hs : HasFDerivAt (fun x : Vec n ↦ x - xStar) (ContinuousLinearMap.id ℝ _) x₀ :=
      (hasFDerivAt_id x₀).sub_const xStar
    refine ((hs.inner ℝ hs).smul hs).congr_fderiv ?_
    ext v; simp [real_inner_comm (x₀ - xStar) v, inner_sub_left, two_mul, add_smul]; ring
  have hG₀_fd := ((hfd_obj.add (hfd_eq_prod.const_smul ρ)).add hfd_q4).fderiv
  change ⟪dVec, fderiv ℝ ((gradient P.obj + ρ • fun y ↦ A_eq y (P.eqCon y)) + Q₄) x₀ dVec⟫_ℝ ≤ _
  rw [hG₀_fd]; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_add_right, inner_smul_right,
    nsmul_eq_mul, Nat.cast_ofNat]
  have h1 : ⟪dVec, fderiv ℝ (gradient P.obj) x₀ dVec⟫_ℝ =
      dVec.ofLp ⬝ᵥ (Optimization.hessianMatrix P.obj x₀ *ᵥ dVec.ofLp) := by
    rw [inner_eq_dotProduct_mulVec_euclideanCLMToMatrix,
      euclideanCLMToMatrix_fderiv_gradient_eq_hessianMatrix
        (Eventually.of_forall fun z ↦ hP.1.differentiable (by decide) z)
        ((hP.1.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  have h2a : ρ * ⟪dVec, (fderiv ℝ A_eq x₀ dVec) (P.eqCon x₀)⟫_ℝ =
      dVec.ofLp ⬝ᵥ ((∑ j : Fin p, (ρ • P.eqCon x₀) j •
        Optimization.hessianMatrix (fun z ↦ P.eqCon z j) x₀) *ᵥ dVec.ofLp) := by
    have hfd_w : fderiv ℝ (fun z ↦ A_eq z (ρ • P.eqCon x₀)) x₀ dVec =
        ρ • (fderiv ℝ A_eq x₀ dVec) (P.eqCon x₀) := by
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ (Vec n) (ρ • P.eqCon x₀)) ∘ A_eq) x₀ dVec = _
      rw [(((ContinuousLinearMap.apply ℝ _ (ρ • P.eqCon x₀)).hasFDerivAt).comp x₀
        (hA_eq_c1.differentiable one_ne_zero x₀).hasFDerivAt).fderiv]; simp [map_smul]
    rw [← inner_smul_right, ← hfd_w, inner_eq_dotProduct_mulVec_euclideanCLMToMatrix,
      fderiv_adjoint_apply_eq_hessian hP.2.1 x₀ (ρ • P.eqCon x₀)]
  have h2b : ρ * ⟪dVec, A_eq x₀ (fderiv ℝ P.eqCon x₀ dVec)⟫_ℝ =
      ∑ j : Fin p, ρ * ((fderiv ℝ P.eqCon x₀ dVec).ofLp j) ^ 2 := by
    dsimp only [A_eq]; rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
      PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have h3 : 2 * ⟪x₀ - xStar, dVec⟫_ℝ * ⟪dVec, x₀ - xStar⟫_ℝ +
      ‖x₀ - xStar‖ ^ 2 * ⟪dVec, dVec⟫_ℝ ≤ 3 * ‖x₀ - xStar‖ ^ 2 * ‖dVec‖ ^ 2 := by
    have hcs : ⟪x₀ - xStar, dVec⟫_ℝ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 * ‖dVec‖ ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (x₀ - xStar) dVec) 2
      rwa [sq_abs, mul_pow] at h
    rw [sq] at hcs
    rw [real_inner_comm (x₀ - xStar) dVec, real_inner_self_eq_norm_sq]
    linarith
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [Matrix.add_mulVec, dotProduct_add]; linarith

private lemma clarkeJacobian_sum_smul_subset {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} (S : Finset ι) (ρ : ℝ) (Φ : ι → E → E) {x₀ : E}
    (hΦ : ∀ i ∈ S, LocallyLipschitzAt (Φ i) x₀) :
    LocallyLipschitzAt (fun x ↦ ∑ i ∈ S, ρ • Φ i x) x₀ ∧
      clarkeJacobian (fun x ↦ ∑ i ∈ S, ρ • Φ i x) x₀ ⊆
        {∑ i ∈ S, ρ • M i | (M : ι → E →L[ℝ] E) (_ : ∀ i ∈ S, M i ∈ clarkeJacobian (Φ i) x₀)} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨(hasStrictFDerivAt_const (0 : E) x₀).locallyLipschitzAt, ?_⟩
      rintro M hM; simp only [Finset.sum_empty] at hM
      rw [clarkeJacobian_const, Set.mem_singleton_iff] at hM; subst hM
      exact ⟨fun _ ↦ 0, fun _ hi ↦ absurd hi (Finset.notMem_empty _), by simp⟩
  | @insert a S ha ih =>
      obtain ⟨hS_lip, hS_sub⟩ := ih fun i hi ↦ hΦ i (Finset.mem_insert_of_mem hi)
      have ha_lip : LocallyLipschitzAt (ρ • Φ a) x₀ :=
        (hΦ a (Finset.mem_insert_self a S)).smul ρ
      have heq : (fun x ↦ ∑ i ∈ insert a S, ρ • Φ i x) =
          (ρ • Φ a) + fun x ↦ ∑ i ∈ S, ρ • Φ i x := by funext x; simp [Finset.sum_insert ha]
      refine ⟨heq ▸ ha_lip.add hS_lip, ?_⟩
      rw [heq]; intro T hT
      obtain ⟨A, hA, B, hB, rfl⟩ := ha_lip.clarkeJacobian_add_subset hS_lip hT
      rw [clarkeJacobian_smul (hΦ a (Finset.mem_insert_self a S)) ρ] at hA
      rcases hA with ⟨Ma, hMa, rfl⟩; rcases hS_sub hB with ⟨Ms, hMs, rfl⟩
      refine ⟨fun i ↦ if i = a then Ma else Ms i, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hiS
        · simpa using hMa
        · have hne : i ≠ a := fun h ↦ ha (h ▸ hiS); simpa [hne] using hMs i hiS
      · rw [Finset.sum_insert ha]; simp only [↓reduceIte]
        congr 1; refine Finset.sum_congr rfl fun i hiS ↦ ?_
        have hne : i ≠ a := fun h ↦ ha (h ▸ hiS); simp [hne]

private lemma exists_projSubdiff_bound_of_mem_clarkeHessian_penalty
    (P : SocpProblem n p r d) (hP : P.IsC2) (xStar x₀ : Vec n) (ρ : ℝ)
    {M : Vec n →L[ℝ] Vec n} (hM : M ∈ clarkeHessian (P.penaltyFunction xStar ρ) x₀) :
    ∃ V : (i : Fin r) → Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℝ,
      (∀ i, V i ∈ euclideanCLMToMatrix (d i + 1) (d i + 1) ''
        clarkeJacobian (euclideanLorentz (d i)).proj (-(P.socCon i x₀))) ∧
      ∀ dVec : Vec n,
        ⟪dVec, M dVec⟫_ℝ ≤
          dVec.ofLp ⬝ᵥ (P.lagrangianHessian x₀ (ρ • P.eqCon x₀)
            (fun i ↦ ρ • (euclideanLorentz (d i)).proj (-(P.socCon i x₀))) *ᵥ dVec.ofLp) +
          3 * ‖x₀ - xStar‖ ^ 2 * ‖dVec‖ ^ 2 +
          ∑ j : Fin p, ρ * ((fderiv ℝ P.eqCon x₀ dVec).ofLp j) ^ 2 +
          ∑ i : Fin r, ρ * ((fderiv ℝ (P.socCon i) x₀ dVec).ofLp ⬝ᵥ
            (V i *ᵥ (fderiv ℝ (P.socCon i) x₀ dVec).ofLp)) := by
  let G₀ : Vec n → Vec n := fun x ↦
    gradient P.obj x + ρ • (fderiv ℝ P.eqCon x).adjoint (P.eqCon x) + ‖x - xStar‖ ^ 2 • (x - xStar)
  let Φ : Fin r → Vec n → Vec n := fun i x ↦
    (fderiv ℝ (P.socCon i) x).adjoint ((euclideanLorentz (d i)).proj (-(P.socCon i x)))
  have hgrad_eq : gradient (P.penaltyFunction xStar ρ) =
      fun x ↦ (-(fun y ↦ ∑ i : Fin r, ρ • Φ i y)) x + G₀ x := by
    funext x; rw [(P.hasGradientAt_penaltyFunction hP xStar x ρ).gradient, P.lagrangianGrad_eq hP]
    simp only [G₀, Φ, Pi.neg_apply, map_smul]; abel
  obtain ⟨hG₀_c1, hG₀_quad⟩ := fderiv_smoothPart_penalty_bound P hP xStar x₀ ρ
  have hΦ_prop : ∀ i : Fin r, LocallyLipschitzAt (Φ i) x₀ ∧
      clarkeJacobian (Φ i) x₀ ⊆
        {fderiv ℝ (fun z ↦ (fderiv ℝ (P.socCon i) z).adjoint
            ((euclideanLorentz (d i)).proj (-(P.socCon i x₀)))) x₀ -
          (fderiv ℝ (P.socCon i) x₀).adjoint.comp (Vc.comp (fderiv ℝ (P.socCon i) x₀)) |
          Vc ∈ clarkeJacobian (euclideanLorentz (d i)).proj (-(P.socCon i x₀))} := fun i ↦ by
    obtain ⟨hlip, hsub⟩ := clarkeJacobian_clm_apply_comp_subset
      (contDiff_adjoint_fderiv (hP.2.2 i)).contDiffAt
      ((hP.2.2 i).neg.contDiffAt.of_le (by norm_num))
      (euclideanLorentz (d i)).lipschitzWith_one_proj
    refine ⟨hlip, hsub.trans ?_⟩
    rintro _ ⟨Vc, hVc, rfl⟩; refine ⟨Vc, hVc, ?_⟩
    change fderiv ℝ (fun z ↦ (fderiv ℝ (P.socCon i) z).adjoint
        ((euclideanLorentz (d i)).proj (-(P.socCon i x₀)))) x₀ -
      (fderiv ℝ (P.socCon i) x₀).adjoint.comp (Vc.comp (fderiv ℝ (P.socCon i) x₀)) =
      fderiv ℝ (fun z ↦ (fderiv ℝ (P.socCon i) z).adjoint
        ((euclideanLorentz (d i)).proj (-(P.socCon i x₀)))) x₀ +
      (fderiv ℝ (P.socCon i) x₀).adjoint.comp (Vc.comp (fderiv ℝ (-P.socCon i) x₀))
    rw [fderiv_neg]; ext v; simp [sub_eq_add_neg]
  obtain ⟨hSum_lip, hSum_sub⟩ :=
    clarkeJacobian_sum_smul_subset Finset.univ ρ Φ fun i _ ↦ (hΦ_prop i).1
  rw [clarkeHessian_def, hgrad_eq, hG₀_c1.contDiffAt.clarkeJacobian_add_right hSum_lip.neg] at hM
  obtain ⟨N, hN, rfl⟩ := hM; dsimp only; rw [clarkeJacobian_neg, Set.mem_neg] at hN
  obtain ⟨Ms, hMs, hN_eq⟩ := hSum_sub hN
  choose Vc hVc hMs_eq using fun i : Fin r ↦ (hΦ_prop i).2 (hMs i (Finset.mem_univ i))
  let ω₀ : (i : Fin r) → Vec (d i + 1) :=
    fun i ↦ ρ • (euclideanLorentz (d i)).proj (-(P.socCon i x₀))
  refine ⟨fun i ↦ euclideanCLMToMatrix (d i + 1) (d i + 1) (Vc i),
    fun i ↦ ⟨Vc i, hVc i, rfl⟩, fun dVec ↦ ?_⟩
  have hM_apply : (N + fderiv ℝ G₀ x₀) dVec =
      fderiv ℝ G₀ x₀ dVec - ∑ i : Fin r, ρ • Ms i dVec := by
    have hN_val : N = -(∑ i : Fin r, ρ • Ms i) := neg_eq_iff_eq_neg.mp hN_eq.symm
    rw [hN_val]; simp [sub_eq_add_neg, add_comm]
  rw [hM_apply, inner_sub_right, inner_sum]
  have h_each : ∀ i : Fin r, ⟪dVec, ρ • Ms i dVec⟫_ℝ =
      dVec.ofLp ⬝ᵥ ((∑ ℓ : Fin (d i + 1), ω₀ i ℓ •
        Optimization.hessianMatrix (fun z ↦ P.socCon i z ℓ) x₀) *ᵥ dVec.ofLp) -
      ρ * ((fderiv ℝ (P.socCon i) x₀ dVec).ofLp ⬝ᵥ
        (euclideanCLMToMatrix (d i + 1) (d i + 1) (Vc i) *ᵥ
          (fderiv ℝ (P.socCon i) x₀ dVec).ofLp)) := fun i ↦ by
    rw [← hMs_eq i, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      smul_sub, inner_sub_right, inner_smul_right, inner_smul_right]
    have hfd_w : fderiv ℝ (fun z ↦ (fderiv ℝ (P.socCon i) z).adjoint (ω₀ i)) x₀ dVec =
        ρ • fderiv ℝ (fun z ↦ (fderiv ℝ (P.socCon i) z).adjoint
          ((euclideanLorentz (d i)).proj (-(P.socCon i x₀)))) x₀ dVec := by
      have h1 := (((ContinuousLinearMap.apply ℝ _ (ω₀ i)).hasFDerivAt).comp x₀
        ((contDiff_adjoint_fderiv (hP.2.2 i)).differentiable one_ne_zero x₀).hasFDerivAt).fderiv
      have h2 := (((ContinuousLinearMap.apply ℝ _
          ((euclideanLorentz (d i)).proj (-(P.socCon i x₀)))).hasFDerivAt).comp x₀
        ((contDiff_adjoint_fderiv (hP.2.2 i)).differentiable one_ne_zero x₀).hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ _ (ω₀ i)) ∘
        fun z ↦ (fderiv ℝ (P.socCon i) z).adjoint) x₀ dVec =
        ρ • fderiv ℝ ((ContinuousLinearMap.apply ℝ _
          ((euclideanLorentz (d i)).proj (-(P.socCon i x₀)))) ∘
          fun z ↦ (fderiv ℝ (P.socCon i) z).adjoint) x₀ dVec
      rw [h1, h2]; simp only [ContinuousLinearMap.comp_apply, ω₀, map_smul, smul_apply,
        ContinuousLinearMap.apply_apply]
    rw [← inner_smul_right, ← hfd_w, inner_eq_dotProduct_mulVec_euclideanCLMToMatrix,
      fderiv_adjoint_apply_eq_hessian (hP.2.2 i) x₀ (ω₀ i),
      ContinuousLinearMap.adjoint_inner_right, inner_eq_dotProduct_mulVec_euclideanCLMToMatrix]
  simp_rw [h_each, Finset.sum_sub_distrib]
  have hL_hess : dVec.ofLp ⬝ᵥ (P.lagrangianHessian x₀ (ρ • P.eqCon x₀) ω₀ *ᵥ dVec.ofLp) =
      dVec.ofLp ⬝ᵥ ((Optimization.hessianMatrix P.obj x₀ +
        ∑ j : Fin p, (ρ • P.eqCon x₀) j •
          Optimization.hessianMatrix (fun z ↦ P.eqCon z j) x₀) *ᵥ dVec.ofLp) -
      ∑ i : Fin r, dVec.ofLp ⬝ᵥ ((∑ ℓ : Fin (d i + 1), ω₀ i ℓ •
        Optimization.hessianMatrix (fun z ↦ P.socCon i z ℓ) x₀) *ᵥ dVec.ofLp) := by
    rw [P.lagrangianHessian_eq hP, Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec,
      dotProduct_sum]
  linarith [hG₀_quad dVec]

private lemma locallyLipschitzAt_grad_penaltyFunction (P : SocpProblem n p r d) (hP : P.IsC2)
    (xStar x₀ : Vec n) (ρ : ℝ) : LocallyLipschitzAt (gradient (P.penaltyFunction xStar ρ)) x₀ := by
  let G₀ : Vec n → Vec n := fun x ↦
    gradient P.obj x + ρ • (fderiv ℝ P.eqCon x).adjoint (P.eqCon x) + ‖x - xStar‖ ^ 2 • (x - xStar)
  let Φ : Fin r → Vec n → Vec n := fun i x ↦
    (fderiv ℝ (P.socCon i) x).adjoint ((euclideanLorentz (d i)).proj (-(P.socCon i x)))
  have hgrad_eq : gradient (P.penaltyFunction xStar ρ) =
      fun x ↦ G₀ x + -(fun y ↦ ∑ i : Fin r, ρ • Φ i y) x := by
    funext x; rw [(P.hasGradientAt_penaltyFunction hP xStar x ρ).gradient, P.lagrangianGrad_eq hP]
    simp only [G₀, Φ, map_smul]; abel
  rw [hgrad_eq]
  refine (fderiv_smoothPart_penalty_bound P hP xStar x₀ ρ).1.contDiffAt
    |>.locallyLipschitzAt.add (clarkeJacobian_sum_smul_subset Finset.univ ρ Φ fun i _ ↦
      (clarkeJacobian_clm_apply_comp_subset
        (contDiff_adjoint_fderiv (hP.2.2 i)).contDiffAt
        ((hP.2.2 i).neg.contDiffAt.of_le (by norm_num))
        (euclideanLorentz (d i)).lipschitzWith_one_proj).1).1.neg

private lemma socBoundaryTilde_dot_lorentzSignature_sq {m : ℕ} (g u : Vec (m + 1)) :
    (socBoundaryTilde g.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ u.ofLp)) ^ 2 =
      (‖tailLp g‖ * u.ofLp 0 - socTail g.ofLp ⬝ᵥ socTail u.ofLp) ^ 2 := by
  rw [dotProduct_eq_head_add_socTail, socBoundaryTilde_zero, lorentzSignature_mulVec_zero,
    socTail_socBoundaryTilde, socTail_lorentzSignature_mulVec, dotProduct_neg, ← sub_eq_add_neg]

private lemma projSubdiff_schur_cone_bound {m : ℕ} {g : Vec (m + 1)} (hg0 : 0 < g 0)
    (hr : 0 < ‖tailLp g‖) {V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hV : V ∈ euclideanCLMToMatrix (m + 1) (m + 1) ''
      clarkeJacobian (euclideanLorentz m).proj (-g))
    {ρ φ : ℝ} (hρ : 0 ≤ ρ) (hφ : 0 < φ) (u : Vec (m + 1)) :
    let ω := ρ • (euclideanLorentz m).proj (-g)
    let γ := (ρ + (ω 0 / g 0) ^ 2 / φ) / (2 * ‖tailLp g‖ ^ 2)
    ρ * (u.ofLp ⬝ᵥ (V *ᵥ u.ofLp)) ≤
      -(ω 0 / g 0) * (u.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ u.ofLp)) +
        γ * (socBoundaryTilde g.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ u.ofLp)) ^ 2 +
        φ * ‖u‖ ^ 2 := by
  intro ω γ; set rVal := ‖tailLp g‖; have hr_ne : rVal ≠ 0 := hr.ne'
  set w₀ := rVal⁻¹ • socTail g.ofLp; set t := w₀ ⬝ᵥ socTail u.ofLp
  set s := socTail u.ofLp ⬝ᵥ socTail u.ofLp - t ^ 2; set c := ω 0 / g 0
  have ht_eq :
      (‖WithLp.toLp 2 (socTail g.ofLp)‖⁻¹ • socTail g.ofLp) ⬝ᵥ socTail u.ofLp = t := rfl
  have hs_nn : 0 ≤ s := by
    have hcs := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (WithLp.toLp 2 w₀) (tailLp u)) 2
    rw [show ⟪WithLp.toLp 2 w₀, tailLp u⟫_ℝ = t by
        simp [t, tailLp, PiLp.inner_apply, dotProduct, mul_comm],
      mul_pow, show ‖WithLp.toLp 2 w₀‖ ^ 2 = 1 by
        rw [PiLp.norm_sq_eq_of_L2]; simp_rw [Real.norm_eq_abs, sq_abs, sq]
        exact (unitTail_dot_self hr_ne : w₀ ⬝ᵥ w₀ = 1),
      norm_tailLp_sq u, one_mul, sq_abs] at hcs; linarith
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg hρ ((norm_nonneg _).trans
    (mem_euclideanLorentz_iff.mp ((euclideanLorentz m).proj_mem (-g))))) hg0.le
  have hV_bound : ρ * (u.ofLp ⬝ᵥ (V *ᵥ u.ofLp)) ≤ (ρ / 2) * (u.ofLp 0 - t) ^ 2 + c * s := by
    obtain ⟨V_clm, hV_mem, rfl⟩ := hV
    rcases lt_trichotomy rVal (g 0) with hrg | hrg | hgr
    · rw [clarkeJacobian_proj_neg_of_mem_interior_self
          (mem_interior_euclideanLorentz_iff.mpr hrg), Set.mem_singleton_iff] at hV_mem
      rw [hV_mem, map_zero, Matrix.zero_mulVec, dotProduct_zero, mul_zero]
      exact add_nonneg (by positivity) (mul_nonneg hc_nn hs_nn)
    · have hg_ne : g ≠ 0 := fun h0 ↦ by subst h0; exact hg0.false
      have hcl := clarkeJacobian_proj_neg_of_mem_boundaryPos
        (mem_boundaryPos_euclideanLorentz_iff.mpr ⟨hrg, hg_ne⟩)
      dsimp only at hcl; rw [hcl] at hV_mem; rcases hV_mem with ⟨α, hα, rfl⟩
      rw [map_smul, euclideanCLMToMatrix_lorentzProjJacobianCLM, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, dotProduct_lorentzProjJacobian_mulVec (-1)]
      simp only [neg_dotProduct, neg_sq, ht_eq, ← sub_eq_add_neg]
      have h1 : α * ((1 / 2 : ℝ) * (u.ofLp 0 - t) ^ 2 +
          ((1 - 1) / 2 : ℝ) * (socTail u.ofLp ⬝ᵥ socTail u.ofLp - t ^ 2)) ≤
          (1 / 2 : ℝ) * (u.ofLp 0 - t) ^ 2 := by nlinarith [hα.2, sq_nonneg (u.ofLp 0 - t)]
      linarith [mul_le_mul_of_nonneg_left h1 hρ, mul_nonneg hc_nn hs_nn]
    · have hg_ext : g ∈ ((euclideanLorentz m : Set _) ∪ -(euclideanLorentz m : Set _))ᶜ :=
        mem_exterior_euclideanLorentz_iff.mpr (by rwa [abs_of_pos hg0])
      have hcl := clarkeJacobian_proj_neg_of_mem_exterior hg_ext
      dsimp only at hcl; rw [hcl, Set.mem_singleton_iff] at hV_mem
      rw [hV_mem, euclideanCLMToMatrix_lorentzProjJacobianCLM,
        dotProduct_lorentzProjJacobian_mulVec (-(g 0 / rVal))]
      simp only [neg_dotProduct, neg_sq, ht_eq, ← sub_eq_add_neg]
      rw [mul_add, ← mul_assoc]
      have hc_eq : c = ρ * ((rVal - g 0) / 2) / g 0 := by
        have hp0 : ((euclideanLorentz m).proj (-g)) 0 = (rVal - g 0) / 2 := by
          rw [euclideanLorentz_proj_zero]
          change (if ‖tailLp (-g)‖ ≤ (-g) 0 then (-g) 0
            else if (-g) 0 ≤ -‖tailLp (-g)‖ then 0 else ((-g) 0 + ‖tailLp (-g)‖) / 2) = _
          rw [tailLp_neg, norm_neg, PiLp.neg_apply,
            ite_eq_right_iff.mpr (fun h ↦ by linarith [norm_nonneg (tailLp g)]),
            ite_eq_right_iff.mpr (fun h ↦ by dsimp only [rVal] at hgr; linarith)]; ring
        dsimp [c, ω]; rw [hp0]
      have hslope : (1 + -(g 0 / rVal)) / 2 ≤ ((rVal - g 0) / 2) / g 0 := by
        rw [show (1 + -(g 0 / rVal)) / 2 = ((rVal - g 0) / 2) / rVal by field_simp [hr_ne]; ring]
        exact div_le_div_of_nonneg_left (by linarith) hg0 hgr.le
      have hcoeff : ρ * ((1 + -(g 0 / rVal)) / 2) ≤ c := by
        rw [hc_eq]; exact (mul_le_mul_of_nonneg_left hslope hρ).trans_eq (by ring)
      linarith [mul_le_mul_of_nonneg_right hcoeff hs_nn]
  have hγ_term : γ * (socBoundaryTilde g.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ u.ofLp)) ^ 2 =
      ((ρ + c ^ 2 / φ) / 2) * (u.ofLp 0 - t) ^ 2 := by
    rw [socBoundaryTilde_dot_lorentzSignature_sq, socTail_dot_eq_mul_unitTail hr_ne,
      ← mul_sub, mul_pow]; dsimp [γ, c, rVal, w₀, t] at *; field_simp [hr_ne]
  have hlor_u : u.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ u.ofLp) = u.ofLp 0 ^ 2 - (t ^ 2 + s) := by
    rw [dotProduct_eq_head_add_socTail, lorentzSignature_mulVec_zero,
      socTail_lorentzSignature_mulVec, dotProduct_neg]; dsimp [s, t]; ring
  have hnorm_u : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + (t ^ 2 + s) := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    have hts : ∑ i : Fin m, ‖u.ofLp i.succ‖ ^ 2 = socTail u.ofLp ⬝ᵥ socTail u.ofLp := by
      simp [dotProduct, socTail_apply, Real.norm_eq_abs, sq]
    rw [hts]; simp only [Real.norm_eq_abs, sq_abs, s, t]; ring
  rw [hγ_term, hlor_u, hnorm_u]
  have hsq_id : -(ρ / 2 * (u.ofLp 0 - t) ^ 2 + c * s) +
      ((ρ + c ^ 2 / φ) / 2) * (u.ofLp 0 - t) ^ 2 -
      c * (u.ofLp 0 ^ 2 - (t ^ 2 + s)) + φ * (u.ofLp 0 ^ 2 + (t ^ 2 + s)) =
      (φ / 2) * ((u.ofLp 0 + t) - (c / φ) * (u.ofLp 0 - t)) ^ 2 +
        (φ / 2) * (u.ofLp 0 - t) ^ 2 + φ * s := by field_simp [hφ.ne']; ring
  linarith [show 0 ≤ (φ / 2) * ((u.ofLp 0 + t) - (c / φ) * (u.ofLp 0 - t)) ^ 2 +
    (φ / 2) * (u.ofLp 0 - t) ^ 2 + φ * s by positivity]

private lemma projSubdiff_paperParams_cone_bound {m : ℕ} {g : Vec (m + 1)} (hg0 : 0 < g 0)
    (hr : 0 < ‖tailLp g‖) (hhalf : g 0 / ‖tailLp g‖ ≠ 1 / 2)
    {V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hV : V ∈ euclideanCLMToMatrix (m + 1) (m + 1) ''
      clarkeJacobian (euclideanLorentz m).proj (-g))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (u : Vec (m + 1)) :
    let ω := ρ • (euclideanLorentz m).proj (-g)
    ρ * (u.ofLp ⬝ᵥ (V *ᵥ u.ofLp)) ≤
      -(ω 0 / g 0) * (u.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ u.ofLp)) +
        paperBoundaryGamma ρ g *
          (socBoundaryTilde g.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ u.ofLp)) ^ 2 +
        paperBoundaryPhi ρ g * ‖u‖ ^ 2 := by
  classical
  intro ω; set rVal := ‖tailLp g‖; have hr_ne : rVal ≠ 0 := hr.ne'
  have hproj_le : rVal ≤ g 0 → (euclideanLorentz m).proj (-g) = 0 := fun hle ↦ by
    rw [proj_eq_zero_iff, mem_polar_euclideanLorentz_iff]
    change ‖tailLp (-g)‖ ≤ -((-g) 0); rw [tailLp_neg, norm_neg, PiLp.neg_apply, neg_neg]
    exact hle
  rcases lt_trichotomy rVal (g 0) with hrg | hrg | hgr
  · have hg_int : g ∈ interior (euclideanLorentz m : Set _) :=
      mem_interior_euclideanLorentz_iff.mpr hrg
    obtain ⟨V_clm, hV_mem, rfl⟩ := hV
    rw [clarkeJacobian_proj_neg_of_mem_interior_self hg_int, Set.mem_singleton_iff] at hV_mem
    rw [hV_mem, map_zero, Matrix.zero_mulVec, dotProduct_zero, mul_zero,
      show ω 0 = 0 by simp [ω, hproj_le hrg.le],
      show paperBoundaryGamma ρ g = 0 by rw [paperBoundaryGamma_def]; simp [hg_int],
      show paperBoundaryPhi ρ g = 0 by rw [paperBoundaryPhi_def]; simp [interior_subset hg_int]]
    simp
  · have hg_ne : g ≠ 0 := fun h0 ↦ by subst h0; exact hg0.false
    have hg_bd := mem_boundaryPos_euclideanLorentz_iff.mpr ⟨hrg, hg_ne⟩
    have hγ_eq : paperBoundaryGamma ρ g = ρ / rVal ^ 2 := by
      rw [paperBoundaryGamma_def, ite_eq_right_iff.mpr (fun ha ↦ absurd ha
        (mem_boundaryPos_iff.mp hg_bd).2.2)]
      change ρ * g 0 / rVal ^ 3 = ρ / rVal ^ 2; rw [← hrg]; field_simp [hr_ne]
    obtain ⟨V_clm, hV_mem, rfl⟩ := hV
    have hcl := clarkeJacobian_proj_neg_of_mem_boundaryPos hg_bd
    dsimp only at hcl; rw [hcl] at hV_mem; rcases hV_mem with ⟨α, hα, rfl⟩
    set w₀ := rVal⁻¹ • socTail g.ofLp
    have hrVal_eq : ‖tailLp g‖ = rVal := rfl
    rw [show ω 0 = 0 by simp [ω, hproj_le hrg.le],
      show paperBoundaryPhi ρ g = 0 by
        rw [paperBoundaryPhi_def]; simp [(mem_boundaryPos_iff.mp hg_bd).1],
      hγ_eq, map_smul, euclideanCLMToMatrix_lorentzProjJacobianCLM, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, dotProduct_lorentzProjJacobian_mulVec (-1),
      socBoundaryTilde_dot_lorentzSignature_sq, socTail_dot_eq_mul_unitTail hr_ne,
      ← mul_sub, mul_pow]
    simp only [neg_dotProduct, neg_sq, hrVal_eq, ← sub_eq_add_neg]
    rw [sub_self, zero_div, zero_mul, add_zero, zero_div, neg_zero, zero_mul, zero_add,
      zero_mul, add_zero,
      show (ρ / rVal ^ 2) * (rVal ^ 2 * (u.ofLp 0 - w₀ ⬝ᵥ socTail u.ofLp) ^ 2) =
        ρ * (u.ofLp 0 - w₀ ⬝ᵥ socTail u.ofLp) ^ 2 by field_simp [hr_ne]]
    have h1 : α * ((1 / 2 : ℝ) * (u.ofLp 0 - w₀ ⬝ᵥ socTail u.ofLp) ^ 2) ≤
        1 * (u.ofLp 0 - w₀ ⬝ᵥ socTail u.ofLp) ^ 2 := by
      nlinarith [hα.2, sq_nonneg (u.ofLp 0 - w₀ ⬝ᵥ socTail u.ofLp)]
    linarith [mul_le_mul_of_nonneg_left h1 hρ]
  · have hg_ext : g ∈ ((euclideanLorentz m : Set _) ∪ -(euclideanLorentz m : Set _))ᶜ :=
      mem_exterior_euclideanLorentz_iff.mpr (by rwa [abs_of_pos hg0])
    have hγ_eq : paperBoundaryGamma ρ g =
        ρ * g 0 / ‖WithLp.toLp 2 (socTail g.ofLp)‖ ^ 3 := by
      rw [paperBoundaryGamma_def, ite_eq_right_iff.mpr (fun hm ↦
        absurd (interior_subset hm) fun h ↦ hg_ext (Or.inl h))]
    have hφ_eq : paperBoundaryPhi ρ g =
        ρ * (‖WithLp.toLp 2 (socTail g.ofLp)‖ - g 0) ^ 2 /
          (g 0 * ‖WithLp.toLp 2 (socTail g.ofLp)‖) := by
      rw [paperBoundaryPhi_def, ite_eq_right_iff.mpr (fun ha ↦ absurd ha hg_ext)]
    have hquad := dotProduct_akkt2_exterior_paperParams_nonneg hg_ext hg0 hhalf hV hρ u.ofLp
    dsimp only at hquad; rw [← hγ_eq, ← hφ_eq] at hquad
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      show u.ofLp ⬝ᵥ (Matrix.vecMulVec (Matrix.lorentzSignature m *ᵥ socBoundaryTilde g.ofLp)
          (Matrix.lorentzSignature m *ᵥ socBoundaryTilde g.ofLp) *ᵥ u.ofLp) =
        (socBoundaryTilde g.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ u.ofLp)) ^ 2 by
        rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
          dotProduct_comm u.ofLp, sq, ← Matrix.lorentzSignature_transpose m,
          Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
          Matrix.lorentzSignature_transpose],
      show u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 by
        rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]] at hquad
    linarith

private lemma eventually_activeSets_regular (P : SocpProblem n p r d) (hP : P.IsC2)
    {xStar : Vec n} {xSeq : ℕ → Vec n} (hx : Tendsto xSeq atTop (𝓝 xStar)) :
    (∀ᶠ k in atTop, ∀ i ∈ P.intActiveSet xStar,
        P.socCon i (xSeq k) ∈ interior (euclideanLorentz (d i) : Set _)) ∧
      (∀ᶠ k in atTop, ∀ i ∈ P.bdPosActiveSet xStar,
        0 < (P.socCon i (xSeq k)) 0 ∧ 0 < ‖tailLp (P.socCon i (xSeq k))‖ ∧
          (P.socCon i (xSeq k)) 0 / ‖tailLp (P.socCon i (xSeq k))‖ ≠ 1 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [Filter.eventually_all (ι := Fin r)]; intro i
    by_cases hi : i ∈ P.intActiveSet xStar
    · exact (P.eventually_mem_interior_of_mem_intActiveSet hx hi
        (hP.continuous_socCon i).continuousAt).mono fun _ hk _ ↦ hk
    · exact Eventually.of_forall fun _ h ↦ absurd h hi
  · rw [Filter.eventually_all (ι := Fin r)]; intro i
    by_cases hi : i ∈ P.bdPosActiveSet xStar
    · obtain ⟨_, hg0_pos, hr_pos, hstar_eq⟩ := P.pos_head_and_norm_tail_of_mem_bdPosActiveSet hi
      have htail_eq : ‖tailLp (P.socCon i xStar)‖ = P.socCon i xStar 0 := hstar_eq
      have hg_lim := ((hP.continuous_socCon i).tendsto xStar).comp hx
      have hratio : Tendsto (fun k ↦ P.socCon i (xSeq k) 0 /
          ‖tailLp (P.socCon i (xSeq k))‖) atTop (𝓝 1) := by
        have hd := (((PiLp.continuous_apply 2 _ 0).tendsto _).comp hg_lim).div
          ((continuous_norm.comp continuous_tailLp).tendsto _ |>.comp hg_lim) hr_pos.ne'
        dsimp only [Function.comp_apply] at hd
        rwa [htail_eq, div_self hg0_pos.ne'] at hd
      exact ((P.eventually_pos_of_mem_bdPosActiveSet hx hi
        (hP.continuous_socCon i).continuousAt).and
        (hratio.eventually (isOpen_ne.mem_nhds (by norm_num)))).mono fun _ ⟨⟨h1, h2⟩, h3⟩ _ ↦
        ⟨h1, h2, h3⟩
    · exact Eventually.of_forall fun _ h ↦ absurd h hi

private lemma sum_cone_projSubdiff_bound (P : SocpProblem n p r d)
    {xStar x : Vec n} (hxStar : P.IsFeasible xStar) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {ω : (i : Fin r) → Vec (d i + 1)}
    {V : (i : Fin r) → Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℝ}
    (hV : ∀ i, V i ∈ euclideanCLMToMatrix (d i + 1) (d i + 1) ''
      clarkeJacobian (euclideanLorentz (d i)).proj (-(P.socCon i x)))
    (hInt : ∀ i ∈ P.intActiveSet xStar, P.socCon i x ∈ interior (euclideanLorentz (d i) : Set _))
    {θ γ φ : Fin r → ℝ} (hθ : ∀ i ∈ P.zeroActiveSet xStar, θ i = ρ)
    (hφ_nn : ∀ i ∈ P.bdPosActiveSet xStar, 0 ≤ φ i)
    (hB : ∀ i ∈ P.bdPosActiveSet xStar, ∀ u : Vec (d i + 1),
      ρ * (u.ofLp ⬝ᵥ (V i *ᵥ u.ofLp)) ≤
        -(ω i 0 / P.socCon i x 0) * (u.ofLp ⬝ᵥ (Matrix.lorentzSignature (d i) *ᵥ u.ofLp)) +
          γ i * (socBoundaryTilde (P.socCon i x).ofLp ⬝ᵥ
            (Matrix.lorentzSignature (d i) *ᵥ u.ofLp)) ^ 2 + φ i * ‖u‖ ^ 2)
    [DecidablePred (· ∈ P.zeroActiveSet xStar)] [DecidablePred (· ∈ P.bdPosActiveSet xStar)]
    (dVec : Vec n) :
    ∑ i : Fin r, ρ * ((fderiv ℝ (P.socCon i) x dVec).ofLp ⬝ᵥ
        (V i *ᵥ (fderiv ℝ (P.socCon i) x dVec).ofLp)) ≤
      dVec.ofLp ⬝ᵥ (P.sigmaTermAt xStar x ω *ᵥ dVec.ofLp) +
        ∑ i : Fin r, (if i ∈ P.zeroActiveSet xStar then θ i else 0) *
          ‖fderiv ℝ (P.socCon i) x dVec‖ ^ 2 +
        ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar then γ i else 0) *
          (socBoundaryTilde (P.socCon i x).ofLp ⬝ᵥ
            (Matrix.lorentzSignature (d i) *ᵥ (fderiv ℝ (P.socCon i) x dVec).ofLp)) ^ 2 +
        (∑ i : Fin r,
          if i ∈ P.bdPosActiveSet xStar then φ i * ‖fderiv ℝ (P.socCon i) x‖ ^ 2 else 0) *
          ‖dVec‖ ^ 2 := by
  rw [P.sigmaTermAt_eq, Matrix.neg_mulVec, dotProduct_neg, Matrix.sum_mulVec, dotProduct_sum,
    ← Finset.sum_neg_distrib, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set uVec := fderiv ℝ (P.socCon i) x dVec
  rcases P.mem_activeSets_of_isFeasible hxStar i with hi0 | hiB | hiI
  · have hiB : i ∉ P.bdPosActiveSet xStar :=
      Set.disjoint_left.mp (P.zeroActiveSet_disjoint_bdPosActiveSet xStar) hi0
    simp only [hi0, hiB, ↓reduceIte, zero_mul, add_zero, zero_add, Matrix.zero_mulVec,
      dotProduct_zero, neg_zero, hθ i hi0]
    obtain ⟨V_clm, hV_clm, hV_eq⟩ := hV i
    have hle := (inner_nonneg_and_le_norm_sq_of_mem_clarkeJacobian_proj hV_clm uVec).2
    rw [show ⟪uVec, V_clm uVec⟫_ℝ = uVec.ofLp ⬝ᵥ (V i *ᵥ uVec.ofLp) by
      have hV_mul : (V_clm uVec).ofLp = V i *ᵥ uVec.ofLp := by
        rw [← hV_eq, ← ofLp_euclideanCLMToMatrix_symm_apply, LinearEquiv.symm_apply_apply]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm,
        hV_mul]] at hle
    exact mul_le_mul_of_nonneg_left hle hρ
  · have hi0 : i ∉ P.zeroActiveSet xStar :=
      Set.disjoint_right.mp (P.zeroActiveSet_disjoint_bdPosActiveSet xStar) hiB
    simp only [hi0, hiB, ↓reduceIte, zero_mul, add_zero]
    have hsig_i : -(dVec.ofLp ⬝ᵥ (((ω i 0 / P.socCon i x 0) •
        ((jacobianMatrix (P.socCon i) x)ᵀ * Matrix.lorentzSignature (d i) *
          jacobianMatrix (P.socCon i) x)) *ᵥ dVec.ofLp)) =
        -(ω i 0 / P.socCon i x 0) *
          (uVec.ofLp ⬝ᵥ (Matrix.lorentzSignature (d i) *ᵥ uVec.ofLp)) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, jacobianMatrix_mulVec (P.socCon i) x dVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        jacobianMatrix_mulVec (P.socCon i) x dVec]
      change -((ω i 0 / P.socCon i x 0) *
        (uVec.ofLp ⬝ᵥ (Matrix.lorentzSignature (d i) *ᵥ uVec.ofLp))) = _; ring
    have h1 := pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ (P.socCon i) x).le_opNorm dVec) 2
    rw [mul_pow] at h1
    have hnorm_u : φ i * ‖uVec‖ ^ 2 ≤ φ i * ‖fderiv ℝ (P.socCon i) x‖ ^ 2 * ‖dVec‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left h1 (hφ_nn i hiB)).trans_eq (mul_assoc _ _ _).symm
    rw [hsig_i]; linarith [hB i hiB uVec]
  · have hi0 : i ∉ P.zeroActiveSet xStar :=
      Set.disjoint_right.mp (P.zeroActiveSet_disjoint_intActiveSet xStar) hiI
    have hiB : i ∉ P.bdPosActiveSet xStar :=
      Set.disjoint_right.mp (P.bdPosActiveSet_disjoint_intActiveSet xStar) hiI
    simp only [hi0, hiB, ↓reduceIte, zero_mul, add_zero, Matrix.zero_mulVec, dotProduct_zero,
      neg_zero]
    obtain ⟨V_clm, hV_clm, hV_eq⟩ := hV i
    have hcl := clarkeJacobian_proj_neg_of_mem_interior_self (hInt i hiI)
    rw [hcl, Set.mem_singleton_iff] at hV_clm
    rw [hV_clm, map_zero] at hV_eq
    rw [← hV_eq, Matrix.zero_mulVec, dotProduct_zero, mul_zero]

private lemma exists_penalty_akkt2_step (P : SocpProblem n p r d) (hP : P.IsC2)
    {xStar : Vec n} (hxStar : P.IsLocalMin xStar) [DecidablePred (· ∈ P.bdPosActiveSet xStar)]
    {ρSeq : ℕ → ℝ} (hρ_lim : Tendsto ρSeq atTop atTop) (hρ_pos : ∀ᶠ k in atTop, 0 < ρSeq k) :
    ∃ xSeq : ℕ → Vec n, Tendsto xSeq atTop (𝓝 xStar) ∧
      (∀ᶠ k in atTop, _root_.IsLocalMin (P.penaltyFunction xStar (ρSeq k)) (xSeq k)) ∧
      let μSeq : ℕ → Vec p := fun k ↦ ρSeq k • P.eqCon (xSeq k)
      let ωSeq : ℕ → (i : Fin r) → Vec (d i + 1) :=
        fun k i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))
      P.IsCAKKTSeqAt xStar xSeq μSeq ωSeq ∧
      ∀ (γSeq φSeq : ℕ → Fin r → ℝ) (δ₀Seq : ℕ → ℝ),
        (∀ᶠ k in atTop, ∀ i ∈ P.bdPosActiveSet xStar, 0 ≤ φSeq k i) →
        (∀ᶠ k in atTop, ∀ i ∈ P.bdPosActiveSet xStar,
          0 < (P.socCon i (xSeq k)) 0 → 0 < ‖tailLp (P.socCon i (xSeq k))‖ →
          (P.socCon i (xSeq k)) 0 / ‖tailLp (P.socCon i (xSeq k))‖ ≠ 1 / 2 →
          ∀ {V : Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℝ},
            V ∈ euclideanCLMToMatrix (d i + 1) (d i + 1) ''
              clarkeJacobian (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k))) →
            ∀ u : Vec (d i + 1),
              ρSeq k * (u.ofLp ⬝ᵥ (V *ᵥ u.ofLp)) ≤
                -(ωSeq k i 0 / P.socCon i (xSeq k) 0) *
                  (u.ofLp ⬝ᵥ (Matrix.lorentzSignature (d i) *ᵥ u.ofLp)) +
                γSeq k i * (socBoundaryTilde (P.socCon i (xSeq k)).ofLp ⬝ᵥ
                  (Matrix.lorentzSignature (d i) *ᵥ u.ofLp)) ^ 2 + φSeq k i * ‖u‖ ^ 2) →
        (∀ᶠ k in atTop, (∑ i : Fin r,
          if i ∈ P.bdPosActiveSet xStar then
            φSeq k i * ‖fderiv ℝ (P.socCon i) (xSeq k)‖ ^ 2
          else 0) ≤ δ₀Seq k) →
        ∀ᶠ k in atTop, ∀ dVec : Vec n,
          0 ≤ dVec.ofLp ⬝ᵥ (P.akkt2Matrix xStar (xSeq k) (μSeq k) (ωSeq k)
            (fun _ ↦ ρSeq k) (fun _ ↦ ρSeq k) (γSeq k)
            (δ₀Seq k + 3 * ‖xSeq k - xStar‖ ^ 2) *ᵥ dVec.ofLp) := by
  classical
  obtain ⟨xSeq, hxSeq, hloc, _, hCAKKTSeq, _, _, _⟩ :=
    P.exists_isLocalMin_penalty_and_isCAKKT_isAKKT hP hxStar hρ_lim hρ_pos
  obtain ⟨hInt_ev, hBd_ev⟩ := eventually_activeSets_regular P hP hxSeq
  refine ⟨xSeq, hxSeq, hloc, hCAKKTSeq, fun γSeq φSeq δ₀Seq hφ_nn hB hδ₀ ↦ ?_⟩
  filter_upwards [hloc, hρ_pos, hInt_ev, hBd_ev, hφ_nn, hB, hδ₀] with
    k hkmin hkρ hkInt hkBd hkφ hkB hkδ₀ dVec
  obtain ⟨_, hcl⟩ := exists_mem_clarkeHessian_inner_nonneg_of_isLocalMin hkmin
    (Eventually.of_forall fun y ↦
      (P.hasGradientAt_penaltyFunction hP xStar y (ρSeq k)).hasFDerivAt.differentiableAt)
    (locallyLipschitzAt_grad_penaltyFunction P hP xStar (xSeq k) (ρSeq k))
  obtain ⟨M, hM_mem, hM_pos⟩ := hcl dVec
  obtain ⟨V, hV, hM_le⟩ :=
    exists_projSubdiff_bound_of_mem_clarkeHessian_penalty P hP xStar (xSeq k) (ρSeq k) hM_mem
  have hcone_sum := sum_cone_projSubdiff_bound P hxStar.1 hkρ.le hV hkInt (fun _ _ ↦ rfl) hkφ
    (fun i hiB uVec ↦ let ⟨hg0, hr, hhalf⟩ := hkBd i hiB
      hkB i hiB hg0 hr hhalf (hV i) uVec) dVec
  rw [P.dotProduct_akkt2Matrix_mulVec xStar (xSeq k) (ρSeq k • P.eqCon (xSeq k))
    (fun i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k))))
    (fun _ ↦ ρSeq k) (fun _ ↦ ρSeq k) (γSeq k) (δ₀Seq k + 3 * ‖xSeq k - xStar‖ ^ 2) dVec]
  have hM_bound := hM_le dVec
  have hδ_mul : (∑ i : Fin r, if i ∈ P.bdPosActiveSet xStar then
      φSeq k i * ‖fderiv ℝ (P.socCon i) (xSeq k)‖ ^ 2 else 0) * ‖dVec‖ ^ 2 ≤
      δ₀Seq k * ‖dVec‖ ^ 2 := mul_le_mul_of_nonneg_right hkδ₀ (sq_nonneg _)
  linarith

/-- **Main second-order necessity theorem (Theorem 4.9, `main.tex:1013-1088`) — unconditional
CAKKT2 version**: every local minimizer `xStar` of a $C^2$ SOCP satisfies `IsCAKKT2` without
requiring constraint qualifications or Assumption 4.6. -/
theorem IsLocalMin.isCAKKT2 {P : SocpProblem n p r d} (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsLocalMin xStar) :
    P.IsCAKKT2 xStar := by
  classical
  rw [isCAKKT2_iff]
  let ρSeq : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hρ_lim : Tendsto ρSeq atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hρ_pos : ∀ k, 0 < ρSeq k := fun k ↦ by dsimp [ρSeq]; positivity
  obtain ⟨xSeq, hxSeq, _, hCAKKTSeq, hstep⟩ :=
    exists_penalty_akkt2_step P hP hxStar hρ_lim (Eventually.of_forall hρ_pos)
  let φSeq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hφ_pos : ∀ k, 0 < φSeq k := fun k ↦ by dsimp [φSeq]; positivity
  let γSeq : ℕ → Fin r → ℝ := fun k i ↦
    (ρSeq k + ((ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))) 0 /
      P.socCon i (xSeq k) 0) ^ 2 / φSeq k) / (2 * ‖tailLp (P.socCon i (xSeq k))‖ ^ 2)
  let δ₀Seq : ℕ → ℝ := fun k ↦ ∑ i : Fin r,
    if i ∈ P.bdPosActiveSet xStar then φSeq k * ‖fderiv ℝ (P.socCon i) (xSeq k)‖ ^ 2 else 0
  have hδ₀_lim : Tendsto δ₀Seq atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _ : Fin r, 0 from Finset.sum_const_zero.symm]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    by_cases hi : i ∈ P.bdPosActiveSet xStar
    · simp only [hi, ↓reduceIte]
      have hφ_lim : Tendsto φSeq atTop (𝓝 0) := by
        simpa [φSeq, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hdf_lim : Tendsto (fun k ↦ ‖fderiv ℝ (P.socCon i) (xSeq k)‖ ^ 2) atTop
          (𝓝 (‖fderiv ℝ (P.socCon i) xStar‖ ^ 2)) :=
        ((((hP.2.2 i).continuous_fderiv (by norm_num)).norm.pow 2).tendsto xStar).comp hxSeq
      simpa only [zero_mul] using hφ_lim.mul hdf_lim
    · simp [hi]
  refine ⟨hxStar.1, xSeq, fun k ↦ ρSeq k • P.eqCon (xSeq k),
    fun k i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k))), hCAKKTSeq,
    fun k _ ↦ ρSeq k, fun k _ ↦ ρSeq k, γSeq, fun k ↦ δ₀Seq k + 3 * ‖xSeq k - xStar‖ ^ 2,
    fun k ↦ add_nonneg (Finset.sum_nonneg fun i _ ↦ by
      by_cases hi : i ∈ P.bdPosActiveSet xStar
      · simp only [hi, ↓reduceIte]; positivity
      · simp only [hi, ↓reduceIte]; exact le_rfl) (by positivity),
    by simpa using hδ₀_lim.add (((tendsto_sub_nhds_zero_iff.mpr hxSeq).norm.pow 2).const_mul 3),
    hstep γSeq (fun k _ ↦ φSeq k) δ₀Seq (Eventually.of_forall fun k _ _ ↦ (hφ_pos k).le)
      (Eventually.of_forall fun k _ _ hg0 hr _ _ hV u ↦
        projSubdiff_schur_cone_bound hg0 hr hV (hρ_pos k).le (hφ_pos k) u)
      (Eventually.of_forall fun _ ↦ le_rfl)⟩

/-- **Main second-order necessity theorem (Theorem 4.9, `main.tex:1013-1088`) — unconditional
AKKT2 version**: every local minimizer `xStar` of a $C^2$ SOCP satisfies `IsAKKT2`. -/
theorem IsLocalMin.isAKKT2 {P : SocpProblem n p r d} (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsLocalMin xStar) :
    P.IsAKKT2 xStar :=
  (hxStar.isCAKKT2 hP).isAKKT2 hP

/-- **Paper-parameter second-order necessity (Theorem 4.9 under Assumption 4.6,
`main.tex:1013-1088`) — CAKKT2 version**: under `HasLojasiewiczOrBoundedBoundaryMult` along
penalty minimizers `xSeq → xStar` for `ρSeq → ∞`, `xStar` satisfies `IsCAKKT2` using the paper's
explicit `paperBoundaryGamma` and `paperBoundaryPhi` parameters. -/
theorem IsLocalMin.isCAKKT2_of_assumption {P : SocpProblem n p r d} (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsLocalMin xStar)
    {ρSeq : ℕ → ℝ} (hρ_lim : Tendsto ρSeq atTop atTop) (hρ_pos : ∀ᶠ k in atTop, 0 < ρSeq k)
    (hAssum : ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n), Tendsto xSeq atTop (𝓝 xStar) →
      (∀ᶠ k in atTop, _root_.IsLocalMin (P.penaltyFunction xStar (ρSeq k)) (xSeq k)) →
      P.HasLojasiewiczOrBoundedBoundaryMult xStar ρSeq xSeq) :
    P.IsCAKKT2 xStar := by
  classical
  rw [isCAKKT2_iff]
  obtain ⟨xSeq, hxSeq, hloc, hCAKKTSeq, hstep⟩ :=
    exists_penalty_akkt2_step P hP hxStar hρ_lim hρ_pos
  have hV_ex : ∀ (k : ℕ) (i : Fin r), ∃ V, V ∈ euclideanCLMToMatrix (d i + 1) (d i + 1) ''
      clarkeJacobian (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k))) := fun k i ↦ by
    obtain ⟨Vc, hVc⟩ := ((euclideanLorentz (d i)).lipschitzWith_one_proj.locallyLipschitzAt
      (-(P.socCon i (xSeq k)))).nonempty_clarkeJacobian
    exact ⟨euclideanCLMToMatrix (d i + 1) (d i + 1) Vc, Vc, hVc, rfl⟩
  choose V₀ hV₀ using hV_ex
  obtain ⟨_, _, δ₁Seq, _, _, hδ₁, _, hδ₁_lim, _⟩ :=
    P.exists_secondOrder_paperParams_of_assumption hP hxStar.1 hxSeq hρ_pos
      hCAKKTSeq.2.2.1 (hAssum xSeq hxSeq hloc) (VSeq := V₀) (Eventually.of_forall hV₀)
  let δ₀Seq : ℕ → ℝ := fun k ↦ ∑ i : Fin r,
    if i ∈ P.bdPosActiveSet xStar then
      paperBoundaryPhi (ρSeq k) (P.socCon i (xSeq k)) * ‖fderiv ℝ (P.socCon i) (xSeq k)‖ ^ 2
    else 0
  have hδ₀_eq : δ₀Seq = δ₁Seq := funext fun k ↦ (hδ₁ k).symm
  have hmax_lim : Tendsto (fun k ↦ max (δ₀Seq k) 0) atTop (𝓝 0) := by
    rw [hδ₀_eq]; simpa only [max_self] using hδ₁_lim.max (tendsto_const_nhds (x := (0 : ℝ)))
  refine ⟨hxStar.1, xSeq, fun k ↦ ρSeq k • P.eqCon (xSeq k),
    fun k i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k))), hCAKKTSeq,
    fun k _ ↦ ρSeq k, fun k _ ↦ ρSeq k,
    fun k i ↦ paperBoundaryGamma (ρSeq k) (P.socCon i (xSeq k)),
    fun k ↦ max (δ₀Seq k) 0 + 3 * ‖xSeq k - xStar‖ ^ 2,
    fun k ↦ add_nonneg (le_max_right _ _) (by positivity),
    by simpa using hmax_lim.add (((tendsto_sub_nhds_zero_iff.mpr hxSeq).norm.pow 2).const_mul 3),
    hstep (fun k i ↦ paperBoundaryGamma (ρSeq k) (P.socCon i (xSeq k)))
      (fun k i ↦ paperBoundaryPhi (ρSeq k) (P.socCon i (xSeq k))) (fun k ↦ max (δ₀Seq k) 0)
      ((hρ_pos.and (eventually_activeSets_regular P hP hxSeq).2).mono
        fun k ⟨hkρ, hkB⟩ i hi ↦ by
          obtain ⟨hg0, hr, _⟩ := hkB i hi; rw [paperBoundaryPhi_def]; split_ifs
          · exact le_rfl
          · exact div_nonneg (mul_nonneg hkρ.le (sq_nonneg _)) (mul_nonneg hg0.le hr.le))
      (hρ_pos.mono fun k hkρ i _ hg0 hr hhalf _ hV u ↦
        projSubdiff_paperParams_cone_bound hg0 hr hhalf hV hkρ.le u)
      (Eventually.of_forall fun k ↦ le_max_left _ 0)⟩

/-- **Paper-parameter second-order necessity (Theorem 4.9 under Assumption 4.6,
`main.tex:1013-1088`) — AKKT2 version**. -/
theorem IsLocalMin.isAKKT2_of_assumption {P : SocpProblem n p r d} (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsLocalMin xStar)
    {ρSeq : ℕ → ℝ} (hρ_lim : Tendsto ρSeq atTop atTop) (hρ_pos : ∀ᶠ k in atTop, 0 < ρSeq k)
    (hAssum : ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n), Tendsto xSeq atTop (𝓝 xStar) →
      (∀ᶠ k in atTop, _root_.IsLocalMin (P.penaltyFunction xStar (ρSeq k)) (xSeq k)) →
      P.HasLojasiewiczOrBoundedBoundaryMult xStar ρSeq xSeq) :
    P.IsAKKT2 xStar :=
  (hxStar.isCAKKT2_of_assumption hP hρ_lim hρ_pos hAssum).isAKKT2 hP

end SecondOrderNecessity

/-! ### 6. WSONC Strength under Robinson CQ and WCR (`main.tex:1094-1156`) -/

section WSONCStrength

variable {n p r : ℕ} {d : Fin r → ℕ}

/-- **Strength of AKKT2 (`main.tex:1094-1154`)**: any AKKT2 point `xStar` satisfying Robinson CQ and
Weak Constant Rank (WCR) satisfies WSONC with some KKT multipliers `(μStar, ωStar)`. -/
theorem IsAKKT2.isWSONC_of_hasRobinsonCQ_hasWCR {P : SocpProblem n p r d} (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} (hakkt2 : P.IsAKKT2 xStar)
    (hrcq : P.HasRobinsonCQ xStar) (hwcr : P.HasWCR xStar) :
    ∃ (μStar : EuclideanSpace ℝ (Fin p))
      (ωStar : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))),
      P.IsWSONC xStar μStar ωStar := by
  classical
  rw [isAKKT2_iff] at hakkt2
  obtain ⟨hfeas, xSeq, μSeq, ωSeq, hAKKT, ηSeq, θSeq, γSeq, δSeq, _, hδ_lim, hpsd⟩ := hakkt2
  obtain ⟨_, μStar, ωStar, φ, hφ, hμ_lim, hω_lim, hkkt⟩ :=
    hAKKT.exists_subseq_isKKTPoint_of_hasRobinsonCQ hP hrcq
  have hxφ : Tendsto (xSeq ∘ φ) atTop (𝓝 xStar) := hAKKT.1.comp hφ.tendsto_atTop
  have hIsc : IsInnerSemicontinuousAt (P.parametricSubspace xStar) xStar :=
    (P.isInnerSemicontinuousAt_parametricSubspace_iff_hasWCR hP hfeas).mpr hwcr
  refine ⟨μStar, ωStar, (P.isWSONC_iff xStar μStar ωStar).mpr ⟨hkkt, fun dVec hdS ↦ ?_⟩⟩
  obtain ⟨dSeq, hdSeq_mem, hdSeq_lim⟩ :=
    P.exists_tendsto_mem_parametricSubspace xStar hxφ hIsc hdS
  have hpsd_sub : ∀ᶠ m in atTop,
      0 ≤ (dSeq m).ofLp ⬝ᵥ
          (P.lagrangianHessian (xSeq (φ m)) (μSeq (φ m)) (ωSeq (φ m)) *ᵥ (dSeq m).ofLp) +
        (dSeq m).ofLp ⬝ᵥ
          (P.sigmaTermAt xStar (xSeq (φ m)) (ωSeq (φ m)) *ᵥ (dSeq m).ofLp) +
        δSeq (φ m) * ‖dSeq m‖ ^ 2 := by
    filter_upwards [hφ.tendsto_atTop.eventually hpsd] with m hm
    have hqd := hm (dSeq m)
    rw [P.dotProduct_akkt2Matrix_mulVec xStar (xSeq (φ m)) (μSeq (φ m)) (ωSeq (φ m))
      (ηSeq (φ m)) (θSeq (φ m)) (γSeq (φ m)) (δSeq (φ m)) (dSeq m)] at hqd
    obtain ⟨hd_eq, hd_0, hd_B⟩ := (P.mem_parametricSubspace_iff).mp (hdSeq_mem m)
    dsimp only [Function.comp_apply] at hd_eq hd_0 hd_B
    have hsum_eq : ∑ j : Fin p,
        ηSeq (φ m) j * ((fderiv ℝ P.eqCon (xSeq (φ m)) (dSeq m)).ofLp j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hd_eq]
    have hsum_B : ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar then γSeq (φ m) i else 0) *
        (socBoundaryTilde (P.socCon i (xSeq (φ m))).ofLp ⬝ᵥ
          (Matrix.lorentzSignature (d i) *ᵥ
            (fderiv ℝ (P.socCon i) (xSeq (φ m)) (dSeq m)).ofLp)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hiB : i ∈ P.bdPosActiveSet xStar <;> simp [hiB, hd_B]
    have hsum_0 : ∑ i : Fin r, (if i ∈ P.zeroActiveSet xStar then θSeq (φ m) i else 0) *
        ‖fderiv ℝ (P.socCon i) (xSeq (φ m)) (dSeq m)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi0 : i ∈ P.zeroActiveSet xStar <;> simp [hi0, hd_0]
    rwa [hsum_eq, hsum_B, hsum_0, add_zero, add_zero, add_zero] at hqd
  have htriple : Tendsto (fun m ↦ (xSeq (φ m), μSeq (φ m), ωSeq (φ m))) atTop
      (𝓝 (xStar, μStar, ωStar)) := by
    rw [nhds_prod_eq, nhds_prod_eq]; exact hxφ.prodMk (hμ_lim.prodMk hω_lim)
  have hpair : Tendsto (fun m ↦ (xSeq (φ m), ωSeq (φ m))) atTop (𝓝 (xStar, ωStar)) := by
    rw [nhds_prod_eq]; exact hxφ.prodMk hω_lim
  have hH_lim := ((P.continuous_lagrangianHessian hP).tendsto (xStar, μStar, ωStar)).comp htriple
  have hSig_lim := (P.continuousAt_sigmaTermAt hP xStar ωStar).tendsto.comp hpair
  have hd_ofLp : Tendsto (fun m ↦ (dSeq m).ofLp) atTop (𝓝 dVec.ofLp) :=
    ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).tendsto dVec).comp hdSeq_lim
  have hquad_mat :
      ∀ {MSeq : ℕ → Matrix (Fin n) (Fin n) ℝ} {MStar : Matrix (Fin n) (Fin n) ℝ},
      Tendsto MSeq atTop (𝓝 MStar) →
      Tendsto (fun m ↦ (dSeq m).ofLp ⬝ᵥ (MSeq m *ᵥ (dSeq m).ofLp)) atTop
        (𝓝 (dVec.ofLp ⬝ᵥ (MStar *ᵥ dVec.ofLp))) := fun hM ↦ by
    simp only [dotProduct, Matrix.mulVec]
    exact tendsto_finsetSum Finset.univ fun a _ ↦
      (((continuous_apply a).tendsto _).comp hd_ofLp).mul
        (tendsto_finsetSum Finset.univ fun b _ ↦
          (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM a) b).mul
            (((continuous_apply b).tendsto _).comp hd_ofLp))
  have hδd_lim : Tendsto (fun m ↦ δSeq (φ m) * ‖dSeq m‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ δSeq (φ m) * ‖dSeq m‖ ^ 2) atTop (𝓝 (0 * ‖dVec‖ ^ 2)) :=
      (hδ_lim.comp hφ.tendsto_atTop).mul (hdSeq_lim.norm.pow 2)
    rwa [zero_mul] at h1
  have hlim :=
    ge_of_tendsto (((hquad_mat hH_lim).add (hquad_mat hSig_lim)).add hδd_lim) hpsd_sub
  rwa [add_zero, ← dotProduct_add, ← Matrix.add_mulVec] at hlim

/-- **Strength of CAKKT2 (`main.tex:1156`)**: any CAKKT2 point `xStar` satisfying Robinson CQ and
WCR satisfies WSONC with some KKT multipliers `(μStar, ωStar)`. -/
theorem IsCAKKT2.isWSONC_of_hasRobinsonCQ_hasWCR {P : SocpProblem n p r d} (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} (hcakkt2 : P.IsCAKKT2 xStar)
    (hrcq : P.HasRobinsonCQ xStar) (hwcr : P.HasWCR xStar) :
    ∃ (μStar : EuclideanSpace ℝ (Fin p))
      (ωStar : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))),
      P.IsWSONC xStar μStar ωStar :=
  (hcakkt2.isAKKT2 hP).isWSONC_of_hasRobinsonCQ_hasWCR hP hrcq hwcr

end WSONCStrength

end SocpProblem

end Papers.arxiv_2310_01971
