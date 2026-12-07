module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Marion, Raphaël Berthier,
   "Leveraging the two timescale regime to demonstrate convergence of neural networks",
   arXiv:2304.09576 (v2), https://arxiv.org/abs/2304.09576. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2304_09576.Defs
public import Papers.arxiv_2304_09576.TargetAndActivation
import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Bilinear
import Papers.arxiv_2304_09576.GradientBounds
import Papers.arxiv_2304_09576.HessianSpectrum

/-!
# Fast-Layer Sensitivity, Envelope Theorem, and Lipschitz Slow Field (`arXiv:2304.09576`)

Sensitivity bound for $a_\eta^*(u)$ (Lemma 3), envelope theorem for $u \mapsto L_\eta(a_\eta^*(u),
u)$ (Remark 1), and global Lipschitz regularity of the reduced slow vector field on
$\mathcal{U}_\eta$ (Proposition 2) for Pierre Marion and Raphaël Berthier
(*`arXiv:2304.09576v2`*).

## Source correspondence

- `main.tex` (`arXiv:2304.09576v2`): Remark 1 (`main.tex:299-305`),
  Proposition 2 (`\label{prop:good-definition-fast-slow}`, `main.tex:386-388, 1067-1079`),
  and Lemma 3 (`\label{lemma:bound-change-speed-a-star}`, `main.tex:704-748`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09576

open Filter Function MeasureTheory Metric Set
open scoped BigOperators Matrix NNReal Topology

/-! ## 1. Auxiliary Helpers and Local Affine Hessian Structure -/

private lemma nonneg_M_of_mem_piecewiseConstantClass {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) : 0 ≤ M :=
  (abs_nonneg _).trans (abs_targetPieceVal_le hf ⟨0, Nat.pos_of_ne_zero fun h ↦ by
    subst h
    exact zero_ne_one ((targetBreakpoints_zero hf).symm.trans (targetBreakpoints_last hf))⟩)

private lemma abs_coord_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |v k| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k

private lemma sum_abs_le_sqrt_mul_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin d, |v k| ≤ Real.sqrt d * ‖v‖ := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun k ↦ |v k|)
  rw [Finset.card_univ, Fintype.card_fin, show ∑ k : Fin d, |v k| ^ 2 = ‖v‖ ^ 2 by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]] at h1
  simpa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg v)] using Real.sqrt_le_sqrt h1

private lemma norm_le_of_abs_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (huv : ∀ i, |u i| ≤ v i) : ‖u‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg (u i)).trans (huv i))] using
      pow_le_pow_left₀ (abs_nonneg _) (huv i) 2)

private lemma norm_le_sqrt_mul_of_coord_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ j : Fin d, |v j| ≤ C) : ‖v‖ ≤ Real.sqrt d * C :=
  (norm_le_of_abs_le v (WithLp.toLp 2 fun _ ↦ C) hv).trans_eq (by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, abs_of_nonneg hC,
      Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hC])

private lemma abs_sigmaEta_le_one {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (η x : ℝ) :
    |sigmaEta σ η x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [sigmaEta_nonneg hσ η x], sigmaEta_le_one hσ η x⟩

/-- Directional derivative matrix $\mathrm{D}H_\eta(u)[v]$ for $u \in \mathcal{U}_\eta$, with
$(i, j)$-entry $-v_k$ where $k = \arg\max_{\ell \in \{i, j\}} u_\ell$ (with $v_0 := 0$). -/
noncomputable def hessianDerivAt {m : ℕ} (u v : PosVec m) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    -Fin.cases (0 : ℝ) v (if extPos 0 u i.castSucc ≤ extPos 0 u j.castSucc then j else i)

@[simp]
theorem hessianDerivAt_apply {m : ℕ} (u v : PosVec m) (i j : Fin (m + 1)) :
    hessianDerivAt u v i j =
      -Fin.cases (0 : ℝ) v (if extPos 0 u i.castSucc ≤ extPos 0 u j.castSucc then j else i) := by
  rfl

private lemma max_extPos_zero_eq_of_mem_ball {m : ℕ} {η : ℝ} (hη : 0 < η) {u u' : PosVec m}
    (hu : u ∈ validPosSet η) (hu' : u' ∈ validPosSet η) (hball : u' ∈ ball u (η / 2))
    (i j : Fin (m + 1)) :
    max (extPos 0 u' i.castSucc) (extPos 0 u' j.castSucc) = extPos 0 u'
      (if extPos 0 u i.castSucc ≤ extPos 0 u j.castSucc then j else i).castSucc := by
  have hpos : ∀ {w : PosVec m}, w ∈ validPosSet η → ∀ k : Fin m, 0 < w k := fun hw k ↦ by
    linarith [(coord_mem_Ioo_of_mem_validPosSet hη.le hw k).1]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k₁, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k₂, rfl⟩
  · simp
  · simp [Fin.castSucc_zero, extPos_zero, (hpos hu k₂).le, (hpos hu' k₂).le]
  · simp [Fin.castSucc_zero, extPos_zero, not_le_of_gt (hpos hu k₁), (hpos hu' k₁).le]
  · rcases eq_or_ne k₁ k₂ with rfl | hne
    · simp
    · have hgap := lt_neuronGap_iff.mp (mem_validPosSet_iff.mp hu).2 k₁.succ.castSucc
        k₂.succ.castSucc fun hc ↦ hne (Fin.ext (by simpa using congrArg Fin.val hc))
      have hd (k : Fin m) : |u' k - u k| < η / 2 := by
        simpa [PiLp.sub_apply] using
          (abs_coord_le_norm (u' - u) k).trans_lt (mem_ball_iff_norm.mp hball)
      rcases abs_lt.mp (hd k₁) with ⟨_, _⟩; rcases abs_lt.mp (hd k₂) with ⟨_, _⟩
      simp only [extPos_succ_castSucc] at hgap ⊢
      rcases le_total (u k₁) (u k₂) with hle | hlt
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hgap
        simp [hle, show u' k₁ ≤ u' k₂ by linarith]
      · rw [abs_of_nonneg (sub_nonneg.mpr hlt)] at hgap
        simp [show ¬ u k₁ ≤ u k₂ by linarith, show u' k₂ ≤ u' k₁ by linarith]

private noncomputable def negExtProjCLM {m : ℕ} (idx : Fin (m + 1)) : PosVec m →L[ℝ] ℝ :=
  Fin.cases (motive := fun _ ↦ PosVec m →L[ℝ] ℝ) (0 : PosVec m →L[ℝ] ℝ)
    (fun k ↦ -(EuclideanSpace.proj (𝕜 := ℝ) k : PosVec m →L[ℝ] ℝ)) idx

private lemma negExtProjCLM_apply {m : ℕ} (idx : Fin (m + 1)) (v : PosVec m) :
    negExtProjCLM idx v = -Fin.cases (0 : ℝ) v idx := by
  cases idx using Fin.cases <;> simp [negExtProjCLM]

private lemma hasFDerivAt_hessianMat_entry {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η : ℝ} (hη : 0 < η) {u : PosVec m} (hu : u ∈ validPosSet η) (i j : Fin (m + 1)) :
    HasFDerivAt (fun u' ↦ hessianMat σ η u' i j)
      (negExtProjCLM (if extPos 0 u i.castSucc ≤ extPos 0 u j.castSucc then j else i)) u := by
  let idx := if extPos 0 u i.castSucc ≤ extPos 0 u j.castSucc then j else i
  refine HasFDerivAt.congr_of_eventuallyEq ?_ (by
    filter_upwards [Filter.inter_mem ((isOpen_validPosSet hη).mem_nhds hu)
      (ball_mem_nhds u (half_pos hη))] with u' ⟨hu', hball⟩
    rw [hessianMat_eq_zero_add hσ hη.le hu', Matrix.add_apply,
      hessianMat_zero_apply σ (mem_validPosSet_iff.mp hu').1 i j,
      max_extPos_zero_eq_of_mem_ball hη hu hu' hball i j])
  refine Fin.cases (motive := fun idx : Fin (m + 1) ↦
      HasFDerivAt (fun u' ↦ 1 - extPos 0 u' idx.castSucc + hessianDiagShift σ η i j)
        (negExtProjCLM idx) u) ?_ (fun k ↦ ?_) idx
  · simp only [Fin.castSucc_zero, extPos_zero, negExtProjCLM, Fin.cases_zero]
    exact hasFDerivAt_const _ u
  · simp only [extPos_succ_castSucc, negExtProjCLM, Fin.cases_succ]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) k : PosVec m →L[ℝ] ℝ).hasFDerivAt.const_sub 1).add_const
      _

section MatrixOperatorFDeriv

open scoped Matrix.Norms.Operator

private noncomputable def elemMat {m : ℕ} (i j : Fin (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun r s ↦ if r = i ∧ s = j then 1 else 0

private lemma sum_elemMat_apply {m : ℕ} (f : Fin (m + 1) → Fin (m + 1) → ℝ) (r s : Fin (m + 1)) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), f i j • elemMat i j) r s = f r s := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, elemMat, Matrix.of_apply]
  rw [Finset.sum_eq_single r (fun i _ hir ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hir.symm])
    (fun hr ↦ absurd (Finset.mem_univ r) hr), Finset.sum_eq_single s
    (fun j _ hjs ↦ by simp [hjs.symm]) (fun hs ↦ absurd (Finset.mem_univ s) hs)]; simp

/-- Continuous linear map realizing $\mathrm{D}H_\eta(u)$ under `Matrix.Norms.Operator`. -/
noncomputable def hessianMatFDeriv {m : ℕ} (u : PosVec m) :
    PosVec m →L[ℝ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    (negExtProjCLM (if extPos 0 u i.castSucc ≤ extPos 0 u j.castSucc then j else i)).smulRight
      (elemMat i j)

@[simp]
theorem hessianMatFDeriv_apply {m : ℕ} (u v : PosVec m) :
    hessianMatFDeriv u v = hessianDerivAt u v := by
  ext r s; simpa [hessianMatFDeriv, ContinuousLinearMap.smulRight_apply, negExtProjCLM_apply,
    hessianDerivAt_apply] using sum_elemMat_apply (hessianDerivAt u v) r s

/-- Fréchet differentiability of $u \mapsto H_\eta(u)$ on $\mathcal{U}_\eta$ for $\eta > 0$. -/
theorem hasFDerivAt_hessianMat_of_pos {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η : ℝ} (hη : 0 < η) {u : PosVec m} (hu : u ∈ validPosSet η) :
    HasFDerivAt (hessianMat σ η) (hessianMatFDeriv u) u := by
  refine (HasFDerivAt.sum fun i _ ↦ HasFDerivAt.sum fun j _ ↦
    (hasFDerivAt_hessianMat_entry hσ hη hu i j).smul_const (elemMat i j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u' ↦ ?_)
  ext r s; simpa [Finset.sum_apply] using (sum_elemMat_apply (hessianMat σ η u') r s).symm

private noncomputable def mulVecCLM (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ →L[ℝ] WeightVec m →L[ℝ] WeightVec m :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun w ↦ WithLp.toLp 2 (A *ᵥ w.ofLp)
          map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]
          map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul] }
      map_add' := fun _ _ ↦ by ext w i; simp [Matrix.add_mulVec]
      map_smul' := fun _ _ ↦ by ext w i; simp [Matrix.smul_mulVec] }
    (Real.sqrt (m + 1)) fun A w ↦ by
      have hcoord (i : Fin (m + 1)) : |WithLp.toLp 2 (A *ᵥ w.ofLp) i| ≤ ‖A‖ * ‖w‖ := by
        have hrow : (∑ j : Fin (m + 1), |A i j|) ≤ ‖A‖ := by
          rw [Matrix.linfty_opNorm_def]
          simpa [coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr
            (Finset.le_sup (f := fun r ↦ ∑ j : Fin (m + 1), ‖A r j‖₊) (Finset.mem_univ i))
        calc |∑ j : Fin (m + 1), A i j * w.ofLp j|
            ≤ ∑ j : Fin (m + 1), |A i j| * ‖w‖ := (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (abs_coord_le_norm w j) (abs_nonneg _))
          _ = (∑ j : Fin (m + 1), |A i j|) * ‖w‖ := (Finset.sum_mul _ _ _).symm
          _ ≤ ‖A‖ * ‖w‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg w)
      simpa [Nat.cast_add, Nat.cast_one, mul_assoc] using norm_le_sqrt_mul_of_coord_le
        (WithLp.toLp 2 (A *ᵥ w.ofLp)) (mul_nonneg (norm_nonneg A) (norm_nonneg w)) hcoord

private lemma hasFDerivAt_aStar_internal {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η) :
    ∃ D : PosVec m →L[ℝ] WeightVec m, HasFDerivAt (aStar σ η fStar) D u ∧
      ∀ v : PosVec m, D v = WithLp.toLp 2 ((hessianMat σ η u)⁻¹ *ᵥ
        (-(hessianDerivAt u v *ᵥ (aStar σ η fStar u).ofLp) +
          (fderiv ℝ (corrVec σ η fStar) u v).ofLp)) := by
  let H' : PosVec m →L[ℝ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      (hessianMat σ η u)⁻¹ (hessianMat σ η u)⁻¹).comp (hessianMatFDeriv u)
  have hinv : HasFDerivAt (fun u' ↦ (hessianMat σ η u')⁻¹) H' u :=
    (Matrix.hasFDerivAt_inv_of_isUnit (isUnit_hessianMat hσ hη.le hu)).comp u
      (hasFDerivAt_hessianMat_of_pos hσ hη hu)
  have hcorr : HasFDerivAt (corrVec σ η fStar) (fderiv ℝ (corrVec σ η fStar) u) u :=
    have h := hasFDerivAt_corrVec_of_pos hσ hη hf u; h.fderiv ▸ h
  have hmul : HasFDerivAt (fun u' ↦ (mulVecCLM m (hessianMat σ η u')⁻¹) (corrVec σ η fStar u'))
      (((mulVecCLM m (hessianMat σ η u)⁻¹).comp (fderiv ℝ (corrVec σ η fStar) u)) +
        (((mulVecCLM m).comp H').flip (corrVec σ η fStar u))) u :=
    HasFDerivAt.clm_apply ((mulVecCLM m).hasFDerivAt.comp u hinv) hcorr
  refine ⟨_, (show aStar σ η fStar = fun u' ↦ (mulVecCLM m (hessianMat σ η u')⁻¹)
    (corrVec σ η fStar u') by ext u' i; rw [aStar_apply_vec]; rfl) ▸ hmul, fun v ↦ ?_⟩
  have h1 : (((mulVecCLM m (hessianMat σ η u)⁻¹).comp (fderiv ℝ (corrVec σ η fStar) u)) +
      (((mulVecCLM m).comp H').flip (corrVec σ η fStar u))) v =
      WithLp.toLp 2 ((hessianMat σ η u)⁻¹ *ᵥ (fderiv ℝ (corrVec σ η fStar) u v).ofLp) +
      WithLp.toLp 2 ((-((hessianMat σ η u)⁻¹ * hessianMatFDeriv u v * (hessianMat σ η u)⁻¹)) *ᵥ
        (corrVec σ η fStar u).ofLp) := rfl
  rw [h1, hessianMatFDeriv_apply, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
    show (hessianMat σ η u)⁻¹ *ᵥ (corrVec σ η fStar u).ofLp = (aStar σ η fStar u).ofLp by
      simp [aStar_apply_vec]]
  ext i; simp only [WithLp.ofLp_add, Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, add_comm]

end MatrixOperatorFDeriv

/-! ## 2. Lemma 3: Sensitivity of $a_\eta^*(u)$ -/

/-- Fréchet derivative of $u \mapsto a_\eta^*(u)$ at $u \in \mathcal{U}_\eta$, characterized by
$\mathrm{D}a_\eta^*(u)[v] = H_\eta(u)^{-1} (-\mathrm{D}H_\eta(u)[v] a_\eta^*(u) +
\mathrm{D}b_\eta(u)[v])$. -/
noncomputable def aStarFDeriv {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η) :
    PosVec m →L[ℝ] WeightVec m :=
  (hasFDerivAt_aStar_internal hσ hη hf hu).choose

theorem aStarFDeriv_apply {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η)
    (v : PosVec m) :
    aStarFDeriv hσ hη hf hu v = WithLp.toLp 2 ((hessianMat σ η u)⁻¹ *ᵥ
      (-(hessianDerivAt u v *ᵥ (aStar σ η fStar u).ofLp) +
        (fderiv ℝ (corrVec σ η fStar) u v).ofLp)) :=
  (hasFDerivAt_aStar_internal hσ hη hf hu).choose_spec.2 v

/-- Lemma 3, differentiability: for $\eta > 0$ and
$u \in \mathcal{U}_\eta$, $a_\eta^*$ is Fréchet differentiable at $u$. -/
theorem hasFDerivAt_aStar_of_pos {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η) :
    HasFDerivAt (aStar σ η fStar) (aStarFDeriv hσ hη hf hu) u :=
  (hasFDerivAt_aStar_internal hσ hη hf hu).choose_spec.1

/-- Lemma 3: $a_\eta^*$ is differentiable on
$\mathcal{U}_\eta$ when $\eta > 0$. -/
theorem differentiableOn_aStar_of_pos {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    DifferentiableOn ℝ (aStar (m := m) σ η fStar) (validPosSet (m := m) η) := fun _ hu ↦
  (hasFDerivAt_aStar_of_pos hσ hη hf hu).differentiableAt.differentiableWithinAt

private lemma norm_hessianDerivAt_mulVec_le {m : ℕ} (u v : PosVec m) (a : WeightVec m) :
    ‖WithLp.toLp 2 (hessianDerivAt u v *ᵥ a.ofLp)‖ ≤ (m + 1 : ℝ) * ‖a‖ * ‖v‖ := by
  have hcoord (i : Fin (m + 1)) :
      |WithLp.toLp 2 (hessianDerivAt u v *ᵥ a.ofLp) i| ≤ Real.sqrt (m + 1) * ‖a‖ * ‖v‖ := by
    have hidx (idx : Fin (m + 1)) : |Fin.cases (0 : ℝ) v idx| ≤ ‖v‖ := by
      cases idx using Fin.cases with
      | zero => simp
      | succ k => simpa using abs_coord_le_norm v k
    calc |∑ j : Fin (m + 1), hessianDerivAt u v i j * a j|
        ≤ ∑ j : Fin (m + 1), ‖v‖ * |a j| := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, hessianDerivAt_apply, abs_neg]
            exact mul_le_mul_of_nonneg_right (hidx _) (abs_nonneg _))
      _ = (∑ j : Fin (m + 1), |a j|) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ Real.sqrt (m + 1) * ‖a‖ * ‖v‖ := mul_le_mul_of_nonneg_right (by
          simpa [Nat.cast_add, Nat.cast_one] using sum_abs_le_sqrt_mul_norm a) (norm_nonneg v)
  refine (norm_le_sqrt_mul_of_coord_le _ (by positivity) hcoord).trans_eq ?_
  rw [Nat.cast_add, Nat.cast_one, ← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (by positivity)]

/-- Lemma 3 (`\label{lemma:bound-change-speed-a-star}`, `main.tex:704-748`): for $\eta > 0$ and
$u \in \mathcal{U}_\eta$,
$\|\mathrm{D}a_\eta^*(u)\| \le \frac{8}{\Delta_\eta(u)} (2 (m + 1) \|a_\eta^*(u)\| + M)$. -/
theorem norm_fderiv_aStar_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η) :
    ‖fderiv ℝ (aStar σ η fStar) u‖ ≤
      (8 / neuronGap η u) * (2 * (m + 1 : ℝ) * ‖aStar σ η fStar u‖ + M) := by
  have hM := nonneg_M_of_mem_piecewiseConstantClass hf
  have hgap := neuronGap_pos_of_mem_validPosSet hη.le hu
  rw [(hasFDerivAt_aStar_of_pos hσ hη hf hu).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [aStarFDeriv_apply]
  have hinv := norm_hessianMat_inv_mulVec_le hσ hη.le hu
    (WithLp.toLp 2 (-(hessianDerivAt u v *ᵥ (aStar σ η fStar u).ofLp) +
      (fderiv ℝ (corrVec σ η fStar) u v).ofLp))
  rw [show WithLp.toLp 2 (-(hessianDerivAt u v *ᵥ (aStar σ η fStar u).ofLp) +
      (fderiv ℝ (corrVec σ η fStar) u v).ofLp) =
      -WithLp.toLp 2 (hessianDerivAt u v *ᵥ (aStar σ η fStar u).ofLp) +
        fderiv ℝ (corrVec σ η fStar) u v from by ext i; simp] at hinv
  have hH : ‖WithLp.toLp 2 (hessianDerivAt u v *ᵥ (aStar σ η fStar u).ofLp)‖ ≤
      2 * (m + 1 : ℝ) * ‖aStar σ η fStar u‖ * ‖v‖ :=
    (norm_hessianDerivAt_mulVec_le u v (aStar σ η fStar u)).trans (by
      have : 0 ≤ (m + 1 : ℝ) * ‖aStar σ η fStar u‖ * ‖v‖ := by positivity
      linarith)
  have hb := ((fderiv ℝ (corrVec σ η fStar) u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_corrVec_le hσ hη hf u) (norm_nonneg v))
  have htri : ‖-WithLp.toLp 2 (hessianDerivAt u v *ᵥ (aStar σ η fStar u).ofLp) +
        fderiv ℝ (corrVec σ η fStar) u v‖ ≤
      (2 * (m + 1 : ℝ) * ‖aStar σ η fStar u‖ + M) * ‖v‖ :=
    ((norm_add_le _ _).trans (by rw [norm_neg])).trans ((add_le_add hH hb).trans_eq (by ring))
  exact (hinv.trans (mul_le_mul_of_nonneg_left htri (by positivity))).trans_eq (by ring)

/-! ## 3. Remark 1: Envelope Theorem for $u \mapsto L_\eta(a_\eta^*(u), u)$ -/

private lemma exists_lip_of_deriv_supp {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {R : ℝ}
    (hL : ∀ x < -R, deriv f x = 0) (hR' : ∀ x > R, deriv f x = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x, |deriv f x| ≤ L) ∧ ∀ x y, |f x - f y| ≤ L * |x - y| := by
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hf
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).exists_bound_of_continuousOn
    hf.2.2.continuous.continuousOn
  have hbd (x) : |deriv f x| ≤ max C₀ 0 := by
    by_cases hx : x < -R; · rw [hL x hx, abs_zero]; exact le_max_right _ _
    by_cases hx' : R < x; · rw [hR' x hx', abs_zero]; exact le_max_right _ _
    exact (by simpa [Real.norm_eq_abs] using hC₀ x ⟨not_lt.mp hx, not_lt.mp hx'⟩ :
      |deriv f x| ≤ C₀).trans (le_max_left _ _)
  have hlip := lipschitzWith_of_nnNorm_deriv_le (fun z ↦ hf.1 z) (C := Real.toNNReal (max C₀ 0))
    fun z ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal _ (le_max_right _ _)]; exact hbd z
  exact ⟨max C₀ 0, le_max_right _ _, hbd, fun x y ↦ by
    simpa [Real.dist_eq, Real.coe_toNNReal _ (le_max_right _ _)] using hlip.dist_le_mul x y⟩

private lemma exists_lip_sigmaEta {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 < η) : ∃ L₁ : ℝ, 0 ≤ L₁ ∧ (∀ x : ℝ, |deriv (sigmaEta σ η) x| ≤ L₁) ∧
      ∀ x y : ℝ, |sigmaEta σ η x - sigmaEta σ η y| ≤ L₁ * |x - y| :=
  exists_lip_of_deriv_supp ((contDiff_sigmaEta hσ hη).of_le (by norm_num)) (R := η / 2)
    (fun _ hx ↦ deriv_sigmaEta_eq_zero_of_le hσ hη (by linarith))
    (fun _ hx ↦ deriv_sigmaEta_eq_zero_of_ge hσ hη hx.le)

private lemma exists_lip_deriv_sigmaEta {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 < η) : ∃ L₂ : ℝ, 0 ≤ L₂ ∧
      ∀ x y : ℝ, |deriv (sigmaEta σ η) x - deriv (sigmaEta σ η) y| ≤ L₂ * |x - y| :=
  let ⟨L₂, hL₂, _, hlip⟩ := exists_lip_of_deriv_supp (contDiff_deriv_sigmaEta hσ hη) (R := η / 2)
    (fun x hx ↦ ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun _ hy ↦
        deriv_sigmaEta_eq_zero_of_le hσ hη (by linarith [mem_Iio.mp hy]))).deriv)
    (fun x hx ↦ ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ hy ↦
        deriv_sigmaEta_eq_zero_of_ge hσ hη (by linarith [mem_Ioi.mp hy]))).deriv)
  ⟨L₂, hL₂, hlip⟩

private lemma continuous_evalNet_x {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η : ℝ} (hη : 0 < η) (a : WeightVec m) (u : PosVec m) :
    Continuous (fun x ↦ evalNet σ η a u x) := by
  simp_rw [evalNet_apply]; exact continuous_const.add (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_sigmaEta hσ hη).comp (continuous_sub_right (u j))))

private lemma aestronglyMeasurable_fStar_Ioc {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    AEStronglyMeasurable fStar (volume.restrict (Ioc (0 : ℝ) 1)) :=
  (integrableOn_of_mem_piecewiseConstantClass hf).aestronglyMeasurable.mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

private lemma abs_evalNet_le_sqrt_norm {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    (η : ℝ) (a : WeightVec m) (u : PosVec m) (x : ℝ) :
    |evalNet σ η a u x| ≤ Real.sqrt (m + 1) * ‖a‖ := by
  refine le_trans ?_ (by simpa [Nat.cast_add, Nat.cast_one] using sum_abs_le_sqrt_mul_norm a)
  rw [evalNet_apply, Fin.sum_univ_succ]
  exact (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sigmaEta_le_one hσ η _))))

private lemma hae_abs_evalNet_sub_fStar {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    {η R : ℝ} {a : WeightVec m} (ha : ‖a‖ ≤ R) (u : PosVec m) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      |evalNet σ η a u x - fStar x| ≤ Real.sqrt (m + 1) * R + M :=
  ((ae_restrict_iff' measurableSet_Icc).mpr
    (ae_abs_le_of_mem_piecewiseConstantClass hf)).mono fun x hx ↦
      (abs_sub _ _).trans (add_le_add ((abs_evalNet_le_sqrt_norm hσ η a u x).trans
        (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _))) hx)

private lemma intervalIntegrable_zero_one_of_bound {g : ℝ → ℝ} {C : ℝ}
    (hmeas : AEStronglyMeasurable g (volume.restrict (Ioc (0 : ℝ) 1)))
    (hbd : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), |g x| ≤ C) :
    IntervalIntegrable g volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas C ?_
  filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hbd] with x hx
  rwa [Real.norm_eq_abs]

/-- Joint Fréchet differentiability of $(a, u) \mapsto L_\eta(a, u)$ on
$\mathbb{R}^{m+1} \times \mathbb{R}^m$ for $\eta > 0$. -/
theorem hasFDerivAt_loss_prod {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (p : WeightVec m × PosVec m) :
    HasFDerivAt (fun q : WeightVec m × PosVec m ↦ loss σ η fStar q.1 q.2)
      ((InnerProductSpace.toDual ℝ (WeightVec m)
          (gradient (fun a' ↦ loss σ η fStar a' p.2) p.1)).comp
          (ContinuousLinearMap.fst ℝ (WeightVec m) (PosVec m)) +
        (InnerProductSpace.toDual ℝ (PosVec m)
          (gradient (fun u' ↦ loss σ η fStar p.1 u') p.2)).comp
          (ContinuousLinearMap.snd ℝ (WeightVec m) (PosVec m))) p := by
  rcases p with ⟨a₀, u₀⟩; obtain ⟨L₁, hL₁, hderiv_bd, _⟩ := exists_lip_sigmaEta hσ hη
  have hM := nonneg_M_of_mem_piecewiseConstantClass hf
  let projA : Fin (m + 1) → WeightVec m × PosVec m →L[ℝ] ℝ := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k : WeightVec m →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ _ _)
  let projU : Fin m → WeightVec m × PosVec m →L[ℝ] ℝ := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j : PosVec m →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
  let evalD (q : WeightVec m × PosVec m) (x : ℝ) : WeightVec m × PosVec m →L[ℝ] ℝ :=
    projA 0 + ∑ j : Fin m, ((sigmaEta σ η (x - q.2 j)) • projA j.succ +
      (-q.1 j.succ * deriv (sigmaEta σ η) (x - q.2 j)) • projU j)
  let F' (q : WeightVec m × PosVec m) (x : ℝ) :=
    (2 * (evalNet σ η q.1 q.2 x - fStar x)) • evalD q x
  have heval_diff (q : WeightVec m × PosVec m) (x : ℝ) :
      HasFDerivAt (fun r : WeightVec m × PosVec m ↦ evalNet σ η r.1 r.2 x) (evalD q x) q := by
    have hterm (j : Fin m) : HasFDerivAt
        (fun r : WeightVec m × PosVec m ↦ r.1 j.succ * sigmaEta σ η (x - r.2 j))
        ((sigmaEta σ η (x - q.2 j)) • projA j.succ +
          (-q.1 j.succ * deriv (sigmaEta σ η) (x - q.2 j)) • projU j) q := by
      have hs : HasDerivAt (sigmaEta σ η) (deriv (sigmaEta σ η) (x - q.2 j)) (x - q.2 j) :=
        deriv_sigmaEta_of_pos hσ hη _ ▸ hasDerivAt_sigmaEta hσ hη _
      have h2 : HasFDerivAt (fun r : WeightVec m × PosVec m ↦ sigmaEta σ η (x - r.2 j))
          (-(deriv (sigmaEta σ η) (x - q.2 j)) • projU j) q :=
        (hs.comp_hasFDerivAt q ((projU j).hasFDerivAt.const_sub x)).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp)
      exact ((projA j.succ).hasFDerivAt.mul h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        have hp : (projA j.succ) q = q.1 j.succ := rfl
        simp only [add_apply, smul_apply, smul_eq_mul, hp]; ring)
    have hsum : HasFDerivAt (fun r : WeightVec m × PosVec m ↦
        ∑ j : Fin m, r.1 j.succ * sigmaEta σ η (x - r.2 j))
        (∑ j : Fin m, ((sigmaEta σ η (x - q.2 j)) • projA j.succ +
          (-q.1 j.succ * deriv (sigmaEta σ η) (x - q.2 j)) • projU j)) q :=
      (HasFDerivAt.sum fun j _ ↦ hterm j).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)
    exact ((projA 0).hasFDerivAt.add hsum).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by simp [evalNet_apply, projA])
  have hF_diff (q : WeightVec m × PosVec m) (x : ℝ) : HasFDerivAt
      (fun r : WeightVec m × PosVec m ↦ (fStar x - evalNet σ η r.1 r.2 x) ^ 2) (F' q x) q :=
    (((heval_diff q x).const_sub (fStar x)).pow 2).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [F', nsmul_eq_mul]; ring)
  have haesm_fStar := aestronglyMeasurable_fStar_Ioc hf
  have hF_int : IntervalIntegrable (fun x ↦ (fStar x - evalNet σ η a₀ u₀ x) ^ 2) volume 0 1 :=
    intervalIntegrable_zero_one_of_bound ((haesm_fStar.sub
      (continuous_evalNet_x hσ hη a₀ u₀).aestronglyMeasurable).pow 2)
      ((hae_abs_evalNet_sub_fStar (a := a₀) (η := η) hσ hf le_rfl u₀).mono fun x hx ↦ by
        rw [abs_pow, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hF'_meas : AEStronglyMeasurable (F' (a₀, u₀)) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]
    have hev : AEStronglyMeasurable (fun x ↦ evalNet σ η a₀ u₀ x) (volume.restrict (Ioc 0 1)) :=
      (continuous_evalNet_x hσ hη a₀ u₀).aestronglyMeasurable
    refine (aestronglyMeasurable_const.mul (hev.sub haesm_fStar)).smul
      (Measurable.aestronglyMeasurable ?_)
    exact measurable_const.add (Finset.measurable_sum _ fun j _ ↦
      (((measurable_sigmaEta hσ η).comp (measurable_id.sub_const _)).smul measurable_const).add
        ((measurable_const.mul ((continuous_deriv_sigmaEta hσ hη).measurable.comp
          (measurable_id.sub_const _))).smul measurable_const))
  let R := ‖a₀‖ + 1; let B := Real.sqrt (m + 1) * R + M; let C_D := 1 + ∑ _j : Fin m, (1 + R * L₁)
  have h_bound : ∀ᵐ x ∂volume.restrict (uIoc (0 : ℝ) 1), ∀ q ∈ ball (a₀, u₀) 1,
      ‖F' q x‖ ≤ 2 * B * C_D := by
    have hprojA (k) : ‖projA k‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun v ↦ (abs_coord_le_norm v.1 k).trans ((norm_fst_le v).trans_eq (one_mul _).symm)
    have hprojU (j) : ‖projU j‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun v ↦ (abs_coord_le_norm v.2 j).trans ((norm_snd_le v).trans_eq (one_mul _).symm)
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_abs_le_of_mem_piecewiseConstantClass hf))]
      with x hx q hq
    have hq1 : ‖q.1‖ ≤ R := by
      have h1 : ‖q.1 - a₀‖ ≤ ‖q - (a₀, u₀)‖ := norm_fst_le (q - (a₀, u₀))
      have h2 := norm_add_le (q.1 - a₀) a₀; rw [sub_add_cancel] at h2
      linarith [mem_ball_iff_norm.mp hq]
    have hdiff_bd : |evalNet σ η q.1 q.2 x - fStar x| ≤ B := (abs_sub _ _).trans (add_le_add
      ((abs_evalNet_le_sqrt_norm hσ η q.1 q.2 x).trans
        (mul_le_mul_of_nonneg_left hq1 (Real.sqrt_nonneg _))) hx)
    have hD_bd : ‖evalD q x‖ ≤ C_D := (norm_add_le _ _).trans (add_le_add (hprojA 0)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_add_le _ _).trans (add_le_add
        (by rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul (abs_sigmaEta_le_one hσ η _)
          (hprojA j.succ) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
        (by rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
            exact (mul_le_mul (mul_le_mul ((abs_coord_le_norm q.1 j.succ).trans hq1)
              (hderiv_bd _) (abs_nonneg _) (by positivity)) (hprojU j) (norm_nonneg _)
              (by positivity)).trans_eq (mul_one _))))))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff_bd two_pos.le) hD_bd (norm_nonneg _)
      (by positivity)
  have hloss : HasFDerivAt (fun q : WeightVec m × PosVec m ↦ loss σ η fStar q.1 q.2)
      ((1 / 2 : ℝ) • ∫ x in (0 : ℝ)..1, F' (a₀, u₀) x) (a₀, u₀) :=
    ((hasFDerivAt_integral_of_dominated_of_fderiv_le'' (ball_mem_nhds (a₀, u₀) one_pos)
      (Filter.Eventually.of_forall fun q ↦ (((by rwa [uIoc_of_le zero_le_one] :
        AEStronglyMeasurable fStar _).sub
          (continuous_evalNet_x hσ hη q.1 q.2).aestronglyMeasurable).pow 2))
      hF_int hF'_meas h_bound intervalIntegrable_const
      (Filter.Eventually.of_forall fun x q _ ↦ hF_diff q x)).const_mul (1 / 2 : ℝ))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
        simp only [loss_apply, Pi.pow_apply, Pi.sub_apply])
  refine hloss.congr_fderiv ?_
  let Ltot : WeightVec m × PosVec m →L[ℝ] ℝ := (1 / 2 : ℝ) • ∫ x in (0 : ℝ)..1, F' (a₀, u₀) x
  have hL_a : Ltot.comp (ContinuousLinearMap.inl ℝ (WeightVec m) (PosVec m)) =
      InnerProductSpace.toDual ℝ (WeightVec m)
        (gradient (fun a' ↦ loss σ η fStar a' u₀) a₀) :=
    ((hloss.comp a₀ ((hasFDerivAt_id (𝕜 := ℝ) a₀).prodMk (hasFDerivAt_const u₀ a₀)))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).unique
      (have ha := hasGradientAt_loss_a hσ hη.le hf a₀ u₀
       ha.gradient.symm ▸ hasGradientAt_iff_hasFDerivAt.mp ha)
  have hL_u : Ltot.comp (ContinuousLinearMap.inr ℝ (WeightVec m) (PosVec m)) =
      InnerProductSpace.toDual ℝ (PosVec m)
        (gradient (fun u' ↦ loss σ η fStar a₀ u') u₀) :=
    ((hloss.comp u₀ ((hasFDerivAt_const a₀ u₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) u₀)))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).unique
      (have hu := hasGradientAt_loss_u hσ hη hf a₀ u₀
       hu.gradient.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hu)
  dsimp only; refine ContinuousLinearMap.ext fun ⟨v, w⟩ ↦ ?_
  have h1 := DFunLike.congr_fun hL_a v; have h2 := DFunLike.congr_fun hL_u w
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at h1 h2 ⊢
  rw [← h1, ← h2, ← map_add]; congr 1; ext <;> simp

/-- Remark 1 (Envelope Theorem, `main.tex:299-305`): for $\eta > 0$ and $u \in \mathcal{U}_\eta$,
the gradient of $L^*(u) = L_\eta(a_\eta^*(u), u)$ equals
$G(u) = (\nabla_u L_\eta)(a_\eta^*(u), u)$. -/
theorem hasGradientAt_loss_comp_aStar {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η) :
    HasGradientAt (fun u' ↦ loss σ η fStar (aStar σ η fStar u') u')
      (slowGradMap σ η fStar u) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := ((hasFDerivAt_loss_prod hσ hη hf (aStar σ η fStar u, u)).comp
    (f := fun u' : PosVec m ↦ (aStar σ η fStar u', u'))
    (g := fun q : WeightVec m × PosVec m ↦ loss σ η fStar q.1 q.2) u
    ((hasFDerivAt_aStar_of_pos hσ hη hf hu).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) u))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hgrad_a_zero : gradient (fun a' ↦ loss σ η fStar a' u) (aStar σ η fStar u) = 0 := by
    rw [gradient_loss_a hσ hη.le hf, hessianMat_mulVec_aStar hσ hη.le hu fStar, sub_self]; rfl
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply,
    hgrad_a_zero, map_zero, zero_apply, zero_add, slowGradMap_apply]

/-- Envelope theorem gradient equality $\nabla_u (u' \mapsto L_\eta(a_\eta^*(u'), u'))(u) =
(\nabla_u L_\eta)(a_\eta^*(u), u)$ (`main.tex:299-305`). -/
theorem gradient_loss_comp_aStar {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η) :
    gradient (fun u' ↦ loss σ η fStar (aStar σ η fStar u') u') u =
      slowGradMap σ η fStar u :=
  (hasGradientAt_loss_comp_aStar hσ hη hf hu).gradient

/-! ## 4. Proposition 2: Lipschitz Slow Vector Field -/

/-- Norm bound $\|a_\eta^*(u)\| \le \frac{8 M \sqrt{m + 1}}{\Delta_\eta(u)}$ on $\mathcal{U}_\eta$
(`main.tex:1076`). -/
theorem norm_aStar_le_of_mem_validPosSet {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η) :
    ‖aStar σ η fStar u‖ ≤ 8 * M * Real.sqrt (m + 1) / neuronGap η u := by
  have hgap : 0 < neuronGap η u := neuronGap_pos_of_mem_validPosSet hη hu
  exact ((norm_aStar_le hσ hη hu fStar).trans
    (mul_le_mul_of_nonneg_left (norm_corrVec_le hσ hη hf u) (by positivity))).trans_eq (by ring)

private lemma abs_evalNet_sub_le {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η L₁ R : ℝ} (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R)
    (hlip₁ : ∀ x y : ℝ, |sigmaEta σ η x - sigmaEta σ η y| ≤ L₁ * |x - y|)
    {a₁ a₂ : WeightVec m} {u₁ u₂ : PosVec m} (ha₂ : ‖a₂‖ ≤ R) (x : ℝ) :
    |evalNet σ η a₁ u₁ x - evalNet σ η a₂ u₂ x| ≤
      Real.sqrt (m + 1) * (1 + R * L₁) * (‖a₁ - a₂‖ + ‖u₁ - u₂‖) := by
  have h1 : |evalNet σ η a₁ u₁ x - evalNet σ η a₂ u₁ x| ≤ Real.sqrt (m + 1) * ‖a₁ - a₂‖ :=
    (by simp only [evalNet_apply, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring :
      evalNet σ η a₁ u₁ x - evalNet σ η a₂ u₁ x = evalNet σ η (a₁ - a₂) u₁ x) ▸
      abs_evalNet_le_sqrt_norm hσ η (a₁ - a₂) u₁ x
  have hs_a₂ : ∑ k : Fin m, |a₂ k.succ| ≤ Real.sqrt (m + 1) * R := by
    have ha₂_sum := sum_abs_le_sqrt_mul_norm a₂
    rw [Fin.sum_univ_succ, Nat.cast_add, Nat.cast_one] at ha₂_sum
    linarith [abs_nonneg (a₂ 0), mul_le_mul_of_nonneg_left ha₂ (Real.sqrt_nonneg (m + 1 : ℝ))]
  have h2 : |evalNet σ η a₂ u₁ x - evalNet σ η a₂ u₂ x| ≤
      Real.sqrt (m + 1) * R * L₁ * ‖u₁ - u₂‖ := by
    simp only [evalNet_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    calc |∑ k : Fin m, a₂ k.succ * (sigmaEta σ η (x - u₁ k) - sigmaEta σ η (x - u₂ k))|
        ≤ ∑ k : Fin m, |a₂ k.succ| * (L₁ * ‖u₁ - u₂‖) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ((hlip₁ _ _).trans ?_) (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left
              (by simpa [PiLp.sub_apply, sub_sub_sub_cancel_left, abs_sub_comm] using
                abs_coord_le_norm (u₁ - u₂) k) hL₁)
      _ = (∑ k : Fin m, |a₂ k.succ|) * (L₁ * ‖u₁ - u₂‖) := (Finset.sum_mul _ _ _).symm
      _ ≤ Real.sqrt (m + 1) * R * L₁ * ‖u₁ - u₂‖ :=
          (mul_le_mul_of_nonneg_right hs_a₂ (by positivity)).trans_eq (by ring)
  calc |evalNet σ η a₁ u₁ x - evalNet σ η a₂ u₂ x|
      ≤ |evalNet σ η a₁ u₁ x - evalNet σ η a₂ u₁ x| +
          |evalNet σ η a₂ u₁ x - evalNet σ η a₂ u₂ x| := abs_sub_le _ _ _
    _ ≤ Real.sqrt (m + 1) * ‖a₁ - a₂‖ + Real.sqrt (m + 1) * R * L₁ * ‖u₁ - u₂‖ :=
        add_le_add h1 h2
    _ ≤ Real.sqrt (m + 1) * (1 + R * L₁) * ‖a₁ - a₂‖ +
          Real.sqrt (m + 1) * (1 + R * L₁) * ‖u₁ - u₂‖ := by
        have hRL : 0 ≤ R * L₁ := mul_nonneg hR hL₁
        have hs : 0 ≤ Real.sqrt (m + 1) := Real.sqrt_nonneg _
        refine add_le_add (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hs (le_add_of_nonneg_right hRL)) (norm_nonneg _)) ?_
        rw [mul_assoc (Real.sqrt (m + 1)) R L₁]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (a := R * L₁) zero_le_one) hs) (norm_nonneg _)
    _ = Real.sqrt (m + 1) * (1 + R * L₁) * (‖a₁ - a₂‖ + ‖u₁ - u₂‖) := by ring

/-- Quantitative Lipschitz estimate for $u$-gradients of $L_\eta$ in $(a, u)$ for
$\|a_1\|, \|a_2\| \le R$. -/
theorem norm_gradient_u_loss_sub_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a₁ a₂ : WeightVec m} {u₁ u₂ : PosVec m},
      ‖a₁‖ ≤ R → ‖a₂‖ ≤ R →
      ‖gradient (fun u' ↦ loss σ η fStar a₁ u') u₁ -
        gradient (fun u' ↦ loss σ η fStar a₂ u') u₂‖ ≤
        C * (‖a₁ - a₂‖ + ‖u₁ - u₂‖) := by
  obtain ⟨L₁, hL₁, hderiv_bd, hlip₁⟩ := exists_lip_sigmaEta hσ hη
  obtain ⟨L₂, hL₂, hlip₂⟩ := exists_lip_deriv_sigmaEta hσ hη
  have hM := nonneg_M_of_mem_piecewiseConstantClass hf
  let B := Real.sqrt (m + 1) * R + M; let C_eval := Real.sqrt (m + 1) * (1 + R * L₁)
  let C_u := B + R * (L₂ * B + L₁ * C_eval); have hB : 0 ≤ B := by positivity
  refine ⟨Real.sqrt m * C_u, by positivity, fun {a₁ a₂ u₁ u₂} ha₁ ha₂ ↦ ?_⟩
  refine (norm_le_sqrt_mul_of_coord_le _ (C := C_u * (‖a₁ - a₂‖ + ‖u₁ - u₂‖))
    (by positivity) fun k ↦ ?_).trans_eq (by ring)
  rw [PiLp.sub_apply, gradient_loss_u hσ hη hf a₁ u₁, gradient_loss_u hσ hη hf a₂ u₂]
  let g₁ : ℝ → ℝ := fun x ↦ deriv (sigmaEta σ η) (x - u₁ k)
  let g₂ : ℝ → ℝ := fun x ↦ deriv (sigmaEta σ η) (x - u₂ k)
  let I₁ := ∫ x in (0 : ℝ)..1, g₁ x * (evalNet σ η a₁ u₁ x - fStar x)
  let I₂ := ∫ x in (0 : ℝ)..1, g₂ x * (evalNet σ η a₂ u₂ x - fStar x)
  have hcont_g (u : PosVec m) : Continuous (fun x ↦ deriv (sigmaEta σ η) (x - u k)) :=
    (continuous_deriv_sigmaEta hσ hη).comp (continuous_sub_right (u k))
  have hint_gφ (a : WeightVec m) (u : PosVec m) (ha : ‖a‖ ≤ R) : IntervalIntegrable
      (fun x ↦ deriv (sigmaEta σ η) (x - u k) * (evalNet σ η a u x - fStar x)) volume 0 1 :=
    intervalIntegrable_zero_one_of_bound ((hcont_g u).aestronglyMeasurable.mul
      ((continuous_evalNet_x hσ hη a u).aestronglyMeasurable.sub
        (aestronglyMeasurable_fStar_Ioc hf)))
      ((hae_abs_evalNet_sub_fStar (η := η) hσ hf ha u).mono fun x hx ↦
        by rw [abs_mul]; exact mul_le_mul (hderiv_bd _) hx (abs_nonneg _) hL₁)
  have hI₁ : |I₁| ≤ B := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans <|
    (intervalIntegral.integral_mono_ae_restrict zero_le_one (hint_gφ a₁ u₁ ha₁).abs
      (((hcont_g u₁).intervalIntegrable 0 1).mul_const B)
      ((hae_abs_evalNet_sub_fStar (η := η) hσ hf ha₁ u₁).mono fun x hx ↦ by
        dsimp only
        rw [abs_mul, abs_of_nonneg (deriv_sigmaEta_nonneg hσ hη _)]
        exact mul_le_mul_of_nonneg_left hx (deriv_sigmaEta_nonneg hσ hη _))).trans <| by
      rw [intervalIntegral.integral_mul_const, mul_comm]
      exact (mul_le_mul_of_nonneg_left (integral_deriv_sigmaEta_Icc_le_one hσ hη (u₁ k))
        hB).trans_eq (mul_one B)
  let rhs := (L₂ * B + L₁ * C_eval) * (‖a₁ - a₂‖ + ‖u₁ - u₂‖)
  have hI_diff : |I₁ - I₂| ≤ rhs := by
    rw [← intervalIntegral.integral_sub (hint_gφ a₁ u₁ ha₁) (hint_gφ a₂ u₂ ha₂)]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      ((intervalIntegral.integral_mono_ae_restrict zero_le_one
        ((hint_gφ a₁ u₁ ha₁).sub (hint_gφ a₂ u₂ ha₂)).abs
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ rhs) volume 0 1) ?_).trans_eq
        (by simp))
    filter_upwards [hae_abs_evalNet_sub_fStar (η := η) hσ hf ha₁ u₁] with x hx
    rw [show g₁ x * (evalNet σ η a₁ u₁ x - fStar x) - g₂ x * (evalNet σ η a₂ u₂ x - fStar x) =
      (g₁ x - g₂ x) * (evalNet σ η a₁ u₁ x - fStar x) +
        g₂ x * (evalNet σ η a₁ u₁ x - evalNet σ η a₂ u₂ x) by ring]
    have hg_diff : |g₁ x - g₂ x| ≤ L₂ * ‖u₁ - u₂‖ := (hlip₂ _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa [PiLp.sub_apply, sub_sub_sub_cancel_left, abs_sub_comm] using
        abs_coord_le_norm (u₁ - u₂) k) hL₂)
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul hg_diff hx (abs_nonneg _) (by positivity),
      mul_le_mul (hderiv_bd (x - u₂ k)) (abs_evalNet_sub_le (a₁ := a₁) (u₁ := u₁)
        (u₂ := u₂) hσ hL₁ hR hlip₁ ha₂ x) (abs_nonneg _) hL₁,
      mul_nonneg hL₂ hB, norm_nonneg (a₁ - a₂)]
  have ha_k : |a₁ k.succ - a₂ k.succ| ≤ ‖a₁ - a₂‖ := by
    simpa [PiLp.sub_apply] using abs_coord_le_norm (a₁ - a₂) k.succ
  rw [show -a₁ k.succ * I₁ - (-a₂ k.succ * I₂) =
    -(a₁ k.succ - a₂ k.succ) * I₁ - a₂ k.succ * (I₁ - I₂) from by ring]
  calc |-(a₁ k.succ - a₂ k.succ) * I₁ - a₂ k.succ * (I₁ - I₂)|
      ≤ |a₁ k.succ - a₂ k.succ| * |I₁| + |a₂ k.succ| * |I₁ - I₂| :=
        (abs_sub _ _).trans (add_le_add (by rw [abs_mul, abs_neg]) (by rw [abs_mul]))
    _ ≤ (‖a₁ - a₂‖ + ‖u₁ - u₂‖) * B + R * rhs :=
        add_le_add ((mul_le_mul ha_k hI₁ (abs_nonneg _) (norm_nonneg _)).trans
          (by nlinarith [norm_nonneg (u₁ - u₂)]))
          (mul_le_mul ((abs_coord_le_norm a₂ k.succ).trans ha₂) hI_diff (abs_nonneg _) hR)
    _ = C_u * (‖a₁ - a₂‖ + ‖u₁ - u₂‖) := by simp only [C_u, rhs]; ring

private lemma fin_succ_succ_cases {m : ℕ} (r : Fin (m + 2)) :
    r = 0 ∨ (∃ k : Fin m, r = k.castSucc.succ) ∨ r = Fin.last (m + 1) := by
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨p, rfl⟩
  · exact Or.inl rfl
  · rcases Fin.eq_castSucc_or_eq_last p with ⟨k, rfl⟩ | rfl <;> simp [Fin.succ_last]

private lemma coord_gap_of_ne {m : ℕ} {η : ℝ} {w : PosVec m} (hw : w ∈ validPosSet η)
    {p q : Fin m} (hpq : p ≠ q) : 2 * η < |w p - w q| := by
  simpa [extPos_castSucc_succ] using lt_neuronGap_iff.mp (mem_validPosSet_iff.mp hw).2
    p.castSucc.succ q.castSucc.succ fun hc ↦ hpq (Fin.ext (by
      have := congrArg Fin.val hc; simp only [Fin.val_succ, Fin.val_castSucc] at this; omega))

private lemma convex_chamber {m : ℕ} {η : ℝ} (hη : 0 < η) {u₀ : PosVec m}
    (hu₀ : u₀ ∈ validPosSet η) :
    Convex ℝ {w ∈ validPosSet η | ∀ r s : Fin m, u₀ r < u₀ s → w r < w s} := by
  intro w₁ hw₁ w₂ hw₂ t₁ t₂ ht₁ ht₂ hsum
  have hcube : (t₁ • w₁ + t₂ • w₂) ∈ unitCubePos m := mem_unitCubePos_iff.mpr fun k ↦ by
    have hk1 := mem_unitCubePos_iff.mp (mem_validPosSet_iff.mp hw₁.1).1 k
    have hk2 := mem_unitCubePos_iff.mp (mem_validPosSet_iff.mp hw₂.1).1 k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hk1.1, hk2.1], by nlinarith [hk1.2, hk2.2]⟩
  have hord : ∀ r s : Fin m, u₀ r < u₀ s → (t₁ • w₁ + t₂ • w₂) r < (t₁ • w₁ + t₂ • w₂) s :=
    fun r s hrs ↦ by
      have h1 := hw₁.2 r s hrs; have h2 := hw₂.2 r s hrs
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ht₁ with rfl | _ <;> nlinarith
  have hext_conv (i : Fin (m + 2)) :
      extPos η (t₁ • w₁ + t₂ • w₂) i = t₁ * extPos η w₁ i + t₂ * extPos η w₂ i := by
    rcases fin_succ_succ_cases i with rfl | ⟨k, rfl⟩ | rfl <;>
      simp [extPos_zero, extPos_castSucc_succ, extPos_last] <;> nlinarith
  have hext_ord : ∀ i j : Fin (m + 2),
      extPos η w₁ i < extPos η w₁ j → extPos η w₂ i < extPos η w₂ j := fun i j hij ↦ by
    have hbd (w : PosVec m) (hw : w ∈ validPosSet η) (k : Fin m) :=
      coord_mem_Ioo_of_mem_validPosSet hη.le hw k
    rcases fin_succ_succ_cases i with rfl | ⟨k₁, rfl⟩ | rfl <;>
      rcases fin_succ_succ_cases j with rfl | ⟨k₂, rfl⟩ | rfl <;>
      simp only [extPos_zero, extPos_castSucc_succ, extPos_last] at hij ⊢
    · exact absurd hij (lt_irrefl _)
    · linarith [hη, (hbd _ hw₂.1 k₂).1]
    · linarith [hη]
    · linarith [hη, (hbd _ hw₁.1 k₁).1]
    · by_contra hge; push Not at hge
      have hgap0 :=
        coord_gap_of_ne hu₀ (p := k₁) (q := k₂) (by rintro rfl; exact lt_irrefl _ hij)
      rcases lt_trichotomy (u₀ k₁) (u₀ k₂) with hu12 | hu_eq | hu21
      · linarith [hw₂.2 k₁ k₂ hu12]
      · rw [hu_eq, sub_self, abs_zero] at hgap0; linarith
      · linarith [hw₁.2 k₂ k₁ hu21]
    · linarith [hη, (hbd _ hw₂.1 k₁).2]
    · linarith [hη]
    · linarith [hη, (hbd _ hw₁.1 k₂).2]
    · exact absurd hij (lt_irrefl _)
  have hcomb {a₁ a₂ b₁ b₂ : ℝ} (ha : 2 * η < a₂ - a₁) (hb : 2 * η < b₂ - b₁) :
      2 * η < (t₁ * a₂ + t₂ * b₂) - (t₁ * a₁ + t₂ * b₁) := by
    rcases eq_or_lt_of_le ht₁ with rfl | ht1_pos
    · rw [show t₂ = 1 by linarith]; linarith
    · linarith [mul_lt_mul_of_pos_left ha ht1_pos, mul_le_mul_of_nonneg_left hb.le ht₂,
        show t₁ * (2 * η) + t₂ * (2 * η) = 2 * η by rw [← add_mul, hsum, one_mul]]
  refine ⟨mem_validPosSet_iff.mpr ⟨hcube, lt_neuronGap_iff.mpr fun i j hij ↦ ?_⟩, hord⟩
  have h1 := lt_neuronGap_iff.mp (mem_validPosSet_iff.mp hw₁.1).2 i j hij
  have h2 := lt_neuronGap_iff.mp (mem_validPosSet_iff.mp hw₂.1).2 i j hij
  rw [hext_conv i, hext_conv j]
  rcases lt_trichotomy (extPos η w₁ i) (extPos η w₁ j) with hlt | heq | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at h1
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hext_ord i j hlt))] at h2
    exact (hcomb h1 h2).trans_le ((le_abs_self _).trans (by rw [abs_sub_comm]))
  · rw [heq, sub_self, abs_zero] at h1; linarith
  · rw [abs_of_pos (sub_pos.mpr hgt)] at h1
    rw [abs_of_pos (sub_pos.mpr (hext_ord j i hgt))] at h2
    exact (hcomb h1 h2).trans_le (le_abs_self _)

/-- Proposition 2 (`\label{prop:good-definition-fast-slow}`, `main.tex:386-388, 1067-1079`):
for $\eta > 0$, $G(u) = \nabla_u L_\eta(a_\eta^*(u), u)$ is globally Lipschitz on
$\mathcal{U}_\eta$. -/
theorem lipschitzOnWith_slowGradMap {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    ∃ K : ℝ≥0, LipschitzOnWith K (slowGradMap (m := m) σ η fStar) (validPosSet (m := m) η) := by
  have hM := nonneg_M_of_mem_piecewiseConstantClass hf
  let R := 4 * M * Real.sqrt (m + 1) / η; have hR : 0 ≤ R := by positivity
  have ha_bd : ∀ w ∈ validPosSet (m := m) η, ‖aStar σ η fStar w‖ ≤ R := fun w hw ↦ by
    have hgap := (mem_validPosSet_iff.mp hw).2
    exact (norm_aStar_le_of_mem_validPosSet hσ hη.le hf hw).trans
      ((div_le_div_iff₀ (by linarith) hη).mpr
        (by nlinarith [mul_nonneg hM (Real.sqrt_nonneg (m + 1 : ℝ))]))
  let L_a := (4 / η) * (2 * (m + 1 : ℝ) * R + M)
  obtain ⟨C, hC, hgrad_sub⟩ := norm_gradient_u_loss_sub_le (m := m) hσ hη hf hR
  let B_G := Real.sqrt (m + 1) * R ^ 2 + M * R
  refine ⟨Real.toNNReal (max (C * (L_a + 1)) (B_G / η)),
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  by_cases hsame : ∀ r s : Fin m, u r < u s → v r < v s
  · have hfderiv_bd : ∀ w ∈ {w ∈ validPosSet η | ∀ r s : Fin m, u r < u s → w r < w s},
        ‖fderiv ℝ (aStar σ η fStar) w‖ ≤ L_a := fun w ⟨hw, _⟩ ↦ by
      have hgap := (mem_validPosSet_iff.mp hw).2
      exact (norm_fderiv_aStar_le hσ hη hf hw).trans (mul_le_mul
        (by rw [div_le_div_iff₀ (by linarith) hη]; linarith)
        (by nlinarith [ha_bd w hw]) (by positivity) (by positivity))
    have ha_lip : ‖aStar σ η fStar u - aStar σ η fStar v‖ ≤ L_a * ‖u - v‖ := by
      simpa [norm_sub_rev] using (convex_chamber hη hu).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (hasFDerivAt_aStar_of_pos hσ hη hf (by exact hw.1)).differentiableAt)
        hfderiv_bd ⟨hu, fun _ _ h ↦ h⟩ ⟨hv, hsame⟩
    have hsg := hgrad_sub (u₁ := u) (u₂ := v) (ha_bd u hu) (ha_bd v hv)
    rw [← slowGradMap_apply, ← slowGradMap_apply] at hsg
    exact (hsg.trans (mul_le_mul_of_nonneg_left (add_le_add ha_lip le_rfl) hC)).trans
      ((by ring : C * (L_a * ‖u - v‖ + ‖u - v‖) = C * (L_a + 1) * ‖u - v‖).le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  · push Not at hsame; rcases hsame with ⟨r, s, hrs, hvsr⟩
    have hne : r ≠ s := by rintro rfl; exact lt_irrefl _ hrs
    have hrs_v : v s < v r := lt_of_le_of_ne hvsr fun heq ↦ by
      have h := coord_gap_of_ne hv hne; rw [heq, sub_self, abs_zero] at h; linarith
    have hgu := coord_gap_of_ne hu hne.symm; rw [abs_of_pos (sub_pos.mpr hrs)] at hgu
    have hgv := coord_gap_of_ne hv hne; rw [abs_of_pos (sub_pos.mpr hrs_v)] at hgv
    have hd (k : Fin m) : |u k - v k| ≤ ‖u - v‖ := by
      simpa [PiLp.sub_apply] using abs_coord_le_norm (u - v) k
    have hnorm_uv : 2 * η < ‖u - v‖ := by
      linarith [(le_abs_self _).trans (abs_sub_comm (u r) (v r) ▸ hd r),
        (le_abs_self _).trans (hd s)]
    have hsg_bd (w) (hw : w ∈ validPosSet (m := m) η) : ‖slowGradMap σ η fStar w‖ ≤ B_G := by
      rw [slowGradMap_apply]; have haw := ha_bd w hw
      exact (norm_gradient_u_loss_le hσ hη hf (aStar σ η fStar w) w).trans (add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) haw 2) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left haw hM))
    exact ((norm_sub_le _ _).trans (by linarith [hsg_bd u hu, hsg_bd v hv])).trans
      (((by field_simp [hη.ne'] : 2 * B_G = (B_G / η) * (2 * η)).le.trans
        (mul_le_mul_of_nonneg_left hnorm_uv.le (by positivity))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-- Local Lipschitzness of the reduced slow gradient map $G(u) = \nabla_u L_\eta(a_\eta^*(u), u)$
on $\mathcal{U}_\eta$ for $\eta > 0$. -/
theorem locallyLipschitzOn_slowGradMap {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    LocallyLipschitzOn (validPosSet (m := m) η) (slowGradMap (m := m) σ η fStar) :=
  let ⟨K, hK⟩ := lipschitzOnWith_slowGradMap (m := m) hσ hη hf
  fun _ _ ↦ ⟨K, validPosSet η, self_mem_nhdsWithin, hK⟩

/-- Local Lipschitzness of the two-timescale limit vector field
$-(\nabla_u L_\eta)(a_\eta^*(u), u)$ on $\mathcal{U}_\eta$. -/
theorem locallyLipschitzOn_slowVectorField {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    LocallyLipschitzOn (validPosSet (m := m) η) (slowVectorField (m := m) σ η fStar) :=
  let ⟨K, hK⟩ := lipschitzOnWith_slowGradMap (m := m) hσ hη hf
  fun _ _ ↦ ⟨K, validPosSet η, self_mem_nhdsWithin, fun x hx y hy ↦ by
    simpa [slowVectorField_apply, edist_neg_neg] using hK hx hy⟩

end Papers.arxiv_2304_09576
