module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman proximal alternating linearized minimization algorithm for nonconvex and
   nonsmooth problems", arXiv:2306.07614 (v1), https://arxiv.org/abs/2306.07614v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07614.Convergence
public import Papers.arxiv_2306_07614.SignalRecovery

import Papers.arxiv_2306_07614.BregmanGenerators
import PaperLib.Optimization.FirstOrder.BregmanProximal
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Calculus.Gradient

/-!
# End-to-End TiBPALM Convergence for Sparse Signal Recovery

This module wires the general two-step inertial Bregman PALM convergence theorem
(`Papers.arxiv_2306_07614.tiBPALM_theorem31`) to the $L_{1/2}$-regularized sparse signal
recovery splitting model (Section 4.2, Eq. `(4.3)`, lines 898–954) of Chenzheng Guo and Jing Zhao,
*"Two-step inertial Bregman proximal alternating linearized minimization algorithm for nonconvex and
nonsmooth problems"*, `arXiv:2306.07614v1`, under standard Lean axioms:

- `Papers.arxiv_2306_07614.isKLFunction_benefitFun_signalRecoverySplitObj43`:
  semialgebraic Kurdyka–Łojasiewicz regularity of `benefitFun (twoBlockObj f Q g) α₁ α₂` for the
  signal-recovery split objective `(4.3)`.
- `Papers.arxiv_2306_07614.exists_signalRecovery_tiBPALM_converges`:
  joint intended-domain convergence theorem combining `exists_tiBPALMSeq`,
  `isMinOn_signalXSubproblemObj_iff`, `isMinOn_signalYSubproblemObj_exact`,
  `isCoercive_signalRecoverySplitObj43`, `strongConvexOn_anisotropicQuadGen`,
  `lipschitzWith_gradient_anisotropicQuadGen`, `isKLFunction_benefitFun_signalRecoverySplitObj43`,
  and `tiBPALM_theorem31`.
- `Papers.arxiv_2306_07614.exists_nondegenerate_signalRecovery_tiBPALM_witness`:
  explicit non-degenerate witness under the numerical parameters of Section 4.2 (`μ = 2`,
  `lam = 1.5`, `γ = 0.2`, `η > 0`, `‖A‖ ≤ 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07614

open Filter Matrix MvPolynomial Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

/-! ### Semialgebraic KL regularity of the benefit function for Eq. `(4.3)` -/

private noncomputable def signalThreeStepEquiv (m : ℕ) :
    (Fin (6 * m) → ℝ) ≃L[ℝ]
      ThreeStepSpace (TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))) :=
  let e1 : (Fin (m + m) → ℝ) ≃ₗ[ℝ]
      TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun w ↦ twoBlockMk (WithLp.toLp 2 fun j ↦ w (Fin.castAdd m j))
        (WithLp.toLp 2 fun j ↦ w (Fin.natAdd m j))
      invFun := fun z ↦ Fin.addCases (twoBlockFst z).ofLp (twoBlockSnd z).ofLp
      left_inv := fun w ↦ funext (Fin.addCases
        (fun j ↦ by simp only [twoBlockFst_mk]; exact Fin.addCases_left j)
        (fun j ↦ by simp only [twoBlockSnd_mk]; exact Fin.addCases_right j))
      right_inv := fun z ↦ by
        apply twoBlockSpace_ext
        · rw [twoBlockFst_mk]; ext j; exact @Fin.addCases_left m m (fun _ ↦ ℝ)
            (twoBlockFst z).ofLp (twoBlockSnd z).ofLp j
        · rw [twoBlockSnd_mk]; ext j; exact @Fin.addCases_right m m (fun _ ↦ ℝ)
            (twoBlockFst z).ofLp (twoBlockSnd z).ofLp j
      map_add' := fun _ _ ↦ by
        apply twoBlockSpace_ext
        · simp only [twoBlockFst_add, twoBlockFst_mk]
          apply WithLp.ofLp_injective 2; ext j; rfl
        · simp only [twoBlockSnd_add, twoBlockSnd_mk]
          apply WithLp.ofLp_injective 2; ext j; rfl
      map_smul' := fun c u ↦ by
        apply twoBlockSpace_ext
        · simp only [twoBlockMk_def, twoBlockFst_def, RingHom.id_apply]
          apply WithLp.ofLp_injective 2; ext j; rfl
        · simp only [twoBlockMk_def, twoBlockSnd_def, RingHom.id_apply]
          apply WithLp.ofLp_injective 2; ext j; rfl }
  let e6 : (Fin (6 * m) → ℝ) ≃ₗ[ℝ]
      (Fin (m + m) → ℝ) × (Fin (m + m) → ℝ) × (Fin (m + m) → ℝ) :=
    { toFun := fun w ↦
        (fun i ↦ w (i.castLE (by omega)),
         fun i ↦ w ⟨(m + m) + i.1, by omega⟩,
         fun i ↦ w ⟨2 * (m + m) + i.1, by omega⟩)
      invFun := fun p i ↦
        if h1 : i.1 < m + m then p.1 ⟨i.1, h1⟩
        else if h2 : i.1 < 2 * (m + m) then p.2.1 ⟨i.1 - (m + m), by omega⟩
        else p.2.2 ⟨i.1 - 2 * (m + m), by omega⟩
      left_inv := fun w ↦ funext fun i ↦ by
        dsimp only
        split_ifs with h1 h2
        · rfl
        · congr 1; ext; dsimp only; omega
        · congr 1; ext; dsimp only; omega
      right_inv := fun ⟨u, v, w⟩ ↦ by
        ext i
        · simp [Fin.castLE, show i.1 < m + m from i.isLt]
        · have hi1 : ¬ ((m + m) + i.1 < m + m) := by omega
          have hi2 : (m + m) + i.1 < 2 * (m + m) := by omega
          simp [hi1, hi2]
        · have hi1 : ¬ (2 * (m + m) + i.1 < m + m) := by omega
          have hi2 : ¬ (2 * (m + m) + i.1 < 2 * (m + m)) := by omega
          simp [hi1, hi2]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e3 : ((Fin (m + m) → ℝ) × (Fin (m + m) → ℝ) × (Fin (m + m) → ℝ)) ≃ₗ[ℝ]
      ThreeStepSpace (TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))) :=
    { toFun := fun p ↦ threeStepMk (e1 p.1) (e1 p.2.1) (e1 p.2.2)
      invFun := fun p ↦
        (e1.symm (threeStepFst p), e1.symm (threeStepSnd p), e1.symm (threeStepTrd p))
      left_inv := fun ⟨u, v, w⟩ ↦ by simp
      right_inv := fun p ↦ by simp [threeStepMk_eta]
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, threeStepMk_def]
        apply WithLp.ofLp_injective 2
        rw [WithLp.ofLp_toLp, WithLp.ofLp_add]
        rfl
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, threeStepMk_def, RingHom.id_apply]
        apply WithLp.ofLp_injective 2
        rw [WithLp.ofLp_toLp, WithLp.ofLp_smul]
        rfl }
  LinearEquiv.toContinuousLinearEquiv (e6.trans e3)

private lemma signalThreeStepEquiv_coords {m : ℕ} (w : Fin (6 * m) → ℝ) (j : Fin m) :
    twoBlockFst (threeStepFst (signalThreeStepEquiv m w)) j = w ⟨j.1, by omega⟩ ∧
      twoBlockSnd (threeStepFst (signalThreeStepEquiv m w)) j = w ⟨m + j.1, by omega⟩ ∧
      twoBlockFst (threeStepSnd (signalThreeStepEquiv m w)) j = w ⟨(m + m) + j.1, by omega⟩ ∧
      twoBlockSnd (threeStepSnd (signalThreeStepEquiv m w)) j =
        w ⟨(m + m) + (m + j.1), by omega⟩ ∧
      twoBlockFst (threeStepTrd (signalThreeStepEquiv m w)) j = w ⟨2 * (m + m) + j.1, by omega⟩ ∧
      twoBlockSnd (threeStepTrd (signalThreeStepEquiv m w)) j =
        w ⟨2 * (m + m) + (m + j.1), by omega⟩ := by
  have h : signalThreeStepEquiv m w = threeStepMk
      (twoBlockMk (WithLp.toLp 2 fun k : Fin m ↦ w ((Fin.castAdd m k).castLE (by omega)))
        (WithLp.toLp 2 fun k : Fin m ↦ w ((Fin.natAdd m k).castLE (by omega))))
      (twoBlockMk (WithLp.toLp 2 fun k : Fin m ↦ w ⟨(m + m) + (Fin.castAdd m k).1, by omega⟩)
        (WithLp.toLp 2 fun k : Fin m ↦ w ⟨(m + m) + (Fin.natAdd m k).1, by omega⟩))
      (twoBlockMk
        (WithLp.toLp 2 fun k : Fin m ↦ w ⟨2 * (m + m) + (Fin.castAdd m k).1, by omega⟩)
        (WithLp.toLp 2 fun k : Fin m ↦ w ⟨2 * (m + m) + (Fin.natAdd m k).1, by omega⟩)) := rfl
  rw [h, threeStepFst_mk, threeStepSnd_mk, threeStepTrd_mk, twoBlockFst_mk, twoBlockSnd_mk,
    twoBlockFst_mk, twoBlockSnd_mk, twoBlockFst_mk, twoBlockSnd_mk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact congrArg w (Fin.ext (by simp only [Fin.val_castLE, Fin.val_castAdd, Fin.val_natAdd]))

/-- The benefit function Eq. `(3.3)` attached to the signal-recovery split objective Eq. `(4.3)` is
proper, lower semicontinuous, and satisfies the Kurdyka–Łojasiewicz property (`IsKLFunction`). -/
theorem isKLFunction_benefitFun_signalRecoverySplitObj43 {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n)) (η γ α₁ α₂ : ℝ) :
    IsKLFunction (benefitFun
      (twoBlockObj (fun x ↦ (signalDataFit A b x : EReal))
        (fun z ↦ (γ / 2) * ‖twoBlockFst z - twoBlockSnd z‖ ^ 2)
        (fun y ↦ ((η * lHalfPenalty y : ℝ) : EReal)))
      α₁ α₂) := by
  let f : EuclideanSpace ℝ (Fin m) → EReal := fun x ↦ (signalDataFit A b x : EReal)
  let Q : TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun z ↦ (γ / 2) * ‖twoBlockFst z - twoBlockSnd z‖ ^ 2
  let g : EuclideanSpace ℝ (Fin m) → EReal := fun y ↦ ((η * lHalfPenalty y : ℝ) : EReal)
  let L := twoBlockObj f Q g
  let H := benefitFun L α₁ α₂
  have hL_eq : L = signalRecoverySplitObj43 A b η γ := by
    ext z
    dsimp only [L, f, Q, g]
    rw [twoBlockObj_apply, signalRecoverySplitObj43_eq_add, twoBlockFst_def, twoBlockSnd_def]
  obtain ⟨hL_prop, hL_lsc⟩ :=
    isProperPotential_and_lowerSemicontinuous_signalRecoverySplitObj43 A b η γ
  rw [← hL_eq] at hL_prop hL_lsc
  obtain ⟨hH_prop, hH_lsc⟩ := isProperPotential_and_lsc_benefitFun hL_prop hL_lsc α₁ α₂
  rw [isKLFunction_iff_isSubdiffKLFun hH_prop hH_lsc]
  let e := signalThreeStepEquiv m
  let idx00 (j : Fin m) : Fin (6 * m) := ⟨j.1, by omega⟩
  let idx01 (j : Fin m) : Fin (6 * m) := ⟨m + j.1, by omega⟩
  let idx10 (j : Fin m) : Fin (6 * m) := ⟨(m + m) + j.1, by omega⟩
  let idx11 (j : Fin m) : Fin (6 * m) := ⟨(m + m) + (m + j.1), by omega⟩
  let idx20 (j : Fin m) : Fin (6 * m) := ⟨2 * (m + m) + j.1, by omega⟩
  let idx21 (j : Fin m) : Fin (6 * m) := ⟨2 * (m + m) + (m + j.1), by omega⟩
  let P : MvPolynomial (Fin (6 * m)) ℝ :=
    C (1 / 2 : ℝ) * (∑ i : Fin n, (∑ j : Fin m, C (A i j) * X (idx00 j) - C (b i)) ^ 2) +
      C (γ / 2) * ∑ j : Fin m, (X (idx00 j) - X (idx01 j)) ^ 2 +
      C ((α₁ + α₂) / 2) *
        ((∑ j : Fin m, (X (idx00 j) - X (idx10 j)) ^ 2) +
          (∑ j : Fin m, (X (idx01 j) - X (idx11 j)) ^ 2)) +
      C (α₂ / 2) *
        ((∑ j : Fin m, (X (idx10 j) - X (idx20 j)) ^ 2) +
          (∑ j : Fin m, (X (idx11 j) - X (idx21 j)) ^ 2))
  let projY : (Fin (6 * m) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun w ↦ twoBlockSnd (threeStepFst (e w))
      map_add' := fun u v ↦ by
        simp only [map_add, threeStepFst_def, twoBlockSnd_def]
        rfl
      map_smul' := fun c u ↦ by
        simp only [map_smul, threeStepFst_def, twoBlockSnd_def]
        rfl }
  refine VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e ?_
  have hcomp : H ∘ e = fun w : Fin (6 * m) → ℝ ↦
      (MvPolynomial.eval w P : EReal) + ((η * lHalfPenalty (projY w) : ℝ) : EReal) := by
    ext w
    simp only [Function.comp_apply, H, benefitFun_apply, L, twoBlockObj_apply, f, Q, g]
    have h00 : ∀ j : Fin m, twoBlockFst (threeStepFst (e w)) j = w (idx00 j) := fun j ↦
      (signalThreeStepEquiv_coords w j).1
    have h01 : ∀ j : Fin m, twoBlockSnd (threeStepFst (e w)) j = w (idx01 j) := fun j ↦
      (signalThreeStepEquiv_coords w j).2.1
    have h10 : ∀ j : Fin m, twoBlockFst (threeStepSnd (e w)) j = w (idx10 j) := fun j ↦
      (signalThreeStepEquiv_coords w j).2.2.1
    have h11 : ∀ j : Fin m, twoBlockSnd (threeStepSnd (e w)) j = w (idx11 j) := fun j ↦
      (signalThreeStepEquiv_coords w j).2.2.2.1
    have h20 : ∀ j : Fin m, twoBlockFst (threeStepTrd (e w)) j = w (idx20 j) := fun j ↦
      (signalThreeStepEquiv_coords w j).2.2.2.2.1
    have h21 : ∀ j : Fin m, twoBlockSnd (threeStepTrd (e w)) j = w (idx21 j) := fun j ↦
      (signalThreeStepEquiv_coords w j).2.2.2.2.2
    have hfit : signalDataFit A b (twoBlockFst (threeStepFst (e w))) =
        (1 / 2 : ℝ) * ∑ i : Fin n,
          (∑ j : Fin m, A i j * w (idx00 j) - b i) ^ 2 := by
      rw [signalDataFit_apply, EuclideanSpace.norm_sq_eq]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs, h00]
    have hQ : ‖twoBlockFst (threeStepFst (e w)) - twoBlockSnd (threeStepFst (e w))‖ ^ 2 =
        ∑ j : Fin m, (w (idx00 j) - w (idx01 j)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs, h00, h01]
    have hd1 : ‖threeStepFst (e w) - threeStepSnd (e w)‖ ^ 2 =
        (∑ j : Fin m, (w (idx00 j) - w (idx10 j)) ^ 2) +
          (∑ j : Fin m, (w (idx01 j) - w (idx11 j)) ^ 2) := by
      rw [← twoBlockMk_eta (threeStepFst (e w)), ← twoBlockMk_eta (threeStepSnd (e w)),
        twoBlockMk_sub, norm_twoBlockMk_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
      · simp [Real.norm_eq_abs, sq_abs, h00, h10]
      · simp [Real.norm_eq_abs, sq_abs, h01, h11]
    have hd2 : ‖threeStepSnd (e w) - threeStepTrd (e w)‖ ^ 2 =
        (∑ j : Fin m, (w (idx10 j) - w (idx20 j)) ^ 2) +
          (∑ j : Fin m, (w (idx11 j) - w (idx21 j)) ^ 2) := by
      rw [← twoBlockMk_eta (threeStepSnd (e w)), ← twoBlockMk_eta (threeStepTrd (e w)),
        twoBlockMk_sub, norm_twoBlockMk_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
      · simp [Real.norm_eq_abs, sq_abs, h10, h20]
      · simp [Real.norm_eq_abs, sq_abs, h11, h21]
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    simp only [P, map_add, map_mul, map_sub, map_pow, map_sum, eval_C, eval_X, projY,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [hfit, hQ, hd1, hd2]
    ring
  rw [hcomp]
  exact VariationalAnalysis.isSemialgebraicEReal_add
    (VariationalAnalysis.isSemialgebraicEReal_mvPolynomial P)
    (isSemialgebraicEReal_const_mul_lHalfPenalty_comp_linearMap η projY)

/-! ### Smoothness and Lipschitz bounds of the splitting coupling `Q(x, y) = (γ/2) ‖x - y‖²` -/

private noncomputable def splitDiffCLM (m : ℕ) :
    TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) →L[ℝ]
      EuclideanSpace ℝ (Fin m) :=
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) :
    TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) →L[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))
  ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))).comp e) -
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))).comp e)

private lemma splitDiffCLM_apply {m : ℕ}
    (z : TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))) :
    splitDiffCLM m z = twoBlockFst z - twoBlockSnd z := by
  rw [twoBlockFst_def, twoBlockSnd_def]; rfl

private lemma contDiff_splitCoupling {m : ℕ} (γ : ℝ) :
    ContDiff ℝ ∞ (fun z : TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ↦
      (γ / 2) * ‖twoBlockFst z - twoBlockSnd z‖ ^ 2) := by
  have hQ : (fun z : TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ↦
      (γ / 2) * ‖twoBlockFst z - twoBlockSnd z‖ ^ 2) =
      fun z ↦ (γ / 2) * ‖splitDiffCLM m z‖ ^ 2 := by
    ext z; rw [splitDiffCLM_apply]
  rw [hQ]
  exact contDiff_const.mul ((splitDiffCLM m).contDiff.norm_sq ℝ)

private lemma hasGradientAt_splitCoupling {m : ℕ} (γ : ℝ)
    (z : TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))) :
    HasGradientAt
      (fun w : TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ↦
        (γ / 2) * ‖twoBlockFst w - twoBlockSnd w‖ ^ 2)
      (twoBlockMk (γ • (twoBlockFst z - twoBlockSnd z))
        (γ • (twoBlockSnd z - twoBlockFst z))) z := by
  have hQ : (fun w : TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ↦
      (γ / 2) * ‖twoBlockFst w - twoBlockSnd w‖ ^ 2) =
      fun w ↦ γ * ((1 / 2 : ℝ) * ‖splitDiffCLM m w‖ ^ 2) := by
    ext w; rw [splitDiffCLM_apply]; ring
  rw [hQ, hasGradientAt_iff_hasFDerivAt]
  have hd := ((hasFDerivAt_half_norm_sq (splitDiffCLM m z)).comp z
    (splitDiffCLM m).hasFDerivAt).const_mul γ
  refine hd.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, smul_eq_mul]
  rw [splitDiffCLM_apply z, splitDiffCLM_apply v, ← twoBlockMk_eta v, inner_twoBlockMk,
    twoBlockFst_mk, twoBlockSnd_mk, inner_smul_left, inner_smul_left,
    inner_sub_right (twoBlockFst z - twoBlockSnd z) (twoBlockFst v) (twoBlockSnd v),
    ← neg_sub (twoBlockFst z) (twoBlockSnd z), inner_neg_left]
  simp only [conj_trivial]
  ring

private lemma blockGradX_splitCoupling {m : ℕ} (γ : ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    blockGradX (fun z ↦ (γ / 2) * ‖twoBlockFst z - twoBlockSnd z‖ ^ 2) x y =
      γ • (x - y) := by
  have hg := (hasGradientAt_blockX
    (hasGradientAt_splitCoupling γ (twoBlockMk x y)).differentiableAt).gradient
  rw [(hasGradientAt_splitCoupling γ (twoBlockMk x y)).gradient, twoBlockFst_mk,
    twoBlockFst_mk, twoBlockSnd_mk] at hg
  simpa [blockGradX_apply] using hg

private lemma blockGradY_splitCoupling {m : ℕ} (γ : ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    blockGradY (fun z ↦ (γ / 2) * ‖twoBlockFst z - twoBlockSnd z‖ ^ 2) x y =
      γ • (y - x) := by
  have hg := (hasGradientAt_blockY
    (hasGradientAt_splitCoupling γ (twoBlockMk x y)).differentiableAt).gradient
  rw [(hasGradientAt_splitCoupling γ (twoBlockMk x y)).gradient, twoBlockSnd_mk,
    twoBlockFst_mk, twoBlockSnd_mk] at hg
  simpa [blockGradY_apply] using hg

private lemma hasBlockLipschitzGrad_splitCoupling {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) :
    HasBlockLipschitzGrad (fun z : TwoBlockSpace (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin m)) ↦ (γ / 2) * ‖twoBlockFst z - twoBlockSnd z‖ ^ 2)
      (fun _ ↦ γ) (fun _ ↦ γ) := by
  refine hasBlockLipschitzGrad_iff.2 ⟨fun y x₁ x₂ ↦ ?_, fun x y₁ y₂ ↦ ?_⟩
  · rw [blockGradX_splitCoupling, blockGradX_splitCoupling, ← smul_sub,
      show (x₁ - y) - (x₂ - y) = x₁ - x₂ by abel, norm_smul, Real.norm_of_nonneg hγ]
  · rw [blockGradY_splitCoupling, blockGradY_splitCoupling, ← smul_sub,
      show (y₁ - x) - (y₂ - x) = y₁ - y₂ by abel, norm_smul, Real.norm_of_nonneg hγ]

private lemma lipschitz_gradient_splitCoupling {m : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    ∀ s : Set (TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))),
      Bornology.IsBounded s →
        ∃ M > (0 : ℝ), ∀ z₁ ∈ s, ∀ z₂ ∈ s,
          ‖gradient (fun z ↦ (γ / 2) * ‖twoBlockFst z - twoBlockSnd z‖ ^ 2) z₁ -
              gradient (fun z ↦ (γ / 2) * ‖twoBlockFst z - twoBlockSnd z‖ ^ 2) z₂‖ ≤
            M * ‖z₁ - z₂‖ := fun _ _ ↦ by
  refine ⟨2 * γ, by positivity, fun z₁ _ z₂ _ ↦ ?_⟩
  rw [(hasGradientAt_splitCoupling γ z₁).gradient, (hasGradientAt_splitCoupling γ z₂).gradient,
    twoBlockMk_sub, ← smul_sub, ← smul_sub,
    show (twoBlockFst z₁ - twoBlockSnd z₁) - (twoBlockFst z₂ - twoBlockSnd z₂) =
      (twoBlockFst z₁ - twoBlockFst z₂) - (twoBlockSnd z₁ - twoBlockSnd z₂) by abel,
    show (twoBlockSnd z₁ - twoBlockFst z₁) - (twoBlockSnd z₂ - twoBlockFst z₂) =
      -((twoBlockFst z₁ - twoBlockFst z₂) - (twoBlockSnd z₁ - twoBlockSnd z₂)) by abel]
  have hsq : ‖twoBlockMk
      (γ • ((twoBlockFst z₁ - twoBlockFst z₂) - (twoBlockSnd z₁ - twoBlockSnd z₂)))
      (γ • (-((twoBlockFst z₁ - twoBlockFst z₂) - (twoBlockSnd z₁ - twoBlockSnd z₂))))‖ ^ 2 ≤
      (2 * γ * ‖z₁ - z₂‖) ^ 2 := by
    rw [norm_twoBlockMk_sq, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hγ.le]
    have hnorm := norm_le_norm_twoBlockMk (twoBlockFst z₁ - twoBlockFst z₂)
      (twoBlockSnd z₁ - twoBlockSnd z₂)
    rw [← twoBlockMk_sub, twoBlockMk_eta, twoBlockMk_eta] at hnorm
    have hsub : ‖(twoBlockFst z₁ - twoBlockFst z₂) - (twoBlockSnd z₁ - twoBlockSnd z₂)‖ ^ 2 ≤
        2 * ‖z₁ - z₂‖ ^ 2 := by
      have htri : ‖(twoBlockFst z₁ - twoBlockFst z₂) - (twoBlockSnd z₁ - twoBlockSnd z₂)‖ ≤
          ‖twoBlockFst z₁ - twoBlockFst z₂‖ + ‖twoBlockSnd z₁ - twoBlockSnd z₂‖ := norm_sub_le _ _
      have hsq2 : (‖twoBlockFst z₁ - twoBlockFst z₂‖ + ‖twoBlockSnd z₁ - twoBlockSnd z₂‖) ^ 2 ≤
          2 * ‖z₁ - z₂‖ ^ 2 := by
        have hz : ‖z₁ - z₂‖ ^ 2 =
            ‖twoBlockFst z₁ - twoBlockFst z₂‖ ^ 2 + ‖twoBlockSnd z₁ - twoBlockSnd z₂‖ ^ 2 := by
          simpa only [twoBlockFst_sub, twoBlockSnd_sub] using norm_twoBlockSpace_sq (z₁ - z₂)
        nlinarith [sq_nonneg (‖twoBlockFst z₁ - twoBlockFst z₂‖ -
          ‖twoBlockSnd z₁ - twoBlockSnd z₂‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq2
    nlinarith [sq_nonneg γ]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)

/-! ### Joint Section 4.2 sparse signal recovery convergence theorem and concrete witness -/

/-- Joint intended-domain convergence theorem for Algorithm 3.1 applied to the sparse signal
recovery split problem Eq. `(4.3)` with anisotropic quadratic Bregman generator
`φ₁(x) = anisotropicQuadGen μ A x` (`μ > s + γ` where `‖A x‖² ≤ s ‖x‖²`) and Euclidean
generator `φ₂(y) = (lam / 2) ‖y‖²` (`lam > γ`).

Existence of an infinite iterate sequence `(x, y)` from any initial pair `(x₀, y₀)` is combined
with the exact closed-form subproblem formulas (`signalXUpdate` and `exactHalfShrinkage`) and
global finite-length convergence (`Summable (fun k ↦ ‖z (k + 1) - z k‖)` and `z k → zStar`) to a
critical point `zStar ∈ criticalSet L` under standard Lean axioms. -/
theorem exists_signalRecovery_tiBPALM_converges {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    {η γ μ s lam α₁ α₂ : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hA : ∀ x : EuclideanSpace ℝ (Fin m), ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 ≤ s * ‖x‖ ^ 2)
    (hμ_pos : 0 < μ) (hθ₁ : γ < μ - s) (hθ₂ : γ < lam)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hstep : 2 * (α₁ + α₂) < min ((μ - s) - γ) (lam - γ))
    {α₁k β₁k α₂k β₂k : ℕ → ℝ}
    (hweights : ∀ k : ℕ, α₁k k ∈ Set.Icc 0 α₁ ∧ β₁k k ∈ Set.Icc 0 α₁ ∧
      α₂k k ∈ Set.Icc 0 α₂ ∧ β₂k k ∈ Set.Icc 0 α₂)
    (x₀ y₀ : EuclideanSpace ℝ (Fin m)) :
    let f : EuclideanSpace ℝ (Fin m) → EReal := fun x ↦ (signalDataFit A b x : EReal)
    let Q : TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) → ℝ :=
      fun z ↦ (γ / 2) * ‖twoBlockFst z - twoBlockSnd z‖ ^ 2
    let g : EuclideanSpace ℝ (Fin m) → EReal := fun y ↦ ((η * lHalfPenalty y : ℝ) : EReal)
    let L := twoBlockObj f Q g
    let H := benefitFun L α₁ α₂
    let φ₁ := anisotropicQuadGen μ A
    let φ₂ : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ (lam / 2) * ‖y‖ ^ 2
    ∃ (x y : ℕ → EuclideanSpace ℝ (Fin m))
      (zStar : TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))),
      x 0 = x₀ ∧ y 0 = y₀ ∧
      IsTiBPALMSeq f Q g φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y ∧
      (∀ k : ℕ, x (k + 1) = signalXUpdate A b μ γ (α₁k k) (α₂k k)
        (x k) (seqExt x₀ x₀ x (k + 1)) (seqExt x₀ x₀ x k) (y k)) ∧
      (∀ k : ℕ, IsMinOn (signalYSubproblemObj η γ lam (β₁k k) (β₂k k)
        (x (k + 1)) (y k) (seqExt y₀ y₀ y (k + 1)) (seqExt y₀ y₀ y k)) Set.univ (y (k + 1)) ∧
        IsMinOn (signalYSubproblemObj η γ lam (β₁k k) (β₂k k)
          (x (k + 1)) (y k) (seqExt y₀ y₀ y (k + 1)) (seqExt y₀ y₀ y k)) Set.univ
          (exactHalfShrinkage (2 * η / lam)
            (signalYCenter γ lam (β₁k k) (β₂k k)
              (x (k + 1)) (y k) (seqExt y₀ y₀ y (k + 1)) (seqExt y₀ y₀ y k)))) ∧
      SatisfiesH1 H ((min ((μ - s) - γ) (lam - γ) - 2 * (α₁ + α₂)) / 2)
        (twoBlockMk x₀ y₀) (twoBlockMk x₀ y₀) (fun k ↦ twoBlockMk (x k) (y k)) ∧
      (∃ bH : ℝ, SatisfiesH2 H bH
        (twoBlockMk x₀ y₀) (twoBlockMk x₀ y₀) (fun k ↦ twoBlockMk (x k) (y k))) ∧
      (∀ zTilde ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ twoBlockMk (x k) (y k)),
        SatisfiesH3 H (threeStepMk zTilde zTilde zTilde)
          (twoBlockMk x₀ y₀) (twoBlockMk x₀ y₀) (fun k ↦ twoBlockMk (x k) (y k))) ∧
      zStar ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ twoBlockMk (x k) (y k)) ∧
      Summable (fun k : ℕ ↦ ‖twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k)‖) ∧
      Tendsto (fun k : ℕ ↦ twoBlockMk (x k) (y k)) atTop (𝓝 zStar) ∧
      threeStepMk zStar zStar zStar ∈ criticalSet H ∧
      zStar ∈ criticalSet L := by
  intro f Q g L H φ₁ φ₂
  have hf_prop : VariationalAnalysis.IsProperPotential f :=
    VariationalAnalysis.isProperPotential_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hf_lsc : LowerSemicontinuous f :=
    (EReal.continuous_coe_iff.2 (contDiff_signalDataFit A b).continuous).lowerSemicontinuous
  have hf_bdd : ∃ mf : ℝ, ∀ x, (mf : EReal) ≤ f x :=
    ⟨0, fun x ↦ EReal.coe_nonneg.2 (signalDataFit_nonneg A b x)⟩
  have hg_prop : VariationalAnalysis.IsProperPotential g :=
    VariationalAnalysis.isProperPotential_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hg_lsc : LowerSemicontinuous g :=
    (EReal.continuous_coe_iff.2 (continuous_const.mul continuous_lHalfPenalty)).lowerSemicontinuous
  have hg_bdd : ∃ mg : ℝ, ∀ y, (mg : EReal) ≤ g y :=
    ⟨0, fun y ↦ EReal.coe_nonneg.2 (mul_nonneg hη.le (lHalfPenalty_nonneg y))⟩
  have hθ₁_pos : 0 < μ - s := by linarith
  have hθ₂_pos : 0 < lam := by linarith
  have hφ₁_sc : StrongConvexOn Set.univ (μ - s) φ₁ := strongConvexOn_anisotropicQuadGen μ s A hA
  have hφ₁_c1 : ContDiff ℝ 1 φ₁ := (contDiff_anisotropicQuadGen μ A).of_le (by simp)
  have hφ₂_eq : φ₂ = fun y : EuclideanSpace ℝ (Fin m) ↦ lam * ((1 / 2 : ℝ) * ‖y‖ ^ 2) :=
    funext fun y ↦ by dsimp only [φ₂]; ring
  have hφ₂_sc : StrongConvexOn Set.univ lam φ₂ := by
    rw [show φ₂ = euclidBregmanGen lam from funext fun y ↦ (euclidBregmanGen_def lam y).symm]
    exact strongConvexOn_euclidBregmanGen lam
  have hφ₂_c1 : ContDiff ℝ 1 φ₂ :=
    contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have hdom0 : twoBlockMk x₀ y₀ ∈ effectiveDom (twoBlockObj f Q g) := by
    rw [mem_effectiveDom_iff_ne_top, twoBlockObj_mk]
    dsimp only [f, g]
    rw [← EReal.coe_add, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  obtain ⟨x, y, hx0, hy0, hseq⟩ := exists_tiBPALMSeq hf_prop hf_lsc hf_bdd hg_prop hg_lsc hg_bdd
    hθ₁_pos hφ₁_sc hφ₁_c1 hθ₂_pos hφ₂_sc hφ₂_c1 hα₁ hα₂ hweights hdom0
  have hL_eq : L = signalRecoverySplitObj43 A b η γ := by
    ext z
    dsimp only [L, f, Q, g]
    rw [twoBlockObj_apply, signalRecoverySplitObj43_eq_add, twoBlockFst_def, twoBlockSnd_def]
  have hL_coer : VariationalAnalysis.IsCoercive L := by
    rw [hL_eq]; exact isCoercive_signalRecoverySplitObj43 A b hη hγ
  have hQ_c1 : ContDiff ℝ 1 Q := (contDiff_splitCoupling γ).of_le (by simp)
  obtain ⟨Lgradφ₁, hLgradφ₁⟩ := lipschitzWith_gradient_anisotropicQuadGen μ A
  have hφ₁_lip : ∀ u v : EuclideanSpace ℝ (Fin m), ‖gradient φ₁ u - gradient φ₁ v‖ ≤
      (Lgradφ₁ : ℝ) * ‖u - v‖ := fun u v ↦ by
    dsimp only [φ₁]
    simpa [dist_eq_norm] using hLgradφ₁.dist_le_mul u v
  have hφ₂_lip : ∀ u v : EuclideanSpace ℝ (Fin m), ‖gradient φ₂ u - gradient φ₂ v‖ ≤
      lam * ‖u - v‖ := fun u v ↦ by
    have hgrad : ∀ w : EuclideanSpace ℝ (Fin m), gradient φ₂ w = lam • w := fun w ↦ by
      have hg : HasGradientAt (fun z : EuclideanSpace ℝ (Fin m) ↦ lam / 2 * ‖z‖ ^ 2 + 0)
          (lam • w) w := TauCeti.hasGradientAt_mul_norm_sq_add lam 0 w
      simpa [φ₂, add_zero] using hg.gradient
    rw [hgrad u, hgrad v, ← smul_sub, norm_smul, Real.norm_of_nonneg hθ₂_pos.le]
  have hmod : HasBoundedModuli (fun _ ↦ γ) (fun _ ↦ γ) x y γ γ γ γ (μ - s) lam :=
    hasBoundedModuli_iff.2 ⟨hγ, hγ, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ ⟨le_rfl, le_rfl⟩, hθ₁, hθ₂⟩
  obtain ⟨hH1, hbH, hωne, hH3, hconv⟩ := tiBPALM_theorem31 hf_prop hf_lsc hg_prop hg_lsc hQ_c1
    (lipschitz_gradient_splitCoupling hγ) (hasBlockLipschitzGrad_splitCoupling hγ.le)
    hL_coer hφ₁_sc hφ₁_c1 hφ₁_lip hφ₂_sc hφ₂_c1 hφ₂_lip hmod hstep hseq
  obtain ⟨zStar, hzStar⟩ := hωne
  have hH_kl : IsKLFunction H := isKLFunction_benefitFun_signalRecoverySplitObj43 A b η γ α₁ α₂
  have hzStar_dom : threeStepMk zStar zStar zStar ∈ effectiveDom H := by
    rcases isTiBPALMSeq_iff.1 hseq with ⟨hdom_init, _, _, _, _, _⟩
    have hH0_top : H (threeStepMk (twoBlockMk (x 0) (y 0)) (twoBlockMk (x 0) (y 0))
        (twoBlockMk (x 0) (y 0))) ≠ ⊤ := by
      dsimp only [H]
      rw [benefitFun_diag]
      exact mem_effectiveDom_iff_ne_top.1 hdom_init
    rcases satisfiesH3_iff.1 (hH3 zStar hzStar) with ⟨σ, _, _, hH_lim⟩
    have hanti : ∀ k : ℕ, H (twoStepTripleSeq (twoBlockMk (x 0) (y 0))
        (twoBlockMk (x 0) (y 0)) (fun n ↦ twoBlockMk (x n) (y n)) k) ≤
        H (twoStepTripleSeq (twoBlockMk (x 0) (y 0))
          (twoBlockMk (x 0) (y 0)) (fun n ↦ twoBlockMk (x n) (y n)) 0) := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have hstep_k := (satisfiesH1_iff.1 hH1).2 k
        have ha_pos := (satisfiesH1_iff.1 hH1).1
        have hnn : (0 : EReal) ≤
            ((((min ((μ - s) - γ) (lam - γ) - 2 * (α₁ + α₂)) / 2 *
              ‖twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k)‖ ^ 2 : ℝ)) : EReal) :=
          EReal.coe_nonneg.2 (mul_nonneg ha_pos.le (sq_nonneg _))
        exact ((le_add_of_nonneg_right hnn).trans hstep_k).trans ih
    have htop0 : H (twoStepTripleSeq (twoBlockMk (x 0) (y 0)) (twoBlockMk (x 0) (y 0))
        (fun n ↦ twoBlockMk (x n) (y n)) 0) < ⊤ := by
      rwa [twoStepTripleSeq_zero, lt_top_iff_ne_top]
    rw [mem_effectiveDom_iff]
    exact (le_of_tendsto hH_lim (Eventually.of_forall fun j ↦ hanti (σ j))).trans_lt htop0
  obtain ⟨hsumm, hlim, hcritH, hcritL⟩ :=
    hconv zStar hzStar ((isKLFunction_iff.1 hH_kl).2.2 _ hzStar_dom)
  rcases isTiBPALMSeq_iff.1 hseq with ⟨_, _, _, _, hxmin, hymin⟩
  have hx_closed : ∀ k : ℕ, x (k + 1) = signalXUpdate A b μ γ (α₁k k) (α₂k k)
      (x k) (seqExt x₀ x₀ x (k + 1)) (seqExt x₀ x₀ x k) (y k) := fun k ↦ by
    have hk := isMinOn_univ_iff.1 (hxmin k)
    have hobj : ∀ u : EuclideanSpace ℝ (Fin m),
        tiBPALMXSubObj f Q φ₁ (α₁k k) (α₂k k) (x k)
            (seqExt (x 0) (x 0) x (k + 1)) (seqExt (x 0) (x 0) x k) (y k) u =
          ((signalXSubproblemObj A b μ γ (α₁k k) (α₂k k) (x k)
            (seqExt x₀ x₀ x (k + 1)) (seqExt x₀ x₀ x k) (y k) u : ℝ) : EReal) := fun u ↦ by
      rw [tiBPALMXSubObj_apply, signalXSubproblemObj_def, blockGradX_splitCoupling, hx0]
      dsimp only [f, φ₁]
      rw [← EReal.coe_add]
      congr 1; ring
    have hreal : IsMinOn (signalXSubproblemObj A b μ γ (α₁k k) (α₂k k) (x k)
        (seqExt x₀ x₀ x (k + 1)) (seqExt x₀ x₀ x k) (y k)) Set.univ (x (k + 1)) := by
      rw [isMinOn_univ_iff]
      intro u
      have hku := hk u
      rwa [hobj (x (k + 1)), hobj u, EReal.coe_le_coe_iff] at hku
    exact (isMinOn_signalXSubproblemObj_iff A b hμ_pos γ (α₁k k) (α₂k k)
      (x k) (seqExt x₀ x₀ x (k + 1)) (seqExt x₀ x₀ x k) (y k) (x (k + 1))).1 hreal
  have hy_closed : ∀ k : ℕ,
      IsMinOn (signalYSubproblemObj η γ lam (β₁k k) (β₂k k)
        (x (k + 1)) (y k) (seqExt y₀ y₀ y (k + 1)) (seqExt y₀ y₀ y k)) Set.univ (y (k + 1)) ∧
      IsMinOn (signalYSubproblemObj η γ lam (β₁k k) (β₂k k)
        (x (k + 1)) (y k) (seqExt y₀ y₀ y (k + 1)) (seqExt y₀ y₀ y k)) Set.univ
        (exactHalfShrinkage (2 * η / lam)
          (signalYCenter γ lam (β₁k k) (β₂k k)
            (x (k + 1)) (y k) (seqExt y₀ y₀ y (k + 1)) (seqExt y₀ y₀ y k))) := fun k ↦ by
    have hmin_y : IsMinOn (signalYSubproblemObj η γ lam (β₁k k) (β₂k k)
        (x (k + 1)) (y k) (seqExt y₀ y₀ y (k + 1)) (seqExt y₀ y₀ y k)) Set.univ (y (k + 1)) := by
      rw [isMinOn_univ_iff]
      intro v
      have hkv := isMinOn_univ_iff.1 (hymin k) v
      have hbreg : ∀ w : EuclideanSpace ℝ (Fin m),
          bregmanDivergence φ₂ w (y k) = (lam / 2) * ‖w - y k‖ ^ 2 := fun w ↦ by
        rw [hφ₂_eq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]; ring
      have hobj : ∀ w : EuclideanSpace ℝ (Fin m),
          tiBPALMYSubObj g Q φ₂ (β₁k k) (β₂k k) (x (k + 1)) (y k)
              (seqExt (y 0) (y 0) y (k + 1)) (seqExt (y 0) (y 0) y k) w =
            ((signalYSubproblemObj η γ lam (β₁k k) (β₂k k)
              (x (k + 1)) (y k) (seqExt y₀ y₀ y (k + 1)) (seqExt y₀ y₀ y k) w : ℝ) : EReal) :=
        fun w ↦ by
          rw [tiBPALMYSubObj_apply, signalYSubproblemObj_def, blockGradY_splitCoupling, hbreg, hy0]
          dsimp only [g]
          rw [← EReal.coe_add]
          congr 1; ring
      rwa [hobj (y (k + 1)), hobj v, EReal.coe_le_coe_iff] at hkv
    exact ⟨hmin_y, isMinOn_signalYSubproblemObj_exact hη γ hθ₂_pos (β₁k k) (β₂k k)
      (x (k + 1)) (y k) (seqExt y₀ y₀ y (k + 1)) (seqExt y₀ y₀ y k)⟩
  dsimp only at hH1 hbH hH3
  rw [hx0, hy0] at hH1 hbH hH3
  exact ⟨x, y, zStar, hx0, hy0, hseq, hx_closed, hy_closed, hH1, hbH, hH3,
    hzStar, hsumm, hlim, hcritH, hcritL⟩

/-- Non-degenerate intended-domain witness verifying joint satisfiability of all hypotheses in
`exists_signalRecovery_tiBPALM_converges` under the Section 4.2 experimental parameter setup
(`m = 2`, `μ = 2`, `lam = 3 / 2`, `γ = 1 / 5`, `s = 1`, `‖A‖ ≤ 1`, nonzero `A`, nonzero `b`,
`η > 0`, and positive two-step inertial weights `α₁ = α₂ = 0.99 * ρ / 4 = 99 / 500`). -/
theorem exists_nondegenerate_signalRecovery_tiBPALM_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 2]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let η : ℝ := 1 / 10
    let γ : ℝ := 1 / 5
    let μ : ℝ := 2
    let lam : ℝ := 3 / 2
    let α : ℝ := 99 / 500
    let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ (signalDataFit A b x : EReal)
    let Q : TwoBlockSpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun z ↦ (γ / 2) * ‖twoBlockFst z - twoBlockSnd z‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EReal := fun y ↦ ((η * lHalfPenalty y : ℝ) : EReal)
    let L := twoBlockObj f Q g
    ∃ (x y : ℕ → EuclideanSpace ℝ (Fin 2))
      (zStar : TwoBlockSpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      x 0 = 0 ∧ y 0 = 0 ∧
      IsTiBPALMSeq f Q g (anisotropicQuadGen μ A) (fun y ↦ (lam / 2) * ‖y‖ ^ 2)
        α α (fun _ ↦ α) (fun _ ↦ α) (fun _ ↦ α) (fun _ ↦ α) x y ∧
      Summable (fun k : ℕ ↦ ‖twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k)‖) ∧
      Tendsto (fun k : ℕ ↦ twoBlockMk (x k) (y k)) atTop (𝓝 zStar) ∧
      zStar ∈ criticalSet L := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 2]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hA : ∀ x : EuclideanSpace ℝ (Fin 2), ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 ≤ 1 * ‖x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hstep : (2 : ℝ) * (99 / 500 + 99 / 500) < min ((2 - 1) - 1 / 5) (3 / 2 - 1 / 5) :=
    lt_min (by norm_num) (by norm_num)
  obtain ⟨x, y, zStar, hx0, hy0, hseq, _, _, _, _, _, _, hsumm, hlim, _, hcritL⟩ :=
    exists_signalRecovery_tiBPALM_converges A b (η := 1 / 10) (γ := 1 / 5) (μ := 2) (s := 1)
      (lam := 3 / 2) (α₁ := 99 / 500) (α₂ := 99 / 500) (by norm_num) (by norm_num) hA
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hstep
      (fun _ ↦ ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩,
        ⟨by norm_num, le_rfl⟩⟩)
      0 0
  exact ⟨x, y, zStar, hx0, hy0, hseq, hsumm, hlim, hcritL⟩

end Papers.arxiv_2306_07614
end
end
