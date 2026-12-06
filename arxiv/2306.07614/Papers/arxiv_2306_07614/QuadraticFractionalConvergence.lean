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
public import Papers.arxiv_2306_07614.QuadraticFractional
public import Papers.arxiv_2306_07614.QuadraticFractionalProblem1

import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# End-to-End TiBPALM Convergence and `Alg(ij)` Instantiation for QFP

This module completes Section 4.3 (`\subsection{Nonconvex quadratic fractional programming}`,
lines 1011–1133) of Chenzheng Guo and Jing Zhao, *"Two-step inertial Bregman proximal alternating
linearized minimization algorithm for nonconvex and nonsmooth problems"*, `arXiv:2306.07614v1`,
under standard Lean axioms:

- `Papers.arxiv_2306_07614.isKLFunction_benefitFun_qfpSplitObj`:
  semialgebraic Kurdyka–Łojasiewicz regularity (`IsKLFunction`) of the benefit function
  `benefitFun (twoBlockObj (qfpRegX M a b c d) (qfpCoupling γ) (charIndicator (qfpBox m))) α₁ α₂`.
- `Papers.arxiv_2306_07614.exists_qfp_algIJ_tiBPALMSeq`:
  existence of `IsTiBPALMSeq` iterates staying inside `qfpBox m` and solving both subproblems for
  all nine `Alg(ij)` pairs `(φ₁, φ₂) ∈ {klBregmanGen 36, isBregmanGen 36, euclidBregmanGen 36}²`
  at the Section 4.3 numerical settings (`μ = 36`, `γ = 10`, `α₁ = β₁ = 0.2`, `α₂ = β₂ = 0.3`).
- `Papers.arxiv_2306_07614.exists_qfp_alg_converges` and
  `Papers.arxiv_2306_07614.exists_qfp_alg33_tiBPALM_converges`:
  end-to-end global finite-length convergence (`Summable`, `Tendsto ... atTop (𝓝 zStar)`,
  `zStar ∈ criticalSet L`) via `tiBPALM_theorem31` using smooth globally strongly convex
  extensions on `qfpBox m` (`Alg(11), Alg(13), Alg(31), Alg(33)` at `γ = 10`, and all nine
  `Alg(ij)` whenever `γ < min θ₁ θ₂` and `2 * (α₁ + α₂) < min (θ₁ - γ) (θ₂ - γ)`).
- `Papers.arxiv_2306_07614.exists_nondegenerate_problem1_alg33_tiBPALM_witness` and
  `Papers.arxiv_2306_07614.exists_nondegenerate_problem1_algIJ_witness`:
  non-degenerate Problem 1 witnesses (`m = 5`, `x₀ = y₀ = (3, 3, 3, 3, 3) ∈ qfpBox 5`,
  `x 1 ≠ x₀`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07614

open Filter InnerProductSpace Matrix MvPolynomial Set Topology
open scoped ContDiff Gradient NNReal RealInnerProductSpace

/-! ### Semialgebraic KL regularity of the QFP benefit function -/

private noncomputable def qfpThreeStepEquiv (m : ℕ) :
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

private lemma qfpThreeStepEquiv_coords {m : ℕ} (w : Fin (6 * m) → ℝ) (j : Fin m) :
    twoBlockFst (threeStepFst (qfpThreeStepEquiv m w)) j = w ⟨j.1, by omega⟩ ∧
      twoBlockSnd (threeStepFst (qfpThreeStepEquiv m w)) j = w ⟨m + j.1, by omega⟩ ∧
      twoBlockFst (threeStepSnd (qfpThreeStepEquiv m w)) j = w ⟨(m + m) + j.1, by omega⟩ ∧
      twoBlockSnd (threeStepSnd (qfpThreeStepEquiv m w)) j =
        w ⟨(m + m) + (m + j.1), by omega⟩ ∧
      twoBlockFst (threeStepTrd (qfpThreeStepEquiv m w)) j = w ⟨2 * (m + m) + j.1, by omega⟩ ∧
      twoBlockSnd (threeStepTrd (qfpThreeStepEquiv m w)) j =
        w ⟨2 * (m + m) + (m + j.1), by omega⟩ := by
  have h : qfpThreeStepEquiv m w = threeStepMk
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

/-- The benefit function Eq. `(3.3)` attached to the domain-guarded QFP splitting objective
`twoBlockObj (qfpRegX M a b c d) (qfpCoupling γ) (VariationalAnalysis.charIndicator (qfpBox m))`
is proper, lower semicontinuous, and satisfies the Kurdyka–Łojasiewicz property (`IsKLFunction`)
whenever `qfpBox m ⊆ qfpHalfspace b d`. -/
theorem isKLFunction_benefitFun_qfpSplitObj {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (a b : EuclideanSpace ℝ (Fin m)) (c d γ α₁ α₂ : ℝ)
    (hsub : qfpBox m ⊆ qfpHalfspace b d) :
    IsKLFunction (benefitFun
      (twoBlockObj (qfpRegX M a b c d) (qfpCoupling γ)
        (VariationalAnalysis.charIndicator (qfpBox m)))
      α₁ α₂) := by
  let L := twoBlockObj (qfpRegX M a b c d) (qfpCoupling γ)
    (VariationalAnalysis.charIndicator (qfpBox m))
  let H := benefitFun L α₁ α₂
  have hL_prop : VariationalAnalysis.IsProperPotential L :=
    isProperPotential_twoBlockObj (isProperPotential_qfpRegX M a b c d hsub)
      (isProperPotential_and_lsc_charIndicator_qfpBox m).1
  have hL_lsc : LowerSemicontinuous L :=
    lowerSemicontinuous_twoBlockObj (isProperPotential_qfpRegX M a b c d hsub)
      (lowerSemicontinuous_qfpRegX M a b c d hsub) (contDiff_qfpCoupling γ).continuous
      (isProperPotential_and_lsc_charIndicator_qfpBox m).1
      (isProperPotential_and_lsc_charIndicator_qfpBox m).2
  obtain ⟨hH_prop, hH_lsc⟩ := isProperPotential_and_lsc_benefitFun hL_prop hL_lsc α₁ α₂
  rw [isKLFunction_iff_isSubdiffKLFun hH_prop hH_lsc]
  let e := qfpThreeStepEquiv m
  refine VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e ?_
  rw [VariationalAnalysis.isSemialgebraicEReal_iff]
  refine ⟨fun w ↦ hH_prop.ne_bot (e w), ?_⟩
  let idx00 (j : Fin m) : Fin (6 * m) := ⟨j.1, by omega⟩
  let idx01 (j : Fin m) : Fin (6 * m) := ⟨m + j.1, by omega⟩
  let idx10 (j : Fin m) : Fin (6 * m) := ⟨(m + m) + j.1, by omega⟩
  let idx11 (j : Fin m) : Fin (6 * m) := ⟨(m + m) + (m + j.1), by omega⟩
  let idx20 (j : Fin m) : Fin (6 * m) := ⟨2 * (m + m) + j.1, by omega⟩
  let idx21 (j : Fin m) : Fin (6 * m) := ⟨2 * (m + m) + (m + j.1), by omega⟩
  let c00 (j : Fin m) : MvPolynomial (Fin (6 * m + 1)) ℝ := X (idx00 j).castSucc
  let c01 (j : Fin m) : MvPolynomial (Fin (6 * m + 1)) ℝ := X (idx01 j).castSucc
  let c10 (j : Fin m) : MvPolynomial (Fin (6 * m + 1)) ℝ := X (idx10 j).castSucc
  let c11 (j : Fin m) : MvPolynomial (Fin (6 * m + 1)) ℝ := X (idx11 j).castSucc
  let c20 (j : Fin m) : MvPolynomial (Fin (6 * m + 1)) ℝ := X (idx20 j).castSucc
  let c21 (j : Fin m) : MvPolynomial (Fin (6 * m + 1)) ℝ := X (idx21 j).castSucc
  let valVar : MvPolynomial (Fin (6 * m + 1)) ℝ := X (Fin.last (6 * m))
  let numPoly : MvPolynomial (Fin (6 * m + 1)) ℝ :=
    (∑ i : Fin m, ∑ j : Fin m, C (M i j) * c00 j * c00 i) +
      (∑ j : Fin m, C (a j) * c00 j) + C c
  let denPoly : MvPolynomial (Fin (6 * m + 1)) ℝ :=
    (∑ j : Fin m, C (b j) * c00 j) + C d
  let quadPoly : MvPolynomial (Fin (6 * m + 1)) ℝ :=
    C (γ / 2) * (∑ j : Fin m, (c00 j - c01 j) ^ 2) +
      C ((α₁ + α₂) / 2) *
        ((∑ j : Fin m, (c00 j - c10 j) ^ 2) + (∑ j : Fin m, (c01 j - c11 j) ^ 2)) +
      C (α₂ / 2) *
        ((∑ j : Fin m, (c10 j - c20 j) ^ 2) + (∑ j : Fin m, (c11 j - c21 j) ^ 2))
  let eqPoly : MvPolynomial (Fin (6 * m + 1)) ℝ :=
    numPoly + (quadPoly - valVar) * denPoly
  let boxSet : Set (Fin (6 * m + 1) → ℝ) :=
    ⋂ j : Fin m,
      {z | 0 ≤ MvPolynomial.eval z (c00 j - C 1)} ∩
      {z | 0 ≤ MvPolynomial.eval z (C 3 - c00 j)} ∩
      {z | 0 ≤ MvPolynomial.eval z (c01 j - C 1)} ∩
      {z | 0 ≤ MvPolynomial.eval z (C 3 - c01 j)}
  have hset :
      {z : Fin (6 * m + 1) → ℝ | (H ∘ e) (Fin.init z) = (z (Fin.last (6 * m)) : EReal)} =
        boxSet ∩ {z | 0 < MvPolynomial.eval z denPoly} ∩ {z | MvPolynomial.eval z eqPoly = 0} := by
    ext z
    let w : Fin (6 * m) → ℝ := Fin.init z
    let x00 := twoBlockFst (threeStepFst (e w))
    let y01 := twoBlockSnd (threeStepFst (e w))
    have h00 : ∀ j : Fin m, (twoBlockFst (threeStepFst (e w))) j = z (idx00 j).castSucc :=
      fun j ↦ (qfpThreeStepEquiv_coords w j).1
    have h01 : ∀ j : Fin m, (twoBlockSnd (threeStepFst (e w))) j = z (idx01 j).castSucc :=
      fun j ↦ (qfpThreeStepEquiv_coords w j).2.1
    have h10 : ∀ j : Fin m, (twoBlockFst (threeStepSnd (e w))) j = z (idx10 j).castSucc :=
      fun j ↦ (qfpThreeStepEquiv_coords w j).2.2.1
    have h11 : ∀ j : Fin m, (twoBlockSnd (threeStepSnd (e w))) j = z (idx11 j).castSucc :=
      fun j ↦ (qfpThreeStepEquiv_coords w j).2.2.2.1
    have h20 : ∀ j : Fin m, (twoBlockFst (threeStepTrd (e w))) j = z (idx20 j).castSucc :=
      fun j ↦ (qfpThreeStepEquiv_coords w j).2.2.2.2.1
    have h21 : ∀ j : Fin m, (twoBlockSnd (threeStepTrd (e w))) j = z (idx21 j).castSucc :=
      fun j ↦ (qfpThreeStepEquiv_coords w j).2.2.2.2.2
    have hnum_eval : ⟪x00, WithLp.toLp 2 (M *ᵥ x00.ofLp)⟫_ℝ + ⟪a, x00⟫_ℝ + c =
        MvPolynomial.eval z numPoly := by
      simp only [numPoly, c00, map_add, map_sum, map_mul, eval_C, eval_X,
        PiLp.inner_apply, mulVec, dotProduct, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [x00]; rw [h00 i, h00 j]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [x00]; rw [h00 j]; ring
    have hden_eval : ⟪b, x00⟫_ℝ + d = MvPolynomial.eval z denPoly := by
      simp only [denPoly, c00, map_add, map_sum, map_mul, eval_C, eval_X,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [x00]; rw [h00 j]; ring
    have hQ : qfpCoupling γ (threeStepFst (e w)) = (γ / 2) * ∑ j : Fin m,
        (z (idx00 j).castSucc - z (idx01 j).castSucc) ^ 2 := by
      rw [← twoBlockMk_eta (threeStepFst (e w)), qfpCoupling_mk, EuclideanSpace.norm_sq_eq]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [h00 j, h01 j]
    have hd1 : ‖threeStepFst (e w) - threeStepSnd (e w)‖ ^ 2 =
        (∑ j : Fin m, (z (idx00 j).castSucc - z (idx10 j).castSucc) ^ 2) +
          (∑ j : Fin m, (z (idx01 j).castSucc - z (idx11 j).castSucc) ^ 2) := by
      rw [← twoBlockMk_eta (threeStepFst (e w)), ← twoBlockMk_eta (threeStepSnd (e w)),
        twoBlockMk_sub, norm_twoBlockMk_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
      · simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; rw [h00 j, h10 j]
      · simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; rw [h01 j, h11 j]
    have hd2 : ‖threeStepSnd (e w) - threeStepTrd (e w)‖ ^ 2 =
        (∑ j : Fin m, (z (idx10 j).castSucc - z (idx20 j).castSucc) ^ 2) +
          (∑ j : Fin m, (z (idx11 j).castSucc - z (idx21 j).castSucc) ^ 2) := by
      rw [← twoBlockMk_eta (threeStepSnd (e w)), ← twoBlockMk_eta (threeStepTrd (e w)),
        twoBlockMk_sub, norm_twoBlockMk_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
      · simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; rw [h10 j, h20 j]
      · simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; rw [h11 j, h21 j]
    have hquad_eval :
        qfpCoupling γ (threeStepFst (e w)) +
          ((α₁ + α₂) / 2 * ‖threeStepFst (e w) - threeStepSnd (e w)‖ ^ 2 +
            α₂ / 2 * ‖threeStepSnd (e w) - threeStepTrd (e w)‖ ^ 2) =
          MvPolynomial.eval z quadPoly := by
      rw [hQ, hd1, hd2]
      simp only [quadPoly, c00, c01, c10, c11, c20, c21, map_add, map_mul, map_sub, map_pow,
        map_sum, eval_C, eval_X]
      ring
    have hbox_iff : z ∈ boxSet ↔ x00 ∈ qfpBox m ∧ y01 ∈ qfpBox m := by
      simp only [boxSet, mem_iInter, mem_inter_iff, mem_ofPred_eq, map_sub, eval_C, eval_X, c00,
        c01, sub_nonneg, mem_qfpBox_iff, mem_Icc]
      dsimp only [x00, y01]
      simp_rw [h00, h01]
      exact ⟨fun h ↦ ⟨fun j ↦ ⟨(h j).1.1.1, (h j).1.1.2⟩, fun j ↦ ⟨(h j).1.2, (h j).2⟩⟩,
        fun ⟨hx, hy⟩ j ↦ ⟨⟨⟨(hx j).1, (hx j).2⟩, (hy j).1⟩, (hy j).2⟩⟩
    have hden_iff : 0 < MvPolynomial.eval z denPoly ↔ x00 ∈ qfpHalfspace b d := by
      rw [← hden_eval, mem_qfpHalfspace_iff]
    have hH_val : ∀ (hx : x00 ∈ qfpBox m ∩ qfpHalfspace b d) (hy : y01 ∈ qfpBox m),
        (H ∘ e) (Fin.init z) =
          ((MvPolynomial.eval z numPoly / MvPolynomial.eval z denPoly +
            MvPolynomial.eval z quadPoly : ℝ) : EReal) := fun hx hy ↦ by
      change H (e w) = _
      dsimp only [H, L]
      rw [benefitFun_apply]
      conv_lhs =>
        arg 1
        rw [← twoBlockMk_eta (threeStepFst (e w)), twoBlockObj_qfpSplitObj,
          qfpSplitObj_of_mem _ _ _ _ _ _ hx hy]
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
      rw [quadFracObj_def, hnum_eval, hden_eval, ← hquad_eval, qfpCoupling_def]
      ring
    have hH_top : ¬ (x00 ∈ qfpBox m ∧ y01 ∈ qfpBox m ∧ x00 ∈ qfpHalfspace b d) →
        (H ∘ e) (Fin.init z) = ⊤ := fun hnot ↦ by
      change H (e w) = ⊤
      dsimp only [H, L]
      rw [benefitFun_apply]
      conv_lhs =>
        arg 1
        rw [← twoBlockMk_eta (threeStepFst (e w)), twoBlockObj_qfpSplitObj]
      have hL_top : qfpSplitObj M a b c d γ x00 y01 = ⊤ := by
        by_cases h1 : x00 ∈ qfpBox m ∩ qfpHalfspace b d
        · exact qfpSplitObj_of_notMem_right _ _ _ _ _ _ _ fun hy ↦ hnot ⟨h1.1, hy, h1.2⟩
        · exact qfpSplitObj_of_notMem_left _ _ _ _ _ _ h1 _
      rw [hL_top, EReal.top_add_coe]
    simp only [mem_ofPred_eq, mem_inter_iff, hbox_iff, hden_iff]
    constructor
    · intro hEq
      have hfeas : x00 ∈ qfpBox m ∧ y01 ∈ qfpBox m ∧ x00 ∈ qfpHalfspace b d := by
        by_contra hnot
        rw [hH_top hnot] at hEq
        exact EReal.top_ne_coe _ hEq
      refine ⟨⟨⟨hfeas.1, hfeas.2.1⟩, hfeas.2.2⟩, ?_⟩
      rw [hH_val ⟨hfeas.1, hfeas.2.2⟩ hfeas.2.1, EReal.coe_eq_coe_iff] at hEq
      have hdp : 0 < MvPolynomial.eval z denPoly := hden_iff.2 hfeas.2.2
      simp only [eqPoly, valVar, map_add, map_mul, map_sub, eval_X]
      have heq' : MvPolynomial.eval z numPoly +
          (MvPolynomial.eval z quadPoly - z (Fin.last (6 * m))) *
            MvPolynomial.eval z denPoly = 0 := by
        have hm := congrArg (· * MvPolynomial.eval z denPoly) hEq
        rw [add_mul, div_mul_cancel₀ _ hdp.ne'] at hm
        linarith
      exact heq'
    · rintro ⟨⟨⟨hx00, hy01⟩, hx_half⟩, heq0⟩
      rw [hH_val ⟨hx00, hx_half⟩ hy01, EReal.coe_eq_coe_iff]
      have hdp : 0 < MvPolynomial.eval z denPoly := hden_iff.2 hx_half
      simp only [eqPoly, valVar, map_add, map_mul, map_sub, eval_X] at heq0
      have hmul : (MvPolynomial.eval z numPoly / MvPolynomial.eval z denPoly +
          MvPolynomial.eval z quadPoly) * MvPolynomial.eval z denPoly =
          z (Fin.last (6 * m)) * MvPolynomial.eval z denPoly := by
        rw [add_mul, div_mul_cancel₀ _ hdp.ne']
        linarith
      exact mul_right_cancel₀ hdp.ne' hmul
  rw [hset]
  have hbox_sa : TauCeti.IsSemialgebraic boxSet :=
    TauCeti.IsSemialgebraic.iInter fun _ ↦
      ((TauCeti.isSemialgebraic_eval_nonneg _).inter (TauCeti.isSemialgebraic_eval_nonneg _)).inter
        (TauCeti.isSemialgebraic_eval_nonneg _) |>.inter
        (TauCeti.isSemialgebraic_eval_nonneg _)
  exact (hbox_sa.inter (TauCeti.isSemialgebraic_eval_pos denPoly)).inter
    (TauCeti.isSemialgebraic_eval_eq_zero eqPoly)

/-! ### Global `C¹` strongly convex box extensions for KL and IS Bregman generators -/

private def boxExt1D (g g' : ℝ → ℝ) (θ₁ θ₃ t : ℝ) : ℝ :=
  if t < 1 then g 1 + g' 1 * (t - 1) + (θ₁ / 2) * (t - 1) ^ 2
  else if 3 < t then g 3 + g' 3 * (t - 3) + (θ₃ / 2) * (t - 3) ^ 2
  else g t

private def boxExt1DDeriv (g' : ℝ → ℝ) (θ₁ θ₃ t : ℝ) : ℝ :=
  g' (min (max t 1) 3) + θ₁ * min (t - 1) 0 + θ₃ * max (t - 3) 0

private lemma boxExt1D_eq_on_Icc (g g' : ℝ → ℝ) (θ₁ θ₃ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 3) :
    boxExt1D g g' θ₁ θ₃ t = g t := by
  rw [boxExt1D, ite_eq_right (not_lt.2 ht.1), ite_eq_right (not_lt.2 ht.2)]

private lemma boxExt1DDeriv_eq_on_Icc (g' : ℝ → ℝ) (θ₁ θ₃ : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (1 : ℝ) 3) :
    boxExt1DDeriv g' θ₁ θ₃ t = g' t := by
  rw [boxExt1DDeriv, max_eq_left ht.1, min_eq_left ht.2, min_eq_right (sub_nonneg.2 ht.1),
    max_eq_right (sub_nonpos.2 ht.2), mul_zero, mul_zero, add_zero, add_zero]

private lemma boxExt1DDeriv_lt_one (g' : ℝ → ℝ) (θ₁ θ₃ : ℝ) {t : ℝ} (ht : t < 1) :
    boxExt1DDeriv g' θ₁ θ₃ t = g' 1 + θ₁ * (t - 1) := by
  rw [boxExt1DDeriv, max_eq_right ht.le, min_eq_left (by norm_num : (1 : ℝ) ≤ 3),
    min_eq_left (by linarith), max_eq_right (by linarith), mul_zero, add_zero]

private lemma boxExt1DDeriv_gt_three (g' : ℝ → ℝ) (θ₁ θ₃ : ℝ) {t : ℝ} (ht : 3 < t) :
    boxExt1DDeriv g' θ₁ θ₃ t = g' 3 + θ₃ * (t - 3) := by
  rw [boxExt1DDeriv, max_eq_left (by linarith : 1 ≤ t), min_eq_right ht.le,
    min_eq_right (by linarith), max_eq_left (by linarith), mul_zero, add_zero]

private lemma continuous_boxExt1DDeriv {g' : ℝ → ℝ} (hg' : ContinuousOn g' (Set.Icc (1 : ℝ) 3))
    (θ₁ θ₃ : ℝ) : Continuous (boxExt1DDeriv g' θ₁ θ₃) := by
  let clip : ℝ → ℝ := fun t ↦ min (max t 1) 3
  have hclip_maps : MapsTo clip Set.univ (Set.Icc (1 : ℝ) 3) := fun t _ ↦
    ⟨le_min (le_max_right t 1) (by norm_num), min_le_right _ _⟩
  have hclip_cont : Continuous clip := (continuous_id.max continuous_const).min continuous_const
  have hg'_clip : Continuous (fun t ↦ g' (clip t)) := hg'.comp_continuous hclip_cont fun t ↦
    hclip_maps (mem_univ t)
  exact (hg'_clip.add (continuous_const.mul ((continuous_id.sub continuous_const).min
    continuous_const))).add
    (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const))

private lemma hasDerivAt_boxExt1D {g g' : ℝ → ℝ} (θ₁ θ₃ : ℝ)
    (hg : ∀ t ∈ Set.Icc (1 : ℝ) 3, HasDerivAt g (g' t) t) (t : ℝ) :
    HasDerivAt (boxExt1D g g' θ₁ θ₃) (boxExt1DDeriv g' θ₁ θ₃ t) t := by
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have hquad : HasDerivAt (fun u : ℝ ↦ g 1 + g' 1 * (u - 1) + (θ₁ / 2) * (u - 1) ^ 2)
        (boxExt1DDeriv g' θ₁ θ₃ t) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have h2 := ((h1.const_mul (g' 1)).const_add (g 1)).add ((h1.pow 2).const_mul (θ₁ / 2))
      refine h2.congr_deriv ?_
      rw [boxExt1DDeriv_lt_one g' θ₁ θ₃ ht1]
      ring
    refine hquad.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht1] with u hu
    rw [boxExt1D, ite_eq_left (mem_Iio.1 hu)]
  · rw [boxExt1DDeriv_eq_on_Icc g' θ₁ θ₃ (by norm_num)]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hg1 := hasDerivAt_iff_isLittleO_nhds_zero.1 (hg 1 (by norm_num))
    rw [Asymptotics.isLittleO_iff] at hg1 ⊢
    intro c hc
    have hδ : 0 < c / (|θ₁| + 1) := by positivity
    filter_upwards [hg1 hc, Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ zero_lt_two)] with h hh hball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hball
    have h1_lt : 1 + h < 3 := by linarith [(abs_lt.1 (hball.trans_le (min_le_right _ _))).2]
    by_cases hneg : 1 + h < 1
    · rw [boxExt1D, ite_eq_left hneg, boxExt1D_eq_on_Icc g g' θ₁ θ₃ (by norm_num)]
      have heq : g 1 + g' 1 * (1 + h - 1) + θ₁ / 2 * (1 + h - 1) ^ 2 - g 1 - h • g' 1 =
          (θ₁ / 2) * h ^ 2 := by simp [smul_eq_mul]; ring
      rw [heq, Real.norm_eq_abs, abs_mul, abs_div, abs_two, abs_sq]
      have hlt : |θ₁| * |h| ≤ 2 * c := by
        have h' : |h| < c / (|θ₁| + 1) := hball.trans_le (min_le_left _ _)
        have hm := mul_le_mul_of_nonneg_left h'.le (show 0 ≤ |θ₁| + 1 by positivity)
        rw [mul_div_cancel₀ _ (by positivity)] at hm
        linarith [mul_le_mul_of_nonneg_right (show |θ₁| ≤ |θ₁| + 1 by linarith) (abs_nonneg h),
          show (0 : ℝ) ≤ c by linarith]
      have hmul : |θ₁| / 2 * (|h| * |h|) ≤ c * |h| := by
        have := mul_le_mul_of_nonneg_right hlt (abs_nonneg h)
        linarith
      simpa [sq, Real.norm_eq_abs] using hmul
    · rw [boxExt1D, ite_eq_right hneg, ite_eq_right (not_lt.2 h1_lt.le),
        boxExt1D_eq_on_Icc g g' θ₁ θ₃ (by norm_num)]
      exact hh
  · rcases lt_trichotomy t 3 with ht3 | rfl | ht3
    · rw [boxExt1DDeriv_eq_on_Icc g' θ₁ θ₃ ⟨ht1.le, ht3.le⟩]
      refine (hg t ⟨ht1.le, ht3.le⟩).congr_of_eventuallyEq ?_
      filter_upwards [(Ioo_mem_nhds ht1 ht3)] with u hu
      rw [boxExt1D, ite_eq_right (not_lt.2 hu.1.le), ite_eq_right (not_lt.2 hu.2.le)]
    · rw [boxExt1DDeriv_eq_on_Icc g' θ₁ θ₃ (by norm_num)]
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have hg3 := hasDerivAt_iff_isLittleO_nhds_zero.1 (hg 3 (by norm_num))
      rw [Asymptotics.isLittleO_iff] at hg3 ⊢
      intro c hc
      have hδ : 0 < c / (|θ₃| + 1) := by positivity
      filter_upwards [hg3 hc, Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ zero_lt_two)]
        with h hh hball
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hball
      have h1_gt : 1 < 3 + h := by linarith [(abs_lt.1 (hball.trans_le (min_le_right _ _))).1]
      by_cases hpos : 3 < 3 + h
      · rw [boxExt1D, ite_eq_right (not_lt.2 h1_gt.le), ite_eq_left hpos,
          boxExt1D_eq_on_Icc g g' θ₁ θ₃ (by norm_num)]
        have heq : g 3 + g' 3 * (3 + h - 3) + θ₃ / 2 * (3 + h - 3) ^ 2 - g 3 - h • g' 3 =
            (θ₃ / 2) * h ^ 2 := by simp [smul_eq_mul]; ring
        rw [heq, Real.norm_eq_abs, abs_mul, abs_div, abs_two, abs_sq]
        have hlt : |θ₃| * |h| ≤ 2 * c := by
          have h' : |h| < c / (|θ₃| + 1) := hball.trans_le (min_le_left _ _)
          have hm := mul_le_mul_of_nonneg_left h'.le (show 0 ≤ |θ₃| + 1 by positivity)
          rw [mul_div_cancel₀ _ (by positivity)] at hm
          linarith [mul_le_mul_of_nonneg_right (show |θ₃| ≤ |θ₃| + 1 by linarith) (abs_nonneg h),
            show (0 : ℝ) ≤ c by linarith]
        have hmul : |θ₃| / 2 * (|h| * |h|) ≤ c * |h| := by
          have := mul_le_mul_of_nonneg_right hlt (abs_nonneg h)
          linarith
        simpa [sq, Real.norm_eq_abs] using hmul
      · rw [boxExt1D, ite_eq_right (not_lt.2 h1_gt.le), ite_eq_right hpos,
          boxExt1D_eq_on_Icc g g' θ₁ θ₃ (by norm_num)]
        exact hh
    · have hquad : HasDerivAt (fun u : ℝ ↦ g 3 + g' 3 * (u - 3) + (θ₃ / 2) * (u - 3) ^ 2)
          (boxExt1DDeriv g' θ₁ θ₃ t) t := by
        have h1 : HasDerivAt (fun u : ℝ ↦ u - 3) 1 t := (hasDerivAt_id t).sub_const 3
        have h2 := ((h1.const_mul (g' 3)).const_add (g 3)).add ((h1.pow 2).const_mul (θ₃ / 2))
        refine h2.congr_deriv ?_
        rw [boxExt1DDeriv_gt_three g' θ₁ θ₃ ht3]
        ring
      refine hquad.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht3] with u hu
      have hu3 : 3 < u := hu
      rw [boxExt1D, ite_eq_right (not_lt.2 (by linarith)), ite_eq_left hu3]

private lemma boxExt1D_deriv_bounds {g' : ℝ → ℝ} {θ₁ θ₃ θ L : ℝ}
    (hg'_bounds : ∀ u v : ℝ, u ∈ Set.Icc (1 : ℝ) 3 → v ∈ Set.Icc (1 : ℝ) 3 → u ≤ v →
      θ * (v - u) ≤ g' v - g' u ∧ g' v - g' u ≤ L * (v - u))
    (hθ₁ : θ ≤ θ₁ ∧ θ₁ ≤ L) (hθ₃ : θ ≤ θ₃ ∧ θ₃ ≤ L) {a b : ℝ} (hab : a ≤ b) :
    θ * (b - a) ≤ boxExt1DDeriv g' θ₁ θ₃ b - boxExt1DDeriv g' θ₁ θ₃ a ∧
      boxExt1DDeriv g' θ₁ θ₃ b - boxExt1DDeriv g' θ₁ θ₃ a ≤ L * (b - a) := by
  let clip : ℝ → ℝ := fun t ↦ min (max t 1) 3
  have hsplit : ∀ t : ℝ, clip t + min (t - 1) 0 + max (t - 3) 0 = t := fun t ↦ by
    rcases le_total t 1 with h1 | h1
    · rw [show clip t = 1 from by
            dsimp only [clip]; rw [max_eq_right h1, min_eq_left (by norm_num)],
          min_eq_left (sub_nonpos.2 h1), max_eq_right (by linarith)]
      ring
    · rcases le_total t 3 with h3 | h3
      · rw [show clip t = t from by dsimp only [clip]; rw [max_eq_left h1, min_eq_left h3],
          min_eq_right (sub_nonneg.2 h1), max_eq_right (sub_nonpos.2 h3)]; ring
      · rw [show clip t = 3 from by dsimp only [clip]; rw [max_eq_left h1, min_eq_right h3],
          min_eq_right (by linarith), max_eq_left (sub_nonneg.2 h3)]; ring
  have hc_mem : ∀ t : ℝ, clip t ∈ Set.Icc (1 : ℝ) 3 := fun t ↦
    ⟨le_min (le_max_right t 1) (by norm_num), min_le_right _ _⟩
  have hc_le : clip a ≤ clip b := min_le_min_right 3 (max_le_max_right 1 hab)
  have hm_le : min (a - 1) 0 ≤ min (b - 1) 0 := min_le_min_right 0 (sub_le_sub_right hab 1)
  have hx_le : max (a - 3) 0 ≤ max (b - 3) 0 := max_le_max_right 0 (sub_le_sub_right hab 3)
  obtain ⟨hc_lo, hc_hi⟩ := hg'_bounds (clip a) (clip b) (hc_mem a) (hc_mem b) hc_le
  have hm_nn : 0 ≤ min (b - 1) 0 - min (a - 1) 0 := sub_nonneg.2 hm_le
  have hx_nn : 0 ≤ max (b - 3) 0 - max (a - 3) 0 := sub_nonneg.2 hx_le
  have hm_lo := mul_le_mul_of_nonneg_right hθ₁.1 hm_nn
  have hm_hi := mul_le_mul_of_nonneg_right hθ₁.2 hm_nn
  have hx_lo := mul_le_mul_of_nonneg_right hθ₃.1 hx_nn
  have hx_hi := mul_le_mul_of_nonneg_right hθ₃.2 hx_nn
  have hsum : (clip b - clip a) + (min (b - 1) 0 - min (a - 1) 0) +
      (max (b - 3) 0 - max (a - 3) 0) = b - a := by linarith [hsplit a, hsplit b]
  have hdiff : boxExt1DDeriv g' θ₁ θ₃ b - boxExt1DDeriv g' θ₁ θ₃ a =
      (g' (clip b) - g' (clip a)) + θ₁ * (min (b - 1) 0 - min (a - 1) 0) +
        θ₃ * (max (b - 3) 0 - max (a - 3) 0) := by
    dsimp only [boxExt1DDeriv, clip]; ring
  have hθ_sum : θ * (b - a) = θ * (clip b - clip a) + θ * (min (b - 1) 0 - min (a - 1) 0) +
      θ * (max (b - 3) 0 - max (a - 3) 0) := by rw [← hsum]; ring
  have hL_sum : L * (b - a) = L * (clip b - clip a) + L * (min (b - 1) 0 - min (a - 1) 0) +
      L * (max (b - 3) 0 - max (a - 3) 0) := by rw [← hsum]; ring
  rw [hdiff]
  exact ⟨by linarith, by linarith⟩

private lemma boxExt1D_tangent_ge {F d : ℝ → ℝ} {θ : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt F (d t) t)
    (hmono : ∀ a b : ℝ, a ≤ b → θ * (b - a) ≤ d b - d a) (x y : ℝ) :
    F y + d y * (x - y) + (θ / 2) * (x - y) ^ 2 ≤ F x := by
  let h : ℝ → ℝ := fun t ↦ F t - F y - d y * (t - y) - (θ / 2) * (t - y) ^ 2
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (d t - d y - θ * (t - y)) t := fun t ↦ by
    have ht1 : HasDerivAt (fun u ↦ F u - F y - d y * (u - y)) (d t - d y) t :=
      (((hderiv t).sub_const (F y)).sub
        (((hasDerivAt_id t).sub_const y).const_mul (d y))).congr_deriv (by ring)
    have ht2 : HasDerivAt (fun u ↦ (θ / 2) * (u - y) ^ 2) (θ * (t - y)) t := by
      have hsq := (((hasDerivAt_id t).sub_const y).pow 2).const_mul (θ / 2)
      refine hsq.congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat]
      ring
    exact ht1.sub ht2
  have hh_cont : Continuous h := continuous_iff_continuousAt.2 fun t ↦ (hh_deriv t).continuousAt
  have hh_y : h y = 0 := by simp [h]
  rcases le_total y x with hyx | hxy
  · have hmono_on : MonotoneOn h (Set.Ici y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici y) hh_cont.continuousOn
        (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Ici] at ht
      rw [(hh_deriv t).deriv]
      linarith [hmono y t ht.le]
    have hge := hmono_on (mem_Ici.2 le_rfl) (mem_Ici.2 hyx) hyx
    rw [hh_y] at hge
    dsimp only [h] at hge
    linarith
  · have hanti_on : AntitoneOn h (Set.Iic y) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic y) hh_cont.continuousOn
        (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Iic] at ht
      rw [(hh_deriv t).deriv]
      linarith [hmono t y ht.le]
    have hge := hanti_on (mem_Iic.2 hxy) (mem_Iic.2 le_rfl) hxy
    rw [hh_y] at hge
    dsimp only [h] at hge
    linarith

private lemma boxExt1D_sum_regularity {m : ℕ} {g g' : ℝ → ℝ} {θ₁ θ₃ θ L : ℝ}
    (hg : ∀ t ∈ Set.Icc (1 : ℝ) 3, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc (1 : ℝ) 3))
    (hg'_bounds : ∀ u v : ℝ, u ∈ Set.Icc (1 : ℝ) 3 → v ∈ Set.Icc (1 : ℝ) 3 → u ≤ v →
      θ * (v - u) ≤ g' v - g' u ∧ g' v - g' u ≤ L * (v - u))
    (hθ₁ : θ ≤ θ₁ ∧ θ₁ ≤ L) (hθ₃ : θ ≤ θ₃ ∧ θ₃ ≤ L) (hθ : 0 ≤ θ) (hL : 0 ≤ L) :
    let Φ : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ ∑ i : Fin m, boxExt1D g g' θ₁ θ₃ (x i)
    ContDiff ℝ 1 Φ ∧
      (∀ x : EuclideanSpace ℝ (Fin m),
        HasGradientAt Φ (WithLp.toLp 2 fun i : Fin m ↦ boxExt1DDeriv g' θ₁ θ₃ (x i)) x) ∧
      StrongConvexOn Set.univ θ Φ ∧
      (∀ u v : EuclideanSpace ℝ (Fin m), ‖∇ Φ u - ∇ Φ v‖ ≤ L * ‖u - v‖) := by
  intro Φ
  let F := boxExt1D g g' θ₁ θ₃
  let d := boxExt1DDeriv g' θ₁ θ₃
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (d t) t := hasDerivAt_boxExt1D θ₁ θ₃ hg
  have hd_cont : Continuous d := continuous_boxExt1DDeriv hg'_cont θ₁ θ₃
  have hF_c1 : ContDiff ℝ 1 F := contDiff_one_iff_deriv.2
    ⟨fun t ↦ (hF_deriv t).differentiableAt, hd_cont.congr fun t ↦ (hF_deriv t).deriv.symm⟩
  have hΦ_c1 : ContDiff ℝ 1 Φ := ContDiff.sum fun i _ ↦
    hF_c1.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hΦ_grad : ∀ x : EuclideanSpace ℝ (Fin m),
      HasGradientAt Φ (WithLp.toLp 2 fun i : Fin m ↦ d (x i)) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hterm : ∀ i : Fin m, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ F (z i))
        ((d (x i)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i ↦ by
      convert (hF_deriv (x i)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
        using 1
      ext v; simp
    refine (HasFDerivAt.fun_sum fun i _ ↦ hterm i).congr_fderiv ?_
    ext v; simp [PiLp.inner_apply, mul_comm]
  have hΦ_sc : StrongConvexOn Set.univ θ Φ := by
    rw [strongConvexOn_iff_gradient_tangent_le convex_univ
      fun z _ ↦ (hΦ_grad z).differentiableAt]
    intro x _ y _
    rw [(hΦ_grad y).gradient, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin m, (F (y i) + d (y i) * (x i - y i) + (θ / 2) * (x i - y i) ^ 2) ≤
        ∑ i : Fin m, F (x i) := Finset.sum_le_sum fun i _ ↦
      boxExt1D_tangent_ge hF_deriv
        (fun a b hab ↦ (boxExt1D_deriv_bounds hg'_bounds hθ₁ hθ₃ hab).1) (x i) (y i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hinner : ⟪WithLp.toLp 2 fun i : Fin m ↦ d (y i), x - y⟫_ℝ =
        ∑ i : Fin m, d (y i) * (x i - y i) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [RCLike.inner_apply, conj_trivial, mul_comm]
    have hns : ∑ i : Fin m, ‖(x - y) i‖ ^ 2 = ∑ i : Fin m, (x i - y i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    dsimp only [Φ]
    dsimp only [F] at hsum
    rw [hinner, hns]
    linarith
  have hΦ_lip : ∀ u v : EuclideanSpace ℝ (Fin m), ‖∇ Φ u - ∇ Φ v‖ ≤ L * ‖u - v‖ := by
    intro u v
    rw [(hΦ_grad u).gradient, (hΦ_grad v).gradient]
    have hd_lip : ∀ a b : ℝ, |d a - d b| ≤ L * |a - b| := fun a b ↦ by
      rcases le_total a b with hab | hba
      · obtain ⟨hlo, hhi⟩ := boxExt1D_deriv_bounds hg'_bounds hθ₁ hθ₃ hab
        have hnn : 0 ≤ d b - d a := (mul_nonneg hθ (sub_nonneg.2 hab)).trans hlo
        rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
        exact hhi
      · obtain ⟨hlo, hhi⟩ := boxExt1D_deriv_bounds hg'_bounds hθ₁ hθ₃ hba
        have hnn : 0 ≤ d a - d b := (mul_nonneg hθ (sub_nonneg.2 hba)).trans hlo
        rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.2 hba)]
        exact hhi
    have hsq : ‖WithLp.toLp 2 (fun i : Fin m ↦ d (u i)) -
        WithLp.toLp 2 (fun i : Fin m ↦ d (v i))‖ ^ 2 ≤ (L * ‖u - v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h1 := hd_lip (u i) (v i)
      have h2 := mul_self_le_mul_self (abs_nonneg _) h1
      simpa only [← sq, sq_abs, mul_pow] using h2
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
  exact ⟨hΦ_c1, hΦ_grad, hΦ_sc, hΦ_lip⟩

private def klBoxExt {m : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, boxExt1D (fun t ↦ μ * (t * Real.log t)) (fun t ↦ μ * (1 + Real.log t)) μ (μ / 3)
    (x i)

private def isBoxExt {m : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, boxExt1D (fun t ↦ -μ * Real.log t) (fun t ↦ -(μ / t)) μ (μ / 9) (x i)

private lemma klBoxExt_regularity (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 1 (klBoxExt (m := m) μ) ∧
      StrongConvexOn Set.univ (μ / 3) (klBoxExt (m := m) μ) ∧
      (∀ u v : EuclideanSpace ℝ (Fin m),
        ‖∇ (klBoxExt (m := m) μ) u - ∇ (klBoxExt (m := m) μ) v‖ ≤ μ * ‖u - v‖) ∧
      (∀ x y : EuclideanSpace ℝ (Fin m), x ∈ qfpBox m → y ∈ qfpBox m →
        bregmanDivergence (klBoxExt μ) x y = bregmanDivergence (klBregmanGen μ) x y) := by
  let g : ℝ → ℝ := fun t ↦ μ * (t * Real.log t)
  let g' : ℝ → ℝ := fun t ↦ μ * (1 + Real.log t)
  have hg : ∀ t ∈ Set.Icc (1 : ℝ) 3, HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
    convert (Real.hasDerivAt_mul_log ht0).const_mul μ using 1
    dsimp only [g']; ring
  have hg'_cont : ContinuousOn g' (Set.Icc (1 : ℝ) 3) :=
    continuousOn_const.mul (continuousOn_const.add
      (Real.continuousOn_log.mono fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'))
  have hlog_bnd : ∀ u v : ℝ, 1 ≤ u → u ≤ v → v ≤ 3 →
      (1 / 3 : ℝ) * (v - u) ≤ Real.log v - Real.log u ∧
        Real.log v - Real.log u ≤ 1 * (v - u) := by
    intro u v hu huv hv
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    have hv0 : 0 < v := hu0.trans_le huv
    have hupper := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
    rw [Real.log_div hv0.ne' hu0.ne'] at hupper
    have hlower := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
    rw [Real.log_div hu0.ne' hv0.ne'] at hlower
    have h1 : v / u - 1 ≤ v - u := by rw [sub_le_iff_le_add, div_le_iff₀ hu0]; nlinarith
    have h2 : 1 - u / v ≥ (1 / 3 : ℝ) * (v - u) := by
      have hm : (v - u) / v ≥ (v - u) / 3 := div_le_div_of_nonneg_left (sub_nonneg.2 huv) hv0 hv
      have heq : 1 - u / v = (v - u) / v := by field_simp [hv0.ne']
      linarith
    exact ⟨by linarith, by linarith⟩
  have hg'_bounds : ∀ u v : ℝ, u ∈ Set.Icc (1 : ℝ) 3 → v ∈ Set.Icc (1 : ℝ) 3 → u ≤ v →
      (μ / 3) * (v - u) ≤ g' v - g' u ∧ g' v - g' u ≤ μ * (v - u) := by
    intro u v hu hv huv
    obtain ⟨hlo, hhi⟩ := hlog_bnd u v hu.1 huv hv.2
    have hdiff : g' v - g' u = μ * (Real.log v - Real.log u) := by dsimp only [g']; ring
    rw [hdiff]
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hc1, hgrad, hsc, hlip⟩ := boxExt1D_sum_regularity (m := m) hg hg'_cont hg'_bounds
    ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ (by positivity) hμ.le
  refine ⟨hc1, hsc, hlip, fun x y hx hy ↦ ?_⟩
  have hgrad' : HasGradientAt (klBoxExt (m := m) μ) _ y := hgrad y
  have hkl := (hasGradientAt_klBregmanGen μ (qfpBox_subset_posOrthant m hy)).hasFDerivAt
  rw [hgrad'.hasFDerivAt.bregmanDivergence_eq, hkl.bregmanDivergence_eq]
  have hx' := mem_qfpBox_iff.1 hx
  have hy' := mem_qfpBox_iff.1 hy
  have hfx : klBoxExt μ x = klBregmanGen μ x := by
    rw [klBoxExt, klBregmanGen_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      boxExt1D_eq_on_Icc g g' μ (μ / 3) (hx' i)
  have hfy : klBoxExt μ y = klBregmanGen μ y := by
    rw [klBoxExt, klBregmanGen_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      boxExt1D_eq_on_Icc g g' μ (μ / 3) (hy' i)
  have hd : ∀ i : Fin m, boxExt1DDeriv g' μ (μ / 3) (y i) = μ * (1 + Real.log (y i)) := fun i ↦
    boxExt1DDeriv_eq_on_Icc g' μ (μ / 3) (hy' i)
  rw [hfx, hfy]
  simp only [toDual_apply_apply, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hd i]

private lemma isBoxExt_regularity (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 1 (isBoxExt (m := m) μ) ∧
      StrongConvexOn Set.univ (μ / 9) (isBoxExt (m := m) μ) ∧
      (∀ u v : EuclideanSpace ℝ (Fin m),
        ‖∇ (isBoxExt (m := m) μ) u - ∇ (isBoxExt (m := m) μ) v‖ ≤ μ * ‖u - v‖) ∧
      (∀ x y : EuclideanSpace ℝ (Fin m), x ∈ qfpBox m → y ∈ qfpBox m →
        bregmanDivergence (isBoxExt μ) x y = bregmanDivergence (isBregmanGen μ) x y) := by
  let g : ℝ → ℝ := fun t ↦ -μ * Real.log t
  let g' : ℝ → ℝ := fun t ↦ -(μ / t)
  have hg : ∀ t ∈ Set.Icc (1 : ℝ) 3, HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
    convert (Real.hasDerivAt_log ht0).const_mul (-μ) using 1
    dsimp only [g']; ring
  have hg'_cont : ContinuousOn g' (Set.Icc (1 : ℝ) 3) :=
    (continuousOn_const.div continuousOn_id
      fun t (ht : t ∈ Set.Icc (1 : ℝ) 3) ↦ (zero_lt_one.trans_le ht.1).ne').neg
  have hg'_bounds : ∀ u v : ℝ, u ∈ Set.Icc (1 : ℝ) 3 → v ∈ Set.Icc (1 : ℝ) 3 → u ≤ v →
      (μ / 9) * (v - u) ≤ g' v - g' u ∧ g' v - g' u ≤ μ * (v - u) := by
    intro u v hu hv huv
    have hu0 : 0 < u := zero_lt_one.trans_le hu.1
    have hv0 : 0 < v := hu0.trans_le huv
    have huv_pos : 0 < u * v := mul_pos hu0 hv0
    have huv_bnd : 1 ≤ u * v ∧ u * v ≤ 9 :=
      ⟨one_le_mul_of_one_le_of_one_le hu.1 hv.1, by nlinarith [hu.2, hv.2]⟩
    have hdiff : g' v - g' u = μ * (v - u) / (u * v) := by
      dsimp only [g']; field_simp [hu0.ne', hv0.ne']; ring
    rw [hdiff]
    constructor
    · rw [le_div_iff₀ huv_pos]
      have hnonneg : 0 ≤ (μ / 9) * (v - u) := mul_nonneg (by positivity) (sub_nonneg.2 huv)
      calc (μ / 9) * (v - u) * (u * v) ≤ (μ / 9) * (v - u) * 9 :=
            mul_le_mul_of_nonneg_left huv_bnd.2 hnonneg
        _ = μ * (v - u) := by ring
    · rw [div_le_iff₀ huv_pos]
      have hnonneg : 0 ≤ μ * (v - u) := mul_nonneg hμ.le (sub_nonneg.2 huv)
      calc μ * (v - u) = μ * (v - u) * 1 := (mul_one _).symm
        _ ≤ μ * (v - u) * (u * v) := mul_le_mul_of_nonneg_left huv_bnd.1 hnonneg
  obtain ⟨hc1, hgrad, hsc, hlip⟩ := boxExt1D_sum_regularity (m := m) hg hg'_cont hg'_bounds
    ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ (by positivity) hμ.le
  refine ⟨hc1, hsc, hlip, fun x y hx hy ↦ ?_⟩
  have hgrad' : HasGradientAt (isBoxExt (m := m) μ) _ y := hgrad y
  have his := (hasGradientAt_isBregmanGen μ (qfpBox_subset_posOrthant m hy)).hasFDerivAt
  rw [hgrad'.hasFDerivAt.bregmanDivergence_eq, his.bregmanDivergence_eq]
  have hx' := mem_qfpBox_iff.1 hx
  have hy' := mem_qfpBox_iff.1 hy
  have hfx : isBoxExt μ x = isBregmanGen μ x := by
    rw [isBoxExt, isBregmanGen_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      boxExt1D_eq_on_Icc g g' μ (μ / 9) (hx' i)
  have hfy : isBoxExt μ y = isBregmanGen μ y := by
    rw [isBoxExt, isBregmanGen_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      boxExt1D_eq_on_Icc g g' μ (μ / 9) (hy' i)
  have hd : ∀ i : Fin m, boxExt1DDeriv g' μ (μ / 9) (y i) = -(μ / y i) := fun i ↦
    boxExt1DDeriv_eq_on_Icc g' μ (μ / 9) (hy' i)
  rw [hfx, hfy]
  simp only [toDual_apply_apply, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hd i]

/-! ### Existence and convergence of `Alg(ij)` sequences in Section 4.3 -/

private lemma continuousOn_qfpBox_klBregmanGen (m : ℕ) (μ : ℝ) :
    ContinuousOn (klBregmanGen (m := m) μ) (qfpBox m) := fun _ hx ↦
  (hasGradientAt_klBregmanGen μ (qfpBox_subset_posOrthant m hx)).continuousAt.continuousWithinAt

private lemma continuousOn_qfpBox_isBregmanGen (m : ℕ) (μ : ℝ) :
    ContinuousOn (isBregmanGen (m := m) μ) (qfpBox m) := fun _ hx ↦
  (hasGradientAt_isBregmanGen μ (qfpBox_subset_posOrthant m hx)).continuousAt.continuousWithinAt

private lemma continuousOn_qfpBox_euclidBregmanGen (m : ℕ) (μ : ℝ) :
    ContinuousOn (euclidBregmanGen (m := m) μ) (qfpBox m) := fun x _ ↦
  (hasGradientAt_euclidBregmanGen μ x).continuousAt.continuousWithinAt

/-- General existence of an infinite `IsTiBPALMSeq` trajectory remaining inside `qfpBox m` for
any Bregman generators `φ₁, φ₂` that are continuous and strongly convex on `qfpBox m`. -/
theorem exists_qfp_tiBPALMSeq {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {a b : EuclideanSpace ℝ (Fin m)} {c d : ℝ} (hsub : qfpBox m ⊆ qfpHalfspace b d)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ₁_cont : ContinuousOn φ₁ (qfpBox m)) (hφ₂_cont : ContinuousOn φ₂ (qfpBox m))
    {θ₂ : ℝ} (hθ₂ : 0 < θ₂) (hφ₂_sc : StrongConvexOn (qfpBox m) θ₂ φ₂)
    {γ α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {α₁k β₁k α₂k β₂k : ℕ → ℝ}
    (hweights : ∀ k : ℕ, α₁k k ∈ Set.Icc 0 α₁ ∧ β₁k k ∈ Set.Icc 0 α₁ ∧
      α₂k k ∈ Set.Icc 0 α₂ ∧ β₂k k ∈ Set.Icc 0 α₂)
    {x₀ y₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ qfpBox m) (hy₀ : y₀ ∈ qfpBox m) :
    ∃ (x y : ℕ → EuclideanSpace ℝ (Fin m)),
      x 0 = x₀ ∧ y 0 = y₀ ∧
      IsTiBPALMSeq (qfpRegX M a b c d) (qfpCoupling γ)
        (VariationalAnalysis.charIndicator (qfpBox m))
        φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y ∧
      (∀ k : ℕ, x k ∈ qfpBox m ∧ y k ∈ qfpBox m) ∧
      (∀ k : ℕ, IsQfpXSubproblemSol (qfpBox m) (quadFracObj M a b c d) φ₁ γ (α₁k k) (α₂k k)
        (x k) (y k) (seqExt x₀ x₀ x (k + 1)) (seqExt x₀ x₀ x k) (x (k + 1))) ∧
      (∀ k : ℕ, IsQfpYSubproblemSol φ₂ γ (β₁k k) (β₂k k)
        (x (k + 1)) (y k) (seqExt y₀ y₀ y (k + 1)) (seqExt y₀ y₀ y k) (y (k + 1))) := by
  have hxStep : ∀ (k : ℕ) (xk xPrev xPrev2 yk : EuclideanSpace ℝ (Fin m)),
      ∃ xNext, IsQfpXSubproblemSol (qfpBox m) (quadFracObj M a b c d) φ₁ γ (α₁k k) (α₂k k)
        xk yk xPrev xPrev2 xNext := fun k xk xPrev xPrev2 yk ↦
    exists_isQfpXSubproblemSol hsub hφ₁_cont γ (α₁k k) (α₂k k) xk yk xPrev xPrev2
  have hyStep : ∀ (k : ℕ) (xNext yk yPrev yPrev2 : EuclideanSpace ℝ (Fin m)),
      ∃ yNext, IsQfpYSubproblemSol φ₂ γ (β₁k k) (β₂k k) xNext yk yPrev yPrev2 yNext :=
    fun k xNext yk yPrev yPrev2 ↦
      (existsUnique_isQfpYSubproblemSol hφ₂_cont hθ₂ hφ₂_sc γ (β₁k k) (β₂k k)
        xNext yk yPrev yPrev2).exists
  let St := (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))
  let step : ℕ → St → St := fun k st ↦
    let xNext := Classical.choose (hxStep k st.1.1 st.1.2.1 st.1.2.2 st.2.1)
    let yNext := Classical.choose (hyStep k xNext st.2.1 st.2.2.1 st.2.2.2)
    ((xNext, st.1.1, st.1.2.1), (yNext, st.2.1, st.2.2.1))
  let state : ℕ → St := Nat.rec ((x₀, x₀, x₀), (y₀, y₀, y₀)) step
  let x : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ (state k).1.1
  let y : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ (state k).2.1
  have hx0 : x 0 = x₀ := rfl
  have hy0 : y 0 = y₀ := rfl
  have hhist : ∀ k : ℕ,
      (state k).1.2.1 = seqExt x₀ x₀ x (k + 1) ∧ (state k).1.2.2 = seqExt x₀ x₀ x k ∧
      (state k).2.2.1 = seqExt y₀ y₀ y (k + 1) ∧ (state k).2.2.2 = seqExt y₀ y₀ y k := fun k ↦ by
    induction k with
    | zero => simp [state, seqExt_zero, seqExt_one]
    | succ k ih =>
      exact ⟨(seqExt_add_two x₀ x₀ x k).symm, ih.1, (seqExt_add_two y₀ y₀ y k).symm, ih.2.2.1⟩
  have hqfp_x : ∀ k : ℕ, IsQfpXSubproblemSol (qfpBox m) (quadFracObj M a b c d) φ₁ γ
      (α₁k k) (α₂k k) (x k) (y k) (seqExt x₀ x₀ x (k + 1)) (seqExt x₀ x₀ x k) (x (k + 1)) :=
    fun k ↦ by
      rcases hhist k with ⟨hx1, hx2, _, _⟩
      rw [← hx1, ← hx2]
      exact Classical.choose_spec
        (hxStep k (state k).1.1 (state k).1.2.1 (state k).1.2.2 (state k).2.1)
  have hqfp_y : ∀ k : ℕ, IsQfpYSubproblemSol φ₂ γ (β₁k k) (β₂k k)
      (x (k + 1)) (y k) (seqExt y₀ y₀ y (k + 1)) (seqExt y₀ y₀ y k) (y (k + 1)) :=
    fun k ↦ by
      rcases hhist k with ⟨_, _, hy1, hy2⟩
      rw [← hy1, ← hy2]
      exact Classical.choose_spec
        (hyStep k (x (k + 1)) (state k).2.1 (state k).2.2.1 (state k).2.2.2)
  have hbox : ∀ k : ℕ, x k ∈ qfpBox m ∧ y k ∈ qfpBox m := fun k ↦ by
    cases k with
    | zero => exact ⟨hx₀, hy₀⟩
    | succ k =>
      exact ⟨(isQfpXSubproblemSol_iff.1 (hqfp_x k)).1,
        (isQfpYSubproblemSol_iff.1 (hqfp_y k)).1⟩
  have hdom0 : twoBlockMk (x 0) (y 0) ∈ effectiveDom (twoBlockObj (qfpRegX M a b c d)
      (qfpCoupling γ) (VariationalAnalysis.charIndicator (qfpBox m))) := by
    rw [mem_effectiveDom_iff, twoBlockObj_qfpSplitObj, hx0, hy0,
      qfpSplitObj_of_mem _ _ _ _ _ _ ⟨hx₀, hsub hx₀⟩ hy₀]
    exact EReal.coe_lt_top _
  have hxmin : ∀ k : ℕ, IsMinOn (tiBPALMXSubObj (qfpRegX M a b c d) (qfpCoupling γ) φ₁
      (α₁k k) (α₂k k) (x k) (seqExt (x 0) (x 0) x (k + 1)) (seqExt (x 0) (x 0) x k) (y k))
      Set.univ (x (k + 1)) := fun k ↦ by
    rw [hx0, isMinOn_tiBPALMXSubObj_qfp_iff hsub]
    exact hqfp_x k
  have hymin : ∀ k : ℕ, IsMinOn (tiBPALMYSubObj (VariationalAnalysis.charIndicator (qfpBox m))
      (qfpCoupling γ) φ₂ (β₁k k) (β₂k k) (x (k + 1)) (y k) (seqExt (y 0) (y 0) y (k + 1))
      (seqExt (y 0) (y 0) y k)) Set.univ (y (k + 1)) := fun k ↦ by
    rw [hy0, isMinOn_tiBPALMYSubObj_qfp_iff]
    exact hqfp_y k
  exact ⟨x, y, hx0, hy0, isTiBPALMSeq_iff.2 ⟨hdom0, hα₁, hα₂, hweights, hxmin, hymin⟩,
    hbox, hqfp_x, hqfp_y⟩

/-- Section 4.3 `Alg(ij)` (`1 ≤ i, j ≤ 3`) well-definedness: all nine pairs from
`{klBregmanGen 36, isBregmanGen 36, euclidBregmanGen 36}` admit infinite `IsTiBPALMSeq`
trajectories inside `qfpBox m` at `γ = 10`, `μ = 36`, `α₁k = β₁k = 0.2`, `α₂k = β₂k = 0.3`. -/
theorem exists_qfp_algIJ_tiBPALMSeq {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {a b : EuclideanSpace ℝ (Fin m)} {c d : ℝ} (hsub : qfpBox m ⊆ qfpHalfspace b d)
    {x₀ y₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ qfpBox m) (hy₀ : y₀ ∈ qfpBox m)
    (i j : Fin 3) :
    let gens : Fin 3 → EuclideanSpace ℝ (Fin m) → ℝ :=
      ![klBregmanGen 36, isBregmanGen 36, euclidBregmanGen 36]
    ∃ (x y : ℕ → EuclideanSpace ℝ (Fin m)),
      x 0 = x₀ ∧ y 0 = y₀ ∧
      IsTiBPALMSeq (qfpRegX M a b c d) (qfpCoupling 10)
        (VariationalAnalysis.charIndicator (qfpBox m))
        (gens i) (gens j) (1 / 5) (3 / 10)
        (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 5) (fun _ ↦ 3 / 10) (fun _ ↦ 3 / 10) x y ∧
      (∀ k : ℕ, x k ∈ qfpBox m ∧ y k ∈ qfpBox m) ∧
      (∀ k : ℕ, IsQfpXSubproblemSol (qfpBox m) (quadFracObj M a b c d) (gens i) 10 (1 / 5) (3 / 10)
        (x k) (y k) (seqExt x₀ x₀ x (k + 1)) (seqExt x₀ x₀ x k) (x (k + 1))) ∧
      (∀ k : ℕ, IsQfpYSubproblemSol (gens j) 10 (1 / 5) (3 / 10)
        (x (k + 1)) (y k) (seqExt y₀ y₀ y (k + 1)) (seqExt y₀ y₀ y k) (y (k + 1))) := by
  intro gens
  have hsc := strongConvexOn_qfpBox_generators_36 m
  have hcont : ∀ idx : Fin 3, ContinuousOn (gens idx) (qfpBox m) := fun idx ↦ by
    fin_cases idx
    · exact continuousOn_qfpBox_klBregmanGen m 36
    · exact continuousOn_qfpBox_isBregmanGen m 36
    · exact continuousOn_qfpBox_euclidBregmanGen m 36
  have hsc_one : ∀ idx : Fin 3, StrongConvexOn (qfpBox m) 1 (gens idx) := fun idx ↦ by
    fin_cases idx
    · exact hsc.2.2.2.1
    · exact hsc.2.2.2.2.1
    · exact hsc.2.2.2.2.2
  exact exists_qfp_tiBPALMSeq hsub (hcont i) (hcont j) one_pos (hsc_one j)
    (by norm_num) (by norm_num)
    (fun _ ↦ ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩,
      ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩)
    hx₀ hy₀

private lemma isTiBPALMSeq_qfp_congr_bregman {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {a b : EuclideanSpace ℝ (Fin m)} {c d γ α₁ α₂ : ℝ} {α₁k β₁k α₂k β₂k : ℕ → ℝ}
    (hsub : qfpBox m ⊆ qfpHalfspace b d) {φ₁ φ₁' φ₂ φ₂' : EuclideanSpace ℝ (Fin m) → ℝ}
    (hdiv₁ : ∀ u v : EuclideanSpace ℝ (Fin m), u ∈ qfpBox m → v ∈ qfpBox m →
      bregmanDivergence φ₁ u v = bregmanDivergence φ₁' u v)
    (hdiv₂ : ∀ u v : EuclideanSpace ℝ (Fin m), u ∈ qfpBox m → v ∈ qfpBox m →
      bregmanDivergence φ₂ u v = bregmanDivergence φ₂' u v)
    {x y : ℕ → EuclideanSpace ℝ (Fin m)}
    (hseq : IsTiBPALMSeq (qfpRegX M a b c d) (qfpCoupling γ)
      (VariationalAnalysis.charIndicator (qfpBox m)) φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y)
    (hbox : ∀ k : ℕ, x k ∈ qfpBox m ∧ y k ∈ qfpBox m) :
    IsTiBPALMSeq (qfpRegX M a b c d) (qfpCoupling γ)
      (VariationalAnalysis.charIndicator (qfpBox m)) φ₁' φ₂' α₁ α₂ α₁k β₁k α₂k β₂k x y := by
  rcases isTiBPALMSeq_iff.1 hseq with ⟨hdom, hα₁, hα₂, hwt, hxmin, hymin⟩
  refine isTiBPALMSeq_iff.2 ⟨hdom, hα₁, hα₂, hwt, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hxk : x k ∈ qfpBox m := (hbox k).1
    have hx_next : x (k + 1) ∈ qfpBox m := (hbox (k + 1)).1
    have hq := isQfpXSubproblemSol_iff.1 ((isMinOn_tiBPALMXSubObj_qfp_iff hsub).1 (hxmin k))
    rw [isMinOn_tiBPALMXSubObj_qfp_iff hsub, isQfpXSubproblemSol_iff]
    refine ⟨hx_next, fun u hu ↦ ?_⟩
    have hle := hq.2 u hu
    simp only [qfpXSubObj_def] at hle ⊢
    rw [← hdiv₁ (x (k + 1)) (x k) hx_next hxk, ← hdiv₁ u (x k) hu hxk]
    exact hle
  · have hyk : y k ∈ qfpBox m := (hbox k).2
    have hy_next : y (k + 1) ∈ qfpBox m := (hbox (k + 1)).2
    have hq := isQfpYSubproblemSol_iff.1 (isMinOn_tiBPALMYSubObj_qfp_iff.1 (hymin k))
    rw [isMinOn_tiBPALMYSubObj_qfp_iff, isQfpYSubproblemSol_iff]
    refine ⟨hy_next, fun v hv ↦ ?_⟩
    have hle := hq.2 v hv
    simp only [qfpYSubObj_def] at hle ⊢
    rw [← hdiv₂ (y (k + 1)) (y k) hy_next hyk, ← hdiv₂ v (y k) hv hyk]
    exact hle

/-- General convergence theorem for Section 4.3 `Alg(ij)` using smooth global extensions of
`klBregmanGen 36` (`θ = 12`), `isBregmanGen 36` (`θ = 4`), and `euclidBregmanGen 36` (`θ = 36`):
whenever `γ > 0`, `γ < θ₁`, `γ < θ₂`, and `2 * (α₁ + α₂) < min (θ₁ - γ) (θ₂ - γ)`, any
`qfpBox m ⊆ qfpHalfspace b d` admits a TiBPALM trajectory from `(x₀, y₀) ∈ qfpBox m` converging in
finite length to a critical point `zStar ∈ criticalSet L`. -/
theorem exists_qfp_alg_converges {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ)
    (hsub : qfpBox m ⊆ qfpHalfspace b d) (i j : Fin 3)
    {γ α₁ α₂ : ℝ} (hγ : 0 < γ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {α₁k β₁k α₂k β₂k : ℕ → ℝ}
    (hweights : ∀ k : ℕ, α₁k k ∈ Set.Icc 0 α₁ ∧ β₁k k ∈ Set.Icc 0 α₁ ∧
      α₂k k ∈ Set.Icc 0 α₂ ∧ β₂k k ∈ Set.Icc 0 α₂)
    (hstep : 2 * (α₁ + α₂) < min ((![12, 4, 36] i : ℝ) - γ) ((![12, 4, 36] j : ℝ) - γ))
    {x₀ y₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ qfpBox m) (hy₀ : y₀ ∈ qfpBox m) :
    let gens : Fin 3 → EuclideanSpace ℝ (Fin m) → ℝ :=
      ![klBregmanGen 36, isBregmanGen 36, euclidBregmanGen 36]
    let f := qfpRegX M a b c d
    let Q := qfpCoupling (m := m) γ
    let g := (VariationalAnalysis.charIndicator (qfpBox m) : EuclideanSpace ℝ (Fin m) → EReal)
    let L := twoBlockObj f Q g
    ∃ (x y : ℕ → EuclideanSpace ℝ (Fin m))
      (zStar : TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))),
      x 0 = x₀ ∧ y 0 = y₀ ∧
      IsTiBPALMSeq f Q g (gens i) (gens j) α₁ α₂ α₁k β₁k α₂k β₂k x y ∧
      (∀ k : ℕ, x k ∈ qfpBox m ∧ y k ∈ qfpBox m) ∧
      zStar ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ twoBlockMk (x k) (y k)) ∧
      Summable (fun k : ℕ ↦ ‖twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k)‖) ∧
      Tendsto (fun k : ℕ ↦ twoBlockMk (x k) (y k)) atTop (𝓝 zStar) ∧
      twoBlockFst zStar ∈ qfpBox m ∧ twoBlockSnd zStar ∈ qfpBox m ∧
      zStar ∈ criticalSet L := by
  intro gens f Q g L
  let extGens : Fin 3 → EuclideanSpace ℝ (Fin m) → ℝ :=
    ![klBoxExt 36, isBoxExt 36, euclidBregmanGen 36]
  let θs : Fin 3 → ℝ := ![12, 4, 36]
  have heu_reg :
      ContDiff ℝ 1 (euclidBregmanGen (m := m) 36) ∧
        StrongConvexOn Set.univ 36 (euclidBregmanGen (m := m) 36) ∧
        (∀ u v : EuclideanSpace ℝ (Fin m),
          ‖∇ (euclidBregmanGen (m := m) 36) u - ∇ (euclidBregmanGen (m := m) 36) v‖ ≤
            36 * ‖u - v‖) ∧
        (∀ u v : EuclideanSpace ℝ (Fin m), u ∈ qfpBox m → v ∈ qfpBox m →
          bregmanDivergence (euclidBregmanGen 36) u v =
            bregmanDivergence (euclidBregmanGen 36) u v) := by
    have hc1_eu : ContDiff ℝ 1 (euclidBregmanGen (m := m) 36) := by
      rw [show euclidBregmanGen (m := m) 36 = fun z ↦ (36 / 2 : ℝ) * ‖z‖ ^ 2 from
        funext fun z ↦ euclidBregmanGen_def 36 z]
      exact contDiff_const.mul (contDiff_id.norm_sq ℝ)
    refine ⟨hc1_eu, strongConvexOn_euclidBregmanGen 36, fun u v ↦ ?_, fun _ _ _ _ ↦ rfl⟩
    rw [gradient_euclidBregmanGen, gradient_euclidBregmanGen, ← smul_sub, norm_smul]
    norm_num
  have hreg : ∀ idx : Fin 3,
      ContDiff ℝ 1 (extGens idx) ∧
        StrongConvexOn Set.univ (θs idx) (extGens idx) ∧
        (∀ u v : EuclideanSpace ℝ (Fin m),
          ‖∇ (extGens idx) u - ∇ (extGens idx) v‖ ≤ 36 * ‖u - v‖) ∧
        (∀ u v : EuclideanSpace ℝ (Fin m), u ∈ qfpBox m → v ∈ qfpBox m →
          bregmanDivergence (gens idx) u v = bregmanDivergence (extGens idx) u v) := by
    intro idx
    fin_cases idx
    · obtain ⟨hc1, hsc, hlip, hdiv⟩ := klBoxExt_regularity m (μ := 36) (by norm_num)
      refine ⟨hc1, ?_, hlip, fun u v hu hv ↦ (hdiv u v hu hv).symm⟩
      change StrongConvexOn Set.univ 12 (klBoxExt (m := m) 36)
      rw [show (12 : ℝ) = 36 / 3 by norm_num]
      exact hsc
    · obtain ⟨hc1, hsc, hlip, hdiv⟩ := isBoxExt_regularity m (μ := 36) (by norm_num)
      refine ⟨hc1, ?_, hlip, fun u v hu hv ↦ (hdiv u v hu hv).symm⟩
      change StrongConvexOn Set.univ 4 (isBoxExt (m := m) 36)
      rw [show (4 : ℝ) = 36 / 9 by norm_num]
      exact hsc
    · exact heu_reg
  have hsc := strongConvexOn_qfpBox_generators_36 m
  have hcont : ∀ idx : Fin 3, ContinuousOn (gens idx) (qfpBox m) := fun idx ↦ by
    fin_cases idx
    · exact continuousOn_qfpBox_klBregmanGen m 36
    · exact continuousOn_qfpBox_isBregmanGen m 36
    · exact continuousOn_qfpBox_euclidBregmanGen m 36
  have hsc_one : ∀ idx : Fin 3, StrongConvexOn (qfpBox m) 1 (gens idx) := fun idx ↦ by
    fin_cases idx
    · exact hsc.2.2.2.1
    · exact hsc.2.2.2.2.1
    · exact hsc.2.2.2.2.2
  obtain ⟨x, y, hx0, hy0, hseq, hbox, _, _⟩ :=
    exists_qfp_tiBPALMSeq hsub (hcont i) (hcont j) one_pos (hsc_one j) hα₁ hα₂ hweights hx₀ hy₀
  have hseq_ext : IsTiBPALMSeq f Q g (extGens i) (extGens j) α₁ α₂ α₁k β₁k α₂k β₂k x y :=
    isTiBPALMSeq_qfp_congr_bregman hsub (hreg i).2.2.2 (hreg j).2.2.2 hseq hbox
  have hθ₁_gt : γ < θs i := by
    have hlt := lt_of_le_of_lt (by positivity : 0 ≤ 2 * (α₁ + α₂)) hstep
    exact sub_pos.1 (hlt.trans_le (min_le_left _ _))
  have hθ₂_gt : γ < θs j := by
    have hlt := lt_of_le_of_lt (by positivity : 0 ≤ 2 * (α₁ + α₂)) hstep
    exact sub_pos.1 (hlt.trans_le (min_le_right _ _))
  have hmod : HasBoundedModuli (fun _ ↦ γ) (fun _ ↦ γ) x y γ γ γ γ (θs i) (θs j) :=
    hasBoundedModuli_iff.2 ⟨hγ, hγ, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ ⟨le_rfl, le_rfl⟩,
      hθ₁_gt, hθ₂_gt⟩
  have hf_prop := isProperPotential_qfpRegX M a b c d hsub
  have hf_lsc := lowerSemicontinuous_qfpRegX M a b c d hsub
  have hg_prop := (isProperPotential_and_lsc_charIndicator_qfpBox m).1
  have hg_lsc := (isProperPotential_and_lsc_charIndicator_qfpBox m).2
  have hQ_c1 : ContDiff ℝ 1 Q := (contDiff_qfpCoupling γ).of_le (by simp)
  have hL_coer := isCoercive_twoBlockObj_qfp M a b c d γ
  obtain ⟨_, _, hωne, hH3, hconv⟩ := tiBPALM_theorem31 hf_prop hf_lsc hg_prop hg_lsc hQ_c1
    (lipschitz_gradient_qfpCoupling hγ) (hasBlockLipschitzGrad_qfpCoupling hγ.le) hL_coer
    (hreg i).2.1 (hreg i).1 (hreg i).2.2.1 (hreg j).2.1 (hreg j).1 (hreg j).2.2.1
    hmod hstep hseq_ext
  obtain ⟨zStar, hzStar⟩ := hωne
  have hH_kl : IsKLFunction (benefitFun L α₁ α₂) :=
    isKLFunction_benefitFun_qfpSplitObj M a b c d γ α₁ α₂ hsub
  have hzStar_dom : threeStepMk zStar zStar zStar ∈ effectiveDom (benefitFun L α₁ α₂) := by
    obtain ⟨σ, _, hσ_lim, hH_lim⟩ := satisfiesH3_iff.1 (hH3 zStar hzStar)
    have hL_prop := isProperPotential_twoBlockObj (Q := qfpCoupling γ) hf_prop hg_prop
    have hL_lsc := lowerSemicontinuous_twoBlockObj hf_prop hf_lsc hQ_c1.continuous hg_prop hg_lsc
    obtain ⟨mL, hmL⟩ := exists_real_lowerBound_of_isCoercive hL_prop hL_lsc hL_coer
    obtain ⟨hH1, _, _, _, _, _⟩ := tiBPALM_lemma31 ⟨mL, hmL⟩ hQ_c1
      (hasBlockLipschitzGrad_qfpCoupling hγ.le) (hreg i).2.1 (hreg i).1
      (hreg j).2.1 (hreg j).1 hmod hstep hseq_ext
    have hanti : ∀ k : ℕ, benefitFun L α₁ α₂ (twoStepTripleSeq (twoBlockMk (x 0) (y 0))
        (twoBlockMk (x 0) (y 0)) (fun n ↦ twoBlockMk (x n) (y n)) k) ≤
        benefitFun L α₁ α₂ (twoStepTripleSeq (twoBlockMk (x 0) (y 0))
          (twoBlockMk (x 0) (y 0)) (fun n ↦ twoBlockMk (x n) (y n)) 0) := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have hstep_k := (satisfiesH1_iff.1 hH1).2 k
        have ha_pos := (satisfiesH1_iff.1 hH1).1
        have hnn : (0 : EReal) ≤ (((min (θs i - γ) (θs j - γ) - 2 * (α₁ + α₂)) / 2 *
            ‖twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k)‖ ^ 2 : ℝ) : EReal) :=
          EReal.coe_nonneg.2 (mul_nonneg ha_pos.le (sq_nonneg _))
        exact ((le_add_of_nonneg_right hnn).trans hstep_k).trans ih
    have htop0 : benefitFun L α₁ α₂ (twoStepTripleSeq (twoBlockMk (x 0) (y 0))
        (twoBlockMk (x 0) (y 0)) (fun n ↦ twoBlockMk (x n) (y n)) 0) < ⊤ := by
      rw [twoStepTripleSeq_zero, benefitFun_diag]
      exact mem_effectiveDom_iff.1 (isTiBPALMSeq_iff.1 hseq).1
    rw [mem_effectiveDom_iff]
    exact (le_of_tendsto hH_lim (Eventually.of_forall fun k ↦ hanti (σ k))).trans_lt htop0
  obtain ⟨hsumm, hlim, _, hcritL⟩ :=
    hconv zStar hzStar ((isKLFunction_iff.1 hH_kl).2.2 _ hzStar_dom)
  have hfst_box : twoBlockFst zStar ∈ qfpBox m :=
    (isClosed_qfpBox m).mem_of_tendsto (continuous_twoBlockFst.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun k ↦ by
        dsimp only [Function.comp_apply]; rw [twoBlockFst_mk]; exact (hbox k).1)
  have hsnd_box : twoBlockSnd zStar ∈ qfpBox m :=
    (isClosed_qfpBox m).mem_of_tendsto (continuous_twoBlockSnd.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun k ↦ by
        dsimp only [Function.comp_apply]; rw [twoBlockSnd_mk]; exact (hbox k).2)
  exact ⟨x, y, zStar, hx0, hy0, hseq, hbox, hzStar, hsumm, hlim, hfst_box, hsnd_box, hcritL⟩

/-- Section 4.3 convergence specialization for `Alg(33)` (`euclidBregmanGen 36`, `γ = 10`,
`α₁ = 0.2`, `α₂ = 0.3`) whenever `qfpBox m ⊆ qfpHalfspace b d`. -/
theorem exists_qfp_alg33_tiBPALM_converges {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ)
    (hsub : qfpBox m ⊆ qfpHalfspace b d)
    {x₀ y₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ qfpBox m) (hy₀ : y₀ ∈ qfpBox m) :
    let f := qfpRegX M a b c d
    let Q := qfpCoupling (m := m) 10
    let g := (VariationalAnalysis.charIndicator (qfpBox m) : EuclideanSpace ℝ (Fin m) → EReal)
    let L := twoBlockObj f Q g
    ∃ (x y : ℕ → EuclideanSpace ℝ (Fin m))
      (zStar : TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))),
      x 0 = x₀ ∧ y 0 = y₀ ∧
      IsTiBPALMSeq f Q g (euclidBregmanGen 36) (euclidBregmanGen 36) (1 / 5) (3 / 10)
        (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 5) (fun _ ↦ 3 / 10) (fun _ ↦ 3 / 10) x y ∧
      (∀ k : ℕ, x k ∈ qfpBox m ∧ y k ∈ qfpBox m) ∧
      zStar ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ twoBlockMk (x k) (y k)) ∧
      Summable (fun k : ℕ ↦ ‖twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k)‖) ∧
      Tendsto (fun k : ℕ ↦ twoBlockMk (x k) (y k)) atTop (𝓝 zStar) ∧
      twoBlockFst zStar ∈ qfpBox m ∧ twoBlockSnd zStar ∈ qfpBox m ∧
      zStar ∈ criticalSet L :=
  exists_qfp_alg_converges M a b c d hsub 2 2 (γ := 10) (α₁ := 1 / 5) (α₂ := 3 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩,
      ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩)
    (lt_min (by norm_num) (by norm_num)) hx₀ hy₀

/-! ### Non-degenerate Problem 1 witnesses for `Alg(33)` and all `Alg(ij)` -/

private lemma problem1_strict_decrease_step0 (i : Fin 3) :
    let gens : Fin 3 → EuclideanSpace ℝ (Fin 5) → ℝ :=
      ![klBregmanGen 36, isBregmanGen 36, euclidBregmanGen 36]
    let x₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun _ ↦ 3)
    let z : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![59 / 20, 3, 3, 3, 3]
    z ∈ qfpBox 5 ∧
      quadFracObj problem1Matrix problem1VecA problem1VecB (-2) 20 z +
        bregmanDivergence (gens i) z x₀ <
      quadFracObj problem1Matrix problem1VecA problem1VecB (-2) 20 x₀ +
        bregmanDivergence (gens i) x₀ x₀ := by
  intro gens x₀ z
  have hz_box : z ∈ qfpBox 5 := mem_qfpBox_iff.2 fun k ↦ by
    fin_cases k <;> simp [z]; norm_num
  have hx₀_box : x₀ ∈ qfpBox 5 := mem_qfpBox_iff.2 fun _ ↦ ⟨by norm_num [x₀], by norm_num [x₀]⟩
  have hz_pos : z ∈ posOrthant 5 := qfpBox_subset_posOrthant 5 hz_box
  have hx₀_pos : x₀ ∈ posOrthant 5 := qfpBox_subset_posOrthant 5 hx₀_box
  have hf_x₀ : quadFracObj problem1Matrix problem1VecA problem1VecB (-2) 20 x₀ = 316 / 23 := by
    simp only [quadFracObj_def, PiLp.inner_apply, Fin.sum_univ_five, mulVec, dotProduct,
      problem1Matrix_apply, problem1VecA_apply, problem1VecB_apply, x₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
    norm_num
  have hf_z : quadFracObj problem1Matrix problem1VecA problem1VecB (-2) 20 z =
      125425 / 9180 := by
    simp only [quadFracObj_def, PiLp.inner_apply, Fin.sum_univ_five, mulVec, dotProduct,
      problem1Matrix_apply, problem1VecA_apply, problem1VecB_apply, z, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
    norm_num
  have hbreg_le : bregmanDivergence (gens i) z x₀ ≤ 9 / 200 := by
    have hz0 : z 0 = 59 / 20 := rfl
    have hz1 : z 1 = 3 := rfl
    have hz2 : z 2 = 3 := rfl
    have hz3 : z 3 = 3 := rfl
    have hz4 : z 4 = 3 := rfl
    have hx_all : ∀ k : Fin 5, x₀ k = 3 := fun _ ↦ rfl
    fin_cases i
    · change bregmanDivergence (klBregmanGen 36) z x₀ ≤ 9 / 200
      rw [bregmanDivergence_klBregmanGen 36 hz_pos hx₀_pos]
      have hrest : ∑ k : Fin 5, (z k * Real.log (z k / x₀ k) + x₀ k - z k) =
          (59 / 20 : ℝ) * Real.log (59 / 60) + 1 / 20 := by
        rw [Fin.sum_univ_five]
        simp only [hz0, hz1, hz2, hz3, hz4, hx_all]
        norm_num
        ring
      rw [hrest]
      have hlog : Real.log (59 / 60 : ℝ) ≤ -1 / 60 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 59 / 60)]
      nlinarith
    · change bregmanDivergence (isBregmanGen 36) z x₀ ≤ 9 / 200
      rw [bregmanDivergence_isBregmanGen 36 hz_pos hx₀_pos]
      have hrest : ∑ k : Fin 5, (z k / x₀ k - Real.log (z k / x₀ k) - 1) =
          Real.log (60 / 59) - 1 / 60 := by
        rw [Fin.sum_univ_five]
        simp only [hz0, hz1, hz2, hz3, hz4, hx_all]
        have hlog_inv : Real.log ((59 / 20 : ℝ) / 3) = -Real.log (60 / 59) := by
          rw [show (59 / 20 : ℝ) / 3 = (60 / 59)⁻¹ by norm_num, Real.log_inv]
        rw [hlog_inv]
        norm_num
        ring
      rw [hrest]
      have hlog : Real.log (60 / 59 : ℝ) ≤ 1 / 59 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 60 / 59)]
      nlinarith
    · change bregmanDivergence (euclidBregmanGen 36) z x₀ ≤ 9 / 200
      rw [bregmanDivergence_euclidBregmanGen 36 z x₀, EuclideanSpace.norm_sq_eq]
      have hsq : ∑ k : Fin 5, ‖(z - x₀) k‖ ^ 2 = (1 / 20 : ℝ) ^ 2 := by
        rw [Fin.sum_univ_five]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hz0, hz1, hz2, hz3, hz4, hx_all]
        norm_num
      rw [hsq]
      linarith
  have hbreg0 : bregmanDivergence (gens i) x₀ x₀ = 0 := bregmanDivergence_self _ _
  refine ⟨hz_box, ?_⟩
  rw [hf_x₀, hf_z, hbreg0, add_zero]
  linarith

/-- Non-degenerate Problem 1 witness (`m = 5`, `x₀ = y₀ = (3, 3, 3, 3, 3) ∈ qfpBox 5`) for
`Alg(33)` at the Section 4.3 experimental parameters (`γ = 10`, `μ = 36`, `α₁k = β₁k = 0.2`,
`α₂k = β₂k = 0.3`): the sequence converges in finite length to `zStar ∈ criticalSet L` and takes
a nontrivial first step `x 1 ≠ x₀`. -/
theorem exists_nondegenerate_problem1_alg33_tiBPALM_witness :
    let x₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun _ ↦ 3)
    let f := qfpRegX problem1Matrix problem1VecA problem1VecB (-2) 20
    let Q := qfpCoupling (m := 5) 10
    let g := (VariationalAnalysis.charIndicator (qfpBox 5) : EuclideanSpace ℝ (Fin 5) → EReal)
    let L := twoBlockObj f Q g
    ∃ (x y : ℕ → EuclideanSpace ℝ (Fin 5))
      (zStar : TwoBlockSpace (EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5))),
      x 0 = x₀ ∧ y 0 = x₀ ∧
      IsTiBPALMSeq f Q g (euclidBregmanGen 36) (euclidBregmanGen 36) (1 / 5) (3 / 10)
        (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 5) (fun _ ↦ 3 / 10) (fun _ ↦ 3 / 10) x y ∧
      (∀ k : ℕ, x k ∈ qfpBox 5 ∧ y k ∈ qfpBox 5) ∧
      Summable (fun k : ℕ ↦ ‖twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k)‖) ∧
      Tendsto (fun k : ℕ ↦ twoBlockMk (x k) (y k)) atTop (𝓝 zStar) ∧
      zStar ∈ criticalSet L ∧
      x 1 ≠ x₀ := by
  intro x₀ f Q g L
  have hx₀ : x₀ ∈ qfpBox 5 := mem_qfpBox_iff.2 fun _ ↦ ⟨by norm_num [x₀], by norm_num [x₀]⟩
  obtain ⟨x, y, zStar, hx0, hy0, hseq, hbox, _, hsumm, hlim, _, _, hcrit⟩ :=
    exists_qfp_alg33_tiBPALM_converges problem1Matrix problem1VecA problem1VecB (-2) 20
      qfpBox_subset_problem1_halfspace hx₀ hx₀
  have hne : x 1 ≠ x₀ := by
    intro hx1
    obtain ⟨hz_box, hlt⟩ := problem1_strict_decrease_step0 2
    have hmin := isQfpXSubproblemSol_iff.1
      ((isMinOn_tiBPALMXSubObj_qfp_iff qfpBox_subset_problem1_halfspace).1
        ((isTiBPALMSeq_iff.1 hseq).2.2.2.2.1 0))
    have hle := hmin.2 (WithLp.toLp 2 ![59 / 20, 3, 3, 3, 3]) hz_box
    rw [hx1, hx0, hy0, seqExt_zero, seqExt_one] at hle
    simp only [qfpXSubObj_def, sub_self, smul_zero, inner_zero_right, add_zero, mul_zero] at hle
    exact not_le_of_gt hlt hle
  exact ⟨x, y, zStar, hx0, hy0, hseq, hbox, hsumm, hlim, hcrit, hne⟩

/-- Non-degenerate Problem 1 witness (`m = 5`, `x₀ = y₀ = (3, 3, 3, 3, 3) ∈ qfpBox 5`) for all
nine `Alg(ij)` variants (`1 ≤ i, j ≤ 3`, `γ = 10`, `μ = 36`, `α₁k = β₁k = 0.2`, `α₂k = β₂k = 0.3`),
confirming `IsTiBPALMSeq` and nontrivial motion `x 1 ≠ x₀` for every pair `(i, j)`. -/
theorem exists_nondegenerate_problem1_algIJ_witness (i j : Fin 3) :
    let gens : Fin 3 → EuclideanSpace ℝ (Fin 5) → ℝ :=
      ![klBregmanGen 36, isBregmanGen 36, euclidBregmanGen 36]
    let x₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun _ ↦ 3)
    ∃ (x y : ℕ → EuclideanSpace ℝ (Fin 5)),
      x 0 = x₀ ∧ y 0 = x₀ ∧
      IsTiBPALMSeq (qfpRegX problem1Matrix problem1VecA problem1VecB (-2) 20)
        (qfpCoupling 10) (VariationalAnalysis.charIndicator (qfpBox 5))
        (gens i) (gens j) (1 / 5) (3 / 10)
        (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 5) (fun _ ↦ 3 / 10) (fun _ ↦ 3 / 10) x y ∧
      (∀ k : ℕ, x k ∈ qfpBox 5 ∧ y k ∈ qfpBox 5) ∧
      x 1 ≠ x₀ := by
  intro gens x₀
  have hx₀ : x₀ ∈ qfpBox 5 := mem_qfpBox_iff.2 fun _ ↦ ⟨by norm_num [x₀], by norm_num [x₀]⟩
  obtain ⟨x, y, hx0, hy0, hseq, hbox, hqx, _⟩ :=
    exists_qfp_algIJ_tiBPALMSeq qfpBox_subset_problem1_halfspace hx₀ hx₀ i j
  have hne : x 1 ≠ x₀ := by
    intro hx1
    obtain ⟨hz_box, hlt⟩ := problem1_strict_decrease_step0 i
    have hle := (isQfpXSubproblemSol_iff.1 (hqx 0)).2 (WithLp.toLp 2 ![59 / 20, 3, 3, 3, 3]) hz_box
    rw [hx1, hx0, hy0, seqExt_zero, seqExt_one] at hle
    simp only [qfpXSubObj_def, sub_self, smul_zero, inner_zero_right, add_zero, mul_zero] at hle
    exact not_le_of_gt hlt hle
  exact ⟨x, y, hx0, hy0, hseq, hbox, hne⟩

end Papers.arxiv_2306_07614
end
end
