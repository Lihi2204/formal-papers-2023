module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiao Wangni, "Deep Nonparametric
   Convexified Filtering for Computational Photography, Image Synthesis and Adversarial
   Defense", arXiv:2309.06724 (v1), https://arxiv.org/abs/2309.06724v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.NullspaceStrongConvexity
public import PaperLib.Optimization.FirstOrder.SubspaceFactored
public import PaperLib.Optimization.FirstOrder.SubspaceQuasiNewton
public import Papers.arxiv_2309_06724.NullspaceOptimization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Closed-Loop BFGS Witnesses on $\mathbb{R}^4$ (`arXiv:2309.06724v1`, Section 5)

Concrete finite-dimensional witnesses on `EuclideanSpace ℝ (Fin 4)` instantiating the Section 5
CNSC and closed-loop BFGS theory from `Papers.arxiv_2309_06724.NullspaceOptimization`:

1. **Rank-2 Non-Quadratic CNSC Witness (`paper_fin4_rank2_cnsc_witness`)**:
   - Exercises `IsPaperCnsc`, `IsPaperCnscFin`, `TauCeti.IsPolyakLojasiewicz`, `(3 / 5)^k` GD
     linear convergence, and failure of full-space `μ`-strong convexity on $\mathbb{R}^4$.
2. **Closed-Loop BFGS Trajectory Witness (`paper_cnsc_bfgs_trajectory_witness`)**:
   - Exercises `paper_cnsc_bfgs_closed_loop` with exact BFGS updates from `B 0 = 1`, exact
     quasi-Newton quadratic subproblem minimizers `d t`, `Optimization.SatisfiesArmijo` steps
     (`ξ = 1 / 4`), automatic strict secant curvature `0 < o_t ⬝ᵥ s_t`, orthogonal-complement
     preservation on `Φᗮ`, and strict objective descent `f (y (t + 1)) < f (y t)`.

## Formalization Notes

None (all witness properties satisfy the repaired Section 5 formulation; see
[README.md#formalization-notes](../../README.md#formalization-notes)).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2309_06724

section BFGSWitnesses

/-- Concrete `EuclideanSpace ℝ (Fin 4)` rank-2 CNSC separation witness instantiating `IsPaperCnsc`,
`IsPaperCnscFin`, `TauCeti.IsPolyakLojasiewicz`, `(3 / 5)^k` GD linear rate, and failure of global
full-space strong convexity. -/
theorem paper_fin4_rank2_cnsc_witness :
    ∃ (Φ : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
      (f : EuclideanSpace ℝ (Fin 4) → ℝ),
      Φ = Submodule.span ℝ {EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 4) (1 : ℝ)} ∧
      Φ ≠ ⊥ ∧ Φ ≠ ⊤ ∧
      IsPaperCnsc f Φ 2 ∧
      IsPaperCnscFin f Φ 2 ∧
      Optimization.IsLSmooth f 5 ∧
      TauCeti.IsPolyakLojasiewicz 2 0 f (gradient f) ∧
      (∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn Set.univ μ f) ∧
      (∀ y : EuclideanSpace ℝ (Fin 4), IsMinOn f Set.univ y ↔ y ∈ Φᗮ) ∧
      (∀ y : EuclideanSpace ℝ (Fin 4), 4 * f y ≤ ‖gradient f y‖ ^ 2) ∧
      (let y₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 2, -3]
       ∀ k : ℕ, f (Optimization.constStepGdIter f (1 / 5) y₀ k) ≤ (3 / 5 : ℝ) ^ k * f y₀ ∧
         Optimization.constStepGdIter f (1 / 5) y₀ k 2 = 2 ∧
         Optimization.constStepGdIter f (1 / 5) y₀ k 3 = -3) := by
  obtain ⟨Φ, f, hΦeq, hbot, htop, _, hcnsc, hsmooth, hpl_obj, hnot_sc, hmin, hpl, hgd⟩ :=
    Optimization.exists_fin4_rank2_cnsc_witness
  exact ⟨Φ, f, hΦeq, hbot, htop, (isPaperCnsc_iff_isCnsc f Φ 2).mpr hcnsc,
    (isPaperCnscFin_iff_isCnsc f Φ 2).mpr hcnsc, hsmooth, hpl_obj, hnot_sc, hmin, hpl, hgd⟩

private noncomputable def bfgsWitnessObj (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (y 0) ^ 2 + (5 / 2 : ℝ) * (y 1) ^ 2

private def bfgsWitnessSub : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  Submodule.span ℝ {EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
    EuclideanSpace.single (1 : Fin 4) (1 : ℝ)}

private lemma mem_bfgsWitnessSub_iff (v : EuclideanSpace ℝ (Fin 4)) :
    v ∈ bfgsWitnessSub ↔ v 2 = 0 ∧ v 3 = 0 := by
  refine ⟨fun hv ↦ ?_, fun ⟨h2, h3⟩ ↦ ?_⟩
  · rw [bfgsWitnessSub, Submodule.mem_span_pair] at hv
    rcases hv with ⟨a, b, rfl⟩
    simp [Fin.isValue]
  · rw [bfgsWitnessSub, Submodule.mem_span_pair]
    refine ⟨v 0, v 1, ?_⟩
    ext i
    fin_cases i <;> simp [h2, h3]

private lemma starProjection_bfgsWitnessSub (y : EuclideanSpace ℝ (Fin 4)) :
    bfgsWitnessSub.starProjection y = WithLp.toLp 2 ![y 0, y 1, 0, 0] := by
  let p : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![y 0, y 1, 0, 0]
  have hp : p ∈ bfgsWitnessSub := (mem_bfgsWitnessSub_iff p).mpr ⟨rfl, rfl⟩
  have horth : y - p ∈ bfgsWitnessSubᗮ := by
    rw [bfgsWitnessSub, Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨hu2, hu3⟩ := (mem_bfgsWitnessSub_iff u).mp hu
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
      Fin.sum_univ_four, Fin.isValue, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_self, mul_zero, hu2, hu3, zero_mul, add_zero]
  exact Submodule.eq_starProjection_of_mem_orthogonal hp horth

private lemma contDiff_bfgsWitnessObj : ContDiff ℝ 2 bfgsWitnessObj := by
  let c0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) 0
  let c1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) 1
  have heq : bfgsWitnessObj = fun y : EuclideanSpace ℝ (Fin 4) ↦
      (c0 y) ^ 2 + (5 / 2 : ℝ) * (c1 y) ^ 2 := by
    ext y; rfl
  rw [heq]
  exact (c0.contDiff.pow 2).add (contDiff_const.mul (c1.contDiff.pow 2))

private lemma gradient_bfgsWitnessObj (y : EuclideanSpace ℝ (Fin 4)) :
    gradient bfgsWitnessObj y =
      (2 * y 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
        (5 * y 1) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
  let c0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) 0
  let c1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) 1
  have hc0 : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ (c0 z) ^ 2)
      ((2 * y 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (c0.hasFDerivAt.pow 2).congr_fderiv ?_
    ext v
    simp only [smul_apply, c0, PiLp.proj_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, EuclideanSpace.inner_single_left,
      conj_trivial]
    ring
  have hc1 : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ (5 / 2 : ℝ) * (c1 z) ^ 2)
      ((5 * y 1) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((c1.hasFDerivAt.pow 2).const_mul (5 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, c1, PiLp.proj_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, EuclideanSpace.inner_single_left,
      conj_trivial]
    ring
  have hsum : HasGradientAt bfgsWitnessObj
      ((2 * y 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
        (5 * y 1) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) y := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    have h0 := hasGradientAt_iff_hasFDerivAt.mp hc0
    have h1 := hasGradientAt_iff_hasFDerivAt.mp hc1
    exact h0.add h1
  exact hsum.gradient

private lemma hessianOperator_bfgsWitnessObj (y v : EuclideanSpace ℝ (Fin 4)) :
    ⟪v, TauCeti.hessianOperator bfgsWitnessObj y v⟫_ℝ = 2 * (v 0) ^ 2 + 5 * (v 1) ^ 2 := by
  have hH : HasFDerivAt (gradient bfgsWitnessObj)
      (TauCeti.hessianOperator bfgsWitnessObj y) y :=
    contDiff_bfgsWitnessObj.contDiffAt.hasFDerivAt_gradient
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ ⟪v, gradient bfgsWitnessObj (y + t • v)⟫_ℝ)
      ⟪v, TauCeti.hessianOperator bfgsWitnessObj y v⟫_ℝ 0 := by
    have hg : HasDerivAt (fun t : ℝ ↦ gradient bfgsWitnessObj (y + t • v))
        (TauCeti.hessianOperator bfgsWitnessObj y v) 0 := by
      simpa [Function.comp_def] using hH.comp_hasDerivAt_of_eq 0 hline (by simp)
    simpa [Function.comp_def, innerSL_apply_apply] using
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 hg
  have hfun : (fun t : ℝ ↦ ⟪v, gradient bfgsWitnessObj (y + t • v)⟫_ℝ) =
      fun t : ℝ ↦ 2 * (y 0 + t * v 0) * v 0 + 5 * (y 1 + t * v 1) * v 1 := by
    ext t
    rw [gradient_bfgsWitnessObj (y + t • v)]
    simp only [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
      conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hfun] at hderiv1
  have ha : HasDerivAt (fun t : ℝ ↦ y 0 + t * v 0) (v 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (y 0)
  have hb : HasDerivAt (fun t : ℝ ↦ y 1 + t * v 1) (v 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (y 1)
  have hderiv2 := ((ha.const_mul 2).mul_const (v 0)).fun_add ((hb.const_mul 5).mul_const (v 1))
  rw [hderiv1.unique hderiv2]
  ring

private noncomputable def bfgsWitnessY : ℕ → EuclideanSpace ℝ (Fin 4)
  | 0 => WithLp.toLp 2 ![1, 0, 2, -3]
  | t + 1 => WithLp.toLp 2 ![(3 / 5 : ℝ) * (1 / 2 : ℝ) ^ t, 0, 2, -3]

private noncomputable def bfgsWitnessB : ℕ → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => 1
  | _ + 1 => Matrix.diagonal ![2, 1, 1, 1]

private noncomputable def bfgsWitnessD : ℕ → EuclideanSpace ℝ (Fin 4)
  | 0 => WithLp.toLp 2 ![-2, 0, 0, 0]
  | t + 1 => WithLp.toLp 2 ![-(3 / 5 : ℝ) * (1 / 2 : ℝ) ^ t, 0, 0, 0]

private noncomputable def bfgsWitnessAlpha : ℕ → ℝ
  | 0 => 1 / 5
  | _ + 1 => 1 / 2

private lemma bfgsWitness_step_eq (t : ℕ) :
    bfgsWitnessY (t + 1) = bfgsWitnessY t + bfgsWitnessAlpha t • bfgsWitnessD t := by
  cases t with
  | zero =>
    ext i
    fin_cases i
    · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD]; norm_num
    · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD]
    · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD]
    · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD]
  | succ t =>
    ext i
    fin_cases i
    · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD, pow_succ]; ring
    · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD]
    · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD]
    · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD]

private lemma bfgsWitness_bfgsUpdate (t : ℕ) :
    bfgsWitnessB (t + 1) =
      Optimization.bfgsUpdate (bfgsWitnessB t)
        (bfgsWitnessY (t + 1) - bfgsWitnessY t).ofLp
        (gradient bfgsWitnessObj (bfgsWitnessY (t + 1)) -
          gradient bfgsWitnessObj (bfgsWitnessY t)).ofLp := by
  cases t with
  | zero =>
    have hs : (bfgsWitnessY 1 - bfgsWitnessY 0).ofLp = ![-(2 / 5 : ℝ), 0, 0, 0] := by
      ext i; fin_cases i
      · simp [bfgsWitnessY]; norm_num
      · simp [bfgsWitnessY]
      · simp [bfgsWitnessY]
      · simp [bfgsWitnessY]
    have ho : (gradient bfgsWitnessObj (bfgsWitnessY 1) -
        gradient bfgsWitnessObj (bfgsWitnessY 0)).ofLp = ![-(4 / 5 : ℝ), 0, 0, 0] := by
      ext i
      rw [gradient_bfgsWitnessObj, gradient_bfgsWitnessObj]
      fin_cases i
      · simp [bfgsWitnessY]; norm_num
      · simp [bfgsWitnessY]
      · simp [bfgsWitnessY]
      · simp [bfgsWitnessY]
    rw [hs, ho]
    have hBs : (bfgsWitnessB 0 *ᵥ ![-(2 / 5 : ℝ), 0, 0, 0]) =
        ![-(2 / 5 : ℝ), 0, 0, 0] := by
      simp [bfgsWitnessB, Matrix.one_mulVec]
    have hss : (![-(2 / 5 : ℝ), 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ
        (bfgsWitnessB 0 *ᵥ ![-(2 / 5 : ℝ), 0, 0, 0]) = 4 / 25 := by
      rw [hBs]
      simp [dotProduct, Fin.sum_univ_four]
      norm_num
    have hos : (![-(4 / 5 : ℝ), 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ
        ![-(2 / 5 : ℝ), 0, 0, 0] = 8 / 25 := by
      simp [dotProduct, Fin.sum_univ_four]
      norm_num
    ext i j
    rw [Optimization.bfgsUpdate_apply]
    have hss' :
        (![-(2 / 5 : ℝ), 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ
          (bfgsWitnessB 0 *ᵥ ![-(2 / 5 : ℝ), 0, 0, 0]) = 4 / 25 := hss
    have hBs' := hBs
    rw [hss', hBs', hos]
    fin_cases i <;> fin_cases j <;> simp [bfgsWitnessB]
    norm_num
  | succ t =>
    set c : ℝ := (3 / 5 : ℝ) * (1 / 2 : ℝ) ^ t
    have hs : (bfgsWitnessY (t + 2) - bfgsWitnessY (t + 1)).ofLp = ![-c / 2, 0, 0, 0] := by
      ext i; fin_cases i
      · simp [bfgsWitnessY, c, pow_succ]; ring
      · simp [bfgsWitnessY]
      · simp [bfgsWitnessY]
      · simp [bfgsWitnessY]
    have ho : (gradient bfgsWitnessObj (bfgsWitnessY (t + 2)) -
        gradient bfgsWitnessObj (bfgsWitnessY (t + 1))).ofLp = ![-c, 0, 0, 0] := by
      ext i
      rw [gradient_bfgsWitnessObj, gradient_bfgsWitnessObj]
      fin_cases i
      · simp [bfgsWitnessY, c, pow_succ]; ring
      · simp [bfgsWitnessY]
      · simp [bfgsWitnessY]
      · simp [bfgsWitnessY]
    rw [hs, ho]
    have hBs : bfgsWitnessB (t + 1) *ᵥ ![-c / 2, 0, 0, 0] =
        ![-c, 0, 0, 0] := by
      ext i; fin_cases i
      · simp [bfgsWitnessB, Matrix.mulVec_diagonal]; ring
      · simp [bfgsWitnessB, Matrix.mulVec_diagonal]
      · simp [bfgsWitnessB, Matrix.mulVec_diagonal]
      · simp [bfgsWitnessB, Matrix.mulVec_diagonal]
    have hss : (![-c / 2, 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ
        (bfgsWitnessB (t + 1) *ᵥ ![-c / 2, 0, 0, 0]) = c ^ 2 / 2 := by
      rw [hBs]; simp [dotProduct, Fin.sum_univ_four]; ring
    have hos : (![-c, 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ ![-c / 2, 0, 0, 0] = c ^ 2 / 2 := by
      simp [dotProduct, Fin.sum_univ_four]; ring
    ext i j
    rw [Optimization.bfgsUpdate_apply]
    have hss' := hss
    have hBs' := hBs
    rw [hss', hBs', hos]
    fin_cases i <;> fin_cases j <;> simp [bfgsWitnessB]

private lemma bfgsWitness_quad_min (t : ℕ) :
    bfgsWitnessD t ∈ bfgsWitnessSub ∧
      IsMinOn (Optimization.quasiNewtonQuad bfgsWitnessObj (bfgsWitnessY t)
        (gradient bfgsWitnessObj (bfgsWitnessY t))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (bfgsWitnessB t)))
        (bfgsWitnessSub : Set (EuclideanSpace ℝ (Fin 4))) (bfgsWitnessD t) := by
  have hd_mem : bfgsWitnessD t ∈ bfgsWitnessSub := by
    rw [mem_bfgsWitnessSub_iff]
    cases t <;> simp [bfgsWitnessD]
  have hBd : bfgsWitnessB t *ᵥ (bfgsWitnessD t).ofLp =
      -(gradient bfgsWitnessObj (bfgsWitnessY t)).ofLp := by
    cases t with
    | zero =>
      ext i
      rw [gradient_bfgsWitnessObj]
      fin_cases i <;> simp [bfgsWitnessB, bfgsWitnessD, bfgsWitnessY, Matrix.one_mulVec]
    | succ t =>
      ext i
      rw [gradient_bfgsWitnessObj]
      fin_cases i <;> simp [bfgsWitnessB, bfgsWitnessD, bfgsWitnessY, Matrix.mulVec_diagonal]
  have hBpos : (bfgsWitnessB t).PosDef := by
    cases t with
    | zero => exact Matrix.PosDef.one
    | succ t =>
      refine Matrix.PosDef.diagonal fun i ↦ ?_
      fin_cases i <;> norm_num
  refine ⟨hd_mem, fun d _ ↦ ?_⟩
  change Optimization.quasiNewtonQuad bfgsWitnessObj (bfgsWitnessY t)
      (gradient bfgsWitnessObj (bfgsWitnessY t))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (bfgsWitnessB t)) (bfgsWitnessD t) ≤
    Optimization.quasiNewtonQuad bfgsWitnessObj (bfgsWitnessY t)
      (gradient bfgsWitnessObj (bfgsWitnessY t))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (bfgsWitnessB t)) d
  have hB_symm : ∀ u v : EuclideanSpace ℝ (Fin 4),
      ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) (bfgsWitnessB t)) u, v⟫_ℝ =
        ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℝ) (bfgsWitnessB t)) v⟫_ℝ := fun u v ↦ by
    rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
      dotProduct_comm u.ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hBpos.isHermitian.isSymm.eq, dotProduct_comm]
  have hB_nonneg : 0 ≤ ⟪d - bfgsWitnessD t,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (bfgsWitnessB t)) (d - bfgsWitnessD t)⟫_ℝ := by
    rw [Matrix.inner_toEuclideanCLM]
    by_cases h0 : (d - bfgsWitnessD t).ofLp = 0
    · simp [h0]
    · exact le_of_lt (by simpa only [star_trivial] using hBpos.dotProduct_mulVec_pos h0)
  have hBd_clm : (Matrix.toEuclideanCLM (𝕜 := ℝ) (bfgsWitnessB t)) (bfgsWitnessD t) =
      -gradient bfgsWitnessObj (bfgsWitnessY t) := by
    ext i
    have hi := congrFun hBd i
    simpa [Matrix.ofLp_toEuclideanCLM] using hi
  have hexp :
      Optimization.quasiNewtonQuad bfgsWitnessObj (bfgsWitnessY t)
          (gradient bfgsWitnessObj (bfgsWitnessY t))
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (bfgsWitnessB t)) d =
        Optimization.quasiNewtonQuad bfgsWitnessObj (bfgsWitnessY t)
            (gradient bfgsWitnessObj (bfgsWitnessY t))
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (bfgsWitnessB t)) (bfgsWitnessD t) +
          1 / 2 * ⟪d - bfgsWitnessD t,
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (bfgsWitnessB t)) (d - bfgsWitnessD t)⟫_ℝ := by
    set Bop := (Matrix.toEuclideanCLM (𝕜 := ℝ) (bfgsWitnessB t) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    set d₀ := bfgsWitnessD t
    set p := gradient bfgsWitnessObj (bfgsWitnessY t)
    simp only [Optimization.quasiNewtonQuad_apply]
    have hd_eq : d = d₀ + (d - d₀) := (add_sub_cancel d₀ d).symm
    have hsymm1 : ⟪d₀, Bop (d - d₀)⟫_ℝ = ⟪Bop d₀, d - d₀⟫_ℝ := (hB_symm d₀ (d - d₀)).symm
    have hsymm2 : ⟪d - d₀, Bop d₀⟫_ℝ = ⟪Bop d₀, d - d₀⟫_ℝ := real_inner_comm (Bop d₀) (d - d₀)
    have hlin : ⟪d, Bop d⟫_ℝ =
        ⟪d₀, Bop d₀⟫_ℝ + 2 * ⟪Bop d₀, d - d₀⟫_ℝ + ⟪d - d₀, Bop (d - d₀)⟫_ℝ := by
      conv_lhs => rw [hd_eq]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsymm1, hsymm2]
      ring
    have hp_eq : ⟪p, d⟫_ℝ = ⟪p, d₀⟫_ℝ + ⟪p, d - d₀⟫_ℝ := by
      conv_lhs => rw [hd_eq]
      rw [inner_add_right]
    have hcancel : ⟪p, d - d₀⟫_ℝ + ⟪Bop d₀, d - d₀⟫_ℝ = 0 := by
      rw [hBd_clm, ← inner_add_left, add_neg_cancel, inner_zero_left]
    rw [hlin, hp_eq]
    linarith
  rw [hexp]
  linarith

private lemma bfgsWitness_armijo (t : ℕ) :
    Optimization.SatisfiesArmijo
      (fun s : ℝ ↦ bfgsWitnessObj (bfgsWitnessY t + s • bfgsWitnessD t))
      (1 / 4) (bfgsWitnessAlpha t) := by
  have hdiff : DifferentiableAt ℝ bfgsWitnessObj (bfgsWitnessY t) :=
    (contDiff_bfgsWitnessObj.differentiable (by norm_num)) _
  rw [Optimization.satisfiesArmijo_line_iff hdiff]
  cases t with
  | zero =>
    have hg : ⟪gradient bfgsWitnessObj (bfgsWitnessY 0), bfgsWitnessD 0⟫_ℝ = -4 := by
      rw [gradient_bfgsWitnessObj]
      simp [bfgsWitnessY, bfgsWitnessD, real_inner_smul_left, EuclideanSpace.inner_single_left]
      norm_num
    refine ⟨by simp [bfgsWitnessAlpha], ?_⟩
    rw [hg]
    have hy1 : bfgsWitnessY 0 + bfgsWitnessAlpha 0 • bfgsWitnessD 0 =
        WithLp.toLp 2 ![(3 / 5 : ℝ), 0, 2, -3] := by
      ext i; fin_cases i
      · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD]; norm_num
      · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD]
      · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD]
      · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD]
    rw [hy1]
    simp only [bfgsWitnessObj, bfgsWitnessY, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, bfgsWitnessAlpha]
    norm_num
  | succ t =>
    set c : ℝ := (3 / 5 : ℝ) * (1 / 2 : ℝ) ^ t
    have hg : ⟪gradient bfgsWitnessObj (bfgsWitnessY (t + 1)), bfgsWitnessD (t + 1)⟫_ℝ =
        -2 * c ^ 2 := by
      rw [gradient_bfgsWitnessObj]
      simp [bfgsWitnessY, bfgsWitnessD, c, real_inner_smul_left,
        EuclideanSpace.inner_single_left]
      ring
    refine ⟨by simp [bfgsWitnessAlpha], ?_⟩
    rw [hg]
    have hy1 : bfgsWitnessY (t + 1) + bfgsWitnessAlpha (t + 1) • bfgsWitnessD (t + 1) =
        WithLp.toLp 2 ![c / 2, 0, 2, -3] := by
      ext i; fin_cases i
      · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD, c]; ring
      · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD, c]
      · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD, c]
      · simp [bfgsWitnessY, bfgsWitnessAlpha, bfgsWitnessD, c]
    rw [hy1]
    simp only [bfgsWitnessObj, bfgsWitnessY, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, c]
    have hcsq : 0 ≤ ((3 / 5 : ℝ) * (1 / 2 : ℝ) ^ t) ^ 2 := sq_nonneg _
    have hs : bfgsWitnessAlpha (t + 1) = 1 / 2 := rfl
    rw [hs]
    nlinarith

/-- Concrete **Closed-Loop BFGS Quasi-Newton Trajectory Witness** on `EuclideanSpace ℝ (Fin 4)`
instantiating `paper_cnsc_bfgs_closed_loop` with `bfgsWitnessSub = span{e₀, e₁}` (`Φ ≠ ⊥`,
`Φ ≠ ⊤`), `IsPaperCnscFin bfgsWitnessObj bfgsWitnessSub 2`, exact BFGS matrix updates
`B (t + 1) = bfgsUpdate (B t) s_t o_t` from `B 0 = 1`, exact quasi-Newton subproblem minimizers
`d t` (`B t *ᵥ (d t).ofLp = -(gradient bfgsWitnessObj (y t)).ofLp`), Armijo backtracking acceptance
with `ξ = 1 / 4`, strict secant curvature `0 < o_t ⬝ᵥ s_t`, orthogonal-complement preservation
`(y t 2, y t 3) = (2, -3)` and `B t *ᵥ u = u` on `Φᗮ`, and strict objective descent
`f (y (t + 1)) < f (y t)` for every `t : ℕ`. -/
theorem paper_cnsc_bfgs_trajectory_witness :
    ∃ (Φ : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
      (f : EuclideanSpace ℝ (Fin 4) → ℝ)
      (y d : ℕ → EuclideanSpace ℝ (Fin 4))
      (B : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
      (α : ℕ → ℝ),
      Φ = Submodule.span ℝ {EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 4) (1 : ℝ)} ∧
      Φ ≠ ⊥ ∧ Φ ≠ ⊤ ∧
      IsPaperCnscFin f Φ 2 ∧
      B 0 = 1 ∧
      (∀ t : ℕ, B (t + 1) = Optimization.bfgsUpdate (B t) (y (t + 1) - y t).ofLp
        (gradient f (y (t + 1)) - gradient f (y t)).ofLp) ∧
      (∀ t : ℕ, d t ∈ Φ ∧
        IsMinOn (Optimization.quasiNewtonQuad f (y t) (gradient f (y t))
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (B t)))
          (Φ : Set (EuclideanSpace ℝ (Fin 4))) (d t)) ∧
      (∀ t : ℕ, y (t + 1) = y t + α t • d t) ∧
      (∀ t : ℕ, Optimization.SatisfiesArmijo (fun s : ℝ ↦ f (y t + s • d t)) (1 / 4) (α t)) ∧
      ∀ t : ℕ, (B t).PosDef ∧
        B t *ᵥ (d t).ofLp = -(gradient f (y t)).ofLp ∧
        0 < (gradient f (y (t + 1)) - gradient f (y t)).ofLp ⬝ᵥ (y (t + 1) - y t).ofLp ∧
        B (t + 1) *ᵥ (y (t + 1) - y t).ofLp =
          (gradient f (y (t + 1)) - gradient f (y t)).ofLp ∧
        (∀ u ∈ Φᗮ, B t *ᵥ u.ofLp = u.ofLp) ∧
        f (y (t + 1)) < f (y t) ∧
        y t 2 = 2 ∧ y t 3 = -3 := by
  have hbot : bfgsWitnessSub ≠ ⊥ := by
    intro h
    have hmem : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ bfgsWitnessSub :=
      (mem_bfgsWitnessSub_iff _).mpr ⟨by simp, by simp⟩
    rw [h, Submodule.mem_bot] at hmem
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0) hmem
    simp at h0
  have htop : bfgsWitnessSub ≠ ⊤ := by
    intro h
    have hmem : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) ∈ bfgsWitnessSub :=
      h ▸ Submodule.mem_top
    obtain ⟨h2, _⟩ := (mem_bfgsWitnessSub_iff _).mp hmem
    simp at h2
  have hsf : Optimization.IsSubspaceFactored bfgsWitnessObj bfgsWitnessSub := by
    intro y
    dsimp only [bfgsWitnessObj]
    rw [starProjection_bfgsWitnessSub]
    simp
  have hcnsc_op : Optimization.IsCnsc bfgsWitnessObj bfgsWitnessSub 2 := by
    refine ⟨by norm_num, contDiff_bfgsWitnessObj, hsf, fun y v hv ↦ ?_⟩
    obtain ⟨hv2, hv3⟩ := (mem_bfgsWitnessSub_iff v).mp hv
    rw [hessianOperator_bfgsWitnessObj y v]
    have hnorm : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, hv2, hv3]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hcnsc_fin : IsPaperCnscFin bfgsWitnessObj bfgsWitnessSub 2 :=
    (isPaperCnscFin_iff_isCnsc bfgsWitnessObj bfgsWitnessSub 2).mpr hcnsc_op
  have hnonstat : ∀ t : ℕ, gradient bfgsWitnessObj (bfgsWitnessY t) ≠ 0 := fun t ht ↦ by
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0) ht
    rw [gradient_bfgsWitnessObj] at h0
    cases t with
    | zero => simp [bfgsWitnessY] at h0
    | succ t =>
      simp only [bfgsWitnessY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply] at h0
      have hs0 : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)).ofLp 0 = 1 := by simp
      have hs1 : (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)).ofLp 0 = 0 := by simp
      change 2 * (![(3 / 5 : ℝ) * (1 / 2 : ℝ) ^ t, 0, 2, -3] 0) *
          (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)).ofLp 0 +
          5 * (![(3 / 5 : ℝ) * (1 / 2 : ℝ) ^ t, 0, 2, -3] 1) *
          (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)).ofLp 0 = 0 at h0
      rw [hs0, hs1] at h0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero] at h0
      have hc : (0 : ℝ) < (3 / 5 : ℝ) * (1 / 2 : ℝ) ^ t := by positivity
      linarith
  have hB0 : bfgsWitnessB 0 = (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    simp [bfgsWitnessB]
  refine ⟨bfgsWitnessSub, bfgsWitnessObj, bfgsWitnessY, bfgsWitnessD, bfgsWitnessB,
    bfgsWitnessAlpha, rfl, hbot, htop, hcnsc_fin, rfl, bfgsWitness_bfgsUpdate,
    bfgsWitness_quad_min, bfgsWitness_step_eq, bfgsWitness_armijo, fun t ↦ ?_⟩
  have hloop := paper_cnsc_bfgs_closed_loop hcnsc_fin (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) bfgsWitnessY bfgsWitnessB bfgsWitnessAlpha bfgsWitnessD
    (by norm_num : (0 : ℝ) < 1 / 4) hB0 bfgsWitness_bfgsUpdate bfgsWitness_quad_min
    bfgsWitness_step_eq bfgsWitness_armijo hnonstat t
  have hy2 : bfgsWitnessY t 2 = 2 := by cases t <;> rfl
  have hy3 : bfgsWitnessY t 3 = -3 := by cases t <;> rfl
  refine ⟨hloop.1, hloop.2.1, hloop.2.2.1, hloop.2.2.2.1, fun u hu ↦ ?_, hloop.2.2.2.2.2.2.1,
    hy2, hy3⟩
  simpa using hloop.2.2.2.2.2.1 u hu

end BFGSWitnesses

end Papers.arxiv_2309_06724
