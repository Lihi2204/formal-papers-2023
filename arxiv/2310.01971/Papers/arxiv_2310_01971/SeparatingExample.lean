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

public import Papers.arxiv_2310_01971.LojasiewiczAndInequality
public import Papers.arxiv_2310_01971.Problem
public import Papers.arxiv_2310_01971.SequentialOptimality

import PaperLib.Optimization.Conic.LorentzJordan
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Separating 2D Example: AKKT/KKT and Generalized Łojasiewicz Without AKKT2/CAKKT2

Formalization of Section 4.3 (`main.tex:1158-1188`) of Fukuda and Okabe (`arXiv:2310.01971`),
exhibiting the two-dimensional nonlinear SOCP (`n = 2`, `p = 0`, `r = 1`, `d₀ = 1`) with
`f(x) = -x₀ - x₁` and `g₀(x) = (1, x₀² x₁²)ᵀ` at `x^* = (1, 1)ᵀ`:

1. `x^*` is feasible, KKT with `ω^* = (1 / 2, -1 / 2)ᵀ`, and AKKT, while failing AKKT2 and
   CAKKT2 (`akktNotAkkt2Example_not_isAKKT2`, `akktNotAkkt2Example_not_isCAKKT2`).
2. The feasibility measure `Q` satisfies the generalized Łojasiewicz inequality at `x^*`
   (`akktNotAkkt2Example_hasGeneralizedLojasiewiczAt`), providing the separating instance used
   against Theorem 5.2 in `SQPRefutation.lean`.

## Main declarations

In `Papers.«arxiv-2310.01971»`:
- `akktNotAkkt2Example`, `akktNotAkkt2Point`, `akktNotAkkt2Mult` (and field/unfolding API).
- `akktNotAkkt2Example_isC2`, `akktNotAkkt2Example_isFeasible`,
  `akktNotAkkt2Example_isKKTPoint`, `akktNotAkkt2Example_isAKKT`,
  `akktNotAkkt2Example_not_isAKKT2`, `akktNotAkkt2Example_not_isCAKKT2`,
  `akktNotAkkt2Example_hasGeneralizedLojasiewiczAt`.

## Source correspondence

Anchored to `main.tex`, Section 4.3 (lines 1158–1188).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_01971

open Filter Set Matrix Optimization ProperCone
open scoped Topology InnerProductSpace

section SeparatingExample

/-- Two-dimensional SOCP (`n = 2`, `p = 0`, `r = 1`, `d₀ = 1`) from Section 4.3
(`main.tex:1160-1188`) with `f(x) = -x₀ - x₁` and `g₀(x) = (1, x₀² x₁²)ᵀ`, separating AKKT/KKT
from AKKT2. -/
noncomputable def akktNotAkkt2Example : SocpProblem 2 0 1 (fun _ ↦ 1) where
  obj x := -(x 0) - x 1
  eqCon _ := 0
  socCon _ x := WithLp.toLp 2 ![1, (x 0) ^ 2 * (x 1) ^ 2]

/-- Objective formula for `akktNotAkkt2Example`. -/
@[simp, grind =] theorem akktNotAkkt2Example_obj (x : EuclideanSpace ℝ (Fin 2)) :
    akktNotAkkt2Example.obj x = -(x 0) - x 1 := by
  dsimp [akktNotAkkt2Example]

/-- Equality constraint formula for `akktNotAkkt2Example`. -/
@[simp, grind =] theorem akktNotAkkt2Example_eqCon (x : EuclideanSpace ℝ (Fin 2)) :
    akktNotAkkt2Example.eqCon x = 0 := by
  dsimp [akktNotAkkt2Example]

/-- Conic constraint formula for `akktNotAkkt2Example`. -/
@[simp, grind =] theorem akktNotAkkt2Example_socCon (i : Fin 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    akktNotAkkt2Example.socCon i x = WithLp.toLp 2 ![1, (x 0) ^ 2 * (x 1) ^ 2] := by
  dsimp [akktNotAkkt2Example]

/-- Candidate point `x^* = (1, 1)ᵀ` for `akktNotAkkt2Example`. -/
noncomputable def akktNotAkkt2Point : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- Definitional unfolding of `akktNotAkkt2Point`. -/
theorem akktNotAkkt2Point_def : akktNotAkkt2Point = WithLp.toLp 2 ![1, 1] := by
  dsimp [akktNotAkkt2Point]

/-- Coordinate value of `akktNotAkkt2Point`. -/
@[simp, grind =] theorem akktNotAkkt2Point_ofLp (i : Fin 2) :
    akktNotAkkt2Point.ofLp i = 1 := by fin_cases i <;> rfl

/-- KKT multiplier `ω^* = (1 / 2, -1 / 2)ᵀ` at `akktNotAkkt2Point`. -/
noncomputable def akktNotAkkt2Mult : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1 / 2, -(1 / 2)]

/-- Definitional unfolding of `akktNotAkkt2Mult`. -/
theorem akktNotAkkt2Mult_def :
    akktNotAkkt2Mult = fun _ ↦ WithLp.toLp 2 ![1 / 2, -(1 / 2)] := by
  funext _; dsimp [akktNotAkkt2Mult]

/-- Application formula for `akktNotAkkt2Mult`. -/
@[simp, grind =] theorem akktNotAkkt2Mult_apply (i : Fin 1) :
    akktNotAkkt2Mult i = WithLp.toLp 2 ![1 / 2, -(1 / 2)] := by
  dsimp [akktNotAkkt2Mult]

private lemma norm_toLp_fin1 (a : ℝ) : ‖WithLp.toLp 2 (![a] : Fin 1 → ℝ)‖ = |a| :=
  (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    (by rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs])

private lemma socTail_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 (socTail v.ofLp) = WithLp.toLp 2 (![v 1] : Fin 1 → ℝ) := by
  ext j; fin_cases j; simp [socTail_apply]

private lemma hasFDerivAt_example_socCon (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (akktNotAkkt2Example.socCon 0)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j : Fin 2 ↦
          Fin.cases (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (fun _ ↦
            (2 * x 0 * (x 1) ^ 2) • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0) +
              (2 * (x 0) ^ 2 * x 1) • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1)) j)) x := by
  let toE := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  refine toE.hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun j ↦ Fin.cases
    (by simpa using hasFDerivAt_const (1 : ℝ) x) (fun k ↦ ?_) j)
  fin_cases k
  refine ((p0.hasFDerivAt.pow 2).mul (p1.hasFDerivAt.pow 2)).congr_fderiv ?_
  ext v; simp only [Nat.reduceSub, pow_one, add_apply, smul_apply, p0, p1, PiLp.proj_apply,
    Fin.cases_succ, smul_eq_mul]; ring

private lemma fderiv_example_socCon_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (akktNotAkkt2Example.socCon 0) x v =
      WithLp.toLp 2
        (![0, 2 * x 0 * (x 1) ^ 2 * v 0 + 2 * (x 0) ^ 2 * x 1 * v 1] : Fin 2 → ℝ) := by
  rw [(hasFDerivAt_example_socCon x).fderiv]; ext j; fin_cases j
  · simp [Fin.cases_zero]
  · change ((2 * x 0 * (x 1) ^ 2) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
      (2 * (x 0) ^ 2 * x 1) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) v = _; simp

private lemma hasGradientAt_example_lagrangian (x : EuclideanSpace ℝ (Fin 2))
    (ω : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z ↦ akktNotAkkt2Example.lagrangian z 0 ω)
      (WithLp.toLp 2 (![-1 - 2 * ω 0 1 * x 0 * (x 1) ^ 2,
        -1 - 2 * ω 0 1 * (x 0) ^ 2 * x 1] : Fin 2 → ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  rw [show (fun z ↦ akktNotAkkt2Example.lagrangian z 0 ω) = fun z ↦
      -(z 0) - z 1 - (ω 0 0 * 1 + ω 0 1 * ((z 0) ^ 2 * (z 1) ^ 2)) from funext fun z ↦ by
    simp [akktNotAkkt2Example, SocpProblem.lagrangian_apply, PiLp.inner_apply, Fin.sum_univ_two,
      mul_comm]]
  refine ((p0.hasFDerivAt.neg.sub p1.hasFDerivAt).sub ((hasFDerivAt_const (ω 0 0 * 1) x).add
    (((p0.hasFDerivAt.pow 2).mul (p1.hasFDerivAt.pow 2)).const_mul (ω 0 1)))).congr_fderiv ?_
  ext v; simp only [Nat.reduceSub, pow_one, sub_apply, neg_apply, add_apply, zero_apply,
    smul_apply, p0, p1, PiLp.proj_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
    smul_eq_mul]; ring

/-- `akktNotAkkt2Example` is $C^2$ regular. -/
theorem akktNotAkkt2Example_isC2 : akktNotAkkt2Example.IsC2 := by
  rw [SocpProblem.isC2_iff]
  let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp0 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := p0.contDiff (n := 2)
  have hp1 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) := p1.contDiff (n := 2)
  refine ⟨hp0.neg.sub hp1, contDiff_const, fun i ↦ ?_⟩; fin_cases i
  let toE := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  rw [show (⟨0, by omega⟩ : Fin 1) = 0 from rfl]
  refine toE.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
  fin_cases j; exacts [contDiff_const, (hp0.pow 2).mul (hp1.pow 2)]

/-- `akktNotAkkt2Point` is feasible for `akktNotAkkt2Example`. -/
theorem akktNotAkkt2Example_isFeasible : akktNotAkkt2Example.IsFeasible akktNotAkkt2Point := by
  rw [SocpProblem.isFeasible_iff]; refine ⟨rfl, fun i ↦ ?_⟩; fin_cases i
  rw [mem_euclideanLorentz_iff, socTail_fin2, norm_toLp_fin1]
  simp [akktNotAkkt2Example, akktNotAkkt2Point]

/-- `(akktNotAkkt2Point, 0, akktNotAkkt2Mult)` is a KKT triple of `akktNotAkkt2Example`. -/
theorem akktNotAkkt2Example_isKKTPoint :
    akktNotAkkt2Example.IsKKTPoint akktNotAkkt2Point 0 akktNotAkkt2Mult := by
  rw [SocpProblem.isKKTPoint_iff]
  refine ⟨akktNotAkkt2Example_isFeasible, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · fin_cases i
    rw [mem_euclideanLorentz_iff, socTail_fin2, norm_toLp_fin1]; simp [akktNotAkkt2Mult]
  · rw [SocpProblem.lagrangianGrad_def,
      (hasGradientAt_example_lagrangian akktNotAkkt2Point akktNotAkkt2Mult).gradient]
    ext j; fin_cases j <;> simp [akktNotAkkt2Point, akktNotAkkt2Mult]
  · fin_cases i; simp [akktNotAkkt2Example, akktNotAkkt2Point, akktNotAkkt2Mult,
      PiLp.inner_apply, Fin.sum_univ_two]

/-- `akktNotAkkt2Point` satisfies the first-order AKKT condition for `akktNotAkkt2Example`. -/
theorem akktNotAkkt2Example_isAKKT : akktNotAkkt2Example.IsAKKT akktNotAkkt2Point := by
  rw [SocpProblem.isAKKT_iff]
  refine ⟨akktNotAkkt2Example_isFeasible, fun _ ↦ akktNotAkkt2Point, fun _ ↦ 0,
    fun _ ↦ akktNotAkkt2Mult, tendsto_const_nhds,
    fun _ i ↦ akktNotAkkt2Example_isKKTPoint.2.1 i,
    by simp [akktNotAkkt2Example_isKKTPoint.2.2.1], ?_⟩
  rw [SocpProblem.isAKKTComplementarityAt_iff]
  refine ⟨fun i hiI ↦ ?_, fun i hiB ε hε ↦ ?_⟩
  · fin_cases i; rw [SocpProblem.mem_intActiveSet_iff, mem_interior_euclideanLorentz_iff,
      socTail_fin2, norm_toLp_fin1] at hiI; simp [akktNotAkkt2Example, akktNotAkkt2Point] at hiI
  · fin_cases i; refine Eventually.of_forall fun _ ↦ Or.inr ⟨?_, ?_⟩
    · rw [mem_boundaryPos_euclideanLorentz_iff, socTail_fin2, norm_toLp_fin1]
      refine ⟨by simp [akktNotAkkt2Mult], fun h0 ↦ ?_⟩
      change akktNotAkkt2Mult 0 = 0 at h0
      have h00 : akktNotAkkt2Mult 0 0 = 0 := by rw [h0]; rfl
      simp [akktNotAkkt2Mult] at h00
    · have h1 : ‖WithLp.toLp 2 (socTail (akktNotAkkt2Mult 0).ofLp)‖⁻¹ •
          WithLp.toLp 2 (socTail (akktNotAkkt2Mult 0).ofLp) =
          -(‖WithLp.toLp 2 (socTail (akktNotAkkt2Example.socCon 0 akktNotAkkt2Point).ofLp)‖⁻¹ •
            WithLp.toLp 2 (socTail (akktNotAkkt2Example.socCon 0 akktNotAkkt2Point).ofLp)) := by
        rw [socTail_fin2, socTail_fin2, norm_toLp_fin1, norm_toLp_fin1]
        ext j; fin_cases j; simp [akktNotAkkt2Mult, akktNotAkkt2Example, akktNotAkkt2Point]
      change dist (‖WithLp.toLp 2 (socTail (akktNotAkkt2Mult 0).ofLp)‖⁻¹ •
          WithLp.toLp 2 (socTail (akktNotAkkt2Mult 0).ofLp))
        (-(‖WithLp.toLp 2 (socTail (akktNotAkkt2Example.socCon 0 akktNotAkkt2Point).ofLp)‖⁻¹ •
          WithLp.toLp 2 (socTail (akktNotAkkt2Example.socCon 0 akktNotAkkt2Point).ofLp))) < ε
      rw [h1, dist_self]; exact hε

/-- `akktNotAkkt2Point` fails the second-order AKKT2 condition for `akktNotAkkt2Example`,
establishing that AKKT2 is strictly stronger than AKKT even at KKT points (`main.tex:1176-1188`). -/
theorem akktNotAkkt2Example_not_isAKKT2 : ¬ akktNotAkkt2Example.IsAKKT2 akktNotAkkt2Point := by
  classical
  rintro ⟨_, xSeq, μSeq, ωSeq, ⟨hx_lim, _, hgrad_lim, _⟩,
    ηSeq, θSeq, γSeq, δSeq, _, hδ_lim, hpsd⟩
  have hμ0 : ∀ k, μSeq k = 0 := fun k ↦ Subsingleton.elim _ _
  have hx0 : Tendsto (fun k ↦ (xSeq k).ofLp 0) atTop (𝓝 1) := by
    have h := ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto
      akktNotAkkt2Point).comp hx_lim
    rwa [show akktNotAkkt2Point.ofLp 0 = 1 by simp] at h
  have hx1 : Tendsto (fun k ↦ (xSeq k).ofLp 1) atTop (𝓝 1) := by
    have h := ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).tendsto
      akktNotAkkt2Point).comp hx_lim
    rwa [show akktNotAkkt2Point.ofLp 1 = 1 by simp] at h
  have hω_lim : Tendsto (fun k ↦ ωSeq k 0 1) atTop (𝓝 (-(1 / 2 : ℝ))) := by
    have hg0 : Tendsto (fun k ↦
        (akktNotAkkt2Example.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k)).ofLp 0) atTop (𝓝 0) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto 0).comp hgrad_lim
    have hg0_eq : (fun k ↦
        (akktNotAkkt2Example.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k)).ofLp 0) =
        fun k ↦ -1 - 2 * (ωSeq k 0).ofLp 1 * (xSeq k).ofLp 0 * (xSeq k).ofLp 1 ^ 2 :=
      funext fun k ↦ by
        rw [hμ0 k, SocpProblem.lagrangianGrad_def,
          (hasGradientAt_example_lagrangian (xSeq k) (ωSeq k)).gradient]
        simp
    rw [hg0_eq] at hg0
    have hden_lim : Tendsto (fun k ↦ 2 * (xSeq k).ofLp 0 * (xSeq k).ofLp 1 ^ 2) atTop (𝓝 2) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hx0).mul (hx1.pow 2)
    have hdiv := ((tendsto_const_nhds (x := (-1 : ℝ))).sub hg0).div hden_lim (by norm_num)
    rw [sub_zero, show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num] at hdiv
    refine hdiv.congr'
      ((hden_lim.eventually (isOpen_ne.mem_nhds (by norm_num : (2 : ℝ) ≠ 0))).mono
        fun k hk ↦ ?_)
    dsimp only [Pi.div_apply, Pi.sub_apply]
    calc (-1 - (-1 - 2 * (ωSeq k 0).ofLp 1 * (xSeq k).ofLp 0 * (xSeq k).ofLp 1 ^ 2)) /
          (2 * (xSeq k).ofLp 0 * (xSeq k).ofLp 1 ^ 2)
        = ((ωSeq k 0).ofLp 1 * (2 * (xSeq k).ofLp 0 * (xSeq k).ofLp 1 ^ 2)) /
          (2 * (xSeq k).ofLp 0 * (xSeq k).ofLp 1 ^ 2) := by ring
      _ = (ωSeq k 0).ofLp 1 := mul_div_cancel_right₀ _ hk
  have hhess_quad : ∀ (x : EuclideanSpace ℝ (Fin 2)) (ω : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      let dVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, -(x 1)]
      dVec.ofLp ⬝ᵥ (akktNotAkkt2Example.lagrangianHessian x 0 ω *ᵥ dVec.ofLp) =
        4 * ω 0 1 * (x 0 * x 1) ^ 2 := fun x ω ↦ by
    dsimp only; set dVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, -(x 1)]
    have hobj0 : Optimization.hessianMatrix akktNotAkkt2Example.obj x = 0 := by
      have hfd : fderiv ℝ akktNotAkkt2Example.obj = fun _ ↦
          -(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) -
            PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 := funext fun _ ↦
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.neg).sub
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).fderiv
      ext a b; rw [Optimization.hessianMatrix_apply, hfd, fderiv_const_apply]; simp
    have hsoc0 : Optimization.hessianMatrix (fun z ↦ akktNotAkkt2Example.socCon 0 z 0) x = 0 := by
      ext a b; rw [Optimization.hessianMatrix_apply, show (fun z ↦ akktNotAkkt2Example.socCon 0 z 0)
        = fun _ ↦ (1 : ℝ) from rfl]; simp
    have hsoc1 : Optimization.hessianMatrix (fun z ↦ akktNotAkkt2Example.socCon 0 z 1) x =
        Matrix.of ![![2 * (x 1) ^ 2, 4 * x 0 * x 1], ![4 * x 0 * x 1, 2 * (x 0) ^ 2]] := by
      let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
      let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
      have hfd1 : fderiv ℝ (fun z ↦ akktNotAkkt2Example.socCon 0 z 1) =
          fun z ↦ (2 * z 0 * (z 1) ^ 2) • p0 + (2 * (z 0) ^ 2 * z 1) • p1 := funext fun z ↦
        (((p0.hasFDerivAt.pow 2).mul (p1.hasFDerivAt.pow 2)).congr_fderiv (by
          ext v; simp only [Nat.reduceSub, pow_one, add_apply, smul_apply, p0, p1,
            PiLp.proj_apply, smul_eq_mul]; ring)).fderiv
      have ha : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 0 * (z 1) ^ 2)
          ((2 * (x 1) ^ 2) • p0 + (4 * x 0 * x 1) • p1) x :=
        ((p0.hasFDerivAt.const_mul 2).mul (p1.hasFDerivAt.pow 2)).congr_fderiv (by
          ext v; simp only [Nat.reduceSub, pow_one, add_apply, smul_apply, p0, p1,
            PiLp.proj_apply, smul_eq_mul]; ring)
      have hb : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * (z 0) ^ 2 * z 1)
          ((4 * x 0 * x 1) • p0 + (2 * (x 0) ^ 2) • p1) x :=
        (((p0.hasFDerivAt.pow 2).const_mul 2).mul p1.hasFDerivAt).congr_fderiv (by
          ext v; simp only [Nat.reduceSub, pow_one, add_apply, smul_apply, p0, p1,
            PiLp.proj_apply, smul_eq_mul]; ring)
      ext a b; rw [Optimization.hessianMatrix_apply, hfd1,
        ((ha.smul_const p0).fun_add (hb.smul_const p1)).fderiv]
      fin_cases a <;> fin_cases b <;>
        simp [p0, p1, Matrix.of_apply, PiLp.proj_apply, EuclideanSpace.single]
    rw [akktNotAkkt2Example.lagrangianHessian_eq akktNotAkkt2Example_isC2, hobj0,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_sub, Fin.sum_univ_one,
      Fin.sum_univ_two, hsoc0, hsoc1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.neg_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]; ring
  let dSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![xSeq k 0, -(xSeq k 1)]
  have hquad_ev : ∀ᶠ k in atTop, 0 ≤ 4 * ωSeq k 0 1 * (xSeq k 0 * xSeq k 1) ^ 2 +
      δSeq k * ((xSeq k 0) ^ 2 + (xSeq k 1) ^ 2) := by
    filter_upwards [hpsd] with k hk
    have hqd := hk (dSeq k)
    rw [akktNotAkkt2Example.dotProduct_akkt2Matrix_mulVec, hμ0 k] at hqd
    have hfd_zero : fderiv ℝ (akktNotAkkt2Example.socCon 0) (xSeq k) (dSeq k) = 0 := by
      rw [fderiv_example_socCon_apply]; ext j; fin_cases j <;> simp [dSeq]; ring
    have hsig0 : (dSeq k).ofLp ⬝ᵥ
        (akktNotAkkt2Example.sigmaTermAt akktNotAkkt2Point (xSeq k) (ωSeq k) *ᵥ
          (dSeq k).ofLp) = 0 := by
      rw [akktNotAkkt2Example.sigmaTermAt_eq, Matrix.neg_mulVec, dotProduct_neg, Fin.sum_univ_one]
      split_ifs
      · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, jacobianMatrix_mulVec (akktNotAkkt2Example.socCon 0),
          hfd_zero]; simp
      · simp
    have hsumB : ∑ i : Fin 1,
        (if i ∈ akktNotAkkt2Example.bdPosActiveSet akktNotAkkt2Point then γSeq k i else 0) *
          (socBoundaryTilde (akktNotAkkt2Example.socCon i (xSeq k)).ofLp ⬝ᵥ
            (Matrix.lorentzSignature 1 *ᵥ
              (fderiv ℝ (akktNotAkkt2Example.socCon i) (xSeq k) (dSeq k)).ofLp)) ^ 2 = 0 := by
      rw [Fin.sum_univ_one]; split_ifs <;> simp [hfd_zero]
    have hsum0 : ∑ i : Fin 1,
        (if i ∈ akktNotAkkt2Example.zeroActiveSet akktNotAkkt2Point then θSeq k i else 0) *
          ‖fderiv ℝ (akktNotAkkt2Example.socCon i) (xSeq k) (dSeq k)‖ ^ 2 = 0 := by
      rw [Fin.sum_univ_one]; split_ifs <;> simp [hfd_zero]
    have hd_norm : ‖dSeq k‖ ^ 2 = (xSeq k 0) ^ 2 + (xSeq k 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [dSeq, Real.norm_eq_abs, sq_abs]
    rw [hhess_quad (xSeq k) (ωSeq k), hsig0, hsumB, hsum0, hd_norm] at hqd
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hqd; linarith
  have hlim_neg2 : Tendsto (fun k ↦ 4 * ωSeq k 0 1 * ((xSeq k).ofLp 0 * (xSeq k).ofLp 1) ^ 2 +
      δSeq k * ((xSeq k).ofLp 0 ^ 2 + (xSeq k).ofLp 1 ^ 2)) atTop (𝓝 (-2 : ℝ)) := by
    have h1 := ((tendsto_const_nhds (x := (4 : ℝ))).mul hω_lim).mul ((hx0.mul hx1).pow 2)
    have h2 := hδ_lim.mul ((hx0.pow 2).add (hx1.pow 2))
    convert h1.add h2 using 2; norm_num
  linarith [ge_of_tendsto hlim_neg2 hquad_ev]

/-- `akktNotAkkt2Point` also fails the second-order CAKKT2 condition for `akktNotAkkt2Example`. -/
theorem akktNotAkkt2Example_not_isCAKKT2 : ¬ akktNotAkkt2Example.IsCAKKT2 akktNotAkkt2Point :=
  fun h ↦ akktNotAkkt2Example_not_isAKKT2 (h.isAKKT2 akktNotAkkt2Example_isC2)

/-- The feasibility measure `Q` of `akktNotAkkt2Example` satisfies the generalized Łojasiewicz
inequality at `akktNotAkkt2Point`. -/
theorem akktNotAkkt2Example_hasGeneralizedLojasiewiczAt :
    HasGeneralizedLojasiewiczAt akktNotAkkt2Example.feasibilityMeasure akktNotAkkt2Point := by
  let ϑ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 * |(x 0) ^ 2 * (x 1) ^ 2 - 1|
  have hQ0 : akktNotAkkt2Example.feasibilityMeasure akktNotAkkt2Point = 0 :=
    (akktNotAkkt2Example.feasibilityMeasure_eq_zero_iff_isFeasible akktNotAkkt2Point).mpr
      akktNotAkkt2Example_isFeasible
  have hϑ_cont : Continuous ϑ := continuous_const.mul
    (((((PiLp.continuous_apply 2 _ 0).pow 2).mul
      ((PiLp.continuous_apply 2 _ 1).pow 2)).sub continuous_const).abs)
  have hϑ_lim : Tendsto ϑ (𝓝 akktNotAkkt2Point) (𝓝 0) := by
    have hval : ϑ akktNotAkkt2Point = 0 := by simp [ϑ]
    simpa [hval] using hϑ_cont.tendsto akktNotAkkt2Point
  refine ⟨1 / 2, ϑ, by norm_num, hϑ_lim, fun x hx ↦ ?_⟩
  rw [hQ0, sub_zero, abs_of_nonneg (akktNotAkkt2Example.feasibilityMeasure_nonneg x)]
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hx0_abs : |x 0 - 1| < 1 / 2 := by
    have h := PiLp.norm_apply_le (x - akktNotAkkt2Point) 0
    rw [Real.norm_eq_abs, PiLp.sub_apply, akktNotAkkt2Point_ofLp] at h
    exact h.trans_lt hx
  have hx1_abs : |x 1 - 1| < 1 / 2 := by
    have h := PiLp.norm_apply_le (x - akktNotAkkt2Point) 1
    rw [Real.norm_eq_abs, PiLp.sub_apply, akktNotAkkt2Point_ofLp] at h
    exact h.trans_lt hx
  have hx0_gt : 1 / 2 < x 0 := by linarith [(abs_lt.mp hx0_abs).1]
  have hx1_gt : 1 / 2 < x 1 := by linarith [(abs_lt.mp hx1_abs).1]
  set t : ℝ := (x 0) ^ 2 * (x 1) ^ 2
  have ht_nn : 0 ≤ t := by positivity
  by_cases ht : t ≤ 1
  · have hpol : -(akktNotAkkt2Example.socCon 0 x) ∈ (euclideanLorentz 1).polar := by
      rw [mem_polar_euclideanLorentz_iff, socTail_fin2, norm_toLp_fin1]
      simp [t, abs_of_nonneg ht_nn, ht]
    have hproj0 : (euclideanLorentz 1).proj (-(akktNotAkkt2Example.socCon 0 x)) = 0 :=
      (euclideanLorentz 1).proj_eq_zero_iff.mpr hpol
    have hQx0 : akktNotAkkt2Example.feasibilityMeasure x = 0 := by
      rw [SocpProblem.feasibilityMeasure_def, akktNotAkkt2Example_eqCon, Fin.sum_univ_one, hproj0]
      simp
    rw [hQx0]; positivity
  · push Not at ht
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(t - 1) / 2, -(t - 1) / 2]
    have hp_eq : (euclideanLorentz 1).proj (-(akktNotAkkt2Example.socCon 0 x)) = p := by
      symm; rw [ProperCone.eq_proj_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_euclideanLorentz_iff, socTail_fin2, norm_toLp_fin1]
        simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero, neg_div, abs_neg]
        rw [abs_of_nonneg (by linarith)]
      · rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [p, akktNotAkkt2Example_socCon, PiLp.sub_apply, PiLp.neg_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        dsimp only [t]; ring
      · rw [mem_polar_euclideanLorentz_iff, socTail_fin2, norm_toLp_fin1]
        simp only [p, akktNotAkkt2Example_socCon, PiLp.sub_apply, PiLp.neg_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        have hsub : -t - -(t - 1) / 2 = -((t + 1) / 2) := by ring
        have hhead : -(-1 - (t - 1) / 2) = (t + 1) / 2 := by ring
        rw [hsub, hhead, abs_neg, abs_of_nonneg (by linarith)]
    have hpn : ‖p‖ ^ 2 = (t - 1) ^ 2 / 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      ring
    have hQx : akktNotAkkt2Example.feasibilityMeasure x = (t - 1) ^ 2 / 4 := by
      rw [SocpProblem.feasibilityMeasure_def, akktNotAkkt2Example_eqCon, Fin.sum_univ_one, hp_eq,
        hpn, norm_zero]
      ring
    have hgrad_coord :
        (gradient akktNotAkkt2Example.feasibilityMeasure x).ofLp 0 = (t - 1) * x 0 * (x 1) ^ 2 := by
      have hgrad := (akktNotAkkt2Example.hasGradientAt_feasibilityMeasure
        akktNotAkkt2Example_isC2 x).gradient
      have h0 : (gradient akktNotAkkt2Example.feasibilityMeasure x).ofLp 0 =
          ⟪gradient akktNotAkkt2Example.feasibilityMeasure x,
            EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ := by
        rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
      rw [h0, hgrad]
      have heq0 : (fderiv ℝ akktNotAkkt2Example.eqCon x).adjoint (akktNotAkkt2Example.eqCon x) =
          0 := by simp
      rw [heq0, zero_sub, Fin.sum_univ_one, inner_neg_left,
        ContinuousLinearMap.adjoint_inner_left, hp_eq, fderiv_example_socCon_apply,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.single_apply, Fin.isValue,
        RCLike.inner_apply, conj_trivial]
      norm_num; dsimp only [t]; ring
    have hgn : (t - 1) / 8 ≤ ‖gradient akktNotAkkt2Example.feasibilityMeasure x‖ := by
      have h1 := PiLp.norm_apply_le (gradient akktNotAkkt2Example.feasibilityMeasure x) 0
      rw [Real.norm_eq_abs, hgrad_coord, abs_of_nonneg (by positivity)] at h1
      have h8 : (1 / 8 : ℝ) ≤ x 0 * (x 1) ^ 2 := by nlinarith [sq_nonneg (x 1)]
      calc (t - 1) / 8 = (t - 1) * (1 / 8) := by ring
        _ ≤ (t - 1) * (x 0 * (x 1) ^ 2) := mul_le_mul_of_nonneg_left h8 (by linarith)
        _ = (t - 1) * x 0 * (x 1) ^ 2 := by ring
        _ ≤ ‖gradient akktNotAkkt2Example.feasibilityMeasure x‖ := h1
    have hϑx : ϑ x = 2 * (t - 1) := by simp [ϑ, t, abs_of_pos (sub_pos.mpr ht)]
    rw [hQx, hϑx]
    calc (t - 1) ^ 2 / 4 = (2 * (t - 1)) * ((t - 1) / 8) := by ring
      _ ≤ (2 * (t - 1)) * ‖gradient akktNotAkkt2Example.feasibilityMeasure x‖ :=
          mul_le_mul_of_nonneg_left hgn (by linarith)

end SeparatingExample

end Papers.arxiv_2310_01971
