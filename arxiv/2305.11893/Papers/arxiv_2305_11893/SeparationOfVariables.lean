module

/- Source paper attribution (adapted work):
   Adapted from: V. A. Goloveshkin, A. G. Kudryavtsev, N. N. Myagkov,
   "Solutions of the (3 + 1) dimensional Charney-Obukhov equation for the ocean,
   Part I: case of ``separation'' of variables", arXiv:2305.11893 (v1),
   https://arxiv.org/abs/2305.11893v1. Copyright (c) 2023 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2305_11893.Defs
public import Papers.arxiv_2305_11893.PlanarHelmholtz
public import Papers.arxiv_2305_11893.QGPVTransport

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Separation of Variables, Zonal Flows, Non-Solutions, and Separated Superposition

Regularity, PDE, and flat-bottom / rigid-lid boundary-condition theorems for separated-variables
streamfunctions `p(t, x, y, z) = f(z) F(x - V t, y) + U(z) y`, exact global solutions for
pure zonal flows `U(z) y`, non-solution theorems for pure traveling waves/vortices without shear,
and finite linear superposition of separated Helmholtz modes from V. A. Goloveshkin,
A. G. Kudryavtsev, and N. N. Myagkov, *Solutions of the (3 + 1) dimensional Charney-Obukhov
equation for the ocean, Part I: case of ``separation'' of variables* (`arXiv:2305.11893v1`).

## Main declarations

- `Papers.arxiv_2305_11893.contDiffOn_separatedStreamFun`,
  `Papers.arxiv_2305_11893.charneyObukhovOp_separatedStreamFun`,
  `Papers.arxiv_2305_11893.charneyObukhovBCOp_separatedStreamFun`,
  `Papers.arxiv_2305_11893.isCharneyObukhovSolOn_separatedStreamFun`,
  `Papers.arxiv_2305_11893.isCharneyObukhovSolOn_oceanSlab_separatedStreamFun`,
  `Papers.arxiv_2305_11893.isCharneyObukhovSolOn_univ_separatedStreamFun`,
  `Papers.arxiv_2305_11893.charneyObukhovBCOp_separatedStreamFun_eq_zero_of_wronskian`,
  `Papers.arxiv_2305_11893.satisfiesCharneyObukhovBCOn_separatedStreamFun`,
  `Papers.arxiv_2305_11893.satisfiesCharneyObukhovBCOn_univ_separatedStreamFun`:
  separated-variable reduction on traveling-wave and ocean-slab domains and Wronskian boundary
  conditions.
- `Papers.arxiv_2305_11893.isCharneyObukhovSolOn_zonalStreamFun`,
  `Papers.arxiv_2305_11893.satisfiesCharneyObukhovBCOn_zonalStreamFun`: exact global PDE and
  boundary-condition satisfaction for pure zonal background flows `U(z) y`.
- `Papers.arxiv_2305_11893.charneyObukhovOp_separatedStreamFun_zero_zonal`,
  `Papers.arxiv_2305_11893.not_isCharneyObukhovSolOn_separatedStreamFun_zero_zonal`:
  non-solution theorems for pure traveling waves or vortices without zonal shear (`U = 0`).
- `Papers.arxiv_2305_11893.isCharneyObukhovSolOn_separatedStreamFun_superposition`,
  `Papers.arxiv_2305_11893.isCharneyObukhovSolOn_separatedStreamFun_sum`,
  `Papers.arxiv_2305_11893.satisfiesCharneyObukhovBCOn_separatedStreamFun_sum`: finite linear
  superposition of separated planar Helmholtz modes.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.11893v1`):
- Introduction (lines 52–53) and `\label{eq32}` (lines 376–380).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11893

open Filter InnerProductSpace Laplacian Set TauCeti.PDE Topology
open scoped ContDiff

/-! ### 1. Separated-Variables Regularity, PDE, and Boundary Conditions -/

section SeparationOfVariables

private def slabHorizL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := slabHoriz
  map_add' := slabHoriz_add
  map_smul' := slabHoriz_smul
  cont := continuous_fst.comp slabHomeomorph.symm.continuous

private lemma slabHorizL_apply (x : EuclideanSpace ℝ (Fin 3)) :
    slabHorizL x = slabHoriz x := rfl

private def twMapL (V : ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  slabHorizL.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))) -
    ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3)))
      (V • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

private lemma twMapL_apply (V : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    twMapL V q = WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1] := by
  ext i; fin_cases i
  · simp [twMapL, slabHorizL_apply]; ring
  · simp [twMapL, slabHorizL_apply]

private lemma slabHorizL_single_zero :
    slabHorizL (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [slabHorizL_apply]

private lemma slabHorizL_single_one :
    slabHorizL (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [slabHorizL_apply]

private lemma slabHorizL_single_two :
    slabHorizL (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
  ext i; fin_cases i <;> simp [slabHorizL_apply]

private lemma hasFDerivAt_proj (j : Fin 3) (r : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) r := by
  have heq : (⇑(EuclideanSpace.proj (𝕜 := ℝ) j)) =
      fun x : EuclideanSpace ℝ (Fin 3) ↦ x j := funext fun _ ↦ rfl
  rw [← heq]
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt

private lemma hasFDerivAt_proj_comp {g : ℝ → ℝ} {j : Fin 3} {r : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g (r j)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ g (x j))
      (deriv g (r j) • EuclideanSpace.proj (𝕜 := ℝ) j) r := by
  simpa only [Function.comp_def, PiLp.proj_apply, smul_eq_mul] using
    hg.hasDerivAt.comp_hasFDerivAt r (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt

private lemma continuous_twSlice (V s : ℝ) :
    Continuous (fun r : EuclideanSpace ℝ (Fin 3) ↦
      (WithLp.toLp 2 ![r 0 - V * s, r 1] : EuclideanSpace ℝ (Fin 2))) := by
  have heq : (fun r : EuclideanSpace ℝ (Fin 3) ↦
      (WithLp.toLp 2 ![r 0 - V * s, r 1] : EuclideanSpace ℝ (Fin 2))) =
      fun r ↦ twMapL V (s, r) :=
    funext fun r ↦ (twMapL_apply V (s, r)).symm
  rw [heq]
  exact (twMapL V).continuous.comp (continuous_const.prodMk continuous_id)

private lemma contDiffAt_separatedStreamFun {m : WithTop ℕ∞} {f U : ℝ → ℝ} {V : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ m F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]))
    (hf : ContDiffAt ℝ m f (q.2 2)) (hU : ContDiffAt ℝ m U (q.2 2)) :
    ContDiffAt ℝ m (separatedStreamFun f U V F) q := by
  have hF' : ContDiffAt ℝ m F (twMapL V q) := by simpa only [twMapL_apply] using hF
  have hF_comp : ContDiffAt ℝ m (fun r : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      F (WithLp.toLp 2 ![r.2 0 - V * r.1, r.2 1])) q := by
    have h1 := hF'.comp q (twMapL V).contDiff.contDiffAt
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp [twMapL_apply])
  have hz : ContDiffAt ℝ m (fun r : ℝ × EuclideanSpace ℝ (Fin 3) ↦ r.2 2) q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd).contDiffAt
  have hy : ContDiffAt ℝ m (fun r : ℝ × EuclideanSpace ℝ (Fin 3) ↦ r.2 1) q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd).contDiffAt
  exact ((hf.comp q hz).mul hF_comp).add ((hU.comp q hz).mul hy)

private lemma contDiffAt_separatedStreamFun_two {f U : ℝ → ℝ} {V : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]))
    (hf : ContDiffAt ℝ 2 f (q.2 2)) (hU : ContDiffAt ℝ 2 U (q.2 2)) :
    ContDiffAt ℝ 2 (separatedStreamFun f U V F) q :=
  contDiffAt_separatedStreamFun hF hf hU

/-- A separated streamfunction built from a planar Helmholtz mode `F` on `Ω` and $C^3$ vertical
profiles `f, U` is $C^3$ on `travelingWaveDomain V Ω` by Petrowsky interior analyticity of `F`. -/
theorem contDiffOn_separatedStreamFun {lam : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn lam Ω F)
    {f U : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hU : ContDiff ℝ 3 U) (V : ℝ) :
    ContDiffOn ℝ 3 (separatedStreamFun f U V F) (travelingWaveDomain V Ω) := by
  have hF3 : ContDiffOn ℝ 3 F Ω := hF.contDiffOn_top.of_le le_top
  have hF_comp : ContDiffOn ℝ 3 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ F (twMapL V q))
      (travelingWaveDomain V Ω) :=
    hF3.comp (twMapL V).contDiff.contDiffOn fun q hq ↦ by simpa [twMapL_apply] using hq
  have hz : ContDiff ℝ 3 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ q.2 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
  have hy : ContDiff ℝ 3 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ q.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
  have hmain : ContDiffOn ℝ 3
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        f (q.2 2) * F (twMapL V q) + U (q.2 2) * q.2 1) (travelingWaveDomain V Ω) :=
    ((hf.comp hz).contDiffOn.mul hF_comp).add ((hU.comp hz).contDiffOn.mul hy.contDiffOn)
  exact hmain.congr fun q _ ↦ by simp [twMapL_apply]

private lemma hasFDerivAt_twSlice {F : EuclideanSpace ℝ (Fin 2) → ℝ} {V t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)}
    (hF : DifferentiableAt ℝ F (WithLp.toLp 2 ![q 0 - V * t, q 1])) :
    HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦ F (WithLp.toLp 2 ![r 0 - V * t, r 1]))
      ((fderiv ℝ F (WithLp.toLp 2 ![q 0 - V * t, q 1])).comp slabHorizL) q := by
  let aff : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ slabHorizL r + (-V * t) • EuclideanSpace.single 0 1
  have haff_eq : ∀ r, aff r = WithLp.toLp 2 ![r 0 - V * t, r 1] := fun r ↦ by
    ext i; fin_cases i
    · simp [aff, slabHorizL_apply]; ring
    · simp [aff, slabHorizL_apply]
  have haff_d : HasFDerivAt aff slabHorizL q :=
    slabHorizL.hasFDerivAt.add_const ((-V * t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hF' : HasFDerivAt F (fderiv ℝ F (WithLp.toLp 2 ![q 0 - V * t, q 1])) (aff q) := by
    rw [haff_eq q]; exact hF.hasFDerivAt
  simpa only [Function.comp_def, haff_eq] using hF'.comp q haff_d

private lemma hasDerivAt_twTime {F : EuclideanSpace ℝ (Fin 2) → ℝ} {V t : ℝ}
    {w : EuclideanSpace ℝ (Fin 3)}
    (hF : DifferentiableAt ℝ F (WithLp.toLp 2 ![w 0 - V * t, w 1])) :
    HasDerivAt (fun s : ℝ ↦ F (WithLp.toLp 2 ![w 0 - V * s, w 1]))
      (-V * TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1])) t := by
  let curve : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ slabHorizL w + (-V * s) • EuclideanSpace.single 0 1
  have hcurve_eq : ∀ s, curve s = WithLp.toLp 2 ![w 0 - V * s, w 1] := fun s ↦ by
    ext i; fin_cases i
    · simp [curve, slabHorizL_apply]; ring
    · simp [curve, slabHorizL_apply]
  have hcurve_d : HasDerivAt curve (-V • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
    have hsm : HasDerivAt (fun s : ℝ ↦ (-V * s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        ((-V) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-V)).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    simpa only [curve] using hsm.const_add (slabHorizL w)
  have hF' : HasFDerivAt F (fderiv ℝ F (WithLp.toLp 2 ![w 0 - V * t, w 1])) (curve t) := by
    rw [hcurve_eq t]; exact hF.hasFDerivAt
  have hcomp := (hF'.comp_hasDerivAt t hcurve_d).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ congrArg F (hcurve_eq s).symm)
  simpa only [Function.comp_def, map_smul, smul_eq_mul, TauCeti.coordinateDeriv_cons,
    TauCeti.coordinateDeriv_nil] using hcomp

private lemma hasDerivAt_separatedStreamFun_time {f U : ℝ → ℝ} {V : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hF : DifferentiableAt ℝ F (WithLp.toLp 2 ![w 0 - V * t, w 1])) :
    HasDerivAt (fun s ↦ separatedStreamFun f U V F (s, w))
      (-V * f (w 2) * TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1])) t := by
  have h1 := ((hasDerivAt_twTime hF).const_mul (f (w 2))).add_const (U (w 2) * w 1)
  simpa [separatedStreamFun_apply, mul_assoc, mul_left_comm] using h1

private lemma hasFDerivAt_separatedStreamFun_space {f U : ℝ → ℝ} {V s : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f (r 2)) (hU : DifferentiableAt ℝ U (r 2))
    (hF : DifferentiableAt ℝ F (WithLp.toLp 2 ![r 0 - V * s, r 1])) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ separatedStreamFun f U V F (s, x))
      ((f (r 2) • ((fderiv ℝ F (WithLp.toLp 2 ![r 0 - V * s, r 1])).comp slabHorizL) +
          F (WithLp.toLp 2 ![r 0 - V * s, r 1]) •
            (deriv f (r 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) +
        (U (r 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
          r 1 • (deriv U (r 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))) r := by
  have h1 := (hasFDerivAt_proj_comp hf).fun_mul (hasFDerivAt_twSlice hF)
  have h2 := (hasFDerivAt_proj_comp hU).fun_mul (hasFDerivAt_proj 1 r)
  simpa only [separatedStreamFun_apply] using h1.fun_add h2

private lemma coordinateDeriv_separated_zero {f U : ℝ → ℝ} {V s : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f (r 2)) (hU : DifferentiableAt ℝ U (r 2))
    (hF : DifferentiableAt ℝ F (WithLp.toLp 2 ![r 0 - V * s, r 1])) :
    TauCeti.coordinateDeriv [0] (fun x ↦ separatedStreamFun f U V F (s, x)) r =
      f (r 2) * TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![r 0 - V * s, r 1]) := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    (hasFDerivAt_separatedStreamFun_space hf hU hF).fderiv]
  simp [slabHorizL_single_zero, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

private lemma coordinateDeriv_separated_one {f U : ℝ → ℝ} {V s : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f (r 2)) (hU : DifferentiableAt ℝ U (r 2))
    (hF : DifferentiableAt ℝ F (WithLp.toLp 2 ![r 0 - V * s, r 1])) :
    TauCeti.coordinateDeriv [1] (fun x ↦ separatedStreamFun f U V F (s, x)) r =
      f (r 2) * TauCeti.coordinateDeriv [1] F (WithLp.toLp 2 ![r 0 - V * s, r 1]) + U (r 2) := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    (hasFDerivAt_separatedStreamFun_space hf hU hF).fderiv]
  simp [slabHorizL_single_one, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

private lemma coordinateDeriv_separated_two {f U : ℝ → ℝ} {V s : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f (r 2)) (hU : DifferentiableAt ℝ U (r 2))
    (hF : DifferentiableAt ℝ F (WithLp.toLp 2 ![r 0 - V * s, r 1])) :
    TauCeti.coordinateDeriv [2] (fun x ↦ separatedStreamFun f U V F (s, x)) r =
      deriv f (r 2) * F (WithLp.toLp 2 ![r 0 - V * s, r 1]) + deriv U (r 2) * r 1 := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    (hasFDerivAt_separatedStreamFun_space hf hU hF).fderiv]
  simp [slabHorizL_single_two]; ring

private lemma coordinateDeriv_twSlice_apply {F : EuclideanSpace ℝ (Fin 2) → ℝ} {V s : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 ![q 0 - V * s, q 1])) (i : Fin 2) :
    HasFDerivAt
      (fun r : EuclideanSpace ℝ (Fin 3) ↦
        TauCeti.coordinateDeriv [i] F (WithLp.toLp 2 ![r 0 - V * s, r 1]))
      ((fderiv ℝ (TauCeti.coordinateDeriv [i] F)
        (WithLp.toLp 2 ![q 0 - V * s, q 1])).comp slabHorizL) q := by
  have hFd : DifferentiableAt ℝ (TauCeti.coordinateDeriv [i] F)
      (WithLp.toLp 2 ![q 0 - V * s, q 1]) := by
    have h_eq : TauCeti.coordinateDeriv [i] F =
        fun y ↦ fderiv ℝ F y (EuclideanSpace.single i 1) :=
      funext fun y ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    rw [h_eq]
    exact ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (EuclideanSpace.single i (1 : ℝ)))
  exact hasFDerivAt_twSlice hFd

private lemma laplacian_separatedStreamFun_eq {lam : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn lam Ω F)
    {f U : ℝ → ℝ} {V s : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 2 f (q 2)) (hU : ContDiffAt ℝ 2 U (q 2))
    (hq : (s, q) ∈ travelingWaveDomain V (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    Δ (fun r ↦ separatedStreamFun f U V F (s, r)) q =
      (deriv (deriv f) (q 2) - lam * f (q 2)) * F (WithLp.toLp 2 ![q 0 - V * s, q 1]) +
        deriv (deriv U) (q 2) * q 1 := by
  have hF_om : ContDiffAt ℝ 2 F (WithLp.toLp 2 ![q 0 - V * s, q 1]) :=
    hF.1.contDiffAt (Ω.isOpen.mem_nhds hq)
  have hF_diff_ev : ∀ᶠ r in 𝓝 q,
      DifferentiableAt ℝ F (WithLp.toLp 2 ![r 0 - V * s, r 1]) := by
    filter_upwards [(continuous_twSlice V s).continuousAt.eventually
      (hF_om.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞))] with r hr
    exact hr.differentiableAt (by norm_num)
  have hf_ev1 : ∀ᶠ r in 𝓝 q, DifferentiableAt ℝ f (r 2) := by
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually
      (hf.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞))] with r hr
    exact hr.differentiableAt (by norm_num)
  have hU_ev1 : ∀ᶠ r in 𝓝 q, DifferentiableAt ℝ U (r 2) := by
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually
      (hU.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞))] with r hr
    exact hr.differentiableAt (by norm_num)
  have hg_cont : ContDiffAt ℝ 2 (fun r ↦ separatedStreamFun f U V F (s, r)) q :=
    (contDiffAt_separatedStreamFun_two hF_om hf hU).comp q (contDiffAt_const.prodMk contDiffAt_id)
  have hf_d1 : DifferentiableAt ℝ f (q 2) := hf.differentiableAt (by norm_num)
  have hU_d1 : DifferentiableAt ℝ U (q 2) := hU.differentiableAt (by norm_num)
  have hf_d2 : DifferentiableAt ℝ (deriv f) (q 2) :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hU_d2 : DifferentiableAt ℝ (deriv U) (q 2) :=
    (hU.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hF_d1 : DifferentiableAt ℝ F (WithLp.toLp 2 ![q 0 - V * s, q 1]) :=
    hF_om.differentiableAt (by norm_num)
  have hc00 : TauCeti.coordinateDeriv [0, 0] (fun r ↦ separatedStreamFun f U V F (s, r)) q =
      f (q 2) * TauCeti.coordinateDeriv [0, 0] F (WithLp.toLp 2 ![q 0 - V * s, q 1]) := by
    have hev : TauCeti.coordinateDeriv [0] (fun r ↦ separatedStreamFun f U V F (s, r)) =ᶠ[𝓝 q]
        fun r ↦ f (r 2) * TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![r 0 - V * s, r 1]) := by
      filter_upwards [hf_ev1, hU_ev1, hF_diff_ev] with r hrf hrU hrF
      exact coordinateDeriv_separated_zero hrf hrU hrF
    have hd := (hasFDerivAt_proj_comp hf_d1).fun_mul (coordinateDeriv_twSlice_apply hF_om 0)
    rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq, hd.fderiv]
    simp [slabHorizL_single_zero, TauCeti.coordinateDeriv_cons]
  have hc11 : TauCeti.coordinateDeriv [1, 1] (fun r ↦ separatedStreamFun f U V F (s, r)) q =
      f (q 2) * TauCeti.coordinateDeriv [1, 1] F (WithLp.toLp 2 ![q 0 - V * s, q 1]) := by
    have hev : TauCeti.coordinateDeriv [1] (fun r ↦ separatedStreamFun f U V F (s, r)) =ᶠ[𝓝 q]
        fun r ↦ f (r 2) * TauCeti.coordinateDeriv [1] F (WithLp.toLp 2 ![r 0 - V * s, r 1]) +
          U (r 2) := by
      filter_upwards [hf_ev1, hU_ev1, hF_diff_ev] with r hrf hrU hrF
      exact coordinateDeriv_separated_one hrf hrU hrF
    have hd := ((hasFDerivAt_proj_comp hf_d1).fun_mul
      (coordinateDeriv_twSlice_apply hF_om 1)).fun_add (hasFDerivAt_proj_comp hU_d1)
    rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq, hd.fderiv]
    simp [slabHorizL_single_one, TauCeti.coordinateDeriv_cons]
  have hc22 : TauCeti.coordinateDeriv [2, 2] (fun r ↦ separatedStreamFun f U V F (s, r)) q =
      deriv (deriv f) (q 2) * F (WithLp.toLp 2 ![q 0 - V * s, q 1]) +
        deriv (deriv U) (q 2) * q 1 := by
    have hev : TauCeti.coordinateDeriv [2] (fun r ↦ separatedStreamFun f U V F (s, r)) =ᶠ[𝓝 q]
        fun r ↦ deriv f (r 2) * F (WithLp.toLp 2 ![r 0 - V * s, r 1]) + deriv U (r 2) * r 1 := by
      filter_upwards [hf_ev1, hU_ev1, hF_diff_ev] with r hrf hrU hrF
      exact coordinateDeriv_separated_two hrf hrU hrF
    have hd := ((hasFDerivAt_proj_comp hf_d2).fun_mul (hasFDerivAt_twSlice hF_d1)).fun_add
      ((hasFDerivAt_proj_comp hU_d2).fun_mul (hasFDerivAt_proj 1 q))
    rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq, hd.fderiv]
    simp [slabHorizL_single_two]; ring
  rw [laplacian_eq_sum_coordinateDeriv hg_cont, Fin.sum_univ_three, hc00, hc11, hc22]
  have hhelm : TauCeti.coordinateDeriv [0, 0] F (WithLp.toLp 2 ![q 0 - V * s, q 1]) +
      TauCeti.coordinateDeriv [1, 1] F (WithLp.toLp 2 ![q 0 - V * s, q 1]) =
      -lam * F (WithLp.toLp 2 ![q 0 - V * s, q 1]) := by
    linarith [hF.2 (WithLp.toLp 2 ![q 0 - V * s, q 1]) hq]
  calc f (q 2) * TauCeti.coordinateDeriv [0, 0] F (WithLp.toLp 2 ![q 0 - V * s, q 1]) +
        f (q 2) * TauCeti.coordinateDeriv [1, 1] F (WithLp.toLp 2 ![q 0 - V * s, q 1]) +
        (deriv (deriv f) (q 2) * F (WithLp.toLp 2 ![q 0 - V * s, q 1]) +
          deriv (deriv U) (q 2) * q 1)
      = f (q 2) * (TauCeti.coordinateDeriv [0, 0] F (WithLp.toLp 2 ![q 0 - V * s, q 1]) +
          TauCeti.coordinateDeriv [1, 1] F (WithLp.toLp 2 ![q 0 - V * s, q 1])) +
          deriv (deriv f) (q 2) * F (WithLp.toLp 2 ![q 0 - V * s, q 1]) +
          deriv (deriv U) (q 2) * q 1 := by ring
    _ = _ := by rw [hhelm]; ring

/-- Exact evaluation of `charneyObukhovOp` on a separated streamfunction
`p(t, x, y, z) = f(z) F(x - V t, y) + U(z) y` when `F` solves the planar Helmholtz equation
`∂₀² F + ∂₁² F + lam F = 0` on `Ω`. -/
theorem charneyObukhovOp_separatedStreamFun {β V lam : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn lam Ω F)
    {f U : ℝ → ℝ} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 3 f (w 2)) (hU : ContDiffAt ℝ 3 U (w 2))
    (hw : (t, w) ∈ travelingWaveDomain V (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    charneyObukhovOp β (separatedStreamFun f U V F) t w =
      TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) *
        (-(V + U (w 2)) * (deriv (deriv f) (w 2) - lam * f (w 2)) +
          f (w 2) * (deriv (deriv U) (w 2) + β)) := by
  have hF_om3 : ContDiffAt ℝ 3 F (WithLp.toLp 2 ![w 0 - V * t, w 1]) :=
    (hF.contDiffOn_top.of_le le_top).contDiffAt (Ω.isOpen.mem_nhds hw)
  have hp3 : ContDiffAt ℝ 3 (separatedStreamFun f U V F) (t, w) :=
    contDiffAt_separatedStreamFun hF_om3 hf hU
  have hF_d1 : DifferentiableAt ℝ F (WithLp.toLp 2 ![w 0 - V * t, w 1]) :=
    hF_om3.differentiableAt (by norm_num)
  have hf_d1 : DifferentiableAt ℝ f (w 2) := hf.differentiableAt (by norm_num)
  have hU_d1 : DifferentiableAt ℝ U (w 2) := hU.differentiableAt (by norm_num)
  have htw_open : IsOpen (travelingWaveDomain V (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isOpen_travelingWaveDomain V Ω.isOpen
  have h_time_lap : deriv (fun s ↦ Δ (fun q ↦ separatedStreamFun f U V F (s, q)) w) t =
      -V * (deriv (deriv f) (w 2) - lam * f (w 2)) *
        TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) := by
    have hev : (fun s ↦ Δ (fun q ↦ separatedStreamFun f U V F (s, q)) w) =ᶠ[𝓝 t]
        fun s ↦ (deriv (deriv f) (w 2) - lam * f (w 2)) *
            F (WithLp.toLp 2 ![w 0 - V * s, w 1]) + deriv (deriv U) (w 2) * w 1 := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
        (htw_open.mem_nhds hw)] with s hs
      exact laplacian_separatedStreamFun_eq hF (hf.of_le (by norm_num))
        (hU.of_le (by norm_num)) hs
    have hd :=
      ((hasDerivAt_twTime hF_d1).const_mul (deriv (deriv f) (w 2) - lam * f (w 2))).add_const
        (deriv (deriv U) (w 2) * w 1)
    rw [hev.deriv_eq, hd.deriv]
    ring
  have hev_space_lap : (fun q ↦ Δ (fun r ↦ separatedStreamFun f U V F (t, r)) q) =ᶠ[𝓝 w]
      fun q ↦ (deriv (deriv f) (q 2) - lam * f (q 2)) *
          F (WithLp.toLp 2 ![q 0 - V * t, q 1]) + deriv (deriv U) (q 2) * q 1 := by
    have hev_f : ∀ᶠ q in 𝓝 w, ContDiffAt ℝ 2 f (q 2) := by
      filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually
        ((hf.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞))]
        with q hq using hq
    have hev_U : ∀ᶠ q in 𝓝 w, ContDiffAt ℝ 2 U (q 2) := by
      filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually
        ((hU.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞))]
        with q hq using hq
    have hev_dom : ∀ᶠ q in 𝓝 w,
        (t, q) ∈ travelingWaveDomain V (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (htw_open.mem_nhds hw)
    filter_upwards [hev_f, hev_U, hev_dom] with q hqf hqU hqd
    exact laplacian_separatedStreamFun_eq hF hqf hqU hqd
  have hf_dd1 : DifferentiableAt ℝ (deriv (deriv f)) (w 2) :=
    ((hf.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hU_dd1 : DifferentiableAt ℝ (deriv (deriv U)) (w 2) :=
    ((hU.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hf_dd_d : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦
      deriv (deriv f) (q 2) - lam * f (q 2))
      ((deriv (deriv (deriv f)) (w 2) - lam * deriv f (w 2)) •
        EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) w := by
    have hsub :=
      (hasFDerivAt_proj_comp hf_dd1).fun_sub ((hasFDerivAt_proj_comp hf_d1).const_mul lam)
    convert hsub using 1
    ext v; simp [smul_eq_mul]; ring
  have h_lap_d := (hf_dd_d.fun_mul (hasFDerivAt_twSlice hF_d1)).fun_add
    ((hasFDerivAt_proj_comp hU_dd1).fun_mul (hasFDerivAt_proj 1 w))
  have h_space_lap0 : TauCeti.coordinateDeriv [0]
      (fun q ↦ Δ (fun r ↦ separatedStreamFun f U V F (t, r)) q) w =
      (deriv (deriv f) (w 2) - lam * f (w 2)) *
        TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hev_space_lap.fderiv_eq,
      h_lap_d.fderiv]
    simp [slabHorizL_single_zero, TauCeti.coordinateDeriv_cons]
  have h_space_lap1 : TauCeti.coordinateDeriv [1]
      (fun q ↦ Δ (fun r ↦ separatedStreamFun f U V F (t, r)) q) w =
      (deriv (deriv f) (w 2) - lam * f (w 2)) *
        TauCeti.coordinateDeriv [1] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) +
        deriv (deriv U) (w 2) := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hev_space_lap.fderiv_eq,
      h_lap_d.fderiv]
    simp [slabHorizL_single_one, TauCeti.coordinateDeriv_cons]
  rw [charneyObukhovOp_eq_qgpv_transport hp3, h_time_lap, h_space_lap0, h_space_lap1,
    coordinateDeriv_separated_zero hf_d1 hU_d1 hF_d1,
    coordinateDeriv_separated_one hf_d1 hU_d1 hF_d1]
  ring

/-- Exact evaluation of `charneyObukhovBCOp` on a separated streamfunction
`p(t, x, y, z) = f(z) F(x - V t, y) + U(z) y` at any $C^2$ point. -/
theorem charneyObukhovBCOp_separatedStreamFun {f U : ℝ → ℝ} {V : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 ![w 0 - V * t, w 1]))
    (hf : ContDiffAt ℝ 2 f (w 2)) (hU : ContDiffAt ℝ 2 U (w 2)) :
    charneyObukhovBCOp (separatedStreamFun f U V F) t w =
      TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) *
        (f (w 2) * deriv U (w 2) - deriv f (w 2) * (V + U (w 2))) := by
  have htw_cont := continuous_twSlice V t
  have hF_diff_ev : ∀ᶠ r in 𝓝 w,
      DifferentiableAt ℝ F (WithLp.toLp 2 ![r 0 - V * t, r 1]) := by
    filter_upwards [htw_cont.continuousAt.eventually
      (hF.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞))] with r hr
    exact hr.differentiableAt (by norm_num)
  have hf_ev1 : ∀ᶠ r in 𝓝 w, DifferentiableAt ℝ f (r 2) := by
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually
      (hf.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞))] with r hr
    exact hr.differentiableAt (by norm_num)
  have hU_ev1 : ∀ᶠ r in 𝓝 w, DifferentiableAt ℝ U (r 2) := by
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually
      (hU.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞))] with r hr
    exact hr.differentiableAt (by norm_num)
  have hf_d1 : DifferentiableAt ℝ f (w 2) := hf.differentiableAt (by norm_num)
  have hU_d1 : DifferentiableAt ℝ U (w 2) := hU.differentiableAt (by norm_num)
  have hF_d1 : DifferentiableAt ℝ F (WithLp.toLp 2 ![w 0 - V * t, w 1]) :=
    hF.differentiableAt (by norm_num)
  have h_dt_z : TauCeti.coordinateDeriv [2]
      (fun q ↦ deriv (fun s ↦ separatedStreamFun f U V F (s, q)) t) w =
      -V * deriv f (w 2) * TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) := by
    have hev : (fun q ↦ deriv (fun s ↦ separatedStreamFun f U V F (s, q)) t) =ᶠ[𝓝 w]
        fun q ↦ (-V) * (f (q 2) *
          TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![q 0 - V * t, q 1])) := by
      filter_upwards [hF_diff_ev] with q hqF
      rw [(hasDerivAt_separatedStreamFun_time hqF).deriv]
      ring
    have hd := ((hasFDerivAt_proj_comp hf_d1).fun_mul
      (coordinateDeriv_twSlice_apply hF 0)).const_mul (-V)
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hev.fderiv_eq, hd.fderiv]
    simp [slabHorizL_single_two]; ring
  have h_20 : TauCeti.coordinateDeriv [2, 0] (fun q ↦ separatedStreamFun f U V F (t, q)) w =
      deriv f (w 2) * TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) := by
    have hev : TauCeti.coordinateDeriv [0] (fun q ↦ separatedStreamFun f U V F (t, q)) =ᶠ[𝓝 w]
        fun q ↦ f (q 2) * TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![q 0 - V * t, q 1]) := by
      filter_upwards [hf_ev1, hU_ev1, hF_diff_ev] with q hqf hqU hqF
      exact coordinateDeriv_separated_zero hqf hqU hqF
    have hd := (hasFDerivAt_proj_comp hf_d1).fun_mul (coordinateDeriv_twSlice_apply hF 0)
    rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq, hd.fderiv]
    simp [slabHorizL_single_two, mul_comm]
  have h_21 : TauCeti.coordinateDeriv [2, 1] (fun q ↦ separatedStreamFun f U V F (t, q)) w =
      deriv f (w 2) * TauCeti.coordinateDeriv [1] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) +
        deriv U (w 2) := by
    have hev : TauCeti.coordinateDeriv [1] (fun q ↦ separatedStreamFun f U V F (t, q)) =ᶠ[𝓝 w]
        fun q ↦ f (q 2) * TauCeti.coordinateDeriv [1] F (WithLp.toLp 2 ![q 0 - V * t, q 1]) +
          U (q 2) := by
      filter_upwards [hf_ev1, hU_ev1, hF_diff_ev] with q hqf hqU hqF
      exact coordinateDeriv_separated_one hqf hqU hqF
    have hd := ((hasFDerivAt_proj_comp hf_d1).fun_mul
      (coordinateDeriv_twSlice_apply hF 1)).fun_add (hasFDerivAt_proj_comp hU_d1)
    rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq, hd.fderiv]
    simp [slabHorizL_single_two, mul_comm]
  rw [charneyObukhovBCOp_apply, h_dt_z, h_20, h_21,
    coordinateDeriv_separated_zero hf_d1 hU_d1 hF_d1,
    coordinateDeriv_separated_one hf_d1 hU_d1 hF_d1]
  ring

/-- A separated streamfunction solves the (3 + 1)-dimensional Charney–Obukhov equation on
`travelingWaveDomain V Ω` whenever `F` satisfies `IsPlanarHelmholtzOn lam Ω F` and `(f, U)`
satisfies the vertical separation ODE `-(V + U z) (f'' z - lam f z) + f z (U'' z + β) = 0`. -/
theorem isCharneyObukhovSolOn_separatedStreamFun {β V lam : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn lam Ω F)
    {f U : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hU : ContDiff ℝ 3 U)
    (hode : ∀ z : ℝ,
      -(V + U z) * (deriv (deriv f) z - lam * f z) + f z * (deriv (deriv U) z + β) = 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V Ω) (separatedStreamFun f U V F) := by
  refine ⟨fun q hq ↦ (contDiffOn_separatedStreamFun hF hf hU V).contDiffAt
      ((isOpen_travelingWaveDomain V Ω.isOpen).mem_nhds hq), fun q hq ↦ ?_⟩
  rw [charneyObukhovOp_separatedStreamFun hF hf.contDiffAt hU.contDiffAt hq, hode (q.2 2),
    mul_zero]

/-- Specialization of `isCharneyObukhovSolOn_separatedStreamFun` to the physical ocean-slab
domain `oceanSlabDomain V H Ω`. -/
theorem isCharneyObukhovSolOn_oceanSlab_separatedStreamFun {β V H lam : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn lam Ω F)
    {f U : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hU : ContDiff ℝ 3 U)
    (hode : ∀ z : ℝ,
      -(V + U z) * (deriv (deriv f) z - lam * f z) + f z * (deriv (deriv U) z + β) = 0) :
    IsCharneyObukhovSolOn β (oceanSlabDomain V H Ω) (separatedStreamFun f U V F) :=
  (isCharneyObukhovSolOn_separatedStreamFun hF hf hU hode).mono
    (oceanSlabDomain_subset_travelingWaveDomain V H Ω)

/-- Global specialization (`Ω = ⊤`) of `isCharneyObukhovSolOn_separatedStreamFun`. -/
theorem isCharneyObukhovSolOn_univ_separatedStreamFun {β V lam : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz lam F)
    {f U : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hU : ContDiff ℝ 3 U)
    (hode : ∀ z : ℝ,
      -(V + U z) * (deriv (deriv f) z - lam * f z) + f z * (deriv (deriv U) z + β) = 0) :
    IsCharneyObukhovSolOn β Set.univ (separatedStreamFun f U V F) := by
  simpa using isCharneyObukhovSolOn_separatedStreamFun hF hf hU hode

/-- Pointwise vanishing of the boundary-condition operator on a separated streamfunction from the
Wronskian relation `f(z) U'(z) - f'(z) (V + U(z)) = 0`. -/
theorem charneyObukhovBCOp_separatedStreamFun_eq_zero_of_wronskian
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {f U : ℝ → ℝ} {V t : ℝ}
    {w : EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 ![w 0 - V * t, w 1]))
    (hf : ContDiffAt ℝ 2 f (w 2)) (hU : ContDiffAt ℝ 2 U (w 2))
    (hw : f (w 2) * deriv U (w 2) - deriv f (w 2) * (V + U (w 2)) = 0) :
    charneyObukhovBCOp (separatedStreamFun f U V F) t w = 0 := by
  rw [charneyObukhovBCOp_separatedStreamFun hF hf hU, hw, mul_zero]

/-- Satisfaction of the flat-bottom (`z = 0`) and rigid-lid (`z = H`) Charney–Obukhov boundary
conditions on a time set `I` and horizontal domain `Ωₕ` for a separated streamfunction satisfying
the Wronskian condition at `z = 0` and `z = H`. -/
theorem satisfiesCharneyObukhovBCOn_separatedStreamFun {H V : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiffOn ℝ 2 F Ω)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 2 U)
    (h0 : f 0 * deriv U 0 - deriv f 0 * (V + U 0) = 0)
    (hH : f H * deriv U H - deriv f H * (V + U H) = 0) :
    SatisfiesCharneyObukhovBCOn H I Ωₕ (separatedStreamFun f U V F) := by
  intro t ht xh hxh
  have hFt : ContDiffAt ℝ 2 F (WithLp.toLp 2 ![xh 0 - V * t, xh 1]) :=
    hF.contDiffAt (Ω.isOpen.mem_nhds (hdom t ht xh hxh))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact contDiffAt_separatedStreamFun_two (by simpa using hFt) hf.contDiffAt hU.contDiffAt
  · exact contDiffAt_separatedStreamFun_two (by simpa using hFt) hf.contDiffAt hU.contDiffAt
  · exact charneyObukhovBCOp_separatedStreamFun_eq_zero_of_wronskian
      (by simpa using hFt) hf.contDiffAt hU.contDiffAt (by simpa using h0)
  · exact charneyObukhovBCOp_separatedStreamFun_eq_zero_of_wronskian
      (by simpa using hFt) hf.contDiffAt hU.contDiffAt (by simpa using hH)

/-- Global specialization (`I = Set.univ`, `Ωₕ = Set.univ`) of
`satisfiesCharneyObukhovBCOn_separatedStreamFun`. -/
theorem satisfiesCharneyObukhovBCOn_univ_separatedStreamFun (H : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ 2 F)
    {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 2 U) (V : ℝ)
    (h0 : f 0 * deriv U 0 - deriv f 0 * (V + U 0) = 0)
    (hH : f H * deriv U H - deriv f H * (V + U H) = 0) :
    SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (separatedStreamFun f U V F) :=
  satisfiesCharneyObukhovBCOn_separatedStreamFun (Ω := ⊤) hF.contDiffOn
    (fun _ _ _ _ ↦ Set.mem_univ _) hf hU h0 hH

end SeparationOfVariables

/-! ### 2. Zonal Flows, Pure-Wave Non-Solutions, and Separated Superposition -/

section ZonalAndSuperposition

private lemma zonalStreamFun_eq_separated (U : ℝ → ℝ) :
    zonalStreamFun U = separatedStreamFun (fun _ ↦ 0) U 0 (fun _ ↦ 0) := by
  ext q; simp

/-- Every pure $C^3$ zonal background flow `p(t, x, y, z) = U(z) y` is an exact global solution of
the (3 + 1)-dimensional Charney–Obukhov equation for every `β`. -/
theorem isCharneyObukhovSolOn_zonalStreamFun (β : ℝ) {U : ℝ → ℝ} (hU : ContDiff ℝ 3 U) :
    IsCharneyObukhovSolOn β Set.univ (zonalStreamFun U) := by
  have hF0 : IsPlanarHelmholtzOn 0 ⊤ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := by
    refine ⟨contDiffOn_const, fun w _ ↦ ?_⟩
    simp [TauCeti.coordinateDeriv_const]
  rw [zonalStreamFun_eq_separated]
  exact isCharneyObukhovSolOn_univ_separatedStreamFun hF0 contDiff_const hU fun z ↦ by simp

/-- Every pure $C^2$ zonal background flow `p(t, x, y, z) = U(z) y` satisfies the nonlinear
rigid-lid and flat-bottom boundary conditions identically on every slab and time set. -/
theorem satisfiesCharneyObukhovBCOn_zonalStreamFun (H : ℝ) (I : Set ℝ)
    (Ωₕ : Set (EuclideanSpace ℝ (Fin 2))) {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) :
    SatisfiesCharneyObukhovBCOn H I Ωₕ (zonalStreamFun U) := by
  rw [zonalStreamFun_eq_separated]
  exact (satisfiesCharneyObukhovBCOn_univ_separatedStreamFun H contDiff_const
    contDiff_const hU 0 (by simp) (by simp)).mono (Set.subset_univ I) (Set.subset_univ Ωₕ)

/-- Exact evaluation of `charneyObukhovOp` on a pure separated wave or vortex
`p(t, x, y, z) = f(z) F(x - V t, y)` with zero background zonal flow (`U = 0`). -/
theorem charneyObukhovOp_separatedStreamFun_zero_zonal {β V lam : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn lam Ω F)
    {f : ℝ → ℝ} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 3 f (w 2))
    (hw : (t, w) ∈ travelingWaveDomain V (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    charneyObukhovOp β (separatedStreamFun f 0 V F) t w =
      TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) *
        (-V * (deriv (deriv f) (w 2) - lam * f (w 2)) + β * f (w 2)) := by
  have hU0 := charneyObukhovOp_separatedStreamFun (β := β) (U := (0 : ℝ → ℝ)) hF hf
    contDiffAt_const hw
  rw [hU0]
  have hd0 : deriv (deriv (0 : ℝ → ℝ)) (w 2) = 0 := by simp
  rw [hd0]
  simp only [Pi.zero_apply]
  ring

private lemma contDiffAt_vert_of_separated_zero_zonal {V lam : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn lam Ω F)
    {f : ℝ → ℝ} {q : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hp : ContDiffAt ℝ 3 (separatedStreamFun f 0 V F) q)
    (hq_dom : (q.1, q.2) ∈ travelingWaveDomain V (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hFx : TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) ≠ 0) :
    ContDiffAt ℝ 3 f (q.2 2) := by
  set y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]
  have hFd : DifferentiableAt ℝ F y₀ :=
    (hF.1.contDiffAt (Ω.isOpen.mem_nhds hq_dom)).differentiableAt (by norm_num)
  have hfreq : ∃ᶠ δ in 𝓝 (0 : ℝ), F (y₀ + δ • EuclideanSpace.single (0 : Fin 2) 1) ≠ 0 := by
    intro hnot
    have hev : (fun δ : ℝ ↦ F (y₀ + δ • EuclideanSpace.single (0 : Fin 2) 1)) =ᶠ[𝓝 0] 0 :=
      hnot.mono fun _ h ↦ by simpa using h
    have hcurve : HasDerivAt (fun δ : ℝ ↦ y₀ + δ • EuclideanSpace.single (0 : Fin 2) 1)
        (EuclideanSpace.single (0 : Fin 2) 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add y₀
    have hFd' : HasFDerivAt F (fderiv ℝ F y₀)
        (y₀ + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1) := by
      simpa using hFd.hasFDerivAt
    have hd : HasDerivAt (fun δ : ℝ ↦ F (y₀ + δ • EuclideanSpace.single (0 : Fin 2) 1))
        (TauCeti.coordinateDeriv [0] F y₀) 0 := by
      simpa only [Function.comp_def, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
        using hFd'.comp_hasDerivAt 0 hcurve
    have h0 : TauCeti.coordinateDeriv [0] F y₀ = 0 := by
      rw [← hd.deriv, hev.deriv_eq]
      simp
    exact hFx h0
  have hev_cd : ∀ᶠ δ in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 (separatedStreamFun f 0 V F)
      (q.1, q.2 + δ • EuclideanSpace.single (0 : Fin 3) 1) := by
    have hcont : Continuous (fun δ : ℝ ↦ (q.1, q.2 + δ • EuclideanSpace.single (0 : Fin 3) 1)) :=
      continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
    have hq0 : (q.1, q.2 + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1) = q := by simp
    exact hcont.continuousAt.eventually
      (by simpa only [hq0] using hp.eventually (by norm_num : (3 : ℕ∞ω) ≠ ∞))
  obtain ⟨δ, hδ_cd, hδ_ne⟩ := (hev_cd.and_frequently hfreq).exists
  let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ (q.1, q.2 + δ • EuclideanSpace.single (0 : Fin 3) 1 +
      (z - q.2 2) • EuclideanSpace.single (2 : Fin 3) 1)
  have hγ_cd : ContDiff ℝ 3 γ :=
    contDiff_const.prodMk
      (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const))
  have hγ_at : γ (q.2 2) = (q.1, q.2 + δ • EuclideanSpace.single (0 : Fin 3) 1) := by
    simp [γ]
  have hcomp : ContDiffAt ℝ 3 (fun z ↦ (separatedStreamFun f 0 V F) (γ z)) (q.2 2) :=
    (hγ_at ▸ hδ_cd).comp (q.2 2) hγ_cd.contDiffAt
  have hval : (fun z ↦ (separatedStreamFun f 0 V F) (γ z)) =
      fun z ↦ f z * F (y₀ + δ • EuclideanSpace.single (0 : Fin 2) 1) := by
    ext z
    have h2 : (γ z).2 2 = z := by simp [γ]
    have h01 : WithLp.toLp 2 ![(γ z).2 0 - V * (γ z).1, (γ z).2 1] =
        y₀ + δ • EuclideanSpace.single (0 : Fin 2) 1 := by
      ext i; fin_cases i
      · simp [γ, y₀]; ring
      · simp [γ, y₀]
    simp [separatedStreamFun_apply, h2, h01]
  rw [hval] at hcomp
  have hf_eq : f = fun z ↦ (f z * F (y₀ + δ • EuclideanSpace.single (0 : Fin 2) 1)) *
      (F (y₀ + δ • EuclideanSpace.single (0 : Fin 2) 1))⁻¹ := by
    ext z
    field_simp [hδ_ne]
  rw [hf_eq]
  exact hcomp.mul contDiffAt_const

/-- A pure separated wave or vortex `f(z) F(x - V t, y)` without zonal background flow (`U = 0`)
cannot solve the Charney–Obukhov equation on any set `U` containing a point where `∂₀ F ≠ 0` and
`-V (f'' - lam f) + β f ≠ 0`. -/
theorem not_isCharneyObukhovSolOn_separatedStreamFun_zero_zonal {β V lam : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn lam Ω F)
    {f : ℝ → ℝ} {U : Set (ℝ × EuclideanSpace ℝ (Fin 3))} {q : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hqU : q ∈ U)
    (hq_dom : (q.1, q.2) ∈ travelingWaveDomain V (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hFx : TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) ≠ 0)
    (hode : -V * (deriv (deriv f) (q.2 2) - lam * f (q.2 2)) + β * f (q.2 2) ≠ 0) :
    ¬ IsCharneyObukhovSolOn β U (separatedStreamFun f 0 V F) := by
  intro hsol
  have hf : ContDiffAt ℝ 3 f (q.2 2) :=
    contDiffAt_vert_of_separated_zero_zonal hF (hsol.contDiffAt hqU) hq_dom hFx
  have hop := hsol.charneyObukhovOp_eq_zero hqU
  rw [charneyObukhovOp_separatedStreamFun_zero_zonal hF hf hq_dom] at hop
  exact mul_ne_zero hFx hode hop

/-- Two-mode linear superposition of planar Helmholtz modes at fixed background flow `U`, vertical
profile `f`, wave speed `V`, and Helmholtz eigenvalue `lam`. -/
theorem isCharneyObukhovSolOn_separatedStreamFun_superposition {β V lam : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F₁ F₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF₁ : IsPlanarHelmholtzOn lam Ω F₁) (hF₂ : IsPlanarHelmholtzOn lam Ω F₂)
    (a₁ a₂ : ℝ) {f U : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hU : ContDiff ℝ 3 U)
    (hode : ∀ z : ℝ,
      -(V + U z) * (deriv (deriv f) z - lam * f z) + f z * (deriv (deriv U) z + β) = 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V Ω)
      (separatedStreamFun f U V (a₁ • F₁ + a₂ • F₂)) :=
  isCharneyObukhovSolOn_separatedStreamFun ((hF₁.smul a₁).add (hF₂.smul a₂)) hf hU hode

/-- Finite-sum linear superposition of separated planar Helmholtz modes at fixed background flow
`U`, vertical profile `f`, wave speed `V`, and Helmholtz eigenvalue `lam`. -/
theorem isCharneyObukhovSolOn_separatedStreamFun_sum {ι : Type*} {β V lam : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {s : Finset ι} {a : ι → ℝ} {F : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ∀ i ∈ s, IsPlanarHelmholtzOn lam Ω (F i))
    {f U : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hU : ContDiff ℝ 3 U)
    (hode : ∀ z : ℝ,
      -(V + U z) * (deriv (deriv f) z - lam * f z) + f z * (deriv (deriv U) z + β) = 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V Ω)
      (separatedStreamFun f U V (∑ i ∈ s, a i • F i)) :=
  isCharneyObukhovSolOn_separatedStreamFun
    (IsPlanarHelmholtzOn.sum fun i hi ↦ (hF i hi).smul (a i)) hf hU hode

/-- Finite-sum linear superposition of separated planar Helmholtz modes preserves the nonlinear
flat-bottom (`z = 0`) and rigid-lid (`z = H`) boundary conditions whenever `(f, U)` satisfies the
Wronskian conditions at `z = 0` and `z = H`. -/
theorem satisfiesCharneyObukhovBCOn_separatedStreamFun_sum {ι : Type*} {H V : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {s : Finset ι} {a : ι → ℝ} {F : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ∀ i ∈ s, ContDiffOn ℝ 2 (F i) Ω)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 2 U)
    (h0 : f 0 * deriv U 0 - deriv f 0 * (V + U 0) = 0)
    (hH : f H * deriv U H - deriv f H * (V + U H) = 0) :
    SatisfiesCharneyObukhovBCOn H I Ωₕ (separatedStreamFun f U V (∑ i ∈ s, a i • F i)) := by
  have hsum : ContDiffOn ℝ 2 (∑ i ∈ s, a i • F i) Ω :=
    Finset.sum_induction (fun i ↦ a i • F i) (fun G ↦ ContDiffOn ℝ 2 G Ω)
      (fun _ _ ha hb ↦ ha.add hb) contDiffOn_const fun i hi ↦
      contDiffOn_const.smul (hF i hi)
  exact satisfiesCharneyObukhovBCOn_separatedStreamFun hsum hdom hf hU h0 hH

end ZonalAndSuperposition

end Papers.arxiv_2305_11893
