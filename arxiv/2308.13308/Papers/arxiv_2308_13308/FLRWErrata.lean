module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Savvopoulos, Panayiotis Stavrinos,
   "Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime",
   arXiv:2308.13308 (v1), https://arxiv.org/abs/2308.13308, DOI:
   https://doi.org/10.1103/PhysRevD.108.044048. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13308.Defs
public import Papers.arxiv_2308_13308.AdaptedCalculus
public import Papers.arxiv_2308_13308.RicciCurvature
public import Papers.arxiv_2308_13308.FieldEquations
public import Papers.arxiv_2308_13308.FLRWBase
public import Papers.arxiv_2308_13308.FLRWRicci
public import Papers.arxiv_2308_13308.FLRWConformalRicci
public import Papers.arxiv_2308_13308.Cosmology
public import Papers.arxiv_2308_13308.CosmologyPaperEqs
public import Papers.arxiv_2308_13308.CosmologyLinear

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 5 Errata Counterexamples for FLRW Anisotropic Conformal Cosmology

Formalizes explicit, non-degenerate counterexamples under standard Lean axioms demonstrating the
Section 5 mathematical discrepancies in `arXiv:2308.13308v1` (`apssamp.tex`, lines 457--590),
jointly verifying all standing FLRW chart, `C²` smoothness, symmetry, nondegeneracy, and
integrable-`N` hypotheses on `flrwBaseMetric Real.exp κ`:

* `sec5_eq457_465_L00_M00_counterexample`: `𝓛_{00}` (`κ = 0` and `κ = 1`), `R_{00}`, and `M_{00}`
  in Eqs. (457) and (464)--(465).
* `sec5_eq466_470_L11_L22_L33_counterexample`: `𝓛_{11}`, `𝓛_{22}` (including `-cot θ δ_3 f` vs
  `-cot θ δ_2 f`), and `𝓛_{33}` in Eqs. (466), (468), and (470).
* `sec5_eq458_471_R11_33_M11_33_counterexample`: `R_{11..33}` and `M_{11..33}` in Eqs. (458)--(460),
  (467), (469), and (471).
* `sec5_eq477_478_S00_S11_counterexample`: `S_{00}` (cubic `(∂̄_3 f)^3` typo and omitted
  `-(3/2) ∂̄_{00} f`) and `S_{11}` (omitted `-(3/2) ∂̄_{11} f`) in Eqs. (477)--(478).
* `sec5_eq479_482_S22_S33_counterexample`: `S_{22}` and `S_{33}` in Eqs. (479)--(482).
* `sec5_eq483_S_offdiag_counterexample`: off-diagonal `S_{01}` in Eq. (483).
* `sec5_eq488_497_scalars_counterexample`: scalars `R`, `S`, `ℛ`, and `S̃` sign flip between
  Eqs. (283) and (497) in Eqs. (488)--(497).
* `sec5_line544_546_isotropic_counterexample`: isotropic `f(x, y⁰) = y⁰ + (y⁰)²` counterexample
  to line 544 (`S_{00} = 0`, `S_{ij}`) and Eq. (546) under an exact `SatisfiesBundleFieldEqs`
  fluid solution.
* `sec5_line579_590_linear_counterexample`: linear conformal factor `f(x, y) = t + y⁰` sign error
  in line 579 (`X = -3 β H`) and discrepancies between `paperFRW_{rhoDE,pDE}`, Eqs. (588)--(590),
  and `{rhoDE,pDE}_true`.

## Source correspondence

* `apssamp.tex` (Section 5 `\label{secFRW}`, Eqs. (457)--(497), lines 544--546, and lines
  577--590).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology
open scoped ContDiff

/-! ### Private Calculus and Chart Helpers -/

section PrivateHelpers

private abbrev Vec4 := EuclideanSpace ℝ (Fin 4)
private abbrev Prod4 := Vec4 × Vec4

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private lemma contDiffAt_coord1 (i : Fin 4) (p : Prod4) :
    ContDiffAt ℝ 2 (fun q : Prod4 ↦ q.1 i) p :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ Vec4 Vec4)).contDiff.contDiffAt

private lemma contDiffAt_coord2 (a : Fin 4) (p : Prod4) :
    ContDiffAt ℝ 2 (fun q : Prod4 ↦ q.2 a) p :=
  ((EuclideanSpace.proj (𝕜 := ℝ) a).comp (ContinuousLinearMap.snd ℝ Vec4 Vec4)).contDiff.contDiffAt

private lemma adaptedDeriv2_zero (f : Prod4 → ℝ) (mu nu : Fin 4) (p : Prod4) :
    adaptedDeriv (fun _ _ _ ↦ 0)
        (fun q ↦ adaptedDeriv (fun _ _ _ ↦ 0) f mu q) nu p =
      horizPartial (horizPartial f mu) nu p := by
  rw [adaptedDeriv_zero]; congr 1; ext q; exact adaptedDeriv_zero f mu q

private lemma horizPartial_coord1 (i mu : Fin 4) (q : Prod4) :
    horizPartial (fun r : Prod4 ↦ r.1 i) mu q = if mu = i then 1 else 0 := by
  let pi : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  rw [horizPartial_apply]
  change fderiv ℝ pi q.1 (EuclideanSpace.single mu 1) = _
  rw [pi.hasFDerivAt.fderiv]
  simp [pi, EuclideanSpace.proj, PiLp.single_apply, eq_comm]

private lemma horizPartial2_coord1 (i mu nu : Fin 4) (q : Prod4) :
    horizPartial (horizPartial (fun r : Prod4 ↦ r.1 i) mu) nu q = 0 := by
  have hfun : (fun z ↦ horizPartial (fun r : Prod4 ↦ r.1 i) mu (z, q.2)) =
      fun _ ↦ if mu = i then 1 else 0 := funext fun z ↦ horizPartial_coord1 i mu (z, q.2)
  rw [horizPartial_apply, hfun, fderiv_const_apply]; rfl

private lemma horizPartial_coord1_sq (i mu : Fin 4) (q : Prod4) :
    horizPartial (fun r : Prod4 ↦ r.1 i ^ 2) mu q = if mu = i then 2 * q.1 i else 0 := by
  let pi : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * q.1 i) (pi q.1) := by
    convert hasDerivAt_pow 2 (pi q.1) using 1; simp [pi, EuclideanSpace.proj]
  have hfd : HasFDerivAt (fun z : Vec4 ↦ z i ^ 2) ((2 * q.1 i) • pi) q.1 :=
    hd.comp_hasFDerivAt q.1 pi.hasFDerivAt
  rw [horizPartial_apply]
  change fderiv ℝ (fun z : Vec4 ↦ z i ^ 2) q.1 (EuclideanSpace.single mu 1) = _
  rw [hfd.fderiv]; simp [pi, EuclideanSpace.proj, PiLp.single_apply, eq_comm]

private lemma horizPartial2_coord1_sq (i mu nu : Fin 4) (q : Prod4) :
    horizPartial (horizPartial (fun r : Prod4 ↦ r.1 i ^ 2) mu) nu q =
      if mu = i ∧ nu = i then 2 else 0 := by
  let pi : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hfun : (fun z ↦ horizPartial (fun r : Prod4 ↦ r.1 i ^ 2) mu (z, q.2)) =
      fun z ↦ (if mu = i then (2 : ℝ) else 0) * pi z := by
    ext z; rw [horizPartial_coord1_sq]; split_ifs <;> simp [pi, EuclideanSpace.proj]
  have hfd : HasFDerivAt (fun z : Vec4 ↦ (if mu = i then (2 : ℝ) else 0) * pi z)
      ((if mu = i then (2 : ℝ) else 0) • pi) q.1 := pi.hasFDerivAt.const_mul _
  rw [horizPartial_apply, hfun, hfd.fderiv]
  simp only [smul_apply, smul_eq_mul, pi, EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply]
  by_cases h1 : mu = i
  · by_cases h2 : nu = i <;> [simp [h1, h2]; simp [h1, h2, Ne.symm h2]]
  · simp [h1]

private lemma vertPartial_const_mul_coord2 (c : ℝ) (a b : Fin 4) (q : Prod4) :
    vertPartial (fun r : Prod4 ↦ c * r.2 a) b q = if b = a then c else 0 := by
  let pa : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) a
  have hfd : HasFDerivAt (fun w : Vec4 ↦ c * pa w) (c • pa) q.2 := pa.hasFDerivAt.const_mul c
  rw [vertPartial_apply]
  change fderiv ℝ (fun w : Vec4 ↦ c * pa w) q.2 (EuclideanSpace.single b 1) = _
  rw [hfd.fderiv]; simp [pa, EuclideanSpace.proj, PiLp.single_apply, eq_comm]

private lemma vertPartial2_const_mul_coord2 (c : ℝ) (a b d : Fin 4) (q : Prod4) :
    vertPartial (vertPartial (fun r : Prod4 ↦ c * r.2 a) b) d q = 0 := by
  have hfun : (fun w ↦ vertPartial (fun r : Prod4 ↦ c * r.2 a) b (q.1, w)) =
      fun _ ↦ if b = a then c else 0 :=
    funext fun w ↦ vertPartial_const_mul_coord2 c a b (q.1, w)
  rw [vertPartial_apply, hfun, fderiv_const_apply]; rfl

private lemma vertPartial_coord2_sq (a b : Fin 4) (q : Prod4) :
    vertPartial (fun r : Prod4 ↦ r.2 a ^ 2) b q = if b = a then 2 * q.2 a else 0 := by
  let pa : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) a
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * q.2 a) (pa q.2) := by
    convert hasDerivAt_pow 2 (pa q.2) using 1; simp [pa, EuclideanSpace.proj]
  have hfd : HasFDerivAt (fun w : Vec4 ↦ w a ^ 2) ((2 * q.2 a) • pa) q.2 :=
    hd.comp_hasFDerivAt q.2 pa.hasFDerivAt
  rw [vertPartial_apply]
  change fderiv ℝ (fun w : Vec4 ↦ w a ^ 2) q.2 (EuclideanSpace.single b 1) = _
  rw [hfd.fderiv]; simp [pa, EuclideanSpace.proj, PiLp.single_apply, eq_comm]

private lemma vertPartial2_coord2_sq (a b d : Fin 4) (q : Prod4) :
    vertPartial (vertPartial (fun r : Prod4 ↦ r.2 a ^ 2) b) d q =
      if b = a ∧ d = a then 2 else 0 := by
  let pa : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) a
  have hfun : (fun w ↦ vertPartial (fun r : Prod4 ↦ r.2 a ^ 2) b (q.1, w)) =
      fun w ↦ (if b = a then (2 : ℝ) else 0) * pa w := by
    ext w; rw [vertPartial_coord2_sq]; split_ifs <;> simp [pa, EuclideanSpace.proj]
  have hfd : HasFDerivAt (fun w : Vec4 ↦ (if b = a then (2 : ℝ) else 0) * pa w)
      ((if b = a then (2 : ℝ) else 0) • pa) q.2 := pa.hasFDerivAt.const_mul _
  rw [vertPartial_apply, hfun, hfd.fderiv]
  simp only [smul_apply, smul_eq_mul, pa, EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply]
  by_cases h1 : b = a
  · by_cases h2 : d = a <;> [simp [h1, h2]; simp [h1, h2, Ne.symm h2]]
  · simp [h1]

private lemma vertPartial_y0_mul_y1 (b : Fin 4) (q : Prod4) :
    vertPartial (fun r : Prod4 ↦ r.2 0 * r.2 1) b q =
      (if b = 0 then q.2 1 else 0) + (if b = 1 then q.2 0 else 0) := by
  let p0 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hfd : HasFDerivAt (fun w : Vec4 ↦ p0 w * p1 w) (p0 q.2 • p1 + p1 q.2 • p0) q.2 :=
    p0.hasFDerivAt.mul p1.hasFDerivAt
  rw [vertPartial_apply]
  change fderiv ℝ (fun w : Vec4 ↦ p0 w * p1 w) q.2 (EuclideanSpace.single b 1) = _
  rw [hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, p0, p1, EuclideanSpace.proj,
    PiLp.proj_apply, PiLp.single_apply]
  fin_cases b <;> norm_num [add_comm]

private lemma vertPartial2_y0_mul_y1 (b d : Fin 4) (q : Prod4) :
    vertPartial (vertPartial (fun r : Prod4 ↦ r.2 0 * r.2 1) b) d q =
      if (b = 0 ∧ d = 1) ∨ (b = 1 ∧ d = 0) then 1 else 0 := by
  let p0 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hfun : (fun w ↦ vertPartial (fun r : Prod4 ↦ r.2 0 * r.2 1) b (q.1, w)) =
      fun w ↦ (if b = 0 then (1 : ℝ) else 0) * p1 w +
        (if b = 1 then (1 : ℝ) else 0) * p0 w := by
    ext w; rw [vertPartial_y0_mul_y1]; split_ifs <;> simp [p0, p1, EuclideanSpace.proj]
  have hfd : HasFDerivAt
      (fun w : Vec4 ↦ (if b = 0 then (1 : ℝ) else 0) * p1 w +
        (if b = 1 then (1 : ℝ) else 0) * p0 w)
      ((if b = 0 then (1 : ℝ) else 0) • p1 + (if b = 1 then (1 : ℝ) else 0) • p0) q.2 :=
    (p1.hasFDerivAt.const_mul _).add (p0.hasFDerivAt.const_mul _)
  rw [vertPartial_apply, hfun, hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, p0, p1, EuclideanSpace.proj,
    PiLp.proj_apply, PiLp.single_apply]
  fin_cases b <;> fin_cases d <;> norm_num

private lemma horizPartial_x0sq_add_y0sq (mu : Fin 4) (q : Prod4) :
    horizPartial (fun r : Prod4 ↦ r.1 0 ^ 2 + r.2 0 ^ 2) mu q =
      if mu = 0 then 2 * q.1 0 else 0 := by
  have h := horizPartial_coord1_sq 0 mu q
  rw [horizPartial_apply] at h ⊢
  change fderiv ℝ (fun z : Vec4 ↦ z 0 ^ 2 + q.2 0 ^ 2) q.1 (EuclideanSpace.single mu 1) = _
  rw [fderiv_add_const]; exact h

private lemma horizPartial2_x0sq_add_y0sq (mu nu : Fin 4) (q : Prod4) :
    horizPartial (horizPartial (fun r : Prod4 ↦ r.1 0 ^ 2 + r.2 0 ^ 2) mu) nu q =
      if mu = 0 ∧ nu = 0 then 2 else 0 := by
  have hfun : (fun z ↦ horizPartial (fun r : Prod4 ↦ r.1 0 ^ 2 + r.2 0 ^ 2) mu (z, q.2)) =
      fun z ↦ horizPartial (fun r : Prod4 ↦ r.1 0 ^ 2) mu (z, q.2) :=
    funext fun z ↦ by rw [horizPartial_x0sq_add_y0sq, horizPartial_coord1_sq]
  have h := horizPartial2_coord1_sq 0 mu nu q
  rw [horizPartial_apply] at h ⊢; rw [hfun]; exact h

private lemma vertPartial_x0sq_add_y0sq (b : Fin 4) (q : Prod4) :
    vertPartial (fun r : Prod4 ↦ r.1 0 ^ 2 + r.2 0 ^ 2) b q =
      if b = 0 then 2 * q.2 0 else 0 := by
  have h := vertPartial_coord2_sq 0 b q
  rw [vertPartial_apply] at h ⊢
  change fderiv ℝ (fun w : Vec4 ↦ q.1 0 ^ 2 + w 0 ^ 2) q.2 (EuclideanSpace.single b 1) = _
  rw [fderiv_const_add]; exact h

private lemma vertPartial2_x0sq_add_y0sq (b d : Fin 4) (q : Prod4) :
    vertPartial (vertPartial (fun r : Prod4 ↦ r.1 0 ^ 2 + r.2 0 ^ 2) b) d q =
      if b = 0 ∧ d = 0 then 2 else 0 := by
  have hfun : (fun w ↦ vertPartial (fun r : Prod4 ↦ r.1 0 ^ 2 + r.2 0 ^ 2) b (q.1, w)) =
      fun w ↦ vertPartial (fun r : Prod4 ↦ r.2 0 ^ 2) b (q.1, w) :=
    funext fun w ↦ by rw [vertPartial_x0sq_add_y0sq, vertPartial_coord2_sq]
  have h := vertPartial2_coord2_sq 0 b d q
  rw [vertPartial_apply] at h ⊢; rw [hfun]; exact h

private lemma vertPartial_y0_add_y0sq (b : Fin 4) (q : Prod4) :
    vertPartial (fun r : Prod4 ↦ r.2 0 + r.2 0 ^ 2) b q =
      if b = 0 then 1 + 2 * q.2 0 else 0 := by
  let p0 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hsq : HasFDerivAt (fun w : Vec4 ↦ w 0 ^ 2) ((2 * q.2 0) • p0) q.2 := by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * q.2 0) (p0 q.2) := by
      convert hasDerivAt_pow 2 (p0 q.2) using 1; simp [p0, EuclideanSpace.proj]
    exact hd.comp_hasFDerivAt q.2 p0.hasFDerivAt
  have hfd : HasFDerivAt (fun w : Vec4 ↦ p0 w + w 0 ^ 2) (p0 + (2 * q.2 0) • p0) q.2 :=
    p0.hasFDerivAt.add hsq
  rw [vertPartial_apply]
  change fderiv ℝ (fun w : Vec4 ↦ p0 w + w 0 ^ 2) q.2 (EuclideanSpace.single b 1) = _
  rw [hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, p0, EuclideanSpace.proj,
    PiLp.proj_apply, PiLp.single_apply]
  fin_cases b <;> norm_num

private lemma vertPartial2_y0_add_y0sq (b d : Fin 4) (q : Prod4) :
    vertPartial (vertPartial (fun r : Prod4 ↦ r.2 0 + r.2 0 ^ 2) b) d q =
      if b = 0 ∧ d = 0 then 2 else 0 := by
  let p0 : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hfun : (fun w ↦ vertPartial (fun r : Prod4 ↦ r.2 0 + r.2 0 ^ 2) b (q.1, w)) =
      fun w ↦ (if b = 0 then (1 : ℝ) else 0) + (if b = 0 then (2 : ℝ) else 0) * p0 w := by
    ext w; rw [vertPartial_y0_add_y0sq]; split_ifs <;> simp [p0, EuclideanSpace.proj]
  have hfd : HasFDerivAt
      (fun w : Vec4 ↦ (if b = 0 then (1 : ℝ) else 0) +
        (if b = 0 then (2 : ℝ) else 0) * p0 w)
      ((if b = 0 then (2 : ℝ) else 0) • p0) q.2 := (p0.hasFDerivAt.const_mul _).const_add _
  rw [vertPartial_apply, hfun, hfd.fderiv]
  simp only [smul_apply, smul_eq_mul, p0, EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply]
  by_cases hb : b = 0
  · by_cases hd : d = 0 <;> [simp [hb, hd]; simp [hb, hd, Ne.symm hd]]
  · simp [hb]

private lemma flrw_exp_standing {κ : ℝ} {x : Vec4}
    (hk : 1 - κ * x 1 ^ 2 ≠ 0) (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    ContDiffAt ℝ 2 Real.exp (x 0) ∧ DifferentiableAt ℝ Real.exp (x 0) ∧
      Real.exp (x 0) ≠ 0 ∧ ContDiffAt ℝ 2 (flrwBaseMetric Real.exp κ) x ∧
      (flrwBaseMetric Real.exp κ x).toBilinForm.IsSymm ∧
      (flrwBaseMetric Real.exp κ x).toBilinForm.Nondegenerate :=
  ⟨Real.contDiff_exp.contDiffAt, Real.differentiable_exp.differentiableAt, Real.exp_ne_zero _,
    contDiffAt_flrwBaseMetric Real.contDiff_exp.contDiffAt hk,
    flrwBaseMetric_isSymm Real.exp κ x,
    flrwBaseMetric_nondegenerate (Real.exp_ne_zero _) hk hr hsin⟩

private lemma flrw_p0_standing (p₀ : Prod4) (N : Prod4 → Fin 4 → Fin 4 → ℝ)
    (hp₀ : p₀ = (WithLp.toLp 2 ![0, 1, Real.pi / 2, 0], 0)) (hN : N = fun _ _ _ ↦ 0) :
    (p₀.1 0 = 0 ∧ p₀.1 1 = 1 ∧ p₀.1 2 = Real.pi / 2 ∧ p₀.1 3 = 0) ∧
      (1 - (0 : ℝ) * p₀.1 1 ^ 2 ≠ 0 ∧ p₀.1 1 ≠ 0 ∧ Real.sin (p₀.1 2) ≠ 0) ∧
      ContDiffAt ℝ 2 Real.exp (p₀.1 0) ∧ DifferentiableAt ℝ Real.exp (p₀.1 0) ∧
      Real.exp (p₀.1 0) ≠ 0 ∧ ContDiffAt ℝ 2 (flrwBaseMetric Real.exp 0) p₀.1 ∧
      (flrwBaseMetric Real.exp 0 p₀.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric Real.exp 0 p₀.1).toBilinForm.Nondegenerate ∧
      IsIntegrableNonlinearConn N ∧ (∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p₀) := by
  subst hp₀ hN
  let x : Vec4 := WithLp.toLp 2 ![0, 1, Real.pi / 2, 0]
  have hx₀ : (x, (0 : Vec4)).1 0 = 0 ∧ (x, (0 : Vec4)).1 1 = 1 ∧
      (x, (0 : Vec4)).1 2 = Real.pi / 2 ∧ (x, (0 : Vec4)).1 3 = 0 := by simp [x]
  have hk₀ : 1 - (0 : ℝ) * (x, (0 : Vec4)).1 1 ^ 2 ≠ 0 := by norm_num
  have hr₀ : (x, (0 : Vec4)).1 1 ≠ 0 := by rw [hx₀.2.1]; norm_num
  have hsin₀ : Real.sin ((x, (0 : Vec4)).1 2) ≠ 0 := by
    rw [hx₀.2.2.1, Real.sin_pi_div_two]; norm_num
  obtain ⟨ha2, hdiff, ha, hbm, hsymm, hnd⟩ := flrw_exp_standing hk₀ hr₀ hsin₀
  exact ⟨hx₀, ⟨hk₀, hr₀, hsin₀⟩, ha2, hdiff, ha, hbm, hsymm, hnd,
    isIntegrableNonlinearConn_zero, fun _ _ ↦ differentiableAt_const _⟩

end PrivateHelpers

/-! ### Section 5 Errata Counterexamples (`apssamp.tex` lines 457--590) -/

section Section5Counterexamples

/-- Counterexample to Section 5 Eqs. (457) and (464)--(465) of `apssamp.tex` (`𝓛_{00}`, `R_{00}`,
and `M_{00}`): with `a = Real.exp` and `N = 0`, all FLRW chart, `C²`, symmetry, nondegeneracy, and
integrability assumptions hold, while:
* at `κ = 0`, `p₀ = ((0, 1, π/2, 0), 0)`, and `f(x, y) = (x 0)²`,
  `repairedRicciL ... 0 0 = -6 ≠ 0 = paperFRW_L00 ...` and
  `horizRicci ... 0 0 = -6 ≠ -3 = paperFRW_R00 ...`;
* at `κ = 1`, `p₁ = ((0, 1/2, π/2, 0), 0)`, and `f₁(x, y) = x 1`,
  `repairedRicciL ... 0 0 = 5/2 ≠ 7/2 = paperFRW_L00 ...`;
* at `κ = 0`, `p₀`, and `f₂(x, y) = x 0`,
  `repairedRicciM ... 0 0 = 0 ≠ 2 = paperFRW_M00 ...`. -/
theorem sec5_eq457_465_L00_M00_counterexample :
    let a : ℝ → ℝ := Real.exp
    let N := fun (_ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (_ _ : Fin 4) ↦ (0 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 2, 0]
    let p₀ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (x₀, 0)
    let x₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1 / 2, Real.pi / 2, 0]
    let p₁ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (x₁, 0)
    let f := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (q.1 0) ^ 2
    let f₁ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ q.1 1
    let f₂ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ q.1 0
    ContDiffAt ℝ 2 a (p₀.1 0) ∧ a (p₀.1 0) ≠ 0 ∧ 1 - (0 : ℝ) * p₀.1 1 ^ 2 ≠ 0 ∧ p₀.1 1 ≠ 0 ∧
      Real.sin (p₀.1 2) ≠ 0 ∧ ContDiffAt ℝ 2 (flrwBaseMetric a 0) p₀.1 ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.Nondegenerate ∧ IsIntegrableNonlinearConn N ∧
      (∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p₀) ∧ ContDiffAt ℝ 2 f p₀ ∧
      repairedRicciL (flrwBaseMetric a 0) N f p₀ 0 0 = -6 ∧
      paperFRW_L00 a 0 N f p₀ = 0 ∧
      repairedRicciL (flrwBaseMetric a 0) N f p₀ 0 0 ≠ paperFRW_L00 a 0 N f p₀ ∧
      horizRicci (flrwBaseMetric a 0) N f p₀ 0 0 = -6 ∧
      paperFRW_R00 a 0 N f p₀ = -3 ∧
      horizRicci (flrwBaseMetric a 0) N f p₀ 0 0 ≠ paperFRW_R00 a 0 N f p₀ ∧
      ContDiffAt ℝ 2 a (p₁.1 0) ∧ a (p₁.1 0) ≠ 0 ∧ 1 - (1 : ℝ) * p₁.1 1 ^ 2 ≠ 0 ∧ p₁.1 1 ≠ 0 ∧
      Real.sin (p₁.1 2) ≠ 0 ∧ ContDiffAt ℝ 2 (flrwBaseMetric a 1) p₁.1 ∧
      (flrwBaseMetric a 1 p₁.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric a 1 p₁.1).toBilinForm.Nondegenerate ∧
      (∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p₁) ∧ ContDiffAt ℝ 2 f₁ p₁ ∧
      repairedRicciL (flrwBaseMetric a 1) N f₁ p₁ 0 0 = 5 / 2 ∧
      paperFRW_L00 a 1 N f₁ p₁ = 7 / 2 ∧
      repairedRicciL (flrwBaseMetric a 1) N f₁ p₁ 0 0 ≠ paperFRW_L00 a 1 N f₁ p₁ ∧
      ContDiffAt ℝ 2 f₂ p₀ ∧
      repairedRicciM (flrwBaseMetric a 0) N f₂ p₀ 0 0 = 0 ∧
      paperFRW_M00 a 0 N f₂ p₀ = 2 ∧
      repairedRicciM (flrwBaseMetric a 0) N f₂ p₀ 0 0 ≠ paperFRW_M00 a 0 N f₂ p₀ := by
  intro a N x₀ p₀ x₁ p₁ f f₁ f₂
  obtain ⟨hx₀, ⟨hk₀, hr₀, hsin₀⟩, ha2₀, hdiff₀, ha₀, hbm₀, hsymm₀, hnd₀, hN_int, hN_diff₀⟩ :=
    flrw_p0_standing p₀ N rfl rfl
  have hx₁ : p₁.1 0 = 0 ∧ p₁.1 1 = 1 / 2 ∧ p₁.1 2 = Real.pi / 2 := by simp [p₁, x₁]
  have hk₁ : 1 - (1 : ℝ) * p₁.1 1 ^ 2 ≠ 0 := by rw [hx₁.2.1]; norm_num
  have hr₁ : p₁.1 1 ≠ 0 := by rw [hx₁.2.1]; norm_num
  have hsin₁ : Real.sin (p₁.1 2) ≠ 0 := by rw [hx₁.2.2, Real.sin_pi_div_two]; norm_num
  obtain ⟨ha2₁, hdiff₁, ha₁, hbm₁, hsymm₁, hnd₁⟩ := flrw_exp_standing hk₁ hr₁ hsin₁
  have hN_diff₁ (c k : Fin 4) : DifferentiableAt ℝ (fun q ↦ N q c k) p₁ := differentiableAt_const _
  have hf_cd : ContDiffAt ℝ 2 f p₀ := (contDiffAt_coord1 0 p₀).pow 2
  have hf₁_cd : ContDiffAt ℝ 2 f₁ p₁ := contDiffAt_coord1 1 p₁
  have hf₂_cd : ContDiffAt ℝ 2 f₂ p₀ := contDiffAt_coord1 0 p₀
  have hf_d1 (mu : Fin 4) : adaptedDeriv N f mu p₀ = 0 := by
    dsimp only [N, f]; rw [adaptedDeriv_zero, horizPartial_coord1_sq]; simp [hx₀.1]
  have hf_d2 (mu nu : Fin 4) :
      adaptedDeriv N (fun q ↦ adaptedDeriv N f mu q) nu p₀ = if mu = 0 ∧ nu = 0 then 2 else 0 := by
    dsimp only [N, f]; rw [adaptedDeriv2_zero, horizPartial2_coord1_sq]
  have hf₁_d1 (mu : Fin 4) : adaptedDeriv N f₁ mu p₁ = if mu = 1 then 1 else 0 := by
    dsimp only [N, f₁]; rw [adaptedDeriv_zero, horizPartial_coord1]
  have hf₁_d2 (mu nu : Fin 4) :
      adaptedDeriv N (fun q ↦ adaptedDeriv N f₁ mu q) nu p₁ = 0 := by
    dsimp only [N, f₁]; rw [adaptedDeriv2_zero, horizPartial2_coord1]
  have hf₂_d1 (mu : Fin 4) : adaptedDeriv N f₂ mu p₀ = if mu = 0 then 1 else 0 := by
    dsimp only [N, f₂]; rw [adaptedDeriv_zero, horizPartial_coord1]
  have hL_true : repairedRicciL (flrwBaseMetric a 0) N f p₀ 0 0 = -6 := by
    dsimp only [a]
    rw [repairedRicciL_flrw_00 N hdiff₀ ha₀ hk₀ hr₀ hsin₀ hf_cd hN_diff₀,
      hf_d2 0 0, hf_d2 1 1, hf_d2 2 2, hf_d2 3 3, hf_d1 0, hf_d1 1, hf_d1 2]; norm_num
  have hL_pap : paperFRW_L00 a 0 N f p₀ = 0 := by
    rw [paperFRW_L00_def, hf_d2 0 0, hf_d2 1 1, hf_d2 2 2, hf_d2 3 3, hf_d1 0, hf_d1 1, hf_d1 2]
    norm_num
  have hR_true : horizRicci (flrwBaseMetric a 0) N f p₀ 0 0 = -6 := by
    dsimp only [a]; rw [horizRicci_flrw_00 N ha2₀ ha₀ hk₀ hr₀ hsin₀ hf_cd hN_diff₀]
    simp only [hf_d2, hf_d1, hx₀.1, hx₀.2.1, hx₀.2.2.1, Real.deriv_exp, Real.exp_zero,
      Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num
  have hR_pap : paperFRW_R00 a 0 N f p₀ = -3 := by
    rw [paperFRW_R00_def, hL_pap, paperFRW_M00_def, hf_d1 0, hf_d1 1, hf_d1 2, hf_d1 3]
    simp [a, hx₀.1]
  have hL₁_true : repairedRicciL (flrwBaseMetric a 1) N f₁ p₁ 0 0 = 5 / 2 := by
    dsimp only [a]
    rw [repairedRicciL_flrw_00 N hdiff₁ ha₁ hk₁ hr₁ hsin₁ hf₁_cd hN_diff₁,
      hf₁_d2 0 0, hf₁_d2 1 1, hf₁_d2 2 2, hf₁_d2 3 3, hf₁_d1 0, hf₁_d1 1, hf₁_d1 2]
    simp [hx₁.1, hx₁.2.1]; norm_num
  have hL₁_pap : paperFRW_L00 a 1 N f₁ p₁ = 7 / 2 := by
    rw [paperFRW_L00_def, hf₁_d2 0 0, hf₁_d2 1 1, hf₁_d2 2 2, hf₁_d2 3 3,
      hf₁_d1 0, hf₁_d1 1, hf₁_d1 2]; simp [a, hx₁.1, hx₁.2.1]; norm_num
  have hM_true : repairedRicciM (flrwBaseMetric a 0) N f₂ p₀ 0 0 = 0 := by
    dsimp only [a]
    rw [repairedRicciM_flrw_00 N f₂ ha₀ hk₀ hr₀ hsin₀, hf₂_d1 1, hf₂_d1 2, hf₂_d1 3]; norm_num
  have hM_pap : paperFRW_M00 a 0 N f₂ p₀ = 2 := by
    rw [paperFRW_M00_def, hf₂_d1 0, hf₂_d1 1, hf₂_d1 2, hf₂_d1 3]; norm_num
  refine ⟨ha2₀, ha₀, hk₀, hr₀, hsin₀, hbm₀, hsymm₀, hnd₀, hN_int, hN_diff₀, hf_cd,
    hL_true, hL_pap, by linarith, hR_true, hR_pap, by linarith,
    ha2₁, ha₁, hk₁, hr₁, hsin₁, hbm₁, hsymm₁, hnd₁, hN_diff₁, hf₁_cd,
    hL₁_true, hL₁_pap, by linarith, hf₂_cd, hM_true, hM_pap, by linarith⟩

/-- Counterexample to Section 5 Eqs. (466), (468), and (470) of `apssamp.tex` (`𝓛_{11}`,
`𝓛_{22}`, and `𝓛_{33}`): with `κ = 0`, `a = Real.exp`, and `N = 0`, all FLRW chart, `C²`,
symmetry, nondegeneracy, and integrability assumptions hold at `p₀ = ((0, 1, π/2, 0), 0)` and
`pθ = ((0, 1, π/4, 0), 0)`, while:
* for `f₁(x, y) = (x 1)²` at `p₀`, `repairedRicciL ... 1 1 = -10 ≠ -4 = paperFRW_L11 ...`;
* for `f₂(x, y) = x 2` at `pθ`, `repairedRicciL ... 2 2 = -1 ≠ 0 = paperFRW_L22 ...` (reflecting
  the `-cot θ δ_3 f` typo in Eq. (468));
* for `f₃(x, y) = (x 3)²` at `p₀`, `repairedRicciL ... 3 3 = -6 ≠ 0 = paperFRW_L33 ...`. -/
theorem sec5_eq466_470_L11_L22_L33_counterexample :
    let a : ℝ → ℝ := Real.exp
    let N := fun (_ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (_ _ : Fin 4) ↦ (0 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 2, 0]
    let p₀ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (x₀, 0)
    let xθ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 4, 0]
    let pθ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (xθ, 0)
    let f₁ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (q.1 1) ^ 2
    let f₂ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ q.1 2
    let f₃ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (q.1 3) ^ 2
    ContDiffAt ℝ 2 a (p₀.1 0) ∧ a (p₀.1 0) ≠ 0 ∧ 1 - (0 : ℝ) * p₀.1 1 ^ 2 ≠ 0 ∧ p₀.1 1 ≠ 0 ∧
      Real.sin (p₀.1 2) ≠ 0 ∧ ContDiffAt ℝ 2 (flrwBaseMetric a 0) p₀.1 ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 a (pθ.1 0) ∧ a (pθ.1 0) ≠ 0 ∧ 1 - (0 : ℝ) * pθ.1 1 ^ 2 ≠ 0 ∧ pθ.1 1 ≠ 0 ∧
      Real.sin (pθ.1 2) ≠ 0 ∧ Real.cos (pθ.1 2) / Real.sin (pθ.1 2) = 1 ∧
      ContDiffAt ℝ 2 (flrwBaseMetric a 0) pθ.1 ∧ (flrwBaseMetric a 0 pθ.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric a 0 pθ.1).toBilinForm.Nondegenerate ∧ IsIntegrableNonlinearConn N ∧
      (∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p₀) ∧
      (∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) pθ) ∧
      ContDiffAt ℝ 2 f₁ p₀ ∧ ContDiffAt ℝ 2 f₂ pθ ∧ ContDiffAt ℝ 2 f₃ p₀ ∧
      repairedRicciL (flrwBaseMetric a 0) N f₁ p₀ 1 1 = -10 ∧
      paperFRW_L11 a 0 N f₁ p₀ = -4 ∧
      repairedRicciL (flrwBaseMetric a 0) N f₁ p₀ 1 1 ≠ paperFRW_L11 a 0 N f₁ p₀ ∧
      repairedRicciL (flrwBaseMetric a 0) N f₂ pθ 2 2 = -1 ∧
      paperFRW_L22 a 0 N f₂ pθ = 0 ∧
      repairedRicciL (flrwBaseMetric a 0) N f₂ pθ 2 2 ≠ paperFRW_L22 a 0 N f₂ pθ ∧
      repairedRicciL (flrwBaseMetric a 0) N f₃ p₀ 3 3 = -6 ∧
      paperFRW_L33 a 0 N f₃ p₀ = 0 ∧
      repairedRicciL (flrwBaseMetric a 0) N f₃ p₀ 3 3 ≠ paperFRW_L33 a 0 N f₃ p₀ := by
  intro a N x₀ p₀ xθ pθ f₁ f₂ f₃
  obtain ⟨hx₀, ⟨hk₀, hr₀, hsin₀⟩, ha2₀, hdiff₀, ha₀, hbm₀, hsymm₀, hnd₀, hN_int, hN_diff₀⟩ :=
    flrw_p0_standing p₀ N rfl rfl
  have hxθ : pθ.1 0 = 0 ∧ pθ.1 1 = 1 ∧ pθ.1 2 = Real.pi / 4 := by simp [pθ, xθ]
  have hkθ : 1 - (0 : ℝ) * pθ.1 1 ^ 2 ≠ 0 := by norm_num
  have hrθ : pθ.1 1 ≠ 0 := by rw [hxθ.2.1]; norm_num
  have hsinθ_val : Real.sin (pθ.1 2) = Real.sqrt 2 / 2 := by rw [hxθ.2.2, Real.sin_pi_div_four]
  have hcosθ_val : Real.cos (pθ.1 2) = Real.sqrt 2 / 2 := by rw [hxθ.2.2, Real.cos_pi_div_four]
  have hsinθ : Real.sin (pθ.1 2) ≠ 0 := by rw [hsinθ_val]; positivity
  have hcotθ : Real.cos (pθ.1 2) / Real.sin (pθ.1 2) = 1 := by
    rw [hcosθ_val, hsinθ_val, div_self (by positivity)]
  obtain ⟨ha2θ, hdiffθ, haθ, hbmθ, hsymmθ, hndθ⟩ := flrw_exp_standing hkθ hrθ hsinθ
  have hN_diffθ (c k : Fin 4) : DifferentiableAt ℝ (fun q ↦ N q c k) pθ := differentiableAt_const _
  have hf₁_cd : ContDiffAt ℝ 2 f₁ p₀ := (contDiffAt_coord1 1 p₀).pow 2
  have hf₂_cd : ContDiffAt ℝ 2 f₂ pθ := contDiffAt_coord1 2 pθ
  have hf₃_cd : ContDiffAt ℝ 2 f₃ p₀ := (contDiffAt_coord1 3 p₀).pow 2
  have hf₁_d1 (mu : Fin 4) : adaptedDeriv N f₁ mu p₀ = if mu = 1 then 2 else 0 := by
    dsimp only [N, f₁]; rw [adaptedDeriv_zero, horizPartial_coord1_sq, hx₀.2.1]; simp
  have hf₁_d2 (mu nu : Fin 4) :
      adaptedDeriv N (fun q ↦ adaptedDeriv N f₁ mu q) nu p₀ = if mu = 1 ∧ nu = 1 then 2 else 0 :=
    by dsimp only [N, f₁]; rw [adaptedDeriv2_zero, horizPartial2_coord1_sq]
  have hf₂_d1 (mu : Fin 4) : adaptedDeriv N f₂ mu pθ = if mu = 2 then 1 else 0 := by
    dsimp only [N, f₂]; rw [adaptedDeriv_zero, horizPartial_coord1]
  have hf₂_d2 (mu nu : Fin 4) :
      adaptedDeriv N (fun q ↦ adaptedDeriv N f₂ mu q) nu pθ = 0 := by
    dsimp only [N, f₂]; rw [adaptedDeriv2_zero, horizPartial2_coord1]
  have hf₃_d1 (mu : Fin 4) : adaptedDeriv N f₃ mu p₀ = 0 := by
    dsimp only [N, f₃]; rw [adaptedDeriv_zero, horizPartial_coord1_sq, hx₀.2.2.2]; simp
  have hf₃_d2 (mu nu : Fin 4) :
      adaptedDeriv N (fun q ↦ adaptedDeriv N f₃ mu q) nu p₀ = if mu = 3 ∧ nu = 3 then 2 else 0 :=
    by dsimp only [N, f₃]; rw [adaptedDeriv2_zero, horizPartial2_coord1_sq]
  have hL1_true : repairedRicciL (flrwBaseMetric a 0) N f₁ p₀ 1 1 = -10 := by
    dsimp only [a]
    rw [repairedRicciL_flrw_11 N hdiff₀ ha₀ hk₀ hr₀ hsin₀ hf₁_cd hN_diff₀,
      hf₁_d2 0 0, hf₁_d2 1 1, hf₁_d2 2 2, hf₁_d2 3 3, hf₁_d1 0, hf₁_d1 1, hf₁_d1 2, hx₀.2.1]
    norm_num
  have hL1_pap : paperFRW_L11 a 0 N f₁ p₀ = -4 := by
    rw [paperFRW_L11_def, hf₁_d2 0 0, hf₁_d2 2 2, hf₁_d2 3 3,
      hf₁_d1 0, hf₁_d1 1, hf₁_d1 2, hx₀.2.1]; norm_num
  have hL2_true : repairedRicciL (flrwBaseMetric a 0) N f₂ pθ 2 2 = -1 := by
    dsimp only [a]
    rw [repairedRicciL_flrw_22 N hdiffθ haθ hkθ hrθ hsinθ hf₂_cd hN_diffθ,
      hf₂_d2 0 0, hf₂_d2 1 1, hf₂_d2 2 2, hf₂_d2 3 3, hf₂_d1 0, hf₂_d1 1, hf₂_d1 2, hcotθ]
    norm_num
  have hL2_pap : paperFRW_L22 a 0 N f₂ pθ = 0 := by
    rw [paperFRW_L22_def, hf₂_d2 0 0, hf₂_d2 1 1, hf₂_d2 3 3, hf₂_d1 0, hf₂_d1 1, hf₂_d1 3]
    norm_num
  have hL3_true : repairedRicciL (flrwBaseMetric a 0) N f₃ p₀ 3 3 = -6 := by
    dsimp only [a]
    rw [repairedRicciL_flrw_33 N hdiff₀ ha₀ hk₀ hr₀ hsin₀ hf₃_cd hN_diff₀,
      hf₃_d2 0 0, hf₃_d2 1 1, hf₃_d2 2 2, hf₃_d2 3 3, hf₃_d1 0, hf₃_d1 1, hf₃_d1 2]; norm_num
  have hL3_pap : paperFRW_L33 a 0 N f₃ p₀ = 0 := by
    rw [paperFRW_L33_def, hf₃_d2 0 0, hf₃_d2 1 1, hf₃_d2 2 2, hf₃_d1 0, hf₃_d1 1, hf₃_d1 2]
    norm_num
  refine ⟨ha2₀, ha₀, hk₀, hr₀, hsin₀, hbm₀, hsymm₀, hnd₀, ha2θ, haθ, hkθ, hrθ, hsinθ, hcotθ,
    hbmθ, hsymmθ, hndθ, hN_int, hN_diff₀, hN_diffθ, hf₁_cd, hf₂_cd, hf₃_cd,
    hL1_true, hL1_pap, by linarith, hL2_true, hL2_pap, by linarith,
    hL3_true, hL3_pap, by linarith⟩

/-- Counterexample to Section 5 Eqs. (458)--(460), (467), (469), and (471) of `apssamp.tex`
(`R_{11..33}` and `M_{11..33}`): with `κ = 0`, `a = Real.exp`, `N = 0`, `p₀ = ((0, 1, π/2, 0), 0)`,
and `pθ = ((0, 1, π/4, 0), 0)`, all standing assumptions hold while:
* `repairedRicciM ... 1 1 = 0 ≠ 2 = paperFRW_M11 ...` (`g₁ = x 1` at `p₀`),
* `repairedRicciM ... 2 2 = 0 ≠ 2 = paperFRW_M22 ...` (`f₂ = x 2` at `p₀`),
* `repairedRicciM ... 3 3 = 0 ≠ 2 = paperFRW_M33 ...` (`g₃ = x 3` at `p₀`),
* `horizRicci ... 1 1 = -2 ≠ 3 = paperFRW_R11 ...` (`f₁ = (x 1)²` at `p₀`),
* `horizRicci ... 2 2 = 5/2 ≠ 7/2 = paperFRW_R22 ...` (`f₂ = x 2` at `pθ`), and
* `horizRicci ... 3 3 = 0 ≠ 3 = paperFRW_R33 ...` (`f₃ = (x 3)²` at `p₀`). -/
theorem sec5_eq458_471_R11_33_M11_33_counterexample :
    let a : ℝ → ℝ := Real.exp
    let N := fun (_ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (_ _ : Fin 4) ↦ (0 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 2, 0]
    let p₀ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (x₀, 0)
    let xθ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 4, 0]
    let pθ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (xθ, 0)
    let g₁ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ q.1 1
    let g₃ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ q.1 3
    let f₁ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (q.1 1) ^ 2
    let f₂ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ q.1 2
    let f₃ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (q.1 3) ^ 2
    ContDiffAt ℝ 2 a (p₀.1 0) ∧ a (p₀.1 0) ≠ 0 ∧ 1 - (0 : ℝ) * p₀.1 1 ^ 2 ≠ 0 ∧ p₀.1 1 ≠ 0 ∧
      Real.sin (p₀.1 2) ≠ 0 ∧ ContDiffAt ℝ 2 (flrwBaseMetric a 0) p₀.1 ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 a (pθ.1 0) ∧ a (pθ.1 0) ≠ 0 ∧ 1 - (0 : ℝ) * pθ.1 1 ^ 2 ≠ 0 ∧ pθ.1 1 ≠ 0 ∧
      Real.sin (pθ.1 2) ≠ 0 ∧ ContDiffAt ℝ 2 (flrwBaseMetric a 0) pθ.1 ∧
      (flrwBaseMetric a 0 pθ.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric a 0 pθ.1).toBilinForm.Nondegenerate ∧ IsIntegrableNonlinearConn N ∧
      (∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p₀) ∧
      (∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) pθ) ∧
      ContDiffAt ℝ 2 g₁ p₀ ∧ ContDiffAt ℝ 2 g₃ p₀ ∧ ContDiffAt ℝ 2 f₁ p₀ ∧
      ContDiffAt ℝ 2 f₂ p₀ ∧ ContDiffAt ℝ 2 f₂ pθ ∧ ContDiffAt ℝ 2 f₃ p₀ ∧
      repairedRicciM (flrwBaseMetric a 0) N g₁ p₀ 1 1 = 0 ∧ paperFRW_M11 a 0 N g₁ p₀ = 2 ∧
      repairedRicciM (flrwBaseMetric a 0) N g₁ p₀ 1 1 ≠ paperFRW_M11 a 0 N g₁ p₀ ∧
      repairedRicciM (flrwBaseMetric a 0) N f₂ p₀ 2 2 = 0 ∧ paperFRW_M22 a 0 N f₂ p₀ = 2 ∧
      repairedRicciM (flrwBaseMetric a 0) N f₂ p₀ 2 2 ≠ paperFRW_M22 a 0 N f₂ p₀ ∧
      repairedRicciM (flrwBaseMetric a 0) N g₃ p₀ 3 3 = 0 ∧ paperFRW_M33 a 0 N g₃ p₀ = 2 ∧
      repairedRicciM (flrwBaseMetric a 0) N g₃ p₀ 3 3 ≠ paperFRW_M33 a 0 N g₃ p₀ ∧
      horizRicci (flrwBaseMetric a 0) N f₁ p₀ 1 1 = -2 ∧ paperFRW_R11 a 0 N f₁ p₀ = 3 ∧
      horizRicci (flrwBaseMetric a 0) N f₁ p₀ 1 1 ≠ paperFRW_R11 a 0 N f₁ p₀ ∧
      horizRicci (flrwBaseMetric a 0) N f₂ pθ 2 2 = 5 / 2 ∧ paperFRW_R22 a 0 N f₂ pθ = 7 / 2 ∧
      horizRicci (flrwBaseMetric a 0) N f₂ pθ 2 2 ≠ paperFRW_R22 a 0 N f₂ pθ ∧
      horizRicci (flrwBaseMetric a 0) N f₃ p₀ 3 3 = 0 ∧ paperFRW_R33 a 0 N f₃ p₀ = 3 ∧
      horizRicci (flrwBaseMetric a 0) N f₃ p₀ 3 3 ≠ paperFRW_R33 a 0 N f₃ p₀ := by
  intro a N x₀ p₀ xθ pθ g₁ g₃ f₁ f₂ f₃
  obtain ⟨hx₀, ⟨hk₀, hr₀, hsin₀⟩, ha2₀, _, ha₀, hbm₀, hsymm₀, hnd₀, hN_int, hN_diff₀⟩ :=
    flrw_p0_standing p₀ N rfl rfl
  have hxθ : pθ.1 0 = 0 ∧ pθ.1 1 = 1 ∧ pθ.1 2 = Real.pi / 4 := by simp [pθ, xθ]
  have hkθ : 1 - (0 : ℝ) * pθ.1 1 ^ 2 ≠ 0 := by norm_num
  have hrθ : pθ.1 1 ≠ 0 := by rw [hxθ.2.1]; norm_num
  have hsinθ_val : Real.sin (pθ.1 2) = Real.sqrt 2 / 2 := by rw [hxθ.2.2, Real.sin_pi_div_four]
  have hcosθ_val : Real.cos (pθ.1 2) = Real.sqrt 2 / 2 := by rw [hxθ.2.2, Real.cos_pi_div_four]
  have hsinθ : Real.sin (pθ.1 2) ≠ 0 := by rw [hsinθ_val]; positivity
  have hcotθ : Real.cos (pθ.1 2) / Real.sin (pθ.1 2) = 1 := by
    rw [hcosθ_val, hsinθ_val, div_self (by positivity)]
  obtain ⟨ha2θ, _, haθ, hbmθ, hsymmθ, hndθ⟩ := flrw_exp_standing hkθ hrθ hsinθ
  have hN_diffθ (c k : Fin 4) : DifferentiableAt ℝ (fun q ↦ N q c k) pθ := differentiableAt_const _
  have hg₁_cd : ContDiffAt ℝ 2 g₁ p₀ := contDiffAt_coord1 1 p₀
  have hg₃_cd : ContDiffAt ℝ 2 g₃ p₀ := contDiffAt_coord1 3 p₀
  have hf₁_cd : ContDiffAt ℝ 2 f₁ p₀ := (contDiffAt_coord1 1 p₀).pow 2
  have hf₂_cd₀ : ContDiffAt ℝ 2 f₂ p₀ := contDiffAt_coord1 2 p₀
  have hf₂_cdθ : ContDiffAt ℝ 2 f₂ pθ := contDiffAt_coord1 2 pθ
  have hf₃_cd : ContDiffAt ℝ 2 f₃ p₀ := (contDiffAt_coord1 3 p₀).pow 2
  have hg₁_d1 (mu : Fin 4) : adaptedDeriv N g₁ mu p₀ = if mu = 1 then 1 else 0 := by
    dsimp only [N, g₁]; rw [adaptedDeriv_zero, horizPartial_coord1]
  have hg₃_d1 (mu : Fin 4) : adaptedDeriv N g₃ mu p₀ = if mu = 3 then 1 else 0 := by
    dsimp only [N, g₃]; rw [adaptedDeriv_zero, horizPartial_coord1]
  have hf₂_d1₀ (mu : Fin 4) : adaptedDeriv N f₂ mu p₀ = if mu = 2 then 1 else 0 := by
    dsimp only [N, f₂]; rw [adaptedDeriv_zero, horizPartial_coord1]
  have hf₁_d1 (mu : Fin 4) : adaptedDeriv N f₁ mu p₀ = if mu = 1 then 2 else 0 := by
    dsimp only [N, f₁]; rw [adaptedDeriv_zero, horizPartial_coord1_sq, hx₀.2.1]; simp
  have hf₁_d2 (mu nu : Fin 4) :
      adaptedDeriv N (fun q ↦ adaptedDeriv N f₁ mu q) nu p₀ = if mu = 1 ∧ nu = 1 then 2 else 0 :=
    by dsimp only [N, f₁]; rw [adaptedDeriv2_zero, horizPartial2_coord1_sq]
  have hf₂_d1θ (mu : Fin 4) : adaptedDeriv N f₂ mu pθ = if mu = 2 then 1 else 0 := by
    dsimp only [N, f₂]; rw [adaptedDeriv_zero, horizPartial_coord1]
  have hf₂_d2θ (mu nu : Fin 4) :
      adaptedDeriv N (fun q ↦ adaptedDeriv N f₂ mu q) nu pθ = 0 := by
    dsimp only [N, f₂]; rw [adaptedDeriv2_zero, horizPartial2_coord1]
  have hf₃_d1 (mu : Fin 4) : adaptedDeriv N f₃ mu p₀ = 0 := by
    dsimp only [N, f₃]; rw [adaptedDeriv_zero, horizPartial_coord1_sq, hx₀.2.2.2]; simp
  have hf₃_d2 (mu nu : Fin 4) :
      adaptedDeriv N (fun q ↦ adaptedDeriv N f₃ mu q) nu p₀ = if mu = 3 ∧ nu = 3 then 2 else 0 :=
    by dsimp only [N, f₃]; rw [adaptedDeriv2_zero, horizPartial2_coord1_sq]
  have hM1_true : repairedRicciM (flrwBaseMetric a 0) N g₁ p₀ 1 1 = 0 := by
    dsimp only [a]; rw [repairedRicciM_flrw_11 N g₁ ha₀ hk₀ hr₀ hsin₀,
      hg₁_d1 0, hg₁_d1 2, hg₁_d1 3]; norm_num
  have hM1_pap : paperFRW_M11 a 0 N g₁ p₀ = 2 := by
    rw [paperFRW_M11_def, hg₁_d1 0, hg₁_d1 1, hg₁_d1 2, hg₁_d1 3]; norm_num
  have hM2_true : repairedRicciM (flrwBaseMetric a 0) N f₂ p₀ 2 2 = 0 := by
    dsimp only [a]; rw [repairedRicciM_flrw_22 N f₂ ha₀ hk₀ hr₀ hsin₀,
      hf₂_d1₀ 0, hf₂_d1₀ 1, hf₂_d1₀ 3]; norm_num
  have hM2_pap : paperFRW_M22 a 0 N f₂ p₀ = 2 := by
    rw [paperFRW_M22_def, hf₂_d1₀ 0, hf₂_d1₀ 1, hf₂_d1₀ 2, hf₂_d1₀ 3]; norm_num
  have hM3_true : repairedRicciM (flrwBaseMetric a 0) N g₃ p₀ 3 3 = 0 := by
    dsimp only [a]; rw [repairedRicciM_flrw_33 N g₃ ha₀ hk₀ hr₀ hsin₀,
      hg₃_d1 0, hg₃_d1 1, hg₃_d1 2]; norm_num
  have hM3_pap : paperFRW_M33 a 0 N g₃ p₀ = 2 := by
    rw [paperFRW_M33_def, hg₃_d1 0, hg₃_d1 1, hg₃_d1 2, hg₃_d1 3]; norm_num
  have hR1_true : horizRicci (flrwBaseMetric a 0) N f₁ p₀ 1 1 = -2 := by
    dsimp only [a]; rw [horizRicci_flrw_11 N ha2₀ ha₀ hk₀ hr₀ hsin₀ hf₁_cd hN_diff₀]
    simp only [hf₁_d2, hf₁_d1, hx₀.1, hx₀.2.1, hx₀.2.2.1, Real.deriv_exp, Real.exp_zero]
    norm_num
  have hR1_pap : paperFRW_R11 a 0 N f₁ p₀ = 3 := by
    rw [paperFRW_R11_def, paperFRW_L11_def, paperFRW_M11_def]
    simp only [hf₁_d2, hf₁_d1, a, hx₀.1, hx₀.2.1, Real.deriv_exp, Real.exp_zero]; norm_num
  have hR2_true : horizRicci (flrwBaseMetric a 0) N f₂ pθ 2 2 = 5 / 2 := by
    dsimp only [a]; rw [horizRicci_flrw_22 N ha2θ haθ hkθ hrθ hsinθ hf₂_cdθ hN_diffθ]
    simp only [hf₂_d2θ, hf₂_d1θ, hxθ.1, hxθ.2.1, Real.deriv_exp, Real.exp_zero, hcotθ]; norm_num
  have hR2_pap : paperFRW_R22 a 0 N f₂ pθ = 7 / 2 := by
    rw [paperFRW_R22_def, paperFRW_L22_def, paperFRW_M22_def]
    simp only [hf₂_d2θ, hf₂_d1θ, a, hxθ.1, hxθ.2.1, Real.deriv_exp, Real.exp_zero, hsinθ_val]
    norm_num
  have hR3_true : horizRicci (flrwBaseMetric a 0) N f₃ p₀ 3 3 = 0 := by
    dsimp only [a]; rw [horizRicci_flrw_33 N ha2₀ ha₀ hk₀ hr₀ hsin₀ hf₃_cd hN_diff₀]
    simp only [hf₃_d2, hf₃_d1, hx₀.1, hx₀.2.1, hx₀.2.2.1, Real.deriv_exp, Real.exp_zero,
      Real.sin_pi_div_two]; norm_num
  have hR3_pap : paperFRW_R33 a 0 N f₃ p₀ = 3 := by
    rw [paperFRW_R33_def, paperFRW_L33_def, paperFRW_M33_def]
    simp only [hf₃_d2, hf₃_d1, a, hx₀.1, hx₀.2.1, hx₀.2.2.1, Real.deriv_exp, Real.exp_zero,
      Real.sin_pi_div_two]; norm_num
  refine ⟨ha2₀, ha₀, hk₀, hr₀, hsin₀, hbm₀, hsymm₀, hnd₀, ha2θ, haθ, hkθ, hrθ, hsinθ,
    hbmθ, hsymmθ, hndθ, hN_int, hN_diff₀, hN_diffθ, hg₁_cd, hg₃_cd, hf₁_cd, hf₂_cd₀, hf₂_cdθ,
    hf₃_cd, hM1_true, hM1_pap, by linarith, hM2_true, hM2_pap, by linarith,
    hM3_true, hM3_pap, by linarith, hR1_true, hR1_pap, by linarith,
    hR2_true, hR2_pap, by linarith, hR3_true, hR3_pap, by linarith⟩

/-- Counterexample to Section 5 Eqs. (477)--(478) of `apssamp.tex` (`S_{00}` and `S_{11}`):
with `κ = 0`, `a = Real.exp`, and `p₀ = ((0, 1, π/2, 0), 0)`:
* `f₁(x, y) = 2 * y 3` exposes the cubic `(∂̄_3 f)^3` typo in Eq. (477):
  `vertRicci ... 0 0 = 2 ≠ -2 = paperFRW_S00 ...`;
* `f₂(x, y) = (y 0)²` exposes the omitted `-(3/2) ∂̄_{00} f` term in Eq. (477):
  `vertRicci ... 0 0 = -3 ≠ 0 = paperFRW_S00 ...`;
* `f₃(x, y) = (y 1)²` exposes the omitted `-(3/2) ∂̄_{11} f` term in Eq. (478):
  `vertRicci ... 1 1 = -3 ≠ 0 = paperFRW_S11 ...`. -/
theorem sec5_eq477_478_S00_S11_counterexample :
    let a : ℝ → ℝ := Real.exp
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 2, 0]
    let p₀ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (x₀, 0)
    let f₁ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ 2 * q.2 3
    let f₂ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (q.2 0) ^ 2
    let f₃ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (q.2 1) ^ 2
    ContDiffAt ℝ 2 a (p₀.1 0) ∧ a (p₀.1 0) ≠ 0 ∧ 1 - (0 : ℝ) * p₀.1 1 ^ 2 ≠ 0 ∧ p₀.1 1 ≠ 0 ∧
      Real.sin (p₀.1 2) ≠ 0 ∧ ContDiffAt ℝ 2 (flrwBaseMetric a 0) p₀.1 ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 f₁ p₀ ∧ ContDiffAt ℝ 2 f₂ p₀ ∧ ContDiffAt ℝ 2 f₃ p₀ ∧
      vertRicci (flrwBaseMetric a 0) f₁ p₀ 0 0 = 2 ∧ paperFRW_S00 a 0 f₁ p₀ = -2 ∧
      vertRicci (flrwBaseMetric a 0) f₁ p₀ 0 0 ≠ paperFRW_S00 a 0 f₁ p₀ ∧
      vertRicci (flrwBaseMetric a 0) f₂ p₀ 0 0 = -3 ∧ paperFRW_S00 a 0 f₂ p₀ = 0 ∧
      vertRicci (flrwBaseMetric a 0) f₂ p₀ 0 0 ≠ paperFRW_S00 a 0 f₂ p₀ ∧
      vertRicci (flrwBaseMetric a 0) f₃ p₀ 1 1 = -3 ∧ paperFRW_S11 a 0 f₃ p₀ = 0 ∧
      vertRicci (flrwBaseMetric a 0) f₃ p₀ 1 1 ≠ paperFRW_S11 a 0 f₃ p₀ := by
  intro a x₀ p₀ f₁ f₂ f₃
  obtain ⟨hx₀, ⟨hk₀, hr₀, hsin₀⟩, ha2₀, _, ha₀, hbm₀, hsymm₀, hnd₀, _, _⟩ :=
    flrw_p0_standing p₀ (fun _ _ _ ↦ 0) rfl rfl
  have hf₁_cd : ContDiffAt ℝ 2 f₁ p₀ := contDiffAt_const.mul (contDiffAt_coord2 3 p₀)
  have hf₂_cd : ContDiffAt ℝ 2 f₂ p₀ := (contDiffAt_coord2 0 p₀).pow 2
  have hf₃_cd : ContDiffAt ℝ 2 f₃ p₀ := (contDiffAt_coord2 1 p₀).pow 2
  have hf₁_r : ContDiffAt ℝ 2 (fun w ↦ f₁ (p₀.1, w)) p₀.2 :=
    hf₁_cd.comp p₀.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hf₂_r : ContDiffAt ℝ 2 (fun w ↦ f₂ (p₀.1, w)) p₀.2 :=
    hf₂_cd.comp p₀.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hf₃_r : ContDiffAt ℝ 2 (fun w ↦ f₃ (p₀.1, w)) p₀.2 :=
    hf₃_cd.comp p₀.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hv₁_1 (b : Fin 4) : vertPartial f₁ b p₀ = if b = 3 then 2 else 0 :=
    vertPartial_const_mul_coord2 2 3 b p₀
  have hv₁_2 (b d : Fin 4) : vertPartial (vertPartial f₁ b) d p₀ = 0 :=
    vertPartial2_const_mul_coord2 2 3 b d p₀
  have hv₂_1 (b : Fin 4) : vertPartial f₂ b p₀ = 0 := by
    dsimp only [f₂]; rw [vertPartial_coord2_sq]; simp [p₀]
  have hv₂_2 (b d : Fin 4) :
      vertPartial (vertPartial f₂ b) d p₀ = if b = 0 ∧ d = 0 then 2 else 0 :=
    vertPartial2_coord2_sq 0 b d p₀
  have hv₃_1 (b : Fin 4) : vertPartial f₃ b p₀ = 0 := by
    dsimp only [f₃]; rw [vertPartial_coord2_sq]; simp [p₀]
  have hv₃_2 (b d : Fin 4) :
      vertPartial (vertPartial f₃ b) d p₀ = if b = 1 ∧ d = 1 then 2 else 0 :=
    vertPartial2_coord2_sq 1 b d p₀
  have hS1_true : vertRicci (flrwBaseMetric a 0) f₁ p₀ 0 0 = 2 := by
    dsimp only [a]; rw [vertRicci_flrw_00 ha₀ hk₀ hr₀ hsin₀ hf₁_r,
      hv₁_2 0 0, hv₁_2 1 1, hv₁_2 2 2, hv₁_2 3 3, hv₁_1 1, hv₁_1 2, hv₁_1 3]
    simp [hx₀.1, hx₀.2.1, hx₀.2.2.1]; norm_num
  have hS1_pap : paperFRW_S00 a 0 f₁ p₀ = -2 := by
    rw [paperFRW_S00_def, hv₁_2 1 1, hv₁_2 2 2, hv₁_2 3 3, hv₁_1 1, hv₁_1 2, hv₁_1 3]
    simp [a, hx₀.1, hx₀.2.1, hx₀.2.2.1]; norm_num
  have hS2_true : vertRicci (flrwBaseMetric a 0) f₂ p₀ 0 0 = -3 := by
    dsimp only [a]; rw [vertRicci_flrw_00 ha₀ hk₀ hr₀ hsin₀ hf₂_r,
      hv₂_2 0 0, hv₂_2 1 1, hv₂_2 2 2, hv₂_2 3 3, hv₂_1 1, hv₂_1 2, hv₂_1 3]; norm_num
  have hS2_pap : paperFRW_S00 a 0 f₂ p₀ = 0 := by
    rw [paperFRW_S00_def, hv₂_2 1 1, hv₂_2 2 2, hv₂_2 3 3, hv₂_1 1, hv₂_1 2, hv₂_1 3]; norm_num
  have hS3_true : vertRicci (flrwBaseMetric a 0) f₃ p₀ 1 1 = -3 := by
    dsimp only [a]; rw [vertRicci_flrw_11 ha₀ hk₀ hr₀ hsin₀ hf₃_r,
      hv₃_2 0 0, hv₃_2 1 1, hv₃_2 2 2, hv₃_2 3 3, hv₃_1 0, hv₃_1 2, hv₃_1 3]; norm_num
  have hS3_pap : paperFRW_S11 a 0 f₃ p₀ = 0 := by
    rw [paperFRW_S11_def, hv₃_2 0 0, hv₃_2 2 2, hv₃_2 3 3, hv₃_1 0, hv₃_1 2, hv₃_1 3]; norm_num
  refine ⟨ha2₀, ha₀, hk₀, hr₀, hsin₀, hbm₀, hsymm₀, hnd₀, hf₁_cd, hf₂_cd, hf₃_cd,
    hS1_true, hS1_pap, by linarith, hS2_true, hS2_pap, by linarith,
    hS3_true, hS3_pap, by linarith⟩

/-- Counterexample to Section 5 Eqs. (479)--(482) of `apssamp.tex` (`S_{22}` and `S_{33}`):
with `κ = 0`, `a = Real.exp`, and `p₀ = ((0, 1, π/2, 0), 0)`:
* `f₂(x, y) = (y 2)²` gives `vertRicci ... 2 2 = -3 ≠ 0 = paperFRW_S22 ...` (omitted
  `-(3/2) ∂̄_{22} f`);
* `f₃(x, y) = (y 3)²` gives `vertRicci ... 3 3 = -3 ≠ 0 = paperFRW_S33 ...` (omitted
  `-(3/2) ∂̄_{33} f`);
* `f₀(x, y) = y 0` gives `vertRicci ... 2 2 = 1/2 ≠ -1/4 = paperFRW_S22 ...` and
  `vertRicci ... 3 3 = 1/2 ≠ -1/4 = paperFRW_S33 ...` (`+2⁻¹` vs `-4⁻¹` on `(∂̄_0 f)²`). -/
theorem sec5_eq479_482_S22_S33_counterexample :
    let a : ℝ → ℝ := Real.exp
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 2, 0]
    let p₀ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (x₀, 0)
    let f₂ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (q.2 2) ^ 2
    let f₃ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (q.2 3) ^ 2
    let f₀ := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ q.2 0
    ContDiffAt ℝ 2 a (p₀.1 0) ∧ a (p₀.1 0) ≠ 0 ∧ 1 - (0 : ℝ) * p₀.1 1 ^ 2 ≠ 0 ∧ p₀.1 1 ≠ 0 ∧
      Real.sin (p₀.1 2) ≠ 0 ∧ ContDiffAt ℝ 2 (flrwBaseMetric a 0) p₀.1 ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.Nondegenerate ∧
      ContDiffAt ℝ 2 f₂ p₀ ∧ ContDiffAt ℝ 2 f₃ p₀ ∧ ContDiffAt ℝ 2 f₀ p₀ ∧
      vertRicci (flrwBaseMetric a 0) f₂ p₀ 2 2 = -3 ∧ paperFRW_S22 a 0 f₂ p₀ = 0 ∧
      vertRicci (flrwBaseMetric a 0) f₂ p₀ 2 2 ≠ paperFRW_S22 a 0 f₂ p₀ ∧
      vertRicci (flrwBaseMetric a 0) f₃ p₀ 3 3 = -3 ∧ paperFRW_S33 a 0 f₃ p₀ = 0 ∧
      vertRicci (flrwBaseMetric a 0) f₃ p₀ 3 3 ≠ paperFRW_S33 a 0 f₃ p₀ ∧
      vertRicci (flrwBaseMetric a 0) f₀ p₀ 2 2 = 1 / 2 ∧
      paperFRW_S22 a 0 f₀ p₀ = -(1 / 4) ∧
      vertRicci (flrwBaseMetric a 0) f₀ p₀ 2 2 ≠ paperFRW_S22 a 0 f₀ p₀ ∧
      vertRicci (flrwBaseMetric a 0) f₀ p₀ 3 3 = 1 / 2 ∧
      paperFRW_S33 a 0 f₀ p₀ = -(1 / 4) ∧
      vertRicci (flrwBaseMetric a 0) f₀ p₀ 3 3 ≠ paperFRW_S33 a 0 f₀ p₀ := by
  intro a x₀ p₀ f₂ f₃ f₀
  obtain ⟨hx₀, ⟨hk₀, hr₀, hsin₀⟩, ha2₀, _, ha₀, hbm₀, hsymm₀, hnd₀, _, _⟩ :=
    flrw_p0_standing p₀ (fun _ _ _ ↦ 0) rfl rfl
  have hf₂_cd : ContDiffAt ℝ 2 f₂ p₀ := (contDiffAt_coord2 2 p₀).pow 2
  have hf₃_cd : ContDiffAt ℝ 2 f₃ p₀ := (contDiffAt_coord2 3 p₀).pow 2
  have hf₀_cd : ContDiffAt ℝ 2 f₀ p₀ := contDiffAt_coord2 0 p₀
  have hf₂_r : ContDiffAt ℝ 2 (fun w ↦ f₂ (p₀.1, w)) p₀.2 :=
    hf₂_cd.comp p₀.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hf₃_r : ContDiffAt ℝ 2 (fun w ↦ f₃ (p₀.1, w)) p₀.2 :=
    hf₃_cd.comp p₀.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hf₀_r : ContDiffAt ℝ 2 (fun w ↦ f₀ (p₀.1, w)) p₀.2 :=
    hf₀_cd.comp p₀.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hf₀_mul : f₀ = fun r : Prod4 ↦ 1 * r.2 0 := by ext r; simp [f₀]
  have hv₂_1 (b : Fin 4) : vertPartial f₂ b p₀ = 0 := by
    dsimp only [f₂]; rw [vertPartial_coord2_sq]; simp [p₀]
  have hv₂_2 (b d : Fin 4) :
      vertPartial (vertPartial f₂ b) d p₀ = if b = 2 ∧ d = 2 then 2 else 0 :=
    vertPartial2_coord2_sq 2 b d p₀
  have hv₃_1 (b : Fin 4) : vertPartial f₃ b p₀ = 0 := by
    dsimp only [f₃]; rw [vertPartial_coord2_sq]; simp [p₀]
  have hv₃_2 (b d : Fin 4) :
      vertPartial (vertPartial f₃ b) d p₀ = if b = 3 ∧ d = 3 then 2 else 0 :=
    vertPartial2_coord2_sq 3 b d p₀
  have hv₀_1 (b : Fin 4) : vertPartial f₀ b p₀ = if b = 0 then 1 else 0 := by
    rw [hf₀_mul]; exact vertPartial_const_mul_coord2 1 0 b p₀
  have hv₀_2 (b d : Fin 4) : vertPartial (vertPartial f₀ b) d p₀ = 0 := by
    rw [hf₀_mul]; exact vertPartial2_const_mul_coord2 1 0 b d p₀
  have hS2_true : vertRicci (flrwBaseMetric a 0) f₂ p₀ 2 2 = -3 := by
    dsimp only [a]; rw [vertRicci_flrw_22 ha₀ hk₀ hr₀ hsin₀ hf₂_r,
      hv₂_2 0 0, hv₂_2 1 1, hv₂_2 2 2, hv₂_2 3 3, hv₂_1 0, hv₂_1 1, hv₂_1 3]; norm_num
  have hS2_pap : paperFRW_S22 a 0 f₂ p₀ = 0 := by
    rw [paperFRW_S22_def, hv₂_2 0 0, hv₂_2 1 1, hv₂_2 3 3, hv₂_1 0, hv₂_1 1, hv₂_1 3]; norm_num
  have hS3_true : vertRicci (flrwBaseMetric a 0) f₃ p₀ 3 3 = -3 := by
    dsimp only [a]; rw [vertRicci_flrw_33 ha₀ hk₀ hr₀ hsin₀ hf₃_r,
      hv₃_2 0 0, hv₃_2 1 1, hv₃_2 2 2, hv₃_2 3 3, hv₃_1 0, hv₃_1 1, hv₃_1 2]; norm_num
  have hS3_pap : paperFRW_S33 a 0 f₃ p₀ = 0 := by
    rw [paperFRW_S33_def, hv₃_2 0 0, hv₃_2 1 1, hv₃_2 2 2, hv₃_1 0, hv₃_1 1, hv₃_1 2]; norm_num
  have hS02_true : vertRicci (flrwBaseMetric a 0) f₀ p₀ 2 2 = 1 / 2 := by
    dsimp only [a]; rw [vertRicci_flrw_22 ha₀ hk₀ hr₀ hsin₀ hf₀_r,
      hv₀_2 0 0, hv₀_2 1 1, hv₀_2 2 2, hv₀_2 3 3, hv₀_1 0, hv₀_1 1, hv₀_1 3]
    simp [hx₀.1, hx₀.2.1]
  have hS02_pap : paperFRW_S22 a 0 f₀ p₀ = -(1 / 4) := by
    rw [paperFRW_S22_def, hv₀_2 0 0, hv₀_2 1 1, hv₀_2 3 3, hv₀_1 0, hv₀_1 1, hv₀_1 3]
    simp [a, hx₀.1, hx₀.2.1]
  have hS03_true : vertRicci (flrwBaseMetric a 0) f₀ p₀ 3 3 = 1 / 2 := by
    dsimp only [a]; rw [vertRicci_flrw_33 ha₀ hk₀ hr₀ hsin₀ hf₀_r,
      hv₀_2 0 0, hv₀_2 1 1, hv₀_2 2 2, hv₀_2 3 3, hv₀_1 0, hv₀_1 1, hv₀_1 2]
    simp [hx₀.1, hx₀.2.1, hx₀.2.2.1, Real.sin_pi_div_two]
  have hS03_pap : paperFRW_S33 a 0 f₀ p₀ = -(1 / 4) := by
    rw [paperFRW_S33_def, hv₀_2 0 0, hv₀_2 1 1, hv₀_2 2 2, hv₀_1 0, hv₀_1 1, hv₀_1 2]
    simp [a, hx₀.1, hx₀.2.1, hx₀.2.2.1, Real.sin_pi_div_two]
  refine ⟨ha2₀, ha₀, hk₀, hr₀, hsin₀, hbm₀, hsymm₀, hnd₀, hf₂_cd, hf₃_cd, hf₀_cd,
    hS2_true, hS2_pap, by linarith, hS3_true, hS3_pap, by linarith,
    hS02_true, hS02_pap, by linarith, hS03_true, hS03_pap, by linarith⟩

/-- Counterexample to Section 5 Eq. (483) of `apssamp.tex` (off-diagonal `S_{bc}`):
with `κ = 0`, `a = Real.exp`, `p₀ = ((0, 1, π/2, 0), 0)`, and `f(x, y) = y 0 * y 1`,
`vertRicci (flrwBaseMetric a 0) f p₀ 0 1 = -1 ≠ 1 / 2 = paperFRW_S_offdiag f p₀ 0 1`. -/
theorem sec5_eq483_S_offdiag_counterexample :
    let a : ℝ → ℝ := Real.exp
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 2, 0]
    let p₀ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (x₀, 0)
    let f := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ q.2 0 * q.2 1
    ContDiffAt ℝ 2 a (p₀.1 0) ∧ a (p₀.1 0) ≠ 0 ∧ 1 - (0 : ℝ) * p₀.1 1 ^ 2 ≠ 0 ∧ p₀.1 1 ≠ 0 ∧
      Real.sin (p₀.1 2) ≠ 0 ∧ ContDiffAt ℝ 2 (flrwBaseMetric a 0) p₀.1 ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.Nondegenerate ∧ ContDiffAt ℝ 2 f p₀ ∧
      vertRicci (flrwBaseMetric a 0) f p₀ 0 1 = -1 ∧
      paperFRW_S_offdiag f p₀ 0 1 = 1 / 2 ∧
      vertRicci (flrwBaseMetric a 0) f p₀ 0 1 ≠ paperFRW_S_offdiag f p₀ 0 1 := by
  intro a x₀ p₀ f
  obtain ⟨_, ⟨hk₀, hr₀, hsin₀⟩, ha2₀, _, ha₀, hbm₀, hsymm₀, hnd₀, _, _⟩ :=
    flrw_p0_standing p₀ (fun _ _ _ ↦ 0) rfl rfl
  have hf_cd : ContDiffAt ℝ 2 f p₀ := (contDiffAt_coord2 0 p₀).mul (contDiffAt_coord2 1 p₀)
  have hf_r : ContDiffAt ℝ 2 (fun w ↦ f (p₀.1, w)) p₀.2 :=
    hf_cd.comp p₀.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hv0 : vertPartial f 0 p₀ = 0 := by dsimp only [f]; rw [vertPartial_y0_mul_y1]; simp [p₀]
  have hv1 : vertPartial f 1 p₀ = 0 := by dsimp only [f]; rw [vertPartial_y0_mul_y1]; simp [p₀]
  have hv01 : vertPartial (vertPartial f 0) 1 p₀ = 1 := by
    dsimp only [f]; rw [vertPartial2_y0_mul_y1]; norm_num
  have htrue : vertRicci (flrwBaseMetric a 0) f p₀ 0 1 = -1 := by
    dsimp only [a]; rw [vertRicci_flrw_of_ne ha₀ hk₀ hr₀ hsin₀ hf_r (by decide), hv01, hv0, hv1]
    norm_num
  have hpap : paperFRW_S_offdiag f p₀ 0 1 = 1 / 2 := by
    rw [paperFRW_S_offdiag_def, hv01, hv0, hv1]; norm_num
  refine ⟨ha2₀, ha₀, hk₀, hr₀, hsin₀, hbm₀, hsymm₀, hnd₀, hf_cd, htrue, hpap, by linarith⟩

/-- Counterexample to Section 5 Eqs. (488)--(497) of `apssamp.tex` (scalars `R`, `S`, `ℛ`, and
`S̃`): with `κ = 0`, `a = Real.exp`, `N = 0`, `p₀ = ((0, 1, π/2, 0), 0)`, and
`f(x, y) = (x 0)² + (y 0)²`:
* `horizScalarR = 18 ≠ 15 = paperFRW_R`,
* `vertScalarS = 6 ≠ -3 = paperFRW_S`,
* `bundleScalarR = 24 ≠ 12 = paperFRW_bundleR`, and
* `paperFRW_STilde = -4 ≠ 4 = paperVertScalarSTilde` (opposite sign on `Δ_V f` between Eq. (283)
  and Eq. (497)). -/
theorem sec5_eq488_497_scalars_counterexample :
    let a : ℝ → ℝ := Real.exp
    let N := fun (_ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (_ _ : Fin 4) ↦ (0 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 2, 0]
    let p₀ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (x₀, 0)
    let f := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (q.1 0) ^ 2 + (q.2 0) ^ 2
    ContDiffAt ℝ 2 a (p₀.1 0) ∧ a (p₀.1 0) ≠ 0 ∧ 1 - (0 : ℝ) * p₀.1 1 ^ 2 ≠ 0 ∧ p₀.1 1 ≠ 0 ∧
      Real.sin (p₀.1 2) ≠ 0 ∧ ContDiffAt ℝ 2 (flrwBaseMetric a 0) p₀.1 ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.Nondegenerate ∧ IsIntegrableNonlinearConn N ∧
      (∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p₀) ∧ ContDiffAt ℝ 2 f p₀ ∧
      horizScalarR (flrwBaseMetric a 0) N f p₀ = 18 ∧ paperFRW_R a 0 N f p₀ = 15 ∧
      horizScalarR (flrwBaseMetric a 0) N f p₀ ≠ paperFRW_R a 0 N f p₀ ∧
      vertScalarS (flrwBaseMetric a 0) f p₀ = 6 ∧ paperFRW_S a 0 f p₀ = -3 ∧
      vertScalarS (flrwBaseMetric a 0) f p₀ ≠ paperFRW_S a 0 f p₀ ∧
      bundleScalarR (flrwBaseMetric a 0) N f p₀ = 24 ∧ paperFRW_bundleR a 0 N f p₀ = 12 ∧
      bundleScalarR (flrwBaseMetric a 0) N f p₀ ≠ paperFRW_bundleR a 0 N f p₀ ∧
      paperFRW_STilde a 0 f p₀ = -4 ∧ paperVertScalarSTilde (flrwBaseMetric a 0) f p₀ = 4 ∧
      paperFRW_STilde a 0 f p₀ ≠ paperVertScalarSTilde (flrwBaseMetric a 0) f p₀ := by
  intro a N x₀ p₀ f
  obtain ⟨hx₀, ⟨hk₀, hr₀, hsin₀⟩, ha2₀, _, ha₀, hbm₀, hsymm₀, hnd₀, hN_int, hN_diff⟩ :=
    flrw_p0_standing p₀ N rfl rfl
  have hf_cd : ContDiffAt ℝ 2 f p₀ :=
    ((contDiffAt_coord1 0 p₀).pow 2).add ((contDiffAt_coord2 0 p₀).pow 2)
  have hf_r : ContDiffAt ℝ 2 (fun w ↦ f (p₀.1, w)) p₀.2 :=
    hf_cd.comp p₀.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hfp : f p₀ = 0 := by simp [f, p₀, x₀]
  have hh1 (mu : Fin 4) : adaptedDeriv N f mu p₀ = 0 := by
    dsimp only [N, f]; rw [adaptedDeriv_zero, horizPartial_x0sq_add_y0sq, hx₀.1]; simp
  have hh2 (mu nu : Fin 4) :
      adaptedDeriv N (fun q ↦ adaptedDeriv N f mu q) nu p₀ = if mu = 0 ∧ nu = 0 then 2 else 0 := by
    dsimp only [N, f]; rw [adaptedDeriv2_zero, horizPartial2_x0sq_add_y0sq]
  have hv1 (b : Fin 4) : vertPartial f b p₀ = 0 := by
    dsimp only [f]; rw [vertPartial_x0sq_add_y0sq]; simp [p₀]
  have hv2 (b d : Fin 4) : vertPartial (vertPartial f b) d p₀ = if b = 0 ∧ d = 0 then 2 else 0 :=
    vertPartial2_x0sq_add_y0sq b d p₀
  have hR_true : horizScalarR (flrwBaseMetric a 0) N f p₀ = 18 := by
    dsimp only [a]; rw [horizScalarR_flrw_coord N ha2₀ ha₀ hk₀ hr₀ hsin₀ hf_cd hN_diff, hfp]
    simp only [hh1, hh2, hx₀.1, Real.deriv_exp, Real.exp_zero]; norm_num
  have hR_pap : paperFRW_R a 0 N f p₀ = 15 := by
    rw [paperFRW_R_def, paperFRW_K_def, paperFRW_L_def, paperFRW_M_def, hfp]
    simp only [hh1, hh2, a, hx₀.1, Real.deriv_exp, Real.exp_zero]; norm_num
  have hST_pap : paperFRW_STilde a 0 f p₀ = -4 := by
    rw [paperFRW_STilde_def]; simp only [hv1, hv2]; norm_num
  have hS_true : vertScalarS (flrwBaseMetric a 0) f p₀ = 6 := by
    dsimp only [a]; rw [vertScalarS_flrw_coord ha₀ hk₀ hr₀ hsin₀ hf_r, hfp]
    simp only [hv1, hv2, hx₀.1, hx₀.2.1, hx₀.2.2.1, neg_zero, Real.exp_zero, Real.sin_pi_div_two]
    norm_num
  have hS_pap : paperFRW_S a 0 f p₀ = -3 := by rw [paperFRW_S_def, hST_pap, hfp]; simp
  have hB_true : bundleScalarR (flrwBaseMetric a 0) N f p₀ = 24 := by
    rw [bundleScalarR_def, hR_true, hS_true]; norm_num
  have hB_pap : paperFRW_bundleR a 0 N f p₀ = 12 := by
    rw [paperFRW_bundleR_eq, hR_pap, hS_pap]; norm_num
  have hST_283 : paperVertScalarSTilde (flrwBaseMetric a 0) f p₀ = 4 := by
    dsimp only [a]
    rw [paperVertScalarSTilde_def, vertLaplacianF_flrw f ha₀ hk₀ hr₀ hsin₀,
      vertGradSqF_flrw f ha₀ hk₀ hr₀ hsin₀]; simp only [hv1, hv2]; norm_num
  refine ⟨ha2₀, ha₀, hk₀, hr₀, hsin₀, hbm₀, hsymm₀, hnd₀, hN_int, hN_diff, hf_cd,
    hR_true, hR_pap, by linarith, hS_true, hS_pap, by linarith,
    hB_true, hB_pap, by linarith, hST_pap, hST_283, by linarith⟩

/-- Counterexample to Section 5 lines 544--546 of `apssamp.tex` (isotropic vertical reduction
`f(x, y⁰) = y⁰ + (y⁰)²`): at `κ = 0`, `a = Real.exp`, `N = 0`, `p₀ = ((0, 1, π/2, 0), 0)`,
all standing assumptions hold and:
* `vertRicci ... 0 0 = -3 ≠ 0` (contradicting line 544 `S_{00} = 0`),
* `vertRicci ... 1 1 = 3 / 2 ≠ 3 / 4 = 4⁻¹ * γ_{11} (2 ∂̄_{00} f - (∂̄_0 f)²)` (contradicting
  line 544 `S_{ij}`), and
* `SatisfiesBundleFieldEqs` holds jointly with `(ρ, p, φ, ψ) = (27/4, -27/4, 27/4, -33/4)`, while
  `ρ - 5 φ = -27 ≠ -45 = 3 e^f (p + ψ)` (contradicting Eq. (546) when `∂̄_{00} f ≠ 0`). -/
theorem sec5_line544_546_isotropic_counterexample :
    let a : ℝ → ℝ := Real.exp
    let N := fun (_ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (_ _ : Fin 4) ↦ (0 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 2, 0]
    let p₀ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (x₀, 0)
    let g : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ := fun qu ↦ qu.2 + qu.2 ^ 2
    let f := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ g (q.1, q.2 0)
    ContDiffAt ℝ 2 a (p₀.1 0) ∧ a (p₀.1 0) ≠ 0 ∧ 1 - (0 : ℝ) * p₀.1 1 ^ 2 ≠ 0 ∧ p₀.1 1 ≠ 0 ∧
      Real.sin (p₀.1 2) ≠ 0 ∧ ContDiffAt ℝ 2 (flrwBaseMetric a 0) p₀.1 ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.Nondegenerate ∧ IsIntegrableNonlinearConn N ∧
      (∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p₀) ∧
      ContDiffAt ℝ 2 f p₀ ∧ ContDiffAt ℝ 2 (fun u ↦ g (p₀.1, u)) (p₀.2 0) ∧
      f p₀ = 0 ∧ vertPartial f 0 p₀ = 1 ∧ vertPartial (vertPartial f 0) 0 p₀ = 2 ∧
      vertRicci (flrwBaseMetric a 0) f p₀ 0 0 = -3 ∧ vertRicci (flrwBaseMetric a 0) f p₀ 0 0 ≠ 0 ∧
      vertRicci (flrwBaseMetric a 0) f p₀ 1 1 = 3 / 2 ∧
      4⁻¹ * flrwCoordMatrix a 0 p₀.1 1 1 *
          (2 * vertPartial (vertPartial f 0) 0 p₀ - vertPartial f 0 p₀ ^ 2) = 3 / 4 ∧
      vertRicci (flrwBaseMetric a 0) f p₀ 1 1 ≠
        4⁻¹ * flrwCoordMatrix a 0 p₀.1 1 1 *
          (2 * vertPartial (vertPartial f 0) 0 p₀ - vertPartial f 0 p₀ ^ 2) ∧
      SatisfiesBundleFieldEqs (flrwBaseMetric a 0) N f p₀
        (flrwFluidStress a 0 f p₀ (27 / 4) (-27 / 4))
        (flrwFluidStress a 0 f p₀ (27 / 4) (-33 / 4)) ∧
      (27 / 4 : ℝ) - 5 * (27 / 4) = -27 ∧
      3 * Real.exp (f p₀) * (-(27 / 4) + -(33 / 4)) = -45 ∧
      (27 / 4 : ℝ) - 5 * (27 / 4) ≠ 3 * Real.exp (f p₀) * (-(27 / 4) + -(33 / 4)) := by
  intro a N x₀ p₀ g f
  obtain ⟨hx₀, ⟨hk₀, hr₀, hsin₀⟩, ha2₀, _, ha₀, hbm₀, hsymm₀, hnd₀, hN_int, hN_diff⟩ :=
    flrw_p0_standing p₀ N rfl rfl
  have hf_eq : f = fun r : Prod4 ↦ r.2 0 + r.2 0 ^ 2 := rfl
  have hf_cd : ContDiffAt ℝ 2 f p₀ :=
    (contDiffAt_coord2 0 p₀).add ((contDiffAt_coord2 0 p₀).pow 2)
  have hg_cd : ContDiffAt ℝ 2 (fun u ↦ g (p₀.1, u)) (p₀.2 0) :=
    contDiffAt_id.add (contDiffAt_id.pow 2)
  have hfp : f p₀ = 0 := by simp [f, g, p₀]
  have hexp_f : Real.exp (f p₀) = 1 := by rw [hfp, Real.exp_zero]
  have hv0 : vertPartial f 0 p₀ = 1 := by rw [hf_eq, vertPartial_y0_add_y0sq]; simp [p₀]
  have hv00 : vertPartial (vertPartial f 0) 0 p₀ = 2 := by
    rw [hf_eq, vertPartial2_y0_add_y0sq]; norm_num
  have had0 (mu : Fin 4) (q : Prod4) : adaptedDeriv N f mu q = 0 := by
    have hfun : (fun z : Vec4 ↦ f (z, q.2)) = fun _ ↦ q.2 0 + q.2 0 ^ 2 := rfl
    dsimp only [N]; rw [adaptedDeriv_zero, horizPartial_apply, hfun, fderiv_const_apply]; rfl
  have had2_0 (mu nu : Fin 4) : adaptedDeriv N (fun q ↦ adaptedDeriv N f mu q) nu p₀ = 0 := by
    rw [show (fun q ↦ adaptedDeriv N f mu q) = fun _ ↦ 0 from funext (had0 mu)]
    dsimp only [N]; rw [adaptedDeriv_zero, horizPartial_apply, fderiv_const_apply]; rfl
  have hcov0 (rho nu : Fin 4) : horizCovDerivF (flrwBaseMetric a 0) N f p₀ rho nu = 0 := by
    rw [horizCovDerivF_def, had2_0 nu rho]; simp [had0]
  have hS00 : vertRicci (flrwBaseMetric a 0) f p₀ 0 0 = -3 := by
    dsimp only [a, f]; rw [vertRicci_flrw_timeOnly_00 ha₀ hk₀ hr₀ hsin₀ hg_cd]
    change -(3 / 2 : ℝ) * vertPartial (vertPartial f 0) 0 p₀ = -3; rw [hv00]; norm_num
  have hS11 : vertRicci (flrwBaseMetric a 0) f p₀ 1 1 = 3 / 2 := by
    dsimp only [a, f]
    rw [vertRicci_flrw_timeOnly_diag ha₀ hk₀ hr₀ hsin₀ hg_cd (by decide),
      metricMatrix_flrwBaseMetric]
    change 2⁻¹ * flrwCoordMatrix a 0 p₀.1 1 1 *
      (vertPartial (vertPartial f 0) 0 p₀ + vertPartial f 0 p₀ ^ 2) = 3 / 2
    rw [flrwCoordMatrix_one_one, hv00, hv0]; dsimp only [a]; rw [hx₀.1, Real.exp_zero]; norm_num
  have hpap_S11 : 4⁻¹ * flrwCoordMatrix a 0 p₀.1 1 1 *
      (2 * vertPartial (vertPartial f 0) 0 p₀ - vertPartial f 0 p₀ ^ 2) = 3 / 4 := by
    rw [flrwCoordMatrix_one_one, hv00, hv0]; dsimp only [a]; rw [hx₀.1, Real.exp_zero]; norm_num
  have hcoord (i : Fin 4) : flrwCoordMatrix a 0 p₀.1 i i = if i = 0 then -1 else 1 := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [a, hx₀.1, hx₀.2.1, hx₀.2.2.1]
  have hR_scal : horizScalarR (flrwBaseMetric a 0) N f p₀ = 12 := by
    dsimp only [a]; rw [horizScalarR_flrw_coord N ha2₀ ha₀ hk₀ hr₀ hsin₀ hf_cd hN_diff, hfp]
    simp only [had2_0]; simp only [had0, hx₀.1, Real.deriv_exp, Real.exp_zero]; norm_num
  have hS_scal : vertScalarS (flrwBaseMetric a 0) f p₀ = 15 / 2 := by
    dsimp only [a, f]; rw [vertScalarS_flrw_timeOnly ha₀ hk₀ hr₀ hsin₀ hg_cd]
    change (3 / 2 : ℝ) * Real.exp (-f p₀) *
      (2 * vertPartial (vertPartial f 0) 0 p₀ + vertPartial f 0 p₀ ^ 2) = 15 / 2
    rw [hfp, hv00, hv0]; simp; norm_num
  have hRtot : bundleScalarR (flrwBaseMetric a 0) N f p₀ = 39 / 2 := by
    rw [bundleScalarR_def, hR_scal, hS_scal]; norm_num
  have hfe : SatisfiesBundleFieldEqs (flrwBaseMetric a 0) N f p₀
      (flrwFluidStress a 0 f p₀ (27 / 4) (-27 / 4))
      (flrwFluidStress a 0 f p₀ (27 / 4) (-33 / 4)) := by
    refine (satisfiesBundleFieldEqs_iff _ _ _ _ _ _).mpr ⟨fun nu sigma ↦ ?_, fun b c ↦ ?_⟩
    · rw [horizEinsteinTensor_def, hRtot]
      by_cases hne : nu = sigma
      · subst hne; rcases fin4_cases nu with rfl | rfl | rfl | rfl
        on_goal 1 => rw [horizRicci_flrw_00 N ha2₀ ha₀ hk₀ hr₀ hsin₀ hf_cd hN_diff,
          flrwFluidStress_zero_zero, conformalMetricMatrix_apply, metricMatrix_flrwBaseMetric,
          hcoord 0, hexp_f]
        on_goal 2 => rw [horizRicci_flrw_11 N ha2₀ ha₀ hk₀ hr₀ hsin₀ hf_cd hN_diff,
          flrwFluidStress_spatial_diag a 0 f p₀ (27 / 4) (-27 / 4) (by decide),
          conformalMetricMatrix_apply, metricMatrix_flrwBaseMetric, hcoord 1, hexp_f]
        on_goal 3 => rw [horizRicci_flrw_22 N ha2₀ ha₀ hk₀ hr₀ hsin₀ hf_cd hN_diff,
          flrwFluidStress_spatial_diag a 0 f p₀ (27 / 4) (-27 / 4) (by decide),
          conformalMetricMatrix_apply, metricMatrix_flrwBaseMetric, hcoord 2, hexp_f]
        on_goal 4 => rw [horizRicci_flrw_33 N ha2₀ ha₀ hk₀ hr₀ hsin₀ hf_cd hN_diff,
          flrwFluidStress_spatial_diag a 0 f p₀ (27 / 4) (-27 / 4) (by decide),
          conformalMetricMatrix_apply, metricMatrix_flrwBaseMetric, hcoord 3, hexp_f]
        all_goals
          simp only [had2_0]
          simp only [had0, hx₀.1, hx₀.2.1, hx₀.2.2.1, Real.deriv_exp, Real.exp_zero,
            Real.sin_pi_div_two]; norm_num
      · dsimp only [a]
        rw [flrwFluidStress_of_ne a 0 f p₀ (27 / 4) (-27 / 4) hne,
          conformalMetricMatrix_apply, metricMatrix_flrwBaseMetric,
          flrwCoordMatrix_of_ne a 0 p₀.1 hne,
          horizRicci_eq_decomp N (contDiffAt_flrwBaseMetric ha2₀ hk₀)
            (flrwBaseMetric_eventually_isSymm a 0 p₀.1) hnd₀ hf_cd hN_diff nu sigma,
          baseRicci_flrw_of_ne ha2₀ ha₀ hk₀ hr₀ hsin₀ hne,
          repairedRicciL_eq_symmCore N (flrwBaseMetric_eventually_isSymm a 0 p₀.1) hf_cd hN_diff
            nu sigma,
          repairedRicciM_def, metricMatrix_flrwBaseMetric, flrwCoordMatrix_of_ne a 0 p₀.1 hne,
          hcov0 sigma nu, had0 nu p₀, had0 sigma p₀]
        simp [horizLaplacianF_def, horizGradSqF_def, hcov0, had0]
    · rw [vertEinsteinTensor_def, hRtot]
      by_cases hbc : b = c
      · subst hbc; rcases fin4_cases b with rfl | rfl | rfl | rfl
        · rw [hS00, flrwFluidStress_zero_zero, conformalMetricMatrix_apply,
            metricMatrix_flrwBaseMetric, hcoord 0, hexp_f]; norm_num
        all_goals
          dsimp only [a, f]
          rw [vertRicci_flrw_timeOnly_diag ha₀ hk₀ hr₀ hsin₀ hg_cd (by decide),
            flrwFluidStress_spatial_diag a 0 (fun q ↦ g (q.1, q.2 0)) p₀ (27 / 4) (-33 / 4)
              (by decide),
            conformalMetricMatrix_apply, metricMatrix_flrwBaseMetric, hcoord _,
            show Real.exp (g (p₀.1, p₀.2 0)) = 1 from hexp_f,
            show vertPartial (vertPartial (fun q ↦ g (q.1, q.2 0)) 0) 0 p₀ = 2 from hv00,
            show vertPartial (fun q ↦ g (q.1, q.2 0)) 0 p₀ = 1 from hv0]
          norm_num
      · dsimp only [a, f]
        rw [vertRicci_flrw_timeOnly_of_ne ha₀ hk₀ hr₀ hsin₀ hg_cd hbc,
          flrwFluidStress_of_ne a 0 (fun q ↦ g (q.1, q.2 0)) p₀ (27 / 4) (-33 / 4) hbc,
          conformalMetricMatrix_apply, metricMatrix_flrwBaseMetric,
          flrwCoordMatrix_of_ne a 0 p₀.1 hbc]; ring
  refine ⟨ha2₀, ha₀, hk₀, hr₀, hsin₀, hbm₀, hsymm₀, hnd₀, hN_int, hN_diff, hf_cd, hg_cd,
    hfp, hv0, hv00, hS00, by linarith, hS11, hpap_S11, by linarith, hfe,
    by norm_num, by rw [hexp_f]; norm_num, by rw [hexp_f]; norm_num⟩

/-- Counterexample to Section 5 lines 579--590 of `apssamp.tex` (linear conformal factor
`f(x, y) = t + y⁰`, `β = 1`, `μ = 1`, `ν = 0`, `κ = 0`, `N = 0`, `a = Real.exp` at
`p₀ = ((0, 1, π/2, 0), 0)`):
* `H = a'/a = 1`, while `paperFRW_X = 3 ≠ -3 = -3 β H` (sign error in line 579),
* `paperFRW_rhoDE = -1/2 ≠ 1` (Eq. (588)) and `rhoDE_true = -9/2 ≠ 1` (`≠ -1/2`),
* `paperFRW_pDE = -1/4 ≠ -3/4` (Eq. (590)) and `pDE_true = 3 ≠ -3/4` (`≠ -1/4`). -/
theorem sec5_line579_590_linear_counterexample :
    let a : ℝ → ℝ := Real.exp
    let N := fun (_ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (_ _ : Fin 4) ↦ (0 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 2, 0]
    let p₀ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (x₀, 0)
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := linearConformalFactor 1 1 0
    let eq588 := 8⁻¹ * (3 * (1 : ℝ) ^ 2 - 1 ^ 2) - (3 / 8 : ℝ) * (0 ^ 2 / a (p₀.1 0) ^ 2) +
      (3 / 4 : ℝ) * 1 * (deriv a (p₀.1 0) / a (p₀.1 0))
    let eq590 := -8⁻¹ * (3 * (1 : ℝ) ^ 2 + 1 ^ 2) + (3 / 8 : ℝ) * (0 ^ 2 / a (p₀.1 0) ^ 2) -
      4⁻¹ * 1 * (deriv a (p₀.1 0) / a (p₀.1 0))
    ContDiffAt ℝ 2 a (p₀.1 0) ∧ a (p₀.1 0) ≠ 0 ∧ 1 - (0 : ℝ) * p₀.1 1 ^ 2 ≠ 0 ∧ p₀.1 1 ≠ 0 ∧
      Real.sin (p₀.1 2) ≠ 0 ∧ ContDiffAt ℝ 2 (flrwBaseMetric a 0) p₀.1 ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric a 0 p₀.1).toBilinForm.Nondegenerate ∧ IsIntegrableNonlinearConn N ∧
      (∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p₀) ∧
      ContDiffAt ℝ 2 f p₀ ∧ deriv a (p₀.1 0) / a (p₀.1 0) = 1 ∧
      paperFRW_X a 0 N f p₀ = 3 ∧ -3 * (1 : ℝ) * (deriv a (p₀.1 0) / a (p₀.1 0)) = -3 ∧
      paperFRW_X a 0 N f p₀ ≠ -3 * (1 : ℝ) * (deriv a (p₀.1 0) / a (p₀.1 0)) ∧
      paperFRW_rhoDE a 0 N f p₀ = -(1 / 2) ∧ eq588 = 1 ∧
      paperFRW_rhoDE a 0 N f p₀ ≠ eq588 ∧ rhoDE_true (flrwBaseMetric a 0) N f p₀ = -(9 / 2) ∧
      rhoDE_true (flrwBaseMetric a 0) N f p₀ ≠ eq588 ∧
      rhoDE_true (flrwBaseMetric a 0) N f p₀ ≠ paperFRW_rhoDE a 0 N f p₀ ∧
      paperFRW_pDE a 0 N f p₀ = -(1 / 4) ∧ eq590 = -(3 / 4) ∧
      paperFRW_pDE a 0 N f p₀ ≠ eq590 ∧ pDE_true (flrwBaseMetric a 0) N f p₀ = 3 ∧
      pDE_true (flrwBaseMetric a 0) N f p₀ ≠ eq590 ∧
      pDE_true (flrwBaseMetric a 0) N f p₀ ≠ paperFRW_pDE a 0 N f p₀ := by
  intro a N x₀ p₀ f eq588 eq590
  obtain ⟨hx₀, ⟨hk₀, hr₀, hsin₀⟩, ha2₀, hdiff₀, ha₀, hbm₀, hsymm₀, hnd₀, hN_int, hN_diff⟩ :=
    flrw_p0_standing p₀ N rfl rfl
  have hf_cd : ContDiffAt ℝ 2 f p₀ := by
    have hfun : f = fun q : Prod4 ↦ 1 * q.1 0 + 1 * q.2 0 + 0 * q.2 1 :=
      funext (linearConformalFactor_def 1 1 0)
    rw [hfun]
    exact ((contDiffAt_const.mul (contDiffAt_coord1 0 p₀)).add
      (contDiffAt_const.mul (contDiffAt_coord2 0 p₀))).add
      (contDiffAt_const.mul (contDiffAt_coord2 1 p₀))
  have hH : deriv a (p₀.1 0) / a (p₀.1 0) = 1 := by
    dsimp only [a]; rw [hx₀.1, Real.deriv_exp, Real.exp_zero, div_one]
  have ha_val : a (p₀.1 0) = 1 := by dsimp only [a]; rw [hx₀.1, Real.exp_zero]
  have hX : paperFRW_X a 0 N f p₀ = 3 := by dsimp only [N, f]; rw [paperFRW_X_linear, hH]; norm_num
  have hX_printed : -3 * (1 : ℝ) * (deriv a (p₀.1 0) / a (p₀.1 0)) = -3 := by rw [hH]; norm_num
  have hrho_pap : paperFRW_rhoDE a 0 N f p₀ = -(1 / 2) := by
    dsimp only [N, f]; rw [paperFRW_rhoDE_linear, hH, ha_val]; norm_num
  have heq588 : eq588 = 1 := by dsimp only [eq588]; rw [hH, ha_val]; norm_num
  have hrho_true : rhoDE_true (flrwBaseMetric a 0) N f p₀ = -(9 / 2) := by
    dsimp only [a, N, f]; rw [rhoDE_true_linear a 1 1 0 hdiff₀ ha₀ hr₀ hsin₀, hH, ha_val]; norm_num
  have hp_pap : paperFRW_pDE a 0 N f p₀ = -(1 / 4) := by
    dsimp only [N, f]; rw [paperFRW_pDE_linear, hH, ha_val]; norm_num
  have heq590 : eq590 = -(3 / 4) := by dsimp only [eq590]; rw [hH, ha_val]; norm_num
  have hp_true : pDE_true (flrwBaseMetric a 0) N f p₀ = 3 := by
    dsimp only [a, N, f]; rw [pDE_true_linear a 1 1 0 hdiff₀ ha₀ hr₀ hsin₀, hH, ha_val]; norm_num
  refine ⟨ha2₀, ha₀, hk₀, hr₀, hsin₀, hbm₀, hsymm₀, hnd₀, hN_int, hN_diff, hf_cd,
    hH, hX, hX_printed, by linarith, hrho_pap, heq588, by linarith, hrho_true, by linarith,
    by linarith, hp_pap, heq590, by linarith, hp_true, by linarith, by linarith⟩

end Section5Counterexamples

end Papers.arxiv_2308_13308
