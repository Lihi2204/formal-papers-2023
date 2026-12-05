module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alicia Cordero, Eva G. Villalba, Juan R.
   Torregrosa, Paula Triguero-Navarro, "Introducing memory to a family of multi-step
   multidimensional iterative methods with weight function", arXiv:2301.07991,
   https://arxiv.org/abs/2301.07991, DOI: https://doi.org/10.1016/j.exmath.2023.04.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonlinear Benchmark Systems and Dynamical-Plane Test Problems

Analytic properties, exact root characterizations, smoothness, and Fréchet-derivative
invertibility for the three nonlinear benchmark problems studied in Section 5 of A. Cordero,
E. G. Villalba, J. R. Torregrosa, and P. Triguero-Navarro, *Introducing memory to a family of
multi-step multidimensional iterative methods with weight function* (`arXiv:2301.07991`,
`arXiv:2301.07991v1`, *Expositiones Mathematicae*, 2023), formalized under standard Lean axioms.

## Main declarations

- **Cyclic trigonometric benchmark system**: `Papers.arxiv_2301_07991.trigBenchmarkSystem`
  (`_def`, `_apply`, `contDiff_trigBenchmarkSystem`),
  `Papers.arxiv_2301_07991.existsUnique_trigBenchmarkScalarRoot`,
  `Papers.arxiv_2301_07991.trigBenchmarkScalarRoot`,
  `Papers.arxiv_2301_07991.trigBenchmarkDiagRoot`,
  `Papers.arxiv_2301_07991.fderiv_trigBenchmarkSystem_apply`,
  `Papers.arxiv_2301_07991.isInvertible_fderiv_trigBenchmarkSystem_const`,
  `Papers.arxiv_2301_07991.isInvertible_fderiv_trigBenchmarkSystem_diagRoot`,
  `Papers.arxiv_2301_07991.exists_diag_root_trigBenchmarkSystem`.
- **Scalar complex cubic benchmark**: `Papers.arxiv_2301_07991.cubicBenchmarkPoly` (`_def`,
  `cubicBenchmarkPoly_eq_mul_factors`, `cubicBenchmarkPoly_eq_zero_iff`),
  `Papers.arxiv_2301_07991.contDiff_cubicBenchmarkPoly`,
  `Papers.arxiv_2301_07991.hasDerivAt_cubicBenchmarkPoly`,
  `Papers.arxiv_2301_07991.deriv_cubicBenchmarkPoly`,
  `Papers.arxiv_2301_07991.deriv_cubicBenchmarkPoly_ne_zero_of_eq_zero`,
  `Papers.arxiv_2301_07991.deriv_cubicBenchmarkPoly_two_ne_zero`,
  `Papers.arxiv_2301_07991.deriv_cubicBenchmarkPoly_root_add_ne_zero`,
  `Papers.arxiv_2301_07991.deriv_cubicBenchmarkPoly_root_sub_ne_zero`,
  `Papers.arxiv_2301_07991.isInvertible_fderiv_real_cubicBenchmarkPoly_of_eq_zero`.
- **Planar quadratic benchmark system**: `Papers.arxiv_2301_07991.quadBenchmarkSystem` (`_def`,
  `_apply`), `Papers.arxiv_2301_07991.quadBenchmarkRoot`,
  `Papers.arxiv_2301_07991.quadBenchmarkSystem_eq_zero_iff`,
  `Papers.arxiv_2301_07991.quadBenchmarkSystem_eq_zero_iff_exists_root`,
  `Papers.arxiv_2301_07991.contDiff_quadBenchmarkSystem`,
  `Papers.arxiv_2301_07991.fderiv_quadBenchmarkSystem_apply`,
  `Papers.arxiv_2301_07991.isInvertible_fderiv_quadBenchmarkSystem`,
  `Papers.arxiv_2301_07991.isInvertible_fderiv_quadBenchmarkSystem_root`.

## Source correspondence

Formalizes Section 5 of `Articulo_sinformato.tex`
(`arXiv:2301.07991`, `arXiv:2301.07991v1`, under standard Lean axioms):

- Section 5 (`lines 434–439`): cyclic nonlinear system `x_i sin(x_{i+1}) - 1 = 0` on `ℝ^n`, its
  unique constant-coordinate root in `(1, π / 2)`, smoothness, and Jacobian invertibility.
- Section 5.1 (`line 488`): complex cubic equation `p₁(z) = (z - 1)³ - 1 = 0`, its exact root set
  `{2, (1 + i√3)/2, (1 - i√3)/2}`, and simplicity of all three roots.
- Section 5.1 (`lines 490–494`): planar quadratic system `p₂(x, y) = (x² - 1, y² - 1) = 0` on
  `ℝ²`, its four exact roots `(±1, ±1)`, smoothness, and Fréchet-derivative invertibility.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_07991

open Set
open scoped ContDiff Topology

/-! ### 1. Cyclic Trigonometric Nonlinear Benchmark System -/

section TrigBenchmark

/-- The `n`-dimensional cyclic trigonometric benchmark map `F : ℝ^n → ℝ^n` with coordinates
`F_i(x) = x_i sin(x_{(i + 1) mod n}) - 1`. -/
noncomputable def trigBenchmarkSystem (n : ℕ) [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ x i * Real.sin (x ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩) - 1

/-- Definitional equation for `trigBenchmarkSystem`. -/
theorem trigBenchmarkSystem_def (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    trigBenchmarkSystem n x = WithLp.toLp 2 fun i ↦
      x i * Real.sin (x ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩) - 1 := rfl

@[simp] theorem trigBenchmarkSystem_apply (n : ℕ) [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    trigBenchmarkSystem n x i =
      x i * Real.sin (x ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩) - 1 := rfl

/-- Real-analytic (`C^ω`) smoothness of `trigBenchmarkSystem n` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_trigBenchmarkSystem (n : ℕ) [NeZero n] :
    ContDiff ℝ ⊤ (trigBenchmarkSystem n) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  simpa [trigBenchmarkSystem_apply, j] using
    ((contDiff_piLp_apply 2 (i := i)).mul
      (Real.contDiff_sin.comp (contDiff_piLp_apply 2 (i := j)))).sub contDiff_const

/-- Evaluation of `trigBenchmarkSystem n` at a constant-coordinate vector `(c, …, c)` vanishes if
and only if `c * Real.sin c = 1`. -/
theorem trigBenchmarkSystem_const_eq_zero_iff (n : ℕ) [NeZero n] (c : ℝ) :
    trigBenchmarkSystem n (WithLp.toLp 2 fun _ : Fin n ↦ c) = 0 ↔ c * Real.sin c = 1 := by
  refine ⟨fun h ↦ ?_, fun hc ↦ by ext i; simp [hc]⟩
  simpa [sub_eq_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, NeZero.pos n⟩) h

private lemma strictMonoOn_id_mul_sin :
    StrictMonoOn (fun c : ℝ ↦ c * Real.sin c) (Icc 1 (Real.pi / 2)) := by
  intro x hx y hy hxy
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hsin_x_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx_pos (hx.2.trans_lt (by linarith))
  have hsin_lt : Real.sin x < Real.sin y :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1]) hy.2 hxy
  calc x * Real.sin x < y * Real.sin x := mul_lt_mul_of_pos_right hxy hsin_x_pos
    _ < y * Real.sin y := mul_lt_mul_of_pos_left hsin_lt (hx_pos.trans hxy)

/-- Existence and uniqueness of the scalar root `c ∈ (1, π / 2)` satisfying `c * Real.sin c = 1`. -/
theorem existsUnique_trigBenchmarkScalarRoot :
    ∃! c : ℝ, c ∈ Ioo 1 (Real.pi / 2) ∧ c * Real.sin c = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1_lt : (1 : ℝ) < Real.pi / 2 := lt_of_le_of_ne Real.one_le_pi_div_two fun h ↦
    Real.cos_one_pos.ne' (by rw [h, Real.cos_pi_div_two])
  let g : ℝ → ℝ := fun c ↦ c * Real.sin c
  have hcont : ContinuousOn g (Icc 1 (Real.pi / 2)) :=
    (continuous_id.mul Real.continuous_sin).continuousOn
  have hg1 : g 1 < 1 := by
    have hsin1 : Real.sin 1 < Real.sin (Real.pi / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl h1_lt
    simpa [g, Real.sin_pi_div_two] using hsin1
  have hgpi : 1 < g (Real.pi / 2) := by simpa [g, Real.sin_pi_div_two] using h1_lt
  obtain ⟨c, hc_Icc, hgc⟩ := intermediate_value_Icc h1_lt.le hcont ⟨hg1.le, hgpi.le⟩
  have hc_gt1 : 1 < c := lt_of_le_of_ne hc_Icc.1 fun h ↦ by subst h; linarith
  have hc_lt : c < Real.pi / 2 := lt_of_le_of_ne hc_Icc.2 fun h ↦ by subst h; linarith
  refine ⟨c, ⟨⟨hc_gt1, hc_lt⟩, hgc⟩, fun y ⟨hy_Ioo, hgy⟩ ↦ ?_⟩
  exact strictMonoOn_id_mul_sin.injOn (Ioo_subset_Icc_self hy_Ioo) hc_Icc (hgy.trans hgc.symm)

/-- The unique scalar root `c ∈ (1, π / 2)` of `c * Real.sin c = 1` (`c ≈ 1.11415714087193`). -/
noncomputable def trigBenchmarkScalarRoot : ℝ := existsUnique_trigBenchmarkScalarRoot.choose

/-- `trigBenchmarkScalarRoot` lies strictly between `1` and `π / 2`. -/
theorem trigBenchmarkScalarRoot_mem_Ioo : trigBenchmarkScalarRoot ∈ Ioo 1 (Real.pi / 2) :=
  existsUnique_trigBenchmarkScalarRoot.choose_spec.1.1

@[simp] theorem trigBenchmarkScalarRoot_mul_sin :
    trigBenchmarkScalarRoot * Real.sin trigBenchmarkScalarRoot = 1 :=
  existsUnique_trigBenchmarkScalarRoot.choose_spec.1.2

/-- Any `c ∈ (1, π / 2)` satisfying `c * Real.sin c = 1` equals `trigBenchmarkScalarRoot`. -/
theorem eq_trigBenchmarkScalarRoot_of_mem_Ioo {c : ℝ} (hc : c ∈ Ioo 1 (Real.pi / 2))
    (heq : c * Real.sin c = 1) : c = trigBenchmarkScalarRoot :=
  existsUnique_trigBenchmarkScalarRoot.choose_spec.2 c ⟨hc, heq⟩

/-- Constant-coordinate root vector `(c, …, c) ∈ EuclideanSpace ℝ (Fin n)` of
`trigBenchmarkSystem n`, where `c = trigBenchmarkScalarRoot`. -/
noncomputable def trigBenchmarkDiagRoot (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun _ ↦ trigBenchmarkScalarRoot

/-- Definitional equation for `trigBenchmarkDiagRoot`. -/
theorem trigBenchmarkDiagRoot_def (n : ℕ) :
    trigBenchmarkDiagRoot n = WithLp.toLp 2 fun _ ↦ trigBenchmarkScalarRoot := rfl

@[simp] theorem trigBenchmarkDiagRoot_apply (n : ℕ) (i : Fin n) :
    trigBenchmarkDiagRoot n i = trigBenchmarkScalarRoot := rfl

@[simp] theorem trigBenchmarkSystem_diagRoot (n : ℕ) [NeZero n] :
    trigBenchmarkSystem n (trigBenchmarkDiagRoot n) = 0 :=
  (trigBenchmarkSystem_const_eq_zero_iff n trigBenchmarkScalarRoot).mpr
    trigBenchmarkScalarRoot_mul_sin

private def cyclicShiftEquiv (n : ℕ) [NeZero n] : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  invFun i :=
    if h : i.val = 0 then ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    else ⟨i.val - 1, by omega⟩
  left_inv i := by
    ext
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt i.isLt) with h | h
    · have h' : i.val + 1 = n := h
      have hmod : (i.val + 1) % n = 0 := by rw [h', Nat.mod_self]
      simp [hmod]; omega
    · simp [Nat.mod_eq_of_lt h]
  right_inv i := by
    ext
    by_cases h : i.val = 0
    · simp [h, Nat.sub_add_cancel (NeZero.pos n)]
    · have hsub : i.val - 1 + 1 = i.val := by omega
      simp [h, hsub, Nat.mod_eq_of_lt i.isLt]

private noncomputable def cyclicShiftCLM (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (cyclicShiftEquiv n).symm).toContinuousLinearMap

private lemma cyclicShiftCLM_apply (n : ℕ) [NeZero n] (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    cyclicShiftCLM n v i = v ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := rfl

private lemma norm_cyclicShiftCLM_le (n : ℕ) [NeZero n] : ‖cyclicShiftCLM n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [cyclicShiftCLM]

private noncomputable def trigJacCLM (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 fun i ↦
    v i * Real.sin (x (cyclicShiftEquiv n i)) +
      x i * Real.cos (x (cyclicShiftEquiv n i)) * v (cyclicShiftEquiv n i)
  map_add' u v := by ext i; simp; ring
  map_smul' c v := by ext i; simp; ring
  cont := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    ((PiLp.continuous_apply 2 _ i).mul continuous_const).add
      (continuous_const.mul (PiLp.continuous_apply 2 _ (cyclicShiftEquiv n i)))

private lemma hasFDerivAt_trigBenchmarkSystem (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (trigBenchmarkSystem n) (trigJacCLM n x) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  intro i
  rw [hasFDerivWithinAt_univ]
  let j : Fin n := cyclicShiftEquiv n i
  have hi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) (PiLp.proj (𝕜 := ℝ) 2 _ i) x :=
    PiLp.hasFDerivAt_apply 2 x i
  have hj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) (PiLp.proj (𝕜 := ℝ) 2 _ j) x :=
    PiLp.hasFDerivAt_apply 2 x j
  have hsin := (Real.hasDerivAt_sin (x j)).comp_hasFDerivAt x hj
  refine ((hi.mul hsin).sub_const (1 : ℝ)).congr_fderiv ?_
  ext v; simp [trigJacCLM, j]; ring

/-- Coordinate formula for the Fréchet derivative of `trigBenchmarkSystem n` at any `x`. -/
theorem fderiv_trigBenchmarkSystem_apply (n : ℕ) [NeZero n]
    (x v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ (trigBenchmarkSystem n) x v i =
      v i * Real.sin (x ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩) +
        x i * Real.cos (x ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩) *
          v ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  rw [(hasFDerivAt_trigBenchmarkSystem n x).fderiv]; rfl

/-- At any constant-coordinate vector `(c, …, c)` with `c ∈ (0, π / 2)`, the Fréchet derivative of
`trigBenchmarkSystem n` is invertible for every `n ≥ 1` (since `0 < c cos c < sin c`). -/
theorem isInvertible_fderiv_trigBenchmarkSystem_const (n : ℕ) [NeZero n] {c : ℝ}
    (hc : c ∈ Ioo 0 (Real.pi / 2)) :
    (fderiv ℝ (trigBenchmarkSystem n) (WithLp.toLp 2 fun _ : Fin n ↦ c)).IsInvertible := by
  let α : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ c
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_pos : 0 < Real.sin c :=
    Real.sin_pos_of_pos_of_lt_pi hc.1 (hc.2.trans (by linarith))
  have hcos_pos : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1], hc.2⟩
  have htan : c < Real.sin c / Real.cos c := by
    rw [← Real.tan_eq_sin_div_cos]; exact Real.lt_tan hc.1 hc.2
  have hdom : c * Real.cos c < Real.sin c := (lt_div_iff₀ hcos_pos).mp htan
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Real.sin c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hsurj : Function.Surjective L := fun y ↦
    ⟨(Real.sin c)⁻¹ • y, by simp [L, smul_smul, inv_mul_cancel₀ hsin_pos.ne']⟩
  have hcoercive : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ (Real.sin c)⁻¹ * ‖L v‖ := fun v ↦ by
    rw [show L v = Real.sin c • v from rfl, norm_smul, Real.norm_of_nonneg hsin_pos.le, ← mul_assoc,
      inv_mul_cancel₀ hsin_pos.ne', one_mul]
  have hsub_eq : fderiv ℝ (trigBenchmarkSystem n) α - L =
      (c * Real.cos c) • cyclicShiftCLM n := by
    ext v i
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      fderiv_trigBenchmarkSystem_apply, cyclicShiftCLM_apply, α, L]
    ring
  have hdiff_norm : ‖fderiv ℝ (trigBenchmarkSystem n) α - L‖ ≤ c * Real.cos c := by
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg (mul_nonneg hc.1.le hcos_pos.le)]
    exact mul_le_of_le_one_right (mul_nonneg hc.1.le hcos_pos.le) (norm_cyclicShiftCLM_le n)
  refine ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt hsurj hcoercive ?_
  calc (Real.sin c)⁻¹ * ‖fderiv ℝ (trigBenchmarkSystem n) α - L‖
      ≤ (Real.sin c)⁻¹ * (c * Real.cos c) :=
        mul_le_mul_of_nonneg_left hdiff_norm (inv_nonneg.mpr hsin_pos.le)
    _ < (Real.sin c)⁻¹ * Real.sin c := mul_lt_mul_of_pos_left hdom (inv_pos.mpr hsin_pos)
    _ = 1 := inv_mul_cancel₀ hsin_pos.ne'

/-- Invertibility of the Fréchet derivative of `trigBenchmarkSystem n` at `trigBenchmarkDiagRoot n`
for every nonzero dimension `n`. -/
theorem isInvertible_fderiv_trigBenchmarkSystem_diagRoot (n : ℕ) [NeZero n] :
    (fderiv ℝ (trigBenchmarkSystem n) (trigBenchmarkDiagRoot n)).IsInvertible := by
  have hc := trigBenchmarkScalarRoot_mem_Ioo
  exact isInvertible_fderiv_trigBenchmarkSystem_const n ⟨zero_lt_one.trans hc.1, hc.2⟩

/-- Existence of the constant-coordinate root `α = (c, …, c)` of `trigBenchmarkSystem n` with
`1 < c < π / 2`, `c * Real.sin c = 1`, and invertible Fréchet derivative in every dimension
`n ≥ 1` (in particular for `n = 2`, `n = 15`, and `n = 100`). -/
theorem exists_diag_root_trigBenchmarkSystem (n : ℕ) [NeZero n] :
    ∃ c : ℝ, (1 < c ∧ c < Real.pi / 2) ∧ c * Real.sin c = 1 ∧
      trigBenchmarkSystem n (WithLp.toLp 2 fun _ : Fin n ↦ c) = 0 ∧
      (fderiv ℝ (trigBenchmarkSystem n) (WithLp.toLp 2 fun _ : Fin n ↦ c)).IsInvertible :=
  ⟨trigBenchmarkScalarRoot, trigBenchmarkScalarRoot_mem_Ioo, trigBenchmarkScalarRoot_mul_sin,
    trigBenchmarkSystem_diagRoot n, isInvertible_fderiv_trigBenchmarkSystem_diagRoot n⟩

end TrigBenchmark

/-! ### 2. Scalar Complex Cubic Benchmark `p₁(z) = (z - 1)³ - 1` -/

section CubicBenchmark

/-- Complex cubic dynamical-plane benchmark `p₁(z) = (z - 1)³ - 1`. -/
noncomputable def cubicBenchmarkPoly (z : ℂ) : ℂ := (z - 1) ^ 3 - 1

/-- Definitional equation for `cubicBenchmarkPoly`. -/
theorem cubicBenchmarkPoly_def (z : ℂ) : cubicBenchmarkPoly z = (z - 1) ^ 3 - 1 := rfl

/-- Linear factorization of `cubicBenchmarkPoly` over `ℂ` into its three exact roots `2`,
`(1 + i√3)/2`, and `(1 - i√3)/2`. -/
theorem cubicBenchmarkPoly_eq_mul_factors (z : ℂ) :
    cubicBenchmarkPoly z =
      (z - 2) * (z - (1 + Complex.I * Real.sqrt 3) / 2) *
        (z - (1 - Complex.I * Real.sqrt 3) / 2) := by
  have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hquad : (z - (1 + Complex.I * Real.sqrt 3) / 2) *
      (z - (1 - Complex.I * Real.sqrt 3) / 2) = z ^ 2 - z + 1 := by
    calc (z - (1 + Complex.I * Real.sqrt 3) / 2) * (z - (1 - Complex.I * Real.sqrt 3) / 2)
        = (z - 1 / 2) ^ 2 - Complex.I ^ 2 * ((Real.sqrt 3 : ℂ)) ^ 2 / 4 := by ring
      _ = z ^ 2 - z + 1 := by rw [Complex.I_sq, hsq3]; ring
  rw [cubicBenchmarkPoly_def, mul_assoc, hquad]; ring

/-- Complete root characterization for `cubicBenchmarkPoly`: `p₁(z) = 0` if and only if `z = 2`,
`z = (1 + i√3)/2`, or `z = (1 - i√3)/2`. -/
theorem cubicBenchmarkPoly_eq_zero_iff (z : ℂ) :
    cubicBenchmarkPoly z = 0 ↔
      z = 2 ∨ z = (1 + Complex.I * Real.sqrt 3) / 2 ∨ z = (1 - Complex.I * Real.sqrt 3) / 2 := by
  rw [cubicBenchmarkPoly_eq_mul_factors, mul_assoc, mul_eq_zero, mul_eq_zero, sub_eq_zero,
    sub_eq_zero, sub_eq_zero]

@[simp] theorem cubicBenchmarkPoly_two : cubicBenchmarkPoly 2 = 0 :=
  (cubicBenchmarkPoly_eq_zero_iff 2).mpr (Or.inl rfl)

@[simp] theorem cubicBenchmarkPoly_root_add :
    cubicBenchmarkPoly ((1 + Complex.I * Real.sqrt 3) / 2) = 0 :=
  (cubicBenchmarkPoly_eq_zero_iff _).mpr (Or.inr (Or.inl rfl))

@[simp] theorem cubicBenchmarkPoly_root_sub :
    cubicBenchmarkPoly ((1 - Complex.I * Real.sqrt 3) / 2) = 0 :=
  (cubicBenchmarkPoly_eq_zero_iff _).mpr (Or.inr (Or.inr rfl))

/-- Complex-analytic (`C^ω`) smoothness of `cubicBenchmarkPoly`. -/
theorem contDiff_cubicBenchmarkPoly : ContDiff ℂ ⊤ cubicBenchmarkPoly := by
  change ContDiff ℂ ⊤ (fun z : ℂ ↦ (z - 1) ^ 3 - 1)
  exact ((contDiff_id.sub contDiff_const).pow 3).sub contDiff_const

/-- Complex derivative `p₁'(z) = 3 (z - 1)²` of `cubicBenchmarkPoly` at every `z : ℂ`. -/
theorem hasDerivAt_cubicBenchmarkPoly (z : ℂ) :
    HasDerivAt cubicBenchmarkPoly (3 * (z - 1) ^ 2) z := by
  change HasDerivAt (fun w : ℂ ↦ (w - 1) ^ 3 - 1) (3 * (z - 1) ^ 2) z
  simpa using (((hasDerivAt_id z).sub_const (1 : ℂ)).pow 3).sub_const (1 : ℂ)

@[simp] theorem deriv_cubicBenchmarkPoly (z : ℂ) :
    deriv cubicBenchmarkPoly z = 3 * (z - 1) ^ 2 :=
  (hasDerivAt_cubicBenchmarkPoly z).deriv

/-- Every root of `cubicBenchmarkPoly` is simple: `cubicBenchmarkPoly r = 0` implies
`deriv cubicBenchmarkPoly r ≠ 0`. -/
theorem deriv_cubicBenchmarkPoly_ne_zero_of_eq_zero {r : ℂ} (hr : cubicBenchmarkPoly r = 0) :
    deriv cubicBenchmarkPoly r ≠ 0 := by
  rw [deriv_cubicBenchmarkPoly]
  have hpow : (r - 1) ^ 3 = 1 := sub_eq_zero.mp hr
  have hne : r - 1 ≠ 0 := fun h0 ↦ by simp [h0] at hpow
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hne)

/-- Nonvanishing of `deriv cubicBenchmarkPoly` at the real root `2`. -/
theorem deriv_cubicBenchmarkPoly_two_ne_zero : deriv cubicBenchmarkPoly 2 ≠ 0 :=
  deriv_cubicBenchmarkPoly_ne_zero_of_eq_zero cubicBenchmarkPoly_two

/-- Nonvanishing of `deriv cubicBenchmarkPoly` at the complex root `(1 + i√3)/2`. -/
theorem deriv_cubicBenchmarkPoly_root_add_ne_zero :
    deriv cubicBenchmarkPoly ((1 + Complex.I * Real.sqrt 3) / 2) ≠ 0 :=
  deriv_cubicBenchmarkPoly_ne_zero_of_eq_zero cubicBenchmarkPoly_root_add

/-- Nonvanishing of `deriv cubicBenchmarkPoly` at the complex root `(1 - i√3)/2`. -/
theorem deriv_cubicBenchmarkPoly_root_sub_ne_zero :
    deriv cubicBenchmarkPoly ((1 - Complex.I * Real.sqrt 3) / 2) ≠ 0 :=
  deriv_cubicBenchmarkPoly_ne_zero_of_eq_zero cubicBenchmarkPoly_root_sub

/-- Viewed as a real Banach-space map `ℂ → ℂ`, `cubicBenchmarkPoly` has an invertible real Fréchet
derivative at each of its roots. -/
theorem isInvertible_fderiv_real_cubicBenchmarkPoly_of_eq_zero {r : ℂ}
    (hr : cubicBenchmarkPoly r = 0) : (fderiv ℝ cubicBenchmarkPoly r).IsInvertible := by
  let w : ℂ := 3 * (r - 1) ^ 2
  have hw : w ≠ 0 := by simpa [w] using deriv_cubicBenchmarkPoly_ne_zero_of_eq_zero hr
  have hfderiv : HasFDerivAt cubicBenchmarkPoly
      (((ContinuousLinearMap.id ℂ ℂ).smulRight w).restrictScalars ℝ) r :=
    (hasDerivAt_cubicBenchmarkPoly r).hasFDerivAt.restrictScalars ℝ
  let e : ℂ ≃L[ℝ] ℂ :=
    { toLinearEquiv :=
        { toFun := fun u ↦ u * w
          map_add' := fun u v ↦ add_mul u v w
          map_smul' := fun c u ↦ by simp [Algebra.smul_def, mul_assoc]
          invFun := fun u ↦ u * w⁻¹
          left_inv := fun u ↦ by simp [mul_assoc, mul_inv_cancel₀ hw]
          right_inv := fun u ↦ by simp [mul_assoc, inv_mul_cancel₀ hw] }
      continuous_toFun := continuous_id.mul continuous_const
      continuous_invFun := continuous_id.mul continuous_const }
  rw [hfderiv.fderiv]
  exact ⟨e, by ext u; simp [e]⟩

end CubicBenchmark

/-! ### 3. Planar Quadratic Nonlinear System `p₂(x, y) = (x² - 1, y² - 1)` -/

section QuadBenchmark

/-- Planar quadratic benchmark map `p₂(x₀, x₁) = (x₀² - 1, x₁² - 1)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadBenchmarkSystem (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ (x i) ^ 2 - 1

/-- Definitional equation for `quadBenchmarkSystem`. -/
theorem quadBenchmarkSystem_def (x : EuclideanSpace ℝ (Fin 2)) :
    quadBenchmarkSystem x = WithLp.toLp 2 fun i ↦ (x i) ^ 2 - 1 := rfl

@[simp] theorem quadBenchmarkSystem_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    quadBenchmarkSystem x i = (x i) ^ 2 - 1 := rfl

/-- Parameterization of the four exact roots `(-1, -1)`, `(-1, 1)`, `(1, -1)`, `(1, 1)` of
`quadBenchmarkSystem` by sign flags `(s₀, s₁) : Bool × Bool` (`false ↦ -1`, `true ↦ 1`). -/
noncomputable def quadBenchmarkRoot (s₀ s₁ : Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if s₀ then (1 : ℝ) else -1, if s₁ then (1 : ℝ) else -1]

/-- Definitional equation for `quadBenchmarkRoot`. -/
theorem quadBenchmarkRoot_def (s₀ s₁ : Bool) :
    quadBenchmarkRoot s₀ s₁ =
      WithLp.toLp 2 ![if s₀ then (1 : ℝ) else -1, if s₁ then (1 : ℝ) else -1] := rfl

@[simp] theorem quadBenchmarkRoot_zero (s₀ s₁ : Bool) :
    quadBenchmarkRoot s₀ s₁ 0 = if s₀ then 1 else -1 := rfl

@[simp] theorem quadBenchmarkRoot_one (s₀ s₁ : Bool) :
    quadBenchmarkRoot s₀ s₁ 1 = if s₁ then 1 else -1 := rfl

@[simp] theorem quadBenchmarkSystem_root (s₀ s₁ : Bool) :
    quadBenchmarkSystem (quadBenchmarkRoot s₀ s₁) = 0 := by
  ext i; fin_cases i <;> cases s₀ <;> cases s₁ <;> simp

/-- The four roots `quadBenchmarkRoot s₀ s₁` indexed by `Bool × Bool` are pairwise distinct. -/
theorem quadBenchmarkRoot_injective :
    Function.Injective (fun p : Bool × Bool ↦ quadBenchmarkRoot p.1 p.2) := by
  rintro ⟨a₀, a₁⟩ ⟨b₀, b₁⟩ h
  have h0 : quadBenchmarkRoot a₀ a₁ 0 = quadBenchmarkRoot b₀ b₁ 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 : quadBenchmarkRoot a₀ a₁ 1 = quadBenchmarkRoot b₀ b₁ 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  cases a₀ <;> cases b₀ <;> cases a₁ <;> cases b₁ <;> simp at h0 h1 ⊢ <;> linarith

/-- Coordinate characterization of the zero set of `quadBenchmarkSystem`:
`quadBenchmarkSystem x = 0` iff `x 0 ∈ {1, -1}` and `x 1 ∈ {1, -1}`. -/
theorem quadBenchmarkSystem_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    quadBenchmarkSystem x = 0 ↔ (x 0 = 1 ∨ x 0 = -1) ∧ (x 1 = 1 ∨ x 1 = -1) := by
  constructor
  · intro h
    have h0 : (x 0) ^ 2 - 1 = 0 := by simpa using congrArg (fun v ↦ v 0) h
    have h1 : (x 1) ^ 2 - 1 = 0 := by simpa using congrArg (fun v ↦ v 1) h
    exact ⟨sq_eq_one_iff.mp (sub_eq_zero.mp h0), sq_eq_one_iff.mp (sub_eq_zero.mp h1)⟩
  · rintro ⟨h0, h1⟩
    ext i; fin_cases i
    · rcases h0 with h0 | h0 <;> simp [h0]
    · rcases h1 with h1 | h1 <;> simp [h1]

/-- Every zero of `quadBenchmarkSystem` is one of the four vectors `quadBenchmarkRoot s₀ s₁`. -/
theorem quadBenchmarkSystem_eq_zero_iff_exists_root (x : EuclideanSpace ℝ (Fin 2)) :
    quadBenchmarkSystem x = 0 ↔ ∃ s₀ s₁ : Bool, x = quadBenchmarkRoot s₀ s₁ := by
  rw [quadBenchmarkSystem_eq_zero_iff]
  constructor
  · rintro ⟨h0 | h0, h1 | h1⟩
    · refine ⟨true, true, ?_⟩; ext i; fin_cases i <;> simp [h0, h1]
    · refine ⟨true, false, ?_⟩; ext i; fin_cases i <;> simp [h0, h1]
    · refine ⟨false, true, ?_⟩; ext i; fin_cases i <;> simp [h0, h1]
    · refine ⟨false, false, ?_⟩; ext i; fin_cases i <;> simp [h0, h1]
  · rintro ⟨s₀, s₁, rfl⟩; cases s₀ <;> cases s₁ <;> simp

/-- Real-analytic (`C^ω`) smoothness of `quadBenchmarkSystem` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_quadBenchmarkSystem : ContDiff ℝ ⊤ quadBenchmarkSystem := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  simpa [quadBenchmarkSystem_apply] using
    ((contDiff_piLp_apply 2 (i := i)).pow 2).sub contDiff_const

private noncomputable def diagFinTwoCLM (d : Fin 2 → ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ d i * v i
  map_add' u v := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp [mul_left_comm]
  cont := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    continuous_const.mul (PiLp.continuous_apply 2 _ i)

private lemma hasFDerivAt_quadBenchmarkSystem (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt quadBenchmarkSystem (diagFinTwoCLM fun i ↦ 2 * x i) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  intro i
  rw [hasFDerivWithinAt_univ]
  have hi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) (PiLp.proj (𝕜 := ℝ) 2 _ i) x :=
    PiLp.hasFDerivAt_apply 2 x i
  refine ((hi.pow 2).sub_const (1 : ℝ)).congr_fderiv ?_
  ext v; simp [diagFinTwoCLM]

/-- Coordinate formula for the Fréchet derivative of `quadBenchmarkSystem`:
`(fderiv ℝ quadBenchmarkSystem x v) i = 2 * x i * v i`. -/
theorem fderiv_quadBenchmarkSystem_apply (x v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    fderiv ℝ quadBenchmarkSystem x v i = 2 * x i * v i := by
  rw [(hasFDerivAt_quadBenchmarkSystem x).fderiv]; rfl

/-- At every root `α` of `quadBenchmarkSystem`, the Fréchet derivative
`fderiv ℝ quadBenchmarkSystem α` is invertible. -/
theorem isInvertible_fderiv_quadBenchmarkSystem {α : EuclideanSpace ℝ (Fin 2)}
    (hroot : quadBenchmarkSystem α = 0) :
    (fderiv ℝ quadBenchmarkSystem α).IsInvertible := by
  have hcoords := (quadBenchmarkSystem_eq_zero_iff α).mp hroot
  have hne : ∀ i : Fin 2, α i ≠ 0 := fun i ↦ by
    fin_cases i
    · rcases hcoords.1 with h0 | h0 <;> simp [h0]
    · rcases hcoords.2 with h1 | h1 <;> simp [h1]
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toLinearEquiv :=
        { toFun := diagFinTwoCLM fun i ↦ 2 * α i
          map_add' := (diagFinTwoCLM _).map_add'
          map_smul' := (diagFinTwoCLM _).map_smul'
          invFun := diagFinTwoCLM fun i ↦ (2 * α i)⁻¹
          left_inv := fun v ↦ by
            ext i; have hi := hne i
            simp only [diagFinTwoCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
              AddHom.coe_mk, PiLp.toLp_apply]
            field_simp
          right_inv := fun v ↦ by
            ext i; have hi := hne i
            simp only [diagFinTwoCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
              AddHom.coe_mk, PiLp.toLp_apply]
            field_simp }
      continuous_toFun := (diagFinTwoCLM _).cont
      continuous_invFun := (diagFinTwoCLM _).cont }
  rw [(hasFDerivAt_quadBenchmarkSystem α).fderiv]
  exact ⟨e, rfl⟩

/-- Invertibility of `fderiv ℝ quadBenchmarkSystem` at each of the four roots
`quadBenchmarkRoot s₀ s₁`. -/
theorem isInvertible_fderiv_quadBenchmarkSystem_root (s₀ s₁ : Bool) :
    (fderiv ℝ quadBenchmarkSystem (quadBenchmarkRoot s₀ s₁)).IsInvertible :=
  isInvertible_fderiv_quadBenchmarkSystem (quadBenchmarkSystem_root s₀ s₁)

end QuadBenchmark

end Papers.arxiv_2301_07991
