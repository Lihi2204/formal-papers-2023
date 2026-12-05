module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2312_16585.HermiteExpansion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Kinetic Transport Operator, Velocity Recurrence, Closure, and Moment System

Formalization of the dimensionless kinetic transport operator (`\eqref{eq:Boltz}`), the
multivariate Hermite velocity-multiplication recurrence (`\eqref{eq:recur}`), quantum BGK
collision coefficients (`\eqref{eq:exp_Q}`) and macroscopic moment conservation, Grad moment
closure (`\eqref{eq:closure}`), and the Galerkin and pointwise derivations of the Hermite moment
PDE system (`\eqref{eq:moment}`, `\eqref{eq:moment1}`) of Li, Lu, and Wang
(`arXiv:2312.16585v1`), proved under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2312_16585`:

* Velocity recurrence & flux: `aeval_hermite_mul_X`, `coord_mul_hermitePolyMV`,
  `coord_mul_hermitePolyMV_ite`, `hermitePolyMV_mul_coord_paper_erratum_counterexample`,
  `coord_mul_hermiteBasisFun`, `hermiteCoeff_coord_mul`.
* BGK collision coefficients & conservation: `hermiteBGKCollisionCoeff`,
  `hermiteCoeff_quantumBGKOp`, `hermiteCoeff_quantumBGKOp_zero_eq_zero`,
  `hermiteCoeff_quantumBGKOp_single_one_eq_zero`,
  `sum_hermiteCoeff_quantumBGKOp_single_two_eq_zero`,
  `exists_hermiteCoeff_quantumBGKOp_second_order_ne_zero`.
* Kinetic transport PDE, closure & Galerkin moment system: `kineticTransportLHS`,
  `kineticTransportLHS_eq_coord_sum`, `kineticTransportLHS_const_quantumMaxwellian`,
  `hermiteMomentFlux`, `hermiteCoeff_coord_mul_eq_hermiteMomentFlux`, `extendMomentZero`,
  `extendMomentZero_add_single_eq_zero_of_sum_eq`, `convectionMatrix`,
  `convectionMatrix_mulVec_eq_hermiteMomentFlux`,
  `convectionMatrix_mulVec_eq_hermiteMomentFlux_iff`, `hermiteSynthesis`,
  `hermiteCoeff_hermiteSynthesis`, `hermiteCoeff_kineticTransportLHS_hermiteSynthesis`,
  `galerkin_moment_system_of_kineticTransport`,
  `moment_system_of_pointwise_kineticTransport`.

## Source correspondence

* `article_ansatz.tex`: `\label{eq:Boltz}`.
* `article_model.tex`: `\eqref{eq:moment}`, `\eqref{eq:exp_Q}`,
  `\eqref{eq:recur}`, `\eqref{eq:closure}`, and `\eqref{eq:moment1}`.

## Formalization Notes

* `article_model.tex:85` (`\eqref{eq:recur}`): prints macroscopic velocity
  $u_d H_\alpha^{\overline{\mathbf{u}}, \overline{T}}$ instead of the expansion center
  $\overline{u}_d H_\alpha^{\overline{\mathbf{u}}, \overline{T}}$ used in `\eqref{eq:moment}`
  (`article_model.tex:73`). Witnessed on a genuine `MeasureTheory.globalMaxwellian` carrier by
  `hermitePolyMV_mul_coord_paper_erratum_counterexample` and repaired in
  `coord_mul_hermitePolyMV`.
-/

public section

open Filter Finset MeasureTheory Polynomial
open scoped Matrix Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2312_16585

/-! ### Section 1: Velocity-Multiplication Recurrence and Hermite Flux Identity -/

section VelocityRecurrence

variable {D : ℕ}

/-- One-dimensional probabilists' Hermite three-term multiplication recurrence:
$x \mathrm{He}_n(x) = \mathrm{He}_{n+1}(x) + n \mathrm{He}_{n-1}(x)$. -/
theorem aeval_hermite_mul_X (n : ℕ) (x : ℝ) :
    x * Polynomial.aeval x (Polynomial.hermite n) =
      Polynomial.aeval x (Polynomial.hermite (n + 1)) +
        (n : ℝ) * Polynomial.aeval x (Polynomial.hermite (n - 1)) := by
  have hsucc := congrArg (Polynomial.aeval x) (Polynomial.hermite_succ n)
  simp only [map_sub, map_mul, aeval_X] at hsucc
  cases n with
  | zero =>
    simp [Polynomial.hermite_zero] at hsucc ⊢
  | succ m =>
    have hderiv := congrArg (Polynomial.aeval x) (Polynomial.derivative_hermite_succ m)
    rw [map_nsmul, nsmul_eq_mul] at hderiv
    simp only [Nat.add_sub_cancel]
    push_cast at hderiv ⊢
    linarith

private lemma prod_erase_hermitePolyMV_eq {α β : Fin D → ℕ} (d : Fin D)
    (h : ∀ k : Fin D, k ≠ d → β k = α k) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    (∏ k ∈ Finset.univ.erase d,
        Polynomial.aeval ((v k - uBar k) / Real.sqrt TBar) (Polynomial.hermite (β k))) =
      ∏ k ∈ Finset.univ.erase d,
        Polynomial.aeval ((v k - uBar k) / Real.sqrt TBar) (Polynomial.hermite (α k)) :=
  Finset.prod_congr rfl fun k hk ↦ by rw [h k (Finset.ne_of_mem_erase hk)]

/-- Repaired multivariate Hermite velocity-multiplication recurrence `\eqref{eq:recur}` with
expansion center $\overline{u}_d$ for $\overline{T} > 0$:
$v_d H_\alpha^{\overline{\mathbf{u}}, \overline{T}}(\mathbf{v}) =
\sqrt{\overline{T}} H_{\alpha + e_d}^{\overline{\mathbf{u}}, \overline{T}}(\mathbf{v}) +
\overline{u}_d H_\alpha^{\overline{\mathbf{u}}, \overline{T}}(\mathbf{v}) +
\alpha_d \sqrt{\overline{T}}
H_{\alpha - e_d}^{\overline{\mathbf{u}}, \overline{T}}(\mathbf{v})$. -/
theorem coord_mul_hermitePolyMV (α : Fin D → ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    {TBar : ℝ} (hT : 0 < TBar) (d : Fin D) (v : EuclideanSpace ℝ (Fin D)) :
    v d * hermitePolyMV α uBar TBar v =
      Real.sqrt TBar * hermitePolyMV (α + Pi.single d 1) uBar TBar v +
        uBar d * hermitePolyMV α uBar TBar v +
        (α d : ℝ) * Real.sqrt TBar * hermitePolyMV (α - Pi.single d 1) uBar TBar v := by
  let s := Real.sqrt TBar
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  let x : ℝ := (v d - uBar d) / s
  have hvd : v d = s * x + uBar d := by dsimp [x]; field_simp [hs]; ring
  let P := ∏ k ∈ Finset.univ.erase d,
    Polynomial.aeval ((v k - uBar k) / s) (Polynomial.hermite (α k))
  have h0 : hermitePolyMV α uBar TBar v = Polynomial.aeval x (Polynomial.hermite (α d)) * P := by
    rw [hermitePolyMV_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
  have hadd : hermitePolyMV (α + (Pi.single d 1 : Fin D → ℕ)) uBar TBar v =
      Polynomial.aeval x (Polynomial.hermite (α d + 1)) * P := by
    rw [hermitePolyMV_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d),
      prod_erase_hermitePolyMV_eq d (α := α) (β := α + (Pi.single d 1 : Fin D → ℕ))
        (fun k hk ↦ by simp [Pi.single_eq_of_ne hk])]
    simp [x, s, P]
  have hsub : hermitePolyMV (α - (Pi.single d 1 : Fin D → ℕ)) uBar TBar v =
      Polynomial.aeval x (Polynomial.hermite (α d - 1)) * P := by
    rw [hermitePolyMV_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d),
      prod_erase_hermitePolyMV_eq d (α := α) (β := α - (Pi.single d 1 : Fin D → ℕ))
        (fun k hk ↦ by simp [Pi.single_eq_of_ne hk])]
    simp [x, s, P]
  rw [h0, hadd, hsub, hvd]
  change (s * x + uBar d) * (aeval x (hermite (α d)) * P) =
    s * (aeval x (hermite (α d + 1)) * P) + uBar d * (aeval x (hermite (α d)) * P) +
      (α d : ℝ) * s * (aeval x (hermite (α d - 1)) * P)
  have hrec := aeval_hermite_mul_X (α d) x
  linear_combination s * P * hrec

/-- Boundary-guarded form of `coord_mul_hermitePolyMV` isolating the `0 < α d` lower shift. -/
theorem coord_mul_hermitePolyMV_ite (α : Fin D → ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    {TBar : ℝ} (hT : 0 < TBar) (d : Fin D) (v : EuclideanSpace ℝ (Fin D)) :
    v d * hermitePolyMV α uBar TBar v =
      Real.sqrt TBar * hermitePolyMV (α + Pi.single d 1) uBar TBar v +
        uBar d * hermitePolyMV α uBar TBar v +
        if 0 < α d then
          (α d : ℝ) * Real.sqrt TBar * hermitePolyMV (α - Pi.single d 1) uBar TBar v
        else 0 := by
  rw [coord_mul_hermitePolyMV α uBar hT d v]
  split_ifs with h
  · rfl
  · simp [Nat.eq_zero_of_not_pos h]

/-- Genuine-carrier counterexample for `\eqref{eq:recur}` (`article_model.tex:85`): on `D = 1`
with `f = globalMaxwellian 1 u 1`, `u = EuclideanSpace.single 0 1`, `uBar = 0`, `TBar = 1`,
`α = 0`, and `v = 0`, the macroscopic velocity satisfies `macroVelocity f 0 = 1 ≠ 0 = uBar 0`
and replacing `uBar 0` by `macroVelocity f 0` violates the Hermite recurrence. -/
theorem hermitePolyMV_mul_coord_paper_erratum_counterexample :
    let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let uBar : EuclideanSpace ℝ (Fin 1) := 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := globalMaxwellian 1 u 1
    let v : EuclideanSpace ℝ (Fin 1) := 0
    macroVelocity f 0 = 1 ∧ uBar 0 = 0 ∧ macroVelocity f 0 ≠ uBar 0 ∧
      v 0 * hermitePolyMV (0 : Fin 1 → ℕ) uBar 1 v ≠
        Real.sqrt 1 * hermitePolyMV (Pi.single 0 1 : Fin 1 → ℕ) uBar 1 v +
          macroVelocity f 0 * hermitePolyMV (0 : Fin 1 → ℕ) uBar 1 v := by
  intro u uBar f v
  let z : ℝ := 1 * (2 * Real.pi * 1) ^ (-(1 : ℝ) / 2)
  have hf_eq : f = quantumMaxwellian z u 1 0 := by
    ext w; simpa [f, z] using (quantumMaxwellian_zero_eq_globalMaxwellian 1 u 1 w).symm
  have hz : 0 < z := by dsimp [z]; positivity
  have hθz : 0 < z⁻¹ + 0 := by positivity
  have hu : macroVelocity f 0 = 1 := by
    have hm := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0)
      (macroVelocity_quantumMaxwellian hz one_pos hθz u)
    rw [← hf_eq] at hm
    simpa [u] using hm
  have hubar : uBar 0 = 0 := by simp [uBar]
  refine ⟨hu, hubar, by linarith, ?_⟩
  rw [hu, hermitePolyMV_zero, hermitePolyMV_single]
  simp [v, uBar]

/-- Dual velocity-multiplication recurrence for `hermiteBasisFun` when `0 < TBar`. -/
theorem coord_mul_hermiteBasisFun (α : Fin D → ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    {TBar : ℝ} (hT : 0 < TBar) (d : Fin D) (v : EuclideanSpace ℝ (Fin D)) :
    v d * hermiteBasisFun α uBar TBar v =
      Real.sqrt TBar * hermiteBasisFun (α + Pi.single d 1) uBar TBar v +
        uBar d * hermiteBasisFun α uBar TBar v +
        (α d : ℝ) * Real.sqrt TBar * hermiteBasisFun (α - Pi.single d 1) uBar TBar v := by
  simp only [hermiteBasisFun_apply]
  have h := coord_mul_hermitePolyMV α uBar hT d v
  linear_combination globalMaxwellian 1 uBar TBar v * h

private lemma prod_factorial_add_single (α : Fin D → ℕ) (d : Fin D) :
    (∏ k : Fin D, (((α + (Pi.single d 1 : Fin D → ℕ)) k)! : ℝ)) =
      ((α d : ℝ) + 1) * ∏ k : Fin D, ((α k)! : ℝ) := by
  let e1 : Fin D → ℕ := Pi.single d 1
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (((α + e1) k)! : ℝ)) (Finset.mem_univ d),
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ ((α k)! : ℝ)) (Finset.mem_univ d)]
  have hrest : (∏ k ∈ Finset.univ.erase d, (((α + e1) k)! : ℝ)) =
      ∏ k ∈ Finset.univ.erase d, ((α k)! : ℝ) :=
    Finset.prod_congr rfl fun k hk ↦ by
      simp [e1, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, Pi.add_apply, show e1 d = 1 from Pi.single_eq_same d 1, Nat.factorial_succ]
  push_cast; ring

private lemma prod_factorial_sub_single {α : Fin D → ℕ} {d : Fin D} (hd : 0 < α d) :
    (∏ k : Fin D, ((α k)! : ℝ)) =
      (α d : ℝ) * ∏ k : Fin D, (((α - (Pi.single d 1 : Fin D → ℕ)) k)! : ℝ) := by
  let e1 : Fin D → ℕ := Pi.single d 1
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ((α k)! : ℝ)) (Finset.mem_univ d),
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ (((α - e1) k)! : ℝ)) (Finset.mem_univ d)]
  have hrest : (∏ k ∈ Finset.univ.erase d, (((α - e1) k)! : ℝ)) =
      ∏ k ∈ Finset.univ.erase d, ((α k)! : ℝ) :=
    Finset.prod_congr rfl fun k hk ↦ by
      simp [e1, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, Pi.sub_apply, show e1 d = 1 from Pi.single_eq_same d 1]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [hm, Nat.succ_sub_one, Nat.factorial_succ]
  push_cast; ring

/-- Exact Hermite moment velocity-flux identity underlying `\eqref{eq:moment}`: for `0 < TBar`,
the `α`-th Hermite coefficient of `v ↦ v d * f v` equals
`(α_d + 1) √T̄ f_{α + e_d} + ū_d f_α + √T̄ f_{α - e_d}` (with zero lower term when `α d = 0`). -/
theorem hermiteCoeff_coord_mul {uBar : EuclideanSpace ℝ (Fin D)} {TBar : ℝ} (hT : 0 < TBar)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (α : Fin D → ℕ) (d : Fin D)
    (hint_add : Integrable (fun v ↦ f v * hermitePolyMV (α + Pi.single d 1) uBar TBar v))
    (hint_cur : Integrable (fun v ↦ f v * hermitePolyMV α uBar TBar v))
    (hint_sub : Integrable (fun v ↦ f v * hermitePolyMV (α - Pi.single d 1) uBar TBar v)) :
    hermiteCoeff uBar TBar (fun v ↦ v d * f v) α =
      ((α d : ℝ) + 1) * Real.sqrt TBar * hermiteCoeff uBar TBar f (α + Pi.single d 1) +
        uBar d * hermiteCoeff uBar TBar f α +
        if 0 < α d then Real.sqrt TBar * hermiteCoeff uBar TBar f (α - Pi.single d 1) else 0 := by
  let Fα : ℝ := ∏ k : Fin D, ((α k)! : ℝ)
  have hFα : Fα ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  let t1 : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun v ↦ Real.sqrt TBar * (f v * hermitePolyMV (α + Pi.single d 1) uBar TBar v)
  let t2 : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun v ↦ uBar d * (f v * hermitePolyMV α uBar TBar v)
  let t3 : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun v ↦ ((α d : ℝ) * Real.sqrt TBar) * (f v * hermitePolyMV (α - Pi.single d 1) uBar TBar v)
  have hi1 : Integrable t1 := hint_add.const_mul _
  have hi2 : Integrable t2 := hint_cur.const_mul _
  have hi3 : Integrable t3 := hint_sub.const_mul _
  have hi12 : Integrable (fun v ↦ t1 v + t2 v) := hi1.add hi2
  have hpt : (fun v ↦ v d * f v * hermitePolyMV α uBar TBar v) =
      fun v ↦ (t1 v + t2 v) + t3 v := by
    ext v; dsimp [t1, t2, t3]
    have hrec := coord_mul_hermitePolyMV α uBar hT d v
    linear_combination f v * hrec
  rw [hermiteCoeff_apply, hpt, integral_add hi12 hi3, integral_add hi1 hi2]
  dsimp [t1, t2, t3]
  rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have h1 : ((α d : ℝ) + 1) * Real.sqrt TBar * hermiteCoeff uBar TBar f (α + Pi.single d 1) =
      Fα⁻¹ * (Real.sqrt TBar * ∫ v, f v * hermitePolyMV (α + Pi.single d 1) uBar TBar v) := by
    rw [hermiteCoeff_apply, prod_factorial_add_single]
    have hpos : (α d : ℝ) + 1 ≠ 0 := by positivity
    change ((α d : ℝ) + 1) * Real.sqrt TBar *
      ((((α d : ℝ) + 1) * Fα)⁻¹ * ∫ v, f v * hermitePolyMV (α + Pi.single d 1) uBar TBar v) = _
    field_simp [hFα, hpos]
  have h2 : uBar d * hermiteCoeff uBar TBar f α =
      Fα⁻¹ * (uBar d * ∫ v, f v * hermitePolyMV α uBar TBar v) := by
    rw [hermiteCoeff_apply]; change _ = Fα⁻¹ * _; ring
  have h3 : (if 0 < α d then
        Real.sqrt TBar * hermiteCoeff uBar TBar f (α - Pi.single d 1) else 0) =
      Fα⁻¹ * (((α d : ℝ) * Real.sqrt TBar) *
        ∫ v, f v * hermitePolyMV (α - Pi.single d 1) uBar TBar v) := by
    split_ifs with hd
    · let Fsub : ℝ := ∏ k : Fin D, (((α - (Pi.single d 1 : Fin D → ℕ)) k)! : ℝ)
      have hFsub : Fsub ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      have hαd : (α d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hfac : Fα = (α d : ℝ) * Fsub := prod_factorial_sub_single hd
      rw [hermiteCoeff_apply]
      change Real.sqrt TBar *
        (Fsub⁻¹ * ∫ v, f v * hermitePolyMV (α - Pi.single d 1) uBar TBar v) = _
      rw [hfac]; field_simp [hFsub, hαd]
    · simp [Nat.eq_zero_of_not_pos hd]
  rw [h1, h2, h3]
  change Fα⁻¹ * _ = _
  ring

end VelocityRecurrence

/-! ### Section 2: BGK Collision Coefficients and Macroscopic Moment Conservation -/

section BGKCollisionMoments

variable {D : ℕ}

/-- Hermite expansion coefficient $Q_\alpha = \mathcal{M}_{q,\alpha} - f_\alpha$ of the quantum
BGK collision operator (`\eqref{eq:exp_Q}`). -/
def hermiteBGKCollisionCoeff {ι : Type*} (M_qCoeff fCoeff : ι → ℝ) (α : ι) : ℝ :=
  M_qCoeff α - fCoeff α

/-- Definitional unfolding of `hermiteBGKCollisionCoeff`. -/
theorem hermiteBGKCollisionCoeff_def {ι : Type*} (M_qCoeff fCoeff : ι → ℝ) :
    hermiteBGKCollisionCoeff M_qCoeff fCoeff = fun α ↦ M_qCoeff α - fCoeff α := by rfl

/-- Pointwise evaluation of `hermiteBGKCollisionCoeff`. -/
@[simp, grind =]
lemma hermiteBGKCollisionCoeff_apply {ι : Type*} (M_qCoeff fCoeff : ι → ℝ) (α : ι) :
    hermiteBGKCollisionCoeff M_qCoeff fCoeff α = M_qCoeff α - fCoeff α := by rfl

/-- Vector-form identity $\mathbf{Q} = \boldsymbol{\mathcal{M}}_q - \mathbf{f}$
(`\eqref{eq:moment1}`). -/
theorem hermiteBGKCollisionCoeff_eq_sub {ι : Type*} (M_qCoeff fCoeff : ι → ℝ) :
    hermiteBGKCollisionCoeff M_qCoeff fCoeff = M_qCoeff - fCoeff := by rfl

/-- Hermite projection of `quantumBGKOp M_q f` yields `hermiteBGKCollisionCoeff`
(`\eqref{eq:exp_Q}`). -/
theorem hermiteCoeff_quantumBGKOp (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    {M_q f : EuclideanSpace ℝ (Fin D) → ℝ} (α : Fin D → ℕ)
    (hM : Integrable (fun v ↦ M_q v * hermitePolyMV α uBar TBar v))
    (hf : Integrable (fun v ↦ f v * hermitePolyMV α uBar TBar v)) :
    hermiteCoeff uBar TBar (quantumBGKOp M_q f) α =
      hermiteBGKCollisionCoeff (hermiteCoeff uBar TBar M_q) (hermiteCoeff uBar TBar f) α := by
  simp only [hermiteCoeff_apply, hermiteBGKCollisionCoeff_apply, quantumBGKOp_apply, sub_mul]
  rw [integral_sub hM hf, mul_sub]

/-- Mass conservation in Hermite space: under `MatchesMacroMoments M_q f`, the zeroth BGK
collision coefficient vanishes ($Q_{\mathbf{0}} = 0$). -/
theorem hermiteCoeff_quantumBGKOp_zero_eq_zero (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    {M_q f : EuclideanSpace ℝ (Fin D) → ℝ} (hmom : MatchesMacroMoments M_q f)
    (hMi : Integrable M_q) (hfi : Integrable f) :
    hermiteCoeff uBar TBar (quantumBGKOp M_q f) 0 = 0 := by
  rw [hermiteCoeff_apply]
  have h1 : (fun v ↦ quantumBGKOp M_q f v * hermitePolyMV 0 uBar TBar v) =
      quantumBGKOp M_q f := by
    ext v; rw [hermitePolyMV_zero, mul_one]
  rw [h1, integral_quantumBGKOp_eq_zero hmom hMi hfi, mul_zero]

/-- Momentum conservation in Hermite space: under `MatchesMacroMoments M_q f`, every first-order
BGK collision coefficient vanishes ($Q_{e_k} = 0$ for all $k$). -/
theorem hermiteCoeff_quantumBGKOp_single_one_eq_zero (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    {M_q f : EuclideanSpace ℝ (Fin D) → ℝ} (hmom : MatchesMacroMoments M_q f)
    (hMi : Integrable M_q) (hfi : Integrable f)
    (hMvi : Integrable (fun v ↦ M_q v • v)) (hfvi : Integrable (fun v ↦ f v • v)) (k : Fin D) :
    hermiteCoeff uBar TBar (quantumBGKOp M_q f) (Pi.single k 1 : Fin D → ℕ) = 0 := by
  have hQ_int : Integrable (quantumBGKOp M_q f) := hMi.sub hfi
  have hQv_smul : Integrable (fun v ↦ quantumBGKOp M_q f v • v) := by
    have heq : (fun v ↦ quantumBGKOp M_q f v • v) = fun v ↦ M_q v • v - f v • v := by
      ext v i; simp [sub_smul]
    rw [heq]; exact hMvi.sub hfvi
  let projk : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hQv_k : Integrable (fun v ↦ quantumBGKOp M_q f v * v k) := by
    simpa [projk, PiLp.smul_apply, smul_eq_mul] using projk.integrable_comp hQv_smul
  have hvk_zero : (∫ v, quantumBGKOp M_q f v * v k) = 0 := by
    have hc := projk.integral_comp_comm hQv_smul
    rw [integral_quantumBGKOp_smul_eq_zero hmom hMvi hfvi, map_zero] at hc
    simpa [projk, PiLp.smul_apply, smul_eq_mul] using hc
  have hpt : (fun v ↦ quantumBGKOp M_q f v *
        hermitePolyMV (Pi.single k 1 : Fin D → ℕ) uBar TBar v) =
      fun v ↦ (Real.sqrt TBar)⁻¹ *
        (quantumBGKOp M_q f v * v k - uBar k * quantumBGKOp M_q f v) := by
    ext v; rw [hermitePolyMV_single, Polynomial.hermite_one, aeval_X, div_eq_inv_mul]; ring
  rw [hermiteCoeff_apply, hpt, integral_const_mul, integral_sub hQv_k (hQ_int.const_mul _),
    integral_const_mul, hvk_zero, integral_quantumBGKOp_eq_zero hmom hMi hfi]
  simp

/-- Energy conservation in Hermite space: under `MatchesMacroMoments M_q f` and `0 < TBar`, the
second-order trace sum of BGK collision coefficients vanishes ($\sum_{k=1}^D Q_{2 e_k} = 0$). -/
theorem sum_hermiteCoeff_quantumBGKOp_single_two_eq_zero (uBar : EuclideanSpace ℝ (Fin D))
    {TBar : ℝ} (hT : 0 < TBar) {M_q f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hmom : MatchesMacroMoments M_q f) (hMi : Integrable M_q) (hfi : Integrable f)
    (hMvi : Integrable (fun v ↦ M_q v • v)) (hfvi : Integrable (fun v ↦ f v • v))
    (hM2i : Integrable (fun v ↦ M_q v * ‖v‖ ^ 2)) (hf2i : Integrable (fun v ↦ f v * ‖v‖ ^ 2)) :
    (∑ k : Fin D, hermiteCoeff uBar TBar (quantumBGKOp M_q f) (Pi.single k 2 : Fin D → ℕ)) =
      0 := by
  let Q := quantumBGKOp M_q f
  have hQi : Integrable Q := hMi.sub hfi
  have hQvi : Integrable (fun v ↦ Q v • v) := by
    have heq : (fun v ↦ Q v • v) = fun v ↦ M_q v • v - f v • v := by ext v i; simp [Q, sub_smul]
    rw [heq]; exact hMvi.sub hfvi
  have hQ2i : Integrable (fun v ↦ Q v * ‖v‖ ^ 2) := by
    have heq : (fun v ↦ Q v * ‖v‖ ^ 2) = fun v ↦ M_q v * ‖v‖ ^ 2 - f v * ‖v‖ ^ 2 := by
      ext v; simp [Q, sub_mul]
    rw [heq]; exact hM2i.sub hf2i
  have hHerm2 : Polynomial.hermite 2 = X ^ 2 - 1 := by
    rw [Polynomial.hermite_succ 1, Polynomial.hermite_succ 0]
    simp [Polynomial.derivative_X]; ring
  have hfac2 : ∀ k : Fin D,
      (∏ j : Fin D, (((Pi.single k 2 : Fin D → ℕ) j)! : ℝ)) = 2 := fun k ↦ by
    rw [Finset.prod_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    norm_num [Nat.factorial]
  have hterm_int : ∀ k : Fin D,
      Integrable (fun v ↦ Q v * hermitePolyMV (Pi.single k 2 : Fin D → ℕ) uBar TBar v) :=
    fun k ↦ by
      have hvk2 : Integrable (fun v ↦ Q v * (v k) ^ 2) := by
        have hm : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin D) ↦ Q v * (v k) ^ 2)
            volume :=
          hQi.aestronglyMeasurable.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.pow 2).aestronglyMeasurable
        refine hQ2i.norm.mono' hm (Filter.Eventually.of_forall fun v ↦ ?_)
        have hle : |v k| ^ 2 ≤ ‖v‖ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (by simpa using PiLp.norm_apply_le v k) 2
        rw [sq_abs] at hle
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sq_nonneg (v k)), abs_of_nonneg (sq_nonneg ‖v‖)]
        exact mul_le_mul_of_nonneg_left hle (abs_nonneg (Q v))
      let projk : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ := EuclideanSpace.proj k
      have hvk : Integrable (fun v ↦ Q v * v k) := by
        simpa [projk, PiLp.smul_apply, smul_eq_mul] using projk.integrable_comp hQvi
      have heq : (fun v ↦ Q v * hermitePolyMV (Pi.single k 2 : Fin D → ℕ) uBar TBar v) =
          fun v ↦ TBar⁻¹ * (Q v * (v k) ^ 2 - 2 * uBar k * (Q v * v k) +
            ((uBar k) ^ 2 - TBar) * Q v) := by
        ext v
        rw [hermitePolyMV_single, hHerm2]
        simp only [map_sub, map_pow, map_one, aeval_X, div_pow, Real.sq_sqrt hT.le]
        field_simp [hT.ne']; ring
      rw [heq]
      exact ((hvk2.sub (hvk.const_mul (2 * uBar k))).add
        (hQi.const_mul ((uBar k) ^ 2 - TBar))).const_mul TBar⁻¹
  have hsum_eq : (∑ k : Fin D, hermiteCoeff uBar TBar Q (Pi.single k 2 : Fin D → ℕ)) =
      (2 : ℝ)⁻¹ * ∫ v, ∑ k : Fin D,
        Q v * hermitePolyMV (Pi.single k 2 : Fin D → ℕ) uBar TBar v := by
    simp_rw [hermiteCoeff_apply, hfac2]
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
  rw [hsum_eq]
  let s1 : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ Q v * ‖v‖ ^ 2
  let s2 : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ 2 * (Q v * inner ℝ uBar v)
  let s3 : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ (‖uBar‖ ^ 2 - (D : ℝ) * TBar) * Q v
  have hsum_pt : (fun v ↦ ∑ k : Fin D,
        Q v * hermitePolyMV (Pi.single k 2 : Fin D → ℕ) uBar TBar v) =
      fun v ↦ TBar⁻¹ * ((s1 v - s2 v) + s3 v) := by
    ext v; dsimp [s1, s2, s3]
    have hk : ∀ k : Fin D, Q v * hermitePolyMV (Pi.single k 2 : Fin D → ℕ) uBar TBar v =
        TBar⁻¹ * (Q v * (v k - uBar k) ^ 2 - TBar * Q v) := fun k ↦ by
      rw [hermitePolyMV_single, hHerm2]
      simp only [map_sub, map_pow, map_one, aeval_X, div_pow, Real.sq_sqrt hT.le]
      field_simp [hT.ne']
    simp_rw [hk, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : (∑ k : Fin D, (v k - uBar k) ^ 2) = ‖v - uBar‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [hn, norm_sub_sq_real, real_inner_comm]
    ring
  have hinner_i : Integrable (fun v ↦ Q v * inner ℝ uBar v) :=
    ((innerSL ℝ uBar).integrable_comp hQvi).congr
      (Filter.Eventually.of_forall fun v ↦ by simp [innerSL_apply_apply])
  have hs2 : Integrable s2 := hinner_i.const_mul 2
  have hs12 : Integrable (fun v ↦ s1 v - s2 v) := hQ2i.sub hs2
  have hs3 : Integrable s3 := hQi.const_mul (‖uBar‖ ^ 2 - (D : ℝ) * TBar)
  have hinner_0 : (∫ v, Q v * inner ℝ uBar v) = 0 := by
    have hc : (∫ v, Q v * inner ℝ uBar v) = inner ℝ uBar (∫ v, Q v • v) := by
      simpa [innerSL_apply_apply] using (innerSL ℝ uBar).integral_comp_comm hQvi
    rw [hc, integral_quantumBGKOp_smul_eq_zero hmom hMvi hfvi, inner_zero_right]
  rw [hsum_pt, integral_const_mul, integral_add hs12 hs3, integral_sub hQ2i hs2]
  dsimp [s1, s2, s3]
  rw [integral_const_mul, integral_const_mul,
    integral_quantumBGKOp_mul_norm_sq_eq_zero hmom hMi hfi hMvi hfvi hM2i hf2i,
    hinner_0, integral_quantumBGKOp_eq_zero hmom hMi hfi]
  ring

/-- Non-equilibrium second-order shear relaxation witness in `D = 2`: for
`M_q = globalMaxwellian 1 0 1` and the second-order Hermite state
`f = M_q + hermiteBasisFun (e_0 + e_1) 0 1`, `MatchesMacroMoments M_q f` holds (and the trace
sum `Q_{2 e_0} + Q_{2 e_1} = 0` vanishes), while the off-diagonal shear collision coefficient
`hermiteCoeff 0 1 (quantumBGKOp M_q f) (Pi.single 0 1 + Pi.single 1 1)` equals `-1 ≠ 0`. -/
theorem exists_hermiteCoeff_quantumBGKOp_second_order_ne_zero :
    ∃ M_q f : EuclideanSpace ℝ (Fin 2) → ℝ,
      MatchesMacroMoments M_q f ∧
      (∑ k : Fin 2, hermiteCoeff 0 1 (quantumBGKOp M_q f) (Pi.single k 2 : Fin 2 → ℕ)) = 0 ∧
      hermiteCoeff 0 1 (quantumBGKOp M_q f)
        ((Pi.single 0 1 : Fin 2 → ℕ) + Pi.single 1 1) = -1 ∧
      hermiteCoeff 0 1 (quantumBGKOp M_q f)
        ((Pi.single 0 1 : Fin 2 → ℕ) + Pi.single 1 1) ≠ 0 := by
  let e11 : Fin 2 → ℕ := (Pi.single 0 1 : Fin 2 → ℕ) + Pi.single 1 1
  let M_q : EuclideanSpace ℝ (Fin 2) → ℝ := globalMaxwellian 1 0 1
  let h11 : EuclideanSpace ℝ (Fin 2) → ℝ := hermiteBasisFun e11 0 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ M_q v + h11 v
  have he11_app : e11 0 = 1 ∧ e11 1 = 1 := by simp [e11]
  have he11_ne0 : (0 : Fin 2 → ℕ) ≠ e11 := fun h ↦ by
    have := congrFun h 0; simp [he11_app.1] at this
  have he11_ne1 : ∀ k : Fin 2, (Pi.single k 1 : Fin 2 → ℕ) ≠ e11 := fun k h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1; fin_cases k <;> simp [e11] at h0 h1
  have he11_ne2 : ∀ k : Fin 2, (Pi.single k 2 : Fin 2 → ℕ) ≠ e11 := fun k h ↦ by
    have := congrFun h 0; fin_cases k <;> simp [he11_app.1] at this
  have h11_int_poly : ∀ α : Fin 2 → ℕ,
      Integrable (fun v ↦ hermitePolyMV α 0 1 v * h11 v) := fun α ↦ by
    simpa [h11, hermiteBasisFun_apply, mul_assoc] using
      integrable_hermitePolyMV_mul_globalMaxwellian α e11 0 one_pos 1
  have hh11_m0 : (∫ v, h11 v) = 0 := by
    have ho := integral_hermitePolyMV_mul_hermiteBasisFun (0 : Fin 2 → ℕ) e11 0 one_pos
    simpa [hermitePolyMV_zero, he11_ne0, h11] using ho
  have hh11_vk : ∀ k : Fin 2, Integrable (fun v ↦ v k * h11 v) ∧ (∫ v, v k * h11 v) = 0 :=
    fun k ↦ by
      have hpt : (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k * h11 v) =
          fun v ↦ hermitePolyMV (Pi.single k 1 : Fin 2 → ℕ) 0 1 v * h11 v := by
        ext v; rw [hermitePolyMV_single]; simp
      rw [hpt]
      refine ⟨h11_int_poly _, ?_⟩
      simpa [he11_ne1 k, h11] using
        integral_hermitePolyMV_mul_hermiteBasisFun (Pi.single k 1 : Fin 2 → ℕ) e11 0 one_pos
  have hh11_smul : Integrable (fun v ↦ h11 v • v) ∧ (∫ v, h11 v • v) = 0 := by
    have heq : (fun v : EuclideanSpace ℝ (Fin 2) ↦ h11 v • v) =
        fun v ↦ (v 0 * h11 v) • EuclideanSpace.single 0 (1 : ℝ) +
          (v 1 * h11 v) • EuclideanSpace.single 1 (1 : ℝ) := by
      ext v i; fin_cases i <;> simp [mul_comm]
    have hi : Integrable (fun v ↦ h11 v • v) := by
      rw [heq]; exact ((hh11_vk 0).1.smul_const _).add ((hh11_vk 1).1.smul_const _)
    refine ⟨hi, ?_⟩
    ext i
    let proji : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hc := proji.integral_comp_comm hi
    have hp : ∀ w : EuclideanSpace ℝ (Fin 2), proji w = w i := fun _ ↦ rfl
    rw [← hp, ← hc]
    simpa [hp, mul_comm] using (hh11_vk i).2
  have hHerm2 : Polynomial.hermite 2 = X ^ 2 - 1 := by
    rw [Polynomial.hermite_succ 1, Polynomial.hermite_succ 0]
    simp [Polynomial.derivative_X]; ring
  have hh11_vk2 : ∀ k : Fin 2,
      Integrable (fun v ↦ (v k) ^ 2 * h11 v) ∧ (∫ v, (v k) ^ 2 * h11 v) = 0 := fun k ↦ by
    have hpt : (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v k) ^ 2 * h11 v) =
        fun v ↦ hermitePolyMV (Pi.single k 2 : Fin 2 → ℕ) 0 1 v * h11 v +
          hermitePolyMV 0 0 1 v * h11 v := by
      ext v; rw [hermitePolyMV_single, hermitePolyMV_zero, hHerm2]; simp; ring
    rw [hpt]
    refine ⟨(h11_int_poly _).add (h11_int_poly _), ?_⟩
    rw [integral_add (h11_int_poly _) (h11_int_poly _)]
    have ho2 := integral_hermitePolyMV_mul_hermiteBasisFun (Pi.single k 2 : Fin 2 → ℕ) e11
      (0 : EuclideanSpace ℝ (Fin 2)) one_pos
    have ho0 := integral_hermitePolyMV_mul_hermiteBasisFun (0 : Fin 2 → ℕ) e11 0 one_pos
    simp only [he11_ne2 k, ↓reduceIte] at ho2
    simp only [he11_ne0, ↓reduceIte] at ho0
    change (∫ v, hermitePolyMV (Pi.single k 2) 0 1 v * hermiteBasisFun e11 0 1 v) +
      (∫ v, hermitePolyMV 0 0 1 v * hermiteBasisFun e11 0 1 v) = 0
    rw [ho2, ho0, add_zero]
  have hh11_norm2 : Integrable (fun v ↦ ‖v‖ ^ 2 * h11 v) ∧ (∫ v, ‖v‖ ^ 2 * h11 v) = 0 := by
    have hpt : (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2 * h11 v) =
        fun v ↦ (v 0) ^ 2 * h11 v + (v 1) ^ 2 * h11 v := by
      ext v; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]; ring
    rw [hpt]
    exact ⟨(hh11_vk2 0).1.add (hh11_vk2 1).1, by
      rw [integral_add (hh11_vk2 0).1 (hh11_vk2 1).1, (hh11_vk2 0).2, (hh11_vk2 1).2, add_zero]⟩
  have hMi : Integrable M_q := by
    simpa only [M_q, hermitePolyMV_zero, one_mul] using
      integrable_hermitePolyMV_mul_globalMaxwellian (0 : Fin 2 → ℕ) 0 0 one_pos 1
  have hh11_i : Integrable h11 := by simpa [hermitePolyMV_zero] using h11_int_poly 0
  have hMv_k : ∀ k : Fin 2, Integrable (fun v ↦ v k * M_q v) ∧ (∫ v, v k * M_q v) = 0 :=
    fun k ↦ by
      have hpt : (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k * M_q v) =
          fun v ↦ hermitePolyMV (Pi.single k 1 : Fin 2 → ℕ) 0 1 v *
            hermitePolyMV 0 0 1 v * M_q v := by
        ext v; rw [hermitePolyMV_single, hermitePolyMV_zero]; simp
      rw [hpt]
      have hne : (Pi.single k 1 : Fin 2 → ℕ) ≠ 0 := fun h ↦ by
        have := congrFun h k; simp at this
      exact ⟨integrable_hermitePolyMV_mul_globalMaxwellian _ 0 0 one_pos 1, by
        simpa [hne, M_q] using integral_hermitePolyMV_mul_hermitePolyMV_mul_globalMaxwellian
          (Pi.single k 1 : Fin 2 → ℕ) 0 0 one_pos 1⟩
  have hMvi : Integrable (fun v ↦ M_q v • v) ∧ (∫ v, M_q v • v) = 0 := by
    have heq : (fun v : EuclideanSpace ℝ (Fin 2) ↦ M_q v • v) =
        fun v ↦ (v 0 * M_q v) • EuclideanSpace.single 0 (1 : ℝ) +
          (v 1 * M_q v) • EuclideanSpace.single 1 (1 : ℝ) := by
      ext v i; fin_cases i <;> simp [mul_comm]
    have hi : Integrable (fun v ↦ M_q v • v) := by
      rw [heq]; exact ((hMv_k 0).1.smul_const _).add ((hMv_k 1).1.smul_const _)
    refine ⟨hi, ?_⟩
    ext i
    let proji : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hc := proji.integral_comp_comm hi
    have hp : ∀ w : EuclideanSpace ℝ (Fin 2), proji w = w i := fun _ ↦ rfl
    rw [← hp, ← hc]
    simpa [hp, mul_comm] using (hMv_k i).2
  have hM_vk2 : ∀ k : Fin 2, Integrable (fun v ↦ (v k) ^ 2 * M_q v) := fun k ↦ by
    have hpt : (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v k) ^ 2 * M_q v) =
        fun v ↦ hermitePolyMV (Pi.single k 2 : Fin 2 → ℕ) 0 1 v * hermitePolyMV 0 0 1 v * M_q v +
          M_q v := by
      ext v; rw [hermitePolyMV_single, hermitePolyMV_zero, hHerm2]; simp; ring
    rw [hpt]
    exact (integrable_hermitePolyMV_mul_globalMaxwellian _ 0 0 one_pos 1).add hMi
  have hM2i : Integrable (fun v ↦ ‖v‖ ^ 2 * M_q v) := by
    have hpt : (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2 * M_q v) =
        fun v ↦ (v 0) ^ 2 * M_q v + (v 1) ^ 2 * M_q v := by
      ext v; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]; ring
    rw [hpt]; exact (hM_vk2 0).add (hM_vk2 1)
  have hf_mv : (∫ v, f v • v) = 0 := by
    have heq : (fun v ↦ f v • v) = fun v ↦ M_q v • v + h11 v • v := by
      ext v i; simp [f, add_smul]
    rw [heq, integral_add hMvi.1 hh11_smul.1, hMvi.2, hh11_smul.2, add_zero]
  have huf : macroVelocity f = 0 := by rw [macroVelocity_def, hf_mv, smul_zero]
  have hmom : MatchesMacroMoments M_q f := by
    rw [matchesMacroMoments_iff, huf]
    refine ⟨?_, by rw [hMvi.2, hf_mv], ?_⟩
    · dsimp [f]; rw [integral_add hMi hh11_i, hh11_m0, add_zero]
    · simp only [sub_zero, f, mul_add]
      rw [integral_add hM2i hh11_norm2.1, hh11_norm2.2, add_zero]
  have hQ_eq : quantumBGKOp M_q f = fun v ↦ -h11 v := by ext v; simp [quantumBGKOp_apply, f]
  have hQ_e11 : hermiteCoeff 0 1 (quantumBGKOp M_q f) e11 = -1 := by
    rw [hermiteCoeff_apply, hQ_eq]
    have hfac : (∏ d : Fin 2, ((e11 d)! : ℝ)) = 1 := by
      rw [Fin.prod_univ_two, he11_app.1, he11_app.2]; norm_num [Nat.factorial]
    have hpt : (fun v ↦ -h11 v * hermitePolyMV e11 0 1 v) =
        fun v ↦ -(hermitePolyMV e11 0 1 v * hermiteBasisFun e11 0 1 v) := by
      ext v; dsimp [h11]; ring
    rw [hfac, inv_one, one_mul, hpt, integral_neg,
      integral_hermitePolyMV_mul_hermiteBasisFun e11 e11 0 one_pos]
    simp [hfac]
  have htr : (∑ k : Fin 2, hermiteCoeff 0 1 (quantumBGKOp M_q f) (Pi.single k 2 : Fin 2 → ℕ)) =
      0 :=
    sum_hermiteCoeff_quantumBGKOp_single_two_eq_zero 0 one_pos hmom hMi (hMi.add hh11_i)
      hMvi.1 (by
        have heq : (fun v ↦ f v • v) = fun v ↦ M_q v • v + h11 v • v := by
          ext v i; simp [f, add_smul]
        rw [heq]; exact hMvi.1.add hh11_smul.1)
      (hM2i.congr (Filter.Eventually.of_forall fun v ↦ mul_comm _ _))
      ((hM2i.add hh11_norm2.1).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp [f]; ring))
  exact ⟨M_q, f, hmom, htr, hQ_e11, by rw [hQ_e11]; norm_num⟩

end BGKCollisionMoments

/-! ### Section 3: Kinetic Transport PDE, Closure, and Galerkin Moment System -/

section KineticTransportAndMomentSystem

variable {D : ℕ}

private lemma eq_sum_smul_single (v : EuclideanSpace ℝ (Fin D)) :
    v = ∑ d : Fin D, v d • EuclideanSpace.single d (1 : ℝ) := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single i (fun d _ hdi ↦ by simp [hdi.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

private lemma sum_add_single_eq (α : Fin D → ℕ) (d : Fin D) :
    ∑ k : Fin D, (α + (Pi.single d 1 : Fin D → ℕ)) k = (∑ k : Fin D, α k) + 1 := by
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single d (fun k _ hkd ↦ by rw [Pi.single_eq_of_ne hkd])
    (fun hd ↦ absurd (Finset.mem_univ d) hd)]
  simp

private lemma sum_sub_single_le (α : Fin D → ℕ) (d : Fin D) :
    ∑ k : Fin D, (α - (Pi.single d 1 : Fin D → ℕ)) k ≤ ∑ k : Fin D, α k :=
  Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _

/-- Dimensionless kinetic transport left-hand side
$\partial_t f(t, \mathbf{x}, \mathbf{v}) + \mathbf{v} \cdot \nabla_{\mathbf{x}} f(t, \mathbf{x},
\mathbf{v})$ (`\eqref{eq:Boltz}`). -/
noncomputable def kineticTransportLHS {D : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  deriv (fun s ↦ f s x v) t + fderiv ℝ (fun y ↦ f t y v) x v

/-- Definitional unfolding of `kineticTransportLHS`. -/
theorem kineticTransportLHS_def {D : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    kineticTransportLHS f t x = fun v ↦
      deriv (fun s ↦ f s x v) t + fderiv ℝ (fun y ↦ f t y v) x v := by rfl

/-- Pointwise evaluation of `kineticTransportLHS`. -/
@[simp, grind =]
lemma kineticTransportLHS_apply {D : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin D)) :
    kineticTransportLHS f t x v =
      deriv (fun s ↦ f s x v) t + fderiv ℝ (fun y ↦ f t y v) x v := by rfl

/-- Coordinate directional-derivative expansion of `kineticTransportLHS`: when
`y ↦ f t y v` is differentiable at `x`,
$\mathbf{v} \cdot \nabla_{\mathbf{x}} f = \sum_{d=1}^D v_d \partial_{x_d} f$. -/
theorem kineticTransportLHS_eq_coord_sum
    {f : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {t : ℝ} {x v : EuclideanSpace ℝ (Fin D)}
    (hfx : DifferentiableAt ℝ (fun y ↦ f t y v) x) :
    kineticTransportLHS f t x v =
      deriv (fun s ↦ f s x v) t +
        ∑ d : Fin D, v d * fderiv ℝ (fun y ↦ f t y v) x (EuclideanSpace.single d 1) := by
  obtain ⟨L, hL⟩ := hfx
  rw [kineticTransportLHS_apply, hL.fderiv]
  conv_lhs => rhs; rw [eq_sum_smul_single v]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- A spatially and temporally constant quantum Maxwellian lies in the kernel of
`kineticTransportLHS`. -/
theorem kineticTransportLHS_const_quantumMaxwellian (z : ℝ) (u : EuclideanSpace ℝ (Fin D))
    (T θ₀ t : ℝ) (x v : EuclideanSpace ℝ (Fin D)) :
    kineticTransportLHS (fun _ _ w ↦ quantumMaxwellian z u T θ₀ w) t x v = 0 := by
  simp [kineticTransportLHS_apply]

/-- Convection flux operator in Hermite moment coordinates (`\eqref{eq:moment}`):
$(\alpha_d + 1) \sqrt{\overline{T}} f_{\alpha + e_d} + \overline{u}_d f_\alpha +
\mathbf{1}_{\alpha_d > 0} \sqrt{\overline{T}} f_{\alpha - e_d}$. -/
noncomputable def hermiteMomentFlux {D : ℕ} (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (fCoeff : (Fin D → ℕ) → ℝ) (d : Fin D) (α : Fin D → ℕ) : ℝ :=
  ((α d : ℝ) + 1) * Real.sqrt TBar * fCoeff (α + Pi.single d 1) +
    uBar d * fCoeff α +
    if 0 < α d then Real.sqrt TBar * fCoeff (α - Pi.single d 1) else 0

/-- Definitional unfolding of `hermiteMomentFlux`. -/
theorem hermiteMomentFlux_def {D : ℕ} (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (fCoeff : (Fin D → ℕ) → ℝ) (d : Fin D) :
    hermiteMomentFlux uBar TBar fCoeff d = fun α ↦
      ((α d : ℝ) + 1) * Real.sqrt TBar * fCoeff (α + Pi.single d 1) +
        uBar d * fCoeff α +
        if 0 < α d then Real.sqrt TBar * fCoeff (α - Pi.single d 1) else 0 := by rfl

/-- Pointwise evaluation of `hermiteMomentFlux`. -/
@[simp, grind =]
lemma hermiteMomentFlux_apply {D : ℕ} (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (fCoeff : (Fin D → ℕ) → ℝ) (d : Fin D) (α : Fin D → ℕ) :
    hermiteMomentFlux uBar TBar fCoeff d α =
      ((α d : ℝ) + 1) * Real.sqrt TBar * fCoeff (α + Pi.single d 1) +
        uBar d * fCoeff α +
        if 0 < α d then Real.sqrt TBar * fCoeff (α - Pi.single d 1) else 0 := by rfl

/-- Reformulation of `hermiteCoeff_coord_mul` in terms of `hermiteMomentFlux`. -/
theorem hermiteCoeff_coord_mul_eq_hermiteMomentFlux {uBar : EuclideanSpace ℝ (Fin D)}
    {TBar : ℝ} (hT : 0 < TBar) {f : EuclideanSpace ℝ (Fin D) → ℝ} (α : Fin D → ℕ) (d : Fin D)
    (hint_add : Integrable (fun v ↦ f v * hermitePolyMV (α + Pi.single d 1) uBar TBar v))
    (hint_cur : Integrable (fun v ↦ f v * hermitePolyMV α uBar TBar v))
    (hint_sub : Integrable (fun v ↦ f v * hermitePolyMV (α - Pi.single d 1) uBar TBar v)) :
    hermiteCoeff uBar TBar (fun v ↦ v d * f v) α =
      hermiteMomentFlux uBar TBar (hermiteCoeff uBar TBar f) d α := by
  rw [hermiteCoeff_coord_mul hT α d hint_add hint_cur hint_sub, hermiteMomentFlux_apply]

/-- Extension by zero of a truncated moment vector on `MultiIndexBound D M` to all multi-indices
`Fin D → ℕ`, implementing Grad's closure `\eqref{eq:closure}`. -/
def extendMomentZero {D : ℕ} (M : ℕ) (fCoeff : MultiIndexBound D M → ℝ) (α : Fin D → ℕ) : ℝ :=
  if h : ∑ d : Fin D, α d ≤ M then fCoeff ⟨α, h⟩ else 0

/-- Definitional unfolding of `extendMomentZero`. -/
theorem extendMomentZero_def {D : ℕ} (M : ℕ) (fCoeff : MultiIndexBound D M → ℝ) :
    extendMomentZero M fCoeff = fun α ↦
      if h : ∑ d : Fin D, α d ≤ M then fCoeff ⟨α, h⟩ else 0 := by rfl

/-- Pointwise evaluation of `extendMomentZero`. -/
@[simp, grind =]
lemma extendMomentZero_apply {D : ℕ} (M : ℕ) (fCoeff : MultiIndexBound D M → ℝ)
    (α : Fin D → ℕ) :
    extendMomentZero M fCoeff α =
      if h : ∑ d : Fin D, α d ≤ M then fCoeff ⟨α, h⟩ else 0 := by rfl

/-- Evaluation of `extendMomentZero` inside the truncation bound `|α| ≤ M`. -/
theorem extendMomentZero_of_le {M : ℕ} (fCoeff : MultiIndexBound D M → ℝ) {α : Fin D → ℕ}
    (h : ∑ d : Fin D, α d ≤ M) : extendMomentZero M fCoeff α = fCoeff ⟨α, h⟩ := by
  simp only [extendMomentZero_apply, h, ↓reduceDIte]

/-- Evaluation of `extendMomentZero` strictly beyond the truncation bound `M < |α|`. -/
theorem extendMomentZero_of_gt {M : ℕ} (fCoeff : MultiIndexBound D M → ℝ) {α : Fin D → ℕ}
    (h : M < ∑ d : Fin D, α d) : extendMomentZero M fCoeff α = 0 := by
  have hnot : ¬ ∑ d : Fin D, α d ≤ M := Nat.not_le_of_gt h
  simp only [extendMomentZero_apply, hnot, ↓reduceDIte]

/-- Grad moment closure `\eqref{eq:closure}`: for any boundary multi-index with `|α| = M`, the
shifted moment coefficient `extendMomentZero M fCoeff (α + e_d)` vanishes. -/
theorem extendMomentZero_add_single_eq_zero_of_sum_eq {M : ℕ} (fCoeff : MultiIndexBound D M → ℝ)
    {α : Fin D → ℕ} {d : Fin D} (h : ∑ k : Fin D, α k = M) :
    extendMomentZero M fCoeff (α + Pi.single d 1) = 0 := by
  have hsum : ∑ k : Fin D, (α + (Pi.single d 1 : Fin D → ℕ)) k = M + 1 := by
    rw [sum_add_single_eq, h]
  exact extendMomentZero_of_gt fCoeff (by omega)

/-- Directional convection matrix $\mathbf{A}_d$ on `MultiIndexBound D M` (`\eqref{eq:moment1}`),
encoding the truncated Hermite velocity-flux coupling in coordinate direction `d`. -/
noncomputable def convectionMatrix (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (d : Fin D) : Matrix (MultiIndexBound D M) (MultiIndexBound D M) ℝ :=
  Matrix.of fun α β ↦
    (if β.1 = α.1 + Pi.single d 1 then ((α.1 d : ℝ) + 1) * Real.sqrt TBar else 0) +
      (if β.1 = α.1 then uBar d else 0) +
      (if 0 < α.1 d ∧ β.1 = α.1 - Pi.single d 1 then Real.sqrt TBar else 0)

/-- Definitional unfolding of `convectionMatrix`. -/
theorem convectionMatrix_def (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (d : Fin D) :
    convectionMatrix D M uBar TBar d = Matrix.of fun α β ↦
      (if β.1 = α.1 + Pi.single d 1 then ((α.1 d : ℝ) + 1) * Real.sqrt TBar else 0) +
        (if β.1 = α.1 then uBar d else 0) +
        (if 0 < α.1 d ∧ β.1 = α.1 - Pi.single d 1 then Real.sqrt TBar else 0) := by rfl

/-- Entry evaluation of `convectionMatrix`. -/
@[simp, grind =]
lemma convectionMatrix_apply (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (d : Fin D) (α β : MultiIndexBound D M) :
    convectionMatrix D M uBar TBar d α β =
      (if β.1 = α.1 + Pi.single d 1 then ((α.1 d : ℝ) + 1) * Real.sqrt TBar else 0) +
        (if β.1 = α.1 then uBar d else 0) +
        (if 0 < α.1 d ∧ β.1 = α.1 - Pi.single d 1 then Real.sqrt TBar else 0) := by rfl

/-- Matrix-vector action `(A_d *ᵥ c) α` coincides unconditionally with `hermiteMomentFlux` on
`extendMomentZero M c`. -/
theorem convectionMatrix_mulVec_eq_hermiteMomentFlux {M : ℕ} (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) (c : MultiIndexBound D M → ℝ) (α : MultiIndexBound D M) :
    (convectionMatrix D M uBar TBar d *ᵥ c) α =
      hermiteMomentFlux uBar TBar (extendMomentZero M c) d α.1 := by
  have hsplit : (convectionMatrix D M uBar TBar d *ᵥ c) α =
      (∑ β : MultiIndexBound D M,
        (if β.1 = α.1 + (Pi.single d 1 : Fin D → ℕ) then
          ((α.1 d : ℝ) + 1) * Real.sqrt TBar else 0) * c β) +
      (∑ β : MultiIndexBound D M, (if β.1 = α.1 then uBar d else 0) * c β) +
      (∑ β : MultiIndexBound D M,
        (if 0 < α.1 d ∧ β.1 = α.1 - (Pi.single d 1 : Fin D → ℕ) then
          Real.sqrt TBar else 0) * c β) := by
    rw [Matrix.mulVec_apply_eq_sum]
    simp_rw [convectionMatrix_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_; ring
  have h1 : (∑ β : MultiIndexBound D M,
        (if β.1 = α.1 + (Pi.single d 1 : Fin D → ℕ) then
          ((α.1 d : ℝ) + 1) * Real.sqrt TBar else 0) * c β) =
      ((α.1 d : ℝ) + 1) * Real.sqrt TBar * extendMomentZero M c (α.1 + Pi.single d 1) := by
    by_cases hsum : ∑ k : Fin D, (α.1 + (Pi.single d 1 : Fin D → ℕ)) k ≤ M
    · let β₀ : MultiIndexBound D M := ⟨α.1 + Pi.single d 1, hsum⟩
      rw [Finset.sum_eq_single β₀
        (fun β _ hne ↦ by
          have hne1 : β.1 ≠ α.1 + Pi.single d 1 := fun h ↦ hne (Subtype.ext h)
          simp [hne1])
        (fun hmem ↦ absurd (Finset.mem_univ β₀) hmem)]
      rw [extendMomentZero_of_le c hsum]
      simp [β₀, mul_assoc]
    · rw [extendMomentZero_of_gt c (Nat.lt_of_not_le hsum), mul_zero, Finset.sum_eq_zero]
      intro β _
      have hne : β.1 ≠ α.1 + (Pi.single d 1 : Fin D → ℕ) := fun h ↦ hsum (h ▸ β.2)
      simp [hne]
  have h2 : (∑ β : MultiIndexBound D M, (if β.1 = α.1 then uBar d else 0) * c β) =
      uBar d * extendMomentZero M c α.1 := by
    rw [Finset.sum_eq_single α
      (fun β _ hne ↦ by simp [show β.1 ≠ α.1 from fun h ↦ hne (Subtype.ext h)])
      (fun hmem ↦ absurd (Finset.mem_univ α) hmem)]
    rw [extendMomentZero_of_le c α.2]; simp
  have h3 : (∑ β : MultiIndexBound D M,
        (if 0 < α.1 d ∧ β.1 = α.1 - (Pi.single d 1 : Fin D → ℕ) then
          Real.sqrt TBar else 0) * c β) =
      if 0 < α.1 d then Real.sqrt TBar * extendMomentZero M c (α.1 - Pi.single d 1) else 0 := by
    split_ifs with hd
    · have hsub : ∑ k : Fin D, (α.1 - (Pi.single d 1 : Fin D → ℕ)) k ≤ M :=
        (sum_sub_single_le α.1 d).trans α.2
      let β₁ : MultiIndexBound D M := ⟨α.1 - Pi.single d 1, hsub⟩
      rw [Finset.sum_eq_single β₁
        (fun β _ hne ↦ by
          have hne1 : β.1 ≠ α.1 - (Pi.single d 1 : Fin D → ℕ) := fun h ↦ hne (Subtype.ext h)
          simp [hd, hne1])
        (fun hmem ↦ absurd (Finset.mem_univ β₁) hmem)]
      rw [extendMomentZero_of_le c hsub]
      simp [β₁, hd]
    · rw [Finset.sum_eq_zero]
      intro β _; simp [hd]
  rw [hsplit, h1, h2, h3, hermiteMomentFlux_apply]

/-- Necessary and sufficient closure characterization equating the truncated matrix convection
product `A_d *ᵥ (fun β ↦ fCoeff β.1)` with the untruncated `hermiteMomentFlux` on all
`α : MultiIndexBound D M`. -/
theorem convectionMatrix_mulVec_eq_hermiteMomentFlux_iff {M : ℕ}
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (d : Fin D) (fCoeff : (Fin D → ℕ) → ℝ) :
    (∀ α : MultiIndexBound D M,
      (convectionMatrix D M uBar TBar d *ᵥ (fun β ↦ fCoeff β.1)) α =
        hermiteMomentFlux uBar TBar fCoeff d α.1) ↔
      Real.sqrt TBar = 0 ∨
        ∀ α : MultiIndexBound D M, ∑ k : Fin D, α.1 k = M →
          fCoeff (α.1 + Pi.single d 1) = 0 := by
  let c : MultiIndexBound D M → ℝ := fun β ↦ fCoeff β.1
  have hpt : ∀ α : MultiIndexBound D M,
      (convectionMatrix D M uBar TBar d *ᵥ c) α = hermiteMomentFlux uBar TBar fCoeff d α.1 ↔
        ((α.1 d : ℝ) + 1) * Real.sqrt TBar * extendMomentZero M c (α.1 + Pi.single d 1) =
          ((α.1 d : ℝ) + 1) * Real.sqrt TBar * fCoeff (α.1 + Pi.single d 1) := by
    intro α
    rw [convectionMatrix_mulVec_eq_hermiteMomentFlux, hermiteMomentFlux_apply,
      hermiteMomentFlux_apply, extendMomentZero_of_le c α.2]
    have hsub_eq : (if 0 < α.1 d then
          Real.sqrt TBar * extendMomentZero M c (α.1 - Pi.single d 1) else 0) =
        if 0 < α.1 d then Real.sqrt TBar * fCoeff (α.1 - Pi.single d 1) else 0 := by
      split_ifs with hd
      · rw [extendMomentZero_of_le c ((sum_sub_single_le α.1 d).trans α.2)]
      · rfl
    rw [hsub_eq]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    by_cases hs : Real.sqrt TBar = 0
    · exact Or.inl hs
    · refine Or.inr fun α hsum ↦ ?_
      have hα := (hpt α).mp (h α)
      rw [extendMomentZero_add_single_eq_zero_of_sum_eq c hsum, mul_zero] at hα
      have hpos : ((α.1 d : ℝ) + 1) * Real.sqrt TBar ≠ 0 :=
        mul_ne_zero (by positivity) hs
      exact (mul_eq_zero.mp hα.symm).resolve_left hpos
  · rintro (hs | hcl) α
    · exact (hpt α).mpr (by simp [hs])
    · refine (hpt α).mpr ?_
      rcases Nat.lt_or_eq_of_le α.2 with hlt | hsum
      · have hadd : ∑ k : Fin D, (α.1 + (Pi.single d 1 : Fin D → ℕ)) k ≤ M := by
          rw [sum_add_single_eq]; omega
        rw [extendMomentZero_of_le c hadd]
      · rw [extendMomentZero_add_single_eq_zero_of_sum_eq c hsum, hcl α hsum]

/-- Truncated Hermite spectral ansatz (`\eqref{eq:trun-expan}`) synthesized from space-time
dependent moment coefficients `fCoeff : ℝ → EuclideanSpace ℝ (Fin D) → MultiIndexBound D M → ℝ`.
-/
noncomputable def hermiteSynthesis {D : ℕ} (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (M : ℕ) (fCoeff : ℝ → EuclideanSpace ℝ (Fin D) → MultiIndexBound D M → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ α : MultiIndexBound D M, fCoeff t x α * hermiteBasisFun α.1 uBar TBar v

/-- Definitional unfolding of `hermiteSynthesis`. -/
theorem hermiteSynthesis_def {D : ℕ} (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (M : ℕ) (fCoeff : ℝ → EuclideanSpace ℝ (Fin D) → MultiIndexBound D M → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    hermiteSynthesis uBar TBar M fCoeff t x = fun v ↦
      ∑ α : MultiIndexBound D M, fCoeff t x α * hermiteBasisFun α.1 uBar TBar v := by rfl

/-- Pointwise evaluation of `hermiteSynthesis`. -/
@[simp, grind =]
lemma hermiteSynthesis_apply {D : ℕ} (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (M : ℕ) (fCoeff : ℝ → EuclideanSpace ℝ (Fin D) → MultiIndexBound D M → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin D)) :
    hermiteSynthesis uBar TBar M fCoeff t x v =
      ∑ α : MultiIndexBound D M, fCoeff t x α * hermiteBasisFun α.1 uBar TBar v := by rfl

/-- Exact Hermite moment recovery for `hermiteSynthesis` when `0 < TBar`. -/
theorem hermiteCoeff_hermiteSynthesis (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ}
    (hT : 0 < TBar) (M : ℕ)
    (fCoeff : ℝ → EuclideanSpace ℝ (Fin D) → MultiIndexBound D M → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) (β : Fin D → ℕ) :
    hermiteCoeff uBar TBar (hermiteSynthesis uBar TBar M fCoeff t x) β =
      extendMomentZero M (fCoeff t x) β := by
  have hcongr : (fun v ↦ hermiteSynthesis uBar TBar M fCoeff t x v *
        hermitePolyMV β uBar TBar v) =
      fun v ↦ ∑ α : MultiIndexBound D M, fCoeff t x α *
        (hermitePolyMV β uBar TBar v * hermiteBasisFun α.1 uBar TBar v) := by
    ext v; rw [hermiteSynthesis_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hint : ∀ α : MultiIndexBound D M, Integrable (fun v ↦ fCoeff t x α *
      (hermitePolyMV β uBar TBar v * hermiteBasisFun α.1 uBar TBar v)) := fun α ↦ by
    have hmul : (fun v ↦ hermitePolyMV β uBar TBar v * hermiteBasisFun α.1 uBar TBar v) =
        fun v ↦ hermitePolyMV β uBar TBar v * hermitePolyMV α.1 uBar TBar v *
          globalMaxwellian 1 uBar TBar v := by
      ext v; rw [hermiteBasisFun_apply]; ring
    exact ((integrable_hermitePolyMV_mul_globalMaxwellian β α.1 uBar hT 1).congr
      (Filter.Eventually.of_forall fun v ↦ congrFun hmul.symm v)).const_mul _
  rw [hermiteCoeff_apply, hcongr, integral_finsetSum Finset.univ fun α _ ↦ hint α]
  simp_rw [integral_const_mul, integral_hermitePolyMV_mul_hermiteBasisFun β _ uBar hT]
  have hfac : (∏ d : Fin D, ((β d)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun d _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  by_cases hβ : ∑ d : Fin D, β d ≤ M
  · rw [extendMomentZero_of_le _ hβ]
    let b : MultiIndexBound D M := ⟨β, hβ⟩
    rw [Finset.sum_eq_single b
      (fun α _ hne ↦ by simp [show β ≠ α.1 from fun h ↦ hne (Subtype.ext h.symm)])
      (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    simp only [b, ↓reduceIte]; field_simp [hfac]
  · rw [extendMomentZero_apply]
    simp only [hβ, ↓reduceDIte]
    rw [Finset.sum_eq_zero fun α _ ↦ by simp [show β ≠ α.1 from fun h ↦ hβ (h ▸ α.2)],
      mul_zero]

private lemma integrable_hermiteBasisFun_mul_hermitePolyMV (uBar : EuclideanSpace ℝ (Fin D))
    {TBar : ℝ} (hT : 0 < TBar) (α β : Fin D → ℕ) :
    Integrable (fun v ↦ hermiteBasisFun α uBar TBar v * hermitePolyMV β uBar TBar v) := by
  have hmul : (fun v ↦ hermitePolyMV α uBar TBar v * hermitePolyMV β uBar TBar v *
        globalMaxwellian 1 uBar TBar v) =
      fun v ↦ hermiteBasisFun α uBar TBar v * hermitePolyMV β uBar TBar v := by
    ext v; rw [hermiteBasisFun_apply]; ring
  exact (integrable_hermitePolyMV_mul_globalMaxwellian α β uBar hT 1).congr
    (Filter.Eventually.of_forall fun v ↦ congrFun hmul v)

private lemma integrable_coord_mul_hermiteBasisFun_mul_hermitePolyMV
    (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ} (hT : 0 < TBar) (d : Fin D) (α β : Fin D → ℕ) :
    Integrable
      (fun v ↦ v d * hermiteBasisFun α uBar TBar v * hermitePolyMV β uBar TBar v) := by
  have hpt : (fun v ↦ v d * hermiteBasisFun α uBar TBar v * hermitePolyMV β uBar TBar v) =
      fun v ↦
        Real.sqrt TBar *
            (hermiteBasisFun (α + Pi.single d 1) uBar TBar v * hermitePolyMV β uBar TBar v) +
          uBar d * (hermiteBasisFun α uBar TBar v * hermitePolyMV β uBar TBar v) +
          ((α d : ℝ) * Real.sqrt TBar) *
            (hermiteBasisFun (α - Pi.single d 1) uBar TBar v * hermitePolyMV β uBar TBar v) := by
    ext v
    have h := coord_mul_hermiteBasisFun α uBar hT d v
    linear_combination hermitePolyMV β uBar TBar v * h
  rw [hpt]
  exact (((integrable_hermiteBasisFun_mul_hermitePolyMV uBar hT (α + Pi.single d 1) β).const_mul
    _).add ((integrable_hermiteBasisFun_mul_hermitePolyMV uBar hT α β).const_mul _)).add
    ((integrable_hermiteBasisFun_mul_hermitePolyMV uBar hT (α - Pi.single d 1) β).const_mul _)

private lemma integrable_hermiteSynthesis_mul_hermitePolyMV (uBar : EuclideanSpace ℝ (Fin D))
    {TBar : ℝ} (hT : 0 < TBar) (M : ℕ)
    (fCoeff : ℝ → EuclideanSpace ℝ (Fin D) → MultiIndexBound D M → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) (γ : Fin D → ℕ) :
    Integrable
      (fun v ↦ hermiteSynthesis uBar TBar M fCoeff t x v * hermitePolyMV γ uBar TBar v) := by
  have hpt : (fun v ↦ hermiteSynthesis uBar TBar M fCoeff t x v * hermitePolyMV γ uBar TBar v) =
      fun v ↦ ∑ α : MultiIndexBound D M,
        fCoeff t x α * (hermiteBasisFun α.1 uBar TBar v * hermitePolyMV γ uBar TBar v) := by
    ext v; rw [hermiteSynthesis_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun α _ ↦
    (integrable_hermiteBasisFun_mul_hermitePolyMV uBar hT α.1 γ).const_mul _

private lemma hermiteCoeff_add (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin D) → ℝ} (α : Fin D → ℕ)
    (h1 : Integrable (fun v ↦ g₁ v * hermitePolyMV α uBar TBar v))
    (h2 : Integrable (fun v ↦ g₂ v * hermitePolyMV α uBar TBar v)) :
    hermiteCoeff uBar TBar (fun v ↦ g₁ v + g₂ v) α =
      hermiteCoeff uBar TBar g₁ α + hermiteCoeff uBar TBar g₂ α := by
  simp only [hermiteCoeff_apply, add_mul]
  rw [integral_add h1 h2, mul_add]

private lemma hermiteCoeff_const_mul (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (c : ℝ)
    (g : EuclideanSpace ℝ (Fin D) → ℝ) (α : Fin D → ℕ) :
    hermiteCoeff uBar TBar (fun v ↦ c * g v) α = c * hermiteCoeff uBar TBar g α := by
  have hpt : (fun v ↦ c * g v * hermitePolyMV α uBar TBar v) =
      fun v ↦ c * (g v * hermitePolyMV α uBar TBar v) := by ext v; ring
  rw [hermiteCoeff_apply, hermiteCoeff_apply, hpt, integral_const_mul]
  ring

private lemma hermiteCoeff_finset_sum {ι : Type*} (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (s : Finset ι) (g : ι → EuclideanSpace ℝ (Fin D) → ℝ) (α : Fin D → ℕ)
    (hg : ∀ i ∈ s, Integrable (fun v ↦ g i v * hermitePolyMV α uBar TBar v)) :
    hermiteCoeff uBar TBar (fun v ↦ ∑ i ∈ s, g i v) α =
      ∑ i ∈ s, hermiteCoeff uBar TBar (g i) α := by
  have hpt : (fun v ↦ (∑ i ∈ s, g i v) * hermitePolyMV α uBar TBar v) =
      fun v ↦ ∑ i ∈ s, g i v * hermitePolyMV α uBar TBar v := by
    ext v; rw [Finset.sum_mul]
  rw [hermiteCoeff_apply, hpt, integral_finsetSum s hg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hermiteCoeff_apply uBar TBar (g i) α).symm

/-- Exact Hermite projection of `kineticTransportLHS` on the truncated expansion
`hermiteSynthesis uBar TBar M fCoeff` onto mode `β : MultiIndexBound D M`. -/
theorem hermiteCoeff_kineticTransportLHS_hermiteSynthesis
    (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ} (hT : 0 < TBar) (M : ℕ)
    (fCoeff : ℝ → EuclideanSpace ℝ (Fin D) → MultiIndexBound D M → ℝ)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (ht : ∀ α : MultiIndexBound D M, DifferentiableAt ℝ (fun s ↦ fCoeff s x α) t)
    (hx : ∀ α : MultiIndexBound D M, DifferentiableAt ℝ (fun y ↦ fCoeff t y α) x)
    (β : MultiIndexBound D M) :
    hermiteCoeff uBar TBar (kineticTransportLHS (hermiteSynthesis uBar TBar M fCoeff) t x) β.1 =
      deriv (fun s ↦ fCoeff s x β) t +
        ∑ d : Fin D, (convectionMatrix D M uBar TBar d *ᵥ
          (fun α ↦ fderiv ℝ (fun y ↦ fCoeff t y α) x (EuclideanSpace.single d 1))) β := by
  let dtCoeff : MultiIndexBound D M → ℝ := fun α ↦ deriv (fun s ↦ fCoeff s x α) t
  let dxCoeff : Fin D → MultiIndexBound D M → ℝ := fun d α ↦
    fderiv ℝ (fun y ↦ fCoeff t y α) x (EuclideanSpace.single d 1)
  let synDt : EuclideanSpace ℝ (Fin D) → ℝ :=
    hermiteSynthesis uBar TBar M (fun _ _ ↦ dtCoeff) t x
  let synDx : Fin D → EuclideanSpace ℝ (Fin D) → ℝ := fun d ↦
    hermiteSynthesis uBar TBar M (fun _ _ ↦ dxCoeff d) t x
  have hpt : kineticTransportLHS (hermiteSynthesis uBar TBar M fCoeff) t x =
      fun v ↦ synDt v + ∑ d : Fin D, v d * synDx d v := by
    ext v
    rw [kineticTransportLHS_apply]
    have hdt : deriv (fun s ↦ hermiteSynthesis uBar TBar M fCoeff s x v) t = synDt v := by
      simp_rw [hermiteSynthesis_apply]
      rw [deriv_fun_sum fun α _ ↦ (ht α).mul_const _]
      exact Finset.sum_congr rfl fun α _ ↦ ((ht α).hasDerivAt.mul_const _).deriv
    have hdx : fderiv ℝ (fun y ↦ hermiteSynthesis uBar TBar M fCoeff t y v) x v =
        ∑ d : Fin D, v d * synDx d v := by
      simp_rw [hermiteSynthesis_apply]
      rw [fderiv_fun_sum fun α _ ↦ (hx α).mul_const _]
      simp_rw [fderiv_mul_const (hx _)]
      simp only [sum_apply, smul_apply, smul_eq_mul]
      have hlin : ∀ α : MultiIndexBound D M,
          fderiv ℝ (fun y ↦ fCoeff t y α) x v = ∑ d : Fin D, v d * dxCoeff d α := fun α ↦ by
        conv_lhs => rw [eq_sum_smul_single v]
        simp only [map_sum, map_smul, smul_eq_mul, dxCoeff]
      simp_rw [hlin, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp [synDx]; rw [hermiteSynthesis_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hdt, hdx]
  have hi_dt : Integrable (fun v ↦ synDt v * hermitePolyMV β.1 uBar TBar v) :=
    integrable_hermiteSynthesis_mul_hermitePolyMV uBar hT M (fun _ _ ↦ dtCoeff) t x β.1
  have hi_dx : ∀ d : Fin D,
      Integrable (fun v ↦ (v d * synDx d v) * hermitePolyMV β.1 uBar TBar v) := fun d ↦ by
    have heq : (fun v ↦ (v d * synDx d v) * hermitePolyMV β.1 uBar TBar v) =
        fun v ↦ ∑ α : MultiIndexBound D M, dxCoeff d α *
          (v d * hermiteBasisFun α.1 uBar TBar v * hermitePolyMV β.1 uBar TBar v) := by
      ext v; dsimp [synDx]; rw [hermiteSynthesis_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ ↦ by simp only [mul_assoc, mul_left_comm]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun α _ ↦
      (integrable_coord_mul_hermiteBasisFun_mul_hermitePolyMV uBar hT d α.1 β.1).const_mul _
  have hi_sum : Integrable
      (fun v ↦ (∑ d : Fin D, v d * synDx d v) * hermitePolyMV β.1 uBar TBar v) := by
    have heq : (fun v ↦ (∑ d : Fin D, v d * synDx d v) * hermitePolyMV β.1 uBar TBar v) =
        fun v ↦ ∑ d : Fin D, (v d * synDx d v) * hermitePolyMV β.1 uBar TBar v := by
      ext v; rw [Finset.sum_mul]
    rw [heq]; exact integrable_finsetSum Finset.univ fun d _ ↦ hi_dx d
  rw [hpt, hermiteCoeff_add uBar TBar β.1 hi_dt hi_sum,
    hermiteCoeff_finset_sum uBar TBar Finset.univ (fun d v ↦ v d * synDx d v) β.1
      fun d _ ↦ hi_dx d]
  have h1 : hermiteCoeff uBar TBar synDt β.1 = deriv (fun s ↦ fCoeff s x β) t := by
    rw [hermiteCoeff_hermiteSynthesis uBar hT M _ t x β.1, extendMomentZero_of_le dtCoeff β.2]
  have h2 : ∀ d : Fin D, hermiteCoeff uBar TBar (fun v ↦ v d * synDx d v) β.1 =
      (convectionMatrix D M uBar TBar d *ᵥ dxCoeff d) β := fun d ↦ by
    rw [hermiteCoeff_coord_mul_eq_hermiteMomentFlux hT β.1 d
      (integrable_hermiteSynthesis_mul_hermitePolyMV uBar hT M _ t x _)
      (integrable_hermiteSynthesis_mul_hermitePolyMV uBar hT M _ t x _)
      (integrable_hermiteSynthesis_mul_hermitePolyMV uBar hT M _ t x _)]
    have hcoeff : hermiteCoeff uBar TBar (synDx d) = extendMomentZero M (dxCoeff d) :=
      funext fun γ ↦ hermiteCoeff_hermiteSynthesis uBar hT M _ t x γ
    rw [hcoeff, convectionMatrix_mulVec_eq_hermiteMomentFlux]
  rw [h1]; simp_rw [h2]; dsimp [dxCoeff]

/-- Galerkin derivation of the truncated Hermite moment PDE system (`\eqref{eq:moment1}` and
`\eqref{eq:moment}` with closure `\eqref{eq:closure}`) from the Hermite projection of
`\eqref{eq:Boltz}` onto `hermiteSynthesis uBar TBar M fCoeff`. -/
theorem galerkin_moment_system_of_kineticTransport
    (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ} (hT : 0 < TBar) (M : ℕ)
    {ε : ℝ} (hε : ε ≠ 0) (M_q : EuclideanSpace ℝ (Fin D) → ℝ)
    (fCoeff : ℝ → EuclideanSpace ℝ (Fin D) → MultiIndexBound D M → ℝ)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (ht : ∀ α : MultiIndexBound D M, DifferentiableAt ℝ (fun s ↦ fCoeff s x α) t)
    (hx : ∀ α : MultiIndexBound D M, DifferentiableAt ℝ (fun y ↦ fCoeff t y α) x)
    (hMq : ∀ β : MultiIndexBound D M,
      Integrable (fun v ↦ M_q v * hermitePolyMV β.1 uBar TBar v))
    (hgal : ∀ β : MultiIndexBound D M,
      hermiteCoeff uBar TBar (kineticTransportLHS (hermiteSynthesis uBar TBar M fCoeff) t x) β.1 =
        hermiteCoeff uBar TBar
          (fun v ↦ ε⁻¹ * quantumBGKOp M_q (hermiteSynthesis uBar TBar M fCoeff t x) v) β.1) :
    ((fun β : MultiIndexBound D M ↦ deriv (fun s ↦ fCoeff s x β) t) +
        ∑ d : Fin D, convectionMatrix D M uBar TBar d *ᵥ
          (fun α : MultiIndexBound D M ↦
            fderiv ℝ (fun y ↦ fCoeff t y α) x (EuclideanSpace.single d 1)) =
      ε⁻¹ • hermiteBGKCollisionCoeff
        (fun α : MultiIndexBound D M ↦ hermiteCoeff uBar TBar M_q α.1) (fCoeff t x)) ∧
      (ε • ((fun β : MultiIndexBound D M ↦ deriv (fun s ↦ fCoeff s x β) t) +
          ∑ d : Fin D, convectionMatrix D M uBar TBar d *ᵥ
            (fun α : MultiIndexBound D M ↦
              fderiv ℝ (fun y ↦ fCoeff t y α) x (EuclideanSpace.single d 1))) =
        hermiteBGKCollisionCoeff
          (fun α : MultiIndexBound D M ↦ hermiteCoeff uBar TBar M_q α.1) (fCoeff t x)) ∧
      (∀ β : MultiIndexBound D M,
        deriv (fun s ↦ fCoeff s x β) t +
          ∑ d : Fin D, hermiteMomentFlux uBar TBar
            (extendMomentZero M
              (fun α ↦ fderiv ℝ (fun y ↦ fCoeff t y α) x (EuclideanSpace.single d 1)))
            d β.1 =
          ε⁻¹ * hermiteBGKCollisionCoeff (hermiteCoeff uBar TBar M_q)
            (extendMomentZero M (fCoeff t x)) β.1) := by
  have hcomp : ∀ β : MultiIndexBound D M,
      deriv (fun s ↦ fCoeff s x β) t +
        ∑ d : Fin D, (convectionMatrix D M uBar TBar d *ᵥ
          (fun α : MultiIndexBound D M ↦
            fderiv ℝ (fun y ↦ fCoeff t y α) x (EuclideanSpace.single d 1))) β =
        ε⁻¹ * hermiteBGKCollisionCoeff (hermiteCoeff uBar TBar M_q)
          (extendMomentZero M (fCoeff t x)) β.1 := fun β ↦ by
    have hL := hermiteCoeff_kineticTransportLHS_hermiteSynthesis uBar hT M fCoeff ht hx β
    have hR : hermiteCoeff uBar TBar
          (fun v ↦ ε⁻¹ * quantumBGKOp M_q (hermiteSynthesis uBar TBar M fCoeff t x) v) β.1 =
        ε⁻¹ * hermiteBGKCollisionCoeff (hermiteCoeff uBar TBar M_q)
          (extendMomentZero M (fCoeff t x)) β.1 := by
      rw [hermiteCoeff_const_mul,
        hermiteCoeff_quantumBGKOp uBar TBar β.1 (hMq β)
          (integrable_hermiteSynthesis_mul_hermitePolyMV uBar hT M fCoeff t x β.1),
        hermiteBGKCollisionCoeff_apply, hermiteCoeff_hermiteSynthesis uBar hT M fCoeff t x β.1,
        hermiteBGKCollisionCoeff_apply]
    rw [← hL, hgal β, hR]
  refine ⟨funext fun β ↦ ?_, funext fun β ↦ ?_, fun β ↦ ?_⟩
  · have hc := hcomp β
    rw [hermiteBGKCollisionCoeff_apply, extendMomentZero_of_le (fCoeff t x) β.2] at hc
    simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hermiteBGKCollisionCoeff_apply] using hc
  · have hc := congrArg (ε * ·) (hcomp β)
    rw [← mul_assoc, mul_inv_cancel₀ hε, one_mul, hermiteBGKCollisionCoeff_apply,
      extendMomentZero_of_le (fCoeff t x) β.2] at hc
    simpa [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul,
      hermiteBGKCollisionCoeff_apply] using hc
  · simpa [convectionMatrix_mulVec_eq_hermiteMomentFlux] using hcomp β

private lemma aestronglyMeasurable_deriv_of_nhds
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) {t : ℝ}
    (hg_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (g s) volume)
    (hg_diff : ∀ v : EuclideanSpace ℝ (Fin D), DifferentiableAt ℝ (fun r ↦ g r v) t) :
    AEStronglyMeasurable (fun v ↦ deriv (fun r ↦ g r v) t) volume := by
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp hg_meas
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let h : ℕ → ℝ := fun n ↦ ((n + N + 1 : ℕ) : ℝ)⁻¹
  have hh_pos : ∀ n : ℕ, 0 < h n := fun n ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hh_lt : ∀ n : ℕ, h n < δ := fun n ↦ by
    have hle : h n ≤ (1 : ℝ) / ((N : ℝ) + 1) := by
      rw [one_div]; exact inv_anti₀ (by positivity) (by push_cast; linarith)
    exact hle.trans_lt hN
  have hseq_meas : ∀ n : ℕ,
      AEStronglyMeasurable (fun v ↦ (h n)⁻¹ * (g (t + h n) v - g t v)) volume := fun n ↦ by
    have hm1 : AEStronglyMeasurable (g (t + h n)) volume := hball (by
      rw [Metric.mem_ball, dist_self_add_left, Real.norm_of_nonneg (hh_pos n).le]
      exact hh_lt n)
    have hm0 : AEStronglyMeasurable (g t) volume := hball (Metric.mem_ball_self hδ)
    exact (hm1.sub hm0).const_mul (h n)⁻¹
  have hh_tendsto : Filter.Tendsto h Filter.atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦ hh_pos n⟩
    have hadd : Filter.Tendsto (fun n : ℕ ↦ ((n + (N + 1) : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat (N + 1))
    simpa [h, Function.comp_def, Nat.cast_add, add_assoc] using tendsto_inv_atTop_zero.comp hadd
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hseq_meas
    (Filter.Eventually.of_forall ?_)
  intro v
  have hsl := ((hg_diff v).hasDerivAt.tendsto_slope_zero_right).comp hh_tendsto
  simpa [Function.comp_def, smul_eq_mul] using hsl

private lemma aestronglyMeasurable_fderiv_of_nhds
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    {x : EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (g y) volume)
    (hg_diff : ∀ v : EuclideanSpace ℝ (Fin D), DifferentiableAt ℝ (fun z ↦ g z v) x) :
    AEStronglyMeasurable (fun v ↦ fderiv ℝ (fun z ↦ g z v) x) volume := by
  have hcoord : ∀ d : Fin D, AEStronglyMeasurable
      (fun v ↦ fderiv ℝ (fun z ↦ g z v) x (EuclideanSpace.single d 1)) volume := fun d ↦ by
    let ed : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single d (1 : ℝ)
    have hcont : Filter.Tendsto (fun s : ℝ ↦ x + s • ed) (𝓝 0) (𝓝 x) := by
      have hc : ContinuousAt (fun s : ℝ ↦ x + s • ed) (0 : ℝ) :=
        continuousAt_const.add ((continuousAt_id (x := (0 : ℝ))).smul continuousAt_const)
      simpa using hc.tendsto
    have hm : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun v ↦ g (x + s • ed) v) volume :=
      hcont.eventually hg_meas
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • ed) ed 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ed).const_add x
    have hd : ∀ v : EuclideanSpace ℝ (Fin D),
        HasDerivAt (fun s : ℝ ↦ g (x + s • ed) v) (fderiv ℝ (fun z ↦ g z v) x ed) 0 := fun v ↦
      (hg_diff v).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hderiv : (fun v ↦ fderiv ℝ (fun z ↦ g z v) x ed) =
        fun v ↦ deriv (fun s : ℝ ↦ g (x + s • ed) v) 0 := funext fun v ↦ (hd v).deriv.symm
    simpa [ed, hderiv] using aestronglyMeasurable_deriv_of_nhds
      (fun s v ↦ g (x + s • ed) v) hm (fun v ↦ (hd v).differentiableAt)
  have heq : (fun v ↦ fderiv ℝ (fun z ↦ g z v) x) =
      fun v ↦ ∑ d : Fin D,
        (fderiv ℝ (fun z ↦ g z v) x (EuclideanSpace.single d 1)) •
          (EuclideanSpace.proj d : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) := by
    ext v w
    simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    conv_lhs => rw [eq_sum_smul_single w]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun d _ ↦
    (hcoord d).smul_const (EuclideanSpace.proj d : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)

private lemma eq_smul_of_eq_inv_smul {ι : Type*} {ε : ℝ} (hε : ε ≠ 0) {x y : ι → ℝ}
    (h : x = ε⁻¹ • y) : x = ε⁻¹ • y ∧ ε • x = y :=
  ⟨h, by rw [h, smul_inv_smul₀ hε]⟩

/-- Derivation of the Hermite moment PDE system (`\eqref{eq:moment}` and, under Grad's closure
`\eqref{eq:closure}`, matrix form `\eqref{eq:moment1}`) for any pointwise solution of
`\eqref{eq:Boltz}` satisfying Leibniz dominated differentiation under the velocity integral. -/
theorem moment_system_of_pointwise_kineticTransport
    (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ} (hT : 0 < TBar) (M : ℕ)
    {ε : ℝ} (hε : ε ≠ 0) (M_q : EuclideanSpace ℝ (Fin D) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hpde : ∀ v : EuclideanSpace ℝ (Fin D),
      kineticTransportLHS f t x v = ε⁻¹ * quantumBGKOp M_q (f t x) v)
    {I_t : Set ℝ} (hIt : I_t ∈ 𝓝 t)
    {I_x : Set (EuclideanSpace ℝ (Fin D))} (hIx : I_x ∈ 𝓝 x)
    (hf_t_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun v ↦ f s x v) volume)
    (hf_x_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun v ↦ f t y v) volume)
    (hf_t_diff : ∀ s ∈ I_t, ∀ v, DifferentiableAt ℝ (fun r ↦ f r x v) s)
    (hf_x_diff : ∀ y ∈ I_x, ∀ v, DifferentiableAt ℝ (fun z ↦ f t z v) y)
    {bound_t bound_x : EuclideanSpace ℝ (Fin D) → ℝ}
    (hbt_le : ∀ s ∈ I_t, ∀ v, ‖deriv (fun r ↦ f r x v) s‖ ≤ bound_t v)
    (hbx_le : ∀ y ∈ I_x, ∀ v, ‖fderiv ℝ (fun z ↦ f t z v) y‖ ≤ bound_x v)
    (hbt_int : ∀ γ : Fin D → ℕ, ∑ k : Fin D, γ k ≤ M →
      Integrable (fun v ↦ bound_t v * |hermitePolyMV γ uBar TBar v|))
    (hbx_int : ∀ γ : Fin D → ℕ, ∑ k : Fin D, γ k ≤ M + 1 →
      Integrable (fun v ↦ bound_x v * |hermitePolyMV γ uBar TBar v|))
    (hf_int : ∀ γ : Fin D → ℕ, ∑ k : Fin D, γ k ≤ M + 1 →
      Integrable (fun v ↦ f t x v * hermitePolyMV γ uBar TBar v))
    (hMq_int : ∀ β : MultiIndexBound D M,
      Integrable (fun v ↦ M_q v * hermitePolyMV β.1 uBar TBar v)) :
    (∀ β : MultiIndexBound D M,
      deriv (fun s ↦ hermiteCoeff uBar TBar (f s x) β.1) t +
        ∑ d : Fin D, hermiteMomentFlux uBar TBar
          (fun γ ↦ fderiv ℝ (fun y ↦ hermiteCoeff uBar TBar (f t y) γ) x
            (EuclideanSpace.single d 1))
          d β.1 =
        ε⁻¹ * hermiteBGKCollisionCoeff (hermiteCoeff uBar TBar M_q)
          (hermiteCoeff uBar TBar (f t x)) β.1) ∧
      ((∀ d : Fin D, ∀ α : MultiIndexBound D M, ∑ k : Fin D, α.1 k = M →
          fderiv ℝ (fun y ↦ hermiteCoeff uBar TBar (f t y) (α.1 + Pi.single d 1)) x
            (EuclideanSpace.single d 1) = 0) →
        ((fun β : MultiIndexBound D M ↦
              deriv (fun s ↦ hermiteCoeff uBar TBar (f s x) β.1) t) +
            ∑ d : Fin D, convectionMatrix D M uBar TBar d *ᵥ
              (fun α : MultiIndexBound D M ↦
                fderiv ℝ (fun y ↦ hermiteCoeff uBar TBar (f t y) α.1) x
                  (EuclideanSpace.single d 1)) =
          ε⁻¹ • hermiteBGKCollisionCoeff
            (fun α : MultiIndexBound D M ↦ hermiteCoeff uBar TBar M_q α.1)
            (fun α : MultiIndexBound D M ↦ hermiteCoeff uBar TBar (f t x) α.1)) ∧
        (ε • ((fun β : MultiIndexBound D M ↦
              deriv (fun s ↦ hermiteCoeff uBar TBar (f s x) β.1) t) +
            ∑ d : Fin D, convectionMatrix D M uBar TBar d *ᵥ
              (fun α : MultiIndexBound D M ↦
                fderiv ℝ (fun y ↦ hermiteCoeff uBar TBar (f t y) α.1) x
                  (EuclideanSpace.single d 1))) =
          hermiteBGKCollisionCoeff
            (fun α : MultiIndexBound D M ↦ hermiteCoeff uBar TBar M_q α.1)
            (fun α : MultiIndexBound D M ↦ hermiteCoeff uBar TBar (f t x) α.1))) := by
  have ht_in : t ∈ I_t := mem_of_mem_nhds hIt
  have hx_in : x ∈ I_x := mem_of_mem_nhds hIx
  have hdt_meas_base : AEStronglyMeasurable (fun v ↦ deriv (fun r ↦ f r x v) t) volume :=
    aestronglyMeasurable_deriv_of_nhds (fun r v ↦ f r x v) hf_t_meas (hf_t_diff t ht_in)
  have hdx_meas_base : AEStronglyMeasurable (fun v ↦ fderiv ℝ (fun z ↦ f t z v) x) volume :=
    aestronglyMeasurable_fderiv_of_nhds (fun z v ↦ f t z v) hf_x_meas (hf_x_diff x hx_in)
  have ht_deriv : ∀ β : MultiIndexBound D M,
      Integrable (fun v ↦ deriv (fun r ↦ f r x v) t * hermitePolyMV β.1 uBar TBar v) ∧
        deriv (fun s ↦ hermiteCoeff uBar TBar (f s x) β.1) t =
          hermiteCoeff uBar TBar (fun v ↦ deriv (fun r ↦ f r x v) t) β.1 := fun β ↦ by
    have hcont : Continuous (hermitePolyMV β.1 uBar TBar) :=
      continuous_hermitePolyMV β.1 uBar TBar
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s v ↦ f s x v * hermitePolyMV β.1 uBar TBar v)
      (F' := fun s v ↦ deriv (fun r ↦ f r x v) s * hermitePolyMV β.1 uBar TBar v)
      (bound := fun v ↦ bound_t v * |hermitePolyMV β.1 uBar TBar v|)
      hIt
      (hf_t_meas.mono fun s hs ↦ hs.mul hcont.aestronglyMeasurable)
      (hf_int β.1 (Nat.le_succ_of_le β.2))
      (hdt_meas_base.mul hcont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hbt_le s hs v)
          (abs_nonneg _))
      (hbt_int β.1 β.2)
      (Filter.Eventually.of_forall fun v s hs ↦ (hf_t_diff s hs v).hasDerivAt.mul_const _)
    refine ⟨hdom.1, ?_⟩
    have hc : HasDerivAt (fun s ↦ hermiteCoeff uBar TBar (f s x) β.1)
        (hermiteCoeff uBar TBar (fun v ↦ deriv (fun r ↦ f r x v) t) β.1) t := by
      simpa only [hermiteCoeff_apply] using hdom.2.const_mul (∏ k : Fin D, ((β.1 k)! : ℝ))⁻¹
    exact hc.deriv
  have hx_fderiv : ∀ γ : Fin D → ℕ, ∑ k : Fin D, γ k ≤ M + 1 → ∀ d : Fin D,
      Integrable (fun v ↦
        fderiv ℝ (fun z ↦ f t z v) x (EuclideanSpace.single d 1) * hermitePolyMV γ uBar TBar v) ∧
        fderiv ℝ (fun y ↦ hermiteCoeff uBar TBar (f t y) γ) x (EuclideanSpace.single d 1) =
          hermiteCoeff uBar TBar
            (fun v ↦ fderiv ℝ (fun z ↦ f t z v) x (EuclideanSpace.single d 1)) γ :=
    fun γ hγ d ↦ by
      have hcont : Continuous (hermitePolyMV γ uBar TBar) := continuous_hermitePolyMV γ uBar TBar
      let F' : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →
          (EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) :=
        fun y v ↦ hermitePolyMV γ uBar TBar v • fderiv ℝ (fun z ↦ f t z v) y
      have hF'x_meas : AEStronglyMeasurable (F' x) volume :=
        hcont.aestronglyMeasurable.smul hdx_meas_base
      have hF'x_int : Integrable (F' x) volume :=
        (hbx_int γ hγ).mono' hF'x_meas (Filter.Eventually.of_forall fun v ↦ by
          dsimp [F']; rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hbx_le x hx_in v) (abs_nonneg _))
      have hdom := hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun y v ↦ f t y v * hermitePolyMV γ uBar TBar v)
        (F' := F')
        (bound := fun v ↦ bound_x v * |hermitePolyMV γ uBar TBar v|)
        hIx
        (hf_x_meas.mono fun y hy ↦ hy.mul hcont.aestronglyMeasurable)
        (hf_int γ hγ)
        hF'x_meas
        (Filter.Eventually.of_forall fun v y hy ↦ by
          dsimp [F']; rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hbx_le y hy v) (abs_nonneg _))
        (hbx_int γ hγ)
        (Filter.Eventually.of_forall fun v y hy ↦ (hf_x_diff y hy v).hasFDerivAt.mul_const _)
      let ev : (EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single d (1 : ℝ))
      have hi_d : Integrable (fun v ↦
          fderiv ℝ (fun z ↦ f t z v) x (EuclideanSpace.single d 1) *
            hermitePolyMV γ uBar TBar v) := by
        simpa [ev, F', mul_comm] using ev.integrable_comp hF'x_int
      refine ⟨hi_d, ?_⟩
      have hconst_int : HasFDerivAt (fun y ↦ hermiteCoeff uBar TBar (f t y) γ)
          ((∏ k : Fin D, ((γ k)! : ℝ))⁻¹ • ∫ v, F' x v) x := by
        have hsm := hdom.const_smul (∏ k : Fin D, ((γ k)! : ℝ))⁻¹
        simpa only [hermiteCoeff_apply, Pi.smul_def, smul_eq_mul] using hsm
      rw [hconst_int.fderiv, smul_apply, smul_eq_mul]
      change (∏ k : Fin D, ((γ k)! : ℝ))⁻¹ * ev (∫ v, F' x v) = _
      rw [← ContinuousLinearMap.integral_comp_comm ev hF'x_int]
      have hpt_ev : (fun v ↦ ev (F' x v)) =
          fun v ↦ fderiv ℝ (fun z ↦ f t z v) x (EuclideanSpace.single d 1) *
            hermitePolyMV γ uBar TBar v := by
        ext v; simp [ev, F', mul_comm]
      rw [hpt_ev, hermiteCoeff_apply]
  have hmom : ∀ β : MultiIndexBound D M,
      deriv (fun s ↦ hermiteCoeff uBar TBar (f s x) β.1) t +
        ∑ d : Fin D, hermiteMomentFlux uBar TBar
          (fun γ ↦ fderiv ℝ (fun y ↦ hermiteCoeff uBar TBar (f t y) γ) x
            (EuclideanSpace.single d 1))
          d β.1 =
        ε⁻¹ * hermiteBGKCollisionCoeff (hermiteCoeff uBar TBar M_q)
          (hermiteCoeff uBar TBar (f t x)) β.1 := fun β ↦ by
    let fxDeriv : Fin D → EuclideanSpace ℝ (Fin D) → ℝ := fun d v ↦
      fderiv ℝ (fun z ↦ f t z v) x (EuclideanSpace.single d 1)
    have hpde_pt : (fun v ↦
          deriv (fun r ↦ f r x v) t + ∑ d : Fin D, v d * fxDeriv d v) =
        fun v ↦ ε⁻¹ * quantumBGKOp M_q (f t x) v := by
      ext v
      rw [← kineticTransportLHS_eq_coord_sum (hf_x_diff x hx_in v), hpde v]
    have hi_dt := (ht_deriv β).1
    have hi_dx_term : ∀ d : Fin D,
        Integrable (fun v ↦ (v d * fxDeriv d v) * hermitePolyMV β.1 uBar TBar v) := fun d ↦ by
      have hpt_vd : (fun v ↦ (v d * fxDeriv d v) * hermitePolyMV β.1 uBar TBar v) =
          fun v ↦
            Real.sqrt TBar * (fxDeriv d v * hermitePolyMV (β.1 + Pi.single d 1) uBar TBar v) +
              uBar d * (fxDeriv d v * hermitePolyMV β.1 uBar TBar v) +
              ((β.1 d : ℝ) * Real.sqrt TBar) *
                (fxDeriv d v * hermitePolyMV (β.1 - Pi.single d 1) uBar TBar v) := by
        ext v; linear_combination fxDeriv d v * coord_mul_hermitePolyMV β.1 uBar hT d v
      rw [hpt_vd]
      have h1 := (hx_fderiv (β.1 + (Pi.single d 1 : Fin D → ℕ))
        (by rw [sum_add_single_eq]; omega) d).1
      have h2 := (hx_fderiv β.1 (Nat.le_succ_of_le β.2) d).1
      have h3 := (hx_fderiv (β.1 - (Pi.single d 1 : Fin D → ℕ))
        ((sum_sub_single_le β.1 d).trans (Nat.le_succ_of_le β.2)) d).1
      exact ((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)
    have hi_sum : Integrable
        (fun v ↦ (∑ d : Fin D, v d * fxDeriv d v) * hermitePolyMV β.1 uBar TBar v) := by
      have heq : (fun v ↦ (∑ d : Fin D, v d * fxDeriv d v) * hermitePolyMV β.1 uBar TBar v) =
          fun v ↦ ∑ d : Fin D, (v d * fxDeriv d v) * hermitePolyMV β.1 uBar TBar v := by
        ext v; rw [Finset.sum_mul]
      rw [heq]; exact integrable_finsetSum Finset.univ fun d _ ↦ hi_dx_term d
    have hcoeff_eq := congrArg (fun g ↦ hermiteCoeff uBar TBar g β.1) hpde_pt
    rw [hermiteCoeff_add uBar TBar β.1 hi_dt hi_sum,
      hermiteCoeff_finset_sum uBar TBar Finset.univ (fun d v ↦ v d * fxDeriv d v) β.1
        fun d _ ↦ hi_dx_term d,
      hermiteCoeff_const_mul,
      hermiteCoeff_quantumBGKOp uBar TBar β.1 (hMq_int β) (hf_int β.1 (Nat.le_succ_of_le β.2)),
      ← (ht_deriv β).2] at hcoeff_eq
    have hflux_d : ∀ d : Fin D,
        hermiteCoeff uBar TBar (fun v ↦ v d * fxDeriv d v) β.1 =
          hermiteMomentFlux uBar TBar
            (fun γ ↦ fderiv ℝ (fun y ↦ hermiteCoeff uBar TBar (f t y) γ) x
              (EuclideanSpace.single d 1))
            d β.1 := fun d ↦ by
      have hadd := hx_fderiv (β.1 + (Pi.single d 1 : Fin D → ℕ))
        (by rw [sum_add_single_eq]; omega) d
      have hcur := hx_fderiv β.1 (Nat.le_succ_of_le β.2) d
      have hsub := hx_fderiv (β.1 - (Pi.single d 1 : Fin D → ℕ))
        ((sum_sub_single_le β.1 d).trans (Nat.le_succ_of_le β.2)) d
      rw [hermiteCoeff_coord_mul_eq_hermiteMomentFlux hT β.1 d hadd.1 hcur.1 hsub.1]
      simp only [hermiteMomentFlux_apply]; rw [← hadd.2, ← hcur.2, ← hsub.2]
    simp_rw [hflux_d] at hcoeff_eq
    exact hcoeff_eq
  refine ⟨hmom, fun hclos ↦ eq_smul_of_eq_inv_smul hε (funext fun β ↦ ?_)⟩
  have hm := hmom β
  have hmat : ∀ d : Fin D,
      (convectionMatrix D M uBar TBar d *ᵥ
        (fun α : MultiIndexBound D M ↦
          fderiv ℝ (fun y ↦ hermiteCoeff uBar TBar (f t y) α.1) x
            (EuclideanSpace.single d 1))) β =
        hermiteMomentFlux uBar TBar
          (fun γ ↦ fderiv ℝ (fun y ↦ hermiteCoeff uBar TBar (f t y) γ) x
            (EuclideanSpace.single d 1))
          d β.1 := fun d ↦
    (convectionMatrix_mulVec_eq_hermiteMomentFlux_iff uBar TBar d
      (fun γ ↦ fderiv ℝ (fun y ↦ hermiteCoeff uBar TBar (f t y) γ) x
        (EuclideanSpace.single d 1))).mpr (Or.inr (hclos d)) β
  simp_rw [← hmat] at hm
  simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hermiteBGKCollisionCoeff_apply] using hm

end KineticTransportAndMomentSystem

end Papers.arxiv_2312_16585
