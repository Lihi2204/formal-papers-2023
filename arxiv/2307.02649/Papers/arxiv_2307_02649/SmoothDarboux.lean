module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Periodic discrete Darboux transforms", arXiv:2307.02649 (arXiv:2307.02649v1),
   https://arxiv.org/abs/2307.02649v1, DOI: https://doi.org/10.1016/j.difgeo.2023.102065.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2307_02649.ConformalSpheresAndCrossRatio
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Order.Interval.Set.ProjIcc
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.Gronwall

/-!
# Smooth Darboux Transformations via Parallel Sections

Smooth polarised curves in $\mathbb{H} \cong \mathbb{R}^4$, dual curves, the smooth Riccati
equation, the flat connections $\mathcal{D}_\lambda$ and
$\mathrm{d}_\lambda = \mathcal{G} \bullet \mathcal{D}_\lambda = \mathrm{d} + \lambda \eta$,
parallel-section characterizations, conformal sphere invariance (with an errata counterexample for
`discreteDarboux.tex:488`), and the Darboux gauge map $r_\lambda$ under standard Lean axioms,
formalizing §2.1 of Cho, Leschke, and Ogata, *Periodic discrete
Darboux transforms* (`arXiv:2307.02649v1`, lines 327–536).

## Main declarations

- `IsSmoothPolarisedCurveOn`, `dualCurveDeriv`, `IsDualCurveOn`, `IsSmoothRiccatiOn`,
  `IsSmoothDarbouxPairOn`, `IsSmoothDarbouxPairOn.symm`, `smoothCalDOp`, `IsSmoothCalDParallelOn`.
- `exists_quatLinearODE_on_convex`, `isSmoothDarbouxPairOn_iff_exists_calDParallel`, `smoothEta`,
  `smoothConnOp`, `IsSmoothConnParallelOn`, `isSmoothDarbouxPairOn_iff_exists_smoothConnParallel`.
- `smooth_darboux_mem_conformalThreeSphere_iff`, `smooth_darboux_mem_conformalTwoSphere_iff`,
  `exists_counterexample_cor_2sphere_literal`, `smoothGaugeEquiv`, `smoothGaugeMap_smoothConnOp`.

## Source correspondence

Corresponds to `discreteDarboux.tex` (`arXiv:2307.02649v1`), §2.1:
`\label{rema:parameter}`, and
`\label{prop:gauge}`.

## Formalization Notes

- `\label{cor:2sphere}` (`discreteDarboux.tex:488`, `arXiv:2307.02649v1`): the compiled statement
  prints $x(t_0) \in S^2$ instead of $\hat{x}(t_0) \in S^2$ (whereas its proof on line 491 and the
  discrete counterpart `\label{cor:discs2}` on line 1104 use $\hat{x}$). Repaired to
  `affineChartPt (xHat t₀) ∈ S` in `smooth_darboux_mem_conformalTwoSphere_iff`, with compiling
  counterexample `exists_counterexample_cor_2sphere_literal`.
-/
public section
noncomputable section
namespace Papers.arxiv_2307_02649
open Filter Metric MulOpposite Set Topology
open Quaternion (quatI quatJ quatK)
open scoped LinearAlgebra.Projectivization OnePoint Quaternion RealInnerProductSpace RightActions
variable {I : Set ℝ} {m : ℝ → ℝ} {μ lam : ℝ} {x xHat xDual α β : ℝ → ℍ[ℝ]}
  {φ ξ : ℝ → (Fin 2 → ℍ[ℝ])} {t : ℝ}
/-! ### 0. Calculus helpers on $\mathbb{H}$ and $\mathbb{H}^2$ -/
private lemma hasDerivWithinAt_re {f : ℝ → ℍ[ℝ]} {f' : ℍ[ℝ]}
    (hf : HasDerivWithinAt f f' I t) : HasDerivWithinAt (fun s ↦ (f s).re) f'.re I t := by
  have heq : (fun s ↦ (f s).re) = fun s ↦ ⟪f s, (1 : ℍ[ℝ])⟫ :=
    funext fun s ↦ by simp [inner_eq_re_mul_star]
  rw [heq]; convert hf.inner ℝ (hasDerivWithinAt_const t I (1 : ℍ[ℝ])) using 1
  simp [inner_eq_re_mul_star]
private lemma hasDerivWithinAt_quat_star {f : ℝ → ℍ[ℝ]} {f' : ℍ[ℝ]}
    (hf : HasDerivWithinAt f f' I t) : HasDerivWithinAt (fun s ↦ star (f s)) (star f') I t := by
  have hst (q : ℍ[ℝ]) : star q = (2 * q.re) • (1 : ℍ[ℝ]) - q :=
    eq_sub_of_add_eq' ((add_star_self_eq_two_re q).trans
      (by rw [← Quaternion.coe_mul_eq_smul, mul_one]))
  exact ((((hasDerivWithinAt_re hf).const_mul 2).smul_const (1 : ℍ[ℝ])).sub hf).congr
    (fun s _ ↦ hst (f s)) (hst (f t)) |>.congr_deriv (hst f').symm
/-- Derivative of multiplicative inversion $(\beta^{-1})' = -\beta^{-1} \beta' \beta^{-1}$. -/
theorem hasDerivWithinAt_quat_inv {β' : ℍ[ℝ]} (hβ : HasDerivWithinAt β β' I t) (h0 : β t ≠ 0) :
    HasDerivWithinAt (fun s ↦ (β s)⁻¹) (-(β t)⁻¹ * β' * (β t)⁻¹) I t := by
  set q : ℍ[ℝ] := β t
  have hN : ⟪q, q⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  have h_in : HasDerivWithinAt (fun s ↦ ⟪β s, β s⟫) (2 * ⟪q, β'⟫) I t := by
    convert hβ.inner ℝ hβ using 1; rw [real_inner_comm β' q, two_mul]
  have h_eq (s : ℝ) : (β s)⁻¹ = (⟪β s, β s⟫)⁻¹ • star (β s) := by
    rw [real_inner_self_eq_norm_sq, inv_eq_norm_sq_inv_smul_star]
  refine (((h_in.inv hN).smul (hasDerivWithinAt_quat_star hβ)).congr (fun s _ ↦ h_eq s)
    (h_eq t)).congr_deriv ?_
  rw [Quaternion.inner_self, Quaternion.normSq_def'] at hN; dsimp only [Pi.inv_apply]
  change (⟪q, q⟫)⁻¹ • star β' + (-(2 * ⟪q, β'⟫) / ⟪q, q⟫ ^ 2) • star q = -q⁻¹ * β' * q⁻¹
  rw [h_eq t, inner_eq_re_mul_star q β', Quaternion.inner_self, Quaternion.normSq_def']
  ext <;> simp <;> field_simp [hN] <;> ring
private lemma continuousOn_quat_inv {f : ℝ → ℍ[ℝ]} (hf : ContinuousOn f I)
    (hne : ∀ t ∈ I, f t ≠ 0) : ContinuousOn (fun t ↦ (f t)⁻¹) I :=
  (((hf.norm.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hne t ht))).smul
    hf.star).congr fun _ _ ↦ inv_eq_norm_sq_inv_smul_star
private lemma hasDerivWithinAt_fin2_iff {φ' : Fin 2 → ℍ[ℝ]} : HasDerivWithinAt φ φ' I t ↔
    HasDerivWithinAt (fun s ↦ φ s 0) (φ' 0) I t ∧
      HasDerivWithinAt (fun s ↦ φ s 1) (φ' 1) I t := by
  rw [hasDerivWithinAt_pi, Fin.forall_fin_two]
private lemma differentiableOn_fin2_iff : DifferentiableOn ℝ φ I ↔
    DifferentiableOn ℝ (fun s ↦ φ s 0) I ∧ DifferentiableOn ℝ (fun s ↦ φ s 1) I := by
  rw [differentiableOn_pi, Fin.forall_fin_two]
private lemma derivWithin_fin2_apply (hu : UniqueDiffWithinAt ℝ I t)
    (hφ : DifferentiableWithinAt ℝ φ I t) (i : Fin 2) :
    derivWithin φ I t i = derivWithin (fun s ↦ φ s i) I t :=
  ((hasDerivWithinAt_pi.1 hφ.hasDerivWithinAt i).derivWithin hu).symm
/-! ### 1. Polarised curves, dual curves, Riccati equation, and Darboux pairs -/
section PolarisedDefs
variable (I : Set ℝ) (m : ℝ → ℝ) (x : ℝ → ℍ[ℝ])
/-- Smooth polarised curve $x : (I, m^{-1}\,\mathrm{d}t^2) \to \mathbb{H}$ ($m, x' \neq 0$). -/
def IsSmoothPolarisedCurveOn : Prop :=
  DifferentiableOn ℝ x I ∧ (∀ t ∈ I, m t ≠ 0) ∧ ∀ t ∈ I, derivWithin x I t ≠ 0
theorem isSmoothPolarisedCurveOn_def : IsSmoothPolarisedCurveOn I m x ↔
    DifferentiableOn ℝ x I ∧ (∀ t ∈ I, m t ≠ 0) ∧ ∀ t ∈ I, derivWithin x I t ≠ 0 := by rfl
@[simp, grind =] theorem isSmoothPolarisedCurveOn_iff : IsSmoothPolarisedCurveOn I m x ↔
    DifferentiableOn ℝ x I ∧ (∀ t ∈ I, m t ≠ 0) ∧ ∀ t ∈ I, derivWithin x I t ≠ 0 := by rfl
/-- Dual-curve derivative $(x^d)'(t) = m(t)^{-1} (x'(t))^{-1}$. -/
def dualCurveDeriv (t : ℝ) : ℍ[ℝ] := (m t)⁻¹ • (derivWithin x I t)⁻¹
theorem dualCurveDeriv_def (t : ℝ) :
    dualCurveDeriv I m x t = (m t)⁻¹ • (derivWithin x I t)⁻¹ := by rfl
/-- Dual curve predicate $x'(t)\,(x^d)'(t) = m(t)^{-1}$ on $I$. -/
def IsDualCurveOn (xDual : ℝ → ℍ[ℝ]) : Prop := DifferentiableOn ℝ xDual I ∧
    ∀ t ∈ I, derivWithin x I t * derivWithin xDual I t = (((m t)⁻¹ : ℝ) : ℍ[ℝ])
theorem isDualCurveOn_def (xDual : ℝ → ℍ[ℝ]) : IsDualCurveOn I m x xDual ↔
    DifferentiableOn ℝ xDual I ∧
      ∀ t ∈ I, derivWithin x I t * derivWithin xDual I t = (((m t)⁻¹ : ℝ) : ℍ[ℝ]) := by rfl
@[simp, grind =] theorem isDualCurveOn_iff (xDual : ℝ → ℍ[ℝ]) : IsDualCurveOn I m x xDual ↔
    DifferentiableOn ℝ xDual I ∧
      ∀ t ∈ I, derivWithin x I t * derivWithin xDual I t = (((m t)⁻¹ : ℝ) : ℍ[ℝ]) := by rfl
end PolarisedDefs
/-- Right duality identity $x'(t)\,(x^d)'(t) = m(t)^{-1}$ when $x'(t) \neq 0$. -/
theorem mul_dualCurveDeriv (hx : derivWithin x I t ≠ 0) :
    derivWithin x I t * dualCurveDeriv I m x t = (((m t)⁻¹ : ℝ) : ℍ[ℝ]) := by
  rw [dualCurveDeriv_def, Algebra.mul_smul_comm, mul_inv_cancel₀ hx, Algebra.smul_def, mul_one]
  rfl
/-- Left duality identity $(x^d)'(t)\,x'(t) = m(t)^{-1}$ when $x'(t) \neq 0$. -/
theorem dualCurveDeriv_mul (hx : derivWithin x I t ≠ 0) :
    dualCurveDeriv I m x t * derivWithin x I t = (((m t)⁻¹ : ℝ) : ℍ[ℝ]) := by
  rw [dualCurveDeriv_def, Algebra.smul_mul_assoc, inv_mul_cancel₀ hx, Algebra.smul_def, mul_one]
  rfl
/-- `dualCurveDeriv I m x t` is nonzero whenever $m(t) \neq 0$ and $x'(t) \neq 0$. -/
theorem dualCurveDeriv_ne_zero (hm : m t ≠ 0) (hx : derivWithin x I t ≠ 0) :
    dualCurveDeriv I m x t ≠ 0 := by
  rw [dualCurveDeriv_def]; exact smul_ne_zero (inv_ne_zero hm) (inv_ne_zero hx)
/-- Any dual curve $x^d$ of $x$ has derivative `dualCurveDeriv I m x t` when $x'(t) \neq 0$. -/
theorem derivWithin_eq_dualCurveDeriv_of_isDualCurveOn (hd : IsDualCurveOn I m x xDual)
    (ht : t ∈ I) (hx : derivWithin x I t ≠ 0) :
    derivWithin xDual I t = dualCurveDeriv I m x t := by
  rw [← one_mul (derivWithin xDual I t), ← inv_mul_cancel₀ hx, mul_assoc, hd.2 t ht,
    Quaternion.mul_coe_eq_smul, dualCurveDeriv_def]
section RiccatiDefs
variable (I : Set ℝ) (m : ℝ → ℝ) (μ : ℝ) (x xHat : ℝ → ℍ[ℝ])
/-- Smooth Riccati equation $\hat{x}' = \mu (\hat{x} - x) (x^d)' (\hat{x} - x)$ on $I$. -/
def IsSmoothRiccatiOn : Prop := DifferentiableOn ℝ xHat I ∧
    ∀ t ∈ I, derivWithin xHat I t = μ • ((xHat t - x t) * dualCurveDeriv I m x t * (xHat t - x t))
theorem isSmoothRiccatiOn_def : IsSmoothRiccatiOn I m μ x xHat ↔ DifferentiableOn ℝ xHat I ∧
    ∀ t ∈ I, derivWithin xHat I t =
      μ • ((xHat t - x t) * dualCurveDeriv I m x t * (xHat t - x t)) := by rfl
@[simp, grind =] theorem isSmoothRiccatiOn_iff : IsSmoothRiccatiOn I m μ x xHat ↔
    DifferentiableOn ℝ xHat I ∧ ∀ t ∈ I, derivWithin xHat I t =
      μ • ((xHat t - x t) * dualCurveDeriv I m x t * (xHat t - x t)) := by rfl
/-- Smooth Darboux pair $(x, \hat{x})$ on $I$ with polarisation $m$ and parameter $\mu$. -/
def IsSmoothDarbouxPairOn : Prop :=
  IsSmoothPolarisedCurveOn I m x ∧ IsSmoothRiccatiOn I m μ x xHat ∧ ∀ t ∈ I, xHat t ≠ x t
theorem isSmoothDarbouxPairOn_def : IsSmoothDarbouxPairOn I m μ x xHat ↔
    IsSmoothPolarisedCurveOn I m x ∧ IsSmoothRiccatiOn I m μ x xHat ∧
      ∀ t ∈ I, xHat t ≠ x t := by rfl
@[simp, grind =] theorem isSmoothDarbouxPairOn_iff : IsSmoothDarbouxPairOn I m μ x xHat ↔
    IsSmoothPolarisedCurveOn I m x ∧ IsSmoothRiccatiOn I m μ x xHat ∧
      ∀ t ∈ I, xHat t ≠ x t := by rfl
end RiccatiDefs
/-- Pointwise distinctness $\hat{x}(t) \neq x(t)$ for a smooth Darboux pair on $I$. -/
theorem IsSmoothDarbouxPairOn.ne (h : IsSmoothDarbouxPairOn I m μ x xHat) (ht : t ∈ I) :
    xHat t ≠ x t := h.2.2 t ht
/-- Dual-curve derivative $(\hat{x}^d)' = \mu^{-1} (\hat{x} - x)^{-1} x' (\hat{x} - x)^{-1}$. -/
theorem dualCurveDeriv_of_isSmoothDarbouxPairOn (hpair : IsSmoothDarbouxPairOn I m μ x xHat)
    (hμ : μ ≠ 0) (ht : t ∈ I) : dualCurveDeriv I m xHat t =
      μ⁻¹ • ((xHat t - x t)⁻¹ * derivWithin x I t * (xHat t - x t)⁻¹) := by
  have hprod_inv (T v : ℍ[ℝ]) : (T * v⁻¹ * T)⁻¹ = T⁻¹ * v * T⁻¹ := by simp [mul_assoc]
  have hsmul_inv (r : ℝ) (q : ℍ[ℝ]) : (r • q)⁻¹ = r⁻¹ • q⁻¹ := by
    rw [← Quaternion.coe_mul_eq_smul, mul_inv_rev, ← Quaternion.coe_inv,
      Quaternion.mul_coe_eq_smul]
  rw [dualCurveDeriv_def, hpair.2.1.2 t ht, dualCurveDeriv_def, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, smul_smul, hsmul_inv, hprod_inv, smul_smul]
  congr 1; field_simp [hpair.1.2.1 t ht, hμ]
/-- Symmetry of smooth Darboux pairs $(x, \hat{x}) \mapsto (\hat{x}, x)$ for $\mu \neq 0$. -/
theorem IsSmoothDarbouxPairOn.symm (hpair : IsSmoothDarbouxPairOn I m μ x xHat) (hμ : μ ≠ 0) :
    IsSmoothDarbouxPairOn I m μ xHat x := by
  refine ⟨⟨hpair.2.1.1, hpair.1.2.1, fun t ht ↦ ?_⟩, ⟨hpair.1.1, fun t ht ↦ ?_⟩,
    fun t ht ↦ (hpair.2.2 t ht).symm⟩
  · rw [hpair.2.1.2 t ht]
    exact smul_ne_zero hμ (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hpair.2.2 t ht))
      (dualCurveDeriv_ne_zero (hpair.1.2.1 t ht) (hpair.1.2.2 t ht)))
      (sub_ne_zero.2 (hpair.2.2 t ht)))
  · have hT : xHat t - x t ≠ 0 := sub_ne_zero.2 (hpair.2.2 t ht)
    rw [dualCurveDeriv_of_isSmoothDarbouxPairOn hpair hμ ht,
      show x t - xHat t = -(xHat t - x t) from (neg_sub _ _).symm]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, neg_mul, mul_neg, smul_neg, neg_neg,
      smul_smul, mul_assoc, mul_inv_cancel_left₀ hT, inv_mul_cancel₀ hT, mul_one,
      mul_inv_cancel₀ hμ, one_smul]
/-! ### 2. Flat connection $\mathcal{D}_\lambda$ and parallel sections -/
section CalDDefs
variable (I : Set ℝ) (m : ℝ → ℝ)
/-- Connection operator $\mathcal{D}_\lambda \phi = \phi' + \begin{psmallmatrix} 0 & x' \\
\lambda (x^d)' & 0 \end{psmallmatrix} \phi$ on sections $\phi : \mathbb{R} \to \mathbb{H}^2$. -/
def smoothCalDOp (lam : ℝ) (x : ℝ → ℍ[ℝ]) (φ : ℝ → (Fin 2 → ℍ[ℝ])) (t : ℝ) : Fin 2 → ℍ[ℝ] :=
  derivWithin φ I t + quatMatMap 0 (derivWithin x I t) (lam • dualCurveDeriv I m x t) 0 (φ t)
theorem smoothCalDOp_def (lam : ℝ) (x : ℝ → ℍ[ℝ]) (φ : ℝ → (Fin 2 → ℍ[ℝ])) (t : ℝ) :
    smoothCalDOp I m lam x φ t = derivWithin φ I t +
      quatMatMap 0 (derivWithin x I t) (lam • dualCurveDeriv I m x t) 0 (φ t) := by rfl
/-- System $\alpha' = -x' \beta$, $\beta' = -\mu (x^d)' \alpha$ for $\mathcal{D}_\mu \phi = 0$. -/
def IsSmoothCalDParallelOn (μ : ℝ) (x α β : ℝ → ℍ[ℝ]) : Prop :=
  DifferentiableOn ℝ α I ∧ DifferentiableOn ℝ β I ∧
    (∀ t ∈ I, derivWithin α I t = -(derivWithin x I t * β t)) ∧
    ∀ t ∈ I, derivWithin β I t = -(μ • (dualCurveDeriv I m x t * α t))
theorem isSmoothCalDParallelOn_def (μ : ℝ) (x α β : ℝ → ℍ[ℝ]) :
    IsSmoothCalDParallelOn I m μ x α β ↔ DifferentiableOn ℝ α I ∧ DifferentiableOn ℝ β I ∧
      (∀ t ∈ I, derivWithin α I t = -(derivWithin x I t * β t)) ∧
      ∀ t ∈ I, derivWithin β I t = -(μ • (dualCurveDeriv I m x t * α t)) := by rfl
@[simp, grind =] theorem isSmoothCalDParallelOn_iff (μ : ℝ) (x α β : ℝ → ℍ[ℝ]) :
    IsSmoothCalDParallelOn I m μ x α β ↔ DifferentiableOn ℝ α I ∧ DifferentiableOn ℝ β I ∧
      (∀ t ∈ I, derivWithin α I t = -(derivWithin x I t * β t)) ∧
      ∀ t ∈ I, derivWithin β I t = -(μ • (dualCurveDeriv I m x t * α t)) := by rfl
end CalDDefs
/-- Equivalence between $\mathcal{D}_\mu \phi = 0$ and `IsSmoothCalDParallelOn` on $I$. -/
theorem smoothCalDOp_eq_zero_iff_isSmoothCalDParallelOn (hu : UniqueDiffOn ℝ I)
    (m : ℝ → ℝ) (μ : ℝ) (x : ℝ → ℍ[ℝ]) (φ : ℝ → (Fin 2 → ℍ[ℝ])) :
    (DifferentiableOn ℝ φ I ∧ ∀ t ∈ I, smoothCalDOp I m μ x φ t = 0) ↔
      IsSmoothCalDParallelOn I m μ x (fun t ↦ φ t 0) (fun t ↦ φ t 1) := by
  rw [isSmoothCalDParallelOn_iff, differentiableOn_fin2_iff, and_assoc]
  refine and_congr_right fun h0 ↦ and_congr_right fun h1 ↦ ?_
  rw [← forall_and]; refine forall_congr' fun t ↦ ?_
  rw [← imp_and]; refine imp_congr_right fun ht ↦ ?_
  have hφ := (differentiableOn_fin2_iff.2 ⟨h0, h1⟩) t ht
  rw [funext_iff, Fin.forall_fin_two]
  simp [smoothCalDOp_def, derivWithin_fin2_apply (hu t ht) hφ, Algebra.smul_mul_assoc,
    add_eq_zero_iff_eq_neg]
/-! ### 3. Linear quaternion ODE existence on convex intervals and Riccati characterization -/
private def quatSolIcc (p : ℝ → ℍ[ℝ]) (t₀ : ℝ) (b₀ : ℍ[ℝ]) (a b : ℝ) (hab : a ≤ b) : ℝ → ℍ[ℝ] :=
  fun t ↦ TauCeti.dysonSeriesLeft (fun τ ↦ p (Set.projIcc a b hab (τ + t₀))) (t - t₀) * b₀
private lemma quatSolIcc_props {p : ℝ → ℍ[ℝ]} (hp : ContinuousOn p I) {t₀ : ℝ} {b₀ : ℍ[ℝ]}
    (hb₀ : b₀ ≠ 0) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I) :
    quatSolIcc p t₀ b₀ a b hab t₀ = b₀ ∧ (∀ t : ℝ, quatSolIcc p t₀ b₀ a b hab t ≠ 0) ∧
      ∀ t ∈ Icc a b,
        HasDerivAt (quatSolIcc p t₀ b₀ a b hab) (p t * quatSolIcc p t₀ b₀ a b hab t) t := by
  have hpExt : Continuous fun τ ↦ p (Set.projIcc a b hab (τ + t₀)) :=
    hp.comp_continuous (continuous_subtype_val.comp ((LipschitzWith.projIcc hab).continuous.comp
      (continuous_id.add (continuous_const (y := t₀)))))
      fun τ ↦ hsub (Set.projIcc a b hab (τ + t₀)).2
  refine ⟨by simp [quatSolIcc, TauCeti.dysonSeriesLeft_zero],
    fun t ↦ mul_ne_zero (TauCeti.isUnit_dysonSeriesLeft hpExt (t - t₀)).ne_zero hb₀,
    fun t ht ↦ ?_⟩
  have hproj : (Set.projIcc a b hab t : ℝ) = t := congrArg Subtype.val (Set.projIcc_of_mem hab ht)
  exact (((TauCeti.hasDerivAt_dysonSeriesLeft hpExt (t - t₀)).scomp t
    ((hasDerivAt_id' t).sub_const t₀)).mul_const b₀).congr_deriv
    (by simp [quatSolIcc, hproj, mul_assoc])
/-- Existence of a nowhere-zero solution $\beta$ to $\beta' = p \beta$ on convex $I$ with
$\beta(t_0) = b_0 \neq 0$. -/
theorem exists_quatLinearODE_on_convex (hs : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {p : ℝ → ℍ[ℝ]} (hp : ContinuousOn p I) {b₀ : ℍ[ℝ]} (hb₀ : b₀ ≠ 0) :
    ∃ β : ℝ → ℍ[ℝ], β t₀ = b₀ ∧ (∀ t ∈ I, β t ≠ 0) ∧
      ∀ t ∈ I, HasDerivWithinAt β (p t * β t) I t := by
  classical
  let β : ℝ → ℍ[ℝ] := fun s ↦
    if s ∈ I then quatSolIcc p t₀ b₀ (min t₀ s) (max t₀ s) min_le_max s else b₀
  have hIcc {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) : Icc (min u v) (max u v) ⊆ I :=
    hs.ordConnected.out (min_rec' (· ∈ I) hu hv) (max_rec' (· ∈ I) hu hv)
  refine ⟨β, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [β, ht₀, ↓reduceIte]; exact (quatSolIcc_props hp hb₀ min_le_max (hIcc ht₀ ht₀)).1
  · simp only [β, ht, ↓reduceIte]; exact (quatSolIcc_props hp hb₀ min_le_max (hIcc ht₀ ht)).2.1 t
  · obtain ⟨a, haI, hat, hU₁⟩ : ∃ a ∈ I, a ≤ t ∧ ∀ᶠ s in 𝓝[I] t, a ≤ s :=
      if h : ∃ s₁ ∈ I, s₁ < t then ⟨h.choose, h.choose_spec.1, h.choose_spec.2.le,
        nhdsWithin_le_nhds (Ici_mem_nhds h.choose_spec.2)⟩
      else ⟨t, ht, le_rfl, eventually_nhdsWithin_of_forall fun s hsI ↦
        not_lt.1 fun hlt ↦ h ⟨s, hsI, hlt⟩⟩
    obtain ⟨b, hbI, htb, hU₂⟩ : ∃ b ∈ I, t ≤ b ∧ ∀ᶠ s in 𝓝[I] t, s ≤ b :=
      if h : ∃ s₂ ∈ I, t < s₂ then ⟨h.choose, h.choose_spec.1, h.choose_spec.2.le,
        nhdsWithin_le_nhds (Iic_mem_nhds h.choose_spec.2)⟩
      else ⟨t, ht, le_rfl, eventually_nhdsWithin_of_forall fun s hsI ↦
        not_lt.1 fun hlt ↦ h ⟨s, hsI, hlt⟩⟩
    set A : ℝ := min t₀ a; set B : ℝ := max t₀ b
    have hAB : A ≤ B := (min_le_left t₀ a).trans (le_max_left t₀ b)
    have hsubAB : Icc A B ⊆ I :=
      hs.ordConnected.out (min_rec' (· ∈ I) ht₀ haI) (max_rec' (· ∈ I) ht₀ hbI)
    have htAB : t ∈ Icc A B := ⟨(min_le_right t₀ a).trans hat, htb.trans (le_max_right t₀ b)⟩
    obtain ⟨h0₂, -, hd₂⟩ := quatSolIcc_props hp hb₀ hAB hsubAB
    have hagree (s : ℝ) (hsAB : s ∈ Icc A B) : β s = quatSolIcc p t₀ b₀ A B hAB s := by
      simp only [β, hsubAB hsAB, ↓reduceIte]
      have hsub₁₂ : Icc (min t₀ s) (max t₀ s) ⊆ Icc A B := fun u hu ↦
        ⟨(le_min (min_le_left t₀ a) hsAB.1).trans hu.1,
          hu.2.trans (max_le (le_max_left t₀ b) hsAB.2)⟩
      obtain ⟨h0₁, -, hd₁⟩ := quatSolIcc_props hp hb₀ min_le_max (hsub₁₂.trans hsubAB)
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hp.mono (hsub₁₂.trans hsubAB))
      set f := fun u ↦ quatSolIcc p t₀ b₀ (min t₀ s) (max t₀ s) min_le_max u -
        quatSolIcc p t₀ b₀ A B hAB u
      exact sub_eq_zero.1 (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
        (fun u hu ↦ (((hd₁ u hu).sub (hd₂ u (hsub₁₂ hu))).hasDerivWithinAt.congr
          (fun _ _ ↦ rfl) rfl).congr_deriv (mul_sub (p u) _ _).symm)
        (fun u hu ↦ (norm_mul (p u) (f u)).le.trans (mul_le_mul_of_nonneg_right (hK u hu)
          (norm_nonneg _))) ⟨min_le_left t₀ s, le_max_left t₀ s⟩ (by simp [h0₁, h0₂])
        s ⟨min_le_right t₀ s, le_max_right t₀ s⟩)
    have hdAB := (hd₂ t htAB).hasDerivWithinAt (s := I)
    rw [← hagree t htAB] at hdAB
    exact hdAB.congr_of_eventuallyEq ((hU₁.and hU₂).mono fun s ⟨hs₁, hs₂⟩ ↦
      hagree s ⟨(min_le_right t₀ a).trans hs₁, hs₂.trans (le_max_right t₀ b)⟩) (hagree t htAB)
/-- Any $\hat{x} = x + \alpha \beta^{-1}$ from $\mathcal{D}_\mu$-parallel $(\alpha, \beta)$ with
$\beta \neq 0$ solves the smooth Riccati equation on $I$. -/
theorem isSmoothRiccatiOn_of_isSmoothCalDParallelOn (hu : UniqueDiffOn ℝ I)
    (hx : DifferentiableOn ℝ x I) (hpar : IsSmoothCalDParallelOn I m μ x α β)
    (hβ : ∀ t ∈ I, β t ≠ 0) (hxHat : ∀ t ∈ I, xHat t = x t + α t * (β t)⁻¹) :
    IsSmoothRiccatiOn I m μ x xHat := by
  have hderiv (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt xHat
      (μ • ((xHat t - x t) * dualCurveDeriv I m x t * (xHat t - x t))) I t := by
    have hsum := (hx t ht).hasDerivWithinAt.add ((hpar.1 t ht).hasDerivWithinAt.mul
      (hasDerivWithinAt_quat_inv (hpar.2.1 t ht).hasDerivWithinAt (hβ t ht)))
    refine (hsum.congr_deriv ?_).congr hxHat (hxHat t ht)
    rw [hpar.2.2.1 t ht, hpar.2.2.2 t ht, show xHat t - x t = α t * (β t)⁻¹ by
      rw [hxHat t ht, add_sub_cancel_left]]
    simp only [neg_mul, mul_neg, smul_neg, neg_neg, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      mul_assoc, mul_inv_cancel₀ (hβ t ht), mul_one, add_neg_cancel_left]
  exact ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt,
    fun t ht ↦ (hderiv t ht).derivWithin (hu t ht)⟩
/-- Converse algebraic reduction: if $\hat{x}$ solves Riccati with $\hat{x} \neq x$ and
$\beta' = -(\hat{x} - x)^{-1} \hat{x}' \beta$, then $((\hat{x} - x)\beta, \beta)$ is parallel. -/
theorem isSmoothCalDParallelOn_of_riccati_and_beta (hu : UniqueDiffOn ℝ I)
    (hx : DifferentiableOn ℝ x I) (hric : IsSmoothRiccatiOn I m μ x xHat)
    (hne : ∀ t ∈ I, xHat t ≠ x t) (hβ_diff : DifferentiableOn ℝ β I)
    (hβ_eq : ∀ t ∈ I, derivWithin β I t = -((xHat t - x t)⁻¹ * derivWithin xHat I t * β t)) :
    IsSmoothCalDParallelOn I m μ x (fun t ↦ (xHat t - x t) * β t) β := by
  have hα_deriv (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt (fun s ↦ (xHat s - x s) * β s)
      (-(derivWithin x I t * β t)) I t := by
    refine ((((hric.1 t ht).hasDerivWithinAt.sub (hx t ht).hasDerivWithinAt).mul
      (hβ_diff t ht).hasDerivWithinAt).congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
    change (derivWithin xHat I t - derivWithin x I t) * β t +
      (xHat t - x t) * derivWithin β I t = -(derivWithin x I t * β t)
    rw [hβ_eq t ht, sub_mul, mul_neg, mul_assoc (xHat t - x t)⁻¹,
      mul_inv_cancel_left₀ (sub_ne_zero.2 (hne t ht))]; abel
  refine ⟨fun t ht ↦ (hα_deriv t ht).differentiableWithinAt, hβ_diff,
    fun t ht ↦ (hα_deriv t ht).derivWithin (hu t ht), fun t ht ↦ ?_⟩
  rw [hβ_eq t ht, hric.2 t ht, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    mul_assoc (xHat t - x t), inv_mul_cancel_left₀ (sub_ne_zero.2 (hne t ht)), mul_assoc]
/-- Smooth Darboux pairs $(x, \hat{x})$ on a nonempty convex $I$ correspond to nowhere-zero
$\mathcal{D}_\mu$-parallel pairs $(\alpha, \beta)$ via $\hat{x} = x + \alpha \beta^{-1}$. -/
theorem isSmoothDarbouxPairOn_iff_exists_calDParallel (hs : Convex ℝ I) (hu : UniqueDiffOn ℝ I)
    (hne : I.Nonempty) (hx_pol : IsSmoothPolarisedCurveOn I m x) (hm_cont : ContinuousOn m I)
    (hx'_cont : ContinuousOn (derivWithin x I) I) :
    IsSmoothDarbouxPairOn I m μ x xHat ↔
      ∃ α β : ℝ → ℍ[ℝ], (∀ t ∈ I, α t ≠ 0) ∧ (∀ t ∈ I, β t ≠ 0) ∧
        IsSmoothCalDParallelOn I m μ x α β ∧ ∀ t ∈ I, xHat t = x t + α t * (β t)⁻¹ := by
  refine ⟨fun hpair ↦ ?_, fun ⟨α, β, hα, hβ, hpar, hxHat⟩ ↦ ⟨hx_pol,
    isSmoothRiccatiOn_of_isSmoothCalDParallelOn hu hx_pol.1 hpar hβ hxHat, fun t ht ↦ by
      rw [hxHat t ht, ne_eq, add_eq_left]; exact mul_ne_zero (hα t ht) (inv_ne_zero (hβ t ht))⟩⟩
  have hp_cont : ContinuousOn (fun t ↦ -(μ • (dualCurveDeriv I m x t * (xHat t - x t)))) I :=
    ((continuousOn_const (c := μ)).smul (((hm_cont.inv₀ hx_pol.2.1).smul
      (continuousOn_quat_inv hx'_cont hx_pol.2.2)).mul
      (hpair.2.1.1.continuousOn.sub hx_pol.1.continuousOn))).neg.congr fun _ _ ↦ rfl
  obtain ⟨β, -, hβ_ne, hβ_ode⟩ :=
    exists_quatLinearODE_on_convex hs hne.some_mem hp_cont one_ne_zero
  refine ⟨fun t ↦ (xHat t - x t) * β t, β,
    fun t ht ↦ mul_ne_zero (sub_ne_zero.2 (hpair.2.2 t ht)) (hβ_ne t ht), hβ_ne,
    isSmoothCalDParallelOn_of_riccati_and_beta hu hx_pol.1 hpair.2.1 hpair.2.2
      (fun t ht ↦ (hβ_ode t ht).differentiableWithinAt) fun t ht ↦ ?_,
    fun t ht ↦ by rw [mul_assoc, mul_inv_cancel₀ (hβ_ne t ht), mul_one, add_sub_cancel]⟩
  rw [(hβ_ode t ht).derivWithin (hu t ht), hpair.2.1.2 t ht]
  simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc,
    inv_mul_cancel_left₀ (sub_ne_zero.2 (hpair.2.2 t ht))]
/-! ### 4. Gauge connection $\mathrm{d}_\lambda = \mathcal{G} \bullet \mathcal{D}_\lambda$ -/
section SmoothEtaDefs
variable (I : Set ℝ) (m : ℝ → ℝ) (x : ℝ → ℍ[ℝ]) (t : ℝ)
/-- Nilpotent endomorphism $\eta(t) = \begin{psmallmatrix} x (x^d)' & -x (x^d)' x \\
(x^d)' & -(x^d)' x \end{psmallmatrix}$ in $\mathrm{d}_\lambda = \mathrm{d} + \lambda \eta$. -/
def smoothEta : (Fin 2 → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) :=
  quatMatMap (x t * dualCurveDeriv I m x t) (-(x t * dualCurveDeriv I m x t * x t))
    (dualCurveDeriv I m x t) (-(dualCurveDeriv I m x t * x t))
theorem smoothEta_def : smoothEta I m x t = quatMatMap (x t * dualCurveDeriv I m x t)
    (-(x t * dualCurveDeriv I m x t * x t)) (dualCurveDeriv I m x t)
    (-(dualCurveDeriv I m x t * x t)) := by rfl
/-- Rank-one factorization $\eta(t) v = \psi(x(t)) \, (x^d)'(t) (v_0 - x(t) v_1)$. -/
theorem smoothEta_apply (v : Fin 2 → ℍ[ℝ]) :
    smoothEta I m x t v = affineLift (x t) <• (dualCurveDeriv I m x t * (v 0 - x t * v 1)) :=
  funext <| Fin.forall_fin_two.2
    ⟨by simp only [smoothEta_def, quatMatMap_apply_zero, affineLift_op_smul, Matrix.cons_val_zero,
          mul_sub, mul_assoc, neg_mul]; abel,
     by simp only [smoothEta_def, quatMatMap_apply_one, affineLift_op_smul, Matrix.cons_val_one,
          Matrix.cons_val_zero, mul_sub, mul_assoc, neg_mul]; abel⟩
@[simp, grind =] theorem smoothEta_affineLift : smoothEta I m x t (affineLift (x t)) = 0 := by
  simp [smoothEta_apply]
@[simp, grind =] theorem smoothEta_eVec :
    smoothEta I m x t eVec = affineLift (x t) <• dualCurveDeriv I m x t := by
  simp [smoothEta_apply]
/-- Action $\eta(t)(e \alpha + \psi(x(t))\beta) = \psi(x(t))\,(x^d)'(t)\,\alpha$. -/
theorem smoothEta_curveGauge_pair (p q : ℍ[ℝ]) :
    smoothEta I m x t (curveGauge (x t) ![p, q]) =
      affineLift (x t) <• (dualCurveDeriv I m x t * p) := by simp [smoothEta_apply]
end SmoothEtaDefs
/-- For $m(t) \neq 0$ and $x'(t) \neq 0$, $\ker \eta(t) = \psi(x(t))\mathbb{H}$. -/
theorem ker_smoothEta (hm : m t ≠ 0) (hx : derivWithin x I t ≠ 0) :
    LinearMap.ker (smoothEta I m x t) = (affineChartPt (x t)).submodule := by
  rw [submodule_affineChartPt]; refine le_antisymm (fun v hv ↦ ?_) ?_
  · rw [LinearMap.mem_ker, smoothEta_apply] at hv
    have hsub : v 0 = x t * v 1 := sub_eq_zero.1 ((mul_eq_zero.1
      (by simpa [affineLift_op_smul] using congrFun hv 1)).resolve_left
      (dualCurveDeriv_ne_zero hm hx))
    have hv_eq : v = affineLift (x t) <• v 1 :=
      funext <| Fin.forall_fin_two.2 ⟨by simp [hsub], by simp⟩
    rw [hv_eq]; exact Submodule.smul_mem _ (op (v 1)) (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact smoothEta_affineLift I m x t
/-- For $m(t) \neq 0$ and $x'(t) \neq 0$, $\mathrm{im}\,\eta(t) = \psi(x(t))\mathbb{H}$. -/
theorem range_smoothEta (hm : m t ≠ 0) (hx : derivWithin x I t ≠ 0) :
    LinearMap.range (smoothEta I m x t) = (affineChartPt (x t)).submodule := by
  have hd : dualCurveDeriv I m x t ≠ 0 := dualCurveDeriv_ne_zero hm hx
  rw [submodule_affineChartPt]; refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact smoothEta_apply I m x t v ▸ Submodule.smul_mem _ (op _) (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]; refine ⟨eVec <• (dualCurveDeriv I m x t)⁻¹, ?_⟩
    rw [(smoothEta I m x t).map_smul (op (dualCurveDeriv I m x t)⁻¹) eVec, smoothEta_eVec]
    exact funext <| Fin.forall_fin_two.2
      ⟨by simp [mul_assoc, mul_inv_cancel₀ hd], by simp [mul_inv_cancel₀ hd]⟩
section SmoothConnDefs
variable (I : Set ℝ) (m : ℝ → ℝ)
/-- Gauged connection operator $\mathrm{d}_\lambda \varphi = \varphi' + \lambda \eta \varphi$. -/
def smoothConnOp (lam : ℝ) (x : ℝ → ℍ[ℝ]) (φ : ℝ → (Fin 2 → ℍ[ℝ])) (t : ℝ) : Fin 2 → ℍ[ℝ] :=
  derivWithin φ I t + lam • smoothEta I m x t (φ t)
theorem smoothConnOp_def (lam : ℝ) (x : ℝ → ℍ[ℝ]) (φ : ℝ → (Fin 2 → ℍ[ℝ])) (t : ℝ) :
    smoothConnOp I m lam x φ t = derivWithin φ I t + lam • smoothEta I m x t (φ t) := by rfl
/-- Parallelism predicate $\mathrm{d}_\mu \varphi = 0$ on $I$. -/
def IsSmoothConnParallelOn (μ : ℝ) (x : ℝ → ℍ[ℝ]) (φ : ℝ → (Fin 2 → ℍ[ℝ])) : Prop :=
  DifferentiableOn ℝ φ I ∧ ∀ t ∈ I, derivWithin φ I t = -(μ • smoothEta I m x t (φ t))
theorem isSmoothConnParallelOn_def (μ : ℝ) (x : ℝ → ℍ[ℝ]) (φ : ℝ → (Fin 2 → ℍ[ℝ])) :
    IsSmoothConnParallelOn I m μ x φ ↔ DifferentiableOn ℝ φ I ∧
      ∀ t ∈ I, derivWithin φ I t = -(μ • smoothEta I m x t (φ t)) := by rfl
@[simp, grind =] theorem isSmoothConnParallelOn_iff (μ : ℝ) (x : ℝ → ℍ[ℝ])
    (φ : ℝ → (Fin 2 → ℍ[ℝ])) : IsSmoothConnParallelOn I m μ x φ ↔ DifferentiableOn ℝ φ I ∧
      ∀ t ∈ I, derivWithin φ I t = -(μ • smoothEta I m x t (φ t)) := by rfl
end SmoothConnDefs
/-- `smoothConnOp` vanishes on a differentiable section $\varphi$ iff `IsSmoothConnParallelOn`. -/
theorem smoothConnOp_eq_zero_iff_isSmoothConnParallelOn (m : ℝ → ℝ) (μ : ℝ) (x : ℝ → ℍ[ℝ])
    (φ : ℝ → (Fin 2 → ℍ[ℝ])) : (DifferentiableOn ℝ φ I ∧ ∀ t ∈ I, smoothConnOp I m μ x φ t = 0) ↔
      IsSmoothConnParallelOn I m μ x φ :=
  ⟨fun ⟨hφ, h0⟩ ↦ ⟨hφ, fun t ht ↦ eq_neg_of_add_eq_zero_left (h0 t ht)⟩,
   fun ⟨hφ, h0⟩ ↦ ⟨hφ, fun t ht ↦ by rw [smoothConnOp_def, h0 t ht, neg_add_cancel]⟩⟩
/-- Gauge relation $\mathrm{d}_\lambda = \mathcal{G} \bullet \mathcal{D}_\lambda$. -/
theorem curveGauge_smoothCalDOp_symm_eq_smoothConnOp (hu : UniqueDiffOn ℝ I) (m : ℝ → ℝ)
    (lam : ℝ) (hx : DifferentiableOn ℝ x I) (hφ : DifferentiableOn ℝ φ I) (ht : t ∈ I) :
    curveGauge (x t) (smoothCalDOp I m lam x (fun s ↦ (curveGauge (x s)).symm (φ s)) t) =
      smoothConnOp I m lam x φ t := by
  set ψ : ℝ → (Fin 2 → ℍ[ℝ]) := fun s ↦ (curveGauge (x s)).symm (φ s)
  obtain ⟨h0, h1⟩ := hasDerivWithinAt_fin2_iff.1 (hφ t ht).hasDerivWithinAt
  have hψ_deriv : HasDerivWithinAt ψ
      ![derivWithin φ I t 0 - (derivWithin x I t * φ t 1 + x t * derivWithin φ I t 1),
        derivWithin φ I t 1] I t := hasDerivWithinAt_fin2_iff.2
    ⟨(h0.sub ((hx t ht).hasDerivWithinAt.mul h1)).congr (fun s _ ↦ by simp [ψ]) (by simp [ψ]),
     h1.congr (fun s _ ↦ by simp [ψ]) (by simp [ψ])⟩
  rw [smoothCalDOp_def, hψ_deriv.derivWithin (hu t ht), smoothConnOp_def, smoothEta_apply]
  exact funext <| Fin.forall_fin_two.2
    ⟨by simp only [ψ, curveGauge_apply_zero, Pi.add_apply, Pi.smul_apply, quatMatMap_apply_zero,
          quatMatMap_apply_one, curveGauge_symm_apply_zero, curveGauge_symm_apply_one,
          affineLift_op_smul, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
          add_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_add]; abel,
     by simp only [ψ, curveGauge_apply_one, Pi.add_apply, Pi.smul_apply, quatMatMap_apply_one,
          curveGauge_symm_apply_zero, affineLift_op_smul, Matrix.cons_val_one,
          Matrix.cons_val_zero, zero_mul, add_zero, Algebra.smul_mul_assoc]⟩
/-- Equivalence between $\mathcal{D}_\mu$-parallel $(\alpha, \beta)$ and $\mathrm{d}_\mu$-parallel
$\varphi = \mathcal{G}(x)(\alpha, \beta)^T$. -/
theorem isSmoothCalDParallelOn_iff_isSmoothConnParallelOn (hu : UniqueDiffOn ℝ I) (m : ℝ → ℝ)
    (μ : ℝ) (hx : DifferentiableOn ℝ x I) : IsSmoothCalDParallelOn I m μ x α β ↔
      IsSmoothConnParallelOn I m μ x (fun t ↦ curveGauge (x t) ![α t, β t]) := by
  set ψ : ℝ → (Fin 2 → ℍ[ℝ]) := fun s ↦ ![α s, β s]
  set φ : ℝ → (Fin 2 → ℍ[ℝ]) := fun s ↦ curveGauge (x s) (ψ s)
  have hdiff : DifferentiableOn ℝ ψ I ↔ DifferentiableOn ℝ φ I := by
    simp only [differentiableOn_fin2_iff, ψ, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨hα, hβ⟩ ↦ ⟨(hα.add (hx.mul hβ)).congr fun s _ ↦ by simp [φ, ψ],
        hβ.congr fun s _ ↦ by simp [φ, ψ]⟩,
      fun ⟨h0, h1⟩ ↦ ⟨(h0.sub (hx.mul h1)).congr fun s _ ↦ by simp [φ, ψ],
        h1.congr fun s _ ↦ by simp [φ, ψ]⟩⟩
  have hcalD := smoothCalDOp_eq_zero_iff_isSmoothCalDParallelOn hu m μ x ψ
  dsimp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one] at hcalD
  rw [← hcalD, ← smoothConnOp_eq_zero_iff_isSmoothConnParallelOn m μ x φ, hdiff]
  refine and_congr_right fun hφ ↦ forall₂_congr fun t ht ↦ ?_
  rw [← (curveGauge (x t)).map_eq_zero_iff,
    ← curveGauge_smoothCalDOp_symm_eq_smoothConnOp hu m μ hx hφ ht,
    funext fun s ↦ (curveGauge (x s)).symm_apply_apply (ψ s)]
/-- Smooth Darboux transforms of $x : (I, m^{-1}\,\mathrm{d}t^2) \to \mathbb{H}$ with parameter
$\mu$ are characterized by $\mathrm{d}_\mu$-parallel sections $\varphi = \psi(\hat{x})\beta$. -/
theorem isSmoothDarbouxPairOn_iff_exists_smoothConnParallel (hs : Convex ℝ I)
    (hu : UniqueDiffOn ℝ I) (hne : I.Nonempty) (hx_pol : IsSmoothPolarisedCurveOn I m x)
    (hm_cont : ContinuousOn m I) (hx'_cont : ContinuousOn (derivWithin x I) I) :
    IsSmoothDarbouxPairOn I m μ x xHat ↔
      ∃ (φ : ℝ → (Fin 2 → ℍ[ℝ])) (β : ℝ → ℍ[ℝ]), IsSmoothConnParallelOn I m μ x φ ∧
        (∀ t ∈ I, β t ≠ 0) ∧ (∀ t ∈ I, φ t = affineLift (xHat t) <• β t) ∧
        ∀ t ∈ I, xHat t ≠ x t := by
  rw [isSmoothDarbouxPairOn_iff_exists_calDParallel hs hu hne hx_pol hm_cont hx'_cont]
  refine ⟨fun ⟨α, β, hα, hβ, hpar, hxHat⟩ ↦ ⟨fun t ↦ curveGauge (x t) ![α t, β t], β,
      (isSmoothCalDParallelOn_iff_isSmoothConnParallelOn hu m μ hx_pol.1).1 hpar, hβ,
      fun t ht ↦ by dsimp only; rw [hxHat t ht, curveGauge_pair_of_ne_zero (x t) (α t) (hβ t ht)],
      fun t ht ↦ by
        rw [hxHat t ht, ne_eq, add_eq_left]; exact mul_ne_zero (hα t ht) (inv_ne_zero (hβ t ht))⟩,
    fun ⟨φ, β, hconn, hβ, hφ_lift, hne_x⟩ ↦ ?_⟩
  set α : ℝ → ℍ[ℝ] := fun t ↦ (curveGauge (x t)).symm (φ t) 0
  set β' : ℝ → ℍ[ℝ] := fun t ↦ (curveGauge (x t)).symm (φ t) 1
  have hgauge : (fun t ↦ curveGauge (x t) ![α t, β' t]) = φ := funext fun t ↦ by
    rw [show (![α t, β' t] : Fin 2 → ℍ[ℝ]) = (curveGauge (x t)).symm (φ t) from
      funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩, (curveGauge (x t)).apply_symm_apply]
  have hβ' (t : ℝ) (ht : t ∈ I) : β' t = β t := by simp [β', hφ_lift t ht]
  have hα (t : ℝ) (ht : t ∈ I) : α t = (xHat t - x t) * β t := by simp [α, hφ_lift t ht, sub_mul]
  exact ⟨α, β', fun t ht ↦ hα t ht ▸ mul_ne_zero (sub_ne_zero.2 (hne_x t ht)) (hβ t ht),
    fun t ht ↦ hβ' t ht ▸ hβ t ht,
    (isSmoothCalDParallelOn_iff_isSmoothConnParallelOn hu m μ hx_pol.1).2 (hgauge ▸ hconn),
    fun t ht ↦ by rw [hα t ht, hβ' t ht, mul_assoc, mul_inv_cancel₀ (hβ t ht), mul_one,
      add_sub_cancel]⟩
/-! ### 5. Conformal $3$-sphere and $2$-sphere invariance and errata counterexample -/
private lemma hasDerivWithinAt_transformedHermForm
    (M : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ])) {u v : ℝ → (Fin 2 → ℍ[ℝ])}
    {u' v' : Fin 2 → ℍ[ℝ]} (hu : HasDerivWithinAt u u' I t) (hv : HasDerivWithinAt v v' I t) :
    HasDerivWithinAt (fun s ↦ transformedHermForm M (u s) (v s))
      (transformedHermForm M u' (v t) + transformedHermForm M (u t) v') I t := by
  have hM {w : ℝ → (Fin 2 → ℍ[ℝ])} {w' : Fin 2 → ℍ[ℝ]} (hw : HasDerivWithinAt w w' I t)
      (i : Fin 2) : HasDerivWithinAt (fun s ↦ M (w s) i) (M w' i) I t := by
    have he (z : Fin 2 → ℍ[ℝ]) : M z i = M ![1, 0] i * z 0 + M ![0, 1] i * z 1 := by
      conv_lhs => rw [show z = (![1, 0] : Fin 2 → ℍ[ℝ]) <• z 0 + (![0, 1] : Fin 2 → ℍ[ℝ]) <• z 1
        from funext <| Fin.forall_fin_two.2 ⟨by simp, by simp⟩]
      rw [map_add, M.map_smul, M.map_smul]; rfl
    obtain ⟨h0, h1⟩ := hasDerivWithinAt_fin2_iff.1 hw
    rw [he w']
    exact ((h0.const_mul _).add (h1.const_mul _)).congr (fun s _ ↦ he (w s)) (he (w t))
  refine ((((hasDerivWithinAt_quat_star (hM hu 0)).mul (hM hv 1)).add
    ((hasDerivWithinAt_quat_star (hM hu 1)).mul (hM hv 0))).congr
    (fun s _ ↦ by simp [transformedHermForm_def, quatHermForm_def])
    (by simp [transformedHermForm_def, quatHermForm_def])).congr_deriv ?_
  simp only [transformedHermForm_def, quatHermForm_def]; abel
/-- Conformal $3$-sphere preservation: if $x$ lies in a conformal $3$-sphere $S$ on convex $I$,
then $\hat{x}$ lies in $S$ on $I$ iff $\hat{x}(t_0) \in S$ for some $t_0 \in I$. -/
theorem smooth_darboux_mem_conformalThreeSphere_iff (hs : Convex ℝ I) (hu : UniqueDiffOn ℝ I)
    (hne : I.Nonempty) {S : Set QuatProjLine} (hS : IsConformalThreeSphere S)
    (hx_pol : IsSmoothPolarisedCurveOn I m x) (hx_S : ∀ t ∈ I, affineChartPt (x t) ∈ S)
    (hφ : IsSmoothConnParallelOn I m μ x φ) (hβ : ∀ t ∈ I, β t ≠ 0)
    (hφ_lift : ∀ t ∈ I, φ t = affineLift (xHat t) <• β t) :
    (∀ t ∈ I, affineChartPt (xHat t) ∈ S) ↔ ∃ t₀ ∈ I, affineChartPt (xHat t₀) ∈ S := by
  refine ⟨fun h ↦ let ⟨t₀, ht₀⟩ := hne; ⟨t₀, ht₀, h t₀ ht₀⟩, ?_⟩
  obtain ⟨M, rfl⟩ := (isConformalThreeSphere_iff S).1 hS
  set g : ℝ → ℝ := fun s ↦ (transformedHermForm M (φ s) (φ s)).re
  have hmem_iff (s : ℝ) (hs' : s ∈ I) : affineChartPt (xHat s) ∈
      {p : QuatProjLine | transformedHermForm M p.rep p.rep = 0} ↔ g s = 0 := by
    rw [affineChartPt_def, mk_mem_zeroLocus_transformedHermForm_iff M (affineLift_ne_zero _),
      ← transformedHermForm_op_smul_self_eq_zero_iff M _ (hβ s hs'), ← hφ_lift s hs',
      transformedHermForm_self_eq_re M (φ s), ← Quaternion.coe_zero, Quaternion.coe_inj]
  have hg_deriv (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt g 0 I t := by
    have hx_zero (s : ℝ) (hs' : s ∈ I) :
        transformedHermForm M (affineLift (x s)) (affineLift (x s)) = 0 :=
      (mk_mem_zeroLocus_transformedHermForm_iff M (affineLift_ne_zero (x s))).1
        (affineChartPt_def (x s) ▸ hx_S s hs')
    have hlift_x : HasDerivWithinAt (fun s ↦ affineLift (x s)) (eVec <• derivWithin x I t) I t :=
      hasDerivWithinAt_fin2_iff.2 ⟨by simpa using (hx_pol.1 t ht).hasDerivWithinAt,
        by simpa using hasDerivWithinAt_const t I (1 : ℍ[ℝ])⟩
    have hx_orth_quat : transformedHermForm M (eVec <• derivWithin x I t) (affineLift (x t)) +
        transformedHermForm M (affineLift (x t)) (eVec <• derivWithin x I t) = 0 :=
      ((hasDerivWithinAt_transformedHermForm M hlift_x hlift_x).derivWithin (hu t ht)).symm.trans
        (((hasDerivWithinAt_const t I (0 : ℍ[ℝ])).congr (fun s hs' ↦ hx_zero s hs')
          (hx_zero t ht)).derivWithin (hu t ht))
    rw [add_comm, transformedHermForm_add_swap, transformedHermForm_op_smul_right,
      ← Quaternion.coe_zero, Quaternion.coe_inj, mul_eq_zero] at hx_orth_quat
    refine (hasDerivWithinAt_re (hasDerivWithinAt_transformedHermForm M
      (hφ.1 t ht).hasDerivWithinAt (hφ.1 t ht).hasDerivWithinAt)).congr_deriv ?_
    rw [add_comm, transformedHermForm_add_swap, Quaternion.re_coe]
    suffices hterm : (transformedHermForm M (φ t) (derivWithin φ I t)).re = 0 by
      rw [hterm, mul_zero]
    set a : ℍ[ℝ] := φ t 0 - x t * φ t 1; set v : ℍ[ℝ] := derivWithin x I t
    set w : ℍ[ℝ] := transformedHermForm M (affineLift (x t)) eVec
    have hφ_decomp : φ t = eVec <• a + affineLift (x t) <• φ t 1 :=
      funext <| Fin.forall_fin_two.2 ⟨by simp [a], by simp⟩
    have hφ'_eq : derivWithin φ I t =
        affineLift (x t) <• ((-(μ * (m t)⁻¹ * (‖v‖ ^ 2)⁻¹)) • (star v * a)) := by
      rw [hφ.2 t ht, smoothEta_apply, dualCurveDeriv_def, show derivWithin x I t = v from rfl,
        inv_eq_norm_sq_inv_smul_star]
      exact funext fun _ ↦ by simp [a, Algebra.smul_mul_assoc, smul_smul, neg_smul, mul_assoc]
    have haa : a * star a = ((Quaternion.normSq a : ℝ) : ℍ[ℝ]) := by
      simpa using Quaternion.star_mul_self (star a)
    rw [hφ'_eq, hφ_decomp, transformedHermForm_add_left, transformedHermForm_op_smul,
      transformedHermForm_op_smul, hx_zero t ht, mul_zero, zero_mul, add_zero,
      show transformedHermForm M eVec (affineLift (x t)) = star w from
        transformedHermForm_comm_star M (affineLift (x t)) eVec,
      Algebra.mul_smul_comm, Quaternion.re_smul, smul_eq_mul, ← mul_assoc (star a * star w),
      re_mul_comm_real (star a * star w * star v) a, ← mul_assoc a, ← mul_assoc a, haa,
      Quaternion.coe_mul_eq_smul, Algebra.smul_mul_assoc, Quaternion.re_smul, smul_eq_mul,
      ← star_mul v w, Quaternion.re_star, re_mul_comm_real v w,
      hx_orth_quat.resolve_left two_ne_zero, mul_zero, mul_zero]
  refine fun ⟨t₀, ht₀, hx₀⟩ t ht ↦ (hmem_iff t ht).2
    ((Convex.is_const_of_fderivWithin_eq_zero hs
      (fun u hu' ↦ (hg_deriv u hu').differentiableWithinAt)
      (fun u hu' ↦ ((hg_deriv u hu').hasFDerivWithinAt.fderivWithin (hu u hu')).trans
        (by ext; simp)) ht ht₀).trans ((hmem_iff t₀ ht₀).1 hx₀))
/-- Conformal $2$-sphere preservation: if $x$ lies in a conformal $2$-sphere $S$ on convex $I$,
then $\hat{x}$ lies in $S$ on $I$ iff $\hat{x}(t_0) \in S$ for some $t_0 \in I$. -/
theorem smooth_darboux_mem_conformalTwoSphere_iff (hs : Convex ℝ I) (hu : UniqueDiffOn ℝ I)
    (hne : I.Nonempty) {S : Set QuatProjLine} (hS : IsConformalTwoSphere S)
    (hx_pol : IsSmoothPolarisedCurveOn I m x) (hx_S : ∀ t ∈ I, affineChartPt (x t) ∈ S)
    (hφ : IsSmoothConnParallelOn I m μ x φ) (hβ : ∀ t ∈ I, β t ≠ 0)
    (hφ_lift : ∀ t ∈ I, φ t = affineLift (xHat t) <• β t) :
    (∀ t ∈ I, affineChartPt (xHat t) ∈ S) ↔ ∃ t₀ ∈ I, affineChartPt (xHat t₀) ∈ S := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl⟩ := exists_inter_conformalThreeSpheres_of_isConformalTwoSphere hS
  refine ⟨fun h ↦ let ⟨t₀, ht₀⟩ := hne; ⟨t₀, ht₀, h t₀ ht₀⟩, fun ⟨t₀, ht₀, hx₀⟩ t ht ↦ ⟨?_, ?_⟩⟩
  · exact (smooth_darboux_mem_conformalThreeSphere_iff hs hu hne hS₁ hx_pol
      (fun s hs' ↦ (hx_S s hs').1) hφ hβ hφ_lift).2 ⟨t₀, ht₀, hx₀.1⟩ t ht
  · exact (smooth_darboux_mem_conformalThreeSphere_iff hs hu hne hS₂ hx_pol
      (fun s hs' ↦ (hx_S s hs').2) hφ hβ hφ_lift).2 ⟨t₀, ht₀, hx₀.2⟩ t ht
/-- Counterexample to the literal condition $x(t_0) \in S^2$: $x(t) = t\mathbf{j} \in S^2$ with
$m \equiv 1$, $\mu = -1 \neq 0$, and $\hat{x}(t) = t\mathbf{j} + \mathbf{i} \notin S^2$. -/
theorem exists_counterexample_cor_2sphere_literal :
    ∃ (S : Set QuatProjLine) (m : ℝ → ℝ) (μ : ℝ) (x xHat : ℝ → ℍ[ℝ])
      (φ : ℝ → (Fin 2 → ℍ[ℝ])) (β : ℝ → ℍ[ℝ]),
      IsConformalTwoSphere S ∧ μ ≠ 0 ∧ IsSmoothPolarisedCurveOn univ m x ∧
        (∀ t : ℝ, affineChartPt (x t) ∈ S) ∧ IsSmoothDarbouxPairOn univ m μ x xHat ∧
        IsSmoothConnParallelOn univ m μ x φ ∧ (∀ t : ℝ, β t ≠ 0) ∧
        (∀ t : ℝ, φ t = affineLift (xHat t) <• β t) ∧
        affineChartPt (x 0) ∈ S ∧ affineChartPt (xHat 0) ∉ S := by
  set x : ℝ → ℍ[ℝ] := fun t ↦ t • quatJ; set xHat : ℝ → ℍ[ℝ] := fun t ↦ t • quatJ + quatI
  have hx_d (t : ℝ) : HasDerivWithinAt x quatJ univ t :=
    ((hasDerivAt_id' t).smul_const quatJ).hasDerivWithinAt.congr_deriv (one_smul ℝ quatJ)
  have hx' (t : ℝ) : derivWithin x univ t = quatJ :=
    (hx_d t).derivWithin (uniqueDiffOn_univ t trivial)
  have hx_pol : IsSmoothPolarisedCurveOn univ (fun _ ↦ 1) x :=
    ⟨fun t _ ↦ (hx_d t).differentiableWithinAt, fun _ _ ↦ one_ne_zero,
      fun t _ ↦ hx' t ▸ quatJ_ne_zero⟩
  have hxHat_d (t : ℝ) : HasDerivWithinAt xHat quatJ univ t :=
    ((hx_d t).add_const quatI).congr (fun _ _ ↦ rfl) rfl
  have hpair : IsSmoothDarbouxPairOn univ (fun _ ↦ 1) (-1) x xHat :=
    ⟨hx_pol, ⟨fun t _ ↦ (hxHat_d t).differentiableWithinAt, fun t _ ↦ by
      rw [(hxHat_d t).derivWithin (uniqueDiffOn_univ t trivial), dualCurveDeriv_def, hx' t]
      simp only [xHat, x, add_sub_cancel_left, inv_one, one_smul, inv_quatJ]; ext <;> simp⟩,
      fun t _ ↦ by simp [xHat, x]⟩
  obtain ⟨φ, β, hconn, hβ, hlift, -⟩ := (isSmoothDarbouxPairOn_iff_exists_smoothConnParallel
    convex_univ uniqueDiffOn_univ univ_nonempty hx_pol continuousOn_const
    (continuousOn_const.congr fun t _ ↦ hx' t)).1 hpair
  have hx_S (t : ℝ) : affineChartPt (x t) ∈ stdTwoSphere := by
    rw [affineChartPt_mem_stdTwoSphere_iff, mem_jkPlane_iff]; simp [x]
  refine ⟨stdTwoSphere, fun _ ↦ 1, -1, x, xHat, φ, β, isConformalTwoSphere_stdTwoSphere,
    by norm_num, hx_pol, hx_S, hpair, hconn, fun t ↦ hβ t trivial, fun t ↦ hlift t trivial,
    hx_S 0, ?_⟩
  rw [affineChartPt_mem_stdTwoSphere_iff, mem_jkPlane_iff]; simp [xHat]
/-! ### 6. Darboux gauge transformation $r_\lambda$ -/
section GaugeMapDefs
variable (μ lam : ℝ) (x xHat : ℝ → ℍ[ℝ]) (t : ℝ)
/-- Darboux gauge map
$r_\lambda(t) = \pi_{x,\hat{x}}(t) + \frac{\mu-\lambda}{\mu}\pi_{\hat{x},x}(t)$. -/
def smoothGaugeMap : (Fin 2 → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) :=
  lineProj (x t) (xHat t) + ((μ - lam) / μ) • lineProj (xHat t) (x t)
theorem smoothGaugeMap_def : smoothGaugeMap μ lam x xHat t =
    lineProj (x t) (xHat t) + ((μ - lam) / μ) • lineProj (xHat t) (x t) := by rfl
/-- Inverse gauge map
$r_\lambda(t)^{-1} = \pi_{x,\hat{x}}(t) + \frac{\mu}{\mu-\lambda}\pi_{\hat{x},x}(t)$. -/
def smoothGaugeInvMap : (Fin 2 → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) :=
  lineProj (x t) (xHat t) + (μ / (μ - lam)) • lineProj (xHat t) (x t)
theorem smoothGaugeInvMap_def : smoothGaugeInvMap μ lam x xHat t =
    lineProj (x t) (xHat t) + (μ / (μ - lam)) • lineProj (xHat t) (x t) := by rfl
end GaugeMapDefs
private lemma comp_lineProj_linearComb {p q : ℍ[ℝ]} (hpq : p ≠ q) {a b : ℝ} (hab : a * b = 1) :
    (lineProj p q + a • lineProj q p).comp (lineProj p q + b • lineProj q p) = LinearMap.id := by
  have hlinR (u v : ℍ[ℝ]) (r : ℝ) (w) : lineProj u v (r • w) = r • lineProj u v w :=
    funext fun _ ↦ by simp [lineProj_apply, mul_sub]
  refine LinearMap.ext fun v ↦ ?_
  have h1 := LinearMap.congr_fun (lineProj_idem p q) v
  have h2 := LinearMap.congr_fun (lineProj_idem q p) v
  have h3 := LinearMap.congr_fun (lineProj_comp_other p q) v
  have h4 := LinearMap.congr_fun (lineProj_comp_other q p) v
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2 h3 h4 ⊢
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, hlinR, smul_smul, hab, one_smul,
    h1, h2, h3, h4, smul_zero, add_zero, zero_add]
  exact LinearMap.congr_fun (lineProj_add_lineProj hpq) v
/-- Automorphism $r_\lambda(t)$ for $\mu \neq 0$, $\lambda \neq \mu$, $x(t) \neq \hat{x}(t)$. -/
def smoothGaugeEquiv (hμ : μ ≠ 0) (hlam : lam ≠ μ) (hxy : x t ≠ xHat t) :
    (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) :=
  LinearEquiv.ofLinearMap (smoothGaugeMap μ lam x xHat t) (smoothGaugeInvMap μ lam x xHat t)
    (comp_lineProj_linearComb hxy (by field_simp [hμ, sub_ne_zero.2 hlam.symm]))
    (comp_lineProj_linearComb hxy (by field_simp [hμ, sub_ne_zero.2 hlam.symm]))
@[simp] theorem smoothGaugeEquiv_apply (hμ : μ ≠ 0) (hlam : lam ≠ μ) (hxy : x t ≠ xHat t) (v) :
    smoothGaugeEquiv hμ hlam hxy v = smoothGaugeMap μ lam x xHat t v := by rfl
@[simp] theorem smoothGaugeEquiv_symm_apply (hμ : μ ≠ 0) (hlam : lam ≠ μ) (hxy : x t ≠ xHat t)
    (v) : (smoothGaugeEquiv hμ hlam hxy).symm v = smoothGaugeInvMap μ lam x xHat t v := by rfl
private lemma smoothGaugeMap_eq_sub_lineProj (hμ : μ ≠ 0) (lam : ℝ) (hxy : x t ≠ xHat t)
    (v : Fin 2 → ℍ[ℝ]) :
    smoothGaugeMap μ lam x xHat t v = v - (lam / μ) • lineProj (xHat t) (x t) v := by
  have hsum := LinearMap.congr_fun (lineProj_add_lineProj hxy) v
  simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq] at hsum
  rw [smoothGaugeMap_def, LinearMap.add_apply, LinearMap.smul_apply,
    show (μ - lam) / μ = 1 - lam / μ by field_simp [hμ], sub_smul, one_smul, ← add_sub_assoc,
    hsum]
private abbrev lineProjDerivQ (p q p' q' : ℍ[ℝ]) (w w' : Fin 2 → ℍ[ℝ]) : ℍ[ℝ] :=
  (-(q - p)⁻¹ * (q' - p') * (q - p)⁻¹) * (w 0 - p * w 1) +
    (q - p)⁻¹ * (w' 0 - (p' * w 1 + p * w' 1))
private lemma hasDerivWithinAt_lineProj_apply {x' y' : ℍ[ℝ]} {ξ' : Fin 2 → ℍ[ℝ]}
    (hx : HasDerivWithinAt x x' I t) (hy : HasDerivWithinAt xHat y' I t)
    (hξ : HasDerivWithinAt ξ ξ' I t) (hne : xHat t ≠ x t) :
    HasDerivWithinAt (fun s ↦ lineProj (xHat s) (x s) (ξ s))
      ![y' * ((xHat t - x t)⁻¹ * (ξ t 0 - x t * ξ t 1)) +
          xHat t * lineProjDerivQ (x t) (xHat t) x' y' (ξ t) ξ',
        lineProjDerivQ (x t) (xHat t) x' y' (ξ t) ξ'] I t := by
  obtain ⟨hξ0, hξ1⟩ := hasDerivWithinAt_fin2_iff.1 hξ
  have hq := ((hasDerivWithinAt_quat_inv ((hy.sub hx).congr (fun _ _ ↦ rfl) rfl)
    (sub_ne_zero.2 hne)).mul (hξ0.sub (hx.mul hξ1))).congr (fun _ _ ↦ rfl) rfl
  have hlp (s : ℝ) : lineProj (xHat s) (x s) (ξ s) =
      ![xHat s * ((xHat s - x s)⁻¹ * (ξ s 0 - x s * ξ s 1)),
        (xHat s - x s)⁻¹ * (ξ s 0 - x s * ξ s 1)] :=
    funext <| Fin.forall_fin_two.2 ⟨by simp [lineProj_apply], by simp [lineProj_apply]⟩
  exact (hasDerivWithinAt_fin2_iff.2 ⟨(hy.mul hq).congr (fun _ _ ↦ rfl) rfl, hq⟩).congr
    (fun s _ ↦ hlp s) (hlp t)
/-- Pole-free Darboux intertwining $r_\lambda \circ \mathrm{d}_\lambda = \hat{\mathrm{d}}_\lambda
\circ r_\lambda$ across all $\lambda \in \mathbb{R}$ (including $\lambda = \mu$). -/
theorem smoothGaugeMap_smoothConnOp (hu : UniqueDiffOn ℝ I) (lam : ℝ)
    (hpair : IsSmoothDarbouxPairOn I m μ x xHat) (hμ : μ ≠ 0) (hξ : DifferentiableOn ℝ ξ I)
    (ht : t ∈ I) : smoothGaugeMap μ lam x xHat t (smoothConnOp I m lam x ξ t) =
      smoothConnOp I m lam xHat (fun s ↦ smoothGaugeMap μ lam x xHat s (ξ s)) t := by
  set T : ℍ[ℝ] := xHat t - x t; have hT_ne : T ≠ 0 := sub_ne_zero.2 (hpair.2.2 t ht)
  set v : ℍ[ℝ] := derivWithin x I t; set d : ℍ[ℝ] := dualCurveDeriv I m x t
  set ξ' : Fin 2 → ℍ[ℝ] := derivWithin ξ I t; set q : ℍ[ℝ] := T⁻¹ * (ξ t 0 - x t * ξ t 1)
  have hxHat_at : HasDerivWithinAt xHat (μ • (T * d * T)) I t := by
    simpa [T, d, ← hpair.2.1.2 t ht] using (hpair.2.1.1 t ht).hasDerivWithinAt
  have hl_at := hasDerivWithinAt_lineProj_apply (hpair.1.1 t ht).hasDerivWithinAt hxHat_at
    (hξ t ht).hasDerivWithinAt (hpair.2.2 t ht)
  set q' : ℍ[ℝ] := lineProjDerivQ (x t) (xHat t) v (μ • (T * d * T)) (ξ t) ξ'
  have hrξ_at : HasDerivWithinAt (fun s ↦ smoothGaugeMap μ lam x xHat s (ξ s))
      (ξ' - (lam / μ) • ![(μ • (T * d * T)) * q + xHat t * q', q']) I t :=
    ((hξ t ht).hasDerivWithinAt.sub (hl_at.const_smul (lam / μ))).congr
      (fun s hs' ↦ smoothGaugeMap_eq_sub_lineProj hμ lam (hpair.2.2 s hs').symm (ξ s))
      (smoothGaugeMap_eq_sub_lineProj hμ lam (hpair.2.2 t ht).symm (ξ t))
  rw [smoothConnOp_def, smoothConnOp_def, hrξ_at.derivWithin (hu t ht),
    smoothGaugeMap_eq_sub_lineProj hμ lam (hpair.2.2 t ht).symm,
    smoothGaugeMap_eq_sub_lineProj hμ lam (hpair.2.2 t ht).symm,
    smoothEta_apply, smoothEta_apply, dualCurveDeriv_of_isSmoothDarbouxPairOn hpair hμ ht]
  have hTq : T * q = ξ t 0 - x t * ξ t 1 := mul_inv_cancel_left₀ hT_ne _
  have hsub_rξ : (ξ t - (lam / μ) • lineProj (xHat t) (x t) (ξ t)) 0 -
      xHat t * (ξ t - (lam / μ) • lineProj (xHat t) (x t) (ξ t)) 1 = -(T * (ξ t 1 - q)) := by
    simp only [Pi.sub_apply, Pi.smul_apply, lineProj_apply, affineLift_op_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, show xHat t - x t = T from rfl,
      show T⁻¹ * (ξ t 0 - x t * ξ t 1) = q from rfl]
    calc ξ t 0 - (lam / μ) • (xHat t * q) - xHat t * (ξ t 1 - (lam / μ) • q)
        = (ξ t 0 - x t * ξ t 1) - (xHat t - x t) * ξ t 1 := by
          rw [mul_sub, Algebra.mul_smul_comm, sub_mul]; abel
      _ = -(T * (ξ t 1 - q)) := by simp only [T, ← hTq, mul_sub]; abel
  rw [hsub_rξ, show derivWithin x I t = v from rfl, show dualCurveDeriv I m x t = d from rfl,
    show derivWithin ξ I t = ξ' from rfl, show xHat t - x t = T from rfl, ← hTq,
    map_add (lineProj (xHat t) (x t)), show lineProj (xHat t) (x t)
      (lam • (affineLift (x t) <• (d * (T * q)))) = 0 by simp [lineProj_apply], add_zero]
  have hq'_simp : q' = -((μ : ℝ) • (d * (T * q))) + T⁻¹ * (v * q) +
      T⁻¹ * (ξ' 0 - v * ξ t 1 - x t * ξ' 1) := by
    simp only [q', lineProjDerivQ, show xHat t - x t = T from rfl, ← hTq, sub_mul, mul_sub,
      mul_add, neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_neg, mul_assoc,
      inv_mul_cancel_left₀ hT_ne]; abel
  refine funext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [hq'_simp, lineProj_apply, affineLift_op_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Matrix.cons_val_zero, show xHat t - x t = T from rfl, mul_add, mul_sub,
      mul_neg, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add, smul_sub, smul_neg,
      smul_smul, div_mul_cancel₀ lam hμ, (div_eq_mul_inv lam μ).symm, mul_assoc,
      inv_mul_cancel_left₀ hT_ne]
    rw [show T * (d * (T * q)) = xHat t * (d * (T * q)) - x t * (d * (T * q)) from
      sub_mul _ _ _, smul_sub]; abel
  · simp only [hq'_simp, lineProj_apply, affineLift_op_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, show xHat t - x t = T from rfl,
      mul_sub, mul_neg, Algebra.smul_mul_assoc, smul_add, smul_sub, smul_neg, smul_smul,
      div_mul_cancel₀ lam hμ, (div_eq_mul_inv lam μ).symm, mul_assoc,
      inv_mul_cancel_left₀ hT_ne]; abel
/-- Gauge-equivalence form $\hat{\mathrm{d}}_\lambda = r_\lambda \bullet \mathrm{d}_\lambda$ for
$\lambda \neq \mu$ via `smoothGaugeEquiv`. -/
theorem smoothGaugeEquiv_smoothConnOp (hu : UniqueDiffOn ℝ I) (hμ : μ ≠ 0) (hlam : lam ≠ μ)
    (hpair : IsSmoothDarbouxPairOn I m μ x xHat) (hξ : DifferentiableOn ℝ ξ I) (ht : t ∈ I) :
    smoothGaugeEquiv hμ hlam (hpair.ne ht).symm
        (smoothConnOp I m lam x (fun s ↦ smoothGaugeInvMap μ lam x xHat s (ξ s)) t) =
      smoothConnOp I m lam xHat ξ t := by
  have hlp_diff : DifferentiableOn ℝ (fun s ↦ lineProj (xHat s) (x s) (ξ s)) I := fun s hs' ↦
    (hasDerivWithinAt_lineProj_apply (hpair.1.1 s hs').hasDerivWithinAt
      (hpair.2.1.1 s hs').hasDerivWithinAt (hξ s hs').hasDerivWithinAt
      (hpair.2.2 s hs')).differentiableWithinAt
  have hinv_eq (s : ℝ) (hs' : s ∈ I) : smoothGaugeInvMap μ lam x xHat s (ξ s) =
      ξ s - ((-lam) / (μ - lam)) • lineProj (xHat s) (x s) (ξ s) := by
    simpa [smoothGaugeInvMap_def, smoothGaugeMap_def, sub_neg_eq_add] using
      smoothGaugeMap_eq_sub_lineProj (sub_ne_zero.2 hlam.symm) (-lam) (hpair.ne hs').symm (ξ s)
  have hξ_inv : DifferentiableOn ℝ (fun s ↦ smoothGaugeInvMap μ lam x xHat s (ξ s)) I :=
    (hξ.sub (hlp_diff.const_smul ((-lam) / (μ - lam)))).congr hinv_eq
  rw [smoothGaugeEquiv_apply, smoothGaugeMap_smoothConnOp hu lam hpair hμ hξ_inv ht]
  have hcomp_on (s : ℝ) (hs' : s ∈ I) :
      smoothGaugeMap μ lam x xHat s (smoothGaugeInvMap μ lam x xHat s (ξ s)) = ξ s :=
    (smoothGaugeEquiv hμ hlam (hpair.ne hs').symm).apply_symm_apply (ξ s)
  simp only [smoothConnOp_def, hcomp_on t ht, derivWithin_congr hcomp_on (hcomp_on t ht)]
end Papers.arxiv_2307_02649
