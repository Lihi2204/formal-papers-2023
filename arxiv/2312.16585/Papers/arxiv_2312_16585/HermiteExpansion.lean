module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Malliavin.HermiteIBP
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2312_16585.PolylogQuadrature

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# Multivariate Hermite Basis, Orthogonality, Shift Expansion, and Macroscopic Recovery

Formalization of the multivariate Hermite basis, orthogonality, truncated expansion, and
macroscopic moment recovery in Section 3.1 (`\label{sec:Hermite}`, `\eqref{eq:Hermite}` through
`\eqref{eq:exp-macro}`) together with the multivariate Hermite monomial expansion and quantum
Maxwellian coefficient formulas of Section 4.1 (`\eqref{eq:tran}`, `\eqref{eq:form_Hermite}`,
`\eqref{eq:M_q_q}`) of Li, Lu, and Wang (`arXiv:2312.16585v1`): shifted and scaled multivariate
probabilists' Hermite polynomials and basis functions, Rodrigues identity via
`ProbabilityTheory.multiCoordPartial`, $L^2$-orthogonality against `globalMaxwellian`,
velocity-monomial shift expansion and quantum Maxwellian Hermite coefficients (with `(α!)⁻¹`
repair and erratum counterexample), and macroscopic moment recovery for `ρ`, `u_k`, `e_0`
(repaired + counterexample), `p_{kl}` (repaired + counterexample), and exact `q_k`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2312_16585`:

* Hermite basis & Rodrigues: `hermitePolyMV`, `hermiteBasisFun`, `hermitePolyMV_trans`,
  `hermitePolyMV_sub`, `hermitePolyMV_eq_hermiteProd`, `hermitePolyMV_zero_one_eq_hermiteProd`,
  `continuous_hermitePolyMV`, `hermitePolyMV_eq_rodrigues`.
* Orthogonality: `integrable_hermitePolyMV_mul_globalMaxwellian`,
  `integral_hermitePolyMV_mul_hermitePolyMV_mul_globalMaxwellian`,
  `integral_hermitePolyMV_mul_hermiteBasisFun`.
* Shift expansion & `M_{q,α}`: `multiIndexBox`, `hermiteShiftCoeff`,
  `hermitePolyMV_eq_sum_velocityMonomial`, `MultiIndexBound`, `multiIndexBoundFinset`,
  `hermiteCoeff`, `hermiteTruncExpansion`, `hermiteCoeff_hermiteTruncExpansion`,
  `hermiteCoeff_quantumMaxwellian_eq_sum_monomialMoment`, `hermiteCoeff_quantumMaxwellian`,
  `hermiteCoeff_quantumMaxwellian_ne_unscaled_sum`.
* Macroscopic recovery: `macroDensity_eq_hermiteCoeff_zero`, `macroVelocity_eq_hermiteCoeff`,
  `macroInternalEnergy_eq_hermiteCoeff`, `macroInternalEnergy_paper_erratum_counterexample`,
  `macroStressTensor_eq_hermiteCoeff`, `macroStressTensor_paper_erratum_counterexample`,
  `macroHeatFlux_eq_hermiteCoeff`.

## Source correspondence

* `article_model.tex`: `\label{def:Her}`, `\eqref{eq:Hermite}`–`\eqref{eq:exp-macro}`, and
  `\eqref{eq:tran}`–`\eqref{eq:M_q_q}`.

## Formalization Notes

* `article_model.tex:61` (`\eqref{eq:exp-macro}`): `e_0` writes `- (1 / (2 * ρ)) |u - ū|^2`
  instead of `- (1 / 2) |u - ū|^2` (`macroInternalEnergy_paper_erratum_counterexample`).
* `article_model.tex:62` (`\eqref{eq:exp-macro}`): `p_{kl}` writes `f_{e_i + e_j}` and an
  undefined symbol `\theta` standing for `(2 / 3) e_0` (`macroStressTensor_eq_hermiteCoeff`,
  `macroStressTensor_paper_erratum_counterexample`).
* `article_model.tex:223` (`\eqref{eq:M_q_q}`): omits the `(α!)⁻¹` factor on the sum
  (`hermiteCoeff_quantumMaxwellian_ne_unscaled_sum`).
-/

public section

open Filter Finset MeasureTheory Polynomial
open scoped ContDiff Nat

namespace Papers.arxiv_2312_16585

/-! ### Section 1: Multivariate Hermite Polynomials, Basis Functions & Rodrigues Identity -/

section HermiteBasis

variable {D : ℕ}

/-- Multivariate shifted and scaled probabilists' Hermite polynomial
$H_\alpha^{\overline{\mathbf{u}}, \overline{T}}(\mathbf{v}) =
\prod_{d=1}^D \mathrm{He}_{\alpha_d}((v_d - \overline{u}_d)/\sqrt{\overline{T}})$. -/
noncomputable def hermitePolyMV (α : Fin D → ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∏ d : Fin D, Polynomial.aeval ((v d - uBar d) / Real.sqrt TBar) (Polynomial.hermite (α d))

/-- Definitional unfolding of `hermitePolyMV`. -/
theorem hermitePolyMV_def (α : Fin D → ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) :
    hermitePolyMV α uBar TBar = fun v ↦
      ∏ d : Fin D, Polynomial.aeval ((v d - uBar d) / Real.sqrt TBar)
        (Polynomial.hermite (α d)) := by rfl

/-- Pointwise evaluation of `hermitePolyMV`. -/
@[simp, grind =]
lemma hermitePolyMV_apply (α : Fin D → ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : hermitePolyMV α uBar TBar v =
      ∏ d : Fin D, Polynomial.aeval ((v d - uBar d) / Real.sqrt TBar)
        (Polynomial.hermite (α d)) := by rfl

/-- At the zero multi-index `α = 0`, `hermitePolyMV` is identically `1`. -/
theorem hermitePolyMV_zero (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : hermitePolyMV 0 uBar TBar v = 1 := by simp

/-- At a single-coordinate multi-index `Pi.single k n`, `hermitePolyMV` reduces to a 1D Hermite
evaluation. -/
theorem hermitePolyMV_single (k : Fin D) (n : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    hermitePolyMV (Pi.single k n : Fin D → ℕ) uBar TBar v =
      Polynomial.aeval ((v k - uBar k) / Real.sqrt TBar) (Polynomial.hermite n) := by
  rw [hermitePolyMV_apply, Finset.prod_eq_single k
    (fun d _ hdk ↦ by simp [Pi.single_eq_of_ne hdk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp

/-- Multivariate Hermite basis function
$\mathcal{H}_\alpha^{\overline{\mathbf{u}}, \overline{T}}(\mathbf{v}) =
H_\alpha^{\overline{\mathbf{u}}, \overline{T}}(\mathbf{v})
\mathcal{M}_c^{1, \overline{\mathbf{u}}, \overline{T}}(\mathbf{v})$. -/
noncomputable def hermiteBasisFun (α : Fin D → ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  hermitePolyMV α uBar TBar v * globalMaxwellian 1 uBar TBar v

/-- Definitional unfolding of `hermiteBasisFun`. -/
theorem hermiteBasisFun_def (α : Fin D → ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) :
    hermiteBasisFun α uBar TBar = fun v ↦
      hermitePolyMV α uBar TBar v * globalMaxwellian 1 uBar TBar v := by rfl

/-- Pointwise evaluation of `hermiteBasisFun`. -/
@[simp, grind =]
lemma hermiteBasisFun_apply (α : Fin D → ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : hermiteBasisFun α uBar TBar v =
      hermitePolyMV α uBar TBar v * globalMaxwellian 1 uBar TBar v := by rfl

/-- Transitivity relation `\eqref{eq:tran}`:
$H_\alpha^{\overline{\mathbf{u}}, \overline{T}}(\mathbf{v}) =
H_\alpha^{\mathbf{0}, 1}(\overline{T}^{-1/2} (\mathbf{v} - \overline{\mathbf{u}}))$. -/
theorem hermitePolyMV_trans (α : Fin D → ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    hermitePolyMV α uBar TBar v = hermitePolyMV α 0 1 ((Real.sqrt TBar)⁻¹ • (v - uBar)) := by
  simp only [hermitePolyMV_apply, PiLp.zero_apply, sub_zero, Real.sqrt_one, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, div_eq_inv_mul, inv_one, one_mul]

/-- Simultaneous velocity-shift invariance of `hermitePolyMV`. -/
theorem hermitePolyMV_sub (α : Fin D → ℕ) (uBar u : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    hermitePolyMV α uBar TBar v = hermitePolyMV α (uBar - u) TBar (v - u) := by
  simp only [hermitePolyMV_apply, PiLp.sub_apply, sub_sub_sub_cancel_right]

/-- Bridge between `hermitePolyMV` and `ProbabilityTheory.hermiteProd`. -/
theorem hermitePolyMV_eq_hermiteProd (α : Fin D → ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    hermitePolyMV α uBar TBar v =
      ProbabilityTheory.hermiteProd α (fun d ↦ (v d - uBar d) / Real.sqrt TBar) := by
  rw [hermitePolyMV_apply, ProbabilityTheory.hermiteProd_apply]

/-- At center `(0, 1)`, `hermitePolyMV` equals `ProbabilityTheory.hermiteProd` on `v.ofLp`. -/
theorem hermitePolyMV_zero_one_eq_hermiteProd (α : Fin D → ℕ) (v : EuclideanSpace ℝ (Fin D)) :
    hermitePolyMV α 0 1 v = ProbabilityTheory.hermiteProd α v.ofLp := by
  rw [hermitePolyMV_eq_hermiteProd]; congr 1; ext d; simp

/-- Continuity of `hermitePolyMV α uBar TBar` on `EuclideanSpace ℝ (Fin D)`. -/
theorem continuous_hermitePolyMV (α : Fin D → ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) :
    Continuous (hermitePolyMV α uBar TBar) := by
  rw [hermitePolyMV_def]
  refine continuous_finsetProd Finset.univ fun d _ ↦ ?_
  have heq : (fun v : EuclideanSpace ℝ (Fin D) ↦
        aeval ((v d - uBar d) / Real.sqrt TBar) (hermite (α d))) =
      fun v ↦ ((hermite (α d)).map (algebraMap ℤ ℝ)).eval
        ((v d - uBar d) / Real.sqrt TBar) := by
    ext v; rw [Polynomial.eval_map_algebraMap]
  rw [heq]
  exact (Polynomial.continuous _).comp
    (((EuclideanSpace.proj d).continuous.sub continuous_const).div_const _)

private lemma listCoordPartial_mul_prod {g : Fin D → ℝ → ℝ} (hg : ∀ d, ContDiff ℝ ∞ (g d))
    (C : ℝ) (l : List (Fin D)) (x : Fin D → ℝ) :
    ProbabilityTheory.listCoordPartial l (fun y ↦ C * ∏ d : Fin D, g d (y d)) x =
      C * ∏ d : Fin D, deriv^[l.count d] (g d) (x d) := by
  induction l generalizing x with
  | nil => simp
  | cons i t ih =>
    rw [ProbabilityTheory.listCoordPartial_cons,
      show ProbabilityTheory.listCoordPartial t (fun y ↦ C * ∏ d : Fin D, g d (y d)) =
        fun y ↦ C * ∏ d : Fin D, deriv^[t.count d] (g d) (y d) from funext ih,
      ProbabilityTheory.coordPartial_eq_deriv_update]
    let R : ℝ := C * ∏ d ∈ Finset.univ.erase i, deriv^[t.count d] (g d) (x d)
    have hfun : (fun s : ℝ ↦ C * ∏ d : Fin D,
          deriv^[t.count d] (g d) (Function.update x i s d)) =
        fun s : ℝ ↦ R * deriv^[t.count i] (g i) s := by
      ext s
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      have hrest : (∏ d ∈ Finset.univ.erase i,
            deriv^[t.count d] (g d) (Function.update x i s d)) =
          ∏ d ∈ Finset.univ.erase i, deriv^[t.count d] (g d) (x d) :=
        Finset.prod_congr rfl fun d hd ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]
      rw [hrest]; dsimp [R]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ R * deriv^[t.count i] (g i) s)
        (R * deriv (deriv^[t.count i] (g i)) (x i)) (x i) :=
      (((hg i).iterate_deriv (t.count i)).differentiable (by simp) (x i)).hasDerivAt.const_mul R
    rw [hfun, hd.deriv, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest2 : (∏ d ∈ Finset.univ.erase i, deriv^[(i :: t).count d] (g d) (x d)) =
        ∏ d ∈ Finset.univ.erase i, deriv^[t.count d] (g d) (x d) :=
      Finset.prod_congr rfl fun d hd ↦ by
        simp [(Finset.ne_of_mem_erase hd).symm]
    rw [hrest2, List.count_cons_self, Function.iterate_succ_apply']; dsimp [R]; ring

private lemma iterate_deriv_gaussian_scaled (u₀ s : ℝ) (k : ℕ) (x : ℝ) :
    deriv^[k] (fun t : ℝ ↦ Real.exp (-(((t - u₀) / s) ^ 2 / 2))) x =
      s⁻¹ ^ k * deriv^[k] (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) ((x - u₀) / s) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', funext ih, Function.iterate_succ_apply']
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - u₀) / s) s⁻¹ x := by
      simpa using ((hasDerivAt_id x).sub_const u₀).div_const s
    have hcd : ContDiff ℝ ∞ (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) :=
      Real.contDiff_exp.comp (((contDiff_id.pow 2).div_const 2).neg)
    have h2 : HasDerivAt (deriv^[k] (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))))
        (deriv (deriv^[k] (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2)))) ((x - u₀) / s))
        ((x - u₀) / s) := ((hcd.iterate_deriv k).differentiable (by simp) _).hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ s⁻¹ ^ k *
          deriv^[k] (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) ((t - u₀) / s))
        (s⁻¹ ^ k * (deriv (deriv^[k] (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))))
          ((x - u₀) / s) * s⁻¹)) x := (h2.comp x h1).const_mul (s⁻¹ ^ k)
    rw [hcomp.deriv, pow_succ]; ring

/-- Multivariate Rodrigues identity `\eqref{eq:Hermite}` via `ProbabilityTheory.multiCoordPartial`
for any `0 < TBar` and `ρ ≠ 0`. -/
theorem hermitePolyMV_eq_rodrigues (α : Fin D → ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    {TBar ρ : ℝ} (hT : 0 < TBar) (hρ : ρ ≠ 0) (v : EuclideanSpace ℝ (Fin D)) :
    hermitePolyMV α uBar TBar v =
      (-1 : ℝ) ^ (∑ d : Fin D, α d) * TBar ^ (((∑ d : Fin D, α d : ℕ) : ℝ) / 2) /
        globalMaxwellian ρ uBar TBar v *
        ProbabilityTheory.multiCoordPartial α
          (fun x : Fin D → ℝ ↦ globalMaxwellian ρ uBar TBar (WithLp.toLp 2 x)) v.ofLp := by
  let g : Fin D → ℝ → ℝ := fun d s ↦ Real.exp (-(((s - uBar d) / Real.sqrt TBar) ^ 2 / 2))
  let C : ℝ := ρ * (2 * Real.pi * TBar) ^ (-(D : ℝ) / 2)
  have hg_cd : ∀ d, ContDiff ℝ ∞ (g d) := fun d ↦ Real.contDiff_exp.comp
    ((((contDiff_id.sub contDiff_const).div_const (Real.sqrt TBar)).pow 2).div_const 2).neg
  have hfn : (fun x : Fin D → ℝ ↦ globalMaxwellian ρ uBar TBar (WithLp.toLp 2 x)) =
      fun x ↦ C * ∏ d : Fin D, g d (x d) := by
    ext x
    simp only [globalMaxwellian_apply, g, C, ← Real.exp_sum, EuclideanSpace.norm_sq_eq,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs, mul_assoc]
    suffices hsum : -(∑ d : Fin D, (x d - uBar d) ^ 2) / (2 * TBar) =
        ∑ d : Fin D, -(((x d - uBar d) / Real.sqrt TBar) ^ 2 / 2) by rw [hsum]
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [div_pow, Real.sq_sqrt hT.le]; ring
  have hpart : ProbabilityTheory.multiCoordPartial α
        (fun x : Fin D → ℝ ↦ globalMaxwellian ρ uBar TBar (WithLp.toLp 2 x)) v.ofLp =
      C * ∏ d : Fin D, ((Real.sqrt TBar)⁻¹ ^ (α d) * ((-1 : ℝ) ^ (α d) *
        aeval ((v d - uBar d) / Real.sqrt TBar) (hermite (α d)) * g d (v d))) := by
    rw [ProbabilityTheory.multiCoordPartial_def, hfn, listCoordPartial_mul_prod hg_cd]
    congr 1; refine Finset.prod_congr rfl fun d _ ↦ ?_
    rw [ProbabilityTheory.count_multiIndexList, iterate_deriv_gaussian_scaled,
      Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
  have hM_eq : globalMaxwellian ρ uBar TBar v = C * ∏ d : Fin D, g d (v d) := by
    simpa only [WithLp.toLp_ofLp] using congrFun hfn v.ofLp
  have hM_ne : globalMaxwellian ρ uBar TBar v ≠ 0 := by
    rw [hM_eq]
    exact mul_ne_zero (mul_ne_zero hρ (Real.rpow_pos_of_pos (by positivity) _).ne')
      (Finset.prod_ne_zero_iff.mpr fun d _ ↦ (Real.exp_pos _).ne')
  have hpow : TBar ^ (((∑ d : Fin D, α d : ℕ) : ℝ) / 2) *
      ∏ d : Fin D, (Real.sqrt TBar)⁻¹ ^ (α d) = 1 := by
    rw [Finset.prod_pow_eq_pow_sum, inv_pow,
      show TBar ^ (((∑ d : Fin D, α d : ℕ) : ℝ) / 2) = (Real.sqrt TBar) ^ (∑ d : Fin D, α d) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]; congr 1; ring]
    exact mul_inv_cancel₀ (pow_ne_zero _ (Real.sqrt_pos.mpr hT).ne')
  have hsign : (-1 : ℝ) ^ (∑ d : Fin D, α d) * ∏ d : Fin D, (-1 : ℝ) ^ (α d) = 1 := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hpart, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← hermitePolyMV_apply]
  calc hermitePolyMV α uBar TBar v
      = (TBar ^ (((∑ d : Fin D, α d : ℕ) : ℝ) / 2) * ∏ d : Fin D, (Real.sqrt TBar)⁻¹ ^ (α d)) *
          ((-1 : ℝ) ^ (∑ d : Fin D, α d) * ∏ d : Fin D, (-1 : ℝ) ^ (α d)) *
          ((C * ∏ d : Fin D, g d (v d)) / globalMaxwellian ρ uBar TBar v) *
          hermitePolyMV α uBar TBar v := by
        rw [hpow, hsign, ← hM_eq, div_self hM_ne, one_mul, one_mul, one_mul]
    _ = _ := by ring

end HermiteBasis

/-! ### Section 2: Multivariate Hermite Orthogonality -/

section Orthogonality

variable {D : ℕ}

/-- Integrability of `hermitePolyMV α * hermitePolyMV β * globalMaxwellian ρ` for `0 < TBar`. -/
theorem integrable_hermitePolyMV_mul_globalMaxwellian (α β : Fin D → ℕ)
    (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ} (hT : 0 < TBar) (ρ : ℝ) :
    Integrable (fun v ↦ hermitePolyMV α uBar TBar v * hermitePolyMV β uBar TBar v *
      globalMaxwellian ρ uBar TBar v) := by
  let s : ℝ := Real.sqrt TBar
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hT
  let c : ℝ := ρ * (2 * Real.pi * TBar) ^ (-(D : ℝ) / 2)
  let G : (Fin D → ℝ) → ℝ := fun x ↦
    c * ∏ d : Fin D, (aeval (x d) (hermite (α d)) * aeval (x d) (hermite (β d)) *
      Real.exp (-((x d) ^ 2 / 2)))
  have hG_int : Integrable G volume :=
    (Integrable.fintype_prod fun d ↦ by
      simpa only [map_mul] using
        TauCeti.integrable_aeval_mul_gaussian (hermite (α d) * hermite (β d))).const_mul c
  have hG_lp : Integrable (fun y : EuclideanSpace ℝ (Fin D) ↦ G y.ofLp) volume :=
    ((PiLp.volume_preserving_toLp (Fin D)).symm.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin D → ℝ)).symm.measurableEmbedding).mpr hG_int
  have hG_smul : Integrable (fun w : EuclideanSpace ℝ (Fin D) ↦ G (s⁻¹ • w).ofLp) volume :=
    hG_lp.comp_smul (inv_pos.mpr hs_pos).ne'
  have hW_int : Integrable (fun w : EuclideanSpace ℝ (Fin D) ↦
      hermitePolyMV α 0 TBar w * hermitePolyMV β 0 TBar w *
        globalMaxwellian ρ 0 TBar w) volume := by
    refine hG_smul.congr (Eventually.of_forall fun w ↦ ?_)
    have hM : globalMaxwellian ρ 0 TBar w =
        c * ∏ d : Fin D, Real.exp (-((s⁻¹ * w d) ^ 2 / 2)) := by
      simp only [globalMaxwellian_apply, sub_zero, c, ← Real.exp_sum, EuclideanSpace.norm_sq_eq,
        Real.norm_eq_abs, sq_abs]
      congr 2; rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt hT.le]; ring
    simp only [G, hermitePolyMV_apply, PiLp.zero_apply, sub_zero, div_eq_inv_mul,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hM]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
  refine (hW_int.comp_sub_right uBar).congr (Eventually.of_forall fun v ↦ ?_)
  simp [hermitePolyMV_apply, globalMaxwellian_apply]

/-- Multivariate Hermite orthogonality `\eqref{eq:orth}` against `globalMaxwellian ρ uBar TBar`
for `0 < TBar`. -/
theorem integral_hermitePolyMV_mul_hermitePolyMV_mul_globalMaxwellian (α β : Fin D → ℕ)
    (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ} (hT : 0 < TBar) (ρ : ℝ) :
    (∫ v, hermitePolyMV α uBar TBar v * hermitePolyMV β uBar TBar v *
        globalMaxwellian ρ uBar TBar v) =
      if α = β then ρ * ∏ d : Fin D, ((α d)! : ℝ) else 0 := by
  let s : ℝ := Real.sqrt TBar
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hT
  let F0 : EuclideanSpace ℝ (Fin D) → ℝ := fun w ↦
    hermitePolyMV α 0 TBar w * hermitePolyMV β 0 TBar w * globalMaxwellian ρ 0 TBar w
  have htrans : (∫ v : EuclideanSpace ℝ (Fin D), hermitePolyMV α uBar TBar v *
        hermitePolyMV β uBar TBar v * globalMaxwellian ρ uBar TBar v) =
      ∫ w : EuclideanSpace ℝ (Fin D), F0 w := by
    have heq : (fun v : EuclideanSpace ℝ (Fin D) ↦ hermitePolyMV α uBar TBar v *
          hermitePolyMV β uBar TBar v * globalMaxwellian ρ uBar TBar v) =
        fun v ↦ F0 (v - uBar) := by
      ext v; simp [F0, hermitePolyMV_apply, globalMaxwellian_apply]
    rw [heq]; exact integral_sub_right_eq_self F0 uBar
  have hsmul := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (EuclideanSpace ℝ (Fin D))) F0 s (hR := hs_pos.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
  have hdil : (∫ w : EuclideanSpace ℝ (Fin D), F0 w) =
      s ^ D * ∫ y : EuclideanSpace ℝ (Fin D), F0 (s • y) := by
    rw [hsmul, mul_inv_cancel_left₀ (pow_ne_zero D hs_pos.ne')]
  have hcongr : (fun y : EuclideanSpace ℝ (Fin D) ↦ F0 (s • y)) =
      fun y ↦ (ρ * (2 * Real.pi * TBar) ^ (-(D : ℝ) / 2)) * ∏ d : Fin D,
        (aeval (y d) (hermite (α d)) * aeval (y d) (hermite (β d)) *
          Real.exp (-((y d) ^ 2 / 2))) := by
    ext y; dsimp only [F0]
    have hM : globalMaxwellian ρ 0 TBar (s • y) =
        (ρ * (2 * Real.pi * TBar) ^ (-(D : ℝ) / 2)) *
          ∏ d : Fin D, Real.exp (-((y d) ^ 2 / 2)) := by
      simp only [globalMaxwellian_apply, sub_zero, ← Real.exp_sum, norm_smul,
        Real.norm_of_nonneg hs_pos.le, mul_pow, s, Real.sq_sqrt hT.le, EuclideanSpace.norm_sq_eq,
        Real.norm_eq_abs, sq_abs]
      congr 2; rw [neg_div, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_; field_simp [hT.ne']
    simp only [hermitePolyMV_apply, PiLp.zero_apply, sub_zero, PiLp.smul_apply, smul_eq_mul,
      show Real.sqrt TBar = s from rfl, mul_div_cancel_left₀ _ hs_pos.ne', hM,
      Finset.prod_mul_distrib]; ring
  have hpres := (PiLp.volume_preserving_toLp (Fin D)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin D → ℝ)).measurableEmbedding
    (fun y : EuclideanSpace ℝ (Fin D) ↦ ∏ d : Fin D, (aeval (y d) (hermite (α d)) *
      aeval (y d) (hermite (β d)) * Real.exp (-((y d) ^ 2 / 2))))
  have hpi : (∫ x : Fin D → ℝ, ∏ d : Fin D, (aeval (x d) (hermite (α d)) *
        aeval (x d) (hermite (β d)) * Real.exp (-((x d) ^ 2 / 2)))) =
      ∏ d : Fin D, (if α d = β d then ((α d)! : ℝ) * Real.sqrt (2 * Real.pi) else 0) := by
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun d t ↦ aeval t (hermite (α d)) * aeval t (hermite (β d)) * Real.exp (-(t ^ 2 / 2)))]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    rw [TauCeti.integral_hermite_mul_hermite_mul_gaussian]
    split_ifs with h <;> simp [h]
  rw [htrans, hdil, hcongr, integral_const_mul, ← hpres]
  change s ^ D * ((ρ * (2 * Real.pi * TBar) ^ (-(D : ℝ) / 2)) *
    ∫ x : Fin D → ℝ, ∏ d : Fin D, _) = _
  rw [hpi]
  have hpref : s ^ D * (ρ * (2 * Real.pi * TBar) ^ (-(D : ℝ) / 2)) =
      ρ * ((Real.sqrt (2 * Real.pi)) ^ D)⁻¹ := by
    have hsD : s ^ D = TBar ^ ((D : ℝ) / 2) := by
      dsimp [s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]; ring_nf
    have h2p : (Real.sqrt (2 * Real.pi)) ^ D = (2 * Real.pi) ^ ((D : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    rw [hsD, h2p, show -(D : ℝ) / 2 = -((D : ℝ) / 2) by ring,
      Real.mul_rpow (by positivity) hT.le, Real.rpow_neg (by positivity)]
    have hT0 : TBar ^ ((D : ℝ) / 2) * TBar ^ (-((D : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero]
    linear_combination ρ * ((2 * Real.pi) ^ ((D : ℝ) / 2))⁻¹ * hT0
  rw [← mul_assoc, hpref]
  by_cases hαβ : α = β
  · subst hαβ; simp only [↓reduceIte, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hsq : (Real.sqrt (2 * Real.pi)) ^ D ≠ 0 :=
      pow_ne_zero D (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsq]
  · simp only [hαβ, ↓reduceIte]
    obtain ⟨d₀, hd₀⟩ := Function.ne_iff.mp hαβ
    rw [Finset.prod_eq_zero (Finset.mem_univ d₀) (by simp [hd₀]), mul_zero]

/-- Orthonormality-style corollary of `\eqref{eq:orth}` at `ρ = 1` against `hermiteBasisFun`. -/
theorem integral_hermitePolyMV_mul_hermiteBasisFun (α β : Fin D → ℕ)
    (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ} (hT : 0 < TBar) :
    (∫ v, hermitePolyMV α uBar TBar v * hermiteBasisFun β uBar TBar v) =
      if α = β then ∏ d : Fin D, ((α d)! : ℝ) else 0 := by
  have heq : (fun v ↦ hermitePolyMV α uBar TBar v * hermiteBasisFun β uBar TBar v) =
      fun v ↦ hermitePolyMV α uBar TBar v * hermitePolyMV β uBar TBar v *
        globalMaxwellian 1 uBar TBar v := by ext v; rw [hermiteBasisFun_apply]; ring
  rw [heq, integral_hermitePolyMV_mul_hermitePolyMV_mul_globalMaxwellian α β uBar hT 1]
  split_ifs <;> simp

end Orthogonality

/-! ### Section 3: Monomial Expansion, Hermite Coefficients & Quantum Maxwellian Expansion -/

private lemma hermite_two : (Polynomial.hermite 2 : ℤ[X]) = X ^ 2 - 1 := by
  rw [hermite_succ 1, hermite_succ 0]; simp [Polynomial.derivative_X]; ring

private lemma hermite_three : (Polynomial.hermite 3 : ℤ[X]) = X ^ 3 - 3 * X := by
  rw [hermite_succ 2, hermite_two]; simp; ring

private lemma prod_factorial_single {D : ℕ} (k : Fin D) (m : ℕ) :
    (∏ d : Fin D, (((Pi.single k m : Fin D → ℕ) d)! : ℝ)) = (m ! : ℝ) := by
  rw [Finset.prod_eq_single k (fun d _ hdk ↦ by simp [Pi.single_eq_of_ne hdk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp

private lemma prod_factorial_single_add_single {D : ℕ} {d k : Fin D} (hdk : d ≠ k) (a b : ℕ) :
    (∏ j : Fin D, (((Pi.single d a + Pi.single k b : Fin D → ℕ) j)! : ℝ)) =
      (a ! : ℝ) * (b ! : ℝ) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
  have hkmem : k ∈ Finset.univ.erase d := Finset.mem_erase.mpr ⟨hdk.symm, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase d) _ hkmem]
  have hrest : (∏ j ∈ (Finset.univ.erase d).erase k,
      (((Pi.single d a + Pi.single k b : Fin D → ℕ) j)! : ℝ)) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      have hjk := (Finset.mem_erase.mp hj).1
      have hjd := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [Pi.single_eq_of_ne hjd, Pi.single_eq_of_ne hjk]
  rw [hrest, mul_one, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hdk,
    Pi.add_apply, Pi.single_eq_of_ne hdk.symm, Pi.single_eq_same, add_zero, zero_add]

private lemma hermitePolyMV_single_add_single {D : ℕ} {d k : Fin D} (hdk : d ≠ k) (a b : ℕ)
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    hermitePolyMV (Pi.single d a + Pi.single k b : Fin D → ℕ) uBar TBar v =
      aeval ((v d - uBar d) / Real.sqrt TBar) (hermite a) *
        aeval ((v k - uBar k) / Real.sqrt TBar) (hermite b) := by
  rw [hermitePolyMV_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
  have hkmem : k ∈ Finset.univ.erase d := Finset.mem_erase.mpr ⟨hdk.symm, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase d) _ hkmem]
  have hrest : (∏ j ∈ (Finset.univ.erase d).erase k, aeval ((v j - uBar j) / Real.sqrt TBar)
      (hermite ((Pi.single d a + Pi.single k b : Fin D → ℕ) j))) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      have hjk := (Finset.mem_erase.mp hj).1
      have hjd := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [Pi.single_eq_of_ne hjd, Pi.single_eq_of_ne hjk]
  rw [hrest, mul_one, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hdk,
    Pi.add_apply, Pi.single_eq_of_ne hdk.symm, Pi.single_eq_same, add_zero, zero_add]

section PolynomialExpansionAndCoefficients

variable {D : ℕ}

/-- Multi-index coordinate box `multiIndexBox α = {β : Fin D → ℕ | ∀ d, β d ≤ α d}`. -/
def multiIndexBox (α : Fin D → ℕ) : Finset (Fin D → ℕ) :=
  Fintype.piFinset fun d ↦ Finset.range (α d + 1)

/-- Definitional unfolding of `multiIndexBox`. -/
theorem multiIndexBox_def (α : Fin D → ℕ) :
    multiIndexBox α = Fintype.piFinset fun d ↦ Finset.range (α d + 1) := by rfl

/-- Membership characterization for `multiIndexBox`. -/
@[simp, grind =]
lemma mem_multiIndexBox_iff {α β : Fin D → ℕ} :
    β ∈ multiIndexBox α ↔ ∀ d : Fin D, β d ≤ α d := by
  simp only [multiIndexBox_def, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

/-- Monomial expansion coefficient
$\mathcal{C}^{[\overline{\mathbf{u}}, \overline{T}]}(\alpha, \beta)$
of $H_\alpha^{\overline{\mathbf{u}}, \overline{T}}(\mathbf{v})$ in velocity monomials
$\mathbf{v}^\beta$. -/
noncomputable def hermiteShiftCoeff (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (α β : Fin D → ℕ) : ℝ :=
  ∏ d : Fin D, (((Polynomial.hermite (α d)).map (algebraMap ℤ ℝ)).comp
    (Polynomial.C (Real.sqrt TBar)⁻¹ * (Polynomial.X - Polynomial.C (uBar d)))).coeff (β d)

/-- Definitional unfolding of `hermiteShiftCoeff`. -/
theorem hermiteShiftCoeff_def (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (α β : Fin D → ℕ) :
    hermiteShiftCoeff uBar TBar α β =
      ∏ d : Fin D, (((Polynomial.hermite (α d)).map (algebraMap ℤ ℝ)).comp
        (Polynomial.C (Real.sqrt TBar)⁻¹ *
          (Polynomial.X - Polynomial.C (uBar d)))).coeff (β d) := by rfl

/-- Pointwise evaluation of `hermiteShiftCoeff`. -/
@[simp, grind =]
lemma hermiteShiftCoeff_apply (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (α β : Fin D → ℕ) :
    hermiteShiftCoeff uBar TBar α β =
      ∏ d : Fin D, (((Polynomial.hermite (α d)).map (algebraMap ℤ ℝ)).comp
        (Polynomial.C (Real.sqrt TBar)⁻¹ *
          (Polynomial.X - Polynomial.C (uBar d)))).coeff (β d) := by rfl

/-- Exact velocity-monomial expansion `\eqref{eq:form_Hermite}`:
$H_\alpha^{\overline{\mathbf{u}}, \overline{T}}(\mathbf{v}) =
\sum_{\beta \le \alpha} \mathcal{C}^{[\overline{\mathbf{u}}, \overline{T}]}(\alpha, \beta)
\mathbf{v}^\beta$. -/
theorem hermitePolyMV_eq_sum_velocityMonomial (α : Fin D → ℕ)
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    hermitePolyMV α uBar TBar v =
      ∑ β ∈ multiIndexBox α, hermiteShiftCoeff uBar TBar α β * velocityMonomial β v := by
  let q : Fin D → ℝ[X] := fun d ↦
    Polynomial.C (Real.sqrt TBar)⁻¹ * (Polynomial.X - Polynomial.C (uBar d))
  let P : Fin D → ℝ[X] := fun d ↦
    ((Polynomial.hermite (α d)).map (algebraMap ℤ ℝ)).comp (q d)
  have h1d : ∀ d : Fin D, aeval ((v d - uBar d) / Real.sqrt TBar) (hermite (α d)) =
      ∑ j ∈ Finset.range (α d + 1), (P d).coeff j * (v d) ^ j := fun d ↦ by
    have hdeg_lin : (q d).natDegree ≤ 1 := by
      refine Polynomial.natDegree_mul_le.trans ?_; simp
    have hdeg : (P d).natDegree < α d + 1 := by
      have hm : ((Polynomial.hermite (α d)).map (algebraMap ℤ ℝ)).natDegree ≤ α d :=
        Polynomial.natDegree_map_le.trans Polynomial.natDegree_hermite.le
      have hn := Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul hm hdeg_lin)
      dsimp only [P]; omega
    have heval : (P d).eval (v d) =
        aeval ((v d - uBar d) / Real.sqrt TBar) (hermite (α d)) := by
      dsimp only [P, q]; rw [Polynomial.eval_comp, Polynomial.eval_map_algebraMap]
      congr 1; simp [div_eq_inv_mul]
    rw [← heval, Polynomial.eval_eq_sum_range' hdeg (v d)]
  rw [hermitePolyMV_apply]; simp_rw [h1d, Finset.prod_univ_sum]; rw [multiIndexBox_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [hermiteShiftCoeff_apply, velocityMonomial_def, ← Finset.prod_mul_distrib]

/-- Multi-index subset `{α : Fin D → ℕ // ∑ d, α d ≤ M}` of total order at most `M`. -/
abbrev MultiIndexBound (D M : ℕ) : Type :=
  {α : Fin D → ℕ // ∑ d : Fin D, α d ≤ M}

/-- Backing `Finset` of all multi-indices `α : Fin D → ℕ` with `∑ d, α d ≤ M`. -/
def multiIndexBoundFinset (D M : ℕ) : Finset (Fin D → ℕ) :=
  (Fintype.piFinset fun _ : Fin D ↦ Finset.range (M + 1)).filter fun α ↦ ∑ d : Fin D, α d ≤ M

/-- Definitional unfolding of `multiIndexBoundFinset`. -/
theorem multiIndexBoundFinset_def (D M : ℕ) : multiIndexBoundFinset D M =
    (Fintype.piFinset fun _ : Fin D ↦ Finset.range (M + 1)).filter
      fun α ↦ ∑ d : Fin D, α d ≤ M := by rfl

/-- Membership characterization for `multiIndexBoundFinset`. -/
@[simp, grind =]
lemma mem_multiIndexBoundFinset_iff {D M : ℕ} {α : Fin D → ℕ} :
    α ∈ multiIndexBoundFinset D M ↔ ∑ d : Fin D, α d ≤ M := by
  rw [multiIndexBoundFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun d ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hd := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ d)
  omega

/-- Scoped computable `Fintype` instance on `MultiIndexBound D M`. -/
scoped instance instFintypeMultiIndexBound (D M : ℕ) : Fintype (MultiIndexBound D M) :=
  Fintype.ofFinset (p := {α : Fin D → ℕ | ∑ d : Fin D, α d ≤ M})
    (multiIndexBoundFinset D M) fun _ ↦ mem_multiIndexBoundFinset_iff

/-- Hermite expansion coefficient `\eqref{eq:falpha}` / `\eqref{eq:Malpha}`:
$f_\alpha = (\alpha!)^{-1} \int_{\mathbb{R}^D} f(\mathbf{v})
H_\alpha^{\overline{\mathbf{u}}, \overline{T}}(\mathbf{v}) \, \mathrm{d}\mathbf{v}$. -/
noncomputable def hermiteCoeff (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (α : Fin D → ℕ) : ℝ :=
  (∏ d : Fin D, ((α d)! : ℝ))⁻¹ * ∫ v, f v * hermitePolyMV α uBar TBar v

/-- Definitional unfolding of `hermiteCoeff`. -/
theorem hermiteCoeff_def (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (α : Fin D → ℕ) : hermiteCoeff uBar TBar f α =
      (∏ d : Fin D, ((α d)! : ℝ))⁻¹ * ∫ v, f v * hermitePolyMV α uBar TBar v := by rfl

/-- Pointwise evaluation of `hermiteCoeff`. -/
@[simp, grind =]
lemma hermiteCoeff_apply (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (α : Fin D → ℕ) : hermiteCoeff uBar TBar f α =
      (∏ d : Fin D, ((α d)! : ℝ))⁻¹ * ∫ v, f v * hermitePolyMV α uBar TBar v := by rfl

/-- Truncated Hermite spectral expansion `\eqref{eq:trun-expan}` of degree `≤ M`. -/
noncomputable def hermiteTruncExpansion (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (M : ℕ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ α : {α : Fin D → ℕ // ∑ d, α d ≤ M},
    hermiteCoeff uBar TBar f α.1 * hermiteBasisFun α.1 uBar TBar v

/-- Definitional unfolding of `hermiteTruncExpansion`. -/
theorem hermiteTruncExpansion_def (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (M : ℕ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) : hermiteTruncExpansion uBar TBar M f = fun v ↦
      ∑ α : {α : Fin D → ℕ // ∑ d, α d ≤ M},
        hermiteCoeff uBar TBar f α.1 * hermiteBasisFun α.1 uBar TBar v := by rfl

/-- Pointwise evaluation of `hermiteTruncExpansion`. -/
@[simp, grind =]
lemma hermiteTruncExpansion_apply (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (M : ℕ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    hermiteTruncExpansion uBar TBar M f v =
      ∑ α : {α : Fin D → ℕ // ∑ d, α d ≤ M},
        hermiteCoeff uBar TBar f α.1 * hermiteBasisFun α.1 uBar TBar v := by rfl

/-- Orthogonality projection property of `hermiteTruncExpansion`: for `0 < TBar`, the `β`-th
Hermite coefficient of `hermiteTruncExpansion uBar TBar M f` agrees with
`hermiteCoeff uBar TBar f β` when `|β| ≤ M` and vanishes otherwise. -/
theorem hermiteCoeff_hermiteTruncExpansion (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ}
    (hT : 0 < TBar) (M : ℕ) (f : EuclideanSpace ℝ (Fin D) → ℝ) (β : Fin D → ℕ) :
    hermiteCoeff uBar TBar (hermiteTruncExpansion uBar TBar M f) β =
      if ∑ d : Fin D, β d ≤ M then hermiteCoeff uBar TBar f β else 0 := by
  have hcongr : (fun v ↦ hermiteTruncExpansion uBar TBar M f v * hermitePolyMV β uBar TBar v) =
      fun v ↦ ∑ α : MultiIndexBound D M, hermiteCoeff uBar TBar f α.1 *
        (hermitePolyMV β uBar TBar v * hermiteBasisFun α.1 uBar TBar v) := by
    ext v; rw [hermiteTruncExpansion_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hint : ∀ α : MultiIndexBound D M, Integrable (fun v ↦ hermiteCoeff uBar TBar f α.1 *
      (hermitePolyMV β uBar TBar v * hermiteBasisFun α.1 uBar TBar v)) := fun α ↦ by
    have hmul : (fun v ↦ hermitePolyMV β uBar TBar v * hermiteBasisFun α.1 uBar TBar v) =
        fun v ↦ hermitePolyMV β uBar TBar v * hermitePolyMV α.1 uBar TBar v *
          globalMaxwellian 1 uBar TBar v := by
      ext v; rw [hermiteBasisFun_apply]; ring
    exact ((integrable_hermitePolyMV_mul_globalMaxwellian β α.1 uBar hT 1).congr
      (Eventually.of_forall fun v ↦ congrFun hmul.symm v)).const_mul _
  rw [hermiteCoeff_apply, hcongr, integral_finsetSum Finset.univ fun α _ ↦ hint α]
  simp_rw [integral_const_mul, integral_hermitePolyMV_mul_hermiteBasisFun β _ uBar hT]
  have hfac : (∏ d : Fin D, ((β d)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun d _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  by_cases hβ : ∑ d : Fin D, β d ≤ M
  · simp only [hβ, ↓reduceIte]
    let b : MultiIndexBound D M := ⟨β, hβ⟩
    rw [Finset.sum_eq_single b
      (fun α _ hne ↦ by simp [show β ≠ α.1 from fun h ↦ hne (Subtype.ext h.symm)])
      (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    simp only [b, ↓reduceIte]; field_simp [hfac]
  · simp only [hβ, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    · simp
    · intro α _; simp [show β ≠ α.1 from fun h ↦ hβ (h ▸ α.2)]

/-- Repaired general-velocity quantum Maxwellian Hermite expansion `\eqref{eq:M_q_q}` including
the `(α!)⁻¹` prefactor before centering at `u = 0`:
$\mathcal{M}_{q,\alpha} = (\alpha!)^{-1} \sum_{\beta \le \alpha}
\mathcal{C}^{[\overline{\mathbf{u}}, \overline{T}]}(\alpha, \beta) \mathcal{M}_\beta$. -/
theorem hermiteCoeff_quantumMaxwellian_eq_sum_monomialMoment {z T θ₀ : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hθz : 0 < z⁻¹ + θ₀)
    (u uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (α : Fin D → ℕ) :
    hermiteCoeff uBar TBar (quantumMaxwellian z u T θ₀) α =
      (∏ d : Fin D, ((α d)! : ℝ))⁻¹ * ∑ β ∈ multiIndexBox α,
        hermiteShiftCoeff uBar TBar α β * maxwellianMonomialMoment z u T θ₀ β := by
  rw [hermiteCoeff_apply]; congr 1
  have hexp : (fun v ↦ quantumMaxwellian z u T θ₀ v * hermitePolyMV α uBar TBar v) =
      fun v ↦ ∑ β ∈ multiIndexBox α, hermiteShiftCoeff uBar TBar α β *
        (quantumMaxwellian z u T θ₀ v * velocityMonomial β v) := by
    ext v; rw [hermitePolyMV_eq_sum_velocityMonomial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun β _ ↦
    (integrable_quantumMaxwellian_mul_velocityMonomial hz hT hθz u β).const_mul _]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [integral_const_mul, maxwellianMonomialMoment_def]

/-- Repaired centered quantum Maxwellian Hermite expansion `\eqref{eq:M_q_q}` including the
`(α!)⁻¹` prefactor after shifting to `u = 0`:
$\mathcal{M}_{q,\alpha} = (\alpha!)^{-1} \sum_{\beta \le \alpha}
\mathcal{C}^{[\overline{\mathbf{u}} - \mathbf{u}, \overline{T}]}(\alpha, \beta)
\mathcal{M}_\beta(\mathbf{u}=\mathbf{0})$. -/
theorem hermiteCoeff_quantumMaxwellian {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hθz : 0 < z⁻¹ + θ₀) (u uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (α : Fin D → ℕ) :
    hermiteCoeff uBar TBar (quantumMaxwellian z u T θ₀) α =
      (∏ d : Fin D, ((α d)! : ℝ))⁻¹ * ∑ β ∈ multiIndexBox α,
        hermiteShiftCoeff (uBar - u) TBar α β * maxwellianMonomialMoment z 0 T θ₀ β := by
  rw [hermiteCoeff_apply]; congr 1
  let G : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun w ↦ quantumMaxwellian z 0 T θ₀ w * hermitePolyMV α (uBar - u) TBar w
  have hshift : (fun v ↦ quantumMaxwellian z u T θ₀ v * hermitePolyMV α uBar TBar v) =
      fun v ↦ G (v - u) := by
    ext v; dsimp only [G]
    rw [quantumMaxwellian_def, quantumMaxwellian_def, sub_zero, hermitePolyMV_sub α uBar u]
  rw [hshift, integral_sub_right_eq_self G u]
  have hexp : G = fun w ↦ ∑ β ∈ multiIndexBox α, hermiteShiftCoeff (uBar - u) TBar α β *
        (quantumMaxwellian z 0 T θ₀ w * velocityMonomial β w) := by
    ext w; dsimp only [G]; rw [hermitePolyMV_eq_sum_velocityMonomial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun β _ ↦
    (integrable_quantumMaxwellian_mul_velocityMonomial hz hT hθz 0 β).const_mul _]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [integral_const_mul, maxwellianMonomialMoment_def]

/-- Erratum counterexample for `\eqref{eq:M_q_q}` (`article_model.tex:223`): the paper omits
`(α!)⁻¹`. At `D = 1`, `α = fun _ ↦ 2`, `uBar = 0`, `TBar = 1`, `u = 0`, `θ₀ = 0`, `ρ = 1`,
`T = 2`, `hermiteCoeff` equals `1 / 2` whereas the unscaled sum equals `1`. -/
theorem hermiteCoeff_quantumMaxwellian_ne_unscaled_sum :
    let u0 : EuclideanSpace ℝ (Fin 1) := 0
    let α : Fin 1 → ℕ := fun _ ↦ 2
    let z : ℝ := 1 * (2 * Real.pi * 2) ^ (-(1 : ℝ) / 2)
    0 < z ∧ 0 < z⁻¹ + 0 ∧
      hermiteCoeff u0 1 (quantumMaxwellian z u0 2 0) α = 1 / 2 ∧
      (∑ β ∈ multiIndexBox α, hermiteShiftCoeff (u0 - u0) 1 α β *
        maxwellianMonomialMoment z (0 : EuclideanSpace ℝ (Fin 1)) 2 0 β) = 1 ∧
      hermiteCoeff u0 1 (quantumMaxwellian z u0 2 0) α ≠
        ∑ β ∈ multiIndexBox α, hermiteShiftCoeff (u0 - u0) 1 α β *
          maxwellianMonomialMoment z (0 : EuclideanSpace ℝ (Fin 1)) 2 0 β := by
  intro u0 α z
  have hz : 0 < z := by dsimp [z]; positivity
  have hθz : 0 < z⁻¹ + 0 := by positivity
  have hbox : multiIndexBox α = (Finset.range 3).image (fun k (_ : Fin 1) ↦ k) := by
    ext β; rw [mem_multiIndexBox_iff, Finset.mem_image]
    refine ⟨fun h ↦ ⟨β 0, Finset.mem_range.mpr (by have := h 0; dsimp [α] at this; omega),
      funext fun d ↦ by rw [Fin.eq_zero d]⟩, ?_⟩
    rintro ⟨k, hk, rfl⟩ d; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc_eq : ∀ k : ℕ, hermiteShiftCoeff (u0 - u0) 1 α (fun _ ↦ k) =
      ((X : ℝ[X]) ^ 2 - 1).coeff k := fun k ↦ by
    rw [hermiteShiftCoeff_apply, Fin.prod_univ_one]
    simp only [u0, sub_self, PiLp.zero_apply, Real.sqrt_one, inv_one, map_one, map_zero,
      sub_zero, one_mul, comp_X, α, hermite_two]
    simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have hp_sqrt : Real.pi ^ (1 / 2 : ℝ) * (2 * 2 : ℝ) ^ (1 / 2 : ℝ) =
      (2 * Real.pi * 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow Real.pi_pos.le (by positivity : (0 : ℝ) ≤ 2 * 2),
      show Real.pi * (2 * 2 : ℝ) = 2 * Real.pi * 2 by ring]
  have hpos : 0 < 2 * Real.pi * 2 := by positivity
  have hm0 : maxwellianMonomialMoment z (0 : EuclideanSpace ℝ (Fin 1)) 2 0 (fun _ ↦ 0) = 1 := by
    have hm := maxwellianMonomialMoment_zero_theta (D := 1) (ρ := 1) (T := 2)
      (α := 0) one_pos two_pos (fun _ ↦ Even.zero)
    rw [multiHalfGamma_zero] at hm
    push_cast at hm
    change maxwellianMonomialMoment z (0 : EuclideanSpace ℝ (Fin 1)) 2 0 (fun _ ↦ 0) = _ at hm
    rw [hm]
    simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, zero_add]
    rw [show (1 : ℝ) * (2 * Real.pi * 2) ^ (-1 / 2 : ℝ) = (2 * Real.pi * 2) ^ (-(1 : ℝ) / 2) by
        ring, hp_sqrt, ← Real.rpow_add hpos]; norm_num
  have hm1 : maxwellianMonomialMoment z (0 : EuclideanSpace ℝ (Fin 1)) 2 0 (fun _ ↦ 1) = 0 :=
    maxwellianMonomialMoment_zero_of_odd z 2 0 ⟨0, odd_one⟩
  have hm2 : maxwellianMonomialMoment z (0 : EuclideanSpace ℝ (Fin 1)) 2 0 (fun _ ↦ 2) = 2 := by
    have h2 : (fun _ : Fin 1 ↦ 2) = (Pi.single (0 : Fin 1) 2 : Fin 1 → ℕ) := funext fun d ↦ by
      rw [Fin.eq_zero d, Pi.single_eq_same]
    have hm := maxwellianMonomialMoment_zero_theta (D := 1) (ρ := 1) (T := 2)
      (α := (Pi.single (0 : Fin 1) 2 : Fin 1 → ℕ)) one_pos two_pos (fun d ↦ by
        rw [Fin.eq_zero d, Pi.single_eq_same]; exact ⟨1, rfl⟩)
    rw [multiHalfGamma_single_two, ← h2] at hm
    push_cast at hm
    change maxwellianMonomialMoment z (0 : EuclideanSpace ℝ (Fin 1)) 2 0 (fun _ ↦ 2) = _ at hm
    rw [hm, Fin.sum_univ_one]
    have hpow : (2 * 2 : ℝ) ^ ((2 + 1 : ℝ) / 2) = 4 * (2 * 2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (2 + 1 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one]; ring
    rw [hpow,
      show (1 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ) * (4 * (2 * 2 : ℝ) ^ (1 / 2 : ℝ)) *
          (1 * (2 * Real.pi * 2) ^ (-1 / 2 : ℝ)) =
        2 * ((Real.pi ^ (1 / 2 : ℝ) * (2 * 2 : ℝ) ^ (1 / 2 : ℝ)) *
          (2 * Real.pi * 2) ^ (-(1 : ℝ) / 2)) by ring,
      hp_sqrt, ← Real.rpow_add hpos]
    norm_num
  have hsum_val : (∑ β ∈ multiIndexBox α, hermiteShiftCoeff (u0 - u0) 1 α β *
      maxwellianMonomialMoment z (0 : EuclideanSpace ℝ (Fin 1)) 2 0 β) = 1 := by
    rw [hbox, Finset.sum_image fun a _ b _ h ↦ congrFun h 0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc_eq, hm0, hm1, hm2]
    norm_num [coeff_sub, coeff_X_pow, coeff_one]
  have hcoeff_val : hermiteCoeff u0 1 (quantumMaxwellian z u0 2 0) α = 1 / 2 := by
    rw [hermiteCoeff_quantumMaxwellian hz two_pos hθz u0 u0 1 α, hsum_val, mul_one,
      Fin.prod_univ_one]
    norm_num [α, Nat.factorial]
  refine ⟨hz, hθz, hcoeff_val, hsum_val, ?_⟩
  rw [hcoeff_val, hsum_val]; norm_num

end PolynomialExpansionAndCoefficients

/-! ### Section 4: Macroscopic Recovery (`\eqref{eq:exp-macro}`) and Errata -/

section MacroscopicRecovery

variable {D : ℕ}

private lemma integrable_coord_mul_of_sq {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : Integrable f) (hfv2 : ∀ d : Fin D, Integrable (fun v ↦ (v d) ^ 2 * f v))
    (k l : Fin D) : Integrable (fun v ↦ v k * v l * f v) := by
  have hdom := ((hfv2 k).norm.add (hfv2 l).norm).const_mul (1 / 2 : ℝ)
  have hmeas : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin D) ↦ v k * v l * f v) volume :=
    ((EuclideanSpace.proj k).continuous.mul
      (EuclideanSpace.proj l).continuous).aestronglyMeasurable.mul hf.aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h2 : |v k| * |v l| ≤ ((v k) ^ 2 + (v l) ^ 2) / 2 := by
    have hsq := two_mul_le_add_sq |v k| |v l|; rw [sq_abs, sq_abs] at hsq; linarith
  have hle : |v k| * |v l| * |f v| ≤ 1 / 2 * ((v k) ^ 2 * |f v| + (v l) ^ 2 * |f v|) := by
    linarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg (f v))]
  simpa only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (v k)),
    abs_of_nonneg (sq_nonneg (v l))] using hle

private lemma integrable_sub_coord {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : Integrable f) (hfv : ∀ d : Fin D, Integrable (fun v ↦ v d * f v))
    (u : EuclideanSpace ℝ (Fin D)) (d : Fin D) :
    Integrable (fun v ↦ (v d - u d) * f v) :=
  ((hfv d).sub (hf.const_mul (u d))).congr (Eventually.of_forall fun v ↦ by dsimp; ring)

private lemma integrable_smul_of_coord {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hfv : ∀ d : Fin D, Integrable (fun v ↦ v d * f v)) : Integrable (fun v ↦ f v • v) := by
  have heq : (fun v : EuclideanSpace ℝ (Fin D) ↦ f v • v) =
      fun v ↦ ∑ d : Fin D, (v d * f v) • EuclideanSpace.single d (1 : ℝ) := by
    ext v k
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    rw [Finset.sum_eq_single k (fun d _ hdk ↦ by simp [hdk.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [mul_comm]
  rw [heq]; exact integrable_finsetSum Finset.univ fun d _ ↦ (hfv d).smul_const _

private lemma integral_smul_coord_eq {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hfv : ∀ d : Fin D, Integrable (fun v ↦ v d * f v)) (k : Fin D) :
    (∫ v, f v • v) k = ∫ v, v k * f v := by
  have hc := (EuclideanSpace.proj k).integral_comp_comm (integrable_smul_of_coord hfv)
  have hproj : ∀ w : EuclideanSpace ℝ (Fin D), EuclideanSpace.proj k w = w k := fun _ ↦ rfl
  simp_rw [hproj, PiLp.smul_apply, smul_eq_mul, mul_comm (f _)] at hc
  exact hc.symm

private lemma integrable_norm_sub_sq_mul {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : Integrable f) (hfv : ∀ d : Fin D, Integrable (fun v ↦ v d * f v))
    (hfv2 : ∀ d : Fin D, Integrable (fun v ↦ (v d) ^ 2 * f v))
    (u : EuclideanSpace ℝ (Fin D)) : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v) := by
  have heq : (fun v : EuclideanSpace ℝ (Fin D) ↦ ‖v - u‖ ^ 2 * f v) =
      fun v ↦ ∑ d : Fin D, ((v d) ^ 2 * f v - 2 * u d * (v d * f v) + (u d) ^ 2 * f v) := by
    ext v; rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun d _ ↦
    ((hfv2 d).sub ((hfv d).const_mul _)).add (hf.const_mul _)

private lemma integral_sub_coord_mul_eq_zero {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ : macroDensity f ≠ 0) (hf : Integrable f)
    (hfv : ∀ d : Fin D, Integrable (fun v ↦ v d * f v)) (d : Fin D) :
    (∫ v, (v d - macroVelocity f d) * f v) = 0 := by
  have hsub : (fun v ↦ (v d - macroVelocity f d) * f v) =
      fun v ↦ v d * f v - macroVelocity f d * f v := by ext v; ring
  rw [hsub, integral_sub (hfv d) (hf.const_mul _), integral_const_mul, ← macroDensity_def f,
    ← integral_smul_coord_eq hfv d, macroVelocity_def, PiLp.smul_apply, smul_eq_mul]
  field_simp [hρ]; ring

private lemma integrable_coord_sub_prod {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : Integrable f) (hfv : ∀ d : Fin D, Integrable (fun v ↦ v d * f v))
    (hfv2 : ∀ d : Fin D, Integrable (fun v ↦ (v d) ^ 2 * f v))
    (u : EuclideanSpace ℝ (Fin D)) (k l : Fin D) :
    Integrable (fun v ↦ (v k - u k) * (v l - u l) * f v) := by
  have heq : (fun v ↦ (v k - u k) * (v l - u l) * f v) =
      fun v ↦ v k * v l * f v - u k * (v l * f v) - u l * (v k * f v) + u k * u l * f v := by
    ext v; ring
  rw [heq]
  exact (((integrable_coord_mul_of_sq hf hfv2 k l).sub ((hfv l).const_mul _)).sub
    ((hfv k).const_mul _)).add (hf.const_mul _)

private lemma integral_shift_coord_mul {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ : macroDensity f ≠ 0) (hf : Integrable f)
    (hfv : ∀ d : Fin D, Integrable (fun v ↦ v d * f v))
    (hfv2 : ∀ d : Fin D, Integrable (fun v ↦ (v d) ^ 2 * f v))
    (uBar : EuclideanSpace ℝ (Fin D)) (k l : Fin D) :
    (∫ v, (v k - uBar k) * (v l - uBar l) * f v) =
      (∫ v, (v k - macroVelocity f k) * (v l - macroVelocity f l) * f v) +
        macroDensity f * (uBar k - macroVelocity f k) * (uBar l - macroVelocity f l) := by
  let u := macroVelocity f
  let a : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ (v k - u k) * (v l - u l) * f v
  let b : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ (uBar l - u l) * ((v k - u k) * f v)
  let c : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ (uBar k - u k) * ((v l - u l) * f v)
  let e : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ ((uBar k - u k) * (uBar l - u l)) * f v
  have ha : Integrable a := integrable_coord_sub_prod hf hfv hfv2 u k l
  have hb : Integrable b := (integrable_sub_coord hf hfv u k).const_mul (uBar l - u l)
  have hc : Integrable c := (integrable_sub_coord hf hfv u l).const_mul (uBar k - u k)
  have he : Integrable e := hf.const_mul ((uBar k - u k) * (uBar l - u l))
  have hab : Integrable (fun v ↦ a v - b v) := ha.sub hb
  have habc : Integrable (fun v ↦ a v - b v - c v) := hab.sub hc
  have heq : (fun v ↦ (v k - uBar k) * (v l - uBar l) * f v) =
      fun v ↦ a v - b v - c v + e v := by
    ext v; dsimp [a, b, c, e]; ring
  rw [heq, integral_add habc he, integral_sub hab hc, integral_sub ha hb]
  dsimp [a, b, c, e]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub_coord_mul_eq_zero hρ hf hfv k, integral_sub_coord_mul_eq_zero hρ hf hfv l,
    ← macroDensity_def f]
  ring

private lemma tbar_mul_hermiteCoeff_single_two (uBar : EuclideanSpace ℝ (Fin D))
    {TBar : ℝ} (hT : 0 < TBar) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Integrable f)
    (hfv : ∀ d : Fin D, Integrable (fun v ↦ v d * f v))
    (hfv2 : ∀ d : Fin D, Integrable (fun v ↦ (v d) ^ 2 * f v)) (k : Fin D) :
    TBar * hermiteCoeff uBar TBar f (Pi.single k 2 : Fin D → ℕ) =
      (1 / 2 : ℝ) * ((∫ v, (v k - uBar k) * (v k - uBar k) * f v) - TBar * macroDensity f) := by
  have hhe : ∀ v : EuclideanSpace ℝ (Fin D),
      TBar * ((2 : ℝ)⁻¹ * (f v * hermitePolyMV (Pi.single k 2 : Fin D → ℕ) uBar TBar v)) =
        (1 / 2 : ℝ) * ((v k - uBar k) * (v k - uBar k) * f v - TBar * f v) := fun v ↦ by
    rw [hermitePolyMV_single, hermite_two]
    simp only [map_sub, map_pow, map_one, aeval_X, div_pow, Real.sq_sqrt hT.le]
    field_simp [hT.ne']
  rw [hermiteCoeff_apply, prod_factorial_single, show (2 ! : ℝ) = 2 by norm_num [Nat.factorial],
    ← integral_const_mul, ← integral_const_mul]
  simp_rw [hhe, integral_const_mul]
  rw [integral_sub (integrable_coord_sub_prod hf hfv hfv2 uBar k k) (hf.const_mul TBar),
    integral_const_mul, ← macroDensity_def f]

/-- Macroscopic density recovery `\eqref{eq:exp-macro}`: $\rho = f_{\mathbf{0}}$. -/
theorem macroDensity_eq_hermiteCoeff_zero (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    macroDensity f = hermiteCoeff uBar TBar f 0 := by
  simp [macroDensity_def, hermiteCoeff_apply]

/-- Macroscopic velocity recovery `\eqref{eq:exp-macro}`:
$u_k = \overline{u}_k + \frac{\sqrt{\overline{T}}}{\rho} f_{e_k}$. -/
theorem macroVelocity_eq_hermiteCoeff {uBar : EuclideanSpace ℝ (Fin D)} {TBar : ℝ}
    (hT : 0 < TBar) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hρ : macroDensity f ≠ 0)
    (hf : Integrable f) (hfv : ∀ d : Fin D, Integrable (fun v ↦ v d * f v)) (k : Fin D) :
    macroVelocity f k =
      uBar k + (Real.sqrt TBar / macroDensity f) *
        hermiteCoeff uBar TBar f (Pi.single k 1 : Fin D → ℕ) := by
  have hhe : ∀ v : EuclideanSpace ℝ (Fin D),
      f v * hermitePolyMV (Pi.single k 1 : Fin D → ℕ) uBar TBar v =
        (Real.sqrt TBar)⁻¹ * (v k * f v - uBar k * f v) := fun v ↦ by
    rw [hermitePolyMV_single]; simp [div_eq_inv_mul]; ring
  rw [hermiteCoeff_apply, prod_factorial_single, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  simp_rw [hhe]
  rw [integral_const_mul, integral_sub (hfv k) (hf.const_mul _), integral_const_mul,
    ← macroDensity_def f, ← integral_smul_coord_eq hfv k, macroVelocity_def, PiLp.smul_apply,
    smul_eq_mul]
  have hs : Real.sqrt TBar ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  field_simp [hρ, hs]; ring

/-- Repaired macroscopic internal energy `\eqref{eq:exp-macro}`:
$e_0 = \frac{\overline{T}}{\rho} \sum_{k=1}^D f_{2 e_k} + \frac{D}{2} \overline{T} -
\frac{1}{2} \lVert \mathbf{u} - \overline{\mathbf{u}} \rVert^2$. -/
theorem macroInternalEnergy_eq_hermiteCoeff {uBar : EuclideanSpace ℝ (Fin D)} {TBar : ℝ}
    (hT : 0 < TBar) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hρ : macroDensity f ≠ 0)
    (hf : Integrable f) (hfv : ∀ d : Fin D, Integrable (fun v ↦ v d * f v))
    (hfv2 : ∀ d : Fin D, Integrable (fun v ↦ (v d) ^ 2 * f v)) :
    macroInternalEnergy f =
      (TBar / macroDensity f) *
        ∑ k : Fin D, hermiteCoeff uBar TBar f (Pi.single k 2 : Fin D → ℕ) +
        ((D : ℝ) / 2) * TBar - (1 / 2 : ℝ) * ‖macroVelocity f - uBar‖ ^ 2 := by
  have hc2 : ∀ k : Fin D, TBar * hermiteCoeff uBar TBar f (Pi.single k 2 : Fin D → ℕ) =
      (1 / 2 : ℝ) * ((∫ v, (v k - macroVelocity f k) ^ 2 * f v) +
        macroDensity f * (uBar k - macroVelocity f k) ^ 2 - TBar * macroDensity f) := fun k ↦ by
    rw [tbar_mul_hermiteCoeff_single_two uBar hT hf hfv hfv2 k,
      integral_shift_coord_mul hρ hf hfv hfv2 uBar k k]
    simp only [sq]; ring
  rw [show (TBar / macroDensity f) *
        ∑ k : Fin D, hermiteCoeff uBar TBar f (Pi.single k 2 : Fin D → ℕ) =
      (macroDensity f)⁻¹ *
        ∑ k : Fin D, (TBar * hermiteCoeff uBar TBar f (Pi.single k 2 : Fin D → ℕ)) by
      rw [← Finset.mul_sum]; ring]
  simp_rw [hc2, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_v : (∑ k : Fin D, ∫ v, (v k - macroVelocity f k) ^ 2 * f v) =
      ∫ v, ‖v - macroVelocity f‖ ^ 2 * f v := by
    rw [← integral_finsetSum Finset.univ fun k _ ↦ by
      simpa only [sq] using integrable_coord_sub_prod hf hfv hfv2 (macroVelocity f) k k]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hsum_u : (∑ k : Fin D, macroDensity f * (uBar k - macroVelocity f k) ^ 2) =
      macroDensity f * ‖macroVelocity f - uBar‖ ^ 2 := by
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]; ring
  rw [hsum_v, hsum_u, macroInternalEnergy_def]; field_simp [hρ]; ring

/-- Counterexample for `\eqref{eq:exp-macro}` (`article_model.tex:61`): the paper's `-(1/(2ρ))`
factor fails whenever `ρ ≠ 1` and `u ≠ ū`, e.g. `D = 1`, `f = globalMaxwellian 2 u 1`,
`u = EuclideanSpace.single 0 1`, `uBar = 0`, `TBar = 1`. -/
theorem macroInternalEnergy_paper_erratum_counterexample :
    let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let uBar : EuclideanSpace ℝ (Fin 1) := 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := globalMaxwellian 2 u 1
    macroDensity f = 2 ∧ macroVelocity f = u ∧ u ≠ uBar ∧
      macroInternalEnergy f ≠
        (1 / macroDensity f) *
          ∑ k : Fin 1, hermiteCoeff uBar 1 f (Pi.single k 2 : Fin 1 → ℕ) +
          ((1 : ℝ) / 2) * 1 - (1 / (2 * macroDensity f)) * ‖macroVelocity f - uBar‖ ^ 2 := by
  intro u uBar f
  have hf_eq : f = quantumMaxwellian (2 * (2 * Real.pi * 1) ^ (-(1 : ℝ) / 2)) u 1 0 := by
    ext v; simpa [f] using (quantumMaxwellian_zero_eq_globalMaxwellian 2 u 1 v).symm
  have hρ : macroDensity f = 2 := by
    have ho := integral_hermitePolyMV_mul_hermitePolyMV_mul_globalMaxwellian
      (0 : Fin 1 → ℕ) 0 u one_pos 2
    simpa [macroDensity_def, hermitePolyMV_zero, f] using ho
  have hz : 0 < 2 * (2 * Real.pi * 1) ^ (-(1 : ℝ) / 2) := by positivity
  have hu : macroVelocity f = u := by
    rw [hf_eq]; exact macroVelocity_quantumMaxwellian hz one_pos (by positivity) u
  have hune : u ≠ uBar := fun h ↦ by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h; simp [u, uBar] at h0
  have hint_m : ∀ α : Fin 1 → ℕ, Integrable (fun v ↦ f v * velocityMonomial α v) := fun α ↦ by
    rw [hf_eq]
    exact integrable_quantumMaxwellian_mul_velocityMonomial hz one_pos (by positivity) u α
  have hf_int : Integrable f := by simpa using hint_m 0
  have hfv : ∀ d : Fin 1, Integrable (fun v ↦ v d * f v) := fun d ↦ by
    simpa [mul_comm] using hint_m (Pi.single d 1 : Fin 1 → ℕ)
  have hfv2 : ∀ d : Fin 1, Integrable (fun v ↦ (v d) ^ 2 * f v) := fun d ↦ by
    simpa [mul_comm] using hint_m (Pi.single d 2 : Fin 1 → ℕ)
  have hrep := macroInternalEnergy_eq_hermiteCoeff (uBar := uBar) one_pos (by linarith)
    hf_int hfv hfv2
  have hnorm : ‖macroVelocity f - uBar‖ ^ 2 = 1 := by rw [hu]; simp [u, uBar]
  refine ⟨hρ, hu, hune, fun heq ↦ ?_⟩
  rw [hrep, hρ, hnorm] at heq; linarith

private lemma tbar_mul_hermiteCoeff_single_add_single (uBar : EuclideanSpace ℝ (Fin D))
    {TBar : ℝ} (hT : 0 < TBar) (f : EuclideanSpace ℝ (Fin D) → ℝ) {d k : Fin D} (hdk : d ≠ k) :
    TBar * hermiteCoeff uBar TBar f ((Pi.single d 1 : Fin D → ℕ) + Pi.single k 1) =
      ∫ v, (v d - uBar d) * (v k - uBar k) * f v := by
  have hhe : ∀ v : EuclideanSpace ℝ (Fin D),
      TBar * (f v * hermitePolyMV ((Pi.single d 1 : Fin D → ℕ) + Pi.single k 1) uBar TBar v) =
        (v d - uBar d) * (v k - uBar k) * f v := fun v ↦ by
    rw [hermitePolyMV_single_add_single hdk]
    simp only [hermite_one, aeval_X, div_mul_div_comm, Real.mul_self_sqrt hT.le]
    field_simp [hT.ne']
  rw [hermiteCoeff_apply, prod_factorial_single_add_single hdk, Nat.factorial_one,
    Nat.cast_one, mul_one, inv_one, one_mul, ← integral_const_mul]
  congr 1; ext v; exact hhe v

/-- Repaired deviatoric stress tensor `\eqref{eq:exp-macro}` (`\theta = (2 / 3) e_0`):
$\mathbb{P}_{kl} = (1 + \delta_{kl}) \overline{T} f_{e_k + e_l} +
\delta_{kl} \rho (\overline{T} - \frac{2}{3} e_0) -
\rho (\overline{u}_k - u_k)(\overline{u}_l - u_l)$. -/
theorem macroStressTensor_eq_hermiteCoeff {uBar : EuclideanSpace ℝ (Fin D)} {TBar : ℝ}
    (hT : 0 < TBar) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hρ : macroDensity f ≠ 0)
    (hf : Integrable f) (hfv : ∀ d : Fin D, Integrable (fun v ↦ v d * f v))
    (hfv2 : ∀ d : Fin D, Integrable (fun v ↦ (v d) ^ 2 * f v)) (k l : Fin D) :
    macroStressTensor f k l =
      (if k = l then 2 else 1) * TBar *
        hermiteCoeff uBar TBar f ((Pi.single k 1 : Fin D → ℕ) + Pi.single l 1) +
        (if k = l then 1 else 0) * macroDensity f * (TBar - (2 / 3 : ℝ) * macroInternalEnergy f) -
        macroDensity f * (uBar k - macroVelocity f k) * (uBar l - macroVelocity f l) := by
  have hsplit_P : macroStressTensor f k l =
      (∫ v, (v k - macroVelocity f k) * (v l - macroVelocity f l) * f v) -
        (if k = l then 1 else 0) * ((2 / 3 : ℝ) * macroDensity f * macroInternalEnergy f) := by
    have heq : (fun v ↦ ((v k - macroVelocity f k) * (v l - macroVelocity f l) -
          (1 / 3 : ℝ) * ‖v - macroVelocity f‖ ^ 2 * (if k = l then 1 else 0)) * f v) =
        fun v ↦ (v k - macroVelocity f k) * (v l - macroVelocity f l) * f v -
          ((1 / 3 : ℝ) * (if k = l then 1 else 0)) * (‖v - macroVelocity f‖ ^ 2 * f v) := by
      ext v; ring
    rw [macroStressTensor_apply, heq, integral_sub
      (integrable_coord_sub_prod hf hfv hfv2 (macroVelocity f) k l)
      ((integrable_norm_sub_sq_mul hf hfv hfv2 (macroVelocity f)).const_mul _),
      integral_const_mul, macroInternalEnergy_def]
    field_simp [hρ]
  rw [hsplit_P]
  by_cases hkl : k = l
  · subst hkl
    have hidx : (Pi.single k 1 : Fin D → ℕ) + Pi.single k 1 = Pi.single k 2 := by
      ext d; by_cases hd : d = k <;> simp [hd]
    rw [show (if k = k then (2 : ℝ) else 1) * TBar *
          hermiteCoeff uBar TBar f ((Pi.single k 1 : Fin D → ℕ) + Pi.single k 1) =
        2 * (TBar * hermiteCoeff uBar TBar f (Pi.single k 2 : Fin D → ℕ)) by simp [hidx]; ring,
      tbar_mul_hermiteCoeff_single_two uBar hT hf hfv hfv2 k,
      integral_shift_coord_mul hρ hf hfv hfv2 uBar k k]
    simp only [↓reduceIte, one_mul]; ring
  · rw [show (if k = l then (2 : ℝ) else 1) * TBar *
          hermiteCoeff uBar TBar f ((Pi.single k 1 : Fin D → ℕ) + Pi.single l 1) =
        TBar * hermiteCoeff uBar TBar f ((Pi.single k 1 : Fin D → ℕ) + Pi.single l 1) by
        simp [hkl],
      tbar_mul_hermiteCoeff_single_add_single uBar hT f hkl,
      integral_shift_coord_mul hρ hf hfv hfv2 uBar k l]
    simp only [hkl, ↓reduceIte, zero_mul, sub_zero]; ring

private lemma integrable_heat_integrand {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : Integrable f) (hfv : ∀ d : Fin D, Integrable (fun v ↦ v d * f v))
    (hfv2 : ∀ d : Fin D, Integrable (fun v ↦ (v d) ^ 2 * f v))
    (hfv3 : ∀ d : Fin D, Integrable (fun v ↦ ‖v‖ ^ 2 * v d * f v))
    (u : EuclideanSpace ℝ (Fin D)) (k d : Fin D) :
    Integrable (fun v ↦ (v k - u k) * (v d - u d) ^ 2 * f v) := by
  have hvd2k : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ v k * (v d) ^ 2 * f v) := by
    have hmeas : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin D) ↦
        v k * (v d) ^ 2 * f v) volume :=
      ((EuclideanSpace.proj k).continuous.mul
        ((EuclideanSpace.proj d).continuous.pow 2)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
    refine (hfv3 k).norm.mono' hmeas (Eventually.of_forall fun v ↦ ?_)
    have hle : |v d| ^ 2 ≤ ‖v‖ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (by simpa using PiLp.norm_apply_le v d) 2
    rw [sq_abs] at hle
    have hmul := mul_le_mul_of_nonneg_right hle
      (mul_nonneg (abs_nonneg (v k)) (abs_nonneg (f v)))
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (v d)),
      abs_of_nonneg (sq_nonneg ‖v‖)] using
      (show |v k| * (v d) ^ 2 * |f v| ≤ ‖v‖ ^ 2 * |v k| * |f v| by linarith)
  have heq : (fun v ↦ (v k - u k) * (v d - u d) ^ 2 * f v) =
      fun v ↦ v k * (v d) ^ 2 * f v - 2 * u d * (v k * v d * f v) + (u d) ^ 2 * (v k * f v) -
        u k * ((v d) ^ 2 * f v) + 2 * u k * u d * (v d * f v) - u k * (u d) ^ 2 * f v := by
    ext v; ring
  rw [heq]
  exact ((((hvd2k.sub ((integrable_coord_mul_of_sq hf hfv2 k d).const_mul _)).add
    ((hfv k).const_mul _)).sub ((hfv2 d).const_mul _)).add
    ((hfv d).const_mul _)).sub (hf.const_mul _)

/-- Exact macroscopic heat flux recovery `\eqref{eq:exp-macro}` (`article_model.tex:64–66`):
$q_k = 2 \overline{T}^{3/2} f_{3 e_k} + (\overline{u}_k - u_k)\overline{T} f_{2 e_k} +
\lVert \overline{\mathbf{u}} - \mathbf{u} \rVert^2 \sqrt{\overline{T}} f_{e_k} +
\sum_{d=1}^D \big[ \overline{T}^{3/2} f_{2 e_d + e_k} +
(\overline{u}_d - u_d)\overline{T} f_{e_d + e_k} +
(\overline{u}_k - u_k)\overline{T} f_{2 e_d} \big]$. -/
theorem macroHeatFlux_eq_hermiteCoeff {uBar : EuclideanSpace ℝ (Fin D)} {TBar : ℝ}
    (hT : 0 < TBar) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hρ : macroDensity f ≠ 0)
    (hf : Integrable f) (hfv : ∀ d : Fin D, Integrable (fun v ↦ v d * f v))
    (hfv2 : ∀ d : Fin D, Integrable (fun v ↦ (v d) ^ 2 * f v))
    (hfv3 : ∀ d : Fin D, Integrable (fun v ↦ ‖v‖ ^ 2 * v d * f v)) (k : Fin D) :
    macroHeatFlux f k =
      2 * TBar ^ (3 / 2 : ℝ) * hermiteCoeff uBar TBar f (Pi.single k 3 : Fin D → ℕ) +
        (uBar k - macroVelocity f k) * TBar *
          hermiteCoeff uBar TBar f (Pi.single k 2 : Fin D → ℕ) +
        ‖uBar - macroVelocity f‖ ^ 2 * Real.sqrt TBar *
          hermiteCoeff uBar TBar f (Pi.single k 1 : Fin D → ℕ) +
        ∑ d : Fin D, (TBar ^ (3 / 2 : ℝ) *
            hermiteCoeff uBar TBar f ((Pi.single d 2 : Fin D → ℕ) + Pi.single k 1) +
          (uBar d - macroVelocity f d) * TBar *
            hermiteCoeff uBar TBar f ((Pi.single d 1 : Fin D → ℕ) + Pi.single k 1) +
          (uBar k - macroVelocity f k) * TBar *
            hermiteCoeff uBar TBar f (Pi.single d 2 : Fin D → ℕ)) := by
  let u := macroVelocity f; let δ : Fin D → ℝ := fun d ↦ uBar d - u d
  have hT32 : TBar ^ (3 / 2 : ℝ) = TBar * Real.sqrt TBar := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hT, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs_ne : Real.sqrt TBar ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  have he1 : Real.sqrt TBar * hermiteCoeff uBar TBar f (Pi.single k 1 : Fin D → ℕ) =
      ∫ v, (v k - uBar k) * f v := by
    rw [hermiteCoeff_apply, prod_factorial_single, Nat.factorial_one, Nat.cast_one, inv_one,
      one_mul, ← integral_const_mul]
    congr 1; ext v; rw [hermitePolyMV_single, hermite_one, aeval_X]; field_simp [hs_ne]
  have he21 : ∀ d : Fin D, d ≠ k →
      TBar ^ (3 / 2 : ℝ) *
          hermiteCoeff uBar TBar f ((Pi.single d 2 : Fin D → ℕ) + Pi.single k 1) =
        (1 / 2 : ℝ) * ((∫ v, (v k - uBar k) * (v d - uBar d) ^ 2 * f v) -
          TBar * ∫ v, (v k - uBar k) * f v) := fun d hdk ↦ by
    have hhe : ∀ v : EuclideanSpace ℝ (Fin D),
        TBar * Real.sqrt TBar * ((2 : ℝ)⁻¹ *
          (f v * hermitePolyMV ((Pi.single d 2 : Fin D → ℕ) + Pi.single k 1) uBar TBar v)) =
          (1 / 2 : ℝ) * ((v k - uBar k) * (v d - uBar d) ^ 2 * f v -
            TBar * ((v k - uBar k) * f v)) := fun v ↦ by
      rw [hermitePolyMV_single_add_single hdk, hermite_two]
      simp only [map_sub, map_pow, map_one, hermite_one, aeval_X, div_pow, Real.sq_sqrt hT.le]
      field_simp [hT.ne', hs_ne]
    rw [hermiteCoeff_apply, prod_factorial_single_add_single hdk,
      show (2 ! * 1 ! : ℝ) = 2 by norm_num [Nat.factorial], hT32, ← integral_const_mul,
      ← integral_const_mul]
    simp_rw [hhe, integral_const_mul]
    rw [integral_sub (integrable_heat_integrand hf hfv hfv2 hfv3 uBar k d)
      ((integrable_sub_coord hf hfv uBar k).const_mul _), integral_const_mul]
  have he3 : TBar ^ (3 / 2 : ℝ) * hermiteCoeff uBar TBar f (Pi.single k 3 : Fin D → ℕ) =
      (1 / 6 : ℝ) * ((∫ v, (v k - uBar k) * (v k - uBar k) ^ 2 * f v) -
        3 * TBar * ∫ v, (v k - uBar k) * f v) := by
    have hhe : ∀ v : EuclideanSpace ℝ (Fin D),
        TBar * Real.sqrt TBar *
          ((6 : ℝ)⁻¹ * (f v * hermitePolyMV (Pi.single k 3 : Fin D → ℕ) uBar TBar v)) =
          (1 / 6 : ℝ) * ((v k - uBar k) * (v k - uBar k) ^ 2 * f v -
            3 * TBar * ((v k - uBar k) * f v)) := fun v ↦ by
      rw [hermitePolyMV_single, hermite_three]
      simp only [map_sub, map_pow, map_mul, map_ofNat, aeval_X, div_pow,
        show Real.sqrt TBar ^ 3 = TBar * Real.sqrt TBar by rw [pow_succ, Real.sq_sqrt hT.le]]
      field_simp [hT.ne', hs_ne]
    rw [hermiteCoeff_apply, prod_factorial_single, show (3 ! : ℝ) = 6 by norm_num [Nat.factorial],
      hT32, ← integral_const_mul, ← integral_const_mul]
    simp_rw [hhe, integral_const_mul]
    rw [integral_sub (integrable_heat_integrand hf hfv hfv2 hfv3 uBar k k)
      ((integrable_sub_coord hf hfv uBar k).const_mul _), integral_const_mul]
  have hcoord_lin : ∀ d : Fin D, (∫ v, (v d - uBar d) * f v) = -macroDensity f * δ d := fun d ↦ by
    have heq : (fun v ↦ (v d - uBar d) * f v) = fun v ↦ (v d - u d) * f v - δ d * f v := by
      ext v; dsimp [u, δ]; ring
    rw [heq, integral_sub (integrable_sub_coord hf hfv u d) (hf.const_mul _), integral_const_mul,
      integral_sub_coord_mul_eq_zero hρ hf hfv d, ← macroDensity_def f]; ring
  let qTerm : Fin D → ℝ := fun d ↦
    if d = k then
      3 * TBar ^ (3 / 2 : ℝ) * hermiteCoeff uBar TBar f (Pi.single k 3 : Fin D → ℕ) +
        3 * δ k * TBar * hermiteCoeff uBar TBar f (Pi.single k 2 : Fin D → ℕ) +
        (δ k) ^ 2 * Real.sqrt TBar * hermiteCoeff uBar TBar f (Pi.single k 1 : Fin D → ℕ)
    else
      TBar ^ (3 / 2 : ℝ) *
          hermiteCoeff uBar TBar f ((Pi.single d 2 : Fin D → ℕ) + Pi.single k 1) +
        δ d * TBar * hermiteCoeff uBar TBar f ((Pi.single d 1 : Fin D → ℕ) + Pi.single k 1) +
        δ k * TBar * hermiteCoeff uBar TBar f (Pi.single d 2 : Fin D → ℕ) +
        (δ d) ^ 2 * Real.sqrt TBar * hermiteCoeff uBar TBar f (Pi.single k 1 : Fin D → ℕ)
  have hterm : ∀ d : Fin D, qTerm d =
      (1 / 2 : ℝ) * ∫ v, (v k - u k) * (v d - u d) ^ 2 * f v := fun d ↦ by
    dsimp only [qTerm]
    let t1 : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ (v k - uBar k) * (v d - uBar d) ^ 2 * f v
    let t2 : EuclideanSpace ℝ (Fin D) → ℝ :=
      fun v ↦ 2 * δ d * ((v d - uBar d) * (v k - uBar k) * f v)
    let t3 : EuclideanSpace ℝ (Fin D) → ℝ :=
      fun v ↦ δ k * ((v d - uBar d) * (v d - uBar d) * f v)
    let t4 : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ (δ d) ^ 2 * ((v k - uBar k) * f v)
    let t5 : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ 2 * δ k * δ d * ((v d - uBar d) * f v)
    let t6 : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ δ k * (δ d) ^ 2 * f v
    have hi1 : Integrable t1 := integrable_heat_integrand hf hfv hfv2 hfv3 uBar k d
    have hi2 : Integrable t2 := (integrable_coord_sub_prod hf hfv hfv2 uBar d k).const_mul (2 * δ d)
    have hi3 : Integrable t3 := (integrable_coord_sub_prod hf hfv hfv2 uBar d d).const_mul (δ k)
    have hi4 : Integrable t4 := (integrable_sub_coord hf hfv uBar k).const_mul ((δ d) ^ 2)
    have hi5 : Integrable t5 := (integrable_sub_coord hf hfv uBar d).const_mul (2 * δ k * δ d)
    have hi6 : Integrable t6 := hf.const_mul (δ k * (δ d) ^ 2)
    have hi12 : Integrable (fun v ↦ t1 v + t2 v) := hi1.add hi2
    have hi123 : Integrable (fun v ↦ t1 v + t2 v + t3 v) := hi12.add hi3
    have hi45 : Integrable (fun v ↦ t4 v + t5 v) := hi4.add hi5
    have hi456 : Integrable (fun v ↦ t4 v + t5 v + t6 v) := hi45.add hi6
    have hind : (∫ v, (v k - u k) * (v d - u d) ^ 2 * f v) =
        (∫ v, t1 v) + 2 * δ d * (∫ v, (v d - uBar d) * (v k - uBar k) * f v) +
          δ k * (∫ v, (v d - uBar d) * (v d - uBar d) * f v) +
          ((δ d) ^ 2 * (∫ v, (v k - uBar k) * f v) +
            2 * δ k * δ d * (∫ v, (v d - uBar d) * f v) + δ k * (δ d) ^ 2 * macroDensity f) := by
      have hexp : (fun v ↦ (v k - u k) * (v d - u d) ^ 2 * f v) =
          fun v ↦ (t1 v + t2 v + t3 v) + (t4 v + t5 v + t6 v) := by
        ext v; dsimp [t1, t2, t3, t4, t5, t6, u, δ]; ring
      rw [hexp, integral_add hi123 hi456, integral_add hi12 hi3, integral_add hi1 hi2,
        integral_add hi45 hi6, integral_add hi4 hi5]
      dsimp [t2, t3, t4, t5, t6]
      rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        show (fun v ↦ δ k * (δ d) ^ 2 * f v) = fun v ↦ (δ k * (δ d) ^ 2) * f v from rfl,
        integral_const_mul, ← macroDensity_def f]
    rw [hind, hcoord_lin k, hcoord_lin d]
    by_cases hdk : d = k
    · subst hdk; simp only [↓reduceIte]
      rw [show 3 * TBar ^ (3 / 2 : ℝ) * hermiteCoeff uBar TBar f (Pi.single d 3 : Fin D → ℕ) =
          3 * (TBar ^ (3 / 2 : ℝ) * hermiteCoeff uBar TBar f (Pi.single d 3 : Fin D → ℕ)) by ring,
        he3,
        show 3 * δ d * TBar * hermiteCoeff uBar TBar f (Pi.single d 2 : Fin D → ℕ) =
          3 * δ d * (TBar * hermiteCoeff uBar TBar f (Pi.single d 2 : Fin D → ℕ)) by ring,
        tbar_mul_hermiteCoeff_single_two uBar hT hf hfv hfv2 d,
        show (δ d) ^ 2 * Real.sqrt TBar * hermiteCoeff uBar TBar f (Pi.single d 1 : Fin D → ℕ) =
          (δ d) ^ 2 * (Real.sqrt TBar * hermiteCoeff uBar TBar f (Pi.single d 1 : Fin D → ℕ)) by
          ring,
        he1, hcoord_lin d]
      dsimp [t1]; simp only [sq]; ring
    · simp only [hdk, ↓reduceIte]
      rw [he21 d hdk,
        show δ d * TBar *
            hermiteCoeff uBar TBar f ((Pi.single d 1 : Fin D → ℕ) + Pi.single k 1) =
          δ d * (TBar *
            hermiteCoeff uBar TBar f ((Pi.single d 1 : Fin D → ℕ) + Pi.single k 1)) by ring,
        tbar_mul_hermiteCoeff_single_add_single uBar hT f hdk,
        show δ k * TBar * hermiteCoeff uBar TBar f (Pi.single d 2 : Fin D → ℕ) =
          δ k * (TBar * hermiteCoeff uBar TBar f (Pi.single d 2 : Fin D → ℕ)) by ring,
        tbar_mul_hermiteCoeff_single_two uBar hT hf hfv hfv2 d,
        show (δ d) ^ 2 * Real.sqrt TBar * hermiteCoeff uBar TBar f (Pi.single k 1 : Fin D → ℕ) =
          (δ d) ^ 2 * (Real.sqrt TBar * hermiteCoeff uBar TBar f (Pi.single k 1 : Fin D → ℕ)) by
          ring,
        he1, hcoord_lin k]
      dsimp [t1]; ring
  have hnorm_d : ‖uBar - u‖ ^ 2 * Real.sqrt TBar *
        hermiteCoeff uBar TBar f (Pi.single k 1 : Fin D → ℕ) =
      ∑ d : Fin D, (δ d) ^ 2 * Real.sqrt TBar *
        hermiteCoeff uBar TBar f (Pi.single k 1 : Fin D → ℕ) := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ ↦ by simp [δ, Real.norm_eq_abs, sq_abs]
  have hrhs : 2 * TBar ^ (3 / 2 : ℝ) * hermiteCoeff uBar TBar f (Pi.single k 3 : Fin D → ℕ) +
        δ k * TBar * hermiteCoeff uBar TBar f (Pi.single k 2 : Fin D → ℕ) +
        ‖uBar - u‖ ^ 2 * Real.sqrt TBar * hermiteCoeff uBar TBar f (Pi.single k 1 : Fin D → ℕ) +
        ∑ d : Fin D, (TBar ^ (3 / 2 : ℝ) *
            hermiteCoeff uBar TBar f ((Pi.single d 2 : Fin D → ℕ) + Pi.single k 1) +
          δ d * TBar * hermiteCoeff uBar TBar f ((Pi.single d 1 : Fin D → ℕ) + Pi.single k 1) +
          δ k * TBar * hermiteCoeff uBar TBar f (Pi.single d 2 : Fin D → ℕ)) =
      ∑ d : Fin D, (1 / 2 : ℝ) * ∫ v, (v k - u k) * (v d - u d) ^ 2 * f v := by
    rw [hnorm_d]
    have hk_split : ∀ g : Fin D → ℝ, (∑ d : Fin D, g d) =
        g k + ∑ d ∈ Finset.univ.erase k, g d :=
      fun g ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
    have heq_sum : (∑ d : Fin D, (1 / 2 : ℝ) * ∫ v, (v k - u k) * (v d - u d) ^ 2 * f v) =
        ∑ d : Fin D, qTerm d :=
      Finset.sum_congr rfl fun d _ ↦ (hterm d).symm
    let sTerm : Fin D → ℝ := fun d ↦
      TBar ^ (3 / 2 : ℝ) *
          hermiteCoeff uBar TBar f ((Pi.single d 2 : Fin D → ℕ) + Pi.single k 1) +
        δ d * TBar * hermiteCoeff uBar TBar f ((Pi.single d 1 : Fin D → ℕ) + Pi.single k 1) +
        δ k * TBar * hermiteCoeff uBar TBar f (Pi.single d 2 : Fin D → ℕ)
    change 2 * TBar ^ (3 / 2 : ℝ) * hermiteCoeff uBar TBar f (Pi.single k 3 : Fin D → ℕ) +
        δ k * TBar * hermiteCoeff uBar TBar f (Pi.single k 2 : Fin D → ℕ) +
        (∑ d : Fin D, (δ d) ^ 2 * Real.sqrt TBar *
          hermiteCoeff uBar TBar f (Pi.single k 1 : Fin D → ℕ)) +
        (∑ d : Fin D, sTerm d) = _
    rw [heq_sum, hk_split qTerm,
      hk_split (fun d ↦ (δ d) ^ 2 * Real.sqrt TBar *
        hermiteCoeff uBar TBar f (Pi.single k 1 : Fin D → ℕ)),
      hk_split sTerm]
    have hrest : (∑ d ∈ Finset.univ.erase k, qTerm d) =
        (∑ d ∈ Finset.univ.erase k, (δ d) ^ 2 * Real.sqrt TBar *
          hermiteCoeff uBar TBar f (Pi.single k 1 : Fin D → ℕ)) +
        ∑ d ∈ Finset.univ.erase k, sTerm d := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      dsimp only [qTerm, sTerm]
      simp only [Finset.ne_of_mem_erase hd, ↓reduceIte]; ring
    have hk_add : (Pi.single k 2 : Fin D → ℕ) + Pi.single k 1 = Pi.single k 3 := by
      ext j; by_cases hj : j = k <;> simp [hj]
    have hk_add2 : (Pi.single k 1 : Fin D → ℕ) + Pi.single k 1 = Pi.single k 2 := by
      ext j; by_cases hj : j = k <;> simp [hj]
    dsimp only [qTerm, sTerm]
    simp only [↓reduceIte, hk_add, hk_add2]
    rw [hrest]; ring
  have hvec_int : Integrable (fun v ↦ (‖v - u‖ ^ 2 * f v) • (v - u)) := by
    have heq : (fun v ↦ (‖v - u‖ ^ 2 * f v) • (v - u)) =
        fun v ↦ ∑ j : Fin D,
          ((v j - u j) * ‖v - u‖ ^ 2 * f v) • EuclideanSpace.single j (1 : ℝ) := by
      ext v j
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, PiLp.sub_apply]
      rw [Finset.sum_eq_single j (fun d _ hdj ↦ by simp [hdj.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp; ring
    rw [heq]; refine integrable_finsetSum Finset.univ fun j _ ↦ Integrable.smul_const ?_ _
    have heq2 : (fun v ↦ (v j - u j) * ‖v - u‖ ^ 2 * f v) =
        fun v ↦ ∑ d : Fin D, (v j - u j) * (v d - u d) ^ 2 * f v := by
      ext v; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [heq2]
    exact integrable_finsetSum Finset.univ fun d _ ↦
      integrable_heat_integrand hf hfv hfv2 hfv3 u j d
  have hL : macroHeatFlux f k =
      ∑ d : Fin D, (1 / 2 : ℝ) * ∫ v, (v k - u k) * (v d - u d) ^ 2 * f v := by
    have hc := (EuclideanSpace.proj k).integral_comp_comm hvec_int
    have hproj : ∀ w : EuclideanSpace ℝ (Fin D), EuclideanSpace.proj k w = w k := fun _ ↦ rfl
    rw [macroHeatFlux_def, PiLp.smul_apply, smul_eq_mul,
      ← hproj (∫ v, (‖v - u‖ ^ 2 * f v) • (v - u)), ← hc,
      ← Finset.mul_sum, ← integral_finsetSum Finset.univ fun d _ ↦
        integrable_heat_integrand hf hfv hfv2 hfv3 u k d]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    simp only [hproj, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]; ring
  exact hL.trans hrhs.symm

/-- Genuine-carrier counterexample (`D = 3`, Fermi–Dirac equilibrium
`f = quantumMaxwellian (1 / 2) 0 1 1`, `uBar = 0`, `TBar = 1`) witnessing both discrepancies in the
stress-tensor line `\eqref{eq:exp-macro}` (`article_model.tex:62`):
1. `2/3 * e₀ > T = 1` (since `-Li_{3/2}(-1/2) < -Li_{5/2}(-1/2)`), so identifying the undefined
   symbol `\theta` with temperature `T = 1` fails to match `macroStressTensor f 0 0 = 0`;
2. `f_{e_0 + e_1} = 0 ≠ f_{2 e_0}`, falsifying the literal unbound `f_{e_i + e_j}` index. -/
theorem macroStressTensor_paper_erratum_counterexample :
    let uBar : EuclideanSpace ℝ (Fin 3) := 0
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := quantumMaxwellian (1 / 2) uBar 1 1
    0 < macroDensity f ∧ macroVelocity f = 0 ∧ macroStressTensor f = 0 ∧
      1 < (2 / 3 : ℝ) * macroInternalEnergy f ∧
      (2 * (1 : ℝ) * hermiteCoeff uBar 1 f ((Pi.single 0 1 : Fin 3 → ℕ) + Pi.single 0 1) +
        1 * macroDensity f * (1 - 1) -
        macroDensity f * (uBar 0 - macroVelocity f 0) * (uBar 0 - macroVelocity f 0)) ≠
          macroStressTensor f 0 0 ∧
      hermiteCoeff uBar 1 f ((Pi.single 0 1 : Fin 3 → ℕ) + Pi.single 1 1) ≠
        hermiteCoeff uBar 1 f ((Pi.single 0 1 : Fin 3 → ℕ) + Pi.single 0 1) := by
  intro uBar f
  let L := Real.boseEinsteinIntegral
  have hz : (0 : ℝ) < 1 / 2 := by norm_num
  have hθz : (0 : ℝ) < (1 / 2 : ℝ)⁻¹ + 1 := by norm_num
  have hdom : (-1 < (1 / 2 : ℝ) * 1 ∧ 0 < 3) ∨ ((1 / 2 : ℝ) * 1 = -1 ∧ 3 ≤ 3) :=
    Or.inl ⟨by norm_num, by norm_num⟩
  have hρ_eq : macroDensity f = (2 * Real.pi) ^ (3 / 2 : ℝ) * (-L (3 / 2) (-1 / 2)) := by
    dsimp only [f]
    have h := macroDensity_quantumMaxwellian_eq_polylog uBar hz one_pos one_ne_zero hdom
    rw [h, show (-(1 / (1 : ℝ))) = -1 by norm_num, show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num,
      Real.one_rpow, show (-(1 / 2 : ℝ)) * 1 = -1 / 2 by norm_num]
    dsimp only [L]; ring
  have hρ_pos : 0 < macroDensity f := macroDensity_quantumMaxwellian_pos hz one_pos hθz uBar
  have hu : macroVelocity f = 0 := macroVelocity_quantumMaxwellian hz one_pos hθz uBar
  have hP : macroStressTensor f = 0 :=
    macroStressTensor_quantumMaxwellian_three hz one_pos hθz uBar
  have hE_eq : (1 / 2 : ℝ) * ∫ v, ‖v - 0‖ ^ 2 * f v =
      (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ) * (-L (5 / 2) (-1 / 2)) := by
    dsimp only [f]
    have h := integral_norm_sub_sq_quantumMaxwellian_eq_polylog uBar hz one_pos one_ne_zero hdom
    rw [show -((3 : ℕ) / (2 * (1 : ℝ))) = -(3 / 2 : ℝ) by norm_num,
      show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num,
      show (((2 + 3 : ℕ) : ℝ) / 2) = 5 / 2 by norm_num, Real.one_rpow,
      show (-(1 / 2 : ℝ)) * 1 = -1 / 2 by norm_num] at h
    have h' : (1 / 2 : ℝ) * ∫ v, ‖v - 0‖ ^ 2 * quantumMaxwellian (1 / 2) uBar 1 1 v =
        -(3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ) * L (5 / 2) (-1 / 2) := by
      simpa [uBar, L] using h
    dsimp only [L] at h' ⊢; rw [h']; ring
  have h23e : (2 / 3 : ℝ) * macroInternalEnergy f =
      (-L (5 / 2) (-1 / 2)) / (-L (3 / 2) (-1 / 2)) := by
    have hpi : 0 < (2 * Real.pi) ^ (3 / 2 : ℝ) := by positivity
    have hneg32_ne : -L (3 / 2) (-1 / 2) ≠ 0 :=
      neg_ne_zero.mpr (Real.boseEinsteinIntegral_neg_of_neg (by norm_num) (by norm_num)).ne
    rw [macroInternalEnergy_def, hu,
      show (2 * macroDensity f)⁻¹ * ∫ v, ‖v - 0‖ ^ 2 * f v =
        (macroDensity f)⁻¹ * ((1 / 2 : ℝ) * ∫ v, ‖v - 0‖ ^ 2 * f v) by ring,
      hE_eq, hρ_eq]
    field_simp [hpi.ne', hneg32_ne]
  have hli_lt : -L (3 / 2) (-1 / 2) < -L (5 / 2) (-1 / 2) := by
    let g : ℕ → ℝ := fun n ↦
      (-1 / 2 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ (3 / 2 : ℝ) -
        (-1 / 2 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ (5 / 2 : ℝ)
    let a : ℕ → ℝ := fun m ↦
      (1 / 2 : ℝ) ^ m * (1 / (m : ℝ) ^ (3 / 2 : ℝ) - 1 / (m : ℝ) ^ (5 / 2 : ℝ))
    have hdiff := (Real.hasSum_boseEinsteinIntegral (s := 3 / 2) (y := -1 / 2) (by norm_num)
      (by norm_num)).sub (Real.hasSum_boseEinsteinIntegral (s := 5 / 2) (y := -1 / 2)
        (by norm_num) (by norm_num))
    have ha_eq : ∀ m : ℕ, 1 ≤ m → a m =
        (1 / 2 : ℝ) ^ m * (((m : ℝ) - 1) / (m : ℝ) ^ (5 / 2 : ℝ)) := fun m hm ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have h52 : (m : ℝ) ^ (5 / 2 : ℝ) = (m : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) := by
        rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hm_pos, Real.rpow_one]
      have h32_ne : (m : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      dsimp only [a]; rw [h52]; field_simp [hm_pos.ne', h32_ne]
    have ha_anti : ∀ m : ℕ, 2 ≤ m → a (m + 1) ≤ a m := fun m hm ↦ by
      rw [ha_eq m (by omega), ha_eq (m + 1) (by omega)]
      have hm_cast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hnum : ((m + 1 : ℕ) : ℝ) - 1 ≤ 2 * ((m : ℝ) - 1) := by push_cast; linarith
      have hden : (m : ℝ) ^ (5 / 2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by norm_num)
      have hfrac : (((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) ≤
          2 * (((m : ℝ) - 1) / (m : ℝ) ^ (5 / 2 : ℝ)) := by
        have h1 : (((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) ≤
            (2 * ((m : ℝ) - 1)) / (m : ℝ) ^ (5 / 2 : ℝ) :=
          div_le_div₀ (by linarith) hnum (by positivity) hden
        linarith [show (2 * ((m : ℝ) - 1)) / (m : ℝ) ^ (5 / 2 : ℝ) =
          2 * (((m : ℝ) - 1) / (m : ℝ) ^ (5 / 2 : ℝ)) by ring]
      rw [pow_succ]
      nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ m by positivity]
    have ha2_gt : a 3 < a 2 := by
      rw [ha_eq 2 (by omega), ha_eq 3 (by omega)]
      have hden : (2 : ℝ) ^ (5 / 2 : ℝ) < (3 : ℝ) ^ (5 / 2 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      have h1 : (1 : ℝ) / (3 : ℝ) ^ (5 / 2 : ℝ) < 1 / (2 : ℝ) ^ (5 / 2 : ℝ) :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) hden
      have ha3_eq : (1 / 2 : ℝ) ^ 3 * ((((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) =
          (1 / 4 : ℝ) * ((1 : ℝ) / (3 : ℝ) ^ (5 / 2 : ℝ)) := by norm_num; ring
      have ha2_eq : (1 / 2 : ℝ) ^ 2 * ((((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) =
          (1 / 4 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (5 / 2 : ℝ)) := by norm_num
      rw [ha3_eq, ha2_eq]
      exact mul_lt_mul_of_pos_left h1 (by positivity)
    have hg0 : g 0 = 0 := by simp [g]
    have hg_pair : ∀ k : ℕ, g (2 * k + 1) + g (2 * k + 2) = a (2 * k + 2) - a (2 * k + 3) :=
      fun k ↦ by
        dsimp only [g, a]
        have heven : (-1 / 2 : ℝ) ^ (2 * k + 1 + 1) = (1 / 2 : ℝ) ^ (2 * k + 2) := by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, pow_mul]; norm_num
        have hodd : (-1 / 2 : ℝ) ^ (2 * k + 2 + 1) = -((1 / 2 : ℝ) ^ (2 * k + 3)) := by
          rw [show 2 * k + 2 + 1 = (2 * k + 1 + 1) + 1 by ring, pow_succ, heven]; ring
        have h2k2 : ((2 * k + 1 : ℕ) : ℝ) + 1 = ((2 * k + 2 : ℕ) : ℝ) := by push_cast; ring
        have h2k3 : ((2 * k + 2 : ℕ) : ℝ) + 1 = ((2 * k + 3 : ℕ) : ℝ) := by push_cast; ring
        rw [heven, hodd, h2k2, h2k3]; ring
    have hsum_ge : ∀ K : ℕ, g 1 + g 2 ≤ ∑ i ∈ Finset.range (2 * K + 3), g i := fun K ↦ by
      induction K with
      | zero =>
        simp only [mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          hg0]
        linarith
      | succ k ih =>
        have h2 : ∑ i ∈ Finset.range (2 * (k + 1) + 3), g i =
            (∑ i ∈ Finset.range (2 * k + 3), g i) + (g (2 * k + 3) + g (2 * k + 4)) := by
          rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 1 + 1 by ring, Finset.sum_range_succ,
            Finset.sum_range_succ, add_assoc]
        have hnonneg : 0 ≤ g (2 * k + 3) + g (2 * k + 4) := by
          have hp := hg_pair (k + 1)
          have ha_le := ha_anti (2 * k + 4) (by omega)
          rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring,
            show 2 * (k + 1) + 2 = 2 * k + 4 by ring,
            show 2 * (k + 1) + 3 = (2 * k + 4) + 1 by ring] at hp
          linarith
        linarith
    have hsub_tendsto : Filter.Tendsto (fun K : ℕ ↦ ∑ i ∈ Finset.range (2 * K + 3), g i)
        Filter.atTop (nhds (L (3 / 2) (-1 / 2) - L (5 / 2) (-1 / 2))) :=
      hdiff.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun K hK ↦ by omega⟩)
    have hle := ge_of_tendsto hsub_tendsto (Filter.Eventually.of_forall hsum_ge)
    have hpos_g12 : 0 < g 1 + g 2 := by
      have hp0 := hg_pair 0; simp only [mul_zero, zero_add] at hp0; linarith
    linarith
  have h23e_gt : 1 < (2 / 3 : ℝ) * macroInternalEnergy f := by
    have hneg32 : 0 < -L (3 / 2) (-1 / 2) :=
      neg_pos.mpr (Real.boseEinsteinIntegral_neg_of_neg (by norm_num) (by norm_num))
    rw [h23e, one_lt_div hneg32]; exact hli_lt
  have hint_m : ∀ α : Fin 3 → ℕ, Integrable (fun v ↦ f v * velocityMonomial α v) := fun α ↦
    integrable_quantumMaxwellian_mul_velocityMonomial hz one_pos hθz uBar α
  have hfi : Integrable f := by simpa using hint_m 0
  have hfv : ∀ d : Fin 3, Integrable (fun v ↦ v d * f v) := fun d ↦ by
    simpa [mul_comm] using hint_m (Pi.single d 1 : Fin 3 → ℕ)
  have hfv2 : ∀ d : Fin 3, Integrable (fun v ↦ (v d) ^ 2 * f v) := fun d ↦ by
    simpa [mul_comm] using hint_m (Pi.single d 2 : Fin 3 → ℕ)
  have hP00 := macroStressTensor_eq_hermiteCoeff (uBar := uBar) one_pos hρ_pos.ne' hfi hfv hfv2 0 0
  have hP01 := macroStressTensor_eq_hermiteCoeff (uBar := uBar) one_pos hρ_pos.ne' hfi hfv hfv2 0 1
  simp only [↓reduceIte, hu, uBar, PiLp.zero_apply, sub_zero, one_mul,
    show ((0 : Fin 3) = 1) ↔ False by decide] at hP00 hP01
  have hP00_val : macroStressTensor f 0 0 = 0 := by rw [hP, Matrix.zero_apply]
  have hP01_val : macroStressTensor f 0 1 = 0 := by rw [hP, Matrix.zero_apply]
  rw [hP00_val] at hP00; rw [hP01_val] at hP01
  have hcoeff00_pos : 0 < hermiteCoeff uBar 1 f ((Pi.single 0 1 : Fin 3 → ℕ) + Pi.single 0 1) := by
    nlinarith
  have hcoeff01_zero : hermiteCoeff uBar 1 f ((Pi.single 0 1 : Fin 3 → ℕ) + Pi.single 1 1) = 0 := by
    linarith
  refine ⟨hρ_pos, hu, hP, h23e_gt, ?_, ?_⟩
  · simp only [hu, uBar, PiLp.zero_apply, sub_zero, hP00_val]
    nlinarith
  · rw [hcoeff01_zero]; exact hcoeff00_pos.ne

end MacroscopicRecovery

end Papers.arxiv_2312_16585
