module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Coti Zelati, Augusto Del Zotto,
   "Suppression of lift-up effect in the 3D Boussinesq equations around a stably stratified
   Couette flow", arXiv:2309.06426v1, https://arxiv.org/abs/2309.06426v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06426.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetrized Energy Functional and Enhanced Dissipation for $(Q, \Theta)$

Fourier-space symmetrization $(G, \Gamma)$ of the coupled $(Q, \Theta)$ system for nonzero
streamwise modes ($k \neq 0$), coercivity and exact time-derivative identity for the augmented
pointwise energy functional $\mathsf{E}(t)$, integral lower bound $\int_0^t p(s)\,\mathrm{d}s
\ge \frac{1}{12} k^2 t^3$, and Proposition 2.1 (`prop:enhancedQT`).

## Main declarations

* `Papers.«arxiv-2309.06426».symG`, `Papers.«arxiv-2309.06426».symGamma`: symmetrized unknowns
  $G = |k,l|^{-1/2} p^{-1/4} Q$ and $\Gamma = |k,l|^{1/2} p^{1/4} \Theta$ (`eq:SimVar`).
* `Papers.«arxiv-2309.06426».pointwiseEnergy`: augmented energy functional $\mathsf{E}(t)$
  (`def:pointwise-functional-Couette`).
* `Papers.«arxiv-2309.06426».pointwiseEnergy_coercive`: coercivity bounds for $\beta > 1/2$
  (`eq:coercive-pointwise`).
* `Papers.«arxiv-2309.06426».hasDerivAt_pointwiseEnergy`,
  `Papers.«arxiv-2309.06426».deriv_pointwiseEnergy_le`: exact energy dissipation identity
  (`eq:energqueq1`, eq. (2.20)) and Grönwall differential inequality (eq. (2.23), line 302).
* `Papers.«arxiv-2309.06426».movingSymbolIntegral`,
  `Papers.«arxiv-2309.06426».movingSymbolIntegral_ge`: antiderivative $\int_0^t p(s)\,\mathrm{d}s
  \ge \frac{1}{12} k^2 t^3$ (`eq:lbintegrp`).
* `Papers.«arxiv-2309.06426».pointwiseEnergy_le_integral`,
  `Papers.«arxiv-2309.06426».prop_enhancedQT`: exponential-in-$t^3$ decay of $\mathsf{E}(t)$ and
  $|G(t)|^2 + |\Gamma(t)|^2$ (Proposition 2.1, `prop:enhancedQT`).

## Source correspondence

* Section 2.2 (`eq:SimVar`–`eq:simT`) and Section 2.3 (`def:pointwise-functional-Couette`–
  `prop:enhancedQT`, lines 260–318) of `CZDZ-Linear3DBoussinesq.tex` (`arXiv:2309.06426`).

## Formalization notes

* In `eq:energyboundP` (line 307), the variation of $p'/(|k,l|p^{1/2}) \in [-2, 2]$ over $[0, t]$
  is bounded by $4$ rather than $2$, giving $\exp(2/(2\beta-1))$ in `pointwiseEnergy_le_integral`
  and `repairedBetaConst` in `prop_enhancedQT`; see `README.md#formalization-notes`.
-/

@[expose] public section

open Complex
open scoped Real

namespace Papers.arxiv_2309_06426

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) (f' : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_conj_comp {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (z s)) (starRingEnd ℂ z') t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hz

private lemma hasDerivAt_re_comp {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s : ℝ ↦ (z s).re) z'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz

/-! ### Symmetrized variables and symbol derivatives -/

/-- Symmetrized variable $G(t) := |k,l|^{-1/2} p(t, k, \eta, l)^{-1/4} Q(t)$ (`eq:SimVar`). -/
noncomputable def symG (k : ℤ) (η : ℝ) (l : ℤ) (Q : ℝ → ℂ) (t : ℝ) : ℂ :=
  (((horizNorm k l) ^ (-(1 / 2 : ℝ)) * (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Q t

/-- Symmetrized variable $\Gamma(t) := |k,l|^{1/2} p(t, k, \eta, l)^{1/4} \Theta(t)$
(`eq:SimVar`). -/
noncomputable def symGamma (k : ℤ) (η : ℝ) (l : ℤ) (Θ : ℝ → ℂ) (t : ℝ) : ℂ :=
  (((horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Θ t

/-- Unfolding lemma for `symG`. -/
theorem symG_def (k : ℤ) (η : ℝ) (l : ℤ) (Q : ℝ → ℂ) (t : ℝ) :
    symG k η l Q t =
      (((horizNorm k l) ^ (-(1 / 2 : ℝ)) * (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        Q t :=
  rfl

/-- Unfolding lemma for `symGamma`. -/
theorem symGamma_def (k : ℤ) (η : ℝ) (l : ℤ) (Θ : ℝ → ℂ) (t : ℝ) :
    symGamma k η l Θ t =
      (((horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Θ t :=
  rfl

/-- Squared norm identity $|G(t)|^2 = |k,l|^{-1} p(t)^{-1/2} |Q(t)|^2$ for $k \neq 0$. -/
theorem norm_sq_symG {k : ℤ} (hk : k ≠ 0) (η : ℝ) (l : ℤ) (Q : ℝ → ℂ) (t : ℝ) :
    ‖symG k η l Q t‖ ^ 2 =
      (horizNorm k l)⁻¹ * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) * ‖Q t‖ ^ 2 := by
  have hkl : 0 < horizNorm k l := horizNorm_pos_of_ne_zero hk l
  have hp : 0 < movingSymbol t k η l := movingSymbol_pos_of_ne_zero t hk η l
  rw [symG_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    mul_pow]
  have h1 : ((horizNorm k l) ^ (-(1 / 2 : ℝ))) ^ 2 = (horizNorm k l)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hkl.le]
    norm_num [Real.rpow_neg_one]
  have h2 : ((movingSymbol t k η l) ^ (-(1 / 4 : ℝ))) ^ 2 =
      (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  rw [h1, h2]

/-- Squared norm identity $|\Gamma(t)|^2 = |k,l| p(t)^{1/2} |\Theta(t)|^2$ for $k \neq 0$. -/
theorem norm_sq_symGamma {k : ℤ} (hk : k ≠ 0) (η : ℝ) (l : ℤ) (Θ : ℝ → ℂ) (t : ℝ) :
    ‖symGamma k η l Θ t‖ ^ 2 =
      horizNorm k l * (movingSymbol t k η l) ^ (1 / 2 : ℝ) * ‖Θ t‖ ^ 2 := by
  have hkl : 0 < horizNorm k l := horizNorm_pos_of_ne_zero hk l
  have hp : 0 < movingSymbol t k η l := movingSymbol_pos_of_ne_zero t hk η l
  rw [symGamma_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    mul_pow]
  have h1 : ((horizNorm k l) ^ (1 / 2 : ℝ)) ^ 2 = horizNorm k l := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hkl.le]
    norm_num
  have h2 : ((movingSymbol t k η l) ^ (1 / 4 : ℝ)) ^ 2 =
      (movingSymbol t k η l) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  rw [h1, h2]

/-- Time derivative of `movingSymbol t k η l` is `movingSymbolDeriv t k η l`. -/
theorem hasDerivAt_movingSymbol (t : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) :
    HasDerivAt (fun s : ℝ ↦ movingSymbol s k η l) (movingSymbolDeriv t k η l) t := by
  simp only [movingSymbol_def, movingSymbolDeriv_def]
  have hlin : HasDerivAt (fun s : ℝ ↦ η - (k : ℝ) * s) (-(k : ℝ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (k : ℝ)).const_sub η
  have hsq : HasDerivAt (fun s : ℝ ↦ (η - (k : ℝ) * s) ^ 2)
      (-(k : ℝ) * (η - (k : ℝ) * t) + (η - (k : ℝ) * t) * (-(k : ℝ))) t := by
    simpa only [sq] using hlin.fun_mul hlin
  refine ((hsq.const_add ((k : ℝ) ^ 2)).add_const ((l : ℝ) ^ 2)).congr_deriv ?_
  ring

/-- Time derivative of a real power $p(s)^r$ for $k \neq 0$. -/
theorem hasDerivAt_movingSymbol_rpow (t : ℝ) {k : ℤ} (hk : k ≠ 0) (η : ℝ) (l : ℤ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (movingSymbol s k η l) ^ r)
      (r * (movingSymbol t k η l) ^ (r - 1) * movingSymbolDeriv t k η l) t := by
  have hd := (hasDerivAt_movingSymbol t k η l).rpow_const (p := r)
    (Or.inl (ne_of_gt (movingSymbol_pos_of_ne_zero t hk η l)))
  refine hd.congr_deriv ?_
  ring

/-- Symmetrized evolution equation for $G(t)$ (`eq:simQ`):
$\partial_t G + \frac{1}{4}\frac{p'}{p} G - \beta |k,l| p^{-1/2} \Gamma = -\nu p G$. -/
theorem hasDerivAt_symG {β ν : ℝ} {k : ℤ} (hk : k ≠ 0) {η : ℝ} {l : ℤ}
    {Q Θ : ℝ → ℂ} {t : ℝ}
    (hQ : HasDerivAt Q
      ((β : ℂ) * (horizNormSq k l : ℂ) * Θ t - (ν : ℂ) * (movingSymbol t k η l : ℂ) * Q t) t) :
    HasDerivAt (symG k η l Q)
      (-(1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) *
          symG k η l Q t +
        (β : ℂ) * (horizNorm k l : ℂ) *
          (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * symGamma k η l Θ t -
        (ν : ℂ) * (movingSymbol t k η l : ℂ) * symG k η l Q t) t := by
  have hkl : 0 < horizNorm k l := horizNorm_pos_of_ne_zero hk l
  have hp : 0 < movingSymbol t k η l := movingSymbol_pos_of_ne_zero t hk η l
  have hpow : HasDerivAt
      (fun s : ℝ ↦
        (((horizNorm k l) ^ (-(1 / 2 : ℝ)) * (movingSymbol s k η l) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ))
      ((((horizNorm k l) ^ (-(1 / 2 : ℝ)) *
        (-(1 / 4 : ℝ) * (movingSymbol t k η l) ^ (-(1 / 4 : ℝ) - 1) *
          movingSymbolDeriv t k η l) : ℝ) : ℂ)) t :=
    hasDerivAt_ofReal_comp ((hasDerivAt_movingSymbol_rpow t hk η l (-(1 / 4 : ℝ))).const_mul _)
  have hprod := hpow.mul hQ
  refine hprod.congr_deriv ?_
  rw [symG_def, symGamma_def]
  have hkl_sq : (horizNormSq k l : ℝ) = horizNorm k l ^ 2 := (horizNorm_sq k l).symm
  have hkl_rpow : (horizNorm k l) ^ (-(1 / 2 : ℝ)) * (horizNorm k l ^ 2) =
      horizNorm k l * (horizNorm k l) ^ (1 / 2 : ℝ) := by
    have h1 : (horizNorm k l) ^ (-(1 / 2 : ℝ)) * (horizNorm k l ^ 2) =
        (horizNorm k l) ^ (3 / 2 : ℝ) := by
      have : horizNorm k l ^ 2 = (horizNorm k l) ^ (2 : ℝ) := by norm_cast
      rw [this, ← Real.rpow_add hkl]
      norm_num
    have h2 : horizNorm k l * (horizNorm k l) ^ (1 / 2 : ℝ) =
        (horizNorm k l) ^ (3 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (horizNorm k l)]
      rw [← Real.rpow_add hkl]
      norm_num
    rw [h1, h2]
  have hp_rpow1 : (movingSymbol t k η l) ^ (-(1 / 4 : ℝ) - 1) =
      (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) * (movingSymbol t k η l)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_neg_one]
  have hp_rpow2 : (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) =
      (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) * (movingSymbol t k η l) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hp]
    norm_num
  have hkl_rpow_c :
      (((horizNorm k l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((horizNorm k l : ℂ) ^ 2) =
      (horizNorm k l : ℂ) * (((horizNorm k l) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast hkl_rpow
  have hp_rpow1_c :
      (((movingSymbol t k η l) ^ (-(1 / 4 : ℝ) - 1) : ℝ) : ℂ) =
      (((movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((movingSymbol t k η l : ℂ))⁻¹ := by
    exact_mod_cast hp_rpow1
  have hp_rpow2_c :
      (((movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) =
      (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((movingSymbol t k η l) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast hp_rpow2
  have hkl_sq_c : (horizNormSq k l : ℂ) = (horizNorm k l : ℂ) ^ 2 := by exact_mod_cast hkl_sq
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div]
  rw [hkl_sq_c, hp_rpow1_c]
  push_cast
  calc
    (((horizNorm k l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (-(1 / 4 : ℂ) * ((((movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          (movingSymbol t k η l : ℂ)⁻¹) * (movingSymbolDeriv t k η l : ℂ)) * Q t +
      (((horizNorm k l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        ((β : ℂ) * (horizNorm k l : ℂ) ^ 2 * Θ t - (ν : ℂ) * (movingSymbol t k η l : ℂ) * Q t)
      = -(1 / 4 : ℂ) * ((movingSymbolDeriv t k η l : ℂ) * (movingSymbol t k η l : ℂ)⁻¹) *
          ((((horizNorm k l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Q t) +
        (β : ℂ) * ((((horizNorm k l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (horizNorm k l : ℂ) ^ 2) *
          (((movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Θ t -
        (ν : ℂ) * (movingSymbol t k η l : ℂ) *
          ((((horizNorm k l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Q t) := by ring
    _ = -(1 / 4 : ℂ) * ((movingSymbolDeriv t k η l : ℂ) * (movingSymbol t k η l : ℂ)⁻¹) *
          ((((horizNorm k l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Q t) +
        (β : ℂ) * (horizNorm k l : ℂ) *
          (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((((horizNorm k l) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            (((movingSymbol t k η l) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Θ t) -
        (ν : ℂ) * (movingSymbol t k η l : ℂ) *
          ((((horizNorm k l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Q t) := by
        rw [hkl_rpow_c, hp_rpow2_c]
        ring

/-- Symmetrized evolution equation for $\Gamma(t)$ (`eq:simT`):
$\partial_t \Gamma - \frac{1}{4}\frac{p'}{p} \Gamma + \beta |k,l| p^{-1/2} G = -\kappa p \Gamma$. -/
theorem hasDerivAt_symGamma {β κ : ℝ} {k : ℤ} (hk : k ≠ 0) {η : ℝ} {l : ℤ}
    {Q Θ : ℝ → ℂ} {t : ℝ}
    (hΘ : HasDerivAt Θ
      (-(β : ℂ) * ((movingSymbol t k η l)⁻¹ : ℂ) * Q t -
        (κ : ℂ) * (movingSymbol t k η l : ℂ) * Θ t) t) :
    HasDerivAt (symGamma k η l Θ)
      ((1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) *
          symGamma k η l Θ t -
        (β : ℂ) * (horizNorm k l : ℂ) *
          (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * symG k η l Q t -
        (κ : ℂ) * (movingSymbol t k η l : ℂ) * symGamma k η l Θ t) t := by
  have hkl : 0 < horizNorm k l := horizNorm_pos_of_ne_zero hk l
  have hp : 0 < movingSymbol t k η l := movingSymbol_pos_of_ne_zero t hk η l
  have hpow : HasDerivAt
      (fun s : ℝ ↦
        (((horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol s k η l) ^ (1 / 4 : ℝ) : ℝ) : ℂ))
      ((((horizNorm k l) ^ (1 / 2 : ℝ) *
        ((1 / 4 : ℝ) * (movingSymbol t k η l) ^ (1 / 4 - 1 : ℝ) *
          movingSymbolDeriv t k η l) : ℝ) : ℂ)) t :=
    hasDerivAt_ofReal_comp ((hasDerivAt_movingSymbol_rpow t hk η l (1 / 4 : ℝ)).const_mul _)
  have hprod := hpow.mul hΘ
  refine hprod.congr_deriv ?_
  rw [symG_def, symGamma_def]
  have hkl_rpow : (horizNorm k l) ^ (1 / 2 : ℝ) =
      horizNorm k l * (horizNorm k l) ^ (-(1 / 2 : ℝ)) := by
    have : (1 / 2 : ℝ) = 1 + -(1 / 2 : ℝ) := by norm_num
    conv_lhs => rw [this, Real.rpow_add hkl, Real.rpow_one]
  have hp_rpow1 : (movingSymbol t k η l) ^ (1 / 4 - 1 : ℝ) =
      (movingSymbol t k η l) ^ (1 / 4 : ℝ) * (movingSymbol t k η l)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_neg_one]
  have hp_rpow2 : (movingSymbol t k η l) ^ (1 / 4 : ℝ) * (movingSymbol t k η l)⁻¹ =
      (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) * (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hp, ← Real.rpow_add hp]
    norm_num
  have hkl_rpow_c : (((horizNorm k l) ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      (horizNorm k l : ℂ) * (((horizNorm k l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    exact_mod_cast hkl_rpow
  have hp_rpow1_c : (((movingSymbol t k η l) ^ (1 / 4 - 1 : ℝ) : ℝ) : ℂ) =
      (((movingSymbol t k η l) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((movingSymbol t k η l : ℂ))⁻¹ := by
    exact_mod_cast hp_rpow1
  have hp_rpow2_c :
      (((movingSymbol t k η l) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((movingSymbol t k η l : ℂ))⁻¹ =
      (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
    exact_mod_cast hp_rpow2
  simp only [Complex.ofReal_mul, Complex.ofReal_div]
  rw [hp_rpow1_c]
  push_cast
  calc
    (((horizNorm k l) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((1 / 4 : ℂ) * ((((movingSymbol t k η l) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          (movingSymbol t k η l : ℂ)⁻¹) * (movingSymbolDeriv t k η l : ℂ)) * Θ t +
      (((horizNorm k l) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (((movingSymbol t k η l) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        (-(β : ℂ) * (movingSymbol t k η l : ℂ)⁻¹ * Q t -
          (κ : ℂ) * (movingSymbol t k η l : ℂ) * Θ t)
      = (1 / 4 : ℂ) * ((movingSymbolDeriv t k η l : ℂ) * (movingSymbol t k η l : ℂ)⁻¹) *
          ((((horizNorm k l) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            (((movingSymbol t k η l) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Θ t) -
        (β : ℂ) * (((horizNorm k l) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ((((movingSymbol t k η l) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (movingSymbol t k η l : ℂ)⁻¹) * Q t -
        (κ : ℂ) * (movingSymbol t k η l : ℂ) *
          ((((horizNorm k l) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            (((movingSymbol t k η l) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Θ t) := by ring
    _ = (1 / 4 : ℂ) * ((movingSymbolDeriv t k η l : ℂ) * (movingSymbol t k η l : ℂ)⁻¹) *
          ((((horizNorm k l) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            (((movingSymbol t k η l) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Θ t) -
        (β : ℂ) * (horizNorm k l : ℂ) *
          (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((((horizNorm k l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Q t) -
        (κ : ℂ) * (movingSymbol t k η l : ℂ) *
          ((((horizNorm k l) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            (((movingSymbol t k η l) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Θ t) := by
        rw [hkl_rpow_c, hp_rpow2_c]
        ring

/-! ### Auxiliary ratio $r(t) = \frac{p'(t)}{|k,l| p(t)^{1/2}}$, energy functional,
and coercivity -/

/-- The dimensionless shear-angle ratio
$r(t) := \frac{p'(t, k, \eta, l)}{|k,l| p(t, k, \eta, l)^{1/2}} =
\frac{-2k(\eta - kt)}{|k,l| \sqrt{p(t, k, \eta, l)}}$. -/
noncomputable def symbolAngleRatio (t : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) : ℝ :=
  movingSymbolDeriv t k η l / (horizNorm k l * Real.sqrt (movingSymbol t k η l))

/-- Unfolding lemma for `symbolAngleRatio`. -/
theorem symbolAngleRatio_def (t : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) :
    symbolAngleRatio t k η l =
      movingSymbolDeriv t k η l / (horizNorm k l * Real.sqrt (movingSymbol t k η l)) :=
  rfl

/-- Uniform bound $|r(t)| \le 2$ for $k \neq 0$ (line 265 of `CZDZ-Linear3DBoussinesq.tex`). -/
theorem abs_symbolAngleRatio_le_two (t : ℝ) {k : ℤ} (hk : k ≠ 0) (η : ℝ) (l : ℤ) :
    |symbolAngleRatio t k η l| ≤ 2 := by
  have hden : 0 < horizNorm k l * Real.sqrt (movingSymbol t k η l) :=
    mul_pos (horizNorm_pos_of_ne_zero hk l)
      (Real.sqrt_pos.mpr (movingSymbol_pos_of_ne_zero t hk η l))
  rw [symbolAngleRatio_def, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  linarith [abs_movingSymbolDeriv_le t k η l]

/-- Exact derivative of `symbolAngleRatio`:
$\partial_t \left(\frac{p'}{|k,l| p^{1/2}}\right) = \frac{2 k^2 |k,l|}{p^{3/2}} \ge 0$. -/
theorem hasDerivAt_symbolAngleRatio (t : ℝ) {k : ℤ} (hk : k ≠ 0) (η : ℝ) (l : ℤ) :
    HasDerivAt (fun s : ℝ ↦ symbolAngleRatio s k η l)
      (2 * (k : ℝ) ^ 2 * horizNorm k l /
        (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l)))
      t := by
  have hkl : 0 < horizNorm k l := horizNorm_pos_of_ne_zero hk l
  have hp : 0 < movingSymbol t k η l := movingSymbol_pos_of_ne_zero t hk η l
  have hsqrt_pos : 0 < Real.sqrt (movingSymbol t k η l) := Real.sqrt_pos.mpr hp
  have hnum : HasDerivAt (fun s : ℝ ↦ movingSymbolDeriv s k η l) (2 * (k : ℝ) ^ 2) t := by
    simp only [movingSymbolDeriv_def]
    have hid : HasDerivAt (fun s : ℝ ↦ η - (k : ℝ) * s) (-(k : ℝ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (k : ℝ)).const_sub η
    convert hid.const_mul (-2 * (k : ℝ)) using 1
    ring
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (movingSymbol s k η l))
      (movingSymbolDeriv t k η l / (2 * Real.sqrt (movingSymbol t k η l))) t := by
    have hr := hasDerivAt_movingSymbol_rpow t hk η l (1 / 2 : ℝ)
    have hfn : (fun s : ℝ ↦ (movingSymbol s k η l) ^ (1 / 2 : ℝ)) =
        (fun s : ℝ ↦ Real.sqrt (movingSymbol s k η l)) := by
      ext s
      rw [Real.sqrt_eq_rpow]
    rw [hfn] at hr
    refine hr.congr_deriv ?_
    have hpow_half : (movingSymbol t k η l) ^ ((1 / 2 : ℝ) - 1) =
        (Real.sqrt (movingSymbol t k η l))⁻¹ := by
      have : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [this, Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
    rw [hpow_half]
    ring
  have hden : HasDerivAt (fun s : ℝ ↦ horizNorm k l * Real.sqrt (movingSymbol s k η l))
      (horizNorm k l * (movingSymbolDeriv t k η l / (2 * Real.sqrt (movingSymbol t k η l)))) t :=
    hsqrt.const_mul _
  have hdiv := hnum.div hden (ne_of_gt (mul_pos hkl hsqrt_pos))
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt (movingSymbol t k η l) ^ 2 = movingSymbol t k η l := Real.sq_sqrt hp.le
  have hkl_sq : horizNorm k l ^ 2 = (k : ℝ) ^ 2 + (l : ℝ) ^ 2 := horizNorm_sq k l
  rw [movingSymbol_def, movingSymbolDeriv_def] at *
  field_simp [ne_of_gt hkl, ne_of_gt hsqrt_pos, ne_of_gt hp]
  nlinarith [hsq, hkl_sq]

/-- Nonnegativity of the time derivative of `symbolAngleRatio`:
$s \mapsto \frac{p'(s)}{|k,l| p(s)^{1/2}}$ is monotone nondecreasing in $s$. -/
theorem deriv_symbolAngleRatio_nonneg (t : ℝ) {k : ℤ} (hk : k ≠ 0) (η : ℝ) (l : ℤ) :
    0 ≤ 2 * (k : ℝ) ^ 2 * horizNorm k l /
      (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l)) := by
  have hkl : 0 < horizNorm k l := horizNorm_pos_of_ne_zero hk l
  have hp : 0 < movingSymbol t k η l := movingSymbol_pos_of_ne_zero t hk η l
  positivity

/-- The augmented pointwise energy functional (`def:pointwise-functional-Couette`, eq. (2.13)):
$\mathsf{E}(t) = \frac{1}{2}\left[|G(t)|^2 + |\Gamma(t)|^2 -
\frac{1}{2\beta} \frac{p'}{|k,l|p^{1/2}} \mathrm{Re}(G(t)\overline{\Gamma(t)})\right]$. -/
noncomputable def pointwiseEnergy (β : ℝ) (k : ℤ) (η : ℝ) (l : ℤ)
    (G Γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2 -
      (1 / (2 * β)) * symbolAngleRatio t k η l * (G t * starRingEnd ℂ (Γ t)).re)

/-- Unfolding lemma for `pointwiseEnergy`. -/
theorem pointwiseEnergy_def (β : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) (G Γ : ℝ → ℂ) (t : ℝ) :
    pointwiseEnergy β k η l G Γ t =
      (1 / 2 : ℝ) *
        (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2 -
          (1 / (2 * β)) * symbolAngleRatio t k η l * (G t * starRingEnd ℂ (Γ t)).re) :=
  rfl

/-- Cauchy–Schwarz / AM–GM bound
$|\mathrm{Re}(z \overline{w})| \le \frac{1}{2}(|z|^2 + |w|^2)$
for complex numbers $z, w \in \mathbb{C}$. -/
theorem abs_re_mul_conj_le (z w : ℂ) :
    |(z * starRingEnd ℂ w).re| ≤ (1 / 2 : ℝ) * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  calc
    |(z * starRingEnd ℂ w).re| ≤ ‖z * starRingEnd ℂ w‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ * ‖w‖ := by rw [norm_mul, norm_conj]
    _ ≤ (1 / 2 : ℝ) * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

/-- Coercivity of `pointwiseEnergy` for $\beta > 1/2$ and $k \neq 0$ (`eq:coercive-pointwise`):
$\frac{1}{2}\left(1 - \frac{1}{2\beta}\right)(|G(t)|^2 + |\Gamma(t)|^2) \le \mathsf{E}(t) \le
\frac{1}{2}\left(1 + \frac{1}{2\beta}\right)(|G(t)|^2 + |\Gamma(t)|^2)$. -/
theorem pointwiseEnergy_coercive {β : ℝ} (hβ : 1 / 2 < β) {k : ℤ} (hk : k ≠ 0)
    (η : ℝ) (l : ℤ) (G Γ : ℝ → ℂ) (t : ℝ) :
    (1 / 2 : ℝ) * (1 - 1 / (2 * β)) * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) ≤
      pointwiseEnergy β k η l G Γ t ∧
    pointwiseEnergy β k η l G Γ t ≤
      (1 / 2 : ℝ) * (1 + 1 / (2 * β)) * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) := by
  have hβ_pos : 0 < 2 * β := by linarith
  have hr : |symbolAngleRatio t k η l| ≤ 2 := abs_symbolAngleRatio_le_two t hk η l
  have hre : |(G t * starRingEnd ℂ (Γ t)).re| ≤ (1 / 2 : ℝ) * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) :=
    abs_re_mul_conj_le (G t) (Γ t)
  have hcross :
      |(1 / (2 * β)) * symbolAngleRatio t k η l * (G t * starRingEnd ℂ (Γ t)).re| ≤
        (1 / (2 * β)) * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hβ_pos)]
    have hmul : |symbolAngleRatio t k η l| * |(G t * starRingEnd ℂ (Γ t)).re| ≤
        2 * ((1 / 2 : ℝ) * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2)) := by
      gcongr
    calc
      (1 / (2 * β)) * |symbolAngleRatio t k η l| * |(G t * starRingEnd ℂ (Γ t)).re|
        = (1 / (2 * β)) * (|symbolAngleRatio t k η l| * |(G t * starRingEnd ℂ (Γ t)).re|) := by
          ring
      _ ≤ (1 / (2 * β)) * (2 * ((1 / 2 : ℝ) * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2))) := by gcongr
      _ = (1 / (2 * β)) * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) := by ring
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hcross
  rw [pointwiseEnergy_def]
  constructor <;> linarith

/-- Nonnegativity of `pointwiseEnergy` when $\beta > 1/2$ and $k \neq 0$. -/
theorem pointwiseEnergy_nonneg {β : ℝ} (hβ : 1 / 2 < β) {k : ℤ} (hk : k ≠ 0)
    (η : ℝ) (l : ℤ) (G Γ : ℝ → ℂ) (t : ℝ) :
    0 ≤ pointwiseEnergy β k η l G Γ t := by
  have h1 : 0 ≤ 1 - 1 / (2 * β) := by
    have : 1 / (2 * β) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have h2 : 0 ≤ ‖G t‖ ^ 2 + ‖Γ t‖ ^ 2 := by positivity
  exact le_trans (by positivity) (pointwiseEnergy_coercive hβ hk η l G Γ t).1

/-! ### Exact energy derivative identity and differential inequality -/

/-- Exact time derivative of $\|z(t)\|^2$ for a differentiable curve
$z : \mathbb{R} \to \mathbb{C}$:
$\frac{\mathrm{d}}{\mathrm{d}t} \|z(t)\|^2 = 2 \mathrm{Re}(z'(t) \overline{z(t)})$. -/
theorem hasDerivAt_norm_sq_complex {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s : ℝ ↦ ‖z s‖ ^ 2) (2 * (z' * starRingEnd ℂ (z t)).re) t := by
  have hprod := hz.mul (hasDerivAt_conj_comp hz)
  have hre := hasDerivAt_re_comp hprod
  have heq : (fun s : ℝ ↦ (z s * starRingEnd ℂ (z s)).re) = (fun s : ℝ ↦ ‖z s‖ ^ 2) := by
    ext s
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change HasDerivAt (fun s : ℝ ↦ (z s * starRingEnd ℂ (z s)).re) _ t at hre
  rw [heq] at hre
  refine hre.congr_deriv ?_
  have hconj_eq : (z t * starRingEnd ℂ z').re = (z' * starRingEnd ℂ (z t)).re := by
    have : starRingEnd ℂ (z t * starRingEnd ℂ z') = z' * starRingEnd ℂ (z t) := by
      simp [mul_comm]
    rw [← Complex.conj_re, this]
  rw [Complex.add_re, hconj_eq, two_mul]

/-- Exact time derivative of the augmented energy functional (`eq:energqueq1`, line 289):
$\frac{\mathrm{d}}{\mathrm{d}t} \mathsf{E}(t) = -\frac{1}{4\beta}\partial_t r(t)
\mathrm{Re}(G\overline{\Gamma}) - \nu p \|G\|^2 - \kappa p \|\Gamma\|^2 +
\frac{\nu + \kappa}{4\beta} r(t) p \mathrm{Re}(G\overline{\Gamma})$. -/
theorem hasDerivAt_pointwiseEnergy {β ν κ : ℝ} (hβ : β ≠ 0) {k : ℤ} (hk : k ≠ 0)
    {η : ℝ} {l : ℤ} {G Γ : ℝ → ℂ} {t : ℝ}
    (hG : HasDerivAt G
      (-(1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) * G t +
        (β : ℂ) * (horizNorm k l : ℂ) *
          (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Γ t -
        (ν : ℂ) * (movingSymbol t k η l : ℂ) * G t) t)
    (hΓ : HasDerivAt Γ
      ((1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) * Γ t -
        (β : ℂ) * (horizNorm k l : ℂ) *
          (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * G t -
        (κ : ℂ) * (movingSymbol t k η l : ℂ) * Γ t) t) :
    HasDerivAt (pointwiseEnergy β k η l G Γ)
      (-(1 / (4 * β)) *
          (2 * (k : ℝ) ^ 2 * horizNorm k l /
            (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l))) *
          (G t * starRingEnd ℂ (Γ t)).re -
        ν * movingSymbol t k η l * ‖G t‖ ^ 2 -
        κ * movingSymbol t k η l * ‖Γ t‖ ^ 2 +
        ((ν + κ) / (4 * β)) * symbolAngleRatio t k η l * movingSymbol t k η l *
          (G t * starRingEnd ℂ (Γ t)).re) t := by
  have hkl : 0 < horizNorm k l := horizNorm_pos_of_ne_zero hk l
  have hkl_ne : horizNorm k l ≠ 0 := ne_of_gt hkl
  have hp : 0 < movingSymbol t k η l := movingSymbol_pos_of_ne_zero t hk η l
  have hp_ne : movingSymbol t k η l ≠ 0 := ne_of_gt hp
  have hsqrt_ne : Real.sqrt (movingSymbol t k η l) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hG_sq := hasDerivAt_norm_sq_complex hG
  have hΓ_sq := hasDerivAt_norm_sq_complex hΓ
  have hcross_c := hG.mul (hasDerivAt_conj_comp hΓ)
  have hcross_re := hasDerivAt_re_comp hcross_c
  have hr_deriv := hasDerivAt_symbolAngleRatio t hk η l
  have hterm3 := (hr_deriv.const_mul (1 / (2 * β))).mul hcross_re
  have htot := ((hG_sq.add hΓ_sq).sub hterm3).const_mul (1 / 2 : ℝ)
  refine htot.congr_deriv ?_
  have hG_re :
      ((-(1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) * G t +
        (β : ℂ) * (horizNorm k l : ℂ) *
          (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Γ t -
        (ν : ℂ) * (movingSymbol t k η l : ℂ) * G t) * starRingEnd ℂ (G t)).re =
      -(1 / 4 : ℝ) * (movingSymbolDeriv t k η l / movingSymbol t k η l) * ‖G t‖ ^ 2 +
        β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) *
          (Γ t * starRingEnd ℂ (G t)).re -
        ν * movingSymbol t k η l * ‖G t‖ ^ 2 := by
    have hmul :
        (-(1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) * G t +
          (β : ℂ) * (horizNorm k l : ℂ) *
            (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Γ t -
          (ν : ℂ) * (movingSymbol t k η l : ℂ) * G t) * starRingEnd ℂ (G t) =
        ((-(1 / 4 : ℝ) * (movingSymbolDeriv t k η l / movingSymbol t k η l) : ℝ) : ℂ) *
            (G t * starRingEnd ℂ (G t)) +
          ((β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (Γ t * starRingEnd ℂ (G t)) -
          ((ν * movingSymbol t k η l : ℝ) : ℂ) * (G t * starRingEnd ℂ (G t)) := by
      push_cast
      ring
    rw [hmul, Complex.sub_re, Complex.add_re]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_im, sq]
  have hΓ_re :
      (((1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) * Γ t -
        (β : ℂ) * (horizNorm k l : ℂ) *
          (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * G t -
        (κ : ℂ) * (movingSymbol t k η l : ℂ) * Γ t) * starRingEnd ℂ (Γ t)).re =
      (1 / 4 : ℝ) * (movingSymbolDeriv t k η l / movingSymbol t k η l) * ‖Γ t‖ ^ 2 -
        β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) *
          (G t * starRingEnd ℂ (Γ t)).re -
        κ * movingSymbol t k η l * ‖Γ t‖ ^ 2 := by
    have hmul :
        ((1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) * Γ t -
          (β : ℂ) * (horizNorm k l : ℂ) *
            (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * G t -
          (κ : ℂ) * (movingSymbol t k η l : ℂ) * Γ t) * starRingEnd ℂ (Γ t) =
        (((1 / 4 : ℝ) * (movingSymbolDeriv t k η l / movingSymbol t k η l) : ℝ) : ℂ) *
            (Γ t * starRingEnd ℂ (Γ t)) -
          ((β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (G t * starRingEnd ℂ (Γ t)) -
          ((κ * movingSymbol t k η l : ℝ) : ℂ) * (Γ t * starRingEnd ℂ (Γ t)) := by
      push_cast
      ring
    rw [hmul, Complex.sub_re, Complex.sub_re]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_im, sq]
  have hsym_re : (Γ t * starRingEnd ℂ (G t)).re = (G t * starRingEnd ℂ (Γ t)).re := by
    have : starRingEnd ℂ (Γ t * starRingEnd ℂ (G t)) = G t * starRingEnd ℂ (Γ t) := by
      simp [mul_comm]
    rw [← Complex.conj_re, this]
  have hcross_deriv_re :
      ((-(1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) * G t +
        (β : ℂ) * (horizNorm k l : ℂ) *
          (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Γ t -
        (ν : ℂ) * (movingSymbol t k η l : ℂ) * G t) * starRingEnd ℂ (Γ t) +
      G t * starRingEnd ℂ
        ((1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) * Γ t -
          (β : ℂ) * (horizNorm k l : ℂ) *
            (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * G t -
          (κ : ℂ) * (movingSymbol t k η l : ℂ) * Γ t)).re =
      β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) * (‖Γ t‖ ^ 2 - ‖G t‖ ^ 2) -
        (ν + κ) * movingSymbol t k η l * (G t * starRingEnd ℂ (Γ t)).re := by
    have hconj_expand :
        starRingEnd ℂ
          ((1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) * Γ t -
            (β : ℂ) * (horizNorm k l : ℂ) *
              (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * G t -
            (κ : ℂ) * (movingSymbol t k η l : ℂ) * Γ t) =
        (1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) *
            starRingEnd ℂ (Γ t) -
          (β : ℂ) * (horizNorm k l : ℂ) *
            (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * starRingEnd ℂ (G t) -
          (κ : ℂ) * (movingSymbol t k η l : ℂ) * starRingEnd ℂ (Γ t) := by
      simp [map_ofNat]
    rw [hconj_expand]
    have hcombine :
        (-(1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) * G t +
          (β : ℂ) * (horizNorm k l : ℂ) *
            (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Γ t -
          (ν : ℂ) * (movingSymbol t k η l : ℂ) * G t) * starRingEnd ℂ (Γ t) +
        G t * ((1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) *
            starRingEnd ℂ (Γ t) -
          (β : ℂ) * (horizNorm k l : ℂ) *
            (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * starRingEnd ℂ (G t) -
          (κ : ℂ) * (movingSymbol t k η l : ℂ) * starRingEnd ℂ (Γ t)) =
        ((β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (Γ t * starRingEnd ℂ (Γ t) - G t * starRingEnd ℂ (G t)) -
          (((ν + κ) * movingSymbol t k η l : ℝ) : ℂ) * (G t * starRingEnd ℂ (Γ t)) := by
      push_cast
      ring
    rw [hcombine, Complex.sub_re]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_im, sq]
  rw [hG_re, hΓ_re, hcross_deriv_re, hsym_re]
  have hcancel :
      (1 / (4 * β)) * symbolAngleRatio t k η l *
          (β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ))) =
        (1 / 4 : ℝ) * (movingSymbolDeriv t k η l / movingSymbol t k η l) := by
    rw [symbolAngleRatio_def, Real.rpow_neg hp.le, Real.sqrt_eq_rpow]
    have hpow_pos : 0 < (movingSymbol t k η l) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hp _
    have hsq : ((movingSymbol t k η l) ^ (1 / 2 : ℝ)) ^ 2 = movingSymbol t k η l := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
      norm_num
    field_simp [hβ, hkl_ne, ne_of_gt hpow_pos, hp_ne]
    rw [hsq]
  calc
    (1 / 2 : ℝ) *
        (2 * (-(1 / 4 : ℝ) * (movingSymbolDeriv t k η l / movingSymbol t k η l) * ‖G t‖ ^ 2 +
            β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) *
              (G t * starRingEnd ℂ (Γ t)).re -
            ν * movingSymbol t k η l * ‖G t‖ ^ 2) +
          2 * ((1 / 4 : ℝ) * (movingSymbolDeriv t k η l / movingSymbol t k η l) * ‖Γ t‖ ^ 2 -
            β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) *
              (G t * starRingEnd ℂ (Γ t)).re -
            κ * movingSymbol t k η l * ‖Γ t‖ ^ 2) -
          (1 / (2 * β) *
              (2 * (k : ℝ) ^ 2 * horizNorm k l /
                (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l))) *
              (G t * starRingEnd ℂ (Γ t)).re +
            1 / (2 * β) * symbolAngleRatio t k η l *
              (β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) *
                  (‖Γ t‖ ^ 2 - ‖G t‖ ^ 2) -
                (ν + κ) * movingSymbol t k η l * (G t * starRingEnd ℂ (Γ t)).re)))
      = ((1 / 4 : ℝ) * (movingSymbolDeriv t k η l / movingSymbol t k η l) -
          (1 / (4 * β)) * symbolAngleRatio t k η l *
            (β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)))) *
          (‖Γ t‖ ^ 2 - ‖G t‖ ^ 2) +
        (-(1 / (4 * β)) *
            (2 * (k : ℝ) ^ 2 * horizNorm k l /
              (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l))) *
            (G t * starRingEnd ℂ (Γ t)).re -
          ν * movingSymbol t k η l * ‖G t‖ ^ 2 -
          κ * movingSymbol t k η l * ‖Γ t‖ ^ 2 +
          ((ν + κ) / (4 * β)) * symbolAngleRatio t k η l * movingSymbol t k η l *
            (G t * starRingEnd ℂ (Γ t)).re) := by ring
    _ = -(1 / (4 * β)) *
          (2 * (k : ℝ) ^ 2 * horizNorm k l /
            (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l))) *
          (G t * starRingEnd ℂ (Γ t)).re -
        ν * movingSymbol t k η l * ‖G t‖ ^ 2 -
        κ * movingSymbol t k η l * ‖Γ t‖ ^ 2 +
        ((ν + κ) / (4 * β)) * symbolAngleRatio t k η l * movingSymbol t k η l *
          (G t * starRingEnd ℂ (Γ t)).re := by
        rw [hcancel, sub_self, zero_mul, zero_add]

/-- Differential energy inequality (eq. (2.23), line 302):
$\frac{\mathrm{d}}{\mathrm{d}t}\mathsf{E}(t) \le \left(\frac{1}{2(2\beta-1)}\partial_t r(t) -
\frac{4\beta}{2\beta+1}\lambda_{\nu,\kappa} p(t)\right)\mathsf{E}(t)$. -/
theorem deriv_pointwiseEnergy_le {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1) {k : ℤ} (hk : k ≠ 0) (η : ℝ) (l : ℤ)
    (G Γ : ℝ → ℂ) (t : ℝ) :
    -(1 / (4 * β)) *
        (2 * (k : ℝ) ^ 2 * horizNorm k l /
          (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l))) *
        (G t * starRingEnd ℂ (Γ t)).re -
      ν * movingSymbol t k η l * ‖G t‖ ^ 2 -
      κ * movingSymbol t k η l * ‖Γ t‖ ^ 2 +
      ((ν + κ) / (4 * β)) * symbolAngleRatio t k η l * movingSymbol t k η l *
        (G t * starRingEnd ℂ (Γ t)).re ≤
    ((1 / (2 * (2 * β - 1))) *
        (2 * (k : ℝ) ^ 2 * horizNorm k l /
          (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l))) -
      (4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbol t k η l) *
      pointwiseEnergy β k η l G Γ t := by
  have hβ_pos : 0 < β := by linarith
  have h2β1 : 0 < 2 * β - 1 := by linarith
  have h2βp1 : 0 < 2 * β + 1 := by linarith
  have hp : 0 < movingSymbol t k η l := movingSymbol_pos_of_ne_zero t hk η l
  have hr' : 0 ≤ 2 * (k : ℝ) ^ 2 * horizNorm k l /
      (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l)) :=
    deriv_symbolAngleRatio_nonneg t hk η l
  have hre : |(G t * starRingEnd ℂ (Γ t)).re| ≤ (1 / 2 : ℝ) * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) :=
    abs_re_mul_conj_le (G t) (Γ t)
  obtain ⟨hcoerc_low, hcoerc_high⟩ := pointwiseEnergy_coercive hβ hk η l G Γ t
  have hsum_le_E : (1 / 2 : ℝ) * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) ≤
      (2 * β / (2 * β - 1)) * pointwiseEnergy β k η l G Γ t := by
    have hcoeff : (1 / 2 : ℝ) * (1 - 1 / (2 * β)) = (2 * β - 1) / (4 * β) := by
      field_simp [ne_of_gt hβ_pos]
      ring
    rw [hcoeff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hcoerc_low
    rw [mul_comm (2 * β / (2 * β - 1)), ← mul_div_assoc, le_div_iff₀ h2β1]
    linarith
  have hterm1 :
      -(1 / (4 * β)) *
          (2 * (k : ℝ) ^ 2 * horizNorm k l /
            (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l))) *
          (G t * starRingEnd ℂ (Γ t)).re ≤
        (1 / (2 * (2 * β - 1))) *
          (2 * (k : ℝ) ^ 2 * horizNorm k l /
            (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l))) *
          pointwiseEnergy β k η l G Γ t := by
    have hre1 : -(G t * starRingEnd ℂ (Γ t)).re ≤
        (2 * β / (2 * β - 1)) * pointwiseEnergy β k η l G Γ t :=
      (neg_le_abs _).trans (hre.trans hsum_le_E)
    calc
      -(1 / (4 * β)) *
          (2 * (k : ℝ) ^ 2 * horizNorm k l /
            (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l))) *
          (G t * starRingEnd ℂ (Γ t)).re
        = (1 / (4 * β)) *
            (2 * (k : ℝ) ^ 2 * horizNorm k l /
              (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l))) *
            (-(G t * starRingEnd ℂ (Γ t)).re) := by ring
      _ ≤ (1 / (4 * β)) *
            (2 * (k : ℝ) ^ 2 * horizNorm k l /
              (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l))) *
            ((2 * β / (2 * β - 1)) * pointwiseEnergy β k η l G Γ t) := by
          gcongr
      _ = (1 / (2 * (2 * β - 1))) *
            (2 * (k : ℝ) ^ 2 * horizNorm k l /
              (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l))) *
            pointwiseEnergy β k η l G Γ t := by
          field_simp [ne_of_gt hβ_pos, ne_of_gt h2β1]
          ring
  have hcross2 :
      ((ν + κ) / (4 * β)) * symbolAngleRatio t k η l * movingSymbol t k η l *
          (G t * starRingEnd ℂ (Γ t)).re ≤
        ((ν + κ) / (4 * β)) * movingSymbol t k η l * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) := by
    have hr_abs : |symbolAngleRatio t k η l| ≤ 2 := abs_symbolAngleRatio_le_two t hk η l
    have habs :
        |((ν + κ) / (4 * β)) * symbolAngleRatio t k η l * movingSymbol t k η l *
            (G t * starRingEnd ℂ (Γ t)).re| ≤
          ((ν + κ) / (4 * β)) * movingSymbol t k η l * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (ν + κ) / (4 * β)),
        abs_of_pos hp]
      calc
        ((ν + κ) / (4 * β)) * |symbolAngleRatio t k η l| * movingSymbol t k η l *
            |(G t * starRingEnd ℂ (Γ t)).re|
          ≤ ((ν + κ) / (4 * β)) * 2 * movingSymbol t k η l *
              ((1 / 2 : ℝ) * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2)) := by gcongr
        _ = ((ν + κ) / (4 * β)) * movingSymbol t k η l * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) := by ring
    exact (le_abs_self _).trans habs
  have hlam := enhancedRate_eq_min hβ hν hκ
  have hlam_pos : 0 < enhancedRate β ν κ := enhancedRate_pos hβ hν hκ hratio
  have hlam_le_ν : enhancedRate β ν κ ≤ ν - (ν + κ) / (4 * β) := by
    rw [hlam]; exact min_le_left _ _
  have hlam_le_κ : enhancedRate β ν κ ≤ κ - (ν + κ) / (4 * β) := by
    rw [hlam]; exact min_le_right _ _
  have hdiss :
      -ν * movingSymbol t k η l * ‖G t‖ ^ 2 - κ * movingSymbol t k η l * ‖Γ t‖ ^ 2 +
          ((ν + κ) / (4 * β)) * movingSymbol t k η l * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) ≤
        -(4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbol t k η l *
          pointwiseEnergy β k η l G Γ t := by
    have hd1 :
        -ν * movingSymbol t k η l * ‖G t‖ ^ 2 - κ * movingSymbol t k η l * ‖Γ t‖ ^ 2 +
            ((ν + κ) / (4 * β)) * movingSymbol t k η l * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) ≤
          -enhancedRate β ν κ * movingSymbol t k η l * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) := by
      have hG_part : -ν * movingSymbol t k η l * ‖G t‖ ^ 2 +
          ((ν + κ) / (4 * β)) * movingSymbol t k η l * ‖G t‖ ^ 2 ≤
          -enhancedRate β ν κ * movingSymbol t k η l * ‖G t‖ ^ 2 := by
        have hstep : enhancedRate β ν κ * (movingSymbol t k η l * ‖G t‖ ^ 2) ≤
            (ν - (ν + κ) / (4 * β)) * (movingSymbol t k η l * ‖G t‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hlam_le_ν (by positivity)
        linarith
      have hΓ_part : -κ * movingSymbol t k η l * ‖Γ t‖ ^ 2 +
          ((ν + κ) / (4 * β)) * movingSymbol t k η l * ‖Γ t‖ ^ 2 ≤
          -enhancedRate β ν κ * movingSymbol t k η l * ‖Γ t‖ ^ 2 := by
        have hstep : enhancedRate β ν κ * (movingSymbol t k η l * ‖Γ t‖ ^ 2) ≤
            (κ - (ν + κ) / (4 * β)) * (movingSymbol t k η l * ‖Γ t‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hlam_le_κ (by positivity)
        linarith
      linarith
    have hd2 :
        pointwiseEnergy β k η l G Γ t * (4 * β) ≤
          (2 * β + 1) * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) := by
      have hcoeff : (1 / 2 : ℝ) * (1 + 1 / (2 * β)) = (2 * β + 1) / (4 * β) := by
        field_simp [ne_of_gt hβ_pos]
        ring
      rw [hcoeff, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hcoerc_high
      exact hcoerc_high
    have hd3 : (4 * β / (2 * β + 1)) * pointwiseEnergy β k η l G Γ t ≤
        ‖G t‖ ^ 2 + ‖Γ t‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h2βp1]
      linarith
    have hd4 :
        -enhancedRate β ν κ * movingSymbol t k η l * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) ≤
          -enhancedRate β ν κ * movingSymbol t k η l *
            ((4 * β / (2 * β + 1)) * pointwiseEnergy β k η l G Γ t) := by
      have : enhancedRate β ν κ * movingSymbol t k η l *
          ((4 * β / (2 * β + 1)) * pointwiseEnergy β k η l G Γ t) ≤
          enhancedRate β ν κ * movingSymbol t k η l * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) := by
        gcongr
      linarith
    calc
      -ν * movingSymbol t k η l * ‖G t‖ ^ 2 - κ * movingSymbol t k η l * ‖Γ t‖ ^ 2 +
          ((ν + κ) / (4 * β)) * movingSymbol t k η l * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2)
        ≤ -enhancedRate β ν κ * movingSymbol t k η l * (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2) := hd1
      _ ≤ -enhancedRate β ν κ * movingSymbol t k η l *
            ((4 * β / (2 * β + 1)) * pointwiseEnergy β k η l G Γ t) := hd4
      _ = -(4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbol t k η l *
            pointwiseEnergy β k η l G Γ t := by ring
  have hdist :
      ((1 / (2 * (2 * β - 1))) *
          (2 * (k : ℝ) ^ 2 * horizNorm k l /
            (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l))) -
        (4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbol t k η l) *
        pointwiseEnergy β k η l G Γ t =
      (1 / (2 * (2 * β - 1))) *
          (2 * (k : ℝ) ^ 2 * horizNorm k l /
            (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l))) *
          pointwiseEnergy β k η l G Γ t -
        (4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbol t k η l *
          pointwiseEnergy β k η l G Γ t := sub_mul _ _ _
  linarith

/-! ### Antiderivative of $p(s)$ and Proposition 2.1 -/

/-- Exact antiderivative $\int_0^t p(s, k, \eta, l)\,\mathrm{d}s$ (`eq:lbintegrp`):
$P(t) := (k^2 + l^2)t + t\left(\left(\eta - \frac{1}{2}kt\right)^2 + \frac{1}{12}k^2 t^2\right)$. -/
noncomputable def movingSymbolIntegral (t : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) : ℝ :=
  ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) * t +
    t * ((η - (1 / 2 : ℝ) * (k : ℝ) * t) ^ 2 + (1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 2)

/-- `movingSymbolIntegral 0 k η l = 0`. -/
@[simp]
theorem movingSymbolIntegral_zero (k : ℤ) (η : ℝ) (l : ℤ) :
    movingSymbolIntegral 0 k η l = 0 := by
  simp [movingSymbolIntegral]

/-- Derivative of `movingSymbolIntegral` with respect to $t$ equals `movingSymbol t k η l`. -/
theorem hasDerivAt_movingSymbolIntegral (t : ℝ) (k : ℤ) (η : ℝ) (l : ℤ) :
    HasDerivAt (fun s : ℝ ↦ movingSymbolIntegral s k η l) (movingSymbol t k η l) t := by
  have heq : (fun s : ℝ ↦ movingSymbolIntegral s k η l) =
      (fun s : ℝ ↦
        ((k : ℝ) ^ 2 + η ^ 2 + (l : ℝ) ^ 2) * s -
          (k : ℝ) * η * (s * s) + (1 / 3 : ℝ) * (k : ℝ) ^ 2 * (s * s * s)) := by
    ext s
    unfold movingSymbolIntegral
    ring
  rw [heq]
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have h1 : HasDerivAt (fun s : ℝ ↦ ((k : ℝ) ^ 2 + η ^ 2 + (l : ℝ) ^ 2) * s)
      (((k : ℝ) ^ 2 + η ^ 2 + (l : ℝ) ^ 2) * 1) t :=
    hid.const_mul _
  have h2 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * η * (s * s))
      ((k : ℝ) * η * (1 * t + t * 1)) t :=
    (hid.mul hid).const_mul _
  have h3 : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * (k : ℝ) ^ 2 * (s * s * s))
      ((1 / 3 : ℝ) * (k : ℝ) ^ 2 * ((1 * t + t * 1) * t + (t * t) * 1)) t :=
    ((hid.mul hid).mul hid).const_mul _
  convert (h1.sub h2).add h3 using 1
  rw [movingSymbol_def]
  ring

/-- Cubic lower bound $\int_0^t p(s)\,\mathrm{d}s \ge \frac{1}{12} k^2 t^3$ for $t \ge 0$
(`eq:lbintegrp`, line 311). -/
theorem movingSymbolIntegral_ge {t : ℝ} (ht : 0 ≤ t) (k : ℤ) (η : ℝ) (l : ℤ) :
    (1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 3 ≤ movingSymbolIntegral t k η l := by
  unfold movingSymbolIntegral
  have h1 : 0 ≤ ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) * t := by positivity
  have h2 : 0 ≤ t * (η - (1 / 2 : ℝ) * (k : ℝ) * t) ^ 2 := by positivity
  calc
    (1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 3
      = t * ((1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 2) := by ring
    _ ≤ ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) * t +
          t * ((η - (1 / 2 : ℝ) * (k : ℝ) * t) ^ 2 + (1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 2) := by
        linarith

/-- Monotonicity of `movingSymbolIntegral` in $t$: for $s \le t$,
`movingSymbolIntegral s k η l ≤ movingSymbolIntegral t k η l`. -/
theorem movingSymbolIntegral_mono {s t : ℝ} (hst : s ≤ t) (k : ℤ) (η : ℝ) (l : ℤ) :
    movingSymbolIntegral s k η l ≤ movingSymbolIntegral t k η l := by
  refine monotone_of_deriv_nonneg
    (fun u ↦ (hasDerivAt_movingSymbolIntegral u k η l).differentiableAt)
    (fun u ↦ ?_) hst
  rw [(hasDerivAt_movingSymbolIntegral u k η l).deriv]
  rw [movingSymbol_def]
  positivity

/-- Grönwall exponential decay of the augmented energy functional (`eq:energybound`, repaired):
$\mathsf{E}(t) \le \exp\left(\frac{2}{2\beta-1}\right)
\exp\left(-\frac{4\beta}{2\beta+1}\lambda_{\nu,\kappa} \int_0^t p(s)\,\mathrm{d}s\right)
\mathsf{E}(0)$. -/
theorem pointwiseEnergy_le_integral {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1) {k : ℤ} (hk : k ≠ 0) {η : ℝ} {l : ℤ}
    {Q Θ : ℝ → ℂ}
    (hQ : ∀ t : ℝ, 0 ≤ t → HasDerivAt Q
      ((β : ℂ) * (horizNormSq k l : ℂ) * Θ t - (ν : ℂ) * (movingSymbol t k η l : ℂ) * Q t) t)
    (hΘ : ∀ t : ℝ, 0 ≤ t → HasDerivAt Θ
      (-(β : ℂ) * ((movingSymbol t k η l)⁻¹ : ℂ) * Q t -
        (κ : ℂ) * (movingSymbol t k η l : ℂ) * Θ t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    pointwiseEnergy β k η l (symG k η l Q) (symGamma k η l Θ) t ≤
      Real.exp (2 / (2 * β - 1)) *
        Real.exp (-(4 * β / (2 * β + 1)) * enhancedRate β ν κ *
          movingSymbolIntegral t k η l) *
        pointwiseEnergy β k η l (symG k η l Q) (symGamma k η l Θ) 0 := by
  have hβ_pos : 0 < β := by linarith
  have h2β1 : 0 < 2 * β - 1 := by linarith
  let E : ℝ → ℝ := pointwiseEnergy β k η l (symG k η l Q) (symGamma k η l Θ)
  let A : ℝ → ℝ := fun s ↦
    (1 / (2 * (2 * β - 1))) * symbolAngleRatio s k η l -
      (4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbolIntegral s k η l
  let Φ : ℝ → ℝ := fun s ↦ E s * Real.exp (-A s)
  have hE_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt E
        (-(1 / (4 * β)) *
            (2 * (k : ℝ) ^ 2 * horizNorm k l /
              (movingSymbol s k η l * Real.sqrt (movingSymbol s k η l))) *
            (symG k η l Q s * starRingEnd ℂ (symGamma k η l Θ s)).re -
          ν * movingSymbol s k η l * ‖symG k η l Q s‖ ^ 2 -
          κ * movingSymbol s k η l * ‖symGamma k η l Θ s‖ ^ 2 +
          ((ν + κ) / (4 * β)) * symbolAngleRatio s k η l * movingSymbol s k η l *
            (symG k η l Q s * starRingEnd ℂ (symGamma k η l Θ s)).re) s := by
    intro s hs
    exact hasDerivAt_pointwiseEnergy (ne_of_gt hβ_pos) hk
      (hasDerivAt_symG hk (hQ s hs)) (hasDerivAt_symGamma hk (hΘ s hs))
  have hA_deriv : ∀ s : ℝ,
      HasDerivAt A
        ((1 / (2 * (2 * β - 1))) *
            (2 * (k : ℝ) ^ 2 * horizNorm k l /
              (movingSymbol s k η l * Real.sqrt (movingSymbol s k η l))) -
          (4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbol s k η l) s := by
    intro s
    exact ((hasDerivAt_symbolAngleRatio s hk η l).const_mul _).sub
      ((hasDerivAt_movingSymbolIntegral s k η l).const_mul _)
  have hΦ_anti : AntitoneOn Φ (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s hs ↦ ((hE_deriv s hs).mul (hA_deriv s).neg.exp).continuousAt.continuousWithinAt)
      (fun s hs ↦ ?_)
      (fun s hs ↦ ?_)
    · rw [interior_Ici] at hs
      exact ((hE_deriv s (le_of_lt hs)).mul (hA_deriv s).neg.exp).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Ici] at hs
      have hs0 : 0 ≤ s := le_of_lt hs
      have hΦs : HasDerivAt Φ _ s := (hE_deriv s hs0).mul (hA_deriv s).neg.exp
      rw [hΦs.deriv]
      have hexp_pos : 0 < Real.exp (-A s) := Real.exp_pos _
      have hineq := deriv_pointwiseEnergy_le hβ hν hκ hratio hk η l
        (symG k η l Q) (symGamma k η l Θ) s
      calc
        (-(1 / (4 * β)) *
              (2 * (k : ℝ) ^ 2 * horizNorm k l /
                (movingSymbol s k η l * Real.sqrt (movingSymbol s k η l))) *
              (symG k η l Q s * starRingEnd ℂ (symGamma k η l Θ s)).re -
            ν * movingSymbol s k η l * ‖symG k η l Q s‖ ^ 2 -
            κ * movingSymbol s k η l * ‖symGamma k η l Θ s‖ ^ 2 +
            ((ν + κ) / (4 * β)) * symbolAngleRatio s k η l * movingSymbol s k η l *
              (symG k η l Q s * starRingEnd ℂ (symGamma k η l Θ s)).re) * Real.exp (-A s) +
          E s * (Real.exp (-A s) *
            -((1 / (2 * (2 * β - 1))) *
                (2 * (k : ℝ) ^ 2 * horizNorm k l /
                  (movingSymbol s k η l * Real.sqrt (movingSymbol s k η l))) -
              (4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbol s k η l))
          ≤ (((1 / (2 * (2 * β - 1))) *
                (2 * (k : ℝ) ^ 2 * horizNorm k l /
                  (movingSymbol s k η l * Real.sqrt (movingSymbol s k η l))) -
              (4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbol s k η l) * E s) *
              Real.exp (-A s) +
            E s * (Real.exp (-A s) *
              -((1 / (2 * (2 * β - 1))) *
                  (2 * (k : ℝ) ^ 2 * horizNorm k l /
                    (movingSymbol s k η l * Real.sqrt (movingSymbol s k η l))) -
                (4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbol s k η l)) := by
            gcongr
        _ = 0 := by ring
  have hΦ_le : Φ t ≤ Φ 0 := hΦ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hE_bound : E t ≤ E 0 * Real.exp (A t - A 0) := by
    have hmul : E t * Real.exp (-A t) * Real.exp (A t) ≤ E 0 * Real.exp (-A 0) * Real.exp (A t) :=
      mul_le_mul_of_nonneg_right hΦ_le (Real.exp_pos _).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
      mul_assoc, ← Real.exp_add, neg_add_eq_sub] at hmul
    exact hmul
  have hr_diff : (1 / (2 * (2 * β - 1))) * (symbolAngleRatio t k η l - symbolAngleRatio 0 k η l) ≤
      2 / (2 * β - 1) := by
    have hrt := (abs_le.mp (abs_symbolAngleRatio_le_two t hk η l)).2
    have hr0 := (abs_le.mp (abs_symbolAngleRatio_le_two 0 hk η l)).1
    have h4 : symbolAngleRatio t k η l - symbolAngleRatio 0 k η l ≤ 4 := by linarith
    have h2β1_ne : 2 * β - 1 ≠ 0 := ne_of_gt h2β1
    calc
      (1 / (2 * (2 * β - 1))) * (symbolAngleRatio t k η l - symbolAngleRatio 0 k η l)
        ≤ (1 / (2 * (2 * β - 1))) * 4 := by gcongr
      _ = 2 / (2 * β - 1) := by
          field_simp [h2β1_ne]
          norm_num
  have hA_diff : A t - A 0 ≤
      2 / (2 * β - 1) -
        (4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbolIntegral t k η l := by
    dsimp only [A]
    rw [movingSymbolIntegral_zero]
    linarith
  have hE0_nonneg : 0 ≤ E 0 :=
    pointwiseEnergy_nonneg hβ hk η l (symG k η l Q) (symGamma k η l Θ) 0
  calc
    E t ≤ E 0 * Real.exp (A t - A 0) := hE_bound
    _ ≤ E 0 * Real.exp (2 / (2 * β - 1) -
          (4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbolIntegral t k η l) := by
        gcongr
    _ = Real.exp (2 / (2 * β - 1)) *
          Real.exp (-(4 * β / (2 * β + 1)) * enhancedRate β ν κ *
            movingSymbolIntegral t k η l) * E 0 := by
        rw [sub_eq_add_neg, Real.exp_add, ← neg_mul, ← neg_mul]
        ring

/-- Proposition 2.1 (`prop:enhancedQT`, eq. (2.19) of `CZDZ-Linear3DBoussinesq.tex`, with the
repaired variation factor $\exp(2/(2\beta-1))$ in `repairedBetaConst`):
for $\beta > 1/2$, $\nu, \kappa > 0$ satisfying
$\max\{\nu,\kappa\}/\min\{\nu,\kappa\} < 4\beta - 1$, and $k \neq 0$,
$\|G(t)\|^2 + \|\Gamma(t)\|^2 \le (C_\beta^{\mathrm{rep}})^2
\exp\left(-\frac{1}{12}\lambda_{\nu,\kappa} k^2 t^3\right)
\left[\|G(0)\|^2 + \|\Gamma(0)\|^2\right]$ for all $t \ge 0$. -/
theorem prop_enhancedQT {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1) {k : ℤ} (hk : k ≠ 0) {η : ℝ} {l : ℤ}
    {U1 U2 U3 Q Θ : ℝ → ℂ} (hsol : IsNonzeroFourierSol β ν κ k η l U1 U2 U3 Q Θ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2 ≤
      repairedBetaConst β ^ 2 *
        Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
        (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2) := by
  have hβ_pos : 0 < β := by linarith
  have h2β1 : 0 < 2 * β - 1 := by linarith
  have h2βp1 : 0 < 2 * β + 1 := by linarith
  have hlam_pos : 0 < enhancedRate β ν κ := enhancedRate_pos hβ hν hκ hratio
  have hE_le := pointwiseEnergy_le_integral hβ hν hκ hratio hk hsol.2.1 hsol.2.2.1 ht
  obtain ⟨hlow_t, _⟩ := pointwiseEnergy_coercive hβ hk η l (symG k η l Q) (symGamma k η l Θ) t
  obtain ⟨_, hhigh_0⟩ := pointwiseEnergy_coercive hβ hk η l (symG k η l Q) (symGamma k η l Θ) 0
  have hE0_nonneg : 0 ≤ pointwiseEnergy β k η l (symG k η l Q) (symGamma k η l Θ) 0 :=
    pointwiseEnergy_nonneg hβ hk η l (symG k η l Q) (symGamma k η l Θ) 0
  have hnorm_t : ‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2 ≤
      (4 * β / (2 * β - 1)) * pointwiseEnergy β k η l (symG k η l Q) (symGamma k η l Θ) t := by
    have hcoeff : (1 / 2 : ℝ) * (1 - 1 / (2 * β)) = (2 * β - 1) / (4 * β) := by
      field_simp [ne_of_gt hβ_pos]
      ring
    rw [hcoeff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hlow_t
    rw [mul_comm (4 * β / (2 * β - 1)), ← mul_div_assoc, le_div_iff₀ h2β1]
    linarith
  have hC_sq : repairedBetaConst β ^ 2 =
      (2 * β + 1) / (2 * β - 1) * Real.exp (2 / (2 * β - 1)) := by
    rw [repairedBetaConst_def, Real.sq_sqrt (by positivity)]
  have hexp_rate :
      -(4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbolIntegral t k η l ≤
        -(1 / 12 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3 := by
    have hP : (1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 3 ≤ movingSymbolIntegral t k η l :=
      movingSymbolIntegral_ge ht k η l
    have hrate_ge : 1 ≤ 4 * β / (2 * β + 1) :=
      (one_le_div h2βp1).mpr (by linarith)
    have h1 : (1 / 12 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3 ≤
        (4 * β / (2 * β + 1)) * enhancedRate β ν κ * ((1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 3) := by
      calc
        (1 / 12 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3
          = 1 * (enhancedRate β ν κ * ((1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 3)) := by ring
        _ ≤ (4 * β / (2 * β + 1)) *
              (enhancedRate β ν κ * ((1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 3)) := by
            gcongr
        _ = (4 * β / (2 * β + 1)) * enhancedRate β ν κ *
              ((1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 3) := by ring
    have h2 : (4 * β / (2 * β + 1)) * enhancedRate β ν κ *
        ((1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 3) ≤
        (4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbolIntegral t k η l := by
      gcongr
    linarith
  calc
    ‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2
      ≤ (4 * β / (2 * β - 1)) *
          pointwiseEnergy β k η l (symG k η l Q) (symGamma k η l Θ) t := hnorm_t
    _ ≤ (4 * β / (2 * β - 1)) *
          (Real.exp (2 / (2 * β - 1)) *
            Real.exp (-(4 * β / (2 * β + 1)) * enhancedRate β ν κ *
              movingSymbolIntegral t k η l) *
            pointwiseEnergy β k η l (symG k η l Q) (symGamma k η l Θ) 0) := by
        gcongr
    _ ≤ (4 * β / (2 * β - 1)) *
          (Real.exp (2 / (2 * β - 1)) *
            Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
            ((1 / 2 : ℝ) * (1 + 1 / (2 * β)) *
              (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2))) := by
        gcongr
    _ = ((2 * β + 1) / (2 * β - 1) * Real.exp (2 / (2 * β - 1))) *
          Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
          (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2) := by
        field_simp [ne_of_gt hβ_pos, ne_of_gt h2β1]
        ring
    _ = repairedBetaConst β ^ 2 *
          Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
          (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2) := by
        rw [hC_sq]

end Papers.arxiv_2309_06426
