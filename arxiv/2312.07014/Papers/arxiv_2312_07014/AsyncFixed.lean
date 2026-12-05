module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Kumar Sar, Kevin O'Keeffe, Dibakar
   Ghosh, "Swarmalators on a ring with uncorrelated pinning", arXiv:2312.07014 (v1),
   https://arxiv.org/abs/2312.07014v1, DOI: https://doi.org/10.1063/5.0177024. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07014.ContinuumModel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pinned Asynchronous Fixed Points and Driving Thresholds

Formalization under standard Lean axioms of the continuum pinned asynchronous fixed points
$(x_\alpha, \theta_\alpha) = (\alpha + \arcsin E, \Gamma(\alpha) + \arcsin E)$, the vanishing of
$W_\pm$ and $S_\pm$ for linear pinning $\Gamma(\alpha) = (r - 1)\alpha$ with
$r \in \mathbb{Z} \setminus \{0, 2\}$, sharpness counterexamples at $r = 0$ and $r = 2$, the
refutation of the literal typo in Eq. `(12)`, and the exact driving existence domain $|E| \le 1$
refining the paper's $E < 1$ threshold remark.

## Main declarations

- **Fixed-point ansatz**: `asyncFixedX`, `asyncFixedTheta`, `_def` / `_apply` lemmas, and
  Eq. `(12)` typo refutations `eq12_literal_contradicts_eq11`,
  `eq12_literal_contradicts_eq11_linearPin`, `eq12_literal_theta_eq_x_not_fixedPoint`.
- **Self-consistency for linear pinning**: `contOrderMeanPlus_asyncFixed_linearPin`,
  `contOrderParamPlus_asyncFixed_linearPin` ($r \neq 0$),
  `contOrderMeanMinus_asyncFixed_linearPin`,
  `contOrderParamMinus_asyncFixed_linearPin` ($r \neq 2$), and sharpness witnesses
  `contOrderParamPlus_asyncFixed_linearPin_zero` ($r = 0$, $S_+ = 1$) and
  `contOrderParamMinus_asyncFixed_linearPin_two` ($r = 2$, $S_- = 1$).
- **Fixed-point verification and $|E| \le 1$ boundary**: `contXVel_asyncFixed_linearPin`,
  `contThetaVel_asyncFixed_linearPin`, `contXVel_asyncFixed_of_mean_eq_zero`,
  `contThetaVel_asyncFixed_of_mean_eq_zero`, `contXVel_ne_zero_of_one_lt_abs`,
  `contThetaVel_ne_zero_of_one_lt_abs`, `abs_le_one_iff_exists_pin_eq_zero`,
  `contXVel_asyncFixed_one_witness`, and `not_exists_async_stationary_neg_two`.

## Source correspondence

Corresponds to `revision-clean.tex` (`arXiv:2312.07014v1`):
- Eqs. `(11)`--`(12)` (`\eqref{fpx}`--`\eqref{fpt}`, lines 223--226), repaired consistently with
  Eqs. `(14)`--`(15)` (lines 234--235).
- Linear pinning ansatz $\Gamma(\alpha) = (r - 1)\alpha$ ($r \in \mathbb{Z}$, line 253).
- Driving threshold discussion in Section 4 (line 327): exact existence condition $|E| \le 1$
  refining the prose statement $E < 1$.
-/

public section

namespace Papers.arxiv_2312_07014

open MeasureTheory

/-! ### 1. Pinned Async Fixed-Point Ansatz and Eq. (12) Typo Refutation -/

/-- Pinned async fixed point for spatial coordinates: $x_\alpha = \alpha + \arcsin(E)$
(Eq. `(11)`, `revision-clean.tex:224`). -/
noncomputable def asyncFixedX (E : ℝ) (α : ℝ) : ℝ :=
  α + Real.arcsin E

/-- Pinned async fixed point for phase coordinates: $\theta_\alpha = \Gamma(\alpha) + \arcsin(E)$
(Eq. `(12)` repaired consistently with Eq. `(15)`, `revision-clean.tex:225,235`). -/
noncomputable def asyncFixedTheta (E : ℝ) (Γ : ℝ → ℝ) (α : ℝ) : ℝ :=
  Γ α + Real.arcsin E

/-- Unfolding identity for `asyncFixedX`. -/
theorem asyncFixedX_def (E : ℝ) :
    asyncFixedX E = fun α ↦ α + Real.arcsin E :=
  (rfl)

/-- Application identity for `asyncFixedX`. -/
@[simp]
theorem asyncFixedX_apply (E α : ℝ) :
    asyncFixedX E α = α + Real.arcsin E :=
  (rfl)

/-- Unfolding identity for `asyncFixedTheta`. -/
theorem asyncFixedTheta_def (E : ℝ) (Γ : ℝ → ℝ) :
    asyncFixedTheta E Γ = fun α ↦ Γ α + Real.arcsin E :=
  (rfl)

/-- Application identity for `asyncFixedTheta`. -/
@[simp]
theorem asyncFixedTheta_apply (E : ℝ) (Γ : ℝ → ℝ) (α : ℝ) :
    asyncFixedTheta E Γ α = Γ α + Real.arcsin E :=
  (rfl)

/-- Refutation of the literal Eq. `(12)` typo (`revision-clean.tex:225`): writing
$x_\alpha = \Gamma(\alpha) + \arcsin E$ on the left-hand side contradicts Eq. `(11)` whenever
$\Gamma(\alpha) \neq \alpha$. -/
theorem eq12_literal_contradicts_eq11 {E : ℝ} {x Γ : ℝ → ℝ} {α : ℝ} (hΓ : Γ α ≠ α) :
    ¬ (x α = α + Real.arcsin E ∧ x α = Γ α + Real.arcsin E) := by
  rintro ⟨h1, h2⟩
  exact hΓ (by linarith)

/-- Under linear pinning $\Gamma(\alpha) = (r - 1)\alpha$ with $r \neq 2$, the literal pair
of equations `(11)` and `(12)` in `revision-clean.tex:224-225` is inconsistent. -/
theorem eq12_literal_contradicts_eq11_linearPin (E : ℝ) {r : ℤ} (hr : r ≠ 2) (x : ℝ → ℝ) :
    ¬ ((∀ α, x α = α + Real.arcsin E) ∧
        (∀ α, x α = ((r : ℝ) - 1) * α + Real.arcsin E)) := by
  rintro ⟨h1, h2⟩
  have hdiff : ((r : ℝ) - 1) * 1 ≠ 1 := by
    intro heq
    apply hr
    have hrR : (r : ℝ) = 2 := by linarith
    exact_mod_cast hrR
  exact eq12_literal_contradicts_eq11 hdiff ⟨h1 1, h2 1⟩

private lemma integral_sin_mul_cos_sub_eq_zero (α : ℝ) :
    ∫ β in (0 : ℝ)..(2 * Real.pi), Real.sin (β - α) * Real.cos (β - α) = 0 := by
  have hm : (2 : ℝ) ≠ 0 := by norm_num
  let F : ℝ → ℝ := fun β ↦ -(Real.cos (2 * (β - α))) / 4
  have hD : ∀ β ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt F (Real.sin (β - α) * Real.cos (β - α)) β := by
    intro β _
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (t - α)) 2 β := by
      simpa using ((hasDerivAt_id β).sub_const α).const_mul 2
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * (t - α)))
        (-Real.sin (2 * (β - α)) * 2) β := hlin.cos
    have hdiv := hcos.neg.div_const 4
    have h2 : Real.sin (2 * (β - α)) = 2 * Real.sin (β - α) * Real.cos (β - α) :=
      Real.sin_two_mul (β - α)
    have heq : -(-Real.sin (2 * (β - α)) * 2) / 4 = Real.sin (β - α) * Real.cos (β - α) := by
      rw [h2]
      ring
    exact heq ▸ hdiv
  have hint : IntervalIntegrable (fun β ↦ Real.sin (β - α) * Real.cos (β - α))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun β ↦ Real.sin (β - α) * Real.cos (β - α)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hint]
  have hper : Real.cos (2 * (2 * Real.pi - α)) = Real.cos (2 * (0 - α)) := by
    have h1 : 2 * (2 * Real.pi - α) = 2 * (0 - α) + (2 : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [h1, Real.cos_add_int_mul_two_pi]
  simp [F, hper]

/-- Setting $\theta_\alpha = x_\alpha = \alpha + \arcsin E$ (the other naive reading when Eq. `(12)`
omits $\theta_\alpha$) fails to make `contThetaVel` zero for asymmetric pinning $\Gamma(\alpha) =
-\alpha$, regardless of the coupling strength $K$. -/
theorem eq12_literal_theta_eq_x_not_fixedPoint (K : ℝ) :
    contThetaVel 0 K (fun α ↦ -α) (asyncFixedX 0) (asyncFixedX 0) (Real.pi / 4) ≠ 0 := by
  rw [contThetaVel_apply]
  have hint :
      (∫ β in (0 : ℝ)..(2 * Real.pi),
        Real.sin (asyncFixedX 0 β - asyncFixedX 0 (Real.pi / 4)) *
          Real.cos (asyncFixedX 0 β - asyncFixedX 0 (Real.pi / 4))) = 0 := by
    have hcongr :
        (∫ β in (0 : ℝ)..(2 * Real.pi),
          Real.sin (asyncFixedX 0 β - asyncFixedX 0 (Real.pi / 4)) *
            Real.cos (asyncFixedX 0 β - asyncFixedX 0 (Real.pi / 4))) =
          ∫ β in (0 : ℝ)..(2 * Real.pi),
            Real.sin (β - Real.pi / 4) * Real.cos (β - Real.pi / 4) := by
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      simp [asyncFixedX_apply]
    rw [hcongr, integral_sin_mul_cos_sub_eq_zero]
  rw [hint, mul_zero, add_zero, zero_add]
  have harg : -(Real.pi / 4) - asyncFixedX 0 (Real.pi / 4) = -(Real.pi / 2) := by
    simp only [asyncFixedX_apply, Real.arcsin_zero, add_zero]
    ring
  rw [harg, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-! ### 2. Vanishing Order Parameters and Fixed-Point Consistency -/

private lemma integral_exp_I_int_mul_eq_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) = 0 := by
  have hc : Complex.I * (m : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
  rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have h2pi :
      Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have heq :
        Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hsin0 : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 :=
      (Real.sin_periodic.int_mul_eq m).trans Real.sin_zero
    rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_int_mul_two_pi, hsin0]
    simp
  rw [h2pi, sub_self, zero_div]

/-- For linear pinning $\Gamma(\alpha) = (r - 1)\alpha$ with $r \in \mathbb{Z} \setminus \{0\}$,
the continuum complex mean field $W_+$ vanishes at the pinned async fixed point. -/
theorem contOrderMeanPlus_asyncFixed_linearPin (E : ℝ) {r : ℤ} (hr : r ≠ 0) :
    contOrderMeanPlus (asyncFixedX E)
      (asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α)) = 0 := by
  rw [contOrderMeanPlus_apply]
  have hcongr :
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((asyncFixedX E α +
          asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α) α : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((2 * Real.arcsin E : ℝ) : ℂ)) *
          ∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (r : ℂ) * (α : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    simp only [asyncFixedX_apply, asyncFixedTheta_apply]
    push_cast
    ring
  rw [hcongr, integral_exp_I_int_mul_eq_zero hr, mul_zero, mul_zero]

/-- For linear pinning $\Gamma(\alpha) = (r - 1)\alpha$ with $r \in \mathbb{Z} \setminus \{0\}$,
the continuum order parameter $S_+$ vanishes at the pinned async fixed point. -/
theorem contOrderParamPlus_asyncFixed_linearPin (E : ℝ) {r : ℤ} (hr : r ≠ 0) :
    contOrderParamPlus (asyncFixedX E)
      (asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α)) = 0 := by
  rw [contOrderParamPlus_apply, contOrderMeanPlus_asyncFixed_linearPin E hr, norm_zero]

/-- Sharpness of $r \neq 0$: for $\Gamma(\alpha) = -\alpha$ ($r = 0$), $S_+ = 1$ at the
fixed-point ansatz `(asyncFixedX E, asyncFixedTheta E Γ)`. -/
theorem contOrderParamPlus_asyncFixed_linearPin_zero (E : ℝ) :
    contOrderParamPlus (asyncFixedX E)
      (asyncFixedTheta E (fun α ↦ ((0 : ℤ) - 1 : ℝ) * α)) = 1 := by
  rw [contOrderParamPlus_apply, contOrderMeanPlus_apply]
  have hcongr :
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((asyncFixedX E α +
          asyncFixedTheta E (fun α ↦ ((0 : ℤ) - 1 : ℝ) * α) α : ℝ) : ℂ))) =
        (2 * Real.pi : ℂ) * Complex.exp (Complex.I * ((2 * Real.arcsin E : ℝ) : ℂ)) := by
    have hconst :
        (fun α : ℝ ↦ Complex.exp (Complex.I * ((asyncFixedX E α +
          asyncFixedTheta E (fun α ↦ ((0 : ℤ) - 1 : ℝ) * α) α : ℝ) : ℂ))) =
          fun _ ↦ Complex.exp (Complex.I * ((2 * Real.arcsin E : ℝ) : ℂ)) := by
      funext α
      congr 1
      simp only [asyncFixedX_apply, asyncFixedTheta_apply]
      push_cast
      ring
    rw [hconst, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    rfl
  rw [hcongr, ← mul_assoc, inv_mul_cancel₀, one_mul, mul_comm Complex.I]
  · exact Complex.norm_exp_ofReal_mul_I (2 * Real.arcsin E)
  · exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- For linear pinning $\Gamma(\alpha) = (r - 1)\alpha$ with $r \in \mathbb{Z} \setminus \{2\}$,
the continuum complex mean field $W_-$ vanishes at the pinned async fixed point. -/
theorem contOrderMeanMinus_asyncFixed_linearPin (E : ℝ) {r : ℤ} (hr : r ≠ 2) :
    contOrderMeanMinus (asyncFixedX E)
      (asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α)) = 0 := by
  rw [contOrderMeanMinus_apply]
  have hm : (2 - r : ℤ) ≠ 0 := sub_ne_zero.mpr hr.symm
  have hcongr :
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((asyncFixedX E α -
          asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α) α : ℝ) : ℂ))) =
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((2 - r : ℤ) : ℂ) * (α : ℂ)) := by
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    congr 1
    simp only [asyncFixedX_apply, asyncFixedTheta_apply]
    push_cast
    ring
  rw [hcongr, integral_exp_I_int_mul_eq_zero hm, mul_zero]

/-- For linear pinning $\Gamma(\alpha) = (r - 1)\alpha$ with $r \in \mathbb{Z} \setminus \{2\}$,
the continuum order parameter $S_-$ vanishes at the pinned async fixed point. -/
theorem contOrderParamMinus_asyncFixed_linearPin (E : ℝ) {r : ℤ} (hr : r ≠ 2) :
    contOrderParamMinus (asyncFixedX E)
      (asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α)) = 0 := by
  rw [contOrderParamMinus_apply, contOrderMeanMinus_asyncFixed_linearPin E hr, norm_zero]

/-- Sharpness of $r \neq 2$: for symmetric pinning $\Gamma(\alpha) = \alpha$ ($r = 2$),
$S_- = 1$ at the fixed-point ansatz `(asyncFixedX E, asyncFixedTheta E Γ)`. -/
theorem contOrderParamMinus_asyncFixed_linearPin_two (E : ℝ) :
    contOrderParamMinus (asyncFixedX E)
      (asyncFixedTheta E (fun α ↦ ((2 : ℤ) - 1 : ℝ) * α)) = 1 := by
  rw [contOrderParamMinus_apply, contOrderMeanMinus_apply]
  have hcongr :
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((asyncFixedX E α -
          asyncFixedTheta E (fun α ↦ ((2 : ℤ) - 1 : ℝ) * α) α : ℝ) : ℂ))) =
        (2 * Real.pi : ℂ) := by
    have hconst :
        (fun α : ℝ ↦ Complex.exp (Complex.I * ((asyncFixedX E α -
          asyncFixedTheta E (fun α ↦ ((2 : ℤ) - 1 : ℝ) * α) α : ℝ) : ℂ))) =
          fun _ ↦ (1 : ℂ) := by
      funext α
      have h0 : asyncFixedX E α -
          asyncFixedTheta E (fun α ↦ ((2 : ℤ) - 1 : ℝ) * α) α = 0 := by
        simp only [asyncFixedX_apply, asyncFixedTheta_apply]
        norm_num
      rw [h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [hconst, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    push_cast
    rfl
  rw [hcongr, inv_mul_cancel₀, norm_one]
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private lemma integral_sin_int_mul_sub_eq_zero (m : ℤ) (α : ℝ) :
    ∫ β in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * (β - α)) = 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    let F : ℝ → ℝ := fun β ↦ -(Real.cos ((m : ℝ) * (β - α))) / (m : ℝ)
    have hD : ∀ β ∈ Set.uIcc 0 (2 * Real.pi),
        HasDerivAt F (Real.sin ((m : ℝ) * (β - α))) β := by
      intro β _
      have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * (t - α)) (m : ℝ) β := by
        simpa using ((hasDerivAt_id β).sub_const α).const_mul (m : ℝ)
      have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos ((m : ℝ) * (t - α)))
          (-Real.sin ((m : ℝ) * (β - α)) * (m : ℝ)) β := hlin.cos
      have hdiv := hcos.neg.div_const (m : ℝ)
      have heq : -(-Real.sin ((m : ℝ) * (β - α)) * (m : ℝ)) / (m : ℝ) =
          Real.sin ((m : ℝ) * (β - α)) := by
        field_simp [hmR]
      exact heq ▸ hdiv
    have hint : IntervalIntegrable (fun β ↦ Real.sin ((m : ℝ) * (β - α)))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun β ↦ Real.sin ((m : ℝ) * (β - α))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hint]
    have hper : Real.cos ((m : ℝ) * (2 * Real.pi - α)) = Real.cos ((m : ℝ) * (0 - α)) := by
      have h1 : (m : ℝ) * (2 * Real.pi - α) = (m : ℝ) * (0 - α) + m * (2 * Real.pi) := by ring
      rw [h1, Real.cos_add_int_mul_two_pi]
    simp [F, hper]

private lemma asyncFixed_pin_cancel {E : ℝ} (hE : |E| ≤ 1) :
    E + Real.sin (-Real.arcsin E) = 0 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hE
  rw [Real.sin_neg, Real.sin_arcsin hlo hhi, add_neg_cancel]

/-- For every $|E| \le 1$ and every $r \in \mathbb{Z}$, `contXVel` vanishes at the pinned async
fixed point under linear pinning $\Gamma(\alpha) = (r - 1)\alpha$. -/
theorem contXVel_asyncFixed_linearPin {E : ℝ} (K : ℝ) (hE : |E| ≤ 1) (r : ℤ) (α : ℝ) :
    contXVel E K (asyncFixedX E) (asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α)) α = 0 := by
  rw [contXVel_apply]
  have hpin : E + Real.sin (α - asyncFixedX E α) = 0 := by
    have harg : α - asyncFixedX E α = -Real.arcsin E := by
      simp [asyncFixedX_apply]
    rw [harg]
    exact asyncFixed_pin_cancel hE
  have hint :
      (∫ β in (0 : ℝ)..(2 * Real.pi),
        Real.sin (asyncFixedX E β - asyncFixedX E α) *
          Real.cos (asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α) β -
            asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α) α)) = 0 := by
    have hcongr :
        (∫ β in (0 : ℝ)..(2 * Real.pi),
          Real.sin (asyncFixedX E β - asyncFixedX E α) *
            Real.cos (asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α) β -
              asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α) α)) =
          (1 / 2) * ∫ β in (0 : ℝ)..(2 * Real.pi),
            (Real.sin ((r : ℝ) * (β - α)) + Real.sin (((2 - r : ℤ) : ℝ) * (β - α))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      simp only [asyncFixedX_apply, asyncFixedTheta_apply]
      have hx : β + Real.arcsin E - (α + Real.arcsin E) = β - α := by ring
      have hθ :
          ((r : ℝ) - 1) * β + Real.arcsin E - (((r : ℝ) - 1) * α + Real.arcsin E) =
            ((r : ℝ) - 1) * (β - α) := by
        ring
      rw [hx, hθ]
      have hmul := Real.two_mul_sin_mul_cos (β - α) (((r : ℝ) - 1) * (β - α))
      have h1 : (β - α) - ((r : ℝ) - 1) * (β - α) = ((2 - r : ℤ) : ℝ) * (β - α) := by
        push_cast
        ring
      have h2 : (β - α) + ((r : ℝ) - 1) * (β - α) = (r : ℝ) * (β - α) := by ring
      rw [h1, h2] at hmul
      linarith
    have h1 : IntervalIntegrable (fun β ↦ Real.sin ((r : ℝ) * (β - α)))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun β ↦ Real.sin ((r : ℝ) * (β - α))).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun β ↦ Real.sin (((2 - r : ℤ) : ℝ) * (β - α)))
        volume 0 (2 * Real.pi) :=
      (by fun_prop :
        Continuous fun β ↦ Real.sin (((2 - r : ℤ) : ℝ) * (β - α))).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_add h1 h2, integral_sin_int_mul_sub_eq_zero r α,
      integral_sin_int_mul_sub_eq_zero (2 - r) α, add_zero, mul_zero]
  rw [hpin, hint, mul_zero, add_zero]

/-- For every $|E| \le 1$ and every $r \in \mathbb{Z}$, `contThetaVel` vanishes at the pinned
async fixed point under linear pinning $\Gamma(\alpha) = (r - 1)\alpha$. -/
theorem contThetaVel_asyncFixed_linearPin {E : ℝ} (K : ℝ) (hE : |E| ≤ 1) (r : ℤ) (α : ℝ) :
    contThetaVel E K (fun α ↦ ((r : ℝ) - 1) * α) (asyncFixedX E)
      (asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α)) α = 0 := by
  rw [contThetaVel_apply]
  have hpin : E + Real.sin (((r : ℝ) - 1) * α -
      asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α) α) = 0 := by
    have harg :
        ((r : ℝ) - 1) * α - asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α) α =
          -Real.arcsin E := by
      simp [asyncFixedTheta_apply]
    rw [harg]
    exact asyncFixed_pin_cancel hE
  have hint :
      (∫ β in (0 : ℝ)..(2 * Real.pi),
        Real.sin (asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α) β -
          asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α) α) *
          Real.cos (asyncFixedX E β - asyncFixedX E α)) = 0 := by
    have hcongr :
        (∫ β in (0 : ℝ)..(2 * Real.pi),
          Real.sin (asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α) β -
            asyncFixedTheta E (fun α ↦ ((r : ℝ) - 1) * α) α) *
            Real.cos (asyncFixedX E β - asyncFixedX E α)) =
          (1 / 2) * ∫ β in (0 : ℝ)..(2 * Real.pi),
            (Real.sin ((r : ℝ) * (β - α)) - Real.sin (((2 - r : ℤ) : ℝ) * (β - α))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      simp only [asyncFixedX_apply, asyncFixedTheta_apply]
      have hx : β + Real.arcsin E - (α + Real.arcsin E) = β - α := by ring
      have hθ :
          ((r : ℝ) - 1) * β + Real.arcsin E - (((r : ℝ) - 1) * α + Real.arcsin E) =
            ((r : ℝ) - 1) * (β - α) := by
        ring
      rw [hx, hθ]
      have hmul := Real.two_mul_sin_mul_cos (((r : ℝ) - 1) * (β - α)) (β - α)
      have h1 : ((r : ℝ) - 1) * (β - α) - (β - α) = -(((2 - r : ℤ) : ℝ) * (β - α)) := by
        push_cast
        ring
      have h2 : ((r : ℝ) - 1) * (β - α) + (β - α) = (r : ℝ) * (β - α) := by ring
      rw [h1, h2, Real.sin_neg] at hmul
      linarith
    have h1 : IntervalIntegrable (fun β ↦ Real.sin ((r : ℝ) * (β - α)))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun β ↦ Real.sin ((r : ℝ) * (β - α))).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun β ↦ Real.sin (((2 - r : ℤ) : ℝ) * (β - α)))
        volume 0 (2 * Real.pi) :=
      (by fun_prop :
        Continuous fun β ↦ Real.sin (((2 - r : ℤ) : ℝ) * (β - α))).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_sub h1 h2, integral_sin_int_mul_sub_eq_zero r α,
      integral_sin_int_mul_sub_eq_zero (2 - r) α, sub_zero, mul_zero]
  rw [hpin, hint, mul_zero, add_zero]

/-- General pinned async fixed-point verification for `contXVel`: for any interval-integrable
pinning map $\Gamma$, if $|E| \le 1$ and $W_\pm = 0$ at `(asyncFixedX E, asyncFixedTheta E Γ)`,
then `contXVel` vanishes identically. -/
theorem contXVel_asyncFixed_of_mean_eq_zero {E : ℝ} (K : ℝ) {Γ : ℝ → ℝ} (hE : |E| ≤ 1)
    (hΓ : IntervalIntegrable Γ volume 0 (2 * Real.pi))
    (hplus : contOrderMeanPlus (asyncFixedX E) (asyncFixedTheta E Γ) = 0)
    (hminus : contOrderMeanMinus (asyncFixedX E) (asyncFixedTheta E Γ) = 0)
    (α : ℝ) :
    contXVel E K (asyncFixedX E) (asyncFixedTheta E Γ) α = 0 := by
  have hx_meas : AEStronglyMeasurable (asyncFixedX E)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    rw [asyncFixedX_def]
    exact (by fun_prop : Continuous fun α ↦ α + Real.arcsin E).aestronglyMeasurable
  have hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    aestronglyMeasurable_of_intervalIntegrable hΓ
  have hθ_meas : AEStronglyMeasurable (asyncFixedTheta E Γ)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    rw [asyncFixedTheta_def]
    exact hΓ_meas.add aestronglyMeasurable_const
  rw [contXVel_eq_complex E K hx_meas hθ_meas α, hplus, hminus, zero_mul, zero_mul,
    Complex.zero_im, add_zero, mul_zero, add_zero]
  have harg : α - asyncFixedX E α = -Real.arcsin E := by
    simp [asyncFixedX_apply]
  rw [harg]
  exact asyncFixed_pin_cancel hE

/-- General pinned async fixed-point verification for `contThetaVel`: for any interval-integrable
pinning map $\Gamma$, if $|E| \le 1$ and $W_\pm = 0$ at `(asyncFixedX E, asyncFixedTheta E Γ)`,
then `contThetaVel` vanishes identically. -/
theorem contThetaVel_asyncFixed_of_mean_eq_zero {E : ℝ} (K : ℝ) {Γ : ℝ → ℝ} (hE : |E| ≤ 1)
    (hΓ : IntervalIntegrable Γ volume 0 (2 * Real.pi))
    (hplus : contOrderMeanPlus (asyncFixedX E) (asyncFixedTheta E Γ) = 0)
    (hminus : contOrderMeanMinus (asyncFixedX E) (asyncFixedTheta E Γ) = 0)
    (α : ℝ) :
    contThetaVel E K Γ (asyncFixedX E) (asyncFixedTheta E Γ) α = 0 := by
  have hx_meas : AEStronglyMeasurable (asyncFixedX E)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    rw [asyncFixedX_def]
    exact (by fun_prop : Continuous fun α ↦ α + Real.arcsin E).aestronglyMeasurable
  have hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    aestronglyMeasurable_of_intervalIntegrable hΓ
  have hθ_meas : AEStronglyMeasurable (asyncFixedTheta E Γ)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    rw [asyncFixedTheta_def]
    exact hΓ_meas.add aestronglyMeasurable_const
  rw [contThetaVel_eq_complex E K Γ hx_meas hθ_meas α, hplus, hminus, zero_mul, zero_mul,
    Complex.zero_im, sub_zero, mul_zero, add_zero]
  have harg : Γ α - asyncFixedTheta E Γ α = -Real.arcsin E := by
    simp [asyncFixedTheta_apply]
  rw [harg]
  exact asyncFixed_pin_cancel hE

/-! ### 3. Non-Existence for `1 < |E|` and Exact Existence Domain -/

/-- Non-existence of async fixed points for `contXVel` when $1 < |E|$:
whenever $W_\pm = 0$, `contXVel` is nonzero at every pinning site $\alpha$. -/
theorem contXVel_ne_zero_of_one_lt_abs {E : ℝ} (K : ℝ) {x θ : ℝ → ℝ} (hE : 1 < |E|)
    (hx : AEStronglyMeasurable x (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hθ : AEStronglyMeasurable θ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hplus : contOrderMeanPlus x θ = 0) (hminus : contOrderMeanMinus x θ = 0) (α : ℝ) :
    contXVel E K x θ α ≠ 0 := by
  rw [contXVel_eq_complex E K hx hθ α, hplus, hminus, zero_mul, zero_mul,
    Complex.zero_im, add_zero, mul_zero, add_zero]
  intro hzero
  have hsin : E = -Real.sin (α - x α) := eq_neg_of_add_eq_zero_left hzero
  have habs : |E| ≤ 1 := by
    rw [hsin, abs_neg]
    exact Real.abs_sin_le_one _
  linarith

/-- Non-existence of async fixed points for `contThetaVel` when $1 < |E|$:
whenever $W_\pm = 0$, `contThetaVel` is nonzero at every pinning site $\alpha$. -/
theorem contThetaVel_ne_zero_of_one_lt_abs {E : ℝ} (K : ℝ) (Γ : ℝ → ℝ) {x θ : ℝ → ℝ}
    (hE : 1 < |E|)
    (hx : AEStronglyMeasurable x (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hθ : AEStronglyMeasurable θ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hplus : contOrderMeanPlus x θ = 0) (hminus : contOrderMeanMinus x θ = 0) (α : ℝ) :
    contThetaVel E K Γ x θ α ≠ 0 := by
  rw [contThetaVel_eq_complex E K Γ hx hθ α, hplus, hminus, zero_mul, zero_mul,
    Complex.zero_im, sub_zero, mul_zero, add_zero]
  intro hzero
  have hsin : E = -Real.sin (Γ α - θ α) := eq_neg_of_add_eq_zero_left hzero
  have habs : |E| ≤ 1 := by
    rw [hsin, abs_neg]
    exact Real.abs_sin_le_one _
  linarith

/-- Existential non-existence witness for `contXVel` in async states when $1 < |E|$. -/
theorem exists_contXVel_ne_zero_of_one_lt_abs {E : ℝ} (K : ℝ) {x θ : ℝ → ℝ} (hE : 1 < |E|)
    (hx : AEStronglyMeasurable x (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hθ : AEStronglyMeasurable θ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hplus : contOrderMeanPlus x θ = 0) (hminus : contOrderMeanMinus x θ = 0) :
    ∃ α, contXVel E K x θ α ≠ 0 :=
  ⟨0, contXVel_ne_zero_of_one_lt_abs K hE hx hθ hplus hminus 0⟩

/-- Existential non-existence witness for `contThetaVel` in async states when $1 < |E|$. -/
theorem exists_contThetaVel_ne_zero_of_one_lt_abs {E : ℝ} (K : ℝ) (Γ : ℝ → ℝ) {x θ : ℝ → ℝ}
    (hE : 1 < |E|)
    (hx : AEStronglyMeasurable x (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hθ : AEStronglyMeasurable θ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hplus : contOrderMeanPlus x θ = 0) (hminus : contOrderMeanMinus x θ = 0) :
    ∃ α, contThetaVel E K Γ x θ α ≠ 0 :=
  ⟨0, contThetaVel_ne_zero_of_one_lt_abs K Γ hE hx hθ hplus hminus 0⟩

/-- Exact algebraic characterization of the pinning balance $E + \sin(-\delta) = 0$, showing that
the fixed-point threshold in Section 4 (`revision-clean.tex:327`) is $|E| \le 1$. -/
theorem abs_le_one_iff_exists_pin_eq_zero (E : ℝ) :
    |E| ≤ 1 ↔ ∃ δ : ℝ, E + Real.sin (-δ) = 0 := by
  constructor
  · intro hE
    exact ⟨Real.arcsin E, asyncFixed_pin_cancel hE⟩
  · rintro ⟨δ, hδ⟩
    have hE : E = -Real.sin (-δ) := eq_neg_of_add_eq_zero_left hδ
    rw [hE, abs_neg]
    exact Real.abs_sin_le_one _

/-- At the positive boundary $E = 1$, a stationary async fixed point with $S_\pm = 0$ still exists
for linear pinning $\Gamma(\beta) = ((3 : \mathbb{Z}) - 1)\beta = 2\beta$ (clarifying the prose
$E < 1$ threshold at `revision-clean.tex:327`). -/
theorem contXVel_asyncFixed_one_witness (K : ℝ) (α : ℝ) :
    let Γ : ℝ → ℝ := fun β ↦ ((3 : ℤ) - 1 : ℝ) * β
    contOrderParamPlus (asyncFixedX 1) (asyncFixedTheta 1 Γ) = 0 ∧
      contOrderParamMinus (asyncFixedX 1) (asyncFixedTheta 1 Γ) = 0 ∧
      contXVel 1 K (asyncFixedX 1) (asyncFixedTheta 1 Γ) α = 0 ∧
      contThetaVel 1 K Γ (asyncFixedX 1) (asyncFixedTheta 1 Γ) α = 0 :=
  ⟨contOrderParamPlus_asyncFixed_linearPin 1 (by norm_num),
    contOrderParamMinus_asyncFixed_linearPin 1 (by norm_num),
    contXVel_asyncFixed_linearPin K (by norm_num) 3 α,
    contThetaVel_asyncFixed_linearPin K (by norm_num) 3 α⟩

/-- At the negative boundary $E = -1$, a stationary async fixed point with $S_\pm = 0$ exists
for linear pinning $\Gamma(\beta) = ((3 : \mathbb{Z}) - 1)\beta = 2\beta$. -/
theorem contXVel_asyncFixed_neg_one_witness (K : ℝ) (α : ℝ) :
    let Γ : ℝ → ℝ := fun β ↦ ((3 : ℤ) - 1 : ℝ) * β
    contOrderParamPlus (asyncFixedX (-1)) (asyncFixedTheta (-1) Γ) = 0 ∧
      contOrderParamMinus (asyncFixedX (-1)) (asyncFixedTheta (-1) Γ) = 0 ∧
      contXVel (-1) K (asyncFixedX (-1)) (asyncFixedTheta (-1) Γ) α = 0 ∧
      contThetaVel (-1) K Γ (asyncFixedX (-1)) (asyncFixedTheta (-1) Γ) α = 0 :=
  ⟨contOrderParamPlus_asyncFixed_linearPin (-1) (by norm_num),
    contOrderParamMinus_asyncFixed_linearPin (-1) (by norm_num),
    contXVel_asyncFixed_linearPin K (by norm_num) 3 α,
    contThetaVel_asyncFixed_linearPin K (by norm_num) 3 α⟩

/-- Although $E = -2$ satisfies the literal prose condition $E < 1$ at `revision-clean.tex:327`,
no measurable async configuration ($W_\pm = 0$) can be stationary at $E = -2$. -/
theorem not_exists_async_stationary_neg_two (K : ℝ) {x θ : ℝ → ℝ}
    (hx : AEStronglyMeasurable x (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hθ : AEStronglyMeasurable θ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hplus : contOrderMeanPlus x θ = 0) (hminus : contOrderMeanMinus x θ = 0) :
    ¬ ∀ α, contXVel (-2) K x θ α = 0 := by
  intro hstat
  exact contXVel_ne_zero_of_one_lt_abs K (E := -2) (by norm_num) hx hθ hplus hminus 0 (hstat 0)

end Papers.arxiv_2312_07014
