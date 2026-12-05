module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan V. Fyodorov, "On the density of complex
   eigenvalues of Wigner reaction matrix in a disordered or chaotic system with absorption",
   arXiv:2308.05682 (v1), https://arxiv.org/abs/2308.05682. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05682.Defs
public import Papers.arxiv_2308_05682.ConnectedSlit
import Papers.arxiv_2308_05682.SigmaModel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cartan Slit-Slice Regularization and Coordinate Change

Trigonometric regularization, higher-order differentiability on `(1, ∞)`, compact support away
from the singular point `(0, γ)`, and the `(λ₁, v) ↔ (u, v)` Cartan Jacobian change-of-variables
formula for `cartanSlitSlice` in Section 2.2 of Yan V. Fyodorov (`arXiv:2308.05682v1`, lines
283–309).

## Main declarations

- `cartanSlitSlice`: Cartan slit-slice integral over $v \in (v_-, v_+)$ at fixed $\lambda_1 > 1$.
- `cartanSlitSlice_eq_integral_theta`: smooth trigonometric substitution
  $v(\theta) = \gamma\lambda_1 - \gamma\sqrt{\lambda_1^2 - 1}\cos\theta$ on $[0, \pi]$.
- `contDiffOn_cartanSlitSlice`: $C^m$ regularity of `cartanSlitSlice` on $(1, \infty)$.
- `exists_Ioo_subset_Ioi_one_cartanSlitSlice`: compact support strictly inside $(1, \infty)$ when
  the test support avoids $(0, \gamma)$.
- `integral_cartanSlitSlice_eq`: exact Cartan Jacobian change of variables
  $(\lambda_1, v) \leftrightarrow (u, v)$.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 2.2 (lines 283–309, Eqs. `\ref{slitphiB}` and `\ref{denKcontA}`).

## Formalization notes

- Uses the $(2\pi)^{-1}$ normalization and $-i$ prefactor handled in `ConnectedSlitInversion`.
-/

namespace Papers.arxiv_2308_05682

public section

open scoped Interval

/-- Real Cartan slit-slice functional at fixed $\lambda_1 > 1$ for test functions $\psi$ and
$\chi$:
$S_{\psi,\chi}(\gamma; \lambda_1) = \int_{v_-}^{v_+} \frac{\gamma v}{s(\lambda_1, v)}
\left[(\psi(s) + \psi(-s))\chi''(v) + (\psi''(s) + \psi''(-s))\chi(v)\right]\,dv$
with $s = \sqrt{2\gamma\lambda_1 v - v^2 - \gamma^2}$. -/
noncomputable def cartanSlitSlice (γ : ℝ) (ψ χ : ℝ → ℝ) (lam1 : ℝ) : ℝ :=
  ∫ v in (-slitRootPlus γ lam1)..(-slitRootMinus γ lam1),
    (γ * v / slitCutSqrt γ lam1 v) *
      ((ψ (slitCutSqrt γ lam1 v) + ψ (-slitCutSqrt γ lam1 v)) * deriv (deriv χ) v +
        (deriv (deriv ψ) (slitCutSqrt γ lam1 v) +
          deriv (deriv ψ) (-slitCutSqrt γ lam1 v)) * χ v)

/-- Unfolding lemma for `cartanSlitSlice`. -/
theorem cartanSlitSlice_def (γ : ℝ) (ψ χ : ℝ → ℝ) (lam1 : ℝ) :
    cartanSlitSlice γ ψ χ lam1 =
      ∫ v in (-slitRootPlus γ lam1)..(-slitRootMinus γ lam1),
        (γ * v / slitCutSqrt γ lam1 v) *
          ((ψ (slitCutSqrt γ lam1 v) + ψ (-slitCutSqrt γ lam1 v)) * deriv (deriv χ) v +
            (deriv (deriv ψ) (slitCutSqrt γ lam1 v) +
              deriv (deriv ψ) (-slitCutSqrt γ lam1 v)) * χ v) := by
  unfold cartanSlitSlice
  rfl

/-! ### 1. Trigonometric Regularization and Smoothness of `cartanSlitSlice` -/

private noncomputable def vTheta (γ lam1 θ : ℝ) : ℝ :=
  γ * lam1 - γ * Real.sqrt (lam1 ^ 2 - 1) * Real.cos θ

private noncomputable def sTheta (γ lam1 θ : ℝ) : ℝ :=
  γ * Real.sqrt (lam1 ^ 2 - 1) * Real.sin θ

private lemma slitCut_quad_vTheta {γ lam1 : ℝ} (hlam1 : 1 ≤ lam1) (θ : ℝ) :
    2 * γ * lam1 * vTheta γ lam1 θ - vTheta γ lam1 θ ^ 2 - γ ^ 2 = sTheta γ lam1 θ ^ 2 := by
  dsimp only [vTheta, sTheta]
  have hsq : Real.sqrt (lam1 ^ 2 - 1) ^ 2 = lam1 ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  calc
    2 * γ * lam1 * (γ * lam1 - γ * Real.sqrt (lam1 ^ 2 - 1) * Real.cos θ) -
        (γ * lam1 - γ * Real.sqrt (lam1 ^ 2 - 1) * Real.cos θ) ^ 2 - γ ^ 2
      = γ ^ 2 * (lam1 ^ 2 - 1) -
          γ ^ 2 * Real.sqrt (lam1 ^ 2 - 1) ^ 2 * Real.cos θ ^ 2 := by ring
    _ = γ ^ 2 * Real.sqrt (lam1 ^ 2 - 1) ^ 2 * (1 - Real.cos θ ^ 2) := by
        rw [hsq]; ring
    _ = (γ * Real.sqrt (lam1 ^ 2 - 1) * Real.sin θ) ^ 2 := by rw [← hsc]; ring

private lemma slitCutSqrt_vTheta {γ lam1 θ : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    slitCutSqrt γ lam1 (vTheta γ lam1 θ) = sTheta γ lam1 θ := by
  rw [slitCutSqrt_def, slitCut_quad_vTheta hlam1 θ]
  have hs_nn : 0 ≤ sTheta γ lam1 θ := by
    dsimp [sTheta]
    exact mul_nonneg (mul_nonneg hγ.le (Real.sqrt_nonneg _))
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi)
  exact Real.sqrt_sq hs_nn

private lemma vTheta_strictMonoOn {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 < lam1) :
    StrictMonoOn (vTheta γ lam1) (Set.Icc 0 Real.pi) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hA : 0 < γ * Real.sqrt (lam1 ^ 2 - 1) :=
    mul_pos hγ (Real.sqrt_pos.mpr (by nlinarith))
  have hcos : Real.cos θ₂ < Real.cos θ₁ := Real.strictAntiOn_cos hθ₁ hθ₂ hlt
  dsimp [vTheta]
  nlinarith

private lemma vTheta_image_Ioo {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 < lam1) :
    vTheta γ lam1 '' Set.Ioo 0 Real.pi =
      Set.Ioo (-slitRootPlus γ lam1) (-slitRootMinus γ lam1) := by
  have hA : 0 < γ * Real.sqrt (lam1 ^ 2 - 1) :=
    mul_pos hγ (Real.sqrt_pos.mpr (by nlinarith))
  ext v
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
    have hcm : -1 < Real.cos θ := by
      have h1 := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨h0.le, hpi.le⟩)
        (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) hpi
      simpa using h1
    have hcp : Real.cos θ < 1 := by
      have h1 := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
        (Set.mem_Icc.mpr ⟨h0.le, hpi.le⟩) h0
      simpa using h1
    rw [slitRootPlus_def, slitRootMinus_def]
    dsimp [vTheta]
    constructor <;> nlinarith
  · rintro ⟨hvm, hvp⟩
    rw [slitRootPlus_def] at hvm
    rw [slitRootMinus_def] at hvp
    let x : ℝ := (γ * lam1 - v) / (γ * Real.sqrt (lam1 ^ 2 - 1))
    have hxm : -1 < x := by
      dsimp [x]; rw [lt_div_iff₀ hA]; linarith
    have hxp : x < 1 := by
      dsimp [x]; rw [div_lt_iff₀ hA]; linarith
    refine ⟨Real.arccos x, ⟨Real.arccos_pos.mpr hxp, Real.arccos_lt_pi.mpr hxm⟩, ?_⟩
    dsimp [vTheta]
    rw [Real.cos_arccos hxm.le hxp.le]
    dsimp [x]
    rw [mul_div_cancel₀ _ hA.ne']
    ring

/-- Trigonometric change of variables
$v = \gamma\lambda_1 - \gamma\sqrt{\lambda_1^2 - 1}\cos\theta$ eliminating the endpoint
square-root singularity in `cartanSlitSlice`. -/
theorem cartanSlitSlice_eq_integral_theta {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 < lam1)
    (ψ χ : ℝ → ℝ) :
    cartanSlitSlice γ ψ χ lam1 =
      ∫ θ in (0 : ℝ)..Real.pi,
        (γ * (γ * lam1 - γ * Real.sqrt (lam1 ^ 2 - 1) * Real.cos θ)) *
          ((ψ (γ * Real.sqrt (lam1 ^ 2 - 1) * Real.sin θ) +
              ψ (-(γ * Real.sqrt (lam1 ^ 2 - 1) * Real.sin θ))) *
              deriv (deriv χ) (γ * lam1 - γ * Real.sqrt (lam1 ^ 2 - 1) * Real.cos θ) +
            (deriv (deriv ψ) (γ * Real.sqrt (lam1 ^ 2 - 1) * Real.sin θ) +
              deriv (deriv ψ) (-(γ * Real.sqrt (lam1 ^ 2 - 1) * Real.sin θ))) *
              χ (γ * lam1 - γ * Real.sqrt (lam1 ^ 2 - 1) * Real.cos θ)) := by
  rw [cartanSlitSlice_def]
  have hlt : -slitRootPlus γ lam1 < -slitRootMinus γ lam1 := by
    linarith [(slitRootMinus_lt_slitRootPlus hγ hlam1).1]
  rw [intervalIntegral.integral_of_le hlt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← vTheta_image_Ioo hγ hlam1]
  have hinj : Set.InjOn (vTheta γ lam1) (Set.Ioo 0 Real.pi) :=
    (vTheta_strictMonoOn hγ hlam1).injOn.mono Set.Ioo_subset_Icc_self
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt (vTheta γ lam1) (sTheta γ lam1 θ) (Set.Ioo 0 Real.pi) θ := by
    intro θ _
    have hc := ((Real.hasDerivAt_cos θ).const_mul (γ * Real.sqrt (lam1 ^ 2 - 1))).const_sub
      (γ * lam1)
    refine hc.hasDerivWithinAt.congr_deriv ?_
    dsimp [sTheta]; ring
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hs_pos : 0 < sTheta γ lam1 θ :=
    mul_pos (mul_pos hγ (Real.sqrt_pos.mpr (by nlinarith)))
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hs_eq : slitCutSqrt γ lam1 (vTheta γ lam1 θ) = sTheta γ lam1 θ :=
    slitCutSqrt_vTheta hγ hlam1.le hθ.1.le hθ.2.le
  have hr1 : Real.sqrt (lam1 ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hr2 : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  rw [smul_eq_mul, abs_of_pos hs_pos, hs_eq]
  dsimp only [vTheta, sTheta]
  field_simp [hγ.ne', hr1, hr2]

private lemma contDiff_iteratedDeriv_nat {k m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((k + m : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) := by
  induction k generalizing m with
  | zero => simpa using hf
  | succ k ih =>
    have h1 : ContDiff ℝ (((k + (m + 1) : ℕ) : WithTop ℕ∞)) f := by
      have : k + (m + 1) = k + 1 + m := by omega
      rwa [this]
    have h2 := ((contDiff_succ_iff_deriv (n := (m : ℕ∞))).mp (ih h1)).2.2
    simpa [iteratedDeriv_succ] using h2

/-- Smoothness of `cartanSlitSlice γ ψ χ` on `(1, ∞)`: if $\psi, \chi \in C^{m+2}(\mathbb{R})$,
then `cartanSlitSlice γ ψ χ` is $C^m$ on $(1, \infty)$. -/
theorem contDiffOn_cartanSlitSlice {m : ℕ} {γ : ℝ} (hγ : 0 < γ) {ψ χ : ℝ → ℝ}
    (hψ_cont : ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞) ψ)
    (hχ_cont : ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞) χ) :
    ContDiffOn ℝ (m : ℕ∞) (cartanSlitSlice γ ψ χ) (Set.Ioi 1) := by
  have heq : Set.EqOn (cartanSlitSlice γ ψ χ) (fun lam1 ↦
      ∫ θ in (0 : ℝ)..Real.pi, (γ * vTheta γ lam1 θ) *
        ((ψ (sTheta γ lam1 θ) + ψ (-sTheta γ lam1 θ)) * deriv (deriv χ) (vTheta γ lam1 θ) +
          (deriv (deriv ψ) (sTheta γ lam1 θ) +
            deriv (deriv ψ) (-sTheta γ lam1 θ)) * χ (vTheta γ lam1 θ))) (Set.Ioi 1) :=
    fun lam1 hlam1 ↦ by
      simpa only [vTheta, sTheta] using cartanSlitSlice_eq_integral_theta hγ hlam1 ψ χ
  refine ContDiffOn.congr ?_ heq
  have hsqrt : ContDiffOn ℝ (m : ℕ∞) (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 - 1))
      (Set.Ioi (1 : ℝ) ×ˢ Set.uIcc 0 Real.pi) := by
    refine ContDiffOn.sqrt ?_ (fun p hp ↦ ?_)
    · exact ((contDiff_fst.pow 2).sub contDiff_const).contDiffOn
    · have hp1 : 1 < p.1 := hp.1
      nlinarith
  have hv_cd : ContDiffOn ℝ (m : ℕ∞) (Function.uncurry (vTheta γ))
      (Set.Ioi (1 : ℝ) ×ˢ Set.uIcc 0 Real.pi) := by
    have h1 : ContDiffOn ℝ (m : ℕ∞) (fun p : ℝ × ℝ ↦ γ * p.1)
        (Set.Ioi (1 : ℝ) ×ˢ Set.uIcc 0 Real.pi) := (contDiff_const.mul contDiff_fst).contDiffOn
    have h2 : ContDiffOn ℝ (m : ℕ∞) (fun p : ℝ × ℝ ↦ Real.cos p.2)
        (Set.Ioi (1 : ℝ) ×ˢ Set.uIcc 0 Real.pi) := (Real.contDiff_cos.comp contDiff_snd).contDiffOn
    exact h1.sub ((contDiffOn_const.mul hsqrt).mul h2)
  have hs_cd : ContDiffOn ℝ (m : ℕ∞) (Function.uncurry (sTheta γ))
      (Set.Ioi (1 : ℝ) ×ˢ Set.uIcc 0 Real.pi) := by
    have h2 : ContDiffOn ℝ (m : ℕ∞) (fun p : ℝ × ℝ ↦ Real.sin p.2)
        (Set.Ioi (1 : ℝ) ×ˢ Set.uIcc 0 Real.pi) := (Real.contDiff_sin.comp contDiff_snd).contDiffOn
    exact (contDiffOn_const.mul hsqrt).mul h2
  have hm_le : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr ((Nat.cast_le (α := ℕ∞)).mpr (by omega : m ≤ m + 2))
  have hψ_m : ContDiff ℝ (m : ℕ∞) ψ := hψ_cont.of_le hm_le
  have hχ_m : ContDiff ℝ (m : ℕ∞) χ := hχ_cont.of_le hm_le
  have hψ2_m : ContDiff ℝ (m : ℕ∞) (deriv (deriv ψ)) := by
    have hd := contDiff_iteratedDeriv_nat (k := 2) (m := m) (f := ψ)
      (by rwa [show (2 + m : ℕ) = m + 2 by omega])
    simpa [iteratedDeriv_succ] using hd
  have hχ2_m : ContDiff ℝ (m : ℕ∞) (deriv (deriv χ)) := by
    have hd := contDiff_iteratedDeriv_nat (k := 2) (m := m) (f := χ)
      (by rwa [show (2 + m : ℕ) = m + 2 by omega])
    simpa [iteratedDeriv_succ] using hd
  have hcomp : ∀ {g : ℝ → ℝ} {φ : ℝ × ℝ → ℝ}, ContDiff ℝ (m : ℕ∞) g →
      ContDiffOn ℝ (m : ℕ∞) φ (Set.Ioi (1 : ℝ) ×ˢ Set.uIcc 0 Real.pi) →
      ContDiffOn ℝ (m : ℕ∞) (fun p ↦ g (φ p)) (Set.Ioi (1 : ℝ) ×ˢ Set.uIcc 0 Real.pi) :=
    fun hg hφ ↦ hg.contDiffOn.comp hφ (Set.mapsTo_univ _ _)
  have hint_cd : ContDiffOn ℝ (m : ℕ∞)
      (Function.uncurry fun lam1 θ ↦ (γ * vTheta γ lam1 θ) *
        ((ψ (sTheta γ lam1 θ) + ψ (-sTheta γ lam1 θ)) * deriv (deriv χ) (vTheta γ lam1 θ) +
          (deriv (deriv ψ) (sTheta γ lam1 θ) +
            deriv (deriv ψ) (-sTheta γ lam1 θ)) * χ (vTheta γ lam1 θ)))
      (Set.Ioi (1 : ℝ) ×ˢ Set.uIcc 0 Real.pi) := by
    exact (contDiffOn_const.mul hv_cd).mul
      (((hcomp hψ_m hs_cd).add (hcomp hψ_m hs_cd.neg)).mul (hcomp hχ2_m hv_cd) |>.add
        (((hcomp hψ2_m hs_cd).add (hcomp hψ2_m hs_cd.neg)).mul (hcomp hχ_m hv_cd)))
  exact hint_cd.parametric_intervalIntegral isOpen_Ioi

/-! ### 2. Compact Support of `cartanSlitSlice` Away from `(0, γ)` -/

private lemma tsupport_deriv_deriv_subset {f : ℝ → ℝ} :
    tsupport (deriv (deriv f)) ⊆ tsupport f :=
  fun _ hx ↦ tsupport_deriv_subset (tsupport_deriv_subset hx)

private lemma cartanSlitSlice_eq_zero_of_outside {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 < lam1)
    {ψ χ : ℝ → ℝ} (houtside : ∀ v : ℝ, 0 < v → 0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 →
      let s := slitCutSqrt γ lam1 v
      (v ∉ tsupport χ) ∨ (s ∉ tsupport ψ ∧ -s ∉ tsupport ψ)) :
    cartanSlitSlice γ ψ χ lam1 = 0 := by
  rw [cartanSlitSlice_def]
  have hlt : -slitRootPlus γ lam1 < -slitRootMinus γ lam1 := by
    linarith [(slitRootMinus_lt_slitRootPlus hγ hlam1).1]
  rw [intervalIntegral.integral_of_le hlt.le]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ ?_
  rcases eq_or_ne v (-slitRootMinus γ lam1) with rfl | hvp
  · have hs0 : slitCutSqrt γ lam1 (-slitRootMinus γ lam1) = 0 := by
      rw [slitCutSqrt_def]
      have hfac := slitRoot_factorization_real γ lam1 hlam1.le (slitRootMinus γ lam1)
      have hr : 2 * γ * lam1 * (-slitRootMinus γ lam1) -
          (-slitRootMinus γ lam1) ^ 2 - γ ^ 2 = 0 := by linarith
      rw [hr, Real.sqrt_zero]
    simp [hs0]
  · have hm_pos : 0 < -slitRootPlus γ lam1 := by
      linarith [(slitRootMinus_lt_slitRootPlus hγ hlam1).2]
    have hv_pos : 0 < v := hm_pos.trans hv.1
    have hv_mem : v ∈ Set.Ioo (-slitRootPlus γ lam1) (-slitRootMinus γ lam1) :=
      ⟨hv.1, lt_of_le_of_ne hv.2 hvp⟩
    have hq_pos : 0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 := by
      have hfac := slitRoot_factorization_real γ lam1 hlam1.le (-v)
      have hmul : (v - -slitRootPlus γ lam1) * (v - -slitRootMinus γ lam1) < 0 :=
        mul_neg_of_pos_of_neg (by linarith [hv_mem.1]) (by linarith [hv_mem.2])
      nlinarith
    rcases houtside v hv_pos hq_pos with hv_out | ⟨hs_out, hms_out⟩
    · have hc0 : χ v = 0 := image_eq_zero_of_notMem_tsupport hv_out
      have hc2 : deriv (deriv χ) v = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hv_out (tsupport_deriv_deriv_subset h)
      simp [hc0, hc2]
    · have hp1 : ψ (slitCutSqrt γ lam1 v) = 0 := image_eq_zero_of_notMem_tsupport hs_out
      have hp2 : ψ (-slitCutSqrt γ lam1 v) = 0 := image_eq_zero_of_notMem_tsupport hms_out
      have hp3 : deriv (deriv ψ) (slitCutSqrt γ lam1 v) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hs_out (tsupport_deriv_deriv_subset h)
      have hp4 : deriv (deriv ψ) (-slitCutSqrt γ lam1 v) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hms_out (tsupport_deriv_deriv_subset h)
      simp [hp1, hp2, hp3, hp4]

/-- If $\psi, \chi$ have compact supports with $\mathrm{supp}\,\chi \subset (0, \infty)$
and $(0, \gamma) \notin \mathrm{supp}\,\psi \times \mathrm{supp}\,\chi$, then
$x_\gamma(\pm u, v)$ stays strictly bounded in a compact subinterval $(a, b) \subset (1, \infty)$
on $(\mathrm{supp}\,\psi \cup -\mathrm{supp}\,\psi) \times \mathrm{supp}\,\chi$, and
`cartanSlitSlice γ ψ χ` vanishes near both $a$ and $b$ as well as on $(1, \infty) \setminus [a, b]$.
-/
theorem exists_Ioo_subset_Ioi_one_cartanSlitSlice {γ : ℝ} (hγ : 0 < γ)
    {ψ χ : ℝ → ℝ} (hψ_supp : HasCompactSupport ψ) (hχ_supp : HasCompactSupport χ)
    (hχ_pos : tsupport χ ⊆ Set.Ioi 0) (havoid : ¬((0 : ℝ) ∈ tsupport ψ ∧ γ ∈ tsupport χ)) :
    ∃ a b : ℝ, 1 < a ∧ a < b ∧
      (∀ u v : ℝ, (u ∈ tsupport ψ ∨ -u ∈ tsupport ψ) → v ∈ tsupport χ →
        cartanVar γ u v ∈ Set.Ioo a b) ∧
      (cartanSlitSlice γ ψ χ =ᶠ[nhds a] 0) ∧
      (cartanSlitSlice γ ψ χ =ᶠ[nhds b] 0) ∧
      (∀ lam1 ∈ Set.Ioi (1 : ℝ), lam1 ∉ Set.Icc a b → cartanSlitSlice γ ψ χ lam1 = 0) := by
  let K : Set (ℝ × ℝ) := tsupport ψ ×ˢ tsupport χ
  by_cases hKne : K.Nonempty
  · have hK_cpt : IsCompact K := hψ_supp.isCompact.prod hχ_supp.isCompact
    have hx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cartanVar γ p.1 p.2) K := by
      have hfn : (fun p : ℝ × ℝ ↦ cartanVar γ p.1 p.2) =
          fun p ↦ (p.1 ^ 2 + p.2 ^ 2 + γ ^ 2) / (2 * γ * p.2) :=
        funext fun p ↦ cartanVar_def γ p.1 p.2
      rw [hfn]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_
      have hv_pos : 0 < p.2 := hχ_pos hp.2
      positivity
    obtain ⟨pmin, hpmin_mem, hpmin_le⟩ := hK_cpt.exists_isMinOn hKne hx_cont
    obtain ⟨pmax, hpmax_mem, hpmax_ge⟩ := hK_cpt.exists_isMaxOn hKne hx_cont
    set m₁ : ℝ := cartanVar γ pmin.1 pmin.2
    set m₂ : ℝ := cartanVar γ pmax.1 pmax.2
    have hm1_gt : 1 < m₁ := by
      apply one_lt_cartanVar hγ (hχ_pos hpmin_mem.2)
      rintro ⟨h0, hγp⟩
      exact havoid ⟨h0 ▸ hpmin_mem.1, hγp ▸ hpmin_mem.2⟩
    have hm1_le_m2 : m₁ ≤ m₂ := hpmin_le hpmax_mem
    have hzero_out : ∀ lam1 : ℝ, 1 < lam1 → (lam1 < m₁ ∨ m₂ < lam1) →
        cartanSlitSlice γ ψ χ lam1 = 0 := by
      intro lam1 hlam1 hrange
      refine cartanSlitSlice_eq_zero_of_outside hγ hlam1 fun v hv_pos hq_pos ↦ ?_
      by_cases hv : v ∈ tsupport χ
      · right
        have hcartan : cartanVar γ (slitCutSqrt γ lam1 v) v = lam1 := by
          rw [cartanVar_def, slitCutSqrt_def, Real.sq_sqrt hq_pos.le]
          field_simp [hγ.ne', hv_pos.ne']; ring
        have hcartan_neg : cartanVar γ (-slitCutSqrt γ lam1 v) v = lam1 := by
          rw [cartanVar_def, neg_sq, ← cartanVar_def, hcartan]
        constructor <;> intro hs
        · have h1 := hpmin_le (Set.mk_mem_prod hs hv)
          have h2 := hpmax_ge (Set.mk_mem_prod hs hv)
          dsimp [m₁, m₂] at h1 h2 hrange
          rcases hrange with hlt | hgt <;> linarith [h1, h2, hcartan]
        · have h1 := hpmin_le (Set.mk_mem_prod hs hv)
          have h2 := hpmax_ge (Set.mk_mem_prod hs hv)
          dsimp [m₁, m₂] at h1 h2 hrange
          rcases hrange with hlt | hgt <;> linarith [h1, h2, hcartan_neg]
      · exact Or.inl hv
    refine ⟨(1 + m₁) / 2, m₂ + 1, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
    · intro u v hu hv
      have hc : cartanVar γ (-u) v = cartanVar γ u v := by simp [cartanVar_def]
      rcases hu with hu1 | hu2
      · have hmin := hpmin_le (Set.mk_mem_prod hu1 hv)
        have hmax := hpmax_ge (Set.mk_mem_prod hu1 hv)
        dsimp [m₁, m₂] at hmin hmax
        exact ⟨by linarith, by linarith⟩
      · have hmin := hpmin_le (Set.mk_mem_prod hu2 hv)
        have hmax := hpmax_ge (Set.mk_mem_prod hu2 hv)
        dsimp [m₁, m₂] at hmin hmax
        rw [← hc]
        exact ⟨by linarith, by linarith⟩
    · filter_upwards [Ioo_mem_nhds (by linarith : 1 < (1 + m₁) / 2)
        (by linarith : (1 + m₁) / 2 < m₁)] with lam1 hlam1
      exact hzero_out lam1 hlam1.1 (Or.inl hlam1.2)
    · filter_upwards [isOpen_Ioi.mem_nhds (by linarith : m₂ < m₂ + 1)] with lam1 hlam1
      exact hzero_out lam1 (by linarith [hm1_gt, hm1_le_m2, Set.mem_Ioi.mp hlam1]) (Or.inr hlam1)
    · intro lam1 hlam1 hnot
      have hor : lam1 < (1 + m₁) / 2 ∨ m₂ + 1 < lam1 :=
        not_and_or.mp hnot |>.imp not_le.mp not_le.mp
      rcases hor with h1 | h2
      · exact hzero_out lam1 hlam1 (Or.inl (by linarith))
      · exact hzero_out lam1 hlam1 (Or.inr (by linarith))
  · have hempty : tsupport ψ = ∅ ∨ tsupport χ = ∅ := by
      rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact Set.prod_eq_empty_iff.mp hKne
    have hzero_all : ∀ lam1 : ℝ, 1 < lam1 → cartanSlitSlice γ ψ χ lam1 = 0 := by
      intro lam1 hlam1
      refine cartanSlitSlice_eq_zero_of_outside hγ hlam1 fun v _ _ ↦ ?_
      rcases hempty with hψ0 | hχ0
      · right; simp [hψ0]
      · left; simp [hχ0]
    refine ⟨2, 3, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro u v hu hv
      rcases hempty with hψ0 | hχ0
      · rcases hu with h1 | h1 <;> simp [hψ0] at h1
      · simp [hχ0] at hv
    · filter_upwards [Ioo_mem_nhds (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)]
        with lam1 hlam1
      exact hzero_all lam1 hlam1.1
    · filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 3)] with lam1 hlam1
      exact hzero_all lam1 hlam1
    · intro lam1 hlam1 _; exact hzero_all lam1 hlam1

/-! ### 3. Cartan Change of Variables `(λ₁, v) ↔ (u, v)` -/

private lemma cartanVar_strictMonoOn_Ioi {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) :
    StrictMonoOn (fun u : ℝ ↦ cartanVar γ u v) (Set.Ioi 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have h1 : 0 < u₁ := hu₁
  dsimp only
  rw [cartanVar_def, cartanVar_def]
  exact div_lt_div_of_pos_right (by nlinarith) (by positivity)

private lemma cartanVar_image_Ioi {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) :
    (fun u : ℝ ↦ cartanVar γ u v) '' Set.Ioi 0 = Set.Ioi ((v ^ 2 + γ ^ 2) / (2 * γ * v)) := by
  ext lam1
  simp only [Set.mem_image, Set.mem_Ioi, cartanVar_def]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact div_lt_div_of_pos_right (by nlinarith [sq_pos_of_pos hu]) (by positivity)
  · intro hlam1
    have hq_pos : 0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 := by
      have hden : 0 < 2 * γ * v := by positivity
      rw [div_lt_iff₀ hden] at hlam1
      linarith
    refine ⟨slitCutSqrt γ lam1 v, ?_, ?_⟩
    · rw [slitCutSqrt_def]; exact Real.sqrt_pos.mpr hq_pos
    · rw [slitCutSqrt_def, Real.sq_sqrt hq_pos.le]
      field_simp [hγ.ne', hv.ne']; ring

private lemma one_le_x0 {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) :
    1 ≤ (v ^ 2 + γ ^ 2) / (2 * γ * v) := by
  rw [one_le_div (by positivity)]
  nlinarith [sq_nonneg (v - γ)]

private lemma region_equiv {γ lam1 v : ℝ} (hγ : 0 < γ) :
    (0 < v ∧ (v ^ 2 + γ ^ 2) / (2 * γ * v) < lam1) ↔
      (1 < lam1 ∧ v ∈ Set.Ioo (-slitRootPlus γ lam1) (-slitRootMinus γ lam1)) := by
  constructor
  · rintro ⟨hv, hlam1⟩
    have h1 : 1 < lam1 := lt_of_le_of_lt (one_le_x0 hγ hv) hlam1
    have hden : 0 < 2 * γ * v := by positivity
    rw [div_lt_iff₀ hden] at hlam1
    have hfac := slitRoot_factorization_real γ lam1 h1.le (-v)
    have hmul : (v - -slitRootPlus γ lam1) * (v - -slitRootMinus γ lam1) < 0 := by nlinarith
    have hlt := (slitRootMinus_lt_slitRootPlus hγ h1).1
    rcases mul_neg_iff.mp hmul with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · exact ⟨h1, by linarith, by linarith⟩
    · exfalso; linarith
  · rintro ⟨hlam1, hv⟩
    have hm_pos : 0 < -slitRootPlus γ lam1 := by
      linarith [(slitRootMinus_lt_slitRootPlus hγ hlam1).2]
    have hv_pos : 0 < v := hm_pos.trans hv.1
    have hfac := slitRoot_factorization_real γ lam1 hlam1.le (-v)
    have hmul : (v - -slitRootPlus γ lam1) * (v - -slitRootMinus γ lam1) < 0 :=
      mul_neg_of_pos_of_neg (by linarith [hv.1]) (by linarith [hv.2])
    have hq_pos : 0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 := by nlinarith
    refine ⟨hv_pos, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    linarith

/-- Cartan coordinate change of variables $(\lambda_1, v) \leftrightarrow (u, v)$: for any
continuous weight $h$ on $(1, \infty)$ and test functions $\psi, \chi \in C_c^2$ whose support
avoids $(0, \gamma)$ and stays inside $x_\gamma(u, v) \in [a, b] \subset (1, \infty)$,
$\int_a^b h(\lambda_1)\, S_{\psi,\chi}(\gamma; \lambda_1)\, d\lambda_1
= \int_0^\infty \int_{\mathbb{R}} h(x_\gamma(u, v))\,
(\psi(u)\chi''(v) + \psi''(u)\chi(v))\, du\, dv$. -/
theorem integral_cartanSlitSlice_eq {γ a b : ℝ} (hγ : 0 < γ) (ha : 1 < a) (hab : a < b)
    {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Ioi 1))
    {ψ χ : ℝ → ℝ} (hψ_cont : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ)
    (hχ_cont : ContDiff ℝ 2 χ) (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Set.Ioi 0)
    (hs_bounds : ∀ u v : ℝ, (u ∈ tsupport ψ ∨ -u ∈ tsupport ψ) → v ∈ tsupport χ →
      cartanVar γ u v ∈ Set.Icc a b) :
    (∫ lam1 in a..b, h lam1 * cartanSlitSlice γ ψ χ lam1) =
      ∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
        h (cartanVar γ u v) * (ψ u * deriv (deriv χ) v + deriv (deriv ψ) u * χ v) := by
  have hψ2_cont : Continuous (deriv (deriv ψ)) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hψ_cont).2.2.continuous_deriv (by norm_num)
  have hχ2_cont : Continuous (deriv (deriv χ)) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hχ_cont).2.2.continuous_deriv (by norm_num)
  have hψ_meas : Measurable ψ := hψ_cont.continuous.measurable
  have hχ_meas : Measurable χ := hχ_cont.continuous.measurable
  have hψ2_meas : Measurable (deriv (deriv ψ)) := hψ2_cont.measurable
  have hχ2_meas : Measurable (deriv (deriv χ)) := hχ2_cont.measurable
  let G : ℝ → ℝ → ℝ := fun u v ↦ ψ u * deriv (deriv χ) v + deriv (deriv ψ) u * χ v
  let h0 : ℝ → ℝ := (Set.Icc a b).piecewise h 0
  have hsub_ab : Set.Icc a b ⊆ Set.Ioi 1 := fun _ hx ↦ lt_of_lt_of_le ha hx.1
  have hh0_meas : Measurable h0 :=
    (hh_cont.mono hsub_ab).measurable_piecewise continuousOn_const measurableSet_Icc
  have hh_icc : ∀ u v : ℝ, (u ∈ tsupport ψ ∨ -u ∈ tsupport ψ) → v ∈ tsupport χ →
      h0 (cartanVar γ u v) = h (cartanVar γ u v) := fun u v hu hv ↦ by
    dsimp [h0]; rw [Set.piecewise_eq_of_mem _ _ _ (hs_bounds u v hu hv)]
  have hG_supp : ∀ u v : ℝ, G u v ≠ 0 → u ∈ tsupport ψ ∧ v ∈ tsupport χ := by
    intro u v hne
    by_contra hnot
    rw [not_and_or] at hnot
    rcases hnot with hu | hv
    · have h1 : ψ u = 0 := image_eq_zero_of_notMem_tsupport hu
      have h2 : deriv (deriv ψ) u = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hu (tsupport_deriv_deriv_subset hm)
      exact hne (by dsimp [G]; simp [h1, h2])
    · have h1 : χ v = 0 := image_eq_zero_of_notMem_tsupport hv
      have h2 : deriv (deriv χ) v = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hv (tsupport_deriv_deriv_subset hm)
      exact hne (by dsimp [G]; simp [h1, h2])
  have hF_eq : ∀ u v : ℝ, h (cartanVar γ u v) * G u v = h0 (cartanVar γ u v) * G u v := by
    intro u v
    by_cases hG0 : G u v = 0
    · simp [hG0]
    · obtain ⟨hu, hv⟩ := hG_supp u v hG0
      rw [hh_icc u v (Or.inl hu) hv]
  have hF_supp : ∀ u v : ℝ, h0 (cartanVar γ u v) * G u v ≠ 0 →
      (u, v) ∈ tsupport ψ ×ˢ tsupport χ := by
    intro u v hne
    have hG0 : G u v ≠ 0 := fun h0' ↦ hne (by simp [h0'])
    exact hG_supp u v hG0
  obtain ⟨Ru, hRu⟩ := hψ_supp.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Rv, hRv⟩ := hχ_supp.isCompact.isBounded.subset_closedBall 0
  set Bu : ℝ := max Ru 0 + 1
  set Bv : ℝ := max Rv 0 + 1
  let Kp : Set (ℝ × ℝ) := tsupport ψ ×ˢ tsupport χ
  have hKp_cpt : IsCompact Kp := hψ_supp.isCompact.prod hχ_supp.isCompact
  have hF_cont_Kp : ContinuousOn (fun p : ℝ × ℝ ↦ h (cartanVar γ p.1 p.2) * G p.1 p.2) Kp := by
    have hx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cartanVar γ p.1 p.2) Kp := by
      have hfn : (fun p : ℝ × ℝ ↦ cartanVar γ p.1 p.2) =
          fun p ↦ (p.1 ^ 2 + p.2 ^ 2 + γ ^ 2) / (2 * γ * p.2) :=
        funext fun p ↦ cartanVar_def γ p.1 p.2
      rw [hfn]
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ by
        have hv_p : 0 < p.2 := hχ_pos hp.2; positivity
    have hh_comp : ContinuousOn (fun p : ℝ × ℝ ↦ h (cartanVar γ p.1 p.2)) Kp :=
      hh_cont.comp hx_cont fun p hp ↦
        lt_of_lt_of_le ha (hs_bounds p.1 p.2 (Or.inl hp.1) hp.2).1
    have hG_cont : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2) := by dsimp [G]; fun_prop
    exact hh_comp.mul hG_cont.continuousOn
  obtain ⟨C0, hC0⟩ := hKp_cpt.exists_bound_of_continuousOn hF_cont_Kp
  set M : ℝ := max C0 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hF_bd : ∀ u v : ℝ, ‖h0 (cartanVar γ u v) * G u v‖ ≤
      if u ∈ Set.Icc (-Bu) Bu ∧ v ∈ Set.Icc (0 : ℝ) Bv then M else 0 := by
    intro u v
    by_cases hp : (u, v) ∈ Kp
    · have hu_in : u ∈ Set.Icc (-Bu) Bu := by
        have hd := Metric.mem_closedBall.mp (hRu hp.1)
        rw [Real.dist_eq, sub_zero, abs_le] at hd
        exact ⟨by linarith [le_max_left Ru 0], by linarith [le_max_left Ru 0]⟩
      have hv_in : v ∈ Set.Icc (0 : ℝ) Bv := by
        have hd := Metric.mem_closedBall.mp (hRv hp.2)
        rw [Real.dist_eq, sub_zero, abs_le] at hd
        exact ⟨(hχ_pos hp.2).le, by linarith [le_max_left Rv 0]⟩
      simp only [hu_in, hv_in, and_self, ↓reduceIte]
      rw [← hF_eq u v]
      exact (hC0 (u, v) hp).trans (le_max_left _ _)
    · have hz : h0 (cartanVar γ u v) * G u v = 0 := by
        by_contra hne; exact hp (hF_supp u v hne)
      rw [hz, norm_zero]
      split_ifs <;> [exact hM_nn; exact le_rfl]
  have hF_lintegral_fin :
      (∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ u : ℝ, ‖h0 (cartanVar γ u v) * G u v‖ₑ) < ⊤ := by
    have hbox : (∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ u : ℝ, ‖h0 (cartanVar γ u v) * G u v‖ₑ) ≤
        ∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ u : ℝ,
          ENNReal.ofReal (if u ∈ Set.Icc (-Bu) Bu ∧ v ∈ Set.Icc (0 : ℝ) Bv then M else 0) := by
      refine MeasureTheory.setLIntegral_mono' measurableSet_Ioi fun v _ ↦
        MeasureTheory.lintegral_mono fun u ↦ ?_
      simpa only [← Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal
        (hF_bd u v)
    have hbox_eval :
        (∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ u : ℝ,
          ENNReal.ofReal (if u ∈ Set.Icc (-Bu) Bu ∧ v ∈ Set.Icc (0 : ℝ) Bv then M else 0)) < ⊤ := by
      have hfactor : ∀ v : ℝ,
          (∫⁻ u : ℝ,
            ENNReal.ofReal (if u ∈ Set.Icc (-Bu) Bu ∧ v ∈ Set.Icc (0 : ℝ) Bv then M else 0)) =
          (if v ∈ Set.Icc (0 : ℝ) Bv then
            ENNReal.ofReal M * MeasureTheory.volume (Set.Icc (-Bu) Bu) else 0) := by
        intro v
        by_cases hv : v ∈ Set.Icc (0 : ℝ) Bv
        · simp only [hv, and_true, ↓reduceIte]
          have hset : (fun u : ℝ ↦ ENNReal.ofReal (if u ∈ Set.Icc (-Bu) Bu then M else 0)) =
              (Set.Icc (-Bu) Bu).indicator (fun _ ↦ ENNReal.ofReal M) := by
            ext u; by_cases hu : u ∈ Set.Icc (-Bu) Bu <;> simp [hu]
          rw [hset, MeasureTheory.lintegral_indicator measurableSet_Icc,
            MeasureTheory.setLIntegral_const]
        · simp [hv]
      simp_rw [hfactor]
      have hsetv : (fun v : ℝ ↦
          if v ∈ Set.Icc (0 : ℝ) Bv then
            ENNReal.ofReal M * MeasureTheory.volume (Set.Icc (-Bu) Bu) else 0) =
          (Set.Icc (0 : ℝ) Bv).indicator
            (fun _ ↦ ENNReal.ofReal M * MeasureTheory.volume (Set.Icc (-Bu) Bu)) := by
        ext v; by_cases hv : v ∈ Set.Icc (0 : ℝ) Bv <;> simp [hv]
      rw [hsetv, MeasureTheory.setLIntegral_indicator measurableSet_Icc,
        MeasureTheory.setLIntegral_const]
      have hμ1 : MeasureTheory.volume (Set.Icc (-Bu) Bu) < ⊤ := by simp
      have hμ2 : MeasureTheory.volume (Set.Icc (0 : ℝ) Bv ∩ Set.Ioi 0) < ⊤ :=
        (MeasureTheory.measure_mono Set.inter_subset_left).trans_lt (by simp)
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hμ1) hμ2
    exact lt_of_le_of_lt hbox hbox_eval
  let Kker : ℝ → ℝ → ℝ := fun lam1 v ↦
    if lam1 ∈ Set.Icc a b ∧ v ∈ Set.Ioo (-slitRootPlus γ lam1) (-slitRootMinus γ lam1) then
      h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) *
        (G (slitCutSqrt γ lam1 v) v + G (-slitCutSqrt γ lam1 v) v)
    else 0
  have h1D_lint : ∀ v ∈ Set.Ioi (0 : ℝ),
      (∫⁻ lam1 : ℝ, ‖Kker lam1 v‖ₑ) ≤ ∫⁻ u : ℝ, ‖h0 (cartanVar γ u v) * G u v‖ₑ := by
    intro v hv_pos
    have hv_pos' : 0 < v := hv_pos
    let x0 : ℝ := (v ^ 2 + γ ^ 2) / (2 * γ * v)
    have hsplit : (∫⁻ u : ℝ, ‖h0 (cartanVar γ u v) * G u v‖ₑ) =
        (∫⁻ u in Set.Ioi (0 : ℝ), ‖h0 (cartanVar γ u v) * G u v‖ₑ) +
          (∫⁻ u in Set.Ioi (0 : ℝ), ‖h0 (cartanVar γ (-u) v) * G (-u) v‖ₑ) := by
      rw [← MeasureTheory.lintegral_add_compl _ measurableSet_Ioi, Set.compl_Ioi,
        MeasureTheory.setLIntegral_congr MeasureTheory.Iio_ae_eq_Iic.symm]
      congr 1
      have himg : Neg.neg '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ neg_lt_zero.mpr hx, fun hu ↦ ⟨-u, neg_pos.mpr hu, neg_neg u⟩⟩
      rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
        (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) (fun _ _ _ _ he ↦ neg_injective he)]
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      simp
    have hderiv_phi : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun u' ↦ cartanVar γ u' v) (u / (γ * v)) (Set.Ioi 0) u := by
      intro u _
      rw [show (fun u' ↦ cartanVar γ u' v) = fun u' ↦ (u' ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v)
        from funext fun u' ↦ cartanVar_def γ u' v]
      have hd := (((hasDerivAt_pow 2 u).add_const (v ^ 2)).add_const (γ ^ 2)).div_const
        (2 * γ * v)
      exact hd.hasDerivWithinAt.congr_deriv (by simp; ring)
    have hinj_phi : Set.InjOn (fun u : ℝ ↦ cartanVar γ u v) (Set.Ioi 0) :=
      (cartanVar_strictMonoOn_Ioi hγ hv_pos').injOn
    have hiff_reg : ∀ lam1 : ℝ,
        (lam1 ∈ Set.Icc a b ∧ v ∈ Set.Ioo (-slitRootPlus γ lam1) (-slitRootMinus γ lam1)) ↔
          (lam1 ∈ Set.Icc a b ∧ lam1 ∈ Set.Ioi x0) := fun lam1 ↦ by
      constructor
      · rintro ⟨hicc, hv⟩
        exact ⟨hicc, ((region_equiv hγ).mpr ⟨lt_of_lt_of_le ha hicc.1, hv⟩).2⟩
      · rintro ⟨hicc, hx0⟩
        exact ⟨hicc, ((region_equiv hγ).mp ⟨hv_pos', hx0⟩).2⟩
    have hl1 : ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
        (∫⁻ lam1 in Set.Ioi x0,
          ‖(if lam1 ∈ Set.Icc a b then
            h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (sign * slitCutSqrt γ lam1 v) v
            else 0)‖ₑ) =
        ∫⁻ u in Set.Ioi (0 : ℝ), ‖h0 (cartanVar γ (sign * u) v) * G (sign * u) v‖ₑ := by
      intro sign hsign
      rw [← cartanVar_image_Ioi hγ hv_pos',
        MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv_phi
          hinj_phi]
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := hu
      have hs_eq : slitCutSqrt γ (cartanVar γ u v) v = u := by
        rw [slitCutSqrt_def, cartanVar_def]
        have hq : 2 * γ * ((u ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v)) * v - v ^ 2 - γ ^ 2 = u ^ 2 := by
          field_simp [hγ.ne', hv_pos'.ne']; ring
        rw [hq, Real.sqrt_sq hu_pos.le]
      have hderiv_pos : 0 < u / (γ * v) := by positivity
      have hcv : cartanVar γ (sign * u) v = cartanVar γ u v := by
        rcases hsign with rfl | rfl <;> simp [cartanVar_def]
      rw [abs_of_pos hderiv_pos, hcv]
      by_cases hmem : cartanVar γ u v ∈ Set.Icc a b
      · simp only [hmem, ↓reduceIte, hs_eq]
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_mul hderiv_pos.le, ← abs_of_pos hderiv_pos, ← abs_mul]
        congr 2; field_simp [hγ.ne', hv_pos'.ne', hu_pos.ne']
      · have hz : h0 (cartanVar γ u v) = 0 := by simp [h0, hmem]
        simp [hmem, hz]
    have hK_bd : ∀ lam1 : ℝ,
        ‖Kker lam1 v‖ₑ ≤
          (if lam1 ∈ Set.Ioi x0 then
            ‖(if lam1 ∈ Set.Icc a b then
              h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (slitCutSqrt γ lam1 v) v else 0)‖ₑ +
            ‖(if lam1 ∈ Set.Icc a b then
              h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (-slitCutSqrt γ lam1 v) v else 0)‖ₑ
          else 0) := by
      intro lam1
      dsimp [Kker]
      rw [if_congr (hiff_reg lam1) rfl rfl]
      by_cases hicc : lam1 ∈ Set.Icc a b <;> by_cases hx0 : lam1 ∈ Set.Ioi x0
      · simp only [hicc, hx0, and_self, ↓reduceIte]
        have hadd : h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) *
            (G (slitCutSqrt γ lam1 v) v + G (-slitCutSqrt γ lam1 v) v) =
            h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (slitCutSqrt γ lam1 v) v +
            h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (-slitCutSqrt γ lam1 v) v := by ring
        rw [hadd]
        exact eNorm_add_le _ _
      · simp [hicc, hx0]
      · simp [hicc, hx0]
      · simp [hicc, hx0]
    have hm_enorm : Measurable (fun lam1 : ℝ ↦
        ‖if lam1 ∈ Set.Icc a b then
          h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (slitCutSqrt γ lam1 v) v else 0‖ₑ) := by
      have hs : Measurable (fun lam1 : ℝ ↦ slitCutSqrt γ lam1 v) := by
        rw [show (fun lam1 : ℝ ↦ slitCutSqrt γ lam1 v) =
          fun lam1 ↦ Real.sqrt (2 * γ * lam1 * v - v ^ 2 - γ ^ 2) from
          funext fun lam1 ↦ slitCutSqrt_def γ lam1 v]
        fun_prop
      have hG_m : Measurable (fun u : ℝ ↦ G u v) :=
        (hψ_meas.mul measurable_const).add (hψ2_meas.mul measurable_const)
      exact (Measurable.ite measurableSet_Icc
        ((hh0_meas.mul (measurable_const.div hs)).mul (hG_m.comp hs)) measurable_const).eNorm
    have h1p := hl1 1 (Or.inl rfl)
    have h1m := hl1 (-1) (Or.inr rfl)
    simp only [one_mul, neg_mul] at h1p h1m
    calc (∫⁻ lam1 : ℝ, ‖Kker lam1 v‖ₑ)
        ≤ ∫⁻ lam1 : ℝ, (if lam1 ∈ Set.Ioi x0 then
            ‖(if lam1 ∈ Set.Icc a b then
              h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (slitCutSqrt γ lam1 v) v else 0)‖ₑ +
            ‖(if lam1 ∈ Set.Icc a b then
              h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (-slitCutSqrt γ lam1 v) v else 0)‖ₑ
            else 0) := MeasureTheory.lintegral_mono hK_bd
      _ = ∫⁻ lam1 in Set.Ioi x0,
            ‖(if lam1 ∈ Set.Icc a b then
              h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (slitCutSqrt γ lam1 v) v else 0)‖ₑ +
            ‖(if lam1 ∈ Set.Icc a b then
              h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (-slitCutSqrt γ lam1 v) v else 0)‖ₑ := by
          rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi]
          refine MeasureTheory.lintegral_congr fun lam1 ↦ ?_
          by_cases hm : lam1 ∈ Set.Ioi x0 <;> simp [hm]
      _ = (∫⁻ lam1 in Set.Ioi x0,
            ‖(if lam1 ∈ Set.Icc a b then
              h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (slitCutSqrt γ lam1 v) v else 0)‖ₑ) +
          (∫⁻ lam1 in Set.Ioi x0,
            ‖(if lam1 ∈ Set.Icc a b then
              h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (-slitCutSqrt γ lam1 v) v else 0)‖ₑ) :=
          MeasureTheory.lintegral_add_left hm_enorm _
      _ = (∫⁻ u in Set.Ioi (0 : ℝ), ‖h0 (cartanVar γ u v) * G u v‖ₑ) +
          (∫⁻ u in Set.Ioi (0 : ℝ), ‖h0 (cartanVar γ (-u) v) * G (-u) v‖ₑ) := by
          rw [h1p, h1m]
      _ = ∫⁻ u : ℝ, ‖h0 (cartanVar γ u v) * G u v‖ₑ := hsplit.symm
  let μv : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi 0)
  have hK_meas : Measurable (Function.uncurry (fun v lam1 ↦ Kker lam1 v)) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Icc a b ∧
        p.1 ∈ Set.Ioo (-slitRootPlus γ p.2) (-slitRootMinus γ p.2)} := by
      have hm_icc : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Icc a b} :=
        measurableSet_Icc.preimage measurable_snd
      have hsrp : Measurable (fun lam1 : ℝ ↦ -slitRootPlus γ lam1) := by
        rw [show (fun lam1 ↦ -slitRootPlus γ lam1) =
          fun lam1 ↦ γ * (lam1 - Real.sqrt (lam1 ^ 2 - 1)) from
          funext fun lam1 ↦ by rw [slitRootPlus_def]; ring]
        fun_prop
      have hsrm : Measurable (fun lam1 : ℝ ↦ -slitRootMinus γ lam1) := by
        rw [show (fun lam1 ↦ -slitRootMinus γ lam1) =
          fun lam1 ↦ γ * (lam1 + Real.sqrt (lam1 ^ 2 - 1)) from
          funext fun lam1 ↦ by rw [slitRootMinus_def]; ring]
        fun_prop
      exact hm_icc.inter ((measurableSet_lt (hsrp.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst (hsrm.comp measurable_snd)))
    have hval : Measurable (fun p : ℝ × ℝ ↦ h0 p.2 * (γ * p.1 / slitCutSqrt γ p.2 p.1) *
        (G (slitCutSqrt γ p.2 p.1) p.1 + G (-slitCutSqrt γ p.2 p.1) p.1)) := by
      have hs : Measurable (fun p : ℝ × ℝ ↦ slitCutSqrt γ p.2 p.1) := by
        rw [show (fun p : ℝ × ℝ ↦ slitCutSqrt γ p.2 p.1) =
          fun p ↦ Real.sqrt (2 * γ * p.2 * p.1 - p.1 ^ 2 - γ ^ 2) from
          funext fun p ↦ slitCutSqrt_def γ p.2 p.1]
        fun_prop
      have hG_m : Measurable (fun p : ℝ × ℝ ↦ G p.1 p.2) :=
        ((hψ_meas.comp measurable_fst).mul (hχ2_meas.comp measurable_snd)).add
          ((hψ2_meas.comp measurable_fst).mul (hχ_meas.comp measurable_snd))
      exact ((hh0_meas.comp measurable_snd).mul
        ((measurable_const.mul measurable_fst).div hs)).mul
        ((hG_m.comp (hs.prodMk measurable_fst)).add
          (hG_m.comp (hs.neg.prodMk measurable_fst)))
    refine Measurable.ite hset hval measurable_const
  have hK_int : MeasureTheory.Integrable (Function.uncurry (fun v lam1 ↦ Kker lam1 v))
      (μv.prod MeasureTheory.volume) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_eNorm,
      MeasureTheory.lintegral_prod _ hK_meas.eNorm.aemeasurable]
    refine lt_of_le_of_lt (MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioi
      (Filter.Eventually.of_forall h1D_lint)) hF_lintegral_fin
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have h1D_eq : ∀ v ∈ Set.Ioi (0 : ℝ), (∫ lam1 : ℝ, Kker lam1 v) =
      ∫ u : ℝ, h (cartanVar γ u v) * G u v := by
    intro v hv_pos
    have hv_pos' : 0 < v := hv_pos
    let x0 : ℝ := (v ^ 2 + γ ^ 2) / (2 * γ * v)
    have hiff_reg : ∀ lam1 : ℝ,
        (lam1 ∈ Set.Icc a b ∧ v ∈ Set.Ioo (-slitRootPlus γ lam1) (-slitRootMinus γ lam1)) ↔
          (lam1 ∈ Set.Icc a b ∧ lam1 ∈ Set.Ioi x0) := fun lam1 ↦ by
      constructor
      · rintro ⟨hicc, hv⟩
        exact ⟨hicc, ((region_equiv hγ).mpr ⟨lt_of_lt_of_le ha hicc.1, hv⟩).2⟩
      · rintro ⟨hicc, hx0⟩
        exact ⟨hicc, ((region_equiv hγ).mp ⟨hv_pos', hx0⟩).2⟩
    have hderiv_phi : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun u' ↦ cartanVar γ u' v) (u / (γ * v)) (Set.Ioi 0) u := by
      intro u _
      rw [show (fun u' ↦ cartanVar γ u' v) = fun u' ↦ (u' ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v)
        from funext fun u' ↦ cartanVar_def γ u' v]
      have hd := (((hasDerivAt_pow 2 u).add_const (v ^ 2)).add_const (γ ^ 2)).div_const
        (2 * γ * v)
      exact hd.hasDerivWithinAt.congr_deriv (by simp; ring)
    have hinj_phi : Set.InjOn (fun u : ℝ ↦ cartanVar γ u v) (Set.Ioi 0) :=
      (cartanVar_strictMonoOn_Ioi hγ hv_pos').injOn
    have hu_meas : Measurable (fun u : ℝ ↦ h0 (cartanVar γ u v) * G u v) := by
      have hx_m : Measurable (fun u : ℝ ↦ cartanVar γ u v) := by
        rw [show (fun u : ℝ ↦ cartanVar γ u v) =
          fun u ↦ (u ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v) from funext fun u ↦ cartanVar_def γ u v]
        fun_prop
      have hG_m : Measurable (fun u : ℝ ↦ G u v) :=
        (hψ_meas.mul measurable_const).add (hψ2_meas.mul measurable_const)
      exact (hh0_meas.comp hx_m).mul hG_m
    have hu_int : MeasureTheory.Integrable (fun u : ℝ ↦ h0 (cartanVar γ u v) * G u v) := by
      refine ⟨hu_meas.aestronglyMeasurable, ?_⟩
      rw [MeasureTheory.hasFiniteIntegral_iff_eNorm]
      have hbox : (∫⁻ u : ℝ, ‖h0 (cartanVar γ u v) * G u v‖ₑ) ≤
          ∫⁻ u : ℝ, ENNReal.ofReal (if u ∈ Set.Icc (-Bu) Bu then M else 0) := by
        refine MeasureTheory.lintegral_mono fun u ↦ ?_
        have hb1 := hF_bd u v
        have hb2 : (if u ∈ Set.Icc (-Bu) Bu ∧ v ∈ Set.Icc (0 : ℝ) Bv then M else 0) ≤
            (if u ∈ Set.Icc (-Bu) Bu then M else 0) := by
          by_cases hu : u ∈ Set.Icc (-Bu) Bu <;>
            by_cases hv : v ∈ Set.Icc (0 : ℝ) Bv <;> simp [hu, hv, hM_nn]
        simpa only [← Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using
          ENNReal.ofReal_le_ofReal (hb1.trans hb2)
      refine lt_of_le_of_lt hbox ?_
      have hset : (fun u : ℝ ↦ ENNReal.ofReal (if u ∈ Set.Icc (-Bu) Bu then M else 0)) =
          (Set.Icc (-Bu) Bu).indicator (fun _ ↦ ENNReal.ofReal M) := by
        ext u; by_cases hu : u ∈ Set.Icc (-Bu) Bu <;> simp [hu]
      rw [hset, MeasureTheory.lintegral_indicator measurableSet_Icc,
        MeasureTheory.setLIntegral_const]
      exact ENNReal.mul_lt_top (by simp) (by simp)
    have hsplit_uv : (∫ u : ℝ, h0 (cartanVar γ u v) * G u v) =
        (∫ u in Set.Ioi (0 : ℝ), h0 (cartanVar γ u v) * G u v) +
          (∫ u in Set.Ioi (0 : ℝ), h0 (cartanVar γ (-u) v) * G (-u) v) := by
      rw [← MeasureTheory.integral_add_compl measurableSet_Ioi hu_int, Set.compl_Ioi,
        MeasureTheory.integral_Iic_eq_integral_Iio]
      congr 1
      have himg : Neg.neg '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun ⟨x, hx, he⟩ ↦ he ▸ neg_lt_zero.mpr hx, fun hu ↦ ⟨-u, neg_pos.mpr hu, neg_neg u⟩⟩
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) (fun _ _ _ _ he ↦ neg_injective he)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp
    have h1_boch : ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
        (∫ lam1 in Set.Ioi x0,
          (if lam1 ∈ Set.Icc a b then
            h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (sign * slitCutSqrt γ lam1 v) v
            else 0)) =
        ∫ u in Set.Ioi (0 : ℝ), h0 (cartanVar γ (sign * u) v) * G (sign * u) v := by
      intro sign hsign
      rw [← cartanVar_image_Ioi hγ hv_pos',
        MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv_phi
          hinj_phi]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := hu
      have hs_eq : slitCutSqrt γ (cartanVar γ u v) v = u := by
        rw [slitCutSqrt_def, cartanVar_def]
        have hq : 2 * γ * ((u ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v)) * v - v ^ 2 - γ ^ 2 = u ^ 2 := by
          field_simp [hγ.ne', hv_pos'.ne']; ring
        rw [hq, Real.sqrt_sq hu_pos.le]
      have hderiv_pos : 0 < u / (γ * v) := by positivity
      have hcv : cartanVar γ (sign * u) v = cartanVar γ u v := by
        rcases hsign with rfl | rfl <;> simp [cartanVar_def]
      rw [smul_eq_mul, abs_of_pos hderiv_pos, hcv]
      by_cases hmem : cartanVar γ u v ∈ Set.Icc a b
      · simp only [hmem, ↓reduceIte, hs_eq]
        field_simp [hγ.ne', hv_pos'.ne', hu_pos.ne']
      · have hz : h0 (cartanVar γ u v) = 0 := by simp [h0, hmem]
        simp [hmem, hz]
    have hl_int : ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
        MeasureTheory.IntegrableOn (fun lam1 : ℝ ↦
          if lam1 ∈ Set.Icc a b then
            h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (sign * slitCutSqrt γ lam1 v) v
            else 0) (Set.Ioi x0) := by
      intro sign hsign
      have hm : Measurable (fun lam1 : ℝ ↦
          if lam1 ∈ Set.Icc a b then
            h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (sign * slitCutSqrt γ lam1 v) v
            else 0) := by
        have hs : Measurable (fun lam1 : ℝ ↦ slitCutSqrt γ lam1 v) := by
          rw [show (fun lam1 : ℝ ↦ slitCutSqrt γ lam1 v) =
            fun lam1 ↦ Real.sqrt (2 * γ * lam1 * v - v ^ 2 - γ ^ 2) from
            funext fun lam1 ↦ slitCutSqrt_def γ lam1 v]
          fun_prop
        have hG_m : Measurable (fun u : ℝ ↦ G u v) :=
          (hψ_meas.mul measurable_const).add (hψ2_meas.mul measurable_const)
        exact Measurable.ite measurableSet_Icc
          ((hh0_meas.mul (measurable_const.div hs)).mul
            (hG_m.comp (measurable_const.mul hs))) measurable_const
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [MeasureTheory.hasFiniteIntegral_iff_eNorm, ← cartanVar_image_Ioi hγ hv_pos',
        MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv_phi
          hinj_phi]
      have hfin_side : (∫⁻ u in Set.Ioi (0 : ℝ),
          ‖h0 (cartanVar γ (sign * u) v) * G (sign * u) v‖ₑ) < ⊤ := by
        rcases hsign with rfl | rfl
        · simp only [one_mul]
          exact lt_of_le_of_lt (MeasureTheory.setLIntegral_le_lintegral _ _)
            (MeasureTheory.hasFiniteIntegral_iff_eNorm.mp hu_int.2)
        · have himg : Neg.neg '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
            ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
            exact ⟨fun ⟨x, hx, he⟩ ↦ he ▸ neg_lt_zero.mpr hx,
              fun hu ↦ ⟨-u, neg_pos.mpr hu, neg_neg u⟩⟩
          have heq_l : (∫⁻ u in Set.Ioi (0 : ℝ),
              ‖h0 (cartanVar γ (-1 * u) v) * G (-1 * u) v‖ₑ) =
              ∫⁻ u in Set.Iio (0 : ℝ), ‖h0 (cartanVar γ u v) * G u v‖ₑ := by
            rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
              measurableSet_Ioi (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt)
              (fun _ _ _ _ he ↦ neg_injective he)]
            refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp
          rw [heq_l]
          exact lt_of_le_of_lt (MeasureTheory.setLIntegral_le_lintegral _ _)
            (MeasureTheory.hasFiniteIntegral_iff_eNorm.mp hu_int.2)
      refine lt_of_le_of_lt (le_of_eq ?_) hfin_side
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := hu
      have hs_eq : slitCutSqrt γ (cartanVar γ u v) v = u := by
        rw [slitCutSqrt_def, cartanVar_def]
        have hq : 2 * γ * ((u ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v)) * v - v ^ 2 - γ ^ 2 = u ^ 2 := by
          field_simp [hγ.ne', hv_pos'.ne']; ring
        rw [hq, Real.sqrt_sq hu_pos.le]
      have hderiv_pos : 0 < u / (γ * v) := by positivity
      have hcv : cartanVar γ (sign * u) v = cartanVar γ u v := by
        rcases hsign with rfl | rfl <;> simp [cartanVar_def]
      rw [abs_of_pos hderiv_pos, hcv]
      by_cases hmem : cartanVar γ u v ∈ Set.Icc a b
      · simp only [hmem, ↓reduceIte, hs_eq]
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_mul hderiv_pos.le, ← abs_of_pos hderiv_pos, ← abs_mul]
        congr 2; field_simp [hγ.ne', hv_pos'.ne', hu_pos.ne']
      · have hz : h0 (cartanVar γ u v) = 0 := by simp [h0, hmem]
        simp [hmem, hz]
    have hK_eq_add : ∀ lam1 : ℝ, Kker lam1 v =
        (if lam1 ∈ Set.Ioi x0 then
          (if lam1 ∈ Set.Icc a b then
            h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (1 * slitCutSqrt γ lam1 v) v else 0) +
          (if lam1 ∈ Set.Icc a b then
            h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (-1 * slitCutSqrt γ lam1 v) v else 0)
        else 0) := by
      intro lam1
      dsimp [Kker]
      rw [if_congr (hiff_reg lam1) rfl rfl]
      by_cases hicc : lam1 ∈ Set.Icc a b <;> by_cases hx0 : lam1 ∈ Set.Ioi x0
      · simp only [hicc, hx0, and_self, ↓reduceIte, one_mul, neg_mul]; ring
      · simp [hicc, hx0]
      · simp [hicc, hx0]
      · simp [hicc, hx0]
    simp_rw [hK_eq_add]
    have hset_ind : (fun lam1 : ℝ ↦
        if lam1 ∈ Set.Ioi x0 then
          (if lam1 ∈ Set.Icc a b then
            h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (1 * slitCutSqrt γ lam1 v) v else 0) +
          (if lam1 ∈ Set.Icc a b then
            h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) * G (-1 * slitCutSqrt γ lam1 v) v else 0)
        else 0) =
        (Set.Ioi x0).indicator (fun lam1 ↦
          (if lam1 ∈ Set.Icc a b then
            h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) *
              G (1 * slitCutSqrt γ lam1 v) v else 0) +
          (if lam1 ∈ Set.Icc a b then
            h0 lam1 * (γ * v / slitCutSqrt γ lam1 v) *
              G (-1 * slitCutSqrt γ lam1 v) v else 0)) := by
      ext lam1; by_cases hx0 : lam1 ∈ Set.Ioi x0 <;> simp [hx0]
    have h_pos_boch := h1_boch 1 (Or.inl rfl)
    have h_neg_boch := h1_boch (-1) (Or.inr rfl)
    have h_pos_int := hl_int 1 (Or.inl rfl)
    have h_neg_int := hl_int (-1) (Or.inr rfl)
    simp only [one_mul, neg_mul] at h_pos_boch h_neg_boch h_pos_int h_neg_int
    rw [hset_ind, MeasureTheory.integral_indicator measurableSet_Ioi]
    simp only [one_mul, neg_mul]
    rw [MeasureTheory.integral_add h_pos_int h_neg_int, h_pos_boch, h_neg_boch, ← hsplit_uv]
    exact MeasureTheory.integral_congr_ae (.of_forall fun u ↦ (hF_eq u v).symm)
  have houter_eq : (∫ lam1 : ℝ, ∫ v in Set.Ioi (0 : ℝ), Kker lam1 v) =
      ∫ lam1 in a..b, h lam1 * cartanSlitSlice γ ψ χ lam1 := by
    have hinner_lam1 : ∀ lam1 : ℝ, (∫ v in Set.Ioi (0 : ℝ), Kker lam1 v) =
        if lam1 ∈ Set.Icc a b then h lam1 * cartanSlitSlice γ ψ χ lam1 else 0 := by
      intro lam1
      by_cases hmem : lam1 ∈ Set.Icc a b
      · simp only [hmem, ↓reduceIte]
        have hlam1 : 1 < lam1 := lt_of_lt_of_le ha hmem.1
        have hlt : -slitRootPlus γ lam1 < -slitRootMinus γ lam1 := by
          linarith [(slitRootMinus_lt_slitRootPlus hγ hlam1).1]
        have hm_pos : 0 < -slitRootPlus γ lam1 := by
          linarith [(slitRootMinus_lt_slitRootPlus hγ hlam1).2]
        have hsub : Set.Ioo (-slitRootPlus γ lam1) (-slitRootMinus γ lam1) ⊆ Set.Ioi 0 :=
          fun _ hv ↦ hm_pos.trans hv.1
        have hrew : (fun v : ℝ ↦ Kker lam1 v) =
            (Set.Ioo (-slitRootPlus γ lam1) (-slitRootMinus γ lam1)).indicator (fun v ↦
              h lam1 * (γ * v / slitCutSqrt γ lam1 v) * (G (slitCutSqrt γ lam1 v) v +
                G (-slitCutSqrt γ lam1 v) v)) := by
          ext v
          dsimp [Kker]
          by_cases hv : v ∈ Set.Ioo (-slitRootPlus γ lam1) (-slitRootMinus γ lam1)
          · simp only [hmem, hv, and_self, ↓reduceIte, Set.indicator_of_mem]
            dsimp [h0]; rw [Set.piecewise_eq_of_mem _ _ _ hmem]
          · simp [hv]
        rw [hrew, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_right.mpr hsub, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hlt.le]
        simp_rw [mul_assoc]
        rw [intervalIntegral.integral_const_mul, cartanSlitSlice_def]
        congr 1
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        dsimp [G]; ring
      · simp only [hmem, ↓reduceIte]
        have h0' : (fun v : ℝ ↦ Kker lam1 v) = fun _ ↦ 0 := by
          ext v; dsimp only [Kker]; simp only [hmem, false_and, ↓reduceIte]
        rw [h0', MeasureTheory.integral_zero]
    simp_rw [hinner_lam1]
    have hind : (fun lam1 : ℝ ↦
        if lam1 ∈ Set.Icc a b then h lam1 * cartanSlitSlice γ ψ χ lam1 else 0) =
        (Set.Icc a b).indicator (fun lam1 ↦ h lam1 * cartanSlitSlice γ ψ χ lam1) := by
      ext lam1; by_cases hm : lam1 ∈ Set.Icc a b <;> simp [hm]
    rw [hind, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  calc (∫ lam1 in a..b, h lam1 * cartanSlitSlice γ ψ χ lam1)
      = ∫ lam1 : ℝ, ∫ v in Set.Ioi (0 : ℝ), Kker lam1 v := houter_eq.symm
    _ = ∫ v in Set.Ioi (0 : ℝ), ∫ lam1 : ℝ, Kker lam1 v := hswap.symm
    _ = ∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, h (cartanVar γ u v) * G u v :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h1D_eq

end

end Papers.arxiv_2308_05682
