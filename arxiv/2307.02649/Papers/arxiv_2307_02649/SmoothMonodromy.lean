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

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2307_02649.SmoothDarboux
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Monodromy of Smooth Darboux Transforms and Circle Resonances

Right-$\mathbb{H}$-module structure of $\mathrm{d}_\mu$-parallel sections, sections with
multipliers, the smooth monodromy characterization of periodic Darboux transforms, second-order
ODE elimination for $\mathcal{D}_\mu$-parallel sections, and closed-form resonance analysis of
Darboux transforms of a singly-wrapped circle under standard Lean axioms, formalizing §2.2 of
Cho, Leschke, and
Ogata, *Periodic discrete Darboux transforms* (`arXiv:2307.02649v1`, lines 539–636).

## Main declarations

- `smoothConnParallelSubmodule`, `IsMultiplierSection`,
  `periodic_smoothDarboux_iff_exists_multiplier`.
- `beta_eq_of_isSmoothCalDParallelOn_univ`, `deriv_deriv_alpha_of_isSmoothCalDParallelOn_univ`,
  `isSmoothCalDParallelOn_univ_of_deriv_deriv_alpha`, `periodic_curveGauge_iff_periodic_alpha`.
- `smoothJkCircle`, `isSmoothPolarisedCurveOn_smoothJkCircle`, `smoothCircleAlpha`,
  `smoothCircleBeta`, `isSmoothCalDParallelOn_smoothCircle`,
  `smoothCircleDarboux_mem_pureQuat_iff`, `smoothCircleDarboux_mem_jkPlane_iff`,
  `smoothCircleDarboux_planar_eq`, `smoothCircleMultiplier`, `smoothCircleMultiplier_eq_iff`,
  `periodic_proj_smoothCircleDarboux_of_resonant`, `periodic_smoothCircleDarboux_of_resonant`,
  `smoothCirclePlanarResonant`, `smoothCirclePlanarResonant_eq_darboux`,
  `periodic_smoothCirclePlanarResonant`, `exists_smoothCirclePlanarResonant_regular`,
  `exists_conformalTwoSphere_supset_smoothJkCircle_and_darboux`.

## Source correspondence

Corresponds to `discreteDarboux.tex` (`arXiv:2307.02649v1`), §2.2:
`\label{subsect:twotwo}`, and `\label{eqn:odeAlpha}`.

## Formalization Notes

None.
-/
public section
noncomputable section
namespace Papers.arxiv_2307_02649
open Complex Filter MulOpposite Set Topology
open Quaternion (quatI quatJ quatK norm_quatJ)
open scoped LinearAlgebra.Projectivization OnePoint Quaternion RealInnerProductSpace RightActions

/-! ### 0. Calculus and periodicity helpers on $\mathbb{C} \hookrightarrow \mathbb{H}$ -/
/-- Derivative of `complexToQuat ∘ f` for a complex curve $f : \mathbb{R} \to \mathbb{C}$. -/
theorem hasDerivAt_complexToQuat {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ complexToQuat (f s)) (complexToQuat f') t := by
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have heq (z : ℂ) : complexToQuat z = z.re • (1 : ℍ[ℝ]) + z.im • quatI := by ext <;> simp
  exact ((hre.smul_const (1 : ℍ[ℝ])).add (him.smul_const quatI)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ heq (f s)) |>.congr_deriv (heq f').symm
/-- Derivative of `quatOfComplexPair (f₀ ·) (f₁ ·)` in left-$\mathbf{j}$ Cayley–Dickson form. -/
theorem hasDerivAt_quatOfComplexPair {f₀ f₁ : ℝ → ℂ} {f₀' f₁' : ℂ} {t : ℝ}
    (hf₀ : HasDerivAt f₀ f₀' t) (hf₁ : HasDerivAt f₁ f₁' t) :
    HasDerivAt (fun s ↦ quatOfComplexPair (f₀ s) (f₁ s)) (quatOfComplexPair f₀' f₁') t :=
  (((hasDerivAt_complexToQuat hf₀).add
    ((hasDerivAt_complexToQuat hf₁).const_mul quatJ)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ quatOfComplexPair_def (f₀ s) (f₁ s))).congr_deriv
    (quatOfComplexPair_def f₀' f₁').symm
/-- Derivative of $t \mapsto \exp(c t)$ for $c \in \mathbb{C}$ and $t \in \mathbb{R}$. -/
theorem hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    simpa [mul_one] using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).const_mul c
  exact (((Complex.hasDerivAt_exp (c * (t : ℂ))).scomp t hlin).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (smul_eq_mul c _)
private lemma periodic_deriv_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {M : ℝ} (hf : Function.Periodic f M) : Function.Periodic (deriv f) M := fun t ↦ by
  have hshift : (fun s : ℝ ↦ f (s + M)) = f := funext hf
  simpa [hshift] using (deriv_comp_add_const f M t).symm

/-! ### 1. Right-$\mathbb{H}$-module of parallel sections and Smooth Monodromy Theorem -/

/-- Right-$\mathbb{H}$-submodule of $\mathrm{d}_\mu$-parallel sections on $I$. -/
def smoothConnParallelSubmodule {I : Set ℝ} (hu : UniqueDiffOn ℝ I) (m : ℝ → ℝ) (μ : ℝ)
    (x : ℝ → ℍ[ℝ]) : Submodule ℍ[ℝ]ᵐᵒᵖ (ℝ → (Fin 2 → ℍ[ℝ])) where
  carrier := {φ | IsSmoothConnParallelOn I m μ x φ}
  zero_mem' := (isSmoothConnParallelOn_iff _ _ _ _ _).2 ⟨differentiableOn_const 0, fun t ht ↦ by
    rw [show (0 : ℝ → Fin 2 → ℍ[ℝ]) = fun _ ↦ 0 from rfl,
      (hasDerivWithinAt_const t I (0 : Fin 2 → ℍ[ℝ])).derivWithin (hu t ht)]; simp⟩
  add_mem' {φ₁ φ₂} h₁' h₂' := by
    obtain ⟨h₁d, h₁e⟩ := (isSmoothConnParallelOn_iff _ _ _ _ _).1 h₁'
    obtain ⟨h₂d, h₂e⟩ := (isSmoothConnParallelOn_iff _ _ _ _ _).1 h₂'
    refine (isSmoothConnParallelOn_iff _ _ _ _ _).2 ⟨h₁d.add h₂d, fun t ht ↦ ?_⟩
    have hd : derivWithin (φ₁ + φ₂) I t = derivWithin φ₁ I t + derivWithin φ₂ I t :=
      (((h₁d t ht).hasDerivWithinAt.add (h₂d t ht).hasDerivWithinAt).congr
        (fun _ _ ↦ rfl) rfl).derivWithin (hu t ht)
    rw [hd, h₁e t ht, h₂e t ht, Pi.add_apply, map_add, smul_add, neg_add]
  smul_mem' c {φ} hφ' := by
    obtain ⟨hφd, hφe⟩ := (isSmoothConnParallelOn_iff _ _ _ _ _).1 hφ'
    have hsmul_at (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt (c • φ) (c • derivWithin φ I t) I t :=
      hasDerivWithinAt_pi.2 fun i ↦
        ((hasDerivWithinAt_pi.1 (hφd t ht).hasDerivWithinAt i).mul_const (unop c)).congr
          (fun _ _ ↦ rfl) rfl
    refine (isSmoothConnParallelOn_iff _ _ _ _ _).2
      ⟨fun t ht ↦ (hsmul_at t ht).differentiableWithinAt, fun t ht ↦ ?_⟩
    rw [(hsmul_at t ht).derivWithin (hu t ht), hφe t ht, Pi.smul_apply,
      (smoothEta I m x t).map_smul c (φ t)]
    exact funext fun i ↦ by simp
@[simp] theorem mem_smoothConnParallelSubmodule {I : Set ℝ} (hu : UniqueDiffOn ℝ I) (m : ℝ → ℝ)
    (μ : ℝ) (x : ℝ → ℍ[ℝ]) (φ : ℝ → (Fin 2 → ℍ[ℝ])) :
    φ ∈ smoothConnParallelSubmodule hu m μ x ↔ IsSmoothConnParallelOn I m μ x φ := by rfl
section MultiplierDefs
variable (M : ℝ) (φ : ℝ → (Fin 2 → ℍ[ℝ])) (h : ℍ[ℝ])
/-- A section $\varphi : \mathbb{R} \to \mathbb{H}^2$ has nonzero right multiplier
$h \in \mathbb{H}^\times$ over period $M$ if $\varphi(t + M) = \varphi(t) h$ for all $t$. -/
def IsMultiplierSection : Prop := h ≠ 0 ∧ ∀ t : ℝ, φ (t + M) = φ t <• h
theorem isMultiplierSection_def :
    IsMultiplierSection M φ h ↔ h ≠ 0 ∧ ∀ t : ℝ, φ (t + M) = φ t <• h := by rfl
@[simp, grind =] theorem isMultiplierSection_iff :
    IsMultiplierSection M φ h ↔ h ≠ 0 ∧ ∀ t : ℝ, φ (t + M) = φ t <• h := by rfl
end MultiplierDefs
/-- Periodicity of `smoothEta` on `Set.univ` for $M$-periodic curve $x$ and polarisation $m$. -/
theorem periodic_smoothEta_univ {M : ℝ} {m : ℝ → ℝ} {x : ℝ → ℍ[ℝ]}
    (hx : Function.Periodic x M) (hm : Function.Periodic m M) :
    Function.Periodic (smoothEta univ m x) M := fun t ↦ by
  have hd : dualCurveDeriv univ m x (t + M) = dualCurveDeriv univ m x t := by
    simp only [dualCurveDeriv_def, derivWithin_univ, hm t, periodic_deriv_of_periodic hx t]
  exact LinearMap.ext fun v ↦ by simp [smoothEta_apply, hx t, hd]
/-- Smooth Monodromy Theorem: for an $M$-periodic curve $(x, m)$ on $\mathbb{R}$ and a
$\mathrm{d}_\mu$-parallel lift $\varphi = \psi(\hat{x})\beta$ with nowhere-zero $\beta$,
$\hat{x}$ is $M$-periodic iff $\varphi$ is a section with nonzero multiplier $h$. -/
theorem periodic_smoothDarboux_iff_exists_multiplier {M μ : ℝ} {m : ℝ → ℝ} {x xHat β : ℝ → ℍ[ℝ]}
    {φ : ℝ → (Fin 2 → ℍ[ℝ])} (hx_per : Function.Periodic x M) (hm_per : Function.Periodic m M)
    (hφ : IsSmoothConnParallelOn univ m μ x φ) (hβ : ∀ t : ℝ, β t ≠ 0)
    (hφ_lift : ∀ t : ℝ, φ t = affineLift (xHat t) <• β t) :
    Function.Periodic xHat M ↔ ∃ h : ℍ[ℝ], IsMultiplierSection M φ h := by
  obtain ⟨hφ_diff, hφ_eq⟩ := (isSmoothConnParallelOn_iff _ _ _ _ _).1 hφ
  have hβ_eq : β = fun t ↦ φ t 1 := funext fun t ↦ by simp [hφ_lift t]
  have hβ_diff : Differentiable ℝ β := by
    rw [hβ_eq]
    intro t
    have h_at : HasDerivAt φ (deriv φ t) t := by
      simpa [derivWithin_univ] using (hφ_diff t trivial).hasDerivWithinAt
    exact (hasDerivAt_pi.1 h_at 1).differentiableAt
  refine ⟨fun hxHat_per ↦ ?_, fun ⟨h, _, hmult⟩ t ↦ ?_⟩
  · set g : ℝ → ℍ[ℝ] := fun t ↦ (β t)⁻¹ * β (t + M)
    have hφ_shift (t : ℝ) : φ (t + M) = φ t <• g t := by
      rw [hφ_lift (t + M), hxHat_per t, hφ_lift t, smul_smul, ← op_mul,
        mul_inv_cancel_left₀ (hβ t)]
    have hg_deriv_zero (t : ℝ) : HasDerivAt g 0 t := by
      have hg_diff : DifferentiableAt ℝ g t := by
        have hinv : HasDerivAt (fun s ↦ (β s)⁻¹) (-(β t)⁻¹ * deriv β t * (β t)⁻¹) t := by
          simpa [derivWithin_univ] using
            hasDerivWithinAt_quat_inv (I := univ) (hβ_diff t).hasDerivAt.hasDerivWithinAt (hβ t)
        have hsh : HasDerivAt (fun s ↦ β (s + M)) (deriv β (t + M)) t :=
          (((hβ_diff (t + M)).hasDerivAt.scomp t
            ((hasDerivAt_id' t).add_const M)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (one_smul ℝ _)
        exact (hinv.mul hsh).differentiableAt
      have hφ1_at : HasDerivAt (fun s ↦ φ s 1) (deriv φ t 1) t :=
        hasDerivAt_pi.1 (by simpa [derivWithin_univ] using (hφ_diff t trivial).hasDerivWithinAt) 1
      have hprod : HasDerivAt (fun s ↦ φ (s + M) 1) (deriv φ t 1 * g t + φ t 1 * deriv g t) t :=
        (hφ1_at.mul hg_diff.hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by simp [hφ_shift s])
      have hchain : HasDerivAt (fun s ↦ φ (s + M) 1) (deriv φ (t + M) 1) t := by
        have h_at : HasDerivAt φ (deriv φ (t + M)) (t + M) := by
          simpa [derivWithin_univ] using (hφ_diff (t + M) trivial).hasDerivWithinAt
        exact (((hasDerivAt_pi.1 h_at 1).scomp t
          ((hasDerivAt_id' t).add_const M)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (one_smul ℝ _)
      have hpar_shift : deriv φ (t + M) 1 = deriv φ t 1 * g t := by
        have h1 := hφ_eq (t + M) trivial; have h2 := hφ_eq t trivial
        rw [derivWithin_univ] at h1 h2
        rw [h1, periodic_smoothEta_univ hx_per hm_per t, hφ_shift t,
          (smoothEta univ m x t).map_smul (op (g t)) (φ t)]
        have h2_1 := congrFun h2 1
        simp only [Pi.neg_apply, Pi.smul_apply, op_smul_eq_mul] at h2_1 ⊢
        rw [← Algebra.smul_mul_assoc, ← neg_mul, ← h2_1]
      have hzero : φ t 1 * deriv g t = 0 :=
        add_left_cancel (((hprod.unique hchain).trans hpar_shift).trans (add_zero _).symm)
      rw [show φ t 1 = β t by simp [hφ_lift t]] at hzero
      exact ((mul_eq_zero.1 hzero).resolve_left (hβ t)) ▸ hg_diff.hasDerivAt
    have hg_const (t : ℝ) : g t = g 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv_zero s).differentiableAt)
        (fun s ↦ (hg_deriv_zero s).deriv) t 0
    exact ⟨g 0, mul_ne_zero (inv_ne_zero (hβ 0)) (hβ (0 + M)),
      fun t ↦ (hφ_shift t).trans (by rw [hg_const t])⟩
  · have hm0 : xHat (t + M) * β (t + M) = xHat t * (β t * h) := by
      simpa [hφ_lift (t + M), hφ_lift t, mul_assoc] using congrFun (hmult t) 0
    have hm1 : β (t + M) = β t * h := by
      simpa [hφ_lift (t + M), hφ_lift t] using congrFun (hmult t) 1
    exact mul_right_cancel₀ (hβ (t + M)) (hm0.trans (hm1 ▸ rfl))

/-! ### 2. Second-order ODE elimination for $\mathcal{D}_\mu$-parallel sections -/
/-- Eliminating $\beta$ from $\alpha' = -x' \beta$ yields $\beta = -(x')^{-1} \alpha'$. -/
theorem beta_eq_of_isSmoothCalDParallelOn_univ {m : ℝ → ℝ} {μ : ℝ} {x α β : ℝ → ℍ[ℝ]}
    (hpar : IsSmoothCalDParallelOn univ m μ x α β) {t : ℝ} (hx' : deriv x t ≠ 0) :
    β t = -(deriv x t)⁻¹ * deriv α t := by
  obtain ⟨-, -, hα_eq, -⟩ := (isSmoothCalDParallelOn_iff _ _ _ _ _ _).1 hpar
  have hα' : deriv α t = -(deriv x t * β t) := by simpa [derivWithin_univ] using hα_eq t trivial
  rw [hα']; simp [hx', ← mul_assoc]
/-- Second-order ODE $\alpha'' = x'' (x')^{-1} \alpha' + (\mu / m) \alpha$ for any
$\mathcal{D}_\mu$-parallel pair $(\alpha, \beta)$ along a $C^2$ polarised curve $x$. -/
theorem hasDerivAt_deriv_alpha_of_isSmoothCalDParallelOn_univ {m : ℝ → ℝ} {μ : ℝ}
    {x α β : ℝ → ℍ[ℝ]} (hx_pol : IsSmoothPolarisedCurveOn univ m x)
    (hx'' : Differentiable ℝ (deriv x)) (hpar : IsSmoothCalDParallelOn univ m μ x α β) (t : ℝ) :
    HasDerivAt (deriv α)
      (deriv (deriv x) t * (deriv x t)⁻¹ * deriv α t + (μ / m t) • α t) t := by
  obtain ⟨-, hβ_on, hα_on, hβ'_on⟩ := (isSmoothCalDParallelOn_iff _ _ _ _ _ _).1 hpar
  obtain ⟨-, -, hx'_on⟩ := (isSmoothPolarisedCurveOn_iff _ _ _).1 hx_pol
  have hα'_eq (s : ℝ) : deriv α s = -(deriv x s * β s) := by
    simpa [derivWithin_univ] using hα_on s trivial
  have hβ_diff : Differentiable ℝ β := differentiableOn_univ.1 hβ_on
  have hβ'_eq : deriv β t = -(μ • (dualCurveDeriv univ m x t * α t)) := by
    simpa [derivWithin_univ] using hβ'_on t trivial
  have hx' : deriv x t ≠ 0 := by simpa [derivWithin_univ] using hx'_on t trivial
  have hmul : deriv x t * dualCurveDeriv univ m x t = (((m t)⁻¹ : ℝ) : ℍ[ℝ]) := by
    rw [← derivWithin_univ]; exact mul_dualCurveDeriv (hx'_on t trivial)
  refine (((hx'' t).hasDerivAt.mul (hβ_diff t).hasDerivAt).neg.congr_of_eventuallyEq
    (Eventually.of_forall hα'_eq)).congr_deriv ?_
  rw [beta_eq_of_isSmoothCalDParallelOn_univ hpar hx', hβ'_eq]
  simp only [neg_add, mul_neg, neg_mul, neg_neg, Algebra.mul_smul_comm, ← mul_assoc]
  rw [hmul, Quaternion.coe_mul_eq_smul, smul_smul, div_eq_mul_inv]
/-- Pointwise second derivative formula $\alpha'' = x'' (x')^{-1} \alpha' + (\mu / m) \alpha$. -/
theorem deriv_deriv_alpha_of_isSmoothCalDParallelOn_univ {m : ℝ → ℝ} {μ : ℝ} {x α β : ℝ → ℍ[ℝ]}
    (hx_pol : IsSmoothPolarisedCurveOn univ m x) (hx'' : Differentiable ℝ (deriv x))
    (hpar : IsSmoothCalDParallelOn univ m μ x α β) (t : ℝ) :
    deriv (deriv α) t = deriv (deriv x) t * (deriv x t)⁻¹ * deriv α t + (μ / m t) • α t :=
  (hasDerivAt_deriv_alpha_of_isSmoothCalDParallelOn_univ hx_pol hx'' hpar t).deriv
/-- Converse reconstruction: any $C^2$ solution $\alpha$ of
$\alpha'' = x'' (x')^{-1} \alpha' + (\mu / m) \alpha$ gives a $\mathcal{D}_\mu$-parallel pair
$(\alpha, -(x')^{-1} \alpha')$. -/
theorem isSmoothCalDParallelOn_univ_of_deriv_deriv_alpha {m : ℝ → ℝ} {μ : ℝ} {x α : ℝ → ℍ[ℝ]}
    (hx_pol : IsSmoothPolarisedCurveOn univ m x) (hx'' : Differentiable ℝ (deriv x))
    (hα : Differentiable ℝ α) (hα'' : Differentiable ℝ (deriv α))
    (hode : ∀ t : ℝ,
      deriv (deriv α) t = deriv (deriv x) t * (deriv x t)⁻¹ * deriv α t + (μ / m t) • α t) :
    IsSmoothCalDParallelOn univ m μ x α (fun t ↦ -(deriv x t)⁻¹ * deriv α t) := by
  obtain ⟨-, -, hx'_on⟩ := (isSmoothPolarisedCurveOn_iff _ _ _).1 hx_pol
  have hx' (t : ℝ) : deriv x t ≠ 0 := by simpa [derivWithin_univ] using hx'_on t trivial
  have hβ_at (t : ℝ) : HasDerivAt (fun s ↦ -(deriv x s)⁻¹ * deriv α s)
      (-(μ • (dualCurveDeriv univ m x t * α t))) t := by
    have hinv : HasDerivAt (fun s ↦ (deriv x s)⁻¹)
        (-(deriv x t)⁻¹ * deriv (deriv x) t * (deriv x t)⁻¹) t := by
      simpa [derivWithin_univ] using
        hasDerivWithinAt_quat_inv (I := univ) (hx'' t).hasDerivAt.hasDerivWithinAt (hx' t)
    refine (((hinv.mul (hα'' t).hasDerivAt).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ neg_mul (deriv x s)⁻¹ (deriv α s))).congr_deriv ?_
    rw [hode t, dualCurveDeriv_def, derivWithin_univ, mul_add]
    simp only [mul_assoc, neg_mul, neg_add_cancel_left, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_smul, div_eq_mul_inv]
  exact (isSmoothCalDParallelOn_iff _ _ _ _ _ _).2
    ⟨hα.differentiableOn, differentiableOn_univ.2 fun t ↦ (hβ_at t).differentiableAt,
      fun t _ ↦ by simp [derivWithin_univ, ← mul_assoc, mul_inv_cancel₀ (hx' t)],
      fun t _ ↦ by rw [derivWithin_univ, (hβ_at t).deriv]⟩
/-- Along an $M$-periodic polarised curve $x$, the gauged section
$\varphi = \mathcal{G}(x)(\alpha, \beta)^T$ is $M$-periodic iff $\alpha$ is $M$-periodic. -/
theorem periodic_curveGauge_iff_periodic_alpha {M μ : ℝ} {m : ℝ → ℝ} {x α β : ℝ → ℍ[ℝ]}
    (hx_per : Function.Periodic x M) (hx_pol : IsSmoothPolarisedCurveOn univ m x)
    (hpar : IsSmoothCalDParallelOn univ m μ x α β) :
    Function.Periodic (fun t ↦ curveGauge (x t) ![α t, β t]) M ↔ Function.Periodic α M := by
  obtain ⟨-, -, hx'_on⟩ := (isSmoothPolarisedCurveOn_iff _ _ _).1 hx_pol
  refine ⟨fun hφ_per t ↦ ?_, fun hα_per t ↦ ?_⟩
  · have h0 := congrFun (hφ_per t) 0; have h1 := congrFun (hφ_per t) 1
    simp only [curveGauge_apply_zero, curveGauge_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    rw [h1, hx_per t] at h0; exact add_right_cancel h0
  · have hx' (s : ℝ) : deriv x s ≠ 0 := by simpa [derivWithin_univ] using hx'_on s trivial
    have hβ_per : β (t + M) = β t := by
      rw [beta_eq_of_isSmoothCalDParallelOn_univ hpar (hx' (t + M)),
        beta_eq_of_isSmoothCalDParallelOn_univ hpar (hx' t),
        periodic_deriv_of_periodic hx_per t, periodic_deriv_of_periodic hα_per t]
    exact funext <| Fin.forall_fin_two.2 ⟨by simp [hx_per t, hα_per t, hβ_per], by simp [hβ_per]⟩

/-! ### 3. Darboux transforms and resonances of the singly-wrapped circle -/
/-- Singly-wrapped unit circle $x(t) = \mathbf{j} e^{\mathbf{i} t}$ in `jkPlane`. -/
def smoothJkCircle (t : ℝ) : ℍ[ℝ] := quatJ * complexToQuat (Complex.exp (Complex.I * (t : ℂ)))
theorem smoothJkCircle_def (t : ℝ) :
    smoothJkCircle t = quatJ * complexToQuat (Complex.exp (Complex.I * (t : ℂ))) := by rfl
/-- Left-$\mathbf{j}$ Cayley–Dickson form of `smoothJkCircle`. -/
theorem smoothJkCircle_eq_quatOfComplexPair (t : ℝ) :
    smoothJkCircle t = quatOfComplexPair 0 (Complex.exp (Complex.I * (t : ℂ))) := by
  simp [smoothJkCircle_def]
/-- `smoothJkCircle` has derivative $\mathbf{j}(i e^{it})$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_smoothJkCircle (t : ℝ) :
    HasDerivAt smoothJkCircle
      (quatOfComplexPair 0 (Complex.I * Complex.exp (Complex.I * (t : ℂ)))) t :=
  (hasDerivAt_quatOfComplexPair (hasDerivAt_const t (0 : ℂ))
    (hasDerivAt_cexp_const_mul Complex.I t)).congr_of_eventuallyEq
    (Eventually.of_forall smoothJkCircle_eq_quatOfComplexPair)
/-- `smoothJkCircle` has unit Euclidean norm everywhere. -/
@[simp] theorem norm_smoothJkCircle (t : ℝ) : ‖smoothJkCircle t‖ = 1 := by
  rw [smoothJkCircle_def, norm_mul, norm_quatJ, one_mul, norm_complexToQuat, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I t
/-- `smoothJkCircle` lies in `jkPlane` for all $t \in \mathbb{R}$. -/
theorem smoothJkCircle_mem_jkPlane (t : ℝ) : smoothJkCircle t ∈ jkPlane := by
  simp [smoothJkCircle_def]
/-- `smoothJkCircle` is $2\pi$-periodic. -/
theorem periodic_smoothJkCircle : Function.Periodic smoothJkCircle (2 * Real.pi) := fun t ↦ by
  simp only [smoothJkCircle_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [show Complex.I * ((t : ℂ) + 2 * ↑Real.pi) = Complex.I * (t : ℂ) + 2 * ↑Real.pi * Complex.I
    by ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
/-- `smoothJkCircle` with $m \equiv 1$ is a smooth polarised curve on $\mathbb{R}$. -/
theorem isSmoothPolarisedCurveOn_smoothJkCircle :
    IsSmoothPolarisedCurveOn univ (fun _ ↦ 1) smoothJkCircle := by
  refine (isSmoothPolarisedCurveOn_iff _ _ _).2
    ⟨differentiableOn_univ.2 fun t ↦ (hasDerivAt_smoothJkCircle t).differentiableAt,
      fun _ _ ↦ one_ne_zero, fun t _ ↦ ?_⟩
  rw [derivWithin_univ, (hasDerivAt_smoothJkCircle t).deriv]
  intro h0
  have h0' : quatOfComplexPair 0 (Complex.I * Complex.exp (Complex.I * (t : ℂ))) =
      quatOfComplexPair 0 0 := h0.trans (by simp)
  exact mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _) (quatOfComplexPair_inj.1 h0').2

private lemma dualCurveDeriv_smoothJkCircle (t : ℝ) :
    dualCurveDeriv univ (fun _ ↦ 1) smoothJkCircle t =
      quatOfComplexPair 0 (-Complex.I * Complex.exp (Complex.I * (t : ℂ))) := by
  have hd : derivWithin smoothJkCircle univ t =
      quatOfComplexPair 0 (Complex.I * Complex.exp (Complex.I * (t : ℂ))) := by
    rw [derivWithin_univ, (hasDerivAt_smoothJkCircle t).deriv]
  have hnorm : ‖quatOfComplexPair 0 (Complex.I * Complex.exp (Complex.I * (t : ℂ)))‖ = 1 := by
    rw [quatOfComplexPair_zero_left, norm_mul, norm_quatJ, one_mul, norm_complexToQuat, norm_mul,
      Complex.norm_I, one_mul, mul_comm]
    exact Complex.norm_exp_ofReal_mul_I t
  rw [dualCurveDeriv_def, inv_one, one_smul, hd, inv_eq_norm_sq_inv_smul_star, hnorm, one_pow,
    inv_one, one_smul, star_quatOfComplexPair, star_zero, neg_mul]

/-- Fundamental basis mode $\alpha_0^\pm(t) = \exp(\frac{i}{2}(-1 \pm s)t)$ for the circle ODE. -/
def smoothCircleAlpha0 (s : ℂ) (pm : Bool) (t : ℝ) : ℂ :=
  Complex.exp ((Complex.I / 2) * (-1 + if pm then s else -s) * (t : ℂ))
theorem smoothCircleAlpha0_def (s : ℂ) (pm : Bool) (t : ℝ) : smoothCircleAlpha0 s pm t =
    Complex.exp ((Complex.I / 2) * (-1 + if pm then s else -s) * (t : ℂ)) := by rfl
/-- Fundamental basis mode $\alpha_1^\pm(t) = \exp(\frac{i}{2}(1 \pm s)t)$ for the circle ODE. -/
def smoothCircleAlpha1 (s : ℂ) (pm : Bool) (t : ℝ) : ℂ :=
  Complex.exp ((Complex.I / 2) * (1 + if pm then s else -s) * (t : ℂ))
theorem smoothCircleAlpha1_def (s : ℂ) (pm : Bool) (t : ℝ) : smoothCircleAlpha1 s pm t =
    Complex.exp ((Complex.I / 2) * (1 + if pm then s else -s) * (t : ℂ)) := by rfl
private lemma exp_neg_I_mul_smoothCircleAlpha1 (s : ℂ) (pm : Bool) (t : ℝ) :
    Complex.exp (-Complex.I * (t : ℂ)) * smoothCircleAlpha1 s pm t =
      smoothCircleAlpha0 s pm t := by
  rw [smoothCircleAlpha1_def, smoothCircleAlpha0_def, ← Complex.exp_add]; congr 1; ring
private lemma exp_I_mul_smoothCircleAlpha0 (s : ℂ) (pm : Bool) (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) * smoothCircleAlpha0 s pm t =
      smoothCircleAlpha1 s pm t := by
  rw [smoothCircleAlpha0_def, smoothCircleAlpha1_def, ← Complex.exp_add]; congr 1; ring
/-- General closed-form $\alpha = (c_0^- \alpha_0^- + c_0^+ \alpha_0^+) +
\mathbf{j}(c_1^- \alpha_1^- + c_1^+ \alpha_1^+)$ for the circle. -/
def smoothCircleAlpha (s c₀m c₀p c₁m c₁p : ℂ) (t : ℝ) : ℍ[ℝ] :=
  quatOfComplexPair (c₀m * smoothCircleAlpha0 s false t + c₀p * smoothCircleAlpha0 s true t)
    (c₁m * smoothCircleAlpha1 s false t + c₁p * smoothCircleAlpha1 s true t)
theorem smoothCircleAlpha_def (s c₀m c₀p c₁m c₁p : ℂ) (t : ℝ) :
    smoothCircleAlpha s c₀m c₀p c₁m c₁p t =
      quatOfComplexPair (c₀m * smoothCircleAlpha0 s false t + c₀p * smoothCircleAlpha0 s true t)
        (c₁m * smoothCircleAlpha1 s false t + c₁p * smoothCircleAlpha1 s true t) := by rfl
/-- Closed-form $\beta = \beta_0 + \mathbf{j} \beta_1$ paired with `smoothCircleAlpha`. -/
def smoothCircleBeta (s c₀m c₀p c₁m c₁p : ℂ) (t : ℝ) : ℍ[ℝ] :=
  quatOfComplexPair
    (-(2⁻¹ : ℂ) * Complex.exp (-Complex.I * (t : ℂ)) *
      (c₁m * (1 - s) * smoothCircleAlpha1 s false t +
        c₁p * (1 + s) * smoothCircleAlpha1 s true t))
    ((2⁻¹ : ℂ) * Complex.exp (Complex.I * (t : ℂ)) *
      (c₀m * (1 + s) * smoothCircleAlpha0 s false t +
        c₀p * (1 - s) * smoothCircleAlpha0 s true t))
theorem smoothCircleBeta_def (s c₀m c₀p c₁m c₁p : ℂ) (t : ℝ) :
    smoothCircleBeta s c₀m c₀p c₁m c₁p t = quatOfComplexPair
      (-(2⁻¹ : ℂ) * Complex.exp (-Complex.I * (t : ℂ)) *
        (c₁m * (1 - s) * smoothCircleAlpha1 s false t +
          c₁p * (1 + s) * smoothCircleAlpha1 s true t))
      ((2⁻¹ : ℂ) * Complex.exp (Complex.I * (t : ℂ)) *
        (c₀m * (1 + s) * smoothCircleAlpha0 s false t +
          c₀p * (1 - s) * smoothCircleAlpha0 s true t)) := by rfl

private lemma smoothCircleBeta_eq_modes (s c₀m c₀p c₁m c₁p : ℂ) (t : ℝ) :
    smoothCircleBeta s c₀m c₀p c₁m c₁p t = quatOfComplexPair
      (-(2⁻¹ : ℂ) * (c₁m * (1 - s) * smoothCircleAlpha0 s false t +
        c₁p * (1 + s) * smoothCircleAlpha0 s true t))
      ((2⁻¹ : ℂ) * (c₀m * (1 + s) * smoothCircleAlpha1 s false t +
        c₀p * (1 - s) * smoothCircleAlpha1 s true t)) := by
  rw [smoothCircleBeta_def]; congr 1
  · calc -(2⁻¹ : ℂ) * Complex.exp (-Complex.I * ↑t) *
          (c₁m * (1 - s) * smoothCircleAlpha1 s false t +
            c₁p * (1 + s) * smoothCircleAlpha1 s true t)
        = -(2⁻¹ : ℂ) * (c₁m * (1 - s) * (Complex.exp (-Complex.I * ↑t) *
            smoothCircleAlpha1 s false t) + c₁p * (1 + s) *
            (Complex.exp (-Complex.I * ↑t) * smoothCircleAlpha1 s true t)) := by ring
      _ = _ := by rw [exp_neg_I_mul_smoothCircleAlpha1, exp_neg_I_mul_smoothCircleAlpha1]
  · calc (2⁻¹ : ℂ) * Complex.exp (Complex.I * ↑t) *
          (c₀m * (1 + s) * smoothCircleAlpha0 s false t +
            c₀p * (1 - s) * smoothCircleAlpha0 s true t)
        = (2⁻¹ : ℂ) * (c₀m * (1 + s) * (Complex.exp (Complex.I * ↑t) *
            smoothCircleAlpha0 s false t) + c₀p * (1 - s) *
            (Complex.exp (Complex.I * ↑t) * smoothCircleAlpha0 s true t)) := by ring
      _ = _ := by rw [exp_I_mul_smoothCircleAlpha0, exp_I_mul_smoothCircleAlpha0]

/-- Whenever $s^2 = 1 - 4\mu$, `(smoothCircleAlpha, smoothCircleBeta)` is a
$\mathcal{D}_\mu$-parallel pair along `smoothJkCircle` on $\mathbb{R}$. -/
theorem isSmoothCalDParallelOn_smoothCircle {μ : ℝ} {s : ℂ} (hs : s ^ 2 = 1 - 4 * (μ : ℂ))
    (c₀m c₀p c₁m c₁p : ℂ) :
    IsSmoothCalDParallelOn univ (fun _ ↦ 1) μ smoothJkCircle
      (smoothCircleAlpha s c₀m c₀p c₁m c₁p) (smoothCircleBeta s c₀m c₀p c₁m c₁p) := by
  have hd0 (pm : Bool) (t : ℝ) : HasDerivAt (smoothCircleAlpha0 s pm)
      (((Complex.I / 2) * (-1 + if pm then s else -s)) * smoothCircleAlpha0 s pm t) t :=
    hasDerivAt_cexp_const_mul ((Complex.I / 2) * (-1 + if pm then s else -s)) t
  have hd1 (pm : Bool) (t : ℝ) : HasDerivAt (smoothCircleAlpha1 s pm)
      (((Complex.I / 2) * (1 + if pm then s else -s)) * smoothCircleAlpha1 s pm t) t :=
    hasDerivAt_cexp_const_mul ((Complex.I / 2) * (1 + if pm then s else -s)) t
  have hα_at (t : ℝ) : HasDerivAt (smoothCircleAlpha s c₀m c₀p c₁m c₁p)
      (quatOfComplexPair
        (c₀m * ((Complex.I / 2) * (-1 + -s) * smoothCircleAlpha0 s false t) +
          c₀p * ((Complex.I / 2) * (-1 + s) * smoothCircleAlpha0 s true t))
        (c₁m * ((Complex.I / 2) * (1 + -s) * smoothCircleAlpha1 s false t) +
          c₁p * ((Complex.I / 2) * (1 + s) * smoothCircleAlpha1 s true t))) t :=
    (hasDerivAt_quatOfComplexPair (((hd0 false t).const_mul c₀m).add ((hd0 true t).const_mul c₀p))
      (((hd1 false t).const_mul c₁m).add ((hd1 true t).const_mul c₁p))).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ smoothCircleAlpha_def s c₀m c₀p c₁m c₁p u)
  have hβ_at (t : ℝ) : HasDerivAt (smoothCircleBeta s c₀m c₀p c₁m c₁p)
      (quatOfComplexPair (-(2⁻¹ : ℂ) * (c₁m * (1 - s) *
          ((Complex.I / 2) * (-1 + -s) * smoothCircleAlpha0 s false t) +
          c₁p * (1 + s) * ((Complex.I / 2) * (-1 + s) * smoothCircleAlpha0 s true t)))
        ((2⁻¹ : ℂ) * (c₀m * (1 + s) *
          ((Complex.I / 2) * (1 + -s) * smoothCircleAlpha1 s false t) +
          c₀p * (1 - s) * ((Complex.I / 2) * (1 + s) * smoothCircleAlpha1 s true t)))) t :=
    (hasDerivAt_quatOfComplexPair ((((hd0 false t).const_mul (c₁m * (1 - s))).add
        ((hd0 true t).const_mul (c₁p * (1 + s)))).const_mul (-(2⁻¹ : ℂ)))
      ((((hd1 false t).const_mul (c₀m * (1 + s))).add
        ((hd1 true t).const_mul (c₀p * (1 - s)))).const_mul (2⁻¹ : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ smoothCircleBeta_eq_modes s c₀m c₀p c₁m c₁p u)
  have hμ_eq : 1 - s ^ 2 = 4 * (μ : ℂ) := by linear_combination -hs
  have hstar_exp (t : ℝ) :
      star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-Complex.I * (t : ℂ)) := by
    change starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ))) = _
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hprod (t : ℝ) : Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) =
      1 := by rw [← Complex.exp_add]; simp
  refine (isSmoothCalDParallelOn_iff _ _ _ _ _ _).2
    ⟨differentiableOn_univ.2 fun t ↦ (hα_at t).differentiableAt,
      differentiableOn_univ.2 fun t ↦ (hβ_at t).differentiableAt, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [derivWithin_univ, derivWithin_univ, (hα_at t).deriv, (hasDerivAt_smoothJkCircle t).deriv,
      smoothCircleBeta_eq_modes, quatOfComplexPair_mul, quatOfComplexPair_neg,
      quatOfComplexPair_inj]
    have hst : star (Complex.I * Complex.exp (Complex.I * (t : ℂ))) =
        -Complex.I * Complex.exp (-Complex.I * (t : ℂ)) := by
      rw [star_mul, hstar_exp t, Complex.star_def, Complex.conj_I]; ring
    rw [hst]; simp only [zero_mul, sub_eq_add_neg, zero_add, star_zero, add_zero]
    refine ⟨?_, ?_⟩
    · rw [← exp_I_mul_smoothCircleAlpha0 s false t, ← exp_I_mul_smoothCircleAlpha0 s true t]
      linear_combination ((2⁻¹ : ℂ) * Complex.I) * (c₀m * (1 + s) * smoothCircleAlpha0 s false t +
        c₀p * (1 - s) * smoothCircleAlpha0 s true t) * hprod t
    · rw [← exp_neg_I_mul_smoothCircleAlpha1 s false t,
        ← exp_neg_I_mul_smoothCircleAlpha1 s true t]
      linear_combination -((2⁻¹ : ℂ) * Complex.I) *
        (c₁m * (1 - s) * smoothCircleAlpha1 s false t +
          c₁p * (1 + s) * smoothCircleAlpha1 s true t) * hprod t
  · rw [derivWithin_univ, (hβ_at t).deriv, dualCurveDeriv_smoothJkCircle, smoothCircleAlpha_def,
      quatOfComplexPair_mul, smul_quatOfComplexPair, quatOfComplexPair_neg, quatOfComplexPair_inj]
    have hst : star (-Complex.I * Complex.exp (Complex.I * (t : ℂ))) =
        Complex.I * Complex.exp (-Complex.I * (t : ℂ)) := by
      rw [star_mul, star_neg, hstar_exp t, Complex.star_def, Complex.conj_I]; ring
    rw [hst]; simp only [zero_mul, zero_sub, star_zero, add_zero, Complex.real_smul]
    refine ⟨?_, ?_⟩
    · rw [← exp_I_mul_smoothCircleAlpha0 s false t, ← exp_I_mul_smoothCircleAlpha0 s true t]
      linear_combination (Complex.I / 4) *
        (c₁m * smoothCircleAlpha0 s false t + c₁p * smoothCircleAlpha0 s true t) * hμ_eq -
        (μ : ℂ) * Complex.I *
          (c₁m * smoothCircleAlpha0 s false t + c₁p * smoothCircleAlpha0 s true t) * hprod t
    · rw [← exp_neg_I_mul_smoothCircleAlpha1 s false t,
        ← exp_neg_I_mul_smoothCircleAlpha1 s true t]
      linear_combination (Complex.I / 4) *
        (c₀m * smoothCircleAlpha1 s false t + c₀p * smoothCircleAlpha1 s true t) * hμ_eq -
        (μ : ℂ) * Complex.I *
          (c₀m * smoothCircleAlpha1 s false t + c₀p * smoothCircleAlpha1 s true t) * hprod t

private lemma smoothCircle_quotient_zero_comp {s : ℝ} (c₀m c₀p c₁m c₁p : ℂ) :
    let α0 := smoothCircleAlpha (s : ℂ) c₀m c₀p c₁m c₁p 0
    let β0 := smoothCircleBeta (s : ℂ) c₀m c₀p c₁m c₁p 0
    α0 * β0⁻¹ = (‖β0‖ ^ 2)⁻¹ • quatOfComplexPair
      ((s : ℂ) * (c₀m * star c₁m - c₀p * star c₁p))
      ((c₁m + c₁p) * star (-(2⁻¹ : ℂ) * (c₁m * (1 - (s : ℂ)) + c₁p * (1 + (s : ℂ)))) -
        star (c₀m + c₀p) * ((2⁻¹ : ℂ) * (c₀m * (1 + (s : ℂ)) + c₀p * (1 - (s : ℂ))))) := by
  dsimp only
  have ha0 (pm : Bool) : smoothCircleAlpha0 (s : ℂ) pm 0 = 1 := by simp [smoothCircleAlpha0_def]
  have ha1 (pm : Bool) : smoothCircleAlpha1 (s : ℂ) pm 0 = 1 := by simp [smoothCircleAlpha1_def]
  simp only [smoothCircleAlpha_def, smoothCircleBeta_eq_modes, ha0, ha1, mul_one]
  rw [quatOfComplexPair_mul_inv]; congr 2
  simp only [map_mul, map_add, map_sub, map_neg, map_inv₀, map_ofNat, map_one, Complex.star_def,
    Complex.conj_ofReal]; ring

private lemma smoothCircle_conn_setup {μ : ℝ} (hμ : μ < 1 / 4) (c₀m c₀p c₁m c₁p : ℂ)
    (hβ : ∀ t : ℝ, smoothCircleBeta (Real.sqrt (1 - 4 * μ) : ℂ) c₀m c₀p c₁m c₁p t ≠ 0) :
    let s : ℝ := Real.sqrt (1 - 4 * μ)
    let α := smoothCircleAlpha (s : ℂ) c₀m c₀p c₁m c₁p
    let β := smoothCircleBeta (s : ℂ) c₀m c₀p c₁m c₁p
    0 < s ∧ IsSmoothConnParallelOn univ (fun _ ↦ 1) μ smoothJkCircle
        (fun t ↦ curveGauge (smoothJkCircle t) ![α t, β t]) ∧
      ∀ t ∈ (univ : Set ℝ), curveGauge (smoothJkCircle t) ![α t, β t] =
        affineLift (smoothJkCircle t + α t * (β t)⁻¹) <• β t := by
  intro s α β
  have hs_sq : (s : ℂ) ^ 2 = 1 - 4 * (μ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ 1 - 4 * μ)
  exact ⟨Real.sqrt_pos.2 (by linarith),
    (isSmoothCalDParallelOn_iff_isSmoothConnParallelOn uniqueDiffOn_univ (fun _ ↦ 1) μ
      ((isSmoothPolarisedCurveOn_iff _ _ _).1 isSmoothPolarisedCurveOn_smoothJkCircle).1).1
      (isSmoothCalDParallelOn_smoothCircle hs_sq c₀m c₀p c₁m c₁p),
    fun t _ ↦ curveGauge_pair_of_ne_zero (smoothJkCircle t) (α t) (hβ t)⟩

/-- For $\mu < \frac{1}{4}$ and $s = \sqrt{1 - 4\mu} > 0$, the Darboux transform
$\hat{x} = x + \alpha \beta^{-1}$ of `smoothJkCircle` lies in $\mathrm{Im}\,\mathbb{H}$ on all of
$\mathbb{R}$ iff $\mathrm{Re}(c_0^- \overline{c_1^-} - c_0^+ \overline{c_1^+}) = 0$. -/
theorem smoothCircleDarboux_mem_pureQuat_iff {μ : ℝ} (hμ : μ < 1 / 4) (c₀m c₀p c₁m c₁p : ℂ)
    (hβ : ∀ t : ℝ, smoothCircleBeta (Real.sqrt (1 - 4 * μ) : ℂ) c₀m c₀p c₁m c₁p t ≠ 0) :
    let s : ℝ := Real.sqrt (1 - 4 * μ)
    let α := smoothCircleAlpha (s : ℂ) c₀m c₀p c₁m c₁p
    let β := smoothCircleBeta (s : ℂ) c₀m c₀p c₁m c₁p
    (∀ t : ℝ, smoothJkCircle t + α t * (β t)⁻¹ ∈ pureQuat) ↔
      (c₀m * star c₁m - c₀p * star c₁p).re = 0 := by
  intro s α β
  obtain ⟨hs_pos, hconn, hlift⟩ := smoothCircle_conn_setup hμ c₀m c₀p c₁m c₁p hβ
  have h3 := smooth_darboux_mem_conformalThreeSphere_iff convex_univ uniqueDiffOn_univ
    univ_nonempty isConformalThreeSphere_stdThreeSphere isSmoothPolarisedCurveOn_smoothJkCircle
    (fun t _ ↦ (affineChartPt_mem_stdThreeSphere_iff _).2
      (jkPlane_le_pureQuat (smoothJkCircle_mem_jkPlane t)))
    hconn (fun t _ ↦ hβ t) hlift
  have h0_iff : affineChartPt (smoothJkCircle 0 + α 0 * (β 0)⁻¹) ∈ stdThreeSphere ↔
      (c₀m * star c₁m - c₀p * star c₁p).re = 0 := by
    rw [affineChartPt_mem_stdThreeSphere_iff,
      Submodule.add_mem_iff_right _ (jkPlane_le_pureQuat (smoothJkCircle_mem_jkPlane 0)),
      mem_pureQuat_iff, smoothCircle_quotient_zero_comp c₀m c₀p c₁m c₁p]
    simp only [smul_quatOfComplexPair, re_quatOfComplexPair, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hN : (‖β 0‖ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hβ 0)))
    rw [← mul_assoc, mul_eq_zero, or_iff_right (mul_ne_zero hN hs_pos.ne')]
  exact ⟨fun hall ↦ h0_iff.1 ((affineChartPt_mem_stdThreeSphere_iff _).2 (hall 0)),
    fun hre t ↦ (affineChartPt_mem_stdThreeSphere_iff _).1
      (h3.2 ⟨0, trivial, h0_iff.2 hre⟩ t trivial)⟩

/-- For $\mu < \frac{1}{4}$ and $s = \sqrt{1 - 4\mu} > 0$, the Darboux transform
$\hat{x} = x + \alpha \beta^{-1}$ of `smoothJkCircle` lies in `jkPlane` on all of $\mathbb{R}$ iff
$c_0^- \overline{c_1^-} - c_0^+ \overline{c_1^+} = 0$. -/
theorem smoothCircleDarboux_mem_jkPlane_iff {μ : ℝ} (hμ : μ < 1 / 4) (c₀m c₀p c₁m c₁p : ℂ)
    (hβ : ∀ t : ℝ, smoothCircleBeta (Real.sqrt (1 - 4 * μ) : ℂ) c₀m c₀p c₁m c₁p t ≠ 0) :
    let s : ℝ := Real.sqrt (1 - 4 * μ)
    let α := smoothCircleAlpha (s : ℂ) c₀m c₀p c₁m c₁p
    let β := smoothCircleBeta (s : ℂ) c₀m c₀p c₁m c₁p
    (∀ t : ℝ, smoothJkCircle t + α t * (β t)⁻¹ ∈ jkPlane) ↔
      c₀m * star c₁m - c₀p * star c₁p = 0 := by
  intro s α β
  obtain ⟨hs_pos, hconn, hlift⟩ := smoothCircle_conn_setup hμ c₀m c₀p c₁m c₁p hβ
  have h2 := smooth_darboux_mem_conformalTwoSphere_iff convex_univ uniqueDiffOn_univ univ_nonempty
    isConformalTwoSphere_stdTwoSphere isSmoothPolarisedCurveOn_smoothJkCircle
    (fun t _ ↦ (affineChartPt_mem_stdTwoSphere_iff _).2 (smoothJkCircle_mem_jkPlane t))
    hconn (fun t _ ↦ hβ t) hlift
  have h0_iff : affineChartPt (smoothJkCircle 0 + α 0 * (β 0)⁻¹) ∈ stdTwoSphere ↔
      c₀m * star c₁m - c₀p * star c₁p = 0 := by
    rw [affineChartPt_mem_stdTwoSphere_iff,
      Submodule.add_mem_iff_right _ (smoothJkCircle_mem_jkPlane 0), mem_jkPlane_iff,
      smoothCircle_quotient_zero_comp c₀m c₀p c₁m c₁p]
    simp only [smul_quatOfComplexPair, re_quatOfComplexPair, imI_quatOfComplexPair]
    have hN : ((‖β 0‖ ^ 2)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hβ 0)))
    have hsc : (((‖β 0‖ ^ 2)⁻¹ : ℝ) : ℂ) * (s : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hN) (Complex.ofReal_ne_zero.2 hs_pos.ne')
    rw [Complex.real_smul, ← mul_assoc]
    refine ⟨fun ⟨hr, hi⟩ ↦ (mul_eq_zero.1
      (Complex.ext (by simpa using hr) (by simpa using hi))).resolve_left hsc,
      fun h ↦ by rw [h, mul_zero]; exact ⟨Complex.zero_re, Complex.zero_im⟩⟩
  exact ⟨fun hall ↦ h0_iff.1 ((affineChartPt_mem_stdTwoSphere_iff _).2 (hall 0)),
    fun h0 t ↦ (affineChartPt_mem_stdTwoSphere_iff _).1
      (h2.2 ⟨0, trivial, h0_iff.2 h0⟩ t trivial)⟩

/-- Explicit closed-form formula for the planar Darboux transform ($c_0^- = c_0^+ = 0$) of
`smoothJkCircle`. -/
theorem smoothCircleDarboux_planar_eq (s c₁m c₁p : ℂ) (t : ℝ)
    (hden : c₁p * (1 + s) * Complex.exp (Complex.I * s * (t : ℂ)) + c₁m * (1 - s) ≠ 0) :
    smoothJkCircle t + smoothCircleAlpha s 0 0 c₁m c₁p t *
        (smoothCircleBeta s 0 0 c₁m c₁p t)⁻¹ =
      quatJ * complexToQuat
        (-Complex.exp (Complex.I * (t : ℂ)) *
          (c₁p * (1 - s) * Complex.exp (Complex.I * s * (t : ℂ)) + c₁m * (1 + s)) /
          (c₁p * (1 + s) * Complex.exp (Complex.I * s * (t : ℂ)) + c₁m * (1 - s))) := by
  have hmode_rel : smoothCircleAlpha1 s true t =
      smoothCircleAlpha1 s false t * Complex.exp (Complex.I * s * (t : ℂ)) := by
    rw [smoothCircleAlpha1_def, smoothCircleAlpha1_def, ← Complex.exp_add]
    simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; ring
  have hm_ne : smoothCircleAlpha1 s false t ≠ 0 := Complex.exp_ne_zero _
  have hexp_inv : (Complex.exp (-Complex.I * (t : ℂ)))⁻¹ = Complex.exp (Complex.I * (t : ℂ)) := by
    rw [← Complex.exp_neg, neg_mul, neg_neg]
  rw [smoothJkCircle_def, smoothCircleAlpha_def, smoothCircleBeta_def]
  simp only [zero_mul, mul_zero, add_zero, quatOfComplexPair_zero_left,
    quatOfComplexPair_zero_right]
  rw [← complexToQuat_inv, mul_assoc quatJ, ← map_mul, ← mul_add, ← map_add]
  congr 2; rw [hmode_rel]
  set E : ℂ := Complex.exp (Complex.I * s * (t : ℂ))
  set D : ℂ := c₁p * (1 + s) * E + c₁m * (1 - s)
  have hβ0_eq : -(2⁻¹ : ℂ) * Complex.exp (-Complex.I * ↑t) *
      (c₁m * (1 - s) * smoothCircleAlpha1 s false t +
        c₁p * (1 + s) * (smoothCircleAlpha1 s false t * E)) =
      -(2⁻¹ : ℂ) * Complex.exp (-Complex.I * ↑t) * smoothCircleAlpha1 s false t * D := by
    dsimp only [D]; ring
  rw [hβ0_eq, ← div_eq_mul_inv, div_mul_eq_div_div]
  refine mul_right_cancel₀ hden ?_
  rw [add_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden, div_eq_mul_inv, mul_inv, mul_inv,
    hexp_inv]
  dsimp only [D]; field_simp [hm_ne]; ring

/-- Complex monodromy multiplier $h^\pm(s) = -\exp(\pm i \pi s)$ of the circle basis modes over
period $2\pi$. -/
def smoothCircleMultiplier (s : ℂ) (pm : Bool) : ℂ :=
  -Complex.exp ((if pm then s else -s) * (Real.pi : ℂ) * Complex.I)
theorem smoothCircleMultiplier_def (s : ℂ) (pm : Bool) :
    smoothCircleMultiplier s pm =
      -Complex.exp ((if pm then s else -s) * (Real.pi : ℂ) * Complex.I) := by rfl
/-- Monodromy $\alpha_0^\pm(t + 2\pi) = \alpha_0^\pm(t)\,h^\pm(s)$. -/
theorem smoothCircleAlpha0_add_two_pi (s : ℂ) (pm : Bool) (t : ℝ) :
    smoothCircleAlpha0 s pm (t + 2 * Real.pi) =
      smoothCircleAlpha0 s pm t * smoothCircleMultiplier s pm := by
  have hexp_neg_pi : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [smoothCircleAlpha0_def, smoothCircleAlpha0_def, smoothCircleMultiplier_def,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    show (Complex.I / 2) * (-1 + if pm then s else -s) * ((t : ℂ) + 2 * ↑Real.pi) =
      (Complex.I / 2) * (-1 + if pm then s else -s) * (t : ℂ) +
        (-(Real.pi : ℂ) * Complex.I + (if pm then s else -s) * (Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_add, Complex.exp_add, hexp_neg_pi]; ring
/-- Monodromy $\alpha_1^\pm(t + 2\pi) = \alpha_1^\pm(t)\,h^\pm(s)$. -/
theorem smoothCircleAlpha1_add_two_pi (s : ℂ) (pm : Bool) (t : ℝ) :
    smoothCircleAlpha1 s pm (t + 2 * Real.pi) =
      smoothCircleAlpha1 s pm t * smoothCircleMultiplier s pm := by
  rw [smoothCircleAlpha1_def, smoothCircleAlpha1_def, smoothCircleMultiplier_def,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    show (Complex.I / 2) * (1 + if pm then s else -s) * ((t : ℂ) + 2 * ↑Real.pi) =
      (Complex.I / 2) * (1 + if pm then s else -s) * (t : ℂ) +
        ((Real.pi : ℂ) * Complex.I + (if pm then s else -s) * (Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]; ring
/-- Resonance criterion: $h^+(s) = h^-(s)$ iff $s \in \mathbb{Z}$. -/
theorem smoothCircleMultiplier_eq_iff (s : ℂ) :
    smoothCircleMultiplier s true = smoothCircleMultiplier s false ↔ ∃ k : ℤ, s = k := by
  simp only [smoothCircleMultiplier_def, Bool.false_eq_true, ↓reduceIte, neg_inj,
    Complex.exp_eq_exp_iff_exists_int]
  have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, mul_right_cancel₀ hpi ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; ring⟩⟩
  linear_combination hk
/-- Resonance spectrum for $\mu \in \mathbb{R}$: when $s^2 = 1 - 4\mu$, the multipliers $h^+(s)$
and $h^-(s)$ coincide iff $s = k$ and $\mu = \frac{1 - k^2}{4}$ for some $k \in \mathbb{Z}$. -/
theorem smoothCircle_resonance_iff {μ : ℝ} {s : ℂ} (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) :
    smoothCircleMultiplier s true = smoothCircleMultiplier s false ↔
      ∃ k : ℤ, s = k ∧ μ = (1 - (k : ℝ) ^ 2) / 4 := by
  rw [smoothCircleMultiplier_eq_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk, ?_⟩, fun ⟨k, hk, _⟩ ↦ ⟨k, hk⟩⟩
  have hreal : ((k : ℝ) ^ 2 : ℝ) = 1 - 4 * μ := by
    exact_mod_cast (hk ▸ hs : ((k : ℂ) ^ 2 : ℂ) = 1 - 4 * (μ : ℂ))
  linarith

/-- At every integer resonance $s = k \in \mathbb{Z}$ ($\mu = \frac{1 - k^2}{4}$), the gauged
section has real multiplier $-(-1)^k \in \{\pm 1\}$ and every nonzero choice of integration
constants $(c_0^-, c_0^+, c_1^-, c_1^+) \in \mathbb{C}^4$ gives a $2\pi$-periodic curve in
$\mathbb{HP}^1$. -/
theorem periodic_proj_smoothCircleDarboux_of_resonant (k : ℤ) (c₀m c₀p c₁m c₁p : ℂ)
    (hφ : ∀ t : ℝ, curveGauge (smoothJkCircle t)
      ![smoothCircleAlpha (k : ℂ) c₀m c₀p c₁m c₁p t,
        smoothCircleBeta (k : ℂ) c₀m c₀p c₁m c₁p t] ≠ 0) :
    IsMultiplierSection (2 * Real.pi) (fun t ↦ curveGauge (smoothJkCircle t)
        ![smoothCircleAlpha (k : ℂ) c₀m c₀p c₁m c₁p t,
          smoothCircleBeta (k : ℂ) c₀m c₀p c₁m c₁p t]) (-((-1 : ℍ[ℝ]) ^ k)) ∧
      Function.Periodic (fun t ↦ Projectivization.mk ℍ[ℝ]ᵐᵒᵖ _ (hφ t)) (2 * Real.pi) := by
  set r : ℝ := -((-1 : ℝ) ^ k)
  have hr_ne : r ≠ 0 := neg_ne_zero.2 (zpow_ne_zero k (by norm_num))
  have hmult_c (pm : Bool) : smoothCircleMultiplier (k : ℂ) pm = (r : ℂ) := by
    rw [smoothCircleMultiplier_def]; cases pm <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [show -(k : ℂ) * (Real.pi : ℂ) * Complex.I = (k : ℂ) * (-(Real.pi : ℂ) * Complex.I)
        by ring, Complex.exp_int_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg,
        inv_one]; push_cast [r]; rfl
    · rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]; push_cast [r]; rfl
  have hα_m (t : ℝ) : smoothCircleAlpha (k : ℂ) c₀m c₀p c₁m c₁p (t + 2 * Real.pi) =
      r • smoothCircleAlpha (k : ℂ) c₀m c₀p c₁m c₁p t := by
    simp only [smoothCircleAlpha_def, smoothCircleAlpha0_add_two_pi,
      smoothCircleAlpha1_add_two_pi, hmult_c, smul_quatOfComplexPair, Complex.real_smul]
    congr 1 <;> ring
  have hβ_m (t : ℝ) : smoothCircleBeta (k : ℂ) c₀m c₀p c₁m c₁p (t + 2 * Real.pi) =
      r • smoothCircleBeta (k : ℂ) c₀m c₀p c₁m c₁p t := by
    simp only [smoothCircleBeta_eq_modes, smoothCircleAlpha0_add_two_pi,
      smoothCircleAlpha1_add_two_pi, hmult_c, smul_quatOfComplexPair, Complex.real_smul]
    congr 1 <;> ring
  have hr_quat : (-((-1 : ℍ[ℝ]) ^ k)) = (r : ℍ[ℝ]) := by
    dsimp only [r]; rw [Quaternion.coe_neg, Quaternion.coe_zpow, Quaternion.coe_neg,
      Quaternion.coe_one]
  have hsec : IsMultiplierSection (2 * Real.pi) (fun t ↦ curveGauge (smoothJkCircle t)
      ![smoothCircleAlpha (k : ℂ) c₀m c₀p c₁m c₁p t,
        smoothCircleBeta (k : ℂ) c₀m c₀p c₁m c₁p t]) (-((-1 : ℍ[ℝ]) ^ k)) := by
    refine ⟨hr_quat ▸ fun h0 ↦ hr_ne (Quaternion.coe_inj.1 (h0.trans Quaternion.coe_zero.symm)),
      fun t ↦ ?_⟩
    dsimp only; rw [hr_quat, periodic_smoothJkCircle t, hα_m t, hβ_m t]
    exact funext <| Fin.forall_fin_two.2
      ⟨by simp [Quaternion.mul_coe_eq_smul, Algebra.mul_smul_comm, smul_add],
       by simp [Quaternion.mul_coe_eq_smul]⟩
  refine ⟨hsec, fun t ↦ ?_⟩
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨Units.mk0 (op (-((-1 : ℍ[ℝ]) ^ k))) (fun h0 ↦ hsec.1 (MulOpposite.op_injective h0)),
    (hsec.2 t).symm⟩
/-- At every integer resonance $s = k \in \mathbb{Z}$ ($\mu = \frac{1 - k^2}{4}$), any choice of
integration constants with nowhere-vanishing $\beta(t)$ produces a $2\pi$-periodic affine Darboux
transform $\hat{x}(t) = x(t) + \alpha(t)\beta(t)^{-1}$. -/
theorem periodic_smoothCircleDarboux_of_resonant (k : ℤ) (c₀m c₀p c₁m c₁p : ℂ)
    (hβ : ∀ t : ℝ, smoothCircleBeta (k : ℂ) c₀m c₀p c₁m c₁p t ≠ 0) :
    IsMultiplierSection (2 * Real.pi) (fun t ↦ curveGauge (smoothJkCircle t)
        ![smoothCircleAlpha (k : ℂ) c₀m c₀p c₁m c₁p t,
          smoothCircleBeta (k : ℂ) c₀m c₀p c₁m c₁p t]) (-((-1 : ℍ[ℝ]) ^ k)) ∧
      Function.Periodic (fun t ↦ smoothJkCircle t + smoothCircleAlpha (k : ℂ) c₀m c₀p c₁m c₁p t *
        (smoothCircleBeta (k : ℂ) c₀m c₀p c₁m c₁p t)⁻¹) (2 * Real.pi) := by
  have hφ : ∀ t : ℝ, curveGauge (smoothJkCircle t)
      ![smoothCircleAlpha (k : ℂ) c₀m c₀p c₁m c₁p t,
        smoothCircleBeta (k : ℂ) c₀m c₀p c₁m c₁p t] ≠ 0 := by
    intro t h0
    have h1 := congrFun h0 1
    simp only [curveGauge_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    exact hβ t h1
  obtain ⟨hsec, hproj⟩ := periodic_proj_smoothCircleDarboux_of_resonant k c₀m c₀p c₁m c₁p hφ
  refine ⟨hsec, fun t ↦ ?_⟩
  have hchart (s : ℝ) : Projectivization.mk ℍ[ℝ]ᵐᵒᵖ _ (hφ s) =
      affineChartPt (smoothJkCircle s + smoothCircleAlpha (k : ℂ) c₀m c₀p c₁m c₁p s *
        (smoothCircleBeta (k : ℂ) c₀m c₀p c₁m c₁p s)⁻¹) := by
    rw [affineChartPt_def, Projectivization.mk_eq_mk_iff']
    exact ⟨Units.mk0 (op (smoothCircleBeta (k : ℂ) c₀m c₀p c₁m c₁p s))
        (fun h0 ↦ hβ s (MulOpposite.op_injective h0)),
      (curveGauge_pair_of_ne_zero _ _ (hβ s)).symm⟩
  exact affineChartPt_injective ((hchart (t + 2 * Real.pi)).symm.trans
    ((hproj t).trans (hchart t)))
/-- Closed-form resonant planar Darboux transform for $k \in \mathbb{Z}$. -/
def smoothCirclePlanarResonant (k : ℤ) (c₁m c₁p : ℂ) (t : ℝ) : ℍ[ℝ] := quatJ * complexToQuat
  (-Complex.exp (Complex.I * (t : ℂ)) *
    (c₁p * (1 - (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) + c₁m * (1 + (k : ℂ))) /
    (c₁p * (1 + (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) + c₁m * (1 - (k : ℂ))))
theorem smoothCirclePlanarResonant_def (k : ℤ) (c₁m c₁p : ℂ) (t : ℝ) :
    smoothCirclePlanarResonant k c₁m c₁p t = quatJ * complexToQuat
      (-Complex.exp (Complex.I * (t : ℂ)) *
        (c₁p * (1 - (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) +
          c₁m * (1 + (k : ℂ))) /
        (c₁p * (1 + (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) +
          c₁m * (1 - (k : ℂ)))) := by rfl
/-- On the denominator non-vanishing locus, `smoothCirclePlanarResonant` agrees with the
Darboux formula $x(t) + \alpha(t)\beta(t)^{-1}$ at $s = k, c_0^\pm = 0$. -/
theorem smoothCirclePlanarResonant_eq_darboux (k : ℤ) (c₁m c₁p : ℂ) (t : ℝ)
    (hden : c₁p * (1 + (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) +
      c₁m * (1 - (k : ℂ)) ≠ 0) :
    smoothCirclePlanarResonant k c₁m c₁p t =
      smoothJkCircle t + smoothCircleAlpha (k : ℂ) 0 0 c₁m c₁p t *
        (smoothCircleBeta (k : ℂ) 0 0 c₁m c₁p t)⁻¹ :=
  (smoothCircleDarboux_planar_eq (k : ℂ) c₁m c₁p t hden).symm
/-- Wherever its denominator is nowhere zero, `smoothCirclePlanarResonant` lies in `jkPlane`,
equals $x(t) + \alpha(t)\beta(t)^{-1}$, and is $2\pi$-periodic. -/
theorem periodic_smoothCirclePlanarResonant (k : ℤ) (c₁m c₁p : ℂ)
    (hden : ∀ t : ℝ, c₁p * (1 + (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) +
      c₁m * (1 - (k : ℂ)) ≠ 0) :
    (∀ t : ℝ, smoothCirclePlanarResonant k c₁m c₁p t ∈ jkPlane) ∧
      (∀ t : ℝ, smoothCirclePlanarResonant k c₁m c₁p t =
        smoothJkCircle t + smoothCircleAlpha (k : ℂ) 0 0 c₁m c₁p t *
          (smoothCircleBeta (k : ℂ) 0 0 c₁m c₁p t)⁻¹) ∧
      Function.Periodic (smoothCirclePlanarResonant k c₁m c₁p) (2 * Real.pi) := by
  refine ⟨fun t ↦ by rw [smoothCirclePlanarResonant_def]; exact (by simp : ∀ z, quatJ *
    complexToQuat z ∈ jkPlane) _,
    fun t ↦ smoothCirclePlanarResonant_eq_darboux k c₁m c₁p t (hden t), fun t ↦ ?_⟩
  have hexp1 : Complex.exp (Complex.I * ↑(t + 2 * Real.pi)) = Complex.exp (Complex.I * ↑t) := by
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show Complex.I * ((t : ℂ) + 2 * ↑Real.pi) =
        Complex.I * ↑t + 2 * ↑Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hexpk : Complex.exp (Complex.I * (k : ℂ) * ↑(t + 2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * ↑t) := by
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show Complex.I * (k : ℂ) * ((t : ℂ) + 2 * ↑Real.pi) =
        Complex.I * (k : ℂ) * ↑t + (k : ℂ) * (2 * ↑Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  simp only [smoothCirclePlanarResonant_def, hexp1, hexpk]
/-- Regular planar resonant witness (`\label{fig:DTsmooth}`, right: $k = 3, c_1^- = -4,
c_1^+ = 1$): the denominator and $\beta(t)$ are globally nonzero, `smoothCirclePlanarResonant`
agrees with $x(t) + \alpha(t)\beta(t)^{-1}$ everywhere on $\mathbb{R}$, and is $2\pi$-periodic. -/
theorem exists_smoothCirclePlanarResonant_regular :
    (∀ t : ℝ, (1 : ℂ) * (1 + (3 : ℂ)) * Complex.exp (Complex.I * (3 : ℂ) * (t : ℂ)) +
      (-4 : ℂ) * (1 - (3 : ℂ)) ≠ 0) ∧
    (∀ t : ℝ, smoothCircleBeta (3 : ℂ) 0 0 (-4) 1 t ≠ 0) ∧
    (∀ t : ℝ, smoothCirclePlanarResonant 3 (-4) 1 t =
      smoothJkCircle t + smoothCircleAlpha (3 : ℂ) 0 0 (-4) 1 t *
        (smoothCircleBeta (3 : ℂ) 0 0 (-4) 1 t)⁻¹) ∧
    Function.Periodic (smoothCirclePlanarResonant 3 (-4) 1) (2 * Real.pi) := by
  have hden (t : ℝ) : (1 : ℂ) * (1 + (3 : ℂ)) * Complex.exp (Complex.I * (3 : ℂ) * (t : ℂ)) +
      (-4 : ℂ) * (1 - (3 : ℂ)) ≠ 0 := by
    intro h0
    have heq : (4 : ℂ) * Complex.exp (((3 * t : ℝ) : ℂ) * Complex.I) = -8 := by
      have h' : (4 : ℂ) * Complex.exp (Complex.I * (3 : ℂ) * (t : ℂ)) + 8 = 0 := by
        linear_combination h0
      have harg : Complex.I * (3 : ℂ) * (t : ℂ) = ((3 * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [← harg]; exact eq_neg_of_add_eq_zero_left h'
    have hnorm := congrArg norm heq
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg,
      Complex.norm_ofNat] at hnorm
    norm_num at hnorm
  have hβ (t : ℝ) : smoothCircleBeta (3 : ℂ) 0 0 (-4) 1 t ≠ 0 := by
    rw [smoothCircleBeta_def]
    simp only [zero_mul, mul_zero, add_zero, quatOfComplexPair_zero_right]
    intro h0
    have hz : -(2⁻¹ : ℂ) * Complex.exp (-Complex.I * (t : ℂ)) *
        ((-4 : ℂ) * (1 - (3 : ℂ)) * smoothCircleAlpha1 3 false t +
          (1 : ℂ) * (1 + (3 : ℂ)) * smoothCircleAlpha1 3 true t) = 0 :=
      complexToQuat_injective (h0.trans (map_zero complexToQuat).symm)
    have hmode : smoothCircleAlpha1 3 true t =
        smoothCircleAlpha1 3 false t * Complex.exp (Complex.I * (3 : ℂ) * (t : ℂ)) := by
      rw [smoothCircleAlpha1_def, smoothCircleAlpha1_def, ← Complex.exp_add]
      simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; ring
    have hfac : (-4 : ℂ) * (1 - (3 : ℂ)) * smoothCircleAlpha1 3 false t +
        (1 : ℂ) * (1 + (3 : ℂ)) * smoothCircleAlpha1 3 true t =
        smoothCircleAlpha1 3 false t *
          ((1 : ℂ) * (1 + (3 : ℂ)) * Complex.exp (Complex.I * (3 : ℂ) * (t : ℂ)) +
            (-4 : ℂ) * (1 - (3 : ℂ))) := by
      rw [hmode]; ring
    rw [hfac] at hz
    rcases mul_eq_zero.1 hz with hpre | hrest
    · rcases mul_eq_zero.1 hpre with h2 | hexp
      · norm_num at h2
      · exact Complex.exp_ne_zero _ hexp
    · rcases mul_eq_zero.1 hrest with ha | hd
      · exact Complex.exp_ne_zero _ ha
      · exact hden t hd
  exact ⟨hden, hβ, fun t ↦ smoothCirclePlanarResonant_eq_darboux 3 (-4) 1 t (hden t),
    (periodic_smoothCirclePlanarResonant 3 (-4) 1 hden).2.2⟩
/-- Every Darboux transform $\hat{x}$ of `smoothJkCircle` on a nonempty convex interval $I$ lies
inside a conformal $2$-sphere $S \subseteq \mathbb{HP}^1$ determined by the circle and any initial
point $\hat{x}(t_0)$. -/
theorem exists_conformalTwoSphere_supset_smoothJkCircle_and_darboux {I : Set ℝ} {μ : ℝ}
    {xHat β : ℝ → ℍ[ℝ]} {φ : ℝ → (Fin 2 → ℍ[ℝ])} (hs : Convex ℝ I) (hu : UniqueDiffOn ℝ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hφ : IsSmoothConnParallelOn I (fun _ ↦ 1) μ smoothJkCircle φ)
    (hβ : ∀ t ∈ I, β t ≠ 0) (hφ_lift : ∀ t ∈ I, φ t = affineLift (xHat t) <• β t) :
    ∃ S : Set QuatProjLine, IsConformalTwoSphere S ∧
      (∀ s : ℝ, affineChartPt (smoothJkCircle s) ∈ S) ∧
      ∀ t ∈ I, affineChartPt (xHat t) ∈ S := by
  obtain ⟨S, hS, hC, hx₀⟩ := exists_conformalTwoSphere_supset_jkUnitCircle_and_mem (xHat t₀)
  have hx_S (s : ℝ) : affineChartPt (smoothJkCircle s) ∈ S :=
    hC (smoothJkCircle s) (smoothJkCircle_mem_jkPlane s) (norm_smoothJkCircle s)
  have hx_polI : IsSmoothPolarisedCurveOn I (fun _ ↦ 1) smoothJkCircle :=
    (isSmoothPolarisedCurveOn_iff _ _ _).2
      ⟨fun t _ ↦ (hasDerivAt_smoothJkCircle t).hasDerivWithinAt.differentiableWithinAt,
        fun _ _ ↦ one_ne_zero, fun t ht ↦ by
          rw [(hasDerivAt_smoothJkCircle t).hasDerivWithinAt.derivWithin (hu t ht),
            ← (hasDerivAt_smoothJkCircle t).deriv, ← derivWithin_univ]
          exact ((isSmoothPolarisedCurveOn_iff _ _ _).1
            isSmoothPolarisedCurveOn_smoothJkCircle).2.2 t trivial⟩
  exact ⟨S, hS, hx_S, (smooth_darboux_mem_conformalTwoSphere_iff hs hu ⟨t₀, ht₀⟩ hS hx_polI
    (fun s _ ↦ hx_S s) hφ hβ hφ_lift).2 ⟨t₀, ht₀, hx₀⟩⟩
end Papers.arxiv_2307_02649
