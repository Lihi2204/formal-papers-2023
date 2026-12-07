module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Immersion and
   Invariance-based Disturbance Observer and Its Application to Safe Control", arXiv:2309.06718
   (v2), https://arxiv.org/abs/2309.06718. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06718.FilterAndECBF

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# IIDOB-CBF Safe Controller and Convex Quadratic Program

Section IV IIDOB-CBF admissibility conditions (`iidobCBFPsi0`, `iidobCBFPsi1`,
`iidobCBFInputSet`), safe-set forward invariance theorem (`safeSet_forward_invariant_of_iidobCBF`),
and the closed-form convex IIDOB-CBF-QP controller (`iidobCBFQPControl`) for
`arXiv:2309.06718v2`, proved under standard Lean axioms.

## Main declarations

* **IIDOB-CBF conditions and safe-set forward invariance theorem**:
  `iidobCBFPsi0`, `iidobCBFPsi0_def`, `iidobCBFPsi1`, `iidobCBFPsi1_def`, `iidobCBFPsi1_eq`,
  `iidobCBFInputSet`, `iidobCBFInputSet_def`, `mem_iidobCBFInputSet_iff`,
  `safeSet_forward_invariant_of_iidobCBF`.
* **Closed-form convex IIDOB-CBF-QP controller**:
  `iidobCBFQPControl`, `iidobCBFQPControl_def`,
  `convex_iidobCBFInputSet`, `isClosed_iidobCBFInputSet`,
  `iidobCBFQPControl_mem_inputSet`, `norm_sub_iidobCBFQPControl_sq_le`,
  `eq_iidobCBFQPControl_of_norm_sub_le`, `iidobCBFQPControl_eq_add_max`,
  `continuousOn_iidobCBFQPControl`, `locallyLipschitzOn_iidobCBFQPControl`,
  `safeSet_forward_invariant_of_iidobCBFQP`.

## Source correspondence

From `main.tex` (`arXiv:2309.06718v2`), Section IV
(`\label{sec:dobcbf}`, lines 530–591):
* Safe control admissibility `\label{cbfpsi01}`, $K_{BF}$, and
  Theorem 2 `\label{theorem:cbf}`: `iidobCBFPsi0`, `iidobCBFPsi1`, `iidobCBFInputSet`,
  `safeSet_forward_invariant_of_iidobCBF`.
* Closed-form convex IIDOB-CBF-QP `\label{cbfQP}` (lines 578–590): `iidobCBFQPControl`,
  `convex_iidobCBFInputSet`, `isClosed_iidobCBFInputSet`, `iidobCBFQPControl_mem_inputSet`,
  `norm_sub_iidobCBFQPControl_sq_le`, `eq_iidobCBFQPControl_of_norm_sub_le`,
  `iidobCBFQPControl_eq_add_max`, `locallyLipschitzOn_iidobCBFQPControl`,
  `safeSet_forward_invariant_of_iidobCBFQP`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2309_06718

/-! ### Internal Inequality and Comparison Helpers -/

section PrivateHelpers

private lemma sc_cauchy_young_one {a b γ : ℝ} (hγ : 0 < γ) :
    a * b ≤ a ^ 2 / (2 * γ) + (γ / 2) * b ^ 2 := by
  have hsq : 0 ≤ (a - γ * b) ^ 2 := sq_nonneg _
  have hid : a ^ 2 / (2 * γ) + (γ / 2) * b ^ 2 - a * b = (a - γ * b) ^ 2 / (2 * γ) := by
    field_simp [hγ.ne']; ring
  linarith [div_nonneg hsq (by positivity : (0 : ℝ) ≤ 2 * γ)]

private lemma sc_cauchy_young_two {a b c r γ : ℝ} (hγ : 0 < γ) :
    (r * a) * b + a * c ≤ (1 + r ^ 2) * a ^ 2 / (2 * γ) + (γ / 2) * (b ^ 2 + c ^ 2) := by
  have h1 := sc_cauchy_young_one (a := r * a) (b := b) hγ
  have h2 := sc_cauchy_young_one (a := a) (b := c) hγ
  have hsum : (r * a) ^ 2 / (2 * γ) + a ^ 2 / (2 * γ) = (1 + r ^ 2) * a ^ 2 / (2 * γ) := by
    ring
  linarith

private lemma sc_barrier_decay_Icc {φ φ' : ℝ → ℝ} {γ T : ℝ}
    (hφ : ContinuousOn φ (Set.Icc 0 T))
    (hφd : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt φ (φ' s) (Set.Ici s) s)
    (hge : ∀ s ∈ Set.Ico 0 T, 0 ≤ φ' s + γ * φ s) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    φ 0 * Real.exp (-(γ * t)) ≤ φ t := by
  have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ -φ s) (V' := fun s ↦ -φ' s) (a := 0) (b := T) (lam := γ)
    hφ.neg (fun s hs ↦ (hφd s hs).neg) (fun s hs ↦ by linarith [hge s hs]) ht
  rw [sub_zero] at h
  linarith

end PrivateHelpers

/-! ### 1. IIDOB-CBF Admissibility and Theorem 2 (Forward Invariance of Safe Set) -/

section SafeControllerTheorem

/-- Drift/robustness scalar $\psi_0$ in the IIDOB-CBF condition:
$\psi_0 = \nabla_x h_\iota (f + g u + \hat{d}) + \frac{\partial h_\iota}{\partial r} \dot{r} +
\nabla_{\hat{d}_f} h_\iota \cdot \dot{\hat{d}}_f -
\frac{r^2 \|\nabla_x h_\iota\|^2}{\rho (4 \kappa - 2 \lambda_\iota)} - \rho \omega +
\lambda_\iota h_\iota$. -/
def iidobCBFPsi0 {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (lam : ℕ → ℝ) (ι : ℕ) (c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (r : ℝ) (dHat dHatF : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let hGradX := iidobHGradX f g h lam ι ρTilde ζ obsOmega x u r dHatF
  let hDerivR := iidobHDerivR f g h lam ι ρTilde ζ obsOmega x u r dHatF
  let hGradDF := iidobHGradDHatF f g h lam ι ρTilde ζ obsOmega x u r dHatF
  let ψ := iidobPsi f g p η γ
  let rDot := iidobRRHS δ θ c x xHat u r
  let dHatFDot := -iidobFilterGain T₁ T₂ ψ x xHat u r • (dHatF - dHat)
  ⟪hGradX, f x + matMulVec (g x) u + dHat⟫ +
    hDerivR * rDot +
    ⟪hGradDF, dHatFDot⟫ -
    r ^ 2 * ‖hGradX‖ ^ 2 / (ρ * (4 * κ - 2 * lam ι)) -
    ρ * obsOmega +
    lam ι * iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega x u r dHatF

/-- Definitional unfolding of `iidobCBFPsi0`. -/
theorem iidobCBFPsi0_def {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (lam : ℕ → ℝ) (ι : ℕ) (c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (r : ℝ) (dHat dHatF : EuclideanSpace ℝ (Fin n)) :
    iidobCBFPsi0 f g p h δ lam ι c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega x xHat u r dHat dHatF =
      let hGradX := iidobHGradX f g h lam ι ρTilde ζ obsOmega x u r dHatF
      let hDerivR := iidobHDerivR f g h lam ι ρTilde ζ obsOmega x u r dHatF
      let hGradDF := iidobHGradDHatF f g h lam ι ρTilde ζ obsOmega x u r dHatF
      let ψ := iidobPsi f g p η γ
      let rDot := iidobRRHS δ θ c x xHat u r
      let dHatFDot := -iidobFilterGain T₁ T₂ ψ x xHat u r • (dHatF - dHat)
      ⟪hGradX, f x + matMulVec (g x) u + dHat⟫ +
        hDerivR * rDot +
        ⟪hGradDF, dHatFDot⟫ -
        r ^ 2 * ‖hGradX‖ ^ 2 / (ρ * (4 * κ - 2 * lam ι)) -
        ρ * obsOmega +
        lam ι * iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega x u r dHatF := rfl

/-- Control-input coefficient vector $\psi_1 = \frac{\partial h_\iota}{\partial u}$ in the
IIDOB-CBF condition. -/
def iidobCBFPsi1 {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (ι : ℕ) (ρTilde ζ obsOmega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (dHatF : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  iidobHGradU f g h lam ι ρTilde ζ obsOmega x u r dHatF

/-- Definitional unfolding of `iidobCBFPsi1`. -/
theorem iidobCBFPsi1_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (ι : ℕ) (ρTilde ζ obsOmega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (dHatF : EuclideanSpace ℝ (Fin n)) :
    iidobCBFPsi1 f g h lam ι ρTilde ζ obsOmega x u r dHatF =
      iidobHGradU f g h lam ι ρTilde ζ obsOmega x u r dHatF := rfl

/-- Exact formula `iidobCBFPsi1 ... = g(x)ᵀ ∇h_{ι-1}(x)`. -/
theorem iidobCBFPsi1_eq {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (ι : ℕ) (ρTilde ζ obsOmega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (dHatF : EuclideanSpace ℝ (Fin n)) :
    iidobCBFPsi1 f g h lam ι ρTilde ζ obsOmega x u r dHatF =
      matMulVec (g x)ᵀ (gradient (ecbfHierarchy f h lam (ι - 1)) x) :=
  iidobHGradU_eq f g h lam ι ρTilde ζ obsOmega x u r dHatF

/-- Admissible control set $K_{BF} = \{ \mathfrak{v} \in \mathbb{R}^m : \psi_0 +
\langle \psi_1, \mathfrak{v} \rangle \ge 0 \}$. -/
def iidobCBFInputSet {m : ℕ} (ψ₀ : ℝ) (ψ₁ : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {v | 0 ≤ ψ₀ + ⟪ψ₁, v⟫}

/-- Definitional unfolding of `iidobCBFInputSet`. -/
theorem iidobCBFInputSet_def {m : ℕ} (ψ₀ : ℝ) (ψ₁ : EuclideanSpace ℝ (Fin m)) :
    iidobCBFInputSet ψ₀ ψ₁ = {v | 0 ≤ ψ₀ + ⟪ψ₁, v⟫} := rfl

@[simp, grind =]
theorem mem_iidobCBFInputSet_iff {m : ℕ} (ψ₀ : ℝ) (ψ₁ v : EuclideanSpace ℝ (Fin m)) :
    v ∈ iidobCBFInputSet ψ₀ ψ₁ ↔ 0 ≤ ψ₀ + ⟪ψ₁, v⟫ := Iff.rfl

/-- Auxiliary lemma: dissipation of $H_1(t) = h_\iota(x(t), u(t), r(t), \hat{d}_f(t)) -
\frac{\rho}{2} \|z(t)\|^2$ along `Set.Ici 0`. -/
private lemma hasDerivWithinAt_H1_and_ineq {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (lam : ℕ → ℝ) {ι : ℕ}
    (hι : 1 ≤ ι) (hf : ContDiff ℝ (ι : ℕ∞ω) f) (hg : ContDiff ℝ 1 g)
    (hp : ContDiff ℝ 2 p) (hh : ContDiff ℝ ((ι + 1 : ℕ) : ℕ∞ω) h)
    {c η k₁ k₂ θ γ T₁ T₂ ω₀ ω₁ ρ ρTilde : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    (hρ : 0 < ρ) (hlam_lt : lam ι < 2 * iidobKappa γ c θ n)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    {dHatF : ℝ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    (hfilt : IsIIDOBFilterTrajectory T₁ T₂ (iidobPsi f g p η γ) x xHat u ξ r dHatF)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let κ := iidobKappa γ c θ n
    let obsOmega := iidobOmega η ω₀ ω₁ l
    let ζ := iidobZeta T₁ T₂ κ
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      scaledEstError (ξ s) (iidobBeta ψ (x s) (xHat s) (u s)) (totalDisturbance p w (x s) s) (r s)
    let H₁ : ℝ → ℝ := fun s ↦
      iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega (x s) (u s) (r s) (dHatF s) -
        (ρ / 2) * ‖z s‖ ^ 2
    ∃ H₁' : ℝ, HasDerivWithinAt H₁ H₁' (Set.Ici 0) t ∧
      iidobCBFPsi0 f g p h δ lam ι c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega
          (x t) (xHat t) (u t) (r t) (iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t))
          (dHatF t) +
        ⟪iidobCBFPsi1 f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t), v t⟫ ≤
          H₁' + lam ι * H₁ t := by
  intro ψ κ obsOmega ζ z H₁
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hι)
  have hh_deriv := hasDerivWithinAt_iidobAugmentedBarrier_comp lam hι hf hg hh ρTilde ζ obsOmega
    (htraj.1.hasDerivWithinAt_x ht) (htraj.1.hasDerivWithinAt_u ht)
    (htraj.2.2.2.2 t ht) (hfilt.2 t ht)
  have hVz := hasDerivWithinAt_iidobLyapunovV hparams.1.le hf1 hg hp hw htraj ht
  have hρVz := (hVz.const_mul ρ).congr
    (fun s _ ↦ (by rw [iidobLyapunovV_def]; ring :
      (ρ / 2) * ‖z s‖ ^ 2 = ρ * iidobLyapunovV (z s)))
    (by rw [iidobLyapunovV_def]; ring :
      (ρ / 2) * ‖z t‖ ^ 2 = ρ * iidobLyapunovV (z t))
  have hVd := (iidobLyapunovVDeriv_le hparams hf1 hg hp hw hδ htraj ht).2
  refine ⟨_, hh_deriv.sub hρVz, ?_⟩
  have hr_ne : r t ≠ 0 :=
    (lt_trans zero_lt_one (one_lt_r_of_isIIDOBTrajectory hparams.1.le htraj ht)).ne'
  have hed : totalDisturbance p w (x t) t =
      iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t) - r t • z t := by
    have hrz := disturbanceEstError_eq_smul_scaledEstError (ξ t)
      (iidobBeta ψ (x t) (xHat t) (u t)) (totalDisturbance p w (x t) t) hr_ne
    rw [disturbanceEstError_def] at hrz
    have hrz' : iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t) -
        totalDisturbance p w (x t) t = r t • z t := hrz
    rw [← hrz']
    abel
  have hplant : disturbedControlAffineRHS f g p w (x t) (u t) t =
      (f (x t) + matMulVec (g (x t)) (u t) +
        iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t)) - r t • z t := by
    rw [disturbedControlAffineRHS_def]
    change f (x t) + matMulVec (g (x t)) (u t) + totalDisturbance p w (x t) t =
      f (x t) + matMulVec (g (x t)) (u t) +
        iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t) - r t • z t
    rw [hed]; abel
  let gx := iidobHGradX f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t)
  have hyoung : -(r t * ⟪gx, z t⟫) ≥
      -(r t ^ 2 * ‖gx‖ ^ 2 / (ρ * (4 * κ - 2 * lam ι)) +
        ρ * (κ - lam ι / 2) * ‖z t‖ ^ 2) := by
    have hγ : 0 < ρ * (2 * κ - lam ι) := mul_pos hρ (sub_pos.mpr hlam_lt)
    have hcs : |r t * ⟪gx, z t⟫| ≤ (|r t| * ‖gx‖) * ‖z t‖ := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm gx (z t)) (abs_nonneg _)
    have hy := sc_cauchy_young_one (a := |r t| * ‖gx‖) (b := ‖z t‖) hγ
    have hrew1 : (|r t| * ‖gx‖) ^ 2 / (2 * (ρ * (2 * κ - lam ι))) =
        r t ^ 2 * ‖gx‖ ^ 2 / (ρ * (4 * κ - 2 * lam ι)) := by
      rw [mul_pow, sq_abs]; ring
    have hrew2 : (ρ * (2 * κ - lam ι) / 2) * ‖z t‖ ^ 2 = ρ * (κ - lam ι / 2) * ‖z t‖ ^ 2 := by
      ring
    have hle : r t * ⟪gx, z t⟫ ≤ r t ^ 2 * ‖gx‖ ^ 2 / (ρ * (4 * κ - 2 * lam ι)) +
        ρ * (κ - lam ι / 2) * ‖z t‖ ^ 2 :=
      (le_abs_self _).trans ((hcs.trans hy).trans_eq (by rw [hrew1, hrew2]))
    linarith [hle]
  have hinner_split : ⟪gx, disturbedControlAffineRHS f g p w (x t) (u t) t⟫ =
      ⟪gx, f (x t) + matMulVec (g (x t)) (u t) +
        iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t)⟫ - r t * ⟪gx, z t⟫ := by
    rw [hplant, inner_sub_right, inner_smul_right]
  have hfilt_eq : iidobFilterRHS T₁ T₂ ψ (x t) (xHat t) (u t) (ξ t) (r t) (dHatF t) =
      -iidobFilterGain T₁ T₂ ψ (x t) (xHat t) (u t) (r t) •
        (dHatF t - iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t)) :=
    iidobFilterRHS_def _ _ _ _ _ _ _ _ _
  have hρ_ineq : ρ * (-κ * ‖z t‖ ^ 2 + obsOmega) ≥
      ρ * ⟪z t, (-(iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t)) • z t -
        matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t)) (z t) -
        (r t)⁻¹ • (matMulVec (p (x t)) (derivWithin w (Set.Ici 0) t) +
          ∑ i : Fin l, (w t).ofLp i • matMulVec (jacobianMat (fun y ↦ matCol (p y) i) (x t))
            (disturbedControlAffineRHS f g p w (x t) (u t) t))⟫ :=
    mul_le_mul_of_nonneg_left hVd hρ.le
  rw [iidobCBFPsi0_def, iidobCBFPsi1_def]
  dsimp only [H₁, gx, ψ, κ] at hinner_split hyoung hρ_ineq ⊢
  rw [hinner_split, hfilt_eq]
  set b := iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t)
  set T₀ := ⟪iidobHGradX f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t),
      f (x t) + matMulVec (g (x t)) (u t) +
        iidobEstDisturbance (iidobPsi f g p η γ) (ξ t) (x t) (xHat t) (u t)⟫ +
    ⟪iidobHGradU f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t), v t⟫ +
    iidobHDerivR f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t) *
      iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) +
    ⟪iidobHGradDHatF f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t),
      -iidobFilterGain T₁ T₂ (iidobPsi f g p η γ) (x t) (xHat t) (u t) (r t) •
        (dHatF t - iidobEstDisturbance (iidobPsi f g p η γ) (ξ t) (x t) (xHat t) (u t))⟫
  set R₁ := r t * ⟪iidobHGradX f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t), z t⟫
  set R₂ := ρ * ⟪z t, (-(iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t)) • z t -
    matMulVec (iidobBetaJacX (iidobPsi f g p η γ) (x t) (xHat t) (u t)) (z t) -
    (r t)⁻¹ • (matMulVec (p (x t)) (derivWithin w (Set.Ici 0) t) +
      ∑ i : Fin l, (w t).ofLp i • matMulVec (jacobianMat (fun y ↦ matCol (p y) i) (x t))
        (disturbedControlAffineRHS f g p w (x t) (u t) t))⟫
  set R_young := r t ^ 2 *
    ‖iidobHGradX f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t)‖ ^ 2 /
      (ρ * (4 * iidobKappa γ c θ n - 2 * lam ι))
  have hmain : T₀ - R_young - ρ * obsOmega + lam ι * b ≤
      (T₀ - R₁) - R₂ + lam ι * (b - (ρ / 2) * ‖z t‖ ^ 2) := by
    have hy : -(R_young + ρ * (iidobKappa γ c θ n - lam ι / 2) * ‖z t‖ ^ 2) ≤ -R₁ := hyoung
    have hr : R₂ ≤ ρ * (-iidobKappa γ c θ n * ‖z t‖ ^ 2 + obsOmega) := hρ_ineq
    have h1 : ρ * (iidobKappa γ c θ n - lam ι / 2) * ‖z t‖ ^ 2 =
        ρ * (iidobKappa γ c θ n * ‖z t‖ ^ 2) - lam ι * (ρ / 2 * ‖z t‖ ^ 2) := by ring
    have h2 : ρ * (-iidobKappa γ c θ n * ‖z t‖ ^ 2 + obsOmega) =
        -(ρ * (iidobKappa γ c θ n * ‖z t‖ ^ 2)) + ρ * obsOmega := by ring
    have h3 : lam ι * (b - (ρ / 2) * ‖z t‖ ^ 2) = lam ι * b - lam ι * (ρ / 2 * ‖z t‖ ^ 2) := by
      ring
    rw [h1] at hy
    rw [h2] at hr
    rw [h3]
    linarith [hy, hr]
  have hlhs :
      ⟪iidobHGradX f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t),
          f (x t) + matMulVec (g (x t)) (u t) +
            iidobEstDisturbance (iidobPsi f g p η γ) (ξ t) (x t) (xHat t) (u t)⟫ +
        iidobHDerivR f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t) *
          iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) +
        ⟪iidobHGradDHatF f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t),
          -iidobFilterGain T₁ T₂ (iidobPsi f g p η γ) (x t) (xHat t) (u t) (r t) •
            (dHatF t - iidobEstDisturbance (iidobPsi f g p η γ) (ξ t) (x t) (xHat t) (u t))⟫ -
        R_young - ρ * obsOmega + lam ι * b +
        ⟪iidobHGradU f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t), v t⟫ =
      T₀ - R_young - ρ * obsOmega + lam ι * b := by
    dsimp only [T₀, R_young, b]; ring
  have hrhs :
      (T₀ - R₁) - R₂ + lam ι * (b - (ρ / 2) * ‖z t‖ ^ 2) =
        ⟪iidobHGradX f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t),
            f (x t) + matMulVec (g (x t)) (u t) +
              iidobEstDisturbance (iidobPsi f g p η γ) (ξ t) (x t) (xHat t) (u t)⟫ - R₁ +
          ⟪iidobHGradU f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t), v t⟫ +
          iidobHDerivR f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t) *
            iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) +
          ⟪iidobHGradDHatF f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t),
            -iidobFilterGain T₁ T₂ ψ (x t) (xHat t) (u t) (r t) •
              (dHatF t - iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t))⟫ - R₂ +
          lam ι * (b - (ρ / 2) * ‖z t‖ ^ 2) := by
    dsimp only [T₀, R₁, R₂, b, ψ]; ring
  exact hlhs.trans_le (hmain.trans_eq hrhs)

/-- Auxiliary lemma: dissipation of $H_2(t) = h_{\iota-1}(x(t)) - \tilde{\rho} V_f(e_f(t), z(t))$
along `Set.Ici 0`. -/
private lemma hasDerivWithinAt_H2_and_ineq {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (lam : ℕ → ℝ) {ι : ℕ}
    (hι : 1 ≤ ι) (hf : ContDiff ℝ (ι : ℕ∞ω) f) (hg : ContDiff ℝ 1 g)
    (hp : ContDiff ℝ 2 p) (hh : ContDiff ℝ ((ι + 1 : ℕ) : ℕ∞ω) h)
    {c η k₁ k₂ θ γ T₁ T₂ ω₀ ω₁ ρTilde : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hT₂ : 1 / (4 * iidobKappa γ c θ n) < T₂)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    (hρTilde : 0 < ρTilde) (hlam_lt : lam (ι - 1) < iidobZeta T₁ T₂ (iidobKappa γ c θ n))
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    {dHatF : ℝ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    (hfilt : IsIIDOBFilterTrajectory T₁ T₂ (iidobPsi f g p η γ) x xHat u ξ r dHatF)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let κ := iidobKappa γ c θ n
    let obsOmega := iidobOmega η ω₀ ω₁ l
    let ζ := iidobZeta T₁ T₂ κ
    let ef : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      filteringError (dHatF s) (iidobEstDisturbance ψ (ξ s) (x s) (xHat s) (u s))
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      scaledEstError (ξ s) (iidobBeta ψ (x s) (xHat s) (u s)) (totalDisturbance p w (x s) s) (r s)
    let H₂ : ℝ → ℝ := fun s ↦
      ecbfHierarchy f h lam (ι - 1) (x s) - ρTilde * filterLyapunov (ef s) (z s)
    ∃ H₂' : ℝ, HasDerivWithinAt H₂ H₂' (Set.Ici 0) t ∧
      iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t) ≤
        H₂' + lam (ι - 1) * H₂ t := by
  intro ψ κ obsOmega ζ ef z H₂
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hι)
  have hhPrev : ContDiff ℝ (2 : ℕ∞ω) (ecbfHierarchy f h lam (ι - 1)) := by
    refine contDiff_ecbfHierarchy lam (ι - 1) 2 ?_ ?_
    · by_cases hi : ι - 1 = 0
      · exact Or.inl hi
      · exact Or.inr (hf.of_le (by exact_mod_cast (by omega : 2 + (ι - 1) - 1 ≤ ι)))
    · exact hh.of_le (by exact_mod_cast (by omega : 2 + (ι - 1) ≤ ι + 1))
  have hh_deriv := hasDerivWithinAt_comp_gradient
    (((hhPrev.of_le (by norm_num)).differentiable one_ne_zero) (x t))
    (htraj.1.hasDerivWithinAt_x ht)
  have hVf := hasDerivWithinAt_filterLyapunov hparams.1.le hf1 hg hp hw htraj hfilt ht
  have hVf_d := filterLyapunovDeriv_le (T₁ := T₁) (dHatF := dHatF) hparams hT₂ hf1 hg hp hw hδ
    htraj ht
  refine ⟨_, hh_deriv.sub (hVf.const_mul ρTilde), ?_⟩
  have hr_ne : r t ≠ 0 :=
    (lt_trans zero_lt_one (one_lt_r_of_isIIDOBTrajectory hparams.1.le htraj ht)).ne'
  have hed : totalDisturbance p w (x t) t =
      iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t) - r t • z t := by
    have hrz := disturbanceEstError_eq_smul_scaledEstError (ξ t)
      (iidobBeta ψ (x t) (xHat t) (u t)) (totalDisturbance p w (x t) t) hr_ne
    rw [disturbanceEstError_def] at hrz
    have hrz' : iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t) -
        totalDisturbance p w (x t) t = r t • z t := hrz
    rw [← hrz']
    abel
  have hdecomp : disturbedControlAffineRHS f g p w (x t) (u t) t =
      (f (x t) + matMulVec (g (x t)) (u t) + dHatF t) -
        r t • z t - ef t := by
    have hef_eq : ef t = dHatF t - iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t) := rfl
    rw [disturbedControlAffineRHS_def]
    change f (x t) + matMulVec (g (x t)) (u t) + totalDisturbance p w (x t) t = _
    rw [hed, hef_eq]; abel
  let gh := gradient (ecbfHierarchy f h lam (ι - 1)) (x t)
  have hinner_split : ⟪gh, disturbedControlAffineRHS f g p w (x t) (u t) t⟫ =
      ⟪gh, f (x t) + matMulVec (g (x t)) (u t) + dHatF t⟫ -
        r t * ⟪gh, z t⟫ - ⟪gh, ef t⟫ := by
    rw [hdecomp, inner_sub_right, inner_sub_right, inner_smul_right]
  have hγ : 0 < ρTilde * (ζ - lam (ι - 1)) := mul_pos hρTilde (sub_pos.mpr hlam_lt)
  have hcs : -(r t * ⟪gh, z t⟫ + ⟪gh, ef t⟫) ≥
      -((|r t| * ‖gh‖) * ‖z t‖ + ‖gh‖ * ‖ef t‖) := by
    have h1 : |r t * ⟪gh, z t⟫| ≤ (|r t| * ‖gh‖) * ‖z t‖ := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm gh (z t)) (abs_nonneg _)
    have h2 : |⟪gh, ef t⟫| ≤ ‖gh‖ * ‖ef t‖ := abs_real_inner_le_norm gh (ef t)
    have h1' : r t * ⟪gh, z t⟫ ≤ (|r t| * ‖gh‖) * ‖z t‖ := (le_abs_self _).trans h1
    have h2' : ⟪gh, ef t⟫ ≤ ‖gh‖ * ‖ef t‖ := (le_abs_self _).trans h2
    linarith [h1', h2']
  have hyoung := sc_cauchy_young_two (a := ‖gh‖) (b := ‖z t‖) (c := ‖ef t‖)
    (r := |r t|) hγ
  have hrew1 : (1 + |r t| ^ 2) * ‖gh‖ ^ 2 / (2 * (ρTilde * (ζ - lam (ι - 1)))) =
      (1 + r t ^ 2) * ‖gh‖ ^ 2 / (2 * ρTilde * (ζ - lam (ι - 1))) := by
    rw [sq_abs]; ring
  have hrew2 : (ρTilde * (ζ - lam (ι - 1)) / 2) * (‖z t‖ ^ 2 + ‖ef t‖ ^ 2) =
      ρTilde * ((ζ - lam (ι - 1)) * filterLyapunov (ef t) (z t)) := by
    rw [filterLyapunov_def]; ring
  have hρ_ineq : ρTilde * (-ζ * filterLyapunov (ef t) (z t) + obsOmega) ≥
      ρTilde * (⟪ef t, _⟫ + ⟪z t, _⟫) :=
    mul_le_mul_of_nonneg_left hVf_d hρTilde.le
  rw [iidobAugmentedBarrier_def]
  dsimp only [H₂, gh, ζ, κ, obsOmega] at hinner_split hrew1 hrew2 hρ_ineq ⊢
  rw [hinner_split]
  set A₀ := ⟪gradient (ecbfHierarchy f h lam (ι - 1)) (x t),
      f (x t) + matMulVec (g (x t)) (u t) + dHatF t⟫ +
    lam (ι - 1) * ecbfHierarchy f h lam (ι - 1) (x t)
  set Q₁ := r t * ⟪gradient (ecbfHierarchy f h lam (ι - 1)) (x t), z t⟫ +
    ⟪gradient (ecbfHierarchy f h lam (ι - 1)) (x t), ef t⟫
  set Q₂ := ρTilde * (⟪ef t, -T₁ • ef t -
      (T₂ * r t ^ 2 * ‖iidobBetaJacX (iidobPsi f g p η γ) (x t) (xHat t) (u t)‖ ^ 2) • ef t +
        r t • matMulVec (iidobBetaJacX (iidobPsi f g p η γ) (x t) (xHat t) (u t)) (z t)⟫ +
    ⟪z t, -(iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t) • z t -
        matMulVec (iidobBetaJacX (iidobPsi f g p η γ) (x t) (xHat t) (u t)) (z t) -
      (r t)⁻¹ • (matMulVec (p (x t)) (derivWithin w (Set.Ici 0) t) +
        ∑ i : Fin l, (w t).ofLp i • matMulVec (jacobianMat (fun y ↦ matCol (p y) i) (x t))
          (disturbedControlAffineRHS f g p w (x t) (u t) t))⟫)
  set Q_young := (1 + r t ^ 2) * ‖gradient (ecbfHierarchy f h lam (ι - 1)) (x t)‖ ^ 2 /
    (2 * ρTilde * (iidobZeta T₁ T₂ (iidobKappa γ c θ n) - lam (ι - 1)))
  have hQ₁ : -(Q_young +
      ρTilde * ((iidobZeta T₁ T₂ (iidobKappa γ c θ n) - lam (ι - 1)) *
        filterLyapunov (ef t) (z t))) ≤ -Q₁ := by
    have hcs' : -Q₁ ≥ -((|r t| * ‖gh‖) * ‖z t‖ + ‖gh‖ * ‖ef t‖) := by
      dsimp only [Q₁]; exact hcs
    linarith [hcs', hyoung, hrew1, hrew2]
  have hQ₂ : Q₂ ≤ ρTilde * (-iidobZeta T₁ T₂ (iidobKappa γ c θ n) *
      filterLyapunov (ef t) (z t) + iidobOmega η ω₀ ω₁ l) := by
    simpa only [Q₂] using hρ_ineq
  have hcomb : A₀ - Q_young - ρTilde * iidobOmega η ω₀ ω₁ l ≤
      (A₀ - Q₁) - Q₂ - lam (ι - 1) * (ρTilde * filterLyapunov (ef t) (z t)) := by
    have hdist1 : ρTilde * ((iidobZeta T₁ T₂ (iidobKappa γ c θ n) - lam (ι - 1)) *
        filterLyapunov (ef t) (z t)) =
        ρTilde * (iidobZeta T₁ T₂ (iidobKappa γ c θ n) * filterLyapunov (ef t) (z t)) -
          lam (ι - 1) * (ρTilde * filterLyapunov (ef t) (z t)) := by ring
    have hdist2 : ρTilde * (-iidobZeta T₁ T₂ (iidobKappa γ c θ n) *
        filterLyapunov (ef t) (z t) + iidobOmega η ω₀ ω₁ l) =
        -(ρTilde * (iidobZeta T₁ T₂ (iidobKappa γ c θ n) * filterLyapunov (ef t) (z t))) +
          ρTilde * iidobOmega η ω₀ ω₁ l := by ring
    rw [hdist1] at hQ₁
    rw [hdist2] at hQ₂
    linarith [hQ₁, hQ₂]
  have hlhs :
      ⟪gradient (ecbfHierarchy f h lam (ι - 1)) (x t),
          f (x t) + matMulVec (g (x t)) (u t) + dHatF t⟫ -
        (1 + r t ^ 2) * ‖gradient (ecbfHierarchy f h lam (ι - 1)) (x t)‖ ^ 2 /
          (2 * ρTilde * (iidobZeta T₁ T₂ (iidobKappa γ c θ n) - lam (ι - 1))) -
        ρTilde * iidobOmega η ω₀ ω₁ l + lam (ι - 1) * ecbfHierarchy f h lam (ι - 1) (x t) =
      A₀ - Q_young - ρTilde * iidobOmega η ω₀ ω₁ l := by
    dsimp only [A₀, Q_young]; ring
  have hrhs :
      (A₀ - Q₁) - Q₂ - lam (ι - 1) * (ρTilde * filterLyapunov (ef t) (z t)) =
        ⟪gradient (ecbfHierarchy f h lam (ι - 1)) (x t),
            f (x t) + matMulVec (g (x t)) (u t) + dHatF t⟫ -
          r t * ⟪gradient (ecbfHierarchy f h lam (ι - 1)) (x t), z t⟫ -
          ⟪gradient (ecbfHierarchy f h lam (ι - 1)) (x t), ef t⟫ - Q₂ +
          lam (ι - 1) * (ecbfHierarchy f h lam (ι - 1) (x t) -
            ρTilde * filterLyapunov (ef t) (z t)) := by
    dsimp only [A₀, Q₁]; ring
  exact hlhs.trans_le (hcomb.trans_eq hrhs)

/-- Forward invariance of `safeSet h` and nonemptiness of the admissible safe-control set
`iidobCBFInputSet` along closed-loop IIDOB trajectories: under `ValidIIDOBParams`, smooth plant
vector fields (`f ∈ C^ι`, `g ∈ C^1`, `p ∈ C^2`, `h ∈ C^{ι+1}`), bounded disturbance, Hadamard
decomposition, uniform lower relative degree `1 ≤ ι`, filter gains `0 < T₁` and `1 / (4 κ) < T₂`,
barrier gains satisfying `lam ι < 2 κ` and `lam (ι - 1) < ζ`, strict positivity of initial barrier
conditions, tube feasibility `sup_{v ∈ ℝ^m} (ψ₀ + ⟨ψ₁, v⟩) ≥ 0`, and any closed-loop trajectory
with `v(t) ∈ K_{BF}` whenever `x(t) ∈ safeSet h`, one has `0 < h (x t)`, `x t ∈ safeSet h`, and
`(iidobCBFInputSet ψ₀(t) ψ₁(t)).Nonempty` for all `t ≥ 0`. -/
theorem safeSet_forward_invariant_of_iidobCBF {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (lam : ℕ → ℝ) {ι : ℕ}
    {c η k₁ k₂ θ γ T₁ T₂ ω₀ ω₁ ρ ρTilde : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hf : ContDiff ℝ (ι : ℕ∞ω) f) (hg : ContDiff ℝ 1 g)
    (hp : ContDiff ℝ 2 p) (hh : ContDiff ℝ ((ι + 1 : ℕ) : ℕ∞ω) h)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    (hι : 1 ≤ ι) (hrel : HasUniformLowerRelDeg f g p h ι)
    (hT₁ : 0 < T₁) (hT₂ : 1 / (4 * iidobKappa γ c θ n) < T₂)
    (hρ : 0 < ρ) (hρTilde : 0 < ρTilde)
    (hlam_top : lam ι < 2 * iidobKappa γ c θ n)
    (hlam_prev : lam (ι - 1) < iidobZeta T₁ T₂ (iidobKappa γ c θ n))
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    {dHatF : ℝ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    (hfilt : IsIIDOBFilterTrajectory T₁ T₂ (iidobPsi f g p η γ) x xHat u ξ r dHatF)
    (hinit_low : ∀ i, i + 1 < ι → 0 < ecbfHierarchy f h lam i (x 0))
    (hinit_prev :
      let ψ := iidobPsi f g p η γ
      let ef0 := filteringError (dHatF 0) (iidobEstDisturbance ψ (ξ 0) (x 0) (xHat 0) (u 0))
      let z0 := scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
        (totalDisturbance p w (x 0) 0) (r 0)
      0 < ecbfHierarchy f h lam (ι - 1) (x 0) - ρTilde * filterLyapunov ef0 z0)
    (hinit_top :
      let ψ := iidobPsi f g p η γ
      let κ := iidobKappa γ c θ n
      let obsOmega := iidobOmega η ω₀ ω₁ l
      let ζ := iidobZeta T₁ T₂ κ
      let z0 := scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
        (totalDisturbance p w (x 0) 0) (r 0)
      0 < iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega (x 0) (u 0) (r 0) (dHatF 0) -
        (ρ / 2) * ‖z0‖ ^ 2)
    (hfeas :
      let ψ := iidobPsi f g p η γ
      let κ := iidobKappa γ c θ n
      let obsOmega := iidobOmega η ω₀ ω₁ l
      let χ := iidobChi κ k₁ k₂ θ
      let ζ := iidobZeta T₁ T₂ κ
      let z0 := scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
        (totalDisturbance p w (x 0) 0) (r 0)
      let e0 := stateEstError (x 0) (xHat 0)
      let W0 := iidobLyapunovW z0 e0 (r 0)
      ∀ (t : ℝ) (xt xHatT : EuclideanSpace ℝ (Fin n)) (ut : EuclideanSpace ℝ (Fin m))
        (rt : ℝ) (dHatT dHatFT : EuclideanSpace ℝ (Fin n)),
        0 ≤ t → xt ∈ safeSet h →
        rt ∈ Set.Icc 1 (iidobVarpiR χ obsOmega θ W0 t) →
        ‖dHatT‖ ≤ ‖p xt‖ * ω₀ + iidobVarpiD κ χ obsOmega θ z0 W0 t →
        ‖dHatFT‖ ≤ ‖p xt‖ * ω₀ + iidobVarpiD κ χ obsOmega θ z0 W0 t +
          iidobVarpiF ζ obsOmega z0 t →
        ‖dHatFT - dHatT‖ ≤ iidobVarpiF ζ obsOmega z0 t →
        (0 : EReal) ≤ ⨆ vCand : EuclideanSpace ℝ (Fin m),
          ((iidobCBFPsi0 f g p h δ lam ι c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega
              xt xHatT ut rt dHatT dHatFT +
            ⟪iidobCBFPsi1 f g h lam ι ρTilde ζ obsOmega xt ut rt dHatFT, vCand⟫ : ℝ) : EReal))
    (hctrl :
      let ψ := iidobPsi f g p η γ
      let κ := iidobKappa γ c θ n
      let obsOmega := iidobOmega η ω₀ ω₁ l
      let ζ := iidobZeta T₁ T₂ κ
      ∀ t ≥ 0, x t ∈ safeSet h →
        v t ∈ iidobCBFInputSet
          (iidobCBFPsi0 f g p h δ lam ι c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega
            (x t) (xHat t) (u t) (r t) (iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t))
            (dHatF t))
          (iidobCBFPsi1 f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t))) :
    let ψ := iidobPsi f g p η γ
    let κ := iidobKappa γ c θ n
    let obsOmega := iidobOmega η ω₀ ω₁ l
    let ζ := iidobZeta T₁ T₂ κ
    ∀ t ≥ 0, 0 < h (x t) ∧ x t ∈ safeSet h ∧
      (iidobCBFInputSet
        (iidobCBFPsi0 f g p h δ lam ι c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega
          (x t) (xHat t) (u t) (r t) (iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t))
          (dHatF t))
        (iidobCBFPsi1 f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t))).Nonempty := by
  let ψ := iidobPsi f g p η γ
  let κ := iidobKappa γ c θ n
  let obsOmega := iidobOmega η ω₀ ω₁ l
  let ζ := iidobZeta T₁ T₂ κ
  let z0 := scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
    (totalDisturbance p w (x 0) 0) (r 0)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hι)
  have h_pos_zero : 0 < h (x 0) := by
    by_cases hι1 : ι = 1
    · have h0 : ecbfHierarchy f h lam (ι - 1) (x 0) = h (x 0) := by simp [hι1]
      have hVf_nn : 0 ≤ ρTilde * filterLyapunov
          (filteringError (dHatF 0) (iidobEstDisturbance ψ (ξ 0) (x 0) (xHat 0) (u 0))) z0 :=
        mul_nonneg hρTilde.le (add_nonneg (by positivity) (by positivity))
      linarith [hinit_prev, h0]
    · have h0 : 0 + 1 < ι := by omega
      simpa only [ecbfHierarchy_zero] using hinit_low 0 h0
  have hpos_all : ∀ T ≥ 0, 0 < h (x T) := by
    intro T hT
    by_contra hnot
    push Not at hnot
    have hh0 : ContDiff ℝ 0 h := hh.of_le (by exact_mod_cast Nat.zero_le (ι + 1))
    have hh_cont : ContinuousOn (fun s ↦ h (x s)) (Set.Ici 0) :=
      hh0.continuous.comp_continuousOn htraj.1.continuousOn_x
    let S : Set ℝ := {s ∈ Set.Icc 0 T | h (x s) ≤ 0}
    have hS_closed : IsClosed S :=
      (hh_cont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let t₁ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have ht₁_pos : 0 < t₁ :=
      lt_of_le_of_ne ht₁_mem.1.1 (fun h0 ↦ by linarith [h0.symm ▸ ht₁_mem.2, h_pos_zero])
    have hsafe_Ico : ∀ s ∈ Set.Ico 0 t₁, 0 < h (x s) := fun s hs ↦ by
      by_contra hle
      push Not at hle
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ hS ↦ hS.1.1⟩ ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hle⟩)
    have hsafe_Icc : ∀ s ∈ Set.Icc 0 t₁, x s ∈ safeSet h := fun s hs ↦ by
      rw [mem_safeSet_iff]
      rcases hs.2.eq_or_lt with rfl | hlt
      · have hcw : ContinuousWithinAt (fun τ ↦ h (x τ)) (Set.Ico 0 t₁) t₁ :=
          (hh_cont t₁ ht₁_mem.1.1).mono (fun _ hτ ↦ hτ.1)
        have hne : (𝓝[Set.Ico 0 t₁] t₁).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT ht₁_pos]; infer_instance
        exact ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hsafe_Ico τ hτ).le)
      · exact (hsafe_Ico s ⟨hs.1, hlt⟩).le
    have hv_Icc : ∀ s ∈ Set.Icc 0 t₁,
        0 ≤ iidobCBFPsi0 f g p h δ lam ι c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega
            (x s) (xHat s) (u s) (r s) (iidobEstDisturbance ψ (ξ s) (x s) (xHat s) (u s))
            (dHatF s) +
          ⟪iidobCBFPsi1 f g h lam ι ρTilde ζ obsOmega (x s) (u s) (r s) (dHatF s), v s⟫ :=
      fun s hs ↦ mem_iidobCBFInputSet_iff _ _ _ |>.mp (hctrl s hs.1 (hsafe_Icc s hs))
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      scaledEstError (ξ s) (iidobBeta ψ (x s) (xHat s) (u s)) (totalDisturbance p w (x s) s) (r s)
    let ef : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      filteringError (dHatF s) (iidobEstDisturbance ψ (ξ s) (x s) (xHat s) (u s))
    let H₁ : ℝ → ℝ := fun s ↦
      iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega (x s) (u s) (r s) (dHatF s) -
        (ρ / 2) * ‖z s‖ ^ 2
    have hH₁_ex : ∀ s : ℝ, 0 ≤ s → ∃ d : ℝ, HasDerivWithinAt H₁ d (Set.Ici 0) s ∧
        (s ∈ Set.Icc 0 t₁ → 0 ≤ d + lam ι * H₁ s) := by
      intro s hs
      obtain ⟨d, hd1, hd2⟩ := hasDerivWithinAt_H1_and_ineq lam hι hf hg hp hh hparams hw hδ
        hρ hlam_top htraj hfilt hs
      exact ⟨d, hd1, fun hs_icc ↦ (hv_Icc s hs_icc).trans hd2⟩
    let H₁' : ℝ → ℝ := fun τ ↦
      if hτ : 0 ≤ τ then (hH₁_ex τ hτ).choose else 0
    have hH₁'_d : ∀ τ : ℝ, (hτ : 0 ≤ τ) → HasDerivWithinAt H₁ (H₁' τ) (Set.Ici 0) τ := by
      intro τ hτ
      have hsub : H₁' τ = (hH₁_ex τ hτ).choose := by
        dsimp only [H₁']; split_ifs; rfl
      rw [hsub]
      exact (hH₁_ex τ hτ).choose_spec.1
    have hH₁'_ge : ∀ τ ∈ Set.Icc 0 t₁, 0 ≤ H₁' τ + lam ι * H₁ τ := by
      intro τ hτ
      have hsub : H₁' τ = (hH₁_ex τ hτ.1).choose := by
        dsimp only [H₁']; split_ifs with hc
        · rfl
        · exact (hc hτ.1).elim
      rw [hsub]
      exact (hH₁_ex τ hτ.1).choose_spec.2 hτ
    have hH₁_cont : ContinuousOn H₁ (Set.Icc 0 t₁) :=
      fun s hs ↦ ((hH₁'_d s hs.1).continuousWithinAt).mono Set.Icc_subset_Ici_self
    have hH₁_pos : ∀ s ∈ Set.Icc 0 t₁, 0 < H₁ s := fun s hs ↦ by
      have hcmp := sc_barrier_decay_Icc (φ' := H₁') hH₁_cont
        (fun τ hτ ↦ (hH₁'_d τ hτ.1).mono (Set.Ici_subset_Ici.mpr hτ.1))
        (fun τ hτ ↦ hH₁'_ge τ (Set.Ico_subset_Icc_self hτ)) hs
      exact lt_of_lt_of_le (mul_pos hinit_top (Real.exp_pos _)) hcmp
    have hhι_nonneg : ∀ s ∈ Set.Icc 0 t₁,
        0 ≤ iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega
          (x s) (u s) (r s) (dHatF s) := fun s hs ↦ by
      have hpos := hH₁_pos s hs
      have hnn : 0 ≤ (ρ / 2) * ‖z s‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      dsimp only [H₁] at hpos; linarith
    let H₂ : ℝ → ℝ := fun s ↦
      ecbfHierarchy f h lam (ι - 1) (x s) - ρTilde * filterLyapunov (ef s) (z s)
    have hH₂_ex : ∀ s : ℝ, 0 ≤ s → ∃ d : ℝ, HasDerivWithinAt H₂ d (Set.Ici 0) s ∧
        (s ∈ Set.Icc 0 t₁ → 0 ≤ d + lam (ι - 1) * H₂ s) := by
      intro s hs
      obtain ⟨d, hd1, hd2⟩ := hasDerivWithinAt_H2_and_ineq lam hι hf hg hp hh hparams hT₂ hw
        hδ hρTilde hlam_prev htraj hfilt hs
      exact ⟨d, hd1, fun hs_icc ↦ (hhι_nonneg s hs_icc).trans hd2⟩
    let H₂' : ℝ → ℝ := fun τ ↦
      if hτ : 0 ≤ τ then (hH₂_ex τ hτ).choose else 0
    have hH₂'_d : ∀ τ : ℝ, (hτ : 0 ≤ τ) → HasDerivWithinAt H₂ (H₂' τ) (Set.Ici 0) τ := by
      intro τ hτ
      have hsub : H₂' τ = (hH₂_ex τ hτ).choose := by
        dsimp only [H₂']; split_ifs; rfl
      rw [hsub]
      exact (hH₂_ex τ hτ).choose_spec.1
    have hH₂'_ge : ∀ τ ∈ Set.Icc 0 t₁, 0 ≤ H₂' τ + lam (ι - 1) * H₂ τ := by
      intro τ hτ
      have hsub : H₂' τ = (hH₂_ex τ hτ.1).choose := by
        dsimp only [H₂']; split_ifs with hc
        · rfl
        · exact (hc hτ.1).elim
      rw [hsub]
      exact (hH₂_ex τ hτ.1).choose_spec.2 hτ
    have hH₂_cont : ContinuousOn H₂ (Set.Icc 0 t₁) :=
      fun s hs ↦ ((hH₂'_d s hs.1).continuousWithinAt).mono Set.Icc_subset_Ici_self
    have hH₂_pos : ∀ s ∈ Set.Icc 0 t₁, 0 < H₂ s := fun s hs ↦ by
      have hcmp := sc_barrier_decay_Icc (φ' := H₂') hH₂_cont
        (fun τ hτ ↦ (hH₂'_d τ hτ.1).mono (Set.Ici_subset_Ici.mpr hτ.1))
        (fun τ hτ ↦ hH₂'_ge τ (Set.Ico_subset_Icc_self hτ)) hs
      exact lt_of_lt_of_le (mul_pos hinit_prev (Real.exp_pos _)) hcmp
    have hh_prev_pos : ∀ s ∈ Set.Icc 0 t₁, 0 < ecbfHierarchy f h lam (ι - 1) (x s) := by
      intro s hs
      have hpos := hH₂_pos s hs
      have hnn : 0 ≤ ρTilde * filterLyapunov (ef s) (z s) :=
        mul_nonneg hρTilde.le (add_nonneg (by positivity) (by positivity))
      dsimp only [H₂] at hpos; linarith
    have hdown : ∀ k : ℕ, k ≤ ι - 1 →
        ∀ s ∈ Set.Icc 0 t₁, 0 < ecbfHierarchy f h lam (ι - 1 - k) (x s) := by
      intro k
      induction k with
      | zero =>
        intro _ s hs
        simpa only [Nat.sub_zero] using hh_prev_pos s hs
      | succ k ih =>
        intro hk s hs
        let j := ι - 1 - (k + 1)
        have hj_succ : j + 1 = ι - 1 - k := by omega
        have hj_lt : j + 1 < ι := by omega
        have ih_nonneg : ∀ τ ∈ Set.Icc 0 t₁, 0 ≤ ecbfHierarchy f h lam (j + 1) (x τ) :=
          fun τ hτ ↦ hj_succ ▸ (ih (by omega) τ hτ).le
        have hj0 : 0 < ecbfHierarchy f h lam j (x 0) := hinit_low j hj_lt
        have hfj : ContDiff ℝ (j : ℕ∞ω) f := hf.of_le (by exact_mod_cast (by omega : j ≤ ι))
        have hhj : ContDiff ℝ ((j + 1 : ℕ) : ℕ∞ω) h :=
          hh.of_le (by exact_mod_cast (by omega : j + 1 ≤ ι + 1))
        have hjd : ∀ τ ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt (fun σ ↦ ecbfHierarchy f h lam j (x σ))
              (ecbfHierarchy f h lam (j + 1) (x τ) - lam j * ecbfHierarchy f h lam j (x τ))
              (Set.Ici 0) τ :=
          fun τ hτ ↦ hasDerivWithinAt_ecbfHierarchy_comp lam hrel hj_lt hfj hhj
            (htraj.1.hasDerivWithinAt_x hτ)
        have hj_cont : ContinuousOn (fun τ ↦ ecbfHierarchy f h lam j (x τ)) (Set.Icc 0 t₁) :=
          fun τ hτ ↦ ((hjd τ hτ.1).continuousWithinAt).mono Set.Icc_subset_Ici_self
        have hcmp := sc_barrier_decay_Icc hj_cont
          (fun τ hτ ↦ (hjd τ hτ.1).mono (Set.Ici_subset_Ici.mpr hτ.1))
          (fun τ hτ ↦ by linarith [ih_nonneg τ (Set.Ico_subset_Icc_self hτ)]) hs
        exact lt_of_lt_of_le (mul_pos hj0 (Real.exp_pos _)) hcmp
    have hh0_pos := hdown (ι - 1) le_rfl t₁ ⟨ht₁_pos.le, le_rfl⟩
    simp only [Nat.sub_self, ecbfHierarchy_zero] at hh0_pos
    linarith [ht₁_mem.2]
  dsimp only
  intro t ht
  have hpos := hpos_all t ht
  have hsafe : x t ∈ safeSet h := (mem_safeSet_iff h (x t)).mpr hpos.le
  obtain ⟨vCand, hvCand⟩ := (ereal_iSup_affine_nonneg_iff _ _).mp
    (hfeas t (x t) (xHat t) (u t) (r t)
      (iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t)) (dHatF t) ht hsafe
      ⟨one_le_r_of_isIIDOBTrajectory hparams.1.le htraj ht,
        r_le_varpiR hparams hf1 hg hp hw hδ htraj ht⟩
      (norm_iidobEstDisturbance_le hparams hf1 hg hp hw hδ htraj ht)
      (norm_filteredDisturbance_le hparams hT₁ hT₂ hf1 hg hp hw hδ htraj hfilt ht)
      (norm_filteringError_le_varpiF hparams hT₁ hT₂ hf1 hg hp hw hδ htraj hfilt ht))
  exact ⟨hpos, hsafe, ⟨vCand, (mem_iidobCBFInputSet_iff _ _ _).mpr hvCand⟩⟩

end SafeControllerTheorem

/-! ### 2. Closed-Form Convex IIDOB-CBF-QP Safe Controller -/

section CBFQuadraticProgram

/-- Closed-form minimum-norm projection onto the affine half-space `iidobCBFInputSet ψ₀ ψ₁`:
$v = v_{\mathrm{nom}}$ if $\psi_0 + \langle \psi_1, v_{\mathrm{nom}} \rangle \ge 0$, and
$v = v_{\mathrm{nom}} - \frac{\psi_0 + \langle \psi_1, v_{\mathrm{nom}} \rangle}{\|\psi_1\|^2}
\psi_1$ otherwise. -/
def iidobCBFQPControl {m : ℕ} (vNom : EuclideanSpace ℝ (Fin m)) (ψ₀ : ℝ)
    (ψ₁ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  if 0 ≤ ψ₀ + ⟪ψ₁, vNom⟫ then vNom
  else vNom - ((ψ₀ + ⟪ψ₁, vNom⟫) / ‖ψ₁‖ ^ 2) • ψ₁

/-- Definitional unfolding of `iidobCBFQPControl`. -/
theorem iidobCBFQPControl_def {m : ℕ} (vNom : EuclideanSpace ℝ (Fin m)) (ψ₀ : ℝ)
    (ψ₁ : EuclideanSpace ℝ (Fin m)) :
    iidobCBFQPControl vNom ψ₀ ψ₁ =
      if 0 ≤ ψ₀ + ⟪ψ₁, vNom⟫ then vNom
      else vNom - ((ψ₀ + ⟪ψ₁, vNom⟫) / ‖ψ₁‖ ^ 2) • ψ₁ := rfl

/-- Convexity of the admissible safe-control half-space `iidobCBFInputSet ψ₀ ψ₁`. -/
theorem convex_iidobCBFInputSet {m : ℕ} (ψ₀ : ℝ) (ψ₁ : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (iidobCBFInputSet ψ₀ ψ₁) := by
  have hlin : IsLinearMap ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦ ⟪ψ₁, v⟫) :=
    ⟨fun x y ↦ inner_add_right ψ₁ x y, fun c x ↦ inner_smul_right ψ₁ x c⟩
  have heq : iidobCBFInputSet ψ₀ ψ₁ = {v : EuclideanSpace ℝ (Fin m) | -ψ₀ ≤ ⟪ψ₁, v⟫} := by
    ext v
    rw [mem_iidobCBFInputSet_iff]
    change 0 ≤ ψ₀ + ⟪ψ₁, v⟫ ↔ -ψ₀ ≤ ⟪ψ₁, v⟫
    constructor <;> intro h <;> linarith
  rw [heq]
  exact convex_halfSpace_ge hlin (-ψ₀)

/-- Closedness of the admissible safe-control half-space `iidobCBFInputSet ψ₀ ψ₁`. -/
theorem isClosed_iidobCBFInputSet {m : ℕ} (ψ₀ : ℝ) (ψ₁ : EuclideanSpace ℝ (Fin m)) :
    IsClosed (iidobCBFInputSet ψ₀ ψ₁) := by
  rw [iidobCBFInputSet_def]
  exact isClosed_le continuous_const
    (continuous_const.add ((innerSL ℝ ψ₁).continuous))

/-- Feasibility of the closed-form QP solution: whenever `sup_v (ψ₀ + ⟨ψ₁, v⟩) ≥ 0` (in `EReal`),
`iidobCBFQPControl vNom ψ₀ ψ₁ ∈ iidobCBFInputSet ψ₀ ψ₁` (and when `ψ₀ + ⟨ψ₁, vNom⟩ < 0`,
necessarily `ψ₁ ≠ 0` so no division by zero occurs). -/
theorem iidobCBFQPControl_mem_inputSet {m : ℕ} (vNom : EuclideanSpace ℝ (Fin m))
    (ψ₀ : ℝ) (ψ₁ : EuclideanSpace ℝ (Fin m))
    (hfeas : (0 : EReal) ≤ ⨆ v : EuclideanSpace ℝ (Fin m), ((ψ₀ + ⟪ψ₁, v⟫ : ℝ) : EReal)) :
    iidobCBFQPControl vNom ψ₀ ψ₁ ∈ iidobCBFInputSet ψ₀ ψ₁ := by
  obtain ⟨vEx, hvEx⟩ := (ereal_iSup_affine_nonneg_iff ψ₀ ψ₁).mp hfeas
  rw [mem_iidobCBFInputSet_iff, iidobCBFQPControl_def]
  split_ifs with hnom
  · exact hnom
  · have hψ₁_ne : ψ₁ ≠ 0 := by
      intro hzero
      subst hzero
      simp only [inner_zero_left, add_zero] at hvEx hnom
      exact hnom hvEx
    have hnorm_pos : 0 < ‖ψ₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ₁_ne)
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm_pos.ne']
    linarith

/-- Global optimality of `iidobCBFQPControl`: for every `v ∈ iidobCBFInputSet ψ₀ ψ₁`,
`‖iidobCBFQPControl vNom ψ₀ ψ₁ - vNom‖ ^ 2 ≤ ‖v - vNom‖ ^ 2`. -/
theorem norm_sub_iidobCBFQPControl_sq_le {m : ℕ} (vNom : EuclideanSpace ℝ (Fin m))
    (ψ₀ : ℝ) (ψ₁ : EuclideanSpace ℝ (Fin m))
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ iidobCBFInputSet ψ₀ ψ₁) :
    ‖iidobCBFQPControl vNom ψ₀ ψ₁ - vNom‖ ^ 2 ≤ ‖v - vNom‖ ^ 2 := by
  rw [mem_iidobCBFInputSet_iff] at hv
  rw [iidobCBFQPControl_def]
  split_ifs with hnom
  · simp
  · have hψ₁_ne : ψ₁ ≠ 0 := by
      intro hzero
      subst hzero
      simp only [inner_zero_left, add_zero] at hv hnom
      exact hnom hv
    have hnorm_pos : 0 < ‖ψ₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ₁_ne)
    let vStar := vNom - ((ψ₀ + ⟪ψ₁, vNom⟫) / ‖ψ₁‖ ^ 2) • ψ₁
    have hsplit : v - vNom = (v - vStar) + (vStar - vNom) := by abel
    have hvStar_diff : vStar - vNom = -(((ψ₀ + ⟪ψ₁, vNom⟫) / ‖ψ₁‖ ^ 2) • ψ₁) := by
      dsimp only [vStar]; abel
    have hproj_ge : 0 ≤ ⟪v - vStar, vStar - vNom⟫ := by
      rw [hvStar_diff, inner_neg_right, inner_smul_right]
      have hc_nonneg : 0 ≤ -((ψ₀ + ⟪ψ₁, vNom⟫) / ‖ψ₁‖ ^ 2) :=
        neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hnorm_pos.le)
      have hvStar_eq : ψ₀ + ⟪ψ₁, vStar⟫ = 0 := by
        dsimp only [vStar]
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ hnorm_pos.ne']
        ring
      have hinner_ge : 0 ≤ ⟪v - vStar, ψ₁⟫ := by
        rw [real_inner_comm, inner_sub_right]
        linarith [hv, hvStar_eq]
      calc -(((ψ₀ + ⟪ψ₁, vNom⟫) / ‖ψ₁‖ ^ 2) * ⟪v - vStar, ψ₁⟫)
          = (-((ψ₀ + ⟪ψ₁, vNom⟫) / ‖ψ₁‖ ^ 2)) * ⟪v - vStar, ψ₁⟫ := by ring
        _ ≥ 0 := mul_nonneg hc_nonneg hinner_ge
    rw [hsplit, norm_add_sq_real]
    change ‖vStar - vNom‖ ^ 2 ≤ ‖v - vStar‖ ^ 2 + 2 * ⟪v - vStar, vStar - vNom⟫ + ‖vStar - vNom‖ ^ 2
    linarith [sq_nonneg ‖v - vStar‖]

/-- Uniqueness of the global minimizer of `‖v - vNom‖ ^ 2` over `iidobCBFInputSet ψ₀ ψ₁`. -/
theorem eq_iidobCBFQPControl_of_norm_sub_le {m : ℕ} (vNom : EuclideanSpace ℝ (Fin m))
    (ψ₀ : ℝ) (ψ₁ : EuclideanSpace ℝ (Fin m))
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ iidobCBFInputSet ψ₀ ψ₁)
    (hmin : ‖v - vNom‖ ^ 2 ≤ ‖iidobCBFQPControl vNom ψ₀ ψ₁ - vNom‖ ^ 2) :
    v = iidobCBFQPControl vNom ψ₀ ψ₁ := by
  rw [mem_iidobCBFInputSet_iff] at hv
  rw [iidobCBFQPControl_def]
  rw [iidobCBFQPControl_def] at hmin
  split_ifs at hmin ⊢ with hnom
  · rw [sub_self, norm_zero, zero_pow two_ne_zero] at hmin
    have hsq0 : ‖v - vNom‖ ^ 2 = 0 := le_antisymm hmin (sq_nonneg _)
    have hnorm0 : ‖v - vNom‖ = 0 := sq_eq_zero_iff.mp hsq0
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · have hψ₁_ne : ψ₁ ≠ 0 := by
      intro hzero
      subst hzero
      simp only [inner_zero_left, add_zero] at hv hnom
      exact hnom hv
    have hnorm_pos : 0 < ‖ψ₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ₁_ne)
    let vStar := vNom - ((ψ₀ + ⟪ψ₁, vNom⟫) / ‖ψ₁‖ ^ 2) • ψ₁
    have hsplit : v - vNom = (v - vStar) + (vStar - vNom) := by abel
    have hvStar_diff : vStar - vNom = -(((ψ₀ + ⟪ψ₁, vNom⟫) / ‖ψ₁‖ ^ 2) • ψ₁) := by
      dsimp only [vStar]; abel
    have hvStar_eq : ψ₀ + ⟪ψ₁, vStar⟫ = 0 := by
      dsimp only [vStar]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hnorm_pos.ne']
      ring
    have hproj_ge : 0 ≤ ⟪v - vStar, vStar - vNom⟫ := by
      rw [hvStar_diff, inner_neg_right, inner_smul_right]
      have hc_nonneg : 0 ≤ -((ψ₀ + ⟪ψ₁, vNom⟫) / ‖ψ₁‖ ^ 2) :=
        neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hnorm_pos.le)
      have hinner_ge : 0 ≤ ⟪v - vStar, ψ₁⟫ := by
        rw [real_inner_comm, inner_sub_right]
        linarith [hv, hvStar_eq]
      calc -(((ψ₀ + ⟪ψ₁, vNom⟫) / ‖ψ₁‖ ^ 2) * ⟪v - vStar, ψ₁⟫)
          = (-((ψ₀ + ⟪ψ₁, vNom⟫) / ‖ψ₁‖ ^ 2)) * ⟪v - vStar, ψ₁⟫ := by ring
        _ ≥ 0 := mul_nonneg hc_nonneg hinner_ge
    rw [hsplit, norm_add_sq_real] at hmin
    have hsq_le : ‖v - vStar‖ ^ 2 ≤ 0 := by
      change ‖v - vStar‖ ^ 2 + 2 * ⟪v - vStar, vStar - vNom⟫ + ‖vStar - vNom‖ ^ 2 ≤
        ‖vStar - vNom‖ ^ 2 at hmin
      linarith [sq_nonneg ‖v - vStar‖]
    have hsq0 : ‖v - vStar‖ ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Closed-form `max` representation of `iidobCBFQPControl`:
$v = v_{\mathrm{nom}} + \frac{\max(0, -(\psi_0 + \langle \psi_1, v_{\mathrm{nom}} \rangle))}
{\|\psi_1\|^2} \psi_1$. -/
theorem iidobCBFQPControl_eq_add_max {m : ℕ} (vNom : EuclideanSpace ℝ (Fin m))
    (ψ₀ : ℝ) (ψ₁ : EuclideanSpace ℝ (Fin m)) :
    iidobCBFQPControl vNom ψ₀ ψ₁ =
      vNom + (max 0 (-(ψ₀ + ⟪ψ₁, vNom⟫)) / ‖ψ₁‖ ^ 2) • ψ₁ := by
  rw [iidobCBFQPControl_def]
  split_ifs with hnom
  · have hmax : max 0 (-(ψ₀ + ⟪ψ₁, vNom⟫)) = 0 := max_eq_left (by linarith)
    rw [hmax, zero_div, zero_smul, add_zero]
  · have hmax : max 0 (-(ψ₀ + ⟪ψ₁, vNom⟫)) = -(ψ₀ + ⟪ψ₁, vNom⟫) := max_eq_right (by linarith)
    rw [hmax, neg_div, neg_smul, sub_eq_add_neg]

/-- Continuity of `(vNom, ψ₀, ψ₁) ↦ iidobCBFQPControl vNom ψ₀ ψ₁` on the open locus
`{p | p.2.2 ≠ 0}`. -/
theorem continuousOn_iidobCBFQPControl {m : ℕ} :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
        iidobCBFQPControl p.1 p.2.1 p.2.2)
      {p | p.2.2 ≠ 0} := by
  have hcont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
        p.1 + (max 0 (-(p.2.1 + ⟪p.2.2, p.1⟫)) / ‖p.2.2‖ ^ 2) • p.2.2)
      {p | p.2.2 ≠ 0} := by
    have h_aff : Continuous (fun p : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
        -(p.2.1 + ⟪p.2.2, p.1⟫)) :=
      ((continuous_fst.comp continuous_snd).add
        ((continuous_snd.comp continuous_snd).inner continuous_fst)).neg
    have h_max : Continuous (fun p : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
        max 0 (-(p.2.1 + ⟪p.2.2, p.1⟫))) :=
      continuous_const.max h_aff
    have h_den : Continuous (fun p : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
        ‖p.2.2‖ ^ 2) :=
      (continuous_snd.comp continuous_snd).norm.pow 2
    have h_div : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
          max 0 (-(p.2.1 + ⟪p.2.2, p.1⟫)) / ‖p.2.2‖ ^ 2)
        {p | p.2.2 ≠ 0} :=
      h_max.continuousOn.div h_den.continuousOn fun p hp ↦
        pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
    exact continuousOn_fst.add (h_div.smul (continuous_snd.comp continuous_snd).continuousOn)
  refine hcont.congr fun p _ ↦ ?_
  exact iidobCBFQPControl_eq_add_max p.1 p.2.1 p.2.2

/-- Local Lipschitz continuity of `(vNom, ψ₀, ψ₁) ↦ iidobCBFQPControl vNom ψ₀ ψ₁` on the open
non-degenerate control-authority locus `{p | p.2.2 ≠ 0}`. -/
theorem locallyLipschitzOn_iidobCBFQPControl {m : ℕ} :
    LocallyLipschitzOn
      {p : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) | p.2.2 ≠ 0}
      (fun p ↦ iidobCBFQPControl p.1 p.2.1 p.2.2) := by
  let P := EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m)
  let S : Set P := {p | p.2.2 ≠ 0}
  have hS_open : IsOpen S := isOpen_ne.preimage (continuous_snd.comp continuous_snd)
  have hq22_cd : ContDiff ℝ (1 : ℕ∞ω) (fun p : P ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  have hq1_cd : ContDiff ℝ (1 : ℕ∞ω) (fun p : P ↦ p.1) := contDiff_fst
  have haff_cd : ContDiff ℝ 1 (fun p : P ↦ -(p.2.1 + ⟪p.2.2, p.1⟫)) :=
    ((contDiff_fst.comp contDiff_snd).add (hq22_cd.inner ℝ hq1_cd)).neg
  have haff_lip : LocallyLipschitz (fun p : P ↦ -(p.2.1 + ⟪p.2.2, p.1⟫)) :=
    haff_cd.locallyLipschitz
  have hmax_lip : LocallyLipschitz (fun p : P ↦ max 0 (-(p.2.1 + ⟪p.2.2, p.1⟫))) :=
    (LocallyLipschitz.const 0).max haff_lip
  have hden_cd : ContDiff ℝ 1 (fun p : P ↦ ‖p.2.2‖ ^ 2) :=
    contDiff_euclidean_norm_sq hq22_cd
  have hinv_cd : ContDiffOn ℝ 1 (fun p : P ↦ (‖p.2.2‖ ^ 2)⁻¹) S :=
    hden_cd.contDiffOn.inv fun p hp ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have hinv_lip : LocallyLipschitzOn S (fun p : P ↦ (‖p.2.2‖ ^ 2)⁻¹) := by
    intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open p hp
    have hball_lip : LocallyLipschitzOn (Metric.ball p ε) (fun p : P ↦ (‖p.2.2‖ ^ 2)⁻¹) :=
      (hinv_cd.mono hball).locallyLipschitzOn (convex_ball p ε)
    obtain ⟨K, t, ht, hKt⟩ := hball_lip (Metric.mem_ball_self hε)
    rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds p hε),
      ← nhdsWithin_eq_nhds.mpr (hS_open.mem_nhds hp)] at ht
    exact ⟨K, t, ht, hKt⟩
  have hmax_lip_S : LocallyLipschitzOn S (fun p : P ↦ max 0 (-(p.2.1 + ⟪p.2.2, p.1⟫))) :=
    hmax_lip.locallyLipschitzOn
  have hq_lip : LocallyLipschitzOn S
      (fun p : P ↦ max 0 (-(p.2.1 + ⟪p.2.2, p.1⟫)) / ‖p.2.2‖ ^ 2) := by
    intro p hp
    obtain ⟨Kf, t, ht, hKf⟩ := hmax_lip_S hp
    obtain ⟨Kg, u, hu, hKg⟩ := hinv_lip hp
    have hf_cont : ContinuousAt (fun q : P ↦ max 0 (-(q.2.1 + ⟪q.2.2, q.1⟫))) p :=
      hmax_lip.continuous.continuousAt
    have hg_cont : ContinuousAt (fun q : P ↦ (‖q.2.2‖ ^ 2)⁻¹) p :=
      (hinv_cd.continuousOn.continuousAt (hS_open.mem_nhds hp))
    obtain ⟨Rf, hRf, hbf⟩ := Metric.continuousAt_iff.mp hf_cont 1 zero_lt_one
    obtain ⟨Rg, hRg, hbg⟩ := Metric.continuousAt_iff.mp hg_cont 1 zero_lt_one
    let Mf := ‖max 0 (-(p.2.1 + ⟪p.2.2, p.1⟫))‖ + 1
    let Mg := ‖(‖p.2.2‖ ^ 2)⁻¹‖ + 1
    let v := t ∩ u ∩ Metric.ball p (min Rf Rg)
    have hv : v ∈ 𝓝[S] p :=
      Filter.inter_mem (Filter.inter_mem ht hu)
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds p (lt_min hRf hRg)))
    have hMf_nn : 0 ≤ Mf := by positivity
    have hMg_nn : 0 ≤ Mg := by positivity
    refine ⟨⟨Mf * Kg + Mg * Kf, by positivity⟩, v, hv,
        LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    have hq₁_f : ‖max 0 (-(q₁.2.1 + ⟪q₁.2.2, q₁.1⟫))‖ ≤ Mf := by
      have hs := norm_sub_norm_le (max 0 (-(q₁.2.1 + ⟪q₁.2.2, q₁.1⟫)))
        (max 0 (-(p.2.1 + ⟪p.2.2, p.1⟫)))
      have hdist := hbf (hq₁.2.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at hdist
      have hle := le_trans (le_abs_self _) hdist.le
      change ‖max 0 (-(q₁.2.1 + ⟪q₁.2.2, q₁.1⟫))‖ - ‖max 0 (-(p.2.1 + ⟪p.2.2, p.1⟫))‖ ≤
        |max 0 (-(q₁.2.1 + ⟪q₁.2.2, q₁.1⟫)) - max 0 (-(p.2.1 + ⟪p.2.2, p.1⟫))| at hs
      linarith [hs, hle]
    have hq₂_g : ‖(‖q₂.2.2‖ ^ 2)⁻¹‖ ≤ Mg := by
      have hs := norm_sub_norm_le (‖q₂.2.2‖ ^ 2)⁻¹ (‖p.2.2‖ ^ 2)⁻¹
      have hdist := hbg (hq₂.2.trans_le (min_le_right _ _))
      rw [Real.dist_eq] at hdist
      have hle : |(‖q₂.2.2‖ ^ 2)⁻¹ - (‖p.2.2‖ ^ 2)⁻¹| < 1 := hdist
      have h1 : ‖(‖q₂.2.2‖ ^ 2)⁻¹‖ - ‖(‖p.2.2‖ ^ 2)⁻¹‖ ≤ |(‖q₂.2.2‖ ^ 2)⁻¹ - (‖p.2.2‖ ^ 2)⁻¹| :=
        hs
      linarith [h1, hle]
    let F : P → ℝ := fun q ↦ max 0 (-(q.2.1 + ⟪q.2.2, q.1⟫))
    let G : P → ℝ := fun q ↦ (‖q.2.2‖ ^ 2)⁻¹
    change dist (F q₁ * G q₁) (F q₂ * G q₂) ≤ _
    rw [Real.dist_eq]
    have hid : F q₁ * G q₁ - F q₂ * G q₂ = F q₁ * (G q₁ - G q₂) + (F q₁ - F q₂) * G q₂ := by ring
    rw [hid]
    have hq₁_u : q₁ ∈ u := hq₁.left.right
    have hq₂_u : q₂ ∈ u := hq₂.left.right
    have hq₁_t : q₁ ∈ t := hq₁.left.left
    have hq₂_t : q₂ ∈ t := hq₂.left.left
    have hdG : |G q₁ - G q₂| ≤ Kg * dist q₁ q₂ := by
      rw [← Real.dist_eq]; exact hKg.dist_le_mul (x := q₁) (y := q₂) hq₁_u hq₂_u
    have hdF : |F q₁ - F q₂| ≤ Kf * dist q₁ q₂ := by
      rw [← Real.dist_eq]; exact hKf.dist_le_mul (x := q₁) (y := q₂) hq₁_t hq₂_t
    calc |F q₁ * (G q₁ - G q₂) + (F q₁ - F q₂) * G q₂|
        ≤ |F q₁ * (G q₁ - G q₂)| + |(F q₁ - F q₂) * G q₂| := abs_add_le _ _
      _ = |F q₁| * |G q₁ - G q₂| + |F q₁ - F q₂| * |G q₂| := by rw [abs_mul, abs_mul]
      _ ≤ Mf * (Kg * dist q₁ q₂) + (Kf * dist q₁ q₂) * Mg :=
          add_le_add (mul_le_mul hq₁_f hdG (abs_nonneg _) hMf_nn)
            (mul_le_mul hdF hq₂_g (abs_nonneg _) (by positivity))
      _ = (Mf * Kg + Mg * Kf : ℝ) * dist q₁ q₂ := by ring
  intro p hp
  obtain ⟨Kq, tq, htq, hKtq⟩ := hq_lip hp
  have hp2_lip : LipschitzWith 1 (fun q : P ↦ q.2.2) :=
    LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
      rw [NNReal.coe_one, one_mul]
      exact (le_max_right _ _).trans (le_max_right _ _)
  have hp1_lip : LipschitzWith 1 (fun q : P ↦ q.1) :=
    LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
      rw [NNReal.coe_one, one_mul]
      exact le_max_left _ _
  obtain ⟨M, R, hR, hMR⟩ : ∃ M R : ℝ, 0 < R ∧
      ∀ q ∈ Metric.ball p R,
        ‖max 0 (-(q.2.1 + ⟪q.2.2, q.1⟫)) / ‖q.2.2‖ ^ 2‖ ≤ M ∧ ‖q.2.2‖ ≤ M := by
    have hcont_q : ContinuousWithinAt
        (fun q : P ↦ max 0 (-(q.2.1 + ⟪q.2.2, q.1⟫)) / ‖q.2.2‖ ^ 2) S p :=
      hq_lip.continuousOn p hp
    have hcont_at : ContinuousAt
        (fun q : P ↦ max 0 (-(q.2.1 + ⟪q.2.2, q.1⟫)) / ‖q.2.2‖ ^ 2) p :=
      hcont_q.continuousAt (hS_open.mem_nhds hp)
    obtain ⟨R₁, hR₁, hbd1⟩ := Metric.continuousAt_iff.mp hcont_at 1 zero_lt_one
    let c₀ := ‖max 0 (-(p.2.1 + ⟪p.2.2, p.1⟫)) / ‖p.2.2‖ ^ 2‖
    refine ⟨max (c₀ + 1) (‖p.2.2‖ + min R₁ 1), min R₁ 1, lt_min hR₁ zero_lt_one, fun q hq ↦ ?_⟩
    have hq1 : dist q p < R₁ := hq.trans_le (min_le_left _ _)
    have hdq : ‖max 0 (-(q.2.1 + ⟪q.2.2, q.1⟫)) / ‖q.2.2‖ ^ 2‖ ≤ c₀ + 1 := by
      have hsub : ‖max 0 (-(q.2.1 + ⟪q.2.2, q.1⟫)) / ‖q.2.2‖ ^ 2‖ - c₀ ≤
          dist (max 0 (-(q.2.1 + ⟪q.2.2, q.1⟫)) / ‖q.2.2‖ ^ 2)
            (max 0 (-(p.2.1 + ⟪p.2.2, p.1⟫)) / ‖p.2.2‖ ^ 2) := by
        rw [Real.dist_eq]
        exact norm_sub_norm_le _ _
      linarith [hbd1 hq1]
    have hd2 : ‖q.2.2‖ ≤ ‖p.2.2‖ + min R₁ 1 := by
      have hsub := norm_sub_norm_le q.2.2 p.2.2
      have hdist : ‖q.2.2 - p.2.2‖ ≤ dist q p := by
        rw [← dist_eq_norm]
        exact (hp2_lip.dist_le_mul q p).trans (by simp)
      have hball : dist q p < min R₁ 1 := hq
      linarith [hsub, hdist, hball]
    exact ⟨hdq.trans (le_max_left _ _), hd2.trans (le_max_right _ _)⟩
  let u := tq ∩ S ∩ Metric.ball p R
  have hu : u ∈ 𝓝[S] p :=
    Filter.inter_mem (Filter.inter_mem htq self_mem_nhdsWithin)
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds p hR))
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hMR p (Metric.mem_ball_self hR)).1
  let K : NNReal := ⟨1 + M * (Kq : ℝ) + M, by positivity⟩
  refine ⟨K, u, hu, LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  rw [iidobCBFQPControl_eq_add_max q₁.1 q₁.2.1 q₁.2.2,
    iidobCBFQPControl_eq_add_max q₂.1 q₂.2.1 q₂.2.2]
  let c : P → ℝ := fun q ↦ max 0 (-(q.2.1 + ⟪q.2.2, q.1⟫)) / ‖q.2.2‖ ^ 2
  have hdiff_split :
      (q₁.1 + c q₁ • q₁.2.2) - (q₂.1 + c q₂ • q₂.2.2) =
        (q₁.1 - q₂.1) + ((c q₁ - c q₂) • q₁.2.2 + c q₂ • (q₁.2.2 - q₂.2.2)) := by
    rw [sub_smul, smul_sub]
    abel
  rw [dist_eq_norm, hdiff_split]
  have h1 : ‖q₁.1 - q₂.1‖ ≤ 1 * dist q₁ q₂ := by
    rw [one_mul, ← dist_eq_norm]
    exact (hp1_lip.dist_le_mul q₁ q₂).trans (by simp)
  have h2 : ‖(c q₁ - c q₂) • q₁.2.2‖ ≤ (M * Kq) * dist q₁ q₂ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm, ← Real.dist_eq]
    have hq₁_tq : q₁ ∈ tq := hq₁.left.left
    have hq₂_tq : q₂ ∈ tq := hq₂.left.left
    have hcq : dist (c q₁) (c q₂) ≤ Kq * dist q₁ q₂ :=
      hKtq.dist_le_mul (x := q₁) (y := q₂) hq₁_tq hq₂_tq
    have hbd_q1 : ‖q₁.2.2‖ ≤ M := (hMR q₁ hq₁.2).2
    calc ‖q₁.2.2‖ * dist (c q₁) (c q₂) ≤ M * (Kq * dist q₁ q₂) :=
          mul_le_mul hbd_q1 hcq dist_nonneg hM_nn
      _ = (M * Kq) * dist q₁ q₂ := by ring
  have h3 : ‖c q₂ • (q₁.2.2 - q₂.2.2)‖ ≤ M * dist q₁ q₂ := by
    rw [norm_smul]
    have hbd_c : ‖c q₂‖ ≤ M := (hMR q₂ hq₂.2).1
    have hdist2 : ‖q₁.2.2 - q₂.2.2‖ ≤ dist q₁ q₂ := by
      rw [← dist_eq_norm]
      exact (hp2_lip.dist_le_mul q₁ q₂).trans (by simp)
    exact mul_le_mul hbd_c hdist2 (norm_nonneg _) hM_nn
  have htri2 := norm_add_le ((c q₁ - c q₂) • q₁.2.2) (c q₂ • (q₁.2.2 - q₂.2.2))
  have hK_eq : (K : ℝ) = 1 + M * (Kq : ℝ) + M := rfl
  rw [hK_eq]
  calc ‖(q₁.1 - q₂.1) + ((c q₁ - c q₂) • q₁.2.2 + c q₂ • (q₁.2.2 - q₂.2.2))‖
      ≤ ‖q₁.1 - q₂.1‖ + ‖(c q₁ - c q₂) • q₁.2.2 + c q₂ • (q₁.2.2 - q₂.2.2)‖ := norm_add_le _ _
    _ ≤ ‖q₁.1 - q₂.1‖ + (‖(c q₁ - c q₂) • q₁.2.2‖ + ‖c q₂ • (q₁.2.2 - q₂.2.2)‖) :=
        add_le_add le_rfl htri2
    _ ≤ 1 * dist q₁ q₂ + (M * Kq * dist q₁ q₂ + M * dist q₁ q₂) :=
        add_le_add h1 (add_le_add h2 h3)
    _ = (1 + M * (Kq : ℝ) + M) * dist q₁ q₂ := by ring

/-- Safe-set forward invariance for the closed-loop system driven by the closed-form IIDOB-CBF-QP
auxiliary input `v(t) = iidobCBFQPControl (vNom t) ψ₀(t) ψ₁(t)`. -/
theorem safeSet_forward_invariant_of_iidobCBFQP {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (lam : ℕ → ℝ) {ι : ℕ}
    {c η k₁ k₂ θ γ T₁ T₂ ω₀ ω₁ ρ ρTilde : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hf : ContDiff ℝ (ι : ℕ∞ω) f) (hg : ContDiff ℝ 1 g)
    (hp : ContDiff ℝ 2 p) (hh : ContDiff ℝ ((ι + 1 : ℕ) : ℕ∞ω) h)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    (hι : 1 ≤ ι) (hrel : HasUniformLowerRelDeg f g p h ι)
    (hT₁ : 0 < T₁) (hT₂ : 1 / (4 * iidobKappa γ c θ n) < T₂)
    (hρ : 0 < ρ) (hρTilde : 0 < ρTilde)
    (hlam_top : lam ι < 2 * iidobKappa γ c θ n)
    (hlam_prev : lam (ι - 1) < iidobZeta T₁ T₂ (iidobKappa γ c θ n))
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u vNom : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    {dHatF : ℝ → EuclideanSpace ℝ (Fin n)}
    (htraj :
      let ψ := iidobPsi f g p η γ
      let κ := iidobKappa γ c θ n
      let obsOmega := iidobOmega η ω₀ ω₁ l
      let ζ := iidobZeta T₁ T₂ κ
      let v : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦
        iidobCBFQPControl (vNom t)
          (iidobCBFPsi0 f g p h δ lam ι c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega
            (x t) (xHat t) (u t) (r t) (iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t))
            (dHatF t))
          (iidobCBFPsi1 f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t))
      IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    (hfilt : IsIIDOBFilterTrajectory T₁ T₂ (iidobPsi f g p η γ) x xHat u ξ r dHatF)
    (hinit_low : ∀ i, i + 1 < ι → 0 < ecbfHierarchy f h lam i (x 0))
    (hinit_prev :
      let ψ := iidobPsi f g p η γ
      let ef0 := filteringError (dHatF 0) (iidobEstDisturbance ψ (ξ 0) (x 0) (xHat 0) (u 0))
      let z0 := scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
        (totalDisturbance p w (x 0) 0) (r 0)
      0 < ecbfHierarchy f h lam (ι - 1) (x 0) - ρTilde * filterLyapunov ef0 z0)
    (hinit_top :
      let ψ := iidobPsi f g p η γ
      let κ := iidobKappa γ c θ n
      let obsOmega := iidobOmega η ω₀ ω₁ l
      let ζ := iidobZeta T₁ T₂ κ
      let z0 := scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
        (totalDisturbance p w (x 0) 0) (r 0)
      0 < iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega (x 0) (u 0) (r 0) (dHatF 0) -
        (ρ / 2) * ‖z0‖ ^ 2)
    (hfeas :
      let ψ := iidobPsi f g p η γ
      let κ := iidobKappa γ c θ n
      let obsOmega := iidobOmega η ω₀ ω₁ l
      let χ := iidobChi κ k₁ k₂ θ
      let ζ := iidobZeta T₁ T₂ κ
      let z0 := scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
        (totalDisturbance p w (x 0) 0) (r 0)
      let e0 := stateEstError (x 0) (xHat 0)
      let W0 := iidobLyapunovW z0 e0 (r 0)
      ∀ (t : ℝ) (xt xHatT : EuclideanSpace ℝ (Fin n)) (ut : EuclideanSpace ℝ (Fin m))
        (rt : ℝ) (dHatT dHatFT : EuclideanSpace ℝ (Fin n)),
        0 ≤ t → xt ∈ safeSet h →
        rt ∈ Set.Icc 1 (iidobVarpiR χ obsOmega θ W0 t) →
        ‖dHatT‖ ≤ ‖p xt‖ * ω₀ + iidobVarpiD κ χ obsOmega θ z0 W0 t →
        ‖dHatFT‖ ≤ ‖p xt‖ * ω₀ + iidobVarpiD κ χ obsOmega θ z0 W0 t +
          iidobVarpiF ζ obsOmega z0 t →
        ‖dHatFT - dHatT‖ ≤ iidobVarpiF ζ obsOmega z0 t →
        (0 : EReal) ≤ ⨆ vCand : EuclideanSpace ℝ (Fin m),
          ((iidobCBFPsi0 f g p h δ lam ι c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega
              xt xHatT ut rt dHatT dHatFT +
            ⟪iidobCBFPsi1 f g h lam ι ρTilde ζ obsOmega xt ut rt dHatFT, vCand⟫ : ℝ) : EReal)) :
    ∀ t ≥ 0, 0 < h (x t) ∧ x t ∈ safeSet h := by
  let ψ := iidobPsi f g p η γ
  let hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hι)
  have hmain := safeSet_forward_invariant_of_iidobCBF lam hparams hf hg hp hh hw hδ hι hrel hT₁
    hT₂ hρ hρTilde hlam_top hlam_prev htraj hfilt hinit_low hinit_prev hinit_top hfeas
    (fun t ht hx_safe ↦ by
      refine iidobCBFQPControl_mem_inputSet (vNom t) _ _ ?_
      refine hfeas t (x t) (xHat t) (u t) (r t)
        (iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t)) (dHatF t) ht hx_safe ?_ ?_ ?_ ?_
      · exact ⟨one_le_r_of_isIIDOBTrajectory hparams.1.le htraj ht,
          r_le_varpiR hparams hf1 hg hp hw hδ htraj ht⟩
      · exact norm_iidobEstDisturbance_le hparams hf1 hg hp hw hδ htraj ht
      · exact norm_filteredDisturbance_le hparams hT₁ hT₂ hf1 hg hp hw hδ htraj hfilt ht
      · exact norm_filteringError_le_varpiF hparams hT₁ hT₂ hf1 hg hp hw hδ htraj hfilt ht)
  exact fun t ht ↦ let ⟨h1, h2, _⟩ := hmain t ht; ⟨h1, h2⟩

end CBFQuadraticProgram

end Papers.arxiv_2309_06718
