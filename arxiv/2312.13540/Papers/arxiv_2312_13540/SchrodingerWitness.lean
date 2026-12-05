module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliott Tammaro, Hunter Angle, Edmund
   Mbadu, "Considering a superposition of classical reference frames", arXiv:2312.13540 (v1),
   https://arxiv.org/abs/2312.13540v1, DOI: https://doi.org/10.1063/5.0144924. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13540.Schrodinger

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bounded-Regime Schrödinger Invariance and Non-Vacuous Two-Particle Harmonic Witness

This module complements `Papers.arxiv-2312.13540.Schrodinger` under standard Lean axioms by:

1. Extending $N$-particle Schrödinger invariance (`schrodinger_invariant_of_bounded`) to **every**
   reference-frame wavefunctional `Ψ : ComplexMeasure RigidEuclidean3` (not restricted to compact
   support) whenever the wavefunction and its spatial derivatives up to order $2$ and local time
   derivative satisfy uniform spatial bounds.
2. Constructing an explicit, non-vacuous $N = 2$ distinct-mass interacting quantum witness with
   $m_0 = 1 \ne 2 = m_1$, $\hbar = 1$, non-constant pairwise-distance $E(3)$-invariant potential
   $V(x_0, x_1) = 3 \|x_0 - x_1\|^2$, and center-of-mass plane-wave / relative-Gaussian
   eigenstate
   $\psi(x_0, x_1, t) = \exp\bigl(i (x_0^0 + 2 x_1^0) - \|x_0 - x_1\|^2 - 6 i t\bigr)$,
   verifying that $\psi$ satisfies the Schrödinger equation everywhere and that
   `transformWavefunction Ψ ψ` solves the same Schrödinger equation for every
   `Ψ : ComplexMeasure RigidEuclidean3`, including a genuine non-degenerate two-rotation
   superposition witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_13540

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric
open scoped Real
open scoped TauCeti.LinearIsometryEquivOperatorNorm AffineIsometryEquiv.OperatorNorm
open scoped MeasureTheory.VectorMeasure

/-! ### 1. Bounded-$C^{2,1}$ Schrödinger Invariance for Arbitrary $E(3)$ Wavefunctionals -/

/-- **Bounded-$C^{2,1}$ Schrödinger invariance** for **any**
`Ψ : ComplexMeasure RigidEuclidean3` (without compact-support restrictions) when $\psi$ and its
derivatives up to spatial order $2$ and local time order $1$ satisfy uniform spatial bounds. -/
theorem schrodinger_invariant_of_bounded {N : ℕ}
    (Ψ : ComplexMeasure RigidEuclidean3) {ħ : ℝ} {m : Fin N → ℝ} (hm : ∀ I, m I ≠ 0)
    {V : Config3 N → ℂ} (hV : IsEuclideanInvariantPotential V)
    {ψ : Config3 N → ℝ → ℂ} (x' : Config3 N) (t : ℝ)
    (hψx : ∀ τ, ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z τ))
    (hψt_diff : ∀ z, Differentiable ℝ (fun τ ↦ ψ z τ))
    (hψt_cont : Continuous (fun p : Config3 N × ℝ ↦ deriv (fun τ ↦ ψ p.1 τ) p.2))
    {C₀ C₁ C₂ Ct : ℝ}
    (hbd₀ : ∀ z, ‖ψ z t‖ ≤ C₀)
    (hbd₁ : ∀ z, ‖fderiv ℝ (fun w ↦ ψ w t) z‖ ≤ C₁)
    (hbd₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ (fun w ↦ ψ w t)) z‖ ≤ C₂)
    (hbd_t : ∀ z, ∀ τ ∈ Metric.ball t 1, ‖deriv (fun s ↦ ψ z s) τ‖ ≤ Ct)
    (hSE : ∀ x, SatisfiesSchrodingerOn ħ m V ψ x t) :
    SatisfiesSchrodingerOn ħ m V (transformWavefunction Ψ ψ) x' t := by
  have hint_z : ∀ z : Config3 N, Ψ.Integrable (fun g ↦ ψ (diagEuclideanAction g z) t) :=
    fun z ↦ Integrable.of_bound
      (((hψx t).continuous.comp (continuous_diagEuclideanAction_left z)).aestronglyMeasurable)
      C₀ (Eventually.of_forall fun _ ↦ hbd₀ _)
  have hψt_meas :
      AEStronglyMeasurable (fun g ↦ deriv (fun τ ↦ ψ (diagEuclideanAction g x') τ) t)
        Ψ.variation :=
    (hψt_cont.comp ((continuous_diagEuclideanAction_left x').prodMk
      continuous_const)).aestronglyMeasurable
  exact schrodinger_invariant_of_dominated Ψ hm hV x' t (hψx t)
    (fun I y _ ↦ hint_z (Function.update x' I y))
    (fun I ↦ ⟨C₁, Eventually.of_forall fun _ _ _ ↦ hbd₁ _⟩)
    (fun I ↦ ⟨C₂, Eventually.of_forall fun _ _ _ ↦ hbd₂ _⟩)
    (fun τ _ ↦ (hψx τ).continuous) (hint_z x')
    (fun z τ _ ↦ hψt_diff z τ) hψt_meas
    ⟨Ct, Eventually.of_forall fun _ τ hτ ↦ hbd_t _ τ hτ⟩ hSE

/-! ### 2. Non-Vacuous $N = 2$ Distinct-Mass Interacting Harmonic-Pair Witness -/

/-- Distinct nonvanishing masses $m_0 = 1$, $m_1 = 2$ for the two-particle harmonic-pair system. -/
def harmonicPairMasses : Fin 2 → ℝ := ![1, 2]

/-- Both harmonic-pair particle masses are strictly nonzero. -/
theorem harmonicPairMasses_ne_zero : ∀ I : Fin 2, harmonicPairMasses I ≠ 0 := by
  intro I; fin_cases I <;> norm_num [harmonicPairMasses]

/-- The two harmonic-pair particle masses are distinct (`m₀ ≠ m₁`). -/
theorem harmonicPairMasses_zero_ne_one : harmonicPairMasses 0 ≠ harmonicPairMasses 1 := by
  norm_num [harmonicPairMasses]

/-- Non-constant pairwise-distance $E(3)$-invariant harmonic potential
$V(x_0, x_1) = 3 \|x_0 - x_1\|^2$. -/
def harmonicPairPotential (x : Config3 2) : ℂ :=
  ((3 * ‖x 0 - x 1‖ ^ 2 : ℝ) : ℂ)

theorem harmonicPairPotential_def (x : Config3 2) :
    harmonicPairPotential x = ((3 * ‖x 0 - x 1‖ ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Euclidean invariance of the two-particle harmonic interaction potential `harmonicPairPotential`.
-/
theorem harmonicPairPotential_euclideanInvariant :
    IsEuclideanInvariantPotential harmonicPairPotential := by
  rw [isEuclideanInvariantPotential_def]
  intro g x
  simpa only [harmonicPairPotential_def] using
    (isEuclideanInvariantPotential_def _).mp
      (isEuclideanInvariantPotential_of_pairwiseDistances
        (N := 2) (fun d ↦ ((3 * (d (0, 1)) ^ 2 : ℝ) : ℂ))) g x

private def hpCoord0CLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single 0 1)

private lemma hpCoord0CLM_apply (v : EuclideanSpace ℝ (Fin 3)) :
    hpCoord0CLM v = v.ofLp 0 := by
  simp [hpCoord0CLM, PiLp.inner_apply, EuclideanSpace.single]

private def hpProj (I : Fin 2) : Config3 2 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) I

private def hpMomCLM : Config3 2 →L[ℝ] ℝ :=
  hpCoord0CLM.comp (hpProj 0) + (2 : ℝ) • (hpCoord0CLM.comp (hpProj 1))

private lemma hpMomCLM_apply (x : Config3 2) :
    hpMomCLM x = (x 0).ofLp 0 + 2 * (x 1).ofLp 0 := by
  simp [hpMomCLM, hpProj, hpCoord0CLM_apply]

private def hpRelCLM : Config3 2 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  hpProj 0 - hpProj 1

private lemma hpRelCLM_apply (x : Config3 2) : hpRelCLM x = x 0 - x 1 := by
  rfl

private def hpMomC (x : Config3 2) : ℂ :=
  Complex.I * ((hpMomCLM x : ℝ) : ℂ)

private def hpRelSqC (x : Config3 2) : ℂ :=
  ((⟪hpRelCLM x, hpRelCLM x⟫_ℝ : ℝ) : ℂ)

private def hpSpatialArg (x : Config3 2) : ℂ :=
  hpMomC x - hpRelSqC x

private lemma hpSpatialArg_eq (x : Config3 2) :
    hpSpatialArg x =
      Complex.I * (((x 0).ofLp 0 + 2 * (x 1).ofLp 0 : ℝ) : ℂ) -
        ((‖x 0 - x 1‖ ^ 2 : ℝ) : ℂ) := by
  rw [hpSpatialArg, hpMomC, hpRelSqC, hpMomCLM_apply, hpRelCLM_apply,
    real_inner_self_eq_norm_sq]

/-- Exact two-particle harmonic-pair eigenstate with center-of-mass plane wave:
$\psi(x_0, x_1, t) = \exp\bigl(i (x_0^0 + 2 x_1^0) - \|x_0 - x_1\|^2 - 6 i t\bigr)$. -/
def harmonicPairWavefunction (x : Config3 2) (t : ℝ) : ℂ :=
  Complex.exp (hpSpatialArg x - Complex.I * ((6 * t : ℝ) : ℂ))

theorem harmonicPairWavefunction_eq (x : Config3 2) (t : ℝ) :
    harmonicPairWavefunction x t =
      Complex.exp (Complex.I * (((x 0).ofLp 0 + 2 * (x 1).ofLp 0 : ℝ) : ℂ) -
        ((‖x 0 - x 1‖ ^ 2 : ℝ) : ℂ) - Complex.I * ((6 * t : ℝ) : ℂ)) := by
  rw [harmonicPairWavefunction, hpSpatialArg_eq]

private lemma norm_harmonicPairWavefunction (x : Config3 2) (t : ℝ) :
    ‖harmonicPairWavefunction x t‖ = Real.exp (-(‖x 0 - x 1‖ ^ 2)) := by
  rw [harmonicPairWavefunction_eq, Complex.norm_exp]
  have hre :
      (Complex.I * (((x 0).ofLp 0 + 2 * (x 1).ofLp 0 : ℝ) : ℂ) -
        ((‖x 0 - x 1‖ ^ 2 : ℝ) : ℂ) - Complex.I * ((6 * t : ℝ) : ℂ)).re =
        -(‖x 0 - x 1‖ ^ 2) := by
    simp [-Complex.ofReal_pow]
  rw [hre]

private def hpArgDeriv (z : Config3 2) : Config3 2 →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp hpMomCLM) -
    (2 : ℂ) • (Complex.ofRealCLM.comp ((innerSL ℝ (hpRelCLM z)).comp hpRelCLM))

private lemma hpArgDeriv_apply (z v : Config3 2) :
    hpArgDeriv z v =
      Complex.I * ((hpMomCLM v : ℝ) : ℂ) -
        (2 : ℂ) * ((⟪hpRelCLM z, hpRelCLM v⟫_ℝ : ℝ) : ℂ) := by
  simp [hpArgDeriv, smul_eq_mul]

private def hpHessAt (v : Config3 2) : Config3 2 →L[ℝ] ℂ :=
  -(2 : ℂ) • (Complex.ofRealCLM.comp ((innerSL ℝ (hpRelCLM v)).comp hpRelCLM))

private lemma hpHessAt_apply (v w : Config3 2) :
    hpHessAt v w = -((2 : ℂ) * ((⟪hpRelCLM v, hpRelCLM w⟫_ℝ : ℝ) : ℂ)) := by
  simp [hpHessAt, smul_eq_mul]

private def hpHessCLM : Config3 2 →L[ℝ] (Config3 2 →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := hpHessAt
      map_add' := fun v₁ v₂ ↦ by ext w; simp [hpHessAt_apply, inner_add_left, mul_add]; ring
      map_smul' := fun c v ↦ by
        ext w; simp [hpHessAt_apply, real_inner_smul_left]; ring }
    (2 * ‖hpRelCLM‖ ^ 2) fun v ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      change ‖hpHessAt v w‖ ≤ _
      rw [hpHessAt_apply, norm_neg, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
        Complex.norm_real, Real.norm_eq_abs]
      have hi : |⟪hpRelCLM v, hpRelCLM w⟫_ℝ| ≤ (‖hpRelCLM‖ * ‖v‖) * (‖hpRelCLM‖ * ‖w‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hpRelCLM.le_opNorm v) (hpRelCLM.le_opNorm w) (norm_nonneg _)
            (by positivity))
      calc 2 * |⟪hpRelCLM v, hpRelCLM w⟫_ℝ|
          ≤ 2 * ((‖hpRelCLM‖ * ‖v‖) * (‖hpRelCLM‖ * ‖w‖)) :=
            mul_le_mul_of_nonneg_left hi zero_le_two
        _ = 2 * ‖hpRelCLM‖ ^ 2 * ‖v‖ * ‖w‖ := by ring

private lemma hpHessCLM_apply (v w : Config3 2) :
    hpHessCLM v w = -((2 : ℂ) * ((⟪hpRelCLM v, hpRelCLM w⟫_ℝ : ℝ) : ℂ)) :=
  hpHessAt_apply v w

private lemma hpSpatialArg_hasFDerivAt (z : Config3 2) :
    HasFDerivAt hpSpatialArg (hpArgDeriv z) z := by
  have h1 : HasFDerivAt hpMomC (Complex.I • (Complex.ofRealCLM.comp hpMomCLM)) z := by
    change HasFDerivAt (⇑(Complex.I • (Complex.ofRealCLM.comp hpMomCLM)))
      (Complex.I • (Complex.ofRealCLM.comp hpMomCLM)) z
    exact ContinuousLinearMap.hasFDerivAt _
  have h2r : HasFDerivAt (fun w ↦ ⟪hpRelCLM w, hpRelCLM w⟫_ℝ)
      ((2 : ℝ) • ((innerSL ℝ (hpRelCLM z)).comp hpRelCLM)) z := by
    have hi := (hpRelCLM.hasFDerivAt (x := z)).inner ℝ (hpRelCLM.hasFDerivAt (x := z))
    refine hi.congr_fderiv ?_
    ext w
    simp [real_inner_comm, two_mul]
  have h2 : HasFDerivAt hpRelSqC
      ((2 : ℂ) • (Complex.ofRealCLM.comp ((innerSL ℝ (hpRelCLM z)).comp hpRelCLM))) z := by
    have hcomp := Complex.ofRealCLM.hasFDerivAt.comp z h2r
    refine hcomp.congr_fderiv ?_
    ext w
    simp [Complex.real_smul]
  exact h1.sub h2

private lemma harmonicPairWavefunction_hasFDerivAt (z : Config3 2) (t : ℝ) :
    HasFDerivAt (fun w ↦ harmonicPairWavefunction w t)
      (harmonicPairWavefunction z t • hpArgDeriv z) z := by
  have hsub : HasFDerivAt (fun w ↦ hpSpatialArg w - Complex.I * ((6 * t : ℝ) : ℂ))
      (hpArgDeriv z) z :=
    (hpSpatialArg_hasFDerivAt z).sub_const _
  simpa only [harmonicPairWavefunction, smul_eq_mul, mul_comm] using hsub.cexp

private lemma harmonicPairWavefunction_contDiff_x (t : ℝ) :
    ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ harmonicPairWavefunction z t) := by
  have hm : ContDiff ℝ (2 : WithTop ℕ∞) hpMomC :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hpMomCLM.contDiff)
  have hq : ContDiff ℝ (2 : WithTop ℕ∞) hpRelSqC :=
    Complex.ofRealCLM.contDiff.comp (hpRelCLM.contDiff.inner ℝ hpRelCLM.contDiff)
  exact ((hm.sub hq).sub contDiff_const).cexp

private lemma hpArgDeriv_hasFDerivAt (z : Config3 2) :
    HasFDerivAt hpArgDeriv hpHessCLM z := by
  have hlin : hpArgDeriv = fun w ↦
      Complex.I • (Complex.ofRealCLM.comp hpMomCLM) + hpHessCLM w := by
    ext w v
    simp [hpArgDeriv, hpHessCLM_apply, sub_eq_add_neg, smul_eq_mul]
  rw [hlin]
  exact ((hasFDerivAt_const _ z).add hpHessCLM.hasFDerivAt).congr_fderiv (zero_add _)

private lemma isBoundedBilinearMap_complexSMulCLM :
    IsBoundedBilinearMap ℝ (fun p : ℂ × (Config3 2 →L[ℝ] ℂ) ↦ p.1 • p.2) where
  add_left := fun x₁ x₂ y ↦ add_smul x₁ x₂ y
  smul_left := fun c x y ↦ smul_assoc c x y
  add_right := fun x y₁ y₂ ↦ smul_add x y₁ y₂
  smul_right := fun c x y ↦ smul_comm x c y
  bound := ⟨1, zero_lt_one, fun x y ↦ by rw [one_mul]; exact norm_smul_le x y⟩

private lemma harmonicPairWavefunction_secondFDerivAt (z : Config3 2) (t : ℝ) :
    ∃ D : Config3 2 →L[ℝ] (Config3 2 →L[ℝ] ℂ),
      HasFDerivAt (fderiv ℝ (fun w ↦ harmonicPairWavefunction w t)) D z ∧
      ∀ v : Config3 2,
        D v = ((harmonicPairWavefunction z t • hpArgDeriv z) v) • hpArgDeriv z +
          harmonicPairWavefunction z t • hpHessCLM v := by
  have hfd_eq : fderiv ℝ (fun w ↦ harmonicPairWavefunction w t) =
      fun w ↦ harmonicPairWavefunction w t • hpArgDeriv w := by
    ext w v
    exact congrArg (fun T : Config3 2 →L[ℝ] ℂ ↦ T v)
      (harmonicPairWavefunction_hasFDerivAt w t).fderiv
  have hd := (isBoundedBilinearMap_complexSMulCLM.hasFDerivAt
    (harmonicPairWavefunction z t, hpArgDeriv z)).comp z
    ((harmonicPairWavefunction_hasFDerivAt z t).prodMk (hpArgDeriv_hasFDerivAt z))
  rw [hfd_eq]
  refine ⟨_, hd, fun v ↦ ?_⟩
  simp [IsBoundedBilinearMap.deriv_apply, add_comm]

private lemma exp_neg_sq_bounds (r : ℝ) :
    Real.exp (-(r ^ 2)) ≤ 1 ∧ r * Real.exp (-(r ^ 2)) ≤ 1 ∧
      r ^ 2 * Real.exp (-(r ^ 2)) ≤ 1 := by
  have hexp_pos : 0 < Real.exp (r ^ 2) := Real.exp_pos _
  have h1 : 1 ≤ Real.exp (r ^ 2) := Real.one_le_exp (sq_nonneg r)
  have h2 : r ^ 2 ≤ Real.exp (r ^ 2) := by linarith [Real.add_one_le_exp (r ^ 2)]
  have h3 : r ≤ Real.exp (r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
  rw [Real.exp_neg]
  refine ⟨inv_le_one_of_one_le₀ h1, ?_, ?_⟩
  · calc r * (Real.exp (r ^ 2))⁻¹ ≤ Real.exp (r ^ 2) * (Real.exp (r ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hexp_pos.le)
      _ = 1 := mul_inv_cancel₀ hexp_pos.ne'
  · calc r ^ 2 * (Real.exp (r ^ 2))⁻¹ ≤ Real.exp (r ^ 2) * (Real.exp (r ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hexp_pos.le)
      _ = 1 := mul_inv_cancel₀ hexp_pos.ne'

private lemma harmonicPairWavefunction_spatial_bounds (t : ℝ) :
    (∀ z, ‖harmonicPairWavefunction z t‖ ≤ 1) ∧
    (∃ C₁ : ℝ, ∀ z, ‖fderiv ℝ (fun w ↦ harmonicPairWavefunction w t) z‖ ≤ C₁) ∧
    (∃ C₂ : ℝ, ∀ z, ‖fderiv ℝ (fderiv ℝ (fun w ↦ harmonicPairWavefunction w t)) z‖ ≤ C₂) := by
  let a : ℝ := ‖Complex.ofRealCLM.comp hpMomCLM‖
  let b : ℝ := 2 * ‖hpRelCLM‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := by positivity
  have harg_bd : ∀ z : Config3 2, ‖hpArgDeriv z‖ ≤ a + b * ‖z 0 - z 1‖ := by
    intro z
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_I, one_mul]
    · dsimp only [b]
      rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      calc ‖Complex.ofRealCLM.comp ((innerSL ℝ (hpRelCLM z)).comp hpRelCLM)‖
          ≤ ‖Complex.ofRealCLM‖ * ‖(innerSL ℝ (hpRelCLM z)).comp hpRelCLM‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖innerSL ℝ (hpRelCLM z)‖ * ‖hpRelCLM‖) := by
            refine mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by
              simp [Complex.norm_real]) (ContinuousLinearMap.opNorm_comp_le _ _)
              (norm_nonneg _) zero_le_one
        _ ≤ ‖z 0 - z 1‖ * ‖hpRelCLM‖ := by
            rw [one_mul]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [← hpRelCLM_apply]
            exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
              simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (hpRelCLM z) w
        _ = ‖hpRelCLM‖ * ‖z 0 - z 1‖ := by ring
  refine ⟨fun z ↦ ?_, ⟨a + b, fun z ↦ ?_⟩,
      ⟨(a + b) ^ 2 + ‖hpHessCLM‖, fun z ↦ ?_⟩⟩
  · rw [norm_harmonicPairWavefunction]
    exact (exp_neg_sq_bounds ‖z 0 - z 1‖).1
  · rw [(harmonicPairWavefunction_hasFDerivAt z t).fderiv, norm_smul,
      norm_harmonicPairWavefunction]
    set r := ‖z 0 - z 1‖
    have hbd := exp_neg_sq_bounds r
    calc Real.exp (-(r ^ 2)) * ‖hpArgDeriv z‖
        ≤ Real.exp (-(r ^ 2)) * (a + b * r) :=
          mul_le_mul_of_nonneg_left (harg_bd z) (Real.exp_pos _).le
      _ = a * Real.exp (-(r ^ 2)) + b * (r * Real.exp (-(r ^ 2))) := by ring
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hbd.1 ha)
          (mul_le_mul_of_nonneg_left hbd.2.1 hb)
      _ = a + b := by ring
  · obtain ⟨D, hD, hD_apply⟩ := harmonicPairWavefunction_secondFDerivAt z t
    rw [hD.fderiv]
    set r := ‖z 0 - z 1‖
    have hbd := exp_neg_sq_bounds r
    have harg_exp : Real.exp (-(r ^ 2)) * ‖hpArgDeriv z‖ ^ 2 ≤ (a + b) ^ 2 := by
      calc Real.exp (-(r ^ 2)) * ‖hpArgDeriv z‖ ^ 2
          ≤ Real.exp (-(r ^ 2)) * (a + b * r) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            exact pow_le_pow_left₀ (norm_nonneg _) (harg_bd z) 2
        _ = a ^ 2 * Real.exp (-(r ^ 2)) + 2 * a * b * (r * Real.exp (-(r ^ 2))) +
              b ^ 2 * (r ^ 2 * Real.exp (-(r ^ 2))) := by ring
        _ ≤ a ^ 2 * 1 + 2 * a * b * 1 + b ^ 2 * 1 := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul_of_nonneg_left hbd.1 (sq_nonneg _)
            · exact mul_le_mul_of_nonneg_left hbd.2.1 (by positivity)
            · exact mul_le_mul_of_nonneg_left hbd.2.2 (sq_nonneg _)
        _ = (a + b) ^ 2 := by ring
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hD_apply v]
    have hterm1 : ‖((harmonicPairWavefunction z t • hpArgDeriv z) v) • hpArgDeriv z‖ ≤
        (a + b) ^ 2 * ‖v‖ := by
      rw [norm_smul, smul_apply, norm_smul, norm_harmonicPairWavefunction]
      calc (Real.exp (-(r ^ 2)) * ‖hpArgDeriv z v‖) * ‖hpArgDeriv z‖
          ≤ (Real.exp (-(r ^ 2)) * (‖hpArgDeriv z‖ * ‖v‖)) * ‖hpArgDeriv z‖ := by
            gcongr; exact (hpArgDeriv z).le_opNorm v
        _ = (Real.exp (-(r ^ 2)) * ‖hpArgDeriv z‖ ^ 2) * ‖v‖ := by ring
        _ ≤ (a + b) ^ 2 * ‖v‖ := mul_le_mul_of_nonneg_right harg_exp (norm_nonneg _)
    have hterm2 : ‖harmonicPairWavefunction z t • hpHessCLM v‖ ≤ ‖hpHessCLM‖ * ‖v‖ := by
      rw [norm_smul, norm_harmonicPairWavefunction]
      calc Real.exp (-(r ^ 2)) * ‖hpHessCLM v‖
          ≤ 1 * (‖hpHessCLM‖ * ‖v‖) :=
            mul_le_mul hbd.1 (hpHessCLM.le_opNorm v) (norm_nonneg _) zero_le_one
        _ = ‖hpHessCLM‖ * ‖v‖ := one_mul _
    calc ‖((harmonicPairWavefunction z t • hpArgDeriv z) v) • hpArgDeriv z +
            harmonicPairWavefunction z t • hpHessCLM v‖
        ≤ ‖((harmonicPairWavefunction z t • hpArgDeriv z) v) • hpArgDeriv z‖ +
            ‖harmonicPairWavefunction z t • hpHessCLM v‖ := norm_add_le _ _
      _ ≤ (a + b) ^ 2 * ‖v‖ + ‖hpHessCLM‖ * ‖v‖ := add_le_add hterm1 hterm2
      _ = ((a + b) ^ 2 + ‖hpHessCLM‖) * ‖v‖ := by ring

private lemma harmonicPairWavefunction_time_hasDerivAt (x : Config3 2) (t : ℝ) :
    HasDerivAt (fun τ ↦ harmonicPairWavefunction x τ)
      (-(6 * Complex.I) * harmonicPairWavefunction x t) t := by
  have hτ : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
  have hexp : HasDerivAt (fun τ : ℝ ↦ hpSpatialArg x - Complex.I * ((6 * τ : ℝ) : ℂ))
      (-(6 * Complex.I)) t := by
    have ht := (hasDerivAt_const t (hpSpatialArg x)).sub
      ((hτ.const_mul (6 : ℂ)).const_mul Complex.I)
    refine (ht.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv (by ring)
    dsimp only [Pi.sub_apply]
    push_cast; ring
  simpa only [harmonicPairWavefunction, mul_comm] using hexp.cexp

private lemma harmonicPairWavefunction_secondPartial (I : Fin 2) (i : Fin 3)
    (x : Config3 2) (t : ℝ) :
    particleSecondPartial harmonicPairWavefunction I i i x t =
      harmonicPairWavefunction x t *
        ((hpArgDeriv x (Pi.single I (EuclideanSpace.single i 1))) ^ 2 +
          hpHessCLM (Pi.single I (EuclideanSpace.single i 1))
            (Pi.single I (EuclideanSpace.single i 1))) := by
  let v : Config3 2 := Pi.single I (EuclideanSpace.single i 1)
  have hpart_eq : ∀ y : EuclideanSpace ℝ (Fin 3),
      particlePartial harmonicPairWavefunction I i (Function.update x I y) t =
        harmonicPairWavefunction (Function.update x I y) t *
          hpArgDeriv (Function.update x I y) v := fun y ↦ by
    rw [particlePartial_eq_fderiv_single
        ((harmonicPairWavefunction_contDiff_x t).differentiable (by norm_num) _),
      (harmonicPairWavefunction_hasFDerivAt (Function.update x I y) t).fderiv]
    simp [v]
  have hf1 : HasFDerivAt (fun y ↦ harmonicPairWavefunction (Function.update x I y) t)
      ((harmonicPairWavefunction x t • hpArgDeriv x).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) I))
      (x I) := by
    have h := (harmonicPairWavefunction_hasFDerivAt (Function.update x I (x I)) t).comp (x I)
      (update_hasFDerivAt x I (x I))
    rwa [Function.update_eq_self] at h
  have hf2a : HasFDerivAt (fun y ↦ hpArgDeriv (Function.update x I y))
      (hpHessCLM.comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) I))
      (x I) :=
    (hpArgDeriv_hasFDerivAt (Function.update x I (x I))).comp (x I)
      (update_hasFDerivAt x I (x I))
  have hf2 : HasFDerivAt (fun y ↦ hpArgDeriv (Function.update x I y) v)
      (((ContinuousLinearMap.apply ℝ ℂ v).comp hpHessCLM).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) I))
      (x I) :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp (x I) hf2a
  have hmul := (hf1.mul hf2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hpart_eq y)
  rw [particleSecondPartial_def, hmul.fderiv]
  simp [v, sq]
  ring

private lemma contDiff_update_slot (x : Config3 2) (I : Fin 2) :
    ContDiff ℝ (2 : WithTop ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ Function.update x I y) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ Function.update x I y) =
      fun y ↦ x + ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) I
        (y - x I) := by
    ext y J k
    fin_cases I <;> fin_cases J <;> simp
  rw [heq]
  exact contDiff_const.add
    ((ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) I).contDiff.comp
      (contDiff_id.sub contDiff_const))

private lemma harmonicPair_laplacian_zero (x : Config3 2) (t : ℝ) :
    particleLaplacian harmonicPairWavefunction 0 x t =
      harmonicPairWavefunction x t *
        ((-7 : ℂ) - 4 * Complex.I * (((x 0 - x 1).ofLp 0 : ℝ) : ℂ) +
          4 * ((‖x 0 - x 1‖ ^ 2 : ℝ) : ℂ)) := by
  have hslot : ContDiff ℝ (2 : WithTop ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        harmonicPairWavefunction (Function.update x 0 y) t) :=
    (harmonicPairWavefunction_contDiff_x t).comp (contDiff_update_slot x 0)
  rw [particleLaplacian_eq_sum_secondPartial
    ((hslot.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) _)]
  simp_rw [harmonicPairWavefunction_secondPartial, ← Finset.mul_sum]
  congr 1
  have hv : ∀ i : Fin 3,
      (hpArgDeriv x (Pi.single 0 (EuclideanSpace.single i 1))) ^ 2 +
        hpHessCLM (Pi.single 0 (EuclideanSpace.single i 1))
          (Pi.single 0 (EuclideanSpace.single i 1)) =
        (Complex.I * (if i = 0 then (1 : ℂ) else 0) -
          2 * (((x 0 - x 1).ofLp i : ℝ) : ℂ)) ^ 2 - 2 := by
    intro i
    let vi : Config3 2 := Pi.single (0 : Fin 2) (EuclideanSpace.single i (1 : ℝ))
    change (hpArgDeriv x vi) ^ 2 + hpHessCLM vi vi = _
    rw [hpArgDeriv_apply, hpHessCLM_apply, hpMomCLM_apply, hpRelCLM_apply, hpRelCLM_apply]
    have hinner : ⟪x 0 - x 1, vi 0 - vi 1⟫_ℝ = (x 0 - x 1).ofLp i := by
      simp [vi, PiLp.inner_apply, EuclideanSpace.single]
    have hnorm : ⟪vi 0 - vi 1, vi 0 - vi 1⟫_ℝ = 1 := by
      simp [vi, EuclideanSpace.single]
    have hm : (vi 0).ofLp 0 + 2 * (vi 1).ofLp 0 = if i = 0 then 1 else 0 := by
      fin_cases i <;> simp [vi]
    rw [hinner, hnorm, hm]
    push_cast
    fin_cases i <;> simp [sub_eq_add_neg]
  simp_rw [hv, Fin.sum_univ_three]
  have hsq : ‖x 0 - x 1‖ ^ 2 =
      (x 0 - x 1).ofLp 0 ^ 2 + (x 0 - x 1).ofLp 1 ^ 2 + (x 0 - x 1).ofLp 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsq]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hI2]
  ring

private lemma harmonicPair_laplacian_one (x : Config3 2) (t : ℝ) :
    particleLaplacian harmonicPairWavefunction 1 x t =
      harmonicPairWavefunction x t *
        ((-10 : ℂ) + 8 * Complex.I * (((x 0 - x 1).ofLp 0 : ℝ) : ℂ) +
          4 * ((‖x 0 - x 1‖ ^ 2 : ℝ) : ℂ)) := by
  have hslot : ContDiff ℝ (2 : WithTop ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        harmonicPairWavefunction (Function.update x 1 y) t) :=
    (harmonicPairWavefunction_contDiff_x t).comp (contDiff_update_slot x 1)
  rw [particleLaplacian_eq_sum_secondPartial
    ((hslot.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) _)]
  simp_rw [harmonicPairWavefunction_secondPartial, ← Finset.mul_sum]
  congr 1
  have hv : ∀ i : Fin 3,
      (hpArgDeriv x (Pi.single 1 (EuclideanSpace.single i 1))) ^ 2 +
        hpHessCLM (Pi.single 1 (EuclideanSpace.single i 1))
          (Pi.single 1 (EuclideanSpace.single i 1)) =
        (2 * Complex.I * (if i = 0 then (1 : ℂ) else 0) +
          2 * (((x 0 - x 1).ofLp i : ℝ) : ℂ)) ^ 2 - 2 := by
    intro i
    let vi : Config3 2 := Pi.single (1 : Fin 2) (EuclideanSpace.single i (1 : ℝ))
    change (hpArgDeriv x vi) ^ 2 + hpHessCLM vi vi = _
    rw [hpArgDeriv_apply, hpHessCLM_apply, hpMomCLM_apply, hpRelCLM_apply, hpRelCLM_apply]
    have hinner : ⟪x 0 - x 1, vi 0 - vi 1⟫_ℝ = -((x 0 - x 1).ofLp i) := by
      simp [vi, PiLp.inner_apply, EuclideanSpace.single]
    have hnorm : ⟪vi 0 - vi 1, vi 0 - vi 1⟫_ℝ = 1 := by
      simp [vi, EuclideanSpace.single]
    have hm : (vi 0).ofLp 0 + 2 * (vi 1).ofLp 0 = if i = 0 then 2 else 0 := by
      fin_cases i <;> simp [vi]
    rw [hinner, hnorm, hm]
    push_cast
    fin_cases i <;> simp [sub_eq_add_neg] <;> ring
  simp_rw [hv, Fin.sum_univ_three]
  have hsq : ‖x 0 - x 1‖ ^ 2 =
      (x 0 - x 1).ofLp 0 ^ 2 + (x 0 - x 1).ofLp 1 ^ 2 + (x 0 - x 1).ofLp 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsq]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hI2]
  ring

/-- The two-particle harmonic-pair state `harmonicPairWavefunction` satisfies the exact interacting
$N = 2$ Schrödinger equation everywhere with $\hbar = 1$, $m = ![1, 2]$, and
$V(x_0, x_1) = 3 \|x_0 - x_1\|^2$. -/
theorem harmonicPairWavefunction_satisfiesSchrodinger (x : Config3 2) (t : ℝ) :
    SatisfiesSchrodingerOn 1 harmonicPairMasses harmonicPairPotential
      harmonicPairWavefunction x t := by
  rw [satisfiesSchrodingerOn_def]
  refine ⟨harmonicPairMasses_ne_zero, ?_⟩
  rw [Fin.sum_univ_two, harmonicPair_laplacian_zero, harmonicPair_laplacian_one,
    harmonicPairPotential_def, (harmonicPairWavefunction_time_hasDerivAt x t).deriv]
  have hm0 : ((1 ^ 2 / (2 * harmonicPairMasses 0) : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    norm_num [harmonicPairMasses]
  have hm1 : ((1 ^ 2 / (2 * harmonicPairMasses 1) : ℝ) : ℂ) = (1 / 4 : ℂ) := by
    norm_num [harmonicPairMasses]
  rw [hm0, hm1]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hI2]
  ring

/-- **Arbitrary-superposition interacting witness:** for **any**
`Ψ : ComplexMeasure RigidEuclidean3` (with or without compact support),
`transformWavefunction Ψ harmonicPairWavefunction` solves the exact same two-particle
interacting Schrödinger equation everywhere. -/
theorem harmonicPairWavefunction_arbitrary_superposition_schrodinger
    (Ψ : ComplexMeasure RigidEuclidean3) (x' : Config3 2) (t : ℝ) :
    SatisfiesSchrodingerOn 1 harmonicPairMasses harmonicPairPotential
      (transformWavefunction Ψ harmonicPairWavefunction) x' t := by
  obtain ⟨_, ⟨C₁, hbd₁⟩, ⟨C₂, hbd₂⟩⟩ := harmonicPairWavefunction_spatial_bounds t
  have hψt_cont : Continuous
      (fun p : Config3 2 × ℝ ↦ deriv (fun τ ↦ harmonicPairWavefunction p.1 τ) p.2) := by
    have heq : (fun p : Config3 2 × ℝ ↦ deriv (fun τ ↦ harmonicPairWavefunction p.1 τ) p.2) =
        fun p : Config3 2 × ℝ ↦ -(6 * Complex.I) * harmonicPairWavefunction p.1 p.2 := by
      ext p; exact (harmonicPairWavefunction_time_hasDerivAt p.1 p.2).deriv
    rw [heq]
    have hcont_p : Continuous (fun p : Config3 2 × ℝ ↦ harmonicPairWavefunction p.1 p.2) := by
      simp only [harmonicPairWavefunction]
      exact Complex.continuous_exp.comp
        (((continuous_const.mul (Complex.continuous_ofReal.comp
            (hpMomCLM.continuous.comp continuous_fst))).sub
          (Complex.continuous_ofReal.comp
            ((hpRelCLM.continuous.comp continuous_fst).inner
              (hpRelCLM.continuous.comp continuous_fst)))).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_snd))))
    exact continuous_const.mul hcont_p
  exact schrodinger_invariant_of_bounded Ψ harmonicPairMasses_ne_zero
    harmonicPairPotential_euclideanInvariant x' t
    harmonicPairWavefunction_contDiff_x
    (fun z τ ↦ (harmonicPairWavefunction_time_hasDerivAt z τ).differentiableAt)
    hψt_cont (fun z ↦ (harmonicPairWavefunction_spatial_bounds t).1 z)
    hbd₁ hbd₂
    (fun z τ _ ↦ by
      rw [(harmonicPairWavefunction_time_hasDerivAt z τ).deriv, norm_mul, norm_neg,
        norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      calc (6 : ℝ) * ‖harmonicPairWavefunction z τ‖ ≤ 6 * 1 := by
            rw [norm_harmonicPairWavefunction]
            exact mul_le_mul_of_nonneg_left (exp_neg_sq_bounds _).1 (by norm_num)
        _ = 6 := mul_one 6)
    (fun x ↦ harmonicPairWavefunction_satisfiesSchrodinger x t)

/-- **Non-degenerate two-rotation interacting witness:** taking an equal-weight $SO(3)$
superposition $\Psi_0 = \frac{1}{\sqrt{2}}\,\delta_1 + \frac{1}{\sqrt{2}}\,\delta_{g_0}$ with
90-degree rotation $g_0 = R(\pi/2, \mathbf{e}_3)$ gives a transformed two-particle harmonic
wavefunction that strictly differs from the untransformed wavefunction at
$x'_0 = (\mathbf{e}_1, 0), t = 0$, has nonzero amplitude, and still solves the exact $N = 2$
distinct-mass interacting Schrödinger equation everywhere. -/
theorem harmonicPairWavefunction_twoRotation_witness :
    let g₀ : RigidEuclidean3 :=
      Matrix.SpecialOrthogonalGroup.toAffineIsometryEquiv (d := 3)
        (so3AxisAngle (Real.pi / 2) (Matrix.SpecialOrthogonalGroup.northPole 3))
    let Ψ₀ : ComplexMeasure RigidEuclidean3 :=
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • deltaFrame (1 : RigidEuclidean3) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • deltaFrame g₀
    let x'₀ : Config3 2 := fun I ↦ if I = 0 then EuclideanSpace.single 0 1 else 0
    (∀ x' t, SatisfiesSchrodingerOn 1 harmonicPairMasses harmonicPairPotential
      (transformWavefunction Ψ₀ harmonicPairWavefunction) x' t) ∧
    transformWavefunction Ψ₀ harmonicPairWavefunction x'₀ 0 ≠ 0 ∧
    transformWavefunction Ψ₀ harmonicPairWavefunction x'₀ 0 ≠ harmonicPairWavefunction x'₀ 0 := by
  intro g₀ Ψ₀ x'₀
  have hSE : ∀ x' t, SatisfiesSchrodingerOn 1 harmonicPairMasses harmonicPairPotential
      (transformWavefunction Ψ₀ harmonicPairWavefunction) x' t :=
    fun x' t ↦ harmonicPairWavefunction_arbitrary_superposition_schrodinger Ψ₀ x' t
  have hg₀_e0 : g₀ (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
    have hact : Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
          (so3AxisAngle (Real.pi / 2) (Matrix.SpecialOrthogonalGroup.northPole 3))
          (EuclideanSpace.single 0 1) =
        EuclideanSpace.single 1 1 := by
      have hinner : ⟪(Matrix.SpecialOrthogonalGroup.northPole 3).1,
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
        rw [Matrix.SpecialOrthogonalGroup.coe_northPole]
        simp [PiLp.inner_apply, EuclideanSpace.single]
      rw [so3AxisAngle_apply, Real.cos_pi_div_two, Real.sin_pi_div_two, hinner]
      ext i
      rw [Matrix.SpecialOrthogonalGroup.coe_northPole]
      fin_cases i <;> simp [crossProduct, EuclideanSpace.single]
    simpa [g₀, Matrix.SpecialOrthogonalGroup.toAffineIsometryEquiv_apply] using hact
  have hg₀_0 : g₀ 0 = 0 := by
    simp [g₀, Matrix.SpecialOrthogonalGroup.toAffineIsometryEquiv_apply]
  have h1 : harmonicPairWavefunction (diagEuclideanAction 1 x'₀) 0 =
      Complex.exp (Complex.I - 1) := by
    rw [diagEuclideanAction_one, harmonicPairWavefunction_eq]
    have hx0 : x'₀ 0 = EuclideanSpace.single 0 1 := rfl
    have hx1 : x'₀ 1 = 0 := by simp [x'₀]
    rw [hx0, hx1, sub_zero, PiLp.norm_single]
    simp [EuclideanSpace.single]
  have hg : harmonicPairWavefunction (diagEuclideanAction g₀ x'₀) 0 = Complex.exp (-1) := by
    rw [harmonicPairWavefunction_eq]
    have h0 : diagEuclideanAction g₀ x'₀ 0 = EuclideanSpace.single 1 1 := by
      simpa [x'₀] using hg₀_e0
    have h1' : diagEuclideanAction g₀ x'₀ 1 = 0 := by
      simpa [x'₀] using hg₀_0
    rw [h0, h1', sub_zero, PiLp.norm_single]
    simp [EuclideanSpace.single]
  have hval : transformWavefunction Ψ₀ harmonicPairWavefunction x'₀ 0 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.exp (Complex.I - 1) + Complex.exp (-1)) := by
    rw [show Ψ₀ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • deltaFrame (1 : RigidEuclidean3) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • deltaFrame g₀ from rfl,
      transformWavefunction_two_deltaFrame, h1, hg]
    ring
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
  have hexp_sum_ne : Complex.exp (Complex.I - 1) + Complex.exp (-1) ≠ 0 := by
    intro h0
    have hfac : (Complex.exp Complex.I + 1) * Complex.exp (-1) = 0 := by
      calc (Complex.exp Complex.I + 1) * Complex.exp (-1)
          = Complex.exp (Complex.I - 1) + Complex.exp (-1) := by
            rw [add_mul, one_mul, ← Complex.exp_add, sub_eq_add_neg]
        _ = 0 := h0
    rcases mul_eq_zero.mp hfac with hI | hneg1
    · have him := congrArg Complex.im hI
      simp [Complex.add_im, Complex.exp_im] at him
      linarith
    · exact Complex.exp_ne_zero (-1) hneg1
  have hne0 : transformWavefunction Ψ₀ harmonicPairWavefunction x'₀ 0 ≠ 0 := by
    rw [hval]
    refine mul_ne_zero ?_ hexp_sum_ne
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hne_orig : transformWavefunction Ψ₀ harmonicPairWavefunction x'₀ 0 ≠
      harmonicPairWavefunction x'₀ 0 := by
    rw [hval]
    have horig : harmonicPairWavefunction x'₀ 0 = Complex.exp (Complex.I - 1) := by
      simpa only [diagEuclideanAction_one] using h1
    rw [horig]
    intro heq
    have hc : (((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.exp Complex.I + 1) -
        Complex.exp Complex.I) * Complex.exp (-1) = 0 := by
      have h1' : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.exp (Complex.I - 1) + Complex.exp (-1)) =
          Complex.exp (Complex.I - 1) := heq
      calc (((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.exp Complex.I + 1) -
            Complex.exp Complex.I) * Complex.exp (-1)
          = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.exp (Complex.I - 1) + Complex.exp (-1)) -
              Complex.exp (Complex.I - 1) := by
            rw [sub_mul, mul_assoc, add_mul, one_mul, ← Complex.exp_add, ← sub_eq_add_neg]
        _ = 0 := sub_eq_zero.mpr h1'
    rcases mul_eq_zero.mp hc with hdiff | hneg1
    · have him := congrArg Complex.im hdiff
      simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_im, Complex.I_re, Complex.I_im,
        Real.exp_zero, one_mul, zero_mul, add_zero, Complex.zero_im] at him
      have hs : (1 / Real.sqrt 2 - 1) * Real.sin 1 = 0 := by linarith
      rcases mul_eq_zero.mp hs with hrt | hs0
      · have hinv : (Real.sqrt 2)⁻¹ = 1 := by simpa using sub_eq_zero.mp hrt
        have hsqrt2 : Real.sqrt 2 = 1 := inv_eq_one.mp hinv
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      · exact hsin1_pos.ne' hs0
    · exact Complex.exp_ne_zero (-1) hneg1
  exact ⟨hSE, hne0, hne_orig⟩

end Papers.arxiv_2312_13540
