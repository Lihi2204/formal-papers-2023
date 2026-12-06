module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nordström, "Nonlinear Boundary
   Conditions for Initial Boundary Value Problems with Applications in Computational Fluid
   Dynamics", arXiv:2306.01297, https://arxiv.org/abs/2306.01297, DOI:
   https://doi.org/10.1016/j.jcp.2023.112685. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01297.EnergyMethod

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Entropy Conservation Law and Viscous Energy Bounds for Skew-Symmetric IBVPs

Formalizes the mathematical entropy conservation and compatibility identities (Subsection 3.1,
Proposition 3.3) and the viscous/dissipative energy bounds for `ε ≥ 0` (Subsection 3.2,
`sec:theory_viscous`, Proposition 3.4) of Jan Nordström, "Nonlinear Boundary Conditions for Initial
Boundary Value Problems with Applications in Computational Fluid Dynamics" (`arXiv:2306.01297v2`,
`BC_CFD_NEW_VISC_V10.tex`).

## Main declarations

* `Papers.arxiv_2306_01297.viscousBoundaryFlux`: viscous boundary surface integral
  `∮_{∂Ω} Uᵀ (n_i D_i) ds`.
* `Papers.arxiv_2306_01297.mathEntropy`, `Papers.arxiv_2306_01297.entropyFlux`,
  `Papers.arxiv_2306_01297.entropy_conservation_law`,
  `Papers.arxiv_2306_01297.entropy_compatibility`: quadratic entropy conservation law and
  non-standard compatibility conditions (Proposition 3.3, `:Entropy-relation`).
* `Papers.arxiv_2306_01297.viscous_green_identity`,
  `Papers.arxiv_2306_01297.viscous_energy_rate_identity`,
  `Papers.arxiv_2306_01297.viscous_energyBounded`,
  `Papers.arxiv_2306_01297.viscous_stronglyEnergyBounded`: Green's identity and viscous energy
  boundedness (Proposition 3.4, `lemma:Matrixrelation_complemented`).

## Source correspondence

* `arXiv:2306.01297v2` (`BC_CFD_NEW_VISC_V10.tex`): Subsection 3.1 Proposition 3.3
  (`:Entropy-relation`) and Subsection 3.2 (`sec:theory_viscous`) Proposition 3.4
  (`lemma:Matrixrelation_complemented`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01297

open Filter Matrix MeasureTheory Set TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Interval

section ViscousDefinitions

variable {k n : ℕ}

/-- Viscous boundary surface integral `∮_{∂Ω} Uᵀ (n_i D_i) ds`. -/
@[expose] def viscousBoundaryFlux (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (ρ : EuclideanSpace ℝ (Fin k) → ℝ)
    (D : Fin k → ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) (t : ℝ) : ℝ :=
  ∫ x, U t x ⬝ᵥ (∑ i : Fin k, (-gradient ρ x i) • D i t x) ∂(surfaceMeasure Ω)

theorem viscousBoundaryFlux_def (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (ρ : EuclideanSpace ℝ (Fin k) → ℝ)
    (D : Fin k → ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) (t : ℝ) :
    viscousBoundaryFlux Ω ρ D U t =
      ∫ x, U t x ⬝ᵥ (∑ i : Fin k, (-gradient ρ x i) • D i t x) ∂(surfaceMeasure Ω) := rfl

/-- Quadratic mathematical (generalized) entropy `Φ(u) = (1/2) uᵀ P u`. -/
@[expose] def mathEntropy (P : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ :=
  (u ⬝ᵥ (P *ᵥ u)) / 2

theorem mathEntropy_def (P : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    mathEntropy P u = (u ⬝ᵥ (P *ᵥ u)) / 2 := rfl

/-- Mathematical entropy flux `Ψ_i(v, u) = uᵀ A_i(v) u`. -/
@[expose] def entropyFlux (A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (v u : Fin n → ℝ) (i : Fin k) : ℝ :=
  u ⬝ᵥ (A i v *ᵥ u)

theorem entropyFlux_def (A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (v u : Fin n → ℝ) (i : Fin k) :
    entropyFlux A v u i = u ⬝ᵥ (A i v *ᵥ u) := rfl

end ViscousDefinitions

section LocalCalculus

variable {k n : ℕ}

private lemma contDiff_uncurry_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → EuclideanSpace ℝ (Fin k) → X} (hf : ContDiff ℝ 1 f.uncurry) (t : ℝ) :
    ContDiff ℝ 1 (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_uncurry_time' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → EuclideanSpace ℝ (Fin k) → X} (hf : ContDiff ℝ 1 f.uncurry)
    (x : EuclideanSpace ℝ (Fin k)) :
    ContDiff ℝ 1 (fun s ↦ f s x) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma dotProduct_mulVec_comm_symm' {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (u v : Fin n → ℝ) :
    u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  calc
    u ⬝ᵥ (P *ᵥ v) = u ⬝ᵥ (Pᵀ *ᵥ v) := by rw [hP.eq]
    _ = v ⬝ᵥ (P *ᵥ u) := Matrix.dotProduct_transpose_mulVec P u v

private lemma hasDerivAt_quadForm' (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.IsSymm)
    {u : ℝ → Fin n → ℝ} {t : ℝ} (hu : DifferentiableAt ℝ u t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ (P *ᵥ u s))
      (2 * (u t ⬝ᵥ (P *ᵥ deriv u t))) t := by
  have hu' : HasDerivAt u (deriv u t) t := hu.hasDerivAt
  have hPu : HasDerivAt (fun s ↦ P *ᵥ u s) (P *ᵥ deriv u t) t :=
    (LinearMap.toContinuousLinearMap (Matrix.toLin' P)).hasFDerivAt.comp_hasDerivAt t hu'
  have hsum : HasDerivAt (∑ a : Fin n, fun s ↦ u s a * (P *ᵥ u s) a)
      (∑ a : Fin n, (deriv u t a * (P *ᵥ u t) a + u t a * (P *ᵥ deriv u t) a)) t :=
    HasDerivAt.sum fun a _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a).hasFDerivAt.comp_hasDerivAt t
        hu').mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          a).hasFDerivAt.comp_hasDerivAt t hPu)
  have heq : (∑ a : Fin n, fun s ↦ u s a * (P *ᵥ u s) a) = fun s ↦ u s ⬝ᵥ (P *ᵥ u s) := by
    ext s; simp [dotProduct]
  rw [heq] at hsum
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have h1 : (∑ a : Fin n, deriv u t a * (P *ᵥ u t) a) = deriv u t ⬝ᵥ (P *ᵥ u t) := rfl
  have h2 : (∑ a : Fin n, u t a * (P *ᵥ deriv u t) a) = u t ⬝ᵥ (P *ᵥ deriv u t) := rfl
  rw [h1, h2, dotProduct_mulVec_comm_symm' hP (deriv u t) (u t)]
  ring

private lemma continuous_spacePartial' {i : Fin k}
    {u : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)} (hu : ContDiff ℝ 1 u) :
    Continuous (spacePartial i u) :=
  (hu.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma contDiff_mat_mulVec' {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ a b, ContDiff ℝ 1 (fun v ↦ A v a b))
    {v u : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (fun x ↦ A (v x) *ᵥ u x) := by
  rw [contDiff_pi]
  intro a
  have hrow : (fun x ↦ (A (v x) *ᵥ u x) a) =
      fun x ↦ ∑ b : Fin n, A (v x) a b * u x b := by
    ext x; simp [Matrix.mulVec, dotProduct]
  rw [hrow]
  refine ContDiff.sum fun b _ ↦ ?_
  have hu_b : ContDiff ℝ 1 (fun x ↦ u x b) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) b).contDiff.comp hu
  exact ((hA a b).comp hv).mul hu_b

private lemma spacePartial_dotProduct_eq' {i : Fin k}
    {u w : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hu : Differentiable ℝ u) (hw : Differentiable ℝ w)
    (x : EuclideanSpace ℝ (Fin k)) :
    scalarPartial i (fun y ↦ u y ⬝ᵥ w y) x =
      spacePartial i u x ⬝ᵥ w x + u x ⬝ᵥ spacePartial i w x := by
  have hf : HasFDerivAt (∑ a : Fin n, fun y ↦ u y a * w y a)
      (∑ a : Fin n,
        (u x a • ((ContinuousLinearMap.proj a).comp (fderiv ℝ w x)) +
         w x a • ((ContinuousLinearMap.proj a).comp (fderiv ℝ u x)))) x :=
    HasFDerivAt.sum fun a _ ↦
      ((ContinuousLinearMap.proj a).hasFDerivAt.comp x (hu x).hasFDerivAt).mul
        ((ContinuousLinearMap.proj a).hasFDerivAt.comp x (hw x).hasFDerivAt)
  have heq : (∑ a : Fin n, fun y ↦ u y a * w y a) = fun y ↦ u y ⬝ᵥ w y := by
    ext y; simp [dotProduct]
  rw [heq] at hf
  rw [scalarPartial_apply, hf.fderiv]
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib,
    dotProduct, spacePartial_apply, add_comm]
  congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma contDiff_toLp_sum' {f : EuclideanSpace ℝ (Fin k) → Fin k → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (fun x ↦ f x i)) :
    ContDiff ℝ 1 (fun x ↦ WithLp.toLp 2 (f x)) := by
  have heq : (fun x ↦ WithLp.toLp 2 (f x)) =
      fun x ↦ ∑ i : Fin k, f x i • EuclideanSpace.single i (1 : ℝ) := by
    ext x j
    simp [Pi.single_apply]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ (hf i).smul contDiff_const

private lemma contDiff_dotProduct' {u w : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (fun x ↦ u x ⬝ᵥ w x) := by
  refine ContDiff.sum fun a _ ↦ ?_
  have hua : ContDiff ℝ 1 (fun x ↦ u x a) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a).contDiff.comp hu
  have hwa : ContDiff ℝ 1 (fun x ↦ w x a) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a).contDiff.comp hw
  exact hua.mul hwa

end LocalCalculus

section EntropyAndViscousPropositions

variable {k n : ℕ}

/-- Pointwise mathematical entropy conservation law `Φ_t + (Ψ_i)_{x_i} = 0` on `[0, ∞) × Ω` for
smooth solutions of the inviscid skew-symmetric IBVP. -/
theorem entropy_conservation_law
    {Ω : Set (EuclideanSpace ℝ (Fin k))}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {A B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i a b, ContDiff ℝ 1 (fun v ↦ A i v a b))
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hskew : IsSkewSymmetricSystem A B C)
    {V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hV : ContDiff ℝ 1 V.uncurry) (hU : ContDiff ℝ 1 U.uncurry)
    {F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hsol : SolvesSkewFormIBVP Ω P A B C 0 (fun _ _ _ ↦ 0) V U F)
    {t : ℝ} (ht : 0 ≤ t) {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Ω) :
    deriv (fun s ↦ mathEntropy P (U s x)) t +
      ∑ i : Fin k, scalarPartial i (fun y ↦ entropyFlux A (V t y) (U t y) i) x = 0 := by
  have hUt_cd : ContDiff ℝ 1 (U t) := contDiff_uncurry_apply hU t
  have hVt_cd : ContDiff ℝ 1 (V t) := contDiff_uncurry_apply hV t
  have hUt_diff : Differentiable ℝ (U t) := hUt_cd.differentiable (by simp)
  have hq : HasDerivAt (fun s ↦ mathEntropy P (U s x)) (U t x ⬝ᵥ (P *ᵥ timeDeriv U t x)) t := by
    have hd := (hasDerivAt_quadForm' P hP
      ((contDiff_uncurry_time' hU x).differentiable (by simp) t)).div_const 2
    refine hd.congr_deriv ?_
    change 2 * (U t x ⬝ᵥ (P *ᵥ timeDeriv U t x)) / 2 = U t x ⬝ᵥ (P *ᵥ timeDeriv U t x)
    ring
  have hdiv : ∀ i : Fin k,
      scalarPartial i (fun y ↦ entropyFlux A (V t y) (U t y) i) x =
        spacePartial i (U t) x ⬝ᵥ (A i (V t x) *ᵥ U t x) +
          U t x ⬝ᵥ spacePartial i (fun y ↦ A i (V t y) *ᵥ U t y) x := fun i ↦
    spacePartial_dotProduct_eq' hUt_diff
      ((contDiff_mat_mulVec' (hA i) hVt_cd hUt_cd).differentiable (by simp)) x
  rw [hq.deriv]
  simp_rw [hdiv, Finset.sum_add_distrib]
  have hpde := hsol.2 t ht x hx
  simp only [zero_smul] at hpde
  have hdot := congrArg (fun w ↦ U t x ⬝ᵥ w) hpde
  simp only [dotProduct_add, dotProduct_sum, dotProduct_zero] at hdot
  have hzero := skew_volume_terms_zero hskew (V t x) (U t x) (fun i ↦ spacePartial i (U t) x)
  rw [Finset.sum_sub_distrib] at hzero
  linarith

/-- Fréchet derivative `∂Φ/∂u = uᵀ P` of the quadratic mathematical entropy for symmetric `P`,
together with the compatibility identity `uᵀ P (P⁻¹ ((A_i u)_{x_i} + A_iᵀ u_{x_i} + C u)) =
(Ψ_i)_{x_i}` for invertible `P` and skew-symmetric `C`. -/
theorem entropy_compatibility
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (hP_unit : IsUnit P)
    {A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i a b, ContDiff ℝ 1 (fun v ↦ A i v a b))
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ v, C v + (C v)ᵀ = 0)
    (u : Fin n → ℝ) (V U : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (hV : ContDiff ℝ 1 V) (hU : ContDiff ℝ 1 U) (x : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (mathEntropy P)
        (∑ a : Fin n, (u ᵥ* P) a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a) u ∧
      (U x ⬝ᵥ (P *ᵥ (P⁻¹ *ᵥ
        ((∑ i : Fin k, spacePartial i (fun y ↦ A i (V y) *ᵥ U y) x) +
          (∑ i : Fin k, (A i (V x))ᵀ *ᵥ spacePartial i U x) +
          C (V x) *ᵥ U x))) =
        ∑ i : Fin k, scalarPartial i (fun y ↦ entropyFlux A (V y) (U y) i) x) := by
  constructor
  · have hq : HasFDerivAt (fun w : Fin n → ℝ ↦ w ⬝ᵥ (P *ᵥ w))
        (2 • ∑ a : Fin n,
          (u ᵥ* P) a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a) u := by
      have hf : HasFDerivAt (∑ a : Fin n, fun w : Fin n → ℝ ↦ w a * (P *ᵥ w) a)
          (∑ a : Fin n,
            (u a • ((ContinuousLinearMap.proj a).comp
              (LinearMap.toContinuousLinearMap (Matrix.toLin' P))) +
             (P *ᵥ u) a • ContinuousLinearMap.proj a)) u := by
        have hPmap : HasFDerivAt (fun w : Fin n → ℝ ↦ P *ᵥ w)
            (LinearMap.toContinuousLinearMap (Matrix.toLin' P)) u :=
          (LinearMap.toContinuousLinearMap (Matrix.toLin' P)).hasFDerivAt
        exact HasFDerivAt.sum fun a _ ↦
          (ContinuousLinearMap.proj a).hasFDerivAt.mul
            ((ContinuousLinearMap.proj a).hasFDerivAt.comp u hPmap)
      have heq : (∑ a : Fin n, fun w : Fin n → ℝ ↦ w a * (P *ᵥ w) a) =
          fun w ↦ w ⬝ᵥ (P *ᵥ w) := by
        ext w; simp [dotProduct]
      rw [heq] at hf
      refine hf.congr_fderiv ?_
      ext h
      simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ a : Fin n, u a * (P *ᵥ h) a) = u ⬝ᵥ (P *ᵥ h) := rfl
      have h2 : (∑ a : Fin n, (P *ᵥ u) a * h a) = (P *ᵥ u) ⬝ᵥ h := rfl
      have h3 : (∑ a : Fin n, (u ᵥ* P) a * h a) = (u ᵥ* P) ⬝ᵥ h := rfl
      have h4 : (u ᵥ* P) ⬝ᵥ h = u ⬝ᵥ (P *ᵥ h) := (dotProduct_mulVec u P h).symm
      rw [h1, h2, h3, h4, dotProduct_mulVec_comm_symm' hP u h, dotProduct_comm (P *ᵥ u) h]
      ring
    have hhalf : HasFDerivAt (mathEntropy P)
        ((1 / 2 : ℝ) •
          (2 • ∑ a : Fin n,
            (u ᵥ* P) a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a)) u :=
      (hq.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by
          rw [mathEntropy_def]
          dsimp only [Pi.smul_apply, smul_eq_mul]
          ring)
    refine hhalf.congr_fderiv ?_
    ext h
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · have hPmul : P * P⁻¹ = 1 :=
      Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit)
    rw [Matrix.mulVec_mulVec, hPmul, Matrix.one_mulVec]
    have hU_diff : Differentiable ℝ U := hU.differentiable (by simp)
    have hdiv : ∀ i : Fin k,
        scalarPartial i (fun y ↦ entropyFlux A (V y) (U y) i) x =
          spacePartial i U x ⬝ᵥ (A i (V x) *ᵥ U x) +
            U x ⬝ᵥ spacePartial i (fun y ↦ A i (V y) *ᵥ U y) x := fun i ↦
      spacePartial_dotProduct_eq' hU_diff
        ((contDiff_mat_mulVec' (hA i) hV hU).differentiable (by simp)) x
    simp_rw [hdiv, Finset.sum_add_distrib, dotProduct_add, dotProduct_sum]
    have h1 : ∑ i : Fin k, U x ⬝ᵥ ((A i (V x))ᵀ *ᵥ spacePartial i U x) =
        ∑ i : Fin k, spacePartial i U x ⬝ᵥ (A i (V x) *ᵥ U x) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.dotProduct_transpose_mulVec]
    have hC0 : U x ⬝ᵥ (C (V x) *ᵥ U x) = 0 := by
      have hdot := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ U x ⬝ᵥ (M *ᵥ U x)) (hC (V x))
      simp only [add_mulVec, dotProduct_add, dotProduct_zero, zero_mulVec,
        Matrix.dotProduct_transpose_mulVec] at hdot
      linarith
    rw [h1, hC0, add_zero, add_comm]

/-- Green's identity for the viscous right-hand side `ε ∫_Ω Uᵀ (D_i)_{x_i} = ε ∮_{∂Ω} Uᵀ (n_i D_i)
- ε ∫_Ω U_{x_i}ᵀ D_i`. -/
theorem viscous_green_identity (hk : 2 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin k) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (ε : ℝ) {D : Fin k → ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hD : ∀ i, ContDiff ℝ 1 (D i).uncurry)
    {U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)} (hU : ContDiff ℝ 1 U.uncurry)
    (t : ℝ) :
    ε * ∫ x in Ω, U t x ⬝ᵥ (∑ i : Fin k, spacePartial i (D i t) x) =
      ε * viscousBoundaryFlux Ω ρ D U t -
        ε * ∫ x in Ω, ∑ i : Fin k, spacePartial i (U t) x ⬝ᵥ D i t x := by
  have hUt_cd : ContDiff ℝ 1 (U t) := contDiff_uncurry_apply hU t
  have hDt_cd : ∀ i, ContDiff ℝ 1 (D i t) := fun i ↦ contDiff_uncurry_apply (hD i) t
  have hUt_diff : Differentiable ℝ (U t) := hUt_cd.differentiable (by simp)
  have hF_cd : ContDiff ℝ 1 (fun x ↦ WithLp.toLp 2 (fun i : Fin k ↦ U t x ⬝ᵥ D i t x)) :=
    contDiff_toLp_sum' fun i ↦ contDiff_dotProduct' hUt_cd (hDt_cd i)
  have hgg := gaussGreen_smoothDomain hk hΩ hρ_cd hρ_pos hρ_zero hρ_norm hF_cd
  have hsurf_eq :
      -(∫ x, ⟪WithLp.toLp 2 (fun i : Fin k ↦ U t x ⬝ᵥ D i t x),
          gradient ρ x⟫_ℝ ∂(surfaceMeasure Ω)) =
        viscousBoundaryFlux Ω ρ D U t := by
    rw [viscousBoundaryFlux_def, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_sum]
    simp only [star_trivial, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hdiv_int :
      (∫ x in Ω, ∑ i : Fin k, spacePartial i (U t) x ⬝ᵥ D i t x) +
        (∫ x in Ω, U t x ⬝ᵥ ∑ i : Fin k, spacePartial i (D i t) x) =
        viscousBoundaryFlux Ω ρ D U t := by
    have hintA : IntegrableOn (fun x ↦ ∑ i : Fin k, spacePartial i (U t) x ⬝ᵥ D i t x) Ω := by
      have hcont : Continuous (fun x ↦ ∑ i : Fin k, spacePartial i (U t) x ⬝ᵥ D i t x) :=
        continuous_finsetSum _ fun i _ ↦
          (continuous_spacePartial' hUt_cd).dotProduct (hDt_cd i).continuous
      exact (hcont.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
    have hintB : IntegrableOn (fun x ↦ U t x ⬝ᵥ ∑ i : Fin k, spacePartial i (D i t) x) Ω := by
      have hcont : Continuous (fun x ↦ U t x ⬝ᵥ ∑ i : Fin k, spacePartial i (D i t) x) :=
        hUt_cd.continuous.dotProduct
          (continuous_finsetSum _ fun i _ ↦ continuous_spacePartial' (hDt_cd i))
      exact (hcont.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
        subset_closure
    rw [← integral_add hintA hintB, ← hsurf_eq, ← hgg]
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
    rw [divVec_eq_sum_single (hF_cd.differentiable (by simp) x), dotProduct_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (spacePartial_dotProduct_eq' hUt_diff ((hDt_cd i).differentiable (by simp)) x).symm
  rw [← hdiv_int]
  ring

/-- Viscous skew-symmetric energy rate identity:
`d/dt ‖U(t)‖_P^2 = -2 (∮_{∂Ω} Uᵀ (n_i A_i) U ds - ε ∮_{∂Ω} Uᵀ (n_i D_i) ds) -
2 ε ∫_Ω U_{x_i}ᵀ D_i dx`. -/
theorem viscous_energy_rate_identity (hk : 2 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin k) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {A B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i a b, ContDiff ℝ 1 (fun v ↦ A i v a b))
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hskew : IsSkewSymmetricSystem A B C)
    (ε : ℝ) {D : Fin k → ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hD : ∀ i, ContDiff ℝ 1 (D i).uncurry)
    {V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hV : ContDiff ℝ 1 V.uncurry) (hU : ContDiff ℝ 1 U.uncurry)
    {F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hsol : SolvesSkewFormIBVP Ω P A B C ε D V U F)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (energyNormSq Ω P U)
      (-2 * (boundaryEnergyFlux Ω ρ A V U t - ε * viscousBoundaryFlux Ω ρ D U t) -
        2 * ε * ∫ x in Ω, ∑ i : Fin k, spacePartial i (U t) x ⬝ᵥ D i t x) t := by
  have hUt_cd : ContDiff ℝ 1 (U t) := contDiff_uncurry_apply hU t
  have hVt_cd : ContDiff ℝ 1 (V t) := contDiff_uncurry_apply hV t
  have hdiv_int := integral_div_A_mulVec_eq hk hΩ hρ_cd hρ_pos hρ_zero hρ_norm hA hVt_cd hUt_cd
  have hvisc := viscous_green_identity hk hΩ hρ_cd hρ_pos hρ_zero hρ_norm ε hD hU t
  have hderiv := hasDerivAt_energyNormSq hΩ hP hU t
  have hpt : ∀ x ∈ Ω,
      U t x ⬝ᵥ (P *ᵥ timeDeriv U t x) +
        ∑ i : Fin k,
          (spacePartial i (U t) x ⬝ᵥ (A i (V t x) *ᵥ U t x) +
            U t x ⬝ᵥ spacePartial i (fun y ↦ A i (V t y) *ᵥ U t y) x) =
        ε * (U t x ⬝ᵥ ∑ i : Fin k, spacePartial i (D i t) x) := by
    intro x hx
    have hpde := hsol.2 t ht x hx
    have hdot := congrArg (fun w ↦ U t x ⬝ᵥ w) hpde
    simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul] at hdot
    have hzero := skew_volume_terms_zero hskew (V t x) (U t x) (fun i ↦ spacePartial i (U t) x)
    rw [Finset.sum_sub_distrib] at hzero
    rw [Finset.sum_add_distrib, dotProduct_sum]
    linarith
  have hint1 := integrableOn_timeDeriv_dotProduct hΩ P hU t
  have hint2 := integrableOn_div_A_mulVec hΩ hA hVt_cd hUt_cd
  have hsum : (∫ x in Ω, U t x ⬝ᵥ (P *ᵥ timeDeriv U t x)) +
      boundaryEnergyFlux Ω ρ A V U t =
      ε * ∫ x in Ω, U t x ⬝ᵥ ∑ i : Fin k, spacePartial i (D i t) x := by
    rw [boundaryEnergyFlux_def, ← hdiv_int, ← integral_add hint1 hint2, ← integral_const_mul]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet hpt
  refine hderiv.congr_deriv ?_
  linarith

/-- Viscous skew-symmetry plus dissipative interior flux (`0 ≤ ∑_i U_{x_i}ᵀ D_i`) and nonnegative
total boundary flux (`0 ≤ ∮ (Uᵀ (n_i A_i) U - ε Uᵀ (n_i D_i)) ds`) imply energy boundedness. -/
theorem viscous_energyBounded (hk : 2 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin k) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {A B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i a b, ContDiff ℝ 1 (fun v ↦ A i v a b))
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hskew : IsSkewSymmetricSystem A B C)
    {ε : ℝ} (hε : 0 ≤ ε)
    {D : Fin k → ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hD : ∀ i, ContDiff ℝ 1 (D i).uncurry)
    {V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hV : ContDiff ℝ 1 V.uncurry) (hU : ContDiff ℝ 1 U.uncurry)
    (hdiss : ∀ t ≥ (0 : ℝ), ∀ x ∈ Ω,
      0 ≤ ∑ i : Fin k, spacePartial i (U t) x ⬝ᵥ D i t x)
    {F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hsol : SolvesSkewFormIBVP Ω P A B C ε D V U F)
    (hbdy : ∀ τ ≥ (0 : ℝ),
      0 ≤ boundaryEnergyFlux Ω ρ A V U τ - ε * viscousBoundaryFlux Ω ρ D U τ) :
    IsEnergyBounded Ω P U F := by
  intro t ht
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) t,
      HasDerivAt (energyNormSq Ω P U)
        (-2 * (boundaryEnergyFlux Ω ρ A V U τ - ε * viscousBoundaryFlux Ω ρ D U τ) -
          2 * ε * ∫ x in Ω, ∑ i : Fin k, spacePartial i (U τ) x ⬝ᵥ D i τ x) τ :=
    fun τ hτ ↦ viscous_energy_rate_identity hk hΩ hρ_cd hρ_pos hρ_zero hρ_norm
      hP hA hskew ε hD hV hU hsol hτ.1
  have hmono : AntitoneOn (energyNormSq Ω P U) (Icc (0 : ℝ) t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hderiv τ (interior_subset hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ by
        have hτ0 := (interior_subset hτ).1
        have hb := hbdy τ hτ0
        have hint : 0 ≤ ∫ x in Ω, ∑ i : Fin k, spacePartial i (U τ) x ⬝ᵥ D i τ x :=
          setIntegral_nonneg hΩ.isOpen.measurableSet fun x hx ↦ hdiss τ hτ0 x hx
        nlinarith)
  rw [← energyNormSq_eq_initial hΩ P hsol.1]
  exact hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

/-- Viscous skew-symmetry plus dissipative interior flux and inhomogeneous boundary flux lower
bound `-∮ Gᵀ G ds ≤ ∮ (Uᵀ (n_i A_i) U - ε Uᵀ (n_i D_i)) ds` yield strong energy boundedness with
exact factor `2`. -/
theorem viscous_stronglyEnergyBounded (hk : 2 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin k) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {A B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i a b, ContDiff ℝ 1 (fun v ↦ A i v a b))
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hskew : IsSkewSymmetricSystem A B C)
    {ε : ℝ} (hε : 0 ≤ ε)
    {D : Fin k → ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hD : ∀ i, ContDiff ℝ 1 (D i).uncurry)
    {V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hV : ContDiff ℝ 1 V.uncurry) (hU : ContDiff ℝ 1 U.uncurry)
    (hdiss : ∀ t ≥ (0 : ℝ), ∀ x ∈ Ω,
      0 ≤ ∑ i : Fin k, spacePartial i (U t) x ⬝ᵥ D i t x)
    {F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hsol : SolvesSkewFormIBVP Ω P A B C ε D V U F)
    {m : ℕ} {G : ℝ → EuclideanSpace ℝ (Fin k) → (Fin m → ℝ)}
    (hG : Continuous G.uncurry)
    (hbdy : ∀ τ ≥ (0 : ℝ),
      -boundaryDataNormSq Ω G τ ≤
        boundaryEnergyFlux Ω ρ A V U τ - ε * viscousBoundaryFlux Ω ρ D U τ) :
    IsStronglyEnergyBounded Ω P U F G := by
  have hG_cont := continuous_boundaryDataNormSq hk hΩ hG
  intro t ht
  let E : ℝ → ℝ := fun s ↦ energyNormSq Ω P U s - 2 * ∫ τ in (0 : ℝ)..s, boundaryDataNormSq Ω G τ
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) t,
      HasDerivAt E
        ((-2 * (boundaryEnergyFlux Ω ρ A V U τ - ε * viscousBoundaryFlux Ω ρ D U τ) -
          2 * ε * ∫ x in Ω, ∑ i : Fin k, spacePartial i (U τ) x ⬝ᵥ D i τ x) -
          2 * boundaryDataNormSq Ω G τ) τ := by
    intro τ hτ
    have hE1 := viscous_energy_rate_identity hk hΩ hρ_cd hρ_pos hρ_zero hρ_norm
      hP hA hskew ε hD hV hU hsol hτ.1
    have hE2 := intervalIntegral.integral_hasDerivAt_right
      (hG_cont.intervalIntegrable 0 τ)
      (hG_cont.stronglyMeasurableAtFilter _ _)
      hG_cont.continuousAt
    exact hE1.sub (hE2.const_mul 2)
  have hmono : AntitoneOn E (Icc (0 : ℝ) t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hderiv τ (interior_subset hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ by
        have hτ0 := (interior_subset hτ).1
        have hb := hbdy τ hτ0
        have hint : 0 ≤ ∫ x in Ω, ∑ i : Fin k, spacePartial i (U τ) x ⬝ᵥ D i τ x :=
          setIntegral_nonneg hΩ.isOpen.measurableSet fun x hx ↦ hdiss τ hτ0 x hx
        nlinarith)
  have hle := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [E, intervalIntegral.integral_same, mul_zero, sub_zero,
    energyNormSq_eq_initial hΩ P hsol.1] at hle
  linarith

end EntropyAndViscousPropositions

end Papers.arxiv_2306_01297
