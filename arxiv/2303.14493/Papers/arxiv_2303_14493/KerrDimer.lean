module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I V Barashenkov, Frank Smuts, Alexander
   Chernyavsky, "Integrability and trajectory confinement in $\mathcal{PT}$-symmetric waveguide
   arrays", arXiv:2303.14493 (v1), https://arxiv.org/abs/2303.14493, DOI:
   https://doi.org/10.1088/1751-8121/acc3ce. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_14493.Defs
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kerr Cross-Stimulated $\mathcal{PT}$-Symmetric Dimer

Linearization, total power conservation, global well-posedness, the birefringent saturable
fiber amplifier equivalence, Bloch-sphere Stokes spin equivalence, polar coordinate reduction,
and canonical Hamiltonian Liouville integrability of the Kerr cross-stimulated dimer under
standard Lean axioms.

## Main declarations

- `kerrDimerLinearMatrix`, `isHermitian_kerrDimerLinearMatrix`, `hasFDerivAt_kerrDimerVF_zero`:
  Hermitian linearization at zero and unbroken linearized $\mathcal{PT}$-symmetry with
  eigenvalues `±1`.
- `totalPower_eq_of_isIntegralCurveOn_kerrDimer`, `existsUnique_global_kerrDimer`: total power
  conservation and global existence and uniqueness on `ℝ`.
- `fiberAmplifier_of_kerrDimer`: birefringent saturable fiber amplifier transformation.
- `isIntegralCurve_stokesVector_kerrDimer`, `norm_sq_eq_of_isIntegralCurve_kerrSpinVF`:
  Bloch-sphere spin equivalence and direct sphere confinement.
- `hasDerivAt_kerrPolarToSpin`, `kerrConservedXi_const`, `kerrPolar_radius_sq`: polar
  coordinate reduction, conservation of `ξ`, and radial sphere identity.
- `kerrHamiltonian_eq_radius_sq_sub`, `hamiltonianVectorField_kerrHamiltonian`,
  `kerrHamiltonian_pXi_eq_integral`, `poissonBracket_kerrHamiltonian_xi`,
  `fderiv_kerrHamiltonian_xi_linearIndependent`: canonical Hamiltonian formulation, conjugate
  momentum integral, Poisson involution, and Liouville integrability.

## Source correspondence (`arXiv:2303.14493v1`, `BARASHENKOV_JPhysA_118177_CLEAN.tex`)

- Section 3.1 (`\label{nlin_cross}`, L503–551): `\eqref{A3A4}`, saturable fiber amplifier
  system, `\eqref{E1E2}`, and spin system `\eqref{32nd}`.
- Section 3.2 (L556–625): polar map `\eqref{pola}`, `\eqref{NewVars1}`, conserved integral
  `\eqref{cq}`, sphere relation `\eqref{HH}`, and Hamiltonian `\eqref{HR}`–`\eqref{HHH}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_14493

open Filter Metric Set TauCeti
open scoped Matrix RealInnerProductSpace Topology

/-! ### 1. Linearization, Power Conservation, and Global Flow -/

/-- Hermitian coefficient matrix `!![0, -1; -1, 0]` of `i ∂_t (u, v) = A (u, v)` at the
origin for the Kerr dimer. -/
noncomputable def kerrDimerLinearMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; -1, 0]

theorem kerrDimerLinearMatrix_def : kerrDimerLinearMatrix = !![(0 : ℂ), -1; -1, 0] := by rfl

@[simp] theorem kerrDimerLinearMatrix_apply (i j : Fin 2) :
    kerrDimerLinearMatrix i j = !![(0 : ℂ), -1; -1, 0] i j := by rfl

/-- Continuous `ℝ`-linear map `(u, v) ↦ (i v, i u)` giving the linearization of `kerrDimerVF`
at the origin. -/
noncomputable def kerrDimerLinearCLM : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  let mulI : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
  (mulI.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
    (mulI.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

theorem kerrDimerLinearCLM_def :
    kerrDimerLinearCLM =
      let mulI : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
      (mulI.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
        (mulI.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) := by rfl

@[simp] theorem kerrDimerLinearCLM_apply (p : ℂ × ℂ) :
    kerrDimerLinearCLM p = (Complex.I * p.2, Complex.I * p.1) := by rfl

/-- The matrix equation `i ∂_t ![u, v] = kerrDimerLinearMatrix *ᵥ ![u, v]` agrees with
`kerrDimerLinearCLM (u, v)`. -/
theorem kerrDimerLinearMatrix_mulVec_eq (p : ℂ × ℂ) :
    ![Complex.I * (kerrDimerLinearCLM p).1, Complex.I * (kerrDimerLinearCLM p).2] =
      kerrDimerLinearMatrix *ᵥ ![p.1, p.2] := by
  ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, ← mul_assoc]

/-- The linearized matrix `kerrDimerLinearMatrix` is Hermitian. -/
theorem isHermitian_kerrDimerLinearMatrix : kerrDimerLinearMatrix.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit eigenvector `![1, -1]` of `kerrDimerLinearMatrix` with eigenvalue `+1`. -/
theorem kerrDimerLinearMatrix_mulVec_one_neg_one :
    kerrDimerLinearMatrix *ᵥ ![1, -1] = (1 : ℂ) • ![1, -1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Explicit eigenvector `![1, 1]` of `kerrDimerLinearMatrix` with eigenvalue `-1`. -/
theorem kerrDimerLinearMatrix_mulVec_one_one :
    kerrDimerLinearMatrix *ᵥ ![1, 1] = (-1 : ℂ) • ![1, 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Every eigenvalue of `kerrDimerLinearMatrix` is `±1`. -/
theorem eigenvalues_kerrDimerLinearMatrix (i : Fin 2) :
    Matrix.IsHermitian.eigenvalues isHermitian_kerrDimerLinearMatrix i = 1 ∨
      Matrix.IsHermitian.eigenvalues isHermitian_kerrDimerLinearMatrix i = -1 := by
  let hA := isHermitian_kerrDimerLinearMatrix
  let w := hA.eigenvectorBasis i
  have hmul := hA.mulVec_eigenvectorBasis i
  have h0 := congrFun hmul 0
  have h1 := congrFun hmul 1
  simp only [Matrix.mulVec, dotProduct, Fin.isValue, kerrDimerLinearMatrix_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two, zero_mul,
    Matrix.cons_val_one, neg_mul, one_mul, zero_add, Pi.smul_apply, Complex.real_smul,
    add_zero] at h0 h1
  have hne : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra! h
    have hw0 : w = 0 := by ext j; fin_cases j <;> simp [h.1, h.2]
    have hnorm : ‖w‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    simp [hw0] at hnorm
  set μ : ℂ := (Matrix.IsHermitian.eigenvalues hA i : ℂ)
  have hsq : μ ^ 2 = 1 := by
    rcases hne with hw | hw
    · refine mul_right_cancel₀ hw ?_
      calc μ ^ 2 * w 0 = μ * (μ * w 0) := by ring
        _ = μ * (-w 1) := by rw [← h0]
        _ = -(-w 0) := by rw [mul_neg, ← h1]
        _ = 1 * w 0 := by ring
    · refine mul_right_cancel₀ hw ?_
      calc μ ^ 2 * w 1 = μ * (μ * w 1) := by ring
        _ = μ * (-w 0) := by rw [← h1]
        _ = -(-w 1) := by rw [mul_neg, ← h0]
        _ = 1 * w 1 := by ring
  exact sq_eq_one_iff.mp (Complex.ofReal_injective (by push_cast; exact hsq))

private lemma hasFDerivAt_normSq_mul_zero (c : ℂ) {f₁ f₂ : (ℂ × ℂ) → ℂ} {L₁ L₂ : (ℂ × ℂ) →L[ℝ] ℂ}
    (h₁ : HasFDerivAt f₁ L₁ 0) (h₂ : HasFDerivAt f₂ L₂ 0) (hz₁ : f₁ 0 = 0) (hz₂ : f₂ 0 = 0) :
    HasFDerivAt (fun p : ℂ × ℂ ↦ c * (Complex.normSq (f₁ p) : ℂ) * f₂ p)
      (0 : (ℂ × ℂ) →L[ℝ] ℂ) 0 := by
  have hd : DifferentiableAt ℝ (fun p : ℂ × ℂ ↦ (Complex.normSq (f₁ p) : ℂ)) 0 := by
    have hre := (Complex.reCLM.hasFDerivAt.comp 0 h₁).differentiableAt
    have him := (Complex.imCLM.hasFDerivAt.comp 0 h₁).differentiableAt
    convert Complex.ofRealCLM.differentiableAt.comp 0 ((hre.mul hre).add (him.mul him))
    simp [Complex.normSq_apply]
  convert (hd.hasFDerivAt.const_mul c).mul h₂ using 1
  refine ContinuousLinearMap.ext fun p ↦ ?_; simp [hz₁, hz₂]

/-- Fréchet derivative of `kerrDimerVF γ` at the origin equals `kerrDimerLinearCLM`,
independent of `γ`. -/
theorem hasFDerivAt_kerrDimerVF_zero (γ : ℝ) :
    HasFDerivAt (kerrDimerVF γ) kerrDimerLinearCLM 0 := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℂ ℂ) (0 : ℂ × ℂ) := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℂ ℂ) (0 : ℂ × ℂ) := hasFDerivAt_snd
  have hc1 := hasFDerivAt_normSq_mul_zero Complex.I hfst hfst rfl rfl
  have hc2 := hasFDerivAt_normSq_mul_zero (γ : ℂ) hsnd hfst rfl rfl
  have hc3 := hasFDerivAt_normSq_mul_zero Complex.I hsnd hsnd rfl rfl
  have hc4 := hasFDerivAt_normSq_mul_zero (γ : ℂ) hfst hsnd rfl rfl
  convert (((hsnd.const_mul Complex.I).add hc1).add hc2).prodMk
    (((hfst.const_mul Complex.I).add hc3).sub hc4) using 1
  · funext p; rw [kerrDimerVF_apply]; ext <;> simp [mul_assoc]
  · refine ContinuousLinearMap.ext fun p ↦ ?_; simp [kerrDimerLinearCLM_apply]

private lemma hasDerivWithinAt_normSq_complex {u : ℝ → ℂ} {u' : ℂ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r ↦ Complex.normSq (u r)) (2 * (star (u t) * u').re) s t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hu
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hu
  convert (hre.pow 2).add (him.pow 2) using 1
  · ext r; simp [Complex.normSq_apply, sq]
  · simp [Complex.mul_re]; ring

private lemma hasDerivWithinAt_totalPower_of_smul {γ c : ℝ} {p : ℝ → ℂ × ℂ} {s : Set ℝ} {t : ℝ}
    (hp : HasDerivWithinAt p (c • kerrDimerVF γ (p t)) s t) :
    HasDerivWithinAt (fun r ↦ totalPower (p r)) 0 s t := by
  have hp1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t hp
  have hp2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t hp
  have hzero : 2 * (star (p t).1 * ((c : ℂ) * (kerrDimerVF γ (p t)).1)).re +
      2 * (star (p t).2 * ((c : ℂ) * (kerrDimerVF γ (p t)).2)).re = 0 := by
    simp only [kerrDimerVF_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.normSq_apply]
    ring
  convert (hasDerivWithinAt_normSq_complex hp1).add (hasDerivWithinAt_normSq_complex hp2) using 1
  · funext r; simp only [totalPower_apply]; rfl
  · change 0 = 2 * (star (p t).1 * (c • (kerrDimerVF γ (p t)).1)).re +
      2 * (star (p t).2 * (c • (kerrDimerVF γ (p t)).2)).re
    simp only [Complex.real_smul]; exact hzero.symm

private lemma const_of_hasDerivWithinAt_zero {α : Type*} {f : α → ℝ} {p : ℝ → α} {s : Set ℝ}
    (hs : IsPreconnected s) (hd : ∀ r ∈ s, HasDerivWithinAt (fun x ↦ f (p x)) 0 s r)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) : f (p t) = f (p t₀) := by
  simpa [sub_eq_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x ↦ f (p x)) (f' := fun _ ↦ (0 : ℝ)) (C := 0) hd (fun _ _ ↦ by simp)
    (isPreconnected_iff_ordConnected.mp hs).convex ht₀ ht

/-- Along any solution of the linearized equation `(u', v') = (i v, i u)`, total optical power
is conserved. -/
theorem kerrDimer_linearized_power_const {p : ℝ → ℂ × ℂ} {s : Set ℝ} (hs : IsPreconnected s)
    (hp : IsIntegralCurveOn p (fun _ ↦ kerrDimerLinearCLM) s) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) : totalPower (p t) = totalPower (p t₀) := by
  refine const_of_hasDerivWithinAt_zero hs (fun r hr ↦ ?_) ht₀ ht
  have hp1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt r (hp r hr)
  have hp2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt r (hp r hr)
  have hzero : 2 * (star (p r).1 * (kerrDimerLinearCLM (p r)).1).re +
      2 * (star (p r).2 * (kerrDimerLinearCLM (p r)).2).re = 0 := by
    simp only [kerrDimerLinearCLM_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  convert (hasDerivWithinAt_normSq_complex hp1).add (hasDerivWithinAt_normSq_complex hp2) using 1
  · funext x; simp only [totalPower_apply]; rfl
  · exact hzero.symm

/-- Total optical power `|u|² + |v|²` is conserved along any integral curve of `kerrDimerVF γ`
on a preconnected set `s`. -/
theorem totalPower_eq_of_isIntegralCurveOn_kerrDimer {γ : ℝ} {p : ℝ → ℂ × ℂ} {s : Set ℝ}
    (hs : IsPreconnected s) (hp : IsIntegralCurveOn p (fun _ ↦ kerrDimerVF γ) s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) : totalPower (p t) = totalPower (p t₀) := by
  refine const_of_hasDerivWithinAt_zero hs (fun r hr ↦ ?_) ht₀ ht
  have hpr : HasDerivWithinAt p (kerrDimerVF γ (p r)) s r := hp r hr
  exact hasDerivWithinAt_totalPower_of_smul (one_smul ℝ (kerrDimerVF γ (p r)) ▸ hpr)

private lemma mem_closedBall_of_totalPower_eq {p p₀ : ℂ × ℂ} (hp : totalPower p = totalPower p₀) :
    p ∈ closedBall (0 : ℂ × ℂ) (Real.sqrt (totalPower p₀) + 1) := by
  rw [mem_closedBall, dist_zero_right, Prod.norm_def]
  have hle : ∀ z w : ℂ, Complex.normSq z + Complex.normSq w = totalPower p₀ →
      ‖z‖ ≤ Real.sqrt (totalPower p₀) := fun z w h ↦ by
    rw [← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_le_sqrt
      (by rw [← Complex.normSq_eq_norm_sq, ← h]; linarith [Complex.normSq_nonneg w])
  rw [totalPower_apply] at hp
  linarith [max_le (hle p.1 p.2 hp) (hle p.2 p.1 (by rw [add_comm]; exact hp))]

/-- Global existence and uniqueness for the Kerr cross-stimulated dimer on `ℝ` for arbitrary
`γ : ℝ` and initial data `p₀ : ℂ × ℂ`, preserving total optical power for all `t`. -/
theorem existsUnique_global_kerrDimer (γ : ℝ) (p₀ : ℂ × ℂ) :
    ∃ p : ℝ → ℂ × ℂ,
      p 0 = p₀ ∧ IsIntegralCurve p (fun _ ↦ kerrDimerVF γ) ∧
      (∀ t : ℝ, totalPower (p t) = totalPower p₀) ∧
      ∀ q : ℝ → ℂ × ℂ, q 0 = p₀ → IsIntegralCurve q (fun _ ↦ kerrDimerVF γ) → q = p := by
  let K : Set (ℂ × ℂ) := closedBall 0 (Real.sqrt (totalPower p₀) + 1)
  have hK : IsCompact K := isCompact_closedBall 0 _
  have hv_fwd : ContDiffOn ℝ 1 (kerrDimerVF γ) univ :=
    ((contDiff_kerrDimerVF γ).of_le (by simp)).contDiffOn
  have hv_bwd : ContDiffOn ℝ 1 (fun x ↦ -kerrDimerVF γ x) univ :=
    (((contDiff_kerrDimerVF γ).neg).of_le (by simp)).contDiffOn
  have htrap : ∀ (c : ℝ) (T : ℝ) (δ : ℝ → ℂ × ℂ), 0 < T → δ 0 = p₀ →
      (∀ t ∈ Ico 0 T, δ t ∈ univ ∧ HasDerivWithinAt δ (c • kerrDimerVF γ (δ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, δ t ∈ K := fun c T δ _ hδ0 hδ t ht ↦ mem_closedBall_of_totalPower_eq <|
    hδ0 ▸ const_of_hasDerivWithinAt_zero isPreconnected_Ico
      (fun r hr ↦ hasDerivWithinAt_totalPower_of_smul ((hδ r hr).2.mono Ico_subset_Ici_self))
      ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht
  obtain ⟨pf, hpf0, hpf_sol, hpf_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ hv_fwd (mem_univ p₀) hK (subset_univ K)
    (fun T δ hT hδ0 hδ ↦ htrap 1 T δ hT hδ0 (by simpa [one_smul] using hδ))
  obtain ⟨pb, hpb0, hpb_sol, hpb_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ hv_bwd (mem_univ p₀) hK (subset_univ K)
    (fun T δ hT hδ0 hδ ↦ htrap (-1) T δ hT hδ0 (by simpa [neg_one_smul] using hδ))
  let p : ℝ → ℂ × ℂ := fun t ↦ if 0 ≤ t then pf t else pb (-t)
  have hp0 : p 0 = p₀ := by simp [p, hpf0]
  have hp_sol : IsIntegralCurve p (fun _ ↦ kerrDimerVF γ) := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hrev : HasDerivAt (fun s ↦ pb (-s)) (kerrDimerVF γ (pb (-t))) t := by
        convert (hpb_sol (-t) (neg_nonneg.mpr ht.le)).2.2.scomp t (hasDerivAt_neg t) using 1
        · rfl
        · simp
      rw [show p t = pb (-t) by simp [p, not_le.mpr ht]]
      exact hrev.congr_of_eventuallyEq
        (Filter.mem_of_superset (Iio_mem_nhds ht) fun s hs ↦ by simp [p, not_le.mpr hs])
    · have hright : HasDerivWithinAt p (kerrDimerVF γ (p 0)) (Ici 0) 0 := by
        rw [hp0, ← hpf0]
        exact ((hpf_sol 0 le_rfl).2.2).hasDerivWithinAt.congr
          (fun s hs ↦ by simp [p, mem_Ici.mp hs]) (by simp [p])
      have hleft : HasDerivWithinAt p (kerrDimerVF γ (p 0)) (Iic 0) 0 := by
        have hpb_at0 : HasDerivAt pb (-kerrDimerVF γ (pb (-0))) (-0) := by
          simpa using (hpb_sol 0 le_rfl).2.2
        have hrev : HasDerivWithinAt (fun s ↦ pb (-s)) (kerrDimerVF γ (pb 0)) (Iic 0) 0 := by
          convert (hpb_at0.scomp 0 (hasDerivAt_neg (0 : ℝ))).hasDerivWithinAt using 1
          · rfl
          · simp
        rw [hp0, ← hpb0]
        refine hrev.congr (fun s hs ↦ ?_) (by simp [p, hpf0, hpb0])
        rcases eq_or_lt_of_le hs with rfl | hlt
        · simp [p, hpf0, hpb0]
        · simp [p, not_le.mpr hlt]
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · rw [show p t = pf t by simp [p, ht.le]]
      exact ((hpf_sol t ht.le).2.2).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioi_mem_nhds ht) fun s hs ↦ by simp [p, hs.le])
  refine ⟨p, hp0, hp_sol, fun t ↦ ?_, fun q hq0 hq_sol ↦ ?_⟩
  · have hpow := totalPower_eq_of_isIntegralCurveOn_kerrDimer isPreconnected_univ
      (hp_sol.isIntegralCurveOn univ) (mem_univ 0) (mem_univ t)
    rwa [hp0] at hpow
  · ext1 t
    rcases le_total 0 t with ht | ht
    · rw [show p t = pf t by simp [p, ht]]
      exact hpf_uniq q hq0 (fun s _ ↦ ⟨mem_univ _, (hq_sol s).hasDerivWithinAt⟩) ht
    · have hq_neg := hpb_uniq (fun s ↦ q (-s)) (by simpa using hq0) fun s _ ↦ ⟨mem_univ _, by
        convert ((hq_sol (-s)).scomp s (hasDerivAt_neg s)).hasDerivWithinAt using 1
        · rfl
        · dsimp only; rw [neg_one_smul]⟩
      rcases eq_or_lt_of_le ht with rfl | hlt
      · rw [hq0, hp0]
      · rw [show p t = pb (-t) by simp [p, not_le.mpr hlt]]
        simpa using hq_neg (neg_nonneg.mpr ht)

/-! ### 2. Birefringent Saturable Fiber Amplifier Transformation -/

/-- The transformation `E₁(t) = exp((γ/2) ∫₀ᵗ (|u|² - |v|²) ds) u(t)`,
`E₂(t) = exp((γ/2) ∫₀ᵗ (|u|² - |v|²) ds) v(t)` carries solutions `(u, v)` of `kerrDimerVF γ`
with total power `2 R > 0` and `γ = γ_tilde / R` to solutions of the birefringent saturable
fiber amplifier system. -/
theorem fiberAmplifier_of_kerrDimer {R γ_tilde γ : ℝ} (hR : 0 < R) (hγ : γ = γ_tilde / R)
    {u v : ℝ → ℂ} (hp : IsIntegralCurve (fun t ↦ (u t, v t)) (fun _ ↦ kerrDimerVF γ))
    (hp0 : totalPower (u 0, v 0) = 2 * R) :
    let Φ : ℝ → ℝ := fun t ↦
      Real.exp ((γ / 2) * ∫ s in (0 : ℝ)..t, (Complex.normSq (u s) - Complex.normSq (v s)))
    let E₁ : ℝ → ℂ := fun t ↦ (Φ t : ℂ) * u t
    let E₂ : ℝ → ℂ := fun t ↦ (Φ t : ℂ) * v t
    Differentiable ℝ E₁ ∧ Differentiable ℝ E₂ ∧
      (∀ t : ℝ, 0 < Complex.normSq (E₁ t) + Complex.normSq (E₂ t)) ∧
      (∀ t : ℝ, Complex.I * deriv E₁ t + E₂ t +
          ((2 * R * Complex.normSq (E₁ t) /
            (Complex.normSq (E₁ t) + Complex.normSq (E₂ t)) : ℝ) : ℂ) * E₁ t =
        Complex.I * (γ_tilde : ℂ) * E₁ t) ∧
      (∀ t : ℝ, Complex.I * deriv E₂ t + E₁ t +
          ((2 * R * Complex.normSq (E₂ t) /
            (Complex.normSq (E₁ t) + Complex.normSq (E₂ t)) : ℝ) : ℂ) * E₂ t =
        -Complex.I * (γ_tilde : ℂ) * E₂ t) := by
  intro Φ E₁ E₂
  have hd_cont : Continuous (fun s ↦ Complex.normSq (u s) - Complex.normSq (v s)) :=
    (Complex.continuous_normSq.comp (continuous_fst.comp hp.continuous)).sub
      (Complex.continuous_normSq.comp (continuous_snd.comp hp.continuous))
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ
      (Φ t * (γ / 2 * (Complex.normSq (u t) - Complex.normSq (v t)))) t := fun t ↦
    ((intervalIntegral.integral_hasDerivAt_right (hd_cont.intervalIntegrable 0 t)
      (hd_cont.stronglyMeasurableAtFilter _ _) hd_cont.continuousAt).const_mul (γ / 2)).exp
  have hE₁_deriv : ∀ t : ℝ, HasDerivAt E₁
      (((Φ t * (γ / 2 * (Complex.normSq (u t) - Complex.normSq (v t))) : ℝ) : ℂ) * u t +
        (Φ t : ℂ) * (kerrDimerVF γ (u t, v t)).1) t := fun t ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hΦ_deriv t)).mul
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hp t))
  have hE₂_deriv : ∀ t : ℝ, HasDerivAt E₂
      (((Φ t * (γ / 2 * (Complex.normSq (u t) - Complex.normSq (v t))) : ℝ) : ℂ) * v t +
        (Φ t : ℂ) * (kerrDimerVF γ (u t, v t)).2) t := fun t ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hΦ_deriv t)).mul
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hp t))
  have hpow : ∀ t : ℝ, Complex.normSq (u t) + Complex.normSq (v t) = 2 * R := fun t ↦ by
    have h := totalPower_eq_of_isIntegralCurveOn_kerrDimer isPreconnected_univ
      (hp.isIntegralCurveOn univ) (mem_univ 0) (mem_univ t)
    simp only [totalPower_apply] at h hp0; linarith
  have hE_sum : ∀ t : ℝ,
      Complex.normSq (E₁ t) + Complex.normSq (E₂ t) = (Φ t) ^ 2 * (2 * R) := fun t ↦ by
    simp only [E₁, E₂, Complex.normSq_mul, Complex.normSq_ofReal]; rw [← mul_add, hpow t]; ring
  have hE_pos : ∀ t : ℝ, 0 < Complex.normSq (E₁ t) + Complex.normSq (E₂ t) := fun t ↦ by
    rw [hE_sum t]; exact mul_pos (sq_pos_of_pos (Real.exp_pos _)) (by linarith)
  have hratio (w : ℝ → ℂ) (t : ℝ) :
      2 * R * Complex.normSq ((Φ t : ℂ) * w t) /
        (Complex.normSq (E₁ t) + Complex.normSq (E₂ t)) = Complex.normSq (w t) := by
    rw [hE_sum t]; simp only [Complex.normSq_mul, Complex.normSq_ofReal]
    have hΦ : Φ t ≠ 0 := Real.exp_ne_zero _
    field_simp [hΦ, hR.ne']
  have hγR : γ * R = γ_tilde := by rw [hγ]; field_simp [hR.ne']
  refine ⟨fun t ↦ (hE₁_deriv t).differentiableAt, fun t ↦ (hE₂_deriv t).differentiableAt,
      hE_pos, fun t ↦ ?_, fun t ↦ ?_⟩
  · have h2R : R = (Complex.normSq (u t) + Complex.normSq (v t)) / 2 := by linarith [hpow t]
    rw [(hE₁_deriv t).deriv, hratio u t, ← hγR, h2R]
    simp only [E₁, E₂, kerrDimerVF_apply]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  · have h2R : R = (Complex.normSq (u t) + Complex.normSq (v t)) / 2 := by linarith [hpow t]
    rw [(hE₂_deriv t).deriv, hratio v t, ← hγR, h2R]
    simp only [E₁, E₂, kerrDimerVF_apply]; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-! ### 3. Stokes / Spin Equivalence -/

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ τ : ℝ}
    (h₀ : HasDerivAt f₀ d₀ τ) (h₁ : HasDerivAt f₁ d₁ τ) (h₂ : HasDerivAt f₂ d₂ τ) :
    HasDerivAt (fun t ↦ !₂[f₀ t, f₁ t, f₂ t]) !₂[d₀, d₁, d₂] τ := by
  have hpi : HasDerivAt (fun t (i : Fin 3) ↦ ![f₀ t, f₁ t, f₂ t] i) ![d₀, d₁, d₂] τ := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    τ hpi

private lemma norm_sq_vec3 (a b c : ℝ) : ‖!₂[a, b, c]‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; rfl

private lemma stokes_kerr_deriv_aux (γ : ℝ) (p : ℂ × ℂ) :
    let u' := (1 / 2 : ℝ) • (kerrDimerVF γ p).1
    let v' := (1 / 2 : ℝ) • (kerrDimerVF γ p).2
    let R := (Complex.normSq p.1 + Complex.normSq p.2) / 2
    (star u' * p.2 + star p.1 * v').re = kerrSpinVF γ R (stokesVector p) 0 ∧
      -(star u' * p.2 + star p.1 * v').im = kerrSpinVF γ R (stokesVector p) 1 ∧
      (2 * (star p.1 * u').re - 2 * (star p.2 * v').re) / 2 =
        kerrSpinVF γ R (stokesVector p) 2 := by
  intro u' v' R
  have hk0 : kerrSpinVF γ R (stokesVector p) 0 =
      -(stokesVector p 1) * stokesVector p 2 - γ * stokesVector p 0 * stokesVector p 2 := by
    rw [kerrSpinVF_apply]; rfl
  have hk1 : kerrSpinVF γ R (stokesVector p) 1 =
      -(stokesVector p 2) + stokesVector p 0 * stokesVector p 2 -
        γ * stokesVector p 1 * stokesVector p 2 := by
    rw [kerrSpinVF_apply]; rfl
  have hk2 : kerrSpinVF γ R (stokesVector p) 2 =
      stokesVector p 1 + γ * (R ^ 2 - stokesVector p 2 ^ 2) := by
    rw [kerrSpinVF_apply]; rfl
  rw [hk0, hk1, hk2]
  simp only [u', v', R, stokesVector_zero, stokesVector_one, stokesVector_two,
    Complex.real_smul, kerrDimerVF_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  refine ⟨by ring, by ring, by ring⟩

/-- In slow time `τ = 2 t`, the Stokes vector `S(τ) = stokesVector (p (τ / 2))` of any
solution `p` of `kerrDimerVF γ` solves `kerrSpinVF γ R` with `R = totalPower (p 0) / 2`
and remains on the sphere of radius `R`. -/
theorem isIntegralCurve_stokesVector_kerrDimer {γ : ℝ} {p : ℝ → ℂ × ℂ}
    (hp : IsIntegralCurve p (fun _ ↦ kerrDimerVF γ)) :
    let R := totalPower (p 0) / 2
    IsIntegralCurve (fun τ ↦ stokesVector (p (τ / 2))) (fun _ ↦ kerrSpinVF γ R) ∧
      ∀ τ : ℝ, ‖stokesVector (p (τ / 2))‖ = R := by
  intro R
  have hpow : ∀ t : ℝ, totalPower (p t) = 2 * R := fun t ↦ by
    have h := totalPower_eq_of_isIntegralCurveOn_kerrDimer isPreconnected_univ
      (hp.isIntegralCurveOn univ) (mem_univ 0) (mem_univ t)
    dsimp only [R]; linarith
  refine ⟨fun τ ↦ ?_, fun τ ↦ by rw [norm_stokesVector, hpow (τ / 2)]; ring⟩
  have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) τ := by
    simpa using (hasDerivAt_id τ).div_const 2
  have hp_half := (hp (τ / 2)).scomp τ hhalf
  have hu := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt τ hp_half
  have hv := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt τ hp_half
  have hprod := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt τ hu).mul hv
  have hR_eq : R = (Complex.normSq (p (τ / 2)).1 + Complex.normSq (p (τ / 2)).2) / 2 := by
    have hpow' : Complex.normSq (p (τ / 2)).1 + Complex.normSq (p (τ / 2)).2 = 2 * R := by
      simpa [totalPower_apply] using hpow (τ / 2)
    linarith
  obtain ⟨hx, hy, hz⟩ := stokes_kerr_deriv_aux γ (p (τ / 2))
  have hX : HasDerivAt (fun s ↦ (stokesVector (p (s / 2))) 0)
      ((kerrSpinVF γ R (stokesVector (p (τ / 2)))) 0) τ := by
    convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hprod using 1
    · funext s; simp only [stokesVector_zero]; rfl
    · rw [hR_eq]; exact hx.symm
  have hY : HasDerivAt (fun s ↦ (stokesVector (p (s / 2))) 1)
      ((kerrSpinVF γ R (stokesVector (p (τ / 2)))) 1) τ := by
    convert (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hprod).neg using 1
    · funext s; simp only [stokesVector_one]; rfl
    · rw [hR_eq]; exact hy.symm
  have hZ : HasDerivAt (fun s ↦ (stokesVector (p (s / 2))) 2)
      ((kerrSpinVF γ R (stokesVector (p (τ / 2)))) 2) τ := by
    have hu_sq := (hasDerivWithinAt_normSq_complex hu.hasDerivWithinAt).hasDerivAt Filter.univ_mem
    have hv_sq := (hasDerivWithinAt_normSq_complex hv.hasDerivWithinAt).hasDerivAt Filter.univ_mem
    convert (hu_sq.sub hv_sq).div_const 2 using 1
    · funext s; simp only [stokesVector_two]; rfl
    · rw [hR_eq]; exact hz.symm
  convert hasDerivAt_vec3 hX hY hZ using 1
  · ext s i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl

/-- Directly for the Bloch-sphere spin vector field `kerrSpinVF γ R`, any integral curve
starting on the sphere `‖S τ₀‖ = R` remains on `‖S τ‖ = R` for all `τ`. -/
theorem norm_sq_eq_of_isIntegralCurve_kerrSpinVF {γ R τ₀ : ℝ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (hS : IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R))
    (hR : ‖S τ₀‖ = R) (τ : ℝ) : ‖S τ‖ = R := by
  have hR_nn : 0 ≤ R := hR ▸ norm_nonneg (S τ₀)
  have hcomp : ∀ i : Fin 3, ∀ t : ℝ,
      HasDerivAt (fun s ↦ S s i) (kerrSpinVF γ R (S t) i) t := fun i t ↦
    (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hS t)
  let f : ℝ → ℝ := fun t ↦ ‖S t‖ ^ 2 - R ^ 2
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-2 * γ * S t 2 * f t) t := fun t ↦ by
    have hsum := (((hcomp 0 t).pow 2).add ((hcomp 1 t).pow 2)).add ((hcomp 2 t).pow 2)
    convert hsum.sub (hasDerivAt_const t (R ^ 2)) using 1
    · funext s; simp only [f, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; rfl
    · have hk0 : kerrSpinVF γ R (S t) 0 = -S t 1 * S t 2 - γ * S t 0 * S t 2 := by
        rw [kerrSpinVF_apply]; rfl
      have hk1 : kerrSpinVF γ R (S t) 1 = -S t 2 + S t 0 * S t 2 - γ * S t 1 * S t 2 := by
        rw [kerrSpinVF_apply]; rfl
      have hk2 : kerrSpinVF γ R (S t) 2 = S t 1 + γ * (R ^ 2 - S t 2 ^ 2) := by
        rw [kerrSpinVF_apply]; rfl
      simp only [f, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hk0, hk1, hk2]; ring
  let A : ℝ → ℝ := fun t ↦ ∫ s in τ₀..t, (2 * γ * S s 2)
  have hA_cont : Continuous (fun s ↦ 2 * γ * S s 2) :=
    continuous_const.mul
      ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2).continuous.comp hS.continuous)
  have hprod_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ f s * Real.exp (A s)) 0 t := fun t ↦ by
    have hA_d := intervalIntegral.integral_hasDerivAt_right (hA_cont.intervalIntegrable τ₀ t)
      (hA_cont.stronglyMeasurableAtFilter _ _) hA_cont.continuousAt
    convert (hf_deriv t).mul hA_d.exp using 1; ring
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hprod_deriv t).differentiableAt)
    (fun t ↦ (hprod_deriv t).deriv) τ τ₀
  have hf0 : f τ₀ = 0 := by simp [f, hR]
  rw [hf0, zero_mul] at hconst
  have hsq : ‖S τ‖ ^ 2 = R ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_right (Real.exp_ne_zero _))
  rwa [← sq_eq_sq₀ (norm_nonneg _) hR_nn]

/-! ### 4. Polar Coordinates and Conserved `ξ` -/

/-- Polar-to-spin map `S(τ) = (X(η(τ), θ(τ)), Y(η(τ), θ(τ)), Z(τ))` converts the polar ODEs
`η' = γ Z`, `θ' = Z`, `Z' = Y + γ (X² + Y²)` into the Kerr spin system `kerrSpinVF γ R`
on `X² + Y² + Z² = R²`, and keeps `‖S‖²` instantaneously stationary (`d/dτ ‖S‖² = 0`). -/
theorem hasDerivAt_kerrPolarToSpin {γ R τ : ℝ} {η θ Z : ℝ → ℝ}
    (hη : HasDerivAt η (γ * Z τ) τ) (hθ : HasDerivAt θ (Z τ) τ)
    (hZ : HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
      ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 + (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) :
    let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
      !₂[(kerrPolarToSpin γ (η s) (θ s)).1, (kerrPolarToSpin γ (η s) (θ s)).2, Z s]
    HasDerivAt (fun s ↦ ‖S s‖ ^ 2) 0 τ ∧
      ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2 + Z τ ^ 2 = R ^ 2 →
        HasDerivAt S (kerrSpinVF γ R (S τ)) τ) := by
  intro S
  have hpos : 1 + γ ^ 2 ≠ 0 := by positivity
  have hexp : HasDerivAt (fun s ↦ Real.exp (-η s)) (Real.exp (-η τ) * -(γ * Z τ)) τ :=
    hη.neg.exp
  have hX : HasDerivAt (fun s ↦ (kerrPolarToSpin γ (η s) (θ s)).1)
      (-(kerrPolarToSpin γ (η τ) (θ τ)).2 * Z τ -
        γ * (kerrPolarToSpin γ (η τ) (θ τ)).1 * Z τ) τ := by
    convert (hasDerivAt_const τ (1 / (1 + γ ^ 2))).add (hexp.mul hθ.cos) using 1
    · funext s; simp [kerrPolarToSpin_apply]
    · simp only [kerrPolarToSpin_apply]; field_simp [hpos]; ring
  have hY : HasDerivAt (fun s ↦ (kerrPolarToSpin γ (η s) (θ s)).2)
      (-Z τ + (kerrPolarToSpin γ (η τ) (θ τ)).1 * Z τ -
        γ * (kerrPolarToSpin γ (η τ) (θ τ)).2 * Z τ) τ := by
    convert (hasDerivAt_const τ (-γ / (1 + γ ^ 2))).add (hexp.mul hθ.sin) using 1
    · funext s; simp [kerrPolarToSpin_apply]
    · simp only [kerrPolarToSpin_apply]; field_simp [hpos]; ring
  refine ⟨?_, fun hR ↦ ?_⟩
  · convert ((hX.pow 2).add (hY.pow 2)).add (hZ.pow 2) using 1
    · funext s; simp only [Pi.add_apply, Pi.pow_apply, S, norm_sq_vec3]
    · ring
  · have hZ2 : (kerrSpinVF γ R (S τ)) 2 = (kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 + (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2) := by
      have hk2 : (kerrSpinVF γ R (S τ)) 2 =
          (kerrPolarToSpin γ (η τ) (θ τ)).2 + γ * (R ^ 2 - Z τ ^ 2) := by
        rw [kerrSpinVF_apply]; rfl
      rw [hk2, ← hR]; ring
    convert hasDerivAt_vec3 hX hY (hZ2 ▸ hZ) using 1
    rw [kerrSpinVF_apply]; ext i; fin_cases i <;> rfl

/-- Along any global polar ODE solution `(η, θ, Z)` solving `η' = γ Z`, `θ' = Z`, and
`Z' = Y + γ (X² + Y²)`, the squared Bloch-sphere norm `‖S τ‖²` is constant. -/
theorem norm_sq_eq_of_kerrPolarODE {γ : ℝ} {η θ Z : ℝ → ℝ}
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 + (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (τ₀ τ : ℝ) :
    let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
      !₂[(kerrPolarToSpin γ (η s) (θ s)).1, (kerrPolarToSpin γ (η s) (θ s)).2, Z s]
    ‖S τ‖ ^ 2 = ‖S τ₀‖ ^ 2 := by
  intro S
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ ‖S s‖ ^ 2) 0 t := fun t ↦
    (hasDerivAt_kerrPolarToSpin (R := 0) (hODE t).1 (hODE t).2.1 (hODE t).2.2).1
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) τ τ₀

/-- Conservation of `kerrConservedXi γ (η τ) (θ τ)` along any curve `(η, θ, Z)` satisfying
`η' = γ Z` and `θ' = Z` on a preconnected set `s`. -/
theorem kerrConservedXi_const {γ : ℝ} {η θ Z : ℝ → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hηθ : ∀ τ ∈ s, HasDerivWithinAt η (γ * Z τ) s τ ∧ HasDerivWithinAt θ (Z τ) s τ)
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) :
    kerrConservedXi γ (η τ) (θ τ) = kerrConservedXi γ (η τ₀) (θ τ₀) := by
  refine const_of_hasDerivWithinAt_zero (p := fun x ↦ (η x, θ x))
    (f := fun z ↦ kerrConservedXi γ z.1 z.2) hs (fun r hr ↦ ?_) hτ₀ hτ
  obtain ⟨hη, hθ⟩ := hηθ r hr
  convert (hη.sub (hθ.const_mul γ)).sub (hasDerivWithinAt_const r s (γ * Real.arctan γ)) using 1
  · funext x; rw [kerrConservedXi_apply]; rfl
  · ring

private lemma exp_neg_two_mul_trig (x θ : ℝ) :
    Real.exp (-2 * x) = Real.exp (-x) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
  rw [Real.cos_sq_add_sin_sq θ, mul_one, ← Real.exp_nat_mul]; congr 1; ring

/-- Squared Bloch-sphere radius identity in polar coordinates `(η, θ, Z)`. -/
theorem kerrPolar_radius_sq (γ η θ Z : ℝ) :
    (kerrPolarToSpin γ η θ).1 ^ 2 + (kerrPolarToSpin γ η θ).2 ^ 2 + Z ^ 2 =
      Real.exp (-2 * η) + Z ^ 2 +
        2 * Real.exp (-η) * (Real.cos θ - γ * Real.sin θ) / (1 + γ ^ 2) + 1 / (1 + γ ^ 2) := by
  have hpos : 1 + γ ^ 2 ≠ 0 := by positivity
  simp only [kerrPolarToSpin_apply]; rw [exp_neg_two_mul_trig η θ]; field_simp [hpos]; ring

/-- Squared Bloch-sphere radius in polar coordinates equals
`kerrPotential γ (kerrConservedXi γ η θ) θ + Z ^ 2`. -/
theorem kerrPolar_radius_sq_eq_kerrPotential (γ η θ Z : ℝ) :
    (kerrPolarToSpin γ η θ).1 ^ 2 + (kerrPolarToSpin γ η θ).2 ^ 2 + Z ^ 2 =
      kerrPotential γ (kerrConservedXi γ η θ) θ + Z ^ 2 := by
  rw [kerrPotential_eq_sum_sq_polar, kerrEta_kerrConservedXi]

/-! ### 5. Canonical Hamiltonian and Liouville Integrability -/

/-- For `γ ≠ 0`, `kerrHamiltonian γ z` with canonical momentum `z.2 0 = 2 γ⁻¹ Z` equals
`R² - (1 + γ²)⁻¹`, where `θ = (z.1 0 - z.1 1) / γ - kerrBeta γ` and
`z.1 0 = kerrEta γ (z.1 1) θ`. -/
theorem kerrHamiltonian_eq_radius_sq_sub {γ : ℝ} (hγ : γ ≠ 0) (z : Phase2) (Z : ℝ)
    (hz : z.2 0 = 2 * γ⁻¹ * Z) :
    let θ := (z.1 0 - z.1 1) / γ - kerrBeta γ
    z.1 0 = kerrEta γ (z.1 1) θ ∧
      kerrHamiltonian γ z = (kerrPolarToSpin γ (z.1 0) θ).1 ^ 2 +
        (kerrPolarToSpin γ (z.1 0) θ).2 ^ 2 + Z ^ 2 - 1 / (1 + γ ^ 2) := by
  intro θ
  have hη : z.1 0 = kerrEta γ (z.1 1) θ := by simp only [kerrEta_apply, θ]; field_simp [hγ]; ring
  refine ⟨hη, ?_⟩
  have hpot : kerrPotential γ (z.1 1) θ =
      (kerrPolarToSpin γ (z.1 0) θ).1 ^ 2 + (kerrPolarToSpin γ (z.1 0) θ).2 ^ 2 := by
    rw [kerrPotential_eq_sum_sq_polar, ← hη]
  rw [← hpot, kerrPotential_apply, kerrHamiltonian_apply, hz, ← hη,
    show θ + kerrBeta γ = (z.1 0 - z.1 1) / γ by simp only [θ]; ring,
    show (γ ^ 2 / 4) * (2 * γ⁻¹ * Z) ^ 2 = Z ^ 2 by field_simp [hγ]; ring]
  ring

private noncomputable def phaseQ (i : Fin 2) : Phase2 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)

private noncomputable def phaseP (i : Fin 2) : Phase2 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)

private lemma phaseQ_apply (i : Fin 2) (z : Phase2) : phaseQ i z = z.1 i := rfl
private lemma phaseP_apply (i : Fin 2) (z : Phase2) : phaseP i z = z.2 i := rfl

private lemma fderiv_kerrHamiltonian (γ : ℝ) (z : Phase2) :
    HasFDerivAt (kerrHamiltonian γ)
      ((-2 * Real.exp (-2 * z.1 0) -
          (2 * Real.exp (-z.1 0) / Real.sqrt (1 + γ ^ 2)) * Real.cos ((z.1 0 - z.1 1) / γ) -
          (2 * Real.exp (-z.1 0) / (γ * Real.sqrt (1 + γ ^ 2))) *
            Real.sin ((z.1 0 - z.1 1) / γ)) • phaseQ 0 +
        ((2 * Real.exp (-z.1 0) / (γ * Real.sqrt (1 + γ ^ 2))) *
          Real.sin ((z.1 0 - z.1 1) / γ)) • phaseQ 1 +
        ((γ ^ 2 / 2) * z.2 0) • phaseP 0) z := by
  have hq0 : HasFDerivAt (fun w : Phase2 ↦ w.1 0) (phaseQ 0) z := (phaseQ 0).hasFDerivAt
  have hq1 : HasFDerivAt (fun w : Phase2 ↦ w.1 1) (phaseQ 1) z := (phaseQ 1).hasFDerivAt
  have hp0 : HasFDerivAt (fun w : Phase2 ↦ w.2 0) (phaseP 0) z := (phaseP 0).hasFDerivAt
  have h1 : HasFDerivAt (fun w : Phase2 ↦ Real.exp (-2 * w.1 0))
      ((-2 * Real.exp (-2 * z.1 0)) • phaseQ 0) z := by
    convert (hq0.const_mul (-2)).exp using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_; simp; ring
  have h2 : HasFDerivAt (fun w : Phase2 ↦ (γ ^ 2 / 4) * (w.2 0) ^ 2)
      (((γ ^ 2 / 2) * z.2 0) • phaseP 0) z := by
    convert (hp0.pow 2).const_mul (γ ^ 2 / 4) using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_; simp; ring
  have h3a : HasFDerivAt (fun w : Phase2 ↦ 2 * Real.exp (-w.1 0) / Real.sqrt (1 + γ ^ 2))
      ((-2 * Real.exp (-z.1 0) / Real.sqrt (1 + γ ^ 2)) • phaseQ 0) z := by
    convert ((hq0.neg.exp).const_mul 2).const_mul (Real.sqrt (1 + γ ^ 2))⁻¹ using 1
    · funext w; simp only [Pi.neg_apply]; ring
    · refine ContinuousLinearMap.ext fun v ↦ ?_; simp; ring
  have h3b : HasFDerivAt (fun w : Phase2 ↦ Real.cos ((w.1 0 - w.1 1) / γ))
      ((-Real.sin ((z.1 0 - z.1 1) / γ) * γ⁻¹) • (phaseQ 0 - phaseQ 1)) z := by
    convert ((hq0.sub hq1).const_mul γ⁻¹).cos using 1
    · funext w; simp only [Pi.sub_apply, div_eq_inv_mul]
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [Pi.sub_apply, div_eq_inv_mul, sub_apply, smul_apply, smul_eq_mul]; ring
  have h3 : HasFDerivAt (fun w : Phase2 ↦
      (2 * Real.exp (-w.1 0) / Real.sqrt (1 + γ ^ 2)) * Real.cos ((w.1 0 - w.1 1) / γ))
      ((-(2 * Real.exp (-z.1 0) / Real.sqrt (1 + γ ^ 2)) * Real.cos ((z.1 0 - z.1 1) / γ) -
          (2 * Real.exp (-z.1 0) / (γ * Real.sqrt (1 + γ ^ 2))) *
            Real.sin ((z.1 0 - z.1 1) / γ)) • phaseQ 0 +
        ((2 * Real.exp (-z.1 0) / (γ * Real.sqrt (1 + γ ^ 2))) *
          Real.sin ((z.1 0 - z.1 1) / γ)) • phaseQ 1) z := by
    convert h3a.mul h3b using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]; ring
  convert (h1.add h2).add h3 using 1
  · funext w; rw [kerrHamiltonian_apply]; rfl
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- Explicit formula for the canonical Hamiltonian vector field of `kerrHamiltonian γ` under
`TauCeti.stdSymplecticForm`. -/
theorem hamiltonianVectorField_kerrHamiltonian (γ : ℝ) (z : Phase2) :
    TauCeti.stdSymplecticForm.hamiltonianVectorField (kerrHamiltonian γ) z =
      (!₂[(γ ^ 2 / 2) * z.2 0, 0],
       !₂[2 * Real.exp (-2 * z.1 0) +
           (2 * Real.exp (-z.1 0) / Real.sqrt (1 + γ ^ 2)) * Real.cos ((z.1 0 - z.1 1) / γ) +
           (2 * Real.exp (-z.1 0) / (γ * Real.sqrt (1 + γ ^ 2))) *
             Real.sin ((z.1 0 - z.1 1) / γ),
         -(2 * Real.exp (-z.1 0) / (γ * Real.sqrt (1 + γ ^ 2))) *
           Real.sin ((z.1 0 - z.1 1) / γ)]) := by
  symm; rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]; intro v
  rw [(fderiv_kerrHamiltonian γ z).fderiv, TauCeti.stdSymplecticForm_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply, smul_eq_mul, phaseQ_apply,
    phaseP_apply]
  ring

/-- Polar-spin form of the Hamiltonian vector field of `kerrHamiltonian γ` for `γ ≠ 0`,
matching `p_η' = 2 γ⁻¹ (Y + γ (X² + Y²))` and `p_ξ' = -2 / (γ (1 + γ²)) (γ X + Y)`. -/
theorem hamiltonianVectorField_kerrHamiltonian_polar {γ : ℝ} (hγ : γ ≠ 0) (z : Phase2) :
    let θ := (z.1 0 - z.1 1) / γ - kerrBeta γ
    let X := (kerrPolarToSpin γ (z.1 0) θ).1
    let Y := (kerrPolarToSpin γ (z.1 0) θ).2
    TauCeti.stdSymplecticForm.hamiltonianVectorField (kerrHamiltonian γ) z =
      (!₂[(γ ^ 2 / 2) * z.2 0, 0],
       !₂[2 * γ⁻¹ * (Y + γ * (X ^ 2 + Y ^ 2)),
         -(2 / (γ * (1 + γ ^ 2))) * (γ * X + Y)]) := by
  intro θ X Y; rw [hamiltonianVectorField_kerrHamiltonian γ z]
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hne : 1 + γ ^ 2 ≠ 0 := hpos.ne'
  have hsq : Real.sqrt (1 + γ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have harg : (z.1 0 - z.1 1) / γ = θ + kerrBeta γ := by simp only [θ]; ring
  have hcos : Real.cos ((z.1 0 - z.1 1) / γ) =
      (Real.cos θ - γ * Real.sin θ) / Real.sqrt (1 + γ ^ 2) := by
    rw [harg, kerrBeta_apply, Real.cos_add, Real.cos_arctan, Real.sin_arctan]; ring
  have hsin : Real.sin ((z.1 0 - z.1 1) / γ) =
      (Real.sin θ + γ * Real.cos θ) / Real.sqrt (1 + γ ^ 2) := by
    rw [harg, kerrBeta_apply, Real.sin_add, Real.cos_arctan, Real.sin_arctan]; ring
  congr 1; ext i; fin_cases i
  · dsimp [X, Y]; rw [kerrPolarToSpin_apply, hcos, hsin, exp_neg_two_mul_trig (z.1 0) θ]
    field_simp [hγ, hne, hsq]; rw [Real.sq_sqrt hpos.le]; ring
  · dsimp [X, Y]; rw [kerrPolarToSpin_apply, hsin]
    field_simp [hγ, hne, hsq]; rw [Real.sq_sqrt hpos.le]; ring

/-- Along any integral curve of `kerrHamiltonian γ` (`γ ≠ 0`), the conjugate momentum `p_ξ`
is given by `p_ξ(τ) - p_ξ(0) = -(2 / (γ (1 + γ²))) ∫₀^τ (γ X(τ') + Y(τ')) dτ'`. -/
theorem kerrHamiltonian_pXi_eq_integral {γ : ℝ} (hγ : γ ≠ 0) {z : ℝ → Phase2}
    (hz : IsIntegralCurve z
      (fun _ ↦ TauCeti.stdSymplecticForm.hamiltonianVectorField (kerrHamiltonian γ)))
    (τ : ℝ) :
    (z τ).2 1 - (z 0).2 1 =
      -(2 / (γ * (1 + γ ^ 2))) * ∫ τ' in (0 : ℝ)..τ,
        let θ := ((z τ').1 0 - (z τ').1 1) / γ - kerrBeta γ
        γ * (kerrPolarToSpin γ ((z τ').1 0) θ).1 + (kerrPolarToSpin γ ((z τ').1 0) θ).2 := by
  let g : ℝ → ℝ := fun τ' ↦
    let θ := ((z τ').1 0 - (z τ').1 1) / γ - kerrBeta γ
    γ * (kerrPolarToSpin γ ((z τ').1 0) θ).1 + (kerrPolarToSpin γ ((z τ').1 0) θ).2
  have hg_cont : Continuous g := by
    have hq0 := (phaseQ 0).continuous.comp hz.continuous
    have hθ := ((hq0.sub ((phaseQ 1).continuous.comp hz.continuous)).div_const γ).sub
      (continuous_const (y := kerrBeta γ))
    have hpol := (contDiff_kerrPolarToSpin γ).continuous.comp (hq0.prodMk hθ)
    exact (continuous_const.mul (continuous_fst.comp hpol)).add (continuous_snd.comp hpol)
  have hd : ∀ τ' ∈ uIcc (0 : ℝ) τ,
      HasDerivAt (fun s ↦ (z s).2 1) (-(2 / (γ * (1 + γ ^ 2))) * g τ') τ' := fun τ' _ ↦ by
    have heq : phaseP 1 (TauCeti.stdSymplecticForm.hamiltonianVectorField
        (kerrHamiltonian γ) (z τ')) = -(2 / (γ * (1 + γ ^ 2))) * g τ' := by
      rw [hamiltonianVectorField_kerrHamiltonian_polar hγ (z τ')]; rfl
    exact heq ▸ (phaseP 1).hasFDerivAt.comp_hasDerivAt τ' (hz τ')
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul hg_cont).intervalIntegrable 0 τ)
  rw [intervalIntegral.integral_const_mul] at hint; exact hint.symm

/-- The conserved coordinate `ξ = z.1 1` Poisson-commutes everywhere with `kerrHamiltonian γ`. -/
theorem poissonBracket_kerrHamiltonian_xi (γ : ℝ) (z : Phase2) :
    TauCeti.stdSymplecticForm.poissonBracket (kerrHamiltonian γ) (fun w : Phase2 ↦ w.1 1) z =
      0 := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv,
    show (fun w : Phase2 ↦ w.1 1) = phaseQ 1 from rfl, (phaseQ 1).hasFDerivAt.fderiv,
    hamiltonianVectorField_kerrHamiltonian]
  simp [phaseQ]

/-- Wherever `p_η ≠ 0` or `∂_η H ≠ 0` (for `γ ≠ 0`), the differentials of `kerrHamiltonian γ`
and `ξ` are linearly independent, establishing Liouville integrability. -/
theorem fderiv_kerrHamiltonian_xi_linearIndependent {γ : ℝ} (hγ : γ ≠ 0) {z : Phase2}
    (hz : z.2 0 ≠ 0 ∨
      fderiv ℝ (kerrHamiltonian γ) z (EuclideanSpace.single 0 (1 : ℝ), 0) ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ (kerrHamiltonian γ) z,
      fderiv ℝ (fun w : Phase2 ↦ w.1 1) z] := by
  rw [linearIndependent_fin2]
  have hxi : fderiv ℝ (fun w : Phase2 ↦ w.1 1) z = phaseQ 1 := (phaseQ 1).hasFDerivAt.fderiv
  have hxi_ne : fderiv ℝ (fun w : Phase2 ↦ w.1 1) z ≠ 0 := fun hzero ↦ by
    have hval := DFunLike.congr_fun hzero (EuclideanSpace.single 1 (1 : ℝ), 0)
    rw [hxi, zero_apply] at hval; simp [phaseQ_apply] at hval
  refine ⟨hxi_ne, fun a ha ↦ ?_⟩
  rcases hz with hp_eta | hd_eta
  · have heval := DFunLike.congr_fun ha (0, EuclideanSpace.single 0 (1 : ℝ))
    have hxi_p0 : fderiv ℝ (fun w : Phase2 ↦ w.1 1) z (0, EuclideanSpace.single 0 (1 : ℝ)) =
        0 := by rw [hxi]; rfl
    have hH_p0 : fderiv ℝ (kerrHamiltonian γ) z (0, EuclideanSpace.single 0 (1 : ℝ)) =
        (γ ^ 2 / 2) * z.2 0 := by
      rw [(fderiv_kerrHamiltonian γ z).fderiv]; simp [phaseQ_apply, phaseP_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply, smul_eq_mul, hxi_p0,
      mul_zero, hH_p0] at heval
    exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 hγ) two_ne_zero) hp_eta heval.symm
  · have heval := DFunLike.congr_fun ha (EuclideanSpace.single 0 (1 : ℝ), 0)
    have hxi_q0 : fderiv ℝ (fun w : Phase2 ↦ w.1 1) z (EuclideanSpace.single 0 (1 : ℝ), 0) =
        0 := by rw [hxi]; simp [phaseQ_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply, smul_eq_mul, hxi_q0,
      mul_zero] at heval
    exact hd_eta heval.symm

end Papers.arxiv_2303_14493
