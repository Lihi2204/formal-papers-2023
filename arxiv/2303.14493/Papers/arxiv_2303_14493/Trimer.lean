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
public import Papers.arxiv_2303_14493.NecklacePoisson

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrable and Cross-Compensated $\mathcal{PT}$-Symmetric Trimers

Formalization of Section 4.1 ("Trimer") of Barashenkov–Smuts–Chernyavsky (`arXiv:2303.14493v1`),
covering the integrable non-Hermitian Ablowitz–Ladik trimer `\eqref{AL}`, its $\mathcal{PT}$
symmetry, Hermitian linearization at the origin with purely real spectrum and invariant total
power, canonical Gerdjikov–Ivanov–Kulish (GIK) Hamiltonian representation, three mutually
commuting and linearly independent first integrals `(H, M, Π)`, global existence and trajectory
confinement, and the nonintegrable cross-compensated trimer family `\eqref{ALf}`.

## Main declarations

- `Papers.arxiv_2303_14493.trimerVF`, `Papers.arxiv_2303_14493.trimerP`,
  `Papers.arxiv_2303_14493.trimerPT`, `Papers.arxiv_2303_14493.trimerVF_pt_symmetry`:
  integrable trimer vector field `\eqref{AL}` on `Fin 3 → ℂ` and $\mathcal{PT}$ invariance.
- `Papers.arxiv_2303_14493.trimerLinearMatrix`,
  `Papers.arxiv_2303_14493.isHermitian_trimerLinearMatrix`,
  `Papers.arxiv_2303_14493.hasFDerivAt_trimerVF_zero`,
  `Papers.arxiv_2303_14493.trimer_linearized_norm_const`: Hermitian linearization at `0` with
  purely real spectrum and conserved linearized total power.
- `Papers.arxiv_2303_14493.trimerH`, `Papers.arxiv_2303_14493.trimerM`,
  `Papers.arxiv_2303_14493.trimerPi`,
  `Papers.arxiv_2303_14493.hamiltonianVectorField_trimerH`,
  `Papers.arxiv_2303_14493.gikBracket_trimerH_trimerM`,
  `Papers.arxiv_2303_14493.gikBracket_trimerH_trimerPi`,
  `Papers.arxiv_2303_14493.gikBracket_trimerM_trimerPi`,
  `Papers.arxiv_2303_14493.trimer_integrals_linearIndependent`: canonical GIK Hamiltonian
  representation and Liouville-integrable triple of independent integrals in involution.
- `Papers.arxiv_2303_14493.trimerPower`,
  `Papers.arxiv_2303_14493.trimerPower_le_trimerPi_sub_one`,
  `Papers.arxiv_2303_14493.existsUnique_global_trimer`: power bound, trajectory confinement,
  and unique global integral curve on `ℝ`.
- `Papers.arxiv_2303_14493.generalTrimerVF`, `Papers.arxiv_2303_14493.trimerAntideriv`,
  `Papers.arxiv_2303_14493.generalTrimerIntegral`,
  `Papers.arxiv_2303_14493.generalTrimerIntegral_eq_of_isIntegralCurveOn`,
  `Papers.arxiv_2303_14493.existsUnique_global_generalTrimer`: generalized cross-compensated
  trimer `\eqref{ALf}`, radial first integral `I`, power bound, and global well-posedness.

## Source correspondence

- `BARASHENKOV_JPhysA_118177_CLEAN.tex` (`arXiv:2303.14493v1`),
  Section 4.1 (`\subsection{Trimer}`, lines 1028–1130): equations `\eqref{AL}`, `\eqref{Ham}`,
  and `\eqref{ALf}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_14493

open Filter Function intervalIntegral Matrix MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

/-! ### 1. Integrable Trimer `\eqref{AL}` and $\mathcal{PT}$-Symmetry -/

section IntegrableTrimerPT

/-- Vector field of the integrable $\mathcal{PT}$-symmetric Ablowitz–Ladik trimer `\eqref{AL}`
on `Fin 3 → ℂ` (with `0 ↦ u`, `1 ↦ v`, `2 ↦ w`), solved for `(u_t, v_t, w_t)`. -/
noncomputable def trimerVF (γ : ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![-Complex.I * ((1 + (Complex.normSq (z 0) : ℂ)) * (z 1 + z 2) * (1 + Complex.I * γ)),
    -Complex.I * ((1 + (Complex.normSq (z 1) : ℂ)) * (z 0 + z 2 + Complex.I * γ * (z 2 - z 0))),
    -Complex.I * ((1 + (Complex.normSq (z 2) : ℂ)) * (z 0 + z 1) * (1 - Complex.I * γ))]

/-- Definitional formula for `trimerVF`. -/
theorem trimerVF_def :
    trimerVF = fun (γ : ℝ) (z : Fin 3 → ℂ) ↦
      ![-Complex.I * ((1 + (Complex.normSq (z 0) : ℂ)) * (z 1 + z 2) * (1 + Complex.I * γ)),
        -Complex.I * ((1 + (Complex.normSq (z 1) : ℂ)) *
          (z 0 + z 2 + Complex.I * γ * (z 2 - z 0))),
        -Complex.I * ((1 + (Complex.normSq (z 2) : ℂ)) * (z 0 + z 1) * (1 - Complex.I * γ))] :=
  by rfl

@[simp]
theorem trimerVF_apply (γ : ℝ) (z : Fin 3 → ℂ) :
    trimerVF γ z =
      ![-Complex.I * ((1 + (Complex.normSq (z 0) : ℂ)) * (z 1 + z 2) * (1 + Complex.I * γ)),
        -Complex.I * ((1 + (Complex.normSq (z 1) : ℂ)) *
          (z 0 + z 2 + Complex.I * γ * (z 2 - z 0))),
        -Complex.I * ((1 + (Complex.normSq (z 2) : ℂ)) * (z 0 + z 1) * (1 - Complex.I * γ))] :=
  by rfl

/-- Component equations `\eqref{AL1}`–`\eqref{AL3}` for `i * trimerVF γ z`. -/
theorem I_mul_trimerVF (γ : ℝ) (z : Fin 3 → ℂ) :
    Complex.I * trimerVF γ z 0 =
        (1 + (Complex.normSq (z 0) : ℂ)) * (z 1 + z 2) * (1 + Complex.I * γ) ∧
      Complex.I * trimerVF γ z 1 =
        (1 + (Complex.normSq (z 1) : ℂ)) * (z 0 + z 2 + Complex.I * γ * (z 2 - z 0)) ∧
      Complex.I * trimerVF γ z 2 =
        (1 + (Complex.normSq (z 2) : ℂ)) * (z 0 + z 1) * (1 - Complex.I * γ) := by
  simp only [trimerVF_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- Spatial parity involution `P(u, v, w) = (w, v, u)` on `Fin 3 → ℂ`. -/
def trimerP (z : Fin 3 → ℂ) : Fin 3 → ℂ := ![z 2, z 1, z 0]

/-- Definitional formula for `trimerP`. -/
theorem trimerP_def : trimerP = fun (z : Fin 3 → ℂ) ↦ ![z 2, z 1, z 0] := by rfl

@[simp]
theorem trimerP_apply (z : Fin 3 → ℂ) : trimerP z = ![z 2, z 1, z 0] := by rfl

theorem trimerP_trimerP (z : Fin 3 → ℂ) : trimerP (trimerP z) = z := by
  ext k
  fin_cases k <;> simp

/-- Combined $\mathcal{PT}$-transformation `z ↦ (t ↦ star (trimerP (z (-t))))` on trajectories
`ℝ → (Fin 3 → ℂ)`. -/
noncomputable def trimerPT (z : ℝ → (Fin 3 → ℂ)) (t : ℝ) (k : Fin 3) : ℂ :=
  star (trimerP (z (-t)) k)

/-- Definitional formula for `trimerPT`. -/
theorem trimerPT_def :
    trimerPT = fun (z : ℝ → (Fin 3 → ℂ)) (t : ℝ) (k : Fin 3) ↦ star (trimerP (z (-t)) k) :=
  by rfl

@[simp]
theorem trimerPT_apply (z : ℝ → (Fin 3 → ℂ)) (t : ℝ) (k : Fin 3) :
    trimerPT z t k = star (trimerP (z (-t)) k) := by rfl

private noncomputable def trimerPTLin : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  { toFun := fun v k ↦ star (trimerP v k)
    map_add' := fun u v ↦ by ext k; fin_cases k <;> simp
    map_smul' := fun r v ↦ by ext k; fin_cases k <;> simp [Complex.real_smul]
    cont := by
      refine continuous_pi fun k ↦ ?_
      fin_cases k <;> exact Complex.continuous_conj.comp (continuous_apply _) }

private lemma trimerPTLin_apply (v : Fin 3 → ℂ) (k : Fin 3) :
    trimerPTLin v k = star (trimerP v k) := by rfl

/-- Pointwise $\mathcal{PT}$-equivariance of `trimerVF γ`: reversing and conjugating the vector
field via `fun v k ↦ -star (trimerP v k)` equals `trimerVF γ` applied to `star (trimerP v)`. -/
theorem trimerVF_pt_equivariance (γ : ℝ) (v : Fin 3 → ℂ) :
    (fun k ↦ -star (trimerP (trimerVF γ v) k)) = trimerVF γ (fun k ↦ star (trimerP v k)) := by
  ext k
  fin_cases k <;>
    · simp only [trimerP_apply, trimerVF_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Complex.star_def, Complex.normSq_conj]
      rw [Complex.ext_iff]
      simp only [Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      constructor <;> ring

/-- **$\mathcal{PT}$-symmetry of the integrable trimer `\eqref{AL}`**: if `z` solves
`z' = trimerVF γ (z t)` globally on `ℝ`, then `trimerPT z` also solves
`(trimerPT z)' = trimerVF γ (trimerPT z t)` globally on `ℝ`. -/
theorem trimerVF_pt_symmetry {γ : ℝ} {z : ℝ → (Fin 3 → ℂ)}
    (hz : ∀ t : ℝ, HasDerivAt z (trimerVF γ (z t)) t) :
    ∀ t : ℝ, HasDerivAt (trimerPT z) (trimerVF γ (trimerPT z t)) t := by
  intro t
  have hneg : HasDerivAt (fun s : ℝ ↦ z (-s)) (-trimerVF γ (z (-t))) t := by
    have hc := (hz (-t)).scomp t (hasDerivAt_neg t)
    simpa only [Function.comp_def, neg_one_smul] using hc
  have hlin : HasDerivAt (fun s : ℝ ↦ trimerPTLin (z (-s)))
      (trimerPTLin (-trimerVF γ (z (-t)))) t :=
    trimerPTLin.hasFDerivAt.comp_hasDerivAt t hneg
  have hfun : (fun s : ℝ ↦ trimerPTLin (z (-s))) = trimerPT z := by
    ext s k
    rfl
  have hval : trimerPTLin (-trimerVF γ (z (-t))) = trimerVF γ (trimerPT z t) := by
    rw [map_neg]
    ext k
    exact congrFun (trimerVF_pt_equivariance γ (z (-t))) k
  rw [hfun, hval] at hlin
  exact hlin

end IntegrableTrimerPT

/-! ### 2. Linearization at `0` and Purely Real Spectrum -/

section Linearization

/-- Hermitian coefficient matrix `L(γ)` in the linearization `i z' = L(γ) z` of `\eqref{AL}`
around the trivial state `u = v = w = 0`. -/
noncomputable def trimerLinearMatrix (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1 + Complex.I * γ, 1 + Complex.I * γ;
     1 - Complex.I * γ, 0, 1 + Complex.I * γ;
     1 - Complex.I * γ, 1 - Complex.I * γ, 0]

/-- Definitional formula for `trimerLinearMatrix`. -/
theorem trimerLinearMatrix_def :
    trimerLinearMatrix = fun (γ : ℝ) ↦
      !![0, 1 + Complex.I * γ, 1 + Complex.I * γ;
         1 - Complex.I * γ, 0, 1 + Complex.I * γ;
         1 - Complex.I * γ, 1 - Complex.I * γ, 0] := by rfl

@[simp]
theorem trimerLinearMatrix_apply (γ : ℝ) :
    trimerLinearMatrix γ =
      !![0, 1 + Complex.I * γ, 1 + Complex.I * γ;
         1 - Complex.I * γ, 0, 1 + Complex.I * γ;
         1 - Complex.I * γ, 1 - Complex.I * γ, 0] := by rfl

/-- The linearized trimer matrix `trimerLinearMatrix γ` is Hermitian for every `γ : ℝ`. -/
theorem isHermitian_trimerLinearMatrix (γ : ℝ) : (trimerLinearMatrix γ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [trimerLinearMatrix_apply, Complex.conj_ofReal, sub_eq_add_neg]

/-- The spectrum of `trimerLinearMatrix γ` over `ℂ` is purely real for every `γ : ℝ`. -/
theorem spectrum_trimerLinearMatrix_subset_real (γ : ℝ) :
    ∀ μ ∈ spectrum ℂ (trimerLinearMatrix γ), μ.im = 0 := by
  intro μ hμ
  rw [(isHermitian_trimerLinearMatrix γ).spectrum_eq_image_range] at hμ
  rcases hμ with ⟨r, _, rfl⟩
  simp

/-- Continuous `ℝ`-linear map `-i * L(γ)` matching
`-Complex.I • (trimerLinearMatrix γ).mulVecLin`. -/
noncomputable def trimerLinearCLM (γ : ℝ) : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  ((-Complex.I • (trimerLinearMatrix γ).mulVecLin).restrictScalars ℝ).toContinuousLinearMap

/-- Definitional formula for `trimerLinearCLM`. -/
theorem trimerLinearCLM_def (γ : ℝ) :
    trimerLinearCLM γ =
      ((-Complex.I • (trimerLinearMatrix γ).mulVecLin).restrictScalars ℝ).toContinuousLinearMap :=
  by rfl

@[simp]
theorem trimerLinearCLM_apply (γ : ℝ) (v : Fin 3 → ℂ) :
    trimerLinearCLM γ v = (-Complex.I • (trimerLinearMatrix γ).mulVecLin) v := by rfl

private lemma hasFDerivAt_normSq_zero :
    HasFDerivAt Complex.normSq (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) := by
  have hre : HasFDerivAt (fun z : ℂ ↦ Complex.reCLM z) Complex.reCLM (0 : ℂ) :=
    Complex.reCLM.hasFDerivAt (x := (0 : ℂ))
  have him : HasFDerivAt (fun z : ℂ ↦ Complex.imCLM z) Complex.imCLM (0 : ℂ) :=
    Complex.imCLM.hasFDerivAt (x := (0 : ℂ))
  have hsq : HasFDerivAt (fun z : ℂ ↦ Complex.reCLM z * Complex.reCLM z +
      Complex.imCLM z * Complex.imCLM z) (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) :=
    (((hre.mul hre).add (him.mul him)).congr_fderiv (by ext v; simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [Complex.normSq_apply]

/-- **Linearization of `\eqref{AL}` at `0`**: `trimerVF γ` is Fréchet differentiable at `0` with
derivative `-Complex.I • (trimerLinearMatrix γ).mulVecLin`. -/
theorem hasFDerivAt_trimerVF_zero (γ : ℝ) :
    HasFDerivAt (trimerVF γ) (trimerLinearCLM γ) 0 := by
  let p (j : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j
  have hcomp : ∀ k : Fin 3,
      HasFDerivAt (fun z : Fin 3 → ℂ ↦ trimerVF γ z k)
        ((p k).comp (trimerLinearCLM γ)) 0 := by
    intro k
    have hweight (j : Fin 3) :
        HasFDerivAt (fun z : Fin 3 → ℂ ↦ (1 : ℂ) + (Complex.normSq (z j) : ℂ))
          (0 : (Fin 3 → ℂ) →L[ℝ] ℂ) 0 := by
      have hc : HasFDerivAt (fun z : Fin 3 → ℂ ↦ (Complex.normSq (z j) : ℂ))
          (0 : (Fin 3 → ℂ) →L[ℝ] ℂ) 0 := by
        have h1 := hasFDerivAt_normSq_zero.comp (0 : Fin 3 → ℂ)
          ((p j).hasFDerivAt (x := (0 : Fin 3 → ℂ)))
        have h2 := Complex.ofRealCLM.hasFDerivAt.comp (0 : Fin 3 → ℂ) h1
        exact (h2.congr_fderiv (by ext v; simp)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      exact (((hasFDerivAt_const (1 : ℂ) (0 : Fin 3 → ℂ)).add hc).congr_fderiv
        (by ext v; simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hmul_c (a : ℂ) {g : (Fin 3 → ℂ) → ℂ} {L : (Fin 3 → ℂ) →L[ℝ] ℂ}
        (hg : HasFDerivAt g L 0) :
        HasFDerivAt (fun z ↦ a * g z) (a • L) 0 :=
      (((hasFDerivAt_const a (0 : Fin 3 → ℂ)).mul hg).congr_fderiv
        (by ext v; simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    fin_cases k
    · have hlin : HasFDerivAt (fun z : Fin 3 → ℂ ↦ z 1 + z 2) (p 1 + p 2) 0 :=
        ((p 1).hasFDerivAt (x := 0)).add ((p 2).hasFDerivAt (x := 0))
      have hprod : HasFDerivAt
          (fun z : Fin 3 → ℂ ↦ (1 + (Complex.normSq (z 0) : ℂ)) * (z 1 + z 2))
          (p 1 + p 2) 0 := by
        refine ((hweight 0).mul hlin).congr_fderiv (by ext v; simp)
      have hfull := hmul_c (-Complex.I) (hmul_c (1 + Complex.I * γ) hprod)
      refine hfull.congr_fderiv ?_ |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ ?_)
      · ext v
        simp [trimerLinearCLM_apply, trimerLinearMatrix_apply, dotProduct, Fin.sum_univ_three, p]
        ring
      · simp [trimerVF_apply]
        ring
    · have hlin : HasFDerivAt
          (fun z : Fin 3 → ℂ ↦ z 0 + z 2 + Complex.I * γ * (z 2 - z 0))
          (p 0 + p 2 + (Complex.I * γ) • (p 2 - p 0)) 0 :=
        (((p 0).hasFDerivAt (x := 0)).add ((p 2).hasFDerivAt (x := 0))).add
          (hmul_c (Complex.I * γ) (((p 2).hasFDerivAt (x := 0)).sub ((p 0).hasFDerivAt (x := 0))))
      have hprod : HasFDerivAt
          (fun z : Fin 3 → ℂ ↦
            (1 + (Complex.normSq (z 1) : ℂ)) * (z 0 + z 2 + Complex.I * γ * (z 2 - z 0)))
          (p 0 + p 2 + (Complex.I * γ) • (p 2 - p 0)) 0 := by
        refine ((hweight 1).mul hlin).congr_fderiv (by ext v; simp)
      have hfull := hmul_c (-Complex.I) hprod
      refine hfull.congr_fderiv ?_ |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ ?_)
      · ext v
        simp [trimerLinearCLM_apply, trimerLinearMatrix_apply, dotProduct, Fin.sum_univ_three, p]
        ring
      · simp [trimerVF_apply]
    · have hlin : HasFDerivAt (fun z : Fin 3 → ℂ ↦ z 0 + z 1) (p 0 + p 1) 0 :=
        ((p 0).hasFDerivAt (x := 0)).add ((p 1).hasFDerivAt (x := 0))
      have hprod : HasFDerivAt
          (fun z : Fin 3 → ℂ ↦ (1 + (Complex.normSq (z 2) : ℂ)) * (z 0 + z 1))
          (p 0 + p 1) 0 := by
        refine ((hweight 2).mul hlin).congr_fderiv (by ext v; simp)
      have hfull := hmul_c (-Complex.I) (hmul_c (1 - Complex.I * γ) hprod)
      refine hfull.congr_fderiv ?_ |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ ?_)
      · ext v
        simp [trimerLinearCLM_apply, trimerLinearMatrix_apply, dotProduct, Fin.sum_univ_three, p]
        ring
      · simp [trimerVF_apply]
        ring
  refine (hasFDerivAt_pi.mpr hcomp).congr_fderiv ?_
  ext v k
  rfl

private lemma hasDerivAt_normSq_comp {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Complex.normSq (f s)) (2 * (star (f t) * f').re) t := by
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsq := (hre.mul hre).add (him.mul him)
  refine hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · simp [Complex.normSq_apply]
  · simp
    ring

/-- **Absence of linearized $\mathcal{PT}$-symmetry breaking**: every solution of the linearized
system `z' = (-Complex.I • (trimerLinearMatrix γ).mulVecLin) (z t)` conserves the total power
`∑ k, Complex.normSq (z t k)` for all `γ : ℝ` and all `t : ℝ`. -/
theorem trimer_linearized_norm_const (γ : ℝ) {z : ℝ → (Fin 3 → ℂ)}
    (hz : ∀ t : ℝ, HasDerivAt z ((-Complex.I • (trimerLinearMatrix γ).mulVecLin) (z t)) t)
    (t : ℝ) :
    ∑ k : Fin 3, Complex.normSq (z t k) = ∑ k : Fin 3, Complex.normSq (z 0 k) := by
  let p (j : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ ∑ k : Fin 3, Complex.normSq (z r k)) 0 s := by
    intro s
    have hcomp (k : Fin 3) :
        HasDerivAt (fun r ↦ z r k) ((-Complex.I • (trimerLinearMatrix γ).mulVecLin) (z s) k) s :=
      (p k).hasFDerivAt.comp_hasDerivAt s (hz s)
    have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hasDerivAt_normSq_comp (hcomp k)
    refine hsum.congr_deriv ?_
    let A := trimerLinearMatrix γ
    let v := z s
    have hH : A.IsHermitian := isHermitian_trimerLinearMatrix γ
    let Q : ℂ := ∑ k : Fin 3, star (v k) * (A *ᵥ v) k
    have hQ_conj : star Q = Q := by
      simp only [Q, star_sum, star_mul, star_star, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hH.apply j i]
      ring
    have hQ_im : Q.im = 0 := by
      have him := congrArg Complex.im hQ_conj
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hval : ∑ k : Fin 3, 2 * (star (v k) * ((-Complex.I • A.mulVecLin) v k)).re =
        2 * (-Complex.I * Q).re := by
      simp only [Q, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply,
        Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hassoc : star (v k) * (-Complex.I * (A *ᵥ v) k) =
          -Complex.I * (star (v k) * (A *ᵥ v) k) := by ring
      rw [hassoc]
    rw [hval]
    simp [hQ_im]
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

end Linearization

/-! ### 3. Canonical GIK Hamiltonian Structure and Integrals in Involution -/

section GIKHamiltonian

private noncomputable def trimerQuadFun (c σ : ℂ) (z : Fin 3 → ℂ) : ℝ :=
  2 * (c * (star (z 0) * z 1 + star (z 1) * z 2 + σ * (z 2 * star (z 0)))).re

private lemma contDiff_trimerQuadFun (c σ : ℂ) : ContDiff ℝ ∞ (trimerQuadFun c σ) := by
  let p (j : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j
  have hp (j : Fin 3) : ContDiff ℝ ∞ (fun z : Fin 3 → ℂ ↦ z j) := (p j).contDiff
  have hpc (j : Fin 3) : ContDiff ℝ ∞ (fun z : Fin 3 → ℂ ↦ star (z j)) :=
    (Complex.conjCLE.toContinuousLinearMap.comp (p j)).contDiff
  have hpoly : ContDiff ℝ ∞
      (fun z : Fin 3 → ℂ ↦
        c * (star (z 0) * z 1 + star (z 1) * z 2 + σ * (z 2 * star (z 0)))) :=
    contDiff_const.mul
      (((hpc 0).mul (hp 1)).add ((hpc 1).mul (hp 2)) |>.add
        (contDiff_const.mul ((hp 2).mul (hpc 0))))
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp hpoly)

private lemma fderiv_trimerQuadFun_apply (c σ : ℂ) (z δ : Fin 3 → ℂ) :
    fderiv ℝ (trimerQuadFun c σ) z δ =
      2 * (c * (star (z 0) * δ 1 + star (δ 0) * z 1 +
        star (z 1) * δ 2 + star (δ 1) * z 2 +
        σ * (δ 2 * star (z 0) + z 2 * star (δ 0)))).re := by
  let p (j : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j
  let pc (j : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp (p j)
  have hp (j : Fin 3) : HasFDerivAt (fun v : Fin 3 → ℂ ↦ v j) (p j) z :=
    (p j).hasFDerivAt (x := z)
  have hpc (j : Fin 3) : HasFDerivAt (fun v : Fin 3 → ℂ ↦ star (v j)) (pc j) z :=
    (pc j).hasFDerivAt (x := z)
  have h01 := (hpc 0).mul (hp 1)
  have h12 := (hpc 1).mul (hp 2)
  have h20 := (hasFDerivAt_const σ z).mul ((hp 2).mul (hpc 0))
  have hsum := (h01.add h12).add h20
  have hmul := (hasFDerivAt_const c z).mul hsum
  have hre := Complex.reCLM.hasFDerivAt.comp z hmul
  have h2 : HasFDerivAt (trimerQuadFun c σ) _ z :=
    ((hasFDerivAt_const (2 : ℝ) z).mul hre).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [h2.fderiv]
  simp only [add_apply, zero_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    smul_apply, smul_eq_mul, p, pc, ContinuousLinearMap.proj_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.star_def, Complex.mul_re,
    Complex.add_re, Complex.mul_im, Complex.add_im, Complex.conj_re, Complex.conj_im,
    Complex.zero_re, Complex.zero_im]
  ring

/-- Smooth Hamiltonian `H` of the integrable trimer `\eqref{AL}` in `\eqref{Ham}`:
`H = (1 + i γ)(u^* v + v^* w + w u^*) + c.c.` -/
noncomputable def trimerH (γ : ℝ) : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), Fin 3 → ℂ; ℝ⟯ :=
  ⟨fun z ↦ trimerQuadFun (1 + Complex.I * γ) 1 z,
    (contDiff_trimerQuadFun (1 + Complex.I * γ) 1).contMDiff⟩

/-- Definitional formula for `trimerH`. -/
theorem trimerH_def (γ : ℝ) :
    ⇑(trimerH γ) = fun z : Fin 3 → ℂ ↦
      2 * ((1 + Complex.I * γ) *
        (star (z 0) * z 1 + star (z 1) * z 2 + z 2 * star (z 0))).re := by
  ext z; simp [trimerH, trimerQuadFun]

@[simp]
theorem trimerH_apply (γ : ℝ) (z : Fin 3 → ℂ) :
    trimerH γ z =
      2 * ((1 + Complex.I * γ) *
        (star (z 0) * z 1 + star (z 1) * z 2 + z 2 * star (z 0))).re := by
  simp [trimerH, trimerQuadFun]

/-- Algebraic equivalence of `trimerH γ z` with the complex-conjugate sum `\eqref{Ham}`. -/
theorem trimerH_eq_add_star (γ : ℝ) (z : Fin 3 → ℂ) :
    ((trimerH γ z : ℝ) : ℂ) =
      (1 + Complex.I * γ) * (star (z 0) * z 1 + star (z 1) * z 2 + z 2 * star (z 0)) +
        star ((1 + Complex.I * γ) *
          (star (z 0) * z 1 + star (z 1) * z 2 + z 2 * star (z 0))) := by
  rw [trimerH_apply, Complex.star_def, Complex.add_conj]

/-- Conserved total momentum `M = (γ - i)(u^* v + v^* w - w u^*) + c.c.` of the trimer
`\eqref{AL}`. -/
noncomputable def trimerM (γ : ℝ) : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), Fin 3 → ℂ; ℝ⟯ :=
  ⟨fun z ↦ trimerQuadFun (γ - Complex.I) (-1) z,
    (contDiff_trimerQuadFun (γ - Complex.I) (-1)).contMDiff⟩

/-- Definitional formula for `trimerM`. -/
theorem trimerM_def (γ : ℝ) :
    ⇑(trimerM γ) = fun z : Fin 3 → ℂ ↦
      2 * ((γ - Complex.I) * (star (z 0) * z 1 + star (z 1) * z 2 - z 2 * star (z 0))).re := by
  ext z; simp [trimerM, trimerQuadFun, sub_eq_add_neg]

@[simp]
theorem trimerM_apply (γ : ℝ) (z : Fin 3 → ℂ) :
    trimerM γ z =
      2 * ((γ - Complex.I) * (star (z 0) * z 1 + star (z 1) * z 2 - z 2 * star (z 0))).re := by
  simp [trimerM, trimerQuadFun, sub_eq_add_neg]

/-- Algebraic equivalence of `trimerM γ z` with the complex-conjugate sum. -/
theorem trimerM_eq_add_star (γ : ℝ) (z : Fin 3 → ℂ) :
    ((trimerM γ z : ℝ) : ℂ) =
      (γ - Complex.I) * (star (z 0) * z 1 + star (z 1) * z 2 - z 2 * star (z 0)) +
        star ((γ - Complex.I) * (star (z 0) * z 1 + star (z 1) * z 2 - z 2 * star (z 0))) := by
  rw [trimerM_apply, Complex.star_def, Complex.add_conj]

/-- Conserved product integral `Π = (1 + |u|²)(1 + |v|²)(1 + |w|²)` of the trimer `\eqref{AL}`. -/
noncomputable def trimerPi : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), Fin 3 → ℂ; ℝ⟯ :=
  gikProduct 3

/-- Definitional formula for `trimerPi`. -/
theorem trimerPi_def :
    ⇑trimerPi = fun z : Fin 3 → ℂ ↦ ∏ k : Fin 3, (1 + Complex.normSq (z k)) := by
  ext z; rw [trimerPi, gikProduct_apply]

@[simp]
theorem trimerPi_apply (z : Fin 3 → ℂ) :
    trimerPi z = ∏ k : Fin 3, (1 + Complex.normSq (z k)) := by
  rw [trimerPi, gikProduct_apply]

theorem trimerPi_eq_mul (z : Fin 3 → ℂ) :
    trimerPi z =
      (1 + Complex.normSq (z 0)) * (1 + Complex.normSq (z 1)) * (1 + Complex.normSq (z 2)) := by
  rw [trimerPi_apply, Fin.prod_univ_three, mul_assoc]

private lemma fderiv_trimerH_apply (γ : ℝ) (z δ : Fin 3 → ℂ) :
    fderiv ℝ (trimerH γ) z δ =
      2 * ((1 + Complex.I * γ) * (star (z 0) * δ 1 + star (δ 0) * z 1 +
        star (z 1) * δ 2 + star (δ 1) * z 2 +
        (δ 2 * star (z 0) + z 2 * star (δ 0)))).re := by
  change fderiv ℝ (trimerQuadFun (1 + Complex.I * γ) 1) z δ = _
  rw [fderiv_trimerQuadFun_apply]
  simp

private lemma fderiv_trimerM_apply (γ : ℝ) (z δ : Fin 3 → ℂ) :
    fderiv ℝ (trimerM γ) z δ =
      2 * ((γ - Complex.I) * (star (z 0) * δ 1 + star (δ 0) * z 1 +
        star (z 1) * δ 2 + star (δ 1) * z 2 -
        (δ 2 * star (z 0) + z 2 * star (δ 0)))).re := by
  change fderiv ℝ (trimerQuadFun (γ - Complex.I) (-1)) z δ = _
  rw [fderiv_trimerQuadFun_apply]
  simp [sub_eq_add_neg]

private lemma trimerQuadFun_u1Invariant (c σ : ℂ) (s : ℝ) (z : Fin 3 → ℂ) :
    trimerQuadFun c σ (fun k ↦ Complex.exp ((s : ℂ) * Complex.I) * z k) =
      trimerQuadFun c σ z := by
  have hexp :
      star (Complex.exp ((s : ℂ) * Complex.I)) * Complex.exp ((s : ℂ) * Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero
  have hmul (j k : Fin 3) :
      star (Complex.exp ((s : ℂ) * Complex.I) * z j) *
          (Complex.exp ((s : ℂ) * Complex.I) * z k) =
        star (z j) * z k := by
    rw [star_mul]
    calc star (z j) * star (Complex.exp ((s : ℂ) * Complex.I)) *
          (Complex.exp ((s : ℂ) * Complex.I) * z k)
        = (star (Complex.exp ((s : ℂ) * Complex.I)) * Complex.exp ((s : ℂ) * Complex.I)) *
            (star (z j) * z k) := by ring
      _ = star (z j) * z k := by rw [hexp, one_mul]
  have hmul' : (Complex.exp ((s : ℂ) * Complex.I) * z 2) *
      star (Complex.exp ((s : ℂ) * Complex.I) * z 0) = z 2 * star (z 0) := by
    rw [mul_comm (Complex.exp ((s : ℂ) * Complex.I) * z 2), hmul 0 2, mul_comm]
  simp only [trimerQuadFun, hmul 0 1, hmul 1 2, hmul']

/-- **Canonical GIK Hamiltonian representation of `\eqref{AL}`**: the GIK Hamiltonian vector
field of `trimerH γ` equals `trimerVF γ`. -/
theorem hamiltonianVectorField_trimerH (γ : ℝ) (z : Fin 3 → ℂ) :
    (isPoissonBracket_gikBracket 3).hamiltonianVectorField (trimerH γ) z = trimerVF γ z := by
  funext k
  rw [hamiltonianVectorField_gikBracket]
  fin_cases k <;>
    · simp only [trimerVF_apply, fderiv_trimerH_apply, Pi.single_apply, Complex.ext_iff]
      constructor <;>
        simp [Complex.normSq_apply] <;>
        ring

/-- Complex GIK bracket form of Hamilton's equations:
`{H, u_k}_ℂ(z) = trimerVF γ z k`. -/
theorem gikBracketC_trimerH_coord (γ : ℝ) (k : Fin 3) (z : Fin 3 → ℂ) :
    gikBracketC 3 (ofRealSmooth (trimerH γ)) (smoothCoordC 3 k) z = trimerVF γ z k := by
  rw [gikBracketC_def, weightedPlanarBracketC_ofReal_coord,
    hamiltonianVectorField_weightedPlanarBracket, weightedPlanarVF_def]
  have h := congrFun (hamiltonianVectorField_trimerH γ z) k
  rw [hamiltonianVectorField_gikBracket] at h
  simpa only [gikWeights_apply] using h

/-- `trimerH γ` and `trimerM γ` Poisson-commute under `gikBracket 3`. -/
theorem gikBracket_trimerH_trimerM (γ : ℝ) :
    gikBracket 3 (trimerH γ) (trimerM γ) = 0 := by
  ext z
  rw [gikBracket_apply, ContMDiffMap.coe_zero, Pi.zero_apply, Fin.sum_univ_three]
  simp only [fderiv_trimerH_apply, fderiv_trimerM_apply, Pi.single_apply]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
    sub_zero, zero_sub, mul_one, one_mul, star_zero, star_one, Complex.star_def,
    Complex.conj_I, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- `trimerH γ` and `trimerPi` Poisson-commute under `gikBracket 3`. -/
theorem gikBracket_trimerH_trimerPi (γ : ℝ) :
    gikBracket 3 (trimerH γ) trimerPi = 0 := by
  rw [trimerPi]
  exact gikBracket_eq_zero_of_u1Invariant_gikProduct fun s z ↦
    trimerQuadFun_u1Invariant (1 + Complex.I * γ) 1 s z

/-- `trimerM γ` and `trimerPi` Poisson-commute under `gikBracket 3`. -/
theorem gikBracket_trimerM_trimerPi (γ : ℝ) :
    gikBracket 3 (trimerM γ) trimerPi = 0 := by
  rw [trimerPi]
  exact gikBracket_eq_zero_of_u1Invariant_gikProduct fun s z ↦
    trimerQuadFun_u1Invariant (γ - Complex.I) (-1) s z

private lemma fderiv_trimerPi_apply (z δ : Fin 3 → ℂ) :
    fderiv ℝ (trimerPi : (Fin 3 → ℂ) → ℝ) z δ =
      2 * ((z 0).re * (δ 0).re + (z 0).im * (δ 0).im) *
          (1 + Complex.normSq (z 1)) * (1 + Complex.normSq (z 2)) +
        2 * ((z 1).re * (δ 1).re + (z 1).im * (δ 1).im) *
          (1 + Complex.normSq (z 0)) * (1 + Complex.normSq (z 2)) +
        2 * ((z 2).re * (δ 2).re + (z 2).im * (δ 2).im) *
          (1 + Complex.normSq (z 0)) * (1 + Complex.normSq (z 1)) := by
  let p (j : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j
  let rCLM (j : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (p j)
  let iCLM (j : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (p j)
  have hsite (j : Fin 3) :
      HasFDerivAt (fun v : Fin 3 → ℂ ↦ 1 + Complex.normSq (v j))
        ((2 * (z j).re) • rCLM j + (2 * (z j).im) • iCLM j) z := by
    have h1 := (((rCLM j).hasFDerivAt (x := z)).mul ((rCLM j).hasFDerivAt (x := z))).add
      (((iCLM j).hasFDerivAt (x := z)).mul ((iCLM j).hasFDerivAt (x := z)))
    have h2 := (hasFDerivAt_const (1 : ℝ) z).add h1
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ ?_) |>.congr_fderiv ?_
    · simp [Complex.normSq_apply, rCLM, iCLM, p]
    · ext v
      simp [rCLM, iCLM, p]
      ring
  have hprod := ((hsite 0).mul (hsite 1)).mul (hsite 2)
  have hpi : HasFDerivAt (trimerPi : (Fin 3 → ℂ) → ℝ) _ z :=
    hprod.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by
        simp only [Pi.mul_apply]
        exact trimerPi_eq_mul v)
  rw [hpi.fderiv]
  simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul, rCLM, iCLM, p,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    ContinuousLinearMap.proj_apply]
  ring

/-- **Functional independence of `(H, M, Π)`**: at `z₀ = ![1, 0, 2]`, the differentials of
`trimerH γ`, `trimerM γ`, and `trimerPi` are `ℝ`-linearly independent for every `γ : ℝ`
(the Jacobian on `(Pi.single 0 1, Pi.single 1 1, Pi.single 1 Complex.I)` has determinant
`-120 * (1 + γ ^ 2) ≠ 0`). -/
theorem trimer_integrals_linearIndependent (γ : ℝ) :
    let z₀ : Fin 3 → ℂ := ![1, 0, 2]
    LinearIndependent ℝ
      ![fderiv ℝ (trimerH γ) z₀, fderiv ℝ (trimerM γ) z₀, fderiv ℝ trimerPi z₀] := by
  intro z₀
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have eval (δ : Fin 3 → ℂ) :
      c 0 * fderiv ℝ (trimerH γ) z₀ δ + c 1 * fderiv ℝ (trimerM γ) z₀ δ +
        c 2 * fderiv ℝ trimerPi z₀ δ = 0 := by
    have hδ := DFunLike.congr_fun hc δ
    simpa [Fin.sum_univ_three] using hδ
  have h0 := eval (Pi.single 0 (1 : ℂ))
  have h1 := eval (Pi.single 1 (1 : ℂ))
  have h2 := eval (Pi.single 1 Complex.I)
  simp only [fderiv_trimerH_apply, fderiv_trimerM_apply, fderiv_trimerPi_apply, z₀,
    Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.star_def, Complex.normSq_apply] at h0 h1 h2
  norm_num at h0 h1 h2
  have hc1_eq : c 1 = γ * c 0 := by linarith
  rw [hc1_eq] at h1
  have hfac : c 0 * (6 + 6 * γ ^ 2) = 0 := by linarith
  have hpos : 0 < 6 + 6 * γ ^ 2 := by positivity
  have hc0 : c 0 = 0 := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
  have hc1 : c 1 = 0 := by rw [hc1_eq, hc0, mul_zero]
  have hc2 : c 2 = 0 := by rw [hc0, hc1] at h0; linarith
  intro i
  fin_cases i <;> assumption

end GIKHamiltonian

/-! ### 4. Power Bound, Trajectory Confinement, and Global Well-Posedness of `\eqref{AL}` -/

section GlobalTrimer

/-- Total optical power `P = |u|² + |v|² + |w|²` carried by a trimer state `z : Fin 3 → ℂ`. -/
noncomputable def trimerPower (z : Fin 3 → ℂ) : ℝ := ∑ k : Fin 3, Complex.normSq (z k)

/-- Definitional formula for `trimerPower`. -/
theorem trimerPower_def :
    trimerPower = fun z : Fin 3 → ℂ ↦ ∑ k : Fin 3, Complex.normSq (z k) := by rfl

@[simp]
theorem trimerPower_apply (z : Fin 3 → ℂ) :
    trimerPower z = ∑ k : Fin 3, Complex.normSq (z k) := by rfl

theorem trimerPower_nonneg (z : Fin 3 → ℂ) : 0 ≤ trimerPower z :=
  Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg (z k)

/-- **Power bound**: the total optical power `trimerPower z` is bounded above by
`trimerPi z - 1`. -/
theorem trimerPower_le_trimerPi_sub_one (z : Fin 3 → ℂ) :
    trimerPower z ≤ trimerPi z - 1 := by
  rw [trimerPower_apply, Fin.sum_univ_three, trimerPi_eq_mul]
  have h0 : 0 ≤ Complex.normSq (z 0) := Complex.normSq_nonneg _
  have h1 : 0 ≤ Complex.normSq (z 1) := Complex.normSq_nonneg _
  have h2 : 0 ≤ Complex.normSq (z 2) := Complex.normSq_nonneg _
  have hrem : 0 ≤ Complex.normSq (z 0) * Complex.normSq (z 1) +
      Complex.normSq (z 1) * Complex.normSq (z 2) +
      Complex.normSq (z 0) * Complex.normSq (z 2) +
      Complex.normSq (z 0) * Complex.normSq (z 1) * Complex.normSq (z 2) := by positivity
  linarith

/-- Smoothness of `Complex.normSq : ℂ → ℝ`. -/
theorem contDiff_normSq : ContDiff ℝ ∞ Complex.normSq := by
  have h : (Complex.normSq : ℂ → ℝ) = fun z ↦
      Complex.reCLM z * Complex.reCLM z + Complex.imCLM z * Complex.imCLM z := by
    ext z; simp [Complex.normSq_apply]
  rw [h]
  fun_prop

private lemma continuous_trimerPower : Continuous trimerPower := by
  rw [trimerPower_def]
  simp_rw [Fin.sum_univ_three]
  exact ((contDiff_normSq.continuous.comp (continuous_apply 0)).add
    (contDiff_normSq.continuous.comp (continuous_apply 1))).add
    (contDiff_normSq.continuous.comp (continuous_apply 2))

private lemma isCompact_trimerPower_sublevel (B : ℝ) :
    IsCompact {z : Fin 3 → ℂ | trimerPower z ≤ B} := by
  have hclosed : IsClosed {z : Fin 3 → ℂ | trimerPower z ≤ B} :=
    isClosed_Iic.preimage continuous_trimerPower
  have hsub : {z : Fin 3 → ℂ | trimerPower z ≤ B} ⊆
      Metric.closedBall (0 : Fin 3 → ℂ) (Real.sqrt (max B 0)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro k
    have hsq : ‖z k‖ ^ 2 ≤ max B 0 := by
      calc ‖z k‖ ^ 2 = Complex.normSq (z k) := by rw [Complex.normSq_eq_norm_sq]
        _ ≤ trimerPower z := by
          rw [trimerPower_apply]
          exact Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (z j)) (Finset.mem_univ k)
        _ ≤ B := hz
        _ ≤ max B 0 := le_max_left _ _
    exact Real.le_sqrt_of_sq_le hsq
  exact (isCompact_closedBall (0 : Fin 3 → ℂ) _).of_isClosed_subset hclosed hsub

private lemma contDiff_trimerVF (γ : ℝ) : ContDiff ℝ ∞ (trimerVF γ) := by
  let p (j : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j
  have hp (j : Fin 3) : ContDiff ℝ ∞ (fun z : Fin 3 → ℂ ↦ z j) := (p j).contDiff
  have hweight (j : Fin 3) :
      ContDiff ℝ ∞ (fun z : Fin 3 → ℂ ↦ (1 : ℂ) + (Complex.normSq (z j) : ℂ)) :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.comp (contDiff_normSq.comp (hp j)))
  rw [contDiff_pi]
  intro k
  fin_cases k
  · exact contDiff_const.mul
      (((hweight 0).mul ((hp 1).add (hp 2))).mul contDiff_const)
  · exact contDiff_const.mul
      ((hweight 1).mul (((hp 0).add (hp 2)).add (contDiff_const.mul ((hp 2).sub (hp 0)))))
  · exact contDiff_const.mul
      (((hweight 2).mul ((hp 0).add (hp 1))).mul contDiff_const)

private lemma existsUnique_global_of_compactTrapping
    {v : (Fin 3 → ℂ) → (Fin 3 → ℂ)} (hv : ContDiff ℝ 1 v)
    {K : Set (Fin 3 → ℂ)} (hK : IsCompact K) {z₀ : Fin 3 → ℂ}
    (htrap_fwd : ∀ (T : ℝ) (γ : ℝ → (Fin 3 → ℂ)), 0 < T → γ 0 = z₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt γ (v (γ t)) (Ici 0) t) → ∀ t ∈ Ico 0 T, γ t ∈ K)
    (htrap_bwd : ∀ (T : ℝ) (γ : ℝ → (Fin 3 → ℂ)), 0 < T → γ 0 = z₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt γ (-v (γ t)) (Ici 0) t) → ∀ t ∈ Ico 0 T, γ t ∈ K) :
    ∃ z : ℝ → (Fin 3 → ℂ),
      z 0 = z₀ ∧
      IsIntegralCurve z (fun _ ↦ v) ∧
      ∀ w : ℝ → (Fin 3 → ℂ), w 0 = z₀ → IsIntegralCurve w (fun _ ↦ v) → w = z := by
  obtain ⟨zpos, hzpos0, hzpos, hzpos_uniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping (U := univ) isOpen_univ hv.contDiffOn
      (mem_univ z₀) hK (subset_univ K)
      (fun T γ hT h0 hγ t ht ↦ htrap_fwd T γ hT h0 (fun s hs ↦ (hγ s hs).2) t ht)
  obtain ⟨zneg, hzneg0, hzneg, hzneg_uniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping (U := univ) isOpen_univ hv.neg.contDiffOn
      (mem_univ z₀) hK (subset_univ K)
      (fun T γ hT h0 hγ t ht ↦ htrap_bwd T γ hT h0 (fun s hs ↦ (hγ s hs).2) t ht)
  let z : ℝ → (Fin 3 → ℂ) := fun t ↦ if 0 ≤ t then zpos t else zneg (-t)
  have hz0 : z 0 = z₀ := by simp [z, hzpos0]
  have hcurve : IsIntegralCurve z (fun _ ↦ v) := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : (fun s ↦ zneg (-s)) =ᶠ[𝓝 t] z := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        simp [z, not_le.mpr hs]
      have hd_neg : HasDerivAt zneg (-v (zneg (-t))) (-t) :=
        (hzneg (-t) (mem_Ici.mpr (by linarith))).2.2
      have hd_comp : HasDerivAt (fun s ↦ zneg (-s)) (v (zneg (-t))) t := by
        have hc := hd_neg.scomp t (hasDerivAt_neg t)
        simpa only [Function.comp_def, neg_one_smul, neg_neg] using hc
      have hzt : z t = zneg (-t) := by simp [z, not_le.mpr ht]
      rw [hzt]
      exact hd_comp.congr_of_eventuallyEq hev.symm
    · have hr : HasDerivWithinAt z (v (z 0)) (Ici 0) 0 := by
        have hr0 : HasDerivWithinAt zpos (v (zpos 0)) (Ici 0) 0 :=
          (hzpos 0 le_rfl).2.2.hasDerivWithinAt
        refine (hr0.congr (fun s hs ↦ ?_) (by simp [z])).congr_deriv (by simp [z])
        simp only [z, ite_eq_left_iff]
        exact fun hnot ↦ absurd (mem_Ici.mp hs) hnot
      have hl : HasDerivWithinAt z (v (z 0)) (Iic 0) 0 := by
        have hl0 : HasDerivWithinAt zneg (-v (zneg 0)) (Ici 0) 0 :=
          (hzneg 0 le_rfl).2.2.hasDerivWithinAt
        have hc : HasDerivWithinAt (fun s ↦ zneg (-s)) (v (zneg 0)) (Iic 0) 0 := by
          have h := hl0.scomp_of_eq 0 ((hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt (s := Iic 0))
            (fun s hs ↦ mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs))) neg_zero.symm
          simpa only [Function.comp_def, neg_zero, neg_one_smul, neg_neg] using h
        refine (hc.congr (fun s hs ↦ ?_) (by simp [z, hzpos0, hzneg0])).congr_deriv
          (by simp [z, hzpos0, hzneg0])
        rcases eq_or_lt_of_le (mem_Iic.mp hs) with rfl | hlt
        · simp [z, hzpos0, hzneg0]
        · simp [z, not_le.mpr hlt]
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact hl.union hr
    · have hev : zpos =ᶠ[𝓝 t] z := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        simp [z, hs.le]
      have hzt : z t = zpos t := by simp [z, ht.le]
      rw [hzt]
      exact (hzpos t ht.le).2.2.congr_of_eventuallyEq hev.symm
  refine ⟨z, hz0, hcurve, fun w hw0 hw ↦ ?_⟩
  ext t
  rcases le_or_gt 0 t with ht | ht
  · have hEq := hzpos_uniq w hw0 (fun s _ ↦ ⟨mem_univ _, (hw s).hasDerivWithinAt⟩)
    simp [z, ht, hEq ht]
  · let wneg : ℝ → (Fin 3 → ℂ) := fun s ↦ w (-s)
    have hwneg0 : wneg 0 = z₀ := by simp [wneg, hw0]
    have hwneg :
        ∀ s ∈ Ici (0 : ℝ), wneg s ∈ univ ∧ HasDerivWithinAt wneg (-v (wneg s)) (Ici 0) s :=
      fun s _ ↦ ⟨mem_univ _, by
        have hc := (hw (-s)).scomp s (hasDerivAt_neg s)
        have hc' : HasDerivAt wneg (-v (wneg s)) s := by
          simpa only [wneg, Function.comp_def, neg_one_smul] using hc
        exact hc'.hasDerivWithinAt⟩
    have hEq := hzneg_uniq wneg hwneg0 hwneg
    have hval := hEq (show 0 ≤ -t by linarith)
    simp only [wneg, neg_neg] at hval
    simp [z, not_le.mpr ht, hval]

private lemma trimerPi_eq_of_isIntegralCurveOn_neg (γ : ℝ) {δ : ℝ → (Fin 3 → ℂ)} {T : ℝ}
    (hδ : ∀ s ∈ Ico 0 T, HasDerivWithinAt δ (-trimerVF γ (δ s)) (Ici 0) s)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    trimerPi (δ t) = trimerPi (δ 0) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rfl
  · let η : ℝ → (Fin 3 → ℂ) := fun r ↦ δ (-r)
    have hη : ∀ r ∈ Icc (-t) 0,
        HasDerivWithinAt η
          ((isPoissonBracket_weightedPlanarBracket (gikWeights 3)
            (contDiff_gikWeights 3)).hamiltonianVectorField (trimerH γ) (η r))
          (Icc (-t) 0) r := by
      intro r hr
      have hvf : (isPoissonBracket_weightedPlanarBracket (gikWeights 3)
          (contDiff_gikWeights 3)).hamiltonianVectorField (trimerH γ) (η r) =
          trimerVF γ (η r) := by
        simpa only [← gikBracket_def] using hamiltonianVectorField_trimerH γ (η r)
      rw [hvf]
      have hr' : -r ∈ Ico 0 T := ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩
      have hd := hδ (-r) hr'
      have hc := hd.scomp r ((hasDerivAt_neg r).hasDerivWithinAt (s := Icc (-t) 0))
        (fun s hs ↦ mem_Ici.mpr (neg_nonneg.mpr (mem_Icc.mp hs).2))
      simpa only [η, Function.comp_def, neg_one_smul, neg_neg] using hc
    have hbr :
        weightedPlanarBracket (gikWeights 3) (contDiff_gikWeights 3) (trimerH γ) trimerPi =
          0 := by
      rw [← gikBracket_def]
      exact gikBracket_trimerH_trimerPi γ
    have hcon := conservedOn_of_poissonBracket_eq_zero (gikWeights 3) (contDiff_gikWeights 3)
      isPreconnected_Icc hη hbr ⟨le_rfl, neg_nonpos.mpr ht_pos.le⟩
      ⟨neg_nonpos.mpr ht_pos.le, le_rfl⟩
    simpa only [η, neg_neg, neg_zero] using hcon.symm

/-- **Global existence, uniqueness, conservation, and trajectory confinement for `\eqref{AL}`**:
for any `γ : ℝ` and initial state `z₀ : Fin 3 → ℂ`, there exists a unique global integral curve
`z : ℝ → (Fin 3 → ℂ)` of `trimerVF γ` with `z 0 = z₀`. Along `z`, the three integrals `trimerH γ`,
`trimerM γ`, and `trimerPi` are constant, and `trimerPower (z t) ≤ trimerPi z₀ - 1` for all
`t : ℝ`. -/
theorem existsUnique_global_trimer (γ : ℝ) (z₀ : Fin 3 → ℂ) :
    ∃ z : ℝ → (Fin 3 → ℂ),
      z 0 = z₀ ∧
      IsIntegralCurve z (fun _ ↦ trimerVF γ) ∧
      (∀ t : ℝ, trimerH γ (z t) = trimerH γ z₀) ∧
      (∀ t : ℝ, trimerM γ (z t) = trimerM γ z₀) ∧
      (∀ t : ℝ, trimerPi (z t) = trimerPi z₀) ∧
      (∀ t : ℝ, trimerPower (z t) ≤ trimerPi z₀ - 1) ∧
      ∀ w : ℝ → (Fin 3 → ℂ), w 0 = z₀ → IsIntegralCurve w (fun _ ↦ trimerVF γ) → w = z := by
  let B : ℝ := trimerPi z₀ - 1
  let K : Set (Fin 3 → ℂ) := {z | trimerPower z ≤ B}
  have hK : IsCompact K := isCompact_trimerPower_sublevel B
  have hbr :
      weightedPlanarBracket (gikWeights 3) (contDiff_gikWeights 3) (trimerH γ) trimerPi = 0 := by
    rw [← gikBracket_def]
    exact gikBracket_trimerH_trimerPi γ
  have htrap_fwd : ∀ (T : ℝ) (δ : ℝ → (Fin 3 → ℂ)), 0 < T → δ 0 = z₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (trimerVF γ (δ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, δ t ∈ K := by
    intro T δ _ hδ0 hδ t ht
    have hδ' : ∀ s ∈ Ico 0 T,
        HasDerivWithinAt δ
          ((isPoissonBracket_weightedPlanarBracket (gikWeights 3)
            (contDiff_gikWeights 3)).hamiltonianVectorField (trimerH γ) (δ s))
          (Ico 0 T) s := fun s hs ↦ by
      have hvf : (isPoissonBracket_weightedPlanarBracket (gikWeights 3)
          (contDiff_gikWeights 3)).hamiltonianVectorField (trimerH γ) (δ s) =
          trimerVF γ (δ s) := by
        simpa only [← gikBracket_def] using hamiltonianVectorField_trimerH γ (δ s)
      rw [hvf]
      exact (hδ s hs).mono Ico_subset_Ici_self
    have hpi : trimerPi (δ t) = trimerPi (δ 0) :=
      conservedOn_of_poissonBracket_eq_zero (gikWeights 3) (contDiff_gikWeights 3)
        isPreconnected_Ico hδ' hbr ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht
    change trimerPower (δ t) ≤ B
    calc trimerPower (δ t) ≤ trimerPi (δ t) - 1 := trimerPower_le_trimerPi_sub_one (δ t)
      _ = trimerPi z₀ - 1 := by rw [hpi, hδ0]
  have htrap_bwd : ∀ (T : ℝ) (δ : ℝ → (Fin 3 → ℂ)), 0 < T → δ 0 = z₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (-trimerVF γ (δ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, δ t ∈ K := by
    intro T δ _ hδ0 hδ t ht
    have hpi := trimerPi_eq_of_isIntegralCurveOn_neg γ hδ ht
    change trimerPower (δ t) ≤ B
    calc trimerPower (δ t) ≤ trimerPi (δ t) - 1 := trimerPower_le_trimerPi_sub_one (δ t)
      _ = trimerPi z₀ - 1 := by rw [hpi, hδ0]
  obtain ⟨z, hz0, hcurve, huniq⟩ := existsUnique_global_of_compactTrapping
    ((contDiff_trimerVF γ).of_le (by simp)) hK htrap_fwd htrap_bwd
  have hHam_curve : ∀ t : ℝ, HasDerivAt z
      ((isPoissonBracket_weightedPlanarBracket (gikWeights 3)
        (contDiff_gikWeights 3)).hamiltonianVectorField (trimerH γ) (z t)) t := by
    intro t
    have hvf : (isPoissonBracket_weightedPlanarBracket (gikWeights 3)
        (contDiff_gikWeights 3)).hamiltonianVectorField (trimerH γ) (z t) =
        trimerVF γ (z t) := by
      simpa only [← gikBracket_def] using hamiltonianVectorField_trimerH γ (z t)
    rw [hvf]
    exact hcurve t
  have hH : ∀ t : ℝ, trimerH γ (z t) = trimerH γ z₀ := fun t ↦ by
    have heq := conserved_of_poissonBracket_eq_zero (gikWeights 3) (contDiff_gikWeights 3)
      hHam_curve
      ((isAlternatingBiderivation_weightedPlanarBracket (gikWeights 3)
        (contDiff_gikWeights 3)).apply_self (trimerH γ)) t
    simpa [hz0] using heq
  have hM : ∀ t : ℝ, trimerM γ (z t) = trimerM γ z₀ := fun t ↦ by
    have hbrM :
        weightedPlanarBracket (gikWeights 3) (contDiff_gikWeights 3) (trimerH γ) (trimerM γ) =
          0 := by
      rw [← gikBracket_def]
      exact gikBracket_trimerH_trimerM γ
    have heq := conserved_of_poissonBracket_eq_zero (gikWeights 3) (contDiff_gikWeights 3)
      hHam_curve hbrM t
    simpa [hz0] using heq
  have hPi : ∀ t : ℝ, trimerPi (z t) = trimerPi z₀ := fun t ↦ by
    have heq := conserved_of_poissonBracket_eq_zero (gikWeights 3) (contDiff_gikWeights 3)
      hHam_curve hbr t
    simpa [hz0] using heq
  have hP : ∀ t : ℝ, trimerPower (z t) ≤ trimerPi z₀ - 1 := fun t ↦ by
    calc trimerPower (z t) ≤ trimerPi (z t) - 1 := trimerPower_le_trimerPi_sub_one (z t)
      _ = trimerPi z₀ - 1 := by rw [hPi t]
  exact ⟨z, hz0, hcurve, hH, hM, hPi, hP, huniq⟩

end GlobalTrimer

/-! ### 5. Nonintegrable Cross-Compensated Trimer Family `\eqref{ALf}` -/

section NonintegrableGeneralTrimer

/-- Vector field of the generalized nonintegrable cross-compensated trimer `\eqref{ALf}` on
`Fin 3 → ℂ` with radial weight functions `f : Fin 3 → ℝ → ℝ`. -/
noncomputable def generalTrimerVF (f : Fin 3 → ℝ → ℝ) (γ : ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![-Complex.I * ((f 0 (Complex.normSq (z 0)) : ℂ) * (z 1 + z 2) * (1 + Complex.I * γ)),
    -Complex.I * ((f 1 (Complex.normSq (z 1)) : ℂ) *
      (z 0 + z 2 + Complex.I * γ * (z 2 - z 0))),
    -Complex.I * ((f 2 (Complex.normSq (z 2)) : ℂ) * (z 0 + z 1) * (1 - Complex.I * γ))]

/-- Definitional formula for `generalTrimerVF`. -/
theorem generalTrimerVF_def :
    generalTrimerVF = fun (f : Fin 3 → ℝ → ℝ) (γ : ℝ) (z : Fin 3 → ℂ) ↦
      ![-Complex.I * ((f 0 (Complex.normSq (z 0)) : ℂ) * (z 1 + z 2) * (1 + Complex.I * γ)),
        -Complex.I * ((f 1 (Complex.normSq (z 1)) : ℂ) *
          (z 0 + z 2 + Complex.I * γ * (z 2 - z 0))),
        -Complex.I * ((f 2 (Complex.normSq (z 2)) : ℂ) * (z 0 + z 1) * (1 - Complex.I * γ))] :=
  by rfl

@[simp]
theorem generalTrimerVF_apply (f : Fin 3 → ℝ → ℝ) (γ : ℝ) (z : Fin 3 → ℂ) :
    generalTrimerVF f γ z =
      ![-Complex.I * ((f 0 (Complex.normSq (z 0)) : ℂ) * (z 1 + z 2) * (1 + Complex.I * γ)),
        -Complex.I * ((f 1 (Complex.normSq (z 1)) : ℂ) *
          (z 0 + z 2 + Complex.I * γ * (z 2 - z 0))),
        -Complex.I * ((f 2 (Complex.normSq (z 2)) : ℂ) * (z 0 + z 1) * (1 - Complex.I * γ))] :=
  by rfl

/-- Specializing `generalTrimerVF` to `f _ ρ = 1 + ρ` recovers `trimerVF`. -/
theorem trimerVF_eq_generalTrimerVF (γ : ℝ) (z : Fin 3 → ℂ) :
    trimerVF γ z = generalTrimerVF (fun _ ρ ↦ 1 + ρ) γ z := by
  ext k; fin_cases k <;> simp

private lemma contDiff_generalTrimerVF (f : Fin 3 → ℝ → ℝ)
    (hf : ∀ k, ContDiff ℝ 1 (f k)) (γ : ℝ) :
    ContDiff ℝ 1 (generalTrimerVF f γ) := by
  let p (j : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j
  have hp (j : Fin 3) : ContDiff ℝ 1 (fun z : Fin 3 → ℂ ↦ z j) := (p j).contDiff
  have hweight (j : Fin 3) :
      ContDiff ℝ 1 (fun z : Fin 3 → ℂ ↦ ((f j (Complex.normSq (z j)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((hf j).comp ((contDiff_normSq.of_le (by simp)).comp (hp j)))
  rw [contDiff_pi]
  intro k
  fin_cases k
  · exact contDiff_const.mul
      (((hweight 0).mul ((hp 1).add (hp 2))).mul contDiff_const)
  · exact contDiff_const.mul
      ((hweight 1).mul (((hp 0).add (hp 2)).add (contDiff_const.mul ((hp 2).sub (hp 0)))))
  · exact contDiff_const.mul
      (((hweight 2).mul ((hp 0).add (hp 1))).mul contDiff_const)

/-- `generalTrimerVF f γ` equals `weightedPlanarVF` with weights `w k u = f k (normSq u)` and
Hamiltonian `trimerH γ` without requiring smoothness of `f`. -/
theorem generalTrimerVF_eq_weightedPlanarVF (f : Fin 3 → ℝ → ℝ) (γ : ℝ) (z : Fin 3 → ℂ) :
    generalTrimerVF f γ z =
      weightedPlanarVF (fun k u ↦ f k (Complex.normSq u)) (trimerH γ) z := by
  ext k
  fin_cases k <;>
    · simp only [generalTrimerVF_apply, weightedPlanarVF_def, fderiv_trimerH_apply,
        Pi.single_apply, Complex.ext_iff]
      constructor <;>
        simp <;>
        ring

/-- **Weighted Poisson Hamiltonian representation of `\eqref{ALf}`**: when `f k` is smooth for
each `k`, the Hamiltonian vector field of `trimerH γ` under the weighted planar bracket with
weights `u ↦ f k (Complex.normSq u)` equals `generalTrimerVF f γ`. -/
theorem hamiltonianVectorField_generalTrimerVF (f : Fin 3 → ℝ → ℝ)
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) (γ : ℝ) (z : Fin 3 → ℂ) :
    (isPoissonBracket_weightedPlanarBracket (fun k u ↦ f k (Complex.normSq u))
      (fun k ↦ (hf k).comp contDiff_normSq)).hamiltonianVectorField (trimerH γ) z =
      generalTrimerVF f γ z := by
  rw [hamiltonianVectorField_weightedPlanarBracket, generalTrimerVF_eq_weightedPlanarVF]

/-- Radial antiderivative `F(ρ) = ∫ r in 0..ρ, (f r)⁻¹` appearing in the conserved integral `I`
of `\eqref{ALf}`. -/
noncomputable def trimerAntideriv (f : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..ρ, (f r)⁻¹

/-- Definitional formula for `trimerAntideriv`. -/
theorem trimerAntideriv_def :
    trimerAntideriv = fun (f : ℝ → ℝ) (ρ : ℝ) ↦ ∫ r in (0 : ℝ)..ρ, (f r)⁻¹ := by rfl

@[simp]
theorem trimerAntideriv_apply (f : ℝ → ℝ) (ρ : ℝ) :
    trimerAntideriv f ρ = ∫ r in (0 : ℝ)..ρ, (f r)⁻¹ := by rfl

/-- First integral `I = F₀(|u|²) + F₁(|v|²) + F₂(|w|²)` of the nonintegrable trimer family
`\eqref{ALf}`. -/
noncomputable def generalTrimerIntegral (f : Fin 3 → ℝ → ℝ) (z : Fin 3 → ℂ) : ℝ :=
  ∑ k : Fin 3, trimerAntideriv (f k) (Complex.normSq (z k))

/-- Definitional formula for `generalTrimerIntegral`. -/
theorem generalTrimerIntegral_def :
    generalTrimerIntegral = fun (f : Fin 3 → ℝ → ℝ) (z : Fin 3 → ℂ) ↦
      ∑ k : Fin 3, trimerAntideriv (f k) (Complex.normSq (z k)) := by rfl

@[simp]
theorem generalTrimerIntegral_apply (f : Fin 3 → ℝ → ℝ) (z : Fin 3 → ℂ) :
    generalTrimerIntegral f z =
      ∑ k : Fin 3, trimerAntideriv (f k) (Complex.normSq (z k)) := by rfl

/-- Derivative `F'(ρ) = (f ρ)⁻¹` for `ρ ≥ 0` (including at `ρ = 0` via continuity and
`f 0 > 0`). -/
theorem hasDerivAt_trimerAntideriv {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ ρ, 0 ≤ ρ → 0 < f ρ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasDerivAt (trimerAntideriv f) (f ρ)⁻¹ ρ := by
  have hcont_on : ContinuousOn (fun r ↦ (f r)⁻¹) (uIcc 0 ρ) := by
    rw [uIcc_of_le hρ]
    exact hf_cont.continuousOn.inv₀ fun r hr ↦ (hf_pos r hr.1).ne'
  have hint : IntervalIntegrable (fun r ↦ (f r)⁻¹) volume 0 ρ := hcont_on.intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun r ↦ (f r)⁻¹) (𝓝 ρ) :=
    hf_cont.measurable.inv.stronglyMeasurable.stronglyMeasurableAtFilter
  have hc : ContinuousAt (fun r ↦ (f r)⁻¹) ρ :=
    hf_cont.continuousAt.inv₀ (hf_pos ρ hρ).ne'
  simpa only [trimerAntideriv_def] using intervalIntegral.integral_hasDerivAt_right hint hmeas hc

/-- Monotonicity lower bound `ρ ≤ trimerAntideriv f ρ` for `ρ ≥ 0` when `0 < f ≤ 1`. -/
theorem le_trimerAntideriv {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ ρ, 0 ≤ ρ → 0 < f ρ) (hf_zero : f 0 = 1) (hf_le : ∀ ρ, 0 < ρ → f ρ ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ ≤ trimerAntideriv f ρ := by
  have hcont_on : ContinuousOn (fun r ↦ (f r)⁻¹) (Icc 0 ρ) :=
    hf_cont.continuousOn.inv₀ fun r hr ↦ (hf_pos r hr.1).ne'
  have hint : IntervalIntegrable (fun r ↦ (f r)⁻¹) volume 0 ρ :=
    (uIcc_of_le hρ ▸ hcont_on).intervalIntegrable
  have hmono : ∫ _ in (0 : ℝ)..ρ, (1 : ℝ) ≤ ∫ r in (0 : ℝ)..ρ, (f r)⁻¹ := by
    refine intervalIntegral.integral_mono_on hρ intervalIntegrable_const hint fun r hr ↦ ?_
    refine (one_le_inv₀ (hf_pos r hr.1)).mpr ?_
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · exact hf_zero.le
    · exact hf_le r hr_pos
  simpa [trimerAntideriv_apply] using hmono

/-- Power comparison `trimerPower z ≤ generalTrimerIntegral f z`. -/
theorem trimerPower_le_generalTrimerIntegral {f : Fin 3 → ℝ → ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hf_pos : ∀ k ρ, 0 ≤ ρ → 0 < f k ρ)
    (hf_zero : ∀ k, f k 0 = 1) (hf_le : ∀ k ρ, 0 < ρ → f k ρ ≤ 1) (z : Fin 3 → ℂ) :
    trimerPower z ≤ generalTrimerIntegral f z := by
  rw [trimerPower_apply, generalTrimerIntegral_apply]
  exact Finset.sum_le_sum fun k _ ↦
    le_trimerAntideriv (hf_cont k) (hf_pos k) (hf_zero k) (hf_le k) (Complex.normSq_nonneg (z k))

private lemma hasFDerivAt_generalTrimerIntegral {f : Fin 3 → ℝ → ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hf_pos : ∀ k ρ, 0 ≤ ρ → 0 < f k ρ) (z : Fin 3 → ℂ) :
    HasFDerivAt (generalTrimerIntegral f)
      (∑ k : Fin 3, (f k (Complex.normSq (z k)))⁻¹ •
        ((2 * (z k).re) •
          (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) k)) +
         (2 * (z k).im) •
          (Complex.imCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) k)))) z := by
  let p (j : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j
  let rCLM (j : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (p j)
  let iCLM (j : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (p j)
  have hcomp (k : Fin 3) :
      HasFDerivAt (fun v : Fin 3 → ℂ ↦ trimerAntideriv (f k) (Complex.normSq (v k)))
        ((f k (Complex.normSq (z k)))⁻¹ •
          ((2 * (z k).re) • rCLM k + (2 * (z k).im) • iCLM k)) z := by
    have hsq : HasFDerivAt (fun v : Fin 3 → ℂ ↦ Complex.normSq (v k))
        ((2 * (z k).re) • rCLM k + (2 * (z k).im) • iCLM k) z := by
      have h1 := (((rCLM k).hasFDerivAt (x := z)).mul ((rCLM k).hasFDerivAt (x := z))).add
        (((iCLM k).hasFDerivAt (x := z)).mul ((iCLM k).hasFDerivAt (x := z)))
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ ?_) |>.congr_fderiv ?_
      · simp [Complex.normSq_apply, rCLM, iCLM, p]
      · ext δ
        simp [rCLM, iCLM, p]
        ring
    have hd := hasDerivAt_trimerAntideriv (hf_cont k) (hf_pos k) (Complex.normSq_nonneg (z k))
    refine (hd.hasFDerivAt.comp z hsq).congr_fderiv ?_
    ext δ
    simp [smul_eq_mul]
    ring
  have hsum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hcomp k
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ ?_)
  simp [generalTrimerIntegral_apply]

private lemma fderiv_generalTrimerIntegral_apply {f : Fin 3 → ℝ → ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hf_pos : ∀ k ρ, 0 ≤ ρ → 0 < f k ρ)
    (z δ : Fin 3 → ℂ) :
    fderiv ℝ (generalTrimerIntegral f) z δ =
      ∑ k : Fin 3, (f k (Complex.normSq (z k)))⁻¹ *
        (2 * (z k).re * (δ k).re + 2 * (z k).im * (δ k).im) := by
  rw [(hasFDerivAt_generalTrimerIntegral hf_cont hf_pos z).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, add_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    ContinuousLinearMap.proj_apply]

private lemma continuous_generalTrimerIntegral {f : Fin 3 → ℝ → ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hf_pos : ∀ k ρ, 0 ≤ ρ → 0 < f k ρ) :
    Continuous (generalTrimerIntegral f) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (hasFDerivAt_generalTrimerIntegral hf_cont hf_pos z).continuousAt

/-- **Conservation of `I` along solutions of `\eqref{ALf}` on any preconnected set**: along any
integral curve `z` of `generalTrimerVF f γ` on a preconnected set `s : Set ℝ`, the radial
integral `generalTrimerIntegral f` is constant. -/
theorem generalTrimerIntegral_eq_of_isIntegralCurveOn {f : Fin 3 → ℝ → ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hf_pos : ∀ k ρ, 0 ≤ ρ → 0 < f k ρ)
    {γ : ℝ} {z : ℝ → (Fin 3 → ℂ)} {s : Set ℝ} (hs : IsPreconnected s)
    (hz : IsIntegralCurveOn z (fun _ ↦ generalTrimerVF f γ) s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    generalTrimerIntegral f (z t) = generalTrimerIntegral f (z t₀) := by
  have hconst_ab : ∀ a b : ℝ, a < b → a ∈ s → b ∈ s →
      generalTrimerIntegral f (z b) = generalTrimerIntegral f (z a) := by
    intro a b hab ha hb
    have hIcc_sub : Icc a b ⊆ s := (isPreconnected_iff_ordConnected.mp hs).out ha hb
    have hcont : ContinuousOn (fun r ↦ generalTrimerIntegral f (z r)) (Icc a b) :=
      (continuous_generalTrimerIntegral hf_cont hf_pos).comp_continuousOn
        ((hz.mono hIcc_sub).continuousOn)
    have hderiv_Ioo : ∀ r ∈ Ioo a b, HasDerivAt (fun r ↦ generalTrimerIntegral f (z r)) 0 r := by
      intro r hr
      have hr_mem : r ∈ s := hIcc_sub (Ioo_subset_Icc_self hr)
      have hnhds : s ∈ 𝓝 r := mem_of_superset (Ioo_mem_nhds hr.1 hr.2)
        (Ioo_subset_Icc_self.trans hIcc_sub)
      have hz_at : HasDerivAt z
          (weightedPlanarVF (fun k u ↦ f k (Complex.normSq u)) (trimerH γ) (z r)) r := by
        rw [← generalTrimerVF_eq_weightedPlanarVF]
        exact (hz r hr_mem).hasDerivAt hnhds
      have hH_diff : DifferentiableAt ℝ (trimerH γ) (z r) :=
        (trimerH γ).contMDiff.contDiff.differentiable (by simp) (z r)
      have hI_diff : DifferentiableAt ℝ (generalTrimerIntegral f) (z r) :=
        (hasFDerivAt_generalTrimerIntegral hf_cont hf_pos (z r)).differentiableAt
      have hH_U1 : ∀ θ : ℝ,
          trimerH γ (fun k ↦ Complex.exp ((θ : ℂ) * Complex.I) * z r k) = trimerH γ (z r) :=
        fun θ ↦ trimerQuadFun_u1Invariant (1 + Complex.I * γ) 1 θ (z r)
      have hI_rad : ∃ c : ℝ, ∀ k : Fin 3,
          f k (Complex.normSq (z r k)) *
            fderiv ℝ (generalTrimerIntegral f) (z r) (Pi.single k (1 : ℂ)) = c * (z r k).re ∧
          f k (Complex.normSq (z r k)) *
            fderiv ℝ (generalTrimerIntegral f) (z r) (Pi.single k Complex.I) =
            c * (z r k).im := by
        refine ⟨2, fun k ↦ ?_⟩
        have hpos_k : f k (Complex.normSq (z r k)) ≠ 0 :=
          (hf_pos k _ (Complex.normSq_nonneg _)).ne'
        constructor
        · rw [fderiv_generalTrimerIntegral_apply hf_cont hf_pos, Finset.sum_eq_single k]
          · simp only [Pi.single_eq_same, Complex.one_re, Complex.one_im, mul_one, mul_zero,
              add_zero]
            field_simp [hpos_k]
          · intro j _ hjk
            simp [Pi.single_eq_of_ne hjk]
          · intro hk
            exact absurd (Finset.mem_univ k) hk
        · rw [fderiv_generalTrimerIntegral_apply hf_cont hf_pos, Finset.sum_eq_single k]
          · simp only [Pi.single_eq_same, Complex.I_re, Complex.I_im, mul_zero, mul_one,
              zero_add]
            field_simp [hpos_k]
          · intro j _ hjk
            simp [Pi.single_eq_of_ne hjk]
          · intro hk
            exact absurd (Finset.mem_univ k) hk
      exact hasDerivAt_zero_of_u1Invariant_weightedPlanarVF
        (fun k u ↦ f k (Complex.normSq u)) hz_at hH_diff hI_diff hH_U1 hI_rad
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ generalTrimerIntegral f (z r))
      0 hab hcont (fun r hr ↦ hderiv_Ioo r hr)
    have hzero : (generalTrimerIntegral f (z b) - generalTrimerIntegral f (z a)) / (b - a) = 0 :=
      hslope.symm
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right hba)
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · exact (hconst_ab t t₀ hlt ht ht₀).symm
  · rfl
  · exact hconst_ab t₀ t hgt ht₀ ht

/-- **Power bound along solutions of `\eqref{ALf}` on any preconnected set**: along any integral
curve `z` of `generalTrimerVF f γ` on a preconnected set `s`, `trimerPower (z t)` is bounded
above by `generalTrimerIntegral f (z t₀)`. -/
theorem trimerPower_le_of_isIntegralCurveOn {f : Fin 3 → ℝ → ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hf_pos : ∀ k ρ, 0 ≤ ρ → 0 < f k ρ)
    (hf_zero : ∀ k, f k 0 = 1) (hf_le : ∀ k ρ, 0 < ρ → f k ρ ≤ 1)
    {γ : ℝ} {z : ℝ → (Fin 3 → ℂ)} {s : Set ℝ} (hs : IsPreconnected s)
    (hz : IsIntegralCurveOn z (fun _ ↦ generalTrimerVF f γ) s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    trimerPower (z t) ≤ generalTrimerIntegral f (z t₀) := by
  calc trimerPower (z t) ≤ generalTrimerIntegral f (z t) :=
        trimerPower_le_generalTrimerIntegral hf_cont hf_pos hf_zero hf_le (z t)
    _ = generalTrimerIntegral f (z t₀) :=
        generalTrimerIntegral_eq_of_isIntegralCurveOn hf_cont hf_pos hs hz ht₀ ht

/-- **Global existence, uniqueness, conservation, and trajectory confinement for `\eqref{ALf}`**:
when each `f k` is `C¹` and satisfies `0 < f k ρ` for `ρ ≥ 0`, `f k 0 = 1`, and `f k ρ ≤ 1` for
`ρ > 0`, every initial state `z₀ : Fin 3 → ℂ` admits a unique global integral curve `z` of
`generalTrimerVF f γ` with `z 0 = z₀`, conserving `generalTrimerIntegral f` and satisfying
`trimerPower (z t) ≤ generalTrimerIntegral f z₀` for all `t : ℝ`. -/
theorem existsUnique_global_generalTrimer {f : Fin 3 → ℝ → ℝ}
    (hf_c1 : ∀ k, ContDiff ℝ 1 (f k)) (hf_pos : ∀ k ρ, 0 ≤ ρ → 0 < f k ρ)
    (hf_zero : ∀ k, f k 0 = 1) (hf_le : ∀ k ρ, 0 < ρ → f k ρ ≤ 1)
    (γ : ℝ) (z₀ : Fin 3 → ℂ) :
    ∃ z : ℝ → (Fin 3 → ℂ),
      z 0 = z₀ ∧
      IsIntegralCurve z (fun _ ↦ generalTrimerVF f γ) ∧
      (∀ t : ℝ, generalTrimerIntegral f (z t) = generalTrimerIntegral f z₀) ∧
      (∀ t : ℝ, trimerPower (z t) ≤ generalTrimerIntegral f z₀) ∧
      ∀ w : ℝ → (Fin 3 → ℂ), w 0 = z₀ →
        IsIntegralCurve w (fun _ ↦ generalTrimerVF f γ) → w = z := by
  have hf_cont : ∀ k, Continuous (f k) := fun k ↦ (hf_c1 k).continuous
  let B : ℝ := generalTrimerIntegral f z₀
  let K : Set (Fin 3 → ℂ) := {z | trimerPower z ≤ B}
  have hK : IsCompact K := isCompact_trimerPower_sublevel B
  have hz₀K : z₀ ∈ K := trimerPower_le_generalTrimerIntegral hf_cont hf_pos hf_zero hf_le z₀
  have htrap_fwd : ∀ (T : ℝ) (δ : ℝ → (Fin 3 → ℂ)), 0 < T → δ 0 = z₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (generalTrimerVF f γ (δ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, δ t ∈ K := by
    intro T δ _ hδ0 hδ t ht
    have hδ' : IsIntegralCurveOn δ (fun _ ↦ generalTrimerVF f γ) (Ico 0 T) :=
      fun s hs ↦ (hδ s hs).mono Ico_subset_Ici_self
    have hle := trimerPower_le_of_isIntegralCurveOn hf_cont hf_pos hf_zero hf_le
      isPreconnected_Ico hδ' ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht
    simpa [K, B, hδ0] using hle
  have htrap_bwd : ∀ (T : ℝ) (δ : ℝ → (Fin 3 → ℂ)), 0 < T → δ 0 = z₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (-generalTrimerVF f γ (δ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, δ t ∈ K := by
    intro T δ _ hδ0 hδ t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa [hδ0] using hz₀K
    · let η : ℝ → (Fin 3 → ℂ) := fun r ↦ δ (-r)
      have hη : IsIntegralCurveOn η (fun _ ↦ generalTrimerVF f γ) (Icc (-t) 0) := by
        intro r hr
        have hr' : -r ∈ Ico 0 T := ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩
        have hc := (hδ (-r) hr').scomp r ((hasDerivAt_neg r).hasDerivWithinAt (s := Icc (-t) 0))
          (fun s hs ↦ mem_Ici.mpr (neg_nonneg.mpr (mem_Icc.mp hs).2))
        simpa only [η, Function.comp_def, neg_one_smul, neg_neg] using hc
      have hle := trimerPower_le_of_isIntegralCurveOn hf_cont hf_pos hf_zero hf_le
        isPreconnected_Icc hη ⟨neg_nonpos.mpr ht_pos.le, le_rfl⟩
        ⟨le_rfl, neg_nonpos.mpr ht_pos.le⟩
      simpa [K, B, η, hδ0] using hle
  obtain ⟨z, hz0, hcurve, huniq⟩ := existsUnique_global_of_compactTrapping
    (contDiff_generalTrimerVF f hf_c1 γ) hK htrap_fwd htrap_bwd
  have hI : ∀ t : ℝ, generalTrimerIntegral f (z t) = generalTrimerIntegral f z₀ := fun t ↦ by
    have heq := generalTrimerIntegral_eq_of_isIntegralCurveOn hf_cont hf_pos
      isPreconnected_univ (hcurve.isIntegralCurveOn univ) (mem_univ 0) (mem_univ t)
    simpa [hz0] using heq
  have hP : ∀ t : ℝ, trimerPower (z t) ≤ generalTrimerIntegral f z₀ := fun t ↦ by
    have hle := trimerPower_le_of_isIntegralCurveOn hf_cont hf_pos hf_zero hf_le
      isPreconnected_univ (hcurve.isIntegralCurveOn univ) (mem_univ 0) (mem_univ t)
    simpa [hz0] using hle
  exact ⟨z, hz0, hcurve, hI, hP, huniq⟩

end NonintegrableGeneralTrimer

end Papers.arxiv_2303_14493
