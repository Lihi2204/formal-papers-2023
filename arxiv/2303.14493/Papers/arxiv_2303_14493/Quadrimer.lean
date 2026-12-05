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
public import Papers.arxiv_2303_14493.NecklacePoisson

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Integrable $\mathcal{PT}$-Symmetric Quadrimer

Formalization of Section 4.2 ("Quadrimer") of Barashenkov–Smuts–Chernyavsky
(`arXiv:2303.14493v1`), covering the integrable four-waveguide non-Hermitian Ablowitz–Ladik
necklace `\eqref{4AL}`, its
$\mathcal{PT}$-symmetry, Hermitian linearization at the origin with purely real spectrum and
invariant total power, canonical Gerdjikov–Ivanov–Kulish (GIK) Hamiltonian representation, four
mutually commuting and linearly independent first integrals `(H, M, Π, I)` establishing complete
Liouville integrability, and global existence, uniqueness, and trajectory confinement.

## Main declarations

- `Papers.arxiv_2303_14493.quadrimerVF`, `Papers.arxiv_2303_14493.quadrimerP`,
  `Papers.arxiv_2303_14493.quadrimerPT`, `Papers.arxiv_2303_14493.quadrimerVF_pt_symmetry`:
  integrable quadrimer vector field `\eqref{4AL}` on `Fin 4 → ℂ` and $\mathcal{PT}$-invariance.
- `Papers.arxiv_2303_14493.quadrimerLinearMatrix`,
  `Papers.arxiv_2303_14493.isHermitian_quadrimerLinearMatrix`,
  `Papers.arxiv_2303_14493.spectrum_quadrimerLinearMatrix_subset_real`,
  `Papers.arxiv_2303_14493.hasFDerivAt_quadrimerVF_zero`,
  `Papers.arxiv_2303_14493.quadrimer_linearized_norm_const`: Hermitian linearization at `0` with
  purely real spectrum and conserved linearized total power.
- `Papers.arxiv_2303_14493.quadrimerH`, `Papers.arxiv_2303_14493.quadrimerM`,
  `Papers.arxiv_2303_14493.quadrimerPi`, `Papers.arxiv_2303_14493.quadrimerI`,
  `Papers.arxiv_2303_14493.hamiltonianVectorField_quadrimerH`,
  `Papers.arxiv_2303_14493.gikBracketC_quadrimerH_coord`,
  `Papers.arxiv_2303_14493.gikBracket_quadrimerH_quadrimerM`,
  `Papers.arxiv_2303_14493.gikBracket_quadrimerH_quadrimerPi`,
  `Papers.arxiv_2303_14493.gikBracket_quadrimerM_quadrimerPi`,
  `Papers.arxiv_2303_14493.gikBracket_quadrimerI_quadrimerPi`,
  `Papers.arxiv_2303_14493.gikBracket_quadrimerH_quadrimerI`,
  `Papers.arxiv_2303_14493.gikBracket_quadrimerM_quadrimerI`,
  `Papers.arxiv_2303_14493.quadrimer_integrals_linearIndependent`: canonical GIK Hamiltonian
  representation, all six vanishing Poisson brackets, and linear independence of `(H, M, Π, I)`.
- `Papers.arxiv_2303_14493.quadrimerPower`,
  `Papers.arxiv_2303_14493.quadrimerPower_le_quadrimerPi_sub_one`,
  `Papers.arxiv_2303_14493.existsUnique_global_quadrimer`: power bound, trajectory confinement,
  and unique global integral curve on `ℝ`.

## Source correspondence

- `BARASHENKOV_JPhysA_118177_CLEAN.tex` (`arXiv:2303.14493v1`),
  Section 4.2 (`\subsection{Quadrimer}`, lines 1133–1186): system `\eqref{4AL}`,
  $\mathcal{PT}$-symmetry, linearization, Hamiltonian `H`, momentum `M`, product `\Pi`, and
  quartic integral `I`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_14493

open Filter Function Matrix Metric Set
open scoped ContDiff Manifold Topology

/-! ### 1. Integrable Quadrimer `\eqref{4AL}` and $\mathcal{PT}$-Symmetry -/

section IntegrableQuadrimerPT

/-- Vector field of the integrable $\mathcal{PT}$-symmetric Ablowitz–Ladik quadrimer
`\eqref{4AL}` on `Fin 4 → ℂ` (with `0 ↦ u₁, 1 ↦ u₂, 2 ↦ u₃, 3 ↦ u₄`), solved for
`z' = -i * (...)`. -/
noncomputable def quadrimerVF (γ : ℝ) (z : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![-Complex.I * ((1 + (Complex.normSq (z 0) : ℂ)) * (z 1 + z 3) * (1 + Complex.I * γ)),
    -Complex.I * ((1 + (Complex.normSq (z 1) : ℂ)) *
      (z 2 + z 0 + Complex.I * γ * (z 2 - z 0))),
    -Complex.I * ((1 + (Complex.normSq (z 2) : ℂ)) *
      (z 3 + z 1 + Complex.I * γ * (z 3 - z 1))),
    -Complex.I * ((1 + (Complex.normSq (z 3) : ℂ)) * (z 0 + z 2) * (1 - Complex.I * γ))]

/-- Definitional formula for `quadrimerVF`. -/
theorem quadrimerVF_def :
    quadrimerVF = fun (γ : ℝ) (z : Fin 4 → ℂ) ↦
      ![-Complex.I * ((1 + (Complex.normSq (z 0) : ℂ)) * (z 1 + z 3) * (1 + Complex.I * γ)),
        -Complex.I * ((1 + (Complex.normSq (z 1) : ℂ)) *
          (z 2 + z 0 + Complex.I * γ * (z 2 - z 0))),
        -Complex.I * ((1 + (Complex.normSq (z 2) : ℂ)) *
          (z 3 + z 1 + Complex.I * γ * (z 3 - z 1))),
        -Complex.I * ((1 + (Complex.normSq (z 3) : ℂ)) * (z 0 + z 2) * (1 - Complex.I * γ))] :=
  by rfl

@[simp]
theorem quadrimerVF_apply (γ : ℝ) (z : Fin 4 → ℂ) :
    quadrimerVF γ z =
      ![-Complex.I * ((1 + (Complex.normSq (z 0) : ℂ)) * (z 1 + z 3) * (1 + Complex.I * γ)),
        -Complex.I * ((1 + (Complex.normSq (z 1) : ℂ)) *
          (z 2 + z 0 + Complex.I * γ * (z 2 - z 0))),
        -Complex.I * ((1 + (Complex.normSq (z 2) : ℂ)) *
          (z 3 + z 1 + Complex.I * γ * (z 3 - z 1))),
        -Complex.I * ((1 + (Complex.normSq (z 3) : ℂ)) * (z 0 + z 2) * (1 - Complex.I * γ))] :=
  by rfl

/-- Component equations `\eqref{4AL1}`–`\eqref{4AL4}` for `i * quadrimerVF γ z`. -/
theorem I_mul_quadrimerVF (γ : ℝ) (z : Fin 4 → ℂ) :
    Complex.I * quadrimerVF γ z 0 =
        (1 + (Complex.normSq (z 0) : ℂ)) * (z 1 + z 3) * (1 + Complex.I * γ) ∧
      Complex.I * quadrimerVF γ z 1 =
        (1 + (Complex.normSq (z 1) : ℂ)) * (z 2 + z 0 + Complex.I * γ * (z 2 - z 0)) ∧
      Complex.I * quadrimerVF γ z 2 =
        (1 + (Complex.normSq (z 2) : ℂ)) * (z 3 + z 1 + Complex.I * γ * (z 3 - z 1)) ∧
      Complex.I * quadrimerVF γ z 3 =
        (1 + (Complex.normSq (z 3) : ℂ)) * (z 0 + z 2) * (1 - Complex.I * γ) := by
  simp only [quadrimerVF_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- Spatial parity involution `P(u₁, u₂, u₃, u₄) = (u₄, u₃, u₂, u₁)` on `Fin 4 → ℂ`. -/
def quadrimerP (z : Fin 4 → ℂ) : Fin 4 → ℂ := ![z 3, z 2, z 1, z 0]

/-- Definitional formula for `quadrimerP`. -/
theorem quadrimerP_def : quadrimerP = fun (z : Fin 4 → ℂ) ↦ ![z 3, z 2, z 1, z 0] := by rfl

@[simp]
theorem quadrimerP_apply (z : Fin 4 → ℂ) : quadrimerP z = ![z 3, z 2, z 1, z 0] := by rfl

theorem quadrimerP_quadrimerP (z : Fin 4 → ℂ) : quadrimerP (quadrimerP z) = z := by
  ext k
  fin_cases k <;> simp

/-- Combined $\mathcal{PT}$-transformation `z ↦ (t ↦ star (quadrimerP (z (-t))))` on
trajectories `ℝ → (Fin 4 → ℂ)`. -/
noncomputable def quadrimerPT (z : ℝ → (Fin 4 → ℂ)) (t : ℝ) (k : Fin 4) : ℂ :=
  star (quadrimerP (z (-t)) k)

/-- Definitional formula for `quadrimerPT`. -/
theorem quadrimerPT_def :
    quadrimerPT = fun (z : ℝ → (Fin 4 → ℂ)) (t : ℝ) (k : Fin 4) ↦ star (quadrimerP (z (-t)) k) :=
  by rfl

@[simp]
theorem quadrimerPT_apply (z : ℝ → (Fin 4 → ℂ)) (t : ℝ) (k : Fin 4) :
    quadrimerPT z t k = star (quadrimerP (z (-t)) k) := by rfl

private noncomputable def quadrimerPTLin : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
  { toFun := fun v k ↦ star (quadrimerP v k)
    map_add' := fun u v ↦ by ext k; fin_cases k <;> simp
    map_smul' := fun r v ↦ by ext k; fin_cases k <;> simp [Complex.real_smul]
    cont := by
      refine continuous_pi fun k ↦ ?_
      fin_cases k <;> exact Complex.continuous_conj.comp (continuous_apply _) }

/-- Pointwise $\mathcal{PT}$-equivariance of `quadrimerVF γ`: reversing and conjugating the
vector field via `fun v k ↦ -star (quadrimerP v k)` equals `quadrimerVF γ` applied to
`star (quadrimerP v)`. -/
theorem quadrimerVF_pt_equivariance (γ : ℝ) (v : Fin 4 → ℂ) :
    (fun k ↦ -star (quadrimerP (quadrimerVF γ v) k)) =
      quadrimerVF γ (fun k ↦ star (quadrimerP v k)) := by
  ext k
  fin_cases k <;>
    · simp only [quadrimerP_apply, quadrimerVF_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.star_def,
        Complex.normSq_conj]
      rw [Complex.ext_iff]
      simp only [Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      constructor <;> ring

/-- **$\mathcal{PT}$-symmetry of the integrable quadrimer `\eqref{4AL}`**: if `z` solves
`z' = quadrimerVF γ (z t)` globally on `ℝ`, then `quadrimerPT z` also solves
`(quadrimerPT z)' = quadrimerVF γ (quadrimerPT z t)` globally on `ℝ`. -/
theorem quadrimerVF_pt_symmetry {γ : ℝ} {z : ℝ → (Fin 4 → ℂ)}
    (hz : ∀ t : ℝ, HasDerivAt z (quadrimerVF γ (z t)) t) :
    ∀ t : ℝ, HasDerivAt (quadrimerPT z) (quadrimerVF γ (quadrimerPT z t)) t := by
  intro t
  have hneg : HasDerivAt (fun s : ℝ ↦ z (-s)) (-quadrimerVF γ (z (-t))) t := by
    have hc := (hz (-t)).scomp t (hasDerivAt_neg t)
    simpa only [Function.comp_def, neg_one_smul] using hc
  have hlin : HasDerivAt (fun s : ℝ ↦ quadrimerPTLin (z (-s)))
      (quadrimerPTLin (-quadrimerVF γ (z (-t)))) t :=
    quadrimerPTLin.hasFDerivAt.comp_hasDerivAt t hneg
  have hfun : (fun s : ℝ ↦ quadrimerPTLin (z (-s))) = quadrimerPT z := by
    ext s k
    rfl
  have hval : quadrimerPTLin (-quadrimerVF γ (z (-t))) = quadrimerVF γ (quadrimerPT z t) := by
    rw [map_neg]
    ext k
    exact congrFun (quadrimerVF_pt_equivariance γ (z (-t))) k
  rw [hfun, hval] at hlin
  exact hlin

end IntegrableQuadrimerPT

/-! ### 2. Linearization at `0` and Purely Real Spectrum -/

section Linearization

/-- Hermitian coefficient matrix `L(γ)` in the linearization `i z' = L(γ) z` of `\eqref{4AL}`
around the trivial state `u₁ = u₂ = u₃ = u₄ = 0`. -/
noncomputable def quadrimerLinearMatrix (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1 + Complex.I * γ, 0, 1 + Complex.I * γ;
     1 - Complex.I * γ, 0, 1 + Complex.I * γ, 0;
     0, 1 - Complex.I * γ, 0, 1 + Complex.I * γ;
     1 - Complex.I * γ, 0, 1 - Complex.I * γ, 0]

/-- Definitional formula for `quadrimerLinearMatrix`. -/
theorem quadrimerLinearMatrix_def :
    quadrimerLinearMatrix = fun (γ : ℝ) ↦
      !![0, 1 + Complex.I * γ, 0, 1 + Complex.I * γ;
         1 - Complex.I * γ, 0, 1 + Complex.I * γ, 0;
         0, 1 - Complex.I * γ, 0, 1 + Complex.I * γ;
         1 - Complex.I * γ, 0, 1 - Complex.I * γ, 0] := by rfl

@[simp]
theorem quadrimerLinearMatrix_apply (γ : ℝ) :
    quadrimerLinearMatrix γ =
      !![0, 1 + Complex.I * γ, 0, 1 + Complex.I * γ;
         1 - Complex.I * γ, 0, 1 + Complex.I * γ, 0;
         0, 1 - Complex.I * γ, 0, 1 + Complex.I * γ;
         1 - Complex.I * γ, 0, 1 - Complex.I * γ, 0] := by rfl

/-- The linearized quadrimer matrix `quadrimerLinearMatrix γ` is Hermitian for every `γ : ℝ`. -/
theorem isHermitian_quadrimerLinearMatrix (γ : ℝ) : (quadrimerLinearMatrix γ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [quadrimerLinearMatrix_apply, Complex.conj_ofReal, sub_eq_add_neg]

/-- The spectrum of `quadrimerLinearMatrix γ` over `ℂ` is purely real for every `γ : ℝ`. -/
theorem spectrum_quadrimerLinearMatrix_subset_real (γ : ℝ) :
    ∀ μ ∈ spectrum ℂ (quadrimerLinearMatrix γ), μ.im = 0 := by
  intro μ hμ
  rw [(isHermitian_quadrimerLinearMatrix γ).spectrum_eq_image_range] at hμ
  rcases hμ with ⟨r, _, rfl⟩
  simp

/-- Continuous `ℝ`-linear map `-i * L(γ)` matching
`-Complex.I • (quadrimerLinearMatrix γ).mulVecLin`. -/
noncomputable def quadrimerLinearCLM (γ : ℝ) : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
  ((-Complex.I • (quadrimerLinearMatrix γ).mulVecLin).restrictScalars ℝ).toContinuousLinearMap

/-- Definitional formula for `quadrimerLinearCLM`. -/
theorem quadrimerLinearCLM_def (γ : ℝ) :
    quadrimerLinearCLM γ =
      ((-Complex.I • (quadrimerLinearMatrix γ).mulVecLin).restrictScalars
        ℝ).toContinuousLinearMap := by rfl

@[simp]
theorem quadrimerLinearCLM_apply (γ : ℝ) (v : Fin 4 → ℂ) :
    quadrimerLinearCLM γ v = (-Complex.I • (quadrimerLinearMatrix γ).mulVecLin) v := by rfl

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

/-- **Linearization of `\eqref{4AL}` at `0`**: `quadrimerVF γ` is Fréchet differentiable at `0`
with derivative `-Complex.I • (quadrimerLinearMatrix γ).mulVecLin`. -/
theorem hasFDerivAt_quadrimerVF_zero (γ : ℝ) :
    HasFDerivAt (quadrimerVF γ) (quadrimerLinearCLM γ) 0 := by
  let p (j : Fin 4) : (Fin 4 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) j
  have hcomp : ∀ k : Fin 4,
      HasFDerivAt (fun z : Fin 4 → ℂ ↦ quadrimerVF γ z k)
        ((p k).comp (quadrimerLinearCLM γ)) 0 := by
    intro k
    have hweight (j : Fin 4) :
        HasFDerivAt (fun z : Fin 4 → ℂ ↦ (1 : ℂ) + (Complex.normSq (z j) : ℂ))
          (0 : (Fin 4 → ℂ) →L[ℝ] ℂ) 0 := by
      have hc : HasFDerivAt (fun z : Fin 4 → ℂ ↦ (Complex.normSq (z j) : ℂ))
          (0 : (Fin 4 → ℂ) →L[ℝ] ℂ) 0 := by
        have h1 := hasFDerivAt_normSq_zero.comp (0 : Fin 4 → ℂ)
          ((p j).hasFDerivAt (x := (0 : Fin 4 → ℂ)))
        have h2 := Complex.ofRealCLM.hasFDerivAt.comp (0 : Fin 4 → ℂ) h1
        exact (h2.congr_fderiv (by ext v; simp)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      exact (((hasFDerivAt_const (1 : ℂ) (0 : Fin 4 → ℂ)).add hc).congr_fderiv
        (by ext v; simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hmul_c (a : ℂ) {g : (Fin 4 → ℂ) → ℂ} {L : (Fin 4 → ℂ) →L[ℝ] ℂ}
        (hg : HasFDerivAt g L 0) :
        HasFDerivAt (fun z ↦ a * g z) (a • L) 0 :=
      (((hasFDerivAt_const a (0 : Fin 4 → ℂ)).mul hg).congr_fderiv
        (by ext v; simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    fin_cases k
    · have hlin : HasFDerivAt (fun z : Fin 4 → ℂ ↦ z 1 + z 3) (p 1 + p 3) 0 :=
        ((p 1).hasFDerivAt (x := 0)).add ((p 3).hasFDerivAt (x := 0))
      have hprod : HasFDerivAt
          (fun z : Fin 4 → ℂ ↦ (1 + (Complex.normSq (z 0) : ℂ)) * (z 1 + z 3))
          (p 1 + p 3) 0 :=
        ((hweight 0).mul hlin).congr_fderiv (by ext v; simp)
      have hfull := hmul_c (-Complex.I) (hmul_c (1 + Complex.I * γ) hprod)
      refine hfull.congr_fderiv ?_ |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ ?_)
      · ext v
        simp [quadrimerLinearCLM_apply, quadrimerLinearMatrix_apply, dotProduct,
          Fin.sum_univ_four, p]
        ring
      · simp [quadrimerVF_apply]
        ring
    · have hlin : HasFDerivAt
          (fun z : Fin 4 → ℂ ↦ z 2 + z 0 + Complex.I * γ * (z 2 - z 0))
          (p 2 + p 0 + (Complex.I * γ) • (p 2 - p 0)) 0 :=
        (((p 2).hasFDerivAt (x := 0)).add ((p 0).hasFDerivAt (x := 0))).add
          (hmul_c (Complex.I * γ) (((p 2).hasFDerivAt (x := 0)).sub ((p 0).hasFDerivAt (x := 0))))
      have hprod : HasFDerivAt
          (fun z : Fin 4 → ℂ ↦
            (1 + (Complex.normSq (z 1) : ℂ)) * (z 2 + z 0 + Complex.I * γ * (z 2 - z 0)))
          (p 2 + p 0 + (Complex.I * γ) • (p 2 - p 0)) 0 :=
        ((hweight 1).mul hlin).congr_fderiv (by ext v; simp)
      have hfull := hmul_c (-Complex.I) hprod
      refine hfull.congr_fderiv ?_ |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ ?_)
      · ext v
        simp [quadrimerLinearCLM_apply, quadrimerLinearMatrix_apply, dotProduct,
          Fin.sum_univ_four, p]
        ring
      · simp [quadrimerVF_apply]
    · have hlin : HasFDerivAt
          (fun z : Fin 4 → ℂ ↦ z 3 + z 1 + Complex.I * γ * (z 3 - z 1))
          (p 3 + p 1 + (Complex.I * γ) • (p 3 - p 1)) 0 :=
        (((p 3).hasFDerivAt (x := 0)).add ((p 1).hasFDerivAt (x := 0))).add
          (hmul_c (Complex.I * γ) (((p 3).hasFDerivAt (x := 0)).sub ((p 1).hasFDerivAt (x := 0))))
      have hprod : HasFDerivAt
          (fun z : Fin 4 → ℂ ↦
            (1 + (Complex.normSq (z 2) : ℂ)) * (z 3 + z 1 + Complex.I * γ * (z 3 - z 1)))
          (p 3 + p 1 + (Complex.I * γ) • (p 3 - p 1)) 0 :=
        ((hweight 2).mul hlin).congr_fderiv (by ext v; simp)
      have hfull := hmul_c (-Complex.I) hprod
      refine hfull.congr_fderiv ?_ |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ ?_)
      · ext v
        simp [quadrimerLinearCLM_apply, quadrimerLinearMatrix_apply, dotProduct,
          Fin.sum_univ_four, p]
        ring
      · simp [quadrimerVF_apply]
    · have hlin : HasFDerivAt (fun z : Fin 4 → ℂ ↦ z 0 + z 2) (p 0 + p 2) 0 :=
        ((p 0).hasFDerivAt (x := 0)).add ((p 2).hasFDerivAt (x := 0))
      have hprod : HasFDerivAt
          (fun z : Fin 4 → ℂ ↦ (1 + (Complex.normSq (z 3) : ℂ)) * (z 0 + z 2))
          (p 0 + p 2) 0 :=
        ((hweight 3).mul hlin).congr_fderiv (by ext v; simp)
      have hfull := hmul_c (-Complex.I) (hmul_c (1 - Complex.I * γ) hprod)
      refine hfull.congr_fderiv ?_ |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ ?_)
      · ext v
        simp [quadrimerLinearCLM_apply, quadrimerLinearMatrix_apply, dotProduct,
          Fin.sum_univ_four, p]
        ring
      · simp [quadrimerVF_apply]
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
system `z' = (-Complex.I • (quadrimerLinearMatrix γ).mulVecLin) (z t)` conserves the total power
`∑ k, Complex.normSq (z t k)` for all `γ : ℝ` and all `t : ℝ`. -/
theorem quadrimer_linearized_norm_const (γ : ℝ) {z : ℝ → (Fin 4 → ℂ)}
    (hz : ∀ t : ℝ, HasDerivAt z ((-Complex.I • (quadrimerLinearMatrix γ).mulVecLin) (z t)) t)
    (t : ℝ) :
    ∑ k : Fin 4, Complex.normSq (z t k) = ∑ k : Fin 4, Complex.normSq (z 0 k) := by
  let p (j : Fin 4) : (Fin 4 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) j
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ ∑ k : Fin 4, Complex.normSq (z r k)) 0 s := by
    intro s
    have hcomp (k : Fin 4) :
        HasDerivAt (fun r ↦ z r k)
          ((-Complex.I • (quadrimerLinearMatrix γ).mulVecLin) (z s) k) s :=
      (p k).hasFDerivAt.comp_hasDerivAt s (hz s)
    have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hasDerivAt_normSq_comp (hcomp k)
    refine hsum.congr_deriv ?_
    let A := quadrimerLinearMatrix γ
    let v := z s
    have hH : A.IsHermitian := isHermitian_quadrimerLinearMatrix γ
    let Q : ℂ := ∑ k : Fin 4, star (v k) * (A *ᵥ v) k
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
    have hval : ∑ k : Fin 4, 2 * (star (v k) * ((-Complex.I • A.mulVecLin) v k)).re =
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

/-! ### 3. Canonical GIK Hamiltonian Structure and Four Integrals in Involution -/

section GIKHamiltonian

private noncomputable def quadrimerQuadFun (c σ : ℂ) (z : Fin 4 → ℂ) : ℝ :=
  2 * (c * (star (z 0) * z 1 + star (z 1) * z 2 +
    star (z 2) * z 3 + σ * (z 3 * star (z 0)))).re

private lemma contDiff_quadrimerQuadFun (c σ : ℂ) :
    ContDiff ℝ ∞ (quadrimerQuadFun c σ) := by
  let p (j : Fin 4) : (Fin 4 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) j
  have hp (j : Fin 4) : ContDiff ℝ ∞ (fun z : Fin 4 → ℂ ↦ z j) := (p j).contDiff
  have hpc (j : Fin 4) : ContDiff ℝ ∞ (fun z : Fin 4 → ℂ ↦ star (z j)) :=
    (Complex.conjCLE.toContinuousLinearMap.comp (p j)).contDiff
  have hpoly : ContDiff ℝ ∞
      (fun z : Fin 4 → ℂ ↦
        c * (star (z 0) * z 1 + star (z 1) * z 2 +
          star (z 2) * z 3 + σ * (z 3 * star (z 0)))) :=
    contDiff_const.mul
      (((((hpc 0).mul (hp 1)).add ((hpc 1).mul (hp 2))).add
        ((hpc 2).mul (hp 3))).add (contDiff_const.mul ((hp 3).mul (hpc 0))))
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp hpoly)

private lemma fderiv_quadrimerQuadFun_apply (c σ : ℂ) (z δ : Fin 4 → ℂ) :
    fderiv ℝ (quadrimerQuadFun c σ) z δ =
      2 * (c * (star (z 0) * δ 1 + star (δ 0) * z 1 +
        star (z 1) * δ 2 + star (δ 1) * z 2 +
        star (z 2) * δ 3 + star (δ 2) * z 3 +
        σ * (δ 3 * star (z 0) + z 3 * star (δ 0)))).re := by
  let p (j : Fin 4) : (Fin 4 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) j
  let pc (j : Fin 4) : (Fin 4 → ℂ) →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp (p j)
  have hp (j : Fin 4) : HasFDerivAt (fun v : Fin 4 → ℂ ↦ v j) (p j) z :=
    (p j).hasFDerivAt (x := z)
  have hpc (j : Fin 4) : HasFDerivAt (fun v : Fin 4 → ℂ ↦ star (v j)) (pc j) z :=
    (pc j).hasFDerivAt (x := z)
  have h01 := (hpc 0).mul (hp 1)
  have h12 := (hpc 1).mul (hp 2)
  have h23 := (hpc 2).mul (hp 3)
  have h30 := (hasFDerivAt_const σ z).mul ((hp 3).mul (hpc 0))
  have hsum := ((h01.add h12).add h23).add h30
  have hmul := (hasFDerivAt_const c z).mul hsum
  have hre := Complex.reCLM.hasFDerivAt.comp z hmul
  have h2 : HasFDerivAt (quadrimerQuadFun c σ) _ z :=
    ((hasFDerivAt_const (2 : ℝ) z).mul hre).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [h2.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    smul_apply, smul_eq_mul, smul_zero, add_zero, Pi.add_apply, Pi.mul_apply, p, pc,
    ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Complex.star_def]
  congr 2
  ring

/-- Smooth Hamiltonian `H` of the integrable quadrimer `\eqref{4AL}`:
`H = (1 + i γ)(u₁^* u₂ + u₂^* u₃ + u₃^* u₄ + u₄ u₁^*) + c.c.` -/
noncomputable def quadrimerH (γ : ℝ) : C^∞⟮𝓘(ℝ, Fin 4 → ℂ), Fin 4 → ℂ; ℝ⟯ :=
  ⟨fun z ↦ quadrimerQuadFun (1 + Complex.I * γ) 1 z,
    (contDiff_quadrimerQuadFun (1 + Complex.I * γ) 1).contMDiff⟩

/-- Definitional formula for `quadrimerH`. -/
theorem quadrimerH_def (γ : ℝ) :
    ⇑(quadrimerH γ) = fun z : Fin 4 → ℂ ↦
      2 * ((1 + Complex.I * γ) *
        (star (z 0) * z 1 + star (z 1) * z 2 + star (z 2) * z 3 + z 3 * star (z 0))).re := by
  ext z; simp [quadrimerH, quadrimerQuadFun]

@[simp]
theorem quadrimerH_apply (γ : ℝ) (z : Fin 4 → ℂ) :
    quadrimerH γ z =
      2 * ((1 + Complex.I * γ) *
        (star (z 0) * z 1 + star (z 1) * z 2 + star (z 2) * z 3 + z 3 * star (z 0))).re := by
  simp [quadrimerH, quadrimerQuadFun]

/-- Algebraic equivalence of `quadrimerH γ z` with the complex-conjugate sum `w + star w`. -/
theorem quadrimerH_eq_add_star (γ : ℝ) (z : Fin 4 → ℂ) :
    ((quadrimerH γ z : ℝ) : ℂ) =
      (1 + Complex.I * γ) *
          (star (z 0) * z 1 + star (z 1) * z 2 + star (z 2) * z 3 + z 3 * star (z 0)) +
        star ((1 + Complex.I * γ) *
          (star (z 0) * z 1 + star (z 1) * z 2 + star (z 2) * z 3 + z 3 * star (z 0))) := by
  rw [quadrimerH_apply, Complex.star_def, Complex.add_conj]

/-- Conserved total momentum
`M = (γ - i)(u₁^* u₂ + u₂^* u₃ + u₃^* u₄ - u₄ u₁^*) + c.c.` of the quadrimer `\eqref{4AL}`. -/
noncomputable def quadrimerM (γ : ℝ) : C^∞⟮𝓘(ℝ, Fin 4 → ℂ), Fin 4 → ℂ; ℝ⟯ :=
  ⟨fun z ↦ quadrimerQuadFun (γ - Complex.I) (-1) z,
    (contDiff_quadrimerQuadFun (γ - Complex.I) (-1)).contMDiff⟩

/-- Definitional formula for `quadrimerM`. -/
theorem quadrimerM_def (γ : ℝ) :
    ⇑(quadrimerM γ) = fun z : Fin 4 → ℂ ↦
      2 * ((γ - Complex.I) *
        (star (z 0) * z 1 + star (z 1) * z 2 + star (z 2) * z 3 - z 3 * star (z 0))).re := by
  ext z; simp [quadrimerM, quadrimerQuadFun, sub_eq_add_neg]

@[simp]
theorem quadrimerM_apply (γ : ℝ) (z : Fin 4 → ℂ) :
    quadrimerM γ z =
      2 * ((γ - Complex.I) *
        (star (z 0) * z 1 + star (z 1) * z 2 + star (z 2) * z 3 - z 3 * star (z 0))).re := by
  simp [quadrimerM, quadrimerQuadFun, sub_eq_add_neg]

/-- Algebraic equivalence of `quadrimerM γ z` with the complex-conjugate sum `w + star w`. -/
theorem quadrimerM_eq_add_star (γ : ℝ) (z : Fin 4 → ℂ) :
    ((quadrimerM γ z : ℝ) : ℂ) =
      (γ - Complex.I) *
          (star (z 0) * z 1 + star (z 1) * z 2 + star (z 2) * z 3 - z 3 * star (z 0)) +
        star ((γ - Complex.I) *
          (star (z 0) * z 1 + star (z 1) * z 2 + star (z 2) * z 3 - z 3 * star (z 0))) := by
  rw [quadrimerM_apply, Complex.star_def, Complex.add_conj]

/-- Conserved product integral `Π = ∏ k, (1 + |u_k|²)` of the quadrimer `\eqref{4AL}`. -/
noncomputable def quadrimerPi : C^∞⟮𝓘(ℝ, Fin 4 → ℂ), Fin 4 → ℂ; ℝ⟯ :=
  gikProduct 4

/-- Definitional formula for `quadrimerPi`. -/
theorem quadrimerPi_def :
    ⇑quadrimerPi = fun z : Fin 4 → ℂ ↦ ∏ k : Fin 4, (1 + Complex.normSq (z k)) := by
  ext z; rw [quadrimerPi, gikProduct_apply]

@[simp]
theorem quadrimerPi_apply (z : Fin 4 → ℂ) :
    quadrimerPi z = ∏ k : Fin 4, (1 + Complex.normSq (z k)) := by
  rw [quadrimerPi, gikProduct_apply]

theorem quadrimerPi_eq_mul (z : Fin 4 → ℂ) :
    quadrimerPi z =
      (1 + Complex.normSq (z 0)) * (1 + Complex.normSq (z 1)) *
        (1 + Complex.normSq (z 2)) * (1 + Complex.normSq (z 3)) := by
  rw [quadrimerPi_apply, Fin.prod_univ_four]

private noncomputable def quadrimerIFun (γ : ℝ) (z : Fin 4 → ℂ) : ℝ :=
  2 * ((1 - Complex.I * γ) *
    (z 0 * star (z 1) * z 2 * star (z 3) - z 1 * star (z 3) - z 0 * star (z 2))).re

private lemma contDiff_quadrimerIFun (γ : ℝ) : ContDiff ℝ ∞ (quadrimerIFun γ) := by
  let p (j : Fin 4) : (Fin 4 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) j
  have hp (j : Fin 4) : ContDiff ℝ ∞ (fun z : Fin 4 → ℂ ↦ z j) := (p j).contDiff
  have hpc (j : Fin 4) : ContDiff ℝ ∞ (fun z : Fin 4 → ℂ ↦ star (z j)) :=
    (Complex.conjCLE.toContinuousLinearMap.comp (p j)).contDiff
  have hpoly : ContDiff ℝ ∞
      (fun z : Fin 4 → ℂ ↦
        (1 - Complex.I * γ) *
          (z 0 * star (z 1) * z 2 * star (z 3) - z 1 * star (z 3) - z 0 * star (z 2))) :=
    contDiff_const.mul
      ((((((hp 0).mul (hpc 1)).mul (hp 2)).mul (hpc 3)).sub ((hp 1).mul (hpc 3))).sub
        ((hp 0).mul (hpc 2)))
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp hpoly)

private lemma fderiv_quadrimerIFun_apply (γ : ℝ) (z δ : Fin 4 → ℂ) :
    fderiv ℝ (quadrimerIFun γ) z δ =
      2 * ((1 - Complex.I * γ) *
        (δ 0 * star (z 1) * z 2 * star (z 3) +
          z 0 * star (δ 1) * z 2 * star (z 3) +
          z 0 * star (z 1) * δ 2 * star (z 3) +
          z 0 * star (z 1) * z 2 * star (δ 3) -
          (δ 1 * star (z 3) + z 1 * star (δ 3)) -
          (δ 0 * star (z 2) + z 0 * star (δ 2)))).re := by
  let p (j : Fin 4) : (Fin 4 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) j
  let pc (j : Fin 4) : (Fin 4 → ℂ) →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp (p j)
  have hp (j : Fin 4) : HasFDerivAt (fun v : Fin 4 → ℂ ↦ v j) (p j) z :=
    (p j).hasFDerivAt (x := z)
  have hpc (j : Fin 4) : HasFDerivAt (fun v : Fin 4 → ℂ ↦ star (v j)) (pc j) z :=
    (pc j).hasFDerivAt (x := z)
  have h01 := (hp 0).mul (hpc 1)
  have h012 := h01.mul (hp 2)
  have h0123 := h012.mul (hpc 3)
  have h13 := (hp 1).mul (hpc 3)
  have h02 := (hp 0).mul (hpc 2)
  have hsub := (h0123.sub h13).sub h02
  have hmul := (hasFDerivAt_const (1 - Complex.I * γ) z).mul hsub
  have hre := Complex.reCLM.hasFDerivAt.comp z hmul
  have h2 : HasFDerivAt (quadrimerIFun γ) _ z :=
    ((hasFDerivAt_const (2 : ℝ) z).mul hre).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [h2.fderiv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    smul_apply, smul_eq_mul, smul_zero, add_zero, Pi.sub_apply, Pi.mul_apply, p, pc,
    ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Complex.star_def]
  congr 2
  ring

/-- Conserved quartic integral
`I = (1 - i γ)(u₁ u₂^* u₃ u₄^* - u₂ u₄^* - u₁ u₃^*) + c.c.` of the quadrimer `\eqref{4AL}`. -/
noncomputable def quadrimerI (γ : ℝ) : C^∞⟮𝓘(ℝ, Fin 4 → ℂ), Fin 4 → ℂ; ℝ⟯ :=
  ⟨quadrimerIFun γ, (contDiff_quadrimerIFun γ).contMDiff⟩

/-- Definitional formula for `quadrimerI`. -/
theorem quadrimerI_def (γ : ℝ) :
    ⇑(quadrimerI γ) = fun z : Fin 4 → ℂ ↦
      2 * ((1 - Complex.I * γ) *
        (z 0 * star (z 1) * z 2 * star (z 3) - z 1 * star (z 3) - z 0 * star (z 2))).re := by
  ext z; simp [quadrimerI, quadrimerIFun]

@[simp]
theorem quadrimerI_apply (γ : ℝ) (z : Fin 4 → ℂ) :
    quadrimerI γ z =
      2 * ((1 - Complex.I * γ) *
        (z 0 * star (z 1) * z 2 * star (z 3) - z 1 * star (z 3) - z 0 * star (z 2))).re := by
  simp [quadrimerI, quadrimerIFun]

/-- Algebraic equivalence of `quadrimerI γ z` with the complex-conjugate sum `w + star w`. -/
theorem quadrimerI_eq_add_star (γ : ℝ) (z : Fin 4 → ℂ) :
    ((quadrimerI γ z : ℝ) : ℂ) =
      (1 - Complex.I * γ) *
          (z 0 * star (z 1) * z 2 * star (z 3) - z 1 * star (z 3) - z 0 * star (z 2)) +
        star ((1 - Complex.I * γ) *
          (z 0 * star (z 1) * z 2 * star (z 3) - z 1 * star (z 3) - z 0 * star (z 2))) := by
  rw [quadrimerI_apply, Complex.star_def, Complex.add_conj]

private lemma fderiv_quadrimerH_apply (γ : ℝ) (z δ : Fin 4 → ℂ) :
    fderiv ℝ (quadrimerH γ) z δ =
      2 * ((1 + Complex.I * γ) * (star (z 0) * δ 1 + star (δ 0) * z 1 +
        star (z 1) * δ 2 + star (δ 1) * z 2 +
        star (z 2) * δ 3 + star (δ 2) * z 3 +
        (δ 3 * star (z 0) + z 3 * star (δ 0)))).re := by
  change fderiv ℝ (quadrimerQuadFun (1 + Complex.I * γ) 1) z δ = _
  rw [fderiv_quadrimerQuadFun_apply]
  simp

private lemma fderiv_quadrimerM_apply (γ : ℝ) (z δ : Fin 4 → ℂ) :
    fderiv ℝ (quadrimerM γ) z δ =
      2 * ((γ - Complex.I) * (star (z 0) * δ 1 + star (δ 0) * z 1 +
        star (z 1) * δ 2 + star (δ 1) * z 2 +
        star (z 2) * δ 3 + star (δ 2) * z 3 -
        (δ 3 * star (z 0) + z 3 * star (δ 0)))).re := by
  change fderiv ℝ (quadrimerQuadFun (γ - Complex.I) (-1)) z δ = _
  rw [fderiv_quadrimerQuadFun_apply]
  simp [sub_eq_add_neg]

private lemma fderiv_quadrimerI_apply (γ : ℝ) (z δ : Fin 4 → ℂ) :
    fderiv ℝ (quadrimerI γ) z δ =
      2 * ((1 - Complex.I * γ) *
        (δ 0 * star (z 1) * z 2 * star (z 3) +
          z 0 * star (δ 1) * z 2 * star (z 3) +
          z 0 * star (z 1) * δ 2 * star (z 3) +
          z 0 * star (z 1) * z 2 * star (δ 3) -
          (δ 1 * star (z 3) + z 1 * star (δ 3)) -
          (δ 0 * star (z 2) + z 0 * star (δ 2)))).re :=
  fderiv_quadrimerIFun_apply γ z δ

private lemma two_re_mul_one_add_mul_star_one (A B : ℂ) :
    2 * (A * (1 : ℂ) + B * star (1 : ℂ)).re = 2 * (star A + B).re := by
  simp

private lemma two_re_mul_I_add_mul_star_I (A B : ℂ) :
    2 * (A * Complex.I + B * star Complex.I).re = 2 * (star A + B).im := by
  simp

private noncomputable def quadrimerQuadFunGrad (c σ : ℂ) (z : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![c * (z 1 + σ * z 3),
    star c * z 0 + c * z 2,
    star c * z 1 + c * z 3,
    star c * (star σ * z 0 + z 2)]

private lemma fderiv_quadrimerQuadFun_single_one (c σ : ℂ) (z : Fin 4 → ℂ) (k : Fin 4) :
    fderiv ℝ (quadrimerQuadFun c σ) z (Pi.single k (1 : ℂ)) =
      2 * (quadrimerQuadFunGrad c σ z k).re := by
  fin_cases k
  · rw [fderiv_quadrimerQuadFun_apply]
    refine Eq.trans ?_ ((two_re_mul_one_add_mul_star_one 0 (c * (z 1 + σ * z 3))).trans ?_)
    · congr 2; rw [← sub_eq_zero]; simp
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerQuadFunGrad]
  · rw [fderiv_quadrimerQuadFun_apply]
    refine Eq.trans ?_
      ((two_re_mul_one_add_mul_star_one (c * star (z 0)) (c * z 2)).trans ?_)
    · congr 2; rw [← sub_eq_zero]; simp; ring
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerQuadFunGrad]
  · rw [fderiv_quadrimerQuadFun_apply]
    refine Eq.trans ?_
      ((two_re_mul_one_add_mul_star_one (c * star (z 1)) (c * z 3)).trans ?_)
    · congr 2; rw [← sub_eq_zero]; simp; ring
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerQuadFunGrad]
  · rw [fderiv_quadrimerQuadFun_apply]
    refine Eq.trans ?_
      ((two_re_mul_one_add_mul_star_one (c * (σ * star (z 0) + star (z 2))) 0).trans ?_)
    · congr 2; rw [← sub_eq_zero]; simp; ring
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerQuadFunGrad]

private lemma fderiv_quadrimerQuadFun_single_I (c σ : ℂ) (z : Fin 4 → ℂ) (k : Fin 4) :
    fderiv ℝ (quadrimerQuadFun c σ) z (Pi.single k Complex.I) =
      2 * (quadrimerQuadFunGrad c σ z k).im := by
  fin_cases k
  · rw [fderiv_quadrimerQuadFun_apply]
    refine Eq.trans ?_ ((two_re_mul_I_add_mul_star_I 0 (c * (z 1 + σ * z 3))).trans ?_)
    · congr 2; rw [← sub_eq_zero]; simp; ring
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerQuadFunGrad]
  · rw [fderiv_quadrimerQuadFun_apply]
    refine Eq.trans ?_ ((two_re_mul_I_add_mul_star_I (c * star (z 0)) (c * z 2)).trans ?_)
    · congr 2; rw [← sub_eq_zero]; simp; ring
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerQuadFunGrad]
  · rw [fderiv_quadrimerQuadFun_apply]
    refine Eq.trans ?_ ((two_re_mul_I_add_mul_star_I (c * star (z 1)) (c * z 3)).trans ?_)
    · congr 2; rw [← sub_eq_zero]; simp; ring
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerQuadFunGrad]
  · rw [fderiv_quadrimerQuadFun_apply]
    refine Eq.trans ?_
      ((two_re_mul_I_add_mul_star_I (c * (σ * star (z 0) + star (z 2))) 0).trans ?_)
    · congr 2; rw [← sub_eq_zero]; simp; ring
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerQuadFunGrad]

private lemma fderiv_quadrimerH_single_one (γ : ℝ) (z : Fin 4 → ℂ) (k : Fin 4) :
    fderiv ℝ (quadrimerH γ) z (Pi.single k (1 : ℂ)) =
      2 * (quadrimerQuadFunGrad (1 + Complex.I * γ) 1 z k).re := by
  change fderiv ℝ (quadrimerQuadFun (1 + Complex.I * γ) 1) z (Pi.single k (1 : ℂ)) = _
  exact fderiv_quadrimerQuadFun_single_one (1 + Complex.I * γ) 1 z k

private lemma fderiv_quadrimerH_single_I (γ : ℝ) (z : Fin 4 → ℂ) (k : Fin 4) :
    fderiv ℝ (quadrimerH γ) z (Pi.single k Complex.I) =
      2 * (quadrimerQuadFunGrad (1 + Complex.I * γ) 1 z k).im := by
  change fderiv ℝ (quadrimerQuadFun (1 + Complex.I * γ) 1) z (Pi.single k Complex.I) = _
  exact fderiv_quadrimerQuadFun_single_I (1 + Complex.I * γ) 1 z k

private lemma fderiv_quadrimerM_single_one (γ : ℝ) (z : Fin 4 → ℂ) (k : Fin 4) :
    fderiv ℝ (quadrimerM γ) z (Pi.single k (1 : ℂ)) =
      2 * (quadrimerQuadFunGrad (γ - Complex.I) (-1) z k).re := by
  change fderiv ℝ (quadrimerQuadFun (γ - Complex.I) (-1)) z (Pi.single k (1 : ℂ)) = _
  exact fderiv_quadrimerQuadFun_single_one (γ - Complex.I) (-1) z k

private lemma fderiv_quadrimerM_single_I (γ : ℝ) (z : Fin 4 → ℂ) (k : Fin 4) :
    fderiv ℝ (quadrimerM γ) z (Pi.single k Complex.I) =
      2 * (quadrimerQuadFunGrad (γ - Complex.I) (-1) z k).im := by
  change fderiv ℝ (quadrimerQuadFun (γ - Complex.I) (-1)) z (Pi.single k Complex.I) = _
  exact fderiv_quadrimerQuadFun_single_I (γ - Complex.I) (-1) z k

private noncomputable def quadrimerIGrad (γ : ℝ) (z : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![(1 + Complex.I * γ) * (z 1 * star (z 2) * z 3 - z 2),
    -(1 + Complex.I * γ) * z 3 + (1 - Complex.I * γ) * z 0 * z 2 * star (z 3),
    (1 + Complex.I * γ) * star (z 0) * z 1 * z 3 - (1 - Complex.I * γ) * z 0,
    (1 - Complex.I * γ) * (z 0 * star (z 1) * z 2 - z 1)]

private lemma fderiv_quadrimerI_single_one (γ : ℝ) (z : Fin 4 → ℂ) (k : Fin 4) :
    fderiv ℝ (quadrimerI γ) z (Pi.single k (1 : ℂ)) = 2 * (quadrimerIGrad γ z k).re := by
  fin_cases k
  · rw [fderiv_quadrimerI_apply]
    refine Eq.trans ?_
      ((two_re_mul_one_add_mul_star_one
        ((1 - Complex.I * γ) * (star (z 1) * z 2 * star (z 3) - star (z 2))) 0).trans ?_)
    · congr 2; simp
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerIGrad]
  · rw [fderiv_quadrimerI_apply]
    refine Eq.trans ?_
      ((two_re_mul_one_add_mul_star_one
        (-(1 - Complex.I * γ) * star (z 3))
        ((1 - Complex.I * γ) * z 0 * z 2 * star (z 3))).trans ?_)
    · congr 2; simp; ring
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerIGrad]; ring
  · rw [fderiv_quadrimerI_apply]
    refine Eq.trans ?_
      ((two_re_mul_one_add_mul_star_one
        ((1 - Complex.I * γ) * z 0 * star (z 1) * star (z 3))
        (-(1 - Complex.I * γ) * z 0)).trans ?_)
    · congr 2; simp; ring
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerIGrad]; ring
  · rw [fderiv_quadrimerI_apply]
    refine Eq.trans ?_
      ((two_re_mul_one_add_mul_star_one
        0 ((1 - Complex.I * γ) * (z 0 * star (z 1) * z 2 - z 1))).trans ?_)
    · congr 2; simp
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerIGrad]

private lemma fderiv_quadrimerI_single_I (γ : ℝ) (z : Fin 4 → ℂ) (k : Fin 4) :
    fderiv ℝ (quadrimerI γ) z (Pi.single k Complex.I) = 2 * (quadrimerIGrad γ z k).im := by
  fin_cases k
  · rw [fderiv_quadrimerI_apply]
    refine Eq.trans ?_
      ((two_re_mul_I_add_mul_star_I
        ((1 - Complex.I * γ) * (star (z 1) * z 2 * star (z 3) - star (z 2))) 0).trans ?_)
    · congr 2; simp; ring
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerIGrad]
  · rw [fderiv_quadrimerI_apply]
    refine Eq.trans ?_
      ((two_re_mul_I_add_mul_star_I
        (-(1 - Complex.I * γ) * star (z 3))
        ((1 - Complex.I * γ) * z 0 * z 2 * star (z 3))).trans ?_)
    · congr 2; simp; ring
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerIGrad]; ring
  · rw [fderiv_quadrimerI_apply]
    refine Eq.trans ?_
      ((two_re_mul_I_add_mul_star_I
        ((1 - Complex.I * γ) * z 0 * star (z 1) * star (z 3))
        (-(1 - Complex.I * γ) * z 0)).trans ?_)
    · congr 2; simp; ring
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerIGrad]; ring
  · rw [fderiv_quadrimerI_apply]
    refine Eq.trans ?_
      ((two_re_mul_I_add_mul_star_I
        0 ((1 - Complex.I * γ) * (z 0 * star (z 1) * z 2 - z 1))).trans ?_)
    · congr 2; simp; ring
    · congr 2; rw [← sub_eq_zero]; simp [quadrimerIGrad]

private lemma gikBracket_eq_zero_of_complexGrads
    {F G : C^∞⟮𝓘(ℝ, Fin 4 → ℂ), Fin 4 → ℂ; ℝ⟯} {U V : (Fin 4 → ℂ) → Fin 4 → ℂ}
    (hF1 : ∀ z k, fderiv ℝ F z (Pi.single k (1 : ℂ)) = 2 * (U z k).re)
    (hFI : ∀ z k, fderiv ℝ F z (Pi.single k Complex.I) = 2 * (U z k).im)
    (hG1 : ∀ z k, fderiv ℝ G z (Pi.single k (1 : ℂ)) = 2 * (V z k).re)
    (hGI : ∀ z k, fderiv ℝ G z (Pi.single k Complex.I) = 2 * (V z k).im)
    (hreal : ∀ z : Fin 4 → ℂ,
      star (∑ k : Fin 4, ((1 : ℂ) + z k * star (z k)) * star (U z k) * V z k) =
        ∑ k : Fin 4, ((1 : ℂ) + z k * star (z k)) * star (U z k) * V z k) :
    gikBracket 4 F G = 0 := by
  ext z
  rw [gikBracket_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  let Z : ℂ := ∑ k : Fin 4, ((1 : ℂ) + z k * star (z k)) * star (U z k) * V z k
  have hZ_im : Z.im = 0 := by
    have him := congrArg Complex.im (hreal z)
    change (star Z).im = Z.im at him
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hterm (k : Fin 4) :
      (1 + Complex.normSq (z k)) *
          (fderiv ℝ F z (Pi.single k (1 : ℂ)) * fderiv ℝ G z (Pi.single k Complex.I) -
            fderiv ℝ F z (Pi.single k Complex.I) * fderiv ℝ G z (Pi.single k (1 : ℂ))) =
        4 * (((1 : ℂ) + z k * star (z k)) * star (U z k) * V z k).im := by
    rw [hF1 z k, hFI z k, hG1 z k, hGI z k]
    have hnorm : ((1 + Complex.normSq (z k) : ℝ) : ℂ) = 1 + z k * star (z k) := by
      rw [Complex.star_def, Complex.mul_conj]; push_cast; rfl
    have him :
        (((1 : ℂ) + z k * star (z k)) * star (U z k) * V z k).im =
          (1 + Complex.normSq (z k)) * ((U z k).re * (V z k).im - (U z k).im * (V z k).re) := by
      rw [← hnorm, mul_assoc, ← sub_eq_zero]; simp; ring
    rw [him]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Complex.im_sum]
  change -(1 / 2 : ℝ) * (4 * Z.im) = 0
  rw [hZ_im]
  ring

private lemma quadrimerQuadFun_u1Invariant (c σ : ℂ) (s : ℝ) (z : Fin 4 → ℂ) :
    quadrimerQuadFun c σ (fun k ↦ Complex.exp ((s : ℂ) * Complex.I) * z k) =
      quadrimerQuadFun c σ z := by
  have hexp :
      star (Complex.exp ((s : ℂ) * Complex.I)) * Complex.exp ((s : ℂ) * Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero
  have hmul (j k : Fin 4) :
      star (Complex.exp ((s : ℂ) * Complex.I) * z j) *
          (Complex.exp ((s : ℂ) * Complex.I) * z k) =
        star (z j) * z k := by
    rw [star_mul]
    calc star (z j) * star (Complex.exp ((s : ℂ) * Complex.I)) *
          (Complex.exp ((s : ℂ) * Complex.I) * z k)
        = (star (Complex.exp ((s : ℂ) * Complex.I)) * Complex.exp ((s : ℂ) * Complex.I)) *
            (star (z j) * z k) := by ring
      _ = star (z j) * z k := by rw [hexp, one_mul]
  have hmul' : (Complex.exp ((s : ℂ) * Complex.I) * z 3) *
      star (Complex.exp ((s : ℂ) * Complex.I) * z 0) = z 3 * star (z 0) := by
    rw [mul_comm (Complex.exp ((s : ℂ) * Complex.I) * z 3), hmul 0 3, mul_comm]
  simp only [quadrimerQuadFun, hmul 0 1, hmul 1 2, hmul 2 3, hmul']

private lemma quadrimerI_u1Invariant (γ : ℝ) (s : ℝ) (z : Fin 4 → ℂ) :
    quadrimerI γ (fun k ↦ Complex.exp ((s : ℂ) * Complex.I) * z k) = quadrimerI γ z := by
  have hexp :
      Complex.exp ((s : ℂ) * Complex.I) * star (Complex.exp ((s : ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero
  have hpair (j k : Fin 4) :
      (Complex.exp ((s : ℂ) * Complex.I) * z j) *
          star (Complex.exp ((s : ℂ) * Complex.I) * z k) =
        z j * star (z k) := by
    rw [star_mul]
    calc (Complex.exp ((s : ℂ) * Complex.I) * z j) *
          (star (z k) * star (Complex.exp ((s : ℂ) * Complex.I)))
        = (Complex.exp ((s : ℂ) * Complex.I) * star (Complex.exp ((s : ℂ) * Complex.I))) *
            (z j * star (z k)) := by ring
      _ = z j * star (z k) := by rw [hexp, one_mul]
  have hquartic :
      (Complex.exp ((s : ℂ) * Complex.I) * z 0) *
          star (Complex.exp ((s : ℂ) * Complex.I) * z 1) *
          (Complex.exp ((s : ℂ) * Complex.I) * z 2) *
          star (Complex.exp ((s : ℂ) * Complex.I) * z 3) =
        z 0 * star (z 1) * z 2 * star (z 3) := by
    calc (Complex.exp ((s : ℂ) * Complex.I) * z 0) *
          star (Complex.exp ((s : ℂ) * Complex.I) * z 1) *
          (Complex.exp ((s : ℂ) * Complex.I) * z 2) *
          star (Complex.exp ((s : ℂ) * Complex.I) * z 3)
        = ((Complex.exp ((s : ℂ) * Complex.I) * z 0) *
            star (Complex.exp ((s : ℂ) * Complex.I) * z 1)) *
          ((Complex.exp ((s : ℂ) * Complex.I) * z 2) *
            star (Complex.exp ((s : ℂ) * Complex.I) * z 3)) := by ring
      _ = (z 0 * star (z 1)) * (z 2 * star (z 3)) := by rw [hpair 0 1, hpair 2 3]
      _ = z 0 * star (z 1) * z 2 * star (z 3) := by ring
  simp only [quadrimerI_apply, hquartic, hpair 1 3, hpair 0 2]

/-- **Canonical GIK Hamiltonian representation of `\eqref{4AL}`**: the GIK Hamiltonian vector
field of `quadrimerH γ` equals `quadrimerVF γ`. -/
theorem hamiltonianVectorField_quadrimerH (γ : ℝ) (z : Fin 4 → ℂ) :
    (isPoissonBracket_gikBracket 4).hamiltonianVectorField (quadrimerH γ) z =
      quadrimerVF γ z := by
  funext k
  rw [hamiltonianVectorField_gikBracket, fderiv_quadrimerH_single_I, fderiv_quadrimerH_single_one]
  fin_cases k <;>
    · refine Complex.ext ?_ ?_ <;>
        · simp [quadrimerQuadFunGrad, quadrimerVF_apply, Complex.normSq_apply]
          ring

/-- Complex GIK bracket form of Hamilton's equations:
`{H, u_k}_ℂ(z) = quadrimerVF γ z k`. -/
theorem gikBracketC_quadrimerH_coord (γ : ℝ) (k : Fin 4) (z : Fin 4 → ℂ) :
    gikBracketC 4 (ofRealSmooth (quadrimerH γ)) (smoothCoordC 4 k) z = quadrimerVF γ z k := by
  rw [gikBracketC_def, weightedPlanarBracketC_ofReal_coord,
    hamiltonianVectorField_weightedPlanarBracket, weightedPlanarVF_def]
  have h := congrFun (hamiltonianVectorField_quadrimerH γ z) k
  rw [hamiltonianVectorField_gikBracket] at h
  simpa only [gikWeights_apply] using h

/-- `quadrimerH γ` and `quadrimerM γ` Poisson-commute under `gikBracket 4`. -/
theorem gikBracket_quadrimerH_quadrimerM (γ : ℝ) :
    gikBracket 4 (quadrimerH γ) (quadrimerM γ) = 0 := by
  refine gikBracket_eq_zero_of_complexGrads (fderiv_quadrimerH_single_one γ)
    (fderiv_quadrimerH_single_I γ) (fderiv_quadrimerM_single_one γ)
    (fderiv_quadrimerM_single_I γ) fun z ↦ ?_
  rw [← sub_eq_zero]
  simp [Fin.sum_univ_four, quadrimerQuadFunGrad]
  ring_nf
  simp [Complex.I_sq]

/-- `quadrimerH γ` and `quadrimerPi` Poisson-commute under `gikBracket 4`. -/
theorem gikBracket_quadrimerH_quadrimerPi (γ : ℝ) :
    gikBracket 4 (quadrimerH γ) quadrimerPi = 0 := by
  rw [quadrimerPi]
  exact gikBracket_eq_zero_of_u1Invariant_gikProduct fun s z ↦
    quadrimerQuadFun_u1Invariant (1 + Complex.I * γ) 1 s z

/-- `quadrimerM γ` and `quadrimerPi` Poisson-commute under `gikBracket 4`. -/
theorem gikBracket_quadrimerM_quadrimerPi (γ : ℝ) :
    gikBracket 4 (quadrimerM γ) quadrimerPi = 0 := by
  rw [quadrimerPi]
  exact gikBracket_eq_zero_of_u1Invariant_gikProduct fun s z ↦
    quadrimerQuadFun_u1Invariant (γ - Complex.I) (-1) s z

/-- `quadrimerI γ` and `quadrimerPi` Poisson-commute under `gikBracket 4`. -/
theorem gikBracket_quadrimerI_quadrimerPi (γ : ℝ) :
    gikBracket 4 (quadrimerI γ) quadrimerPi = 0 := by
  rw [quadrimerPi]
  exact gikBracket_eq_zero_of_u1Invariant_gikProduct fun s z ↦
    quadrimerI_u1Invariant γ s z

/-- `quadrimerH γ` and `quadrimerI γ` Poisson-commute under `gikBracket 4`. -/
theorem gikBracket_quadrimerH_quadrimerI (γ : ℝ) :
    gikBracket 4 (quadrimerH γ) (quadrimerI γ) = 0 := by
  refine gikBracket_eq_zero_of_complexGrads (fderiv_quadrimerH_single_one γ)
    (fderiv_quadrimerH_single_I γ) (fderiv_quadrimerI_single_one γ)
    (fderiv_quadrimerI_single_I γ) fun z ↦ ?_
  rw [← sub_eq_zero]
  simp [Fin.sum_univ_four, quadrimerQuadFunGrad, quadrimerIGrad]
  ring_nf

/-- `quadrimerM γ` and `quadrimerI γ` Poisson-commute under `gikBracket 4`. -/
theorem gikBracket_quadrimerM_quadrimerI (γ : ℝ) :
    gikBracket 4 (quadrimerM γ) (quadrimerI γ) = 0 := by
  refine gikBracket_eq_zero_of_complexGrads (fderiv_quadrimerM_single_one γ)
    (fderiv_quadrimerM_single_I γ) (fderiv_quadrimerI_single_one γ)
    (fderiv_quadrimerI_single_I γ) fun z ↦ ?_
  rw [← sub_eq_zero]
  simp [Fin.sum_univ_four, quadrimerQuadFunGrad, quadrimerIGrad]
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma fderiv_quadrimerPi_apply (z δ : Fin 4 → ℂ) :
    fderiv ℝ (quadrimerPi : (Fin 4 → ℂ) → ℝ) z δ =
      2 * ((z 0).re * (δ 0).re + (z 0).im * (δ 0).im) *
          (1 + Complex.normSq (z 1)) * (1 + Complex.normSq (z 2)) * (1 + Complex.normSq (z 3)) +
        2 * ((z 1).re * (δ 1).re + (z 1).im * (δ 1).im) *
          (1 + Complex.normSq (z 0)) * (1 + Complex.normSq (z 2)) * (1 + Complex.normSq (z 3)) +
        2 * ((z 2).re * (δ 2).re + (z 2).im * (δ 2).im) *
          (1 + Complex.normSq (z 0)) * (1 + Complex.normSq (z 1)) * (1 + Complex.normSq (z 3)) +
        2 * ((z 3).re * (δ 3).re + (z 3).im * (δ 3).im) *
          (1 + Complex.normSq (z 0)) * (1 + Complex.normSq (z 1)) *
          (1 + Complex.normSq (z 2)) := by
  let p (j : Fin 4) : (Fin 4 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) j
  let rCLM (j : Fin 4) : (Fin 4 → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (p j)
  let iCLM (j : Fin 4) : (Fin 4 → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (p j)
  have hsite (j : Fin 4) :
      HasFDerivAt (fun v : Fin 4 → ℂ ↦ 1 + Complex.normSq (v j))
        ((2 * (z j).re) • rCLM j + (2 * (z j).im) • iCLM j) z := by
    have h1 := (((rCLM j).hasFDerivAt (x := z)).mul ((rCLM j).hasFDerivAt (x := z))).add
      (((iCLM j).hasFDerivAt (x := z)).mul ((iCLM j).hasFDerivAt (x := z)))
    have h2 := (hasFDerivAt_const (1 : ℝ) z).add h1
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ ?_) |>.congr_fderiv ?_
    · simp [Complex.normSq_apply, rCLM, iCLM, p]
    · ext v
      simp [rCLM, iCLM, p]
      ring
  have hprod := (((hsite 0).mul (hsite 1)).mul (hsite 2)).mul (hsite 3)
  have hpi : HasFDerivAt (quadrimerPi : (Fin 4 → ℂ) → ℝ) _ z :=
    hprod.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by
        simp only [Pi.mul_apply]
        exact quadrimerPi_eq_mul v)
  rw [hpi.fderiv]
  simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul, rCLM, iCLM, p,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    ContinuousLinearMap.proj_apply]
  ring

/-- **Functional independence of `(H, M, Π, I)`**: at `z₀ = ![1, 0, 2 * Complex.I, 0]`, the
differentials of `quadrimerH γ`, `quadrimerM γ`, `quadrimerPi`, and `quadrimerI γ` are
`ℝ`-linearly independent for every `γ : ℝ` (the Jacobian on
`(Pi.single 0 1, Pi.single 0 Complex.I, Pi.single 1 1, Pi.single 1 Complex.I)` is block
triangular with block determinants `-40` and `-12 * (1 + γ ^ 2)`). -/
theorem quadrimer_integrals_linearIndependent (γ : ℝ) :
    let z₀ : Fin 4 → ℂ := ![1, 0, 2 * Complex.I, 0]
    LinearIndependent ℝ
      ![fderiv ℝ (quadrimerH γ) z₀, fderiv ℝ (quadrimerM γ) z₀,
        fderiv ℝ quadrimerPi z₀, fderiv ℝ (quadrimerI γ) z₀] := by
  intro z₀
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have eval (δ : Fin 4 → ℂ) :
      c 0 * fderiv ℝ (quadrimerH γ) z₀ δ + c 1 * fderiv ℝ (quadrimerM γ) z₀ δ +
        c 2 * fderiv ℝ quadrimerPi z₀ δ + c 3 * fderiv ℝ (quadrimerI γ) z₀ δ = 0 := by
    have hδ := DFunLike.congr_fun hc δ
    simpa [Fin.sum_univ_four] using hδ
  have h0r := eval (Pi.single 0 (1 : ℂ))
  have h0i := eval (Pi.single 0 Complex.I)
  have h1r := eval (Pi.single 1 (1 : ℂ))
  have h1i := eval (Pi.single 1 Complex.I)
  simp only [fderiv_quadrimerH_apply, fderiv_quadrimerM_apply, fderiv_quadrimerPi_apply,
    fderiv_quadrimerI_apply, z₀, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.star_def, Complex.normSq_apply] at h0r h0i h1r h1i
  norm_num at h0r h0i h1r h1i
  have hc3 : c 3 = 0 := by linarith
  have hc2 : c 2 = 0 := by rw [hc3] at h0r; linarith
  have hfac : c 0 * (12 + 12 * γ ^ 2) = 0 := by
    linear_combination -(4 * γ + 2) * h1r + (2 * γ + 4) * h1i
  have hpos : 0 < 12 + 12 * γ ^ 2 := by positivity
  have hc0 : c 0 = 0 := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
  have hc1 : c 1 = 0 := by rw [hc0] at h1r h1i; linarith
  intro i
  fin_cases i <;> assumption

end GIKHamiltonian

/-! ### 4. Power Bound, Trajectory Confinement, and Global Well-Posedness of `\eqref{4AL}` -/

section GlobalQuadrimer

/-- Total optical power `P = |u₁|² + |u₂|² + |u₃|² + |u₄|²` carried by a quadrimer state
`z : Fin 4 → ℂ`. -/
noncomputable def quadrimerPower (z : Fin 4 → ℂ) : ℝ := ∑ k : Fin 4, Complex.normSq (z k)

/-- Definitional formula for `quadrimerPower`. -/
theorem quadrimerPower_def :
    quadrimerPower = fun z : Fin 4 → ℂ ↦ ∑ k : Fin 4, Complex.normSq (z k) := by rfl

@[simp]
theorem quadrimerPower_apply (z : Fin 4 → ℂ) :
    quadrimerPower z = ∑ k : Fin 4, Complex.normSq (z k) := by rfl

theorem quadrimerPower_nonneg (z : Fin 4 → ℂ) : 0 ≤ quadrimerPower z :=
  Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg (z k)

/-- **Power bound**: the total optical power `quadrimerPower z` is bounded above by
`quadrimerPi z - 1`. -/
theorem quadrimerPower_le_quadrimerPi_sub_one (z : Fin 4 → ℂ) :
    quadrimerPower z ≤ quadrimerPi z - 1 := by
  rw [quadrimerPower_apply, Fin.sum_univ_four, quadrimerPi_eq_mul]
  have h0 : 0 ≤ Complex.normSq (z 0) := Complex.normSq_nonneg _
  have h1 : 0 ≤ Complex.normSq (z 1) := Complex.normSq_nonneg _
  have h2 : 0 ≤ Complex.normSq (z 2) := Complex.normSq_nonneg _
  have h3 : 0 ≤ Complex.normSq (z 3) := Complex.normSq_nonneg _
  have hrem : 0 ≤
      Complex.normSq (z 0) * Complex.normSq (z 1) +
      Complex.normSq (z 0) * Complex.normSq (z 2) +
      Complex.normSq (z 0) * Complex.normSq (z 3) +
      Complex.normSq (z 1) * Complex.normSq (z 2) +
      Complex.normSq (z 1) * Complex.normSq (z 3) +
      Complex.normSq (z 2) * Complex.normSq (z 3) +
      Complex.normSq (z 0) * Complex.normSq (z 1) * Complex.normSq (z 2) +
      Complex.normSq (z 0) * Complex.normSq (z 1) * Complex.normSq (z 3) +
      Complex.normSq (z 0) * Complex.normSq (z 2) * Complex.normSq (z 3) +
      Complex.normSq (z 1) * Complex.normSq (z 2) * Complex.normSq (z 3) +
      Complex.normSq (z 0) * Complex.normSq (z 1) * Complex.normSq (z 2) *
        Complex.normSq (z 3) := by positivity
  linarith

private lemma contDiff_normSq : ContDiff ℝ ∞ Complex.normSq := by
  have h : (Complex.normSq : ℂ → ℝ) = fun z ↦
      Complex.reCLM z * Complex.reCLM z + Complex.imCLM z * Complex.imCLM z := by
    ext z; simp [Complex.normSq_apply]
  rw [h]
  fun_prop

private lemma continuous_quadrimerPower : Continuous quadrimerPower := by
  rw [quadrimerPower_def]
  simp_rw [Fin.sum_univ_four]
  exact (((contDiff_normSq.continuous.comp (continuous_apply 0)).add
    (contDiff_normSq.continuous.comp (continuous_apply 1))).add
    (contDiff_normSq.continuous.comp (continuous_apply 2))).add
    (contDiff_normSq.continuous.comp (continuous_apply 3))

private lemma isCompact_quadrimerPower_sublevel (B : ℝ) :
    IsCompact {z : Fin 4 → ℂ | quadrimerPower z ≤ B} := by
  have hclosed : IsClosed {z : Fin 4 → ℂ | quadrimerPower z ≤ B} :=
    isClosed_Iic.preimage continuous_quadrimerPower
  have hsub : {z : Fin 4 → ℂ | quadrimerPower z ≤ B} ⊆
      Metric.closedBall (0 : Fin 4 → ℂ) (Real.sqrt (max B 0)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro k
    have hsq : ‖z k‖ ^ 2 ≤ max B 0 := by
      calc ‖z k‖ ^ 2 = Complex.normSq (z k) := by rw [Complex.normSq_eq_norm_sq]
        _ ≤ quadrimerPower z := by
          rw [quadrimerPower_apply]
          exact Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (z j)) (Finset.mem_univ k)
        _ ≤ B := hz
        _ ≤ max B 0 := le_max_left _ _
    exact Real.le_sqrt_of_sq_le hsq
  exact (isCompact_closedBall (0 : Fin 4 → ℂ) _).of_isClosed_subset hclosed hsub

private lemma contDiff_quadrimerVF (γ : ℝ) : ContDiff ℝ ∞ (quadrimerVF γ) := by
  let p (j : Fin 4) : (Fin 4 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) j
  have hp (j : Fin 4) : ContDiff ℝ ∞ (fun z : Fin 4 → ℂ ↦ z j) := (p j).contDiff
  have hweight (j : Fin 4) :
      ContDiff ℝ ∞ (fun z : Fin 4 → ℂ ↦ (1 : ℂ) + (Complex.normSq (z j) : ℂ)) :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.comp (contDiff_normSq.comp (hp j)))
  rw [contDiff_pi]
  intro k
  fin_cases k
  · exact contDiff_const.mul
      (((hweight 0).mul ((hp 1).add (hp 3))).mul contDiff_const)
  · exact contDiff_const.mul
      ((hweight 1).mul (((hp 2).add (hp 0)).add (contDiff_const.mul ((hp 2).sub (hp 0)))))
  · exact contDiff_const.mul
      ((hweight 2).mul (((hp 3).add (hp 1)).add (contDiff_const.mul ((hp 3).sub (hp 1)))))
  · exact contDiff_const.mul
      (((hweight 3).mul ((hp 0).add (hp 2))).mul contDiff_const)

private lemma existsUnique_global_of_compactTrapping
    {v : (Fin 4 → ℂ) → (Fin 4 → ℂ)} (hv : ContDiff ℝ 1 v)
    {K : Set (Fin 4 → ℂ)} (hK : IsCompact K) {z₀ : Fin 4 → ℂ}
    (htrap_fwd : ∀ (T : ℝ) (γ : ℝ → (Fin 4 → ℂ)), 0 < T → γ 0 = z₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt γ (v (γ t)) (Ici 0) t) → ∀ t ∈ Ico 0 T, γ t ∈ K)
    (htrap_bwd : ∀ (T : ℝ) (γ : ℝ → (Fin 4 → ℂ)), 0 < T → γ 0 = z₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt γ (-v (γ t)) (Ici 0) t) → ∀ t ∈ Ico 0 T, γ t ∈ K) :
    ∃ z : ℝ → (Fin 4 → ℂ),
      z 0 = z₀ ∧
      IsIntegralCurve z (fun _ ↦ v) ∧
      ∀ w : ℝ → (Fin 4 → ℂ), w 0 = z₀ → IsIntegralCurve w (fun _ ↦ v) → w = z := by
  obtain ⟨zpos, hzpos0, hzpos, hzpos_uniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping (U := univ) isOpen_univ hv.contDiffOn
      (mem_univ z₀) hK (subset_univ K)
      (fun T γ hT h0 hγ t ht ↦ htrap_fwd T γ hT h0 (fun s hs ↦ (hγ s hs).2) t ht)
  obtain ⟨zneg, hzneg0, hzneg, hzneg_uniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping (U := univ) isOpen_univ hv.neg.contDiffOn
      (mem_univ z₀) hK (subset_univ K)
      (fun T γ hT h0 hγ t ht ↦ htrap_bwd T γ hT h0 (fun s hs ↦ (hγ s hs).2) t ht)
  let z : ℝ → (Fin 4 → ℂ) := fun t ↦ if 0 ≤ t then zpos t else zneg (-t)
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
  · let wneg : ℝ → (Fin 4 → ℂ) := fun s ↦ w (-s)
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

private lemma quadrimerPi_eq_of_isIntegralCurveOn_neg (γ : ℝ) {δ : ℝ → (Fin 4 → ℂ)} {T : ℝ}
    (hδ : ∀ s ∈ Ico 0 T, HasDerivWithinAt δ (-quadrimerVF γ (δ s)) (Ici 0) s)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    quadrimerPi (δ t) = quadrimerPi (δ 0) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rfl
  · let η : ℝ → (Fin 4 → ℂ) := fun r ↦ δ (-r)
    have hη : ∀ r ∈ Icc (-t) 0,
        HasDerivWithinAt η
          ((isPoissonBracket_weightedPlanarBracket (gikWeights 4)
            (contDiff_gikWeights 4)).hamiltonianVectorField (quadrimerH γ) (η r))
          (Icc (-t) 0) r := by
      intro r hr
      have hvf : (isPoissonBracket_weightedPlanarBracket (gikWeights 4)
          (contDiff_gikWeights 4)).hamiltonianVectorField (quadrimerH γ) (η r) =
          quadrimerVF γ (η r) := by
        simpa only [← gikBracket_def] using hamiltonianVectorField_quadrimerH γ (η r)
      rw [hvf]
      have hr' : -r ∈ Ico 0 T := ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩
      have hd := hδ (-r) hr'
      have hc := hd.scomp r ((hasDerivAt_neg r).hasDerivWithinAt (s := Icc (-t) 0))
        (fun s hs ↦ mem_Ici.mpr (neg_nonneg.mpr (mem_Icc.mp hs).2))
      simpa only [η, Function.comp_def, neg_one_smul, neg_neg] using hc
    have hbr :
        weightedPlanarBracket (gikWeights 4) (contDiff_gikWeights 4)
          (quadrimerH γ) quadrimerPi = 0 := by
      rw [← gikBracket_def]
      exact gikBracket_quadrimerH_quadrimerPi γ
    have hcon := conservedOn_of_poissonBracket_eq_zero (gikWeights 4) (contDiff_gikWeights 4)
      isPreconnected_Icc hη hbr ⟨le_rfl, neg_nonpos.mpr ht_pos.le⟩
      ⟨neg_nonpos.mpr ht_pos.le, le_rfl⟩
    simpa only [η, neg_neg, neg_zero] using hcon.symm

/-- **Global existence, uniqueness, conservation, and trajectory confinement for `\eqref{4AL}`**:
for any `γ : ℝ` and initial state `z₀ : Fin 4 → ℂ`, there exists a unique global integral curve
`z : ℝ → (Fin 4 → ℂ)` of `quadrimerVF γ` with `z 0 = z₀`. Along `z`, all four integrals
`quadrimerH γ`, `quadrimerM γ`, `quadrimerPi`, and `quadrimerI γ` are constant, and
`quadrimerPower (z t) ≤ quadrimerPi z₀ - 1` for all `t : ℝ`. -/
theorem existsUnique_global_quadrimer (γ : ℝ) (z₀ : Fin 4 → ℂ) :
    ∃ z : ℝ → (Fin 4 → ℂ),
      z 0 = z₀ ∧
      IsIntegralCurve z (fun _ ↦ quadrimerVF γ) ∧
      (∀ t : ℝ, quadrimerH γ (z t) = quadrimerH γ z₀) ∧
      (∀ t : ℝ, quadrimerM γ (z t) = quadrimerM γ z₀) ∧
      (∀ t : ℝ, quadrimerPi (z t) = quadrimerPi z₀) ∧
      (∀ t : ℝ, quadrimerI γ (z t) = quadrimerI γ z₀) ∧
      (∀ t : ℝ, quadrimerPower (z t) ≤ quadrimerPi z₀ - 1) ∧
      ∀ w : ℝ → (Fin 4 → ℂ), w 0 = z₀ → IsIntegralCurve w (fun _ ↦ quadrimerVF γ) → w = z := by
  let B : ℝ := quadrimerPi z₀ - 1
  let K : Set (Fin 4 → ℂ) := {z | quadrimerPower z ≤ B}
  have hK : IsCompact K := isCompact_quadrimerPower_sublevel B
  have hbrPi :
      weightedPlanarBracket (gikWeights 4) (contDiff_gikWeights 4)
        (quadrimerH γ) quadrimerPi = 0 := by
    rw [← gikBracket_def]
    exact gikBracket_quadrimerH_quadrimerPi γ
  have htrap_fwd : ∀ (T : ℝ) (δ : ℝ → (Fin 4 → ℂ)), 0 < T → δ 0 = z₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (quadrimerVF γ (δ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, δ t ∈ K := by
    intro T δ _ hδ0 hδ t ht
    have hδ' : ∀ s ∈ Ico 0 T,
        HasDerivWithinAt δ
          ((isPoissonBracket_weightedPlanarBracket (gikWeights 4)
            (contDiff_gikWeights 4)).hamiltonianVectorField (quadrimerH γ) (δ s))
          (Ico 0 T) s := fun s hs ↦ by
      have hvf : (isPoissonBracket_weightedPlanarBracket (gikWeights 4)
          (contDiff_gikWeights 4)).hamiltonianVectorField (quadrimerH γ) (δ s) =
          quadrimerVF γ (δ s) := by
        simpa only [← gikBracket_def] using hamiltonianVectorField_quadrimerH γ (δ s)
      rw [hvf]
      exact (hδ s hs).mono Ico_subset_Ici_self
    have hpi : quadrimerPi (δ t) = quadrimerPi (δ 0) :=
      conservedOn_of_poissonBracket_eq_zero (gikWeights 4) (contDiff_gikWeights 4)
        isPreconnected_Ico hδ' hbrPi ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht
    change quadrimerPower (δ t) ≤ B
    calc quadrimerPower (δ t) ≤ quadrimerPi (δ t) - 1 :=
          quadrimerPower_le_quadrimerPi_sub_one (δ t)
      _ = quadrimerPi z₀ - 1 := by rw [hpi, hδ0]
  have htrap_bwd : ∀ (T : ℝ) (δ : ℝ → (Fin 4 → ℂ)), 0 < T → δ 0 = z₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (-quadrimerVF γ (δ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, δ t ∈ K := by
    intro T δ _ hδ0 hδ t ht
    have hpi := quadrimerPi_eq_of_isIntegralCurveOn_neg γ hδ ht
    change quadrimerPower (δ t) ≤ B
    calc quadrimerPower (δ t) ≤ quadrimerPi (δ t) - 1 :=
          quadrimerPower_le_quadrimerPi_sub_one (δ t)
      _ = quadrimerPi z₀ - 1 := by rw [hpi, hδ0]
  obtain ⟨z, hz0, hcurve, huniq⟩ := existsUnique_global_of_compactTrapping
    ((contDiff_quadrimerVF γ).of_le (by simp)) hK htrap_fwd htrap_bwd
  have hHam_curve : ∀ t : ℝ, HasDerivAt z
      ((isPoissonBracket_weightedPlanarBracket (gikWeights 4)
        (contDiff_gikWeights 4)).hamiltonianVectorField (quadrimerH γ) (z t)) t := by
    intro t
    have hvf : (isPoissonBracket_weightedPlanarBracket (gikWeights 4)
        (contDiff_gikWeights 4)).hamiltonianVectorField (quadrimerH γ) (z t) =
        quadrimerVF γ (z t) := by
      simpa only [← gikBracket_def] using hamiltonianVectorField_quadrimerH γ (z t)
    rw [hvf]
    exact hcurve t
  have hH : ∀ t : ℝ, quadrimerH γ (z t) = quadrimerH γ z₀ := fun t ↦ by
    have heq := conserved_of_poissonBracket_eq_zero (gikWeights 4) (contDiff_gikWeights 4)
      hHam_curve
      ((isAlternatingBiderivation_weightedPlanarBracket (gikWeights 4)
        (contDiff_gikWeights 4)).apply_self (quadrimerH γ)) t
    simpa [hz0] using heq
  have hM : ∀ t : ℝ, quadrimerM γ (z t) = quadrimerM γ z₀ := fun t ↦ by
    have hbrM :
        weightedPlanarBracket (gikWeights 4) (contDiff_gikWeights 4)
          (quadrimerH γ) (quadrimerM γ) = 0 := by
      rw [← gikBracket_def]
      exact gikBracket_quadrimerH_quadrimerM γ
    have heq := conserved_of_poissonBracket_eq_zero (gikWeights 4) (contDiff_gikWeights 4)
      hHam_curve hbrM t
    simpa [hz0] using heq
  have hPi : ∀ t : ℝ, quadrimerPi (z t) = quadrimerPi z₀ := fun t ↦ by
    have heq := conserved_of_poissonBracket_eq_zero (gikWeights 4) (contDiff_gikWeights 4)
      hHam_curve hbrPi t
    simpa [hz0] using heq
  have hI : ∀ t : ℝ, quadrimerI γ (z t) = quadrimerI γ z₀ := fun t ↦ by
    have hbrI :
        weightedPlanarBracket (gikWeights 4) (contDiff_gikWeights 4)
          (quadrimerH γ) (quadrimerI γ) = 0 := by
      rw [← gikBracket_def]
      exact gikBracket_quadrimerH_quadrimerI γ
    have heq := conserved_of_poissonBracket_eq_zero (gikWeights 4) (contDiff_gikWeights 4)
      hHam_curve hbrI t
    simpa [hz0] using heq
  have hP : ∀ t : ℝ, quadrimerPower (z t) ≤ quadrimerPi z₀ - 1 := fun t ↦ by
    calc quadrimerPower (z t) ≤ quadrimerPi (z t) - 1 :=
          quadrimerPower_le_quadrimerPi_sub_one (z t)
      _ = quadrimerPi z₀ - 1 := by rw [hPi t]
  exact ⟨z, hz0, hcurve, hH, hM, hPi, hI, hP, huniq⟩

end GlobalQuadrimer

end Papers.arxiv_2303_14493
