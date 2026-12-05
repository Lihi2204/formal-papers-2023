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

public import Papers.arxiv_2303_14493.LinearDimer

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Solutions of the Linear Cross-Stimulated Dimer

Explicit integration of the Bloch-sphere spin system `\eqref{1st3}` across the three radial
regimes (`R > γ⁻¹`, `R < γ⁻¹`, `R = γ⁻¹`), resolution of the polar-angle paradox, and
reconstruction of the dimer wave amplitudes `(u, v)` from `(X, Y, Z)` (Section 2.3). All results
are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_14493.linearDimerK_ode_of_polar`,
  `Papers.arxiv_2303_14493.polar_of_linearDimerK`: equivalence between polar ODE solutions
  `(η, Z)` and positive solutions `K = exp η` of `\eqref{qua}` and `\eqref{2order}`.
* `Papers.arxiv_2303_14493.fderiv_linearSpinVF_apply`: Fréchet derivative of `linearSpinVF`.
* `Papers.arxiv_2303_14493.linearSpinVF_largeR_equilibria`,
  `Papers.arxiv_2303_14493.linearDimerK_largeR_sol`,
  `Papers.arxiv_2303_14493.linearDimer_largeR_node_stability_disproof`,
  `Papers.arxiv_2303_14493.linearDimer_largeR_node_stability_repaired`,
  `Papers.arxiv_2303_14493.no_continuous_polarAngle_at_pole`,
  `Papers.arxiv_2303_14493.no_continuous_ray_angle_at_pole`: supercritical sphere `R > γ⁻¹`
  equilibria, hyperbolic solutions, node stability disproof and repair, and angle singularity.
* `Papers.arxiv_2303_14493.linearSpinVF_smallR_equilibria`,
  `Papers.arxiv_2303_14493.fderiv_linearSpinVF_smallR_elliptic`,
  `Papers.arxiv_2303_14493.linearDimer_smallR_theta_range`,
  `Papers.arxiv_2303_14493.linearDimer_smallR_verbatim_amplitude_disproof`,
  `Papers.arxiv_2303_14493.linearDimer_smallR_periodic_solution`: subcritical sphere `R < γ⁻¹`
  elliptic equilibria, angular range, verbatim amplitude disproof, and repaired periodic orbits.
* `Papers.arxiv_2303_14493.linearSpinVF_borderline_equilibria`,
  `Papers.arxiv_2303_14493.linearDimer_borderline_homoclinic`: critical sphere `R = γ⁻¹`
  semistable equilibrium and homoclinic trajectory.
* `Papers.arxiv_2303_14493.linearDimer_reconstruct_from_spin`: integral reconstruction of
  `linearDimerVF γ` amplitudes `(u, v)` from Bloch-sphere spin trajectories `S(τ)`.

## Source correspondence (`arXiv:2303.14493v1`, `BARASHENKOV_JPhysA_118177_CLEAN.tex`)

* Section 2.3 (L307–428): `\eqref{qua}`, `\eqref{2order}`, `\eqref{A60}`, `\eqref{AqA}`,
  paradox resolution, borderline homoclinic solution, and `(u, v)` phase reconstruction.

## Formalization Notes

* Case 1 discrepancy at L336–340 (`R > γ⁻¹` node stability labels): the text identifies
  `(0, -γ⁻¹, -√(R² - γ⁻²))` as attracting (stable node) and `(0, -γ⁻¹, +√(R² - γ⁻²))` as
  repelling (unstable node). The actual dynamics (consistent with Figure 1(a)) have the opposite
  stability: `(0, -γ⁻¹, -√(R² - γ⁻²))` is repelling (unstable node, linearized eigenvalues `+ν`)
  and `(0, -γ⁻¹, +√(R² - γ⁻²))` is attracting (stable node, linearized eigenvalues `-ν`), with
  trajectories flowing from `S_-` (`τ → -∞`) to `S_+` (`τ → +∞`). See
  `linearDimer_largeR_node_stability_disproof` and `linearDimer_largeR_node_stability_repaired`.
* Case 1 discrepancy at L380 (`\eqref{AqA}` amplitude): the text writes
  `A = (γ / ω) √(γ² R² - cos² θ)`, which omits a factor `ω⁻¹` and fails `\eqref{qua}` for all
  `τ : ℝ` whenever `cos² θ < γ² R²` (`linearDimer_smallR_verbatim_amplitude_disproof`). The sharp
  repair uses `A = (γ / ω²) √(γ² R² - cos² θ)` (`linearDimer_smallR_periodic_solution`).
-/

public section

namespace Papers.arxiv_2303_14493

open Filter Metric Set
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Private Calculus, Algebra, and Convergence Helpers -/

private lemma hasDerivAt_euclideanSpace_iff {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt f v t ↔ ∀ i : Fin n, HasDerivAt (fun τ ↦ f τ i) (v i) t := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  constructor
  · intro hf i; exact (hasDerivAt_pi.mp (e.hasFDerivAt.comp_hasDerivAt t hf)) i
  · intro hi
    have hpi : HasDerivAt (fun τ ↦ e (f τ)) (e v) t := hasDerivAt_pi.mpr hi
    have hcomp := ((e.symm.hasFDerivAt.comp_hasDerivAt t hpi).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ (e.symm_apply_apply (f τ)).symm)).congr_deriv
      (e.symm_apply_apply v)
    exact hcomp

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ (f τ : ℂ)) (f' : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma euclideanSpace3_norm_sq (S : EuclideanSpace ℝ (Fin 3)) :
    S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 = ‖S‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma tendsto_euclideanSpace3 {l : Filter ℝ} {S : ℝ → EuclideanSpace ℝ (Fin 3)}
    {c₀ c₁ c₂ : ℝ} (h₀ : Tendsto (fun τ ↦ S τ 0) l (𝓝 c₀))
    (h₁ : Tendsto (fun τ ↦ S τ 1) l (𝓝 c₁)) (h₂ : Tendsto (fun τ ↦ S τ 2) l (𝓝 c₂)) :
    Tendsto S l (𝓝 !₂[c₀, c₁, c₂]) := by
  have he : Continuous (EuclideanSpace.equiv (Fin 3) ℝ).symm :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
  have hpi : Tendsto (fun τ (i : Fin 3) ↦ S τ i) l (𝓝 ![c₀, c₁, c₂]) :=
    tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;> assumption
  have hfn : ((EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun τ i ↦ S τ i) = S :=
    funext fun τ ↦ by ext i; rfl
  have hpt : (EuclideanSpace.equiv (Fin 3) ℝ).symm ![c₀, c₁, c₂] = !₂[c₀, c₁, c₂] := by
    ext i; rfl
  simpa [hfn, hpt] using (he.tendsto ![c₀, c₁, c₂]).comp hpi

private lemma tendsto_spinCurve_of_K {γ θ c : ℝ} {l : Filter ℝ} {K : ℝ → ℝ}
    (hK_pos : ∀ τ : ℝ, 0 < K τ) (hinv : Tendsto (fun τ ↦ (K τ)⁻¹) l (𝓝 0))
    (hratio : Tendsto (fun τ ↦ deriv K τ / K τ) l (𝓝 c)) :
    Tendsto (fun τ ↦ !₂[(linearPolarToSpin γ (Real.log (K τ)) θ).1,
      (linearPolarToSpin γ (Real.log (K τ)) θ).2, γ⁻¹ * (deriv K τ / K τ)])
      l (𝓝 !₂[0, -γ⁻¹, γ⁻¹ * c]) := by
  refine tendsto_euclideanSpace3 ?_ ?_ (hratio.const_mul γ⁻¹)
  · simpa [linearPolarToSpin_apply, Real.exp_neg, Real.exp_log (hK_pos _)] using
      hinv.mul_const (Real.cos θ)
  · simpa [linearPolarToSpin_apply, Real.exp_neg, Real.exp_log (hK_pos _)] using
      (tendsto_const_nhds (x := -γ⁻¹)).add (hinv.mul_const (Real.sin θ))

private lemma linearSpinVF_eq_zero_of_S2_ne {γ R : ℝ} (hγ : γ ≠ 0)
    {S : EuclideanSpace ℝ (Fin 3)} (hvf : linearSpinVF γ R S = 0) (hS2 : S 2 ≠ 0) :
    S 0 = 0 ∧ S 1 = -γ⁻¹ := by
  have h0 : -γ * S 0 * S 2 = 0 := by
    simpa [linearSpinVF_apply] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hvf
  have h1 : -(1 + γ * S 1) * S 2 = 0 := by
    simpa [linearSpinVF_apply] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hvf
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.mp h0 with h0' | h2'
    · rcases mul_eq_zero.mp h0' with hneg | hS0
      · exact absurd (neg_eq_zero.mp hneg) hγ
      · exact hS0
    · exact absurd h2' hS2
  · have h1' : 1 + γ * S 1 = 0 := by
      rcases mul_eq_zero.mp h1 with h1' | h2' <;> [linarith; exact absurd h2' hS2]
    apply mul_left_cancel₀ hγ; linarith [mul_inv_cancel₀ hγ]

private lemma hasFDerivAt_linearSpinVF (γ R : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0
    let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1
    let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2
    let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
    let L0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (-γ * S 2) • p0 + (-γ * S 0) • p2
    let L1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (-γ * S 2) • p1 + (-(1 + γ * S 1)) • p2
    let L2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := p1 + (-2 * γ * S 2) • p2
    HasFDerivAt (linearSpinVF γ R)
      (e.toContinuousLinearMap.comp (ContinuousLinearMap.pi ![L0, L1, L2])) S := by
  intro p0 p1 p2 e L0 L1 L2
  have hc0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ -γ * x 0 * x 2) L0 S := by
    refine (((p0.hasFDerivAt.const_mul (-γ)).mul p2.hasFDerivAt).congr_fderiv ?_)
    ext v; simp [L0, p0, p2]; ring
  have hc1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ -(1 + γ * x 1) * x 2) L1 S := by
    refine ((((p1.hasFDerivAt.const_mul γ).const_add 1).neg.mul
      p2.hasFDerivAt).congr_fderiv ?_)
    ext v; simp [L1, p1, p2]; ring
  have hc2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 + γ * (R ^ 2 - x 2 ^ 2)) L2 S :=
    by
      refine ((p1.hasFDerivAt.add
        (((p2.hasFDerivAt.pow 2).const_sub (R ^ 2)).const_mul γ)).congr_fderiv ?_)
      ext v; simp [L2, p1, p2]; ring
  have hpi : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ fun i : Fin 3 ↦
        ![-γ * x 0 * x 2, -(1 + γ * x 1) * x 2, x 1 + γ * (R ^ 2 - x 2 ^ 2)] i)
      (ContinuousLinearMap.pi ![L0, L1, L2]) S :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption
  refine (e.hasFDerivAt.comp S hpi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [e, linearSpinVF_apply]

/-- Explicit Fréchet derivative of `linearSpinVF γ R` at `S` evaluated on `v`. -/
theorem fderiv_linearSpinVF_apply (γ R : ℝ) (S v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (linearSpinVF γ R) S v =
      !₂[-γ * S 2 * v 0 - γ * S 0 * v 2,
        -γ * S 2 * v 1 - (1 + γ * S 1) * v 2,
        v 1 - 2 * γ * S 2 * v 2] := by
  rw [(hasFDerivAt_linearSpinVF γ R S).fderiv]
  ext i; fin_cases i <;> simp <;> ring

/-! ### 1. Second-Order Reduction `\eqref{qua}` and `\eqref{2order}` (L320–329) -/

section SecondOrderODE

/-- Polar-to-second-order ODE reduction: any polar solution `(η, Z)` of `\eqref{A41}`–
`\eqref{A42}` with constant `θ₀` and sphere radius `R` yields `K(τ) = exp (η τ) > 0` satisfying
the quadratic first integral `\eqref{qua}` and linear second-order ODE `\eqref{2order}`. -/
theorem linearDimerK_ode_of_polar {γ R θ₀ : ℝ} (hγ : γ ≠ 0) {η Z : ℝ → ℝ}
    (hη : ∀ t : ℝ, HasDerivAt η (γ * Z t) t) {τ : ℝ}
    (hZ : HasDerivAt Z (γ * Real.exp (-2 * η τ) - Real.exp (-η τ) * Real.sin θ₀) τ)
    (hR : (linearPolarToSpin γ (η τ) θ₀).1 ^ 2 +
      (linearPolarToSpin γ (η τ) θ₀).2 ^ 2 + Z τ ^ 2 = R ^ 2) :
    let K : ℝ → ℝ := fun t ↦ Real.exp (η t)
    0 < K τ ∧ HasDerivAt K (γ * Z τ * K τ) τ ∧
    (deriv K τ) ^ 2 - (γ ^ 2 * R ^ 2 - 1) * K τ ^ 2 - 2 * γ * Real.sin θ₀ * K τ + γ ^ 2 = 0 ∧
    HasDerivAt (deriv K) ((γ ^ 2 * R ^ 2 - 1) * K τ + γ * Real.sin θ₀) τ := by
  intro K
  have hK_pos : 0 < K τ := Real.exp_pos (η τ)
  have hK_ne : K τ ≠ 0 := hK_pos.ne'
  have hK_deriv : ∀ t : ℝ, HasDerivAt K (γ * Z t * K t) t := fun t ↦ by
    simpa [K, mul_comm, mul_assoc] using (hη t).exp
  have hderiv_eq : deriv K = fun t ↦ γ * Z t * K t := funext fun t ↦ (hK_deriv t).deriv
  have hexp1 : Real.exp (-η τ) = (K τ)⁻¹ := by simp [K, Real.exp_neg]
  have hexp2 : Real.exp (-2 * η τ) = (K τ)⁻¹ ^ 2 := by
    rw [show -2 * η τ = -η τ + -η τ by ring, Real.exp_add, hexp1, sq]
  have hZ_sq : γ ^ 2 * Z τ ^ 2 * K τ ^ 2 =
      (γ ^ 2 * R ^ 2 - 1) * K τ ^ 2 + 2 * γ * Real.sin θ₀ * K τ - γ ^ 2 := by
    simp only [linearPolarToSpin_apply] at hR; rw [hexp1] at hR
    have hcs := Real.cos_sq_add_sin_sq θ₀
    have hmul := congrArg (fun x ↦ γ ^ 2 * K τ ^ 2 * x) hR
    have hR' : γ ^ 2 * Real.cos θ₀ ^ 2 + (-K τ + γ * Real.sin θ₀) ^ 2 +
        γ ^ 2 * Z τ ^ 2 * K τ ^ 2 = γ ^ 2 * R ^ 2 * K τ ^ 2 := by
      field_simp [hγ, hK_ne] at hmul; linear_combination hmul
    linear_combination hR' - γ ^ 2 * hcs
  have hqua : (deriv K τ) ^ 2 - (γ ^ 2 * R ^ 2 - 1) * K τ ^ 2 -
      2 * γ * Real.sin θ₀ * K τ + γ ^ 2 = 0 := by rw [hderiv_eq]; linear_combination hZ_sq
  have hode : HasDerivAt (deriv K) ((γ ^ 2 * R ^ 2 - 1) * K τ + γ * Real.sin θ₀) τ := by
    have hmul := (hZ.const_mul γ).mul (hK_deriv τ)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      dsimp; rw [hderiv_eq])).congr_deriv ?_
    rw [hexp1, hexp2]; field_simp [hK_ne]; linear_combination hZ_sq
  exact ⟨hK_pos, hK_deriv τ, hqua, hode⟩

/-- Converse reduction from `\eqref{qua}` and `\eqref{2order}`: any positive twice-differentiable
solution `K` of `\eqref{qua}` and `\eqref{2order}` reconstructs a polar solution
`η(τ) = log (K τ)`, `Z(τ) = γ⁻¹ (K'(τ) / K(τ))` of `\eqref{A41}`–`\eqref{A42}` on radius `R`. -/
theorem polar_of_linearDimerK {γ R θ₀ : ℝ} (hγ : γ ≠ 0) {K : ℝ → ℝ}
    (hK_pos : ∀ τ : ℝ, 0 < K τ) (hK_diff : ∀ τ : ℝ, DifferentiableAt ℝ K τ)
    (hqua : ∀ τ : ℝ, (deriv K τ) ^ 2 - (γ ^ 2 * R ^ 2 - 1) * K τ ^ 2 -
      2 * γ * Real.sin θ₀ * K τ + γ ^ 2 = 0)
    (hode : ∀ τ : ℝ, HasDerivAt (deriv K) ((γ ^ 2 * R ^ 2 - 1) * K τ + γ * Real.sin θ₀) τ) :
    let η : ℝ → ℝ := fun τ ↦ Real.log (K τ)
    let Z : ℝ → ℝ := fun τ ↦ γ⁻¹ * (deriv K τ / K τ)
    (∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ) ∧
    (∀ τ : ℝ, HasDerivAt Z (γ * Real.exp (-2 * η τ) - Real.exp (-η τ) * Real.sin θ₀) τ) ∧
    (∀ τ : ℝ, (linearPolarToSpin γ (η τ) θ₀).1 ^ 2 +
      (linearPolarToSpin γ (η τ) θ₀).2 ^ 2 + Z τ ^ 2 = R ^ 2) := by
  intro η Z
  have hη : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ := fun τ ↦ by
    refine (((hK_diff τ).hasDerivAt).log (hK_pos τ).ne').congr_deriv ?_
    dsimp only [Z]; field_simp [hγ]
  have hZ : ∀ τ : ℝ, HasDerivAt Z
      (γ * Real.exp (-2 * η τ) - Real.exp (-η τ) * Real.sin θ₀) τ := fun τ ↦ by
    have hK_ne := (hK_pos τ).ne'
    have hexp1 : Real.exp (-η τ) = (K τ)⁻¹ := by simp [η, Real.exp_neg, Real.exp_log (hK_pos τ)]
    have hexp2 : Real.exp (-2 * η τ) = (K τ)⁻¹ ^ 2 := by
      rw [show -2 * η τ = -η τ + -η τ by ring, Real.exp_add, hexp1, sq]
    refine (((hode τ).div ((hK_diff τ).hasDerivAt) hK_ne).const_mul γ⁻¹).congr_deriv ?_
    rw [hexp1, hexp2]; have hq := hqua τ; field_simp [hγ, hK_ne]; linear_combination -hq
  have hR : ∀ τ : ℝ, (linearPolarToSpin γ (η τ) θ₀).1 ^ 2 +
      (linearPolarToSpin γ (η τ) θ₀).2 ^ 2 + Z τ ^ 2 = R ^ 2 := fun τ ↦ by
    have hK_ne := (hK_pos τ).ne'
    simp only [linearPolarToSpin_apply, Z, η, Real.exp_neg, Real.exp_log (hK_pos τ)]
    have hcs := Real.cos_sq_add_sin_sq θ₀; have hq := hqua τ
    field_simp [hγ, hK_ne]; linear_combination hq + γ ^ 2 * hcs
  exact ⟨hη, hZ, hR⟩

private lemma spinCurve_of_linearDimerK {γ R θ₀ : ℝ} (hγ : γ ≠ 0) {K : ℝ → ℝ}
    (hK_pos : ∀ τ : ℝ, 0 < K τ) (hK_diff : ∀ τ : ℝ, DifferentiableAt ℝ K τ)
    (hqua : ∀ τ : ℝ, (deriv K τ) ^ 2 - (γ ^ 2 * R ^ 2 - 1) * K τ ^ 2 -
      2 * γ * Real.sin θ₀ * K τ + γ ^ 2 = 0)
    (hode : ∀ τ : ℝ, HasDerivAt (deriv K) ((γ ^ 2 * R ^ 2 - 1) * K τ + γ * Real.sin θ₀) τ)
    (hR0 : 0 ≤ R) :
    let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦
      !₂[(linearPolarToSpin γ (Real.log (K τ)) θ₀).1,
         (linearPolarToSpin γ (Real.log (K τ)) θ₀).2, γ⁻¹ * (deriv K τ / K τ)]
    IsIntegralCurve S (fun _ ↦ linearSpinVF γ R) ∧ ∀ τ : ℝ, ‖S τ‖ = R := by
  obtain ⟨hη, hZ, hR⟩ := polar_of_linearDimerK hγ hK_pos hK_diff hqua hode
  intro S
  refine ⟨fun τ ↦ hasDerivAt_linearPolarToSpin hγ (hη τ) (hasDerivAt_const _ _) (hZ τ) (hR τ),
    fun τ ↦ ?_⟩
  have hsq : ‖S τ‖ ^ 2 = R ^ 2 := by rw [← euclideanSpace3_norm_sq]; simpa [S] using hR τ
  exact (sq_eq_sq₀ (norm_nonneg _) hR0).mp hsq

end SecondOrderODE

/-! ### 2. Supercritical Sphere `R > γ⁻¹` (L332–360, Erratum 1) -/

section LargeRadius

/-- Equilibria of `linearSpinVF γ R` on the sphere `‖S‖ = R` for `γ > 0`, `R > γ⁻¹`: the
pair of nodes `!₂[0, -γ⁻¹, ± √(R² - γ⁻²)]`. -/
theorem linearSpinVF_largeR_equilibria {γ R : ℝ} (hγ : 0 < γ) (hR : γ⁻¹ < R)
    (S : EuclideanSpace ℝ (Fin 3)) :
    (linearSpinVF γ R S = 0 ∧ ‖S‖ = R) ↔
      S = !₂[0, -γ⁻¹, Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)] ∨
        S = !₂[0, -γ⁻¹, -Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)] := by
  have hR_pos : 0 < R := (inv_pos.mpr hγ).trans hR
  have hsub_pos : 0 < R ^ 2 - γ⁻¹ ^ 2 := by nlinarith [inv_pos.mpr hγ]
  have hsq := Real.sq_sqrt hsub_pos.le
  constructor
  · rintro ⟨hvf, hnorm⟩
    have h2 : S 1 + γ * (R ^ 2 - S 2 ^ 2) = 0 := by
      simpa [linearSpinVF_apply] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hvf
    have hnsq : S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 = R ^ 2 := by rw [euclideanSpace3_norm_sq, hnorm]
    have hS2_ne : S 2 ≠ 0 := by
      intro hS2; rw [hS2] at h2 hnsq
      have hS1 : S 1 = -γ * R ^ 2 := by linarith
      have hγR : 1 < γ * R := by
        calc 1 = γ * γ⁻¹ := (mul_inv_cancel₀ hγ.ne').symm
          _ < γ * R := mul_lt_mul_of_pos_left hR hγ
      have hγR2 : 1 < γ ^ 2 * R ^ 2 := by nlinarith
      rw [hS1] at hnsq; nlinarith [sq_nonneg (S 0), sq_pos_of_pos hR_pos]
    obtain ⟨hS0, hS1⟩ := linearSpinVF_eq_zero_of_S2_ne hγ.ne' hvf hS2_ne
    have hS2_sq : S 2 ^ 2 = Real.sqrt (R ^ 2 - γ⁻¹ ^ 2) ^ 2 := by
      rw [hsq, ← hnsq, hS0, hS1]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hS2_sq with hpos | hneg
    · left; ext i; fin_cases i <;> simp [hS0, hS1, hpos]
    · right; ext i; fin_cases i <;> simp [hS0, hS1, hneg]
  · rintro (rfl | rfl) <;> refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;>
        simp only [linearSpinVF_apply, Fin.isValue, Matrix.cons_val, Fin.reduceFinMk,
          PiLp.zero_apply]
      · ring
      · rw [mul_neg γ, mul_inv_cancel₀ hγ.ne']; ring
      · rw [hsq]; field_simp [hγ.ne']; ring
    · exact (sq_eq_sq₀ (norm_nonneg _) hR_pos.le).mp (by
        rw [← euclideanSpace3_norm_sq]; simp only [Fin.isValue, Matrix.cons_val, neg_sq]
        rw [hsq]; ring)
    · ext i; fin_cases i <;>
        simp only [linearSpinVF_apply, Fin.isValue, Matrix.cons_val, Fin.reduceFinMk,
          PiLp.zero_apply]
      · ring
      · rw [mul_neg γ, mul_inv_cancel₀ hγ.ne']; ring
      · rw [neg_sq, hsq]; field_simp [hγ.ne']; ring
    · exact (sq_eq_sq₀ (norm_nonneg _) hR_pos.le).mp (by
        rw [← euclideanSpace3_norm_sq]; simp only [Fin.isValue, Matrix.cons_val, neg_sq]
        rw [hsq]; ring)

private lemma tendsto_largeR_K_atTop {ν A B c : ℝ} (hν : 0 < ν) (hA : 0 < A) :
    Tendsto (fun τ ↦ A * Real.exp (ν * τ) + B * Real.exp (-ν * τ) - c) atTop atTop := by
  have he1 := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hν)).const_mul_atTop hA
  have he2 : Tendsto (fun τ ↦ B * Real.exp (-ν * τ) - c) atTop (𝓝 (B * 0 - c)) :=
    ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hν))).const_mul B).sub_const c
  simpa [add_sub_assoc] using he1.atTop_add he2

private lemma tendsto_largeR_K_atBot {ν A B c : ℝ} (hν : 0 < ν) (hB : 0 < B) :
    Tendsto (fun τ ↦ A * Real.exp (ν * τ) + B * Real.exp (-ν * τ) - c) atBot atTop := by
  have he1 : Tendsto (fun τ ↦ A * Real.exp (ν * τ)) atBot (𝓝 (A * 0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hν)).const_mul A
  have he2 := ((Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atBot_of_neg (neg_neg_iff_pos.mpr hν))).const_mul_atTop hB).atTop_add
    (tendsto_const_nhds (x := -c))
  simpa [sub_eq_add_neg, add_assoc] using he1.add_atTop he2

/-- **Explicit supercritical solutions `\eqref{A60}` (`R > γ⁻¹`)**: for `γ > 0`, `R > γ⁻¹`,
`ν = √(γ² R² - 1) > 0`, and `A, B > 0` satisfying `A B = (γ² / (4 ν²)) (sin² θ / ν² + 1)`,
`K(τ) = A e^{ν τ} + B e^{-ν τ} - γ ν⁻² sin θ` is everywhere positive, solves `\eqref{qua}` and
`\eqref{2order}`, and induces a heteroclinic spin trajectory `S(τ)` on `‖S τ‖ = R` from
`S_- = (0, -γ⁻¹, -√(R² - γ⁻²))` (`τ → -∞`) to `S_+ = (0, -γ⁻¹, +√(R² - γ⁻²))` (`τ → +∞`). -/
theorem linearDimerK_largeR_sol {γ R θ A B : ℝ} (hγ : 0 < γ) (hR : γ⁻¹ < R)
    (hA : 0 < A) (hB : 0 < B)
    (hAB : A * B = (γ ^ 2 / (4 * (Real.sqrt (γ ^ 2 * R ^ 2 - 1)) ^ 2)) *
      (Real.sin θ ^ 2 / (Real.sqrt (γ ^ 2 * R ^ 2 - 1)) ^ 2 + 1)) :
    let ν : ℝ := Real.sqrt (γ ^ 2 * R ^ 2 - 1)
    let K : ℝ → ℝ := fun τ ↦ A * Real.exp (ν * τ) + B * Real.exp (-ν * τ) -
      γ * ν⁻¹ ^ 2 * Real.sin θ
    let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦
      !₂[(linearPolarToSpin γ (Real.log (K τ)) θ).1,
         (linearPolarToSpin γ (Real.log (K τ)) θ).2, γ⁻¹ * (deriv K τ / K τ)]
    (∀ τ : ℝ, 0 < K τ) ∧
    (∀ τ : ℝ, (deriv K τ) ^ 2 - (γ ^ 2 * R ^ 2 - 1) * K τ ^ 2 -
      2 * γ * Real.sin θ * K τ + γ ^ 2 = 0) ∧
    (∀ τ : ℝ, HasDerivAt (deriv K) ((γ ^ 2 * R ^ 2 - 1) * K τ + γ * Real.sin θ) τ) ∧
    IsIntegralCurve S (fun _ ↦ linearSpinVF γ R) ∧ (∀ τ : ℝ, ‖S τ‖ = R) ∧
    Tendsto S atTop (𝓝 !₂[0, -γ⁻¹, Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)]) ∧
    Tendsto S atBot (𝓝 !₂[0, -γ⁻¹, -Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)]) := by
  intro ν K S
  have hγR : 1 < γ * R := by
    calc 1 = γ * γ⁻¹ := (mul_inv_cancel₀ hγ.ne').symm
      _ < γ * R := mul_lt_mul_of_pos_left hR hγ
  have hsub_pos : 0 < γ ^ 2 * R ^ 2 - 1 := by nlinarith
  have hν_pos : 0 < ν := Real.sqrt_pos.mpr hsub_pos
  have hν_ne : ν ≠ 0 := hν_pos.ne'
  have hν_sq : ν ^ 2 = γ ^ 2 * R ^ 2 - 1 := Real.sq_sqrt hsub_pos.le
  have hν_def : Real.sqrt (γ ^ 2 * R ^ 2 - 1) = ν := rfl
  have hK_pos : ∀ τ : ℝ, 0 < K τ := fun τ ↦ by
    set u := A * Real.exp (ν * τ); set v := B * Real.exp (-ν * τ)
    have huv : u * v = A * B := by dsimp [u, v]; rw [mul_mul_mul_comm, ← Real.exp_add]; simp
    have hsum_pos : 0 < u + v :=
      add_pos (mul_pos hA (Real.exp_pos _)) (mul_pos hB (Real.exp_pos _))
    have hsq_gt : (γ * ν⁻¹ ^ 2 * Real.sin θ) ^ 2 < (u + v) ^ 2 := by
      have h4AB : 4 * (A * B) = γ ^ 2 * ν⁻¹ ^ 4 * Real.sin θ ^ 2 + γ ^ 2 * ν⁻¹ ^ 2 := by
        rw [hAB, hν_def]; field_simp [hν_ne]
      have : 0 < γ ^ 2 * ν⁻¹ ^ 2 := by positivity
      calc (γ * ν⁻¹ ^ 2 * Real.sin θ) ^ 2 = γ ^ 2 * ν⁻¹ ^ 4 * Real.sin θ ^ 2 := by ring
        _ < 4 * (u * v) := by rw [huv, h4AB]; linarith
        _ ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u - v)]
    have habs : |γ * ν⁻¹ ^ 2 * Real.sin θ| < u + v := abs_of_pos hsum_pos ▸ sq_lt_sq.mp hsq_gt
    dsimp [K]; linarith [le_abs_self (γ * ν⁻¹ ^ 2 * Real.sin θ)]
  have hK_deriv : ∀ τ : ℝ, HasDerivAt K (ν * (A * Real.exp (ν * τ) - B * Real.exp (-ν * τ))) τ :=
    fun τ ↦ by
      have h1 := ((hasDerivAt_id' τ).const_mul ν).exp.const_mul A
      have h2 := ((hasDerivAt_id' τ).const_mul (-ν)).exp.const_mul B
      exact ((h1.add h2).sub_const _).congr_deriv (by ring)
  have hderiv_eq : deriv K = fun τ ↦ ν * (A * Real.exp (ν * τ) - B * Real.exp (-ν * τ)) :=
    funext fun τ ↦ (hK_deriv τ).deriv
  have hqua : ∀ τ : ℝ, (deriv K τ) ^ 2 - (γ ^ 2 * R ^ 2 - 1) * K τ ^ 2 -
      2 * γ * Real.sin θ * K τ + γ ^ 2 = 0 := fun τ ↦ by
    rw [hderiv_eq, ← hν_sq]
    have hprod : Real.exp (ν * τ) * Real.exp (-ν * τ) = 1 := by rw [← Real.exp_add]; simp
    have hcross : (A * Real.exp (ν * τ) - B * Real.exp (-ν * τ)) ^ 2 =
        (A * Real.exp (ν * τ) + B * Real.exp (-ν * τ)) ^ 2 - 4 * (A * B) := by
      linear_combination -4 * A * B * hprod
    have h4AB : 4 * ν ^ 4 * (A * B) = γ ^ 2 * (Real.sin θ ^ 2 + ν ^ 2) := by
      rw [hAB, hν_def]; field_simp [hν_ne]
    dsimp [K]; rw [mul_pow, hcross]; field_simp [hν_ne]; linear_combination -h4AB
  have hode : ∀ τ : ℝ, HasDerivAt (deriv K) ((γ ^ 2 * R ^ 2 - 1) * K τ + γ * Real.sin θ) τ :=
    fun τ ↦ by
      have h1 := ((hasDerivAt_id' τ).const_mul ν).exp.const_mul A
      have h2 := ((hasDerivAt_id' τ).const_mul (-ν)).exp.const_mul B
      refine (((h1.sub h2).const_mul ν).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun t ↦ by dsimp only [Pi.sub_apply]; rw [hderiv_eq])).congr_deriv ?_
      dsimp [K]; rw [← hν_sq]; field_simp [hν_ne]; ring
  obtain ⟨hS_ic, hS_norm⟩ := spinCurve_of_linearDimerK hγ.ne' hK_pos
    (fun τ ↦ (hK_deriv τ).differentiableAt) hqua hode ((inv_pos.mpr hγ).trans hR).le
  have hratio_top : Tendsto (fun τ ↦ deriv K τ / K τ) atTop (𝓝 ν) := by
    have heq : (fun τ ↦ deriv K τ / K τ) =ᶠ[atTop] (fun τ ↦
        ν * (A - B * Real.exp (-2 * ν * τ)) /
          (A + B * Real.exp (-2 * ν * τ) - γ * ν⁻¹ ^ 2 * Real.sin θ * Real.exp (-ν * τ))) := by
      filter_upwards with τ
      have he1 : Real.exp (-ν * τ) * Real.exp (-ν * τ) = Real.exp (-2 * ν * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (ν * τ) * Real.exp (-ν * τ) = 1 := by rw [← Real.exp_add]; simp
      rw [hderiv_eq]; dsimp [K]; rw [← mul_div_mul_right _ _ (Real.exp_pos (-ν * τ)).ne']
      congr 1
      · linear_combination ν * A * he2 - ν * B * he1
      · linear_combination A * he2 + B * he1
    have hlim : Tendsto (fun τ ↦ ν * (A - B * Real.exp (-2 * ν * τ)) /
        (A + B * Real.exp (-2 * ν * τ) - γ * ν⁻¹ ^ 2 * Real.sin θ * Real.exp (-ν * τ)))
        atTop (𝓝 (ν * (A - B * 0) / (A + B * 0 - γ * ν⁻¹ ^ 2 * Real.sin θ * 0))) := by
      have hm1 : Tendsto (fun τ ↦ Real.exp (-ν * τ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      have hm2 : Tendsto (fun τ ↦ Real.exp (-2 * ν * τ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      exact ((tendsto_const_nhds.sub (hm2.const_mul B)).const_mul ν).div
        ((tendsto_const_nhds.add (hm2.const_mul B)).sub
          (hm1.const_mul (γ * ν⁻¹ ^ 2 * Real.sin θ))) (by simpa using hA.ne')
    simpa [mul_div_cancel_right₀ ν hA.ne'] using hlim.congr' (EventuallyEq.symm heq)
  have hratio_bot : Tendsto (fun τ ↦ deriv K τ / K τ) atBot (𝓝 (-ν)) := by
    have heq : (fun τ ↦ deriv K τ / K τ) =ᶠ[atBot] (fun τ ↦
        ν * (A * Real.exp (2 * ν * τ) - B) /
          (A * Real.exp (2 * ν * τ) + B - γ * ν⁻¹ ^ 2 * Real.sin θ * Real.exp (ν * τ))) := by
      filter_upwards with τ
      have he1 : Real.exp (ν * τ) * Real.exp (ν * τ) = Real.exp (2 * ν * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-ν * τ) * Real.exp (ν * τ) = 1 := by rw [← Real.exp_add]; simp
      rw [hderiv_eq]; dsimp [K]; rw [← mul_div_mul_right _ _ (Real.exp_pos (ν * τ)).ne']
      congr 1
      · linear_combination ν * A * he1 - ν * B * he2
      · linear_combination A * he1 + B * he2
    have hlim : Tendsto (fun τ ↦ ν * (A * Real.exp (2 * ν * τ) - B) /
        (A * Real.exp (2 * ν * τ) + B - γ * ν⁻¹ ^ 2 * Real.sin θ * Real.exp (ν * τ)))
        atBot (𝓝 (ν * (A * 0 - B) / (A * 0 + B - γ * ν⁻¹ ^ 2 * Real.sin θ * 0))) := by
      have hp1 : Tendsto (fun τ ↦ Real.exp (ν * τ)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hν_pos)
      have hp2 : Tendsto (fun τ ↦ Real.exp (2 * ν * τ)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by linarith))
      exact (((hp2.const_mul A).sub_const B).const_mul ν).div
        (((hp2.const_mul A).add_const B).sub (hp1.const_mul (γ * ν⁻¹ ^ 2 * Real.sin θ)))
        (by simpa using hB.ne')
    simpa [neg_div, mul_div_cancel_right₀ ν hB.ne'] using hlim.congr' (EventuallyEq.symm heq)
  have hsqrt_eq : γ⁻¹ * ν = Real.sqrt (R ^ 2 - γ⁻¹ ^ 2) := by
    have hsub : 0 ≤ R ^ 2 - γ⁻¹ ^ 2 := by nlinarith [inv_pos.mpr hγ]
    rw [← sq_eq_sq₀ (mul_nonneg (inv_nonneg.mpr hγ.le) hν_pos.le) (Real.sqrt_nonneg _),
      mul_pow, hν_sq, Real.sq_sqrt hsub]; field_simp [hγ.ne']
  have hS_top : Tendsto S atTop (𝓝 !₂[0, -γ⁻¹, Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)]) := by
    simpa [S, hsqrt_eq] using tendsto_spinCurve_of_K (γ := γ) (θ := θ) hK_pos
      (tendsto_inv_atTop_zero.comp (tendsto_largeR_K_atTop hν_pos hA)) hratio_top
  have hS_bot : Tendsto S atBot (𝓝 !₂[0, -γ⁻¹, -Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)]) := by
    simpa [S, mul_neg, hsqrt_eq] using tendsto_spinCurve_of_K (γ := γ) (θ := θ) hK_pos
      (tendsto_inv_atTop_zero.comp (tendsto_largeR_K_atBot hν_pos hB)) hratio_bot
  exact ⟨hK_pos, hqua, hode, hS_ic, hS_norm, hS_top, hS_bot⟩

private lemma fderiv_linearSpinVF_nodes {γ R : ℝ} (hγ : 0 < γ) (hR : γ⁻¹ < R) :
    let ν : ℝ := Real.sqrt (γ ^ 2 * R ^ 2 - 1)
    let S_neg : EuclideanSpace ℝ (Fin 3) := !₂[0, -γ⁻¹, -Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)]
    let S_pos : EuclideanSpace ℝ (Fin 3) := !₂[0, -γ⁻¹, Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)]
    (∀ dx dy : ℝ,
      (fderiv ℝ (linearSpinVF γ R) S_neg !₂[dx, dy, 0]) 0 = ν * dx ∧
      (fderiv ℝ (linearSpinVF γ R) S_neg !₂[dx, dy, 0]) 1 = ν * dy) ∧
    (∀ v : EuclideanSpace ℝ (Fin 3), ⟪S_neg, v⟫_ℝ = 0 →
      fderiv ℝ (linearSpinVF γ R) S_neg v = ν • v) ∧
    (∀ dx dy : ℝ,
      (fderiv ℝ (linearSpinVF γ R) S_pos !₂[dx, dy, 0]) 0 = -ν * dx ∧
      (fderiv ℝ (linearSpinVF γ R) S_pos !₂[dx, dy, 0]) 1 = -ν * dy) ∧
    (∀ v : EuclideanSpace ℝ (Fin 3), ⟪S_pos, v⟫_ℝ = 0 →
      fderiv ℝ (linearSpinVF γ R) S_pos v = (-ν) • v) := by
  intro ν S_neg S_pos
  have hγR : 1 < γ * R := by
    calc 1 = γ * γ⁻¹ := (mul_inv_cancel₀ hγ.ne').symm
      _ < γ * R := mul_lt_mul_of_pos_left hR hγ
  have hsub_pos : 0 < γ ^ 2 * R ^ 2 - 1 := by nlinarith
  have hν_pos : 0 < ν := Real.sqrt_pos.mpr hsub_pos
  have hz₀ : γ * Real.sqrt (R ^ 2 - γ⁻¹ ^ 2) = ν := by
    have hsub : 0 ≤ R ^ 2 - γ⁻¹ ^ 2 := by nlinarith [inv_pos.mpr hγ]
    rw [← sq_eq_sq₀ (mul_nonneg hγ.le (Real.sqrt_nonneg _)) hν_pos.le,
      mul_pow, Real.sq_sqrt hsub, Real.sq_sqrt hsub_pos.le]; field_simp [hγ.ne']
  have h1γ : 1 + γ * (-γ⁻¹) = 0 := by rw [mul_neg, mul_inv_cancel₀ hγ.ne', add_neg_cancel]
  have hinv : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro dx dy; rw [fderiv_linearSpinVF_apply]
    simp only [S_neg, Fin.isValue, Matrix.cons_val, mul_neg, mul_zero, sub_zero]
    exact ⟨by linear_combination dx * hz₀, by linear_combination dy * hz₀⟩
  · intro v hv
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hv
    simp only [S_neg, Fin.isValue, Matrix.cons_val, RCLike.inner_apply, conj_trivial,
      mul_zero, zero_add] at hv
    have hv12 : ν * v 2 = -v 1 := by
      have h := congrArg (fun x ↦ γ * x) hv
      linear_combination -h - v 1 * hinv - v 2 * hz₀
    rw [fderiv_linearSpinVF_apply]; ext i; fin_cases i
    · change -γ * (-Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)) * v 0 - γ * 0 * v 2 = ν * v 0
      linear_combination v 0 * hz₀
    · change -γ * (-Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)) * v 1 - (1 + γ * -γ⁻¹) * v 2 = ν * v 1
      rw [h1γ]; linear_combination v 1 * hz₀
    · change v 1 - 2 * γ * (-Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)) * v 2 = ν * v 2
      linear_combination 2 * v 2 * hz₀ + hv12
  · intro dx dy; rw [fderiv_linearSpinVF_apply]
    simp only [S_pos, Fin.isValue, Matrix.cons_val, mul_zero, sub_zero, h1γ]
    exact ⟨by linear_combination -dx * hz₀, by linear_combination -dy * hz₀⟩
  · intro v hv
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hv
    simp only [S_pos, Fin.isValue, Matrix.cons_val, RCLike.inner_apply, conj_trivial,
      mul_zero, zero_add] at hv
    have hv12 : ν * v 2 = v 1 := by
      have h := congrArg (fun x ↦ γ * x) hv
      linear_combination h + v 1 * hinv - v 2 * hz₀
    rw [fderiv_linearSpinVF_apply]; ext i; fin_cases i
    · change -γ * Real.sqrt (R ^ 2 - γ⁻¹ ^ 2) * v 0 - γ * 0 * v 2 = (-ν) * v 0
      linear_combination -v 0 * hz₀
    · change -γ * Real.sqrt (R ^ 2 - γ⁻¹ ^ 2) * v 1 - (1 + γ * -γ⁻¹) * v 2 = (-ν) * v 1
      rw [h1γ]; linear_combination -v 1 * hz₀
    · change v 1 - 2 * γ * Real.sqrt (R ^ 2 - γ⁻¹ ^ 2) * v 2 = (-ν) * v 2
      linear_combination -2 * v 2 * hz₀ - hv12

private lemma exists_heteroclinic_witness_largeR {γ R : ℝ} (hγ : 0 < γ) (hR : γ⁻¹ < R) :
    ∃ S₀ : ℝ → EuclideanSpace ℝ (Fin 3),
      IsIntegralCurve S₀ (fun _ ↦ linearSpinVF γ R) ∧ (∀ τ : ℝ, ‖S₀ τ‖ = R) ∧
      (∀ τ : ℝ, S₀ τ 0 ≠ 0) ∧
      Tendsto S₀ atTop (𝓝 !₂[0, -γ⁻¹, Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)]) ∧
      Tendsto S₀ atBot (𝓝 !₂[0, -γ⁻¹, -Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)]) := by
  set ν : ℝ := Real.sqrt (γ ^ 2 * R ^ 2 - 1)
  have hγR : 1 < γ * R := by
    calc 1 = γ * γ⁻¹ := (mul_inv_cancel₀ hγ.ne').symm
      _ < γ * R := mul_lt_mul_of_pos_left hR hγ
  have hν_pos : 0 < ν := Real.sqrt_pos.mpr (by nlinarith)
  set A : ℝ := γ / (2 * ν)
  have hAB : A * A = (γ ^ 2 / (4 * ν ^ 2)) * (Real.sin 0 ^ 2 / ν ^ 2 + 1) := by
    simp [A]; ring
  obtain ⟨hK_pos, -, -, hS_ic, hS_norm, hS_top, hS_bot⟩ :=
    linearDimerK_largeR_sol hγ hR (by positivity) (by positivity) hAB (θ := 0)
  refine ⟨_, hS_ic, hS_norm, fun τ ↦ ?_, hS_top, hS_bot⟩
  simp only [linearPolarToSpin_apply, Real.cos_zero, mul_one, Real.exp_neg,
    Real.exp_log (hK_pos τ)]
  exact inv_ne_zero (hK_pos τ).ne'

/-- **Erratum 1 disproof (L336–340, swapped node stability labels)**: for every `γ > 0` and
`R > γ⁻¹`, the southern equilibrium `S_- = !₂[0, -γ⁻¹, -√(R² - γ⁻²)]` is NOT attracting
(its horizontal and tangent-plane linearizations act as `+ν` with `ν > 0`, and trajectories
starting arbitrarily close to `S_-` escape a fixed distance `δ > 0` and converge to `S_+`), and
the northern equilibrium `S_+ = !₂[0, -γ⁻¹, +√(R² - γ⁻²)]` is NOT repelling (its horizontal and
tangent-plane linearizations act as `-ν` with `-ν < 0`, and non-equilibrium trajectories
starting arbitrarily close to `S_+` remain within `ε` for all `τ ≥ 0` and converge to `S_+`). -/
theorem linearDimer_largeR_node_stability_disproof {γ R : ℝ} (hγ : 0 < γ) (hR : γ⁻¹ < R) :
    let ν : ℝ := Real.sqrt (γ ^ 2 * R ^ 2 - 1)
    let S_neg : EuclideanSpace ℝ (Fin 3) := !₂[0, -γ⁻¹, -Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)]
    let S_pos : EuclideanSpace ℝ (Fin 3) := !₂[0, -γ⁻¹, Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)]
    0 < ν ∧
    (∀ dx dy : ℝ,
      (fderiv ℝ (linearSpinVF γ R) S_neg !₂[dx, dy, 0]) 0 = ν * dx ∧
      (fderiv ℝ (linearSpinVF γ R) S_neg !₂[dx, dy, 0]) 1 = ν * dy) ∧
    (∀ v : EuclideanSpace ℝ (Fin 3), ⟪S_neg, v⟫_ℝ = 0 →
      fderiv ℝ (linearSpinVF γ R) S_neg v = ν • v) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ S : ℝ → EuclideanSpace ℝ (Fin 3),
        IsIntegralCurve S (fun _ ↦ linearSpinVF γ R) ∧
        (∀ τ : ℝ, ‖S τ‖ = R) ∧ ‖S 0 - S_neg‖ < ε ∧
        (∃ τ : ℝ, 0 < τ ∧ δ ≤ ‖S τ - S_neg‖) ∧ Tendsto S atTop (𝓝 S_pos)) ∧
    (∀ dx dy : ℝ,
      (fderiv ℝ (linearSpinVF γ R) S_pos !₂[dx, dy, 0]) 0 = -ν * dx ∧
      (fderiv ℝ (linearSpinVF γ R) S_pos !₂[dx, dy, 0]) 1 = -ν * dy) ∧
    (∀ v : EuclideanSpace ℝ (Fin 3), ⟪S_pos, v⟫_ℝ = 0 →
      fderiv ℝ (linearSpinVF γ R) S_pos v = (-ν) • v) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ S : ℝ → EuclideanSpace ℝ (Fin 3),
        IsIntegralCurve S (fun _ ↦ linearSpinVF γ R) ∧
        (∀ τ : ℝ, ‖S τ‖ = R) ∧ S 0 ≠ S_pos ∧
        (∀ τ : ℝ, 0 ≤ τ → ‖S τ - S_pos‖ < ε) ∧ Tendsto S atTop (𝓝 S_pos)) := by
  intro ν S_neg S_pos
  have hγR : 1 < γ * R := by
    calc 1 = γ * γ⁻¹ := (mul_inv_cancel₀ hγ.ne').symm
      _ < γ * R := mul_lt_mul_of_pos_left hR hγ
  have hν_pos : 0 < ν := Real.sqrt_pos.mpr (by nlinarith)
  obtain ⟨hln_h, hln_t, hlp_h, hlp_t⟩ := fderiv_linearSpinVF_nodes hγ hR
  obtain ⟨S₀, hS₀_ic, hS₀_norm, hS₀_ne0, hS₀_top, hS₀_bot⟩ :=
    exists_heteroclinic_witness_largeR hγ hR
  have hz_pos : 0 < Real.sqrt (R ^ 2 - γ⁻¹ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [inv_pos.mpr hγ])
  have hdist : ‖S_pos - S_neg‖ = 2 * Real.sqrt (R ^ 2 - γ⁻¹ ^ 2) := by
    have hsub : S_pos - S_neg = !₂[0, 0, 2 * Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)] := by
      ext i; fin_cases i <;> simp [S_pos, S_neg]; ring
    rw [hsub]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by
      rw [← euclideanSpace3_norm_sq]; simp)
  refine ⟨hν_pos, hln_h, hln_t, ?_, hlp_h, hlp_t, ?_⟩
  · refine ⟨Real.sqrt (R ^ 2 - γ⁻¹ ^ 2), hz_pos, fun ε hε ↦ ?_⟩
    obtain ⟨τ₀, hτ₀⟩ := (hS₀_bot.eventually (Metric.ball_mem_nhds S_neg hε)).exists
    let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦ S₀ (τ + τ₀)
    have hS_ic : IsIntegralCurve S (fun _ ↦ linearSpinVF γ R) := fun τ ↦ by
      simpa [S, Function.comp_def] using
        (hS₀_ic (τ + τ₀)).scomp τ ((hasDerivAt_id' τ).add_const τ₀)
    have hS_top : Tendsto S atTop (𝓝 S_pos) :=
      hS₀_top.comp (tendsto_atTop_add_const_right atTop τ₀ tendsto_id)
    have hS_dist : Tendsto (fun τ ↦ ‖S τ - S_neg‖) atTop (𝓝 ‖S_pos - S_neg‖) :=
      (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp
        hS_top
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hS_dist.eventually (Ioi_mem_nhds (a := Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)) (by linarith)))
    exact ⟨S, hS_ic, fun τ ↦ hS₀_norm (τ + τ₀),
      by simpa [S, Metric.mem_ball, dist_eq_norm] using hτ₀,
      ⟨max N 1, by positivity, (hN (max N 1) (le_max_left _ _)).le⟩, hS_top⟩
  · intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hS₀_top ε hε
    let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦ S₀ (τ + M)
    have hS_ic : IsIntegralCurve S (fun _ ↦ linearSpinVF γ R) := fun τ ↦ by
      simpa [S, Function.comp_def] using (hS₀_ic (τ + M)).scomp τ ((hasDerivAt_id' τ).add_const M)
    have hS_ne : S 0 ≠ S_pos := fun heq ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) heq
      simp only [S, zero_add, S_pos, Fin.isValue, Matrix.cons_val] at h0
      exact hS₀_ne0 M h0
    exact ⟨S, hS_ic, fun τ ↦ hS₀_norm (τ + M), hS_ne,
      fun τ hτ ↦ by simpa [S, S_pos, dist_eq_norm] using hM (τ + M) (by linarith),
      hS₀_top.comp (tendsto_atTop_add_const_right atTop M tendsto_id)⟩

/-- **Repaired supercritical node stability (L336–340)**: for `γ > 0`, `R > γ⁻¹`, `S_-` is the
unstable node (`+ν id`), `S_+` is the stable node (`-ν id`), and for every azimuth `θ` the
explicit polar trajectory flows from `S_-` (`τ → -∞`) to `S_+` (`τ → +∞`). -/
theorem linearDimer_largeR_node_stability_repaired {γ R : ℝ} (hγ : 0 < γ) (hR : γ⁻¹ < R) :
    let ν : ℝ := Real.sqrt (γ ^ 2 * R ^ 2 - 1)
    let S_neg : EuclideanSpace ℝ (Fin 3) := !₂[0, -γ⁻¹, -Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)]
    let S_pos : EuclideanSpace ℝ (Fin 3) := !₂[0, -γ⁻¹, Real.sqrt (R ^ 2 - γ⁻¹ ^ 2)]
    0 < ν ∧
    (∀ v : EuclideanSpace ℝ (Fin 3), ⟪S_neg, v⟫_ℝ = 0 →
      fderiv ℝ (linearSpinVF γ R) S_neg v = ν • v) ∧
    (∀ v : EuclideanSpace ℝ (Fin 3), ⟪S_pos, v⟫_ℝ = 0 →
      fderiv ℝ (linearSpinVF γ R) S_pos v = (-ν) • v) ∧
    (∀ θ : ℝ, ∃ K : ℝ → ℝ, (∀ τ : ℝ, 0 < K τ) ∧
      let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦
        !₂[(linearPolarToSpin γ (Real.log (K τ)) θ).1,
           (linearPolarToSpin γ (Real.log (K τ)) θ).2, γ⁻¹ * (deriv K τ / K τ)]
      IsIntegralCurve S (fun _ ↦ linearSpinVF γ R) ∧ (∀ τ : ℝ, ‖S τ‖ = R) ∧
      Tendsto S atBot (𝓝 S_neg) ∧ Tendsto S atTop (𝓝 S_pos)) := by
  intro ν S_neg S_pos
  have hγR : 1 < γ * R := by
    calc 1 = γ * γ⁻¹ := (mul_inv_cancel₀ hγ.ne').symm
      _ < γ * R := mul_lt_mul_of_pos_left hR hγ
  have hν_pos : 0 < ν := Real.sqrt_pos.mpr (by nlinarith)
  obtain ⟨-, hln_t, -, hlp_t⟩ := fderiv_linearSpinVF_nodes hγ hR
  refine ⟨hν_pos, hln_t, hlp_t, fun θ ↦ ?_⟩
  set A : ℝ := γ / (2 * ν) * Real.sqrt (Real.sin θ ^ 2 / ν ^ 2 + 1)
  have hAB : A * A = (γ ^ 2 / (4 * ν ^ 2)) * (Real.sin θ ^ 2 / ν ^ 2 + 1) := by
    have hsq := Real.sq_sqrt (show 0 ≤ Real.sin θ ^ 2 / ν ^ 2 + 1 by positivity)
    dsimp [A]; rw [← sq, mul_pow, hsq]; ring
  obtain ⟨hK_pos, -, -, hS_ic, hS_norm, hS_top, hS_bot⟩ :=
    linearDimerK_largeR_sol hγ hR (by positivity) (by positivity) hAB (θ := θ)
  exact ⟨_, hK_pos, hS_ic, hS_norm, hS_bot, hS_top⟩

/-- **Ostensible paradox resolution (L351–358)**: no function `Θ : ℝ × ℝ → ℝ` continuous at
`(0, -γ⁻¹)` can agree with the azimuthal angle `θ` (even modulo `2π`, i.e., `cos ∘ Θ = cos θ`)
along the polar rays `linearPolarToSpin γ η θ`. -/
theorem no_continuous_polarAngle_at_pole (γ : ℝ) (Θ : ℝ × ℝ → ℝ)
    (hcont : ContinuousAt Θ (0, -γ⁻¹)) :
    ¬ (∀ η θ : ℝ, Real.cos (Θ (linearPolarToSpin γ η θ)) = Real.cos θ) := by
  intro hagree
  have hexp : Tendsto (fun η : ℝ ↦ Real.exp (-η)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hlim0 : Tendsto (fun η : ℝ ↦ linearPolarToSpin γ η 0) atTop (𝓝 (0, -γ⁻¹)) := by
    simpa [linearPolarToSpin_apply] using
      hexp.prodMk_nhds (tendsto_const_nhds (x := -γ⁻¹))
  have hlim1 : Tendsto (fun η : ℝ ↦ linearPolarToSpin γ η (Real.pi / 2)) atTop (𝓝 (0, -γ⁻¹)) :=
    by
      simpa [linearPolarToSpin_apply] using
        (tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds
          ((tendsto_const_nhds (x := -γ⁻¹)).add hexp)
  have hcos_cont := Real.continuous_cos.continuousAt.comp hcont
  have ht0 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 (Real.cos (Θ (0, -γ⁻¹)))) :=
    (hcos_cont.tendsto.comp hlim0).congr fun η ↦ by
      dsimp only [Function.comp_apply]; rw [hagree η 0, Real.cos_zero]
  have ht1 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 (Real.cos (Θ (0, -γ⁻¹)))) :=
    (hcos_cont.tendsto.comp hlim1).congr fun η ↦ by
      dsimp only [Function.comp_apply]; rw [hagree η (Real.pi / 2), Real.cos_pi_div_two]
  have h01 : (1 : ℝ) = 0 :=
    (tendsto_const_nhds_iff.mp ht0).trans (tendsto_const_nhds_iff.mp ht1).symm
  norm_num at h01

/-- Ray-specialization of `no_continuous_polarAngle_at_pole`: no function `Θ : ℝ × ℝ → ℝ`
continuous at `(0, -γ⁻¹)` can take distinct constant values `a ≠ b` on the positive horizontal
ray `{(r, -γ⁻¹) | r > 0}` and positive vertical ray `{(0, -γ⁻¹ + r) | r > 0}`. -/
theorem no_continuous_ray_angle_at_pole (γ a b : ℝ) (hab : a ≠ b) (Θ : ℝ × ℝ → ℝ)
    (hcont : ContinuousAt Θ (0, -γ⁻¹))
    (h0 : ∀ r : ℝ, 0 < r → Θ (r, -γ⁻¹) = a)
    (h1 : ∀ r : ℝ, 0 < r → Θ (0, -γ⁻¹ + r) = b) : False := by
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuousAt_id.continuousWithinAt.tendsto
  have hlim0 : Tendsto (fun r : ℝ ↦ (r, -γ⁻¹)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ), -γ⁻¹)) :=
    hid.prodMk_nhds (tendsto_const_nhds (x := -γ⁻¹))
  have hlim1 : Tendsto (fun r : ℝ ↦ ((0 : ℝ), -γ⁻¹ + r)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ), -γ⁻¹)) := by
    simpa using (tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds
      ((tendsto_const_nhds (x := -γ⁻¹)).add hid)
  have ht0 : Tendsto (fun _ : ℝ ↦ a) (𝓝[>] (0 : ℝ)) (𝓝 (Θ (0, -γ⁻¹))) :=
    (hcont.tendsto.comp hlim0).congr' (eventually_nhdsWithin_of_forall fun r hr ↦ h0 r hr)
  have ht1 : Tendsto (fun _ : ℝ ↦ b) (𝓝[>] (0 : ℝ)) (𝓝 (Θ (0, -γ⁻¹))) :=
    (hcont.tendsto.comp hlim1).congr' (eventually_nhdsWithin_of_forall fun r hr ↦ h1 r hr)
  exact hab ((tendsto_const_nhds_iff.mp ht0).trans (tendsto_const_nhds_iff.mp ht1).symm)

end LargeRadius

/-! ### 3. Subcritical Sphere `R < γ⁻¹` (L362–391, Erratum 2) -/

section SmallRadius

/-- Equilibria of `linearSpinVF γ R` on the sphere `‖S‖ = R` for `γ > 0`, `0 < R < γ⁻¹`: the
pair of elliptic equilibria `!₂[± R √(1 - γ² R²), -γ R², 0]`. -/
theorem linearSpinVF_smallR_equilibria {γ R : ℝ} (hγ : 0 < γ) (hR0 : 0 < R) (hR : R < γ⁻¹)
    (S : EuclideanSpace ℝ (Fin 3)) :
    (linearSpinVF γ R S = 0 ∧ ‖S‖ = R) ↔
      S = !₂[R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0] ∨
        S = !₂[-R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0] := by
  have hγR : γ * R < 1 := by
    calc γ * R < γ * γ⁻¹ := mul_lt_mul_of_pos_left hR hγ
      _ = 1 := mul_inv_cancel₀ hγ.ne'
  have hsub_pos : 0 < 1 - γ ^ 2 * R ^ 2 := by nlinarith [mul_pos hγ hR0]
  have hsq := Real.sq_sqrt hsub_pos.le
  constructor
  · rintro ⟨hvf, hnorm⟩
    have h2 : S 1 + γ * (R ^ 2 - S 2 ^ 2) = 0 := by
      simpa [linearSpinVF_apply] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hvf
    have hnsq : S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 = R ^ 2 := by rw [euclideanSpace3_norm_sq, hnorm]
    have hS2 : S 2 = 0 := by
      by_contra hS2_ne
      obtain ⟨hS0, hS1⟩ := linearSpinVF_eq_zero_of_S2_ne hγ.ne' hvf hS2_ne
      rw [hS0, hS1] at hnsq
      have hinv_gt : R ^ 2 < γ⁻¹ ^ 2 := by nlinarith [inv_pos.mpr hγ]
      nlinarith [sq_nonneg (S 2)]
    have hS1 : S 1 = -γ * R ^ 2 := by rw [hS2] at h2; linarith
    have hS0_sq : S 0 ^ 2 = (R * Real.sqrt (1 - γ ^ 2 * R ^ 2)) ^ 2 := by
      rw [mul_pow, hsq]; rw [hS1, hS2] at hnsq; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hS0_sq with hpos | hneg
    · left; ext i; fin_cases i <;> simp [hpos, hS1, hS2]
    · right; ext i; fin_cases i <;> simp [hneg, hS1, hS2]
  · rintro (rfl | rfl) <;> refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;> simp [linearSpinVF_apply]
    · exact (sq_eq_sq₀ (norm_nonneg _) hR0.le).mp (by
        rw [← euclideanSpace3_norm_sq]; simp [mul_pow, hsq]; ring)
    · ext i; fin_cases i <;> simp [linearSpinVF_apply]
    · exact (sq_eq_sq₀ (norm_nonneg _) hR0.le).mp (by
        rw [← euclideanSpace3_norm_sq]; simp [mul_pow, hsq]; ring)

/-- **Elliptic center linearization (L363–370)**: at either subcritical equilibrium
`E = !₂[s * R * √(1 - γ² R²), -γ R², 0]` (`s² = 1`, `0 < R ≤ γ⁻¹`), the squared tangent-space
Jacobian `L²` satisfies `L (L v) = -(1 - γ² R²) • v` (`-(ω²) • v`) for every `v` with
`⟪E, v⟫_ℝ = 0`. -/
theorem fderiv_linearSpinVF_smallR_elliptic {γ R s : ℝ} (hγ : 0 < γ) (hR0 : 0 < R)
    (hR : R ≤ γ⁻¹) (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 3))
    (hv : ⟪(!₂[s * R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0] :
      EuclideanSpace ℝ (Fin 3)), v⟫_ℝ = 0) :
    let E : EuclideanSpace ℝ (Fin 3) := !₂[s * R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0]
    let L := fderiv ℝ (linearSpinVF γ R) E
    L (L v) = -(1 - γ ^ 2 * R ^ 2) • v := by
  intro E L
  have hγR : γ * R ≤ 1 := by
    calc γ * R ≤ γ * γ⁻¹ := mul_le_mul_of_nonneg_left hR hγ.le
      _ = 1 := mul_inv_cancel₀ hγ.ne'
  have hsub : 0 ≤ 1 - γ ^ 2 * R ^ 2 := by nlinarith [mul_pos hγ hR0]
  have hsq := Real.sq_sqrt hsub
  rw [PiLp.inner_apply, Fin.sum_univ_three] at hv
  simp only [Fin.isValue, Matrix.cons_val, RCLike.inner_apply, conj_trivial,
    mul_zero, add_zero] at hv
  have hv01 : (1 - γ ^ 2 * R ^ 2) * v 0 -
      γ * (s * R * Real.sqrt (1 - γ ^ 2 * R ^ 2)) * v 1 = 0 := by
    have h := congrArg (fun x ↦ s * R * Real.sqrt (1 - γ ^ 2 * R ^ 2) * x) hv
    have hE0_sq : (s * R * Real.sqrt (1 - γ ^ 2 * R ^ 2)) ^ 2 = R ^ 2 * (1 - γ ^ 2 * R ^ 2) := by
      rw [mul_pow, mul_pow, hs, one_mul, hsq]
    apply mul_left_cancel₀ (pow_ne_zero 2 hR0.ne')
    linear_combination h - v 0 * hE0_sq
  have hL1 : L v = !₂[-γ * (s * R * Real.sqrt (1 - γ ^ 2 * R ^ 2)) * v 2,
      -(1 - γ ^ 2 * R ^ 2) * v 2, v 1] := by
    dsimp [L]; rw [fderiv_linearSpinVF_apply]; ext i; fin_cases i <;> simp [E]; ring
  dsimp [L]; rw [hL1, fderiv_linearSpinVF_apply]; ext i
  fin_cases i <;> simp [E]
  · linear_combination hv01
  · ring

/-- **Angular range for the subcritical sphere (L385–390)**: when `0 < γ`, `0 < R < γ⁻¹`,
`θ ∈ [0, 2π)`, and `(X, Y, Z)` lies on `‖S‖ = R` with `(X, Y) = linearPolarToSpin γ η θ`,
necessarily `sin θ > 0`, `cos² θ ≤ γ² R²`, and `arccos (γ R) ≤ θ ≤ π - arccos (γ R)`;
moreover `Z ≠ 0` implies `cos² θ < γ² R²`, which holds iff
`arccos (γ R) < θ < π - arccos (γ R)`. -/
theorem linearDimer_smallR_theta_range {γ R η θ Z : ℝ}
    (hγ : 0 < γ) (hR0 : 0 < R) (hR : R < γ⁻¹)
    (hθ_range : θ ∈ Set.Ico 0 (2 * Real.pi))
    (hS : (linearPolarToSpin γ η θ).1 ^ 2 + (linearPolarToSpin γ η θ).2 ^ 2 + Z ^ 2 = R ^ 2) :
    0 < Real.sin θ ∧ Real.cos θ ^ 2 ≤ γ ^ 2 * R ^ 2 ∧
    Real.arccos (γ * R) ≤ θ ∧ θ ≤ Real.pi - Real.arccos (γ * R) ∧
    (Z ≠ 0 → Real.cos θ ^ 2 < γ ^ 2 * R ^ 2) ∧
    (Real.cos θ ^ 2 < γ ^ 2 * R ^ 2 ↔
      Real.arccos (γ * R) < θ ∧ θ < Real.pi - Real.arccos (γ * R)) := by
  have hγR_pos : 0 < γ * R := mul_pos hγ hR0
  have hγR_lt : γ * R < 1 := by
    calc γ * R < γ * γ⁻¹ := mul_lt_mul_of_pos_left hR hγ
      _ = 1 := mul_inv_cancel₀ hγ.ne'
  set r : ℝ := Real.exp (-η)
  have hr_pos : 0 < r := Real.exp_pos (-η)
  have hcs := Real.cos_sq_add_sin_sq θ
  have hid : (γ * r - Real.sin θ) ^ 2 + (Real.cos θ ^ 2 - γ ^ 2 * R ^ 2) + γ ^ 2 * Z ^ 2 = 0 :=
    by
      simp only [linearPolarToSpin_apply] at hS
      have hmul := congrArg (fun x ↦ γ ^ 2 * x) hS
      have hinv : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ.ne'
      have hinv2 : γ ^ 2 * γ⁻¹ ^ 2 = 1 := by rw [← mul_pow, hinv, one_pow]
      linear_combination hmul + (1 - γ ^ 2 * r ^ 2) * hcs +
        (2 * γ * r * Real.sin θ) * hinv - hinv2
  have hcos_le : Real.cos θ ^ 2 ≤ γ ^ 2 * R ^ 2 := by
    nlinarith [sq_nonneg (γ * r - Real.sin θ), sq_nonneg (γ * Z)]
  have hsin_pos : 0 < Real.sin θ := by
    have h1 : 0 < 1 - γ ^ 2 * R ^ 2 := by nlinarith
    have h2 : 2 * (γ * r) * Real.sin θ = (γ * r) ^ 2 + (1 - γ ^ 2 * R ^ 2) + γ ^ 2 * Z ^ 2 := by
      linear_combination -hid + hcs
    exact pos_of_mul_pos_right (by
      nlinarith [sq_pos_of_pos (mul_pos hγ hr_pos), sq_nonneg (γ * Z)]) (by positivity)
  have hθ0 : 0 < θ := by
    rcases eq_or_lt_of_le hθ_range.1 with rfl | hlt
    · simp at hsin_pos
    · exact hlt
  have hθpi : θ < Real.pi := by
    by_contra hge
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (le_of_not_gt hge))
      (by linarith [hθ_range.2])
    rw [Real.sin_sub_pi] at hsin_nn; linarith
  have hθ_Icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ0.le, hθpi.le⟩
  have harc_Icc : Real.arccos (γ * R) ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hpiarc_Icc : Real.pi - Real.arccos (γ * R) ∈ Set.Icc 0 Real.pi :=
    ⟨sub_nonneg.mpr (Real.arccos_le_pi _), sub_le_self _ (Real.arccos_nonneg _)⟩
  have hcos_arc : Real.cos (Real.arccos (γ * R)) = γ * R :=
    Real.cos_arccos (by linarith) hγR_lt.le
  have hcos_piarc : Real.cos (Real.pi - Real.arccos (γ * R)) = -(γ * R) := by
    rw [Real.cos_pi_sub, hcos_arc]
  have hcos_bd : -(γ * R) ≤ Real.cos θ ∧ Real.cos θ ≤ γ * R := by
    have h1 : |Real.cos θ| ≤ |γ * R| := sq_le_sq.mp (by rw [mul_pow]; exact hcos_le)
    rw [abs_of_pos hγR_pos] at h1; exact abs_le.mp h1
  have harc_le : Real.arccos (γ * R) ≤ θ :=
    (Real.strictAntiOn_cos.le_iff_ge hθ_Icc harc_Icc).mp
      (show Real.cos θ ≤ Real.cos (Real.arccos (γ * R)) from hcos_arc.symm ▸ hcos_bd.2)
  have hle_piarc : θ ≤ Real.pi - Real.arccos (γ * R) :=
    (Real.strictAntiOn_cos.le_iff_ge hpiarc_Icc hθ_Icc).mp
      (show Real.cos (Real.pi - Real.arccos (γ * R)) ≤ Real.cos θ from
        hcos_piarc.symm ▸ hcos_bd.1)
  have hZ_strict : Z ≠ 0 → Real.cos θ ^ 2 < γ ^ 2 * R ^ 2 := fun hZ ↦ by
    have hZ_pos : 0 < γ ^ 2 * Z ^ 2 := mul_pos (sq_pos_of_pos hγ) (sq_pos_iff.mpr hZ)
    nlinarith [sq_nonneg (γ * r - Real.sin θ)]
  have hstrict_iff : Real.cos θ ^ 2 < γ ^ 2 * R ^ 2 ↔
      Real.arccos (γ * R) < θ ∧ θ < Real.pi - Real.arccos (γ * R) := by
    have hlt_abs : Real.cos θ ^ 2 < γ ^ 2 * R ^ 2 ↔
        -(γ * R) < Real.cos θ ∧ Real.cos θ < γ * R := by
      have h := sq_lt_sq (a := Real.cos θ) (b := γ * R)
      rw [abs_of_pos hγR_pos, abs_lt, mul_pow] at h
      exact h
    refine hlt_abs.trans ?_
    rw [and_comm]
    refine and_congr ?_ ?_
    · have h1 := Real.strictAntiOn_cos.lt_iff_gt hθ_Icc harc_Icc
      rw [hcos_arc] at h1; exact h1
    · have h2 := Real.strictAntiOn_cos.lt_iff_gt hpiarc_Icc hθ_Icc
      rw [hcos_piarc] at h2; exact h2
  exact ⟨hsin_pos, hcos_le, harc_le, hle_piarc, hZ_strict, hstrict_iff⟩

/-- **Erratum 2 disproof (L380, `\eqref{AqA}` missing `ω⁻¹` factor)**: for any `γ > 0`,
`0 < R < γ⁻¹`, and `cos² θ < γ² R²`, the verbatim amplitude
`A_paper = (γ / ω) √(γ² R² - cos² θ)` produces `K_paper(τ) = A_paper cos(ω τ) + (γ / ω²) sin θ`
which fails `\eqref{qua}` for EVERY `τ : ℝ`, leaving a strictly negative constant residual
`γ² (γ² R² - cos² θ) (1 - ω⁻²) < 0`. -/
theorem linearDimer_smallR_verbatim_amplitude_disproof {γ R θ : ℝ}
    (hγ : 0 < γ) (hR0 : 0 < R) (hR : R < γ⁻¹) (hθ : Real.cos θ ^ 2 < γ ^ 2 * R ^ 2) :
    let ω : ℝ := Real.sqrt (1 - γ ^ 2 * R ^ 2)
    let A_paper : ℝ := (γ / ω) * Real.sqrt (γ ^ 2 * R ^ 2 - Real.cos θ ^ 2)
    let K_paper : ℝ → ℝ := fun τ ↦ A_paper * Real.cos (ω * τ) + (γ / ω ^ 2) * Real.sin θ
    ∀ τ : ℝ,
      (deriv K_paper τ) ^ 2 - (γ ^ 2 * R ^ 2 - 1) * K_paper τ ^ 2 -
          2 * γ * Real.sin θ * K_paper τ + γ ^ 2 =
        γ ^ 2 * (γ ^ 2 * R ^ 2 - Real.cos θ ^ 2) * (1 - ω⁻¹ ^ 2) ∧
      (deriv K_paper τ) ^ 2 - (γ ^ 2 * R ^ 2 - 1) * K_paper τ ^ 2 -
          2 * γ * Real.sin θ * K_paper τ + γ ^ 2 < 0 := by
  intro ω A_paper K_paper τ
  have hγR_lt : γ * R < 1 := by
    calc γ * R < γ * γ⁻¹ := mul_lt_mul_of_pos_left hR hγ
      _ = 1 := mul_inv_cancel₀ hγ.ne'
  have hsub_pos : 0 < 1 - γ ^ 2 * R ^ 2 := by nlinarith [mul_pos hγ hR0]
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hsub_pos
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  have hω_sq := Real.sq_sqrt hsub_pos.le
  have hω_lt1 : ω < 1 := by
    have : ω ^ 2 < 1 ^ 2 := by rw [hω_sq]; nlinarith
    nlinarith
  have hrad := Real.sq_sqrt (sub_nonneg.mpr hθ.le)
  have hK_deriv : HasDerivAt K_paper (-A_paper * ω * Real.sin (ω * τ)) τ :=
    ((((hasDerivAt_id' τ).const_mul ω).cos.const_mul A_paper).add_const _).congr_deriv (by ring)
  have hcs_τ := Real.cos_sq_add_sin_sq (ω * τ); have hcs_θ := Real.cos_sq_add_sin_sq θ
  have hA_sq : A_paper ^ 2 = γ ^ 2 * (γ ^ 2 * R ^ 2 - Real.cos θ ^ 2) / ω ^ 2 := by
    dsimp [A_paper]; rw [mul_pow, div_pow, hrad]; ring
  have hres : (deriv K_paper τ) ^ 2 - (γ ^ 2 * R ^ 2 - 1) * K_paper τ ^ 2 -
      2 * γ * Real.sin θ * K_paper τ + γ ^ 2 =
      γ ^ 2 * (γ ^ 2 * R ^ 2 - Real.cos θ ^ 2) * (1 - ω⁻¹ ^ 2) := by
    rw [hK_deriv.deriv, show γ ^ 2 * R ^ 2 - 1 = -ω ^ 2 by linarith]
    dsimp [K_paper]
    have h1 : (-A_paper * ω * Real.sin (ω * τ)) ^ 2 -
        (-ω ^ 2) * (A_paper * Real.cos (ω * τ) + γ / ω ^ 2 * Real.sin θ) ^ 2 -
        2 * γ * Real.sin θ * (A_paper * Real.cos (ω * τ) + γ / ω ^ 2 * Real.sin θ) + γ ^ 2 =
        A_paper ^ 2 * ω ^ 2 * (Real.cos (ω * τ) ^ 2 + Real.sin (ω * τ) ^ 2) +
          γ ^ 2 * (1 - Real.sin θ ^ 2 / ω ^ 2) := by field_simp [hω_ne]; ring
    rw [h1, hcs_τ, mul_one, hA_sq, show Real.sin θ ^ 2 = ω ^ 2 + (γ ^ 2 * R ^ 2 - Real.cos θ ^ 2)
      by linear_combination hcs_θ - hω_sq]
    field_simp [hω_ne]; ring
  have hneg : γ ^ 2 * (γ ^ 2 * R ^ 2 - Real.cos θ ^ 2) * (1 - ω⁻¹ ^ 2) < 0 := by
    have hinv_gt : 1 < ω⁻¹ := (one_lt_inv₀ hω_pos).mpr hω_lt1
    exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hγ) (sub_pos.mpr hθ)) (by nlinarith)
  exact ⟨hres, hres ▸ hneg⟩

/-- **Repaired subcritical periodic solutions (L371–382)**: for `γ > 0`, `0 < R < γ⁻¹`,
`sin θ > 0`, and `cos² θ ≤ γ² R²`, with `ω = √(1 - γ² R²) > 0` and repaired amplitude
`A = (γ / ω²) √(γ² R² - cos² θ)`, `K(τ) = A cos(ω τ) + (γ / ω²) sin θ` is strictly positive,
solves `\eqref{qua}` and `\eqref{2order}`, is `(2π / ω)`-periodic, and induces a
`(2π / ω)`-periodic integral curve of `linearSpinVF γ R` on `‖S τ‖ = R`. -/
theorem linearDimer_smallR_periodic_solution {γ R θ : ℝ}
    (hγ : 0 < γ) (hR0 : 0 < R) (hR : R < γ⁻¹)
    (hsin : 0 < Real.sin θ) (hcos : Real.cos θ ^ 2 ≤ γ ^ 2 * R ^ 2) :
    let ω : ℝ := Real.sqrt (1 - γ ^ 2 * R ^ 2)
    let A : ℝ := (γ / ω ^ 2) * Real.sqrt (γ ^ 2 * R ^ 2 - Real.cos θ ^ 2)
    let K : ℝ → ℝ := fun τ ↦ A * Real.cos (ω * τ) + (γ / ω ^ 2) * Real.sin θ
    let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦
      !₂[(linearPolarToSpin γ (Real.log (K τ)) θ).1,
         (linearPolarToSpin γ (Real.log (K τ)) θ).2, γ⁻¹ * (deriv K τ / K τ)]
    0 < ω ∧ (∀ τ : ℝ, 0 < K τ) ∧
    (∀ τ : ℝ, (deriv K τ) ^ 2 - (γ ^ 2 * R ^ 2 - 1) * K τ ^ 2 -
      2 * γ * Real.sin θ * K τ + γ ^ 2 = 0) ∧
    (∀ τ : ℝ, HasDerivAt (deriv K) ((γ ^ 2 * R ^ 2 - 1) * K τ + γ * Real.sin θ) τ) ∧
    (∀ τ : ℝ, K (τ + 2 * Real.pi / ω) = K τ) ∧
    IsIntegralCurve S (fun _ ↦ linearSpinVF γ R) ∧ (∀ τ : ℝ, ‖S τ‖ = R) ∧
    (∀ τ : ℝ, S (τ + 2 * Real.pi / ω) = S τ) := by
  intro ω A K S
  have hγR_lt : γ * R < 1 := by
    calc γ * R < γ * γ⁻¹ := mul_lt_mul_of_pos_left hR hγ
      _ = 1 := mul_inv_cancel₀ hγ.ne'
  have hsub_pos : 0 < 1 - γ ^ 2 * R ^ 2 := by nlinarith [mul_pos hγ hR0]
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hsub_pos
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  have hω_sq := Real.sq_sqrt hsub_pos.le
  have hcs_θ := Real.cos_sq_add_sin_sq θ
  have hrad_sq := Real.sq_sqrt (sub_nonneg.mpr hcos)
  have hK_pos : ∀ τ : ℝ, 0 < K τ := fun τ ↦ by
    have hrad_lt : Real.sqrt (γ ^ 2 * R ^ 2 - Real.cos θ ^ 2) < Real.sin θ := by
      have habs := sq_lt_sq.mp
        (show Real.sqrt (γ ^ 2 * R ^ 2 - Real.cos θ ^ 2) ^ 2 < Real.sin θ ^ 2 by
          rw [hrad_sq]; linarith)
      rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hsin] at habs
    have hbd : -A ≤ A * Real.cos (ω * τ) := by
      nlinarith [Real.neg_one_le_cos (ω * τ), show 0 ≤ A by positivity]
    have hdiff : 0 < (γ / ω ^ 2) * (Real.sin θ - Real.sqrt (γ ^ 2 * R ^ 2 - Real.cos θ ^ 2)) :=
      mul_pos (by positivity) (sub_pos.mpr hrad_lt)
    dsimp [K, A] at hbd ⊢; linarith
  have hK_deriv : ∀ τ : ℝ, HasDerivAt K (-A * ω * Real.sin (ω * τ)) τ := fun τ ↦
    ((((hasDerivAt_id' τ).const_mul ω).cos.const_mul A).add_const _).congr_deriv (by ring)
  have hderiv_eq : deriv K = fun τ ↦ -A * ω * Real.sin (ω * τ) :=
    funext fun τ ↦ (hK_deriv τ).deriv
  have hqua : ∀ τ : ℝ, (deriv K τ) ^ 2 - (γ ^ 2 * R ^ 2 - 1) * K τ ^ 2 -
      2 * γ * Real.sin θ * K τ + γ ^ 2 = 0 := fun τ ↦ by
    rw [hderiv_eq, show γ ^ 2 * R ^ 2 - 1 = -ω ^ 2 by linarith]
    have hcs_τ := Real.cos_sq_add_sin_sq (ω * τ)
    have hA_sq : A ^ 2 = γ ^ 2 * (γ ^ 2 * R ^ 2 - Real.cos θ ^ 2) / ω ^ 4 := by
      dsimp [A]; rw [mul_pow, div_pow, hrad_sq]; ring
    dsimp [K]
    have h1 : (-A * ω * Real.sin (ω * τ)) ^ 2 -
        (-ω ^ 2) * (A * Real.cos (ω * τ) + γ / ω ^ 2 * Real.sin θ) ^ 2 -
        2 * γ * Real.sin θ * (A * Real.cos (ω * τ) + γ / ω ^ 2 * Real.sin θ) + γ ^ 2 =
        A ^ 2 * ω ^ 2 * (Real.cos (ω * τ) ^ 2 + Real.sin (ω * τ) ^ 2) +
          γ ^ 2 * (1 - Real.sin θ ^ 2 / ω ^ 2) := by field_simp [hω_ne]; ring
    rw [h1, hcs_τ, mul_one, hA_sq, show Real.sin θ ^ 2 = ω ^ 2 + (γ ^ 2 * R ^ 2 - Real.cos θ ^ 2)
      by linear_combination hcs_θ - hω_sq]
    field_simp [hω_ne]; ring
  have hode : ∀ τ : ℝ, HasDerivAt (deriv K) ((γ ^ 2 * R ^ 2 - 1) * K τ + γ * Real.sin θ) τ :=
    fun τ ↦ by
      have hsin_d := (((hasDerivAt_id' τ).const_mul ω).sin).const_mul (-A * ω)
      refine (hsin_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        dsimp only; rw [hderiv_eq])).congr_deriv ?_
      dsimp [K]; rw [show γ ^ 2 * R ^ 2 - 1 = -ω ^ 2 by linarith]; field_simp [hω_ne]; ring
  obtain ⟨hS_ic, hS_norm⟩ := spinCurve_of_linearDimerK hγ.ne' hK_pos
    (fun τ ↦ (hK_deriv τ).differentiableAt) hqua hode hR0.le
  have hK_per : ∀ τ : ℝ, K (τ + 2 * Real.pi / ω) = K τ := fun τ ↦ by
    dsimp [K]; rw [show ω * (τ + 2 * Real.pi / ω) = ω * τ + 2 * Real.pi by field_simp [hω_ne],
      Real.cos_add_two_pi]
  have hS_per : ∀ τ : ℝ, S (τ + 2 * Real.pi / ω) = S τ := fun τ ↦ by
    have hd_per : deriv K (τ + 2 * Real.pi / ω) = deriv K τ := by
      rw [hderiv_eq]; dsimp only
      rw [show ω * (τ + 2 * Real.pi / ω) = ω * τ + 2 * Real.pi by field_simp [hω_ne],
        Real.sin_add_two_pi]
    dsimp [S]; rw [hK_per τ, hd_per]
  exact ⟨hω_pos, hK_pos, hqua, hode, hK_per, hS_ic, hS_norm, hS_per⟩

end SmallRadius

/-! ### 4. Borderline Case `R = γ⁻¹` (L393–403) -/

section BorderlineRadius

/-- Unique equilibrium `!₂[0, -γ⁻¹, 0]` of `linearSpinVF γ γ⁻¹` on `‖S‖ = γ⁻¹` (`γ > 0`). -/
theorem linearSpinVF_borderline_equilibria {γ : ℝ} (hγ : 0 < γ)
    (S : EuclideanSpace ℝ (Fin 3)) :
    (linearSpinVF γ γ⁻¹ S = 0 ∧ ‖S‖ = γ⁻¹) ↔ S = !₂[0, -γ⁻¹, 0] := by
  have hinv_pos : 0 < γ⁻¹ := inv_pos.mpr hγ
  constructor
  · rintro ⟨hvf, hnorm⟩
    have h2 : S 1 + γ * (γ⁻¹ ^ 2 - S 2 ^ 2) = 0 := by
      simpa [linearSpinVF_apply] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hvf
    have hnsq : S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 = γ⁻¹ ^ 2 := by rw [euclideanSpace3_norm_sq, hnorm]
    have hS2 : S 2 = 0 := by
      by_contra hS2_ne
      obtain ⟨hS0, hS1⟩ := linearSpinVF_eq_zero_of_S2_ne hγ.ne' hvf hS2_ne
      rw [hS0, hS1] at hnsq; nlinarith [sq_pos_iff.mpr hS2_ne]
    have hS1 : S 1 = -γ⁻¹ := by
      rw [hS2] at h2
      have : γ * γ⁻¹ ^ 2 = γ⁻¹ := by field_simp [hγ.ne']
      linarith
    have hS0 : S 0 = 0 := by
      rw [hS1, hS2] at hnsq; exact sq_eq_zero_iff.mp (by linarith)
    ext i; fin_cases i <;> simp [hS0, hS1, hS2]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;> simp [linearSpinVF_apply]; field_simp [hγ.ne']; ring
    · exact (sq_eq_sq₀ (norm_nonneg _) hinv_pos.le).mp (by
        rw [← euclideanSpace3_norm_sq]; simp)

private lemma tendsto_quadratic_atTop_atTop {a b c : ℝ} (ha : 0 < a) :
    Tendsto (fun τ : ℝ ↦ a * (τ ^ 2 / 2) + b * τ + c) atTop atTop := by
  rw [show (fun τ : ℝ ↦ a * (τ ^ 2 / 2) + b * τ + c) =
      fun τ ↦ (a / 2) * (τ + b / a) ^ 2 + (c - b ^ 2 / (2 * a)) from
    funext fun τ ↦ by field_simp [ha.ne']; ring]
  exact (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (tendsto_atTop_add_const_right atTop (b / a) tendsto_id)).const_mul_atTop
    (by positivity)).atTop_add tendsto_const_nhds

private lemma tendsto_quadratic_atBot_atTop {a b c : ℝ} (ha : 0 < a) :
    Tendsto (fun τ : ℝ ↦ a * (τ ^ 2 / 2) + b * τ + c) atBot atTop := by
  rw [show (fun τ : ℝ ↦ a * (τ ^ 2 / 2) + b * τ + c) =
      fun τ ↦ (a / 2) * (-(τ + b / a)) ^ 2 + (c - b ^ 2 / (2 * a)) from
    funext fun τ ↦ by field_simp [ha.ne']; ring]
  exact (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (tendsto_neg_atBot_atTop.comp
      (tendsto_atBot_add_const_right atBot (b / a) tendsto_id))).const_mul_atTop
    (by positivity)).atTop_add tendsto_const_nhds

/-- **Borderline homoclinic solution (L393–403, `R = γ⁻¹`)**: for `γ > 0`, `sin θ > 0`, and
any `F : ℝ`, setting `G = (F² + γ²) / (2 γ sin θ)`, `K(τ) = γ sin θ · τ² / 2 + F τ + G` is
strictly positive, solves `\eqref{qua}` and `\eqref{2order}` with `ν² = 0`, and induces a
homoclinic trajectory on `‖S τ‖ = γ⁻¹` converging to `!₂[0, -γ⁻¹, 0]` as `τ → ±∞`. -/
theorem linearDimer_borderline_homoclinic {γ θ F : ℝ} (hγ : 0 < γ) (hsin : 0 < Real.sin θ) :
    let G : ℝ := (F ^ 2 + γ ^ 2) / (2 * γ * Real.sin θ)
    let K : ℝ → ℝ := fun τ ↦ γ * Real.sin θ * (τ ^ 2 / 2) + F * τ + G
    let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦
      !₂[(linearPolarToSpin γ (Real.log (K τ)) θ).1,
         (linearPolarToSpin γ (Real.log (K τ)) θ).2, γ⁻¹ * (deriv K τ / K τ)]
    (∀ τ : ℝ, 0 < K τ) ∧
    (∀ τ : ℝ, (deriv K τ) ^ 2 - 2 * γ * Real.sin θ * K τ + γ ^ 2 = 0) ∧
    (∀ τ : ℝ, HasDerivAt (deriv K) (γ * Real.sin θ) τ) ∧
    IsIntegralCurve S (fun _ ↦ linearSpinVF γ γ⁻¹) ∧ (∀ τ : ℝ, ‖S τ‖ = γ⁻¹) ∧
    Tendsto S atTop (𝓝 !₂[0, -γ⁻¹, 0]) ∧ Tendsto S atBot (𝓝 !₂[0, -γ⁻¹, 0]) := by
  intro G K S
  have ha_pos : 0 < γ * Real.sin θ := mul_pos hγ hsin
  have hK_pos : ∀ τ : ℝ, 0 < K τ := fun τ ↦ by
    have hcsq : 2 * (γ * Real.sin θ) * K τ = (γ * Real.sin θ * τ + F) ^ 2 + γ ^ 2 := by
      dsimp [K, G]; field_simp [ha_pos.ne']; ring
    exact pos_of_mul_pos_right (by rw [hcsq]; positivity) (by positivity)
  have hK_deriv : ∀ τ : ℝ, HasDerivAt K (γ * Real.sin θ * τ + F) τ := fun τ ↦
    (((((hasDerivAt_pow 2 τ).div_const 2).const_mul (γ * Real.sin θ)).add
      ((hasDerivAt_id τ).const_mul F)).add_const G).congr_deriv (by ring)
  have hderiv_eq : deriv K = fun τ ↦ γ * Real.sin θ * τ + F := funext fun τ ↦ (hK_deriv τ).deriv
  have hqua : ∀ τ : ℝ, (deriv K τ) ^ 2 - 2 * γ * Real.sin θ * K τ + γ ^ 2 = 0 := fun τ ↦ by
    rw [hderiv_eq]; dsimp [K, G]; field_simp [ha_pos.ne']; ring
  have hode : ∀ τ : ℝ, HasDerivAt (deriv K) (γ * Real.sin θ) τ := fun τ ↦
    ((((hasDerivAt_id' τ).const_mul (γ * Real.sin θ)).add_const F).congr_deriv
      (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by rw [hderiv_eq])
  have h0_eq : γ ^ 2 * γ⁻¹ ^ 2 - 1 = 0 := by field_simp [hγ.ne']; ring
  obtain ⟨hS_ic, hS_norm⟩ := spinCurve_of_linearDimerK hγ.ne' hK_pos
    (fun τ ↦ (hK_deriv τ).differentiableAt)
    (fun τ ↦ by rw [h0_eq, zero_mul, sub_zero]; exact hqua τ)
    (fun τ ↦ by rw [h0_eq, zero_mul, zero_add]; exact hode τ) (inv_nonneg.mpr hγ.le)
  have hratio_lim : ∀ (l : Filter ℝ), Tendsto (fun τ : ℝ ↦ τ⁻¹) l (𝓝 0) →
      (∀ᶠ τ in l, τ ≠ 0) → Tendsto (fun τ ↦ deriv K τ / K τ) l (𝓝 0) := fun l hinv_l hne_l ↦ by
    have heq : (fun τ ↦ deriv K τ / K τ) =ᶠ[l] (fun τ ↦
        (γ * Real.sin θ * τ⁻¹ + F * τ⁻¹ ^ 2) /
          (γ * Real.sin θ / 2 + F * τ⁻¹ + G * τ⁻¹ ^ 2)) := by
      filter_upwards [hne_l] with τ hτ
      rw [hderiv_eq]; dsimp [K]
      rw [← mul_div_mul_right _ _ (pow_ne_zero 2 (inv_ne_zero hτ))]
      congr 1 <;> field_simp [hτ]
    have hinv2 : Tendsto (fun τ : ℝ ↦ τ⁻¹ ^ 2) l (𝓝 0) := by simpa using hinv_l.pow 2
    have hnum : Tendsto (fun τ ↦ γ * Real.sin θ * τ⁻¹ + F * τ⁻¹ ^ 2) l (𝓝 0) := by
      simpa using (hinv_l.const_mul (γ * Real.sin θ)).add (hinv2.const_mul F)
    have hden : Tendsto (fun τ ↦ γ * Real.sin θ / 2 + F * τ⁻¹ + G * τ⁻¹ ^ 2) l
        (𝓝 (γ * Real.sin θ / 2)) := by
      simpa using ((tendsto_const_nhds (x := γ * Real.sin θ / 2)).add (hinv_l.const_mul F)).add
        (hinv2.const_mul G)
    simpa using (hnum.div hden (by positivity)).congr' (EventuallyEq.symm heq)
  have hS_top : Tendsto S atTop (𝓝 !₂[0, -γ⁻¹, 0]) := by
    simpa [S] using tendsto_spinCurve_of_K (γ := γ) (θ := θ) hK_pos
      (tendsto_inv_atTop_zero.comp (tendsto_quadratic_atTop_atTop ha_pos))
      (hratio_lim atTop tendsto_inv_atTop_zero (eventually_ne_atTop 0))
  have hS_bot : Tendsto S atBot (𝓝 !₂[0, -γ⁻¹, 0]) := by
    simpa [S] using tendsto_spinCurve_of_K (γ := γ) (θ := θ) hK_pos
      (tendsto_inv_atTop_zero.comp (tendsto_quadratic_atBot_atTop ha_pos))
      (hratio_lim atBot tendsto_inv_atBot_zero (eventually_ne_atBot 0))
  exact ⟨hK_pos, hqua, hode, hS_ic, hS_norm, hS_top, hS_bot⟩

end BorderlineRadius

/-! ### 5. Reconstruction of `(u, v)` from Spin Trajectories `(X, Y, Z)` (L405–413) -/

section SpinReconstruction

private lemma reconstruct_phase_identity {γ R : ℝ} {S : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : IsIntegralCurve S (fun _ ↦ linearSpinVF γ R))
    (hnorm : ∀ τ : ℝ, ‖S τ‖ = R) (hpos : ∀ τ : ℝ, 0 < R + S τ 2 ∧ 0 < R - S τ 2)
    {u₀ v₀ : ℂ} (hu₀ : Complex.normSq u₀ = R + S 0 2) (hv₀ : Complex.normSq v₀ = R - S 0 2)
    (huv₀ : star u₀ * v₀ = ⟨S 0 0, -S 0 1⟩) :
    let ψ₁ : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * ∫ τ' in (0 : ℝ)..τ, S τ' 0 / (R + S τ' 2)
    let ψ₂ : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * ∫ τ' in (0 : ℝ)..τ, S τ' 0 / (R - S τ' 2)
    ∀ τ : ℝ, (S τ 0 : ℂ) - Complex.I * (S τ 1 : ℂ) =
      (Real.sqrt (R ^ 2 - S τ 2 ^ 2) : ℂ) *
        Complex.exp (Complex.I * ((ψ₂ τ - ψ₁ τ : ℝ) : ℂ)) *
        (star (u₀ / (‖u₀‖ : ℂ)) * (v₀ / (‖v₀‖ : ℂ))) := by
  intro ψ₁ ψ₂ τ
  have hS_cont := hS.continuous
  have hS0_cont := (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0).continuous.comp hS_cont
  have hS2_cont := (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2).continuous.comp hS_cont
  have hψ₁_d : ∀ s : ℝ, HasDerivAt ψ₁ ((1 / 2 : ℝ) * (S s 0 / (R + S s 2))) s := fun s ↦
    ((hS0_cont.div (continuous_const.add hS2_cont)
      fun x ↦ (hpos x).1.ne').integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul _
  have hψ₂_d : ∀ s : ℝ, HasDerivAt ψ₂ ((1 / 2 : ℝ) * (S s 0 / (R - S s 2))) s := fun s ↦
    ((hS0_cont.div (continuous_const.sub hS2_cont)
      fun x ↦ (hpos x).2.ne').integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul _
  have hxy_sq : ∀ s : ℝ, S s 0 ^ 2 + S s 1 ^ 2 = R ^ 2 - S s 2 ^ 2 := fun s ↦ by
    have hnsq := congrArg (· ^ 2) (hnorm s)
    rw [← euclideanSpace3_norm_sq] at hnsq; linarith
  have hR2_pos : ∀ s : ℝ, 0 < R ^ 2 - S s 2 ^ 2 := fun s ↦ by
    rw [show R ^ 2 - S s 2 ^ 2 = (R + S s 2) * (R - S s 2) by ring]
    exact mul_pos (hpos s).1 (hpos s).2
  let T : ℝ → ℂ := fun s ↦ (S s 0 : ℂ) - Complex.I * (S s 1 : ℂ)
  let A : ℝ → ℝ := fun s ↦ (Real.sqrt (R ^ 2 - S s 2 ^ 2))⁻¹
  let E : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * ((ψ₂ s - ψ₁ s : ℝ) : ℂ))
  let M : ℝ → ℂ := fun s ↦ T s * (A s : ℂ) * E s
  have hM_d : ∀ s : ℝ, HasDerivAt M 0 s := fun s ↦ by
    have hcomp := hasDerivAt_euclideanSpace_iff.mp (hS s)
    have h0d := hcomp 0; have h1d := hcomp 1; have h2d := hcomp 2
    simp only [linearSpinVF_apply, Fin.isValue, Matrix.cons_val] at h0d h1d h2d
    have hTd : HasDerivAt T ((-(γ * S s 2 : ℝ) : ℂ) * T s + Complex.I * (S s 2 : ℂ)) s := by
      refine ((hasDerivAt_ofReal_comp h0d).sub
        ((hasDerivAt_ofReal_comp h1d).const_mul Complex.I)).congr_deriv ?_
      dsimp [T]; push_cast; ring
    have hrad_d : HasDerivAt (fun t ↦ R ^ 2 - S t 2 ^ 2)
        (-2 * S s 2 * (S s 1 + γ * (R ^ 2 - S s 2 ^ 2))) s := by
      refine ((h2d.pow 2).const_sub (R ^ 2)).congr_deriv ?_; simp [Nat.cast_ofNat]
    have hsqrt_ne : Real.sqrt (R ^ 2 - S s 2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hR2_pos s)).ne'
    have hAd_real : HasDerivAt A
        ((S s 2 * (S s 1 + γ * (R ^ 2 - S s 2 ^ 2)) / (R ^ 2 - S s 2 ^ 2)) * A s) s := by
      refine ((hrad_d.sqrt (hR2_pos s).ne').inv hsqrt_ne).congr_deriv ?_
      dsimp [A]; rw [Real.sq_sqrt (hR2_pos s).le]
      field_simp [hsqrt_ne, (hR2_pos s).ne']
    have hAd := hasDerivAt_ofReal_comp hAd_real
    have hψ_d : HasDerivAt (fun t ↦ ψ₂ t - ψ₁ t) (S s 0 * S s 2 / (R ^ 2 - S s 2 ^ 2)) s := by
      refine ((hψ₂_d s).sub (hψ₁_d s)).congr_deriv ?_
      have h1 := (hpos s).1.ne'; have h2 := (hpos s).2.ne'; have h3 := (hR2_pos s).ne'
      field_simp [h1, h2, h3]; ring
    have hEd := ((hasDerivAt_ofReal_comp hψ_d).const_mul (-Complex.I)).cexp.congr_deriv
      (mul_comm _ _)
    refine ((hTd.mul (hAd.mul hEd)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp [M]; ring)).congr_deriv ?_
    have hR2C : ((R ^ 2 - S s 2 ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hR2_pos s).ne'
    have hxyC : (S s 0 : ℂ) ^ 2 + (S s 1 : ℂ) ^ 2 = (R : ℂ) ^ 2 - (S s 2 : ℂ) ^ 2 := by
      exact_mod_cast hxy_sq s
    have hnum_zero :
        (((-(γ * S s 2 : ℝ) : ℂ) * T s + Complex.I * (S s 2 : ℂ)) *
            ((R ^ 2 - S s 2 ^ 2 : ℝ) : ℂ) +
          T s * ((S s 2 * (S s 1 + γ * (R ^ 2 - S s 2 ^ 2)) : ℝ) : ℂ) +
          T s * (-Complex.I * ((S s 0 * S s 2 : ℝ) : ℂ))) = 0 := by
      dsimp [T]; push_cast; rw [← hxyC]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (S s 0 : ℂ) * (S s 1 : ℂ) * (S s 2 : ℂ) * hI
    have hmul_eq :
        ((R ^ 2 - S s 2 ^ 2 : ℝ) : ℂ) *
          (((-(γ * S s 2 : ℝ) : ℂ) * T s + Complex.I * (S s 2 : ℂ)) * ((A s : ℂ) * E s) +
            T s * (((S s 2 * (S s 1 + γ * (R ^ 2 - S s 2 ^ 2)) / (R ^ 2 - S s 2 ^ 2) *
                A s : ℝ) : ℂ) * E s +
              (A s : ℂ) * (-Complex.I * ((S s 0 * S s 2 / (R ^ 2 - S s 2 ^ 2) : ℝ) : ℂ) *
                E s))) = 0 := by
      have hR2C' : (R : ℂ) ^ 2 - (S s 2 : ℂ) ^ 2 ≠ 0 := by push_cast at hR2C; exact hR2C
      have hprod_eq :
          (((-(γ * S s 2 : ℝ) : ℂ) * T s + Complex.I * (S s 2 : ℂ)) * ((A s : ℂ) * E s) +
            T s * (((S s 2 * (S s 1 + γ * (R ^ 2 - S s 2 ^ 2)) / (R ^ 2 - S s 2 ^ 2) *
                A s : ℝ) : ℂ) * E s +
              (A s : ℂ) * (-Complex.I * ((S s 0 * S s 2 / (R ^ 2 - S s 2 ^ 2) : ℝ) : ℂ) *
                E s))) * ((R ^ 2 - S s 2 ^ 2 : ℝ) : ℂ) =
          ((((-(γ * S s 2 : ℝ) : ℂ) * T s + Complex.I * (S s 2 : ℂ)) *
              ((R ^ 2 - S s 2 ^ 2 : ℝ) : ℂ) +
            T s * ((S s 2 * (S s 1 + γ * (R ^ 2 - S s 2 ^ 2)) : ℝ) : ℂ) +
            T s * (-Complex.I * ((S s 0 * S s 2 : ℝ) : ℂ))) * ((A s : ℂ) * E s)) := by
        push_cast; field_simp [hR2C']; ring
      rw [mul_comm ((R ^ 2 - S s 2 ^ 2 : ℝ) : ℂ), hprod_eq, hnum_zero, zero_mul]
    exact mul_left_cancel₀ hR2C (hmul_eq.trans (mul_zero _).symm)
  have hu₀_norm : ‖u₀‖ = Real.sqrt (R + S 0 2) := (sq_eq_sq₀ (norm_nonneg _)
    (Real.sqrt_nonneg _)).mp (by
      rw [← Complex.normSq_eq_norm_sq, hu₀, Real.sq_sqrt (hpos 0).1.le])
  have hv₀_norm : ‖v₀‖ = Real.sqrt (R - S 0 2) := (sq_eq_sq₀ (norm_nonneg _)
    (Real.sqrt_nonneg _)).mp (by
      rw [← Complex.normSq_eq_norm_sq, hv₀, Real.sq_sqrt (hpos 0).2.le])
  have hnorm_uv₀ : ‖u₀‖ * ‖v₀‖ = Real.sqrt (R ^ 2 - S 0 2 ^ 2) := by
    rw [hu₀_norm, hv₀_norm, ← Real.sqrt_mul (hpos 0).1.le]; congr 1; ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hM_d s).differentiableAt)
    (fun s ↦ (hM_d s).deriv) τ 0
  have hM0 : M 0 = star (u₀ / (‖u₀‖ : ℂ)) * (v₀ / (‖v₀‖ : ℂ)) := by
    have hT0 : T 0 = star u₀ * v₀ := by rw [huv₀]; apply Complex.ext <;> simp [T]
    dsimp [M, A, E]; rw [show ψ₁ 0 = 0 by simp [ψ₁], show ψ₂ 0 = 0 by simp [ψ₂]]
    rw [map_div₀, Complex.conj_ofReal, ← Complex.star_def]
    simp only [sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      hT0, ← hnorm_uv₀]
    push_cast; ring
  have hsqrt_ne : (Real.sqrt (R ^ 2 - S τ 2 ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hR2_pos τ)).ne'
  rw [← hM0, ← hconst]; dsimp [M, A, E]
  have he : Complex.exp (-Complex.I * ((ψ₂ τ - ψ₁ τ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((ψ₂ τ - ψ₁ τ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * ((ψ₂ τ - ψ₁ τ : ℝ) : ℂ) +
      Complex.I * ((ψ₂ τ - ψ₁ τ : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
  calc T τ = T τ * ((Real.sqrt (R ^ 2 - S τ 2 ^ 2) : ℂ)⁻¹ * (Real.sqrt (R ^ 2 - S τ 2 ^ 2) : ℂ)) *
          (Complex.exp (-Complex.I * ((ψ₂ τ - ψ₁ τ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((ψ₂ τ - ψ₁ τ : ℝ) : ℂ))) := by
        rw [inv_mul_cancel₀ hsqrt_ne, he, mul_one, mul_one]
    _ = _ := by push_cast; ring

/-- **Dimer amplitude reconstruction from Bloch-sphere spin trajectories (L405–413)**: given
any global solution `S(τ)` of `linearSpinVF γ R` on `‖S τ‖ = R` staying away from the poles
(`0 < R + S τ 2` and `0 < R - S τ 2` for all `τ`), and initial amplitudes `u₀, v₀ : ℂ`
matching `S 0` (`stokesVector (u₀, v₀) = S 0`), the integral-phase reconstruction
`u(t) = √(R + Z(2t)) exp(i φ₁(t)) (u₀ / ‖u₀‖)`,
`v(t) = √(R - Z(2t)) exp(i φ₂(t)) (v₀ / ‖v₀‖)` solves `linearDimerVF γ` globally and satisfies
`stokesVector (u (τ / 2), v (τ / 2)) = S τ` for every `τ : ℝ`. -/
theorem linearDimer_reconstruct_from_spin {γ R : ℝ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : IsIntegralCurve S (fun _ ↦ linearSpinVF γ R)) (hnorm : ∀ τ : ℝ, ‖S τ‖ = R)
    (hpos : ∀ τ : ℝ, 0 < R + S τ 2 ∧ 0 < R - S τ 2)
    {u₀ v₀ : ℂ} (hu₀ : Complex.normSq u₀ = R + S 0 2) (hv₀ : Complex.normSq v₀ = R - S 0 2)
    (huv₀ : star u₀ * v₀ = ⟨S 0 0, -S 0 1⟩) :
    let φ₁ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ∫ τ' in (0 : ℝ)..(2 * t), S τ' 0 / (R + S τ' 2)
    let φ₂ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ∫ τ' in (0 : ℝ)..(2 * t), S τ' 0 / (R - S τ' 2)
    let u : ℝ → ℂ := fun t ↦
      (Real.sqrt (R + S (2 * t) 2) : ℂ) * Complex.exp (Complex.I * (φ₁ t : ℂ)) *
        (u₀ / (‖u₀‖ : ℂ))
    let v : ℝ → ℂ := fun t ↦
      (Real.sqrt (R - S (2 * t) 2) : ℂ) * Complex.exp (Complex.I * (φ₂ t : ℂ)) *
        (v₀ / (‖v₀‖ : ℂ))
    IsIntegralCurve (fun t ↦ (u t, v t)) (fun _ ↦ linearDimerVF γ) ∧
    ∀ τ : ℝ, stokesVector (u (τ / 2), v (τ / 2)) = S τ := by
  intro φ₁ φ₂ u v
  have hS_cont := hS.continuous
  have hS0_cont := (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0).continuous.comp hS_cont
  have hS2_cont := (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2).continuous.comp hS_cont
  let ψ₁ : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * ∫ τ' in (0 : ℝ)..τ, S τ' 0 / (R + S τ' 2)
  let ψ₂ : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * ∫ τ' in (0 : ℝ)..τ, S τ' 0 / (R - S τ' 2)
  have hψ₁_d : ∀ τ : ℝ, HasDerivAt ψ₁ ((1 / 2 : ℝ) * (S τ 0 / (R + S τ 2))) τ := fun τ ↦
    ((hS0_cont.div (continuous_const.add hS2_cont)
      fun x ↦ (hpos x).1.ne').integral_hasStrictDerivAt 0 τ).hasDerivAt.const_mul _
  have hψ₂_d : ∀ τ : ℝ, HasDerivAt ψ₂ ((1 / 2 : ℝ) * (S τ 0 / (R - S τ 2))) τ := fun τ ↦
    ((hS0_cont.div (continuous_const.sub hS2_cont)
      fun x ↦ (hpos x).2.ne').integral_hasStrictDerivAt 0 τ).hasDerivAt.const_mul _
  have hT_eq := reconstruct_phase_identity hS hnorm hpos hu₀ hv₀ huv₀
  have hstokes : ∀ τ : ℝ, stokesVector (u (τ / 2), v (τ / 2)) = S τ := fun τ ↦ by
    have h2 : 2 * (τ / 2) = τ := by ring
    have hφ₁ : φ₁ (τ / 2) = ψ₁ τ := by simp [φ₁, ψ₁, h2]
    have hφ₂ : φ₂ (τ / 2) = ψ₂ τ := by simp [φ₂, ψ₂, h2]
    have hnu : Complex.normSq (u (τ / 2)) = R + S τ 2 := by
      dsimp [u]; rw [h2, hφ₁, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
        Real.sq_sqrt (hpos τ).1.le]
      rw [Complex.normSq_eq_norm_sq, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow,
        Complex.normSq_div, Complex.normSq_ofReal, ← sq, ← Complex.normSq_eq_norm_sq,
        div_self (hu₀ ▸ (hpos 0).1).ne', mul_one, mul_one]
    have hnv : Complex.normSq (v (τ / 2)) = R - S τ 2 := by
      dsimp [v]; rw [h2, hφ₂, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
        Real.sq_sqrt (hpos τ).2.le]
      rw [Complex.normSq_eq_norm_sq, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow,
        Complex.normSq_div, Complex.normSq_ofReal, ← sq, ← Complex.normSq_eq_norm_sq,
        div_self (hv₀ ▸ (hpos 0).2).ne', mul_one, mul_one]
    have hstar : star (u (τ / 2)) * v (τ / 2) = (S τ 0 : ℂ) - Complex.I * (S τ 1 : ℂ) := by
      dsimp [u, v]; rw [h2, hφ₁, hφ₂, hT_eq τ]
      have hstar_s : starRingEnd ℂ (Real.sqrt (R + S τ 2) : ℂ) =
          (Real.sqrt (R + S τ 2) : ℂ) :=
        Complex.conj_ofReal _
      have hstar_e : starRingEnd ℂ (Complex.exp (Complex.I * (ψ₁ τ : ℂ))) =
          Complex.exp (-Complex.I * (ψ₁ τ : ℂ)) := by
        rw [← Complex.exp_conj]; congr 1; simp [map_mul]
      have hps : (Real.sqrt (R + S τ 2) : ℂ) * (Real.sqrt (R - S τ 2) : ℂ) =
          (Real.sqrt (R ^ 2 - S τ 2 ^ 2) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (hpos τ).1.le]; congr 2; ring
      have hpe : Complex.exp (-Complex.I * (ψ₁ τ : ℂ)) * Complex.exp (Complex.I * (ψ₂ τ : ℂ)) =
          Complex.exp (Complex.I * ((ψ₂ τ - ψ₁ τ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [Complex.star_def, map_mul, map_mul, hstar_s, hstar_e, ← hps, ← hpe]; ring
    ext i; fin_cases i
    · change (stokesVector (u (τ / 2), v (τ / 2))) 0 = S τ 0
      rw [stokesVector_zero, hstar]; simp
    · change (stokesVector (u (τ / 2), v (τ / 2))) 1 = S τ 1
      rw [stokesVector_one, hstar]; simp
    · change (stokesVector (u (τ / 2), v (τ / 2))) 2 = S τ 2
      rw [stokesVector_two, hnu, hnv]; ring
  refine ⟨fun t ↦ ?_, hstokes⟩
  have hst_2t : stokesVector (u t, v t) = S (2 * t) := by
    simpa [show (2 * t) / 2 = t by ring] using hstokes (2 * t)
  have hnu_2t : Complex.normSq (u t) = R + (S (2 * t)) 2 := by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hst_2t
    have h2 : ‖stokesVector (u t, v t)‖ = R := by rw [hst_2t, hnorm (2 * t)]
    rw [norm_stokesVector, totalPower_apply] at h2; rw [stokesVector_two] at h1; linarith
  have hnv_2t : Complex.normSq (v t) = R - (S (2 * t)) 2 := by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hst_2t
    have h2 : ‖stokesVector (u t, v t)‖ = R := by rw [hst_2t, hnorm (2 * t)]
    rw [norm_stokesVector, totalPower_apply] at h2; rw [stokesVector_two] at h1; linarith
  have hstar_2t : star (u t) * v t = (S (2 * t) 0 : ℂ) - Complex.I * (S (2 * t) 1 : ℂ) := by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hst_2t
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hst_2t
    rw [stokesVector_zero] at h0; rw [stokesVector_one] at h1
    dsimp only at h0 h1
    apply Complex.ext
    · conv_rhs => simp
      exact h0
    · conv_rhs => simp
      rw [← h1]; ring
  have hS2_2t : HasDerivAt (fun s ↦ S (2 * s) 2)
      (2 * (S (2 * t) 1 + γ * (R ^ 2 - S (2 * t) 2 ^ 2))) t := by
    have h2t := (hS (2 * t)).scomp t (((hasDerivAt_id t).const_mul 2).congr_deriv (mul_one 2))
    refine ((hasDerivAt_euclideanSpace_iff.mp h2t) 2).congr_deriv ?_; simp [linearSpinVF_apply]
  have hφ₁_d : HasDerivAt φ₁ (S (2 * t) 0 / (R + S (2 * t) 2)) t :=
    ((hψ₁_d (2 * t)).scomp t (((hasDerivAt_id t).const_mul 2).congr_deriv
      (mul_one 2))).congr_deriv (by ring)
  have hφ₂_d : HasDerivAt φ₂ (S (2 * t) 0 / (R - S (2 * t) 2)) t :=
    ((hψ₂_d (2 * t)).scomp t (((hasDerivAt_id t).const_mul 2).congr_deriv
      (mul_one 2))).congr_deriv (by ring)
  have hu_sqrt_d : HasDerivAt (fun s ↦ (Real.sqrt (R + S (2 * s) 2) : ℂ))
      ((((S (2 * t) 1 + γ * (R ^ 2 - S (2 * t) 2 ^ 2)) / (R + S (2 * t) 2) : ℝ) : ℂ) *
        (Real.sqrt (R + S (2 * t) 2) : ℂ)) t := by
    have hsq := Real.sq_sqrt (hpos (2 * t)).1.le
    have hs := (hS2_2t.const_add R).sqrt (hpos (2 * t)).1.ne'
    refine (hasDerivAt_ofReal_comp hs).congr_deriv ?_
    have hne : Real.sqrt (R + S (2 * t) 2) ≠ 0 := (Real.sqrt_pos.mpr (hpos (2 * t)).1).ne'
    rw [← Complex.ofReal_mul]; congr 1
    field_simp [hne, (hpos (2 * t)).1.ne']; rw [hsq]
  have hv_sqrt_d : HasDerivAt (fun s ↦ (Real.sqrt (R - S (2 * s) 2) : ℂ))
      ((((-(S (2 * t) 1 + γ * (R ^ 2 - S (2 * t) 2 ^ 2))) / (R - S (2 * t) 2) : ℝ) : ℂ) *
        (Real.sqrt (R - S (2 * t) 2) : ℂ)) t := by
    have hsq := Real.sq_sqrt (hpos (2 * t)).2.le
    have hs := (hS2_2t.const_sub R).sqrt (hpos (2 * t)).2.ne'
    refine (hasDerivAt_ofReal_comp hs).congr_deriv ?_
    have hne : Real.sqrt (R - S (2 * t) 2) ≠ 0 := (Real.sqrt_pos.mpr (hpos (2 * t)).2).ne'
    rw [← Complex.ofReal_mul]; congr 1
    field_simp [hne, (hpos (2 * t)).2.ne']; rw [hsq]
  have hu_exp_d := ((hasDerivAt_ofReal_comp hφ₁_d).const_mul Complex.I).cexp.congr_deriv
    (mul_comm _ _)
  have hv_exp_d := ((hasDerivAt_ofReal_comp hφ₂_d).const_mul Complex.I).cexp.congr_deriv
    (mul_comm _ _)
  have hu_deriv : HasDerivAt u (linearDimerVF γ (u t, v t)).1 t := by
    refine ((hu_sqrt_d.mul hu_exp_d).mul_const (u₀ / (‖u₀‖ : ℂ))).congr_deriv ?_
    have hRp_ne : ((R + S (2 * t) 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos (2 * t)).1.ne'
    have hnorm_u : star (u t) * u t = ((R + S (2 * t) 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj']
      exact_mod_cast (show ‖u t‖ ^ 2 = R + S (2 * t) 2 by
        rw [← Complex.normSq_eq_norm_sq, hnu_2t])
    have hIuv : Complex.I * (star (u t) * v t) =
        (S (2 * t) 1 : ℂ) + Complex.I * (S (2 * t) 0 : ℂ) := by
      rw [hstar_2t]; have hI := Complex.I_mul_I; linear_combination -(S (2 * t) 1 : ℂ) * hI
    have hRdiff : ((R ^ 2 - S (2 * t) 2 ^ 2 : ℝ) : ℂ) =
        ((R + S (2 * t) 2 : ℝ) : ℂ) * (Complex.normSq (v t) : ℂ) := by
      rw [hnv_2t]
      exact_mod_cast (by ring :
        R ^ 2 - S (2 * t) 2 ^ 2 = (R + S (2 * t) 2) * (R - S (2 * t) 2))
    have hu_w : ((R + S (2 * t) 2 : ℝ) : ℂ) *
        ((((S (2 * t) 1 + γ * (R ^ 2 - S (2 * t) 2 ^ 2)) / (R + S (2 * t) 2) : ℝ) : ℂ) *
            (Real.sqrt (R + S (2 * t) 2) : ℂ) * Complex.exp (Complex.I * (φ₁ t : ℂ)) +
          (Real.sqrt (R + S (2 * t) 2) : ℂ) *
            (Complex.I * ((S (2 * t) 0 / (R + S (2 * t) 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (φ₁ t : ℂ)))) =
        (Complex.I * (star (u t) * v t) + ((γ * (R ^ 2 - S (2 * t) 2 ^ 2) : ℝ) : ℂ)) *
          ((Real.sqrt (R + S (2 * t) 2) : ℂ) * Complex.exp (Complex.I * (φ₁ t : ℂ))) := by
      rw [Complex.ofReal_div, Complex.ofReal_div, hIuv]
      field_simp [hRp_ne]
      push_cast; ring
    simp only [linearDimerVF_apply]
    apply mul_left_cancel₀ hRp_ne
    rw [← mul_assoc, hu_w]
    calc (Complex.I * (star (u t) * v t) + ((γ * (R ^ 2 - S (2 * t) 2 ^ 2) : ℝ) : ℂ)) *
          ((Real.sqrt (R + S (2 * t) 2) : ℂ) * Complex.exp (Complex.I * (φ₁ t : ℂ))) *
          (u₀ / (‖u₀‖ : ℂ))
        = Complex.I * v t * (star (u t) * u t) +
            (γ : ℂ) * ((R ^ 2 - S (2 * t) 2 ^ 2 : ℝ) : ℂ) * u t := by dsimp [u]; push_cast; ring
      _ = ((R + S (2 * t) 2 : ℝ) : ℂ) *
            (Complex.I * v t + ((γ * Complex.normSq (v t) : ℝ) : ℂ) * u t) := by
          rw [hnorm_u, hRdiff]; push_cast; ring
  have hv_deriv : HasDerivAt v (linearDimerVF γ (u t, v t)).2 t := by
    refine ((hv_sqrt_d.mul hv_exp_d).mul_const (v₀ / (‖v₀‖ : ℂ))).congr_deriv ?_
    have hRm_ne : ((R - S (2 * t) 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos (2 * t)).2.ne'
    have hnorm_v : star (v t) * v t = ((R - S (2 * t) 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj']
      exact_mod_cast (show ‖v t‖ ^ 2 = R - S (2 * t) 2 by
        rw [← Complex.normSq_eq_norm_sq, hnv_2t])
    have hustarv : u t * star (v t) = (S (2 * t) 0 : ℂ) + Complex.I * (S (2 * t) 1 : ℂ) := by
      have hconj := congrArg star hstar_2t
      simp only [star_mul, star_star] at hconj
      rw [mul_comm (u t), hconj]; simp
    have hIuv : Complex.I * (u t * star (v t)) =
        -(S (2 * t) 1 : ℂ) + Complex.I * (S (2 * t) 0 : ℂ) := by
      rw [hustarv]; have hI := Complex.I_mul_I; linear_combination (S (2 * t) 1 : ℂ) * hI
    have hRdiff : ((R ^ 2 - S (2 * t) 2 ^ 2 : ℝ) : ℂ) =
        ((R - S (2 * t) 2 : ℝ) : ℂ) * (Complex.normSq (u t) : ℂ) := by
      rw [hnu_2t]
      exact_mod_cast (by ring :
        R ^ 2 - S (2 * t) 2 ^ 2 = (R - S (2 * t) 2) * (R + S (2 * t) 2))
    have hv_w : ((R - S (2 * t) 2 : ℝ) : ℂ) *
        ((((-(S (2 * t) 1 + γ * (R ^ 2 - S (2 * t) 2 ^ 2))) / (R - S (2 * t) 2) : ℝ) : ℂ) *
            (Real.sqrt (R - S (2 * t) 2) : ℂ) * Complex.exp (Complex.I * (φ₂ t : ℂ)) +
          (Real.sqrt (R - S (2 * t) 2) : ℂ) *
            (Complex.I * ((S (2 * t) 0 / (R - S (2 * t) 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (φ₂ t : ℂ)))) =
        (Complex.I * (u t * star (v t)) - ((γ * (R ^ 2 - S (2 * t) 2 ^ 2) : ℝ) : ℂ)) *
          ((Real.sqrt (R - S (2 * t) 2) : ℂ) * Complex.exp (Complex.I * (φ₂ t : ℂ))) := by
      rw [Complex.ofReal_div, Complex.ofReal_div, hIuv]
      field_simp [hRm_ne]
      push_cast; ring
    simp only [linearDimerVF_apply]
    apply mul_left_cancel₀ hRm_ne
    rw [← mul_assoc, hv_w]
    calc (Complex.I * (u t * star (v t)) - ((γ * (R ^ 2 - S (2 * t) 2 ^ 2) : ℝ) : ℂ)) *
          ((Real.sqrt (R - S (2 * t) 2) : ℂ) * Complex.exp (Complex.I * (φ₂ t : ℂ))) *
          (v₀ / (‖v₀‖ : ℂ))
        = Complex.I * u t * (star (v t) * v t) -
            (γ : ℂ) * ((R ^ 2 - S (2 * t) 2 ^ 2 : ℝ) : ℂ) * v t := by dsimp [v]; push_cast; ring
      _ = ((R - S (2 * t) 2 : ℝ) : ℂ) *
            (Complex.I * u t - ((γ * Complex.normSq (u t) : ℝ) : ℂ) * v t) := by
          rw [hnorm_v, hRdiff]; push_cast; ring
  exact hu_deriv.prodMk hv_deriv

end SpinReconstruction

end Papers.arxiv_2303_14493
