module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, James C.
   McWilliams, "Optimal Parameterizing Manifolds for Anticipating Tipping Points and
   Higher-order Critical Transitions", arXiv:2307.06537v2, https://arxiv.org/abs/2307.06537v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06537.Defs
public import Papers.arxiv_2307_06537.BackwardForward
public import Papers.arxiv_2307_06537.ExplicitFormulas
public import Papers.arxiv_2307_06537.Models
public import Papers.arxiv_2307_06537.SpectralSplitting
public import Papers.arxiv_2307_06537.CessiOPM
public import Papers.arxiv_2307_06537.LyapunovPerron
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Concrete Non-Self-Adjoint Model Realizations and Non-Vacuity Witnesses

This module constructs concrete, non-degenerate, non-self-adjoint realizations on
`EuclideanSpace ℂ (Fin N)` jointly instantiating the main analytical, explicit-formula, and
physical-model theorems of M. D. Chekroun, H. Liu, and J. C. McWilliams, *Optimal Parameterizing
Manifolds for Anticipating Tipping Points and Higher-order Critical Transitions*
(`arXiv:2307.06537v2`, compiled from `OPM_transitions_arXiv_v2.tex`), under standard Lean axioms:

1. **Concrete 2D non-self-adjoint forced-dissipative system**: the upper-triangular non-normal
   operator `nsaOp` with eigenvalues `(1, -2)`, explicit biorthogonal eigenbasis
   `(nsaEigenvector, nsaDualEigenvector)`, and nontrivial quadratic nonlinearity `nsaQuadPoly`,
   jointly instantiating `Lemma_foundation`, `Thm_BF` (with explicit nonzero forced and unforced
   Lyapunov–Perron integrals), and the explicit OPM formulas and asymptotic limits.
2. **Stommel–Cessi concrete realization**: exact positive physical parameters
   `(F, μ, ε) = (1, 18, 1 / 6)` with exact steady state `(yb, zb) = (1 / 3, 2 / 3)`, strictly
   non-self-adjoint Jacobian `cessiLinearCLM 18 (1 / 6) (1 / 3) (2 / 3)` having distinct negative
   real eigenvalues `(-1, -15)` and explicit rational biorthogonal eigenbasis, jointly
   instantiating `cessi_eigenbasis_system_eq`, `opmTimeDepParam_cessi`, and
   `hasDerivAt_cessiMemory`.
3. **9D Rayleigh–Bénard conductive realization**: proof that the conductive operator
   `rbPerturbedLinearCLM (1 / 2) 0 (1 / 2) 0` is non-self-adjoint, verification of small-scale
   stability, spectral separation, and subset non-resonance for `mc = 3` with nontrivial
   coarse-to-small quadratic coupling, and joint instantiation of
   `eigenbasis_quad_system_coord_unforced`, `opm_reduced_quad_expansion`, and
   `thm_bf_integrableOn_and_tendsto`.

## Main declarations

- `Papers.arxiv_2307_06537.nsaOp`, `nsaOp_ne_adjoint`, `nsa_isBiorthogonalEigenbasis`
- `Papers.arxiv_2307_06537.nsaQuadPoly`, `nsa_satisfiesNonResonance`,
  `nsa_satisfiesSubsetNonResonance`
- `Papers.arxiv_2307_06537.nsa_lemma_foundation_realization`
- `Papers.arxiv_2307_06537.nsa_thm_bf_realization`
- `Papers.arxiv_2307_06537.nsa_explicit_formulas_realization`
- `Papers.arxiv_2307_06537.cessiReal_steady_state`, `cessiReal_ne_adjoint`,
  `cessiReal_isBiorthogonalEigenbasis`, `cessiReal_realization`
- `Papers.arxiv_2307_06537.rbConductive_ne_adjoint`, `rbBilinearPoly`,
  `rbConductive_satisfiesSubsetNonResonance`, `rbConductive_realization`
-/

public section

noncomputable section

namespace Papers.arxiv_2307_06537

open scoped InnerProductSpace Topology
open MeasureTheory Set Filter

/-! ### Shared Finite-Dimensional Helpers -/

section Helpers

/-- Witness non-self-adjointness of a bounded linear operator `A` on a finite-dimensional complex
Euclidean space by exhibiting vectors `x, y` with `⟨x, A y⟩ ≠ ⟨A x, y⟩`. -/
private lemma ne_adjoint_of_inner_ne {N : ℕ}
    (A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (x y : EuclideanSpace ℂ (Fin N)) (h : inner ℂ x (A y) ≠ inner ℂ (A x) y) :
    A ≠ ContinuousLinearMap.adjoint A := by
  intro heq
  apply h
  calc inner ℂ x (A y) = inner ℂ x (ContinuousLinearMap.adjoint A y) := by rw [← heq]
    _ = inner ℂ (A x) y := ContinuousLinearMap.adjoint_inner_right A x y

/-- Helper evaluating the complex inner product on `EuclideanSpace ℂ (Fin 2)`. -/
private lemma inner_fin2 (x y : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ x y = starRingEnd ℂ (x 0) * y 0 + starRingEnd ℂ (x 1) * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Helper evaluating conjugation of real-cast rationals in `ℂ`. -/
private lemma conj_rat_div (p q : ℝ) :
    starRingEnd ℂ ((p : ℂ) / (q : ℂ)) = (p : ℂ) / (q : ℂ) := by
  rw [map_div₀, Complex.conj_ofReal, Complex.conj_ofReal]

end Helpers

/-! ### Part 1: Concrete 2D Non-Self-Adjoint Forced-Dissipative System -/

section ConcreteNSA2D

/-- Matrix representation `[[1, 1], [0, -2]]` of the concrete 2D non-self-adjoint linear
operator. -/
def nsaMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 1; 0, -2]

/-- Definitional equality for `nsaMat`. -/
lemma nsaMat_def : nsaMat = !![(1 : ℂ), 1; 0, -2] := by rfl

/-- Evaluation lemma for `nsaMat`. -/
@[simp]
lemma nsaMat_apply (i j : Fin 2) :
    nsaMat i j = match i, j with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => 0
      | 1, 1 => -2 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The concrete 2D non-self-adjoint continuous linear operator on `EuclideanSpace ℂ (Fin 2)`
induced by `nsaMat`. -/
def nsaOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (nsaMat.mulVec x.ofLp)
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        exact Matrix.mulVec_add _ x.ofLp y.ofLp
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective 2
        exact Matrix.mulVec_smul _ c x.ofLp }

/-- Evaluation lemma for `nsaOp`. -/
@[simp]
lemma nsaOp_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    nsaOp x i = match i with
      | 0 => x 0 + x 1
      | 1 => -2 * x 1 := by
  change (nsaMat.mulVec x.ofLp) i = _
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Eigenvalues `(1, -2)` of `nsaOp`. -/
def nsaLam : Fin 2 → ℂ := ![1, -2]

/-- Definitional equality for `nsaLam`. -/
lemma nsaLam_def : nsaLam = ![1, -2] := by rfl

/-- Evaluation lemma for `nsaLam`. -/
@[simp]
lemma nsaLam_apply (j : Fin 2) :
    nsaLam j = match j with
      | 0 => 1
      | 1 => -2 := by
  fin_cases j <;> rfl

/-- Right eigenvectors `e₀ = (1, 0)` and `e₁ = (1, -3)` of `nsaOp`. -/
def nsaEigenvector (j : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  match j with
  | 0 => WithLp.toLp 2 ![(1 : ℂ), 0]
  | 1 => WithLp.toLp 2 ![(1 : ℂ), -3]

/-- Definitional equality for `nsaEigenvector`. -/
lemma nsaEigenvector_def :
    nsaEigenvector = fun j : Fin 2 ↦
      match j with
      | 0 => WithLp.toLp 2 ![(1 : ℂ), 0]
      | 1 => WithLp.toLp 2 ![(1 : ℂ), -3] := by rfl

/-- Component evaluation lemma for `nsaEigenvector`. -/
@[simp]
lemma nsaEigenvector_apply (j i : Fin 2) :
    nsaEigenvector j i = match j, i with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => 1
      | 1, 1 => -3 := by
  fin_cases j <;> fin_cases i <;> rfl

/-- Dual eigenvectors `e₀* = (1, 1/3)` and `e₁* = (0, -1/3)` biorthogonal to `nsaEigenvector`. -/
def nsaDualEigenvector (j : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  match j with
  | 0 => WithLp.toLp 2 ![(1 : ℂ), 1 / 3]
  | 1 => WithLp.toLp 2 ![(0 : ℂ), -(1 / 3)]

/-- Definitional equality for `nsaDualEigenvector`. -/
lemma nsaDualEigenvector_def :
    nsaDualEigenvector = fun j : Fin 2 ↦
      match j with
      | 0 => WithLp.toLp 2 ![(1 : ℂ), 1 / 3]
      | 1 => WithLp.toLp 2 ![(0 : ℂ), -(1 / 3)] := by rfl

/-- Component evaluation lemma for `nsaDualEigenvector`. -/
@[simp]
lemma nsaDualEigenvector_apply (j i : Fin 2) :
    nsaDualEigenvector j i = match j, i with
      | 0, 0 => 1
      | 0, 1 => 1 / 3
      | 1, 0 => 0
      | 1, 1 => -(1 / 3) := by
  fin_cases j <;> fin_cases i <;> rfl

/-- The operator `nsaOp` is strictly non-self-adjoint. -/
theorem nsaOp_ne_adjoint : nsaOp ≠ ContinuousLinearMap.adjoint nsaOp := by
  refine ne_adjoint_of_inner_ne nsaOp (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) ?_
  rw [inner_fin2, inner_fin2]
  simp

private lemma nsa_inner_dual (j : Fin 2) (x : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (nsaDualEigenvector j) x = match j with
      | 0 => x 0 + (1 / 3 : ℂ) * x 1
      | 1 => -(1 / 3 : ℂ) * x 1 := by
  have h3 : starRingEnd ℂ (3 : ℂ) = 3 := by simpa using Complex.conj_ofReal 3
  fin_cases j <;> rw [inner_fin2] <;> simp [h3]

/-- Biorthogonal eigenbasis certification for
`(nsaOp, nsaLam, nsaEigenvector, nsaDualEigenvector)`. -/
theorem nsa_isBiorthogonalEigenbasis :
    IsBiorthogonalEigenbasis nsaOp nsaLam nsaEigenvector nsaDualEigenvector := by
  rw [isBiorthogonalEigenbasis_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases j <;> fin_cases i <;> simp
    ring
  · intro i j
    rw [nsa_inner_dual]
    fin_cases i <;> fin_cases j <;> simp
  · intro x
    apply WithLp.ofLp_injective 2
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, nsa_inner_dual]
    fin_cases i
    · simp
    · simp; ring

/-- Strict real-part ordering and small-scale stability for `nsaLam`. -/
theorem nsa_spectral_properties :
    (nsaLam 1).re < (nsaLam 0).re ∧
    (∀ n : Fin 2, 1 ≤ n.val → (nsaLam n).re < 0) ∧
    (∀ j : Fin 2, j.val < 1 → 0 ≤ (nsaLam j).re) := by
  refine ⟨by norm_num [nsaLam_apply], ?_, ?_⟩
  · intro n hn
    fin_cases n
    · simp at hn
    · norm_num [nsaLam_apply]
  · intro j hj
    fin_cases j
    · norm_num [nsaLam_apply]
    · simp at hj

private def nsaQuadMultilinear :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) where
  toFun u :=
    (inner ℂ (nsaDualEigenvector 0) (u 0) * inner ℂ (nsaDualEigenvector 0) (u 1)) •
      nsaEigenvector 1
  map_update_add' u p x y := by
    fin_cases p <;> simp [inner_add_right, add_mul, mul_add, add_smul]
  map_update_smul' u p c x := by
    fin_cases p <;> simp [RingHom.id_apply, inner_smul_right, smul_smul] <;> ring_nf

private lemma nsaQuadMultilinear_bound (u : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    ‖nsaQuadMultilinear u‖ ≤
      (‖nsaDualEigenvector 0‖ * ‖nsaDualEigenvector 0‖ * ‖nsaEigenvector 1‖) *
        ∏ p : Fin 2, ‖u p‖ := by
  change ‖(inner ℂ (nsaDualEigenvector 0) (u 0) * inner ℂ (nsaDualEigenvector 0) (u 1)) •
      nsaEigenvector 1‖ ≤ _
  rw [norm_smul, norm_mul, Fin.prod_univ_two]
  have h0 := norm_inner_le_norm (𝕜 := ℂ) (nsaDualEigenvector 0) (u 0)
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (nsaDualEigenvector 0) (u 1)
  have hprod : ‖inner ℂ (nsaDualEigenvector 0) (u 0)‖ *
      ‖inner ℂ (nsaDualEigenvector 0) (u 1)‖ ≤
      (‖nsaDualEigenvector 0‖ * ‖u 0‖) * (‖nsaDualEigenvector 0‖ * ‖u 1‖) :=
    mul_le_mul h0 h1 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc ‖inner ℂ (nsaDualEigenvector 0) (u 0)‖ * ‖inner ℂ (nsaDualEigenvector 0) (u 1)‖ *
        ‖nsaEigenvector 1‖
      ≤ (‖nsaDualEigenvector 0‖ * ‖u 0‖) * (‖nsaDualEigenvector 0‖ * ‖u 1‖) *
          ‖nsaEigenvector 1‖ :=
        mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
    _ = ‖nsaDualEigenvector 0‖ * ‖nsaDualEigenvector 0‖ * ‖nsaEigenvector 1‖ *
          (‖u 0‖ * ‖u 1‖) := by ring

/-- Concrete nontrivial quadratic nonlinearity `G₂(u₀, u₁) = ⟨e₀*, u₀⟩ ⟨e₀*, u₁⟩ e₁` on
`EuclideanSpace ℂ (Fin 2)`. -/
def nsaQuadPoly :
    ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) :=
  nsaQuadMultilinear.mkContinuous
    (‖nsaDualEigenvector 0‖ * ‖nsaDualEigenvector 0‖ * ‖nsaEigenvector 1‖)
    nsaQuadMultilinear_bound

/-- Evaluation lemma for `nsaQuadPoly`. -/
@[simp]
lemma nsaQuadPoly_apply (u : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    nsaQuadPoly u =
      (inner ℂ (nsaDualEigenvector 0) (u 0) * inner ℂ (nsaDualEigenvector 0) (u 1)) •
        nsaEigenvector 1 := by rfl

/-- The active coarse-to-small interaction coefficient of `nsaQuadPoly` equals `1`. -/
theorem nsaQuadPoly_interactionCoeff_active :
    interactionCoeff nsaQuadPoly nsaEigenvector nsaDualEigenvector ![0, 0] 1 = 1 := by
  have hbiorth := ((isBiorthogonalEigenbasis_iff _ _ _ _).1 nsa_isBiorthogonalEigenbasis).2.1
  rw [interactionCoeff_def, nsaQuadPoly_apply, inner_smul_right]
  simp [hbiorth]

/-- Ordinary non-resonance holds for `(nsaLam, nsaQuadPoly)` at `mc = 1`. -/
theorem nsa_satisfiesNonResonance :
    SatisfiesNonResonance 1 nsaLam nsaQuadPoly nsaEigenvector nsaDualEigenvector :=
  satisfiesNonResonance_of_re_nonneg nsa_spectral_properties.2.1 nsa_spectral_properties.2.2

/-- Subset non-resonance holds for `(nsaLam, nsaQuadPoly)` at `mc = 1`. -/
theorem nsa_satisfiesSubsetNonResonance :
    SatisfiesSubsetNonResonance 1 nsaLam nsaQuadPoly nsaEigenvector nsaDualEigenvector :=
  satisfiesSubsetNonResonance_of_re_nonneg nsa_spectral_properties.2.1 nsa_spectral_properties.2.2

/-- Concrete nonzero time-dependent small-scale forcing `F(t) = cos(t) e₁`. -/
def nsaTimeForcing (t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  (Real.cos t : ℂ) • nsaEigenvector 1

/-- Definitional equality for `nsaTimeForcing`. -/
lemma nsaTimeForcing_def :
    nsaTimeForcing = fun t : ℝ ↦ (Real.cos t : ℂ) • nsaEigenvector 1 := by rfl

/-- Evaluation lemma for `nsaTimeForcing`. -/
@[simp]
lemma nsaTimeForcing_apply (t : ℝ) :
    nsaTimeForcing t = (Real.cos t : ℂ) • nsaEigenvector 1 := by rfl

private lemma nsaEigenvector_zero_ne_zero : nsaEigenvector 0 ≠ 0 := by
  intro h
  have h0 : nsaEigenvector 0 0 = 0 := by rw [h]; rfl
  simp at h0

private lemma nsaEigenvector_one_ne_zero : nsaEigenvector 1 ≠ 0 := by
  intro h
  have h0 : nsaEigenvector 1 0 = 0 := by rw [h]; rfl
  simp at h0

/-- Joint realization of `lemma_foundation_bf_sol`, `lemma_foundation_homological_pde`, and
`lemma_foundation_homological_pde_tendsto` on the concrete 2D non-self-adjoint system with
nonzero time-dependent small-scale forcing `F(t) = cos(t) e₁`. -/
theorem nsa_lemma_foundation_realization (τ t : ℝ) :
    let AcR := (coarseLinearOp nsaOp nsaEigenvector nsaDualEigenvector 1).restrictScalars ℝ
    let AsR := (smallLinearOp nsaOp nsaEigenvector nsaDualEigenvector 1).restrictScalars ℝ
    let Gs := smallPolyMap nsaQuadPoly nsaEigenvector nsaDualEigenvector 1
    let X := nsaEigenvector 0
    (∀ s : ℝ, spectralCoarseProj nsaEigenvector nsaDualEigenvector 1 (nsaTimeForcing s) = 0) ∧
    spectralSmallProj nsaEigenvector nsaDualEigenvector 1 (nsaTimeForcing 0) ≠ 0 ∧
    (∃! q : ℝ → EuclideanSpace ℂ (Fin 2), q (t - τ) = 0 ∧
      (∀ u : ℝ, HasDerivAt q (AsR (q u) + Gs (opExp AcR (u - t) X) + nsaTimeForcing u) u) ∧
      q t = bfForwardSolZeroCoarse AcR AsR Gs nsaTimeForcing τ X t) ∧
    (deriv (fun s ↦ bfForwardSolZeroCoarse AcR AsR Gs nsaTimeForcing τ X s) t +
      homologicalOp AcR AsR (fun Y ↦ bfForwardSolZeroCoarse AcR AsR Gs nsaTimeForcing τ Y t) X =
        (Gs X - opExp AsR τ (Gs (opExp AcR (-τ) X))) +
          (nsaTimeForcing t - opExp AsR τ (nsaTimeForcing (t - τ)))) ∧
    Tendsto
      (fun τ' : ℝ ↦
        deriv (fun s ↦ bfForwardSolZeroCoarse AcR AsR Gs
          (fun r ↦ spectralSmallProj nsaEigenvector nsaDualEigenvector 1 (nsaTimeForcing r))
          τ' X s) t +
        homologicalOp AcR AsR
          (fun Y ↦ bfForwardSolZeroCoarse AcR AsR Gs
            (fun r ↦ spectralSmallProj nsaEigenvector nsaDualEigenvector 1 (nsaTimeForcing r))
            τ' Y t) X)
      atTop
        (𝓝 (Gs X + spectralSmallProj nsaEigenvector nsaDualEigenvector 1 (nsaTimeForcing t))) := by
  intro AcR AsR Gs X
  have hPc : ∀ s : ℝ,
      spectralCoarseProj nsaEigenvector nsaDualEigenvector 1 (nsaTimeForcing s) = 0 := fun s ↦ by
    rw [nsaTimeForcing_apply, map_smul,
      spectralCoarseProj_eigen_of_ge nsa_isBiorthogonalEigenbasis 1 (n := 1) (by decide),
      smul_zero]
  have hPs0 : spectralSmallProj nsaEigenvector nsaDualEigenvector 1 (nsaTimeForcing 0) ≠ 0 := by
    rw [nsaTimeForcing_apply, Real.cos_zero, Complex.ofReal_one, one_smul,
      spectralSmallProj_eigen_of_ge nsa_isBiorthogonalEigenbasis 1 (n := 1) (by decide)]
    exact nsaEigenvector_one_ne_zero
  have hGs_cd : ContDiff ℝ 1 Gs :=
    contDiff_smallPolyMap nsaQuadPoly nsaEigenvector nsaDualEigenvector 1
  have hGs_cont : Continuous Gs :=
    continuous_smallPolyMap nsaQuadPoly nsaEigenvector nsaDualEigenvector 1
  have hF_cont : Continuous nsaTimeForcing := by
    rw [nsaTimeForcing_def]
    exact (Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const
  have hF_bdd : ∃ M : ℝ, ∀ s : ℝ, ‖nsaTimeForcing s‖ ≤ M := by
    refine ⟨‖nsaEigenvector 1‖, fun s ↦ ?_⟩
    rw [nsaTimeForcing_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |Real.cos s| * ‖nsaEigenvector 1‖ ≤ 1 * ‖nsaEigenvector 1‖ :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one s) (norm_nonneg _)
      _ = ‖nsaEigenvector 1‖ := one_mul _
  have hX : spectralCoarseProj nsaEigenvector nsaDualEigenvector 1 X = X :=
    spectralCoarseProj_eigen_of_lt nsa_isBiorthogonalEigenbasis 1 (j := 0) (by decide)
  have htend := lemma_foundation_homological_pde_tendsto
    nsa_isBiorthogonalEigenbasis 1 nsaQuadPoly
    nsa_spectral_properties.2.1 nsa_satisfiesNonResonance hF_cont hF_bdd X hX t
  exact ⟨hPc, hPs0,
    lemma_foundation_bf_sol AcR AsR hGs_cont hF_cont τ t X,
    lemma_foundation_homological_pde AcR AsR hGs_cd hF_cont τ X t,
    htend.2.2.2⟩

/-- Concrete constant forcing `F = e₀ + e₁` with nonzero coarse and small projections. -/
def nsaConstForcing : EuclideanSpace ℂ (Fin 2) :=
  nsaEigenvector 0 + nsaEigenvector 1

/-- Definitional equality for `nsaConstForcing`. -/
lemma nsaConstForcing_def : nsaConstForcing = nsaEigenvector 0 + nsaEigenvector 1 := by rfl

/-- Exact evaluation of the forced Lyapunov–Perron integral `𝔍_F(e₀) = (2/3) e₁` for the concrete
2D non-self-adjoint system. -/
private lemma nsa_lyapunovPerronIntegral_val :
    lyapunovPerronIntegral
      ((coarseLinearOp nsaOp nsaEigenvector nsaDualEigenvector 1).restrictScalars ℝ)
      ((smallLinearOp nsaOp nsaEigenvector nsaDualEigenvector 1).restrictScalars ℝ)
      (smallPolyMap nsaQuadPoly nsaEigenvector nsaDualEigenvector 1)
      (spectralCoarseProj nsaEigenvector nsaDualEigenvector 1 nsaConstForcing)
      (spectralSmallProj nsaEigenvector nsaDualEigenvector 1 nsaConstForcing)
      (nsaEigenvector 0) =
    (2 / 3 : ℂ) • nsaEigenvector 1 := by
  have hA := nsa_isBiorthogonalEigenbasis
  have hbiorth := ((isBiorthogonalEigenbasis_iff _ _ _ _).1 hA).2.1
  have hX : spectralCoarseProj nsaEigenvector nsaDualEigenvector 1 (nsaEigenvector 0) =
      nsaEigenvector 0 :=
    spectralCoarseProj_eigen_of_lt hA 1 (j := 0) (by decide)
  have hFc : spectralCoarseProj nsaEigenvector nsaDualEigenvector 1 nsaConstForcing =
      nsaEigenvector 0 := by
    rw [nsaConstForcing_def, map_add,
      spectralCoarseProj_eigen_of_lt hA 1 (j := 0) (by decide),
      spectralCoarseProj_eigen_of_ge hA 1 (n := 1) (by decide), add_zero]
  have hFs : spectralSmallProj nsaEigenvector nsaDualEigenvector 1 nsaConstForcing =
      nsaEigenvector 1 := by
    rw [nsaConstForcing_def, map_add,
      spectralSmallProj_eigen_of_lt hA 1 (j := 0) (by decide),
      spectralSmallProj_eigen_of_ge hA 1 (n := 1) (by decide), zero_add]
  have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ j.val < 1) = {0} := by decide
  have hp : ∀ s : ℝ,
      bfBackwardSolConst
        ((coarseLinearOp nsaOp nsaEigenvector nsaDualEigenvector 1).restrictScalars ℝ)
        (spectralCoarseProj nsaEigenvector nsaDualEigenvector 1 nsaConstForcing)
        (nsaEigenvector 0) s =
      (2 * Complex.exp (s : ℂ) - 1) • nsaEigenvector 0 := fun s ↦ by
    rw [coarseLinearOp_def, bfBackwardSolConst_mode_expansion hA 1 nsaConstForcing
      (nsaEigenvector 0) hX s, hfilt, Finset.sum_singleton]
    have h0F : inner ℂ (nsaDualEigenvector 0) nsaConstForcing = 1 := by
      rw [nsaConstForcing_def, inner_add_right, hbiorth 0 0, hbiorth 1 0]; simp
    have h0X : inner ℂ (nsaDualEigenvector 0) (nsaEigenvector 0) = 1 := by
      rw [hbiorth 0 0]; simp
    rw [h0F, h0X]
    simp only [nsaLam_apply, one_ne_zero, ↓reduceIte, mul_one, div_one]
    congr 1; ring
  have hint_eq : ∀ s : ℝ,
      opExp ((smallLinearOp nsaOp nsaEigenvector nsaDualEigenvector 1).restrictScalars ℝ) (-s)
        (smallPolyMap nsaQuadPoly nsaEigenvector nsaDualEigenvector 1
          (bfBackwardSolConst
            ((coarseLinearOp nsaOp nsaEigenvector nsaDualEigenvector 1).restrictScalars ℝ)
            (spectralCoarseProj nsaEigenvector nsaDualEigenvector 1 nsaConstForcing)
            (nsaEigenvector 0) s) +
          spectralSmallProj nsaEigenvector nsaDualEigenvector 1 nsaConstForcing) =
      (4 * Complex.exp ((4 : ℂ) * (s : ℂ)) - 4 * Complex.exp ((3 : ℂ) * (s : ℂ)) +
        2 * Complex.exp ((2 : ℂ) * (s : ℂ))) • nsaEigenvector 1 := fun s ↦ by
    rw [hp s, hFs, smallPolyMap_apply, nsaQuadPoly_apply, inner_smul_right, hbiorth 0 0]
    simp only [↓reduceIte, mul_one, map_smul,
      spectralSmallProj_eigen_of_ge hA 1 (n := 1) (by decide)]
    have hadd : ((2 * Complex.exp (s : ℂ) - 1) * (2 * Complex.exp (s : ℂ) - 1)) •
          nsaEigenvector 1 + nsaEigenvector 1 =
        ((2 * Complex.exp (s : ℂ) - 1) * (2 * Complex.exp (s : ℂ) - 1) + 1) •
          nsaEigenvector 1 := by
      rw [add_smul, one_smul]
    rw [hadd, smallLinearOp_def, opExp_restrictScalars_smul,
      opExp_smallOp_eigen_of_ge hA 1 (n := 1) (by decide), smul_smul, nsaLam_apply]
    congr 1
    have h2 : Complex.exp (((-s : ℝ) : ℂ) * -2) = Complex.exp ((2 : ℂ) * (s : ℂ)) := by
      congr 1; push_cast; ring
    have h3 : Complex.exp ((3 : ℂ) * (s : ℂ)) =
        Complex.exp (s : ℂ) * Complex.exp ((2 : ℂ) * (s : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h4 : Complex.exp ((4 : ℂ) * (s : ℂ)) =
        Complex.exp (s : ℂ) * Complex.exp (s : ℂ) * Complex.exp ((2 : ℂ) * (s : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [h2, h3, h4]; ring
  rw [lyapunovPerronIntegral_apply]
  simp_rw [hint_eq]
  rw [integral_smul_const]
  congr 1
  have hi4 : IntegrableOn (fun s : ℝ ↦ (4 : ℂ) * Complex.exp ((4 : ℂ) * (s : ℂ))) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (a := (4 : ℂ)) (by norm_num) 0).const_mul 4
  have hi3 : IntegrableOn (fun s : ℝ ↦ (4 : ℂ) * Complex.exp ((3 : ℂ) * (s : ℂ))) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (a := (3 : ℂ)) (by norm_num) 0).const_mul 4
  have hi2 : IntegrableOn (fun s : ℝ ↦ (2 : ℂ) * Complex.exp ((2 : ℂ) * (s : ℂ))) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (a := (2 : ℂ)) (by norm_num) 0).const_mul 2
  have hi43 : IntegrableOn (fun s : ℝ ↦
      (4 : ℂ) * Complex.exp ((4 : ℂ) * (s : ℂ)) - 4 * Complex.exp ((3 : ℂ) * (s : ℂ))) (Iic 0) :=
    hi4.sub hi3
  rw [integral_add hi43 hi2, integral_sub hi4 hi3,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_exp_mul_complex_Iic (a := (4 : ℂ)) (by norm_num) 0,
    integral_exp_mul_complex_Iic (a := (3 : ℂ)) (by norm_num) 0,
    integral_exp_mul_complex_Iic (a := (2 : ℂ)) (by norm_num) 0]
  norm_num

/-- Joint realization of `thm_bf_integrableOn_and_tendsto`, `thm_bf_homological_eq`, and
`lyapunovPerronIntegralUnforced_eq_sum` on the concrete 2D non-self-adjoint system with nonzero
constant forcing `F = e₀ + e₁` (`Π_c F ≠ 0`, `Π_s F ≠ 0`), proving explicit nonzero forced
(`(2/3) e₁`) and unforced (`(1/4) e₁`) Lyapunov–Perron integrals. -/
theorem nsa_thm_bf_realization :
    let AcR := (coarseLinearOp nsaOp nsaEigenvector nsaDualEigenvector 1).restrictScalars ℝ
    let AsR := (smallLinearOp nsaOp nsaEigenvector nsaDualEigenvector 1).restrictScalars ℝ
    let Gs := smallPolyMap nsaQuadPoly nsaEigenvector nsaDualEigenvector 1
    let PcF := spectralCoarseProj nsaEigenvector nsaDualEigenvector 1 nsaConstForcing
    let PsF := spectralSmallProj nsaEigenvector nsaDualEigenvector 1 nsaConstForcing
    let X := nsaEigenvector 0
    let Jc : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun Y ↦
      lyapunovPerronIntegral AcR AsR Gs PcF PsF
        (spectralCoarseProj nsaEigenvector nsaDualEigenvector 1 Y)
    PcF ≠ 0 ∧ PsF ≠ 0 ∧
    IntegrableOn (fun s : ℝ ↦ opExp AsR (-s) (Gs (bfBackwardSolConst AcR PcF X s) + PsF))
      (Iic (0 : ℝ)) ∧
    Tendsto (fun τ : ℝ ↦ bfForwardSol AcR AsR Gs (fun _ ↦ PcF) (fun _ ↦ PsF) τ X 0)
      atTop (𝓝 (lyapunovPerronIntegral AcR AsR Gs PcF PsF X)) ∧
    DifferentiableAt ℝ Jc X ∧
    homologicalOp AcR AsR Jc X + fderiv ℝ Jc X PcF = Gs X + PsF ∧
    lyapunovPerronIntegral AcR AsR Gs PcF PsF X = (2 / 3 : ℂ) • nsaEigenvector 1 ∧
    lyapunovPerronIntegral AcR AsR Gs PcF PsF X ≠ 0 ∧
    lyapunovPerronIntegralUnforced AcR AsR Gs X = (1 / 4 : ℂ) • nsaEigenvector 1 ∧
    lyapunovPerronIntegralUnforced AcR AsR Gs X ≠ 0 := by
  intro AcR AsR Gs PcF PsF X Jc
  have hA := nsa_isBiorthogonalEigenbasis
  have hX : spectralCoarseProj nsaEigenvector nsaDualEigenvector 1 X = X :=
    spectralCoarseProj_eigen_of_lt hA 1 (j := 0) (by decide)
  have hPcF_ne : PcF ≠ 0 := by
    change spectralCoarseProj nsaEigenvector nsaDualEigenvector 1 nsaConstForcing ≠ 0
    rw [nsaConstForcing_def, map_add,
      spectralCoarseProj_eigen_of_lt hA 1 (j := 0) (by decide),
      spectralCoarseProj_eigen_of_ge hA 1 (n := 1) (by decide), add_zero]
    exact nsaEigenvector_zero_ne_zero
  have hPsF_ne : PsF ≠ 0 := by
    change spectralSmallProj nsaEigenvector nsaDualEigenvector 1 nsaConstForcing ≠ 0
    rw [nsaConstForcing_def, map_add,
      spectralSmallProj_eigen_of_lt hA 1 (j := 0) (by decide),
      spectralSmallProj_eigen_of_ge hA 1 (n := 1) (by decide), zero_add]
    exact nsaEigenvector_one_ne_zero
  have hconv := thm_bf_integrableOn_and_tendsto hA 1 nsaQuadPoly
    nsa_spectral_properties.2.1 nsa_satisfiesSubsetNonResonance nsaConstForcing X hX
  have hhom := thm_bf_homological_eq hA 1 nsaQuadPoly
    nsa_spectral_properties.2.1 nsa_satisfiesSubsetNonResonance nsaConstForcing X hX
  have hJval : lyapunovPerronIntegral AcR AsR Gs PcF PsF X = (2 / 3 : ℂ) • nsaEigenvector 1 :=
    nsa_lyapunovPerronIntegral_val
  have hJne : lyapunovPerronIntegral AcR AsR Gs PcF PsF X ≠ 0 := by
    rw [hJval]
    exact smul_ne_zero (by norm_num) nsaEigenvector_one_ne_zero
  have hunf : lyapunovPerronIntegralUnforced AcR AsR Gs X = (1 / 4 : ℂ) • nsaEigenvector 1 := by
    rw [lyapunovPerronIntegralUnforced_eq_sum hA 1 nsaQuadPoly nsa_satisfiesNonResonance X hX]
    have hfilt1 : Finset.univ.filter (fun n : Fin 2 ↦ 1 ≤ n.val) = {1} := by decide
    rw [hfilt1, Finset.sum_singleton]
    congr 1
    rw [Fintype.sum_eq_single (![0, 0] : Fin 2 → Fin 2)]
    · have hcond : ∀ p : Fin 2, ((![0, 0] : Fin 2 → Fin 2) p).val < 1 := by
        intro p; fin_cases p <;> decide
      have hbiorth := ((isBiorthogonalEigenbasis_iff _ _ _ _).1 hA).2.1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, nsaQuadPoly_interactionCoeff_active,
        Fin.sum_univ_two, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nsaLam_apply, X]
      rw [hbiorth 0 0]; norm_num
    · intro j hj
      by_cases hc : ∀ p : Fin 2, (j p).val < 1
      · exfalso; apply hj; ext p
        have hp0 : (j 0).val < 1 := hc 0
        have hp1 : (j 1).val < 1 := hc 1
        fin_cases p
        · change (j 0).val = 0; omega
        · change (j 1).val = 0; omega
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hc
  have hunf_ne : lyapunovPerronIntegralUnforced AcR AsR Gs X ≠ 0 := by
    rw [hunf]
    exact smul_ne_zero (by norm_num) nsaEigenvector_one_ne_zero
  exact ⟨hPcF_ne, hPsF_ne, hconv.1, hconv.2.1, hhom.1, hhom.2, hJval, hJne, hunf, hunf_ne⟩

/-- Joint realization of `bf_quad_const_forcing_eq_opmQuadParam`,
`existsUnique_bf_quad_timeDep_ode`, `tendsto_opmCoeffD_atTop`, and `tendsto_opmLowOrderR_atTop`
on the modewise coordinates of the concrete 2D non-self-adjoint system. -/
theorem nsa_explicit_formulas_realization (τ t : ℝ) :
    let lc : Fin 1 → ℂ := fun _ ↦ nsaLam 0
    let ln : ℂ := nsaLam 1
    let Bn : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let Fc : Fin 1 → ℂ := fun _ ↦ 1
    let X : Fin 1 → ℂ := fun _ ↦ 1
    let fn : ℝ → ℂ := fun s ↦ (Real.cos s : ℂ)
    (∫ s in (-τ)..(0 : ℝ), Complex.exp (-ln * (s : ℂ)) *
      ((∑ i : Fin 1, ∑ j : Fin 1,
        Bn i j * scalarBackwardSol (lc i) (Fc i) (X i) s *
          scalarBackwardSol (lc j) (Fc j) (X j) s) + 1) =
      opmQuadParam lc ln Bn Fc 1 τ X) ∧
    ((∃! q : ℝ → ℂ,
      (∀ s : ℝ, HasDerivAt q (ln * q s +
        ((∑ i : Fin 1, ∑ j : Fin 1,
          Bn i j * (Complex.exp (lc i * ((s - t : ℝ) : ℂ)) * X i) *
            (Complex.exp (lc j * ((s - t : ℝ) : ℂ)) * X j)) +
          1 * fn s)) s) ∧
      q (t - τ) = 0) ∧
      ∀ q : ℝ → ℂ,
        (∀ s : ℝ, HasDerivAt q (ln * q s +
          ((∑ i : Fin 1, ∑ j : Fin 1,
            Bn i j * (Complex.exp (lc i * ((s - t : ℝ) : ℂ)) * X i) *
              (Complex.exp (lc j * ((s - t : ℝ) : ℂ)) * X j)) +
            1 * fn s)) s) →
        q (t - τ) = 0 →
        q t = opmTimeDepParam lc ln Bn 1 0 fn τ X t) ∧
    Tendsto (fun τ' : ℝ ↦ opmCoeffD τ' (nsaLam 0) (nsaLam 0) (nsaLam 1))
      atTop (𝓝 (1 / 4 : ℂ)) ∧
    Tendsto (fun τ' : ℝ ↦ opmLowOrderR lc ln Bn Fc τ' X)
      atTop (𝓝 (-(1 / 12 : ℂ))) := by
  intro lc ln Bn Fc X fn
  have hln : ln ≠ 0 := by norm_num [ln, nsaLam_apply]
  have hsep : ∀ i : Fin 1, lc i - ln ≠ 0 := fun _ ↦ by norm_num [lc, ln, nsaLam_apply]
  have hfn : Continuous fn := Complex.continuous_ofReal.comp Real.continuous_cos
  have hgap : 0 < (spectralGap (nsaLam 0) (nsaLam 0) (nsaLam 1)).re := by
    norm_num [spectralGap_def, nsaLam_apply]
  have hD : Tendsto (fun τ' : ℝ ↦ opmCoeffD τ' (nsaLam 0) (nsaLam 0) (nsaLam 1))
      atTop (𝓝 (1 / 4 : ℂ)) := by
    have h := tendsto_opmCoeffD_atTop hgap
    convert h using 2
    norm_num [spectralGap_def, nsaLam_apply]
  have hR : Tendsto (fun τ' : ℝ ↦ opmLowOrderR lc ln Bn Fc τ' X)
      atTop (𝓝 (-(1 / 12 : ℂ))) := by
    have h := tendsto_opmLowOrderR_atTop lc ln Bn Fc X
      (by norm_num [ln, nsaLam_apply])
      (fun _ ↦ by norm_num [lc, ln, nsaLam_apply])
      (fun _ _ ↦ by norm_num [lc, ln, spectralGap_def, nsaLam_apply])
    convert h using 2
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      lc, ln, Bn, Fc, X, spectralGap_def, nsaLam_apply]
    norm_num
  exact ⟨bf_quad_const_forcing_eq_opmQuadParam lc ln Bn Fc 1 τ X hln hsep,
    existsUnique_bf_quad_timeDep_ode lc ln Bn 1 0 hfn τ X t,
    hD, hR⟩

end ConcreteNSA2D

/-! ### Part 2: Stommel–Cessi Concrete Non-Self-Adjoint Realization -/

section StommelCessiRealization

/-- Eigenvalues `(-1, -15)` of the Stommel–Cessi Jacobian `cessiLinearCLM 18 (1/6) (1/3) (2/3)`.
-/
def cessiRealLam : Fin 2 → ℂ := ![-1, -15]

/-- Definitional equality for `cessiRealLam`. -/
lemma cessiRealLam_def : cessiRealLam = ![-1, -15] := by rfl

/-- Evaluation lemma for `cessiRealLam`. -/
@[simp]
lemma cessiRealLam_apply (j : Fin 2) :
    cessiRealLam j = match j with
      | 0 => -1
      | 1 => -15 := by
  fin_cases j <;> rfl

/-- Right eigenvectors `e₀ = (2, 1)` and `e₁ = (1, 4)` of `cessiLinearCLM 18 (1/6) (1/3) (2/3)`.
-/
def cessiRealEigenvector (j : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  match j with
  | 0 => WithLp.toLp 2 ![(2 : ℂ), 1]
  | 1 => WithLp.toLp 2 ![(1 : ℂ), 4]

/-- Definitional equality for `cessiRealEigenvector`. -/
lemma cessiRealEigenvector_def :
    cessiRealEigenvector = fun j : Fin 2 ↦
      match j with
      | 0 => WithLp.toLp 2 ![(2 : ℂ), 1]
      | 1 => WithLp.toLp 2 ![(1 : ℂ), 4] := by rfl

/-- Component evaluation lemma for `cessiRealEigenvector`. -/
@[simp]
lemma cessiRealEigenvector_apply (j i : Fin 2) :
    cessiRealEigenvector j i = match j, i with
      | 0, 0 => 2
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => 4 := by
  fin_cases j <;> fin_cases i <;> rfl

/-- Dual eigenvectors `e₀* = (4/7, -1/7)` and `e₁* = (-1/7, 2/7)` biorthogonal to
`cessiRealEigenvector`. -/
def cessiRealDualEigenvector (j : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  match j with
  | 0 => WithLp.toLp 2 ![(4 / 7 : ℂ), -(1 / 7)]
  | 1 => WithLp.toLp 2 ![-(1 / 7 : ℂ), 2 / 7]

/-- Definitional equality for `cessiRealDualEigenvector`. -/
lemma cessiRealDualEigenvector_def :
    cessiRealDualEigenvector = fun j : Fin 2 ↦
      match j with
      | 0 => WithLp.toLp 2 ![(4 / 7 : ℂ), -(1 / 7)]
      | 1 => WithLp.toLp 2 ![-(1 / 7 : ℂ), 2 / 7] := by rfl

/-- Component evaluation lemma for `cessiRealDualEigenvector`. -/
@[simp]
lemma cessiRealDualEigenvector_apply (j i : Fin 2) :
    cessiRealDualEigenvector j i = match j, i with
      | 0, 0 => 4 / 7
      | 0, 1 => -(1 / 7)
      | 1, 0 => -(1 / 7)
      | 1, 1 => 2 / 7 := by
  fin_cases j <;> fin_cases i <;> rfl

/-- Exact steady-state verification for the Stommel–Cessi model at positive physical parameters
`F = 1`, `μ = 18`, `ε = 1 / 6` and state `(yb, zb) = (1 / 3, 2 / 3)`. -/
theorem cessiReal_steady_state :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 18 ∧ (0 : ℝ) < (1 / 6 : ℝ) ∧
    cessiRHS 1 18 (1 / 6) (1 / 3) (2 / 3) = (0, 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  apply Prod.ext <;> norm_num [cessiRHS_apply]

private lemma cessiReal_linear_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    cessiLinearCLM 18 (1 / 6) (1 / 3) (2 / 3) x i = match i with
      | 0 => x 0 - 4 * x 1
      | 1 => 8 * x 0 - 17 * x 1 := by
  rw [cessiLinearCLM_apply]
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      cessiLinearMat_apply]
     push_cast
     ring)

/-- The Stommel–Cessi Jacobian `cessiLinearCLM 18 (1/6) (1/3) (2/3)` is strictly non-self-adjoint.
-/
theorem cessiReal_ne_adjoint :
    cessiLinearCLM 18 (1 / 6) (1 / 3) (2 / 3) ≠
      ContinuousLinearMap.adjoint (cessiLinearCLM 18 (1 / 6) (1 / 3) (2 / 3)) := by
  refine ne_adjoint_of_inner_ne _ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) ?_
  rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  have h8 : starRingEnd ℂ (8 : ℂ) = 8 := by simpa using Complex.conj_ofReal 8
  simp only [cessiReal_linear_apply, PiLp.single_apply, map_one, one_mul]
  norm_num [h8]

private lemma cessiReal_inner_dual (j : Fin 2) (x : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (cessiRealDualEigenvector j) x = match j with
      | 0 => (4 / 7 : ℂ) * x 0 - (1 / 7 : ℂ) * x 1
      | 1 => -(1 / 7 : ℂ) * x 0 + (2 / 7 : ℂ) * x 1 := by
  have h47 : starRingEnd ℂ (4 / 7 : ℂ) = 4 / 7 := by simpa using conj_rat_div 4 7
  have h27 : starRingEnd ℂ (2 / 7 : ℂ) = 2 / 7 := by simpa using conj_rat_div 2 7
  have h7 : starRingEnd ℂ (7 : ℂ) = 7 := by simpa using Complex.conj_ofReal 7
  fin_cases j <;> rw [inner_fin2] <;> simp [h47, h27, h7]
  ring

/-- Explicit biorthogonal eigenbasis certification for the Stommel–Cessi Jacobian
`cessiLinearCLM 18 (1/6) (1/3) (2/3)` with negative real eigenvalues `(-1, -15)`. -/
theorem cessiReal_isBiorthogonalEigenbasis :
    IsBiorthogonalEigenbasis (cessiLinearCLM 18 (1 / 6) (1 / 3) (2 / 3))
      cessiRealLam cessiRealEigenvector cessiRealDualEigenvector := by
  rw [isBiorthogonalEigenbasis_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    apply WithLp.ofLp_injective 2
    ext i
    change cessiLinearCLM 18 (1 / 6) (1 / 3) (2 / 3) (cessiRealEigenvector j) i = _
    rw [cessiReal_linear_apply]
    fin_cases j <;> fin_cases i <;> simp <;> norm_num
  · intro i j
    rw [cessiReal_inner_dual]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro x
    apply WithLp.ofLp_injective 2
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, cessiReal_inner_dual]
    fin_cases i <;> simp <;> ring

/-- Exact nonzero quadratic coupling coefficient `B_{00}^1 = -18 / 7` for the concrete
Stommel–Cessi realization. -/
theorem cessiReal_quad_coupling :
    interactionCoeff (cessiG2CLM 18 (1 / 3) (2 / 3))
      cessiRealEigenvector cessiRealDualEigenvector ![0, 0] 1 = -(18 / 7 : ℂ) := by
  rw [interactionCoeff_def, cessiReal_inner_dual]
  simp only [cessiG2CLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    cessiRealEigenvector_apply]
  push_cast
  norm_num

/-- Joint realization of `cessi_eigenbasis_system_eq`, `opmTimeDepParam_cessi`, and
`hasDerivAt_cessiMemory` at the concrete non-self-adjoint Stommel–Cessi steady state
`(yb, zb) = (1 / 3, 2 / 3)` with parameters `(F, μ, ε) = (1, 18, 1 / 6)` and distinct negative
real eigenvalues `λ₁ = -15 < λ₀ = -1 < 0`. -/
theorem cessiReal_realization (τ t : ℝ) (j : Fin 2) :
    let σVec := cessiRealEigenvector 1
    let δ := cessiRealEigenvector 0
    let B00_1 := interactionCoeff (cessiG2CLM 18 (1 / 3) (2 / 3))
      cessiRealEigenvector cessiRealDualEigenvector ![0, 0] 1
    let wdot : ℝ → ℂ := fun s ↦ (Real.cos s : ℂ)
    let Z : ℝ → ℂ := fun s ↦ 1 * exogenousMemoryIntegral (cessiRealLam 1) wdot τ s
    (cessiRealLam 1).re < (cessiRealLam 0).re ∧ (cessiRealLam 0).re < 0 ∧
    (cessiRealLam 0).im = 0 ∧ (cessiRealLam 1).im = 0 ∧
    B00_1 ≠ 0 ∧
    inner ℂ (cessiRealDualEigenvector j)
        (cessiLinearCLM 18 (1 / 6) (1 / 3) (2 / 3) δ +
          cessiG2CLM 18 (1 / 3) (2 / 3) (fun _ ↦ δ) +
          cessiG3CLM 18 (fun _ ↦ δ) + σVec) =
      cessiRealLam j * inner ℂ (cessiRealDualEigenvector j) δ +
      (∑ k : Fin 2, ∑ l : Fin 2,
        interactionCoeff (cessiG2CLM 18 (1 / 3) (2 / 3))
          cessiRealEigenvector cessiRealDualEigenvector ![k, l] j *
          inner ℂ (cessiRealDualEigenvector k) δ * inner ℂ (cessiRealDualEigenvector l) δ) +
      (∑ k : Fin 2, ∑ l : Fin 2, ∑ m : Fin 2,
        interactionCoeff (cessiG3CLM 18)
          cessiRealEigenvector cessiRealDualEigenvector ![k, l, m] j *
          inner ℂ (cessiRealDualEigenvector k) δ * inner ℂ (cessiRealDualEigenvector l) δ *
          inner ℂ (cessiRealDualEigenvector m) δ) +
      inner ℂ (cessiRealDualEigenvector j) σVec ∧
    opmTimeDepParam (fun _ : Fin 1 ↦ cessiRealLam 0) (cessiRealLam 1) (fun _ _ : Fin 1 ↦ B00_1)
        1 0 wdot τ (fun _ ↦ 1) t =
      opmCoeffD τ (cessiRealLam 0) (cessiRealLam 0) (cessiRealLam 1) * B00_1 * 1 * 1 +
        1 * exogenousMemoryIntegral (cessiRealLam 1) wdot τ t ∧
    HasDerivAt Z
      (cessiRealLam 1 * Z t + 1 * wdot t -
        1 * Complex.exp (cessiRealLam 1 * (τ : ℂ)) * wdot (t - τ)) t := by
  intro σVec δ B00_1 wdot Z
  have hBne : B00_1 ≠ 0 := by
    dsimp only [B00_1]
    rw [cessiReal_quad_coupling]
    norm_num
  have hwdot : Continuous wdot := Complex.continuous_ofReal.comp Real.continuous_cos
  refine ⟨by norm_num [cessiRealLam_apply], by norm_num [cessiRealLam_apply],
    by norm_num [cessiRealLam_apply], by norm_num [cessiRealLam_apply], hBne,
    cessi_eigenbasis_system_eq 18 (1 / 6) (1 / 3) (2 / 3) cessiReal_isBiorthogonalEigenbasis
      σVec δ j,
    opmTimeDepParam_cessi cessiRealLam B00_1 1 wdot τ (fun _ ↦ 1) t,
    hasDerivAt_cessiMemory (cessiRealLam 1) 1 hwdot τ t⟩

end StommelCessiRealization

/-! ### Part 3: 9D Rayleigh–Bénard Conductive Realization -/

section RayleighBenardRealization

/-- The 9D Rayleigh–Bénard conductive linear operator `rbPerturbedLinearCLM (1/2) 0 (1/2) 0` is
strictly non-self-adjoint. -/
theorem rbConductive_ne_adjoint :
    rbPerturbedLinearCLM (1 / 2) 0 (1 / 2) 0 ≠
      ContinuousLinearMap.adjoint (rbPerturbedLinearCLM (1 / 2) 0 (1 / 2) 0) := by
  refine ne_adjoint_of_inner_ne _ (EuclideanSpace.single 1 1) (EuclideanSpace.single 8 1) ?_
  rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp [rbPerturbedLinearCLM_apply, rbPerturbedLinear_apply, rbBilinear_apply, rbLinearMat_apply]

private def rbBilinearMultilinear (a : ℝ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 9))
      (EuclideanSpace ℂ (Fin 9)) where
  toFun u := rbBilinearCLM a (u 0) (u 1)
  map_update_add' u p x y := by
    fin_cases p <;> simp
  map_update_smul' u p c x := by
    fin_cases p <;> simp [RingHom.id_apply]

private lemma rbBilinearMultilinear_bound (a : ℝ) (u : Fin 2 → EuclideanSpace ℂ (Fin 9)) :
    ‖rbBilinearMultilinear a u‖ ≤ ‖rbBilinearCLM a‖ * ∏ p : Fin 2, ‖u p‖ := by
  change ‖rbBilinearCLM a (u 0) (u 1)‖ ≤ _
  rw [Fin.prod_univ_two]
  calc ‖rbBilinearCLM a (u 0) (u 1)‖
      ≤ ‖rbBilinearCLM a (u 0)‖ * ‖u 1‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖rbBilinearCLM a‖ * ‖u 0‖) * ‖u 1‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖rbBilinearCLM a‖ * (‖u 0‖ * ‖u 1‖) := by ring

/-- Continuous 2-multilinear packaging of the 9D Rayleigh–Bénard quadratic nonlinearity
`rbBilinearCLM a` for direct use with `Thm_BF`. -/
def rbBilinearPoly (a : ℝ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 9))
      (EuclideanSpace ℂ (Fin 9)) :=
  (rbBilinearMultilinear a).mkContinuous ‖rbBilinearCLM a‖ (rbBilinearMultilinear_bound a)

/-- Evaluation lemma for `rbBilinearPoly`. -/
@[simp]
lemma rbBilinearPoly_apply (a : ℝ) (u : Fin 2 → EuclideanSpace ℂ (Fin 9)) :
    rbBilinearPoly a u = rbBilinearCLM a (u 0) (u 1) := by rfl

/-- Small-scale stability and strict spectral separation for the 9D Rayleigh–Bénard conductive
spectrum at cutoff `mc = 3`. -/
theorem rbConductive_spectral_properties :
    (∀ n : Fin 9, 3 ≤ n.val → (rbConductiveLam n).re < 0) ∧
    (∀ j n : Fin 9, j.val < 3 → 3 ≤ n.val →
      (rbConductiveLam n).re < (rbConductiveLam j).re) := by
  constructor
  · intro n hn
    fin_cases n <;> first | (simp at hn; done) | norm_num [rbConductiveLam_apply]
  · intro j n hj hn
    have hcoarse : -(2 / 3 : ℝ) ≤ (rbConductiveLam j).re := by
      fin_cases j <;> first | (simp at hj; done) | norm_num [rbConductiveLam_apply]
    have hsmall : (rbConductiveLam n).re ≤ -1 := by
      fin_cases n <;> first | (simp at hn; done) | norm_num [rbConductiveLam_apply]
    linarith

/-- Non-degenerate coarse-to-small quadratic coupling coefficient `B_{0,1}^4 = -1` for the 9D
Rayleigh–Bénard conductive eigenbasis at `mc = 3`. -/
theorem rbConductive_active_coupling :
    interactionCoeff (rbBilinearPoly (1 / 2))
      rbConductiveEigenvector rbConductiveDualEigenvector ![0, 1] 4 = -1 := by
  have h950 : starRingEnd ℂ (9 / 50 : ℂ) = 9 / 50 := by simpa using conj_rat_div 9 50
  rw [interactionCoeff_def, rbBilinearPoly_apply, rbConductiveDualEigenvector_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_sub_left, inner_smul_left,
    EuclideanSpace.inner_single_left, h950, map_one, one_mul]
  change (rbBilinearCLM (1 / 2) (rbConductiveEigenvector 0) (rbConductiveEigenvector 1)).ofLp 0 -
      (9 / 50 : ℂ) *
        (rbBilinearCLM (1 / 2) (rbConductiveEigenvector 0) (rbConductiveEigenvector 1)).ofLp 6 =
      -1
  simp [rbBilinearCLM_apply, rbBilinear_apply, rbConductiveEigenvector_apply]

/-- Ordinary non-resonance holds for the 9D Rayleigh–Bénard conductive system at cutoff `mc = 3`.
-/
theorem rbConductive_satisfiesNonResonance :
    SatisfiesNonResonance 3 rbConductiveLam (rbBilinearPoly (1 / 2))
      rbConductiveEigenvector rbConductiveDualEigenvector := by
  rw [satisfiesNonResonance_def]
  intro j n hj hn hG
  have hcoarse : ∀ p : Fin 2, -(2 / 3 : ℝ) ≤ (rbConductiveLam (j p)).re := fun p ↦ by
    have hk : (j p).val < 3 := hj p
    generalize j p = k at hk ⊢
    fin_cases k <;> first | (simp at hk; done) | norm_num [rbConductiveLam_apply]
  by_cases hn3 : n = 3
  · exfalso
    apply hG
    subst hn3
    rw [interactionCoeff_def, rbBilinearPoly_apply, rbConductiveDualEigenvector_apply,
      EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul]
    change (rbBilinearCLM (1 / 2) (rbConductiveEigenvector (j 0))
      (rbConductiveEigenvector (j 1))).ofLp 8 = 0
    rw [rbBilinearCLM_apply, rbBilinear_apply]
    have h0 : (j 0).val < 3 := hj 0
    have h1 : (j 1).val < 3 := hj 1
    generalize j 0 = k0 at h0 ⊢
    generalize j 1 = k1 at h1 ⊢
    fin_cases k0 <;> first
      | (simp at h0; done)
      | (fin_cases k1 <;> first | (simp at h1; done) | simp [rbConductiveEigenvector_apply])
  · have hsmall : (rbConductiveLam n).re ≤ -(5 / 3 : ℝ) := by
      fin_cases n <;> first
        | (simp at hn; done)
        | exact absurd rfl hn3
        | norm_num [rbConductiveLam_apply]
    rw [Complex.sub_re, Fin.sum_univ_two, Complex.add_re]
    linarith [hcoarse 0, hcoarse 1]

/-- Subset non-resonance holds for the 9D Rayleigh–Bénard conductive system at cutoff `mc = 3`. -/
theorem rbConductive_satisfiesSubsetNonResonance :
    SatisfiesSubsetNonResonance 3 rbConductiveLam (rbBilinearPoly (1 / 2))
      rbConductiveEigenvector rbConductiveDualEigenvector :=
  satisfiesSubsetNonResonance_of_le_two le_rfl
    rbConductive_spectral_properties.1 rbConductive_spectral_properties.2
    rbConductive_satisfiesNonResonance

/-- Joint realization of `eigenbasis_quad_system_coord_unforced`, `opm_reduced_quad_expansion`,
and `thm_bf_integrableOn_and_tendsto` on the non-self-adjoint 9D Rayleigh–Bénard conductive
system at cutoff `mc = 3`. -/
theorem rbConductive_realization (j : Fin 9) :
    let A := rbPerturbedLinearCLM (1 / 2) 0 (1 / 2) 0
    let B := rbBilinearCLM (1 / 2)
    let e := rbConductiveEigenvector
    let eStar := rbConductiveDualEigenvector
    let Xvec := e 0 + e 1
    let F := e 0 + e 4
    let Xc : Fin 9 → ℂ := fun k ↦ if k = 0 ∨ k = 1 then 1 else 0
    let Φc : Fin 9 → ℂ := fun k ↦ if k = 4 then 1 else 0
    let δred :=
      (∑ k ∈ Finset.univ.filter (fun k : Fin 9 ↦ k.val < 3), Xc k • e k) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin 9 ↦ 3 ≤ k.val), Φc k • e k)
    let AcR := (coarseLinearOp A e eStar 3).restrictScalars ℝ
    let AsR := (smallLinearOp A e eStar 3).restrictScalars ℝ
    let Gs := smallPolyMap (rbBilinearPoly (1 / 2)) e eStar 3
    let PcF := spectralCoarseProj e eStar 3 F
    let PsF := spectralSmallProj e eStar 3 F
    (inner ℂ (eStar j) (A Xvec + B Xvec Xvec) =
      rbConductiveLam j * inner ℂ (eStar j) Xvec +
      ∑ k : Fin 9, ∑ l : Fin 9,
        inner ℂ (eStar j) (B (e k) (e l)) * inner ℂ (eStar k) Xvec * inner ℂ (eStar l) Xvec) ∧
    (inner ℂ (eStar 0) (A δred + B δred δred + F) =
      rbConductiveLam 0 * Xc 0 +
      (∑ k ∈ Finset.univ.filter (fun k : Fin 9 ↦ k.val < 3),
        ∑ l ∈ Finset.univ.filter (fun l : Fin 9 ↦ l.val < 3),
          inner ℂ (eStar 0) (B (e k) (e l)) * Xc k * Xc l) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin 9 ↦ k.val < 3),
        ∑ l ∈ Finset.univ.filter (fun l : Fin 9 ↦ 3 ≤ l.val),
          (inner ℂ (eStar 0) (B (e k) (e l)) + inner ℂ (eStar 0) (B (e l) (e k))) *
            Xc k * Φc l) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin 9 ↦ 3 ≤ k.val),
        ∑ l ∈ Finset.univ.filter (fun l : Fin 9 ↦ 3 ≤ l.val),
          inner ℂ (eStar 0) (B (e k) (e l)) * Φc k * Φc l) +
      inner ℂ (eStar 0) F) ∧
    IntegrableOn (fun s : ℝ ↦ opExp AsR (-s) (Gs (bfBackwardSolConst AcR PcF Xvec s) + PsF))
      (Iic (0 : ℝ)) ∧
    Tendsto (fun τ : ℝ ↦ bfForwardSol AcR AsR Gs (fun _ ↦ PcF) (fun _ ↦ PsF) τ Xvec 0)
      atTop (𝓝 (lyapunovPerronIntegral AcR AsR Gs PcF PsF Xvec)) := by
  intro A B e eStar Xvec F Xc Φc δred AcR AsR Gs PcF PsF
  have hEig := rbConductive_isBiorthogonalEigenbasis
  have hX : spectralCoarseProj e eStar 3 Xvec = Xvec := by
    dsimp only [Xvec]
    rw [map_add,
      spectralCoarseProj_eigen_of_lt hEig 3 (j := 0) (by decide),
      spectralCoarseProj_eigen_of_lt hEig 3 (j := 1) (by decide)]
  have hbf := thm_bf_integrableOn_and_tendsto hEig 3 (rbBilinearPoly (1 / 2))
    rbConductive_spectral_properties.1 rbConductive_satisfiesSubsetNonResonance F Xvec hX
  exact ⟨eigenbasis_quad_system_coord_unforced hEig B Xvec j,
    opm_reduced_quad_expansion hEig B F δred 3 Xc Φc rfl (j := 0) (by decide),
    hbf.1, hbf.2.1⟩

end RayleighBenardRealization

end Papers.arxiv_2307_06537

end
