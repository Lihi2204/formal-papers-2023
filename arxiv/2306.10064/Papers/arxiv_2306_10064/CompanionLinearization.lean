module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripides Georgiades, Michael J. S. Lowe,
   Richard V. Craster, "Computing leaky Lamb waves for waveguides between elastic half-spaces
   using spectral collocation", arXiv:2306.10064 (v2), https://arxiv.org/abs/2306.10064v2, DOI:
   https://doi.org/10.1121/10.0024467. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10064.SpectralCollocation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spectral Collocation Exactness, Companion Linearization, and Benchmarks

Polynomial and rational-pullback collocation exactness for the `6N × 6N` spectral collocation
quadratic matrix pencil `(k_x^2 L_2 + k_x L_1 + L_0) u = 0`, structural singularity of the leading
matrix `L_2` arising from the `k_x^2`-free displacement continuity rows, exact `12N × 12N` first
companion linearization without invertibility of `L_2`, exact `±k_x` eigenmode/determinant pairing
on the companion pencil, and concrete `epoxyAluminiumWaveguide` instantiations (`N = 50` and
`N = 3` nontrivial eigenmode witness) under standard Lean axioms.

## Main declarations

- `polyCollocVec`, `corePolyProfile`, `leftRationalProfile`, `rightRationalProfile`,
  `scmQuadPencil_mulVec_polyCollocVec_eq_zero`.
- `scmL₂_ux_zero_row`, `det_scmL₂_eq_zero`, `not_isUnit_scmL₂`,
  `not_isUnit_quadPencilCompanionB_scmL₂`.
- `scmCompanionPencil`, `det_scmCompanionPencil`, `scmCompanionPencil_mulVec_elim_iff`,
  `exists_mulVec_eq_zero_scmCompanionPencil_iff`, `scmCompanionKerEquiv`,
  `exists_mulVec_eq_zero_scmCompanionPencil_neg_iff`, `det_scmCompanionPencil_eq_zero_neg_iff`.
- `epoxyAluminium_scm_N50`, `epoxyAluminium_scm_N3_nontrivial_eigenmode`.

## Source correspondence

Corresponds to `ManuscriptArxiv.tex` (`arXiv:2306.10064v2`),
Section 3.1 (lines 288–298, ) and Section 4 (line 327).
-/

public section

namespace Papers.arxiv_2306_10064

open Filter Polynomial.Chebyshev
open scoped ContDiff Matrix Polynomial Topology

/-! ### Polynomial and Rational-Pullback Collocation Exactness -/

/-- Collocation state vector formed by evaluating six complex polynomials at the CGL nodes. -/
noncomputable def polyCollocVec (N : ℕ) (pPhi₁ pPsi₁ pUx pUy pPhi₂ pPsi₂ : ℂ[X]) :
    CollocationSlot × Fin N → ℂ
  | (.phi₁, i) => pPhi₁.eval (cglNode N i : ℂ) | (.psi₁, i) => pPsi₁.eval (cglNode N i : ℂ)
  | (.ux, i) => pUx.eval (cglNode N i : ℂ) | (.uy, i) => pUy.eval (cglNode N i : ℂ)
  | (.phi₂, i) => pPhi₂.eval (cglNode N i : ℂ) | (.psi₂, i) => pPsi₂.eval (cglNode N i : ℂ)
/-- Definitional unfolding of `polyCollocVec`. -/
lemma polyCollocVec_def (N : ℕ) (pPhi₁ pPsi₁ pUx pUy pPhi₂ pPsi₂ : ℂ[X])
    (s : CollocationSlot) (i : Fin N) :
    polyCollocVec N pPhi₁ pPsi₁ pUx pUy pPhi₂ pPsi₂ (s, i) =
      match s with
      | .phi₁ => pPhi₁.eval (cglNode N i : ℂ) | .psi₁ => pPsi₁.eval (cglNode N i : ℂ)
      | .ux => pUx.eval (cglNode N i : ℂ) | .uy => pUy.eval (cglNode N i : ℂ)
      | .phi₂ => pPhi₂.eval (cglNode N i : ℂ) | .psi₂ => pPsi₂.eval (cglNode N i : ℂ) := by
  cases s <;> rfl

/-- Core polynomial profile `y ↦ p(y / d)` pulled back along the linear core map. -/
noncomputable def corePolyProfile (d : ℝ) (p : ℂ[X]) (y : ℝ) : ℂ := p.eval ((y : ℂ) / (d : ℂ))
/-- Definitional unfolding of `corePolyProfile`. -/
lemma corePolyProfile_def (d : ℝ) (p : ℂ[X]) :
    corePolyProfile d p = fun y : ℝ ↦ p.eval ((y : ℂ) / (d : ℂ)) := by rfl
/-- Evaluation formula for `corePolyProfile`. -/
@[simp, grind =] lemma corePolyProfile_apply (d : ℝ) (p : ℂ[X]) (y : ℝ) :
    corePolyProfile d p y = p.eval ((y : ℂ) / (d : ℂ)) := by rfl

/-- Left exterior rational profile `y ↦ p(chebyshevLeftInv d ζ y)` on the complex `y`-plane. -/
noncomputable def leftRationalProfile (d : ℝ) (ζ : ℂ) (p : ℂ[X]) (y : ℂ) : ℂ :=
  p.eval (chebyshevLeftInv (d : ℂ) ζ y)
/-- Definitional unfolding of `leftRationalProfile`. -/
lemma leftRationalProfile_def (d : ℝ) (ζ : ℂ) (p : ℂ[X]) :
    leftRationalProfile d ζ p = fun y : ℂ ↦ p.eval (chebyshevLeftInv (d : ℂ) ζ y) := by rfl
/-- Evaluation formula for `leftRationalProfile`. -/
@[simp, grind =] lemma leftRationalProfile_apply (d : ℝ) (ζ : ℂ) (p : ℂ[X]) (y : ℂ) :
    leftRationalProfile d ζ p y = p.eval (chebyshevLeftInv (d : ℂ) ζ y) := by rfl

/-- Right exterior rational profile `y ↦ p(chebyshevRightInv d ζ y)` on the complex `y`-plane. -/
noncomputable def rightRationalProfile (d : ℝ) (ζ : ℂ) (p : ℂ[X]) (y : ℂ) : ℂ :=
  p.eval (chebyshevRightInv (d : ℂ) ζ y)
/-- Definitional unfolding of `rightRationalProfile`. -/
lemma rightRationalProfile_def (d : ℝ) (ζ : ℂ) (p : ℂ[X]) :
    rightRationalProfile d ζ p = fun y : ℂ ↦ p.eval (chebyshevRightInv (d : ℂ) ζ y) := by rfl
/-- Evaluation formula for `rightRationalProfile`. -/
@[simp, grind =] lemma rightRationalProfile_apply (d : ℝ) (ζ : ℂ) (p : ℂ[X]) (y : ℂ) :
    rightRationalProfile d ζ p y = p.eval (chebyshevRightInv (d : ℂ) ζ y) := by rfl

private lemma deriv_restrict_ofReal {F : ℂ → ℂ} {y : ℝ} (hF : DifferentiableAt ℂ F (y : ℂ)) :
    deriv (fun r : ℝ ↦ F (r : ℂ)) y = deriv F (y : ℂ) :=
  ((hF.hasFDerivAt.restrictScalars ℝ).comp y Complex.ofRealCLM.hasFDerivAt).hasDerivAt.deriv

private lemma iteratedDeriv_two_restrict_ofReal {F : ℂ → ℂ} {y : ℝ}
    (hF : ContDiffAt ℂ 2 F (y : ℂ)) :
    iteratedDeriv 2 (fun r : ℝ ↦ F (r : ℂ)) y = iteratedDeriv 2 F (y : ℂ) := by
  have hdiff_ev : ∀ᶠ z : ℂ in 𝓝 (y : ℂ), DifferentiableAt ℂ F z :=
    (hF.eventually (by simp)).mono fun _ hz ↦ (hz.of_le (by norm_num)).differentiableAt one_ne_zero
  have hev : deriv (fun r : ℝ ↦ F (r : ℂ)) =ᶠ[𝓝 y] fun r : ℝ ↦ deriv F (r : ℂ) :=
    (Complex.continuous_ofReal.continuousAt.eventually hdiff_ev).mono fun _ hr ↦
      deriv_restrict_ofReal hr
  have hdF : DifferentiableAt ℂ (deriv F) (y : ℂ) := by
    rw [show deriv F = fun z ↦ fderiv ℂ F z 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).differentiableAt.comp (y : ℂ)
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, deriv_restrict_ofReal hdF,
    iteratedDeriv_succ, iteratedDeriv_one]

private lemma contDiffAt_poly_eval (p : ℂ[X]) (z : ℂ) :
    ContDiffAt ℂ 2 (fun x : ℂ ↦ p.eval x) z := by
  simpa using (p.contDiff_aeval (𝕜 := ℂ) 2).contDiffAt

private lemma corePolyProfile_colloc_eq {N : ℕ} (hN : 2 ≤ N) {d : ℝ} (hd : d ≠ 0) {p : ℂ[X]}
    (hp : p.degree < N) (k : Fin N) :
    corePolyProfile d p (coreNode N d k) = p.eval (cglNode N k : ℂ) ∧
      deriv (corePolyProfile d p) (coreNode N d k) =
        (coreDiffMatrix₁ N d *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) k ∧
      iteratedDeriv 2 (corePolyProfile d p) (coreNode N d k) =
        (coreDiffMatrix₂ N d *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) k := by
  have hc2 : ContDiffAt ℂ 2 (fun w : ℂ ↦ p.eval (w / (d : ℂ))) (coreNode N d k : ℂ) :=
    (contDiffAt_poly_eval p _).comp (coreNode N d k : ℂ) (contDiffAt_id.div_const (d : ℂ))
  have hdiff : DifferentiableAt ℂ (fun w : ℂ ↦ p.eval (w / (d : ℂ))) (coreNode N d k : ℂ) :=
    (hc2.of_le (by norm_num)).differentiableAt one_ne_zero
  have hquot : (coreNode N d k : ℂ) / (d : ℂ) = (cglNode N k : ℂ) := by
    rw [coreNode_apply, Complex.ofReal_mul]; exact mul_div_cancel_left₀ _ (by exact_mod_cast hd)
  exact ⟨by rw [corePolyProfile_apply, hquot],
    by rw [corePolyProfile_def, deriv_restrict_ofReal hdiff,
      coreDiffMatrix₁_mulVec_eval_poly hN hd hp],
    by rw [corePolyProfile_def, iteratedDeriv_two_restrict_ofReal hc2,
      coreDiffMatrix₂_mulVec_eval_poly hN hd hp]⟩

private lemma leftRationalProfile_interface_eq {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0)
    {p : ℂ[X]} (hp : p.degree < N) :
    leftRationalProfile d ζ p ((-d : ℝ) : ℂ) = p.eval (cglNode N ⟨N - 1, by omega⟩ : ℂ) ∧
      deriv (fun r : ℝ ↦ leftRationalProfile d ζ p (r : ℂ)) (-d) =
        (leftExteriorDiff₁ N ζ *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) ⟨N - 1, by omega⟩ ∧
      iteratedDeriv 2 (fun r : ℝ ↦ leftRationalProfile d ζ p (r : ℂ)) (-d) =
        (leftExteriorDiff₂ N ζ *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) ⟨N - 1, by omega⟩ := by
  have hnode : ((-d : ℝ) : ℂ) = leftMappedNode N d ζ ⟨N - 1, by omega⟩ := by
    rw [Complex.ofReal_neg, (leftMappedNode_last hN d ζ).symm]
  have hy : ζ - (((-d : ℝ) : ℂ) + (d : ℂ)) ≠ 0 := by simpa [Complex.ofReal_neg] using hζ
  have hc2 : ContDiffAt ℂ 2 (leftRationalProfile d ζ p) ((-d : ℝ) : ℂ) :=
    (contDiffAt_poly_eval p _).comp _ (contDiffAt_chebyshevLeftInv 2 (d : ℂ) ζ _ hy)
  have hdiff := (hc2.of_le (by norm_num)).differentiableAt one_ne_zero
  have hk : 0 < (⟨N - 1, by omega⟩ : Fin N).val := by dsimp; omega
  exact ⟨by rw [hnode, leftRationalProfile_apply, chebyshevLeftInv_leftMappedNode hN d hζ hk],
    by rw [deriv_restrict_ofReal hdiff, hnode, leftRationalProfile_def,
      leftExteriorDiff₁_mulVec_eval_poly hN d hζ hp hk],
    by rw [iteratedDeriv_two_restrict_ofReal hc2, hnode, leftRationalProfile_def,
      leftExteriorDiff₂_mulVec_eval_poly hN d hζ hp hk]⟩

private lemma rightRationalProfile_interface_eq {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0)
    {p : ℂ[X]} (hp : p.degree < N) :
    rightRationalProfile d ζ p (d : ℂ) = p.eval (cglNode N ⟨0, by omega⟩ : ℂ) ∧
      deriv (fun r : ℝ ↦ rightRationalProfile d ζ p (r : ℂ)) d =
        (rightExteriorDiff₁ N ζ *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) ⟨0, by omega⟩ ∧
      iteratedDeriv 2 (fun r : ℝ ↦ rightRationalProfile d ζ p (r : ℂ)) d =
        (rightExteriorDiff₂ N ζ *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) ⟨0, by omega⟩ := by
  have hnode : (d : ℂ) = rightMappedNode N d ζ ⟨0, by omega⟩ := (rightMappedNode_zero hN d ζ).symm
  have hy : ζ + ((d : ℂ) - (d : ℂ)) ≠ 0 := by simpa using hζ
  have hc2 : ContDiffAt ℂ 2 (rightRationalProfile d ζ p) (d : ℂ) :=
    (contDiffAt_poly_eval p _).comp _ (contDiffAt_chebyshevRightInv 2 (d : ℂ) ζ _ hy)
  have hdiff := (hc2.of_le (by norm_num)).differentiableAt one_ne_zero
  have hk : (⟨0, by omega⟩ : Fin N).val < N - 1 := by dsimp; omega
  exact ⟨by rw [hnode, rightRationalProfile_apply, chebyshevRightInv_rightMappedNode hN d hζ hk],
    by rw [deriv_restrict_ofReal hdiff, hnode, rightRationalProfile_def,
      rightExteriorDiff₁_mulVec_eval_poly hN d hζ hp hk],
    by rw [iteratedDeriv_two_restrict_ofReal hc2, hnode, rightRationalProfile_def,
      rightExteriorDiff₂_mulVec_eval_poly hN d hζ hp hk]⟩

/-- Polynomial and rational-pullback collocation exactness (`3 ≤ N`, `cfg.Nonzero`): polynomial
profiles of degree `< N` satisfying the governing equations at the finite mapped nodes, vanishing
at the infinite CGL endpoints, and satisfying continuous `IsInterfaceContinuity` at `-d` and `+d`
produce an exact kernel vector of the `6N × 6N` quadratic collocation pencil. -/
theorem scmQuadPencil_mulVec_polyCollocVec_eq_zero (w : SandwichedWaveguide) (omega : ℝ)
    {cfg : ExteriorPathScalings} (hcfg : cfg.Nonzero) {N : ℕ} (hN : 3 ≤ N) (kx : ℂ)
    {pPhi₁ pPsi₁ pUx pUy pPhi₂ pPsi₂ : ℂ[X]}
    (hdPhi₁ : pPhi₁.degree < N) (hdPsi₁ : pPsi₁.degree < N)
    (hdUx : pUx.degree < N) (hdUy : pUy.degree < N)
    (hdPhi₂ : pPhi₂.degree < N) (hdPsi₂ : pPsi₂.degree < N)
    (hCore : ∀ k : Fin N, 0 < k.val → k.val < N - 1 → IsWaveguideMotion w.core omega kx
      (corePolyProfile w.halfThickness pUx) (corePolyProfile w.halfThickness pUy)
      (coreNode N w.halfThickness k))
    (hLeftPhi : ∀ k : Fin N, 0 < k.val → k.val < N - 1 → halfSpaceLongitudinalExpr w.halfSpace₁
      omega kx (leftRationalProfile w.halfThickness cfg.zetaPhi₁ pPhi₁
        (leftMappedNode N w.halfThickness cfg.zetaPhi₁ k))
      (iteratedDeriv 2 (leftRationalProfile w.halfThickness cfg.zetaPhi₁ pPhi₁)
        (leftMappedNode N w.halfThickness cfg.zetaPhi₁ k)) = 0)
    (hLeftPsi : ∀ k : Fin N, 0 < k.val → k.val < N - 1 → halfSpaceShearExpr w.halfSpace₁ omega kx
      (leftRationalProfile w.halfThickness cfg.zetaPsi₁ pPsi₁
        (leftMappedNode N w.halfThickness cfg.zetaPsi₁ k))
      (iteratedDeriv 2 (leftRationalProfile w.halfThickness cfg.zetaPsi₁ pPsi₁)
        (leftMappedNode N w.halfThickness cfg.zetaPsi₁ k)) = 0)
    (hRightPhi : ∀ k : Fin N, 0 < k.val → k.val < N - 1 → halfSpaceLongitudinalExpr w.halfSpace₂
      omega kx (rightRationalProfile w.halfThickness cfg.zetaPhi₂ pPhi₂
        (rightMappedNode N w.halfThickness cfg.zetaPhi₂ k))
      (iteratedDeriv 2 (rightRationalProfile w.halfThickness cfg.zetaPhi₂ pPhi₂)
        (rightMappedNode N w.halfThickness cfg.zetaPhi₂ k)) = 0)
    (hRightPsi : ∀ k : Fin N, 0 < k.val → k.val < N - 1 → halfSpaceShearExpr w.halfSpace₂ omega kx
      (rightRationalProfile w.halfThickness cfg.zetaPsi₂ pPsi₂
        (rightMappedNode N w.halfThickness cfg.zetaPsi₂ k))
      (iteratedDeriv 2 (rightRationalProfile w.halfThickness cfg.zetaPsi₂ pPsi₂)
        (rightMappedNode N w.halfThickness cfg.zetaPsi₂ k)) = 0)
    (hInfPhi₁ : pPhi₁.eval (-1) = 0) (hInfPsi₁ : pPsi₁.eval (-1) = 0)
    (hInfPhi₂ : pPhi₂.eval 1 = 0) (hInfPsi₂ : pPsi₂.eval 1 = 0)
    (hIface₀ : IsInterfaceContinuity w.core w.halfSpace₁ kx
      (corePolyProfile w.halfThickness pUx) (corePolyProfile w.halfThickness pUy)
      (fun y : ℝ ↦ leftRationalProfile w.halfThickness cfg.zetaPhi₁ pPhi₁ (y : ℂ))
      (fun y : ℝ ↦ leftRationalProfile w.halfThickness cfg.zetaPsi₁ pPsi₁ (y : ℂ))
      (w.interfaceCoord 0))
    (hIface₁ : IsInterfaceContinuity w.core w.halfSpace₂ kx
      (corePolyProfile w.halfThickness pUx) (corePolyProfile w.halfThickness pUy)
      (fun y : ℝ ↦ rightRationalProfile w.halfThickness cfg.zetaPhi₂ pPhi₂ (y : ℂ))
      (fun y : ℝ ↦ rightRationalProfile w.halfThickness cfg.zetaPsi₂ pPsi₂ (y : ℂ))
      (w.interfaceCoord 1)) :
    Matrix.quadPencilEval (scmL₂ w omega cfg N) (scmL₁ w omega cfg N) (scmL₀ w omega cfg N) kx *ᵥ
      polyCollocVec N pPhi₁ pPsi₁ pUx pUy pPhi₂ pPsi₂ = 0 := by
  have hN2 : 2 ≤ N := by omega
  have hd : w.halfThickness ≠ 0 := w.halfThickness_pos.ne'
  obtain ⟨hζPhi₁, hζPsi₁, hζPhi₂, hζPsi₂⟩ := cfg.nonzero_iff.mp hcfg
  set u := polyCollocVec N pPhi₁ pPsi₁ pUx pUy pPhi₂ pPsi₂
  have hsl_phi₁ : collocSlice u .phi₁ = fun i ↦ pPhi₁.eval (cglNode N i : ℂ) := by
    rw [collocSlice_def]; rfl
  have hsl_psi₁ : collocSlice u .psi₁ = fun i ↦ pPsi₁.eval (cglNode N i : ℂ) := by
    rw [collocSlice_def]; rfl
  have hsl_ux : collocSlice u .ux = fun i ↦ pUx.eval (cglNode N i : ℂ) := by
    rw [collocSlice_def]; rfl
  have hsl_uy : collocSlice u .uy = fun i ↦ pUy.eval (cglNode N i : ℂ) := by
    rw [collocSlice_def]; rfl
  have hsl_phi₂ : collocSlice u .phi₂ = fun i ↦ pPhi₂.eval (cglNode N i : ℂ) := by
    rw [collocSlice_def]; rfl
  have hsl_psi₂ : collocSlice u .psi₂ = fun i ↦ pPsi₂.eval (cglNode N i : ℂ) := by
    rw [collocSlice_def]; rfl
  rw [scmQuadPencil_mulVec_eq_zero_iff w omega cfg hN, isScmGoverningCollocation_iff,
    isScmInterfaceAt_iff, isScmInterfaceAt_iff, isScmInfinityDirichlet_iff]
  simp only [hsl_phi₁, hsl_psi₁, hsl_ux, hsl_uy, hsl_phi₂, hsl_psi₂]
  refine ⟨⟨fun k hk0 hkN ↦ ?_, fun k hk0 hkN ↦ ?_, fun k hk0 hkN ↦ ?_, fun k hk0 hkN ↦ ?_,
    fun k hk0 hkN ↦ ?_, fun k hk0 hkN ↦ ?_⟩, ?_, ?_, ?_⟩
  · have h0 := hLeftPhi k hk0 hkN
    rwa [leftRationalProfile_apply, chebyshevLeftInv_leftMappedNode hN2 _ hζPhi₁ hk0,
      leftRationalProfile_def, ← leftExteriorDiff₂_mulVec_eval_poly hN2 _ hζPhi₁ hdPhi₁ hk0] at h0
  · have h0 := hLeftPsi k hk0 hkN
    rwa [leftRationalProfile_apply, chebyshevLeftInv_leftMappedNode hN2 _ hζPsi₁ hk0,
      leftRationalProfile_def, ← leftExteriorDiff₂_mulVec_eval_poly hN2 _ hζPsi₁ hdPsi₁ hk0] at h0
  · obtain ⟨hx, -⟩ := (isWaveguideMotion_iff _ _ _ _ _ _).mp (hCore k hk0 hkN)
    rw [isWaveguideMotionX_iff] at hx
    obtain ⟨hux0, -, hux2⟩ := corePolyProfile_colloc_eq hN2 hd hdUx k
    obtain ⟨-, huy1, -⟩ := corePolyProfile_colloc_eq hN2 hd hdUy k
    rwa [hux0, huy1, hux2] at hx
  · obtain ⟨-, hy⟩ := (isWaveguideMotion_iff _ _ _ _ _ _).mp (hCore k hk0 hkN)
    rw [isWaveguideMotionY_iff] at hy
    obtain ⟨-, hux1, -⟩ := corePolyProfile_colloc_eq hN2 hd hdUx k
    obtain ⟨huy0, -, huy2⟩ := corePolyProfile_colloc_eq hN2 hd hdUy k
    rwa [huy0, hux1, huy2] at hy
  · have h0 := hRightPhi k hk0 hkN
    rwa [rightRationalProfile_apply, chebyshevRightInv_rightMappedNode hN2 _ hζPhi₂ hkN,
      rightRationalProfile_def, ← rightExteriorDiff₂_mulVec_eval_poly hN2 _ hζPhi₂ hdPhi₂ hkN]
      at h0
  · have h0 := hRightPsi k hk0 hkN
    rwa [rightRationalProfile_apply, chebyshevRightInv_rightMappedNode hN2 _ hζPsi₂ hkN,
      rightRationalProfile_def, ← rightExteriorDiff₂_mulVec_eval_poly hN2 _ hζPsi₂ hdPsi₂ hkN]
      at h0
  · rw [w.interfaceCoord_zero, isInterfaceContinuity_iff] at hIface₀
    obtain ⟨hux0, hux1, -⟩ := corePolyProfile_colloc_eq hN2 hd hdUx ⟨0, by omega⟩
    obtain ⟨huy0, huy1, -⟩ := corePolyProfile_colloc_eq hN2 hd hdUy ⟨0, by omega⟩
    rw [coreNode_zero hN2] at hux0 hux1 huy0 huy1
    obtain ⟨hp0, hp1, hp2⟩ := leftRationalProfile_interface_eq hN2 w.halfThickness hζPhi₁ hdPhi₁
    obtain ⟨hs0, hs1, hs2⟩ := leftRationalProfile_interface_eq hN2 w.halfThickness hζPsi₁ hdPsi₁
    rwa [hux0, hux1, huy0, huy1, hp0, hp1, hp2, hs0, hs1, hs2] at hIface₀
  · rw [w.interfaceCoord_one, isInterfaceContinuity_iff] at hIface₁
    obtain ⟨hux0, hux1, -⟩ := corePolyProfile_colloc_eq hN2 hd hdUx ⟨N - 1, by omega⟩
    obtain ⟨huy0, huy1, -⟩ := corePolyProfile_colloc_eq hN2 hd hdUy ⟨N - 1, by omega⟩
    rw [coreNode_last hN2] at hux0 hux1 huy0 huy1
    obtain ⟨hp0, hp1, hp2⟩ := rightRationalProfile_interface_eq hN2 w.halfThickness hζPhi₂ hdPhi₂
    obtain ⟨hs0, hs1, hs2⟩ := rightRationalProfile_interface_eq hN2 w.halfThickness hζPsi₂ hdPsi₂
    rwa [hux0, hux1, huy0, huy1, hp0, hp1, hp2, hs0, hs1, hs2] at hIface₁
  · dsimp only [u]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [polyCollocVec_def]; dsimp only
      rw [cglNode_zero hN2, Complex.ofReal_neg, Complex.ofReal_one, hInfPhi₁]
    · rw [polyCollocVec_def]; dsimp only
      rw [cglNode_zero hN2, Complex.ofReal_neg, Complex.ofReal_one, hInfPsi₁]
    · rw [polyCollocVec_def]; dsimp only
      rw [cglNode_last hN2, Complex.ofReal_one, hInfPhi₂]
    · rw [polyCollocVec_def]; dsimp only
      rw [cglNode_last hN2, Complex.ofReal_one, hInfPsi₂]

/-! ### Structural Singularity of `scmL₂`, Companion Linearization, and Benchmarks -/

/-- Row `(.ux, ⟨0, hN⟩)` of `scmL₂ w omega cfg N` is identically zero (`1 ≤ N`). -/
@[simp, grind =] theorem scmL₂_ux_zero_row (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) {N : ℕ} (hN : 1 ≤ N) (col : CollocationSlot × Fin N) :
    scmL₂ w omega cfg N (.ux, ⟨0, hN⟩) col = 0 := by simp [scmL₂_def]

/-- Structural singularity of `scmL₂` (`1 ≤ N`): `(scmL₂ w omega cfg N).det = 0`. -/
theorem det_scmL₂_eq_zero (w : SandwichedWaveguide) (omega : ℝ) (cfg : ExteriorPathScalings)
    {N : ℕ} (hN : 1 ≤ N) : (scmL₂ w omega cfg N).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero (.ux, ⟨0, hN⟩) (scmL₂_ux_zero_row w omega cfg hN)

/-- Structural non-invertibility of `scmL₂` (`1 ≤ N`): `¬ IsUnit (scmL₂ w omega cfg N)`. -/
theorem not_isUnit_scmL₂ (w : SandwichedWaveguide) (omega : ℝ) (cfg : ExteriorPathScalings)
    {N : ℕ} (hN : 1 ≤ N) : ¬ IsUnit (scmL₂ w omega cfg N) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_scmL₂_eq_zero w omega cfg hN]; exact not_isUnit_zero

/-- Non-invertibility of `Matrix.quadPencilCompanionB (scmL₂ ...)` (`1 ≤ N`). -/
theorem not_isUnit_quadPencilCompanionB_scmL₂ (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsUnit (Matrix.quadPencilCompanionB (scmL₂ w omega cfg N)) := by
  rw [Matrix.isUnit_quadPencilCompanionB_iff]; exact not_isUnit_scmL₂ w omega cfg hN

/-- First companion `12N × 12N` linear pencil `kx • B - A` of `(scmL₂, scmL₁, scmL₀)`. -/
noncomputable def scmCompanionPencil (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) (N : ℕ) (kx : ℂ) :
    Matrix ((CollocationSlot × Fin N) ⊕ (CollocationSlot × Fin N))
      ((CollocationSlot × Fin N) ⊕ (CollocationSlot × Fin N)) ℂ :=
  Matrix.quadPencilLinearize (scmL₂ w omega cfg N) (scmL₁ w omega cfg N) (scmL₀ w omega cfg N) kx
/-- Definitional unfolding of `scmCompanionPencil`. -/
lemma scmCompanionPencil_def (w : SandwichedWaveguide) (omega : ℝ) (cfg : ExteriorPathScalings)
    (N : ℕ) (kx : ℂ) : scmCompanionPencil w omega cfg N kx =
      Matrix.quadPencilLinearize (scmL₂ w omega cfg N) (scmL₁ w omega cfg N)
        (scmL₀ w omega cfg N) kx := by rfl

/-- Exact determinant identity `(scmCompanionPencil ...).det = (Matrix.quadPencilEval ...).det`. -/
theorem det_scmCompanionPencil (w : SandwichedWaveguide) (omega : ℝ) (cfg : ExteriorPathScalings)
    (N : ℕ) (kx : ℂ) : (scmCompanionPencil w omega cfg N kx).det =
      (Matrix.quadPencilEval (scmL₂ w omega cfg N) (scmL₁ w omega cfg N)
        (scmL₀ w omega cfg N) kx).det := by
  rw [scmCompanionPencil_def w omega cfg N kx, Matrix.det_quadPencilLinearize]

/-- Block-vector kernel equivalence for `scmCompanionPencil` without `IsUnit scmL₂`. -/
theorem scmCompanionPencil_mulVec_elim_iff (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) (N : ℕ) (kx : ℂ) (v u : CollocationSlot × Fin N → ℂ) :
    scmCompanionPencil w omega cfg N kx *ᵥ Sum.elim v u = 0 ↔ v = kx • u ∧
      Matrix.quadPencilEval (scmL₂ w omega cfg N) (scmL₁ w omega cfg N)
        (scmL₀ w omega cfg N) kx *ᵥ u = 0 := by
  rw [scmCompanionPencil_def w omega cfg N kx, Matrix.quadPencilLinearize_mulVec_elim_iff]

/-- Nontrivial eigenvector equivalence between `scmCompanionPencil` and `(kx^2 L₂ + kx L₁ + L₀)`. -/
theorem exists_mulVec_eq_zero_scmCompanionPencil_iff (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) (N : ℕ) (kx : ℂ) :
    (∃ z : (CollocationSlot × Fin N) ⊕ (CollocationSlot × Fin N) → ℂ,
        z ≠ 0 ∧ scmCompanionPencil w omega cfg N kx *ᵥ z = 0) ↔
      (∃ u : CollocationSlot × Fin N → ℂ, u ≠ 0 ∧
        (kx ^ 2 • scmL₂ w omega cfg N + kx • scmL₁ w omega cfg N +
          scmL₀ w omega cfg N) *ᵥ u = 0) := by
  rw [scmCompanionPencil_def w omega cfg N kx,
    Matrix.exists_mulVec_eq_zero_quadPencilLinearize_iff, Matrix.quadPencilEval_def]

/-- Explicit `ℂ`-linear isomorphism between the quadratic and companion collocation kernels. -/
noncomputable def scmCompanionKerEquiv (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) (N : ℕ) (kx : ℂ) :
    LinearMap.ker (Matrix.quadPencilEval (scmL₂ w omega cfg N) (scmL₁ w omega cfg N)
        (scmL₀ w omega cfg N) kx).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker (scmCompanionPencil w omega cfg N kx).mulVecLin :=
  Matrix.quadPencilLinearizeKerEquiv (scmL₂ w omega cfg N) (scmL₁ w omega cfg N)
    (scmL₀ w omega cfg N) kx

/-- Exact `±k_x` pairing of nontrivial eigenvectors for the `12N × 12N` companion linearization. -/
theorem exists_mulVec_eq_zero_scmCompanionPencil_neg_iff (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) (N : ℕ) (kx : ℂ) :
    (∃ z : (CollocationSlot × Fin N) ⊕ (CollocationSlot × Fin N) → ℂ,
        z ≠ 0 ∧ scmCompanionPencil w omega cfg N (-kx) *ᵥ z = 0) ↔
      (∃ z : (CollocationSlot × Fin N) ⊕ (CollocationSlot × Fin N) → ℂ,
        z ≠ 0 ∧ scmCompanionPencil w omega cfg N kx *ᵥ z = 0) := by
  rw [scmCompanionPencil_def, scmCompanionPencil_def,
    Matrix.exists_mulVec_eq_zero_quadPencilLinearize_iff,
    Matrix.exists_mulVec_eq_zero_quadPencilLinearize_iff]
  exact exists_mulVec_eq_zero_scmQuadPencil_neg_iff w omega cfg N kx

/-- Exact `±k_x` singularity symmetry for the `12N × 12N` companion pencil determinant. -/
theorem det_scmCompanionPencil_eq_zero_neg_iff (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) (N : ℕ) (kx : ℂ) :
    (scmCompanionPencil w omega cfg N (-kx)).det = 0 ↔
      (scmCompanionPencil w omega cfg N kx).det = 0 := by
  rw [det_scmCompanionPencil, det_scmCompanionPencil,
    ← Matrix.exists_mulVec_eq_zero_quadPencilEval_iff_det_eq_zero,
    ← Matrix.exists_mulVec_eq_zero_quadPencilEval_iff_det_eq_zero]
  exact exists_mulVec_eq_zero_scmQuadPencil_neg_iff w omega cfg N kx

/-- Concrete instantiation on `epoxyAluminiumWaveguide` at `N = 50` (`300 × 300` quadratic
collocation pencil and `600 × 600` companion linearization). -/
theorem epoxyAluminium_scm_N50 (omega : ℝ) (cfg : ExteriorPathScalings) (kx : ℂ) :
    let w := epoxyAluminiumWaveguide
    Fintype.card (CollocationSlot × Fin 50) = 300 ∧
      Fintype.card ((CollocationSlot × Fin 50) ⊕ (CollocationSlot × Fin 50)) = 600 ∧
      (scmL₂ w omega cfg 50).det = 0 ∧ ¬ IsUnit (scmL₂ w omega cfg 50) ∧
      (scmCompanionPencil w omega cfg 50 kx).det =
        (Matrix.quadPencilEval (scmL₂ w omega cfg 50) (scmL₁ w omega cfg 50)
          (scmL₀ w omega cfg 50) kx).det ∧
      ((∃ z ≠ 0, scmCompanionPencil w omega cfg 50 kx *ᵥ z = 0) ↔
        (∃ u ≠ 0, (kx ^ 2 • scmL₂ w omega cfg 50 + kx • scmL₁ w omega cfg 50 +
          scmL₀ w omega cfg 50) *ᵥ u = 0)) := by
  intro w
  exact ⟨by simp, by simp, det_scmL₂_eq_zero w omega cfg (by omega),
    not_isUnit_scmL₂ w omega cfg (by omega), det_scmCompanionPencil w omega cfg 50 kx,
    exists_mulVec_eq_zero_scmCompanionPencil_iff w omega cfg 50 kx⟩

private lemma poly_deg_lt_three_even (c₀ c₂ : ℂ) :
    (Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X ^ 2).degree < ((3 : ℕ) : WithBot ℕ) :=
  (Polynomial.degree_add_le _ _).trans_lt (max_lt_iff.mpr
    ⟨Polynomial.degree_C_le.trans_lt (by decide),
      (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by decide)⟩)

private lemma cglDiff₁_even_quad_three (c₀ c₂ : ℂ) :
    ((cglDiffMatrix₁ 3).map Complex.ofReal *ᵥ
        fun i ↦ (Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X ^ 2).eval (cglNode 3 i : ℂ)) =
      fun j ↦ 2 * c₂ * (cglNode 3 j : ℂ) := by
  have hd := poly_deg_lt_three_even c₀ c₂
  have hd1 : (Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X ^ 2).derivative =
      Polynomial.C (2 * c₂) * Polynomial.X := by simp [Polynomial.C_mul, map_ofNat]; ring
  rw [cglDiffMatrix₁_map_ofReal_mulVec_eval_poly (by omega) hd, hd1]
  funext j; simp

private lemma cglDiff₂_even_quad_three (c₀ c₂ : ℂ) :
    ((cglDiffMatrix₂ 3).map Complex.ofReal *ᵥ
        fun i ↦ (Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X ^ 2).eval (cglNode 3 i : ℂ)) =
      fun _ ↦ 2 * c₂ := by
  have hd := poly_deg_lt_three_even c₀ c₂
  have hd1 : (Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X ^ 2).derivative =
      Polynomial.C (2 * c₂) * Polynomial.X := by simp [Polynomial.C_mul, map_ofNat]; ring
  have hd2 : (Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X ^ 2).derivative.derivative =
      Polynomial.C (2 * c₂) := by rw [hd1]; simp
  rw [cglDiffMatrix₂_map_ofReal_mulVec_eval_poly (by omega) hd, hd2]
  funext _; simp

/-- Concrete `N = 3` non-vacuity and nontrivial-eigenmode witness on `epoxyAluminiumWaveguide`:
degree-`2` polynomial profiles with `0 < omega` and `cfg.Nonzero` satisfy all continuous governing,
infinity-endpoint, and `IsInterfaceContinuity` hypotheses of
`scmQuadPencil_mulVec_polyCollocVec_eq_zero`, yielding explicit nonzero kernel vectors for both the
`18 × 18` quadratic collocation pencil and its `36 × 36` companion linearization. -/
theorem epoxyAluminium_scm_N3_nontrivial_eigenmode :
    let w := epoxyAluminiumWaveguide
    Fintype.card (CollocationSlot × Fin 3) = 18 ∧
      Fintype.card ((CollocationSlot × Fin 3) ⊕ (CollocationSlot × Fin 3)) = 36 ∧
      ∃ (omega : ℝ) (cfg : ExteriorPathScalings) (pUx pPsi₁ pPsi₂ : ℂ[X]),
        0 < omega ∧ cfg.Nonzero ∧ ¬ IsUnit (scmL₂ w omega cfg 3) ∧
        pUx.degree < (3 : ℕ) ∧ pPsi₁.degree < (3 : ℕ) ∧ pPsi₂.degree < (3 : ℕ) ∧
        IsInterfaceContinuity w.core w.halfSpace₁ 0
          (corePolyProfile w.halfThickness pUx) (corePolyProfile w.halfThickness 0)
          (fun y : ℝ ↦ leftRationalProfile w.halfThickness cfg.zetaPhi₁ 0 (y : ℂ))
          (fun y : ℝ ↦ leftRationalProfile w.halfThickness cfg.zetaPsi₁ pPsi₁ (y : ℂ))
          (w.interfaceCoord 0) ∧
        IsInterfaceContinuity w.core w.halfSpace₂ 0
          (corePolyProfile w.halfThickness pUx) (corePolyProfile w.halfThickness 0)
          (fun y : ℝ ↦ rightRationalProfile w.halfThickness cfg.zetaPhi₂ 0 (y : ℂ))
          (fun y : ℝ ↦ rightRationalProfile w.halfThickness cfg.zetaPsi₂ pPsi₂ (y : ℂ))
          (w.interfaceCoord 1) ∧
        polyCollocVec 3 0 pPsi₁ pUx 0 0 pPsi₂ ≠ 0 ∧
        Matrix.quadPencilEval (scmL₂ w omega cfg 3) (scmL₁ w omega cfg 3)
          (scmL₀ w omega cfg 3) 0 *ᵥ polyCollocVec 3 0 pPsi₁ pUx 0 0 pPsi₂ = 0 ∧
        (∃ z ≠ 0, scmCompanionPencil w omega cfg 3 0 *ᵥ z = 0) := by
  intro w; refine ⟨by simp, by simp, ?_⟩
  have hmc_mu := w.core.mu_pos; have hmc_rho := w.core.rho_pos
  have hm₂_mu := w.halfSpace₂.mu_pos; have hm₂_rho := w.halfSpace₂.rho_pos
  set A : ℝ := (w.core.rho * w.halfSpace₂.mu) / (w.halfSpace₂.rho * w.core.mu)
  set B : ℝ := w.core.rho / w.halfSpace₂.rho
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  set S : ℝ := Real.sqrt (B ^ 2 + 64 * A)
  have hS_sq : S ^ 2 = B ^ 2 + 64 * A := Real.sq_sqrt (by positivity)
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  set r : ℝ := (-B + S) / (2 * A)
  have hgt : B < S := by nlinarith [hS_sq, hA_pos, hB_pos, hS_nonneg]
  have hr_pos : 0 < r := div_pos (by linarith [hgt]) (by positivity)
  have hr_quad : A * r ^ 2 + B * r = 16 := by
    dsimp [r]; field_simp [(by positivity : (2 * A) ≠ 0)]; nlinarith [hS_sq]
  set ζ : ℂ := ((1 / r : ℝ) : ℂ)
  have hζ_ne : ζ ≠ 0 := Complex.ofReal_ne_zero.mpr (one_div_pos.mpr hr_pos).ne'
  have hζ_eq : ζ = 1 / (r : ℂ) := by
    change (((1 : ℝ) / r : ℝ) : ℂ) = 1 / (r : ℂ); push_cast; rfl
  have hr_eq : (r : ℂ) = 1 / ζ := by rw [hζ_eq, one_div_one_div]
  let cfg : ExteriorPathScalings := ⟨ζ, ζ, ζ, ζ⟩
  have hcfg : cfg.Nonzero := cfg.nonzero_iff.mpr ⟨hζ_ne, hζ_ne, hζ_ne, hζ_ne⟩
  set W : ℝ := w.halfSpace₂.mu * r ^ 2 / (2 * w.halfSpace₂.rho)
  have hW_pos : 0 < W := by positivity
  set omega : ℝ := Real.sqrt W
  have homega_sq : omega ^ 2 = W := Real.sq_sqrt hW_pos.le
  set a₂ : ℝ := -4 * (w.halfSpace₂.mu / w.core.mu) * r ^ 2
  set a₀ : ℝ := 4 * r - a₂
  let pUx : ℂ[X] := Polynomial.C (a₀ : ℂ) + Polynomial.C (a₂ : ℂ) * Polynomial.X ^ 2
  let pPsi₁ : ℂ[X] := Polynomial.C 1 + Polynomial.C (-1) * Polynomial.X ^ 2
  let pPsi₂ : ℂ[X] := Polynomial.C (-1) + Polynomial.C 1 * Polynomial.X ^ 2
  have hdUx := poly_deg_lt_three_even (a₀ : ℂ) (a₂ : ℂ)
  have hdPsi₁ := poly_deg_lt_three_even 1 (-1)
  have hdPsi₂ := poly_deg_lt_three_even (-1) 1
  have hd0 : (0 : ℂ[X]).degree < ((3 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe 3
  have hcgl1 : cglNode 3 ⟨1, by decide⟩ = 0 := by simpa using congr_fun cglNode_three_eq.1 1
  have hd_val : w.halfThickness = 1 / 2 := epoxyAluminiumWaveguide_halfThickness
  have hm_symm : w.halfSpace₁ = w.halfSpace₂ := by
    rw [epoxyAluminiumWaveguide_halfSpace₁, epoxyAluminiumWaveguide_halfSpace₂]
  have hCore : ∀ k : Fin 3, 0 < k.val → k.val < 3 - 1 → IsWaveguideMotion w.core omega 0
      (corePolyProfile w.halfThickness pUx) (corePolyProfile w.halfThickness 0)
      (coreNode 3 w.halfThickness k) := by
    intro k hk0 hk2
    have hk1 : k = ⟨1, by decide⟩ := Fin.ext (by dsimp; omega)
    rw [hk1]
    obtain ⟨hux0, hux1, hux2⟩ := corePolyProfile_colloc_eq (by omega) w.halfThickness_pos.ne'
      hdUx ⟨1, by decide⟩
    obtain ⟨huy0, huy1, huy2⟩ := corePolyProfile_colloc_eq (by omega) w.halfThickness_pos.ne'
      hd0 ⟨1, by decide⟩
    rw [isWaveguideMotion_iff, isWaveguideMotionX_iff, isWaveguideMotionY_iff, hux0, hux1, hux2,
      huy0, huy1, huy2, coreDiffMatrix₁_def, coreDiffMatrix₂_def]
    simp only [Matrix.smul_mulVec, cglDiff₁_even_quad_three, cglDiff₂_even_quad_three,
      cglDiffMatrix₁_map_ofReal_mulVec_eval_poly (by omega) hd0,
      cglDiffMatrix₂_map_ofReal_mulVec_eval_poly (by omega) hd0, Polynomial.derivative_zero]
    simp only [Pi.smul_apply, smul_eq_mul, hcgl1, hd_val, Polynomial.eval_zero,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Complex.ofReal_zero, waveguideMotionXExpr_apply,
      waveguideMotionYExpr_apply]
    refine ⟨?_, by ring⟩
    have hcore_eq : w.core.rho * omega ^ 2 * a₀ + 8 * w.core.mu * a₂ = 0 := by
      rw [homega_sq]; dsimp [W, a₀, a₂]
      have hk : w.core.rho * (w.halfSpace₂.mu * r ^ 2 / (2 * w.halfSpace₂.rho)) *
          (4 * r - -4 * (w.halfSpace₂.mu / w.core.mu) * r ^ 2) +
          8 * w.core.mu * (-4 * (w.halfSpace₂.mu / w.core.mu) * r ^ 2) =
          2 * w.halfSpace₂.mu * r ^ 2 * (A * r ^ 2 + B * r - 16) := by
        dsimp [A, B]; field_simp [hmc_mu.ne', hm₂_rho.ne']; ring
      rw [hk, hr_quad]; ring
    have hc := congr_arg Complex.ofReal hcore_eq
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_zero] at hc
    norm_num; linear_combination hc
  have hLeftPsi : ∀ k : Fin 3, 0 < k.val → k.val < 3 - 1 → halfSpaceShearExpr w.halfSpace₁ omega 0
      (leftRationalProfile w.halfThickness cfg.zetaPsi₁ pPsi₁
        (leftMappedNode 3 w.halfThickness cfg.zetaPsi₁ k))
      (iteratedDeriv 2 (leftRationalProfile w.halfThickness cfg.zetaPsi₁ pPsi₁)
        (leftMappedNode 3 w.halfThickness cfg.zetaPsi₁ k)) = 0 := by
    intro k hk0 hk2
    have hk1 : k = ⟨1, by decide⟩ := Fin.ext (by dsimp; omega)
    rw [leftRationalProfile_apply, chebyshevLeftInv_leftMappedNode (by omega) _ hζ_ne hk0,
      leftRationalProfile_def, ← leftExteriorDiff₂_mulVec_eval_poly (by omega) _ hζ_ne hdPsi₁ hk0,
      hk1, leftExteriorDiff₂_def]
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, pPsi₁, cglDiff₁_even_quad_three,
      cglDiff₂_even_quad_three]
    simp only [Matrix.mulVec_diagonal, Pi.add_apply, hcgl1, hm_symm, Complex.ofReal_zero,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, halfSpaceShearExpr_apply]
    have hc := congr_arg Complex.ofReal (show w.halfSpace₂.rho * omega ^ 2 -
        w.halfSpace₂.mu * r ^ 2 / 2 = 0 by
      rw [homega_sq]; dsimp [W]; field_simp [hm₂_rho.ne']; ring)
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_zero] at hc
    rw [hr_eq] at hc; field_simp [hζ_ne] at hc ⊢; linear_combination 2 * hc
  have hRightPsi : ∀ k : Fin 3, 0 < k.val → k.val < 3 - 1 → halfSpaceShearExpr w.halfSpace₂ omega 0
      (rightRationalProfile w.halfThickness cfg.zetaPsi₂ pPsi₂
        (rightMappedNode 3 w.halfThickness cfg.zetaPsi₂ k))
      (iteratedDeriv 2 (rightRationalProfile w.halfThickness cfg.zetaPsi₂ pPsi₂)
        (rightMappedNode 3 w.halfThickness cfg.zetaPsi₂ k)) = 0 := by
    intro k hk0 hk2
    have hk1 : k = ⟨1, by decide⟩ := Fin.ext (by dsimp; omega)
    rw [rightRationalProfile_apply, chebyshevRightInv_rightMappedNode (by omega) _ hζ_ne hk2,
      rightRationalProfile_def,
      ← rightExteriorDiff₂_mulVec_eval_poly (by omega) _ hζ_ne hdPsi₂ hk2, hk1,
      rightExteriorDiff₂_def]
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, pPsi₂, cglDiff₁_even_quad_three,
      cglDiff₂_even_quad_three]
    simp only [Matrix.mulVec_diagonal, Pi.add_apply, hcgl1, Complex.ofReal_zero,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, halfSpaceShearExpr_apply]
    have hc := congr_arg Complex.ofReal (show -w.halfSpace₂.rho * omega ^ 2 +
        w.halfSpace₂.mu * r ^ 2 / 2 = 0 by
      rw [homega_sq]; dsimp [W]; field_simp [hm₂_rho.ne']; ring)
    simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero] at hc
    rw [hr_eq] at hc; field_simp [hζ_ne] at hc ⊢; linear_combination 2 * hc
  have hIface₀ : IsInterfaceContinuity w.core w.halfSpace₁ 0
      (corePolyProfile w.halfThickness pUx) (corePolyProfile w.halfThickness 0)
      (fun y : ℝ ↦ leftRationalProfile w.halfThickness cfg.zetaPhi₁ 0 (y : ℂ))
      (fun y : ℝ ↦ leftRationalProfile w.halfThickness cfg.zetaPsi₁ pPsi₁ (y : ℂ))
      (w.interfaceCoord 0) := by
    obtain ⟨hux0, hux1, -⟩ := corePolyProfile_colloc_eq (N := 3) (by omega) w.halfThickness_pos.ne'
      hdUx ⟨0, by omega⟩
    obtain ⟨huy0, huy1, -⟩ := corePolyProfile_colloc_eq (N := 3) (by omega) w.halfThickness_pos.ne'
      hd0 ⟨0, by omega⟩
    rw [coreNode_zero (by omega)] at hux0 hux1 huy0 huy1
    obtain ⟨hs0, hs1, hs2⟩ := leftRationalProfile_interface_eq (N := 3) (by omega)
      w.halfThickness hζ_ne hdPsi₁
    rw [w.interfaceCoord_zero, isInterfaceContinuity_iff, hux0, hux1, huy0, huy1, hs0, hs1, hs2,
      leftRationalProfile_def, coreDiffMatrix₁_def, leftExteriorDiff₁_def, leftExteriorDiff₂_def]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      cglDiff₁_even_quad_three, cglDiff₂_even_quad_three,
      cglDiffMatrix₁_map_ofReal_mulVec_eval_poly (by omega) hd0, Polynomial.derivative_zero]
    simp only [Matrix.mulVec_diagonal, Polynomial.eval_zero, deriv_const, iteratedDeriv_const,
      ite_self, cfg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cglNode_zero (N := 3) (by omega),
      cglNode_last (N := 3) (by omega), hd_val, hm_symm, normalStressJumpExpr_apply,
      shearStressJumpExpr_apply, tangentialDispJumpExpr_apply, normalDispJumpExpr_apply,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Complex.ofReal_neg, Complex.ofReal_one]
    refine ⟨by ring, ?_, ?_, by ring⟩
    · dsimp [a₂]; push_cast; rw [hr_eq]; field_simp [hmc_mu.ne', hζ_ne]; ring
    · dsimp [a₀, a₂]; push_cast; rw [hr_eq]; field_simp [hζ_ne]; ring
  have hIface₁ : IsInterfaceContinuity w.core w.halfSpace₂ 0
      (corePolyProfile w.halfThickness pUx) (corePolyProfile w.halfThickness 0)
      (fun y : ℝ ↦ rightRationalProfile w.halfThickness cfg.zetaPhi₂ 0 (y : ℂ))
      (fun y : ℝ ↦ rightRationalProfile w.halfThickness cfg.zetaPsi₂ pPsi₂ (y : ℂ))
      (w.interfaceCoord 1) := by
    obtain ⟨hux0, hux1, -⟩ := corePolyProfile_colloc_eq (N := 3) (by omega) w.halfThickness_pos.ne'
      hdUx ⟨3 - 1, by omega⟩
    obtain ⟨huy0, huy1, -⟩ := corePolyProfile_colloc_eq (N := 3) (by omega) w.halfThickness_pos.ne'
      hd0 ⟨3 - 1, by omega⟩
    rw [coreNode_last (by omega)] at hux0 hux1 huy0 huy1
    obtain ⟨hs0, hs1, hs2⟩ := rightRationalProfile_interface_eq (N := 3) (by omega)
      w.halfThickness hζ_ne hdPsi₂
    rw [w.interfaceCoord_one, isInterfaceContinuity_iff, hux0, hux1, huy0, huy1, hs0, hs1, hs2,
      rightRationalProfile_def, coreDiffMatrix₁_def, rightExteriorDiff₁_def, rightExteriorDiff₂_def]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      cglDiff₁_even_quad_three, cglDiff₂_even_quad_three,
      cglDiffMatrix₁_map_ofReal_mulVec_eval_poly (by omega) hd0, Polynomial.derivative_zero]
    simp only [Matrix.mulVec_diagonal, Polynomial.eval_zero, deriv_const, iteratedDeriv_const,
      ite_self, cfg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cglNode_zero (N := 3) (by omega),
      cglNode_last (N := 3) (by omega), hd_val, normalStressJumpExpr_apply,
      shearStressJumpExpr_apply, tangentialDispJumpExpr_apply, normalDispJumpExpr_apply,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Complex.ofReal_neg, Complex.ofReal_one]
    refine ⟨by ring, ?_, ?_, by ring⟩
    · dsimp [a₂]; push_cast; rw [hr_eq]; field_simp [hmc_mu.ne', hζ_ne]; ring
    · dsimp [a₀, a₂]; push_cast; rw [hr_eq]; field_simp [hζ_ne]; ring
  have hu_ne : polyCollocVec 3 0 pPsi₁ pUx 0 0 pPsi₂ ≠ 0 := fun h0 ↦ by
    have hval := congr_fun h0 (.psi₁, ⟨1, by decide⟩)
    rw [polyCollocVec_def, hcgl1] at hval; simp [pPsi₁] at hval
  have hu_ker : Matrix.quadPencilEval (scmL₂ w omega cfg 3) (scmL₁ w omega cfg 3)
      (scmL₀ w omega cfg 3) 0 *ᵥ polyCollocVec 3 0 pPsi₁ pUx 0 0 pPsi₂ = 0 :=
    scmQuadPencil_mulVec_polyCollocVec_eq_zero w omega hcfg (by omega) 0
      hd0 hdPsi₁ hdUx hd0 hd0 hdPsi₂ hCore
      (fun _ _ _ ↦ by simp [leftRationalProfile_def, halfSpaceLongitudinalExpr_apply]) hLeftPsi
      (fun _ _ _ ↦ by simp [rightRationalProfile_def, halfSpaceLongitudinalExpr_apply]) hRightPsi
      (by simp) (by simp [pPsi₁]) (by simp) (by simp [pPsi₂]) hIface₀ hIface₁
  exact ⟨omega, cfg, pUx, pPsi₁, pPsi₂, Real.sqrt_pos.mpr hW_pos, hcfg,
    not_isUnit_scmL₂ w omega cfg (by omega), hdUx, hdPsi₁, hdPsi₂, hIface₀, hIface₁, hu_ne,
    hu_ker, (exists_mulVec_eq_zero_scmCompanionPencil_iff w omega cfg 3 0).mpr
      ⟨polyCollocVec 3 0 pPsi₁ pUx 0 0 pPsi₂, hu_ne, by rwa [← Matrix.quadPencilEval_def]⟩⟩

end Papers.arxiv_2306_10064
