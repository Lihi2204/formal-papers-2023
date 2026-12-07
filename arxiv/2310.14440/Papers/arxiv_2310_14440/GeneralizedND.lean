module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Escorcia, Erwin Suazo, "On explicit
   soliton solutions and blow-up for coupled variable coefficient nonlinear Schr\"{o}dinger
   equations", arXiv:2310.14440 (v2), https://arxiv.org/abs/2310.14440. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14440.Defs
public import Papers.arxiv_2310_14440.ManakovSolutions
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-! # Generalized `n`-Dimensional Coupled Nonlinear Schrödinger System

Formalizes the `n`-dimensional similarity reduction from the nonautonomous coupled nonlinear
Schrödinger system on `EuclideanSpace ℝ (Fin n)` to the constant-coefficient coupled NLS system
via the `n`-dimensional Riccati ODE system, the amplitude-chirp substitution and nonlinear
characteristic ODE, the hyperplane reduction `u(ξ, τ) = χ(∑ᵢ ξᵢ, -n τ)` from the 1D focusing
Manakov system, the explicit 2D dark-bright soliton family, and the explicit 3D type I rogue wave
family under standard Lean axioms.

## Main declarations

- `solvesVCNLSND_of_solvesConstNLSND`, `alpha_eq_iff_deriv_mu_nd`,
  `riccati_alpha_nd_eq_characteristic_div`, `riccati_alpha_nd_iff_characteristic_ode`.
- `hyperplaneLift`, `contDiff_hyperplaneLift`, `solvesConstNLSND_hyperplaneLift`,
  `solvesVCNLSND_hyperplaneLift_of_solvesManakov1D`.
- `ex10Transform`, `isRiccatiSolutionND_ex10`, `ex10_nonlinearity_coeff`, `solvesVCNLSND_ex10`,
  `ex10_pde_eq`, `ex10_bright_ne_zero_at_origin`.
- `ex11Transform`, `isRiccatiSolutionND_ex11`, `ex11_nonlinearity_coeff`, `solvesVCNLSND_ex11`,
  `ex11_pde_eq`, `ex11_chi_ne_zero_at_origin`.

## Source correspondence & errata

- `main2.tex` (`arXiv:2310.14440v2`), Section 5: Theorem 3
  (`\ref{nDa}`–`\ref{RM6}` and lines 838–843), Subsection 5.0.1 (`\ref{example10a}`–
  `\ref{example10b}`), and Subsection 5.0.2 (`\ref{example11a}`–`\ref{example11b}`).
- Source discrepancies: None in Section 5; Subsection 5.0.1 inherits the normalized prefactor of
  `manakovBright` from `\ref{Dark_Brightb}` (`Papers/arxiv_2310_14440/ManakovSolutions.lean`).
-/

public section
namespace Papers.arxiv_2310_14440
open Complex Filter Gradient InnerProductSpace Laplacian Real Topology
open scoped InnerProductSpace

/-! ### 1. Coordinate-Free Calculus & Laplacian Helpers on `EuclideanSpace ℝ (Fin n)` -/

private lemma hasDerivAt_congr_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {g : ℝ → E} {g' : E} {t : ℝ} (hg : HasDerivAt g g' t) (hfg : ∀ s, f s = g s) :
    HasDerivAt f g' t := hg.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)
private lemma euclidean_eq_sum_single {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    y = ∑ i : Fin n, y i • EuclideanSpace.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
private lemma hasDerivAt_euclidean_of_coord {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hf : ∀ i : Fin n, HasDerivAt (fun τ ↦ f τ i) (v i) t) : HasDerivAt f v t := by
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin n, f τ i • EuclideanSpace.single i (1 : ℝ))
      (∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ)) t :=
    hasDerivAt_congr_fun _ (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hf i).smul_const (EuclideanSpace.single i (1 : ℝ))) fun τ ↦ by simp [Finset.sum_apply]
  rw [← euclidean_eq_sum_single v] at hsum
  exact hasDerivAt_congr_fun f hsum fun τ ↦ euclidean_eq_sum_single (f τ)
private lemma laplacian_clm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) :
    Δ (⇑L) x = 0 := by
  rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (⇑L) = fun _ ↦ L from funext fun _ ↦ L.fderiv,
    (hasFDerivAt_const L x).fderiv, map_zero]
private lemma gradient_comp_scalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : ℝ → ℝ} {F' : ℝ} {q : E → ℝ} {x : E}
    (hF : HasDerivAt F F' (q x)) (hq : DifferentiableAt ℝ q x) : ∇ (F ∘ q) x = F' • ∇ q x :=
  HasGradientAt.gradient <| hasGradientAt_iff_hasFDerivAt.mpr <|
    (hF.comp_hasFDerivAt x hq.hasGradientAt.hasFDerivAt).congr_fderiv (by ext v; simp)

private lemma laplacian_exp_I_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Θ : E → ℝ} {g : E → ℂ} {x : E}
    (hΘ : ContDiffAt ℝ 2 Θ x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ Complex.exp (I * (Θ y : ℂ)) * g y) x =
      Complex.exp (I * (Θ x : ℂ)) * (Δ g x + 2 * I * fderiv ℝ g x (∇ Θ x) +
        (I * (Δ Θ x : ℂ) - ((‖∇ Θ x‖ ^ 2 : ℝ) : ℂ)) * g x) := by
  have hΘd : DifferentiableAt ℝ Θ x := hΘ.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  let hIg_fn : E → ℂ := (I : ℂ) • g
  have hfun : (fun y ↦ Complex.exp (I * (Θ y : ℂ)) * g y) =
      (Real.cos ∘ Θ) • g + (Real.sin ∘ Θ) • hIg_fn := by
    ext y
    change Complex.exp (I * (Θ y : ℂ)) * g y = Real.cos (Θ y) • g y + Real.sin (Θ y) • (I * g y)
    rw [mul_comm I (Θ y : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.real_smul, Complex.real_smul]; ring
  have hc : ContDiffAt ℝ 2 (Real.cos ∘ Θ) x := Real.contDiff_cos.contDiffAt.comp x hΘ
  have hs : ContDiffAt ℝ 2 (Real.sin ∘ Θ) x := Real.contDiff_sin.contDiffAt.comp x hΘ
  have hIg : ContDiffAt ℝ 2 hIg_fn x := (contDiffAt_const (c := I)).smul hg
  change Δ (fun y ↦ Complex.exp (I * (Θ y : ℂ)) * g y) x = _
  rw [hfun, (hc.smul hg).laplacian_add (hs.smul hIg)]
  change Δ (fun y ↦ (Real.cos ∘ Θ) y • g y) x + Δ (fun y ↦ (Real.sin ∘ Θ) y • hIg_fn y) x = _
  rw [hc.laplacian_fun_smul hg, hs.laplacian_fun_smul hIg]
  have hΔIg : Δ hIg_fn x = I * Δ g x := by
    simpa [hIg_fn, smul_eq_mul] using InnerProductSpace.laplacian_smul I hg
  have hdfIg : fderiv ℝ hIg_fn x = I • fderiv ℝ g x := by
    rw [show hIg_fn = fun y ↦ I • g y from rfl]; exact fderiv_const_smul hgd I
  have hdc2 : deriv (deriv Real.cos) (Θ x) = -Real.cos (Θ x) := by
    rw [Real.deriv_cos']; exact (Real.hasDerivAt_sin (Θ x)).neg.deriv
  have hds2 : deriv (deriv Real.sin) (Θ x) = -Real.sin (Θ x) := by
    rw [Real.deriv_sin, Real.deriv_cos]
  have hΔc : Δ (Real.cos ∘ Θ) x = -Real.cos (Θ x) * ‖∇ Θ x‖ ^ 2 - Real.sin (Θ x) * Δ Θ x := by
    rw [Real.contDiff_cos.contDiffAt.laplacian_comp hΘ, hdc2, Real.deriv_cos]; ring
  have hΔs : Δ (Real.sin ∘ Θ) x = -Real.sin (Θ x) * ‖∇ Θ x‖ ^ 2 + Real.cos (Θ x) * Δ Θ x := by
    rw [Real.contDiff_sin.contDiffAt.laplacian_comp hΘ, hds2, Real.deriv_sin]
  rw [hΔIg, hdfIg, gradient_comp_scalar (Real.hasDerivAt_cos (Θ x)) hΘd,
    gradient_comp_scalar (Real.hasDerivAt_sin (Θ x)) hΘd, hΔc, hΔs]
  simp only [hIg_fn, Pi.smul_apply, Function.comp_apply, smul_apply, map_smul, Complex.real_smul,
    smul_eq_mul, mul_comm I (Θ x : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]; push_cast
  linear_combination (-2 * Complex.sin (Θ x : ℂ) * fderiv ℝ g x (∇ Θ x) -
    Complex.sin (Θ x : ℂ) * (Δ Θ x : ℂ) * g x) * Complex.I_sq

/-! ### 2. `n`-Dimensional Similarity Reduction (`\ref{nDa}`–`\ref{RM6}`) -/

private noncomputable def phaseND {n : ℕ} (P : SimilarityTransformND n) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (P.α t * (y i) ^ 2 + P.δ i t * y i + P.κ i t)
private noncomputable def deltaVec {n : ℕ} (P : SimilarityTransformND n) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ P.δ i t
private noncomputable def epsVec {n : ℕ} (P : SimilarityTransformND n) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ P.ε i t
private lemma phaseND_eq_inner {n : ℕ} (P : SimilarityTransformND n) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    phaseND P t y = P.α t * ‖y‖ ^ 2 + innerSL ℝ (deltaVec P t) y + ∑ i : Fin n, P.κ i t := by
  simp only [phaseND, EuclideanSpace.real_norm_sq_eq, innerSL_apply_apply, deltaVec,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
private lemma contDiff_phaseND {n : ℕ} (P : SimilarityTransformND n) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (phaseND P t) := by
  rw [funext (phaseND_eq_inner P t)]
  exact (((contDiff_const (c := P.α t)).mul (contDiff_norm_sq ℝ)).add
    (innerSL ℝ (deltaVec P t)).contDiff).add contDiff_const
private lemma gradient_phaseND {n : ℕ} (P : SimilarityTransformND n) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ∇ (phaseND P t) x = (2 * P.α t) • x + deltaVec P t := by
  refine HasGradientAt.gradient <| hasGradientAt_iff_hasFDerivAt.mpr ?_
  rw [funext (phaseND_eq_inner P t)]
  refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (P.α t)).add
    (innerSL ℝ (deltaVec P t)).hasFDerivAt |>.add
    (hasFDerivAt_const (∑ i : Fin n, P.κ i t) x)).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, zero_apply, innerSL_apply_apply, toDual_apply_apply,
    inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
private lemma norm_sq_gradient_phaseND {n : ℕ} (P : SimilarityTransformND n) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖∇ (phaseND P t) x‖ ^ 2 = ∑ i : Fin n, (2 * P.α t * x i + P.δ i t) ^ 2 := by
  rw [gradient_phaseND, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [deltaVec]
private lemma laplacian_phaseND {n : ℕ} (P : SimilarityTransformND n) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Δ (phaseND P t) x = 2 * (n : ℝ) * P.α t := by
  let q1 : EuclideanSpace ℝ (Fin n) → ℝ := P.α t • fun y ↦ ‖y‖ ^ 2
  let q2 : EuclideanSpace ℝ (Fin n) → ℝ := ⇑(innerSL ℝ (deltaVec P t))
  let q12 : EuclideanSpace ℝ (Fin n) → ℝ := q1 + q2
  have hq1 : ContDiffAt ℝ 2 q1 x :=
    ((contDiff_const (c := P.α t)).smul (contDiff_norm_sq ℝ)).contDiffAt
  have hq2 : ContDiffAt ℝ 2 q2 x := (innerSL ℝ (deltaVec P t)).contDiff.contDiffAt
  have hq12 : ContDiffAt ℝ 2 q12 x := hq1.add hq2
  have hfun : phaseND P t = q12 + fun _ ↦ ∑ i : Fin n, P.κ i t := by
    ext y; simpa [q12, q1, q2, smul_eq_mul] using phaseND_eq_inner P t y
  rw [hfun, hq12.laplacian_add contDiffAt_const, hq1.laplacian_add hq2,
    InnerProductSpace.laplacian_smul (P.α t) (contDiff_norm_sq ℝ).contDiffAt,
    TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin, laplacian_clm,
    InnerProductSpace.laplacian_const]; simp [smul_eq_mul]; ring
private lemma xi_eq_smul_add {n : ℕ} (P : SimilarityTransformND n)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : P.xi y t = P.β t • y + epsVec P t := by
  ext i; simp [epsVec]
private lemma contDiff_xi_space {n : ℕ} (P : SimilarityTransformND n) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ P.xi y t) := by
  rw [funext fun y ↦ xi_eq_smul_add P y t]
  exact (P.β t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff.add contDiff_const
private lemma norm_apply_nd_rpow {n : ℕ} (P : SimilarityTransformND n)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℂ) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hμ : 0 < P.μ t) :
    ‖P.apply u x t‖ ^ (2 * s) = ((P.μ t) ^ s)⁻¹ * ‖u (P.xi x t) (P.γ t)‖ ^ (2 * s) := by
  rw [SimilarityTransformND.norm_apply,
    Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _),
    Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hμ.le,
    show (1 / 2 : ℝ) * (2 * s) = s by ring]
private lemma hasDerivAt_uncurry_nd {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℂ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {g : ℝ → ℝ} {f' : EuclideanSpace ℝ (Fin n)}
    {g' t : ℝ} (hu : DifferentiableAt ℝ (Function.uncurry u) (f t, g t))
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun τ ↦ u (f τ) (g τ))
      (fderiv ℝ (fun z ↦ u z (g t)) (f t) f' + (g' : ℂ) * deriv (fun σ ↦ u (f t) σ) (g t)) t := by
  have hcomp := hasDerivAt_congr_fun (fun τ ↦ u (f τ) (g τ))
    (hu.hasFDerivAt.comp_hasDerivAt_of_eq t (hf.prodMk hg) rfl) fun _ ↦ rfl
  have hin : HasFDerivAt (fun z ↦ (z, g t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) (f t) :=
    ((hasFDerivAt_id (f t)).prodMk (hasFDerivAt_const (g t) (f t))).congr_fderiv
      (by apply ContinuousLinearMap.ext; intro v; ext <;> simp)
  have hz := hu.hasFDerivAt.comp (f t) hin
  have hσ := hasDerivAt_congr_fun (fun σ ↦ u (f t) σ) (hu.hasFDerivAt.comp_hasDerivAt_of_eq (g t)
    ((hasDerivAt_const (g t) (f t)).prodMk (hasDerivAt_id (g t))) rfl) fun _ ↦ rfl
  have hsplit : ((f', g') : EuclideanSpace ℝ (Fin n) × ℝ) =
      (f', (0 : ℝ)) + g' • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by ext <;> simp
  refine hcomp.congr_deriv ?_; rw [hsplit, map_add, map_smul, Complex.real_smul, ← hσ.deriv,
    show (fun z ↦ u z (g t)) = Function.uncurry u ∘ fun z ↦ (z, g t) from rfl, hz.fderiv]; rfl

private lemma apply_nd_component_pde {n : ℕ} {a b : ℝ → ℝ} {lam s : ℝ}
    {P : SimilarityTransformND n} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} {t M N : ℝ}
    (hRic : IsRiccatiSolutionND a b P t) (hμ : 0 < P.μ t) (hMN : (P.μ t) ^ s * M = N)
    (hu_unc : DifferentiableAt ℝ (Function.uncurry u) (P.xi x t, P.γ t))
    (hu_x : ContDiffAt ℝ 2 (fun z ↦ u z (P.γ t)) (P.xi x t))
    (hpde : I * deriv (fun σ ↦ u (P.xi x t) σ) (P.γ t) =
      Δ (fun z ↦ u z (P.γ t)) (P.xi x t) - ((lam * N : ℝ) : ℂ) * u (P.xi x t) (P.γ t)) :
    DifferentiableAt ℝ (fun τ ↦ P.apply u x τ) t ∧ ContDiffAt ℝ 2 (fun y ↦ P.apply u y t) x ∧
    I * deriv (fun τ ↦ P.apply u x τ) t =
      -(a t : ℂ) * Δ (fun y ↦ P.apply u y t) x + ((b t * ‖x‖ ^ 2 : ℝ) : ℂ) * P.apply u x t +
        ((lam * a t * (P.β t) ^ 2 * (P.μ t) ^ s * M : ℝ) : ℂ) * P.apply u x t := by
  rcases (isRiccatiSolutionND_iff ..).mp hRic with
    ⟨hdα, hdβ, hdγ, hdδ, hdε, hdκ, hdμ, hα, hβ, hγ, hδ, hε, hκ, hμ'⟩
  have hsqrt_ne : Real.sqrt (P.μ t) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hA_deriv : HasDerivAt (fun τ ↦ (((Real.sqrt (P.μ τ))⁻¹ : ℝ) : ℂ))
      (((-2 * (n : ℝ) * a t * P.α t * (Real.sqrt (P.μ t))⁻¹ : ℝ) : ℂ)) t := by
    refine ((hasDerivAt_congr_fun (fun τ ↦ (Real.sqrt (P.μ τ))⁻¹)
      (((Real.hasDerivAt_sqrt hμ.ne').comp t hdμ.hasDerivAt).fun_inv hsqrt_ne)
      fun _ ↦ rfl).congr_deriv ?_).ofReal_comp
    dsimp only [Function.comp_apply]; rw [Real.sq_sqrt hμ.le, hμ']; field_simp [hμ.ne', hsqrt_ne]
    ring
  have hΦ_deriv : HasDerivAt (fun τ ↦ phaseND P τ x)
      (-b t * ‖x‖ ^ 2 - a t * ‖∇ (phaseND P t) x‖ ^ 2) t := by
    have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      ((hdα.hasDerivAt.mul_const ((x i) ^ 2)).add
        ((hdδ i).hasDerivAt.mul_const (x i))).add (hdκ i).hasDerivAt
    refine (hasDerivAt_congr_fun (fun τ ↦ phaseND P τ x) hsum fun τ ↦ by
      simp [phaseND, Finset.sum_apply]).congr_deriv ?_
    rw [EuclideanSpace.real_norm_sq_eq, norm_sq_gradient_phaseND, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by linear_combination (x i) ^ 2 * hα + x i * hδ i + hκ i
  have hxi_deriv : HasDerivAt (fun τ ↦ P.xi x τ) ((-2 * a t * P.β t) • ∇ (phaseND P t) x) t := by
    refine hasDerivAt_euclidean_of_coord fun i ↦ ?_
    refine ((hdβ.hasDerivAt.mul_const (x i)).add (hdε i).hasDerivAt).congr_deriv ?_
    have hgi : (∇ (phaseND P t) x) i = 2 * P.α t * x i + P.δ i t := by
      simp [gradient_phaseND, deltaVec]
    simp only [PiLp.smul_apply, smul_eq_mul, hgi]; linear_combination x i * hβ + hε i
  have hψ_t := hasDerivAt_congr_fun (fun τ ↦ P.apply u x τ)
    ((hA_deriv.fun_mul (hΦ_deriv.ofReal_comp.const_mul I).cexp).fun_mul
      (hasDerivAt_uncurry_nd hu_unc hxi_deriv hdγ.hasDerivAt))
    fun τ ↦ SimilarityTransformND.apply_def P u x τ
  let g : EuclideanSpace ℝ (Fin n) → ℂ := (fun z ↦ u z (P.γ t)) ∘ fun y ↦ P.xi y t
  have hg_cd : ContDiffAt ℝ 2 g x :=
    hu_x.comp x ((contDiff_xi_space P t).contDiffAt.of_le (by simp))
  have hΘ_cd : ContDiffAt ℝ 2 (phaseND P t) x := (contDiff_phaseND P t).contDiffAt.of_le (by simp)
  have hexp_cd : ContDiffAt ℝ 2 (fun y ↦ Complex.exp (I * ((phaseND P t y : ℝ) : ℂ))) x :=
    (Complex.contDiff_exp.comp ((contDiff_const (c := I)).mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_phaseND P t)))).contDiffAt.of_le (by simp)
  have hψ_eq_smul : (fun y ↦ P.apply u y t) = (((Real.sqrt (P.μ t))⁻¹ : ℝ) : ℂ) •
      fun y ↦ Complex.exp (I * ((phaseND P t y : ℝ) : ℂ)) * g y := by
    ext y; simp [SimilarityTransformND.apply_def, phaseND, g, smul_eq_mul, mul_assoc]
  have hψ_cd : ContDiffAt ℝ 2 (fun y ↦ P.apply u y t) x :=
    hψ_eq_smul ▸ (contDiffAt_const (c := (((Real.sqrt (P.μ t))⁻¹ : ℝ) : ℂ))).smul
      (hexp_cd.mul hg_cd)
  have hΔg : Δ g x = ((P.β t) ^ 2 : ℝ) • Δ (fun z ↦ u z (P.γ t)) (P.xi x t) := by
    rw [show g = fun y ↦ (fun z ↦ u (z + epsVec P t) (P.γ t)) (P.β t • y) from
      funext fun y ↦ by simp [g, xi_eq_smul_add],
      congrFun (TauCeti.laplacian_comp_smul_right (P.β t) (fun z ↦ u (z + epsVec P t) (P.γ t))) x,
      congrFun (TauCeti.laplacian_comp_add_right (fun z ↦ u z (P.γ t)) (epsVec P t)) (P.β t • x),
      ← xi_eq_smul_add]
  have hdfg : fderiv ℝ g x (∇ (phaseND P t) x) =
      (P.β t : ℂ) * fderiv ℝ (fun z ↦ u z (P.γ t)) (P.xi x t) (∇ (phaseND P t) x) := by
    have hxi_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ P.xi y t)
        (P.β t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x := by
      rw [funext fun y ↦ xi_eq_smul_add P y t]
      exact (((hasFDerivAt_id x).const_smul (P.β t)).add
        (hasFDerivAt_const (epsVec P t) x)).congr_fderiv (by ext v; simp)
    rw [((hu_x.differentiableAt (by norm_num)).hasFDerivAt.comp x hxi_fd).fderiv]
    simp [smul_apply, Complex.real_smul]
  have hΔψ : Δ (fun y ↦ P.apply u y t) x =
      (((Real.sqrt (P.μ t))⁻¹ : ℝ) : ℂ) * (Complex.exp (I * ((phaseND P t x : ℝ) : ℂ)) *
        (((P.β t : ℂ) ^ 2 * Δ (fun z ↦ u z (P.γ t)) (P.xi x t)) +
          2 * I * (P.β t : ℂ) * fderiv ℝ (fun z ↦ u z (P.γ t)) (P.xi x t) (∇ (phaseND P t) x) +
          (I * ((2 * (n : ℝ) * P.α t : ℝ) : ℂ) - ((‖∇ (phaseND P t) x‖ ^ 2 : ℝ) : ℂ)) *
            u (P.xi x t) (P.γ t))) := by
    rw [hψ_eq_smul, InnerProductSpace.laplacian_smul
      ((((Real.sqrt (P.μ t))⁻¹ : ℝ) : ℂ)) (hexp_cd.mul hg_cd),
      laplacian_exp_I_mul hΘ_cd hg_cd, hΔg, hdfg, laplacian_phaseND]
    simp [g, Complex.real_smul, smul_eq_mul, mul_assoc]
  refine ⟨hψ_t.differentiableAt, hψ_cd, ?_⟩
  have happ : P.apply u x t = (((Real.sqrt (P.μ t))⁻¹ : ℝ) : ℂ) *
      Complex.exp (I * ((phaseND P t x : ℝ) : ℂ)) * u (P.xi x t) (P.γ t) := by
    rw [SimilarityTransformND.apply_def]; rfl
  rw [hψ_t.deriv, hΔψ, happ, show lam * a t * (P.β t) ^ 2 * (P.μ t) ^ s * M =
    lam * a t * (P.β t) ^ 2 * N by linear_combination lam * a t * (P.β t) ^ 2 * hMN]
  have hγC : ((deriv P.γ t : ℝ) : ℂ) + (a t : ℂ) * (P.β t : ℂ) ^ 2 = 0 := mod_cast hγ
  simp only [map_smul, Complex.real_smul]; push_cast at hpde ⊢
  generalize ((Real.sqrt (P.μ t) : ℂ))⁻¹ = Am at hpde ⊢
  generalize Complex.exp (I * ((phaseND P t x : ℝ) : ℂ)) = E_ph at hpde ⊢
  generalize fderiv ℝ (fun z ↦ u z (P.γ t)) (P.xi x t) (∇ (phaseND P t) x) = Dg at hpde ⊢
  generalize deriv (fun σ ↦ u (P.xi x t) σ) (P.γ t) = ut at hpde ⊢
  generalize u (P.xi x t) (P.γ t) = u0 at hpde ⊢; generalize ‖x‖ = Xnorm at hpde ⊢
  generalize Δ (fun z ↦ u z (P.γ t)) (P.xi x t) = LapU at hpde ⊢
  generalize ‖∇ (phaseND P t) x‖ = Gnorm at hpde ⊢
  linear_combination
    I * Am * E_ph * ut * hγC - Am * E_ph * (a t : ℂ) * (P.β t : ℂ) ^ 2 * hpde +
    Am * E_ph * (-(b t : ℂ) * (Xnorm : ℂ) ^ 2 - (a t : ℂ) * (Gnorm : ℂ) ^ 2) * u0 * Complex.I_sq

/-- Pointwise `n`-dimensional similarity reduction: if `P` solves `IsRiccatiSolutionND a b P t`
with `0 < P.μ t` and `(u, v)` solves `SolvesConstNLSND lam s u v` at `(P.xi x t, P.γ t)`, then
`(P.apply u, P.apply v)` solves `SolvesVCNLSND a b lam s P.β P.μ` at `(x, t)`. -/
theorem solvesVCNLSND_of_solvesConstNLSND {n : ℕ} {a b : ℝ → ℝ} {lam s : ℝ}
    {P : SimilarityTransformND n} {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hRic : IsRiccatiSolutionND a b P t) (hμ : 0 < P.μ t)
    (hConst : SolvesConstNLSND lam s u v (P.xi x t) (P.γ t)) :
    SolvesVCNLSND a b lam s P.β P.μ (P.apply u) (P.apply v) x t := by
  rcases (solvesConstNLSND_iff ..).mp hConst with ⟨hu_unc, hu_x, hv_unc, hv_x, hu_pde, hv_pde⟩
  have hMN : (P.μ t) ^ s * (‖P.apply v x t‖ ^ (2 * s) + ‖P.apply u x t‖ ^ (2 * s)) =
      ‖v (P.xi x t) (P.γ t)‖ ^ (2 * s) + ‖u (P.xi x t) (P.γ t)‖ ^ (2 * s) := by
    rw [norm_apply_nd_rpow P v s x t hμ, norm_apply_nd_rpow P u s x t hμ, ← mul_add,
      mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hμ s).ne']
  have hψ := apply_nd_component_pde hRic hμ hMN hu_unc hu_x hu_pde
  have hφ := apply_nd_component_pde hRic hμ hMN hv_unc hv_x hv_pde
  exact (solvesVCNLSND_iff ..).mpr ⟨hψ.1, hψ.2.1, hφ.1, hφ.2.1, hψ.2.2, hφ.2.2⟩

/-! ### 3. Amplitude Substitution & Characteristic ODE (`\ref{RM1}`, lines 838–843) -/

/-- Equivalence between `μ' = 4 n a α μ` and `α = μ' / (4 n a μ)` when `n ≠ 0`, `a t ≠ 0`,
and `P.μ t ≠ 0`. -/
theorem alpha_eq_iff_deriv_mu_nd {n : ℕ} {a : ℝ → ℝ} {P : SimilarityTransformND n} {t : ℝ}
    (hn : n ≠ 0) (ha : a t ≠ 0) (hμ : P.μ t ≠ 0) :
    deriv P.μ t = 4 * (n : ℝ) * a t * P.α t * P.μ t ↔
      P.α t = deriv P.μ t / (4 * (n : ℝ) * a t * P.μ t) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  constructor <;> intro h <;> rw [h] <;> field_simp [hnR, ha, hμ]

/-- Under `α = μ' / (4 n a μ)` near `t` (with `n ≠ 0`, `a t ≠ 0`, `μ t ≠ 0`), `α` is
differentiable at `t` and its Riccati residual equals the `n`-dimensional characteristic ODE
residual divided by `4 n a(t) μ(t)`. -/
theorem riccati_alpha_nd_eq_characteristic_div {n : ℕ} {a b α μ : ℝ → ℝ} {t : ℝ}
    (hn : n ≠ 0) (ha : a t ≠ 0) (hμ : μ t ≠ 0) (ha_diff : DifferentiableAt ℝ a t)
    (hμ_diff : DifferentiableAt ℝ μ t) (hμ'_diff : DifferentiableAt ℝ (deriv μ) t)
    (hα : α =ᶠ[𝓝 t] fun s ↦ deriv μ s / (4 * (n : ℝ) * a s * μ s)) :
    DifferentiableAt ℝ α t ∧ deriv α t + b t + 4 * a t * (α t) ^ 2 =
      (deriv (deriv μ) t - (deriv a t / a t) * deriv μ t + 4 * (n : ℝ) * a t * b t * μ t +
        ((1 - (n : ℝ)) / (n : ℝ)) * (deriv μ t) ^ 2 / μ t) / (4 * (n : ℝ) * a t * μ t) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hden_ne : 4 * (n : ℝ) * a t * μ t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hnR) ha) hμ
  have hden_deriv : HasDerivAt (fun s ↦ 4 * (n : ℝ) * a s * μ s)
      (4 * (n : ℝ) * deriv a t * μ t + 4 * (n : ℝ) * a t * deriv μ t) t :=
    ((ha_diff.hasDerivAt.const_mul (4 * (n : ℝ))).mul hμ_diff.hasDerivAt).congr_deriv (by ring)
  have hquo := (hμ'_diff.hasDerivAt.div hden_deriv hden_ne).congr_of_eventuallyEq hα
  refine ⟨hquo.differentiableAt, ?_⟩
  rw [hquo.deriv, hα.self_of_nhds]; field_simp [hnR, ha, hμ]; ring

/-- Equivalence between the isotropic Riccati equation `α' + b + 4 a α^2 = 0` and the
`n`-dimensional nonlinear characteristic ODE
`μ'' - (a' / a) μ' + 4 n a b μ + ((1 - n) / n) (μ')^2 / μ = 0` under
`α = μ' / (4 n a μ)` near `t`. -/
theorem riccati_alpha_nd_iff_characteristic_ode {n : ℕ} {a b α μ : ℝ → ℝ} {t : ℝ}
    (hn : n ≠ 0) (ha : a t ≠ 0) (hμ : μ t ≠ 0) (ha_diff : DifferentiableAt ℝ a t)
    (hμ_diff : DifferentiableAt ℝ μ t) (hμ'_diff : DifferentiableAt ℝ (deriv μ) t)
    (hα : α =ᶠ[𝓝 t] fun s ↦ deriv μ s / (4 * (n : ℝ) * a s * μ s)) :
    deriv α t + b t + 4 * a t * (α t) ^ 2 = 0 ↔
      deriv (deriv μ) t - (deriv a t / a t) * deriv μ t + 4 * (n : ℝ) * a t * b t * μ t +
        ((1 - (n : ℝ)) / (n : ℝ)) * (deriv μ t) ^ 2 / μ t = 0 := by
  have hden_ne : 4 * (n : ℝ) * a t * μ t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn)) ha) hμ
  rw [(riccati_alpha_nd_eq_characteristic_div hn ha hμ ha_diff hμ_diff hμ'_diff hα).2,
    div_eq_zero_iff]
  exact or_iff_left hden_ne

/-! ### 4. General `n`-Dimensional Hyperplane Reduction (`u(ξ, τ) = χ(∑ᵢ ξᵢ, -n τ)`) -/

/-- Hyperplane lift mapping a 1D wavefunction `χ : ℝ → ℝ → ℂ` to an `n`-dimensional wavefunction
`u(ξ, τ) = χ(∑ᵢ ξᵢ, -n τ)` on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
noncomputable def hyperplaneLift (n : ℕ) (χ : ℝ → ℝ → ℂ) (ξ : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) : ℂ := χ (∑ i : Fin n, ξ i) (-(n : ℝ) * τ)
/-- Unfolding equation for `hyperplaneLift`. -/
theorem hyperplaneLift_def (n : ℕ) (χ : ℝ → ℝ → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    hyperplaneLift n χ ξ τ = χ (∑ i : Fin n, ξ i) (-(n : ℝ) * τ) := (rfl)
/-- Norm of `hyperplaneLift n χ ξ τ`. -/
@[simp] theorem norm_hyperplaneLift (n : ℕ) (χ : ℝ → ℝ → ℂ) (ξ : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) : ‖hyperplaneLift n χ ξ τ‖ = ‖χ (∑ i : Fin n, ξ i) (-(n : ℝ) * τ)‖ := (rfl)

private noncomputable def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun _ ↦ 1
private lemma sum_coord_eq_inner (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, y i = innerSL ℝ (onesVec n) y := by
  simp [onesVec, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

/-- Joint `C^∞` smoothness of `hyperplaneLift n χ` whenever `Function.uncurry χ` is `C^∞`. -/
theorem contDiff_hyperplaneLift (n : ℕ) {χ : ℝ → ℝ → ℂ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry χ)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (hyperplaneLift n χ)) := by
  have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, y i) := by
    rw [funext (sum_coord_eq_inner n)]; exact (innerSL ℝ (onesVec n)).contDiff
  exact hχ.comp ((hsum.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))

private lemma laplacian_comp_sum_coord (n : ℕ) {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ F (∑ i : Fin n, y i)) ξ =
      ((n : ℝ) : ℂ) * deriv (deriv F) (∑ i : Fin n, ξ i) := by
  set q : EuclideanSpace ℝ (Fin n) → ℝ := ⇑(innerSL ℝ (onesVec n))
  have hq_cd : ContDiffAt ℝ 2 q ξ := (innerSL ℝ (onesVec n)).contDiff.contDiffAt
  have hgrad_q : ∇ q ξ = onesVec n := HasGradientAt.gradient
    (by rw [hasGradientAt_iff_hasFDerivAt]; exact (innerSL ℝ _).hasFDerivAt)
  have hnorm_q : ‖∇ q ξ‖ ^ 2 = (n : ℝ) := by
    rw [hgrad_q, EuclideanSpace.real_norm_sq_eq]; simp [onesVec]
  have hFq_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ F (∑ i : Fin n, y i)) = F ∘ q :=
    funext fun y ↦ congrArg F (sum_coord_eq_inner n y)
  have hqξ : q ξ = ∑ i : Fin n, ξ i := (sum_coord_eq_inner n ξ).symm
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hF'd : ∀ s, DifferentiableAt ℝ (deriv F) s := fun s ↦
    (hF.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable_deriv_two s
  rw [hFq_eq]; refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦ ?_
  have hcomp_clm :=
    ((hF.contDiffAt.of_le (by simp)).comp ξ hq_cd).laplacian_CLM_comp_left (l := ℓ)
  have hd1 : deriv (ℓ ∘ F) = fun s ↦ ℓ (deriv F s) :=
    funext fun s ↦ (ℓ.hasFDerivAt.comp_hasDerivAt s (hFd s).hasDerivAt).deriv
  have hd2 : deriv (deriv (ℓ ∘ F)) (q ξ) = ℓ (deriv (deriv F) (q ξ)) := by
    rw [hd1]; exact (ℓ.hasFDerivAt.comp_hasDerivAt (q ξ) (hF'd (q ξ)).hasDerivAt).deriv
  have hchain := ((ℓ.contDiff.comp hF).contDiffAt.of_le (by simp)).laplacian_comp hq_cd
  rw [← Function.comp_apply (f := ℓ), ← hcomp_clm, show ℓ ∘ (F ∘ q) = (ℓ ∘ F) ∘ q from rfl,
    hchain, hd2, hnorm_q, laplacian_clm (innerSL ℝ (onesVec n)) ξ, mul_zero, add_zero, hqξ,
    show ((n : ℝ) : ℂ) * deriv (deriv F) (∑ i : Fin n, ξ i) =
      (n : ℝ) • deriv (deriv F) (∑ i : Fin n, ξ i) by simp [Complex.real_smul],
    map_smul, smul_eq_mul, mul_comm]

/-- If `(χ, φ)` are jointly smooth on `ℝ × ℝ` and solve the focusing 1D Manakov system at
`(∑ᵢ ξᵢ, -n τ)`, then `(hyperplaneLift n χ, hyperplaneLift n φ)` solves the `n`-dimensional
constant-coefficient coupled NLS system with `lam = -2 n` and `s = 1` at `(ξ, τ)`. -/
theorem solvesConstNLSND_hyperplaneLift {n : ℕ} {χ φ : ℝ → ℝ → ℂ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry χ))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry φ)) {ξ : EuclideanSpace ℝ (Fin n)} {τ : ℝ}
    (hMan : SolvesManakov1D χ φ (∑ i : Fin n, ξ i) (-(n : ℝ) * τ)) :
    SolvesConstNLSND (-2 * (n : ℝ)) 1 (hyperplaneLift n χ) (hyperplaneLift n φ) ξ τ := by
  rcases (solvesManakov1D_iff ..).mp hMan with ⟨_, _, _, _, hχ_pde, hφ_pde⟩
  rw [solvesConstNLSND_iff]; set X : ℝ := ∑ i : Fin n, ξ i; set T : ℝ := -(n : ℝ) * τ
  have hcomp_pde : ∀ {w : ℝ → ℝ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry w) →
      I * deriv (fun σ ↦ w X σ) T + deriv (fun y ↦ deriv (fun z ↦ w z T) y) X +
        ((2 * (‖φ X T‖ ^ 2 + ‖χ X T‖ ^ 2) : ℝ) : ℂ) * w X T = 0 →
      I * deriv (fun σ ↦ hyperplaneLift n w ξ σ) τ = Δ (fun y ↦ hyperplaneLift n w y τ) ξ -
        (((-2 * (n : ℝ)) * (‖hyperplaneLift n φ ξ τ‖ ^ (2 * (1 : ℝ)) +
          ‖hyperplaneLift n χ ξ τ‖ ^ (2 * (1 : ℝ))) : ℝ) : ℂ) * hyperplaneLift n w ξ τ := by
    intro w hw hw_pde
    have hw_T : DifferentiableAt ℝ (fun σ ↦ w X σ) T :=
      ((hw.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) T
    have hlin_τ : HasDerivAt (fun σ : ℝ ↦ -(n : ℝ) * σ) (-(n : ℝ)) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-(n : ℝ))
    have h_dt : deriv (fun σ ↦ hyperplaneLift n w ξ σ) τ =
        (-(n : ℝ) : ℂ) * deriv (fun σ ↦ w X σ) T := by
      simpa [Complex.real_smul] using (hasDerivAt_congr_fun (fun σ ↦ hyperplaneLift n w ξ σ)
        (hw_T.hasDerivAt.scomp τ hlin_τ) fun _ ↦ rfl).deriv
    have h_lap : Δ (fun y ↦ hyperplaneLift n w y τ) ξ =
        ((n : ℝ) : ℂ) * deriv (fun y ↦ deriv (fun z ↦ w z T) y) X :=
      laplacian_comp_sum_coord n (hw.comp (contDiff_id.prodMk contDiff_const)) ξ
    rw [h_dt, h_lap, norm_hyperplaneLift, norm_hyperplaneLift,
      show (2 : ℝ) * 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    change I * ((-(n : ℝ) : ℂ) * deriv (fun σ ↦ w X σ) T) =
      ((n : ℝ) : ℂ) * deriv (fun y ↦ deriv (fun z ↦ w z T) y) X -
        (((-2 * (n : ℝ)) * (‖φ X T‖ ^ 2 + ‖χ X T‖ ^ 2) : ℝ) : ℂ) * w X T
    push_cast at hw_pde ⊢; linear_combination -(n : ℂ) * hw_pde
  have hχL := contDiff_hyperplaneLift n hχ; have hφL := contDiff_hyperplaneLift n hφ
  exact ⟨(hχL.differentiable (by simp)) (ξ, τ),
    (hχL.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (by simp),
    (hφL.differentiable (by simp)) (ξ, τ),
    (hφL.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (by simp),
    hcomp_pde hχ hχ_pde, hcomp_pde hφ hφ_pde⟩

/-- Combined similarity and hyperplane reduction from the 1D focusing Manakov system to the
`n`-dimensional variable-coefficient coupled NLS system. -/
theorem solvesVCNLSND_hyperplaneLift_of_solvesManakov1D {n : ℕ} {a b : ℝ → ℝ}
    {P : SimilarityTransformND n} {χ φ : ℝ → ℝ → ℂ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hRic : IsRiccatiSolutionND a b P t) (hμ : 0 < P.μ t)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry χ))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry φ))
    (hMan : SolvesManakov1D χ φ (∑ i : Fin n, P.xi x t i) (-(n : ℝ) * P.γ t)) :
    SolvesVCNLSND a b (-2 * (n : ℝ)) 1 P.β P.μ
      (P.apply (hyperplaneLift n χ)) (P.apply (hyperplaneLift n φ)) x t :=
  solvesVCNLSND_of_solvesConstNLSND hRic hμ (solvesConstNLSND_hyperplaneLift hχ hφ hMan)

private lemma cubic_vcnls_pde_eq {n : ℕ} {a b β μ : ℝ → ℝ} {lam : ℝ} (hval : ℝ)
    {ψ φ : EuclideanSpace ℝ (Fin n) → ℝ → ℂ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hSol : SolvesVCNLSND a b lam 1 β μ ψ φ x t)
    (hc : lam * a t * (β t) ^ 2 * (μ t) ^ (1 : ℝ) = -hval) :
    I * deriv (fun τ ↦ ψ x τ) t =
        -(a t : ℂ) * Δ (fun y ↦ ψ y t) x + ((b t * ‖x‖ ^ 2 : ℝ) : ℂ) * ψ x t -
          ((hval * (‖φ x t‖ ^ 2 + ‖ψ x t‖ ^ 2) : ℝ) : ℂ) * ψ x t ∧
      I * deriv (fun τ ↦ φ x τ) t =
        -(a t : ℂ) * Δ (fun y ↦ φ y t) x + ((b t * ‖x‖ ^ 2 : ℝ) : ℂ) * φ x t -
          ((hval * (‖φ x t‖ ^ 2 + ‖ψ x t‖ ^ 2) : ℝ) : ℂ) * φ x t := by
  rcases (solvesVCNLSND_iff ..).mp hSol with ⟨_, _, _, _, h1, h2⟩
  have hrpow : ∀ r : ℝ, r ^ (2 * (1 : ℝ)) = r ^ 2 := fun r ↦ by
    rw [show (2 : ℝ) * 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hc, hrpow, hrpow] at h1 h2
  exact ⟨by push_cast at h1 ⊢; linear_combination h1, by push_cast at h2 ⊢; linear_combination h2⟩

/-! ### 5. Subsection 5.0.1 (`\ref{example10a}`–`\ref{example10b}`): 2D Dark-Bright Soliton -/

/-- Two-dimensional similarity transformation for `a(t) = 2` and `b(t) = -2`. -/
noncomputable def ex10Transform : SimilarityTransformND 2 where
  α t := Real.tanh (4 * t) / 2
  β t := (Real.cosh (4 * t))⁻¹
  γ t := -Real.tanh (4 * t) / 2
  δ _ t := (Real.cosh (4 * t))⁻¹
  ε _ t := -Real.tanh (4 * t)
  κ _ t := -Real.tanh (4 * t) / 2
  μ t := (Real.cosh (4 * t)) ^ 2
/-- Unfolding equation for `ex10Transform`. -/
theorem ex10Transform_def : ex10Transform =
    ⟨fun t ↦ Real.tanh (4 * t) / 2, fun t ↦ (Real.cosh (4 * t))⁻¹,
      fun t ↦ -Real.tanh (4 * t) / 2, fun _ t ↦ (Real.cosh (4 * t))⁻¹,
      fun _ t ↦ -Real.tanh (4 * t), fun _ t ↦ -Real.tanh (4 * t) / 2,
      fun t ↦ (Real.cosh (4 * t)) ^ 2⟩ := (rfl)
/-- Strict positivity of `ex10Transform.μ t` for all `t : ℝ`. -/
theorem ex10Transform_μ_pos (t : ℝ) : 0 < ex10Transform.μ t :=
  sq_pos_of_pos (Real.cosh_pos (4 * t))
/-- `ex10Transform` satisfies the 2D Riccati ODE system for `a(t) = 2` and `b(t) = -2`. -/
theorem isRiccatiSolutionND_ex10 (t : ℝ) :
    IsRiccatiSolutionND (fun _ ↦ 2) (fun _ ↦ -2) ex10Transform t := by
  rw [isRiccatiSolutionND_iff]
  have h4 : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by
    simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
  have htanh : HasDerivAt (fun s ↦ Real.tanh (4 * s)) (4 / (Real.cosh (4 * t)) ^ 2) t :=
    ((Real.hasDerivAt_tanh (4 * t)).comp t h4).congr_deriv (by ring)
  have hβ : HasDerivAt ex10Transform.β (-4 * Real.tanh (4 * t) * (Real.cosh (4 * t))⁻¹) t :=
    ((Real.hasDerivAt_inv_cosh (4 * t)).comp t h4).congr_deriv (by ring)
  have hcosh : HasDerivAt (fun s ↦ Real.cosh (4 * s)) (4 * Real.sinh (4 * t)) t :=
    ((Real.hasDerivAt_cosh (4 * t)).comp t h4).congr_deriv (by ring)
  have hα : HasDerivAt ex10Transform.α (2 / (Real.cosh (4 * t)) ^ 2) t :=
    (htanh.div_const 2).congr_deriv (by ring)
  have hγ : HasDerivAt ex10Transform.γ (-2 / (Real.cosh (4 * t)) ^ 2) t :=
    (htanh.neg.div_const 2).congr_deriv (by ring)
  have hε : ∀ i, HasDerivAt (ex10Transform.ε i) (-4 / (Real.cosh (4 * t)) ^ 2) t := fun _ ↦
    htanh.neg.congr_deriv (by ring)
  have hμ : HasDerivAt ex10Transform.μ (8 * Real.cosh (4 * t) * Real.sinh (4 * t)) t :=
    (hcosh.pow 2).congr_deriv (by push_cast; ring)
  have hcosh_ne : Real.cosh (4 * t) ≠ 0 := (Real.cosh_pos (4 * t)).ne'
  refine ⟨hα.differentiableAt, hβ.differentiableAt, hγ.differentiableAt,
    fun _ ↦ hβ.differentiableAt, fun i ↦ (hε i).differentiableAt,
    fun _ ↦ hγ.differentiableAt, hμ.differentiableAt,
    ?_, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [hα.deriv]; dsimp [ex10Transform]; linear_combination -2 * Real.one_sub_tanh_sq (4 * t)
  · rw [hβ.deriv]; dsimp [ex10Transform]; ring
  · rw [hγ.deriv]; dsimp [ex10Transform]; field_simp [hcosh_ne]; ring
  · rw [show ex10Transform.δ i = ex10Transform.β from rfl, hβ.deriv]; dsimp [ex10Transform]; ring
  · rw [(hε i).deriv]; dsimp [ex10Transform]; field_simp [hcosh_ne]; ring
  · rw [show ex10Transform.κ i = ex10Transform.γ from rfl, hγ.deriv]; dsimp [ex10Transform]
    field_simp [hcosh_ne]; ring
  · rw [hμ.deriv]; dsimp [ex10Transform]; rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh_ne]; ring
/-- Nonlinearity management identity `(-4) * 2 * β(t)^2 * μ(t)^1 = -8` for `ex10Transform`. -/
theorem ex10_nonlinearity_coeff (t : ℝ) :
    (-2 * (2 : ℝ)) * 2 * (ex10Transform.β t) ^ 2 * (ex10Transform.μ t) ^ (1 : ℝ) = -8 := by
  dsimp [ex10Transform]; rw [Real.rpow_one]; field_simp [(Real.cosh_pos (4 * t)).ne']; ring

/-- Explicit 2D dark-bright soliton solution of the coupled NLS system with `a(t) = 2`,
`b(t) = -2`, `lam = -4`, and `s = 1` on `EuclideanSpace ℝ (Fin 2)` for all `(a₃, b₃) ≠ (0, 0)`. -/
theorem solvesVCNLSND_ex10 {C₀ e E a₃ b₃ : ℝ} (hab : a₃ ^ 2 + b₃ ^ 2 ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    SolvesVCNLSND (fun _ ↦ 2) (fun _ ↦ -2) (-2 * (2 : ℝ)) 1 ex10Transform.β ex10Transform.μ
      (ex10Transform.apply (hyperplaneLift 2 (manakovDark C₀ e E)))
      (ex10Transform.apply (hyperplaneLift 2 (manakovBright C₀ e E a₃ b₃))) x t :=
  solvesVCNLSND_hyperplaneLift_of_solvesManakov1D (isRiccatiSolutionND_ex10 t)
    (ex10Transform_μ_pos t) (contDiff_manakovDark C₀ e E) (contDiff_manakovBright C₀ e E a₃ b₃)
    (solvesManakov1D_darkBright hab _ _)

/-- Explicit simplified PDE form of the 2D dark-bright soliton system with constant nonlinearity
coefficient `-8`. -/
theorem ex10_pde_eq {C₀ e E a₃ b₃ : ℝ} (hab : a₃ ^ 2 + b₃ ^ 2 ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    let ψ := ex10Transform.apply (hyperplaneLift 2 (manakovDark C₀ e E))
    let φ := ex10Transform.apply (hyperplaneLift 2 (manakovBright C₀ e E a₃ b₃))
    I * deriv (fun τ ↦ ψ x τ) t =
        (-2 : ℂ) * Δ (fun y ↦ ψ y t) x - ((2 * ‖x‖ ^ 2 : ℝ) : ℂ) * ψ x t -
          ((8 * (‖φ x t‖ ^ 2 + ‖ψ x t‖ ^ 2) : ℝ) : ℂ) * ψ x t ∧
      I * deriv (fun τ ↦ φ x τ) t =
        (-2 : ℂ) * Δ (fun y ↦ φ y t) x - ((2 * ‖x‖ ^ 2 : ℝ) : ℂ) * φ x t -
          ((8 * (‖φ x t‖ ^ 2 + ‖ψ x t‖ ^ 2) : ℝ) : ℂ) * φ x t := by
  have h := cubic_vcnls_pde_eq 8 (solvesVCNLSND_ex10 (C₀ := C₀) (e := e) (E := E) hab x t)
    (ex10_nonlinearity_coeff t)
  exact ⟨by push_cast at h ⊢; linear_combination h.1, by push_cast at h ⊢; linear_combination h.2⟩

/-- Non-vacuity check: for `C₀ ≠ 0` and `a₃ ^ 2 + b₃ ^ 2 ≠ 0`, the bright component of the 2D
dark-bright soliton solution is strictly nonzero at `(0, 0)`. -/
theorem ex10_bright_ne_zero_at_origin {C₀ e E a₃ b₃ : ℝ} (hC₀ : C₀ ≠ 0)
    (hab : a₃ ^ 2 + b₃ ^ 2 ≠ 0) :
    ex10Transform.apply (hyperplaneLift 2 (manakovBright C₀ e E a₃ b₃)) 0 0 ≠ 0 := by
  rw [SimilarityTransformND.apply_def, hyperplaneLift_def, manakovBright_def]
  have hab_pos : 0 < a₃ ^ 2 + b₃ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
  have hsq : ‖(a₃ : ℂ) + I * (b₃ : ℂ)‖ ^ 2 = a₃ ^ 2 + b₃ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hab_c : (a₃ : ℂ) + I * (b₃ : ℂ) ≠ 0 := fun h0 ↦
    hab (by rw [← hsq, h0, norm_zero, sq, mul_zero])
  have hpre : -((Real.sqrt 2 * C₀ / Real.sqrt (a₃ ^ 2 + b₃ ^ 2) : ℝ) : ℂ) *
      ((a₃ : ℂ) + I * (b₃ : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) hC₀)
        (Real.sqrt_ne_zero'.mpr hab_pos)))) hab_c
  have hmu0 : (((Real.sqrt (ex10Transform.μ 0))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (ex10Transform_μ_pos 0)).ne')
  have hcosh_ne : ((Real.cosh
      (C₀ * ((∑ i : Fin 2, ex10Transform.xi 0 0 i) - 2 * e * (-(2 : ℝ) * ex10Transform.γ 0)) +
        E))⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')
  exact mul_ne_zero (mul_ne_zero hmu0 (Complex.exp_ne_zero _))
    (mul_ne_zero (mul_ne_zero hpre hcosh_ne) (Complex.exp_ne_zero _))

/-! ### 6. Subsection 5.0.2 (`\ref{example11a}`–`\ref{example11b}`): 3D Type I Rogue Wave -/

/-- Three-dimensional similarity transformation for `a(t) = 2` and `b(t) = -(1 + 2 t ^ 2) / 4`,
defined using the canonical error function `TauCeti.Real.erf`. -/
noncomputable def ex11Transform : SimilarityTransformND 3 where
  α t := t / 4
  β t := Real.exp (-t ^ 2)
  γ t := -Real.sqrt (Real.pi / 2) * TauCeti.Real.erf (Real.sqrt 2 * t)
  δ _ t := Real.exp (-t ^ 2)
  ε _ t := -Real.sqrt (2 * Real.pi) * TauCeti.Real.erf (Real.sqrt 2 * t)
  κ _ t := -Real.sqrt (Real.pi / 2) * TauCeti.Real.erf (Real.sqrt 2 * t)
  μ t := Real.exp (3 * t ^ 2)
/-- Unfolding equation for `ex11Transform`. -/
theorem ex11Transform_def : ex11Transform =
    ⟨fun t ↦ t / 4, fun t ↦ Real.exp (-t ^ 2),
      fun t ↦ -Real.sqrt (Real.pi / 2) * TauCeti.Real.erf (Real.sqrt 2 * t),
      fun _ t ↦ Real.exp (-t ^ 2),
      fun _ t ↦ -Real.sqrt (2 * Real.pi) * TauCeti.Real.erf (Real.sqrt 2 * t),
      fun _ t ↦ -Real.sqrt (Real.pi / 2) * TauCeti.Real.erf (Real.sqrt 2 * t),
      fun t ↦ Real.exp (3 * t ^ 2)⟩ := (rfl)
/-- Strict positivity of `ex11Transform.μ t` for all `t : ℝ`. -/
theorem ex11Transform_μ_pos (t : ℝ) : 0 < ex11Transform.μ t := Real.exp_pos (3 * t ^ 2)

/-- `ex11Transform` satisfies the 3D Riccati ODE system for `a(t) = 2` and
`b(t) = -(1 + 2 t ^ 2) / 4` at all times `t : ℝ`. -/
theorem isRiccatiSolutionND_ex11 (t : ℝ) :
    IsRiccatiSolutionND (fun _ ↦ 2) (fun s ↦ -(1 + 2 * s ^ 2) / 4) ex11Transform t := by
  rw [isRiccatiSolutionND_iff]
  have hα : HasDerivAt ex11Transform.α (1 / 4 : ℝ) t :=
    ((hasDerivAt_id t).div_const 4).congr_deriv (by ring)
  have hsq : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * t) t :=
    ((hasDerivAt_pow 2 t).neg).congr_deriv (by push_cast; ring)
  have hβ : HasDerivAt ex11Transform.β (-2 * t * Real.exp (-t ^ 2)) t :=
    (hsq.exp).congr_deriv (by ring)
  have h3sq : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * t) t :=
    (((hasDerivAt_pow 2 t).const_mul 3)).congr_deriv (by push_cast; ring)
  have hμ : HasDerivAt ex11Transform.μ (6 * t * Real.exp (3 * t ^ 2)) t :=
    (h3sq.exp).congr_deriv (by ring)
  have hrt2 : HasDerivAt (fun s : ℝ ↦ Real.sqrt 2 * s) (Real.sqrt 2) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2)
  have herf : HasDerivAt (fun s ↦ TauCeti.Real.erf (Real.sqrt 2 * s))
      (2 * Real.sqrt 2 / Real.sqrt Real.pi * Real.exp (-2 * t ^ 2)) t := by
    refine ((TauCeti.Real.hasDerivAt_erf (Real.sqrt 2 * t)).comp t hrt2).congr_deriv ?_
    rw [show -(Real.sqrt 2 * t) ^ 2 = -2 * t ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring]; ring
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hγ : HasDerivAt ex11Transform.γ (-2 * Real.exp (-2 * t ^ 2)) t := by
    refine (herf.const_mul (-Real.sqrt (Real.pi / 2))).congr_deriv ?_
    rw [Real.sqrt_div Real.pi_pos.le]; field_simp [hpi_ne, hrt2_ne]
  have hε : ∀ i, HasDerivAt (ex11Transform.ε i) (-4 * Real.exp (-2 * t ^ 2)) t := fun _ ↦ by
    refine (herf.const_mul (-Real.sqrt (2 * Real.pi))).congr_deriv ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; field_simp [hpi_ne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hexp2 : (Real.exp (-t ^ 2)) ^ 2 = Real.exp (-2 * t ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine ⟨hα.differentiableAt, hβ.differentiableAt, hγ.differentiableAt,
    fun _ ↦ hβ.differentiableAt, fun i ↦ (hε i).differentiableAt,
    fun _ ↦ hγ.differentiableAt, hμ.differentiableAt,
    ?_, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [hα.deriv]; dsimp [ex11Transform]; ring
  · rw [hβ.deriv]; dsimp [ex11Transform]; ring
  · rw [hγ.deriv]; dsimp [ex11Transform]; rw [hexp2]; ring
  · rw [show ex11Transform.δ i = ex11Transform.β from rfl, hβ.deriv]; dsimp [ex11Transform]; ring
  · rw [(hε i).deriv]; dsimp [ex11Transform]; linear_combination 4 * hexp2
  · rw [show ex11Transform.κ i = ex11Transform.γ from rfl, hγ.deriv]; dsimp [ex11Transform]
    rw [hexp2]; ring
  · rw [hμ.deriv]; dsimp [ex11Transform]; ring

/-- Exact nonlinearity management identity `(-6) * 2 * β(t)^2 * μ(t)^1 = -12 * exp(t^2)` for
`ex11Transform`. -/
theorem ex11_nonlinearity_coeff (t : ℝ) :
    (-2 * (3 : ℝ)) * 2 * (ex11Transform.β t) ^ 2 * (ex11Transform.μ t) ^ (1 : ℝ) =
      -12 * Real.exp (t ^ 2) := by
  dsimp [ex11Transform]; rw [Real.rpow_one, ← Real.exp_nat_mul]
  have hexp : Real.exp ((2 : ℕ) * -t ^ 2) * Real.exp (3 * t ^ 2) = Real.exp (t ^ 2) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  linear_combination -12 * hexp

/-- Explicit 3D type I rogue wave solution of the coupled NLS system with `a(t) = 2`,
`b(t) = -(1 + 2 t ^ 2) / 4`, `lam = -6`, and `s = 1` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem solvesVCNLSND_ex11 (d₂ q : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    SolvesVCNLSND (fun _ ↦ 2) (fun s ↦ -(1 + 2 * s ^ 2) / 4) (-2 * (3 : ℝ)) 1
      ex11Transform.β ex11Transform.μ
      (ex11Transform.apply (hyperplaneLift 3 (rogueWaveIChi d₂ q)))
      (ex11Transform.apply (hyperplaneLift 3 (rogueWaveIPhi d₂ q))) x t :=
  solvesVCNLSND_hyperplaneLift_of_solvesManakov1D (isRiccatiSolutionND_ex11 t)
    (ex11Transform_μ_pos t) (contDiff_rogueWaveIChi d₂ q) (contDiff_rogueWaveIPhi d₂ q)
    (solvesManakov1D_rogueWaveI d₂ q _ _)

/-- Explicit simplified PDE form of the 3D type I rogue wave system with nonlinearity coefficient
`-12 * exp(t ^ 2)`. -/
theorem ex11_pde_eq (d₂ q : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    let ψ := ex11Transform.apply (hyperplaneLift 3 (rogueWaveIChi d₂ q))
    let φ := ex11Transform.apply (hyperplaneLift 3 (rogueWaveIPhi d₂ q))
    I * deriv (fun τ ↦ ψ x τ) t =
        (-2 : ℂ) * Δ (fun y ↦ ψ y t) x - (((1 + 2 * t ^ 2) / 4 * ‖x‖ ^ 2 : ℝ) : ℂ) * ψ x t -
          ((12 * Real.exp (t ^ 2) * (‖φ x t‖ ^ 2 + ‖ψ x t‖ ^ 2) : ℝ) : ℂ) * ψ x t ∧
      I * deriv (fun τ ↦ φ x τ) t =
        (-2 : ℂ) * Δ (fun y ↦ φ y t) x - (((1 + 2 * t ^ 2) / 4 * ‖x‖ ^ 2 : ℝ) : ℂ) * φ x t -
          ((12 * Real.exp (t ^ 2) * (‖φ x t‖ ^ 2 + ‖ψ x t‖ ^ 2) : ℝ) : ℂ) * φ x t := by
  have h := cubic_vcnls_pde_eq (12 * Real.exp (t ^ 2)) (solvesVCNLSND_ex11 d₂ q x t)
    (by linear_combination ex11_nonlinearity_coeff t)
  push_cast at h ⊢; generalize Complex.exp ((t : ℂ) ^ 2) = et2 at h ⊢
  exact ⟨by linear_combination h.1, by linear_combination h.2⟩

/-- Non-vacuity check: whenever `d₂ + 3 * q ≠ 0`, the first component of the 3D type I rogue wave
solution is strictly nonzero at `(0, 0)` (evaluating to `-8 / 5 * (d₂ + 3 * q)`). -/
theorem ex11_chi_ne_zero_at_origin {d₂ q : ℝ} (hA : d₂ + 3 * q ≠ 0) :
    ex11Transform.apply (hyperplaneLift 3 (rogueWaveIChi d₂ q)) 0 0 ≠ 0 := by
  have hval : ex11Transform.apply (hyperplaneLift 3 (rogueWaveIChi d₂ q)) 0 0 =
      ((-8 / 5 * (d₂ + 3 * q) : ℝ) : ℂ) := by
    rw [SimilarityTransformND.apply_def, hyperplaneLift_def, rogueWaveIChi_def]
    dsimp only; rw [rogueWaveIDenom_def]; simp [TauCeti.Real.erf_zero, ex11Transform]; ring
  rw [hval]; exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hA)

end Papers.arxiv_2310_14440
