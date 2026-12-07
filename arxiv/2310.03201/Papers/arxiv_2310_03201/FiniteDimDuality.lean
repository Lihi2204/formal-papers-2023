module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "A Hidden Convexity in
   Continuum Mechanics, with application to classical, continuous-time, rate-(in)dependent
   plasticity", arXiv:2310.03201 (v3), https://arxiv.org/abs/2310.03201v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2310_03201.Defs
public import TauCeti.Analysis.Convex.Conjugate
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Finite-Dimensional Hidden Convexity, Algebraic Duality, and Legendre–Fenchel Realization

This module formalizes the finite-dimensional motivation and conceptual duality results in Amit
Acharya, *A Hidden Convexity in Continuum Mechanics, with application to classical,
continuous-time, rate-(in)dependent plasticity* (`arXiv:2310.03201v3`), under standard Lean axioms:
pre-dual Lagrangian stationarity and concavity of
$S_H(\lambda) = \inf_U (H(U) - \lambda \cdot G(U))$ for arbitrary nonlinear $G$; dual variational
equations for nonlinear algebraic systems $A(x) = 0$ versus least-squares normal equations on
$\bar{A} x = b$; complete critical-point classification for the circle–line system with shifted
quadratic potential; and pointwise Legendre–Fenchel realization
$\mathcal{L}_H(\mathcal{D}, U_H(P(\mathcal{D}), \mathcal{D})) = -M^*(P(\mathcal{D}), \mathcal{D})$.

## Source correspondence
- `dual_cont_mech_plasticity.tex`, Sec. 1 `\eqref{eq:intro_LM}`
  (lines 70–81) and Appendices A.1–A.3 (lines 497–678).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_03201

open Filter Function Matrix Set
open scoped InnerProductSpace Matrix Topology

/-! ### Section 1: Finite-dimensional pre-dual Lagrangian and hidden concavity -/

section IntroMotivation
section
variable {n m : ℕ} (H : EuclideanSpace ℝ (Fin n) → ℝ)
  (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

/-- Pre-dual Lagrangian $\mathcal{L}_H(U, \lambda) = H(U) - \langle \lambda, G(U) \rangle$. -/
def introLagrangian (U : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  H U - ⟪lam, G U⟫_ℝ
/-- Function-level unfolding of `introLagrangian`. -/
theorem introLagrangian_def : introLagrangian H G = fun U lam ↦ H U - ⟪lam, G U⟫_ℝ := by rfl
/-- Pointwise evaluation of `introLagrangian`. -/
@[simp, grind =] theorem introLagrangian_apply (U : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) : introLagrangian H G U lam = H U - ⟪lam, G U⟫_ℝ := by rfl

/-- Infimal dual objective $S_H(\lambda) = \inf_{U \in \mathbb{R}^n} \mathcal{L}_H(U, \lambda)$. -/
def infDualObjective (lam : EuclideanSpace ℝ (Fin m)) : ℝ := ⨅ U, introLagrangian H G U lam
/-- Function-level unfolding of `infDualObjective`. -/
theorem infDualObjective_def :
    infDualObjective H G = fun lam ↦ ⨅ U, introLagrangian H G U lam := by rfl
/-- Pointwise evaluation of `infDualObjective`. -/
@[simp, grind =] theorem infDualObjective_apply (lam : EuclideanSpace ℝ (Fin m)) :
    infDualObjective H G lam = ⨅ U, introLagrangian H G U lam := by rfl

/-- For arbitrary `H` and arbitrary nonlinear `G`, `infDualObjective H G` is concave on any convex
set `O` on which the pointwise infima are bounded below. -/
theorem concaveOn_infDualObjective {O : Set (EuclideanSpace ℝ (Fin m))} (hO : Convex ℝ O)
    (hbdd : ∀ lam ∈ O, BddBelow (Set.range fun U ↦ introLagrangian H G U lam)) :
    ConcaveOn ℝ O (infDualObjective H G) := by
  refine ⟨hO, fun x hx y hy a b ha hb hab ↦ le_ciInf fun U ↦ ?_⟩
  have hlin : a * introLagrangian H G U x + b * introLagrangian H G U y =
      introLagrangian H G U (a • x + b • y) := by
    simp only [introLagrangian_apply, inner_add_left, real_inner_smul_left]
    linear_combination H U * hab
  simpa only [infDualObjective_apply, smul_eq_mul, ← hlin] using
    add_le_add (mul_le_mul_of_nonneg_left (ciInf_le (hbdd x hx) U) ha)
      (mul_le_mul_of_nonneg_left (ciInf_le (hbdd y hy) U) hb)

/-- Negating `infDualObjective H G` yields a convex functional on `O` for arbitrary `H` and `G`. -/
theorem convexOn_neg_infDualObjective {O : Set (EuclideanSpace ℝ (Fin m))} (hO : Convex ℝ O)
    (hbdd : ∀ lam ∈ O, BddBelow (Set.range fun U ↦ introLagrangian H G U lam)) :
    ConvexOn ℝ O (fun lam ↦ -infDualObjective H G lam) :=
  (concaveOn_infDualObjective H G hO hbdd).neg
end

section
variable {n m : ℕ} {H : EuclideanSpace ℝ (Fin n) → ℝ}
  {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {gradH : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {DG : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}

/-- Joint Fréchet derivative of `(U, lam) ↦ introLagrangian H G U lam` on the product space. -/
theorem hasFDerivAt_introLagrangian {U : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hH : HasFDerivAt H (innerSL ℝ (gradH U)) U) (hG : HasFDerivAt G (DG U) U) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ introLagrangian H G p.1 p.2)
      (((innerSL ℝ (gradH U)).comp (ContinuousLinearMap.fst ℝ _ _)) -
        (((innerSL ℝ lam).comp ((DG U).comp (ContinuousLinearMap.fst ℝ _ _))) +
          ((innerSL ℝ (G U)).comp (ContinuousLinearMap.snd ℝ _ _)))) (U, lam) := by
  have hsub := (hH.comp (U, lam) hasFDerivAt_fst).sub
    (hasFDerivAt_snd.inner ℝ (hG.comp (U, lam) hasFDerivAt_fst))
  exact hsub.congr_fderiv <| ContinuousLinearMap.ext fun ⟨dU, dlam⟩ ↦ by
    simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]

/-- Joint stationarity of `introLagrangian` at `(U, lam)` holds iff primal stationarity and
primal feasibility $G(U) = 0$ both hold. -/
theorem hasFDerivAt_introLagrangian_eq_zero_iff {U : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin m)}
    (hH : HasFDerivAt H (innerSL ℝ (gradH U)) U) (hG : HasFDerivAt G (DG U) U) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ introLagrangian H G p.1 p.2)
      (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (U, lam) ↔
      (∀ dU, ⟪gradH U, dU⟫_ℝ - ⟪lam, DG U dU⟫_ℝ = 0) ∧ G U = 0 := by
  have hfd := hasFDerivAt_introLagrangian lam hH hG
  refine ⟨fun h0 ↦ ⟨fun dU ↦ by
      simpa [innerSL_apply_apply] using ContinuousLinearMap.ext_iff.mp (hfd.unique h0) (dU, 0),
    (inner_self_eq_zero (𝕜 := ℝ)).mp (by
      simpa [innerSL_apply_apply] using ContinuousLinearMap.ext_iff.mp (hfd.unique h0) (0, G U))⟩,
    fun ⟨hstat, hGU⟩ ↦ hfd.congr_fderiv <| ContinuousLinearMap.ext fun ⟨dU, _⟩ ↦ by
      have := hstat dU; simp [innerSL_apply_apply, hGU]; linarith⟩

/-- Along a differentiable DtP map `U_H` satisfying primal stationarity at `lam`, the reduced dual
functional `lam' ↦ introLagrangian H G (U_H lam') lam'` has derivative
`-innerSL ℝ (G (U_H lam))`. -/
theorem hasFDerivAt_introLagrangian_comp_dtp
    {U_H : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {DU : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hH : HasFDerivAt H (innerSL ℝ (gradH (U_H lam))) (U_H lam))
    (hG : HasFDerivAt G (DG (U_H lam)) (U_H lam)) (hU : HasFDerivAt U_H DU lam)
    (hstat : ∀ dU, ⟪gradH (U_H lam), dU⟫_ℝ - ⟪lam, DG (U_H lam) dU⟫_ℝ = 0) :
    HasFDerivAt (fun lam' ↦ introLagrangian H G (U_H lam') lam')
      (-innerSL ℝ (G (U_H lam))) lam := by
  refine ((hH.comp lam hU).sub ((hasFDerivAt_id lam).inner ℝ (hG.comp lam hU))).congr_fderiv <|
    ContinuousLinearMap.ext fun dlam ↦ ?_
  have := hstat (DU dlam)
  simp only [neg_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, Function.comp_apply,
    id_eq]
  rw [real_inner_comm dlam (G (U_H lam))]; linarith

/-- If `U_H` satisfies primal stationarity on `O` and is differentiable at `lam ∈ O`, then `lam`
is a critical point of `lam' ↦ introLagrangian H G (U_H lam') lam'` iff `G (U_H lam) = 0`. -/
theorem fderiv_introLagrangian_comp_dtp_eq_zero_iff
    {U_H : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {O : Set (EuclideanSpace ℝ (Fin m))} {lam : EuclideanSpace ℝ (Fin m)} (hlam : lam ∈ O)
    (hH : HasFDerivAt H (innerSL ℝ (gradH (U_H lam))) (U_H lam))
    (hG : HasFDerivAt G (DG (U_H lam)) (U_H lam)) (hU : DifferentiableAt ℝ U_H lam)
    (hstat : ∀ μ ∈ O, ∀ dU, ⟪gradH (U_H μ), dU⟫_ℝ - ⟪μ, DG (U_H μ) dU⟫_ℝ = 0) :
    fderiv ℝ (fun lam' ↦ introLagrangian H G (U_H lam') lam') lam = 0 ↔ G (U_H lam) = 0 := by
  rw [(hasFDerivAt_introLagrangian_comp_dtp hH hG hU.hasFDerivAt (hstat lam hlam)).fderiv]
  exact ⟨fun h0 ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp
    (by simpa [innerSL_apply_apply] using ContinuousLinearMap.ext_iff.mp h0 (G (U_H lam))),
    fun hG0 ↦ by simp [hG0]⟩
end
end IntroMotivation

/-! ### Appendix A.1: Dual optimization for nonlinear algebraic systems vs. least squares -/

section AlgebraicDuality
section
variable {n N : ℕ} (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
  (H : EuclideanSpace ℝ (Fin n) → ℝ) (x_H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))

/-- Pre-dual auxiliary function $\widehat{S}_H(x, z) = \langle z, A(x) \rangle + H(x)$. -/
def algPreDual (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin N)) : ℝ := ⟪z, A x⟫_ℝ + H x
/-- Function-level unfolding of `algPreDual`. -/
theorem algPreDual_def : algPreDual A H = fun x z ↦ ⟪z, A x⟫_ℝ + H x := by rfl
/-- Pointwise evaluation of `algPreDual`. -/
@[simp, grind =] theorem algPreDual_apply (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin N)) : algPreDual A H x z = ⟪z, A x⟫_ℝ + H x := by rfl

/-- Reduced dual objective $S_H(z) = \langle z, A(x_H(z)) \rangle + H(x_H(z))$. -/
def algDualObjective (z : EuclideanSpace ℝ (Fin N)) : ℝ := algPreDual A H (x_H z) z
/-- Function-level unfolding of `algDualObjective`. -/
theorem algDualObjective_def : algDualObjective A H x_H = fun z ↦ algPreDual A H (x_H z) z := by rfl
/-- Pointwise evaluation of `algDualObjective`. -/
@[simp, grind =] theorem algDualObjective_apply (z : EuclideanSpace ℝ (Fin N)) :
    algDualObjective A H x_H z = algPreDual A H (x_H z) z := by rfl

/-- Least-squares objective $\|A(x)\|^2$ for an algebraic system $A(x) = 0$. -/
def leastSquaresObjective (x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖A x‖ ^ 2
/-- Function-level unfolding of `leastSquaresObjective`. -/
theorem leastSquaresObjective_def : leastSquaresObjective A = fun x ↦ ‖A x‖ ^ 2 := by rfl
/-- Pointwise evaluation of `leastSquaresObjective`. -/
@[simp, grind =] theorem leastSquaresObjective_apply (x : EuclideanSpace ℝ (Fin n)) :
    leastSquaresObjective A x = ‖A x‖ ^ 2 := by rfl
end

section
variable {n N : ℕ} {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
  {H : EuclideanSpace ℝ (Fin n) → ℝ}
  {x_H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
  {DA : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N)}

/-- Primal stationarity of `algPreDual` at `(x, z)` holds iff
$\langle z, DA(x)\,v \rangle + dH(x)\,v = 0$ for all $v \in \mathbb{R}^n$. -/
theorem hasFDerivAt_algPreDual_primal_eq_zero_iff
    {dH : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (z : EuclideanSpace ℝ (Fin N)) (hA : HasFDerivAt A (DA x) x) (hH : HasFDerivAt H dH x) :
    HasFDerivAt (fun x' ↦ algPreDual A H x' z) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x ↔
      ∀ v, ⟪z, DA x v⟫_ℝ + dH v = 0 := by
  have hfd : HasFDerivAt (fun x' ↦ algPreDual A H x' z) (((innerSL ℝ z).comp (DA x)) + dH) x :=
    ((innerSL ℝ z).hasFDerivAt.comp x hA).add hH
  refine ⟨fun h0 v ↦ by
      simpa [innerSL_apply_apply] using ContinuousLinearMap.ext_iff.mp (hfd.unique h0) v,
    fun hv ↦ hfd.congr_fderiv <| ContinuousLinearMap.ext fun v ↦ by
      simpa [innerSL_apply_apply] using hv v⟩

/-- Chain-rule gradient identity for `algDualObjective`: if `x_H` satisfies primal stationarity at
`z`, then `algDualObjective A H x_H` has Fréchet derivative `innerSL ℝ (A (x_H z))` at `z`. -/
theorem hasFDerivAt_algDualObjective {dH : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {Dx : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin N)}
    (hA : HasFDerivAt A (DA (x_H z)) (x_H z)) (hH : HasFDerivAt H dH (x_H z))
    (hx : HasFDerivAt x_H Dx z) (hstat : ∀ v, ⟪z, DA (x_H z) v⟫_ℝ + dH v = 0) :
    HasFDerivAt (algDualObjective A H x_H) (innerSL ℝ (A (x_H z))) z := by
  refine (((hasFDerivAt_id z).inner ℝ (hA.comp z hx)).add (hH.comp z hx)).congr_fderiv <|
    ContinuousLinearMap.ext fun dz ↦ ?_
  have := hstat (Dx dz)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, Function.comp_apply,
    id_eq]
  rw [real_inner_comm dz (A (x_H z))]; linarith

/-- Under DtP stationarity at `z₀`, `fderiv ℝ (algDualObjective A H x_H) z₀ = 0` iff
`A (x_H z₀) = 0`. -/
theorem fderiv_algDualObjective_eq_zero_iff {dH : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {Dx : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n)} {z₀ : EuclideanSpace ℝ (Fin N)}
    (hA : HasFDerivAt A (DA (x_H z₀)) (x_H z₀)) (hH : HasFDerivAt H dH (x_H z₀))
    (hx : HasFDerivAt x_H Dx z₀) (hstat : ∀ v, ⟪z₀, DA (x_H z₀) v⟫_ℝ + dH v = 0) :
    fderiv ℝ (algDualObjective A H x_H) z₀ = 0 ↔ A (x_H z₀) = 0 := by
  rw [(hasFDerivAt_algDualObjective hA hH hx hstat).fderiv]
  exact ⟨fun h0 ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp
    (by simpa [innerSL_apply_apply] using ContinuousLinearMap.ext_iff.mp h0 (A (x_H z₀))),
    fun hA0 ↦ by simp [hA0]⟩

/-- If `y` is the unique solution of `A x = 0`, then for every admissible `(H, x_H)` and every
critical point `z₀` of `algDualObjective A H x_H`, `x_H z₀ = y`. -/
theorem algDualObjective_critPt_eq_unique_sol {y : EuclideanSpace ℝ (Fin n)}
    (huniq : ∀ x, A x = 0 ↔ x = y) {dH : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {Dx : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n)} {z₀ : EuclideanSpace ℝ (Fin N)}
    (hA : HasFDerivAt A (DA (x_H z₀)) (x_H z₀)) (hH : HasFDerivAt H dH (x_H z₀))
    (hx : HasFDerivAt x_H Dx z₀) (hstat : ∀ v, ⟪z₀, DA (x_H z₀) v⟫_ℝ + dH v = 0)
    (hcrit : fderiv ℝ (algDualObjective A H x_H) z₀ = 0) : x_H z₀ = y :=
  (huniq (x_H z₀)).mp ((fderiv_algDualObjective_eq_zero_iff hA hH hx hstat).mp hcrit)

/-- Selection principle: if `(H, x_H)` satisfies DtP stationarity everywhere and
`algDualObjective A H x_H` has a unique critical point `z₀`, then `x_H z₀` solves `A x = 0` and is
the unique primal solution along `x_H`. -/
theorem algDualObjective_selection_principle
    {dH : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {Dx : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {z₀ : EuclideanSpace ℝ (Fin N)} (hA : ∀ z, HasFDerivAt A (DA (x_H z)) (x_H z))
    (hH : ∀ z, HasFDerivAt H (dH (x_H z)) (x_H z)) (hx : ∀ z, HasFDerivAt x_H (Dx z) z)
    (hstat : ∀ z v, ⟪z, DA (x_H z) v⟫_ℝ + dH (x_H z) v = 0)
    (huniqDual : ∀ z, fderiv ℝ (algDualObjective A H x_H) z = 0 ↔ z = z₀) :
    A (x_H z₀) = 0 ∧ ∀ z, A (x_H z) = 0 ↔ z = z₀ := by
  have hiff := fun z ↦ fderiv_algDualObjective_eq_zero_iff (hA z) (hH z) (hx z) (hstat z)
  exact ⟨(hiff z₀).mp ((huniqDual z₀).mpr rfl), fun z ↦ by rw [← hiff z, huniqDual z]⟩

/-- Fréchet derivative of `leastSquaresObjective A` is `2 • (innerSL ℝ (A x)).comp (DA x)`. -/
theorem hasFDerivAt_leastSquaresObjective {x : EuclideanSpace ℝ (Fin n)}
    (hA : HasFDerivAt A (DA x) x) :
    HasFDerivAt (leastSquaresObjective A) ((2 : ℝ) • (innerSL ℝ (A x)).comp (DA x)) x := by
  have hsq : HasFDerivAt (leastSquaresObjective A) ((2 : ℕ) • (innerSL ℝ (A x)).comp (DA x)) x :=
    by simpa [leastSquaresObjective_def, Function.comp_def] using hA.norm_sq
  exact hsq.congr_fderiv <| ContinuousLinearMap.ext fun v ↦ by simp

/-- Stationarity of `leastSquaresObjective A` at `x` holds iff
$\langle A(x), DA(x)\,v \rangle = 0$ for all $v$. -/
theorem fderiv_leastSquaresObjective_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)}
    (hA : HasFDerivAt A (DA x) x) :
    fderiv ℝ (leastSquaresObjective A) x = 0 ↔ ∀ v, ⟪A x, DA x v⟫_ℝ = 0 := by
  rw [(hasFDerivAt_leastSquaresObjective hA).fderiv]
  refine ⟨fun h0 v ↦ ?_, fun hv ↦ ContinuousLinearMap.ext fun v ↦ by
    simp [innerSL_apply_apply, hv v]⟩
  have hv := ContinuousLinearMap.ext_iff.mp h0 v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    zero_apply] at hv
  linarith
end

/-- Nonlinear counterexample showing stationarity of `leastSquaresObjective A` does not imply
`A x = 0`: for $A(x) = (x_0^2 + 1) e_0$ at $x = 0$, the least-squares gradient vanishes while
$A(0) \neq 0$. -/
theorem exists_nonlinear_leastSquares_critPt_ne_zero :
    let A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ EuclideanSpace.single 0 ((x 0) ^ 2 + 1)
    DifferentiableAt ℝ A 0 ∧ fderiv ℝ (leastSquaresObjective A) 0 = 0 ∧ A 0 ≠ 0 := by
  intro A
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfd : HasFDerivAt A (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 := by
    rw [show A = fun u ↦ ((proj u) ^ 2 + 1) • e by ext u i; fin_cases i; simp [A, e, proj]]
    exact (((proj.hasFDerivAt (x := 0)).pow 2 |>.add_const (1 : ℝ)).smul_const e).congr_fderiv <|
      ContinuousLinearMap.ext fun v ↦ by simp [proj]
  refine ⟨hfd.differentiableAt, ?_, fun h0 ↦ by simpa [A] using congrArg (fun w ↦ w 0) h0⟩
  rw [fderiv_leastSquaresObjective_eq_zero_iff (DA := fun _ ↦ 0) hfd]; simp

section
variable {n N : ℕ} (Abar : Matrix (Fin N) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin N))

/-- Residual $A(x) = \bar{A} x - b$ of a finite-dimensional linear system on `EuclideanSpace`. -/
def linearSystemResidual (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (Abar *ᵥ x.ofLp) - b
/-- Function-level unfolding of `linearSystemResidual`. -/
theorem linearSystemResidual_def :
    linearSystemResidual Abar b = fun x ↦ WithLp.toLp 2 (Abar *ᵥ x.ofLp) - b := by rfl
/-- Pointwise evaluation of `linearSystemResidual`. -/
@[simp, grind =] theorem linearSystemResidual_apply (x : EuclideanSpace ℝ (Fin n)) :
    linearSystemResidual Abar b x = WithLp.toLp 2 (Abar *ᵥ x.ofLp) - b := by rfl

/-- Quadratic DtP mapping $x_H(z) = -\bar{A}^T z$ for $\bar{A} x = b$ with
$H(x) = \frac{1}{2}\|x\|^2$. -/
def linearQuadraticDtP (z : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin n) :=
  -WithLp.toLp 2 (Abarᵀ *ᵥ z.ofLp)
/-- Function-level unfolding of `linearQuadraticDtP`. -/
theorem linearQuadraticDtP_def :
    linearQuadraticDtP Abar = fun z ↦ -WithLp.toLp 2 (Abarᵀ *ᵥ z.ofLp) := by rfl
/-- Pointwise evaluation of `linearQuadraticDtP`. -/
@[simp, grind =] theorem linearQuadraticDtP_apply (z : EuclideanSpace ℝ (Fin N)) :
    linearQuadraticDtP Abar z = -WithLp.toLp 2 (Abarᵀ *ᵥ z.ofLp) := by rfl

private lemma hasFDerivAt_linearSystemResidual (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (linearSystemResidual Abar b)
      (Matrix.toEuclideanLin Abar).toContinuousLinearMap x :=
  (Matrix.toEuclideanLin Abar).toContinuousLinearMap.hasFDerivAt.sub_const b

private lemma inner_toLp_mulVec (z : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪z, WithLp.toLp 2 (Abar *ᵥ x.ofLp)⟫_ℝ = ⟪WithLp.toLp 2 (Abarᵀ *ᵥ z.ofLp), x⟫_ℝ := by
  change ⟪z, Matrix.toEuclideanLin Abar x⟫_ℝ = ⟪Matrix.toEuclideanLin Abarᵀ z, x⟫_ℝ
  have hadj : Matrix.toEuclideanLin Abarᵀ = (Matrix.toEuclideanLin Abar).adjoint := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint Abar
  rw [hadj, LinearMap.adjoint_inner_left]

/-- Critical points of `leastSquaresObjective (linearSystemResidual Abar b)` satisfy the normal
equations $(\bar{A}^T \bar{A}) z = \bar{A}^T b$. -/
theorem fderiv_leastSquares_linearSystemResidual_eq_zero_iff (z : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (leastSquaresObjective (linearSystemResidual Abar b)) z = 0 ↔
      (Abarᵀ * Abar) *ᵥ z.ofLp = Abarᵀ *ᵥ b.ofLp := by
  rw [fderiv_leastSquaresObjective_eq_zero_iff (DA := fun _ ↦ _)
    (hasFDerivAt_linearSystemResidual Abar b z)]
  refine ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · set w := WithLp.toLp 2 ((Abarᵀ * Abar) *ᵥ z.ofLp - Abarᵀ *ᵥ b.ofLp)
    have hw : ⟪WithLp.toLp 2 (Abar *ᵥ z.ofLp) - b, WithLp.toLp 2 (Abar *ᵥ w.ofLp)⟫_ℝ = 0 := h w
    rw [inner_sub_left, inner_toLp_mulVec, inner_toLp_mulVec, ← inner_sub_left,
      show WithLp.toLp 2 (Abarᵀ *ᵥ (WithLp.toLp 2 (Abar *ᵥ z.ofLp)).ofLp) -
        WithLp.toLp 2 (Abarᵀ *ᵥ b.ofLp) = w by ext i; simp [w, Matrix.mulVec_mulVec]] at hw
    exact sub_eq_zero.mp (congrArg WithLp.ofLp (inner_self_eq_zero.mp hw))
  · change ⟪WithLp.toLp 2 (Abar *ᵥ z.ofLp) - b, WithLp.toLp 2 (Abar *ᵥ v.ofLp)⟫_ℝ = 0
    rw [inner_sub_left, inner_toLp_mulVec, inner_toLp_mulVec, ← inner_sub_left,
      show WithLp.toLp 2 (Abarᵀ *ᵥ (WithLp.toLp 2 (Abar *ᵥ z.ofLp)).ofLp) -
        WithLp.toLp 2 (Abarᵀ *ᵥ b.ofLp) = 0 by
        ext i; have hi := congrFun h i
        simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_zero, Pi.zero_apply]
        rw [Matrix.mulVec_mulVec]; linarith, inner_zero_left]

/-- The least-squares normal equations $(\bar{A}^T \bar{A}) z = \bar{A}^T b$ admit a solution
$z \in \mathbb{R}^n$ for every $\bar{A} \in \mathbb{R}^{N \times n}$ and $b \in \mathbb{R}^N$. -/
theorem normalEquations_solvable (rhs : Fin N → ℝ) :
    ∃ z : Fin n → ℝ, (Abarᵀ * Abar) *ᵥ z = Abarᵀ *ᵥ rhs := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) := Matrix.toEuclideanLin Abar
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := LinearMap.range T
  let bE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 rhs
  rcases LinearMap.mem_range.mp (Submodule.starProjection_apply_mem K bE) with ⟨zE, hzE⟩
  refine ⟨zE.ofLp, (fderiv_leastSquares_linearSystemResidual_eq_zero_iff Abar bE zE).mp ?_⟩
  rw [fderiv_leastSquaresObjective_eq_zero_iff (DA := fun _ ↦ _)
    (hasFDerivAt_linearSystemResidual Abar bE zE)]
  intro v; change ⟪linearSystemResidual Abar bE zE, T v⟫_ℝ = 0
  have horth := Submodule.sub_starProjection_mem_orthogonal (K := K) bE
  have h0 : ⟪T v, bE - T zE⟫_ℝ = 0 := by
    rw [hzE]; exact (Submodule.mem_orthogonal K _).mp horth (T v) (LinearMap.mem_range_self T v)
  rw [show linearSystemResidual Abar bE zE = -(bE - T zE) by ext i; simp [T],
    inner_neg_left, real_inner_comm, h0, neg_zero]

private lemma hasFDerivAt_half_norm_sq (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq
  exact (h1.const_mul (1 / 2 : ℝ)).congr_fderiv <| ContinuousLinearMap.ext fun v ↦ by simp

/-- For quadratic $H(x) = \frac{1}{2}\|x\|^2$ and residual $\bar{A} x - b$, primal stationarity of
`algPreDual` uniquely determines $x = -\bar{A}^T z$. -/
theorem hasFDerivAt_algPreDual_linearQuadratic_eq_zero_iff
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt
      (fun u ↦ algPreDual (linearSystemResidual Abar b) (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) u z)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x ↔ x = linearQuadraticDtP Abar z := by
  rw [hasFDerivAt_algPreDual_primal_eq_zero_iff (DA := fun _ ↦ _) z
    (hasFDerivAt_linearSystemResidual Abar b x) (hasFDerivAt_half_norm_sq x)]
  refine ⟨fun h ↦ sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_), ?_⟩
  · have hv : ⟪z, WithLp.toLp 2 (Abar *ᵥ (x - linearQuadraticDtP Abar z).ofLp)⟫_ℝ +
        ⟪x, x - linearQuadraticDtP Abar z⟫_ℝ = 0 := h (x - linearQuadraticDtP Abar z)
    rwa [inner_toLp_mulVec, ← inner_add_left, show WithLp.toLp 2 (Abarᵀ *ᵥ z.ofLp) + x =
      x - linearQuadraticDtP Abar z by simp [linearQuadraticDtP_apply, sub_neg_eq_add, add_comm]]
      at hv
  · rintro rfl v
    change ⟪z, WithLp.toLp 2 (Abar *ᵥ v.ofLp)⟫_ℝ + ⟪linearQuadraticDtP Abar z, v⟫_ℝ = 0
    rw [inner_toLp_mulVec, linearQuadraticDtP_apply, inner_neg_left]; ring

/-- With quadratic $H(x) = \frac{1}{2}\|x\|^2$ and $x_H(z) = -\bar{A}^T z$, critical points of
`algDualObjective` are governed by $-(\bar{A} \bar{A}^T) z = b$. -/
theorem fderiv_algDualObjective_linearQuadratic_eq_zero_iff (z : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (algDualObjective (linearSystemResidual Abar b)
      (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (linearQuadraticDtP Abar)) z = 0 ↔
      -(Abar * Abarᵀ) *ᵥ z.ofLp = b.ofLp := by
  have hx : HasFDerivAt (linearQuadraticDtP Abar)
      (-(Matrix.toEuclideanLin Abarᵀ).toContinuousLinearMap) z :=
    (Matrix.toEuclideanLin Abarᵀ).toContinuousLinearMap.hasFDerivAt.neg
  have hstat := (hasFDerivAt_algPreDual_primal_eq_zero_iff (DA := fun _ ↦ _) z
    (hasFDerivAt_linearSystemResidual Abar b _) (hasFDerivAt_half_norm_sq _)).mp
    ((hasFDerivAt_algPreDual_linearQuadratic_eq_zero_iff Abar b _ z).mpr rfl)
  rw [fderiv_algDualObjective_eq_zero_iff (DA := fun _ ↦ _)
    (hasFDerivAt_linearSystemResidual Abar b _) (hasFDerivAt_half_norm_sq _) hx hstat,
    linearSystemResidual_apply, sub_eq_zero]
  refine ⟨fun h ↦ by simpa [linearQuadraticDtP_apply, Matrix.mulVec_neg, Matrix.neg_mulVec,
      Matrix.mulVec_mulVec] using congrArg WithLp.ofLp h, fun h ↦ ?_⟩
  ext i; simpa [linearQuadraticDtP_apply, Matrix.mulVec_neg, Matrix.neg_mulVec,
    Matrix.mulVec_mulVec] using congrFun h i

/-- Every solution `z` of $-(\bar{A}\bar{A}^T) z = b$ recovers a primal solution
$x = -\bar{A}^T z$ of $\bar{A} x = b$. -/
theorem linearQuadraticDtP_solves_of_dual_eq (z : EuclideanSpace ℝ (Fin N))
    (hz : -(Abar * Abarᵀ) *ᵥ z.ofLp = b.ofLp) :
    Abar *ᵥ (linearQuadraticDtP Abar z).ofLp = b.ofLp := by
  simpa [linearQuadraticDtP_apply, Matrix.mulVec_neg, Matrix.neg_mulVec,
    Matrix.mulVec_mulVec] using hz

/-- Exact column-space equality $\mathrm{range}(\bar{A}) = \mathrm{range}(\bar{A}\bar{A}^T)$. -/
theorem range_mulVec_eq_range_mul_transpose_mulVec :
    Set.range Abar.mulVec = Set.range (Abar * Abarᵀ).mulVec := by
  ext y; refine ⟨?_, fun ⟨z, hz⟩ ↦ ⟨Abarᵀ *ᵥ z, by rw [Matrix.mulVec_mulVec, hz]⟩⟩
  rintro ⟨x, rfl⟩; rcases normalEquations_solvable Abarᵀ x with ⟨z, hz⟩
  exact ⟨z, by simpa [Matrix.transpose_transpose] using hz⟩

/-- Solvability of the quadratic dual linear system $-(\bar{A}\bar{A}^T) z = b$ is equivalent to
solvability of the primal linear system $\bar{A} x = b$. -/
theorem exists_dualLinearSystem_iff_exists_primal (rhs : Fin N → ℝ) :
    (∃ z : Fin N → ℝ, -(Abar * Abarᵀ) *ᵥ z = rhs) ↔ (∃ x : Fin n → ℝ, Abar *ᵥ x = rhs) := by
  have hneg : (∃ z : Fin N → ℝ, -(Abar * Abarᵀ) *ᵥ z = rhs) ↔
      rhs ∈ Set.range (Abar * Abarᵀ).mulVec :=
    ⟨fun ⟨z, hz⟩ ↦ ⟨-z, by simpa [Matrix.mulVec_neg, Matrix.neg_mulVec] using hz⟩,
     fun ⟨z, hz⟩ ↦ ⟨-z, by simpa [Matrix.mulVec_neg, Matrix.neg_mulVec] using hz⟩⟩
  rw [hneg, ← range_mulVec_eq_range_mul_transpose_mulVec]; rfl
end

/-- Inconsistent linear system $\bar{A} x = b$ whose least-squares objective has a critical point
solving $(\bar{A}^T \bar{A}) z = \bar{A}^T b$, while $\bar{A} x = b$ has no solution. -/
theorem exists_inconsistent_linearSystem_leastSquares_critPt :
    ∃ (Abar : Matrix (Fin 2) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (z : EuclideanSpace ℝ (Fin 1)),
      fderiv ℝ (leastSquaresObjective (linearSystemResidual Abar b)) z = 0 ∧
        linearSystemResidual Abar b z ≠ 0 ∧ ¬ ∃ x : Fin 1 → ℝ, Abar *ᵥ x = b.ofLp := by
  let Abar : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 0 else 1
  refine ⟨Abar, b, 0, ?_, ?_, ?_⟩
  · rw [fderiv_leastSquares_linearSystemResidual_eq_zero_iff]
    ext j; fin_cases j; simp [Abar, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h0; have h1 := congrArg (fun w ↦ w.ofLp 1) h0; simp [Abar, b] at h1
  · rintro ⟨x, hx⟩; have h1 := congrFun hx 1; simp [Abar, b, Matrix.mulVec, dotProduct] at h1
end AlgebraicDuality

/-! ### Appendix A.2: Circle–line intersection and shifted quadratic base potentials -/

section CircleLineBaseExample

/-- Primal circle–line system $x^2 + y^2 = 1$ and $x = \alpha$ on $\mathbb{R}^2$. -/
def circleLinePrimal (α x y : ℝ) : Prop := x ^ 2 + y ^ 2 = 1 ∧ x = α
/-- Function-level unfolding of `circleLinePrimal`. -/
theorem circleLinePrimal_def (α : ℝ) :
    circleLinePrimal α = fun x y ↦ x ^ 2 + y ^ 2 = 1 ∧ x = α := by rfl
/-- Pointwise characterization of `circleLinePrimal`. -/
@[grind =] theorem circleLinePrimal_iff (α x y : ℝ) :
    circleLinePrimal α x y ↔ x ^ 2 + y ^ 2 = 1 ∧ x = α := by rfl

/-- Complete solution characterization of `circleLinePrimal`. -/
theorem circleLinePrimal_iff_solutions (α x y : ℝ) :
    circleLinePrimal α x y ↔
      |α| ≤ 1 ∧ x = α ∧ (y = Real.sqrt (1 - α ^ 2) ∨ y = -Real.sqrt (1 - α ^ 2)) := by
  rw [circleLinePrimal_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hc, rfl⟩
    exact ⟨abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg y]), rfl,
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [Real.sq_sqrt (by nlinarith [sq_nonneg y])]; linarith)⟩
  · rintro ⟨habs, rfl, rfl | rfl⟩ <;>
    · have hm := abs_le_one_iff_mul_self_le_one.mp habs
      simp [Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by nlinarith)]

/-- The primal circle–line system admits a real solution iff $|\alpha| \le 1$. -/
theorem exists_circleLinePrimal_iff (α : ℝ) :
    (∃ x y, circleLinePrimal α x y) ↔ |α| ≤ 1 :=
  ⟨fun ⟨x, y, h⟩ ↦ ((circleLinePrimal_iff_solutions α x y).mp h).1, fun h ↦
    ⟨α, Real.sqrt (1 - α ^ 2), (circleLinePrimal_iff_solutions α α _).mpr ⟨h, rfl, Or.inl rfl⟩⟩⟩

/-- Pre-dual auxiliary objective $\widehat{S}(x, y, \lambda, \gamma)$ for the circle–line system. -/
def circleLinePreDual (α xBar yBar x y lam gam : ℝ) : ℝ :=
  lam * (x ^ 2 + y ^ 2 - 1) + gam * (x - α) +
    (1 / 2 : ℝ) * (x - xBar) ^ 2 + (1 / 2 : ℝ) * (y - yBar) ^ 2
/-- Function-level unfolding of `circleLinePreDual`. -/
theorem circleLinePreDual_def (α xBar yBar : ℝ) :
    circleLinePreDual α xBar yBar = fun x y lam gam ↦ lam * (x ^ 2 + y ^ 2 - 1) + gam * (x - α) +
      (1 / 2 : ℝ) * (x - xBar) ^ 2 + (1 / 2 : ℝ) * (y - yBar) ^ 2 := by rfl
/-- Pointwise evaluation of `circleLinePreDual`. -/
@[simp, grind =] theorem circleLinePreDual_apply (α xBar yBar x y lam gam : ℝ) :
    circleLinePreDual α xBar yBar x y lam gam = lam * (x ^ 2 + y ^ 2 - 1) + gam * (x - α) +
      (1 / 2 : ℝ) * (x - xBar) ^ 2 + (1 / 2 : ℝ) * (y - yBar) ^ 2 := by rfl

/-- First coordinate $x_H(\lambda, \gamma) = \frac{\bar{x} - \gamma}{2\lambda + 1}$ of the
circle–line DtP map. -/
def circleLineDtPX (xBar lam gam : ℝ) : ℝ := (xBar - gam) / (2 * lam + 1)
/-- Function-level unfolding of `circleLineDtPX`. -/
theorem circleLineDtPX_def (xBar : ℝ) :
    circleLineDtPX xBar = fun lam gam ↦ (xBar - gam) / (2 * lam + 1) := by rfl
/-- Pointwise evaluation of `circleLineDtPX`. -/
@[simp, grind =] theorem circleLineDtPX_apply (xBar lam gam : ℝ) :
    circleLineDtPX xBar lam gam = (xBar - gam) / (2 * lam + 1) := by rfl

/-- Second coordinate $y_H(\lambda) = \frac{\bar{y}}{2\lambda + 1}$ of the circle–line DtP map. -/
def circleLineDtPY (yBar lam : ℝ) : ℝ := yBar / (2 * lam + 1)
/-- Function-level unfolding of `circleLineDtPY`. -/
theorem circleLineDtPY_def (yBar : ℝ) :
    circleLineDtPY yBar = fun lam ↦ yBar / (2 * lam + 1) := by rfl
/-- Pointwise evaluation of `circleLineDtPY`. -/
@[simp, grind =] theorem circleLineDtPY_apply (yBar lam : ℝ) :
    circleLineDtPY yBar lam = yBar / (2 * lam + 1) := by rfl

/-- Joint Fréchet derivative of `(x, y) ↦ circleLinePreDual α xBar yBar x y lam gam`. -/
theorem hasFDerivAt_circleLinePreDual_primal (α xBar yBar x y lam gam : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ circleLinePreDual α xBar yBar p.1 p.2 lam gam)
      ((2 * lam * x + gam + (x - xBar)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * lam * y + (y - yBar)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have hx : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    hasFDerivAt_fst
  have hy : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
    hasFDerivAt_snd
  refine ((((((hx.pow 2).add (hy.pow 2)).sub_const 1 |>.const_mul lam).add
    ((hx.sub_const α).const_mul gam)).add (((hx.sub_const xBar).pow 2).const_mul (1 / 2 : ℝ))).add
    (((hy.sub_const yBar).pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv <|
    ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring

private lemma fderiv_circleLinePreDual_primal_raw (α xBar yBar x y lam gam : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ circleLinePreDual α xBar yBar p.1 p.2 lam gam) (x, y) = 0 ↔
      2 * lam * x + gam + (x - xBar) = 0 ∧ 2 * lam * y + (y - yBar) = 0 := by
  rw [(hasFDerivAt_circleLinePreDual_primal α xBar yBar x y lam gam).fderiv]
  exact ⟨fun h0 ↦ ⟨by simpa using ContinuousLinearMap.ext_iff.mp h0 (1, 0),
    by simpa using ContinuousLinearMap.ext_iff.mp h0 (0, 1)⟩,
    fun ⟨h1, h2⟩ ↦ ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp [h1, h2]⟩

/-- For $\lambda \neq -\frac{1}{2}$, $(x, y)$ is a critical point of `circleLinePreDual` in
$(x, y)$ iff $x = x_H(\lambda, \gamma)$ and $y = y_H(\lambda)$. -/
theorem fderiv_circleLinePreDual_primal_eq_zero_iff (α xBar yBar x y : ℝ)
    {lam : ℝ} (hlam : lam ≠ -(1 / 2 : ℝ)) (gam : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ circleLinePreDual α xBar yBar p.1 p.2 lam gam) (x, y) = 0 ↔
      x = circleLineDtPX xBar lam gam ∧ y = circleLineDtPY yBar lam := by
  have hden : 2 * lam + 1 ≠ 0 := fun h0 ↦ hlam (by linarith)
  rw [fderiv_circleLinePreDual_primal_raw, circleLineDtPX_apply, circleLineDtPY_apply]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨(eq_div_iff hden).mpr (by linarith), (eq_div_iff hden).mpr (by linarith)⟩,
    fun ⟨hx, hy⟩ ↦ by rw [hx, hy]; exact ⟨by field_simp [hden]; ring, by field_simp [hden]; ring⟩⟩

/-- Dual objective $S(\lambda, \gamma) = \widehat{S}(x_H(\lambda, \gamma), y_H(\lambda), \lambda,
\gamma)$ for the circle–line intersection problem. -/
def circleLineDual (α xBar yBar lam gam : ℝ) : ℝ :=
  circleLinePreDual α xBar yBar (circleLineDtPX xBar lam gam) (circleLineDtPY yBar lam) lam gam
/-- Function-level unfolding of `circleLineDual`. -/
theorem circleLineDual_def (α xBar yBar : ℝ) :
    circleLineDual α xBar yBar = fun lam gam ↦
      circleLinePreDual α xBar yBar (circleLineDtPX xBar lam gam) (circleLineDtPY yBar lam)
        lam gam := by rfl
/-- Pointwise evaluation of `circleLineDual`. -/
@[simp, grind =] theorem circleLineDual_apply (α xBar yBar lam gam : ℝ) :
    circleLineDual α xBar yBar lam gam =
      circleLinePreDual α xBar yBar (circleLineDtPX xBar lam gam) (circleLineDtPY yBar lam)
        lam gam := by rfl

/-- For $\lambda \neq -\frac{1}{2}$, the joint Fréchet derivative of `circleLineDual` wrt
$(\lambda, \gamma)$ has components $(x_H^2 + y_H^2 - 1, x_H - \alpha)$. -/
theorem hasFDerivAt_circleLineDual (α xBar yBar : ℝ) {lam : ℝ} (hlam : lam ≠ -(1 / 2 : ℝ))
    (gam : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ circleLineDual α xBar yBar q.1 q.2)
      ((circleLineDtPX xBar lam gam ^ 2 + circleLineDtPY yBar lam ^ 2 - 1) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (circleLineDtPX xBar lam gam - α) • ContinuousLinearMap.snd ℝ ℝ ℝ) (lam, gam) := by
  have hden : 2 * lam + 1 ≠ 0 := fun h0 ↦ hlam (by linarith)
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (lam, gam) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (lam, gam) :=
    hasFDerivAt_snd
  have hinv := (hasDerivAt_inv hden).comp_hasFDerivAt (lam, gam) ((hfst.const_mul 2).add_const 1)
  have hdtpX : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ circleLineDtPX xBar q.1 q.2) (lam, gam) := by
    rw [show (fun q : ℝ × ℝ ↦ circleLineDtPX xBar q.1 q.2) =
      fun q ↦ (xBar - q.2) * (2 * q.1 + 1)⁻¹ by ext q; simp [div_eq_mul_inv]]
    exact ((hsnd.const_sub xBar).mul hinv).differentiableAt
  have hdtpY : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ circleLineDtPY yBar q.1) (lam, gam) := by
    rw [show (fun q : ℝ × ℝ ↦ circleLineDtPY yBar q.1) =
      fun q ↦ yBar * (2 * q.1 + 1)⁻¹ by ext q; simp [div_eq_mul_inv]]
    exact ((hasFDerivAt_const yBar (lam, gam)).mul hinv).differentiableAt
  have hsum : HasFDerivAt (fun q : ℝ × ℝ ↦ circleLineDual α xBar yBar q.1 q.2)
      (_ : ℝ × ℝ →L[ℝ] ℝ) (lam, gam) :=
    (((hfst.mul (((hdtpX.hasFDerivAt.pow 2).add (hdtpY.hasFDerivAt.pow 2)).sub_const 1)).add
      (hsnd.mul (hdtpX.hasFDerivAt.sub_const α))).add
      (((hdtpX.hasFDerivAt.sub_const xBar).pow 2).const_mul (1 / 2 : ℝ))).add
      (((hdtpY.hasFDerivAt.sub_const yBar).pow 2).const_mul (1 / 2 : ℝ))
  rcases (fderiv_circleLinePreDual_primal_raw α xBar yBar (circleLineDtPX xBar lam gam)
    (circleLineDtPY yBar lam) lam gam).mp
    ((fderiv_circleLinePreDual_primal_eq_zero_iff α xBar yBar _ _ hlam gam).mpr ⟨rfl, rfl⟩)
    with ⟨hx0, hy0⟩
  exact hsum.congr_fderiv <| ContinuousLinearMap.ext fun ⟨dl, dg⟩ ↦ by
    simp only [add_apply, smul_apply, Pi.add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination fderiv ℝ (fun q ↦ circleLineDtPX xBar q.1 q.2) (lam, gam) (dl, dg) * hx0 +
      fderiv ℝ (fun q ↦ circleLineDtPY yBar q.1) (lam, gam) (dl, dg) * hy0

/-- Partial derivatives of `circleLineDual` wrt $\lambda$ and $\gamma$ for
$\lambda \neq -\frac{1}{2}$. -/
theorem hasDerivAt_circleLineDual_partials (α xBar yBar : ℝ) {lam : ℝ}
    (hlam : lam ≠ -(1 / 2 : ℝ)) (gam : ℝ) :
    HasDerivAt (fun l ↦ circleLineDual α xBar yBar l gam)
      (circleLineDtPX xBar lam gam ^ 2 + circleLineDtPY yBar lam ^ 2 - 1) lam ∧
    HasDerivAt (fun g ↦ circleLineDual α xBar yBar lam g)
      (circleLineDtPX xBar lam gam - α) gam := by
  have hfd := hasFDerivAt_circleLineDual α xBar yBar hlam gam
  exact ⟨((HasFDerivAt.comp (f := fun l : ℝ ↦ (id l, gam)) lam hfd
      ((hasFDerivAt_id lam).prodMk (hasFDerivAt_const gam lam))).hasDerivAt).congr_deriv (by simp),
    ((HasFDerivAt.comp (f := fun g : ℝ ↦ (lam, id g)) gam hfd
      ((hasFDerivAt_const lam gam).prodMk (hasFDerivAt_id gam))).hasDerivAt).congr_deriv (by simp)⟩

/-- For $\lambda \neq -\frac{1}{2}$, $(\lambda, \gamma)$ is a critical point of `circleLineDual`
iff the dual governing equations hold. -/
theorem fderiv_circleLineDual_eq_zero_iff (α xBar yBar : ℝ) {lam : ℝ}
    (hlam : lam ≠ -(1 / 2 : ℝ)) (gam : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ circleLineDual α xBar yBar q.1 q.2) (lam, gam) = 0 ↔
      (xBar - gam) ^ 2 / (2 * lam + 1) ^ 2 + yBar ^ 2 / (2 * lam + 1) ^ 2 = 1 ∧
        (xBar - gam) / (2 * lam + 1) = α := by
  rw [(hasFDerivAt_circleLineDual α xBar yBar hlam gam).fderiv]
  refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2⟩ ↦ ContinuousLinearMap.ext fun ⟨dl, dg⟩ ↦ ?_⟩
  · have h1 := ContinuousLinearMap.ext_iff.mp h0 (1, 0)
    have h2 := ContinuousLinearMap.ext_iff.mp h0 (0, 1)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, zero_apply, circleLineDtPX_apply,
      circleLineDtPY_apply, div_pow] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rw [show circleLineDtPX xBar lam gam ^ 2 + circleLineDtPY yBar lam ^ 2 - 1 = 0 by
      simp only [circleLineDtPX_apply, circleLineDtPY_apply, div_pow]; linarith,
      show circleLineDtPX xBar lam gam - α = 0 by simp only [circleLineDtPX_apply]; linarith]
    simp

/-- Necessary polynomial condition $(2\lambda + 1)^2 (1 - \alpha^2) - \bar{y}^2 = 0$ and solvency
bounds $|\alpha| \le 1$ and $(|\alpha| = 1 \to \bar{y} = 0)$ at any dual critical point with
$\lambda \neq -\frac{1}{2}$. -/
theorem circleLineDual_necessary_conditions {α xBar yBar lam gam : ℝ}
    (hlam : lam ≠ -(1 / 2 : ℝ))
    (hcrit : fderiv ℝ (fun q : ℝ × ℝ ↦ circleLineDual α xBar yBar q.1 q.2) (lam, gam) = 0) :
    (2 * lam + 1) ^ 2 * (1 - α ^ 2) - yBar ^ 2 = 0 ∧ |α| ≤ 1 ∧ (|α| = 1 → yBar = 0) := by
  have hden : 2 * lam + 1 ≠ 0 := fun h0 ↦ hlam (by linarith)
  rcases (fderiv_circleLineDual_eq_zero_iff α xBar yBar hlam gam).mp hcrit with ⟨hc1, hc2⟩
  have hpoly : (2 * lam + 1) ^ 2 * (1 - α ^ 2) - yBar ^ 2 = 0 := by
    rw [(div_eq_iff hden).mp hc2] at hc1
    have hden2 := pow_ne_zero 2 hden; field_simp [hden2] at hc1; linarith
  have h1a : 0 ≤ 1 - α ^ 2 :=
    nonneg_of_mul_nonneg_right (by linarith [sq_nonneg yBar]) (sq_pos_of_ne_zero hden)
  refine ⟨hpoly, abs_le_one_iff_mul_self_le_one.mpr (by nlinarith), fun habs1 ↦ ?_⟩
  exact pow_eq_zero_iff two_ne_zero |>.mp
    (by rw [show α ^ 2 = 1 by rw [← sq_abs, habs1, one_pow]] at hpoly; linarith)

/-- When $|\alpha| < 1$ and $\bar{y} \neq 0$, both dual critical-point roots satisfy
$\lambda \neq -\frac{1}{2}$. -/
theorem circleLineDual_roots_ne_neg_half {α yBar : ℝ} (hα : |α| < 1) (hy : yBar ≠ 0) :
    ((|yBar| / Real.sqrt (1 - α ^ 2) - 1) / 2) ≠ -(1 / 2 : ℝ) ∧
      ((-(|yBar| / Real.sqrt (1 - α ^ 2)) - 1) / 2) ≠ -(1 / 2 : ℝ) := by
  have hq : |yBar| / Real.sqrt (1 - α ^ 2) ≠ 0 :=
    div_ne_zero (abs_ne_zero.mpr hy) (Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hα])).ne'
  exact ⟨fun h ↦ hq (by linarith), fun h ↦ hq (by linarith)⟩

/-- Complete classification of non-degenerate dual critical points ($\lambda \neq -\frac{1}{2}$)
for $|\alpha| < 1$ and $\bar{y} \neq 0$. -/
theorem fderiv_circleLineDual_eq_zero_iff_of_abs_lt_one {α xBar yBar lam gam : ℝ}
    (hα : |α| < 1) (hy : yBar ≠ 0) :
    (lam ≠ -(1 / 2 : ℝ) ∧
      fderiv ℝ (fun q : ℝ × ℝ ↦ circleLineDual α xBar yBar q.1 q.2) (lam, gam) = 0) ↔
      (lam = (|yBar| / Real.sqrt (1 - α ^ 2) - 1) / 2 ∨
        lam = (-(|yBar| / Real.sqrt (1 - α ^ 2)) - 1) / 2) ∧
        gam = xBar - α * (2 * lam + 1) := by
  have h1a : 0 < 1 - α ^ 2 := by nlinarith [abs_lt.mp hα]
  refine ⟨?_, ?_⟩
  · rintro ⟨hlam, hcrit⟩
    have hden : 2 * lam + 1 ≠ 0 := fun h0 ↦ hlam (by linarith)
    rcases (fderiv_circleLineDual_eq_zero_iff α xBar yBar hlam gam).mp hcrit with ⟨hc1, hc2⟩
    have hx : xBar - gam = α * (2 * lam + 1) := (div_eq_iff hden).mp hc2
    have hsq : (2 * lam + 1) ^ 2 = (|yBar| / Real.sqrt (1 - α ^ 2)) ^ 2 := by
      rw [hx] at hc1; have hden2 := pow_ne_zero 2 hden
      rw [div_pow, sq_abs, Real.sq_sqrt h1a.le, eq_div_iff h1a.ne']
      field_simp [hden2] at hc1; linarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim
      (fun hp ↦ ⟨Or.inl (by linarith), by linarith⟩) (fun hn ↦ ⟨Or.inr (by linarith), by linarith⟩)
  · rintro ⟨hroot, hgam⟩
    have hlam : lam ≠ -(1 / 2 : ℝ) := hroot.elim
      (fun h1 ↦ h1 ▸ (circleLineDual_roots_ne_neg_half hα hy).1)
      (fun h2 ↦ h2 ▸ (circleLineDual_roots_ne_neg_half hα hy).2)
    refine ⟨hlam, (fderiv_circleLineDual_eq_zero_iff α xBar yBar hlam gam).mpr ?_⟩
    have hden : 2 * lam + 1 ≠ 0 := fun h0 ↦ hlam (by linarith)
    have hsq : (2 * lam + 1) ^ 2 = yBar ^ 2 / (1 - α ^ 2) := by
      rcases hroot with h1 | h2
      · rw [h1, show 2 * ((|yBar| / Real.sqrt (1 - α ^ 2) - 1) / 2) + 1 =
            |yBar| / Real.sqrt (1 - α ^ 2) by ring, div_pow, sq_abs, Real.sq_sqrt h1a.le]
      · rw [h2, show 2 * ((-(|yBar| / Real.sqrt (1 - α ^ 2)) - 1) / 2) + 1 =
            -(|yBar| / Real.sqrt (1 - α ^ 2)) by ring, neg_sq, div_pow, sq_abs, Real.sq_sqrt h1a.le]
    rw [show xBar - gam = α * (2 * lam + 1) by linarith]
    have hden2 := pow_ne_zero 2 hden; have hpoly := (eq_div_iff h1a.ne').mp hsq
    exact ⟨by field_simp [hden2]; linarith, mul_div_cancel_right₀ α hden⟩

/-- Substituting the two non-degenerate dual critical points for $|\alpha| < 1$ and $\bar{y} \neq 0$
into the DtP mapping recovers both primal solutions $(\alpha, \pm \sqrt{1 - \alpha^2})$. -/
theorem circleLineDtP_recovers_both_solutions {α xBar yBar : ℝ} (hα : |α| < 1) (hy : yBar ≠ 0) :
    let lam₁ := (|yBar| / Real.sqrt (1 - α ^ 2) - 1) / 2
    let gam₁ := xBar - α * (2 * lam₁ + 1)
    let lam₂ := (-(|yBar| / Real.sqrt (1 - α ^ 2)) - 1) / 2
    let gam₂ := xBar - α * (2 * lam₂ + 1)
    ({(circleLineDtPX xBar lam₁ gam₁, circleLineDtPY yBar lam₁),
      (circleLineDtPX xBar lam₂ gam₂, circleLineDtPY yBar lam₂)} : Set (ℝ × ℝ)) =
      {(α, Real.sqrt (1 - α ^ 2)), (α, -Real.sqrt (1 - α ^ 2))} := by
  intro lam₁ gam₁ lam₂ gam₂
  have hsqrt_ne : Real.sqrt (1 - α ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hα])).ne'
  have h2l₁ : 2 * lam₁ + 1 = |yBar| / Real.sqrt (1 - α ^ 2) := by dsimp [lam₁]; ring
  have h2l₂ : 2 * lam₂ + 1 = -(|yBar| / Real.sqrt (1 - α ^ 2)) := by dsimp [lam₂]; ring
  have hden₁ : 2 * lam₁ + 1 ≠ 0 := h2l₁ ▸ div_ne_zero (abs_ne_zero.mpr hy) hsqrt_ne
  have hden₂ : 2 * lam₂ + 1 ≠ 0 :=
    h2l₂ ▸ neg_ne_zero.mpr (div_ne_zero (abs_ne_zero.mpr hy) hsqrt_ne)
  rw [circleLineDtPX_apply, show xBar - gam₁ = α * (2 * lam₁ + 1) by dsimp [gam₁]; ring,
    mul_div_cancel_right₀ α hden₁, circleLineDtPX_apply,
    show xBar - gam₂ = α * (2 * lam₂ + 1) by dsimp [gam₂]; ring, mul_div_cancel_right₀ α hden₂,
    circleLineDtPY_apply, circleLineDtPY_apply, h2l₁, h2l₂]
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · rw [abs_of_neg hneg, show yBar / (-yBar / Real.sqrt (1 - α ^ 2)) = -Real.sqrt (1 - α ^ 2) by
      field_simp [hy, hsqrt_ne], show yBar / -(-yBar / Real.sqrt (1 - α ^ 2)) =
      Real.sqrt (1 - α ^ 2) by field_simp [hy, hsqrt_ne], Set.pair_comm]
  · rw [abs_of_pos hpos, show yBar / (yBar / Real.sqrt (1 - α ^ 2)) = Real.sqrt (1 - α ^ 2) by
      field_simp [hy, hsqrt_ne], show yBar / -(yBar / Real.sqrt (1 - α ^ 2)) =
      -Real.sqrt (1 - α ^ 2) by field_simp [hy, hsqrt_ne]]

/-- Classification of dual critical points for $|\alpha| = 1$, $\bar{y} = 0$, and
$\lambda \neq -\frac{1}{2}$, together with primal recovery of $(\alpha, 0)$. -/
theorem fderiv_circleLineDual_eq_zero_iff_of_abs_eq_one {α xBar lam gam : ℝ}
    (hα : |α| = 1) (hlam : lam ≠ -(1 / 2 : ℝ)) :
    (fderiv ℝ (fun q : ℝ × ℝ ↦ circleLineDual α xBar 0 q.1 q.2) (lam, gam) = 0 ↔
      gam = xBar - α * (2 * lam + 1)) ∧
    (circleLineDtPX xBar lam (xBar - α * (2 * lam + 1)), circleLineDtPY 0 lam) = (α, 0) := by
  have hden : 2 * lam + 1 ≠ 0 := fun h0 ↦ hlam (by linarith)
  refine ⟨?_, by ext <;> simp [circleLineDtPX_apply, circleLineDtPY_apply, hden]⟩
  rw [fderiv_circleLineDual_eq_zero_iff α xBar 0 hlam gam]
  refine ⟨fun ⟨_, hc2⟩ ↦ by have := (div_eq_iff hden).mp hc2; linarith, fun hgam ↦ ?_⟩
  rw [show xBar - gam = α * (2 * lam + 1) by linarith]
  have hden2 := pow_ne_zero 2 hden
  exact ⟨by field_simp [hden2]; rw [show α ^ 2 = 1 by rw [← sq_abs, hα, one_pow]]; ring,
    mul_div_cancel_right₀ α hden⟩

/-- At $\lambda = -\frac{1}{2}$, `(x, y) ↦ circleLinePreDual` admits a critical point iff
$\bar{y} = 0$ and $\gamma = \bar{x}$, in which case every $(x, y) \in \mathbb{R}^2$ is critical. -/
theorem circleLinePreDual_neg_half_critPt_iff (α xBar yBar gam : ℝ) :
    ((∃ x y, fderiv ℝ (fun p : ℝ × ℝ ↦
      circleLinePreDual α xBar yBar p.1 p.2 (-(1 / 2 : ℝ)) gam) (x, y) = 0) ↔
      yBar = 0 ∧ gam = xBar) ∧
    (yBar = 0 ∧ gam = xBar → ∀ x y,
      fderiv ℝ (fun p : ℝ × ℝ ↦
        circleLinePreDual α xBar yBar p.1 p.2 (-(1 / 2 : ℝ)) gam) (x, y) = 0) := by
  have hraw : ∀ x y,
      fderiv ℝ (fun p : ℝ × ℝ ↦ circleLinePreDual α xBar yBar p.1 p.2 (-(1 / 2 : ℝ)) gam) (x, y) =
        0 ↔ yBar = 0 ∧ gam = xBar := fun x y ↦ by
    rw [fderiv_circleLinePreDual_primal_raw]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hy0, hgx⟩ ↦ by rw [hy0, hgx]; exact ⟨by ring, by ring⟩⟩
  exact ⟨⟨fun ⟨x, y, h⟩ ↦ (hraw x y).mp h, fun h ↦ ⟨0, 0, (hraw 0 0).mpr h⟩⟩,
    fun h x y ↦ (hraw x y).mpr h⟩

/-- For $|\alpha| < 1$ and unshifted quadratic potential $(\bar{x}, \bar{y}) = (0, 0)$, no
non-degenerate dual critical point with $\lambda \neq -\frac{1}{2}$ exists. -/
theorem circleLineDual_no_critPt_origin {α lam gam : ℝ}
    (hα : |α| < 1) (hlam : lam ≠ -(1 / 2 : ℝ)) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ circleLineDual α 0 0 q.1 q.2) (lam, gam) ≠ 0 := fun hcrit ↦ by
  have hnec := (circleLineDual_necessary_conditions hlam hcrit).1
  have hpos : 0 < (2 * lam + 1) ^ 2 * (1 - α ^ 2) :=
    mul_pos (sq_pos_of_ne_zero fun h0 ↦ hlam (by linarith)) (by nlinarith [abs_lt.mp hα])
  linarith
end CircleLineBaseExample

/-! ### Appendix A.3: Pointwise Legendre–Fenchel conjugate realization -/

section LegendreFenchelRealization

/-- Abstract pre-dual Lagrangian density $\mathcal{L}_H(\mathcal{D}, U) = -\langle P(\mathcal{D}),
U \rangle + M(U, \mathcal{D})$. -/
def legendreLagrangian {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : D → E) (M : E → D → ℝ) (𝒟 : D) (U : E) : ℝ := -⟪P 𝒟, U⟫_ℝ + M U 𝒟
/-- Function-level unfolding of `legendreLagrangian`. -/
theorem legendreLagrangian_def {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : D → E) (M : E → D → ℝ) :
    legendreLagrangian P M = fun 𝒟 U ↦ -⟪P 𝒟, U⟫_ℝ + M U 𝒟 := by rfl
/-- Pointwise evaluation of `legendreLagrangian`. -/
@[simp, grind =] theorem legendreLagrangian_apply {E D : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : D → E) (M : E → D → ℝ) (𝒟 : D) (U : E) :
    legendreLagrangian P M 𝒟 U = -⟪P 𝒟, U⟫_ℝ + M U 𝒟 := by rfl

/-- When $M(U, \mathcal{D}) = f(U, \mathcal{D}) + H(U)$, primal stationarity of
`legendreLagrangian P M 𝒟` at `U` holds iff $\partial_U M(U, \mathcal{D}) = P(\mathcal{D})$. -/
theorem hasFDerivAt_legendreLagrangian_eq_zero_iff {E D : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : D → E} {f : E → D → ℝ} {H : E → ℝ} {gradF gradH : E} {𝒟 : D} {U : E}
    (hf : HasFDerivAt (fun u ↦ f u 𝒟) (innerSL ℝ gradF) U)
    (hH : HasFDerivAt H (innerSL ℝ gradH) U) :
    HasFDerivAt (legendreLagrangian P (fun u d ↦ f u d + H u) 𝒟) (0 : E →L[ℝ] ℝ) U ↔
      gradF + gradH = P 𝒟 := by
  have hfd : HasFDerivAt (legendreLagrangian P (fun u d ↦ f u d + H u) 𝒟)
      (-innerSL ℝ (P 𝒟) + (innerSL ℝ gradF + innerSL ℝ gradH)) U :=
    (innerSL ℝ (P 𝒟)).hasFDerivAt.neg.add (hf.add hH)
  refine ⟨fun h0 ↦ sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_),
    fun hsum ↦ hfd.congr_fderiv <| ContinuousLinearMap.ext fun v ↦ by
      simp [innerSL_apply_apply, ← inner_add_left, hsum]⟩
  have hv := ContinuousLinearMap.ext_iff.mp (hfd.unique h0) (gradF + gradH - P 𝒟)
  simp only [add_apply, neg_apply, innerSL_apply_apply, zero_apply] at hv
  rw [inner_sub_left, inner_add_left]; linarith

private lemma convex_subgradient_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : E → ℝ} {p u₀ : E} (hconv : ConvexOn ℝ Set.univ m)
    (hstat : HasFDerivAt m (innerSL ℝ p) u₀) (u : E) : m u₀ + ⟪p, u - u₀⟫_ℝ ≤ m u := by
  let g : ℝ → ℝ := fun t ↦ m (u₀ + t • (u - u₀))
  have hg_conv : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ by
    have hpt : u₀ + (a * s + b * t) • (u - u₀) =
        a • (u₀ + s • (u - u₀)) + b • (u₀ + t • (u - u₀)) := by
      calc u₀ + (a * s + b * t) • (u - u₀)
        _ = (a + b) • u₀ + (a • (s • (u - u₀)) + b • (t • (u - u₀))) := by
            rw [hab, one_smul, add_smul, mul_smul, mul_smul]
        _ = a • (u₀ + s • (u - u₀)) + b • (u₀ + t • (u - u₀)) := by
            rw [add_smul, smul_add, smul_add]; abel
    simp only [g, smul_eq_mul]; rw [hpt]; exact hconv.2 trivial trivial ha hb hab⟩
  have hstat0 : HasFDerivAt m (innerSL ℝ p) (u₀ + (0 : ℝ) • (u - u₀)) := by simpa using hstat
  have hg_deriv : HasDerivAt g ⟪p, u - u₀⟫_ℝ 0 :=
    ((hstat0.comp (0 : ℝ) (((hasFDerivAt_id (0 : ℝ)).smul_const (u - u₀)).const_add u₀)).hasDerivAt
      ).congr_deriv (by simp [innerSL_apply_apply])
  have hslope := hg_conv.deriv_le_slope (mem_univ 0) (mem_univ 1) zero_lt_one
    hg_deriv.differentiableAt
  rw [hg_deriv.deriv, slope_def_field, show g 0 = m u₀ by simp [g],
    show g 1 = m u by simp [g]] at hslope
  linarith

/-- Pointwise Legendre–Fenchel conjugate realization: if `U ↦ M U 𝒟` is convex on `E` and has
gradient `P 𝒟` at `U_H (P 𝒟) 𝒟`, then `TauCeti.fenchelConjugate (innerₗ E)` evaluates to
`⟪P 𝒟, U_H (P 𝒟) 𝒟⟫_ℝ - M (U_H (P 𝒟) 𝒟) 𝒟` and `legendreLagrangian` at `U_H (P 𝒟) 𝒟` equals
`-M*(P(𝒟), 𝒟)` while globally minimizing `U ↦ legendreLagrangian P M 𝒟 U`. -/
theorem fenchelConjugate_and_legendreLagrangian_eq {E D : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : D → E) (M : E → D → ℝ) (U_H : E → D → E) (𝒟 : D)
    (hconv : ConvexOn ℝ Set.univ (fun U ↦ M U 𝒟))
    (hstat : HasFDerivAt (fun U ↦ M U 𝒟) (innerSL ℝ (P 𝒟)) (U_H (P 𝒟) 𝒟)) :
    TauCeti.fenchelConjugate (innerₗ E) (fun U ↦ (M U 𝒟 : EReal)) (P 𝒟) =
      ((⟪P 𝒟, U_H (P 𝒟) 𝒟⟫_ℝ - M (U_H (P 𝒟) 𝒟) 𝒟 : ℝ) : EReal) ∧
    legendreLagrangian P M 𝒟 (U_H (P 𝒟) 𝒟) =
      -(⟪P 𝒟, U_H (P 𝒟) 𝒟⟫_ℝ - M (U_H (P 𝒟) 𝒟) 𝒟) ∧
    (legendreLagrangian P M 𝒟 (U_H (P 𝒟) 𝒟) : EReal) =
      -TauCeti.fenchelConjugate (innerₗ E) (fun U ↦ (M U 𝒟 : EReal)) (P 𝒟) ∧
    ∀ U, legendreLagrangian P M 𝒟 (U_H (P 𝒟) 𝒟) ≤ legendreLagrangian P M 𝒟 U := by
  set u₀ := U_H (P 𝒟) 𝒟
  have hsub : P 𝒟 ∈ TauCeti.subdifferential (innerₗ E) (fun U ↦ (M U 𝒟 : EReal)) u₀ := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro u; rw [innerₗ_apply_apply, real_inner_comm]
    exact convex_subgradient_ineq hconv hstat u
  have hconj : TauCeti.fenchelConjugate (innerₗ E) (fun U ↦ (M U 𝒟 : EReal)) (P 𝒟) =
      ((⟪P 𝒟, u₀⟫_ℝ - M u₀ 𝒟 : ℝ) : EReal) := by
    rw [TauCeti.fenchelConjugate_eq_of_mem_subdifferential (B := innerₗ E) hsub,
      innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub]
  have hlag : legendreLagrangian P M 𝒟 u₀ = -(⟪P 𝒟, u₀⟫_ℝ - M u₀ 𝒟) := by
    rw [legendreLagrangian_apply]; ring
  refine ⟨hconj, hlag, by rw [hlag, hconj, EReal.coe_neg], fun U ↦ ?_⟩
  have hineq := convex_subgradient_ineq hconv hstat U
  rw [inner_sub_right] at hineq; simp only [legendreLagrangian_apply]; linarith
end LegendreFenchelRealization

end Papers.arxiv_2310_03201
