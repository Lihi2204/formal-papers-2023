module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, "Groupoid morphisms as an
   algebraic structure for nonautonomous dynamics", arXiv:2306.17655,
   https://arxiv.org/abs/2306.17655. Original paper copyright (c) 2023 the author, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Normed.Ring.Units
public import Papers.arxiv_2306_17655.GroupoidCotranslation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Differentiable Cotranslations on Banach Spaces

Differential calculus for additive-domain cotranslations `Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ` on a Banach
space `X` over `𝕜` (`ℝ` or `ℂ`), and equivalence with evolution operators of linear nonautonomous
differential equations `dx/dt = A(t) x(t)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_17655`:
* **Partial derivatives & carriers**: `partial1`, `partial2`, `cotranslationCLM`,
  `cotranslationEquiv`, `continuous_uncurry_iff_cotranslationCLM`.
* **Inversion differentiability**: `hasDerivAt_cotranslationInv_fst`, `partial1_cotranslationInv`,
  `hasDerivAt_cotranslationInv_fst_forall`, `hasDerivAt_cotranslationInv_snd`,
  `partial2_cotranslationInv`, `hasDerivAt_cotranslationInv_snd_forall`.
* **Propagation & cross-variable derivatives**: `hasDerivAt_fst_of_differentiableAt_zero`,
  `hasDerivAt_fst_of_continuous_differentiableAt_zero`, `partial1_eq_of_differentiableAt_zero`,
  `hasDerivAt_snd_of_differentiableAt_zero`, `partial2_eq_of_differentiableAt_zero`,
  `hasDerivAt_fst_of_differentiable_snd`, `hasDerivAt_fst_of_continuous_differentiable_snd`,
  `partial1_eq_of_differentiable_snd`, `tfae_differentiable_snd`, `tfae_differentiable_fst`,
  `differentiable_fst_of_differentiableAt_snd_zero`, `differentiable_tfae_of_isAddCotranslation`.
* **Two-variable Fréchet differentiability**:
  `hasStrictFDerivAt_uncurry_of_continuous_partial2`,
  `differentiable_uncurry_of_continuous_partial2`,
  `continuous_partial2_of_continuous_at_zero`,
  `differentiable_uncurry_of_continuous_partial2_at_zero`.
* **ODEs & evolution operators**: `IsODESolution`, `infinitesimalGenerator`,
  `IsEvolutionOperator`, `IsAssociatedEvolutionOperator`, `evolutionOfCotranslation`,
  `cotranslation_evolution_props`, `isAssociatedEvolutionOperator_of_cotranslation`,
  `cotranslationOfEvolution`, `exists_associatedEvolutionOperator_iff_isInfinitesimalGenerator`.

## Source correspondence

Corresponds to Section 4 of `main.tex`:
* Notation 4.1 (`lines 542–552`): `partial1`, `partial2`.
* Lemmas 4.2 (, `554–566`) & 4.3 (, `570–573`):
  `hasDerivAt_cotranslationInv_fst*`, `hasDerivAt_cotranslationInv_snd*`.
* Lemmas 4.4 (`576–598`) & 4.5 (, `604–621`):
  `hasDerivAt_fst_of_differentiableAt_zero`,
  `hasDerivAt_fst_of_continuous_differentiableAt_zero`, `hasDerivAt_snd_of_differentiableAt_zero`.
* Lemma 4.6 (, `627–647`) & Corollary 4.7 (`651–664`):
  `hasDerivAt_fst_of_differentiable_snd`, `hasDerivAt_fst_of_continuous_differentiable_snd`,
  `differentiable_tfae_of_isAddCotranslation`.
* Lemma 4.8 (`668–684`) & Remark 4.9 (`686–688`):
  `differentiable_uncurry_of_continuous_partial2`,
  `differentiable_uncurry_of_continuous_partial2_at_zero`.
* Defs 4.10 (`694–698`), 4.12 (`756–769`), 4.13 (`775–778`), Prop 4.11 (, `715–752`),
  and Thm 4.14 (, `782–795`): `IsODESolution`, `IsEvolutionOperator`,
  `IsAssociatedEvolutionOperator`, `infinitesimalGenerator`, `cotranslation_evolution_props`,
  `exists_associatedEvolutionOperator_iff_isInfinitesimalGenerator`.

## Formalization Notes

* Minor typographical notes in `main.tex` (`arXiv:2306.17655`):
  - On lines 675 and 716 (Lemma 4.8 proof and Proposition 4.11 ), $t \in \mathbb{R}$
    and $r \in \mathbb{R}$ appear in place of $t \in \mathbb{K}$ and $r \in \mathbb{K}$; formalized
    for general `[RCLike 𝕜]`.
  - In Lemmas 4.2–4.6 and Corollary 4.7, differentiability at a point already supplies local
    continuity in that variable, so global joint continuity of `Z` is not needed; both the sharp
    statements and the versions assuming continuity are provided.
  - Under the operator-norm topology on `X →L[𝕜] X`, `partial2 (cotranslationCLM Z) t 0` is
    automatically a bounded linear operator `X →L[𝕜] X`.
-/

@[expose] public section

namespace Papers.arxiv_2306_17655

open Filter Function Topology
open scoped NNReal

/-! ### 1. Partial Derivatives and Banach-Space Cotranslation Carriers -/
section PartialDerivatives
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- First-coordinate partial derivative `∂₁ φ(r, t) = d/du|_{u=r} φ(u, t)`. -/
noncomputable def partial1 (φ : 𝕜 → 𝕜 → E) (r t : 𝕜) : E := deriv (fun u ↦ φ u t) r
/-- Definitional equality for `partial1`. -/
lemma partial1_def (φ : 𝕜 → 𝕜 → E) (r t : 𝕜) :
    partial1 φ r t = deriv (fun u ↦ φ u t) r := rfl
/-- Bridge from `HasDerivAt (fun u ↦ φ u t) D r` to `partial1 φ r t = D`. -/
lemma partial1_eq_of_hasDerivAt {φ : 𝕜 → 𝕜 → E} {r t : 𝕜} {D : E}
    (h : HasDerivAt (fun u ↦ φ u t) D r) : partial1 φ r t = D := h.deriv
/-- Second-coordinate partial derivative `∂₂ φ(r, t) = d/dv|_{v=t} φ(r, v)`. -/
noncomputable def partial2 (φ : 𝕜 → 𝕜 → E) (r t : 𝕜) : E := deriv (fun v ↦ φ r v) t
/-- Definitional equality for `partial2`. -/
lemma partial2_def (φ : 𝕜 → 𝕜 → E) (r t : 𝕜) :
    partial2 φ r t = deriv (fun v ↦ φ r v) t := rfl
/-- Bridge from `HasDerivAt (fun v ↦ φ r v) D t` to `partial2 φ r t = D`. -/
lemma partial2_eq_of_hasDerivAt {φ : 𝕜 → 𝕜 → E} {r t : 𝕜} {D : E}
    (h : HasDerivAt (fun v ↦ φ r v) D t) : partial2 φ r t = D := h.deriv
end PartialDerivatives

section Carriers
variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
/-- Underlying continuous linear endomorphism `(Z r t : X →L[𝕜] X)` of a unit-valued
cotranslation `Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ`. -/
def cotranslationCLM (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (r t : 𝕜) : X →L[𝕜] X :=
  ((Z r t : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)
/-- Definitional equality for `cotranslationCLM`. -/
lemma cotranslationCLM_def (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (r t : 𝕜) :
    cotranslationCLM Z r t = ((Z r t : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) := rfl
/-- Evaluation lemma for `cotranslationCLM`. -/
@[simp, grind =] lemma cotranslationCLM_apply (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (r t : 𝕜) :
    cotranslationCLM Z r t = (Z r t : X →L[𝕜] X) := rfl
/-- Continuous linear equivalence `X ≃L[𝕜] X` associated to `(Z r t : (X →L[𝕜] X)ˣ)` via
`ContinuousLinearEquiv.ofUnit`. -/
def cotranslationEquiv (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (r t : 𝕜) : X ≃L[𝕜] X :=
  ContinuousLinearEquiv.ofUnit (Z r t)
/-- Definitional equality for `cotranslationEquiv`. -/
lemma cotranslationEquiv_def (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (r t : 𝕜) :
    cotranslationEquiv Z r t = ContinuousLinearEquiv.ofUnit (Z r t) := rfl
/-- Underlying continuous linear map of `cotranslationEquiv`. -/
@[simp, grind =] lemma coe_cotranslationEquiv (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (r t : 𝕜) :
    (cotranslationEquiv Z r t : X →L[𝕜] X) = (Z r t : X →L[𝕜] X) := rfl
/-- Underlying continuous linear map of `(cotranslationEquiv Z r t).symm`. -/
@[simp, grind =] lemma coe_cotranslationEquiv_symm (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (r t : 𝕜) :
    ((cotranslationEquiv Z r t).symm : X →L[𝕜] X) = (((Z r t)⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) :=
  rfl
end Carriers

section CotranslationCLMAlgebra
variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
private lemma clm_addCotranslation_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z) (r : 𝕜) : (Z r 0 : X →L[𝕜] X) = 1 := by
  rw [hZ.apply_zero r, Units.val_one]
private lemma clm_addCotranslation_inv {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z) (r t : 𝕜) :
    ((cotranslationInv Z r t : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) = (Z (t + r) (-t) : X →L[𝕜] X) := by
  rw [cotranslationInv_apply, hZ.inv_eq r t]
private lemma clm_addCotranslation_mul {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z) (r s t : 𝕜) :
    (Z r (t + s) : X →L[𝕜] X) = (Z (s + r) t : X →L[𝕜] X) * (Z r s : X →L[𝕜] X) := by
  rw [hZ r s t, Units.val_mul]
private lemma clm_addCotranslation_shift_fst {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z) (r h t : 𝕜) :
    (Z (r + h) t : X →L[𝕜] X) =
      (Z h (t + r) : X →L[𝕜] X) * ((cotranslationInv Z h r : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) := by
  have heq := congrArg (fun u : (X →L[𝕜] X)ˣ ↦ ((u * (Z h r)⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))
    (hZ h r t)
  simpa [mul_assoc, add_comm r h, cotranslationInv_apply] using heq.symm
private lemma clm_addCotranslation_shift_snd {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z) (r t h : 𝕜) :
    (Z (r + h) t : X →L[𝕜] X) =
      (Z r (t + h) : X →L[𝕜] X) * ((cotranslationInv Z r h : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) := by
  have heq := congrArg (fun u : (X →L[𝕜] X)ˣ ↦ ((u * (Z r h)⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))
    (hZ r h t)
  simpa [mul_assoc, add_comm h r, cotranslationInv_apply] using heq.symm
end CotranslationCLMAlgebra

section CarrierTopology
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
/-- Continuity of `Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ` in the unit-group topology is equivalent to
operator-norm continuity of `cotranslationCLM Z`, via `Units.isOpenEmbedding_val`. -/
theorem continuous_uncurry_iff_cotranslationCLM (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) :
    Continuous (Function.uncurry Z) ↔ Continuous (Function.uncurry (cotranslationCLM Z)) :=
  (Units.isOpenEmbedding_val (R := X →L[𝕜] X)).isInducing.continuous_iff
end CarrierTopology

/-! ### 2. Differentiability of Inversion (Lemmas 4.2 and 4.3) -/
section InversionDeriv
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
/-- Pointwise first-variable derivative of `cotranslationInv` (Lemma 4.2, ):
if `r ↦ (Z r t : X →L[𝕜] X)` is differentiable at `r₀`, then `r ↦ (cotranslationInv Z r t :
X →L[𝕜] X)` is differentiable at `r₀` with derivative
`-((cotranslationInv Z r₀ t : X →L[𝕜] X) * partial1 (cotranslationCLM Z) r₀ t *
  (cotranslationInv Z r₀ t : X →L[𝕜] X))`. -/
theorem hasDerivAt_cotranslationInv_fst {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ} {r₀ t : 𝕜}
    (hdiff : DifferentiableAt 𝕜 (fun r ↦ (Z r t : X →L[𝕜] X)) r₀) :
    HasDerivAt (fun r ↦ ((cotranslationInv Z r t : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))
      (-(((cotranslationInv Z r₀ t : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) *
        partial1 (cotranslationCLM Z) r₀ t *
        ((cotranslationInv Z r₀ t : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))) r₀ := by
  have hinv_eq : (fun r ↦ ((cotranslationInv Z r t : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) =
      fun r ↦ Ring.inverse (Z r t : X →L[𝕜] X) :=
    funext fun r ↦ by rw [cotranslationInv_apply, Ring.inverse_unit]
  rw [hinv_eq]
  have hf := (hasFDerivAt_ringInverse (𝕜 := 𝕜) (Z r₀ t)).comp_hasDerivAt r₀ hdiff.hasDerivAt
  simpa [Function.comp_def, partial1_def, cotranslationCLM_apply, cotranslationInv_apply,
    ContinuousLinearMap.mulLeftRight_apply] using hf
/-- Formula for `partial1 (cotranslationCLM (cotranslationInv Z)) r₀ t` (Lemma 4.2). -/
theorem partial1_cotranslationInv {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ} {r₀ t : 𝕜}
    (hdiff : DifferentiableAt 𝕜 (fun r ↦ (Z r t : X →L[𝕜] X)) r₀) :
    partial1 (cotranslationCLM (cotranslationInv Z)) r₀ t =
      -(((cotranslationInv Z r₀ t : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) *
        partial1 (cotranslationCLM Z) r₀ t *
        ((cotranslationInv Z r₀ t : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) :=
  partial1_eq_of_hasDerivAt (hasDerivAt_cotranslationInv_fst hdiff)
/-- Universal `∀ t` formulation of Lemma 4.2. -/
theorem hasDerivAt_cotranslationInv_fst_forall {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ} {r₀ : 𝕜}
    (hdiff : ∀ t : 𝕜, DifferentiableAt 𝕜 (fun r ↦ (Z r t : X →L[𝕜] X)) r₀) (t : 𝕜) :
    HasDerivAt (fun r ↦ ((cotranslationInv Z r t : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))
      (-(((cotranslationInv Z r₀ t : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) *
        partial1 (cotranslationCLM Z) r₀ t *
        ((cotranslationInv Z r₀ t : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))) r₀ :=
  hasDerivAt_cotranslationInv_fst (hdiff t)
/-- Pointwise second-variable derivative of `cotranslationInv` (Lemma 4.3, ):
if `t ↦ (Z r t : X →L[𝕜] X)` is differentiable at `t₀`, then `t ↦ (cotranslationInv Z r t :
X →L[𝕜] X)` is differentiable at `t₀` with derivative
`-((cotranslationInv Z r t₀ : X →L[𝕜] X) * partial2 (cotranslationCLM Z) r t₀ *
  (cotranslationInv Z r t₀ : X →L[𝕜] X))`. -/
theorem hasDerivAt_cotranslationInv_snd {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ} {r t₀ : 𝕜}
    (hdiff : DifferentiableAt 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X)) t₀) :
    HasDerivAt (fun t ↦ ((cotranslationInv Z r t : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))
      (-(((cotranslationInv Z r t₀ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) *
        partial2 (cotranslationCLM Z) r t₀ *
        ((cotranslationInv Z r t₀ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))) t₀ :=
  hasDerivAt_cotranslationInv_fst (Z := fun u v ↦ Z v u) (r₀ := t₀) (t := r) hdiff
/-- Formula for `partial2 (cotranslationCLM (cotranslationInv Z)) r t₀` (Lemma 4.3). -/
theorem partial2_cotranslationInv {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ} {r t₀ : 𝕜}
    (hdiff : DifferentiableAt 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X)) t₀) :
    partial2 (cotranslationCLM (cotranslationInv Z)) r t₀ =
      -(((cotranslationInv Z r t₀ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) *
        partial2 (cotranslationCLM Z) r t₀ *
        ((cotranslationInv Z r t₀ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) :=
  partial2_eq_of_hasDerivAt (hasDerivAt_cotranslationInv_snd hdiff)
/-- Universal `∀ r` formulation of Lemma 4.3. -/
theorem hasDerivAt_cotranslationInv_snd_forall {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ} {t₀ : 𝕜}
    (hdiff : ∀ r : 𝕜, DifferentiableAt 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X)) t₀) (r : 𝕜) :
    HasDerivAt (fun t ↦ ((cotranslationInv Z r t : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))
      (-(((cotranslationInv Z r t₀ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) *
        partial2 (cotranslationCLM Z) r t₀ *
        ((cotranslationInv Z r t₀ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))) t₀ :=
  hasDerivAt_cotranslationInv_snd (hdiff r)

end InversionDeriv

/-! ### 3. Propagation of Differentiability from `0` (Lemmas 4.4 and 4.5) -/
section PropagationFromZero
section AlgebraHelper
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
private lemma clm_shift_fst_deriv_algebra {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z) (r t : 𝕜) :
    partial1 (cotranslationCLM Z) 0 (t + r) *
        ((cotranslationInv Z 0 r : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) +
      (Z 0 (t + r) : X →L[𝕜] X) *
        (-(((cotranslationInv Z 0 r : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) *
          partial1 (cotranslationCLM Z) 0 r *
          ((cotranslationInv Z 0 r : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))) =
      partial1 (cotranslationCLM Z) 0 (t + r) * (Z r (-r) : X →L[𝕜] X) -
        (Z r t : X →L[𝕜] X) * partial1 (cotranslationCLM Z) 0 r * (Z r (-r) : X →L[𝕜] X) := by
  have hinv0r : ((cotranslationInv Z 0 r : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) =
      (Z r (-r) : X →L[𝕜] X) := by
    rw [clm_addCotranslation_inv hZ 0 r, add_zero]
  have hZrt : (Z 0 (t + r) : X →L[𝕜] X) * (Z r (-r) : X →L[𝕜] X) = (Z r t : X →L[𝕜] X) := by
    have h0 := clm_addCotranslation_shift_fst hZ r 0 t
    rw [add_zero, hinv0r] at h0
    exact h0.symm
  rw [hinv0r, mul_neg, ← sub_eq_add_neg, ← mul_assoc, ← mul_assoc, hZrt]
end AlgebraHelper

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
/-- Propagation of first-variable differentiability from `0` (Lemma 4.4, sharp form):
differentiability of `r ↦ (Z r t : X →L[𝕜] X)` at `0` for all `t` implies differentiability
everywhere (note that continuity in the first variable at `0` already suffices and follows
automatically from `h0`). -/
theorem hasDerivAt_fst_of_differentiableAt_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (h0 : ∀ t : 𝕜, DifferentiableAt 𝕜 (fun r ↦ (Z r t : X →L[𝕜] X)) 0) (t r : 𝕜) :
    HasDerivAt (fun u ↦ (Z u t : X →L[𝕜] X))
      (partial1 (cotranslationCLM Z) 0 (t + r) * (Z r (-r) : X →L[𝕜] X) -
        (Z r t : X →L[𝕜] X) * partial1 (cotranslationCLM Z) 0 r * (Z r (-r) : X →L[𝕜] X)) r := by
  have h1 : HasDerivAt (fun h ↦ (Z h (t + r) : X →L[𝕜] X))
      (partial1 (cotranslationCLM Z) 0 (t + r)) 0 := (h0 (t + r)).hasDerivAt
  have hmul := (h1.mul (hasDerivAt_cotranslationInv_fst (h0 r))).congr_deriv
    (clm_shift_fst_deriv_algebra hZ r t)
  have hcomp : HasDerivAt (fun u ↦ (Z (u - r) (t + r) : X →L[𝕜] X) *
      ((cotranslationInv Z (u - r) r : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))
      (partial1 (cotranslationCLM Z) 0 (t + r) * (Z r (-r) : X →L[𝕜] X) -
        (Z r t : X →L[𝕜] X) * partial1 (cotranslationCLM Z) 0 r * (Z r (-r) : X →L[𝕜] X)) r := by
    simpa [Function.comp_def, one_smul] using
      hmul.scomp_of_eq r ((hasDerivAt_id r).sub_const r) (sub_self r).symm
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  have hsh := clm_addCotranslation_shift_fst hZ r (u - r) t
  rwa [add_sub_cancel] at hsh
/-- Explicit slope-limit proof of Lemma 4.4 assuming joint continuity `hZ_cont` as in the source,
showing how continuity of `h ↦ cotranslationInv Z h r` at `0` combines with the difference-quotient
decomposition. -/
theorem hasDerivAt_fst_of_continuous_differentiableAt_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (hZ_cont : Continuous (Function.uncurry (cotranslationCLM Z)))
    (h0 : ∀ t : 𝕜, DifferentiableAt 𝕜 (fun r ↦ (Z r t : X →L[𝕜] X)) 0) (t r : 𝕜) :
    HasDerivAt (fun u ↦ (Z u t : X →L[𝕜] X))
      (partial1 (cotranslationCLM Z) 0 (t + r) * (Z r (-r) : X →L[𝕜] X) -
        (Z r t : X →L[𝕜] X) * partial1 (cotranslationCLM Z) 0 r * (Z r (-r) : X →L[𝕜] X)) r := by
  have hc0 : ContinuousAt (fun h ↦ (Z h r : X →L[𝕜] X)) 0 :=
    (hZ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hcont_inv : ContinuousAt (fun h ↦ ((cotranslationInv Z h r : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))
      0 := by
    have heq : (fun h ↦ ((cotranslationInv Z h r : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) =
        fun h ↦ Ring.inverse (Z h r : X →L[𝕜] X) :=
      funext fun h ↦ by rw [cotranslationInv_apply, Ring.inverse_unit]
    rw [heq]
    exact (NormedRing.inverse_continuousAt (Z 0 r)).comp
      (f := fun h ↦ (Z h r : X →L[𝕜] X)) hc0
  have hs1 := hasDerivAt_iff_tendsto_slope.mp (h0 (t + r)).hasDerivAt
  have hs2 := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_cotranslationInv_fst (h0 r))
  have hprod : Tendsto (fun h ↦ slope (fun h ↦ (Z h (t + r) : X →L[𝕜] X)) 0 h *
      ((cotranslationInv Z h r : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) + (Z 0 (t + r) : X →L[𝕜] X) *
      slope (fun h ↦ ((cotranslationInv Z h r : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) 0 h) (𝓝[≠] 0)
      (𝓝 (partial1 (cotranslationCLM Z) 0 (t + r) * (Z r (-r) : X →L[𝕜] X) -
        (Z r t : X →L[𝕜] X) * partial1 (cotranslationCLM Z) 0 r * (Z r (-r) : X →L[𝕜] X))) := by
    rw [← clm_shift_fst_deriv_algebra hZ r t]
    exact (hs1.mul hcont_inv.continuousWithinAt).add (tendsto_const_nhds.mul hs2)
  have hslope_eq : slope (fun h ↦ (Z (r + h) t : X →L[𝕜] X)) 0 = fun h ↦
      slope (fun h ↦ (Z h (t + r) : X →L[𝕜] X)) 0 h *
        ((cotranslationInv Z h r : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) + (Z 0 (t + r) : X →L[𝕜] X) *
      slope (fun h ↦ ((cotranslationInv Z h r : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) 0 h := by
    funext h
    simp only [slope_def_module, sub_zero]
    rw [clm_addCotranslation_shift_fst hZ r h t, clm_addCotranslation_shift_fst hZ r 0 t,
      smul_mul_assoc, mul_smul_comm, ← smul_add]
    congr 1; rw [sub_mul, mul_sub, sub_add_sub_cancel]
  have hd0 : HasDerivAt (fun h ↦ (Z (r + h) t : X →L[𝕜] X))
      (partial1 (cotranslationCLM Z) 0 (t + r) * (Z r (-r) : X →L[𝕜] X) -
        (Z r t : X →L[𝕜] X) * partial1 (cotranslationCLM Z) 0 r * (Z r (-r) : X →L[𝕜] X)) 0 :=
    hasDerivAt_iff_tendsto_slope.mpr (hslope_eq ▸ hprod)
  simpa [Function.comp_def, add_sub_cancel, one_smul] using
    hd0.scomp_of_eq r ((hasDerivAt_id r).sub_const r) (sub_self r).symm
/-- Explicit formula for `partial1 (cotranslationCLM Z) r t` from Lemma 4.4. -/
theorem partial1_eq_of_differentiableAt_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (h0 : ∀ t : 𝕜, DifferentiableAt 𝕜 (fun r ↦ (Z r t : X →L[𝕜] X)) 0) (r t : 𝕜) :
    partial1 (cotranslationCLM Z) r t =
      partial1 (cotranslationCLM Z) 0 (t + r) * (Z r (-r) : X →L[𝕜] X) -
        (Z r t : X →L[𝕜] X) * partial1 (cotranslationCLM Z) 0 r * (Z r (-r) : X →L[𝕜] X) :=
  partial1_eq_of_hasDerivAt (hasDerivAt_fst_of_differentiableAt_zero hZ h0 t r)

end PropagationFromZero

section SndProp
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
/-- Propagation of second-variable differentiability from `0` (Lemma 4.5, ):
if `IsAddCotranslation Z` and `t ↦ (Z r t : X →L[𝕜] X)` is differentiable at `0` for all `r`,
then for every `r, t` we have `HasDerivAt (fun v ↦ (Z r v : X →L[𝕜] X))
(partial2 (cotranslationCLM Z) (r + t) 0 * (Z r t : X →L[𝕜] X)) t`. -/
theorem hasDerivAt_snd_of_differentiableAt_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (h0 : ∀ r : 𝕜, DifferentiableAt 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X)) 0) (r t : 𝕜) :
    HasDerivAt (fun v ↦ (Z r v : X →L[𝕜] X))
      (partial2 (cotranslationCLM Z) (r + t) 0 * (Z r t : X →L[𝕜] X)) t := by
  have hd0 : HasDerivAt (fun h ↦ (Z (r + t) h : X →L[𝕜] X) * (Z r t : X →L[𝕜] X))
      (partial2 (cotranslationCLM Z) (r + t) 0 * (Z r t : X →L[𝕜] X)) 0 :=
    (h0 (r + t)).hasDerivAt.mul_const (Z r t : X →L[𝕜] X)
  have hcomp : HasDerivAt (fun v ↦ (Z (r + t) (v - t) : X →L[𝕜] X) * (Z r t : X →L[𝕜] X))
      (partial2 (cotranslationCLM Z) (r + t) 0 * (Z r t : X →L[𝕜] X)) t := by
    simpa [Function.comp_def, one_smul] using
      hd0.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
  have hmul := clm_addCotranslation_mul hZ r t (v - t)
  rwa [sub_add_cancel, add_comm t r] at hmul
/-- Explicit formula `∂₂ Z(r, t) = ∂₂ Z(r + t, 0) Z(r, t)` (Lemma 4.5, ). -/
theorem partial2_eq_of_differentiableAt_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (h0 : ∀ r : 𝕜, DifferentiableAt 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X)) 0) (r t : 𝕜) :
    partial2 (cotranslationCLM Z) r t =
      partial2 (cotranslationCLM Z) (r + t) 0 * (Z r t : X →L[𝕜] X) :=
  partial2_eq_of_hasDerivAt (hasDerivAt_snd_of_differentiableAt_zero hZ h0 r t)

end SndProp

/-! ### 4. Cross-Variable Differentiability and Equivalence Summary (Lemma 4.6, Corollary 4.7) -/
section CrossVariable
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
/-- Cross-variable differentiability (Lemma 4.6, , sharp form without extra
continuity hypothesis): second-variable differentiability implies first-variable differentiability
with `∂₁ Z(r, t) = ∂₂ Z(r, t) - Z(r, t) ∂₂ Z(r, 0)`. -/
theorem hasDerivAt_fst_of_differentiable_snd {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (hdiff : ∀ r : 𝕜, Differentiable 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X))) (t r : 𝕜) :
    HasDerivAt (fun u ↦ (Z u t : X →L[𝕜] X))
      (partial2 (cotranslationCLM Z) r t -
        (Z r t : X →L[𝕜] X) * partial2 (cotranslationCLM Z) r 0) r := by
  have h1 := ((hdiff r t).hasDerivAt).scomp_of_eq 0 ((hasDerivAt_id 0).const_add t)
    (add_zero t).symm
  have h1' : HasDerivAt (fun h ↦ (Z r (t + h) : X →L[𝕜] X))
      (partial2 (cotranslationCLM Z) r t) 0 := by
    convert h1 using 1
    · rfl
    · simp [partial2_def]
  have h2_simp : HasDerivAt (fun h ↦ ((cotranslationInv Z r h : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))
      (-partial2 (cotranslationCLM Z) r 0) 0 := by
    simpa [cotranslationInv_apply, hZ.apply_zero r] using
      hasDerivAt_cotranslationInv_snd (hdiff r 0)
  have hmul := (h1'.mul h2_simp).congr_deriv (by
    rw [add_zero, cotranslationInv_apply, hZ.apply_zero r, inv_one, Units.val_one, mul_one,
      mul_neg, ← sub_eq_add_neg])
  have hcomp : HasDerivAt (fun u ↦ (Z r (t + (u - r)) : X →L[𝕜] X) *
      ((cotranslationInv Z r (u - r) : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))
      (partial2 (cotranslationCLM Z) r t -
        (Z r t : X →L[𝕜] X) * partial2 (cotranslationCLM Z) r 0) r := by
    simpa [Function.comp_def, one_smul] using
      hmul.scomp_of_eq r ((hasDerivAt_id r).sub_const r) (sub_self r).symm
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  have hsh := clm_addCotranslation_shift_snd hZ r t (u - r)
  rwa [add_sub_cancel] at hsh
/-- Source-statement formulation of Lemma 4.6 assuming joint continuity of `Z`,
proved directly from the source's rearranged difference-quotient identity. -/
theorem hasDerivAt_fst_of_continuous_differentiable_snd {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (hZ_cont : Continuous (Function.uncurry (cotranslationCLM Z)))
    (hdiff : ∀ r : 𝕜, Differentiable 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X))) (t r : 𝕜) :
    HasDerivAt (fun u ↦ (Z u t : X →L[𝕜] X))
      (partial2 (cotranslationCLM Z) r t -
        (Z r t : X →L[𝕜] X) * partial2 (cotranslationCLM Z) r 0) r := by
  have hc0 : ContinuousAt (fun h ↦ (Z r h : X →L[𝕜] X)) 0 :=
    (hZ_cont.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hcont_inv : ContinuousAt (fun h ↦ ((cotranslationInv Z r h : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))
      0 := by
    have heq : (fun h ↦ ((cotranslationInv Z r h : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) =
        fun h ↦ Ring.inverse (Z r h : X →L[𝕜] X) :=
      funext fun h ↦ by rw [cotranslationInv_apply, Ring.inverse_unit]
    rw [heq]
    exact (NormedRing.inverse_continuousAt (Z r 0)).comp
      (f := fun h ↦ (Z r h : X →L[𝕜] X)) hc0
  have hs1 : Tendsto (slope (fun h ↦ (Z r (t + h) : X →L[𝕜] X)) 0) (𝓝[≠] 0)
      (𝓝 (partial2 (cotranslationCLM Z) r t)) := by
    refine hasDerivAt_iff_tendsto_slope.mp ?_
    simpa [Function.comp_def, one_smul, partial2_def] using
      ((hdiff r t).hasDerivAt).scomp_of_eq 0 ((hasDerivAt_id 0).const_add t) (add_zero t).symm
  have hs2 : Tendsto (slope (fun h ↦ (Z r h : X →L[𝕜] X)) 0) (𝓝[≠] 0)
      (𝓝 (partial2 (cotranslationCLM Z) r 0)) := by
    simpa [partial2_def] using hasDerivAt_iff_tendsto_slope.mp (hdiff r 0).hasDerivAt
  have hlim : Tendsto (fun h ↦ (slope (fun h ↦ (Z r (t + h) : X →L[𝕜] X)) 0 h -
      (Z r t : X →L[𝕜] X) * slope (fun h ↦ (Z r h : X →L[𝕜] X)) 0 h) *
      ((cotranslationInv Z r h : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) (𝓝[≠] 0)
      (𝓝 (partial2 (cotranslationCLM Z) r t -
        (Z r t : X →L[𝕜] X) * partial2 (cotranslationCLM Z) r 0)) := by
    simpa [cotranslationInv_apply, hZ.apply_zero r] using
      (hs1.sub (tendsto_const_nhds.mul hs2)).mul hcont_inv.continuousWithinAt
  have hslope_eq : slope (fun h ↦ (Z (r + h) t : X →L[𝕜] X)) 0 = fun h ↦
      (slope (fun h ↦ (Z r (t + h) : X →L[𝕜] X)) 0 h -
        (Z r t : X →L[𝕜] X) * slope (fun h ↦ (Z r h : X →L[𝕜] X)) 0 h) *
        ((cotranslationInv Z r h : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) := by
    funext h
    simp only [slope_def_module, sub_zero, add_zero, clm_addCotranslation_zero hZ r]
    have hmul := clm_addCotranslation_mul hZ r h t
    rw [add_comm h r] at hmul
    rw [hmul, mul_smul_comm, ← smul_sub, smul_mul_assoc]
    congr 1
    rw [mul_sub_one, sub_sub_sub_cancel_right, ← sub_mul, mul_assoc, cotranslationInv_apply,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hd0 : HasDerivAt (fun h ↦ (Z (r + h) t : X →L[𝕜] X))
      (partial2 (cotranslationCLM Z) r t -
        (Z r t : X →L[𝕜] X) * partial2 (cotranslationCLM Z) r 0) 0 :=
    hasDerivAt_iff_tendsto_slope.mpr (hslope_eq ▸ hlim)
  simpa [Function.comp_def, add_sub_cancel, one_smul] using
    hd0.scomp_of_eq r ((hasDerivAt_id r).sub_const r) (sub_self r).symm
/-- Explicit formula `∂₁ Z(r, t) = ∂₂ Z(r, t) - Z(r, t) ∂₂ Z(r, 0)` (Lemma 4.6, ). -/
theorem partial1_eq_of_differentiable_snd {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (hdiff : ∀ r : 𝕜, Differentiable 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X))) (r t : 𝕜) :
    partial1 (cotranslationCLM Z) r t =
      partial2 (cotranslationCLM Z) r t -
        (Z r t : X →L[𝕜] X) * partial2 (cotranslationCLM Z) r 0 :=
  partial1_eq_of_hasDerivAt (hasDerivAt_fst_of_differentiable_snd hZ hdiff t r)

end CrossVariable

section TfaeSnd
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
/-- Equivalence between second-variable differentiability at `0` and everywhere (Corollary 4.7,
items (i) and (ii)). -/
theorem tfae_differentiable_snd {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ} (hZ : IsAddCotranslation Z) :
    [ (∀ r : 𝕜, DifferentiableAt 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X)) 0),
      (∀ r : 𝕜, Differentiable 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X))) ].TFAE := by
  rw [List.tfae_cons_cons]
  exact ⟨⟨fun h r t ↦ (hasDerivAt_snd_of_differentiableAt_zero hZ h r t).differentiableAt,
    fun h r ↦ h r 0⟩, List.tfae_singleton _⟩

end TfaeSnd

section CrossTfae
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
/-- Equivalence between first-variable differentiability at `0` and everywhere (Corollary 4.7,
items (iii) and (iv)). -/
theorem tfae_differentiable_fst {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ} (hZ : IsAddCotranslation Z) :
    [ (∀ t : 𝕜, DifferentiableAt 𝕜 (fun r ↦ (Z r t : X →L[𝕜] X)) 0),
      (∀ t : 𝕜, Differentiable 𝕜 (fun r ↦ (Z r t : X →L[𝕜] X))) ].TFAE := by
  rw [List.tfae_cons_cons]
  exact ⟨⟨fun h t r ↦ (hasDerivAt_fst_of_differentiableAt_zero hZ h t r).differentiableAt,
    fun h t ↦ h t 0⟩, List.tfae_singleton _⟩
/-- Second-variable differentiability at `0` implies global first-variable differentiability
(Corollary 4.7). -/
theorem differentiable_fst_of_differentiableAt_snd_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (h0 : ∀ r : 𝕜, DifferentiableAt 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X)) 0) :
    ∀ t : 𝕜, Differentiable 𝕜 (fun r ↦ (Z r t : X →L[𝕜] X)) := fun t r ↦
  (hasDerivAt_fst_of_differentiable_snd hZ
    (fun s v ↦ (hasDerivAt_snd_of_differentiableAt_zero hZ h0 s v).differentiableAt)
    t r).differentiableAt
/-- Summary of Corollary 4.7: `(i) ↔ (ii)` and `(iii) ↔ (iv)`, with `(i)/(ii) → (iii)/(iv)`. -/
theorem differentiable_tfae_of_isAddCotranslation {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z) :
    [ (∀ r : 𝕜, DifferentiableAt 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X)) 0),
      (∀ r : 𝕜, Differentiable 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X))) ].TFAE ∧
    [ (∀ t : 𝕜, DifferentiableAt 𝕜 (fun r ↦ (Z r t : X →L[𝕜] X)) 0),
      (∀ t : 𝕜, Differentiable 𝕜 (fun r ↦ (Z r t : X →L[𝕜] X))) ].TFAE ∧
    ((∀ r : 𝕜, DifferentiableAt 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X)) 0) →
      ∀ t : 𝕜, Differentiable 𝕜 (fun r ↦ (Z r t : X →L[𝕜] X))) :=
  ⟨tfae_differentiable_snd hZ, tfae_differentiable_fst hZ,
    differentiable_fst_of_differentiableAt_snd_zero hZ⟩

end CrossTfae

/-! ### 5. Two-Variable Fréchet Differentiability (Lemma 4.8 and Remark 4.9) -/
section JointDifferentiability
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
/-- Strict two-variable Fréchet differentiability of `Function.uncurry (cotranslationCLM Z)`
when `t ↦ Z r t` is differentiable and `(r, t) ↦ ∂₂ Z(r, t)` is continuous (Lemma 4.8). -/
theorem hasStrictFDerivAt_uncurry_of_continuous_partial2 {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (hZ_cont : Continuous (Function.uncurry (cotranslationCLM Z)))
    (hdiff : ∀ r : 𝕜, Differentiable 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X)))
    (hcont2 : Continuous (Function.uncurry (partial2 (cotranslationCLM Z)))) (u : 𝕜 × 𝕜) :
    HasStrictFDerivAt (Function.uncurry (cotranslationCLM Z))
      ((ContinuousLinearMap.toSpanSingleton 𝕜 (partial1 (cotranslationCLM Z) u.1 u.2)).coprod
        (ContinuousLinearMap.toSpanSingleton 𝕜 (partial2 (cotranslationCLM Z) u.1 u.2))) u := by
  let f₁ : 𝕜 → 𝕜 → (𝕜 →L[𝕜] (X →L[𝕜] X)) :=
    fun r t ↦ ContinuousLinearMap.toSpanSingleton 𝕜 (partial1 (cotranslationCLM Z) r t)
  let f₂ : 𝕜 → 𝕜 → (𝕜 →L[𝕜] (X →L[𝕜] X)) :=
    fun r t ↦ ContinuousLinearMap.toSpanSingleton 𝕜 (partial2 (cotranslationCLM Z) r t)
  have hdf₁ : ∀ v : 𝕜 × 𝕜, HasFDerivAt (fun x ↦ cotranslationCLM Z x v.2) (↿f₁ v) v.1 :=
    fun v ↦ (hasDerivAt_fst_of_differentiable_snd hZ hdiff v.2 v.1).congr_deriv
      (partial1_eq_of_differentiable_snd hZ hdiff v.1 v.2).symm |>.hasFDerivAt
  have hdf₂ : ∀ v : 𝕜 × 𝕜, HasFDerivAt (fun y ↦ cotranslationCLM Z v.1 y) (↿f₂ v) v.2 :=
    fun v ↦ (hdiff v.1 v.2).hasDerivAt.hasFDerivAt
  have hcont_p1 : Continuous (Function.uncurry (partial1 (cotranslationCLM Z))) := by
    have heq : Function.uncurry (partial1 (cotranslationCLM Z)) = fun p : 𝕜 × 𝕜 ↦
        Function.uncurry (partial2 (cotranslationCLM Z)) p -
          Function.uncurry (cotranslationCLM Z) p *
            Function.uncurry (partial2 (cotranslationCLM Z)) (p.1, 0) :=
      funext fun ⟨r, t⟩ ↦ partial1_eq_of_differentiable_snd hZ hdiff r t
    rw [heq]
    exact hcont2.sub (hZ_cont.mul (hcont2.comp (continuous_fst.prodMk continuous_const)))
  have hcf₁ : Continuous ↿f₁ :=
    (ContinuousLinearMap.toSpanSingletonLIE 𝕜 (X →L[𝕜] X)).continuous.comp hcont_p1
  have hcf₂ : Continuous ↿f₂ :=
    (ContinuousLinearMap.toSpanSingletonLIE 𝕜 (X →L[𝕜] X)).continuous.comp hcont2
  exact hasStrictFDerivAt_uncurry_coprod (u := u) (Eventually.of_forall hdf₁)
    (Eventually.of_forall hdf₂) hcf₁.continuousAt hcf₂.continuousAt
/-- Joint Fréchet differentiability of `Function.uncurry (cotranslationCLM Z)` (Lemma 4.8). -/
theorem differentiable_uncurry_of_continuous_partial2 {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (hZ_cont : Continuous (Function.uncurry (cotranslationCLM Z)))
    (hdiff : ∀ r : 𝕜, Differentiable 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X)))
    (hcont2 : Continuous (Function.uncurry (partial2 (cotranslationCLM Z)))) :
    Differentiable 𝕜 (Function.uncurry (cotranslationCLM Z)) := fun u ↦
  (hasStrictFDerivAt_uncurry_of_continuous_partial2 hZ hZ_cont hdiff hcont2 u).differentiableAt

end JointDifferentiability

section Remark49
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
/-- Continuity of `r ↦ ∂₂ Z(r, 0)` implies joint continuity of `(r, t) ↦ ∂₂ Z(r, t)`
(Remark 4.9). -/
theorem continuous_partial2_of_continuous_at_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (hZ_cont : Continuous (Function.uncurry (cotranslationCLM Z)))
    (h0 : ∀ r : 𝕜, DifferentiableAt 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X)) 0)
    (hcont0 : Continuous (fun r ↦ partial2 (cotranslationCLM Z) r 0)) :
    Continuous (Function.uncurry (partial2 (cotranslationCLM Z))) := by
  have heq : Function.uncurry (partial2 (cotranslationCLM Z)) = fun p : 𝕜 × 𝕜 ↦
      partial2 (cotranslationCLM Z) (p.1 + p.2) 0 * Function.uncurry (cotranslationCLM Z) p :=
    funext fun ⟨r, t⟩ ↦ partial2_eq_of_differentiableAt_zero hZ h0 r t
  rw [heq]
  exact (hcont0.comp (continuous_fst.add continuous_snd)).mul hZ_cont

end Remark49

section Remark49Diff
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
/-- Remark 4.9 combined with Lemma 4.8: continuity of `r ↦ ∂₂ Z(r, 0)` suffices for joint
Fréchet differentiability of `Function.uncurry (cotranslationCLM Z)`. -/
theorem differentiable_uncurry_of_continuous_partial2_at_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (hZ_cont : Continuous (Function.uncurry (cotranslationCLM Z)))
    (h0 : ∀ r : 𝕜, DifferentiableAt 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X)) 0)
    (hcont0 : Continuous (fun r ↦ partial2 (cotranslationCLM Z) r 0)) :
    Differentiable 𝕜 (Function.uncurry (cotranslationCLM Z)) :=
  differentiable_uncurry_of_continuous_partial2 hZ hZ_cont
    (fun r t ↦ (hasDerivAt_snd_of_differentiableAt_zero hZ h0 r t).differentiableAt)
    (continuous_partial2_of_continuous_at_zero hZ hZ_cont h0 hcont0)

end Remark49Diff

/-! ### 6. Linear Nonautonomous ODEs, Evolution Operators, and Infinitesimal Generators -/
section EvolutionOperators
section Defs
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
/-- Solution predicate for the linear nonautonomous differential equation `dx/dt = A(t) x(t)`
where `A : 𝕜 → (X →ₗ[𝕜] X)` (Definition 4.10). -/
def IsODESolution (A : 𝕜 → (X →ₗ[𝕜] X)) (x : 𝕜 → X) : Prop :=
  ∀ t : 𝕜, HasDerivAt x (A t (x t)) t
/-- Definitional equality for `IsODESolution`. -/
lemma isODESolution_def (A : 𝕜 → (X →ₗ[𝕜] X)) (x : 𝕜 → X) :
    IsODESolution A x = (∀ t : 𝕜, HasDerivAt x (A t (x t)) t) := rfl
/-- Characterization of `IsODESolution`. -/
@[simp, grind =] lemma isODESolution_iff (A : 𝕜 → (X →ₗ[𝕜] X)) (x : 𝕜 → X) :
    IsODESolution A x ↔ ∀ t : 𝕜, HasDerivAt x (A t (x t)) t := Iff.rfl
/-- Infinitesimal generator `A(t) = ∂₂ Z(t, 0)` of a cotranslation `Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ`
(Definition 4.13). -/
noncomputable def infinitesimalGenerator (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (t : 𝕜) : X →L[𝕜] X :=
  partial2 (cotranslationCLM Z) t 0
/-- Definitional equality for `infinitesimalGenerator`. -/
lemma infinitesimalGenerator_def (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (t : 𝕜) :
    infinitesimalGenerator Z t = partial2 (cotranslationCLM Z) t 0 := rfl
/-- Evaluation lemma for `infinitesimalGenerator`. -/
@[simp, grind =] lemma infinitesimalGenerator_apply (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (t : 𝕜) :
    infinitesimalGenerator Z t = deriv (fun v ↦ (Z t v : X →L[𝕜] X)) 0 := rfl
/-- Evolution operator predicate on `Ψ : 𝕜 → 𝕜 → X →L[𝕜] X`: diagonal identity, cocycle law,
and strong continuity (Definition 4.12, items (i)–(ii)). -/
def IsEvolutionOperator (Ψ : 𝕜 → 𝕜 → X →L[𝕜] X) : Prop :=
  (∀ r : 𝕜, Ψ r r = 1) ∧ (∀ r t s : 𝕜, Ψ r t * Ψ t s = Ψ r s) ∧
    (∀ x : X, Continuous (fun p : 𝕜 × 𝕜 ↦ Ψ p.1 p.2 x))
/-- Definitional equality for `IsEvolutionOperator`. -/
lemma isEvolutionOperator_def (Ψ : 𝕜 → 𝕜 → X →L[𝕜] X) :
    IsEvolutionOperator Ψ = ((∀ r : 𝕜, Ψ r r = 1) ∧ (∀ r t s : 𝕜, Ψ r t * Ψ t s = Ψ r s) ∧
      (∀ x : X, Continuous (fun p : 𝕜 × 𝕜 ↦ Ψ p.1 p.2 x))) := rfl
/-- Characterization of `IsEvolutionOperator`. -/
@[simp, grind =] lemma isEvolutionOperator_iff (Ψ : 𝕜 → 𝕜 → X →L[𝕜] X) :
    IsEvolutionOperator Ψ ↔ (∀ r : 𝕜, Ψ r r = 1) ∧ (∀ r t s : 𝕜, Ψ r t * Ψ t s = Ψ r s) ∧
      (∀ x : X, Continuous (fun p : 𝕜 × 𝕜 ↦ Ψ p.1 p.2 x)) := Iff.rfl
/-- Evolution operator associated to `dx/dt = A(t) x(t)` (Definition 4.12, item (iii)). -/
def IsAssociatedEvolutionOperator (Ψ : 𝕜 → 𝕜 → X →L[𝕜] X) (A : 𝕜 → X →ₗ[𝕜] X) : Prop :=
  IsEvolutionOperator Ψ ∧ ∀ r t : 𝕜,
    (∃ D₁ : X →L[𝕜] X, HasDerivAt (fun u ↦ Ψ u t) D₁ r ∧
      D₁.toLinearMap = (A r).comp (Ψ r t).toLinearMap) ∧
    (∃ D₂ : X →L[𝕜] X, HasDerivAt (fun v ↦ Ψ r v) D₂ t ∧
      D₂.toLinearMap = -((Ψ r t).toLinearMap.comp (A t)))
/-- Definitional equality for `IsAssociatedEvolutionOperator`. -/
lemma isAssociatedEvolutionOperator_def (Ψ : 𝕜 → 𝕜 → X →L[𝕜] X) (A : 𝕜 → X →ₗ[𝕜] X) :
    IsAssociatedEvolutionOperator Ψ A = (IsEvolutionOperator Ψ ∧ ∀ r t : 𝕜,
      (∃ D₁ : X →L[𝕜] X, HasDerivAt (fun u ↦ Ψ u t) D₁ r ∧
        D₁.toLinearMap = (A r).comp (Ψ r t).toLinearMap) ∧
      (∃ D₂ : X →L[𝕜] X, HasDerivAt (fun v ↦ Ψ r v) D₂ t ∧
        D₂.toLinearMap = -((Ψ r t).toLinearMap.comp (A t)))) := rfl
/-- Characterization of `IsAssociatedEvolutionOperator`. -/
@[simp, grind =] lemma isAssociatedEvolutionOperator_iff (Ψ : 𝕜 → 𝕜 → X →L[𝕜] X)
    (A : 𝕜 → X →ₗ[𝕜] X) :
    IsAssociatedEvolutionOperator Ψ A ↔ IsEvolutionOperator Ψ ∧ ∀ r t : 𝕜,
      (∃ D₁ : X →L[𝕜] X, HasDerivAt (fun u ↦ Ψ u t) D₁ r ∧
        D₁.toLinearMap = (A r).comp (Ψ r t).toLinearMap) ∧
      (∃ D₂ : X →L[𝕜] X, HasDerivAt (fun v ↦ Ψ r v) D₂ t ∧
        D₂.toLinearMap = -((Ψ r t).toLinearMap.comp (A t))) := Iff.rfl
/-- Two-parameter evolution map `Ψ(u, v) = Z(v, u - v)` induced by a cotranslation `Z`. -/
def evolutionOfCotranslation (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (u v : 𝕜) : X →L[𝕜] X :=
  (Z v (u - v) : X →L[𝕜] X)
/-- Definitional equality for `evolutionOfCotranslation`. -/
lemma evolutionOfCotranslation_def (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (u v : 𝕜) :
    evolutionOfCotranslation Z u v = (Z v (u - v) : X →L[𝕜] X) := rfl
/-- Evaluation lemma for `evolutionOfCotranslation`. -/
@[simp, grind =] lemma evolutionOfCotranslation_apply (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (u v : 𝕜) :
    evolutionOfCotranslation Z u v = (Z v (u - v) : X →L[𝕜] X) := rfl
/-- Unit-valued additive cotranslation `Z(r, t) = Ψ(t + r, r)` constructed from an evolution
operator `Ψ : 𝕜 → 𝕜 → X →L[𝕜] X`. -/
def cotranslationOfEvolution (Ψ : 𝕜 → 𝕜 → X →L[𝕜] X) (hΨ : IsEvolutionOperator Ψ)
    (r t : 𝕜) : (X →L[𝕜] X)ˣ where
  val := Ψ (t + r) r
  inv := Ψ r (t + r)
  val_inv := (hΨ.2.1 (t + r) r (t + r)).trans (hΨ.1 (t + r))
  inv_val := (hΨ.2.1 r (t + r) r).trans (hΨ.1 r)
/-- Evaluation of `cotranslationOfEvolution`. -/
@[simp, grind =] lemma coe_cotranslationOfEvolution (Ψ : 𝕜 → 𝕜 → X →L[𝕜] X)
    (hΨ : IsEvolutionOperator Ψ) (r t : 𝕜) :
    ((cotranslationOfEvolution Ψ hΨ r t : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) = Ψ (t + r) r := rfl
/-- `cotranslationOfEvolution` satisfies `IsAddCotranslation`. -/
theorem isAddCotranslation_cotranslationOfEvolution (Ψ : 𝕜 → 𝕜 → X →L[𝕜] X)
    (hΨ : IsEvolutionOperator Ψ) :
    IsAddCotranslation (cotranslationOfEvolution Ψ hΨ) := fun r h k ↦ by
  ext1; simp only [Units.val_mul, coe_cotranslationOfEvolution]
  rw [add_assoc k h r]; exact (hΨ.2.1 (k + (h + r)) (h + r) r).symm
private lemma evolutionOfCotranslation_cocycle {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z) (u v w : 𝕜) :
    evolutionOfCotranslation Z u v * evolutionOfCotranslation Z v w =
      evolutionOfCotranslation Z u w := by
  simp only [evolutionOfCotranslation_apply]
  have hmul := clm_addCotranslation_mul hZ w (v - w) (u - v)
  rw [sub_add_cancel v w, show (u - v) + (v - w) = u - w by ring] at hmul
  exact hmul.symm
private lemma evolutionOfCotranslation_hasDerivAt_fst {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (hdiff : ∀ r : 𝕜, Differentiable 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X))) (u v : 𝕜) :
    HasDerivAt (fun s ↦ evolutionOfCotranslation Z s v)
      (infinitesimalGenerator Z u * evolutionOfCotranslation Z u v) u := by
  have hd := hasDerivAt_snd_of_differentiableAt_zero hZ (fun r ↦ hdiff r 0) v (u - v)
  have hs := hd.scomp_of_eq u ((hasDerivAt_id u).sub_const v) rfl
  convert hs using 1
  · rfl
  · simp [partial2_def, add_sub_cancel]
/-- Every evolution operator associated to `A : 𝕜 → X →ₗ[𝕜] X` induces a continuous, jointly
Fréchet-differentiable cotranslation `Z` whose infinitesimal generator recovers `A`. -/
theorem cotranslationOfEvolution_regularity {Ψ : 𝕜 → 𝕜 → X →L[𝕜] X} {A : 𝕜 → X →ₗ[𝕜] X}
    (hΨA : IsAssociatedEvolutionOperator Ψ A) :
    let Z := cotranslationOfEvolution Ψ hΨA.1
    IsAddCotranslation Z ∧ Continuous (Function.uncurry (cotranslationCLM Z)) ∧
      Differentiable 𝕜 (Function.uncurry (cotranslationCLM Z)) ∧
      ∀ t : 𝕜, (infinitesimalGenerator Z t).toLinearMap = A t := by
  let Z := cotranslationOfEvolution Ψ hΨA.1
  have hZ : IsAddCotranslation Z := isAddCotranslation_cotranslationOfEvolution Ψ hΨA.1
  have hdiff_u0 : Differentiable 𝕜 (fun u ↦ Ψ u 0) := fun u ↦ by
    obtain ⟨D₁, hD₁, -⟩ := (hΨA.2 u 0).1; exact hD₁.differentiableAt
  have hdiff_0v : Differentiable 𝕜 (fun v ↦ Ψ 0 v) := fun v ↦ by
    obtain ⟨D₂, hD₂, -⟩ := (hΨA.2 0 v).2; exact hD₂.differentiableAt
  have huncurry : Function.uncurry (cotranslationCLM Z) =
      fun p : 𝕜 × 𝕜 ↦ Ψ (p.2 + p.1) 0 * Ψ 0 p.1 := funext fun ⟨r, t⟩ ↦
    (hΨA.1.2.1 (t + r) 0 r).symm
  have hdiff_Z : Differentiable 𝕜 (Function.uncurry (cotranslationCLM Z)) := by
    rw [huncurry]
    exact (hdiff_u0.comp (differentiable_snd.add differentiable_fst)).mul
      (hdiff_0v.comp differentiable_fst)
  refine ⟨hZ, hdiff_Z.continuous, hdiff_Z, fun t ↦ ?_⟩
  obtain ⟨D₁, hD₁, hD₁_eq⟩ := (hΨA.2 t t).1
  have hD₁_shift : HasDerivAt (fun v ↦ cotranslationCLM Z t v) D₁ 0 := by
    convert hD₁.scomp_of_eq 0 ((hasDerivAt_id 0).add_const t) (zero_add t).symm using 1
    · rfl
    · simp
  rw [infinitesimalGenerator_def, partial2_eq_of_hasDerivAt hD₁_shift, hD₁_eq, hΨA.1.1 t]
  exact LinearMap.comp_id (A t)

end Defs

section Prop411AndThm414

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
private lemma evolutionOfCotranslation_hasDerivAt_snd {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (hdiff : ∀ r : 𝕜, Differentiable 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X))) (u v : 𝕜) :
    HasDerivAt (fun s ↦ evolutionOfCotranslation Z u s)
      (-(evolutionOfCotranslation Z u v * infinitesimalGenerator Z v)) v := by
  have hrel : ∀ s : 𝕜, evolutionOfCotranslation Z u s =
      (Z 0 u : X →L[𝕜] X) * ((cotranslationInv Z 0 s : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) := fun s ↦ by
    have hmul := clm_addCotranslation_mul hZ 0 s (u - s)
    rw [add_zero, sub_add_cancel] at hmul
    have hinv := congrArg (· * ((cotranslationInv Z 0 s : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) hmul
    simpa [mul_assoc, cotranslationInv_apply, ← Units.val_mul, evolutionOfCotranslation_apply]
      using hinv.symm
  rw [funext hrel]
  have hd_inv := (hasDerivAt_cotranslationInv_snd (hdiff 0 v)).const_mul (Z 0 u : X →L[𝕜] X)
  refine hd_inv.congr_deriv ?_
  have hp2 : partial2 (cotranslationCLM Z) 0 v =
      infinitesimalGenerator Z v * (Z 0 v : X →L[𝕜] X) := by
    have h := partial2_eq_of_differentiableAt_zero hZ (fun r ↦ hdiff r 0) 0 v
    rwa [zero_add] at h
  dsimp only
  rw [mul_neg, ← mul_assoc, ← mul_assoc, ← hrel v, mul_assoc, hp2, mul_assoc,
    cotranslationInv_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
/-- Proposition 4.11: a continuous, `t`-differentiable additive cotranslation `Z`
induces an associated evolution operator `Ψ u v = (Z v (u - v) : X →L[𝕜] X)` for the linear ODE
`dx/du = A(u) x(u)` with `A(u) = infinitesimalGenerator Z u`, together with parts (i)–(iv). -/
theorem cotranslation_evolution_props {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (hZ_cont : Continuous (Function.uncurry (cotranslationCLM Z)))
    (hdiff : ∀ r : 𝕜, Differentiable 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X))) :
    let A := infinitesimalGenerator Z
    let Ψ := evolutionOfCotranslation Z
    (∀ u v w : 𝕜, Ψ u v * Ψ v w = Ψ u w) ∧
    (∀ u v : 𝕜, HasDerivAt (fun s ↦ Ψ s v) (A u * Ψ u v) u) ∧
    (∀ u v : 𝕜, HasDerivAt (fun s ↦ Ψ u s) (-(Ψ u v * A v)) v) ∧
    (∀ v : 𝕜, ∀ ξ : X, Ψ v v ξ = ξ ∧
      IsODESolution (fun u ↦ (A u).toLinearMap) (fun u ↦ Ψ u v ξ)) ∧
    IsAssociatedEvolutionOperator Ψ (fun u ↦ (A u).toLinearMap) := by
  dsimp only
  have hc_cocycle := evolutionOfCotranslation_cocycle hZ
  have hd_fst := evolutionOfCotranslation_hasDerivAt_fst hZ hdiff
  have hd_snd := evolutionOfCotranslation_hasDerivAt_snd hZ hdiff
  have hdiag : ∀ r : 𝕜, evolutionOfCotranslation Z r r = 1 := fun r ↦ by
    simp [evolutionOfCotranslation_apply, clm_addCotranslation_zero hZ r]
  have hstrong : ∀ x : X,
      Continuous (fun p : 𝕜 × 𝕜 ↦ evolutionOfCotranslation Z p.1 p.2 x) := fun x ↦
    (ContinuousLinearMap.apply 𝕜 X x).continuous.comp
      (hZ_cont.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd)))
  refine ⟨hc_cocycle, hd_fst, hd_snd, fun v ξ ↦ ⟨?_, fun u ↦ ?_⟩,
    ⟨⟨hdiag, hc_cocycle, hstrong⟩, fun r t ↦ ⟨⟨_, hd_fst r t, rfl⟩, ⟨_, hd_snd r t, rfl⟩⟩⟩⟩
  · rw [hdiag v]; rfl
  · simpa using (hd_fst u v).clm_apply (hasDerivAt_const u ξ)
/-- Convenience extraction from Proposition 4.11: `evolutionOfCotranslation Z` is an evolution
operator associated to `fun u ↦ (infinitesimalGenerator Z u).toLinearMap`. -/
theorem isAssociatedEvolutionOperator_of_cotranslation {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsAddCotranslation Z)
    (hZ_cont : Continuous (Function.uncurry (cotranslationCLM Z)))
    (hdiff : ∀ r : 𝕜, Differentiable 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X))) :
    IsAssociatedEvolutionOperator (evolutionOfCotranslation Z)
      (fun u ↦ (infinitesimalGenerator Z u).toLinearMap) :=
  (cotranslation_evolution_props hZ hZ_cont hdiff).2.2.2.2
/-- Theorem 4.14: a linear nonautonomous differential equation `dx/dt = A(t) x(t)`
admits an associated evolution operator if and only if `A` is the infinitesimal generator of a
continuous, jointly Fréchet-differentiable additive cotranslation `Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ`. -/
theorem exists_associatedEvolutionOperator_iff_isInfinitesimalGenerator (A : 𝕜 → X →ₗ[𝕜] X) :
    (∃ Ψ : 𝕜 → 𝕜 → X →L[𝕜] X, IsAssociatedEvolutionOperator Ψ A) ↔
      (∃ Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ, IsAddCotranslation Z ∧
        Continuous (Function.uncurry (cotranslationCLM Z)) ∧
        Differentiable 𝕜 (Function.uncurry (cotranslationCLM Z)) ∧
        ∀ t : 𝕜, (infinitesimalGenerator Z t).toLinearMap = A t) := by
  constructor
  · rintro ⟨Ψ, hΨA⟩
    exact ⟨cotranslationOfEvolution Ψ hΨA.1, cotranslationOfEvolution_regularity hΨA⟩
  · rintro ⟨Z, hZ, hZ_cont, hZ_diff, hgen⟩
    have hdiff_snd : ∀ r : 𝕜, Differentiable 𝕜 (fun t ↦ (Z r t : X →L[𝕜] X)) := fun r t ↦
      (hZ_diff (r, t)).comp t (differentiableAt_const r |>.prodMk differentiableAt_id)
    have hassoc := isAssociatedEvolutionOperator_of_cotranslation hZ hZ_cont hdiff_snd
    exact ⟨evolutionOfCotranslation Z, (funext hgen) ▸ hassoc⟩

end Prop411AndThm414

end EvolutionOperators

end Papers.arxiv_2306_17655
