module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Iakunin, Luis Vega, "Reconnection of
   infinitely thin antiparallel vortices and coherent structures", arXiv:2305.08613,
   https://arxiv.org/abs/2305.08613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2305_08613.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# Tangent-Modulus Conservation Law and Self-Similar Profile ODE

Paragraphs 3 and 4 of Section 4 of Iakunin and Vega (`arXiv:2305.08613v2`) under standard Lean
axioms: (1) spatial orthogonality of `liaVelocity`, `‖X_s‖` conservation at `ε = 0`, both forms of
the tangent-modulus rate equation, `x_{1,t}`, integration to
`‖X_s(s, t)‖ = L₀(s) (x₁(s, t)² + r_c²)^{-ε / 2}`, and vortex stretching; (2) the `r_c = 0`
ansatz `X(s, t) = √t G(s / √t)`, equivalence with `SatisfiesSelfSimilarProfileODE`, cross product
with `G'`, `⟨G'', G'⟩`, and the repaired second-order ODE for `G''(η)`.

## Main declarations

* `deriv_s_liaVelocity_inner_tangent`, `norm_tangent_const_of_zero_eps`,
  `tangent_norm_mul_deriv_t_eq_first`, `tangent_norm_mul_deriv_t_eq`, `deriv_t_firstCoord_eq`,
  `deriv_norm_tangent_eq`, `hasDerivAt_stretchedModulus_zero`,
  `norm_tangent_eq_initialStretchedModulus`, `stretchedModulus_strictAnti_abs`,
  `stretchedModulus_le_at_zero`, `tendsto_stretchedModulus_zero_atTop`.
* `selfSimilarAnsatz`, `SatisfiesSelfSimilarProfileODE`,
  `satisfiesAntiparallelVortexPDE_selfSimilarAnsatz_iff`, `selfSimilarProfile_vec3Cross_deriv_eq`,
  `inner_deriv_deriv_selfSimilarProfile_eq`, `deriv_deriv_selfSimilarProfile_eq`,
  `printedSelfSimilarSecondOrderRHS`, `exists_smooth_selfSimilarProfile_ne_printedRHS`.

## Source correspondence

* `analysis.tex` (`arXiv:2305.08613v2`), lines 113–176.

## Formalization notes

* In `analysis.tex` (`arXiv:2305.08613v2`), lines 164–166
  (`\label{eq:self-similar}`), isolating `G''` from lines 156–159 multiplies every right-hand term
  by `‖G'‖`; the printed display omits that factor on the two `ε`-terms (matching when `‖G'‖ = 1`
  or `ε = 0`). Retaining `‖G'‖` yields `deriv_deriv_selfSimilarProfile_eq`, and
  `exists_smooth_selfSimilarProfile_ne_printedRHS` constructs a `C³` local solution near `η = 1`
  with `ε = 1` and `‖G'(1)‖ = 2` where the printed right-hand side differs from `G''(1)`.
-/

public section

namespace Papers.arxiv_2305_08613

section PrivateHelpers

private lemma norm_mul_deriv_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hf : DifferentiableAt ℝ f x) (h0 : f x ≠ 0) :
    ‖f x‖ * deriv (fun y ↦ ‖f y‖) x = inner ℝ (f x) (deriv f x) := by
  have hpos : 0 < ‖f x‖ := norm_pos_iff.mpr h0
  have hsqrt := hf.hasDerivAt.norm_sq.sqrt (pow_ne_zero 2 hpos.ne')
  rw [show (fun y ↦ Real.sqrt (‖f y‖ ^ 2)) = fun y ↦ ‖f y‖ from
    funext fun _ ↦ Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hpos.le] at hsqrt
  rw [hsqrt.deriv]; field_simp [hpos.ne']

private lemma hasDerivAt_mixed_partial_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ℝ → ℝ → E} {s t : ℝ} (hX : ContDiffAt ℝ 2 (Function.uncurry X) (s, t)) :
    DifferentiableAt ℝ (fun τ ↦ deriv (fun q ↦ X q τ) s) t ∧
      deriv (fun τ ↦ deriv (fun q ↦ X q τ) s) t = deriv (fun q ↦ deriv (fun τ ↦ X q τ) t) s := by
  let F : ℝ × ℝ → E := Function.uncurry X
  have hsymm : IsSymmSndFDerivAt ℝ F (s, t) := hX.isSymmSndFDerivAt (by simp)
  have hF_ev : ∀ᶠ p : ℝ × ℝ in nhds (s, t), DifferentiableAt ℝ F p := by
    obtain ⟨U, hU_mem, hU_cd⟩ := hX.contDiffOn (m := 2) le_rfl (by simp)
    rcases mem_nhds_iff.mp hU_mem with ⟨V, hVU, hVo, hstV⟩
    filter_upwards [hVo.mem_nhds hstV] with p hp
    exact ((hU_cd.mono hVU p hp).contDiffAt (hVo.mem_nhds hp)).differentiableAt two_ne_zero
  have hF1 : DifferentiableAt ℝ (fderiv ℝ F) (s, t) :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs_eq : ∀ᶠ τ in nhds t, deriv (fun q ↦ X q τ) s = fderiv ℝ F (s, τ) (1, 0) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hF_ev]
      with τ (hτ : DifferentiableAt ℝ F (s, τ))
    exact (hτ.hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s τ))).deriv
  have ht_eq : ∀ᶠ q in nhds s, deriv (fun τ ↦ X q τ) t = fderiv ℝ F (q, t) (0, 1) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hF_ev]
      with q (hq : DifferentiableAt ℝ F (q, t))
    exact (hq.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t q) (hasDerivAt_id t))).deriv
  have hd0_st := (ContinuousLinearMap.apply ℝ E (1, 0)).hasFDerivAt.comp_hasDerivAt t
    (hF1.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t)))
  have hd0_ts := (ContinuousLinearMap.apply ℝ E (0, 1)).hasFDerivAt.comp_hasDerivAt s
    (hF1.hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s t)))
  have hd_st := hd0_st.congr_of_eventuallyEq hs_eq
  have hd_ts := hd0_ts.congr_of_eventuallyEq ht_eq
  refine ⟨hd_st.differentiableAt, ?_⟩
  rw [hd_st.deriv, hd_ts.deriv]; simp only [ContinuousLinearMap.apply_apply]
  exact hsymm (0, 1) (1, 0)

private lemma eq_of_convex_hasDerivAt_zero {J : Set ℝ} {g : ℝ → ℝ} (hJ : Convex ℝ J)
    (hg : ∀ τ ∈ J, HasDerivAt g 0 τ) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) : g a = g b := by
  have haux : ∀ u v : ℝ, u < v → u ∈ J → v ∈ J → g u = g v := fun u v huv hu hv ↦ by
    have hsub : Set.Icc u v ⊆ J := hJ.ordConnected.out hu hv
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) huv
      (fun τ hτ ↦ (hg τ (hsub hτ)).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ hg τ (hsub (Set.Ioo_subset_Icc_self hτ)))
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr huv.ne')]
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact haux a b hab ha hb
  · rfl
  · exact (haux b a hba hb ha).symm

private lemma differentiableAt_liaVelocity {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hγ : ContDiffAt ℝ 3 γ s) (hreg : deriv γ s ≠ 0) : DifferentiableAt ℝ (liaVelocity γ) s := by
  have hd1 : ContDiffAt ℝ 2 (deriv γ) s := hγ.derivWithin (by norm_num)
  have h_d1 := hd1.differentiableAt two_ne_zero
  have h_d2 := (hd1.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [funext (liaVelocity_def γ)]
  exact (((h_d1.norm ℝ hreg).pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr hreg))).smul
    (hasDerivAt_vec3Cross h_d1.hasDerivAt h_d2.hasDerivAt).differentiableAt

private lemma differentiableAt_interactionVelocity {ε r_c : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s) (hreg : deriv γ s ≠ 0) (hrc : γ s 0 ^ 2 + r_c ^ 2 ≠ 0) :
    DifferentiableAt ℝ (interactionVelocity ε r_c γ) s := by
  have h_d1 := (hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_x0 :=
    (hasDerivAt_vec3_apply (hγ.differentiableAt two_ne_zero).hasDerivAt 0).differentiableAt
  have h_if : DifferentiableAt ℝ (fun q ↦ interactionFactor ε r_c (γ q 0)) s := by
    rw [show (fun q ↦ interactionFactor ε r_c (γ q 0)) =
      fun q ↦ ε * γ q 0 / (γ q 0 ^ 2 + r_c ^ 2) from funext fun _ ↦ interactionFactor_def _ _ _]
    exact (h_x0.const_mul ε).div ((h_x0.pow 2).add_const (r_c ^ 2)) hrc
  rw [funext (interactionVelocity_def ε r_c γ)]
  exact ((h_if.div (h_d1.norm ℝ hreg) (norm_ne_zero_iff.mpr hreg)).neg).smul
    (hasDerivAt_vec3Cross h_d1.hasDerivAt (hasDerivAt_const s e₁)).differentiableAt

end PrivateHelpers

/-! ### 1. Tangent-Modulus Evolution and Conservation Law -/

section TangentModulusConservation

/-- The spatial derivative of `liaVelocity γ` is orthogonal to the tangent vector `deriv γ s`. -/
theorem deriv_s_liaVelocity_inner_tangent {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hγ : ContDiffAt ℝ 3 γ s) (hreg : deriv γ s ≠ 0) :
    inner ℝ (deriv (liaVelocity γ) s) (deriv γ s) = 0 := by
  have h_lia := differentiableAt_liaVelocity hγ hreg
  have h_d1 := (hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := (h_lia.hasDerivAt.inner ℝ h_d1.hasDerivAt).congr_of_eventuallyEq
    (f₁ := fun _ ↦ (0 : ℝ)) (Filter.Eventually.of_forall fun q ↦
      ((real_inner_comm (deriv γ q) (liaVelocity γ q)).trans (inner_deriv_liaVelocity γ q)).symm)
  have hsum := hd.unique (hasDerivAt_const s (0 : ℝ))
  have ht1 : inner ℝ (liaVelocity γ s) (deriv (deriv γ) s) = 0 := by
    rw [liaVelocity_def, real_inner_smul_left, inner_self_vec3Cross_right, mul_zero]
  linarith

/-- Spatial derivative of `interactionVelocity` paired with the tangent vector, first form. -/
theorem deriv_s_interactionVelocity_inner_tangent_first {ε r_c : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s) (hreg : deriv γ s ≠ 0) (hrc : γ s 0 ^ 2 + r_c ^ 2 ≠ 0) :
    inner ℝ (deriv (interactionVelocity ε r_c γ) s) (deriv γ s) =
      -ε * (γ s 0 / (γ s 0 ^ 2 + r_c ^ 2)) *
        (inner ℝ (vec3Cross (deriv (deriv γ) s) e₁) (deriv γ s) / ‖deriv γ s‖) := by
  have h_int := differentiableAt_interactionVelocity (ε := ε) hγ hreg hrc
  have h_d1 := (hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := (h_int.hasDerivAt.inner ℝ h_d1.hasDerivAt).congr_of_eventuallyEq
    (f₁ := fun _ ↦ (0 : ℝ)) (Filter.Eventually.of_forall fun q ↦
      ((real_inner_comm (deriv γ q) (interactionVelocity ε r_c γ q)).trans
        (inner_deriv_interactionVelocity ε r_c γ q)).symm)
  have hsum := hd.unique (hasDerivAt_const s (0 : ℝ))
  have htr : inner ℝ (vec3Cross (deriv γ s) e₁) (deriv (deriv γ) s) =
      -inner ℝ (vec3Cross (deriv (deriv γ) s) e₁) (deriv γ s) := by
    rw [real_inner_comm, inner_vec3Cross_perm, vec3Cross_anticomm e₁, inner_neg_right,
      real_inner_comm _ (deriv γ s)]
  have ht1 : inner ℝ (interactionVelocity ε r_c γ s) (deriv (deriv γ) s) =
      ε * (γ s 0 / (γ s 0 ^ 2 + r_c ^ 2)) *
        (inner ℝ (vec3Cross (deriv (deriv γ) s) e₁) (deriv γ s) / ‖deriv γ s‖) := by
    rw [interactionVelocity_def, interactionFactor_def, real_inner_smul_left, htr]; ring
  linarith

/-- Spatial derivative of `interactionVelocity` paired with the tangent vector, second form. -/
theorem deriv_s_interactionVelocity_inner_tangent {ε r_c : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s) (hreg : deriv γ s ≠ 0) (hrc : γ s 0 ^ 2 + r_c ^ 2 ≠ 0) :
    inner ℝ (deriv (interactionVelocity ε r_c γ) s) (deriv γ s) =
      -ε * (γ s 0 / (γ s 0 ^ 2 + r_c ^ 2)) *
        (inner ℝ (vec3Cross (deriv γ s) (deriv (deriv γ) s)) e₁ / ‖deriv γ s‖) := by
  rw [deriv_s_interactionVelocity_inner_tangent_first hγ hreg hrc,
    real_inner_comm (deriv γ s) (vec3Cross (deriv (deriv γ) s) e₁),
    inner_vec3Cross_perm (deriv γ s) (deriv (deriv γ) s) e₁,
    inner_vec3Cross_perm (deriv (deriv γ) s) e₁ (deriv γ s),
    real_inner_comm (vec3Cross (deriv γ s) (deriv (deriv γ) s)) e₁]

/-- Pure local self-induction binormal flow (`ε = 0`) has zero time derivative of `‖X_s(s, t)‖`. -/
theorem deriv_norm_tangent_eq_zero_of_zero_eps {r_c : ℝ}
    {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ}
    (hX_st : ContDiffAt ℝ 2 (Function.uncurry X) (s, t))
    (hX_s : ContDiffAt ℝ 3 (fun q ↦ X q t) s) (hT : deriv (fun q ↦ X q t) s ≠ 0)
    (hpde : ∀ᶠ q in nhds s, SatisfiesAntiparallelVortexPDE 0 r_c X q t) :
    deriv (fun τ ↦ ‖deriv (fun q ↦ X q τ) s‖) t = 0 := by
  obtain ⟨hT_diff, hmixed⟩ := hasDerivAt_mixed_partial_comm hX_st
  have hprod := norm_mul_deriv_norm hT_diff hT
  have hpde_eq : (fun q ↦ deriv (fun τ ↦ X q τ) t) =ᶠ[nhds s] liaVelocity (fun q ↦ X q t) := by
    filter_upwards [hpde] with q hq
    rw [(satisfiesAntiparallelVortexPDE_iff _ _ _ _ _).mp hq, antiparallelFilamentRHS_zero_eps]
  rw [hmixed, hpde_eq.deriv_eq, real_inner_comm _ (deriv (fun q ↦ X q t) s),
    deriv_s_liaVelocity_inner_tangent hX_s hT] at hprod
  exact (mul_eq_zero.mp hprod).resolve_left (norm_ne_zero_iff.mpr hT)

/-- Pure binormal flow (`ε = 0`) preserves `‖X_s(s, t)‖` across any convex time interval. -/
theorem norm_tangent_const_of_zero_eps {r_c : ℝ} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {J : Set ℝ} {s : ℝ} (hJ : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX_st : ∀ τ ∈ J, ContDiffAt ℝ 2 (Function.uncurry X) (s, τ))
    (hX_s : ∀ τ ∈ J, ContDiffAt ℝ 3 (fun q ↦ X q τ) s)
    (hT : ∀ τ ∈ J, deriv (fun q ↦ X q τ) s ≠ 0)
    (hpde : ∀ τ ∈ J, ∀ᶠ q in nhds s, SatisfiesAntiparallelVortexPDE 0 r_c X q τ) :
    ∀ t ∈ J, ‖deriv (fun q ↦ X q t) s‖ = ‖deriv (fun q ↦ X q 0) s‖ := fun t ht ↦
  eq_of_convex_hasDerivAt_zero hJ (fun τ hτ ↦ by
    obtain ⟨hTd, _⟩ := hasDerivAt_mixed_partial_comm (hX_st τ hτ)
    have hd := (hTd.norm ℝ (hT τ hτ)).hasDerivAt
    rwa [deriv_norm_tangent_eq_zero_of_zero_eps (hX_st τ hτ) (hX_s τ hτ) (hT τ hτ) (hpde τ hτ)]
      at hd) ht h0

/-- First form of the tangent-modulus rate equation:
`‖T‖ ∂_t ‖T‖ = -ε (x₁ / (x₁² + r_c²)) ⟨T_s ∧ e₁, T⟩ / ‖T‖`. -/
theorem tangent_norm_mul_deriv_t_eq_first {ε r_c : ℝ} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {s t : ℝ} (hX_st : ContDiffAt ℝ 2 (Function.uncurry X) (s, t))
    (hX_s : ContDiffAt ℝ 3 (fun q ↦ X q t) s) (hT : deriv (fun q ↦ X q t) s ≠ 0)
    (hrc : X s t 0 ^ 2 + r_c ^ 2 ≠ 0)
    (hpde : ∀ᶠ q in nhds s, SatisfiesAntiparallelVortexPDE ε r_c X q t) :
    ‖deriv (fun q ↦ X q t) s‖ * deriv (fun τ ↦ ‖deriv (fun q ↦ X q τ) s‖) t =
      -ε * (X s t 0 / (X s t 0 ^ 2 + r_c ^ 2)) *
        (inner ℝ (vec3Cross (deriv (deriv (fun q ↦ X q t)) s) e₁) (deriv (fun q ↦ X q t) s) /
          ‖deriv (fun q ↦ X q t) s‖) := by
  obtain ⟨hT_diff, hmixed⟩ := hasDerivAt_mixed_partial_comm hX_st
  have hpde_eq : (fun q ↦ deriv (fun τ ↦ X q τ) t) =ᶠ[nhds s]
      antiparallelFilamentRHS ε r_c (fun q ↦ X q t) := by
    filter_upwards [hpde] with q hq using (satisfiesAntiparallelVortexPDE_iff _ _ _ _ _).mp hq
  have hX_s2 : ContDiffAt ℝ 2 (fun q ↦ X q t) s := hX_s.of_le (by norm_num)
  have hsum_d : deriv (antiparallelFilamentRHS ε r_c (fun q ↦ X q t)) s =
      deriv (liaVelocity (fun q ↦ X q t)) s +
        deriv (interactionVelocity ε r_c (fun q ↦ X q t)) s := by
    rw [funext (antiparallelFilamentRHS_def ε r_c (fun q ↦ X q t))]
    exact ((differentiableAt_liaVelocity hX_s hT).hasDerivAt.add
      (differentiableAt_interactionVelocity (ε := ε) hX_s2 hT hrc).hasDerivAt).deriv
  rw [norm_mul_deriv_norm hT_diff hT, hmixed, hpde_eq.deriv_eq, hsum_d, inner_add_right,
    real_inner_comm _ (deriv (fun q ↦ X q t) s), deriv_s_liaVelocity_inner_tangent hX_s hT,
    zero_add, real_inner_comm _ (deriv (fun q ↦ X q t) s),
    deriv_s_interactionVelocity_inner_tangent_first hX_s2 hT hrc]

/-- Second form of the tangent-modulus rate equation:
`‖T‖ ∂_t ‖T‖ = -ε (x₁ / (x₁² + r_c²)) ⟨T ∧ T_s, e₁⟩ / ‖T‖`. -/
theorem tangent_norm_mul_deriv_t_eq {ε r_c : ℝ} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ}
    (hX_st : ContDiffAt ℝ 2 (Function.uncurry X) (s, t))
    (hX_s : ContDiffAt ℝ 3 (fun q ↦ X q t) s) (hT : deriv (fun q ↦ X q t) s ≠ 0)
    (hrc : X s t 0 ^ 2 + r_c ^ 2 ≠ 0)
    (hpde : ∀ᶠ q in nhds s, SatisfiesAntiparallelVortexPDE ε r_c X q t) :
    ‖deriv (fun q ↦ X q t) s‖ * deriv (fun τ ↦ ‖deriv (fun q ↦ X q τ) s‖) t =
      -ε * (X s t 0 / (X s t 0 ^ 2 + r_c ^ 2)) *
        (inner ℝ (vec3Cross (deriv (fun q ↦ X q t) s) (deriv (deriv (fun q ↦ X q t)) s)) e₁ /
          ‖deriv (fun q ↦ X q t) s‖) := by
  rw [tangent_norm_mul_deriv_t_eq_first hX_st hX_s hT hrc hpde,
    real_inner_comm (deriv (fun q ↦ X q t) s) (vec3Cross (deriv (deriv (fun q ↦ X q t)) s) e₁),
    inner_vec3Cross_perm (deriv (fun q ↦ X q t) s) (deriv (deriv (fun q ↦ X q t)) s) e₁,
    inner_vec3Cross_perm (deriv (deriv (fun q ↦ X q t)) s) e₁ (deriv (fun q ↦ X q t) s),
    real_inner_comm (vec3Cross (deriv (fun q ↦ X q t) s) (deriv (deriv (fun q ↦ X q t)) s)) e₁]

/-- Normal-coordinate evolution `x_{1,t} = ⟨T ∧ T_s, e₁⟩ / ‖T‖³`. -/
theorem deriv_t_firstCoord_eq {ε r_c : ℝ} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ}
    (hX_t : DifferentiableAt ℝ (fun τ ↦ X s τ) t)
    (hpde : SatisfiesAntiparallelVortexPDE ε r_c X s t) :
    deriv (fun τ ↦ X s τ 0) t =
      inner ℝ (vec3Cross (deriv (fun q ↦ X q t) s) (deriv (deriv (fun q ↦ X q t)) s)) e₁ /
        ‖deriv (fun q ↦ X q t) s‖ ^ 3 := by
  rw [← deriv_vec3_apply hX_t 0, (satisfiesAntiparallelVortexPDE_iff _ _ _ _ _).mp hpde,
    antiparallelFilamentRHS_apply_zero, liaVelocity_def, PiLp.smul_apply, smul_eq_mul,
    inner_vec3_e₁_right, inv_mul_eq_div]

/-- Closed-form time derivative `∂_t ‖T‖ = -ε ‖T‖ (x₁ x_{1,t}) / (x₁² + r_c²)`. -/
theorem deriv_norm_tangent_eq {ε r_c : ℝ} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ}
    (hX_st : ContDiffAt ℝ 2 (Function.uncurry X) (s, t))
    (hX_s : ContDiffAt ℝ 3 (fun q ↦ X q t) s) (hT : deriv (fun q ↦ X q t) s ≠ 0)
    (hrc : X s t 0 ^ 2 + r_c ^ 2 ≠ 0)
    (hpde : ∀ᶠ q in nhds s, SatisfiesAntiparallelVortexPDE ε r_c X q t) :
    deriv (fun τ ↦ ‖deriv (fun q ↦ X q τ) s‖) t =
      -ε * ‖deriv (fun q ↦ X q t) s‖ * (X s t 0 * deriv (fun τ ↦ X s τ 0) t) /
        (X s t 0 ^ 2 + r_c ^ 2) := by
  have hX_t : DifferentiableAt ℝ (fun τ ↦ X s τ) t :=
    ((hX_st.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t))).differentiableAt
  have hx1 := deriv_t_firstCoord_eq hX_t hpde.self_of_nhds
  have htt := tangent_norm_mul_deriv_t_eq hX_st hX_s hT hrc hpde
  have hnorm : ‖deriv (fun q ↦ X q t) s‖ ≠ 0 := norm_ne_zero_iff.mpr hT
  rw [show inner ℝ (vec3Cross (deriv (fun q ↦ X q t) s) (deriv (deriv (fun q ↦ X q t)) s)) e₁ =
    ‖deriv (fun q ↦ X q t) s‖ ^ 3 * deriv (fun τ ↦ X s τ 0) t by rw [hx1]; field_simp [hnorm]]
    at htt
  apply mul_left_cancel₀ hnorm; rw [htt]; field_simp [hnorm, hrc]

/-- The stretched tangent modulus `‖X_s(s, τ)‖ (x₁(s, τ)² + r_c²)^{ε / 2}` has zero time
derivative along smooth solutions of the antiparallel vortex filament PDE. -/
theorem hasDerivAt_stretchedModulus_zero {ε r_c : ℝ} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {s t : ℝ} (hX_st : ContDiffAt ℝ 2 (Function.uncurry X) (s, t))
    (hX_s : ContDiffAt ℝ 3 (fun q ↦ X q t) s) (hT : deriv (fun q ↦ X q t) s ≠ 0)
    (hrc : 0 < X s t 0 ^ 2 + r_c ^ 2)
    (hpde : ∀ᶠ q in nhds s, SatisfiesAntiparallelVortexPDE ε r_c X q t) :
    HasDerivAt (fun τ ↦ ‖deriv (fun q ↦ X q τ) s‖ * (X s τ 0 ^ 2 + r_c ^ 2) ^ (ε / 2)) 0 t := by
  obtain ⟨hT_diff, _⟩ := hasDerivAt_mixed_partial_comm hX_st
  have hd_norm : HasDerivAt (fun τ ↦ ‖deriv (fun q ↦ X q τ) s‖)
      (-ε * ‖deriv (fun q ↦ X q t) s‖ * (X s t 0 * deriv (fun τ ↦ X s τ 0) t) /
        (X s t 0 ^ 2 + r_c ^ 2)) t := by
    rw [← deriv_norm_tangent_eq hX_st hX_s hT hrc.ne' hpde]; exact (hT_diff.norm ℝ hT).hasDerivAt
  have hX_t : DifferentiableAt ℝ (fun τ ↦ X s τ) t :=
    ((hX_st.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t))).differentiableAt
  have hd_x1 : HasDerivAt (fun τ ↦ X s τ 0) (deriv (fun τ ↦ X s τ 0) t) t :=
    (hasDerivAt_vec3_apply hX_t.hasDerivAt 0).deriv ▸ hasDerivAt_vec3_apply hX_t.hasDerivAt 0
  have hd_u : HasDerivAt (fun τ ↦ X s τ 0 ^ 2 + r_c ^ 2)
      (2 * X s t 0 * deriv (fun τ ↦ X s τ 0) t) t :=
    ((hd_x1.pow 2).add_const (r_c ^ 2)).congr_deriv (by push_cast; ring)
  refine (hd_norm.mul (hd_u.rpow_const (Or.inl hrc.ne'))).congr_deriv ?_
  dsimp only [Pi.pow_apply, Pi.add_apply]
  rw [Real.rpow_sub hrc, Real.rpow_one]; field_simp [hrc.ne']; ring

/-- **Tangent-modulus conservation law**: on any convex time interval `J` containing `0`,
`‖X_s(s, t)‖ = initialStretchedModulus ε r_c (X · 0) s * (x₁(s, t)² + r_c²)^{-ε / 2}`. -/
theorem norm_tangent_eq_initialStretchedModulus {ε r_c : ℝ}
    {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {J : Set ℝ} {s : ℝ}
    (hJ : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hX_st : ∀ τ ∈ J, ContDiffAt ℝ 2 (Function.uncurry X) (s, τ))
    (hX_s : ∀ τ ∈ J, ContDiffAt ℝ 3 (fun q ↦ X q τ) s)
    (hT : ∀ τ ∈ J, deriv (fun q ↦ X q τ) s ≠ 0) (hrc : ∀ τ ∈ J, 0 < X s τ 0 ^ 2 + r_c ^ 2)
    (hpde : ∀ τ ∈ J, ∀ᶠ q in nhds s, SatisfiesAntiparallelVortexPDE ε r_c X q τ) :
    ∀ t ∈ J, ‖deriv (fun q ↦ X q t) s‖ =
      initialStretchedModulus ε r_c (fun q ↦ X q 0) s * (X s t 0 ^ 2 + r_c ^ 2) ^ (-ε / 2) := by
  intro t ht
  have hconst := eq_of_convex_hasDerivAt_zero hJ (fun τ hτ ↦
    hasDerivAt_stretchedModulus_zero (hX_st τ hτ) (hX_s τ hτ) (hT τ hτ) (hrc τ hτ) (hpde τ hτ))
    ht h0
  rw [initialStretchedModulus_def, ← hconst, mul_assoc, ← Real.rpow_add (hrc t ht),
    show ε / 2 + -ε / 2 = 0 by ring, Real.rpow_zero, mul_one]

/-- Vortex stretching: for `0 < ε` and `0 < L₀`, `L₀ (x₁² + r_c²)^{-ε / 2}` strictly increases as
`|x₁|` decreases toward `0`. -/
theorem stretchedModulus_strictAnti_abs {ε r_c L₀ x₁ y₁ : ℝ}
    (hε : 0 < ε) (hL₀ : 0 < L₀) (hx : 0 < x₁ ^ 2 + r_c ^ 2) (hxy : |x₁| < |y₁|) :
    L₀ * (y₁ ^ 2 + r_c ^ 2) ^ (-ε / 2) < L₀ * (x₁ ^ 2 + r_c ^ 2) ^ (-ε / 2) := by
  have hsq : x₁ ^ 2 < y₁ ^ 2 := by
    rw [← sq_abs x₁, ← sq_abs y₁]; exact pow_lt_pow_left₀ hxy (abs_nonneg x₁) two_ne_zero
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx (by linarith) (by linarith)) hL₀

/-- For `0 < ε`, `0 ≤ L₀`, and `0 < r_c`, the stretched tangent modulus attains its maximum
`L₀ r_c^{-ε}` at `x₁ = 0`. -/
theorem stretchedModulus_le_at_zero {ε r_c L₀ : ℝ}
    (hε : 0 < ε) (hL₀ : 0 ≤ L₀) (hr : 0 < r_c) (x₁ : ℝ) :
    L₀ * (x₁ ^ 2 + r_c ^ 2) ^ (-ε / 2) ≤ L₀ * r_c ^ (-ε) := by
  have hpow : (x₁ ^ 2 + r_c ^ 2) ^ (-ε / 2) ≤ (r_c ^ 2) ^ (-ε / 2) :=
    Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr) (by nlinarith [sq_nonneg x₁]) (by linarith)
  have hrc_eq : (r_c ^ 2) ^ (-ε / 2) = r_c ^ (-ε) := by
    rw [← Real.rpow_natCast r_c 2, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
  exact hrc_eq ▸ mul_le_mul_of_nonneg_left hpow hL₀

/-- Singular vortex-stretching limit: at `x₁ = 0` with `0 < ε` and `0 < L₀`, the stretched tangent
modulus diverges to `+∞` as `r_c → 0⁺`. -/
theorem tendsto_stretchedModulus_zero_atTop {ε L₀ : ℝ} (hε : 0 < ε) (hL₀ : 0 < L₀) :
    Filter.Tendsto (fun r_c : ℝ ↦ L₀ * (0 ^ 2 + r_c ^ 2) ^ (-ε / 2))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hrpow0 : Filter.Tendsto (fun r_c : ℝ ↦ r_c ^ ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Real.zero_rpow hε.ne' ▸ (Real.continuous_rpow_const hε.le).tendsto 0).mono_left
        nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hr ↦ Real.rpow_pos_of_pos hr ε)
  have hev : (fun r_c : ℝ ↦ L₀ * (r_c ^ ε)⁻¹) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun r_c : ℝ ↦ L₀ * (0 ^ 2 + r_c ^ 2) ^ (-ε / 2) := by
    filter_upwards [self_mem_nhdsWithin] with r_c (hr : 0 < r_c)
    rw [zero_pow two_ne_zero, zero_add, ← Real.rpow_neg hr.le, ← Real.rpow_natCast r_c 2,
      ← Real.rpow_mul hr.le]
    congr 2; push_cast; ring
  exact (Filter.Tendsto.const_mul_atTop hL₀ (tendsto_inv_nhdsGT_zero.comp hrpow0)).congr' hev

end TangentModulusConservation

/-! ### 2. Self-Similar Profile ODE and Errata Analysis -/

section SelfSimilarProfile

/-- Self-similar vortex filament ansatz `X(s, t) = √t G(s / √t)` for `t > 0` at `r_c = 0`. -/
noncomputable def selfSimilarAnsatz (G : ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  Real.sqrt t • G (s / Real.sqrt t)

/-- Definitional unfolding of `selfSimilarAnsatz`. -/
lemma selfSimilarAnsatz_def (G : ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    selfSimilarAnsatz G s t = Real.sqrt t • G (s / Real.sqrt t) := by rfl

/-- First-order-in-velocity self-similar profile ODE for `G(η)` at zero core cutoff `r_c = 0`. -/
def SatisfiesSelfSimilarProfileODE (ε : ℝ) (G : ℝ → EuclideanSpace ℝ (Fin 3)) (η : ℝ) : Prop :=
  (1 / 2 : ℝ) • G η - (η / 2) • deriv G η =
    (‖deriv G η‖ ^ 3)⁻¹ • vec3Cross (deriv G η) (deriv (deriv G) η) -
      (ε / (G η 0 * ‖deriv G η‖)) • vec3Cross (deriv G η) e₁

/-- Characterization of `SatisfiesSelfSimilarProfileODE` by its vector ODE identity. -/
@[simp]
lemma satisfiesSelfSimilarProfileODE_iff (ε : ℝ) (G : ℝ → EuclideanSpace ℝ (Fin 3)) (η : ℝ) :
    SatisfiesSelfSimilarProfileODE ε G η ↔
      (1 / 2 : ℝ) • G η - (η / 2) • deriv G η =
        (‖deriv G η‖ ^ 3)⁻¹ • vec3Cross (deriv G η) (deriv (deriv G) η) -
          (ε / (G η 0 * ‖deriv G η‖)) • vec3Cross (deriv G η) e₁ := by rfl

/-- Equivalence between the unregularized (`r_c = 0`) antiparallel vortex filament PDE on
`selfSimilarAnsatz G` for `0 < t` and `SatisfiesSelfSimilarProfileODE ε G (s / √t)`. -/
theorem satisfiesAntiparallelVortexPDE_selfSimilarAnsatz_iff {ε : ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ}
    (ht : 0 < t) (hG : ContDiffAt ℝ 2 G (s / Real.sqrt t)) :
    SatisfiesAntiparallelVortexPDE ε 0 (selfSimilarAnsatz G) s t ↔
      SatisfiesSelfSimilarProfileODE ε G (s / Real.sqrt t) := by
  let η : ℝ := s / Real.sqrt t
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqrt_ne : Real.sqrt t ≠ 0 := hsqrt.ne'
  have hG_ev : ∀ᶠ u in nhds η, DifferentiableAt ℝ G u := by
    obtain ⟨U, hU_mem, hU_cd⟩ := hG.contDiffOn (m := 2) le_rfl (by simp)
    rcases mem_nhds_iff.mp hU_mem with ⟨V, hVU, hVo, hηV⟩
    filter_upwards [hVo.mem_nhds hηV] with u hu
    exact ((hU_cd.mono hVU u hu).contDiffAt (hVo.mem_nhds hu)).differentiableAt two_ne_zero
  have hd_t : deriv (fun τ ↦ selfSimilarAnsatz G s τ) t =
      (Real.sqrt t)⁻¹ • ((1 / 2 : ℝ) • G η - (η / 2) • deriv G η) := by
    have hd_sq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.ne'
    have hd_arg : HasDerivAt (fun τ ↦ s / Real.sqrt τ)
        (-s / (2 * (Real.sqrt t ^ 2 * Real.sqrt t))) t :=
      (((hd_sq.inv hsqrt_ne).const_mul s).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ (div_eq_mul_inv s (Real.sqrt τ)).symm)
    have hd_comp : HasDerivAt (fun τ ↦ G (s / Real.sqrt τ))
        ((-s / (2 * (Real.sqrt t ^ 2 * Real.sqrt t))) • deriv G η) t :=
      HasDerivAt.scomp t (hG.differentiableAt two_ne_zero).hasDerivAt hd_arg
    have hd_full := (hd_sq.smul hd_comp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ selfSimilarAnsatz_def G s τ)
    rw [hd_full.deriv]; ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, η]
    field_simp [hsqrt_ne]; ring
  have hlin_q : ∀ q : ℝ, HasDerivAt (fun q' ↦ q' / Real.sqrt t) (Real.sqrt t)⁻¹ q := fun q ↦
    ((hasDerivAt_id q).div_const (Real.sqrt t)).congr_deriv (one_div _)
  have hd_s_ev : deriv (fun q ↦ selfSimilarAnsatz G q t) =ᶠ[nhds s]
      fun q ↦ deriv G (q / Real.sqrt t) := by
    filter_upwards [(continuous_id.div_const _).continuousAt.preimage_mem_nhds hG_ev] with q hq
    have hd_q := (HasDerivAt.scomp q hq.hasDerivAt (hlin_q q)).const_smul (Real.sqrt t)
    rw [smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul] at hd_q
    rw [funext fun q' ↦ selfSimilarAnsatz_def G q' t]; exact hd_q.deriv
  have hd_ss : deriv (deriv (fun q ↦ selfSimilarAnsatz G q t)) s =
      (Real.sqrt t)⁻¹ • deriv (deriv G) η := by
    rw [hd_s_ev.deriv_eq]
    exact (HasDerivAt.scomp s
      (((hG.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt)
      (hlin_q s)).deriv
  have hcoef : interactionFactor ε 0 (Real.sqrt t * G η 0) / ‖deriv G η‖ =
      (Real.sqrt t)⁻¹ * (ε / (G η 0 * ‖deriv G η‖)) := by
    rw [interactionFactor_def]
    by_cases hG0 : G η 0 = 0
    · simp [hG0]
    · rw [mul_pow, Real.sq_sqrt ht.le]; field_simp [hsqrt_ne, ht.ne', hG0]
      rw [Real.sq_sqrt ht.le]; ring
  have hX0 : selfSimilarAnsatz G s t 0 = Real.sqrt t * G η 0 := by simp [selfSimilarAnsatz_def, η]
  have hrhs : antiparallelFilamentRHS ε 0 (fun q ↦ selfSimilarAnsatz G q t) s =
      (Real.sqrt t)⁻¹ • ((‖deriv G η‖ ^ 3)⁻¹ • vec3Cross (deriv G η) (deriv (deriv G) η) -
        (ε / (G η 0 * ‖deriv G η‖)) • vec3Cross (deriv G η) e₁) := by
    rw [antiparallelFilamentRHS_def, liaVelocity_def, interactionVelocity_def, hX0,
      hd_s_ev.self_of_nhds, hd_ss, vec3Cross_smul_right]
    change _ + -(interactionFactor ε 0 (Real.sqrt t * G η 0) / ‖deriv G η‖) • _ = _
    rw [hcoef]; ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [satisfiesAntiparallelVortexPDE_iff, satisfiesSelfSimilarProfileODE_iff, hd_t, hrhs]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (fun v ↦ (Real.sqrt t)⁻¹ • v) h⟩
  simpa [smul_smul, mul_inv_cancel₀ hsqrt_ne] using congrArg (fun v ↦ Real.sqrt t • v) h

/-- Cross product of `SatisfiesSelfSimilarProfileODE ε G η` on the right with `deriv G η`. -/
theorem selfSimilarProfile_vec3Cross_deriv_eq {ε : ℝ} {G : ℝ → EuclideanSpace ℝ (Fin 3)} {η : ℝ}
    (hode : SatisfiesSelfSimilarProfileODE ε G η) (hG' : deriv G η ≠ 0) :
    (1 / 2 : ℝ) • vec3Cross (G η) (deriv G η) =
      ‖deriv G η‖⁻¹ • deriv (deriv G) η -
        (inner ℝ (deriv (deriv G) η) (deriv G η) / ‖deriv G η‖ ^ 3) • deriv G η -
        (ε * ‖deriv G η‖ / G η 0) • e₁ +
        (ε * deriv G η 0 / (‖deriv G η‖ * G η 0)) • deriv G η := by
  have hnorm : ‖deriv G η‖ ≠ 0 := norm_ne_zero_iff.mpr hG'
  have hcross := congrArg (fun v ↦ vec3Cross v (deriv G η))
    ((satisfiesSelfSimilarProfileODE_iff ε G η).mp hode)
  simp only [vec3Cross_sub_left, vec3Cross_smul_left, vec3Cross_self, smul_zero, sub_zero,
    vec3Cross_vec3Cross_left, real_inner_self_eq_norm_sq, inner_vec3_e₁_left] at hcross
  rw [hcross, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  have hc1 : (‖deriv G η‖ ^ 3)⁻¹ * ‖deriv G η‖ ^ 2 = ‖deriv G η‖⁻¹ := by field_simp [hnorm]
  have hc3 : ε / (G η 0 * ‖deriv G η‖) * ‖deriv G η‖ ^ 2 = ε * ‖deriv G η‖ / G η 0 := by
    by_cases hG0 : G η 0 = 0 <;> [simp [hG0]; field_simp [hG0, hnorm]]
  have hc4 : ε / (G η 0 * ‖deriv G η‖) * deriv G η 0 =
      ε * deriv G η 0 / (‖deriv G η‖ * G η 0) := by rw [mul_comm ‖deriv G η‖, div_mul_eq_mul_div]
  rw [hc1, inv_mul_eq_div, hc3, hc4]; abel

/-- Tangential acceleration identity along `SatisfiesSelfSimilarProfileODE`:
`⟨G''(η), G'(η)⟩ = ε ‖G'(η)‖² (1 / η - G₁'(η) / G₁(η))`. -/
theorem inner_deriv_deriv_selfSimilarProfile_eq {ε : ℝ} {G : ℝ → EuclideanSpace ℝ (Fin 3)} {η : ℝ}
    (hG : ContDiffAt ℝ 3 G η) (hode : ∀ᶠ q in nhds η, SatisfiesSelfSimilarProfileODE ε G q)
    (hG' : deriv G η ≠ 0) (hG0 : G η 0 ≠ 0) (hη : η ≠ 0) :
    inner ℝ (deriv (deriv G) η) (deriv G η) =
      ε * ‖deriv G η‖ ^ 2 * (1 / η - deriv G η 0 / G η 0) := by
  have hG2 : ContDiffAt ℝ 2 G η := hG.of_le (by norm_num)
  have hG_cont :=
    (hasDerivAt_vec3_apply (hG2.differentiableAt two_ne_zero).hasDerivAt 0).continuousAt
  have hev_rhs : (fun q ↦ (1 / 2 : ℝ) • G q - (q / 2) • deriv G q) =ᶠ[nhds η]
      antiparallelFilamentRHS ε 0 G := by
    filter_upwards [hode, hG_cont.eventually_ne hG0] with q hq hq0
    rw [(satisfiesSelfSimilarProfileODE_iff ε G q).mp hq, antiparallelFilamentRHS_def,
      liaVelocity_def, interactionVelocity_def, interactionFactor_def, sub_eq_add_neg, ← neg_smul]
    congr 2; rw [← div_div]; congr 1; field_simp [hq0]; ring
  have hd_lhs : HasDerivAt (fun q ↦ (1 / 2 : ℝ) • G q - (q / 2) • deriv G q)
      (-(η / 2) • deriv (deriv G) η) η := by
    have hd1 := (hG2.differentiableAt two_ne_zero).hasDerivAt
    have hd2 := ((hG2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    exact ((hd1.const_smul (1 / 2 : ℝ)).sub (((hasDerivAt_id η).div_const 2).smul hd2)).congr_deriv
      (by ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, id]; ring)
  have hrc0 : G η 0 ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by simp [hG0]
  have hsum_d : deriv (antiparallelFilamentRHS ε 0 G) η =
      deriv (liaVelocity G) η + deriv (interactionVelocity ε 0 G) η := by
    rw [funext (antiparallelFilamentRHS_def ε 0 G)]
    exact ((differentiableAt_liaVelocity hG hG').hasDerivAt.add
      (differentiableAt_interactionVelocity (ε := ε) hG2 hG' hrc0).hasDerivAt).deriv
  have hlhs_eq : -(η / 2) * inner ℝ (deriv (deriv G) η) (deriv G η) =
      -ε * (G η 0 / (G η 0 ^ 2 + 0 ^ 2)) *
        (inner ℝ (vec3Cross (deriv G η) (deriv (deriv G) η)) e₁ / ‖deriv G η‖) := by
    rw [← real_inner_smul_left, ← hd_lhs.deriv, hev_rhs.deriv_eq, hsum_d, inner_add_left,
      deriv_s_liaVelocity_inner_tangent hG hG', zero_add,
      deriv_s_interactionVelocity_inner_tangent hG2 hG' hrc0]
  have hcomp0 : (1 / 2 : ℝ) * G η 0 - (η / 2) * deriv G η 0 =
      (‖deriv G η‖ ^ 3)⁻¹ * inner ℝ (vec3Cross (deriv G η) (deriv (deriv G) η)) e₁ := by
    simpa [inner_vec3_e₁_right] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
      ((satisfiesSelfSimilarProfileODE_iff ε G η).mp hode.self_of_nhds)
  have hnorm : ‖deriv G η‖ ≠ 0 := norm_ne_zero_iff.mpr hG'
  rw [show inner ℝ (vec3Cross (deriv G η) (deriv (deriv G) η)) e₁ =
    ‖deriv G η‖ ^ 3 * ((1 / 2) * G η 0 - (η / 2) * deriv G η 0) by
    rw [hcomp0, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hnorm), one_mul]] at hlhs_eq
  apply mul_left_cancel₀ (neg_ne_zero.mpr (div_ne_zero hη two_ne_zero))
  change -(η / 2) * inner ℝ (deriv (deriv G) η) (deriv G η) = _
  rw [hlhs_eq]; field_simp [hη, hG0, hnorm]; ring

/-- **Repaired explicit second-order self-similar profile ODE**:
`G''(η) = (‖G'(η)‖ / 2) (G(η) ∧ G'(η)) + (ε ‖G'(η)‖² / G₁(η)) e₁ +
  ε (1 / η - 2 G₁'(η) / G₁(η)) G'(η)`. -/
theorem deriv_deriv_selfSimilarProfile_eq {ε : ℝ} {G : ℝ → EuclideanSpace ℝ (Fin 3)} {η : ℝ}
    (hG : ContDiffAt ℝ 3 G η) (hode : ∀ᶠ q in nhds η, SatisfiesSelfSimilarProfileODE ε G q)
    (hG' : deriv G η ≠ 0) (hG0 : G η 0 ≠ 0) (hη : η ≠ 0) :
    deriv (deriv G) η =
      (‖deriv G η‖ / 2) • vec3Cross (G η) (deriv G η) +
        (ε * ‖deriv G η‖ ^ 2 / G η 0) • e₁ +
        (ε * (1 / η - 2 * deriv G η 0 / G η 0)) • deriv G η := by
  have hnorm : ‖deriv G η‖ ≠ 0 := norm_ne_zero_iff.mpr hG'
  have hmul := congrArg (fun v ↦ ‖deriv G η‖ • v)
    (selfSimilarProfile_vec3Cross_deriv_eq hode.self_of_nhds hG')
  simp only [smul_add, smul_sub, smul_smul] at hmul
  rw [mul_inv_cancel₀ hnorm, one_smul,
    inner_deriv_deriv_selfSimilarProfile_eq hG hode hG' hG0 hη] at hmul
  have hc3 : ‖deriv G η‖ * (ε * ‖deriv G η‖ ^ 2 * (1 / η - deriv G η 0 / G η 0) /
      ‖deriv G η‖ ^ 3) = ε * (1 / η - deriv G η 0 / G η 0) := by field_simp [hnorm]
  have hc4 : ‖deriv G η‖ * (ε * deriv G η 0 / (‖deriv G η‖ * G η 0)) =
      ε * (deriv G η 0 / G η 0) := by field_simp [hnorm]
  rw [show ‖deriv G η‖ * (1 / 2) = ‖deriv G η‖ / 2 by ring,
    show ‖deriv G η‖ * (ε * ‖deriv G η‖ / G η 0) = ε * ‖deriv G η‖ ^ 2 / G η 0 by ring,
    hc3, hc4] at hmul
  have hcomb : ∀ u a b c d : EuclideanSpace ℝ (Fin 3), a = b - c - d + u → b = a + d + (c - u) :=
    fun _ _ _ _ _ h ↦ by rw [h]; abel
  rw [hcomb _ _ _ _ _ hmul, ← sub_smul]; congr 2; ring

/-- Printed second-order right-hand side omitting `‖G'‖` on the two `ε`-terms. -/
noncomputable def printedSelfSimilarSecondOrderRHS (ε : ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin 3)) (η : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (‖deriv G η‖ / 2) • vec3Cross (G η) (deriv G η) + (ε * ‖deriv G η‖ / G η 0) • e₁ +
    (ε * (1 / η - 2 * deriv G η 0 / G η 0) / ‖deriv G η‖) • deriv G η

/-- Definitional unfolding of `printedSelfSimilarSecondOrderRHS`. -/
lemma printedSelfSimilarSecondOrderRHS_def (ε : ℝ) (G : ℝ → EuclideanSpace ℝ (Fin 3)) (η : ℝ) :
    printedSelfSimilarSecondOrderRHS ε G η =
      (‖deriv G η‖ / 2) • vec3Cross (G η) (deriv G η) + (ε * ‖deriv G η‖ / G η 0) • e₁ +
        (ε * (1 / η - 2 * deriv G η 0 / G η 0) / ‖deriv G η‖) • deriv G η := by rfl

private noncomputable def selfSimilarAutonomousField
    (p : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (1, p.2.2, (‖p.2.2‖ / 2) • vec3Cross p.2.1 p.2.2 + (‖p.2.2‖ ^ 2 / p.2.1 0) • e₁ +
    (1 / p.1 - 2 * p.2.2 0 / p.2.1 0) • p.2.2)

private lemma contDiffAt_selfSimilarAutonomousField {n : WithTop ℕ∞}
    {p : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : p.1 ≠ 0) (hg0 : p.2.1 0 ≠ 0) (hv : p.2.2 ≠ 0) :
    ContDiffAt ℝ n selfSimilarAutonomousField p := by
  have hg : ContDiffAt ℝ n (fun x : ℝ × _ × _ ↦ x.2.1) p := contDiffAt_fst.comp p contDiffAt_snd
  have hv' : ContDiffAt ℝ n (fun x : ℝ × _ × _ ↦ x.2.2) p := contDiffAt_snd.comp p contDiffAt_snd
  have hgi := contDiffAt_euclidean.mp hg; have hvi := contDiffAt_euclidean.mp hv'
  have hnv := hv'.norm ℝ hv
  have hcr : ContDiffAt ℝ n (fun x : ℝ × _ × _ ↦ vec3Cross x.2.1 x.2.2) p := by
    refine contDiffAt_euclidean.mpr fun i ↦ ?_
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [funext fun x : ℝ × _ × _ ↦ vec3Cross_apply_zero x.2.1 x.2.2]
      exact ((hgi 1).mul (hvi 2)).sub ((hgi 2).mul (hvi 1))
    · rw [funext fun x : ℝ × _ × _ ↦ vec3Cross_apply_one x.2.1 x.2.2]
      exact ((hgi 2).mul (hvi 0)).sub ((hgi 0).mul (hvi 2))
    · rw [funext fun x : ℝ × _ × _ ↦ vec3Cross_apply_two x.2.1 x.2.2]
      exact ((hgi 0).mul (hvi 1)).sub ((hgi 1).mul (hvi 0))
  exact contDiffAt_const.prodMk (hv'.prodMk ((((hnv.div_const 2).smul hcr).add
    (((hnv.pow 2).div (hgi 0) hg0).smul contDiffAt_const)).add
    (((contDiffAt_const.div contDiffAt_fst hq).sub
      ((contDiffAt_const.mul (hvi 0)).div (hgi 0) hg0)).smul hv')))

/-- **Errata counterexample on genuine local solutions**: a `C³` spatial curve `G` solving
`SatisfiesSelfSimilarProfileODE 1 G` near `η = 1` with `G(1) = (1, 0, 2)` and `G'(1) = (0, 0, 2)`
(`‖G'(1)‖ = 2`), where `G''(1) = (4, -2, 2) ≠ printedSelfSimilarSecondOrderRHS 1 G 1`. -/
theorem exists_smooth_selfSimilarProfile_ne_printedRHS :
    ∃ G : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiffAt ℝ 3 G 1 ∧ (∀ᶠ q in nhds (1 : ℝ), SatisfiesSelfSimilarProfileODE 1 G q) ∧
      G 1 = vec3Mk 1 0 2 ∧ deriv G 1 = vec3Mk 0 0 2 ∧ ‖deriv G 1‖ = 2 ∧
      deriv (deriv G) 1 = vec3Mk 4 (-2) 2 ∧
      printedSelfSimilarSecondOrderRHS 1 G 1 = vec3Mk 2 (-2) 1 ∧
      deriv (deriv G) 1 ≠ printedSelfSimilarSecondOrderRHS 1 G 1 := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let x₀ : ℝ × E3 × E3 := (1, vec3Mk 1 0 2, vec3Mk 0 0 2)
  have hv₀_norm : ‖vec3Mk 0 0 2‖ = 2 :=
    (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [norm_sq_vec3]; simp)
  have hv₀_ne : vec3Mk 0 0 2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₀_norm]; norm_num)
  obtain ⟨δ₀, hδ₀, a, r, L, K, _, hPL⟩ := IsPicardLindelof.of_contDiffAt_one
    (contDiffAt_selfSimilarAutonomousField (p := x₀) one_ne_zero (by simp [x₀]) hv₀_ne)
  obtain ⟨α, hα1, hα_d⟩ := (hPL 1).exists_eq_forall_mem_Icc_hasDerivWithinAt
    (Metric.mem_closedBall_self (NNReal.coe_nonneg r))
  have h1_δ₀ : (1 : ℝ) ∈ Set.Ioo (1 - δ₀) (1 + δ₀) := ⟨by linarith, by linarith⟩
  have hα_open : ∀ t ∈ Set.Ioo (1 - δ₀) (1 + δ₀),
      HasDerivAt α (selfSimilarAutonomousField (α t)) t :=
    fun t ht ↦ (hα_d t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hα_q : ∀ t ∈ Set.Ioo (1 - δ₀) (1 + δ₀), (α t).1 = t := fun t ht ↦ by
    have hc : (α t).1 - t = (α 1).1 - 1 := eq_of_convex_hasDerivAt_zero
      (convex_Ioo (1 - δ₀) (1 + δ₀)) (fun τ hτ ↦
        (((ContinuousLinearMap.fst ℝ ℝ (E3 × E3)).hasFDerivAt.comp_hasDerivAt τ
          (hα_open τ hτ)).sub (hasDerivAt_id τ)).congr_deriv (sub_self 1)) ht h1_δ₀
    rw [hα1] at hc; dsimp only [x₀] at hc; linarith
  have hα_cont : ContinuousAt α 1 := (hα_open 1 h1_δ₀).continuousAt
  have h_pos_ev : ∀ᶠ t in nhds (1 : ℝ),
      t ∈ Set.Ioo (1 - δ₀) (1 + δ₀) ∧ 0 < t ∧ 0 < (α t).2.1 0 ∧ (α t).2.2 ≠ 0 := by
    have hc3 : ContinuousAt (fun t ↦ (α t).2.1 0) 1 :=
      ((PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp continuous_snd)).continuousAt.comp
        hα_cont
    have hc4 := (continuous_snd.comp continuous_snd).continuousAt.comp hα_cont
    filter_upwards [Ioo_mem_nhds h1_δ₀.1 h1_δ₀.2, Ioi_mem_nhds zero_lt_one,
      hc3.preimage_mem_nhds (Ioi_mem_nhds (by simp [hα1, x₀] : (0 : ℝ) < (α 1).2.1 0)),
      hc4.eventually_ne (by simpa [hα1, x₀] using hv₀_ne)] with t h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  rcases Metric.mem_nhds_iff.mp h_pos_ev with ⟨δ, hδ, hball⟩
  let I : Set ℝ := Set.Ioo (1 - δ) (1 + δ)
  have h1I : (1 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  have hI_mem : ∀ t ∈ I,
      t ∈ Set.Ioo (1 - δ₀) (1 + δ₀) ∧ 0 < t ∧ 0 < (α t).2.1 0 ∧ (α t).2.2 ≠ 0 := fun t ht ↦
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  let G : ℝ → E3 := fun t ↦ (α t).2.1
  let V : ℝ → E3 := fun t ↦ (α t).2.2
  have hGV : ∀ t ∈ I, HasDerivAt G (V t) t ∧ HasDerivAt V ((‖V t‖ / 2) • vec3Cross (G t) (V t) +
      (‖V t‖ ^ 2 / G t 0) • e₁ + (1 / t - 2 * V t 0 / G t 0) • V t) t := by
    intro t ht; obtain ⟨ht0, _, _, _⟩ := hI_mem t ht
    have hd2 :=
      (ContinuousLinearMap.snd ℝ ℝ (E3 × E3)).hasFDerivAt.comp_hasDerivAt t (hα_open t ht0)
    have hdV : HasDerivAt V ((selfSimilarAutonomousField (α t)).2.2) t :=
      (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t hd2
    dsimp only [selfSimilarAutonomousField] at hdV; rw [hα_q t ht0] at hdV
    exact ⟨(ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t hd2, hdV⟩
  have hα_deq : Set.EqOn (fun t ↦ selfSimilarAutonomousField (α t)) (deriv α) I :=
    fun t ht ↦ (hα_open t (hI_mem t ht).1).deriv.symm
  have hα_cd : ∀ k : ℕ, ContDiffOn ℝ k α I := fun k ↦ by
    induction k with
    | zero => exact contDiffOn_zero.mpr fun t ht ↦
        (hα_open t (hI_mem t ht).1).continuousAt.continuousWithinAt
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun t ht ↦ (hα_open t (hI_mem t ht).1).differentiableAt.differentiableWithinAt,
        by simp, ContDiffOn.congr (f := fun t ↦ selfSimilarAutonomousField (α t)) ?_ hα_deq.symm⟩
      intro t ht; obtain ⟨ht0, htp, hg0p, hvn⟩ := hI_mem t ht
      exact ((contDiffAt_selfSimilarAutonomousField (n := k) (by rw [hα_q t ht0]; exact htp.ne')
        hg0p.ne' hvn).comp t (ih.contDiffAt (Ioo_mem_nhds ht.1 ht.2))).contDiffWithinAt
  have hG_cd3 : ContDiffAt ℝ 3 G 1 :=
    ((ContinuousLinearMap.fst ℝ E3 E3).contDiff.comp
      (ContinuousLinearMap.snd ℝ ℝ (E3 × E3)).contDiff).contDiffAt.comp 1
      (by simpa using (hα_cd 3).contDiffAt (Ioo_mem_nhds h1I.1 h1I.2))
  have hy_zero : ∀ t ∈ I, (1 / 2 : ℝ) * inner ℝ (G t) (V t) - (t / 2) * ‖V t‖ ^ 2 = 0 := by
    intro t ht
    let z : ℝ → ℝ := fun q ↦
      ((1 / 2 : ℝ) * inner ℝ (G q) (V q) - (q / 2) * ‖V q‖ ^ 2) * (G q 0) ^ 2 / q
    have hz_c : z t = z 1 := eq_of_convex_hasDerivAt_zero (convex_Ioo _ _) (fun q hq ↦ by
      obtain ⟨_, hqp, hg0p, _⟩ := hI_mem q hq; obtain ⟨hdG, hdV⟩ := hGV q hq
      have hg0_ne : G q 0 ≠ 0 := hg0p.ne'
      let W := (‖V q‖ / 2) • vec3Cross (G q) (V q) + (‖V q‖ ^ 2 / G q 0) • e₁ +
        (1 / q - 2 * V q 0 / G q 0) • V q
      change HasDerivAt V W q at hdV
      have hd_in : HasDerivAt (fun u ↦ inner ℝ (G u) (V u)) (inner ℝ (G q) W + ‖V q‖ ^ 2) q :=
        (hdG.inner ℝ hdV).congr_deriv (by rw [real_inner_self_eq_norm_sq, add_comm])
      have hd_y :=
        (hd_in.const_mul (1 / 2 : ℝ)).sub (((hasDerivAt_id q).div_const 2).mul hdV.norm_sq)
      have hd_g0sq : HasDerivAt (fun u ↦ G u 0 ^ 2) (2 * G q 0 * V q 0) q :=
        ((hasDerivAt_vec3_apply hdG 0).pow 2).congr_deriv (by push_cast; ring)
      have hGW : inner ℝ (G q) W =
          ‖V q‖ ^ 2 + (1 / q - 2 * V q 0 / G q 0) * inner ℝ (G q) (V q) := by
        dsimp only [W]; rw [inner_add_right, inner_add_right, real_inner_smul_right,
          inner_vec3Cross_self_left, mul_zero, zero_add, real_inner_smul_right,
          inner_vec3_e₁_right, real_inner_smul_right, div_mul_cancel₀ _ hg0_ne]
      have hVW : inner ℝ (V q) W = ‖V q‖ ^ 2 * (1 / q - V q 0 / G q 0) := by
        dsimp only [W]; rw [inner_add_right, inner_add_right, real_inner_smul_right,
          inner_vec3Cross_self_right, mul_zero, zero_add, real_inner_smul_right,
          inner_vec3_e₁_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hg0_ne]; ring
      refine ((hd_y.mul hd_g0sq).div (hasDerivAt_id q) hqp.ne').congr_deriv ?_
      dsimp only [id, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
      rw [hGW, hVW]; field_simp [hqp.ne', hg0_ne]; ring) ht h1I
    have hz1 : z 1 = 0 := by
      dsimp only [z, G, V]; rw [hα1]; dsimp only [x₀]; rw [hv₀_norm, inner_vec3]; simp; ring
    obtain ⟨_, htp, hg0p, _⟩ := hI_mem t ht
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp (hz1 ▸ hz_c)).resolve_right htp.ne')).resolve_right
      (pow_ne_zero 2 hg0p.ne')
  have hode_ev : ∀ᶠ q in nhds (1 : ℝ), SatisfiesSelfSimilarProfileODE 1 G q := by
    filter_upwards [Ioo_mem_nhds h1I.1 h1I.2] with t ht
    obtain ⟨_, _, hg0p, hvn⟩ := hI_mem t ht; obtain ⟨hdG, hdV⟩ := hGV t ht
    have hg0_ne : G t 0 ≠ 0 := hg0p.ne'
    have hdV_eq : deriv (deriv G) t = (‖V t‖ / 2) • vec3Cross (G t) (V t) +
        (‖V t‖ ^ 2 / G t 0) • e₁ + (1 / t - 2 * V t 0 / G t 0) • V t := by
      have hev : deriv G =ᶠ[nhds t] V := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with q hq using (hGV q hq).1.deriv
      rw [hev.deriv_eq, hdV.deriv]
    rw [satisfiesSelfSimilarProfileODE_iff, hdG.deriv, hdV_eq]
    let d := ((1 / 2 : ℝ) • G t - (t / 2) • V t) -
      ((‖V t‖ ^ 3)⁻¹ • vec3Cross (V t) ((‖V t‖ / 2) • vec3Cross (G t) (V t) +
          (‖V t‖ ^ 2 / G t 0) • e₁ + (1 / t - 2 * V t 0 / G t 0) • V t) -
        (1 / (G t 0 * ‖V t‖)) • vec3Cross (V t) e₁)
    suffices hd0 : d = 0 from sub_eq_zero.mp hd0
    have hnv : ‖V t‖ ≠ 0 := norm_ne_zero_iff.mpr hvn
    have hin_d : inner ℝ d (V t) = 0 := by
      dsimp only [d]; rw [inner_sub_left, inner_sub_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
        inner_self_vec3Cross_left, mul_zero, real_inner_smul_left, inner_self_vec3Cross_left,
        mul_zero, sub_zero, sub_zero]; exact hy_zero t ht
    have hcr_d : vec3Cross d (V t) = 0 := by
      simp +zetaDelta only [vec3Cross_sub_left, vec3Cross_add_left, vec3Cross_add_right,
        vec3Cross_smul_left, vec3Cross_smul_right, vec3Cross_self, smul_zero, add_zero, sub_zero,
        vec3Cross_vec3Cross_left, vec3Cross_vec3Cross_right, real_inner_self_eq_norm_sq,
        inner_vec3_e₁_left]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul]
      dsimp only [G, V] at hnv hg0_ne; field_simp [hnv, hg0_ne]; ring
    have hlag := norm_sq_vec3Cross d (V t)
    rw [hcr_d, norm_zero, zero_pow two_ne_zero, hin_d, zero_pow two_ne_zero, sub_zero] at hlag
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hlag.symm).resolve_right
      (pow_ne_zero 2 hnv)))
  have hG1 : G 1 = vec3Mk 1 0 2 := by dsimp only [G]; rw [hα1]
  have hdG1 : deriv G 1 = vec3Mk 0 0 2 := by rw [(hGV 1 h1I).1.deriv]; dsimp only [V]; rw [hα1]
  have hd2G1 : deriv (deriv G) 1 = vec3Mk 4 (-2) 2 := by
    rw [deriv_deriv_selfSimilarProfile_eq hG_cd3 hode_ev (by rw [hdG1]; exact hv₀_ne)
      (by simp [hG1]) one_ne_zero, hG1, hdG1, hv₀_norm]; apply vec3_ext <;> simp; norm_num
  have hpr1 : printedSelfSimilarSecondOrderRHS 1 G 1 = vec3Mk 2 (-2) 1 := by
    rw [printedSelfSimilarSecondOrderRHS_def, hG1, hdG1, hv₀_norm]; apply vec3_ext <;> simp
  refine ⟨G, hG_cd3, hode_ev, hG1, hdG1, by rw [hdG1, hv₀_norm], hd2G1, hpr1, ?_⟩
  rw [hd2G1, hpr1]; intro h; have h0 := congrArg (fun v : E3 ↦ v 0) h; simp at h0

end SelfSimilarProfile

end Papers.arxiv_2305_08613

end
