module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Parzer, Clemens Kirisits, and Otmar Scherzer, "Uncertainty Quantification for Scale-Space
Blob Detection", arXiv:2307.15489 (arXiv:2307.15489v1, 2023-07-28 preprint),
https://arxiv.org/abs/2307.15489. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2307_15489.ContinuousScaleSpace

/-!
# Prototypical Gaussian Blob and Scale-Normalized Extremum Analysis

Formalization of Example `\label{ex:prototypical_blob}` from Parzer, Kirisits, and Scherzer,
*Uncertainty Quantification for Scale-Space Blob Detection* (`arXiv:2307.15489v1`):

* the prototypical 2D symmetrical Gaussian blob `prototypicalBlob m s` and its heat-kernel
  identification `TauCeti.heatKernel (s / 2) (x - m)`;
* exact scale-space evolution `scaleSpaceRep (prototypicalBlob m s) x t =`
  `prototypicalBlob m (s + t) x`, half-heat PDE satisfaction, and classical Neumann scale-space
  verification on `ℝ²`;
* explicit scale-normalized Laplacian `normLaplacian_prototypicalBlob`, unique global minimizer
  `(m, s)` on `ℝ² × [0, ∞)`, unique interior local minimizer `(m, s)` on `ℝ² × (0, ∞)`, and
  comparison with the `(m, 0)` global and local minimizer of the unnormalized Laplacian;
* compiling disproofs for the two `ex:prototypical_blob` discrepancies (`2(s + t)²` denominator
  and boundary local minimizers `(x, 0)` with `‖x - m‖² > 2 s`).

## Main declarations

* `Papers.«arxiv-2307.15489».prototypicalBlob`,
  `Papers.«arxiv-2307.15489».prototypicalBlob_def`,
  `Papers.«arxiv-2307.15489».prototypicalBlob_pos`,
  `Papers.«arxiv-2307.15489».prototypicalBlob_eq_heatKernel`.
* `Papers.«arxiv-2307.15489».scaleSpaceRep_prototypicalBlob`,
  `Papers.«arxiv-2307.15489».scaleSpaceRep_prototypicalBlob_of_nonneg`,
  `Papers.«arxiv-2307.15489».prototypicalBlob_solves_half_heat`,
  `Papers.«arxiv-2307.15489».isClassicalNeumannScaleSpace_prototypicalBlob`.
* `Papers.«arxiv-2307.15489».normLaplacian_prototypicalBlob`,
  `Papers.«arxiv-2307.15489».prototypicalBlob_normLaplacian_strictGlobalMin`,
  `Papers.«arxiv-2307.15489».prototypicalBlob_normLaplacian_unique_localMin_Ioi`,
  `Papers.«arxiv-2307.15489».prototypicalBlob_unnormalized_laplacian_min`,
  `Papers.«arxiv-2307.15489».prototypicalBlob_unnormalized_laplacian_unique_localMin`.
* `Papers.«arxiv-2307.15489».erratum_prototypicalBlob_normLaplacian_ne`,
  `Papers.«arxiv-2307.15489».erratum_prototypicalBlob_boundary_isLocalMinOn`.

## Source correspondence

* Example `\label{ex:prototypical_blob}` (lines 336–350):
  `Papers.«arxiv-2307.15489».prototypicalBlob`,
  `Papers.«arxiv-2307.15489».scaleSpaceRep_prototypicalBlob`,
  `Papers.«arxiv-2307.15489».normLaplacian_prototypicalBlob`,
  `Papers.«arxiv-2307.15489».prototypicalBlob_normLaplacian_strictGlobalMin`,
  `Papers.«arxiv-2307.15489».prototypicalBlob_normLaplacian_unique_localMin_Ioi`,
  `Papers.«arxiv-2307.15489».prototypicalBlob_unnormalized_laplacian_min`,
  `Papers.«arxiv-2307.15489».prototypicalBlob_unnormalized_laplacian_unique_localMin`,
  `Papers.«arxiv-2307.15489».erratum_prototypicalBlob_normLaplacian_ne`,
  `Papers.«arxiv-2307.15489».erratum_prototypicalBlob_boundary_isLocalMinOn`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_15489

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped Convolution ContDiff

/-- The prototypical symmetrical Gaussian blob in `ℝ²` with center `m` and size `s`:
`f(x) = (2 π s)⁻¹ exp(-‖x - m‖² / (2 s))`. -/
def prototypicalBlob (m : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi * s)⁻¹ * Real.exp (-‖x - m‖ ^ 2 / (2 * s))

/-- Unfolding identity for `prototypicalBlob`. -/
theorem prototypicalBlob_def (m : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    prototypicalBlob m s x = (2 * Real.pi * s)⁻¹ * Real.exp (-‖x - m‖ ^ 2 / (2 * s)) :=
  rfl

/-- Positivity of `prototypicalBlob` for positive blob size `0 < s`. -/
theorem prototypicalBlob_pos (m : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 < prototypicalBlob m s x := by
  rw [prototypicalBlob_def]
  positivity

/-- Identification of the prototypical Gaussian blob with the 2D heat kernel at time `s / 2`:
`prototypicalBlob m s x = TauCeti.heatKernel (s / 2) (x - m)`. -/
theorem prototypicalBlob_eq_heatKernel (m : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    prototypicalBlob m s x = TauCeti.heatKernel (s / 2) (x - m) := by
  rw [prototypicalBlob_def, heatKernel_two_dim_half]

/-- The scale-space representation of the prototypical blob at positive time `0 < t` is the
broadened blob `prototypicalBlob m (s + t) x`. -/
theorem scaleSpaceRep_prototypicalBlob (m : EuclideanSpace ℝ (Fin 2)) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin 2)) :
    scaleSpaceRep (prototypicalBlob m s) x t = prototypicalBlob m (s + t) x := by
  rw [scaleSpaceRep_of_pos ht, convolution_def]
  have heq :
      (∫ y : EuclideanSpace ℝ (Fin 2),
          ContinuousLinearMap.lsmul ℝ ℝ (TauCeti.heatKernel (t / 2) y)
            (prototypicalBlob m s (x - y))) =
        (TauCeti.heatKernel (t / 2) ⋆
          (TauCeti.heatKernel (s / 2) : EuclideanSpace ℝ (Fin 2) → ℝ)) (x - m) := by
    rw [convolution_def]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, prototypicalBlob_eq_heatKernel,
      sub_right_comm]
  rw [heq, TauCeti.heatKernel_convolution_heatKernel (half_pos ht) (half_pos hs),
    prototypicalBlob_eq_heatKernel]
  ring_nf

/-- For all `0 ≤ t`, `scaleSpaceRep (prototypicalBlob m s) x t = prototypicalBlob m (s + t) x`. -/
theorem scaleSpaceRep_prototypicalBlob_of_nonneg (m : EuclideanSpace ℝ (Fin 2)) {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    scaleSpaceRep (prototypicalBlob m s) x t = prototypicalBlob m (s + t) x := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp [scaleSpaceRep_zero]
  · exact scaleSpaceRep_prototypicalBlob m hs ht' x

/-- The broadened prototypical blob `u(x, t) = prototypicalBlob m (s + t) x` solves the
half-heat equation `∂_t u(x, t) = (1 / 2) Δ_x u(x, t)` for `0 < s` and `0 ≤ t`. -/
theorem prototypicalBlob_solves_half_heat (m : EuclideanSpace ℝ (Fin 2)) {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun τ ↦ prototypicalBlob m (s + τ) x)
      ((1 / 2 : ℝ) * Δ (fun y ↦ prototypicalBlob m (s + t) y) x) t := by
  have hst : 0 < (s + t) / 2 := by linarith
  have hheat := TauCeti.hasDerivAt_heatKernel hst (x - m)
  have hhalf : HasDerivAt (fun τ : ℝ ↦ (s + τ) / 2) (1 / 2 : ℝ) t := by
    simpa [one_div] using ((hasDerivAt_id t).const_add s).div_const (2 : ℝ)
  have hcomp := hheat.comp t hhalf
  dsimp only [Function.comp_def] at hcomp
  have hfun : (fun τ ↦ prototypicalBlob m (s + τ) x) =
      fun τ ↦ TauCeti.heatKernel ((s + τ) / 2) (x - m) := by
    ext τ
    exact prototypicalBlob_eq_heatKernel m (s + τ) x
  have hlap : Δ (fun y ↦ prototypicalBlob m (s + t) y) x =
      Δ (TauCeti.heatKernel ((s + t) / 2) : EuclideanSpace ℝ (Fin 2) → ℝ) (x - m) := by
    have h1 : (fun y ↦ prototypicalBlob m (s + t) y) =
        fun y ↦ TauCeti.heatKernel ((s + t) / 2) (y + (-m)) := by
      ext y
      rw [prototypicalBlob_eq_heatKernel, sub_eq_add_neg]
    rw [h1]
    have htr := congrFun (TauCeti.laplacian_comp_add_right
      (TauCeti.heatKernel ((s + t) / 2) : EuclideanSpace ℝ (Fin 2) → ℝ) (-m)) x
    rw [htr, sub_eq_add_neg]
  rw [hfun, hlap, mul_comm]
  exact hcomp

/-- On `Ω = ⊤` (`ℝ²`, empty boundary), `u(x, t) = prototypicalBlob m (s + t) x` is a classical
Neumann scale-space solution with initial datum `prototypicalBlob m s`. -/
theorem isClassicalNeumannScaleSpace_prototypicalBlob (m : EuclideanSpace ℝ (Fin 2))
    {s : ℝ} (hs : 0 < s) :
    IsClassicalNeumannScaleSpace ⊤ (fun _ ↦ EuclideanSpace.single 0 1)
      (prototypicalBlob m s) (fun x t ↦ prototypicalBlob m (s + t) x) where
  smooth_on := by
    have hpos : ∀ p ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin 2))).carrier ×ˢ Set.Ioi (0 : ℝ),
        2 * Real.pi * (s + p.2) ≠ 0 := fun p hp ↦ by
      have : 0 < s + p.2 := add_pos hs hp.2
      positivity
    have h1 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (2 * Real.pi * (s + p.2))⁻¹)
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))).carrier ×ˢ Set.Ioi (0 : ℝ)) :=
      ContDiffOn.inv ((contDiff_const.mul (contDiff_const.add contDiff_snd)).contDiffOn) hpos
    have h2 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        Real.exp (-‖p.1 - m‖ ^ 2 / (2 * (s + p.2))))
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))).carrier ×ˢ Set.Ioi (0 : ℝ)) := by
      refine ContDiffOn.exp ?_
      refine ContDiffOn.div ?_ ?_ (fun p hp ↦ by have : 0 < s + p.2 := add_pos hs hp.2; positivity)
      · exact (((contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_const)).neg).contDiffOn
      · exact (contDiff_const.mul (contDiff_const.add contDiff_snd)).contDiffOn
    exact h1.mul h2
  pde := fun x _ t ht ↦ prototypicalBlob_solves_half_heat m hs ht.le x
  initial_eq := fun x _ ↦ by simp [add_zero]
  initial_tendsto := fun x _ ↦ by
    have hlin : ContinuousAt (fun τ : ℝ ↦ 2 * Real.pi * (s + τ)) 0 := by fun_prop
    have hlin2 : ContinuousAt (fun τ : ℝ ↦ 2 * (s + τ)) 0 := by fun_prop
    have h1 : ContinuousAt (fun τ : ℝ ↦ (2 * Real.pi * (s + τ))⁻¹) 0 := hlin.inv₀ (by positivity)
    have h2 : ContinuousAt (fun τ : ℝ ↦ Real.exp (-‖x - m‖ ^ 2 / (2 * (s + τ)))) 0 :=
      Real.continuous_exp.continuousAt.comp (continuousAt_const.div hlin2 (by positivity))
    have hmul : ContinuousAt (fun τ : ℝ ↦ prototypicalBlob m (s + τ) x) 0 := h1.mul h2
    simpa only [add_zero] using hmul.tendsto.mono_left nhdsWithin_le_nhds
  normal_unit := by simp
  neumann := by simp

private lemma laplacian_prototypicalBlob (m : EuclideanSpace ℝ (Fin 2))
    {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    Δ (fun y ↦ prototypicalBlob m (s + t) y) x =
      ((‖x - m‖ ^ 2 - 2 * (s + t)) / (s + t) ^ 2) * prototypicalBlob m (s + t) x := by
  have hst : 0 < s + t := by linarith
  have h1 : (fun y ↦ prototypicalBlob m (s + t) y) =
      fun y ↦ TauCeti.heatKernel ((s + t) / 2) (y + (-m)) := by
    ext y
    rw [prototypicalBlob_eq_heatKernel, sub_eq_add_neg]
  have htr := congrFun (TauCeti.laplacian_comp_add_right
    (TauCeti.heatKernel ((s + t) / 2) : EuclideanSpace ℝ (Fin 2) → ℝ) (-m)) x
  rw [h1, htr, TauCeti.laplacian_heatKernel, finrank_euclideanSpace_fin,
    ← sub_eq_add_neg, ← prototypicalBlob_eq_heatKernel]
  have hcoef : ‖x - m‖ ^ 2 / (4 * ((s + t) / 2) ^ 2) - (2 : ℕ) / (2 * ((s + t) / 2)) =
      (‖x - m‖ ^ 2 - 2 * (s + t)) / (s + t) ^ 2 := by
    field_simp
    ring
  rw [hcoef]

/-- Explicit formula for the scale-normalized Laplacian of the broadened prototypical blob:
`normLaplacian (fun x t ↦ prototypicalBlob m (s + t) x) x t =`
`t * ((‖x - m‖ ^ 2 - 2 * (s + t)) / (s + t) ^ 2) * prototypicalBlob m (s + t) x`. -/
theorem normLaplacian_prototypicalBlob (m : EuclideanSpace ℝ (Fin 2))
    {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    normLaplacian (fun x t ↦ prototypicalBlob m (s + t) x) x t =
      t * ((‖x - m‖ ^ 2 - 2 * (s + t)) / (s + t) ^ 2) * prototypicalBlob m (s + t) x := by
  rw [normLaplacian_def, laplacian_prototypicalBlob m hs x ht, mul_assoc]

/-- Non-equality showing that inserting an extra factor of `2` into the `(s + t) ^ 2`
denominator of `normLaplacian` for the broadened prototypical blob fails at `(m, t)` for all
`s > 0` and `t > 0`. -/
theorem erratum_prototypicalBlob_normLaplacian_ne (m : EuclideanSpace ℝ (Fin 2))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    normLaplacian (fun x τ ↦ prototypicalBlob m (s + τ) x) m t ≠
      t * ((‖m - m‖ ^ 2 - 2 * (s + t)) / (2 * (s + t) ^ 2)) * prototypicalBlob m (s + t) m := by
  rw [normLaplacian_prototypicalBlob m hs m ht.le]
  have hpos : 0 < prototypicalBlob m (s + t) m := prototypicalBlob_pos m (add_pos hs ht) m
  have hst : 0 < s + t := add_pos hs ht
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_sub]
  intro heq
  have h1 := mul_right_cancel₀ hpos.ne' heq
  have h2 := mul_left_cancel₀ ht.ne' h1
  field_simp [hst.ne'] at h2
  linarith

private lemma radial_normLaplacian_aux {r : ℝ} (hr : 0 ≤ r) :
    -1 ≤ (r - 1) * Real.exp (-r) ∧ (0 < r → -1 < (r - 1) * Real.exp (-r)) := by
  have hexp := Real.add_one_le_exp r
  have hpos := Real.exp_pos (-r)
  have h1 : (r - 1) * Real.exp (-r) + 1 = Real.exp (-r) * (r - 1 + Real.exp r) := by
    rw [mul_add, mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring
  constructor
  · have hge : 0 ≤ Real.exp (-r) * (r - 1 + Real.exp r) :=
      mul_nonneg hpos.le (by linarith)
    linarith
  · intro hrpos
    have hgt : 0 < Real.exp (-r) * (r - 1 + Real.exp r) :=
      mul_pos hpos (by linarith)
    linarith

private lemma scale_normLaplacian_aux {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    -(1 / (4 * Real.pi * s)) ≤ -(t / (Real.pi * (s + t) ^ 2)) ∧
      (t ≠ s → -(1 / (4 * Real.pi * s)) < -(t / (Real.pi * (s + t) ^ 2))) := by
  have hst : 0 < s + t := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiff : 1 / (4 * Real.pi * s) - t / (Real.pi * (s + t) ^ 2) =
      (s - t) ^ 2 / (4 * Real.pi * s * (s + t) ^ 2) := by
    field_simp
    ring
  constructor
  · have hnn : 0 ≤ (s - t) ^ 2 / (4 * Real.pi * s * (s + t) ^ 2) := by positivity
    linarith
  · intro hne
    have hpos : 0 < (s - t) ^ 2 / (4 * Real.pi * s * (s + t) ^ 2) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)) (by positivity)
    linarith

private lemma normLaplacian_prototypicalBlob_eq_radial (m : EuclideanSpace ℝ (Fin 2))
    {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    normLaplacian (fun x t ↦ prototypicalBlob m (s + t) x) x t =
      (t / (Real.pi * (s + t) ^ 2)) *
        ((‖x - m‖ ^ 2 / (2 * (s + t)) - 1) * Real.exp (-‖x - m‖ ^ 2 / (2 * (s + t)))) := by
  have hst : 0 < s + t := by linarith
  rw [normLaplacian_prototypicalBlob m hs x ht, prototypicalBlob_def]
  field_simp

private lemma laplacian_prototypicalBlob_eq_radial (m : EuclideanSpace ℝ (Fin 2))
    {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    Δ (fun y ↦ prototypicalBlob m (s + t) y) x =
      (1 / (Real.pi * (s + t) ^ 2)) *
        ((‖x - m‖ ^ 2 / (2 * (s + t)) - 1) * Real.exp (-‖x - m‖ ^ 2 / (2 * (s + t)))) := by
  have hst : 0 < s + t := by linarith
  rw [laplacian_prototypicalBlob m hs x ht, prototypicalBlob_def]
  field_simp

/-- On `ℝ² × [0, ∞)`, `(m, s)` is the **unique global minimizer** of the scale-normalized
Laplacian of the prototypical Gaussian blob. -/
theorem prototypicalBlob_normLaplacian_strictGlobalMin
    (m : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    IsMinOn
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          normLaplacian (fun y τ ↦ prototypicalBlob m (s + τ) y) p.1 p.2)
        (Set.univ ×ˢ Set.Ici (0 : ℝ)) (m, s) ∧
      ∀ p ∈ Set.univ ×ˢ Set.Ici (0 : ℝ), p ≠ (m, s) →
        normLaplacian (fun y τ ↦ prototypicalBlob m (s + τ) y) m s <
          normLaplacian (fun y τ ↦ prototypicalBlob m (s + τ) y) p.1 p.2 := by
  have hms : normLaplacian (fun y τ ↦ prototypicalBlob m (s + τ) y) m s =
      -(1 / (4 * Real.pi * s)) := by
    rw [normLaplacian_prototypicalBlob_eq_radial m hs m hs.le]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, zero_sub, neg_zero, Real.exp_zero, mul_one, mul_neg]
    field_simp
    ring
  have hstrict : ∀ p ∈ Set.univ ×ˢ Set.Ici (0 : ℝ), p ≠ (m, s) →
      normLaplacian (fun y τ ↦ prototypicalBlob m (s + τ) y) m s <
        normLaplacian (fun y τ ↦ prototypicalBlob m (s + τ) y) p.1 p.2 := by
    rintro ⟨x, t⟩ ⟨_, ht⟩ hne
    change 0 ≤ t at ht
    rw [hms, normLaplacian_prototypicalBlob_eq_radial m hs x ht]
    let r := ‖x - m‖ ^ 2 / (2 * (s + t))
    have hst : 0 < s + t := by linarith
    have hr : 0 ≤ r := by positivity
    obtain ⟨hr₁, hr₂⟩ := radial_normLaplacian_aux hr
    obtain ⟨ht₁, ht₂⟩ := scale_normLaplacian_aux hs ht
    rcases ht.eq_or_lt with rfl | htpos
    · simp only [zero_div, zero_mul]
      exact neg_lt_zero.mpr (by positivity)
    · have hcpos : 0 < t / (Real.pi * (s + t) ^ 2) := by positivity
      have h1 : -(t / (Real.pi * (s + t) ^ 2)) ≤
          (t / (Real.pi * (s + t) ^ 2)) *
            ((r - 1) * Real.exp (-‖x - m‖ ^ 2 / (2 * (s + t)))) := by
        rw [neg_div]
        simpa [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hr₁ hcpos.le
      by_cases hxm : x = m
      · have hts : t ≠ s := fun h ↦ hne (Prod.ext hxm h)
        exact (ht₂ hts).trans_le h1
      · have hrpos : 0 < r :=
          div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxm))) (by positivity)
        have h2 : -(t / (Real.pi * (s + t) ^ 2)) <
            (t / (Real.pi * (s + t) ^ 2)) *
              ((r - 1) * Real.exp (-‖x - m‖ ^ 2 / (2 * (s + t)))) := by
          rw [neg_div]
          simpa [mul_neg, mul_one] using mul_lt_mul_of_pos_left (hr₂ hrpos) hcpos
        exact ht₁.trans_lt h2
  refine ⟨fun p hp ↦ ?_, hstrict⟩
  by_cases h : p = (m, s)
  · simp [h]
  · exact (hstrict p hp h).le

/-- On `ℝ² × [0, ∞)`, every boundary point `(x, 0)` satisfying `2 * s < ‖x - m‖ ^ 2` is a
(non-strict) local minimizer of `normLaplacian` for the broadened prototypical blob, distinct
from `(m, s)`. -/
theorem erratum_prototypicalBlob_boundary_isLocalMinOn
    (m : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 2 * s < ‖x - m‖ ^ 2) :
    (x, (0 : ℝ)) ∈ Set.univ ×ˢ Set.Ici (0 : ℝ) ∧
      (x, (0 : ℝ)) ≠ (m, s) ∧
      IsLocalMinOn
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          normLaplacian (fun y τ ↦ prototypicalBlob m (s + τ) y) p.1 p.2)
        (Set.univ ×ˢ Set.Ici (0 : ℝ)) (x, 0) := by
  refine ⟨⟨Set.mem_univ x, (le_rfl : (0 : ℝ) ∈ Set.Ici 0)⟩,
    fun h ↦ by linarith [Prod.ext_iff.mp h], ?_⟩
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ‖p.1 - m‖ ^ 2 - 2 * (s + p.2)) := by fun_prop
  have hpos0 : 0 < ‖x - m‖ ^ 2 - 2 * (s + 0) := by linarith
  have hev : ∀ᶠ p : EuclideanSpace ℝ (Fin 2) × ℝ in 𝓝 (x, (0 : ℝ)),
      0 < ‖p.1 - m‖ ^ 2 - 2 * (s + p.2) :=
    (hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos0))
  refine (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.mono ?_
  rintro ⟨y, τ⟩ ⟨hdiff, _, hτ⟩
  change 0 ≤ τ at hτ
  dsimp only
  have h0 : normLaplacian (fun z σ ↦ prototypicalBlob m (s + σ) z) x 0 = 0 := by
    simp [normLaplacian_def]
  rw [h0, normLaplacian_prototypicalBlob m hs y hτ]
  have hnum : 0 ≤ ‖y - m‖ ^ 2 - 2 * (s + τ) := hdiff.le
  have hprob : 0 < prototypicalBlob m (s + τ) y := prototypicalBlob_pos m (by linarith) y
  have hst : 0 < s + τ := by linarith
  positivity

private lemma hasDerivAt_radial_aux (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x - 1) * Real.exp (-x)) ((2 - r) * Real.exp (-r)) r := by
  have h := ((hasDerivAt_id r).sub_const 1).mul (hasDerivAt_id r).neg.exp
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply, id_eq]
  ring

private lemma strictMonoOn_radial_aux :
    StrictMonoOn (fun r : ℝ ↦ (r - 1) * Real.exp (-r)) (Set.Icc 0 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 2) (by fun_prop) fun r hr ↦ ?_
  rw [interior_Icc] at hr
  rw [(hasDerivAt_radial_aux r).deriv]
  exact mul_pos (sub_pos.mpr hr.2) (Real.exp_pos _)

private lemma strictAntiOn_radial_aux :
    StrictAntiOn (fun r : ℝ ↦ (r - 1) * Real.exp (-r)) (Set.Ici 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 2) (by fun_prop) fun r hr ↦ ?_
  rw [interior_Ici] at hr
  rw [(hasDerivAt_radial_aux r).deriv]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hr) (Real.exp_pos _)

private lemma neg_div_sq_lt_of_mul_pos {s t t₀ : ℝ} (hs : 0 < s) (ht : 0 < t) (ht₀ : 0 < t₀)
    (hnum : 0 < (t - t₀) * (s ^ 2 - t * t₀)) :
    -(t / (Real.pi * (s + t) ^ 2)) < -(t₀ / (Real.pi * (s + t₀) ^ 2)) := by
  have hst : 0 < s + t := by linarith
  have hst0 : 0 < s + t₀ := by linarith
  have hdiff : t / (Real.pi * (s + t) ^ 2) - t₀ / (Real.pi * (s + t₀) ^ 2) =
      (t - t₀) * (s ^ 2 - t * t₀) / (Real.pi * (s + t) ^ 2 * (s + t₀) ^ 2) := by
    field_simp
    ring
  have hpos : 0 < t / (Real.pi * (s + t) ^ 2) - t₀ / (Real.pi * (s + t₀) ^ 2) := by
    rw [hdiff]
    exact div_pos hnum (by positivity)
  linarith

/-- On `ℝ² × (0, ∞)`, `(m, s)` is the **unique local minimizer** of the scale-normalized
Laplacian of the prototypical Gaussian blob. -/
theorem prototypicalBlob_normLaplacian_unique_localMin_Ioi
    (m : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    IsLocalMinOn
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          normLaplacian (fun y τ ↦ prototypicalBlob m (s + τ) y) p.1 p.2)
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (m, s) ∧
      ∀ p ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ),
        IsLocalMinOn
            (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
              normLaplacian (fun y τ ↦ prototypicalBlob m (s + τ) y) q.1 q.2)
            (Set.univ ×ˢ Set.Ioi (0 : ℝ)) p →
          p = (m, s) := by
  let g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun p ↦ normLaplacian (fun y τ ↦ prototypicalBlob m (s + τ) y) p.1 p.2
  refine ⟨?_, ?_⟩
  · exact eventually_nhdsWithin_of_forall fun (p : EuclideanSpace ℝ (Fin 2) × ℝ)
        (hp : p ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)) ↦
      (prototypicalBlob_normLaplacian_strictGlobalMin m hs).1 ⟨hp.1, hp.2.le⟩
  · rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩ hloc
    change 0 < t₀ at ht₀
    have hopen : IsOpen (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
      (isOpen_univ : IsOpen (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))).prod isOpen_Ioi
    have hnhds : ∀ᶠ p in 𝓝 (x₀, t₀), g (x₀, t₀) ≤ g p :=
      hloc.isLocalMin (hopen.mem_nhds ⟨Set.mem_univ x₀, ht₀⟩)
    by_cases hxm : x₀ = m
    · subst x₀
      by_cases hts : t₀ = s
      · exact congrArg (m, ·) hts
      · exfalso
        have htline : Tendsto (fun t : ℝ ↦ (m, t)) (𝓝 t₀) (𝓝 (m, t₀)) := by
          rw [nhds_prod_eq]
          exact (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ m) (𝓝 t₀) (𝓝 m)).prodMk tendsto_id
        have ht_ev : ∀ᶠ t in 𝓝 t₀, g (m, t₀) ≤ g (m, t) := htline.eventually hnhds
        rcases lt_or_gt_of_ne hts with hlt | hgt
        · obtain ⟨t, hle, ht_lo, ht_hi⟩ :=
            ((ht_ev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hlt)).exists
          have ht_pos : 0 < t := ht₀.trans ht_lo
          have hval : g (m, t) < g (m, t₀) := by
            simp only [g, normLaplacian_prototypicalBlob_eq_radial m hs m ht_pos.le,
              normLaplacian_prototypicalBlob_eq_radial m hs m ht₀.le, sub_self, norm_zero, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_sub, neg_zero,
              Real.exp_zero, mul_one, mul_neg]
            exact neg_div_sq_lt_of_mul_pos hs ht_pos ht₀
              (mul_pos (sub_pos.mpr ht_lo) (by nlinarith))
          exact absurd hle (not_le.mpr hval)
        · obtain ⟨t, hle, ht_lo, ht_hi⟩ :=
            ((ht_ev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hgt)).exists
          have ht_pos : 0 < t := hs.trans ht_lo
          have hval : g (m, t) < g (m, t₀) := by
            simp only [g, normLaplacian_prototypicalBlob_eq_radial m hs m ht_pos.le,
              normLaplacian_prototypicalBlob_eq_radial m hs m ht₀.le, sub_self, norm_zero, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_sub, neg_zero,
              Real.exp_zero, mul_one, mul_neg]
            exact neg_div_sq_lt_of_mul_pos hs ht_pos ht₀
              (mul_pos_of_neg_of_neg (sub_neg.mpr ht_hi) (by nlinarith))
          exact absurd hle (not_le.mpr hval)
    · exfalso
      have hxline : Tendsto (fun lam : ℝ ↦ (m + lam • (x₀ - m), t₀)) (𝓝 1) (𝓝 (x₀, t₀)) := by
        have h1 : Tendsto (fun lam : ℝ ↦ m + lam • (x₀ - m)) (𝓝 1)
            (𝓝 (m + (1 : ℝ) • (x₀ - m))) :=
          tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds)
        simp only [one_smul, add_sub_cancel] at h1
        simpa only [nhds_prod_eq] using h1.prodMk
          (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ t₀) (𝓝 1) (𝓝 t₀))
      have hx_ev : ∀ᶠ lam in 𝓝 (1 : ℝ), g (x₀, t₀) ≤ g (m + lam • (x₀ - m), t₀) :=
        hxline.eventually hnhds
      set r₀ := ‖x₀ - m‖ ^ 2 / (2 * (s + t₀))
      have hr₀_pos : 0 < r₀ :=
        div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxm))) (by positivity)
      have hcpos : 0 < t₀ / (Real.pi * (s + t₀) ^ 2) := by positivity
      by_cases hr₀ : r₀ < 2
      · obtain ⟨lam, hle, hlam0, hlam1⟩ :=
          ((hx_ev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT one_pos)).exists
        have hrlam : ‖(m + lam • (x₀ - m)) - m‖ ^ 2 / (2 * (s + t₀)) = lam ^ 2 * r₀ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hlam0.le, mul_pow]
          ring
        have hlt_r : lam ^ 2 * r₀ < r₀ := by
          have hlam2 : lam ^ 2 < 1 := by nlinarith
          nlinarith
        have hmono := strictMonoOn_radial_aux
          ⟨by positivity, by linarith⟩ ⟨hr₀_pos.le, hr₀.le⟩ hlt_r
        have hval : g (m + lam • (x₀ - m), t₀) < g (x₀, t₀) := by
          simp only [g, normLaplacian_prototypicalBlob_eq_radial m hs _ ht₀.le]
          rw [neg_div, neg_div, hrlam]
          exact mul_lt_mul_of_pos_left hmono hcpos
        exact absurd hle (not_le.mpr hval)
      · push Not at hr₀
        obtain ⟨lam, hle, hlam1⟩ :=
          ((hx_ev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))).and
            self_mem_nhdsWithin).exists
        have hrlam : ‖(m + lam • (x₀ - m)) - m‖ ^ 2 / (2 * (s + t₀)) = lam ^ 2 * r₀ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (zero_lt_one.trans hlam1).le,
            mul_pow]
          ring
        have hgt_r : r₀ < lam ^ 2 * r₀ := by
          have hlam2 : 1 < lam ^ 2 := by nlinarith
          nlinarith
        have hanti := strictAntiOn_radial_aux hr₀ (hr₀.trans hgt_r.le) hgt_r
        have hval : g (m + lam • (x₀ - m), t₀) < g (x₀, t₀) := by
          simp only [g, normLaplacian_prototypicalBlob_eq_radial m hs _ ht₀.le]
          rw [neg_div, neg_div, hrlam]
          exact mul_lt_mul_of_pos_left hanti hcpos
        exact absurd hle (not_le.mpr hval)

/-- On `ℝ² × [0, ∞)`, `(m, 0)` is the **unique global minimizer** of the unnormalized Laplacian
`Δ_x (prototypicalBlob m (s + t)) x`. -/
theorem prototypicalBlob_unnormalized_laplacian_min
    (m : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    IsMinOn
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          Δ (fun y ↦ prototypicalBlob m (s + p.2) y) p.1)
        (Set.univ ×ˢ Set.Ici (0 : ℝ)) (m, 0) ∧
      ∀ p ∈ Set.univ ×ˢ Set.Ici (0 : ℝ), p ≠ (m, 0) →
        Δ (fun y ↦ prototypicalBlob m (s + 0) y) m <
          Δ (fun y ↦ prototypicalBlob m (s + p.2) y) p.1 := by
  have hm0 : Δ (fun y ↦ prototypicalBlob m (s + 0) y) m = -(1 / (Real.pi * s ^ 2)) := by
    rw [laplacian_prototypicalBlob_eq_radial m hs m le_rfl]
    simp [add_zero]
  have hstrict : ∀ p ∈ Set.univ ×ˢ Set.Ici (0 : ℝ), p ≠ (m, 0) →
      Δ (fun y ↦ prototypicalBlob m (s + 0) y) m <
        Δ (fun y ↦ prototypicalBlob m (s + p.2) y) p.1 := by
    rintro ⟨x, t⟩ ⟨_, ht⟩ hne
    change 0 ≤ t at ht
    rw [hm0, laplacian_prototypicalBlob_eq_radial m hs x ht]
    let r := ‖x - m‖ ^ 2 / (2 * (s + t))
    have hst : 0 < s + t := by linarith
    have hr : 0 ≤ r := by positivity
    obtain ⟨hr₁, hr₂⟩ := radial_normLaplacian_aux hr
    have hcpos : 0 < 1 / (Real.pi * (s + t) ^ 2) := by positivity
    have h1 : -(1 / (Real.pi * (s + t) ^ 2)) ≤
        (1 / (Real.pi * (s + t) ^ 2)) *
          ((r - 1) * Real.exp (-‖x - m‖ ^ 2 / (2 * (s + t)))) := by
      rw [neg_div]
      simpa [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hr₁ hcpos.le
    have ht_le : -(1 / (Real.pi * s ^ 2)) ≤ -(1 / (Real.pi * (s + t) ^ 2)) := by
      rw [neg_le_neg_iff]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le (by linarith) 2) Real.pi_pos.le)
    by_cases hxm : x = m
    · have ht0 : t ≠ 0 := fun h ↦ hne (Prod.ext hxm h)
      have htpos : 0 < t := lt_of_le_of_ne ht ht0.symm
      have ht_lt : -(1 / (Real.pi * s ^ 2)) < -(1 / (Real.pi * (s + t) ^ 2)) := by
        rw [neg_lt_neg_iff]
        exact one_div_lt_one_div_of_lt (by positivity)
          (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) hs.le (by norm_num))
            Real.pi_pos)
      exact ht_lt.trans_le h1
    · have hrpos : 0 < r :=
        div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxm))) (by positivity)
      have h2 : -(1 / (Real.pi * (s + t) ^ 2)) <
          (1 / (Real.pi * (s + t) ^ 2)) *
            ((r - 1) * Real.exp (-‖x - m‖ ^ 2 / (2 * (s + t)))) := by
        rw [neg_div]
        simpa [mul_neg, mul_one] using mul_lt_mul_of_pos_left (hr₂ hrpos) hcpos
      exact ht_le.trans_lt h2
  refine ⟨fun p hp ↦ ?_, hstrict⟩
  by_cases h : p = (m, 0)
  · simp [h]
  · exact (hstrict p hp h).le

/-- On `ℝ² × [0, ∞)`, `(m, 0)` is the **unique local minimizer** of the unnormalized Laplacian
`Δ_x (prototypicalBlob m (s + t)) x`. -/
theorem prototypicalBlob_unnormalized_laplacian_unique_localMin
    (m : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    IsLocalMinOn
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          Δ (fun y ↦ prototypicalBlob m (s + p.2) y) p.1)
        (Set.univ ×ˢ Set.Ici (0 : ℝ)) (m, 0) ∧
      ∀ p ∈ Set.univ ×ˢ Set.Ici (0 : ℝ),
        IsLocalMinOn
            (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
              Δ (fun y ↦ prototypicalBlob m (s + q.2) y) q.1)
            (Set.univ ×ˢ Set.Ici (0 : ℝ)) p →
          p = (m, 0) := by
  let G : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun p ↦ Δ (fun y ↦ prototypicalBlob m (s + p.2) y) p.1
  refine ⟨eventually_nhdsWithin_of_forall fun p hp ↦
    (prototypicalBlob_unnormalized_laplacian_min m hs).1 hp, ?_⟩
  rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩ hloc
  change 0 ≤ t₀ at ht₀
  by_cases hxm : x₀ = m
  · subst x₀
    rcases ht₀.eq_or_lt with rfl | ht₀_pos
    · rfl
    · exfalso
      have htline : Tendsto (fun t : ℝ ↦ (m, t)) (𝓝[<] t₀)
          (𝓝[Set.univ ×ˢ Set.Ici (0 : ℝ)] (m, t₀)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h1 : Tendsto (fun t : ℝ ↦ (m, t)) (𝓝 t₀) (𝓝 (m, t₀)) := by
            rw [nhds_prod_eq]
            exact (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ m) (𝓝 t₀) (𝓝 m)).prodMk tendsto_id
          exact h1.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with t ht
          exact ⟨Set.mem_univ m, ht.1.le⟩
      obtain ⟨t, hle, ht_lo, ht_hi⟩ :=
        ((htline.eventually hloc).and (Ioo_mem_nhdsLT ht₀_pos)).exists
      have hst : 0 < s + t := by linarith
      have hval : G (m, t) < G (m, t₀) := by
        simp only [G, laplacian_prototypicalBlob_eq_radial m hs m ht_lo.le,
          laplacian_prototypicalBlob_eq_radial m hs m ht₀, sub_self, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_sub, neg_zero,
          Real.exp_zero, mul_one, mul_neg, neg_lt_neg_iff]
        exact one_div_lt_one_div_of_lt (by positivity)
          (mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ (by linarith) hst.le (by norm_num)) Real.pi_pos)
      exact absurd hle (not_le.mpr hval)
  · exfalso
    have hxline : Tendsto (fun lam : ℝ ↦ (m + lam • (x₀ - m), t₀)) (𝓝 1)
        (𝓝[Set.univ ×ˢ Set.Ici (0 : ℝ)] (x₀, t₀)) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨?_, Filter.Eventually.of_forall fun _ ↦ ⟨Set.mem_univ _, ht₀⟩⟩
      have h1 : Tendsto (fun lam : ℝ ↦ m + lam • (x₀ - m)) (𝓝 1)
          (𝓝 (m + (1 : ℝ) • (x₀ - m))) :=
        tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds)
      simp only [one_smul, add_sub_cancel] at h1
      simpa only [nhds_prod_eq] using h1.prodMk
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ t₀) (𝓝 1) (𝓝 t₀))
    have hx_ev : ∀ᶠ lam in 𝓝 (1 : ℝ), G (x₀, t₀) ≤ G (m + lam • (x₀ - m), t₀) :=
      hxline.eventually hloc
    set r₀ := ‖x₀ - m‖ ^ 2 / (2 * (s + t₀))
    have hst₀ : 0 < s + t₀ := by linarith
    have hr₀_pos : 0 < r₀ :=
      div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxm))) (by positivity)
    have hcpos : 0 < 1 / (Real.pi * (s + t₀) ^ 2) := by positivity
    by_cases hr₀ : r₀ < 2
    · obtain ⟨lam, hle, hlam0, hlam1⟩ :=
        ((hx_ev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT one_pos)).exists
      have hrlam : ‖(m + lam • (x₀ - m)) - m‖ ^ 2 / (2 * (s + t₀)) = lam ^ 2 * r₀ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hlam0.le, mul_pow]
        ring
      have hlt_r : lam ^ 2 * r₀ < r₀ := by
        have hlam2 : lam ^ 2 < 1 := by nlinarith
        nlinarith
      have hmono := strictMonoOn_radial_aux
        ⟨by positivity, by linarith⟩ ⟨hr₀_pos.le, hr₀.le⟩ hlt_r
      have hval : G (m + lam • (x₀ - m), t₀) < G (x₀, t₀) := by
        simp only [G, laplacian_prototypicalBlob_eq_radial m hs _ ht₀]
        rw [neg_div, neg_div, hrlam]
        exact mul_lt_mul_of_pos_left hmono hcpos
      exact absurd hle (not_le.mpr hval)
    · push Not at hr₀
      obtain ⟨lam, hle, hlam1⟩ :=
        ((hx_ev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))).and
          self_mem_nhdsWithin).exists
      have hrlam : ‖(m + lam • (x₀ - m)) - m‖ ^ 2 / (2 * (s + t₀)) = lam ^ 2 * r₀ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (zero_lt_one.trans hlam1).le,
          mul_pow]
        ring
      have hgt_r : r₀ < lam ^ 2 * r₀ := by
        have hlam2 : 1 < lam ^ 2 := by nlinarith
        nlinarith
      have hanti := strictAntiOn_radial_aux hr₀ (hr₀.trans hgt_r.le) hgt_r
      have hval : G (m + lam • (x₀ - m), t₀) < G (x₀, t₀) := by
        simp only [G, laplacian_prototypicalBlob_eq_radial m hs _ ht₀]
        rw [neg_div, neg_div, hrlam]
        exact mul_lt_mul_of_pos_left hanti hcpos
      exact absurd hle (not_le.mpr hval)

end Papers.arxiv_2307_15489

end
end
