module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Maheux, "Upper bounds for the
   blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis",
   arXiv:2306.07076, https://arxiv.org/abs/2306.07076, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129487. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07076.Defs

import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Centered Radial Symmetry, Laplace Transforms, Disk Masses, Quantiles, and $\beta$-Variances

Canonical definitions and structural lemmas for centered radial symmetry and radial monotonicity
predicates, Laplace transforms, disk mass distributions $\mathcal{M}_z(\rho)$, normalized radial
CDFs $g_z(\rho)$ and generalized inverses $g_z^\leftarrow(m)$, normalized barycenter $B_0$,
$\beta$-variances $V_\beta(n_0)$, and the classical virial bound $T^*_v(n_0)$ in Patrick Maheux,
*"Upper bounds for the blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of
chemotaxis"* (`arXiv:2306.07076`, `main.tex`).

## Main declarations

* `Papers.arxiv_2306_07076.IsRadiallySymmetricAt`,
  `Papers.arxiv_2306_07076.IsRadiallyNonincreasingAt`,
  `Papers.arxiv_2306_07076.pksRadialSlice`: centered radial symmetry predicates and radial
  profile evaluation.
* `Papers.arxiv_2306_07076.laplaceTransformFun`,
  `Papers.arxiv_2306_07076.strictAntiInvIoi`: Laplace transform
  $\mathcal{L}f(v) = \int_0^\infty e^{-vu} f(u)\,\mathrm{d}u$ and right-inverse of strictly
  decreasing maps on $(0, \infty)$.
* `Papers.arxiv_2306_07076.pksDiskMass`, `Papers.arxiv_2306_07076.pksRadialCdf`,
  `Papers.arxiv_2306_07076.pksRadialQuantile`: disk masses $\mathcal{M}_z(\rho)$, radial CDF
  $g_z(\rho)$, and generalized inverse $g_z^\leftarrow(m)$.
* `Papers.arxiv_2306_07076.pksVirialBarycenter`, `Papers.arxiv_2306_07076.pksBetaVariance`,
  `Papers.arxiv_2306_07076.pksVirialBound`: normalized barycenter $B_0$, $\beta$-variance
  $V_\beta(n_0)$, and virial bound $T^*_v$.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * Section 1 (`lines 172–233`, `709–720`):
    `IsRadiallySymmetricAt`, `IsRadiallyNonincreasingAt`, `pksRadialSlice`, `laplaceTransformFun`,
    `strictAntiInvIoi`, `pksVirialBarycenter`, `pksBetaVariance`, `pksVirialBound`.
  * Section 2 (`lines 1048–1076`, `\eqref{lowbeta}`):
    `pksDiskMass`, `pksRadialCdf`, `pksRadialQuantile`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PaperLib.MeasureTheory
open scoped Convolution ENNReal NNReal

/-! ### 1. Centered Radial Symmetry, Laplace Transform, Disk Mass, and Quantiles -/

section RadialAndLaplace

/-- `IsRadiallySymmetricAt n₀ z₀` means that the centered translate `x ↦ n₀ (x + z₀)` is radially
symmetric (`Function.IsRadial`). -/
@[expose]
def IsRadiallySymmetricAt (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  Function.IsRadial (fun x ↦ n₀ (x + z₀))

theorem isRadiallySymmetricAt_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsRadiallySymmetricAt n₀ z₀ = Function.IsRadial (fun x ↦ n₀ (x + z₀)) := rfl

theorem isRadiallySymmetricAt_iff (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsRadiallySymmetricAt n₀ z₀ ↔
      ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄, ‖x‖ = ‖y‖ → n₀ (x + z₀) = n₀ (y + z₀) := by
  rw [isRadiallySymmetricAt_def, Function.isRadial_def]

@[simp]
theorem isRadiallySymmetricAt_zero_fun (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsRadiallySymmetricAt 0 z₀ := by
  rw [isRadiallySymmetricAt_iff]
  intro _ _ _
  rfl

/-- `IsRadiallyNonincreasingAt n₀ z₀` means that the centered translate `x ↦ n₀ (x + z₀)` is
radially decreasing (`IsRadiallyDecreasing`). -/
@[expose]
def IsRadiallyNonincreasingAt (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsRadiallyDecreasing (fun x ↦ n₀ (x + z₀))

theorem isRadiallyNonincreasingAt_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsRadiallyNonincreasingAt n₀ z₀ = IsRadiallyDecreasing (fun x ↦ n₀ (x + z₀)) := rfl

theorem isRadiallyNonincreasingAt_iff (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsRadiallyNonincreasingAt n₀ z₀ ↔
      ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄, ‖x‖ ≤ ‖y‖ → n₀ (y + z₀) ≤ n₀ (x + z₀) := by
  rw [isRadiallyNonincreasingAt_def, isRadiallyDecreasing_def]

@[simp]
theorem isRadiallyNonincreasingAt_zero_fun (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsRadiallyNonincreasingAt 0 z₀ := by
  rw [isRadiallyNonincreasingAt_iff]
  intro _ _ _
  exact le_rfl

theorem IsRadiallyNonincreasingAt.isRadiallySymmetricAt {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin 2)} (h : IsRadiallyNonincreasingAt n₀ z₀) :
    IsRadiallySymmetricAt n₀ z₀ := by
  rw [isRadiallySymmetricAt_iff]
  intro x y hxy
  rw [isRadiallyNonincreasingAt_iff] at h
  exact le_antisymm (h hxy.ge) (h hxy.le)

/-- Canonical radial evaluation $\tilde{m}_0(r) := n_0(z_0 + r e_0)$ around center `z₀`, where
`e₀ = EuclideanSpace.single 0 1` is the first standard unit vector in `ℝ²`. -/
@[expose]
def pksRadialSlice (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  n₀ (z₀ + r • EuclideanSpace.single 0 1)

theorem pksRadialSlice_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    pksRadialSlice n₀ z₀ r = n₀ (z₀ + r • EuclideanSpace.single 0 1) := rfl

@[simp, grind =]
theorem pksRadialSlice_zero_fun (z₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    pksRadialSlice 0 z₀ r = 0 := rfl

@[simp, grind =]
theorem pksRadialSlice_zero_radius (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksRadialSlice n₀ z₀ 0 = n₀ z₀ := by
  simp [pksRadialSlice_def]

theorem pksRadialSlice_norm_eq {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin 2)} (h : IsRadiallySymmetricAt n₀ z₀)
    (x : EuclideanSpace ℝ (Fin 2)) :
    pksRadialSlice n₀ z₀ ‖x‖ = n₀ (x + z₀) := by
  rw [pksRadialSlice_def, add_comm z₀]
  have he0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [PiLp.norm_single]
  have hnorm : ‖‖x‖ • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), he0, mul_one]
  exact (isRadiallySymmetricAt_iff n₀ z₀).mp h hnorm

/-- Laplace transform $\mathcal{L}f(v) := \int_0^\infty e^{-v u} f(u)\,\mathrm{d}u$. -/
@[expose]
def laplaceTransformFun (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Real.exp (-v * u) * f u

theorem laplaceTransformFun_def (f : ℝ → ℝ) (v : ℝ) :
    laplaceTransformFun f v = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-v * u) * f u := rfl

@[simp, grind =]
theorem laplaceTransformFun_zero_fun (v : ℝ) : laplaceTransformFun 0 v = 0 := by
  simp [laplaceTransformFun_def]

/-- Generalized inverse on `(0, ∞)` of a decreasing function `φ : ℝ → ℝ`:
`strictAntiInvIoi φ y = sInf {v : ℝ | 0 < v ∧ φ v ≤ y}`. -/
@[expose]
def strictAntiInvIoi (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {v : ℝ | 0 < v ∧ φ v ≤ y}

theorem strictAntiInvIoi_def (φ : ℝ → ℝ) (y : ℝ) :
    strictAntiInvIoi φ y = sInf {v : ℝ | 0 < v ∧ φ v ≤ y} := rfl

theorem strictAntiInvIoi_eq_of_eq {φ : ℝ → ℝ} (hanti : StrictAntiOn φ (Set.Ioi 0))
    {v₀ : ℝ} (hv₀ : 0 < v₀) {y : ℝ} (heq : φ v₀ = y) :
    strictAntiInvIoi φ y = v₀ := by
  have hset : {v : ℝ | 0 < v ∧ φ v ≤ y} = Set.Ici v₀ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, ← heq]
    constructor
    · rintro ⟨hv, hle⟩
      by_contra hlt
      push Not at hlt
      have := hanti hv hv₀ hlt
      linarith
    · intro hle
      exact ⟨hv₀.trans_le hle, hanti.antitoneOn hv₀ (hv₀.trans_le hle) hle⟩
  rw [strictAntiInvIoi_def, hset, csInf_Ici]

/-- Disk mass $\mathcal{M}_z(\rho) := \int_{B(z, \rho)} n_0(x)\,\mathrm{d}x$. -/
@[expose]
def pksDiskMass (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℝ :=
  ∫ x in Metric.ball z ρ, n₀ x

theorem pksDiskMass_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    pksDiskMass n₀ z ρ = ∫ x in Metric.ball z ρ, n₀ x := rfl

@[simp, grind =]
theorem pksDiskMass_zero_fun (z : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    pksDiskMass 0 z ρ = 0 := by
  simp [pksDiskMass_def]

theorem pksDiskMass_eq_zero_of_nonpos (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : ρ ≤ 0) :
    pksDiskMass n₀ z ρ = 0 := by
  rw [pksDiskMass_def, Metric.ball_eq_empty.mpr hρ, setIntegral_empty]

@[simp, grind =]
theorem pksDiskMass_zero_radius (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    pksDiskMass n₀ z 0 = 0 :=
  pksDiskMass_eq_zero_of_nonpos n₀ z le_rfl

theorem pksDiskMass_nonneg {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (z : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    0 ≤ pksDiskMass n₀ z ρ := by
  rw [pksDiskMass_def]
  exact setIntegral_nonneg_of_ae hn₀_nn

theorem pksDiskMass_le_integral {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (z : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    pksDiskMass n₀ z ρ ≤ ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := by
  rw [pksDiskMass_def]
  exact setIntegral_le_integral hn₀_int hn₀_nn

theorem pksDiskMass_mono {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (z : EuclideanSpace ℝ (Fin 2)) {ρ₁ ρ₂ : ℝ} (h₁₂ : ρ₁ ≤ ρ₂) :
    pksDiskMass n₀ z ρ₁ ≤ pksDiskMass n₀ z ρ₂ := by
  rw [pksDiskMass_def, pksDiskMass_def]
  exact setIntegral_mono_set hn₀_int.integrableOn (ae_restrict_of_ae hn₀_nn)
    (Eventually.of_forall fun _ hx ↦ Metric.ball_subset_ball h₁₂ hx)

theorem continuous_pksDiskMass {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (z : EuclideanSpace ℝ (Fin 2)) : Continuous (pksDiskMass n₀ z) := by
  rw [continuous_iff_continuousAt]
  intro ρ₀
  have hsphere : volume (Metric.sphere z ρ₀) = 0 := by
    rcases lt_trichotomy ρ₀ 0 with hneg | rfl | hpos
    · have : Metric.sphere z ρ₀ = ∅ := by
        ext x
        simp only [Metric.mem_sphere, Set.mem_empty_iff_false, iff_false]
        linarith [dist_nonneg (x := x) (y := z)]
      simp [this]
    · simp [Metric.sphere_zero, measure_singleton]
    · have hae : Metric.closedBall z ρ₀ =ᵐ[volume] Metric.ball z ρ₀ :=
        Measure.addHaar_closedBall_ae_eq_ball volume z ρ₀
      rw [← Metric.closedBall_sdiff_ball]
      exact (ae_eq_set.mp hae).1
  have hlim : Tendsto (fun ρ : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 2),
      (Metric.ball z ρ).indicator n₀ x) (𝓝 ρ₀) (𝓝 (∫ x : EuclideanSpace ℝ (Fin 2),
        (Metric.ball z ρ₀).indicator n₀ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun ρ x ↦ (Metric.ball z ρ).indicator n₀ x)
      (f := (Metric.ball z ρ₀).indicator n₀) (bound := fun x ↦ ‖n₀ x‖) ?_ ?_ hn₀_int.norm ?_
    · exact Eventually.of_forall fun ρ ↦ hn₀_int.aestronglyMeasurable.indicator measurableSet_ball
    · refine Eventually.of_forall fun ρ ↦ ae_of_all _ fun x ↦ ?_
      by_cases hx : x ∈ Metric.ball z ρ <;> simp [hx]
    · have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ∉ Metric.sphere z ρ₀ :=
        compl_mem_ae_iff.mpr (by simpa [compl_compl] using hsphere)
      filter_upwards [hae] with x hx
      rw [Metric.mem_sphere] at hx
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · have hev : ∀ᶠ ρ in 𝓝 ρ₀, dist x z < ρ :=
          (isOpen_Ioi (a := dist x z)).eventually_mem hlt
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with ρ hρ
        have hmem : x ∈ Metric.ball z ρ := hρ
        have hmem0 : x ∈ Metric.ball z ρ₀ := hlt
        simp [hmem, hmem0]
      · have hev : ∀ᶠ ρ in 𝓝 ρ₀, ρ < dist x z := (isOpen_Iio (a := dist x z)).eventually_mem hgt
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with ρ hρ
        have hnmem : x ∉ Metric.ball z ρ := not_lt_of_ge hρ.le
        have hnmem0 : x ∉ Metric.ball z ρ₀ := not_lt_of_ge hgt.le
        simp [hnmem, hnmem0]
  have hind (ρ : ℝ) : pksDiskMass n₀ z ρ =
      ∫ x : EuclideanSpace ℝ (Fin 2), (Metric.ball z ρ).indicator n₀ x := by
    rw [pksDiskMass_def, integral_indicator measurableSet_ball]
  rw [ContinuousAt]
  simpa only [← hind] using hlim

theorem tendsto_pksDiskMass_atTop {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (pksDiskMass n₀ z) atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)) := by
  have hlim : Tendsto (fun ρ : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 2),
      (Metric.ball z ρ).indicator n₀ x) atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun ρ x ↦ (Metric.ball z ρ).indicator n₀ x)
      (f := n₀) (bound := fun x ↦ ‖n₀ x‖) ?_ ?_ hn₀_int.norm ?_
    · exact Eventually.of_forall fun ρ ↦ hn₀_int.aestronglyMeasurable.indicator measurableSet_ball
    · refine Eventually.of_forall fun ρ ↦ ae_of_all _ fun x ↦ ?_
      by_cases hx : x ∈ Metric.ball z ρ <;> simp [hx]
    · refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [Ioi_mem_atTop (dist x z)] with ρ (hρ : dist x z < ρ)
      have hmem : x ∈ Metric.ball z ρ := hρ
      simp [hmem]
  have hind (ρ : ℝ) : pksDiskMass n₀ z ρ =
      ∫ x : EuclideanSpace ℝ (Fin 2), (Metric.ball z ρ).indicator n₀ x := by
    rw [pksDiskMass_def, integral_indicator measurableSet_ball]
  simpa only [← hind] using hlim

theorem pksDiskMass_translate (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    pksDiskMass (fun x ↦ n₀ (x + z₀)) z ρ = pksDiskMass n₀ (z + z₀) ρ := by
  rw [pksDiskMass_def, pksDiskMass_def, ← integral_indicator measurableSet_ball,
    ← integral_indicator measurableSet_ball]
  have heq : (Metric.ball z ρ).indicator (fun x ↦ n₀ (x + z₀)) =
      fun x ↦ (Metric.ball (z + z₀) ρ).indicator n₀ (x + z₀) := by
    ext x
    by_cases hx : x ∈ Metric.ball z ρ
    · have hmem : x + z₀ ∈ Metric.ball (z + z₀) ρ := by
        simpa [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hx
      simp [hx, hmem]
    · have hnmem : x + z₀ ∉ Metric.ball (z + z₀) ρ := by
        simpa [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hx
      simp [hx, hnmem]
  rw [heq, integral_add_right_eq_self ((Metric.ball (z + z₀) ρ).indicator n₀) z₀]

/-- Normalized radial cumulative distribution function $g_z(\rho) := \mathcal{M}_z(\rho) / M$. -/
@[expose]
def pksRadialCdf (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℝ :=
  pksDiskMass n₀ z ρ / ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x

theorem pksRadialCdf_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    pksRadialCdf n₀ z ρ = pksDiskMass n₀ z ρ / ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := rfl

@[simp, grind =]
theorem pksRadialCdf_zero_fun (z : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    pksRadialCdf 0 z ρ = 0 := by
  simp [pksRadialCdf_def]

theorem pksRadialCdf_eq_zero_of_nonpos (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : ρ ≤ 0) :
    pksRadialCdf n₀ z ρ = 0 := by
  rw [pksRadialCdf_def, pksDiskMass_eq_zero_of_nonpos n₀ z hρ, zero_div]

@[simp, grind =]
theorem pksRadialCdf_zero_radius (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    pksRadialCdf n₀ z 0 = 0 :=
  pksRadialCdf_eq_zero_of_nonpos n₀ z le_rfl

theorem pksRadialCdf_nonneg {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (z : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    0 ≤ pksRadialCdf n₀ z ρ :=
  div_nonneg (pksDiskMass_nonneg hn₀_nn z ρ) (integral_nonneg_of_ae hn₀_nn)

theorem pksRadialCdf_le_one {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)
    (z : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    pksRadialCdf n₀ z ρ ≤ 1 := by
  rw [pksRadialCdf_def, div_le_one hM]
  exact pksDiskMass_le_integral hn₀_int hn₀_nn z ρ

theorem pksRadialCdf_mono {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (z : EuclideanSpace ℝ (Fin 2)) {ρ₁ ρ₂ : ℝ} (h₁₂ : ρ₁ ≤ ρ₂) :
    pksRadialCdf n₀ z ρ₁ ≤ pksRadialCdf n₀ z ρ₂ :=
  div_le_div_of_nonneg_right (pksDiskMass_mono hn₀_int hn₀_nn z h₁₂) (integral_nonneg_of_ae hn₀_nn)

theorem continuous_pksRadialCdf {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (z : EuclideanSpace ℝ (Fin 2)) : Continuous (pksRadialCdf n₀ z) :=
  (continuous_pksDiskMass hn₀_int z).div_const _

theorem tendsto_pksRadialCdf_atTop {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (pksRadialCdf n₀ z) atTop (𝓝 1) := by
  have h := (tendsto_pksDiskMass_atTop hn₀_int z).div_const (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)
  rwa [div_self hM.ne'] at h

theorem pksRadialCdf_translate (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    pksRadialCdf (fun x ↦ n₀ (x + z₀)) z ρ = pksRadialCdf n₀ (z + z₀) ρ := by
  rw [pksRadialCdf_def, pksRadialCdf_def, pksDiskMass_translate, integral_add_right_eq_self]

/-- Generalized right-continuous inverse
$g_z^{\leftarrow}(m) := \inf \{\rho > 0 : g_z(\rho) \ge m\}$ for $m \in (0, 1]$ (returning `0`
if empty or unbounded, guarded by positivity and `0 < m < 1` in its API). -/
@[expose]
def pksRadialQuantile (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (m : ℝ) : ℝ :=
  sInf {ρ : ℝ | 0 < ρ ∧ m ≤ pksRadialCdf n₀ z ρ}

theorem pksRadialQuantile_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (m : ℝ) :
    pksRadialQuantile n₀ z m = sInf {ρ : ℝ | 0 < ρ ∧ m ≤ pksRadialCdf n₀ z ρ} := rfl

private lemma nonempty_pksRadialQuantile_set {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)
    (z : EuclideanSpace ℝ (Fin 2)) {m : ℝ} (hm1 : m < 1) :
    {ρ : ℝ | 0 < ρ ∧ m ≤ pksRadialCdf n₀ z ρ}.Nonempty := by
  have hev := (tendsto_pksRadialCdf_atTop hn₀_int hM z).eventually (Ioi_mem_nhds hm1)
  rw [eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  exact ⟨max 1 R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), (hR _ (le_max_right _ _)).le⟩

theorem pksRadialQuantile_pos {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    0 < pksRadialQuantile n₀ z m := by
  have hcont := continuous_pksRadialCdf hn₀_int z
  have h0 : pksRadialCdf n₀ z 0 = 0 := pksRadialCdf_eq_zero_of_nonpos n₀ z le_rfl
  have hev : ∀ᶠ ρ in 𝓝 0, pksRadialCdf n₀ z ρ < m :=
    hcont.continuousAt.eventually (by rw [h0]; exact Iio_mem_nhds hm0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine hδ_pos.trans_le (le_csInf (nonempty_pksRadialQuantile_set hn₀_int hM z hm1) ?_)
  rintro ρ ⟨hρ_pos, hρ_le⟩
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge hρ_le (hδ (by rwa [Real.dist_eq, sub_zero, abs_of_pos hρ_pos]))

theorem pksRadialCdf_pksRadialQuantile {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)
    (z : EuclideanSpace ℝ (Fin 2)) {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    pksRadialCdf n₀ z (pksRadialQuantile n₀ z m) = m := by
  set S : Set ℝ := {ρ : ℝ | 0 < ρ ∧ m ≤ pksRadialCdf n₀ z ρ}
  have hne := nonempty_pksRadialQuantile_set hn₀_int hM z hm1
  have hcont := continuous_pksRadialCdf hn₀_int z
  have h0 : pksRadialCdf n₀ z 0 = 0 := pksRadialCdf_eq_zero_of_nonpos n₀ z le_rfl
  have hS_eq : S = {ρ : ℝ | 0 ≤ ρ ∧ m ≤ pksRadialCdf n₀ z ρ} := by
    ext ρ
    simp only [S, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨h.1.le, h.2⟩, fun h ↦ ⟨?_, h.2⟩⟩
    rcases eq_or_lt_of_le h.1 with rfl | hpos
    · linarith
    · exact hpos
  have hclosed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Ici.inter (isClosed_le continuous_const hcont)
  have hmem : pksRadialQuantile n₀ z m ∈ S := hclosed.csInf_mem hne ⟨0, fun _ h ↦ h.1.le⟩
  refine le_antisymm ?_ hmem.2
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ ρ in 𝓝 (pksRadialQuantile n₀ z m), m < pksRadialCdf n₀ z ρ :=
    hcont.continuousAt.eventually (Ioi_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  set ρ' : ℝ := max (pksRadialQuantile n₀ z m / 2) (pksRadialQuantile n₀ z m - δ / 2)
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le (half_pos hmem.1) (le_max_left _ _)
  have hρ'_lt : ρ' < pksRadialQuantile n₀ z m := max_lt (half_lt_self hmem.1) (by linarith)
  have hdist : dist ρ' (pksRadialQuantile n₀ z m) < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hρ'_lt), neg_sub]
    linarith [le_max_right (pksRadialQuantile n₀ z m / 2) (pksRadialQuantile n₀ z m - δ / 2)]
  exact not_le_of_gt hρ'_lt (csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hρ'_pos, (hδ hdist).le⟩)

theorem pksRadialQuantile_le_iff {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    pksRadialQuantile n₀ z m ≤ ρ ↔ m ≤ pksRadialCdf n₀ z ρ := by
  constructor
  · intro hle
    have := pksRadialCdf_mono hn₀_int hn₀_nn z hle
    rwa [pksRadialCdf_pksRadialQuantile hn₀_int hM z hm0 hm1] at this
  · intro hmle
    exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hρ, hmle⟩

theorem pksRadialQuantile_mono {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    MonotoneOn (pksRadialQuantile n₀ z) (Set.Ioo 0 1) := by
  intro m₁ hm₁ m₂ hm₂ h₁₂
  rw [pksRadialQuantile_def, pksRadialQuantile_def]
  exact csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ (nonempty_pksRadialQuantile_set hn₀_int hM z hm₂.2)
    fun _ h ↦ ⟨h.1, h₁₂.trans h.2⟩

end RadialAndLaplace

/-! ### 2. Barycenter, $\beta$-Variance, and Virial Bound -/

section Variance

/-- Normalized barycenter $B_0 := M^{-1} \int_{\mathbb{R}^2} x\, n_0(x)\,\mathrm{d}x$. -/
@[expose]
def pksVirialBarycenter (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)⁻¹ • ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x • x

theorem pksVirialBarycenter_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    pksVirialBarycenter n₀ =
      (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)⁻¹ • ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x • x :=
  rfl

@[simp, grind =]
theorem pksVirialBarycenter_zero_fun : pksVirialBarycenter 0 = 0 := by
  simp [pksVirialBarycenter_def]

/-- Centralized normalized $\beta$-variance
$V_\beta(n_0) :=
\left( M^{-1} \int_{\mathbb{R}^2} \|x - B_0\|^\beta n_0(x)\,\mathrm{d}x \right)^{2/\beta}$. -/
@[expose]
def pksBetaVariance (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (β : ℝ) : ℝ :=
  ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)⁻¹ *
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖x - pksVirialBarycenter n₀‖ ^ β * n₀ x) ^ (2 / β)

theorem pksBetaVariance_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (β : ℝ) :
    pksBetaVariance n₀ β =
      ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)⁻¹ *
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖x - pksVirialBarycenter n₀‖ ^ β * n₀ x) ^ (2 / β) :=
  rfl

/-- Classical virial blow-up time bound $T^*_v(n_0) := 2 \pi V_2(n_0) / (M - 8 \pi)$. -/
@[expose]
def pksVirialBound (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  2 * π * pksBetaVariance n₀ 2 / ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) - 8 * π)

theorem pksVirialBound_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    pksVirialBound n₀ =
      2 * π * pksBetaVariance n₀ 2 / ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) - 8 * π) := rfl

@[simp, grind =]
theorem pksVirialBound_zero_fun : pksVirialBound 0 = 0 := by
  simp [pksVirialBound_def, pksBetaVariance_def]

end Variance

end Papers.arxiv_2306_07076

end
