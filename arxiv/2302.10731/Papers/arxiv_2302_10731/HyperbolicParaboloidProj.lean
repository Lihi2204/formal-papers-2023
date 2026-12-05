module

/- Source paper attribution (adapted work):
Title: Real roots of real cubics and optimization
Authors: Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
Source: arXiv:2302.10731 (v1, staged 230220.tex, Feb 20, 2023), https://arxiv.org/abs/2302.10731v1
Copyright: Copyright (c) 2023 Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Basic.Real.Sign
public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.Geometry.Euclidean.MedialAxis

import Mathlib.Topology.Order.IntermediateValue

/-!
# Projection onto a Rectangular Hyperbolic Paraboloid

Formalization of Section 7 ("On the projection of a rectangular hyperbolic paraboloid") of
Bauschke, Krishan Lal, and Wang, *Real roots of real cubics and optimization*
(`arXiv:2302.10731v1`, staged `230220.tex`, Feb 20, 2023).

Let `X` be an arbitrary real inner product space (`[NormedAddCommGroup X] [InnerProductSpace ℝ X]`,
in particular any real Hilbert space), `α ≠ 0`, and `β > 0`. Define the rectangular hyperbolic
paraboloid `hyparSet α := {(x, y, γ) : X × X × ℝ | ⟪x, y⟫_ℝ = α * γ}` and endow `X × X × ℝ` with
the weighted Hilbert product norm
`hyparNorm β (x, y, γ) := √(‖x‖ ^ 2 + ‖y‖ ^ 2 + β ^ 2 * γ ^ 2)`.
Under the linear isometric embedding
`hyparEmbed β (x, y, γ) := WithLp.toLp 2 (WithLp.toLp 2 (x, y), β * γ)`,
`hyparProjSet α β z` coincides with the preimage of `Metric.metricProjSet` in the real Hilbert
product space `WithLp 2 (WithLp 2 (X × X) × ℝ)`.

We formalize both main projection theorems (Subsections 7.1 and 7.2) in full generality without
completeness or finite-dimensionality assumptions and without external theorem callbacks:
* Subsection 7.1: explicit cubic/trigonometric root `hyparRootNeg α β ζ γ ∈ (-1, 1)` and singleton
  projection formula for `P_S (z, -z, γ)` when `z ≠ 0` and `α * (γ - α / β ^ 2) < -‖z‖ ^ 2 / 4`.
* Subsection 7.2: explicit cubic/trigonometric root `hyparRootPos α β ζ γ ∈ (-1, 1)` and singleton
  projection formula for `P_S (z, z, γ)` when `z ≠ 0` and `α * (γ + α / β ^ 2) > ‖z‖ ^ 2 / 4`.

## Main declarations

* `Papers.arxiv_2302_10731.hyparSet`: the rectangular hyperbolic paraboloid `S ⊆ X × X × ℝ`.
* `Papers.arxiv_2302_10731.hyparNorm`: the weighted Hilbert product norm on `X × X × ℝ`.
* `Papers.arxiv_2302_10731.hyparEmbed`: the linear isometric identification
  `X × X × ℝ →ₗ[ℝ] WithLp 2 (WithLp 2 (X × X) × ℝ)`.
* `Papers.arxiv_2302_10731.hyparEmbedEquiv`: the linear equivalence for `β ≠ 0`.
* `Papers.arxiv_2302_10731.hyparProjSet`: the nearest-point projection set `P_S` on `X × X × ℝ`.
* `Papers.arxiv_2302_10731.hyparProjSet_eq_preimage_metricProjSet`: exact correspondence between
  `hyparProjSet` and `Metric.metricProjSet` under `hyparEmbed`.
* `Papers.arxiv_2302_10731.hyparPNeg`, `Papers.arxiv_2302_10731.hyparQNeg`,
  `Papers.arxiv_2302_10731.hyparDeltaNeg`, `Papers.arxiv_2302_10731.hyparRootNeg`,
  `Papers.arxiv_2302_10731.hyparRootNeg_mem_Ioo`, `Papers.arxiv_2302_10731.hyparProjSet_neg`,
  `Papers.arxiv_2302_10731.metricProjSet_hyparEmbed_neg`,
  `Papers.arxiv_2302_10731.hyparEmbed_neg_mem_unpSet`,
  `Papers.arxiv_2302_10731.nearestPointProj_hyparEmbed_neg`: Subsection 7.1 depressed cubic
  coefficients, discriminant, root formula, bounds `-1 < x < 1`, and singleton projection.
* `Papers.arxiv_2302_10731.hyparPPos`, `Papers.arxiv_2302_10731.hyparQPos`,
  `Papers.arxiv_2302_10731.hyparDeltaPos`, `Papers.arxiv_2302_10731.hyparRootPos`,
  `Papers.arxiv_2302_10731.hyparRootPos_mem_Ioo`, `Papers.arxiv_2302_10731.hyparProjSet_pos`,
  `Papers.arxiv_2302_10731.metricProjSet_hyparEmbed_pos`,
  `Papers.arxiv_2302_10731.hyparEmbed_pos_mem_unpSet`,
  `Papers.arxiv_2302_10731.nearestPointProj_hyparEmbed_pos`: Subsection 7.2 depressed cubic
  coefficients, discriminant, root formula, bounds `-1 < x < 1`, and singleton projection.

## Source correspondence

* `230220.tex`:
  - `\label{sec:missing}` (Section 7, lines 1863–1894): `hyparSet`, `hyparNorm`, `hyparEmbed`,
    `hyparEmbedEquiv`, `hyparProjSet`, `hyparProjSet_eq_preimage_metricProjSet`.
  - Subsection 7.1 (`\label{e:case1bla}`, lines
    1898–2117): `hyparPNeg`, `hyparQNeg`, `hyparDeltaNeg`, `hyparRootNeg`,
    `hyparRootNeg_mem_Ioo`, `hyparProjSet_neg`, `metricProjSet_hyparEmbed_neg`.
  - Subsection 7.2 (`\label{e:case2bla}`, lines
    2120–2340): `hyparPPos`, `hyparQPos`, `hyparDeltaPos`, `hyparRootPos`,
    `hyparRootPos_mem_Ioo`, `hyparProjSet_pos`, `metricProjSet_hyparEmbed_pos`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2302_10731

section Carrier

variable {X : Type*}

/-- The rectangular hyperbolic paraboloid
`S = {(x, y, γ) ∈ X × X × ℝ | ⟪x, y⟫_ℝ = α * γ}`. -/
def hyparSet [Inner ℝ X] (α : ℝ) : Set (X × X × ℝ) :=
  {p | ⟪p.1, p.2.1⟫_ℝ = α * p.2.2}

/-- Definitional expansion of `Papers.arxiv_2302_10731.hyparSet`. -/
theorem hyparSet_def [Inner ℝ X] (α : ℝ) :
    hyparSet (X := X) α = {p : X × X × ℝ | ⟪p.1, p.2.1⟫_ℝ = α * p.2.2} := rfl

/-- Membership characterization for `Papers.arxiv_2302_10731.hyparSet`. -/
@[simp, grind =]
theorem mem_hyparSet_iff [Inner ℝ X] {α : ℝ} {p : X × X × ℝ} :
    p ∈ hyparSet α ↔ ⟪p.1, p.2.1⟫_ℝ = α * p.2.2 := Iff.rfl

/-- The weighted Hilbert product space norm
`‖(x, y, γ)‖_β = √(‖x‖ ^ 2 + ‖y‖ ^ 2 + β ^ 2 * γ ^ 2)` on `X × X × ℝ`. -/
noncomputable def hyparNorm [Norm X] (β : ℝ) (p : X × X × ℝ) : ℝ :=
  √(‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2 + β ^ 2 * p.2.2 ^ 2)

/-- Definitional expansion of `Papers.arxiv_2302_10731.hyparNorm`. -/
theorem hyparNorm_def [Norm X] (β : ℝ) (p : X × X × ℝ) :
    hyparNorm β p = √(‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2 + β ^ 2 * p.2.2 ^ 2) := rfl

/-- Nonnegativity of `Papers.arxiv_2302_10731.hyparNorm`. -/
theorem hyparNorm_nonneg [Norm X] (β : ℝ) (p : X × X × ℝ) : 0 ≤ hyparNorm β p :=
  Real.sqrt_nonneg _

/-- Squared weighted Hilbert product norm identity on `X × X × ℝ`. -/
theorem hyparNorm_sq [Norm X] (β : ℝ) (p : X × X × ℝ) :
    hyparNorm β p ^ 2 = ‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2 + β ^ 2 * p.2.2 ^ 2 := by
  rw [hyparNorm_def, Real.sq_sqrt]
  positivity

/-- The nearest-point projection set `P_S(p₀)` of `p₀ : X × X × ℝ` onto `hyparSet α` with
respect to `hyparNorm β`. -/
def hyparProjSet [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (α β : ℝ) (p₀ : X × X × ℝ) : Set (X × X × ℝ) :=
  {p ∈ hyparSet α | ∀ q ∈ hyparSet α,
    hyparNorm β (p₀.1 - p.1, p₀.2.1 - p.2.1, p₀.2.2 - p.2.2) ≤
      hyparNorm β (p₀.1 - q.1, p₀.2.1 - q.2.1, p₀.2.2 - q.2.2)}

/-- Definitional expansion of `Papers.arxiv_2302_10731.hyparProjSet`. -/
theorem hyparProjSet_def [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (α β : ℝ) (p₀ : X × X × ℝ) :
    hyparProjSet α β p₀ = {p ∈ hyparSet α | ∀ q ∈ hyparSet α,
      hyparNorm β (p₀.1 - p.1, p₀.2.1 - p.2.1, p₀.2.2 - p.2.2) ≤
        hyparNorm β (p₀.1 - q.1, p₀.2.1 - q.2.1, p₀.2.2 - q.2.2)} := rfl

/-- Membership characterization for `Papers.arxiv_2302_10731.hyparProjSet`. -/
@[simp, grind =]
theorem mem_hyparProjSet_iff [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {α β : ℝ} {p₀ p : X × X × ℝ} :
    p ∈ hyparProjSet α β p₀ ↔ p ∈ hyparSet α ∧ ∀ q ∈ hyparSet α,
      hyparNorm β (p₀.1 - p.1, p₀.2.1 - p.2.1, p₀.2.2 - p.2.2) ≤
        hyparNorm β (p₀.1 - q.1, p₀.2.1 - q.2.1, p₀.2.2 - q.2.2) := Iff.rfl

/-- Linear identification `X × X × ℝ →ₗ[ℝ] WithLp 2 (WithLp 2 (X × X) × ℝ)` sending
`(x, y, γ)` to `((x, y), β * γ)`, intertwining `hyparNorm β` with the Hilbert-product `L²` norm. -/
noncomputable def hyparEmbed [AddCommGroup X] [Module ℝ X] (β : ℝ) :
    X × X × ℝ →ₗ[ℝ] WithLp 2 (WithLp 2 (X × X) × ℝ) where
  toFun p := WithLp.toLp 2 (WithLp.toLp 2 (p.1, p.2.1), β * p.2.2)
  map_add' p q := by
    rw [WithLp.ext_iff]
    refine Prod.ext rfl ?_
    change β * (p.2.2 + q.2.2) = β * p.2.2 + β * q.2.2
    ring
  map_smul' c p := by
    rw [WithLp.ext_iff]
    refine Prod.ext rfl ?_
    change β * (c * p.2.2) = c * (β * p.2.2)
    ring

/-- Pointwise evaluation of `Papers.arxiv_2302_10731.hyparEmbed`. -/
@[simp, grind =]
theorem hyparEmbed_apply [AddCommGroup X] [Module ℝ X] (β : ℝ) (p : X × X × ℝ) :
    hyparEmbed β p = WithLp.toLp 2 (WithLp.toLp 2 (p.1, p.2.1), β * p.2.2) := rfl

/-- Norm preservation: `‖hyparEmbed β p‖ = hyparNorm β p` for every `p : X × X × ℝ`. -/
theorem norm_hyparEmbed [NormedAddCommGroup X] [InnerProductSpace ℝ X] (β : ℝ)
    (p : X × X × ℝ) :
    ‖hyparEmbed β p‖ = hyparNorm β p := by
  rw [hyparNorm_def, WithLp.prod_norm_eq_of_L2, hyparEmbed_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    Real.norm_eq_abs, sq_abs, mul_pow]

/-- For `β ≠ 0`, `Papers.arxiv_2302_10731.hyparEmbed β` is a linear equivalence
`X × X × ℝ ≃ₗ[ℝ] WithLp 2 (WithLp 2 (X × X) × ℝ)`. -/
noncomputable def hyparEmbedEquiv [AddCommGroup X] [Module ℝ X] {β : ℝ} (hβ : β ≠ 0) :
    (X × X × ℝ) ≃ₗ[ℝ] WithLp 2 (WithLp 2 (X × X) × ℝ) where
  toFun p := hyparEmbed β p
  map_add' p q := (hyparEmbed β).map_add p q
  map_smul' c p := (hyparEmbed β).map_smul c p
  invFun w := (w.fst.fst, w.fst.snd, β⁻¹ * w.snd)
  left_inv p := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change β⁻¹ * (β * p.2.2) = p.2.2
    field_simp [hβ]
  right_inv w := by
    rw [WithLp.ext_iff]
    refine Prod.ext rfl ?_
    change β * (β⁻¹ * w.snd) = w.snd
    field_simp [hβ]

private lemma hyparEmbed_surjective [AddCommGroup X] [Module ℝ X] {β : ℝ} (hβ : β ≠ 0) :
    Function.Surjective (hyparEmbed (X := X) β) := fun w ↦
  ⟨(w.fst.fst, w.fst.snd, β⁻¹ * w.snd), by
    rw [WithLp.ext_iff]
    refine Prod.ext rfl ?_
    change β * (β⁻¹ * w.snd) = w.snd
    field_simp [hβ]⟩

private lemma hyparEmbed_injective [AddCommGroup X] [Module ℝ X] {β : ℝ} (hβ : β ≠ 0) :
    Function.Injective (hyparEmbed (X := X) β) :=
  (hyparEmbedEquiv hβ).injective

/-- For `β ≠ 0`, `hyparProjSet α β p₀` coincides with the preimage under `hyparEmbed β` of the
canonical `Metric.metricProjSet` in the Hilbert product space `WithLp 2 (WithLp 2 (X × X) × ℝ)`. -/
theorem hyparProjSet_eq_preimage_metricProjSet [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {α β : ℝ} (hβ : β ≠ 0) (p₀ : X × X × ℝ) :
    hyparProjSet α β p₀ =
      hyparEmbed β ⁻¹' Metric.metricProjSet (hyparEmbed β '' hyparSet α) (hyparEmbed β p₀) := by
  ext p
  rw [mem_hyparProjSet_iff, Set.mem_preimage, Metric.mem_metricProjSet_iff_norm]
  have hinj : Function.Injective (hyparEmbed (X := X) β) := hyparEmbed_injective (X := X) hβ
  constructor
  · rintro ⟨hp, hmin⟩
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hsubp : hyparEmbed β p₀ - hyparEmbed β p =
        hyparEmbed β (p₀.1 - p.1, p₀.2.1 - p.2.1, p₀.2.2 - p.2.2) := by
      rw [← map_sub]
      rfl
    have hsubq : hyparEmbed β p₀ - hyparEmbed β q =
        hyparEmbed β (p₀.1 - q.1, p₀.2.1 - q.2.1, p₀.2.2 - q.2.2) := by
      rw [← map_sub]
      rfl
    rw [hsubp, hsubq, norm_hyparEmbed, norm_hyparEmbed]
    exact hmin q hq
  · rintro ⟨⟨p', hp', hp_eq⟩, hmin⟩
    have hp_mem : p ∈ hyparSet α := (hinj hp_eq) ▸ hp'
    refine ⟨hp_mem, fun q hq ↦ ?_⟩
    have hq_mem : hyparEmbed β q ∈ hyparEmbed β '' hyparSet α := ⟨q, hq, rfl⟩
    have hle := hmin (hyparEmbed β q) hq_mem
    have hsubp : hyparEmbed β p₀ - hyparEmbed β p =
        hyparEmbed β (p₀.1 - p.1, p₀.2.1 - p.2.1, p₀.2.2 - p.2.2) := by
      rw [← map_sub]
      rfl
    have hsubq : hyparEmbed β p₀ - hyparEmbed β q =
        hyparEmbed β (p₀.1 - q.1, p₀.2.1 - q.2.1, p₀.2.2 - q.2.2) := by
      rw [← map_sub]
      rfl
    rwa [hsubp, hsubq, norm_hyparEmbed, norm_hyparEmbed] at hle

end Carrier

/-! ### Shared cubic, trigonometric, and projection helpers -/

section Helpers

private lemma depressedCubic_cos_root {p q θ : ℝ} (hp : p < 0)
    (hΔ : (p / 3) ^ 3 + (q / 2) ^ 2 < 0) (k : ℤ)
    (hθ : θ = Real.arccos ((-q / 2) / (-p / 3) ^ ((3 : ℝ) / 2))) :
    Real.depressedCubic p q
      (2 * Real.sqrt (-p / 3) * Real.cos ((θ + 2 * (k : ℝ) * Real.pi) / 3)) = 0 := by
  have hp3_pos : 0 < -p / 3 := by linarith
  have hp3_nonneg : 0 ≤ -p / 3 := hp3_pos.le
  have hpow32_pos : 0 < (-p / 3) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hp3_pos _
  have hpow32_sq : ((-p / 3) ^ ((3 : ℝ) / 2)) ^ 2 = (-p / 3) ^ 3 := by
    rw [← Real.rpow_natCast ((-p / 3) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hp3_nonneg]
    norm_num
  have harg_sq : ((-q / 2) / (-p / 3) ^ ((3 : ℝ) / 2)) ^ 2 < 1 := by
    rw [div_pow, hpow32_sq, div_lt_one (pow_pos hp3_pos 3)]
    have hp3_neg : (p / 3) ^ 3 = -((-p / 3) ^ 3) := by ring
    have hq2_sq : (-q / 2) ^ 2 = (q / 2) ^ 2 := by ring
    linarith
  have harg_abs : |(-q / 2) / (-p / 3) ^ ((3 : ℝ) / 2)| < 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    nlinarith [Real.sqrt_nonneg (((-q / 2) / (-p / 3) ^ ((3 : ℝ) / 2)) ^ 2),
      Real.sq_sqrt (sq_nonneg ((-q / 2) / (-p / 3) ^ ((3 : ℝ) / 2)))]
  obtain ⟨harg_gt, harg_lt⟩ := abs_lt.mp harg_abs
  have hcos_θ : Real.cos θ = (-q / 2) / (-p / 3) ^ ((3 : ℝ) / 2) := by
    rw [hθ]
    exact Real.cos_arccos harg_gt.le harg_lt.le
  set φ := (θ + 2 * (k : ℝ) * Real.pi) / 3
  have hcos3 : Real.cos (3 * φ) = 4 * Real.cos φ ^ 3 - 3 * Real.cos φ :=
    Real.cos_three_mul φ
  have h3φ : 3 * φ = θ + (k : ℝ) * (2 * Real.pi) := by
    dsimp [φ]
    ring
  rw [h3φ, Real.cos_add_int_mul_two_pi, hcos_θ] at hcos3
  have hsqrt_pow3 : Real.sqrt (-p / 3) ^ 3 = (-p / 3) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((-p / 3) ^ ((1 : ℝ) / 2)) 3,
      ← Real.rpow_mul hp3_nonneg]
    norm_num
  have hsqrt_sq : Real.sqrt (-p / 3) ^ 2 = -p / 3 := Real.sq_sqrt hp3_nonneg
  rw [Real.depressedCubic_def]
  calc
    (2 * Real.sqrt (-p / 3) * Real.cos φ) ^ 3 + p * (2 * Real.sqrt (-p / 3) * Real.cos φ) + q
        = 2 * Real.sqrt (-p / 3) ^ 3 * (4 * Real.cos φ ^ 3 - 3 * Real.cos φ) +
            2 * Real.sqrt (-p / 3) * Real.cos φ * (3 * Real.sqrt (-p / 3) ^ 2 + p) + q := by
          ring
    _ = 2 * (-p / 3) ^ ((3 : ℝ) / 2) * ((-q / 2) / (-p / 3) ^ ((3 : ℝ) / 2)) +
          2 * Real.sqrt (-p / 3) * Real.cos φ * (3 * (-p / 3) + p) + q := by
          rw [hsqrt_pow3, ← hcos3, hsqrt_sq]
    _ = 0 := by
          have hp_cancel : 3 * (-p / 3) + p = 0 := by ring
          have hpow_ne : (-p / 3) ^ ((3 : ℝ) / 2) ≠ 0 := hpow32_pos.ne'
          rw [hp_cancel, mul_zero, add_zero, mul_assoc, mul_div_cancel₀ _ hpow_ne]
          ring

private lemma arccos_mem_Ioo_of_abs_lt_one {u : ℝ} (hu : |u| < 1) :
    Real.arccos u ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨hgt, hlt⟩ := abs_lt.mp hu
  exact ⟨Real.arccos_pos.mpr hlt, Real.arccos_lt_pi.mpr hgt⟩

private lemma depressedCubic_roots_order {p q : ℝ} (hp : p < 0)
    (hΔ : (p / 3) ^ 3 + (q / 2) ^ 2 < 0) :
    let θ := Real.arccos ((-q / 2) / (-p / 3) ^ ((3 : ℝ) / 2))
    let r1 := 2 * Real.sqrt (-p / 3) * Real.cos ((θ + 2 * Real.pi) / 3)
    let r2 := 2 * Real.sqrt (-p / 3) * Real.cos ((θ + 4 * Real.pi) / 3)
    let r0 := 2 * Real.sqrt (-p / 3) * Real.cos (θ / 3)
    let zm := -Real.sqrt (-p / 3)
    let zp := Real.sqrt (-p / 3)
    r1 < zm ∧ zm < r2 ∧ r2 < zp ∧ zp < r0 := by
  intro θ r1 r2 r0 zm zp
  have hp3_pos : 0 < -p / 3 := by linarith
  have hp3_nonneg : 0 ≤ -p / 3 := hp3_pos.le
  have hsqrt_pos : 0 < Real.sqrt (-p / 3) := Real.sqrt_pos.mpr hp3_pos
  have hpow32_sq : ((-p / 3) ^ ((3 : ℝ) / 2)) ^ 2 = (-p / 3) ^ 3 := by
    rw [← Real.rpow_natCast ((-p / 3) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hp3_nonneg]
    norm_num
  have harg_sq : ((-q / 2) / (-p / 3) ^ ((3 : ℝ) / 2)) ^ 2 < 1 := by
    rw [div_pow, hpow32_sq, div_lt_one (pow_pos hp3_pos 3)]
    have hp3_neg : (p / 3) ^ 3 = -((-p / 3) ^ 3) := by ring
    have hq2_sq : (-q / 2) ^ 2 = (q / 2) ^ 2 := by ring
    linarith
  have harg_abs : |(-q / 2) / (-p / 3) ^ ((3 : ℝ) / 2)| < 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    nlinarith [Real.sqrt_nonneg (((-q / 2) / (-p / 3) ^ ((3 : ℝ) / 2)) ^ 2),
      Real.sq_sqrt (sq_nonneg ((-q / 2) / (-p / 3) ^ ((3 : ℝ) / 2)))]
  have hθ_mem := arccos_mem_Ioo_of_abs_lt_one harg_abs
  change θ ∈ Set.Ioo 0 Real.pi at hθ_mem
  have hθ0 : 0 < θ := hθ_mem.1
  have hθpi : θ < Real.pi := hθ_mem.2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_r0 : 1 / 2 < Real.cos (θ / 3) := by
    have ha0 : 0 ≤ θ / 3 := by linarith
    have ha1 : θ / 3 < Real.pi / 3 := by linarith
    have hb1 : Real.pi / 3 ≤ Real.pi := by linarith
    have h1 : Real.cos (Real.pi / 3) < Real.cos (θ / 3) :=
      Real.strictAntiOn_cos ⟨ha0, by linarith⟩ ⟨by linarith, hb1⟩ ha1
    simpa [Real.cos_pi_div_three] using h1
  have hcos_r1 : Real.cos ((θ + 2 * Real.pi) / 3) < -(1 / 2 : ℝ) := by
    have ha0 : 0 ≤ 2 * Real.pi / 3 := by linarith
    have ha1 : 2 * Real.pi / 3 < (θ + 2 * Real.pi) / 3 := by linarith
    have hb1 : (θ + 2 * Real.pi) / 3 ≤ Real.pi := by linarith
    have h1 : Real.cos ((θ + 2 * Real.pi) / 3) < Real.cos (2 * Real.pi / 3) :=
      Real.strictAntiOn_cos ⟨ha0, by linarith⟩ ⟨by linarith, hb1⟩ ha1
    have h2 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    linarith
  have hcos_r2_lo : -(1 / 2 : ℝ) < Real.cos ((θ + 4 * Real.pi) / 3) := by
    have hsymm : Real.cos ((θ + 4 * Real.pi) / 3) = Real.cos ((2 * Real.pi - θ) / 3) := by
      have harg : (θ + 4 * Real.pi) / 3 = 2 * Real.pi - (2 * Real.pi - θ) / 3 := by ring
      rw [harg, Real.cos_two_pi_sub]
    rw [hsymm]
    have hlo1 : (2 * Real.pi - θ) / 3 < 2 * Real.pi / 3 := by linarith [hθ_mem.1]
    have hlo2 : 0 ≤ (2 * Real.pi - θ) / 3 := by linarith [hθ_mem.2]
    have hlo3 : 2 * Real.pi / 3 ≤ Real.pi := by linarith
    have h1 : Real.cos (2 * Real.pi / 3) < Real.cos ((2 * Real.pi - θ) / 3) :=
      Real.strictAntiOn_cos ⟨hlo2, by linarith [hθ_mem.1]⟩ ⟨by linarith, hlo3⟩ hlo1
    have h2 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    linarith
  have hcos_r2_hi : Real.cos ((θ + 4 * Real.pi) / 3) < 1 / 2 := by
    have hsymm : Real.cos ((θ + 4 * Real.pi) / 3) = Real.cos ((2 * Real.pi - θ) / 3) := by
      have harg : (θ + 4 * Real.pi) / 3 = 2 * Real.pi - (2 * Real.pi - θ) / 3 := by ring
      rw [harg, Real.cos_two_pi_sub]
    rw [hsymm]
    have hhi1 : Real.pi / 3 < (2 * Real.pi - θ) / 3 := by linarith [hθ_mem.2]
    have hhi2 : (2 * Real.pi - θ) / 3 ≤ Real.pi := by linarith [hθ_mem.1]
    have h1 : Real.cos ((2 * Real.pi - θ) / 3) < Real.cos (Real.pi / 3) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith [hθ_mem.2], hhi2⟩ hhi1
    simpa [Real.cos_pi_div_three] using h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private lemma quadratic_cauchy_schwarz_neg {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {x : ℝ} (hx : |x| < 1) (u' v' : X) :
    0 ≤ (1 - |x|) * (‖u'‖ ^ 2 + ‖v'‖ ^ 2) ∧
      (1 - |x|) * (‖u'‖ ^ 2 + ‖v'‖ ^ 2) ≤ ‖u'‖ ^ 2 + ‖v'‖ ^ 2 + 2 * x * ⟪u', v'⟫_ℝ := by
  have h1mx : 0 < 1 - |x| := sub_pos.mpr hx
  have hnonneg : 0 ≤ (1 - |x|) * (‖u'‖ ^ 2 + ‖v'‖ ^ 2) := by positivity
  have hcs : |⟪u', v'⟫_ℝ| ≤ ‖u'‖ * ‖v'‖ := abs_real_inner_le_norm u' v'
  have hprod_abs : |x * ⟪u', v'⟫_ℝ| ≤ |x| * (‖u'‖ * ‖v'‖) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hcs (abs_nonneg x)
  have h2uv : 2 * (‖u'‖ * ‖v'‖) ≤ ‖u'‖ ^ 2 + ‖v'‖ ^ 2 := by nlinarith [sq_nonneg (‖u'‖ - ‖v'‖)]
  have hbound : -(x * ⟪u', v'⟫_ℝ) ≤ |x| * (‖u'‖ * ‖v'‖) :=
    (neg_le_abs _).trans hprod_abs
  have h2bound : -2 * (x * ⟪u', v'⟫_ℝ) ≤ |x| * (‖u'‖ ^ 2 + ‖v'‖ ^ 2) := by
    nlinarith [abs_nonneg x]
  exact ⟨hnonneg, by linarith⟩

end Helpers

/-! ### Subsection 7.1: Projection of `(z, -z, γ)` onto `S` -/

section CaseOne

/-- The depressed cubic coefficient `p` of Subsection 7.1:
`p = -((α + β ^ 2 * γ) ^ 2) / (3 * α ^ 2)`. -/
noncomputable def hyparPNeg (α β γ : ℝ) : ℝ :=
  -((α + β ^ 2 * γ) ^ 2) / (3 * α ^ 2)

/-- Definitional expansion of `Papers.arxiv_2302_10731.hyparPNeg`. -/
theorem hyparPNeg_def (α β γ : ℝ) :
    hyparPNeg α β γ = -((α + β ^ 2 * γ) ^ 2) / (3 * α ^ 2) := rfl

/-- The depressed cubic coefficient `q` of Subsection 7.1:
`q = 2 * (α + β ^ 2 * γ) ^ 3 / (27 * α ^ 3) + β ^ 2 * ζ ^ 2 / α ^ 2`. -/
noncomputable def hyparQNeg (α β ζ γ : ℝ) : ℝ :=
  2 * (α + β ^ 2 * γ) ^ 3 / (27 * α ^ 3) + β ^ 2 * ζ ^ 2 / α ^ 2

/-- Definitional expansion of `Papers.arxiv_2302_10731.hyparQNeg`. -/
theorem hyparQNeg_def (α β ζ γ : ℝ) :
    hyparQNeg α β ζ γ =
      2 * (α + β ^ 2 * γ) ^ 3 / (27 * α ^ 3) + β ^ 2 * ζ ^ 2 / α ^ 2 := rfl

/-- The cubic discriminant `Δ = (p / 3) ^ 3 + (q / 2) ^ 2` of Subsection 7.1. -/
noncomputable def hyparDeltaNeg (α β ζ γ : ℝ) : ℝ :=
  (hyparPNeg α β γ / 3) ^ 3 + (hyparQNeg α β ζ γ / 2) ^ 2

/-- Definitional expansion of `Papers.arxiv_2302_10731.hyparDeltaNeg`. -/
theorem hyparDeltaNeg_def (α β ζ γ : ℝ) :
    hyparDeltaNeg α β ζ γ =
      (hyparPNeg α β γ / 3) ^ 3 + (hyparQNeg α β ζ γ / 2) ^ 2 := rfl

/-- Factored algebraic form of `Papers.arxiv_2302_10731.hyparDeltaNeg`. -/
theorem hyparDeltaNeg_eq_factored {α : ℝ} (hα : α ≠ 0) (β ζ γ : ℝ) :
    hyparDeltaNeg α β ζ γ =
      (β ^ 2 * ζ ^ 2 / α ^ 2) *
        (β ^ 2 * ζ ^ 2 / (4 * α ^ 2) + (α + β ^ 2 * γ) ^ 3 / (27 * α ^ 3)) := by
  rw [hyparDeltaNeg_def, hyparPNeg_def, hyparQNeg_def]
  field_simp [hα]
  ring

/-- The explicit root `x` of Subsection 7.1 (`\label{e:xDnonneg}` and `\label{e:xDneg}`),
matching the source paper formula via `Real.signedCbrt` for real cube roots and `Real.sign`
for `δ = sign(α ^ 2 + α * β ^ 2 * γ)`. -/
noncomputable def hyparRootNeg (α β ζ γ : ℝ) : ℝ :=
  let p := hyparPNeg α β γ
  let q := hyparQNeg α β ζ γ
  let Δ := hyparDeltaNeg α β ζ γ
  if 0 ≤ Δ then
    (2 * α - β ^ 2 * γ) / (3 * α) +
      Real.signedCbrt (-q / 2 + √Δ) + Real.signedCbrt (-q / 2 - √Δ)
  else
    let δ := Real.sign (α ^ 2 + α * β ^ 2 * γ)
    (2 * α - β ^ 2 * γ) / (3 * α) +
      δ * (2 * (α + β ^ 2 * γ) / (3 * α)) *
        Real.cos (1 / 3 * ((3 + δ) * Real.pi +
          Real.arccos ((-q / 2) / (-p / 3) ^ ((3 : ℝ) / 2))))

/-- Definitional expansion of `Papers.arxiv_2302_10731.hyparRootNeg` for `0 ≤ Δ`. -/
theorem hyparRootNeg_of_nonneg {α β ζ γ : ℝ} (hΔ : 0 ≤ hyparDeltaNeg α β ζ γ) :
    hyparRootNeg α β ζ γ =
      (2 * α - β ^ 2 * γ) / (3 * α) +
        Real.signedCbrt (-hyparQNeg α β ζ γ / 2 + √(hyparDeltaNeg α β ζ γ)) +
        Real.signedCbrt (-hyparQNeg α β ζ γ / 2 - √(hyparDeltaNeg α β ζ γ)) :=
  ite_eq_left hΔ

/-- Definitional expansion of `Papers.arxiv_2302_10731.hyparRootNeg` for `Δ < 0`. -/
theorem hyparRootNeg_of_neg {α β ζ γ : ℝ} (hΔ : hyparDeltaNeg α β ζ γ < 0) :
    hyparRootNeg α β ζ γ =
      (2 * α - β ^ 2 * γ) / (3 * α) +
        Real.sign (α ^ 2 + α * β ^ 2 * γ) * (2 * (α + β ^ 2 * γ) / (3 * α)) *
          Real.cos (1 / 3 * ((3 + Real.sign (α ^ 2 + α * β ^ 2 * γ)) * Real.pi +
            Real.arccos ((-hyparQNeg α β ζ γ / 2) /
              (-hyparPNeg α β γ / 3) ^ ((3 : ℝ) / 2)))) :=
  ite_eq_right (not_le_of_gt hΔ)

private lemma hyparNegCubic_eq_depressed {α : ℝ} (hα : α ≠ 0) (β ζ γ x : ℝ) :
    α ^ 2 * x ^ 3 + (α * β ^ 2 * γ - 2 * α ^ 2) * x ^ 2 +
        (α ^ 2 - 2 * α * β ^ 2 * γ) * x + (α * β ^ 2 * γ + β ^ 2 * ζ ^ 2) =
      α ^ 2 * Real.depressedCubic (hyparPNeg α β γ) (hyparQNeg α β ζ γ)
        (x - (2 * α - β ^ 2 * γ) / (3 * α)) := by
  rw [Real.depressedCubic_def, hyparPNeg_def, hyparQNeg_def]
  field_simp [hα]
  ring

private lemma hyparNeg_ratio_neg_of_delta_neg {α β ζ γ : ℝ} (hα : α ≠ 0)
    (hΔ : hyparDeltaNeg α β ζ γ < 0) :
    (α + β ^ 2 * γ) / α < 0 := by
  rw [hyparDeltaNeg_eq_factored hα] at hΔ
  have hpref_nonneg : 0 ≤ β ^ 2 * ζ ^ 2 / α ^ 2 := by positivity
  have hinner_neg : β ^ 2 * ζ ^ 2 / (4 * α ^ 2) + (α + β ^ 2 * γ) ^ 3 / (27 * α ^ 3) < 0 :=
    (mul_neg_iff.mp hΔ).resolve_right (fun h ↦ (not_lt_of_ge hpref_nonneg) h.1) |>.2
  have h2 : 0 ≤ β ^ 2 * ζ ^ 2 / (4 * α ^ 2) := by positivity
  have h3 : (α + β ^ 2 * γ) ^ 3 / (27 * α ^ 3) < 0 := by linarith
  have hcube_neg : ((α + β ^ 2 * γ) / α) ^ 3 < 0 := by
    have h4 : ((α + β ^ 2 * γ) / α) ^ 3 = 27 * ((α + β ^ 2 * γ) ^ 3 / (27 * α ^ 3)) := by ring
    linarith
  by_contra hge
  push Not at hge
  exact (not_le_of_gt hcube_neg) (pow_nonneg hge 3)

private lemma hyparNegCubic_root {α β ζ γ : ℝ} (hα : α ≠ 0) :
    let x := hyparRootNeg α β ζ γ
    α ^ 2 * x ^ 3 + (α * β ^ 2 * γ - 2 * α ^ 2) * x ^ 2 +
      (α ^ 2 - 2 * α * β ^ 2 * γ) * x + (α * β ^ 2 * γ + β ^ 2 * ζ ^ 2) = 0 := by
  intro x
  rw [hyparNegCubic_eq_depressed hα β ζ γ x]
  suffices hdep : Real.depressedCubic (hyparPNeg α β γ) (hyparQNeg α β ζ γ)
      (x - (2 * α - β ^ 2 * γ) / (3 * α)) = 0 by
    rw [hdep, mul_zero]
  by_cases hΔ : 0 ≤ hyparDeltaNeg α β ζ γ
  · have hx_sub : x - (2 * α - β ^ 2 * γ) / (3 * α) =
        Real.cardanoRoot (hyparPNeg α β γ) (hyparQNeg α β ζ γ) := by
      dsimp [x]
      rw [hyparRootNeg_of_nonneg hΔ, Real.cardanoRoot_def, Real.depressedCubicRadicand_def,
        hyparDeltaNeg_def]
      ring_nf
    rw [hx_sub]
    refine Real.depressedCubic_cardanoRoot ?_
    rw [← Real.depressedCubicRadicand_nonneg_iff_discriminant_nonpos,
      Real.depressedCubicRadicand_def]
    have hrad_eq : hyparQNeg α β ζ γ ^ 2 / 4 + hyparPNeg α β γ ^ 3 / 27 =
        hyparDeltaNeg α β ζ γ := by
      rw [hyparDeltaNeg_def]
      ring
    rwa [hrad_eq]
  · have hΔ_lt : hyparDeltaNeg α β ζ γ < 0 := lt_of_not_ge hΔ
    have hratio_neg := hyparNeg_ratio_neg_of_delta_neg hα hΔ_lt
    have hprod_neg : α ^ 2 + α * β ^ 2 * γ < 0 := by
      have hdiv : (α ^ 2 + α * β ^ 2 * γ) / α ^ 2 = (α + β ^ 2 * γ) / α := by
        field_simp [hα]
      have hdiv_neg : (α ^ 2 + α * β ^ 2 * γ) / α ^ 2 < 0 := hdiv ▸ hratio_neg
      have hα2_pos : 0 < α ^ 2 := sq_pos_of_ne_zero hα
      exact (div_neg_iff.mp hdiv_neg).resolve_left (fun h ↦ not_lt_of_gt hα2_pos h.2) |>.1
    have hδ : Real.sign (α ^ 2 + α * β ^ 2 * γ) = -1 := Real.sign_of_neg hprod_neg
    have hp_neg : hyparPNeg α β γ < 0 := by
      rw [hyparPNeg_def]
      have hne : α + β ^ 2 * γ ≠ 0 := by
        intro hz
        rw [hz, zero_div] at hratio_neg
        exact lt_irrefl 0 hratio_neg
      have hsq : 0 < (α + β ^ 2 * γ) ^ 2 := sq_pos_of_ne_zero hne
      have hden : 0 < 3 * α ^ 2 := by positivity
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hsq) hden
    have hsqrt_eq : Real.sqrt (-hyparPNeg α β γ / 3) = -(α + β ^ 2 * γ) / (3 * α) := by
      rw [hyparPNeg_def]
      have heq : -(-((α + β ^ 2 * γ) ^ 2) / (3 * α ^ 2)) / 3 =
          (-(α + β ^ 2 * γ) / (3 * α)) ^ 2 := by
        field_simp [hα]
      rw [heq, Real.sqrt_sq]
      have hdiv3 : -(α + β ^ 2 * γ) / (3 * α) = -((α + β ^ 2 * γ) / α) / 3 := by ring
      linarith
    have hx_sub : x - (2 * α - β ^ 2 * γ) / (3 * α) =
        2 * Real.sqrt (-hyparPNeg α β γ / 3) *
          Real.cos ((Real.arccos ((-hyparQNeg α β ζ γ / 2) /
            (-hyparPNeg α β γ / 3) ^ ((3 : ℝ) / 2)) + 2 * ((1 : ℤ) : ℝ) * Real.pi) / 3) := by
      dsimp [x]
      rw [hyparRootNeg_of_neg hΔ_lt, hδ, hsqrt_eq]
      norm_num
      ring_nf
    rw [hx_sub]
    refine depressedCubic_cos_root hp_neg ?_ 1 rfl
    rw [← hyparDeltaNeg_def]
    exact hΔ_lt

private lemma hyparNeg_exists_root_Ioo {β ζ γ : ℝ} (α : ℝ) (hβ : 0 < β) (hζ : 0 < ζ)
    (hcond : α * (γ - α / β ^ 2) < -ζ ^ 2 / 4) :
    ∃ r ∈ Set.Ioo (-1 : ℝ) 1,
      α ^ 2 * r ^ 3 + (α * β ^ 2 * γ - 2 * α ^ 2) * r ^ 2 +
        (α ^ 2 - 2 * α * β ^ 2 * γ) * r + (α * β ^ 2 * γ + β ^ 2 * ζ ^ 2) = 0 := by
  let f : ℝ → ℝ := fun r ↦
    α ^ 2 * r ^ 3 + (α * β ^ 2 * γ - 2 * α ^ 2) * r ^ 2 +
      (α ^ 2 - 2 * α * β ^ 2 * γ) * r + (α * β ^ 2 * γ + β ^ 2 * ζ ^ 2)
  have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) := by
    dsimp [f]
    fun_prop
  have hf_neg_one : f (-1) < 0 := by
    dsimp [f]
    have hval : α ^ 2 * (-1 : ℝ) ^ 3 + (α * β ^ 2 * γ - 2 * α ^ 2) * (-1 : ℝ) ^ 2 +
        (α ^ 2 - 2 * α * β ^ 2 * γ) * (-1 : ℝ) + (α * β ^ 2 * γ + β ^ 2 * ζ ^ 2) =
        4 * β ^ 2 * (α * (γ - α / β ^ 2) + ζ ^ 2 / 4) := by
      field_simp [hβ.ne']
      ring
    rw [hval]
    have hsum_neg : α * (γ - α / β ^ 2) + ζ ^ 2 / 4 < 0 := by linarith
    exact mul_neg_of_pos_of_neg (by positivity) hsum_neg
  have hf_pos_one : 0 < f 1 := by
    dsimp [f]
    have hval : α ^ 2 * (1 : ℝ) ^ 3 + (α * β ^ 2 * γ - 2 * α ^ 2) * (1 : ℝ) ^ 2 +
        (α ^ 2 - 2 * α * β ^ 2 * γ) * (1 : ℝ) + (α * β ^ 2 * γ + β ^ 2 * ζ ^ 2) =
        β ^ 2 * ζ ^ 2 := by ring
    rw [hval]
    positivity
  have hzero_mem : (0 : ℝ) ∈ Set.Ioo (f (-1)) (f 1) := ⟨hf_neg_one, hf_pos_one⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1) hf_cont hzero_mem
  exact ⟨r, hr_mem, hr_eq⟩

/-- The explicit root `Papers.arxiv_2302_10731.hyparRootNeg α β ζ γ` lies in the open interval
`(-1, 1)` under the hypotheses of Subsection 7.1. -/
theorem hyparRootNeg_mem_Ioo {α β ζ γ : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (hζ : 0 < ζ)
    (hcond : α * (γ - α / β ^ 2) < -ζ ^ 2 / 4) :
    hyparRootNeg α β ζ γ ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨r, hr_Ioo, hr_eq⟩ := hyparNeg_exists_root_Ioo α hβ hζ hcond
  have hdep_r : Real.depressedCubic (hyparPNeg α β γ) (hyparQNeg α β ζ γ)
      (r - (2 * α - β ^ 2 * γ) / (3 * α)) = 0 := by
    have h := hyparNegCubic_eq_depressed hα β ζ γ r
    rw [hr_eq] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hα)
  by_cases hΔ_pos : 0 < hyparDeltaNeg α β ζ γ
  · have hdisc : Real.depressedCubicDiscriminant (hyparPNeg α β γ) (hyparQNeg α β ζ γ) < 0 := by
      have hrad : Real.depressedCubicRadicand (hyparPNeg α β γ) (hyparQNeg α β ζ γ) =
          hyparDeltaNeg α β ζ γ := by
        rw [Real.depressedCubicRadicand_def, hyparDeltaNeg_def]
        ring
      have hneg : 0 < -Real.depressedCubicDiscriminant (hyparPNeg α β γ)
          (hyparQNeg α β ζ γ) / 108 := by
        rw [← Real.depressedCubicRadicand_eq_neg_discriminant_div, hrad]
        exact hΔ_pos
      linarith
    have huniq := (Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hdisc
      (r - (2 * α - β ^ 2 * γ) / (3 * α))).mp hdep_r
    have hx_eq : hyparRootNeg α β ζ γ = r := by
      rw [hyparRootNeg_of_nonneg hΔ_pos.le]
      have hcard : Real.cardanoRoot (hyparPNeg α β γ) (hyparQNeg α β ζ γ) =
          Real.signedCbrt (-hyparQNeg α β ζ γ / 2 + √(hyparDeltaNeg α β ζ γ)) +
          Real.signedCbrt (-hyparQNeg α β ζ γ / 2 - √(hyparDeltaNeg α β ζ γ)) := by
        rw [Real.cardanoRoot_def, Real.depressedCubicRadicand_def, hyparDeltaNeg_def]
        ring_nf
      linarith
    rwa [hx_eq]
  · push Not at hΔ_pos
    rcases hΔ_pos.eq_or_lt with hΔ_zero | hΔ_neg
    · set s := Real.signedCbrt (-hyparQNeg α β ζ γ / 2)
      have hfact := hyparDeltaNeg_eq_factored hα β ζ γ
      rw [hΔ_zero] at hfact
      have hpref_pos : 0 < β ^ 2 * ζ ^ 2 / α ^ 2 := by positivity
      have hinner_zero :
          β ^ 2 * ζ ^ 2 / (4 * α ^ 2) + (α + β ^ 2 * γ) ^ 3 / (27 * α ^ 3) = 0 :=
        (mul_eq_zero.mp hfact.symm).resolve_left hpref_pos.ne'
      have hcube : ((α + β ^ 2 * γ) / (3 * α)) ^ 3 = -(β ^ 2 * ζ ^ 2 / (4 * α ^ 2)) := by
        have h1 : ((α + β ^ 2 * γ) / (3 * α)) ^ 3 = (α + β ^ 2 * γ) ^ 3 / (27 * α ^ 3) := by
          ring
        linarith
      have hq_half : -hyparQNeg α β ζ γ / 2 = ((α + β ^ 2 * γ) / (3 * α)) ^ 3 := by
        rw [hyparQNeg_def]
        have h2 : 2 * (α + β ^ 2 * γ) ^ 3 / (27 * α ^ 3) =
            2 * ((α + β ^ 2 * γ) / (3 * α)) ^ 3 := by ring
        rw [h2, hcube]
        ring
      have hs_eq : s = (α + β ^ 2 * γ) / (3 * α) := by
        dsimp [s]
        rw [hq_half, Real.signedCbrt_cube]
      have hs_neg : s < 0 := by
        have hneg3 : s ^ 3 < 0 := by
          rw [hs_eq, hcube]
          linarith [show 0 < β ^ 2 * ζ ^ 2 / (4 * α ^ 2) by positivity]
        by_contra hs_nonneg
        push Not at hs_nonneg
        exact (not_le_of_gt hneg3) (pow_nonneg hs_nonneg 3)
      have hq_eq : hyparQNeg α β ζ γ = -2 * s ^ 3 := by
        have hs3 : s ^ 3 = -hyparQNeg α β ζ γ / 2 := Real.signedCbrt_pow_three _
        linarith
      have hp_eq : hyparPNeg α β γ = -3 * s ^ 2 := by
        rw [hyparPNeg_def, hs_eq]
        ring
      have hfactor : Real.depressedCubic (hyparPNeg α β γ) (hyparQNeg α β ζ γ)
          (r - (2 * α - β ^ 2 * γ) / (3 * α)) =
          (r - (2 * α - β ^ 2 * γ) / (3 * α) - 2 * s) *
            (r - (2 * α - β ^ 2 * γ) / (3 * α) + s) ^ 2 := by
        rw [Real.depressedCubic_def, hp_eq, hq_eq]
        ring
      rw [hfactor, mul_eq_zero] at hdep_r
      have hdbl_gt : 1 < (2 * α - β ^ 2 * γ) / (3 * α) - s := by
        rw [hs_eq]
        have hlin : (2 * α - β ^ 2 * γ) / (3 * α) - (α + β ^ 2 * γ) / (3 * α) - 1 =
            -2 * ((α + β ^ 2 * γ) / (3 * α)) := by
          field_simp [hα]
          ring
        have hpos : 0 < -2 * ((α + β ^ 2 * γ) / (3 * α)) := by
          rw [← hs_eq]
          linarith
        linarith
      have hnot_dbl : r - (2 * α - β ^ 2 * γ) / (3 * α) + s ≠ 0 := by
        linarith [hr_Ioo.2]
      have hr_lin : r - (2 * α - β ^ 2 * γ) / (3 * α) - 2 * s = 0 :=
        hdep_r.resolve_right (pow_ne_zero 2 hnot_dbl)
      have hx_eq : hyparRootNeg α β ζ γ = r := by
        rw [hyparRootNeg_of_nonneg hΔ_zero.ge, hΔ_zero, Real.sqrt_zero, add_zero, sub_zero]
        change (2 * α - β ^ 2 * γ) / (3 * α) + s + s = r
        linarith
      rwa [hx_eq]
    · have hratio_neg := hyparNeg_ratio_neg_of_delta_neg hα hΔ_neg
      have hprod_neg : α ^ 2 + α * β ^ 2 * γ < 0 := by
        have hdiv : (α ^ 2 + α * β ^ 2 * γ) / α ^ 2 = (α + β ^ 2 * γ) / α := by
          field_simp [hα]
        have hdiv_neg : (α ^ 2 + α * β ^ 2 * γ) / α ^ 2 < 0 := hdiv ▸ hratio_neg
        have hα2_pos : 0 < α ^ 2 := sq_pos_of_ne_zero hα
        exact (div_neg_iff.mp hdiv_neg).resolve_left (fun h ↦ not_lt_of_gt hα2_pos h.2) |>.1
      have hδ : Real.sign (α ^ 2 + α * β ^ 2 * γ) = -1 := Real.sign_of_neg hprod_neg
      have hp_neg : hyparPNeg α β γ < 0 := by
        rw [hyparPNeg_def]
        have hne : α + β ^ 2 * γ ≠ 0 := by
          intro hz
          rw [hz, zero_div] at hratio_neg
          exact lt_irrefl 0 hratio_neg
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hne)) (by positivity)
      have hsqrt_eq : Real.sqrt (-hyparPNeg α β γ / 3) = -(α + β ^ 2 * γ) / (3 * α) := by
        rw [hyparPNeg_def]
        have heq : -(-((α + β ^ 2 * γ) ^ 2) / (3 * α ^ 2)) / 3 =
            (-(α + β ^ 2 * γ) / (3 * α)) ^ 2 := by
          field_simp [hα]
        rw [heq, Real.sqrt_sq]
        have hdiv3 : -(α + β ^ 2 * γ) / (3 * α) = -((α + β ^ 2 * γ) / α) / 3 := by ring
        linarith
      set x₀ := (2 * α - β ^ 2 * γ) / (3 * α)
      set θ := Real.arccos ((-hyparQNeg α β ζ γ / 2) / (-hyparPNeg α β γ / 3) ^ ((3 : ℝ) / 2))
      set r1 := 2 * Real.sqrt (-hyparPNeg α β γ / 3) * Real.cos ((θ + 2 * Real.pi) / 3)
      set r2 := 2 * Real.sqrt (-hyparPNeg α β γ / 3) * Real.cos ((θ + 4 * Real.pi) / 3)
      set r0 := 2 * Real.sqrt (-hyparPNeg α β γ / 3) * Real.cos (θ / 3)
      have hord := depressedCubic_roots_order hp_neg hΔ_neg
      change r1 < -Real.sqrt (-hyparPNeg α β γ / 3) ∧
        -Real.sqrt (-hyparPNeg α β γ / 3) < r2 ∧
        r2 < Real.sqrt (-hyparPNeg α β γ / 3) ∧
        Real.sqrt (-hyparPNeg α β γ / 3) < r0 at hord
      have hxm_one : x₀ - Real.sqrt (-hyparPNeg α β γ / 3) = 1 := by
        rw [hsqrt_eq]
        dsimp [x₀]
        field_simp [hα]
        ring
      have hx_eq : hyparRootNeg α β ζ γ = x₀ + r1 := by
        rw [hyparRootNeg_of_neg hΔ_neg, hδ]
        dsimp [x₀, r1, θ]
        rw [hsqrt_eq]
        ring_nf
      have hr1_root : Real.depressedCubic (hyparPNeg α β γ) (hyparQNeg α β ζ γ) r1 = 0 := by
        simpa [r1, θ] using depressedCubic_cos_root hp_neg hΔ_neg 1 rfl
      have hr2_root : Real.depressedCubic (hyparPNeg α β γ) (hyparQNeg α β ζ γ) r2 = 0 := by
        have harg2 : (θ + 4 * Real.pi) / 3 = (θ + 2 * ((2 : ℤ) : ℝ) * Real.pi) / 3 := by ring
        simpa [r2, θ, harg2] using depressedCubic_cos_root hp_neg hΔ_neg 2 rfl
      have hr0_root : Real.depressedCubic (hyparPNeg α β γ) (hyparQNeg α β ζ γ) r0 = 0 := by
        simpa [r0, θ] using depressedCubic_cos_root hp_neg hΔ_neg 0 rfl
      have hr_mem : r - x₀ = r1 ∨ r - x₀ = r2 ∨ r - x₀ = r0 := by
        have hfactor :
            Real.depressedCubic (hyparPNeg α β γ) (hyparQNeg α β ζ γ) (r - x₀) =
              (r - x₀ - r1) * (r - x₀ - r2) * (r - x₀ - r0) := by
          have hs1 : r1 + r2 + r0 = 0 := by
            have hsum_cos : Real.cos ((θ + 2 * Real.pi) / 3) +
                Real.cos ((θ + 4 * Real.pi) / 3) + Real.cos (θ / 3) = 0 := by
              have h1 : (θ + 2 * Real.pi) / 3 = θ / 3 + 2 * Real.pi / 3 := by ring
              have h2 : (θ + 4 * Real.pi) / 3 = θ / 3 + 4 * Real.pi / 3 := by ring
              rw [h1, h2, Real.cos_add, Real.cos_add]
              have hc1 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
                have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
                rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
              have hc2 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
                have harg : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
                rw [harg, Real.cos_add_pi, Real.cos_pi_div_three]
              have hs_sum : Real.sin (4 * Real.pi / 3) = -Real.sin (2 * Real.pi / 3) := by
                have harg : 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 := by ring
                rw [harg, Real.sin_two_pi_sub]
              rw [hc1, hc2, hs_sum]
              ring
            dsimp [r1, r2, r0]
            calc
              2 * Real.sqrt (-hyparPNeg α β γ / 3) * Real.cos ((θ + 2 * Real.pi) / 3) +
                  2 * Real.sqrt (-hyparPNeg α β γ / 3) * Real.cos ((θ + 4 * Real.pi) / 3) +
                  2 * Real.sqrt (-hyparPNeg α β γ / 3) * Real.cos (θ / 3)
                  = 2 * Real.sqrt (-hyparPNeg α β γ / 3) *
                      (Real.cos ((θ + 2 * Real.pi) / 3) +
                        Real.cos ((θ + 4 * Real.pi) / 3) + Real.cos (θ / 3)) := by ring
              _ = 0 := by rw [hsum_cos, mul_zero]
          have hs2 : r1 * r2 + r1 * r0 + r2 * r0 = hyparPNeg α β γ := by
            have hr1_eq : r1 ^ 3 + hyparPNeg α β γ * r1 + hyparQNeg α β ζ γ = 0 := by
              simpa [Real.depressedCubic_def] using hr1_root
            have hr2_eq : r2 ^ 3 + hyparPNeg α β γ * r2 + hyparQNeg α β ζ γ = 0 := by
              simpa [Real.depressedCubic_def] using hr2_root
            have h12 : r1 ^ 2 + r1 * r2 + r2 ^ 2 + hyparPNeg α β γ = 0 := by
              have hfac : (r1 - r2) * (r1 ^ 2 + r1 * r2 + r2 ^ 2 + hyparPNeg α β γ) = 0 := by
                linarith
              exact (mul_eq_zero.mp hfac).resolve_left (by linarith [hord.1, hord.2.1])
            have hsub0 : r0 = -(r1 + r2) := by linarith
            rw [hsub0]
            linarith
          have hs3 : r1 * r2 * r0 = -hyparQNeg α β ζ γ := by
            have hr1_eq : r1 ^ 3 + hyparPNeg α β γ * r1 + hyparQNeg α β ζ γ = 0 := by
              simpa [Real.depressedCubic_def] using hr1_root
            have h12 : r1 ^ 2 + r1 * r2 + r2 ^ 2 + hyparPNeg α β γ = 0 := by
              have hr2_eq : r2 ^ 3 + hyparPNeg α β γ * r2 + hyparQNeg α β ζ γ = 0 := by
                simpa [Real.depressedCubic_def] using hr2_root
              have hfac : (r1 - r2) * (r1 ^ 2 + r1 * r2 + r2 ^ 2 + hyparPNeg α β γ) = 0 := by
                linarith
              exact (mul_eq_zero.mp hfac).resolve_left (by linarith [hord.1, hord.2.1])
            have hsub0 : r0 = -(r1 + r2) := by linarith
            have hid : r1 * r2 * (-(r1 + r2)) + hyparQNeg α β ζ γ =
                (r1 ^ 3 + hyparPNeg α β γ * r1 + hyparQNeg α β ζ γ) -
                  r1 * (r1 ^ 2 + r1 * r2 + r2 ^ 2 + hyparPNeg α β γ) := by ring
            have hzero : r1 * r2 * (-(r1 + r2)) + hyparQNeg α β ζ γ = 0 := by
              rw [hid, hr1_eq, h12, mul_zero, sub_zero]
            rw [hsub0]
            linarith
          rw [Real.depressedCubic_def]
          calc
            (r - x₀) ^ 3 + hyparPNeg α β γ * (r - x₀) + hyparQNeg α β ζ γ
                = (r - x₀) ^ 3 - (r1 + r2 + r0) * (r - x₀) ^ 2 +
                    (r1 * r2 + r1 * r0 + r2 * r0) * (r - x₀) - r1 * r2 * r0 := by
                  rw [hs1, hs2, hs3]
                  ring
            _ = (r - x₀ - r1) * (r - x₀ - r2) * (r - x₀ - r0) := by ring
        rw [hfactor] at hdep_r
        rcases mul_eq_zero.mp hdep_r with h12 | h0
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
        · exact Or.inr (Or.inr (sub_eq_zero.mp h0))
      have hr2_gt_one : 1 < x₀ + r2 := by linarith [hord.2.1, hxm_one]
      have hr0_gt_one : 1 < x₀ + r0 := by linarith [hord.2.1, hord.2.2.1, hord.2.2.2, hxm_one]
      rcases hr_mem with h1 | h2 | h3
      · have : hyparRootNeg α β ζ γ = r := by linarith
        rwa [this]
      · exfalso
        linarith [hr_Ioo.2]
      · exfalso
        linarith [hr_Ioo.2]

private lemma hyparNeg_eq_zero {α β ζ γ : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (hζ : 0 < ζ)
    (hcond : α * (γ - α / β ^ 2) < -ζ ^ 2 / 4) :
    let x := hyparRootNeg α β ζ γ
    2 * ζ ^ 2 / (1 - x) ^ 2 + 2 * α ^ 2 * x / β ^ 2 + 2 * α * γ = 0 := by
  intro x
  have hx_mem := hyparRootNeg_mem_Ioo hα hβ hζ hcond
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx_mem.2.ne'
  have hcubic := hyparNegCubic_root (β := β) (ζ := ζ) (γ := γ) hα
  change α ^ 2 * x ^ 3 + (α * β ^ 2 * γ - 2 * α ^ 2) * x ^ 2 +
      (α ^ 2 - 2 * α * β ^ 2 * γ) * x + (α * β ^ 2 * γ + β ^ 2 * ζ ^ 2) = 0 at hcubic
  have hmul : (β ^ 2 * (1 - x) ^ 2 / 2) *
      (2 * ζ ^ 2 / (1 - x) ^ 2 + 2 * α ^ 2 * x / β ^ 2 + 2 * α * γ) =
      α ^ 2 * x ^ 3 + (α * β ^ 2 * γ - 2 * α ^ 2) * x ^ 2 +
        (α ^ 2 - 2 * α * β ^ 2 * γ) * x + (α * β ^ 2 * γ + β ^ 2 * ζ ^ 2) := by
    field_simp [hx1, hβ.ne']
    ring
  rw [hcubic] at hmul
  have hpos : 0 < β ^ 2 * (1 - x) ^ 2 / 2 := by positivity
  exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'

/-- **Subsection 7.1 main theorem (`hyparProjSet` form)**:
for a real Hilbert space `X`, `α ≠ 0`, `β > 0`, `z ≠ 0`, and `γ : ℝ` satisfying
`α * (γ - α / β ^ 2) < -‖z‖ ^ 2 / 4`, the root
`x := hyparRootNeg α β ‖z‖ γ` satisfies `-1 < x < 1` and the projection onto `hyparSet α`
with respect to `hyparNorm β` is the singleton
`{((1 - x)⁻¹ • z, (1 - x)⁻¹ • (-z), γ + α * x / β ^ 2)}`. -/
theorem hyparProjSet_neg {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {α β γ : ℝ} (hα : α ≠ 0) (hβ : 0 < β) {z : X} (hz : z ≠ 0)
    (hcond : α * (γ - α / β ^ 2) < -‖z‖ ^ 2 / 4) :
    let x := hyparRootNeg α β ‖z‖ γ
    x ∈ Set.Ioo (-1 : ℝ) 1 ∧
      hyparProjSet α β (z, -z, γ) =
        {((1 - x)⁻¹ • z, (1 - x)⁻¹ • (-z), γ + α * x / β ^ 2)} := by
  intro x
  have hζ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hx_mem : x ∈ Set.Ioo (-1 : ℝ) 1 := hyparRootNeg_mem_Ioo hα hβ hζ hcond
  have heq : 2 * ‖z‖ ^ 2 / (1 - x) ^ 2 + 2 * α ^ 2 * x / β ^ 2 + 2 * α * γ = 0 :=
    hyparNeg_eq_zero hα hβ hζ hcond
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx_mem.2.ne'
  set a : X := (1 - x)⁻¹ • z
  set σ₀ : ℝ := γ + α * x / β ^ 2
  set p₀ : X × X × ℝ := (a, -a, σ₀)
  have hp₀_eq : ((1 - x)⁻¹ • z, (1 - x)⁻¹ • (-z), γ + α * x / β ^ 2) = p₀ := by
    simp [p₀, a, σ₀, smul_neg]
  have ha_norm : ‖a‖ ^ 2 = ‖z‖ ^ 2 / (1 - x) ^ 2 := by
    dsimp [a]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
    ring
  have hp₀_mem : p₀ ∈ hyparSet α := by
    rw [mem_hyparSet_iff]
    dsimp [p₀]
    rw [inner_neg_right, real_inner_self_eq_norm_sq, ha_norm]
    dsimp [σ₀]
    have heq' : 2 * (‖z‖ ^ 2 / (1 - x) ^ 2) + 2 * (α ^ 2 * x / β ^ 2) + 2 * α * γ = 0 :=
      calc
        2 * (‖z‖ ^ 2 / (1 - x) ^ 2) + 2 * (α ^ 2 * x / β ^ 2) + 2 * α * γ
            = 2 * ‖z‖ ^ 2 / (1 - x) ^ 2 + 2 * α ^ 2 * x / β ^ 2 + 2 * α * γ := by ring
        _ = 0 := heq
    have hmul : α * (γ + α * x / β ^ 2) = α ^ 2 * x / β ^ 2 + α * γ := by ring
    linarith [heq', hmul]
  have hx_abs : |x| < 1 := abs_lt.mpr hx_mem
  have hz_a : a - z = x • a := by
    dsimp [a]
    have hcoeff : (1 - x)⁻¹ - 1 = x * (1 - x)⁻¹ := by
      field_simp [hx1]
      ring
    calc
      (1 - x)⁻¹ • z - z = ((1 - x)⁻¹ - 1) • z := by rw [sub_smul, one_smul]
      _ = (x * (1 - x)⁻¹) • z := by rw [hcoeff]
      _ = x • ((1 - x)⁻¹ • z) := mul_smul x (1 - x)⁻¹ z
  have hdiff_sq : ∀ q : X × X × ℝ, q ∈ hyparSet α →
      hyparNorm β (z - q.1, -z - q.2.1, γ - q.2.2) ^ 2 -
          hyparNorm β (z - p₀.1, -z - p₀.2.1, γ - p₀.2.2) ^ 2 =
        ‖q.1 - a‖ ^ 2 + ‖q.2.1 + a‖ ^ 2 + 2 * x * ⟪q.1 - a, q.2.1 + a⟫_ℝ +
          β ^ 2 * (q.2.2 - σ₀) ^ 2 := by
    intro q hq
    rw [hyparNorm_sq, hyparNorm_sq]
    have hquv : ⟪q.1, q.2.1⟫_ℝ = α * q.2.2 := (mem_hyparSet_iff.mp hq)
    have hpuv : ⟪a, -a⟫_ℝ = α * σ₀ := (mem_hyparSet_iff.mp hp₀_mem)
    have haa : ‖a‖ ^ 2 = -(α * σ₀) := by
      rw [inner_neg_right, real_inner_self_eq_norm_sq] at hpuv
      linarith
    have h1 : z - q.1 = -(q.1 - a) - x • a := by
      have : z = a - x • a := by
        rw [← hz_a]
        abel
      rw [this]
      abel
    have h2 : -z - q.2.1 = -(q.2.1 + a) + x • a := by
      have : -z = -a + x • a := by
        rw [← hz_a]
        abel
      rw [this]
      abel
    have h10 : z - p₀.1 = -(x • a) := by
      dsimp [p₀]
      rw [← hz_a]
      abel
    have h20 : -z - p₀.2.1 = x • a := by
      dsimp [p₀]
      rw [← hz_a]
      abel
    have h3 : γ - q.2.2 = -(q.2.2 - σ₀) - α * x / β ^ 2 := by
      dsimp [σ₀]
      ring
    have h30 : γ - p₀.2.2 = -(α * x / β ^ 2) := by
      dsimp [p₀, σ₀]
      ring
    have hnsq1 : ‖-(q.1 - a) - x • a‖ ^ 2 =
        ‖q.1 - a‖ ^ 2 + 2 * x * ⟪q.1 - a, a⟫_ℝ + ‖x • a‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_neg, inner_neg_left, real_inner_smul_right]
      ring
    have hnsq2 : ‖-(q.2.1 + a) + x • a‖ ^ 2 =
        ‖q.2.1 + a‖ ^ 2 - 2 * x * ⟪q.2.1 + a, a⟫_ℝ + ‖x • a‖ ^ 2 := by
      rw [norm_add_sq_real, norm_neg, inner_neg_left, real_inner_smul_right]
      ring
    have hinner_cross : ⟪q.1 - a, q.2.1 + a⟫_ℝ =
        ⟪q.1 - a, a⟫_ℝ - ⟪q.2.1 + a, a⟫_ℝ + α * (q.2.2 - σ₀) := by
      rw [inner_sub_left, inner_add_right, inner_add_right, inner_add_left,
        real_inner_comm q.2.1 a, real_inner_self_eq_norm_sq, haa, hquv]
      have hqa : ⟪q.1 - a, a⟫_ℝ = ⟪q.1, a⟫_ℝ - ⟪a, a⟫_ℝ := inner_sub_left q.1 a a
      rw [hqa, real_inner_self_eq_norm_sq, haa]
      ring
    rw [h1, h2, h10, h20, h3, h30, hnsq1, hnsq2, norm_neg, hinner_cross]
    field_simp [hβ.ne']
    ring
  have hp₀_proj : p₀ ∈ hyparProjSet α β (z, -z, γ) := by
    rw [mem_hyparProjSet_iff]
    refine ⟨hp₀_mem, fun q hq ↦ ?_⟩
    have hcs := quadratic_cauchy_schwarz_neg hx_abs (q.1 - a) (q.2.1 + a)
    have hge : 0 ≤ hyparNorm β (z - q.1, -z - q.2.1, γ - q.2.2) ^ 2 -
        hyparNorm β (z - p₀.1, -z - p₀.2.1, γ - p₀.2.2) ^ 2 := by
      rw [hdiff_sq q hq]
      have hterm : 0 ≤ β ^ 2 * (q.2.2 - σ₀) ^ 2 := by positivity
      linarith
    have hsq_le : hyparNorm β (z - p₀.1, -z - p₀.2.1, γ - p₀.2.2) ^ 2 ≤
        hyparNorm β (z - q.1, -z - q.2.1, γ - q.2.2) ^ 2 := by linarith
    nlinarith [hyparNorm_nonneg β (z - p₀.1, -z - p₀.2.1, γ - p₀.2.2),
      hyparNorm_nonneg β (z - q.1, -z - q.2.1, γ - q.2.2)]
  refine ⟨hx_mem, ?_⟩
  rw [hp₀_eq]
  ext q
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hp₀_proj⟩
  obtain ⟨hqS, hq_min⟩ := mem_hyparProjSet_iff.mp hq
  have hle_norm : hyparNorm β (z - q.1, -z - q.2.1, γ - q.2.2) ≤
      hyparNorm β (z - p₀.1, -z - p₀.2.1, γ - p₀.2.2) := hq_min p₀ hp₀_mem
  have hle_sq : hyparNorm β (z - q.1, -z - q.2.1, γ - q.2.2) ^ 2 ≤
      hyparNorm β (z - p₀.1, -z - p₀.2.1, γ - p₀.2.2) ^ 2 := by
    nlinarith [hyparNorm_nonneg β (z - q.1, -z - q.2.1, γ - q.2.2),
      hyparNorm_nonneg β (z - p₀.1, -z - p₀.2.1, γ - p₀.2.2)]
  have hcs := quadratic_cauchy_schwarz_neg hx_abs (q.1 - a) (q.2.1 + a)
  have hsum_le : (1 - |x|) * (‖q.1 - a‖ ^ 2 + ‖q.2.1 + a‖ ^ 2) + β ^ 2 * (q.2.2 - σ₀) ^ 2 ≤ 0 := by
    have := hdiff_sq q hqS
    linarith
  have h1mx : 0 < 1 - |x| := sub_pos.mpr hx_abs
  have hq1_zero : ‖q.1 - a‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖q.1 - a‖, sq_nonneg ‖q.2.1 + a‖, sq_nonneg (q.2.2 - σ₀),
      sq_nonneg β]
  have hq2_zero : ‖q.2.1 + a‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖q.1 - a‖, sq_nonneg ‖q.2.1 + a‖, sq_nonneg (q.2.2 - σ₀),
      sq_nonneg β]
  have hq3_zero : (q.2.2 - σ₀) ^ 2 = 0 := by
    have h3 : β ^ 2 * (q.2.2 - σ₀) ^ 2 ≤ 0 := by linarith [hcs.1]
    have h4 : 0 ≤ β ^ 2 * (q.2.2 - σ₀) ^ 2 := by positivity
    have h5 : β ^ 2 * (q.2.2 - σ₀) ^ 2 = 0 := le_antisymm h3 h4
    exact (mul_eq_zero.mp h5).resolve_left (pow_ne_zero 2 hβ.ne')
  have h1_eq : q.1 = a := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hq1_zero))
  have h2_eq : q.2.1 = -a :=
    eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hq2_zero))
  have h3_eq : q.2.2 = σ₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp hq3_zero)
  exact Prod.ext h1_eq (Prod.ext h2_eq h3_eq)

/-- **Subsection 7.1 main theorem (`Metric.metricProjSet` form in the weighted Hilbert product
space)**: under `hyparEmbed β`, `Metric.metricProjSet` at `hyparEmbed β (z, -z, γ)` onto
`hyparEmbed β '' hyparSet α` is the singleton `{hyparEmbed β ((1 - x)⁻¹ • z, (1 - x)⁻¹ • (-z),
γ + α * x / β ^ 2)}`. -/
theorem metricProjSet_hyparEmbed_neg {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {α β γ : ℝ} (hα : α ≠ 0) (hβ : 0 < β) {z : X} (hz : z ≠ 0)
    (hcond : α * (γ - α / β ^ 2) < -‖z‖ ^ 2 / 4) :
    let x := hyparRootNeg α β ‖z‖ γ
    Metric.metricProjSet (hyparEmbed β '' hyparSet α) (hyparEmbed β (z, -z, γ)) =
      {hyparEmbed β ((1 - x)⁻¹ • z, (1 - x)⁻¹ • (-z), γ + α * x / β ^ 2)} := by
  intro x
  have hproj := (hyparProjSet_neg hα hβ hz hcond).2
  rw [hyparProjSet_eq_preimage_metricProjSet hβ.ne'] at hproj
  have hsurj : Function.Surjective (hyparEmbed (X := X) β) := hyparEmbed_surjective hβ.ne'
  have himg := congr_arg (fun s ↦ hyparEmbed β '' s) hproj
  have himg' :
      hyparEmbed β '' (hyparEmbed β ⁻¹'
        Metric.metricProjSet (hyparEmbed β '' hyparSet α) (hyparEmbed β (z, -z, γ))) =
        hyparEmbed β '' {((1 - x)⁻¹ • z, (1 - x)⁻¹ • (-z), γ + α * x / β ^ 2)} := himg
  rwa [Set.image_preimage_eq _ hsurj, Set.image_singleton] at himg'

/-- Under the hypotheses of Subsection 7.1, `hyparEmbed β (z, -z, γ)` belongs to the
unique-nearest-point locus `Metric.unpSet (hyparEmbed β '' hyparSet α)`. -/
theorem hyparEmbed_neg_mem_unpSet {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {α β γ : ℝ} (hα : α ≠ 0) (hβ : 0 < β) {z : X} (hz : z ≠ 0)
    (hcond : α * (γ - α / β ^ 2) < -‖z‖ ^ 2 / 4) :
    hyparEmbed β (z, -z, γ) ∈ Metric.unpSet (hyparEmbed β '' hyparSet α) := by
  rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff,
    metricProjSet_hyparEmbed_neg hα hβ hz hcond]
  exact ⟨_, rfl, fun _ h ↦ h⟩

/-- Under the hypotheses of Subsection 7.1, `Metric.nearestPointProj` onto
`hyparEmbed β '' hyparSet α` evaluates explicitly at `hyparEmbed β (z, -z, γ)`. -/
theorem nearestPointProj_hyparEmbed_neg {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {α β γ : ℝ} (hα : α ≠ 0) (hβ : 0 < β) {z : X} (hz : z ≠ 0)
    (hcond : α * (γ - α / β ^ 2) < -‖z‖ ^ 2 / 4) :
    let x := hyparRootNeg α β ‖z‖ γ
    Metric.nearestPointProj (hyparEmbed β '' hyparSet α) (hyparEmbed β (z, -z, γ)) =
      hyparEmbed β ((1 - x)⁻¹ • z, (1 - x)⁻¹ • (-z), γ + α * x / β ^ 2) := by
  intro x
  have hunp := hyparEmbed_neg_mem_unpSet hα hβ hz hcond
  have hmem := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
  rw [metricProjSet_hyparEmbed_neg hα hβ hz hcond, Set.mem_singleton_iff] at hmem
  exact hmem

end CaseOne

/-! ### Subsection 7.2: Projection of `(z, z, γ)` onto `S` -/

section CaseTwo

/-- The depressed cubic coefficient `p` of Subsection 7.2:
`p = -((β ^ 2 * γ - α) ^ 2) / (3 * α ^ 2)`. -/
noncomputable def hyparPPos (α β γ : ℝ) : ℝ :=
  -((β ^ 2 * γ - α) ^ 2) / (3 * α ^ 2)

/-- Definitional expansion of `Papers.arxiv_2302_10731.hyparPPos`. -/
theorem hyparPPos_def (α β γ : ℝ) :
    hyparPPos α β γ = -((β ^ 2 * γ - α) ^ 2) / (3 * α ^ 2) := rfl

/-- The depressed cubic coefficient `q` of Subsection 7.2:
`q = 2 * (β ^ 2 * γ - α) ^ 3 / (27 * α ^ 3) - β ^ 2 * ζ ^ 2 / α ^ 2`. -/
noncomputable def hyparQPos (α β ζ γ : ℝ) : ℝ :=
  2 * (β ^ 2 * γ - α) ^ 3 / (27 * α ^ 3) - β ^ 2 * ζ ^ 2 / α ^ 2

/-- Definitional expansion of `Papers.arxiv_2302_10731.hyparQPos`. -/
theorem hyparQPos_def (α β ζ γ : ℝ) :
    hyparQPos α β ζ γ =
      2 * (β ^ 2 * γ - α) ^ 3 / (27 * α ^ 3) - β ^ 2 * ζ ^ 2 / α ^ 2 := rfl

/-- The cubic discriminant `Δ = (p / 3) ^ 3 + (q / 2) ^ 2` of Subsection 7.2. -/
noncomputable def hyparDeltaPos (α β ζ γ : ℝ) : ℝ :=
  (hyparPPos α β γ / 3) ^ 3 + (hyparQPos α β ζ γ / 2) ^ 2

/-- Definitional expansion of `Papers.arxiv_2302_10731.hyparDeltaPos`. -/
theorem hyparDeltaPos_def (α β ζ γ : ℝ) :
    hyparDeltaPos α β ζ γ =
      (hyparPPos α β γ / 3) ^ 3 + (hyparQPos α β ζ γ / 2) ^ 2 := rfl

/-- Factored algebraic form of `Papers.arxiv_2302_10731.hyparDeltaPos`. -/
theorem hyparDeltaPos_eq_factored {α : ℝ} (hα : α ≠ 0) (β ζ γ : ℝ) :
    hyparDeltaPos α β ζ γ =
      (β ^ 2 * ζ ^ 2 / α ^ 2) *
        (β ^ 2 * ζ ^ 2 / (4 * α ^ 2) - (β ^ 2 * γ - α) ^ 3 / (27 * α ^ 3)) := by
  rw [hyparDeltaPos_def, hyparPPos_def, hyparQPos_def]
  field_simp [hα]
  ring

/-- The explicit root `x` of Subsection 7.2 (`\label{e:xDnonneg11}` and `\label{e:xDneg11}`),
matching the source paper formula via `Real.signedCbrt` for real cube roots and `Real.sign`
for `δ = sign(α ^ 2 - α * β ^ 2 * γ)`. -/
noncomputable def hyparRootPos (α β ζ γ : ℝ) : ℝ :=
  let p := hyparPPos α β γ
  let q := hyparQPos α β ζ γ
  let Δ := hyparDeltaPos α β ζ γ
  if 0 ≤ Δ then
    -(2 * α + β ^ 2 * γ) / (3 * α) +
      Real.signedCbrt (-q / 2 + √Δ) + Real.signedCbrt (-q / 2 - √Δ)
  else
    let δ := Real.sign (α ^ 2 - α * β ^ 2 * γ);
    -(2 * α + β ^ 2 * γ) / (3 * α) +
      δ * (2 * (α - β ^ 2 * γ) / (3 * α)) *
        Real.cos (1 / 3 * ((2 + 2 * δ) * Real.pi +
          Real.arccos ((-q / 2) / (-p / 3) ^ ((3 : ℝ) / 2))))

/-- Definitional expansion of `Papers.arxiv_2302_10731.hyparRootPos` for `0 ≤ Δ`. -/
theorem hyparRootPos_of_nonneg {α β ζ γ : ℝ} (hΔ : 0 ≤ hyparDeltaPos α β ζ γ) :
    hyparRootPos α β ζ γ =
      -(2 * α + β ^ 2 * γ) / (3 * α) +
        Real.signedCbrt (-hyparQPos α β ζ γ / 2 + √(hyparDeltaPos α β ζ γ)) +
        Real.signedCbrt (-hyparQPos α β ζ γ / 2 - √(hyparDeltaPos α β ζ γ)) :=
  ite_eq_left hΔ

/-- Definitional expansion of `Papers.arxiv_2302_10731.hyparRootPos` for `Δ < 0`. -/
theorem hyparRootPos_of_neg {α β ζ γ : ℝ} (hΔ : hyparDeltaPos α β ζ γ < 0) :
    hyparRootPos α β ζ γ =
      -(2 * α + β ^ 2 * γ) / (3 * α) +
        Real.sign (α ^ 2 - α * β ^ 2 * γ) * (2 * (α - β ^ 2 * γ) / (3 * α)) *
          Real.cos (1 / 3 * ((2 + 2 * Real.sign (α ^ 2 - α * β ^ 2 * γ)) * Real.pi +
            Real.arccos ((-hyparQPos α β ζ γ / 2) /
              (-hyparPPos α β γ / 3) ^ ((3 : ℝ) / 2)))) := by
  dsimp [hyparRootPos]
  exact ite_eq_right (not_le_of_gt hΔ)

/-- Symmetry relating `hyparRootPos` to `-hyparRootNeg` via `γ ↦ -γ`. -/
theorem hyparRootPos_eq_neg_hyparRootNeg (α β ζ γ : ℝ) :
    hyparRootPos α β ζ γ = -hyparRootNeg α β ζ (-γ) := by
  have hp : hyparPPos α β γ = hyparPNeg α β (-γ) := by
    rw [hyparPPos_def, hyparPNeg_def]
    ring
  have hq : hyparQPos α β ζ γ = -hyparQNeg α β ζ (-γ) := by
    rw [hyparQPos_def, hyparQNeg_def]
    ring
  have hΔ : hyparDeltaPos α β ζ γ = hyparDeltaNeg α β ζ (-γ) := by
    rw [hyparDeltaPos_def, hyparDeltaNeg_def, hp, hq]
    ring
  have hsign : Real.sign (α ^ 2 - α * β ^ 2 * γ) = Real.sign (α ^ 2 + α * β ^ 2 * (-γ)) := by
    congr 1
    ring
  by_cases hnonneg : 0 ≤ hyparDeltaPos α β ζ γ
  · have hnonneg' : 0 ≤ hyparDeltaNeg α β ζ (-γ) := hΔ ▸ hnonneg
    rw [hyparRootPos_of_nonneg hnonneg, hyparRootNeg_of_nonneg hnonneg', hq, hΔ]
    have hneg1 : -(-hyparQNeg α β ζ (-γ)) / 2 + √(hyparDeltaNeg α β ζ (-γ)) =
        -(-hyparQNeg α β ζ (-γ) / 2 - √(hyparDeltaNeg α β ζ (-γ))) := by ring
    have hneg2 : -(-hyparQNeg α β ζ (-γ)) / 2 - √(hyparDeltaNeg α β ζ (-γ)) =
        -(-hyparQNeg α β ζ (-γ) / 2 + √(hyparDeltaNeg α β ζ (-γ))) := by ring
    rw [hneg1, hneg2, Real.signedCbrt_neg, Real.signedCbrt_neg]
    ring
  · have hneg : hyparDeltaPos α β ζ γ < 0 := lt_of_not_ge hnonneg
    have hneg' : hyparDeltaNeg α β ζ (-γ) < 0 := hΔ ▸ hneg
    rw [hyparRootPos_of_neg hneg, hyparRootNeg_of_neg hneg', hsign, hp, hq]
    have hcos_rel : ∀ (δ : ℝ) (u : ℝ), (δ = -1 ∨ δ = 0 ∨ δ = 1) →
        δ * (2 * (α - β ^ 2 * γ) / (3 * α)) *
            Real.cos (1 / 3 * ((2 + 2 * δ) * Real.pi + Real.arccos u)) =
          -(δ * (2 * (α + β ^ 2 * (-γ)) / (3 * α)) *
            Real.cos (1 / 3 * ((3 + δ) * Real.pi + Real.arccos (-u)))) := by
      intro δ u hδ
      rcases hδ with rfl | rfl | rfl
      · rw [Real.arccos_neg]
        have harg : 1 / 3 * ((3 + (-1 : ℝ)) * Real.pi + (Real.pi - Real.arccos u)) =
            Real.pi - 1 / 3 * ((2 + 2 * (-1 : ℝ)) * Real.pi + Real.arccos u) := by ring
        rw [harg, Real.cos_pi_sub]
        ring
      · simp
      · rw [Real.arccos_neg]
        have h1 : 1 / 3 * ((2 + 2 * (1 : ℝ)) * Real.pi + Real.arccos u) =
            (Real.pi / 3 + Real.arccos u / 3) + Real.pi := by ring
        have h2 : 1 / 3 * ((3 + (1 : ℝ)) * Real.pi + (Real.pi - Real.arccos u)) =
            2 * Real.pi - (Real.pi / 3 + Real.arccos u / 3) := by ring
        rw [h1, h2, Real.cos_add_pi, Real.cos_two_pi_sub]
        ring
    have hrel := hcos_rel (Real.sign (α ^ 2 + α * β ^ 2 * (-γ)))
      (-(-hyparQNeg α β ζ (-γ)) / 2 / (-hyparPNeg α β (-γ) / 3) ^ ((3 : ℝ) / 2))
      (Real.sign_apply_eq _)
    have hneg_arg : -(-(-hyparQNeg α β ζ (-γ)) / 2 /
        (-hyparPNeg α β (-γ) / 3) ^ ((3 : ℝ) / 2)) =
        -hyparQNeg α β ζ (-γ) / 2 / (-hyparPNeg α β (-γ) / 3) ^ ((3 : ℝ) / 2) := by ring
    rw [hneg_arg] at hrel
    have hconst : -(2 * α + β ^ 2 * γ) / (3 * α) = -((2 * α - β ^ 2 * (-γ)) / (3 * α)) := by
      ring
    linarith

/-- The explicit root `Papers.arxiv_2302_10731.hyparRootPos α β ζ γ` lies in `(-1, 1)`
under the hypotheses of Subsection 7.2. -/
theorem hyparRootPos_mem_Ioo {α β ζ γ : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (hζ : 0 < ζ)
    (hcond : α * (γ + α / β ^ 2) > ζ ^ 2 / 4) :
    hyparRootPos α β ζ γ ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hcond_neg : α * (-γ - α / β ^ 2) < -ζ ^ 2 / 4 := by linarith
  have hmem := hyparRootNeg_mem_Ioo hα hβ hζ hcond_neg
  rw [hyparRootPos_eq_neg_hyparRootNeg]
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- **Subsection 7.2 main theorem (`hyparProjSet` form)**:
for a real Hilbert space `X`, `α ≠ 0`, `β > 0`, `z ≠ 0`, and `γ : ℝ` satisfying
`α * (γ + α / β ^ 2) > ‖z‖ ^ 2 / 4`, the root
`x := hyparRootPos α β ‖z‖ γ` satisfies `-1 < x < 1` and the projection onto `hyparSet α`
with respect to `hyparNorm β` is the singleton
`{((1 + x)⁻¹ • z, (1 + x)⁻¹ • z, γ + α * x / β ^ 2)}`. -/
theorem hyparProjSet_pos {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {α β γ : ℝ} (hα : α ≠ 0) (hβ : 0 < β) {z : X} (hz : z ≠ 0)
    (hcond : α * (γ + α / β ^ 2) > ‖z‖ ^ 2 / 4) :
    let x := hyparRootPos α β ‖z‖ γ
    x ∈ Set.Ioo (-1 : ℝ) 1 ∧
      hyparProjSet α β (z, z, γ) =
        {((1 + x)⁻¹ • z, (1 + x)⁻¹ • z, γ + α * x / β ^ 2)} := by
  intro x
  have hζ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcond_neg : α * (-γ - α / β ^ 2) < -‖z‖ ^ 2 / 4 := by linarith
  have hres := hyparProjSet_neg hα hβ hz hcond_neg
  set x' := hyparRootNeg α β ‖z‖ (-γ)
  have hx_eq : x = -x' := hyparRootPos_eq_neg_hyparRootNeg α β ‖z‖ γ
  have hx_mem : x ∈ Set.Ioo (-1 : ℝ) 1 := hyparRootPos_mem_Ioo hα hβ hζ hcond
  have hproj_neg : hyparProjSet α β (z, -z, -γ) =
      {((1 - x')⁻¹ • z, (1 - x')⁻¹ • (-z), -γ + α * x' / β ^ 2)} := hres.2
  have hsymm : ∀ q : X × X × ℝ,
      q ∈ hyparProjSet α β (z, z, γ) ↔
        (q.1, -q.2.1, -q.2.2) ∈ hyparProjSet α β (z, -z, -γ) := by
    intro q
    rw [mem_hyparProjSet_iff, mem_hyparProjSet_iff]
    have hmem_iff : q ∈ hyparSet α ↔ (q.1, -q.2.1, -q.2.2) ∈ hyparSet α := by
      rw [mem_hyparSet_iff, mem_hyparSet_iff, inner_neg_right, mul_neg]
      exact neg_inj.symm
    have hnorm_eq : hyparNorm β (z - q.1, z - q.2.1, γ - q.2.2) =
        hyparNorm β (z - q.1, -z - (-q.2.1), -γ - (-q.2.2)) := by
      rw [hyparNorm_def, hyparNorm_def]
      have hv : -z - (-q.2.1) = -(z - q.2.1) := by abel
      have hs : -γ - (-q.2.2) = -(γ - q.2.2) := by ring
      rw [hv, hs, norm_neg, neg_sq]
    constructor
    · rintro ⟨hq, hmin⟩
      refine ⟨hmem_iff.mp hq, fun r hr ↦ ?_⟩
      have hr' : (r.1, -r.2.1, -r.2.2) ∈ hyparSet α := by
        rw [mem_hyparSet_iff, inner_neg_right, mul_neg]
        exact neg_inj.mpr (mem_hyparSet_iff.mp hr)
      have hle := hmin (r.1, -r.2.1, -r.2.2) hr'
      have hnorm_r : hyparNorm β (z - r.1, z - (-r.2.1), γ - (-r.2.2)) =
          hyparNorm β (z - r.1, -z - r.2.1, -γ - r.2.2) := by
        rw [hyparNorm_def, hyparNorm_def]
        have hv : z - (-r.2.1) = -(-z - r.2.1) := by abel
        have hs : γ - (-r.2.2) = -(-γ - r.2.2) := by ring
        rw [hv, hs, norm_neg, neg_sq]
      linarith [hnorm_eq, hnorm_r]
    · rintro ⟨hq, hmin⟩
      refine ⟨hmem_iff.mpr hq, fun r hr ↦ ?_⟩
      have hr' : (r.1, -r.2.1, -r.2.2) ∈ hyparSet α := by
        rw [mem_hyparSet_iff, inner_neg_right, mul_neg]
        exact neg_inj.mpr (mem_hyparSet_iff.mp hr)
      have hle := hmin (r.1, -r.2.1, -r.2.2) hr'
      have hnorm_r : hyparNorm β (z - r.1, z - r.2.1, γ - r.2.2) =
          hyparNorm β (z - r.1, -z - (-r.2.1), -γ - (-r.2.2)) := by
        rw [hyparNorm_def, hyparNorm_def]
        have hv : -z - (-r.2.1) = -(z - r.2.1) := by abel
        have hs : -γ - (-r.2.2) = -(γ - r.2.2) := by ring
        rw [hv, hs, norm_neg, neg_sq]
      linarith [hnorm_eq, hnorm_r]
  refine ⟨hx_mem, ?_⟩
  ext q
  rw [hsymm q, hproj_neg, Set.mem_singleton_iff, Set.mem_singleton_iff]
  have hx_rep : 1 - x' = 1 + x := by linarith
  have hs_rep : -γ + α * x' / β ^ 2 = -(γ + α * x / β ^ 2) := by
    rw [hx_eq]
    ring
  constructor
  · intro hq
    have h1 : q.1 = (1 + x)⁻¹ • z := by
      have := congr_arg Prod.fst hq
      simpa [hx_rep] using this
    have h2 : q.2.1 = (1 + x)⁻¹ • z := by
      have := congr_arg (fun p : X × X × ℝ ↦ p.2.1) hq
      have h2' : -q.2.1 = -((1 + x)⁻¹ • z) := by simpa [hx_rep, smul_neg] using this
      exact neg_inj.mp h2'
    have h3 : q.2.2 = γ + α * x / β ^ 2 := by
      have := congr_arg (fun p : X × X × ℝ ↦ p.2.2) hq
      have h3' : -q.2.2 = -(γ + α * x / β ^ 2) := by
        simpa [hs_rep] using this
      exact neg_inj.mp h3'
    exact Prod.ext h1 (Prod.ext h2 h3)
  · rintro rfl
    simp [hx_rep, smul_neg, hs_rep]

/-- **Subsection 7.2 main theorem (`Metric.metricProjSet` form in the weighted Hilbert product
space)**: under `hyparEmbed β`, `Metric.metricProjSet` at `hyparEmbed β (z, z, γ)` onto
`hyparEmbed β '' hyparSet α` is the singleton `{hyparEmbed β ((1 + x)⁻¹ • z, (1 + x)⁻¹ • z,
γ + α * x / β ^ 2)}`. -/
theorem metricProjSet_hyparEmbed_pos {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {α β γ : ℝ} (hα : α ≠ 0) (hβ : 0 < β) {z : X} (hz : z ≠ 0)
    (hcond : α * (γ + α / β ^ 2) > ‖z‖ ^ 2 / 4) :
    let x := hyparRootPos α β ‖z‖ γ
    Metric.metricProjSet (hyparEmbed β '' hyparSet α) (hyparEmbed β (z, z, γ)) =
      {hyparEmbed β ((1 + x)⁻¹ • z, (1 + x)⁻¹ • z, γ + α * x / β ^ 2)} := by
  intro x
  have hproj := (hyparProjSet_pos hα hβ hz hcond).2
  rw [hyparProjSet_eq_preimage_metricProjSet hβ.ne'] at hproj
  have hsurj : Function.Surjective (hyparEmbed (X := X) β) := hyparEmbed_surjective hβ.ne'
  have himg := congr_arg (fun s ↦ hyparEmbed β '' s) hproj
  have himg' :
      hyparEmbed β '' (hyparEmbed β ⁻¹'
        Metric.metricProjSet (hyparEmbed β '' hyparSet α) (hyparEmbed β (z, z, γ))) =
        hyparEmbed β '' {((1 + x)⁻¹ • z, (1 + x)⁻¹ • z, γ + α * x / β ^ 2)} := himg
  rwa [Set.image_preimage_eq _ hsurj, Set.image_singleton] at himg'

/-- Under the hypotheses of Subsection 7.2, `hyparEmbed β (z, z, γ)` belongs to the
unique-nearest-point locus `Metric.unpSet (hyparEmbed β '' hyparSet α)`. -/
theorem hyparEmbed_pos_mem_unpSet {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {α β γ : ℝ} (hα : α ≠ 0) (hβ : 0 < β) {z : X} (hz : z ≠ 0)
    (hcond : α * (γ + α / β ^ 2) > ‖z‖ ^ 2 / 4) :
    hyparEmbed β (z, z, γ) ∈ Metric.unpSet (hyparEmbed β '' hyparSet α) := by
  rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff,
    metricProjSet_hyparEmbed_pos hα hβ hz hcond]
  exact ⟨_, rfl, fun _ h ↦ h⟩

/-- Under the hypotheses of Subsection 7.2, `Metric.nearestPointProj` onto
`hyparEmbed β '' hyparSet α` evaluates explicitly at `hyparEmbed β (z, z, γ)`. -/
theorem nearestPointProj_hyparEmbed_pos {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {α β γ : ℝ} (hα : α ≠ 0) (hβ : 0 < β) {z : X} (hz : z ≠ 0)
    (hcond : α * (γ + α / β ^ 2) > ‖z‖ ^ 2 / 4) :
    let x := hyparRootPos α β ‖z‖ γ
    Metric.nearestPointProj (hyparEmbed β '' hyparSet α) (hyparEmbed β (z, z, γ)) =
      hyparEmbed β ((1 + x)⁻¹ • z, (1 + x)⁻¹ • z, γ + α * x / β ^ 2) := by
  intro x
  have hunp := hyparEmbed_pos_mem_unpSet hα hβ hz hcond
  have hmem := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
  rw [metricProjSet_hyparEmbed_pos hα hβ hz hcond, Set.mem_singleton_iff] at hmem
  exact hmem

end CaseTwo

end Papers.arxiv_2302_10731
