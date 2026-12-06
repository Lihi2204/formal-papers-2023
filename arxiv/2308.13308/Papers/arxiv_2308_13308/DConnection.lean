module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Savvopoulos, Panayiotis Stavrinos,
   "Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime",
   arXiv:2308.13308 (v1), https://arxiv.org/abs/2308.13308, DOI:
   https://doi.org/10.1103/PhysRevD.108.044048. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13308.Defs
import Papers.arxiv_2308_13308.AdaptedCalculus

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Metrical d-Connection on the Anisotropic Conformal Tangent Bundle

Formalizes the four components `(L^λ_{μν}, L̃^a_{bμ}, C^c_{ab}, C̃^λ_{μc})` of the metrical
d-connection from Section 2 (Eqs. (11)--(14)) of *Anisotropic Conformal Dark
Gravity on the Lorentz Tangent Bundle Spacetime* (`arXiv:2308.13308v1`), proves their equivalence
with the `σ = exp(f)` formulations, proves horizontal and vertical torsion-freeness, and proves
all four metric compatibility identities.

## Main declarations

* `dConnL`, `dConnTildeL`, `dConnC`, `dConnTildeC`.
* `dConnL_eq_sigma`, `dConnTildeL_eq_sigma`, `dConnC_eq_sigma`, `dConnTildeC_eq_log_sigma`.
* `dConnL_comm`, `dConnC_comm`.
* `dConn_hMetricCompatible_horiz`, `dConn_vMetricCompatible_horiz`,
  `dConn_hMetricCompatible_vert`, `dConn_vMetricCompatible_vert`.

## Source correspondence

* `apssamp.tex` (Sec. 2, Eqs. (11)--(14)): metrical d-connection components
  `(L, L̃, C, C̃)` and their torsion-free and metric compatibility properties.

## Formalization Notes

None in the d-connection formulas (Eqs. (11)--(14)).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology

section DConnection

variable {n : ℕ}

/-- Horizontal d-connection coefficient `L^λ_{μν}` (Eq. (11)). -/
@[nolint defsWithUnderscore]
def dConnL
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (lam mu nu : Fin n) : ℝ :=
  baseChristoffel γ p.1 lam mu nu +
    2⁻¹ * ((if lam = nu then 1 else 0) * adaptedDeriv N f mu p +
      (if lam = mu then 1 else 0) * adaptedDeriv N f nu p -
      metricMatrix γ p.1 mu nu * ∑ rho : Fin n, metricInv γ p.1 lam rho * adaptedDeriv N f rho p)

/-- Definitional formula for `dConnL`. -/
theorem dConnL_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (lam mu nu : Fin n) :
    dConnL γ N f p lam mu nu =
      baseChristoffel γ p.1 lam mu nu +
        2⁻¹ * ((if lam = nu then 1 else 0) * adaptedDeriv N f mu p +
          (if lam = mu then 1 else 0) * adaptedDeriv N f nu p -
          metricMatrix γ p.1 mu nu *
            ∑ rho : Fin n, metricInv γ p.1 lam rho * adaptedDeriv N f rho p) := by rfl

/-- Mixed horizontal-vertical d-connection coefficient `L̃^a_{bμ}` (Eq. (12)). -/
@[nolint defsWithUnderscore]
def dConnTildeL
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a b mu : Fin n) : ℝ :=
  2⁻¹ * (vertPartial (fun q ↦ N q a mu) b p +
    ∑ c : Fin n, metricInv γ p.1 a c *
      FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 mu +
    (if a = b then 1 else 0) * adaptedDeriv N f mu p -
    ∑ d : Fin n, ∑ c : Fin n,
      metricMatrix γ p.1 b d * metricInv γ p.1 a c * vertPartial (fun q ↦ N q d mu) c p)

/-- Definitional formula for `dConnTildeL`. -/
theorem dConnTildeL_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a b mu : Fin n) :
    dConnTildeL γ N f p a b mu =
      2⁻¹ * (vertPartial (fun q ↦ N q a mu) b p +
        ∑ c : Fin n, metricInv γ p.1 a c *
          FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 mu +
        (if a = b then 1 else 0) * adaptedDeriv N f mu p -
        ∑ d : Fin n, ∑ c : Fin n,
          metricMatrix γ p.1 b d * metricInv γ p.1 a c *
            vertPartial (fun q ↦ N q d mu) c p) := by rfl

/-- Vertical d-connection coefficient `C^c_{ab}` (Eq. (13)). -/
@[nolint defsWithUnderscore]
def dConnC
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (c a b : Fin n) : ℝ :=
  2⁻¹ * ((if c = b then 1 else 0) * vertPartial f a p +
    (if c = a then 1 else 0) * vertPartial f b p -
    metricMatrix γ p.1 a b * ∑ d : Fin n, metricInv γ p.1 c d * vertPartial f d p)

/-- Definitional formula for `dConnC`. -/
theorem dConnC_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (c a b : Fin n) :
    dConnC γ f p c a b =
      2⁻¹ * ((if c = b then 1 else 0) * vertPartial f a p +
        (if c = a then 1 else 0) * vertPartial f b p -
        metricMatrix γ p.1 a b *
          ∑ d : Fin n, metricInv γ p.1 c d * vertPartial f d p) := by rfl

/-- Mixed vertical-horizontal d-connection coefficient `C̃^λ_{μc}` (Eq. (14)). -/
@[nolint defsWithUnderscore]
def dConnTildeC
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (lam mu c : Fin n) : ℝ :=
  2⁻¹ * ((if lam = mu then 1 else 0) * vertPartial f c p)

/-- Definitional formula for `dConnTildeC`. -/
theorem dConnTildeC_def
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (lam mu c : Fin n) :
    dConnTildeC f p lam mu c = 2⁻¹ * ((if lam = mu then 1 else 0) * vertPartial f c p) := by rfl

/-- Equivalence of `dConnL` with the `σ = exp(f)` formula (Eq. (11)). -/
theorem dConnL_eq_sigma
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f p)
    (lam mu nu : Fin n) :
    dConnL γ N f p lam mu nu =
      baseChristoffel γ p.1 lam mu nu +
        ((if lam = nu then 1 else 0) * adaptedDeriv N (sigmaFactor f) mu p +
          (if lam = mu then 1 else 0) * adaptedDeriv N (sigmaFactor f) nu p -
          metricMatrix γ p.1 mu nu *
            ∑ rho : Fin n, metricInv γ p.1 lam rho * adaptedDeriv N (sigmaFactor f) rho p) /
          (2 * sigmaFactor f p) := by
  have hpos : Real.exp (f p) ≠ 0 := Real.exp_ne_zero _
  have hsf : sigmaFactor f = fun q ↦ Real.exp (f q) := funext (sigmaFactor_def f)
  simp only [dConnL_def, hsf, adaptedDeriv_exp N hf]
  have hsum :
      ∑ rho : Fin n, metricInv γ p.1 lam rho * (Real.exp (f p) * adaptedDeriv N f rho p) =
        Real.exp (f p) * ∑ rho : Fin n, metricInv γ p.1 lam rho * adaptedDeriv N f rho p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  field_simp [hpos]

/-- Equivalence of `dConnTildeL` with the `σ = exp(f)` formula (Eq. (12)). -/
theorem dConnTildeL_eq_sigma
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f p)
    (a b mu : Fin n) :
    dConnTildeL γ N f p a b mu =
      (vertPartial (fun q ↦ N q a mu) b p +
        ∑ c : Fin n, metricInv γ p.1 a c *
          FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 mu +
        (if a = b then 1 else 0) * (adaptedDeriv N (sigmaFactor f) mu p / sigmaFactor f p) -
        ∑ d : Fin n, ∑ c : Fin n,
          metricMatrix γ p.1 b d * metricInv γ p.1 a c * vertPartial (fun q ↦ N q d mu) c p) /
        2 := by
  have hpos : Real.exp (f p) ≠ 0 := Real.exp_ne_zero _
  have hsf : sigmaFactor f = fun q ↦ Real.exp (f q) := funext (sigmaFactor_def f)
  simp only [dConnTildeL_def, hsf, adaptedDeriv_exp N hf]
  rw [mul_div_cancel_left₀ _ hpos, div_eq_inv_mul, mul_comm]

/-- Equivalence of `dConnC` with the `σ = exp(f)` formula (Eq. (13)). -/
theorem dConnC_eq_sigma
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f p)
    (c a b : Fin n) :
    dConnC γ f p c a b =
      (2 * sigmaFactor f p)⁻¹ *
        ((if c = b then 1 else 0) * vertPartial (sigmaFactor f) a p +
          (if c = a then 1 else 0) * vertPartial (sigmaFactor f) b p -
          metricMatrix γ p.1 a b *
            ∑ d : Fin n, metricInv γ p.1 c d * vertPartial (sigmaFactor f) d p) := by
  have hpos : Real.exp (f p) ≠ 0 := Real.exp_ne_zero _
  have hsf : sigmaFactor f = fun q ↦ Real.exp (f q) := funext (sigmaFactor_def f)
  simp only [dConnC_def, hsf, vertPartial_exp hf]
  have hsum :
      ∑ d : Fin n, metricInv γ p.1 c d * (Real.exp (f p) * vertPartial f d p) =
        Real.exp (f p) * ∑ d : Fin n, metricInv γ p.1 c d * vertPartial f d p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  field_simp [hpos]

/-- Equivalence of `dConnTildeC` with `½ δ^λ_μ ∂̄_c(ln σ)` (Eq. (14)). -/
theorem dConnTildeC_eq_log_sigma
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (lam mu c : Fin n) :
    dConnTildeC f p lam mu c =
      2⁻¹ * ((if lam = mu then 1 else 0) *
        vertPartial (fun q ↦ Real.log (sigmaFactor f q)) c p) := by
  simp only [dConnTildeC_def, sigmaFactor_def, Real.log_exp]

/-- Horizontal torsion-freeness: `L^λ_{μν} = L^λ_{νμ}`. -/
theorem dConnL_comm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm) (lam mu nu : Fin n) :
    dConnL γ N f p lam mu nu = dConnL γ N f p lam nu mu := by
  simp only [dConnL_def, baseChristoffel_comm hsymm lam mu nu,
    metricMatrix_comm hsymm.self_of_nhds mu nu]
  ring

/-- Vertical torsion-freeness: `C^c_{ab} = C^c_{ba}`. -/
theorem dConnC_comm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (c a b : Fin n) :
    dConnC γ f p c a b = dConnC γ f p c b a := by
  simp only [dConnC_def, metricMatrix_comm hsymm a b]
  ring

private lemma sum_conformal_metric_dConnL_contract
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (mu nu rho : Fin n) :
    ∑ lam : Fin n, dConnL γ N f p lam mu rho * conformalMetricMatrix γ f p lam nu =
      Real.exp (f p) *
        (∑ lam : Fin n, baseChristoffel γ p.1 lam mu rho * metricMatrix γ p.1 lam nu +
          2⁻¹ * (metricMatrix γ p.1 rho nu * adaptedDeriv N f mu p +
            metricMatrix γ p.1 mu nu * adaptedDeriv N f rho p -
            metricMatrix γ p.1 mu rho * adaptedDeriv N f nu p)) := by
  simp_rw [dConnL_def, conformalMetricMatrix_apply, add_mul, Finset.sum_add_distrib]
  have h1 :
      ∑ lam : Fin n,
          baseChristoffel γ p.1 lam mu rho * (Real.exp (f p) * metricMatrix γ p.1 lam nu) =
        Real.exp (f p) *
          ∑ lam : Fin n, baseChristoffel γ p.1 lam mu rho * metricMatrix γ p.1 lam nu := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 :
      ∑ lam : Fin n,
          2⁻¹ * ((if lam = rho then 1 else 0) * adaptedDeriv N f mu p +
            (if lam = mu then 1 else 0) * adaptedDeriv N f rho p -
            metricMatrix γ p.1 mu rho *
              ∑ k : Fin n, metricInv γ p.1 lam k * adaptedDeriv N f k p) *
            (Real.exp (f p) * metricMatrix γ p.1 lam nu) =
        Real.exp (f p) * (2⁻¹ * (metricMatrix γ p.1 rho nu * adaptedDeriv N f mu p +
          metricMatrix γ p.1 mu nu * adaptedDeriv N f rho p -
          metricMatrix γ p.1 mu rho * adaptedDeriv N f nu p)) := by
    have ha :
        ∑ lam : Fin n,
            (if lam = rho then 1 else 0) * adaptedDeriv N f mu p * metricMatrix γ p.1 lam nu =
          metricMatrix γ p.1 rho nu * adaptedDeriv N f mu p := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hb :
        ∑ lam : Fin n,
            (if lam = mu then 1 else 0) * adaptedDeriv N f rho p * metricMatrix γ p.1 lam nu =
          metricMatrix γ p.1 mu nu * adaptedDeriv N f rho p := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hc :
        ∑ lam : Fin n,
            (metricMatrix γ p.1 mu rho *
              ∑ k : Fin n, metricInv γ p.1 lam k * adaptedDeriv N f k p) *
              metricMatrix γ p.1 lam nu =
          metricMatrix γ p.1 mu rho * adaptedDeriv N f nu p := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hs (k : Fin n) :
          ∑ lam : Fin n, metricInv γ p.1 lam k * adaptedDeriv N f k p * metricMatrix γ p.1 lam nu =
            (∑ lam : Fin n, metricMatrix γ p.1 nu lam * metricInv γ p.1 lam k) *
              adaptedDeriv N f k p := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [metricMatrix_comm hsymm nu lam]; ring
      refine (Finset.sum_congr rfl fun k _ ↦ hs k).trans ?_
      simp only [sum_metricMatrix_mul_metricInv hnd, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    calc ∑ lam : Fin n,
          2⁻¹ * ((if lam = rho then 1 else 0) * adaptedDeriv N f mu p +
            (if lam = mu then 1 else 0) * adaptedDeriv N f rho p -
            metricMatrix γ p.1 mu rho *
              ∑ k : Fin n, metricInv γ p.1 lam k * adaptedDeriv N f k p) *
            (Real.exp (f p) * metricMatrix γ p.1 lam nu)
        = Real.exp (f p) * (2⁻¹ *
            ∑ lam : Fin n, ((if lam = rho then 1 else 0) * adaptedDeriv N f mu p *
                metricMatrix γ p.1 lam nu +
              (if lam = mu then 1 else 0) * adaptedDeriv N f rho p *
                metricMatrix γ p.1 lam nu -
              (metricMatrix γ p.1 mu rho *
                ∑ k : Fin n, metricInv γ p.1 lam k * adaptedDeriv N f k p) *
                  metricMatrix γ p.1 lam nu)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun lam _ ↦ by ring
      _ = Real.exp (f p) * (2⁻¹ * (metricMatrix γ p.1 rho nu * adaptedDeriv N f mu p +
            metricMatrix γ p.1 mu nu * adaptedDeriv N f rho p -
            metricMatrix γ p.1 mu rho * adaptedDeriv N f nu p)) := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ha, hb, hc]
  rw [h1, h2]; ring

/-- Horizontal metric compatibility on the horizontal block:
`δ_ρ g_{μν} - ∑ λ, (L^λ_{μρ} g_{λν} + L^λ_{νρ} g_{μλ}) = 0`. -/
theorem dConn_hMetricCompatible_horiz
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hγ : DifferentiableAt ℝ γ p.1) (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (hf : DifferentiableAt ℝ f p)
    (mu nu rho : Fin n) :
    adaptedDeriv N (fun q ↦ conformalMetricMatrix γ f q mu nu) rho p -
      ∑ lam : Fin n,
        (dConnL γ N f p lam mu rho * conformalMetricMatrix γ f p lam nu +
          dConnL γ N f p lam nu rho * conformalMetricMatrix γ f p mu lam) = 0 := by
  have hs0 : (γ p.1).toBilinForm.IsSymm := hsymm.self_of_nhds
  rw [adaptedDeriv_conformalMetricMatrix N hγ hf mu nu rho,
    partialDeriv_metricMatrix_eq_christoffel hγ hsymm hnd mu nu rho]
  simp_rw [Finset.sum_add_distrib]
  have hterm1 := sum_conformal_metric_dConnL_contract N f hs0 hnd mu nu rho
  have hterm2_raw := sum_conformal_metric_dConnL_contract N f hs0 hnd nu mu rho
  have hterm2 :
      ∑ lam : Fin n, dConnL γ N f p lam nu rho * conformalMetricMatrix γ f p mu lam =
        Real.exp (f p) *
          (∑ lam : Fin n, baseChristoffel γ p.1 lam nu rho * metricMatrix γ p.1 mu lam +
            2⁻¹ * (metricMatrix γ p.1 rho mu * adaptedDeriv N f nu p +
              metricMatrix γ p.1 nu mu * adaptedDeriv N f rho p -
              metricMatrix γ p.1 nu rho * adaptedDeriv N f mu p)) := by
    have hsw : ∑ lam : Fin n, dConnL γ N f p lam nu rho * conformalMetricMatrix γ f p mu lam =
        ∑ lam : Fin n, dConnL γ N f p lam nu rho * conformalMetricMatrix γ f p lam mu :=
      Finset.sum_congr rfl fun lam _ ↦ by
        simp only [conformalMetricMatrix_apply, metricMatrix_comm hs0 mu lam]
    rw [hsw, hterm2_raw]
    congr 2
    refine Finset.sum_congr rfl fun lam _ ↦ by rw [metricMatrix_comm hs0 lam mu]
  rw [hterm1, hterm2]
  have hchr1 :
      ∑ lam : Fin n, baseChristoffel γ p.1 lam rho mu * metricMatrix γ p.1 lam nu =
        ∑ lam : Fin n, baseChristoffel γ p.1 lam mu rho * metricMatrix γ p.1 lam nu :=
    Finset.sum_congr rfl fun lam _ ↦ by rw [baseChristoffel_comm hsymm lam rho mu]
  have hchr2 :
      ∑ lam : Fin n, baseChristoffel γ p.1 lam rho nu * metricMatrix γ p.1 mu lam =
        ∑ lam : Fin n, baseChristoffel γ p.1 lam nu rho * metricMatrix γ p.1 mu lam :=
    Finset.sum_congr rfl fun lam _ ↦ by rw [baseChristoffel_comm hsymm lam rho nu]
  rw [← hchr1, ← hchr2, metricMatrix_comm hs0 rho nu,
    metricMatrix_comm hs0 mu rho, metricMatrix_comm hs0 nu mu]
  ring

private lemma sum_conformal_metric_dConnTildeL_contract
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (a b mu : Fin n) :
    ∑ c : Fin n, dConnTildeL γ N f p c a mu * conformalMetricMatrix γ f p c b =
      Real.exp (f p) * 2⁻¹ *
        (∑ c : Fin n, vertPartial (fun q ↦ N q c mu) a p * metricMatrix γ p.1 c b +
          FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z a b) p.1 mu +
          adaptedDeriv N f mu p * metricMatrix γ p.1 a b -
          ∑ d : Fin n, metricMatrix γ p.1 a d * vertPartial (fun q ↦ N q d mu) b p) := by
  simp_rw [dConnTildeL_def, conformalMetricMatrix_apply]
  have h2 :
      ∑ c : Fin n,
          (∑ d : Fin n, metricInv γ p.1 c d *
            FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z a d) p.1 mu) *
            metricMatrix γ p.1 c b =
        FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z a b) p.1 mu := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hs (d : Fin n) :
        ∑ c : Fin n, metricInv γ p.1 c d *
            FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z a d) p.1 mu *
            metricMatrix γ p.1 c b =
          (∑ c : Fin n, metricMatrix γ p.1 b c * metricInv γ p.1 c d) *
            FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z a d) p.1 mu := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ by rw [metricMatrix_comm hsymm b c]; ring
    refine (Finset.sum_congr rfl fun d _ ↦ hs d).trans ?_
    simp only [sum_metricMatrix_mul_metricInv hnd, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h3 :
      ∑ c : Fin n, (if c = a then 1 else 0) * adaptedDeriv N f mu p * metricMatrix γ p.1 c b =
        adaptedDeriv N f mu p * metricMatrix γ p.1 a b := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h4 :
      ∑ c : Fin n,
          (∑ d : Fin n, ∑ e : Fin n,
            metricMatrix γ p.1 a d * metricInv γ p.1 c e * vertPartial (fun q ↦ N q d mu) e p) *
            metricMatrix γ p.1 c b =
        ∑ d : Fin n, metricMatrix γ p.1 a d * vertPartial (fun q ↦ N q d mu) b p := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_comm]
    have hs (e : Fin n) :
        ∑ c : Fin n,
            metricMatrix γ p.1 a d * metricInv γ p.1 c e * vertPartial (fun q ↦ N q d mu) e p *
              metricMatrix γ p.1 c b =
          (∑ c : Fin n, metricMatrix γ p.1 b c * metricInv γ p.1 c e) *
            (metricMatrix γ p.1 a d * vertPartial (fun q ↦ N q d mu) e p) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ by rw [metricMatrix_comm hsymm b c]; ring
    refine (Finset.sum_congr rfl fun e _ ↦ hs e).trans ?_
    simp only [sum_metricMatrix_mul_metricInv hnd, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc ∑ c : Fin n,
        2⁻¹ * (vertPartial (fun q ↦ N q c mu) a p +
          ∑ d : Fin n, metricInv γ p.1 c d *
            FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z a d) p.1 mu +
          (if c = a then 1 else 0) * adaptedDeriv N f mu p -
          ∑ d : Fin n, ∑ e : Fin n,
            metricMatrix γ p.1 a d * metricInv γ p.1 c e * vertPartial (fun q ↦ N q d mu) e p) *
          (Real.exp (f p) * metricMatrix γ p.1 c b)
      = Real.exp (f p) * 2⁻¹ *
          ∑ c : Fin n, (vertPartial (fun q ↦ N q c mu) a p * metricMatrix γ p.1 c b +
            (∑ d : Fin n, metricInv γ p.1 c d *
              FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z a d) p.1 mu) *
              metricMatrix γ p.1 c b +
            (if c = a then 1 else 0) * adaptedDeriv N f mu p * metricMatrix γ p.1 c b -
            (∑ d : Fin n, ∑ e : Fin n,
              metricMatrix γ p.1 a d * metricInv γ p.1 c e * vertPartial (fun q ↦ N q d mu) e p) *
              metricMatrix γ p.1 c b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
    _ = Real.exp (f p) * 2⁻¹ *
          (∑ c : Fin n, vertPartial (fun q ↦ N q c mu) a p * metricMatrix γ p.1 c b +
            FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z a b) p.1 mu +
            adaptedDeriv N f mu p * metricMatrix γ p.1 a b -
            ∑ d : Fin n, metricMatrix γ p.1 a d * vertPartial (fun q ↦ N q d mu) b p) := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h2, h3, h4]

/-- Horizontal metric compatibility on the vertical block:
`δ_μ g_{ab} - ∑ c, (L̃^c_{aμ} g_{cb} + L̃^c_{bμ} g_{ac}) = 0`. -/
theorem dConn_vMetricCompatible_horiz
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hγ : DifferentiableAt ℝ γ p.1) (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (hf : DifferentiableAt ℝ f p)
    (a b mu : Fin n) :
    adaptedDeriv N (fun q ↦ conformalMetricMatrix γ f q a b) mu p -
      ∑ c : Fin n,
        (dConnTildeL γ N f p c a mu * conformalMetricMatrix γ f p c b +
          dConnTildeL γ N f p c b mu * conformalMetricMatrix γ f p a c) = 0 := by
  have hs0 : (γ p.1).toBilinForm.IsSymm := hsymm.self_of_nhds
  rw [adaptedDeriv_conformalMetricMatrix N hγ hf a b mu, Finset.sum_add_distrib]
  have hterm1 := sum_conformal_metric_dConnTildeL_contract N f hs0 hnd a b mu
  have hterm2_raw := sum_conformal_metric_dConnTildeL_contract N f hs0 hnd b a mu
  have hsw : ∑ c : Fin n, dConnTildeL γ N f p c b mu * conformalMetricMatrix γ f p a c =
      ∑ c : Fin n, dConnTildeL γ N f p c b mu * conformalMetricMatrix γ f p c a :=
    Finset.sum_congr rfl fun c _ ↦ by
      simp only [conformalMetricMatrix_apply, metricMatrix_comm hs0 a c]
  have hderiv_symm :
      FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b a) p.1 mu =
        FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z a b) p.1 mu := by
    have heq : (fun z ↦ metricMatrix γ z b a) =ᶠ[𝓝 p.1] fun z ↦ metricMatrix γ z a b :=
      hsymm.mono fun z hz ↦ metricMatrix_comm hz b a
    simp only [FinslerGeometry.partialDeriv_apply, heq.fderiv_eq]
  rw [hterm1, hsw, hterm2_raw, hderiv_symm, metricMatrix_comm hs0 b a]
  have hcan1 :
      ∑ c : Fin n, vertPartial (fun q ↦ N q c mu) a p * metricMatrix γ p.1 c b =
        ∑ d : Fin n, metricMatrix γ p.1 b d * vertPartial (fun q ↦ N q d mu) a p :=
    Finset.sum_congr rfl fun c _ ↦ by rw [metricMatrix_comm hs0 c b]; ring
  have hcan2 :
      ∑ c : Fin n, vertPartial (fun q ↦ N q c mu) b p * metricMatrix γ p.1 c a =
        ∑ d : Fin n, metricMatrix γ p.1 a d * vertPartial (fun q ↦ N q d mu) b p :=
    Finset.sum_congr rfl fun c _ ↦ by rw [metricMatrix_comm hs0 c a]; ring
  rw [hcan1, hcan2]
  ring

/-- Vertical metric compatibility on the horizontal block:
`∂̄_c g_{μν} - ∑ λ, (C̃^λ_{μc} g_{λν} + C̃^λ_{νc} g_{μλ}) = 0`. -/
theorem dConn_hMetricCompatible_vert
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f p) (mu nu c : Fin n) :
    vertPartial (fun q ↦ conformalMetricMatrix γ f q mu nu) c p -
      ∑ lam : Fin n,
        (dConnTildeC f p lam mu c * conformalMetricMatrix γ f p lam nu +
          dConnTildeC f p lam nu c * conformalMetricMatrix γ f p mu lam) = 0 := by
  rw [vertPartial_conformalMetricMatrix γ hf mu nu c, Finset.sum_add_distrib]
  simp_rw [dConnTildeC_def, conformalMetricMatrix_apply]
  have h1 :
      ∑ lam : Fin n,
          2⁻¹ * ((if lam = mu then 1 else 0) * vertPartial f c p) *
            (Real.exp (f p) * metricMatrix γ p.1 lam nu) =
        2⁻¹ * (Real.exp (f p) * vertPartial f c p * metricMatrix γ p.1 mu nu) := by
    have hs :
        ∑ lam : Fin n,
            (if lam = mu then 1 else 0) *
              (2⁻¹ * Real.exp (f p) * vertPartial f c p * metricMatrix γ p.1 lam nu) =
          2⁻¹ * Real.exp (f p) * vertPartial f c p * metricMatrix γ p.1 mu nu := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc ∑ lam : Fin n,
          2⁻¹ * ((if lam = mu then 1 else 0) * vertPartial f c p) *
            (Real.exp (f p) * metricMatrix γ p.1 lam nu)
        = ∑ lam : Fin n, (if lam = mu then 1 else 0) *
            (2⁻¹ * Real.exp (f p) * vertPartial f c p * metricMatrix γ p.1 lam nu) :=
          Finset.sum_congr rfl fun lam _ ↦ by ring
      _ = 2⁻¹ * (Real.exp (f p) * vertPartial f c p * metricMatrix γ p.1 mu nu) := by
          rw [hs]; ring
  have h2 :
      ∑ lam : Fin n,
          2⁻¹ * ((if lam = nu then 1 else 0) * vertPartial f c p) *
            (Real.exp (f p) * metricMatrix γ p.1 mu lam) =
        2⁻¹ * (Real.exp (f p) * vertPartial f c p * metricMatrix γ p.1 mu nu) := by
    have hs :
        ∑ lam : Fin n,
            (if lam = nu then 1 else 0) *
              (2⁻¹ * Real.exp (f p) * vertPartial f c p * metricMatrix γ p.1 mu lam) =
          2⁻¹ * Real.exp (f p) * vertPartial f c p * metricMatrix γ p.1 mu nu := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc ∑ lam : Fin n,
          2⁻¹ * ((if lam = nu then 1 else 0) * vertPartial f c p) *
            (Real.exp (f p) * metricMatrix γ p.1 mu lam)
        = ∑ lam : Fin n, (if lam = nu then 1 else 0) *
            (2⁻¹ * Real.exp (f p) * vertPartial f c p * metricMatrix γ p.1 mu lam) :=
          Finset.sum_congr rfl fun lam _ ↦ by ring
      _ = 2⁻¹ * (Real.exp (f p) * vertPartial f c p * metricMatrix γ p.1 mu nu) := by
          rw [hs]; ring
  rw [h1, h2]
  ring

private lemma sum_conformal_metric_dConnC_contract
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (a d b : Fin n) :
    ∑ c : Fin n, dConnC γ f p c a d * conformalMetricMatrix γ f p c b =
      Real.exp (f p) * 2⁻¹ *
        (metricMatrix γ p.1 d b * vertPartial f a p +
          metricMatrix γ p.1 a b * vertPartial f d p -
          metricMatrix γ p.1 a d * vertPartial f b p) := by
  simp_rw [dConnC_def, conformalMetricMatrix_apply]
  have ha :
      ∑ c : Fin n, (if c = d then 1 else 0) * vertPartial f a p * metricMatrix γ p.1 c b =
        metricMatrix γ p.1 d b * vertPartial f a p := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hb :
      ∑ c : Fin n, (if c = a then 1 else 0) * vertPartial f d p * metricMatrix γ p.1 c b =
        metricMatrix γ p.1 a b * vertPartial f d p := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hc :
      ∑ c : Fin n,
          (metricMatrix γ p.1 a d * ∑ e : Fin n, metricInv γ p.1 c e * vertPartial f e p) *
            metricMatrix γ p.1 c b =
        metricMatrix γ p.1 a d * vertPartial f b p := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hs (e : Fin n) :
        ∑ c : Fin n, metricInv γ p.1 c e * vertPartial f e p * metricMatrix γ p.1 c b =
          (∑ c : Fin n, metricMatrix γ p.1 b c * metricInv γ p.1 c e) * vertPartial f e p := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ by rw [metricMatrix_comm hsymm b c]; ring
    refine (Finset.sum_congr rfl fun e _ ↦ hs e).trans ?_
    simp only [sum_metricMatrix_mul_metricInv hnd, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc ∑ c : Fin n,
        2⁻¹ * ((if c = d then 1 else 0) * vertPartial f a p +
          (if c = a then 1 else 0) * vertPartial f d p -
          metricMatrix γ p.1 a d * ∑ e : Fin n, metricInv γ p.1 c e * vertPartial f e p) *
          (Real.exp (f p) * metricMatrix γ p.1 c b)
      = Real.exp (f p) * 2⁻¹ *
          ∑ c : Fin n, ((if c = d then 1 else 0) * vertPartial f a p * metricMatrix γ p.1 c b +
            (if c = a then 1 else 0) * vertPartial f d p * metricMatrix γ p.1 c b -
            (metricMatrix γ p.1 a d * ∑ e : Fin n, metricInv γ p.1 c e * vertPartial f e p) *
              metricMatrix γ p.1 c b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
    _ = Real.exp (f p) * 2⁻¹ *
          (metricMatrix γ p.1 d b * vertPartial f a p +
            metricMatrix γ p.1 a b * vertPartial f d p -
            metricMatrix γ p.1 a d * vertPartial f b p) := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ha, hb, hc]

/-- Vertical metric compatibility on the vertical block:
`∂̄_d g_{ab} - ∑ c, (C^c_{ad} g_{cb} + C^c_{bd} g_{ac}) = 0`. -/
theorem dConn_vMetricCompatible_vert
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hf : DifferentiableAt ℝ f p) (a b d : Fin n) :
    vertPartial (fun q ↦ conformalMetricMatrix γ f q a b) d p -
      ∑ c : Fin n,
        (dConnC γ f p c a d * conformalMetricMatrix γ f p c b +
          dConnC γ f p c b d * conformalMetricMatrix γ f p a c) = 0 := by
  rw [vertPartial_conformalMetricMatrix γ hf a b d, Finset.sum_add_distrib]
  have h1 := sum_conformal_metric_dConnC_contract f hsymm hnd a d b
  have h2 := sum_conformal_metric_dConnC_contract f hsymm hnd b d a
  have hsw : ∑ c : Fin n, dConnC γ f p c b d * conformalMetricMatrix γ f p a c =
      ∑ c : Fin n, dConnC γ f p c b d * conformalMetricMatrix γ f p c a :=
    Finset.sum_congr rfl fun c _ ↦ by
      simp only [conformalMetricMatrix_apply, metricMatrix_comm hsymm a c]
  rw [h1, hsw, h2, metricMatrix_comm hsymm d b, metricMatrix_comm hsymm d a,
    metricMatrix_comm hsymm b a]
  ring

end DConnection

end Papers.arxiv_2308_13308
