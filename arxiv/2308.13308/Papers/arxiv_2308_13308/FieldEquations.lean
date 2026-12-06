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

public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import Papers.arxiv_2308_13308.Defs
public import Papers.arxiv_2308_13308.Curvature
public import Papers.arxiv_2308_13308.RicciCurvature

/-!
# Bundle Einstein Field Equations and Horizontal–Vertical Equivalence

Formalizes the gravitational field equations on the anisotropic conformal tangent bundle
spacetime, their trace reduction, their equivalent Ricci form, the horizontal–vertical sector
equivalence proposition, and flat vacuum solutions under standard Lean axioms from Section 2
(Sec. 2, Eqs. (288)--(302)) of *Anisotropic Conformal Dark Gravity on the Lorentz Tangent
Bundle Spacetime* (`arXiv:2308.13308v1`).

## Main declarations

* Adapted basis block structure of `sasakiConformalMetric` (Eqs. (148)--(149), line 290):
  `sasakiConformalMetric_adapted_horiz_horiz`, `sasakiConformalMetric_adapted_vert_vert`,
  `sasakiConformalMetric_adapted_horiz_vert`, `sasakiConformalMetric_adapted_vert_horiz`,
  `sasakiConformalMetric_adapted_vert_eq_horiz`.
* Bundle Einstein tensors and field equations (Eq. (288)): `horizEinsteinTensor`,
  `vertEinsteinTensor`, `SatisfiesBundleFieldEqs`, `satisfiesBundleFieldEqs_iff`,
  `vertEinsteinTensor_symm`, `horizEinsteinTensor_symm_of_integrable`.
* Stress–energy traces and equivalent Ricci form (Eqs. (293), (297)): `horizStressTrace`,
  `vertStressTrace`, `bundleStressTrace`, `bundleScalarR_eq_of_fieldEqs`,
  `satisfiesBundleFieldEqs_iff_ricciForm`.
* Horizontal–vertical sector equivalence and vacuum solutions (Eq. (301)):
  `vertStress_eq_horizStress_iff_vertRicci_eq_horizRicci_of_fieldEqs`,
  `vertStress_eq_horizStress_iff_vertRicci_eq_horizRicci_of_ricciForm`,
  `vertStress_eq_horizStress_iff_vertRicci_eq_horizRicci_four`,
  `vertStress_eq_horizStress_iff_vertRicci_eq_horizRicci_pt_of_fieldEqs`,
  `vertStress_eq_horizStress_kronecker_iff_vertRicci_eq_horizRicci`,
  `satisfiesBundleFieldEqs_vacuum_of_flat`, `satisfiesBundleFieldEqs_vacuum_riemannianLimit`,
  and a 4D Minkowski non-vacuity instance using `TauCeti.Manifold.minkowskiBilin4CLM`.

## Source correspondence

* `apssamp.tex` (Sec. 2, lines 286--304, Eqs. (288)--(302)): Einstein field equations on
  `TM`, scalar curvature trace `ℛ = -𝒯/(n - 1)`, Ricci-form field equations, and equivalence of
  horizontal/vertical Ricci and energy-momentum components.

## Formalization Notes

None in Eqs. (288)--(302).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology

/-! ### 1. Adapted Basis Metric Blocks and Conformal Matrix Symmetry -/

private lemma sum_kronecker_mul {n : ℕ} (F : Fin n → Fin n → ℝ) (a b : Fin n) :
    ∑ mu : Fin n, ∑ nu : Fin n,
      (if mu = a then (1 : ℝ) else 0) * (if nu = b then (1 : ℝ) else 0) * F mu nu = F a b := by
  simp

section AdaptedMetricBlocks

variable {n : ℕ}
variable (γ : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
  (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
  (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- Horizontal–horizontal block `𝒢(δ_μ, δ_ν) = g_{μν}` of the Sasaki-type anisotropic conformal
metric in the adapted basis `{δ_μ, ∂̄_a}`. -/
theorem sasakiConformalMetric_adapted_horiz_horiz (mu nu : Fin n) :
    sasakiConformalMetric γ N f p
        (EuclideanSpace.single mu 1, -nonlinearConnCLM N p (EuclideanSpace.single mu 1))
        (EuclideanSpace.single nu 1, -nonlinearConnCLM N p (EuclideanSpace.single nu 1)) =
      conformalMetricMatrix γ f p mu nu := by
  simp only [sasakiConformalMetric_apply, neg_add_cancel, map_zero, add_zero,
    conformalMetricMatrix_apply, metricMatrix_apply]

/-- Vertical–vertical block `𝒢(∂̄_a, ∂̄_b) = g_{ab}` of the Sasaki-type anisotropic conformal
metric in the adapted basis `{δ_μ, ∂̄_a}`. -/
theorem sasakiConformalMetric_adapted_vert_vert (a b : Fin n) :
    sasakiConformalMetric γ N f p (0, EuclideanSpace.single a 1)
        (0, EuclideanSpace.single b 1) =
      conformalMetricMatrix γ f p a b := by
  simp only [sasakiConformalMetric_apply, map_zero, add_zero, zero_add,
    conformalMetricMatrix_apply, metricMatrix_apply]

/-- Vanishing of the mixed horizontal–vertical block `𝒢(δ_μ, ∂̄_b) = 0` in the adapted basis. -/
theorem sasakiConformalMetric_adapted_horiz_vert (mu b : Fin n) :
    sasakiConformalMetric γ N f p
        (EuclideanSpace.single mu 1, -nonlinearConnCLM N p (EuclideanSpace.single mu 1))
        (0, EuclideanSpace.single b 1) = 0 := by
  simp only [sasakiConformalMetric_apply, map_zero, neg_add_cancel, zero_apply, add_zero,
    mul_zero]

/-- Vanishing of the mixed vertical–horizontal block `𝒢(∂̄_a, δ_ν) = 0` in the adapted basis. -/
theorem sasakiConformalMetric_adapted_vert_horiz (a nu : Fin n) :
    sasakiConformalMetric γ N f p (0, EuclideanSpace.single a 1)
        (EuclideanSpace.single nu 1, -nonlinearConnCLM N p (EuclideanSpace.single nu 1)) = 0 := by
  simp only [sasakiConformalMetric_apply, map_zero, neg_add_cancel, zero_apply, add_zero,
    mul_zero]

/-- Adapted vertical–horizontal metric compatibility relation `g_{ab} = δ^μ_a δ^ν_b g_{μν}`
(Eq. (149)). -/
theorem sasakiConformalMetric_adapted_vert_eq_horiz (a b : Fin n) :
    sasakiConformalMetric γ N f p (0, EuclideanSpace.single a 1)
        (0, EuclideanSpace.single b 1) =
      ∑ mu : Fin n, ∑ nu : Fin n,
        (if mu = a then (1 : ℝ) else 0) * (if nu = b then (1 : ℝ) else 0) *
          sasakiConformalMetric γ N f p
            (EuclideanSpace.single mu 1, -nonlinearConnCLM N p (EuclideanSpace.single mu 1))
            (EuclideanSpace.single nu 1, -nonlinearConnCLM N p (EuclideanSpace.single nu 1)) := by
  rw [sasakiConformalMetric_adapted_vert_vert]
  simp_rw [sasakiConformalMetric_adapted_horiz_horiz]
  exact (sum_kronecker_mul (fun mu nu ↦ conformalMetricMatrix γ f p mu nu) a b).symm

/-- Entrywise symmetry of `conformalMetricMatrix`. -/
theorem conformalMetricMatrix_comm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (i j : Fin n) :
    conformalMetricMatrix γ f p i j = conformalMetricMatrix γ f p j i := by
  simp only [conformalMetricMatrix_apply, metricMatrix_comm hsymm i j]

/-- Entrywise symmetry of `conformalMetricInv`. -/
theorem conformalMetricInv_comm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (i j : Fin n) :
    conformalMetricInv γ f p i j = conformalMetricInv γ f p j i := by
  simp only [conformalMetricInv_apply, metricInv_comm hsymm i j]

/-- Trace of the conformal metric block against its inverse: `∑ i j, g^{ij} g_{ij} = n`. -/
theorem sum_conformalMetricInv_mul_conformalMetricMatrix_self
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate) :
    ∑ i : Fin n, ∑ j : Fin n,
      conformalMetricInv γ f p i j * conformalMetricMatrix γ f p i j = (n : ℝ) := by
  calc ∑ i : Fin n, ∑ j : Fin n,
        conformalMetricInv γ f p i j * conformalMetricMatrix γ f p i j
      = ∑ i : Fin n, ∑ j : Fin n,
          conformalMetricInv γ f p i j * conformalMetricMatrix γ f p j i :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [conformalMetricMatrix_comm f hsymm i j]
    _ = ∑ i : Fin n, (if i = i then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ ↦
          sum_conformalMetricInv_mul_conformalMetricMatrix f hnd i i
    _ = (n : ℝ) := by simp

end AdaptedMetricBlocks

/-! ### 2. Bundle Einstein Tensors and Field Equations (Eq. (288)) -/

section FieldEqsDefs

variable {n : ℕ}
variable (γ : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
  (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
  (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- Horizontal Einstein d-tensor `𝒢_{νρ} = R_{νρ} - (1/2) ℛ g_{νρ}` (Eq. (288),
horizontal block). -/
@[nolint defsWithUnderscore]
def horizEinsteinTensor (nu rho : Fin n) : ℝ :=
  horizRicci γ N f p nu rho -
    2⁻¹ * bundleScalarR γ N f p * conformalMetricMatrix γ f p nu rho

/-- Definitional formula for `horizEinsteinTensor`. -/
theorem horizEinsteinTensor_def (nu rho : Fin n) :
    horizEinsteinTensor γ N f p nu rho =
      horizRicci γ N f p nu rho -
        2⁻¹ * bundleScalarR γ N f p * conformalMetricMatrix γ f p nu rho := by rfl

/-- Vertical Einstein d-tensor `𝒢_{ab} = S_{ab} - (1/2) ℛ g_{ab}` (Eq. (288),
vertical block). -/
@[nolint defsWithUnderscore]
def vertEinsteinTensor (a b : Fin n) : ℝ :=
  vertRicci γ f p a b -
    2⁻¹ * bundleScalarR γ N f p * conformalMetricMatrix γ f p a b

/-- Definitional formula for `vertEinsteinTensor`. -/
theorem vertEinsteinTensor_def (a b : Fin n) :
    vertEinsteinTensor γ N f p a b =
      vertRicci γ f p a b -
        2⁻¹ * bundleScalarR γ N f p * conformalMetricMatrix γ f p a b := by rfl

/-- Bundle Einstein field equations `ℛ_{MN} - (1/2) ℛ 𝒢_{MN} = 𝒯_{MN}` in the adapted basis
`{δ_μ, ∂̄_a}` with horizontal energy-momentum block `T_{νρ}`, vertical block `W_{ab}`, and
vanishing mixed blocks `𝒯_{aν} = 𝒯_{μb} = 0` (Eq. (288)). -/
@[nolint defsWithUnderscore]
def SatisfiesBundleFieldEqs (T W : Fin n → Fin n → ℝ) : Prop :=
  (∀ nu rho : Fin n, horizEinsteinTensor γ N f p nu rho = T nu rho) ∧
    (∀ a b : Fin n, vertEinsteinTensor γ N f p a b = W a b)

/-- Definitional formula for `SatisfiesBundleFieldEqs`. -/
theorem satisfiesBundleFieldEqs_def (T W : Fin n → Fin n → ℝ) :
    SatisfiesBundleFieldEqs γ N f p T W =
      ((∀ nu rho : Fin n, horizEinsteinTensor γ N f p nu rho = T nu rho) ∧
        (∀ a b : Fin n, vertEinsteinTensor γ N f p a b = W a b)) := by rfl

/-- Unfolding equivalence for `SatisfiesBundleFieldEqs`. -/
theorem satisfiesBundleFieldEqs_iff (T W : Fin n → Fin n → ℝ) :
    SatisfiesBundleFieldEqs γ N f p T W ↔
      (∀ nu rho : Fin n, horizEinsteinTensor γ N f p nu rho = T nu rho) ∧
        (∀ a b : Fin n, vertEinsteinTensor γ N f p a b = W a b) :=
  Iff.rfl

/-- Symmetry of the vertical Einstein d-tensor `𝒢_{ab} = 𝒢_{ba}`. -/
theorem vertEinsteinTensor_symm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) (a b : Fin n) :
    vertEinsteinTensor γ N f p a b = vertEinsteinTensor γ N f p b a := by
  rw [vertEinsteinTensor_def, vertEinsteinTensor_def, vertRicci_symm hsymm hnd hf a b,
    conformalMetricMatrix_comm f hsymm a b]

/-- When the nonlinear connection is integrable at `(p, nu, rho)`, the horizontal Einstein
d-tensor is symmetric: `𝒢_{νρ} = 𝒢_{ρν}`. -/
theorem horizEinsteinTensor_symm_of_integrable
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiffAt ℝ 2 γ p.1) (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (hf : ContDiffAt ℝ 2 f p)
    (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p)
    {nu rho : Fin n} (hR : ∀ c : Fin n, nonlinIntegrability N p c nu rho = 0) :
    horizEinsteinTensor γ N f p nu rho = horizEinsteinTensor γ N f p rho nu := by
  rw [horizEinsteinTensor_def, horizEinsteinTensor_def,
    horizRicci_symm_of_integrable N hγ hsymm hnd hf hN hR,
    conformalMetricMatrix_comm f hsymm.self_of_nhds nu rho]

end FieldEqsDefs

/-! ### 3. Energy–Momentum Traces and Equivalent Ricci Form (Eqs. (293), (297)) -/

section TraceAndRicciForm

variable {n : ℕ}
variable (γ : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
  (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
  (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- Trace of the horizontal energy–momentum block `T = ∑ ν, ∑ ρ, g^{νρ} T_{νρ}`. -/
@[nolint defsWithUnderscore]
def horizStressTrace (T : Fin n → Fin n → ℝ) : ℝ :=
  ∑ nu : Fin n, ∑ rho : Fin n, conformalMetricInv γ f p nu rho * T nu rho

/-- Definitional formula for `horizStressTrace`. -/
theorem horizStressTrace_def (T : Fin n → Fin n → ℝ) :
    horizStressTrace γ f p T =
      ∑ nu : Fin n, ∑ rho : Fin n, conformalMetricInv γ f p nu rho * T nu rho := by rfl

/-- Zero horizontal energy–momentum tensor has zero trace. -/
@[simp]
theorem horizStressTrace_zero : horizStressTrace γ f p 0 = 0 := by
  simp [horizStressTrace_def]

/-- Trace of the vertical energy–momentum block `W = ∑ a, ∑ b, g^{ab} W_{ab}`. -/
@[nolint defsWithUnderscore]
def vertStressTrace (W : Fin n → Fin n → ℝ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, conformalMetricInv γ f p a b * W a b

/-- Definitional formula for `vertStressTrace`. -/
theorem vertStressTrace_def (W : Fin n → Fin n → ℝ) :
    vertStressTrace γ f p W =
      ∑ a : Fin n, ∑ b : Fin n, conformalMetricInv γ f p a b * W a b := by rfl

/-- Zero vertical energy–momentum tensor has zero trace. -/
@[simp]
theorem vertStressTrace_zero : vertStressTrace γ f p 0 = 0 := by
  simp [vertStressTrace_def]

/-- Total bundle energy–momentum trace `𝒯 = T + W`. -/
@[nolint defsWithUnderscore]
def bundleStressTrace (T W : Fin n → Fin n → ℝ) : ℝ :=
  horizStressTrace γ f p T + vertStressTrace γ f p W

/-- Definitional formula for `bundleStressTrace`. -/
theorem bundleStressTrace_def (T W : Fin n → Fin n → ℝ) :
    bundleStressTrace γ f p T W = horizStressTrace γ f p T + vertStressTrace γ f p W := by rfl

/-- Zero bundle energy–momentum tensor has zero trace. -/
@[simp]
theorem bundleStressTrace_zero : bundleStressTrace γ f p 0 0 = 0 := by
  simp [bundleStressTrace_def]

/-- Trace of `horizEinsteinTensor` against `g^{νρ}` equals `R - (n/2) ℛ`. -/
theorem horizTrace_horizEinsteinTensor
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate) :
    ∑ nu : Fin n, ∑ rho : Fin n,
        conformalMetricInv γ f p nu rho * horizEinsteinTensor γ N f p nu rho =
      horizScalarR γ N f p - 2⁻¹ * (n : ℝ) * bundleScalarR γ N f p := by
  have hexp (nu rho : Fin n) :
      conformalMetricInv γ f p nu rho * horizEinsteinTensor γ N f p nu rho =
        conformalMetricInv γ f p nu rho * horizRicci γ N f p nu rho -
          2⁻¹ * bundleScalarR γ N f p *
            (conformalMetricInv γ f p nu rho * conformalMetricMatrix γ f p nu rho) := by
    rw [horizEinsteinTensor_def]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← horizScalarR_def,
    sum_conformalMetricInv_mul_conformalMetricMatrix_self f hsymm hnd]
  ring

/-- Trace of `vertEinsteinTensor` against `g^{ab}` equals `S - (n/2) ℛ`. -/
theorem vertTrace_vertEinsteinTensor
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate) :
    ∑ a : Fin n, ∑ b : Fin n,
        conformalMetricInv γ f p a b * vertEinsteinTensor γ N f p a b =
      vertScalarS γ f p - 2⁻¹ * (n : ℝ) * bundleScalarR γ N f p := by
  have hexp (a b : Fin n) :
      conformalMetricInv γ f p a b * vertEinsteinTensor γ N f p a b =
        conformalMetricInv γ f p a b * vertRicci γ f p a b -
          2⁻¹ * bundleScalarR γ N f p *
            (conformalMetricInv γ f p a b * conformalMetricMatrix γ f p a b) := by
    rw [vertEinsteinTensor_def]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← vertScalarS_def,
    sum_conformalMetricInv_mul_conformalMetricMatrix_self f hsymm hnd]
  ring

/-- Total bundle trace of the Einstein tensor equals `-(n - 1) ℛ` for every `n : ℕ`. -/
theorem bundleTrace_einsteinTensor
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate) :
    (∑ nu : Fin n, ∑ rho : Fin n,
        conformalMetricInv γ f p nu rho * horizEinsteinTensor γ N f p nu rho) +
      (∑ a : Fin n, ∑ b : Fin n,
        conformalMetricInv γ f p a b * vertEinsteinTensor γ N f p a b) =
      -((n : ℝ) - 1) * bundleScalarR γ N f p := by
  rw [horizTrace_horizEinsteinTensor N f hsymm hnd, vertTrace_vertEinsteinTensor N f hsymm hnd,
    bundleScalarR_def]
  ring

/-- Undivided trace equation `-(n - 1) ℛ = 𝒯` from the bundle field equations (valid for all
`n : ℕ`). -/
theorem neg_sub_one_mul_bundleScalarR_eq_of_fieldEqs
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    {T W : Fin n → Fin n → ℝ} (hfe : SatisfiesBundleFieldEqs γ N f p T W) :
    -((n : ℝ) - 1) * bundleScalarR γ N f p = bundleStressTrace γ f p T W := by
  rw [← bundleTrace_einsteinTensor N f hsymm hnd, bundleStressTrace_def, horizStressTrace_def,
    vertStressTrace_def]
  congr 1
  · exact Finset.sum_congr rfl fun nu _ ↦ Finset.sum_congr rfl fun rho _ ↦ by
      rw [hfe.1 nu rho]
  · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [hfe.2 a b]

/-- Scalar curvature trace formula `ℛ = -𝒯 / (n - 1)` from the bundle field equations
(Eq. (293)). -/
theorem bundleScalarR_eq_of_fieldEqs
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hn : 1 < n) {T W : Fin n → Fin n → ℝ} (hfe : SatisfiesBundleFieldEqs γ N f p T W) :
    bundleScalarR γ N f p = -(bundleStressTrace γ f p T W) / ((n : ℝ) - 1) := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have htr := neg_sub_one_mul_bundleScalarR_eq_of_fieldEqs hsymm hnd hfe
  field_simp [hn1]
  linarith

private lemma bundleScalarR_eq_of_ricciEqs
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {T W : Fin n → Fin n → ℝ}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hn : 1 < n)
    (hH : ∀ nu rho : Fin n,
      horizRicci γ N f p nu rho =
        T nu rho - (2 * ((n : ℝ) - 1))⁻¹ * bundleStressTrace γ f p T W *
          conformalMetricMatrix γ f p nu rho)
    (hV : ∀ a b : Fin n,
      vertRicci γ f p a b =
        W a b - (2 * ((n : ℝ) - 1))⁻¹ * bundleStressTrace γ f p T W *
          conformalMetricMatrix γ f p a b) :
    bundleScalarR γ N f p = -(bundleStressTrace γ f p T W) / ((n : ℝ) - 1) := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have htr_g := sum_conformalMetricInv_mul_conformalMetricMatrix_self f hsymm hnd
  have hR : horizScalarR γ N f p =
      horizStressTrace γ f p T -
        (2 * ((n : ℝ) - 1))⁻¹ * bundleStressTrace γ f p T W * (n : ℝ) := by
    have hpt (nu rho : Fin n) :
        conformalMetricInv γ f p nu rho * horizRicci γ N f p nu rho =
          conformalMetricInv γ f p nu rho * T nu rho -
            (2 * ((n : ℝ) - 1))⁻¹ * bundleStressTrace γ f p T W *
              (conformalMetricInv γ f p nu rho * conformalMetricMatrix γ f p nu rho) := by
      rw [hH nu rho]; ring
    rw [horizScalarR_def]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← horizStressTrace_def, htr_g]
  have hS : vertScalarS γ f p =
      vertStressTrace γ f p W -
        (2 * ((n : ℝ) - 1))⁻¹ * bundleStressTrace γ f p T W * (n : ℝ) := by
    have hpt (a b : Fin n) :
        conformalMetricInv γ f p a b * vertRicci γ f p a b =
          conformalMetricInv γ f p a b * W a b -
            (2 * ((n : ℝ) - 1))⁻¹ * bundleStressTrace γ f p T W *
              (conformalMetricInv γ f p a b * conformalMetricMatrix γ f p a b) := by
      rw [hV a b]; ring
    rw [vertScalarS_def]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← vertStressTrace_def, htr_g]
  rw [bundleScalarR_def, hR, hS, bundleStressTrace_def]
  field_simp [hn1]
  ring

/-- Equivalent Ricci form of the bundle field equations (Eq. (297)):
`ℛ_{MN} = 𝒯_{MN} - (2n - 2)⁻¹ 𝒯 𝒢_{MN}`. -/
theorem satisfiesBundleFieldEqs_iff_ricciForm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (T W : Fin n → Fin n → ℝ)
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hn : 1 < n) :
    SatisfiesBundleFieldEqs γ N f p T W ↔
      (∀ nu rho : Fin n,
        horizRicci γ N f p nu rho =
          T nu rho - (2 * ((n : ℝ) - 1))⁻¹ * bundleStressTrace γ f p T W *
            conformalMetricMatrix γ f p nu rho) ∧
      (∀ a b : Fin n,
        vertRicci γ f p a b =
          W a b - (2 * ((n : ℝ) - 1))⁻¹ * bundleStressTrace γ f p T W *
            conformalMetricMatrix γ f p a b) := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  constructor
  · intro hfe
    have hR := bundleScalarR_eq_of_fieldEqs hsymm hnd hn hfe
    refine ⟨fun nu rho ↦ ?_, fun a b ↦ ?_⟩
    · have h := hfe.1 nu rho
      rw [horizEinsteinTensor_def, hR] at h
      field_simp [hn1] at h ⊢
      linarith
    · have h := hfe.2 a b
      rw [vertEinsteinTensor_def, hR] at h
      field_simp [hn1] at h ⊢
      linarith
  · rintro ⟨hH, hV⟩
    have hR := bundleScalarR_eq_of_ricciEqs hsymm hnd hn hH hV
    refine ⟨fun nu rho ↦ ?_, fun a b ↦ ?_⟩
    · rw [horizEinsteinTensor_def, hH nu rho, hR]
      field_simp [hn1]
      ring
    · rw [vertEinsteinTensor_def, hV a b, hR]
      field_simp [hn1]
      ring

end TraceAndRicciForm

/-! ### 4. Horizontal–Vertical Equivalence Proposition and Vacuum Solutions (Eq. (301)) -/

section EquivalenceAndVacuum

variable {n : ℕ}

/-- Because both `vertEinsteinTensor` and `horizEinsteinTensor` share the conformal metric block
`conformalMetricMatrix γ f p a b = δ^μ_a δ^ν_b g_{μν}`, their difference equals
`S_{ab} - R_{ab}`. -/
theorem vertEinsteinTensor_sub_horizEinsteinTensor
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a b : Fin n) :
    vertEinsteinTensor γ N f p a b - horizEinsteinTensor γ N f p a b =
      vertRicci γ f p a b - horizRicci γ N f p a b := by
  simp only [vertEinsteinTensor_def, horizEinsteinTensor_def]
  ring

/-- Under the bundle field equations (Eq. (288)), `S_{ab} - R_{ab} = W_{ab} - T_{ab}`. -/
theorem vertRicci_sub_horizRicci_eq_of_fieldEqs
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {T W : Fin n → Fin n → ℝ} (hfe : SatisfiesBundleFieldEqs γ N f p T W) (a b : Fin n) :
    vertRicci γ f p a b - horizRicci γ N f p a b = W a b - T a b := by
  rw [← vertEinsteinTensor_sub_horizEinsteinTensor, hfe.2 a b, hfe.1 a b]

/-- Pointwise equivalence between vertical and horizontal energy–momentum and Ricci components at
fixed `(a, b)` under Eq. (288), valid for arbitrary `n : ℕ`. -/
theorem vertStress_eq_horizStress_iff_vertRicci_eq_horizRicci_pt_of_fieldEqs
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {T W : Fin n → Fin n → ℝ} (hfe : SatisfiesBundleFieldEqs γ N f p T W) (a b : Fin n) :
    W a b = T a b ↔ vertRicci γ f p a b = horizRicci γ N f p a b := by
  have hsub := vertRicci_sub_horizRicci_eq_of_fieldEqs hfe a b
  constructor <;> intro h <;> linarith

/-- Explicit Kronecker-delta form `W_{ab} = δ^μ_a δ^ν_b T_{μν} ↔ S_{ab} = δ^μ_a δ^ν_b R_{μν}`
(Eq. (301)). -/
theorem vertStress_eq_kronecker_horizStress_iff_vertRicci_eq_kronecker_horizRicci
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {T W : Fin n → Fin n → ℝ} (hfe : SatisfiesBundleFieldEqs γ N f p T W) (a b : Fin n) :
    W a b = ∑ mu : Fin n, ∑ nu : Fin n,
        (if mu = a then (1 : ℝ) else 0) * (if nu = b then (1 : ℝ) else 0) * T mu nu ↔
      vertRicci γ f p a b = ∑ mu : Fin n, ∑ nu : Fin n,
        (if mu = a then (1 : ℝ) else 0) * (if nu = b then (1 : ℝ) else 0) *
          horizRicci γ N f p mu nu := by
  rw [sum_kronecker_mul T a b, sum_kronecker_mul (fun mu nu ↦ horizRicci γ N f p mu nu) a b]
  exact vertStress_eq_horizStress_iff_vertRicci_eq_horizRicci_pt_of_fieldEqs hfe a b

/-- Equivalence proposition between the horizontal and vertical sectors (Eq. (301)): for any
`n : ℕ` satisfying the bundle field equations (Eq. (288)), `W_{ab} = T_{ab}` everywhere iff
`S_{ab} = R_{ab}` everywhere. -/
theorem vertStress_eq_horizStress_iff_vertRicci_eq_horizRicci_of_fieldEqs
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {T W : Fin n → Fin n → ℝ} (hfe : SatisfiesBundleFieldEqs γ N f p T W) :
    (∀ a b : Fin n, W a b = T a b) ↔
      (∀ a b : Fin n, vertRicci γ f p a b = horizRicci γ N f p a b) :=
  ⟨fun h a b ↦ (vertStress_eq_horizStress_iff_vertRicci_eq_horizRicci_pt_of_fieldEqs hfe a b).mp
      (h a b),
    fun h a b ↦ (vertStress_eq_horizStress_iff_vertRicci_eq_horizRicci_pt_of_fieldEqs hfe a b).mpr
      (h a b)⟩

/-- Four-dimensional spacetime specialization (`n = 4`, `dim TM = 8`) of Eq. (301). -/
theorem vertStress_eq_horizStress_iff_vertRicci_eq_horizRicci_four
    {γ : EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
    {N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ}
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    {T W : Fin 4 → Fin 4 → ℝ} (hfe : SatisfiesBundleFieldEqs γ N f p T W) :
    (∀ a b : Fin 4, W a b = T a b) ↔
      (∀ a b : Fin 4, vertRicci γ f p a b = horizRicci γ N f p a b) :=
  vertStress_eq_horizStress_iff_vertRicci_eq_horizRicci_of_fieldEqs hfe

/-- Equivalence proposition deduced directly from the Ricci-form equations (Eq. (297)). -/
theorem vertStress_eq_horizStress_iff_vertRicci_eq_horizRicci_of_ricciEqs
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {T W : Fin n → Fin n → ℝ}
    (hricci :
      (∀ nu rho : Fin n,
        horizRicci γ N f p nu rho =
          T nu rho - (2 * ((n : ℝ) - 1))⁻¹ * bundleStressTrace γ f p T W *
            conformalMetricMatrix γ f p nu rho) ∧
      (∀ a b : Fin n,
        vertRicci γ f p a b =
          W a b - (2 * ((n : ℝ) - 1))⁻¹ * bundleStressTrace γ f p T W *
            conformalMetricMatrix γ f p a b)) :
    (∀ a b : Fin n, W a b = T a b) ↔
      (∀ a b : Fin n, vertRicci γ f p a b = horizRicci γ N f p a b) := by
  have hsub (a b : Fin n) : vertRicci γ f p a b - horizRicci γ N f p a b = W a b - T a b := by
    rw [hricci.2 a b, hricci.1 a b]
    ring
  constructor <;> intro h a b <;> have h1 := h a b <;> linarith [hsub a b]

/-- Equivalence proposition for `1 < n` deduced explicitly via Eq. (297)
(`satisfiesBundleFieldEqs_iff_ricciForm`). -/
theorem vertStress_eq_horizStress_iff_vertRicci_eq_horizRicci_of_ricciForm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {T W : Fin n → Fin n → ℝ}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hn : 1 < n) (hfe : SatisfiesBundleFieldEqs γ N f p T W) :
    (∀ a b : Fin n, W a b = T a b) ↔
      (∀ a b : Fin n, vertRicci γ f p a b = horizRicci γ N f p a b) :=
  vertStress_eq_horizStress_iff_vertRicci_eq_horizRicci_of_ricciEqs
    ((satisfiesBundleFieldEqs_iff_ricciForm N f T W hsymm hnd hn).mp hfe)

/-- Vacuum solution for a Ricci-flat base metric (`K_{νρ} = 0`) and constant conformal factor
`f = const`. -/
theorem satisfiesBundleFieldEqs_vacuum_of_flatRicci
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (c : ℝ) {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hRicci : ∀ nu rho : Fin n, baseRicci γ p.1 nu rho = 0) :
    SatisfiesBundleFieldEqs γ N (fun _ ↦ c) p 0 0 := by
  have hK : baseScalarK γ p.1 = 0 := by
    rw [baseScalarK_def]
    exact Finset.sum_eq_zero fun nu _ ↦ Finset.sum_eq_zero fun rho _ ↦ by
      rw [hRicci nu rho, mul_zero]
  have hR : bundleScalarR γ N (fun _ ↦ c) p = 0 := by
    rw [bundleScalarR_const_factor N c hsymm, hK, mul_zero]
  refine ⟨fun nu rho ↦ ?_, fun a b ↦ ?_⟩
  · rw [horizEinsteinTensor_def, horizRicci_const_factor N c hsymm nu rho, hRicci nu rho, hR]
    simp
  · rw [vertEinsteinTensor_def, vertRicci_const_factor, hR]
    simp

/-- Vacuum solution for a flat base metric (`K_ν^μ_{ρσ} = 0`) and constant conformal factor
`f = const`. -/
theorem satisfiesBundleFieldEqs_vacuum_of_flat
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (c : ℝ) {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hK : ∀ nu mu rho sigma : Fin n, baseRiemannK γ p.1 nu mu rho sigma = 0) :
    SatisfiesBundleFieldEqs γ N (fun _ ↦ c) p 0 0 :=
  satisfiesBundleFieldEqs_vacuum_of_flatRicci N c hsymm fun nu rho ↦ by
    rw [baseRicci_def]
    exact Finset.sum_eq_zero fun mu _ ↦ hK nu mu rho mu

/-- Vacuum solution in the Riemannian limit (`f = 0`, `N = 0`) for a flat base metric
(`K_ν^μ_{ρσ} = 0`). -/
theorem satisfiesBundleFieldEqs_vacuum_riemannianLimit
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hK : ∀ nu mu rho sigma : Fin n, baseRiemannK γ p.1 nu mu rho sigma = 0) :
    SatisfiesBundleFieldEqs γ (fun _ _ _ ↦ 0) (fun _ ↦ 0) p 0 0 :=
  satisfiesBundleFieldEqs_vacuum_of_flat (fun _ _ _ ↦ 0) 0 hsymm hK

/-- For any constant base metric `γ = fun _ ↦ γ₀`, all base Christoffel symbols vanish. -/
theorem baseChristoffel_const
    (γ₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam mu nu : Fin n) :
    baseChristoffel (fun _ ↦ γ₀) x lam mu nu = 0 := by
  rw [baseChristoffel_def, TauCeti.Manifold.christoffelSecondKind_apply]
  have h1 : TauCeti.Manifold.christoffelFirstKind (fun _ ↦ γ₀) x
      (EuclideanSpace.single mu 1) (EuclideanSpace.single nu 1) = 0 := by
    ext w
    simp [TauCeti.Manifold.christoffelFirstKind_apply]
  rw [h1, map_zero, map_zero]
  simp

/-- Vacuum solution for a constant symmetric base metric `γ = fun _ ↦ γ₀`, `N = 0`, `f = 0`. -/
theorem satisfiesBundleFieldEqs_vacuum_constMetric
    {γ₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hsymm : γ₀.toBilinForm.IsSymm)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    SatisfiesBundleFieldEqs (fun _ ↦ γ₀) (fun _ _ _ ↦ 0) (fun _ ↦ 0) p 0 0 := by
  refine satisfiesBundleFieldEqs_vacuum_riemannianLimit (Filter.Eventually.of_forall fun _ ↦ hsymm)
    fun nu mu rho sigma ↦ ?_
  simp [baseRiemannK_def, FinslerGeometry.partialDeriv_apply, baseChristoffel_const]

/-- Non-vacuity witness: 4D Minkowski vacuum (`γ = η`, `N = 0`, `f = 0`) satisfies the bundle
field equations with `T = W = 0`, `1 < 4`, symmetric nondegenerate metric, and `ℛ = 0`. -/
theorem minkowski_vacuum_witness (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    SatisfiesBundleFieldEqs (fun _ ↦ TauCeti.Manifold.minkowskiBilin4CLM)
        (fun _ _ _ ↦ 0) (fun _ ↦ 0) p 0 0 ∧
      bundleScalarR (fun _ ↦ TauCeti.Manifold.minkowskiBilin4CLM)
        (fun _ _ _ ↦ 0) (fun _ ↦ 0) p = 0 := by
  have hfe : SatisfiesBundleFieldEqs (fun _ ↦ TauCeti.Manifold.minkowskiBilin4CLM)
      (fun _ _ _ ↦ 0) (fun _ ↦ 0) p 0 0 :=
    satisfiesBundleFieldEqs_vacuum_constMetric TauCeti.Manifold.minkowskiBilin4CLM_isSymm p
  refine ⟨hfe, ?_⟩
  have hR := bundleScalarR_eq_of_fieldEqs TauCeti.Manifold.minkowskiBilin4CLM_isSymm
    TauCeti.Manifold.minkowskiBilin4CLM_nondegenerate (by norm_num : 1 < 4) hfe
  simpa using hR

end EquivalenceAndVacuum

end Papers.arxiv_2308_13308
