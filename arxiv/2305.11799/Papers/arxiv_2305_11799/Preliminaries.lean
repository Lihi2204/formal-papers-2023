module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Jonathan Rohleder,
   "Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant
   width", arXiv:2305.11799 (v1), https://arxiv.org/abs/2305.11799. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.NeumannSpectrum.DiffeomorphismPullback
public import PaperLib.Analysis.Spectral.NeumannSpectrum.WeightedForm
public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import Papers.arxiv_2305_11799.Defs
public import Papers.arxiv_2305_11799.Domains

import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.InfiniteDimensional
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Preliminaries: Weighted Forms, Generalized Green Formula, and Pullback (`arXiv:2305.11799`)

Formalization of Section 2 (`Preliminaries`) of Corentin Léna and Jonathan Rohleder,
*"Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant width"*
(`arXiv:2305.11799v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11799.weightedL2NormSq`, `weightedL2Inner`: weighted `L²_w(Ω)` squared
  norm and inner product.
* `Papers.arxiv_2305_11799.proposition1_form_properties`, `lemma2_norm_equiv`: symmetry,
  nonnegativity, closedness, and Sobolev norm equivalence for `t_{A, Ω}`.
* `Papers.arxiv_2305_11799.IsOpTAOmegaPair`, `opTAOmegaDomain`, `HasDistributionalDivInL2`,
  `genConormalDeriv`, `generalized_green_formula`, `proposition3_opTAOmega_char`: form-associated
  operator `T_{A, Ω}`, distributional divergence `P u`, generalized co-normal derivative `γ₁ u`,
  generalized Green formula, and domain/action characterization.
* `Papers.arxiv_2305_11799.lemma4_trafo`, `corollary5_rayleigh_k`, `corollary5_rayleigh_mu2`,
  `corollary5_mu2_eq_sInf`, `corollary5_mu2_attained`, `corollary5_minimizer_iff`: `C¹`
  diffeomorphism pullback onto `Ω'` and Courant–Fischer / Rayleigh variational formulas.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2305.11799v1`):
* Proposition 2.1 (`main.tex:344-354`): `proposition1_form_properties`.
* Lemma 2.2 (`\label{lmEqu}`, `main.tex:358-361`): `lemma2_norm_equiv`.
* Equation `\eqref{eqIBP}` and Proposition 2.3 (`main.tex:367-398`): `IsOpTAOmegaPair`,
  `opTAOmegaDomain`, `HasDistributionalDivInL2`, `genConormalDeriv`, `generalized_green_formula`,
  `proposition3_opTAOmega_char`.
* Lemma 2.4 (`\label{lem:trafo}`, `main.tex:402-412`): `lemma4_trafo`.
* Corollary 2.5 (`\label{cor:Rayleigh}`, `main.tex:426-436`): `corollary5_rayleigh_k`,
  `corollary5_rayleigh_mu2`, `corollary5_mu2_eq_sInf`, `corollary5_mu2_attained`,
  `corollary5_minimizer_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open Filter MeasureTheory Module Set TopologicalSpace TauCeti TauCeti.PDE
open scoped Distributions ENNReal InnerProductSpace Matrix NNReal Real Topology

/-! ### Weighted `L²` Norm, Inner Product, and Quadratic Form Properties -/

section WeightedFormsAndNorms

/-- The squared weighted `L²_w(Ω)` norm `‖u‖_w² = ∫_Ω w(x) u(x)² dx`. -/
def weightedL2NormSq (Ω : Opens E2) (w : E2 → ℝ) (u : E2 → ℝ) : ℝ :=
  ∫ x in (Ω : Set E2), w x * u x ^ 2

/-- Definitional unfolding of `weightedL2NormSq`. -/
theorem weightedL2NormSq_def (Ω : Opens E2) (w : E2 → ℝ) (u : E2 → ℝ) :
    weightedL2NormSq Ω w u = ∫ x in (Ω : Set E2), w x * u x ^ 2 := by exact rfl

@[simp] theorem weightedL2NormSq_apply (Ω : Opens E2) (w : E2 → ℝ) (u : E2 → ℝ) :
    weightedL2NormSq Ω w u = ∫ x in (Ω : Set E2), w x * u x ^ 2 := by exact rfl

/-- The weighted `L²_w(Ω)` inner product `⟨u, v⟩_w = ∫_Ω w(x) u(x) v(x) dx`. -/
def weightedL2Inner (Ω : Opens E2) (w : E2 → ℝ) (u v : E2 → ℝ) : ℝ :=
  ∫ x in (Ω : Set E2), w x * (u x * v x)

/-- Definitional unfolding of `weightedL2Inner`. -/
theorem weightedL2Inner_def (Ω : Opens E2) (w : E2 → ℝ) (u v : E2 → ℝ) :
    weightedL2Inner Ω w u v = ∫ x in (Ω : Set E2), w x * (u x * v x) := by exact rfl

@[simp] theorem weightedL2Inner_apply (Ω : Opens E2) (w : E2 → ℝ) (u v : E2 → ℝ) :
    weightedL2Inner Ω w u v = ∫ x in (Ω : Set E2), w x * (u x * v x) := by exact rfl

/-- Diagonal identity `⟨u, u⟩_w = ‖u‖_w²`. -/
theorem weightedL2Inner_self_eq_weightedL2NormSq (Ω : Opens E2) (w : E2 → ℝ) (u : E2 → ℝ) :
    weightedL2Inner Ω w u u = weightedL2NormSq Ω w u := by
  simp only [weightedL2Inner_apply, weightedL2NormSq_apply, sq]

/-- Symmetry `⟨u, v⟩_w = ⟨v, u⟩_w` of the weighted `L²_w(Ω)` inner product. -/
theorem weightedL2Inner_symm (Ω : Opens E2) (w : E2 → ℝ) (u v : E2 → ℝ) :
    weightedL2Inner Ω w u v = weightedL2Inner Ω w v u := by
  simp only [weightedL2Inner_apply]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Nonnegativity `0 ≤ ‖u‖_w²` for a nonnegative weight `w` on `Ω`. -/
theorem weightedL2NormSq_nonneg {Ω : Opens E2} {w : E2 → ℝ}
    (hw : ∀ x ∈ (Ω : Set E2), 0 ≤ w x) (u : E2 → ℝ) : 0 ≤ weightedL2NormSq Ω w u := by
  rw [weightedL2NormSq_apply]; refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact mul_nonneg (hw x hx) (sq_nonneg _)

/-- Identification of `NeumannSpectrum.weightedL2Bilin Ω f hf` with `weightedL2Inner`. -/
theorem weightedL2Bilin_eq_weightedL2Inner (Ω : Opens E2) (f : E2 → ℝ)
    (hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω f) (u v : TauCeti.W1p volume Ω 2) :
    NeumannSpectrum.weightedL2Bilin Ω f hf u v =
      weightedL2Inner Ω (fun x ↦ (f x)⁻¹) (TauCeti.W1p.value u) (TauCeti.W1p.value v) :=
  NeumannSpectrum.weightedL2Bilin_apply Ω f hf u v

/-- Identification of `NeumannSpectrum.weightedL2Bilin Ω f hf u u` with `weightedL2NormSq`. -/
theorem weightedL2Bilin_self_eq_weightedL2NormSq (Ω : Opens E2) (f : E2 → ℝ)
    (hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω f) (u : TauCeti.W1p volume Ω 2) :
    NeumannSpectrum.weightedL2Bilin Ω f hf u u =
      weightedL2NormSq Ω (fun x ↦ (f x)⁻¹) (TauCeti.W1p.value u) := by
  rw [weightedL2Bilin_eq_weightedL2Inner, weightedL2Inner_self_eq_weightedL2NormSq]

/-- Symmetry, nonnegativity, and closedness (coercivity and symmetry of the shifted continuous
bilinear form `t_{A, Ω}[u, v] + ⟨u, v⟩_{1/f}` on `H¹(Ω)`) of the matrix-weighted Dirichlet form. -/
theorem proposition1_form_properties (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (f : E2 → ℝ) (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A)
    (hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω f) :
    (NeumannSpectrum.weightedDirichletBilin Ω A hA).IsSymm ∧
      (∀ u : TauCeti.W1p volume Ω 2, 0 ≤ NeumannSpectrum.weightedDirichletBilin Ω A hA u u) ∧
      (∀ u v : TauCeti.W1p volume Ω 2,
        NeumannSpectrum.weightedShiftedCLM Ω A f hA hf u v =
          NeumannSpectrum.weightedShiftedCLM Ω A f hA hf v u) ∧
      IsCoercive (NeumannSpectrum.weightedShiftedCLM Ω A f hA hf) :=
  ⟨NeumannSpectrum.weightedDirichletBilin_symm hA, NeumannSpectrum.weightedDirichletBilin_nonneg hA,
    NeumannSpectrum.weightedShiftedCLM_symm hA hf,
    NeumannSpectrum.isCoercive_weightedShiftedCLM hA hf⟩

/-- Expansion of `‖u‖_{A, Ω}²` as `t_{A, Ω}[u, u] + ‖u‖_{1/f}²`. -/
theorem weightedFormNormSq_eq_add_weightedL2NormSq (Ω : Opens E2)
    (A : E2 → Matrix (Fin 2) (Fin 2) ℝ) (f : E2 → ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A)
    (hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω f) (u : TauCeti.W1p volume Ω 2) :
    NeumannSpectrum.weightedFormNormSq Ω A f hA hf u =
      NeumannSpectrum.weightedDirichletBilin Ω A hA u u +
        weightedL2NormSq Ω (fun x ↦ (f x)⁻¹) (TauCeti.W1p.value u) := by
  rw [NeumannSpectrum.weightedFormNormSq_apply, weightedL2Bilin_self_eq_weightedL2NormSq]

/-- Equivalence of the form norm squared `‖u‖_{A, Ω}² = t_{A, Ω}[u, u] + ‖u‖_{1/f}²` with the
`H¹(Ω)` norm squared `‖u‖²`. -/
theorem lemma2_norm_equiv (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ) (f : E2 → ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A)
    (hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω f) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ u : TauCeti.W1p volume Ω 2,
        c₁ * ‖u‖ ^ 2 ≤ NeumannSpectrum.weightedFormNormSq Ω A f hA hf u ∧
        NeumannSpectrum.weightedFormNormSq Ω A f hA hf u ≤ c₂ * ‖u‖ ^ 2 :=
  NeumannSpectrum.weightedFormNormSq_equiv hA hf

end WeightedFormsAndNorms

/-! ### Self-Adjoint Form Operator `T_{A, Ω}` and Generalized Green Formula -/

section OperatorAndGreenFormula

private theorem memLp_inv_mul_of_weight {Ω : Opens E2} {f : E2 → ℝ}
    (hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω f)
    (v : Lp ℝ 2 (volume.restrict (Ω : Set E2))) :
    MemLp (fun x ↦ (f x)⁻¹ * v x) 2 (volume.restrict (Ω : Set E2)) := by
  obtain ⟨hmeasf, c, _, hc, _, hbounds⟩ :=
    (NeumannSpectrum.isUniformlyBoundedPosWeight_iff Ω f).mp hf
  refine MemLp.mono' ((Lp.memLp v).norm.const_mul c⁻¹)
    ((measurable_inv.comp_aemeasurable hmeasf.aemeasurable).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v)) ?_
  filter_upwards [hbounds] with x hx
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hc hx.1))]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hx.1) (abs_nonneg _)

private theorem integrable_inv_mul_lp_mul_value {Ω : Opens E2} {f : E2 → ℝ}
    (hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω f)
    (v : Lp ℝ 2 (volume.restrict (Ω : Set E2))) (φ : TauCeti.W1p volume Ω 2) :
    Integrable (fun x ↦ (f x)⁻¹ * v x * TauCeti.W1p.value φ x)
      (volume.restrict (Ω : Set E2)) :=
  (memLp_inv_mul_of_weight hf v).integrable_mul (Lp.memLp (TauCeti.W1p.value φ))

private theorem integral_lp_mul_value_eq_inner {Ω : Opens E2}
    (w : Lp ℝ 2 (volume.restrict (Ω : Set E2))) (φ : TauCeti.W1p volume Ω 2) :
    (∫ x in (Ω : Set E2), w x * TauCeti.W1p.value φ x) = ⟪w, TauCeti.W1p.valueL φ⟫_ℝ := by
  rw [L2.inner_def, TauCeti.W1p.valueL_apply]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _

private theorem eq_zero_of_inner_w1p0_eq_zero {Ω : Opens E2}
    (g : Lp ℝ 2 (volume.restrict (Ω : Set E2)))
    (h : ∀ ψ : TauCeti.W1p0 volume Ω 2, ⟪g, TauCeti.W1p0.valueL ψ⟫_ℝ = 0) : g = 0 := by
  let val0 := TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
  have hd : DenseRange val0 := TauCeti.W1p0.denseRange_valueL_two
  let s : Set (Lp ℝ 2 (volume.restrict (Ω : Set E2))) := { z | ⟪g, z⟫_ℝ = 0 }
  have hs : IsClosed s := isClosed_eq (innerSL ℝ g).continuous continuous_const
  have hsub : Set.range val0 ⊆ s := by rintro _ ⟨ψ, rfl⟩; exact h ψ
  exact inner_self_eq_zero.mp (hs.closure_subset_iff.mpr hsub (hd.closure_range ▸ mem_univ g))

/-- Weak variational relation `T_{A, Ω} u = v` in `L²_{1/f}(Ω)`: for all `φ ∈ H¹(Ω)`,
`t_{A, Ω}[u, φ] = ⟨v, φ⟩_{1/f}`. -/
def IsOpTAOmegaPair (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ) (f : E2 → ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A)
    (_hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω f)
    (u : TauCeti.W1p volume Ω 2) (v : Lp ℝ 2 (volume.restrict (Ω : Set E2))) : Prop :=
  ∀ φ : TauCeti.W1p volume Ω 2,
    NeumannSpectrum.weightedDirichletBilin Ω A hA u φ =
      ∫ x in (Ω : Set E2), (f x)⁻¹ * v x * TauCeti.W1p.value φ x

/-- Definitional unfolding of `IsOpTAOmegaPair`. -/
theorem isOpTAOmegaPair_def (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ) (f : E2 → ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A)
    (hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω f)
    (u : TauCeti.W1p volume Ω 2) (v : Lp ℝ 2 (volume.restrict (Ω : Set E2))) :
    IsOpTAOmegaPair Ω A f hA hf u v =
      (∀ φ : TauCeti.W1p volume Ω 2,
        NeumannSpectrum.weightedDirichletBilin Ω A hA u φ =
          ∫ x in (Ω : Set E2), (f x)⁻¹ * v x * TauCeti.W1p.value φ x) := by exact rfl

@[simp] theorem isOpTAOmegaPair_iff (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (f : E2 → ℝ) (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A)
    (hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω f)
    (u : TauCeti.W1p volume Ω 2) (v : Lp ℝ 2 (volume.restrict (Ω : Set E2))) :
    IsOpTAOmegaPair Ω A f hA hf u v ↔
      ∀ φ : TauCeti.W1p volume Ω 2,
        NeumannSpectrum.weightedDirichletBilin Ω A hA u φ =
          ∫ x in (Ω : Set E2), (f x)⁻¹ * v x * TauCeti.W1p.value φ x := by exact Iff.rfl

/-- Uniqueness of `v = T_{A, Ω} u` in `L²(Ω)` when `IsOpTAOmegaPair Ω A f hA hf u v` holds. -/
theorem isOpTAOmegaPair_unique {Ω : Opens E2} {A : E2 → Matrix (Fin 2) (Fin 2) ℝ}
    {f : E2 → ℝ} {hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A}
    {hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω f}
    {u : TauCeti.W1p volume Ω 2} {v₁ v₂ : Lp ℝ 2 (volume.restrict (Ω : Set E2))}
    (hv₁ : IsOpTAOmegaPair Ω A f hA hf u v₁) (hv₂ : IsOpTAOmegaPair Ω A f hA hf u v₂) :
    v₁ = v₂ := by
  have hmem := memLp_inv_mul_of_weight hf (v₁ - v₂)
  let g : Lp ℝ 2 (volume.restrict (Ω : Set E2)) := hmem.toLp (fun x ↦ (f x)⁻¹ * (v₁ - v₂) x)
  have hg_ae : (g : E2 → ℝ) =ᵐ[volume.restrict (Ω : Set E2)] fun x ↦ (f x)⁻¹ * (v₁ - v₂) x :=
    hmem.coeFn_toLp
  have hg_zero : g = 0 := by
    refine eq_zero_of_inner_w1p0_eq_zero g fun ψ ↦ ?_
    let φ : TauCeti.W1p volume Ω 2 := (ψ : TauCeti.W1p volume Ω 2)
    rw [TauCeti.W1p0.valueL_apply, ← TauCeti.W1p.valueL_apply φ, ← integral_lp_mul_value_eq_inner]
    have hae : (fun x ↦ g x * TauCeti.W1p.value φ x) =ᵐ[volume.restrict (Ω : Set E2)]
        fun x ↦ (f x)⁻¹ * v₁ x * TauCeti.W1p.value φ x -
          (f x)⁻¹ * v₂ x * TauCeti.W1p.value φ x := by
      filter_upwards [hg_ae, Lp.coeFn_sub v₁ v₂] with x hxg hsub; rw [hxg, hsub, Pi.sub_apply]; ring
    rw [integral_congr_ae hae, integral_sub (integrable_inv_mul_lp_mul_value hf v₁ φ)
      (integrable_inv_mul_lp_mul_value hf v₂ φ), ← hv₁ φ, ← hv₂ φ, sub_self]
  obtain ⟨_, c, _, hc, _, hbounds⟩ := (NeumannSpectrum.isUniformlyBoundedPosWeight_iff Ω f).mp hf
  refine Lp.ext ?_
  filter_upwards [hg_ae, hg_zero ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E2)),
    Lp.coeFn_sub v₁ v₂, hbounds] with x hxg hg0 hsub hbx
  have hmul0 : (f x)⁻¹ * (v₁ - v₂) x = 0 := by rw [← hxg, hg0, Pi.zero_apply]
  rw [hsub, Pi.sub_apply] at hmul0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left
    (inv_ne_zero (ne_of_gt (lt_of_lt_of_le hc hbx.1))))

/-- The domain `dom T_{A, Ω} ⊆ H¹(Ω)` of the form-associated operator `T_{A, Ω}`. -/
def opTAOmegaDomain (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ) (f : E2 → ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A)
    (hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω f) :
    Submodule ℝ (TauCeti.W1p volume Ω 2) where
  carrier := { u : TauCeti.W1p volume Ω 2 |
    ∃ v : Lp ℝ 2 (volume.restrict (Ω : Set E2)), IsOpTAOmegaPair Ω A f hA hf u v }
  zero_mem' := ⟨0, fun φ ↦ by
    simp only [map_zero, LinearMap.zero_apply]
    refine (integral_eq_zero_of_ae ?_).symm
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E2))] with x hx
    rw [hx, Pi.zero_apply, mul_zero, zero_mul]⟩
  add_mem' := by
    rintro u₁ u₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩; refine ⟨v₁ + v₂, fun φ ↦ ?_⟩
    rw [map_add, LinearMap.add_apply, hv₁ φ, hv₂ φ,
      ← integral_add (integrable_inv_mul_lp_mul_value hf v₁ φ)
        (integrable_inv_mul_lp_mul_value hf v₂ φ)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add v₁ v₂] with x hx; rw [hx, Pi.add_apply]; ring
  smul_mem' := by
    rintro c u ⟨v, hv⟩; refine ⟨c • v, fun φ ↦ ?_⟩
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hv φ, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c v] with x hx; rw [hx, Pi.smul_apply, smul_eq_mul]; ring

/-- Definitional unfolding of `opTAOmegaDomain`. -/
theorem opTAOmegaDomain_def (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ) (f : E2 → ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A)
    (hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω f) :
    (opTAOmegaDomain Ω A f hA hf : Set (TauCeti.W1p volume Ω 2)) =
      { u : TauCeti.W1p volume Ω 2 |
        ∃ v : Lp ℝ 2 (volume.restrict (Ω : Set E2)), IsOpTAOmegaPair Ω A f hA hf u v } := by
  exact rfl

@[simp] theorem mem_opTAOmegaDomain_iff (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (f : E2 → ℝ) (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A)
    (hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω f) (u : TauCeti.W1p volume Ω 2) :
    u ∈ opTAOmegaDomain Ω A f hA hf ↔
      ∃ v : Lp ℝ 2 (volume.restrict (Ω : Set E2)), IsOpTAOmegaPair Ω A f hA hf u v := by
  exact Iff.rfl

/-- `HasDistributionalDivInL2 Ω A hA u w` holds when the distribution `P u = -div(A ∇u)` is
represented by `w ∈ L²(Ω)`, i.e., `t_{A, Ω}[u, φ] = ∫_Ω w φ` for all `φ ∈ W^{1,2}_0(Ω)`. -/
def HasDistributionalDivInL2 (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A)
    (u : TauCeti.W1p volume Ω 2) (w : Lp ℝ 2 (volume.restrict (Ω : Set E2))) : Prop :=
  ∀ φ ∈ TauCeti.w1p0Submodule volume Ω 2,
    NeumannSpectrum.weightedDirichletBilin Ω A hA u φ =
      ∫ x in (Ω : Set E2), w x * TauCeti.W1p.value φ x

/-- Definitional unfolding of `HasDistributionalDivInL2`. -/
theorem hasDistributionalDivInL2_def (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A)
    (u : TauCeti.W1p volume Ω 2) (w : Lp ℝ 2 (volume.restrict (Ω : Set E2))) :
    HasDistributionalDivInL2 Ω A hA u w =
      (∀ φ ∈ TauCeti.w1p0Submodule volume Ω 2,
        NeumannSpectrum.weightedDirichletBilin Ω A hA u φ =
          ∫ x in (Ω : Set E2), w x * TauCeti.W1p.value φ x) := by exact rfl

@[simp] theorem hasDistributionalDivInL2_iff (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A)
    (u : TauCeti.W1p volume Ω 2) (w : Lp ℝ 2 (volume.restrict (Ω : Set E2))) :
    HasDistributionalDivInL2 Ω A hA u w ↔
      ∀ φ ∈ TauCeti.w1p0Submodule volume Ω 2,
        NeumannSpectrum.weightedDirichletBilin Ω A hA u φ =
          ∫ x in (Ω : Set E2), w x * TauCeti.W1p.value φ x := by exact Iff.rfl

private def pairingBilinLeftCLM (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A) (u : TauCeti.W1p volume Ω 2) :
    TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  let α_max := (NeumannSpectrum.weightedDirichletBilin_bounds hA).choose_spec.choose
  have hαmax : 0 ≤ α_max :=
    (NeumannSpectrum.weightedDirichletBilin_bounds hA).choose_spec.choose_spec.1.le.trans
      (NeumannSpectrum.weightedDirichletBilin_bounds hA).choose_spec.choose_spec.2.1
  (NeumannSpectrum.weightedDirichletBilin Ω A hA u).mkContinuous
    (α_max * ‖TauCeti.W1p.gradient u‖) fun φ ↦ by
      have hg : ‖TauCeti.W1p.gradient φ‖ ≤ ‖φ‖ := by
        nlinarith [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq φ, norm_nonneg φ,
          norm_nonneg (TauCeti.W1p.gradient φ), sq_nonneg ‖TauCeti.W1p.value φ‖]
      rw [Real.norm_eq_abs]
      exact ((NeumannSpectrum.weightedDirichletBilin_bounds hA).choose_spec.choose_spec.2.2.2 u
        φ).trans (mul_le_mul_of_nonneg_left hg (mul_nonneg hαmax (norm_nonneg _)))

/-- Distributional divergence representation in `L²(Ω)` is equivalent to testing against smooth
compactly supported functions `φ ∈ C_c^∞(Ω)`. -/
theorem hasDistributionalDivInL2_iff_testFunction (Ω : Opens E2)
    (A : E2 → Matrix (Fin 2) (Fin 2) ℝ) (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A)
    (u : TauCeti.W1p volume Ω 2) (w : Lp ℝ 2 (volume.restrict (Ω : Set E2))) :
    HasDistributionalDivInL2 Ω A hA u w ↔
      ∀ φ : 𝓓(Ω, ℝ),
        NeumannSpectrum.weightedDirichletBilin Ω A hA u
            (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =
          ∫ x in (Ω : Set E2), w x * φ x := by
  constructor
  · intro hw φ; rw [hw _ (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)]
    refine integral_congr_ae ?_
    filter_upwards
      [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx using by rw [hx]
  · intro htest φ hφ
    let s : Set (TauCeti.W1p volume Ω 2) :=
      { ψ | pairingBilinLeftCLM Ω A hA u ψ = ⟪w, TauCeti.W1p.valueL ψ⟫_ℝ }
    have hs_closed : IsClosed s :=
      isClosed_eq (pairingBilinLeftCLM Ω A hA u).continuous
        ((innerSL ℝ w).continuous.comp TauCeti.W1p.valueL.continuous)
    have hsub : (TauCeti.w1p0Submodule volume Ω 2 : Set (TauCeti.W1p volume Ω 2)) ⊆ s := by
      refine TauCeti.w1p0Submodule_subset_of_isClosed hs_closed fun ψ ↦ ?_
      change NeumannSpectrum.weightedDirichletBilin Ω A hA u
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ) = ⟪w, TauCeti.W1p.valueL _⟫_ℝ
      rw [← integral_lp_mul_value_eq_inner, htest ψ]; refine integral_congr_ae ?_
      filter_upwards
        [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ] with x hx using by rw [hx]
    have hmem := hsub hφ
    change NeumannSpectrum.weightedDirichletBilin Ω A hA u φ = ⟪w, TauCeti.W1p.valueL φ⟫_ℝ at hmem
    rwa [← integral_lp_mul_value_eq_inner] at hmem

private def greenResidueCLM (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A) (u : TauCeti.W1p volume Ω 2)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set E2))) : TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  -(innerSL ℝ w).comp TauCeti.W1p.valueL + pairingBilinLeftCLM Ω A hA u

private theorem greenResidueCLM_apply (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A) (u : TauCeti.W1p volume Ω 2)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set E2))) (φ : TauCeti.W1p volume Ω 2) :
    greenResidueCLM Ω A hA u w φ =
      -(∫ x in (Ω : Set E2), w x * TauCeti.W1p.value φ x) +
        NeumannSpectrum.weightedDirichletBilin Ω A hA u φ := by
  change -⟪w, TauCeti.W1p.valueL φ⟫_ℝ + NeumannSpectrum.weightedDirichletBilin Ω A hA u φ = _
  rw [integral_lp_mul_value_eq_inner]

private theorem w1p0Submodule_le_ker_greenResidueCLM (Ω : Opens E2)
    (A : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A) (u : TauCeti.W1p volume Ω 2)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set E2))) (hw : HasDistributionalDivInL2 Ω A hA u w) :
    (TauCeti.w1p0Submodule volume Ω 2).toSubmodule ≤ (greenResidueCLM Ω A hA u w).ker := by
  intro φ hφ; change greenResidueCLM Ω A hA u w φ = 0
  rw [greenResidueCLM_apply, hw φ hφ, neg_add_cancel]

/-- Canonical generalized co-normal derivative `γ₁ u ∈ H^{-1/2}(∂Ω) = (H¹(Ω) ⧸ H¹₀(Ω))'`
constructed via `Submodule.liftQL` / `Submodule.liftQ` onto `BoundaryTraceSpace Ω`. -/
def genConormalDeriv (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A) (u : TauCeti.W1p volume Ω 2)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set E2))) (hw : HasDistributionalDivInL2 Ω A hA u w) :
    TauCeti.PDE.BoundaryTraceSpace Ω →L[ℝ] ℝ :=
  (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.liftQL (greenResidueCLM Ω A hA u w)
    (w1p0Submodule_le_ker_greenResidueCLM Ω A hA u w hw)

/-- The generalized Green formula `⟨-P u, φ⟩ + t_{A, Ω}[u, φ] = ⟨γ₁ u, γ₀ φ⟩` for all
`φ ∈ H¹(Ω)`. -/
theorem generalized_green_formula (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A) (u : TauCeti.W1p volume Ω 2)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set E2))) (hw : HasDistributionalDivInL2 Ω A hA u w)
    (φ : TauCeti.W1p volume Ω 2) :
    -(∫ x in (Ω : Set E2), w x * TauCeti.W1p.value φ x) +
        NeumannSpectrum.weightedDirichletBilin Ω A hA u φ =
      genConormalDeriv Ω A hA u w hw (TauCeti.PDE.boundaryTraceQuotL Ω φ) := by
  rw [genConormalDeriv, TauCeti.PDE.boundaryTraceQuotL_apply, Submodule.liftQL_apply,
    Submodule.liftQ_apply, ContinuousLinearMap.coe_coe, greenResidueCLM_apply]

/-- Vanishing of the generalized co-normal derivative `γ₁ u = 0` holds if and only if the
variational identity `t_{A, Ω}[u, φ] = ∫_Ω w φ` extends to all `φ ∈ H¹(Ω)`. -/
theorem genConormalDeriv_eq_zero_iff (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A) (u : TauCeti.W1p volume Ω 2)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set E2))) (hw : HasDistributionalDivInL2 Ω A hA u w) :
    genConormalDeriv Ω A hA u w hw = 0 ↔
      ∀ φ : TauCeti.W1p volume Ω 2,
        NeumannSpectrum.weightedDirichletBilin Ω A hA u φ =
          ∫ x in (Ω : Set E2), w x * TauCeti.W1p.value φ x := by
  refine ⟨fun hγ φ ↦ ?_, fun hall ↦ ContinuousLinearMap.ext fun q ↦ ?_⟩
  · have h0 := congrArg
      (fun L : TauCeti.PDE.BoundaryTraceSpace Ω →L[ℝ] ℝ ↦ L (TauCeti.PDE.boundaryTraceQuotL Ω φ))
      hγ
    rw [zero_apply, ← generalized_green_formula Ω A hA u w hw φ] at h0; linarith
  · obtain ⟨φ, hφ⟩ := TauCeti.PDE.boundaryTraceQuotL_surjective Ω q
    have hq : (0 : TauCeti.PDE.BoundaryTraceSpace Ω →L[ℝ] ℝ) q = 0 := zero_apply q
    rw [hq, ← hφ, ← generalized_green_formula Ω A hA u w hw φ, hall φ, neg_add_cancel]

/-- Characterization of `T_{A, Ω}` via distributional divergence in `L²(Ω)` and vanishing
generalized co-normal derivative `γ₁ u = 0`, with `T_{A, Ω} u = f P u`. -/
theorem proposition3_opTAOmega_char (Ω : Opens E2) (A : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (f : E2 → ℝ) (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω A)
    (hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω f)
    (u : TauCeti.W1p volume Ω 2) (v : Lp ℝ 2 (volume.restrict (Ω : Set E2))) :
    IsOpTAOmegaPair Ω A f hA hf u v ↔
      ∃ (w : Lp ℝ 2 (volume.restrict (Ω : Set E2))) (hw : HasDistributionalDivInL2 Ω A hA u w),
        genConormalDeriv Ω A hA u w hw = 0 ∧
          (v : E2 → ℝ) =ᵐ[volume.restrict (Ω : Set E2)] fun x ↦ f x * w x := by
  obtain ⟨_, c, _, hc, _, hbounds⟩ := (NeumannSpectrum.isUniformlyBoundedPosWeight_iff Ω f).mp hf
  constructor
  · intro hv; have hmem_w := memLp_inv_mul_of_weight hf v
    let w : Lp ℝ 2 (volume.restrict (Ω : Set E2)) := hmem_w.toLp (fun x ↦ (f x)⁻¹ * v x)
    have hall : ∀ φ : TauCeti.W1p volume Ω 2, NeumannSpectrum.weightedDirichletBilin Ω A hA u φ =
        ∫ x in (Ω : Set E2), w x * TauCeti.W1p.value φ x := fun φ ↦ by
      rw [hv φ]; refine integral_congr_ae ?_
      filter_upwards [hmem_w.coeFn_toLp] with x hx using by rw [hx]
    refine ⟨w, fun φ _ ↦ hall φ, (genConormalDeriv_eq_zero_iff Ω A hA u w _).mpr hall, ?_⟩
    filter_upwards [hmem_w.coeFn_toLp, hbounds] with x hx hbx
    rw [hx, mul_inv_cancel_left₀ (ne_of_gt (lt_of_lt_of_le hc hbx.1))]
  · rintro ⟨w, hw, hγ, hv_ae⟩ φ
    rw [(genConormalDeriv_eq_zero_iff Ω A hA u w hw).mp hγ φ]; refine integral_congr_ae ?_
    filter_upwards [hv_ae, hbounds] with x hx hbx
    rw [hx, inv_mul_cancel_left₀ (ne_of_gt (lt_of_lt_of_le hc hbx.1))]

end OperatorAndGreenFormula

/-! ### Diffeomorphism Pullback and Courant–Fischer / Rayleigh Formulas -/

section PullbackAndRayleigh

private theorem abs_det_le_two_mul_sq (T : E2 →L[ℝ] E2) {L : ℝ} (hL : 0 ≤ L) (hT : ‖T‖ ≤ L) :
    |T.det| ≤ 2 * L ^ 2 := by
  let e := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  let M := LinearMap.toMatrix' (e.conj T.toLinearMap)
  have hdet_eq : T.det = M.det := by
    have h1 := LinearMap.det_conj T.toLinearMap e
    have h2 := LinearMap.det_toLin' M; rw [Matrix.toLin'_toMatrix'] at h2; exact h1.symm.trans h2
  have hentry : ∀ i j : Fin 2, |M i j| ≤ L := fun i j ↦ by
    let ej : Fin 2 → ℝ := Pi.single j 1
    have hMij : M i j = (T (WithLp.toLp 2 ej)).ofLp i := by
      have h := congrFun (Matrix.toLin'_apply M ej) i; rw [Matrix.toLin'_toMatrix'] at h
      have hmv : (M *ᵥ ej) i = M i j := by simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
      exact hmv.symm.trans h.symm
    have hnorm1 : ‖WithLp.toLp 2 ej‖ ≤ 1 := by
      rw [PiLp.norm_eq_of_L2]; simp [ej, Pi.single_apply]
    calc |M i j| = |(T (WithLp.toLp 2 ej)).ofLp i| := by rw [hMij]
      _ ≤ ‖T (WithLp.toLp 2 ej)‖ := PiLp.norm_apply_le (T (WithLp.toLp 2 ej)) i
      _ ≤ ‖T‖ * ‖WithLp.toLp 2 ej‖ := T.le_opNorm _
      _ ≤ L * 1 := mul_le_mul hT hnorm1 (norm_nonneg _) hL
      _ = L := mul_one L
  rw [hdet_eq, Matrix.det_fin_two]
  calc |M 0 0 * M 1 1 - M 0 1 * M 1 0|
      ≤ |M 0 0| * |M 1 1| + |M 0 1| * |M 1 0| := (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ L * L + L * L := by
        nlinarith [hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0,
          abs_nonneg (M 0 0), abs_nonneg (M 1 1), abs_nonneg (M 0 1), abs_nonneg (M 1 0)]
    _ = 2 * L ^ 2 := by ring

private theorem exists_det_lower_bound_of_c1_diffeo {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hleft : LeftInvOn Ψ Φ Ω) {L₂ : ℝ}
    (hL₂ : ∀ y ∈ (Ω' : Set E2), ‖fderiv ℝ Ψ y‖ ≤ L₂) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ (Ω : Set E2), c₀ ≤ |(fderiv ℝ Φ x).det| := by
  let M₂ : ℝ := max 1 L₂
  have hM₂ : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 L₂)
  refine ⟨(2 * M₂ ^ 2)⁻¹, inv_pos.mpr (mul_pos two_pos (pow_pos hM₂ 2)), fun x hx ↦ ?_⟩
  have hΦx := (hΦ.differentiableOn one_ne_zero x hx).differentiableAt (Ω.isOpen.mem_nhds hx)
  have hΨΦx := (hΨ.differentiableOn one_ne_zero (Φ x) (hmapsΦ hx)).differentiableAt
    (Ω'.isOpen.mem_nhds (hmapsΦ hx))
  have hev : (Ψ ∘ Φ) =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun z hz ↦ hleft hz
  have hcomp : (fderiv ℝ Ψ (Φ x)).comp (fderiv ℝ Φ x) = ContinuousLinearMap.id ℝ E2 := by
    rw [← fderiv_comp x hΨΦx hΦx, hev.fderiv_eq, fderiv_id]
  have hdet_mul : |(fderiv ℝ Ψ (Φ x)).det| * |(fderiv ℝ Φ x).det| = 1 := by
    have h := congrArg ContinuousLinearMap.det hcomp
    change LinearMap.det ((fderiv ℝ Ψ (Φ x)).toLinearMap.comp (fderiv ℝ Φ x).toLinearMap) =
      LinearMap.det (LinearMap.id (R := ℝ) (M := E2)) at h
    rw [LinearMap.det_comp, LinearMap.det_id] at h; simpa [abs_mul] using congrArg abs h
  have hΨ_pos : 0 < |(fderiv ℝ Ψ (Φ x)).det| := by
    by_contra h0
    rw [le_antisymm (not_lt.mp h0) (abs_nonneg _), zero_mul] at hdet_mul; norm_num at hdet_mul
  rw [eq_inv_of_mul_eq_one_right hdet_mul]
  exact inv_anti₀ hΨ_pos (abs_det_le_two_mul_sq _ hM₂.le
    ((hL₂ (Φ x) (hmapsΦ hx)).trans (le_max_right 1 L₂)))

/-- A `C¹` diffeomorphism `Φ : Ω → Ω'` with inverse `Ψ : Ω' → Ω` and uniformly bounded first
derivatives on `Ω` and `Ω'` induces a uniformly elliptic `pullbackMatrix Φ Ψ` on `Ω'`. -/
theorem isUniformlyEllipticMatrix_pullbackMatrix_of_bounds {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ L₂ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set E2), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set E2), ‖fderiv ℝ Ψ y‖ ≤ L₂) :
    NeumannSpectrum.IsUniformlyEllipticMatrix Ω' (NeumannSpectrum.pullbackMatrix Φ Ψ) := by
  obtain ⟨c₀, hc₀, hdet⟩ := exists_det_lower_bound_of_c1_diffeo hΦ hΨ hmapsΦ hleft hL₂
  exact NeumannSpectrum.isUniformlyEllipticMatrix_pullbackMatrix
    hΦ hΨ hmapsΨ hright hL₁ hL₂ hc₀ hdet

/-- A `C¹` diffeomorphism `Φ : Ω → Ω'` with inverse `Ψ : Ω' → Ω` and uniformly bounded first
derivatives on `Ω` and `Ω'` induces a uniformly bounded positive `pullbackWeight Φ Ψ` on `Ω'`. -/
theorem isUniformlyBoundedPosWeight_pullbackWeight_of_bounds {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) {L₁ L₂ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set E2), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set E2), ‖fderiv ℝ Ψ y‖ ≤ L₂) :
    NeumannSpectrum.IsUniformlyBoundedPosWeight Ω' (NeumannSpectrum.pullbackWeight Φ Ψ) := by
  obtain ⟨c₀, hc₀, hdet⟩ := exists_det_lower_bound_of_c1_diffeo hΦ hΨ hmapsΦ hleft hL₂
  exact NeumannSpectrum.isUniformlyBoundedPosWeight_pullbackWeight
    hΦ hΨ hmapsΨ hL₁ hc₀ hdet

private theorem map_restrict_le_and_ac {Ω Ω' : Opens E2} {Φ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hinj : InjOn Φ Ω) (hmapsΦ : MapsTo Φ Ω Ω')
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hdet : ∀ x ∈ (Ω : Set E2), c₀ ≤ |(fderiv ℝ Φ x).det|) :
    (volume.restrict (Ω : Set E2)).map Φ ≤
        (ENNReal.ofReal c₀)⁻¹ • volume.restrict (Ω' : Set E2) ∧
      (volume.restrict (Ω : Set E2)).map Φ ≪ volume.restrict (Ω' : Set E2) := by
  have hle := MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn volume Ω.isOpen
    (hΦ.differentiableOn one_ne_zero) hinj hmapsΦ hc₀ hdet
  refine ⟨hle, fun s hs ↦ ?_⟩
  have h := hle s
  rw [smul_apply, hs, smul_eq_mul, mul_zero] at h
  exact le_antisymm h bot_le

private theorem memLp_comp_of_c1_diffeo {Ω Ω' : Opens E2} {Φ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hinj : InjOn Φ Ω) (hmapsΦ : MapsTo Φ Ω Ω')
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hdet : ∀ x ∈ (Ω : Set E2), c₀ ≤ |(fderiv ℝ Φ x).det|)
    (v : Lp ℝ 2 (volume.restrict (Ω' : Set E2))) :
    MemLp (fun x ↦ v (Φ x)) 2 (volume.restrict (Ω : Set E2)) := by
  have hle := (map_restrict_le_and_ac hΦ hinj hmapsΦ hc₀ hdet).1
  have hΦ_meas : AEMeasurable Φ (volume.restrict (Ω : Set E2)) :=
    hΦ.continuousOn.aemeasurable Ω.isOpen.measurableSet
  have hC_lt : ((ENNReal.ofReal c₀)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc₀).ne')
  exact (MeasureTheory.eLpNorm_comp_le_of_map_le_smul hΦ_meas hle 2).trans_lt
    (ENNReal.mul_lt_top hC_lt (Lp.memLp v).eLpNorm_lt_top)

private theorem pullbackL2Fun_add {Ω Ω' : Opens E2} {Φ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hinj : InjOn Φ Ω) (hmapsΦ : MapsTo Φ Ω Ω')
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hdet : ∀ x ∈ (Ω : Set E2), c₀ ≤ |(fderiv ℝ Φ x).det|)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ω' : Set E2))) :
    (memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet (v₁ + v₂)).toLp (fun x ↦ (v₁ + v₂) (Φ x)) =
      (memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet v₁).toLp (fun x ↦ v₁ (Φ x)) +
        (memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet v₂).toLp (fun x ↦ v₂ (Φ x)) := by
  apply Lp.ext
  have hac := (map_restrict_le_and_ac hΦ hinj hmapsΦ hc₀ hdet).2
  have hΦ_meas : AEMeasurable Φ (volume.restrict (Ω : Set E2)) :=
    hΦ.continuousOn.aemeasurable Ω.isOpen.measurableSet
  have h12 := (memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet (v₁ + v₂)).coeFn_toLp
  have h1 := (memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet v₁).coeFn_toLp
  have h2 := (memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet v₂).coeFn_toLp
  have hcomp := MeasureTheory.ae_comp_of_map_absolutelyContinuous hΦ_meas hac
    (Lp.coeFn_add v₁ v₂).eventually
  filter_upwards [h12, h1, h2, hcomp, Lp.coeFn_add
    ((memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet v₁).toLp (fun x ↦ v₁ (Φ x)))
    ((memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet v₂).toLp (fun x ↦ v₂ (Φ x)))] with
    x hx12 hx1 hx2 hcx hadd
  rw [hx12, hcx, Pi.add_apply, hadd, Pi.add_apply, hx1, hx2]

private theorem pullbackL2Fun_smul {Ω Ω' : Opens E2} {Φ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hinj : InjOn Φ Ω) (hmapsΦ : MapsTo Φ Ω Ω')
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hdet : ∀ x ∈ (Ω : Set E2), c₀ ≤ |(fderiv ℝ Φ x).det|)
    (c : ℝ) (v : Lp ℝ 2 (volume.restrict (Ω' : Set E2))) :
    (memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet (c • v)).toLp (fun x ↦ (c • v) (Φ x)) =
      c • (memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet v).toLp (fun x ↦ v (Φ x)) := by
  apply Lp.ext
  have hac := (map_restrict_le_and_ac hΦ hinj hmapsΦ hc₀ hdet).2
  have hΦ_meas : AEMeasurable Φ (volume.restrict (Ω : Set E2)) :=
    hΦ.continuousOn.aemeasurable Ω.isOpen.measurableSet
  have hcv := (memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet (c • v)).coeFn_toLp
  have hv := (memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet v).coeFn_toLp
  have hcomp := MeasureTheory.ae_comp_of_map_absolutelyContinuous hΦ_meas hac
    (Lp.coeFn_smul c v).eventually
  filter_upwards [hcv, hv, hcomp, Lp.coeFn_smul c
    ((memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet v).toLp (fun x ↦ v (Φ x)))] with
    x hxcv hxv hcx hsm
  rw [hxcv, hcx, Pi.smul_apply, hsm, Pi.smul_apply, hxv]

private def pullbackL2CLM {Ω Ω' : Opens E2} {Φ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hinj : InjOn Φ Ω) (hmapsΦ : MapsTo Φ Ω Ω')
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hdet : ∀ x ∈ (Ω : Set E2), c₀ ≤ |(fderiv ℝ Φ x).det|) :
    Lp ℝ 2 (volume.restrict (Ω' : Set E2)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E2)) :=
  let μ := volume.restrict (Ω : Set E2)
  let ν := volume.restrict (Ω' : Set E2)
  let hΦ_meas : AEMeasurable Φ μ := hΦ.continuousOn.aemeasurable Ω.isOpen.measurableSet
  let hle := (map_restrict_le_and_ac hΦ hinj hmapsΦ hc₀ hdet).1
  let C_enn : ℝ≥0∞ := ((ENNReal.ofReal c₀)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hC_lt : C_enn < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc₀).ne')
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet v).toLp
        (fun x ↦ v (Φ x))
      map_add' := pullbackL2Fun_add hΦ hinj hmapsΦ hc₀ hdet
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply]
        exact pullbackL2Fun_smul hΦ hinj hmapsΦ hc₀ hdet c v }
    C_enn.toReal fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, eLpNorm_congr_ae
        (memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet v).coeFn_toLp, Lp.norm_def]
      calc (eLpNorm (fun x ↦ v (Φ x)) 2 μ).toReal
          ≤ (C_enn * eLpNorm v 2 ν).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top hC_lt.ne (Lp.memLp v).eLpNorm_lt_top.ne)
              (MeasureTheory.eLpNorm_comp_le_of_map_le_smul hΦ_meas hle 2)
        _ = C_enn.toReal * (eLpNorm v 2 ν).toReal := ENNReal.toReal_mul

private theorem pullbackL2CLM_ae {Ω Ω' : Opens E2} {Φ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hinj : InjOn Φ Ω) (hmapsΦ : MapsTo Φ Ω Ω')
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hdet : ∀ x ∈ (Ω : Set E2), c₀ ≤ |(fderiv ℝ Φ x).det|)
    (v : Lp ℝ 2 (volume.restrict (Ω' : Set E2))) :
    (pullbackL2CLM hΦ hinj hmapsΦ hc₀ hdet v : E2 → ℝ) =ᵐ[volume.restrict (Ω : Set E2)]
      fun x ↦ v (Φ x) :=
  (memLp_comp_of_c1_diffeo hΦ hinj hmapsΦ hc₀ hdet v).coeFn_toLp

private theorem pullbackL2CLM_comp_of_leftInvOn {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω')
    {c₀ c' : ℝ} (hc₀ : 0 < c₀) (hdet : ∀ x ∈ (Ω : Set E2), c₀ ≤ |(fderiv ℝ Φ x).det|)
    (hc' : 0 < c') (hΨdet : ∀ y ∈ (Ω' : Set E2), c' ≤ |(fderiv ℝ Ψ y).det|)
    (v : Lp ℝ 2 (volume.restrict (Ω' : Set E2))) :
    pullbackL2CLM hΨ hright.injOn hmapsΨ hc' hΨdet
        (pullbackL2CLM hΦ hleft.injOn hmapsΦ hc₀ hdet v) = v := by
  apply Lp.ext
  have hacΨ := (map_restrict_le_and_ac hΨ hright.injOn hmapsΨ hc' hΨdet).2
  have hΨ_meas : AEMeasurable Ψ (volume.restrict (Ω' : Set E2)) :=
    hΨ.continuousOn.aemeasurable Ω'.isOpen.measurableSet
  have h1 := pullbackL2CLM_ae hΨ hright.injOn hmapsΨ hc' hΨdet
    (pullbackL2CLM hΦ hleft.injOn hmapsΦ hc₀ hdet v)
  have h2 := MeasureTheory.ae_comp_of_map_absolutelyContinuous hΨ_meas hacΨ
    (pullbackL2CLM_ae hΦ hleft.injOn hmapsΦ hc₀ hdet v).eventually
  filter_upwards [h1, h2, ae_restrict_mem Ω'.isOpen.measurableSet] with y hy1 hy2 hy
  rw [hy1, hy2, hright hy]

private def pullbackL2Equiv {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω')
    {c₀ c' : ℝ} (hc₀ : 0 < c₀) (hdet : ∀ x ∈ (Ω : Set E2), c₀ ≤ |(fderiv ℝ Φ x).det|)
    (hc' : 0 < c') (hΨdet : ∀ y ∈ (Ω' : Set E2), c' ≤ |(fderiv ℝ Ψ y).det|) :
    Lp ℝ 2 (volume.restrict (Ω' : Set E2)) ≃L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E2)) :=
  let pullL2Φ := pullbackL2CLM hΦ hleft.injOn hmapsΦ hc₀ hdet
  let pullL2Ψ := pullbackL2CLM hΨ hright.injOn hmapsΨ hc' hΨdet
  { toLinearEquiv := LinearEquiv.ofLinearMap pullL2Φ.toLinearMap pullL2Ψ.toLinearMap
      (LinearMap.ext fun w ↦ pullbackL2CLM_comp_of_leftInvOn
        hΨ hΦ hmapsΨ hmapsΦ hright hleft hc' hΨdet hc₀ hdet w)
      (LinearMap.ext fun v ↦ pullbackL2CLM_comp_of_leftInvOn
        hΦ hΨ hmapsΦ hmapsΨ hleft hright hc₀ hdet hc' hΨdet v)
    continuous_toFun := pullL2Φ.continuous
    continuous_invFun := pullL2Ψ.continuous }

private def pullbackW1pEquiv {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω')
    {L₁ L₂ c₀ c' : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set E2), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set E2), ‖fderiv ℝ Ψ y‖ ≤ L₂)
    (hc₀ : 0 < c₀) (hdet : ∀ x ∈ (Ω : Set E2), c₀ ≤ |(fderiv ℝ Φ x).det|)
    (hc' : 0 < c') (hΨdet : ∀ y ∈ (Ω' : Set E2), c' ≤ |(fderiv ℝ Ψ y).det|) :
    TauCeti.W1p volume Ω' 2 ≃L[ℝ] TauCeti.W1p volume Ω 2 :=
  let hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let hdΦ := hΦ.differentiableOn one_ne_zero
  let hdΨ := hΨ.differentiableOn one_ne_zero
  let pullΦCLM := TauCeti.W1p.compL (mu := volume) Φ hp hdΦ hleft.injOn hmapsΦ hL₁ hc₀ hdet
  let pullΨCLM := TauCeti.W1p.compL (mu := volume) Ψ hp hdΨ hright.injOn hmapsΨ hL₂ hc' hΨdet
  { toLinearEquiv := LinearEquiv.ofLinearMap pullΦCLM.toLinearMap pullΨCLM.toLinearMap
      (LinearMap.ext fun v ↦ TauCeti.W1p.compL_compL_of_leftInvOn (mu := volume) Φ hp hdΦ
        hleft.injOn hmapsΦ hL₁ hc₀ hdet hdΨ hright.injOn hmapsΨ hL₂ hc' hΨdet hleft v)
      (LinearMap.ext fun u ↦ TauCeti.W1p.compL_compL_of_leftInvOn (mu := volume) Ψ hp hdΨ
        hright.injOn hmapsΨ hL₂ hc' hΨdet hdΦ hleft.injOn hmapsΦ hL₁ hc₀ hdet hright u)
    continuous_toFun := pullΦCLM.continuous
    continuous_invFun := pullΨCLM.continuous }

private theorem integral_comp_diffeo_aux {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') (g : E2 → ℝ) :
    (∫ y in (Ω' : Set E2), g y) = ∫ x in (Ω : Set E2), |(fderiv ℝ Φ x).det| * g (Φ x) := by
  have himg : Φ '' (Ω : Set E2) = (Ω' : Set E2) :=
    Set.Subset.antisymm hmapsΦ.image_subset fun y hy ↦ ⟨Ψ y, hmapsΨ hy, hright hy⟩
  rw [← himg]
  exact integral_image_eq_integral_abs_det_fderiv_smul volume Ω.isOpen.measurableSet
    (fun x hx ↦ ((hΦ.differentiableOn one_ne_zero x hx).differentiableAt
      (Ω.isOpen.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt) hleft.injOn g

private theorem inner_pullbackL2CLM {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω')
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hdet : ∀ x ∈ (Ω : Set E2), c₀ ≤ |(fderiv ℝ Φ x).det|)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ω' : Set E2))) :
    ⟪pullbackL2CLM hΦ hleft.injOn hmapsΦ hc₀ hdet v₁,
        pullbackL2CLM hΦ hleft.injOn hmapsΦ hc₀ hdet v₂⟫_ℝ =
      ∫ y in (Ω' : Set E2), (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * (v₁ y * v₂ y) := by
  let pullL2Φ := pullbackL2CLM hΦ hleft.injOn hmapsΦ hc₀ hdet
  have h1 : (∫ x in (Ω : Set E2), pullL2Φ v₁ x * pullL2Φ v₂ x) =
      ∫ x in (Ω : Set E2), v₁ (Φ x) * v₂ (Φ x) := by
    refine integral_congr_ae ?_
    filter_upwards [pullbackL2CLM_ae hΦ hleft.injOn hmapsΦ hc₀ hdet v₁,
      pullbackL2CLM_ae hΦ hleft.injOn hmapsΦ hc₀ hdet v₂] with x hx1 hx2
    rw [hx1, hx2]
  have hcov : (∫ y in (Ω' : Set E2),
        (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * (v₁ y * v₂ y)) =
      ∫ x in (Ω : Set E2), |(fderiv ℝ Φ x).det| *
        ((NeumannSpectrum.pullbackWeight Φ Ψ (Φ x))⁻¹ * (v₁ (Φ x) * v₂ (Φ x))) :=
    integral_comp_diffeo_aux hΦ hmapsΦ hmapsΨ hleft hright
      fun y ↦ (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * (v₁ y * v₂ y)
  have h2 : (∫ x in (Ω : Set E2), |(fderiv ℝ Φ x).det| *
        ((NeumannSpectrum.pullbackWeight Φ Ψ (Φ x))⁻¹ * (v₁ (Φ x) * v₂ (Φ x)))) =
      ∫ x in (Ω : Set E2), v₁ (Φ x) * v₂ (Φ x) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hdet_ne : |(fderiv ℝ Φ x).det| ≠ 0 := ne_of_gt (lt_of_lt_of_le hc₀ (hdet x hx))
    rw [NeumannSpectrum.pullbackWeight_apply, hleft hx, ← mul_assoc, mul_inv_cancel₀ hdet_ne,
      one_mul]
  rw [L2.inner_def]
  have hcomm : (∫ x in (Ω : Set E2), ⟪pullL2Φ v₁ x, pullL2Φ v₂ x⟫_ℝ) =
      ∫ x in (Ω : Set E2), pullL2Φ v₁ x * pullL2Φ v₂ x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _
  rw [hcomm, h1, hcov, h2]

private theorem w1p_compL_const {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hmapsΦ : MapsTo Φ Ω Ω') (hleft : LeftInvOn Ψ Φ Ω)
    {L₁ c₀ : ℝ} (hL₁ : ∀ x ∈ (Ω : Set E2), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hc₀ : 0 < c₀) (hdet : ∀ x ∈ (Ω : Set E2), c₀ ≤ |(fderiv ℝ Φ x).det|)
    [IsFiniteMeasure (volume.restrict (Ω : Set E2))] (c : ℝ) (u : TauCeti.W1p volume Ω' 2)
    (hu : (TauCeti.W1p.value u : E2 → ℝ) =ᵐ[volume.restrict (Ω' : Set E2)] fun _ ↦ c) :
    TauCeti.W1p.compL (mu := volume) Φ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (hΦ.differentiableOn one_ne_zero) hleft.injOn hmapsΦ hL₁ hc₀ hdet u =
      TauCeti.W1p.const c := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  have hac := (map_restrict_le_and_ac hΦ hleft.injOn hmapsΦ hc₀ hdet).2
  have hΦ_meas : AEMeasurable Φ (volume.restrict (Ω : Set E2)) :=
    hΦ.continuousOn.aemeasurable Ω.isOpen.measurableSet
  have h1 := TauCeti.W1p.value_compL_ae (mu := volume) Φ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (hΦ.differentiableOn one_ne_zero) hleft.injOn hmapsΦ hL₁ hc₀ hdet u
  have h2 := MeasureTheory.ae_comp_of_map_absolutelyContinuous hΦ_meas hac hu
  have h3 := Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (Ω : Set E2)) c
  rw [TauCeti.W1p.value_const (Omega := Ω)]
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, Function.const_apply]

private theorem lemma4_trafo_core {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ L₂ c₀ c' : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set E2), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set E2), ‖fderiv ℝ Ψ y‖ ≤ L₂)
    (hc₀ : 0 < c₀) (hdet : ∀ x ∈ (Ω : Set E2), c₀ ≤ |(fderiv ℝ Φ x).det|)
    (_hc' : 0 < c') (_hΨdet : ∀ y ∈ (Ω' : Set E2), c' ≤ |(fderiv ℝ Ψ y).det|)
    (pullΦ : TauCeti.W1p volume Ω' 2 ≃L[ℝ] TauCeti.W1p volume Ω 2)
    (pullL2Φ : Lp ℝ 2 (volume.restrict (Ω' : Set E2)) ≃L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set E2)))
    (hpullΦ : ∀ u : TauCeti.W1p volume Ω' 2,
      pullΦ u = TauCeti.W1p.compL (mu := volume) Φ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (hΦ.differentiableOn one_ne_zero) hleft.injOn hmapsΦ hL₁ hc₀ hdet u)
    (hpullL2Φ : ∀ v : Lp ℝ 2 (volume.restrict (Ω' : Set E2)),
      pullL2Φ v = pullbackL2CLM hΦ hleft.injOn hmapsΦ hc₀ hdet v) :
    ∃ (pullΦ : TauCeti.W1p volume Ω' 2 ≃L[ℝ] TauCeti.W1p volume Ω 2)
      (pullL2Φ : Lp ℝ 2 (volume.restrict (Ω' : Set E2)) ≃L[ℝ]
        Lp ℝ 2 (volume.restrict (Ω : Set E2))),
      (∀ u : TauCeti.W1p volume Ω' 2,
        (TauCeti.W1p.value (pullΦ u) : E2 → ℝ) =ᵐ[volume.restrict (Ω : Set E2)]
          fun x ↦ TauCeti.W1p.value u (Φ x)) ∧
      (∀ v : Lp ℝ 2 (volume.restrict (Ω' : Set E2)),
        (pullL2Φ v : E2 → ℝ) =ᵐ[volume.restrict (Ω : Set E2)] fun x ↦ v (Φ x)) ∧
      (∀ u : TauCeti.W1p volume Ω' 2,
        TauCeti.W1p.value (pullΦ u) = pullL2Φ (TauCeti.W1p.value u)) ∧
      (∀ u : TauCeti.W1p volume Ω' 2,
        ∫ x in (Ω : Set E2), ‖TauCeti.W1p.gradient (pullΦ u) x‖ ^ 2 =
          NeumannSpectrum.weightedDirichletBilin Ω'
            (NeumannSpectrum.pullbackMatrix Φ Ψ)
            (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
              hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂) u u) ∧
      (∀ u v : TauCeti.W1p volume Ω' 2,
        TauCeti.PDE.neumannDirichletBilin Ω (pullΦ u) (pullΦ v) =
          NeumannSpectrum.weightedDirichletBilin Ω'
            (NeumannSpectrum.pullbackMatrix Φ Ψ)
            (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
              hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂) u v) ∧
      (∀ u v : TauCeti.W1p volume Ω' 2,
        TauCeti.PDE.neumannL2Bilin Ω (pullΦ u) (pullΦ v) =
          NeumannSpectrum.weightedL2Bilin Ω'
            (NeumannSpectrum.pullbackWeight Φ Ψ)
            (isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
              hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂) u v) ∧
      (∀ v₁ v₂ : Lp ℝ 2 (volume.restrict (Ω' : Set E2)),
        ⟪pullL2Φ v₁, pullL2Φ v₂⟫_ℝ =
          ∫ y in (Ω' : Set E2), (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * (v₁ y * v₂ y)) ∧
      (∀ (u : TauCeti.W1p volume Ω' 2) (v : Lp ℝ 2 (volume.restrict (Ω' : Set E2))),
        IsOpTAOmegaPair Ω' (NeumannSpectrum.pullbackMatrix Φ Ψ)
            (NeumannSpectrum.pullbackWeight Φ Ψ)
            (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
              hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂)
            (isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
              hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂) u v ↔
          ∀ ψ : TauCeti.W1p volume Ω 2,
            TauCeti.PDE.neumannDirichletBilin Ω (pullΦ u) ψ =
              ⟪pullL2Φ v, TauCeti.W1p.valueL ψ⟫_ℝ) ∧
      (∀ k : ℕ,
        TauCeti.PDE.neumannEigenvalue Ω k =
          NeumannSpectrum.weightedEigenvalue Ω'
            (NeumannSpectrum.pullbackMatrix Φ Ψ) (NeumannSpectrum.pullbackWeight Φ Ψ)
            (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
              hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂)
            (isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
              hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂) k) := by
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hdΦ := hΦ.differentiableOn one_ne_zero
  have hval_ae : ∀ u : TauCeti.W1p volume Ω' 2,
      (TauCeti.W1p.value (pullΦ u) : E2 → ℝ) =ᵐ[volume.restrict (Ω : Set E2)]
        fun x ↦ TauCeti.W1p.value u (Φ x) := fun u ↦ by
    have heq : (TauCeti.W1p.value (pullΦ u) : E2 → ℝ) =
        (TauCeti.W1p.value (TauCeti.W1p.compL (mu := volume) Φ hp hdΦ
          hleft.injOn hmapsΦ hL₁ hc₀ hdet u) : E2 → ℝ) :=
      congrArg (fun x ↦ (TauCeti.W1p.value x : E2 → ℝ)) (hpullΦ u)
    exact heq.symm ▸
      TauCeti.W1p.value_compL_ae (mu := volume) Φ hp hdΦ hleft.injOn hmapsΦ hL₁ hc₀ hdet u
  have hl2_ae : ∀ v : Lp ℝ 2 (volume.restrict (Ω' : Set E2)),
      (pullL2Φ v : E2 → ℝ) =ᵐ[volume.restrict (Ω : Set E2)] fun x ↦ v (Φ x) := fun v ↦ by
    have heq : (pullL2Φ v : E2 → ℝ) =
        (pullbackL2CLM hΦ hleft.injOn hmapsΦ hc₀ hdet v : E2 → ℝ) :=
      congrArg (fun x : Lp ℝ 2 (volume.restrict (Ω : Set E2)) ↦ (x : E2 → ℝ)) (hpullL2Φ v)
    exact heq.symm ▸ pullbackL2CLM_ae hΦ hleft.injOn hmapsΦ hc₀ hdet v
  have hval_eq : ∀ u : TauCeti.W1p volume Ω' 2,
      TauCeti.W1p.value (pullΦ u) = pullL2Φ (TauCeti.W1p.value u) := fun u ↦ by
    apply Lp.ext
    filter_upwards [hval_ae u, hl2_ae (TauCeti.W1p.value u)] with x hx1 hx2
    exact hx1.trans hx2.symm
  have hdir : ∀ u v : TauCeti.W1p volume Ω' 2,
      TauCeti.PDE.neumannDirichletBilin Ω (pullΦ u) (pullΦ v) =
        NeumannSpectrum.weightedDirichletBilin Ω' (NeumannSpectrum.pullbackMatrix Φ Ψ)
          (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
            hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂) u v := fun u v ↦
    (congrArg₂ (fun x y ↦ TauCeti.PDE.neumannDirichletBilin Ω x y)
      (hpullΦ u) (hpullΦ v)).trans
      (NeumannSpectrum.neumannDirichletBilin_compL_eq
        hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂ hc₀ hdet u v)
  have hl2form : ∀ u v : TauCeti.W1p volume Ω' 2,
      TauCeti.PDE.neumannL2Bilin Ω (pullΦ u) (pullΦ v) =
        NeumannSpectrum.weightedL2Bilin Ω' (NeumannSpectrum.pullbackWeight Φ Ψ)
          (isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
            hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂) u v := fun u v ↦
    (congrArg₂ (fun x y ↦ TauCeti.PDE.neumannL2Bilin Ω x y)
      (hpullΦ u) (hpullΦ v)).trans
      (NeumannSpectrum.neumannL2Bilin_compL_eq
        hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hc₀ hdet u v)
  have hl2 : ∀ v₁ v₂ : Lp ℝ 2 (volume.restrict (Ω' : Set E2)),
      ⟪pullL2Φ v₁, pullL2Φ v₂⟫_ℝ =
        ∫ y in (Ω' : Set E2), (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * (v₁ y * v₂ y) :=
    fun v₁ v₂ ↦
      (congrArg₂ (fun x y ↦ ⟪x, y⟫_ℝ) (hpullL2Φ v₁) (hpullL2Φ v₂)).trans
        (inner_pullbackL2CLM hΦ hmapsΦ hmapsΨ hleft hright hc₀ hdet v₁ v₂)
  refine ⟨pullΦ, pullL2Φ, hval_ae, hl2_ae, hval_eq,
    fun u ↦
      (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (pullΦ u)).trans
        ((TauCeti.PDE.neumannDirichletBilin_self Ω (pullΦ u)).symm.trans (hdir u u)),
    hdir, hl2form, hl2, fun u v ↦ ?_,
    fun k ↦ NeumannSpectrum.neumannEigenvalue_eq_weightedEigenvalue
      hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂ hc₀ hdet k⟩
  have hpair (φ : TauCeti.W1p volume Ω' 2) :
      (∫ y in (Ω' : Set E2),
          (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * v y * TauCeti.W1p.value φ y) =
        ⟪pullL2Φ v, TauCeti.W1p.valueL (pullΦ φ)⟫_ℝ := by
    rw [TauCeti.W1p.valueL_apply, hval_eq φ, hl2 v (TauCeti.W1p.value φ)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); ring
  constructor
  · intro huv ψ
    have h1 := huv (pullΦ.symm ψ)
    have h2 := hdir u (pullΦ.symm ψ)
    have h3 := congrArg (fun x ↦ TauCeti.PDE.neumannDirichletBilin Ω (pullΦ u) x)
      (pullΦ.apply_symm_apply ψ)
    have h4 := congrArg (fun x ↦ ⟪pullL2Φ v, TauCeti.W1p.valueL x⟫_ℝ)
      (pullΦ.apply_symm_apply ψ)
    exact h3.symm.trans (h2.trans ((h1.trans (hpair (pullΦ.symm ψ))).trans h4))
  · intro hΔ φ
    exact (hdir u φ).symm.trans ((hΔ (pullΦ φ)).trans (hpair φ).symm)

/-- Transformation of `H¹(Ω') ≃ H¹(Ω)` and `L²_{1/f}(Ω') ≃ L²(Ω)`, the Dirichlet and `L²` forms,
the operator isomorphism `-Δ_N ≃ T_{A, Ω'}`, and equality of Neumann eigenvalues `μ_k(Ω)` under a
`C¹`-diffeomorphism `Φ : Ω → Ω'` with inverse `Ψ` and bounded first derivatives. -/
theorem lemma4_trafo {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ L₂ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set E2), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set E2), ‖fderiv ℝ Ψ y‖ ≤ L₂) :
    ∃ (pullΦ : TauCeti.W1p volume Ω' 2 ≃L[ℝ] TauCeti.W1p volume Ω 2)
      (pullL2Φ : Lp ℝ 2 (volume.restrict (Ω' : Set E2)) ≃L[ℝ]
        Lp ℝ 2 (volume.restrict (Ω : Set E2))),
      (∀ u : TauCeti.W1p volume Ω' 2,
        (TauCeti.W1p.value (pullΦ u) : E2 → ℝ) =ᵐ[volume.restrict (Ω : Set E2)]
          fun x ↦ TauCeti.W1p.value u (Φ x)) ∧
      (∀ v : Lp ℝ 2 (volume.restrict (Ω' : Set E2)),
        (pullL2Φ v : E2 → ℝ) =ᵐ[volume.restrict (Ω : Set E2)] fun x ↦ v (Φ x)) ∧
      (∀ u : TauCeti.W1p volume Ω' 2,
        TauCeti.W1p.value (pullΦ u) = pullL2Φ (TauCeti.W1p.value u)) ∧
      (∀ u : TauCeti.W1p volume Ω' 2,
        ∫ x in (Ω : Set E2), ‖TauCeti.W1p.gradient (pullΦ u) x‖ ^ 2 =
          NeumannSpectrum.weightedDirichletBilin Ω'
            (NeumannSpectrum.pullbackMatrix Φ Ψ)
            (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
              hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂) u u) ∧
      (∀ u v : TauCeti.W1p volume Ω' 2,
        TauCeti.PDE.neumannDirichletBilin Ω (pullΦ u) (pullΦ v) =
          NeumannSpectrum.weightedDirichletBilin Ω'
            (NeumannSpectrum.pullbackMatrix Φ Ψ)
            (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
              hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂) u v) ∧
      (∀ u v : TauCeti.W1p volume Ω' 2,
        TauCeti.PDE.neumannL2Bilin Ω (pullΦ u) (pullΦ v) =
          NeumannSpectrum.weightedL2Bilin Ω'
            (NeumannSpectrum.pullbackWeight Φ Ψ)
            (isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
              hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂) u v) ∧
      (∀ v₁ v₂ : Lp ℝ 2 (volume.restrict (Ω' : Set E2)),
        ⟪pullL2Φ v₁, pullL2Φ v₂⟫_ℝ =
          ∫ y in (Ω' : Set E2), (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * (v₁ y * v₂ y)) ∧
      (∀ (u : TauCeti.W1p volume Ω' 2) (v : Lp ℝ 2 (volume.restrict (Ω' : Set E2))),
        IsOpTAOmegaPair Ω' (NeumannSpectrum.pullbackMatrix Φ Ψ)
            (NeumannSpectrum.pullbackWeight Φ Ψ)
            (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
              hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂)
            (isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
              hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂) u v ↔
          ∀ ψ : TauCeti.W1p volume Ω 2,
            TauCeti.PDE.neumannDirichletBilin Ω (pullΦ u) ψ =
              ⟪pullL2Φ v, TauCeti.W1p.valueL ψ⟫_ℝ) ∧
      (∀ k : ℕ,
        TauCeti.PDE.neumannEigenvalue Ω k =
          NeumannSpectrum.weightedEigenvalue Ω'
            (NeumannSpectrum.pullbackMatrix Φ Ψ) (NeumannSpectrum.pullbackWeight Φ Ψ)
            (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
              hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂)
            (isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
              hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂) k) :=
  (exists_det_lower_bound_of_c1_diffeo hΦ hΨ hmapsΦ hleft hL₂).elim fun _ hc₀h ↦
    (exists_det_lower_bound_of_c1_diffeo hΨ hΦ hmapsΨ hright hL₁).elim fun _ hc'h ↦
      lemma4_trafo_core hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂ hc₀h.1 hc₀h.2 hc'h.1 hc'h.2
        (pullbackW1pEquiv hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂ hc₀h.1 hc₀h.2 hc'h.1 hc'h.2)
        (pullbackL2Equiv hΦ hΨ hmapsΦ hmapsΨ hleft hright hc₀h.1 hc₀h.2 hc'h.1 hc'h.2)
        (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Courant–Fischer min-max formula for `μ_k(Ω)` (`k : ℕ`, 0-indexed) on `H¹(Ω')` with pullback
matrix `A` and weight `f`. -/
theorem corollary5_rayleigh_k {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ L₂ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set E2), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set E2), ‖fderiv ℝ Ψ y‖ ≤ L₂) (k : ℕ) :
    TauCeti.PDE.neumannEigenvalue Ω k =
      LinearMap.BilinForm.courantFischer
        (NeumannSpectrum.weightedDirichletBilin Ω' (NeumannSpectrum.pullbackMatrix Φ Ψ)
          (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
            hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂))
        (NeumannSpectrum.weightedL2Bilin Ω' (NeumannSpectrum.pullbackWeight Φ Ψ)
          (isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
            hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂))
        ⊤ k := by
  obtain ⟨c₀, hc₀, hdet⟩ := exists_det_lower_bound_of_c1_diffeo hΦ hΨ hmapsΦ hleft hL₂
  rw [NeumannSpectrum.neumannEigenvalue_eq_weightedEigenvalue
    hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂ hc₀ hdet k,
    NeumannSpectrum.weightedEigenvalue_def]

/-- Variational upper bound for `μ₂(Ω)` (`= TauCeti.PDE.neumannEigenvalue Ω 1`) from any nonzero
test function `u ∈ H¹(Ω')` satisfying `∫_{Ω'} (1 / f) u = 0`. -/
theorem corollary5_rayleigh_mu2 {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ L₂ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set E2), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set E2), ‖fderiv ℝ Ψ y‖ ≤ L₂)
    (hne : 0 < volume (Ω' : Set E2)) (hfin : volume (Ω' : Set E2) < ⊤)
    {u : TauCeti.W1p volume Ω' 2} (hune : u ≠ 0)
    (hortho : ∫ y in (Ω' : Set E2),
      (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * TauCeti.W1p.value u y = 0) :
    mu2 Ω ≤
      NeumannSpectrum.weightedDirichletBilin Ω' (NeumannSpectrum.pullbackMatrix Φ Ψ)
          (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
            hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂) u u /
        NeumannSpectrum.weightedL2Bilin Ω' (NeumannSpectrum.pullbackWeight Φ Ψ)
          (isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
            hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂) u u := by
  obtain ⟨c₀, hc₀, hdet⟩ := exists_det_lower_bound_of_c1_diffeo hΦ hΨ hmapsΦ hleft hL₂
  rw [mu2_apply]
  exact NeumannSpectrum.neumannEigenvalue_one_le_pullback_rayleigh
    hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂ hc₀ hdet hne hfin hune hortho

private theorem exists_finrank_two_submodule {Ω' : Opens E2} (hne : (Ω' : Set E2).Nonempty) :
    ∃ W : Submodule ℝ (TauCeti.W1p volume Ω' 2), Module.Finite ℝ W ∧ Module.finrank ℝ W = 2 := by
  have hinf := TauCeti.W1p.not_finiteDimensional (mu := volume) (p := 2) hne
  obtain ⟨w₀, hw₀_val⟩ :=
    TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω') (p := 2) hne
  let u₀ : TauCeti.W1p volume Ω' 2 := (w₀ : TauCeti.W1p volume Ω' 2)
  have hu₀ : u₀ ≠ 0 := fun h0 ↦ hw₀_val (by
    dsimp only [u₀] at h0; rw [h0, ← W1p.valueL_apply, map_zero])
  have hne1 : ∃ u₁ : TauCeti.W1p volume Ω' 2, u₁ ∉ Submodule.span ℝ ({u₀} : Set _) := by
    by_contra hall; push Not at hall
    have hsurj :
        Function.Surjective (LinearMap.toSpanSingleton ℝ (TauCeti.W1p volume Ω' 2) u₀) :=
      fun x ↦ by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hall x)
        exact ⟨r, rfl⟩
    exact hinf (Module.Finite.of_surjective _ hsurj)
  obtain ⟨u₁, hu₁⟩ := hne1
  have hli : LinearIndependent ℝ ![u₀, u₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h1 : c 1 = 0 := by
      by_contra h1ne
      have heq : u₁ = (-(c 1)⁻¹ * c 0) • u₀ := by
        have hsum : c 0 • u₀ + c 1 • u₁ = 0 := by simpa [Fin.sum_univ_two] using hc
        calc u₁ = (c 1)⁻¹ • (c 1 • u₁) := (inv_smul_smul₀ h1ne u₁).symm
          _ = (c 1)⁻¹ • (-(c 0 • u₀)) := by rw [eq_neg_of_add_eq_zero_right hsum]
          _ = (-(c 1)⁻¹ * c 0) • u₀ := by rw [smul_neg, ← neg_smul, smul_smul]
      exact hu₁ (heq ▸ (Submodule.span ℝ ({u₀} : Set _)).smul_mem
        (-(c 1)⁻¹ * c 0) (Submodule.subset_span (Set.mem_singleton u₀)))
    have h0 : c 0 = 0 := by
      have hsum : c 0 • u₀ + c 1 • u₁ = 0 := by simpa [Fin.sum_univ_two] using hc
      rw [h1, zero_smul, add_zero] at hsum; exact (smul_eq_zero.mp hsum).resolve_right hu₀
    intro i; fin_cases i <;> assumption
  let W := Submodule.span ℝ (Set.range ![u₀, u₁])
  have hdim : Module.finrank ℝ W = 2 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨W, FiniteDimensional.of_finrank_pos (by omega : 0 < Module.finrank ℝ W), hdim⟩

private theorem exists_ortho_mem_of_finrank_two {Ω' : Opens E2} {f : E2 → ℝ}
    (hfin : volume (Ω' : Set E2) < ⊤) (hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω' f)
    {W : Submodule ℝ (TauCeti.W1p volume Ω' 2)} (hdim : Module.finrank ℝ W = 2) :
    ∃ u ∈ W, u ≠ 0 ∧ ∫ y in (Ω' : Set E2), (f y)⁻¹ * TauCeti.W1p.value u y = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω' : Set E2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  let φ : TauCeti.W1p volume Ω' 2 → ℝ :=
    fun u ↦ NeumannSpectrum.weightedL2Bilin Ω' f hf (TauCeti.W1p.const (1 : ℝ)) u
  obtain ⟨w₁, hw₁W, hw₁ne⟩ :=
    LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  have hspan_lt : Submodule.span ℝ ({w₁} : Set (TauCeti.W1p volume Ω' 2)) < W := by
    refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem w₁ W).mpr hw₁W) fun heq ↦ ?_
    have hfr : Module.finrank ℝ (Submodule.span ℝ ({w₁} : Set (TauCeti.W1p volume Ω' 2))) = 1 :=
      finrank_span_singleton hw₁ne
    rw [← heq, hfr] at hdim; omega
  obtain ⟨w₂, hw₂W, hw₂nmem⟩ := IsConcreteLE.exists_of_lt hspan_lt
  have hL0 : ∃ u ∈ W, u ≠ 0 ∧ φ u = 0 := by
    by_cases h1 : φ w₁ = 0
    · exact ⟨w₁, hw₁W, hw₁ne, h1⟩
    · refine ⟨φ w₂ • w₁ - φ w₁ • w₂,
        W.sub_mem (W.smul_mem _ hw₁W) (W.smul_mem _ hw₂W), fun h0 ↦ ?_, ?_⟩
      · have hw₂_eq : w₂ = ((φ w₁)⁻¹ * φ w₂) • w₁ := by
          calc w₂ = (φ w₁)⁻¹ • (φ w₁ • w₂) := (inv_smul_smul₀ h1 w₂).symm
            _ = ((φ w₁)⁻¹ * φ w₂) • w₁ := by rw [(sub_eq_zero.mp h0).symm, smul_smul]
        exact hw₂nmem (hw₂_eq ▸ (Submodule.span ℝ ({w₁} : Set _)).smul_mem
          ((φ w₁)⁻¹ * φ w₂) (Submodule.subset_span (Set.mem_singleton w₁)))
      · simp only [φ, map_sub, map_smul, smul_eq_mul]; ring
  obtain ⟨u, huW, hune, hφu⟩ := hL0
  refine ⟨u, huW, hune, ?_⟩
  change NeumannSpectrum.weightedL2Bilin Ω' f hf (TauCeti.W1p.const (1 : ℝ)) u = 0 at hφu
  rw [NeumannSpectrum.weightedL2Bilin_apply] at hφu; rw [← hφu]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (Ω' : Set E2)) (1 : ℝ)] with y hy
  rw [TauCeti.W1p.value_const, hy, Function.const_apply, one_mul]

private theorem courantFischer_one_eq_sInf {X : Type*} [AddCommGroup X] [Module ℝ X]
    (a b : LinearMap.BilinForm ℝ X) (hb_pos : b.IsPosDefOn ⊤) (P : X → Prop)
    (hlow : ∀ u : X, P u → a.courantFischer b ⊤ 1 ≤ a u u / b u u)
    (hex : ∀ W : Submodule ℝ X, Module.finrank ℝ W = 2 → ∃ u ∈ W, u ≠ 0 ∧ P u)
    (hex2 : ∃ W : Submodule ℝ X, Module.Finite ℝ W ∧ Module.finrank ℝ W = 2) :
    a.courantFischer b ⊤ 1 = sInf { r : ℝ | ∃ u : X, P u ∧ a u u / b u u = r } := by
  let S : Set ℝ := { r : ℝ | ∃ u : X, P u ∧ a u u / b u u = r }
  have hS_ne : S.Nonempty := by
    obtain ⟨_, _, hWdim⟩ := hex2; obtain ⟨u, _, _, hPu⟩ := hex _ hWdim; exact ⟨_, u, hPu, rfl⟩
  have hS_bdd : BddBelow S := ⟨a.courantFischer b ⊤ 1, by rintro r ⟨u, hPu, rfl⟩; exact hlow u hPu⟩
  refine le_antisymm (le_csInf hS_ne fun r ⟨u, hPu, hr⟩ ↦ hr ▸ hlow u hPu) ?_
  rw [LinearMap.BilinForm.courantFischer_def]; refine le_csInf ?_ ?_
  · obtain ⟨W, hWfin, hWdim⟩ := hex2
    exact ⟨a.subspaceRayleighSup b W, W, ⟨le_top, hWfin, hWdim⟩, rfl⟩
  · rintro r ⟨W, ⟨_, hWfin, hWdim⟩, rfl⟩
    obtain ⟨u, huW, hune, hPu⟩ := hex W hWdim
    have hbdd_W : BddAbove (a.subspaceRayleighSet b W) :=
      @LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite X _ _ a b W hWfin
        (fun x _ hx ↦ hb_pos x trivial hx)
    exact (csInf_le hS_bdd ⟨u, hPu, rfl⟩).trans (le_csSup hbdd_W ⟨u, ⟨huW, hune⟩, rfl⟩)

/-- Exact variational infimum characterization of `μ₂(Ω)` over nonzero `u ∈ H¹(Ω')` satisfying
`∫_{Ω'} (1 / f) u = 0`. -/
theorem corollary5_mu2_eq_sInf {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ L₂ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set E2), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set E2), ‖fderiv ℝ Ψ y‖ ≤ L₂)
    (hne : 0 < volume (Ω' : Set E2)) (hfin : volume (Ω' : Set E2) < ⊤) :
    mu2 Ω = sInf { r : ℝ | ∃ u : TauCeti.W1p volume Ω' 2, u ≠ 0 ∧
      (∫ y in (Ω' : Set E2), (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * TauCeti.W1p.value u y = 0) ∧
      NeumannSpectrum.weightedDirichletBilin Ω' (NeumannSpectrum.pullbackMatrix Φ Ψ)
          (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
            hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂) u u /
        NeumannSpectrum.weightedL2Bilin Ω' (NeumannSpectrum.pullbackWeight Φ Ψ)
          (isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
            hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂) u u = r } := by
  obtain ⟨c₀, hc₀, hdet⟩ := exists_det_lower_bound_of_c1_diffeo hΦ hΨ hmapsΦ hleft hL₂
  have hΩ'_ne : (Ω' : Set E2).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hne
  have hA := isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
    hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂
  have hf := isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
    hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂
  let a := NeumannSpectrum.weightedDirichletBilin Ω' (NeumannSpectrum.pullbackMatrix Φ Ψ) hA
  let b := NeumannSpectrum.weightedL2Bilin Ω' (NeumannSpectrum.pullbackWeight Φ Ψ) hf
  have hlow : ∀ u : TauCeti.W1p volume Ω' 2,
      (u ≠ 0 ∧ ∫ y in (Ω' : Set E2),
        (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * TauCeti.W1p.value u y = 0) →
      a.courantFischer b ⊤ 1 ≤ a u u / b u u := by
    rintro u ⟨hune, hortho⟩
    have h1 := NeumannSpectrum.weightedEigenvalue_one_le_rayleigh hA hf hne hfin hune hortho
    rwa [NeumannSpectrum.weightedEigenvalue_def] at h1
  calc mu2 Ω = TauCeti.PDE.neumannEigenvalue Ω 1 := mu2_apply Ω
    _ = NeumannSpectrum.weightedEigenvalue Ω'
          (NeumannSpectrum.pullbackMatrix Φ Ψ) (NeumannSpectrum.pullbackWeight Φ Ψ) hA hf 1 :=
        NeumannSpectrum.neumannEigenvalue_eq_weightedEigenvalue
          hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂ hc₀ hdet 1
    _ = a.courantFischer b ⊤ 1 := NeumannSpectrum.weightedEigenvalue_def _ _ _ hA hf 1
    _ = sInf { r : ℝ | ∃ u : TauCeti.W1p volume Ω' 2,
          (u ≠ 0 ∧ ∫ y in (Ω' : Set E2),
            (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * TauCeti.W1p.value u y = 0) ∧
          a u u / b u u = r } :=
        courantFischer_one_eq_sInf a b (NeumannSpectrum.weightedL2Bilin_isPosDefOn_top hf)
          (fun u ↦ u ≠ 0 ∧ ∫ y in (Ω' : Set E2),
            (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * TauCeti.W1p.value u y = 0)
          hlow (fun _ hdim ↦ by
            obtain ⟨u, huW, hune, hortho⟩ := exists_ortho_mem_of_finrank_two hfin hf hdim
            exact ⟨u, huW, hune, hune, hortho⟩)
          (exists_finrank_two_submodule hΩ'_ne)
    _ = _ := by dsimp only [a, b]; simp only [and_assoc]

private theorem pull_rayleigh_eq_of_eig {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ L₂ c₀ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set E2), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set E2), ‖fderiv ℝ Ψ y‖ ≤ L₂)
    (hc₀ : 0 < c₀) (hdet : ∀ x ∈ (Ω : Set E2), c₀ ≤ |(fderiv ℝ Φ x).det|)
    [IsFiniteMeasure (volume.restrict (Ω : Set E2))] (hfin : volume (Ω' : Set E2) < ⊤)
    (hA : NeumannSpectrum.IsUniformlyEllipticMatrix Ω' (NeumannSpectrum.pullbackMatrix Φ Ψ))
    (hf : NeumannSpectrum.IsUniformlyBoundedPosWeight Ω' (NeumannSpectrum.pullbackWeight Φ Ψ))
    (pullΦCLM : TauCeti.W1p volume Ω' 2 →L[ℝ] TauCeti.W1p volume Ω 2)
    (pullΨCLM : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω' 2)
    (hpullΦ : ∀ u : TauCeti.W1p volume Ω' 2,
      pullΦCLM u = TauCeti.W1p.compL (mu := volume) Φ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (hΦ.differentiableOn one_ne_zero) hleft.injOn hmapsΦ hL₁ hc₀ hdet u)
    (hpullΦΨ : ∀ w : TauCeti.W1p volume Ω 2, pullΦCLM (pullΨCLM w) = w)
    {μ1 : ℝ} (hmu2_eq : mu2 Ω = μ1)
    (w : TauCeti.W1p volume Ω 2) (hw_ne : w ≠ 0)
    (hw_ortho : TauCeti.PDE.neumannL2Bilin Ω (TauCeti.W1p.const 1) w = 0)
    (hw_eig : TauCeti.PDE.neumannDirichletBilin Ω w w =
      μ1 * TauCeti.PDE.neumannL2Bilin Ω w w) :
    pullΨCLM w ≠ 0 ∧
      (∫ y in (Ω' : Set E2),
        (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * TauCeti.W1p.value (pullΨCLM w) y = 0) ∧
      NeumannSpectrum.weightedDirichletBilin Ω' (NeumannSpectrum.pullbackMatrix Φ Ψ) hA
          (pullΨCLM w) (pullΨCLM w) /
        NeumannSpectrum.weightedL2Bilin Ω' (NeumannSpectrum.pullbackWeight Φ Ψ) hf
          (pullΨCLM w) (pullΨCLM w) = mu2 Ω := by
  have hu_ne : pullΨCLM w ≠ 0 := fun h0 ↦ hw_ne (by
    have := congrArg pullΦCLM h0
    rw [hpullΦΨ w, map_zero] at this; exact this)
  have h2 : TauCeti.W1p.compL (mu := volume) Φ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (hΦ.differentiableOn one_ne_zero) hleft.injOn hmapsΦ hL₁ hc₀ hdet (pullΨCLM w) = w :=
    (hpullΦ (pullΨCLM w)).symm.trans (hpullΦΨ w)
  have hortho' : ∫ y in (Ω' : Set E2),
      (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * TauCeti.W1p.value (pullΨCLM w) y = 0 := by
    have : IsFiniteMeasure (volume.restrict (Ω' : Set E2)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    have hL2 := NeumannSpectrum.neumannL2Bilin_compL_eq
      hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hc₀ hdet (TauCeti.W1p.const 1) (pullΨCLM w)
    have h1 := w1p_compL_const hΦ hmapsΦ hleft hL₁ hc₀ hdet 1 (TauCeti.W1p.const (Omega := Ω') 1)
      (by
        rw [TauCeti.W1p.value_const (Omega := Ω')]
        exact (Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (Ω' : Set E2)) (1 : ℝ)).eventually)
    have hL2' :=
      ((congrArg₂ (fun x y ↦ TauCeti.PDE.neumannL2Bilin Ω x y) h1 h2).trans hw_ortho).symm.trans hL2
    have hwt : NeumannSpectrum.weightedL2Bilin Ω' (NeumannSpectrum.pullbackWeight Φ Ψ)
          (NeumannSpectrum.isUniformlyBoundedPosWeight_pullbackWeight hΦ hΨ hmapsΨ hL₁ hc₀ hdet)
          (TauCeti.W1p.const 1) (pullΨCLM w) =
        ∫ y in (Ω' : Set E2),
          (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * TauCeti.W1p.value (pullΨCLM w) y := by
      refine (NeumannSpectrum.weightedL2Bilin_apply Ω' (NeumannSpectrum.pullbackWeight Φ Ψ) _
        (TauCeti.W1p.const 1) (pullΨCLM w)).trans (integral_congr_ae ?_)
      filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (Ω' : Set E2)) (1 : ℝ)] with
        y hy
      rw [TauCeti.W1p.value_const (Omega := Ω'), hy, Function.const_apply, one_mul]
    exact hwt.symm.trans hL2'.symm
  refine ⟨hu_ne, hortho', ?_⟩
  have hD := NeumannSpectrum.neumannDirichletBilin_compL_eq
    hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂ hc₀ hdet (pullΨCLM w) (pullΨCLM w)
  have hL := NeumannSpectrum.neumannL2Bilin_compL_eq
    hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hc₀ hdet (pullΨCLM w) (pullΨCLM w)
  have hDw : TauCeti.PDE.neumannDirichletBilin Ω w w =
      NeumannSpectrum.weightedDirichletBilin Ω' (NeumannSpectrum.pullbackMatrix Φ Ψ) hA
        (pullΨCLM w) (pullΨCLM w) :=
    (congrArg₂ (fun x y ↦ TauCeti.PDE.neumannDirichletBilin Ω x y) h2 h2).symm.trans hD
  have hLw : TauCeti.PDE.neumannL2Bilin Ω w w =
      NeumannSpectrum.weightedL2Bilin Ω' (NeumannSpectrum.pullbackWeight Φ Ψ) hf
        (pullΨCLM w) (pullΨCLM w) :=
    (congrArg₂ (fun x y ↦ TauCeti.PDE.neumannL2Bilin Ω x y) h2 h2).symm.trans hL
  have hb_pos : 0 <
      NeumannSpectrum.weightedL2Bilin Ω' (NeumannSpectrum.pullbackWeight Φ Ψ) hf
        (pullΨCLM w) (pullΨCLM w) :=
    NeumannSpectrum.weightedL2Bilin_isPosDefOn_top hf (pullΨCLM w) trivial hu_ne
  have hnum : NeumannSpectrum.weightedDirichletBilin Ω' (NeumannSpectrum.pullbackMatrix Φ Ψ) hA
        (pullΨCLM w) (pullΨCLM w) = μ1 * TauCeti.PDE.neumannL2Bilin Ω w w :=
    hDw.symm.trans hw_eig
  have hden_pos : 0 < TauCeti.PDE.neumannL2Bilin Ω w w := lt_of_lt_of_eq hb_pos hLw.symm
  exact ((congrArg₂ (· / ·) hnum hLw.symm).trans
    (mul_div_cancel_right₀ μ1 hden_pos.ne')).trans hmu2_eq.symm

private theorem combo_ne_zero_of_orthonormal {Ω : Opens E2}
    {H : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E2)))}
    {w₀ w₁ : TauCeti.W1p volume Ω 2} (hval0 : TauCeti.W1p.value w₀ = H 0)
    (hval1 : TauCeti.W1p.value w₁ = H 1) (α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    α • w₀ - β • w₁ ≠ 0 := fun h0 ↦ hβ <| by
  have hv : TauCeti.W1p.value (α • w₀ - β • w₁) = 0 :=
    (TauCeti.W1p.valueL_apply _).symm.trans ((congrArg TauCeti.W1p.valueL h0).trans (map_zero _))
  have hin := congrArg (fun z : Lp ℝ 2 (volume.restrict (Ω : Set E2)) ↦ ⟪H 1, z⟫_ℝ) hv
  have hvw : TauCeti.W1p.value (α • w₀ - β • w₁) = α • H 0 - β • H 1 := by
    rw [← TauCeti.W1p.valueL_apply, map_sub, map_smul, map_smul,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, hval0, hval1]
  rw [hvw, inner_sub_right, inner_smul_right, inner_smul_right,
    H.orthonormal.2 Nat.one_ne_zero, real_inner_self_eq_norm_sq,
    H.orthonormal.1 1, inner_zero_right] at hin
  linarith

private theorem gradient_sub_smul {Ω : Opens E2} {u v : TauCeti.W1p volume Ω 2}
    (hu : TauCeti.W1p.gradient u = 0) (hv : TauCeti.W1p.gradient v = 0) (α β : ℝ) :
    TauCeti.W1p.gradient (α • u - β • v) = 0 := by
  have heq : TauCeti.W1p.gradient (α • u - β • v) =
      α • TauCeti.W1p.gradient u - β • TauCeti.W1p.gradient v := by
    simp only [← TauCeti.W1p.gradientL_apply, map_sub, map_smul]
  rw [heq, hu, hv, smul_zero, smul_zero, sub_self]

private theorem exists_eigenmode_ortho_const_zero {Ω : Opens E2}
    {H : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E2)))}
    {μ1 : ℝ} (hμ1 : μ1 = 0) {c w₀ w₁ : TauCeti.W1p volume Ω 2}
    (hval0 : TauCeti.W1p.value w₀ = H 0) (hval1 : TauCeti.W1p.value w₁ = H 1)
    (hg0 : TauCeti.W1p.gradient w₀ = 0) (hg1 : TauCeti.W1p.gradient w₁ = 0)
    (hβ : TauCeti.PDE.neumannL2Bilin Ω c w₀ ≠ 0) :
    ∃ w : TauCeti.W1p volume Ω 2, w ≠ 0 ∧ TauCeti.PDE.neumannL2Bilin Ω c w = 0 ∧
      TauCeti.PDE.neumannDirichletBilin Ω w w = μ1 * TauCeti.PDE.neumannL2Bilin Ω w w := by
  let α := TauCeti.PDE.neumannL2Bilin Ω c w₁
  let β := TauCeti.PDE.neumannL2Bilin Ω c w₀
  let w := α • w₀ - β • w₁
  have hne : w ≠ 0 := combo_ne_zero_of_orthonormal hval0 hval1 α hβ
  have hortho : TauCeti.PDE.neumannL2Bilin Ω c w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul]; dsimp only [α, β]; ring
  have hD : TauCeti.PDE.neumannDirichletBilin Ω w w = 0 := by
    rw [TauCeti.PDE.neumannDirichletBilin_self, gradient_sub_smul hg0 hg1 α β,
      norm_zero, sq, zero_mul]
  exact ⟨w, hne, hortho, hD.trans (mul_eq_zero_of_left hμ1 _).symm⟩

private theorem exists_eigenmode_ortho_const {Ω : Opens E2}
    [IsFiniteMeasure (volume.restrict (Ω : Set E2))]
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E2)))) (μ : ℕ → ℝ)
    (eigvec : ℕ → TauCeti.W1p volume Ω 2) (hnn : ∀ k : ℕ, 0 ≤ μ k) (hmono : Monotone μ)
    (hval : ∀ k : ℕ, TauCeti.W1p.value (eigvec k) = basis k)
    (heig : ∀ (k : ℕ) (v : TauCeti.W1p volume Ω 2),
      TauCeti.PDE.neumannDirichletBilin Ω (eigvec k) v =
        μ k * TauCeti.PDE.neumannL2Bilin Ω (eigvec k) v) :
    ∃ w : TauCeti.W1p volume Ω 2, w ≠ 0 ∧
      TauCeti.PDE.neumannL2Bilin Ω (TauCeti.W1p.const 1) w = 0 ∧
      TauCeti.PDE.neumannDirichletBilin Ω w w = μ 1 * TauCeti.PDE.neumannL2Bilin Ω w w := by
  have heig_ne : ∀ j : ℕ, eigvec j ≠ 0 := fun j h0 ↦ by
    have hnorm := basis.orthonormal.1 j
    have hv0 : TauCeti.W1p.value (eigvec j) = 0 :=
      (TauCeti.W1p.valueL_apply _).symm.trans ((congrArg TauCeti.W1p.valueL h0).trans (map_zero _))
    rw [← hval j, hv0, norm_zero] at hnorm; norm_num at hnorm
  by_cases hμ1 : μ 1 = 0
  · have hμ0 : μ 0 = 0 := le_antisymm (hμ1 ▸ hmono (by omega)) (hnn 0)
    have hgrad_zero (k : ℕ) (hk : μ k = 0) : TauCeti.W1p.gradient (eigvec k) = 0 := by
      have h0 : ‖TauCeti.W1p.gradient (eigvec k)‖ ^ 2 = 0 := by
        rw [← TauCeti.PDE.neumannDirichletBilin_self, heig k (eigvec k), hk, zero_mul]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hg0 := hgrad_zero 0 hμ0
    have hg1 := hgrad_zero 1 hμ1
    by_cases hβ : TauCeti.PDE.neumannL2Bilin Ω (TauCeti.W1p.const 1) (eigvec 0) = 0
    · exact ⟨eigvec 0, heig_ne 0, hβ, by
        rw [TauCeti.PDE.neumannDirichletBilin_self, hg0, norm_zero, sq, zero_mul, hμ1, zero_mul]⟩
    · exact exists_eigenmode_ortho_const_zero hμ1 (hval 0) (hval 1) hg0 hg1 hβ
  · have hw_const : TauCeti.PDE.neumannDirichletBilin Ω (eigvec 1) (TauCeti.W1p.const 1) = 0 := by
      rw [TauCeti.PDE.neumannDirichletBilin_apply, TauCeti.W1p.gradient_const, inner_zero_right]
    have hmul0 : μ 1 * TauCeti.PDE.neumannL2Bilin Ω (eigvec 1) (TauCeti.W1p.const 1) = 0 :=
      (heig 1 (TauCeti.W1p.const 1)).symm.trans hw_const
    have hw_ortho : TauCeti.PDE.neumannL2Bilin Ω (TauCeti.W1p.const 1) (eigvec 1) = 0 :=
      ((TauCeti.PDE.neumannL2Bilin_symm Ω).eq _ _).trans ((mul_eq_zero.mp hmul0).resolve_left hμ1)
    exact ⟨eigvec 1, heig_ne 1, hw_ortho, heig 1 (eigvec 1)⟩

private theorem corollary5_mu2_attained_core {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ L₂ c₀ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set E2), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set E2), ‖fderiv ℝ Ψ y‖ ≤ L₂)
    (hc₀ : 0 < c₀) (hdet : ∀ x ∈ (Ω : Set E2), c₀ ≤ |(fderiv ℝ Φ x).det|)
    (hne : 0 < volume (Ω' : Set E2)) (hfin : volume (Ω' : Set E2) < ⊤)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (pullΦCLM : TauCeti.W1p volume Ω' 2 →L[ℝ] TauCeti.W1p volume Ω 2)
    (pullΨCLM : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω' 2)
    (hpullΦ : ∀ u : TauCeti.W1p volume Ω' 2,
      pullΦCLM u = TauCeti.W1p.compL (mu := volume) Φ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (hΦ.differentiableOn one_ne_zero) hleft.injOn hmapsΦ hL₁ hc₀ hdet u)
    (hpullΦΨ : ∀ w : TauCeti.W1p volume Ω 2, pullΦCLM (pullΨCLM w) = w) :
    ∃ u : TauCeti.W1p volume Ω' 2, u ≠ 0 ∧
      (∫ y in (Ω' : Set E2),
        (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * TauCeti.W1p.value u y = 0) ∧
      NeumannSpectrum.weightedDirichletBilin Ω' (NeumannSpectrum.pullbackMatrix Φ Ψ)
          (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
            hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂) u u /
        NeumannSpectrum.weightedL2Bilin Ω' (NeumannSpectrum.pullbackWeight Φ Ψ)
          (isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
            hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂) u u = mu2 Ω := by
  have hΩ'_ne : (Ω' : Set E2).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hne
  have hΩ_ne : (Ω : Set E2).Nonempty := (hΩ'_ne.image Ψ).mono hmapsΨ.image_subset
  have hΩ_fin : volume (Ω : Set E2) < ⊤ := by
    have hle := (map_restrict_le_and_ac hΦ hleft.injOn hmapsΦ hc₀ hdet).1
    have hΦ_meas : AEMeasurable Φ (volume.restrict (Ω : Set E2)) :=
      hΦ.continuousOn.aemeasurable Ω.isOpen.measurableSet
    have hu := hle Set.univ
    rw [Measure.map_apply_of_aemeasurable hΦ_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at hu
    exact hu.trans_lt (ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hc₀)) hfin)
  have : IsFiniteMeasure (volume.restrict (Ω : Set E2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_fin⟩
  refine (TauCeti.PDE.exists_neumann_hilbertBasis (n := 2) (by omega) hΩ_ne hK).elim
    fun basis hb ↦ hb.elim fun μ hμb ↦ hμb.elim fun eigvec hspec ↦ ?_
  have hA := isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
    hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂
  have hf := isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
    hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂
  have hmu2_eq : mu2 Ω = μ 1 := by rw [mu2_apply, ← hspec.2.2.2.2.2 1]
  obtain ⟨w, hw_ne, hw_ortho, hw_eig⟩ := exists_eigenmode_ortho_const basis μ eigvec
    hspec.1 hspec.2.1 hspec.2.2.2.1 hspec.2.2.2.2.1
  exact ⟨pullΨCLM w, pull_rayleigh_eq_of_eig hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂
    hc₀ hdet hfin hA hf pullΦCLM pullΨCLM hpullΦ hpullΦΨ hmu2_eq w hw_ne hw_ortho hw_eig⟩

/-- Attainment of the variational minimum `μ₂(Ω)` on `H¹(Ω')` whenever `W^{1,2}(Ω) ↪ L²(Ω)` is
compact (in particular on bounded Lipschitz or convex domains): there exists a nonzero `u ∈ H¹(Ω')`
with `∫_{Ω'} (1 / f) u = 0` whose Rayleigh quotient equals `μ₂(Ω)`. -/
theorem corollary5_mu2_attained {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ L₂ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set E2), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set E2), ‖fderiv ℝ Ψ y‖ ≤ L₂)
    (hne : 0 < volume (Ω' : Set E2)) (hfin : volume (Ω' : Set E2) < ⊤)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))) :
    ∃ u : TauCeti.W1p volume Ω' 2, u ≠ 0 ∧
      (∫ y in (Ω' : Set E2),
        (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * TauCeti.W1p.value u y = 0) ∧
      NeumannSpectrum.weightedDirichletBilin Ω' (NeumannSpectrum.pullbackMatrix Φ Ψ)
          (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
            hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂) u u /
        NeumannSpectrum.weightedL2Bilin Ω' (NeumannSpectrum.pullbackWeight Φ Ψ)
          (isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
            hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂) u u = mu2 Ω :=
  (exists_det_lower_bound_of_c1_diffeo hΦ hΨ hmapsΦ hleft hL₂).elim fun _ hc₀h ↦
    (exists_det_lower_bound_of_c1_diffeo hΨ hΦ hmapsΨ hright hL₁).elim fun _ hc'h ↦
      corollary5_mu2_attained_core hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂ hc₀h.1 hc₀h.2
        hne hfin hK
        (TauCeti.W1p.compL (mu := volume) Φ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          (hΦ.differentiableOn one_ne_zero) hleft.injOn hmapsΦ hL₁ hc₀h.1 hc₀h.2)
        (TauCeti.W1p.compL (mu := volume) Ψ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          (hΨ.differentiableOn one_ne_zero) hright.injOn hmapsΨ hL₂ hc'h.1 hc'h.2)
        (fun _ ↦ rfl)
        (fun w ↦ TauCeti.W1p.compL_compL_of_leftInvOn (mu := volume) Φ
          (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hΦ.differentiableOn one_ne_zero)
          hleft.injOn hmapsΦ hL₁ hc₀h.1 hc₀h.2
          (hΨ.differentiableOn one_ne_zero) hright.injOn hmapsΨ hL₂ hc'h.1 hc'h.2 hleft w)

/-- Minimizer characterization for `μ₂(Ω)`: a nonzero `u ∈ H¹(Ω')` orthogonal to constants in
`L²_{1/f}(Ω')` attains the Rayleigh quotient `μ₂(Ω)` if and only if `u` lies in the generalized
eigenspace `weightedGenEigenspace Ω' A f hA hf (mu2 Ω)`. -/
theorem corollary5_minimizer_iff {Ω Ω' : Opens E2} {Φ Ψ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ L₂ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set E2), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set E2), ‖fderiv ℝ Ψ y‖ ≤ L₂)
    (hne : 0 < volume (Ω' : Set E2)) (hfin : volume (Ω' : Set E2) < ⊤)
    {u : TauCeti.W1p volume Ω' 2} (hune : u ≠ 0)
    (hortho : ∫ y in (Ω' : Set E2),
      (NeumannSpectrum.pullbackWeight Φ Ψ y)⁻¹ * TauCeti.W1p.value u y = 0) :
    (NeumannSpectrum.weightedDirichletBilin Ω' (NeumannSpectrum.pullbackMatrix Φ Ψ)
          (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
            hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂) u u /
        NeumannSpectrum.weightedL2Bilin Ω' (NeumannSpectrum.pullbackWeight Φ Ψ)
          (isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
            hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂) u u = mu2 Ω) ↔
      u ∈ NeumannSpectrum.weightedGenEigenspace Ω'
        (NeumannSpectrum.pullbackMatrix Φ Ψ) (NeumannSpectrum.pullbackWeight Φ Ψ)
        (isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
          hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂)
        (isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
          hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂) (mu2 Ω) := by
  obtain ⟨c₀, hc₀, hdet⟩ := exists_det_lower_bound_of_c1_diffeo hΦ hΨ hmapsΦ hleft hL₂
  have hA := isUniformlyEllipticMatrix_pullbackMatrix_of_bounds
    hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂
  have hf := isUniformlyBoundedPosWeight_pullbackWeight_of_bounds
    hΦ hΨ hmapsΦ hmapsΨ hleft hL₁ hL₂
  have hmu2 : mu2 Ω = NeumannSpectrum.weightedEigenvalue Ω'
      (NeumannSpectrum.pullbackMatrix Φ Ψ) (NeumannSpectrum.pullbackWeight Φ Ψ) hA hf 1 := by
    rw [mu2_apply]
    exact NeumannSpectrum.neumannEigenvalue_eq_weightedEigenvalue
      hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂ hc₀ hdet 1
  rw [hmu2]
  refine ⟨fun heq ↦ NeumannSpectrum.mem_weightedGenEigenspace_of_rayleigh_eq_one
      hA hf hne hfin hune hortho heq, fun hu_eig ↦ ?_⟩
  have heq_form := ((NeumannSpectrum.mem_weightedGenEigenspace_iff Ω'
    (NeumannSpectrum.pullbackMatrix Φ Ψ) (NeumannSpectrum.pullbackWeight Φ Ψ)
    hA hf _ u).mp hu_eig) u
  have hb_pos : 0 <
      NeumannSpectrum.weightedL2Bilin Ω' (NeumannSpectrum.pullbackWeight Φ Ψ) hf u u :=
    NeumannSpectrum.weightedL2Bilin_isPosDefOn_top hf u trivial hune
  rw [heq_form, mul_div_cancel_right₀ _ hb_pos.ne']

end PullbackAndRayleigh

end Papers.arxiv_2305_11799

end
