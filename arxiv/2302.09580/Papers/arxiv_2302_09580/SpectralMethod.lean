module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, "Non-Separable
   Covariance Kernels for Spatiotemporal Gaussian Processes Based on a Hybrid Spectral Method
   and the Harmonic Oscillator", arXiv:2302.09580, https://arxiv.org/abs/2302.09580, DOI:
   https://doi.org/10.1109/tit.2023.3321215. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09580.Defs
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Spatiotemporal Covariance Kernels, Bochner's Theorem, and the Hybrid Spectral Method

Spatiotemporal covariance-kernel, Fourier-analytic, and generative-ODE foundations together with
harmonic-oscillator dispersion scaling relations, proved under standard Lean axioms.

## Source correspondence

* `IEEE-IT-22-0886-Final_Eprint.tex` (`arXiv:2302.09580`):
  Sections II.B–C (`L220–281`), IV (`L441–510`), and V.A (`L530–584`).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2302_09580

open ComplexConjugate Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped FourierTransform InnerProductSpace Matrix Real SchwartzMap

/-! ### 1. Covariance Kernels, Gram Matrices, Gaussian Processes, and Stationary Bridges -/

/-- A symmetric real kernel `C` has positive-semidefinite `kernelGramMatrix C x` iff all real
quadratic forms on `x` are non-negative. -/
theorem posSemidef_kernelGramMatrix_iff {X : Type*} {n : ℕ} {C : X → X → ℝ}
    (hsymm : ∀ x₁ x₂, C x₁ x₂ = C x₂ x₁) (x : Fin n → X) :
    (kernelGramMatrix C x).PosSemidef ↔
      ∀ v : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * C (x i) (x j) * v j := by
  have hH := Matrix.IsHermitian.ext (A := kernelGramMatrix C x) fun i j ↦ by
    simp [kernelGramMatrix_apply, hsymm]
  have hq (v : Fin n → ℝ) : star v ⬝ᵥ (kernelGramMatrix C x *ᵥ v) =
      ∑ i : Fin n, ∑ j : Fin n, v i * C (x i) (x j) * v j := by
    simp only [dotProduct, Matrix.mulVec, kernelGramMatrix_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨fun h v ↦ hq v ▸ h.dotProduct_mulVec_nonneg v,
    fun h ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ (hq v).symm ▸ h v⟩

/-- For symmetric `C`, `IsNonnegDefinite C` iff every `kernelGramMatrix C x` is positive
semidefinite. -/
theorem isNonnegDefinite_iff_forall_posSemidef_kernelGramMatrix {X : Type*} {C : X → X → ℝ}
    (hsymm : ∀ x₁ x₂, C x₁ x₂ = C x₂ x₁) :
    IsNonnegDefinite C ↔ ∀ (n : ℕ) (x : Fin n → X), (kernelGramMatrix C x).PosSemidef :=
  isNonnegDefinite_iff.trans
    (forall₂_congr fun _ x ↦ (posSemidef_kernelGramMatrix_iff hsymm x).symm)

private lemma isNonnegDefinite_iff_posSemidef {X : Type*} {C : X → X → ℝ}
    (hsymm : ∀ x₁ x₂, C x₁ x₂ = C x₂ x₁) : IsNonnegDefinite C ↔ Matrix.PosSemidef C := by
  rw [isNonnegDefinite_iff, TauCeti.posSemidef_iff_finite_sum.{_, _, 0}]
  refine ⟨fun h ↦ ⟨fun a b ↦ by simpa using hsymm a b, fun {ι} _ v x ↦ ?_⟩,
    fun ⟨_, h⟩ _ x v ↦ by simpa only [star_trivial] using h x v⟩
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← e.sum_comp]; simp_rw [← e.sum_comp, star_trivial]
  exact h (Fintype.card ι) (v ∘ e) (x ∘ e)

private lemma isCovarianceKernel_iff_posSemidef {X : Type*} {K : X → X → ℝ} :
    ProbabilityTheory.IsCovarianceKernel K ↔ Matrix.PosSemidef K := by
  refine ⟨fun h ↦ (isNonnegDefinite_iff_posSemidef h.symm).mp
    (isNonnegDefinite_iff.mpr fun n x v ↦ ?_), fun h I ↦ h.submatrix Subtype.val⟩
  classical
  let f : Fin n → Finset.univ.image x := fun k ↦
    ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩
  simpa only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Matrix.of_apply, Pi.star_apply,
    star_trivial, Finset.mul_sum, f, mul_assoc] using
    ((h (Finset.univ.image x)).submatrix f).dotProduct_mulVec_nonneg v

/-- For symmetric `C`, `IsNonnegDefinite C` iff `ProbabilityTheory.IsCovarianceKernel C`. -/
theorem isNonnegDefinite_iff_isCovarianceKernel {X : Type*} {C : X → X → ℝ}
    (hsymm : ∀ x₁ x₂, C x₁ x₂ = C x₂ x₁) :
    IsNonnegDefinite C ↔ ProbabilityTheory.IsCovarianceKernel C :=
  (isNonnegDefinite_iff_posSemidef hsymm).trans isCovarianceKernel_iff_posSemidef.symm

/-- For symmetric `C`, `IsPosDefinite C` is equivalent to `Matrix.IsStrictlyPosDef C`. -/
theorem isPosDefinite_iff_isStrictlyPosDef {X : Type*} {C : X → X → ℝ}
    (hsymm : ∀ x₁ x₂, C x₁ x₂ = C x₂ x₁) : IsPosDefinite C ↔ Matrix.IsStrictlyPosDef C := by
  rw [isPosDefinite_iff, Matrix.isStrictlyPosDef_iff_sum_pos]
  simp only [RCLike.conj_to_real]; exact ⟨fun h ↦ ⟨hsymm, h⟩, fun h ↦ h.2⟩

/-- Every symmetric strictly positive-definite real kernel is non-negative definite. -/
theorem IsPosDefinite.isNonnegDefinite {X : Type*} {C : X → X → ℝ}
    (hsymm : ∀ x₁ x₂, C x₁ x₂ = C x₂ x₁) (hC : IsPosDefinite C) : IsNonnegDefinite C :=
  (isNonnegDefinite_iff_posSemidef hsymm).mpr
    ((isPosDefinite_iff_isStrictlyPosDef hsymm).mp hC).posSemidef

/-- Canonical realization of a spatiotemporal Gaussian process with mean `m` and symmetric
non-negative definite covariance kernel `K`. -/
theorem spatiotemporalGaussianProcess_realization (d : ℕ) (m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    {K : (EuclideanSpace ℝ (Fin d) × ℝ) → (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}
    (hsymm : ∀ x₁ x₂, K x₁ x₂ = K x₂ x₁) (hK : IsNonnegDefinite K) :
    let hcov := (isNonnegDefinite_iff_isCovarianceKernel hsymm).mp hK
    let P := ProbabilityTheory.gaussianProcessLaw m K hcov
    IsGaussianProcess (fun x (ω : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) ↦ ω x) P ∧
      (∀ x, ∫ ω, ω x ∂P = m x) ∧ (∀ x₁ x₂, cov[fun ω ↦ ω x₁, fun ω ↦ ω x₂; P] = K x₁ x₂) := by
  dsimp only; set hcov := (isNonnegDefinite_iff_isCovarianceKernel hsymm).mp hK
  exact ⟨ProbabilityTheory.isGaussianProcess_eval_gaussianProcessLaw m K hcov,
    ProbabilityTheory.integral_eval_gaussianProcessLaw m K hcov,
    ProbabilityTheory.covariance_eval_gaussianProcessLaw m K hcov⟩

/-- Symmetry of `spatiotemporalLagKernel d C` for an even space-time lag function `C`. -/
theorem spatiotemporalLagKernel_symm {d : ℕ} {C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (heven : ∀ r τ, C (-r) (-τ) = C r τ) (x₁ x₂ : EuclideanSpace ℝ (Fin d) × ℝ) :
    spatiotemporalLagKernel d C x₁ x₂ = spatiotemporalLagKernel d C x₂ x₁ := by
  rw [spatiotemporalLagKernel_apply, spatiotemporalLagKernel_apply,
    ← heven (x₂.1 - x₁.1) (x₂.2 - x₁.2), neg_sub, neg_sub]

/-- Canonical realization of a weakly stationary spatiotemporal Gaussian random field with
constant mean `m₀` and space-time lag covariance `C(s₁ - s₂, t₁ - t₂)`. -/
theorem stationarySpatiotemporalGaussianProcess_realization (d : ℕ) (m₀ : ℝ)
    {C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (heven : ∀ r τ, C (-r) (-τ) = C r τ)
    (hC : IsNonnegDefinite (spatiotemporalLagKernel d C)) :
    let hcov := (isNonnegDefinite_iff_isCovarianceKernel (spatiotemporalLagKernel_symm heven)).mp hC
    let P := ProbabilityTheory.gaussianProcessLaw (fun _ ↦ m₀) (spatiotemporalLagKernel d C) hcov
    IsGaussianProcess (fun x (ω : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) ↦ ω x) P ∧
      (∀ x, ∫ ω, ω x ∂P = m₀) ∧
      (∀ x₁ x₂, cov[fun ω ↦ ω x₁, fun ω ↦ ω x₂; P] = C (x₁.1 - x₂.1) (x₁.2 - x₂.2)) := by
  simpa only [spatiotemporalLagKernel_apply] using
    spatiotemporalGaussianProcess_realization d (fun _ ↦ m₀) (spatiotemporalLagKernel_symm heven) hC

/-- Empirical covariance of any square-integrable spatiotemporal random field on a finite measure
space is symmetric and non-negative definite. -/
theorem covariance_spatiotemporal_symm_and_isNonnegDefinite (d : ℕ) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsFiniteMeasure P]
    {Z : EuclideanSpace ℝ (Fin d) × ℝ → Ω → ℝ} (hZ : ∀ x, MemLp (Z x) 2 P) :
    (∀ x₁ x₂, cov[Z x₁, Z x₂; P] = cov[Z x₂, Z x₁; P]) ∧
      IsNonnegDefinite (fun x₁ x₂ ↦ cov[Z x₁, Z x₂; P]) := by
  have hcov := ProbabilityTheory.isCovarianceKernel_covariance P hZ
  exact ⟨hcov.symm, (isNonnegDefinite_iff_isCovarianceKernel hcov.symm).mpr hcov⟩

private lemma stationaryLagKernel_symm {G : Type*} [AddGroup G] {C : G → ℝ}
    (heven : ∀ g, C (-g) = C g) (a b : G) : stationaryLagKernel C a b = stationaryLagKernel C b a :=
  by rw [stationaryLagKernel_apply, stationaryLagKernel_apply, ← heven (b - a), neg_sub]

/-- On an additive commutative group `G`, even `C : G → ℝ` has non-negative definite
`stationaryLagKernel C` iff `g ↦ (C g : ℂ)` satisfies `TauCeti.IsPositiveDefiniteSub`. -/
theorem isNonnegDefinite_stationaryLagKernel_iff {G : Type*} [AddCommGroup G] {C : G → ℝ}
    (heven : ∀ g, C (-g) = C g) :
    IsNonnegDefinite (stationaryLagKernel C) ↔
      TauCeti.IsPositiveDefiniteSub (fun g : G ↦ (C g : ℂ)) := by
  rw [isNonnegDefinite_iff_posSemidef (stationaryLagKernel_symm heven),
    ← Matrix.posSemidef_ofReal_iff (𝕜 := ℂ), TauCeti.isPositiveDefiniteSub_iff_posSemidef]
  simp only [stationaryLagKernel_apply]; rfl

/-- On an additive commutative group `G`, even `C : G → ℝ` has strictly positive-definite
`stationaryLagKernel C` iff `g ↦ (C g : ℂ)` satisfies `TauCeti.IsStrictlyPositiveDefiniteSub`. -/
theorem isPosDefinite_stationaryLagKernel_iff {G : Type*} [AddCommGroup G] {C : G → ℝ}
    (heven : ∀ g, C (-g) = C g) :
    IsPosDefinite (stationaryLagKernel C) ↔
      TauCeti.IsStrictlyPositiveDefiniteSub (fun g : G ↦ (C g : ℂ)) := by
  rw [isPosDefinite_iff_isStrictlyPosDef (stationaryLagKernel_symm heven),
    TauCeti.isStrictlyPositiveDefiniteSub_iff, ← Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)]
  simp only [stationaryLagKernel_apply]; rfl

private abbrev SpacetimeLp (d : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)

/-- Spatiotemporal bridge between `IsNonnegDefinite (spatiotemporalLagKernel d C)` and
`TauCeti.IsPositiveDefiniteSub` on `WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)`. -/
theorem isNonnegDefinite_spatiotemporalLagKernel_iff (d : ℕ) {C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (heven : ∀ r τ, C (-r) (-τ) = C r τ) :
    IsNonnegDefinite (spatiotemporalLagKernel d C) ↔ TauCeti.IsPositiveDefiniteSub
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ (C p.ofLp.1 p.ofLp.2 : ℂ)) := by
  let Clp : SpacetimeLp d → ℝ := fun p ↦ C p.ofLp.1 p.ofLp.2
  rw [← isNonnegDefinite_stationaryLagKernel_iff (C := Clp) (fun p ↦ heven p.ofLp.1 p.ofLp.2),
    isNonnegDefinite_iff, isNonnegDefinite_iff]
  exact ⟨fun h n x v ↦ by
      simpa [stationaryLagKernel_apply, spatiotemporalLagKernel_apply, Clp] using
        h n (fun i ↦ (x i).ofLp) v,
    fun h n x v ↦ by
      simpa [stationaryLagKernel_apply, spatiotemporalLagKernel_apply, Clp] using
        h n (fun i ↦ WithLp.toLp 2 (x i)) v⟩

/-- Spatiotemporal bridge between `IsPosDefinite (spatiotemporalLagKernel d C)` and
`TauCeti.IsStrictlyPositiveDefiniteSub` on `WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)`. -/
theorem isPosDefinite_spatiotemporalLagKernel_iff (d : ℕ) {C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (heven : ∀ r τ, C (-r) (-τ) = C r τ) :
    IsPosDefinite (spatiotemporalLagKernel d C) ↔ TauCeti.IsStrictlyPositiveDefiniteSub
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ (C p.ofLp.1 p.ofLp.2 : ℂ)) := by
  let Clp : SpacetimeLp d → ℝ := fun p ↦ C p.ofLp.1 p.ofLp.2
  rw [← isPosDefinite_stationaryLagKernel_iff (C := Clp) (fun p ↦ heven p.ofLp.1 p.ofLp.2),
    isPosDefinite_iff, isPosDefinite_iff]
  exact ⟨fun h n x hx v hv ↦ by
      simpa [stationaryLagKernel_apply, spatiotemporalLagKernel_apply, Clp] using
        h n (fun i ↦ (x i).ofLp) ((WithLp.ofLp_injective 2).comp hx) v hv,
    fun h n x hx v hv ↦ by
      simpa [stationaryLagKernel_apply, spatiotemporalLagKernel_apply, Clp] using
        h n (fun i ↦ WithLp.toLp 2 (x i)) ((WithLp.toLp_injective 2).comp hx) v hv⟩

/-! ### 2. Space-Time Fourier Transforms, Bochner's Theorem, and Radiality -/

private lemma finrank_spacetimeLp (d : ℕ) : Module.finrank ℝ (SpacetimeLp d) = d + 1 := by
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ _), Module.finrank_prod,
    finrank_euclideanSpace, Fintype.card_fin, Module.finrank_self]

private lemma integrable_comp_ofLp_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin d) × ℝ → E) :
    Integrable (fun x : SpacetimeLp d ↦ f x.ofLp) ↔ Integrable f :=
  MeasureTheory.MeasurePreserving.integrable_comp_emb
    (WithLp.volume_preserving_ofLp (U := EuclideanSpace ℝ (Fin d)) (V := ℝ))
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)).symm.measurableEmbedding

private lemma integral_comp_ofLp {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin d) × ℝ → E) :
    (∫ x : SpacetimeLp d, f x.ofLp) = ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, f p :=
  MeasureTheory.MeasurePreserving.integral_comp
    (WithLp.volume_preserving_ofLp (U := EuclideanSpace ℝ (Fin d)) (V := ℝ))
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)).symm.measurableEmbedding f

private lemma even_of_isPositiveDefiniteSub_ofReal {G : Type*} [AddCommGroup G] {f : G → ℝ}
    (hpd : TauCeti.IsPositiveDefiniteSub (fun x : G ↦ (f x : ℂ))) (x : G) : f (-x) = f x := by
  have h := hpd.map_neg x; rw [Complex.conj_ofReal] at h; exact Complex.ofReal_injective h

/-- Identification of `spacetimeFT` with `MeasureTheory.fourierPhys` on
`WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)`. -/
theorem spacetimeFT_eq_fourierPhys (d : ℕ) (C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    spacetimeFT d C k ω = MeasureTheory.fourierPhys
      (fun x : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ (C x.ofLp.1 x.ofLp.2 : ℂ))
      (WithLp.toLp 2 (k, ω)) := by
  rw [spacetimeFT_apply, MeasureTheory.fourierPhys_apply, ← integral_comp_ofLp]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [WithLp.prod_inner_apply, real_inner_comm x.ofLp.1 k]
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_add, Complex.ofReal_mul]

/-- Identification of `spacetimeIFT` with `MeasureTheory.fourierPhysInv` on
`WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)`. -/
theorem spacetimeIFT_eq_fourierPhysInv (d : ℕ) (Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    spacetimeIFT d Ctilde r τ = MeasureTheory.fourierPhysInv
      (fun ξ : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ Ctilde ξ.ofLp.1 ξ.ofLp.2)
      (WithLp.toLp 2 (r, τ)) := by
  rw [spacetimeIFT_apply, MeasureTheory.fourierPhysInv_apply, finrank_spacetimeLp]
  push_cast; congr 1; rw [← integral_comp_ofLp]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_add, Complex.ofReal_mul]; ring_nf

private lemma fourierPhys_ofLp_eq {d : ℕ} (C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    MeasureTheory.fourierPhys (fun x : SpacetimeLp d ↦ (C x.ofLp.1 x.ofLp.2 : ℂ)) =
      fun ξ : SpacetimeLp d ↦ spacetimeFT d C ξ.ofLp.1 ξ.ofLp.2 :=
  funext fun ξ ↦ (spacetimeFT_eq_fourierPhys d C ξ.ofLp.1 ξ.ofLp.2).symm

private lemma fourierPhysInv_ofLp_eq {d : ℕ} (Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    MeasureTheory.fourierPhysInv (fun ξ : SpacetimeLp d ↦ Ctilde ξ.ofLp.1 ξ.ofLp.2) =
      fun x : SpacetimeLp d ↦ spacetimeIFT d Ctilde x.ofLp.1 x.ofLp.2 :=
  funext fun x ↦ (spacetimeIFT_eq_fourierPhysInv d Ctilde x.ofLp.1 x.ofLp.2).symm

/-- Space-time Fourier inversion (`spacetimeIFT ∘ spacetimeFT = id`) for continuous integrable
space-time functions with integrable Fourier transform. -/
theorem spacetimeIFT_spacetimeFT (d : ℕ) {C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry C)) (hint : Integrable (Function.uncurry C))
    (hFT : Integrable (Function.uncurry (spacetimeFT d C)))
    (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    spacetimeIFT d (spacetimeFT d C) r τ = (C r τ : ℂ) :=
  (spacetimeIFT_eq_fourierPhysInv d (spacetimeFT d C) r τ).trans <| fourierPhys_ofLp_eq C ▸
    MeasureTheory.fourierPhysInv_fourierPhys
      (Complex.continuous_ofReal.comp (hcont.comp (WithLp.prod_continuous_ofLp 2 _ ℝ)))
      ((integrable_comp_ofLp_iff (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (C p.1 p.2 : ℂ))).mpr
        hint.ofReal)
      ((fourierPhys_ofLp_eq C).symm ▸
        (integrable_comp_ofLp_iff (Function.uncurry (spacetimeFT d C))).mpr hFT)
      (WithLp.toLp 2 (r, τ))

/-- Space-time inverse Fourier inversion (`spacetimeFT ∘ re ∘ spacetimeIFT = id`) for continuous
integrable spectral functions whose inverse Fourier transform is real-valued and integrable. -/
theorem spacetimeFT_spacetimeIFT (d : ℕ) {Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hcont : Continuous (Function.uncurry Ctilde)) (hint : Integrable (Function.uncurry Ctilde))
    (him : ∀ r τ, (spacetimeIFT d Ctilde r τ).im = 0)
    (hIFT : Integrable (Function.uncurry (spacetimeIFT d Ctilde)))
    (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    spacetimeFT d (fun r τ ↦ (spacetimeIFT d Ctilde r τ).re) k ω = Ctilde k ω := by
  have hre : (fun x : SpacetimeLp d ↦ ((spacetimeIFT d Ctilde x.ofLp.1 x.ofLp.2).re : ℂ)) =
      MeasureTheory.fourierPhysInv (fun ξ : SpacetimeLp d ↦ Ctilde ξ.ofLp.1 ξ.ofLp.2) := by
    ext x; rw [fourierPhysInv_ofLp_eq]; dsimp only
    exact Complex.ext rfl (by rw [Complex.ofReal_im, him x.ofLp.1 x.ofLp.2])
  rw [spacetimeFT_eq_fourierPhys, hre]
  exact MeasureTheory.fourierPhys_fourierPhysInv
    (hcont.comp (WithLp.prod_continuous_ofLp 2 _ ℝ))
    ((integrable_comp_ofLp_iff (Function.uncurry Ctilde)).mpr hint)
    ((fourierPhysInv_ofLp_eq Ctilde).symm ▸
      (integrable_comp_ofLp_iff (Function.uncurry (spacetimeIFT d Ctilde))).mpr hIFT)
    (WithLp.toLp 2 (k, ω))

private lemma isCovarianceKernel_of_isPositiveDefiniteSub_spacetimeLp {d : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hpd : TauCeti.IsPositiveDefiniteSub (fun x : SpacetimeLp d ↦ (C x.ofLp.1 x.ofLp.2 : ℂ))) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d C) := by
  have heven : ∀ r τ, C (-r) (-τ) = C r τ := fun r τ ↦
    even_of_isPositiveDefiniteSub_ofReal hpd (WithLp.toLp 2 (r, τ))
  exact (isNonnegDefinite_iff_isCovarianceKernel (spatiotemporalLagKernel_symm heven)).mp
    ((isNonnegDefinite_spatiotemporalLagKernel_iff d heven).mpr hpd)

/-- Space-time integrable Bochner theorem: continuous integrable `C(r, τ)` defines an admissible
stationary covariance kernel iff `spacetimeFT d C` is real, non-negative, and integrable. -/
theorem bochner_spatiotemporal_L1_iff (d : ℕ) {C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry C)) (hint : Integrable (Function.uncurry C)) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d C) ↔
      (∀ k ω, 0 ≤ (spacetimeFT d C k ω).re) ∧ (∀ k ω, (spacetimeFT d C k ω).im = 0) ∧
        Integrable (Function.uncurry (spacetimeFT d C)) := by
  have hboch := MeasureTheory.isPositiveDefiniteSub_iff_fourierPhys_nonneg
    (f := fun x : SpacetimeLp d ↦ C x.ofLp.1 x.ofLp.2)
    (hcont.comp (WithLp.prod_continuous_ofLp 2 _ ℝ))
    ((integrable_comp_ofLp_iff (Function.uncurry C)).mpr hint)
  rw [fourierPhys_ofLp_eq C] at hboch
  refine ⟨fun hcov ↦ ?_, fun ⟨hre, him, hFint⟩ ↦ ?_⟩
  · have heven : ∀ r τ, C (-r) (-τ) = C r τ := fun r τ ↦ by
      simpa [spatiotemporalLagKernel_apply] using hcov.symm (0, 0) (r, τ)
    obtain ⟨hre, him, hFint⟩ := hboch.mp ((isNonnegDefinite_spatiotemporalLagKernel_iff d heven).mp
      ((isNonnegDefinite_iff_isCovarianceKernel hcov.symm).mpr hcov))
    exact ⟨fun k ω ↦ hre (WithLp.toLp 2 (k, ω)), fun k ω ↦ him (WithLp.toLp 2 (k, ω)),
      (integrable_comp_ofLp_iff (Function.uncurry (spacetimeFT d C))).mp hFint⟩
  · exact isCovarianceKernel_of_isPositiveDefiniteSub_spacetimeLp <|
      hboch.mpr ⟨fun ξ ↦ hre ξ.ofLp.1 ξ.ofLp.2, fun ξ ↦ him ξ.ofLp.1 ξ.ofLp.2,
        (integrable_comp_ofLp_iff (Function.uncurry (spacetimeFT d C))).mpr hFint⟩

/-- For an even real spectral function `Ctilde`, `spacetimeIFT` has zero imaginary part. -/
theorem spacetimeIFT_ofReal_im_eq_zero (d : ℕ) {Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (heven : ∀ k ω, Ctilde (-k) (-ω) = Ctilde k ω) (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    (spacetimeIFT d (fun k ω ↦ (Ctilde k ω : ℂ)) r τ).im = 0 := by
  rw [spacetimeIFT_eq_fourierPhysInv]
  exact MeasureTheory.fourierPhysInv_ofReal_im_eq_zero
    (fun ξ : SpacetimeLp d ↦ heven ξ.ofLp.1 ξ.ofLp.2) (WithLp.toLp 2 (r, τ))

/-- Non-negative integrable real spectral densities generate admissible stationary covariance
kernels via the real part of `spacetimeIFT`. -/
theorem isCovarianceKernel_spacetimeIFT_of_nonneg (d : ℕ)
    {Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hnn : ∀ k ω, 0 ≤ Ctilde k ω)
    (hint : Integrable (Function.uncurry Ctilde)) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d
      (fun r τ ↦ (spacetimeIFT d (fun k ω ↦ (Ctilde k ω : ℂ)) r τ).re)) := by
  have hpd := (MeasureTheory.isPositiveDefiniteSub_fourierPhysInv_of_nonneg
    (fun ξ : SpacetimeLp d ↦ hnn ξ.ofLp.1 ξ.ofLp.2)
    ((integrable_comp_ofLp_iff (Function.uncurry Ctilde)).mpr hint)).re
  simp only [fourierPhysInv_ofLp_eq (fun k ω ↦ (Ctilde k ω : ℂ))] at hpd
  exact isCovarianceKernel_of_isPositiveDefiniteSub_spacetimeLp hpd

/-- Continuous, integrable, non-negative real spectral densities strictly positive at some
`(k₀, ω₀)` generate strictly positive-definite spatiotemporal kernels. -/
theorem isPosDefinite_spacetimeIFT_of_pos (d : ℕ) {Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hnn : ∀ k ω, 0 ≤ Ctilde k ω) (hint : Integrable (Function.uncurry Ctilde))
    (hcont : Continuous (Function.uncurry Ctilde)) (hpos : ∃ k₀ ω₀, 0 < Ctilde k₀ ω₀) :
    IsPosDefinite (spatiotemporalLagKernel d
      (fun r τ ↦ (spacetimeIFT d (fun k ω ↦ (Ctilde k ω : ℂ)) r τ).re)) := by
  obtain ⟨k₀, ω₀, hk₀⟩ := hpos
  have hspd := (MeasureTheory.isStrictlyPositiveDefiniteSub_fourierPhysInv_of_nonneg
    (fun ξ : SpacetimeLp d ↦ hnn ξ.ofLp.1 ξ.ofLp.2)
    ((integrable_comp_ofLp_iff (Function.uncurry Ctilde)).mpr hint)
    (hcont.comp (WithLp.prod_continuous_ofLp 2 _ ℝ)) ⟨WithLp.toLp 2 (k₀, ω₀), hk₀⟩).re
  simp only [fourierPhysInv_ofLp_eq (fun k ω ↦ (Ctilde k ω : ℂ))] at hspd
  exact (isPosDefinite_spatiotemporalLagKernel_iff d fun r τ ↦
    even_of_isPositiveDefiniteSub_ofReal (f := fun x : SpacetimeLp d ↦
      (spacetimeIFT d (fun k ω ↦ (Ctilde k ω : ℂ)) x.ofLp.1 x.ofLp.2).re)
      hspd.isPositiveDefiniteSub (WithLp.toLp 2 (r, τ))).mpr hspd

private lemma isRadialSpatiotemporal_of_norm_eq (d : ℕ) {α : Type*}
    {F : EuclideanSpace ℝ (Fin d) → ℝ → α}
    (hinv : ∀ (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (τ : ℝ), ‖x₁‖ = ‖x₂‖ → F x₁ τ = F x₂ τ) :
    IsRadialSpatiotemporal d F := by
  rw [isRadialSpatiotemporal_iff]
  by_cases hd : 0 < d
  · refine ⟨fun ρ τ ↦ F (ρ • PiLp.single 2 ⟨0, hd⟩ (1 : ℝ)) τ, fun x τ ↦ hinv _ _ τ ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), PiLp.norm_single, norm_one, mul_one]
  · obtain rfl : d = 0 := Nat.eq_zero_of_not_pos hd
    exact ⟨fun _ τ ↦ F 0 τ, fun x τ ↦ congrArg (F · τ) (Subsingleton.elim x 0)⟩

private lemma integral_prod_map_isometry {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → ℂ) :
    (∫ p : EuclideanSpace ℝ (Fin d) × ℝ, g (U p.1, p.2)) =
      ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, g p := by
  rw [Measure.volume_eq_prod,
    ← (U.measurePreserving.prod (MeasurePreserving.id volume)).integral_comp
      (U.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).measurableEmbedding g]; rfl

/-- The space-time Fourier transform of a spatially radial function is spatially radial. -/
theorem IsRadialSpatiotemporal.spacetimeFT {d : ℕ} {C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hC : IsRadialSpatiotemporal d C) :
    IsRadialSpatiotemporal d (Papers.arxiv_2302_09580.spacetimeFT d C) := by
  obtain ⟨Cr, hCr⟩ := isRadialSpatiotemporal_iff.mp hC
  refine isRadialSpatiotemporal_of_norm_eq d fun k₁ k₂ ω hk ↦ ?_
  obtain ⟨U, rfl⟩ := LinearIsometryEquiv.exists_apply_eq_of_norm_eq hk
  rw [spacetimeFT_apply, spacetimeFT_apply]; symm; rw [← integral_prod_map_isometry U]
  exact integral_congr_ae (.of_forall fun p ↦ by
    dsimp only; rw [U.inner_map_map, hCr (U p.1) p.2, U.norm_map, ← hCr p.1 p.2])

/-- The space-time inverse Fourier transform of a spatially radial spectral function is spatially
radial. -/
theorem IsRadialSpatiotemporal.spacetimeIFT {d : ℕ} {Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hC : IsRadialSpatiotemporal d Ctilde) :
    IsRadialSpatiotemporal d (Papers.arxiv_2302_09580.spacetimeIFT d Ctilde) := by
  obtain ⟨Cr, hCr⟩ := isRadialSpatiotemporal_iff.mp hC
  refine isRadialSpatiotemporal_of_norm_eq d fun r₁ r₂ τ hr ↦ ?_
  obtain ⟨U, rfl⟩ := LinearIsometryEquiv.exists_apply_eq_of_norm_eq hr
  rw [spacetimeIFT_apply, spacetimeIFT_apply]; congr 1; symm; rw [← integral_prod_map_isometry U]
  exact integral_congr_ae (.of_forall fun p ↦ by
    dsimp only; rw [U.inner_map_map, hCr (U p.1) p.2, U.norm_map, ← hCr p.1 p.2])

/-! ### 3. Hybrid Spectral Generative-ODE Framework -/

/-- Hybrid spectral decomposition: `spacetimeIFT` of an integrable spectral function equals the
spatial inverse Fourier transform of its `temporalFourierMode`. -/
theorem spacetimeIFT_eq_fourierPhysInv_temporalFourierMode (d : ℕ)
    {Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} (hCtilde : Integrable (Function.uncurry Ctilde))
    (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    spacetimeIFT d Ctilde r τ =
      MeasureTheory.fourierPhysInv (fun k ↦ temporalFourierMode Ctilde k τ) r := by
  have hprod : Integrable (Function.uncurry Ctilde)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)) := by
    rwa [← Measure.volume_eq_prod]
  have h := MeasureTheory.fourierPhysInv_prod hprod r τ
  rw [finrank_euclideanSpace, Fintype.card_fin] at h
  have hL : (∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
      Complex.exp (Complex.I * ((⟪p.1, r⟫_ℝ : ℂ) + (p.2 : ℂ) * (τ : ℂ))) * Ctilde p.1 p.2) =
      ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
        Complex.exp (Complex.I * ((⟪p.1, r⟫_ℝ + p.2 * τ : ℝ) : ℂ)) * Ctilde p.1 p.2 :=
    integral_congr_ae (.of_forall fun p ↦ by dsimp only; push_cast; rfl)
  rw [spacetimeIFT_apply, hL, h]; congr 1; ext k
  rw [temporalFourierMode_apply, MeasureTheory.fourierPhysInv_apply, Module.finrank_self,
    Nat.cast_one, Real.rpow_neg_one]
  exact congrArg (((2 * Real.pi)⁻¹ : ℝ) • ·)
    (integral_congr_ae (.of_forall fun t ↦ by simp [RCLike.inner_apply, mul_comm]))

private lemma schwartz_derivCLM_iterate_apply (n : ℕ) (φ : 𝓢(ℝ, ℝ)) :
    (((SchwartzMap.derivCLM ℝ ℝ)^[n] φ : 𝓢(ℝ, ℝ)) : ℝ → ℝ) = iteratedDeriv n (φ : ℝ → ℝ) := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (SchwartzMap.derivCLM ℝ ℝ φ)]
    ext x; rw [iteratedDeriv_succ']; rfl

private lemma iteratedDeriv_ofReal_comp (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    iteratedDeriv n (fun x : ℝ ↦ (f x : ℂ)) = fun x : ℝ ↦ ((iteratedDeriv n f x : ℝ) : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x; rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    exact ((hf.differentiable_iteratedDeriv n
      (mod_cast ENat.natCast_lt_top n)).differentiableAt (x := x)).hasDerivAt.ofReal_comp.deriv

private lemma integrable_evenGenerativeODEOp_schwartz (P : ℕ) (c : ℕ → ℝ) (φ : 𝓢(ℝ, ℝ)) :
    Integrable (fun τ : ℝ ↦ (evenGenerativeODEOp P c φ τ : ℂ)) := by
  let ψS : 𝓢(ℝ, ℝ) := ∑ p ∈ Finset.range (P + 1), c p • ((SchwartzMap.derivCLM ℝ ℝ)^[2 * p] φ)
  have hψ : (ψS : ℝ → ℝ) = evenGenerativeODEOp P c φ := by
    ext τ; simp [ψS, evenGenerativeODEOp_apply, schwartz_derivCLM_iterate_apply]
  exact hψ ▸ ψS.integrable.ofReal

/-- Physics-normalized Fourier transform of `φ^{(2p)}` for `φ : 𝓢(ℝ, ℝ)` multiplies by
`(-1)^p ω^{2p}`. -/
theorem fourierPhys_iteratedDeriv_two_mul_schwartz (φ : 𝓢(ℝ, ℝ)) (p : ℕ) (ω : ℝ) :
    MeasureTheory.fourierPhys (fun τ : ℝ ↦ ((iteratedDeriv (2 * p) (φ : ℝ → ℝ) τ : ℝ) : ℂ)) ω =
      (((-1 : ℝ) ^ p * ω ^ (2 * p) : ℝ) : ℂ) *
        MeasureTheory.fourierPhys (fun τ : ℝ ↦ (φ τ : ℂ)) ω := by
  let f : ℝ → ℂ := fun τ ↦ (φ τ : ℂ)
  have hf_int : ∀ k : ℕ, (k : ℕ∞) ≤ ⊤ → Integrable (iteratedDeriv k f) := fun k _ ↦ by
    rw [iteratedDeriv_ofReal_comp k (φ.smooth ⊤), ← schwartz_derivCLM_iterate_apply k φ]
    exact ((SchwartzMap.derivCLM ℝ ℝ)^[k] φ).integrable.ofReal
  rw [← iteratedDeriv_ofReal_comp (2 * p) (φ.smooth ⊤), MeasureTheory.fourierPhys_eq_fourier,
    MeasureTheory.fourierPhys_eq_fourier,
    congrFun (Real.fourier_iteratedDeriv (f := f) (Complex.ofRealCLM.contDiff.comp (φ.smooth ⊤))
      hf_int le_top) ((2 * Real.pi)⁻¹ • ω), smul_eq_mul]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hbase : 2 * ↑Real.pi * Complex.I * ↑((2 * Real.pi)⁻¹ • ω) = Complex.I * (ω : ℂ) := by
    rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat]; field_simp [hpi]
  rw [hbase, mul_pow, pow_mul Complex.I 2 p, Complex.I_sq]; push_cast; ring

/-- Physics-normalized Fourier transform of `evenGenerativeODEOp P c φ` on `𝓢(ℝ, ℝ)` multiplies
by `evenCharPoly P c ω`. -/
theorem fourierPhys_evenGenerativeODEOp_schwartz (P : ℕ) (c : ℕ → ℝ) (φ : 𝓢(ℝ, ℝ)) (ω : ℝ) :
    MeasureTheory.fourierPhys (fun τ : ℝ ↦ (evenGenerativeODEOp P c φ τ : ℂ)) ω =
      (evenCharPoly P c ω : ℂ) * MeasureTheory.fourierPhys (fun τ : ℝ ↦ (φ τ : ℂ)) ω := by
  induction P with
  | zero =>
    have h0 : (fun τ : ℝ ↦ (evenGenerativeODEOp 0 c φ τ : ℂ)) =
        (c 0 : ℂ) • fun τ : ℝ ↦ ((iteratedDeriv 0 (φ : ℝ → ℝ) τ : ℝ) : ℂ) := by
      ext τ; simp [evenGenerativeODEOp_apply]
    rw [h0, MeasureTheory.fourierPhys_smul, show 0 = 2 * 0 from rfl,
      fourierPhys_iteratedDeriv_two_mul_schwartz φ 0 ω, evenCharPoly_apply]; simp
  | succ P ih =>
    have hsucc : (fun τ : ℝ ↦ (evenGenerativeODEOp (P + 1) c φ τ : ℂ)) =
        (fun τ : ℝ ↦ (evenGenerativeODEOp P c φ τ : ℂ)) + (c (P + 1) : ℂ) •
          fun τ : ℝ ↦ ((iteratedDeriv (2 * (P + 1)) (φ : ℝ → ℝ) τ : ℝ) : ℂ) := by
      ext τ; simp [evenGenerativeODEOp_apply, Finset.sum_range_succ]
    have hφ : Integrable (fun τ : ℝ ↦ ((iteratedDeriv (2 * (P + 1)) (φ : ℝ → ℝ) τ : ℝ) : ℂ)) := by
      rw [← schwartz_derivCLM_iterate_apply (2 * (P + 1)) φ]
      exact ((SchwartzMap.derivCLM ℝ ℝ)^[2 * (P + 1)] φ).integrable.ofReal
    rw [hsucc, MeasureTheory.fourierPhys_add (integrable_evenGenerativeODEOp_schwartz P c φ)
      (hφ.smul _), MeasureTheory.fourierPhys_smul, ih, fourierPhys_iteratedDeriv_two_mul_schwartz,
      evenCharPoly_apply (P + 1), Finset.sum_range_succ, ← evenCharPoly_apply P]
    push_cast; ring

/-- Evenness of the characteristic polynomial `evenCharPoly P c`. -/
theorem evenCharPoly_neg (P : ℕ) (c : ℕ → ℝ) (ω : ℝ) :
    evenCharPoly P c (-ω) = evenCharPoly P c ω := by
  rw [evenCharPoly_apply, evenCharPoly_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_mul, pow_mul, neg_sq]

private lemma fourierPhys_real_eq_probChar (f : ℝ → ℂ) :
    MeasureTheory.fourierPhys f =
      VectorFourier.fourierIntegral Real.probChar volume (LinearMap.mul ℝ ℝ) f := by
  ext ω; rw [MeasureTheory.fourierPhys_apply, VectorFourier.fourierIntegral_probChar]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [LinearMap.mul_apply', RCLike.inner_apply, conj_trivial, smul_eq_mul,
      Complex.ofReal_mul]; ring_nf)

/-- Fundamental solution theorem for the even-order generative ODE: if `evenCharPoly P c` is
strictly positive and its reciprocal is integrable on `ℝ`, then `IFT[1 / Π(ω)]` is real, strictly
positive definite, and satisfies `ℒ_τ C = δ(τ)` against every `φ : 𝓢(ℝ, ℝ)`. -/
theorem evenGenerativeODEOp_greens_function (P : ℕ) (c : ℕ → ℝ)
    (hpos : ∀ ω : ℝ, 0 < evenCharPoly P c ω)
    (hint : Integrable (fun ω : ℝ ↦ (evenCharPoly P c ω)⁻¹)) :
    let G := MeasureTheory.fourierPhysInv fun ω : ℝ ↦ (((evenCharPoly P c ω)⁻¹ : ℝ) : ℂ)
    (∀ τ : ℝ, (G τ).im = 0) ∧ IsPosDefinite (stationaryLagKernel fun τ ↦ (G τ).re) ∧
      (∀ φ : 𝓢(ℝ, ℝ), ∫ τ : ℝ, (G τ).re * evenGenerativeODEOp P c φ τ = φ 0) := by
  dsimp only; let g : ℝ → ℝ := fun ω ↦ (evenCharPoly P c ω)⁻¹
  have hg_even : ∀ ω : ℝ, g (-ω) = g ω := fun ω ↦ congrArg Inv.inv (evenCharPoly_neg P c ω)
  have hg_cont : Continuous g :=
    (by rw [evenCharPoly_def]; fun_prop : Continuous (evenCharPoly P c)).inv₀ fun ω ↦ (hpos ω).ne'
  have hspd_c := (MeasureTheory.isStrictlyPositiveDefiniteSub_fourierPhysInv_of_nonneg
    (fun ω ↦ inv_nonneg.mpr (hpos ω).le) hint hg_cont ⟨0, inv_pos.mpr (hpos 0)⟩).re
  refine ⟨MeasureTheory.fourierPhysInv_ofReal_im_eq_zero hg_even,
    (isPosDefinite_stationaryLagKernel_iff
      (even_of_isPositiveDefiniteSub_ofReal hspd_c.isPositiveDefiniteSub)).mpr hspd_c, fun φ ↦ ?_⟩
  suffices hC_eq : ((∫ τ : ℝ, (MeasureTheory.fourierPhysInv (fun ω : ℝ ↦ (g ω : ℂ)) τ).re *
      evenGenerativeODEOp P c φ τ : ℝ) : ℂ) = (φ 0 : ℂ) from Complex.ofReal_injective hC_eq
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have heven_F (τ : ℝ) : MeasureTheory.fourierPhys (fun ω : ℝ ↦ (g ω : ℂ)) (-τ) =
      MeasureTheory.fourierPhys (fun ω : ℝ ↦ (g ω : ℂ)) τ := by
    rw [MeasureTheory.fourierPhys_apply, MeasureTheory.fourierPhys_apply,
      ← integral_neg_eq_self (fun ω : ℝ ↦
        Complex.exp (-Complex.I * (⟪ω, τ⟫_ℝ : ℂ)) * (g ω : ℂ)) volume]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [hg_even ω, inner_neg_left, inner_neg_right])
  have hcast : ((∫ τ : ℝ, (MeasureTheory.fourierPhysInv (fun ω : ℝ ↦ (g ω : ℂ)) τ).re *
        evenGenerativeODEOp P c φ τ : ℝ) : ℂ) = ((2 * Real.pi)⁻¹ : ℝ) • ∫ τ : ℝ,
          MeasureTheory.fourierPhys (fun ω : ℝ ↦ (g ω : ℂ)) τ *
            (evenGenerativeODEOp P c φ τ : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_smul]
    exact integral_congr_ae (.of_forall fun τ ↦ by
      dsimp only; rw [Complex.ofReal_mul, ← MeasureTheory.fourierPhysInv_ofReal_eq_re hg_even τ,
        MeasureTheory.fourierPhysInv_eq_fourierPhys_neg, Module.finrank_self, Nat.cast_one,
        Real.rpow_neg_one, heven_F τ, Complex.real_smul, Complex.real_smul, mul_assoc])
  have hmul_flip : (LinearMap.mul ℝ ℝ).flip = LinearMap.mul ℝ ℝ := by ext; exact mul_comm _ _
  have hg_c_int : Integrable (fun ω : ℝ ↦ (g ω : ℂ)) := hint.ofReal
  have hflip : (∫ τ : ℝ, MeasureTheory.fourierPhys (fun ω : ℝ ↦ (g ω : ℂ)) τ *
        (evenGenerativeODEOp P c φ τ : ℂ)) =
      ∫ ω : ℝ, MeasureTheory.fourierPhys (fun τ : ℝ ↦ (φ τ : ℂ)) ω := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip (L := LinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_probChar continuous_mul hg_c_int
      (integrable_evenGenerativeODEOp_schwartz P c φ)
    have h1 : (∫ τ : ℝ, MeasureTheory.fourierPhys (fun ω : ℝ ↦ (g ω : ℂ)) τ *
        (evenGenerativeODEOp P c φ τ : ℂ)) = ∫ ω : ℝ, (g ω : ℂ) *
          MeasureTheory.fourierPhys (fun τ : ℝ ↦ (evenGenerativeODEOp P c φ τ : ℂ)) ω := by
      simpa only [ContinuousLinearMap.mul_apply', hmul_flip, ← fourierPhys_real_eq_probChar] using h
    exact h1.trans (integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only [g]; rw [fourierPhys_evenGenerativeODEOp_schwartz, ← mul_assoc, Complex.ofReal_inv,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hpos ω).ne'), one_mul]))
  rw [hcast, hflip]
  let φC : 𝓢(ℝ, ℂ) := φ.postcompCLM Complex.ofRealCLM
  have hφC : (φC : ℝ → ℂ) = fun τ : ℝ ↦ (φ τ : ℂ) := rfl
  have hFφ_int : Integrable (MeasureTheory.fourierPhys (φC : ℝ → ℂ)) := by
    have h𝓕 : Integrable (𝓕 (φC : ℝ → ℂ)) := SchwartzMap.fourier_coe φC ▸ (𝓕 φC).integrable
    rw [show MeasureTheory.fourierPhys (φC : ℝ → ℂ) =
        fun ω : ℝ ↦ 𝓕 (φC : ℝ → ℂ) ((2 * Real.pi)⁻¹ • ω) from
      funext (MeasureTheory.fourierPhys_eq_fourier _)]
    exact h𝓕.comp_smul (inv_ne_zero h2pi.ne')
  have hinv := MeasureTheory.fourierPhysInv_fourierPhys φC.continuous φC.integrable hFφ_int 0
  rw [MeasureTheory.fourierPhysInv_apply, Module.finrank_self, Nat.cast_one, Real.rpow_neg_one,
    hφC] at hinv
  simpa using hinv

/-- Wavevector-dispersed mode Green's function theorem: for each wavevector `k`, the temporal
Fourier mode of `(evenCharPoly P (ctilde k) ω)⁻¹` is real, strictly positive definite, and solves
`ℒ̃_τ C̃_{-ω}(k, τ) = δ(τ)`. -/
theorem temporalFourierMode_greens_function {d : ℕ} (P : ℕ)
    (ctilde : EuclideanSpace ℝ (Fin d) → ℕ → ℝ) (k : EuclideanSpace ℝ (Fin d))
    (hpos : ∀ ω : ℝ, 0 < evenCharPoly P (ctilde k) ω)
    (hint : Integrable (fun ω : ℝ ↦ (evenCharPoly P (ctilde k) ω)⁻¹)) :
    let Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℂ :=
      fun k' ω ↦ (((evenCharPoly P (ctilde k') ω)⁻¹ : ℝ) : ℂ)
    (∀ τ : ℝ, (temporalFourierMode Ctilde k τ).im = 0) ∧
      IsPosDefinite (stationaryLagKernel (fun τ : ℝ ↦ (temporalFourierMode Ctilde k τ).re)) ∧
      (∀ φ : 𝓢(ℝ, ℝ), ∫ τ : ℝ, (temporalFourierMode Ctilde k τ).re *
        evenGenerativeODEOp P (ctilde k) φ τ = φ 0) := by
  dsimp only; simpa only [temporalFourierMode_apply] using
    evenGenerativeODEOp_greens_function P (ctilde k) hpos hint

/-- Tonelli integrability criterion: for measurable non-negative `Ctilde` integrable in `ω` for
every `k`, space-time integrability over `ℝ^d × ℝ` is equivalent to spatial integrability of the
zero-lag temporal Fourier mode `k ↦ (temporalFourierMode Ctilde k 0).re`. -/
theorem integrable_uncurry_iff_integrable_temporalFourierMode_zero (d : ℕ)
    {Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hmeas : Measurable (Function.uncurry Ctilde)) (hnn : ∀ k ω, 0 ≤ Ctilde k ω)
    (hω : ∀ k, Integrable (Ctilde k)) :
    Integrable (Function.uncurry Ctilde) ↔ Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦
      (temporalFourierMode (fun k' ω ↦ (Ctilde k' ω : ℂ)) k 0).re) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hmode0 (k : EuclideanSpace ℝ (Fin d)) :
      (temporalFourierMode (fun k' ω ↦ (Ctilde k' ω : ℂ)) k 0).re =
        (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖Ctilde k ω‖ := by
    rw [temporalFourierMode_apply, MeasureTheory.fourierPhysInv_apply, Module.finrank_self,
      Nat.cast_one, Real.rpow_neg_one]
    have hpt : (fun ω : ℝ ↦ Complex.exp (Complex.I * (⟪ω, (0 : ℝ)⟫_ℝ : ℂ)) * (Ctilde k ω : ℂ)) =
        fun ω : ℝ ↦ ((‖Ctilde k ω‖ : ℝ) : ℂ) := by ext ω; simp [Real.norm_of_nonneg (hnn k ω)]
    rw [hpt, integral_complex_ofReal, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Measure.volume_eq_prod, integrable_prod_iff hmeas.aestronglyMeasurable]
  simp only [Function.uncurry_apply_pair, Filter.Eventually.of_forall hω, true_and, funext hmode0]
  refine ⟨fun h ↦ h.const_mul (2 * Real.pi)⁻¹, fun h ↦ ?_⟩
  have hmul : (fun k : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖Ctilde k ω‖)) =
      fun k ↦ ∫ ω : ℝ, ‖Ctilde k ω‖ := by ext k; field_simp [h2pi]
  exact hmul ▸ h.const_mul (2 * Real.pi)

/-- Whenever `Ctilde : ℝ^d → ℝ → ℝ` is integrable on `ℝ^d × ℝ`, its temporal Fourier mode
`k ↦ temporalFourierMode Ctilde k τ` is spatially integrable on `ℝ^d` for every lag `τ : ℝ`. -/
theorem integrable_temporalFourierMode_of_integrable (d : ℕ)
    {Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hint : Integrable (Function.uncurry Ctilde))
    (τ : ℝ) :
    Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦
      temporalFourierMode (fun k' ω ↦ (Ctilde k' ω : ℂ)) k τ) := by
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Complex.exp (Complex.I * (⟪p.2, τ⟫_ℝ : ℂ)) * (Ctilde p.1 p.2 : ℂ))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    refine Integrable.bdd_mul (c := 1) hint.ofReal (by fun_prop) (.of_forall fun p ↦ ?_)
    rw [show Complex.I * (⟪p.2, τ⟫_ℝ : ℂ) = (⟪p.2, τ⟫_ℝ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have heq : (fun k : EuclideanSpace ℝ (Fin d) ↦
        temporalFourierMode (fun k' ω ↦ (Ctilde k' ω : ℂ)) k τ) =
      fun k ↦ ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ)) : ℝ) •
        ∫ ω : ℝ, Complex.exp (Complex.I * (⟪ω, τ⟫_ℝ : ℂ)) * (Ctilde k ω : ℂ) := by
    ext k; rw [temporalFourierMode_apply, MeasureTheory.fourierPhysInv_apply]
  exact heq ▸ hprod.integral_prod_left.smul ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ)))

/-! ### 4. Dispersion Scaling Relations for the Harmonic Oscillator -/

/-- Substituting `σ(k) = σ₀ √(A k)`, `ω₀(k) = ω₀ B k`, and `τ_c(k) = τ_c / B k` into `ldhoSpectral`
yields `ldhoDispersedSpectral`. -/
theorem ldhoDispersedSpectral_eq_ldhoSpectral (d : ℕ) (σ₀ ω₀ τc : ℝ)
    (A B : EuclideanSpace ℝ (Fin d) → ℝ) {k : EuclideanSpace ℝ (Fin d)} (hA : 0 ≤ A k) (ω : ℝ) :
    ldhoDispersedSpectral d σ₀ ω₀ τc A B k ω =
      ldhoSpectral (σ₀ * √(A k)) (ω₀ * B k) (τc / B k) ω := by
  rw [ldhoDispersedSpectral_apply, ldhoSpectral_apply, mul_pow, Real.sq_sqrt hA, div_pow, mul_pow]
  ring

/-- Non-negativity of the dispersed harmonic-oscillator spectral density when `0 ≤ A k`. -/
theorem ldhoDispersedSpectral_nonneg (d : ℕ) (σ₀ ω₀ τc : ℝ) (A B : EuclideanSpace ℝ (Fin d) → ℝ)
    {k : EuclideanSpace ℝ (Fin d)} (hA : 0 ≤ A k) (ω : ℝ) :
    0 ≤ ldhoDispersedSpectral d σ₀ ω₀ τc A B k ω := by
  rw [ldhoDispersedSpectral_apply]; positivity

/-- Dispersion scaling of the stiffness-damping product `ω₀(k)² τ_c(k) = ω₀² τ_c B(k)`. -/
theorem ldho_dispersion_omega0_sq_mul_tauc {d : ℕ} (ω₀ τc : ℝ)
    {B : EuclideanSpace ℝ (Fin d) → ℝ} {k : EuclideanSpace ℝ (Fin d)} (hB : B k ≠ 0) :
    (ω₀ * B k) ^ 2 * (τc / B k) = ω₀ ^ 2 * τc * B k := by field_simp [hB]

/-- Algebraic representation `ldhoOmegaD ω₀ τc = √(|4 τc² ω₀² - 1|) / (2 τc)` for `0 < τc`. -/
theorem ldhoOmegaD_eq_sqrt_abs_div (ω₀ : ℝ) {τc : ℝ} (hτc : 0 < τc) :
    ldhoOmegaD ω₀ τc = √(|4 * τc ^ 2 * ω₀ ^ 2 - 1|) / (2 * τc) := by
  have h4 : 0 < 4 * τc ^ 2 := by positivity
  have hsub : ω₀ ^ 2 - 1 / (4 * τc ^ 2) = (4 * τc ^ 2 * ω₀ ^ 2 - 1) / (4 * τc ^ 2) := by
    field_simp [h4.ne']
  have hsq : √(4 * τc ^ 2) = 2 * τc := by
    rw [show 4 * τc ^ 2 = (2 * τc) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [ldhoOmegaD_def, hsub, abs_div, abs_of_pos h4, Real.sqrt_div (abs_nonneg _), hsq]

/-- In the underdamped and critically damped regimes (`1 / 2 ≤ ω₀ * τc`, `0 < τc`),
`ldhoOmegaD ω₀ τc = |√(4 * τc ^ 2 * ω₀ ^ 2 - 1)| / (2 * τc)`. -/
theorem ldhoOmegaD_eq_abs_sqrt_div_of_le {ω₀ τc : ℝ} (hτc : 0 < τc) (hreg : 1 / 2 ≤ ω₀ * τc) :
    ldhoOmegaD ω₀ τc = |√(4 * τc ^ 2 * ω₀ ^ 2 - 1)| / (2 * τc) := by
  have hdisc : 0 ≤ 4 * τc ^ 2 * ω₀ ^ 2 - 1 := by nlinarith
  rw [ldhoOmegaD_eq_sqrt_abs_div ω₀ hτc, abs_of_nonneg hdisc, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Linear dispersion of the damped frequency `ω_d(k) = ω̃_d B(k)` for `0 < τc` and `0 < B k`. -/
theorem ldhoOmegaD_dispersed {d : ℕ} (ω₀ : ℝ) {τc : ℝ} (hτc : 0 < τc)
    {B : EuclideanSpace ℝ (Fin d) → ℝ} {k : EuclideanSpace ℝ (Fin d)} (hB : 0 < B k) :
    ldhoOmegaD (ω₀ * B k) (τc / B k) = ldhoOmegaD ω₀ τc * B k := by
  have hsub : (ω₀ * B k) ^ 2 - 1 / (4 * (τc / B k) ^ 2) =
      (ω₀ ^ 2 - 1 / (4 * τc ^ 2)) * B k ^ 2 := by
    have hτ0 : τc ≠ 0 := hτc.ne'; have hB0 : B k ≠ 0 := hB.ne'; field_simp [hτ0, hB0]
  rw [ldhoOmegaD_def, ldhoOmegaD_def, hsub, abs_mul, abs_of_pos (sq_pos_of_pos hB),
    Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq hB.le]

/-- Wavevector invariance of the dimensionless product `ω_d(k) τ_c(k) = τ̃_c ω̃_d`. -/
theorem ldhoOmegaD_dispersed_mul_tauc {d : ℕ} (ω₀ : ℝ) {τc : ℝ} (hτc : 0 < τc)
    {B : EuclideanSpace ℝ (Fin d) → ℝ} {k : EuclideanSpace ℝ (Fin d)} (hB : 0 < B k) :
    ldhoOmegaD (ω₀ * B k) (τc / B k) * (τc / B k) = τc * ldhoOmegaD ω₀ τc := by
  rw [ldhoOmegaD_dispersed ω₀ hτc hB]; have hB0 : B k ≠ 0 := hB.ne'; field_simp [hB0]

/-- Dispersion scaling of `σ(k)² / (ω₀(k)² τ_c(k)) = (σ₀² / (ω₀² τ_c)) (A(k) / B(k))`. -/
theorem ldho_dispersion_sigma_sq_div {d : ℕ} (σ₀ : ℝ) {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (A : EuclideanSpace ℝ (Fin d) → ℝ) {B : EuclideanSpace ℝ (Fin d) → ℝ}
    {k : EuclideanSpace ℝ (Fin d)} (hB : 0 < B k) :
    (σ₀ ^ 2 * A k) / ((ω₀ * B k) ^ 2 * (τc / B k)) = (σ₀ ^ 2 / (ω₀ ^ 2 * τc)) * (A k / B k) := by
  have hω0 : ω₀ ≠ 0 := hω₀.ne'; have hτ0 : τc ≠ 0 := hτc.ne'; have hB0 : B k ≠ 0 := hB.ne'
  field_simp [hω0, hτ0, hB0]

/-- Wavevector invariance of the damping regime product `ω₀(k) τ_c(k) = ω₀ τ_c`. -/
theorem ldho_dispersion_regime_product {d : ℕ} (ω₀ τc : ℝ)
    {B : EuclideanSpace ℝ (Fin d) → ℝ} {k : EuclideanSpace ℝ (Fin d)} (hB : 0 < B k) :
    (ω₀ * B k) * (τc / B k) = ω₀ * τc := by
  have hB0 : B k ≠ 0 := hB.ne'; field_simp [hB0]

end Papers.arxiv_2302_09580
