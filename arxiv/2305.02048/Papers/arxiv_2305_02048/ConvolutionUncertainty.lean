module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Fahlaoui, Hakim Monaim, "General
   One-dimensional Clifford Fourier Transform and Application to Probability Theory",
   arXiv:2305.02048, https://arxiv.org/abs/2305.02048. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02048.Transform
import PaperLib.Analysis.RadonTransform.PaleyWiener
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Clifford Convolution, Riemann–Lebesgue Lemma, and Szőkefalvi-Nagy Inequality

This module formalizes the remaining results of Section 3 (`Eq. (19)–(24)`) of Said Fahlaoui and
Hakim Monaim, *General One-dimensional Clifford Fourier Transform and Application to Probability
Theory*, `arXiv:2305.02048`:

* `Papers.«arxiv-2305.02048».cliffConv`: Definition 3.2 (`Eq. (19)`), the one-dimensional
  Clifford convolution `(f * g)(y) = ∫_ℝ f(x) g(y - x) dx`.
* `Papers.«arxiv-2305.02048».integrable_cliffConv` and `Papers.«arxiv-2305.02048».cft1D_cliffConv`:
  Proposition 3.3 (`Eq. (20)`), the 1DCFT convolution formula
  `ℱ^μ(f * g)(ξ) = ∑ Σ, ℱ^μ(f e_Σ)(ξ) ℱ^μ(g_Σ)(ξ)`.
* `Papers.«arxiv-2305.02048».continuous_cft1D`, `Papers.«arxiv-2305.02048».tendsto_cft1D_cocompact`,
  `Papers.«arxiv-2305.02048».cft1D_injective_ae`, and
  `Papers.«arxiv-2305.02048».cft1D_injective_of_continuous`: Lemma 3.4, mapping `L¹(ℝ, Cℓ(p, q))`
  injectively into `C₀(ℝ, Cℓ(p, q))`.
* `Papers.«arxiv-2305.02048».szokefalvi_nagy_inequality`: Theorem 3.5 (`Eq. (23)–(24)`),
  Szőkefalvi-Nagy's inequality `|f(x)|² ≤ ‖f‖₂ ‖f'‖₂`.
-/

public section

namespace Papers.arxiv_2305_02048

open scoped FourierTransform InnerProductSpace

private noncomputable def mulLeftCLM' {p q : ℕ}
    (c : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ]
      CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (LinearMap.mulLeft ℝ c).toContinuousLinearMap

private theorem mulLeftCLM'_apply {p q : ℕ}
    (c x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    mulLeftCLM' c x = c * x := rfl

private noncomputable def mulRightCLM' {p q : ℕ}
    (c : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ]
      CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (LinearMap.mulRight ℝ c).toContinuousLinearMap

private theorem mulRightCLM'_apply {p q : ℕ}
    (c x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    mulRightCLM' c x = x * c := rfl

private noncomputable def cliffCoordCLM' {p q : ℕ} (s : Finset (Fin (p + q))) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ] ℝ :=
  ((bladeBasis p q).coord s).toContinuousLinearMap

private noncomputable def algebraMapCLM' (p q : ℕ) :
    ℝ →L[ℝ] CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (Algebra.linearMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))).toContinuousLinearMap

private noncomputable def complexLiftMuCLM' {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    ℂ →L[ℝ] CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (complexLiftMu μ).toContinuousLinearMap

private theorem integrable_finset_sum' {ι E : Type*} [NormedAddCommGroup E]
    (S : Finset ι) (g : ι → ℝ → E) (hg : ∀ i ∈ S, MeasureTheory.Integrable (g i)) :
    MeasureTheory.Integrable (fun x : ℝ ↦ ∑ i ∈ S, g i x) := by
  classical
  revert hg
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert a S ha ih =>
    intro hg
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (g : ι → ℝ → E) (hg : ∀ i ∈ S, MeasureTheory.Integrable (g i)) :
    (∫ x : ℝ, ∑ i ∈ S, g i x) = ∑ i ∈ S, ∫ x : ℝ, g i x := by
  classical
  revert hg
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert a S ha ih =>
    intro hg
    have ha_int := hg a (Finset.mem_insert_self a S)
    have hS_int : ∀ i ∈ S, MeasureTheory.Integrable (g i) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add ha_int (integrable_finset_sum' S g hS_int), ih hS_int]

private theorem integrable_cliff_iff_coord' {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)} :
    MeasureTheory.Integrable f ↔
      ∀ s : Finset (Fin (p + q)), MeasureTheory.Integrable (fun x ↦ cliffCoord p q (f x) s) := by
  refine ⟨fun hf s ↦ (cliffCoordCLM' s).integrable_comp hf, fun hs ↦ ?_⟩
  have hsum : MeasureTheory.Integrable
      (fun x ↦ ∑ s : Finset (Fin (p + q)), cliffCoord p q (f x) s • blade p q s) :=
    integrable_finset_sum' Finset.univ _ fun s _ ↦ (hs s).smul_const (blade p q s)
  exact hsum.congr (Filter.Eventually.of_forall fun x ↦ sum_cliffCoord_smul_blade p q (f x))

private theorem norm_cexpMu_mul_le {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    ∃ K : ℝ, 0 < K ∧ ∀ θ : ℝ, ‖cexpMu μ θ‖ ≤ K := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_mul_cliffModulus p q
  refine ⟨C * (1 + cliffModulus p q μ),
    mul_pos hC0 (add_pos_of_pos_of_nonneg zero_lt_one (cliffModulus_nonneg p q μ)), fun θ ↦ ?_⟩
  have h3 : cliffModulus p q (cexpMu μ θ) ≤ 1 + cliffModulus p q μ := by
    calc
      cliffModulus p q (cexpMu μ θ)
        ≤ |Real.cos θ| + |Real.sin θ| * cliffModulus p q μ := cliffModulus_cexpMu_le p q μ θ
      _ ≤ 1 + 1 * cliffModulus p q μ :=
            add_le_add (Real.abs_cos_le_one _)
              (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (cliffModulus_nonneg p q μ))
      _ = 1 + cliffModulus p q μ := by ring
  exact le_trans (hC _) (mul_le_mul_of_nonneg_left h3 (le_of_lt hC0))

/-! ### Definition 3.2 & Proposition 3.3: Clifford Convolution and Convolution Theorem -/

/-- The one-dimensional Clifford convolution of two `Cℓ(p, q)`-valued functions
`(f * g)(y) = ∫ x, f x * g (y - x)` (Definition 3.2, Eq. (19)). -/
@[expose] noncomputable def cliffConv {p q : ℕ}
    (f g : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) (y : ℝ) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  ∫ x : ℝ, f x * g (y - x)

/-- Unfolding lemma for `cliffConv`. -/
theorem cliffConv_def {p q : ℕ}
    (f g : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) (y : ℝ) :
    cliffConv f g y = ∫ x : ℝ, f x * g (y - x) := rfl

private theorem measurePreserving_shear_sub :
    MeasureTheory.MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 - p.1))
      (MeasureTheory.volume.prod MeasureTheory.volume)
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 - p.1)
  have hφ : Measurable φ := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
  refine ⟨hφ, ?_⟩
  refine (MeasureTheory.Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have hrhs : MeasureTheory.volume s * MeasureTheory.volume t =
      ∫⁻ x : ℝ, MeasureTheory.volume (Prod.mk x ⁻¹' (s ×ˢ t)) := by
    rw [← MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.prod_apply (hs.prod ht)]
  rw [MeasureTheory.Measure.map_apply hφ (hs.prod ht),
    MeasureTheory.Measure.prod_apply (hφ (hs.prod ht)), hrhs]
  refine MeasureTheory.lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · have hpre : Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ t)) = (fun y : ℝ ↦ y + (-x)) ⁻¹' t := by
      ext y
      simp [φ, hx, sub_eq_add_neg]
    have hsect : Prod.mk x ⁻¹' (s ×ˢ t) = t := by
      ext y
      simp [hx]
    rw [hpre, hsect]
    exact MeasureTheory.measure_preimage_add_right MeasureTheory.volume (-x) t
  · have hpre : Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ t)) = ∅ := by
      ext y
      simp [φ, hx]
    have hsect : Prod.mk x ⁻¹' (s ×ˢ t) = ∅ := by
      ext y
      simp [hx]
    rw [hpre, hsect]

private theorem integrable_real_prod_sub {A B : ℝ → ℝ}
    (hA : MeasureTheory.Integrable A) (hB : MeasureTheory.Integrable B) :
    MeasureTheory.Integrable (fun z : ℝ × ℝ ↦ A z.1 * B (z.2 - z.1))
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
  measurePreserving_shear_sub.integrable_comp_of_integrable (hA.mul_prod hB)

private noncomputable def realConv (A B : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x : ℝ, A x * B (y - x)

private theorem integrable_realConv {A B : ℝ → ℝ}
    (hA : MeasureTheory.Integrable A) (hB : MeasureTheory.Integrable B) :
    MeasureTheory.Integrable (realConv A B) :=
  (integrable_real_prod_sub hA hB).swap.integral_prod_left

private theorem fourier_realConv {A B : ℝ → ℝ}
    (hA : MeasureTheory.Integrable A) (hB : MeasureTheory.Integrable B) (w : ℝ) :
    𝓕 (fun y : ℝ ↦ (realConv A B y : ℂ)) w =
      𝓕 (fun x : ℝ ↦ (A x : ℂ)) w * 𝓕 (fun u : ℝ ↦ (B u : ℂ)) w := by
  have hprod : MeasureTheory.Integrable (fun z : ℝ × ℝ ↦ A z.1 * B (z.2 - z.1))
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    integrable_real_prod_sub hA hB
  have hprodC : MeasureTheory.Integrable
      (fun z : ℝ × ℝ ↦ 𝐞 (-⟪z.1, w⟫_ℝ) • ((A z.2 * B (z.1 - z.2) : ℝ) : ℂ))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    refine hprod.swap.norm.mono' ?_ ?_
    · have hcont : Continuous (fun z : ℝ × ℝ ↦ (𝐞 (-⟪z.1, w⟫_ℝ) : ℂ)) := by
        have h1 : ∀ z : ℝ × ℝ,
            (𝐞 (-⟪z.1, w⟫_ℝ) : ℂ) = Complex.exp (↑(2 * Real.pi * -⟪z.1, w⟫_ℝ) * Complex.I) :=
          fun z ↦ Real.fourierChar_apply _
        simp_rw [h1]
        fun_prop
      exact hcont.aestronglyMeasurable.smul hprod.swap.ofReal.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z ↦ ?_
      rw [show ∀ (c : Circle) (w₀ : ℂ), c • w₀ = (c : ℂ) * w₀ from fun _ _ ↦ rfl,
        norm_mul, Real.fourierChar_apply, Complex.norm_exp]
      simp
  have hae :
      (fun y : ℝ ↦ 𝐞 (-⟪y, w⟫_ℝ) • (realConv A B y : ℂ)) =ᵐ[MeasureTheory.volume]
      fun y : ℝ ↦ ∫ x : ℝ, 𝐞 (-⟪y, w⟫_ℝ) • ((A x * B (y - x) : ℝ) : ℂ) := by
    refine hprod.prod_left_ae.mono fun y hy ↦ ?_
    dsimp only
    rw [realConv, Circle.smul_def]
    change (𝐞 (-⟪y, w⟫_ℝ) : ℂ) * Complex.ofRealCLM (∫ x : ℝ, A x * B (y - x)) =
      ∫ x : ℝ, (𝐞 (-⟪y, w⟫_ℝ) : ℂ) * Complex.ofRealCLM (A x * B (y - x))
    rw [← Complex.ofRealCLM.integral_comp_comm hy, ← MeasureTheory.integral_const_mul]
  rw [Real.fourier_eq, MeasureTheory.integral_congr_ae hae,
    MeasureTheory.integral_integral_swap hprodC]
  have hinner :
      (fun x : ℝ ↦ ∫ y : ℝ, 𝐞 (-⟪y, w⟫_ℝ) • ((A x * B (y - x) : ℝ) : ℂ)) =
      fun x : ℝ ↦ (𝐞 (-⟪x, w⟫_ℝ) • (A x : ℂ)) *
        ∫ u : ℝ, 𝐞 (-⟪u, w⟫_ℝ) • (B u : ℂ) := by
    ext x
    have hshift :
        (∫ y : ℝ, 𝐞 (-⟪y, w⟫_ℝ) • ((A x * B (y - x) : ℝ) : ℂ)) =
        ∫ u : ℝ, 𝐞 (-⟪u + x, w⟫_ℝ) • ((A x * B u : ℝ) : ℂ) := by
      have hs := MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume)
        (fun u : ℝ ↦ 𝐞 (-⟪u + x, w⟫_ℝ) • ((A x * B u : ℝ) : ℂ)) x
      simpa [sub_add_cancel] using hs
    rw [hshift, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    change (𝐞 (-⟪u + x, w⟫_ℝ) : ℂ) * ↑(A x * B u) =
      ((𝐞 (-⟪x, w⟫_ℝ) : ℂ) * ↑(A x)) * ((𝐞 (-⟪u, w⟫_ℝ) : ℂ) * ↑(B u))
    rw [Real.fourierChar_apply (-⟪u + x, w⟫_ℝ), Real.fourierChar_apply (-⟪x, w⟫_ℝ),
      Real.fourierChar_apply (-⟪u, w⟫_ℝ)]
    have hexp :
        Complex.exp (↑(2 * Real.pi * -⟪u + x, w⟫_ℝ) * Complex.I) =
        Complex.exp (↑(2 * Real.pi * -⟪x, w⟫_ℝ) * Complex.I) *
          Complex.exp (↑(2 * Real.pi * -⟪u, w⟫_ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      rw [RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply,
        conj_trivial, conj_trivial, conj_trivial]
      push_cast
      ring
    rw [hexp, Complex.ofReal_mul (A x) (B u), mul_mul_mul_comm]
  rw [hinner, MeasureTheory.integral_mul_const, Real.fourier_eq, Real.fourier_eq]

/-- The Clifford convolution of two integrable functions is integrable on `ℝ`. -/
theorem integrable_cliffConv {p q : ℕ}
    {f g : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g) :
    MeasureTheory.Integrable (cliffConv f g) := by
  have hfs : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.Integrable (fun x ↦ cliffCoord p q (f x) s) :=
    integrable_cliff_iff_coord'.mp hf
  have hgs : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.Integrable (fun x ↦ cliffCoord p q (g x) s) :=
    integrable_cliff_iff_coord'.mp hg
  have hsum_int : MeasureTheory.Integrable
      (fun y : ℝ ↦ ∑ s₁ : Finset (Fin (p + q)), ∑ s₂ : Finset (Fin (p + q)),
        realConv (fun x ↦ cliffCoord p q (f x) s₁) (fun u ↦ cliffCoord p q (g u) s₂) y •
          (blade p q s₁ * blade p q s₂)) := by
    refine integrable_finset_sum' Finset.univ _ fun s₁ _ ↦ ?_
    refine integrable_finset_sum' Finset.univ _ fun s₂ _ ↦ ?_
    exact (integrable_realConv (hfs s₁) (hgs s₂)).smul_const _
  have hae : ∀ᵐ y ∂MeasureTheory.volume, ∀ s₁ s₂ : Finset (Fin (p + q)),
      MeasureTheory.Integrable
        (fun x : ℝ ↦ cliffCoord p q (f x) s₁ * cliffCoord p q (g (y - x)) s₂) := by
    rw [Filter.eventually_all]
    intro s₁
    rw [Filter.eventually_all]
    intro s₂
    exact (integrable_real_prod_sub (hfs s₁) (hgs s₂)).prod_left_ae
  refine hsum_int.congr (hae.mono fun y hy ↦ ?_)
  dsimp only
  rw [cliffConv_def]
  have hpoint :
      (fun x : ℝ ↦ f x * g (y - x)) =
      fun x : ℝ ↦ ∑ s₁ : Finset (Fin (p + q)), ∑ s₂ : Finset (Fin (p + q)),
        (cliffCoord p q (f x) s₁ * cliffCoord p q (g (y - x)) s₂) •
          (blade p q s₁ * blade p q s₂) := by
    ext x
    conv_lhs =>
      rw [← sum_cliffCoord_smul_blade p q (f x), ← sum_cliffCoord_smul_blade p q (g (y - x))]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [smul_mul_smul_comm]
  rw [hpoint, integral_finset_sum' Finset.univ _ fun s₁ _ ↦
    integrable_finset_sum' Finset.univ _ fun s₂ _ ↦ (hy s₁ s₂).smul_const _]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [integral_finset_sum' Finset.univ _ fun s₂ _ ↦ (hy s₁ s₂).smul_const _]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  rw [realConv, integral_smul_const]

/-- Convolution theorem for the 1DCFT (Proposition 3.3, Eq. (20)):
`ℱ^μ(f * g)(ξ) = ∑ Σ, ℱ^μ(f e_Σ)(ξ) ℱ^μ(g_Σ)(ξ)`. -/
theorem cft1D_cliffConv {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f g : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g) (ξ : ℝ) :
    cft1D μ (cliffConv f g) ξ =
      ∑ s : Finset (Fin (p + q)),
        cft1D μ (fun x ↦ f x * blade p q s) ξ *
          cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (cliffCoord p q (g x) s)) ξ := by
  have hfs : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.Integrable (fun x ↦ cliffCoord p q (f x) s) :=
    integrable_cliff_iff_coord'.mp hf
  have hgs : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.Integrable (fun x ↦ cliffCoord p q (g x) s) :=
    integrable_cliff_iff_coord'.mp hg
  obtain ⟨K, _, hK⟩ := norm_cexpMu_mul_le μ
  have hae : ∀ᵐ y ∂MeasureTheory.volume, ∀ s₁ s₂ : Finset (Fin (p + q)),
      MeasureTheory.Integrable
        (fun x : ℝ ↦ cliffCoord p q (f x) s₁ * cliffCoord p q (g (y - x)) s₂) := by
    rw [Filter.eventually_all]
    intro s₁
    rw [Filter.eventually_all]
    intro s₂
    exact (integrable_real_prod_sub (hfs s₁) (hgs s₂)).prod_left_ae
  have hae_conv :
      (fun y : ℝ ↦ cliffConv f g y * cexpMu μ (y * ξ)) =ᵐ[MeasureTheory.volume]
      fun y : ℝ ↦ ∑ s₁ : Finset (Fin (p + q)), ∑ s₂ : Finset (Fin (p + q)),
        mulRightCLM' ((blade p q s₁ * blade p q s₂) * cexpMu μ (y * ξ))
          (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (realConv (fun x ↦ cliffCoord p q (f x) s₁)
              (fun u ↦ cliffCoord p q (g u) s₂) y)) := by
    refine hae.mono fun y hy ↦ ?_
    dsimp only
    rw [cliffConv_def]
    have hpoint :
        (fun x : ℝ ↦ f x * g (y - x)) =
        fun x : ℝ ↦ ∑ s₁ : Finset (Fin (p + q)), ∑ s₂ : Finset (Fin (p + q)),
          (cliffCoord p q (f x) s₁ * cliffCoord p q (g (y - x)) s₂) •
            (blade p q s₁ * blade p q s₂) := by
      ext x
      conv_lhs =>
        rw [← sum_cliffCoord_smul_blade p q (f x), ← sum_cliffCoord_smul_blade p q (g (y - x))]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      rw [smul_mul_smul_comm]
    rw [hpoint, integral_finset_sum' Finset.univ _ fun s₁ _ ↦
        integrable_finset_sum' Finset.univ _ fun s₂ _ ↦ (hy s₁ s₂).smul_const _,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [integral_finset_sum' Finset.univ _ fun s₂ _ ↦ (hy s₁ s₂).smul_const _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [integral_smul_const, realConv, mulRightCLM'_apply, Algebra.smul_def,
      mul_assoc]
  have hterm_int : ∀ s₁ s₂ : Finset (Fin (p + q)),
      MeasureTheory.Integrable
        (fun y : ℝ ↦ mulRightCLM' ((blade p q s₁ * blade p q s₂) * cexpMu μ (y * ξ))
          (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (realConv (fun x ↦ cliffCoord p q (f x) s₁)
              (fun u ↦ cliffCoord p q (g u) s₂) y))) := by
    intro s₁ s₂
    have hrc := integrable_realConv (hfs s₁) (hgs s₂)
    obtain ⟨C1, hC1, h1⟩ := exists_norm_le_mul_cliffModulus p q
    obtain ⟨C2, hC2, h2⟩ := exists_cliffModulus_le_mul_norm p q
    refine (((algebraMapCLM' p q).integrable_comp hrc).norm.const_mul
      (C1 * C2 * ‖blade p q s₁ * blade p q s₂‖ * K)).mono' ?_ ?_
    · have hcont : Continuous
          (fun y : ℝ ↦ (blade p q s₁ * blade p q s₂) * cexpMu μ (y * ξ)) := by
        simp only [cexpMu_def]
        fun_prop
      exact ((algebraMapCLM' p q).integrable_comp hrc).aestronglyMeasurable.mul
        hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      rw [mulRightCLM'_apply]
      calc
        ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (realConv (fun x ↦ cliffCoord p q (f x) s₁)
              (fun u ↦ cliffCoord p q (g u) s₂) y) *
            ((blade p q s₁ * blade p q s₂) * cexpMu μ (y * ξ))‖
          ≤ ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
              (realConv (fun x ↦ cliffCoord p q (f x) s₁)
                (fun u ↦ cliffCoord p q (g u) s₂) y)‖ *
              ‖(blade p q s₁ * blade p q s₂) * cexpMu μ (y * ξ)‖ := norm_mul_le _ _
        _ ≤ ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
              (realConv (fun x ↦ cliffCoord p q (f x) s₁)
                (fun u ↦ cliffCoord p q (g u) s₂) y)‖ *
              (‖blade p q s₁ * blade p q s₂‖ * K) :=
              mul_le_mul_of_nonneg_left
                (le_trans (norm_mul_le _ _)
                  (mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)))
                (norm_nonneg _)
        _ ≤ C1 * C2 * ‖blade p q s₁ * blade p q s₂‖ * K *
              ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
                (realConv (fun x ↦ cliffCoord p q (f x) s₁)
                  (fun u ↦ cliffCoord p q (g u) s₂) y)‖ := by
              have hC12 : 1 ≤ C1 * C2 := by
                have h10 := h1 (1 : CliffordAlgebra (TauCeti.realCliffordForm p q))
                have h20 := h2 (1 : CliffordAlgebra (TauCeti.realCliffordForm p q))
                have hone_mod : cliffModulus p q
                    (1 : CliffordAlgebra (TauCeti.realCliffordForm p q)) = 1 := by
                  rw [← blade_empty, cliffModulus_blade]
                rw [hone_mod, mul_one, norm_one] at h10
                rw [hone_mod, norm_one, mul_one] at h20
                nlinarith
              have hnn : 0 ≤ ‖blade p q s₁ * blade p q s₂‖ *
                  ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
                    (realConv (fun x ↦ cliffCoord p q (f x) s₁)
                      (fun u ↦ cliffCoord p q (g u) s₂) y)‖ * K := by positivity
              nlinarith
  rw [cft1D_def, MeasureTheory.integral_congr_ae hae_conv,
    integral_finset_sum' Finset.univ _ fun s₁ _ ↦
      integrable_finset_sum' Finset.univ _ fun s₂ _ ↦ hterm_int s₁ s₂]
  have hrhs_expand :
      (∑ s₂ : Finset (Fin (p + q)),
        cft1D μ (fun x ↦ f x * blade p q s₂) ξ *
          cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (cliffCoord p q (g x) s₂)) ξ) =
      ∑ s₁ : Finset (Fin (p + q)), ∑ s₂ : Finset (Fin (p + q)),
        (blade p q s₁ * blade p q s₂) *
          (cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (cliffCoord p q (f x) s₁)) ξ *
          cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (cliffCoord p q (g x) s₂)) ξ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    have hf_split :
        cft1D μ (fun x ↦ f x * blade p q s₂) ξ =
        ∑ s₁ : Finset (Fin (p + q)),
          (blade p q s₁ * blade p q s₂) *
            cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
              (cliffCoord p q (f x) s₁)) ξ := by
      have hint_s₁ : ∀ s₁ : Finset (Fin (p + q)),
          MeasureTheory.Integrable
            (fun x : ℝ ↦
              algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
                (cliffCoord p q (f x) s₁) * cexpMu μ (x * ξ)) := by
        intro s₁
        refine (((algebraMapCLM' p q).integrable_comp (hfs s₁)).norm.const_mul K).mono' ?_ ?_
        · have hcont : Continuous (fun x : ℝ ↦ cexpMu μ (x * ξ)) := by
            simp only [cexpMu_def]
            fun_prop
          exact ((algebraMapCLM' p q).integrable_comp (hfs s₁)).aestronglyMeasurable.mul
            hcont.aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun x ↦ ?_
          calc
            ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
                (cliffCoord p q (f x) s₁) * cexpMu μ (x * ξ)‖
              ≤ ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
                  (cliffCoord p q (f x) s₁)‖ * ‖cexpMu μ (x * ξ)‖ := norm_mul_le _ _
            _ ≤ ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
                  (cliffCoord p q (f x) s₁)‖ * K :=
                  mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)
            _ = K * ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
                  (cliffCoord p q (f x) s₁)‖ := by ring
      have hpoint_f :
          (fun x : ℝ ↦ (f x * blade p q s₂) * cexpMu μ (x * ξ)) =
          fun x : ℝ ↦ ∑ s₁ : Finset (Fin (p + q)),
            mulLeftCLM' (blade p q s₁ * blade p q s₂)
              (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
                (cliffCoord p q (f x) s₁) * cexpMu μ (x * ξ)) := by
        ext x
        conv_lhs => rw [← sum_cliffCoord_smul_blade p q (f x)]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
        rw [mulLeftCLM'_apply, Algebra.smul_def,
          Algebra.commutes (cliffCoord p q (f x) s₁) (blade p q s₁),
          mul_assoc, mul_assoc, ← mul_assoc (algebraMap ℝ _ _),
          Algebra.commutes (cliffCoord p q (f x) s₁) (blade p q s₂),
          mul_assoc, mul_assoc]
      rw [cft1D_def, hpoint_f,
        integral_finset_sum' Finset.univ _ fun s₁ _ ↦
          (mulLeftCLM' (blade p q s₁ * blade p q s₂)).integrable_comp (hint_s₁ s₁)]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [(mulLeftCLM' (blade p q s₁ * blade p q s₂)).integral_comp_comm (hint_s₁ s₁),
        mulLeftCLM'_apply, cft1D_def]
    rw [hf_split, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [mul_assoc]
  rw [hrhs_expand]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [integral_finset_sum' Finset.univ _ fun s₂ _ ↦ hterm_int s₁ s₂]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  have hrc := integrable_realConv (hfs s₁) (hgs s₂)
  have hint_rc : MeasureTheory.Integrable
      (fun y : ℝ ↦
        algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
          (realConv (fun x ↦ cliffCoord p q (f x) s₁)
            (fun u ↦ cliffCoord p q (g u) s₂) y) * cexpMu μ (y * ξ)) := by
    refine (((algebraMapCLM' p q).integrable_comp hrc).norm.const_mul K).mono' ?_ ?_
    · have hcont : Continuous (fun y : ℝ ↦ cexpMu μ (y * ξ)) := by
        simp only [cexpMu_def]
        fun_prop
      exact ((algebraMapCLM' p q).integrable_comp hrc).aestronglyMeasurable.mul
        hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      calc
        ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (realConv (fun x ↦ cliffCoord p q (f x) s₁)
              (fun u ↦ cliffCoord p q (g u) s₂) y) * cexpMu μ (y * ξ)‖
          ≤ ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
              (realConv (fun x ↦ cliffCoord p q (f x) s₁)
                (fun u ↦ cliffCoord p q (g u) s₂) y)‖ * ‖cexpMu μ (y * ξ)‖ := norm_mul_le _ _
        _ ≤ ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
              (realConv (fun x ↦ cliffCoord p q (f x) s₁)
                (fun u ↦ cliffCoord p q (g u) s₂) y)‖ * K :=
              mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)
        _ = K * ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
              (realConv (fun x ↦ cliffCoord p q (f x) s₁)
                (fun u ↦ cliffCoord p q (g u) s₂) y)‖ := by ring
  have hcomm :
      (blade p q s₁ * blade p q s₂) *
        (∫ x : ℝ,
          algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (realConv (fun x ↦ cliffCoord p q (f x) s₁)
              (fun u ↦ cliffCoord p q (g u) s₂) x) * cexpMu μ (x * ξ)) =
      ∫ x : ℝ,
        (blade p q s₁ * blade p q s₂) *
          (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (realConv (fun x ↦ cliffCoord p q (f x) s₁)
              (fun u ↦ cliffCoord p q (g u) s₂) x) * cexpMu μ (x * ξ)) :=
    ((mulLeftCLM' (blade p q s₁ * blade p q s₂)).integral_comp_comm hint_rc).symm
  have hterm_eq :
      (∫ y : ℝ, mulRightCLM' ((blade p q s₁ * blade p q s₂) * cexpMu μ (y * ξ))
        (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
          (realConv (fun x ↦ cliffCoord p q (f x) s₁)
            (fun u ↦ cliffCoord p q (g u) s₂) y))) =
      (blade p q s₁ * blade p q s₂) *
        cft1D μ (fun y : ℝ ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
          (realConv (fun x ↦ cliffCoord p q (f x) s₁)
            (fun u ↦ cliffCoord p q (g u) s₂) y)) ξ := by
    rw [cft1D_def, hcomm]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [mulRightCLM'_apply, ← mul_assoc,
      Algebra.commutes (realConv (fun x ↦ cliffCoord p q (f x) s₁)
        (fun u ↦ cliffCoord p q (g u) s₂) y) (blade p q s₁ * blade p q s₂),
      mul_assoc]
  rw [hterm_eq, cft1D_real_eq_complexLiftMu_fourier μ hrc ξ,
    cft1D_real_eq_complexLiftMu_fourier μ (hfs s₁) ξ,
    cft1D_real_eq_complexLiftMu_fourier μ (hgs s₂) ξ,
    fourier_realConv (hfs s₁) (hgs s₂), complexLiftMu_mul hμ]

/-! ### Lemma 3.4: Riemann–Lebesgue Lemma and Injectivity of 1DCFT -/

private theorem continuous_finset_sum' {ι α M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) (g : ι → α → M) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
  | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a S)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem tendsto_finset_sum_zero' {ι α M : Type*}
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) (l : Filter α) (g : ι → α → M)
    (hg : ∀ i ∈ s, Filter.Tendsto (g i) l (nhds 0)) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, g i a) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
  | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      simpa using (hg a (Finset.mem_insert_self a S)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem continuous_fourier_ofReal {g : ℝ → ℝ} (hg : MeasureTheory.Integrable g) :
    Continuous (𝓕 (fun x : ℝ ↦ (g x : ℂ))) := by
  have heq : (𝓕 (fun x : ℝ ↦ (g x : ℂ))) =
      fun w : ℝ ↦ ∫ x : ℝ, 𝐞 (-⟪x, w⟫_ℝ) • (g x : ℂ) := by
    ext w
    exact Real.fourier_eq _ w
  rw [heq]
  refine MeasureTheory.continuous_of_dominated
    (bound := fun x : ℝ ↦ ‖g x‖) ?_ ?_ hg.norm ?_
  · intro w
    have hcont : Continuous (fun x : ℝ ↦ (𝐞 (-⟪x, w⟫_ℝ) : ℂ)) := by
      have h1 : ∀ x : ℝ,
          (𝐞 (-⟪x, w⟫_ℝ) : ℂ) = Complex.exp (↑(2 * Real.pi * -⟪x, w⟫_ℝ) * Complex.I) :=
        fun x ↦ Real.fourierChar_apply _
      simp_rw [h1]
      fun_prop
    exact hcont.aestronglyMeasurable.smul hg.ofReal.aestronglyMeasurable
  · intro w
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [show ∀ (c : Circle) (w₀ : ℂ), c • w₀ = (c : ℂ) * w₀ from fun _ _ ↦ rfl,
      norm_mul, Real.fourierChar_apply, Complex.norm_exp]
    simp
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have hcont : Continuous (fun w : ℝ ↦ (𝐞 (-⟪x, w⟫_ℝ) : ℂ)) := by
      have h1 : ∀ w : ℝ,
          (𝐞 (-⟪x, w⟫_ℝ) : ℂ) = Complex.exp (↑(2 * Real.pi * -⟪x, w⟫_ℝ) * Complex.I) :=
        fun w ↦ Real.fourierChar_apply _
      simp_rw [h1]
      fun_prop
    exact hcont.smul continuous_const

/-- Continuity of the 1DCFT of an integrable `Cℓ(p, q)`-valued function (Lemma 3.4, part 1). -/
theorem continuous_cft1D {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) :
    Continuous (cft1D μ f) := by
  have hfun : cft1D μ f = fun ξ : ℝ ↦ ∑ s : Finset (Fin (p + q)),
      mulLeftCLM' (blade p q s)
        (complexLiftMuCLM' μ
          (𝓕 (fun x : ℝ ↦ (cliffCoord p q (f x) s : ℂ)) (-(ξ / (2 * Real.pi))))) := by
    ext ξ
    rw [cft1D_eq_sum_blade μ hf ξ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [cft1D_real_eq_complexLiftMu_fourier μ (integrable_cliff_iff_coord'.mp hf s) ξ]
    rfl
  rw [hfun]
  refine continuous_finset_sum' Finset.univ _ fun s _ ↦ ?_
  exact (mulLeftCLM' (blade p q s)).continuous.comp
    ((complexLiftMuCLM' μ).continuous.comp
      ((continuous_fourier_ofReal (integrable_cliff_iff_coord'.mp hf s)).comp
        (continuous_neg.comp (continuous_id.div_const _))))

/-- Riemann–Lebesgue lemma for the 1DCFT: `ℱ^μ(f)(ξ) → 0` as `|ξ| → ∞` (Lemma 3.4, part 2). -/
theorem tendsto_cft1D_cocompact {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) :
    Filter.Tendsto (cft1D μ f) (Filter.cocompact ℝ) (nhds 0) := by
  have hfun : cft1D μ f = fun ξ : ℝ ↦ ∑ s : Finset (Fin (p + q)),
      mulLeftCLM' (blade p q s)
        (complexLiftMuCLM' μ
          (𝓕 (fun x : ℝ ↦ (cliffCoord p q (f x) s : ℂ)) (-(ξ / (2 * Real.pi))))) := by
    ext ξ
    rw [cft1D_eq_sum_blade μ hf ξ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [cft1D_real_eq_complexLiftMu_fourier μ (integrable_cliff_iff_coord'.mp hf s) ξ]
    rfl
  rw [hfun]
  refine tendsto_finset_sum_zero' Finset.univ _ _ fun s _ ↦ ?_
  have htend_scale : Filter.Tendsto (fun ξ : ℝ ↦ -(ξ / (2 * Real.pi)))
      (Filter.cocompact ℝ) (Filter.cocompact ℝ) := by
    have heq : (fun ξ : ℝ ↦ -(ξ / (2 * Real.pi))) =
        (Homeomorph.mulLeft₀ (-(2 * Real.pi)⁻¹) (by simp [Real.pi_ne_zero])) := by
      ext ξ
      simp [div_eq_mul_inv, mul_comm]
    rw [heq]
    exact (Homeomorph.mulLeft₀ (-(2 * Real.pi)⁻¹)
      (by simp [Real.pi_ne_zero])).isClosedEmbedding.tendsto_cocompact
  have hrl := (Real.zero_at_infty_fourier
    (fun x : ℝ ↦ (cliffCoord p q (f x) s : ℂ))).comp htend_scale
  have hcomp := (((mulLeftCLM' (blade p q s)).continuous.comp
    (complexLiftMuCLM' μ).continuous).tendsto 0).comp hrl
  rw [Function.comp_apply, map_zero, map_zero] at hcomp
  exact hcomp

/-- When `μ² = -1`, the complex sub-plane embedding `complexLiftMu μ : ℂ →ₗ[ℝ] Cℓ(p, q)`
is injective. -/
theorem complexLiftMu_injective {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1) :
    Function.Injective (complexLiftMu μ) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hz' : z.re • (1 : CliffordAlgebra (TauCeti.realCliffordForm p q)) + z.im • μ = 0 := by
    simpa [complexLiftMu_apply, Algebra.algebraMap_eq_smul_one] using hz
  have hmul : z.re • μ - z.im • (1 : CliffordAlgebra (TauCeti.realCliffordForm p q)) = 0 := by
    have h1 := congrArg (fun x ↦ x * μ) hz'
    simp only [add_mul, smul_mul_assoc, one_mul, hμ, smul_neg, zero_mul, ← sub_eq_add_neg] at h1
    exact h1
  have hsq_zero : (z.re ^ 2 + z.im ^ 2) •
      (1 : CliffordAlgebra (TauCeti.realCliffordForm p q)) = 0 := by
    have hcomb : z.re • (z.re • (1 : CliffordAlgebra (TauCeti.realCliffordForm p q)) + z.im • μ) -
        z.im • (z.re • μ - z.im • (1 : CliffordAlgebra (TauCeti.realCliffordForm p q))) = 0 := by
      rw [hz', hmul, smul_zero, smul_zero, sub_self]
    calc
      (z.re ^ 2 + z.im ^ 2) • (1 : CliffordAlgebra (TauCeti.realCliffordForm p q))
        = z.re • (z.re • (1 : CliffordAlgebra (TauCeti.realCliffordForm p q)) + z.im • μ) -
            z.im • (z.re • μ - z.im • (1 : CliffordAlgebra (TauCeti.realCliffordForm p q))) := by
              module
      _ = 0 := hcomb
  have hc := congrArg (fun x ↦ cliffCoord p q x ∅) hsq_zero
  rw [cliffCoord_smul, ← blade_empty, cliffCoord_blade, ite_eq_left rfl, mul_one,
    cliffCoord_zero] at hc
  have hre0 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have him0 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  exact Complex.ext hre0 him0

private theorem cft1D_split_cos_sin {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {h : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hh : MeasureTheory.Integrable h) (ξ : ℝ) :
    cft1D μ h ξ =
      (∫ x : ℝ, Real.cos (x * ξ) • h x) + (∫ x : ℝ, Real.sin (x * ξ) • h x) * μ := by
  have hcos_int : MeasureTheory.Integrable (fun x : ℝ ↦ Real.cos (x * ξ) • h x) := by
    refine hh.norm.mono' ?_ ?_
    · exact (Real.continuous_cos.comp
          (continuous_id.mul continuous_const)).aestronglyMeasurable.smul
        hh.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have hsin_int : MeasureTheory.Integrable (fun x : ℝ ↦ Real.sin (x * ξ) • h x) := by
    refine hh.norm.mono' ?_ ?_
    · exact (Real.continuous_sin.comp
          (continuous_id.mul continuous_const)).aestronglyMeasurable.smul
        hh.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  have hsin_mul : (∫ x : ℝ, Real.sin (x * ξ) • h x) * μ =
      ∫ x : ℝ, (Real.sin (x * ξ) • h x) * μ :=
    ((mulRightCLM' μ).integral_comp_comm hsin_int).symm
  have hsin_mul_int : MeasureTheory.Integrable (fun x : ℝ ↦ (Real.sin (x * ξ) • h x) * μ) :=
    (mulRightCLM' μ).integrable_comp hsin_int
  rw [cft1D_def, hsin_mul, ← MeasureTheory.integral_add hcos_int hsin_mul_int]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [cexpMu_def, Algebra.algebraMap_eq_smul_one, mul_add, mul_smul_comm, mul_one, mul_smul_comm,
    smul_mul_assoc]

/-- Almost-everywhere injectivity of the 1DCFT on `L¹(ℝ, Cℓ(p, q))` when `μ² = -1` (Lemma 3.4,
part 3). -/
theorem cft1D_injective_ae {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f g : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g)
    (heq : cft1D μ f = cft1D μ g) :
    f =ᵐ[MeasureTheory.volume] g := by
  let h : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q) := fun x ↦ f x - g x
  have hh : MeasureTheory.Integrable h := hf.sub hg
  have hh_zero : ∀ ξ : ℝ, cft1D μ h ξ = 0 := by
    intro ξ
    have hlin := cft1D_left_linear μ 1 (-1) hf hg ξ
    have h1 := congrFun heq ξ
    have hfun : (fun x : ℝ ↦ (1 : CliffordAlgebra (TauCeti.realCliffordForm p q)) * f x +
        (-1 : CliffordAlgebra (TauCeti.realCliffordForm p q)) * g x) = h := by
      ext x
      simp [h, sub_eq_add_neg]
    rw [hfun, one_mul, neg_one_mul, h1, add_neg_cancel] at hlin
    exact hlin
  have hcos_zero : ∀ ξ : ℝ, (∫ x : ℝ, Real.cos (x * ξ) • h x) = 0 := by
    intro ξ
    have hpos := hh_zero ξ
    have hneg := hh_zero (-ξ)
    rw [cft1D_split_cos_sin μ hh ξ] at hpos
    rw [cft1D_split_cos_sin μ hh (-ξ)] at hneg
    have hcos_neg : (fun x : ℝ ↦ Real.cos (x * (-ξ)) • h x) =
        fun x : ℝ ↦ Real.cos (x * ξ) • h x := by
      ext x
      rw [mul_neg, Real.cos_neg]
    have hsin_neg : (fun x : ℝ ↦ Real.sin (x * (-ξ)) • h x) =
        fun x : ℝ ↦ -(Real.sin (x * ξ) • h x) := by
      ext x
      rw [mul_neg, Real.sin_neg, neg_smul]
    rw [hcos_neg, hsin_neg, MeasureTheory.integral_neg, neg_mul] at hneg
    have hsum := congrArg₂ (· + ·) hpos hneg
    rw [add_zero, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℝ] at hsum
    have hhalf := congrArg (fun z ↦ (2 : ℝ)⁻¹ • z) hsum
    rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, smul_zero] at hhalf
    exact hhalf
  have hsin_zero : ∀ ξ : ℝ, (∫ x : ℝ, Real.sin (x * ξ) • h x) = 0 := by
    intro ξ
    have hpos := hh_zero ξ
    rw [cft1D_split_cos_sin μ hh ξ, hcos_zero ξ, zero_add] at hpos
    have hmul := congrArg (fun z ↦ z * (-μ)) hpos
    rw [mul_assoc, mul_neg, hμ, neg_neg, mul_one, zero_mul] at hmul
    exact hmul
  have hae_coord : ∀ s : Finset (Fin (p + q)),
      (fun x ↦ cliffCoord p q (h x) s) =ᵐ[MeasureTheory.volume] 0 := by
    intro s
    have hcs : MeasureTheory.Integrable (fun x ↦ cliffCoord p q (h x) s) :=
      integrable_cliff_iff_coord'.mp hh s
    have hfour_zero : ∀ w : ℝ,
        𝓕 (fun x : ℝ ↦ (cliffCoord p q (h x) s : ℂ)) w = 0 := by
      intro w
      set ξ : ℝ := -(2 * Real.pi * w)
      have hcos_int : MeasureTheory.Integrable (fun x : ℝ ↦ Real.cos (x * ξ) • h x) := by
        refine hh.norm.mono' ?_ ?_
        · exact (Real.continuous_cos.comp
              (continuous_id.mul continuous_const)).aestronglyMeasurable.smul
            hh.aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun x ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
      have hsin_int : MeasureTheory.Integrable (fun x : ℝ ↦ Real.sin (x * ξ) • h x) := by
        refine hh.norm.mono' ?_ ?_
        · exact (Real.continuous_sin.comp
              (continuous_id.mul continuous_const)).aestronglyMeasurable.smul
            hh.aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun x ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
      have hc1 : (∫ x : ℝ, cliffCoord p q (h x) s * Real.cos (x * ξ)) = 0 := by
        have h1 : (∫ x : ℝ, (cliffCoordCLM' s) (Real.cos (x * ξ) • h x)) = 0 :=
          ((cliffCoordCLM' s).integral_comp_comm hcos_int).trans
            ((congrArg (cliffCoordCLM' s) (hcos_zero ξ)).trans (map_zero _))
        refine Eq.trans ?_ h1
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        change cliffCoord p q (h x) s * Real.cos (x * ξ) =
          cliffCoord p q (Real.cos (x * ξ) • h x) s
        rw [cliffCoord_smul, mul_comm]
      have hs1 : (∫ x : ℝ, cliffCoord p q (h x) s * Real.sin (x * ξ)) = 0 := by
        have h1 : (∫ x : ℝ, (cliffCoordCLM' s) (Real.sin (x * ξ) • h x)) = 0 :=
          ((cliffCoordCLM' s).integral_comp_comm hsin_int).trans
            ((congrArg (cliffCoordCLM' s) (hsin_zero ξ)).trans (map_zero _))
        refine Eq.trans ?_ h1
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        change cliffCoord p q (h x) s * Real.sin (x * ξ) =
          cliffCoord p q (Real.sin (x * ξ) • h x) s
        rw [cliffCoord_smul, mul_comm]
      rw [Real.fourier_eq]
      have hpointC :
          (fun x : ℝ ↦ 𝐞 (-⟪x, w⟫_ℝ) • (cliffCoord p q (h x) s : ℂ)) =
          fun x : ℝ ↦
            Complex.ofRealCLM (cliffCoord p q (h x) s * Real.cos (x * ξ)) +
              Complex.I * Complex.ofRealCLM (cliffCoord p q (h x) s * Real.sin (x * ξ)) := by
        ext x
        have hang : 2 * Real.pi * -⟪x, w⟫_ℝ = x * ξ := by
          rw [RCLike.inner_apply, conj_trivial]
          simp only [ξ]
          ring
        rw [Circle.smul_def, Real.fourierChar_apply, hang, Complex.exp_mul_I]
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_cos, Complex.ofReal_sin,
          Complex.ofReal_mul]
        ring
      have hcs_cos_int : MeasureTheory.Integrable
          (fun x : ℝ ↦ cliffCoord p q (h x) s * Real.cos (x * ξ)) :=
        ((cliffCoordCLM' s).integrable_comp hcos_int).congr
          (Filter.Eventually.of_forall fun x ↦ by
            dsimp only
            rw [(cliffCoordCLM' s).map_smul, smul_eq_mul, mul_comm]
            rfl)
      have hcs_sin_int : MeasureTheory.Integrable
          (fun x : ℝ ↦ cliffCoord p q (h x) s * Real.sin (x * ξ)) :=
        ((cliffCoordCLM' s).integrable_comp hsin_int).congr
          (Filter.Eventually.of_forall fun x ↦ by
            dsimp only
            rw [(cliffCoordCLM' s).map_smul, smul_eq_mul, mul_comm]
            rfl)
      rw [hpointC, MeasureTheory.integral_add
          (Complex.ofRealCLM.integrable_comp hcs_cos_int)
          ((Complex.ofRealCLM.integrable_comp hcs_sin_int).const_mul Complex.I),
        MeasureTheory.integral_const_mul, Complex.ofRealCLM.integral_comp_comm hcs_cos_int,
        Complex.ofRealCLM.integral_comp_comm hcs_sin_int, hc1, hs1, map_zero, mul_zero, add_zero]
    have haeC := MeasureTheory.ae_eq_zero_of_integrable_of_fourier_eq_zero hcs.ofReal hfour_zero
    refine haeC.mono fun x hx ↦ ?_
    exact Complex.ofReal_eq_zero.mp hx
  have hae_all : ∀ᵐ x ∂MeasureTheory.volume, ∀ s : Finset (Fin (p + q)),
      cliffCoord p q (h x) s = 0 :=
    Filter.eventually_all.mpr hae_coord
  refine hae_all.mono fun x hx ↦ ?_
  have hzero : h x = 0 := by
    rw [← sum_cliffCoord_smul_blade p q (h x)]
    simp [hx]
  exact sub_eq_zero.mp hzero

/-- Pointwise injectivity of the 1DCFT on continuous functions in `L¹(ℝ, Cℓ(p, q))`
when `μ² = -1` (Lemma 3.4, part 3). -/
theorem cft1D_injective_of_continuous {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f g : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g)
    (heq : cft1D μ f = cft1D μ g) :
    f = g :=
  (hf_cont.ae_eq_iff_eq (μ := MeasureTheory.volume) hg_cont).mp
    (cft1D_injective_ae hμ hf hg heq)

/-! ### Theorem 3.5: Szőkefalvi-Nagy's Inequality (Eq. (23)–(24)) -/

private theorem real_szokefalvi_nagy_inequality
    {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    (hg2 : MeasureTheory.MemLp g 2) (hgd2 : MeasureTheory.MemLp (deriv g) 2) (x : ℝ) :
    g x ^ 2 ≤ Real.sqrt (∫ t : ℝ, g t ^ 2) * Real.sqrt (∫ t : ℝ, deriv g t ^ 2) := by
  have hderiv_sq : ∀ t : ℝ, HasDerivAt (fun y ↦ g y ^ 2) (2 * g t * deriv g t) t := by
    intro t
    have h1 : HasDerivAt (fun y ↦ g y ^ 2) ((2 : ℕ) * g t ^ (2 - 1) * deriv g t) t :=
      (hg_diff t).hasDerivAt.pow 2
    convert h1 using 1
    ring
  have hprod_int : MeasureTheory.Integrable (fun t : ℝ ↦ 2 * g t * deriv g t) :=
    ((hg2.integrable_mul hgd2).const_mul 2).congr
      (Filter.Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply]; ring)
  have hsq_int : MeasureTheory.Integrable (fun t : ℝ ↦ g t ^ 2) := by
    simpa [sq] using hg2.integrable_sq
  have htop : Filter.Tendsto (fun b : ℝ ↦ g b ^ 2) Filter.atTop (nhds 0) := by
    have hb_ftc : ∀ b : ℝ, g b ^ 2 = g 0 ^ 2 + ∫ t in (0 : ℝ)..b, 2 * g t * deriv g t := by
      intro b
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b)
        (fun t _ ↦ hderiv_sq t) (hprod_int.intervalIntegrable (a := 0) (b := b))
      linarith
    have htend_int := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
      hprod_int.integrableOn Filter.tendsto_id
    set L : ℝ := g 0 ^ 2 + ∫ t in Set.Ioi (0 : ℝ), 2 * g t * deriv g t
    have htendL : Filter.Tendsto (fun b : ℝ ↦ g b ^ 2) Filter.atTop (nhds L) :=
      (tendsto_const_nhds.add htend_int).congr fun b ↦ (hb_ftc b).symm
    have hL0 : 0 ≤ L := ge_of_tendsto' htendL fun b ↦ sq_nonneg _
    have hL_eq : L = 0 := by
      by_contra hne
      have hpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
      have hev := (tendsto_order.mp htendL).1 (L / 2) (half_lt_self hpos)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨B, hB⟩ := hev
      set M : ℝ := 2 * (∫ t : ℝ, g t ^ 2) / L + 1
      have hnonneg_int : 0 ≤ ∫ t : ℝ, g t ^ 2 :=
        MeasureTheory.integral_nonneg fun t ↦ sq_nonneg _
      have hM_pos : 0 < M := by positivity
      have hle_int : M * (L / 2) ≤ ∫ t : ℝ, g t ^ 2 := by
        have hconst : (∫ _t in Set.Ioc B (B + M), (L / 2)) = M * (L / 2) := by
          rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
            smul_eq_mul]
          ring
        calc
          M * (L / 2) = ∫ _t in Set.Ioc B (B + M), (L / 2) := hconst.symm
          _ ≤ ∫ t in Set.Ioc B (B + M), g t ^ 2 :=
                MeasureTheory.setIntegral_mono_on
                  (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne))
                  hsq_int.integrableOn measurableSet_Ioc fun t ht ↦ le_of_lt (hB t (le_of_lt ht.1))
          _ ≤ ∫ t : ℝ, g t ^ 2 :=
                MeasureTheory.setIntegral_le_integral hsq_int
                  (Filter.Eventually.of_forall fun t ↦ sq_nonneg _)
      have hgt : (∫ t : ℝ, g t ^ 2) < M * (L / 2) := by
        dsimp only [M]
        field_simp [ne_of_gt hpos]
        linarith
      linarith
    rwa [hL_eq] at htendL
  have hbot : Filter.Tendsto (fun a : ℝ ↦ g a ^ 2) Filter.atBot (nhds 0) := by
    have ha_ftc : ∀ a : ℝ, g a ^ 2 = g 0 ^ 2 - ∫ t in a..(0 : ℝ), 2 * g t * deriv g t := by
      intro a
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := 0)
        (fun t _ ↦ hderiv_sq t) (hprod_int.intervalIntegrable (a := a) (b := 0))
      linarith
    have htend_int := MeasureTheory.intervalIntegral_tendsto_integral_Iic (0 : ℝ)
      hprod_int.integrableOn Filter.tendsto_id
    set L : ℝ := g 0 ^ 2 - ∫ t in Set.Iic (0 : ℝ), 2 * g t * deriv g t
    have htendL : Filter.Tendsto (fun a : ℝ ↦ g a ^ 2) Filter.atBot (nhds L) :=
      (tendsto_const_nhds.sub htend_int).congr fun a ↦ (ha_ftc a).symm
    have hL0 : 0 ≤ L := ge_of_tendsto' htendL fun a ↦ sq_nonneg _
    have hL_eq : L = 0 := by
      by_contra hne
      have hpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
      have hev := (tendsto_order.mp htendL).1 (L / 2) (half_lt_self hpos)
      rw [Filter.eventually_atBot] at hev
      obtain ⟨A, hA⟩ := hev
      set M : ℝ := 2 * (∫ t : ℝ, g t ^ 2) / L + 1
      have hnonneg_int : 0 ≤ ∫ t : ℝ, g t ^ 2 :=
        MeasureTheory.integral_nonneg fun t ↦ sq_nonneg _
      have hM_pos : 0 < M := by positivity
      have hle_int : M * (L / 2) ≤ ∫ t : ℝ, g t ^ 2 := by
        have hconst : (∫ _t in Set.Ioc (A - M) A, (L / 2)) = M * (L / 2) := by
          rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
            smul_eq_mul]
          ring
        calc
          M * (L / 2) = ∫ _t in Set.Ioc (A - M) A, (L / 2) := hconst.symm
          _ ≤ ∫ t in Set.Ioc (A - M) A, g t ^ 2 :=
                MeasureTheory.setIntegral_mono_on
                  (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne))
                  hsq_int.integrableOn measurableSet_Ioc fun t ht ↦ le_of_lt (hA t ht.2)
          _ ≤ ∫ t : ℝ, g t ^ 2 :=
                MeasureTheory.setIntegral_le_integral hsq_int
                  (Filter.Eventually.of_forall fun t ↦ sq_nonneg _)
      have hgt : (∫ t : ℝ, g t ^ 2) < M * (L / 2) := by
        dsimp only [M]
        field_simp [ne_of_gt hpos]
        linarith
      linarith
    rwa [hL_eq] at htendL
  have hleft : (∫ t in Set.Iic x, 2 * g t * deriv g t) = g x ^ 2 := by
    rw [MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ hderiv_sq t) hprod_int.integrableOn hbot, sub_zero]
  have hright : (∫ t in Set.Ioi x, 2 * g t * deriv g t) = -g x ^ 2 := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ hderiv_sq t) hprod_int.integrableOn htop, zero_sub]
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
    (p := 2) (q := 2) Real.HolderConjugate.two_two (by simpa using hg2) (by simpa using hgd2)
  have hrpow_g : (∫ t : ℝ, ‖g t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt (∫ t : ℝ, g t ^ 2) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs]
    norm_cast
    exact sq_abs (g t)
  have hrpow_gd : (∫ t : ℝ, ‖deriv g t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      Real.sqrt (∫ t : ℝ, deriv g t ^ 2) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs]
    norm_cast
    exact sq_abs (deriv g t)
  rw [hrpow_g, hrpow_gd] at hholder
  have hsplit_abs :
      (∫ t in Set.Iic x, |2 * g t * deriv g t|) + (∫ t in Set.Ioi x, |2 * g t * deriv g t|) =
      2 * ∫ t : ℝ, ‖g t‖ * ‖deriv g t‖ := by
    have hcompl : (Set.Iic x)ᶜ = Set.Ioi x := Set.compl_Iic
    rw [← hcompl, MeasureTheory.integral_add_compl measurableSet_Iic hprod_int.abs,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs (g t), Real.norm_eq_abs (deriv g t), abs_mul, abs_mul, abs_of_pos two_pos]
    ring
  have hbound : 2 * g x ^ 2 ≤ 2 * (Real.sqrt (∫ t : ℝ, g t ^ 2) *
      Real.sqrt (∫ t : ℝ, deriv g t ^ 2)) := by
    calc
      2 * g x ^ 2
        = |g x ^ 2| + |-g x ^ 2| := by
            rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
            ring
      _ = |∫ t in Set.Iic x, 2 * g t * deriv g t| +
            |∫ t in Set.Ioi x, 2 * g t * deriv g t| := by
            rw [hleft, hright]
      _ ≤ (∫ t in Set.Iic x, |2 * g t * deriv g t|) +
            (∫ t in Set.Ioi x, |2 * g t * deriv g t|) :=
            add_le_add (MeasureTheory.abs_integral_le_integral_abs)
              (MeasureTheory.abs_integral_le_integral_abs)
      _ = 2 * ∫ t : ℝ, ‖g t‖ * ‖deriv g t‖ := hsplit_abs
      _ ≤ 2 * (Real.sqrt (∫ t : ℝ, g t ^ 2) * Real.sqrt (∫ t : ℝ, deriv g t ^ 2)) :=
            mul_le_mul_of_nonneg_left hholder two_pos.le
  linarith

/-- Szőkefalvi-Nagy's inequality for `Cℓ(p, q)`-valued functions (Theorem 3.5, Eq. (23)–(24)):
`|f(x)|² ≤ ‖f‖₂ ‖df/dx‖₂`. -/
theorem szokefalvi_nagy_inequality {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf_diff : Differentiable ℝ f)
    (hf2 : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.MemLp (fun x ↦ cliffCoord p q (f x) s) 2)
    (hfd2 : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.MemLp (fun x ↦ cliffCoord p q (deriv f x) s) 2)
    (x : ℝ) :
    cliffModulus p q (f x) ^ 2 ≤ cliffL2Norm p q f * cliffL2Norm p q (deriv f) := by
  have hcoord_deriv : ∀ s : Finset (Fin (p + q)),
      deriv (⇑(cliffCoordCLM' s) ∘ f) = fun y ↦ cliffCoord p q (deriv f y) s := by
    intro s
    ext y
    rw [(cliffCoordCLM' s).hasFDerivAt.comp_hasDerivAt y (hf_diff y).hasDerivAt |>.deriv]
    rfl
  have hcoord_bound : ∀ s : Finset (Fin (p + q)),
      cliffCoord p q (f x) s ^ 2 ≤
        Real.sqrt (∫ t : ℝ, cliffCoord p q (f t) s ^ 2) *
          Real.sqrt (∫ t : ℝ, cliffCoord p q (deriv f t) s ^ 2) := by
    intro s
    have hmem : MeasureTheory.MemLp (deriv (⇑(cliffCoordCLM' s) ∘ f)) 2 := by
      rw [hcoord_deriv s]
      exact hfd2 s
    have h1 := real_szokefalvi_nagy_inequality
      ((cliffCoordCLM' s).differentiable.comp hf_diff) (hf2 s) hmem x
    rw [hcoord_deriv s] at h1
    exact h1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset (Fin (p + q))))
    (fun s ↦ Real.sqrt (∫ t : ℝ, cliffCoord p q (f t) s ^ 2))
    (fun s ↦ Real.sqrt (∫ t : ℝ, cliffCoord p q (deriv f t) s ^ 2))
  have hsq_f :
      (∑ s : Finset (Fin (p + q)),
        Real.sqrt (∫ t : ℝ, cliffCoord p q (f t) s ^ 2) ^ 2) = cliffL2NormSq p q f := by
    rw [cliffL2NormSq_eq_sum_integral p q fun s ↦ by simpa [sq] using (hf2 s).integrable_sq]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact Real.sq_sqrt (MeasureTheory.integral_nonneg fun t ↦ sq_nonneg _)
  have hsq_df :
      (∑ s : Finset (Fin (p + q)),
        Real.sqrt (∫ t : ℝ, cliffCoord p q (deriv f t) s ^ 2) ^ 2) =
        cliffL2NormSq p q (deriv f) := by
    rw [cliffL2NormSq_eq_sum_integral p q fun s ↦ by simpa [sq] using (hfd2 s).integrable_sq]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact Real.sq_sqrt (MeasureTheory.integral_nonneg fun t ↦ sq_nonneg _)
  rw [hsq_f, hsq_df] at hcs
  have hsum_le :
      (∑ s : Finset (Fin (p + q)),
        Real.sqrt (∫ t : ℝ, cliffCoord p q (f t) s ^ 2) *
          Real.sqrt (∫ t : ℝ, cliffCoord p q (deriv f t) s ^ 2)) ≤
      cliffL2Norm p q f * cliffL2Norm p q (deriv f) := by
    rw [cliffL2Norm_def, cliffL2Norm_def,
      ← Real.sqrt_mul (cliffL2NormSq_nonneg p q f)]
    exact Real.le_sqrt_of_sq_le hcs
  calc
    cliffModulus p q (f x) ^ 2
      = ∑ s : Finset (Fin (p + q)), cliffCoord p q (f x) s ^ 2 := cliffModulus_sq p q (f x)
    _ ≤ ∑ s : Finset (Fin (p + q)),
          Real.sqrt (∫ t : ℝ, cliffCoord p q (f t) s ^ 2) *
            Real.sqrt (∫ t : ℝ, cliffCoord p q (deriv f t) s ^ 2) :=
          Finset.sum_le_sum fun s _ ↦ hcoord_bound s
    _ ≤ cliffL2Norm p q f * cliffL2Norm p q (deriv f) := hsum_le

end Papers.arxiv_2305_02048

