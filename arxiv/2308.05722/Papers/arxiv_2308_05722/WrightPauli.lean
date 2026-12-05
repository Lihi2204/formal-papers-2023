module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, "Arithmetic progressions and
   holomorphic phase retrieval", arXiv:2308.05722 (v2), https://arxiv.org/abs/2308.05722 (DOI:
   https://doi.org/10.1112/blms.13134). Original paper copyright (c) 2023-2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2308_05722.GaborBargmann
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Wright's Conjecture and Operator Phase Retrieval (`arxiv-2308.05722`)

Formalizes operator phase retrieval (`DoesOperatorPhaseRetrieval`), the classical Pauli
non-uniqueness counterexample for $\{I, \mathfrak{F}\}$, the Gaussian-windowed Fourier operators
$T_\lambda f = \mathfrak{F}(\varphi(\cdot - \lambda) f)$ (`wrightOp`) and their self-adjoint
counterparts $T_\lambda \circ \mathfrak{F}^{-1}$ (`wrightSelfAdjointOp`), and the operator
phase retrieval characterization (`thm:wright`) from Section 1.4 (`main.tex:169-200`) and
Section 3 (`main.tex:490-502`) of Lukas Liehr,
*Arithmetic progressions and holomorphic phase retrieval*
(`main.tex`).

## Main declarations

- Operator Phase Retrieval (`Papers.arxiv_2308_05722`): `DoesOperatorPhaseRetrieval`,
  `doesOperatorPhaseRetrieval_def`, `doesOperatorPhaseRetrieval_iff`,
  `DoesOperatorPhaseRetrieval.mono`, `doesOperatorPhaseRetrieval_comp_equiv_iff`,
  `doesOperatorPhaseRetrieval_comp_linearIsometryEquiv_iff`,
  `not_doesOperatorPhaseRetrieval_singleton_id`, `not_doesOperatorPhaseRetrieval_id_fourier`.
- Wright's Operators & Phase Retrieval (`Papers.arxiv_2308_05722`): `memLp_top_shiftGauss`,
  `shiftGaussSymbol`, `shiftGaussSymbol_def`, `coeFn_shiftGaussSymbol`,
  `star_shiftGaussSymbol`, `wrightOp`, `wrightOp_def`,
  `integrable_shiftGauss_mul`, `memLp_two_shiftGauss_mul`, `wrightOp_eq_fourierTransform_toLp`,
  `coeFn_fourierInv_wrightOp`, `coeFn_wrightOp_eq_gaborTransform`, `wrightOp_injective`,
  `wrightOp_param_injective`, `wrightSelfAdjointOp`, `wrightSelfAdjointOp_def`,
  `wrightSelfAdjointOp_apply`, `isSelfAdjoint_wrightSelfAdjointOp`,
  `adjoint_wrightSelfAdjointOp`, `wrightSelfAdjointOp_injective`,
  `wrightSelfAdjointOp_param_injective`, `doesOperatorPhaseRetrieval_wrightOp_image_iff`,
  `doesOperatorPhaseRetrieval_wrightSelfAdjointOp_image_iff`,
  `doesOperatorPhaseRetrieval_wrightSelfAdjointOp_triple_iff`,
  `doesOperatorPhaseRetrieval_wrightSelfAdjointOp_triple_iff_irrational`,
  `thm_wright_selfAdjoint_triple`, `doesOperatorPhaseRetrieval_wrightOp_zero_one_sqrt_two`,
  `not_doesOperatorPhaseRetrieval_wrightOp_zero_one_two`,
  `doesOperatorPhaseRetrieval_wrightSelfAdjointOp_zero_one_sqrt_two`,
  `not_doesOperatorPhaseRetrieval_wrightSelfAdjointOp_zero_one_two`,
  `exists_three_isSelfAdjoint_doesOperatorPhaseRetrieval`.

## Source correspondence

From `main.tex`:
- Section 1.4 (`main.tex:171-179`): `DoesOperatorPhaseRetrieval`,
  `not_doesOperatorPhaseRetrieval_singleton_id`, `not_doesOperatorPhaseRetrieval_id_fourier`.
- Section 3 (`main.tex:459`, invariance property): `doesOperatorPhaseRetrieval_comp_equiv_iff`,
  `doesOperatorPhaseRetrieval_comp_linearIsometryEquiv_iff`.
- Theorem `\ref{thm:wright}` (`main.tex:185-198`, proof `main.tex:490-502`): `wrightOp`,
  `wrightSelfAdjointOp`, `isSelfAdjoint_wrightSelfAdjointOp`,
  `doesOperatorPhaseRetrieval_wrightOp_image_iff`,
  `doesOperatorPhaseRetrieval_wrightSelfAdjointOp_image_iff`,
  `doesOperatorPhaseRetrieval_wrightSelfAdjointOp_triple_iff` (generalized from
  `α < β < γ` to `β ≠ γ`),
  `doesOperatorPhaseRetrieval_wrightSelfAdjointOp_triple_iff_irrational`,
  `thm_wright_selfAdjoint_triple`, `exists_three_isSelfAdjoint_doesOperatorPhaseRetrieval`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_05722

open Filter MeasureTheory Set
open scoped ComplexConjugate FourierTransform InnerProductSpace

/-! ### 1. Operator Phase Retrieval and Pauli Counterexample -/

section OperatorPhaseRetrieval

/-- A family `𝒯 ⊆ B(Lᵖ(μ), L^q(ν))` of bounded linear operators *does phase retrieval* if every
pair `f, h : Lᵖ(μ)` satisfying `‖(T f) t‖ = ‖(T h) t‖` almost everywhere in `ν` for all
`T ∈ 𝒯` is globally phase-equivalent (`Gabor.LpPhaseEquiv f h`). -/
def DoesOperatorPhaseRetrieval {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (𝒯 : Set (Lp ℂ p μ →L[ℂ] Lp ℂ q ν)) : Prop :=
  ∀ f h : Lp ℂ p μ,
    (∀ T ∈ 𝒯, ∀ᵐ t ∂ν, ‖(T f : β → ℂ) t‖ = ‖(T h : β → ℂ) t‖) →
    Gabor.LpPhaseEquiv f h

/-- Definitional unfolding of `DoesOperatorPhaseRetrieval`. -/
lemma doesOperatorPhaseRetrieval_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (𝒯 : Set (Lp ℂ p μ →L[ℂ] Lp ℂ q ν)) :
    DoesOperatorPhaseRetrieval 𝒯 =
      (∀ f h : Lp ℂ p μ,
        (∀ T ∈ 𝒯, ∀ᵐ t ∂ν, ‖(T f : β → ℂ) t‖ = ‖(T h : β → ℂ) t‖) →
        Gabor.LpPhaseEquiv f h) := rfl

/-- Characterization of `DoesOperatorPhaseRetrieval`. -/
@[simp, grind =]
lemma doesOperatorPhaseRetrieval_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {𝒯 : Set (Lp ℂ p μ →L[ℂ] Lp ℂ q ν)} :
    DoesOperatorPhaseRetrieval 𝒯 ↔
      ∀ f h : Lp ℂ p μ,
        (∀ T ∈ 𝒯, ∀ᵐ t ∂ν, ‖(T f : β → ℂ) t‖ = ‖(T h : β → ℂ) t‖) →
        Gabor.LpPhaseEquiv f h := Iff.rfl

/-- Monotonicity of `DoesOperatorPhaseRetrieval` under enlargement of the operator family. -/
lemma DoesOperatorPhaseRetrieval.mono {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {𝒯₁ 𝒯₂ : Set (Lp ℂ p μ →L[ℂ] Lp ℂ q ν)}
    (h : DoesOperatorPhaseRetrieval 𝒯₁) (hsub : 𝒯₁ ⊆ 𝒯₂) :
    DoesOperatorPhaseRetrieval 𝒯₂ :=
  fun f g hnorm ↦ h f g fun T hT ↦ hnorm T (hsub hT)

/-- Invariance of `DoesOperatorPhaseRetrieval` under right-composition with a continuous linear
equivalence `E : Lʳ(η) ≃L[ℂ] Lᵖ(μ)`. -/
theorem doesOperatorPhaseRetrieval_comp_equiv_iff
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {η : Measure γ} {p q r : ENNReal}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (E : Lp ℂ r η ≃L[ℂ] Lp ℂ p μ) (𝒯 : Set (Lp ℂ p μ →L[ℂ] Lp ℂ q ν)) :
    DoesOperatorPhaseRetrieval
        ((fun T : Lp ℂ p μ →L[ℂ] Lp ℂ q ν ↦
          T ∘L (E : Lp ℂ r η →L[ℂ] Lp ℂ p μ)) '' 𝒯) ↔
      DoesOperatorPhaseRetrieval 𝒯 := by
  rw [doesOperatorPhaseRetrieval_iff, doesOperatorPhaseRetrieval_iff]
  constructor
  · intro hE f h hnorm
    refine (lpPhaseEquiv_linearMap_iff
      (Q := ((E.symm : Lp ℂ p μ →L[ℂ] Lp ℂ r η) : Lp ℂ p μ →ₗ[ℂ] Lp ℂ r η))
      E.symm.injective).mp (hE (E.symm f) (E.symm h) ?_)
    rintro _ ⟨T, hT, rfl⟩
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using hnorm T hT
  · intro h𝒯 f h hnorm
    refine (lpPhaseEquiv_linearMap_iff
      (Q := ((E : Lp ℂ r η →L[ℂ] Lp ℂ p μ) : Lp ℂ r η →ₗ[ℂ] Lp ℂ p μ))
      E.injective).mp (h𝒯 (E f) (E h) fun T hT ↦ ?_)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
      hnorm (T ∘L (E : Lp ℂ r η →L[ℂ] Lp ℂ p μ)) ⟨T, hT, rfl⟩

/-- Invariance of `DoesOperatorPhaseRetrieval` under right-composition with a linear isometry
equivalence `E : Lʳ(η) ≃ₗᵢ[ℂ] Lᵖ(μ)`. -/
theorem doesOperatorPhaseRetrieval_comp_linearIsometryEquiv_iff
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {η : Measure γ} {p q r : ENNReal}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (E : Lp ℂ r η ≃ₗᵢ[ℂ] Lp ℂ p μ) (𝒯 : Set (Lp ℂ p μ →L[ℂ] Lp ℂ q ν)) :
    DoesOperatorPhaseRetrieval
        ((fun T : Lp ℂ p μ →L[ℂ] Lp ℂ q ν ↦
          T ∘L (E : Lp ℂ r η →L[ℂ] Lp ℂ p μ)) '' 𝒯) ↔
      DoesOperatorPhaseRetrieval 𝒯 :=
  doesOperatorPhaseRetrieval_comp_equiv_iff E.toContinuousLinearEquiv 𝒯

private lemma coeFn_indicatorConstLp_eq (s : Set ℝ) (hs : MeasurableSet s) (hμs : volume s ≠ ⊤)
    (c : ℂ) :
    (⇑(indicatorConstLp 2 hs hμs c) : ℝ → ℂ) =ᵐ[volume] s.indicator (fun _ ↦ c) :=
  indicatorConstLp_coeFn

private lemma ae_mem_interval_contradiction {a b : ℝ} (hab : a < b)
    {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume, t ∈ Ioo a b → P t) (hnot : ∀ t ∈ Ioo a b, ¬ P t) :
    False := by
  have hae : ∀ᵐ t ∂volume.restrict (Ioo a b), False := by
    filter_upwards [ae_restrict_of_ae hP, ae_restrict_mem measurableSet_Ioo]
      with t ht hmem
    exact hnot t hmem (ht hmem)
  have hne : NeZero (volume.restrict (Ioo a b)) :=
    ⟨by rw [ne_eq, Measure.restrict_eq_zero]
        exact (isOpen_Ioo.measure_pos volume ⟨(a + b) / 2, by linarith, by linarith⟩).ne'⟩
  exact hae.exists.choose_spec

private lemma disjoint_indicator_sum_not_lpPhaseEquiv
    {s₁ s₂ : Set ℝ} {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
    (hμ₁ : volume s₁ ≠ ⊤) (hμ₂ : volume s₂ ≠ ⊤)
    (hs₁_sub : Ioo a₁ b₁ ⊆ s₁) (hs₁_disj : Disjoint (Ioo a₁ b₁) s₂)
    (hs₂_sub : Ioo a₂ b₂ ⊆ s₂) (hs₂_disj : Disjoint (Ioo a₂ b₂) s₁)
    {c : ℂ} (hc : c ≠ 0) :
    let u₁ := indicatorConstLp 2 hs₁ hμ₁ (1 : ℂ)
    let u₂ := indicatorConstLp 2 hs₂ hμ₂ c
    ¬ Gabor.LpPhaseEquiv (u₁ + u₂) (u₁ - u₂) := by
  intro u₁ u₂ hpe
  rw [Gabor.lpPhaseEquiv_iff_ae_phaseEquiv] at hpe
  obtain ⟨θ, hθ⟩ := hpe
  let τ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hae := (Lp.coeFn_add u₁ u₂).symm.trans hθ
  have h1 : ∀ᵐ t ∂volume, t ∈ Ioo a₁ b₁ → (1 : ℂ) = τ * 1 := by
    filter_upwards [hae, Lp.coeFn_sub u₁ u₂, coeFn_indicatorConstLp_eq s₁ hs₁ hμ₁ 1,
      coeFn_indicatorConstLp_eq s₂ hs₂ hμ₂ c] with t ht hsub hu₁ hu₂ hmem
    simp only [Pi.add_apply, Pi.sub_apply] at ht hsub
    rw [hsub, hu₁, hu₂, indicator_of_mem (hs₁_sub hmem),
      indicator_of_notMem (Set.disjoint_left.mp hs₁_disj hmem), add_zero, sub_zero] at ht
    simpa [τ, mul_comm Complex.I] using ht
  have hτ1 : τ = 1 := by
    by_contra hne
    exact ae_mem_interval_contradiction ha₁ h1 fun _ _ heq ↦ hne (by simpa using heq.symm)
  have h2 : ∀ᵐ t ∂volume, t ∈ Ioo a₂ b₂ → c = τ * (-c) := by
    filter_upwards [hae, Lp.coeFn_sub u₁ u₂, coeFn_indicatorConstLp_eq s₁ hs₁ hμ₁ 1,
      coeFn_indicatorConstLp_eq s₂ hs₂ hμ₂ c] with t ht hsub hu₁ hu₂ hmem
    simp only [Pi.add_apply, Pi.sub_apply] at ht hsub
    rw [hsub, hu₁, hu₂, indicator_of_notMem (Set.disjoint_left.mp hs₂_disj hmem),
      indicator_of_mem (hs₂_sub hmem), zero_add, zero_sub] at ht
    simpa [τ, mul_comm Complex.I] using ht
  refine ae_mem_interval_contradiction ha₂ h2 fun _ _ heq ↦ ?_
  rw [hτ1, one_mul] at heq
  have h2c : (2 : ℂ) * c = 0 := by linear_combination heq
  exact (mul_eq_zero.mp h2c).elim (by norm_num) hc

/-- Negative witness for `DoesOperatorPhaseRetrieval`: `{id}` on `L²(ℝ, ℂ)` does not do
phase retrieval (`1_{[0,1)} ± 1_{[1,2)}`). -/
theorem not_doesOperatorPhaseRetrieval_singleton_id :
    ¬ DoesOperatorPhaseRetrieval
      ({ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ))} : Set _) := by
  intro hPR
  have hμ₁ : volume (Ico (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_ne_top
  have hμ₂ : volume (Ico (1 : ℝ) 2) ≠ ⊤ := by
    rw [Real.volume_Ico, show (2 : ℝ) - 1 = 1 by norm_num]; exact ENNReal.ofReal_ne_top
  let f₁ := indicatorConstLp 2 measurableSet_Ico hμ₁ (1 : ℂ)
  let f₂ := indicatorConstLp 2 measurableSet_Ico hμ₂ (1 : ℂ)
  refine disjoint_indicator_sum_not_lpPhaseEquiv zero_lt_one one_lt_two
    measurableSet_Ico measurableSet_Ico hμ₁ hμ₂
    Ioo_subset_Ico_self (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1])
    Ioo_subset_Ico_self (Set.disjoint_left.mpr fun _ hx₂ hx₁ ↦ by linarith [hx₁.2, hx₂.1])
    one_ne_zero (hPR (f₁ + f₂) (f₁ - f₂) fun T hT ↦ ?_)
  rcases mem_singleton_iff.mp hT with rfl
  filter_upwards [Lp.coeFn_add f₁ f₂, Lp.coeFn_sub f₁ f₂,
    coeFn_indicatorConstLp_eq _ measurableSet_Ico hμ₁ 1,
    coeFn_indicatorConstLp_eq _ measurableSet_Ico hμ₂ 1] with t hadd hsub hf₁ hf₂
  simp only [ContinuousLinearMap.id_apply]
  rw [hadd, hsub, Pi.add_apply, Pi.sub_apply, hf₁, hf₂]
  by_cases h1 : t ∈ Ico (0 : ℝ) 1
  · have h2 : t ∉ Ico (1 : ℝ) 2 := fun h2 ↦ lt_irrefl t (h1.2.trans_le h2.1)
    simp only [indicator_of_mem h1, indicator_of_notMem h2, add_zero, sub_zero]
  · by_cases h2 : t ∈ Ico (1 : ℝ) 2
    · simp only [indicator_of_notMem h1, indicator_of_mem h2, zero_add, zero_sub, norm_neg]
    · simp only [indicator_of_notMem h1, indicator_of_notMem h2, add_zero, sub_zero]

private lemma fourier_real_even_conj {φ : ℝ → ℝ} (hφ_even : ∀ t : ℝ, φ (-t) = φ t) (ξ : ℝ) :
    star (𝓕 (fun t : ℝ ↦ (φ t : ℂ)) ξ) = 𝓕 (fun t : ℝ ↦ (φ t : ℂ)) ξ := by
  rw [Real.fourier_eq']
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [Complex.star_def, ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, hφ_even t]
  congr 2; push_cast; ring

/-- Negative witness for the classical Pauli problem: `{id, 𝓕}` does not do phase retrieval on
`L²(ℝ, ℂ)` (witnessed by $\mathbf{1}_{[-1,1]} \pm i \mathbf{1}_{[-2,2]\setminus[-1,1]}$). -/
theorem not_doesOperatorPhaseRetrieval_id_fourier :
    ¬ DoesOperatorPhaseRetrieval
      ({ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)),
        (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))} : Set _) := by
  intro hPR
  let s₁ : Set ℝ := Icc (-1 : ℝ) 1
  let s₂ : Set ℝ := Icc (-2 : ℝ) 2 \ Icc (-1 : ℝ) 1
  have hs₁ : MeasurableSet s₁ := measurableSet_Icc
  have hs₂ : MeasurableSet s₂ := measurableSet_Icc.diff measurableSet_Icc
  have hμ₁ : volume s₁ ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hμ₂ : volume s₂ ≠ ⊤ :=
    (measure_mono Set.sdiff_subset |>.trans_lt isCompact_Icc.measure_lt_top).ne
  let u₁ := indicatorConstLp 2 hs₁ hμ₁ (1 : ℂ)
  let u₂ := indicatorConstLp 2 hs₂ hμ₂ Complex.I
  refine disjoint_indicator_sum_not_lpPhaseEquiv (a₁ := -1) (b₁ := 1) (a₂ := 1) (b₂ := 2)
    (by norm_num) (by norm_num) hs₁ hs₂ hμ₁ hμ₂
    (fun t ht ↦ ⟨ht.1.le, ht.2.le⟩)
    (Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ ht₂.2 ⟨ht₁.1.le, ht₁.2.le⟩)
    (fun t ht ↦ ⟨⟨by linarith [ht.1], ht.2.le⟩, fun h ↦ by linarith [h.2, ht.1]⟩)
    (Set.disjoint_left.mpr fun t ht₂ ht₁ ↦ by linarith [ht₁.2, ht₂.1])
    Complex.I_ne_zero (hPR (u₁ + u₂) (u₁ - u₂) fun T hT ↦ ?_)
  rcases hT with rfl | hF
  · filter_upwards [Lp.coeFn_add u₁ u₂, Lp.coeFn_sub u₁ u₂,
      coeFn_indicatorConstLp_eq s₁ hs₁ hμ₁ 1,
      coeFn_indicatorConstLp_eq s₂ hs₂ hμ₂ Complex.I] with t hadd hsub hu₁ hu₂
    simp only [ContinuousLinearMap.id_apply]
    rw [hadd, hsub, Pi.add_apply, Pi.sub_apply, hu₁, hu₂]
    by_cases h1 : t ∈ s₁
    · have h2 : t ∉ s₂ := fun h2 ↦ h2.2 h1
      simp only [indicator_of_mem h1, indicator_of_notMem h2, add_zero, sub_zero]
    · by_cases h2 : t ∈ s₂
      · simp only [indicator_of_notMem h1, indicator_of_mem h2, zero_add, zero_sub, norm_neg]
      · simp only [indicator_of_notMem h1, indicator_of_notMem h2, add_zero, sub_zero]
  · rw [mem_singleton_iff.mp hF]
    let φ₁ : ℝ → ℝ := s₁.indicator (fun _ ↦ 1)
    let φ₂ : ℝ → ℝ := s₂.indicator (fun _ ↦ 1)
    have hφ₁_even : ∀ t : ℝ, φ₁ (-t) = φ₁ t := fun t ↦ by
      have hm : (-t ∈ s₁) ↔ (t ∈ s₁) := by
        simp only [s₁, mem_Icc]; constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
      simp only [φ₁, indicator_apply, hm]
    have hφ₂_even : ∀ t : ℝ, φ₂ (-t) = φ₂ t := fun t ↦ by
      have hm : (-t ∈ s₂) ↔ (t ∈ s₂) := by
        simp only [s₂, Set.mem_sdiff, mem_Icc]
        constructor <;> rintro ⟨⟨_, _⟩, hn⟩ <;> refine ⟨⟨by linarith, by linarith⟩, ?_⟩ <;>
          intro ⟨_, _⟩ <;> apply hn <;> constructor <;> linarith
      simp only [φ₂, indicator_apply, hm]
    let g₁ : ℝ → ℂ := fun t ↦ (φ₁ t : ℂ)
    let g₂ : ℝ → ℂ := fun t ↦ (φ₂ t : ℂ)
    have hg₁_int : Integrable g₁ volume :=
      ((integrable_indicator_iff hs₁).mpr (integrableOn_const (C := (1 : ℂ)) hμ₁)).congr
        (.of_forall fun t ↦ by by_cases h : t ∈ s₁ <;> simp [g₁, φ₁, h])
    have hg₂_int : Integrable g₂ volume :=
      ((integrable_indicator_iff hs₂).mpr (integrableOn_const (C := (1 : ℂ)) hμ₂)).congr
        (.of_forall fun t ↦ by by_cases h : t ∈ s₂ <;> simp [g₂, φ₂, h])
    have hg₁_mem : MemLp g₁ 2 volume :=
      (memLp_indicator_const 2 hs₁.nullMeasurableSet (1 : ℂ) (Or.inr hμ₁)).ae_eq
        (Filter.Eventually.of_forall fun t ↦ by by_cases ht : t ∈ s₁ <;> simp [g₁, φ₁, ht])
    have hg₂_mem : MemLp g₂ 2 volume :=
      (memLp_indicator_const 2 hs₂.nullMeasurableSet (1 : ℂ) (Or.inr hμ₂)).ae_eq
        (Filter.Eventually.of_forall fun t ↦ by by_cases ht : t ∈ s₂ <;> simp [g₂, φ₂, ht])
    have hu₁_eq : u₁ = hg₁_mem.toLp g₁ := Lp.ext <| by
      filter_upwards [coeFn_indicatorConstLp_eq s₁ hs₁ hμ₁ 1, hg₁_mem.coeFn_toLp] with t h1 h2
      rw [h1, h2]; by_cases ht : t ∈ s₁ <;> simp [g₁, φ₁, ht]
    have hu₂_eq : u₂ = Complex.I • hg₂_mem.toLp g₂ := Lp.ext <| by
      filter_upwards [coeFn_indicatorConstLp_eq s₂ hs₂ hμ₂ Complex.I, Lp.coeFn_smul Complex.I
        (hg₂_mem.toLp g₂), hg₂_mem.coeFn_toLp] with t h1 hsm h2
      rw [h1, hsm, Pi.smul_apply, smul_eq_mul, h2]; by_cases ht : t ∈ s₂ <;> simp [g₂, φ₂, ht]
    let FT := MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ
    let FTC : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := FT
    have hF1 : (⇑(FT (hg₁_mem.toLp g₁)) : ℝ → ℂ) =ᵐ[volume] 𝓕 g₁ :=
      hg₁_int.coeFn_fourier_toLp hg₁_mem
    have hF2 : (⇑(FT (hg₂_mem.toLp g₂)) : ℝ → ℂ) =ᵐ[volume] 𝓕 g₂ :=
      hg₂_int.coeFn_fourier_toLp hg₂_mem
    have hadd_eq : FTC (u₁ + u₂) =
        FT (hg₁_mem.toLp g₁) + Complex.I • FT (hg₂_mem.toLp g₂) := by
      dsimp only [FTC, FT]
      rw [LinearIsometryEquiv.coe_coe'', map_add, ← hu₁_eq, hu₂_eq, map_smul]
    have hsub_eq : FTC (u₁ - u₂) =
        FT (hg₁_mem.toLp g₁) - Complex.I • FT (hg₂_mem.toLp g₂) := by
      dsimp only [FTC, FT]
      rw [LinearIsometryEquiv.coe_coe'', map_sub, ← hu₁_eq, hu₂_eq, map_smul]
    rw [hadd_eq, hsub_eq]
    have hstar₁ : ∀ ξ : ℝ, star (𝓕 g₁ ξ) = 𝓕 g₁ ξ := fourier_real_even_conj hφ₁_even
    have hstar₂ : ∀ ξ : ℝ, star (𝓕 g₂ ξ) = 𝓕 g₂ ξ := fourier_real_even_conj hφ₂_even
    filter_upwards [Lp.coeFn_add (FT (hg₁_mem.toLp g₁)) (Complex.I • FT (hg₂_mem.toLp g₂)),
      Lp.coeFn_sub (FT (hg₁_mem.toLp g₁)) (Complex.I • FT (hg₂_mem.toLp g₂)),
      Lp.coeFn_smul Complex.I (FT (hg₂_mem.toLp g₂)), hF1, hF2] with ξ hadd hsub hsm hf₁ hf₂
    rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hf₁, hf₂]
    rw [← norm_star (𝓕 g₁ ξ + Complex.I * 𝓕 g₂ ξ)]
    congr 1
    simp only [star_add, star_mul', hstar₁ ξ, hstar₂ ξ, Complex.star_def, Complex.conj_I]
    ring

end OperatorPhaseRetrieval

/-! ### 2. Wright's Gaussian-Windowed Fourier Operators and Operator Phase Retrieval -/

section WrightOperators

private lemma norm_shiftGauss_le_one (t₀ t : ℝ) : ‖liehrGaussian (t - t₀)‖ ≤ 1 := by
  rw [norm_liehrGaussian, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg Real.pi_pos.le (sq_nonneg _))

/-- Essential boundedness of the shifted Gaussian window $t \mapsto e^{-\pi (t - t_0)^2}$. -/
lemma memLp_top_shiftGauss (t₀ : ℝ) :
    MemLp (fun t : ℝ ↦ liehrGaussian (t - t₀)) ⊤ (volume : Measure ℝ) :=
  memLp_top_of_bound
    (continuous_liehrGaussian.comp (continuous_id.sub continuous_const)).aestronglyMeasurable 1
    (.of_forall (norm_shiftGauss_le_one t₀))

/-- The essentially bounded shifted Gaussian symbol $t \mapsto e^{-\pi (t - t_0)^2}$ in
`L^∞(ℝ, ℂ)`. -/
def shiftGaussSymbol (t₀ : ℝ) : Lp ℂ ⊤ (volume : Measure ℝ) :=
  (memLp_top_shiftGauss t₀).toLp (fun t : ℝ ↦ liehrGaussian (t - t₀))

/-- Definitional unfolding of `shiftGaussSymbol`. -/
lemma shiftGaussSymbol_def (t₀ : ℝ) :
    shiftGaussSymbol t₀ = (memLp_top_shiftGauss t₀).toLp (fun t : ℝ ↦ liehrGaussian (t - t₀)) :=
  rfl

/-- Almost-everywhere representative formula for `shiftGaussSymbol t₀`. -/
lemma coeFn_shiftGaussSymbol (t₀ : ℝ) :
    (⇑(shiftGaussSymbol t₀) : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦ liehrGaussian (t - t₀) :=
  (memLp_top_shiftGauss t₀).coeFn_toLp

/-- `shiftGaussSymbol t₀` is self-adjoint (real-valued) in `L^∞(ℝ, ℂ)`. -/
lemma star_shiftGaussSymbol (t₀ : ℝ) :
    star (shiftGaussSymbol t₀) = shiftGaussSymbol t₀ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (shiftGaussSymbol t₀), coeFn_shiftGaussSymbol t₀] with t hs hc
  rw [hs, Pi.star_apply, hc, star_liehrGaussian]

/-- Wright's bounded linear operator $T_\lambda : L^2(\mathbb{R}, \mathbb{C}) \to
L^2(\mathbb{R}, \mathbb{C})$ given by $T_\lambda f = \mathfrak{F}(\varphi(\cdot - \lambda) f)$,
where $\varphi(t) = e^{-\pi t^2}$ is Liehr's Gaussian window. -/
def wrightOp (t₀ : ℝ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))) ∘L
    MeasureTheory.Lp.multiplicationOperator (shiftGaussSymbol t₀)

/-- Definitional unfolding of `wrightOp`. -/
lemma wrightOp_def (t₀ : ℝ) :
    wrightOp t₀ = ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))) ∘L
      MeasureTheory.Lp.multiplicationOperator (shiftGaussSymbol t₀) := rfl

/-- Integrability of the Gaussian-windowed product `t ↦ liehrGaussian (t - t₀) * f t` for
every `t₀ : ℝ` and `f ∈ L²(ℝ, ℂ)`. -/
theorem integrable_shiftGauss_mul (t₀ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun t : ℝ ↦ liehrGaussian (t - t₀) * (f : ℝ → ℂ) t) (volume : Measure ℝ) := by
  have hg : MemLp (fun t : ℝ ↦ liehrGaussian (t - t₀)) 2 (volume : Measure ℝ) :=
    memLp_two_liehrGaussian.comp_measurePreserving (measurePreserving_sub_right volume t₀)
  exact hg.integrable_mul (Lp.memLp f)

/-- Square-integrability of `t ↦ liehrGaussian (t - t₀) * f t` for every `t₀ : ℝ` and
`f ∈ L²(ℝ, ℂ)`. -/
theorem memLp_two_shiftGauss_mul (t₀ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun t : ℝ ↦ liehrGaussian (t - t₀) * (f : ℝ → ℂ) t) 2 (volume : Measure ℝ) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ liehrGaussian (t - t₀) * (f : ℝ → ℂ) t)
      (volume : Measure ℝ) :=
    (continuous_liehrGaussian.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  refine (Lp.memLp f).norm.mono' hmeas (.of_forall fun t ↦ ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_shiftGauss_le_one t₀ t)

/-- Almost-everywhere formula for the inverse Fourier transform of `wrightOp t₀ f`. -/
theorem coeFn_fourierInv_wrightOp (t₀ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm (wrightOp t₀ f)) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ liehrGaussian (t - t₀) * (f : ℝ → ℂ) t := by
  rw [wrightOp_def, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_coe'',
    (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply]
  filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (shiftGaussSymbol t₀) f,
    coeFn_shiftGaussSymbol t₀] with t hm hs
  rw [hm, smul_eq_mul, hs]

/-- Exact representation of `wrightOp t₀ f` as the `L²` Fourier transform of
`t ↦ liehrGaussian (t - t₀) * f t`. -/
theorem wrightOp_eq_fourierTransform_toLp (t₀ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    wrightOp t₀ f = MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ
      ((memLp_two_shiftGauss_mul t₀ f).toLp
        (fun t : ℝ ↦ liehrGaussian (t - t₀) * (f : ℝ → ℂ) t)) := by
  apply (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.injective
  rw [(MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply]
  apply Lp.ext
  exact (coeFn_fourierInv_wrightOp t₀ f).trans (memLp_two_shiftGauss_mul t₀ f).coeFn_toLp.symm

/-- Almost-everywhere evaluation of `wrightOp t₀ f` as Liehr's Gabor transform `gaborTransform`. -/
theorem coeFn_wrightOp_eq_gaborTransform (t₀ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(wrightOp t₀ f) : ℝ → ℂ) =ᵐ[volume] fun ω : ℝ ↦ gaborTransform f t₀ ω := by
  rw [wrightOp_eq_fourierTransform_toLp t₀ f]
  have hcoe : (⇑(MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ((memLp_two_shiftGauss_mul t₀ f).toLp
      (fun t : ℝ ↦ liehrGaussian (t - t₀) * (f : ℝ → ℂ) t))) : ℝ → ℂ) =ᵐ[volume]
      𝓕 (fun t : ℝ ↦ liehrGaussian (t - t₀) * (f : ℝ → ℂ) t) :=
    (integrable_shiftGauss_mul t₀ f).coeFn_fourier_toLp (memLp_two_shiftGauss_mul t₀ f)
  filter_upwards [hcoe] with ω hω
  rw [hω, Real.fourier_eq', gaborTransform_eq_integral]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [show ↑(-2 * Real.pi * (ω * t)) * Complex.I =
    -2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ) by push_cast; ring]
  ring

/-- Injectivity of `wrightOp t₀` on `L²(ℝ, ℂ)` for every `t₀ : ℝ`. -/
theorem wrightOp_injective (t₀ : ℝ) : Function.Injective (wrightOp t₀) := by
  intro f h hfh
  have hae : (fun t : ℝ ↦ liehrGaussian (t - t₀) * (f : ℝ → ℂ) t) =ᵐ[volume]
      fun t : ℝ ↦ liehrGaussian (t - t₀) * (h : ℝ → ℂ) t := by
    have hinv := congrArg (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm hfh
    exact (coeFn_fourierInv_wrightOp t₀ f).symm.trans
      ((Lp.ext_iff.mp hinv).trans (coeFn_fourierInv_wrightOp t₀ h))
  apply Lp.ext
  filter_upwards [hae] with t ht
  exact mul_left_cancel₀ (liehrGaussian_ne_zero (t - t₀)) ht

/-- Injectivity of the parameter map `t₀ ↦ wrightOp t₀`. -/
theorem wrightOp_param_injective : Function.Injective wrightOp := by
  intro t₁ t₂ ht
  have heq : wrightOp t₁ liehrGaussianLp = wrightOp t₂ liehrGaussianLp := by rw [ht]
  have hinv := congrArg (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm heq
  have hae : (fun t : ℝ ↦ liehrGaussian (t - t₁) * liehrGaussian t) =ᵐ[volume]
      fun t : ℝ ↦ liehrGaussian (t - t₂) * liehrGaussian t := by
    filter_upwards [coeFn_fourierInv_wrightOp t₁ liehrGaussianLp,
      coeFn_fourierInv_wrightOp t₂ liehrGaussianLp, coeFn_liehrGaussianLp,
      Lp.ext_iff.mp hinv] with t h1 h2 hg h3
    rw [← hg, ← h1, h3, h2]
  have hc1 : Continuous (fun t : ℝ ↦ liehrGaussian (t - t₁) * liehrGaussian t) :=
    (continuous_liehrGaussian.comp (continuous_id.sub continuous_const)).mul
      continuous_liehrGaussian
  have hc2 : Continuous (fun t : ℝ ↦ liehrGaussian (t - t₂) * liehrGaussian t) :=
    (continuous_liehrGaussian.comp (continuous_id.sub continuous_const)).mul
      continuous_liehrGaussian
  have hpt := (hc1.ae_eq_iff_eq (volume : Measure ℝ) hc2).mp hae
  have ht1 : liehrGaussian (t₁ - t₁) = liehrGaussian (t₁ - t₂) :=
    mul_right_cancel₀ (liehrGaussian_ne_zero t₁) (congrFun hpt t₁)
  rw [sub_self, liehrGaussian_eq_ofReal, liehrGaussian_eq_ofReal, Complex.ofReal_inj,
    zero_pow two_ne_zero, mul_zero, neg_zero, Real.exp_zero, eq_comm, Real.exp_eq_one_iff] at ht1
  have hsq : (t₁ - t₂) ^ 2 = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp ht1)).resolve_left Real.pi_ne_zero
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- The self-adjoint companion operator $T_\lambda \circ \mathfrak{F}^{-1}$ on `L²(ℝ, ℂ)`. -/
def wrightSelfAdjointOp (t₀ : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  wrightOp t₀ ∘L ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))

/-- Definitional unfolding of `wrightSelfAdjointOp`. -/
lemma wrightSelfAdjointOp_def (t₀ : ℝ) :
    wrightSelfAdjointOp t₀ = wrightOp t₀ ∘L
      ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := rfl

/-- Evaluation formula for `wrightSelfAdjointOp`. -/
@[simp, grind =]
lemma wrightSelfAdjointOp_apply (t₀ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    wrightSelfAdjointOp t₀ f = wrightOp t₀ ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm f) :=
  rfl

/-- Every `wrightSelfAdjointOp t₀` (`t₀ : ℝ`) is a self-adjoint bounded operator on `L²(ℝ, ℂ)`. -/
theorem isSelfAdjoint_wrightSelfAdjointOp (t₀ : ℝ) : IsSelfAdjoint (wrightSelfAdjointOp t₀) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  let FT := MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ
  let M := MeasureTheory.Lp.multiplicationOperator (E := ℂ) (shiftGaussSymbol t₀)
  have hfg : ∀ u : Lp ℂ 2 (volume : Measure ℝ),
      (wrightSelfAdjointOp t₀) u = FT (M (FT.symm u)) := fun u ↦ by
    rw [wrightSelfAdjointOp_apply, wrightOp_def]; rfl
  simp only [ContinuousLinearMap.coe_coe]
  rw [hfg f, hfg g]
  calc ⟪FT (M (FT.symm f)), g⟫_ℂ
      = ⟪FT (M (FT.symm f)), FT (FT.symm g)⟫_ℂ := by rw [FT.apply_symm_apply g]
    _ = ⟪M (FT.symm f), FT.symm g⟫_ℂ := FT.inner_map_map _ _
    _ = ⟪FT.symm f, ContinuousLinearMap.adjoint (𝕜 := ℂ) M (FT.symm g)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right M _ _).symm
    _ = ⟪FT.symm f, M (FT.symm g)⟫_ℂ := by
        rw [MeasureTheory.Lp.adjoint_multiplicationOperator, star_shiftGaussSymbol]
    _ = ⟪FT (FT.symm f), FT (M (FT.symm g))⟫_ℂ := (FT.inner_map_map _ _).symm
    _ = ⟪f, FT (M (FT.symm g))⟫_ℂ := by rw [FT.apply_symm_apply f]

/-- Adjoint identity `adjoint (wrightSelfAdjointOp t₀) = wrightSelfAdjointOp t₀`. -/
theorem adjoint_wrightSelfAdjointOp (t₀ : ℝ) :
    ContinuousLinearMap.adjoint (wrightSelfAdjointOp t₀) = wrightSelfAdjointOp t₀ :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_wrightSelfAdjointOp t₀)

/-- Injectivity of `wrightSelfAdjointOp t₀` on `L²(ℝ, ℂ)` for every `t₀ : ℝ`. -/
theorem wrightSelfAdjointOp_injective (t₀ : ℝ) : Function.Injective (wrightSelfAdjointOp t₀) :=
  (wrightOp_injective t₀).comp (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.injective

/-- Injectivity of the parameter map `t₀ ↦ wrightSelfAdjointOp t₀`. -/
theorem wrightSelfAdjointOp_param_injective : Function.Injective wrightSelfAdjointOp := by
  intro t₁ t₂ ht
  refine wrightOp_param_injective (ContinuousLinearMap.ext fun f ↦ ?_)
  have heq := DFunLike.congr_fun ht (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ f)
  simpa only [wrightSelfAdjointOp_apply, LinearIsometryEquiv.symm_apply_apply] using heq

private lemma ae_norm_wrightOp_eq_iff (t₀ : ℝ) (f h : Lp ℂ 2 (volume : Measure ℝ)) :
    (∀ᵐ ω ∂(volume : Measure ℝ), ‖(wrightOp t₀ f : ℝ → ℂ) ω‖ = ‖(wrightOp t₀ h : ℝ → ℂ) ω‖) ↔
      ∀ ω : ℝ, ‖gaborTransform f t₀ ω‖ = ‖gaborTransform h t₀ ω‖ := by
  have hae :
      (∀ᵐ ω ∂(volume : Measure ℝ),
        ‖(wrightOp t₀ f : ℝ → ℂ) ω‖ = ‖(wrightOp t₀ h : ℝ → ℂ) ω‖) ↔
        ((fun ω : ℝ ↦ ‖gaborTransform f t₀ ω‖) =ᵐ[volume]
          fun ω : ℝ ↦ ‖gaborTransform h t₀ ω‖) := by
    refine eventually_congr ?_
    filter_upwards [coeFn_wrightOp_eq_gaborTransform t₀ f,
      coeFn_wrightOp_eq_gaborTransform t₀ h] with ω hf hh
    rw [hf, hh]
  have hcf : Continuous (fun ω : ℝ ↦ ‖gaborTransform f t₀ ω‖) :=
    ((continuous_gaborTransform f).comp (continuous_const.prodMk continuous_id)).norm
  have hch : Continuous (fun ω : ℝ ↦ ‖gaborTransform h t₀ ω‖) :=
    ((continuous_gaborTransform h).comp (continuous_const.prodMk continuous_id)).norm
  rw [hae, hcf.ae_eq_iff_eq (volume : Measure ℝ) hch, funext_iff]

/-- Wright's operator family `{wrightOp λ | λ ∈ Λ}` does phase retrieval on `L²(ℝ, ℂ)` if and
only if `Λ` is not contained in an arithmetic progression. -/
theorem doesOperatorPhaseRetrieval_wrightOp_image_iff (Λ : Set ℝ) :
    DoesOperatorPhaseRetrieval (wrightOp '' Λ) ↔ ¬ IsInArithProg Λ := by
  rw [doesOperatorPhaseRetrieval_iff, ← isGaborPhaseRetrievalSet_univ_prod_univ_iff Λ,
    isGaborPhaseRetrievalSet_iff]
  constructor
  · intro hOPR f _ h _ hnorm
    refine hOPR f h ?_
    rintro _ ⟨t₀, ht₀, rfl⟩
    exact (ae_norm_wrightOp_eq_iff t₀ f h).mpr fun ω ↦ hnorm (t₀, ω) ⟨ht₀, trivial⟩
  · intro hGPR f h hnorm
    refine hGPR f trivial h trivial ?_
    rintro ⟨t₀, ω⟩ ⟨ht₀, -⟩
    exact (ae_norm_wrightOp_eq_iff t₀ f h).mp (hnorm (wrightOp t₀) ⟨t₀, ht₀, rfl⟩) ω

/-- The self-adjoint operator family `{wrightSelfAdjointOp λ | λ ∈ Λ}` does phase retrieval on
`L²(ℝ, ℂ)` if and only if `Λ` is not contained in an arithmetic progression. -/
theorem doesOperatorPhaseRetrieval_wrightSelfAdjointOp_image_iff (Λ : Set ℝ) :
    DoesOperatorPhaseRetrieval (wrightSelfAdjointOp '' Λ) ↔ ¬ IsInArithProg Λ := by
  have himg : wrightSelfAdjointOp '' Λ =
      (fun T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) ↦
        T ∘L ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))) ''
          (wrightOp '' Λ) := by
    rw [Set.image_image]; rfl
  rw [himg, doesOperatorPhaseRetrieval_comp_linearIsometryEquiv_iff,
    doesOperatorPhaseRetrieval_wrightOp_image_iff]

/-- Three-operator specialization: for `β ≠ γ`, `{wrightSelfAdjointOp α, wrightSelfAdjointOp β,
wrightSelfAdjointOp γ}` does phase retrieval on `L²(ℝ, ℂ)` if and only if `(β - α) / (γ - β)` is
not rational. -/
theorem doesOperatorPhaseRetrieval_wrightSelfAdjointOp_triple_iff {α β γ : ℝ} (hβγ : β ≠ γ) :
    DoesOperatorPhaseRetrieval
        ({wrightSelfAdjointOp α, wrightSelfAdjointOp β, wrightSelfAdjointOp γ} : Set _) ↔
      ¬ ∃ q : ℚ, (β - α) / (γ - β) = (q : ℝ) := by
  have himg : wrightSelfAdjointOp '' ({α, β, γ} : Set ℝ) =
      ({wrightSelfAdjointOp α, wrightSelfAdjointOp β, wrightSelfAdjointOp γ} : Set _) := by
    simp [Set.image_insert_eq]
  rw [← himg, doesOperatorPhaseRetrieval_wrightSelfAdjointOp_image_iff,
    isInArithProg_triple_iff_exists_rat hβγ]

/-- Irrationality form for three self-adjoint Wright operators: for `β ≠ γ`,
`{wrightSelfAdjointOp α, wrightSelfAdjointOp β, wrightSelfAdjointOp γ}` does phase retrieval if
and only if `Irrational ((β - α) / (γ - β))`. -/
theorem doesOperatorPhaseRetrieval_wrightSelfAdjointOp_triple_iff_irrational
    {α β γ : ℝ} (hβγ : β ≠ γ) :
    DoesOperatorPhaseRetrieval
        ({wrightSelfAdjointOp α, wrightSelfAdjointOp β, wrightSelfAdjointOp γ} : Set _) ↔
      Irrational ((β - α) / (γ - β)) := by
  rw [doesOperatorPhaseRetrieval_wrightSelfAdjointOp_triple_iff hβγ, Irrational, Set.mem_range]
  constructor <;> intro h ⟨q, hq⟩ <;> exact h ⟨q, hq.symm⟩

/-- Combined self-adjointness and phase-retrieval characterization for three Wright operators
`wrightSelfAdjointOp α`, `wrightSelfAdjointOp β`, `wrightSelfAdjointOp γ` with `β ≠ γ`. -/
theorem thm_wright_selfAdjoint_triple {α β γ : ℝ} (hβγ : β ≠ γ) :
    IsSelfAdjoint (wrightSelfAdjointOp α) ∧
      IsSelfAdjoint (wrightSelfAdjointOp β) ∧
      IsSelfAdjoint (wrightSelfAdjointOp γ) ∧
      (DoesOperatorPhaseRetrieval
          ({wrightSelfAdjointOp α, wrightSelfAdjointOp β, wrightSelfAdjointOp γ} : Set _) ↔
        Irrational ((β - α) / (γ - β))) :=
  ⟨isSelfAdjoint_wrightSelfAdjointOp α, isSelfAdjoint_wrightSelfAdjointOp β,
    isSelfAdjoint_wrightSelfAdjointOp γ,
    doesOperatorPhaseRetrieval_wrightSelfAdjointOp_triple_iff_irrational hβγ⟩

/-- Active positive witness: `{wrightOp 0, wrightOp 1, wrightOp √2}` does phase retrieval on
`L²(ℝ, ℂ)`. -/
theorem doesOperatorPhaseRetrieval_wrightOp_zero_one_sqrt_two :
    DoesOperatorPhaseRetrieval
      ({wrightOp 0, wrightOp 1, wrightOp (Real.sqrt 2)} : Set _) := by
  have himg : wrightOp '' ({0, 1, Real.sqrt 2} : Set ℝ) =
      ({wrightOp 0, wrightOp 1, wrightOp (Real.sqrt 2)} : Set _) := by
    simp [Set.image_insert_eq]
  rw [← himg, doesOperatorPhaseRetrieval_wrightOp_image_iff]
  exact not_isInArithProg_zero_one_sqrt_two

/-- Negative witness: `{wrightOp 0, wrightOp 1, wrightOp 2}` does not do phase retrieval on
`L²(ℝ, ℂ)`. -/
theorem not_doesOperatorPhaseRetrieval_wrightOp_zero_one_two :
    ¬ DoesOperatorPhaseRetrieval ({wrightOp 0, wrightOp 1, wrightOp 2} : Set _) := by
  have himg : wrightOp '' ({0, 1, 2} : Set ℝ) =
      ({wrightOp 0, wrightOp 1, wrightOp 2} : Set _) := by
    simp [Set.image_insert_eq]
  rw [← himg, doesOperatorPhaseRetrieval_wrightOp_image_iff]
  exact not_not.mpr isInArithProg_zero_one_two

private lemma one_ne_sqrt_two : (1 : ℝ) ≠ Real.sqrt 2 := by
  intro h
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
  rw [one_pow, Real.sq_sqrt zero_le_two] at hsq
  norm_num at hsq

/-- Active positive witness: `{wrightSelfAdjointOp 0, wrightSelfAdjointOp 1,
wrightSelfAdjointOp √2}` does phase retrieval on `L²(ℝ, ℂ)`. -/
theorem doesOperatorPhaseRetrieval_wrightSelfAdjointOp_zero_one_sqrt_two :
    DoesOperatorPhaseRetrieval
      ({wrightSelfAdjointOp 0, wrightSelfAdjointOp 1, wrightSelfAdjointOp (Real.sqrt 2)} : Set _) :=
  (doesOperatorPhaseRetrieval_wrightSelfAdjointOp_triple_iff_irrational one_ne_sqrt_two).mpr (by
    have hratio : ((1 : ℝ) - 0) / (Real.sqrt 2 - 1) = Real.sqrt 2 + 1 := by
      have hsqrt : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by
        nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
      have hne : Real.sqrt 2 - 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hsqrt; norm_num at hsqrt
      rw [sub_zero, div_eq_iff hne]
      linarith
    rw [hratio]
    simpa only [Nat.cast_one] using irrational_sqrt_two.add_natCast 1)

/-- Negative witness: `{wrightSelfAdjointOp 0, wrightSelfAdjointOp 1, wrightSelfAdjointOp 2}`
does not do phase retrieval on `L²(ℝ, ℂ)`. -/
theorem not_doesOperatorPhaseRetrieval_wrightSelfAdjointOp_zero_one_two :
    ¬ DoesOperatorPhaseRetrieval
      ({wrightSelfAdjointOp 0, wrightSelfAdjointOp 1, wrightSelfAdjointOp 2} : Set _) := by
  rw [doesOperatorPhaseRetrieval_wrightSelfAdjointOp_triple_iff
    (by norm_num : (1 : ℝ) ≠ 2)]
  push Not
  exact ⟨1, by norm_num⟩

/-- Existence of three pairwise distinct self-adjoint bounded operators on `L²(ℝ, ℂ)` doing
phase retrieval (self-adjoint Wright conjecture). -/
theorem exists_three_isSelfAdjoint_doesOperatorPhaseRetrieval :
    ∃ T₁ T₂ T₃ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      T₁ ≠ T₂ ∧ T₁ ≠ T₃ ∧ T₂ ≠ T₃ ∧
      IsSelfAdjoint T₁ ∧ IsSelfAdjoint T₂ ∧ IsSelfAdjoint T₃ ∧
      DoesOperatorPhaseRetrieval ({T₁, T₂, T₃} : Set _) := by
  have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
  have h0s : (0 : ℝ) ≠ Real.sqrt 2 := (Real.sqrt_pos.mpr zero_lt_two).ne
  exact ⟨wrightSelfAdjointOp 0, wrightSelfAdjointOp 1, wrightSelfAdjointOp (Real.sqrt 2),
    wrightSelfAdjointOp_param_injective.ne h01,
    wrightSelfAdjointOp_param_injective.ne h0s,
    wrightSelfAdjointOp_param_injective.ne one_ne_sqrt_two,
    isSelfAdjoint_wrightSelfAdjointOp 0,
    isSelfAdjoint_wrightSelfAdjointOp 1,
    isSelfAdjoint_wrightSelfAdjointOp (Real.sqrt 2),
    doesOperatorPhaseRetrieval_wrightSelfAdjointOp_zero_one_sqrt_two⟩

end WrightOperators

end Papers.arxiv_2308_05722

end
