module

public import Papers.arxiv_2312_08637.Indecomposable

/-!
# Semigroup Decomposition Propositions and Corollaries in $\Theta$

This module formalizes Propositions `\ref{pr3}` and `\ref{pr4}`, Corollary `\ref{co2}`, and
Remark `\ref{re2}` from Section 3 (lines 541–661) of Gennadiy Feldman, *Arithmetic of a certain
semigroup of probability distributions on the group $\mathbb{R} \times \mathbb{Z}(2)$*
(`arXiv:2312.08637`).

## Main declarations

* `Papers.arxiv_2312_08637.IsGaussianConvZ2.of_dirac`: every degenerate distribution on
  `ℝ × ZMod 2` belongs to `Γ(ℝ) * M¹(ℤ(2))`.
* `Papers.arxiv_2312_08637.proposition_3`: Proposition `\ref{pr3}`: every nondegenerate
  `μ ∈ Θ` lies in `Γ(ℝ) * M¹(ℤ(2))`, is indecomposable, or factors as `ν ∗ γ` with
  `ν ∈ Θ` indecomposable and `γ` a nondegenerate Gaussian distribution on `ℝ`.
* `Papers.arxiv_2312_08637.corollary_2`: Corollary `\ref{co2}`: every
  `μ ∈ Θ \ (Γ(ℝ) * M¹(ℤ(2)))` admits an indecomposable factor.
* `Papers.arxiv_2312_08637.decomposable_not_gaussianConvZ2_step`: inductive step extracting one
  indecomposable factor from a decomposable `μ ∈ Θ \ (Γ(ℝ) * M¹(ℤ(2)))` while keeping the
  cofactor in `Θ \ (Γ(ℝ) * M¹(ℤ(2)))` and decomposable.
* `Papers.arxiv_2312_08637.proposition_4`: Proposition `\ref{pr4}`: every decomposable
  `μ ∈ Θ \ (Γ(ℝ) * M¹(ℤ(2)))` admits a convolution decomposition `μ₁ ∗ ⋯ ∗ μₙ ∗ γₙ` for every
  `n ≥ 1`, with `μⱼ ∈ Θ` indecomposable and `γₙ` a nondegenerate Gaussian distribution on `ℝ`.
* `Papers.arxiv_2312_08637.remark_2_split`,
  `Papers.arxiv_2312_08637.z2_measure_no_indecomposable_factor`: Remark `\ref{re2}`.

## Source correspondence

* `main.tex` (Section 3, lines 541–661):
  * Proposition `\ref{pr3}` (lines 543–598): `proposition_3`.
  * Corollary `\ref{co2}` (lines 599–603): `corollary_2`.
  * Proposition `\ref{pr4}` (lines 605–647): `decomposable_not_gaussianConvZ2_step`,
    `proposition_4`.
  * Remark `\ref{re2}` (lines 649–661): `remark_2_split`,
    `z2_measure_no_indecomposable_factor`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Complex Topology
open scoped ENNReal NNReal Papers.arxiv_2312_08637

namespace Papers.arxiv_2312_08637

/-! ### Helper properties for degenerate and Gaussian factors -/

/-- Every degenerate distribution `Measure.dirac x` on `ℝ × ZMod 2` belongs to
`Γ(ℝ) * M¹(ℤ(2))`. -/
theorem IsGaussianConvZ2.of_dirac (x : ℝ × ZMod 2) :
    IsGaussianConvZ2 (Measure.dirac x) := by
  refine (isGaussianConvZ2_iff (Measure.dirac x)).mpr
    ⟨inferInstance, 0, x.1, if x.2 = 0 then 1 else -1, le_rfl,
      by split_ifs <;> norm_num, fun s l ↦ ?_⟩
  rw [charFunRZ2_dirac, charVal_def]
  rcases zmod2_cases l with rfl | rfl <;> rcases zmod2_cases x.2 with hx | hx <;>
    simp [hx, thetaCharFun_zero, thetaCharFun_one, mul_comm]

/-- A nondegenerate Gaussian distribution `gaussianEmbedded β a` (`0 < a`) is not degenerate. -/
theorem not_isDegenerate_gaussianEmbedded {β a : ℝ} (ha : 0 < a) :
    ¬ IsDegenerate (gaussianEmbedded β a) := by
  rintro ⟨x, hx⟩
  have hn := congrArg norm (congrArg (fun ρ ↦ charFunRZ2 ρ 1 0) hx)
  rw [charFunRZ2_gaussianEmbedded β ha.le 1 0, charFunRZ2_dirac, norm_charVal,
    Complex.norm_exp] at hn
  have hre : (-(a : ℂ) * ((1 : ℝ) : ℂ) ^ 2 + Complex.I * (β : ℂ) * ((1 : ℝ) : ℂ)).re = -a := by
    simp
  rw [hre] at hn
  have hlt1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  linarith

/-- Every indecomposable distribution is nondegenerate. -/
theorem IsIndecomposable.not_isDegenerate {μ : Measure (ℝ × ZMod 2)} (h : IsIndecomposable μ) :
    ¬ IsDegenerate μ :=
  ((isIndecomposable_def μ).mp h).2.1

/-- Convolution of two nondegenerate probability distributions is decomposable. -/
theorem isDecomposable_of_conv_nondegenerate {μ₁ μ₂ : Measure (ℝ × ZMod 2)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hnd₁ : ¬ IsDegenerate μ₁) (hnd₂ : ¬ IsDegenerate μ₂) :
    IsDecomposable (μ₁ ∗ μ₂) :=
  (isDecomposable_def (μ₁ ∗ μ₂)).mpr ⟨inferInstance, μ₁, μ₂, inferInstance, hnd₁,
    inferInstance, hnd₂, rfl⟩

private lemma eq_dirac_neg_of_conv_dirac_conv {μ η : Measure (ℝ × ZMod 2)}
    [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hne : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l ≠ 0)
    (x : ℝ × ZMod 2) (h : μ = (μ ∗ Measure.dirac x) ∗ η) :
    η = Measure.dirac (-x) := by
  refine ext_of_charFunRZ2 fun s l ↦ ?_
  have hs := congrArg (fun ρ ↦ charFunRZ2 ρ s l) h
  rw [charFunRZ2_conv, charFunRZ2_conv, charFunRZ2_dirac] at hs
  rw [charFunRZ2_dirac]
  have h1 : charFunRZ2 μ s l * 1 =
      charFunRZ2 μ s l * (charVal x (s, l) * charFunRZ2 η s l) := by
    calc charFunRZ2 μ s l * 1 = charFunRZ2 μ s l := mul_one _
      _ = (charFunRZ2 μ s l * charVal x (s, l)) * charFunRZ2 η s l := hs
      _ = charFunRZ2 μ s l * (charVal x (s, l) * charFunRZ2 η s l) := mul_assoc _ _ _
  have h2 := mul_left_cancel₀ (hne s l) h1
  have h3 : charVal x (s, l) * charVal (-x) (s, l) = 1 := by
    rw [← charVal_add_left, add_neg_cancel]
    simp [charVal_def]
  calc charFunRZ2 η s l = 1 * charFunRZ2 η s l := (one_mul _).symm
    _ = (charVal (-x) (s, l) * charVal x (s, l)) * charFunRZ2 η s l := by
        rw [mul_comm (charVal (-x) (s, l))]
        exact congrArg (· * charFunRZ2 η s l) h3.symm
    _ = charVal (-x) (s, l) * (charVal x (s, l) * charFunRZ2 η s l) := mul_assoc _ _ _
    _ = charVal (-x) (s, l) * 1 := by rw [← h2]
    _ = charVal (-x) (s, l) := mul_one _

/-! ### Proposition `\ref{pr3}` and Corollary `\ref{co2}` -/

private lemma exists_indecomposable_conv_gaussian_of_cond14_12_2
    {μ : Measure (ℝ × ZMod 2)} [IsProbabilityMeasure μ]
    {σ σ' β β' κ : ℝ} (h15_3 : Cond15_3 σ σ' β β' κ) (h14 : Cond14_12_2 σ σ' β β' κ)
    (hcf : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = thetaCharFun σ σ' β β' κ s l) :
    ∃ (ν : Measure (ℝ × ZMod 2)) (a : ℝ),
      InTheta ν ∧ IsIndecomposable ν ∧ 0 < a ∧ μ = ν ∗ gaussianEmbedded 0 a := by
  obtain ⟨hσ'_pos, hσ'_lt, hκ_pos, _⟩ := (cond15_3_def σ σ' β β' κ).mp h15_3
  obtain ⟨_, _, _, hκ_lt⟩ := (cond14_12_2_def σ σ' β β' κ).mp h14
  have hσ_pos : 0 < σ := hσ'_pos.trans hσ'_lt
  set b : ℝ := Real.exp (-((β - β') ^ 2 / (4 * (σ - σ'))))
  have hb_pos : 0 < b := Real.exp_pos _
  have hb_le_one : b ≤ 1 := by
    dsimp [b]
    rw [Real.exp_le_one_iff]
    have hnum : 0 ≤ (β - β') ^ 2 := sq_nonneg _
    have hden : 0 < 4 * (σ - σ') := by linarith
    have hdiv : 0 ≤ (β - β') ^ 2 / (4 * (σ - σ')) := div_nonneg hnum hden.le
    linarith
  have hratio_lt_one : σ' / σ < 1 := (div_lt_one hσ_pos).mpr hσ'_lt
  have hsqrt_lt_one : Real.sqrt (σ' / σ) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    norm_num
    exact hratio_lt_one
  have hκ_lt_b : |κ| < b := by
    calc |κ| < Real.sqrt (σ' / σ) * b := hκ_lt
      _ < 1 * b := mul_lt_mul_of_pos_right hsqrt_lt_one hb_pos
      _ = b := one_mul b
  have hκ_sq_lt_b_sq : κ ^ 2 < b ^ 2 := by
    have habs_sq : |κ| ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rwa [abs_abs, abs_of_pos hb_pos])
    simpa [sq_abs] using habs_sq
  have hden_pos : 0 < b ^ 2 - κ ^ 2 := sub_pos.mpr hκ_sq_lt_b_sq
  have hκ_sq_lt_ratio : κ ^ 2 < (σ' / σ) * b ^ 2 := by
    have hsq : |κ| ^ 2 < (Real.sqrt (σ' / σ) * b) ^ 2 := by
      exact sq_lt_sq.mpr (by rwa [abs_abs, abs_of_pos (mul_pos (Real.sqrt_pos.mpr
        (div_pos hσ'_pos hσ_pos)) hb_pos)])
    rw [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg hσ'_pos.le hσ_pos.le)] at hsq
    exact hsq
  have hnum_pos : 0 < σ' * b ^ 2 - σ * κ ^ 2 := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hσ_pos] at hκ_sq_lt_ratio
    linarith
  set a : ℝ := (σ * κ ^ 2 - σ' * b ^ 2) / (κ ^ 2 - b ^ 2)
  have ha_eq : a = (σ' * b ^ 2 - σ * κ ^ 2) / (b ^ 2 - κ ^ 2) := by
    dsimp [a]
    have h1 : σ * κ ^ 2 - σ' * b ^ 2 = -(σ' * b ^ 2 - σ * κ ^ 2) := by ring
    have h2 : κ ^ 2 - b ^ 2 = -(b ^ 2 - κ ^ 2) := by ring
    rw [h1, h2, neg_div_neg_eq]
  have ha_pos : 0 < a := by
    rw [ha_eq]
    exact div_pos hnum_pos hden_pos
  have hκ_ne : κ ≠ 0 := abs_pos.mp hκ_pos
  have hσ'_sub_a : σ' - a = (σ - σ') * κ ^ 2 / (b ^ 2 - κ ^ 2) := by
    rw [ha_eq]
    field_simp [hden_pos.ne']
    ring
  have ha_lt_σ' : a < σ' := by
    have hpos : 0 < σ' - a := by
      rw [hσ'_sub_a]
      exact div_pos (mul_pos (sub_pos.mpr hσ'_lt) (sq_pos_of_ne_zero hκ_ne)) hden_pos
    linarith
  have hσ_sub_a : σ - a = (σ - σ') * b ^ 2 / (b ^ 2 - κ ^ 2) := by
    rw [ha_eq]
    field_simp [hden_pos.ne']
    ring
  have hσ'_sub_lt : σ' - a < σ - a := by linarith
  have hratio_eq : (σ' - a) / (σ - a) = (|κ| / b) ^ 2 := by
    rw [hσ'_sub_a, hσ_sub_a, div_div_div_cancel_right₀ hden_pos.ne',
      mul_div_mul_left _ _ (sub_pos.mpr hσ'_lt).ne', div_pow, sq_abs]
  have h11_nu : Cond11_12_7 (σ - a) (σ' - a) β β' κ := by
    refine (cond11_12_7_def (σ - a) (σ' - a) β β' κ).mpr ⟨sub_pos.mpr ha_lt_σ', hσ'_sub_lt, ?_⟩
    have hdiff_eq : (σ - a) - (σ' - a) = σ - σ' := by ring
    rw [hdiff_eq, hratio_eq, Real.sqrt_sq (div_nonneg (abs_nonneg κ) hb_pos.le),
      div_mul_cancel₀ _ hb_pos.ne']
  obtain ⟨ν, hν_prob, hν_cf⟩ :=
    exists_probMeasure_thetaCharFun (by linarith) (by linarith) (Or.inl h11_nu.cond15_3)
  have hν_theta : InTheta ν :=
    (inTheta_def ν).mpr ⟨hν_prob, σ - a, σ' - a, β, β', κ, by linarith, by linarith,
      Or.inl h11_nu.cond15_3, hν_cf⟩
  have hν_ind : IsIndecomposable ν := InTheta.isIndecomposable_of_cond11_12_7 h11_nu hν_cf
  refine ⟨ν, a, hν_theta, hν_ind, ha_pos, ext_of_charFunRZ2 fun s l ↦ ?_⟩
  rw [hcf s l, charFunRZ2_conv, hν_cf s l, charFunRZ2_gaussianEmbedded 0 ha_pos.le s l]
  rcases zmod2_cases l with rfl | rfl
  · simp only [thetaCharFun_zero, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp only [thetaCharFun_one]
    rw [mul_assoc (κ : ℂ), ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- **Proposition `\ref{pr3}`** (lines 543–598): let `μ ∈ Θ` be nondegenerate. Then either
`μ ∈ Γ(ℝ) * M¹(ℤ(2))`, or `μ` is indecomposable, or `μ = ν ∗ gaussianEmbedded 0 a` where
`ν ∈ Θ` is indecomposable and `a > 0` (so `gaussianEmbedded 0 a` is a nondegenerate Gaussian
distribution on `ℝ`). -/
theorem proposition_3 {μ : Measure (ℝ × ZMod 2)} (hμ : InTheta μ) (_hnd : ¬ IsDegenerate μ) :
    IsGaussianConvZ2 μ ∨ IsIndecomposable μ ∨
      ∃ (ν : Measure (ℝ × ZMod 2)) (a : ℝ),
        InTheta ν ∧ IsIndecomposable ν ∧ 0 < a ∧ μ = ν ∗ gaussianEmbedded 0 a := by
  by_cases hg : IsGaussianConvZ2 μ
  · exact Or.inl hg
  right
  obtain ⟨hprob, σ, σ', β, β', κ, _, _, h15_3, hcf⟩ :=
    (inTheta_not_isGaussianConvZ2_iff μ).mp ⟨hμ, hg⟩
  by_cases h11 : Cond11_12_7 σ σ' β β' κ
  · exact Or.inl (InTheta.isIndecomposable_of_cond11_12_7 h11 hcf)
  right
  obtain ⟨hσ'_pos, hσ'_lt, hκ_pos, hκ_le⟩ := (cond15_3_def σ σ' β β' κ).mp h15_3
  have h14 : Cond14_12_2 σ σ' β β' κ :=
    (cond14_12_2_def σ σ' β β' κ).mpr ⟨hσ'_pos, hσ'_lt, hκ_pos,
      lt_of_le_of_ne hκ_le fun heq ↦ h11 ((cond11_12_7_def σ σ' β β' κ).mpr ⟨hσ'_pos, hσ'_lt, heq⟩)⟩
  exact exists_indecomposable_conv_gaussian_of_cond14_12_2 h15_3 h14 hcf

/-- **Corollary `\ref{co2}`** (lines 599–603): every distribution `μ ∈ Θ \ (Γ(ℝ) * M¹(ℤ(2)))`
has an indecomposable factor. -/
theorem corollary_2 {μ : Measure (ℝ × ZMod 2)} (hμ : InTheta μ) (hg : ¬ IsGaussianConvZ2 μ) :
    ∃ ν : Measure (ℝ × ZMod 2), IsFactor ν μ ∧ IsIndecomposable ν := by
  have hnd : ¬ IsDegenerate μ := by
    rintro ⟨x, rfl⟩
    exact hg (IsGaussianConvZ2.of_dirac x)
  have : IsProbabilityMeasure μ := ((inTheta_def μ).mp hμ).1
  rcases proposition_3 hμ hnd with hg' | hind | ⟨ν, a, _, hν_ind, ha, hconv⟩
  · exact False.elim (hg hg')
  · exact ⟨μ, (isFactor_def μ μ).mpr ⟨inferInstance, Measure.dirac 0, inferInstance,
      (Measure.conv_dirac_zero μ).symm⟩, hind⟩
  · exact ⟨ν, (isFactor_def ν μ).mpr ⟨((inTheta_def ν).mp ‹_›).1, gaussianEmbedded 0 a,
      inferInstance, hconv⟩, hν_ind⟩

/-! ### Proposition `\ref{pr4}` and Remark `\ref{re2}` -/

/-- Inductive step in the proof of Proposition `\ref{pr4}` (lines 616–647): if `μ ∈ Θ` lies
outside `Γ(ℝ) * M¹(ℤ(2))` and is decomposable, then `μ = μ₁ ∗ ν` where `μ₁ ∈ Θ` is
indecomposable and `ν ∈ Θ \ (Γ(ℝ) * M¹(ℤ(2)))` is decomposable. -/
theorem decomposable_not_gaussianConvZ2_step
    {μ : Measure (ℝ × ZMod 2)} (hμ : InTheta μ) (hg : ¬ IsGaussianConvZ2 μ)
    (hdec : IsDecomposable μ) :
    ∃ μ₁ ν : Measure (ℝ × ZMod 2),
      InTheta μ₁ ∧ IsIndecomposable μ₁ ∧
      InTheta ν ∧ ¬ IsGaussianConvZ2 ν ∧ IsDecomposable ν ∧
      μ = μ₁ ∗ ν := by
  obtain ⟨_, σ, σ', β, β', κ, _, _, h15_3, hcf⟩ :=
    (inTheta_not_isGaussianConvZ2_iff μ).mp ⟨hμ, hg⟩
  obtain ⟨hσ'_pos, hσ'_lt, hκ_pos, hκ_le⟩ := (cond15_3_def σ σ' β β' κ).mp h15_3
  have hσ_pos : 0 < σ := hσ'_pos.trans hσ'_lt
  have hκ_lt : |κ| < Real.sqrt (σ' / σ) * Real.exp (-((β - β') ^ 2 / (4 * (σ - σ')))) := by
    refine lt_of_le_of_ne hκ_le fun heq ↦ ?_
    have h11 : Cond11_12_7 σ σ' β β' κ :=
      (cond11_12_7_def σ σ' β β' κ).mpr ⟨hσ'_pos, hσ'_lt, heq⟩
    have hind := InTheta.isIndecomposable_of_cond11_12_7 h11 hcf
    obtain ⟨_, η₁, η₂, hprob₁, hnd₁, hprob₂, hnd₂, hconv⟩ := (isDecomposable_def μ).mp hdec
    rcases ((isIndecomposable_def μ).mp hind).2.2 η₁
      ((isFactor_def η₁ μ).mpr ⟨hprob₁, η₂, hprob₂, hconv⟩) with hdeg₁ | ⟨x, rfl⟩
    · exact hnd₁ hdeg₁
    · exact hnd₂ ⟨-x, eq_dirac_neg_of_conv_dirac_conv
        (fun s l ↦ hμ.charFunRZ2_ne_zero_of_isIndecomposable hind s l) x hconv⟩
  set m : ℝ := min σ' (σ - σ')
  have hm_pos : 0 < m := lt_min hσ'_pos (sub_pos.mpr hσ'_lt)
  let g : ℝ → ℝ := fun δ ↦
    Real.sqrt ((σ' - (1 - δ) * (m * δ)) / (σ - m * δ)) *
      Real.exp (-((β - β') ^ 2 / (4 * ((σ - σ') - m * δ ^ 2)))) *
      Real.sqrt (1 - δ)
  have hg_cont : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun δ : ℝ ↦ (σ' - (1 - δ) * (m * δ)) / (σ - m * δ)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hσ_pos.ne'])
    have h2 : ContinuousAt
        (fun δ : ℝ ↦ Real.exp (-((β - β') ^ 2 / (4 * ((σ - σ') - m * δ ^ 2))))) 0 := by
      refine Real.continuous_exp.continuousAt.comp (ContinuousAt.neg ?_)
      exact ContinuousAt.div continuousAt_const (by fun_prop)
        (by simp [(sub_pos.mpr hσ'_lt).ne'])
    have h3 : ContinuousAt (fun δ : ℝ ↦ Real.sqrt (1 - δ)) 0 := by fun_prop
    exact ((Real.continuous_sqrt.continuousAt.comp h1).mul h2).mul h3
  have hg0 : g 0 = Real.sqrt (σ' / σ) * Real.exp (-((β - β') ^ 2 / (4 * (σ - σ')))) := by
    simp [g]
  have hev_gt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |κ| < g δ :=
    nhdsWithin_le_nhds (hg_cont.tendsto.eventually (Ioi_mem_nhds (hg0 ▸ hκ_lt)))
  have hev_ioo : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨δ, hδ_gt, hδ_pos, hδ_lt⟩ := (hev_gt.and hev_ioo).exists
  set σ₁ : ℝ := m * δ
  set σ₁' : ℝ := (1 - δ) * σ₁
  have hσ₁_pos : 0 < σ₁ := mul_pos hm_pos hδ_pos
  have hσ₁'_pos : 0 < σ₁' := mul_pos (by linarith) hσ₁_pos
  have hσ₁'_lt : σ₁' < σ₁ := by nlinarith
  have hσ₁_lt_σ' : σ₁ < σ' := by
    calc m * δ < m * 1 := mul_lt_mul_of_pos_left (by linarith) hm_pos
      _ = m := mul_one m
      _ ≤ σ' := min_le_left _ _
  have hσ₁_lt_diff : σ₁ < σ - σ' := by
    calc m * δ < m * 1 := mul_lt_mul_of_pos_left (by linarith) hm_pos
      _ = m := mul_one m
      _ ≤ σ - σ' := min_le_right _ _
  set κ₁ : ℝ := Real.sqrt (σ₁' / σ₁)
  have hκ₁_eq : κ₁ = Real.sqrt (1 - δ) := by
    dsimp [κ₁, σ₁']
    rw [mul_div_cancel_right₀ _ hσ₁_pos.ne']
  have hκ₁_pos : 0 < κ₁ := by
    rw [hκ₁_eq]
    exact Real.sqrt_pos.mpr (by linarith)
  have h11_1 : Cond11_12_7 σ₁ σ₁' 0 0 κ₁ := by
    refine (cond11_12_7_def σ₁ σ₁' 0 0 κ₁).mpr ⟨hσ₁'_pos, hσ₁'_lt, ?_⟩
    rw [abs_of_pos hκ₁_pos]
    simp [κ₁]
  obtain ⟨μ₁, hμ₁_prob, hμ₁_cf⟩ :=
    exists_probMeasure_thetaCharFun hσ₁_pos.le hσ₁'_pos.le (Or.inl h11_1.cond15_3)
  have hμ₁_theta : InTheta μ₁ :=
    (inTheta_def μ₁).mpr ⟨hμ₁_prob, σ₁, σ₁', 0, 0, κ₁, hσ₁_pos.le, hσ₁'_pos.le,
      Or.inl h11_1.cond15_3, hμ₁_cf⟩
  have hμ₁_ind : IsIndecomposable μ₁ := InTheta.isIndecomposable_of_cond11_12_7 h11_1 hμ₁_cf
  set τ : ℝ := σ - σ₁
  set τ' : ℝ := σ' - σ₁'
  set ς : ℝ := κ / κ₁
  have hτ'_pos : 0 < τ' := by
    have : σ₁' < σ' := hσ₁'_lt.trans hσ₁_lt_σ'
    linarith
  have hτ'_lt_τ : τ' < τ := by
    have hsub : τ - τ' = (σ - σ') - δ * σ₁ := by
      dsimp [τ, τ', σ₁']
      ring
    have hlt : δ * σ₁ < σ - σ' := by
      calc δ * σ₁ < 1 * σ₁ := mul_lt_mul_of_pos_right (by linarith) hσ₁_pos
        _ = σ₁ := one_mul σ₁
        _ < σ - σ' := hσ₁_lt_diff
    linarith
  have hτ_pos : 0 < τ := hτ'_pos.trans hτ'_lt_τ
  have hς_pos : 0 < |ς| := by
    dsimp [ς]
    rw [abs_div, abs_of_pos hκ₁_pos]
    exact div_pos hκ_pos hκ₁_pos
  have hς_lt : |ς| < Real.sqrt (τ' / τ) * Real.exp (-((β - β') ^ 2 / (4 * (τ - τ')))) := by
    have hdiff_eq : τ - τ' = (σ - σ') - m * δ ^ 2 := by
      dsimp [τ, τ', σ₁', σ₁]
      ring
    have hg_eq : g δ =
        Real.sqrt (τ' / τ) * Real.exp (-((β - β') ^ 2 / (4 * (τ - τ')))) * κ₁ := by
      dsimp [g, τ, τ', σ₁', σ₁]
      rw [hdiff_eq, hκ₁_eq]
    dsimp [ς]
    rw [abs_div, abs_of_pos hκ₁_pos, div_lt_iff₀ hκ₁_pos, ← hg_eq]
    exact hδ_gt
  have h14_nu : Cond14_12_2 τ τ' β β' ς :=
    (cond14_12_2_def τ τ' β β' ς).mpr ⟨hτ'_pos, hτ'_lt_τ, hς_pos, hς_lt⟩
  have h15_3_nu : Cond15_3 τ τ' β β' ς :=
    (cond15_3_def τ τ' β β' ς).mpr ⟨hτ'_pos, hτ'_lt_τ, hς_pos, hς_lt.le⟩
  obtain ⟨ν, hν_prob, hν_cf⟩ :=
    exists_probMeasure_thetaCharFun hτ_pos.le hτ'_pos.le (Or.inl h15_3_nu)
  have hν_theta : InTheta ν :=
    (inTheta_def ν).mpr ⟨hν_prob, τ, τ', β, β', ς, hτ_pos.le, hτ'_pos.le,
      Or.inl h15_3_nu, hν_cf⟩
  have hν_not_g : ¬ IsGaussianConvZ2 ν := by
    intro hgν
    obtain ⟨_, σ₀, β₀, ω, _, _, hν_g_cf⟩ := (isGaussianConvZ2_iff ν).mp hgν
    have heq_cf : ∀ (s : ℝ) (l : ZMod 2),
        thetaCharFun τ τ' β β' ς s l = thetaCharFun σ₀ σ₀ β₀ β₀ ω s l := by
      intro s l
      rw [← hν_cf s l, hν_g_cf s l]
    obtain ⟨rfl, hτ_eq, _, _, _⟩ :=
      thetaCharFun_params_inj_of_ne_zero (abs_pos.mp hς_pos) heq_cf
    exact hτ'_lt_τ.ne hτ_eq
  obtain ⟨η, a, hη_theta, hη_ind, ha, hν_eq⟩ :=
    exists_indecomposable_conv_gaussian_of_cond14_12_2 h15_3_nu h14_nu hν_cf
  have hν_dec : IsDecomposable ν := by
    have : IsProbabilityMeasure η := ((inTheta_def η).mp hη_theta).1
    rw [hν_eq]
    exact isDecomposable_of_conv_nondegenerate hη_ind.not_isDegenerate
      (not_isDegenerate_gaussianEmbedded ha)
  have hconv_mu : μ = μ₁ ∗ ν := by
    refine ext_of_charFunRZ2 fun s l ↦ ?_
    rw [hcf s l, charFunRZ2_conv, hμ₁_cf s l, hν_cf s l, thetaCharFun_mul]
    have h1 : σ₁ + τ = σ := by dsimp [τ]; ring
    have h2 : σ₁' + τ' = σ' := by dsimp [τ']; ring
    have h3 : 0 + β = β := zero_add β
    have h4 : 0 + β' = β' := zero_add β'
    have h5 : κ₁ * ς = κ := mul_div_cancel₀ κ hκ₁_pos.ne'
    rw [h1, h2, h3, h4, h5]
  exact ⟨μ₁, ν, hμ₁_theta, hμ₁_ind, hν_theta, hν_not_g, hν_dec, hconv_mu⟩

private lemma isProbabilityMeasure_foldl_conv (m : ℕ) (f : Fin m → Measure (ℝ × ZMod 2))
    [∀ i, IsProbabilityMeasure (f i)] :
    IsProbabilityMeasure (Fin.foldl m (fun acc i ↦ acc ∗ f i) (Measure.dirac 0)) := by
  have hgen : ∀ (r : ℕ) (g : Fin r → Measure (ℝ × ZMod 2)) (init : Measure (ℝ × ZMod 2)),
      [∀ i, IsProbabilityMeasure (g i)] → [IsProbabilityMeasure init] →
      IsProbabilityMeasure (Fin.foldl r (fun acc i ↦ acc ∗ g i) init) := by
    intro r
    induction r with
    | zero => intro _ init _ hinit; simpa using hinit
    | succ s ih =>
      intro g init _ _
      rw [Fin.foldl_succ]
      exact ih (fun i ↦ g i.succ) (init ∗ g 0)
  exact hgen m f (Measure.dirac 0)

private lemma foldl_conv_cons {k : ℕ} (μ₁ : Measure (ℝ × ZMod 2)) [IsProbabilityMeasure μ₁]
    (μs' : Fin (k + 1) → Measure (ℝ × ZMod 2))
    [∀ i, IsProbabilityMeasure (μs' i)] :
    Fin.foldl (k + 2)
        (fun acc i ↦ acc ∗ (Fin.cons μ₁ μs' : Fin (k + 2) → Measure (ℝ × ZMod 2)) i)
        (Measure.dirac 0) =
      μ₁ ∗ Fin.foldl (k + 1) (fun acc i ↦ acc ∗ μs' i) (Measure.dirac 0) := by
  have hgen : ∀ (m : ℕ) (f : Fin m → Measure (ℝ × ZMod 2)) (init : Measure (ℝ × ZMod 2)),
      [∀ i, IsProbabilityMeasure (f i)] → [IsProbabilityMeasure init] →
      Fin.foldl m (fun acc i ↦ acc ∗ f i) (μ₁ ∗ init) =
        μ₁ ∗ Fin.foldl m (fun acc i ↦ acc ∗ f i) init := by
    intro m
    induction m with
    | zero =>
      intro _ init _ _
      simp
    | succ r ih =>
      intro f init _ _
      rw [Fin.foldl_succ, Fin.foldl_succ, Measure.conv_assoc]
      exact ih (fun i ↦ f i.succ) (init ∗ f 0)
  rw [Fin.foldl_succ, Fin.cons_zero, Measure.dirac_zero_conv]
  simp only [Fin.cons_succ]
  simpa only [Measure.conv_dirac_zero] using hgen (k + 1) μs' (Measure.dirac 0)

/-- **Proposition `\ref{pr4}`** (lines 605–647): if `μ ∈ Θ` lies outside
`Γ(ℝ) * M¹(ℤ(2))` and is decomposable, then for every `n ≥ 1` there exist `n` indecomposable
distributions `μ₁, …, μₙ ∈ Θ` and `a > 0` (`γₙ = gaussianEmbedded 0 a`) such that
`μ = μ₁ ∗ ⋯ ∗ μₙ ∗ γₙ`. -/
theorem proposition_4 {μ : Measure (ℝ × ZMod 2)} (hμ : InTheta μ)
    (hg : ¬ IsGaussianConvZ2 μ) (hdec : IsDecomposable μ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (μs : Fin n → Measure (ℝ × ZMod 2)) (a : ℝ),
      (∀ i : Fin n, InTheta (μs i) ∧ IsIndecomposable (μs i)) ∧
      0 < a ∧
      μ = (Fin.foldl n (fun acc i ↦ acc ∗ μs i) (Measure.dirac 0)) ∗
        gaussianEmbedded 0 a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k generalizing μ with
  | zero =>
    have hnd : ¬ IsDegenerate μ := by
      rintro ⟨x, rfl⟩
      exact hg (IsGaussianConvZ2.of_dirac x)
    rcases proposition_3 hμ hnd with hg' | hind | ⟨ν, a, hν_theta, hν_ind, ha, hconv⟩
    · exact False.elim (hg hg')
    · exfalso
      obtain ⟨_, η₁, η₂, hprob₁, hnd₁, hprob₂, hnd₂, hdecomp⟩ := (isDecomposable_def μ).mp hdec
      rcases ((isIndecomposable_def μ).mp hind).2.2 η₁
        ((isFactor_def η₁ μ).mpr ⟨hprob₁, η₂, hprob₂, hdecomp⟩) with hdeg₁ | ⟨x, rfl⟩
      · exact hnd₁ hdeg₁
      · exact hnd₂ ⟨-x, eq_dirac_neg_of_conv_dirac_conv
          (fun s l ↦ hμ.charFunRZ2_ne_zero_of_isIndecomposable hind s l) x hdecomp⟩
    · have : IsProbabilityMeasure ν := ((inTheta_def ν).mp hν_theta).1
      refine ⟨fun _ ↦ ν, a, fun _ ↦ ⟨hν_theta, hν_ind⟩, ha, ?_⟩
      rw [Fin.foldl_succ, Fin.foldl_zero, Measure.dirac_zero_conv, hconv]
  | succ k ih =>
    obtain ⟨μ₁, ν, hμ₁_theta, hμ₁_ind, hν_theta, hν_not_g, hν_dec, hconv⟩ :=
      decomposable_not_gaussianConvZ2_step hμ hg hdec
    obtain ⟨μs', a, hμs', ha, hν_eq⟩ := ih hν_theta hν_not_g hν_dec (by omega)
    have : IsProbabilityMeasure μ₁ := ((inTheta_def μ₁).mp hμ₁_theta).1
    have : ∀ i : Fin (k + 1), IsProbabilityMeasure (μs' i) := fun i ↦
      ((inTheta_def (μs' i)).mp (hμs' i).1).1
    have := isProbabilityMeasure_foldl_conv (k + 1) μs'
    refine ⟨Fin.cons μ₁ μs', a, ?_, ha, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨hμ₁_theta, hμ₁_ind⟩
      · intro j
        exact hμs' j
    · rw [foldl_conv_cons, Measure.conv_assoc, ← hν_eq, hconv]

/-- First assertion of **Remark `\ref{re2}`** (lines 649–658): if `μ ∈ Θ` satisfies
`0 < σ' < σ` and `Cond14_12_2 σ σ' β β' κ`, then `μ = lam ∗ π` where `lam ∈ Θ` is
indecomposable and `π` is a probability distribution concentrated on `{0} × ZMod 2`. -/
theorem remark_2_split {μ : Measure (ℝ × ZMod 2)} [IsProbabilityMeasure μ]
    {σ σ' β β' κ : ℝ} (hσ'_pos : 0 < σ') (hσ'_lt : σ' < σ)
    (h14 : Cond14_12_2 σ σ' β β' κ)
    (hcf : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = thetaCharFun σ σ' β β' κ s l) :
    ∃ (lam : Measure (ℝ × ZMod 2)) (ω : Measure (ZMod 2)),
      InTheta lam ∧ IsIndecomposable lam ∧ IsProbabilityMeasure ω ∧
      μ = lam ∗ ω.map embedZ2 := by
  have hσ_pos : 0 < σ := hσ'_pos.trans hσ'_lt
  obtain ⟨_, _, _, hκ_lt⟩ := (cond14_12_2_def σ σ' β β' κ).mp h14
  set b : ℝ := Real.sqrt (σ' / σ) * Real.exp (-((β - β') ^ 2 / (4 * (σ - σ'))))
  have hb_pos : 0 < b :=
    mul_pos (Real.sqrt_pos.mpr (div_pos hσ'_pos hσ_pos)) (Real.exp_pos _)
  set κ₁ : ℝ := if 0 ≤ κ then b else -b
  have hκ₁_abs : |κ₁| = b := by
    by_cases hk : 0 ≤ κ <;> simp [κ₁, hk, abs_of_pos hb_pos]
  have hκ₁_ne : κ₁ ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hκ₁_abs
    linarith
  have h11_lam : Cond11_12_7 σ σ' β β' κ₁ :=
    (cond11_12_7_def σ σ' β β' κ₁).mpr ⟨hσ'_pos, hσ'_lt, hκ₁_abs⟩
  obtain ⟨lam, hlam_prob, hlam_cf⟩ :=
    exists_probMeasure_thetaCharFun hσ_pos.le hσ'_pos.le (Or.inl h11_lam.cond15_3)
  have hlam_theta : InTheta lam :=
    (inTheta_def lam).mpr ⟨hlam_prob, σ, σ', β, β', κ₁, hσ_pos.le, hσ'_pos.le,
      Or.inl h11_lam.cond15_3, hlam_cf⟩
  have hlam_ind : IsIndecomposable lam :=
    InTheta.isIndecomposable_of_cond11_12_7 h11_lam hlam_cf
  set r : ℝ := κ / κ₁
  have hr_abs_lt : |r| < 1 := by
    dsimp [r]
    rw [abs_div, hκ₁_abs, div_lt_one hb_pos]
    exact hκ_lt
  obtain ⟨hr_gt, hr_lt⟩ := abs_lt.mp hr_abs_lt
  set p : ℝ := (1 + r) / 2
  have hp_nonneg : 0 ≤ p := by dsimp [p]; linarith
  have hp_le_one : p ≤ 1 := by dsimp [p]; linarith
  let ω : Measure (ZMod 2) :=
    (ENNReal.ofReal p • Measure.dirac 0) + (ENNReal.ofReal (1 - p) • Measure.dirac 1)
  have hω_prob : IsProbabilityMeasure ω := by
    refine ⟨?_⟩
    simp only [ω, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp_nonneg (sub_nonneg.mpr hp_le_one)]
    simp
  refine ⟨lam, ω, hlam_theta, hlam_ind, hω_prob, ext_of_charFunRZ2 fun s l ↦ ?_⟩
  rw [hcf s l, charFunRZ2_conv, hlam_cf s l, charFunRZ2_map_embedZ2 ω s l]
  have hω0 : (ω {0}).toReal = p := by simp [ω, ENNReal.toReal_ofReal hp_nonneg]
  have hω1 : (ω {1}).toReal = 1 - p := by
    simp [ω, ENNReal.toReal_ofReal (sub_nonneg.mpr hp_le_one)]
  rw [hω0, hω1]
  rcases zmod2_cases l with rfl | rfl
  · simp [thetaCharFun_zero]
  · simp only [thetaCharFun_one, ↓reduceIte, one_ne_zero]
    have hdiff_p : ((p - (1 - p) : ℝ) : ℂ) = (r : ℂ) := by
      congr 1
      dsimp [p]
      ring
    have hkr : ((κ₁ * r : ℝ) : ℂ) = (κ : ℂ) := by
      congr 1
      exact mul_div_cancel₀ κ hκ₁_ne
    rw [hdiff_p]
    calc (κ : ℂ) * Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β' : ℂ) * (s : ℂ))
        = ((κ₁ : ℂ) * (r : ℂ)) *
            Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β' : ℂ) * (s : ℂ)) := by
          rw [← Complex.ofReal_mul, hkr]
      _ = (κ₁ : ℂ) * Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β' : ℂ) * (s : ℂ)) *
            (r : ℂ) := by ring

/-- Second assertion of **Remark `\ref{re2}`** (lines 659–661): every probability distribution
concentrated on `{0} × ZMod 2` has no indecomposable factors. -/
theorem z2_measure_no_indecomposable_factor (ω : Measure (ZMod 2)) [IsProbabilityMeasure ω]
    {ν : Measure (ℝ × ZMod 2)} (hfac : IsFactor ν (ω.map embedZ2)) :
    ¬ IsIndecomposable ν := by
  intro hind
  obtain ⟨hprob_ν, η, hprob_η, hconv⟩ := (isFactor_def ν (ω.map embedZ2)).mp hfac
  have hv0 : twoMaxZeroNNReal 0 = 0 := by ext; simp
  have hg0 : ∀ x : ℝ, gaussianRealParam x 0 = Measure.dirac x := by
    intro x
    rw [gaussianRealParam_def, hv0, gaussianReal_zero_var]
  have hfst_map : (ω.map embedZ2).map Prod.fst = gaussianRealParam 0 0 := by
    rw [Measure.map_map measurable_fst (by fun_prop)]
    have hcomp : Prod.fst ∘ embedZ2 = fun _ : ZMod 2 ↦ (0 : ℝ) := by
      ext k
      simp [embedZ2_fst]
    rw [hcomp, Measure.map_const, measure_univ, one_smul, hg0]
  have hfst_conv : (ν.map Prod.fst) ∗ (η.map Prod.fst) = gaussianRealParam 0 0 := by
    rw [← map_fst_conv, ← hconv, hfst_map]
  obtain ⟨β₁, σ₁, β₂, σ₂, hσ₁, hσ₂, hmarg₁, hmarg₂⟩ := cramer_gaussianRealParam le_rfl hfst_conv
  have hσ₁_zero : σ₁ = 0 := by
    have hn := congrArg (fun ρ : Measure ℝ ↦ ‖charFun ρ 1‖) hfst_conv
    rw [charFun_conv, norm_mul, hmarg₁, hmarg₂, charFun_gaussianRealParam β₁ hσ₁ 1,
      charFun_gaussianRealParam β₂ hσ₂ 1, charFun_gaussianRealParam 0 le_rfl 1,
      Complex.norm_exp, Complex.norm_exp, Complex.norm_exp] at hn
    have hprod : Real.exp (-(σ₁ + σ₂)) = 1 := by
      rw [neg_add, Real.exp_add]
      simpa using hn
    have hsum0 : σ₁ + σ₂ = 0 := by linarith [Real.exp_injective (hprod.trans Real.exp_zero.symm)]
    linarith
  subst hσ₁_zero
  have hslice_dirac : ∀ k : ZMod 2,
      sliceMeasure ν k = ENNReal.ofReal ((sliceMeasure ν k).real Set.univ) • Measure.dirac β₁ := by
    intro k
    refine Measure.ext fun B hB ↦ ?_
    have hle_fst : ∀ S : Set ℝ, MeasurableSet S → sliceMeasure ν k S ≤ (ν.map Prod.fst) S := by
      intro S hS
      rw [sliceMeasure_def, Measure.map_apply measurable_fst hS,
        Measure.map_apply measurable_fst hS, Measure.restrict_apply (measurable_fst hS)]
      exact measure_mono Set.inter_subset_left
    by_cases hmem : β₁ ∈ B
    · have hcompl : sliceMeasure ν k Bᶜ = 0 := by
        apply le_antisymm _ bot_le
        calc sliceMeasure ν k Bᶜ ≤ (ν.map Prod.fst) Bᶜ := hle_fst Bᶜ hB.compl
          _ = gaussianRealParam β₁ 0 Bᶜ := by rw [hmarg₁]
          _ = Measure.dirac β₁ Bᶜ := by rw [hg0]
          _ = 0 := by simp [hmem]
      have huniv_split : sliceMeasure ν k Set.univ = sliceMeasure ν k B + sliceMeasure ν k Bᶜ := by
        rw [← measure_union disjoint_compl_right hB.compl, Set.union_compl_self]
      rw [hcompl, add_zero] at huniv_split
      simp [hmem, measureReal_def, huniv_split, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · have hzero : sliceMeasure ν k B = 0 := by
        apply le_antisymm _ bot_le
        calc sliceMeasure ν k B ≤ (ν.map Prod.fst) B := hle_fst B hB
          _ = gaussianRealParam β₁ 0 B := by rw [hmarg₁]
          _ = Measure.dirac β₁ B := by rw [hg0]
          _ = 0 := by simp [hmem]
      simp [hmem, hzero]
  set p₀ : ℝ := (sliceMeasure ν 0).real Set.univ
  set p₁ : ℝ := (sliceMeasure ν 1).real Set.univ
  have hp_sum : p₀ + p₁ = 1 := by
    have h1 := charFun_map_fst ν 0
    rw [hmarg₁, charFun_gaussianRealParam β₁ le_rfl 0, charFunRZ2_eq_slice ν 0 0] at h1
    simp only [↓reduceIte, one_mul, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, Complex.exp_zero, charFun_zero] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
    exact hre.symm
  set c : ℝ := p₀ - p₁
  have hcf_ν : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 ν s l = thetaCharFun 0 0 β₁ β₁ c s l := by
    intro s l
    rw [charFunRZ2_eq_slice ν s l, hslice_dirac 0, hslice_dirac 1,
      charFun_apply_real, charFun_apply_real,
      integral_smul_measure, integral_smul_measure, integral_dirac]
    simp only [ENNReal.toReal_ofReal (measureReal_nonneg : 0 ≤ p₀),
      ENNReal.toReal_ofReal (measureReal_nonneg : 0 ≤ p₁), Complex.real_smul]
    have hexp_eq : Complex.exp ((s : ℂ) * (β₁ : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (β₁ : ℂ) * (s : ℂ)) := by
      congr 1
      ring
    rw [hexp_eq]
    rcases zmod2_cases l with rfl | rfl
    · simp only [↓reduceIte, one_mul, thetaCharFun_zero, Complex.ofReal_zero, neg_zero,
        zero_mul, zero_add]
      have hcast : (p₀ : ℂ) + (p₁ : ℂ) = 1 := by exact_mod_cast hp_sum
      linear_combination (Complex.exp (Complex.I * (β₁ : ℂ) * (s : ℂ))) * hcast
    · simp only [one_ne_zero, ↓reduceIte, neg_one_mul, thetaCharFun_one, Complex.ofReal_zero,
        neg_zero, zero_mul, zero_add]
      have hcast : (p₀ : ℂ) - (p₁ : ℂ) = (c : ℂ) := by
        dsimp [c]
        push_cast
        ring
      linear_combination (Complex.exp (Complex.I * (β₁ : ℂ) * (s : ℂ))) * hcast
  have hc_lt_one : |c| < 1 := by
    have hle1 : |c| ≤ 1 := by
      have hbd := norm_charFunRZ2_le_one ν 0 1
      rw [hcf_ν 0 1, thetaCharFun_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp] at hbd
      simpa using hbd
    refine lt_of_le_of_ne hle1 fun heq ↦ ?_
    exact hind.not_isDegenerate (isDegenerate_of_cond15_4_zero_abs_one heq hcf_ν)
  let c₁ : ℝ := if c = 0 then 1 / 2 else if 0 < c then Real.sqrt c else -Real.sqrt (-c)
  let c₂ : ℝ := if c = 0 then 0 else Real.sqrt |c|
  have hc_prod : c₁ * c₂ = c := by
    by_cases hc0 : c = 0
    · simp [c₁, c₂, hc0]
    · by_cases hcpos : 0 < c
      · simp only [c₁, c₂, hc0, ↓reduceIte, hcpos, abs_of_pos hcpos]
        exact Real.mul_self_sqrt hcpos.le
      · have hcneg : c < 0 := lt_of_le_of_ne (not_lt.mp hcpos) hc0
        simp only [c₁, c₂, hc0, ↓reduceIte, hcpos, abs_of_neg hcneg, neg_mul]
        rw [Real.mul_self_sqrt (neg_nonneg.mpr hcneg.le)]
        ring
  have hc₁_lt : |c₁| < 1 := by
    by_cases hc0 : c = 0
    · simp [c₁, hc0]; norm_num
    · by_cases hcpos : 0 < c
      · simp only [c₁, hc0, ↓reduceIte, hcpos, abs_of_pos (Real.sqrt_pos.mpr hcpos)]
        rw [Real.sqrt_lt' zero_lt_one]
        norm_num
        exact (abs_lt.mp hc_lt_one).2
      · have hcneg : c < 0 := lt_of_le_of_ne (not_lt.mp hcpos) hc0
        simp only [c₁, hc0, ↓reduceIte, hcpos, abs_neg,
          abs_of_pos (Real.sqrt_pos.mpr (neg_pos.mpr hcneg))]
        rw [Real.sqrt_lt' zero_lt_one]
        norm_num
        linarith [(abs_lt.mp hc_lt_one).1]
  have hc₂_lt : |c₂| < 1 := by
    by_cases hc0 : c = 0
    · simp [c₂, hc0]
    · simp only [c₂, hc0, ↓reduceIte, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [Real.sqrt_lt' zero_lt_one]
      norm_num
      exact hc_lt_one
  let ω₁ : Measure (ZMod 2) :=
    (ENNReal.ofReal ((1 + c₁) / 2) • Measure.dirac 0) +
      (ENNReal.ofReal ((1 - c₁) / 2) • Measure.dirac 1)
  let ω₂ : Measure (ZMod 2) :=
    (ENNReal.ofReal ((1 + c₂) / 2) • Measure.dirac 0) +
      (ENNReal.ofReal ((1 - c₂) / 2) • Measure.dirac 1)
  have hω₁_prob : IsProbabilityMeasure ω₁ := by
    refine ⟨?_⟩
    simp only [ω₁, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith [(abs_lt.mp hc₁_lt).1])
      (by linarith [(abs_lt.mp hc₁_lt).2])]
    ring_nf
    simp
  have hω₂_prob : IsProbabilityMeasure ω₂ := by
    refine ⟨?_⟩
    simp only [ω₂, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith [(abs_lt.mp hc₂_lt).1])
      (by linarith [(abs_lt.mp hc₂_lt).2])]
    ring_nf
    simp
  let ν₁ : Measure (ℝ × ZMod 2) := gaussianEmbedded β₁ 0 ∗ ω₁.map embedZ2
  let ν₂ : Measure (ℝ × ZMod 2) := gaussianEmbedded 0 0 ∗ ω₂.map embedZ2
  have hcf_ν₁ : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 ν₁ s l = thetaCharFun 0 0 β₁ β₁ c₁ s l := by
    intro s l
    dsimp [ν₁]
    rw [charFunRZ2_conv, charFunRZ2_gaussianEmbedded β₁ le_rfl s l, charFunRZ2_map_embedZ2 ω₁ s l]
    have h0 : (ω₁ {0}).toReal = (1 + c₁) / 2 := by
      simp [ω₁, ENNReal.toReal_ofReal (by linarith [(abs_lt.mp hc₁_lt).1] : 0 ≤ (1 + c₁) / 2)]
    have h1 : (ω₁ {1}).toReal = (1 - c₁) / 2 := by
      simp [ω₁, ENNReal.toReal_ofReal (by linarith [(abs_lt.mp hc₁_lt).2] : 0 ≤ (1 - c₁) / 2)]
    rw [h0, h1]
    rcases zmod2_cases l with rfl | rfl
    · simp [thetaCharFun_zero]
    · simp only [thetaCharFun_one, ↓reduceIte, one_ne_zero]
      have hd : (((1 + c₁) / 2 - (1 - c₁) / 2 : ℝ) : ℂ) = (c₁ : ℂ) := by congr 1; ring
      rw [hd]; push_cast; ring
  have hcf_ν₂ : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 ν₂ s l = thetaCharFun 0 0 0 0 c₂ s l := by
    intro s l
    dsimp [ν₂]
    rw [charFunRZ2_conv, charFunRZ2_gaussianEmbedded 0 le_rfl s l, charFunRZ2_map_embedZ2 ω₂ s l]
    have h0 : (ω₂ {0}).toReal = (1 + c₂) / 2 := by
      simp [ω₂, ENNReal.toReal_ofReal (by linarith [(abs_lt.mp hc₂_lt).1] : 0 ≤ (1 + c₂) / 2)]
    have h1 : (ω₂ {1}).toReal = (1 - c₂) / 2 := by
      simp [ω₂, ENNReal.toReal_ofReal (by linarith [(abs_lt.mp hc₂_lt).2] : 0 ≤ (1 - c₂) / 2)]
    rw [h0, h1]
    rcases zmod2_cases l with rfl | rfl
    · simp [thetaCharFun_zero]
    · simp only [thetaCharFun_one, ↓reduceIte, one_ne_zero]
      have hd : (((1 + c₂) / 2 - (1 - c₂) / 2 : ℝ) : ℂ) = (c₂ : ℂ) := by congr 1; ring
      rw [hd]; push_cast; ring
  have hν_eq_prod : ν = ν₁ ∗ ν₂ := by
    refine ext_of_charFunRZ2 fun s l ↦ ?_
    rw [hcf_ν s l, charFunRZ2_conv, hcf_ν₁ s l, hcf_ν₂ s l, thetaCharFun_mul]
    simp [hc_prod]
  have hnd_ν₁ : ¬ IsDegenerate ν₁ := by
    rintro ⟨x, hx⟩
    have hn := congrArg norm (hcf_ν₁ 0 1)
    rw [hx, charFunRZ2_dirac, norm_charVal, thetaCharFun_one] at hn
    simp at hn
    linarith
  have hnd_ν₂ : ¬ IsDegenerate ν₂ := by
    rintro ⟨x, hx⟩
    have hn := congrArg norm (hcf_ν₂ 0 1)
    rw [hx, charFunRZ2_dirac, norm_charVal, thetaCharFun_one] at hn
    simp at hn
    linarith
  rcases ((isIndecomposable_def ν).mp hind).2.2 ν₁
    ((isFactor_def ν₁ ν).mpr ⟨inferInstance, ν₂, inferInstance, hν_eq_prod⟩) with hdeg₁ | ⟨x, hx⟩
  · exact hnd_ν₁ hdeg₁
  · by_cases hc0 : c = 0
    · have h1 := congrArg (fun ρ ↦ charFunRZ2 ρ 0 1) hx
      rw [hcf_ν₁ 0 1, charFunRZ2_conv, hcf_ν 0 1, thetaCharFun_one, thetaCharFun_one, hc0] at h1
      simp [c₁, hc0] at h1
    · rw [hx] at hν_eq_prod
      exact hnd_ν₂ ⟨-x, eq_dirac_neg_of_conv_dirac_conv (fun s l ↦ by
        rw [hcf_ν s l]
        rcases zmod2_cases l with rfl | rfl
        · rw [thetaCharFun_zero]; exact Complex.exp_ne_zero _
        · rw [thetaCharFun_one]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc0) (Complex.exp_ne_zero _)) x hν_eq_prod⟩

end Papers.arxiv_2312_08637
