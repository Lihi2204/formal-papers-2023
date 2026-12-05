module

public import Papers.arxiv_2312_08637.Decomposition

/-!
# Main Classification Theorem in the Semigroup $\Theta$

This module formalizes Theorem `\ref{th1}` (items 1, 2, and 3, lines 669–767) of
Gennadiy Feldman, *Arithmetic of a certain semigroup of probability distributions on the group
$\mathbb{R} \times \mathbb{Z}(2)$* (`arXiv:2312.08637`), together with non-vacuity witnesses and
the counterexample for the $\kappa = 0$ omission in Lemma `\ref{lem6}`.

## Main declarations

* `Papers.arxiv_2312_08637.not_isIndecomposable_of_isGaussianConvZ2`: no element of
  `Γ(ℝ) * M¹(ℤ(2))` is indecomposable.
* `Papers.arxiv_2312_08637.theorem_1_item1`: Theorem `\ref{th1}`, item 1:
  `I(Θ) = Γ(ℝ) * M¹(ℤ(2))`.
* `Papers.arxiv_2312_08637.theorem_1_item2`: Theorem `\ref{th1}`, item 2:
  `μ ∈ I₀(Θ)` iff `μ ∈ Γ(ℝ) * M¹(ℤ(2))` and `μ ≠ γ ∗ m_{ℤ(2)}` for every nondegenerate
  Gaussian distribution `γ` on `ℝ`.
* `Papers.arxiv_2312_08637.theorem_1_item3`: Theorem `\ref{th1}`, item 3:
  `μ ∈ Ind(Θ)` iff `charFunRZ2 μ` has the form `thetaCharFun σ σ' β β' κ` with `Cond11_12_7`.
* `Papers.arxiv_2312_08637.theorem_1`: combined statement of Theorem `\ref{th1}`.
* `Papers.arxiv_2312_08637.nonvacuity_indecomposable_in_theta`,
  `Papers.arxiv_2312_08637.nonvacuity_decomposable_not_gaussianConvZ2`: explicit non-vacuity
  and sharpness witnesses on `ℝ × ZMod 2`.
* `Papers.arxiv_2312_08637.erratum_lem6_counterexample`: genuine-carrier counterexample to the
  omitted `κ = 0` branch in Lemma `\ref{lem6}`.

## Source correspondence

* `main.tex` (Section 3, lines 663–767):
  * Theorem `\ref{th1}`, item 1 (lines 678–680, 699–727): `theorem_1_item1`.
  * Theorem `\ref{th1}`, item 2 (lines 682–685, 729–760): `theorem_1_item2`.
  * Theorem `\ref{th1}`, item 3 (lines 687–696, 761–767): `theorem_1_item3`.

## Formalization Notes

* Lemma `\ref{lem6}` (lines 202–209) states that the signed measure `μ` with characteristic
  function `(15.2)` (`\eqref{y6}`) is a measure iff either `\eqref{15.3}` or `\eqref{15.4}` holds,
  omitting the `κ = 0` case (`μ = γ * m_{ℤ(2)}` for arbitrary `σ ≥ 0`, `β ∈ ℝ`, and arbitrary
  `σ' ≥ 0`, `β' ∈ ℝ`). Verified by `erratum_lem6_counterexample` (`σ = 1, σ' = 0, β = β' = κ = 0`)
  and resolved in `SignedMeasureLemma.lean` via `zero_le_thetaSignedMeasure_iff`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Complex Topology
open scoped ENNReal NNReal Papers.arxiv_2312_08637

namespace Papers.arxiv_2312_08637

/-! ### Helper lemmas for shifts and `Γ(ℝ) * M¹(ℤ(2))` -/

/-- Shifting an indecomposable distribution by a point mass `Measure.dirac x` yields an
indecomposable distribution. -/
theorem IsIndecomposable.conv_dirac {μ : Measure (ℝ × ZMod 2)} (hind : IsIndecomposable μ)
    (x : ℝ × ZMod 2) :
    IsIndecomposable (μ ∗ Measure.dirac x) := by
  obtain ⟨hprob, hnd, hfac⟩ := (isIndecomposable_def μ).mp hind
  refine (isIndecomposable_def (μ ∗ Measure.dirac x)).mpr ⟨inferInstance, ?_, fun ν hν ↦ ?_⟩
  · rintro ⟨y, hy⟩
    apply hnd ⟨y + -x, ?_⟩
    calc μ = (μ ∗ Measure.dirac x) ∗ Measure.dirac (-x) := by
          rw [Measure.conv_assoc, Measure.dirac_conv_dirac, add_neg_cancel,
            Measure.conv_dirac_zero]
      _ = Measure.dirac y ∗ Measure.dirac (-x) := by rw [hy]
      _ = Measure.dirac (y + -x) := Measure.dirac_conv_dirac y (-x)
  · obtain ⟨hprob_ν, η, hprob_η, hconv⟩ := (isFactor_def ν (μ ∗ Measure.dirac x)).mp hν
    have hconv' : μ = ν ∗ (η ∗ Measure.dirac (-x)) := by
      calc μ = (μ ∗ Measure.dirac x) ∗ Measure.dirac (-x) := by
            rw [Measure.conv_assoc, Measure.dirac_conv_dirac, add_neg_cancel,
              Measure.conv_dirac_zero]
        _ = (ν ∗ η) ∗ Measure.dirac (-x) := by rw [hconv]
        _ = ν ∗ (η ∗ Measure.dirac (-x)) := Measure.conv_assoc _ _ _
    rcases hfac ν ((isFactor_def ν μ).mpr ⟨hprob_ν, η ∗ Measure.dirac (-x), inferInstance, hconv'⟩)
      with hdeg | ⟨y, rfl⟩
    · exact Or.inl hdeg
    · right
      refine ⟨y + -x, ?_⟩
      rw [Measure.conv_assoc, Measure.dirac_conv_dirac, add_add_neg_cancel'_right]

private lemma eq_dirac_neg_of_conv_dirac_conv {μ η : Measure (ℝ × ZMod 2)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hne : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l ≠ 0) (x : ℝ × ZMod 2)
    (hconv : μ = (μ ∗ Measure.dirac x) ∗ η) :
    η = Measure.dirac (-x) := by
  refine ext_of_charFunRZ2 fun s l ↦ ?_
  have h1 := congrArg (fun ρ ↦ charFunRZ2 ρ s l) hconv
  rw [charFunRZ2_conv (μ ∗ Measure.dirac x) η s l,
    charFunRZ2_conv μ (Measure.dirac x) s l, charFunRZ2_dirac] at h1
  rw [charFunRZ2_dirac]
  have h2 : charFunRZ2 μ s l * 1 =
      charFunRZ2 μ s l * (charVal x (s, l) * charFunRZ2 η s l) := by
    calc charFunRZ2 μ s l * 1 = charFunRZ2 μ s l := mul_one _
      _ = (charFunRZ2 μ s l * charVal x (s, l)) * charFunRZ2 η s l := h1
      _ = charFunRZ2 μ s l * (charVal x (s, l) * charFunRZ2 η s l) := mul_assoc _ _ _
  have hcancel := mul_left_cancel₀ (hne s l) h2
  have hinv : charVal x (s, l) * charVal (-x) (s, l) = 1 := by
    rw [← charVal_add_left, add_neg_cancel]
    simp [charVal_def]
  calc charFunRZ2 η s l = 1 * charFunRZ2 η s l := (one_mul _).symm
    _ = (charVal (-x) (s, l) * charVal x (s, l)) * charFunRZ2 η s l := by
        rw [mul_comm (charVal (-x) (s, l))]
        exact congrArg (· * charFunRZ2 η s l) hinv.symm
    _ = charVal (-x) (s, l) * (charVal x (s, l) * charFunRZ2 η s l) := mul_assoc _ _ _
    _ = charVal (-x) (s, l) * 1 := by rw [← hcancel]
    _ = charVal (-x) (s, l) := mul_one _

private lemma haarZ2_eq_map_embedZ2 :
    let ω : Measure (ZMod 2) :=
      (ENNReal.ofReal (1 / 2) • Measure.dirac 0) + (ENNReal.ofReal (1 / 2) • Measure.dirac 1)
    haarZ2 = ω.map embedZ2 := by
  intro ω
  have hω_prob : IsProbabilityMeasure ω := by
    refine ⟨?_⟩
    simp only [ω, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  refine ext_of_charFunRZ2 fun s l ↦ ?_
  rw [charFunRZ2_haarZ2 s l, charFunRZ2_map_embedZ2 ω s l]
  have h0 : (ω {0}).toReal = 1 / 2 := by
    rw [show ω {0} = ENNReal.ofReal (1 / 2) by simp [ω]]
    exact ENNReal.toReal_ofReal (by norm_num)
  have h1 : (ω {1}).toReal = 1 / 2 := by
    rw [show ω {1} = ENNReal.ofReal (1 / 2) by simp [ω]]
    exact ENNReal.toReal_ofReal (by norm_num)
  rw [h0, h1]
  rcases zmod2_cases l with rfl | rfl <;> norm_num

/-- Every element of `Γ(ℝ) * M¹(ℤ(2))` is either degenerate or decomposable; in particular, no
distribution in `Γ(ℝ) * M¹(ℤ(2))` is indecomposable (lines 761–762). -/
theorem not_isIndecomposable_of_isGaussianConvZ2 {μ : Measure (ℝ × ZMod 2)}
    (hg : IsGaussianConvZ2 μ) :
    ¬ IsIndecomposable μ := by
  intro hind
  obtain ⟨hprob, σ, β, κ, hσ, hκ, hcf⟩ := (isGaussianConvZ2_iff μ).mp hg
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rcases eq_or_lt_of_le hκ with hκ1 | hκ_lt
    · exact hind.not_isDegenerate (isDegenerate_of_cond15_4_zero_abs_one hκ1 hcf)
    · rw [abs_lt] at hκ_lt
      let ω : Measure (ZMod 2) :=
        (ENNReal.ofReal ((1 + κ) / 2) • Measure.dirac 0) +
          (ENNReal.ofReal ((1 - κ) / 2) • Measure.dirac 1)
      have hω_prob : IsProbabilityMeasure ω := by
        refine ⟨?_⟩
        simp only [ω, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
          measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        have hsum1 : (1 + κ) / 2 + (1 - κ) / 2 = 1 := by ring
        rw [hsum1, ENNReal.ofReal_one]
      have hshift : μ ∗ Measure.dirac (-β, 0) = ω.map embedZ2 := by
        refine ext_of_charFunRZ2 fun s l ↦ ?_
        rw [charFunRZ2_conv, hcf s l, charFunRZ2_dirac, charVal_def, charFunRZ2_map_embedZ2 ω s l]
        have h0 : (ω {0}).toReal = (1 + κ) / 2 := by
          rw [show ω {0} = ENNReal.ofReal ((1 + κ) / 2) by simp [ω]]
          exact ENNReal.toReal_ofReal (by linarith)
        have h1 : (ω {1}).toReal = (1 - κ) / 2 := by
          rw [show ω {1} = ENNReal.ofReal ((1 - κ) / 2) by simp [ω]]
          exact ENNReal.toReal_ofReal (by linarith)
        rw [h0, h1]
        rcases zmod2_cases l with rfl | rfl
        · simp [thetaCharFun_zero, ← Complex.exp_add]
        · simp only [thetaCharFun_one, Complex.ofReal_zero, neg_zero, zero_mul, zero_add,
            mul_one, z2Sign_zero_left, ↓reduceIte, one_ne_zero]
          have hd : (((1 + κ) / 2 - (1 - κ) / 2 : ℝ) : ℂ) = (κ : ℂ) := by congr 1; ring
          rw [hd, mul_assoc, ← Complex.exp_add]
          have hexp0 :
              Complex.I * (β : ℂ) * (s : ℂ) + Complex.I * ((-β : ℝ) : ℂ) * (s : ℂ) = 0 := by
            push_cast; ring
          rw [hexp0, Complex.exp_zero, mul_one]
      have hind' := hind.conv_dirac (-β, 0)
      rw [hshift] at hind'
      exact z2_measure_no_indecomposable_factor ω
        ((isFactor_def (ω.map embedZ2) (ω.map embedZ2)).mpr
          ⟨inferInstance, Measure.dirac 0, inferInstance, (Measure.conv_dirac_zero _).symm⟩)
        hind'
  · rw [abs_le] at hκ
    let ω : Measure (ZMod 2) :=
      (ENNReal.ofReal ((1 + κ) / 2) • Measure.dirac 0) +
        (ENNReal.ofReal ((1 - κ) / 2) • Measure.dirac 1)
    have hω_prob : IsProbabilityMeasure ω := by
      refine ⟨?_⟩
      simp only [ω, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      have hsum1 : (1 + κ) / 2 + (1 - κ) / 2 = 1 := by ring
      rw [hsum1, ENNReal.ofReal_one]
    let ν₁ : Measure (ℝ × ZMod 2) := gaussianEmbedded (β / 2) (σ / 2)
    let ν₂ : Measure (ℝ × ZMod 2) := gaussianEmbedded (β / 2) (σ / 2) ∗ ω.map embedZ2
    have hnd₁ : ¬ IsDegenerate ν₁ := not_isDegenerate_gaussianEmbedded (half_pos hσ_pos)
    have hnd₂ : ¬ IsDegenerate ν₂ := by
      rintro ⟨x, hx⟩
      have hn := congrArg norm (congrArg (fun ρ ↦ charFunRZ2 ρ 1 0) hx)
      dsimp [ν₂] at hn
      rw [charFunRZ2_conv, charFunRZ2_gaussianEmbedded (β / 2) (half_pos hσ_pos).le 1 0,
        charFunRZ2_map_embedZ2 ω 1 0, charFunRZ2_dirac, norm_charVal] at hn
      simp only [↓reduceIte, mul_one, Complex.norm_exp] at hn
      have hre : (-((σ / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 +
          Complex.I * ((β / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)).re = -(σ / 2) := by simp
      rw [hre] at hn
      have hlt1 : Real.exp (-(σ / 2)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hσ_pos))
      linarith
    have hdecomp : μ = ν₁ ∗ ν₂ := by
      refine ext_of_charFunRZ2 fun s l ↦ ?_
      dsimp [ν₁, ν₂]
      rw [hcf s l, charFunRZ2_conv, charFunRZ2_conv,
        charFunRZ2_gaussianEmbedded (β / 2) (half_pos hσ_pos).le s l,
        charFunRZ2_map_embedZ2 ω s l]
      have h0 : (ω {0}).toReal = (1 + κ) / 2 := by
        rw [show ω {0} = ENNReal.ofReal ((1 + κ) / 2) by simp [ω]]
        exact ENNReal.toReal_ofReal (by linarith)
      have h1 : (ω {1}).toReal = (1 - κ) / 2 := by
        rw [show ω {1} = ENNReal.ofReal ((1 - κ) / 2) by simp [ω]]
        exact ENNReal.toReal_ofReal (by linarith)
      rw [h0, h1]
      rcases zmod2_cases l with rfl | rfl
      · simp only [thetaCharFun_zero, ↓reduceIte, mul_one, ← Complex.exp_add]
        congr 1; push_cast; ring
      · simp only [thetaCharFun_one, ↓reduceIte, one_ne_zero]
        have hd : (((1 + κ) / 2 - (1 - κ) / 2 : ℝ) : ℂ) = (κ : ℂ) := by congr 1; ring
        rw [hd]
        calc (κ : ℂ) * Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β : ℂ) * (s : ℂ))
            = (κ : ℂ) *
                (Complex.exp (-((σ / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 +
                    Complex.I * ((β / 2 : ℝ) : ℂ) * (s : ℂ)) *
                  Complex.exp (-((σ / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 +
                    Complex.I * ((β / 2 : ℝ) : ℂ) * (s : ℂ))) := by
              rw [← Complex.exp_add]
              congr 2; push_cast; ring
          _ = Complex.exp (-((σ / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 +
                  Complex.I * ((β / 2 : ℝ) : ℂ) * (s : ℂ)) *
                (Complex.exp (-((σ / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 +
                  Complex.I * ((β / 2 : ℝ) : ℂ) * (s : ℂ)) * (κ : ℂ)) := by ring
    rcases ((isIndecomposable_def μ).mp hind).2.2 ν₁
      ((isFactor_def ν₁ μ).mpr ⟨inferInstance, ν₂, inferInstance, hdecomp⟩) with hdeg₁ | ⟨x, hx⟩
    · exact hnd₁ hdeg₁
    · have hne_μ : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l ≠ 0 := by
        intro s l
        rw [hcf s l]
        rcases zmod2_cases l with rfl | rfl
        · rw [thetaCharFun_zero]; exact Complex.exp_ne_zero _
        · rw [thetaCharFun_one]
          refine mul_ne_zero (Complex.ofReal_ne_zero.mpr fun h0 ↦ ?_) (Complex.exp_ne_zero _)
          have h1 := congrArg (fun ρ ↦ charFunRZ2 ρ 0 1) hx
          dsimp [ν₁] at h1
          rw [charFunRZ2_gaussianEmbedded (β / 2) (half_pos hσ_pos).le 0 1,
            charFunRZ2_conv, hcf 0 1, thetaCharFun_one, h0, Complex.ofReal_zero, zero_mul,
            zero_mul] at h1
          simp at h1
      exact hnd₂ ⟨-x, eq_dirac_neg_of_conv_dirac_conv hne_μ x (hx ▸ hdecomp)⟩

/-! ### Theorem `\ref{th1}`, Item 1: `I(Θ) = Γ(ℝ) * M¹(ℤ(2))` -/

/-- **Theorem `\ref{th1}`, Item 1** (lines 678–680, 699–727): a distribution `μ ∈ Θ` is infinitely
divisible in `Θ` if and only if `μ ∈ Γ(ℝ) * M¹(ℤ(2))`. -/
theorem theorem_1_item1 {μ : Measure (ℝ × ZMod 2)} (hμ : InTheta μ) :
    IsInfinitelyDivisibleInTheta μ ↔ IsGaussianConvZ2 μ := by
  constructor
  · intro hid
    by_contra hg
    obtain ⟨hprob, σ, σ', β, β', κ, hσ, hσ', h15_3, hcf⟩ :=
      (inTheta_not_isGaussianConvZ2_iff μ).mp ⟨hμ, hg⟩
    obtain ⟨hσ'_pos, hσ'_lt, hκ_pos, hκ_le⟩ := (cond15_3_def σ σ' β β' κ).mp h15_3
    have hσ_pos : 0 < σ := hσ'_pos.trans hσ'_lt
    set r : ℝ := Real.sqrt (σ' / σ)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_lt_one : r < 1 := by
      dsimp [r]
      rw [Real.sqrt_lt' zero_lt_one]
      norm_num
      exact (div_lt_one hσ_pos).mpr hσ'_lt
    have hκ_le_r : |κ| ≤ r := by
      have hexp_le : Real.exp (-((β - β') ^ 2 / (4 * (σ - σ')))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (β - β') ^ 2 / (4 * (σ - σ')) :=
          div_nonneg (sq_nonneg _) (by linarith)
        linarith
      calc |κ| ≤ r * Real.exp (-((β - β') ^ 2 / (4 * (σ - σ')))) := hκ_le
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hexp_le hr_nonneg
        _ = r := mul_one r
    have hbound_pow : ∀ n : ℕ, 0 < n → |κ| ≤ r ^ n := by
      intro n hn
      obtain ⟨_, hroot⟩ := (isInfinitelyDivisibleInTheta_def μ).mp hid
      obtain ⟨μₙ, xₙ, hμₙ_theta, heq⟩ := hroot n hn
      obtain ⟨hprobₙ, σₙ, σₙ', βₙ, βₙ', κₙ, hσₙ, hσₙ', hcondₙ, hcfₙ⟩ :=
        (inTheta_def μₙ).mp hμₙ_theta
      have hne_n : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hnorm_eq : ∀ (s : ℝ) (l : ZMod 2),
          ‖charFunRZ2 μ s l‖ = ‖charFunRZ2 μₙ s l‖ ^ n := by
        intro s l
        have hs := congrArg (fun ρ : Measure (ℝ × ZMod 2) ↦ ‖charFunRZ2 ρ s l‖) heq
        rw [charFunRZ2_conv, charFunRZ2_convolutionPower, charFunRZ2_dirac,
          norm_mul, norm_pow, norm_charVal, mul_one] at hs
        exact hs
      have hσₙ_eq : σₙ = σ / (n : ℕ) := by
        have h0 := hnorm_eq 1 0
        rw [hcf 1 0, hcfₙ 1 0, thetaCharFun_zero, thetaCharFun_zero,
          Complex.norm_exp, Complex.norm_exp, ← Real.exp_nat_mul] at h0
        have hre1 : (-(σ : ℂ) * ((1 : ℝ) : ℂ) ^ 2 + Complex.I * (β : ℂ) * ((1 : ℝ) : ℂ)).re =
            -σ := by simp
        have hre2 : (-(σₙ : ℂ) * ((1 : ℝ) : ℂ) ^ 2 + Complex.I * (βₙ : ℂ) * ((1 : ℝ) : ℂ)).re =
            -σₙ := by simp
        rw [hre1, hre2] at h0
        have hinj := Real.exp_injective h0
        field_simp [hne_n] at hinj ⊢
        linarith
      have hκ_pow : |κ| = |κₙ| ^ n := by
        have h1 := hnorm_eq 0 1
        rw [hcf 0 1, hcfₙ 0 1, thetaCharFun_one, thetaCharFun_one] at h1
        simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, add_zero, Complex.exp_zero, mul_one, Complex.norm_real,
          Real.norm_eq_abs] at h1
        exact h1
      have hκₙ_pos : 0 < |κₙ| := by
        by_contra hle0
        have h0 : |κₙ| = 0 := le_antisymm (not_lt.mp hle0) (abs_nonneg _)
        rw [hκ_pow, h0, zero_pow hn.ne'] at hκ_pos
        exact lt_irrefl 0 hκ_pos
      have hσₙ'_eq : σₙ' = σ' / (n : ℕ) := by
        have h1 := hnorm_eq 1 1
        rw [hcf 1 1, hcfₙ 1 1, thetaCharFun_one, thetaCharFun_one, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          Complex.norm_exp, Complex.norm_exp, mul_pow, ← Real.exp_nat_mul, ← hκ_pow] at h1
        have hre1 : (-(σ' : ℂ) * ((1 : ℝ) : ℂ) ^ 2 + Complex.I * (β' : ℂ) * ((1 : ℝ) : ℂ)).re =
            -σ' := by simp
        have hre2 : (-(σₙ' : ℂ) * ((1 : ℝ) : ℂ) ^ 2 +
            Complex.I * (βₙ' : ℂ) * ((1 : ℝ) : ℂ)).re = -σₙ' := by simp
        rw [hre1, hre2] at h1
        have hexp_eq := mul_left_cancel₀ hκ_pos.ne' h1
        have hinj := Real.exp_injective hexp_eq
        field_simp [hne_n] at hinj ⊢
        linarith
      have hκₙ_le_r : |κₙ| ≤ r := by
        have hratio : σₙ' / σₙ = σ' / σ := by
          rw [hσₙ'_eq, hσₙ_eq]
          field_simp [hne_n]
        rcases hcondₙ with h15_3ₙ | h15_4ₙ
        · obtain ⟨_, _, _, hle⟩ := (cond15_3_def _ _ _ _ _).mp h15_3ₙ
          have hexp_le : Real.exp (-((βₙ - βₙ') ^ 2 / (4 * (σₙ - σₙ')))) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : 0 ≤ (βₙ - βₙ') ^ 2 / (4 * (σₙ - σₙ')) := by
              have hlt := (cond15_3_def _ _ _ _ _).mp h15_3ₙ |>.2.1
              exact div_nonneg (sq_nonneg _) (by linarith)
            linarith
          calc |κₙ| ≤ Real.sqrt (σₙ' / σₙ) *
                  Real.exp (-((βₙ - βₙ') ^ 2 / (4 * (σₙ - σₙ')))) := hle
            _ ≤ Real.sqrt (σₙ' / σₙ) * 1 := mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)
            _ = r := by rw [mul_one, hratio]
        · obtain ⟨hσ_eq, _, hκ_le1⟩ := (cond15_4_def _ _ _ _ _).mp h15_4ₙ
          have hσₙ_pos : 0 < σₙ := by
            rw [hσₙ_eq]
            exact div_pos hσ_pos (Nat.cast_pos.mpr hn)
          have hr1 : Real.sqrt (σₙ' / σₙ) = 1 := by
            rw [← hσ_eq, div_self hσₙ_pos.ne', Real.sqrt_one]
          calc |κₙ| ≤ 1 := hκ_le1
            _ = Real.sqrt (σₙ' / σₙ) := hr1.symm
            _ = r := by rw [hratio]
      calc |κ| = |κₙ| ^ n := hκ_pow
        _ ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg κₙ) hκₙ_le_r n
    have htend : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 |κ| hκ_pos)
    have hlt := hN (N + 1) (Nat.le_add_right N 1)
    linarith [hbound_pow (N + 1) (Nat.succ_pos N)]
  · intro hg
    refine (isInfinitelyDivisibleInTheta_def μ).mpr ⟨hμ, fun n hn ↦ ?_⟩
    obtain ⟨hprob, σ, β, κ, hσ, hκ, hcf⟩ := (isGaussianConvZ2_iff μ).mp hg
    have hne_n : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let κₙ : ℝ := if 0 ≤ κ then κ ^ ((1 : ℝ) / (n : ℝ)) else -((-κ) ^ ((1 : ℝ) / (n : ℝ)))
    let xₙ : ℝ × ZMod 2 := if 0 ≤ κ then (0, 0) else (0, if Even n then 1 else 0)
    have hκₙ_abs_le : |κₙ| ≤ 1 := by
      by_cases hk : 0 ≤ κ
      · have hle1 : κ ≤ 1 := (abs_le.mp hκ).2
        simp only [κₙ, hk, ↓reduceIte,
          abs_of_nonneg (Real.rpow_nonneg hk ((1 : ℝ) / (n : ℝ)))]
        exact Real.rpow_le_one hk hle1 (div_nonneg zero_le_one (Nat.cast_nonneg n))
      · push Not at hk
        have hpos : 0 ≤ -κ := by linarith
        have hle1 : -κ ≤ 1 := by linarith [(abs_le.mp hκ).1]
        simp only [κₙ, not_le.mpr hk, ↓reduceIte, abs_neg,
          abs_of_nonneg (Real.rpow_nonneg hpos ((1 : ℝ) / (n : ℝ)))]
        exact Real.rpow_le_one hpos hle1 (div_nonneg zero_le_one (Nat.cast_nonneg n))
    have hκₙ_pow : (κₙ ^ n : ℝ) * (if xₙ.2 = 0 then (1 : ℝ) else -1) = κ := by
      by_cases hk : 0 ≤ κ
      · simp only [κₙ, xₙ, hk, ↓reduceIte, mul_one]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk, one_div_mul_cancel hne_n, Real.rpow_one]
      · push Not at hk
        have hpos : 0 ≤ -κ := by linarith
        simp only [κₙ, xₙ, not_le.mpr hk, ↓reduceIte]
        rw [neg_pow]
        have hrpow : ((-κ) ^ ((1 : ℝ) / (n : ℝ))) ^ n = -κ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos, one_div_mul_cancel hne_n, Real.rpow_one]
        rw [hrpow]
        by_cases hev : Even n
        · simp [hev, hev.neg_one_pow]
        · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
          simp [hev, hodd.neg_one_pow]
    rw [abs_le] at hκₙ_abs_le
    let ωₙ : Measure (ZMod 2) :=
      (ENNReal.ofReal ((1 + κₙ) / 2) • Measure.dirac 0) +
        (ENNReal.ofReal ((1 - κₙ) / 2) • Measure.dirac 1)
    have hωₙ_prob : IsProbabilityMeasure ωₙ := by
      refine ⟨?_⟩
      simp only [ωₙ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      have hsum1 : (1 + κₙ) / 2 + (1 - κₙ) / 2 = 1 := by ring
      rw [hsum1, ENNReal.ofReal_one]
    let μₙ : Measure (ℝ × ZMod 2) :=
      gaussianEmbedded (β / (n : ℕ)) (σ / (n : ℕ)) ∗ ωₙ.map embedZ2
    have hgₙ_ex : IsGaussianConvZ2 μₙ :=
      ⟨β / (n : ℕ), σ / (n : ℕ), div_nonneg hσ (Nat.cast_nonneg n), ωₙ, hωₙ_prob, rfl⟩
    have hcfₙ : ∀ (s : ℝ) (l : ZMod 2),
        charFunRZ2 μₙ s l =
          thetaCharFun (σ / (n : ℕ)) (σ / (n : ℕ)) (β / (n : ℕ)) (β / (n : ℕ)) κₙ s l := by
      intro s l
      dsimp [μₙ]
      rw [charFunRZ2_conv,
        charFunRZ2_gaussianEmbedded (β / (n : ℕ)) (div_nonneg hσ (Nat.cast_nonneg n)) s l,
        charFunRZ2_map_embedZ2 ωₙ s l]
      have h0_ω : (ωₙ {0}).toReal = (1 + κₙ) / 2 := by
        rw [show ωₙ {0} = ENNReal.ofReal ((1 + κₙ) / 2) by simp [ωₙ]]
        exact ENNReal.toReal_ofReal (by linarith)
      have h1_ω : (ωₙ {1}).toReal = (1 - κₙ) / 2 := by
        rw [show ωₙ {1} = ENNReal.ofReal ((1 - κₙ) / 2) by simp [ωₙ]]
        exact ENNReal.toReal_ofReal (by linarith)
      rw [h0_ω, h1_ω]
      rcases zmod2_cases l with rfl | rfl
      · simp [thetaCharFun_zero]
      · simp only [thetaCharFun_one, ↓reduceIte, one_ne_zero]
        have hd : (((1 + κₙ) / 2 - (1 - κₙ) / 2 : ℝ) : ℂ) = (κₙ : ℂ) := by congr 1; ring
        rw [hd, mul_comm]
    refine ⟨μₙ, xₙ, hgₙ_ex.inTheta, ext_of_charFunRZ2 fun s l ↦ ?_⟩
    rw [hcf s l, charFunRZ2_conv, charFunRZ2_convolutionPower, charFunRZ2_dirac, charVal_def]
    have hx1 : xₙ.1 = 0 := by dsimp [xₙ]; split_ifs <;> rfl
    rw [hx1]
    rcases zmod2_cases l with rfl | rfl
    · simp only [thetaCharFun_zero, Complex.ofReal_zero, mul_zero, zero_mul,
        Complex.exp_zero, z2Sign_zero_right, mul_one]
      have h0 : charFunRZ2 μₙ s 0 =
          Complex.exp (-((σ / (n : ℕ) : ℝ) : ℂ) * (s : ℂ) ^ 2 +
            Complex.I * ((β / (n : ℕ) : ℝ) : ℂ) * (s : ℂ)) := by
        have h := hcfₙ s 0
        rw [thetaCharFun_zero] at h
        exact h
      rw [h0, ← Complex.exp_nat_mul]
      have hne_c : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      congr 1
      push_cast
      field_simp [hne_c]
    · simp only [thetaCharFun_one, Complex.ofReal_zero, mul_zero, zero_mul,
        Complex.exp_zero, one_mul, z2Sign_one_right]
      have h1 : charFunRZ2 μₙ s 1 =
          (κₙ : ℂ) * Complex.exp (-((σ / (n : ℕ) : ℝ) : ℂ) * (s : ℂ) ^ 2 +
            Complex.I * ((β / (n : ℕ) : ℝ) : ℂ) * (s : ℂ)) := by
        have h := hcfₙ s 1
        rw [thetaCharFun_one] at h
        exact h
      rw [h1, mul_pow, ← Complex.exp_nat_mul]
      have hne_c : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hexp_eq :
          ((n : ℕ) : ℂ) * (-((σ / (n : ℕ) : ℝ) : ℂ) * (s : ℂ) ^ 2 +
            Complex.I * ((β / (n : ℕ) : ℝ) : ℂ) * (s : ℂ)) =
          -(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β : ℂ) * (s : ℂ) := by
        push_cast
        field_simp [hne_c]
      rw [hexp_eq]
      have hcoeff : ((κₙ : ℂ) ^ n) * (if xₙ.2 = 0 then (1 : ℂ) else -1) = (κ : ℂ) := by
        have hc := congrArg (fun t : ℝ ↦ (t : ℂ)) hκₙ_pow
        push_cast at hc
        convert hc using 2
        split_ifs <;> simp
      calc (κ : ℂ) *
              Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β : ℂ) * (s : ℂ))
          = ((κₙ : ℂ) ^ n * (if xₙ.2 = 0 then (1 : ℂ) else -1)) *
              Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β : ℂ) * (s : ℂ)) := by
            rw [hcoeff]
        _ = (κₙ : ℂ) ^ n *
              Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β : ℂ) * (s : ℂ)) *
              (if xₙ.2 = 0 then (1 : ℂ) else -1) := by ring

/-! ### Theorem `\ref{th1}`, Item 2: characterization of `I₀(Θ)` -/

/-- **Theorem `\ref{th1}`, Item 2** (lines 682–685, 729–760): a distribution `μ ∈ Θ` has no
indecomposable factors (`μ ∈ I₀(Θ)`) if and only if `μ ∈ Γ(ℝ) * M¹(ℤ(2))` and `μ` cannot be
represented as `μ = γ ∗ m_{ℤ(2)}` where `γ` is a nondegenerate Gaussian distribution on `ℝ`. -/
theorem theorem_1_item2 {μ : Measure (ℝ × ZMod 2)} (hμ : InTheta μ) :
    (∀ ν : Measure (ℝ × ZMod 2), IsFactor ν μ → ¬ IsIndecomposable ν) ↔
      IsGaussianConvZ2 μ ∧
        ¬ ∃ (a : ℝ) (b : ℝ), 0 < a ∧ μ = gaussianEmbedded b a ∗ haarZ2 := by
  constructor
  · intro hno_ind
    refine ⟨?_, ?_⟩
    · by_contra hg
      obtain ⟨ν, hfac, hind⟩ := corollary_2 hμ hg
      exact hno_ind ν hfac hind
    · rintro ⟨a, b, ha, rfl⟩
      have ha2 : 0 < a / 2 := half_pos ha
      have ha4 : 0 < a / 4 := by linarith
      have h11 : Cond11_12_7 (a / 2) (a / 4) b b (Real.sqrt (1 / 2)) := by
        refine (cond11_12_7_def (a / 2) (a / 4) b b (Real.sqrt (1 / 2))).mpr
          ⟨ha4, by linarith, ?_⟩
        rw [abs_of_nonneg (Real.sqrt_nonneg _), sub_self, zero_pow two_ne_zero, zero_div,
          neg_zero, Real.exp_zero, mul_one]
        congr 1
        field_simp [ha.ne']
        norm_num
      obtain ⟨μ₁, hμ₁_prob, hμ₁_cf⟩ :=
        exists_probMeasure_thetaCharFun ha2.le ha4.le (Or.inl h11.cond15_3)
      have hind₁ : IsIndecomposable μ₁ := InTheta.isIndecomposable_of_cond11_12_7 h11 hμ₁_cf
      have hfac₁ : IsFactor μ₁ (gaussianEmbedded b a ∗ haarZ2) := by
        refine (isFactor_def μ₁ _).mpr ⟨hμ₁_prob, gaussianEmbedded 0 (a / 2) ∗ haarZ2,
          inferInstance, ext_of_charFunRZ2 fun s l ↦ ?_⟩
        rw [charFunRZ2_conv (gaussianEmbedded b a) haarZ2,
          charFunRZ2_conv μ₁ (gaussianEmbedded 0 (a / 2) ∗ haarZ2),
          charFunRZ2_conv (gaussianEmbedded 0 (a / 2)) haarZ2,
          charFunRZ2_gaussianEmbedded b ha.le s l,
          charFunRZ2_haarZ2 s l, hμ₁_cf s l,
          charFunRZ2_gaussianEmbedded 0 ha2.le s l]
        rcases zmod2_cases l with rfl | rfl
        · simp only [↓reduceIte, mul_one, thetaCharFun_zero, ← Complex.exp_add]
          congr 1; push_cast; ring
        · simp only [one_ne_zero, ↓reduceIte, mul_zero]
      exact hno_ind μ₁ hfac₁ hind₁
  · rintro ⟨hg, hnot_gh⟩ ν hfac hind
    obtain ⟨hprob_ν, η, hprob_η, hconv⟩ := (isFactor_def ν μ).mp hfac
    obtain ⟨hprob_μ, σ, β, κ, hσ, hκ, hcf_μ⟩ := (isGaussianConvZ2_iff μ).mp hg
    by_cases hκ0 : κ = 0
    · have hμ_eq : μ = gaussianEmbedded β σ ∗ haarZ2 := by
        refine ext_of_charFunRZ2 fun s l ↦ ?_
        rw [hcf_μ s l, charFunRZ2_conv, charFunRZ2_gaussianEmbedded β hσ s l,
          charFunRZ2_haarZ2 s l, hκ0]
        rcases zmod2_cases l with rfl | rfl <;> simp [thetaCharFun_zero, thetaCharFun_one]
      have hσ0 : σ = 0 := by
        rcases eq_or_lt_of_le hσ with rfl | hσ_pos
        · rfl
        · exact False.elim (hnot_gh ⟨σ, β, hσ_pos, hμ_eq⟩)
      subst hσ0
      have hshift : haarZ2 = (ν ∗ Measure.dirac (-β, 0)) ∗ η := by
        calc haarZ2 = (gaussianEmbedded β 0 ∗ haarZ2) ∗ Measure.dirac (-β, 0) := by
              refine ext_of_charFunRZ2 fun s l ↦ ?_
              rw [charFunRZ2_conv, charFunRZ2_conv, charFunRZ2_gaussianEmbedded β le_rfl s l,
                charFunRZ2_haarZ2 s l, charFunRZ2_dirac, charVal_def]
              rcases zmod2_cases l with rfl | rfl
              · simp [← Complex.exp_add]
              · simp [one_ne_zero]
          _ = μ ∗ Measure.dirac (-β, 0) := by rw [← hμ_eq]
          _ = (ν ∗ η) ∗ Measure.dirac (-β, 0) := by rw [hconv]
          _ = ν ∗ (η ∗ Measure.dirac (-β, 0)) := Measure.conv_assoc _ _ _
          _ = ν ∗ (Measure.dirac (-β, 0) ∗ η) := by rw [Measure.conv_comm η]
          _ = (ν ∗ Measure.dirac (-β, 0)) ∗ η := (Measure.conv_assoc _ _ _).symm
      let ω_haar : Measure (ZMod 2) :=
        (ENNReal.ofReal (1 / 2) • Measure.dirac 0) + (ENNReal.ofReal (1 / 2) • Measure.dirac 1)
      have hω_haar_prob : IsProbabilityMeasure ω_haar := by
        refine ⟨?_⟩
        simp only [ω_haar, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
          measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
      have hfac' : IsFactor (ν ∗ Measure.dirac (-β, 0)) (ω_haar.map embedZ2) :=
        (isFactor_def _ _).mpr ⟨inferInstance, η, inferInstance,
          haarZ2_eq_map_embedZ2.symm.trans hshift⟩
      exact z2_measure_no_indecomposable_factor ω_haar hfac' (hind.conv_dirac (-β, 0))
    · have hne_μ : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l ≠ 0 := by
        intro s l
        rw [hcf_μ s l]
        rcases zmod2_cases l with rfl | rfl
        · rw [thetaCharFun_zero]; exact Complex.exp_ne_zero _
        · rw [thetaCharFun_one]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ0) (Complex.exp_ne_zero _)
      obtain ⟨hν_theta, _, _, _, σ₁, σ₁', β₁, β₁', κ₁, σ₂, σ₂', β₂, β₂', κ₂,
        hσ₁, hσ₁', hσ₂, hσ₂', hcond₁, hcond₂, hcf₁, _, hcf_sum⟩ :=
        hμ.factor_inTheta_of_ne_zero hne_μ hconv
      have hκ₁_ne : κ₁ ≠ 0 := by
        intro h0
        have h := hcf₁ 0 1
        rw [thetaCharFun_one, h0, Complex.ofReal_zero, zero_mul] at h
        have hne1 := hne_μ 0 1
        rw [hconv, charFunRZ2_conv, h, zero_mul] at hne1
        exact hne1 rfl
      have hκ₂_ne : κ₂ ≠ 0 := by
        intro h0
        have h := hcf_sum 0 1
        rw [thetaCharFun_one, h0, mul_zero, Complex.ofReal_zero, zero_mul] at h
        exact hne_μ 0 1 h
      have hcf_eq : ∀ (s : ℝ) (l : ZMod 2),
          thetaCharFun (σ₁ + σ₂) (σ₁' + σ₂') (β₁ + β₂) (β₁' + β₂') (κ₁ * κ₂) s l =
            thetaCharFun σ σ β β κ s l := by
        intro s l
        rw [← hcf_sum s l, hcf_μ s l]
      obtain ⟨hσ_sum, hσ'_sum, _, _, _⟩ :=
        thetaCharFun_params_inj_of_ne_zero (mul_ne_zero hκ₁_ne hκ₂_ne) hcf_eq
      have hle₁ : σ₁' ≤ σ₁ := by
        rcases hcond₁ with h | h
        · exact ((cond15_3_def _ _ _ _ _).mp h).2.1.le
        · exact ((cond15_4_def _ _ _ _ _).mp h).1.ge
      have hle₂ : σ₂' ≤ σ₂ := by
        rcases hcond₂ with h | h
        · exact ((cond15_3_def _ _ _ _ _).mp h).2.1.le
        · exact ((cond15_4_def _ _ _ _ _).mp h).1.ge
      have h15_4₁ : Cond15_4 σ₁ σ₁' β₁ β₁' κ₁ := by
        rcases hcond₁ with h | h
        · have hlt := ((cond15_3_def _ _ _ _ _).mp h).2.1
          linarith
        · exact h
      exact not_isIndecomposable_of_isGaussianConvZ2
        (inTheta_of_cond15_4_isGaussianConvZ2 hσ₁ h15_4₁ hcf₁) hind

/-! ### Theorem `\ref{th1}`, Item 3: characterization of `Ind(Θ)` -/

/-- **Theorem `\ref{th1}`, Item 3** (lines 687–696, 761–767): a distribution `μ ∈ Θ` is
indecomposable if and only if its characteristic function has the form `thetaCharFun σ σ' β β' κ`
with parameters satisfying the boundary relation `Cond11_12_7`. -/
theorem theorem_1_item3 {μ : Measure (ℝ × ZMod 2)} (hμ : InTheta μ) :
    IsIndecomposable μ ↔
      ∃ (σ σ' β β' κ : ℝ), 0 ≤ σ ∧ 0 ≤ σ' ∧
        Cond11_12_7 σ σ' β β' κ ∧
        ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = thetaCharFun σ σ' β β' κ s l := by
  constructor
  · intro hind
    have hnot_g : ¬ IsGaussianConvZ2 μ := fun hg ↦ not_isIndecomposable_of_isGaussianConvZ2 hg hind
    obtain ⟨hprob, σ, σ', β, β', κ, hσ, hσ', h15_3, hcf⟩ :=
      (inTheta_not_isGaussianConvZ2_iff μ).mp ⟨hμ, hnot_g⟩
    refine ⟨σ, σ', β, β', κ, hσ, hσ', ?_, hcf⟩
    by_contra hnot_11
    obtain ⟨hσ'_pos, hσ'_lt, hκ_pos, hκ_le⟩ := (cond15_3_def σ σ' β β' κ).mp h15_3
    have h14 : Cond14_12_2 σ σ' β β' κ :=
      (cond14_12_2_def σ σ' β β' κ).mpr ⟨hσ'_pos, hσ'_lt, hκ_pos,
        lt_of_le_of_ne hκ_le fun heq ↦
          hnot_11 ((cond11_12_7_def σ σ' β β' κ).mpr ⟨hσ'_pos, hσ'_lt, heq⟩)⟩
    have hσ_pos : 0 < σ := hσ'_pos.trans hσ'_lt
    set b : ℝ := Real.exp (-((β - β') ^ 2 / (4 * (σ - σ'))))
    have hb_pos : 0 < b := Real.exp_pos _
    have hb_le_one : b ≤ 1 := by
      dsimp [b]
      rw [Real.exp_le_one_iff]
      have hdiv : 0 ≤ (β - β') ^ 2 / (4 * (σ - σ')) :=
        div_nonneg (sq_nonneg _) (by linarith)
      linarith
    have hsqrt_lt_one : Real.sqrt (σ' / σ) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      norm_num
      exact (div_lt_one hσ_pos).mpr hσ'_lt
    have hκ_lt_b : |κ| < b := by
      calc |κ| < Real.sqrt (σ' / σ) * b :=
            ((cond14_12_2_def σ σ' β β' κ).mp h14).2.2.2
        _ < 1 * b := mul_lt_mul_of_pos_right hsqrt_lt_one hb_pos
        _ = b := one_mul b
    have hden_pos : 0 < b ^ 2 - κ ^ 2 := by
      have habs_sq : |κ| ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rwa [abs_abs, abs_of_pos hb_pos])
      have hsq : κ ^ 2 < b ^ 2 := by simpa [sq_abs] using habs_sq
      linarith
    have hκ_sq_lt_ratio : κ ^ 2 < (σ' / σ) * b ^ 2 := by
      have hlt_sb : |κ| < Real.sqrt (σ' / σ) * b :=
        ((cond14_12_2_def σ σ' β β' κ).mp h14).2.2.2
      have hsq : |κ| ^ 2 < (Real.sqrt (σ' / σ) * b) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos (mul_pos (Real.sqrt_pos.mpr
          (div_pos hσ'_pos hσ_pos)) hb_pos)]; exact hlt_sb)
      rw [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg hσ'_pos.le hσ_pos.le)] at hsq
      exact hsq
    have hnum_pos : 0 < σ' * b ^ 2 - σ * κ ^ 2 := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hσ_pos] at hκ_sq_lt_ratio
      linarith
    set a : ℝ := (σ' * b ^ 2 - σ * κ ^ 2) / (b ^ 2 - κ ^ 2)
    have ha_pos : 0 < a := div_pos hnum_pos hden_pos
    have hκ_ne : κ ≠ 0 := abs_pos.mp hκ_pos
    have hσ'_sub_a : σ' - a = (σ - σ') * κ ^ 2 / (b ^ 2 - κ ^ 2) := by
      dsimp [a]
      field_simp [hden_pos.ne']
      ring
    have ha_lt_σ' : a < σ' := by
      have hpos : 0 < σ' - a := by
        rw [hσ'_sub_a]
        exact div_pos (mul_pos (sub_pos.mpr hσ'_lt) (sq_pos_of_ne_zero hκ_ne)) hden_pos
      linarith
    have hσ_sub_a : σ - a = (σ - σ') * b ^ 2 / (b ^ 2 - κ ^ 2) := by
      dsimp [a]
      field_simp [hden_pos.ne']
      ring
    have hratio_eq : (σ' - a) / (σ - a) = (|κ| / b) ^ 2 := by
      rw [hσ'_sub_a, hσ_sub_a, div_div_div_cancel_right₀ hden_pos.ne',
        mul_div_mul_left _ _ (sub_pos.mpr hσ'_lt).ne', div_pow, sq_abs]
    have h11_nu : Cond11_12_7 (σ - a) (σ' - a) β β' κ := by
      refine (cond11_12_7_def (σ - a) (σ' - a) β β' κ).mpr ⟨sub_pos.mpr ha_lt_σ', by linarith, ?_⟩
      have hdiff_eq : (σ - a) - (σ' - a) = σ - σ' := by ring
      rw [hdiff_eq, hratio_eq, Real.sqrt_sq (div_nonneg (abs_nonneg κ) hb_pos.le),
        div_mul_cancel₀ _ hb_pos.ne']
    obtain ⟨ν, hν_prob, hν_cf⟩ :=
      exists_probMeasure_thetaCharFun (by linarith) (by linarith) (Or.inl h11_nu.cond15_3)
    have hν_theta : InTheta ν :=
      (inTheta_def ν).mpr ⟨hν_prob, σ - a, σ' - a, β, β', κ, by linarith, by linarith,
        Or.inl h11_nu.cond15_3, hν_cf⟩
    have hν_ind : IsIndecomposable ν := InTheta.isIndecomposable_of_cond11_12_7 h11_nu hν_cf
    have hconv : μ = ν ∗ gaussianEmbedded 0 a := by
      refine ext_of_charFunRZ2 fun s l ↦ ?_
      rw [hcf s l, charFunRZ2_conv, hν_cf s l, charFunRZ2_gaussianEmbedded 0 ha_pos.le s l]
      rcases zmod2_cases l with rfl | rfl
      · simp only [thetaCharFun_zero, ← Complex.exp_add]
        congr 1; push_cast; ring
      · simp only [thetaCharFun_one]
        rw [mul_assoc (κ : ℂ), ← Complex.exp_add]
        congr 2; push_cast; ring
    have hdec : IsDecomposable (ν ∗ gaussianEmbedded 0 a) :=
      isDecomposable_of_conv_nondegenerate hν_ind.not_isDegenerate
        (not_isDegenerate_gaussianEmbedded (β := 0) ha_pos)
    rw [← hconv] at hdec
    obtain ⟨_, η₁, η₂, hprob₁, hnd₁, hprob₂, hnd₂, hdecomp⟩ := (isDecomposable_def μ).mp hdec
    rcases ((isIndecomposable_def μ).mp hind).2.2 η₁
      ((isFactor_def η₁ μ).mpr ⟨hprob₁, η₂, hprob₂, hdecomp⟩) with hdeg₁ | ⟨x, rfl⟩
    · exact hnd₁ hdeg₁
    · exact hnd₂ ⟨-x, eq_dirac_neg_of_conv_dirac_conv
        (fun s l ↦ hμ.charFunRZ2_ne_zero_of_isIndecomposable hind s l) x hdecomp⟩
  · rintro ⟨σ, σ', β, β', κ, _, _, h11, hcf⟩
    have : IsProbabilityMeasure μ := ((inTheta_def μ).mp hμ).1
    exact InTheta.isIndecomposable_of_cond11_12_7 h11 hcf

/-- **Theorem `\ref{th1}`** (lines 669–698): combined statement of all three characterizations in
the semigroup `Θ`. -/
theorem theorem_1 {μ : Measure (ℝ × ZMod 2)} (hμ : InTheta μ) :
    (IsInfinitelyDivisibleInTheta μ ↔ IsGaussianConvZ2 μ) ∧
      ((∀ ν : Measure (ℝ × ZMod 2), IsFactor ν μ → ¬ IsIndecomposable ν) ↔
        IsGaussianConvZ2 μ ∧
          ¬ ∃ (a : ℝ) (b : ℝ), 0 < a ∧ μ = gaussianEmbedded b a ∗ haarZ2) ∧
      (IsIndecomposable μ ↔
        ∃ (σ σ' β β' κ : ℝ), 0 ≤ σ ∧ 0 ≤ σ' ∧
          Cond11_12_7 σ σ' β β' κ ∧
          ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = thetaCharFun σ σ' β β' κ s l) :=
  ⟨theorem_1_item1 hμ, theorem_1_item2 hμ, theorem_1_item3 hμ⟩

/-! ### Non-vacuity witnesses and Lemma `\ref{lem6}` erratum counterexample -/

/-- Non-vacuity witness for `Ind(Θ)`: there exists an indecomposable distribution in
`Θ \ (Γ(ℝ) * M¹(ℤ(2)))` (taking `σ = 2, σ' = 1, β = β' = 0, κ = √(1/2)`). -/
theorem nonvacuity_indecomposable_in_theta :
    ∃ μ : Measure (ℝ × ZMod 2),
      InTheta μ ∧ ¬ IsGaussianConvZ2 μ ∧ IsIndecomposable μ := by
  have h11 : Cond11_12_7 2 1 0 0 (Real.sqrt (1 / 2)) := by
    refine (cond11_12_7_def 2 1 0 0 (Real.sqrt (1 / 2))).mpr ⟨zero_lt_one, one_lt_two, ?_⟩
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    norm_num
  obtain ⟨μ, hprob, hcf⟩ :=
    exists_probMeasure_thetaCharFun (by norm_num) zero_le_one (Or.inl h11.cond15_3)
  have hμ : InTheta μ :=
    (inTheta_def μ).mpr ⟨hprob, 2, 1, 0, 0, Real.sqrt (1 / 2),
      by norm_num, zero_le_one, Or.inl h11.cond15_3, hcf⟩
  have hind : IsIndecomposable μ := InTheta.isIndecomposable_of_cond11_12_7 h11 hcf
  exact ⟨μ, hμ, fun hg ↦ not_isIndecomposable_of_isGaussianConvZ2 hg hind, hind⟩

/-- Non-vacuity witness for decomposable elements of `Θ \ (Γ(ℝ) * M¹(ℤ(2)))` (taking
`σ = 2, σ' = 1, β = β' = 0, κ = 1/2`). -/
theorem nonvacuity_decomposable_not_gaussianConvZ2 :
    ∃ μ : Measure (ℝ × ZMod 2),
      InTheta μ ∧ ¬ IsGaussianConvZ2 μ ∧ IsDecomposable μ := by
  have h15_3 : Cond15_3 2 1 0 0 (1 / 2) := by
    refine (cond15_3_def 2 1 0 0 (1 / 2)).mpr ⟨zero_lt_one, one_lt_two, by norm_num, ?_⟩
    have hexp : Real.exp (-((0 - 0 : ℝ) ^ 2 / (4 * (2 - 1)))) = 1 := by norm_num
    rw [hexp, mul_one]
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ 1 / 2 := by norm_num
    calc |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      _ = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt hsq
  obtain ⟨μ, hprob, hcf⟩ :=
    exists_probMeasure_thetaCharFun (by norm_num) zero_le_one (Or.inl h15_3)
  have hμ : InTheta μ :=
    (inTheta_def μ).mpr ⟨hprob, 2, 1, 0, 0, 1 / 2,
      by norm_num, zero_le_one, Or.inl h15_3, hcf⟩
  have hnot_g : ¬ IsGaussianConvZ2 μ := by
    intro hg
    obtain ⟨_, σ₀, β₀, ω, _, _, hcf_g⟩ := (isGaussianConvZ2_iff μ).mp hg
    have heq : ∀ (s : ℝ) (l : ZMod 2),
        thetaCharFun 2 1 0 0 (1 / 2) s l = thetaCharFun σ₀ σ₀ β₀ β₀ ω s l := fun s l ↦
      (hcf s l).symm.trans (hcf_g s l)
    obtain ⟨rfl, h12, _, _, _⟩ :=
      thetaCharFun_params_inj_of_ne_zero (by norm_num) heq
    norm_num at h12
  have hnot_ind : ¬ IsIndecomposable μ := by
    intro hind
    obtain ⟨σ, σ', β, β', κ, _, _, h11, hcf'⟩ := (theorem_1_item3 hμ).mp hind
    have heq : ∀ (s : ℝ) (l : ZMod 2),
        thetaCharFun 2 1 0 0 (1 / 2) s l = thetaCharFun σ σ' β β' κ s l := fun s l ↦
      (hcf s l).symm.trans (hcf' s l)
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
      thetaCharFun_params_inj_of_ne_zero (by norm_num) heq
    have heq_abs := ((cond11_12_7_def 2 1 0 0 (1 / 2)).mp h11).2.2
    norm_num at heq_abs
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq_abs
    norm_num at hsq
  rcases proposition_3 hμ (fun hdeg ↦ hnot_g (by
    obtain ⟨x, rfl⟩ := (isDegenerate_def μ).mp hdeg
    exact IsGaussianConvZ2.of_dirac x)) with hg | hind | ⟨ν, a, hν_theta, hν_ind, ha, hconv⟩
  · exact False.elim (hnot_g hg)
  · exact False.elim (hnot_ind hind)
  · have : IsProbabilityMeasure ν := ((inTheta_def ν).mp hν_theta).1
    refine ⟨μ, hμ, hnot_g, ?_⟩
    rw [hconv]
    exact isDecomposable_of_conv_nondegenerate hν_ind.not_isDegenerate
      (not_isDegenerate_gaussianEmbedded ha)

/-- Counterexample to the literal statement of Lemma `\ref{lem6}` (`main.tex`, lines 202–209):
for `(σ, σ', β, β', κ) = (1, 0, 0, 0, 0)`, the signed measure `thetaSignedMeasure 1 0 0 0 0` is a
nonnegative measure (`gaussianEmbedded 0 1 ∗ haarZ2`), yet neither `Cond15_3` nor `Cond15_4`
holds. -/
theorem erratum_lem6_counterexample :
    0 ≤ thetaSignedMeasure 1 0 0 0 0 ∧
      ¬ Cond15_3 1 0 0 0 0 ∧
      ¬ Cond15_4 1 0 0 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (zero_le_thetaSignedMeasure_iff zero_le_one le_rfl 0 0 0).mpr (Or.inl rfl)
  · intro h15_3
    have hpos := ((cond15_3_def 1 0 0 0 0).mp h15_3).1
    exact lt_irrefl 0 hpos
  · intro h15_4
    have heq := ((cond15_4_def 1 0 0 0 0).mp h15_4).1
    exact one_ne_zero heq

end Papers.arxiv_2312_08637
