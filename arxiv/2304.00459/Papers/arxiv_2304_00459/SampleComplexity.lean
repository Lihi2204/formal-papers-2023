module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Fan, Christos Thrampoulidis, Mark
   Schmidt, "Fast Convergence of Random Reshuffling under Over-Parameterization and the
   Polyak-\L ojasiewicz Condition", arXiv:2304.00459 (v1), https://arxiv.org/abs/2304.00459.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.GrowthConditions
public import Papers.arxiv_2304_00459.ProbabilityMeasures
import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2304_00459.DriftBounds
import Papers.arxiv_2304_00459.GrowthAndSGD
import Papers.arxiv_2304_00459.Convergence

/-!
# Sample Complexity Bounds, Rate Comparisons, and Joint Non-Vacuity Witness

Formalizes Section 5 Remarks 1 and 2, the Section 4 Table 1 `Interp+Invex` sample complexity
bounds, Appendix E comparisons with Nguyen et al., and a concrete joint non-vacuity witness from
Fan, Thrampoulidis, and Schmidt (`arXiv:2304.00459v1`):

* Sample complexity bounds: `rr_sample_complexity_of_strongGrowth`,
  `rr_sample_complexity_of_weakGrowth`, `rr_sample_complexity_of_interp_invex`,
  `ig_sample_complexity_of_strongGrowth`, `ig_sample_complexity_of_strongGrowth_simplified`,
  `ig_sample_complexity_of_weakGrowth`, `ig_sample_complexity_of_weakGrowth_simplified`, and
  `ig_sample_complexity_of_interp_invex`.
* Rate comparisons: `rr_rate_factor_le_ig_sgc`, `rr_rate_factor_le_ig_wgc`,
  `rr_rate_factor_lt_sgd_sgc`, `rr_rate_factor_lt_sgd_sgc_of_eq`,
  `rr_rate_factor_lt_sgd_sgc_of_hasStrongGrowth`, `rr_rate_factor_lt_sgd_wgc`,
  `rr_rate_factor_lt_sgd_wgc_of_eq`, `rr_rate_factor_lt_sgd_wgc_of_hasWeakGrowth`,
  `ig_rate_factor_lt_sgd_sgc`, `ig_rate_factor_lt_sgd_sgc_of_hasStrongGrowth`,
  `ig_rate_factor_lt_sgd_wgc`, and `ig_rate_factor_lt_sgd_wgc_of_hasWeakGrowth`.
* Appendix E comparisons and witness: `nguyen_et_al_interp_complexity`,
  `nguyen_et_al_sgc_complexity`, `rr_interp_invex_rate_factor_le_nguyen`,
  `rr_interp_invex_rate_factor_le_nguyen_of_isPolyakLojasiewicz`,
  `rr_sgc_rate_factor_le_nguyen_iff`, `rr_sgc_rate_factor_le_nguyen`,
  `rr_sgc_rate_factor_le_nguyen_of_hasStrongGrowth`,
  `exists_counterexample_rr_sgc_rate_factor_gt_nguyen`, and
  `exists_nontrivial_rr_ig_sgd_witness`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2304_00459

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

/-! ### Private algebraic and step-size helpers -/

private lemma wgc_pos_params
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {α μ L fStar : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasWeakGrowth α L fStar f g)
    {x₀ : E} (hδ0 : 0 < TauCeti.finiteSumObj f x₀ - fStar) : 0 < L ∧ 0 < α := by
  have hL : 0 < L := by
    refine lt_of_le_of_ne hsmooth.nonneg fun hL0 ↦ ?_
    have hbound := hwgc.bound x₀
    rw [← hL0, mul_zero, zero_mul] at hbound
    have hgrad_le := (Optimization.norm_finiteSumGrad_sq_le hn g x₀).trans hbound
    have hpl_x0 := hpl.two_mul_sub_le_norm_sq x₀
    have hpos : 0 < 2 * μ * (TauCeti.finiteSumObj f x₀ - fStar) :=
      mul_pos (mul_pos two_pos hpl.pos) hδ0
    linarith
  exact ⟨hL, (div_pos hpl.pos hL).trans_le
    (div_le_of_isPolyakLojasiewicz_hasWeakGrowth hn hL hpl hwgc ⟨x₀, sub_pos.1 hδ0⟩)⟩

private lemma complexity_of_pl
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {k₁ k₂ δ_T ε η μ fStar η₂ : ℝ} (hk1 : 1 ≤ k₁) (hk2 : 1 ≤ k₂)
    {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    {x₀ : E} (hδ0 : 0 < TauCeti.finiteSumObj f x₀ - fStar) (hε : 0 < ε) {T : ℕ}
    (hη₂ : 0 < componentLipMax hn L_i → 0 < η₂)
    (hη : η = min (1 / (k₁ * (n : ℝ) * componentLipMax hn L_i)) (1 / η₂))
    (hrec : 0 ≤ η → η ≤ min (1 / (k₁ * (n : ℝ) * componentLipMax hn L_i)) (1 / η₂) →
      δ_T ≤ (1 - 1 / k₂ * (n : ℝ) * μ * η) ^ T * (TauCeti.finiteSumObj f x₀ - fStar))
    (hK : max (k₁ * (n : ℝ) * componentLipMax hn L_i) η₂ * (μ / k₂)⁻¹ *
      Real.log ((TauCeti.finiteSumObj f x₀ - fStar) / ε) ≤ (n : ℝ) * (T : ℝ)) : δ_T ≤ ε := by
  set L_max := componentLipMax hn L_i
  have hμ_le := mu_le_lip_of_isPolyakLojasiewicz
    (hasLipschitzGrad_finiteSumObj_componentLipMax hn hsmooth_i) hpl ⟨x₀, sub_pos.1 hδ0⟩
  have hμ : 0 < μ := hpl.pos
  have hLmax : 0 < L_max := hμ.trans_le hμ_le
  have hη₂_pos : 0 < η₂ := hη₂ hLmax
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hη1 : 0 < k₁ * (n : ℝ) * L_max := by positivity
  have hη_eq : η = min (k₁ * (n : ℝ) * L_max)⁻¹ η₂⁻¹ := by simpa [one_div] using hη
  have hη_pos : 0 < η := hη_eq ▸ lt_min (inv_pos.2 hη1) (inv_pos.2 hη₂_pos)
  have hprod : η * (k₁ * (n : ℝ) * L_max) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hη.le.trans (min_le_left _ _))
  have hmul : η * (n : ℝ) * L_max ≤ η * (k₁ * (n : ℝ) * L_max) := by
    have hnn : 0 ≤ η * (n : ℝ) * L_max := by positivity
    nlinarith
  have hμ_div : μ / k₂ ≤ L_max := (div_le_self hμ.le hk2).trans hμ_le
  have hstep : η * (μ / k₂) * (n : ℝ) ≤ 1 := by
    have h1 : η * (μ / k₂) * (n : ℝ) ≤ η * L_max * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_div hη_pos.le) hn_pos.le
    linarith [show η * L_max * (n : ℝ) = η * (n : ℝ) * L_max by ring]
  exact recurrence_sample_complexity_of_eq_min
    ((hrec hη_pos.le hη.le).trans_eq (by ring_nf)) hη_pos (by positivity) hn hstep
    hη1 hη₂_pos hη_eq hδ0 hε hK

private lemma sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num

private lemma ig_max_eq_right {n : ℕ} {L_max x : ℝ} (hLmax : 0 ≤ L_max) (hx : 1 ≤ x) :
    max (Real.sqrt 2 * (n : ℝ) * L_max) (2 * L_max * (n : ℝ) * Real.sqrt x) =
      2 * L_max * (n : ℝ) * Real.sqrt x := by
  have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.2 hx
  have hmul : Real.sqrt 2 ≤ 2 * Real.sqrt x := by linarith [sqrt_two_le_two]
  exact max_eq_right (by nlinarith [mul_nonneg (Nat.cast_nonneg n) hLmax])

private lemma sqrt_nat_le_self (n : ℕ) (hn : 0 < n) : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
  have hs1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn)
  calc Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) * 1 := (mul_one _).symm
    _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)
    _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)

private lemma max_mul_nonneg_eq {a b c : ℝ} (hc : 0 ≤ c) :
    max a b * c = max (a * c) (b * c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h hc)]

private lemma sgc_rate_lt_of_sq {m L_max L μ ρ : ℝ} (hm : 0 ≤ m) (hL : 0 < L) (hμ : 0 < μ)
    (hρ : 0 < ρ) (h1 : m * L_max ^ 2 < ρ * L ^ 2) :
    (L_max / μ) * Real.sqrt m * Real.sqrt ρ < ρ * (L / μ) := by
  have hsq : (L_max * Real.sqrt m * Real.sqrt ρ) ^ 2 < (ρ * L) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hm, Real.sq_sqrt hρ.le]; nlinarith
  calc (L_max / μ) * Real.sqrt m * Real.sqrt ρ = (L_max * Real.sqrt m * Real.sqrt ρ) / μ := by ring
    _ < (ρ * L) / μ :=
        div_lt_div_of_pos_right (lt_of_pow_lt_pow_left₀ 2 (mul_pos hρ hL).le hsq) hμ
    _ = ρ * (L / μ) := by ring

private lemma wgc_rate_lt_of_sq {m L_max L μ α : ℝ} (hm : 0 ≤ m) (hL : 0 < L) (hμ : 0 < μ)
    (hα : 0 < α) (h1 : m * (μ * L_max ^ 2) < α * L ^ 3) :
    (L_max / μ) * Real.sqrt m * Real.sqrt (α * L / μ) < α * (L ^ 2 / μ ^ 2) := by
  have hsq : ((L_max / μ) * Real.sqrt m * Real.sqrt (α * L / μ)) ^ 2 <
      (α * (L ^ 2 / μ ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hm, Real.sq_sqrt (by positivity)]
    have hlhs : (L_max / μ) ^ 2 * m * (α * L / μ) =
        (m * (μ * L_max ^ 2)) * (α * L / μ ^ 4) := by field_simp [hμ.ne']
    have hrhs : (α * (L ^ 2 / μ ^ 2)) ^ 2 = (α * L ^ 3) * (α * L / μ ^ 4) := by
      field_simp [hμ.ne']
    rw [hlhs, hrhs]; exact mul_lt_mul_of_pos_right h1 (by positivity)
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-! ### Sample Complexity Bounds (Remarks 1 & 2, Table 1 `Interp+Invex`) -/

section SampleComplexityBounds

/-- **Remark 1 (RR + $\mu$-PL sample complexity under SGC).** -/
theorem rr_sample_complexity_of_strongGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L μ fStar ρ ε η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsgc : Optimization.HasStrongGrowth ρ g)
    (hη : η = min (1 / (2 * (n : ℝ) * componentLipMax hn L_i))
      (1 / (2 * Real.sqrt 2 * componentLipMax hn L_i * Real.sqrt ((n : ℝ) * ρ))))
    (x₀ : E) (hδ0 : 0 < TauCeti.finiteSumObj f x₀ - fStar) (hε : 0 < ε) (T : ℕ)
    (hK : max (2 * (n : ℝ) * componentLipMax hn L_i)
        (2 * Real.sqrt 2 * componentLipMax hn L_i * Real.sqrt ((n : ℝ) * ρ)) *
        (μ / 4)⁻¹ * Real.log ((TauCeti.finiteSumObj f x₀ - fStar) / ε) ≤ (n : ℝ) * (T : ℝ)) :
    ∫ ω : Fin T → Equiv.Perm (Fin n),
        (TauCeti.finiteSumObj f (rrRun g η x₀ T ω) - fStar) ∂rrProductMeasure T n ≤ ε := by
  refine complexity_of_pl hn (by norm_num) (by norm_num) hsmooth_i hpl hδ0 hε
    (fun hLmax ↦ mul_pos (by positivity)
      (Real.sqrt_pos.2 (mul_pos (Nat.cast_pos.2 hn) (zero_lt_one.trans_le hsgc.one_le))))
    hη (fun hη0 hη_le ↦ ?_) hK
  simpa only [sq, mul_zero, zero_div, add_zero] using
    integral_finiteSumObj_rrRun_sub_le_of_noisyStrongGrowth_of_le_min
      hn hsmooth hsmooth_i hpl hsgc.hasNoisyStrongGrowth hη0 hη_le x₀ T

/-- **Remark 1 (RR + $\mu$-PL sample complexity under WGC).** -/
theorem rr_sample_complexity_of_weakGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L μ fStar α ε η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasWeakGrowth α L fStar f g)
    (hη : η = min (1 / (2 * (n : ℝ) * componentLipMax hn L_i))
      (1 / (2 * Real.sqrt 2 * componentLipMax hn L_i * Real.sqrt (n : ℝ) *
        Real.sqrt (α * L / μ))))
    (x₀ : E) (hδ0 : 0 < TauCeti.finiteSumObj f x₀ - fStar) (hε : 0 < ε) (T : ℕ)
    (hK : max (2 * (n : ℝ) * componentLipMax hn L_i)
        (2 * Real.sqrt 2 * componentLipMax hn L_i * Real.sqrt (n : ℝ) *
          Real.sqrt (α * L / μ)) *
        (μ / 4)⁻¹ * Real.log ((TauCeti.finiteSumObj f x₀ - fStar) / ε) ≤ (n : ℝ) * (T : ℝ)) :
    ∫ ω : Fin T → Equiv.Perm (Fin n),
        (TauCeti.finiteSumObj f (rrRun g η x₀ T ω) - fStar) ∂rrProductMeasure T n ≤ ε := by
  obtain ⟨hL, hα⟩ := wgc_pos_params hn hsmooth hpl hwgc hδ0
  have hμ := hpl.pos
  refine complexity_of_pl hn (by norm_num) (by norm_num) hsmooth_i hpl hδ0 hε
    (fun hLmax ↦ by positivity) hη (fun hη0 hη_le ↦ ?_) hK
  simpa only [sq, mul_zero, zero_div, add_zero] using
    integral_finiteSumObj_rrRun_sub_le_of_noisyWeakGrowth_of_le_min
      hn hsmooth hsmooth_i hpl hwgc.hasNoisyWeakGrowth hη0 hη_le x₀ T

/-- **Table 1 (`RR/PL Interp+Invex`):** RR sample complexity under interpolation and invexity. -/
theorem rr_sample_complexity_of_interp_invex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {L μ ε η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E} {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (hinvex : ∀ i : Fin n, ∀ z : E, g i z = 0 → IsMinOn (f i) Set.univ z)
    (hinterp : Optimization.IsInterpolatingFiniteSum g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ (TauCeti.finiteSumObj f xStar)
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hη : η = min (1 / (2 * (n : ℝ) * componentLipMax hn L_i))
      (1 / (2 * Real.sqrt 2 * componentLipMax hn L_i *
        Real.sqrt ((n : ℝ) * (componentLipMax hn L_i / μ)))))
    (x₀ : E) (hδ0 : 0 < TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar)
    (hε : 0 < ε) (T : ℕ)
    (hK : max (2 * (n : ℝ) * componentLipMax hn L_i)
        (2 * Real.sqrt 2 * componentLipMax hn L_i *
          Real.sqrt ((n : ℝ) * (componentLipMax hn L_i / μ))) *
        (μ / 4)⁻¹ * Real.log ((TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) / ε) ≤
        (n : ℝ) * (T : ℝ)) :
    ∫ ω : Fin T → Equiv.Perm (Fin n),
        (TauCeti.finiteSumObj f (rrRun g η x₀ T ω) - TauCeti.finiteSumObj f xStar)
        ∂rrProductMeasure T n ≤ ε := by
  have hμ := hpl.pos
  exact complexity_of_pl hn (by norm_num) (by norm_num) hsmooth_i hpl hδ0 hε
    (fun hLmax ↦ by positivity) hη (fun hη0 hη_le ↦
      integral_finiteSumObj_rrRun_sub_le_of_interp_invex
        hn hsmooth hsmooth_i hmin hinvex hinterp hpl hη0 hη_le x₀ T) hK

/-- **Remark 2 (IG + $\mu$-PL sample complexity under SGC, max form).** -/
theorem ig_sample_complexity_of_strongGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {L μ fStar ρ ε η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsgc : Optimization.HasStrongGrowth ρ g) (π : Equiv.Perm (Fin n))
    (hη : η = min (1 / (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i))
      (1 / (2 * componentLipMax hn L_i * (n : ℝ) * Real.sqrt ρ)))
    (x₀ : E) (hδ0 : 0 < TauCeti.finiteSumObj f x₀ - fStar) (hε : 0 < ε) (T : ℕ)
    (hK : max (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i)
        (2 * componentLipMax hn L_i * (n : ℝ) * Real.sqrt ρ) *
        (μ / 2)⁻¹ * Real.log ((TauCeti.finiteSumObj f x₀ - fStar) / ε) ≤ (n : ℝ) * (T : ℝ)) :
    TauCeti.finiteSumObj f (igIter g η π x₀ T) - fStar ≤ ε := by
  refine complexity_of_pl hn (Real.one_le_sqrt.2 one_le_two) (by norm_num) hsmooth_i hpl hδ0 hε
    (fun hLmax ↦ mul_pos (by positivity) (Real.sqrt_pos.2 (zero_lt_one.trans_le hsgc.one_le)))
    hη (fun hη0 hη_le ↦ ?_) hK
  simpa only [sq, mul_zero, zero_div, add_zero] using
    finiteSumObj_igIter_sub_le_of_noisyStrongGrowth_of_le_min
      hn hsmooth hsmooth_i hpl hsgc.hasNoisyStrongGrowth π hη0 hη_le x₀ T

/-- **Remark 2 (IG + $\mu$-PL sample complexity under SGC, simplified form).** -/
theorem ig_sample_complexity_of_strongGrowth_simplified
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {L μ fStar ρ ε η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsgc : Optimization.HasStrongGrowth ρ g) (π : Equiv.Perm (Fin n))
    (hη : η = min (1 / (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i))
      (1 / (2 * componentLipMax hn L_i * (n : ℝ) * Real.sqrt ρ)))
    (x₀ : E) (hδ0 : 0 < TauCeti.finiteSumObj f x₀ - fStar) (hε : 0 < ε) (T : ℕ)
    (hK : 2 * componentLipMax hn L_i * (n : ℝ) * Real.sqrt ρ *
        (μ / 2)⁻¹ * Real.log ((TauCeti.finiteSumObj f x₀ - fStar) / ε) ≤ (n : ℝ) * (T : ℝ)) :
    TauCeti.finiteSumObj f (igIter g η π x₀ T) - fStar ≤ ε := by
  rw [← ig_max_eq_right (componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg) hsgc.one_le] at hK
  exact ig_sample_complexity_of_strongGrowth hn hsmooth hsmooth_i hpl hsgc π hη x₀ hδ0 hε T hK

/-- **Remark 2 (IG + $\mu$-PL sample complexity under WGC, max form).** -/
theorem ig_sample_complexity_of_weakGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {L μ fStar α ε η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasWeakGrowth α L fStar f g) (π : Equiv.Perm (Fin n))
    (hη : η = min (1 / (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i))
      (1 / (2 * componentLipMax hn L_i * (n : ℝ) * Real.sqrt (α * L / μ))))
    (x₀ : E) (hδ0 : 0 < TauCeti.finiteSumObj f x₀ - fStar) (hε : 0 < ε) (T : ℕ)
    (hK : max (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i)
        (2 * componentLipMax hn L_i * (n : ℝ) * Real.sqrt (α * L / μ)) *
        (μ / 2)⁻¹ * Real.log ((TauCeti.finiteSumObj f x₀ - fStar) / ε) ≤ (n : ℝ) * (T : ℝ)) :
    TauCeti.finiteSumObj f (igIter g η π x₀ T) - fStar ≤ ε := by
  obtain ⟨hL, hα⟩ := wgc_pos_params hn hsmooth hpl hwgc hδ0
  have hμ := hpl.pos
  refine complexity_of_pl hn (Real.one_le_sqrt.2 one_le_two) (by norm_num) hsmooth_i hpl hδ0 hε
    (fun hLmax ↦ by positivity) hη (fun hη0 hη_le ↦ ?_) hK
  simpa only [sq, mul_zero, zero_div, add_zero] using
    finiteSumObj_igIter_sub_le_of_noisyWeakGrowth_of_le_min
      hn hsmooth hsmooth_i hpl hwgc.hasNoisyWeakGrowth π hη0 hη_le x₀ T

/-- **Remark 2 (IG + $\mu$-PL sample complexity under WGC, simplified form).** -/
theorem ig_sample_complexity_of_weakGrowth_simplified
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {L μ fStar α ε η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasWeakGrowth α L fStar f g) (π : Equiv.Perm (Fin n))
    (hη : η = min (1 / (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i))
      (1 / (2 * componentLipMax hn L_i * (n : ℝ) * Real.sqrt (α * L / μ))))
    (x₀ : E) (hδ0 : 0 < TauCeti.finiteSumObj f x₀ - fStar) (hε : 0 < ε) (T : ℕ)
    (hK : 2 * componentLipMax hn L_i * (n : ℝ) * Real.sqrt (α * L / μ) *
        (μ / 2)⁻¹ * Real.log ((TauCeti.finiteSumObj f x₀ - fStar) / ε) ≤ (n : ℝ) * (T : ℝ)) :
    TauCeti.finiteSumObj f (igIter g η π x₀ T) - fStar ≤ ε := by
  obtain ⟨hL, _⟩ := wgc_pos_params hn hsmooth hpl hwgc hδ0
  have hdiv := div_le_of_isPolyakLojasiewicz_hasWeakGrowth hn hL hpl hwgc ⟨x₀, sub_pos.1 hδ0⟩
  rw [← ig_max_eq_right (componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg)
    ((one_le_div hpl.pos).2 ((div_le_iff₀ hL).1 hdiv))] at hK
  exact ig_sample_complexity_of_weakGrowth hn hsmooth hsmooth_i hpl hwgc π hη x₀ hδ0 hε T hK

/-- **Table 1 (`IG/PL Interp+Invex`):** IG sample complexity under interpolation and invexity. -/
theorem ig_sample_complexity_of_interp_invex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {L μ ε η : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E} {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (hinvex : ∀ i : Fin n, ∀ z : E, g i z = 0 → IsMinOn (f i) Set.univ z)
    (hinterp : Optimization.IsInterpolatingFiniteSum g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ (TauCeti.finiteSumObj f xStar)
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (π : Equiv.Perm (Fin n))
    (hη : η = min (1 / (Real.sqrt 2 * (n : ℝ) * componentLipMax hn L_i))
      (1 / (2 * componentLipMax hn L_i * (n : ℝ) * Real.sqrt (componentLipMax hn L_i / μ))))
    (x₀ : E) (hδ0 : 0 < TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar)
    (hε : 0 < ε) (T : ℕ)
    (hK : 2 * componentLipMax hn L_i * (n : ℝ) * Real.sqrt (componentLipMax hn L_i / μ) *
        (μ / 2)⁻¹ * Real.log ((TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) / ε) ≤
        (n : ℝ) * (T : ℝ)) :
    TauCeti.finiteSumObj f (igIter g η π x₀ T) - TauCeti.finiteSumObj f xStar ≤ ε := by
  have hμ_le := mu_le_lip_of_isPolyakLojasiewicz
    (hasLipschitzGrad_finiteSumObj_componentLipMax hn hsmooth_i) hpl ⟨x₀, sub_pos.1 hδ0⟩
  have hμ : 0 < μ := hpl.pos
  rw [← ig_max_eq_right (hμ.trans_le hμ_le).le ((one_le_div hμ).2 hμ_le)] at hK
  exact complexity_of_pl hn (Real.one_le_sqrt.2 one_le_two) (by norm_num) hsmooth_i hpl hδ0 hε
    (fun hLmax ↦ by positivity) hη (fun hη0 hη_le ↦
      finiteSumObj_igIter_sub_le_of_interp_invex
        hn hsmooth hsmooth_i hmin hinvex hinterp hpl π hη0 hη_le x₀ T) hK

end SampleComplexityBounds

/-! ### Rate Factor Comparisons (Remarks 1 & 2, Section 5) -/

section RateComparisons

/-- **Remark 2 (RR vs. IG under SGC):** RR's rate factor is at most IG's since $\rho \ge 1$. -/
theorem rr_rate_factor_le_ig_sgc {n : ℕ} (hn : 0 < n) {L_max μ ρ : ℝ}
    (hLmax : 0 ≤ L_max) (hμ : 0 < μ) (hρ : 1 ≤ ρ) :
    max ((L_max / μ) * (n : ℝ)) ((L_max / μ) * Real.sqrt (n : ℝ) * Real.sqrt ρ) ≤
      (L_max / μ) * ((n : ℝ) * Real.sqrt ρ) := by
  have hfac : 0 ≤ L_max / μ := div_nonneg hLmax hμ.le
  have hsn : Real.sqrt (n : ℝ) ≤ (n : ℝ) := sqrt_nat_le_self n hn
  have hsρ : 1 ≤ Real.sqrt ρ := Real.one_le_sqrt.2 hρ
  refine max_le (by nlinarith [mul_nonneg hfac (Nat.cast_nonneg (α := ℝ) n)]) ?_
  calc (L_max / μ) * Real.sqrt (n : ℝ) * Real.sqrt ρ
      = (L_max / μ) * (Real.sqrt (n : ℝ) * Real.sqrt ρ) := by ring
    _ ≤ (L_max / μ) * ((n : ℝ) * Real.sqrt ρ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsn (Real.sqrt_nonneg _)) hfac

/-- Specialization of `rr_rate_factor_le_ig_sgc` under `Optimization.HasStrongGrowth ρ g`. -/
theorem rr_rate_factor_le_ig_sgc_of_hasStrongGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {μ ρ : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hμ : 0 < μ) (hsgc : Optimization.HasStrongGrowth ρ g) :
    max ((componentLipMax hn L_i / μ) * (n : ℝ))
        ((componentLipMax hn L_i / μ) * Real.sqrt (n : ℝ) * Real.sqrt ρ) ≤
      (componentLipMax hn L_i / μ) * ((n : ℝ) * Real.sqrt ρ) :=
  rr_rate_factor_le_ig_sgc hn (componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg)
    hμ hsgc.one_le

/-- **Remark 2 (RR vs. IG under WGC):** RR's rate factor is at most IG's ($\mu/L \le \alpha$). -/
theorem rr_rate_factor_le_ig_wgc {n : ℕ} (hn : 0 < n) {L_max L μ α : ℝ}
    (hLmax : 0 ≤ L_max) (hL : 0 < L) (hμ : 0 < μ) (hα : μ / L ≤ α) :
    max ((L_max / μ) * (n : ℝ)) ((L_max / μ) * Real.sqrt (n : ℝ) * Real.sqrt (α * L / μ)) ≤
      (L_max / μ) * ((n : ℝ) * Real.sqrt (α * L / μ)) :=
  rr_rate_factor_le_ig_sgc hn hLmax hμ ((one_le_div hμ).2 ((div_le_iff₀ hL).1 hα))

/-- Specialization of `rr_rate_factor_le_ig_wgc` under `Optimization.HasWeakGrowth`. -/
theorem rr_rate_factor_le_ig_wgc_of_hasWeakGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {α μ L fStar : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E} (hL : 0 < L)
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasWeakGrowth α L fStar f g)
    (hne : ∃ x : E, fStar < TauCeti.finiteSumObj f x) :
    max ((componentLipMax hn L_i / μ) * (n : ℝ))
        ((componentLipMax hn L_i / μ) * Real.sqrt (n : ℝ) * Real.sqrt (α * L / μ)) ≤
      (componentLipMax hn L_i / μ) * ((n : ℝ) * Real.sqrt (α * L / μ)) :=
  rr_rate_factor_le_ig_wgc hn (componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg)
    hL hpl.pos (div_le_of_isPolyakLojasiewicz_hasWeakGrowth hn hL hpl hwgc hne)

/-- **Remark 1 (RR vs. SGD under SGC):** RR beats SGD when $n < \rho L^2 / L_{\max}^2$. -/
theorem rr_rate_factor_lt_sgd_sgc {n : ℕ} {L_max L μ ρ : ℝ}
    (hLmax : 0 < L_max) (hL : 0 < L) (hμ : 0 < μ) (hρ : 0 < ρ)
    (hLLmax : L ≤ L_max) (hlt : (n : ℝ) < ρ * L ^ 2 / L_max ^ 2) :
    max ((L_max / μ) * (n : ℝ)) ((L_max / μ) * Real.sqrt (n : ℝ) * Real.sqrt ρ) <
      ρ * (L / μ) := by
  have h1 : (n : ℝ) * L_max ^ 2 < ρ * L ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hLmax)).1 hlt
  have hsq : L * (L_max * (n : ℝ)) ≤ L_max * (L_max * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hLLmax (mul_nonneg hLmax.le (Nat.cast_nonneg n))
  have hmul : L_max * (n : ℝ) < ρ * L :=
    lt_of_mul_lt_mul_left (by nlinarith : L * (L_max * (n : ℝ)) < L * (ρ * L)) hL.le
  have hleft : (L_max / μ) * (n : ℝ) < ρ * (L / μ) := by
    calc (L_max / μ) * (n : ℝ) = (L_max * (n : ℝ)) / μ := by ring
      _ < (ρ * L) / μ := div_lt_div_of_pos_right hmul hμ
      _ = ρ * (L / μ) := by ring
  exact max_lt hleft (sgc_rate_lt_of_sq (Nat.cast_nonneg n) hL hμ hρ h1)

/-- Specialization of `rr_rate_factor_lt_sgd_sgc` when $L_{\max} = L$ and $n < \rho$. -/
theorem rr_rate_factor_lt_sgd_sgc_of_eq {n : ℕ} {L_max L μ ρ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hρ : 0 < ρ) (hEq : L_max = L) (hlt : (n : ℝ) < ρ) :
    max ((L_max / μ) * (n : ℝ)) ((L_max / μ) * Real.sqrt (n : ℝ) * Real.sqrt ρ) <
      ρ * (L / μ) := by
  rw [hEq]; exact rr_rate_factor_lt_sgd_sgc hL hL hμ hρ le_rfl (by simpa [hL.ne'] using hlt)

/-- Specialization of `rr_rate_factor_lt_sgd_sgc` under `Optimization.HasStrongGrowth ρ g`. -/
theorem rr_rate_factor_lt_sgd_sgc_of_hasStrongGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {μ L fStar ρ : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsgc : Optimization.HasStrongGrowth ρ g)
    (hne : ∃ x : E, fStar < TauCeti.finiteSumObj f x)
    (hLLmax : L ≤ componentLipMax hn L_i)
    (hlt : (n : ℝ) < ρ * L ^ 2 / (componentLipMax hn L_i) ^ 2) :
    max ((componentLipMax hn L_i / μ) * (n : ℝ))
        ((componentLipMax hn L_i / μ) * Real.sqrt (n : ℝ) * Real.sqrt ρ) <
      ρ * (L / μ) := by
  have hL : 0 < L := hpl.pos.trans_le (mu_le_lip_of_isPolyakLojasiewicz hsmooth hpl hne)
  have hLmax : 0 < componentLipMax hn L_i :=
    hpl.pos.trans_le (mu_le_lip_of_isPolyakLojasiewicz
      (hasLipschitzGrad_finiteSumObj_componentLipMax hn hsmooth_i) hpl hne)
  exact rr_rate_factor_lt_sgd_sgc hLmax hL hpl.pos (zero_lt_one.trans_le hsgc.one_le) hLLmax hlt

/-- **Remark 1 (RR vs. SGD under WGC):** RR beats SGD when $n < \alpha L^3 / (\mu L_{\max}^2)$. -/
theorem rr_rate_factor_lt_sgd_wgc {n : ℕ} {L_max L μ α : ℝ}
    (hLmax : 0 < L_max) (hL : 0 < L) (hμ : 0 < μ) (hα : 0 < α)
    (hLLmax : L ≤ L_max) (hlt : (n : ℝ) < α * L ^ 3 / (μ * L_max ^ 2)) :
    max ((L_max / μ) * (n : ℝ)) ((L_max / μ) * Real.sqrt (n : ℝ) * Real.sqrt (α * L / μ)) <
      α * (L ^ 2 / μ ^ 2) := by
  have h1 : (n : ℝ) * (μ * L_max ^ 2) < α * L ^ 3 :=
    (lt_div_iff₀ (mul_pos hμ (sq_pos_of_pos hLmax))).1 hlt
  have hsq : L * (L_max * (n : ℝ) * μ) ≤ L_max * (L_max * (n : ℝ) * μ) :=
    mul_le_mul_of_nonneg_right hLLmax (by positivity)
  have hmul : L_max * (n : ℝ) * μ < α * L ^ 2 :=
    lt_of_mul_lt_mul_left (by nlinarith : L * (L_max * (n : ℝ) * μ) < L * (α * L ^ 2)) hL.le
  have hleft : (L_max / μ) * (n : ℝ) < α * (L ^ 2 / μ ^ 2) := by
    calc (L_max / μ) * (n : ℝ) = (L_max * (n : ℝ) * μ) / μ ^ 2 := by field_simp [hμ.ne']
      _ < (α * L ^ 2) / μ ^ 2 := div_lt_div_of_pos_right hmul (sq_pos_of_pos hμ)
      _ = α * (L ^ 2 / μ ^ 2) := by ring
  exact max_lt hleft (wgc_rate_lt_of_sq (Nat.cast_nonneg n) hL hμ hα h1)

/-- Specialization of `rr_rate_factor_lt_sgd_wgc` when $L_{\max} = L$ and $n < \alpha L / \mu$. -/
theorem rr_rate_factor_lt_sgd_wgc_of_eq {n : ℕ} {L_max L μ α : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hα : 0 < α) (hEq : L_max = L) (hlt : (n : ℝ) < α * L / μ) :
    max ((L_max / μ) * (n : ℝ)) ((L_max / μ) * Real.sqrt (n : ℝ) * Real.sqrt (α * L / μ)) <
      α * (L ^ 2 / μ ^ 2) := by
  rw [hEq]; refine rr_rate_factor_lt_sgd_wgc hL hL hμ hα le_rfl ?_
  rwa [show α * L ^ 3 / (μ * L ^ 2) = α * L / μ by field_simp [hL.ne', hμ.ne']]

/-- Specialization of `rr_rate_factor_lt_sgd_wgc` under `Optimization.HasWeakGrowth`. -/
theorem rr_rate_factor_lt_sgd_wgc_of_hasWeakGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {α μ L fStar : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E} (hL : 0 < L)
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasWeakGrowth α L fStar f g)
    (hne : ∃ x : E, fStar < TauCeti.finiteSumObj f x)
    (hLLmax : L ≤ componentLipMax hn L_i)
    (hlt : (n : ℝ) < α * L ^ 3 / (μ * (componentLipMax hn L_i) ^ 2)) :
    max ((componentLipMax hn L_i / μ) * (n : ℝ))
        ((componentLipMax hn L_i / μ) * Real.sqrt (n : ℝ) * Real.sqrt (α * L / μ)) <
      α * (L ^ 2 / μ ^ 2) := by
  have hLmax : 0 < componentLipMax hn L_i :=
    hpl.pos.trans_le (mu_le_lip_of_isPolyakLojasiewicz
      (hasLipschitzGrad_finiteSumObj_componentLipMax hn hsmooth_i) hpl hne)
  have hα : 0 < α := (div_pos hpl.pos hL).trans_le
    (div_le_of_isPolyakLojasiewicz_hasWeakGrowth hn hL hpl hwgc hne)
  exact rr_rate_factor_lt_sgd_wgc hLmax hL hpl.pos hα hLLmax hlt

/-- **Section 4 & Conclusion (IG vs. SGD under SGC, `main.tex:406, 621`):** IG beats SGD when
$n^2 < \rho L^2 / L_{\max}^2$. -/
theorem ig_rate_factor_lt_sgd_sgc {n : ℕ} {L_max L μ ρ : ℝ}
    (hLmax : 0 < L_max) (hL : 0 < L) (hμ : 0 < μ) (hρ : 0 < ρ)
    (hlt : (n : ℝ) ^ 2 < ρ * L ^ 2 / L_max ^ 2) :
    (L_max / μ) * ((n : ℝ) * Real.sqrt ρ) < ρ * (L / μ) := by
  have h1 : (n : ℝ) ^ 2 * L_max ^ 2 < ρ * L ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hLmax)).1 hlt
  simpa only [Real.sqrt_sq (Nat.cast_nonneg n), mul_assoc] using
    sgc_rate_lt_of_sq (sq_nonneg (n : ℝ)) hL hμ hρ h1

/-- Specialization of `ig_rate_factor_lt_sgd_sgc` under `Optimization.HasStrongGrowth ρ g`. -/
theorem ig_rate_factor_lt_sgd_sgc_of_hasStrongGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {μ L fStar ρ : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsgc : Optimization.HasStrongGrowth ρ g)
    (hne : ∃ x : E, fStar < TauCeti.finiteSumObj f x)
    (hlt : (n : ℝ) ^ 2 < ρ * L ^ 2 / (componentLipMax hn L_i) ^ 2) :
    (componentLipMax hn L_i / μ) * ((n : ℝ) * Real.sqrt ρ) < ρ * (L / μ) := by
  have hL : 0 < L := hpl.pos.trans_le (mu_le_lip_of_isPolyakLojasiewicz hsmooth hpl hne)
  have hLmax : 0 < componentLipMax hn L_i :=
    hpl.pos.trans_le (mu_le_lip_of_isPolyakLojasiewicz
      (hasLipschitzGrad_finiteSumObj_componentLipMax hn hsmooth_i) hpl hne)
  exact ig_rate_factor_lt_sgd_sgc hLmax hL hpl.pos (zero_lt_one.trans_le hsgc.one_le) hlt

/-- **Section 4 & Conclusion (IG vs. SGD under WGC, `main.tex:406, 621`):** IG beats SGD when
$n^2 < \alpha L^3 / (\mu L_{\max}^2)$. -/
theorem ig_rate_factor_lt_sgd_wgc {n : ℕ} {L_max L μ α : ℝ}
    (hLmax : 0 < L_max) (hL : 0 < L) (hμ : 0 < μ) (hα : 0 < α)
    (hlt : (n : ℝ) ^ 2 < α * L ^ 3 / (μ * L_max ^ 2)) :
    (L_max / μ) * ((n : ℝ) * Real.sqrt (α * L / μ)) < α * (L ^ 2 / μ ^ 2) := by
  have h1 : (n : ℝ) ^ 2 * (μ * L_max ^ 2) < α * L ^ 3 :=
    (lt_div_iff₀ (mul_pos hμ (sq_pos_of_pos hLmax))).1 hlt
  simpa only [Real.sqrt_sq (Nat.cast_nonneg n), mul_assoc] using
    wgc_rate_lt_of_sq (sq_nonneg (n : ℝ)) hL hμ hα h1

/-- Specialization of `ig_rate_factor_lt_sgd_wgc` under `Optimization.HasWeakGrowth`. -/
theorem ig_rate_factor_lt_sgd_wgc_of_hasWeakGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {α μ L fStar : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E} (hL : 0 < L)
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasWeakGrowth α L fStar f g)
    (hne : ∃ x : E, fStar < TauCeti.finiteSumObj f x)
    (hlt : (n : ℝ) ^ 2 < α * L ^ 3 / (μ * (componentLipMax hn L_i) ^ 2)) :
    (componentLipMax hn L_i / μ) * ((n : ℝ) * Real.sqrt (α * L / μ)) < α * (L ^ 2 / μ ^ 2) := by
  have hLmax : 0 < componentLipMax hn L_i :=
    hpl.pos.trans_le (mu_le_lip_of_isPolyakLojasiewicz
      (hasLipschitzGrad_finiteSumObj_componentLipMax hn hsmooth_i) hpl hne)
  have hα : 0 < α := (div_pos hpl.pos hL).trans_le
    (div_le_of_isPolyakLojasiewicz_hasWeakGrowth hn hL hpl hwgc hne)
  exact ig_rate_factor_lt_sgd_wgc hLmax hL hpl.pos hα hlt

end RateComparisons

/-! ### Appendix E Literature Comparisons -/

section AppendixEComparisons

/-- **Appendix E (Nguyen et al., Interp):** applies Lemma 5
(`recurrence_sample_complexity_of_eq_min`) to any recurrence (38) satisfying the step-size
conditions cited from Nguyen et al. [32, Theorem 1] in Appendix E,
yielding $\tilde{\mathcal{O}}((L_{\max}/\mu)^2 n)$. -/
theorem nguyen_et_al_interp_complexity
    {δ_T δ_0 ε η μ L_max : ℝ} {n T : ℕ}
    (hδ_T : δ_T ≤ (1 - η * μ * (n : ℝ)) ^ T * δ_0) (hη : 0 < η) (hμ : 0 < μ)
    (hLmax : 0 < L_max) (hμ_le : μ ≤ L_max) (hn : 0 < n) (hstep : η * μ * (n : ℝ) ≤ 1)
    (hη_eq : η = min (1 / (2 * L_max * (n : ℝ))) (Real.sqrt (3 / 8) * (μ / (L_max ^ 2 * (n : ℝ)))))
    (hδ0 : 0 < δ_0) (hε : 0 < ε)
    (hK : 2 * (L_max / μ) ^ 2 * (n : ℝ) * Real.log (δ_0 / ε) ≤ (n : ℝ) * (T : ℝ)) : δ_T ≤ ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  set η_1 : ℝ := 2 * L_max * (n : ℝ)
  set η_2 : ℝ := Real.sqrt (8 / 3) * (L_max ^ 2 * (n : ℝ) / μ)
  have hη1 : 0 < η_1 := by positivity
  have hη2 : 0 < η_2 := by positivity
  have hη_min : η = min η_1⁻¹ η_2⁻¹ := by
    have hinv : (Real.sqrt (8 / 3))⁻¹ = Real.sqrt (3 / 8) := by rw [← Real.sqrt_inv, inv_div]
    rw [hη_eq]; congr 1
    · rw [one_div]
    · simp only [η_2, mul_inv_rev, inv_div, hinv]; ring
  have h1_le : 1 ≤ L_max / μ := (one_le_div hμ).2 hμ_le
  have hs83 : Real.sqrt (8 / 3) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hη1_bd : η_1 * μ⁻¹ ≤ 2 * (L_max / μ) ^ 2 * (n : ℝ) := by
    have hmul : L_max / μ ≤ (L_max / μ) ^ 2 := by nlinarith [h1_le]
    have heq : η_1 * μ⁻¹ = 2 * (L_max / μ) * (n : ℝ) := by dsimp [η_1]; ring
    rw [heq]; nlinarith [hn_pos.le]
  have hη2_bd : η_2 * μ⁻¹ ≤ 2 * (L_max / μ) ^ 2 * (n : ℝ) := by
    have heq : η_2 * μ⁻¹ = Real.sqrt (8 / 3) * (L_max / μ) ^ 2 * (n : ℝ) := by
      dsimp [η_2]; field_simp [hμ.ne']
    rw [heq]; nlinarith [mul_nonneg (sq_nonneg (L_max / μ)) hn_pos.le]
  have hK' : max η_1 η_2 * μ⁻¹ * Real.log (δ_0 / ε) ≤ (n : ℝ) * (T : ℝ) := by
    rw [max_mul_nonneg_eq (inv_nonneg.2 hμ.le)]
    rcases le_or_gt (Real.log (δ_0 / ε)) 0 with hr | hr
    · exact (mul_nonpos_of_nonneg_of_nonpos
        (le_trans (by positivity) (le_max_left _ _)) hr).trans (by positivity)
    · exact (mul_le_mul_of_nonneg_right (max_le hη1_bd hη2_bd) hr.le).trans hK
  exact recurrence_sample_complexity_of_eq_min hδ_T hη hμ hn hstep hη1 hη2 hη_min hδ0 hε hK'

/-- **Appendix E (Nguyen et al. under SGC):** applies Lemma 5
(`recurrence_sample_complexity_of_eq_min`) to any recurrence (38) satisfying the step-size
conditions cited from Nguyen et al. [32, Theorem 1] in Appendix E,
yielding $\tilde{\mathcal{O}}(\max\{\frac{L_{\max}}{\mu}n,\,
  \frac{L_{\max}}{\mu^2}\sqrt{n}\sqrt{n+\rho-1}\})$. -/
theorem nguyen_et_al_sgc_complexity
    {δ_T δ_0 ε η μ L_max ρ : ℝ} {n T : ℕ}
    (hδ_T : δ_T ≤ (1 - η * μ * (n : ℝ)) ^ T * δ_0) (hη : 0 < η) (hμ : 0 < μ)
    (hLmax : 0 < L_max) (hρ : 1 ≤ ρ) (hn : 0 < n) (hstep : η * μ * (n : ℝ) ≤ 1)
    (hη_eq : η = min (1 / (Real.sqrt 3 * L_max * (n : ℝ)))
      (μ / (2 * L_max * Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + ρ - 1))))
    (hδ0 : 0 < δ_0) (hε : 0 < ε)
    (hK : max (Real.sqrt 3 * (L_max / μ) * (n : ℝ))
        (2 * (L_max / μ ^ 2) * Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + ρ - 1)) *
        Real.log (δ_0 / ε) ≤ (n : ℝ) * (T : ℝ)) : δ_T ≤ ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hnr_pos : 0 < (n : ℝ) + ρ - 1 := by linarith
  set η_1 : ℝ := Real.sqrt 3 * L_max * (n : ℝ)
  set η_2 : ℝ := 2 * L_max * Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + ρ - 1) / μ
  have hη1 : 0 < η_1 := by positivity
  have hη2 : 0 < η_2 := by dsimp [η_2]; positivity
  have hη_min : η = min η_1⁻¹ η_2⁻¹ := by
    rw [hη_eq]; congr 1; exacts [one_div _, by simp only [η_2, inv_div]]
  have h1 : η_1 * μ⁻¹ = Real.sqrt 3 * (L_max / μ) * (n : ℝ) := by dsimp [η_1]; ring
  have h2 : η_2 * μ⁻¹ = 2 * (L_max / μ ^ 2) * Real.sqrt (n : ℝ) *
      Real.sqrt ((n : ℝ) + ρ - 1) := by dsimp [η_2]; field_simp [hμ.ne']
  rw [← h1, ← h2, ← max_mul_nonneg_eq (inv_nonneg.2 hμ.le)] at hK
  exact recurrence_sample_complexity_of_eq_min hδ_T hη hμ hn hstep hη1 hη2 hη_min hδ0 hε hK

/-- **Appendix E (RR Interp+Invex vs. Nguyen et al.):** compares rate factors. -/
theorem rr_interp_invex_rate_factor_le_nguyen {n : ℕ} (hn : 0 < n) {L_max μ : ℝ}
    (hμ : 0 < μ) (hμ_le : μ ≤ L_max) :
    max ((L_max / μ) * (n : ℝ)) ((L_max / μ) ^ ((3 : ℝ) / 2) * Real.sqrt (n : ℝ)) ≤
      (L_max / μ) ^ 2 * (n : ℝ) := by
  have hk : 1 ≤ L_max / μ := (one_le_div hμ).2 hμ_le
  have hsq : L_max / μ ≤ (L_max / μ) ^ 2 := by nlinarith
  have hpow : (L_max / μ) ^ ((3 : ℝ) / 2) ≤ (L_max / μ) ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hk (by norm_num)).trans_eq (Real.rpow_two _)
  exact max_le (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg n))
    (mul_le_mul hpow (sqrt_nat_le_self n hn) (Real.sqrt_nonneg _) (by positivity))

/-- Specialization of `rr_interp_invex_rate_factor_le_nguyen` under $\mu$-PL and component
smoothness. -/
theorem rr_interp_invex_rate_factor_le_nguyen_of_isPolyakLojasiewicz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {μ fStar : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hne : ∃ x : E, fStar < TauCeti.finiteSumObj f x) :
    max ((componentLipMax hn L_i / μ) * (n : ℝ))
        ((componentLipMax hn L_i / μ) ^ ((3 : ℝ) / 2) * Real.sqrt (n : ℝ)) ≤
      (componentLipMax hn L_i / μ) ^ 2 * (n : ℝ) :=
  rr_interp_invex_rate_factor_le_nguyen hn hpl.pos
    (mu_le_lip_of_isPolyakLojasiewicz
      (hasLipschitzGrad_finiteSumObj_componentLipMax hn hsmooth_i) hpl hne)

/-- **Appendix E (Exact threshold for RR SGC vs. Nguyen et al., `main.tex:420`):** the RR SGC
rate factor is at most the modified Nguyen et al. factor if and only if $\rho \le n$ or
$\mu^2 \rho \le n + \rho - 1$. -/
theorem rr_sgc_rate_factor_le_nguyen_iff {n : ℕ} (hn : 0 < n) {L_max μ ρ : ℝ}
    (hρ : 1 ≤ ρ) (hLmax : 0 < L_max) (hμ : 0 < μ) :
    max ((L_max / μ) * (n : ℝ)) ((L_max / μ) * Real.sqrt (n : ℝ) * Real.sqrt ρ) ≤
      max ((L_max / μ) * (n : ℝ))
        ((L_max / μ ^ 2) * Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + ρ - 1)) ↔
      ρ ≤ (n : ℝ) ∨ μ ^ 2 * ρ ≤ (n : ℝ) + ρ - 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hfac_pos : 0 < (L_max / μ) * Real.sqrt (n : ℝ) := by positivity
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hnr_pos : 0 < (n : ℝ) + ρ - 1 := by linarith [(Nat.one_le_cast (α := ℝ)).2 hn]
  have hmax :
      (max ((L_max / μ) * (n : ℝ)) ((L_max / μ) * Real.sqrt (n : ℝ) * Real.sqrt ρ) ≤
        max ((L_max / μ) * (n : ℝ))
          ((L_max / μ ^ 2) * Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + ρ - 1))) ↔
      ((L_max / μ) * Real.sqrt (n : ℝ) * Real.sqrt ρ ≤ (L_max / μ) * (n : ℝ) ∨
        (L_max / μ) * Real.sqrt (n : ℝ) * Real.sqrt ρ ≤
          (L_max / μ ^ 2) * Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + ρ - 1)) := by
    rw [max_le_iff, and_iff_right (le_max_left _ _), le_max_iff]
  rw [hmax]
  refine or_congr ?_ ?_
  · have hn_eq : (L_max / μ) * (n : ℝ) = (L_max / μ) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
    rw [hn_eq, mul_le_mul_iff_right₀ hfac_pos]
    exact Real.sqrt_le_sqrt_iff hn_pos.le
  · have h1 :
        (L_max / μ) * Real.sqrt (n : ℝ) * Real.sqrt ρ =
          ((L_max / μ ^ 2) * Real.sqrt (n : ℝ)) * (μ * Real.sqrt ρ) := by
      calc (L_max / μ) * Real.sqrt (n : ℝ) * Real.sqrt ρ
          = (L_max * (μ⁻¹ * μ) / μ) * Real.sqrt (n : ℝ) * Real.sqrt ρ := by
              rw [inv_mul_cancel₀ hμ.ne', mul_one]
        _ = ((L_max / μ ^ 2) * Real.sqrt (n : ℝ)) * (μ * Real.sqrt ρ) := by ring
    have h2 :
        (L_max / μ ^ 2) * Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + ρ - 1) =
          ((L_max / μ ^ 2) * Real.sqrt (n : ℝ)) * Real.sqrt ((n : ℝ) + ρ - 1) := by
      ring
    rw [h1, h2, mul_le_mul_iff_right₀ (by positivity)]
    have hsq_iff :
        μ * Real.sqrt ρ ≤ Real.sqrt ((n : ℝ) + ρ - 1) ↔
          (μ * Real.sqrt ρ) ^ 2 ≤ (Real.sqrt ((n : ℝ) + ρ - 1)) ^ 2 :=
      (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).symm
    rw [hsq_iff, mul_pow, Real.sq_sqrt hρ_pos.le, Real.sq_sqrt hnr_pos.le]

/-- **Appendix E (RR SGC vs. Nguyen et al., Case 1 sharpness repair for `main.tex:420`):** for
$0 < \mu \le 1$, RR's SGC rate factor is at most the modified Nguyen et al. factor. -/
theorem rr_sgc_rate_factor_le_nguyen {n : ℕ} (hn : 0 < n) {L_max μ ρ : ℝ}
    (hρ : 1 ≤ ρ) (hLmax : 0 < L_max) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    max ((L_max / μ) * (n : ℝ)) ((L_max / μ) * Real.sqrt (n : ℝ) * Real.sqrt ρ) ≤
      max ((L_max / μ) * (n : ℝ))
        ((L_max / μ ^ 2) * Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + ρ - 1)) := by
  refine (rr_sgc_rate_factor_le_nguyen_iff hn hρ hLmax hμ).2 (Or.inr ?_)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hμ2 : μ ^ 2 ≤ 1 := by nlinarith
  nlinarith [zero_le_one.trans hρ]

/-- Specialization of `rr_sgc_rate_factor_le_nguyen` under `Optimization.HasStrongGrowth` and
$\mu \le 1$. -/
theorem rr_sgc_rate_factor_le_nguyen_of_hasStrongGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {μ fStar ρ : ℝ} {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsgc : Optimization.HasStrongGrowth ρ g)
    (hne : ∃ x : E, fStar < TauCeti.finiteSumObj f x) (hμ1 : μ ≤ 1) :
    max ((componentLipMax hn L_i / μ) * (n : ℝ))
        ((componentLipMax hn L_i / μ) * Real.sqrt (n : ℝ) * Real.sqrt ρ) ≤
      max ((componentLipMax hn L_i / μ) * (n : ℝ))
        ((componentLipMax hn L_i / μ ^ 2) * Real.sqrt (n : ℝ) *
          Real.sqrt ((n : ℝ) + ρ - 1)) := by
  have hLmax : 0 < componentLipMax hn L_i :=
    hpl.pos.trans_le (mu_le_lip_of_isPolyakLojasiewicz
      (hasLipschitzGrad_finiteSumObj_componentLipMax hn hsmooth_i) hpl hne)
  exact rr_sgc_rate_factor_le_nguyen hn hsgc.one_le hLmax hpl.pos hμ1

private lemma hasLipschitzGrad_two_mul_inner_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) {L : ℝ} (hL : 4 * ‖v‖ ^ 2 ≤ L) :
    TauCeti.HasLipschitzGrad L (fun x : E ↦ 2 * ⟪v, x⟫ ^ 2)
      (fun x : E ↦ (4 * ⟪v, x⟫) • v) := by
  refine ⟨(by positivity : 0 ≤ 4 * ‖v‖ ^ 2).trans hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hlin : HasFDerivAt (fun z : E ↦ ⟪v, z⟫) (innerSL ℝ v) x :=
      (innerSL ℝ v).hasFDerivAt
    have hpow : HasFDerivAt (fun z : E ↦ 2 * ⟪v, z⟫ ^ 2)
        ((2 : ℝ) • (⟪v, x⟫ • innerSL ℝ v + ⟪v, x⟫ • innerSL ℝ v)) x :=
      ((hlin.mul hlin).const_mul 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp only [Pi.mul_apply]; ring)
    refine hpow.congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
    ring
  · have hsub : (4 * ⟪v, x⟫) • v - (4 * ⟪v, y⟫) • v = (4 * ⟪v, x - y⟫) • v := by
      rw [← sub_smul, inner_sub_right, mul_sub]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
    calc 4 * |⟪v, x - y⟫| * ‖v‖
        ≤ 4 * (‖v‖ * ‖x - y‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v (x - y)) (by norm_num))
            (norm_nonneg v)
      _ = (4 * ‖v‖ ^ 2) * ‖x - y‖ := by ring
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg (x - y))

/-- **Appendix E (Case 1 counterexample to `main.tex:420` when $\mu > 1$):** on
`EuclideanSpace ℝ (Fin 2)`, the 2-component quadratic finite sum with $v_0 = (1, 2)$,
$v_1 = (1, -2)$, $f_i(x) = 2 \langle v_i, x \rangle^2$, $L_i = (20, 20)$, $L_{\max} = 20$,
$L = 16$, $\mu = 4$, $f^\star = 0$, and $\rho = 5$ satisfies all standing Assumptions 1–4 and
$L \le L_{\max}$, yet the modified Nguyen et al. SGC rate factor $10$ is strictly smaller than
the RR SGC rate factor $5\sqrt{10}$. -/
theorem exists_counterexample_rr_sgc_rate_factor_gt_nguyen :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (L_i : Fin 2 → ℝ) (L μ fStar ρ : ℝ),
      0 < L ∧ 0 < μ ∧ L ≤ componentLipMax (by norm_num : 0 < 2) L_i ∧
      TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i)) ∧
      IsMinOn (TauCeti.finiteSumObj f) Set.univ (0 : EuclideanSpace ℝ (Fin 2)) ∧
      TauCeti.finiteSumObj f 0 = fStar ∧
      (∀ i : Fin 2, ∀ z : EuclideanSpace ℝ (Fin 2),
        g i z = 0 → IsMinOn (f i) Set.univ z) ∧
      TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) ∧
      Optimization.IsInterpolatingFiniteSum g ∧
      Optimization.HasStrongGrowth ρ g ∧
      (∃ x : EuclideanSpace ℝ (Fin 2), fStar < TauCeti.finiteSumObj f x) ∧
      max ((componentLipMax (by norm_num : 0 < 2) L_i / μ) * (2 : ℝ))
          ((componentLipMax (by norm_num : 0 < 2) L_i / μ ^ 2) * Real.sqrt (2 : ℝ) *
            Real.sqrt ((2 : ℝ) + ρ - 1)) <
        max ((componentLipMax (by norm_num : 0 < 2) L_i / μ) * (2 : ℝ))
          ((componentLipMax (by norm_num : 0 < 2) L_i / μ) * Real.sqrt (2 : ℝ) *
            Real.sqrt ρ) := by
  let v0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2]
  let v1 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -2]
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i x ↦ if i = 0 then 2 * ⟪v0, x⟫ ^ 2 else 2 * ⟪v1, x⟫ ^ 2
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i x ↦ if i = 0 then (4 * ⟪v0, x⟫) • v0 else (4 * ⟪v1, x⟫) • v1
  let L_i : Fin 2 → ℝ := ![20, 20]
  have hv0_inner : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪v0, x⟫ = x 0 + 2 * x 1 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [v0, star_trivial]
    change x.ofLp 0 * 1 + x.ofLp 1 * 2 = x.ofLp 0 + 2 * x.ofLp 1
    ring
  have hv1_inner : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪v1, x⟫ = x 0 - 2 * x 1 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [v1, star_trivial]
    change x.ofLp 0 * 1 + x.ofLp 1 * (-2) = x.ofLp 0 - 2 * x.ofLp 1
    ring
  have hv0_sq : ‖v0‖ ^ 2 = 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [v0, Real.norm_eq_abs, sq_abs]
    norm_num
  have hv1_sq : ‖v1‖ ^ 2 = 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [v1, Real.norm_eq_abs, sq_abs]
    norm_num
  have hsmooth_i : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i) := fun i ↦ by
    fin_cases i
    · exact hasLipschitzGrad_two_mul_inner_sq v0 (by simp [L_i, hv0_sq]; norm_num)
    · exact hasLipschitzGrad_two_mul_inner_sq v1 (by simp [L_i, hv1_sq]; norm_num)
  have hf_obj : ∀ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.finiteSumObj f x = 2 * x 0 ^ 2 + 8 * x 1 ^ 2 := fun x ↦ by
    simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte,
      Fin.reduceEq]
    rw [hv0_inner, hv1_inner]
    ring
  have hgrad0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      (TauCeti.finiteSumGrad g x) 0 = 4 * x 0 := fun x ↦ by
    simp only [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, g, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    rw [hv0_inner, hv1_inner]
    simp only [v0, v1]
    change (2 : ℝ)⁻¹ * (4 * (x.ofLp 0 + 2 * x.ofLp 1) * 1 +
      4 * (x.ofLp 0 - 2 * x.ofLp 1) * 1) = 4 * x.ofLp 0
    ring
  have hgrad1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      (TauCeti.finiteSumGrad g x) 1 = 16 * x 1 := fun x ↦ by
    simp only [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, g, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    rw [hv0_inner, hv1_inner]
    simp only [v0, v1]
    change (2 : ℝ)⁻¹ * (4 * (x.ofLp 0 + 2 * x.ofLp 1) * 2 +
      4 * (x.ofLp 0 - 2 * x.ofLp 1) * (-2)) = 16 * x.ofLp 1
    ring
  have hgrad_sq : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖TauCeti.finiteSumGrad g x‖ ^ 2 = 16 * x 0 ^ 2 + 256 * x 1 ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (TauCeti.finiteSumGrad g x) 0 ^ 2 + (TauCeti.finiteSumGrad g x) 1 ^ 2 =
      16 * x 0 ^ 2 + 256 * x 1 ^ 2
    rw [hgrad0, hgrad1]
    ring
  have hsmooth : TauCeti.HasLipschitzGrad 16 (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g)
    := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hsum : HasFDerivAt (TauCeti.finiteSumObj f)
          ((2 : ℝ)⁻¹ • (innerSL ℝ (g 0 x) + innerSL ℝ (g 1 x))) x := by
        have h01 := ((hsmooth_i 0).hasFDerivAt x).add ((hsmooth_i 1).hasFDerivAt x)
        refine (h01.const_mul (2 : ℝ)⁻¹).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ ?_)
        simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, Pi.add_apply]
        ring
      refine hsum.congr_fderiv ?_
      ext w
      simp only [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, smul_apply, add_apply,
        smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, inner_add_left, Nat.cast_ofNat]
    · have hsq : ‖TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g y‖ ^ 2 ≤
          (16 * ‖x - y‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        change ((TauCeti.finiteSumGrad g x) 0 - (TauCeti.finiteSumGrad g y) 0) ^ 2 +
            ((TauCeti.finiteSumGrad g x) 1 - (TauCeti.finiteSumGrad g y) 1) ^ 2 ≤
          (16 * ‖x - y‖) ^ 2
        rw [hgrad0, hgrad0, hgrad1, hgrad1, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        change (4 * x 0 - 4 * y 0) ^ 2 + (16 * x 1 - 16 * y 1) ^ 2 ≤
          16 ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)
        nlinarith [sq_nonneg (x 0 - y 0)]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ (0 : EuclideanSpace ℝ (Fin 2)) :=
    fun x _ ↦ by
      change TauCeti.finiteSumObj f 0 ≤ TauCeti.finiteSumObj f x
      rw [hf_obj, hf_obj]
      simp only [PiLp.zero_apply]
      norm_num
      positivity
  have hf0 : TauCeti.finiteSumObj f 0 = 0 := by
    rw [hf_obj]
    simp only [PiLp.zero_apply]
    norm_num
  have hinvex : ∀ i : Fin 2, ∀ z : EuclideanSpace ℝ (Fin 2),
      g i z = 0 → IsMinOn (f i) Set.univ z := fun i z hz ↦ by
    fin_cases i
    · have hv0_ne : v0 ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero, zero_pow two_ne_zero] at hv0_sq
        norm_num at hv0_sq
      have hinner0 : ⟪v0, z⟫ = 0 := by
        have hsmul : 4 * ⟪v0, z⟫ = 0 :=
          (smul_eq_zero.1 (by simpa [g] using hz)).resolve_right hv0_ne
        linarith
      intro x _
      change f 0 z ≤ f 0 x
      simp only [f, Fin.isValue, ↓reduceIte, hinner0, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero]
      positivity
    · have hv1_ne : v1 ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero, zero_pow two_ne_zero] at hv1_sq
        norm_num at hv1_sq
      have hinner0 : ⟪v1, z⟫ = 0 := by
        have hsmul : 4 * ⟪v1, z⟫ = 0 :=
          (smul_eq_zero.1 (by simpa [g] using hz)).resolve_right hv1_ne
        linarith
      intro x _
      change f 1 z ≤ f 1 x
      simp only [f, Fin.isValue, Fin.reduceEq, ↓reduceIte, hinner0, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
  have hpl : TauCeti.IsPolyakLojasiewicz 4 0 (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) :=
    ⟨by norm_num, fun x ↦ ⟨by rw [hf_obj]; positivity, by
      rw [hf_obj, hgrad_sq]
      nlinarith [sq_nonneg (x 1)]⟩⟩
  have hsgc : Optimization.HasStrongGrowth 5 g := by
    refine ⟨by norm_num, fun x ↦ ?_⟩
    have hg0 : ‖g 0 x‖ ^ 2 = 80 * (x 0 + 2 * x 1) ^ 2 := by
      simp only [g, Fin.isValue, ↓reduceIte, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hv0_inner, hv0_sq]
      ring
    have hg1 : ‖g 1 x‖ ^ 2 = 80 * (x 0 - 2 * x 1) ^ 2 := by
      simp only [g, Fin.isValue, Fin.reduceEq, ↓reduceIte, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      rw [hv1_inner, hv1_sq]
      ring
    rw [Fin.sum_univ_two, hg0, hg1, hgrad_sq]
    nlinarith [sq_nonneg (x 1)]
  have hLmax : componentLipMax (by norm_num : 0 < 2) L_i = 20 := by
    refine le_antisymm (componentLipMax_le (by norm_num) fun i ↦ ?_)
      (by simpa [L_i] using le_componentLipMax (by norm_num : 0 < 2) L_i 0)
    fin_cases i <;> norm_num [L_i]
  refine ⟨f, g, L_i, 16, 4, 0, 5, by norm_num, by norm_num, by rw [hLmax]; norm_num,
    hsmooth, hsmooth_i, hmin, hf0, hinvex, hpl, hsgc.isInterpolatingFiniteSum (by norm_num),
    hsgc, ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0], ?_⟩, ?_⟩
  · rw [hf_obj]
    change 0 < 2 * (1 : ℝ) ^ 2 + 8 * (0 : ℝ) ^ 2
    norm_num
  · rw [hLmax]
    set rhs : ℝ := (20 / 4 : ℝ) * Real.sqrt (2 : ℝ) * Real.sqrt 5
    have hrhs_sq : rhs ^ 2 = 250 := by
      dsimp [rhs]
      rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num)]
      norm_num
    have h1 : (20 / 4 : ℝ) * (2 : ℝ) < rhs :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [hrhs_sq]; norm_num)
    have h2 : (20 / 4 ^ 2 : ℝ) * Real.sqrt (2 : ℝ) * Real.sqrt ((2 : ℝ) + 5 - 1) < rhs := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num), hrhs_sq]
      norm_num
    exact (max_lt h1 h2).trans_le (le_max_right _ _)

end AppendixEComparisons

/-! ### Joint Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Joint non-vacuity witness:** concrete witness on `Fin 2 → ℝ` ($f_0(x) = 2x^2$, $f_1(x) = 0$,
$L_i = (4, 0)$, $L = 2$, $\mu = 2$, $f^\star = 0$, $\rho = 2$, $\alpha = 2$, $\sigma = 0$,
$\eta = 1/32$, $x_0 =
  1$) satisfying all standing, growth, step-size, and suboptimality conditions. -/
theorem exists_nontrivial_rr_ig_sgd_witness :
    ∃ (f : Fin 2 → ℝ → ℝ) (g : Fin 2 → ℝ → ℝ) (L_i : Fin 2 → ℝ) (L μ fStar ρ α σ η x₀ : ℝ),
      0 < L ∧ 0 < μ ∧ 0 < η ∧
      TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i)) ∧
      IsMinOn (TauCeti.finiteSumObj f) Set.univ (0 : ℝ) ∧ TauCeti.finiteSumObj f 0 = fStar ∧
      (∀ i : Fin 2, ∀ z : ℝ, g i z = 0 → IsMinOn (f i) Set.univ z) ∧
      TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) ∧
      Optimization.IsInterpolatingFiniteSum g ∧ Optimization.HasStrongGrowth ρ g ∧
      Optimization.HasWeakGrowth α L fStar f g ∧ Optimization.HasNoisyStrongGrowth ρ σ g ∧
      Optimization.HasNoisyWeakGrowth α L fStar σ f g ∧
      η ≤ min (1 / (2 * (2 : ℝ) * componentLipMax (by norm_num : 0 < 2) L_i))
        (1 / (2 * Real.sqrt 2 * componentLipMax (by norm_num : 0 < 2) L_i *
          Real.sqrt ((2 : ℝ) * ρ))) ∧
      η ≤ min (1 / (2 * (2 : ℝ) * componentLipMax (by norm_num : 0 < 2) L_i))
        (1 / (2 * Real.sqrt 2 * componentLipMax (by norm_num : 0 < 2) L_i *
          Real.sqrt (2 : ℝ) * Real.sqrt (α * L / μ))) ∧
      η ≤ min (1 / (Real.sqrt 2 * (2 : ℝ) * componentLipMax (by norm_num : 0 < 2) L_i))
        (1 / (2 * componentLipMax (by norm_num : 0 < 2) L_i * (2 : ℝ) * Real.sqrt ρ)) ∧
      η ≤ min (1 / (Real.sqrt 2 * (2 : ℝ) * componentLipMax (by norm_num : 0 < 2) L_i))
        (1 / (2 * componentLipMax (by norm_num : 0 < 2) L_i * (2 : ℝ) * Real.sqrt (α * L / μ))) ∧
      fStar < TauCeti.finiteSumObj f x₀ := by
  let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then 2 * x ^ 2 else 0
  let g : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then 4 * x else 0
  let L_i : Fin 2 → ℝ := ![4, 0]
  have hf_obj : ∀ x : ℝ, TauCeti.finiteSumObj f x = x ^ 2 := fun x ↦ by
    simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, f]; norm_num; ring
  have hg_grad : ∀ x : ℝ, TauCeti.finiteSumGrad g x = 2 * x := fun x ↦ by
    simp only [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, g, smul_eq_mul]; norm_num; ring
  have hsq : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := fun x ↦ by
    simpa [two_mul] using ((hasDerivAt_id x).mul (hasDerivAt_id x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [sq])
  have hsmooth : TauCeti.HasLipschitzGrad 2 (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) :=
    ⟨by norm_num, fun x ↦ by
      have hd := ((hsq x).congr_of_eventuallyEq (Filter.Eventually.of_forall hf_obj)).hasFDerivAt
      refine hd.congr_fderiv ?_; apply ContinuousLinearMap.ext; intro v; simp [hg_grad],
      fun x y ↦ by rw [hg_grad, hg_grad, Real.norm_eq_abs, Real.norm_eq_abs,
        show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_nonneg (by norm_num)]⟩
  have hsmooth_i : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i) := fun i ↦ by
    fin_cases i
    · refine ⟨by norm_num [L_i], fun x ↦ ?_, fun x y ↦ ?_⟩
      · have h0 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x := by
          convert (hsq x).const_mul 2 using 1; ring
        refine (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
          simp [f])).hasFDerivAt.congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro v; simp [g]
      · change |(4 * x) - (4 * y)| ≤ 4 * |x - y|
        rw [show 4 * x - 4 * y = 4 * (x - y) by ring, abs_mul, abs_of_nonneg (by norm_num)]
    · refine ⟨by norm_num [L_i], fun x ↦ ?_, fun x y ↦ by simp [g, L_i]⟩
      refine ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp [f])).hasFDerivAt.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp [g]
  have hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ (0 : ℝ) := fun x _ ↦ by
    change TauCeti.finiteSumObj f 0 ≤ TauCeti.finiteSumObj f x
    rw [hf_obj, hf_obj]; norm_num; positivity
  have hf0 : TauCeti.finiteSumObj f 0 = 0 := by rw [hf_obj]; norm_num
  have hinvex : ∀ i : Fin 2, ∀ z : ℝ, g i z = 0 → IsMinOn (f i) Set.univ z := fun i z hz ↦ by
    fin_cases i
    · change (4 * z = 0) at hz; intro x _; change f 0 z ≤ f 0 x
      simp only [Fin.isValue, f, ↓reduceIte, show z = 0 by linarith]; norm_num; positivity
    · intro x _; change f 1 z ≤ f 1 x; simp [f]
  have hpl : TauCeti.IsPolyakLojasiewicz 2 0 (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) :=
    ⟨by norm_num, fun x ↦ ⟨by rw [hf_obj]; positivity, by
      rw [hf_obj, hg_grad, Real.norm_eq_abs, sq_abs]; ring_nf; exact le_rfl⟩⟩
  have hsgc : Optimization.HasStrongGrowth 2 g := ⟨by norm_num, fun x ↦ by
    simp only [Fin.sum_univ_two, g, hg_grad, Real.norm_eq_abs,
      sq_abs]; norm_num; ring_nf; exact le_rfl⟩
  have hwgc : Optimization.HasWeakGrowth 2 2 0 f g := by
    simpa [hf0] using hsgc.hasWeakGrowth hsmooth hmin
  have hLmax : componentLipMax (by norm_num : 0 < 2) L_i = 4 := by
    refine le_antisymm (componentLipMax_le (by norm_num) fun i ↦ ?_)
      (by simpa [L_i] using le_componentLipMax (by norm_num : 0 < 2) L_i 0)
    fin_cases i <;> norm_num [L_i]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hig1 : (1 / 32 : ℝ) ≤ 1 / (Real.sqrt 2 * (2 : ℝ) * 4) := by
    rw [le_div_iff₀ (by positivity)]; linarith [sqrt_two_le_two]
  have hig2 : (1 / 32 : ℝ) ≤ 1 / (2 * 4 * (2 : ℝ) * Real.sqrt ((2 : ℝ) * 2 / 2)) := by
    rw [le_div_iff₀ (by positivity), show (2 : ℝ) * 2 / 2 =
      2 by norm_num]; linarith [sqrt_two_le_two]
  refine ⟨f, g, L_i, 2, 2, 0, 2, 2, 0, 1 / 32, 1, by norm_num, by norm_num, by norm_num,
    hsmooth, hsmooth_i, hmin, hf0, hinvex, hpl, hsgc.isInterpolatingFiniteSum (by norm_num),
    hsgc, hwgc, hsgc.hasNoisyStrongGrowth, hwgc.hasNoisyWeakGrowth, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLmax]; refine le_min (by norm_num) ?_
    rw [le_div_iff₀ (by positivity), show (2 : ℝ) * 2 = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
    linarith [sqrt_two_le_two]
  · rw [hLmax]; refine le_min (by norm_num) ?_
    rw [le_div_iff₀ (by positivity), show (2 : ℝ) * 2 / 2 =
      2 by norm_num]; nlinarith [sqrt_two_le_two]
  · rw [hLmax]; exact le_min hig1 (by simpa [show (2 : ℝ) * 2 / 2 = 2 by norm_num] using hig2)
  · rw [hLmax]; exact le_min hig1 hig2
  · rw [hf_obj]; norm_num

end NonVacuityWitness

end Papers.arxiv_2304_00459

end
