module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wlodzimierz Bryc, Yizao Wang, "Limit
   theorems for random Motzkin paths near boundary", arXiv:2304.00924v3,
   https://arxiv.org/abs/2304.00924, Bernoulli (2024), DOI: https://doi.org/10.3150/23-bej1669.
   Copyright (c) 2023 Wlodzimierz Bryc and Yizao Wang. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00924.TheoremUni
public import Papers.arxiv_2304_00924.TheoremRho
import Mathlib.MeasureTheory.Measure.Tight

/-!
# Two-Sided Geometric Corollary, Joint Non-Vacuity, and Sanity-Check Counterexamples

Formalization of Corollary 1.8 (`sec:motivation`), the explicit `MeasureTheory.IsTightMeasureSet`
non-tightness corollary for Theorem 1.5 (`\label{T-rho}`), concrete intended-domain joint
non-vacuity witnesses for the main theorems, and compiling sanity-check counterexamples verifying
the necessity of the `arXiv:2304.00924v3` formulations in Bryc and Wang, *Limit theorems for
random Motzkin paths near boundary*, all proved under standard Lean axioms.

## Main declarations

- Corollary 1.8 (`sec:motivation`):
  - `isProbabilityMeasure_motzkinPathMeasure_twoGeom`: `motzkinPathMeasure` is a probability measure
    for every `L : ℕ` whenever `0 < σ`, `0 < ρ₀ < 1`, `0 ≤ ρ₁`, `ρ₀ * ρ₁ < 1`, `α_n = ρ₀^n`,
    `β_n = ρ₁^n`.
  - `tendstoInDistribution_motzkinForward_of_twoGeom`: weak convergence of
    `{γ_k^{(L)}}_{k ≥ 0}` as `L → ∞` to `motzkinQChainLaw σ (max 1 ρ₁) (fun n ↦ ρ₀^n)` with
    initial law equal to the sum of two independent geometric distributions
    `((geometricMeasure p₁).prod (geometricMeasure p₂)).map (fun x ↦ x.1 + x.2)`.
- Explicit topological non-tightness for Theorem 1.5 (`\label{T-rho}`):
  - `not_isTightMeasureSet_endpoint_of_geom`: `¬ IsTightMeasureSet` for the laws of `γ_L^{(L)}`.
- Joint non-vacuity checks on concrete non-degenerate parameters:
  - `theorem1_1_joint_witness`, `theorem1_6_joint_witness`, `corollary1_9_joint_witness`,
    `motzkinQWeight_nontrivial_witness`.
- Sanity-check counterexamples (verifying why the v3 definitions and hypotheses are required):
  - `erratum_thm_uni_shiftedReversed_zero_ne_bessel`: confirms the shifted reversed process
    `γ_{L-k}^{(L)} - γ_L^{(L)}` cannot converge to `X'`, motivating the unshifted `γ_{L-k}^{(L)}`
    in `arXiv:2304.00924v3`.
  - `erratum_thm_rho_shiftedWalk_two_ne_xi`: confirms the cumulative walk
    `γ_{L-k}^{(L)} - γ_L^{(L)}` does not converge to `ξ_k`, motivating the single-step
    increments in Theorem 1.5 of `arXiv:2304.00924v3`.
  - `erratum_eq_s_inv_factor_counterexample`: confirms `(s₁ ρ₁)⁻¹ + σ + ρ₁ s₁` disagrees with
    `(ρ₁ + ρ₁⁻¹ + σ) * 𝔼[s₁^{ξ₁}]`, motivating `s₁ / ρ₁ + σ + ρ₁ / s₁` in `arXiv:2304.00924v3`.
  - `erratum_lemma_A_1_support_counterexample`: confirms `supp(μ_{ρ₁}) ≠ [-2, ρ₁ + ρ₁⁻¹]` for
    `ρ₁ > 1`, motivating `supp(μ) ⊂ [-2, R]` in Lemma A.1 of `arXiv:2304.00924v3`.

## Source correspondence (`arXiv:2304.00924v3`)

- Section 1.4 (`\label{sec:motivation}`, Corollary 1.8):
  `isProbabilityMeasure_motzkinPathMeasure_twoGeom`,
  `tendstoInDistribution_motzkinForward_of_twoGeom`.
- Section 1.3 (`\label{T-rho}`, Theorem 1.5): `not_isTightMeasureSet_endpoint_of_geom`.
- See `README.md#formalization-notes` for details on the sanity-check counterexamples.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Combinatorics TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2304_00924

/-! ### Section 1.4: Two-Sided Geometric Boundary Measures (Corollary 1.8) -/

/-- Under `0 < σ`, `0 < ρ₀ < 1`, `0 ≤ ρ₁`, and `ρ₀ * ρ₁ < 1`, the path measure with two-sided
geometric weights `α_n = ρ₀^n`, `β_n = ρ₁^n` is a probability measure for every `L : ℕ`. -/
theorem isProbabilityMeasure_motzkinPathMeasure_twoGeom
    {σ ρ₀ ρ₁ : ℝ} (hσ : 0 < σ) (hρ₀ : 0 < ρ₀) (_hρ₀1 : ρ₀ < 1)
    (hρ₁ : 0 ≤ ρ₁) (hρ₀ρ₁ : ρ₀ * ρ₁ < 1) (L : ℕ) :
    IsProbabilityMeasure
      (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1)
        (fun n ↦ ρ₀ ^ n) (fun n ↦ ρ₁ ^ n) L) := by
  have hα : ∀ n, 0 ≤ ρ₀ ^ n := fun n ↦ pow_nonneg hρ₀.le n
  have hβ : ∀ n, 0 ≤ ρ₁ ^ n := fun n ↦ pow_nonneg hρ₁ n
  have hr₀_nn : 0 ≤ ρ₀ * ρ₁ := mul_nonneg hρ₀.le hρ₁
  have hsαρ₁ : Summable (fun m : ℕ ↦ ρ₀ ^ m * ρ₁ ^ m) := by
    simpa only [← mul_pow] using summable_geometric_of_lt_one hr₀_nn hρ₀ρ₁
  have hnn : ∀ γ : MotzkinPathSpace L,
      0 ≤ ρ₀ ^ γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) γ.2.2 *
        ρ₁ ^ γ.2.1 := fun γ ↦
    mul_nonneg (mul_nonneg (hα γ.1)
      (motzkinPathWeight₃_nonneg (fun _ ↦ zero_le_one) (fun _ ↦ hσ.le)
        (fun _ ↦ zero_le_one) γ.2.2)) (hβ γ.2.1)
  have hpair : Summable (fun p : ℕ × ℕ ↦
      ρ₀ ^ p.1 * motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L p.1 p.2 * ρ₁ ^ p.2) := by
    rcases eq_or_lt_of_le hρ₁ with rfl | hρ₁_pos
    · refine summable_of_ne_finset_zero (s := Finset.range (L + 1) ×ˢ Finset.range 1) fun p hp ↦ ?_
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      rcases hp with hm | hn
      · have hlt : L < Int.natAbs ((p.1 : ℤ) - p.2) ∨ p.2 ≠ 0 := by
          by_cases hp2 : p.2 = 0
          · left; omega
          · exact Or.inr hp2
        rcases hlt with hlt | hp2
        · rw [motzkinWeightSum_const_eq_zero_of_lt σ hlt, mul_zero, zero_mul]
        · rw [zero_pow hp2, mul_zero]
      · have hn0 : p.2 ≠ 0 := by omega
        rw [zero_pow hn0, mul_zero]
    · exact summable_motzkinNormConst_of_geom hσ.le hρ₁_pos hα hsαρ₁ L
  have hpos : 0 < motzkinNormConst (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1)
      (fun n ↦ ρ₀ ^ n) (fun n ↦ ρ₁ ^ n) L :=
    motzkinConstNormConst_pos_of_pos hσ hα hβ hpair (by simp : 0 < ρ₀ ^ 0)
      (by simp : 0 < ρ₁ ^ 0) (by simp)
  have hs_path := summable_motzkinPathSpace_weight_of_nonneg (fun _ ↦ zero_le_one) (fun _ ↦ hσ.le)
    (fun _ ↦ zero_le_one) hα hβ (by simpa only [motzkinWeightSum₃_const_eq] using hpair)
  exact isProbabilityMeasure_motzkinPathMeasure hnn hpos hs_path

/-- **Corollary 1.8** (`\label{coro:1}`): for `σ > 0`, `α_n = ρ₀^n`, `β_n = ρ₁^n` with
`0 < ρ₀ < 1`, `0 ≤ ρ₁`, and `ρ₀ * ρ₁ < 1`, setting `ρ̂ = max 1 ρ₁`, the left boundary process
`{γ_k^{(L)}}_{k ≥ 0}` converges in distribution as `L → ∞` to
`motzkinQChainLaw σ ρ̂ (fun n ↦ ρ₀^n)`, whose initial law `Z_0` is the sum of two independent
geometric random variables with parameters `1 - ρ₀ ρ̂` and `1 - ρ₀ / ρ̂`. -/
theorem tendstoInDistribution_motzkinForward_of_twoGeom
    {σ ρ₀ ρ₁ : ℝ} (hσ : 0 < σ) (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ < 1)
    (hρ₁ : 0 ≤ ρ₁) (hρ₀ρ₁ : ρ₀ * ρ₁ < 1) :
    let ρ_hat := max 1 ρ₁
    let _ : ∀ L : ℕ, IsProbabilityMeasure
        (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1)
          (fun n ↦ ρ₀ ^ n) (fun n ↦ ρ₁ ^ n) L) :=
      isProbabilityMeasure_motzkinPathMeasure_twoGeom hσ hρ₀ hρ₀1 hρ₁ hρ₀ρ₁
    TendstoInDistribution
      (fun L : ℕ ↦ fun γ : MotzkinPathSpace L ↦ motzkinForwardPath L γ)
      atTop
      id
      (fun L ↦ motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1)
        (fun n ↦ ρ₀ ^ n) (fun n ↦ ρ₁ ^ n) L)
      (motzkinQChainLaw σ ρ_hat (fun n ↦ ρ₀ ^ n)) ∧
    (motzkinInitAlphaRhoPMF (fun n ↦ ρ₀ ^ n) ρ_hat).toMeasure =
      ((ProbabilityTheory.geometricMeasure
          ⟨1 - ρ₀ * ρ_hat, geom_param_one_mem_unitInterval hρ₀ hρ₀1 hρ₀ρ₁⟩).prod
        (ProbabilityTheory.geometricMeasure
          ⟨1 - ρ₀ / ρ_hat, geom_param_two_mem_unitInterval hρ₀ hρ₀1 ρ₁⟩)).map
        (fun x : ℕ × ℕ ↦ x.1 + x.2) := by
  intro ρ_hat instProb
  refine ⟨?_, motzkinInitAlphaRhoPMF_toMeasure_geom_eq_add_geometricMeasure hρ₀ hρ₀1 hρ₀ρ₁⟩
  by_cases hρ₁_lt : ρ₁ < 1
  · have hρ_hat : ρ_hat = 1 := max_eq_left hρ₁_lt.le
    have hα : ∀ n, 0 ≤ ρ₀ ^ n := fun n ↦ pow_nonneg hρ₀.le n
    have hβ : ∀ n, 0 ≤ ρ₁ ^ n := fun n ↦ pow_nonneg hρ₁ n
    have hsα : Summable (fun n : ℕ ↦ (n : ℝ) * ρ₀ ^ n) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one
        (by simpa [Real.norm_of_nonneg hρ₀.le] using hρ₀1)).summable
    have hsβ : Summable (fun n : ℕ ↦ (n : ℝ) * ρ₁ ^ n) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one
        (by simpa [Real.norm_of_nonneg hρ₁] using hρ₁_lt)).summable
    have hjoint := tendstoInDistribution_motzkinBoundary_of_finiteFirstMoment_subtype
      hσ hα hβ ⟨0, by simp⟩ ⟨0, by simp⟩ hsα hsβ 0 fun L _ ↦ instProb L
    have hfst := hjoint.continuous_comp
      (continuous_fst : Continuous (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ p.1))
    have hmap : Measure.map Prod.fst
        ((motzkinBesselChainLaw σ fun n ↦ ρ₀ ^ n).prod (motzkinBesselChainLaw σ fun n ↦ ρ₁ ^ n)) =
        motzkinQChainLaw σ ρ_hat (fun n ↦ ρ₀ ^ n) := by
      rw [Measure.map_fst_prod, measure_univ, one_smul, hρ_hat,
        motzkinQChainLaw_one_eq_motzkinBesselChainLaw]
    refine ⟨fun L ↦ hfst.forall_aemeasurable ⟨L, Nat.zero_le L⟩, aemeasurable_id, ?_⟩
    have htend_sub : Tendsto (fun L : ℕ ↦ (⟨L, Nat.zero_le L⟩ : {L : ℕ // 0 ≤ L}))
        atTop atTop :=
      tendsto_atTop_atTop.mpr fun ⟨b, _⟩ ↦ ⟨b, fun a ha ↦ ha⟩
    have hcomp := hfst.tendsto.comp htend_sub
    have hcongr : (fun L : ℕ ↦ (⟨((motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1)
          (fun n ↦ ρ₀ ^ n) (fun n ↦ ρ₁ ^ n) L).map (motzkinForwardPath L)),
        inferInstance⟩ : ProbabilityMeasure (ℕ → ℕ))) =
        (fun L : ℕ ↦ (⟨((motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1)
          (fun n ↦ ρ₀ ^ n) (fun n ↦ ρ₁ ^ n) L).map
          (Prod.fst ∘ fun γ : MotzkinPathSpace L ↦
            (motzkinForwardPath L γ, motzkinReversedPath L γ))),
        inferInstance⟩ : ProbabilityMeasure (ℕ → ℕ))) := rfl
    have hlim_eq : (⟨(motzkinQChainLaw σ ρ_hat (fun n ↦ ρ₀ ^ n)).map id,
          inferInstance⟩ : ProbabilityMeasure (ℕ → ℕ)) =
        ⟨((motzkinBesselChainLaw σ fun n ↦ ρ₀ ^ n).prod
          (motzkinBesselChainLaw σ fun n ↦ ρ₁ ^ n)).map (Prod.fst ∘ id), inferInstance⟩ := by
      ext1; simp [Measure.map_id, hmap]
    rw [hcongr, hlim_eq]
    exact hcomp
  · push Not at hρ₁_lt
    have hρ_hat : ρ_hat = ρ₁ := max_eq_right hρ₁_lt
    have hα : ∀ n, 0 ≤ ρ₀ ^ n := fun n ↦ pow_nonneg hρ₀.le n
    have hr_nn : 0 ≤ ρ₀ * ρ₁ := mul_nonneg hρ₀.le hρ₁
    have hs : Summable (fun n : ℕ ↦ (n : ℝ) * ρ₀ ^ n * ρ₁ ^ n) := by
      have hs0 : Summable (fun n : ℕ ↦ (n : ℝ) * (ρ₀ * ρ₁) ^ n) :=
        (hasSum_coe_mul_geometric_of_norm_lt_one
          (by simpa [Real.norm_of_nonneg hr_nn] using hρ₀ρ₁)).summable
      simpa only [mul_pow, mul_assoc] using hs0
    have hjoint := tendstoInDistribution_motzkinBoundary_steps_of_geom
      hσ hρ₁_lt hα ⟨0, by simp⟩ hs
    have hfst := hjoint.continuous_comp
      (continuous_fst : Continuous (fun p : (ℕ → ℕ) × (ℕ+ → ℤ) ↦ p.1))
    have hmap : Measure.map (Prod.fst ∘ fun p : (ℕ → ℕ) × (ℕ+ → ℤ) ↦ p)
        ((motzkinQChainLaw σ ρ₁ fun n ↦ ρ₀ ^ n).prod (motzkinXiSeqLaw σ ρ₁)) =
        motzkinQChainLaw σ ρ_hat (fun n ↦ ρ₀ ^ n) := by
      rw [show (Prod.fst ∘ fun p : (ℕ → ℕ) × (ℕ+ → ℤ) ↦ p) = Prod.fst from rfl,
        Measure.map_fst_prod, measure_univ, one_smul, hρ_hat]
    refine ⟨fun L ↦ hfst.forall_aemeasurable L, aemeasurable_id, ?_⟩
    have hlim_eq : (⟨(motzkinQChainLaw σ ρ_hat (fun n ↦ ρ₀ ^ n)).map id,
          inferInstance⟩ : ProbabilityMeasure (ℕ → ℕ)) =
        ⟨((motzkinQChainLaw σ ρ₁ fun n ↦ ρ₀ ^ n).prod (motzkinXiSeqLaw σ ρ₁)).map
          (Prod.fst ∘ fun p : (ℕ → ℕ) × (ℕ+ → ℤ) ↦ p), inferInstance⟩ := by
      ext1; simp [Measure.map_id, hmap]
    rw [hlim_eq]
    exact hfst.tendsto

/-- Explicit `MeasureTheory.IsTightMeasureSet` formulation of right-endpoint non-tightness
in Theorem 1.5 (`\label{T-rho}`): the sequence of marginal laws of `γ_L^{(L)}`
on `ℕ` is not tight as `L → ∞` when `ρ₁ ≥ 1`. -/
theorem not_isTightMeasureSet_endpoint_of_geom
    {σ ρ₁ : ℝ} (hσ : 0 < σ) (hρ₁ : 1 ≤ ρ₁)
    {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hm₀ : ∃ m₀, 0 < α m₀)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n)) :
    let _ : ∀ L : ℕ, IsProbabilityMeasure
        (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L) :=
      isProbabilityMeasure_motzkinPathMeasure_geom hσ hρ₁ hα hm₀ hs
    ¬ IsTightMeasureSet (Set.range fun L : ℕ ↦
      (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L).map
        fun γ : MotzkinPathSpace L ↦ γ.2.1) := by
  intro instProb htight
  rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  obtain ⟨K, hKc, hKbd⟩ := htight (1 / 2) (by norm_num)
  have hKfin : K.Finite := hKc.finite_of_discrete
  let M : ℕ := hKfin.toFinset.sup id
  have hKsub : K ⊆ Set.Iic M := fun x hx ↦
    Finset.le_sup (f := id) (hKfin.mem_toFinset.mpr hx)
  have hcompl_sub : (Set.Iic M)ᶜ ⊆ Kᶜ := Set.compl_subset_compl.mpr hKsub
  have hlim0 := tendsto_endpoint_le_real_zero_of_geom hσ hρ₁ hα hm₀ hs M
  have hge_half : ∀ L : ℕ, (1 / 2 : ℝ) ≤
      (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L).real
        {γ | γ.2.1 ≤ M} := by
    intro L
    let ν : Measure ℕ :=
      (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L).map
        fun γ : MotzkinPathSpace L ↦ γ.2.1
    have hν_compl : ν (Set.Iic M)ᶜ ≤ 1 / 2 := (measure_mono hcompl_sub).trans
      (hKbd ν ⟨L, rfl⟩)
    have hν_univ : ν Set.univ = 1 := by
      dsimp [ν]
      rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    have hν_ne_top : ν (Set.Iic M) ≠ ⊤ := by
      rw [← lt_top_iff_ne_top]
      calc ν (Set.Iic M) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := hν_univ
        _ < ⊤ := ENNReal.one_lt_top
    have hν_add : ν (Set.Iic M) + ν (Set.Iic M)ᶜ = 1 := by
      simpa [hν_univ] using
        measure_add_measure_compl (μ := ν) (measurableSet_Iic : MeasurableSet (Set.Iic M))
    have hle_top : ν (Set.Iic M)ᶜ ≤ (1 / 2 : ℝ≥0∞) := by simpa using hν_compl
    have hcompl_ne_top : ν (Set.Iic M)ᶜ ≠ ⊤ :=
      ne_top_of_le_ne_top (by norm_num) hle_top
    have hge_top : (1 / 2 : ℝ≥0∞) ≤ ν (Set.Iic M) := by
      have h1 : (1 : ℝ≥0∞) = 1 / 2 + 1 / 2 := (ENNReal.add_halves 1).symm
      by_contra! hlt
      have : ν (Set.Iic M) + ν (Set.Iic M)ᶜ < 1 / 2 + 1 / 2 :=
        ENNReal.add_lt_add_of_lt_of_le hcompl_ne_top hlt hle_top
      rw [hν_add, ← h1] at this
      exact lt_irrefl _ this
    have hge_real : (1 / 2 : ℝ) ≤ (ν (Set.Iic M)).toReal := by
      have := ENNReal.toReal_mono hν_ne_top hge_top
      simpa using this
    have hpre : (fun γ : MotzkinPathSpace L ↦ γ.2.1) ⁻¹' Set.Iic M =
        {γ : MotzkinPathSpace L | γ.2.1 ≤ M} := rfl
    rwa [← measureReal_def,
      show ν.real (Set.Iic M) =
        ((motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L).map
          fun γ : MotzkinPathSpace L ↦ γ.2.1).real (Set.Iic M) from rfl,
      MeasureTheory.map_measureReal_apply (measurable_of_countable _) measurableSet_Iic,
      hpre] at hge_real
  have hge_lim := ge_of_tendsto hlim0 (Filter.Eventually.of_forall hge_half)
  norm_num at hge_lim

/-! ### Joint Non-Vacuity Witnesses on Concrete Non-Degenerate Domain Objects -/

/-- Joint non-vacuity check for Theorem 1.1: `σ = 1/2`, `α_n = (1/3)^n`, `β_n = (1/4)^n` satisfy
all hypotheses simultaneously, and the initial law assigns strictly positive probability to `n = 0`
and `n = 1` (not supported on a trivial atom). -/
theorem theorem1_1_joint_witness :
    let σ : ℝ := 1 / 2
    let α : ℕ → ℝ := fun n ↦ (1 / 3 : ℝ) ^ n
    let β : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) ^ n
    0 < σ ∧ (∀ n, 0 ≤ α n) ∧ (∀ n, 0 ≤ β n) ∧ (∃ m₀, 0 < α m₀) ∧ (∃ n₀, 0 < β n₀) ∧
      Summable (fun n : ℕ ↦ (n : ℝ) * α n) ∧ Summable (fun n : ℕ ↦ (n : ℝ) * β n) ∧
      0 < (motzkinInitAlphaPMF α 0).toReal ∧ 0 < (motzkinInitAlphaPMF α 1).toReal := by
  intro σ α β
  have hα : ∀ n, 0 ≤ α n := fun n ↦ pow_nonneg (by norm_num) n
  have hβ : ∀ n, 0 ≤ β n := fun n ↦ pow_nonneg (by norm_num) n
  have hsα : Summable (fun n : ℕ ↦ (n : ℝ) * α n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num)).summable
  have hsβ : Summable (fun n : ℕ ↦ (n : ℝ) * β n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num)).summable
  have hs_norm := summable_motzkinInitAlphaRhoNormConst hα le_rfl (by simpa using hsα)
  have hC : 0 < motzkinInitAlphaRhoNormConst α 1 :=
    motzkinInitAlphaRhoNormConst_pos hα ⟨0, by norm_num⟩ one_pos hs_norm
  refine ⟨by norm_num, hα, hβ, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, hsα, hsβ, ?_, ?_⟩
  · rw [motzkinInitAlphaPMF_apply hα ⟨0, by norm_num⟩ hsα 0,
      ENNReal.toReal_ofReal (by positivity)]
    exact div_pos (by dsimp [α]; norm_num) hC
  · rw [motzkinInitAlphaPMF_apply hα ⟨0, by norm_num⟩ hsα 1,
      ENNReal.toReal_ofReal (by positivity)]
    exact div_pos (by dsimp [α]; norm_num) hC

/-- Joint non-vacuity check for Theorem 1.5 (`\label{T-rho}`): `σ = 1/2`, `ρ₁ = 3/2`,
`α_n = (1/3)^n` satisfy all hypotheses simultaneously, with strictly positive nontrivial transition
and increment masses. -/
theorem theorem1_6_joint_witness :
    let σ : ℝ := 1 / 2
    let ρ₁ : ℝ := 3 / 2
    let α : ℕ → ℝ := fun n ↦ (1 / 3 : ℝ) ^ n
    0 < σ ∧ 1 ≤ ρ₁ ∧ (∀ n, 0 ≤ α n) ∧ (∃ m₀, 0 < α m₀) ∧
      Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n) ∧
      motzkinQWeight σ ρ₁ 1 2 = (1 / (3 / 2 + (3 / 2 : ℝ)⁻¹ + 1 / 2)) *
        (((3 / 2 : ℝ) ^ 3 - (3 / 2 : ℝ)⁻¹ ^ 3) / ((3 / 2 : ℝ) ^ 2 - (3 / 2 : ℝ)⁻¹ ^ 2)) ∧
      (motzkinXiPMF σ ρ₁ 1).toReal = (3 / 2 : ℝ)⁻¹ / (3 / 2 + (3 / 2 : ℝ)⁻¹ + 1 / 2) := by
  intro σ ρ₁ α
  have hα : ∀ n, 0 ≤ α n := fun n ↦ pow_nonneg (by norm_num) n
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n) := by
    have h0 : Summable (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num)).summable
    convert h0 using 2 with n
    dsimp [α, ρ₁]; rw [mul_assoc, ← mul_pow]; norm_num
  refine ⟨by norm_num, by norm_num, hα, ⟨0, by norm_num⟩, hs, ?_, ?_⟩
  · rw [motzkinQWeight_eq_piecewise (by norm_num : ρ₁ ≠ 0) (by norm_num : ρ₁ ^ 2 ≠ 1) 1 2]
    norm_num
  · rw [motzkinXiPMF_apply_one (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by positivity)]

/-- Joint non-vacuity check for Corollary 1.8 (`\label{coro:1}`): `σ = 1/2`, `ρ₀ = 1/2`,
`ρ₁ = 3/2` satisfy all hypotheses with both geometric parameters strictly inside `(0, 1)`. -/
theorem corollary1_9_joint_witness :
    let σ : ℝ := 1 / 2
    let ρ₀ : ℝ := 1 / 2
    let ρ₁ : ℝ := 3 / 2
    0 < σ ∧ 0 < ρ₀ ∧ ρ₀ < 1 ∧ 0 ≤ ρ₁ ∧ ρ₀ * ρ₁ < 1 ∧
      1 - ρ₀ * max 1 ρ₁ = 1 / 4 ∧ 1 - ρ₀ / max 1 ρ₁ = 2 / 3 := by
  norm_num

/-- Non-triviality check on `motzkinQWeight` and `motzkinPWeight`: at `σ = 1/2`, `ρ = 3/2`,
transition probabilities from state `n = 1` are strictly in `(0, 1)` for all three steps. -/
theorem motzkinQWeight_nontrivial_witness :
    0 < motzkinQWeight (1 / 2) (3 / 2) 1 0 ∧ motzkinQWeight (1 / 2) (3 / 2) 1 0 < 1 ∧
      0 < motzkinPWeight (1 / 2) 1 2 ∧ motzkinPWeight (1 / 2) 1 2 < 1 := by
  rw [motzkinQWeight_def, motzkinPWeight_def]
  simp only [qNat_def, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-! ### Sanity-Check Counterexamples for Pre-v3 / Alternative Formulations -/

/-- **Sanity check 1 (Theorem 1.1 `\label{Thm-uni}`, unshifted vs. shifted reversed path)**:
Take `σ = 1`, `α = β = Pi.single 1 1` (nonnegative, nonzero, finitely supported so finite first
moments hold). For every `L : ℕ` and every `γ : MotzkinPathSpace L`, the shifted reversed path
satisfies `γ_L^{(L)} - γ_L^{(L)} = 0` identically, so `Pr_L(· = 0) = 1`, whereas
`X'_0` under `motzkinBesselChainLaw 1 β` has `Pr(X'_0 = 0) = C_β⁻¹ (0 + 1) β_0 = 0 ≠ 1`
(confirming why `arXiv:2304.00924v3` defines the reversed process without a shift). -/
theorem erratum_thm_uni_shiftedReversed_zero_ne_bessel :
    let σ : ℝ := 1
    let β : ℕ → ℝ := Pi.single 1 1
    (0 < σ ∧ (∀ n, 0 ≤ β n) ∧ (∃ n₀, 0 < β n₀) ∧ Summable (fun n : ℕ ↦ (n : ℝ) * β n)) ∧
      (∀ L : ℕ,
        let _ : IsProbabilityMeasure
            (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) β β L) :=
          isProbabilityMeasure_motzkinConstPathMeasure zero_lt_one (fun n ↦ by
              by_cases hn : n = 1 <;> simp [β, hn])
            (fun n ↦ by by_cases hn : n = 1 <;> simp [β, hn])
            (summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
              simp only [Finset.mem_singleton] at hn; simp [β, hn])
            (summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
              simp only [Finset.mem_singleton] at hn; simp [β, hn])
            (by simp [β] : 0 < β 1) (by simp [β] : 0 < β 1) (by simp)
        (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) β β L).real
          {γ | motzkinShiftedReversedPath L γ 0 = 0} = 1) ∧
      (motzkinBesselChainLaw σ β).real {x : ℕ → ℕ | x 0 = 0} = 0 := by
  intro σ β
  have hβ_nn : ∀ n, 0 ≤ β n := fun n ↦ by by_cases hn : n = 1 <;> simp [β, hn]
  have hsβ : Summable (fun n : ℕ ↦ (n : ℝ) * β n) :=
    summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn; simp [β, hn]
  refine ⟨⟨one_pos, hβ_nn, ⟨1, by simp [β]⟩, hsβ⟩, fun L ↦ ?_, ?_⟩
  · intro instProb
    have huniv : {γ : MotzkinPathSpace L | motzkinShiftedReversedPath L γ 0 = 0} = Set.univ :=
      Set.eq_univ_of_forall fun γ ↦ motzkinShiftedReversedPath_zero L γ
    rw [huniv, probReal_univ]
  · have hpre : {x : ℕ → ℕ | x 0 = 0} = (fun x : ℕ → ℕ ↦ x 0) ⁻¹' {0} := rfl
    rw [measureReal_def, motzkinBesselChainLaw_def, hpre,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
      TauCeti.Probability.markovChainLaw_map_eval_zero,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
      motzkinInitAlphaPMF_apply hβ_nn ⟨1, by simp [β]⟩ hsβ 0]
    simp [β]

/-- **Sanity check 2 (Theorem 1.5 `\label{T-rho}`, single-step increments vs. cumulative walk)**:
For `σ = 1`, `ρ₁ = 2`, `α = Pi.single 0 1`, at coordinate `k = 2` of the second component:
(a) `motzkinXiSeqLaw 1 2` assigns probability `0` to `{ω | ω 2 = 2}` (since
`ξ_k ∈ {-1, 0, 1}`);
(b) meanwhile, the 2-step cumulative walk asymptotically assigns strictly positive probability
`(1/2)^2 / (2 + 1/2 + 1)^2 = 1/49 > 0` to `2` (confirming why Theorem 1.5 in
`arXiv:2304.00924v3` uses the single-step increments `γ_{L-k}^{(L)} - γ_{L+1-k}^{(L)}`). -/
theorem erratum_thm_rho_shiftedWalk_two_ne_xi :
    let σ : ℝ := 1
    let ρ₁ : ℝ := 2
    let α : ℕ → ℝ := Pi.single 0 1
    (0 < σ ∧ 1 ≤ ρ₁ ∧ (∀ n, 0 ≤ α n) ∧ (∃ m₀, 0 < α m₀) ∧
      Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n)) ∧
      (motzkinXiSeqLaw σ ρ₁).real {ω : ℕ+ → ℤ | ω ⟨2, by decide⟩ = 2} = 0 ∧
      (Tendsto (fun L : ℕ ↦
          (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L).real
            {γ | motzkinShiftedReversedPath L γ 2 - motzkinShiftedReversedPath L γ 0 = 2})
          atTop (𝓝 ((ρ₁⁻¹ / (ρ₁ + ρ₁⁻¹ + σ)) ^ 2)) ∧
        0 < (ρ₁⁻¹ / (ρ₁ + ρ₁⁻¹ + σ)) ^ 2) := by
  intro σ ρ₁ α
  have hα : ∀ n, 0 ≤ α n := fun n ↦ by by_cases hn : n = 0 <;> simp [α, hn]
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn; simp [α, hn]
  refine ⟨⟨one_pos, by norm_num, hα, ⟨0, by simp [α]⟩, hs⟩, ?_, ?_, by dsimp [σ, ρ₁]; norm_num⟩
  · let k₂ : ℕ+ := ⟨2, by decide⟩
    have hpre : {ω : ℕ+ → ℤ | ω k₂ = 2} = (fun ω : ℕ+ → ℤ ↦ ω k₂) ⁻¹' {2} := rfl
    rw [measureReal_def, hpre, ← Measure.map_apply (measurable_pi_apply k₂)
        (measurableSet_singleton 2), motzkinXiSeqLaw_map_eval,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 2),
      motzkinXiPMF_apply_of_notMem zero_le_one (by norm_num : 0 < ρ₁)
        (by decide : (2 : ℤ) ≠ 1) (by decide : (2 : ℤ) ≠ 0) (by decide : (2 : ℤ) ≠ -1)]
    simp
  · let _ : ∀ L : ℕ, IsProbabilityMeasure
        (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L) :=
      isProbabilityMeasure_motzkinPathMeasure_geom one_pos (by norm_num) hα ⟨0, by simp [α]⟩ hs
    have hsteps := tendstoInDistribution_motzkinBoundary_steps_of_geom one_pos
      (by norm_num : (1 : ℝ) ≤ ρ₁) hα ⟨0, by simp [α]⟩ hs
    let k₁ : ℕ+ := ⟨1, by decide⟩
    let k₂ : ℕ+ := ⟨2, by decide⟩
    have hk_ne : k₁ ≠ k₂ := by simp [k₁, k₂]
    let g : (ℕ → ℕ) × (ℕ+ → ℤ) → ℤ := fun p ↦ p.2 k₁ + p.2 k₂
    have hg_cont : Continuous g :=
      ((continuous_apply k₁).comp continuous_snd).add ((continuous_apply k₂).comp continuous_snd)
    have hcomp := hsteps.continuous_comp hg_cont
    have hiff :=
      (MeasureTheory.tendstoInDistribution_iff_forall_tendsto_probReal_singleton_of_countable
        hcomp.forall_aemeasurable hcomp.aemeasurable_limit).mp hcomp (2 : ℤ)
    have hlhs : ∀ L : ℕ,
        ((motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L).map
          (g ∘ fun γ : MotzkinPathSpace L ↦
            (motzkinForwardPath L γ, fun k : ℕ+ ↦ motzkinReversedStep L γ k))).real {2} =
        (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L).real
          {γ | motzkinShiftedReversedPath L γ 2 - motzkinShiftedReversedPath L γ 0 = 2} := by
      intro L
      rw [MeasureTheory.map_measureReal_apply (measurable_of_countable _)
        (measurableSet_singleton _)]
      congr 1
      ext γ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, g,
        Set.mem_ofPred_eq]
      have h1 : motzkinReversedStep L γ k₁ =
          motzkinShiftedReversedPath L γ 1 - motzkinShiftedReversedPath L γ 0 :=
        motzkinReversedStep_def L γ k₁
      have h2 : motzkinReversedStep L γ k₂ =
          motzkinShiftedReversedPath L γ 2 - motzkinShiftedReversedPath L γ 1 :=
        motzkinReversedStep_def L γ k₂
      rw [h1, h2]
      ring_nf
    have hae_le : ∀ (k : ℕ+), ∀ᵐ ω ∂(motzkinXiSeqLaw σ ρ₁), ω k ≤ 1 := by
      intro k
      rw [ae_iff]
      change (motzkinXiSeqLaw σ ρ₁) ((fun ω : ℕ+ → ℤ ↦ ω k) ⁻¹' {ε : ℤ | ¬ (ε ≤ 1)}) = 0
      rw [← Measure.map_apply (measurable_pi_apply k) (Set.to_countable _).measurableSet,
        motzkinXiSeqLaw_map_eval,
        ← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet]
      refine tsum_eq_zero_iff.mpr fun ε ↦ ?_
      by_cases hε : ε ∈ {ε : ℤ | ¬ (ε ≤ 1)}
      · rw [Set.indicator_of_mem hε, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          motzkinXiPMF_apply_of_notMem zero_le_one (by norm_num : 0 < ρ₁)]
        · simp only [Set.mem_ofPred_eq, not_le] at hε; omega
        · simp only [Set.mem_ofPred_eq, not_le] at hε; omega
        · simp only [Set.mem_ofPred_eq, not_le] at hε; omega
      · exact Set.indicator_of_notMem hε _
    have hpre_sub : g ⁻¹' {2} ∩ {p | p.2 k₁ ≤ 1 ∧ p.2 k₂ ≤ 1} =
        ((fun p : (ℕ → ℕ) × (ℕ+ → ℤ) ↦ p.2 k₁) ⁻¹' {1} ∩
          (fun p : (ℕ → ℕ) × (ℕ+ → ℤ) ↦ p.2 k₂) ⁻¹' {1}) := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, g]
      constructor
      · rintro ⟨hsum, h1, h2⟩
        exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩
        rw [h1, h2]
        exact ⟨by norm_num, by omega, by omega⟩
    have hrhs : (((motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁)).map
          (g ∘ fun p : (ℕ → ℕ) × (ℕ+ → ℤ) ↦ p)).real {2} =
        (ρ₁⁻¹ / (ρ₁ + ρ₁⁻¹ + σ)) ^ 2 := by
      let μ := (motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁)
      have hg_meas : Measurable g :=
        ((measurable_pi_apply k₁).comp measurable_snd).add
          ((measurable_pi_apply k₂).comp measurable_snd)
      change (μ.map g).real {2} = _
      rw [MeasureTheory.map_measureReal_apply hg_meas (measurableSet_singleton _), measureReal_def]
      have hae_pair : ∀ᵐ p ∂μ, p ∈ {p : (ℕ → ℕ) × (ℕ+ → ℤ) | p.2 k₁ ≤ 1 ∧ p.2 k₂ ≤ 1} := by
        have h1 : ∀ᵐ p ∂μ, p.2 k₁ ≤ 1 := by
          rw [ae_iff]
          have hset : {p : (ℕ → ℕ) × (ℕ+ → ℤ) | ¬ (p.2 k₁ ≤ 1)} =
              Set.univ ×ˢ {ω : ℕ+ → ℤ | ¬ (ω k₁ ≤ 1)} := by
            ext p; simp
          change μ {p | ¬ (p.2 k₁ ≤ 1)} = 0
          rw [hset, Measure.prod_prod, ae_iff.mp (hae_le k₁), mul_zero]
        have h2 : ∀ᵐ p ∂μ, p.2 k₂ ≤ 1 := by
          rw [ae_iff]
          have hset : {p : (ℕ → ℕ) × (ℕ+ → ℤ) | ¬ (p.2 k₂ ≤ 1)} =
              Set.univ ×ˢ {ω : ℕ+ → ℤ | ¬ (ω k₂ ≤ 1)} := by
            ext p; simp
          change μ {p | ¬ (p.2 k₂ ≤ 1)} = 0
          rw [hset, Measure.prod_prod, ae_iff.mp (hae_le k₂), mul_zero]
        exact h1.and h2
      let A : Set ((ℕ → ℕ) × (ℕ+ → ℤ)) := g ⁻¹' {2}
      let B : Set ((ℕ → ℕ) × (ℕ+ → ℤ)) := {p | p.2 k₁ ≤ 1 ∧ p.2 k₂ ≤ 1}
      have hB_compl : μ Bᶜ = 0 := ae_iff.mp hae_pair
      have hmeas_eq : μ (g ⁻¹' {2}) =
          μ ((fun p : (ℕ → ℕ) × (ℕ+ → ℤ) ↦ p.2 k₁) ⁻¹' {1} ∩
            (fun p : (ℕ → ℕ) × (ℕ+ → ℤ) ↦ p.2 k₂) ⁻¹' {1}) := by
        rw [← hpre_sub]
        have hdiff_sub : A ⊆ (A ∩ B) ∪ Bᶜ := fun x hx ↦
          by_cases (fun h : x ∈ B ↦ Or.inl ⟨hx, h⟩) (fun h : x ∉ B ↦ Or.inr h)
        have hle1 : μ A ≤ μ (A ∩ B) := by
          calc μ A ≤ μ ((A ∩ B) ∪ Bᶜ) := measure_mono hdiff_sub
            _ ≤ μ (A ∩ B) + μ Bᶜ := measure_union_le _ _
            _ = μ (A ∩ B) := by rw [hB_compl, add_zero]
        exact le_antisymm hle1 (measure_mono Set.inter_subset_left)
      rw [hmeas_eq]
      have hinter_prod :
          ((fun p : (ℕ → ℕ) × (ℕ+ → ℤ) ↦ p.2 k₁) ⁻¹' {1} ∩
            (fun p : (ℕ → ℕ) × (ℕ+ → ℤ) ↦ p.2 k₂) ⁻¹' {1}) =
          Set.univ ×ˢ (((fun ω : ℕ+ → ℤ ↦ ω k₁) ⁻¹' {1}) ∩
            ((fun ω : ℕ+ → ℤ ↦ ω k₂) ⁻¹' {1})) := by
        ext p; simp
      rw [show μ _ = _ from by
        change ((motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁)) _ = _
        rw [hinter_prod, Measure.prod_prod, measure_univ, one_mul]]
      let S : Finset ℕ+ := {k₁, k₂}
      have hind := (iIndepFun_motzkinXiSeqLaw σ ρ₁).measure_inter_preimage_eq_mul
        S (sets := fun _ ↦ ({1} : Set ℤ)) fun _ _ ↦ measurableSet_singleton _
      have hinter_idx : (⋂ i ∈ S, (fun ω : ℕ+ → ℤ ↦ ω i) ⁻¹' {1}) =
          ((fun ω : ℕ+ → ℤ ↦ ω k₁) ⁻¹' {1}) ∩ ((fun ω : ℕ+ → ℤ ↦ ω k₂) ⁻¹' {1}) := by
        ext ω; simp [S]
      have hprod_idx : (∏ i ∈ S,
            (motzkinXiSeqLaw σ ρ₁) ((fun ω : ℕ+ → ℤ ↦ ω i) ⁻¹' {1})) =
          ENNReal.ofReal (ρ₁⁻¹ / (ρ₁ + ρ₁⁻¹ + σ)) * ENNReal.ofReal (ρ₁⁻¹ / (ρ₁ + ρ₁⁻¹ + σ)) := by
        dsimp [S]
        rw [Finset.prod_pair hk_ne]
        congr 1 <;>
        · rw [← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
            motzkinXiSeqLaw_map_eval,
            PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            motzkinXiPMF_apply_one zero_le_one (by norm_num : 0 < ρ₁)]
      rw [← hinter_idx, hind, hprod_idx, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.toReal_ofReal (by positivity), sq]
    have hg_meas : Measurable (g ∘ fun p : (ℕ → ℕ) × (ℕ+ → ℤ) ↦ p) :=
      ((measurable_pi_apply k₁).comp measurable_snd).add
        ((measurable_pi_apply k₂).comp measurable_snd)
    have hiff' : Tendsto
        (fun L : ℕ ↦
          ((motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L).map
            (g ∘ fun γ : MotzkinPathSpace L ↦
              (motzkinForwardPath L γ, fun k : ℕ+ ↦ motzkinReversedStep L γ k))).real {2})
        atTop (𝓝 ((ρ₁⁻¹ / (ρ₁ + ρ₁⁻¹ + σ)) ^ 2)) := by
      rw [← hrhs, MeasureTheory.map_measureReal_apply hg_meas (measurableSet_singleton _)]
      exact hiff.congr fun L ↦
        (MeasureTheory.map_measureReal_apply (measurable_of_countable _)
          (measurableSet_singleton _)).symm
    exact hiff'.congr fun L ↦ hlhs L

/-- **Sanity check 3 (Section 4 `\eqref{eq:s}`, eigenvalue factor)**:
With `σ = 1`, `ρ₁ = 2`, `s₁ = 2`, `(s₁ ρ₁)⁻¹ + σ + ρ₁ s₁` equals `21/4`,
whereas `(ρ₁ + ρ₁⁻¹ + σ) * 𝔼[s₁^{ξ₁}] = s₁ ρ₁⁻¹ + σ + ρ₁ s₁⁻¹ = 3 ≠ 21/4`
(confirming the `s_j / ρ₁ + σ + ρ₁ / s_j` factor in `arXiv:2304.00924v3`). -/
theorem erratum_eq_s_inv_factor_counterexample :
    let σ : ℝ := 1
    let ρ₁ : ℝ := 2
    let s₁ : ℝ := 2
    (ρ₁ + ρ₁⁻¹ + σ) * (∫ ε : ℤ, s₁ ^ ε ∂(motzkinXiPMF σ ρ₁).toMeasure) = 3 ∧
      (s₁ * ρ₁)⁻¹ + σ + ρ₁ * s₁ = 21 / 4 ∧
      (ρ₁ + ρ₁⁻¹ + σ) * (∫ ε : ℤ, s₁ ^ ε ∂(motzkinXiPMF σ ρ₁).toMeasure) ≠
        (s₁ * ρ₁)⁻¹ + σ + ρ₁ * s₁ := by
  intro σ ρ₁ s₁
  rw [integral_zpow_motzkinXiPMF zero_le_one (by norm_num) (by norm_num)]
  norm_num

/-- **Sanity check 4 (Lemma A.1 `\label{L-lim-F-mu}`, support hypothesis vs Section 4 `μ_{ρ₁}`)**:
For `ρ₁ = 2`, `R = ρ₁ + ρ₁⁻¹ = 5/2 ≥ 2` and `x₀ = 9/4 ∈ [-2, 5/2]`, yet
`x₀ ∉ (motzkinMuRho 2).support` because `motzkinMuRho 2` assigns zero mass to `(2, 5/2)`, showing
`supp(μ_{ρ₁}) ≠ [-2, ρ₁ + ρ₁⁻¹]` for `ρ₁ > 1` (confirming why Lemma A.1 in `arXiv:2304.00924v3`
uses `supp(μ) ⊂ [-2, R]` and `R ∈ supp(μ)`). -/
theorem erratum_lemma_A_1_support_counterexample :
    let ρ₁ : ℝ := 2
    let R : ℝ := ρ₁ + ρ₁⁻¹
    let x₀ : ℝ := 9 / 4
    2 ≤ R ∧ x₀ ∈ Set.Icc (-2) R ∧ x₀ ∉ (motzkinMuRho ρ₁).support := by
  intro ρ₁ R x₀
  refine ⟨by norm_num [R, ρ₁], by norm_num [x₀, R, ρ₁], fun hmem ↦ ?_⟩
  have hpos := (Measure.mem_support_iff_forall x₀).mp hmem (Set.Ioo 2 (5 / 2))
    (isOpen_Ioo.mem_nhds (by norm_num [x₀]))
  have hsc0 : (semicircleReal 0 1) (Set.Ioo (2 : ℝ) (5 / 2)) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (ae_mem_Icc_semicircleReal 0 1))
    simp only [Set.mem_Ioo] at hx
    simp only [Set.mem_Icc, not_and_or, not_le]
    right
    norm_num
    linarith [hx.1]
  have hw0 : ((semicircleReal 0 1).withDensity
      (fun x ↦ ENNReal.ofReal (1 / (1 - x * ρ₁ + ρ₁ ^ 2)))) (Set.Ioo (2 : ℝ) (5 / 2)) = 0 :=
    withDensity_absolutelyContinuous _ _ hsc0
  have hd0 : Measure.dirac (ρ₁ + ρ₁⁻¹) (Set.Ioo (2 : ℝ) (5 / 2)) = 0 := by
    have hnot : ρ₁ + ρ₁⁻¹ ∉ Set.Ioo (2 : ℝ) (5 / 2) := by norm_num [ρ₁]
    simp [hnot]
  have htot0 : (motzkinMuRho ρ₁) (Set.Ioo (2 : ℝ) (5 / 2)) = 0 := by
    rw [motzkinMuRho_of_pos (by norm_num : 0 < ρ₁), add_apply, smul_apply, smul_eq_mul,
      hw0, hd0, zero_add, mul_zero]
  exact hpos.ne' htot0

end Papers.arxiv_2304_00924

end
