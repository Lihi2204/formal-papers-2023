module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17151.Transductive

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Transductive Localization for Swap-Invariant Comparison Kernels (Appendix A.6)

This module formalizes the pairwise coordinate-swap-invariant $\gamma(p)$ variance-form
localization bound for *"Local Risk Bounds for Statistical Aggregation"* (`arXiv:2306.17151v1`)
under standard Lean axioms:

- `exchangable_priors_transductive_variance_invariant`: when both $\pi$ and $\gamma$ are
  pairwise coordinate-swap-invariant measurable probability kernels with
  $D_{\mathrm{KL}}(\gamma_p, \pi_p) \neq \top$, with probability at least $1 - \delta$,
  $R'_n(\hat{f}_Q) \le R'_n(f_\gamma) + \frac{3}{4}V'_n(\gamma) +
  \frac{864 b^2}{n} D_{\mathrm{KL}}(\gamma, \nu_p) + \frac{870 b^2 \log(3/\delta)}{n}$
  (achieving the exact $\frac{3}{2\beta} = \frac{864 b^2}{n}$ KL coefficient of Theorem 5 and
  Appendix A.6 while correcting the missing $b$ factor on the Term 3 remainder).

## Main declarations

- `Papers.arxiv_2306_17151.exchangable_priors_transductive_variance_invariant`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Appendix A.6 (lines 2808–2888): `compl_pointwise_swap_le`,
  `exchangable_priors_transductive_variance_invariant`.

## Formalization Notes

See `Papers.arxiv_2306_17151.TransductiveErrata` for formal refutations of (1) Theorem 5
without pairwise coordinate-swap invariance of $\pi$ and (2) the linear-in-$b$ bound
$3 b \log(3/\delta)/n$ at line 2885 of Appendix A.6.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

/-! ### Swap-Invariant Comparison Posterior Bounds (Appendix A.6) -/

section Theorem5Invariant

variable {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]

private lemma sq_sub_le_four_sq {b u v : ℝ} (hu : |u| ≤ b) (hv : |v| ≤ b) :
    (u - v) ^ 2 ≤ 4 * b ^ 2 := by
  have hd : |u - v| ≤ 2 * b := by
    have := abs_sub_le u 0 v
    simp only [sub_zero, zero_sub, abs_neg] at this; linarith
  have hsq : |u - v| ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hsq; linarith

private lemma measurable_mixturePredictor_apply_family {A : Type*} [MeasurableSpace A]
    {γ : A → Measure Θ} (hγ_prob : ∀ a, IsProbabilityMeasure (γ a))
    (hγ_meas : ∀ G : A → Θ → ℝ≥0∞, Measurable (Function.uncurry G) →
      Measurable (fun a ↦ ∫⁻ θ, G a θ ∂(γ a)))
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) {b : ℝ}
    (hf_bdd : ∀ θ x, |f θ x| ≤ b) {x : A → 𝒳} (hx_meas : Measurable x) :
    Measurable (fun a ↦ mixturePredictor f (γ a) (x a)) := by
  have h_eq : (fun a ↦ mixturePredictor f (γ a) (x a)) =
      fun a ↦ (∫⁻ θ, ENNReal.ofReal (f θ (x a) + b) ∂(γ a)).toReal - b := by
    ext a; have := hγ_prob a
    have h_int : Integrable (fun θ ↦ f θ (x a)) (γ a) :=
      Integrable.of_bound
        (hf_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable b
        (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd θ (x a))
    have h_add : Integrable (fun θ ↦ f θ (x a) + b) (γ a) := h_int.add (integrable_const b)
    have hnn : ∀ θ, 0 ≤ f θ (x a) + b := fun θ ↦ by linarith [(abs_le.mp (hf_bdd θ (x a))).1]
    rw [mixturePredictor_apply,
      ← ofReal_integral_eq_lintegral_ofReal h_add (.of_forall hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn), integral_add h_int (integrable_const b)]
    simp
  rw [h_eq]
  have hG : Measurable (Function.uncurry fun (a : A) (θ : Θ) ↦ ENNReal.ofReal (f θ (x a) + b)) :=
    ENNReal.measurable_ofReal.comp
      ((hf_meas.comp (measurable_snd.prodMk (hx_meas.comp measurable_fst))).add measurable_const)
  exact (ENNReal.measurable_toReal.comp (hγ_meas _ hG)).sub measurable_const

private lemma compl_pointwise_swap_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {b : ℝ} (hb : 0 < b) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin (2 * n) → Ω → 𝒳 × ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {π γ : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ}
    (hπ_prob : ∀ p, IsProbabilityMeasure (π p))
    (hπ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p)))
    (hπ_swap : ∀ ε p, π (coordSwap ε p) = π p)
    (hγ_prob : ∀ p, IsProbabilityMeasure (γ p))
    (hγ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(γ p)))
    (hγ_swap : ∀ ε p, γ (coordSwap ε p) = γ p)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) :
    let β : ℝ := (n : ℝ) / (576 * b ^ 2)
    let W₁ : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ := fun p ↦
      twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12) (transductiveLocalizedPrior β π f p) f
        (mixturePredictor f (γ p)) p
    let W₂ : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ := fun p ↦
      transductiveNormSup β (transductiveLocalizedPrior β π f p) f
        (mixturePredictor f (γ p)) p
    let W₃ : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ :=
      transductiveVarTerm3 f γ
    μ {ω | W₁ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ≤ ENNReal.ofReal (δ / 3) ∧
      μ {ω | W₂ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ≤ ENNReal.ofReal (δ / 3) ∧
      μ {ω | W₃ (splitSampleZ Z ω) ≤ 6 * b ^ 2 * Real.log (3 / δ) / (n : ℝ)}ᶜ ≤
        ENNReal.ofReal (δ / 3) := by
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set β : ℝ := (n : ℝ) / (576 * b ^ 2)
  have hβ : 0 < β := by positivity
  let μn : Measure (Fin n → 𝒳 × ℝ) := Measure.pi fun _ : Fin n ↦ P
  have hsplit := hasLaw_splitSampleZ hZ_indep hZ_law
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  have hν_prob (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
      IsProbabilityMeasure (transductiveLocalizedPrior β π f p) := by
    have := hπ_prob p; exact isProbabilityMeasure_transductiveLocalizedPrior (π := π) hβ.le p hf_x
  have hν_meas := measurable_lintegral_transductiveLocalizedPrior hn hβ.le hπ_prob hπ_meas
    hf_meas hf_bdd
  have hp1_x (i : Fin n) :
      Measurable (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦ (p.1 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  have hp2_x (i : Fin n) :
      Measurable (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦ (p.2 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have hg₀_meas1 (i : Fin n) :
      Measurable (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦
        mixturePredictor f (γ p) (p.1 i).1) :=
    measurable_mixturePredictor_apply_family hγ_prob hγ_meas hf_meas hf_bdd (hp1_x i)
  have hg₀_meas2 (i : Fin n) :
      Measurable (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦
        mixturePredictor f (γ p) (p.2 i).1) :=
    measurable_mixturePredictor_apply_family hγ_prob hγ_meas hf_meas hf_bdd (hp2_x i)
  have hW1_meas : Measurable (fun p ↦ twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12)
      (transductiveLocalizedPrior β π f p) f (mixturePredictor f (γ p)) p) :=
    measurable_twoSamplePacBayesSup_family hn (κ₁ := (5 / 3 : ℝ) * β) (κ₂ := β / 12)
      (by positivity) (by positivity) hb.le hν_prob
      hν_meas hf_meas hf_bdd (fun p x ↦ abs_mixturePredictor_le_of_bdd (ρ := γ p) hb.le hf_bdd x)
      measurable_id hg₀_meas1 hg₀_meas2
  have hW2_meas : Measurable (fun p ↦ transductiveNormSup β
      (transductiveLocalizedPrior β π f p) f (mixturePredictor f (γ p)) p) :=
    measurable_transductiveNormSup_family hn hβ.le hν_prob hν_meas hf_meas hf_bdd
      (fun p x ↦ abs_mixturePredictor_le_of_bdd (ρ := γ p) hb.le hf_bdd x)
      measurable_id hg₀_meas1 hg₀_meas2
  have h_condA : 16 * b ^ 2 * ((5 / 3 : ℝ) * β) ^ 2 ≤ (n : ℝ) * (β / 12) := by
    have hmul : β * (576 * b ^ 2) = (n : ℝ) := div_mul_cancel₀ _ (by positivity)
    have : 16 * b ^ 2 * ((5 / 3 : ℝ) * β) ^ 2 = (β / 12) * ((1600 / 3 : ℝ) * b ^ 2 * β) := by ring
    rw [this, mul_comm (n : ℝ) (β / 12)]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg b, hmul]) (by positivity)
  have h_condB : 6 * b ^ 2 * β ≤ (n : ℝ) := by
    have hmul : β * (576 * b ^ 2) = (n : ℝ) := div_mul_cancel₀ _ (by positivity)
    nlinarith [sq_nonneg b]
  refine ⟨?_, ?_, ?_⟩
  · -- Tail for W₁:
    let E : Set ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :=
      {p | (∀ i, |(p.1 i).2| ≤ b) ∧ (∀ i, |(p.2 i).2| ≤ b)}
    have hE_eq : E = (⋂ i, {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) | |(p.1 i).2| ≤ b}) ∩
        ⋂ i, {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) | |(p.2 i).2| ≤ b} := by
      ext p; simp [E]
    have hE_meas : MeasurableSet E := by
      rw [hE_eq]
      exact (MeasurableSet.iInter fun i ↦ measurableSet_le
        (continuous_abs.measurable.comp
          (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)))
        measurable_const).inter
        (MeasurableSet.iInter fun i ↦ measurableSet_le
          (continuous_abs.measurable.comp
            (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)))
          measurable_const)
    have hE_ae : ∀ᵐ ω ∂μ, splitSampleZ Z ω ∈ E := by
      filter_upwards [ae_forall_abs_snd_le_Z hP_Y hZ_law] with ω hω
      exact ⟨fun i ↦ by simpa using hω ⟨i.1, by omega⟩,
        fun i ↦ by simpa using hω ⟨n + i.1, by omega⟩⟩
    let C : ℝ := ((5 / 3 : ℝ) * β) * (2 * (4 * b ^ 2) + 2 * (4 * b ^ 2)) + (β / 12) * (8 * b ^ 2)
    have hW1_bdd (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (hp : p ∈ E) :
        |twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12)
          (transductiveLocalizedPrior β π f p) f (mixturePredictor f (γ p)) p| ≤ C := by
      have := hν_prob p; have := hγ_prob p
      have h_g0 := abs_mixturePredictor_le_of_bdd (ρ := γ p) hb.le hf_bdd
      have hR_le (X : Fin n → 𝒳) (Y : Fin n → ℝ) (hY : ∀ i, |Y i| ≤ b) {g : 𝒳 → ℝ}
          (hg : ∀ x, |g x| ≤ b) : empiricalRisk X Y g ≤ 4 * b ^ 2 :=
        empiricalRisk_le_four_mul_sq_of_bdd hn X hY hg
      rw [abs_le]; constructor
      · have hle := le_twoSamplePacBayesSup (κ₁ := (5 / 3 : ℝ) * β) (κ₂ := β / 12)
          (by positivity) (by positivity) hb.le (transductiveLocalizedPrior β π f p)
          (transductiveLocalizedPrior β π f p) (by simp) hf_bdd
          (g₀ := mixturePredictor f (γ p)) p
        have hV_le : ∫ θ, (empiricalNormSq (fun i ↦ (p.1 i).1)
            (fun x ↦ f θ x - mixturePredictor f (γ p) x) +
            empiricalNormSq (fun i ↦ (p.2 i).1)
              (fun x ↦ f θ x - mixturePredictor f (γ p) x))
            ∂(transductiveLocalizedPrior β π f p) ≤ 8 * b ^ 2 := by
          refine (integral_mono
            ((integrable_empiricalNormSq_sub_of_bdd hn _ (fun i ↦ hf_x _) hf_bdd h_g0).add
              (integrable_empiricalNormSq_sub_of_bdd hn _ (fun i ↦ hf_x _) hf_bdd h_g0))
            (integrable_const (8 * b ^ 2)) fun θ ↦ ?_).trans_eq (by simp)
          simp only [Pi.add_apply]
          linarith [empiricalNormSq_sub_le_four_mul_sq hn (fun i ↦ (p.1 i).1) (hf_bdd θ) h_g0,
            empiricalNormSq_sub_le_four_mul_sq hn (fun i ↦ (p.2 i).1) (hf_bdd θ) h_g0]
        rw [klDiv_self, ENNReal.toReal_zero, sub_zero] at hle
        have h1 := hR_le (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) hp.1
          (abs_mixturePredictor_le_of_bdd (ρ := transductiveLocalizedPrior β π f p) hb.le hf_bdd)
        have h2 := hR_le (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) hp.2 h_g0
        dsimp only [C]
        nlinarith [empiricalRisk_nonneg (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)
            (mixturePredictor f (transductiveLocalizedPrior β π f p)),
          empiricalRisk_nonneg (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2)
            (mixturePredictor f (γ p))]
      · have : Nonempty {ρ : Measure Θ // IsProbabilityMeasure ρ ∧
            klDiv ρ (transductiveLocalizedPrior β π f p) ≠ ⊤} :=
          ⟨⟨transductiveLocalizedPrior β π f p, hν_prob p, by simp⟩⟩
        rw [twoSamplePacBayesSup_def]
        refine ciSup_le fun ρ ↦ ?_
        have : IsProbabilityMeasure ρ.1 := ρ.2.1
        have h1 := hR_le (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) hp.2
          (abs_mixturePredictor_le_of_bdd (ρ := ρ.1) hb.le hf_bdd)
        have h2 := hR_le (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) hp.1 h_g0
        have hV_nn : 0 ≤ (β / 12) * ∫ θ, (empiricalNormSq (fun i ↦ (p.1 i).1)
            (fun x ↦ f θ x - mixturePredictor f (γ p) x) +
            empiricalNormSq (fun i ↦ (p.2 i).1)
              (fun x ↦ f θ x - mixturePredictor f (γ p) x)) ∂ρ.1 :=
          mul_nonneg (by positivity) (integral_nonneg fun _ ↦
            add_nonneg (empiricalNormSq_nonneg _ _) (empiricalNormSq_nonneg _ _))
        dsimp only [C]
        nlinarith [empiricalRisk_nonneg (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2)
            (mixturePredictor f ρ.1),
          empiricalRisk_nonneg (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)
            (mixturePredictor f (γ p)),
          ENNReal.toReal_nonneg (a := klDiv ρ.1 (transductiveLocalizedPrior β π f p))]
    let F : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ := E.indicator fun p ↦
      Real.exp (twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12)
        (transductiveLocalizedPrior β π f p) f (mixturePredictor f (γ p)) p)
    have hF_meas : Measurable F := hW1_meas.exp.indicator hE_meas
    have hF_int : Integrable F (μn.prod μn) :=
      Integrable.of_bound hF_meas.aestronglyMeasurable (Real.exp C) (.of_forall fun p ↦ by
        dsimp only [F]
        by_cases hp : p ∈ E
        · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hW1_bdd p hp))
        · rw [Set.indicator_of_notMem hp, norm_zero]; exact (Real.exp_pos _).le)
    have h_mgf_pi : ∫ p, F p ∂(μn.prod μn) ≤ 1 := by
      rw [integral_eq_avg_coordSwap P hF_int]
      refine (integral_mono ((integrable_finsetSum Finset.univ fun ε _ ↦
        (measurePreserving_coordSwap P ε).hasLaw.integrable_comp hF_int).const_mul _)
        (integrable_const 1) fun p ↦ ?_).trans_eq (by simp)
      dsimp only [Function.comp_apply]
      by_cases hp : p ∈ E
      · have hp_swap (ε : Fin n → Bool) : coordSwap ε p ∈ E := by
          refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> cases hc : ε i
          · rw [coordSwap_fst, hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hp.2 i
          · rw [coordSwap_fst, hc]; simp only [↓reduceIte]; exact hp.1 i
          · rw [coordSwap_snd, hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hp.1 i
          · rw [coordSwap_snd, hc]; simp only [↓reduceIte]; exact hp.2 i
        have hF_eq (ε : Fin n → Bool) :
            F (coordSwap ε p) = Real.exp (twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12)
              (transductiveLocalizedPrior β π f p) f (mixturePredictor f (γ p))
              (coordSwap ε p)) := by
          dsimp only [F]
          rw [Set.indicator_of_mem (hp_swap ε),
            transductiveLocalizedPrior_coordSwap β π f ε p (hπ_swap ε p), hγ_swap ε p]
        rw [Finset.sum_congr rfl fun ε _ ↦ hF_eq ε]
        have := hν_prob p; have := hγ_prob p
        exact twoSamplePacBayesSup_swap_mgf_le_one hn (κ₁ := (5 / 3 : ℝ) * β) (κ₂ := β / 12)
          (by positivity) (by positivity) hb.le h_condA (transductiveLocalizedPrior β π f p)
          hf_x hf_bdd (abs_mixturePredictor_le_of_bdd (ρ := γ p) hb.le hf_bdd) p hp.1 hp.2
      · have hF_zero (ε : Fin n → Bool) : F (coordSwap ε p) = 0 := by
          refine Set.indicator_of_notMem (fun hmem ↦ hp ?_) _
          have hq : coordSwap ε (coordSwap ε p) ∈ E := by
            refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> cases hc : ε i
            · rw [coordSwap_fst, hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hmem.2 i
            · rw [coordSwap_fst, hc]; simp only [↓reduceIte]; exact hmem.1 i
            · rw [coordSwap_snd, hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hmem.1 i
            · rw [coordSwap_snd, hc]; simp only [↓reduceIte]; exact hmem.2 i
          rwa [coordSwap_involutive] at hq
        simp [hF_zero]
    have hF_lint : ∫⁻ p, ENNReal.ofReal (F p) ∂(μn.prod μn) ≤ 1 := by
      have hF_nn : ∀ p, 0 ≤ F p := fun p ↦ by
        dsimp only [F]; by_cases hp : p ∈ E
        · rw [Set.indicator_of_mem hp]; exact (Real.exp_pos _).le
        · rw [Set.indicator_of_notMem hp]
      rw [← ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall hF_nn)]
      exact ENNReal.ofReal_le_one.mpr h_mgf_pi
    have hF_markov : (μn.prod μn) {p ∈ E | Real.log (3 / δ) < twoSamplePacBayesSup
        ((5 / 3 : ℝ) * β) (β / 12) (transductiveLocalizedPrior β π f p) f
        (mixturePredictor f (γ p)) p} ≤ ENNReal.ofReal (δ / 3) := by
      let η : ℝ := δ / 3; have hη0 : 0 < η := by positivity
      have hsub : {p ∈ E | Real.log (3 / δ) < twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12)
          (transductiveLocalizedPrior β π f p) f (mixturePredictor f (γ p)) p} ⊆
          {p | ENNReal.ofReal η⁻¹ ≤ ENNReal.ofReal (F p)} := by
        rintro p ⟨hpE, hp⟩; rw [Set.mem_ofPred]; dsimp only [F]; rw [Set.indicator_of_mem hpE]
        have hexp := Real.exp_lt_exp.mpr hp
        rw [show (3 / δ : ℝ) = η⁻¹ by dsimp only [η]; ring,
          Real.exp_log (inv_pos.mpr hη0)] at hexp
        exact ENNReal.ofReal_le_ofReal hexp.le
      have hm := (mul_le_mul_of_nonneg_left (measure_mono hsub)
        (zero_le (a := ENNReal.ofReal η⁻¹))).trans
        ((mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable
          (ENNReal.ofReal η⁻¹) (μ := μn.prod μn)).trans hF_lint)
      have hm2 := mul_le_mul_of_nonneg_left hm (zero_le (a := ENNReal.ofReal η))
      rwa [← mul_assoc, ← ENNReal.ofReal_mul hη0.le, mul_inv_cancel₀ hη0.ne',
        ENNReal.ofReal_one, one_mul, mul_one] at hm2
    have hS_meas : MeasurableSet {p ∈ E | Real.log (3 / δ) < twoSamplePacBayesSup
        ((5 / 3 : ℝ) * β) (β / 12) (transductiveLocalizedPrior β π f p) f
        (mixturePredictor f (γ p)) p} :=
      hE_meas.inter (measurableSet_lt measurable_const hW1_meas)
    have hsub_ω : {ω | twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12)
          (transductiveLocalizedPrior β π f (splitSampleZ Z ω)) f
          (mixturePredictor f (γ (splitSampleZ Z ω))) (splitSampleZ Z ω) ≤
          Real.log (3 / δ)}ᶜ ⊆
        {ω | splitSampleZ Z ω ∈ {p ∈ E | Real.log (3 / δ) < twoSamplePacBayesSup
          ((5 / 3 : ℝ) * β) (β / 12) (transductiveLocalizedPrior β π f p) f
          (mixturePredictor f (γ p)) p}} ∪ {ω | splitSampleZ Z ω ∉ E} := by
      intro ω hω; rw [Set.mem_compl_iff, Set.mem_ofPred, not_le] at hω
      by_cases hE : splitSampleZ Z ω ∈ E
      · exact Or.inl ⟨hE, hω⟩
      · exact Or.inr hE
    refine (measure_mono hsub_ω).trans ((measure_union_le _ _).trans ?_)
    rw [ae_iff.mp hE_ae, add_zero]
    change μ (splitSampleZ Z ⁻¹' {p ∈ E | Real.log (3 / δ) < twoSamplePacBayesSup ((5 / 3 : ℝ) * β)
      (β / 12) (transductiveLocalizedPrior β π f p) f (mixturePredictor f (γ p)) p}) ≤ _
    rw [← Measure.map_apply_of_aemeasurable hsplit.aemeasurable hS_meas, hsplit.map_eq]
    exact hF_markov
  · -- Tail for W₂:
    have hW2_bdd (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
        |transductiveNormSup β (transductiveLocalizedPrior β π f p) f
          (mixturePredictor f (γ p)) p| ≤ (8 / 3 : ℝ) * β * b ^ 2 := by
      have := hν_prob p; have := hγ_prob p
      have h_g0 := abs_mixturePredictor_le_of_bdd (ρ := γ p) hb.le hf_bdd
      rw [transductiveNormSup_eq_log_integral_exp hn _ hf_x hf_bdd h_g0 p]
      let ψ : Θ → ℝ := fun θ ↦
        (β / 2 : ℝ) * (empiricalNormSq (fun i ↦ (p.2 i).1)
            (fun x ↦ f θ x - mixturePredictor f (γ p) x) -
            empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - mixturePredictor f (γ p) x)) -
          (β / 12 : ℝ) * (empiricalNormSq (fun i ↦ (p.1 i).1)
              (fun x ↦ f θ x - mixturePredictor f (γ p) x) +
            empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - mixturePredictor f (γ p) x))
      have hψ_meas : Measurable ψ :=
        (((measurable_empiricalNormSq_sub (fun i ↦ hf_x _) _).sub
            (measurable_empiricalNormSq_sub (fun i ↦ hf_x _) _)).const_mul (β / 2)).sub
          (((measurable_empiricalNormSq_sub (fun i ↦ hf_x _) _).add
            (measurable_empiricalNormSq_sub (fun i ↦ hf_x _) _)).const_mul (β / 12))
      have hψ_bdd : ∀ θ, |ψ θ| ≤ (8 / 3 : ℝ) * β * b ^ 2 := fun θ ↦ by
        have h1 := empiricalNormSq_nonneg (fun i ↦ (p.1 i).1)
          (fun x ↦ f θ x - mixturePredictor f (γ p) x)
        have h2 := empiricalNormSq_nonneg (fun i ↦ (p.2 i).1)
          (fun x ↦ f θ x - mixturePredictor f (γ p) x)
        have hb1 := empiricalNormSq_sub_le_four_mul_sq hn (fun i ↦ (p.1 i).1) (hf_bdd θ) h_g0
        have hb2 := empiricalNormSq_sub_le_four_mul_sq hn (fun i ↦ (p.2 i).1) (hf_bdd θ) h_g0
        dsimp only [ψ]; rw [abs_le]; constructor <;> nlinarith
      exact abs_log_integral_exp_le (integrable_exp_of_abs_le hψ_meas.aemeasurable hψ_bdd) hψ_bdd
    have hW2_int : Integrable (fun p ↦ Real.exp (transductiveNormSup β
        (transductiveLocalizedPrior β π f p) f (mixturePredictor f (γ p)) p)) (μn.prod μn) :=
      integrable_exp_of_abs_le hW2_meas.aemeasurable hW2_bdd
    have h_mgf : ∫ ω, Real.exp (transductiveNormSup β
        (transductiveLocalizedPrior β π f (splitSampleZ Z ω)) f
        (mixturePredictor f (γ (splitSampleZ Z ω))) (splitSampleZ Z ω)) ∂μ ≤ 1 := by
      rw [show (fun ω ↦ Real.exp (transductiveNormSup β
            (transductiveLocalizedPrior β π f (splitSampleZ Z ω)) f
            (mixturePredictor f (γ (splitSampleZ Z ω))) (splitSampleZ Z ω))) =
          (fun p ↦ Real.exp (transductiveNormSup β (transductiveLocalizedPrior β π f p) f
            (mixturePredictor f (γ p)) p)) ∘ splitSampleZ Z from rfl,
        hsplit.integral_comp hW2_meas.exp.aestronglyMeasurable,
        integral_eq_avg_coordSwap P hW2_int]
      refine (integral_mono ((integrable_finsetSum Finset.univ fun ε _ ↦
        (measurePreserving_coordSwap P ε).hasLaw.integrable_comp hW2_int).const_mul _)
        (integrable_const 1) fun p ↦ ?_).trans_eq (by simp)
      dsimp only [Function.comp_apply]
      have h_eq (ε : Fin n → Bool) :
          Real.exp (transductiveNormSup β
              (transductiveLocalizedPrior β π f (coordSwap ε p)) f
              (mixturePredictor f (γ (coordSwap ε p))) (coordSwap ε p)) =
            Real.exp (transductiveNormSup β (transductiveLocalizedPrior β π f p) f
              (mixturePredictor f (γ p)) (coordSwap ε p)) := by
        rw [transductiveLocalizedPrior_coordSwap β π f ε p (hπ_swap ε p), hγ_swap ε p]
      rw [Finset.sum_congr rfl fun ε _ ↦ h_eq ε]
      have := hν_prob p; have := hγ_prob p
      exact transductiveNormSup_swap_mgf_le_one hn hβ.le h_condB _ hf_x hf_bdd
        (abs_mixturePredictor_le_of_bdd (ρ := γ p) hb.le hf_bdd) p
    have hWω_aem : AEMeasurable (fun ω ↦ transductiveNormSup β
        (transductiveLocalizedPrior β π f (splitSampleZ Z ω)) f
        (mixturePredictor f (γ (splitSampleZ Z ω))) (splitSampleZ Z ω)) μ :=
      hW2_meas.comp_aemeasurable hsplit.aemeasurable
    have hmarkov := prob_le_of_mgf_le_one hWω_aem
      (integrable_exp_of_abs_le hWω_aem fun _ ↦ hW2_bdd _) h_mgf (η := δ / 3) (by positivity)
    rw [show 1 / (δ / 3) = 3 / δ by ring] at hmarkov
    refine (measure_mono fun ω hω ↦ ?_).trans hmarkov
    rw [Set.mem_compl_iff, Set.mem_ofPred, not_le] at hω; exact hω
  · -- Tail for W₃:
    let h : ℝ := 1 / (6 * b ^ 2)
    have hh_pos : 0 < h := by positivity
    have hV_meas (X : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Fin n → 𝒳)
        (hX : ∀ i, Measurable (fun p ↦ X p i)) :
        Measurable (fun p ↦ empiricalVariance (X p) f (γ p)) := by
      have h_sub (i : Fin n) : Measurable (fun p ↦ ∫ θ, (f θ (X p i) -
          mixturePredictor f (γ p) (X p i)) ^ 2 ∂(γ p)) := by
        let G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞ := fun p θ ↦
          ENNReal.ofReal ((f θ (X p i) - mixturePredictor f (γ p) (X p i)) ^ 2)
        have hG_meas : Measurable (Function.uncurry G) :=
          ENNReal.measurable_ofReal.comp (((hf_meas.comp (measurable_snd.prodMk
            ((hX i).comp measurable_fst))).sub
            ((measurable_mixturePredictor_apply_family hγ_prob hγ_meas hf_meas hf_bdd
              (hX i)).comp measurable_fst)).pow_const 2)
        have h_eq : (fun p ↦ ∫ θ, (f θ (X p i) - mixturePredictor f (γ p) (X p i)) ^ 2 ∂(γ p)) =
            fun p ↦ (∫⁻ θ, G p θ ∂(γ p)).toReal := by
          ext p; have := hγ_prob p
          have h_bdd := abs_mixturePredictor_le_of_bdd (ρ := γ p) hb.le hf_bdd
          have hint : Integrable (fun θ ↦ (f θ (X p i) -
              mixturePredictor f (γ p) (X p i)) ^ 2) (γ p) :=
            Integrable.of_bound
              (((hf_x (X p i)).sub measurable_const).pow_const 2).aestronglyMeasurable
              (4 * b ^ 2) (.of_forall fun θ ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                exact sq_sub_le_four_sq (hf_bdd θ _) (h_bdd _))
          rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
        rw [h_eq]; exact ENNReal.measurable_toReal.comp (hγ_meas G hG_meas)
      have h_eq : (fun p ↦ empiricalVariance (X p) f (γ p)) =
          fun p ↦ (∑ i : Fin n, ∫ θ, (f θ (X p i) -
            mixturePredictor f (γ p) (X p i)) ^ 2 ∂(γ p)) / (n : ℝ) := by
        ext p; have := hγ_prob p
        have h_bdd := abs_mixturePredictor_le_of_bdd (ρ := γ p) hb.le hf_bdd
        rw [empiricalVariance_def]; simp_rw [empiricalNormSq_def, integral_div]
        congr 1
        refine integral_finsetSum Finset.univ fun i _ ↦ ?_
        exact Integrable.of_bound
          (((hf_x (X p i)).sub measurable_const).pow_const 2).aestronglyMeasurable (4 * b ^ 2)
          (.of_forall fun θ ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact sq_sub_le_four_sq (hf_bdd θ _) (h_bdd _))
      rw [h_eq]; exact (Finset.measurable_sum Finset.univ fun i _ ↦ h_sub i).div measurable_const
    have hW3_meas : Measurable (transductiveVarTerm3 f γ) := by
      rw [show transductiveVarTerm3 f γ =
          (fun p ↦ (1 / 2 : ℝ) * empiricalVariance (fun i ↦ (p.1 i).1) f (γ p)) -
            (fun p ↦ empiricalVariance (fun i ↦ (p.2 i).1) f (γ p)) from
        funext (transductiveVarTerm3_def f γ)]
      exact ((hV_meas (fun p i ↦ (p.1 i).1) hp1_x).const_mul (1 / 2)).sub
        (hV_meas (fun p i ↦ (p.2 i).1) hp2_x)
    have hV_le (X : Fin n → 𝒳) (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
        empiricalVariance X f (γ p) ≤ 4 * b ^ 2 := by
      have := hγ_prob p
      have h_bdd := abs_mixturePredictor_le_of_bdd (ρ := γ p) hb.le hf_bdd
      rw [empiricalVariance_def]
      refine (integral_mono
        (integrable_empiricalNormSq_sub_of_bdd hn X (fun i ↦ hf_x _) hf_bdd h_bdd)
        (integrable_const (4 * b ^ 2)) fun θ ↦
          empiricalNormSq_sub_le_four_mul_sq hn X (hf_bdd θ) h_bdd).trans_eq (by simp)
    have hW3_bdd (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
        |h * (n : ℝ) * transductiveVarTerm3 f γ p| ≤ h * (n : ℝ) * (6 * b ^ 2) := by
      rw [transductiveVarTerm3_def, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1_nn : 0 ≤ empiricalVariance (fun i ↦ (p.1 i).1) f (γ p) :=
        empiricalVariance_nonneg _ _ _
      have h2_nn : 0 ≤ empiricalVariance (fun i ↦ (p.2 i).1) f (γ p) :=
        empiricalVariance_nonneg _ _ _
      have h1_le := hV_le (fun i ↦ (p.1 i).1) p
      have h2_le := hV_le (fun i ↦ (p.2 i).1) p
      rw [abs_le]; constructor <;> nlinarith
    have hW3_int : Integrable
        (fun p ↦ Real.exp (h * (n : ℝ) * transductiveVarTerm3 f γ p)) (μn.prod μn) :=
      integrable_exp_of_abs_le (hW3_meas.const_mul _).aemeasurable hW3_bdd
    have h_mgf : ∫ ω, Real.exp
        (h * (n : ℝ) * transductiveVarTerm3 f γ (splitSampleZ Z ω)) ∂μ ≤ 1 := by
      rw [show (fun ω ↦ Real.exp (h * (n : ℝ) * transductiveVarTerm3 f γ (splitSampleZ Z ω))) =
          (fun p ↦ Real.exp (h * (n : ℝ) * transductiveVarTerm3 f γ p)) ∘ splitSampleZ Z from rfl,
        hsplit.integral_comp (hW3_meas.const_mul _).exp.aestronglyMeasurable,
        integral_eq_avg_coordSwap P hW3_int]
      refine (integral_mono ((integrable_finsetSum Finset.univ fun ε _ ↦
        (measurePreserving_coordSwap P ε).hasLaw.integrable_comp hW3_int).const_mul _)
        (integrable_const 1) fun p ↦ ?_).trans_eq (by simp)
      dsimp only [Function.comp_apply]
      have := hγ_prob p
      have h_bdd := abs_mixturePredictor_le_of_bdd (ρ := γ p) hb.le hf_bdd
      let g (x : 𝒳) : ℝ := ∫ θ, (f θ x - mixturePredictor f (γ p) x) ^ 2 ∂(γ p)
      have hg_nn (x : 𝒳) : 0 ≤ g x := integral_nonneg fun _ ↦ sq_nonneg _
      have hg_le (x : 𝒳) : g x ≤ 4 * b ^ 2 := by
        have hint : Integrable (fun θ ↦ (f θ x - mixturePredictor f (γ p) x) ^ 2) (γ p) :=
          Integrable.of_bound
            (((hf_x x).sub measurable_const).pow_const 2).aestronglyMeasurable (4 * b ^ 2)
            (.of_forall fun θ ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact sq_sub_le_four_sq (hf_bdd θ x) (h_bdd x))
        exact (integral_mono hint (integrable_const (4 * b ^ 2)) fun θ ↦
          sq_sub_le_four_sq (hf_bdd θ x) (h_bdd x)).trans_eq (by simp)
      have h_ev (X : Fin n → 𝒳) :
          empiricalVariance X f (γ p) = (∑ i : Fin n, g (X i)) / (n : ℝ) := by
        rw [empiricalVariance_def]; simp_rw [empiricalNormSq_def, integral_div]
        congr 1
        refine integral_finsetSum Finset.univ fun i _ ↦ ?_
        exact Integrable.of_bound
          (((hf_x (X i)).sub measurable_const).pow_const 2).aestronglyMeasurable (4 * b ^ 2)
          (.of_forall fun θ ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact sq_sub_le_four_sq (hf_bdd θ _) (h_bdd _))
      let u₁ (i : Fin n) : ℝ := g (p.1 i).1
      let u₂ (i : Fin n) : ℝ := g (p.2 i).1
      let c (i : Fin n) : ℝ := (3 * h / 4 : ℝ) * (u₁ i - u₂ i)
      let pen : ℝ := (h / 4 : ℝ) * ∑ i : Fin n, (u₁ i + u₂ i)
      have h_split (ε : Fin n → Bool) :
          Real.exp (h * (n : ℝ) * transductiveVarTerm3 f γ (coordSwap ε p)) =
            Real.exp (-pen) * Real.exp (∑ i : Fin n, rademacherSign (ε i) * c i) := by
        rw [← Real.exp_add]; congr 1
        rw [transductiveVarTerm3_def, hγ_swap ε p, h_ev, h_ev]
        have h1 : h * (n : ℝ) * ((1 / 2 : ℝ) *
              ((∑ i : Fin n, g ((coordSwap ε p).1 i).1) / (n : ℝ)) -
              (∑ i : Fin n, g ((coordSwap ε p).2 i).1) / (n : ℝ)) =
            ∑ i : Fin n, (h * ((1 / 2 : ℝ) * g ((coordSwap ε p).1 i).1 -
              g ((coordSwap ε p).2 i).1)) := by
          have hL : h * (n : ℝ) * ((1 / 2 : ℝ) *
                ((∑ i : Fin n, g ((coordSwap ε p).1 i).1) / (n : ℝ))) =
              ∑ i : Fin n, h * ((1 / 2 : ℝ) * g ((coordSwap ε p).1 i).1) := by
            rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            field_simp [hn_pos.ne']
          have hR : h * (n : ℝ) * ((∑ i : Fin n, g ((coordSwap ε p).2 i).1) / (n : ℝ)) =
              ∑ i : Fin n, h * g ((coordSwap ε p).2 i).1 := by
            rw [Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            field_simp [hn_pos.ne']
          rw [mul_sub, hL, hR, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1]; dsimp only [pen, c]
        rw [← neg_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [u₁, u₂]
        cases hc : ε i
        · simp [coordSwap_fst, coordSwap_snd, hc, rademacherSign_def]; ring
        · simp [coordSwap_fst, coordSwap_snd, hc, rademacherSign_def]; ring
      rw [Finset.sum_congr rfl fun ε _ ↦ h_split ε, ← Finset.mul_sum]
      rw [show (1 / 2 ^ n : ℝ) * (Real.exp (-pen) *
          ∑ ε : Fin n → Bool, Real.exp (∑ i : Fin n, rademacherSign (ε i) * c i)) =
          Real.exp (-pen) * ((1 / 2 ^ n : ℝ) *
            ∑ ε : Fin n → Bool, Real.exp (∑ i : Fin n, rademacherSign (ε i) * c i)) by ring]
      refine (mul_le_mul_of_nonneg_left (sum_exp_rademacherSign_le c) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have hterm (i : Fin n) : (1 / 2 : ℝ) * (c i) ^ 2 ≤ (h / 4 : ℝ) * (u₁ i + u₂ i) := by
        have h1_nn := hg_nn (p.1 i).1; have h2_nn := hg_nn (p.2 i).1
        have h1_le := hg_le (p.1 i).1; have h2_le := hg_le (p.2 i).1
        have hdiff_sq : (u₁ i - u₂ i) ^ 2 ≤ (4 * b ^ 2) * (u₁ i + u₂ i) := by
          have ha : |u₁ i - u₂ i| ≤ u₁ i + u₂ i := by rw [abs_le]; constructor <;> linarith
          have hb' : |u₁ i - u₂ i| ≤ 4 * b ^ 2 := by rw [abs_le]; constructor <;> linarith
          have hm := mul_le_mul hb' ha (abs_nonneg _) (by positivity)
          rw [← sq, sq_abs] at hm; exact hm
        have hc_sq : (1 / 2 : ℝ) * (c i) ^ 2 = (9 * h ^ 2 / 32) * (u₁ i - u₂ i) ^ 2 := by
          dsimp only [c]; ring
        have h_hb : (9 * h ^ 2 / 32) * (4 * b ^ 2) ≤ h / 4 := by
          dsimp only [h]; field_simp [hb.ne']; norm_num
        calc (1 / 2 : ℝ) * (c i) ^ 2
            ≤ (9 * h ^ 2 / 32) * ((4 * b ^ 2) * (u₁ i + u₂ i)) := by
              rw [hc_sq]; exact mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
          _ = ((9 * h ^ 2 / 32) * (4 * b ^ 2)) * (u₁ i + u₂ i) := by ring
          _ ≤ (h / 4 : ℝ) * (u₁ i + u₂ i) :=
              mul_le_mul_of_nonneg_right h_hb (by linarith)
      have hsum : (1 / 2 : ℝ) * ∑ i : Fin n, (c i) ^ 2 ≤ pen := by
        dsimp only [pen]; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hterm i
      linarith
    have hWω_aem :
        AEMeasurable (fun ω ↦ h * (n : ℝ) * transductiveVarTerm3 f γ (splitSampleZ Z ω)) μ :=
      (hW3_meas.const_mul _).comp_aemeasurable hsplit.aemeasurable
    have hmarkov := prob_le_of_mgf_le_one hWω_aem
      (integrable_exp_of_abs_le hWω_aem fun _ ↦ hW3_bdd _) h_mgf (η := δ / 3) (by positivity)
    rw [show 1 / (δ / 3) = 3 / δ by ring] at hmarkov
    refine (measure_mono fun ω hω ↦ ?_).trans hmarkov
    rw [Set.mem_compl_iff, Set.mem_ofPred, not_le] at hω
    rw [Set.mem_ofPred]
    have hmul := mul_lt_mul_of_pos_left hω (show 0 < h * (n : ℝ) by positivity)
    have h_eq : h * (n : ℝ) * (6 * b ^ 2 * Real.log (3 / δ) / (n : ℝ)) = Real.log (3 / δ) := by
      dsimp only [h]; field_simp [hn_pos.ne', hb.ne']
    linarith

/-- **Theorem 5 (Swap-invariant $\gamma$ variance form, Appendix A.6)**: when both $\pi$ and
$\gamma$ are pairwise
coordinate-swap-invariant measurable probability kernels with $D_{\mathrm{KL}}(\gamma_p, \pi_p)
\neq \top$, with probability at least $1 - \delta$,
$R'_n(\hat{f}_Q) \le R'_n(f_\gamma) + \frac{3}{4}V'_n(\gamma) +
\frac{864 b^2}{n} D_{\mathrm{KL}}(\gamma, \nu_p) + \frac{870 b^2 \log(3/\delta)}{n}$
(matching the exact $\frac{3}{2\beta} = \frac{864 b^2}{n}$ coefficient and correcting the
missing $b$ factor in the Term 3 remainder bound of Appendix A.6 line 2885). -/
theorem exchangable_priors_transductive_variance_invariant {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) {b : ℝ} (hb : 0 < b) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin (2 * n) → Ω → 𝒳 × ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {π γ : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ}
    (hπ_prob : ∀ p, IsProbabilityMeasure (π p))
    (hπ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p)))
    (hπ_swap : ∀ ε p, π (coordSwap ε p) = π p)
    (hγ_prob : ∀ p, IsProbabilityMeasure (γ p))
    (hγ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(γ p)))
    (hγ_swap : ∀ ε p, γ (coordSwap ε p) = γ p)
    (hkl_γ : ∀ p, klDiv (γ p) (π p) ≠ ⊤)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let β : ℝ := (n : ℝ) / (576 * b ^ 2)
    ENNReal.ofReal (1 - δ) ≤ μ {ω |
      let p := splitSampleZ Z ω
      let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
      let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
      let ν := transductiveLocalizedPrior β π f p
      empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) ≤
        empiricalRisk X₂ Y₂ (mixturePredictor f (γ p)) +
          (3 / 4 : ℝ) * empiricalVariance X₂ f (γ p) +
          (864 * b ^ 2 / (n : ℝ)) * (klDiv (γ p) ν).toReal +
          870 * b ^ 2 * Real.log (3 / δ) / (n : ℝ)} := by
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set β : ℝ := (n : ℝ) / (576 * b ^ 2)
  have hβ : 0 < β := by positivity
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  obtain ⟨ht1, ht2, ht3⟩ := compl_pointwise_swap_le hn hb hP_Y hZ_indep hZ_law
    hπ_prob hπ_meas hπ_swap hγ_prob hγ_meas hγ_swap hf_meas hf_bdd hδ0
  let W₁ : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ := fun p ↦
    twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12) (transductiveLocalizedPrior β π f p) f
      (mixturePredictor f (γ p)) p
  let W₂ : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ := fun p ↦
    transductiveNormSup β (transductiveLocalizedPrior β π f p) f
      (mixturePredictor f (γ p)) p
  let W₃ : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ := transductiveVarTerm3 f γ
  let G1 : Set Ω := {ω | W₁ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}
  let G2 : Set Ω := {ω | W₂ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}
  let G3 : Set Ω := {ω | W₃ (splitSampleZ Z ω) ≤ 6 * b ^ 2 * Real.log (3 / δ) / (n : ℝ)}
  let G : Set Ω := {ω |
    let p := splitSampleZ Z ω
    let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
    let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
    let ν := transductiveLocalizedPrior β π f p
    empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) ≤
      empiricalRisk X₂ Y₂ (mixturePredictor f (γ p)) +
        (3 / 4 : ℝ) * empiricalVariance X₂ f (γ p) +
        (864 * b ^ 2 / (n : ℝ)) * (klDiv (γ p) ν).toReal +
        870 * b ^ 2 * Real.log (3 / δ) / (n : ℝ)}
  have hGc_sub : Gᶜ ⊆ G1ᶜ ∪ (G2ᶜ ∪ G3ᶜ) := by
    intro ω hω; rw [Set.mem_compl_iff] at hω; dsimp only [G] at hω
    rw [Set.mem_ofPred, not_le] at hω
    by_cases h1 : ω ∈ G1
    · by_cases h2 : ω ∈ G2
      · by_cases h3 : ω ∈ G3
        · exfalso; dsimp only [G1, G2, G3] at h1 h2 h3; rw [Set.mem_ofPred] at h1 h2 h3
          dsimp only [W₁, W₂, W₃] at h1 h2 h3
          have := hπ_prob (splitSampleZ Z ω); have := hγ_prob (splitSampleZ Z ω)
          have hdec := transductive_pointwise_variance_decomp_le hn hβ hb.le π
            (splitSampleZ Z ω) (hkl_γ (splitSampleZ Z ω)) hf_x hf_bdd
          dsimp only at hdec
          have h32b : (3 / (2 * β)) = 864 * b ^ 2 / (n : ℝ) := by
            dsimp only [β]; field_simp [hn_pos.ne', hb.ne']; ring
          have hrem : (3 / (4 * β)) * Real.log (3 / δ) + (3 / (4 * β)) * Real.log (3 / δ) +
              6 * b ^ 2 * Real.log (3 / δ) / (n : ℝ) =
              870 * b ^ 2 * Real.log (3 / δ) / (n : ℝ) := by
            dsimp only [β]; field_simp [hn_pos.ne', hb.ne']; ring
          rw [transductiveVarTerm3_def] at h3
          have hA' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (3 / (4 * β)) by positivity)
          have hB' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (3 / (4 * β)) by positivity)
          rw [h32b] at hdec
          rw [← hrem] at hω
          linarith
        · exact Or.inr (Or.inr h3)
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  have hGc_le : μ Gᶜ ≤ ENNReal.ofReal δ := by
    calc μ Gᶜ ≤ μ (G1ᶜ ∪ (G2ᶜ ∪ G3ᶜ)) := measure_mono hGc_sub
      _ ≤ μ G1ᶜ + (μ G2ᶜ + μ G3ᶜ) := (measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ ENNReal.ofReal (δ / 3) + (ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3)) :=
          add_le_add ht1 (add_le_add ht2 ht3)
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  exact ofReal_one_sub_le_of_compl_le hδ0.le hδ1.le hGc_le

/-- **Linear-form Theorem 5 for coordinate-swap-invariant comparison kernels $\gamma$**:
from $R'_n(f_\gamma) + \frac{3}{4}V'_n(\gamma) = \langle \gamma, R'_n\rangle -
\frac{1}{4}V'_n(\gamma) \le \langle \gamma, R'_n\rangle$,
`exchangable_priors_transductive_variance_invariant`
yields the literal linear-expectation RHS of Theorem 5 (`main.tex` line 1041) with the exact
$\frac{3}{2\beta} = \frac{864 b^2}{n}$ KL coefficient. -/
theorem exchangable_priors_transductive_linear_invariant {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) {b : ℝ} (hb : 0 < b) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin (2 * n) → Ω → 𝒳 × ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {π γ : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ}
    (hπ_prob : ∀ p, IsProbabilityMeasure (π p))
    (hπ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p)))
    (hπ_swap : ∀ ε p, π (coordSwap ε p) = π p)
    (hγ_prob : ∀ p, IsProbabilityMeasure (γ p))
    (hγ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(γ p)))
    (hγ_swap : ∀ ε p, γ (coordSwap ε p) = γ p)
    (hkl_γ : ∀ p, klDiv (γ p) (π p) ≠ ⊤)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let β : ℝ := (n : ℝ) / (576 * b ^ 2)
    ENNReal.ofReal (1 - δ) ≤ μ {ω |
      let p := splitSampleZ Z ω
      let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
      let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
      let ν := transductiveLocalizedPrior β π f p
      empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) ≤
        (∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂(γ p)) +
          (864 * b ^ 2 / (n : ℝ)) * (klDiv (γ p) ν).toReal +
          870 * b ^ 2 * Real.log (3 / δ) / (n : ℝ)} := by
  dsimp only
  have hbase := exchangable_priors_transductive_variance_invariant hn hb hP_Y hZ_indep hZ_law
    hπ_prob hπ_meas hπ_swap hγ_prob hγ_meas hγ_swap hkl_γ hf_meas hf_bdd hδ0 hδ1
  dsimp only at hbase
  refine hbase.trans (measure_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred] at hω ⊢
  have : IsProbabilityMeasure (γ (splitSampleZ Z ω)) := hγ_prob (splitSampleZ Z ω)
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  have hf_mem (i : Fin n) :
      MemLp (fun θ ↦ f θ ((splitSampleZ Z ω).2 i).1) 2 (γ (splitSampleZ Z ω)) :=
    MemLp.of_bound (hf_x _).aestronglyMeasurable b
      (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd _ _)
  have hvar := empiricalVariance_eq_sub (fun i ↦ ((splitSampleZ Z ω).2 i).1)
    (fun i ↦ ((splitSampleZ Z ω).2 i).2) f (γ (splitSampleZ Z ω)) hf_mem
  have hvar_nn : 0 ≤ empiricalVariance (fun i ↦ ((splitSampleZ Z ω).2 i).1) f
      (γ (splitSampleZ Z ω)) := empiricalVariance_nonneg _ _ _
  linarith

/-- **Fixed-comparison specialization of Theorem 5**: for any fixed probability measure $\gamma$
independent of the $2n$-sample (so $\gamma$ is trivially swap-invariant), the exact
$\frac{3}{2\beta} = \frac{864 b^2}{n}$ KL coefficient holds. -/
theorem exchangable_priors_transductive_fixed {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) {b : ℝ} (hb : 0 < b) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin (2 * n) → Ω → 𝒳 × ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ}
    (hπ_prob : ∀ p, IsProbabilityMeasure (π p))
    (hπ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p)))
    (hπ_swap : ∀ ε p, π (coordSwap ε p) = π p)
    (γ : Measure Θ) [IsProbabilityMeasure γ] (hkl_γ : ∀ p, klDiv γ (π p) ≠ ⊤)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let β : ℝ := (n : ℝ) / (576 * b ^ 2)
    ENNReal.ofReal (1 - δ) ≤ μ {ω |
      let p := splitSampleZ Z ω
      let ν := transductiveLocalizedPrior β π f p
      empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)
          (qAggEstimator β (π p) (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) f) ≤
        (∫ θ, empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f θ) ∂γ) +
          (864 * b ^ 2 / (n : ℝ)) * (klDiv γ ν).toReal +
          870 * b ^ 2 * Real.log (3 / δ) / (n : ℝ)} :=
  exchangable_priors_transductive_linear_invariant hn hb hP_Y hZ_indep hZ_law
    hπ_prob hπ_meas hπ_swap (fun _ ↦ inferInstance)
    (fun _ hG ↦ hG.lintegral_prod_right') (fun _ _ ↦ rfl) hkl_γ hf_meas hf_bdd hδ0 hδ1

end Theorem5Invariant

end Papers.arxiv_2306_17151
