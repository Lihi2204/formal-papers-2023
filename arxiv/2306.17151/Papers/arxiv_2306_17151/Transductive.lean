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

public import Papers.arxiv_2306_17151.TransductiveDecomp

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Transductive Localization Bounds with Almost Exchangeable Priors (Theorem 5)

This module formalizes the transductive $Q$-aggregation localization bounds with pairwise
coordinate-swap-invariant priors (Theorem 5, Section 3.4 and Appendix A.6) for *"Local Risk
Bounds for Statistical Aggregation"* (`arXiv:2306.17151v1`) under standard Lean axioms:

1. `transductiveEnvA`, `transductiveEnvB`, `transductiveVarTerm3`: transductive log-partition
   envelopes and variance-comparison residual.
2. `exchangable_priors_transductive_variance_forall` and `exchangable_priors_transductive_forall`:
   simultaneous high-probability bounds valid uniformly over all comparison posteriors $\gamma$
   with $D_{\mathrm{KL}}(\gamma, \nu_p) \neq \top$ whenever $\pi$ is pairwise
   coordinate-swap-invariant (with Donsker–Varadhan decoupled KL coefficient $1728 b^2 / n =
   3 / \beta$; see `Papers.arxiv_2306_17151.TransductiveInvariant` for the $864 b^2 / n =
   3 / (2\beta)$ bound when $\gamma$ is also swap-invariant).
3. `exchangable_priors_transductive`: evaluation at the transductive localized prior
   $\gamma = \nu_p$, eliminating the KL penalty term.

## Main declarations

- `Papers.arxiv_2306_17151.transductiveEnvA`, `Papers.arxiv_2306_17151.transductiveEnvB`,
  `Papers.arxiv_2306_17151.transductiveVarTerm3`.
- `Papers.arxiv_2306_17151.compl_transductiveEnvAB_le`,
  `Papers.arxiv_2306_17151.exchangable_priors_transductive_variance_forall`,
  `Papers.arxiv_2306_17151.exchangable_priors_transductive_forall`,
  `Papers.arxiv_2306_17151.exchangable_priors_transductive`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Section 3.4 (`\label{sec:transductive}`, lines 1031–1049) — Theorem 5:
  `exchangable_priors_transductive_variance_forall`,
  `exchangable_priors_transductive_forall`, `exchangable_priors_transductive`.

## Formalization Notes

See `Papers.arxiv_2306_17151.TransductiveErrata` for formal refutations of (1) Theorem 5
without pairwise coordinate-swap invariance of $\pi$ and (2) the missing $b$ factor in the Term 3
remainder $3 b \log(3/\delta)/n$ of Appendix A.6 line 2885. Note also that decoupling arbitrary
(not necessarily swap-invariant) sample-dependent $\gamma$ via Donsker–Varadhan increases the
KL coefficient from $3/(2\beta) = 864 b^2 / n$
(`exchangable_priors_transductive_variance_invariant`) to $3/\beta = 1728 b^2 / n$
(`exchangable_priors_transductive_forall`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

/-! ### Swap-Invariant MGF Envelopes and Simultaneous Theorem 5 -/

section Theorem5

variable {Θ 𝒳 : Type*} [MeasurableSpace Θ]

/-- First transductive log-partition envelope
$W_A(p) = \log \int \exp(\mathrm{transductiveTermA}\,\beta\,\nu_p\,f\,p\,\theta')\,d\nu_p(\theta')$.
-/
noncomputable def transductiveEnvA {n : ℕ} (β : ℝ)
    (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ) (f : Θ → 𝒳 → ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) : ℝ :=
  Real.log (∫ θ', Real.exp
    (transductiveTermA β (transductiveLocalizedPrior β π f p) f p θ')
    ∂(transductiveLocalizedPrior β π f p))

/-- Defining formula for `transductiveEnvA`. -/
theorem transductiveEnvA_def {n : ℕ} (β : ℝ)
    (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ) (f : Θ → 𝒳 → ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    transductiveEnvA β π f p = Real.log (∫ θ', Real.exp
      (transductiveTermA β (transductiveLocalizedPrior β π f p) f p θ')
      ∂(transductiveLocalizedPrior β π f p)) := by rfl

/-- Second transductive log-partition envelope
$W_B(p) = \log \int \exp(\mathrm{transductiveTermB}\,\beta\,\nu_p\,f\,p\,\theta')\,d\nu_p(\theta')$.
-/
noncomputable def transductiveEnvB {n : ℕ} (β : ℝ)
    (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ) (f : Θ → 𝒳 → ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) : ℝ :=
  Real.log (∫ θ', Real.exp
    (transductiveTermB β (transductiveLocalizedPrior β π f p) f p θ')
    ∂(transductiveLocalizedPrior β π f p))

/-- Defining formula for `transductiveEnvB`. -/
theorem transductiveEnvB_def {n : ℕ} (β : ℝ)
    (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ) (f : Θ → 𝒳 → ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    transductiveEnvB β π f p = Real.log (∫ θ', Real.exp
      (transductiveTermB β (transductiveLocalizedPrior β π f p) f p θ')
      ∂(transductiveLocalizedPrior β π f p)) := by rfl

/-- Third transductive variance-comparison residual
$\frac{1}{2} V_n(\gamma(p)) - V'_n(\gamma(p))$ for a kernel $\gamma$. -/
noncomputable def transductiveVarTerm3 {n : ℕ} (f : Θ → 𝒳 → ℝ)
    (γ : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) : ℝ :=
  (1 / 2 : ℝ) * empiricalVariance (fun i ↦ (p.1 i).1) f (γ p) -
    empiricalVariance (fun i ↦ (p.2 i).1) f (γ p)

/-- Defining formula for `transductiveVarTerm3`. -/
theorem transductiveVarTerm3_def {n : ℕ} (f : Θ → 𝒳 → ℝ)
    (γ : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    transductiveVarTerm3 f γ p = (1 / 2 : ℝ) * empiricalVariance (fun i ↦ (p.1 i).1) f (γ p) -
      empiricalVariance (fun i ↦ (p.2 i).1) f (γ p) := by rfl

variable [MeasurableSpace 𝒳]

omit [MeasurableSpace 𝒳] in
private lemma memLp_two_of_bdd {ρ : Measure Θ} [IsFiniteMeasure ρ] {f : Θ → 𝒳 → ℝ} {b : ℝ}
    (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) (x : 𝒳) :
    MemLp (fun θ ↦ f θ x) 2 ρ :=
  MemLp.of_bound (hf_meas x).aestronglyMeasurable b
    (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd θ x)

private lemma measurable_kernel_of_lintegral {A : Type*} [MeasurableSpace A] {κ : A → Measure Θ}
    (hκ_meas : ∀ G : A → Θ → ℝ≥0∞, Measurable (Function.uncurry G) →
      Measurable (fun a ↦ ∫⁻ θ, G a θ ∂(κ a))) :
    Measurable κ := by
  refine Measure.measurable_of_measurable_coe κ fun s hs ↦ ?_
  have hG : Measurable (Function.uncurry fun (_a : A) (θ : Θ) ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) θ) :=
    (measurable_const.indicator hs).comp measurable_snd
  have h_eq : (fun a ↦ κ a s) =
      fun a ↦ ∫⁻ θ, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) θ ∂(κ a) := by
    ext a; simp [lintegral_indicator hs]
  rw [h_eq]; exact hκ_meas _ hG

private lemma measurable_lintegral_comp_measurable {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] {κ : B → Measure Θ} (hκ_prob : ∀ b, IsProbabilityMeasure (κ b))
    (hκ_meas : Measurable κ) {g : A → B} (hg : Measurable g) :
    ∀ G : A → Θ → ℝ≥0∞, Measurable (Function.uncurry G) →
      Measurable (fun a ↦ ∫⁻ θ, G a θ ∂(κ (g a))) := by
  intro G hG
  let K : Kernel A Θ := ⟨fun a ↦ κ (g a), hκ_meas.comp hg⟩
  have hK : IsFiniteKernel K :=
    ⟨1, ENNReal.one_lt_top, fun a ↦ by
      have := hκ_prob (g a)
      change κ (g a) Set.univ ≤ 1; simp [measure_univ]⟩
  exact @Measurable.lintegral_kernel_prod_right' _ _ _ _ K
    (@Kernel.IsFiniteKernel.isSFiniteKernel _ _ _ _ K hK) (Function.uncurry G) hG

private lemma measurable_transductiveEnvA {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ : 0 ≤ β)
    (hb : 0 ≤ b) {π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ}
    (hπ_prob : ∀ p, IsProbabilityMeasure (π p))
    (hπ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p)))
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    Measurable (transductiveEnvA β π f) := by
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  have hν_prob (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
      IsProbabilityMeasure (transductiveLocalizedPrior β π f p) := by
    have := hπ_prob p; exact isProbabilityMeasure_transductiveLocalizedPrior hβ p hf_x
  have hν_meas := measurable_lintegral_transductiveLocalizedPrior hn hβ hπ_prob hπ_meas
    hf_meas hf_bdd
  have hν_ker : Measurable (transductiveLocalizedPrior β π f) :=
    measurable_kernel_of_lintegral hν_meas
  have h_joint : Measurable (Function.uncurry fun (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ))
      (θ' : Θ) ↦ transductiveTermA β (transductiveLocalizedPrior β π f p) f p θ') := by
    have h_fn : (Function.uncurry fun (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (θ' : Θ) ↦
        transductiveTermA β (transductiveLocalizedPrior β π f p) f p θ') =
        fun q : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) × Θ ↦
          twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12)
            (transductiveLocalizedPrior β π f q.1) f (f q.2) q.1 := by
      ext q; exact transductiveTermA_def _ _ _ _ _
    rw [h_fn]
    exact measurable_twoSamplePacBayesSup_family hn (κ₁ := (5 / 3 : ℝ) * β) (κ₂ := β / 12)
      (by positivity) (by positivity) hb (fun q ↦ hν_prob q.1)
      (measurable_lintegral_comp_measurable hν_prob hν_ker (g := Prod.fst) measurable_fst)
      hf_meas hf_bdd (fun q x ↦ hf_bdd q.2 x) measurable_fst
      (fun i ↦ hf_meas.comp (measurable_snd.prodMk
        (measurable_fst.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)))))
      (fun i ↦ hf_meas.comp (measurable_snd.prodMk
        (measurable_fst.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))))
  have h_eq : transductiveEnvA β π f = fun p ↦ Real.log (∫⁻ θ',
      ENNReal.ofReal (Real.exp
        (transductiveTermA β (transductiveLocalizedPrior β π f p) f p θ'))
      ∂(transductiveLocalizedPrior β π f p)).toReal := by
    ext p; have := hν_prob p
    rw [transductiveEnvA_def]
    have h_meas_p :
        Measurable (fun θ' ↦ transductiveTermA β (transductiveLocalizedPrior β π f p) f p θ') :=
      h_joint.comp (measurable_const.prodMk measurable_id)
    have hint := integrable_exp_of_abs_le (μ := transductiveLocalizedPrior β π f p)
      h_meas_p.aemeasurable
      (abs_transductiveTermA_le hn hβ hb (transductiveLocalizedPrior β π f p) hf_x hf_bdd p)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  rw [h_eq]
  exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    (hν_meas _ (ENNReal.measurable_ofReal.comp h_joint.exp)))

private lemma measurable_transductiveEnvB {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ : 0 ≤ β)
    {π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ}
    (hπ_prob : ∀ p, IsProbabilityMeasure (π p))
    (hπ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p)))
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    Measurable (transductiveEnvB β π f) ∧
      ∀ p, |transductiveEnvB β π f p| ≤ (8 / 3 : ℝ) * β * b ^ 2 := by
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  have hν_prob (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
      IsProbabilityMeasure (transductiveLocalizedPrior β π f p) := by
    have := hπ_prob p; exact isProbabilityMeasure_transductiveLocalizedPrior hβ p hf_x
  have hν_meas := measurable_lintegral_transductiveLocalizedPrior hn hβ hπ_prob hπ_meas
    hf_meas hf_bdd
  have hν_ker : Measurable (transductiveLocalizedPrior β π f) :=
    measurable_kernel_of_lintegral hν_meas
  have h_joint : Measurable (Function.uncurry fun (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ))
      (θ' : Θ) ↦ transductiveTermB β (transductiveLocalizedPrior β π f p) f p θ') := by
    have h_fn : (Function.uncurry fun (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (θ' : Θ) ↦
        transductiveTermB β (transductiveLocalizedPrior β π f p) f p θ') =
        fun q : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) × Θ ↦
          transductiveNormSup β (transductiveLocalizedPrior β π f q.1) f (f q.2) q.1 := by
      ext q; exact transductiveTermB_def _ _ _ _ _
    rw [h_fn]
    exact measurable_transductiveNormSup_family
      (A := ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) × Θ) hn hβ (fun q ↦ hν_prob q.1)
      (measurable_lintegral_comp_measurable hν_prob hν_ker (g := Prod.fst) measurable_fst)
      hf_meas hf_bdd (fun q x ↦ hf_bdd q.2 x) measurable_fst
      (fun i ↦ hf_meas.comp (measurable_snd.prodMk
        (measurable_fst.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)))))
      (fun i ↦ hf_meas.comp (measurable_snd.prodMk
        (measurable_fst.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))))
  have hint (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
      Integrable (fun θ' ↦ Real.exp
        (transductiveTermB β (transductiveLocalizedPrior β π f p) f p θ'))
        (transductiveLocalizedPrior β π f p) := by
    have := hν_prob p
    exact integrable_exp_of_abs_le
      (h_joint.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (fun θ' ↦ abs_transductiveTermB_le hn hβ _ hf_x hf_bdd p θ')
  have h_eq : transductiveEnvB β π f = fun p ↦ Real.log (∫⁻ θ',
      ENNReal.ofReal (Real.exp
        (transductiveTermB β (transductiveLocalizedPrior β π f p) f p θ'))
      ∂(transductiveLocalizedPrior β π f p)).toReal := by
    ext p; have := hν_prob p
    rw [transductiveEnvB_def,
      ← ofReal_integral_eq_lintegral_ofReal (hint p) (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  refine ⟨by rw [h_eq]; exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    (hν_meas _ (ENNReal.measurable_ofReal.comp h_joint.exp))), fun p ↦ ?_⟩
  have := hν_prob p
  rw [transductiveEnvB_def]
  exact abs_log_integral_exp_le (hint p) (abs_transductiveTermB_le hn hβ _ hf_x hf_bdd p)

private lemma compl_transductiveEnvA_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {β b : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b) {μ : Measure Ω} {Z : Fin (2 * n) → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ}
    (hπ_prob : ∀ p, IsProbabilityMeasure (π p))
    (hπ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p)))
    (hπ_swap : ∀ ε p, π (coordSwap ε p) = π p)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    (h_cond : 16 * b ^ 2 * ((5 / 3 : ℝ) * β) ^ 2 ≤ (n : ℝ) * (β / 12))
    {δ : ℝ} (hδ0 : 0 < δ) :
    μ {ω | transductiveEnvA β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ≤
      ENNReal.ofReal (δ / 3) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μn : Measure (Fin n → 𝒳 × ℝ) := Measure.pi fun _ : Fin n ↦ P
  have hsplit := hasLaw_splitSampleZ hZ_indep hZ_law
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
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
  have hW_meas := measurable_transductiveEnvA hn hβ.le hb hπ_prob hπ_meas hf_meas hf_bdd
  let C : ℝ := ((5 / 3 : ℝ) * β) * (2 * (4 * b ^ 2) + 2 * (4 * b ^ 2)) + (β / 12) * (8 * b ^ 2)
  have hW_bdd (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (hp : p ∈ E) :
      |transductiveEnvA β π f p| ≤ C := by
    have := hπ_prob p
    have hν : IsProbabilityMeasure (transductiveLocalizedPrior β π f p) :=
      isProbabilityMeasure_transductiveLocalizedPrior (π := π) hβ.le p hf_x
    rw [transductiveEnvA_def]
    have h_pt (θ' : Θ) :
        |transductiveTermA β (transductiveLocalizedPrior β π f p) f p θ'| ≤ C := by
      have h1 := abs_transductiveTermA_le hn hβ.le hb
        (transductiveLocalizedPrior β π f p) hf_x hf_bdd p θ'
      have hM_le (s : Fin n → 𝒳 × ℝ) (hs : ∀ i, |(s i).2| ≤ b) :
          (∑ i : Fin n, (b + |(s i).2|) ^ 2) / (n : ℝ) ≤ 4 * b ^ 2 := by
        rw [div_le_iff₀ hn_pos]
        calc ∑ i : Fin n, (b + |(s i).2|) ^ 2 ≤ ∑ _i : Fin n, (4 * b ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ by
                have h2 : b + |(s i).2| ≤ 2 * b := by linarith [hs i]
                have := pow_le_pow_left₀ (by positivity) h2 2
                linarith
          _ = 4 * b ^ 2 * (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have h_le1 := hM_le p.1 hp.1; have h_le2 := hM_le p.2 hp.2
      dsimp only [C]; nlinarith
    have h_meas_slice :
        Measurable (transductiveTermA β (transductiveLocalizedPrior β π f p) f p) := by
      rw [show transductiveTermA β (transductiveLocalizedPrior β π f p) f p =
          fun θ' ↦ twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12)
            (transductiveLocalizedPrior β π f p) f (f θ') p from
        funext (transductiveTermA_def _ _ _ _)]
      exact measurable_twoSamplePacBayesSup_family hn (κ₁ := (5 / 3 : ℝ) * β) (κ₂ := β / 12)
        (by positivity) (by positivity) hb (fun _ ↦ hν) (fun G hG ↦ hG.lintegral_prod_right')
        hf_meas hf_bdd hf_bdd measurable_const (fun i ↦ hf_x (p.1 i).1) (fun i ↦ hf_x (p.2 i).1)
    exact abs_log_integral_exp_le
      (integrable_exp_of_abs_le h_meas_slice.aemeasurable h_pt) h_pt
  let F : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ :=
    E.indicator fun p ↦ Real.exp (transductiveEnvA β π f p)
  have hF_meas : Measurable F := hW_meas.exp.indicator hE_meas
  have hF_int : Integrable F (μn.prod μn) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (Real.exp C) (.of_forall fun p ↦ by
      dsimp only [F]
      by_cases hp : p ∈ E
      · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hW_bdd p hp))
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
          F (coordSwap ε p) = Real.exp (transductiveEnvA β π f (coordSwap ε p)) := by
        dsimp only [F]; rw [Set.indicator_of_mem (hp_swap ε)]
      rw [Finset.sum_congr rfl fun ε _ ↦ hF_eq ε]
      let ν := transductiveLocalizedPrior β π f p
      have := hπ_prob p
      have hν_prob : IsProbabilityMeasure ν :=
        isProbabilityMeasure_transductiveLocalizedPrior hβ.le p hf_x
      have hint_ε (ε : Fin n → Bool) : Integrable (fun θ' ↦ Real.exp
          (twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12) ν f (f θ') (coordSwap ε p))) ν := by
        refine integrable_exp_of_abs_le (C := C) ?_ (fun θ' ↦ ?_)
        · exact (measurable_twoSamplePacBayesSup_family hn (κ₁ := (5 / 3 : ℝ) * β) (κ₂ := β / 12)
            (by positivity) (by positivity) hb (fun _ ↦ hν_prob)
            (fun G hG ↦ hG.lintegral_prod_right') hf_meas hf_bdd hf_bdd
            measurable_const (fun i ↦ hf_x ((coordSwap ε p).1 i).1)
            (fun i ↦ hf_x ((coordSwap ε p).2 i).1)).aemeasurable
        · rw [← transductiveTermA_def]
          have hW' := abs_transductiveTermA_le hn hβ.le hb ν hf_x hf_bdd (coordSwap ε p) θ'
          have hM1 : (∑ i : Fin n, (b + |((coordSwap ε p).1 i).2|) ^ 2) / (n : ℝ) ≤ 4 * b ^ 2 := by
            rw [div_le_iff₀ hn_pos]
            calc ∑ i : Fin n, (b + |((coordSwap ε p).1 i).2|) ^ 2 ≤ ∑ _i : Fin n, (4 * b ^ 2) :=
                  Finset.sum_le_sum fun i _ ↦ by
                    have h2 : b + |((coordSwap ε p).1 i).2| ≤ 2 * b := by linarith [(hp_swap ε).1 i]
                    have := pow_le_pow_left₀ (by positivity) h2 2
                    linarith
              _ = 4 * b ^ 2 * (n : ℝ) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          have hM2 : (∑ i : Fin n, (b + |((coordSwap ε p).2 i).2|) ^ 2) / (n : ℝ) ≤ 4 * b ^ 2 := by
            rw [div_le_iff₀ hn_pos]
            calc ∑ i : Fin n, (b + |((coordSwap ε p).2 i).2|) ^ 2 ≤ ∑ _i : Fin n, (4 * b ^ 2) :=
                  Finset.sum_le_sum fun i _ ↦ by
                    have h2 : b + |((coordSwap ε p).2 i).2| ≤ 2 * b := by linarith [(hp_swap ε).2 i]
                    have := pow_le_pow_left₀ (by positivity) h2 2
                    linarith
              _ = 4 * b ^ 2 * (n : ℝ) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          exact hW'.trans (by dsimp only [C]; nlinarith)
      have h_eval (ε : Fin n → Bool) :
          Real.exp (transductiveEnvA β π f (coordSwap ε p)) =
            ∫ θ', Real.exp
              (twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12) ν f (f θ') (coordSwap ε p)) ∂ν := by
        rw [transductiveEnvA_def, transductiveLocalizedPrior_coordSwap β π f ε p (hπ_swap ε p)]
        simp_rw [transductiveTermA_def]
        exact Real.exp_log (integral_exp_pos (hint_ε ε))
      rw [Finset.sum_congr rfl fun ε _ ↦ h_eval ε]
      rw [← integral_finsetSum Finset.univ fun ε _ ↦ hint_ε ε, ← integral_const_mul]
      refine (integral_mono ((integrable_finsetSum Finset.univ fun ε _ ↦ hint_ε ε).const_mul _)
        (integrable_const 1) fun θ' ↦ ?_).trans_eq (by simp)
      exact twoSamplePacBayesSup_swap_mgf_le_one hn (κ₁ := (5 / 3 : ℝ) * β) (κ₂ := β / 12)
        (by positivity) (by positivity) hb h_cond ν hf_x hf_bdd (hf_bdd θ') p hp.1 hp.2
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
  have hF_markov : (μn.prod μn) {p ∈ E | Real.log (3 / δ) < transductiveEnvA β π f p} ≤
      ENNReal.ofReal (δ / 3) := by
    let η : ℝ := δ / 3
    have hη0 : 0 < η := by positivity
    have hsub : {p ∈ E | Real.log (3 / δ) < transductiveEnvA β π f p} ⊆
        {p | ENNReal.ofReal η⁻¹ ≤ ENNReal.ofReal (F p)} := by
      rintro p ⟨hpE, hp⟩
      rw [Set.mem_ofPred]; dsimp only [F]; rw [Set.indicator_of_mem hpE]
      have hexp := Real.exp_lt_exp.mpr hp
      rw [show (3 / δ : ℝ) = η⁻¹ by dsimp only [η]; ring, Real.exp_log (inv_pos.mpr hη0)] at hexp
      exact ENNReal.ofReal_le_ofReal hexp.le
    have hm := (mul_le_mul_of_nonneg_left (measure_mono hsub)
      (zero_le (a := ENNReal.ofReal η⁻¹))).trans
      ((mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable
        (ENNReal.ofReal η⁻¹) (μ := μn.prod μn)).trans hF_lint)
    have hm2 := mul_le_mul_of_nonneg_left hm (zero_le (a := ENNReal.ofReal η))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hη0.le, mul_inv_cancel₀ hη0.ne', ENNReal.ofReal_one,
      one_mul, mul_one] at hm2
  have hsub_ω : {ω | transductiveEnvA β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ⊆
      {ω | splitSampleZ Z ω ∈ {p ∈ E | Real.log (3 / δ) < transductiveEnvA β π f p}} ∪
        {ω | splitSampleZ Z ω ∉ E} := by
    intro ω hω; rw [Set.mem_compl_iff, Set.mem_ofPred, not_le] at hω
    by_cases hE : splitSampleZ Z ω ∈ E
    · exact Or.inl ⟨hE, hω⟩
    · exact Or.inr hE
  have hS_meas : MeasurableSet {p ∈ E | Real.log (3 / δ) < transductiveEnvA β π f p} :=
    hE_meas.inter (measurableSet_lt measurable_const hW_meas)
  refine (measure_mono hsub_ω).trans ((measure_union_le _ _).trans ?_)
  rw [ae_iff.mp hE_ae, add_zero]
  change μ (splitSampleZ Z ⁻¹' {p ∈ E | Real.log (3 / δ) < transductiveEnvA β π f p}) ≤ _
  rw [← Measure.map_apply_of_aemeasurable hsplit.aemeasurable hS_meas, hsplit.map_eq]
  exact hF_markov

private lemma compl_transductiveEnvB_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {β b : ℝ} (hβ : 0 < β) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin (2 * n) → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ}
    (hπ_prob : ∀ p, IsProbabilityMeasure (π p))
    (hπ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p)))
    (hπ_swap : ∀ ε p, π (coordSwap ε p) = π p)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    (h_cond : 6 * b ^ 2 * β ≤ (n : ℝ)) {δ : ℝ} (hδ0 : 0 < δ) :
    μ {ω | transductiveEnvB β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ≤
      ENNReal.ofReal (δ / 3) := by
  let μn : Measure (Fin n → 𝒳 × ℝ) := Measure.pi fun _ : Fin n ↦ P
  have hsplit := hasLaw_splitSampleZ hZ_indep hZ_law
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  obtain ⟨hW_meas, hW_bdd⟩ := measurable_transductiveEnvB hn hβ.le hπ_prob hπ_meas hf_meas hf_bdd
  have hW_int : Integrable (fun p ↦ Real.exp (transductiveEnvB β π f p)) (μn.prod μn) :=
    integrable_exp_of_abs_le hW_meas.aemeasurable hW_bdd
  have h_mgf : ∫ ω, Real.exp (transductiveEnvB β π f (splitSampleZ Z ω)) ∂μ ≤ 1 := by
    rw [show (fun ω ↦ Real.exp (transductiveEnvB β π f (splitSampleZ Z ω))) =
        (fun p ↦ Real.exp (transductiveEnvB β π f p)) ∘ splitSampleZ Z from rfl,
      hsplit.integral_comp hW_meas.exp.aestronglyMeasurable, integral_eq_avg_coordSwap P hW_int]
    refine (integral_mono ((integrable_finsetSum Finset.univ fun ε _ ↦
      (measurePreserving_coordSwap P ε).hasLaw.integrable_comp hW_int).const_mul _)
      (integrable_const 1) fun p ↦ ?_).trans_eq (by simp)
    dsimp only [Function.comp_apply]
    let ν := transductiveLocalizedPrior β π f p
    have := hπ_prob p
    have hν_prob : IsProbabilityMeasure ν :=
      isProbabilityMeasure_transductiveLocalizedPrior hβ.le p hf_x
    have hint_ε (ε : Fin n → Bool) : Integrable (fun θ' ↦ Real.exp
        (transductiveNormSup β ν f (f θ') (coordSwap ε p))) ν := by
      refine integrable_exp_of_abs_le (C := (8 / 3 : ℝ) * β * b ^ 2) ?_ (fun θ' ↦ ?_)
      · exact (measurable_transductiveNormSup_family (A := Θ) hn hβ.le (fun _ ↦ hν_prob)
          (fun G hG ↦ hG.lintegral_prod_right') hf_meas hf_bdd hf_bdd measurable_const
          (fun i ↦ hf_x ((coordSwap ε p).1 i).1)
          (fun i ↦ hf_x ((coordSwap ε p).2 i).1)).aemeasurable
      · rw [← transductiveTermB_def]
        exact abs_transductiveTermB_le hn hβ.le ν hf_x hf_bdd (coordSwap ε p) θ'
    have h_eval (ε : Fin n → Bool) :
        Real.exp (transductiveEnvB β π f (coordSwap ε p)) =
          ∫ θ', Real.exp (transductiveNormSup β ν f (f θ') (coordSwap ε p)) ∂ν := by
      rw [transductiveEnvB_def, transductiveLocalizedPrior_coordSwap β π f ε p (hπ_swap ε p)]
      simp_rw [transductiveTermB_def]
      exact Real.exp_log (integral_exp_pos (hint_ε ε))
    rw [Finset.sum_congr rfl fun ε _ ↦ h_eval ε]
    rw [← integral_finsetSum Finset.univ fun ε _ ↦ hint_ε ε, ← integral_const_mul]
    refine (integral_mono ((integrable_finsetSum Finset.univ fun ε _ ↦ hint_ε ε).const_mul _)
      (integrable_const 1) fun θ' ↦ ?_).trans_eq (by simp)
    exact transductiveNormSup_swap_mgf_le_one hn hβ.le h_cond ν hf_x hf_bdd (hf_bdd θ') p
  have hWω_aem : AEMeasurable (fun ω ↦ transductiveEnvB β π f (splitSampleZ Z ω)) μ :=
    hW_meas.comp_aemeasurable hsplit.aemeasurable
  have hmarkov := prob_le_of_mgf_le_one hWω_aem (integrable_exp_of_abs_le hWω_aem fun _ ↦ hW_bdd _)
    h_mgf (η := δ / 3) (by positivity)
  rw [show 1 / (δ / 3) = 3 / δ by ring] at hmarkov
  refine (measure_mono fun ω hω ↦ ?_).trans hmarkov
  rw [Set.mem_compl_iff, Set.mem_ofPred, not_le] at hω; exact hω

/-- Joint complement tail bound for the transductive log-partition envelopes `transductiveEnvA` and
`transductiveEnvB` at $\beta = n / (576 b^2)$. -/
theorem compl_transductiveEnvAB_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) {b : ℝ} (hb : 0 < b) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin (2 * n) → Ω → 𝒳 × ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ}
    (hπ_prob : ∀ p, IsProbabilityMeasure (π p))
    (hπ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p)))
    (hπ_swap : ∀ ε p, π (coordSwap ε p) = π p)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) :
    let β : ℝ := (n : ℝ) / (576 * b ^ 2)
    μ {ω | transductiveEnvA β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ) ∧
      transductiveEnvB β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ≤
      ENNReal.ofReal (2 * δ / 3) := by
  dsimp only
  set β : ℝ := (n : ℝ) / (576 * b ^ 2)
  have hβ : 0 < β := by positivity
  have h_condA : 16 * b ^ 2 * ((5 / 3 : ℝ) * β) ^ 2 ≤ (n : ℝ) * (β / 12) := by
    have hmul : β * (576 * b ^ 2) = (n : ℝ) := div_mul_cancel₀ _ (by positivity)
    have : 16 * b ^ 2 * ((5 / 3 : ℝ) * β) ^ 2 = (β / 12) * ((1600 / 3 : ℝ) * b ^ 2 * β) := by ring
    rw [this, mul_comm (n : ℝ) (β / 12)]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg b, hmul]) (by positivity)
  have h_condB : 6 * b ^ 2 * β ≤ (n : ℝ) := by
    have hmul : β * (576 * b ^ 2) = (n : ℝ) := div_mul_cancel₀ _ (by positivity)
    nlinarith [sq_nonneg b]
  have hsub : {ω | transductiveEnvA β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ) ∧
      transductiveEnvB β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ⊆
      {ω | transductiveEnvA β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ∪
      {ω | transductiveEnvB β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ := by
    intro ω hω; rw [Set.mem_compl_iff, Set.mem_ofPred, not_and_or] at hω; exact hω
  calc μ {ω | transductiveEnvA β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ) ∧
        transductiveEnvB β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ
      ≤ μ ({ω | transductiveEnvA β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ∪
          {ω | transductiveEnvB β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ) :=
        measure_mono hsub
    _ ≤ μ {ω | transductiveEnvA β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ +
          μ {ω | transductiveEnvB β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) :=
        add_le_add
          (compl_transductiveEnvA_le hn hβ hb.le hP_Y hZ_indep hZ_law hπ_prob hπ_meas hπ_swap
            hf_meas hf_bdd h_condA hδ0)
          (compl_transductiveEnvB_le hn hβ hZ_indep hZ_law hπ_prob hπ_meas hπ_swap
            hf_meas hf_bdd h_condB hδ0)
    _ = ENNReal.ofReal (2 * δ / 3) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **Theorem 5 (Simultaneous variance form)**: for
$\beta = n / (576 b^2)$ and any pairwise coordinate-swap-invariant prior kernel $\pi$, with
probability at least $1 - \delta$, simultaneously for all comparison posteriors $\gamma$ with
$D_{\mathrm{KL}}(\gamma, \nu_p) \neq \top$,
$R'_n(\hat{f}_Q) \le R'_n(f_\gamma) + \frac{3}{4}V'_n(\gamma) +
\frac{1728 b^2}{n} D_{\mathrm{KL}}(\gamma, \nu_p) + \frac{864 b^2 \log(3/\delta)}{n}$. -/
theorem exchangable_priors_transductive_variance_forall {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) {b : ℝ} (hb : 0 < b) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin (2 * n) → Ω → 𝒳 × ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ}
    (hπ_prob : ∀ p, IsProbabilityMeasure (π p))
    (hπ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p)))
    (hπ_swap : ∀ ε p, π (coordSwap ε p) = π p)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let β : ℝ := (n : ℝ) / (576 * b ^ 2)
    ENNReal.ofReal (1 - δ) ≤ μ {ω | ∀ (γ : Measure Θ) [IsProbabilityMeasure γ],
      klDiv γ (transductiveLocalizedPrior β π f (splitSampleZ Z ω)) ≠ ⊤ →
      let p := splitSampleZ Z ω
      let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
      let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
      let ν := transductiveLocalizedPrior β π f p
      empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) ≤
        empiricalRisk X₂ Y₂ (mixturePredictor f γ) + (3 / 4 : ℝ) * empiricalVariance X₂ f γ +
          (1728 * b ^ 2 / (n : ℝ)) * (klDiv γ ν).toReal +
          864 * b ^ 2 * Real.log (3 / δ) / (n : ℝ)} := by
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set β : ℝ := (n : ℝ) / (576 * b ^ 2)
  have hβ : 0 < β := by positivity
  let G12 : Set Ω := {ω | transductiveEnvA β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ) ∧
    transductiveEnvB β π f (splitSampleZ Z ω) ≤ Real.log (3 / δ)}
  let G : Set Ω := {ω | ∀ (γ : Measure Θ) [IsProbabilityMeasure γ],
      klDiv γ (transductiveLocalizedPrior β π f (splitSampleZ Z ω)) ≠ ⊤ →
      empiricalRisk (fun i ↦ ((splitSampleZ Z ω).2 i).1)
          (fun i ↦ ((splitSampleZ Z ω).2 i).2)
          (qAggEstimator β (π (splitSampleZ Z ω))
            (fun i ↦ ((splitSampleZ Z ω).1 i).1) (fun i ↦ ((splitSampleZ Z ω).1 i).2) f) ≤
        empiricalRisk (fun i ↦ ((splitSampleZ Z ω).2 i).1)
            (fun i ↦ ((splitSampleZ Z ω).2 i).2) (mixturePredictor f γ) +
          (3 / 4 : ℝ) * empiricalVariance (fun i ↦ ((splitSampleZ Z ω).2 i).1) f γ +
          (1728 * b ^ 2 / (n : ℝ)) *
            (klDiv γ (transductiveLocalizedPrior β π f (splitSampleZ Z ω))).toReal +
          864 * b ^ 2 * Real.log (3 / δ) / (n : ℝ)}
  have hGc_sub : Gᶜ ⊆ G12ᶜ := by
    intro ω hω; rw [Set.mem_compl_iff] at hω ⊢; dsimp only [G] at hω
    rw [Set.mem_ofPred] at hω; push Not at hω
    obtain ⟨γ, hγ, hkl, hgt⟩ := hω
    intro h12
    dsimp only [G12] at h12; rw [Set.mem_ofPred] at h12
    have := hπ_prob (splitSampleZ Z ω)
    have hdv := transductive_variance_dv_excess_risk_le hn hβ hb.le π
      (splitSampleZ Z ω) hf_meas hf_bdd hkl
    dsimp only at hdv
    rw [← transductiveEnvA_def, ← transductiveEnvB_def] at hdv
    have h3b : (3 / β) = 1728 * b ^ 2 / (n : ℝ) := by
      dsimp only [β]; field_simp [hn_pos.ne', hb.ne']; ring
    have hrem : (3 / (4 * β)) * (Real.log (3 / δ) + Real.log (3 / δ)) =
        864 * b ^ 2 * Real.log (3 / δ) / (n : ℝ) := by
      dsimp only [β]; field_simp [hn_pos.ne', hb.ne']; ring
    have h_add := mul_le_mul_of_nonneg_left (add_le_add h12.1 h12.2)
      (show 0 ≤ (3 / (4 * β)) by positivity)
    rw [h3b] at hdv; rw [hrem] at h_add
    linarith
  have hGc_le : μ Gᶜ ≤ ENNReal.ofReal δ :=
    (measure_mono hGc_sub).trans
      ((compl_transductiveEnvAB_le hn hb hP_Y hZ_indep hZ_law hπ_prob hπ_meas hπ_swap
        hf_meas hf_bdd hδ0).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  exact ofReal_one_sub_le_of_compl_le hδ0.le hδ1.le hGc_le

/-- **Theorem 5 (Simultaneous linear form)**: for
$\beta = n / (576 b^2)$ and any pairwise coordinate-swap-invariant prior kernel $\pi$, with
probability at least $1 - \delta$, simultaneously for all comparison posteriors $\gamma$ with
$D_{\mathrm{KL}}(\gamma, \nu_p) \neq \top$,
$R'_n(\hat{f}_Q) \le \langle \gamma, R'_n \rangle +
\frac{1728 b^2}{n} D_{\mathrm{KL}}(\gamma, \nu_p) + \frac{864 b^2 \log(3/\delta)}{n}$. -/
theorem exchangable_priors_transductive_forall {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) {b : ℝ} (hb : 0 < b) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin (2 * n) → Ω → 𝒳 × ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ}
    (hπ_prob : ∀ p, IsProbabilityMeasure (π p))
    (hπ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p)))
    (hπ_swap : ∀ ε p, π (coordSwap ε p) = π p)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let β : ℝ := (n : ℝ) / (576 * b ^ 2)
    ENNReal.ofReal (1 - δ) ≤ μ {ω | ∀ (γ : Measure Θ) [IsProbabilityMeasure γ],
      let p := splitSampleZ Z ω
      let ν := transductiveLocalizedPrior β π f p
      klDiv γ ν ≠ ⊤ →
      empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)
          (qAggEstimator β (π p) (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) f) ≤
        (∫ θ, empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f θ) ∂γ) +
          (1728 * b ^ 2 / (n : ℝ)) * (klDiv γ ν).toReal +
          864 * b ^ 2 * Real.log (3 / δ) / (n : ℝ)} := by
  dsimp only
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  refine (exchangable_priors_transductive_variance_forall hn hb hP_Y hZ_indep hZ_law
    hπ_prob hπ_meas hπ_swap hf_meas hf_bdd hδ0 hδ1).trans (measure_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred] at hω ⊢
  intro γ _ hkl
  have hωγ := hω γ hkl
  have hvar := empiricalVariance_eq_sub (fun i ↦ ((splitSampleZ Z ω).2 i).1)
    (fun i ↦ ((splitSampleZ Z ω).2 i).2) f γ fun i ↦ memLp_two_of_bdd hf_x hf_bdd _
  have hV_nn : 0 ≤ empiricalVariance (fun i ↦ ((splitSampleZ Z ω).2 i).1) f γ :=
    empiricalVariance_nonneg _ _ _
  linarith

/-- **Theorem 5 (Localized-prior specialization)**: evaluating
`exchangable_priors_transductive_forall` at the transductive localized prior $\gamma = \nu_p$
yields $R'_n(\hat{f}_Q) \le \int_\Theta R'_n(f_\theta)\,d\nu_p(\theta) +
\frac{864 b^2 \log(3/\delta)}{n}$ with probability at least $1 - \delta$. -/
theorem exchangable_priors_transductive {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) {b : ℝ} (hb : 0 < b) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin (2 * n) → Ω → 𝒳 × ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ}
    (hπ_prob : ∀ p, IsProbabilityMeasure (π p))
    (hπ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) → Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p)))
    (hπ_swap : ∀ ε p, π (coordSwap ε p) = π p)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let β : ℝ := (n : ℝ) / (576 * b ^ 2)
    ENNReal.ofReal (1 - δ) ≤ μ {ω |
      let p := splitSampleZ Z ω
      let ν := transductiveLocalizedPrior β π f p
      empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)
          (qAggEstimator β (π p) (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) f) ≤
        (∫ θ, empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f θ) ∂ν) +
          864 * b ^ 2 * Real.log (3 / δ) / (n : ℝ)} := by
  dsimp only
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  refine (exchangable_priors_transductive_forall hn hb hP_Y hZ_indep hZ_law
    hπ_prob hπ_meas hπ_swap hf_meas hf_bdd hδ0 hδ1).trans (measure_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred] at hω ⊢
  let p := splitSampleZ Z ω
  have := hπ_prob p
  let ν := transductiveLocalizedPrior ((n : ℝ) / (576 * b ^ 2)) π f p
  have : IsProbabilityMeasure ν := isProbabilityMeasure_transductiveLocalizedPrior (by positivity)
    p hf_x
  have hωγ := hω ν (by dsimp only [ν, p]; simp)
  dsimp only [ν, p] at hωγ
  simpa [klDiv_self] using hωγ

end Theorem5

end Papers.arxiv_2306_17151
