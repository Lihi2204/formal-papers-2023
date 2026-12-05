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

public import Papers.arxiv_2306_17151.RandomDesignBase

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Independence.Integration

/-!
# Transductive Localization Infrastructure: Split Sample, Localized Prior, and Norm Supremum

This module develops the shared split-sample law, the transductive localized prior
$\pi_{-(\beta/6)(R_n + R'_n)}$, and the two-sample PAC-Bayesian norm-comparison supremum
`transductiveNormSup` for *"Local Risk Bounds for Statistical Aggregation"* (`arXiv:2306.17151v1`)
under standard Lean axioms:

1. **Split-sample law and transductive localized prior**: `splitSampleZ`, `hasLaw_splitSampleZ`,
   `transductiveLocalizedPrior`, `transductiveLocalizedPrior_coordSwap`,
   `isProbabilityMeasure_transductiveLocalizedPrior`, and
   `measurable_lintegral_transductiveLocalizedPrior`.
2. **Transductive two-sample suprema and swap-MGF bounds**: `transductiveTermA`,
   `transductiveNormSup`, `transductiveTermB`, `transductiveNormSup_eq_log_integral_exp`,
   `le_transductiveNormSup`, `transductiveNormSup_swap_mgf_le_one`, and
   `measurable_transductiveNormSup_family`.

## Main declarations

- `Papers.arxiv_2306_17151.splitSampleZ`, `Papers.arxiv_2306_17151.hasLaw_splitSampleZ`.
- `Papers.arxiv_2306_17151.transductiveLocalizedPrior`,
  `Papers.arxiv_2306_17151.transductiveLocalizedPrior_coordSwap`,
  `Papers.arxiv_2306_17151.isProbabilityMeasure_transductiveLocalizedPrior`,
  `Papers.arxiv_2306_17151.measurable_lintegral_transductiveLocalizedPrior`.
- `Papers.arxiv_2306_17151.transductiveTermA`, `Papers.arxiv_2306_17151.transductiveNormSup`,
  `Papers.arxiv_2306_17151.transductiveTermB`,
  `Papers.arxiv_2306_17151.transductiveNormSup_eq_log_integral_exp`,
  `Papers.arxiv_2306_17151.le_transductiveNormSup`,
  `Papers.arxiv_2306_17151.transductiveNormSup_swap_mgf_le_one`,
  `Papers.arxiv_2306_17151.measurable_transductiveNormSup_family`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Section 3.4 (`\label{sec:transductive}`, lines 1024–1030): `transductiveLocalizedPrior`,
  `transductiveLocalizedPrior_coordSwap`.
- Appendix A.6 (lines 2867–2886): `transductiveTermA`, `transductiveNormSup`,
  `transductiveTermB`, `transductiveNormSup_swap_mgf_le_one`.

## Formalization Notes

None for the foundational definitions, measurability results, or norm-supremum swap-MGF bounds in
this module; see `Papers.arxiv_2306_17151.Transductive` for the swap-invariance requirement of
Theorem 5.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

/-! ### 1. Split-Sample Law and Transductive Localized Prior -/

section SplitAndLocalizedPrior

variable {Θ 𝒳 Ω : Type*}

/-- Split a $2n$-sample $Z : \mathrm{Fin}(2n) \to \Omega \to \mathcal{X} \times \mathbb{R}$ into
its first half (training sample) and second half (evaluation sample). -/
def splitSampleZ {n : ℕ} (Z : Fin (2 * n) → Ω → 𝒳 × ℝ) (ω : Ω) :
    (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) :=
  ((fun i : Fin n ↦ Z ⟨i.1, by omega⟩ ω), fun i : Fin n ↦ Z ⟨n + i.1, by omega⟩ ω)

/-- Defining formula for `splitSampleZ`. -/
theorem splitSampleZ_def {n : ℕ} (Z : Fin (2 * n) → Ω → 𝒳 × ℝ) (ω : Ω) :
    splitSampleZ Z ω =
      ((fun i : Fin n ↦ Z ⟨i.1, by omega⟩ ω), fun i : Fin n ↦ Z ⟨n + i.1, by omega⟩ ω) := by rfl

@[simp, grind =]
theorem splitSampleZ_fst {n : ℕ} (Z : Fin (2 * n) → Ω → 𝒳 × ℝ) (ω : Ω) (i : Fin n) :
    (splitSampleZ Z ω).1 i = Z ⟨i.1, by omega⟩ ω := by rfl

@[simp, grind =]
theorem splitSampleZ_snd {n : ℕ} (Z : Fin (2 * n) → Ω → 𝒳 × ℝ) (ω : Ω) (i : Fin n) :
    (splitSampleZ Z ω).2 i = Z ⟨n + i.1, by omega⟩ ω := by rfl

/-- If $Z_0, \dots, Z_{2n-1}$ are i.i.d. with law $P$ under $\mu$, then `splitSampleZ Z` has law
$(P^{\otimes n}) \otimes (P^{\otimes n})$. -/
theorem hasLaw_splitSampleZ [MeasurableSpace Ω] [MeasurableSpace 𝒳] {n : ℕ} {μ : Measure Ω}
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] {Z : Fin (2 * n) → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ) :
    HasLaw (splitSampleZ Z)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) μ := by
  have : IsProbabilityMeasure μ := hZ_indep.isProbabilityMeasure
  let μn : Measure (Fin n → 𝒳 × ℝ) := Measure.pi fun _ : Fin n ↦ P
  have hpi : HasLaw (fun ω i ↦ Z i ω) (Measure.pi fun _ : Fin (2 * n) ↦ P) μ :=
    hZ_indep.hasLaw_pi hZ_law
  let φ : (Fin (2 * n) → 𝒳 × ℝ) → (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) :=
    fun s ↦ ((fun i : Fin n ↦ s ⟨i.1, by omega⟩), fun i : Fin n ↦ s ⟨n + i.1, by omega⟩)
  have hφ_meas : Measurable φ :=
    Measurable.prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply (⟨i.1, by omega⟩ : Fin (2 * n)))
      (Measurable.of_eval fun i ↦ measurable_pi_apply (⟨n + i.1, by omega⟩ : Fin (2 * n)))
  have hmap : (Measure.pi fun _ : Fin (2 * n) ↦ P).map φ = μn.prod μn := by
    symm
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply hφ_meas (hs.prod ht)]
    let ψ : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) → (Fin (2 * n) → 𝒳 × ℝ) :=
      fun p j ↦ if h : j.1 < n then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - n, by omega⟩
    have hψ_meas : Measurable ψ := Measurable.of_eval fun j ↦ by
      change Measurable (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦
        if h : j.1 < n then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - n, by omega⟩)
      by_cases h : j.1 < n
      · simp only [h, ↓reduceDIte]
        exact (measurable_pi_apply (⟨j.1, h⟩ : Fin n)).comp measurable_fst
      · simp only [h, ↓reduceDIte]
        exact (measurable_pi_apply (⟨j.1 - n, by omega⟩ : Fin n)).comp measurable_snd
    have hψ_map : (μn.prod μn).map ψ = Measure.pi fun _ : Fin (2 * n) ↦ P := by
      symm
      refine Measure.pi_eq fun u hu ↦ ?_
      rw [Measure.map_apply hψ_meas (MeasurableSet.univ_pi hu)]
      have hpre : ψ ⁻¹' Set.pi Set.univ u =
          (Set.pi Set.univ fun i : Fin n ↦ u ⟨i.1, by omega⟩) ×ˢ
            (Set.pi Set.univ fun i : Fin n ↦ u ⟨n + i.1, by omega⟩) := by
        ext ⟨s₁, s₂⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, ψ]
        constructor
        · intro h
          refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
          · have hi := h ⟨i.1, by omega⟩
            simpa [i.isLt] using hi
          · have hi := h ⟨n + i.1, by omega⟩
            have hnot : ¬ n + i.1 < n := by omega
            have hsub : n + i.1 - n = i.1 := by omega
            simpa [hnot, hsub] using hi
        · rintro ⟨h₁, h₂⟩ j
          by_cases hj : j.1 < n
          · simpa [hj] using h₁ ⟨j.1, hj⟩
          · have hsub : n + (j.1 - n) = j.1 := by omega
            have hmem := h₂ ⟨j.1 - n, by omega⟩
            have hfin : (⟨n + (j.1 - n), by omega⟩ : Fin (2 * n)) = j := Fin.ext hsub
            simpa [hj, hfin] using hmem
      rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
      let e' : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
        { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨n + i.1, by omega⟩)
          invFun := fun j ↦ if h : j.1 < n then Sum.inl ⟨j.1, h⟩
            else Sum.inr ⟨j.1 - n, by omega⟩
          left_inv := fun x ↦ by
            cases x with
            | inl i => simp [i.isLt]
            | inr i =>
              have hnot : ¬ n + i.1 < n := by omega
              simp [hnot]
          right_inv := fun j ↦ by
            by_cases hj : j.1 < n
            · simp [hj]
            · simp only [hj, ↓reduceDIte, Sum.elim_inr]
              exact Fin.ext (show n + (j.1 - n) = j.1 by omega) }
      rw [← Fintype.prod_equiv e' (fun x ↦ P (u (e' x))) (fun j ↦ P (u j)) (fun _ ↦ rfl),
        Fintype.prod_sum_type]
      rfl
    have hcomp : φ ∘ ψ = id := by
      funext ⟨s₁, s₂⟩
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · simp [φ, ψ]
      · have hnot : ¬ n + i.1 < n := by omega
        dsimp only [Function.comp_apply, id_eq, φ, ψ]
        simp only [hnot, ↓reduceDIte]
        exact congrArg s₂ (Fin.ext (by simp))
    rw [← hψ_map, Measure.map_apply hψ_meas (hφ_meas (hs.prod ht)), ← Set.preimage_comp, hcomp,
      Set.preimage_id, Measure.prod_prod]
  exact HasLaw.comp ⟨hφ_meas.aemeasurable, hmap⟩ hpi

/-- The **transductive localized prior**
$\pi_{-\frac{\beta}{6}(R_n + R'_n)}(d\theta) \propto \exp(-\frac{\beta}{6}(R_n(f_\theta) +
R'_n(f_\theta)))\,\pi(d\theta)$ on a split $2n$-sample $p = (S, S')$. -/
noncomputable def transductiveLocalizedPrior [MeasurableSpace Θ] {n : ℕ} (β : ℝ)
    (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ) (f : Θ → 𝒳 → ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) : Measure Θ :=
  (π p).tilted (fun θ ↦ -(β / 6) * (empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (f θ) +
    empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f θ)))

/-- Defining formula for `transductiveLocalizedPrior`. -/
theorem transductiveLocalizedPrior_def [MeasurableSpace Θ] {n : ℕ} (β : ℝ)
    (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ) (f : Θ → 𝒳 → ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    transductiveLocalizedPrior β π f p =
      (π p).tilted (fun θ ↦ -(β / 6) *
        (empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (f θ) +
          empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f θ))) := by rfl

private lemma empiricalRisk_coordSwap_add {n : ℕ} (g : 𝒳 → ℝ) (ε : Fin n → Bool)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    empiricalRisk (fun i ↦ ((coordSwap ε p).1 i).1) (fun i ↦ ((coordSwap ε p).1 i).2) g +
        empiricalRisk (fun i ↦ ((coordSwap ε p).2 i).1) (fun i ↦ ((coordSwap ε p).2 i).2) g =
      empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) g +
        empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) g := by
  simp_rw [empiricalRisk_def, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hc : ε i <;> simp [coordSwap_def, hc]
  ring

/-- `transductiveLocalizedPrior` is exactly `coordSwap`-invariant whenever $\pi$ is
`coordSwap`-invariant. -/
theorem transductiveLocalizedPrior_coordSwap [MeasurableSpace Θ] {n : ℕ} (β : ℝ)
    (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ) (f : Θ → 𝒳 → ℝ)
    (ε : Fin n → Bool) (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ))
    (hπ_swap : π (coordSwap ε p) = π p) :
    transductiveLocalizedPrior β π f (coordSwap ε p) = transductiveLocalizedPrior β π f p := by
  rw [transductiveLocalizedPrior_def, transductiveLocalizedPrior_def, hπ_swap]
  congr 1; ext θ
  rw [empiricalRisk_coordSwap_add]

/-- `transductiveLocalizedPrior` is a probability measure whenever $\beta \ge 0$, $\pi(p)$ is a
probability measure, and the evaluations $f_\cdot(X_i)$ are measurable. -/
theorem isProbabilityMeasure_transductiveLocalizedPrior [MeasurableSpace Θ] {n : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) {π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ}
    {f : Θ → 𝒳 → ℝ} (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ))
    [IsProbabilityMeasure (π p)]
    (hf : ∀ x, Measurable (fun θ ↦ f θ x)) :
    IsProbabilityMeasure (transductiveLocalizedPrior β π f p) := by
  rw [transductiveLocalizedPrior_def]
  have hm : Measurable (fun θ ↦ empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (f θ) +
      empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f θ)) :=
    (measurable_empiricalRisk _ fun i ↦ hf _).add (measurable_empiricalRisk _ fun i ↦ hf _)
  exact isProbabilityMeasure_tilted (integrable_exp_neg_mul_of_nonneg (by positivity)
    hm.aemeasurable fun _ ↦ add_nonneg (empiricalRisk_nonneg _ _ _) (empiricalRisk_nonneg _ _ _))

/-- Preservation of nonnegative kernel `lintegral` measurability by `transductiveLocalizedPrior`
for bounded jointly measurable $f$. -/
theorem measurable_lintegral_transductiveLocalizedPrior [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ : 0 ≤ β)
    {π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ}
    (hπ_prob : ∀ p, IsProbabilityMeasure (π p))
    (hπ_meas : ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) →
      Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(π p)))
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    ∀ G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ≥0∞,
      Measurable (Function.uncurry G) →
      Measurable (fun p ↦ ∫⁻ θ, G p θ ∂(transductiveLocalizedPrior β π f p)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let w : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Θ → ℝ := fun p θ ↦
    -(β / 6) * (empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (f θ) +
      empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f θ))
  have hw_meas : Measurable (Function.uncurry w) := by
    have hR1 : Measurable (fun x : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) × Θ ↦
        empiricalRisk (fun i ↦ (x.1.1 i).1) (fun i ↦ (x.1.1 i).2) (f x.2)) := by
      simp_rw [empiricalRisk_def]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        ((hf_meas.comp (measurable_snd.prodMk (measurable_fst.comp
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))))).sub
          (measurable_snd.comp ((measurable_pi_apply i).comp
            (measurable_fst.comp measurable_fst)))).pow_const 2).div measurable_const
    have hR2 : Measurable (fun x : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) × Θ ↦
        empiricalRisk (fun i ↦ (x.1.2 i).1) (fun i ↦ (x.1.2 i).2) (f x.2)) := by
      simp_rw [empiricalRisk_def]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        ((hf_meas.comp (measurable_snd.prodMk (measurable_fst.comp
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))))).sub
          (measurable_snd.comp ((measurable_pi_apply i).comp
            (measurable_snd.comp measurable_fst)))).pow_const 2).div measurable_const
    exact measurable_const.mul (hR1.add hR2)
  have hw_bdd : ∀ p, ∃ C, ∀ θ, |w p θ| ≤ C := by
    intro p
    let C : ℝ := (β / 6) * (((∑ i : Fin n, (b + |(p.1 i).2|) ^ 2) / (n : ℝ)) +
      ((∑ i : Fin n, (b + |(p.2 i).2|) ^ 2) / (n : ℝ)))
    refine ⟨C, fun θ ↦ ?_⟩
    have hR (s : Fin n → 𝒳 × ℝ) :
        empiricalRisk (fun i ↦ (s i).1) (fun i ↦ (s i).2) (f θ) ≤
          (∑ i : Fin n, (b + |(s i).2|) ^ 2) / (n : ℝ) := by
      rw [empiricalRisk_def]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hn_pos.le
      have h1 : |f θ (s i).1 - (s i).2| ≤ b + |(s i).2| := by
        have := abs_sub_le (f θ (s i).1) 0 (s i).2
        simp only [sub_zero, zero_sub, abs_neg] at this
        linarith [hf_bdd θ (s i).1]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsum_nn : 0 ≤ empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (f θ) +
        empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f θ) :=
      add_nonneg (empiricalRisk_nonneg _ _ _) (empiricalRisk_nonneg _ _ _)
    dsimp only [w, C]
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hsum_nn]
    exact mul_le_mul_of_nonneg_left (add_le_add (hR p.1) (hR p.2)) (by positivity)
  exact measurable_lintegral_tilted_family hπ_prob hπ_meas hw_meas hw_bdd

end SplitAndLocalizedPrior

/-! ### 2. Transductive Two-Sample Suprema and Swap-MGF Bounds -/

section TransductiveSuprema

variable {Θ 𝒳 : Type*} [MeasurableSpace Θ]

private lemma memLp_two_of_bdd {ρ : Measure Θ} [IsFiniteMeasure ρ] {f : Θ → 𝒳 → ℝ} {b : ℝ}
    (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) (x : 𝒳) :
    MemLp (fun θ ↦ f θ x) 2 ρ :=
  MemLp.of_bound (hf_meas x).aestronglyMeasurable b
    (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd θ x)

private lemma integrable_empiricalNormSq_sub_bdd {n : ℕ} {ρ : Measure Θ} [IsFiniteMeasure ρ]
    (X : Fin n → 𝒳) {f : Θ → 𝒳 → ℝ} {g₀ : 𝒳 → ℝ} {b : ℝ}
    (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    Integrable (fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - g₀ x)) ρ := by
  simp_rw [empiricalNormSq_def]
  refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).div_const (n : ℝ)
  exact ((memLp_two_of_bdd hf_meas hf_bdd (X i)).sub (memLp_const (g₀ (X i)))).integrable_sq

private lemma sq_sub_le_four_sq {b u v : ℝ} (hu : |u| ≤ b) (hv : |v| ≤ b) :
    (u - v) ^ 2 ≤ 4 * b ^ 2 := by
  have hd : |u - v| ≤ 2 * b := by
    have := abs_sub_le u 0 v
    simp only [sub_zero, zero_sub, abs_neg] at this; linarith
  have hsq : |u - v| ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hsq; linarith

/-- First two-sample PAC-Bayesian supremum term in the transductive decomposition, evaluated at
reference predictor $f_{\theta'}$. -/
noncomputable def transductiveTermA {n : ℕ} (β : ℝ) (ν : Measure Θ) (f : Θ → 𝒳 → ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (θ' : Θ) : ℝ :=
  twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12) ν f (f θ') p

/-- Defining formula for `transductiveTermA`. -/
theorem transductiveTermA_def {n : ℕ} (β : ℝ) (ν : Measure Θ) (f : Θ → 𝒳 → ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (θ' : Θ) :
    transductiveTermA β ν f p θ' =
      twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12) ν f (f θ') p := by rfl

/-- Second two-sample PAC-Bayesian supremum term (linear in $\rho$, capturing empirical norm
comparison) for any reference predictor $g_0$. -/
noncomputable def transductiveNormSup {n : ℕ} (β : ℝ) (ν : Measure Θ) (f : Θ → 𝒳 → ℝ)
    (g₀ : 𝒳 → ℝ) (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) : ℝ :=
  ⨆ ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤},
    ((β / 2 : ℝ) * (∫ θ, empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x) ∂ρ.1 -
        ∫ θ, empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) ∂ρ.1) -
      (β / 12 : ℝ) * (∫ θ, empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) ∂ρ.1 +
        ∫ θ, empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x) ∂ρ.1) -
      (klDiv ρ.1 ν).toReal)

/-- Defining formula for `transductiveNormSup`. -/
theorem transductiveNormSup_def {n : ℕ} (β : ℝ) (ν : Measure Θ) (f : Θ → 𝒳 → ℝ)
    (g₀ : 𝒳 → ℝ) (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    transductiveNormSup β ν f g₀ p =
      ⨆ ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤},
        ((β / 2 : ℝ) * (∫ θ, empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x) ∂ρ.1 -
            ∫ θ, empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) ∂ρ.1) -
          (β / 12 : ℝ) * (∫ θ, empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) ∂ρ.1 +
            ∫ θ, empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x) ∂ρ.1) -
          (klDiv ρ.1 ν).toReal) := by rfl

/-- Specialization of `transductiveNormSup` to $g_0 = f_{\theta'}$ for the pointwise-in-$\theta'$
transductive decomposition. -/
noncomputable def transductiveTermB {n : ℕ} (β : ℝ) (ν : Measure Θ) (f : Θ → 𝒳 → ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (θ' : Θ) : ℝ :=
  transductiveNormSup β ν f (f θ') p

/-- Defining formula for `transductiveTermB`. -/
theorem transductiveTermB_def {n : ℕ} (β : ℝ) (ν : Measure Θ) (f : Θ → 𝒳 → ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (θ' : Θ) :
    transductiveTermB β ν f p θ' = transductiveNormSup β ν f (f θ') p := by rfl

/-- Closed-form Donsker–Varadhan evaluation of `transductiveNormSup` as a log-partition function
under $\nu$. -/
theorem transductiveNormSup_eq_log_integral_exp {n : ℕ} (hn : 0 < n) {β b : ℝ}
    (ν : Measure Θ) [IsProbabilityMeasure ν] {f : Θ → 𝒳 → ℝ}
    (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {g₀ : 𝒳 → ℝ} (hg₀_bdd : ∀ x, |g₀ x| ≤ b)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    transductiveNormSup β ν f g₀ p =
      Real.log (∫ θ, Real.exp
        ((β / 2 : ℝ) * (empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x) -
            empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x)) -
          (β / 12 : ℝ) * (empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) +
            empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x))) ∂ν) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let X₁ : Fin n → 𝒳 := fun i ↦ (p.1 i).1
  let X₂ : Fin n → 𝒳 := fun i ↦ (p.2 i).1
  let ψ : Θ → ℝ := fun θ ↦
    (β / 2 : ℝ) * (empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x) -
        empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x)) -
      (β / 12 : ℝ) * (empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) +
        empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x))
  have hψ_meas : Measurable ψ :=
    (((measurable_empiricalNormSq_sub (fun i ↦ hf_meas (X₂ i)) g₀).sub
        (measurable_empiricalNormSq_sub (fun i ↦ hf_meas (X₁ i)) g₀)).const_mul (β / 2)).sub
      (((measurable_empiricalNormSq_sub (fun i ↦ hf_meas (X₁ i)) g₀).add
        (measurable_empiricalNormSq_sub (fun i ↦ hf_meas (X₂ i)) g₀)).const_mul (β / 12))
  have hN_le (X : Fin n → 𝒳) (θ : Θ) : empiricalNormSq X (fun x ↦ f θ x - g₀ x) ≤ 4 * b ^ 2 := by
    rw [empiricalNormSq_def, div_le_iff₀ hn_pos]
    calc ∑ i : Fin n, (f θ (X i) - g₀ (X i)) ^ 2 ≤ ∑ _i : Fin n, (4 * b ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ sq_sub_le_four_sq (hf_bdd θ (X i)) (hg₀_bdd (X i))
      _ = 4 * b ^ 2 * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hψ_bdd : ∃ C, ∀ θ, |ψ θ| ≤ C := by
    refine ⟨(8 / 3 : ℝ) * |β| * b ^ 2, fun θ ↦ ?_⟩
    have h1 := empiricalNormSq_nonneg X₁ (fun x ↦ f θ x - g₀ x)
    have h2 := empiricalNormSq_nonneg X₂ (fun x ↦ f θ x - g₀ x)
    have hb1 := hN_le X₁ θ; have hb2 := hN_le X₂ θ
    have hdiff : |empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x) -
        empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x)| ≤ 4 * b ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    have hsum : |empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) +
        empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x)| ≤ 8 * b ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    have h_tri := abs_sub_le ((β / 2 : ℝ) * (empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x) -
        empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x))) 0
      ((β / 12 : ℝ) * (empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) +
        empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x)))
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_div, abs_div,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)] at h_tri
    have hA1 : (|β| / 2) * |empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x) -
        empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x)| ≤ (|β| / 2) * (4 * b ^ 2) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hA2 : (|β| / 12) * |empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) +
        empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x)| ≤ (|β| / 12) * (8 * b ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    dsimp only [ψ] at h_tri ⊢; linarith
  have h_eq (ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤}) :
      ((β / 2 : ℝ) * (∫ θ, empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x) ∂ρ.1 -
          ∫ θ, empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) ∂ρ.1) -
        (β / 12 : ℝ) * (∫ θ, empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) ∂ρ.1 +
          ∫ θ, empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x) ∂ρ.1) -
        (klDiv ρ.1 ν).toReal) = ∫ θ, ψ θ ∂ρ.1 - (klDiv ρ.1 ν).toReal := by
    have : IsProbabilityMeasure ρ.1 := ρ.2.1
    have hI1 := integrable_empiricalNormSq_sub_bdd (ρ := ρ.1) (g₀ := g₀) X₁ hf_meas hf_bdd
    have hI2 := integrable_empiricalNormSq_sub_bdd (ρ := ρ.1) (g₀ := g₀) X₂ hf_meas hf_bdd
    have hsub1 : Integrable (fun θ ↦ empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x) -
        empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x)) ρ.1 := hI2.sub hI1
    have hadd1 : Integrable (fun θ ↦ empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) +
        empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x)) ρ.1 := hI1.add hI2
    dsimp only [ψ]
    rw [integral_sub (hsub1.const_mul _) (hadd1.const_mul _),
      integral_const_mul, integral_const_mul, integral_sub hI2 hI1, integral_add hI1 hI2]
  rw [transductiveNormSup_def, iSup_congr h_eq]
  have h_img : (Set.range fun ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤} ↦
        ∫ θ, ψ θ ∂ρ.1 - (klDiv ρ.1 ν).toReal) =
      (fun ρ : Measure Θ ↦ ∫ θ, ψ θ ∂ρ - (klDiv ρ ν).toReal) ''
        {ρ : Measure Θ | IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤} := by
    ext y; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred]
    exact ⟨fun ⟨⟨x, hx1, hx2⟩, hy⟩ ↦ ⟨x, ⟨hx1, hx2⟩, hy⟩,
      fun ⟨x, ⟨hx1, hx2⟩, hy⟩ ↦ ⟨⟨x, hx1, hx2⟩, hy⟩⟩
  rw [iSup, h_img]
  exact sup_integral_sub_toReal_klDiv_eq_log_integral_exp hψ_meas hψ_bdd

/-- Specialization of `transductiveNormSup` at any posterior $\rho$ with $D_{\mathrm{KL}}(\rho,
\nu) \neq \top$. -/
theorem le_transductiveNormSup {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ : 0 ≤ β)
    (ν ρ : Measure Θ) [IsProbabilityMeasure ρ] (hkl : klDiv ρ ν ≠ ⊤)
    {f : Θ → 𝒳 → ℝ} (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {g₀ : 𝒳 → ℝ} (hg₀_bdd : ∀ x, |g₀ x| ≤ b)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    (β / 2 : ℝ) * (∫ θ, empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x) ∂ρ -
        ∫ θ, empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) ∂ρ) -
      (β / 12 : ℝ) * (∫ θ, empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) ∂ρ +
        ∫ θ, empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x) ∂ρ) -
      (klDiv ρ ν).toReal ≤ transductiveNormSup β ν f g₀ p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [transductiveNormSup_def]
  have hbnd : BddAbove (Set.range fun
      σ : {σ : Measure Θ // IsProbabilityMeasure σ ∧ klDiv σ ν ≠ ⊤} ↦
      (β / 2 : ℝ) * (∫ θ, empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x) ∂σ.1 -
          ∫ θ, empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) ∂σ.1) -
        (β / 12 : ℝ) * (∫ θ, empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) ∂σ.1 +
          ∫ θ, empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x) ∂σ.1) -
        (klDiv σ.1 ν).toReal) := by
    refine ⟨(β / 2) * (4 * b ^ 2), ?_⟩
    rintro _ ⟨σ, rfl⟩
    have : IsProbabilityMeasure σ.1 := σ.2.1
    have hI1 : 0 ≤ ∫ θ, empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) ∂σ.1 :=
      integral_nonneg fun _ ↦ empiricalNormSq_nonneg _ _
    have hI2 : 0 ≤ ∫ θ, empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x) ∂σ.1 :=
      integral_nonneg fun _ ↦ empiricalNormSq_nonneg _ _
    have hI2_le : ∫ θ, empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x) ∂σ.1 ≤
        4 * b ^ 2 := by
      refine (integral_mono (integrable_empiricalNormSq_sub_bdd (g₀ := g₀) _ hf_meas hf_bdd)
        (integrable_const (4 * b ^ 2)) fun θ ↦ ?_).trans_eq (by simp)
      rw [empiricalNormSq_def, div_le_iff₀ hn_pos]
      calc ∑ i : Fin n, (f θ (p.2 i).1 - g₀ (p.2 i).1) ^ 2 ≤ ∑ _i : Fin n, (4 * b ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ sq_sub_le_four_sq (hf_bdd θ _) (hg₀_bdd _)
        _ = 4 * b ^ 2 * (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    nlinarith [ENNReal.toReal_nonneg (a := klDiv σ.1 ν)]
  exact le_ciSup hbnd ⟨ρ, inferInstance, hkl⟩

/-- Pointwise coordinate-swap MGF bound for `transductiveNormSup`: whenever
$0 \le \beta$ and $6 b^2 \beta \le n$,
$\frac{1}{2^n}\sum_{\varepsilon} \exp(\mathrm{transductiveNormSup}\;\beta\;\nu\;f\;g_0\;
(\mathrm{coordSwap}\;\varepsilon\;p)) \le 1$. -/
theorem transductiveNormSup_swap_mgf_le_one {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ : 0 ≤ β)
    (h_cond : 6 * b ^ 2 * β ≤ (n : ℝ)) (ν : Measure Θ) [IsProbabilityMeasure ν]
    {f : Θ → 𝒳 → ℝ} (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {g₀ : 𝒳 → ℝ} (hg₀_bdd : ∀ x, |g₀ x| ≤ b)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
      Real.exp (transductiveNormSup β ν f g₀ (coordSwap ε p)) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let ψ (ε : Fin n → Bool) (θ : Θ) : ℝ :=
    (β / 2 : ℝ) * (empiricalNormSq (fun i ↦ ((coordSwap ε p).2 i).1) (fun x ↦ f θ x - g₀ x) -
        empiricalNormSq (fun i ↦ ((coordSwap ε p).1 i).1) (fun x ↦ f θ x - g₀ x)) -
      (β / 12 : ℝ) * (empiricalNormSq (fun i ↦ ((coordSwap ε p).1 i).1) (fun x ↦ f θ x - g₀ x) +
        empiricalNormSq (fun i ↦ ((coordSwap ε p).2 i).1) (fun x ↦ f θ x - g₀ x))
  have hψ_meas (ε : Fin n → Bool) : Measurable (ψ ε) :=
    (((measurable_empiricalNormSq_sub (fun i ↦ hf_meas _) g₀).sub
        (measurable_empiricalNormSq_sub (fun i ↦ hf_meas _) g₀)).const_mul (β / 2)).sub
      (((measurable_empiricalNormSq_sub (fun i ↦ hf_meas _) g₀).add
        (measurable_empiricalNormSq_sub (fun i ↦ hf_meas _) g₀)).const_mul (β / 12))
  have hN_le (X : Fin n → 𝒳) (θ : Θ) : empiricalNormSq X (fun x ↦ f θ x - g₀ x) ≤ 4 * b ^ 2 := by
    rw [empiricalNormSq_def, div_le_iff₀ hn_pos]
    calc ∑ i : Fin n, (f θ (X i) - g₀ (X i)) ^ 2 ≤ ∑ _i : Fin n, (4 * b ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ sq_sub_le_four_sq (hf_bdd θ (X i)) (hg₀_bdd (X i))
      _ = 4 * b ^ 2 * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hexp_int (ε : Fin n → Bool) : Integrable (fun θ ↦ Real.exp (ψ ε θ)) ν :=
    Integrable.of_bound (hψ_meas ε).exp.aestronglyMeasurable (Real.exp ((14 / 3 : ℝ) * β * b ^ 2))
      (.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.mpr ?_
        have h1 := empiricalNormSq_nonneg (fun i ↦ ((coordSwap ε p).1 i).1) (fun x ↦ f θ x - g₀ x)
        have h2 := empiricalNormSq_nonneg (fun i ↦ ((coordSwap ε p).2 i).1) (fun x ↦ f θ x - g₀ x)
        have hb1 := hN_le (fun i ↦ ((coordSwap ε p).1 i).1) θ
        have hb2 := hN_le (fun i ↦ ((coordSwap ε p).2 i).1) θ
        dsimp only [ψ]; nlinarith)
  have h_eval (ε : Fin n → Bool) :
      Real.exp (transductiveNormSup β ν f g₀ (coordSwap ε p)) =
        ∫ θ, Real.exp (ψ ε θ) ∂ν := by
    rw [transductiveNormSup_eq_log_integral_exp hn ν hf_meas hf_bdd hg₀_bdd (coordSwap ε p)]
    exact Real.exp_log (integral_exp_pos (hexp_int ε))
  simp_rw [h_eval]
  rw [← integral_finsetSum Finset.univ fun ε _ ↦ hexp_int ε, ← integral_const_mul]
  refine (integral_mono ((integrable_finsetSum Finset.univ fun ε _ ↦ hexp_int ε).const_mul _)
    (integrable_const 1) fun θ ↦ ?_).trans_eq (by simp)
  let d₁ (i : Fin n) : ℝ := (f θ (p.1 i).1 - g₀ (p.1 i).1) ^ 2
  let d₂ (i : Fin n) : ℝ := (f θ (p.2 i).1 - g₀ (p.2 i).1) ^ 2
  let c (i : Fin n) : ℝ := (β / (2 * (n : ℝ))) * (d₂ i - d₁ i)
  let pen : ℝ := (β / (12 * (n : ℝ))) * ∑ i : Fin n, (d₁ i + d₂ i)
  have h_split (ε : Fin n → Bool) :
      Real.exp (ψ ε θ) = Real.exp (-pen) * Real.exp (∑ i : Fin n, rademacherSign (ε i) * c i) := by
    rw [← Real.exp_add]; congr 1
    dsimp only [ψ, pen, c]
    simp_rw [empiricalNormSq_def]
    have hdiff : (∑ i : Fin n, (f θ ((coordSwap ε p).2 i).1 - g₀ ((coordSwap ε p).2 i).1) ^ 2) /
          (n : ℝ) -
        (∑ i : Fin n, (f θ ((coordSwap ε p).1 i).1 - g₀ ((coordSwap ε p).1 i).1) ^ 2) / (n : ℝ) =
        (∑ i : Fin n, rademacherSign (ε i) * (d₂ i - d₁ i)) / (n : ℝ) := by
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [d₁, d₂]; cases hc : ε i <;> simp [coordSwap_def, hc, rademacherSign_def]
    have hadd : (∑ i : Fin n, (f θ ((coordSwap ε p).1 i).1 - g₀ ((coordSwap ε p).1 i).1) ^ 2) /
          (n : ℝ) +
        (∑ i : Fin n, (f θ ((coordSwap ε p).2 i).1 - g₀ ((coordSwap ε p).2 i).1) ^ 2) / (n : ℝ) =
        (∑ i : Fin n, (d₁ i + d₂ i)) / (n : ℝ) := by
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [d₁, d₂]; cases hc : ε i <;> simp [coordSwap_def, hc]; ring
    rw [hdiff, hadd]
    have hmul : ∑ i : Fin n, rademacherSign (ε i) * ((β / (2 * (n : ℝ))) * (d₂ i - d₁ i)) =
        (β / (2 * (n : ℝ))) * ∑ i : Fin n, rademacherSign (ε i) * (d₂ i - d₁ i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]; ring
  simp_rw [h_split, ← Finset.mul_sum]
  rw [show (1 / 2 ^ n : ℝ) * (Real.exp (-pen) *
      ∑ ε : Fin n → Bool, Real.exp (∑ i : Fin n, rademacherSign (ε i) * c i)) =
      Real.exp (-pen) * ((1 / 2 ^ n : ℝ) *
        ∑ ε : Fin n → Bool, Real.exp (∑ i : Fin n, rademacherSign (ε i) * c i)) by ring]
  refine (mul_le_mul_of_nonneg_left (sum_exp_rademacherSign_le c) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_one_iff]
  have hterm (i : Fin n) : (1 / 2 : ℝ) * (c i) ^ 2 ≤ (β / (12 * (n : ℝ))) * (d₁ i + d₂ i) := by
    have hd1_nn : 0 ≤ d₁ i := sq_nonneg _
    have hd2_nn : 0 ≤ d₂ i := sq_nonneg _
    have hd1_le : d₁ i ≤ 4 * b ^ 2 := sq_sub_le_four_sq (hf_bdd θ _) (hg₀_bdd _)
    have hd2_le : d₂ i ≤ 4 * b ^ 2 := sq_sub_le_four_sq (hf_bdd θ _) (hg₀_bdd _)
    have hdiff_sq : (d₂ i - d₁ i) ^ 2 ≤ (4 * b ^ 2) * (d₁ i + d₂ i) := by
      have h1 : |d₂ i - d₁ i| ≤ d₁ i + d₂ i := by rw [abs_le]; constructor <;> linarith
      have h2 : |d₂ i - d₁ i| ≤ 4 * b ^ 2 := by rw [abs_le]; constructor <;> linarith
      have h3 := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      rw [← sq, sq_abs] at h3; exact h3
    have h_lhs : (1 / 2 : ℝ) * (c i) ^ 2 = (β ^ 2 / (8 * (n : ℝ) ^ 2)) * (d₂ i - d₁ i) ^ 2 := by
      dsimp only [c]; ring
    rw [h_lhs]
    calc (β ^ 2 / (8 * (n : ℝ) ^ 2)) * (d₂ i - d₁ i) ^ 2
        ≤ (β ^ 2 / (8 * (n : ℝ) ^ 2)) * ((4 * b ^ 2) * (d₁ i + d₂ i)) :=
          mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
      _ = ((6 * b ^ 2 * β) / (n : ℝ)) * ((β / (12 * (n : ℝ))) * (d₁ i + d₂ i)) := by
          field_simp [hn_pos.ne']; ring
      _ ≤ 1 * ((β / (12 * (n : ℝ))) * (d₁ i + d₂ i)) :=
          mul_le_mul_of_nonneg_right ((div_le_one hn_pos).mpr h_cond) (by positivity)
      _ = (β / (12 * (n : ℝ))) * (d₁ i + d₂ i) := one_mul _
  have hsum : (1 / 2 : ℝ) * ∑ i : Fin n, (c i) ^ 2 ≤ pen := by
    dsimp only [pen]; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  linarith

/-- Measurability of `transductiveNormSup` for measurable families of priors, reference
predictors, and split samples. -/
theorem measurable_transductiveNormSup_family {A : Type*} [MeasurableSpace A] [MeasurableSpace 𝒳]
    {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ : 0 ≤ β)
    {ν : A → Measure Θ} (hν_prob : ∀ a, IsProbabilityMeasure (ν a))
    (hν_meas : ∀ G : A → Θ → ℝ≥0∞, Measurable (Function.uncurry G) →
      Measurable (fun a ↦ ∫⁻ θ, G a θ ∂(ν a)))
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {g₀ : A → 𝒳 → ℝ} (hg₀_bdd : ∀ a x, |g₀ a x| ≤ b)
    {p : A → (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)} (hp_meas : Measurable p)
    (hg₀_meas1 : ∀ i, Measurable (fun a ↦ g₀ a ((p a).1 i).1))
    (hg₀_meas2 : ∀ i, Measurable (fun a ↦ g₀ a ((p a).2 i).1)) :
    Measurable (fun a ↦ transductiveNormSup β (ν a) f (g₀ a) (p a)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  let ψ : A → Θ → ℝ := fun a θ ↦
    (β / 2 : ℝ) * (empiricalNormSq (fun i ↦ ((p a).2 i).1) (fun x ↦ f θ x - g₀ a x) -
        empiricalNormSq (fun i ↦ ((p a).1 i).1) (fun x ↦ f θ x - g₀ a x)) -
      (β / 12 : ℝ) * (empiricalNormSq (fun i ↦ ((p a).1 i).1) (fun x ↦ f θ x - g₀ a x) +
        empiricalNormSq (fun i ↦ ((p a).2 i).1) (fun x ↦ f θ x - g₀ a x))
  have hψ_meas : Measurable (Function.uncurry ψ) := by
    have hp1_x (i : Fin n) : Measurable (fun a ↦ ((p a).1 i).1) :=
      measurable_fst.comp ((measurable_pi_apply i).comp (measurable_fst.comp hp_meas))
    have hp2_x (i : Fin n) : Measurable (fun a ↦ ((p a).2 i).1) :=
      measurable_fst.comp ((measurable_pi_apply i).comp (measurable_snd.comp hp_meas))
    have hN1 : Measurable (fun x : A × Θ ↦
        empiricalNormSq (fun i ↦ ((p x.1).1 i).1) (fun u ↦ f x.2 u - g₀ x.1 u)) := by
      simp_rw [empiricalNormSq_def]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        ((hf_meas.comp (measurable_snd.prodMk ((hp1_x i).comp measurable_fst))).sub
          ((hg₀_meas1 i).comp measurable_fst)).pow_const 2).div measurable_const
    have hN2 : Measurable (fun x : A × Θ ↦
        empiricalNormSq (fun i ↦ ((p x.1).2 i).1) (fun u ↦ f x.2 u - g₀ x.1 u)) := by
      simp_rw [empiricalNormSq_def]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        ((hf_meas.comp (measurable_snd.prodMk ((hp2_x i).comp measurable_fst))).sub
          ((hg₀_meas2 i).comp measurable_fst)).pow_const 2).div measurable_const
    exact ((hN2.sub hN1).const_mul (β / 2)).sub ((hN1.add hN2).const_mul (β / 12))
  have h_eq : (fun a ↦ transductiveNormSup β (ν a) f (g₀ a) (p a)) =
      fun a ↦ Real.log (∫⁻ θ, ENNReal.ofReal (Real.exp (ψ a θ)) ∂(ν a)).toReal := by
    ext a
    have := hν_prob a
    rw [transductiveNormSup_eq_log_integral_exp hn (ν a) hf_x hf_bdd (hg₀_bdd a) (p a)]
    have hN_le (X : Fin n → 𝒳) (θ : Θ) :
        empiricalNormSq X (fun x ↦ f θ x - g₀ a x) ≤ 4 * b ^ 2 := by
      rw [empiricalNormSq_def, div_le_iff₀ hn_pos]
      calc ∑ i : Fin n, (f θ (X i) - g₀ a (X i)) ^ 2 ≤ ∑ _i : Fin n, (4 * b ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ sq_sub_le_four_sq (hf_bdd θ (X i)) (hg₀_bdd a (X i))
        _ = 4 * b ^ 2 * (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hexp_int : Integrable (fun θ ↦ Real.exp (ψ a θ)) (ν a) :=
      Integrable.of_bound
        ((hψ_meas.comp (measurable_const.prodMk measurable_id)).exp).aestronglyMeasurable
        (Real.exp ((14 / 3 : ℝ) * β * b ^ 2)) (.of_forall fun θ ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          refine Real.exp_le_exp.mpr ?_
          have h1 := empiricalNormSq_nonneg (fun i ↦ ((p a).1 i).1) (fun x ↦ f θ x - g₀ a x)
          have h2 := empiricalNormSq_nonneg (fun i ↦ ((p a).2 i).1) (fun x ↦ f θ x - g₀ a x)
          have hb1 := hN_le (fun i ↦ ((p a).1 i).1) θ
          have hb2 := hN_le (fun i ↦ ((p a).2 i).1) θ
          dsimp only [ψ]; nlinarith)
    congr 1
    rw [← ofReal_integral_eq_lintegral_ofReal hexp_int (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  rw [h_eq]
  exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    (hν_meas _ (ENNReal.measurable_ofReal.comp hψ_meas.exp)))

/-- Uniform boundedness and `γ`-integrability of `transductiveTermA β ν f p` for fixed `p`. -/
theorem integrable_transductiveTermA [MeasurableSpace 𝒳] {n : ℕ} (hn : 0 < n) {β b : ℝ}
    (hβ : 0 ≤ β) (hb : 0 ≤ b) (ν γ : Measure Θ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure γ] {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_bdd : ∀ θ x, |f θ x| ≤ b) (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    Integrable (transductiveTermA β ν f p) γ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  have hm : Measurable (transductiveTermA β ν f p) := by
    have h_eq : transductiveTermA β ν f p =
        fun θ' ↦ twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12) ν f (f θ') p :=
      funext (transductiveTermA_def β ν f p)
    rw [h_eq]
    exact measurable_twoSamplePacBayesSup_family hn (by positivity) (by positivity) hb
      (fun _ ↦ inferInstance)
      (fun G hG ↦ hG.lintegral_prod_right')
      hf_meas hf_bdd (fun θ' x ↦ hf_bdd θ' x)
      measurable_const (fun i ↦ hf_x (p.1 i).1) (fun i ↦ hf_x (p.2 i).1)
  let X₁ : Fin n → 𝒳 := fun i ↦ (p.1 i).1
  let Y₁ : Fin n → ℝ := fun i ↦ (p.1 i).2
  let X₂ : Fin n → 𝒳 := fun i ↦ (p.2 i).1
  let Y₂ : Fin n → ℝ := fun i ↦ (p.2 i).2
  have hR_le (X : Fin n → 𝒳) (Y : Fin n → ℝ) {g : 𝒳 → ℝ} (hg : ∀ x, |g x| ≤ b) :
      empiricalRisk X Y g ≤ (∑ i : Fin n, (b + |Y i|) ^ 2) / (n : ℝ) := by
    rw [empiricalRisk_def]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hn_pos.le
    have h1 : |g (X i) - Y i| ≤ b + |Y i| := by
      have := abs_sub_le (g (X i)) 0 (Y i)
      simp only [sub_zero, zero_sub, abs_neg] at this; linarith [hg (X i)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  let M₁ : ℝ := (∑ i : Fin n, (b + |Y₁ i|) ^ 2) / (n : ℝ)
  let M₂ : ℝ := (∑ i : Fin n, (b + |Y₂ i|) ^ 2) / (n : ℝ)
  let C : ℝ := ((5 / 3 : ℝ) * β) * (2 * M₁ + 2 * M₂) + (β / 12) * (8 * b ^ 2)
  refine Integrable.of_bound hm.aestronglyMeasurable C (.of_forall fun θ' ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hupper : transductiveTermA β ν f p θ' ≤ C := by
    have : Nonempty {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤} :=
      ⟨⟨ν, inferInstance, by simp⟩⟩
    rw [transductiveTermA_def, twoSamplePacBayesSup_def]
    refine ciSup_le fun ρ ↦ ?_
    have : IsProbabilityMeasure ρ.1 := ρ.2.1
    have hRρ2 := hR_le X₂ Y₂ (abs_mixturePredictor_le_of_bdd (ρ := ρ.1) hb hf_bdd)
    have hRθ1 := hR_le X₁ Y₁ (hf_bdd θ')
    have hV_nn : 0 ≤ (β / 12) * ∫ θ, (empiricalNormSq X₁ (fun x ↦ f θ x - f θ' x) +
        empiricalNormSq X₂ (fun x ↦ f θ x - f θ' x)) ∂ρ.1 :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦
        add_nonneg (empiricalNormSq_nonneg _ _) (empiricalNormSq_nonneg _ _))
    have hdiff_le : (empiricalRisk X₂ Y₂ (mixturePredictor f ρ.1) -
          empiricalRisk X₁ Y₁ (mixturePredictor f ρ.1)) -
        (empiricalRisk X₂ Y₂ (f θ') - empiricalRisk X₁ Y₁ (f θ')) ≤ M₂ + M₁ := by
      linarith [empiricalRisk_nonneg X₁ Y₁ (mixturePredictor f ρ.1),
        empiricalRisk_nonneg X₂ Y₂ (f θ')]
    have h1 := mul_le_mul_of_nonneg_left hdiff_le (show 0 ≤ (5 / 3 : ℝ) * β by positivity)
    have hM1_nn : 0 ≤ M₁ := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le
    have hM2_nn : 0 ≤ M₂ := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le
    dsimp only [C]
    nlinarith [ENNReal.toReal_nonneg (a := klDiv ρ.1 ν)]
  have hlower : -C ≤ transductiveTermA β ν f p θ' := by
    rw [transductiveTermA_def]
    have hle := le_twoSamplePacBayesSup (κ₁ := (5 / 3 : ℝ) * β) (κ₂ := β / 12)
      (by positivity) (by positivity) hb ν ν (by simp) hf_bdd (g₀ := f θ') p
    have hRν1 := hR_le X₁ Y₁ (abs_mixturePredictor_le_of_bdd (ρ := ν) hb hf_bdd)
    have hRν2 := hR_le X₂ Y₂ (abs_mixturePredictor_le_of_bdd (ρ := ν) hb hf_bdd)
    have hRθ1 := hR_le X₁ Y₁ (hf_bdd θ')
    have hRθ2 := hR_le X₂ Y₂ (hf_bdd θ')
    have hV_le : ∫ θ, (empiricalNormSq X₁ (fun x ↦ f θ x - f θ' x) +
        empiricalNormSq X₂ (fun x ↦ f θ x - f θ' x)) ∂ν ≤ 8 * b ^ 2 := by
      refine (integral_mono
        ((integrable_empiricalNormSq_sub_bdd (g₀ := f θ') X₁ hf_x hf_bdd).add
          (integrable_empiricalNormSq_sub_bdd (g₀ := f θ') X₂ hf_x hf_bdd))
        (integrable_const (8 * b ^ 2)) fun θ ↦ ?_).trans_eq (by simp)
      simp only [Pi.add_apply]
      linarith [empiricalNormSq_sub_le_four_mul_sq hn X₁ (hf_bdd θ) (hf_bdd θ'),
        empiricalNormSq_sub_le_four_mul_sq hn X₂ (hf_bdd θ) (hf_bdd θ')]
    have hdiff_ge : -(M₁ + M₂) ≤ (empiricalRisk X₂ Y₂ (mixturePredictor f ν) -
          empiricalRisk X₁ Y₁ (mixturePredictor f ν)) -
        (empiricalRisk X₂ Y₂ (f θ') - empiricalRisk X₁ Y₁ (f θ')) := by
      linarith [empiricalRisk_nonneg X₂ Y₂ (mixturePredictor f ν),
        empiricalRisk_nonneg X₁ Y₁ (f θ')]
    have h1 := mul_le_mul_of_nonneg_left hdiff_ge (show 0 ≤ (5 / 3 : ℝ) * β by positivity)
    have h2 := mul_le_mul_of_nonneg_left hV_le (show 0 ≤ β / 12 by positivity)
    have hM1_nn : 0 ≤ M₁ := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le
    have hM2_nn : 0 ≤ M₂ := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le
    rw [klDiv_self, ENNReal.toReal_zero, sub_zero] at hle
    dsimp only [C]
    nlinarith
  exact ⟨hlower, hupper⟩

/-- Uniform boundedness and `γ`-integrability of `transductiveTermB β ν f p` for fixed `p`. -/
theorem integrable_transductiveTermB [MeasurableSpace 𝒳] {n : ℕ} (hn : 0 < n) {β b : ℝ}
    (hβ : 0 ≤ β) (ν γ : Measure Θ) [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_bdd : ∀ θ x, |f θ x| ≤ b) (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    Integrable (transductiveTermB β ν f p) γ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  have hm : Measurable (transductiveTermB β ν f p) := by
    have h_eq : transductiveTermB β ν f p = fun θ' ↦ transductiveNormSup β ν f (f θ') p :=
      funext (transductiveTermB_def β ν f p)
    rw [h_eq]
    exact measurable_transductiveNormSup_family hn hβ (fun _ ↦ inferInstance)
      (fun G hG ↦ hG.lintegral_prod_right') hf_meas hf_bdd (fun θ' x ↦ hf_bdd θ' x)
      measurable_const (fun i ↦ hf_x (p.1 i).1) (fun i ↦ hf_x (p.2 i).1)
  refine Integrable.of_bound hm.aestronglyMeasurable ((14 / 3 : ℝ) * β * b ^ 2)
    (.of_forall fun θ' ↦ ?_)
  rw [Real.norm_eq_abs, transductiveTermB_def,
    transductiveNormSup_eq_log_integral_exp hn ν hf_x hf_bdd (hf_bdd θ') p]
  have hN_le (X : Fin n → 𝒳) (θ : Θ) : empiricalNormSq X (fun x ↦ f θ x - f θ' x) ≤ 4 * b ^ 2 := by
    rw [empiricalNormSq_def, div_le_iff₀ hn_pos]
    calc ∑ i : Fin n, (f θ (X i) - f θ' (X i)) ^ 2 ≤ ∑ _i : Fin n, (4 * b ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ sq_sub_le_four_sq (hf_bdd θ (X i)) (hf_bdd θ' (X i))
      _ = 4 * b ^ 2 * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let ψ : Θ → ℝ := fun θ ↦
    (β / 2 : ℝ) * (empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - f θ' x) -
        empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - f θ' x)) -
      (β / 12 : ℝ) * (empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - f θ' x) +
        empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - f θ' x))
  have hψ_meas : Measurable ψ :=
    (((measurable_empiricalNormSq_sub (fun i ↦ hf_x _) (f θ')).sub
        (measurable_empiricalNormSq_sub (fun i ↦ hf_x _) (f θ'))).const_mul (β / 2)).sub
      (((measurable_empiricalNormSq_sub (fun i ↦ hf_x _) (f θ')).add
        (measurable_empiricalNormSq_sub (fun i ↦ hf_x _) (f θ'))).const_mul (β / 12))
  have hψ_bdd : ∀ θ, |ψ θ| ≤ (14 / 3 : ℝ) * β * b ^ 2 := fun θ ↦ by
    have h1 := empiricalNormSq_nonneg (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - f θ' x)
    have h2 := empiricalNormSq_nonneg (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - f θ' x)
    have hb1 := hN_le (fun i ↦ (p.1 i).1) θ
    have hb2 := hN_le (fun i ↦ (p.2 i).1) θ
    dsimp only [ψ]; rw [abs_le]; constructor <;> nlinarith
  exact abs_log_integral_exp_le (integrable_exp_of_abs_le hψ_meas.aemeasurable hψ_bdd) hψ_bdd

end TransductiveSuprema

end Papers.arxiv_2306_17151
