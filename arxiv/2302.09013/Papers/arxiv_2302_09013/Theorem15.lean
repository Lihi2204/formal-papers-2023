module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v1),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09013.UnevenEdgesCase
public import Papers.arxiv_2302_09013.EvenEdgesCase
public import Papers.arxiv_2302_09013.BinomialConcentration

/-!
# Lemma 3.1 and Theorem 1.5 (Random-Restriction Bias Lower Bound)

Completion of the main structural random-restriction bias lower bounds of Xi Chen and Cassandra
Marcussen, *"Uniformity Testing over Hypergrids with Subcube Conditioning"* (`arXiv:2302.09013v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Lemma 3.1** (`lemma3_1`, `main.tex:323-339`): combines `sec4_2_case_split`,
  `lemma3_1_case1` (uneven edges), and `lemma3_1_case2` (repaired fiber-peeling even edges) to
  lower-bound the sum of expected conditioned bias norms at restriction sizes `t` and `t + 1`.
- **Theorem 1.5** (`theorem1_5`, `main.tex:224-227, 1547-1576`): lifts
  `lemma3_1` from fixed-size restrictions $\mathcal{D}(t, p)$ to Bernoulli random restrictions
  $\mathcal{D}_\sigma(p)$ via binomial concentration on `bernoulliBand`, adjacent weight comparison
  `bernoulliBand_weight_succ_ge`, and the weighted log-ratio inequality `weighted_div_log_pow_ge`.
- **Equation (14) corollary** (`theorem1_5_of_eq11`, `main.tex:514-517`): specializes `theorem1_5`
  to the main case of `SubCondUni` where `exp(-σ n / 10) ≤ ε / 8` and `σ ≤ 1 / 2`.

Our repaired Case 2 hypergraph fiber-peeling proof achieves the sharper alphabet dependence
`m ^ 5` (`≤ m ^ (15 / 2)` for `m ≥ 2`) in both `lemma3_1` and `theorem1_5`.

## Main declarations

- `Papers.arxiv_2302_09013.lemma3_1`
- `Papers.arxiv_2302_09013.theorem1_5`
- `Papers.arxiv_2302_09013.theorem1_5_of_eq11`

## Source correspondence

- Lemma `\ref{Lemma3.1}` (`main.tex:323-339`, Section 4): `lemma3_1`.
- Theorem `\ref{Theorem1.5}` (`main.tex:224-227`, Appendix A `main.tex:1547-1576`): `theorem1_5`.
- Section 2, Equation `(\ref{equation14})` (`main.tex:514-517`): `theorem1_5_of_eq11`.

## Formalization Notes

None in this module; the logarithmic denominators use `Real.log (·) + 1` to avoid the `log 1 = 0`
singularity when the total variation distance equals `1`, and the repaired Case 2 analysis from
`EvenEdgesCase.lean` improves the alphabet exponent from `m ^ (15 / 2)` to `m ^ 5`.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Lemma 3.1 (fixed-size restriction bias lower bound) -/

section Lemma31

/-- Main technical lemma (`\label{Lemma3.1}`, `main.tex:323-339`): for any distribution `p` over
`Hypergrid m` with `ValidSideLengths m` and any `1 ≤ t < Fintype.card ι`, the sum of expected
conditioned bias norms under $\mathcal{D}(t, p)$ and $\mathcal{D}(t + 1, p)$ is lower-bounded by
`(t / n) * (α / (2^36 * m^5 * (log(n m / α) + 1)^7))`, where
`α = E_{T ~ S(t)} [d_TV(p_{Tᶜ}, U)]`. -/
theorem lemma3_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (hm : ValidSideLengths m) {t : ℕ} (ht1 : 1 ≤ t)
    (htn : t < Fintype.card ι) (p : PMF (Hypergrid m)) :
    let α := expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p))
    let L_nmα := Real.log ((Fintype.card ι : ℝ) * (maxSide m : ℝ) / α) + 1
    ((t : ℝ) / (Fintype.card ι : ℝ)) *
        (α / ((2 ^ 36 : ℝ) * (maxSide m : ℝ) ^ 5 * L_nmα ^ 7)) ≤
      expectPMF (fixedSizeRestrictionPMF t htn.le p) (restrictedBiasNorm p) +
        expectPMF (fixedSizeRestrictionPMF (t + 1) htn p) (restrictedBiasNorm p) := by
  intro α L_nmα
  have hα_nn : 0 ≤ α := expectPMF_nonneg _ fun _ ↦ tvDistUniform_nonneg _
  rcases hα_nn.eq_or_lt with hα0 | hα_pos
  · rw [← hα0, zero_div, mul_zero]
    exact add_nonneg
      (expectPMF_nonneg _ fun _ ↦ by rw [restrictedBiasNorm_def]; exact biasNorm_nonneg _)
      (expectPMF_nonneg _ fun _ ↦ by rw [restrictedBiasNorm_def]; exact biasNorm_nonneg _)
  · rcases sec4_2_case_split ht1 htn p hα_pos with h1 | h2
    · obtain ⟨d, ζ', ξ, E', hd1, _, hζ', hξ, _, hE'_prob, hE'_deg, hbound⟩ := h1
      have hcase1 := lemma3_1_case1 ht1 htn hm p hα_pos hd1 hζ' hξ hE'_prob hE'_deg hbound
      have hm2 : (2 : ℝ) ≤ (maxSide m : ℝ) := by exact_mod_cast two_le_maxSide m
      have hn2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 2 ≤ Fintype.card ι)
      have hα_le1 : α ≤ 1 := expectPMF_le_of_le _ fun _ ↦ tvDistUniform_le_one _
      have hL_ge1 : 1 ≤ L_nmα := by
        have hge1 : 1 ≤ (Fintype.card ι : ℝ) * (maxSide m : ℝ) / α := by
          rw [le_div_iff₀ hα_pos]; nlinarith
        linarith [Real.log_nonneg hge1]
      have hm_pow : (maxSide m : ℝ) ^ 2 ≤ (maxSide m : ℝ) ^ 5 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have hL_pow : L_nmα ^ 5 ≤ L_nmα ^ 7 := pow_le_pow_right₀ hL_ge1 (by norm_num)
      have hden_le : (2 ^ 24 : ℝ) * (maxSide m : ℝ) ^ 2 * L_nmα ^ 5 ≤
          (2 ^ 36 : ℝ) * (maxSide m : ℝ) ^ 5 * L_nmα ^ 7 := by
        have h12 : (2 ^ 24 : ℝ) * (maxSide m : ℝ) ^ 2 ≤ (2 ^ 36 : ℝ) * (maxSide m : ℝ) ^ 5 :=
          mul_le_mul (by norm_num) hm_pow (by positivity) (by positivity)
        exact mul_le_mul h12 hL_pow (by positivity) (by positivity)
      have hdiv_le : α / ((2 ^ 36 : ℝ) * (maxSide m : ℝ) ^ 5 * L_nmα ^ 7) ≤
          α / ((2 ^ 24 : ℝ) * (maxSide m : ℝ) ^ 2 * L_nmα ^ 5) :=
        div_le_div_of_nonneg_left hα_pos.le (by positivity) hden_le
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hdiv_le (by positivity)).trans hcase1
    · obtain ⟨κ, d, ζ', ξ, E', hκ1, _, hd1, _, hζ', hξ, hE'_card, hE'_prob, hE'_deg, hprod⟩ := h2
      rw [mul_comm]
      exact lemma3_1_case2 hm ht1 htn p hα_pos κ d ζ' ξ E' hκ1 hd1 hζ' hξ hE'_card hE'_prob
        hE'_deg hprod

end Lemma31

/-! ### 2. Theorem 1.5 (Bernoulli random-restriction bias lower bound) -/

section Theorem15

private lemma band_bounds_of_delta_pos {n : ℕ} {σ E_tv : ℝ}
    (hE_le1 : E_tv ≤ 1)
    (hΔ_pos : 0 < E_tv - 2 * Real.exp (-min σ (1 - σ) * (n : ℝ) / 10)) :
    5 ≤ σ * (n : ℝ) ∧ σ * (n : ℝ) ≤ (n : ℝ) - 5 := by
  have hexp_lt : 2 * Real.exp (-min σ (1 - σ) * (n : ℝ) / 10) < 1 := by linarith
  have h5_le : 5 ≤ min σ (1 - σ) * (n : ℝ) := by
    by_contra hlt; push Not at hlt
    have hlin : (1 / 2 : ℝ) < -min σ (1 - σ) * (n : ℝ) / 10 + 1 := by linarith
    have hexp_ge := Real.add_one_le_exp (-min σ (1 - σ) * (n : ℝ) / 10)
    linarith
  have hmσ : min σ (1 - σ) ≤ σ := min_le_left σ (1 - σ)
  have hm1σ : min σ (1 - σ) ≤ 1 - σ := min_le_right σ (1 - σ)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlo : 5 ≤ σ * (n : ℝ) := h5_le.trans (mul_le_mul_of_nonneg_right hmσ hn_nn)
  have h1σ : 5 ≤ (1 - σ) * (n : ℝ) := h5_le.trans (mul_le_mul_of_nonneg_right hm1σ hn_nn)
  exact ⟨hlo, by linarith⟩

private lemma sum_bernoulliBand_le_sum_fin {n : ℕ} {σ : ℝ} (f : ℕ → ℝ)
    (hf : ∀ k : Fin (n + 1), 0 ≤ f k.1) :
    ∑ t ∈ bernoulliBand n σ, f t ≤ ∑ k : Fin (n + 1), f k.1 := by
  let S : Finset (Fin (n + 1)) :=
    (bernoulliBand n σ).attach.image fun t ↦
      ⟨t.1, by have := (mem_bernoulliBand.mp t.2).2.1; omega⟩
  have heq : ∑ t ∈ bernoulliBand n σ, f t = ∑ k ∈ S, f k.1 := by
    rw [Finset.sum_image]
    · exact (Finset.sum_attach (bernoulliBand n σ) f).symm
    · intro a _ b _ hab
      exact Subtype.ext (congrArg Fin.val hab)
  rw [heq]
  exact Finset.sum_le_univ_sum_of_nonneg hf

private lemma sum_bernoulliBand_succ_le_sum_fin {n : ℕ} {σ : ℝ} (hn1 : 1 ≤ n) (f : ℕ → ℝ)
    (hf : ∀ k : Fin (n + 1), 0 ≤ f k.1) :
    ∑ t ∈ bernoulliBand n σ, f (t + 1) ≤ ∑ k : Fin (n + 1), f k.1 := by
  let S : Finset (Fin (n + 1)) :=
    (bernoulliBand n σ).attach.image fun t ↦
      ⟨t.1 + 1, by have := (mem_bernoulliBand.mp t.2).2.1; omega⟩
  have heq : ∑ t ∈ bernoulliBand n σ, f (t + 1) = ∑ k ∈ S, f k.1 := by
    rw [Finset.sum_image]
    · exact (Finset.sum_attach (bernoulliBand n σ) (fun t ↦ f (t + 1))).symm
    · intro a _ b _ hab
      have hval : a.1 + 1 = b.1 + 1 := congrArg Fin.val hab
      exact Subtype.ext (by omega)
  rw [heq]
  exact Finset.sum_le_univ_sum_of_nonneg hf

/-- Theorem 1.5 (`\label{Theorem1.5}`, `main.tex:224-227, 1547-1576`): for any distribution `p`
over `Hypergrid m` (`ValidSideLengths m`, `Nonempty ι`) and any `σ ∈ [0, 1]`, the expected bias
norm under $\mathcal{D}_\sigma(p)$ is lower-bounded by
`(σ / (2^41 * m^5)) * (Δ / (log(2 n m / Δ) + 1)^7)`, where
`Δ = max 0 (E_{S ~ S_σ}[d_TV(p_{Sᶜ}, U)] - 2 exp(-min(σ, 1 - σ) n / 10))`. -/
theorem theorem1_5 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (hm : ValidSideLengths m) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (p : PMF (Hypergrid m)) :
    let n := Fintype.card ι
    let m_max := maxSide m
    let Δ := max 0 (expectPMF (bernoulliSubsetPMF σ hσ0 hσ1)
        (fun S ↦ tvDistUniform (projPMF Sᶜ p)) -
      2 * Real.exp (-min σ (1 - σ) * (n : ℝ) / 10))
    σ / ((2 ^ 41 : ℝ) * (m_max : ℝ) ^ 5) *
        (Δ / (Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) + 1) ^ 7) ≤
      expectPMF (randRestrictionPMF σ hσ0 hσ1 p) (restrictedBiasNorm p) := by
  intro n m_max Δ
  have hE_nn : 0 ≤ expectPMF (randRestrictionPMF σ hσ0 hσ1 p) (restrictedBiasNorm p) :=
    expectPMF_nonneg _ fun _ ↦ by rw [restrictedBiasNorm_def]; exact biasNorm_nonneg _
  by_cases hΔ0 : Δ ≤ 0
  · have hΔ_eq : Δ = 0 := le_antisymm hΔ0 (le_max_left _ _)
    rw [hΔ_eq, zero_div, mul_zero]; exact hE_nn
  · push Not at hΔ0
    have hraw_pos : 0 < expectPMF (bernoulliSubsetPMF σ hσ0 hσ1)
        (fun S ↦ tvDistUniform (projPMF Sᶜ p)) -
        2 * Real.exp (-min σ (1 - σ) * (n : ℝ) / 10) := by
      dsimp only [Δ] at hΔ0
      exact (lt_max_iff.mp hΔ0).resolve_left (lt_irrefl 0)
    have hΔ_eq : Δ = expectPMF (bernoulliSubsetPMF σ hσ0 hσ1)
        (fun S ↦ tvDistUniform (projPMF Sᶜ p)) -
        2 * Real.exp (-min σ (1 - σ) * (n : ℝ) / 10) := max_eq_right hraw_pos.le
    have hEtv_le1 : expectPMF (bernoulliSubsetPMF σ hσ0 hσ1)
        (fun S ↦ tvDistUniform (projPMF Sᶜ p)) ≤ 1 :=
      expectPMF_le_of_le _ fun _ ↦ tvDistUniform_le_one _
    obtain ⟨hlo, hhi⟩ := band_bounds_of_delta_pos hEtv_le1 hraw_pos
    have hn10 : (10 : ℝ) ≤ (n : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
    have hm2 : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast two_le_maxSide m
    let w : ℕ → ℝ := fun t ↦ (n.choose t : ℝ) * σ ^ t * (1 - σ) ^ (n - t)
    have hw_nn : ∀ t, 0 ≤ w t := fun t ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hσ0 _))
        (pow_nonneg (sub_nonneg.mpr hσ1) _)
    let α : ℕ → ℝ := fun t ↦
      if h : t ≤ n then
        expectPMF (uniformSubsetPMF t h) (fun T ↦ tvDistUniform (projPMF Tᶜ p))
      else 0
    have hα_nn : ∀ t, 0 ≤ α t := fun t ↦ by
      dsimp only [α]; split_ifs
      · exact expectPMF_nonneg _ fun _ ↦ tvDistUniform_nonneg _
      · exact le_rfl
    have hα_le1 : ∀ t, α t ≤ 1 := fun t ↦ by
      dsimp only [α]; split_ifs
      · exact expectPMF_le_of_le _ fun _ ↦ tvDistUniform_le_one _
      · norm_num
    let g : ℕ → ℝ := fun t ↦
      if h : t ≤ n then
        expectPMF (fixedSizeRestrictionPMF t h p) (restrictedBiasNorm p)
      else 0
    have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ by
      dsimp only [g]; split_ifs
      · exact expectPMF_nonneg _ fun _ ↦ by rw [restrictedBiasNorm_def]; exact biasNorm_nonneg _
      · exact le_rfl
    let B := bernoulliBand n σ
    let u : ℝ := ∑ t ∈ B, w t * α t
    have hΔ_le_u : Δ ≤ u := by
      rw [hΔ_eq, expectPMF_bernoulliSubsetPMF_eq_sum_card hσ0 hσ1]
      have hcongr : ∑ k : Fin (n + 1),
          ((n.choose k.1 : ℝ) * σ ^ k.1 * (1 - σ) ^ (n - k.1)) *
            expectPMF (uniformSubsetPMF k.1 (Nat.le_of_lt_succ k.2))
              (fun S ↦ tvDistUniform (projPMF Sᶜ p)) =
          ∑ k : Fin (n + 1), w k.1 * α k.1 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : k.1 ≤ n := Nat.le_of_lt_succ k.2
        simp [w, α, hk]
      rw [hcongr]
      exact sum_bernoulliBand_mul_ge (ι := ι) hσ0 hσ1 hlo hhi α hα_le1
    have hu_pos : 0 < u := lt_of_lt_of_le hΔ0 hΔ_le_u
    have hw_sum_le1 : ∑ t ∈ B, w t ≤ 1 := by
      have hsum1 : ∑ k : Fin (n + 1), w k.1 = 1 := by
        have h := expectPMF_bernoulliSubsetPMF_comp_card (ι := ι) hσ0 hσ1 (fun _ ↦ (1 : ℝ))
        simpa [w, expectPMF_const] using h.symm
      exact (sum_bernoulliBand_le_sum_fin w (fun k ↦ hw_nn k.1)).trans_eq hsum1
    have hu_le1 : u ≤ 1 := by
      calc u ≤ ∑ t ∈ B, w t * 1 := Finset.sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_left (hα_le1 t) (hw_nn t)
        _ = ∑ t ∈ B, w t := by simp
        _ ≤ 1 := hw_sum_le1
    have hE_eq : expectPMF (randRestrictionPMF σ hσ0 hσ1 p) (restrictedBiasNorm p) =
        ∑ k : Fin (n + 1), w k.1 * g k.1 := by
      rw [expectPMF_randRestrictionPMF_eq_sum_card hσ0 hσ1 p (restrictedBiasNorm p)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : k.1 ≤ n := Nat.le_of_lt_succ k.2
      simp [w, g, hk, n]
    have hE_ge_band : (5 / 34 : ℝ) * ∑ t ∈ B, w t * (g t + g (t + 1)) ≤
        expectPMF (randRestrictionPMF σ hσ0 hσ1 p) (restrictedBiasNorm p) := by
      have h1 : ∑ t ∈ B, w t * g t ≤
          expectPMF (randRestrictionPMF σ hσ0 hσ1 p) (restrictedBiasNorm p) := by
        rw [hE_eq]; exact sum_bernoulliBand_le_sum_fin (fun t ↦ w t * g t)
          fun k ↦ mul_nonneg (hw_nn k.1) (hg_nn k.1)
      have h2 : ∑ t ∈ B, w (t + 1) * g (t + 1) ≤
          expectPMF (randRestrictionPMF σ hσ0 hσ1 p) (restrictedBiasNorm p) := by
        rw [hE_eq]; exact sum_bernoulliBand_succ_le_sum_fin hn1 (fun t ↦ w t * g t)
          fun k ↦ mul_nonneg (hw_nn k.1) (hg_nn k.1)
      have h3 : (5 / 17 : ℝ) * ∑ t ∈ B, w t * (g t + g (t + 1)) ≤
          ∑ t ∈ B, w t * g t + ∑ t ∈ B, w (t + 1) * g (t + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hwt := (bernoulliBand_weight_succ_ge hlo hhi ht).2
        have hgt := hg_nn t; have hgt1 := hg_nn (t + 1); have hwt_nn := hw_nn t
        have hpart1 : (5 / 17 : ℝ) * (w t * g t) ≤ w t * g t := by nlinarith
        have hpart2 : (5 / 17 : ℝ) * (w t * g (t + 1)) ≤ w (t + 1) * g (t + 1) := by
          have := mul_le_mul_of_nonneg_right hwt hgt1; linarith
        linarith
      linarith
    have hband_step (t : ℕ) (ht : t ∈ B) :
        (σ / ((2 ^ 37 : ℝ) * (m_max : ℝ) ^ 5)) *
            (α t / (Real.log ((n : ℝ) * (m_max : ℝ) / α t) + 1) ^ 7) ≤
          g t + g (t + 1) := by
      rcases mem_bernoulliBand.mp ht with ⟨ht1, htle, ht_lo, _⟩
      have htn : t < n := by omega
      have htn1 : t + 1 ≤ n := htn
      have h31 := lemma3_1 hm ht1 htn p
      have hgt_eq :
          g t = expectPMF (fixedSizeRestrictionPMF t htn.le p) (restrictedBiasNorm p) := by
        simp [g, htn.le]
      have hgt1_eq : g (t + 1) =
          expectPMF (fixedSizeRestrictionPMF (t + 1) htn1 p) (restrictedBiasNorm p) := by
        simp [g, htn1]
      have hαt_eq : α t =
          expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p)) := by
        simp [α, htn.le]
      rw [hgt_eq, hgt1_eq, hαt_eq]
      have hσ_half : σ / 2 ≤ (t : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have hmσ : min σ (1 - σ) ≤ σ := min_le_left σ (1 - σ)
        nlinarith
      have hfrac_nn : 0 ≤ α t /
          ((2 ^ 36 : ℝ) * (m_max : ℝ) ^ 5 * (Real.log ((n : ℝ) * (m_max : ℝ) / α t) + 1) ^ 7) := by
        rcases (hα_nn t).eq_or_lt with h0 | hpos
        · rw [← h0, zero_div]
        · have hge1 : 1 ≤ (n : ℝ) * (m_max : ℝ) / α t := by
            rw [le_div_iff₀ hpos]; have := hα_le1 t; nlinarith
          have := Real.log_nonneg hge1
          positivity
      rw [hαt_eq] at hfrac_nn
      calc (σ / ((2 ^ 37 : ℝ) * (m_max : ℝ) ^ 5)) *
              (expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p)) /
                (Real.log ((n : ℝ) * (m_max : ℝ) /
                  expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p))) +
                  1) ^ 7)
          = (σ / 2) *
              (expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p)) /
                ((2 ^ 36 : ℝ) * (m_max : ℝ) ^ 5 *
                  (Real.log ((n : ℝ) * (m_max : ℝ) /
                    expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p))) +
                    1) ^ 7)) := by rw [div_mul_div_comm, div_mul_div_comm]; congr 1; ring
        _ ≤ ((t : ℝ) / (n : ℝ)) *
              (expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p)) /
                ((2 ^ 36 : ℝ) * (m_max : ℝ) ^ 5 *
                  (Real.log ((n : ℝ) * (m_max : ℝ) /
                    expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p))) +
                    1) ^ 7)) := mul_le_mul_of_nonneg_right hσ_half hfrac_nn
        _ ≤ _ := h31
    have hweighted := weighted_div_log_pow_ge B w α (K := (n : ℝ) * (m_max : ℝ))
      (by nlinarith) 7 (fun t _ ↦ hw_nn t) hw_sum_le1
      (fun t _ ↦ hα_nn t) (fun t _ ↦ hα_le1 t) hu_pos
    have hsum_step : (σ / ((2 ^ 37 : ℝ) * (m_max : ℝ) ^ 5)) *
        (u / (2 * (Real.log (2 * (n : ℝ) * (m_max : ℝ) / u) + 1) ^ 7)) ≤
        ∑ t ∈ B, w t * (g t + g (t + 1)) := by
      have h1 : (σ / ((2 ^ 37 : ℝ) * (m_max : ℝ) ^ 5)) *
          ∑ t ∈ B, w t * (α t / (Real.log ((n : ℝ) * (m_max : ℝ) / α t) + 1) ^ 7) ≤
          ∑ t ∈ B, w t * (g t + g (t + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hmul := mul_le_mul_of_nonneg_left (hband_step t ht) (hw_nn t)
        linarith
      exact (mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hweighted) (by positivity)).trans
        h1
    have hlogΔ_pos : 0 < (Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) + 1) ^ 7 := by
      have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) :=
        Real.log_nonneg (by rw [le_div_iff₀ hΔ0]; nlinarith)
      positivity
    have hmono_Δ : Δ / (Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) + 1) ^ 7 ≤
        u / (Real.log (2 * (n : ℝ) * (m_max : ℝ) / u) + 1) ^ 7 := by
      have hdiv_le : 2 * (n : ℝ) * (m_max : ℝ) / u ≤ 2 * (n : ℝ) * (m_max : ℝ) / Δ :=
        div_le_div_of_nonneg_left (by positivity) hΔ0 hΔ_le_u
      have hlog_u_nn : 0 ≤ Real.log (2 * (n : ℝ) * (m_max : ℝ) / u) :=
        Real.log_nonneg (by rw [le_div_iff₀ hu_pos]; nlinarith)
      have hlog_le : Real.log (2 * (n : ℝ) * (m_max : ℝ) / u) ≤
          Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) :=
        Real.log_le_log (by positivity) hdiv_le
      have hpow_le : (Real.log (2 * (n : ℝ) * (m_max : ℝ) / u) + 1) ^ 7 ≤
          (Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) + 1) ^ 7 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 7
      calc Δ / (Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) + 1) ^ 7
          ≤ u / (Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) + 1) ^ 7 :=
            div_le_div_of_nonneg_right hΔ_le_u hlogΔ_pos.le
        _ ≤ u / (Real.log (2 * (n : ℝ) * (m_max : ℝ) / u) + 1) ^ 7 :=
            div_le_div_of_nonneg_left hu_pos.le (by positivity) hpow_le
    have hconst_le : σ / ((2 ^ 41 : ℝ) * (m_max : ℝ) ^ 5) *
        (Δ / (Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) + 1) ^ 7) ≤
        (5 / 34 : ℝ) * ((σ / ((2 ^ 37 : ℝ) * (m_max : ℝ) ^ 5)) *
          (u / (2 * (Real.log (2 * (n : ℝ) * (m_max : ℝ) / u) + 1) ^ 7))) := by
      have hcoef : (1 / (2 ^ 41 : ℝ)) ≤ (5 / 34 : ℝ) * (1 / (2 ^ 37 : ℝ)) * (1 / 2) := by
        norm_num
      calc σ / ((2 ^ 41 : ℝ) * (m_max : ℝ) ^ 5) *
              (Δ / (Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) + 1) ^ 7)
          = (1 / (2 ^ 41 : ℝ)) * ((σ / (m_max : ℝ) ^ 5) *
              (Δ / (Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) + 1) ^ 7)) := by ring
        _ ≤ ((5 / 34 : ℝ) * (1 / (2 ^ 37 : ℝ)) * (1 / 2)) * ((σ / (m_max : ℝ) ^ 5) *
              (u / (Real.log (2 * (n : ℝ) * (m_max : ℝ) / u) + 1) ^ 7)) :=
            mul_le_mul hcoef
              (mul_le_mul_of_nonneg_left hmono_Δ (by positivity))
              (by positivity) (by positivity)
        _ = (5 / 34 : ℝ) * ((σ / ((2 ^ 37 : ℝ) * (m_max : ℝ) ^ 5)) *
              (u / (2 * (Real.log (2 * (n : ℝ) * (m_max : ℝ) / u) + 1) ^ 7))) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
    exact hconst_le.trans
      ((mul_le_mul_of_nonneg_left hsum_step (by norm_num)).trans hE_ge_band)

/-- Specialization of `theorem1_5` to the main case of `SubCondUni` (`\label{equation14}`,
`main.tex:514-517`): when `σ ∈ [0, 1 / 2]`, `exp(-σ n / 10) ≤ ε / 8`, and
`ε / 2 ≤ E_{S ~ S_σ}[d_TV(p_{Sᶜ}, U)]`, the normalized expected bias norm satisfies
`σ * ε / (2^43 * m^6 * √n * (log(8 n m / ε) + 1)^7) ≤ E[‖μ(p_{|ρ})‖₂ / (m √n)]`. -/
theorem theorem1_5_of_eq11 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (hm : ValidSideLengths m) {σ ε : ℝ} (hσ0 : 0 ≤ σ) (hσhalf : σ ≤ 1 / 2)
    (hε0 : 0 < ε)
    (heq11 : Real.exp (-σ * (Fintype.card ι : ℝ) / 10) ≤ ε / 8)
    (p : PMF (Hypergrid m))
    (hproj : ε / 2 ≤ expectPMF (bernoulliSubsetPMF σ hσ0 (hσhalf.trans (by norm_num)))
      (fun S ↦ tvDistUniform (projPMF Sᶜ p))) :
    let n := Fintype.card ι
    let m_max := maxSide m
    σ * ε / ((2 ^ 43 : ℝ) * (m_max : ℝ) ^ 6 * √(n : ℝ) *
        (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7) ≤
      expectPMF (randRestrictionPMF σ hσ0 (hσhalf.trans (by norm_num)) p)
        (fun ρ ↦ restrictedBiasNorm p ρ / ((m_max : ℝ) * √(n : ℝ))) := by
  intro n m_max
  have hσ1 : σ ≤ 1 := hσhalf.trans (by norm_num)
  have hmin : min σ (1 - σ) = σ := min_eq_left (by linarith)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hm2 : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast two_le_maxSide m
  have hm_pos : (0 : ℝ) < (m_max : ℝ) := by linarith
  have h15 := theorem1_5 hm hσ0 hσ1 p
  let Δ := max 0 (expectPMF (bernoulliSubsetPMF σ hσ0 hσ1)
      (fun S ↦ tvDistUniform (projPMF Sᶜ p)) -
    2 * Real.exp (-min σ (1 - σ) * (n : ℝ) / 10))
  have hΔ_ge : ε / 4 ≤ Δ := by
    refine le_trans ?_ (le_max_right _ _)
    rw [hmin]; linarith
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_ge
  have hΔ_le1 : Δ ≤ 1 := max_le zero_le_one (by
    have h1 := expectPMF_le_of_le (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1)
      (fun S ↦ tvDistUniform_le_one (projPMF Sᶜ p))
    linarith [Real.exp_pos (-min σ (1 - σ) * (n : ℝ) / 10)])
  have hlogΔ_nn : 0 ≤ Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hΔ_pos]; nlinarith)
  have hdiv_le : 2 * (n : ℝ) * (m_max : ℝ) / Δ ≤ 8 * (n : ℝ) * (m_max : ℝ) / ε := by
    calc 2 * (n : ℝ) * (m_max : ℝ) / Δ
        ≤ 2 * (n : ℝ) * (m_max : ℝ) / (ε / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hΔ_ge
      _ = 8 * (n : ℝ) * (m_max : ℝ) / ε := by ring
  have hlog_le : Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) ≤
      Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) :=
    Real.log_le_log (by positivity) hdiv_le
  have hlog8_nn : 0 ≤ Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) := hlogΔ_nn.trans hlog_le
  have hpow_le : (Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) + 1) ^ 7 ≤
      (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 7
  have hfrac_le : (ε / 4) / (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7 ≤
      Δ / (Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) + 1) ^ 7 :=
    (div_le_div_of_nonneg_right hΔ_ge (by positivity)).trans
      (div_le_div_of_nonneg_left hΔ_pos.le (by positivity) hpow_le)
  have hraw_lb : σ * ε / ((2 ^ 43 : ℝ) * (m_max : ℝ) ^ 5 *
      (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7) ≤
      expectPMF (randRestrictionPMF σ hσ0 hσ1 p) (restrictedBiasNorm p) := by
    calc σ * ε / ((2 ^ 43 : ℝ) * (m_max : ℝ) ^ 5 *
            (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7)
        = (σ / ((2 ^ 41 : ℝ) * (m_max : ℝ) ^ 5)) *
            ((ε / 4) / (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7) := by
            rw [div_div, div_mul_div_comm]; congr 1; ring
      _ ≤ (σ / ((2 ^ 41 : ℝ) * (m_max : ℝ) ^ 5)) *
            (Δ / (Real.log (2 * (n : ℝ) * (m_max : ℝ) / Δ) + 1) ^ 7) :=
          mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ ≤ expectPMF (randRestrictionPMF σ hσ0 hσ1 p) (restrictedBiasNorm p) := h15
  have hexp_div : expectPMF (randRestrictionPMF σ hσ0 hσ1 p)
        (fun ρ ↦ restrictedBiasNorm p ρ / ((m_max : ℝ) * √(n : ℝ))) =
      expectPMF (randRestrictionPMF σ hσ0 hσ1 p) (restrictedBiasNorm p) /
        ((m_max : ℝ) * √(n : ℝ)) := by
    simp_rw [div_eq_inv_mul]; rw [expectPMF_const_mul]
  rw [hexp_div]
  calc σ * ε / ((2 ^ 43 : ℝ) * (m_max : ℝ) ^ 6 * √(n : ℝ) *
          (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7)
      = (σ * ε / ((2 ^ 43 : ℝ) * (m_max : ℝ) ^ 5 *
          (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7)) /
          ((m_max : ℝ) * √(n : ℝ)) := by rw [div_div]; congr 1; ring
    _ ≤ expectPMF (randRestrictionPMF σ hσ0 hσ1 p) (restrictedBiasNorm p) /
          ((m_max : ℝ) * √(n : ℝ)) :=
        div_le_div_of_nonneg_right hraw_lb (by positivity)

end Theorem15

end Papers.arxiv_2302_09013
