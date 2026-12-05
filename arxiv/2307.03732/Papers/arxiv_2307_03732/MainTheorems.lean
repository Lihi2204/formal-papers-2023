module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import Papers.arxiv_2307_03732.TrianglesCherries
public import Papers.arxiv_2307_03732.MonotoneStats

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries

/-!
# Main Asymptotic Theorems on Clique Numbers, Clustering, and the Inverse Relation

Formalizes the repaired versions of Theorems 2 and 3 and Corollaries 1.1, 1.2, and 1.3 for
regularly varying decreasing edge-step functions of index $-\gamma$ ($\gamma \in [0, 1)$) from
Alves, Ribeiro, and Sanchis (*Clustering and Cliques in P.A random graphs with edge insertion*,
`arXiv:2307.03732v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 2 (`exists_paMeasure_real_cliqueNum_bounds`, `\label{thm:clique}`)**:
   high-probability upper and lower polynomial bounds on $\omega(G_t(f))$ with $f$- and
   $\delta$-dependent constants $c_1, c_2, c_3 > 0$.
2. **Corollary 1.1 (`ae_tendsto_log_cliqueNum_div_log`, `\label{cor:cliquesRV}`)**:
   almost-sure logarithmic convergence $\log \omega(G_t(f)) / \log t \to (1 - \gamma) / 2$.
3. **Theorem 3 (`exists_paMeasure_real_globalClustering_bounds`, `\label{thm:clustering}`)**:
   high-probability upper and lower polynomial bounds on $c^{\mathrm{glob}}(G_t(f))$ with
   probability at least $1 - c_3 / \log t$ and $f$- and $\delta$-dependent constants
   $c_1, c_2, c_3 > 0$.
4. **Corollary 1.2 (`ae_tendsto_log_globalClustering_div_log`, `\label{cor:clusteringRV}`)**:
   almost-sure logarithmic convergence
   $\log c^{\mathrm{glob}}(G_t(f)) / \log t \to -(1 - \gamma) / 2$ deduced via almost-sure
   convergence of $\log \Delta(G_t(f)) / \log t$ and $\log \Lambda(G_t(f)) / \log t$.
5. **Corollary 1.3 (`exists_paMeasure_real_inverseRelation_bounds`, `\label{cor:inverserel}`)**:
   high-probability inverse relation between $c^{\mathrm{glob}}(G_t(f))$ and $\omega(G_t(f))$
   with probability at least $1 - c_3 / \log t$ and $f$- and $\delta$-dependent constants.

## Main declarations

- `Papers.«arxiv-2307.03732».exists_paMeasure_real_cliqueNum_le`
- `Papers.«arxiv-2307.03732».exists_paMeasure_real_cliqueNum_bounds`
- `Papers.«arxiv-2307.03732».ae_tendsto_log_cliqueNum_div_log`
- `Papers.«arxiv-2307.03732».exists_paMeasure_real_globalClustering_bounds`
- `Papers.«arxiv-2307.03732».ae_tendsto_log_triangleNum_div_log`
- `Papers.«arxiv-2307.03732».ae_tendsto_log_cherryNum_div_log`
- `Papers.«arxiv-2307.03732».ae_tendsto_log_globalClustering_div_log`
- `Papers.«arxiv-2307.03732».exists_paMeasure_real_inverseRelation_bounds`

## Source correspondence

Corresponds to `{intro,proof_thm_2_3}.tex` (`arXiv:2307.03732v1`):
- `intro.tex:98-101` and `proof_thm_2_3.tex:21-67` (`\label{thm:clique}`):
  `exists_paMeasure_real_cliqueNum_le`, `exists_paMeasure_real_cliqueNum_bounds`.
- `intro.tex:106-110` and `proof_thm_2_3.tex:81-110` (`\label{cor:cliquesRV}`):
  `ae_tendsto_log_cliqueNum_div_log`.
- `intro.tex:134-137` and `proof_thm_2_3.tex:70-77` (`\label{thm:clustering}`):
  `exists_paMeasure_real_globalClustering_bounds`.
- `intro.tex:144-148` and `proof_thm_2_3.tex:112-127` (`\label{cor:clusteringRV}`):
  `ae_tendsto_log_triangleNum_div_log`, `ae_tendsto_log_cherryNum_div_log`,
  `ae_tendsto_log_globalClustering_div_log`.
- `intro.tex:157-161` and `proof_thm_2_3.tex:130-139` (`\label{cor:inverserel}`):
  `exists_paMeasure_real_inverseRelation_bounds`.

## Formalization notes

In `intro.tex` (`arXiv:2307.03732v1`), the literal statements of
Theorem 2 (`intro.tex:98-101`, `\label{thm:clique}`), Theorem 3 (`intro.tex:134-137`,
`\label{thm:clustering}`), and Corollary 1.3 (`intro.tex:157-160`, `\label{cor:inverserel}`) claim
constants independent of `f`, and Theorem 3 and Corollary 1.3 additionally write `1 - 1 / log t`
with unit numerator `1`, which fails at `t = 3` (since `multigraphGlobalClustering (paGraph f 3 ω)
= 0` deterministically) and fails `f`-uniformly at large `t`. These literal flaws are disproved in
`Papers/arxiv-2307.03732/Counterexamples.lean`, and this module formalizes the faithful repaired
statements with `f`- and `δ`-dependent constants `c₁, c₂, c₃ > 0` and error term `c₃ / log t`.
See `Papers/arxiv-2307.03732/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_03732

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph MeasureTheory ProbabilityTheory Topology

/-! ### 1. Measurability, Intersection, Combinatorial, and Borel–Cantelli Helpers -/

private lemma measurableSet_paGraph_pred (f : ℝ → ℝ) (t : ℕ) (P : Graph ℕ ℕ → Prop) :
    MeasurableSet {ω : PASample | P (paGraph f t ω)} :=
  (measurable_paGraph f t) (by trivial : MeasurableSet {G : Graph ℕ ℕ | P G})

private lemma one_sub_add_div_le_measureReal_inter {c₁ c₂ d : ℝ}
    {S₁ S₂ : Set PASample}
    (h1 : 1 - c₁ / d ≤ paMeasure.real S₁)
    (h2 : 1 - c₂ / d ≤ paMeasure.real S₂)
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) :
    1 - (c₁ + c₂) / d ≤ paMeasure.real (S₁ ∩ S₂) := by
  have hc₁ := measureReal_compl (μ := paMeasure) hS₁
  have hc₂ := measureReal_compl (μ := paMeasure) hS₂
  have hc₁₂ := measureReal_compl (μ := paMeasure) (hS₁.inter hS₂)
  rw [probReal_univ] at hc₁ hc₂ hc₁₂
  have hinter : (S₁ ∩ S₂)ᶜ = S₁ᶜ ∪ S₂ᶜ := Set.compl_inter S₁ S₂
  have hle : paMeasure.real (S₁ ∩ S₂)ᶜ ≤ paMeasure.real S₁ᶜ + paMeasure.real S₂ᶜ := by
    rw [hinter]
    exact measureReal_union_le _ _
  have hsum : (c₁ + c₂) / d = c₁ / d + c₂ / d := by ring
  linarith

private lemma natCast_choose_three_ge {k : ℕ} (hk : 3 ≤ k) :
    (k : ℝ) ^ 3 / 36 ≤ (k.choose 3 : ℝ) := by
  have hdesc : k.descFactorial 3 = k * (k - 1) * (k - 2) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one]
    ac_rfl
  have hmul : 6 * k.choose 3 = k * (k - 1) * (k - 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose k 3
    rw [hdesc, show Nat.factorial 3 = 6 by decide] at h
    exact h.symm
  have hmulR : 6 * (k.choose 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
    have := congrArg (Nat.cast : ℕ → ℝ) hmul
    push_cast [show 1 ≤ k by omega, show 2 ≤ k by omega] at this
    exact this
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
  have h2 : (k : ℝ) / 3 ≤ (k : ℝ) - 2 := by linarith
  have hprod : (k : ℝ) ^ 3 / 6 ≤ 6 * (k.choose 3 : ℝ) := by
    rw [hmulR]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have h10 : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
    have h20 : (0 : ℝ) ≤ (k : ℝ) / 3 := by positivity
    calc (k : ℝ) ^ 3 / 6
        = (k : ℝ) * ((k : ℝ) / 2) * ((k : ℝ) / 3) := by ring
      _ ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hk0) h2 h20 (mul_nonneg hk0 (by linarith))
  linarith

private lemma one_le_of_nonneg_of_log_pos {x : ℝ} (hx0 : 0 ≤ x) (hlog : 0 < Real.log x) :
    1 ≤ x := by
  by_contra! hx1
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp at hlog
  · exact not_le.mpr hlog (Real.log_nonpos hx0 hx1.le)

private lemma ae_tendsto_log_div_log_of_concentration
    {X : ℕ → PASample → ℝ} {α : ℝ} (hα : 0 < α)
    (hX_nonneg : ∀ t ω, 0 ≤ X t ω)
    (hX_mono : ∀ ω, Monotone (fun t ↦ X t ω))
    (hX_meas : ∀ t r₁ r₂, MeasurableSet {ω : PASample | r₁ ≤ X t ω ∧ X t ω ≤ r₂})
    (hX_conc : ∀ {δ : ℝ}, δ ∈ Ioo (0 : ℝ) 1 →
      ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∀ t : ℕ, 2 ≤ t →
        1 - c₃ / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
          c₁ * (t : ℝ) ^ (α * (1 - δ)) ≤ X t ω ∧
          X t ω ≤ c₂ * (t : ℝ) ^ (α * (1 + δ))}) :
    ∀ᵐ ω ∂paMeasure,
      Tendsto (fun t : ℕ ↦ Real.log (X t ω) / Real.log (t : ℝ)) atTop (𝓝 α) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  let t_seq : ℕ → ℕ := fun k ↦ 2 ^ (k ^ 2)
  have ht_seq_ge2 : ∀ {k : ℕ}, 1 ≤ k → 2 ≤ t_seq k := fun {k} hk ↦ by
    have hk1 : 1 ≤ k ^ 2 := by nlinarith
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k ^ 2) := Nat.pow_le_pow_right (by norm_num) hk1
  have hlog_t_seq : ∀ k : ℕ, Real.log (t_seq k : ℝ) = (k : ℝ) ^ 2 * Real.log 2 := fun k ↦ by
    dsimp only [t_seq]
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hae_n : ∀ n : ℕ, ∀ᵐ ω ∂paMeasure,
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
        c₁ * (t_seq k : ℝ) ^ (α * (1 - 1 / ((n : ℝ) + 2))) ≤ X (t_seq k) ω ∧
        X (t_seq k) ω ≤ c₂ * (t_seq k : ℝ) ^ (α * (1 + 1 / ((n : ℝ) + 2))) := fun n ↦ by
    let δ : ℝ := 1 / ((n : ℝ) + 2)
    have hδ : δ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by
      rw [div_lt_one (by positivity)]; linarith⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, c₃, _, hbound⟩ := hX_conc hδ
    let G : ℕ → Set PASample := fun k ↦ {ω : PASample |
      c₁ * (t_seq k : ℝ) ^ (α * (1 - δ)) ≤ X (t_seq k) ω ∧
      X (t_seq k) ω ≤ c₂ * (t_seq k : ℝ) ^ (α * (1 + δ))}
    let E : ℕ → Set PASample := fun k ↦ (G k)ᶜ
    have hE_le : ∀ k : ℕ, 1 ≤ k →
        paMeasure.real (E k) ≤ (c₃ / Real.log 2) * (1 / (k : ℝ) ^ 2) := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      have hG_meas : MeasurableSet (G k) := hX_meas _ _ _
      have hc := measureReal_compl (μ := paMeasure) hG_meas
      rw [probReal_univ] at hc
      have hG_bd := hbound (t_seq k) (ht_seq_ge2 hk)
      have hE_bd : paMeasure.real (E k) ≤ c₃ / Real.log (t_seq k : ℝ) := by
        dsimp only [E, G] at hc ⊢
        linarith
      refine hE_bd.trans_eq ?_
      rw [hlog_t_seq k]
      field_simp [hk_pos.ne', hlog2_pos.ne']
    have hsum_bd : Summable fun k : ℕ ↦ (c₃ / Real.log 2) * (1 / (k : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (c₃ / Real.log 2)
    have hsum_E : Summable fun k : ℕ ↦ paMeasure.real (E k) := by
      refine Summable.of_norm_bounded_eventually_nat hsum_bd ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact hE_le k hk
    have hnull : paMeasure (limsup E atTop) = 0 :=
      measure_limsup_eq_zero_of_summable_measureReal hsum_E
    have hae_notMem : ∀ᵐ ω ∂paMeasure, ω ∉ limsup E atTop := by
      rw [ae_iff]
      simpa [not_not] using hnull
    refine hae_notMem.mono fun ω hω ↦ ⟨c₁, hc₁, c₂, hc₂, ?_⟩
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
    simpa [E, G, δ, mem_iInter, mem_iUnion, eventually_atTop] using hω
  filter_upwards [ae_all_iff.mpr hae_n] with ω hω
  have hsub : Tendsto (fun k : ℕ ↦ Real.log (X (t_seq k) ω) / ((k : ℝ) ^ 2 * Real.log 2))
      atTop (𝓝 α) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (half_pos hε) hα)
    have hδ_lt : α * (1 / ((n : ℝ) + 2)) < ε / 2 := by
      have h1 : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) := by gcongr; linarith
      calc α * (1 / ((n : ℝ) + 2))
          < α * (1 / ((n : ℝ) + 1)) := mul_lt_mul_of_pos_left h1 hα
        _ < α * ((ε / 2) / α) := mul_lt_mul_of_pos_left hn hα
        _ = ε / 2 := mul_div_cancel₀ _ hα.ne'
    obtain ⟨c₁, hc₁, c₂, hc₂, hfk⟩ := hω n
    let δ : ℝ := 1 / ((n : ℝ) + 2)
    have hlim1 : Tendsto (fun k : ℕ ↦ Real.log c₁ / ((k : ℝ) ^ 2 * Real.log 2))
        atTop (𝓝 0) := by
      have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * Real.log 2) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          tendsto_natCast_atTop_atTop).atTop_mul_const hlog2_pos
      exact tendsto_const_nhds.div_atTop hden
    have hlim2 : Tendsto (fun k : ℕ ↦ Real.log c₂ / ((k : ℝ) ^ 2 * Real.log 2))
        atTop (𝓝 0) := by
      have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * Real.log 2) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          tendsto_natCast_atTop_atTop).atTop_mul_const hlog2_pos
      exact tendsto_const_nhds.div_atTop hden
    obtain ⟨K, hK⟩ := eventually_atTop.mp <|
      (eventually_ge_atTop 1).and <|
      hfk.and <|
      (hlim1.eventually (Ioi_mem_nhds (by linarith : -(ε / 2) < 0))).and
      (hlim2.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
    refine ⟨K, fun k hk ↦ ?_⟩
    obtain ⟨hk1, ⟨hlow, hhigh⟩, hc₁_bd, hc₂_bd⟩ := hK k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hden_pos : 0 < (k : ℝ) ^ 2 * Real.log 2 := by positivity
    have ht_pos : (0 : ℝ) < (t_seq k : ℝ) := by positivity
    have hlow_pos : 0 < c₁ * (t_seq k : ℝ) ^ (α * (1 - δ)) :=
      mul_pos hc₁ (Real.rpow_pos_of_pos ht_pos _)
    have hX_pos : 0 < X (t_seq k) ω := hlow_pos.trans_le hlow
    have hlog_low : Real.log c₁ + α * (1 - δ) * ((k : ℝ) ^ 2 * Real.log 2) ≤
        Real.log (X (t_seq k) ω) := by
      have h1 := Real.log_le_log hlow_pos hlow
      rw [Real.log_mul hc₁.ne' (Real.rpow_pos_of_pos ht_pos _).ne',
        Real.log_rpow ht_pos, hlog_t_seq k] at h1
      exact h1
    have hlog_high : Real.log (X (t_seq k) ω) ≤
        Real.log c₂ + α * (1 + δ) * ((k : ℝ) ^ 2 * Real.log 2) := by
      have h1 := Real.log_le_log hX_pos hhigh
      rw [Real.log_mul hc₂.ne' (Real.rpow_pos_of_pos ht_pos _).ne',
        Real.log_rpow ht_pos, hlog_t_seq k] at h1
      exact h1
    have hdiv_low : Real.log c₁ / ((k : ℝ) ^ 2 * Real.log 2) + α * (1 - δ) ≤
        Real.log (X (t_seq k) ω) / ((k : ℝ) ^ 2 * Real.log 2) := by
      have h1 := div_le_div_of_nonneg_right hlog_low hden_pos.le
      refine (le_of_eq ?_).trans h1
      field_simp [hden_pos.ne']
    have hdiv_high : Real.log (X (t_seq k) ω) / ((k : ℝ) ^ 2 * Real.log 2) ≤
        Real.log c₂ / ((k : ℝ) ^ 2 * Real.log 2) + α * (1 + δ) := by
      have h1 := div_le_div_of_nonneg_right hlog_high hden_pos.le
      refine h1.trans_eq ?_
      field_simp [hden_pos.ne']
    rw [Real.dist_eq, abs_lt]
    have hα_low : α * (1 - δ) = α - α * δ := by ring
    have hα_high : α * (1 + δ) = α + α * δ := by ring
    constructor <;> linarith
  have ha1 : ∀ᶠ t : ℕ in atTop, 1 ≤ X t ω := by
    obtain ⟨k₀, hk₀⟩ := ((eventually_ge_atTop 1).and (hsub.eventually (Ioi_mem_nhds hα))).exists
    have hk₀_pos : (0 : ℝ) < k₀ := by exact_mod_cast hk₀.1
    have hden_pos : 0 < (k₀ : ℝ) ^ 2 * Real.log 2 := by positivity
    have hlog_pos : 0 < Real.log (X (t_seq k₀) ω) := by
      have h1 := hk₀.2
      rw [lt_div_iff₀ hden_pos, zero_mul] at h1
      exact h1
    have h1_le : 1 ≤ X (t_seq k₀) ω :=
      one_le_of_nonneg_of_log_pos (hX_nonneg _ _) hlog_pos
    filter_upwards [eventually_ge_atTop (t_seq k₀)] with t ht
    exact h1_le.trans (hX_mono ω ht)
  exact tendsto_log_div_log_of_subseq_two_pow_sq (t₀ := 0) ha1
    ((hX_mono ω).monotoneOn _) hsub

/-! ### 2. Theorem 2 (`\label{thm:clique}`) and Corollary 1.1 (`\label{cor:cliquesRV}`) -/

/-- **Theorem 2 upper bound (`intro.tex:98-101`, `proof_thm_2_3.tex:58-67`, `\label{thm:clique}`)**:
for `IsRVEdgeStep f γ` (`γ < 1`) and `δ > 0`, there exist `c₂, c₃ > 0` depending on `f` and `δ`
such that `1 - c₃ / log t ≤ ℙ(ω(G_t(f)) ≤ c₂ t^{(1 - γ)(1 + δ) / 2})` for all `t ≥ 2`. -/
theorem exists_paMeasure_real_cliqueNum_le {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c₂ > 0, ∃ c₃ > 0, ∀ t : ℕ, 2 ≤ t →
      1 - c₃ / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
        (multigraphCliqueNum (paGraph f t ω) : ℝ) ≤
          c₂ * (t : ℝ) ^ ((1 - γ) * (1 + δ) / 2)} := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨C_Δ, hC_Δ_pos, _, _, C''_Δ, hC''_Δ_pos, htri⟩ :=
    exists_paMeasure_real_triangleNum_bounds hf hγ1 hδ
  let c₂ : ℝ := max 2 ((36 * C_Δ) ^ ((1 : ℝ) / 3))
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨c₂, hc₂_pos, C''_Δ, hC''_Δ_pos, fun t ht2 ↦ ?_⟩
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hmono : {ω : PASample |
        (multigraphTriangleNum (paGraph f t ω) : ℝ) ≤
          C_Δ * (t : ℝ) ^ (3 * (1 - γ) * (1 + δ) / 2)} ⊆
      {ω : PASample |
        (multigraphCliqueNum (paGraph f t ω) : ℝ) ≤
          c₂ * (t : ℝ) ^ ((1 - γ) * (1 + δ) / 2)} := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢
    rcases lt_or_ge (multigraphCliqueNum (paGraph f t ω)) 3 with hlt3 | hge3
    · have hle2 : (multigraphCliqueNum (paGraph f t ω) : ℝ) ≤ 2 := by
        exact_mod_cast Nat.lt_succ_iff.mp hlt3
      have hrpow_ge1 : 1 ≤ (t : ℝ) ^ ((1 - γ) * (1 + δ) / 2) :=
        Real.one_le_rpow ht_ge1 (by positivity)
      calc (multigraphCliqueNum (paGraph f t ω) : ℝ)
          ≤ 2 := hle2
        _ ≤ c₂ := le_max_left _ _
        _ ≤ c₂ * (t : ℝ) ^ ((1 - γ) * (1 + δ) / 2) :=
            le_mul_of_one_le_right hc₂_pos.le hrpow_ge1
    · have hchoose_ge := natCast_choose_three_ge hge3
      have htri_ge : ((multigraphCliqueNum (paGraph f t ω)).choose 3 : ℝ) ≤
          (multigraphTriangleNum (paGraph f t ω) : ℝ) := by
        exact_mod_cast choose_three_multigraphCliqueNum_le_multigraphTriangleNum
          (finite_vertexSet_paGraph f t ω)
      have hcube_le : (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ 3 ≤
          (36 * C_Δ) * (t : ℝ) ^ (3 * (1 - γ) * (1 + δ) / 2) := by
        linarith [hchoose_ge.trans (htri_ge.trans hω)]
      have hc0 : (0 : ℝ) ≤ (36 * C_Δ) ^ ((1 : ℝ) / 3) * (t : ℝ) ^ ((1 - γ) * (1 + δ) / 2) := by
        positivity
      have hcube_eq : ((36 * C_Δ) ^ ((1 : ℝ) / 3) * (t : ℝ) ^ ((1 - γ) * (1 + δ) / 2)) ^ 3 =
          (36 * C_Δ) * (t : ℝ) ^ (3 * (1 - γ) * (1 + δ) / 2) := by
        have h1 : ((36 * C_Δ) ^ ((1 : ℝ) / 3)) ^ 3 = 36 * C_Δ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 36 * C_Δ)]
          norm_num
        have h2 : ((t : ℝ) ^ ((1 - γ) * (1 + δ) / 2)) ^ 3 =
            (t : ℝ) ^ (3 * (1 - γ) * (1 + δ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
          congr 1; push_cast; ring
        rw [mul_pow, h1, h2]
      have hle_root : (multigraphCliqueNum (paGraph f t ω) : ℝ) ≤
          (36 * C_Δ) ^ ((1 : ℝ) / 3) * (t : ℝ) ^ ((1 - γ) * (1 + δ) / 2) :=
        le_of_pow_le_pow_left₀ (by decide) hc0 (hcube_le.trans_eq hcube_eq.symm)
      exact hle_root.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg ht_pos.le _))
  refine (htri t ht2).trans (measureReal_mono fun ω hω ↦ hmono hω.2)

/-- **Repaired Theorem 2 (`intro.tex:98-101`, `proof_thm_2_3.tex:21-67`, `\label{thm:clique}`)**:
for `IsRVEdgeStep f γ` (`γ < 1`) and `δ ∈ (0, 1)`, there exist `c₁, c₂, c₃ > 0` depending on `f`
and `δ` such that for all `t ≥ 2`,
`1 - c₃ / log t ≤ ℙ(c₁ t^{(1 - γ)(1 - δ) / 2} ≤ ω(G_t(f)) ≤ c₂ t^{(1 - γ)(1 + δ) / 2})`.
(Repairs the literal source statement's omission of `f`-dependence; see
`Papers/arxiv-2307.03732/README.md#formalization-notes`.) -/
theorem exists_paMeasure_real_cliqueNum_bounds {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∀ t : ℕ, 2 ≤ t →
      1 - c₃ / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
        c₁ * (t : ℝ) ^ ((1 - γ) * (1 - δ) / 2) ≤
          (multigraphCliqueNum (paGraph f t ω) : ℝ) ∧
        (multigraphCliqueNum (paGraph f t ω) : ℝ) ≤
          c₂ * (t : ℝ) ^ ((1 - γ) * (1 + δ) / 2)} := by
  obtain ⟨c₁, hc₁, c₃₁, hc₃₁, hlow⟩ := exists_paMeasure_real_cliqueNum_ge hf hγ1 hδ
  obtain ⟨c₂, hc₂, c₃₂, hc₃₂, hup⟩ := exists_paMeasure_real_cliqueNum_le hf hγ1 hδ.1
  refine ⟨c₁, hc₁, c₂, hc₂, c₃₁ + c₃₂, add_pos hc₃₁ hc₃₂, fun t ht2 ↦ ?_⟩
  exact one_sub_add_div_le_measureReal_inter (hlow t ht2) (hup t ht2)
    (measurableSet_paGraph_pred f t fun G ↦
      c₁ * (t : ℝ) ^ ((1 - γ) * (1 - δ) / 2) ≤ (multigraphCliqueNum G : ℝ))
    (measurableSet_paGraph_pred f t fun G ↦
      (multigraphCliqueNum G : ℝ) ≤ c₂ * (t : ℝ) ^ ((1 - γ) * (1 + δ) / 2))

/-- **Corollary 1.1 (`intro.tex:106-110`, `proof_thm_2_3.tex:81-110`, `\label{cor:cliquesRV}`)**:
for `IsRVEdgeStep f γ` (`γ < 1`), almost surely under `paMeasure`,
`log ω(G_t(f)) / log t → (1 - γ) / 2` as `t → ∞`. -/
theorem ae_tendsto_log_cliqueNum_div_log {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) :
    ∀ᵐ ω ∂paMeasure, Tendsto
      (fun t : ℕ ↦ Real.log (multigraphCliqueNum (paGraph f t ω) : ℝ) / Real.log (t : ℝ))
      atTop (𝓝 ((1 - γ) / 2)) := by
  refine ae_tendsto_log_div_log_of_concentration (sub_pos.mpr hγ1 |> half_pos)
    (fun _ _ ↦ Nat.cast_nonneg _)
    (fun ω _ _ hst ↦ Nat.cast_le.mpr
      (multigraphCliqueNum_mono (paGraph_mono f hst ω) (finite_vertexSet_paGraph f _ ω)))
    (fun t r₁ r₂ ↦ measurableSet_paGraph_pred f t fun G ↦
      r₁ ≤ (multigraphCliqueNum G : ℝ) ∧ (multigraphCliqueNum G : ℝ) ≤ r₂)
    fun {δ} hδ ↦ ?_
  simpa only [show ∀ x : ℝ, (1 - γ) / 2 * x = (1 - γ) * x / 2 by intro x; ring] using
    exists_paMeasure_real_cliqueNum_bounds hf hγ1 hδ

/-! ### 3. Theorem 3 (`\label{thm:clustering}`) and Corollary 1.2 (`\label{cor:clusteringRV}`) -/

/-- **Repaired Theorem 3 (`intro.tex:134-137`, `proof_thm_2_3.tex:70-77`,
`\label{thm:clustering}`)**: for `IsRVEdgeStep f γ` (`γ < 1`) and `δ ∈ (0, 1)`, there exist
`c₁, c₂, c₃ > 0` depending on `f` and `δ` such that for all `t ≥ 2`,
`1 - c₃ / log t ≤ ℙ(c₁ t^{-(1 - γ)(1 + δ) / 2} ≤ c^{glob}(G_t(f)) ≤ c₂ t^{-(1 - γ)(1 - δ) / 2})`.
(Repairs the literal source statement's omission of `f`-dependence and replacement of unit
numerator `1 / log t` with `c₃ / log t`; see
`Papers/arxiv-2307.03732/README.md#formalization-notes`.) -/
theorem exists_paMeasure_real_globalClustering_bounds {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∀ t : ℕ, 2 ≤ t →
      1 - c₃ / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
        c₁ * (t : ℝ) ^ (-(1 - γ) * (1 + δ) / 2) ≤
          multigraphGlobalClustering (paGraph f t ω) ∧
        multigraphGlobalClustering (paGraph f t ω) ≤
          c₂ * (t : ℝ) ^ (-(1 - γ) * (1 - δ) / 2)} := by
  let δ' : ℝ := δ / 7
  have hδ' : 0 < δ' := div_pos hδ.1 (by norm_num)
  obtain ⟨C_Δ, hC_Δ, C'_Δ, hC'_Δ, C''_Δ, hC''_Δ, htri⟩ :=
    exists_paMeasure_real_triangleNum_bounds hf hγ1 hδ'
  obtain ⟨C_Λ, hC_Λ, C'_Λ, hC'_Λ, C''_Λ, hC''_Λ, hch⟩ :=
    exists_paMeasure_real_cherryNum_bounds hf hγ1 hδ'
  let c₁ : ℝ := 3 * C'_Δ / C_Λ
  let c₂ : ℝ := 3 * C_Δ / C'_Λ
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨c₁, hc₁, c₂, hc₂, C''_Δ + C''_Λ, add_pos hC''_Δ hC''_Λ, fun t ht2 ↦ ?_⟩
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  let S₁ : Set PASample := {ω : PASample |
    C'_Δ * (t : ℝ) ^ (3 * (1 - γ) * (1 - δ') / 2) ≤
      (multigraphTriangleNum (paGraph f t ω) : ℝ) ∧
    (multigraphTriangleNum (paGraph f t ω) : ℝ) ≤
      C_Δ * (t : ℝ) ^ (3 * (1 - γ) * (1 + δ') / 2)}
  let S₂ : Set PASample := {ω : PASample |
    C'_Λ * (t : ℝ) ^ (2 * (1 - γ) * (1 - δ')) ≤
      (multigraphCherryNum (paGraph f t ω) : ℝ) ∧
    (multigraphCherryNum (paGraph f t ω) : ℝ) ≤
      C_Λ * (t : ℝ) ^ (2 * (1 - γ) * (1 + δ'))}
  have hinter : S₁ ∩ S₂ ⊆ {ω : PASample |
      c₁ * (t : ℝ) ^ (-(1 - γ) * (1 + δ) / 2) ≤
        multigraphGlobalClustering (paGraph f t ω) ∧
      multigraphGlobalClustering (paGraph f t ω) ≤
        c₂ * (t : ℝ) ^ (-(1 - γ) * (1 - δ) / 2)} := by
    rintro ω ⟨⟨hΔ_low, hΔ_up⟩, ⟨hΛ_low, hΛ_up⟩⟩
    rw [mem_ofPred_eq, multigraphGlobalClustering_eq_three_mul_div]
    have hΛ_low_pos : 0 < C'_Λ * (t : ℝ) ^ (2 * (1 - γ) * (1 - δ')) :=
      mul_pos hC'_Λ (Real.rpow_pos_of_pos ht_pos _)
    have hΛ_pos : 0 < (multigraphCherryNum (paGraph f t ω) : ℝ) := hΛ_low_pos.trans_le hΛ_low
    have hΛ_up_pos : 0 < C_Λ * (t : ℝ) ^ (2 * (1 - γ) * (1 + δ')) :=
      mul_pos hC_Λ (Real.rpow_pos_of_pos ht_pos _)
    have hpow_low :
        3 * (C'_Δ * (t : ℝ) ^ (3 * (1 - γ) * (1 - δ') / 2)) /
          (C_Λ * (t : ℝ) ^ (2 * (1 - γ) * (1 + δ'))) =
        c₁ * (t : ℝ) ^ (-(1 - γ) * (1 + δ) / 2) := by
      have hexp : 3 * (1 - γ) * (1 - δ') / 2 - 2 * (1 - γ) * (1 + δ') =
          -(1 - γ) * (1 + δ) / 2 := by
        dsimp only [δ']; ring
      rw [← mul_assoc (3 : ℝ), mul_div_mul_comm, ← Real.rpow_sub ht_pos, hexp]
    have hpow_up :
        3 * (C_Δ * (t : ℝ) ^ (3 * (1 - γ) * (1 + δ') / 2)) /
          (C'_Λ * (t : ℝ) ^ (2 * (1 - γ) * (1 - δ'))) =
        c₂ * (t : ℝ) ^ (-(1 - γ) * (1 - δ) / 2) := by
      have hexp : 3 * (1 - γ) * (1 + δ') / 2 - 2 * (1 - γ) * (1 - δ') =
          -(1 - γ) * (1 - δ) / 2 := by
        dsimp only [δ']; ring
      rw [← mul_assoc (3 : ℝ), mul_div_mul_comm, ← Real.rpow_sub ht_pos, hexp]
    refine ⟨?_, ?_⟩
    · rw [← hpow_low]
      exact div_le_div₀ (by positivity) (by linarith) hΛ_pos hΛ_up
    · rw [← hpow_up]
      exact div_le_div₀ (by positivity) (by linarith) hΛ_low_pos hΛ_low
  exact (one_sub_add_div_le_measureReal_inter (htri t ht2) (hch t ht2)
    (measurableSet_paGraph_pred f t fun G ↦
      C'_Δ * (t : ℝ) ^ (3 * (1 - γ) * (1 - δ') / 2) ≤ (multigraphTriangleNum G : ℝ) ∧
      (multigraphTriangleNum G : ℝ) ≤ C_Δ * (t : ℝ) ^ (3 * (1 - γ) * (1 + δ') / 2))
    (measurableSet_paGraph_pred f t fun G ↦
      C'_Λ * (t : ℝ) ^ (2 * (1 - γ) * (1 - δ')) ≤ (multigraphCherryNum G : ℝ) ∧
      (multigraphCherryNum G : ℝ) ≤ C_Λ * (t : ℝ) ^ (2 * (1 - γ) * (1 + δ')))).trans
    (measureReal_mono hinter)

/-- **Triangle-count logarithmic convergence (`proof_thm_2_3.tex:119-121`,
`\label{cor:clusteringRV}`)**: for `IsRVEdgeStep f γ` (`γ < 1`), almost surely under `paMeasure`,
`log Δ(G_t(f)) / log t → 3(1 - γ) / 2` as `t → ∞`. -/
theorem ae_tendsto_log_triangleNum_div_log {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) :
    ∀ᵐ ω ∂paMeasure, Tendsto
      (fun t : ℕ ↦ Real.log (multigraphTriangleNum (paGraph f t ω) : ℝ) / Real.log (t : ℝ))
      atTop (𝓝 (3 * (1 - γ) / 2)) := by
  have hα : 0 < 3 * (1 - γ) / 2 := by linarith [sub_pos.mpr hγ1]
  refine ae_tendsto_log_div_log_of_concentration hα
    (fun _ _ ↦ Nat.cast_nonneg _)
    (fun ω _ _ hst ↦ Nat.cast_le.mpr
      (multigraphTriangleNum_mono (paGraph_mono f hst ω) (finite_vertexSet_paGraph f _ ω)))
    (fun t r₁ r₂ ↦ measurableSet_paGraph_pred f t fun G ↦
      r₁ ≤ (multigraphTriangleNum G : ℝ) ∧ (multigraphTriangleNum G : ℝ) ≤ r₂)
    fun {δ} hδ ↦ ?_
  obtain ⟨C, hC, C', hC', C'', hC'', hbound⟩ :=
    exists_paMeasure_real_triangleNum_bounds hf hγ1 hδ.1
  refine ⟨C', hC', C, hC, C'', hC'', fun t ht2 ↦ ?_⟩
  simpa only [show ∀ x : ℝ, 3 * (1 - γ) / 2 * x = 3 * (1 - γ) * x / 2 by intro x; ring] using
    hbound t ht2

/-- **Cherry-count logarithmic convergence (`proof_thm_2_3.tex:122-125`,
`\label{cor:clusteringRV}`)**: for `IsRVEdgeStep f γ` (`γ < 1`), almost surely under `paMeasure`,
`log Λ(G_t(f)) / log t → 2(1 - γ)` as `t → ∞`. -/
theorem ae_tendsto_log_cherryNum_div_log {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) :
    ∀ᵐ ω ∂paMeasure, Tendsto
      (fun t : ℕ ↦ Real.log (multigraphCherryNum (paGraph f t ω) : ℝ) / Real.log (t : ℝ))
      atTop (𝓝 (2 * (1 - γ))) := by
  have hα : 0 < 2 * (1 - γ) := by linarith [sub_pos.mpr hγ1]
  refine ae_tendsto_log_div_log_of_concentration hα
    (fun _ _ ↦ Nat.cast_nonneg _)
    (fun ω _ _ hst ↦ Nat.cast_le.mpr
      (multigraphCherryNum_mono (paGraph_mono f hst ω) (finite_vertexSet_paGraph f _ ω)))
    (fun t r₁ r₂ ↦ measurableSet_paGraph_pred f t fun G ↦
      r₁ ≤ (multigraphCherryNum G : ℝ) ∧ (multigraphCherryNum G : ℝ) ≤ r₂)
    fun {δ} hδ ↦ ?_
  obtain ⟨C, hC, C', hC', C'', hC'', hbound⟩ :=
    exists_paMeasure_real_cherryNum_bounds hf hγ1 hδ.1
  refine ⟨C', hC', C, hC, C'', hC'', fun t ht2 ↦ ?_⟩
  simpa only [show ∀ x : ℝ, 2 * (1 - γ) * x = 2 * (1 - γ) * x by intro x; rfl] using
    hbound t ht2

/-- **Corollary 1.2 (`intro.tex:144-148`, `proof_thm_2_3.tex:112-127`,
`\label{cor:clusteringRV}`)**: for `IsRVEdgeStep f γ` (`γ < 1`), almost surely under `paMeasure`,
`log c^{glob}(G_t(f)) / log t → -(1 - γ) / 2` as `t → ∞`. -/
theorem ae_tendsto_log_globalClustering_div_log {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) :
    ∀ᵐ ω ∂paMeasure, Tendsto
      (fun t : ℕ ↦ Real.log (multigraphGlobalClustering (paGraph f t ω)) / Real.log (t : ℝ))
      atTop (𝓝 (-(1 - γ) / 2)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  filter_upwards [ae_tendsto_log_triangleNum_div_log hf hγ1,
    ae_tendsto_log_cherryNum_div_log hf hγ1] with ω hΔ hΛ
  have hlog_top : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog3 : Tendsto (fun t : ℕ ↦ Real.log (3 : ℝ) / Real.log (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hcomb : Tendsto (fun t : ℕ ↦
      Real.log (3 : ℝ) / Real.log (t : ℝ) +
      Real.log (multigraphTriangleNum (paGraph f t ω) : ℝ) / Real.log (t : ℝ) -
      Real.log (multigraphCherryNum (paGraph f t ω) : ℝ) / Real.log (t : ℝ))
      atTop (𝓝 (-(1 - γ) / 2)) := by
    have hlim := (hlog3.add hΔ).sub hΛ
    simpa only [show (0 : ℝ) + 3 * (1 - γ) / 2 - 2 * (1 - γ) = -(1 - γ) / 2 by ring] using hlim
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    hΔ.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < 3 * (1 - γ) / 2)),
    hΛ.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < 2 * (1 - γ)))] with t ht2 hΔpos hΛpos
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hlogΔ_pos : 0 < Real.log (multigraphTriangleNum (paGraph f t ω) : ℝ) := by
    rwa [lt_div_iff₀ hlogt_pos, zero_mul] at hΔpos
  have hlogΛ_pos : 0 < Real.log (multigraphCherryNum (paGraph f t ω) : ℝ) := by
    rwa [lt_div_iff₀ hlogt_pos, zero_mul] at hΛpos
  have hΔ_ge1 : (1 : ℝ) ≤ (multigraphTriangleNum (paGraph f t ω) : ℝ) :=
    one_le_of_nonneg_of_log_pos (Nat.cast_nonneg _) hlogΔ_pos
  have hΛ_ge1 : (1 : ℝ) ≤ (multigraphCherryNum (paGraph f t ω) : ℝ) :=
    one_le_of_nonneg_of_log_pos (Nat.cast_nonneg _) hlogΛ_pos
  have hΔ_ne : (multigraphTriangleNum (paGraph f t ω) : ℝ) ≠ 0 := by linarith
  have hΛ_ne : (multigraphCherryNum (paGraph f t ω) : ℝ) ≠ 0 := by linarith
  rw [multigraphGlobalClustering_eq_three_mul_div, Real.log_div (mul_ne_zero (by norm_num) hΔ_ne)
    hΛ_ne, Real.log_mul (by norm_num) hΔ_ne]
  ring

/-! ### 4. Corollary 1.3 (`\label{cor:inverserel}`) -/

/-- **Repaired Corollary 1.3 (`intro.tex:157-161`, `proof_thm_2_3.tex:130-139`,
`\label{cor:inverserel}`)**: for `IsRVEdgeStep f γ` (`γ < 1`) and `δ ∈ (0, 1)`, there exist
`c₁, c₂, c₃ > 0` depending on `f` and `δ` such that for all `t ≥ 2`,
`1 - c₃ / log t ≤ ℙ(c₁ / ω(G_t(f))^{1 + δ} ≤ c^{glob}(G_t(f)) ≤ c₂ / ω(G_t(f))^{1 - δ})`.
(Repairs the literal source statement's omission of `f`-dependence and replacement of unit
numerator `1 / log t` with `c₃ / log t`; see
`Papers/arxiv-2307.03732/README.md#formalization-notes`.) -/
theorem exists_paMeasure_real_inverseRelation_bounds {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∀ t : ℕ, 2 ≤ t →
      1 - c₃ / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
        c₁ / (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 + δ) ≤
          multigraphGlobalClustering (paGraph f t ω) ∧
        multigraphGlobalClustering (paGraph f t ω) ≤
          c₂ / (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 - δ)} := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let δ' : ℝ := δ / 4
  have hδ' : δ' ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hδ.1 (by norm_num), by
    dsimp only [δ']; linarith [hδ.2]⟩
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hcliq⟩ :=
    exists_paMeasure_real_cliqueNum_bounds hf hγ1 hδ'
  obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, hclust⟩ :=
    exists_paMeasure_real_globalClustering_bounds hf hγ1 hδ'
  let c₁ : ℝ := b₁ * a₁ ^ (1 + δ)
  let c₂ : ℝ := b₂ * a₂ ^ (1 - δ)
  have hc₁ : 0 < c₁ := mul_pos hb₁ (Real.rpow_pos_of_pos ha₁ _)
  have hc₂ : 0 < c₂ := mul_pos hb₂ (Real.rpow_pos_of_pos ha₂ _)
  refine ⟨c₁, hc₁, c₂, hc₂, a₃ + b₃, add_pos ha₃ hb₃, fun t ht2 ↦ ?_⟩
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  let S₁ : Set PASample := {ω : PASample |
    a₁ * (t : ℝ) ^ ((1 - γ) * (1 - δ') / 2) ≤ (multigraphCliqueNum (paGraph f t ω) : ℝ) ∧
    (multigraphCliqueNum (paGraph f t ω) : ℝ) ≤ a₂ * (t : ℝ) ^ ((1 - γ) * (1 + δ') / 2)}
  let S₂ : Set PASample := {ω : PASample |
    b₁ * (t : ℝ) ^ (-(1 - γ) * (1 + δ') / 2) ≤ multigraphGlobalClustering (paGraph f t ω) ∧
    multigraphGlobalClustering (paGraph f t ω) ≤ b₂ * (t : ℝ) ^ (-(1 - γ) * (1 - δ') / 2)}
  have hinter : S₁ ∩ S₂ ⊆ {ω : PASample |
      c₁ / (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 + δ) ≤
        multigraphGlobalClustering (paGraph f t ω) ∧
      multigraphGlobalClustering (paGraph f t ω) ≤
        c₂ / (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 - δ)} := by
    rintro ω ⟨⟨hω_low, hω_up⟩, ⟨hgl_low, hgl_up⟩⟩
    rw [mem_ofPred_eq]
    have hω_ge1 : (1 : ℝ) ≤ (multigraphCliqueNum (paGraph f t ω) : ℝ) := by
      exact_mod_cast one_le_multigraphCliqueNum_paGraph f t ω
    have hω_pos : 0 < (multigraphCliqueNum (paGraph f t ω) : ℝ) := zero_lt_one.trans_le hω_ge1
    have hpow_p_pos : 0 < (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 + δ) :=
      Real.rpow_pos_of_pos hω_pos _
    have hpow_m_pos : 0 < (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 - δ) :=
      Real.rpow_pos_of_pos hω_pos _
    have hpow_p_ge :
        a₁ ^ (1 + δ) * (t : ℝ) ^ ((1 - γ) * (1 - δ') * (1 + δ) / 2) ≤
          (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 + δ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hω_low (by linarith [hδ.1] : 0 ≤ 1 + δ)
      rw [Real.mul_rpow ha₁.le (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le] at h1
      exact h1.trans_eq' (by congr 2; ring)
    have hpow_m_le :
        (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 - δ) ≤
          a₂ ^ (1 - δ) * (t : ℝ) ^ ((1 - γ) * (1 + δ') * (1 - δ) / 2) := by
      have h1 := Real.rpow_le_rpow hω_pos.le hω_up (by linarith [hδ.2] : 0 ≤ 1 - δ)
      rw [Real.mul_rpow ha₂.le (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le] at h1
      exact h1.trans_eq (by congr 2; ring)
    have hlow_exp_nn : 0 ≤ -(1 - γ) * (1 + δ') / 2 + (1 - γ) * (1 - δ') * (1 + δ) / 2 := by
      have hid : -(1 - γ) * (1 + δ') / 2 + (1 - γ) * (1 - δ') * (1 + δ) / 2 =
          ((1 - γ) / 2) * (δ * (2 - δ) / 4) := by
        dsimp only [δ']; ring
      rw [hid]
      have h2δ : 0 < 2 - δ := by linarith [hδ.2]
      have hδpos : 0 < δ := hδ.1
      positivity
    have hup_exp_np : -(1 - γ) * (1 - δ') / 2 + (1 - γ) * (1 + δ') * (1 - δ) / 2 ≤ 0 := by
      have hid : -(1 - γ) * (1 - δ') / 2 + (1 - γ) * (1 + δ') * (1 - δ) / 2 =
          -(((1 - γ) / 2) * (δ * (2 + δ) / 4)) := by
        dsimp only [δ']; ring
      rw [hid]
      have h2δ : 0 < 2 + δ := by linarith [hδ.1]
      have hδpos : 0 < δ := hδ.1
      linarith [show 0 ≤ ((1 - γ) / 2) * (δ * (2 + δ) / 4) by positivity]
    refine ⟨(div_le_iff₀ hpow_p_pos).mpr ?_, (le_div_iff₀ hpow_m_pos).mpr ?_⟩
    · calc c₁
          ≤ c₁ * (t : ℝ) ^ (-(1 - γ) * (1 + δ') / 2 + (1 - γ) * (1 - δ') * (1 + δ) / 2) :=
            le_mul_of_one_le_right hc₁.le (Real.one_le_rpow ht_ge1 hlow_exp_nn)
        _ = (b₁ * (t : ℝ) ^ (-(1 - γ) * (1 + δ') / 2)) *
              (a₁ ^ (1 + δ) * (t : ℝ) ^ ((1 - γ) * (1 - δ') * (1 + δ) / 2)) := by
            rw [Real.rpow_add ht_pos]; dsimp only [c₁]; ring
        _ ≤ multigraphGlobalClustering (paGraph f t ω) *
              (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 + δ) :=
            mul_le_mul hgl_low hpow_p_ge (by positivity) (multigraphGlobalClustering_nonneg _)
    · calc multigraphGlobalClustering (paGraph f t ω) *
            (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 - δ)
          ≤ (b₂ * (t : ℝ) ^ (-(1 - γ) * (1 - δ') / 2)) *
              (a₂ ^ (1 - δ) * (t : ℝ) ^ ((1 - γ) * (1 + δ') * (1 - δ) / 2)) :=
            mul_le_mul hgl_up hpow_m_le hpow_m_pos.le (by positivity)
        _ = c₂ * (t : ℝ) ^ (-(1 - γ) * (1 - δ') / 2 + (1 - γ) * (1 + δ') * (1 - δ) / 2) := by
            rw [Real.rpow_add ht_pos]; dsimp only [c₂]; ring
        _ ≤ c₂ := mul_le_of_le_one_right hc₂.le
            (Real.rpow_le_one_of_one_le_of_nonpos ht_ge1 hup_exp_np)
  exact (one_sub_add_div_le_measureReal_inter (hcliq t ht2) (hclust t ht2)
    (measurableSet_paGraph_pred f t fun G ↦
      a₁ * (t : ℝ) ^ ((1 - γ) * (1 - δ') / 2) ≤ (multigraphCliqueNum G : ℝ) ∧
      (multigraphCliqueNum G : ℝ) ≤ a₂ * (t : ℝ) ^ ((1 - γ) * (1 + δ') / 2))
    (measurableSet_paGraph_pred f t fun G ↦
      b₁ * (t : ℝ) ^ (-(1 - γ) * (1 + δ') / 2) ≤ multigraphGlobalClustering G ∧
      multigraphGlobalClustering G ≤ b₂ * (t : ℝ) ^ (-(1 - γ) * (1 - δ') / 2))).trans
    (measureReal_mono hinter)

end Papers.arxiv_2307_03732
