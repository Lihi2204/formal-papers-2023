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

public import Papers.arxiv_2307_03732.LargeCliques
public import Papers.arxiv_2307_03732.SimpleEdges

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# High-Probability Bounds on Triangles, Cherries, and Clique Lower Tails

Formalizes the Theorem 2 clique-number lower bound (`\label{thm:clique}`) and Theorems 6 and 7
(`\label{thm:triangles}`, `\label{thm:cherries}`) giving high-probability upper and lower polynomial
bounds on the triangle count $\Delta(G_t(f))$ and cherry count $\Lambda(G_t(f))$ for regularly
varying decreasing edge-step functions of index $-\gamma$ ($\gamma \in [0, 1)$) from Alves, Ribeiro,
and Sanchis (*Clustering and Cliques in P.A random graphs with edge insertion*,
`arXiv:2307.03732v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2307.03732».exists_paMeasure_real_cliqueNum_ge`: Theorem 2 lower bound on
  $\omega(G_t(f))$.
- `Papers.«arxiv-2307.03732».exists_paMeasure_real_triangleNum_bounds`: Theorem 6
  (`\label{thm:triangles}`), high-probability upper and lower bounds on $\Delta(G_t(f))$.
- `Papers.«arxiv-2307.03732».exists_paMeasure_real_cherryNum_bounds`: Theorem 7
  (`\label{thm:cherries}`), high-probability upper and lower bounds on $\Lambda(G_t(f))$.

## Source correspondence

Corresponds to `{proof_thm_2_3,triangles}.tex`
(`arXiv:2307.03732v1`):
- `proof_thm_2_3.tex:21-54`: `exists_paMeasure_real_cliqueNum_ge`.
- `proof_thm_2_3.tex:8-12` and `triangles.tex:12-45` (`\label{thm:triangles}`,
  `\label{ss:triangles}`): `exists_paMeasure_real_triangleNum_bounds`.
- `proof_thm_2_3.tex:14-18` and `triangles.tex:47-138` (`\label{thm:cherries}`,
  `\label{ss:cherries}`): `exists_paMeasure_real_cherryNum_bounds`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2307_03732

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph MeasureTheory ProbabilityTheory Topology

/-! ### 1. Asymptotic, Combinatorial, and Simple-Edge Upper-Tail Helpers -/

private lemma one_sub_div_log_le_measureReal_of_le {t t₀ : ℕ} (ht2 : 2 ≤ t) (htt₀ : t ≤ t₀)
    {C : ℝ} (hC : Real.log (t₀ : ℝ) ≤ C) (S : Set PASample) :
    1 - C / Real.log (t : ℝ) ≤ paMeasure.real S := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hlog_le : Real.log (t : ℝ) ≤ C :=
    (Real.log_le_log ht_pos (by exact_mod_cast htt₀)).trans hC
  have hdiv : 1 ≤ C / Real.log (t : ℝ) := (one_le_div hlog_pos).mpr hlog_le
  exact (sub_nonpos.mpr hdiv).trans measureReal_nonneg

private lemma tendsto_log_mul_rpow_neg_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) * (t : ℝ) ^ (-r)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x * x ^ (-r)) atTop (𝓝 0) := by
    have hbd := (isLittleO_log_rpow_atTop (half_pos hr)).bound zero_lt_one
    refine squeeze_zero' ?_ ?_ (tendsto_rpow_neg_atTop (half_pos hr))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact mul_nonneg (Real.log_nonneg hx) (Real.rpow_nonneg (zero_le_one.trans hx) _)
    · filter_upwards [eventually_ge_atTop (1 : ℝ), hbd] with x hx hle
      have hx_pos : 0 < x := zero_lt_one.trans_le hx
      rw [Real.norm_of_nonneg (Real.log_nonneg hx), one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hle
      refine (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hx_pos.le _)).trans_eq ?_
      rw [← Real.rpow_add hx_pos]; congr 1; ring
  exact h1.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_mul_exp_neg_rpow_atTop {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) * Real.exp (-c * (t : ℝ) ^ b)) atTop (𝓝 0) := by
  let k : ℕ := ⌈1 / b⌉₊ + 1
  have hb_le : 1 ≤ (k : ℝ) * b := by
    have h1 : 1 ≤ (⌈1 / b⌉₊ : ℝ) * b := (div_le_iff₀ hb).mp (Nat.le_ceil _)
    have h2 : (⌈1 / b⌉₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hb.le)
  let y : ℕ → ℝ := fun t ↦ c * (t : ℝ) ^ b
  have hy_top : Tendsto y atTop atTop :=
    ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hlim : Tendsto (fun t : ℕ ↦ (c⁻¹) ^ k * ((y t) ^ k * Real.exp (-(y t)))) atTop (𝓝 0) := by
    simpa using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hy_top).const_mul ((c⁻¹) ^ k)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast ht)) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have ht_pos : (0 : ℝ) < t := zero_lt_one.trans_le ht1
    have hlog_le : Real.log (t : ℝ) ≤ (t : ℝ) :=
      (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
    have hpow : (t : ℝ) ≤ (c⁻¹) ^ k * (y t) ^ k := by
      calc (t : ℝ) = (t : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (t : ℝ) ^ ((k : ℝ) * b) := Real.rpow_le_rpow_of_exponent_le ht1 hb_le
        _ = (c⁻¹) ^ k * (y t) ^ k := by
            rw [mul_comm (k : ℝ) b, Real.rpow_mul ht_pos.le, Real.rpow_natCast, ← mul_pow]
            dsimp only [y]; rw [inv_mul_cancel_left₀ hc.ne']
    exact (mul_le_mul_of_nonneg_right (hlog_le.trans hpow) (Real.exp_pos _).le).trans_eq
      (by dsimp only [y]; ring_nf)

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

private lemma natCast_choose_two_ge {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 2 / 4 ≤ (k.choose 2 : ℝ) := by
  have hmul : 2 * k.choose 2 = k * (k - 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose k 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero,
      show Nat.factorial 2 = 2 by decide] at h
    rw [Nat.mul_comm (k - 1) k] at h
    exact h.symm
  have hmulR : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    have := congrArg (Nat.cast : ℕ → ℝ) hmul
    push_cast [show 1 ≤ k by omega] at this
    exact this
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
  have hprod : (k : ℝ) ^ 2 / 2 ≤ 2 * (k.choose 2 : ℝ) := by
    rw [hmulR]
    calc (k : ℝ) ^ 2 / 2 = (k : ℝ) * ((k : ℝ) / 2) := by ring
      _ ≤ (k : ℝ) * ((k : ℝ) - 1) := by gcongr
  linarith

private lemma measurable_simpleEdgeCount_paGraph (f : ℝ → ℝ) (t : ℕ) :
    Measurable fun ω : PASample ↦ (simpleEdgeCount (paGraph f t ω) : ℝ) :=
  measurable_from_top.comp <|
    @Measurable.comp PASample (Graph ℕ ℕ) ℕ _ instMeasurableSpaceGraph _
      simpleEdgeCount (paGraph f t) (fun _ _ ↦ trivial) (measurable_paGraph f t)

private lemma integrable_simpleEdgeCount_paGraph' (f : ℝ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ (simpleEdgeCount (paGraph f t ω) : ℝ)) paMeasure :=
  Integrable.of_bound (measurable_simpleEdgeCount_paGraph f t).aestronglyMeasurable
    ((t : ℝ) ^ 2 + (t : ℝ)) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hcard : V(paGraph f t ω).ncard ≤ t := by
        calc V(paGraph f t ω).ncard
            ≤ (Finset.Icc 1 (max 1 t)).card := by
              rw [← Set.ncard_coe_finset]
              exact Set.ncard_le_ncard (vertexSet_paGraph_subset_Icc f t ω) (Finset.finite_toSet _)
          _ = t := by rw [Nat.card_Icc, max_eq_right ht]; omega
      have hV : V(paGraph f t ω).Finite := finite_vertexSet_paGraph f t ω
      let _ : Fintype V(paGraph f t ω) := hV.fintype
      classical
      have hsec : simpleEdgeCount (paGraph f t ω) ≤ (t : ℕ) ^ 2 := by
        calc simpleEdgeCount (paGraph f t ω)
            = (paGraph f t ω).toSimpleGraph.edgeFinset.card :=
              simpleEdgeCount_eq_card_edgeFinset _
          _ ≤ (Finset.univ : Finset (V(paGraph f t ω) × V(paGraph f t ω))).card := by
              have hle : (paGraph f t ω).toSimpleGraph.edgeFinset.card ≤
                  (Fintype.card V(paGraph f t ω)) ^ 2 := by
                have h := (paGraph f t ω).toSimpleGraph.card_edgeFinset_le_card_choose_two
                have h2 : (Fintype.card V(paGraph f t ω)).choose 2 ≤
                    (Fintype.card V(paGraph f t ω)) ^ 2 := by
                  rw [Nat.choose_two_right, sq]
                  exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
                exact h.trans h2
              simpa [Fintype.card_prod, sq] using hle
          _ ≤ t ^ 2 := by
              rw [Finset.card_univ, Fintype.card_prod, Set.fintypeCard_eq_ncard]
              nlinarith
      have : (simpleEdgeCount (paGraph f t ω) : ℝ) ≤ (t : ℝ) ^ 2 := by exact_mod_cast hsec
      linarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t])

private lemma exists_paMeasure_real_simpleEdgeCount_gt_le {f : ℝ → ℝ} {γ : ℝ}
    (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ t₀ : ℕ, 3 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      paMeasure.real {ω : PASample |
        C * (t : ℝ) ^ ((1 - γ) * (1 + δ)) < (simpleEdgeCount (paGraph f t ω) : ℝ)} ≤
        1 / Real.log (t : ℝ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let ε : ℝ := (1 - γ) * δ / 2
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC_pos, hCE⟩ := exists_integral_simpleEdgeCount_le hf hγ1 hε
  have hlim : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) * (t : ℝ) ^ (-ε)) atTop (𝓝 0) :=
    tendsto_log_mul_rpow_neg_atTop hε
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (hlim.eventually (Iic_mem_nhds zero_lt_one))
  refine ⟨C, hC_pos, max 3 t₁, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht3 : 3 ≤ t := (le_max_left 3 t₁).trans ht
  have ht1 : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  let u : ℝ := C * (t : ℝ) ^ ((1 - γ) * (1 + δ))
  have hu_pos : 0 < u := mul_pos hC_pos (Real.rpow_pos_of_pos ht_pos _)
  have hmarkov : u * paMeasure.real {ω : PASample |
      u ≤ (simpleEdgeCount (paGraph f t ω) : ℝ)} ≤
      ∫ ω, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure :=
    mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ Nat.cast_nonneg _)
      (integrable_simpleEdgeCount_paGraph' f ht1) u
  have hle_exp : ∫ ω, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure ≤
      C * (t : ℝ) ^ (1 - γ + ε) := hCE t ht1
  have hdiv : paMeasure.real {ω : PASample |
      u < (simpleEdgeCount (paGraph f t ω) : ℝ)} ≤
      (C * (t : ℝ) ^ (1 - γ + ε)) / u := by
    have hm := measureReal_mono (μ := paMeasure)
      (s₁ := {ω | u < (simpleEdgeCount (paGraph f t ω) : ℝ)})
      (s₂ := {ω | u ≤ (simpleEdgeCount (paGraph f t ω) : ℝ)})
      (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)
    have hdiv1 := (div_le_div_iff_of_pos_right hu_pos).mpr (hmarkov.trans hle_exp)
    rw [mul_div_cancel_left₀ _ hu_pos.ne'] at hdiv1
    exact hm.trans hdiv1
  have hrat_eq : (C * (t : ℝ) ^ (1 - γ + ε)) / u = (t : ℝ) ^ (-ε) := by
    dsimp only [u]
    rw [mul_div_mul_left _ _ hC_pos.ne', ← Real.rpow_sub ht_pos]
    congr 1; dsimp only [ε]; ring
  have hlog_mul : Real.log (t : ℝ) * (t : ℝ) ^ (-ε) ≤ 1 := ht₁ t ((le_max_right 3 t₁).trans ht)
  have hinv_log : (t : ℝ) ^ (-ε) ≤ 1 / Real.log (t : ℝ) := by
    rw [le_div_iff₀ hlog_pos]; linarith
  exact hdiv.trans (hrat_eq.le.trans hinv_log)

/-! ### 2. Theorem 2 Clique Lower Bound and Theorem 6 (`\label{thm:triangles}`) -/

/-- **Theorem 2 lower bound (`intro.tex:98-101`, `\label{thm:clique}`)**: for `IsRVEdgeStep f γ`
(`γ < 1`) and `δ ∈ (0, 1)`, there exist `c₁, c₃ > 0` depending on `f` and `δ` such that
`1 - c₃ / log t ≤ ℙ(c₁ t^{(1 - γ)(1 - δ) / 2} ≤ ω(G_t(f)))` for all `t ≥ 2`. -/
theorem exists_paMeasure_real_cliqueNum_ge {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ c₁ > 0, ∃ c₃ > 0, ∀ t : ℕ, 2 ≤ t →
      1 - c₃ / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
        c₁ * (t : ℝ) ^ ((1 - γ) * (1 - δ) / 2) ≤
          (multigraphCliqueNum (paGraph f t ω) : ℝ)} := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let δ' : ℝ := δ / 2
  have hδ' : δ' ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hδ.1, by dsimp only [δ']; linarith [hδ.2]⟩
  obtain ⟨c₂, hc₂_pos, hclique⟩ := exists_paMeasure_real_clique_ge_expectedVertexSum hf.1 hδ'
  let ε : ℝ := (1 - γ) * δ / 8
  have hε : 0 < ε := by
    have : 0 < δ := hδ.1
    dsimp only [ε]; positivity
  have h1γε : 0 < 1 - γ - ε := by
    have : ε < 1 - γ := by dsimp only [ε]; nlinarith [h1γ, hδ.2]
    linarith
  obtain ⟨c₀, hc₀_pos, _, _, hF⟩ := hf.exists_expectedVertexSum_rpow_bounds hγ1 hε
  let α : ℝ := ((1 - δ') / 2) * (1 - γ - ε)
  have hα_pos : 0 < α := by
    have : 0 < (1 - δ') / 2 := by linarith [hδ'.2]
    exact mul_pos this h1γε
  let η : ℝ := α - (1 - γ) * (1 - δ) / 2
  have hη_pos : 0 < η := by
    have hid : η = (1 - γ) * (3 * δ + δ ^ 2 / 2) / 16 := by
      dsimp only [η, α, δ', ε]; ring
    rw [hid]
    have hnum : 0 < 3 * δ + δ ^ 2 / 2 := by nlinarith [hδ.1]
    positivity
  let c_low : ℝ := c₀ * (1 / 2 : ℝ) ^ (1 - γ - ε)
  have hc_low : 0 < c_low := mul_pos hc₀_pos (Real.rpow_pos_of_pos (by norm_num) _)
  let c₁ : ℝ := c₂ * c_low * η
  have hc₁_pos : 0 < c₁ := by positivity
  let c_exp : ℝ := c₂ * c_low * α / 8
  have hc_exp : 0 < c_exp := by positivity
  have hlim_exp : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) *
      Real.exp (-c_exp * (t : ℝ) ^ (α / 2))) atTop (𝓝 0) :=
    tendsto_log_mul_exp_neg_rpow_atTop (half_pos hα_pos) hc_exp
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (hlim_exp.eventually (Iic_mem_nhds zero_lt_one))
  let t₀ : ℕ := max 3 t₁
  let c₃ : ℝ := max 3 (Real.log (t₀ : ℝ))
  have hc₃_pos : 0 < c₃ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨c₁, hc₁_pos, c₃, hc₃_pos, fun t ht2 ↦ ?_⟩
  rcases le_or_gt t t₀ with htt₀ | htt₀
  · exact one_sub_div_log_le_measureReal_of_le ht2 htt₀ (le_max_right _ _) _
  · have ht3 : 3 ≤ t := (le_max_left 3 t₁).trans htt₀.le
    have ht1 : 1 ≤ t := by omega
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
    have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    have hlog_gt1 : 1 < Real.log (t : ℝ) := by
      rw [Real.lt_log_iff_exp_lt ht_pos]
      linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ t by exact_mod_cast ht3]
    have hlog_pos : 0 < Real.log (t : ℝ) := zero_lt_one.trans hlog_gt1
    let A : ℝ := (t : ℝ) ^ ((1 - δ') / 2)
    have hA_ge1 : 1 ≤ A := Real.one_le_rpow ht_ge1 (by linarith [hδ'.2])
    have hn1 : 1 ≤ ⌊A⌋₊ := Nat.le_floor (by exact_mod_cast hA_ge1)
    have hA_le_floor : A / 2 ≤ (⌊A⌋₊ : ℝ) := by
      have hnR : (1 : ℝ) ≤ (⌊A⌋₊ : ℝ) := by exact_mod_cast hn1
      linarith [Nat.lt_floor_add_one A]
    have hFA : c_low * (t : ℝ) ^ α ≤ expectedVertexSum f A := by
      rw [expectedVertexSum_eq_floor f hA_ge1]
      have h1 := (hF ⌊A⌋₊ hn1).1
      have h2 : (A / 2) ^ (1 - γ - ε) ≤ (⌊A⌋₊ : ℝ) ^ (1 - γ - ε) :=
        Real.rpow_le_rpow (by positivity) hA_le_floor h1γε.le
      have h3 : (A / 2) ^ (1 - γ - ε) = (1 / 2 : ℝ) ^ (1 - γ - ε) * (t : ℝ) ^ α := by
        rw [div_eq_mul_inv, mul_comm A, ← one_div, Real.mul_rpow (by positivity) (by positivity)]
        dsimp only [A, α]
        rw [← Real.rpow_mul ht_pos.le]
      linarith [mul_le_mul_of_nonneg_left (h3 ▸ h2) hc₀_pos.le]
    have hlog_η : Real.log (t : ℝ) ≤ (1 / η) * (t : ℝ) ^ η := by
      have h := Real.log_le_rpow_div ht_pos.le hη_pos
      rwa [div_eq_mul_inv, mul_comm, ← one_div] at h
    have hthr_le : c₁ * (t : ℝ) ^ ((1 - γ) * (1 - δ) / 2) ≤
        c₂ * expectedVertexSum f A / Real.log (t : ℝ) := by
      have hnum : c₂ * (c_low * (t : ℝ) ^ α) ≤ c₂ * expectedVertexSum f A :=
        mul_le_mul_of_nonneg_left hFA hc₂_pos.le
      have hnum_nn : 0 ≤ c₂ * expectedVertexSum f A :=
        (mul_pos hc₂_pos (mul_pos hc_low (Real.rpow_pos_of_pos ht_pos _))).le.trans hnum
      have hdiv1 := div_le_div₀ hnum_nn hnum hlog_pos hlog_η
      have hα_split : α = (1 - γ) * (1 - δ) / 2 + η := by dsimp only [η]; ring
      have hpow_split : (t : ℝ) ^ α = (t : ℝ) ^ ((1 - γ) * (1 - δ) / 2) * (t : ℝ) ^ η := by
        rw [hα_split, Real.rpow_add ht_pos]
      have hrp_ne : (t : ℝ) ^ η ≠ 0 := (Real.rpow_pos_of_pos ht_pos η).ne'
      have heq : c₁ * (t : ℝ) ^ ((1 - γ) * (1 - δ) / 2) =
          c₂ * (c_low * (t : ℝ) ^ α) / ((1 / η) * (t : ℝ) ^ η) := by
        rw [hpow_split]; dsimp only [c₁]; field_simp [hη_pos.ne', hrp_ne]
      exact heq.le.trans hdiv1
    have hAB : A ≤ A * Real.log (t : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hlog_gt1.le (by positivity)
    have hFB : c_low * (t : ℝ) ^ α ≤ expectedVertexSum f (A * Real.log (t : ℝ)) :=
      hFA.trans (hf.1.1.monotone_expectedVertexSum hAB)
    have hlog_half : Real.log (t : ℝ) ≤ (2 / α) * (t : ℝ) ^ (α / 2) := by
      have h := Real.log_le_rpow_div ht_pos.le (half_pos hα_pos)
      refine h.trans_eq ?_
      rw [div_div_eq_mul_div]; ring
    have hexp_arg : c_exp * (t : ℝ) ^ (α / 2) ≤
        c₂ * expectedVertexSum f (A * Real.log (t : ℝ)) / (4 * Real.log (t : ℝ)) := by
      have hnum := mul_le_mul_of_nonneg_left hFB hc₂_pos.le
      have hnum_nn : 0 ≤ c₂ * expectedVertexSum f (A * Real.log (t : ℝ)) :=
        (mul_pos hc₂_pos (mul_pos hc_low (Real.rpow_pos_of_pos ht_pos _))).le.trans hnum
      have hdiv := div_le_div₀ hnum_nn hnum
        (by positivity : 0 < 4 * Real.log (t : ℝ))
        (mul_le_mul_of_nonneg_left hlog_half (by norm_num))
      have hpow_split : (t : ℝ) ^ α = (t : ℝ) ^ (α / 2) * (t : ℝ) ^ (α / 2) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      have hrp_ne : (t : ℝ) ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      have heq : c_exp * (t : ℝ) ^ (α / 2) =
          c₂ * (c_low * (t : ℝ) ^ α) / (4 * ((2 / α) * (t : ℝ) ^ (α / 2))) := by
        rw [hpow_split]; dsimp only [c_exp]; field_simp [hα_pos.ne', hrp_ne]; ring
      exact heq.le.trans hdiv
    have hexp_le : Real.exp (-c₂ * expectedVertexSum f (A * Real.log (t : ℝ)) /
        (4 * Real.log (t : ℝ))) ≤ 1 / Real.log (t : ℝ) := by
      have h1 : Real.exp (-c₂ * expectedVertexSum f (A * Real.log (t : ℝ)) /
          (4 * Real.log (t : ℝ))) ≤ Real.exp (-c_exp * (t : ℝ) ^ (α / 2)) := by
        apply Real.exp_le_exp.mpr
        rw [neg_mul, neg_div, neg_mul c_exp]
        exact neg_le_neg hexp_arg
      have h2 := ht₁ t ((le_max_right 3 t₁).trans htt₀.le)
      have h3 : Real.exp (-c_exp * (t : ℝ) ^ (α / 2)) ≤ 1 / Real.log (t : ℝ) := by
        rw [le_div_iff₀ hlog_pos]; linarith
      exact h1.trans h3
    have hprob := hclique t ht2
    have hmono := measureReal_mono (μ := paMeasure) (s₁ := {ω : PASample |
        c₂ * expectedVertexSum f A / Real.log (t : ℝ) ≤
          (multigraphCliqueNum (paGraph f t ω) : ℝ)})
      (s₂ := {ω : PASample | c₁ * (t : ℝ) ^ ((1 - γ) * (1 - δ) / 2) ≤
          (multigraphCliqueNum (paGraph f t ω) : ℝ)})
      (fun ω hω ↦ hthr_le.trans hω)
    have hc₃_ge : 3 ≤ c₃ := le_max_left _ _
    have hdiv_c₃ : 3 / Real.log (t : ℝ) ≤ c₃ / Real.log (t : ℝ) :=
      div_le_div_of_nonneg_right hc₃_ge hlog_pos.le
    have hdiv_sum : (2 : ℝ) / Real.log (t : ℝ) + 1 / Real.log (t : ℝ) =
        3 / Real.log (t : ℝ) := by ring
    dsimp only [A] at hprob hmono hexp_le
    linarith

/-- **Theorem 6 (`triangles.tex:12-45`, `proof_thm_2_3.tex:8-12`, `\label{thm:triangles}`)**:
for `IsRVEdgeStep f γ` (`γ < 1`) and `δ > 0`, there exist `C, C', C'' > 0` depending on `f` and
`δ` such that for all `t ≥ 2`,
`1 - C'' / log t ≤ ℙ(C' t^{3(1-γ)(1-δ)/2} ≤ Δ(G_t(f)) ≤ C t^{3(1-γ)(1+δ)/2})`. -/
theorem exists_paMeasure_real_triangleNum_bounds {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ C' > 0, ∃ C'' > 0, ∀ t : ℕ, 2 ≤ t →
      1 - C'' / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
        C' * (t : ℝ) ^ (3 * (1 - γ) * (1 - δ) / 2) ≤
          (multigraphTriangleNum (paGraph f t ω) : ℝ) ∧
        (multigraphTriangleNum (paGraph f t ω) : ℝ) ≤
          C * (t : ℝ) ^ (3 * (1 - γ) * (1 + δ) / 2)} := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ' : δ' ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (half_pos hδ) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩
  have hδ'_le : δ' ≤ δ := (min_le_left _ _).trans (by linarith)
  obtain ⟨c₁, hc₁_pos, c₃, hc₃_pos, hcliq⟩ := exists_paMeasure_real_cliqueNum_ge hf hγ1 hδ'
  obtain ⟨C_e, hC_e_pos, t_edge, ht_edge3, hedge⟩ :=
    exists_paMeasure_real_simpleEdgeCount_gt_le hf hγ1 hδ
  have hexp_pos : 0 < (1 - γ) * (1 - δ') / 2 := by
    have : 0 < 1 - δ' := sub_pos.mpr hδ'.2
    positivity
  have hlim_cl : Tendsto (fun t : ℕ ↦ c₁ * (t : ℝ) ^ ((1 - γ) * (1 - δ') / 2)) atTop atTop :=
    ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₁_pos
  obtain ⟨t_cl, ht_cl⟩ := eventually_atTop.mp (hlim_cl.eventually_ge_atTop (3 : ℝ))
  let t₀ : ℕ := max 3 (max t_cl t_edge)
  let C : ℝ := C_e ^ ((3 : ℝ) / 2)
  let C' : ℝ := c₁ ^ 3 / 36
  let C'' : ℝ := max (c₃ + 1) (Real.log (t₀ : ℝ))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hC_e_pos _
  have hC'_pos : 0 < C' := by positivity
  have hC''_pos : 0 < C'' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C, hC_pos, C', hC'_pos, C'', hC''_pos, fun t ht2 ↦ ?_⟩
  rcases le_or_gt t t₀ with htt₀ | htt₀
  · exact one_sub_div_log_le_measureReal_of_le ht2 htt₀ (le_max_right _ _) _
  · have ht3 : 3 ≤ t := (le_max_left 3 _).trans htt₀.le
    have ht1 : 1 ≤ t := by omega
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
    have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    let E_cl : Set PASample := {ω |
      c₁ * (t : ℝ) ^ ((1 - γ) * (1 - δ') / 2) ≤ (multigraphCliqueNum (paGraph f t ω) : ℝ)}
    let E_ed : Set PASample := {ω |
      (simpleEdgeCount (paGraph f t ω) : ℝ) ≤ C_e * (t : ℝ) ^ ((1 - γ) * (1 + δ))}
    let E_tri : Set PASample := {ω |
      C' * (t : ℝ) ^ (3 * (1 - γ) * (1 - δ) / 2) ≤
        (multigraphTriangleNum (paGraph f t ω) : ℝ) ∧
      (multigraphTriangleNum (paGraph f t ω) : ℝ) ≤
        C * (t : ℝ) ^ (3 * (1 - γ) * (1 + δ) / 2)}
    have hm_cl : MeasurableSet E_cl := by
      change MeasurableSet (paGraph f t ⁻¹'
        {G : Graph ℕ ℕ | c₁ * (t : ℝ) ^ ((1 - γ) * (1 - δ') / 2) ≤ (multigraphCliqueNum G : ℝ)})
      exact (measurable_paGraph f t) trivial
    have hm_tri : MeasurableSet E_tri := by
      change MeasurableSet (paGraph f t ⁻¹' {G : Graph ℕ ℕ |
        C' * (t : ℝ) ^ (3 * (1 - γ) * (1 - δ) / 2) ≤ (multigraphTriangleNum G : ℝ) ∧
        (multigraphTriangleNum G : ℝ) ≤ C * (t : ℝ) ^ (3 * (1 - γ) * (1 + δ) / 2)})
      exact (measurable_paGraph f t) trivial
    have hsub_tri : E_cl ∩ E_ed ⊆ E_tri := by
      rintro ω ⟨hω_cl, hω_ed⟩
      simp only [E_cl, E_ed, E_tri, mem_ofPred_eq] at hω_cl hω_ed ⊢
      have hVfin := finite_vertexSet_paGraph f t ω
      have h3_le : (3 : ℝ) ≤ c₁ * (t : ℝ) ^ ((1 - γ) * (1 - δ') / 2) :=
        ht_cl t ((le_max_left t_cl t_edge).trans ((le_max_right 3 _).trans htt₀.le))
      have hk3 : 3 ≤ multigraphCliqueNum (paGraph f t ω) := by
        exact_mod_cast h3_le.trans hω_cl
      have hlow_pow : (c₁ * (t : ℝ) ^ ((1 - γ) * (1 - δ') / 2)) ^ 3 / 36 ≤
          ((multigraphCliqueNum (paGraph f t ω)).choose 3 : ℝ) :=
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hω_cl 3) (by norm_num)).trans
          (natCast_choose_three_ge hk3)
      have hpow_l : (c₁ * (t : ℝ) ^ ((1 - γ) * (1 - δ') / 2)) ^ 3 / 36 =
          C' * (t : ℝ) ^ (3 * (1 - γ) * (1 - δ') / 2) := by
        rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul ht_pos.le]
        dsimp only [C']; push_cast; ring_nf
      have hexp_l : 3 * (1 - γ) * (1 - δ) / 2 ≤ 3 * (1 - γ) * (1 - δ') / 2 := by
        have : 1 - δ ≤ 1 - δ' := by linarith
        nlinarith
      have hlow_rpow : C' * (t : ℝ) ^ (3 * (1 - γ) * (1 - δ) / 2) ≤
          C' * (t : ℝ) ^ (3 * (1 - γ) * (1 - δ') / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht_ge1 hexp_l) hC'_pos.le
      have htri_ge : ((multigraphCliqueNum (paGraph f t ω)).choose 3 : ℝ) ≤
          (multigraphTriangleNum (paGraph f t ω) : ℝ) := by
        exact_mod_cast choose_three_multigraphCliqueNum_le_multigraphTriangleNum hVfin
      have hup_pow : (simpleEdgeCount (paGraph f t ω) : ℝ) ^ ((3 : ℝ) / 2) ≤
          (C_e * (t : ℝ) ^ ((1 - γ) * (1 + δ))) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hω_ed (by norm_num)
      have hpow_u : (C_e * (t : ℝ) ^ ((1 - γ) * (1 + δ))) ^ ((3 : ℝ) / 2) =
          C * (t : ℝ) ^ (3 * (1 - γ) * (1 + δ) / 2) := by
        rw [Real.mul_rpow hC_e_pos.le (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le]
        dsimp only [C]; ring_nf
      refine ⟨hlow_rpow.trans ((hpow_l ▸ hlow_pow).trans htri_ge),
        (multigraphTriangleNum_le_simpleEdgeCount_rpow_three_halves hVfin).trans
          (hup_pow.trans_eq hpow_u)⟩
    have hEc_sub : E_triᶜ ⊆ E_clᶜ ∪ E_edᶜ := fun ω hω ↦ by
      by_cases h1 : ω ∈ E_cl
      · exact Or.inr fun h2 ↦ hω (hsub_tri ⟨h1, h2⟩)
      · exact Or.inl h1
    have hcl_c : paMeasure.real E_clᶜ ≤ c₃ / Real.log (t : ℝ) := by
      have hc := measureReal_compl (μ := paMeasure) hm_cl
      rw [probReal_univ] at hc
      linarith [hcliq t ht2]
    have hed_c : paMeasure.real E_edᶜ ≤ 1 / Real.log (t : ℝ) := by
      have heq : E_edᶜ = {ω : PASample |
          C_e * (t : ℝ) ^ ((1 - γ) * (1 + δ)) < (simpleEdgeCount (paGraph f t ω) : ℝ)} := by
        ext ω; simp [E_ed]
      rw [heq]
      exact hedge t ((le_max_right t_cl t_edge).trans ((le_max_right 3 _).trans htt₀.le))
    have htri_c : paMeasure.real E_triᶜ ≤ C'' / Real.log (t : ℝ) := by
      have hdiv : (c₃ + 1) / Real.log (t : ℝ) ≤ C'' / Real.log (t : ℝ) :=
        div_le_div_of_nonneg_right (le_max_left _ _) hlog_pos.le
      calc paMeasure.real E_triᶜ
          ≤ paMeasure.real (E_clᶜ ∪ E_edᶜ) := measureReal_mono hEc_sub
        _ ≤ paMeasure.real E_clᶜ + paMeasure.real E_edᶜ := measureReal_union_le _ _
        _ ≤ c₃ / Real.log (t : ℝ) + 1 / Real.log (t : ℝ) := add_le_add hcl_c hed_c
        _ = (c₃ + 1) / Real.log (t : ℝ) := by ring
        _ ≤ C'' / Real.log (t : ℝ) := hdiv
    have hc := measureReal_compl (μ := paMeasure) hm_tri
    rw [probReal_univ] at hc
    linarith

/-! ### 3. Adapted Attachment Chernoff Bound and Theorem 7 (`\label{thm:cherries}`) -/

private lemma measurableSet_sampleByDegree_paGraph_eq_paFiltration (f : ℝ → ℝ)
    {s₀ r s : ℕ} (hrs : r + 1 ≤ s) (hs₀s : s₀ ≤ s) {v : PASample → ℕ}
    (hv_meas : Measurable[paFiltration s₀] v) (hv_Icc : ∀ ω, v ω ∈ Finset.Icc 1 s₀) :
    MeasurableSet[paFiltration s]
      {ω : PASample | sampleByDegree (paGraph f r ω) r (attachW (r + 1) ω) = v ω} := by
  have heq : {ω : PASample | sampleByDegree (paGraph f r ω) r (attachW (r + 1) ω) = v ω} =
      ⋃ G ∈ (finite_range_paGraph f r).toFinset, ⋃ u ∈ Finset.Icc 1 s₀,
        ({ω | paGraph f r ω = G} ∩ {ω | v ω = u}) ∩
          {ω | sampleByDegree G r (attachW (r + 1) ω) = u} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finite.mem_toFinset, mem_range, mem_inter_iff]
    refine ⟨fun h ↦ ⟨paGraph f r ω, ⟨ω, rfl⟩, v ω, hv_Icc ω, ⟨rfl, rfl⟩, h⟩, ?_⟩
    rintro ⟨G, _, u, _, ⟨rfl, rfl⟩, hu⟩
    exact hu
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun G _ ↦ Finset.measurableSet_biUnion _ fun u _ ↦ ?_
  have hG : MeasurableSet[paFiltration s] {ω : PASample | paGraph f r ω = G} := by
    change MeasurableSet[paFiltration s] (paGraph f r ⁻¹' {G})
    exact paFiltration.mono (by omega : r ≤ s) _ (measurable_paGraph_paFiltration f r trivial)
  have hv : MeasurableSet[paFiltration s] {ω : PASample | v ω = u} :=
    paFiltration.mono hs₀s _ (hv_meas (measurableSet_singleton u))
  have hw : Measurable[paFiltration (r + 1)] (attachW (r + 1)) :=
    measurable_paFiltration_of_prefix_eq (measurable_attachW (r + 1)) fun _ _ h ↦
      congrFun (h (r + 1) le_rfl) 1
  have hsel : MeasurableSet[paFiltration s]
      {ω : PASample | sampleByDegree G r (attachW (r + 1) ω) = u} :=
    paFiltration.mono hrs _ (((measurable_sampleByDegree G r).comp hw) (measurableSet_singleton u))
  exact (hG.inter hv).inter hsel

private lemma paMeasure_real_inter_attachmentCount_le_exp {f : ℝ → ℝ} (hf : IsEdgeStepFun f)
    {s₀ t : ℕ} (hs₀ : 1 ≤ s₀) (hs₀t : s₀ ≤ t) {B : Set PASample}
    (hB : MeasurableSet[paFiltration s₀] B) {v : PASample → ℕ}
    (hv_meas : Measurable[paFiltration s₀] v) (hv_Icc : ∀ ω, v ω ∈ Finset.Icc 1 s₀)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hq_le : ∀ s ∈ Finset.Ico s₀ t, ∀ ω ∈ B,
      q ≤ f (((s + 1 : ℕ) : ℝ)) * (((paGraph f s ω).degree (v ω) : ℝ) / (2 * (s : ℝ)))) :
    paMeasure.real (B ∩ {ω : PASample |
      (∑ s ∈ Finset.Ico s₀ t,
        if coinU (s + 1) ω ≤ f (((s + 1 : ℕ) : ℝ)) ∧
          sampleByDegree (paGraph f s ω) s (attachW (s + 1) ω) = v ω then (1 : ℝ) else 0) ≤
        (1 / 2 : ℝ) * ((t - s₀ : ℕ) : ℝ) * q}) ≤
      Real.exp (-(1 / 8 : ℝ) * ((t - s₀ : ℕ) : ℝ) * q) := by
  classical
  let ind (s : ℕ) (ω : PASample) : ℝ :=
    if coinU (s + 1) ω ≤ f (((s + 1 : ℕ) : ℝ)) ∧
      sampleByDegree (paGraph f s ω) s (attachW (s + 1) ω) = v ω then 1 else 0
  let Y (k : ℕ) (ω : PASample) : ℝ := ∑ s ∈ Finset.Ico s₀ (s₀ + k), ind s ω
  have hind_nn : ∀ s ω, 0 ≤ ind s ω := fun s ω ↦ by dsimp only [ind]; split_ifs <;> norm_num
  have hY_nn : ∀ k ω, 0 ≤ Y k ω := fun k ω ↦ Finset.sum_nonneg fun s _ ↦ hind_nn s ω
  have hY_meas_filt : ∀ k, Measurable[paFiltration (s₀ + k)] (Y k) := fun k ↦ by
    let : MeasurableSpace PASample := paFiltration (s₀ + k)
    refine Finset.measurable_sum _ fun r hr ↦ ?_
    obtain ⟨hs₀r, hrs⟩ := Finset.mem_Ico.mp hr
    have hcoin_m : Measurable[paFiltration (s₀ + k)] (coinU (r + 1)) :=
      (measurable_paFiltration_of_prefix_eq (measurable_coinU (r + 1)) fun _ _ h ↦
        congrFun (h (r + 1) le_rfl) 0).mono (paFiltration.mono hrs) le_rfl
    have h1 : MeasurableSet[paFiltration (s₀ + k)]
        {ω : PASample | coinU (r + 1) ω ≤ f (((r + 1 : ℕ) : ℝ))} :=
      hcoin_m measurableSet_Iic
    have h2 : MeasurableSet[paFiltration (s₀ + k)]
        {ω : PASample | sampleByDegree (paGraph f r ω) r (attachW (r + 1) ω) = v ω} :=
      measurableSet_sampleByDegree_paGraph_eq_paFiltration f hrs (Nat.le_add_right s₀ k) hv_meas
        hv_Icc
    exact Measurable.ite (h1.inter h2) measurable_const measurable_const
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ (hY_meas_filt k).mono (paFiltration.le _) le_rfl
  let c_step : ℝ := 1 - q + q * Real.exp (-1)
  have hc_step_nn : 0 ≤ c_step := by
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
    have hqe : 0 ≤ q * Real.exp (-1) := mul_nonneg hq.1 (Real.exp_pos _).le
    dsimp only [c_step]; linarith
  have hmgf_ind : ∀ k : ℕ, s₀ + k ≤ t →
      ∫ ω in B, Real.exp (-(Y k ω)) ∂paMeasure ≤ c_step ^ k * paMeasure.real B := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Y, add_zero, Finset.Ico_self, Finset.sum_empty, neg_zero, Real.exp_zero,
        pow_zero, one_mul, setIntegral_const, smul_eq_mul, mul_one, le_refl]
    | succ k ih =>
      intro hk_le
      set s : ℕ := s₀ + k
      have hs_ge1 : 1 ≤ s := hs₀.trans (Nat.le_add_right s₀ k)
      have hs_mem : s ∈ Finset.Ico s₀ t := Finset.mem_Ico.mpr ⟨Nat.le_add_right s₀ k, hk_le⟩
      have hBs : MeasurableSet[paFiltration s] B :=
        paFiltration.mono (Nat.le_add_right s₀ k) _ hB
      have hB_top : MeasurableSet B := paFiltration.le s _ hBs
      let factor (ω : PASample) (x : StepSample) : ℝ :=
        if x 0 ≤ f (((s + 1 : ℕ) : ℝ)) ∧ sampleByDegree (paGraph f s ω) s (x 1) = v ω
        then Real.exp (-1) else 1
      let g (ω : PASample) (x : StepSample) : ℝ := Real.exp (-(Y k ω)) * factor ω x
      have hstep_eq : ∀ ω : PASample, Real.exp (-(Y (k + 1) ω)) = g ω (ω (s + 1)) := fun ω ↦ by
        have hYsucc : Y (k + 1) ω = Y k ω + ind s ω := by
          dsimp only [Y]
          rw [show s₀ + (k + 1) = s + 1 by omega, Finset.sum_Ico_succ_top (Nat.le_add_right s₀ k)]
        rw [hYsucc, neg_add, Real.exp_add]
        dsimp only [g, factor, ind]
        rw [coinU_def, attachW_def]
        by_cases hcond : ω (s + 1) 0 ≤ f (((s + 1 : ℕ) : ℝ)) ∧
            sampleByDegree (paGraph f s ω) s (ω (s + 1) 1) = v ω
        · have h1 := hcond.1
          have h2 := hcond.2
          simp only [h1, h2, and_self, ite_true]
        · simp only [hcond, ite_false, neg_zero, Real.exp_zero, mul_one]
      let E_step : Set (PASample × StepSample) :=
        (univ ×ˢ {x : StepSample | x 0 ≤ f (((s + 1 : ℕ) : ℝ))}) ∩
        (⋃ G ∈ (finite_range_paGraph f s).toFinset, ⋃ u ∈ Finset.Icc 1 s₀,
          ({ω : PASample | paGraph f s ω = G} ∩ {ω : PASample | v ω = u}) ×ˢ
            {x : StepSample | sampleByDegree G s (x 1) = u})
      have hm_Estep : @MeasurableSet (PASample × StepSample)
          ((paFiltration s).prod inferInstance) E_step := by
        let _ : MeasurableSpace PASample := paFiltration s
        have hpart1 : MeasurableSet (univ ×ˢ {x : StepSample | x 0 ≤ f (((s + 1 : ℕ) : ℝ))}) :=
          (MeasurableSet.univ : MeasurableSet[paFiltration s] univ).prod
            ((measurable_pi_apply 0) measurableSet_Iic)
        have hpart2 : MeasurableSet
            (⋃ G ∈ (finite_range_paGraph f s).toFinset, ⋃ u ∈ Finset.Icc 1 s₀,
              ({ω : PASample | paGraph f s ω = G} ∩ {ω : PASample | v ω = u}) ×ˢ
                {x : StepSample | sampleByDegree G s (x 1) = u}) :=
          Finset.measurableSet_biUnion _ fun G _ ↦ Finset.measurableSet_biUnion _ fun u _ ↦ by
            have hG : MeasurableSet[paFiltration s] {ω : PASample | paGraph f s ω = G} := by
              change MeasurableSet[paFiltration s] (paGraph f s ⁻¹' {G})
              exact measurable_paGraph_paFiltration f s trivial
            have hv : MeasurableSet[paFiltration s] {ω : PASample | v ω = u} :=
              paFiltration.mono (Nat.le_add_right s₀ k) _ (hv_meas (measurableSet_singleton u))
            have hx : MeasurableSet {x : StepSample | sampleByDegree G s (x 1) = u} :=
              ((measurable_sampleByDegree G s).comp (measurable_pi_apply 1))
                (measurableSet_singleton u)
            exact (hG.inter hv).prod hx
        exact hpart1.inter hpart2
      have hE_iff : ∀ ω x, (x 0 ≤ f (((s + 1 : ℕ) : ℝ)) ∧
          sampleByDegree (paGraph f s ω) s (x 1) = v ω) ↔ (ω, x) ∈ E_step := fun ω x ↦ by
        simp only [E_step, mem_inter_iff, mem_prod, mem_univ, true_and, mem_ofPred_eq, mem_iUnion,
          Finite.mem_toFinset, mem_range]
        refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, paGraph f s ω, ⟨ω, rfl⟩, v ω, hv_Icc ω, ⟨rfl, rfl⟩, h1⟩, ?_⟩
        rintro ⟨h0, G, _, u, _, ⟨rfl, rfl⟩, h1⟩
        exact ⟨h0, h1⟩
      have hg_meas : @Measurable (PASample × StepSample) ℝ
          ((paFiltration s).prod inferInstance) _ (Function.uncurry g) := by
        let _ : MeasurableSpace PASample := paFiltration s
        have hYk' : Measurable (fun p : PASample × StepSample ↦ Real.exp (-(Y k p.1))) :=
          (Real.continuous_exp.measurable.comp (hY_meas_filt k).neg).comp measurable_fst
        have hfac' : Measurable (fun p : PASample × StepSample ↦
            if p ∈ E_step then Real.exp (-1) else 1) :=
          Measurable.ite hm_Estep measurable_const measurable_const
        have hfac_eq : ∀ p : PASample × StepSample, factor p.1 p.2 =
            if p ∈ E_step then Real.exp (-1) else 1 := fun ⟨ω, x⟩ ↦ by
          dsimp only [factor]
          by_cases hc : (ω, x) ∈ E_step
          · have h' := (hE_iff ω x).mpr hc
            rw [ite_eq_left h', ite_eq_left hc]
          · have h' : ¬ (x 0 ≤ f (((s + 1 : ℕ) : ℝ)) ∧
                sampleByDegree (paGraph f s ω) s (x 1) = v ω) := fun h ↦ hc ((hE_iff ω x).mp h)
            rw [ite_eq_right h', ite_eq_right hc]
        change Measurable (fun p : PASample × StepSample ↦ Real.exp (-(Y k p.1)) * factor p.1 p.2)
        simp_rw [hfac_eq]
        exact hYk'.mul hfac'
      have hg_bdd : ∀ ω x, ‖g ω x‖ ≤ 1 := fun ω x ↦ by
        have h1 : 0 < Real.exp (-(Y k ω)) := Real.exp_pos _
        have h2 : Real.exp (-(Y k ω)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hY_nn k ω))
        have h3 : 0 ≤ factor ω x ∧ factor ω x ≤ 1 := by
          dsimp only [factor]; split_ifs
          · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by norm_num)⟩
          · exact ⟨zero_le_one, le_rfl⟩
        rw [Real.norm_of_nonneg (mul_nonneg h1.le h3.1)]
        exact (mul_le_of_le_one_left h3.1 h2).trans h3.2
      have hYk1_int : Integrable (fun ω ↦ Real.exp (-(Y (k + 1) ω))) paMeasure :=
        Integrable.of_bound
          (Real.continuous_exp.measurable.comp (hY_meas (k + 1)).neg).aestronglyMeasurable
          1 (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            exact neg_nonpos.mpr (hY_nn (k + 1) ω))
      have hYk_int : Integrable (fun ω ↦ Real.exp (-(Y k ω))) paMeasure :=
        Integrable.of_bound
          (Real.continuous_exp.measurable.comp (hY_meas k).neg).aestronglyMeasurable
          1 (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            exact neg_nonpos.mpr (hY_nn k ω))
      have hcond := condExp_paFiltration_step_succ s hg_meas 1 hg_bdd
      have hset_eq : ∫ ω in B, Real.exp (-(Y (k + 1) ω)) ∂paMeasure =
          ∫ ω in B, (∫ x, g ω x ∂stepMeasure) ∂paMeasure := by
        simp_rw [hstep_eq]
        have hg_int' : Integrable (fun ω ↦ g ω (ω (s + 1))) paMeasure := by
          simpa [← hstep_eq] using hYk1_int
        rw [← setIntegral_condExp (paFiltration.le s) hg_int' hBs]
        refine setIntegral_congr_ae hB_top ?_
        filter_upwards [hcond] with ω hω _
        exact hω
      have hpt_step : ∀ ω ∈ B,
          ∫ x, g ω x ∂stepMeasure ≤ c_step * Real.exp (-(Y k ω)) := fun ω hωB ↦ by
        let B_x : Set StepSample := univ.pi ![Iic (f (((s + 1 : ℕ) : ℝ))),
          {r : ℝ | sampleByDegree (paGraph f s ω) s r = v ω}, univ]
        have hm_Bx : MeasurableSet B_x := MeasurableSet.univ_pi fun
          | 0 => measurableSet_Iic
          | 1 => (measurable_sampleByDegree (paGraph f s ω) s) (measurableSet_singleton _)
          | 2 => .univ
        have hfac_eq : ∀ x, factor ω x =
            1 - (1 - Real.exp (-1)) * B_x.indicator (1 : StepSample → ℝ) x := fun x ↦ by
          have hx_iff : x ∈ B_x ↔ x 0 ≤ f (((s + 1 : ℕ) : ℝ)) ∧
              sampleByDegree (paGraph f s ω) s (x 1) = v ω := by
            rw [mem_univ_pi]
            exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i; exacts [h0, h1, trivial]⟩
          dsimp only [factor]
          by_cases hx : x ∈ B_x
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hx_iff.mp hx) h, Set.indicator_of_mem hx,
              Pi.one_apply]
            ring
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hx_iff.mpr h) hx, Set.indicator_of_notMem hx]
            ring
        have hint_ind : Integrable (B_x.indicator (1 : StepSample → ℝ)) stepMeasure :=
          (integrable_const (1 : ℝ)).indicator hm_Bx
        have hint_fac : ∫ x, factor ω x ∂stepMeasure =
            1 - (1 - Real.exp (-1)) * stepMeasure.real B_x := by
          simp_rw [hfac_eq]
          rw [integral_sub (integrable_const 1) (hint_ind.const_mul (1 - Real.exp (-1))),
            integral_const, probReal_univ, one_smul, integral_const_mul,
            integral_indicator_one hm_Bx]
        have hcum : cumDegree (paGraph f s ω) (s + 1) = 2 * s := by
          simpa [max_eq_right hs_ge1] using cumDegree_paGraph f s ω
        have hD : 0 < cumDegree (paGraph f s ω) (s + 1) := by omega
        have hv_Icc_s : v ω ∈ Finset.Icc 1 s :=
          Finset.Icc_subset_Icc_right (Nat.le_add_right s₀ k) (hv_Icc ω)
        have hf_mem : f (((s + 1 : ℕ) : ℝ)) ∈ Icc (0 : ℝ) 1 := hf _ (by positivity)
        have hB_x_real : stepMeasure.real B_x =
            f (((s + 1 : ℕ) : ℝ)) * (((paGraph f s ω).degree (v ω) : ℝ) / (2 * (s : ℝ))) := by
          have hμ : stepMeasure B_x = unitUniform (Iic (f (((s + 1 : ℕ) : ℝ)))) *
              unitUniform {r : ℝ | sampleByDegree (paGraph f s ω) s r = v ω} *
              unitUniform univ := by
            rw [stepMeasure_def, Measure.pi_pi, Fin.prod_univ_three]
            simp
          rw [measureReal_def, hμ, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ← measureReal_def, ← measureReal_def, ← measureReal_def,
            unitUniform_real_Iic hf_mem, unitUniform_real_sampleByDegree_eq hD hv_Icc_s,
            probReal_univ, mul_one, hcum]
          push_cast; rfl
        have h1e_nn : 0 ≤ 1 - Real.exp (-1) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
        have hqω := hq_le s hs_mem ω hωB
        have hfac_le : ∫ x, factor ω x ∂stepMeasure ≤ c_step := by
          rw [hint_fac, hB_x_real]
          have hmul := mul_le_mul_of_nonneg_left hqω h1e_nn
          dsimp only [c_step]
          linarith
        calc ∫ x, g ω x ∂stepMeasure
            = Real.exp (-(Y k ω)) * ∫ x, factor ω x ∂stepMeasure := by
              dsimp only [g]; rw [integral_const_mul]
          _ ≤ Real.exp (-(Y k ω)) * c_step :=
              mul_le_mul_of_nonneg_left hfac_le (Real.exp_pos _).le
          _ = c_step * Real.exp (-(Y k ω)) := mul_comm _ _
      have hint_step : IntegrableOn (fun ω ↦ ∫ x, g ω x ∂stepMeasure) B paMeasure := by
        have hcond_int : Integrable (fun ω ↦ ∫ x, g ω x ∂stepMeasure) paMeasure := by
          have h1 : Integrable (paMeasure[fun ω ↦ g ω (ω (s + 1)) | paFiltration s]) paMeasure :=
            integrable_condExp
          exact h1.congr hcond
        exact hcond_int.integrableOn
      calc ∫ ω in B, Real.exp (-(Y (k + 1) ω)) ∂paMeasure
          = ∫ ω in B, (∫ x, g ω x ∂stepMeasure) ∂paMeasure := hset_eq
        _ ≤ ∫ ω in B, c_step * Real.exp (-(Y k ω)) ∂paMeasure :=
            setIntegral_mono_on hint_step (hYk_int.const_mul c_step).integrableOn hB_top hpt_step
        _ = c_step * ∫ ω in B, Real.exp (-(Y k ω)) ∂paMeasure := integral_const_mul _ _
        _ ≤ c_step * (c_step ^ k * paMeasure.real B) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) hc_step_nn
        _ = c_step ^ (k + 1) * paMeasure.real B := by rw [pow_succ', mul_assoc]
  have hfinal := hmgf_ind (t - s₀) (by rw [Nat.add_sub_of_le hs₀t])
  have hc_step_exp : c_step ^ (t - s₀) ≤
      Real.exp (-((t - s₀ : ℕ) : ℝ) * q * (1 - Real.exp (-1))) := by
    have hexp1 : c_step ≤ Real.exp (-q * (1 - Real.exp (-1))) := by
      have : c_step = -q * (1 - Real.exp (-1)) + 1 := by dsimp only [c_step]; ring
      rw [this]
      exact Real.add_one_le_exp _
    exact (pow_le_pow_left₀ hc_step_nn hexp1 (t - s₀)).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  let m : ℝ := ((t - s₀ : ℕ) : ℝ) * q
  have hB_int_le : ∫ ω in B, Real.exp (-(Y (t - s₀) ω)) ∂paMeasure ≤
      Real.exp (-m * (1 - Real.exp (-1))) := by
    have h1 := hfinal.trans
      ((mul_le_of_le_one_right (pow_nonneg hc_step_nn _) measureReal_le_one).trans hc_step_exp)
    rwa [show -((t - s₀ : ℕ) : ℝ) * q * (1 - Real.exp (-1)) =
      -m * (1 - Real.exp (-1)) by dsimp only [m]; ring] at h1
  let E_bad : Set PASample := B ∩ {ω : PASample | Y (t - s₀) ω ≤ (1 / 2 : ℝ) * m}
  have hY_full_meas : Measurable (Y (t - s₀)) := hY_meas (t - s₀)
  have hExp_full_int : Integrable (fun ω ↦ Real.exp (-(Y (t - s₀) ω))) paMeasure :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_neg.comp hY_full_meas)).aestronglyMeasurable
      1 (.of_forall fun ω ↦ by
        change ‖Real.exp (-(Y (t - s₀) ω))‖ ≤ 1
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (hY_nn (t - s₀) ω))
  have hE_bad_meas : MeasurableSet E_bad :=
    (paFiltration.le s₀ _ hB).inter (hY_full_meas measurableSet_Iic)
  have hE_bad_int : Real.exp (-(1 / 2 : ℝ) * m) * paMeasure.real E_bad ≤
      ∫ ω in E_bad, Real.exp (-(Y (t - s₀) ω)) ∂paMeasure := by
    have hconst : Real.exp (-(1 / 2 : ℝ) * m) * paMeasure.real E_bad =
        ∫ _ in E_bad, Real.exp (-(1 / 2 : ℝ) * m) ∂paMeasure := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    refine setIntegral_mono_on (integrable_const _).integrableOn hExp_full_int.integrableOn
      hE_bad_meas fun ω hω ↦ ?_
    have hY_le : Y (t - s₀) ω ≤ (1 / 2 : ℝ) * m := hω.2
    exact Real.exp_le_exp.mpr (by linarith)
  have hset_mono : ∫ ω in E_bad, Real.exp (-(Y (t - s₀) ω)) ∂paMeasure ≤
      ∫ ω in B, Real.exp (-(Y (t - s₀) ω)) ∂paMeasure :=
    setIntegral_mono_set hExp_full_int.integrableOn
      (.of_forall fun ω ↦ (Real.exp_pos _).le) (Eventually.of_forall inter_subset_left)
  have hprod_le : Real.exp (-(1 / 2 : ℝ) * m) * paMeasure.real E_bad ≤
      Real.exp (-m * (1 - Real.exp (-1))) :=
    hE_bad_int.trans (hset_mono.trans hB_int_le)
  have hdiv := mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos ((1 / 2 : ℝ) * m)).le
  rw [← mul_assoc, ← Real.exp_add, show (1 / 2 : ℝ) * m + -(1 / 2 : ℝ) * m = 0 by ring,
    Real.exp_zero, one_mul, ← Real.exp_add] at hdiv
  have hrate : (1 / 2 : ℝ) * m + -m * (1 - Real.exp (-1)) ≤ -(1 / 8 : ℝ) * m := by
    have hm_nn : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) hq.1
    have hexp_lt : Real.exp (-1) < 0.3678794412 := Real.exp_neg_one_lt_d9
    nlinarith
  have hmain : paMeasure.real E_bad ≤ Real.exp (-(1 / 8 : ℝ) * m) :=
    hdiv.trans (Real.exp_le_exp.mpr hrate)
  simpa only [E_bad, Y, m, ind, Nat.add_sub_of_le hs₀t, mul_assoc] using hmain

private lemma exists_paMeasure_real_cherryNum_ge {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C' > 0, ∃ t₀ : ℕ, 3 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      paMeasure.real {ω : PASample | (multigraphCherryNum (paGraph f t ω) : ℝ) <
        C' * (t : ℝ) ^ (2 * (1 - γ) * (1 - δ))} ≤ 1 / Real.log (t : ℝ) := by
  classical
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ_le : 1 - γ ≤ 1 := by linarith [hf.index_nonneg]
  let δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ'0 : 0 < δ' := lt_min (half_pos hδ) (by norm_num)
  have hδ'half : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'_le : δ' ≤ δ := (min_le_left _ _).trans (by linarith)
  obtain ⟨C_f, hCf_pos, hdeg_low⟩ := degree_lower_bound hf.1.1
  let ε₁ : ℝ := (1 - γ) * δ' / 8
  let ε₂ : ℝ := (1 - γ) * δ' / 4
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  have h1ε₁ : 0 < 1 - 2 * ε₁ := by
    have : 2 * ε₁ ≤ 1 / 8 := by dsimp only [ε₁]; nlinarith
    linarith
  obtain ⟨c_φ, hc_φ_pos, hphi_low⟩ := hf.1.1.exists_rpow_le_paPhi hf.1.2.2 hε₁
  have hc_pos : ∀ x > 0, 0 < clampedEdgeStep f x := fun x hx ↦ by
    rw [clampedEdgeStep_of_pos f hx]; exact hf.2.1 x hx
  obtain ⟨ℓ, hℓ, hℓ_meas, _, hℓ_eq⟩ :=
    exists_pos_slowlyVarying_mul_rpow hf.isRegularlyVarying_clampedEdgeStep hc_pos
  have hℓ_m : Measurable ℓ := hℓ_meas hf.1.measurable_clampedEdgeStep
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((hℓ.tendsto_rpow_mul_atTop hℓ_m hε₂).eventually_ge_atTop (1 : ℝ))
  have hf_low : ∀ x : ℝ, max 1 X₀ ≤ x → x ^ (-γ - ε₂) ≤ f x := fun x hx ↦ by
    have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_left 1 X₀).trans hx)
    have h1 := hX₀ x ((le_max_right 1 X₀).trans hx)
    have h2 : x ^ (-ε₂) ≤ ℓ x := by
      have hm := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx_pos.le (-ε₂))
      rwa [mul_one, ← mul_assoc, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero,
        one_mul] at hm
    calc x ^ (-γ - ε₂) = x ^ (-ε₂) * x ^ (-γ) := by rw [← Real.rpow_add hx_pos]; ring_nf
      _ ≤ ℓ x * x ^ (-γ) := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le (-γ))
      _ = clampedEdgeStep f x := (hℓ_eq x hx_pos).symm
      _ = f x := clampedEdgeStep_of_pos f hx_pos
  let c_ratio : ℝ := c_φ / ((10 / C_f + 1) * (1 / ε₁))
  have hc_ratio : 0 < c_ratio := by positivity
  let c_q : ℝ := c_ratio * (1 / 3 : ℝ) ^ (1 - 2 * ε₁) / 2
  have hc_q : 0 < c_q := by positivity
  let α_q : ℝ := γ + 2 * ε₁ + ε₂
  have hα_q : 0 < α_q := by
    have := hf.index_nonneg
    dsimp only [α_q]; positivity
  let β_Y : ℝ := 1 - γ - 2 * ε₁ - ε₂
  have hβ_Y : 0 < β_Y := by
    have : 2 * ε₁ + ε₂ = (1 - γ) * δ' / 2 := by dsimp only [ε₁, ε₂]; ring
    have : 0 < (1 - γ) * (1 - δ' / 2) := mul_pos h1γ (by linarith)
    dsimp only [β_Y]; linarith
  let C' : ℝ := c_q ^ 2 / 64
  have hC'_pos : 0 < C' := by positivity
  have hlim_q : Tendsto (fun t : ℕ ↦ c_q * (t : ℝ) ^ (-α_q)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hα_q).comp tendsto_natCast_atTop_atTop).const_mul c_q
  have hlim_Y : Tendsto (fun t : ℕ ↦ (1 / 4 : ℝ) * c_q * (t : ℝ) ^ β_Y) atTop atTop :=
    ((tendsto_rpow_atTop hβ_Y).comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  have hlim_deg : Tendsto (fun t : ℕ ↦ (3 : ℝ) ^ 10 * Real.log (t : ℝ) * (t : ℝ) ^ (-10 : ℝ))
      atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_log_mul_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10)).const_mul
      ((3 : ℝ) ^ 10)
  have hlim_exp : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) *
      Real.exp (-(1 / 16 : ℝ) * c_q * (t : ℝ) ^ β_Y)) atTop (𝓝 0) := by
    simpa [mul_assoc] using
      tendsto_log_mul_exp_neg_rpow_atTop hβ_Y (by positivity : 0 < (1 / 16) * c_q)
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (max 6 ⌈max 1 X₀⌉₊)).and <|
    (hlim_q.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and <|
    (hlim_Y.eventually_ge_atTop (2 : ℝ)).and <|
    (hlim_deg.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and <|
    (hlim_exp.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨C', hC'_pos, max 6 t₁, by omega, fun t ht ↦ ?_⟩
  obtain ⟨ht_X₀, hq_half, hY_ge2, hdeg_half, hexp_half⟩ := ht₁ t ((le_max_right 6 t₁).trans ht)
  have ht6 : 6 ≤ t := (le_max_left 6 t₁).trans ht
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hlog_t_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  let s₀ : ℕ := t / 2
  have hs₀3 : 3 ≤ s₀ := by dsimp only [s₀]; omega
  have hs₀1 : 1 ≤ s₀ := by omega
  have hs₀_le_t : s₀ ≤ t := Nat.div_le_self t 2
  have hs₀_pos : (0 : ℝ) < s₀ := by exact_mod_cast hs₀1
  have hs₀_ge_t3 : (t : ℝ) / 3 ≤ (s₀ : ℝ) := by
    have : (t : ℝ) ≤ 3 * (s₀ : ℝ) := by exact_mod_cast (by omega : t ≤ 3 * (t / 2))
    linarith
  have hdiff_ge_t2 : (t : ℝ) / 2 ≤ ((t - s₀ : ℕ) : ℝ) := by
    have : (t : ℝ) ≤ 2 * ((t - s₀ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : t ≤ 2 * (t - t / 2))
    linarith
  have hlog_s₀_gt1 : 1 < Real.log (s₀ : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hs₀_pos]
    linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ s₀ by exact_mod_cast hs₀3]
  have hlog_s₀_pos : 0 < Real.log (s₀ : ℝ) := zero_lt_one.trans hlog_s₀_gt1
  let N : ℕ := ⌈(10 / C_f) * Real.log (s₀ : ℝ)⌉₊
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  let p_cut : ℝ := paPhi f s₀ / paPhi f N
  have hp_cut_pos : 0 < p_cut := div_pos (hf.1.1.paPhi_pos s₀) (hf.1.1.paPhi_pos N)
  let B_good : Set PASample := {ω : PASample |
    ∃ i ∈ Finset.Icc 1 N, p_cut ≤ (vertexDegree f s₀ i ω : ℝ)}
  have hm_Bgood : MeasurableSet[paFiltration s₀] B_good := by
    rw [show B_good = ⋃ i ∈ Finset.Icc 1 N,
        {ω : PASample | p_cut ≤ (vertexDegree f s₀ i ω : ℝ)} by ext; simp [B_good]]
    refine Finset.measurableSet_biUnion _ fun i _ ↦ ?_
    have hm : Measurable[paFiltration s₀] fun ω ↦ (vertexDegree f s₀ i ω : ℝ) :=
      measurable_from_top.comp (measurable_vertexDegree_paFiltration f s₀ i)
    exact hm measurableSet_Ici
  let S_star (ω : PASample) : Finset ℕ :=
    (Finset.Icc 1 N).filter fun i ↦ p_cut ≤ (vertexDegree f s₀ i ω : ℝ)
  let i_star (ω : PASample) : ℕ := if h : (S_star ω).Nonempty then (S_star ω).min' h else 1
  have hi_star_mem : ∀ ω, i_star ω ∈ Finset.Icc 1 N := fun ω ↦ by
    dsimp only [i_star]; split_ifs with h
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
    · exact Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
  have hi_star_deg : ∀ ω ∈ B_good, p_cut ≤ (vertexDegree f s₀ (i_star ω) ω : ℝ) := fun ω hω ↦ by
    have hne : (S_star ω).Nonempty := by
      obtain ⟨i, hi, hid⟩ := hω
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hid⟩⟩
    dsimp only [i_star]
    rw [dite_eq_left hne]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hm_istar : Measurable[paFiltration s₀] i_star := by
    let A_deg (i : ℕ) : Set PASample := {ω : PASample | p_cut ≤ (vertexDegree f s₀ i ω : ℝ)}
    have hm_A : ∀ i, MeasurableSet[paFiltration s₀] (A_deg i) := fun i ↦ by
      have hm : Measurable[paFiltration s₀] fun ω ↦ (vertexDegree f s₀ i ω : ℝ) :=
        measurable_from_top.comp (measurable_vertexDegree_paFiltration f s₀ i)
      exact hm measurableSet_Ici
    have hm_sing : ∀ k : ℕ, MeasurableSet[paFiltration s₀] (i_star ⁻¹' {k}) := fun k ↦ by
      by_cases hk : k ∈ Finset.Icc 1 N
      · by_cases hk1 : k = 1
        · subst hk1
          have heq : i_star ⁻¹' {1} = A_deg 1 ∪ ⋂ j ∈ Finset.Icc 1 N, (A_deg j)ᶜ := by
            ext ω; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_compl_iff,
              A_deg, mem_ofPred_eq, i_star, S_star]
            split_ifs with hne
            · constructor
              · intro h1; left; rw [← h1]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
              · intro hor; rcases hor with h1 | hall
                · exact le_antisymm (Finset.min'_le _ 1 (Finset.mem_filter.mpr ⟨hk, h1⟩))
                    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1).1
                · obtain ⟨j, hj⟩ := hne
                  exact absurd (Finset.mem_filter.mp hj).2 (hall j (Finset.mem_filter.mp hj).1)
            · refine ⟨fun _ ↦ Or.inr fun j hj hmem ↦ hne ⟨j, Finset.mem_filter.mpr ⟨hj, hmem⟩⟩,
                fun _ ↦ rfl⟩
          rw [heq]
          exact (hm_A 1).union (Finset.measurableSet_biInter _ fun j _ ↦ (hm_A j).compl)
        · have heq : i_star ⁻¹' {k} = A_deg k ∩ ⋂ j ∈ Finset.Ico 1 k, (A_deg j)ᶜ := by
            ext ω; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter,
              mem_compl_iff, A_deg, mem_ofPred_eq, i_star, S_star]
            split_ifs with hne
            · constructor
              · intro hEq
                refine ⟨hEq ▸ (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, fun j hj hmem ↦ ?_⟩
                have hmin_le := Finset.min'_le (S_star ω) j
                  (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                    ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le.trans
                      (Finset.mem_Icc.mp hk).2⟩, hmem⟩)
                have hjk := (Finset.mem_Ico.mp hj).2
                dsimp only [S_star] at hmin_le
                omega
              · intro ⟨hkmem, hlt⟩
                have hmin := Finset.min'_mem (S_star ω) hne
                have hle := Finset.min'_le (S_star ω) k (Finset.mem_filter.mpr ⟨hk, hkmem⟩)
                have hge : k ≤ (S_star ω).min' hne := by
                  by_contra hlt_k
                  exact hlt _ (Finset.mem_Ico.mpr
                    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hmin).1).1, not_le.mp hlt_k⟩)
                    (Finset.mem_filter.mp hmin).2
                exact le_antisymm hle hge
            · refine ⟨fun h ↦ absurd h.symm hk1, fun ⟨hkmem, _⟩ ↦
                absurd ⟨k, Finset.mem_filter.mpr ⟨hk, hkmem⟩⟩ hne⟩
          rw [heq]
          exact (hm_A k).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hm_A j).compl)
      · have heq : i_star ⁻¹' {k} = ∅ := Set.eq_empty_of_forall_notMem fun ω h ↦ by
          rw [mem_preimage, mem_singleton_iff] at h
          exact hk (h ▸ hi_star_mem ω)
        rw [heq]; exact @MeasurableSet.empty _ (paFiltration s₀)
    intro T _
    rw [show i_star ⁻¹' T = ⋃ k ∈ (Finset.Icc 1 N).filter (· ∈ T), i_star ⁻¹' {k} by
      ext ω; simp only [mem_preimage, mem_iUnion, Finset.mem_filter, mem_singleton_iff]
      exact ⟨fun hT ↦ ⟨i_star ω, ⟨hi_star_mem ω, hT⟩, rfl⟩, fun ⟨_, ⟨_, hT⟩, h⟩ ↦ h ▸ hT⟩]
    exact Finset.measurableSet_biUnion _ fun k _ ↦ hm_sing k
  let clamp (i : ℕ) (ω : PASample) : ℕ :=
    if 1 ≤ arrivalTimeNat f i ω ∧ arrivalTimeNat f i ω ≤ s₀ then arrivalTimeNat f i ω else 1
  have hm_clamp : ∀ i : ℕ, Measurable[paFiltration s₀] (clamp i) := fun i ↦ by
    have hm_sing : ∀ r : ℕ, MeasurableSet[paFiltration s₀] (clamp i ⁻¹' {r}) := fun r ↦ by
      by_cases hr : r ∈ Finset.Icc 1 s₀
      · have hrm := Finset.mem_Icc.mp hr
        by_cases hr1 : r = 1
        · subst hr1
          rw [show clamp i ⁻¹' {1} = {ω | arrivalTimeNat f i ω = 1} ∪
              {ω | 1 ≤ arrivalTimeNat f i ω ∧ arrivalTimeNat f i ω ≤ s₀}ᶜ by
            ext ω; simp only [mem_preimage, mem_singleton_iff, clamp, mem_union, mem_ofPred_eq,
              mem_compl_iff]
            by_cases h : 1 ≤ arrivalTimeNat f i ω ∧ arrivalTimeNat f i ω ≤ s₀ <;> simp [h]]
          exact (paFiltration.mono hs₀1 _ (measurableSet_arrivalTimeNat_eq f i le_rfl)).union
            (measurableSet_arrivalTimeNat_le f i s₀).compl
        · rw [show clamp i ⁻¹' {r} = {ω | arrivalTimeNat f i ω = r} by
            ext ω; simp only [mem_preimage, mem_singleton_iff, clamp, mem_ofPred_eq]
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · split_ifs at h with hc; exacts [h, absurd h.symm hr1]
            · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (h ▸ hrm) hc]; exact h]
          exact paFiltration.mono hrm.2 _ (measurableSet_arrivalTimeNat_eq f i hrm.1)
      · rw [show clamp i ⁻¹' {r} = ∅ by
          ext ω; simp only [mem_preimage, mem_singleton_iff, clamp, mem_empty_iff_false, iff_false]
          intro h; apply hr; rw [← h]; split_ifs with hc
          exacts [Finset.mem_Icc.mpr hc, Finset.mem_Icc.mpr ⟨le_rfl, hs₀1⟩]]
        exact @MeasurableSet.empty _ (paFiltration s₀)
    intro T _
    rw [show clamp i ⁻¹' T = ⋃ r ∈ (Finset.Icc 1 s₀).filter (· ∈ T), clamp i ⁻¹' {r} by
      ext ω; simp only [mem_preimage, mem_iUnion, Finset.mem_filter, mem_singleton_iff]
      refine ⟨fun hT ↦ ⟨clamp i ω, ⟨Finset.mem_Icc.mpr ?_, hT⟩, rfl⟩, fun ⟨_, ⟨_, hT⟩, h⟩ ↦ h ▸ hT⟩
      dsimp only [clamp]; split_ifs with hc; exacts [hc, ⟨le_rfl, hs₀1⟩]]
    exact Finset.measurableSet_biUnion _ fun r _ ↦ hm_sing r
  let v_star (ω : PASample) : ℕ := clamp (i_star ω) ω
  have hv_eq_sum : v_star = fun ω ↦ ∑ i ∈ Finset.Icc 1 N,
      if i_star ω = i then clamp i ω else 0 := funext fun ω ↦ by
    have heq := Finset.sum_ite_eq (Finset.Icc 1 N) (i_star ω) (fun i ↦ clamp i ω)
    rw [ite_eq_left (hi_star_mem ω)] at heq
    exact heq.symm
  have hm_vstar : Measurable[paFiltration s₀] v_star := by
    rw [hv_eq_sum]
    let : MeasurableSpace PASample := paFiltration s₀
    exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite
      (hm_istar (measurableSet_singleton i)) (hm_clamp i) measurable_const
  have hv_Icc : ∀ ω, v_star ω ∈ Finset.Icc 1 s₀ := fun ω ↦ by
    dsimp only [v_star, clamp]; split_ifs with hc
    exacts [Finset.mem_Icc.mpr hc, Finset.mem_Icc.mpr ⟨le_rfl, hs₀1⟩]
  have hv_on_B : ∀ ω ∈ B_good, v_star ω = arrivalTimeNat f (i_star ω) ω ∧
      1 ≤ i_star ω ∧ i_star ω ≤ vertexCount f s₀ ω ∧
      p_cut ≤ ((paGraph f s₀ ω).degree (v_star ω) : ℝ) := fun ω hω ↦ by
    have hd_pos : 0 < vertexDegree f s₀ (i_star ω) ω := by
      have : (0 : ℝ) < (vertexDegree f s₀ (i_star ω) ω : ℝ) :=
        hp_cut_pos.trans_le (hi_star_deg ω hω)
      exact_mod_cast this
    have hmem_vc : 1 ≤ i_star ω ∧ i_star ω ≤ vertexCount f s₀ ω := by
      by_contra hnot
      rw [vertexDegree_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hd_pos
      omega
    have hτ := (arrivalTimeNat_le_iff f hmem_vc.1 hs₀1 ω).mpr hmem_vc.2
    have hv_eq : v_star ω = arrivalTimeNat f (i_star ω) ω := by
      dsimp only [v_star, clamp]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
    have hdeg_eq : vertexDegree f s₀ (i_star ω) ω = (paGraph f s₀ ω).degree (v_star ω) := by
      rw [vertexDegree_def, ite_eq_left_iff.mpr fun h ↦ absurd hmem_vc h, hv_eq]
    exact ⟨hv_eq, hmem_vc.1, hmem_vc.2, hdeg_eq ▸ hi_star_deg ω hω⟩
  have hp_cut_ge : c_ratio * (s₀ : ℝ) ^ (1 - 2 * ε₁) ≤ p_cut := by
    have hphi_s₀ : c_φ * (s₀ : ℝ) ^ (1 - ε₁) ≤ paPhi f s₀ := hphi_low s₀ hs₀1
    have hN_le : (N : ℝ) ≤ (10 / C_f + 1) * Real.log (s₀ : ℝ) := by
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (10 / C_f) * Real.log (s₀ : ℝ))).le
      nlinarith
    have hlog_ε₁ : Real.log (s₀ : ℝ) ≤ (1 / ε₁) * (s₀ : ℝ) ^ ε₁ := by
      have h := Real.log_le_rpow_div hs₀_pos.le hε₁
      rwa [div_eq_mul_inv, mul_comm, ← one_div] at h
    have hphi_N : paPhi f N ≤ (10 / C_f + 1) * (1 / ε₁) * (s₀ : ℝ) ^ ε₁ :=
      (hf.1.1.paPhi_le_natCast hN1).trans <| hN_le.trans <|
        (mul_le_mul_of_nonneg_left hlog_ε₁ (by positivity)).trans_eq (by ring)
    have hfrac := div_le_div₀ (hf.1.1.paPhi_pos s₀).le hphi_s₀ (hf.1.1.paPhi_pos N) hphi_N
    have heq : c_φ * (s₀ : ℝ) ^ (1 - ε₁) / ((10 / C_f + 1) * (1 / ε₁) * (s₀ : ℝ) ^ ε₁) =
        c_ratio * (s₀ : ℝ) ^ (1 - 2 * ε₁) := by
      have hpow : (s₀ : ℝ) ^ (1 - 2 * ε₁) = (s₀ : ℝ) ^ (1 - ε₁) / (s₀ : ℝ) ^ ε₁ := by
        rw [← Real.rpow_sub hs₀_pos]; congr 1; ring
      rw [hpow, ← mul_div_mul_comm]
    exact heq.symm.le.trans hfrac
  let q : ℝ := c_q * (t : ℝ) ^ (-α_q)
  have hq_mem : q ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (hq_half).trans (by norm_num)⟩
  have hq_step : ∀ s ∈ Finset.Ico s₀ t, ∀ ω ∈ B_good,
      q ≤ f (((s + 1 : ℕ) : ℝ)) * (((paGraph f s ω).degree (v_star ω) : ℝ) / (2 * (s : ℝ))) :=
    fun s hs ω hω ↦ by
      obtain ⟨hs₀s, hst⟩ := Finset.mem_Ico.mp hs
      obtain ⟨hv_eq, hi1, hivc, hdeg_s₀⟩ := hv_on_B ω hω
      have hs1 : 1 ≤ s := hs₀1.trans hs₀s
      have hle_vc : i_star ω ≤ vertexCount f s ω := hivc.trans (vertexCount_mono f hs₀s ω)
      have hdeg_mono : (paGraph f s₀ ω).degree (v_star ω) ≤ (paGraph f s ω).degree (v_star ω) := by
        have hvd := vertexDegree_mono f hs₀s (i_star ω) ω
        rwa [vertexDegree_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi1, hivc⟩ h,
          vertexDegree_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi1, hle_vc⟩ h, ← hv_eq] at hvd
      have hdeg_s : c_ratio * (s₀ : ℝ) ^ (1 - 2 * ε₁) ≤ ((paGraph f s ω).degree (v_star ω) : ℝ) :=
        hp_cut_ge.trans (hdeg_s₀.trans (Nat.cast_le.mpr hdeg_mono))
      have hratio_s : c_ratio * (1 / 3 : ℝ) ^ (1 - 2 * ε₁) / 2 * (t : ℝ) ^ (-2 * ε₁) ≤
          ((paGraph f s ω).degree (v_star ω) : ℝ) / (2 * (s : ℝ)) := by
        have hpow_s₀ : (1 / 3 : ℝ) ^ (1 - 2 * ε₁) * (t : ℝ) ^ (1 - 2 * ε₁) ≤
            (s₀ : ℝ) ^ (1 - 2 * ε₁) := by
          rw [← Real.mul_rpow (by norm_num) ht_pos.le]
          exact Real.rpow_le_rpow (by positivity) (by linarith [hs₀_ge_t3]) h1ε₁.le
        have h2s : (2 * (s : ℝ)) ≤ 2 * (t : ℝ) := by
          have : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst.le
          linarith
        have hdiv := div_le_div₀ (by positivity)
          ((mul_le_mul_of_nonneg_left hpow_s₀ hc_ratio.le).trans hdeg_s)
          (by positivity : (0 : ℝ) < 2 * (s : ℝ)) h2s
        refine le_trans ?_ hdiv
        have hpow_div : (t : ℝ) ^ (-2 * ε₁) = (t : ℝ) ^ (1 - 2 * ε₁) / (t : ℝ) := by
          conv_rhs => rhs; rw [← Real.rpow_one (t : ℝ)]
          rw [← Real.rpow_sub ht_pos]
          congr 1; ring
        rw [hpow_div]
        ring_nf
        exact le_rfl
      have hf_s : (t : ℝ) ^ (-γ - ε₂) ≤ f (((s + 1 : ℕ) : ℝ)) := by
        have ht_X₀ : max 1 X₀ ≤ (t : ℝ) :=
          (Nat.le_ceil (max 1 X₀)).trans (Nat.cast_le.mpr ((le_max_right 6 _).trans ht_X₀))
        have hf_t := hf_low (t : ℝ) ht_X₀
        have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
        have hs1_le : ((s + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
        exact hf_t.trans (hf.1.2.1 (mem_Ioi.mpr hs1_pos) (mem_Ioi.mpr ht_pos) hs1_le)
      have hmul := mul_le_mul hf_s hratio_s (by positivity) (hf.1.1 _ (by positivity)).1
      have hq_eq : q = (t : ℝ) ^ (-γ - ε₂) * (c_ratio * (1 / 3 : ℝ) ^ (1 - 2 * ε₁) / 2 *
          (t : ℝ) ^ (-2 * ε₁)) := by
        dsimp only [q, c_q, α_q]
        rw [show (t : ℝ) ^ (-γ - ε₂) * (c_ratio * (1 / 3 : ℝ) ^ (1 - 2 * ε₁) / 2 *
            (t : ℝ) ^ (-2 * ε₁)) =
            (c_ratio * (1 / 3 : ℝ) ^ (1 - 2 * ε₁) / 2) *
              ((t : ℝ) ^ (-γ - ε₂) * (t : ℝ) ^ (-2 * ε₁)) by ring,
          ← Real.rpow_add ht_pos]
        congr 2; ring
      exact hq_eq.le.trans hmul
  let Y (ω : PASample) : ℕ := ((Finset.Ico s₀ t).filter fun s ↦
    coinU (s + 1) ω ≤ f (((s + 1 : ℕ) : ℝ)) ∧
    sampleByDegree (paGraph f s ω) s (attachW (s + 1) ω) = v_star ω).card
  have hY_cast : ∀ ω, (Y ω : ℝ) = ∑ s ∈ Finset.Ico s₀ t,
      if coinU (s + 1) ω ≤ f (((s + 1 : ℕ) : ℝ)) ∧
        sampleByDegree (paGraph f s ω) s (attachW (s + 1) ω) = v_star ω then (1 : ℝ) else 0 :=
    fun ω ↦ by
      dsimp only [Y]; rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> norm_num
  have hY_tail : paMeasure.real (B_good ∩ {ω : PASample |
      (Y ω : ℝ) ≤ (1 / 2 : ℝ) * ((t - s₀ : ℕ) : ℝ) * q}) ≤
      Real.exp (-(1 / 8 : ℝ) * ((t - s₀ : ℕ) : ℝ) * q) := by
    simpa only [← hY_cast] using paMeasure_real_inter_attachmentCount_le_exp hf.1.1 hs₀1 hs₀_le_t
      hm_Bgood hm_vstar hv_Icc hq_mem hq_step
  have hB_comp : paMeasure.real B_goodᶜ ≤ (1 / 2 : ℝ) / Real.log (t : ℝ) := by
    let B_all : Set PASample := {ω : PASample |
      ∀ s : ℕ, ∃ i ∈ Finset.Icc 1 N, paPhi f s / paPhi f N ≤ (vertexDegree f s i ω : ℝ)}
    have hm_Ball : MeasurableSet B_all := by
      rw [show B_all = ⋂ s, ⋃ i ∈ Finset.Icc 1 N,
          {ω : PASample | paPhi f s / paPhi f N ≤ (vertexDegree f s i ω : ℝ)} by
        ext; simp [B_all]]
      refine MeasurableSet.iInter fun s ↦ Finset.measurableSet_biUnion _ fun i _ ↦ ?_
      have hm : Measurable fun ω ↦ (vertexDegree f s i ω : ℝ) :=
        measurable_from_top.comp ((measurable_vertexDegree_paFiltration f s i).mono
          (paFiltration.le s) le_rfl)
      exact hm measurableSet_Ici
    have hB_sub : B_all ⊆ B_good := fun ω hω ↦ hω s₀
    have hB_real : 1 - Real.exp (-C_f * (N : ℝ)) ≤ paMeasure.real B_good :=
      (hdeg_low N).trans (measureReal_mono hB_sub)
    have hcomp_eq : paMeasure.real B_goodᶜ ≤ Real.exp (-C_f * (N : ℝ)) := by
      have hc := measureReal_compl (μ := paMeasure) (paFiltration.le s₀ _ hm_Bgood)
      rw [probReal_univ] at hc
      linarith
    have hexp_N : Real.exp (-C_f * (N : ℝ)) ≤ (3 : ℝ) ^ 10 * (t : ℝ) ^ (-10 : ℝ) := by
      have hN_ge : (10 / C_f) * Real.log (s₀ : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
      have h1 : 10 * Real.log (s₀ : ℝ) ≤ C_f * (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left hN_ge hCf_pos.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hCf_pos.ne'] at this
      have h2 : Real.exp (-C_f * (N : ℝ)) ≤ Real.exp (-((10 : ℝ) * Real.log (s₀ : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h3 : Real.exp (-((10 : ℝ) * Real.log (s₀ : ℝ))) = (s₀ : ℝ) ^ (-10 : ℝ) := by
        rw [← neg_mul, Real.rpow_def_of_pos hs₀_pos, mul_comm]
      have h4 : (s₀ : ℝ) ^ (-10 : ℝ) ≤ (3 : ℝ) ^ 10 * (t : ℝ) ^ (-10 : ℝ) := by
        have hle := Real.rpow_le_rpow_of_nonpos (by positivity) hs₀_ge_t3
          (by norm_num : (-10 : ℝ) ≤ 0)
        rw [Real.div_rpow ht_pos.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num), neg_neg] at hle
        have h3p : (3 : ℝ) ^ (10 : ℝ) = (3 : ℝ) ^ (10 : ℕ) := by norm_cast
        rw [h3p] at hle
        linarith
      exact h2.trans (h3.le.trans h4)
    have hdiv_log : (3 : ℝ) ^ 10 * (t : ℝ) ^ (-10 : ℝ) ≤ (1 / 2 : ℝ) / Real.log (t : ℝ) := by
      rw [le_div_iff₀ hlog_t_pos]
      calc (3 : ℝ) ^ 10 * (t : ℝ) ^ (-10 : ℝ) * Real.log (t : ℝ)
          = (3 : ℝ) ^ 10 * Real.log (t : ℝ) * (t : ℝ) ^ (-10 : ℝ) := by ring
        _ ≤ 1 / 2 := hdeg_half
    exact hcomp_eq.trans (hexp_N.trans hdiv_log)
  have hY_tail_log : paMeasure.real (B_good ∩ {ω : PASample |
      (Y ω : ℝ) ≤ (1 / 2 : ℝ) * ((t - s₀ : ℕ) : ℝ) * q}) ≤ (1 / 2 : ℝ) / Real.log (t : ℝ) := by
    have hpow_mul : (t : ℝ) ^ β_Y = (t : ℝ) * (t : ℝ) ^ (-α_q) := by
      conv_rhs => lhs; rw [← Real.rpow_one (t : ℝ)]
      rw [← Real.rpow_add ht_pos]; congr 1; dsimp only [β_Y, α_q]; ring
    have hq_diff : (1 / 2 : ℝ) * c_q * (t : ℝ) ^ β_Y ≤ ((t - s₀ : ℕ) : ℝ) * q := by
      calc (1 / 2 : ℝ) * c_q * (t : ℝ) ^ β_Y
          = (1 / 2 : ℝ) * (t : ℝ) * (c_q * (t : ℝ) ^ (-α_q)) := by rw [hpow_mul]; ring
        _ ≤ ((t - s₀ : ℕ) : ℝ) * q := by
            dsimp only [q]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hexp_le : Real.exp (-(1 / 8 : ℝ) * ((t - s₀ : ℕ) : ℝ) * q) ≤
        Real.exp (-(1 / 16 : ℝ) * c_q * (t : ℝ) ^ β_Y) :=
      Real.exp_le_exp.mpr (by linarith)
    have hdiv_log : Real.exp (-(1 / 16 : ℝ) * c_q * (t : ℝ) ^ β_Y) ≤
        (1 / 2 : ℝ) / Real.log (t : ℝ) := by
      rw [le_div_iff₀ hlog_t_pos]; linarith [hexp_half]
    exact hY_tail.trans (hexp_le.trans hdiv_log)
  have hdet_cherry : ∀ ω ∈ B_good ∩ {ω : PASample |
      (1 / 2 : ℝ) * ((t - s₀ : ℕ) : ℝ) * q < (Y ω : ℝ)},
      C' * (t : ℝ) ^ (2 * (1 - γ) * (1 - δ)) ≤ (multigraphCherryNum (paGraph f t ω) : ℝ) := by
    rintro ω ⟨hωB, hωY⟩
    obtain ⟨hv_eq, _, _, _⟩ := hv_on_B ω hωB
    have hpow_mul : (t : ℝ) ^ β_Y = (t : ℝ) * (t : ℝ) ^ (-α_q) := by
      conv_rhs => lhs; rw [← Real.rpow_one (t : ℝ)]
      rw [← Real.rpow_add ht_pos]; congr 1; dsimp only [β_Y, α_q]; ring
    have hq_diff : (1 / 4 : ℝ) * c_q * (t : ℝ) ^ β_Y ≤ (1 / 2 : ℝ) * ((t - s₀ : ℕ) : ℝ) * q := by
      calc (1 / 4 : ℝ) * c_q * (t : ℝ) ^ β_Y
          = (1 / 2 : ℝ) * ((t : ℝ) / 2) * (c_q * (t : ℝ) ^ (-α_q)) := by rw [hpow_mul]; ring
        _ ≤ (1 / 2 : ℝ) * ((t - s₀ : ℕ) : ℝ) * q := by
            dsimp only [q]; gcongr
    have hY_ge_lb : (1 / 4 : ℝ) * c_q * (t : ℝ) ^ β_Y ≤ (Y ω : ℝ) := hq_diff.trans hωY.le
    have hY2 : 2 ≤ Y ω := by
      exact_mod_cast hY_ge2.trans hY_ge_lb
    let G := paGraph f t ω
    have hVfin := finite_vertexSet_paGraph f t ω
    let _ : Fintype V(G) := hVfin.fintype
    have hv_mem_s₀ : v_star ω ∈ V(paGraph f s₀ ω) := by
      rw [hv_eq]
      exact arrivalTimeNat_mem_vertexSet f hs₀1 (hv_on_B ω hωB).2.1 (hv_on_B ω hωB).2.2.1
    have hv_mem_t : v_star ω ∈ V(G) := (paGraph_mono f hs₀_le_t ω).vertexSet_mono hv_mem_s₀
    let v₀ : V(G) := ⟨v_star ω, hv_mem_t⟩
    let S_good : Finset ℕ := (Finset.Ico s₀ t).filter fun s ↦
      coinU (s + 1) ω ≤ f (((s + 1 : ℕ) : ℝ)) ∧
      sampleByDegree (paGraph f s ω) s (attachW (s + 1) ω) = v_star ω
    let f_map (s : ℕ) : V(G) := if h : s + 1 ∈ V(G) then ⟨s + 1, h⟩ else v₀
    have hS_maps : ∀ s ∈ S_good, f_map s ∈ G.toSimpleGraph.neighborFinset v₀ := fun s hs ↦ by
      obtain ⟨hs_Ico, hcoin, hsel⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs₀s, hst⟩ := Finset.mem_Ico.mp hs_Ico
      have hs1 : 1 ≤ s := hs₀1.trans hs₀s
      have hs1_V : s + 1 ∈ V(G) := by
        rw [vertexSet_paGraph]
        exact Or.inr ⟨by omega, hst, hcoin⟩
      have hv_lt : v_star ω < s + 1 := by
        have := (hv_Icc ω)
        rw [Finset.mem_Icc] at this
        omega
      have he_notE : s + 1 ∉ E(paGraph f s ω) := by
        rw [edgeSet_paGraph, max_eq_right hs1]; simp
      have hlink_succ : (paGraph f (s + 1) ω).IsLink (s + 1) (v_star ω) (s + 1) := by
        rw [paGraph_succ f hs1 ω]; dsimp only
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcoin h, hsel]
        exact (isLink_addLink he_notE (v_star ω) (s + 1)).mpr (Or.inl ⟨rfl, rfl⟩)
      have hadj_G : G.Adj (v_star ω) (s + 1) :=
        ⟨s + 1, (paGraph_mono f hst ω).isLink_mono hlink_succ⟩
      have hf_eq : f_map s = ⟨s + 1, hs1_V⟩ := dite_eq_left hs1_V
      rw [hf_eq, SimpleGraph.mem_neighborFinset, Graph.toSimpleGraph_adj]
      refine ⟨fun heq ↦ ?_, hadj_G⟩
      have hval : v_star ω = s + 1 := congrArg Subtype.val heq
      omega
    have hS_inj : Set.InjOn f_map S_good := fun s₁ hs₁ s₂ hs₂ heq ↦ by
      have h1 : s₁ + 1 ∈ V(G) := by
        obtain ⟨hs_Ico, hcoin, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hs₁)
        obtain ⟨hs₀s₁, hst₁⟩ := Finset.mem_Ico.mp hs_Ico
        rw [vertexSet_paGraph]; exact Or.inr ⟨by omega, hst₁, hcoin⟩
      have h2 : s₂ + 1 ∈ V(G) := by
        obtain ⟨hs_Ico, hcoin, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hs₂)
        obtain ⟨hs₀s₂, hst₂⟩ := Finset.mem_Ico.mp hs_Ico
        rw [vertexSet_paGraph]; exact Or.inr ⟨by omega, hst₂, hcoin⟩
      have hval := congrArg Subtype.val heq
      dsimp only [f_map] at hval
      rw [dite_eq_left h1, dite_eq_left h2] at hval
      change s₁ + 1 = s₂ + 1 at hval
      omega
    have hY_le_deg : Y ω ≤ G.toSimpleGraph.degree v₀ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card_of_injOn f_map
        (fun s hs ↦ Finset.mem_coe.mpr (hS_maps s (Finset.mem_coe.mp hs))) hS_inj
    have hch_ge : ((Y ω).choose 2 : ℝ) ≤ (multigraphCherryNum G : ℝ) := by
      exact_mod_cast (Nat.choose_le_choose 2 hY_le_deg).trans
        (choose_two_toSimpleGraph_degree_le_multigraphCherryNum hVfin v₀)
    have hexp_le : 2 * (1 - γ) * (1 - δ) ≤ 2 * β_Y := by
      have h1 : 2 * β_Y = 2 * (1 - γ) * (1 - δ' / 2) := by
        dsimp only [β_Y, ε₁, ε₂]; ring
      rw [h1]
      have : 1 - δ ≤ 1 - δ' / 2 := by linarith
      nlinarith
    calc C' * (t : ℝ) ^ (2 * (1 - γ) * (1 - δ))
        ≤ C' * (t : ℝ) ^ (2 * β_Y) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht_ge1 hexp_le) hC'_pos.le
      _ = ((1 / 4 : ℝ) * c_q * (t : ℝ) ^ β_Y) ^ 2 / 4 := by
          rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ β_Y), ← Real.rpow_mul ht_pos.le]
          dsimp only [C']; push_cast; ring_nf
      _ ≤ (Y ω : ℝ) ^ 2 / 4 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hY_ge_lb 2) (by norm_num)
      _ ≤ ((Y ω).choose 2 : ℝ) := natCast_choose_two_ge hY2
      _ ≤ (multigraphCherryNum G : ℝ) := hch_ge
  have hsub_bad : {ω : PASample | (multigraphCherryNum (paGraph f t ω) : ℝ) <
      C' * (t : ℝ) ^ (2 * (1 - γ) * (1 - δ))} ⊆
      B_goodᶜ ∪ (B_good ∩ {ω : PASample | (Y ω : ℝ) ≤ (1 / 2 : ℝ) * ((t - s₀ : ℕ) : ℝ) * q}) :=
    fun ω hω ↦ by
      by_cases hB : ω ∈ B_good
      · refine Or.inr ⟨hB, ?_⟩
        by_contra hgt
        have hgt' : ω ∈ {ω : PASample | (1 / 2 : ℝ) * ((t - s₀ : ℕ) : ℝ) * q < (Y ω : ℝ)} := by
          simpa only [mem_ofPred_eq, not_le] using hgt
        exact not_le.mpr hω (hdet_cherry ω ⟨hB, hgt'⟩)
      · exact Or.inl hB
  calc paMeasure.real {ω : PASample | (multigraphCherryNum (paGraph f t ω) : ℝ) <
        C' * (t : ℝ) ^ (2 * (1 - γ) * (1 - δ))}
      ≤ paMeasure.real (B_goodᶜ ∪
          (B_good ∩ {ω : PASample | (Y ω : ℝ) ≤ (1 / 2 : ℝ) * ((t - s₀ : ℕ) : ℝ) * q})) :=
        measureReal_mono hsub_bad
    _ ≤ paMeasure.real B_goodᶜ + paMeasure.real (B_good ∩
          {ω : PASample | (Y ω : ℝ) ≤ (1 / 2 : ℝ) * ((t - s₀ : ℕ) : ℝ) * q}) :=
        measureReal_union_le _ _
    _ ≤ (1 / 2 : ℝ) / Real.log (t : ℝ) + (1 / 2 : ℝ) / Real.log (t : ℝ) :=
        add_le_add hB_comp hY_tail_log
    _ = 1 / Real.log (t : ℝ) := by ring

/-- **Theorem 7 (`triangles.tex:47-138`, `proof_thm_2_3.tex:14-18`, `\label{thm:cherries}`)**:
for `IsRVEdgeStep f γ` (`γ < 1`) and `δ > 0`, there exist `C, C', C'' > 0` depending on `f` and
`δ` such that for all `t ≥ 2`,
`1 - C'' / log t ≤ ℙ(C' t^{2(1-γ)(1-δ)} ≤ Λ(G_t(f)) ≤ C t^{2(1-γ)(1+δ)})`. -/
theorem exists_paMeasure_real_cherryNum_bounds {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ C' > 0, ∃ C'' > 0, ∀ t : ℕ, 2 ≤ t →
      1 - C'' / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
        C' * (t : ℝ) ^ (2 * (1 - γ) * (1 - δ)) ≤
          (multigraphCherryNum (paGraph f t ω) : ℝ) ∧
        (multigraphCherryNum (paGraph f t ω) : ℝ) ≤
          C * (t : ℝ) ^ (2 * (1 - γ) * (1 + δ))} := by
  obtain ⟨C', hC'_pos, t_low, ht_low3, hlow⟩ := exists_paMeasure_real_cherryNum_ge hf hγ1 hδ
  obtain ⟨C_e, hC_e_pos, t_edge, ht_edge3, hedge⟩ :=
    exists_paMeasure_real_simpleEdgeCount_gt_le hf hγ1 hδ
  let t₀ : ℕ := max 3 (max t_low t_edge)
  let C : ℝ := C_e ^ 2
  let C'' : ℝ := max 2 (Real.log (t₀ : ℝ))
  have hC_pos : 0 < C := sq_pos_of_pos hC_e_pos
  have hC''_pos : 0 < C'' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, C', hC'_pos, C'', hC''_pos, fun t ht2 ↦ ?_⟩
  rcases le_or_gt t t₀ with htt₀ | htt₀
  · exact one_sub_div_log_le_measureReal_of_le ht2 htt₀ (le_max_right _ _) _
  · have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    let E_ch : Set PASample := {ω : PASample |
      C' * (t : ℝ) ^ (2 * (1 - γ) * (1 - δ)) ≤ (multigraphCherryNum (paGraph f t ω) : ℝ) ∧
      (multigraphCherryNum (paGraph f t ω) : ℝ) ≤ C * (t : ℝ) ^ (2 * (1 - γ) * (1 + δ))}
    have hm_ch : MeasurableSet E_ch := by
      change MeasurableSet (paGraph f t ⁻¹' {G : Graph ℕ ℕ |
        C' * (t : ℝ) ^ (2 * (1 - γ) * (1 - δ)) ≤ (multigraphCherryNum G : ℝ) ∧
        (multigraphCherryNum G : ℝ) ≤ C * (t : ℝ) ^ (2 * (1 - γ) * (1 + δ))})
      exact (measurable_paGraph f t) trivial
    let E_low : Set PASample := {ω : PASample |
      (multigraphCherryNum (paGraph f t ω) : ℝ) < C' * (t : ℝ) ^ (2 * (1 - γ) * (1 - δ))}
    let E_up : Set PASample := {ω : PASample |
      C_e * (t : ℝ) ^ ((1 - γ) * (1 + δ)) < (simpleEdgeCount (paGraph f t ω) : ℝ)}
    have hsub : E_chᶜ ⊆ E_low ∪ E_up := fun ω hω ↦ by
      by_cases h1 : C' * (t : ℝ) ^ (2 * (1 - γ) * (1 - δ)) ≤
          (multigraphCherryNum (paGraph f t ω) : ℝ)
      · right
        by_contra hle
        have hle' : (simpleEdgeCount (paGraph f t ω) : ℝ) ≤
            C_e * (t : ℝ) ^ ((1 - γ) * (1 + δ)) := not_lt.mp hle
        have hup : (multigraphCherryNum (paGraph f t ω) : ℝ) ≤
            C * (t : ℝ) ^ (2 * (1 - γ) * (1 + δ)) := by
          have hdet : (multigraphCherryNum (paGraph f t ω) : ℝ) ≤
              (simpleEdgeCount (paGraph f t ω) : ℝ) ^ 2 := by
            exact_mod_cast multigraphCherryNum_le_simpleEdgeCount_sq
              (finite_vertexSet_paGraph f t ω)
          have hpow : (C_e * (t : ℝ) ^ ((1 - γ) * (1 + δ))) ^ 2 =
              C * (t : ℝ) ^ (2 * (1 - γ) * (1 + δ)) := by
            rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul ht_pos.le]
            dsimp only [C]; push_cast; ring_nf
          exact hdet.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hle' 2).trans_eq hpow)
        exact hω ⟨h1, hup⟩
      · exact Or.inl (lt_of_not_ge h1)
    have hlow_t : paMeasure.real E_low ≤ 1 / Real.log (t : ℝ) :=
      hlow t ((le_max_left t_low t_edge).trans ((le_max_right 3 _).trans htt₀.le))
    have hup_t : paMeasure.real E_up ≤ 1 / Real.log (t : ℝ) :=
      hedge t ((le_max_right t_low t_edge).trans ((le_max_right 3 _).trans htt₀.le))
    have hch_c : paMeasure.real E_chᶜ ≤ C'' / Real.log (t : ℝ) := by
      have hdiv : (2 : ℝ) / Real.log (t : ℝ) ≤ C'' / Real.log (t : ℝ) :=
        div_le_div_of_nonneg_right (le_max_left _ _) hlog_pos.le
      calc paMeasure.real E_chᶜ
          ≤ paMeasure.real (E_low ∪ E_up) := measureReal_mono hsub
        _ ≤ paMeasure.real E_low + paMeasure.real E_up := measureReal_union_le _ _
        _ ≤ 1 / Real.log (t : ℝ) + 1 / Real.log (t : ℝ) := add_le_add hlow_t hup_t
        _ = 2 / Real.log (t : ℝ) := by ring
        _ ≤ C'' / Real.log (t : ℝ) := hdiv
    have hc := measureReal_compl (μ := paMeasure) hm_ch
    rw [probReal_univ] at hc
    linarith

end Papers.arxiv_2307_03732
