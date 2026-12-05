module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
   "Linear Eulerian Extensions of Inhomogenous Random Graphs", arXiv:2305.07137,
   https://arxiv.org/abs/2305.07137 (2023-05-11). Original paper copyright (c) 2023
   Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EulerianExtension
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.InhomogeneousConcentration
public import Papers.arxiv_2305_07137.Defs
public import Papers.arxiv_2305_07137.GraphReduction
public import Papers.arxiv_2305_07137.Example

import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Linear Eulerian Extensions of Inhomogeneous Random Graphs (`arxiv-2305.07137`)

Main probabilistic theorem and Section 2 example instantiation for Ghurumuruhan Ganesan,
*Linear Eulerian Extensions of Inhomogenous Random Graphs* (`arXiv:2305.07137v1`,
`main.tex`, Section 2, Theorem 1 `\label{thm_main}`), formalized in
Lean with standard axioms.

1. **Small-maximum-degree regime (`α_up ≤ 1 / 2 - (log n)^3 / n`)**:
   `Papers.arxiv_2305_07137.linear_eulerianExtension_case_low_alphaUp`, proving via common
   non-neighbour lower-tail concentration and union bounds over all unordered vertex pairs that
   with probability at least `1 - exp(-(log n)^2 / 5) - P(¬ G.Connected)`, `G` is
   Eulerian-extendable with `G.eulerianExtensionNumber ≤ 2 * G.halfOddDegreeCount`.
2. **Dense regime (`α_up > 1 / 2 - (log n)^3 / n` under Condition `(2.2)`)**:
   `Papers.arxiv_2305_07137.linear_eulerianExtension_case_high_alphaUp`, proving via
   maximum-degree and total edge-count upper-tail Chernoff bounds (`E_{good}`) combined with the
   iterative `3`-edge path augmentation
   (`Papers.arxiv_2305_07137.exists_isEulerianExtension_of_good_bounds`) that with probability at
   least `1 - exp(-D * (log n)^2) - P(¬ G.Connected)`, `G` is Eulerian-extendable with
   `G.eulerianExtensionNumber ≤ 3 * G.halfOddDegreeCount`.
3. **Main Theorem 1 (`\label{thm_main}`, Equations `(2.2)`–`(2.3)`)**:
   `Papers.arxiv_2305_07137.linear_eulerianExtension_inhomogeneousRandomGraph`, unifying both
   regimes for any exponents `0 < β < 1 / 2` and `0 < γ < 1 / 2 - β`.
4. **Section 2 example instantiation**:
   `Papers.arxiv_2305_07137.exampleEdgeProb_linear_eulerianExtension`, applying Main Theorem 1
   to `Papers.arxiv_2305_07137.exampleEdgeProb n a b` in the parameter regime `0 < b < 1 / 2`,
   `b < a < 1 - √(b / 2)`.

## Main declarations

- `Papers.arxiv_2305_07137.linear_eulerianExtension_case_low_alphaUp`
- `Papers.arxiv_2305_07137.linear_eulerianExtension_case_high_alphaUp`
- `Papers.arxiv_2305_07137.linear_eulerianExtension_inhomogeneousRandomGraph`
- `Papers.arxiv_2305_07137.exampleEdgeProb_linear_eulerianExtension`

## Source correspondence

`main.tex`, `\label{sec_lin_eul}`:
- `\label{thm_main}`, `\label{n_ext_gam2}` (lines 320–329):
  `Papers.arxiv_2305_07137.linear_eulerianExtension_inhomogeneousRandomGraph`.
- Proof Case 1 (`α_up ≤ 1 / 2 - (log n)^3 / n`,
  lines 376–399):
  `Papers.arxiv_2305_07137.linear_eulerianExtension_case_low_alphaUp`.
- Proof Case 2 (`α_up > 1 / 2 - (log n)^3 / n`, `\label{temp_ax2}`–`\label{thmulp}`,
  lines 401–466):
  `Papers.arxiv_2305_07137.linear_eulerianExtension_case_high_alphaUp`.
- Section 2 example conclusion (line 357):
  `Papers.arxiv_2305_07137.exampleEdgeProb_linear_eulerianExtension`.

## Formalization Notes

None in this module (see `Papers/arxiv_2305_07137/Defs.lean`,
`Papers/arxiv_2305_07137/GraphReduction.lean`, `Papers/arxiv_2305_07137/Example.lean`, and
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2305_07137

open SimpleGraph MeasureTheory ProbabilityTheory Real Set unitInterval
open scoped Finset ProbabilityTheory

/-! ### 1. Asymptotic growth helpers for logarithmic and power thresholds -/

section AsymptoticBounds

private lemma eventually_log_ge (C : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, C ≤ Real.log (n : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop C)

private lemma eventually_rpow_mul_log_pow_le_pos {c : ℝ} (hc : 0 < c) (k : ℕ) {M : ℝ}
    (hM : 0 < M) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-c) * (Real.log (n : ℝ)) ^ k ≤ M := by
  let δ : ℝ := c / ((k : ℝ) + 1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let C : ℝ := (1 / δ) ^ k
  have hC : 0 < C := by dsimp only [C]; positivity
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-δ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-δ) < M / C :=
    htend.eventually (gt_mem_nhds (div_pos hM hC))
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with n hn_lt hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_le : Real.log (n : ℝ) ≤ (1 / δ) * (n : ℝ) ^ δ := by
    have h1 := Real.log_le_rpow_div hn_pos.le hδ
    rwa [div_eq_mul_inv, mul_comm, ← one_div] at h1
  have hlog_pow : (Real.log (n : ℝ)) ^ k ≤ C * ((n : ℝ) ^ δ) ^ k := by
    calc (Real.log (n : ℝ)) ^ k
        ≤ ((1 / δ) * (n : ℝ) ^ δ) ^ k := pow_le_pow_left₀ hlog_nn hlog_le k
      _ = C * ((n : ℝ) ^ δ) ^ k := by dsimp only [C]; ring
  have hexp_eq : (n : ℝ) ^ (-c) * ((n : ℝ) ^ δ) ^ k = (n : ℝ) ^ (-δ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ δ) k, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
    congr 1
    dsimp only [δ]
    field_simp [(by positivity : ((k : ℝ) + 1) ≠ 0)]
    ring
  calc (n : ℝ) ^ (-c) * (Real.log (n : ℝ)) ^ k
      ≤ (n : ℝ) ^ (-c) * (C * ((n : ℝ) ^ δ) ^ k) :=
        mul_le_mul_of_nonneg_left hlog_pow (Real.rpow_nonneg hn_pos.le (-c))
    _ = C * ((n : ℝ) ^ (-c) * ((n : ℝ) ^ δ) ^ k) := by ring
    _ = C * (n : ℝ) ^ (-δ) := by rw [hexp_eq]
    _ ≤ C * (M / C) := mul_le_mul_of_nonneg_left hn_lt.le hC.le
    _ = M := mul_div_cancel₀ M hC.ne'

private lemma eventually_exp_log_sq_dom (a b : ℝ) (hab : b < a) (k : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ k * Real.exp (-a * (Real.log (n : ℝ)) ^ 2) ≤
        Real.exp (-b * (Real.log (n : ℝ)) ^ 2) := by
  have hdiff : 0 < a - b := sub_pos.mpr hab
  have hC : ∀ᶠ n : ℕ in Filter.atTop, ((k : ℝ) + 1) / (a - b) ≤ Real.log (n : ℝ) :=
    eventually_log_ge (((k : ℝ) + 1) / (a - b))
  filter_upwards [hC, Filter.eventually_ge_atTop 2] with n hnC hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmul : (k : ℝ) + 1 ≤ (a - b) * Real.log (n : ℝ) := by
    have h1 := (div_le_iff₀ hdiff).mp hnC
    linarith
  have hquad : (k : ℝ) * Real.log (n : ℝ) ≤ (a - b) * (Real.log (n : ℝ)) ^ 2 := by
    nlinarith
  have hpow_eq : (n : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (n : ℝ)) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos, Real.rpow_natCast]
  rw [hpow_eq, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma measureReal_compl_sub_le_of_subset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B C : Set Ω}
    (hA : MeasurableSet A) (hBC : B ∩ C ⊆ A) :
    1 - P.real Bᶜ - P.real Cᶜ ≤ P.real A := by
  have hsub : Aᶜ ⊆ Bᶜ ∪ Cᶜ := by
    intro ω hωA
    simp only [Set.mem_union, Set.mem_compl_iff]
    by_cases hωB : ω ∈ B
    · exact Or.inr fun hωC ↦ hωA (hBC ⟨hωB, hωC⟩)
    · exact Or.inl hωB
  have hunion : P.real Aᶜ ≤ P.real Bᶜ + P.real Cᶜ :=
    (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le Bᶜ Cᶜ)
  have hcomp : P.real A + P.real Aᶜ = 1 := probReal_add_probReal_compl hA
  linarith

end AsymptoticBounds

/-! ### 2. Case 1: Small maximum average degree (`α_up ≤ 1 / 2 - (log n)^3 / n`) -/

section CaseLowAlphaUp

/-- **Case 1 of Theorem 1** (`main.tex`, lines 376–399):
there exists `N₁ : ℕ` (`2 ≤ N₁`) such that for every `n ≥ N₁` and every edge-probability profile
`p : Sym2 (Fin n) → unitInterval` with `alphaUp p ≤ 1 / 2 - (Real.log n) ^ 3 / (n : ℝ)`,
under `inhomogeneousRandomMeasure (Fin n) p` we have
`1 - exp(-(log n)^2 / 5) - P(¬ G.Connected) ≤`
`P(G.EulerianExtendable ∧ G.eulerianExtensionNumber ≤ 2 * G.halfOddDegreeCount)`. -/
theorem linear_eulerianExtension_case_low_alphaUp :
    ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n → ∀ p : Sym2 (Fin n) → unitInterval,
      alphaUp p ≤ 1 / 2 - (Real.log (n : ℝ)) ^ 3 / (n : ℝ) →
        1 - Real.exp (-((Real.log (n : ℝ)) ^ 2) / 5) -
            (inhomogeneousRandomMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | ¬ G.Connected} ≤
          (inhomogeneousRandomMeasure (Fin n) p).real
            {G : SimpleGraph (Fin n) |
              G.EulerianExtendable ∧
                G.eulerianExtensionNumber ≤
                  2 * @SimpleGraph.halfOddDegreeCount (Fin n) _ G (Classical.decRel G.Adj)} := by
  classical
  have hev_log : ∀ᶠ n : ℕ in Filter.atTop, (4 : ℝ) ≤ Real.log (n : ℝ) := eventually_log_ge 4
  have hev_dom : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ 2 * Real.exp (-(1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤
        Real.exp (-(1 / 5 : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
    eventually_exp_log_sq_dom (1 / 4) (1 / 5) (by norm_num) 2
  have hev_all : ∀ᶠ n : ℕ in Filter.atTop,
      2 ≤ n ∧ (4 : ℝ) ≤ Real.log (n : ℝ) ∧
        (n : ℝ) ^ 2 * Real.exp (-(1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤
          Real.exp (-(1 / 5 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop 2, hev_log, hev_dom] with n hn2 hlog hdom
    exact ⟨hn2, hlog, hdom⟩
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N₁, hN₁⟩ := hev_all
  refine ⟨N₁, (hN₁ N₁ le_rfl).1, fun n hn p hup ↦ ?_⟩
  obtain ⟨hn2, hlog4, hdom⟩ := hN₁ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog3_gt : (2 : ℝ) < (Real.log (n : ℝ)) ^ 3 := by nlinarith
  let μ_low : ℝ := (Real.log (n : ℝ)) ^ 3
  have hμ_pos : 0 < μ_low := by dsimp only [μ_low]; positivity
  have hpair_low : ∀ u v : Fin n, u ≠ v →
      μ_low ≤
        ∑ z ∈ (Finset.univ.erase u).erase v,
          (1 - (p s(u, z) : ℝ)) * (1 - (p s(v, z) : ℝ)) := by
    intro u v huv
    rw [← integral_commonNonAdjCount_inhomogeneousRandomMeasure p huv]
    have hlin := sub_sum_le_integral_commonNonAdjCount_inhomogeneousRandomMeasure p huv
    rw [Fintype.card_fin] at hlin
    have hsu : ∑ z ∈ Finset.univ.erase u, (p s(u, z) : ℝ) ≤ (n : ℝ) * alphaUp p := by
      have h1 : inhomogeneousAvgProb p u ≤ alphaUp p := le_alphaUp p u
      have h2 : 0 ≤ alphaUp p := alphaUp_nonneg hn2 p
      have h3 := mul_inhomogeneousAvgProb hn2 p u
      nlinarith
    have hsv : ∑ z ∈ Finset.univ.erase v, (p s(v, z) : ℝ) ≤ (n : ℝ) * alphaUp p := by
      have h1 : inhomogeneousAvgProb p v ≤ alphaUp p := le_alphaUp p v
      have h2 : 0 ≤ alphaUp p := alphaUp_nonneg hn2 p
      have h3 := mul_inhomogeneousAvgProb hn2 p v
      nlinarith
    have hmul_up : (n : ℝ) * alphaUp p ≤ (n : ℝ) / 2 - (Real.log (n : ℝ)) ^ 3 := by
      calc (n : ℝ) * alphaUp p
          ≤ (n : ℝ) * (1 / 2 - (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hup hn_pos.le
        _ = (n : ℝ) / 2 - (Real.log (n : ℝ)) ^ 3 := by field_simp [hn_pos.ne']
    dsimp only [μ_low]
    linarith
  let B : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) |
      ∀ u v : Fin n, u ≠ v → (1 - (1 / 2 : ℝ)) * μ_low ≤ (commonNonAdjCount u v G : ℝ)}
  let C : Set (SimpleGraph (Fin n)) := {G : SimpleGraph (Fin n) | G.Connected}
  let A : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) |
      G.EulerianExtendable ∧
        G.eulerianExtensionNumber ≤
          2 * @SimpleGraph.halfOddDegreeCount (Fin n) _ G (Classical.decRel G.Adj)}
  have hBC : B ∩ C ⊆ A := by
    rintro G ⟨hB_G, hC_G⟩
    refine exists_isEulerianExtension_of_forall_pair_commonNonAdj hC_G fun u v huv ↦ ?_
    have hge : (1 - (1 / 2 : ℝ)) * μ_low ≤ (commonNonAdjCount u v G : ℝ) := hB_G u v huv
    have hpos_r : (0 : ℝ) < (commonNonAdjCount u v G : ℝ) := by linarith
    exact_mod_cast hpos_r
  have hB_compl : Bᶜ =
      {G : SimpleGraph (Fin n) |
        ∃ u v : Fin n, u ≠ v ∧ (commonNonAdjCount u v G : ℝ) < (1 - (1 / 2 : ℝ)) * μ_low} := by
    ext G
    simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, exists_prop]
  have htail := inhomogeneousRandomMeasure_real_exists_commonNonAdjCount_lt_le p hpair_low
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hchoose_le : ((Fintype.card (Fin n)).choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [Fintype.card_fin]
    have h2c : 2 * n.choose 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right,
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n)), sq]
      exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have hcast : ((2 * n.choose 2 : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2c
    push_cast at hcast
    linarith
  have hexp_le : Real.exp (-μ_low * (1 / 2 : ℝ) ^ 2 / 4) ≤
      Real.exp (-(1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have h16 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 / 4 := by
      have : 4 * (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith
      linarith
    dsimp only [μ_low]
    linarith
  have hB_bound : (inhomogeneousRandomMeasure (Fin n) p).real Bᶜ ≤
      Real.exp (-((Real.log (n : ℝ)) ^ 2) / 5) := by
    rw [hB_compl]
    calc (inhomogeneousRandomMeasure (Fin n) p).real
          {G : SimpleGraph (Fin n) |
            ∃ u v : Fin n, u ≠ v ∧ (commonNonAdjCount u v G : ℝ) < (1 - (1 / 2 : ℝ)) * μ_low}
        ≤ ((Fintype.card (Fin n)).choose 2 : ℝ) * Real.exp (-μ_low * (1 / 2 : ℝ) ^ 2 / 4) := htail
      _ ≤ (n : ℝ) ^ 2 * Real.exp (-(1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul hchoose_le hexp_le (Real.exp_nonneg _) (by positivity)
      _ ≤ Real.exp (-(1 / 5 : ℝ) * (Real.log (n : ℝ)) ^ 2) := hdom
      _ = Real.exp (-((Real.log (n : ℝ)) ^ 2) / 5) := by ring_nf
  have hC_compl : Cᶜ = {G : SimpleGraph (Fin n) | ¬ G.Connected} := rfl
  have hsub_le := measureReal_compl_sub_le_of_subset
    (P := inhomogeneousRandomMeasure (Fin n) p) (Set.toFinite A).measurableSet hBC
  rw [hC_compl] at hsub_le
  linarith

end CaseLowAlphaUp

/-! ### 3. Case 2: Dense regime (`α_up > 1 / 2 - (log n)^3 / n`) and Main Theorem 1 -/

section CaseHighAlphaUpAndMain

private lemma case_high_alphaUp_e_good_bound {n : ℕ} (hn2 : 2 ≤ n)
    (p : Sym2 (Fin n) → unitInterval) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hlog2 : 2 ≤ Real.log (n : ℝ))
    (hrate1 : (Real.log (n : ℝ)) ^ 2 ≤ ε ^ 2 / 4 * (((n : ℝ) - 1) * alphaLow p))
    (hrate2 : (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n.choose 2 : ℝ) * alphaLow p)
    (hε_sq_n : 8 ≤ ε ^ 2 * (n : ℝ))
    (h8 : (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) ≤
      Real.exp (-(1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2)) :
    (inhomogeneousRandomMeasure (Fin n) p).real
        ({G : SimpleGraph (Fin n) |
          (∀ u : Fin n, ((G.neighborSet u).ncard : ℝ) ≤ (1 + ε) * (((n : ℝ) - 1) * alphaUp p)) ∧
            (G.edgeSet.ncard : ℝ) ≤ (1 + ε) * ((n.choose 2 : ℝ) * alphaEdge p)}ᶜ) ≤
      Real.exp (-(1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  let d_max : ℝ := (1 + ε) * (((n : ℝ) - 1) * alphaUp p)
  let m_max : ℝ := (1 + ε) * ((n.choose 2 : ℝ) * alphaEdge p)
  let E_good : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) |
      (∀ u : Fin n, ((G.neighborSet u).ncard : ℝ) ≤ d_max) ∧ (G.edgeSet.ncard : ℝ) ≤ m_max}
  have hdeg_tail :
      (inhomogeneousRandomMeasure (Fin n) p).real
          {G : SimpleGraph (Fin n) | ∃ u : Fin n, d_max < ((G.neighborSet u).ncard : ℝ)} ≤
        (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
    have hraw := inhomogeneousRandomMeasure_real_exists_ncard_neighborSet_gt_le p
      (μ_low := ((n : ℝ) - 1) * alphaLow p) (μ_up := ((n : ℝ) - 1) * alphaUp p)
      (fun u ↦ (mul_le_mul_of_nonneg_left (alphaLow_le p u) (by linarith)).trans_eq
        (mul_inhomogeneousAvgProb hn2 p u))
      (fun u ↦ (mul_inhomogeneousAvgProb hn2 p u).symm.trans_le
        (mul_le_mul_of_nonneg_left (le_alphaUp p u) (by linarith)))
      hε0 hε1
    rw [Fintype.card_fin] at hraw
    refine hraw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hn_pos.le)
    linarith
  have hedge_tail :
      (inhomogeneousRandomMeasure (Fin n) p).real
          {G : SimpleGraph (Fin n) | m_max < (G.edgeSet.ncard : ℝ)} ≤
        Real.exp (-(ε ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) / 4) := by
    have hlow_edge : (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n.choose 2 : ℝ) * alphaEdge p :=
      hrate2.trans (mul_le_mul_of_nonneg_left (alphaLow_le_alphaEdge hn2 p)
        (Nat.cast_nonneg _))
    have hraw := inhomogeneousRandomMeasure_real_ncard_edgeSet_gt_le_exp p
      (μ_low := (n : ℝ) * (Real.log (n : ℝ)) ^ 2) (μ_up := (n.choose 2 : ℝ) * alphaEdge p)
      (hlow_edge.trans_eq (choose_two_mul_alphaEdge hn2 p))
      (choose_two_mul_alphaEdge hn2 p).symm.le
      hε0 hε1
    refine hraw.trans (Real.exp_le_exp.mpr ?_)
    ring_nf; linarith
  have hEgood_compl :
      (inhomogeneousRandomMeasure (Fin n) p).real E_goodᶜ ≤
        (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) +
          Real.exp (-(ε ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) / 4) := by
    have hsub : E_goodᶜ ⊆
        {G : SimpleGraph (Fin n) | ∃ u : Fin n, d_max < ((G.neighborSet u).ncard : ℝ)} ∪
          {G : SimpleGraph (Fin n) | m_max < (G.edgeSet.ncard : ℝ)} := by
      intro G hG
      simp only [E_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall,
        not_le, Set.mem_union] at hG ⊢
      exact hG
    calc (inhomogeneousRandomMeasure (Fin n) p).real E_goodᶜ
        ≤ (inhomogeneousRandomMeasure (Fin n) p).real
            ({G : SimpleGraph (Fin n) | ∃ u : Fin n, d_max < ((G.neighborSet u).ncard : ℝ)} ∪
              {G : SimpleGraph (Fin n) | m_max < (G.edgeSet.ncard : ℝ)}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (inhomogeneousRandomMeasure (Fin n) p).real
            {G : SimpleGraph (Fin n) | ∃ u : Fin n, d_max < ((G.neighborSet u).ncard : ℝ)} +
          (inhomogeneousRandomMeasure (Fin n) p).real
            {G : SimpleGraph (Fin n) | m_max < (G.edgeSet.ncard : ℝ)} :=
          measureReal_union_le _ _
      _ ≤ (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) +
            Real.exp (-(ε ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) / 4) :=
          add_le_add hdeg_tail hedge_tail
  have hexp2 : Real.exp (-(ε ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) / 4) ≤
      Real.exp (-(1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hlogsq_nn : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  have hhalf_sum : (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤
      Real.exp (-(1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
    have hexp_le_half : Real.exp (-(1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤ 1 / 2 := by
      have h1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have h2e := Real.exp_le_exp.mpr (show -(1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ -1 by linarith)
      have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      linarith
    have hsq_exp : Real.exp (-(1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) =
        (Real.exp (-(1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2)) ^ 2 := by
      rw [sq (Real.exp _), ← Real.exp_add]
      congr 1; ring
    nlinarith [Real.exp_nonneg (-(1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2)]
  change (inhomogeneousRandomMeasure (Fin n) p).real E_goodᶜ ≤ _
  linarith

private lemma case_high_alphaUp_quad_margin {n : ℕ} (hn2 : 2 ≤ n) {β γ ε : ℝ}
    (p : Sym2 (Fin n) → unitInterval) (hε0 : 0 ≤ ε)
    (hlow : (n : ℝ) ^ (-β) ≤ alphaLow p)
    (hup : alphaUp p ≤ 1 - Real.sqrt (alphaEdge p / 2) - (n : ℝ) ^ (-γ))
    (hγ_le : (n : ℝ) ^ (-γ) ≤ 1)
    (hε_gam : ε ≤ 1 / 4 * (n : ℝ) ^ (-γ))
    (h_one_le : (1 : ℝ) ≤ (n : ℝ) * (1 / 4 * (n : ℝ) ^ (-γ)))
    (h_eps_dom : (n : ℝ) ^ 2 * ε ≤
      (n : ℝ) ^ 2 * (Real.sqrt 2 / 2 * (n : ℝ) ^ (-(β / 2))) * (n : ℝ) ^ (-γ))
    (h_25n_dom : 25 * (n : ℝ) <
      (n : ℝ) ^ 2 * (Real.sqrt 2 / 2 * (n : ℝ) ^ (-(β / 2))) * (n : ℝ) ^ (-γ)) :
    (1 + ε) * (((n : ℝ) - 1) * alphaUp p) ≤ (n : ℝ) - 1 ∧
      (n : ℝ) + 2 * ((1 + ε) * ((n.choose 2 : ℝ) * alphaEdge p) + 4 * (n : ℝ)) <
        2 * ((n : ℝ) - 1 - (1 + ε) * (((n : ℝ) - 1) * alphaUp p)) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  let r : ℝ := Real.sqrt (alphaEdge p / 2) + 3 / 4 * (n : ℝ) ^ (-γ)
  have hr_nn : 0 ≤ r := by
    dsimp only [r]
    have := Real.sqrt_nonneg (alphaEdge p / 2)
    have := Real.rpow_pos_of_pos hn_pos (-γ)
    positivity
  have hr_le2 : r ≤ 2 := by
    have hsqrt_le1 : Real.sqrt (alphaEdge p / 2) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [alphaEdge_le_one hn2 p])
    dsimp only [r]
    linarith
  have h_one_sub_up : r ≤ 1 - alphaUp p * (1 + ε) := by
    have hup_nn : 0 ≤ alphaUp p := alphaUp_nonneg hn2 p
    have hup_le1 : alphaUp p ≤ 1 := alphaUp_le_one hn2 p
    have hmul_up : alphaUp p * (1 + ε) ≤ alphaUp p + ε := by nlinarith
    dsimp only [r]
    linarith
  have h_one_sub_up_pos : 0 < 1 - alphaUp p * (1 + ε) := by
    have : 0 < r := by
      dsimp only [r]
      have := Real.sqrt_nonneg (alphaEdge p / 2)
      have := Real.rpow_pos_of_pos hn_pos (-γ)
      positivity
    linarith
  refine ⟨?_, ?_⟩
  · have hprod : ((n : ℝ) - 1) * (alphaUp p * (1 + ε)) ≤ ((n : ℝ) - 1) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hdeg_margin : (n : ℝ) * r - 2 ≤
      (n : ℝ) - 1 - (1 + ε) * (((n : ℝ) - 1) * alphaUp p) := by
    calc (n : ℝ) * r - 2
        ≤ (n : ℝ) * r - r := by linarith
      _ = ((n : ℝ) - 1) * r := by ring
      _ ≤ ((n : ℝ) - 1) * (1 - alphaUp p * (1 + ε)) :=
          mul_le_mul_of_nonneg_left h_one_sub_up (by linarith)
      _ = (n : ℝ) - 1 - (1 + ε) * (((n : ℝ) - 1) * alphaUp p) := by ring
  have hmargin_nn : 0 ≤ (n : ℝ) * r - 2 := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) * r := by
      dsimp only [r]
      have := Real.sqrt_nonneg (alphaEdge p / 2)
      nlinarith
    linarith
  have hsq_ge : ((n : ℝ) * r - 2) ^ 2 ≤
      ((n : ℝ) - 1 - (1 + ε) * (((n : ℝ) - 1) * alphaUp p)) ^ 2 :=
    pow_le_pow_left₀ hmargin_nn hdeg_margin 2
  have hsq_shift : 2 * ((n : ℝ) * r) ^ 2 - 16 * (n : ℝ) ≤ 2 * ((n : ℝ) * r - 2) ^ 2 := by
    have hnr_le : (n : ℝ) * r ≤ 2 * (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hr_le2 hn_pos.le).trans_eq (mul_comm _ _)
    nlinarith
  have hsq_expand :
      2 * ((n : ℝ) * r) ^ 2 =
        (n : ℝ) ^ 2 * alphaEdge p +
          3 * (n : ℝ) ^ 2 * Real.sqrt (alphaEdge p / 2) * (n : ℝ) ^ (-γ) +
          9 / 8 * (n : ℝ) ^ 2 * ((n : ℝ) ^ (-γ)) ^ 2 := by
    have hsq_rt : Real.sqrt (alphaEdge p / 2) ^ 2 = alphaEdge p / 2 :=
      Real.sq_sqrt (div_nonneg (alphaEdge_nonneg p) zero_le_two)
    calc 2 * ((n : ℝ) * r) ^ 2
        = 2 * (n : ℝ) ^ 2 *
            (Real.sqrt (alphaEdge p / 2) ^ 2 +
              3 / 2 * Real.sqrt (alphaEdge p / 2) * (n : ℝ) ^ (-γ) +
              9 / 16 * ((n : ℝ) ^ (-γ)) ^ 2) := by dsimp only [r]; ring
      _ = (n : ℝ) ^ 2 * alphaEdge p +
            3 * (n : ℝ) ^ 2 * Real.sqrt (alphaEdge p / 2) * (n : ℝ) ^ (-γ) +
            9 / 8 * (n : ℝ) ^ 2 * ((n : ℝ) ^ (-γ)) ^ 2 := by
          rw [hsq_rt]; ring
  have hm_le : 2 * ((1 + ε) * ((n.choose 2 : ℝ) * alphaEdge p) + 4 * (n : ℝ)) ≤
      (n : ℝ) ^ 2 * alphaEdge p + (n : ℝ) ^ 2 * ε + 8 * (n : ℝ) := by
    have hchoose_le : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnat : 2 * n.choose 2 ≤ n ^ 2 := by
        rw [Nat.choose_two_right,
          Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n)), sq]
        exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have hcast : ((2 * n.choose 2 : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa using hcast
    have hedge_le1 : alphaEdge p ≤ 1 := alphaEdge_le_one hn2 p
    have hedge_nn : 0 ≤ alphaEdge p := alphaEdge_nonneg p
    calc 2 * ((1 + ε) * ((n.choose 2 : ℝ) * alphaEdge p) + 4 * (n : ℝ))
        = (1 + ε) * (2 * (n.choose 2 : ℝ)) * alphaEdge p + 8 * (n : ℝ) := by ring
      _ ≤ (1 + ε) * (n : ℝ) ^ 2 * alphaEdge p + 8 * (n : ℝ) := by
          gcongr
      _ = (n : ℝ) ^ 2 * alphaEdge p + (n : ℝ) ^ 2 * ε * alphaEdge p + 8 * (n : ℝ) := by ring
      _ ≤ (n : ℝ) ^ 2 * alphaEdge p + (n : ℝ) ^ 2 * ε * 1 + 8 * (n : ℝ) := by
          gcongr
      _ = (n : ℝ) ^ 2 * alphaEdge p + (n : ℝ) ^ 2 * ε + 8 * (n : ℝ) := by ring
  have hlow_edge : (n : ℝ) ^ (-β) ≤ alphaEdge p := hlow.trans (alphaLow_le_alphaEdge hn2 p)
  have hsqrt_ge : Real.sqrt 2 / 2 * (n : ℝ) ^ (-(β / 2)) ≤ Real.sqrt (alphaEdge p / 2) := by
    have harg : (Real.sqrt 2 / 2 * (n : ℝ) ^ (-(β / 2))) ^ 2 ≤ alphaEdge p / 2 := by
      have hrp : ((n : ℝ) ^ (-(β / 2))) ^ 2 = (n : ℝ) ^ (-β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        congr 1; ring
      calc (Real.sqrt 2 / 2 * (n : ℝ) ^ (-(β / 2))) ^ 2
          = (Real.sqrt 2 ^ 2 / 4) * ((n : ℝ) ^ (-(β / 2))) ^ 2 := by ring
        _ = (1 / 2 : ℝ) * (n : ℝ) ^ (-β) := by
            rw [Real.sq_sqrt zero_le_two, hrp]; norm_num
        _ ≤ alphaEdge p / 2 := by linarith
    have hnn : 0 ≤ Real.sqrt 2 / 2 * (n : ℝ) ^ (-(β / 2)) := by positivity
    calc Real.sqrt 2 / 2 * (n : ℝ) ^ (-(β / 2))
        = Real.sqrt ((Real.sqrt 2 / 2 * (n : ℝ) ^ (-(β / 2))) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (alphaEdge p / 2) := Real.sqrt_le_sqrt harg
  have hcross_ge :
      3 * (n : ℝ) ^ 2 * (Real.sqrt 2 / 2 * (n : ℝ) ^ (-(β / 2))) * (n : ℝ) ^ (-γ) ≤
        3 * (n : ℝ) ^ 2 * Real.sqrt (alphaEdge p / 2) * (n : ℝ) ^ (-γ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt_ge (by positivity))
      (Real.rpow_pos_of_pos hn_pos (-γ)).le
  have hquad_pos : 0 < 9 / 8 * (n : ℝ) ^ 2 * ((n : ℝ) ^ (-γ)) ^ 2 := by positivity
  have hM_nn : 0 ≤ (n : ℝ) ^ 2 * (Real.sqrt 2 / 2 * (n : ℝ) ^ (-(β / 2))) * (n : ℝ) ^ (-γ) := by
    positivity
  calc (n : ℝ) + 2 * ((1 + ε) * ((n.choose 2 : ℝ) * alphaEdge p) + 4 * (n : ℝ))
      ≤ (n : ℝ) ^ 2 * alphaEdge p + ((n : ℝ) ^ 2 * ε + 25 * (n : ℝ)) - 16 * (n : ℝ) := by
        linarith
    _ < (n : ℝ) ^ 2 * alphaEdge p +
          3 * (n : ℝ) ^ 2 * (Real.sqrt 2 / 2 * (n : ℝ) ^ (-(β / 2))) * (n : ℝ) ^ (-γ) -
          16 * (n : ℝ) := by linarith
    _ ≤ (n : ℝ) ^ 2 * alphaEdge p +
          3 * (n : ℝ) ^ 2 * Real.sqrt (alphaEdge p / 2) * (n : ℝ) ^ (-γ) +
          9 / 8 * (n : ℝ) ^ 2 * ((n : ℝ) ^ (-γ)) ^ 2 - 16 * (n : ℝ) := by linarith
    _ = 2 * ((n : ℝ) * r) ^ 2 - 16 * (n : ℝ) := by linarith
    _ ≤ 2 * ((n : ℝ) * r - 2) ^ 2 := hsq_shift
    _ ≤ 2 * ((n : ℝ) - 1 - (1 + ε) * (((n : ℝ) - 1) * alphaUp p)) ^ 2 := by linarith

/-- **Case 2 of Theorem 1** (`main.tex`, lines 401–466):
for any `0 < β < 1 / 2` and `0 < γ < 1 / 2 - β`, there exist `N₂ : ℕ` (`2 ≤ N₂`) and `D₂ > 0`
such that for all `n ≥ N₂` and all `p : Sym2 (Fin n) → unitInterval` satisfying Condition `(2.2)`
and `1 / 2 - (Real.log n) ^ 3 / (n : ℝ) < alphaUp p`,
`1 - exp(-D₂ * (log n)^2) - P(¬ G.Connected) ≤`
`P(G.EulerianExtendable ∧ G.eulerianExtensionNumber ≤ 3 * G.halfOddDegreeCount)`. -/
theorem linear_eulerianExtension_case_high_alphaUp {β γ : ℝ}
    (hβ_pos : 0 < β) (hβ_lt : β < 1 / 2) (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / 2 - β) :
    ∃ N₂ : ℕ, 2 ≤ N₂ ∧ ∃ D₂ : ℝ, 0 < D₂ ∧
      ∀ n : ℕ, N₂ ≤ n → ∀ p : Sym2 (Fin n) → unitInterval,
        (n : ℝ) ^ (-β) ≤ alphaLow p →
        alphaUp p ≤ max (1 / 2) (1 - Real.sqrt (alphaEdge p / 2)) - (n : ℝ) ^ (-γ) →
        1 / 2 - (Real.log (n : ℝ)) ^ 3 / (n : ℝ) < alphaUp p →
          1 - Real.exp (-D₂ * (Real.log (n : ℝ)) ^ 2) -
              (inhomogeneousRandomMeasure (Fin n) p).real
                {G : SimpleGraph (Fin n) | ¬ G.Connected} ≤
            (inhomogeneousRandomMeasure (Fin n) p).real
              {G : SimpleGraph (Fin n) |
                G.EulerianExtendable ∧
                  G.eulerianExtensionNumber ≤
                    3 * @SimpleGraph.halfOddDegreeCount (Fin n) _ G (Classical.decRel G.Adj)} := by
  classical
  let ζ : ℝ := (1 + 2 * γ) / 4
  have hζ_pos : 0 < ζ := by dsimp only [ζ]; linarith
  have hc1 : 0 < 1 - β - 2 * ζ := by dsimp only [ζ]; linarith
  have hc2 : 0 < 1 - β := by linarith only [hβ_lt]
  have hc3 : 0 < 1 - 2 * ζ := by dsimp only [ζ]; linarith
  have hc4 : 0 < ζ - γ := by dsimp only [ζ]; linarith
  have hc5 : 0 < 1 - γ := by linarith
  have hc6 : 0 < ζ - (γ + β / 2) := by dsimp only [ζ]; linarith
  have hc7 : 0 < 1 - (γ + β / 2) := by linarith
  have hrt2_eighth : (0 : ℝ) < Real.sqrt 2 / 8 := by positivity
  have hev_all : ∀ᶠ n : ℕ in Filter.atTop,
      2 ≤ n ∧
      (2 : ℝ) ≤ Real.log (n : ℝ) ∧
      (n : ℝ) ^ (-(1 - β - 2 * ζ)) * (Real.log (n : ℝ)) ^ 2 ≤ 1 / 8 ∧
      (n : ℝ) ^ (-(1 - β)) * (Real.log (n : ℝ)) ^ 2 ≤ 1 / 4 ∧
      (n : ℝ) ^ (-(1 - 2 * ζ)) ≤ 1 / 8 ∧
      (n : ℝ) ^ (-(ζ - γ)) ≤ 1 / 4 ∧
      (n : ℝ) ^ (-(1 - γ)) * (Real.log (n : ℝ)) ^ 3 ≤ 1 / 4 ∧
      (n : ℝ) ^ (-(ζ - (γ + β / 2))) ≤ Real.sqrt 2 / 8 ∧
      (n : ℝ) ^ (-(1 - (γ + β / 2))) ≤ 1 / 50 ∧
      (n : ℝ) * Real.exp (-((Real.log (n : ℝ)) ^ 2)) ≤
        Real.exp (-(1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop 2, eventually_log_ge 2,
      eventually_rpow_mul_log_pow_le_pos hc1 2 (by norm_num : (0 : ℝ) < 1 / 8),
      eventually_rpow_mul_log_pow_le_pos hc2 2 (by norm_num : (0 : ℝ) < 1 / 4),
      eventually_rpow_mul_log_pow_le_pos hc3 0 (by norm_num : (0 : ℝ) < 1 / 8),
      eventually_rpow_mul_log_pow_le_pos hc4 0 (by norm_num : (0 : ℝ) < 1 / 4),
      eventually_rpow_mul_log_pow_le_pos hc5 3 (by norm_num : (0 : ℝ) < 1 / 4),
      eventually_rpow_mul_log_pow_le_pos hc6 0 hrt2_eighth,
      eventually_rpow_mul_log_pow_le_pos hc7 0 (by norm_num : (0 : ℝ) < 1 / 50),
      eventually_exp_log_sq_dom 1 (1 / 2) (by norm_num) 1] with
      n hn2 hlog h1 h2 h3 h4 h5 h6 h7 h8
    simp only [pow_zero, mul_one, pow_one, neg_one_mul] at h3 h4 h6 h7 h8
    exact ⟨hn2, hlog, h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N₂, hN₂⟩ := hev_all
  refine ⟨N₂, (hN₂ N₂ le_rfl).1, 1 / 4, by norm_num, fun n hn p hlow hup hgt_half ↦ ?_⟩
  obtain ⟨hn2, hlog2, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hN₂ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn1_ge_half : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
  let ε : ℝ := (n : ℝ) ^ (-ζ)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hn_pos (-ζ)
  have hε_le_one : ε ≤ 1 := by
    dsimp only [ε]
    rw [Real.rpow_neg hn_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hζ_pos.le)
  have hε_sq : ε ^ 2 = (n : ℝ) ^ (-(2 * ζ)) := by
    dsimp only [ε]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have hrate1 : (Real.log (n : ℝ)) ^ 2 ≤ ε ^ 2 / 4 * (((n : ℝ) - 1) * alphaLow p) := by
    have hlow_nn : 0 ≤ (n : ℝ) ^ (-β) := Real.rpow_nonneg hn_pos.le (-β)
    have hprod1 : ((n : ℝ) / 2) * (n : ℝ) ^ (-β) ≤ ((n : ℝ) - 1) * alphaLow p :=
      mul_le_mul hn1_ge_half hlow hlow_nn (by linarith)
    have hprod2 : (1 / 8 : ℝ) * (n : ℝ) ^ (1 - β - 2 * ζ) ≤
        ε ^ 2 / 4 * (((n : ℝ) - 1) * alphaLow p) := by
      rw [hε_sq]
      have hrp : (n : ℝ) ^ (1 - β - 2 * ζ) =
          (n : ℝ) ^ (-(2 * ζ)) * ((n : ℝ) * (n : ℝ) ^ (-β)) := by
        conv_lhs => rw [show 1 - β - 2 * ζ = -(2 * ζ) + (1 + -β) by ring]
        rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.rpow_one]
      calc (1 / 8 : ℝ) * (n : ℝ) ^ (1 - β - 2 * ζ)
          = ((n : ℝ) ^ (-(2 * ζ)) / 4) * (((n : ℝ) / 2) * (n : ℝ) ^ (-β)) := by rw [hrp]; ring
        _ ≤ ((n : ℝ) ^ (-(2 * ζ)) / 4) * (((n : ℝ) - 1) * alphaLow p) :=
            mul_le_mul_of_nonneg_left hprod1 (by positivity)
    have hpow_pos : 0 < (n : ℝ) ^ (1 - β - 2 * ζ) := Real.rpow_pos_of_pos hn_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpow_pos.le
    have hcancel : (n : ℝ) ^ (-(1 - β - 2 * ζ)) * (Real.log (n : ℝ)) ^ 2 *
        (n : ℝ) ^ (1 - β - 2 * ζ) = (Real.log (n : ℝ)) ^ 2 := by
      rw [mul_right_comm, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    linarith
  have hrate2 : (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n.choose 2 : ℝ) * alphaLow p := by
    have h2c : (n : ℝ) * ((n : ℝ) - 1) = 2 * (n.choose 2 : ℝ) := by
      have hnat : n * (n - 1) = 2 * n.choose 2 := by
        rw [Nat.choose_two_right,
          Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))]
      have hcast : ((n * (n - 1) : ℕ) : ℝ) = ((2 * n.choose 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] using hcast
    have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by nlinarith
    have hlow_nn : 0 ≤ (n : ℝ) ^ (-β) := Real.rpow_nonneg hn_pos.le (-β)
    have hprod : ((n : ℝ) ^ 2 / 4) * (n : ℝ) ^ (-β) ≤ (n.choose 2 : ℝ) * alphaLow p :=
      mul_le_mul hchoose_ge hlow hlow_nn (by positivity)
    have hpow_pos : 0 < (n : ℝ) ^ (1 - β) := Real.rpow_pos_of_pos hn_pos _
    have hmul := mul_le_mul_of_nonneg_right h2 hpow_pos.le
    have hcancel : (n : ℝ) ^ (-(1 - β)) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (1 - β) =
        (Real.log (n : ℝ)) ^ 2 := by
      rw [mul_right_comm, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hrp : (n : ℝ) ^ (1 - β) = (n : ℝ) * (n : ℝ) ^ (-β) := by
      conv_lhs => rw [show 1 - β = 1 + -β by ring]
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    have hmul_n : (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ ((n : ℝ) ^ 2 / 4) * (n : ℝ) ^ (-β) := by
      nlinarith
    linarith
  have hε_sq_n : 8 ≤ ε ^ 2 * (n : ℝ) := by
    rw [hε_sq]
    have hpow_pos : 0 < (n : ℝ) ^ (1 - 2 * ζ) := Real.rpow_pos_of_pos hn_pos _
    have hmul := mul_le_mul_of_nonneg_right h3 hpow_pos.le
    have hcancel : (n : ℝ) ^ (-(1 - 2 * ζ)) * (n : ℝ) ^ (1 - 2 * ζ) = 1 := by
      rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    have hprod_eq : (n : ℝ) ^ (-(2 * ζ)) * (n : ℝ) = (n : ℝ) ^ (1 - 2 * ζ) := by
      conv_rhs => rw [show 1 - 2 * ζ = -(2 * ζ) + 1 by ring]
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    linarith
  have hlog3_le : (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-γ) := by
    have hpow_pos : 0 < (n : ℝ) ^ (1 - γ) := Real.rpow_pos_of_pos hn_pos _
    have hmul := mul_le_mul_of_nonneg_right h5 hpow_pos.le
    have hcancel : (n : ℝ) ^ (-(1 - γ)) * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (1 - γ) =
        (Real.log (n : ℝ)) ^ 3 := by
      rw [mul_right_comm, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hprod_eq : (n : ℝ) ^ (-γ) * (n : ℝ) = (n : ℝ) ^ (1 - γ) := by
      conv_rhs => rw [show 1 - γ = -γ + 1 by ring]
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    rw [div_le_iff₀ hn_pos]
    linarith
  have hγ_le : (n : ℝ) ^ (-γ) ≤ 1 := by
    rw [Real.rpow_neg hn_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hγ_pos.le)
  have hmax_eq : max (1 / 2) (1 - Real.sqrt (alphaEdge p / 2)) =
      1 - Real.sqrt (alphaEdge p / 2) := by
    have hlt_max : (1 / 2 : ℝ) < max (1 / 2) (1 - Real.sqrt (alphaEdge p / 2)) := by
      have hγ_pos_r : 0 < (n : ℝ) ^ (-γ) := Real.rpow_pos_of_pos hn_pos (-γ)
      linarith
    rcases lt_max_iff.mp hlt_max with h | h
    · exact False.elim (lt_irrefl _ h)
    · exact max_eq_right h.le
  rw [hmax_eq] at hup
  have hε_gam : ε ≤ 1 / 4 * (n : ℝ) ^ (-γ) := by
    dsimp only [ε]
    have hpow_pos : 0 < (n : ℝ) ^ (-γ) := Real.rpow_pos_of_pos hn_pos (-γ)
    have hmul := mul_le_mul_of_nonneg_right h4 hpow_pos.le
    have hprod : (n : ℝ) ^ (-(ζ - γ)) * (n : ℝ) ^ (-γ) = (n : ℝ) ^ (-ζ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    linarith
  have h_one_le : (1 : ℝ) ≤ (n : ℝ) * (1 / 4 * (n : ℝ) ^ (-γ)) := by
    have hlog_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
    have hmul_log := (div_le_iff₀ hn_pos).mp hlog3_le
    linarith
  have h_eps_dom : (n : ℝ) ^ 2 * ε ≤
      (n : ℝ) ^ 2 * (Real.sqrt 2 / 2 * (n : ℝ) ^ (-(β / 2))) * (n : ℝ) ^ (-γ) := by
    have hpow_pos : 0 < (n : ℝ) ^ (-(γ + β / 2)) := Real.rpow_pos_of_pos hn_pos _
    have hmul := mul_le_mul_of_nonneg_right h6 hpow_pos.le
    have hprod1 : (n : ℝ) ^ (-(ζ - (γ + β / 2))) * (n : ℝ) ^ (-(γ + β / 2)) = ε := by
      dsimp only [ε]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hprod2 : (n : ℝ) ^ (-(β / 2)) * (n : ℝ) ^ (-γ) = (n : ℝ) ^ (-(γ + β / 2)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [hprod1, ← hprod2] at hmul
    have hbase_nn : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ (-(β / 2)) * (n : ℝ) ^ (-γ)) := by positivity
    calc (n : ℝ) ^ 2 * ε
        ≤ (n : ℝ) ^ 2 * (Real.sqrt 2 / 8 * ((n : ℝ) ^ (-(β / 2)) * (n : ℝ) ^ (-γ))) :=
          mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
      _ = (Real.sqrt 2 / 8) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ (-(β / 2)) * (n : ℝ) ^ (-γ))) := by ring
      _ ≤ (Real.sqrt 2 / 2) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ (-(β / 2)) * (n : ℝ) ^ (-γ))) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg 2]) hbase_nn
      _ = (n : ℝ) ^ 2 * (Real.sqrt 2 / 2 * (n : ℝ) ^ (-(β / 2))) * (n : ℝ) ^ (-γ) := by ring
  have h_25n_dom : 25 * (n : ℝ) <
      (n : ℝ) ^ 2 * (Real.sqrt 2 / 2 * (n : ℝ) ^ (-(β / 2))) * (n : ℝ) ^ (-γ) := by
    have hpow_pos : 0 < (n : ℝ) ^ (1 - (γ + β / 2)) := Real.rpow_pos_of_pos hn_pos _
    have hmul := mul_le_mul_of_nonneg_right h7 hpow_pos.le
    have hcancel : (n : ℝ) ^ (-(1 - (γ + β / 2))) * (n : ℝ) ^ (1 - (γ + β / 2)) = 1 := by
      rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    rw [hcancel] at hmul
    have hprod_eq : (n : ℝ) ^ 2 * ((n : ℝ) ^ (-(β / 2)) * (n : ℝ) ^ (-γ)) =
        (n : ℝ) * (n : ℝ) ^ (1 - (γ + β / 2)) := by
      have h1 : (n : ℝ) ^ (-(β / 2)) * (n : ℝ) ^ (-γ) = (n : ℝ) ^ (-(γ + β / 2)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      conv_rhs => rw [show 1 - (γ + β / 2) = 1 + -(γ + β / 2) by ring]
      rw [h1, sq, mul_assoc, Real.rpow_add hn_pos, Real.rpow_one]
    have hrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hstep : 50 * (n : ℝ) ≤
        (n : ℝ) ^ 2 * ((n : ℝ) ^ (-(β / 2)) * (n : ℝ) ^ (-γ)) := by
      rw [hprod_eq]
      have h50 : (50 : ℝ) ≤ (n : ℝ) ^ (1 - (γ + β / 2)) := by linarith
      calc 50 * (n : ℝ)
          ≤ (n : ℝ) ^ (1 - (γ + β / 2)) * (n : ℝ) := mul_le_mul_of_nonneg_right h50 hn_pos.le
        _ = (n : ℝ) * (n : ℝ) ^ (1 - (γ + β / 2)) := mul_comm _ _
    have hbase_pos : 0 < (n : ℝ) ^ 2 * ((n : ℝ) ^ (-(β / 2)) * (n : ℝ) ^ (-γ)) := by positivity
    calc 25 * (n : ℝ)
        = (1 / 2 : ℝ) * (50 * (n : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ (-(β / 2)) * (n : ℝ) ^ (-γ))) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ < (Real.sqrt 2 / 2) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ (-(β / 2)) * (n : ℝ) ^ (-γ))) :=
          mul_lt_mul_of_pos_right (by linarith) hbase_pos
      _ = (n : ℝ) ^ 2 * (Real.sqrt 2 / 2 * (n : ℝ) ^ (-(β / 2))) * (n : ℝ) ^ (-γ) := by ring
  obtain ⟨hd_le, h_quad_good⟩ :=
    case_high_alphaUp_quad_margin hn2 p hε_pos.le hlow hup hγ_le hε_gam h_one_le h_eps_dom h_25n_dom
  have hEgood_exp :=
    case_high_alphaUp_e_good_bound hn2 p hε_pos.le hε_le_one hlog2 hrate1 hrate2 hε_sq_n h8
  let d_max : ℝ := (1 + ε) * (((n : ℝ) - 1) * alphaUp p)
  let m_max : ℝ := (1 + ε) * ((n.choose 2 : ℝ) * alphaEdge p)
  let E_good : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) |
      (∀ u : Fin n, ((G.neighborSet u).ncard : ℝ) ≤ d_max) ∧ (G.edgeSet.ncard : ℝ) ≤ m_max}
  let A : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) |
      G.EulerianExtendable ∧
        G.eulerianExtensionNumber ≤
          3 * @SimpleGraph.halfOddDegreeCount (Fin n) _ G (Classical.decRel G.Adj)}
  have hsub : E_good ∩ {G : SimpleGraph (Fin n) | G.Connected} ⊆ A := by
    rintro G ⟨⟨hG_deg, hG_edge⟩, hG_conn⟩
    refine exists_isEulerianExtension_of_good_bounds G hG_conn hd_le
      (fun u ↦ ?_) hG_edge h_quad_good
    have hdeg_ncard : ((G.neighborSet u).ncard : ℝ) = (G.degree u : ℝ) := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      exact_mod_cast G.card_neighborSet_eq_degree u
    rw [← hdeg_ncard]
    exact hG_deg u
  have hmeas := measureReal_compl_sub_le_of_subset
    (P := inhomogeneousRandomMeasure (Fin n) p) (Set.toFinite A).measurableSet hsub
  change (inhomogeneousRandomMeasure (Fin n) p).real E_goodᶜ ≤ _ at hEgood_exp
  have hC_compl : ({G : SimpleGraph (Fin n) | G.Connected})ᶜ =
      {G : SimpleGraph (Fin n) | ¬ G.Connected} := rfl
  rw [hC_compl] at hmeas
  linarith

/-- **Main Theorem 1** (`main.tex`, Theorem 1 `\label{thm_main}`,
Equations `(2.2)`–`(2.3)`): for any constants `0 < β < 1 / 2` and `0 < γ < 1 / 2 - β`, there
exist `N₀ : ℕ` and `D > 0` such that for all `n ≥ N₀` and every inhomogeneous edge-probability
profile `p : Sym2 (Fin n) → unitInterval` satisfying
`(n : ℝ) ^ (-β) ≤ alphaLow p` and
`alphaUp p ≤ max (1 / 2) (1 - Real.sqrt (alphaEdge p / 2)) - (n : ℝ) ^ (-γ)`,
the inhomogeneous random graph `G ~ inhomogeneousRandomMeasure (Fin n) p` satisfies
`1 - exp(-D * (log n)^2) - P(¬ G.Connected) ≤`
`P(G.EulerianExtendable ∧ G.eulerianExtensionNumber ≤ 3 * G.halfOddDegreeCount)`. -/
theorem linear_eulerianExtension_inhomogeneousRandomGraph {β γ : ℝ}
    (hβ_pos : 0 < β) (hβ_lt : β < 1 / 2) (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / 2 - β) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∃ D : ℝ, 0 < D ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ p : Sym2 (Fin n) → unitInterval,
        (n : ℝ) ^ (-β) ≤ alphaLow p →
        alphaUp p ≤ max (1 / 2) (1 - Real.sqrt (alphaEdge p / 2)) - (n : ℝ) ^ (-γ) →
          1 - Real.exp (-D * (Real.log (n : ℝ)) ^ 2) -
              (inhomogeneousRandomMeasure (Fin n) p).real
                {G : SimpleGraph (Fin n) | ¬ G.Connected} ≤
            (inhomogeneousRandomMeasure (Fin n) p).real
              {G : SimpleGraph (Fin n) |
                G.EulerianExtendable ∧
                  G.eulerianExtensionNumber ≤
                    3 * @SimpleGraph.halfOddDegreeCount (Fin n) _ G (Classical.decRel G.Adj)} := by
  classical
  obtain ⟨N₁, hN₁_ge2, hcase1⟩ := linear_eulerianExtension_case_low_alphaUp
  obtain ⟨N₂, _, D₂, hD₂_pos, hcase2⟩ :=
    linear_eulerianExtension_case_high_alphaUp hβ_pos hβ_lt hγ_pos hγ_lt
  refine ⟨max N₁ N₂, le_trans hN₁_ge2 (le_max_left N₁ N₂), min (1 / 5) D₂,
    lt_min (by norm_num) hD₂_pos, fun n hn p hlow hup ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right N₁ N₂) hn
  have hD_le_fifth : min (1 / 5) D₂ ≤ 1 / 5 := min_le_left _ _
  have hD_le_D₂ : min (1 / 5) D₂ ≤ D₂ := min_le_right _ _
  have hlogsq_nn : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
  rcases le_or_gt (alphaUp p) (1 / 2 - (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) with hlow_up | hhigh_up
  · have h1 := hcase1 n hn1 p hlow_up
    have hmon : (inhomogeneousRandomMeasure (Fin n) p).real
          {G : SimpleGraph (Fin n) |
            G.EulerianExtendable ∧
              G.eulerianExtensionNumber ≤
                2 * @SimpleGraph.halfOddDegreeCount (Fin n) _ G (Classical.decRel G.Adj)} ≤
        (inhomogeneousRandomMeasure (Fin n) p).real
          {G : SimpleGraph (Fin n) |
            G.EulerianExtendable ∧
              G.eulerianExtensionNumber ≤
                3 * @SimpleGraph.halfOddDegreeCount (Fin n) _ G (Classical.decRel G.Adj)} :=
      measureReal_mono (fun _ ⟨hex, h2le⟩ ↦ ⟨hex, by omega⟩) (measure_ne_top _ _)
    have hexp_mon : Real.exp (-((Real.log (n : ℝ)) ^ 2) / 5) ≤
        Real.exp (-min (1 / 5) D₂ * (Real.log (n : ℝ)) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have : min (1 / 5) D₂ * (Real.log (n : ℝ)) ^ 2 ≤ (1 / 5 : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hD_le_fifth hlogsq_nn
      linarith
    linarith
  · have h2 := hcase2 n hn2 p hlow hup hhigh_up
    have hexp_mon : Real.exp (-D₂ * (Real.log (n : ℝ)) ^ 2) ≤
        Real.exp (-min (1 / 5) D₂ * (Real.log (n : ℝ)) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have : min (1 / 5) D₂ * (Real.log (n : ℝ)) ^ 2 ≤ D₂ * (Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hD_le_D₂ hlogsq_nn
      linarith
    linarith

/-! ### 4. Section 2 Example Instantiation Corollary -/

/-- **Section 2 Example Corollary** (`main.tex`, line 357):
for every pair of constants `(a, b)` in `[0, 1]` satisfying `0 < b < 1 / 2` and
`b < a < 1 - √(b / 2)`, there exists `D > 0` such that for all sufficiently large `n`, the
explicit inhomogeneous random graph
`G ~ inhomogeneousRandomMeasure (Fin n) (exampleEdgeProb n a b)` has a linear Eulerian extension
with probability at least `1 - exp(-D * (log n)^2) - (1 - a)^(n - 1)` (which converges to `1` as
`n → ∞`). -/
theorem exampleEdgeProb_linear_eulerianExtension {a b : unitInterval}
    (hb0 : 0 < (b : ℝ)) (hb_half : (b : ℝ) < 1 / 2) (hba : (b : ℝ) < (a : ℝ))
    (ha_lt : (a : ℝ) < 1 - Real.sqrt ((b : ℝ) / 2)) :
    ∃ D : ℝ, 0 < D ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        1 - Real.exp (-D * (Real.log (n : ℝ)) ^ 2) - (1 - (a : ℝ)) ^ (n - 1) ≤
          (inhomogeneousRandomMeasure (Fin n) (exampleEdgeProb n a b)).real
            {G : SimpleGraph (Fin n) |
              G.EulerianExtendable ∧
                G.eulerianExtensionNumber ≤
                  3 * @SimpleGraph.halfOddDegreeCount (Fin n) _ G (Classical.decRel G.Adj)} := by
  classical
  obtain ⟨N₀, hN₀, D, hD_pos, hmain⟩ :=
    linear_eulerianExtension_inhomogeneousRandomGraph (β := 1 / 4) (γ := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨D, hD_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N₀,
    exampleEdgeProb_eventually_satisfies_alpha_cond hb0 hb_half hba ha_lt] with n hn ⟨hlow, hup⟩
  have hn2 : 2 ≤ n := le_trans hN₀ hn
  have hm := hmain n hn (exampleEdgeProb n a b) hlow hup
  have hdisc := inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_le hn2 a b
  linarith

end CaseHighAlphaUpAndMain

end Papers.arxiv_2305_07137
