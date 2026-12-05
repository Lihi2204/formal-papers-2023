module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Jiang Zhu, "Communication-Efficient
   Distributed Graph Clustering and Sparsification under Duplication Models", arXiv:2302.09652,
   https://arxiv.org/abs/2302.09652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09652.Defs
public import Papers.arxiv_2302_09652.WeightedSpanners
public import Papers.arxiv_2302_09652.MatrixAnalysis
public import Papers.arxiv_2302_09652.MatrixChernoff
public import Papers.arxiv_2302_09652.ResistanceAndBundles
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Event
public import Cslib.Probability.PMF

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Step Light Spectral Sparsification (`alg:light`, `eq:ftss`)

This module formalizes the single-iteration `Light-SS` spectral sparsification step
(`main.tex:313–365`, `630–673`), together with formalization-note counterexamples to literal
formulas in `alg:light` and `thm:distributed`, the repaired conditional uniform sampling formula
under i.i.d. edge duplication, and the spectral composition / telescoping inequalities needed by
`SpectralSparsification.lean`.

## Main results

* `Papers.arxiv_2302_09652.alg_light_iter2_counterexample`
* `Papers.arxiv_2302_09652.alg_light_small_r_no_solution`
* `Papers.arxiv_2302_09652.thm_distributed_rho_log_counterexample`
* `Papers.arxiv_2302_09652.alg_light_floor_zero_counterexample`
* `Papers.arxiv_2302_09652.repairedSampleProb_mem_Ioo`
* `Papers.arxiv_2302_09652.repairedSampleProb_cond_eq`
* `Papers.arxiv_2302_09652.lightSS_spectral_approx`
* `Papers.arxiv_2302_09652.isSpectralSparsifier_mul`
* `Papers.arxiv_2302_09652.telescoping_spectral_bounds`
-/

public section

namespace Papers.arxiv_2302_09652

open Finset Matrix SimpleGraph Cslib.Probability
open scoped BigOperators

/-! ### 1. Formalization-Note Counterexamples to Literal `alg:light` and `thm:distributed` -/

section FormalizationNoteWitnesses

/-- **Formalization note witness (`alg:light`, `main.tex:319, 339`)**: if `p₁, r` satisfy the
literal equation `1 - (1 - p₁ * r) ^ s = 1 / 4` and the updated probability is set to
`r' = p₁ * r`, then `p₂ = 1` solves `1 - (1 - p₂ * r') ^ s = 1 / 4`, so iteration 2 performs zero
subsampling. -/
theorem alg_light_iter2_counterexample (s : ℕ) (r p₁ : ℝ)
    (h1 : 1 - (1 - p₁ * r) ^ s = 1 / 4) :
    let r' := p₁ * r
    1 - (1 - 1 * r') ^ s = 1 / 4 := by
  simpa using h1

/-- **Formalization note witness (`alg:light`, `main.tex:339`)**: when `1 - (1 - r)^s < 1 / 4`
(e.g. `s = 1`, `r = 1 / 8`), there is no sampling probability `p ∈ [0, 1]` satisfying the literal
equation `1 - (1 - p * r) ^ s = 1 / 4`. -/
theorem alg_light_small_r_no_solution :
    ¬ ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 1 - (1 - p * (1 / 8 : ℝ)) ^ 1 = 1 / 4 := by
  rintro ⟨p, _, hp1, heq⟩
  simp only [pow_one] at heq
  linarith

/-- **Formalization note witness (`thm:distributed`, `main.tex:375`)**: on the complete graph `K_n`
with `m = n * (n - 1) / 2` edges, choosing `0 < ρ ≤ C * log n` leaves
`m / ρ ≥ n * (n - 1) / (2 * C * log n)` (which is `Ω(n^2 / log n)` rather than `O~(n)`). -/
theorem thm_distributed_rho_log_counterexample {n : ℕ} {C ρ : ℝ}
    (hn : 2 ≤ n) (hC : 0 < C) (hρ0 : 0 < ρ) (hρ : ρ ≤ C * Real.log n) :
    ((n : ℝ) * ((n : ℝ) - 1)) / (2 * C * Real.log n) ≤
      ((n : ℝ) * ((n : ℝ) - 1) / 2) / ρ := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hnum : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have hdiv := div_le_div_of_nonneg_left hnum hρ0 hρ
  have heq : ((n : ℝ) * ((n : ℝ) - 1) / 2) / (C * Real.log n) =
      ((n : ℝ) * ((n : ℝ) - 1)) / (2 * C * Real.log n) := by
    field_simp [hC.ne', hlog.ne']
  linarith

/-- **Formalization note witness (`main.tex:641`)**: for `0 < ε ≤ 1` and `n ≥ 2`, the literal
floor `⌊ε^2 / (6 * log n)⌋` equals `0` (so its reciprocal is undefined); the intended split of
`L_J` uses `K = ⌈6 * log n / ε^2⌉` equal pieces `L_J / K`. -/
theorem alg_light_floor_zero_counterexample {n : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Nat.floor (ε ^ 2 / (6 * Real.log n)) = 0 := by
  refine Nat.floor_eq_zero.mpr ?_
  have hlog_ge : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [h1]
        have he := Real.exp_one_lt_d9
        linarith
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlt : Real.exp (1 / 2 : ℝ) < (n : ℝ) := lt_of_lt_of_le hexp h2
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos _) hlt
  have hden : 0 < 6 * Real.log (n : ℝ) := by linarith
  rw [div_lt_one hden]
  nlinarith

end FormalizationNoteWitnesses

/-! ### 2. Repaired Conditional Uniform Sampling under i.i.d. Edge Duplication -/

section RepairedConditionalSampling

/-- Repaired per-site sampling probability solving the conditional retention equation
`(1 - (1 - p * r)^s) / (1 - (1 - r)^s) = q` for `s ≥ 1`, `r ∈ (0, 1]`, and `q ∈ (0, 1)`. -/
noncomputable def repairedSampleProb (s : ℕ) (r q : ℝ) : ℝ :=
  (1 - (1 - q * (1 - (1 - r) ^ s)) ^ ((s : ℝ)⁻¹)) / r

/-- For every `s ≥ 1`, `r ∈ (0, 1]`, and `q ∈ (0, 1)`, `repairedSampleProb s r q` lies strictly in
`(0, 1)`. -/
theorem repairedSampleProb_mem_Ioo {s : ℕ} {r q : ℝ}
    (hs : 1 ≤ s) (hr0 : 0 < r) (hr1 : r ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < repairedSampleProb s r q ∧ repairedSampleProb s r q < 1 := by
  set u := 1 - (1 - r) ^ s
  have h1mr_nn : 0 ≤ 1 - r := by linarith
  have h1mr_lt1 : 1 - r < 1 := by linarith
  have hpow_lt1 : (1 - r) ^ s < 1 := pow_lt_one₀ h1mr_nn h1mr_lt1 (by omega)
  have hpow_nn : 0 ≤ (1 - r) ^ s := pow_nonneg h1mr_nn s
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_le1 : u ≤ 1 := by dsimp only [u]; linarith
  have hqu_pos : 0 < q * u := mul_pos hq0 hu_pos
  have hqu_lt_u : q * u < u := by nlinarith
  have hbase_gt : (1 - r) ^ s < 1 - q * u := by dsimp only [u] at hqu_lt_u ⊢; linarith
  have hbase_lt1 : 1 - q * u < 1 := by linarith
  have hbase_pos : 0 < 1 - q * u := lt_of_le_of_lt hpow_nn hbase_gt
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hinv_pos : 0 < (s : ℝ)⁻¹ := inv_pos.mpr hs_pos
  have hroot_lt1 : (1 - q * u) ^ ((s : ℝ)⁻¹) < 1 :=
    Real.rpow_lt_one hbase_pos.le hbase_lt1 hinv_pos
  have hroot_gt : 1 - r < (1 - q * u) ^ ((s : ℝ)⁻¹) := by
    have hpow_eq : ((1 - r) ^ s) ^ ((s : ℝ)⁻¹) = 1 - r := by
      rw [← Real.rpow_natCast (1 - r) s, ← Real.rpow_mul h1mr_nn,
        mul_inv_cancel₀ hs_pos.ne', Real.rpow_one]
    rw [← hpow_eq]
    exact Real.rpow_lt_rpow hpow_nn hbase_gt hinv_pos
  unfold repairedSampleProb
  constructor
  · exact div_pos (by linarith) hr0
  · rw [div_lt_one hr0]
    linarith

/-- Exact conditional retention equation: with `p = repairedSampleProb s r q`,
`1 - (1 - p * r)^s = q * (1 - (1 - r)^s)`, so conditioned on an edge being present at `≥ 1`
site, it survives at `≥ 1` site with exact probability `q` (and its updated i.i.d. per-site
presence probability is `r' = p * r ∈ (0, r)`). -/
theorem repairedSampleProb_cond_eq {s : ℕ} {r q : ℝ}
    (hs : 1 ≤ s) (hr0 : 0 < r) (hr1 : r ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    1 - (1 - repairedSampleProb s r q * r) ^ s = q * (1 - (1 - r) ^ s) := by
  have hpr : repairedSampleProb s r q * r =
      1 - (1 - q * (1 - (1 - r) ^ s)) ^ ((s : ℝ)⁻¹) := by
    unfold repairedSampleProb
    exact div_mul_cancel₀ _ hr0.ne'
  rw [hpr, sub_sub_cancel]
  have h1mr_nn : 0 ≤ 1 - r := by linarith
  have hpow_nn : 0 ≤ (1 - r) ^ s := pow_nonneg h1mr_nn s
  have hbase_nn : 0 ≤ 1 - q * (1 - (1 - r) ^ s) := by
    have h1 : (1 - r) ^ s ≤ 1 := pow_le_one₀ h1mr_nn (by linarith)
    nlinarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hpow : ((1 - q * (1 - (1 - r) ^ s)) ^ ((s : ℝ)⁻¹)) ^ s =
      1 - q * (1 - (1 - r) ^ s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn,
      inv_mul_cancel₀ hs_pos.ne', Real.rpow_one]
  rw [hpow]
  ring

end RepairedConditionalSampling

/-! ### 3. Single-Iteration `Light-SS` Spectral Approximation (`eq:ftss`, `main.tex:630–673`) -/

section LightSSStep

/-- Uniform quarter-coin probability measure on `Fin 4` (giving exact probability `1 / 4` to `0`
and `3 / 4` to nonzero values). -/
noncomputable def quarterCoinPMF : PMF (Fin 4) :=
  PMF.uniformOfFintype (Fin 4)

/-- Real probability weight of each outcome under `quarterCoinPMF` is `1 / 4`. -/
theorem quarterCoinPMF_toReal (c : Fin 4) : (quarterCoinPMF c).toReal = (1 / 4 : ℝ) := by
  simp [quarterCoinPMF, PMF.uniformOfFintype_apply]

/-- One step of `Light-SS` on weighted graph `G` with retained subgraph `J` and edge-retention
coins `coin : Sym2 (Fin n) → Fin 4`: edges in `J` retain their weight in `G`, while non-spanner
edges `e ∉ J` are kept with weight `4 * G.weight` iff `coin e = 0`. -/
noncomputable def lightSSGraph {n : ℕ} (G : WeightedGraph (Fin n)) (J : SimpleGraph (Fin n))
    (coin : Sym2 (Fin n) → Fin 4) : WeightedGraph (Fin n) where
  weight u v := by
    classical
    exact if J.Adj u v then G.weight u v
      else if coin s(u, v) = 0 then 4 * G.weight u v else 0
  weight_nonneg u v := by
    classical
    split_ifs
    · exact G.weight_nonneg u v
    · exact mul_nonneg (by norm_num) (G.weight_nonneg u v)
    · exact le_rfl
  weight_symm u v := by
    classical
    simp only [J.adj_comm, Sym2.eq_swap, G.weight_symm]
  weight_self v := by
    classical
    simp [G.weight_self]

/-- Weight formula for `lightSSGraph`. -/
theorem lightSSGraph_weight {n : ℕ} (G : WeightedGraph (Fin n)) (J : SimpleGraph (Fin n))
    (coin : Sym2 (Fin n) → Fin 4) (u v : Fin n) :
    (lightSSGraph G J coin).weight u v =
      @ite _ (J.Adj u v) (Classical.propDecidable _) (G.weight u v)
        (if coin s(u, v) = 0 then 4 * G.weight u v else 0) := by rfl

/-- Support of `lightSSGraph G J coin` is always a subgraph of `G.supportGraph`. -/
theorem lightSSGraph_support_le {n : ℕ} (G : WeightedGraph (Fin n)) (J : SimpleGraph (Fin n))
    (coin : Sym2 (Fin n) → Fin 4) :
    (lightSSGraph G J coin).supportGraph ≤ G.supportGraph := by
  classical
  intro u v huv
  rw [WeightedGraph.supportGraph_adj, lightSSGraph_weight] at huv
  rw [WeightedGraph.supportGraph_adj]
  split_ifs at huv <;> linarith

private lemma symmetric_eq_of_quad_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hq : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) : A = B := by
  ext u v
  have hsymA : A v u = A u v := congrFun (congrFun hA.eq u) v
  have hsymB : B v u = B u v := congrFun (congrFun hB.eq u) v
  have hdiag : ∀ w : Fin n, A w w = B w w := fun w ↦ by
    have := hq (Pi.single w 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
  have hsum := hq (Pi.single u 1 + Pi.single v 1)
  have hexpand : ∀ M : Matrix (Fin n) (Fin n) ℝ, M v u = M u v →
      (Pi.single u (1 : ℝ) + Pi.single v 1) ⬝ᵥ (M *ᵥ (Pi.single u 1 + Pi.single v 1)) =
        M u u + 2 * M u v + M v v := by
    intro M hsym
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    have hsingle : ∀ a b : Fin n,
        (Pi.single a (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single b 1) = M a b := fun a b ↦ by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hsingle u u, hsingle u v, hsingle v u, hsingle v v, hsym]
    ring
  rw [hexpand A hsymA, hexpand B hsymB, hdiag u, hdiag v] at hsum
  linarith

private lemma combLaplacian_eq_restrict_add_edges {n : ℕ} (G : WeightedGraph (Fin n))
    (J : SimpleGraph (Fin n)) (eList : List (Fin n × Fin n))
    (he_nodup : (eList.map fun uv ↦ s(uv.1, uv.2)).Nodup)
    (he_mem : ∀ e : Sym2 (Fin n), e ∈ eList.map (fun uv ↦ s(uv.1, uv.2)) ↔
      e ∈ (graphDiff G.supportGraph J).edgeSet) :
    G.combLaplacian =
      (restrictGraph G J).combLaplacian +
        ∑ i : Fin eList.length,
          (singleEdgeGraph (eList[i]).1 (eList[i]).2
            (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).combLaplacian := by
  classical
  have hwt_eq : ∀ u v : Fin n,
      G.weight u v =
        (restrictGraph G J).weight u v +
          ∑ i : Fin eList.length,
            (singleEdgeGraph (eList[i]).1 (eList[i]).2
              (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).weight u v := by
    intro u v
    rw [restrictGraph_weight]
    by_cases hJ : J.Adj u v
    · simp only [hJ, ↓reduceIte]
      have hsum0 : ∑ i : Fin eList.length,
          (singleEdgeGraph (eList[i]).1 (eList[i]).2
            (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).weight u v = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hmem_diff : s((eList[i.1]).1, (eList[i.1]).2) ∈ (graphDiff G.supportGraph J).edgeSet :=
          (he_mem _).mp (List.mem_map.mpr ⟨eList[i.1], List.getElem_mem i.2, rfl⟩)
        have hnot_eq : ¬ (s(u, v) = s((eList[i.1]).1, (eList[i.1]).2) ∧ u ≠ v) := by
          rintro ⟨heq, _⟩
          rw [← heq, SimpleGraph.mem_edgeSet, graphDiff_adj] at hmem_diff
          exact hmem_diff.2 hJ
        rw [singleEdgeGraph_weight]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot_eq
      linarith
    · simp only [hJ, ↓reduceIte, zero_add]
      by_cases hG : G.supportGraph.Adj u v
      · have hne : u ≠ v := G.supportGraph.ne_of_adj hG
        have hdiff : s(u, v) ∈ (graphDiff G.supportGraph J).edgeSet := by
          rw [SimpleGraph.mem_edgeSet, graphDiff_adj]; exact ⟨hG, hJ⟩
        obtain ⟨uv, huv_mem, huv_eq⟩ := List.mem_map.mp ((he_mem s(u, v)).mpr hdiff)
        obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem huv_mem
        let i₀ : Fin eList.length := ⟨idx, hidx_lt⟩
        have heq_i0 : s(u, v) = s((eList[i₀.1]).1, (eList[i₀.1]).2) := by
          change s(u, v) = s((eList[idx]).1, (eList[idx]).2)
          rw [hget]; exact huv_eq.symm
        rw [Finset.sum_eq_single i₀]
        · have hweq : G.weight (eList[i₀.1]).1 (eList[i₀.1]).2 = G.weight u v := by
            rcases Sym2.eq_iff.mp heq_i0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact G.weight_symm _ _
          have hcond : s(u, v) = s((eList[i₀]).1, (eList[i₀]).2) ∧ u ≠ v := ⟨heq_i0, hne⟩
          rw [singleEdgeGraph_weight, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
          exact hweq.symm
        · intro j _ hji
          have hne_sym : ¬ (s(u, v) = s((eList[j.1]).1, (eList[j.1]).2) ∧ u ≠ v) := by
            rintro ⟨hsame, _⟩
            have hsame' : s((eList[i₀.1]).1, (eList[i₀.1]).2) = s((eList[j.1]).1, (eList[j.1]).2) :=
              heq_i0.symm.trans hsame
            have hidx_eq : i₀.1 = j.1 := by
              have h1 := List.nodup_iff_injective_getElem.mp he_nodup
              have hmap := @h1 ⟨i₀.1, by simp⟩ ⟨j.1, by simp⟩ (by simpa using hsame')
              exact Fin.mk.inj hmap
            exact hji (Fin.ext hidx_eq.symm)
          rw [singleEdgeGraph_weight]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hne_sym
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · have h0 : G.weight u v = 0 := G.weight_eq_zero_of_not_adj hG
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hmem_diff : s((eList[i.1]).1, (eList[i.1]).2) ∈ (graphDiff G.supportGraph J).edgeSet :=
          (he_mem _).mp (List.mem_map.mpr ⟨eList[i.1], List.getElem_mem i.2, rfl⟩)
        have hnot_eq : ¬ (s(u, v) = s((eList[i.1]).1, (eList[i.1]).2) ∧ u ≠ v) := by
          rintro ⟨heq, _⟩
          rw [← heq, SimpleGraph.mem_edgeSet, graphDiff_adj] at hmem_diff
          exact hG hmem_diff.1
        rw [singleEdgeGraph_weight]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot_eq
  have hquad : ∀ x : Fin n → ℝ,
      x ⬝ᵥ (G.combLaplacian *ᵥ x) =
        x ⬝ᵥ (((restrictGraph G J).combLaplacian +
          ∑ i : Fin eList.length,
            (singleEdgeGraph (eList[i]).1 (eList[i]).2
              (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).combLaplacian) *ᵥ x) := by
    intro x
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
    simp_rw [WeightedGraph.dotProduct_combLaplacian_mulVec]
    rw [← Finset.mul_sum, ← mul_add]
    congr 1
    have hswap : ∑ i : Fin eList.length, ∑ u : Fin n, ∑ v : Fin n,
        (singleEdgeGraph (eList[i]).1 (eList[i]).2
          (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).weight u v * (x u - x v) ^ 2 =
        ∑ u : Fin n, ∑ v : Fin n, ∑ i : Fin eList.length,
          (singleEdgeGraph (eList[i]).1 (eList[i]).2
            (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).weight u v *
              (x u - x v) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_mul, ← add_mul, hwt_eq u v]
  have hH2 : ((restrictGraph G J).combLaplacian +
      ∑ i : Fin eList.length,
        (singleEdgeGraph (eList[i]).1 (eList[i]).2
          (G.weight (eList[i]).1 (eList[i]).2)
          (G.weight_nonneg _ _)).combLaplacian).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
      (restrictGraph G J).isHermitian_combLaplacian.eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (WeightedGraph.isHermitian_combLaplacian _).eq
  exact symmetric_eq_of_quad_eq G.isHermitian_combLaplacian hH2 hquad

private lemma lightSSGraph_combLaplacian_eq {n : ℕ} (G : WeightedGraph (Fin n))
    (J : SimpleGraph (Fin n)) (coin : Sym2 (Fin n) → Fin 4)
    (eList : List (Fin n × Fin n))
    (he_nodup : (eList.map fun uv ↦ s(uv.1, uv.2)).Nodup)
    (he_mem : ∀ e : Sym2 (Fin n), e ∈ eList.map (fun uv ↦ s(uv.1, uv.2)) ↔
      e ∈ (graphDiff G.supportGraph J).edgeSet) :
    (lightSSGraph G J coin).combLaplacian =
      (restrictGraph G J).combLaplacian +
        ∑ i : Fin eList.length,
          if coin s((eList[i]).1, (eList[i]).2) = 0 then
            (4 : ℝ) • (singleEdgeGraph (eList[i]).1 (eList[i]).2
              (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).combLaplacian
          else 0 := by
  classical
  have hwt_eq : ∀ u v : Fin n,
      (lightSSGraph G J coin).weight u v =
        (restrictGraph G J).weight u v +
          ∑ i : Fin eList.length,
            if coin s((eList[i]).1, (eList[i]).2) = 0 then
              4 * (singleEdgeGraph (eList[i]).1 (eList[i]).2
                (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).weight u v
            else 0 := by
    intro u v
    rw [lightSSGraph_weight, restrictGraph_weight]
    by_cases hJ : J.Adj u v
    · simp only [hJ, ↓reduceIte]
      have hsum0 : ∑ i : Fin eList.length,
          (if coin s((eList[i]).1, (eList[i]).2) = 0 then
            4 * (singleEdgeGraph (eList[i]).1 (eList[i]).2
              (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).weight u v
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hmem_diff : s((eList[i]).1, (eList[i]).2) ∈ (graphDiff G.supportGraph J).edgeSet :=
          (he_mem _).mp (List.mem_map.mpr ⟨eList[i], List.getElem_mem i.2, rfl⟩)
        have hnot_eq : ¬ (s(u, v) = s((eList[i]).1, (eList[i]).2) ∧ u ≠ v) := by
          rintro ⟨heq, _⟩
          rw [← heq, SimpleGraph.mem_edgeSet, graphDiff_adj] at hmem_diff
          exact hmem_diff.2 hJ
        split_ifs
        · simp only [singleEdgeGraph_weight, hnot_eq, ↓reduceIte, mul_zero]
        · rfl
      linarith
    · simp only [hJ, ↓reduceIte, zero_add]
      by_cases hG : G.supportGraph.Adj u v
      · have hne : u ≠ v := G.supportGraph.ne_of_adj hG
        have hdiff : s(u, v) ∈ (graphDiff G.supportGraph J).edgeSet := by
          rw [SimpleGraph.mem_edgeSet, graphDiff_adj]; exact ⟨hG, hJ⟩
        obtain ⟨uv, huv_mem, huv_eq⟩ := List.mem_map.mp ((he_mem s(u, v)).mpr hdiff)
        obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem huv_mem
        let i₀ : Fin eList.length := ⟨idx, hidx_lt⟩
        have heq_i0 : s(u, v) = s((eList[i₀.1]).1, (eList[i₀.1]).2) := by
          change s(u, v) = s((eList[idx]).1, (eList[idx]).2)
          rw [hget]; exact huv_eq.symm
        rw [Finset.sum_eq_single i₀]
        · have hweq : G.weight (eList[i₀.1]).1 (eList[i₀.1]).2 = G.weight u v := by
            rcases Sym2.eq_iff.mp heq_i0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact G.weight_symm _ _
          have hc_eq : coin s((eList[i₀.1]).1, (eList[i₀.1]).2) = coin s(u, v) := by
            rw [← heq_i0]
          change _ = if coin s((eList[i₀.1]).1, (eList[i₀.1]).2) = 0 then
              4 * (singleEdgeGraph (eList[i₀.1]).1 (eList[i₀.1]).2
                (G.weight (eList[i₀.1]).1 (eList[i₀.1]).2) (G.weight_nonneg _ _)).weight u v
            else 0
          rw [hc_eq]
          by_cases hc : coin s(u, v) = 0
          · simp only [hc, ↓reduceIte]
            rw [singleEdgeGraph_weight, ite_eq_left_iff.mpr fun h ↦ absurd ⟨heq_i0, hne⟩ h, hweq]
          · simp [hc]
        · intro j _ hji
          have hne_sym : ¬ (s(u, v) = s((eList[j]).1, (eList[j]).2) ∧ u ≠ v) := by
            rintro ⟨hsame, _⟩
            have hsame' : s((eList[i₀.1]).1, (eList[i₀.1]).2) = s((eList[j.1]).1, (eList[j.1]).2) :=
              heq_i0.symm.trans hsame
            have hidx_eq : i₀.1 = j.1 := by
              have h1 := List.nodup_iff_injective_getElem.mp he_nodup
              have hmap := @h1 ⟨i₀.1, by simp⟩ ⟨j.1, by simp⟩ (by simpa using hsame')
              exact Fin.mk.inj hmap
            exact hji (Fin.ext hidx_eq.symm)
          split_ifs
          · simp only [singleEdgeGraph_weight, hne_sym, ↓reduceIte, mul_zero]
          · rfl
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · have h0 : G.weight u v = 0 := G.weight_eq_zero_of_not_adj hG
        rw [h0, mul_zero]
        have hzero : (if coin s(u, v) = 0 then (0 : ℝ) else 0) = 0 := by split_ifs <;> rfl
        rw [hzero]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hmem_diff : s((eList[i]).1, (eList[i]).2) ∈ (graphDiff G.supportGraph J).edgeSet :=
          (he_mem _).mp (List.mem_map.mpr ⟨eList[i], List.getElem_mem i.2, rfl⟩)
        have hnot_eq : ¬ (s(u, v) = s((eList[i]).1, (eList[i]).2) ∧ u ≠ v) := by
          rintro ⟨heq, _⟩
          rw [← heq, SimpleGraph.mem_edgeSet, graphDiff_adj] at hmem_diff
          exact hG hmem_diff.1
        split_ifs
        · simp only [singleEdgeGraph_weight, hnot_eq, ↓reduceIte, mul_zero]
        · rfl
  have hquad : ∀ x : Fin n → ℝ,
      x ⬝ᵥ ((lightSSGraph G J coin).combLaplacian *ᵥ x) =
        x ⬝ᵥ (((restrictGraph G J).combLaplacian +
          ∑ i : Fin eList.length,
            if coin s((eList[i]).1, (eList[i]).2) = 0 then
              (4 : ℝ) • (singleEdgeGraph (eList[i]).1 (eList[i]).2
                (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).combLaplacian
            else 0) *ᵥ x) := by
    intro x
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
    have hterm : ∀ i : Fin eList.length,
        x ⬝ᵥ ((if coin s((eList[i]).1, (eList[i]).2) = 0 then
            (4 : ℝ) • (singleEdgeGraph (eList[i]).1 (eList[i]).2
              (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).combLaplacian
          else 0) *ᵥ x) =
        (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if coin s((eList[i]).1, (eList[i]).2) = 0 then
            4 * (singleEdgeGraph (eList[i]).1 (eList[i]).2
              (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).weight u v
          else 0) * (x u - x v) ^ 2 := by
      intro i
      split_ifs
      · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          WeightedGraph.dotProduct_combLaplacian_mulVec]
        rw [← mul_assoc, mul_comm (4 : ℝ) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      · simp
    simp_rw [hterm]
    rw [WeightedGraph.dotProduct_combLaplacian_mulVec,
      WeightedGraph.dotProduct_combLaplacian_mulVec, ← Finset.mul_sum, ← mul_add]
    congr 1
    have hswap : ∑ i : Fin eList.length, ∑ u : Fin n, ∑ v : Fin n,
        (if coin s((eList[i]).1, (eList[i]).2) = 0 then
          4 * (singleEdgeGraph (eList[i]).1 (eList[i]).2
            (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).weight u v
        else 0) * (x u - x v) ^ 2 =
        ∑ u : Fin n, ∑ v : Fin n, ∑ i : Fin eList.length,
          (if coin s((eList[i]).1, (eList[i]).2) = 0 then
            4 * (singleEdgeGraph (eList[i]).1 (eList[i]).2
              (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).weight u v
          else 0) * (x u - x v) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_mul, ← add_mul, hwt_eq u v]
  have hH2 : ((restrictGraph G J).combLaplacian +
      ∑ i : Fin eList.length,
        if coin s((eList[i]).1, (eList[i]).2) = 0 then
          (4 : ℝ) • (singleEdgeGraph (eList[i]).1 (eList[i]).2
            (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).combLaplacian
        else 0).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
      (restrictGraph G J).isHermitian_combLaplacian.eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [Matrix.conjTranspose_smul, star_trivial, (WeightedGraph.isHermitian_combLaplacian _).eq]
    · simp
  exact symmetric_eq_of_quad_eq (lightSSGraph G J coin).isHermitian_combLaplacian hH2 hquad

/-- **Single-iteration `Light-SS` spectral approximation (`eq:ftss`, `main.tex:630–673`)**:
given a weighted graph `G` on `Fin n` and `t ≥ 1` pairwise edge-disjoint subgraphs
`J_0, …, J_{t-1} ≤ G.supportGraph` such that every unpeeled edge `(u, v)` has resistance distance
`≤ α / W(u, v)` in every `J_i` (`α > 0`), sampling every non-spanner edge independently with
probability `1 / 4` (weight scaled by `4`) produces a `(1 + ε)`-spectral sparsifier of `G` with
failure probability at most `2 * n * exp (-ε² * t / (12 * α))`. -/
theorem lightSS_spectral_approx {n t : ℕ} (ht : 0 < t)
    (G : WeightedGraph (Fin n)) (J : Fin t → SimpleGraph (Fin n))
    (hJ_le : ∀ i, J i ≤ G.supportGraph)
    (hJ_disj : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hdist : ∀ u v : Fin n, G.supportGraph.Adj u v → (∀ i : Fin t, ¬ (J i).Adj u v) →
      ∀ i : Fin t, (J i).Reachable u v ∧
        WeightedGraph.weightedDist (J i) (fun a b ↦ (G.weight a b)⁻¹) u v ≤
          α * (G.weight u v)⁻¹) :
    let J_union := ⨆ i : Fin t, J i
    let p := Cslib.Probability.PMF.pi (fun _ : Sym2 (Fin n) ↦ quarterCoinPMF)
    (p.toOuterMeasure
        {coin : Sym2 (Fin n) → Fin 4 |
          ¬ IsSpectralSparsifier G (lightSSGraph G J_union coin) ε}).toReal ≤
      2 * (n : ℝ) * Real.exp (-ε ^ 2 * (t : ℝ) / (12 * α)) := by
  classical
  intro J_union p
  set diffG := graphDiff G.supportGraph J_union
  let pairs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun u ↦ (List.finRange n).map fun v ↦ (u, v)
  let eList : List (Fin n × Fin n) :=
    pairs.filter fun uv ↦ decide (uv.1 < uv.2 ∧ diffG.Adj uv.1 uv.2)
  have hpairs_mem : ∀ u v : Fin n, (u, v) ∈ pairs := fun u v ↦ by
    simp [pairs]
  have he_nodup : (eList.map fun uv ↦ s(uv.1, uv.2)).Nodup := by
    have hnd : eList.Nodup := by
      refine List.Nodup.filter _ ?_
      refine List.nodup_flatMap.mpr
        ⟨fun u _ ↦ (List.nodup_finRange n).map (fun _ _ h ↦ by simpa using h), ?_⟩
      refine (List.nodup_finRange n).pairwise_of_forall_ne fun u _ v _ huv q hq1 hq2 ↦ ?_
      simp only [List.mem_map, List.mem_finRange, true_and] at hq1 hq2
      rcases hq1 with ⟨_, rfl⟩
      rcases hq2 with ⟨_, h⟩
      exact huv (Prod.mk.inj h).1.symm
    refine (List.nodup_map_iff_inj_on hnd).mpr fun a ha b hb heq ↦ ?_
    simp only [eList, List.mem_filter, decide_eq_true_eq] at ha hb
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have hlt1 : a.1 < a.2 := ha.2.1
      have hlt2 : b.1 < b.2 := hb.2.1
      rw [h1, h2] at hlt1
      exact lt_asymm hlt1 hlt2
  have he_mem : ∀ e : Sym2 (Fin n),
      e ∈ eList.map (fun uv ↦ s(uv.1, uv.2)) ↔ e ∈ diffG.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [List.mem_map, eList, List.mem_filter, decide_eq_true_eq, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨_, _, hab⟩, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hab.symm
      · intro huv
        rcases lt_or_gt_of_ne (diffG.ne_of_adj huv) with hlt | hgt
        · exact ⟨(u, v), ⟨hpairs_mem u v, hlt, huv⟩, rfl⟩
        · exact ⟨(v, u), ⟨hpairs_mem v u, hgt, huv.symm⟩, Sym2.eq_swap⟩
  set S : ℝ := 4 * α / (t : ℝ)
  have hS_pos : 0 < S := by positivity
  set K : ℕ := Nat.ceil (1 / S) + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_inv_le : (K : ℝ)⁻¹ ≤ S := by
    have h1 : 1 / S ≤ (K : ℝ) := by
      have hc : 1 / S ≤ (Nat.ceil (1 / S) : ℝ) := Nat.le_ceil _
      dsimp only [K]; push_cast; linarith
    rw [inv_le_comm₀ hK_pos hS_pos]
    simpa [one_div] using h1
  set m_non := eList.length
  let pMat : Fin (m_non + K) → PMF (Fin 4) := fun idx ↦
    if idx.1 < m_non then quarterCoinPMF else PMF.pure 0
  let Y : Fin (m_non + K) → Fin 4 → Matrix (Fin n) (Fin n) ℝ := fun idx c ↦
    if h : idx.1 < m_non then
      if c = 0 then
        (4 : ℝ) • (singleEdgeGraph (eList[idx.1]'h).1 (eList[idx.1]'h).2
          (G.weight (eList[idx.1]'h).1 (eList[idx.1]'h).2) (G.weight_nonneg _ _)).combLaplacian
      else 0
    else
      ((K : ℝ)⁻¹) • (restrictGraph G J_union).combLaplacian
  have hY_psd : ∀ idx c, (Y idx c).PosSemidef := by
    intro idx c
    dsimp only [Y]
    split_ifs
    · exact (WeightedGraph.posSemidef_combLaplacian _).smul (by norm_num)
    · exact Matrix.PosSemidef.zero
    · exact (WeightedGraph.posSemidef_combLaplacian _).smul (inv_nonneg.mpr hK_pos.le)
  have hY_ub : ∀ idx c, LoewnerLe (Y idx c) (S • G.combLaplacian) := by
    intro idx c
    dsimp only [Y]
    split_ifs with hlt hc
    · have hmem_diff : s((eList[idx.1]'hlt).1, (eList[idx.1]'hlt).2) ∈ diffG.edgeSet :=
        (he_mem _).mp (List.mem_map.mpr ⟨eList[idx.1]'hlt, List.getElem_mem hlt, rfl⟩)
      rw [SimpleGraph.mem_edgeSet, graphDiff_adj] at hmem_diff
      have hGadj : G.supportGraph.Adj (eList[idx.1]'hlt).1 (eList[idx.1]'hlt).2 := hmem_diff.1
      have hnotJ : ∀ i : Fin t, ¬ (J i).Adj (eList[idx.1]'hlt).1 (eList[idx.1]'hlt).2 :=
        fun i hi ↦ hmem_diff.2 (SimpleGraph.iSup_adj.mpr ⟨i, hi⟩)
      have h1 := singleEdge_loewner_le_of_tBundle ht J hJ_le hJ_disj hGadj hα
        (hdist _ _ hGadj hnotJ)
      have hH1 : ((4 : ℝ) • (singleEdgeGraph (eList[idx.1]'hlt).1 (eList[idx.1]'hlt).2
          (G.weight (eList[idx.1]'hlt).1 (eList[idx.1]'hlt).2)
          (G.weight_nonneg _ _)).combLaplacian).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
          (WeightedGraph.isHermitian_combLaplacian _).eq]
      have hH2 : (S • G.combLaplacian).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
          G.isHermitian_combLaplacian.eq]
      refine loewnerLe_of_quad_le hH1 hH2 fun x ↦ ?_
      have hq := h1.quad_le x
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
      have hS_eq : S = 4 * (α / (t : ℝ)) := by dsimp only [S]; ring
      rw [hS_eq]
      linarith
    · have hH2 : (S • G.combLaplacian).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
          G.isHermitian_combLaplacian.eq]
      refine loewnerLe_of_quad_le Matrix.isHermitian_zero hH2 fun x ↦ ?_
      simp only [Matrix.zero_mulVec, dotProduct_zero, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
      exact mul_nonneg hS_pos.le (G.dotProduct_combLaplacian_mulVec_nonneg x)
    · have hH1 : (((K : ℝ)⁻¹) • (restrictGraph G J_union).combLaplacian).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
          (restrictGraph G J_union).isHermitian_combLaplacian.eq]
      have hH2 : (S • G.combLaplacian).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
          G.isHermitian_combLaplacian.eq]
      refine loewnerLe_of_quad_le hH1 hH2 fun x ↦ ?_
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hres_le : x ⬝ᵥ ((restrictGraph G J_union).combLaplacian *ᵥ x) ≤
          x ⬝ᵥ (G.combLaplacian *ᵥ x) := by
        rw [WeightedGraph.dotProduct_combLaplacian_mulVec,
          WeightedGraph.dotProduct_combLaplacian_mulVec]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right
            (restrictGraph_weight_le G J_union u v) (sq_nonneg _)) (by norm_num)
      calc (K : ℝ)⁻¹ * (x ⬝ᵥ ((restrictGraph G J_union).combLaplacian *ᵥ x))
          ≤ S * (x ⬝ᵥ ((restrictGraph G J_union).combLaplacian *ᵥ x)) :=
            mul_le_mul_of_nonneg_right hK_inv_le
              ((restrictGraph G J_union).dotProduct_combLaplacian_mulVec_nonneg x)
        _ ≤ S * (x ⬝ᵥ (G.combLaplacian *ᵥ x)) :=
            mul_le_mul_of_nonneg_left hres_le hS_pos.le
  have hY_mean : ∑ idx : Fin (m_non + K), ∑ c : Fin 4, (pMat idx c).toReal • Y idx c =
      G.combLaplacian := by
    rw [Fin.sum_univ_add]
    have hpart1 : ∑ i : Fin m_non, ∑ c : Fin 4,
        (pMat (Fin.castAdd K i) c).toReal • Y (Fin.castAdd K i) c =
        ∑ i : Fin m_non, (singleEdgeGraph (eList[i]).1 (eList[i]).2
          (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).combLaplacian := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt : (Fin.castAdd K i).1 < m_non := i.2
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · simp only [pMat, Y, hlt, ↓reduceIte, ↓reduceDIte, quarterCoinPMF_toReal, smul_smul]
        norm_num
      · intro c _ hc0
        simp [Y, hc0]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpart2 : ∑ j : Fin K, ∑ c : Fin 4,
        (pMat (Fin.natAdd m_non j) c).toReal • Y (Fin.natAdd m_non j) c =
        (restrictGraph G J_union).combLaplacian := by
      have hterm : ∀ j : Fin K, ∑ c : Fin 4,
          (pMat (Fin.natAdd m_non j) c).toReal • Y (Fin.natAdd m_non j) c =
          ((K : ℝ)⁻¹) • (restrictGraph G J_union).combLaplacian := by
        intro j
        rw [Finset.sum_eq_single (0 : Fin 4)]
        · simp [pMat, Y]
        · intro c _ hc0
          simp [pMat, PMF.pure_apply, hc0]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hK_pos.ne', one_smul]
    rw [hpart1, hpart2, add_comm]
    exact (combLaplacian_eq_restrict_add_edges G J_union eList he_nodup he_mem).symm
  have hmcb := thm_mcb_two_sided pMat Y G.combLaplacian hS_pos hε0 hε1
    G.posSemidef_combLaplacian hY_psd hY_ub hY_mean
  rw [Fintype.card_fin] at hmcb
  -- Couple `coin : Sym2 (Fin n) → Fin 4` with `ω : Fin (m_non + K) → Fin 4` via `proj`.
  let proj : (Sym2 (Fin n) → Fin 4) → (Fin (m_non + K) → Fin 4) := fun coin idx ↦
    if h : idx.1 < m_non then coin s((eList[idx.1]'h).1, (eList[idx.1]'h).2) else 0
  have hsum_proj : ∀ coin : Sym2 (Fin n) → Fin 4,
      ∑ idx : Fin (m_non + K), Y idx (proj coin idx) =
        (lightSSGraph G J_union coin).combLaplacian := by
    intro coin
    rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin m_non, Y (Fin.castAdd K i) (proj coin (Fin.castAdd K i)) =
        ∑ i : Fin m_non,
          if coin s((eList[i]).1, (eList[i]).2) = 0 then
            (4 : ℝ) • (singleEdgeGraph (eList[i]).1 (eList[i]).2
              (G.weight (eList[i]).1 (eList[i]).2) (G.weight_nonneg _ _)).combLaplacian
          else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt : (Fin.castAdd K i).1 < m_non := i.2
      simp only [Y, proj, hlt, ↓reduceDIte]
      rfl
    have h2 : ∑ j : Fin K, Y (Fin.natAdd m_non j) (proj coin (Fin.natAdd m_non j)) =
        (restrictGraph G J_union).combLaplacian := by
      have hterm : ∀ j : Fin K, Y (Fin.natAdd m_non j) (proj coin (Fin.natAdd m_non j)) =
          ((K : ℝ)⁻¹) • (restrictGraph G J_union).combLaplacian := fun j ↦ by
        simp [Y]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hK_pos.ne', one_smul]
    rw [h1, h2, add_comm]
    exact (lightSSGraph_combLaplacian_eq G J_union coin eList he_nodup he_mem).symm
  have hpred_iff : ∀ coin : Sym2 (Fin n) → Fin 4,
      (¬ IsSpectralSparsifier G (lightSSGraph G J_union coin) ε) ↔
        ¬ (LoewnerLe ((1 - ε) • G.combLaplacian) (∑ idx, Y idx (proj coin idx)) ∧
          LoewnerLe (∑ idx, Y idx (proj coin idx)) ((1 + ε) • G.combLaplacian)) := by
    intro coin
    rw [hsum_proj coin, isSpectralSparsifier_iff_loewner]
    simp [lightSSGraph_support_le G J_union coin]
  have hprob_eq :
      (p.toOuterMeasure
          {coin : Sym2 (Fin n) → Fin 4 |
            ¬ IsSpectralSparsifier G (lightSSGraph G J_union coin) ε}).toReal =
        ((Cslib.Probability.PMF.pi pMat).toOuterMeasure
          {ω | ¬ (LoewnerLe ((1 - ε) • G.combLaplacian) (∑ idx, Y idx (ω idx)) ∧
            LoewnerLe (∑ idx, Y idx (ω idx)) ((1 + ε) • G.combLaplacian))}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hfib_sum : ∀ ω : Fin (m_non + K) → Fin 4,
        (∑ coin ∈ Finset.univ.filter (fun c ↦ proj c = ω), (p coin).toReal) =
          (Cslib.Probability.PMF.pi pMat ω).toReal := by
      intro ω
      by_cases htail0 : ∀ j : Fin K, ω (Fin.natAdd m_non j) = 0
      · have hp_val : ∀ coin, (p coin).toReal = (1 / 4 : ℝ) ^ Fintype.card (Sym2 (Fin n)) :=
          fun coin ↦ by simp [p, Cslib.Probability.PMF.pi_apply, quarterCoinPMF_toReal]
        have hpMat_val : (Cslib.Probability.PMF.pi pMat ω).toReal = (1 / 4 : ℝ) ^ m_non := by
          rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Fin.prod_univ_add]
          have h1 : ∏ i : Fin m_non, (pMat (Fin.castAdd K i) (ω (Fin.castAdd K i))).toReal =
              (1 / 4 : ℝ) ^ m_non := by
            have ht' : ∀ i : Fin m_non,
                (pMat (Fin.castAdd K i) (ω (Fin.castAdd K i))).toReal = (1 / 4 : ℝ) := fun i ↦ by
              simp [pMat, quarterCoinPMF_toReal]
            simp [ht']
          have h2 :
              ∏ j : Fin K, (pMat (Fin.natAdd m_non j) (ω (Fin.natAdd m_non j))).toReal = 1 := by
            refine Finset.prod_eq_one fun j _ ↦ ?_
            simp [pMat, htail0 j]
          rw [h1, h2, mul_one]
        let S_edges : Finset (Sym2 (Fin n)) := (eList.map fun uv ↦ s(uv.1, uv.2)).toFinset
        have hS_card : S_edges.card = m_non := by
          rw [List.toFinset_card_of_nodup he_nodup, List.length_map]
        have hfib_card : (Finset.univ.filter fun c ↦ proj c = ω).card =
            4 ^ (Fintype.card (Sym2 (Fin n)) - m_non) := by
          have hproj_iff : ∀ c : Sym2 (Fin n) → Fin 4,
              proj c = ω ↔ ∀ i : Fin m_non,
                c s((eList[i]).1, (eList[i]).2) = ω (Fin.castAdd K i) := by
            intro c
            constructor
            · intro h i
              have hi := congrFun h (Fin.castAdd K i)
              have hlt : (Fin.castAdd K i).1 < m_non := i.2
              simp only [proj, hlt, ↓reduceDIte] at hi
              exact hi
            · intro h
              funext idx
              dsimp only [proj]
              by_cases hlt : idx.1 < m_non
              · simp only [hlt, ↓reduceDIte]
                have hi := h ⟨idx.1, hlt⟩
                have hidx_eq : Fin.castAdd K ⟨idx.1, hlt⟩ = idx := Fin.ext rfl
                rw [hidx_eq] at hi
                exact hi
              · simp only [hlt, ↓reduceDIte]
                have hj := htail0 ⟨idx.1 - m_non, by omega⟩
                have hidx_eq : Fin.natAdd m_non ⟨idx.1 - m_non, by omega⟩ = idx :=
                  Fin.ext (by simp; omega)
                rw [hidx_eq] at hj
                exact hj.symm
          let eEdge : Fin m_non ≃ {e : Sym2 (Fin n) // e ∈ S_edges} :=
            Equiv.ofBijective
              (fun i ↦ ⟨s((eList[i]).1, (eList[i]).2),
                List.mem_toFinset.mpr (List.mem_map.mpr ⟨eList[i], List.getElem_mem i.2, rfl⟩)⟩)
              ⟨fun i j hij ↦ by
                  have h1 := List.nodup_iff_injective_getElem.mp he_nodup
                  have hmap := @h1 ⟨i.1, by rw [List.length_map]; exact i.2⟩
                    ⟨j.1, by rw [List.length_map]; exact j.2⟩
                    (by simpa using congrArg Subtype.val hij)
                  exact Fin.ext (Fin.mk.inj hmap),
                fun ⟨e, he⟩ ↦ by
                  obtain ⟨uv, huv_mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
                  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem huv_mem
                  exact ⟨⟨idx, hidx⟩, Subtype.ext (by simp [hget])⟩⟩
          let eFib : {c : Sym2 (Fin n) → Fin 4 // proj c = ω} ≃
              ({e : Sym2 (Fin n) // e ∈ Finset.univ \ S_edges} → Fin 4) :=
            { toFun := fun ⟨c, _⟩ e ↦ c e.1
              invFun := fun f ↦
                let g : Sym2 (Fin n) → Fin 4 := fun e ↦
                  if he : e ∈ S_edges then ω (Fin.castAdd K (eEdge.symm ⟨e, he⟩))
                  else f ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩⟩
                ⟨g, (hproj_iff g).mpr fun i ↦ by
                    have hmem : s((eList[i]).1, (eList[i]).2) ∈ S_edges := (eEdge i).2
                    dsimp only [g]
                    simp only [hmem, ↓reduceDIte]
                    have : eEdge.symm ⟨s((eList[i]).1, (eList[i]).2), hmem⟩ = i :=
                      eEdge.symm_apply_apply i
                    rw [this]⟩
              left_inv := fun ⟨c, hc⟩ ↦ by
                apply Subtype.ext; funext e
                by_cases he : e ∈ S_edges
                · simp only [he, ↓reduceDIte]
                  have h1 := (hproj_iff c).mp hc (eEdge.symm ⟨e, he⟩)
                  have h2 : (eEdge (eEdge.symm ⟨e, he⟩)).1 = e :=
                    congrArg Subtype.val (eEdge.apply_symm_apply ⟨e, he⟩)
                  change c (eEdge (eEdge.symm ⟨e, he⟩)).1 = _ at h1
                  rw [h2] at h1
                  exact h1.symm
                · simp [he]
              right_inv := fun f ↦ by
                funext ⟨e, he⟩
                have hnot : e ∉ S_edges := (Finset.mem_sdiff.mp he).2
                simp [hnot] }
          rw [← Fintype.card_subtype, Fintype.card_congr eFib, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S_edges),
            Finset.card_univ, hS_card]
        rw [Finset.sum_congr rfl (fun c _ ↦ hp_val c), Finset.sum_const, nsmul_eq_mul, hfib_card,
          hpMat_val]
        have hle : m_non ≤ Fintype.card (Sym2 (Fin n)) := by
          rw [← hS_card]; exact Finset.card_le_univ S_edges
        push_cast
        have hpow_add : (4 : ℝ) ^ (Fintype.card (Sym2 (Fin n)) - m_non) * (4 : ℝ) ^ m_non =
            (4 : ℝ) ^ Fintype.card (Sym2 (Fin n)) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have h4ne : (4 : ℝ) ^ Fintype.card (Sym2 (Fin n)) ≠ 0 := by positivity
        have h4mne : (4 : ℝ) ^ m_non ≠ 0 := by positivity
        simp only [one_div, inv_pow]
        field_simp [h4ne, h4mne]
        exact hpow_add
      · push Not at htail0
        obtain ⟨j₀, hj₀⟩ := htail0
        have hemp : Finset.univ.filter (fun c ↦ proj c = ω) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro c _ hceq
          have h := congrFun hceq (Fin.natAdd m_non j₀)
          have hge : ¬ (Fin.natAdd m_non j₀).1 < m_non := by simp
          simp only [proj, hge, ↓reduceDIte] at h
          exact hj₀ h.symm
        have hp0 : Cslib.Probability.PMF.pi pMat ω = 0 := by
          rw [Cslib.Probability.PMF.pi_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd m_non j₀)) ?_
          simp [pMat, PMF.pure_apply, hj₀]
        rw [hemp, Finset.sum_empty, hp0, ENNReal.toReal_zero]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := proj)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hbad : ω ∈ {ω | ¬ (LoewnerLe ((1 - ε) • G.combLaplacian) (∑ idx, Y idx (ω idx)) ∧
        LoewnerLe (∑ idx, Y idx (ω idx)) ((1 + ε) • G.combLaplacian))}
    · simp only [hbad, ↓reduceIte]
      rw [← hfib_sum ω]
      refine Finset.sum_congr rfl fun coin hcoin ↦ ?_
      have hpeq : proj coin = ω := (Finset.mem_filter.mp hcoin).2
      have hcbad : coin ∈ {coin | ¬ IsSpectralSparsifier G (lightSSGraph G J_union coin) ε} := by
        simp only [Set.mem_ofPred_eq, hpred_iff coin, hpeq]; exact hbad
      simp only [hcbad, ↓reduceIte]
    · simp only [hbad, ↓reduceIte]
      refine Finset.sum_eq_zero fun coin hcoin ↦ ?_
      have hpeq : proj coin = ω := (Finset.mem_filter.mp hcoin).2
      have hnot : coin ∉ {coin | ¬ IsSpectralSparsifier G (lightSSGraph G J_union coin) ε} := by
        simp only [Set.mem_ofPred_eq, hpred_iff coin, hpeq]; exact hbad
      simp only [hnot, ↓reduceIte]
  rw [hprob_eq]
  have hexp_eq : -ε ^ 2 / (3 * S) = -ε ^ 2 * (t : ℝ) / (12 * α) := by
    dsimp only [S]
    field_simp [(Nat.cast_pos.mpr ht).ne', hα.ne']
    ring
  rw [← hexp_eq]
  exact hmcb

/-- Composing two spectral sparsifiers multiplies the upper and lower approximation factors. -/
theorem isSpectralSparsifier_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ G₃ : WeightedGraph V} {a₁ b₁ a₂ b₂ : ℝ} (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (h1 : G₂.supportGraph ≤ G₁.supportGraph ∧ ∀ x : V → ℝ,
      a₁ * (x ⬝ᵥ (G₁.combLaplacian *ᵥ x)) ≤ x ⬝ᵥ (G₂.combLaplacian *ᵥ x) ∧
      x ⬝ᵥ (G₂.combLaplacian *ᵥ x) ≤ b₁ * (x ⬝ᵥ (G₁.combLaplacian *ᵥ x)))
    (h2 : G₃.supportGraph ≤ G₂.supportGraph ∧ ∀ x : V → ℝ,
      a₂ * (x ⬝ᵥ (G₂.combLaplacian *ᵥ x)) ≤ x ⬝ᵥ (G₃.combLaplacian *ᵥ x) ∧
      x ⬝ᵥ (G₃.combLaplacian *ᵥ x) ≤ b₂ * (x ⬝ᵥ (G₂.combLaplacian *ᵥ x))) :
    G₃.supportGraph ≤ G₁.supportGraph ∧ ∀ x : V → ℝ,
      (a₁ * a₂) * (x ⬝ᵥ (G₁.combLaplacian *ᵥ x)) ≤ x ⬝ᵥ (G₃.combLaplacian *ᵥ x) ∧
      x ⬝ᵥ (G₃.combLaplacian *ᵥ x) ≤ (b₁ * b₂) * (x ⬝ᵥ (G₁.combLaplacian *ᵥ x)) := by
  refine ⟨h2.1.trans h1.1, fun x ↦ ⟨?_, ?_⟩⟩
  · calc (a₁ * a₂) * (x ⬝ᵥ (G₁.combLaplacian *ᵥ x))
        = a₂ * (a₁ * (x ⬝ᵥ (G₁.combLaplacian *ᵥ x))) := by ring
      _ ≤ a₂ * (x ⬝ᵥ (G₂.combLaplacian *ᵥ x)) := mul_le_mul_of_nonneg_left (h1.2 x).1 ha₂
      _ ≤ x ⬝ᵥ (G₃.combLaplacian *ᵥ x) := (h2.2 x).1
  · calc x ⬝ᵥ (G₃.combLaplacian *ᵥ x)
        ≤ b₂ * (x ⬝ᵥ (G₂.combLaplacian *ᵥ x)) := (h2.2 x).2
      _ ≤ b₂ * (b₁ * (x ⬝ᵥ (G₁.combLaplacian *ᵥ x))) := mul_le_mul_of_nonneg_left (h1.2 x).2 hb₂
      _ = (b₁ * b₂) * (x ⬝ᵥ (G₁.combLaplacian *ᵥ x)) := by ring

/-- Telescoping inequalities for `T ≥ 1` iterations with per-step accuracy `ε' = ε / (2 * T)`:
`1 - ε ≤ (1 - ε') ^ T` and `(1 + ε') ^ T ≤ 1 + ε` for every `ε ∈ (0, 1]`. -/
theorem telescoping_spectral_bounds {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ (1 - ε / (2 * (T : ℝ))) ^ T ∧ (1 + ε / (2 * (T : ℝ))) ^ T ≤ 1 + ε := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hε'_nn : 0 ≤ ε / (2 * (T : ℝ)) := by positivity
  have hε'_le1 : ε / (2 * (T : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  constructor
  · have hneg : -ε / (2 * (T : ℝ)) = -(ε / (2 * (T : ℝ))) := by ring
    have hbern := one_add_mul_le_pow (a := -ε / (2 * (T : ℝ))) (by linarith) T
    have heq : (1 : ℝ) + (T : ℝ) * (-ε / (2 * (T : ℝ))) = 1 - ε / 2 := by
      field_simp [hT_pos.ne']
      ring
    have heq2 : (1 : ℝ) + -ε / (2 * (T : ℝ)) = 1 - ε / (2 * (T : ℝ)) := by ring
    rw [heq, heq2] at hbern
    linarith
  · have hexp1 : 1 + ε / (2 * (T : ℝ)) ≤ Real.exp (ε / (2 * (T : ℝ))) := by
      linarith [Real.add_one_le_exp (ε / (2 * (T : ℝ)))]
    have hpow : (1 + ε / (2 * (T : ℝ))) ^ T ≤ Real.exp (ε / 2) := by
      calc (1 + ε / (2 * (T : ℝ))) ^ T
          ≤ (Real.exp (ε / (2 * (T : ℝ)))) ^ T := pow_le_pow_left₀ (by linarith) hexp1 T
        _ = Real.exp ((T : ℝ) * (ε / (2 * (T : ℝ)))) := (Real.exp_nat_mul _ T).symm
        _ = Real.exp (ε / 2) := by congr 1; field_simp [hT_pos.ne']
    have hexp_half : Real.exp (ε / 2) ≤ 1 + ε := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          have h21 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
          rw [h21]
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 2 : ℝ))
        (by linarith : 0 ≤ 1 - ε) hε0.le (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
      have hmul : ε * (1 / 2 : ℝ) = ε / 2 := by ring
      rw [hmul] at hconv
      nlinarith
    exact hpow.trans hexp_half

end LightSSStep

end Papers.arxiv_2302_09652
