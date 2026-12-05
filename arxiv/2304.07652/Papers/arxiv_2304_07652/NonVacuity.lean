module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Schiefer, Justin Y. Chen, Piotr
   Indyk, Shyam Narayanan, Sandeep Silwal, Tal Wagner, "Learned Interpolation for Better
   Streaming Quantile Approximation with Worst-Case Guarantees", arXiv:2304.07652,
   https://arxiv.org/abs/2304.07652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2304_07652.KllAnalysis
public import Papers.arxiv_2304_07652.KllSketch
public import Papers.arxiv_2304_07652.LinearCompactor
public import Papers.arxiv_2304_07652.LinearCompactorAnalysis
public import Papers.arxiv_2304_07652.MainTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joint-Hypothesis Non-Vacuity Witnesses

Unconditional non-degenerate witnesses verifying that the joint hypotheses of every headline
theorem in `Papers.arxiv_2304_07652` are simultaneously satisfiable on concrete intended-domain
streams and linear compactors of size `≥ 4`.

## Main results

* `Papers.arxiv_2304_07652.nonvacuity_main_theorem`: concrete witness for
  `linear_compactor_sketch_main` (`thm:main`).
* `Papers.arxiv_2304_07652.nonvacuity_linear_compactor_theorems`: concrete witness for
  `single_linear_compaction_error`, `exists_discarded_endpoint_eq_sup_error`, and
  `compactor_weight_bound`.
* `Papers.arxiv_2304_07652.nonvacuity_kll_analysis`: concrete witness for
  `Kll.kll_analysis_geometric` (`thm:kll-analysis`).
-/

public section

namespace Papers.arxiv_2304_07652

/-- Non-degenerate joint-hypothesis witness for `linear_compactor_sketch_main` (`thm:main`):
`t = 1`, `ε = 1/10`, `δ = 1/100`, 8-element strictly distinct stream `[1, ..., 8]`, `q = 4.5`. -/
theorem nonvacuity_main_theorem :
    let X : List ℝ := [1, 2, 3, 4, 5, 6, 7, 8]
    let μ := linearCompactorRandomizedAlg 1 le_rfl ((1 : ℝ) / 10) ((1 : ℝ) / 100) X.length
      (by norm_num)
    X.Nodup ∧ X.length = 8 ∧
    μ.errorProb (fun s f => |f (9 / 2) - Kll.realRank s (9 / 2)| ≤
      ((1 : ℝ) / 10) * (s.length : ℝ)) X ≤ (1 : ℝ) / 100 ∧
    ∀ A ∈ μ.support, ∀ j ≤ X.length,
      ((A.state (X.take j)).wordCount : ℝ) ≤
        mainSpaceConst 1 * (1 / ((1 : ℝ) / 10)) *
          (max 1 (Real.log (Real.log (4 / ((1 : ℝ) / 100))))) ^ 2 := by
  have hnd : ([1, 2, 3, 4, 5, 6, 7, 8] : List ℝ).Nodup := by
    simp [List.nodup_cons]
  have hmain := linear_compactor_sketch_main 1 le_rfl (ε := (1 : ℝ) / 10) (δ := (1 : ℝ) / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) [1, 2, 3, 4, 5, 6, 7, 8] hnd (9 / 2)
  exact ⟨hnd, rfl, hmain.1, hmain.2⟩

/-- Non-degenerate joint-hypothesis witness for `LinearCompactor.single_linear_compaction_error`
(`thm:single-linear-compaction`), `LinearCompactor.exists_discarded_endpoint_eq_sup_error`
(`lma:discarded-endpoints`), and `LinearCompactor.compactor_weight_bound`
(`lma:compactor-weight-bound`): 4-point compactor `[0, 1, 2, 3]` with weights `[2, 2, 2, 2]`
compacted to size `2` (`c = 0`, `H = 2`, `t = 1`, `k = 4`, `m = 2`). -/
theorem nonvacuity_linear_compactor_theorems :
    ∃ (L : LinearCompactor 4) (L' : LinearCompactor 2),
      LinearCompactor.IsOptimalCompaction L L' ∧
      L.compactionSupError L' ≤ ((0 + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 - 1 + 1) ∧
      (∃ j : Fin 4, L.pos j ∉ Set.range L'.pos ∧
        sSup {y : ℝ | ∃ x ∈ Set.Icc (L.pos ⟨0, by omega⟩) (L.pos ⟨3, by omega⟩),
          y = |L.rankFn x - L'.rankFn x|} = |L.rankFn (L.pos j) - L'.rankFn (L.pos j)|) ∧
      (2 : ℕ) ≤ 2 * (Finset.univ.filter fun i : Fin 2 =>
        L'.weight i ≤ ((2 * 1 + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (2 - 1)).card := by
  let L : LinearCompactor 4 :=
    { pos := fun i => (i.val : ℝ)
      pos_strictMono := fun a b hab => Nat.cast_lt.2 (Fin.lt_def.1 hab)
      weight := fun _ => 2
      weight_nonneg := fun _ => by norm_num }
  obtain ⟨L', hopt⟩ := LinearCompactor.exists_optimalCompaction L (m' := 2)
    (by norm_num) (by norm_num)
  have htot : L.totalWeight = (4 : ℝ) * (2 : ℝ) ^ (2 - 1) := by
    rw [LinearCompactor.totalWeight_eq_sum]
    simp [L]
  have hsingle := LinearCompactor.single_linear_compaction_error (m := 2) (c := 0) (H := 2) (t := 1)
    L L' (by decide) (by norm_num) (by rw [htot]; norm_num) hopt
  have hdisc := LinearCompactor.exists_discarded_endpoint_eq_sup_error (L := L) (L' := L')
    (by norm_num) (by norm_num) (by norm_num) hopt.valid hopt.retains
  have hwt_L' : L'.totalWeight = ((1 + 1 : ℕ) : ℝ) * (2 : ℝ) * (2 : ℝ) ^ (2 - 1) := by
    rw [hopt.valid.totalWeight_eq, htot]; norm_num
  have hwb := L'.compactor_weight_bound 1 2 1 hwt_L'.le
  exact ⟨L, L', hopt, hsingle, hdisc, hwb⟩

/-- Non-degenerate joint-hypothesis witness for repaired `Kll.kll_analysis_geometric`
(`thm:kll-analysis`): `H = 4`, `H' = 2`, `H'' = 0`, `L = 4`, `k = 4`, `c = 2/3`, `c₀ = 1/2`,
`ε = 1/10`, 32-element strictly distinct stream `X`. -/
theorem nonvacuity_kll_analysis :
    let X : List ℝ := (List.range 32).map (Nat.cast : ℕ → ℝ)
    let cap : Fin 4 → ℕ := fun _ => 4
    X.Nodup ∧ X.length = 32 ∧
    ((Kll.fullKllPMF X.length 0 cap).toOuterMeasure
      {p | 2 * ((1 : ℝ) / 10) * (X.length : ℝ) ≤
        |Kll.totalPrefixErr cap 0 X (2 - 0) p.1 p.2 15|}).toReal ≤
      2 * Real.exp (-2 * ((1 : ℝ) / 2) * ((1 : ℝ) / 10) ^ 2 * 4 * (2 : ℝ) ^ (4 - 0)) +
      2 * Real.exp (-(((1 : ℝ) / 2) * (2 * ((2 : ℝ) / 3) - 1) / 2) *
        ((1 : ℝ) / 10) ^ 2 * 4 ^ 2 * (2 * ((2 : ℝ) / 3)) ^ (4 - 2)) := by
  dsimp only
  have hnd : ((List.range 32).map (Nat.cast : ℕ → ℝ)).Nodup :=
    (List.nodup_range).map fun a b h => by exact_mod_cast h
  have hlen : ((List.range 32).map (Nat.cast : ℕ → ℝ)).length = 32 := by simp
  refine ⟨hnd, hlen, ?_⟩
  exact Kll.kll_analysis_geometric ((List.range 32).map (Nat.cast : ℕ → ℝ))
    (H := 4) (H' := 2) (H'' := 0) (L := 4)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => 4) (fun _ => ⟨by norm_num, by decide⟩)
    (k := 4) (c := 2 / 3) (c₀ := 1 / 2) (ε := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (by rw [hlen]; norm_num)
    (fun l _ => by
      have hpow : ((2 : ℝ) / 3) ^ (4 - (0 + l.val)) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      rw [zero_add] at hpow ⊢
      norm_num
      linarith)
    15

end Papers.arxiv_2304_07652
