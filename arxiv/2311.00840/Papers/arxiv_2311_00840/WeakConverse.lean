module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Gretta, Eric Price, "Sharp Noisy
   Binary Search with Monotonic Probabilities", arXiv:2311.00840,
   https://arxiv.org/abs/2311.00840. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00840.Screening
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Weak Converse via Fano's Inequality (Section 5)

Formalizes the expected-query lower bounds for Theorem `thm:ipnbscorollary` of Lucas Gretta and
Eric Price, *Sharp Noisy Binary Search with Monotonic Probabilities* (`arXiv:2311.00840`):

* `weakConverse_fano`: exact variable-length Fano bound
  `(lg(n - 1) - H(δ) - δ lg(n - 2)) / C_{τ, ε}` for all `n ≥ 3` and `0 ≤ δ ≤ 1 - 1 / (n - 1)`.
* `weakConverse_repaired`: repaired bound `((1 - δ) lg(n - 2) - 1) / C_{τ, ε}` for all `n ≥ 3`
  and `δ ∈ [0, 1]`.
* `weakConverse_of_binEntropy_le`: small-`δ` literal bound `(1 - δ)(lg(n - 2) - 1) / C_{τ, ε}`
  whenever `H(δ) ≤ 1 - δ` (in particular for `δ ≤ 1 / 5`).
-/

public section

namespace Papers.arxiv_2311_00840

open scoped unitInterval ENNReal
open Cslib.Probability.PMF

/-! ### Exact & Repaired Theorem `thm:ipnbscorollary` (Weak Converse via Fano's Inequality) -/

/-- Joint distribution of `(output, xStar)` when `xStar ~ π` and deterministic query tree `t` is
executed on `fixedNoiseProbs ... xStar`. -/
private noncomputable def treeJointPMF {n : ℕ} {τ ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (π : PMF (Fin (n - 1))) (t : QueryTree n (Fin (n - 1))) :
    PMF (Fin (n - 1) × Fin (n - 1)) :=
  π.bind fun x => (t.run (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)).map (·, x)

private theorem tree_expectedQueries_query {n : ℕ} (p : Fin n → I) (c : Fin n)
    (f0 f1 : QueryTree n (Fin (n - 1))) :
    (RandQueryAlg.ofTree (.query c f0 f1)).expectedQueries p =
      1 + (p c : ℝ) * (RandQueryAlg.ofTree f1).expectedQueries p +
        (1 - (p c : ℝ)) * (RandQueryAlg.ofTree f0).expectedQueries p := by
  classical
  have hts : ∀ t : QueryTree n (Fin (n - 1)),
      (RandQueryAlg.ofTree t).expectedQueries p =
        ∑' z, ((t.runWithCount p) z).toReal * (z.2 : ℝ) := fun t => by
    simp [RandQueryAlg.expectedQueries_eq, RandQueryAlg.runWithCount_ofTree]
  rw [hts, hts, hts]
  let μ := (QueryTree.query c f0 f1).runWithCount p
  let μ0 := f0.runWithCount p
  let μ1 := f1.runWithCount p
  have hfin : μ.support.Finite := QueryTree.support_runWithCount_finite p _
  have hfin0 : μ0.support.Finite := QueryTree.support_runWithCount_finite p _
  have hfin1 : μ1.support.Finite := QueryTree.support_runWithCount_finite p _
  let S := hfin.toFinset ∪
    (hfin0.image (fun z : Fin (n - 1) × ℕ => (z.1, z.2 + 1))).toFinset ∪
    (hfin1.image (fun z : Fin (n - 1) × ℕ => (z.1, z.2 + 1))).toFinset
  have hlhs : ∑' z, (μ z).toReal * (z.2 : ℝ) = ∑ z ∈ S, (μ z).toReal * (z.2 : ℝ) := by
    refine tsum_eq_sum fun z hz => ?_
    have hnot : z ∉ μ.support := fun h =>
      hz (Finset.mem_union_left _ (Finset.mem_union_left _ (hfin.mem_toFinset.2 h)))
    rw [(μ.apply_eq_zero_iff z).2 hnot, ENNReal.toReal_zero, zero_mul]
  have hμ_app : ∀ z, (μ z).toReal =
      (p c : ℝ) * ((μ1.map fun w => (w.1, w.2 + 1)) z).toReal +
        (1 - (p c : ℝ)) * ((μ0.map fun w => (w.1, w.2 + 1)) z).toReal := by
    intro z
    have hq : μ = (coin (p c)).bind fun b =>
        (if b then μ1 else μ0).map fun w => (w.1, w.2 + 1) := QueryTree.runWithCount_query p c f0 f1
    rw [hq, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
      ENNReal.toReal_add
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp [coin_apply_toReal]
  have hshift_sum : ∀ (ν : PMF (Fin (n - 1) × ℕ)) (hν : ν.support.Finite)
      (hsub : (hν.image (fun z : Fin (n - 1) × ℕ => (z.1, z.2 + 1))).toFinset ⊆ S),
      ∑ z ∈ S, ((ν.map fun w => (w.1, w.2 + 1)) z).toReal * (z.2 : ℝ) =
        1 + ∑' w, (ν w).toReal * (w.2 : ℝ) := by
    intro ν hν hsub
    have hinj : Function.Injective (fun w : Fin (n - 1) × ℕ => (w.1, w.2 + 1)) := by
      rintro ⟨a1, k1⟩ ⟨a2, k2⟩ h
      simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
      exact Prod.ext h.1 h.2
    have h1 : ∑ z ∈ S, ((ν.map fun w => (w.1, w.2 + 1)) z).toReal * (z.2 : ℝ) =
        ∑ z ∈ hν.toFinset.image (fun w : Fin (n - 1) × ℕ => (w.1, w.2 + 1)),
          ((ν.map fun w => (w.1, w.2 + 1)) z).toReal * (z.2 : ℝ) := by
      refine (Finset.sum_subset (fun z hz => by
        apply hsub
        rw [Finset.mem_image] at hz
        rcases hz with ⟨w, hw, rfl⟩
        exact (hν.image _).mem_toFinset.2 ⟨w, hν.mem_toFinset.1 hw, rfl⟩) (fun z _ hz => by
        have hnot : z ∉ (ν.map fun w => (w.1, w.2 + 1)).support := by
          intro hm
          rw [PMF.mem_support_map_iff] at hm
          rcases hm with ⟨w, hw, rfl⟩
          exact hz (Finset.mem_image.2 ⟨w, hν.mem_toFinset.2 hw, rfl⟩)
        rw [((ν.map fun w => (w.1, w.2 + 1)).apply_eq_zero_iff z).2 hnot, ENNReal.toReal_zero,
          zero_mul])).symm
    rw [h1, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hmass : ∑ w ∈ hν.toFinset, (ν w).toReal = 1 := by
      have hts' : ∑ w ∈ hν.toFinset, ν w = 1 := by
        rw [← ν.tsum_coe]
        refine (tsum_eq_sum fun w hw => ?_).symm
        exact (ν.apply_eq_zero_iff w).2 fun hm => hw (hν.mem_toFinset.2 hm)
      have := congrArg ENNReal.toReal hts'
      rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at this
      exact this
    have ht2 : ∑' w, (ν w).toReal * (w.2 : ℝ) = ∑ w ∈ hν.toFinset, (ν w).toReal * (w.2 : ℝ) := by
      refine tsum_eq_sum fun w hw => ?_
      rw [(ν.apply_eq_zero_iff w).2 fun hm => hw (hν.mem_toFinset.2 hm), ENNReal.toReal_zero,
        zero_mul]
    rw [ht2, ← hmass, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_apply_of_injective _ hinj]
    push_cast; ring
  change ∑' z, (μ z).toReal * (z.2 : ℝ) = _
  rw [hlhs]
  simp_rw [hμ_app, add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hshift_sum μ1 hfin1 Finset.subset_union_right,
    hshift_sum μ0 hfin0 (Finset.subset_union_right.trans Finset.subset_union_left)]
  ring

/-- Core information-per-query bound: for every prior `π` and every deterministic query tree `t`,
the mutual information `I(t(X); X)` is at most `E_π[Q_t(X)] · C_{τ, ε}`. -/
private theorem tree_mutualInfo_le_expectedQueries_mul_capacity {n : ℕ} {τ ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2) :
    ∀ (t : QueryTree n (Fin (n - 1))) (π : PMF (Fin (n - 1))),
      mutualInfo (treeJointPMF hτ0 hτ1 hε0 hε π t) ≤
        (∑ x : Fin (n - 1), (π x).toReal *
          (RandQueryAlg.ofTree t).expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)) *
          bacCapacity τ ε
  | .done a, π => by
    have hprod : treeJointPMF hτ0 hτ1 hε0 hε π (.done a) =
        (PMF.pure a).bind fun y => π.map (y, ·) := by
      simp only [treeJointPMF, QueryTree.run_done, PMF.map, PMF.pure_bind, Function.comp_def]
    rw [hprod, mutualInfo_bind_map_prodMk]
    have h0 : ∀ x : Fin (n - 1),
        (RandQueryAlg.ofTree (.done a)).expectedQueries
          (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) = 0 := fun x => by
      have hle := (RandQueryAlg.ofTree (.done a)).expectedQueries_le_maxDepth
        (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)
      rw [RandQueryAlg.maxDepth_ofTree, QueryTree.depth_done, Nat.cast_zero] at hle
      linarith [RandQueryAlg.expectedQueries_nonneg (RandQueryAlg.ofTree (.done a))
        (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)]
    simp [h0]
  | .query c f0 f1, π => by
    classical
    set pX := fun x => fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x
    -- Joint distribution `ν` of `(B, Out, X)` on `Bool × Fin (n - 1) × Fin (n - 1)`
    let ν : PMF (Bool × Fin (n - 1) × Fin (n - 1)) :=
      π.bind fun x => (coin (pX x c)).bind fun b =>
        ((if b then f1 else f0).run (pX x)).map fun o => (b, o, x)
    have hν_out_x : (ν.map fun ω => (ω.2.1, ω.2.2)) =
        treeJointPMF hτ0 hτ1 hε0 hε π (.query c f0 f1) := by
      simp only [ν, treeJointPMF, QueryTree.run_query, PMF.map_bind]
      congr 1; funext x; congr 1; funext b
      rw [PMF.map_comp]
      cases b <;> rfl
    have hν_id : (ν.map fun ω => (ω.1, ω.2.1, ω.2.2)) = ν := by
      simpa only [show (fun ω : Bool × Fin (n - 1) × Fin (n - 1) => (ω.1, ω.2.1, ω.2.2)) = id
        from funext fun ⟨_, _, _⟩ => rfl] using PMF.map_id ν
    -- Step 1: Data processing + chain rule: `I(Out; X) ≤ I(B; X) + I(Out; X | B)`
    have hdp : mutualInfo (treeJointPMF hτ0 hτ1 hε0 hε π (.query c f0 f1)) ≤
        mutualInfo (ν.map fun ω => (ω.1, ω.2.2)) + condMutualInfo ν := by
      rw [← hν_out_x]
      have h1 := mutualInfo_map_prodMk_eq_add ν (fun ω => ω.2.1) (fun ω => ω.1) (fun ω => ω.2.2)
      have h2 := mutualInfo_map_swap_left ν (fun ω => ω.1) (fun ω => ω.2.1) (fun ω => ω.2.2)
      have h3 := mutualInfo_map_prodMk_eq_add ν (fun ω => ω.1) (fun ω => ω.2.1) (fun ω => ω.2.2)
      have hnn := condMutualInfo_nonneg (ν.map fun ω => (ω.2.1, ω.1, ω.2.2))
      rw [hν_id] at h3
      linarith
    -- Step 2: `I(B; X) = bacMutualInfo τ ε q ≤ bacCapacity τ ε`
    have hIBX : mutualInfo (ν.map fun ω => (ω.1, ω.2.2)) ≤ bacCapacity τ ε := by
      have hBX_law : (ν.map fun ω => (ω.1, ω.2.2)) =
          (π.bind fun x => (coin (pX x c)).map (x, ·)).map Prod.swap := by
        simp only [ν, PMF.map_bind, PMF.map_comp]
        congr 1; funext x
        simp only [Function.comp_def, Prod.swap_prod_mk]
        rw [PMF.map]
        congr 1; funext b
        simp [PMF.map, Function.comp_def, PMF.bind_const]
      set q : ℝ := ∑ x : Fin (n - 1), if x.1 < c.1 then (π x).toReal else 0
      have hmass_π : ∑ x : Fin (n - 1), (π x).toReal = 1 := by
        have hts := π.tsum_coe; rw [tsum_fintype] at hts
        have := congrArg ENNReal.toReal hts
        rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at this
        exact this
      have hq0 : 0 ≤ q := Finset.sum_nonneg fun x _ => by
        split_ifs
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
      have hq1 : q ≤ 1 := by
        rw [← hmass_π]
        refine Finset.sum_le_sum fun x _ => by
          split_ifs
          · exact le_rfl
          · exact ENNReal.toReal_nonneg
      have h1mq : 1 - q = ∑ x : Fin (n - 1), if ¬ (x.1 < c.1) then (π x).toReal else 0 := by
        rw [← hmass_π]
        have : ∑ x : Fin (n - 1), (π x).toReal =
            (∑ x : Fin (n - 1), if x.1 < c.1 then (π x).toReal else 0) +
              (∑ x : Fin (n - 1), if ¬ (x.1 < c.1) then (π x).toReal else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by by_cases hx : x.1 < c.1 <;> simp [hx]
        linarith
      have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
      have h2 : ε ≤ (1 - τ) / 2 :=
        hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
      let μXB : PMF (Fin (n - 1) × Bool) := π.bind fun x => (coin (pX x c)).map (x, ·)
      have hMI_swap : mutualInfo (ν.map fun ω => (ω.1, ω.2.2)) =
          entropy (μXB.map Prod.snd) - conditionalEntropy μXB := by
        have hswap_inj : Function.Injective (Prod.swap : Fin (n - 1) × Bool → _) :=
          fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl
        rw [hBX_law, mutualInfo_map, entropy_map_of_injective μXB hswap_inj]
        change entropy (μXB.map Prod.snd) + entropy (μXB.map Prod.fst) - entropy μXB =
          entropy (μXB.map Prod.snd) - conditionalEntropy μXB
        rw [conditionalEntropy]
        ring
      have hdiv_bits : ∀ p : ℝ, Real.binEntropy p / Real.log 2 = binEntropyBits p := fun p =>
        (div_eq_iff (Real.log_pos one_lt_two).ne').2 (binEntropyBits_mul_log_two p).symm
      have hHB : entropy (μXB.map Prod.snd) =
          binEntropyBits ((1 - q) * (τ - ε) + q * (τ + ε)) := by
        rw [entropy_bool, hdiv_bits]
        congr 1
        have htr : ((μXB.map Prod.snd) true).toReal =
            ∑ x : Fin (n - 1), (π x).toReal * ((pX x c : I) : ℝ) := by
          have hm : μXB.map Prod.snd = π.bind fun x => coin (pX x c) := by
            simp only [μXB, PMF.map_bind, PMF.map_comp]
            congr 1; funext x; exact PMF.map_id _
          rw [hm, PMF.bind_apply, tsum_fintype,
            ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
              (PMF.apply_ne_top _ _))]
          refine Finset.sum_congr rfl fun x _ => by rw [ENNReal.toReal_mul, coin_apply_toReal]; simp
        rw [htr]
        have hsplit : ∀ x : Fin (n - 1), (π x).toReal * ((pX x c : I) : ℝ) =
            (if x.1 < c.1 then (π x).toReal else 0) * (τ + ε) +
              (if ¬ (x.1 < c.1) then (π x).toReal else 0) * (τ - ε) := by
          intro x
          by_cases hx : x.1 < c.1
          · rw [show (pX x c : ℝ) = τ + ε from fixedNoiseProbs_of_gt hτ0 hτ1 hε0 hε x hx]
            simp [hx]
          · rw [show (pX x c : ℝ) = τ - ε from fixedNoiseProbs_of_le hτ0 hτ1 hε0 hε x (by omega)]
            simp [hx]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        have hq_def : ∑ x : Fin (n - 1), (if x.1 < c.1 then (π x).toReal else 0) = q := rfl
        rw [hq_def, ← h1mq]
        ring
      have hHcond : conditionalEntropy μXB =
          (1 - q) * binEntropyBits (τ - ε) + q * binEntropyBits (τ + ε) := by
        rw [conditionalEntropy_bind_pair]
        have hsplit : ∀ x : Fin (n - 1), (π x).toReal * entropy (coin (pX x c)) =
            (if x.1 < c.1 then (π x).toReal else 0) * binEntropyBits (τ + ε) +
              (if ¬ (x.1 < c.1) then (π x).toReal else 0) * binEntropyBits (τ - ε) := by
          intro x
          rw [entropy_coin]
          by_cases hx : x.1 < c.1
          · rw [show (pX x c : ℝ) = τ + ε from fixedNoiseProbs_of_gt hτ0 hτ1 hε0 hε x hx]
            simp [hx, hdiv_bits]
          · rw [show (pX x c : ℝ) = τ - ε from fixedNoiseProbs_of_le hτ0 hτ1 hε0 hε x (by omega)]
            simp [hx, hdiv_bits]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        have hq_def : ∑ x : Fin (n - 1), (if x.1 < c.1 then (π x).toReal else 0) = q := rfl
        rw [hq_def, ← h1mq]
        ring
      rw [hMI_swap, hHB, hHcond, ← sub_sub]
      exact bacMutualInfo_le_bacCapacity hτ0 hτ1 hε0 (by linarith) (by linarith) hq0 hq1
    -- Step 3: Split `condMutualInfo ν` over `b : Bool` and apply IH to posterior `π_b`
    have hcond_split : condMutualInfo ν =
        ∑ b : Bool, ((ν.map Prod.fst) b).toReal *
          mutualInfo ((conditionalSnd (ν.map fun ω => (ω.1, ω)) b).map fun ω => (ω.2.1,
            ω.2.2)) := by
      conv_lhs => rw [← hν_id]
      rw [condMutualInfo_map]
      rw [entropy_map_prodMk_eq_add_sum ν Prod.fst (fun ω => ω.2.1),
        entropy_map_prodMk_eq_add_sum ν Prod.fst (fun ω => ω.2.2),
        entropy_map_prodMk_eq_add_sum ν Prod.fst (fun ω => (ω.2.1, ω.2.2))]
      simp_rw [mutualInfo_map, mul_sub, mul_add]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    have hν_val : ∀ (b : Bool) (o x : Fin (n - 1)),
        ν (b, o, x) = π x * coin (pX x c) b * ((if b then f1 else f0).run (pX x)) o := by
      intro b o x
      simp only [ν, PMF.bind_apply, PMF.map_apply]
      rw [tsum_eq_single x]
      · rw [tsum_eq_single b]
        · rw [tsum_eq_single o]
          · simp [mul_assoc]
          · intro o' ho'; simp [ho'.symm]
        · intro b' hb'; simp [hb'.symm]
      · intro x' hx'; simp [hx'.symm]
    have hIH_b : ∀ b : Bool,
        ((ν.map Prod.fst) b).toReal *
            mutualInfo ((conditionalSnd (ν.map fun ω => (ω.1, ω)) b).map fun ω => (ω.2.1, ω.2.2)) ≤
          (∑ x : Fin (n - 1), (π x).toReal * (coin (pX x c) b).toReal *
            (RandQueryAlg.ofTree (if b then f1 else f0)).expectedQueries (pX x)) *
            bacCapacity τ ε := by
      intro b
      by_cases hb0 : (ν.map Prod.fst) b = 0
      · rw [hb0, ENNReal.toReal_zero, zero_mul]
        refine mul_nonneg (Finset.sum_nonneg fun x _ => ?_)
          (bacCapacity_pos hτ0 hτ1 hε0 hε).le
        exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (RandQueryAlg.expectedQueries_nonneg _ _)
      · let νb := conditionalSnd (ν.map fun ω => (ω.1, ω)) b
        let πb : PMF (Fin (n - 1)) := νb.map fun ω => ω.2.2
        have hπb_app : ∀ x : Fin (n - 1),
            ((ν.map Prod.fst) b).toReal * (πb x).toReal =
              (π x).toReal * (coin (pX x c) b).toReal := by
          intro x
          have h1 : (ν.map Prod.fst) b * πb x = π x * coin (pX x c) b := by
            have hcond_eq : ∀ ω, νb ω = (if ω.1 = b then ν ω else 0) / (ν.map Prod.fst) b :=
              fun ω => conditionalSnd_map_prodMk_apply ν Prod.fst hb0 ω
            have hsum_ω : πb x =
                (∑' o : Fin (n - 1), ν (b, o, x)) / (ν.map Prod.fst) b := by
              rw [show πb x = ∑' ω, if x = ω.2.2 then νb ω else 0 from by
                convert PMF.map_apply (fun ω : Bool × Fin (n - 1) × Fin (n - 1) => ω.2.2) νb x]
              simp_rw [hcond_eq, div_eq_mul_inv]
              have hpull : ∀ ω : Bool × Fin (n - 1) × Fin (n - 1),
                  (if x = ω.2.2 then (if ω.1 = b then ν ω else 0) * ((ν.map Prod.fst) b)⁻¹ else 0) =
                  (if x = ω.2.2 then (if ω.1 = b then ν ω else 0) else 0) *
                    ((ν.map Prod.fst) b)⁻¹ := by
                intro ω; split_ifs <;> simp
              simp_rw [hpull]
              rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv]
              congr 1
              rw [tsum_fintype, tsum_fintype]
              calc ∑ ω : Bool × Fin (n - 1) × Fin (n - 1),
                    (if x = ω.2.2 then (if ω.1 = b then ν ω else 0) else 0)
                  = ∑ b' : Bool, ∑ o : Fin (n - 1), ∑ x' : Fin (n - 1),
                      (if x = x' then (if b' = b then ν (b', o, x') else 0) else 0) := by
                    simp_rw [Fintype.sum_prod_type]
                _ = ∑ o : Fin (n - 1), ν (b, o, x) := by
                    rw [Finset.sum_eq_single b]
                    · refine Finset.sum_congr rfl fun o _ => ?_
                      rw [Finset.sum_eq_single x]
                      · simp
                      · intro x' _ hx'; simp [hx'.symm]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    · intro b' _ hb'
                      refine Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun x' _ => ?_
                      split_ifs <;> simp
                    · intro h; exact absurd (Finset.mem_univ _) h
            have hν_bx : ∑' o : Fin (n - 1), ν (b, o, x) = π x * coin (pX x c) b := by
              simp_rw [hν_val b _ x, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
            rw [hsum_ω, hν_bx, ENNReal.mul_div_cancel hb0 (PMF.apply_ne_top _ _)]
          have htr := congrArg ENNReal.toReal h1
          rwa [ENNReal.toReal_mul, ENNReal.toReal_mul] at htr
        have hjoint_b : (νb.map fun ω => (ω.2.1, ω.2.2)) =
            treeJointPMF hτ0 hτ1 hε0 hε πb (if b then f1 else f0) := by
          refine PMF.ext fun ⟨o, x⟩ => ?_
          have h1 : (ν.map Prod.fst) b * (νb.map fun ω => (ω.2.1, ω.2.2)) (o, x) =
              (ν.map Prod.fst) b * (treeJointPMF hτ0 hτ1 hε0 hε πb (if b then f1 else f0)) (o,
                x) := by
            have hlhs : (ν.map Prod.fst) b * (νb.map fun ω => (ω.2.1, ω.2.2)) (o, x) =
                ν (b, o, x) := by
              rw [PMF.map_apply (f := fun ω : Bool × Fin (n - 1) × Fin (n - 1) => (ω.2.1, ω.2.2)),
                ← ENNReal.tsum_mul_left]
              have hcond_eq : ∀ ω, νb ω = (if ω.1 = b then ν ω else 0) / (ν.map Prod.fst) b :=
                fun ω => conditionalSnd_map_prodMk_apply ν Prod.fst hb0 ω
              rw [tsum_eq_single (b, o, x)]
              · simp only [hcond_eq, ↓reduceIte]
                exact ENNReal.mul_div_cancel hb0 (PMF.apply_ne_top _ _)
              · rintro ⟨b', o', x'⟩ hne
                by_cases hox : (o, x) = (o', x')
                · rcases Prod.mk.inj hox with ⟨rfl, rfl⟩
                  have hbb : b' ≠ b := fun h => hne (by simp [h])
                  simp [hcond_eq, hbb]
                · simp [hox]
            have hrhs : (ν.map Prod.fst) b *
                  (treeJointPMF hτ0 hτ1 hε0 hε πb (if b then f1 else f0)) (o, x) =
                ν (b, o, x) := by
              have hπb_mul : (ν.map Prod.fst) b * πb x = π x * coin (pX x c) b := by
                have := hπb_app x
                have hne1 : (ν.map Prod.fst) b * πb x ≠ ⊤ :=
                  ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
                have hne2 : π x * coin (pX x c) b ≠ ⊤ :=
                  ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
                exact (ENNReal.toReal_eq_toReal_iff' hne1 hne2).1 (by
                  rw [ENNReal.toReal_mul, ENNReal.toReal_mul]; exact this)
              rw [hν_val b o x, ← hπb_mul, mul_assoc]
              congr 1
              simp only [treeJointPMF, PMF.bind_apply, PMF.map_apply]
              rw [tsum_eq_single x]
              · rw [tsum_eq_single o]
                · simp [pX]
                · intro o' ho'; simp [ho'.symm]
              · intro x' hx'; simp [hx'.symm]
            rw [hlhs, hrhs]
          exact (ENNReal.mul_right_inj hb0 (PMF.apply_ne_top _ _)).1 h1
        rw [hjoint_b]
        have hih_b : mutualInfo (treeJointPMF hτ0 hτ1 hε0 hε πb (if b then f1 else f0)) ≤
            (∑ x : Fin (n - 1), (πb x).toReal *
              (RandQueryAlg.ofTree (if b then f1 else f0)).expectedQueries (pX x)) *
              bacCapacity τ ε := by
          cases b
          · exact tree_mutualInfo_le_expectedQueries_mul_capacity hτ0 hτ1 hε0 hε f0 πb
          · exact tree_mutualInfo_le_expectedQueries_mul_capacity hτ0 hτ1 hε0 hε f1 πb
        calc ((ν.map Prod.fst) b).toReal *
              mutualInfo (treeJointPMF hτ0 hτ1 hε0 hε πb (if b then f1 else f0))
            ≤ ((ν.map Prod.fst) b).toReal *
              ((∑ x : Fin (n - 1), (πb x).toReal *
                (RandQueryAlg.ofTree (if b then f1 else f0)).expectedQueries (pX x)) *
                bacCapacity τ ε) :=
              mul_le_mul_of_nonneg_left hih_b ENNReal.toReal_nonneg
          _ = (∑ x : Fin (n - 1), ((ν.map Prod.fst) b).toReal * (πb x).toReal *
                (RandQueryAlg.ofTree (if b then f1 else f0)).expectedQueries (pX x)) *
                bacCapacity τ ε := by
              rw [← mul_assoc, Finset.mul_sum]; simp_rw [mul_assoc]
          _ = (∑ x : Fin (n - 1), (π x).toReal * (coin (pX x c) b).toReal *
                (RandQueryAlg.ofTree (if b then f1 else f0)).expectedQueries (pX x)) *
                bacCapacity τ ε := by simp_rw [hπb_app]
    -- Step 4: Combine `I(B; X) ≤ C` and `I(Out; X | B) ≤ (E[Q] - 1) C`
    have hcond_le : condMutualInfo ν ≤
        ((∑ x : Fin (n - 1), (π x).toReal *
          (RandQueryAlg.ofTree (.query c f0 f1)).expectedQueries (pX x)) - 1) *
          bacCapacity τ ε := by
      rw [hcond_split]
      have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun b _ => hIH_b b
      rw [← Finset.sum_mul] at hsum_le
      refine hsum_le.trans_eq ?_
      congr 1
      rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
      have hmass_π : ∑ x : Fin (n - 1), (π x).toReal = 1 := by
        have hts := π.tsum_coe; rw [tsum_fintype] at hts
        have := congrArg ENNReal.toReal hts
        rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at this
        exact this
      rw [← hmass_π, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [tree_expectedQueries_query (pX x) c f0 f1]
      simp only [coin_apply_toReal, ↓reduceIte, Bool.false_eq_true]
      ring
    linarith

/-- **Exact Fano Weak Converse (`thm:ipnbscorollary`)**:
For any `n ≥ 3`, `0 < τ < 1`, `0 < ε ≤ min(τ, 1 - τ) / 2`, any `δ ≤ 1 - 1 / (n - 1)` (note `0 ≤ δ`
follows automatically from `1 - δ ≤ A.successProb ≤ 1`), and any randomized NBS algorithm `A`
succeeding with probability at least `1 - δ` on every `fixedNoiseInstance`, the average expected
query complexity across the `n - 1` fixed-noise instances is at least
`(lg(n - 1) - H(δ) - δ lg(n - 2)) / C_{τ, ε}`. -/
theorem weakConverse_fano {n : ℕ} (hn : 3 ≤ n) {τ ε δ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hδhi : δ ≤ 1 - 1 / ((n - 1 : ℕ) : ℝ))
    (A : RandQueryAlg n (Fin (n - 1)))
    (hsucc : ∀ xStar : Fin (n - 1),
      1 - δ ≤ A.successProb (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) τ ε) :
    (Real.logb 2 ((n - 1 : ℕ) : ℝ) - binEntropyBits δ -
        δ * Real.logb 2 ((n - 2 : ℕ) : ℝ)) / bacCapacity τ ε ≤
      (∑ xStar : Fin (n - 1),
        A.expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar)) / ((n - 1 : ℕ) : ℝ) := by
  classical
  have hMpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hcpos : 0 < bacCapacity τ ε := bacCapacity_pos hτ0 hτ1 hε0 hε
  have hne : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  let π : PMF (Fin (n - 1)) := @uniformOfFintype (Fin (n - 1)) _ hne
  -- For each deterministic tree `t`, Fano + `tree_mutualInfo_le_expectedQueries_mul_capacity`
  have htree : ∀ t : QueryTree n (Fin (n - 1)),
      let err_t : ℝ := (∑ x : Fin (n - 1),
        (1 - (RandQueryAlg.ofTree t).successProb
          (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε)) / ((n - 1 : ℕ) : ℝ)
      Real.logb 2 ((n - 1 : ℕ) : ℝ) - binEntropyBits err_t -
          err_t * Real.logb 2 ((n - 2 : ℕ) : ℝ) ≤
        ((∑ x : Fin (n - 1), (RandQueryAlg.ofTree t).expectedQueries
          (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)) / ((n - 1 : ℕ) : ℝ)) * bacCapacity τ ε := by
    intro t
    dsimp only
    let J := treeJointPMF hτ0 hτ1 hε0 hε π t
    have hmi_le := tree_mutualInfo_le_expectedQueries_mul_capacity hτ0 hτ1 hε0 hε t π
    have hmi_eq := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy J
    have hsnd : J.map Prod.snd = π := by
      simp only [J, treeJointPMF, PMF.map_bind, PMF.map_comp]
      have h1 : ∀ x : Fin (n - 1),
          (t.run (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)).map (Prod.snd ∘ (·, x)) = PMF.pure x := by
        intro x; simp [PMF.map, Function.comp_def, PMF.bind_const]
      simp_rw [h1]
      exact PMF.bind_pure π
    have hHX : entropy (J.map Prod.snd) = Real.logb 2 ((n - 1 : ℕ) : ℝ) := by
      rw [hsnd, entropy_uniform, Fintype.card_fin]
    have hfano := conditionalEntropy_le_binEntropy_add_mul_logb J id
    have herr_eq : (J.toOuterMeasure {z | z.1 ≠ z.2}).toReal =
        (∑ x : Fin (n - 1), (1 - (RandQueryAlg.ofTree t).successProb
          (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε)) / ((n - 1 : ℕ) : ℝ) := by
      rw [show J = π.bind fun x => (t.run (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)).map (·, x)
        from rfl, PMF.toOuterMeasure_bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          ((pmf_toOuterMeasure_le_one _ _).trans_lt ENNReal.one_lt_top).ne)]
      have hterm : ∀ x : Fin (n - 1),
          (π x * ((t.run (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)).map (·, x)).toOuterMeasure
            {z | z.1 ≠ z.2}).toReal =
          (1 - (RandQueryAlg.ofTree t).successProb
            (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε) / ((n - 1 : ℕ) : ℝ) := by
        intro x
        rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply]
        have hπx : (π x).toReal = 1 / ((n - 1 : ℕ) : ℝ) := by
          dsimp only [π]
          rw [uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, one_div]
        rw [hπx, one_div_mul_eq_div]
        congr 1
        have hcompl := toOuterMeasure_toReal_add_compl
          (t.run (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)) {y | y = x}
        have hpre : ((·, x) ⁻¹' {z : Fin (n - 1) × Fin (n - 1) | z.1 ≠ z.2}) =
            ({y : Fin (n - 1) | y = x})ᶜ := by ext y; simp
        rw [hpre]
        have hsucc_eq : (RandQueryAlg.ofTree t).successProb
            (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε =
            ((t.run (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)).toOuterMeasure {y | y = x}).toReal := by
          rw [RandQueryAlg.successProb_eq, RandQueryAlg.runWithCount_ofTree, toOuterMeasure_run_eq]
          congr 2; ext y; exact isGoodInterval_fixedNoiseProbs_iff hτ0 hτ1 hε0 hε x y
        linarith
      simp_rw [hterm]
      rw [← Finset.sum_div]
    have hcard_eq : ((Fintype.card (Fin (n - 1)) : ℝ) - 1) = ((n - 2 : ℕ) : ℝ) := by
      rw [Fintype.card_fin]
      have : (n - 1 : ℕ) = (n - 2 : ℕ) + 1 := by omega
      rw [this]; push_cast; ring
    have hE_eq : ∑ x : Fin (n - 1), (π x).toReal *
          (RandQueryAlg.ofTree t).expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) =
        (∑ x : Fin (n - 1), (RandQueryAlg.ofTree t).expectedQueries
          (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)) / ((n - 1 : ℕ) : ℝ) := by
      have hπx : ∀ x : Fin (n - 1), (π x).toReal = 1 / ((n - 1 : ℕ) : ℝ) := fun x => by
        dsimp only [π]
        rw [uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, one_div]
      simp_rw [hπx, one_div_mul_eq_div, ← Finset.sum_div]
    rw [hE_eq] at hmi_le
    simp only [id_eq] at hfano
    rw [herr_eq, hcard_eq] at hfano
    change Real.logb 2 ((n - 1 : ℕ) : ℝ) - Real.binEntropy _ / Real.log 2 - _ ≤ _
    linarith
  -- Average over `t ~ A.dist` using concavity of `Real.binEntropy`
  let S := A.finite_support.toFinset
  have hmass : ∑ t ∈ S, (A.dist t).toReal = 1 := by
    have hts : ∑ t ∈ S, A.dist t = 1 := by
      rw [← A.dist.tsum_coe]
      refine (tsum_eq_sum fun t ht => ?_).symm
      exact (A.dist.apply_eq_zero_iff t).2 fun hm => ht (A.finite_support.mem_toFinset.2 hm)
    have := congrArg ENNReal.toReal hts
    rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at this
    exact this
  let errOf (t : QueryTree n (Fin (n - 1))) : ℝ :=
    (∑ x : Fin (n - 1), (1 - (RandQueryAlg.ofTree t).successProb
      (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε)) / ((n - 1 : ℕ) : ℝ)
  set avgErr : ℝ := ∑ t ∈ S, (A.dist t).toReal * errOf t
  have herr_I : ∀ t ∈ S, errOf t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t _
    have hpt : ∀ x : Fin (n - 1), 0 ≤ 1 - (RandQueryAlg.ofTree t).successProb
          (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε ∧
        1 - (RandQueryAlg.ofTree t).successProb
          (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε ≤ 1 := by
      intro x
      have h0 : 0 ≤ (RandQueryAlg.ofTree t).successProb
          (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε := RandQueryAlg.successProb_nonneg _ _ _ _
      have h1 : (RandQueryAlg.ofTree t).successProb
          (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε ≤ 1 :=
        RandQueryAlg.successProb_le_one _ _ _ _
      exact ⟨by linarith, by linarith⟩
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun x _ => (hpt x).1) hMpos.le
    · rw [div_le_one hMpos]
      calc ∑ x : Fin (n - 1), (1 - (RandQueryAlg.ofTree t).successProb
              (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε)
          ≤ ∑ _x : Fin (n - 1), (1 : ℝ) := Finset.sum_le_sum fun x _ => (hpt x).2
        _ = ((n - 1 : ℕ) : ℝ) := by simp
  have havgErr_le : avgErr ≤ δ := by
    have havg_eq : avgErr =
        (∑ x : Fin (n - 1), (1 - A.successProb (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε)) /
          ((n - 1 : ℕ) : ℝ) := by
      have hsucc_mix : ∀ x : Fin (n - 1),
          A.successProb (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε =
            ∑ t ∈ S, (A.dist t).toReal *
              (RandQueryAlg.ofTree t).successProb (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε := by
        intro x
        rw [RandQueryAlg.successProb_eq, RandQueryAlg.runWithCount_eq,
          PMF.toOuterMeasure_bind_apply]
        have hts : ∑' t,
          A.dist t * (t.runWithCount (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)).toOuterMeasure
              {z | IsGoodInterval (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε z.1} =
            ∑ t ∈ S,
              A.dist t * (t.runWithCount (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)).toOuterMeasure
              {z | IsGoodInterval (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε z.1} := by
          refine tsum_eq_sum fun t ht => ?_
          rw [(A.dist.apply_eq_zero_iff t).2 fun hm => ht (A.finite_support.mem_toFinset.2 hm),
            zero_mul]
        rw [hts, ENNReal.toReal_sum (fun t _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          ((pmf_toOuterMeasure_le_one _ _).trans_lt ENNReal.one_lt_top).ne)]
        refine Finset.sum_congr rfl fun t _ => by
          rw [ENNReal.toReal_mul, RandQueryAlg.successProb_eq, RandQueryAlg.runWithCount_ofTree]
      dsimp only [avgErr, errOf]
      simp_rw [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      conv_rhs => rw [← hmass]
      rw [hsucc_mix x, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [havg_eq, div_le_iff₀ hMpos]
    calc ∑ x : Fin (n - 1), (1 - A.successProb (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) τ ε)
        ≤ ∑ _x : Fin (n - 1), δ := Finset.sum_le_sum fun x _ => by linarith [hsucc x]
      _ = δ * ((n - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have havgErr0 : 0 ≤ avgErr := Finset.sum_nonneg fun t ht =>
    mul_nonneg ENNReal.toReal_nonneg (herr_I t ht).1
  -- Jensen's inequality for `binEntropyBits` on `[0, 1]`
  have hjensen : ∑ t ∈ S, (A.dist t).toReal * binEntropyBits (errOf t) ≤ binEntropyBits avgErr := by
    have hj := binEntropyBits_concaveOn.le_map_sum (t := S) (w := fun t => (A.dist t).toReal)
      (p := errOf) (fun t _ => ENNReal.toReal_nonneg) hmass herr_I
    simpa only [smul_eq_mul] using hj
  -- Monotonicity of `u ↦ binEntropyBits u + u * lg(n - 2)` on `[0, 1 - 1 / (n - 1)]`
  have hmono_fano : binEntropyBits avgErr + avgErr * Real.logb 2 ((n - 2 : ℕ) : ℝ) ≤
      binEntropyBits δ + δ * Real.logb 2 ((n - 2 : ℕ) : ℝ) := by
    by_cases hEq : avgErr = δ
    · rw [hEq]
    · have hlt : avgErr < δ := lt_of_le_of_ne havgErr_le hEq
      set q : ℝ := 1 - 1 / ((n - 1 : ℕ) : ℝ)
      have hM : ((n - 2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - 1 := by
        have : (n - 1 : ℕ) = (n - 2 : ℕ) + 1 := by omega
        rw [this]; push_cast; ring
      have hnm2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      have hq_eq : q = ((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
        dsimp [q]; rw [hM]; field_simp [hMpos.ne']
      have h1mq_eq : 1 - q = 1 / ((n - 1 : ℕ) : ℝ) := by dsimp [q]; ring
      have hq_pos : 0 < q := by rw [hq_eq]; positivity
      have h1mq_pos : 0 < 1 - q := by rw [h1mq_eq]; positivity
      have hq_lt1 : q < 1 := by linarith
      have hqa_pos : 0 < q - avgErr := by linarith
      -- Prove `g(u) := binEntropy u + u * log(n - 2)` satisfies `g(avgErr) ≤ g(q) = log(n - 1)`
      have hgq : Real.binEntropy q + q * Real.log ((n - 2 : ℕ) : ℝ) =
          Real.log ((n - 1 : ℕ) : ℝ) := by
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
          h1mq_eq, hq_eq, Real.log_div hnm2_pos.ne' hMpos.ne', Real.log_div one_ne_zero hMpos.ne',
          Real.log_one]
        have h1 : ((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) + 1 / ((n - 1 : ℕ) : ℝ) = 1 := by
          rw [← add_div, hM]; field_simp [hMpos.ne']; ring
        calc -(((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
              (Real.log ((n - 2 : ℕ) : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) +
            -(1 / ((n - 1 : ℕ) : ℝ)) * (0 - Real.log ((n - 1 : ℕ) : ℝ)) +
            ((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) * Real.log ((n - 2 : ℕ) : ℝ)
            = (((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) + 1 / ((n - 1 : ℕ) : ℝ)) *
                Real.log ((n - 1 : ℕ) : ℝ) := by ring
          _ = Real.log ((n - 1 : ℕ) : ℝ) := by rw [h1, one_mul]
      have hga_le : Real.binEntropy avgErr + avgErr * Real.log ((n - 2 : ℕ) : ℝ) ≤
          Real.binEntropy q + q * Real.log ((n - 2 : ℕ) : ℝ) := by
        rw [hgq]
        by_cases ha0 : avgErr = 0
        · rw [ha0, Real.binEntropy_zero, zero_mul, add_zero]
          exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n - 1 by omega))
        · have ha_pos : 0 < avgErr := lt_of_le_of_ne havgErr0 (Ne.symm ha0)
          have h1ma_pos : 0 < 1 - avgErr := by linarith
          have hl1 : Real.log (q / avgErr) ≤ q / avgErr - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hq_pos ha_pos)
          have hl2 : Real.log ((1 - q) / (1 - avgErr)) ≤ (1 - q) / (1 - avgErr) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos h1mq_pos h1ma_pos)
          have hm1 : avgErr * Real.log (q / avgErr) ≤ q - avgErr := by
            have := mul_le_mul_of_nonneg_left hl1 ha_pos.le
            have heq : avgErr * (q / avgErr - 1) = q - avgErr := by field_simp [ha_pos.ne']
            linarith
          have hm2 : (1 - avgErr) * Real.log ((1 - q) / (1 - avgErr)) ≤ (1 - q) - (1 - avgErr) := by
            have := mul_le_mul_of_nonneg_left hl2 h1ma_pos.le
            have heq : (1 - avgErr) * ((1 - q) / (1 - avgErr) - 1) = (1 - q) - (1 - avgErr) := by
              field_simp [h1ma_pos.ne']
            linarith
          rw [Real.log_div hq_pos.ne' ha_pos.ne', hq_eq, Real.log_div hnm2_pos.ne' hMpos.ne'] at hm1
          rw [Real.log_div h1mq_pos.ne' h1ma_pos.ne', h1mq_eq,
            Real.log_div one_ne_zero hMpos.ne', Real.log_one] at hm2
          rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
          nlinarith
      -- Express `δ = (1 - t) * avgErr + t * q` and apply concavity of `Real.binEntropy`
      set t : ℝ := (δ - avgErr) / (q - avgErr)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hqa_pos.le
      have ht1 : t ≤ 1 := (div_le_one hqa_pos).2 (by linarith)
      have hcomb : (1 - t) * avgErr + t * q = δ := by dsimp [t]; field_simp [hqa_pos.ne']; ring
      have hconc := Real.strictConcave_binEntropy.concaveOn.2
        (show avgErr ∈ Set.Icc (0 : ℝ) 1 from ⟨havgErr0, by linarith⟩)
        (show q ∈ Set.Icc (0 : ℝ) 1 from ⟨hq_pos.le, hq_lt1.le⟩)
        (sub_nonneg.2 ht1) ht0 (by ring)
      simp only [smul_eq_mul, hcomb] at hconc
      have hf_le : Real.binEntropy avgErr + avgErr * Real.log ((n - 2 : ℕ) : ℝ) ≤
          Real.binEntropy δ + δ * Real.log ((n - 2 : ℕ) : ℝ) := by
        have hlin : (1 - t) * (avgErr * Real.log ((n - 2 : ℕ) : ℝ)) +
            t * (q * Real.log ((n - 2 : ℕ) : ℝ)) = δ * Real.log ((n - 2 : ℕ) : ℝ) := by
          rw [← hcomb]; ring
        nlinarith
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [← mul_le_mul_iff_left₀ hl2, add_mul, add_mul, binEntropyBits_mul_log_two,
        binEntropyBits_mul_log_two, Real.logb, mul_assoc, mul_assoc,
        div_mul_cancel₀ _ hl2.ne']
      exact hf_le
  -- Relate `∑ t, (A.dist t).toReal * E[Q_t]` to `A.expectedQueries`
  have hexp_mix : ∀ x : Fin (n - 1),
      A.expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) =
        ∑ t ∈ S, (A.dist t).toReal *
          (RandQueryAlg.ofTree t).expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x) := by
    intro x
    set p := fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x
    have hfinA : (A.runWithCount p).support.Finite := A.support_runWithCount_finite p
    let SA := hfinA.toFinset
    have hA_eq : A.expectedQueries p = ∑ z ∈ SA, ((A.runWithCount p) z).toReal * (z.2 : ℝ) := by
      rw [RandQueryAlg.expectedQueries_eq]
      refine tsum_eq_sum fun z hz => ?_
      rw [((A.runWithCount p).apply_eq_zero_iff z).2 fun hm => hz (hfinA.mem_toFinset.2 hm),
        ENNReal.toReal_zero, zero_mul]
    have hApp : ∀ z, ((A.runWithCount p) z).toReal =
        ∑ t ∈ S, (A.dist t).toReal * ((t.runWithCount p) z).toReal := by
      intro z
      rw [RandQueryAlg.runWithCount_eq, PMF.bind_apply]
      have hts : ∑' t, A.dist t * (t.runWithCount p) z =
        ∑ t ∈ S, A.dist t * (t.runWithCount p) z := by
        refine tsum_eq_sum fun t ht => ?_
        rw [(A.dist.apply_eq_zero_iff t).2 fun hm => ht (A.finite_support.mem_toFinset.2 hm),
          zero_mul]
      rw [hts, ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun t _ => ENNReal.toReal_mul
    rw [hA_eq]
    simp_rw [hApp, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    rw [RandQueryAlg.expectedQueries_eq, RandQueryAlg.runWithCount_ofTree]
    refine (tsum_eq_sum fun z hz => ?_).symm
    have hnot : z ∉ (t.runWithCount p).support := by
      intro hmem
      apply hz
      refine hfinA.mem_toFinset.2 ?_
      rw [RandQueryAlg.runWithCount_eq, PMF.mem_support_bind_iff]
      exact ⟨t, A.finite_support.mem_toFinset.1 ht, hmem⟩
    rw [((t.runWithCount p).apply_eq_zero_iff z).2 hnot, ENNReal.toReal_zero, zero_mul]
  -- Combine weighted sum over `t ∈ S`
  have hsum_t : Real.logb 2 ((n - 1 : ℕ) : ℝ) - binEntropyBits avgErr -
        avgErr * Real.logb 2 ((n - 2 : ℕ) : ℝ) ≤
      ((∑ x : Fin (n - 1),
        A.expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)) / ((n - 1 : ℕ) : ℝ)) *
        bacCapacity τ ε := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ S) =>
      mul_le_mul_of_nonneg_left (htree t) (ENNReal.toReal_nonneg (a := A.dist t))
    have hlhs_eq : ∑ t ∈ S, (A.dist t).toReal * (Real.logb 2 ((n - 1 : ℕ) : ℝ) -
          binEntropyBits (errOf t) - errOf t * Real.logb 2 ((n - 2 : ℕ) : ℝ)) =
        Real.logb 2 ((n - 1 : ℕ) : ℝ) - (∑ t ∈ S, (A.dist t).toReal * binEntropyBits (errOf t)) -
          avgErr * Real.logb 2 ((n - 2 : ℕ) : ℝ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hterm1 : ∑ t ∈ S, (A.dist t).toReal * Real.logb 2 ((n - 1 : ℕ) : ℝ) =
          Real.logb 2 ((n - 1 : ℕ) : ℝ) := by rw [← Finset.sum_mul, hmass, one_mul]
      have hterm3 : ∑ t ∈ S, (A.dist t).toReal * (errOf t * Real.logb 2 ((n - 2 : ℕ) : ℝ)) =
          avgErr * Real.logb 2 ((n - 2 : ℕ) : ℝ) := by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        rfl
      rw [hterm1, hterm3]
    have hrhs_eq : ∑ t ∈ S, (A.dist t).toReal * (((∑ x : Fin (n - 1),
          (RandQueryAlg.ofTree t).expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)) /
            ((n - 1 : ℕ) : ℝ)) * bacCapacity τ ε) =
        ((∑ x : Fin (n - 1),
          A.expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)) / ((n - 1 : ℕ) : ℝ)) *
          bacCapacity τ ε := by
      calc ∑ t ∈ S, (A.dist t).toReal * (((∑ x : Fin (n - 1),
            (RandQueryAlg.ofTree t).expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)) /
              ((n - 1 : ℕ) : ℝ)) * bacCapacity τ ε)
          = (∑ t ∈ S, (A.dist t).toReal * ((∑ x : Fin (n - 1),
              (RandQueryAlg.ofTree t).expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)) /
                ((n - 1 : ℕ) : ℝ))) * bacCapacity τ ε := by
            simp_rw [← mul_assoc, ← Finset.sum_mul]
        _ = ((∑ t ∈ S, ∑ x : Fin (n - 1), (A.dist t).toReal *
              (RandQueryAlg.ofTree t).expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)) /
              ((n - 1 : ℕ) : ℝ)) * bacCapacity τ ε := by
            congr 1
            simp_rw [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
        _ = ((∑ x : Fin (n - 1),
              A.expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε x)) / ((n - 1 : ℕ) : ℝ)) *
              bacCapacity τ ε := by
            congr 2
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => (hexp_mix x).symm
    rw [hlhs_eq, hrhs_eq] at h1
    linarith
  rw [div_le_iff₀ hcpos]
  linarith

/-- **Repaired Theorem `thm:ipnbscorollary`** (Weak converse for all `n ≥ 3` and all `δ : ℝ`):
fixes the mis-parenthesization in `main.tex:1217` (`(1 - δ) lg(n - 2) - 1` vs
`(1 - δ)(lg(n - 2) - 1)`), holding unconditionally for all `δ : ℝ` (including `δ ∈ [0, 1]`). -/
theorem weakConverse_repaired {n : ℕ} (hn : 3 ≤ n) {τ ε δ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (A : RandQueryAlg n (Fin (n - 1)))
    (hsucc : ∀ xStar : Fin (n - 1),
      1 - δ ≤ A.successProb (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) τ ε) :
    ((1 - δ) * Real.logb 2 ((n - 2 : ℕ) : ℝ) - 1) / bacCapacity τ ε ≤
      (∑ xStar : Fin (n - 1),
        A.expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar)) / ((n - 1 : ℕ) : ℝ) := by
  have hcpos : 0 < bacCapacity τ ε := bacCapacity_pos hτ0 hτ1 hε0 hε
  have hMpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  by_cases hδhi : δ ≤ 1 - 1 / ((n - 1 : ℕ) : ℝ)
  · have hfano := weakConverse_fano hn hτ0 hτ1 hε0 hε hδhi A hsucc
    refine le_trans ?_ hfano
    refine div_le_div_of_nonneg_right ?_ hcpos.le
    have hlog_le : Real.logb 2 ((n - 2 : ℕ) : ℝ) ≤ Real.logb 2 ((n - 1 : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast (show 0 < n - 2 by omega))
        (by exact_mod_cast (show n - 2 ≤ n - 1 by omega))
    have hH_le : binEntropyBits δ ≤ 1 := binEntropyBits_le_one δ
    linarith
  · -- When `δ > 1 - 1 / (n - 1)`, `(1 - δ) * lg(n - 2) < lg(n - 2) / (n - 1) ≤ 1`!
    push Not at hδhi
    have hnum_le0 : (1 - δ) * Real.logb 2 ((n - 2 : ℕ) : ℝ) - 1 ≤ 0 := by
      have hlog_le : Real.logb 2 ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        have hlt : n - 2 < 2 ^ (n - 1) :=
          (Nat.lt_two_pow_self (n := n - 2)).trans (Nat.pow_lt_pow_right one_lt_two (by omega))
        calc Real.logb 2 ((n - 2 : ℕ) : ℝ)
            ≤ Real.logb 2 ((2 : ℝ) ^ (n - 1)) :=
              Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 (by omega))
                (by exact_mod_cast hlt.le)
          _ = ((n - 1 : ℕ) : ℝ) := by
              rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      have h1md : 1 - δ < 1 / ((n - 1 : ℕ) : ℝ) := by linarith
      have hlog_nn : 0 ≤ Real.logb 2 ((n - 2 : ℕ) : ℝ) :=
        Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ n - 2 by omega))
      have hmul : (1 - δ) * Real.logb 2 ((n - 2 : ℕ) : ℝ) ≤
          (1 / ((n - 1 : ℕ) : ℝ)) * ((n - 1 : ℕ) : ℝ) :=
        mul_le_mul h1md.le hlog_le hlog_nn (div_nonneg zero_le_one hMpos.le)
      rw [one_div_mul_cancel hMpos.ne'] at hmul
      linarith
    have hnn : 0 ≤ (∑ xStar : Fin (n - 1),
        A.expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar)) / ((n - 1 : ℕ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun x _ => RandQueryAlg.expectedQueries_nonneg _ _) hMpos.le
    exact (div_nonpos_of_nonpos_of_nonneg hnum_le0 hcpos.le).trans hnn

/-- **Small-`δ` Literal Weak Converse (`thm:ipnbscorollary`)**:
Whenever `binEntropyBits δ ≤ 1 - δ` (in particular, for every `δ ∈ [0, 1 / 5]`), the literal
formula `(1 - δ) (lg(n - 2) - 1) / C_{τ, ε}` of Theorem `thm:ipnbscorollary` holds unconditionally
for all `n ≥ 3`. -/
theorem weakConverse_of_binEntropy_le {n : ℕ} (hn : 3 ≤ n) {τ ε δ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hδhi : δ ≤ 1 - 1 / ((n - 1 : ℕ) : ℝ))
    (hH : binEntropyBits δ ≤ 1 - δ)
    (A : RandQueryAlg n (Fin (n - 1)))
    (hsucc : ∀ xStar : Fin (n - 1),
      1 - δ ≤ A.successProb (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) τ ε) :
    (1 - δ) * (Real.logb 2 ((n - 2 : ℕ) : ℝ) - 1) / bacCapacity τ ε ≤
      (∑ xStar : Fin (n - 1),
        A.expectedQueries (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar)) / ((n - 1 : ℕ) : ℝ) := by
  have hcpos : 0 < bacCapacity τ ε := bacCapacity_pos hτ0 hτ1 hε0 hε
  have hfano := weakConverse_fano hn hτ0 hτ1 hε0 hε hδhi A hsucc
  refine le_trans ?_ hfano
  refine div_le_div_of_nonneg_right ?_ hcpos.le
  have hlog_le : Real.logb 2 ((n - 2 : ℕ) : ℝ) ≤ Real.logb 2 ((n - 1 : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast (show 0 < n - 2 by omega))
      (by exact_mod_cast (show n - 2 ≤ n - 1 by omega))
  linarith

end Papers.arxiv_2311_00840
