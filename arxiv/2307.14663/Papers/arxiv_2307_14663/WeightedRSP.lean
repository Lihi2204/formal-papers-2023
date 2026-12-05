module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haim Kaplan, Matthew J. Katz, Rachel Saban,
   Micha Sharir, "The Unweighted and Weighted Reverse Shortest Path Problem for Disk Graphs",
   arXiv:2307.14663, https://arxiv.org/abs/2307.14663. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14663.RspOptimization
public import Papers.arxiv_2307_14663.WeightedInterDisk
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted reverse shortest path optimization (`arXiv:2307.14663`, Section 4.2)

This module formalizes Section 4.2 of `arXiv:2307.14663` (`main.tex:860-876`):
1. Balanced binary search compilation `compileBinSearch` and the general parametric weighted
   Dijkstra compiler `compileThresholdDijkstra`, producing a `ParamProg Bool` whose critical values
   lie strictly in `insert 0 Crit` and whose `maxCost` is `O(n · (opCost + log n))`.
2. Compiled parametric weighted Dijkstra programs for all weighted variants:
   - proximity graphs under inter-disk or inter-center weights (`compileWeightedProximityDijkstra`),
   - additive radius scaling under inter-center weights (`compileWeightedAddScaleDijkstra`),
   - multiplicative radius scaling under inter-center weights (`compileWeightedMulScaleDijkstra`),
   - unit disk graphs under Euclidean weights (`compileWeightedUnitDiskDijkstra`).
3. Existence and attainment of optimal weighted RSP thresholds
   (`exists_optThreshold_weighted_proximity`, `exists_optThreshold_weighted_unitDisk`).
4. **Theorem 5** (`thm:gen-uweighted2`, `main.tex:871-875`): `gen_uweighted2`, establishing exact
   Las Vegas `O*(n^{5/4})` randomized expected time for all arbitrary-disk weighted variants and
   `O*(n^{6/5})` randomized expected time for weighted unit disk graphs.

## Main definitions

* `Papers.arxiv_2307_14663.compileBinSearch`, `compileThresholdDijkstra`: parametric weighted
  Dijkstra compiler into `ParamProg Bool`.
* `Papers.arxiv_2307_14663.compileWeightedProximityDijkstra`, `compileWeightedAddScaleDijkstra`,
  `compileWeightedMulScaleDijkstra`, `compileWeightedUnitDiskDijkstra`: compiled weighted decision
  programs.

## Main results

* `Papers.arxiv_2307_14663.compileThresholdDijkstra_spec`: exact evaluation, critical-value
  containment, and `maxCost` bound.
* `Papers.arxiv_2307_14663.gen_uweighted2`: Theorem 5 (`thm:gen-uweighted2`,
  `main.tex:871-875`).
-/

public section

namespace Papers.arxiv_2307_14663

open Filter Asymptotics
open scoped NNReal ENNReal

/-! ### Balanced binary search and parametric weighted Dijkstra compiler -/

/-- Balanced binary search compiled into `ParamProg Bool`: locates the unique split index
`idx ∈ [lo, hi]` of the unknown parameter `r` in a sorted list `cs` using at most `fuel`
comparisons against elements of `cs`, then runs `leaf idx`. -/
noncomputable def compileBinSearch (cs : List ℝ) (leaf : ℕ → ParamProg Bool) :
    ℕ → ℕ → ℕ → ParamProg Bool
  | 0, lo, _ => leaf lo
  | fuel + 1, lo, hi =>
    if _hlt : lo < hi then
      let mid := (lo + hi) / 2
      if hmid : mid < cs.length then
        let leftP := compileBinSearch cs leaf fuel lo mid
        let rightP := compileBinSearch cs leaf fuel (mid + 1) hi
        ParamProg.cmp cs[mid] leftP rightP rightP
      else leaf lo
    else leaf lo

private theorem compileBinSearch_eval (cs : List ℝ) (hsort : cs.Pairwise (· ≤ ·))
    (leaf : ℕ → ParamProg Bool) (r : ℝ) :
    ∀ (fuel lo hi : ℕ), lo ≤ hi → hi ≤ cs.length → hi - lo < 2 ^ fuel →
      (∀ j (hj : j < cs.length), j < lo → cs[j] ≤ r) →
      (∀ j (hj : j < cs.length), hi ≤ j → r < cs[j]) →
      ∃ idx, idx ≤ cs.length ∧
        (∀ j (hj : j < cs.length), j < idx ↔ cs[j] ≤ r) ∧
        (compileBinSearch cs leaf fuel lo hi).eval r = (leaf idx).eval r := by
  have hmono : ∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≤ j → cs[i] ≤ cs[j] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort i j hi hj hlt
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hle hhi hpow hlow hhigh
    have hEq : lo = hi := by simp at hpow; omega
    subst hEq
    refine ⟨lo, hhi, fun j hj => ?_, rfl⟩
    constructor
    · exact hlow j hj
    · intro hcr; by_contra hge; linarith [hhigh j hj (not_lt.mp hge)]
  | succ fuel ih =>
    intro lo hi hle hhi hpow hlow hhigh
    simp only [compileBinSearch]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      set mid := (lo + hi) / 2
      have hmid_lt : mid < cs.length := by omega
      simp only [hmid_lt, ↓reduceDIte]
      by_cases hrmid : r < cs[mid]
      · have hleft_pow : mid - lo < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        obtain ⟨idx, hidx_le, hidx_iff, hev⟩ := ih lo mid (by omega) (by omega) hleft_pow hlow
          (fun j hj hjm => lt_of_lt_of_le hrmid (hmono mid j hmid_lt hj hjm))
        refine ⟨idx, hidx_le, hidx_iff, ?_⟩
        rw [ParamProg.eval_cmp_lt hrmid, hev]
      · have hmid_le : cs[mid] ≤ r := not_lt.mp hrmid
        have hright_pow : hi - (mid + 1) < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        obtain ⟨idx, hidx_le, hidx_iff, hev⟩ := ih (mid + 1) hi (by omega) hhi hright_pow
          (fun j hj hjm => (hmono j mid hj hmid_lt (by omega)).trans hmid_le) hhigh
        refine ⟨idx, hidx_le, hidx_iff, ?_⟩
        rcases lt_or_eq_of_le hmid_le with hgt | heq
        · rw [ParamProg.eval_cmp_gt hgt, hev]
        · rw [← heq, ParamProg.eval_cmp_eq, heq, hev]
    · simp only [hlt, ↓reduceDIte]
      have hEq : lo = hi := by omega
      subst hEq
      refine ⟨lo, hhi, fun j hj => ?_, rfl⟩
      constructor
      · exact hlow j hj
      · intro hcr; by_contra hge; linarith [hhigh j hj (not_lt.mp hge)]

private theorem compileBinSearch_crits_cost {Crit : Finset ℝ} (cs : List ℝ)
    (hcs : ∀ c ∈ cs, c ∈ Crit) (leaf : ℕ → ParamProg Bool) (M : ℕ)
    (hleaf : ∀ j, (leaf j).AllCritsIn Crit ∧ (leaf j).maxCost ≤ M) :
    ∀ (fuel lo hi : ℕ),
      (compileBinSearch cs leaf fuel lo hi).AllCritsIn Crit ∧
      (compileBinSearch cs leaf fuel lo hi).maxCost ≤ fuel + M := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo _
    exact ⟨(hleaf lo).1, by simpa [compileBinSearch] using (hleaf lo).2⟩
  | succ fuel ih =>
    intro lo hi
    simp only [compileBinSearch]
    split_ifs with hlt hmid
    · have hl := ih lo ((lo + hi) / 2)
      have hr := ih ((lo + hi) / 2 + 1) hi
      rw [ParamProg.allCritsIn_cmp, ParamProg.maxCost_cmp]
      refine ⟨⟨hcs _ (List.getElem_mem hmid), hl.1, hr.1, hr.1⟩, ?_⟩
      have hmax : max (compileBinSearch cs leaf fuel lo ((lo + hi) / 2)).maxCost
          (max (compileBinSearch cs leaf fuel ((lo + hi) / 2 + 1) hi).maxCost
            (compileBinSearch cs leaf fuel ((lo + hi) / 2 + 1) hi).maxCost) ≤ fuel + M :=
        max_le hl.2 (max_le hr.2 hr.2)
      omega
    · exact ⟨(hleaf lo).1, by have := (hleaf lo).2; omega⟩
    · exact ⟨(hleaf lo).1, by have := (hleaf lo).2; omega⟩

/-- Parametric weighted Dijkstra loop compiled into `ParamProg Bool`: at each step performs a
binary search over the sorted critical values crossing `R × U` (charging `opCost` ticks for the
dynamic constrained BCP update/query), extracts the exact constrained closest pair, and settles
one vertex from `U` into `R`. -/
noncomputable def compileThresholdDijkstraLoop {n : ℕ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (edgeW : Fin n → Fin n → ℝ≥0) (t : Fin n) (wBound : ℝ≥0) :
    ℕ → Finset (Fin n) → Finset (Fin n) → (Fin n → ℝ) → ParamProg Bool
  | 0, R, _, δ =>
    .done (@decide (t ∈ R ∧ δ t ≤ (wBound : ℝ)) (Classical.propDecidable _))
  | fuel + 1, R, U, δ =>
    let threshPairs := (R ×ˢ U).filter (fun p => hasThresh p.1 p.2 = true)
    let cs : List ℝ := (threshPairs.image (fun p => thresh p.1 p.2)).sort (· ≤ ·)
    let leaf : ℕ → ParamProg Bool := fun idx =>
      let active :=
        if _h0 : 0 < idx then
          if hlt : idx - 1 < cs.length then
            (R ×ˢ U).filter (fun p =>
              isFreeAdj p.1 p.2 = true ∨
                (hasThresh p.1 p.2 = true ∧
                  @decide (thresh p.1 p.2 ≤ cs[idx - 1]) (Classical.propDecidable _) = true))
          else
            (R ×ˢ U).filter (fun p => isFreeAdj p.1 p.2 = true ∨ hasThresh p.1 p.2 = true)
        else
          (R ×ˢ U).filter (fun p => isFreeAdj p.1 p.2 = true)
      match minByFinset active (fun p => δ p.1 + (edgeW p.1 p.2 : ℝ)) with
      | none => .done (@decide (t ∈ R ∧ δ t ≤ (wBound : ℝ)) (Classical.propDecidable _))
      | some (u, v) =>
        compileThresholdDijkstraLoop opCost isFreeAdj hasThresh thresh edgeW t wBound
          fuel (insert v R) (U.erase v) (Function.update δ v (δ u + (edgeW u v : ℝ)))
    ParamProg.ticks opCost (compileBinSearch cs leaf (Nat.log 2 cs.length + 1) 0 cs.length)

/-- Full parametric weighted Dijkstra decision program: returns `false` on `r < 0`, and tests
`optDist (G r) edgeW s t ≤ wBound` on `r ≥ 0` using comparisons only in `insert 0 Crit`. -/
noncomputable def compileThresholdDijkstra {n : ℕ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (edgeW : Fin n → Fin n → ℝ≥0) (s t : Fin n) (wBound : ℝ≥0) : ParamProg Bool :=
  let core := compileThresholdDijkstraLoop opCost isFreeAdj hasThresh thresh edgeW t wBound
    n {s} (Finset.univ.erase s) (fun _ => 0)
  ParamProg.cmp 0 (.done false) core core

private theorem compileThresholdDijkstraLoop_eval {n : ℕ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (edgeW : Fin n → Fin n → ℝ≥0) (G : SimpleGraph (Fin n)) (r : ℝ)
    (hG : ∀ u v, G.Adj u v ↔
      isFreeAdj u v = true ∨ (hasThresh u v = true ∧ thresh u v ≤ r))
    (s t : Fin n) (wBound : ℝ≥0) :
    ∀ (fuel : ℕ) (R U : Finset (Fin n)) (δ : Fin n → ℝ),
      s ∈ R → U = Finset.univ \ R →
      (∀ u ∈ R, 0 ≤ δ u ∧ ENNReal.ofReal (δ u) = optDist G edgeW s u) →
      U.card ≤ fuel →
      ((compileThresholdDijkstraLoop opCost isFreeAdj hasThresh thresh edgeW t wBound
          fuel R U δ).eval r = true ↔ optDist G edgeW s t ≤ (wBound : ℝ≥0∞)) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro R U δ _ hU hdist hfuel
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    have htR : t ∈ R := by
      by_contra hnt
      have : t ∈ U := by rw [hU]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnt⟩
      rw [hU0] at this; exact Finset.notMem_empty t this
    simp only [compileThresholdDijkstraLoop, ParamProg.eval_done, decide_eq_true_eq, htR, true_and]
    rw [← (hdist t htR).2, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff wBound.coe_nonneg]
  | succ fuel ih =>
    intro R U δ hsR hU hdist hfuel
    simp only [compileThresholdDijkstraLoop, ParamProg.eval_ticks]
    set threshPairs := (R ×ˢ U).filter (fun p => hasThresh p.1 p.2 = true)
    set cs : List ℝ := (threshPairs.image (fun p => thresh p.1 p.2)).sort (· ≤ ·)
    have hcs_sort : cs.Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
    have hpow : cs.length - 0 < 2 ^ (Nat.log 2 cs.length + 1) := by
      rw [Nat.sub_zero]; exact Nat.lt_pow_succ_log_self (by norm_num) cs.length
    obtain ⟨idx, hidx_le, hidx_iff, hev_bs⟩ :=
      compileBinSearch_eval cs hcs_sort _ r (Nat.log 2 cs.length + 1) 0 cs.length
        (Nat.zero_le _) le_rfl hpow (fun _ _ h => absurd h (Nat.not_lt_zero _))
        (fun j hj hge => absurd hge (not_le_of_gt hj))
    rw [hev_bs]
    have hactive_eq : ∀ p : Fin n × Fin n,
        p ∈ (if _h0 : 0 < idx then
          if hlt : idx - 1 < cs.length then
            (R ×ˢ U).filter (fun p =>
              isFreeAdj p.1 p.2 = true ∨
                (hasThresh p.1 p.2 = true ∧
                  @decide (thresh p.1 p.2 ≤ cs[idx - 1]) (Classical.propDecidable _) = true))
          else
            (R ×ˢ U).filter (fun p => isFreeAdj p.1 p.2 = true ∨ hasThresh p.1 p.2 = true)
        else
          (R ×ˢ U).filter (fun p => isFreeAdj p.1 p.2 = true)) ↔
        p ∈ R ×ˢ U ∧ G.Adj p.1 p.2 := by
      intro p
      have hmem_cs : p ∈ R ×ˢ U → hasThresh p.1 p.2 = true →
          ∃ j, ∃ hj : j < cs.length, cs[j] = thresh p.1 p.2 := by
        intro hp hht
        have h1 : thresh p.1 p.2 ∈ cs := by
          rw [Finset.mem_sort]
          exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hht⟩, rfl⟩
        exact List.mem_iff_getElem.mp h1
      split_ifs with h0 hlt
      · simp only [Finset.mem_filter, decide_eq_true_eq, hG]
        constructor
        · rintro ⟨hp, hfree | ⟨hht, hle⟩⟩
          · exact ⟨hp, Or.inl hfree⟩
          · have hcs_le : cs[idx - 1] ≤ r := (hidx_iff (idx - 1) hlt).mp (by omega)
            exact ⟨hp, Or.inr ⟨hht, hle.trans hcs_le⟩⟩
        · rintro ⟨hp, hfree | ⟨hht, hle⟩⟩
          · exact ⟨hp, Or.inl hfree⟩
          · refine ⟨hp, Or.inr ⟨hht, ?_⟩⟩
            obtain ⟨j, hj, hcj⟩ := hmem_cs hp hht
            have hj_lt : j < idx := (hidx_iff j hj).mpr (hcj.symm ▸ hle)
            have hj_le : j ≤ idx - 1 := by omega
            rcases eq_or_lt_of_le hj_le with rfl | hj_lt'
            · exact hcj.symm.le
            · rw [← hcj]
              exact List.pairwise_iff_getElem.mp hcs_sort j (idx - 1) hj hlt hj_lt'
      · omega
      · simp only [Finset.mem_filter, hG]
        constructor
        · rintro ⟨hp, hfree⟩; exact ⟨hp, Or.inl hfree⟩
        · rintro ⟨hp, hfree | ⟨hht, hle⟩⟩
          · exact ⟨hp, hfree⟩
          · obtain ⟨j, hj, hcj⟩ := hmem_cs hp hht
            have hj_lt : j < idx := (hidx_iff j hj).mpr (hcj.symm ▸ hle)
            omega
    set active :=
      if _h0 : 0 < idx then
        if hlt : idx - 1 < cs.length then
          (R ×ˢ U).filter (fun p =>
            isFreeAdj p.1 p.2 = true ∨
              (hasThresh p.1 p.2 = true ∧
                @decide (thresh p.1 p.2 ≤ cs[idx - 1]) (Classical.propDecidable _) = true))
        else
          (R ×ˢ U).filter (fun p => isFreeAdj p.1 p.2 = true ∨ hasThresh p.1 p.2 = true)
      else
        (R ×ˢ U).filter (fun p => isFreeAdj p.1 p.2 = true)
    cases hmin : minByFinset active (fun p => δ p.1 + (edgeW p.1 p.2 : ℝ)) with
    | none =>
      have hact_empty : active = ∅ := (minByFinset_eq_none_iff _ _).mp hmin
      simp only [ParamProg.eval_done, decide_eq_true_eq]
      by_cases htR : t ∈ R
      · simp only [htR, true_and]
        rw [← (hdist t htR).2, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_le_ofReal_iff wBound.coe_nonneg]
      · simp only [htR, false_and, false_iff]
        have hunreach : ¬ G.Reachable s t := by
          rintro ⟨walk⟩
          obtain ⟨a, b, haR, hbR, hab, _⟩ :=
            exists_cut_edge_from_source edgeW R hsR htR walk
          have hbU : b ∈ U := by rw [hU]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbR⟩
          have hmem : (a, b) ∈ active :=
            (hactive_eq (a, b)).mpr ⟨Finset.mem_product.mpr ⟨haR, hbU⟩, hab⟩
          rw [hact_empty] at hmem
          exact Finset.notMem_empty _ hmem
        rw [(optDist_eq_top_iff_not_reachable G edgeW s t).mpr hunreach]
        exact not_le_of_gt ENNReal.coe_lt_top
    | some p =>
      rcases p with ⟨u, v⟩
      obtain ⟨huv_prod, huv_adj⟩ := (hactive_eq (u, v)).mp (minByFinset_mem hmin)
      have huR : u ∈ R := (Finset.mem_product.mp huv_prod).1
      have hvU : v ∈ U := (Finset.mem_product.mp huv_prod).2
      have hv_notR : v ∉ R := by rw [hU] at hvU; exact (Finset.mem_sdiff.mp hvU).2
      set dv := δ u + (edgeW u v : ℝ)
      have hdv_nonneg : 0 ≤ dv := add_nonneg (hdist u huR).1 (edgeW u v).coe_nonneg
      have hdv_opt : ENNReal.ofReal dv = optDist G edgeW s v := by
        refine le_antisymm ?_ ?_
        · refine le_optDist_of_forall_walk edgeW fun walk => ?_
          obtain ⟨a, b, haR, hbR, hab, hcut⟩ :=
            exists_cut_edge_from_source edgeW R hsR hv_notR walk
          have hbU : b ∈ U := by rw [hU]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbR⟩
          have hab_act : (a, b) ∈ active :=
            (hactive_eq (a, b)).mpr ⟨Finset.mem_product.mpr ⟨haR, hbU⟩, hab⟩
          have hmin_le : dv ≤ δ a + (edgeW a b : ℝ) := minByFinset_le hmin hab_act
          have hle_ab : ENNReal.ofReal dv ≤ optDist G edgeW s a + (edgeW a b : ℝ≥0∞) := by
            rw [← (hdist a haR).2, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_add (hdist a haR).1 (edgeW a b).coe_nonneg]
            exact ENNReal.ofReal_le_ofReal hmin_le
          exact hle_ab.trans hcut
        · have h1 := optDist_le_add_edge (s := s) edgeW huv_adj
          rw [← (hdist u huR).2, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_add (hdist u huR).1 (edgeW u v).coe_nonneg] at h1
          exact h1
      have hU' : U.erase v = Finset.univ \ insert v R := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          true_and, not_or, hU]
      have hdist' : ∀ x ∈ insert v R,
          0 ≤ Function.update δ v dv x ∧
          ENNReal.ofReal (Function.update δ v dv x) = optDist G edgeW s x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxR
        · simpa using ⟨hdv_nonneg, hdv_opt⟩
        · have hxv : x ≠ v := fun h => hv_notR (h ▸ hxR)
          simpa [hxv] using hdist x hxR
      have hcard' : (U.erase v).card ≤ fuel := by
        have := Finset.card_erase_of_mem hvU
        have := Finset.one_le_card.mpr ⟨v, hvU⟩
        omega
      exact ih (insert v R) (U.erase v) (Function.update δ v dv)
        (Finset.mem_insert_of_mem hsR) hU' hdist' hcard'

private theorem compileThresholdDijkstraLoop_crits_cost {n : ℕ} {Crit : Finset ℝ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (hCrit : ∀ u v, hasThresh u v = true → thresh u v ∈ Crit)
    (edgeW : Fin n → Fin n → ℝ≥0) (t : Fin n) (wBound : ℝ≥0) :
    ∀ (fuel : ℕ) (R U : Finset (Fin n)) (δ : Fin n → ℝ),
      (compileThresholdDijkstraLoop opCost isFreeAdj hasThresh thresh edgeW t wBound
        fuel R U δ).AllCritsIn Crit ∧
      (compileThresholdDijkstraLoop opCost isFreeAdj hasThresh thresh edgeW t wBound
        fuel R U δ).maxCost ≤ fuel * (opCost + 2 * (Nat.log 2 n + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro R U δ
    simp only [compileThresholdDijkstraLoop, ParamProg.maxCost_done, zero_mul]
    exact ⟨ParamProg.allCritsIn_done _ _, le_rfl⟩
  | succ fuel ih =>
    intro R U δ
    simp only [compileThresholdDijkstraLoop, ParamProg.allCritsIn_ticks, ParamProg.maxCost_ticks]
    set threshPairs := (R ×ˢ U).filter (fun p => hasThresh p.1 p.2 = true)
    set cs : List ℝ := (threshPairs.image (fun p => thresh p.1 p.2)).sort (· ≤ ·)
    have hcs_crit : ∀ c ∈ cs, c ∈ Crit := by
      intro c hc
      rw [Finset.mem_sort, Finset.mem_image] at hc
      obtain ⟨p, hp, rfl⟩ := hc
      exact hCrit p.1 p.2 (Finset.mem_filter.mp hp).2
    have hcs_len : cs.length ≤ n ^ 2 := by
      calc cs.length = (threshPairs.image (fun p => thresh p.1 p.2)).card := Finset.length_sort _
        _ ≤ threshPairs.card := Finset.card_image_le
        _ ≤ (R ×ˢ U).card := Finset.card_filter_le _ _
        _ ≤ (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).card :=
            Finset.card_le_card (Finset.product_subset_product (Finset.subset_univ _)
              (Finset.subset_univ _))
        _ = n ^ 2 := by simp [sq]
    have hlog_le : Nat.log 2 cs.length + 1 ≤ 2 * (Nat.log 2 n + 1) := by
      by_cases h0 : cs.length = 0
      · rw [h0]; simp; omega
      · have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        have hsq_lt : n ^ 2 < 2 ^ (2 * (Nat.log 2 n + 1)) := by
          calc n ^ 2 < (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.pow_lt_pow_left hn_lt (by norm_num)
            _ = 2 ^ (2 * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_comm]
        have hlt : Nat.log 2 cs.length < 2 * (Nat.log 2 n + 1) :=
          Nat.log_lt_of_lt_pow h0 (lt_of_le_of_lt hcs_len hsq_lt)
        omega
    let leaf : ℕ → ParamProg Bool := fun idx =>
      let active :=
        if _h0 : 0 < idx then
          if hlt : idx - 1 < cs.length then
            (R ×ˢ U).filter (fun p =>
              isFreeAdj p.1 p.2 = true ∨
                (hasThresh p.1 p.2 = true ∧
                  @decide (thresh p.1 p.2 ≤ cs[idx - 1]) (Classical.propDecidable _) = true))
          else
            (R ×ˢ U).filter (fun p => isFreeAdj p.1 p.2 = true ∨ hasThresh p.1 p.2 = true)
        else
          (R ×ˢ U).filter (fun p => isFreeAdj p.1 p.2 = true)
      match minByFinset active (fun p => δ p.1 + (edgeW p.1 p.2 : ℝ)) with
      | none => .done (@decide (t ∈ R ∧ δ t ≤ (wBound : ℝ)) (Classical.propDecidable _))
      | some (u, v) =>
        compileThresholdDijkstraLoop opCost isFreeAdj hasThresh thresh edgeW t wBound
          fuel (insert v R) (U.erase v) (Function.update δ v (δ u + (edgeW u v : ℝ)))
    have hbs := compileBinSearch_crits_cost cs hcs_crit leaf
      (fuel * (opCost + 2 * (Nat.log 2 n + 1)))
      (fun idx => by
        dsimp only [leaf]
        cases minByFinset _ (fun p : Fin n × Fin n => δ p.1 + (edgeW p.1 p.2 : ℝ)) with
        | none =>
          exact ⟨ParamProg.allCritsIn_done _ _, by simp [ParamProg.maxCost_done]⟩
        | some p => exact ih _ _ _)
      (Nat.log 2 cs.length + 1) 0 cs.length
    refine ⟨hbs.1, ?_⟩
    calc (compileBinSearch cs leaf (Nat.log 2 cs.length + 1) 0 cs.length).maxCost + opCost
        ≤ (Nat.log 2 cs.length + 1) + fuel * (opCost + 2 * (Nat.log 2 n + 1)) + opCost := by
          have := hbs.2; omega
      _ ≤ (fuel + 1) * (opCost + 2 * (Nat.log 2 n + 1)) := by
          have h1 : (fuel + 1) * (opCost + 2 * (Nat.log 2 n + 1)) =
              fuel * (opCost + 2 * (Nat.log 2 n + 1)) + opCost + 2 * (Nat.log 2 n + 1) := by ring
          omega

/-- Exact evaluation, critical-value containment, and `maxCost` bound for
`compileThresholdDijkstra`. -/
theorem compileThresholdDijkstra_spec {n : ℕ} {Crit : Finset ℝ} (opCost : ℕ)
    (isFreeAdj hasThresh : Fin n → Fin n → Bool) (thresh : Fin n → Fin n → ℝ)
    (hCrit : ∀ u v, hasThresh u v = true → thresh u v ∈ Crit)
    (edgeW : Fin n → Fin n → ℝ≥0) (G : ℝ → SimpleGraph (Fin n))
    (hG : ∀ r : ℝ, 0 ≤ r → ∀ u v, (G r).Adj u v ↔
      isFreeAdj u v = true ∨ (hasThresh u v = true ∧ thresh u v ≤ r))
    (s t : Fin n) (wBound : ℝ≥0) :
    let p := compileThresholdDijkstra opCost isFreeAdj hasThresh thresh edgeW s t wBound
    p.AllCritsIn (insert (0 : ℝ) Crit) ∧
    p.maxCost ≤ n * (opCost + 2 * (Nat.log 2 n + 1)) + 1 ∧
    ∀ r : ℝ, p.eval r = true ↔ 0 ≤ r ∧ optDist (G r) edgeW s t ≤ (wBound : ℝ≥0∞) := by
  have hCrit' : ∀ u v, hasThresh u v = true → thresh u v ∈ insert (0 : ℝ) Crit :=
    fun u v h => Finset.mem_insert_of_mem (hCrit u v h)
  have hcore := compileThresholdDijkstraLoop_crits_cost opCost isFreeAdj hasThresh thresh hCrit'
    edgeW t wBound n {s} (Finset.univ.erase s) (fun _ => 0)
  refine ⟨?_, ?_, ?_⟩
  · simp only [compileThresholdDijkstra, ParamProg.allCritsIn_cmp]
    exact ⟨Finset.mem_insert_self _ _, ParamProg.allCritsIn_done _ _, hcore.1, hcore.1⟩
  · simp only [compileThresholdDijkstra, ParamProg.maxCost_cmp, ParamProg.maxCost_done]
    have : max 0 (max (compileThresholdDijkstraLoop opCost isFreeAdj hasThresh thresh edgeW t wBound
          n {s} (Finset.univ.erase s) (fun _ => 0)).maxCost
        (compileThresholdDijkstraLoop opCost isFreeAdj hasThresh thresh edgeW t wBound
          n {s} (Finset.univ.erase s) (fun _ => 0)).maxCost) ≤
        n * (opCost + 2 * (Nat.log 2 n + 1)) :=
      max_le (Nat.zero_le _) (max_le hcore.2 hcore.2)
    omega
  · intro r
    simp only [compileThresholdDijkstra]
    by_cases hr0 : r < 0
    · rw [ParamProg.eval_cmp_lt hr0, ParamProg.eval_done]
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro h0; linarith
    · have hr_nonneg : 0 ≤ r := not_lt.mp hr0
      have hU0 : Finset.univ.erase s = Finset.univ \ {s} := by ext x; simp
      have hdist0 : ∀ u ∈ ({s} : Finset (Fin n)),
          0 ≤ (0 : ℝ) ∧ ENNReal.ofReal (0 : ℝ) = optDist (G r) edgeW s u := by
        intro u hu; rcases Finset.mem_singleton.mp hu with rfl; simp [optDist_self]
      have hcard0 : (Finset.univ.erase s : Finset (Fin n)).card ≤ n := by simp
      have hev := compileThresholdDijkstraLoop_eval opCost isFreeAdj hasThresh thresh edgeW
        (G r) r (hG r hr_nonneg) s t wBound n {s} (Finset.univ.erase s) (fun _ => 0)
        (Finset.mem_singleton_self s) hU0 hdist0 hcard0
      rcases lt_or_eq_of_le hr_nonneg with hgt | rfl
      · rw [ParamProg.eval_cmp_gt hgt, hev]; simp [hr_nonneg]
      · rw [ParamProg.eval_cmp_eq, hev]; simp

/-! ### Compiled weighted decision programs and Theorem 5 (`thm:gen-uweighted2`) -/

/-- Per-step cost budget `(log₂ n + 1)^6` matching Theorem 4 (`O(n log^6 n)`). -/
def weightedArbOpCost (n : ℕ) : ℕ :=
  (Nat.log 2 n + 1) ^ 6

/-- Per-step cost budget `(log₂ n + 1)^2` matching Theorem 7 (`O(n log^2 n)`). -/
def weightedUdgOpCost (n : ℕ) : ℕ :=
  (Nat.log 2 n + 1) ^ 2

/-- Decision program cost budget `D_w_arb(n) = O(n log^6 n) = O*(n)`. -/
def weightedArbDecisionCost (n : ℕ) : ℕ :=
  n * (weightedArbOpCost n + 2 * (Nat.log 2 n + 1)) + 1

/-- Decision program cost budget `D_w_udg(n) = O(n log^2 n) = O*(n)`. -/
def weightedUdgDecisionCost (n : ℕ) : ℕ :=
  n * (weightedUdgOpCost n + 2 * (Nat.log 2 n + 1)) + 1

private theorem isOStar_weightedArbDecisionCost :
    IsOStar (fun n => (weightedArbDecisionCost n : ℝ)) (fun n => (n : ℝ)) := by
  refine isOStar_of_isBigO_mul_isSubpoly (isSubpoly_natLog_add_one_pow 6) (IsBigO.of_bound 4 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 : (1 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hpow : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 6 := by
    calc ((Nat.log 2 n + 1 : ℕ) : ℝ) = ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 6 := pow_le_pow_right₀ hlog1 (by norm_num)
  have hpow1 : (1 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 6 := hlog1.trans hpow
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  simp only [weightedArbDecisionCost, weightedArbOpCost]
  push_cast at hpow hpow1 ⊢
  nlinarith

private theorem isOStar_weightedUdgDecisionCost :
    IsOStar (fun n => (weightedUdgDecisionCost n : ℝ)) (fun n => (n : ℝ)) := by
  refine isOStar_of_isBigO_mul_isSubpoly (isSubpoly_natLog_add_one_pow 2) (IsBigO.of_bound 4 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 : (1 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hpow : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2 := by
    calc ((Nat.log 2 n + 1 : ℕ) : ℝ) = ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_right₀ hlog1 (by norm_num)
  have hpow1 : (1 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2 := hlog1.trans hpow
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  simp only [weightedUdgDecisionCost, weightedUdgOpCost]
  push_cast at hpow hpow1 ⊢
  nlinarith

/-- Compiled parametric weighted Dijkstra program for proximity graphs under arbitrary edge weight
`edgeW` (instantiating both inter-disk `diskWeightNN D` and inter-center `centerWeightNN D`). -/
noncomputable def compileWeightedProximityDijkstra {n : ℕ} (D : Fin n → Disk)
    (edgeW : Fin n → Fin n → ℝ≥0) (s t : Fin n) (wBound : ℝ≥0) : ParamProg Bool :=
  compileThresholdDijkstra (weightedArbOpCost n) (fun _ _ => false) (fun i j => decide (i ≠ j))
    (fun i j => Disk.diskDist (D i) (D j)) edgeW s t wBound

/-- Compiled parametric weighted Dijkstra program for additively scaled intersection graphs under
inter-center weights `centerWeightNN D`. -/
noncomputable def compileWeightedAddScaleDijkstra {n : ℕ} (D : Fin n → Disk)
    (s t : Fin n) (wBound : ℝ≥0) : ParamProg Bool :=
  compileThresholdDijkstra (weightedArbOpCost n) (fun _ _ => false) (fun i j => decide (i ≠ j))
    (fun i j => (1 / 2 : ℝ) * Disk.diskDist (D i) (D j)) (centerWeightNN D) s t wBound

/-- Compiled parametric weighted Dijkstra program for multiplicatively scaled intersection graphs
under inter-center weights `centerWeightNN D`. -/
noncomputable def compileWeightedMulScaleDijkstra {n : ℕ} (D : Fin n → Disk)
    (s t : Fin n) (wBound : ℝ≥0) : ParamProg Bool :=
  compileThresholdDijkstra (weightedArbOpCost n)
    (fun i j =>
      @decide (i ≠ j ∧ (D i).radius + (D j).radius = 0 ∧ dist (D i).center (D j).center = 0)
        (Classical.propDecidable _))
    (fun i j =>
      @decide (i ≠ j ∧ (0 : ℝ) < (D i).radius + (D j).radius) (Classical.propDecidable _))
    (fun i j => dist (D i).center (D j).center / ((D i).radius + (D j).radius))
    (centerWeightNN D) s t wBound

/-- Compiled parametric weighted Dijkstra program for unit disk graphs under Euclidean weights
`pointWeightNN P`. -/
noncomputable def compileWeightedUnitDiskDijkstra {n : ℕ} (P : Fin n → Point2D)
    (s t : Fin n) (wBound : ℝ≥0) : ParamProg Bool :=
  compileThresholdDijkstra (weightedUdgOpCost n) (fun _ _ => false) (fun i j => decide (i ≠ j))
    (fun i j => dist (P i) (P j)) (pointWeightNN P) s t wBound

/-- Attainment of the optimal weighted RSP threshold for proximity graphs. -/
theorem exists_optThreshold_weighted_proximity {n : ℕ} (D : Fin n → Disk)
    (edgeW : Fin n → Fin n → ℝ≥0) (s t : Fin n) {wBound : ℝ≥0}
    (hfeas : ∃ r : ℝ, 0 ≤ r ∧ optDist (proximityGraph D r) edgeW s t ≤ (wBound : ℝ≥0∞)) :
    ∃! rStar : ℝ, 0 ≤ rStar ∧ rStar ∈ insert (0 : ℝ) (proximityCritValues D) ∧
      optDist (proximityGraph D rStar) edgeW s t ≤ (wBound : ℝ≥0∞) ∧
      ∀ r : ℝ, 0 ≤ r → optDist (proximityGraph D r) edgeW s t ≤ (wBound : ℝ≥0∞) → rStar ≤ r :=
  exists_optThreshold (proximityCritValues D)
    (fun r => optDist (proximityGraph D r) edgeW s t ≤ (wBound : ℝ≥0∞))
    (fun r₁ r₂ _ h12 hno => by rw [proximityGraph_eq_of_no_crit D h12 hno]) hfeas

/-- Attainment of the optimal weighted RSP threshold for unit disk graphs. -/
theorem exists_optThreshold_weighted_unitDisk {n : ℕ} (P : Fin n → Point2D)
    (s t : Fin n) {wBound : ℝ≥0}
    (hfeas : ∃ r : ℝ, 0 ≤ r ∧ optDist (unitDiskGraph P r) (pointWeightNN P) s t ≤ (wBound : ℝ≥0∞)) :
    ∃! rStar : ℝ, 0 ≤ rStar ∧ rStar ∈ insert (0 : ℝ) (unitDiskCritValues P) ∧
      optDist (unitDiskGraph P rStar) (pointWeightNN P) s t ≤ (wBound : ℝ≥0∞) ∧
      ∀ r : ℝ, 0 ≤ r → optDist (unitDiskGraph P r) (pointWeightNN P) s t ≤ (wBound : ℝ≥0∞) →
        rStar ≤ r :=
  exists_optThreshold (unitDiskCritValues P)
    (fun r => optDist (unitDiskGraph P r) (pointWeightNN P) s t ≤ (wBound : ℝ≥0∞))
    (fun r₁ r₂ _ h12 hno => by rw [unitDiskGraph_eq_of_no_crit P h12 hno]) hfeas

/-- **Theorem 5** (`thm:gen-uweighted2`, `main.tex:871-875`): The reverse shortest path problem
for weighted intersection or proximity graphs of arbitrary disks in the plane (proximity graphs
under inter-disk or inter-center weights, plus additive and multiplicative radius scaling under
inter-center weights) is solved exactly (Las Vegas) in `O*(n^{5/4})` randomized expected time;
for weighted unit disk graphs it is solved in `O*(n^{6/5})` randomized expected time. -/
theorem gen_uweighted2 {s_arb s_udg : ℕ → ℝ}
    (hs_arb : IsSubpoly s_arb) (hs_arb0 : ∀ n, 0 ≤ s_arb n)
    (hs_udg : IsSubpoly s_udg) (hs_udg0 : ∀ n, 0 ≤ s_udg n) :
    let L_arb : ℕ → ℕ := fun n => Nat.ceil ((n : ℝ) ^ (1 / 2 : ℝ))
    let L_udg : ℕ → ℕ := fun n => Nat.ceil ((n : ℝ) ^ (2 / 5 : ℝ))
    (∃ T_arb : ℕ → ℝ, (∀ n, 0 ≤ T_arb n) ∧ IsOStar T_arb (fun n => (n : ℝ) ^ (5 / 4 : ℝ)) ∧
      (∀ (n : ℕ) (D : Fin n → Disk) (edgeW : Fin n → Fin n → ℝ≥0) (s t : Fin n) (wBound : ℝ≥0)
        (rStar : ℝ)
        (sh : IntervalShrinker (insert (0 : ℝ) (proximityCritValues D)) rStar (L_arb n)),
        2 ≤ n → 0 ≤ rStar →
        (∀ r : ℝ, 0 ≤ r → (optDist (proximityGraph D r) edgeW s t ≤ (wBound : ℝ≥0∞) ↔ rStar ≤ r)) →
        sh.expectedCost ≤ ENNReal.ofReal
          (s_arb n * ((n : ℝ) ^ (3 / 2 : ℝ) / ((L_arb n : ℝ) ^ (1 / 2 : ℝ)))) →
        let p := compileWeightedProximityDijkstra D edgeW s t wBound
        (∀ y ∈ (rspCombined sh n (weightedArbDecisionCost n) p).support, y.1 = rStar) ∧
        rspExpectedTime sh n (weightedArbDecisionCost n) p ≤ ENNReal.ofReal (T_arb n)) ∧
      (∀ (n : ℕ) (D : Fin n → Disk) (s t : Fin n) (wBound : ℝ≥0) (αStar : ℝ)
        (sh : IntervalShrinker (insert (0 : ℝ) (addScaleCritValues D)) αStar (L_arb n)),
        2 ≤ n → 0 ≤ αStar →
        (∀ α : ℝ≥0,
          (optDist (intersectionGraph (fun i => (D i).addScale α)) (centerWeightNN D) s t ≤
            (wBound : ℝ≥0∞) ↔ αStar ≤ (α : ℝ))) →
        sh.expectedCost ≤ ENNReal.ofReal
          (s_arb n * ((n : ℝ) ^ (3 / 2 : ℝ) / ((L_arb n : ℝ) ^ (1 / 2 : ℝ)))) →
        let p := compileWeightedAddScaleDijkstra D s t wBound
        (∀ y ∈ (rspCombined sh n (weightedArbDecisionCost n) p).support, y.1 = αStar) ∧
        rspExpectedTime sh n (weightedArbDecisionCost n) p ≤ ENNReal.ofReal (T_arb n)) ∧
      (∀ (n : ℕ) (D : Fin n → Disk) (s t : Fin n) (wBound : ℝ≥0) (lamStar : ℝ)
        (sh : IntervalShrinker (insert (0 : ℝ) (mulScaleCritValues D)) lamStar (L_arb n)),
        2 ≤ n → 0 ≤ lamStar →
        (∀ lam : ℝ≥0,
          (optDist (intersectionGraph (fun i => (D i).mulScale lam)) (centerWeightNN D) s t ≤
            (wBound : ℝ≥0∞) ↔ lamStar ≤ (lam : ℝ))) →
        sh.expectedCost ≤ ENNReal.ofReal
          (s_arb n * ((n : ℝ) ^ (3 / 2 : ℝ) / ((L_arb n : ℝ) ^ (1 / 2 : ℝ)))) →
        let p := compileWeightedMulScaleDijkstra D s t wBound
        (∀ y ∈ (rspCombined sh n (weightedArbDecisionCost n) p).support, y.1 = lamStar) ∧
        rspExpectedTime sh n (weightedArbDecisionCost n) p ≤ ENNReal.ofReal (T_arb n))) ∧
    (∃ T_udg : ℕ → ℝ, (∀ n, 0 ≤ T_udg n) ∧ IsOStar T_udg (fun n => (n : ℝ) ^ (6 / 5 : ℝ)) ∧
      ∀ (n : ℕ) (P : Fin n → Point2D) (s t : Fin n) (wBound : ℝ≥0) (rStar : ℝ)
        (sh : IntervalShrinker (insert (0 : ℝ) (unitDiskCritValues P)) rStar (L_udg n)),
        2 ≤ n → 0 ≤ rStar →
        (∀ r : ℝ, 0 ≤ r →
          (optDist (unitDiskGraph P r) (pointWeightNN P) s t ≤ (wBound : ℝ≥0∞) ↔ rStar ≤ r)) →
        sh.expectedCost ≤ ENNReal.ofReal
          (s_udg n * ((n : ℝ) ^ (4 / 3 : ℝ) / ((L_udg n : ℝ) ^ (1 / 3 : ℝ)))) →
        let p := compileWeightedUnitDiskDijkstra P s t wBound
        (∀ y ∈ (rspCombined sh n (weightedUdgDecisionCost n) p).support, y.1 = rStar) ∧
        rspExpectedTime sh n (weightedUdgDecisionCost n) p ≤ ENNReal.ofReal (T_udg n)) := by
  intro L_arb L_udg
  have hD_arb_ge : ∀ n, 2 ≤ n → n ≤ weightedArbDecisionCost n := fun n _ => by
    simp only [weightedArbDecisionCost, weightedArbOpCost]
    nlinarith [Nat.zero_le ((Nat.log 2 n + 1) ^ 6)]
  have hD_udg_ge : ∀ n, 2 ≤ n → n ≤ weightedUdgDecisionCost n := fun n _ => by
    simp only [weightedUdgDecisionCost, weightedUdgOpCost]
    nlinarith [Nat.zero_le ((Nat.log 2 n + 1) ^ 2)]
  obtain ⟨T_arb, hT_arb0, hT_arb_star, hmaster_arb⟩ :=
    rsp_master_five_fourths hs_arb hs_arb0 hD_arb_ge isOStar_weightedArbDecisionCost
  obtain ⟨T_udg, hT_udg0, hT_udg_star, hmaster_udg⟩ :=
    rsp_master_six_fifths hs_udg hs_udg0 hD_udg_ge isOStar_weightedUdgDecisionCost
  refine ⟨⟨T_arb, hT_arb0, hT_arb_star, ?_, ?_, ?_⟩, ⟨T_udg, hT_udg0, hT_udg_star, ?_⟩⟩
  · intro n D edgeW s t wBound rStar sh hn hr0 hiff hsh
    obtain ⟨hcrits, hcost, heval⟩ :=
      compileThresholdDijkstra_spec (weightedArbOpCost n) (fun _ _ => false)
        (fun i j => decide (i ≠ j)) (fun i j => Disk.diskDist (D i) (D j))
        (fun u v h => diskDist_mem_proximityCritValues D (of_decide_eq_true h))
        edgeW (proximityGraph D) (fun r _ u v => by rw [proximityGraph_adj_iff]; simp) s t wBound
    refine hmaster_arb n _ rStar (compileWeightedProximityDijkstra D edgeW s t wBound)
      sh hn hcrits hcost ?_ hsh
    intro r
    simp only [compileWeightedProximityDijkstra]
    rw [heval r]
    constructor
    · rintro ⟨hr, hle⟩; exact (hiff r hr).mp hle
    · intro hle; exact ⟨hr0.trans hle, (hiff r (hr0.trans hle)).mpr hle⟩
  · intro n D s t wBound αStar sh hn hα0 hiff hsh
    obtain ⟨hcrits, hcost, heval⟩ :=
      compileThresholdDijkstra_spec (weightedArbOpCost n) (fun _ _ => false)
        (fun i j => decide (i ≠ j)) (fun i j => (1 / 2 : ℝ) * Disk.diskDist (D i) (D j))
        (fun u v h => half_diskDist_mem_addScaleCritValues D (of_decide_eq_true h))
        (centerWeightNN D) (fun r => intersectionGraph (fun i => (D i).addScale r.toNNReal))
        (fun r hr0 u v => by
          rw [intersectionGraph_adj_iff]
          simp only [Disk.addScale_center, Disk.addScale_radius, NNReal.coe_add,
            Real.coe_toNNReal r hr0, Bool.false_eq_true, false_or, decide_eq_true_eq,
            Disk.diskDist_eq_dist]
          constructor <;> rintro ⟨hne, hle⟩ <;> exact ⟨hne, by linarith⟩) s t wBound
    refine hmaster_arb n _ αStar (compileWeightedAddScaleDijkstra D s t wBound)
      sh hn hcrits hcost ?_ hsh
    intro r
    simp only [compileWeightedAddScaleDijkstra]
    rw [heval r]
    constructor
    · rintro ⟨hr, hle⟩
      simpa [Real.coe_toNNReal r hr] using (hiff r.toNNReal).mp hle
    · intro hle
      have hr : 0 ≤ r := hα0.trans hle
      exact ⟨hr, (hiff r.toNNReal).mpr (by simpa [Real.coe_toNNReal r hr] using hle)⟩
  · intro n D s t wBound lamStar sh hn hlam0 hiff hsh
    obtain ⟨hcrits, hcost, heval⟩ :=
      compileThresholdDijkstra_spec (weightedArbOpCost n)
        (fun i j =>
          @decide (i ≠ j ∧ (D i).radius + (D j).radius = 0 ∧ dist (D i).center (D j).center = 0)
            (Classical.propDecidable _))
        (fun i j =>
          @decide (i ≠ j ∧ (0 : ℝ) < (D i).radius + (D j).radius) (Classical.propDecidable _))
        (fun i j => dist (D i).center (D j).center / ((D i).radius + (D j).radius))
        (fun u v h => by
          have h' : u ≠ v ∧ (0 : ℝ) < (D u).radius + (D v).radius := by
            simpa [decide_eq_true_eq] using h
          exact div_mem_mulScaleCritValues D h'.1 h'.2)
        (centerWeightNN D) (fun r => intersectionGraph (fun i => (D i).mulScale r.toNNReal))
        (fun r hr0 u v => by
          rw [intersectionGraph_adj_iff]
          simp only [Disk.mulScale_center, Disk.mulScale_radius, NNReal.coe_mul,
            Real.coe_toNNReal r hr0, decide_eq_true_eq]
          by_cases hsum : (0 : ℝ) < (D u).radius + (D v).radius
          · have hne0 : (D u).radius + (D v).radius ≠ 0 := by
              intro h0
              have : ((D u).radius : ℝ) + ((D v).radius : ℝ) = 0 := by exact_mod_cast h0
              linarith
            constructor
            · rintro ⟨hne, hle⟩
              exact Or.inr ⟨⟨hne, hsum⟩, (div_le_iff₀ hsum).mpr (by linarith)⟩
            · rintro (⟨_, h0, _⟩ | ⟨⟨hne, _⟩, hle⟩)
              · exact absurd h0 hne0
              · rw [div_le_iff₀ hsum] at hle; exact ⟨hne, by linarith⟩
          · have h0r : ((D u).radius : ℝ) + ((D v).radius : ℝ) = 0 := by
              linarith [(D u).radius.coe_nonneg, (D v).radius.coe_nonneg]
            have h0nn : (D u).radius + (D v).radius = 0 := by exact_mod_cast h0r
            have hru : ((D u).radius : ℝ) = 0 := by
              linarith [(D u).radius.coe_nonneg, (D v).radius.coe_nonneg]
            have hrv : ((D v).radius : ℝ) = 0 := by
              linarith [(D u).radius.coe_nonneg, (D v).radius.coe_nonneg]
            constructor
            · rintro ⟨hne, hle⟩
              refine Or.inl ⟨hne, h0nn, ?_⟩
              rw [hru, hrv] at hle
              exact le_antisymm (by linarith) dist_nonneg
            · rintro (⟨hne, _, hd0⟩ | ⟨⟨_, hpos⟩, _⟩)
              · exact ⟨hne, by rw [hd0, hru, hrv]; norm_num⟩
              · exact absurd hpos hsum) s t wBound
    refine hmaster_arb n _ lamStar (compileWeightedMulScaleDijkstra D s t wBound)
      sh hn hcrits hcost ?_ hsh
    intro r
    simp only [compileWeightedMulScaleDijkstra]
    rw [heval r]
    constructor
    · rintro ⟨hr, hle⟩
      simpa [Real.coe_toNNReal r hr] using (hiff r.toNNReal).mp hle
    · intro hle
      have hr : 0 ≤ r := hlam0.trans hle
      exact ⟨hr, (hiff r.toNNReal).mpr (by simpa [Real.coe_toNNReal r hr] using hle)⟩
  · intro n P s t wBound rStar sh hn hr0 hiff hsh
    obtain ⟨hcrits, hcost, heval⟩ :=
      compileThresholdDijkstra_spec (weightedUdgOpCost n) (fun _ _ => false)
        (fun i j => decide (i ≠ j)) (fun i j => dist (P i) (P j))
        (fun u v h => dist_mem_unitDiskCritValues P (of_decide_eq_true h))
        (pointWeightNN P) (unitDiskGraph P) (fun r _ u v => by rw [unitDiskGraph_adj_iff]; simp)
        s t wBound
    refine hmaster_udg n _ rStar (compileWeightedUnitDiskDijkstra P s t wBound)
      sh hn hcrits hcost ?_ hsh
    intro r
    simp only [compileWeightedUnitDiskDijkstra]
    rw [heval r]
    constructor
    · rintro ⟨hr, hle⟩; exact (hiff r hr).mp hle
    · intro hle; exact ⟨hr0.trans hle, (hiff r (hr0.trans hle)).mpr hle⟩

end Papers.arxiv_2307_14663
