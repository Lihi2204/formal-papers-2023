module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Dawod Kahba, "A
   1.5-pproximation algorithms for activating 2 disjoint $st$-paths", arXiv:2307.12646,
   https://arxiv.org/abs/2307.12646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12646.ThreeCostAlgo
import Mathlib.Data.Nat.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen

/-!
# Section 3 (Solver & Complexity): Exact polynomial-time 3-Cost Hamiltonian DP

Top-level bottom-up table builder `dpBuildTable`, exact solver `solveThreeCostDP`, exactness and
optimality proof (`solveThreeCostDP_spec`), and polynomial-time complexity certificate
(`computableInPolyTime_solveThreeCostDP`), establishing `admitsPolyTimeExactThreeCost` (§3 of
`arXiv:2307.12646`, lines 625–667).

## Main definitions

* `dpBuildTable`, `solveThreeCostOne`, `solveThreeCostDP`: full bottom-up DP solver for
  *3-Cost Hamiltonian Activation 2-DP Augmentation*.

## Main results

* `solveThreeCostDP_spec`: exactness and optimality of `solveThreeCostDP` on every valid instance.
* `computableInPolyTime_solveThreeCostDP`: polynomial-time certificate for `solveThreeCostDP`.
* `admitsPolyTimeExactThreeCost`: exact polynomial-time solvability of *3-Cost Hamiltonian
  Activation 2-DP Augmentation* (§3 of `arXiv:2307.12646`).
-/

public section

namespace Papers.arxiv_2307_12646

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Top-level DP table builder and solver -/

/-- Build the full bottom-up DP table from `j = I.n - 1` down to `j = 1`. -/
@[expose] def dpBuildTable (I : ThreeCostInstance) : DPState :=
  let L := allLevels I
  (List.range (I.n - 1)).foldl
    (fun rows step => dpRow I rows L (I.n - 1 - step) :: rows)
    []

/-- Direct solver for the base case `I.n ≤ 1` (pick a minimum-cost single edge). -/
@[expose] def solveThreeCostOne (I : ThreeCostInstance) : Option (List ℕ) :=
  let best := I.edges.zipIdx.foldl
    (fun acc ep => betterBF acc (some (ep.1.costU + ep.1.costV + ep.1.midCost, [ep.2])))
    none
  best.map Prod.snd

/-- Exact bottom-up DP solver for *3-Cost Hamiltonian Activation 2-DP Augmentation*. -/
@[expose] def solveThreeCostDP (I : ThreeCostInstance) : Option (List ℕ) :=
  if I.n ≤ 1 then
    solveThreeCostOne I
  else
    let rows := dpBuildTable I
    let mat := (rows.getD 0 []).getD 0 []
    let flat := mat.flatMap id
    (flat.foldl betterBF none).map Prod.snd

/-! ### Exactness and optimality of `solveThreeCostDP` -/

/-- `dpBuildTable I` satisfies `DPTableInv I (I.n - 1)`. -/
private theorem dpBuildTable_inv {I : ThreeCostInstance} (hI : I.Valid) :
    DPTableInv I (I.n - 1) (dpBuildTable I) := by
  unfold dpBuildTable
  dsimp only
  have hgen : ∀ m (hm : m ≤ I.n - 1),
      DPTableInv I m
        ((List.range m).foldl
          (fun rows step => dpRow I rows (allLevels I) (I.n - 1 - step) :: rows) []) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact dpTableInv_nil I
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact dpTableInv_step hI (by omega) (ih (by omega))
  exact hgen (I.n - 1) le_rfl

/-- Exactness and optimality of `solveThreeCostDP` on every valid `ThreeCostInstance`. -/
theorem solveThreeCostDP_spec {I : ThreeCostInstance} (hI : I.Valid) :
    (∀ L, solveThreeCostDP I = some L →
      I.IsFeasible (I.edgeFinset L) ∧
      ∀ F : Finset (Fin I.edges.length), I.IsFeasible F →
        I.totalCost (I.edgeFinset L) ≤ I.totalCost F) ∧
    (solveThreeCostDP I = none → ∀ F : Finset (Fin I.edges.length), ¬ I.IsFeasible F) := by
  by_cases hn : I.n ≤ 1
  · have hn1 : I.n = 1 := by have := hI.n_pos; omega
    have hcost_single : ∀ e : Fin I.edges.length,
        I.totalCost {e} = I.edges[e].costU + I.edges[e].costV + I.edges[e].midCost := by
      intro e
      have hval := hI.edges_valid I.edges[e] (List.getElem_mem e.isLt)
      have heu : I.edges[e].u = 0 := by omega
      have hev : I.edges[e].v = 1 := by omega
      rw [I.totalCost_eq, I.actCost_eq_sum, I.midCostSum_eq_sum, Finset.sum_singleton]
      have hpair : (Finset.univ : Finset (Fin (I.n + 1))) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
          true_iff]
        omega
      rw [hpair, Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      rw [I.levelAt_singleton, I.levelAt_singleton]
      have h0 : I.edges[e].costAt 0 = I.edges[e].costU := by
        rw [← heu]; exact ThreeCostEdge.costAt_u _
      have h1 : I.edges[e].costAt 1 = I.edges[e].costV := by
        rw [← hev]; exact ThreeCostEdge.costAt_v _ (by omega)
      change I.edges[e].costAt 0 + I.edges[e].costAt 1 + I.edges[e].midCost = _
      rw [h0, h1]
    have hfold : ∀ (l : List (ThreeCostEdge × ℕ)) (acc : DPEntry),
        (∀ ep ∈ l, ∃ h : ep.2 < I.edges.length, I.edges[ep.2]'h = ep.1) →
        (∀ d es, acc = some (d, es) →
          I.IsFeasible (I.edgeFinset es) ∧ I.totalCost (I.edgeFinset es) = d) →
        (∀ d es, l.foldl
            (fun a ep => betterBF a (some (ep.1.costU + ep.1.costV + ep.1.midCost, [ep.2])))
            acc = some (d, es) →
          I.IsFeasible (I.edgeFinset es) ∧ I.totalCost (I.edgeFinset es) = d) ∧
        optToENat (l.foldl
            (fun a ep => betterBF a (some (ep.1.costU + ep.1.costV + ep.1.midCost, [ep.2])))
            acc) ≤ optToENat acc ∧
        ∀ ep ∈ l, optToENat (l.foldl
            (fun a ep => betterBF a (some (ep.1.costU + ep.1.costV + ep.1.midCost, [ep.2])))
            acc) ≤ ((ep.1.costU + ep.1.costV + ep.1.midCost : ℕ) : ℕ∞) := by
      intro l
      induction l with
      | nil => intro acc _ hP; exact ⟨hP, le_rfl, fun _ h => by simp at h⟩
      | cons ep rest ih =>
        intro acc hzip hP
        rw [List.foldl_cons]
        obtain ⟨hidx, he_eq⟩ := hzip ep (by simp)
        have hP' : ∀ d es,
            betterBF acc (some (ep.1.costU + ep.1.costV + ep.1.midCost, [ep.2])) = some (d, es) →
            I.IsFeasible (I.edgeFinset es) ∧ I.totalCost (I.edgeFinset es) = d := by
          intro d es heq
          rcases betterBF_eq_some_iff heq with h1 | h2
          · exact hP d es h1
          · rcases Option.some.inj h2 with ⟨rfl, rfl⟩
            let eFin : Fin I.edges.length := ⟨ep.2, hidx⟩
            have hset : I.edgeFinset [ep.2] = {eFin} := by ext k; simp [eFin, Fin.ext_iff]
            rw [hset, I.isFeasible_of_n_eq_one hI hn1, hcost_single eFin]
            have he_get : I.edges[eFin] = ep.1 := he_eq
            rw [he_get]
            exact ⟨Finset.singleton_nonempty eFin, rfl⟩
        obtain ⟨hPres, hle_res, hmem_res⟩ := ih _ (fun q hq => hzip q (by simp [hq])) hP'
        refine ⟨hPres, hle_res.trans (by rw [optToENat_betterBF]; exact min_le_left _ _), ?_⟩
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq_rest
        · exact hle_res.trans (by rw [optToENat_betterBF, optToENat_some]; exact min_le_right _ _)
        · exact hmem_res q hq_rest
    have hzip_all : ∀ ep ∈ I.edges.zipIdx, ∃ h : ep.2 < I.edges.length, I.edges[ep.2]'h = ep.1 := by
      intro ep hep
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hep
      rw [List.length_zipIdx] at hk
      simp only [List.getElem_zipIdx, Nat.zero_add] at hget
      have h1 : ep.1 = I.edges[k]'hk := (congrArg Prod.fst hget).symm
      have h2 : ep.2 = k := (congrArg Prod.snd hget).symm
      exact ⟨h2 ▸ hk, by simp [h1, h2]⟩
    set best := I.edges.zipIdx.foldl
      (fun acc ep => betterBF acc (some (ep.1.costU + ep.1.costV + ep.1.midCost, [ep.2]))) none
    obtain ⟨hP, -, hcand⟩ := hfold I.edges.zipIdx none hzip_all (fun _ _ h => by cases h)
    have hsolve : solveThreeCostDP I = best.map Prod.snd := by
      unfold solveThreeCostDP solveThreeCostOne; simp [hn, best]
    rw [hsolve]
    constructor
    · intro L hL
      cases hbest : best with
      | none => simp [hbest] at hL
      | some p =>
        rw [hbest] at hL
        rcases Option.some.inj hL with rfl
        obtain ⟨hfeas, hcost⟩ := hP p.1 p.2 hbest
        refine ⟨hfeas, fun F hF => ?_⟩
        obtain ⟨e, heF⟩ := (I.isFeasible_of_n_eq_one hI hn1 F).1 hF
        have hmem_e : (I.edges[e], e.val) ∈ I.edges.zipIdx := by
          have hk' : e.val < I.edges.zipIdx.length := by rw [List.length_zipIdx]; exact e.isLt
          have hg : I.edges.zipIdx[e.val]'hk' = (I.edges[e], e.val) := by simp [List.getElem_zipIdx]
          rw [← hg]; exact List.getElem_mem hk'
        have hle : optToENat best ≤
            ((I.edges[e].costU + I.edges[e].costV + I.edges[e].midCost : ℕ) : ℕ∞) :=
          hcand _ hmem_e
        rw [hbest, optToENat_some, Nat.cast_le, ← hcost_single e] at hle
        rw [hcost]
        exact hle.trans (I.totalCost_mono (Finset.singleton_subset_iff.2 heF))
    · intro hnone F hF
      cases hbest : best with
      | some p => simp [hbest] at hnone
      | none =>
        obtain ⟨e, -⟩ := (I.isFeasible_of_n_eq_one hI hn1 F).1 hF
        have hmem_e : (I.edges[e], e.val) ∈ I.edges.zipIdx := by
          have hk' : e.val < I.edges.zipIdx.length := by rw [List.length_zipIdx]; exact e.isLt
          have hg : I.edges.zipIdx[e.val]'hk' = (I.edges[e], e.val) := by simp [List.getElem_zipIdx]
          rw [← hg]; exact List.getElem_mem hk'
        have hle : optToENat best ≤
            ((I.edges[e].costU + I.edges[e].costV + I.edges[e].midCost : ℕ) : ℕ∞) :=
          hcand _ hmem_e
        rw [hbest, optToENat_none, top_le_iff] at hle
        exact WithTop.coe_ne_top hle
  · have hn2 : 2 ≤ I.n := by omega
    have hinv := dpBuildTable_inv hI
    set rows := dpBuildTable I
    set L := allLevels I
    set mat := (rows.getD 0 []).getD 0 []
    set flat := mat.flatMap id
    set best := flat.foldl betterBF none
    have hsolve : solveThreeCostDP I = best.map Prod.snd := by
      unfold solveThreeCostDP; simp [hn, rows, mat, flat, best]
    have h0ne1 : (⟨0, by omega⟩ : Fin (I.n + 1)) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hcell_inv : ∀ a b, a < L.length → b < L.length →
        let cell := (mat.getD a []).getD b none
        (∀ d es, cell = some (d, es) →
          I.FamilyF 0 1 (I.edgeFinset es) ∧
          I.totalCost (I.edgeFinset es) ≤ d) ∧
        optToENat cell ≤ I.dpVal ⟨0, by omega⟩ ⟨1, by omega⟩ (L.getD a 0) (L.getD b 0) := by
      intro a b ha hb
      have h1 := hinv.entry 0 (by omega) (by omega) ⟨0, by omega⟩ a b (by dsimp; omega) ha hb
      have hy_eq : I.n - (I.n - 1) + 0 = 1 := by omega
      have hfin_eq : (⟨I.n - (I.n - 1) + 0, by omega⟩ : Fin (I.n + 1)) = ⟨1, by omega⟩ :=
        Fin.ext hy_eq
      dsimp only at h1 ⊢
      rw [hfin_eq] at h1
      refine ⟨fun d es h => ?_, h1.2⟩
      obtain ⟨hfam, hfc⟩ := h1.1 d es h
      refine ⟨by simpa [hy_eq] using hfam, ?_⟩
      have htot := (I.totalCost_le_forcedCost h0ne1 (L.getD a 0) (L.getD b 0)
        (I.edgeFinset es)).trans hfc
      exact Nat.cast_le.1 htot
    have hmat_len : ∃ hlen : mat.length = L.length,
        ∀ a (ha : a < L.length), (mat[a]'(hlen.symm ▸ ha)).length = L.length := by
      have hrows_eq : rows = dpRow I
          ((List.range (I.n - 2)).foldl
            (fun r step => dpRow I r L (I.n - 1 - step) :: r) []) L 1 ::
          ((List.range (I.n - 2)).foldl
            (fun r step => dpRow I r L (I.n - 1 - step) :: r) []) := by
        have hstep_eq : I.n - 1 = (I.n - 2) + 1 := by omega
        have hj_eq : I.n - 2 + 1 - (I.n - 2) = 1 := by omega
        dsimp only [rows, dpBuildTable]
        rw [hstep_eq, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hj_eq]
      have hmat_eq : mat = (dpRow I ((List.range (I.n - 2)).foldl
          (fun r step => dpRow I r L (I.n - 1 - step) :: r) []) L 1).getD 0 [] := by
        dsimp only [mat]
        rw [hrows_eq, List.getD_cons_zero]
      have hshape := dpRow_getD_shape I
        ((List.range (I.n - 2)).foldl (fun r step => dpRow I r L (I.n - 1 - step) :: r) [])
        L 1 0 (by omega)
      rw [← hmat_eq] at hshape
      exact ⟨hshape.1, fun a ha => hshape.2 a (hshape.1.symm ▸ ha)⟩
    obtain ⟨hmat_l, hmat_sub⟩ := hmat_len
    have hflat_mem_iff : ∀ c, c ∈ flat ↔ ∃ a b, a < L.length ∧ b < L.length ∧
        c = (mat.getD a []).getD b none := by
      intro c
      simp only [flat, List.mem_flatMap, id_eq]
      constructor
      · rintro ⟨row, hrow, hc⟩
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hrow
        have ha' : a < L.length := by omega
        obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hc
        have hb' : b < L.length := by have := hmat_sub a ha'; omega
        refine ⟨a, b, ha', hb', ?_⟩
        rw [List.getD_eq_getElem?_getD (l := mat), List.getElem?_eq_getElem ha]
        simp only [Option.getD_some]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
        rfl
      · rintro ⟨a, b, ha, hb, rfl⟩
        have ha' : a < mat.length := by omega
        have hb' : b < (mat[a]'ha').length := by have := hmat_sub a ha; omega
        refine ⟨mat[a]'ha', List.getElem_mem ha', ?_⟩
        rw [List.getD_eq_getElem?_getD (l := mat), List.getElem?_eq_getElem ha']
        simp only [Option.getD_some]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb']
        exact List.getElem_mem hb'
    have hfold_best : ∀ (l : List DPEntry) (acc : DPEntry),
        (∀ d es, l.foldl betterBF acc = some (d, es) →
          acc = some (d, es) ∨ some (d, es) ∈ l) ∧
        optToENat (l.foldl betterBF acc) ≤ optToENat acc ∧
        ∀ c ∈ l, optToENat (l.foldl betterBF acc) ≤ optToENat c := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨fun _ _ h => Or.inl h, le_rfl, fun _ h => by simp at h⟩
      | cons c rest ih =>
        intro acc
        rw [List.foldl_cons]
        obtain ⟨hmem, hle, hall⟩ := ih (betterBF acc c)
        refine ⟨fun d es h => ?_, hle.trans (by rw [optToENat_betterBF]; exact min_le_left _ _), ?_⟩
        · rcases hmem d es h with hb | hr
          · rcases betterBF_eq_some_iff hb with ha | hc
            · exact Or.inl ha
            · exact Or.inr (by simp [hc])
          · exact Or.inr (by simp [hr])
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact hle.trans (by rw [optToENat_betterBF]; exact min_le_right _ _)
          · exact hall x hx'
    obtain ⟨hbest_mem, -, hbest_le⟩ := hfold_best flat none
    have hbest_le_opt : optToENat best ≤ I.optVal := by
      rw [I.optVal_eq_iInf_dpVal hI hn2]
      refine le_iInf fun l₀ => le_iInf fun l₁ => ?_
      obtain ⟨a, ha, hLa⟩ := List.getElem_of_mem (mem_allLevels_of_mem_levelsAt I 0 l₀.1 l₀.2)
      obtain ⟨b, hb, hLb⟩ := List.getElem_of_mem (mem_allLevels_of_mem_levelsAt I 1 l₁.1 l₁.2)
      have hmem_c : (mat.getD a []).getD b none ∈ flat :=
        (hflat_mem_iff _).2 ⟨a, b, ha, hb, rfl⟩
      have h1 := (hbest_le _ hmem_c).trans (hcell_inv a b ha hb).2
      have hga : L.getD a 0 = l₀.1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; exact hLa
      have hgb : L.getD b 0 = l₁.1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; exact hLb
      rwa [hga, hgb] at h1
    rw [hsolve]
    constructor
    · intro res hres
      cases hbest : best with
      | none => simp [hbest] at hres
      | some p =>
        rw [hbest] at hres
        rcases Option.some.inj hres with rfl
        have hmem_p : some p ∈ flat := by
          rcases hbest_mem p.1 p.2 hbest with hnone | hmem
          · cases hnone
          · exact hmem
        obtain ⟨a, b, ha, hb, hp_eq⟩ := (hflat_mem_iff (some p)).1 hmem_p
        obtain ⟨hfam, hcost_le⟩ := (hcell_inv a b ha hb).1 p.1 p.2 hp_eq.symm
        have hfeas : I.IsFeasible (I.edgeFinset p.2) :=
          (I.isFeasible_iff_coversVerts hI hn2 _).2
            ((I.familyF_iff_coversVerts hI (by omega) (by omega) _).1 hfam).1
        refine ⟨hfeas, fun F hF => ?_⟩
        have hopt_le : I.optVal ≤ (I.totalCost F : ℕ∞) := by
          rw [I.optVal_eq]
          exact iInf_le (fun G : {G // I.IsFeasible G} => (I.totalCost G.1 : ℕ∞)) ⟨F, hF⟩
        have hp_le := hbest_le_opt.trans hopt_le
        rw [hbest, optToENat_some, Nat.cast_le] at hp_le
        exact hcost_le.trans hp_le
    · intro hnone F hF
      cases hbest : best with
      | some p => simp [hbest] at hnone
      | none =>
        have hopt_le : I.optVal ≤ (I.totalCost F : ℕ∞) := by
          rw [I.optVal_eq]
          exact iInf_le (fun G : {G // I.IsFeasible G} => (I.totalCost G.1 : ℕ∞)) ⟨F, hF⟩
        have htop := hbest_le_opt.trans hopt_le
        rw [hbest, optToENat_none, top_le_iff] at htop
        exact WithTop.coe_ne_top htop

/-! ### Polynomial-time certificates for `dpBuildTable` and `solveThreeCostDP` -/

private theorem computableInPolyTime_dpBuildTable :
    ComputableInPolyTime dpBuildTable encThreeCostInstance encDPState := by
  unfold dpBuildTable
  dsimp only
  let stepFn : (ThreeCostInstance × List ℕ) → DPState → ℕ → DPState :=
    fun par rows step => dpRow par.1 rows par.2 (par.1.n - 1 - step) :: rows
  have hpar : ComputableInPolyTime (fun I : ThreeCostInstance => (I, allLevels I))
      encThreeCostInstance (encPair encThreeCostInstance (encList encNat)) :=
    id'.prod computableInPolyTime_allLevels
  have hlist : ComputableInPolyTime (fun I : ThreeCostInstance => List.range (I.n - 1))
      encThreeCostInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp (unary_sub' (encThreeCostInstance_n_polyTime id') (const 1))
  have hstep : ComputableInPolyTime
      (fun q : ((ThreeCostInstance × List ℕ) × DPState) × ℕ => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encThreeCostInstance (encList encNat)) encDPState) encUnary)
      encDPState := by
    dsimp only [stepFn]
    let encPar := encPair encThreeCostInstance (encList encNat)
    let encQ := encPair (encPair encPar encDPState) encUnary
    have hI : ComputableInPolyTime (fun q => q.1.1.1) encQ encThreeCostInstance :=
      (fst _ _).comp ((fst _ _).comp (fst _ _))
    have hL : ComputableInPolyTime (fun q => q.1.1.2) encQ (encList encNat) :=
      (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hrows : ComputableInPolyTime (fun q => q.1.2) encQ encDPState :=
      (snd _ _).comp (fst _ _)
    have hst : ComputableInPolyTime (fun q => q.2) encQ encUnary := snd _ _
    have hj := unary_sub' (unary_sub' (encThreeCostInstance_n_polyTime hI) (const 1)) hst
    have hrow := computableInPolyTime_dpRow.comp (((hI.prod hrows).prod hL).prod hj)
    exact cons' hrow hrows
  let boundFn : ThreeCostInstance → ℕ := fun I => 512 * ((encThreeCostInstance I).length + 2) ^ 6
  have hpoly : PolyBounded (fun I => (encThreeCostInstance I).length) boundFn := by
    have hp1 : PolyBounded (fun I => (encThreeCostInstance I).length)
        (fun I => (encThreeCostInstance I).length + 2) := PolyBounded.self.add (.const 2)
    have hp2 := hp1.mul hp1
    have hp3 := hp2.mul hp1
    have hp6 := hp3.mul hp3
    simpa [boundFn, pow_succ, Nat.mul_assoc] using (PolyBounded.const 512).mul hp6
  refine (foldlWith_spec (encA := encUnary) (step := stepFn) hpar hlist (const []) hstep
    (invariant := fun I consumed rows =>
      DPStateBounded I consumed.length rows ∧ consumed.length ≤ I.n - 1)
    (fun I => ⟨dpStateBounded_nil I, Nat.zero_le _⟩) ?_ hpoly ?_).1
  · intro I consumed rows step hpref ⟨hb, _⟩
    have hlen_le : consumed.length + 1 ≤ I.n - 1 := by
      have hlen := hpref.length_le
      simp only [List.length_append, List.length_singleton, List.length_range] at hlen
      exact hlen
    exact ⟨by simpa [stepFn] using dpStateBounded_step I hb (I.n - 1 - step),
      by simpa [List.length_append] using hlen_le⟩
  · intro I consumed rows _ ⟨hb, hle⟩
    exact length_encDPState_le_of_bounded (hle.trans (Nat.sub_le _ _)) hb

private theorem computableInPolyTime_solveThreeCostOne :
    ComputableInPolyTime solveThreeCostOne encThreeCostInstance encOptEdgeList := by
  unfold solveThreeCostOne
  dsimp only
  let encEP := encPair encThreeCostEdge encUnary
  let stepFn : ThreeCostInstance → DPEntry → (ThreeCostEdge × ℕ) → DPEntry :=
    fun _ acc ep => betterBF acc (some (ep.1.costU + ep.1.costV + ep.1.midCost, [ep.2]))
  have hlist : ComputableInPolyTime (fun I : ThreeCostInstance => I.edges.zipIdx)
      encThreeCostInstance (encList encEP) :=
    (ComputableInPolyTime.zipIdx encThreeCostEdge).comp (encThreeCostInstance_edges_polyTime id')
  have hstep : ComputableInPolyTime
      (fun q : (ThreeCostInstance × DPEntry) × (ThreeCostEdge × ℕ) => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encThreeCostInstance encBFEntry) encEP) encBFEntry := by
    dsimp only [stepFn]
    let encQ := encPair (encPair encThreeCostInstance encBFEntry) encEP
    have hacc : ComputableInPolyTime (fun q => q.1.2) encQ encBFEntry := (snd _ _).comp (fst _ _)
    have he := (fst encThreeCostEdge encUnary).comp
      (snd (encPair encThreeCostInstance encBFEntry) encEP)
    have heidx := (snd encThreeCostEdge encUnary).comp
      (snd (encPair encThreeCostInstance encBFEntry) encEP)
    have hcost := binary_add' (binary_add' (encThreeCostEdge_costU_polyTime he)
      (encThreeCostEdge_costV_polyTime he)) (encThreeCostEdge_midCost_polyTime he)
    exact computableInPolyTime_betterBF.comp
      (hacc.prod ((optionSome _).comp (hcost.prod (cons' heidx (const [])))))
  let boundFn : ThreeCostInstance → ℕ := fun I => 12 * (encThreeCostInstance I).length + 20
  have hpoly : PolyBounded (fun I => (encThreeCostInstance I).length) boundFn :=
    ((PolyBounded.const 12).mul .self).add (.const 20)
  have hfold : ComputableInPolyTime
      (fun I : ThreeCostInstance =>
        I.edges.zipIdx.foldl
          (fun acc ep => betterBF acc (some (ep.1.costU + ep.1.costV + ep.1.midCost, [ep.2])))
          none)
      encThreeCostInstance encBFEntry := by
    refine (foldlWith_spec (encA := encEP) (step := stepFn) id' hlist (const none) hstep
      (invariant := fun I _ acc => (encBFEntry acc).length ≤ boundFn I)
      (fun I => by simp [boundFn]) ?_ hpoly (fun _ _ _ _ h => h)).1
    intro I consumed acc ep hpref hacc
    have hmem : ep ∈ I.edges.zipIdx := hpref.subset (by simp)
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
    rw [List.length_zipIdx] at hk
    simp only [List.getElem_zipIdx, Nat.zero_add] at hget
    dsimp only [stepFn]
    cases hres : betterBF acc (some (ep.1.costU + ep.1.costV + ep.1.midCost, [ep.2])) with
    | none => simp
    | some z =>
      rcases betterBF_eq_some_iff hres with h1 | h2
      · rw [← h1]; exact hacc
      · rcases Option.some.inj h2 with rfl
        have he_mem : ep.1 ∈ I.edges := by
          have : ep.1 = I.edges[k]'hk := (congrArg Prod.fst hget).symm
          rw [this]; exact List.getElem_mem hk
        have he_le : (encThreeCostEdge ep.1).length ≤ (encThreeCostInstance I).length :=
          (length_le_encList_of_mem encThreeCostEdge he_mem).trans
            (encThreeCostInstance_edges_length_le I)
        have hcu := (encThreeCostEdge_costU_length_le ep.1).trans he_le
        have hcv := (encThreeCostEdge_costV_length_le ep.1).trans he_le
        have hcm := (encThreeCostEdge_midCost_length_le ep.1).trans he_le
        have hidx_le : ep.2 ≤ (encThreeCostInstance I).length := by
          have h2' : ep.2 = k := (congrArg Prod.snd hget).symm
          have hlen := (length_le_length_encList encThreeCostEdge I.edges).trans
            (encThreeCostInstance_edges_length_le I)
          omega
        have hsum_le : (encNat (ep.1.costU + ep.1.costV + ep.1.midCost)).length ≤
            3 * (encThreeCostInstance I).length + 2 := by
          simp only [encNat_apply, Nat.size_eq_bits_len] at hcu hcv hcm ⊢
          have s1 := Nat.size_add_le ep.1.costU ep.1.costV
          have s2 := Nat.size_add_le (ep.1.costU + ep.1.costV) ep.1.midCost
          omega
        have hes_le : (encEdgeList [ep.2]).length ≤ 2 * ep.2 + 3 :=
          length_encEdgeList_singleton_le ep.2
        have hpair_le : (encPair encNat encEdgeList
            (ep.1.costU + ep.1.costV + ep.1.midCost, [ep.2])).length ≤
            2 * (encNat (ep.1.costU + ep.1.costV + ep.1.midCost)).length + 2 +
              (encEdgeList [ep.2]).length := by enc_len
        rw [length_encBFEntry_some]
        dsimp only [boundFn]
        omega
  exact optionMapWithInput hfold ((snd encNat encEdgeList).comp (snd _ _))

/-- Polynomial-time certificate for `solveThreeCostDP`. -/
theorem computableInPolyTime_solveThreeCostDP :
    ComputableInPolyTime solveThreeCostDP encThreeCostInstance encOptEdgeList := by
  unfold solveThreeCostDP
  dsimp only
  have hcond : ComputableInPolyTime (fun I : ThreeCostInstance => decide (I.n ≤ 1))
      encThreeCostInstance encBool :=
    unary_le' (encThreeCostInstance_n_polyTime id') (const 1)
  have hmat : ComputableInPolyTime
      (fun I : ThreeCostInstance => ((dpBuildTable I).getD 0 []).getD 0 [])
      encThreeCostInstance (encList (encList encBFEntry)) :=
    listGetDWithInput
      (listGetDWithInput computableInPolyTime_dpBuildTable (const 0) []) (const 0) []
  have hflat : ComputableInPolyTime
      (fun I : ThreeCostInstance => (((dpBuildTable I).getD 0 []).getD 0 []).flatMap id)
      encThreeCostInstance (encList encBFEntry) :=
    flatMapWith (snd _ _) id' hmat
  have hbest : ComputableInPolyTime
      (fun l : List DPEntry => l.foldl betterBF none)
      (encList encBFEntry) encBFEntry := by
    let stepFn : List DPEntry → DPEntry → DPEntry → DPEntry := fun _ acc x => betterBF acc x
    have hstep : ComputableInPolyTime
        (fun q : (List DPEntry × DPEntry) × DPEntry => stepFn q.1.1 q.1.2 q.2)
        (encPair (encPair (encList encBFEntry) encBFEntry) encBFEntry) encBFEntry :=
      computableInPolyTime_betterBF.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))
    let boundFn : List DPEntry → ℕ := fun l => (encList encBFEntry l).length + 1
    have hpoly : PolyBounded (fun l => (encList encBFEntry l).length) boundFn :=
      PolyBounded.self.add (.const 1)
    refine (foldlWith_spec (encA := encBFEntry) (step := stepFn) id' id' (const none) hstep
      (invariant := fun l _ acc => (encBFEntry acc).length ≤ boundFn l)
      (fun l => by simp [boundFn]) ?_ hpoly (fun _ _ _ _ h => h)).1
    intro l consumed acc x hpref hacc
    have hmem : x ∈ l := hpref.subset (by simp)
    dsimp only [stepFn]
    cases hres : betterBF acc x with
    | none => simp [boundFn]
    | some z =>
      rcases betterBF_eq_some_iff hres with h1 | h2
      · rw [← h1]; exact hacc
      · rw [← h2]
        exact (length_le_encList_of_mem encBFEntry hmem).trans (Nat.le_succ _)
  have hdp : ComputableInPolyTime
      (fun I : ThreeCostInstance =>
        (((((dpBuildTable I).getD 0 []).getD 0 []).flatMap id).foldl betterBF none).map Prod.snd)
      encThreeCostInstance encOptEdgeList :=
    optionMapWithInput (hbest.comp hflat) ((snd encNat encEdgeList).comp (snd _ _))
  exact ite_decide hcond computableInPolyTime_solveThreeCostOne hdp

/-- **Section 3 Main Result**: *3-Cost Hamiltonian Activation 2-DP Augmentation* is solvable
exactly in polynomial time. -/
theorem admitsPolyTimeExactThreeCost : AdmitsPolyTimeExactThreeCost :=
  admitsPolyTimeExactThreeCost_iff.2
    ⟨solveThreeCostDP, computableInPolyTime_solveThreeCostDP, fun _ hI => solveThreeCostDP_spec hI⟩

end Papers.arxiv_2307_12646
